// Every object's pose is a pure function of the scroll position. Scene i is at
// rest at film time T = i. A scene with a --dwell stays at rest for that long
// while its own progress inner[i] runs from 0 to 1. The looping run and the
// solver depend on the clock instead: the solver plays by scrolling its own scene.
(async () => {
  const COLOR = {
    main: 0x3c4446,
    two: 0x1f5fd0,
    one: 0xd9480f,
    // The two variables of a function, in the order of their number lines.
    first: 0x008f96,
    second: 0xc92f86,
    value: 0x17191a,
    tile: 0xffffff,
    ground: 0xe4e7e6,
    good: 0x14733b,
    bad: 0xc3161c,
    unsure: 0x8a5a00,
    solver: 0x7a2fb5,
  };
  const VERDICT = { PROVED: COLOR.good, REFUTED: COLOR.bad, UNKNOWN: COLOR.unsure };
  // Lighting happens in linear space; the palette is written in sRGB.
  const tint = (hex) => new THREE.Color(hex).convertSRGBToLinear();
  const css = (n) => `#${n.toString(16).padStart(6, "0")}`;
  const canvas = document.getElementById("stage");
  const reduced = matchMedia("(prefers-reduced-motion: reduce)");
  await Promise.race([
    Promise.all(
      ["700 40px 'JetBrains Mono'", "800 40px Archivo"].map((f) => document.fonts.load(f)),
    ),
    new Promise((done) => setTimeout(done, 2500)),
  ]);

  const renderer = new THREE.WebGLRenderer({ canvas, antialias: true });
  renderer.outputEncoding = THREE.sRGBEncoding;
  renderer.shadowMap.enabled = true;
  renderer.shadowMap.type = THREE.PCFSoftShadowMap;
  const scene = new THREE.Scene();
  scene.background = tint(COLOR.ground);
  scene.fog = new THREE.Fog(COLOR.ground, 50, 95);
  scene.fog.color.copy(scene.background);
  const camera = new THREE.PerspectiveCamera(34, 1, 0.1, 200);
  scene.add(new THREE.HemisphereLight(0xffffff, 0xaeb9b8, 0.62));
  const sun = new THREE.DirectionalLight(0xffffff, 0.5);
  sun.castShadow = true;
  sun.shadow.mapSize.set(2048, 2048);
  sun.shadow.radius = 5;
  sun.shadow.bias = -0.0006;
  Object.assign(sun.shadow.camera, { left: -28, right: 28, top: 28, bottom: -28, far: 90 });
  scene.add(sun, sun.target);

  const clamp = (x, lo = 0, hi = 1) => Math.min(hi, Math.max(lo, x));
  const mix = (a, b, t) => a + (b - a) * t;
  const ease = (x) => x * x * (3 - 2 * x);
  const during = (T, a, b) => ease(clamp((T - a) / (b - a)));
  const V = (x, y, z) => new THREE.Vector3(x, y, z);

  const solid = (color, opacity = 1) =>
    new THREE.MeshStandardMaterial({
      color: tint(color),
      roughness: 0.55,
      transparent: opacity < 1,
      opacity,
    });
  const box = (w, h, d, material) => {
    const mesh = new THREE.Mesh(new THREE.BoxGeometry(w, h, d), material);
    mesh.castShadow = mesh.receiveShadow = true;
    return mesh;
  };
  const ball = (radius, color) => {
    const mesh = new THREE.Mesh(
      new THREE.SphereGeometry(radius, 28, 20),
      new THREE.MeshStandardMaterial({ color: tint(color), roughness: 0.22 }),
    );
    mesh.castShadow = true;
    return mesh;
  };
  // Marks a number that an abstract value stands for. The set need not be
  // connected, so every number gets its own ring.
  const ringMaps = {};
  const ring = (color, size) => {
    if (!ringMaps[color]) {
      const c = document.createElement("canvas");
      c.width = c.height = 64;
      const g = c.getContext("2d");
      g.arc(32, 32, 27, 0, Math.PI * 2);
      g.fillStyle = `${css(color)}40`;
      g.fill();
      g.lineWidth = 6;
      g.strokeStyle = css(color);
      g.stroke();
      ringMaps[color] = new THREE.CanvasTexture(c);
      ringMaps[color].encoding = THREE.sRGBEncoding;
    }
    const mesh = new THREE.Mesh(
      new THREE.PlaneGeometry(size, size),
      new THREE.MeshBasicMaterial({ map: ringMaps[color], transparent: true, depthWrite: false }),
    );
    mesh.fade = (o) => {
      mesh.material.opacity = o;
      mesh.visible = o > 0.01;
    };
    return mesh;
  };
  // Text on a plane; `height` is the world height of one line.
  const text = (
    string,
    {
      height = 0.4,
      color = "#17191a",
      font = "700 64px 'JetBrains Mono', monospace",
      fill,
      pad = 0,
    } = {},
  ) => {
    const c = document.createElement("canvas");
    let g = c.getContext("2d");
    g.font = font;
    // Code is drawn one character at a time, or the font would merge == into one sign.
    const runs = typeof string === "string" ? [{ text: string, color }] : string,
      pieces = runs.flatMap((run) =>
        (font.includes("Mono") ? [...run.text] : [run.text]).map((piece) => ({
          piece,
          color: run.color,
          width: g.measureText(piece).width,
        })),
      );
    c.width = Math.ceil(pieces.reduce((sum, { width }) => sum + width, 0)) + 16 + 2 * pad;
    c.height = 84 + pad;
    g = c.getContext("2d");
    if (fill) {
      g.fillStyle = fill;
      g.fillRect(0, 0, c.width, c.height);
    }
    g.font = font;
    g.textBaseline = "middle";
    let x = 8 + pad;
    for (const { piece, color, width } of pieces) {
      g.fillStyle = color;
      g.fillText(piece, x, c.height / 2 + 3);
      x += width;
    }
    const map = new THREE.CanvasTexture(c);
    map.anisotropy = 8;
    map.minFilter = THREE.LinearFilter;
    map.encoding = THREE.sRGBEncoding;
    const mesh = new THREE.Mesh(
      new THREE.PlaneGeometry((height * c.width) / 84, (height * c.height) / 84),
      new THREE.MeshBasicMaterial({
        map,
        transparent: true,
        depthWrite: false,
        side: THREE.DoubleSide,
        fog: false,
      }),
    );
    mesh.width = (height * c.width) / 84;
    mesh.fade = (o) => {
      mesh.material.opacity = o;
      mesh.visible = o > 0.01;
    };
    return mesh;
  };
  const facing = [];
  const billboard = (object) => {
    facing.push(object);
    return object;
  };
  const flat = (mesh) => {
    mesh.rotation.x = -Math.PI / 2;
    return mesh;
  };

  const ground = new THREE.Mesh(
    new THREE.PlaneGeometry(400, 300),
    new THREE.ShadowMaterial({ opacity: 0.2 }),
  );
  ground.rotation.x = -Math.PI / 2;
  ground.position.y = -0.5;
  ground.receiveShadow = true;
  scene.add(ground);

  // ---------------------------------------------------------------- the graph
  const range = (from, to) => Array.from({ length: to - from }, (_, i) => from + i);
  const LOW = -1,
    HIGH = 4;
  const laneX = (value) => mix(0.62, 3.25, (value - LOW) / (HIGH - LOW));
  const bounds = (interval) =>
    !interval || interval === "⊤"
      ? [-Infinity, Infinity]
      : interval
          .slice(1, -1)
          .split(",")
          .map((x) => (x.includes("∞") ? (x.includes("-") ? -Infinity : Infinity) : Number(x)));
  const contains = (interval, value) => {
    const [lo, hi] = bounds(interval);
    return lo <= value && value <= hi;
  };
  const stateOf = (run, context, point) =>
    Object.values(FILM[run].nodes).find((n) => n.point === point && n.context.startsWith(context));

  // The copy for the second call slides out from behind the first one.
  const SHIFT = V(9.8, 0, 0);
  const mainPoints = ["entry_main", "pp5", "pp6", "pp7", "pp8", "pp9", "exit_main"];
  const countPoints = ["entry_count", "pp0", "pp1", "pp2", "pp3", "exit_count"];
  const nodes = {};
  const addNode = (key, point, color, position, lanes, before, after) => {
    const group = new THREE.Group();
    const depth = lanes.length > 1 ? 1.45 : 1.05;
    const slab = box(7.2, 0.34, depth, solid(COLOR.tile));
    const edge = box(0.16, 0.36, depth + 0.02, solid(color));
    edge.position.x = -3.6;
    const label = flat(text(point, { height: 0.39, color: css(color) }));
    label.position.set(-3.4 + label.width / 2, 0.18, 0);
    group.add(slab, edge, label);
    const rows = lanes.map((name, i) => {
      const z = lanes.length > 1 ? (i - 0.5) * 0.66 : 0;
      const lane = new THREE.Group();
      group.add(lane);
      const rail = box(3.1, 0.03, 0.07, solid(0xb7bfbf));
      rail.position.set(1.95, 0.185, z);
      lane.add(rail);
      for (let v = LOW; v <= HIGH; v++) {
        const tick = box(0.025, 0.03, 0.2, solid(v ? 0xb7bfbf : 0x5b6466));
        tick.position.set(laneX(v), 0.187, z);
        lane.add(tick);
      }
      const letter = flat(text(name, { height: 0.42, color: "#5b6466" }));
      letter.position.set(0.2, 0.185, z);
      lane.add(letter);
      // The abstract value: its description, and rings for the numbers it stands
      // for. A small ring at the right end says that the set goes on.
      const values = [before.state[name], after.state[name]];
      const descriptions = values.map((value) => {
        const mesh = flat(text(`${name}=${value}`, { height: 0.42, color: css(color) }));
        mesh.position.set(0.32 - mesh.width / 2, 0.19, z);
        lane.add(mesh);
        return mesh;
      });
      const rings = [
        ...range(LOW, HIGH + 1).map((v) => [laneX(v), 0.5, v]),
        [laneX(HIGH) + 0.31, 0.12, Infinity],
      ].map(([x, size, v]) => {
        const mesh = flat(ring(color, size));
        mesh.position.set(x, 0.2, z);
        lane.add(mesh);
        const [was, is] = values.map((value) => (contains(value, v) ? 1 : 0));
        return { mesh, was, is };
      });
      return {
        name,
        z,
        lane,
        letter,
        descriptions,
        rings,
        marbles: [],
      };
    });
    const bottom = flat(text("⊥", { height: 0.6, color: "#8d9698" }));
    bottom.position.set(1.6, 0.19, 0);
    group.add(bottom);
    group.position.copy(position);
    scene.add(group);
    nodes[key] = { group, slab, bottom, rows, point, color, home: position.clone() };
  };
  mainPoints.forEach((p, i) => {
    addNode(
      `main/${p}`,
      p,
      COLOR.main,
      V(-5.4, 0, -6.6 + i * 2.2),
      ["a", "b"],
      stateOf("merged", "main", p),
      stateOf("split", "main", p),
    );
  });
  countPoints.forEach((p, i) => {
    for (const [who, context] of [
      ["two", "count / [2,2]"],
      ["one", "count / [1,1]"],
    ])
      addNode(
        `${who}/${p}`,
        p,
        COLOR[who],
        V(5.6, 0, -6.6 + i * 2.2),
        ["n", "i"],
        stateOf("merged", "count", p),
        stateOf("split", context, p),
      );
  });

  const plate = (color, label) => {
    const group = new THREE.Group();
    const slab = new THREE.Mesh(new THREE.BoxGeometry(8.9, 0.08, 14.4), solid(color, 0.14));
    slab.receiveShadow = true;
    const name = flat(
      text(label, {
        height: 0.62,
        color: "#ffffff",
        fill: css(color),
        pad: 14,
        font: "800 64px Archivo, sans-serif",
      }),
    );
    name.position.set(4.2 - name.width / 2, 0.06, 6.6);
    group.add(slab, name);
    group.fade = (o) => {
      slab.material.opacity = 0.14 * o;
      name.fade(o);
      group.visible = o > 0.01;
    };
    scene.add(group);
    return group;
  };
  const plateTwo = plate(COLOR.two, "count, n = 2");
  const plateOne = plate(COLOR.one, "count, n = 1");
  plateTwo.position.set(5.6, -0.3, -0.6);

  // ---------------------------------------------------------------- edges
  const wire = (points, color, radius = 0.045) => {
    const curve = new THREE.CatmullRomCurve3(points, false, "centripetal");
    const material = solid(color, 0.999);
    const group = new THREE.Group();
    const tube = new THREE.Mesh(new THREE.TubeGeometry(curve, 48, radius, 8), material);
    tube.castShadow = true;
    const tip = new THREE.Mesh(new THREE.ConeGeometry(radius * 3.4, radius * 9, 14), material);
    tip.position.copy(curve.getPoint(1));
    tip.quaternion.setFromUnitVectors(V(0, 1, 0), curve.getTangent(1));
    group.add(tube, tip);
    group.fade = (o) => {
      material.opacity = o * 0.999;
      group.visible = o > 0.01;
    };
    scene.add(group);
    return group;
  };
  const between = (a, b) => a.clone().lerp(b, 0.5);
  const down = (a, b, color, light) =>
    wire(
      [V(a.x, a.y, a.z + 0.6), V(b.x, b.y, b.z - 0.86)],
      light ? 0xa9b2b2 : color,
      light ? 0.028 : 0.045,
    );
  const spot = (key, dx = 0, dy = 0, dz = 0) =>
    nodes[key].home
      .clone()
      .add(key.startsWith("one/") ? SHIFT : V(0, 0, 0))
      .add(V(dx, dy, dz));
  const side = (a, b, s) => {
    const up = Math.sign(b.z - a.z);
    return [
      a.clone().add(V(s * 3.65, 0, up * 0.2)),
      a.clone().add(V(s * 4.35, 0.1, up * 0.7)),
      b.clone().add(V(s * 4.5, 0.1, -up * 0.6)),
      b.clone().add(V(s * 3.95, 0, -up * 0.2)),
    ];
  };
  // Wires of the second copy pass over the first one.
  const arch = (far, height, z) => (far ? [V(5.6, height, z)] : []);
  const callWay = (from, to, far) => [
    from.clone().add(V(3.65, 0, 0)),
    from.clone().add(V(4.4, 0.4, 0)),
    ...arch(far, 3.4, -6.2),
    to.clone().add(V(-4.6, 0.4, 0)),
    to.clone().add(V(-3.95, 0, 0)),
  ];
  const returnWay = (from, to, far) => [
    from.clone().add(V(-3.7, 0, 0.2)),
    from.clone().add(V(-4.6, 0.3, 0.2)),
    ...arch(far, 3.2, 4),
    to.clone().add(V(4.5, 0.3, -0.25)),
    to.clone().add(V(3.95, 0, -0.25)),
  ];
  const wires = { main: [], two: [], merged: [], one: [] };
  // Each labelled edge doubles as one part of the equation of the point it leads to.
  const chips = [];
  const connect = (owner, target, sources, label, mesh, place, upright) => {
    wires[owner].push(mesh);
    const chip = text(label, { height: 0.44, color: "#2b3133", fill: "#ffffff", pad: 5 });
    if (upright) billboard(chip);
    else flat(chip);
    chip.position.copy(place(chip.width));
    chip.renderOrder = 3;
    scene.add(chip);
    chips.push({ chip, target, sources });
  };
  for (const [target, parts] of Object.entries(FILM.equations)) {
    const owner = target.split("/")[0],
      points = owner === "main" ? mainPoints : countPoints,
      row = (key) => points.indexOf(key.split("/")[1]);
    for (const { act, from } of parts) {
      const a = spot(from[0]),
        b = spot(target),
        steps = row(target) - row(from[0]);
      if (from.length === 2) {
        const callee = from[1].split("/")[0];
        wires.main.push(down(a, b, COLOR.main, true));
        const way = returnWay(spot(from[1]), b, callee === "one");
        connect(
          callee,
          target,
          from,
          act,
          wire(way, COLOR[callee]),
          () => way[2].clone().add(V(callee === "one" ? 0 : 0.2, 0.6, callee === "one" ? 0 : 0.6)),
          true,
        );
      } else if (steps === 1) {
        const loops = FILM.equations[from[0]].some((p) => p.from.includes(target));
        connect(owner, target, from, act, down(a, b, COLOR[owner]), (w) =>
          between(a, b).add(V((loops ? 1 : -1) * (0.25 + w / 2), 0.02, 0)),
        );
      } else {
        const s = Math.sign(steps),
          gap = s > 0 ? -1.1 : 1.1;
        connect(owner, target, from, act, wire(side(a, b, s), COLOR[owner]), (w) =>
          b.clone().add(V(s * (3.5 - w / 2), 0.02, gap)),
        );
      }
    }
  }
  for (const [callee, { act, from }] of Object.entries(FILM.seeds)) {
    const way = callWay(spot(from[0]), spot(`${callee}/entry_count`), callee === "one");
    connect(
      callee,
      `${callee}/seed`,
      from,
      act,
      wire(way, COLOR[callee]),
      () => way[2].clone().add(V(callee === "one" ? 0 : -0.4, 0.8, 0)),
      true,
    );
  }
  // While the copies are still one, the second call goes to the shared copy.
  wires.merged.push(
    wire(callWay(spot("main/pp6"), spot("two/entry_count")), COLOR.two),
    wire(returnWay(spot("two/exit_count"), spot("main/pp7")), COLOR.two),
  );

  // ---------------------------------------------------------------- the run
  const callOf = (who, n) => {
    const steps = [
      ["entry_count", 0],
      ["pp0", 0],
    ];
    for (let i = 0; i <= n; i++) steps.push(["pp1", i], [i < n ? "pp2" : "pp3", i]);
    steps.push(["exit_count", n]);
    // A fresh frame starts with its locals at 0.
    return steps.map(([p, i]) => [
      `${who}/${p}`,
      { n, i },
      p === "exit_count" ? `returns ${n}` : `n=${n} i=${i}`,
    ]);
  };
  const run = [
    ["main/entry_main", {}, "start"],
    ["main/pp5", {}, "start"],
    ...callOf("two", 2),
    ["main/pp6", { a: 2 }, "a=2"],
    ...callOf("one", 1),
    ...["pp7", "pp8", "pp9", "exit_main"].map((p) => [`main/${p}`, { a: 2, b: 1 }, "a=2 b=1"]),
  ];
  const stepOf = (key) => run.findIndex(([k]) => k === key);
  const PAIR = [COLOR.first, COLOR.second];
  const ANY = range(LOW, HIGH + 1);
  // Inside count, a rim tells which call a marble belongs to.
  const rimFor = (key, marble, group) => {
    const copy = key.split("/")[0];
    if (copy === "main") return null;
    const rim = flat(ring(COLOR[copy], copy === "two" ? 0.5 : 0.66));
    rim.position.set(marble.position.x, 0.21, marble.position.z);
    group.add(rim);
    return rim;
  };
  run.forEach(([key, store], step) => {
    nodes[key].rows.forEach((row, lane) => {
      const known = row.name in store;
      for (const value of known ? [store[row.name]] : ANY) {
        const marble = ball(known ? 0.17 : 0.1, known ? PAIR[lane] : 0x7d8789);
        const y = known ? 0.37 : 0.3;
        marble.position.set(laneX(value), y, row.z);
        nodes[key].group.add(marble);
        row.marbles.push({ marble, step, y, rim: rimFor(key, marble, nodes[key].group) });
      }
    });
  });
  // While count is still shared, its second visit lands on the shared copy.
  const guests = run.flatMap(([key, store], step) =>
    key.startsWith("one/")
      ? nodes[key.replace("one/", "two/")].rows.map((row, lane) => {
          const marble = ball(0.17, PAIR[lane]);
          marble.position.set(laneX(store[row.name]), 0.37, row.z);
          row.lane.parent.add(marble);
          return { marble, step, rim: rimFor(key, marble, row.lane.parent) };
        })
      : [],
  );
  // The run itself: one ball per variable, at the value it has right now.
  const NAMES = { main: ["a", "b"], count: ["n", "i"] };
  const runners = PAIR.map((color, lane) => {
    const body = ball(0.27, color);
    const letters = Object.fromEntries(
      Object.entries(NAMES).map(([owner, names]) => {
        const letter = billboard(text(names[lane], { height: 0.5, color: "#ffffff" }));
        letter.renderOrder = 7;
        letter.material.depthTest = false;
        scene.add(letter);
        return [owner, letter];
      }),
    );
    scene.add(body);
    return { body, letters };
  });
  // Before its first assignment a variable may hold anything; the run picks this.
  const UNSET = 3;
  const placeRunners = (progress, split, visible) => {
    const p = clamp(progress, 0, run.length - 1);
    const i = Math.min(Math.floor(p), run.length - 2);
    const f = ease(p - i);
    const owner = run[f < 0.5 ? i : i + 1][0].startsWith("main/") ? "main" : "count";
    runners.forEach(({ body, letters }, lane) => {
      const stand = (k) => {
        const [name, store] = run[k],
          { group, rows } = nodes[split ? name : name.replace("one/", "two/")],
          row = rows[lane];
        return group.position.clone().add(V(laneX(store[row.name] ?? UNSET), 0.46, row.z));
      };
      body.visible = visible;
      body.position.lerpVectors(stand(i), stand(i + 1), f);
      body.position.y += Math.sin(Math.PI * f) * 1.1;
      for (const [who, letter] of Object.entries(letters)) {
        letter.position.copy(body.position);
        letter.fade(visible && who === owner ? 1 : 0);
      }
    });
  };

  // ---------------------------------------------------------------- the source
  // Colored like every other VIMP program on the site.
  const { tokenize } = await import("./code-tokens.js");
  const palette = getComputedStyle(document.documentElement);
  const TOKENS = { function: "ctor", variableName: "name", punctuation: "punct" };
  const code = (line) =>
    tokenize("vimp", line).map(({ text, type }) => ({
      text,
      color: palette.getPropertyValue(`--tok-${TOKENS[type] ?? type ?? "name"}`).trim(),
    }));
  const landing = {
    0: "two/entry_count",
    1: "two/pp0",
    2: "two/pp1",
    3: "two/pp2",
    5: "two/pp3",
    8: "main/entry_main",
    9: "main/pp5",
    10: "main/pp6",
    11: "main/pp7",
    12: "main/pp8",
  };
  const sheet = box(12.6, 8.6, 0.25, solid(0xffffff, 0.999));
  sheet.position.set(0, 3.8, -0.2);
  scene.add(sheet);
  const lines = FILM.source.map((line, i) => {
    const mesh = text(code(line.trimStart() || " "), { height: 0.52 });
    const indent = (line.length - line.trimStart().length) * 0.24;
    const home = V(-5.6 + indent + mesh.width / 2, 7.5 - i * 0.57, 0);
    mesh.renderOrder = 1;
    scene.add(mesh);
    const key = landing[i];
    return { mesh, home, end: key && nodes[key].home.clone().add(V(1.45, 0.2, 0)) };
  });

  // The run as pstep sees it: the line that comes next, the store, and the frames
  // of waiting callers. One stop per line; pstep itself takes smaller steps.
  const callee = (n, frame) => {
    const at = (line, i) => ({ line, store: `n = ${n}  i = ${i}`, frame });
    const loop = range(0, n + 1).flatMap((i) => (i < n ? [at(2, i), at(3, i)] : [at(2, i)]));
    return [at(1, 0), ...loop, at(5, n)];
  };
  const sourceRun = [
    { line: 9, store: "a = any  b = any" },
    ...callee(2, 0),
    { line: 10, store: "a = 2  b = any" },
    ...callee(1, 1),
    ...[11, 12, 13].map((line) => ({ line, store: "a = 2  b = 1" })),
  ];
  const firstReturn = sourceRun.findIndex(({ line }) => line === 10);
  const cursor = new THREE.Mesh(
    new THREE.PlaneGeometry(6.6, 0.56),
    new THREE.MeshBasicMaterial({ color: tint(0xffd98a), transparent: true, depthWrite: false }),
  );
  cursor.position.set(-2.55, 0, -0.05);
  scene.add(cursor);
  const onSheet = (string, y, options) => {
    const mesh = text(string, { height: 0.46, ...options });
    mesh.position.set(1.6 + mesh.width / 2, y, 0);
    mesh.renderOrder = 2;
    scene.add(mesh);
    return mesh;
  };
  const headings = [onSheet("store", 7.5), onSheet("waiting calls", 5.5)];
  const stores = sourceRun.map(({ store }) =>
    onSheet(store, 6.8, { color: "#ffffff", fill: css(COLOR.main), pad: 12 }),
  );
  const nobody = onSheet("empty", 4.8, { color: "#6d7678" });
  const frames = [
    ["a = any  b = any", "result goes to a", COLOR.two],
    ["a = 2  b = any", "result goes to b", COLOR.one],
  ].map(([store, goal, color], k) => ({
    from: sourceRun.findIndex(({ frame }) => frame === k),
    to: sourceRun.findLastIndex(({ frame }) => frame === k) + 1,
    parts: [`main: ${store}`, goal].map((words, row) => ({
      y: 4.8 - row * 0.52,
      mesh: onSheet(words.padEnd(22), 0, {
        height: 0.4,
        color: "#ffffff",
        fill: css(color),
        pad: 12,
      }),
    })),
  }));

  // For the ending, the same program with two divisions before its last brace.
  const added = FILM.divide.source.slice(lines.length - 1, -1).map((line) => {
    const mesh = text(code(line.trim()), { height: 0.52 });
    mesh.position.x = -5.12 + mesh.width / 2;
    mesh.renderOrder = 1;
    scene.add(mesh);
    return mesh;
  });
  // One mesh per line of that program, and a bracket with its value under each
  // expression. Inside count there is one value per context.
  const listing = [...lines.slice(0, -1).map((l) => l.mesh), ...added, lines.at(-1).mesh];
  const isNew = (i) => i >= lines.length - 1 && i < listing.length - 1;
  const CHARACTER = (0.52 / 84) * 38.4;
  const underline = (width) => {
    const c = document.createElement("canvas");
    c.width = Math.max(32, Math.round(width * 160));
    c.height = 32;
    const g = c.getContext("2d");
    g.lineWidth = 7;
    g.strokeStyle = "#59696f";
    g.moveTo(4, 0);
    g.lineTo(4, 16);
    g.lineTo(c.width - 4, 16);
    g.lineTo(c.width - 4, 0);
    g.moveTo(c.width / 2, 16);
    g.lineTo(c.width / 2, 32);
    g.stroke();
    const map = new THREE.CanvasTexture(c);
    map.minFilter = THREE.LinearFilter;
    map.encoding = THREE.sRGBEncoding;
    const mesh = new THREE.Mesh(
      new THREE.PlaneGeometry(width, 0.17),
      new THREE.MeshBasicMaterial({ map, transparent: true, depthWrite: false }),
    );
    mesh.fade = (o) => {
      mesh.material.opacity = o;
      mesh.visible = o > 0.01;
    };
    return mesh;
  };
  const notations = FILM.divide.values.map(({ line, expression, values }) => {
    const source = FILM.divide.source[line - 1],
      literal = expression.replace(/[()+]/g, "\\$&"),
      column = source.search(new RegExp(`(?<!\\w)${literal}(?!\\w)`)),
      left = -5.55 + column * CHARACTER,
      width = expression.length * CHARACTER,
      brace = underline(width),
      value = text(
        ["main", "two", "one"]
          .filter((copy) => copy in values)
          .map((copy, k) => ({ text: `${k ? " " : ""}${values[copy]}`, color: css(COLOR[copy]) }))
          .flatMap((run, k) => (k ? [{ text: " ", color: run.color }, run] : [run])),
        { height: 0.4 },
      );
    brace.position.x = value.position.x = left + width / 2;
    brace.renderOrder = value.renderOrder = 2;
    scene.add(brace, value);
    return { row: line - 1, brace, value };
  });
  const annotated = new Set(notations.map(({ row }) => row));
  // The height of each line once the brackets have moved in; the last brace stays put.
  const listingRows = (spread, room) => {
    let y = lines.at(-1).home.y;
    const rows = [y];
    for (let i = listing.length - 2; i >= 0; i--) {
      y += mix(0.57, annotated.has(i) ? 1.02 : 0.6, spread) * (isNew(i) ? room : 1);
      rows.unshift(y);
    }
    return rows;
  };
  // When each answer appears within the last scene.
  const ANSWER_AT = [0.26, 0.34, 0.72, 0.84];
  const answers = FILM.divide.source.flatMap((line, i) => {
    const check = /check/.test(line) && FILM.divide.checks.find((c) => line.includes(c.condition)),
      report = FILM.divide.split[i + 1];
    if (!check && !line.includes("/")) return [];
    const words = check
      ? check.verdict
      : report
        ? `${report.severity}  division by zero`
        : "no warning";
    const mesh = text(words, {
      height: 0.46,
      color: "#ffffff",
      fill: css(check ? VERDICT[check.verdict] : report ? COLOR.bad : COLOR.good),
      pad: 12,
    });
    mesh.renderOrder = 2;
    scene.add(mesh);
    return [{ mesh, beside: listing[i] }];
  });

  // ---------------------------------------------------------------- the trace
  // The run as one term, on a wall behind the graph. Each path hangs in a
  // column in run order; the terms that own the paths grow above them.
  const wall = new THREE.Group();
  wall.position.set(0, 5.4, -9.4);
  wall.rotation.x = -0.5;
  scene.add(wall);
  wall.updateMatrixWorld();
  const columns = [-8.6, -4.6, -0.6, 3.4, 7.6],
    ROW = 0.68;
  const [CALL, BACK, AGAIN, END] = [
    stepOf("two/entry_count"),
    stepOf("main/pp6"),
    stepOf("one/entry_count"),
    stepOf("main/pp7"),
  ];
  const TERMS = [
    { name: "Root t₀", who: "main", x: -8.6, y: 1.7, kids: [], steps: range(0, CALL) },
    { name: "Call t₁  n = 2", who: "two", x: -4.6, y: 2.7, kids: [0], steps: range(CALL, BACK) },
    { name: "Resume t₂", who: "main", x: -1.6, y: 4.5, kids: [0, 1], steps: range(BACK, AGAIN) },
    { name: "Call t₃  n = 1", who: "one", x: 3.4, y: 5.6, kids: [2], steps: range(AGAIN, END) },
    { name: "Resume t₄", who: "main", x: 6.4, y: 7.4, kids: [2, 3], steps: range(END) },
  ];
  const link = (from, to, color) => {
    const way = to.clone().sub(from),
      length = way.length();
    const geometry = new THREE.CylinderGeometry(0.05, 0.05, 1, 8);
    geometry.translate(0, 0.5, 0);
    const mesh = new THREE.Mesh(geometry, solid(color));
    mesh.position.copy(from);
    mesh.quaternion.setFromUnitVectors(V(0, 1, 0), way.normalize());
    mesh.grow = (o) => {
      mesh.scale.set(1, Math.max(0.001, length * o), 1);
      mesh.visible = o > 0.01;
    };
    wall.add(mesh);
    return mesh;
  };
  const terms = TERMS.map(({ name, who, x, y, kids, steps }, i) => {
    const place = V(x, y, 0);
    const card = text(name, { height: 0.85, color: "#ffffff", fill: css(COLOR[who]), pad: 16 });
    card.position.set(x, y, 0.2);
    wall.add(card);
    const links = kids.map((k) => link(place, V(TERMS[k].x, TERMS[k].y, 0), 0x7d8789));
    links.push(link(place, V(columns[i], 0.2, 0), COLOR[who]));
    const leaves = steps.map((step, k) => {
      const [key, , store] = run[step];
      const shown = store === "start" ? "" : ` ${store.replace("returns ", "→")}`;
      const leaf = text(key.split("/")[1] + shown, {
        height: 0.52,
        color: css(COLOR[who]),
        fill: "#ffffff",
        pad: 8,
      });
      wall.add(leaf);
      const start = wall.worldToLocal(
        nodes[key.replace("one/", "two/")].home.clone().add(V(-1.3, 0.9, 0)),
      );
      return { leaf, step, start, end: V(columns[i], -k * ROW, 0.2) };
    });
    return { card, links, leaves, born: steps[0] };
  });
  const traceState = document.getElementById("trace-state");
  const stackAt = (step) =>
    step >= CALL && step < BACK
      ? "return to pp6"
      : step >= AGAIN && step < END
        ? "return to pp7"
        : "empty";

  // ---------------------------------------------------------------- collecting
  // The stores of all traces that end at the loop head, then grouped by context.
  const ledger = new THREE.Group();
  ledger.position.set(0, 5.6, -9.4);
  ledger.rotation.x = -0.55;
  scene.add(ledger);
  const ledgerRow = (words, y, color) => {
    const parts = [
      [words, -3.75],
      ["{", -3.2],
    ].map(([string, right]) => {
      const mesh = text(string, { height: 0.72, color: css(color) });
      mesh.position.set(right - mesh.width / 2, y, 0);
      return mesh;
    });
    const close = text("}", { height: 0.72, color: css(color) });
    ledger.add(...parts, close);
    return { parts: [...parts, close], close, y };
  };
  const ledgerX = (k) => -1.95 + k * 2.5;
  const collected = ledgerRow("𝒞(pp1) =", 4.6, COLOR.main);
  const grouped = {
    two: ledgerRow("𝒜(pp1, n=2) =", 2.7, COLOR.two),
    one: ledgerRow("𝒜(pp1, n=1) =", 0.8, COLOR.one),
  };
  const entries = run
    .flatMap(([key, , label], step) => (key.endsWith("/pp1") ? [{ key, label, step }] : []))
    .map(({ key, label, step }, k, all) => {
      const copy = key.split("/")[0],
        place = all.slice(0, k).filter((e) => e.key === key).length;
      const card = (color) => {
        const mesh = text(label, { height: 0.6, color: "#ffffff", fill: css(color), pad: 10 });
        mesh.renderOrder = 2;
        ledger.add(mesh);
        return mesh;
      };
      const first = card(COLOR.main),
        second = card(COLOR[copy]);
      const from = V(ledgerX(k), collected.y, 0.02);
      first.position.copy(from);
      collected.close.position.set(ledgerX(k) + 1.35, collected.y, 0);
      grouped[copy].close.position.set(ledgerX(place) + 1.35, grouped[copy].y, 0);
      return { step, first, second, from, to: V(ledgerX(place), grouped[copy].y, 0.02) };
    });

  // ---------------------------------------------------------------- abstract values
  // Three descriptions and the numbers they stand for, on the wall behind the graph.
  const examples = new THREE.Group();
  examples.position.set(0, 5.6, -9.4);
  examples.rotation.x = -0.55;
  scene.add(examples);
  const exampleParts = [
    ["[0,2]", (v) => v >= 0 && v <= 2],
    ["[0,+∞]", (v) => v >= 0],
    ["2ℤ", (v) => v % 2 === 0],
  ].map(([description, holds], k) => {
    const y = 4.6 - k * 2.3,
      at = (v) => -0.6 + v * 1.12;
    const name = text(description, {
      height: 1.05,
      color: "#ffffff",
      fill: css(COLOR.two),
      pad: 14,
    });
    name.position.set(-6.8 - name.width / 2, y, 0);
    const parts = range(-4, 7).flatMap((v) => {
      const inside = holds(v),
        digit = text(`${v}`.replace("-", "−"), {
          height: 0.62,
          color: inside ? css(COLOR.two) : "#8d9698",
        });
      digit.position.set(at(v), y, 0.02);
      if (!inside) return [digit];
      const mark = ring(COLOR.two, 1.02);
      mark.position.set(at(v), y, 0);
      return [digit, mark];
    });
    for (const [x, v] of [
      [at(-4) - 0.95, -6],
      [at(6) + 0.95, 8],
    ]) {
      const more = text("…", { height: 0.8, color: holds(v) ? css(COLOR.two) : "#8d9698" });
      more.position.set(x, y, 0.02);
      parts.push(more);
    }
    examples.add(name, ...parts);
    return { name, parts };
  });

  // ---------------------------------------------------------------- the obligations
  // World position of a value on a variable's number line.
  const laneSpot = (key, name, value) =>
    spot(key, laneX(value), 0.37, nodes[key].rows.find((x) => x.name === name).z);
  const traveller = (from, to, color = COLOR.value, radius = 0.2, lift = 1.8) => {
    const marble = ball(radius, color);
    scene.add(marble);
    return (u, o) => {
      marble.position.lerpVectors(from, to, u);
      marble.position.y += Math.sin(Math.PI * u) * lift;
      marble.scale.setScalar(Math.max(0.001, o));
      marble.visible = o > 0.01;
    };
  };
  const OTHER = 3;
  const duties = [
    {
      equation: "σ(entry_main) ⊒ init",
      sign: spot("main/entry_main", 1.4, 2.6),
      marks: ["main/entry_main"],
      from: null,
      movers: ["a", "b"].flatMap((name) =>
        ANY.map((v) => {
          const end = laneSpot("main/entry_main", name, v);
          return traveller(end.clone().add(V(0, 3.4, 0)), end, 0x7d8789, 0.13, 0);
        }),
      ),
    },
    {
      equation: "σ(pp1) ⊒ ⟦i := i + 1⟧ σ(pp2)",
      sign: spot("two/pp0", 0, 2, -0.8),
      marks: ["two/pp1"],
      from: "two/pp2",
      movers: [
        ["n", 2, 2],
        ["i", 0, 1],
      ].map(([x, from, to], lane) =>
        traveller(laneSpot("two/pp2", x, from), laneSpot("two/pp1", x, to), PAIR[lane]),
      ),
    },
    {
      equation: "σ(entry) ⊒ enter σ(pp5)",
      sign: V(1, 4.2, -7.5),
      marks: ["two/entry_count"],
      from: "main/pp5",
      movers: [
        traveller(spot("main/pp5", 3.3, 0.37), laneSpot("two/entry_count", "n", 2), COLOR.first),
      ],
    },
    {
      equation: "σ(pp6) ⊒ combine σ(pp5) σ(exit)",
      sign: V(1, 4.6, -5),
      marks: ["main/pp6"],
      from: "main/pp5",
      movers: [
        traveller(laneSpot("main/pp5", "b", OTHER), laneSpot("main/pp6", "b", OTHER), COLOR.second),
        traveller(laneSpot("two/exit_count", "i", 2), laneSpot("main/pp6", "a", 2), COLOR.first),
      ],
    },
    {
      equation: "every call gets a context",
      sign: spot("one/entry_count", -4, 4.4),
      marks: ["one/entry_count"],
      from: "main/pp6",
      movers: [],
    },
  ];
  for (const duty of duties) {
    duty.banner = billboard(
      text(duty.equation, { height: 0.62, color: "#ffffff", fill: css(COLOR.value), pad: 18 }),
    );
    duty.banner.position.copy(duty.sign);
    duty.banner.renderOrder = 5;
    scene.add(duty.banner);
  }
  // The call waits in mid-air until its context picks one of the copies.
  const caller = ball(0.24, COLOR.one),
    question = billboard(
      text("which copy?", { height: 0.6, color: css(COLOR.one), fill: "#ffffff", pad: 12 }),
    );
  const waiting = V(7, 4.2, -5);
  scene.add(caller, question);
  const dutyItems = [...document.querySelectorAll("#obligations li")];

  // ---------------------------------------------------------------- the solver
  const solve = FILM.solve,
    history = {};
  solve.forEach((s, i) => {
    if (!s.set || !s.value) return;
    history[s.set] ??= [];
    history[s.set].push({ step: i, value: s.value });
  });
  const variables = (key) => (key.startsWith("main/") ? ["a", "b"] : ["n", "i"]);
  const describe = (key, value) =>
    value
      ? variables(key)
          .map((x) => `${x}=${value[x]}`)
          .join(" ") + (key.endsWith("exit_count") ? ` ret=${value["#ret"]}` : "")
      : "⊥";
  const pointName = (key) => {
    const [copy, point] = key.split("/");
    return (
      point.split("_")[0] +
      (copy === "two" ? "₂" : copy === "one" ? "₁" : point.includes("_") ? " of main" : "")
    );
  };
  // What the solver knows after each step: who is being evaluated, who lost
  // its stability, and how often each equation was evaluated.
  const known = { "main/exit_main": { visits: 1, busy: true, stale: false } };
  const states = solve.map((s) => {
    const touch = (keys, change) =>
      keys?.forEach((k) => {
        known[k] = change(known[k] ?? { visits: 0, busy: false, stale: false });
      });
    touch(s.done, (k) => ({ ...k, busy: false }));
    touch(s.stable_remove, (k) => ({ ...k, stale: true }));
    touch(s.eq, (k) => ({ visits: k.visits + 1, busy: true, stale: false }));
    if (s.seed) known[`${s.seed}/seed`] = { visits: 1, busy: false, stale: false };
    return { ...known };
  });
  const loopHead = (key) => (history[key]?.length ?? 0) > 2;
  // Seconds each step takes; the interesting ones take longer.
  const pace = solve.map((s) =>
    s.ask ? (s.eq ? 0.6 : 0.45) : s.seed ? 1.4 : loopHead(s.set) ? 2.6 : 1,
  );
  const begins = pace.map((_, i) => 1 + pace.slice(0, i).reduce((a, b) => a + b, 0));
  const solveEnds = begins.at(-1) + pace.at(-1);
  const stepAt = (clock) => {
    if (clock < begins[0]) return -1 + clock / begins[0];
    const i = begins.findLastIndex((b) => b <= clock);
    return i + Math.min(1, (clock - begins[i]) / pace[i]);
  };
  // Every unknown holds its own value: its tile prints it, and its own lattice
  // rises when it changes. Only the part around 0, 1 and 2 is drawn. An infinite bound is drawn at -2 or 4;
  // dashed lines skip infinitely many elements.
  const perch = (l, h) => V((l + h - 2) * 1.95, (h - l) * 1.5, 0);
  const FLOORLESS = V(0, -2.1, 0);
  const boardSpot = (interval) => {
    if (!interval) return FLOORLESS.clone();
    if (interval === "⊤") return perch(-2, 4);
    const [l, h] = interval.slice(1, -1).split(",");
    return perch(l.includes("∞") ? -2 : Number(l), h.includes("∞") ? 4 : Number(h));
  };
  const CELLS = [
    "[0,0]",
    "[1,1]",
    "[2,2]",
    "[0,1]",
    "[1,2]",
    "[0,2]",
    "[-∞,0]",
    "[-∞,1]",
    "[-∞,2]",
    "[0,+∞]",
    "[1,+∞]",
    "[2,+∞]",
    "⊤",
  ];
  const BELOW = [
    ["", "[0,0]"],
    ["", "[1,1]"],
    ["", "[2,2]"],
    ["[0,0]", "[0,1]"],
    ["[1,1]", "[0,1]"],
    ["[1,1]", "[1,2]"],
    ["[2,2]", "[1,2]"],
    ["[0,1]", "[0,2]"],
    ["[1,2]", "[0,2]"],
    ["[-∞,0]", "[-∞,1]"],
    ["[-∞,1]", "[-∞,2]"],
    ["[2,+∞]", "[1,+∞]"],
    ["[1,+∞]", "[0,+∞]"],
  ];
  const FAR = [
    ["[0,0]", "[-∞,0]"],
    ["[0,1]", "[-∞,1]"],
    ["[0,2]", "[-∞,2]"],
    ["[2,2]", "[2,+∞]"],
    ["[1,2]", "[1,+∞]"],
    ["[0,2]", "[0,+∞]"],
    ["[-∞,2]", "⊤"],
    ["[0,+∞]", "⊤"],
  ];
  const strokes = (pairs, material) => {
    const geometry = new THREE.BufferGeometry().setFromPoints(
      pairs.flatMap((pair) => pair.map((x) => boardSpot(x))),
    );
    const lines = new THREE.LineSegments(geometry, material);
    lines.computeLineDistances();
    return () => new THREE.LineSegments(geometry, material);
  };
  const diagram = [
    strokes(BELOW, new THREE.LineBasicMaterial({ color: tint(0x7b8688) })),
    strokes(
      FAR,
      new THREE.LineDashedMaterial({ color: tint(0x7b8688), dashSize: 0.22, gapSize: 0.18 }),
    ),
  ];
  // Only one lattice is up at a time, so one set of names is enough.
  const legend = new THREE.Group();
  for (const cell of ["", ...CELLS]) {
    const name = text(cell || "⊥", { height: 0.78, color: "#3c4446", fill: "#e4e7e6", pad: 2 });
    name.position.copy(boardSpot(cell)).add(V(0, -0.62, 0.02));
    const dot = ball(0.15, 0x7b8688);
    dot.castShadow = false;
    dot.position.copy(boardSpot(cell));
    legend.add(name, dot);
  }
  // At a loop head, an arc records each jump of the loop counter.
  const jumpsOf = (key) =>
    history[key].map(({ step, value }, k) => {
      const from = boardSpot(history[key][k - 1]?.value.i),
        to = boardSpot(value.i),
        grows = to.y > from.y;
      const across = to.clone().sub(from),
        bulge = V(-across.y, across.x, 0)
          .normalize()
          .multiplyScalar(k ? 1.5 : 0.5);
      const curve = new THREE.QuadraticBezierCurve3(
        from,
        from
          .clone()
          .lerp(to, 0.5)
          .add(bulge)
          .add(V(0, 0, 0.4)),
        to,
      );
      const material = solid(k === 0 ? COLOR.value : grows ? COLOR.bad : COLOR.good, 0.999);
      const tube = new THREE.Mesh(new THREE.TubeGeometry(curve, 40, 0.09, 8), material);
      const word =
        k > 0 &&
        text(grows ? "widen" : "narrow", {
          height: 0.7,
          color: "#ffffff",
          fill: css(grows ? COLOR.bad : COLOR.good),
          pad: 8,
        });
      if (word)
        word.position
          .copy(curve.getPoint(0.5))
          .add(V((Math.sign(bulge.x) * word.width) / 2, 0, 0.3));
      return {
        meshes: word ? [tube, word] : [tube],
        show: (solving, lift) => {
          const o = during(solving, step + 0.35, step + 0.85);
          tube.geometry.setDrawRange(0, Math.floor(o * 40) * 48);
          tube.visible = o > 0.01;
          if (word) word.fade(during(o, 0.6, 1) * lift);
        },
      };
    });
  // A lattice floats behind the graph, above the column of its point.
  const raised = (key) =>
    V(clamp(nodes[key].home.x + (key.startsWith("one/") ? SHIFT.x : 0), -2.6, 13), 4.2, -10);
  const lattices = Object.fromEntries(
    Object.entries(nodes).map(([key, node]) => {
      const group = new THREE.Group();
      const jumps = loopHead(key) ? jumpsOf(key) : [];
      const beads = variables(key).map((name, i) => {
        const bead = ball(0.34, node.color),
          letter = text(name, { height: 0.8, color: "#ffffff" });
        bead.castShadow = false;
        letter.position.z = 0.4;
        bead.add(letter);
        return { name, bead, side: i ? 1 : -1 };
      });
      group.add(
        ...diagram.map((lines) => lines()),
        ...jumps.flatMap((j) => j.meshes),
        ...beads.map((b) => b.bead),
      );
      scene.add(group);
      group.rotation.x = -0.95;
      const low = spot(key, 1.6, 0.5),
        high = raised(key);
      // `lift` runs from 0, hidden in the tile, to 1, up above the graph.
      const pose = ({ lift, solving, before, after, change }) => {
        group.visible = lift > 0.01;
        if (!group.visible) return;
        group.position.lerpVectors(low, high, lift);
        group.scale.setScalar(0.78 * lift);
        for (const { name, bead, side } of beads)
          bead.position
            .lerpVectors(boardSpot(before?.[name]), boardSpot(after?.[name]), change)
            .add(V(side * 0.36, 0, 0.25));
        for (const j of jumps) j.show(solving, lift);
      };
      return [key, { group, pose }];
    }),
  );
  // The values each point takes, printed on its tile.
  const prints = Object.fromEntries(
    Object.entries(history).map(([key, changes]) => [
      key,
      changes.map(({ value }) =>
        variables(key).map((name, i) => {
          const line = flat(
            text(`${name} = ${value[name]}`, { height: 0.76, color: css(nodes[key].color) }),
          );
          line.position.set(-0.2 + line.width / 2, 0.19, (i - 0.5) * 0.66);
          nodes[key].group.add(line);
          return line;
        }),
      ),
    ]),
  );
  // The new value is written above the enlarged lattice.
  const notes = solve.map((s) => {
    if (!s.set) return null;
    const note = billboard(
      text(`${pointName(s.set)}: ${describe(s.set, s.value)}`, {
        height: 0.62,
        color: "#ffffff",
        fill: css(nodes[s.set].color),
        pad: 10,
      }),
    );
    note.position.copy(raised(s.set)).add(V(0, 4.7, -6.5));
    note.renderOrder = 6;
    scene.add(note);
    return note;
  });
  // Marks where the solver works; the question mark shows while it asks.
  const marker = ball(0.42, COLOR.solver),
    asks = billboard(text("?", { height: 0.8, color: "#ffffff" }));
  asks.renderOrder = 7;
  asks.material.depthTest = false;
  scene.add(marker, asks);
  const seedToken = ball(0.24, COLOR.solver);
  scene.add(seedToken);
  const markerSpot = (key) => spot(key, -0.9, 0.8);
  const solverState = document.getElementById("solver-state");
  const narrate = (s) => {
    if (!s) return "Every value starts at ⊥.\nWhat holds at the exit of main?";
    if (s.ask)
      return (
        `${pointName(s.from)} asks ${pointName(s.ask)}` +
        (s.wpoint_add
          ? "\nA cycle: widen here from now on"
          : s.eq
            ? ""
            : "\nno new evaluation needed")
      );
    if (s.seed)
      return `${FILM.seeds[s.seed].act.replace("enter", "calling")}\nopens the context n = ${s.seed === "two" ? 2 : 1}`;
    const i = history[s.set]?.findIndex((h) => solve[h.step] === s),
      before = history[s.set]?.[i - 1]?.value;
    if (s.stable_remove && before)
      return `${pointName(s.set)}: ${before.i} ${s.answer.i === s.value.i ? "narrows" : "widens"} to ${s.value.i}\n${s.stable_remove.map(pointName).join(" and ")} must be redone`;
    if (s.stable_remove)
      return `${pointName(s.set)} := ${describe(s.set, s.value)}\n${s.stable_remove.map(pointName).join(" and ")} must be redone`;
    return `${pointName(s.set)} ${s.value ? ":=" : "stays"} ${describe(s.set, s.value)}`;
  };

  // The equation system as text, one list for each scene that shows it.
  const tight = (act) => act.replace(/\s*([:=<+]+)\s*/g, "$1");
  const local = (key, copy) =>
    key.startsWith(copy) ? key.split("/")[1].split("_")[0] : pointName(key);
  const system = ["main", "two", "one"].flatMap((copy) => {
    const seed = FILM.seeds[copy],
      rows = (copy === "main" ? mainPoints : countPoints).map((p) => {
        const parts = FILM.equations[`${copy}/${p}`];
        const right = parts
          .map(
            ({ act, from }) =>
              `⟦${tight(act)}⟧${from.length > 1 ? `(${from.map((k) => local(k, copy)).join(", ")})` : local(from[0], copy)}`,
          )
          .join(" ⊔ ");
        return {
          key: `${copy}/${p}`,
          left: p.split("_")[0],
          right: right || (p === "entry_main" ? "init" : p === "entry_count" ? "seed" : "⊥"),
        };
      });
    return seed
      ? [
          {
            key: `${copy}/seed`,
            left: "seed",
            right: `⟦${tight(seed.act)}⟧${seed.from[0].split("/")[1]}`,
          },
          ...rows,
        ]
      : rows;
  });
  const sheets = [...document.querySelectorAll(".equations")].map((list) =>
    system.map(({ key, left, right }, i) => {
      const copy = key.split("/")[0];
      if (copy !== system[i - 1]?.key.split("/")[0]) {
        const head = document.createElement("h3");
        head.className = copy;
        head.textContent =
          copy === "main" ? "main" : `count, n = ${copy === "two" ? "2 (₂)" : "1 (₁)"}`;
        list.append(head);
      }
      const row = document.createElement("div"),
        cells = ["count", "side", "value"].map((name) => {
          const cell = document.createElement("span");
          cell.className = name;
          return cell;
        });
      cells[1].textContent = `${left} ⊒ ${right}`;
      row.append(...cells);
      list.append(row);
      return { key, row, count: cells[0], value: cells[2] };
    }),
  );
  const setClass = (element, name) => {
    if (element.className !== name) element.className = name;
  };
  const reveal = (element) => {
    const list = element.parentElement;
    if (list.scrollHeight > list.clientHeight + 2)
      list.scrollTop = element.offsetTop - list.clientHeight / 2;
  };
  let revealed = null;

  // ---------------------------------------------------------------- verdicts
  const sign = (words, color, height = 0.62) => {
    const group = new THREE.Group();
    const face = text(words, {
      height,
      color: "#ffffff",
      fill: css(color),
      pad: 26,
      font: "800 58px Archivo, sans-serif",
    });
    face.position.y = 1.35;
    const pole = box(0.07, 1.1, 0.07, solid(0x3c4446, 0.999));
    pole.position.y = 0.5;
    group.add(face, pole);
    group.face = face;
    group.fade = (o) => {
      face.fade(o);
      pole.material.opacity = o * 0.999;
      group.visible = o > 0.01;
    };
    scene.add(group);
    return group;
  };
  const signs = ["merged", "split"].map((which) =>
    FILM[which].checks.map((check) => {
      const s = sign(`${check.condition}  ${check.verdict}`, VERDICT[check.verdict]);
      s.position.copy(spot(`main/${check.point}`)).add(V(4.6, 0.1, -0.2));
      return s;
    }),
  );

  // ---------------------------------------------------------------- camera
  // One entry per scene: keyframes [progress within the scene, camera, target].
  const shots = [
    [[0, V(0, 5.2, 18.5), V(0, 3.9, 0)]],
    [[0, V(0, 5.2, 18.5), V(0, 3.9, 0)]],
    [[0, V(0.2, 24, 15.5), V(0.4, 0, 0.2)]],
    [[0, V(-1.4, 22, 19), V(0.6, 0, 0.4)]],
    [
      [0, V(-1, 21, 27), V(0.4, 3, -3.6)],
      [1, V(1.6, 22, 30.5), V(0.2, 4.6, -3.6)],
    ],
    [[0, V(0, 20, 27), V(0, 4.8, -4.6)]],
    [
      [0, V(0, 20, 27), V(0, 4.8, -4.6)],
      [0.38, V(0, 20, 27), V(0, 4.8, -4.6)],
      [0.55, V(0.8, 19.5, 22), V(0.4, 0.2, 0.2)],
    ],
    [[0, V(4.9, 28, 32), V(3.9, 0.4, 0.6)]],
    // The equations range over the whole split graph, so every copy stays in view.
    [[0, V(5.3, 36, 23), V(5.3, 0, 0.2)]],
    [[0, V(5.3, 36, 23), V(5.3, 0, 0.2)]],
    [[0, V(5.2, 38.5, 20), V(5.2, 2.5, -3.6)]],
    [[0, V(13, 10, 10), V(5.4, 0.6, -1.6)]],
    [[0, V(4.6, 25, 33.5), V(5.2, 0.5, 0.4)]],
    [
      [0, V(0, 5.6, 20.5), V(0, 4.4, 0)],
      [0.02, V(0, 5.6, 20.5), V(0, 4.4, 0)],
      [0.14, V(0, 7.6, 25.5), V(0, 6.7, 0)],
    ],
  ];
  const shotAt = (scene, u) => {
    const keys = shots[scene],
      k = Math.max(
        0,
        keys.findLastIndex(([v]) => v <= u),
      ),
      from = keys[k],
      to = keys[Math.min(k + 1, keys.length - 1)];
    const f = to === from ? 0 : during(u, from[0], to[0]);
    return [from[1].clone().lerp(to[1], f), from[2].clone().lerp(to[2], f)];
  };
  const last = shots.length - 1;
  const pointer = { x: 0, y: 0 };
  addEventListener("pointermove", (e) => {
    pointer.x = e.clientX / innerWidth - 0.5;
    pointer.y = e.clientY / innerHeight - 0.5;
  });
  let fit = 1;
  const nav = document.querySelector(".site-nav");
  const frameBeside = (card) => {
    const w = canvas.clientWidth,
      h = canvas.clientHeight,
      phone = w <= 800;
    // The caption covers the left (or, on phones, the bottom); centre the scene in what is left.
    if (phone) camera.setViewOffset(w, h, 0, h * 0.24, w, h);
    else camera.setViewOffset(w, h, -card / 2, 0, w, h);
    fit = clamp(1.4 / ((phone ? w : w - card) / h), 0.95, 3.2);
    scene.fog.near = 50 * fit;
    scene.fog.far = 95 * fit;
  };
  const resize = () => {
    document.documentElement.style.setProperty(
      "--nav",
      `${innerWidth <= 800 ? 0 : nav.offsetHeight}px`,
    );
    const w = canvas.clientWidth,
      h = canvas.clientHeight;
    renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
    renderer.setSize(w, h, false);
    camera.aspect = w / h;
  };
  addEventListener("resize", resize);
  resize();

  // ---------------------------------------------------------------- one frame
  const STEPS = 1,
    RUN = 3,
    TRACE = 4,
    COLLECT = 5,
    SETS = 6,
    DUTIES = 8,
    SYSTEM = 9,
    SOLVER = 10,
    CLOSING = 13;
  // The film time T at which each scene rests.
  const REST = [0, 0.1, 1, 2, 3, 3.55, 4, 5, 6, 7, 8, 9, 10, 11];
  const setText = (element, string) => {
    if (element.textContent !== string) element.textContent = string;
  };
  const pose = ({ T, scene: resting, onward, inner }, seconds, clock) => {
    // At the end the graph makes way for the source again.
    const stays = 1 - during(T, 10.1, 10.55);
    const drawn = during(T, 0.12, 0.6) * stays;
    const split = during(T, 4.3, 5);
    const described =
      during(inner[SETS], 0.5, 0.62) * (1 - during(T, 5.35, 5.75)) + during(T, 8.15, 8.5);
    const runFades = 1 - during(T, 2.25, 2.6);
    const traceStep = mix(-0.6, run.length - 0.3, inner[TRACE]);
    const firstRun = inner[RUN] * (run.length - 1);
    const visited = (step) =>
      T < 2.9
        ? (T > 1.2 ? during(firstRun, step - 0.3, step) : 0) * runFades
        : during(traceStep, step - 0.3, step);
    // The analyzer never sees the run, so the marbles leave while it works.
    const concrete = 1 - during(T, 5.35, 5.6) + during(T, 8.5, 8.9);
    const duty = inner[DUTIES] * duties.length;
    const total = duty - 4;
    const solving = stepAt(clock);
    frameBeside(mix(420, 490, during(T, 6.3, 6.9) * (1 - during(T, 8.2, 8.8))));
    const secondCopy = during(T, 4.3, 4.5);
    const written = clamp(inner[SYSTEM] / 0.92) * (system.length + 0.5);
    const dutyFade = during(T, 5.8, 6) * (1 - during(T, 6.2, 6.5));
    const working = during(T, 7.5, 7.9) * (1 - during(T, 8.1, 8.45));

    const spread = during(inner[CLOSING], 0.02, 0.14),
      room = during(inner[CLOSING], 0.48, 0.58),
      rows = listingRows(spread, room),
      sheetHeight = rows[0] + 1.1;
    sheet.material.opacity = 0.999 * (1 - during(T, 0.15, 0.6) + during(T, 10.4, 10.7));
    sheet.scale.y = sheetHeight / 8.6;
    sheet.position.y = sheetHeight / 2 - 0.5;
    sheet.visible = sheet.material.opacity > 0.01;
    lines.forEach(({ mesh, home, end }, i) => {
      const go =
        during(T, 0.15 + i * 0.022, 0.7 + i * 0.022) *
        (1 - during(T, 10.25 + i * 0.02, 10.7 + i * 0.02));
      if (end) {
        mesh.position.lerpVectors(home, end, go);
        mesh.position.y += Math.sin(Math.PI * go) * 2;
        mesh.rotation.x = (-Math.PI / 2) * go;
        mesh.scale.setScalar(mix(1, 0.58, go));
      } else mesh.position.copy(home);
      if (T > 10.95) mesh.position.y = rows[listing.indexOf(mesh)];
      mesh.fade(
        end
          ? 1 - during(T, 1.12, 1.3) + during(T, 10.2, 10.35)
          : 1 - during(T, 0.15, 0.45) + during(T, 10.5, 10.8),
      );
    });
    added.forEach((mesh, i) => {
      mesh.position.y = rows[lines.length - 1 + i];
      mesh.fade(room);
    });
    for (const { row, brace, value } of notations) {
      const start = isNew(row) ? 0.6 : 0.12 + row * 0.008,
        o = during(inner[CLOSING], start, start + 0.06);
      brace.position.y = rows[row] - 0.33;
      value.position.y = rows[row] - 0.6;
      brace.fade(o);
      value.fade(o);
    }
    answers.forEach(({ mesh, beside }, i) => {
      mesh.position.set(0.95 + mesh.width / 2, beside.position.y, 0.05);
      mesh.fade(during(inner[CLOSING], ANSWER_AT[i], ANSWER_AT[i] + 0.1));
    });

    const leaves = 1 - during(inner[SETS], 0.4, 0.5);
    exampleParts.forEach(({ name, parts }, k) => {
      name.fade(during(T, 3.68 + k * 0.08, 3.8 + k * 0.08) * leaves);
      for (const part of parts)
        part.fade(during(inner[SETS], 0.04 + k * 0.09, 0.1 + k * 0.09) * leaves);
    });

    // The source scene of pstep, on the sheet of the title.
    const stepping =
      resting === 0
        ? during(onward, 0.5, 0.95)
        : resting === STEPS
          ? 1 - during(onward, 0, 0.15)
          : 0;
    const progress = inner[STEPS] * (sourceRun.length - 1),
      hopping = Math.min(Math.floor(progress), sourceRun.length - 2),
      standing = Math.round(progress);
    const lineY = (k) => lines[sourceRun[k].line].home.y;
    cursor.position.y = mix(
      lineY(hopping),
      lineY(hopping + 1),
      during(progress - hopping, 0.35, 0.65),
    );
    cursor.material.opacity = stepping;
    cursor.visible = stepping > 0.01;
    for (const heading of headings) heading.fade(stepping);
    stores.forEach((mesh, k) => {
      mesh.fade(k === standing ? stepping : 0);
    });
    nobody.fade(sourceRun[standing].frame === undefined ? stepping : 0);
    for (const { from, to, parts } of frames) {
      const pushed = during(progress, from - 0.65, from - 0.3),
        popped = during(progress, to - 0.65, to - 0.3);
      for (const { mesh, y } of parts) {
        mesh.position.y = y - (1 - pushed + popped) * 0.9;
        mesh.fade(pushed * (1 - popped) * stepping);
      }
    }

    // Every trace drops its last store on the point where it ends.
    const dropping = (inner[COLLECT] / 0.46) * run.length;
    const landed = (step) => during(dropping, step, step + 0.9);
    const gathered = (step) => 1 - during(T, 3.2, 3.45) + (T > 3.45 ? landed(step) : 0);
    const collecting = during(T, 3.4, 3.55) * (1 - during(T, 3.56, 3.64)),
      sorting = during(inner[COLLECT], 0.56, 0.78);
    for (const part of collected.parts) part.fade(collecting);
    for (const { parts } of Object.values(grouped))
      for (const part of parts) part.fade(collecting * during(inner[COLLECT], 0.54, 0.6));
    for (const { step, first, second, from, to } of entries) {
      first.fade(collecting * landed(step));
      second.position.lerpVectors(from, to, sorting);
      second.fade(collecting * during(inner[COLLECT], 0.55, 0.57));
    }

    // The lattice of the last updated point is enlarged; the one before it returns.
    const updates = solve.flatMap((s, i) => (s.set && i <= solving ? [i] : [])),
      updated = updates.at(-1) ?? -1,
      focus = solve[updated]?.set,
      came = solve[updates.at(-2)]?.set,
      arrive = during(solving - updated, 0, 0.3);
    for (const [key, node] of Object.entries(nodes)) {
      const owner = key.split("/")[0],
        one = owner === "one",
        changes = history[key] ?? [];
      const shown = drawn * (one ? secondCopy : 1);
      node.group.visible = shown > 0.01;
      node.group.scale.setScalar(Math.max(0.001, shown));
      node.group.position.copy(node.home);
      if (one) node.group.position.addScaledVector(SHIFT, split);
      const inDuty =
        duties.reduce(
          (o, d, k) =>
            (d.marks.includes(key)
              ? during(duty, k + 0.2, k + 0.35)
              : k === 1 && d.from === key
                ? during(duty, k + 0.02, k + 0.15)
                : 0) || o,
          0,
        ) * dutyFade;
      // In the solver's scene the tile prints the value the solver has so far.
      const at = changes.findLastIndex(({ step }) => step <= solving),
        change = changes[at],
        previous = changes[at - 1]?.value;
      const update = change ? during(solving - change.step, 0.35, 0.85) : 0;
      const inSolver = T > 7.2 && T < 8.5,
        leaving = during(T, 8.1, 8.45);
      const marked = inSolver ? leaving : clamp(described + inDuty);
      const lift = key === focus ? (came === key ? 1 : arrive) : key === came ? 1 - arrive : 0;
      lattices[key].pose({
        lift: lift * working,
        solving,
        before: previous,
        after: change?.value,
        change: update,
      });
      for (const row of node.rows) {
        row.letter.fade(1 - marked);
        row.descriptions[0].fade(marked * (1 - split));
        row.descriptions[1].fade(marked * split);
        for (const { mesh, was, is } of row.rings) mesh.fade(marked * mix(was, is, split));
        row.lane.visible = T > 1.3 && !(T > 6.6 && T < 8.4);
        for (const { marble, step: k, y, rim } of row.marbles) {
          const o = visited(k) * concrete * gathered(k);
          marble.position.y = y + (T > 3.45 ? (1 - landed(k)) * 3 : 0);
          rim?.fade(collecting * during(inner[COLLECT], 0.5, 0.58));
          marble.visible = o > 0.01;
          marble.scale.setScalar(Math.max(0.001, o));
        }
      }
      prints[key]?.forEach((lines, k) => {
        const o = k === at ? update : k === at - 1 ? 1 - update : 0;
        for (const line of lines) line.fade(o * working);
      });
      node.bottom.fade(at < 1 ? working * (at < 0 ? 1 : 1 - update) : 0);
      const status = states[Math.floor(solving)]?.[key],
        turn = system.findIndex((e) => e.key === key);
      const writing =
        T > 6.5 && T < 7.5
          ? during(written, turn - 0.2, turn + 0.2) * (1 - during(written, turn + 0.9, turn + 1.3))
          : 0;
      node.slab.material.color
        .copy(tint(COLOR.tile))
        .lerp(
          tint(status?.stale ? 0xffa24d : 0xc99bea),
          status?.stale || status?.busy ? working : writing,
        );
      if (key === "two/pp1") node.slab.material.color.lerp(tint(0xffd98a), collecting);
    }
    for (const { marble, step, rim } of guests) {
      const o = visited(step) * (1 - during(T, 4.3, 4.45)) * gathered(step);
      marble.position.y = 0.37 + (T > 3.45 ? (1 - landed(step)) * 3 : 0);
      rim.fade(collecting * during(inner[COLLECT], 0.5, 0.58));
      marble.visible = o > 0.01;
      marble.scale.setScalar(Math.max(0.001, o));
    }
    const wiresIn = during(T, 0.85, 1.1) * stays;
    for (const w of wires.main) w.fade(wiresIn);
    for (const w of wires.two) w.fade(wiresIn);
    for (const w of wires.merged) w.fade(wiresIn * (1 - during(T, 4.2, 4.45)));
    for (const w of wires.one) w.fade(during(T, 4.8, 5) * stays);
    const asking = solve[Math.floor(solving)];
    chips.forEach(({ chip, target, sources }) => {
      const turn = system.findIndex((e) => e.key === target),
        asked = asking?.ask && asking.from === target && sources.includes(asking.ask);
      // The solver's scene shows only the edge it follows.
      chip.fade(
        during(written, turn, turn + 0.5) * (1 - during(T, 7.4, 7.8)) + (asked ? working : 0),
      );
      chip.material.color.set(0xffffff).lerp(tint(0xc99bea), asked ? working : 0);
    });
    plateTwo.fade(split * stays);
    plateOne.fade(split * stays);
    plateOne.position.copy(plateTwo.position).addScaledVector(SHIFT, split);

    // Each step first hops on the graph, then its record flies to the wall.
    const inTrace = T > 2.6 && T < 3.5;
    const hop = clamp(traceStep, 0, run.length - 1),
      hopStep = Math.floor(hop);
    const loops = T >= 3.5 && !reduced.matches;
    placeRunners(
      inTrace
        ? hopStep + during(hop - hopStep, 0.62, 1)
        : loops
          ? (seconds * 2) % (run.length + 1)
          : firstRun,
      T > 4.7,
      T > 1.3 &&
        !(T > 3.4 && T < 3.8) &&
        !(T > 4.2 && T < 4.8) &&
        !(T > 5.35 && T < 8.8) &&
        T < 10.1,
    );
    const wallStays = 1 - during(T, 3.15, 3.55);
    terms.forEach(({ card, links, leaves, born }, i) => {
      const o = during(traceStep, born + 0.25, born + 0.55) * wallStays;
      card.fade(o);
      const active = traceStep >= born && traceStep < (terms[i + 1]?.born ?? Infinity);
      card.scale.setScalar(Math.max(0.001, mix(0.4, active ? 1.12 : 0.95, o)));
      links.forEach((l) => {
        l.grow(during(traceStep, born + 0.35, born + 0.7) * wallStays);
      });
      leaves.forEach(({ leaf, step, start, end }) => {
        const go = during(traceStep, step + 0.02, step + 0.5);
        leaf.position.lerpVectors(start, end, go);
        leaf.position.y += Math.sin(Math.PI * go) * 2.2;
        leaf.fade(Math.min(1, go * 5) * wallStays);
      });
    });
    const now = run[clamp(Math.floor(traceStep), 0, run.length - 1)];
    const store = now[2] === "start" ? "any start values" : now[2];
    setText(
      traceState,
      `step ${run.indexOf(now) + 1}: ${now[0].split("/")[1]}\nstore: ${store}\nstack: ${stackAt(run.indexOf(now))}`,
    );

    duties.forEach(({ movers, banner }, k) => {
      const u = duty - k;
      movers.forEach((move) => {
        move(during(u, 0.35, 0.65), during(u, 0.08, 0.2) * (1 - during(u, 1.4, 1.6)) * dutyFade);
      });
      banner.fade(
        during(u, 0.15, 0.3) * (k === duties.length - 1 ? 1 : 1 - during(u, 0.92, 1)) * dutyFade,
      );
      const state =
        T < 5.9
          ? ""
          : u >= 1 || (k === duties.length - 1 && u > 0.98)
            ? "done"
            : u > 0
              ? "now"
              : "";
      if (dutyItems[k].className !== state) dutyItems[k].className = state;
    });
    const rise = during(total, 0.08, 0.25),
      land = during(total, 0.62, 0.85),
      onLane = laneSpot("one/entry_count", "n", 1);
    caller.position
      .copy(spot("main/pp6", 3.3, 0.4))
      .lerp(waiting, rise)
      .lerp(onLane, land);
    if (rise === 1 && land === 0 && !reduced.matches)
      caller.position.y += Math.sin(seconds * 4) * 0.12;
    caller.visible = total > 0.02 && dutyFade > 0.3;
    question.position.copy(waiting).add(V(0, 0.9, 0));
    question.fade(during(total, 0.22, 0.3) * (1 - during(total, 0.5, 0.6)) * dutyFade);

    // The solver walks against the edges to ask, and back to deliver. It asks
    // from the point whose equation it evaluates, so it returns there first.
    const current = clamp(Math.floor(solving), 0, solve.length - 1),
      step = solve[current],
      u = solving - current;
    const goalOf = (s) => (s.seed ? s.from : (s.ask ?? s.set));
    const route = [
      markerSpot(current ? goalOf(solve[current - 1]) : "main/exit_main"),
      ...(step.from ? [markerSpot(step.from)] : []),
      markerSpot(goalOf(step)),
    ].filter((p, i, all) => !i || p.distanceTo(all[i - 1]) > 0.1);
    const along = clamp(u / 0.7) * (route.length - 1),
      leg = Math.min(Math.floor(along), Math.max(0, route.length - 2)),
      was = route[leg],
      here = route[leg + 1] ?? was;
    const walk = ease(clamp(along - leg));
    marker.position.lerpVectors(was, here, walk);
    marker.position.y += Math.sin(Math.PI * walk) * Math.min(3.4, was.distanceTo(here) * 0.2);
    marker.scale.setScalar(Math.max(0.001, working));
    marker.visible = working > 0.01;
    asks.position.copy(marker.position);
    asks.fade(step.ask ? working : 0);
    seedToken.visible = Boolean(step.seed) && working > 0.5;
    if (step.seed) {
      const fly = during(u, 0.1, 0.95);
      seedToken.position.lerpVectors(
        spot(FILM.seeds[step.seed].from[0], 3.3, 0.6),
        spot(`${step.seed}/entry_count`, -1.2, 0.8),
        fly,
      );
      seedToken.position.y += Math.sin(Math.PI * fly) * 3;
    }
    notes.forEach((note, i) => {
      if (!note) return;
      const next = notes.findIndex((n, k) => n && k > i);
      note.fade(
        working *
          during(solving, i + 0.45, i + 0.65) *
          (next < 0 ? 1 : 1 - during(solving, next + 0.1, next + 0.3)),
      );
    });

    const enlarged = lattices[focus]?.group;
    legend.visible = Boolean(enlarged) && arrive > 0.5;
    if (enlarged && legend.parent !== enlarged) enlarged.add(legend);

    const finished = clock >= solveEnds,
      state = states[Math.floor(solving)] ?? {};
    setText(
      solverState,
      finished ? "Nothing left to ask.\nEvery equation holds." : narrate(solving < 0 ? null : step),
    );
    sheets[0].forEach(({ row }, i) => {
      setClass(row, written < i ? "unwritten" : written < i + 1 && inner[SYSTEM] < 1 ? "busy" : "");
      if (T > 6.5 && T < 7.5 && Math.floor(written) === i && revealed !== row) {
        revealed = row;
        reveal(row);
      }
    });
    const busyKey = solving < 0 ? "main/exit_main" : (step.set ?? step.from);
    sheets[1].forEach(({ key, row, count, value }) => {
      const k = key.endsWith("/seed")
        ? state[key]
          ? solve.find((s) => s.seed && `${s.seed}/seed` === key).value
          : null
        : history[key]?.findLast((h) => h.step + 0.4 <= solving)?.value;
      const s = state[key];
      setClass(
        row,
        s?.stale
          ? "stale"
          : key === busyKey && !finished
            ? "busy"
            : s?.busy
              ? "waiting"
              : s?.visits
                ? "stable"
                : "",
      );
      setText(count, s ? `${s.visits}×` : "");
      setText(value, s ? (key.endsWith("/seed") ? `n=${k.n}` : describe(key, k)) : "");
      if (T > 7.5 && T < 8.5 && key === busyKey && revealed !== row) {
        revealed = row;
        reveal(row);
      }
    });

    signs[0].forEach((s) => {
      s.fade(during(inner[SETS], 0.75, 0.85) * (1 - during(T, 4.4, 4.6)));
    });
    signs[1].forEach((s) => {
      s.fade(during(T, 4.8, 5) * (1 - during(T, 5.35, 5.6)) + during(T, 9.5, 9.9) * stays);
      s.scale.setScalar(mix(1, 1.3, during(T, 9.4, 10)));
    });

    const i = Math.min(resting, last - 1),
      f = resting === last ? 1 : ease(clamp((onward - 0.15) / 0.8));
    const [eyeA, targetA] = shotAt(i, inner[i]),
      [eyeB, targetB] = shotAt(i + 1, inner[i + 1]);
    const target = targetA.clone().lerp(targetB, f);
    const offset = eyeA.sub(targetA).lerp(eyeB.sub(targetB), f).multiplyScalar(fit);
    if (!reduced.matches)
      offset.applyAxisAngle(V(0, 1, 0), -pointer.x * 0.16).add(V(0, pointer.y * 1.6, 0));
    camera.position.copy(target).add(offset);
    camera.position.y = Math.max(camera.position.y, 1);
    camera.lookAt(target);
    facing.forEach((object) => {
      object.quaternion.copy(camera.quaternion);
    });
    sun.target.position.copy(target);
    sun.position.copy(target).add(V(-9, 24, 11));
  };

  // ---------------------------------------------------------------- playback
  // Scroll is measured in units of one ordinary scene's height.
  const sections = [...document.querySelectorAll("#film section")];
  const dwell = sections.map((s) => Number(s.style.getPropertyValue("--dwell")) || 0);
  const starts = dwell.map((_, i) => i + dwell.slice(0, i).reduce((a, b) => a + b, 0));
  const finish = starts[last] + dwell[last];
  const locate = (s) => {
    let scene = last;
    while (scene > 0 && s < starts[scene]) scene--;
    const beyond = s - starts[scene] - dwell[scene];
    const inner = dwell.map((d, i) =>
      i < scene ? 1 : i > scene ? 0 : d ? clamp((s - starts[i]) / d) : 0,
    );
    const onward = scene === last ? 0 : clamp(beyond);
    return { T: mix(REST[scene], REST[scene + 1] ?? REST[last], onward), scene, onward, inner };
  };
  // Where the arrow keys stop: every scene, and the moments that matter in the long ones.
  const moments = {
    [RUN]: [1],
    [TRACE]: [CALL, BACK, AGAIN, END, run.length - 1].map(
      (step) => (step + 0.6 + 0.6) / (run.length + 0.3),
    ),
    [STEPS]: [firstReturn / (sourceRun.length - 1), 1],
    [COLLECT]: [0.5, 1],
    [SETS]: [1],
    [DUTIES]: duties.map((_, k) => (k + 0.88) / duties.length),
    [SYSTEM]: [0.3, 0.63, 1],
    [SOLVER]: [1],
    [CLOSING]: [0.24, 0.44, 1],
  };
  const stops = starts.flatMap((start, i) => [
    start,
    ...(moments[i] ?? []).map((u) => start + Math.min(1, u) * dwell[i]),
  ]);
  const unit = () => sections[0].offsetHeight;
  const time = () => clamp(scrollY / unit(), 0, finish);
  let playing = false,
    position = 0,
    written = scrollY,
    goal = null;
  // Remembers what the browser made of the position, to tell the reader's scrolling apart.
  const scrollFilm = (to) => {
    position = to;
    scrollTo(0, to);
    written = scrollY;
  };
  const play = document.getElementById("play");
  const setPlaying = (on) => {
    playing = on;
    goal = null;
    position = scrollY;
    play.textContent = on ? "Pause" : "Play";
  };
  play.addEventListener("click", () => {
    if (!playing && time() >= finish - 0.01) scrollTo(0, 0);
    setPlaying(!playing);
  });
  const go = (delta) => {
    const from = goal ?? time();
    setPlaying(false);
    goal =
      (delta > 0 ? stops.find((s) => s > from + 0.02) : stops.findLast((s) => s < from - 0.02)) ??
      from;
    if (reduced.matches) {
      scrollTo(0, goal * unit());
      goal = null;
    }
  };
  document.getElementById("next").addEventListener("click", () => go(1));
  document.getElementById("prev").addEventListener("click", () => go(-1));
  addEventListener("keydown", (e) => {
    if (e.target.matches("input")) return;
    if (e.key === "ArrowRight") go(1);
    if (e.key === "ArrowLeft") go(-1);
  });
  for (const kind of ["wheel", "touchstart"])
    addEventListener(
      kind,
      () => {
        goal = null;
        if (playing) setPlaying(false);
      },
      { passive: true },
    );

  // The solver's clock is the scroll position within its scene. Left alone, the
  // scene scrolls itself; scrolling fast-forwards or rewinds the solve.
  let clock = 0,
    movedAt = 0,
    furthest = 0,
    solving = !reduced.matches,
    speed = 1;
  const clockAt = (u) =>
    (1 - u) * dwell[SOLVER] * unit() < 1.5 ? solveEnds : clamp(u) * solveEnds;
  const target = () => clockAt((time() - starts[SOLVER]) / dwell[SOLVER]);
  const wind = (to) => scrollFilm((starts[SOLVER] + (to / solveEnds) * dwell[SOLVER]) * unit());
  const solvePlay = document.getElementById("solve-play"),
    seek = document.getElementById("solve-seek"),
    solveSpeed = document.getElementById("solve-speed");
  seek.max = solve.length;
  const setSolving = (on) => {
    solving = on;
    setText(solvePlay, on ? "Pause" : target() >= solveEnds ? "Again" : "Solve");
  };
  const jump = (k) => {
    setPlaying(false);
    wind(k <= 0 ? 0 : k >= solve.length ? solveEnds : begins[k - 1] + pace[k - 1] * 0.98);
    setSolving(false);
  };
  const taken = () => begins.findLastIndex((b) => b <= target()) + 1;
  solvePlay.addEventListener("click", () => {
    if (solving) setPlaying(false);
    else if (target() >= solveEnds) wind(0);
    setSolving(!solving);
  });
  document.getElementById("solve-back").addEventListener("click", () => jump(taken() - 1));
  document
    .getElementById("solve-step")
    .addEventListener("click", () => jump(Math.min(solve.length, taken() + 1)));
  seek.addEventListener("input", () => jump(Number(seek.value)));
  solveSpeed.addEventListener("click", () => {
    speed = speed === 4 ? 1 : speed * 2;
    setText(solveSpeed, `${speed}×`);
  });
  setSolving(solving);

  let before = performance.now(),
    shown = time();
  const frame = (now) => {
    const dt = Math.min(0.05, (now - before) / 1000);
    before = now;
    const solverPace = (speed * dwell[SOLVER]) / solveEnds;
    if (playing || goal !== null) {
      // Playback lingers where a scene begins, so its caption can be read.
      const here = position / unit(),
        scene = starts.findLastIndex((s) => s <= here + 0.12),
        near = Math.abs(here - starts[scene]) < 0.12;
      const inside = here < starts[scene] + dwell[scene];
      const pace =
        goal !== null
          ? (scene === SOLVER && inside ? 1 : inside ? 0.45 : 0.75) * Math.sign(goal - here)
          : scene === SOLVER && inside && here >= starts[SOLVER]
            ? solverPace
            : near
              ? 0.05
              : inside
                ? 0.24
                : 0.3;
      position = clamp(here + pace * dt, 0, finish) * unit();
      if (goal !== null && Math.abs(goal - here) <= dt) {
        position = goal * unit();
        goal = null;
      }
      if (playing && position >= finish * unit()) setPlaying(false);
      scrollFilm(position);
    } else {
      const at = time() - starts[SOLVER];
      if (Math.abs(scrollY - written) >= 1) {
        // Someone who scrolls back wants to look, so the solve waits. A few pixels
        // back can also come from the browser smoothing a forward scroll.
        furthest = Math.max(furthest, scrollY);
        if (scrollY < furthest - 12 && at > 0) setSolving(false);
        position = written = scrollY;
        movedAt = now;
      } else if (solving && at > -0.1 && at < dwell[SOLVER] && now - movedAt > 250) {
        const end = (starts[SOLVER] + dwell[SOLVER]) * unit();
        scrollFilm(Math.min(end, position + solverPace * dt * unit()));
        furthest = scrollY;
      }
    }
    shown = reduced.matches ? time() : shown + (time() - shown) * Math.min(1, dt * 9);
    if (Math.abs(time() - shown) < 0.0005) shown = time();
    const place = locate(shown);
    clock = clockAt(place.inner[SOLVER]);
    // Coming from above, the solve starts by itself again.
    if (place.T < 7.3) {
      furthest = 0;
      if (!solving && !reduced.matches) setSolving(true);
    }
    setSolving(solving && target() < solveEnds);
    if (document.activeElement !== seek || solving) seek.value = taken();
    pose(place, now / 1000, clock);
    renderer.render(scene, camera);
    requestAnimationFrame(frame);
  };
  requestAnimationFrame(frame);
})().catch((error) => {
  console.error(error);
  document.getElementById("stage").hidden = true;
  document.querySelector(".hint").textContent = /WebGL/.test(error.message)
    ? "This animation needs WebGL, which the browser could not start. Turning on graphics acceleration in its settings and restarting it usually helps."
    : "The animation could not be loaded. Reloading the page may help.";
});
