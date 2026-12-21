// Every object's pose is a pure function of the scroll position. Scene i is at
// rest at film time T = i. A scene with a --dwell stays at rest for that long
// while its own progress inner[i] runs from 0 to 1. Only the looping run and
// the chewing solver depend on the clock.
(async () => {
  const COLOR = { main: 0x3c4446, five: 0x1f5fd0, four: 0xd9480f, run: 0xffc400, value: 0x17191a, tile: 0xffffff, ground: 0xe4e7e6, good: 0x14733b, bad: 0xc3161c, unsure: 0x8a5a00, solver: 0x7a2fb5 };
  // Lighting happens in linear space; the palette is written in sRGB.
  const tint = (hex) => new THREE.Color(hex).convertSRGBToLinear();
  const css = (n) => "#" + n.toString(16).padStart(6, "0");
  const canvas = document.getElementById("stage");
  const reduced = matchMedia("(prefers-reduced-motion: reduce)");
  await Promise.race([
    Promise.all(["700 40px 'JetBrains Mono'", "800 40px Archivo"].map((f) => document.fonts.load(f))),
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
  Object.assign(sun.shadow.camera, { left: -20, right: 20, top: 20, bottom: -20, far: 70 });
  scene.add(sun, sun.target);

  const clamp = (x, lo = 0, hi = 1) => Math.min(hi, Math.max(lo, x));
  const mix = (a, b, t) => a + (b - a) * t;
  const ease = (x) => x * x * (3 - 2 * x);
  const during = (T, a, b) => ease(clamp((T - a) / (b - a)));
  const V = (x, y, z) => new THREE.Vector3(x, y, z);

  const solid = (color, opacity = 1) => new THREE.MeshStandardMaterial({ color: tint(color), roughness: 0.55, transparent: opacity < 1, opacity });
  const box = (w, h, d, material) => {
    const mesh = new THREE.Mesh(new THREE.BoxGeometry(w, h, d), material);
    mesh.castShadow = mesh.receiveShadow = true;
    return mesh;
  };
  const ball = (radius, color) => {
    const mesh = new THREE.Mesh(new THREE.SphereGeometry(radius, 28, 20), new THREE.MeshStandardMaterial({ color: tint(color), roughness: 0.22 }));
    mesh.castShadow = true;
    return mesh;
  };
  const glass = (color) => {
    const geometry = new THREE.BoxGeometry(1, 1, 1);
    const group = new THREE.Group();
    const pane = new THREE.Mesh(geometry, new THREE.MeshPhongMaterial({ color: tint(color), transparent: true, opacity: 0.26, shininess: 120, depthWrite: false }));
    const rim = new THREE.LineSegments(new THREE.EdgesGeometry(geometry), new THREE.LineBasicMaterial({ color: tint(color), transparent: true }));
    group.add(pane, rim);
    group.fade = (o) => { pane.material.opacity = 0.26 * o; rim.material.opacity = o; group.visible = o > 0.01; };
    return group;
  };
  // Text on a plane; `height` is the world height of one line.
  const text = (string, { height = 0.4, color = "#17191a", font = "700 64px 'JetBrains Mono', monospace", fill, pad = 0 } = {}) => {
    const c = document.createElement("canvas");
    let g = c.getContext("2d");
    g.font = font;
    c.width = Math.ceil(g.measureText(string).width) + 16 + 2 * pad;
    c.height = 84 + pad;
    g = c.getContext("2d");
    if (fill) { g.fillStyle = fill; g.fillRect(0, 0, c.width, c.height); }
    g.font = font;
    g.fillStyle = color;
    g.textBaseline = "middle";
    g.fillText(string, 8 + pad, c.height / 2 + 3);
    const map = new THREE.CanvasTexture(c);
    map.anisotropy = 8;
    map.minFilter = THREE.LinearFilter;
    map.encoding = THREE.sRGBEncoding;
    const mesh = new THREE.Mesh(new THREE.PlaneGeometry((height * c.width) / 84, (height * c.height) / 84), new THREE.MeshBasicMaterial({ map, transparent: true, depthWrite: false, side: THREE.DoubleSide, fog: false }));
    mesh.width = (height * c.width) / 84;
    mesh.fade = (o) => { mesh.material.opacity = o; mesh.visible = o > 0.01; };
    return mesh;
  };
  const facing = [];
  const billboard = (object) => { facing.push(object); return object; };
  const flat = (mesh) => { mesh.rotation.x = -Math.PI / 2; return mesh; };

  const ground = new THREE.Mesh(new THREE.PlaneGeometry(400, 300), new THREE.ShadowMaterial({ opacity: 0.2 }));
  ground.rotation.x = -Math.PI / 2;
  ground.position.y = -0.5;
  ground.receiveShadow = true;
  scene.add(ground);

  // ---------------------------------------------------------------- the graph
  const LOW = -1, HIGH = 8;
  const laneX = (value) => mix(-0.05, 3.25, (value - LOW) / (HIGH - LOW));
  const parse = (interval) => {
    if (!interval || interval === "⊤") return { lo: LOW - 0.6, hi: HIGH + 0.6 };
    const [lo, hi] = interval.slice(1, -1).split(",");
    return {
      lo: lo.includes("∞") ? LOW - 0.6 : Number(lo) - 0.42,
      hi: hi.includes("∞") ? HIGH + 0.6 : Number(hi) + 0.42,
    };
  };
  const stateOf = (run, context, point) => Object.values(FILM[run].nodes).find((n) => n.point === point && n.context.startsWith(context)).state;

  const FLOOR = 4.6;
  const mainPoints = ["entry_main", "pp2", "pp3", "pp4", "pp5", "pp6", "exit_main"];
  const bumpPoints = ["entry_bump", "pp0", "exit_bump"];
  const nodes = {};
  const addNode = (key, point, color, position, lanes, before, after) => {
    const group = new THREE.Group();
    const depth = lanes.length > 1 ? 1.45 : 1.05;
    const slab = box(7.2, 0.34, depth, solid(COLOR.tile));
    const edge = box(0.16, 0.36, depth + 0.02, solid(color));
    edge.position.x = -3.6;
    const label = flat(text(point, { height: 0.5, color: css(color) }));
    label.position.set(-3.4 + label.width / 2, 0.18, 0);
    group.add(slab, edge, label);
    const rows = lanes.map((name, i) => {
      const z = lanes.length > 1 ? (i - 0.5) * 0.66 : 0;
      const lane = new THREE.Group();
      group.add(lane);
      const rail = box(3.8, 0.03, 0.07, solid(0xb7bfbf));
      rail.position.set(1.6, 0.185, z);
      lane.add(rail);
      for (let v = LOW; v <= HIGH; v++) {
        const tick = box(0.025, 0.03, 0.2, solid(v ? 0xb7bfbf : 0x5b6466));
        tick.position.set(laneX(v), 0.187, z);
        lane.add(tick);
      }
      const letter = flat(text(name, { height: 0.42, color: "#5b6466" }));
      letter.position.set(-0.5, 0.185, z);
      lane.add(letter);
      const shell = glass(color);
      group.add(shell);
      return { name, z, lane, shell, before: parse(before?.[name]), after: parse(after?.[name]), marbles: [] };
    });
    group.position.copy(position);
    scene.add(group);
    return (nodes[key] = { group, slab, rows, point, color, home: position.clone() });
  };
  mainPoints.forEach((p, i) => addNode("main/" + p, p, COLOR.main, V(-5.4, 0, -6.6 + i * 2.2), ["a", "b"], stateOf("merged", "main", p), stateOf("split", "main", p)));
  bumpPoints.forEach((p, i) => {
    const at = () => V(5.6, 0, -4.4 + i * 2.6);
    addNode("five/" + p, p, COLOR.five, at(), ["n"], stateOf("merged", "bump", p), stateOf("split", "bump / [5,5]", p));
    addNode("four/" + p, p, COLOR.four, at(), ["n"], stateOf("merged", "bump", p), stateOf("split", "bump / [4,4]", p));
  });

  const plate = (color, label) => {
    const group = new THREE.Group();
    const slab = new THREE.Mesh(new THREE.BoxGeometry(8.6, 0.08, 8.2), solid(color, 0.14));
    slab.receiveShadow = true;
    const name = flat(text(label, { height: 0.62, color: "#ffffff", fill: css(color), pad: 14, font: "800 64px Archivo, sans-serif" }));
    name.position.set(4.0 - name.width / 2, 0.06, 3.35);
    group.add(slab, name);
    group.fade = (o) => { slab.material.opacity = 0.14 * o; name.fade(o); group.visible = o > 0.01; };
    scene.add(group);
    return group;
  };
  const floorFive = plate(COLOR.five, "bump, n = 5");
  const floorFour = plate(COLOR.four, "bump, n = 4");
  floorFive.position.set(5.6, -0.3, -1.3);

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
    group.fade = (o) => { material.opacity = o * 0.999; group.visible = o > 0.01; };
    scene.add(group);
    return group;
  };
  const down = (a, b, color, light) => wire([V(a.x, a.y, a.z + 0.6), V(b.x, b.y, b.z - 0.86)], light ? 0xa9b2b2 : color, light ? 0.028 : 0.045);
  const at = (key, lift = 0) => nodes[key].home.clone().add(V(0, lift, 0));
  const callWire = (from, to, color) => wire([from.clone().add(V(3.65, 0, 0)), from.clone().add(V(4.4, 0.25, 0)), to.clone().add(V(-4.5, 0.25, 0)), to.clone().add(V(-3.95, 0, 0))], color);
  const returnWire = (from, to, color) => wire([from.clone().add(V(-3.7, 0, 0.2)), from.clone().add(V(-4.5, 0.1, 0.2)), to.clone().add(V(4.4, 0.1, -0.25)), to.clone().add(V(3.95, 0, -0.25))], color);
  const wires = { main: [], five: [], merged: [], four: [] };
  // Each edge doubles as one inequality for the point it leads to.
  const chips = [];
  const connect = (owner, target, mesh, middle) => {
    wires[owner].push(mesh);
    if (owner === "merged") return;
    const chip = billboard(text("⊒", { height: 0.5, fill: "#ffffff", pad: 6 }));
    chip.position.copy(middle).add(V(0, 0.4, 0));
    chip.renderOrder = 3;
    scene.add(chip);
    chips.push({ chip, owner, target });
  };
  const between = (a, b) => a.clone().lerp(b, 0.5);
  mainPoints.slice(1).forEach((p, i) => {
    const a = at("main/" + mainPoints[i]), b = at("main/" + p), crossesCall = i === 1 || i === 2;
    const mesh = down(a, b, COLOR.main, crossesCall);
    if (crossesCall) wires.main.push(mesh);
    else connect("main", "main/" + p, mesh, between(a, b));
  });
  bumpPoints.slice(1).forEach((p, i) => {
    for (const [who, lift] of [["five", 0], ["four", FLOOR]]) {
      const a = at(`${who}/${bumpPoints[i]}`, lift), b = at(`${who}/${p}`, lift);
      connect(who, `${who}/${p}`, down(a, b, COLOR[who]), between(a, b));
    }
  });
  const connectCall = (owner, callee, lift, from, cont) => {
    const call = at(from), entry = at(callee + "/entry_bump", lift), exit = at(callee + "/exit_bump", lift), back = at(cont);
    const color = owner === "five" ? COLOR.five : COLOR.four;
    connect(owner, callee + "/entry_bump", callWire(call, entry, color), between(call, entry));
    connect(owner, cont, returnWire(exit, back, color), between(exit, back));
  };
  connectCall("five", "five", 0, "main/pp2", "main/pp3");
  connectCall("merged", "five", 0, "main/pp3", "main/pp4");
  connectCall("four", "four", FLOOR, "main/pp3", "main/pp4");

  // ---------------------------------------------------------------- the run
  const run = [
    ["main/entry_main", {}, "start"], ["main/pp2", {}, "start"],
    ["five/entry_bump", { n: 5 }, "n = 5"], ["five/pp0", { n: 5 }, "n = 5"], ["five/exit_bump", { n: 5 }, "returns 6"],
    ["main/pp3", { a: 6 }, "a = 6"],
    ["four/entry_bump", { n: 4 }, "n = 4"], ["four/pp0", { n: 4 }, "n = 4"], ["four/exit_bump", { n: 4 }, "returns 5"],
    ["main/pp4", { a: 6, b: 5 }, "a = 6, b = 5"], ["main/pp5", { a: 6, b: 5 }, "a = 6, b = 5"],
    ["main/pp6", { a: 6, b: 5 }, "a = 6, b = 5"], ["main/exit_main", { a: 6, b: 5 }, "a = 6, b = 5"],
  ];
  const ANY = [-0.6, 0.9, 2.3, 4.1, 5.2, 7.4];
  run.forEach(([key, store], step) => {
    for (const row of nodes[key].rows) {
      const known = row.name in store;
      for (const value of known ? [store[row.name]] : ANY) {
        const marble = ball(known ? 0.17 : 0.1, known ? COLOR.value : 0x7d8789);
        marble.position.set(laneX(value), known ? 0.37 : 0.3, row.z);
        nodes[key].group.add(marble);
        row.marbles.push({ marble, step });
      }
    }
  });
  // While bump is still shared, its second visit lands on the shared copy.
  const guests = bumpPoints.map((p, i) => {
    const marble = ball(0.17, COLOR.value);
    marble.position.set(laneX(4), 0.37, 0);
    nodes["five/" + p].group.add(marble);
    return { marble, step: 6 + i };
  });
  const runner = ball(0.3, COLOR.run);
  scene.add(runner);
  const lamp = new THREE.PointLight(COLOR.run, 0.35, 5);
  runner.add(lamp);
  const placeRunner = (progress, split) => {
    const p = clamp(progress, 0, run.length - 1);
    const i = Math.min(Math.floor(p), run.length - 2);
    const spot = (k) => {
      const key = split ? run[k][0] : run[k][0].replace("four/", "five/");
      return nodes[key].group.position.clone().add(V(-0.8, 0.47, 0));
    };
    const f = ease(p - i);
    runner.position.lerpVectors(spot(i), spot(i + 1), f);
    runner.position.y += Math.sin(Math.PI * f) * 0.9;
  };

  // ---------------------------------------------------------------- the source
  const landing = { 0: "five/entry_bump", 1: "five/pp0", 4: "main/entry_main", 5: "main/pp2", 6: "main/pp3", 7: "main/pp4", 8: "main/pp5" };
  const sheet = box(12.6, 8.6, 0.25, solid(0xffffff, 0.999));
  sheet.position.set(0, 3.8, -0.2);
  scene.add(sheet);
  const lines = FILM.source.map((line, i) => {
    const mesh = text(line.trimStart() || " ", { height: 0.62, color: /check/.test(line) ? css(COLOR.good) : /^fun|return/.test(line.trim()) ? css(COLOR.five) : "#17191a" });
    const indent = (line.length - line.trimStart().length) * 0.29;
    const home = V(-5.6 + indent + mesh.width / 2, 7.4 - i * 0.79, 0);
    scene.add(mesh);
    const key = landing[i];
    return { mesh, home, end: key && nodes[key].home.clone().add(V(1.45, 0.2, 0)) };
  });

  // ---------------------------------------------------------------- the trace
  // The run as one term, on a wall behind the graph. Each path hangs in a
  // column in run order; the terms that own the paths grow above them.
  const wall = new THREE.Group();
  wall.position.set(0, 2.4, -8.6);
  wall.rotation.x = -0.5;
  scene.add(wall);
  wall.updateMatrixWorld();
  const columns = [-8.6, -4.6, -0.6, 3.4, 7.6], ROW = 0.74;
  const TERMS = [
    { name: "Root t₀", who: "main", x: -8.6, y: 1.7, kids: [], steps: [0, 1] },
    { name: "Call t₁  n = 5", who: "five", x: -4.6, y: 2.7, kids: [0], steps: [2, 3, 4] },
    { name: "Resume t₂", who: "main", x: -1.6, y: 4.5, kids: [0, 1], steps: [5] },
    { name: "Call t₃  n = 4", who: "four", x: 3.4, y: 5.6, kids: [2], steps: [6, 7, 8] },
    { name: "Resume t₄", who: "main", x: 6.4, y: 7.4, kids: [2, 3], steps: [9, 10, 11, 12] },
  ];
  const link = (from, to, color) => {
    const way = to.clone().sub(from), length = way.length();
    const geometry = new THREE.CylinderGeometry(0.05, 0.05, 1, 8);
    geometry.translate(0, 0.5, 0);
    const mesh = new THREE.Mesh(geometry, solid(color));
    mesh.position.copy(from);
    mesh.quaternion.setFromUnitVectors(V(0, 1, 0), way.normalize());
    mesh.grow = (o) => { mesh.scale.set(1, Math.max(0.001, length * o), 1); mesh.visible = o > 0.01; };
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
      const shown = store === "start" ? "" : " " + store.replaceAll(" ", "").replace(",", " ").replace("returns", "→");
      const leaf = text(key.split("/")[1] + shown, { height: 0.52, color: css(COLOR[who]), fill: "#ffffff", pad: 8 });
      wall.add(leaf);
      const start = wall.worldToLocal(nodes[key.replace("four/", "five/")].home.clone().add(V(-1.3, 0.9, 0)));
      return { leaf, step, start, end: V(columns[i], -k * ROW, 0.2) };
    });
    return { card, links, leaves, born: steps[0] };
  });
  const traceState = document.getElementById("trace-state");
  const stackAt = (step) => (step >= 2 && step <= 4 ? "return to pp3" : step >= 6 && step <= 8 ? "return to pp4" : "empty");

  // ---------------------------------------------------------------- the obligations
  // World position of a value on a variable's number line.
  const laneSpot = (key, name, value) => {
    const row = nodes[key].rows.find((x) => x.name === name);
    return nodes[key].home.clone().add(V(laneX(value), 0.37 + (key.startsWith("four/") ? FLOOR : 0), row.z));
  };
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
  const above = (key, dx, dy, dz = 0) => nodes[key].home.clone().add(V(dx, dy + (key.startsWith("four/") ? FLOOR : 0), dz));
  const OTHER = 2.3;
  const duties = [
    {
      equation: "σ(entry_main) ⊒ init", sign: above("main/entry_main", 1.4, 2.6),
      boxes: ["main/entry_main"], from: null,
      movers: ["a", "b"].flatMap((name) => ANY.map((v) => { const end = laneSpot("main/entry_main", name, v); return traveller(end.clone().add(V(0, 3.4, 0)), end, 0x7d8789, 0.13, 0); })),
    },
    {
      equation: "σ(exit, 5) ⊒ step(σ(pp0, 5))", sign: above("five/entry_bump", 0, 1.6, -0.8),
      boxes: ["five/exit_bump"], from: "five/pp0",
      movers: [traveller(laneSpot("five/pp0", "n", 5), laneSpot("five/exit_bump", "n", 5))],
    },
    {
      equation: "σ(entry, 5) ⊒ enter(σ(pp2))", sign: V(1, 4.2, -5),
      boxes: ["five/entry_bump"], from: "main/pp2",
      movers: [traveller(above("main/pp2", 3.3, 0.37), laneSpot("five/entry_bump", "n", 5))],
    },
    {
      equation: "σ(pp3) ⊒ combine(σ(pp2), σ(exit, 5))", sign: V(1, 4.2, -5),
      boxes: ["main/pp3"], from: "main/pp2",
      movers: [traveller(laneSpot("main/pp2", "b", OTHER), laneSpot("main/pp3", "b", OTHER)), traveller(laneSpot("five/exit_bump", "n", 5), laneSpot("main/pp3", "a", 6), COLOR.five)],
    },
    {
      equation: "every call gets a context", sign: above("four/entry_bump", 0, 2.4),
      boxes: ["four/entry_bump"], from: "main/pp3",
      movers: [],
    },
  ];
  for (const duty of duties) {
    duty.banner = billboard(text(duty.equation, { height: 0.62, color: "#ffffff", fill: css(COLOR.value), pad: 18 }));
    duty.banner.position.copy(duty.sign);
    duty.banner.renderOrder = 5;
    scene.add(duty.banner);
  }
  // The call waits in mid-air until a context, and so a floor, exists for it.
  const caller = ball(0.24, COLOR.four), question = billboard(text("which floor?", { height: 0.6, color: css(COLOR.four), fill: "#ffffff", pad: 12 }));
  const waiting = V(1.6, 4.2, -1.8);
  scene.add(caller, question);
  const dutyItems = [...document.querySelectorAll("#obligations li")];

  // ---------------------------------------------------------------- the solver
  const unknownKey = ([point, context]) => (context === "[5,5]" ? "five/" : context === "[4,4]" ? "four/" : "main/") + point;
  const solve = FILM.solve.map((s) => {
    const key = unknownKey(s.ask ?? s.set ?? [s.from[0], s.from[1]]);
    return { ...s, key, floor: s.seed && (s.seed[1] === "[5,5]" ? "five" : "four") };
  });
  const setAt = {}, askedAt = { "main/exit_main": -1 }, seedAt = {};
  solve.forEach((s, i) => {
    if (s.set) setAt[s.key] = i;
    if (s.ask) askedAt[s.key] = i;
    if (s.seed) seedAt[s.floor] = i;
  });
  const describe = (key, value) => (key.startsWith("main/") ? ["a", "b"] : key.endsWith("exit_bump") ? ["#ret"] : ["n"]).map((x) => `${x.replace("#", "")}=${value[x]}`).join(" ");
  // A small Hasse diagram over each point. The bead sits at the point's value.
  const DIAMOND = { bottom: [0, 0], middle: [[-0.5, 0.65], [0, 0.65], [0.5, 0.65]], top: [0, 1.3] };
  for (const [key, node] of Object.entries(nodes)) {
    const value = solve[setAt[key]].value;
    const tops = Object.keys(value).filter((x) => (key.startsWith("main/") ? "ab" : "n").includes(x) && value[x] === "⊤").length;
    const height = key.startsWith("main/") ? [0.65, 0.98, 1.3][tops] : 0.65;
    const group = billboard(new THREE.Group());
    const lines = DIAMOND.middle.flatMap(([x, y]) => [V(...DIAMOND.bottom, 0), V(x, y, 0), V(x, y, 0), V(...DIAMOND.top, 0)]);
    const frameLines = new THREE.LineSegments(new THREE.BufferGeometry().setFromPoints(lines), new THREE.LineBasicMaterial({ color: tint(0x5b6466) }));
    group.add(frameLines);
    for (const [x, y] of [DIAMOND.bottom, ...DIAMOND.middle, DIAMOND.top]) {
      const dot = ball(0.06, 0x5b6466);
      dot.position.set(x, y, 0);
      group.add(dot);
    }
    const bead = ball(0.16, node.color);
    const empty = text("⊥", { height: 0.62, fill: "#ffffff", pad: 4 });
    const full = text(describe(key, value), { height: 0.44, color: css(node.color), fill: "#ffffff", pad: 8 });
    full.position.set(0.7 + full.width / 2, 0.5, 0);
    empty.position.set(1.0, 0.5, 0);
    group.add(bead, empty, full);
    group.position.set(1.0, 0.4, 0);
    node.group.add(group);
    node.lattice = { group, bead, empty, full, height };
  }
  const eater = new THREE.Group();
  const jaws = [1, -1].map((side) => {
    const jaw = new THREE.Mesh(new THREE.SphereGeometry(0.5, 28, 16, 0, Math.PI * 2, 0, Math.PI / 2), new THREE.MeshStandardMaterial({ color: tint(COLOR.solver), roughness: 0.3, side: THREE.DoubleSide }));
    if (side < 0) jaw.scale.y = -1;
    jaw.castShadow = true;
    const hinge = new THREE.Group();
    hinge.add(jaw);
    eater.add(hinge);
    return hinge;
  });
  const eye = ball(0.075, 0xffffff);
  eye.position.set(0.02, 0.26, 0.42);
  jaws[0].add(eye);
  scene.add(eater);
  const seedToken = ball(0.24, COLOR.solver);
  scene.add(seedToken);
  const eaterSpot = (key) => nodes[key].home.clone().add(V(-0.35, 0.8 + (key.startsWith("four/") ? FLOOR : 0), 0));
  const solverState = document.getElementById("solver-state");
  const pointName = (key) => key.split("/")[1] + (key.startsWith("five/") ? ", n = 5" : key.startsWith("four/") ? ", n = 4" : "");
  const narrate = (s) => {
    if (!s) return "Every point starts at ⊥. The question is exit_main.";
    if (s.ask) return `${pointName(unknownKey(s.from))} asks ${pointName(s.key)}`;
    if (s.seed) return `the call opens the context n = ${s.floor === "five" ? 5 : 4}`;
    return `${pointName(s.key)} := ${describe(s.key, s.value)}`;
  };

  // ---------------------------------------------------------------- verdicts
  const VERDICT = { PROVED: COLOR.good, REFUTED: COLOR.bad, UNKNOWN: COLOR.unsure };
  const sign = (words, color, height = 0.62) => {
    const group = new THREE.Group();
    const face = text(words, { height, color: "#ffffff", fill: css(color), pad: 26, font: "800 58px Archivo, sans-serif" });
    face.position.y = 1.35;
    const pole = box(0.07, 1.1, 0.07, solid(0x3c4446, 0.999));
    pole.position.y = 0.5;
    group.add(face, pole);
    group.face = face;
    group.fade = (o) => { face.fade(o); pole.material.opacity = o * 0.999; group.visible = o > 0.01; };
    scene.add(group);
    return group;
  };
  const signs = ["merged", "split"].map((which) => FILM[which].checks.map((check) => {
    const s = sign(`${check.condition}  ${check.verdict}`, VERDICT[check.verdict]);
    s.position.copy(at("main/" + check.point)).add(V(4.6, 0.1, -0.2));
    return s;
  }));

  // ---------------------------------------------------------------- camera
  // One entry per scene: keyframes [progress within the scene, camera, target].
  const close = (key, dx = 0, distance = 1) => {
    const target = above(key, dx, 0.8);
    return [target.clone().add(V(0, 9 * distance, 13 * distance)), target];
  };
  const shots = [
    [[0, V(0, 5.2, 18.5), V(0, 3.9, 0)]],
    [[0, V(-0.6, 22.5, 14.5), V(-0.4, 0, 0.2)]],
    [[0, V(-3, 20, 17.5), V(-0.4, 0, 0.4)]],
    [[0, V(-2, 18.5, 22), V(-0.4, 1.4, -3.4)], [1, V(1.6, 18.5, 22.4), V(-0.2, 1.7, -3.4)]],
    [[0, V(0, 17.5, 20), V(-0.4, 0.4, 0.2)]],
    [[0, V(6, 16, 22.5), V(-0.9, 1.8, -0.4)]],
    [
      [0, V(-1, 17, 21), V(-0.4, 0.6, 0)],
      ...[
        [0.04, 0.18, close("main/entry_main", 1.4, 1.05)],
        [0.24, 0.38, close("five/pp0", 0, 1.1)],
        [0.44, 0.78, [V(0.6, 14.5, 16.5), V(0.4, 0.9, -1.8)]],
        [0.84, 1, [V(2.6, 15.5, 20.5), V(0.9, 2.2, -0.4)]],
      ]
        .flatMap(([from, to, [eye, target]]) => [[from, eye, target], [to, eye, target]]),
    ],
    [[0, V(-4.5, 15.5, 16.5), V(-3.6, 0.9, 0.4)], [0.22, V(-4.5, 15.5, 16.5), V(-3.6, 0.9, 0.4)], [0.36, V(-1, 17.5, 20.5), V(-0.2, 0.9, 0.2)], [0.55, V(-1, 17.5, 20.5), V(-0.2, 0.9, 0.2)], [0.68, V(3, 17.5, 22.5), V(-0.1, 2, 0)]],
    [[0, V(12.5, 9, 11), V(5.9, 1.9, -1.2)]],
    [[0, V(-2.5, 14.5, 22.5), V(0.3, 1.1, 0.2)]],
  ];
  const shotAt = (scene, u) => {
    const keys = shots[scene], k = Math.max(0, keys.findLastIndex(([v]) => v <= u)), from = keys[k], to = keys[Math.min(k + 1, keys.length - 1)];
    const f = to === from ? 0 : during(u, from[0], to[0]);
    return [from[1].clone().lerp(to[1], f), from[2].clone().lerp(to[2], f)];
  };
  const last = shots.length - 1;
  const pointer = { x: 0, y: 0 };
  addEventListener("pointermove", (e) => { pointer.x = e.clientX / innerWidth - 0.5; pointer.y = e.clientY / innerHeight - 0.5; });
  let fit = 1;
  const resize = () => {
    const w = canvas.clientWidth, h = canvas.clientHeight, phone = w <= 800;
    renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
    renderer.setSize(w, h, false);
    camera.aspect = w / h;
    // The caption covers the left (or, on phones, the bottom); centre the scene in what is left.
    if (phone) camera.setViewOffset(w, h, 0, h * 0.24, w, h);
    else camera.setViewOffset(w, h, -Math.min(210, w * 0.16), 0, w, h);
    const free = phone ? w : w - 420;
    fit = clamp(1.4 / (free / h), 0.95, 3.2);
    scene.fog.near = 50 * fit;
    scene.fog.far = 95 * fit;
  };
  addEventListener("resize", resize);
  resize();

  // ---------------------------------------------------------------- one frame
  let heading = V(0, 0, -1);
  const TRACE = 3, DUTIES = 6, SOLVER = 7;
  const setText = (element, string) => { if (element.textContent !== string) element.textContent = string; };
  const pose = ({ T, inner }, seconds) => {
    const drawn = during(T, 0.12, 0.6);
    const split = during(T, 4.3, 5);
    const boxes = during(T, 3.35, 4) * (1 - during(T, 5.35, 5.75)) + during(T, 7.45, 7.9);
    const runFades = 1 - during(T, 2.25, 2.6);
    const traceStep = mix(-0.6, run.length - 0.3, inner[TRACE]);
    const firstRun = clamp((T - 1.2) / 0.75) * (run.length - 1);
    const visited = (step) => (T < 2.9 ? (T > 1.2 ? during(firstRun, step - 0.3, step) : 0) * runFades : during(traceStep, step - 0.3, step));
    // The analyzer never sees the run, so the marbles leave while it works.
    const concrete = 1 - during(T, 5.35, 5.6) + during(T, 7.5, 7.9);
    const duty = inner[DUTIES] * duties.length;
    const total = duty - 4;
    const solving = mix(-0.6, solve.length, inner[SOLVER]);
    const seeded = (floor) => during(solving, seedAt[floor] + 0.2, seedAt[floor] + 0.9);
    const presence = {
      main: 1,
      five: T < 6.5 ? 1 : Math.max(1 - during(T, 6.5, 6.8), seeded("five")),
      four: T < 5.4 ? during(T, 4.3, 4.5) : T < 6.5 ? Math.max(1 - during(T, 5.4, 5.7), during(total, 0.45, 0.65)) : Math.max(1 - during(T, 6.5, 6.8), seeded("four")),
    };
    const dutyFade = during(T, 5.8, 6) * (1 - during(T, 6.2, 6.5));
    const lattices = during(T, 6.6, 7) * (1 - during(T, 7.2, 7.5));

    sheet.material.opacity = 0.999 * (1 - during(T, 0.15, 0.6));
    sheet.visible = sheet.material.opacity > 0.01;
    lines.forEach(({ mesh, home, end }, i) => {
      const go = during(T, 0.15 + i * 0.035, 0.7 + i * 0.035);
      if (end) {
        mesh.position.lerpVectors(home, end, go);
        mesh.position.y += Math.sin(Math.PI * go) * 2;
        mesh.rotation.x = -Math.PI / 2 * go;
        mesh.scale.setScalar(mix(1, 0.58, go));
      } else mesh.position.copy(home);
      mesh.fade(end ? 1 - during(T, 1.12, 1.3) : 1 - during(T, 0.15, 0.45));
    });

    for (const [key, node] of Object.entries(nodes)) {
      const owner = key.split("/")[0], four = owner === "four";
      const shown = drawn * presence[owner];
      node.group.visible = shown > 0.01;
      node.group.scale.setScalar(Math.max(0.001, shown));
      node.group.position.copy(node.home);
      node.group.position.y += four ? FLOOR * split : 0;
      const inDuty = duties.reduce((o, d, k) => (d.boxes.includes(key) ? during(duty, k + 0.2, k + 0.35) : k === 1 && d.from === key ? during(duty, k + 0.02, k + 0.15) : 0) || o, 0) * dutyFade;
      const glassy = clamp(boxes + inDuty);
      const step = setAt[key], settled = during(solving, step + 0.45, step + 0.95);
      for (const row of node.rows) {
        const lo = mix(row.before.lo, row.after.lo, split), hi = mix(row.before.hi, row.after.hi, split);
        row.shell.scale.set(Math.max(0.01, (laneX(hi) - laneX(lo)) * mix(0.2, 1, glassy)), 0.46, 0.5);
        row.shell.position.set((laneX(lo) + laneX(hi)) / 2, 0.43, row.z);
        row.shell.fade(glassy);
        row.lane.visible = T > 1.3 && lattices < 0.3;
        for (const { marble, step: k } of row.marbles) {
          const o = visited(k) * concrete;
          marble.visible = o > 0.01;
          marble.scale.setScalar(Math.max(0.001, o));
        }
      }
      const { group, bead, empty, full, height } = node.lattice;
      group.visible = lattices > 0.01;
      group.scale.setScalar(Math.max(0.001, lattices));
      bead.position.y = height * settled;
      bead.material.color.copy(tint(0x5b6466)).lerp(tint(node.color), settled);
      empty.fade(1 - settled);
      full.fade(settled);
      // A point stays lit while it waits for the answers it asked for.
      const asked = during(solving, askedAt[key] + 0.4, askedAt[key] + 0.6) * (1 - settled) * lattices;
      node.slab.material.color.copy(tint(COLOR.tile)).lerp(tint(0xd9b8f2), asked);
    }
    for (const { marble, step } of guests) {
      const o = visited(step) * (1 - during(T, 4.3, 4.45));
      marble.visible = o > 0.01;
      marble.scale.setScalar(Math.max(0.001, o));
    }
    const wiresIn = during(T, 0.85, 1.1);
    wires.main.forEach((w) => w.fade(wiresIn));
    wires.five.forEach((w) => w.fade(wiresIn * during(presence.five, 0.6, 1)));
    wires.merged.forEach((w) => w.fade(wiresIn * (1 - during(T, 4.2, 4.45))));
    wires.four.forEach((w) => w.fade(during(T, 4.8, 5) * during(presence.four, 0.6, 1)));
    chips.forEach(({ chip, owner, target }) => {
      chip.fade(during(T, 5.65, 6) * (1 - during(T, 7.3, 7.55)) * during(presence[owner], 0.6, 1));
      chip.material.color.set(0xffffff).lerp(tint(0x8fdc9f), during(solving, setAt[target] + 0.5, setAt[target] + 0.9));
    });
    floorFive.fade(split * presence.five);
    floorFour.fade(split * presence.four);
    floorFour.position.set(5.6, FLOOR * split - 0.3, -1.3);

    // Each step first hops on the graph, then its record flies to the wall.
    const inTrace = T > 2.6 && T < 3.5;
    const hop = clamp(traceStep, 0, run.length - 1), hopStep = Math.floor(hop);
    const loops = T >= 3.5 && !reduced.matches;
    placeRunner(inTrace ? hopStep + during(hop - hopStep, 0.62, 1) : loops ? (seconds * 1.5) % (run.length + 1) : firstRun, T > 4.7);
    runner.visible = T > 1.15 && !(T > 4.2 && T < 4.8) && !(T > 5.35 && T < 7.8);
    const wallStays = 1 - during(T, 3.15, 3.55);
    terms.forEach(({ card, links, leaves, born }, i) => {
      const o = during(traceStep, born + 0.25, born + 0.55) * wallStays;
      card.fade(o);
      const active = traceStep >= born && traceStep < (terms[i + 1]?.born ?? Infinity);
      card.scale.setScalar(Math.max(0.001, mix(0.4, active ? 1.12 : 0.95, o)));
      links.forEach((l) => l.grow(during(traceStep, born + 0.35, born + 0.7) * wallStays));
      leaves.forEach(({ leaf, step, start, end }) => {
        const go = during(traceStep, step + 0.02, step + 0.5);
        leaf.position.lerpVectors(start, end, go);
        leaf.position.y += Math.sin(Math.PI * go) * 2.2;
        leaf.fade(Math.min(1, go * 5) * wallStays);
      });
    });
    const now = run[clamp(Math.floor(traceStep), 0, run.length - 1)];
    const store = now[2] === "start" ? "any start values" : now[2];
    setText(traceState, `step ${run.indexOf(now) + 1}: ${now[0].split("/")[1]}\nstore: ${store}\nstack: ${stackAt(run.indexOf(now))}`);

    duties.forEach(({ movers, banner }, k) => {
      const u = duty - k;
      movers.forEach((move, m) => move(during(u, 0.35, 0.65), during(u, 0.08, 0.2) * (1 - during(u, 1.4, 1.6)) * dutyFade));
      banner.fade(during(u, 0.15, 0.3) * (k === duties.length - 1 ? 1 : 1 - during(u, 0.92, 1)) * dutyFade);
      const state = T < 5.9 ? "" : u >= 1 || k === duties.length - 1 && u > 0.98 ? "done" : u > 0 ? "now" : "";
      if (dutyItems[k].className !== state) dutyItems[k].className = state;
    });
    const rise = during(total, 0.08, 0.25), land = during(total, 0.62, 0.85), onLane = laneSpot("four/entry_bump", "n", 4);
    caller.position.copy(above("main/pp3", 3.3, 0.4)).lerp(waiting, rise).lerp(onLane, land);
    if (rise === 1 && land === 0 && !reduced.matches) caller.position.y += Math.sin(seconds * 4) * 0.12;
    caller.visible = total > 0.02 && dutyFade > 0.3;
    question.position.copy(waiting).add(V(0, 0.9, 0));
    question.fade(during(total, 0.22, 0.3) * (1 - during(total, 0.5, 0.6)) * dutyFade);

    // The solver walks against the edges to ask, and back to deliver.
    const current = clamp(Math.floor(solving), 0, solve.length - 1);
    const here = eaterSpot(solve[current].key), was = current ? eaterSpot(solve[current - 1].key) : eaterSpot("main/exit_main");
    const walk = during(solving - current, 0, 0.45);
    eater.position.lerpVectors(was, here, walk);
    eater.position.y += Math.sin(Math.PI * walk) * Math.min(1.2, was.distanceTo(here) * 0.2);
    const way = here.clone().sub(was);
    heading = way.lengthSq() > 0.1 ? way : heading;
    const bite = reduced.matches ? 0.35 : 0.08 + 0.42 * Math.abs(Math.sin(seconds * 7));
    jaws[0].rotation.z = bite;
    jaws[1].rotation.z = -bite;
    eater.scale.setScalar(Math.max(0.001, lattices));
    eater.visible = lattices > 0.01;
    const seed = solve[current].floor;
    seedToken.visible = Boolean(seed) && lattices > 0.5;
    if (seed) {
      const start = above(seed === "five" ? "main/pp2" : "main/pp3", 3.3, 0.6), end = above(seed + "/entry_bump", -1.2, 0.8);
      const fly = during(solving - current, 0.1, 0.95);
      seedToken.position.lerpVectors(start, end, fly);
      seedToken.position.y += Math.sin(Math.PI * fly) * 1.4;
    }
    setText(solverState, inner[SOLVER] === 1 ? "Nothing left to ask. Every inequality holds." : narrate(solving < 0 ? null : solve[current]));

    signs[0].forEach((s) => s.fade(during(T, 3.8, 4) * (1 - during(T, 4.4, 4.6))));
    signs[1].forEach((s) => { s.fade(during(T, 4.8, 5) * (1 - during(T, 5.35, 5.6)) + during(T, 8.5, 8.9)); s.scale.setScalar(mix(1, 1.3, during(T, 8.4, 9))); });

    const i = Math.min(Math.floor(T), last - 1), f = ease(clamp((T - i - 0.15) / 0.8));
    const [eyeA, targetA] = shotAt(i, inner[i]), [eyeB, targetB] = shotAt(i + 1, inner[i + 1]);
    const target = targetA.clone().lerp(targetB, f);
    const offset = eyeA.sub(targetA).lerp(eyeB.sub(targetB), f).multiplyScalar(fit);
    if (!reduced.matches) offset.applyAxisAngle(V(0, 1, 0), -pointer.x * 0.16).add(V(0, pointer.y * 1.6, 0));
    camera.position.copy(target).add(offset);
    camera.position.y = Math.max(camera.position.y, 1);
    camera.lookAt(target);
    // Seen in profile, the mouth opens towards the next point on the screen.
    const aim = heading.clone().applyQuaternion(camera.quaternion.clone().invert());
    eater.quaternion.copy(camera.quaternion).multiply(new THREE.Quaternion().setFromAxisAngle(V(0, 0, 1), Math.atan2(aim.y, aim.x)));
    facing.forEach((object) => object.quaternion.copy(camera.quaternion));
    sun.target.position.copy(target);
    sun.position.copy(target).add(V(-9, 24, 11));
  };

  // ---------------------------------------------------------------- playback
  // Scroll is measured in units of one ordinary scene's height.
  const sections = [...document.querySelectorAll("#film section")];
  const dwell = sections.map((s) => Number(s.style.getPropertyValue("--dwell")) || 0);
  const starts = dwell.map((_, i) => i + dwell.slice(0, i).reduce((a, b) => a + b, 0));
  const finish = starts[last];
  const locate = (s) => {
    let scene = last;
    while (scene > 0 && s < starts[scene]) scene--;
    const beyond = s - starts[scene] - dwell[scene];
    const inner = dwell.map((d, i) => (i < scene ? 1 : i > scene ? 0 : d ? clamp((s - starts[i]) / d) : 0));
    return { T: Math.min(last, scene + clamp(beyond)), inner };
  };
  // Where the arrow keys stop: every scene, and the moments that matter in the long ones.
  const moments = {
    [TRACE]: [2, 5, 6, 9, 12].map((step) => (step + 0.6 + 0.6) / (run.length + 0.3)),
    [DUTIES]: duties.map((_, k) => (k + 0.88) / duties.length),
    [SOLVER]: [...["main/entry_main", "main/pp2", "five/exit_bump", "main/pp3", "four/exit_bump", "main/pp4"].map((key) => (setAt[key] + 0.98 + 0.6) / (solve.length + 0.6)), 1],
  };
  const stops = starts.flatMap((start, i) => [start, ...(moments[i] ?? []).map((u) => start + Math.min(1, u) * dwell[i])]);
  const unit = () => sections[0].offsetHeight;
  const time = () => clamp(scrollY / unit(), 0, finish);
  let playing = false, position = 0, goal = null;
  const play = document.getElementById("play");
  const setPlaying = (on) => { playing = on; goal = null; position = scrollY; play.textContent = on ? "Pause" : "Play"; };
  play.addEventListener("click", () => {
    if (!playing && time() >= finish - 0.01) scrollTo(0, 0);
    setPlaying(!playing);
  });
  const go = (delta) => {
    const from = goal ?? time();
    setPlaying(false);
    goal = (delta > 0 ? stops.find((s) => s > from + 0.02) : stops.findLast((s) => s < from - 0.02)) ?? from;
    if (reduced.matches) { scrollTo(0, goal * unit()); goal = null; }
  };
  document.getElementById("next").addEventListener("click", () => go(1));
  document.getElementById("prev").addEventListener("click", () => go(-1));
  addEventListener("keydown", (e) => {
    if (e.key === "ArrowRight") go(1);
    if (e.key === "ArrowLeft") go(-1);
  });
  for (const kind of ["wheel", "touchstart"]) addEventListener(kind, () => { goal = null; if (playing) setPlaying(false); }, { passive: true });

  let before = performance.now(), shown = time();
  const frame = (now) => {
    const dt = Math.min(0.05, (now - before) / 1000);
    before = now;
    if (playing || goal !== null) {
      // Playback lingers where a scene begins, so its caption can be read.
      const here = position / unit(), scene = starts.findLastIndex((s) => s <= here + 0.12), near = Math.abs(here - starts[scene]) < 0.12;
      const inside = here < starts[scene] + dwell[scene];
      const speed = goal !== null ? (inside ? 0.45 : 0.75) * Math.sign(goal - here) : near ? 0.05 : inside ? 0.24 : 0.3;
      position = clamp(here + speed * dt, 0, finish) * unit();
      if (goal !== null && Math.abs(goal - here) <= 0.75 * dt) { position = goal * unit(); goal = null; }
      if (playing && position >= finish * unit()) setPlaying(false);
      scrollTo(0, position);
    }
    shown = reduced.matches ? time() : shown + (time() - shown) * Math.min(1, dt * 9);
    if (Math.abs(time() - shown) < 0.0005) shown = time();
    pose(locate(shown), now / 1000);
    renderer.render(scene, camera);
    requestAnimationFrame(frame);
  };
  requestAnimationFrame(frame);
})().catch((error) => {
  console.error(error);
  document.querySelector(".hint").textContent = "The 3D view could not start. It needs WebGL and a network connection; turning on hardware acceleration in the browser’s settings and restarting it usually helps.";
});
