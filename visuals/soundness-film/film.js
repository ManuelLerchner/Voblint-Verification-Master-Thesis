// Every object's pose is a pure function of the film time T, which follows the
// scroll position: scene i is at rest at T = i. Only the looping run and the
// broken rule depend on the clock.
(async () => {
  const COLOR = { main: 0x3c4446, five: 0x1f5fd0, four: 0xd9480f, run: 0xffc400, value: 0x17191a, tile: 0xffffff, ground: 0xe4e7e6, good: 0x14733b, bad: 0xc3161c, unsure: 0x8a5a00 };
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
    return (nodes[key] = { group, rows, point, color, home: position.clone() });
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
  const wires = { always: [], merged: [], split: [] };
  mainPoints.slice(1).forEach((p, i) => wires.always.push(down(at("main/" + mainPoints[i]), at("main/" + p), COLOR.main, i === 1 || i === 2)));
  bumpPoints.slice(1).forEach((p, i) => {
    wires.always.push(down(at("five/" + bumpPoints[i]), at("five/" + p), COLOR.five));
    wires.split.push(down(at("four/" + bumpPoints[i], FLOOR), at("four/" + p, FLOOR), COLOR.four));
  });
  wires.always.push(callWire(at("main/pp2"), at("five/entry_bump"), COLOR.five), returnWire(at("five/exit_bump"), at("main/pp3"), COLOR.five));
  wires.merged.push(callWire(at("main/pp3"), at("five/entry_bump"), COLOR.four), returnWire(at("five/exit_bump"), at("main/pp4"), COLOR.four));
  wires.split.push(callWire(at("main/pp3"), at("four/entry_bump", FLOOR), COLOR.four), returnWire(at("four/exit_bump", FLOOR), at("main/pp4"), COLOR.four));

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
      return nodes[key].group.position.clone().add(V(-1.3, 0.62, 0));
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

  // ---------------------------------------------------------------- traces
  const WALL = 15;
  const activation = { main: COLOR.main, five: COLOR.five, four: COLOR.four };
  const cards = run.map(([key, , store], i) => {
    const who = key.split("/")[0];
    const group = new THREE.Group();
    const back = box(1.72, 1.02, 0.14, solid(0xffffff));
    const strip = box(1.72, 0.1, 0.16, solid(activation[who]));
    strip.position.y = 0.5;
    const name = text(key.split("/")[1], { height: 0.24, color: css(activation[who]) });
    const value = text(store, { height: 0.24 });
    name.position.set(0, 0.17, 0.08);
    value.position.set(0, -0.2, 0.08);
    group.add(back, strip, name, value);
    scene.add(group);
    const row = Object.keys(activation).indexOf(who);
    const place = run.slice(0, i).filter(([k]) => k.startsWith(who)).length;
    const end = row ? V((row === 1 ? -3.4 : 3.4) + (place - 1) * 1.95, WALL - 1.6, 0.3) : V((place - 3) * 1.95, WALL + 1.7, 0.3);
    return { group, key, end };
  });
  const shells = [
    { x: 0, y: 0, w: 14.6, h: 7, color: COLOR.main, label: "main" },
    { x: -3.4, y: -1.7, w: 6.2, h: 2.4, color: COLOR.five, label: "bump, entered with n = 5" },
    { x: 3.4, y: -1.7, w: 6.2, h: 2.4, color: COLOR.four, label: "bump, entered with n = 4" },
  ].map((s, i) => {
    const shell = glass(s.color);
    shell.scale.set(s.w, s.h, i ? 0.9 : 1.6);
    shell.position.set(s.x, WALL + s.y, 0.2);
    const label = text(s.label, { height: i ? 0.42 : 0.6, color: css(s.color), font: "800 64px Archivo, sans-serif" });
    label.position.set(s.x - s.w / 2 + 0.2 + label.width / 2, WALL + s.y + (i ? -s.h / 2 + 0.3 : s.h / 2 - 0.45), i ? 0.75 : 1.05);
    scene.add(shell, label);
    return { shell, label };
  });

  // Each call hangs between the caller's steps before and after it.
  const threads = [[1, 0], [2, 0], [2, 1], [3, 1]].map(([step, call], i) => {
    const color = call ? COLOR.four : COLOR.five;
    const top = V((step - 3) * 1.95 + (i % 2 ? 0.25 : -0.25), WALL + 1.15, 0.3);
    const low = V((call ? 3.4 : -3.4) + (i % 2 ? 1.95 : -1.95), WALL - 0.5, 0.3);
    return i % 2 ? wire([low, top], color, 0.035) : wire([top, low], color, 0.035);
  });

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

  // ---------------------------------------------------------------- the remainder
  const FAR = 70;
  const lab = new THREE.Group();
  lab.position.set(FAR, 0, 0);
  scene.add(lab);
  const bigRail = (lo, hi, y, unit, title) => {
    const width = (hi - lo) * unit + 1.6;
    const base = box(width, 0.3, 1.6, solid(COLOR.tile));
    base.position.y = y;
    lab.add(base);
    const x = (v) => (v - (lo + hi) / 2) * unit;
    for (let v = lo; v <= hi; v++) {
      const tick = box(0.05, 0.04, 0.5, solid(0x9aa4a4));
      tick.position.set(x(v), y + 0.17, 0);
      const number = text(String(v).replace("-", "−"), { height: 0.36, color: "#17191a" });
      number.position.set(x(v), y - 0.36, 0.82);
      lab.add(tick, number);
    }
    const name = text(title, { height: 0.5, color: "#3c4446" });
    name.position.set(-width / 2 - 0.3 - name.width / 2, y + 0.1, 0.4);
    lab.add(name);
    return x;
  };
  const inputs = [-5, -7];
  const xIn = bigRail(-8, 0, 5.6, 0.95, "c");
  const xOut = bigRail(-3, 3, 0.9, 1.5, "c % 2");
  const boxIn = glass(COLOR.five), boxOut = glass(COLOR.five);
  boxIn.scale.set(2 * 0.95 + 0.8, 0.95, 1.2);
  boxIn.position.set(xIn(-6), 6.25, 0);
  boxOut.scale.set(1.15, 1.1, 1.3);
  lab.add(boxIn, boxOut);
  const drops = inputs.map((c, i) => {
    const source = ball(0.27, COLOR.value), result = ball(0.27, COLOR.run);
    source.position.set(xIn(c), 6.03, 0);
    lab.add(source, result);
    // JavaScript's remainder truncates toward zero, as C's does.
    return { from: xIn(c), to: xOut(c % 2) + (i ? 0.22 : -0.22), result };
  });
  const refuted = FILM.remainder.find((r) => r.condition === "c % 2 == 1");
  const soundSign = sign(`${refuted.condition}  ${refuted.verdict}`, VERDICT[refuted.verdict], 0.6);
  lab.add(soundSign);
  soundSign.position.set(0, 2.55, -1.2);
  const falseSign = sign("c % 2 == 1  PROVED", COLOR.good, 0.6);
  lab.add(falseSign);
  falseSign.position.copy(soundSign.position);
  // The false claim breaks in two along a jagged line.
  const halves = [0, 1].map((side) => {
    const { width } = falseSign.face, height = falseSign.face.geometry.parameters.height;
    const jag = [0.06, -0.09, 0.05, -0.07, 0.08], shape = new THREE.Shape();
    const outer = side ? width / 2 : -width / 2;
    shape.moveTo(outer, -height / 2);
    jag.forEach((j, k) => shape.lineTo(j * 1.6, -height / 2 + (height * k) / 4));
    shape.lineTo(outer, height / 2);
    const geometry = new THREE.ShapeGeometry(shape);
    const uv = geometry.attributes.uv, position = geometry.attributes.position;
    for (let k = 0; k < uv.count; k++) uv.setXY(k, position.getX(k) / width + 0.5, position.getY(k) / height + 0.5);
    const mesh = new THREE.Mesh(geometry, falseSign.face.material);
    mesh.position.y = 1.35;
    falseSign.add(mesh);
    return mesh;
  });
  falseSign.remove(falseSign.face);

  const button = document.getElementById("break"), note = document.getElementById("broken-note");
  const noteHtml = note.innerHTML;
  let broken = false, breakage = 0;
  button.addEventListener("click", () => {
    broken = !broken;
    button.setAttribute("aria-pressed", broken);
    button.textContent = broken ? "Repair the remainder rule" : "Break the remainder rule";
    if (broken) note.textContent = "Simulated: the box jumps to 1 and the check reads PROVED, while both real results sit outside at −1. The soundness lemma for this rule is false, so in Isabelle the proof would fail right here.";
    else note.innerHTML = noteHtml;
  });

  // ---------------------------------------------------------------- camera
  const shots = [
    [V(0, 5.2, 18.5), V(0, 3.9, 0)],
    [V(-0.6, 22.5, 14.5), V(-0.4, 0, 0.2)],
    [V(-3, 20, 17.5), V(-0.4, 0, 0.4)],
    [V(0, 17.5, 20), V(-0.4, 0.4, 0.2)],
    [V(7.5, 15.5, 22), V(-0.3, 1.8, -0.4)],
    [V(2, WALL + 1, 22), V(0, WALL, 0)],
    [V(12.5, 9, 11), V(5.9, 1.9, -1.2)],
    [V(-3.5, 13, 20), V(-0.4, 0.9, 0.6)],
    [V(FAR + 3, 6.2, 19), V(FAR - 0.6, 3.4, 0)],
  ];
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
  const pose = (T, seconds, dt) => {
    const drawn = during(T, 0.12, 0.6);
    const split = during(T, 3.3, 4);
    const wall = during(T, 4.3, 5) * (1 - during(T, 5.35, 5.95));
    const boxes = during(T, 2.35, 3) * (1 - 0.85 * wall);
    const firstRun = clamp((T - 1.2) / 0.75) * (run.length - 1);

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
      const four = key.startsWith("four/");
      const shown = four ? during(T, 3.3, 3.5) : drawn;
      node.group.visible = shown > 0.01;
      node.group.scale.setScalar(Math.max(0.001, shown));
      node.group.position.copy(node.home);
      node.group.position.y += four ? FLOOR * split : 0;
      for (const row of node.rows) {
        const lo = mix(row.before.lo, row.after.lo, split), hi = mix(row.before.hi, row.after.hi, split);
        row.shell.scale.set(Math.max(0.01, (laneX(hi) - laneX(lo)) * mix(0.2, 1, boxes)), 0.46, 0.5);
        row.shell.position.set((laneX(lo) + laneX(hi)) / 2, 0.43, row.z);
        row.shell.fade(boxes);
        row.lane.visible = T > 1.3;
        for (const { marble, step } of row.marbles) marble.visible = T > 3.25 || firstRun >= step - 0.05 && T > 1.2;
      }
    }
    for (const { marble, step } of guests) {
      marble.visible = firstRun >= step - 0.05 && T < 3.4;
    }
    const wiresIn = during(T, 0.85, 1.1);
    wires.always.forEach((w) => w.fade(wiresIn));
    wires.merged.forEach((w) => w.fade(wiresIn * (1 - during(T, 3.2, 3.45))));
    wires.split.forEach((w) => w.fade(during(T, 3.8, 4)));
    floorFive.fade(split);
    floorFour.fade(split);
    floorFour.position.set(5.6, FLOOR * split - 0.3, -1.3);

    const loops = T > 2.2 && !reduced.matches;
    placeRunner(loops ? (seconds * 1.5) % (run.length + 1) : firstRun, T > 3.7);
    runner.visible = T > 1.15 && !(T > 3.2 && T < 3.8) && wall < 0.2;

    cards.forEach(({ group, key, end }, i) => {
      const go = during(T, 4.25 + i * 0.03, 4.62 + i * 0.03) * (1 - during(T, 5.3 + i * 0.02, 5.75 + i * 0.02));
      const start = nodes[key].group.position;
      group.visible = go > 0.01;
      group.position.lerpVectors(start, end, go);
      group.position.z += Math.sin(Math.PI * go) * 4;
      group.scale.setScalar(Math.max(0.001, go));
      group.rotation.y = (1 - go) * 1.6;
    });
    shells.forEach(({ shell, label }, i) => {
      const o = during(T, 4.8 - i * 0.04, 5) * (1 - during(T, 5.2, 5.4));
      shell.fade(o * (i ? 1 : 0.6));
      label.fade(o);
    });
    threads.forEach((w) => w.fade(during(T, 4.85, 5) * (1 - during(T, 5.2, 5.4))));

    signs[0].forEach((s) => s.fade(during(T, 2.8, 3) * (1 - during(T, 3.4, 3.6))));
    signs[1].forEach((s) => { s.fade(during(T, 3.8, 4)); s.scale.setScalar(mix(1, 1.3, during(T, 6.4, 7))); });

    breakage = reduced.matches ? Number(broken) : clamp(breakage + (broken ? dt : -dt) / 1.7);
    lab.visible = T > 7.05;
    const jump = during(breakage, 0, 0.35), crack = during(breakage, 0.55, 1);
    boxOut.position.set(mix(xOut(-1), xOut(1), jump), 1.62 + Math.sin(Math.PI * jump) * 1.2, 0);
    boxOut.fade(1);
    boxIn.fade(1);
    const fall = during(T, 7.45, 7.9);
    drops.forEach(({ from, to, result }) => {
      result.position.set(mix(from, to, fall), mix(6.03, 1.32, fall * fall), 0);
      result.scale.setScalar(1 + 0.25 * crack);
      result.material.color.copy(tint(breakage > 0.3 ? COLOR.bad : COLOR.run));
    });
    soundSign.fade(during(T, 7.8, 7.95) * (1 - jump));
    falseSign.fade(jump);
    halves.forEach((half, side) => {
      const s = side ? 1 : -1;
      half.position.set(s * 0.5 * crack, 1.35 - 0.35 * crack, 0.1);
      half.rotation.z = -s * 0.22 * crack;
    });

    const i = Math.min(Math.floor(T), last - 1), f = ease(clamp((T - i - 0.15) / 0.8));
    const target = shots[i][1].clone().lerp(shots[i + 1][1], f);
    const offset = shots[i][0].clone().sub(shots[i][1]).lerp(shots[i + 1][0].clone().sub(shots[i + 1][1]), f).multiplyScalar(fit);
    if (!reduced.matches) offset.applyAxisAngle(V(0, 1, 0), -pointer.x * 0.16).add(V(0, pointer.y * 1.6, 0));
    camera.position.copy(target).add(offset);
    camera.position.y = Math.max(camera.position.y, 1);
    camera.lookAt(target);
    sun.target.position.copy(target);
    sun.position.copy(target).add(V(-9, 24, 11));
  };

  // ---------------------------------------------------------------- playback
  const sections = [...document.querySelectorAll("#film section")];
  const step = () => sections[1].offsetTop - sections[0].offsetTop;
  const time = () => clamp(scrollY / step(), 0, last);
  let playing = false, position = 0, goal = null;
  const play = document.getElementById("play");
  const setPlaying = (on) => { playing = on; goal = null; position = scrollY; play.textContent = on ? "Pause" : "Play"; };
  play.addEventListener("click", () => {
    if (!playing && time() >= last - 0.01) scrollTo(0, 0);
    setPlaying(!playing);
  });
  const go = (delta) => {
    setPlaying(false);
    const from = goal ?? time();
    goal = clamp(delta > 0 ? Math.floor(from + 0.02) + 1 : Math.ceil(from - 0.02) - 1, 0, last);
    if (reduced.matches) { scrollTo(0, goal * step()); goal = null; }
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
      // Scenes rest at whole numbers, so playback lingers there.
      const here = position / step(), rest = Math.abs(here - Math.round(here));
      const speed = goal !== null ? 0.75 * Math.sign(goal - here) : rest < 0.12 ? 0.05 : 0.3;
      position = clamp(here + speed * dt, 0, last) * step();
      if (goal !== null && Math.abs(goal - here) <= 0.75 * dt) { position = goal * step(); goal = null; }
      if (playing && position >= last * step()) setPlaying(false);
      scrollTo(0, position);
    }
    shown = reduced.matches ? time() : shown + (time() - shown) * Math.min(1, dt * 9);
    pose(shown, now / 1000, dt);
    renderer.render(scene, camera);
    requestAnimationFrame(frame);
  };
  requestAnimationFrame(frame);
})();
