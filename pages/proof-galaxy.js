// One star per named fact, one line of light per direct use in a proof.
// Selecting a star runs a breadth-first search and lets light travel along it.
const $ = (id) => document.getElementById(id);
const start = (GALAXY) => {
  const { names, deps, groups, sessions, position, tour, root, pages } = GALAXY;
  const stops = tour.flatMap(([chapter, list], c) =>
    list.map(([fact, kind, title, about]) => ({
      fact,
      kind,
      title,
      about,
      chapter,
      result: c === 0,
    })),
  );
  const stopOf = new Map(stops.map((stop) => [stop.fact, stop]));
  const count = names.length;
  const groupOf = names.map((_, i) => sessions[GALAXY.session[i]][1]);
  const theoryOf = (i) => names[i].split(".")[0];
  const shortName = (i) => names[i].slice(theoryOf(i).length + 1);
  const number = (n) => n.toLocaleString("en-US");
  const reduced = matchMedia("(prefers-reduced-motion: reduce)");
  const users = names.map(() => []);
  for (const [i, list] of deps.entries()) for (const j of list) users[j].push(i);

  const search = (from, next) => {
    const depth = new Int32Array(count).fill(-1),
      parent = new Int32Array(count).fill(-1),
      order = [from];
    depth[from] = 0;
    for (let k = 0; k < order.length; k++) {
      for (const j of next[order[k]]) {
        if (depth[j] < 0) {
          depth[j] = depth[order[k]] + 1;
          parent[j] = order[k];
          order.push(j);
        }
      }
    }
    return { depth, parent, order, deepest: depth[order[order.length - 1]] };
  };
  const fromRoot = search(root, deps);

  // ------------------------------------------------------------------ scene
  const canvas = $("sky");
  const renderer = new THREE.WebGLRenderer({ canvas, antialias: true, alpha: true });
  const scene = new THREE.Scene();
  const camera = new THREE.PerspectiveCamera(46, 1, 0.5, 1200);
  const uniforms = {
    wave: { value: 0 },
    focus: { value: 0 },
    scale: { value: 1 },
    time: { value: 0 },
  };
  const place = (i) => new THREE.Vector3(position[3 * i], position[3 * i + 1], position[3 * i + 2]);
  const palette = groups.map(([, colour]) => new THREE.Color(colour));

  const stars = new THREE.BufferGeometry();
  const reach = new Float32Array(count).fill(-1);
  {
    const colour = new Float32Array(3 * count),
      size = new Float32Array(count);
    for (let i = 0; i < count; i++) {
      palette[groupOf[i]].toArray(colour, 3 * i);
      size[i] =
        i === root
          ? 6
          : stopOf.has(i)
            ? stopOf.get(i).result
              ? 3.6
              : 2.9
            : 0.75 + 0.42 * Math.log2(1 + users[i].length);
    }
    stars.setAttribute("position", new THREE.BufferAttribute(new Float32Array(position), 3));
    stars.setAttribute("tint", new THREE.BufferAttribute(colour, 3));
    stars.setAttribute("size", new THREE.BufferAttribute(size, 1));
    stars.setAttribute("reach", new THREE.BufferAttribute(reach, 1));
  }
  scene.add(
    new THREE.Points(
      stars,
      new THREE.ShaderMaterial({
        uniforms,
        transparent: true,
        depthWrite: false,
        vertexShader: `
      attribute vec3 tint; attribute float size, reach;
      uniform float wave, focus, scale, time;
      varying vec3 vTint; varying float vInk;
      void main() {
        // reach: steps from the selected star, or -1 when the search never gets here.
        float lit = reach < -0.5 ? 0.0 : smoothstep(reach - 0.6, reach, wave);
        float front = reach < -0.5 ? 0.0 : lit * exp(-1.6 * max(0.0, wave - reach));
        float twinkle = 0.9 + 0.1 * sin(time * 1.3 + position.x * 7.0 + position.z * 3.0);
        vInk = mix(0.7, mix(0.2, 0.92, lit), focus) * twinkle;
        vTint = mix(mix(tint, vec3(0.62, 0.67, 0.7), focus * 0.55 * (1.0 - lit)), tint * 0.55, front);
        vec4 eye = modelViewMatrix * vec4(position, 1.0);
        gl_PointSize = clamp(size * (1.0 + 0.9 * front) * scale / -eye.z, 1.6, 90.0);
        gl_Position = projectionMatrix * eye;
      }`,
        fragmentShader: `
      varying vec3 vTint; varying float vInk;
      void main() {
        float r = 2.0 * length(gl_PointCoord - 0.5);
        if (r > 1.0) discard;
        float core = smoothstep(0.62, 0.42, r), halo = pow(1.0 - r, 2.0) * 0.35;
        gl_FragColor = vec4(vTint, vInk * max(core, halo));
      }`,
      }),
    ),
  );

  const beamMaterial = new THREE.ShaderMaterial({
    uniforms: { ...uniforms, strength: { value: 0.1 } },
    transparent: true,
    depthWrite: false,
    vertexShader: `
      attribute vec3 tint; attribute float at;
      varying vec3 vTint; varying float vAt;
      void main() { vTint = tint; vAt = at; gl_Position = projectionMatrix * modelViewMatrix * vec4(position, 1.0); }`,
    fragmentShader: `
      uniform float wave, strength; varying vec3 vTint; varying float vAt;
      void main() {
        if (vAt > wave) discard;
        float front = exp(-3.0 * (wave - vAt));
        gl_FragColor = vec4(vTint, strength + front * 0.4);
      }`,
  });
  const beams = new THREE.LineSegments(new THREE.BufferGeometry(), beamMaterial);
  beams.frustumCulled = false;
  scene.add(beams);
  const trail = new THREE.Line(
    new THREE.BufferGeometry(),
    new THREE.LineBasicMaterial({ color: 0xbe573b, transparent: true, depthTest: false }),
  );
  trail.frustumCulled = false;
  scene.add(trail);

  // ------------------------------------------------------------------ labels
  const labels = [];
  const addLabel = (el, string, point, rank) => {
    el.textContent = string;
    $("labels").append(el);
    labels.push({ el, point, rank, region: el.className === "region" });
  };
  groups.forEach(([name, colour], g) => {
    const middle = new THREE.Vector3();
    const angle = { x: 0, z: 0 };
    names.forEach((_, i) => {
      if (groupOf[i] === g) {
        const p = place(i).normalize();
        angle.x += p.x;
        angle.z += p.z;
      }
    });
    middle.set(angle.x, 0, angle.z).normalize().multiplyScalar(76).setY(7);
    const el = document.createElement("span");
    el.className = "region";
    el.style.color = colour;
    addLabel(el, name, middle, 3);
  });
  for (const { fact, title, result } of stops) {
    const el = document.createElement("button");
    el.type = "button";
    el.className = result ? "result" : "stop";
    el.dataset.fact = fact;
    el.tabIndex = -1; // The tour list offers the same choices to the keyboard.
    el.addEventListener("click", () => {
      mode = "uses";
      idle = false;
      select(fact);
    });
    addLabel(el, title, place(fact), result ? 1 : 2);
  }

  // ------------------------------------------------------------------ camera
  const view = { yaw: 0.6, pitch: 0.62, distance: 330, target: new THREE.Vector3() };
  const wish = { yaw: 0.6, pitch: 0.62, distance: 190, target: new THREE.Vector3() };
  let idle = true,
    W = 1,
    H = 1;
  const HOME = { yaw: 0.6, pitch: 0.62 };
  let homeDistance = 190;
  const resize = () => {
    const w = $("stage").clientWidth,
      h = $("stage").clientHeight;
    // The card of the selected fact covers part of the stage, except on phones.
    const card = innerWidth <= 700 ? 0 : $("fact").offsetWidth || 300;
    W = w;
    H = h;
    renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
    renderer.setSize(w, h, false);
    camera.aspect = w / h;
    camera.setViewOffset(w, h, card / 2, 0, w, h);
    uniforms.scale.value = h * renderer.getPixelRatio() * 0.95;
    homeDistance = 175 * Math.max(1, 1.2 / ((w - card) / h));
  };
  resize();
  new ResizeObserver(resize).observe($("stage"));
  wish.distance = homeDistance;

  const touches = new Map();
  let moved = 0,
    pinch = 0,
    mouse = null;
  canvas.addEventListener("pointerdown", (e) => {
    canvas.setPointerCapture(e.pointerId);
    touches.set(e.pointerId, [e.clientX, e.clientY]);
    moved = 0;
    pinch = 0;
    idle = false;
    canvas.classList.add("dragging");
  });
  canvas.addEventListener("pointermove", (e) => {
    mouse = [e.offsetX, e.offsetY];
    const last = touches.get(e.pointerId);
    if (!last) return;
    const dx = e.clientX - last[0],
      dy = e.clientY - last[1];
    touches.set(e.pointerId, [e.clientX, e.clientY]);
    moved += Math.abs(dx) + Math.abs(dy);
    if (touches.size === 1) {
      wish.yaw -= dx * 0.005;
      wish.pitch = Math.min(1.5, Math.max(-1.5, wish.pitch + dy * 0.005));
    } else if (touches.size === 2) {
      const [a, b] = [...touches.values()],
        span = Math.hypot(a[0] - b[0], a[1] - b[1]);
      if (pinch) wish.distance = Math.min(500, Math.max(8, wish.distance * (pinch / span)));
      pinch = span;
    }
  });
  const release = (e) => {
    const single = touches.size === 1;
    touches.delete(e.pointerId);
    pinch = 0;
    canvas.classList.remove("dragging");
    if (e.type === "pointerup" && single && moved < 6) {
      const hit = nearest(e.offsetX, e.offsetY, e.pointerType === "touch" ? 26 : 13);
      if (hit >= 0) select(hit);
    }
  };
  canvas.addEventListener("pointerup", release);
  canvas.addEventListener("pointercancel", release);
  canvas.addEventListener("pointerleave", () => {
    mouse = null;
  });
  canvas.addEventListener(
    "wheel",
    (e) => {
      e.preventDefault();
      idle = false;
      wish.distance = Math.min(500, Math.max(8, wish.distance * Math.exp(e.deltaY * 0.0012)));
    },
    { passive: false },
  );
  canvas.addEventListener("keydown", (e) => {
    const move = {
      ArrowLeft: [-0.15, 0],
      ArrowRight: [0.15, 0],
      ArrowUp: [0, 0.12],
      ArrowDown: [0, -0.12],
    }[e.key];
    if (move) {
      wish.yaw += move[0];
      wish.pitch = Math.min(1.5, Math.max(-1.5, wish.pitch + move[1]));
      idle = false;
      e.preventDefault();
    }
    if (e.key === "+" || e.key === "-")
      wish.distance = Math.min(500, Math.max(8, wish.distance * (e.key === "+" ? 0.85 : 1.18)));
  });

  const zoom = (factor) => {
    idle = false;
    wish.distance = Math.min(500, Math.max(8, wish.distance * factor));
  };
  $("zoom-in").addEventListener("click", () => zoom(0.75));
  $("zoom-out").addEventListener("click", () => zoom(1.33));
  $("replay").addEventListener("click", () => {
    uniforms.wave.value = 0;
  });

  const matrix = new THREE.Matrix4();
  const project = (x, y, z) => {
    const m = matrix.elements,
      w = m[3] * x + m[7] * y + m[11] * z + m[15];
    if (w <= 0) return null;
    return [
      (((m[0] * x + m[4] * y + m[8] * z + m[12]) / w + 1) * W) / 2,
      ((1 - (m[1] * x + m[5] * y + m[9] * z + m[13]) / w) * H) / 2,
      w,
    ];
  };
  const nearest = (x, y, radius) => {
    let best = -1,
      score = 1;
    for (let i = 0; i < count; i++) {
      const p = project(position[3 * i], position[3 * i + 1], position[3 * i + 2]);
      if (!p) continue;
      // Prefer the stops of the tour, then stars that are lit.
      const s =
        Math.hypot(p[0] - x, p[1] - y) / radius +
        (reach[i] < 0 ? 0.35 : 0) -
        (stopOf.has(i) ? 0.5 : 0);
      if (s < score) {
        score = s;
        best = i;
      }
    }
    return best;
  };

  // ------------------------------------------------------------------ selection
  let selected = root,
    mode = "uses",
    speed = 1,
    end = 0;
  const listButton = (i, title, detail, choose) => {
    const button = document.createElement("button"),
      small = document.createElement("small");
    button.type = "button";
    button.className = "proof-result";
    button.dataset.fact = i;
    small.textContent = detail;
    button.append(title, small);
    button.addEventListener("click", choose);
    return button;
  };
  const factButton = (i) => listButton(i, shortName(i), theoryOf(i), () => select(i));
  const select = (i, fly = true) => {
    selected = i;
    const next = mode === "uses" ? deps : users;
    const found = search(i, next);
    for (let k = 0; k < count; k++) reach[k] = found.depth[k];
    stars.attributes.reach.needsUpdate = true;

    // Past a few thousand lines the picture clogs up, so large selections
    // keep one shortest path to every star.
    let edges = 0;
    for (const k of found.order) edges += next[k].length;
    const sparse = edges > 4000;
    if (sparse) edges = found.order.length - 1;
    const points = new Float32Array(6 * edges),
      tint = new Float32Array(6 * edges),
      at = new Float32Array(2 * edges);
    let e = 0;
    for (const k of found.order)
      for (const j of next[k]) {
        if (sparse && found.parent[j] !== k) continue;
        points.set(
          [
            position[3 * k],
            position[3 * k + 1],
            position[3 * k + 2],
            position[3 * j],
            position[3 * j + 1],
            position[3 * j + 2],
          ],
          6 * e,
        );
        palette[groupOf[k]].toArray(tint, 6 * e);
        palette[groupOf[j]].toArray(tint, 6 * e + 3);
        at.set([found.depth[k], found.depth[k] + 1], 2 * e);
        e++;
      }
    beams.geometry.dispose();
    beams.geometry = new THREE.BufferGeometry();
    beams.geometry.setAttribute("position", new THREE.BufferAttribute(points, 3));
    beams.geometry.setAttribute("tint", new THREE.BufferAttribute(tint, 3));
    beams.geometry.setAttribute("at", new THREE.BufferAttribute(at, 1));
    // Thousands of overlapping lines add up, so each one gets fainter.
    beamMaterial.uniforms.strength.value = Math.min(0.55, Math.max(0.09, 3 / Math.sqrt(edges + 1)));
    end = found.deepest + 3;
    speed = Math.max(1.6, end / 6);
    uniforms.wave.value = reduced.matches ? end : 0;
    uniforms.focus.value = 1;

    const chain = [];
    if (fromRoot.depth[i] > 0) for (let k = i; k >= 0; k = fromRoot.parent[k]) chain.unshift(k);
    trail.geometry.dispose();
    trail.geometry = new THREE.BufferGeometry().setFromPoints(chain.map(place));
    trail.visible = chain.length > 1;

    const total = found.order.length - 1,
      direct = next[i].length;
    const stop = stopOf.get(i);
    $("fact").hidden = false;
    $("fact-kind").textContent = stop
      ? `${stop.kind} · ${stop.chapter}`
      : `Fact · ${groups[groupOf[i]][0]}`;
    $("fact-title").textContent = stop?.title ?? shortName(i);
    $("fact-about").textContent = stop?.about ?? "";
    $("fact-about").hidden = !stop;
    const where = $("fact-name"),
      page = pages[theoryOf(i)];
    where.replaceChildren(names[i], page ? " · " : "");
    if (page) {
      const link = document.createElement("a");
      link.href = `${page}#${encodeURIComponent(names[i])}%7Cfact`;
      link.target = "_blank";
      link.rel = "noreferrer";
      link.textContent = "Open in Isabelle";
      where.append(link);
    }
    const facts = (n) => `${number(n)} ${n === 1 ? "fact" : "facts"}`;
    const library = GALAXY.library[i];
    const outside = library
      ? ` Its own proof uses ${facts(library)} from outside the project.`
      : "";
    $("fact-count").textContent =
      mode === "uses"
        ? total
          ? `Rests on ${facts(total)}, ${number(direct)} of them directly, up to ${found.deepest} ${found.deepest === 1 ? "step" : "steps"} deep.${outside}`
          : `Uses no other project fact.${outside}`
        : total
          ? `${facts(total)} ${total === 1 ? "rests" : "rest"} on this one, ${number(direct)} of them directly.`
          : "No other project fact uses this one.";
    $("chain-box").hidden = chain.length < 2;
    $("chain").replaceChildren(...chain.map(factButton));
    $("direct-title").textContent =
      mode === "uses" ? `Direct uses (${number(direct)})` : `Used directly by (${number(direct)})`;
    $("direct").replaceChildren(
      ...[...next[i]]
        .sort((a, b) => users[b].length - users[a].length)
        .slice(0, 200)
        .map(factButton),
    );
    $("mode-uses").setAttribute("aria-pressed", mode === "uses");
    $("mode-used").setAttribute("aria-pressed", mode === "used");
    for (const button of document.querySelectorAll("#tour button, #labels button"))
      button.setAttribute("aria-current", Number(button.dataset.fact) === i);
    const k = stops.indexOf(stop);
    $("tour-prev").disabled = k <= 0;
    $("tour-next").disabled = k === stops.length - 1;
    $("tour-next").textContent = k < 0 ? "Start the tour →" : "Next in the tour →";
    if (fly) {
      wish.target.copy(i === root ? new THREE.Vector3() : place(i).multiplyScalar(0.75));
      wish.distance = i === root ? homeDistance : Math.min(wish.distance, homeDistance * 0.62);
    }
  };
  $("mode-uses").addEventListener("click", () => {
    mode = "uses";
    select(selected, false);
  });
  $("mode-used").addEventListener("click", () => {
    mode = "used";
    select(selected, false);
  });
  const walk = (delta) => {
    mode = "uses";
    idle = false;
    select(stops[Math.max(0, stops.indexOf(stopOf.get(selected)) + delta)].fact);
  };
  $("tour-prev").addEventListener("click", () => walk(-1));
  $("tour-next").addEventListener("click", () => walk(1));
  $("reset").addEventListener("click", () => {
    mode = "uses";
    idle = true;
    Object.assign(wish, HOME);
    select(root);
  });

  // ------------------------------------------------------------------ panel
  const stat = (value, label) => {
    const div = document.createElement("div"),
      strong = document.createElement("strong");
    strong.textContent = number(value);
    div.append(strong, label);
    return div;
  };
  $("stats").replaceChildren(
    stat(count, "facts"),
    stat(fromRoot.order.length - 1, "below the theorem"),
    stat(fromRoot.deepest, "steps deep"),
  );
  $("tour").append(
    ...tour.map(([chapter, list], c) => {
      const part = document.createElement("section"),
        heading = document.createElement("h2");
      heading.textContent = chapter;
      if (c === 0) part.className = "results";
      part.append(
        heading,
        ...list.map(([fact, kind, title]) =>
          listButton(fact, title, `${kind} · ${shortName(fact)}`, () => {
            mode = "uses";
            idle = false;
            select(fact);
          }),
        ),
      );
      return part;
    }),
  );
  $("legend").append(
    ...groups.map(([name, colour]) => {
      const item = document.createElement("span"),
        dot = document.createElement("i");
      dot.style.background = colour;
      item.append(dot, name);
      return item;
    }),
  );
  const results = $("results"),
    field = $("search");
  let matches = [];
  const lower = names.map((n) => n.toLowerCase());
  field.addEventListener("input", () => {
    const words = field.value.toLowerCase().split(/\s+/).filter(Boolean);
    matches = words.length
      ? lower.flatMap((n, i) => (words.every((w) => n.includes(w)) ? [i] : []))
      : [];
    matches.sort((a, b) => users[b].length - users[a].length);
    results.replaceChildren(...matches.slice(0, 40).map(factButton));
    if (words.length && !matches.length)
      results.append(
        Object.assign(document.createElement("p"), {
          className: "proof-muted",
          textContent: "No fact has that name.",
        }),
      );
  });
  field.addEventListener("keydown", (e) => {
    if (e.key === "Enter" && matches.length) select(matches[0]);
    if (e.key === "Escape") {
      field.value = "";
      results.replaceChildren();
    }
  });

  // ------------------------------------------------------------------ frames
  const hover = $("hover");
  let before = performance.now(),
    hovered = -1;
  const frame = (now) => {
    const dt = Math.min(0.05, (now - before) / 1000);
    before = now;
    if (idle && !reduced.matches) wish.yaw += dt * 0.035;
    const k = reduced.matches ? 1 : 1 - Math.exp(-dt * 3.2);
    view.yaw += (wish.yaw - view.yaw) * (touches.size ? 1 : k);
    view.pitch += (wish.pitch - view.pitch) * (touches.size ? 1 : k);
    view.distance += (wish.distance - view.distance) * k;
    view.target.lerp(wish.target, k);
    camera.position
      .set(
        Math.sin(view.yaw) * Math.cos(view.pitch),
        Math.sin(view.pitch),
        Math.cos(view.yaw) * Math.cos(view.pitch),
      )
      .multiplyScalar(view.distance)
      .add(view.target);
    camera.lookAt(view.target);
    camera.updateMatrixWorld();
    matrix.multiplyMatrices(camera.projectionMatrix, camera.matrixWorldInverse);
    uniforms.time.value = reduced.matches ? 0 : now / 1000;
    uniforms.wave.value = Math.min(end, uniforms.wave.value + dt * speed);
    renderer.render(scene, camera);

    const taken = [],
      cardLeft = innerWidth <= 700 ? W : W - $("fact").offsetWidth - 34,
      cardBottom = $("fact").offsetTop + $("fact").offsetHeight + 8;
    // Later labels give way to earlier ones: the selection, then the results.
    const rank = (label) => (Number(label.el.dataset.fact) === selected ? 0 : label.rank);
    for (const label of [...labels].sort((a, b) => rank(a) - rank(b))) {
      const p = project(label.point.x, label.point.y, label.point.z);
      label.width ??= label.el.offsetWidth;
      label.height ??= label.el.offsetHeight;
      const x = p && (label.region ? p[0] - label.width / 2 : p[0] + 9),
        y = p && p[1] - label.height / 2;
      const covered =
        !p ||
        (y < cardBottom && x + label.width > cardLeft) ||
        y < 62 ||
        y + label.height > H - 76 ||
        x < 4 ||
        x + label.width > W - 4;
      const clash =
        covered ||
        taken.some(
          ([l, t, r, b]) =>
            x < r + 6 && x + label.width > l - 6 && y < b + 4 && y + label.height > t - 4,
        );
      label.el.style.visibility = clash ? "hidden" : "visible";
      if (!clash) {
        taken.push([x, y, x + label.width, y + label.height]);
        label.el.style.transform = `translate(${x}px, ${y}px)`;
      }
    }
    const next = mouse && !touches.size ? nearest(mouse[0], mouse[1], 13) : -1;
    if (next !== hovered) {
      hovered = next;
      hover.hidden = hovered < 0;
      canvas.classList.toggle("pointing", hovered >= 0);
      if (hovered >= 0) hover.textContent = stopOf.get(hovered)?.title ?? names[hovered];
    }
    if (hovered >= 0)
      hover.style.transform = `translate(${Math.min(mouse[0] + 14, W - hover.offsetWidth - 8)}px, ${mouse[1] + 16}px)`;
    requestAnimationFrame(frame);
  };
  canvas.addEventListener("webglcontextlost", () => {
    $("map-status").textContent =
      "The browser stopped the 3D view. Reload the page to bring it back.";
    $("map-status").hidden = false;
  });
  $("map-status").hidden = true;
  if (reduced.matches) Object.assign(view, { distance: wish.distance });
  select(root);
  requestAnimationFrame(frame);
};

const fail = (message, error) => {
  $("map-status").textContent = message;
  $("stats").textContent = "";
  console.error(error);
};
try {
  const response = await fetch("assets/proof-galaxy.json");
  if (!response.ok) throw new Error(`assets/proof-galaxy.json: ${response.status}`);
  const data = await response.json();
  try {
    start(data);
  } catch (error) {
    fail(
      "This view needs WebGL, which the browser could not start. Turning on hardware acceleration in its settings and restarting it usually helps.",
      error,
    );
  }
} catch (error) {
  fail("The proof data could not be loaded.", error);
}
