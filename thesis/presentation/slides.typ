// The thesis talk. It opens like the thesis introduction (wrong answers,
// machine-checked proofs, Goblint's architecture), works through one example
// into the formal argument, demonstrates the playground live, and closes like
// the thesis conclusion (relevance to Goblint, limits, outlook).
#import "theme.typ": *
#import "../lib/code.typ": (
  claim-playground-link, decode-isabelle, isabelle-scripts, isabelle-syntax, isaconst, isalink,
  isalocale, isathm, isatype, listing, playground-link, site,
)
#import "../lib/claims.typ": claim-check, claim-snapshot, snapshot-cluster-of, snapshot-verdict
#import "../lib/sources.typ": thy
#import "../lib/stats.typ": stat
#import "../lib/theme.typ": metro

#show: deck
// Isabelle sub- and superscripts, as the thesis renders them.
#show raw.where(lang: "isabelle"): isabelle-scripts

#let pg(name) = "/shared/generated/playground/" + name
#let svg(name) = "/shared/generated/svg/" + name + ".svg"

#let code-card(body, w: 520pt, size: 24pt) = block(
  width: w,
  radius: 12pt,
  fill: rgb("#EAEFEF"),
  stroke: 1pt + pale,
  inset: (x: 26pt, y: 20pt),
  {
    set text(size: size)
    set par(leading: 0.5em)
    body
  },
)
// A VIMP listing at slide size, linked to the playground by its tag.
#let vimp(src, size: 24pt, ..args) = {
  set text(size: size)
  listing(src, lang: "c", ..args)
}

#let verdict-colour(v) = if v == "PROVED" { green } else if v == "REFUTED" {
  red
} else if v == "DEAD" { grey } else { amber }
#let verdict-tag(v) = box(inset: (x: 10pt, y: 5pt), radius: 6pt, fill: verdict-colour(v), text(
  fill: white,
  size: 20pt,
  weight: "bold",
  v,
))

// A coverage obligation's name, in the thesis's small capitals.
#let ob(name) = text(fill: vb.locale, weight: "bold", smallcaps(name))

// ============================================================ Motivation

#page(fill: night, margin: 0pt)[
  #metadata((
    id: 1,
    title: [Voblint],
    seconds: 20,
    notes: [
      Introduce yourself in one sentence. Voblint is short for verified
      Goblint. The question of the talk: can we trust what a program analyzer
      says?
    ],
  )) <talk-slide>
  #set text(fill: white)
  #block(height: 400pt, clip: true, width: 100%, image("assets/banner.png", width: 100%))
  #align(center)[
    #v(14pt)
    #text(size: 60pt, weight: "bold")[Voblint]
    #v(-16pt)
    #text(size: 28pt)[Towards a Verified Goblint-Style Analysis Pipeline in Isabelle/HOL]
    #v(10pt)
    #text(size: 22pt, fill: grey)[
      Manuel Lerchner · Master's thesis · Technical University of Munich\
      Supervisors: Alexandra Graß and Helmut Seidl
    ]
  ]
]

#talk-slide(
  2,
  [Goblint: an #b(blue)[abstract interpreter for C]],
  45,
  section: [Motivation],
  [
    // Excerpts of Goblint regression tests and the result each test expects.
    #let cases = (
      (
        "04-mutex/25",
        "void *t_fun(void *arg) { x++; }\npthread_create(&id1, NULL, t_fun, NULL);\npthread_create(&id2, NULL, t_fun, NULL);",
        red,
        [data race on x],
      ),
      (
        "74-invalid_deref/18",
        "int *ptr = malloc(sizeof(int));\nfree(ptr);\n*ptr = 43;",
        red,
        [use after free],
      ),
      ("39-signed-overflows/15", "int x, y;\nbad = x / y;", red, [division might be zero]),
      ("78-termination/02", "while (1) { continue; }", red, [loop does not terminate]),
      (
        "39-signed-overflows/02",
        "int x = 0;\nwhile (x != 42) {\n  x++; __goblint_check(x >= 1);\n}",
        green,
        [check holds],
      ),
    )
    #align(center, cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let w = 13.0 // card width
      let gx = w + 4.6
      let line-h = 0.68
      // Stack the cards top-down; each is a file label plus its code lines.
      let heights = cases.map(((_, code, ..)) => 1.15 + code.split("\n").len() * line-h)
      let gap = 0.35
      let total = heights.sum() + gap * (cases.len() - 1)
      let gy = 0
      let y = total / 2
      for (i, (file, code, c, verdict)) in cases.enumerate() {
        let h = heights.at(i)
        let mid = y - h / 2
        rect((0, y), (w, y - h), radius: 0.2, fill: white, stroke: 1.5pt + pale)
        content((0.4, y - 0.22), anchor: "north-west", {
          set par(leading: 0.45em)
          text(size: 13pt, fill: grey, file)
          linebreak()
          for (j, l) in code.split("\n").enumerate() {
            if j > 0 { linebreak() }
            text(size: 15pt, raw(l, lang: "cpp"))
          }
        })
        bezier(
          (w, mid),
          (gx - 1.85, gy),
          (w + 2.2, mid),
          (gx - 2.6, gy),
          stroke: 1.8pt + grey.lighten(20%),
        )
        let oy = mid
        content((gx + 4.0, oy), anchor: "west", name: "out" + str(i), box(
          inset: (x: 12pt, y: 7pt),
          radius: 8pt,
          fill: c,
          text(size: 20pt, fill: white, weight: "bold", verdict),
        ))
        bezier(
          (gx + 1.85, gy),
          "out" + str(i) + ".west",
          (gx + 2.8, gy),
          (gx + 2.6, oy),
          stroke: 2pt + c.lighten(25%),
          mark: (end: ">", fill: c),
        )
        y -= h + gap
      }
      circle((gx, gy), radius: 1.85, fill: white, stroke: 3pt + blue)
      content((gx, gy), image("assets/goblint.svg", width: 2.4cm))
    }))
  ],
  sources: [Excerpts of Goblint's regression tests and their expected results (goblint/analyzer, tests/regression, commit 17d08e4)],
  notes: [
    The analyzer this work is modelled on. Goblint is an abstract interpreter
    for C, developed at TUM and the University of Tartu. It analyzes a program
    without running it and warns about data races, memory errors, arithmetic
    errors such as division by zero, and nontermination, and it proves
    user-written checks. These are excerpts of its own regression tests, each
    with the result the test expects. The tests turn on the analyses they need,
    for example use-after-free or termination.
  ],
)


// Two programs whose runs reach three (x, y) pairs before 1 / (y - x), read
// from the source. The box is the analyzer's interval state at the check, and
// the verdicts are its output.
#let division-runs = (
  "division-proved": ((1, 3), (2, 5), (1, 5)),
  "division-alarm": ((1, 2), (2, 5), (4, 5)),
)
#let division-state(name) = claim-check(name, "y != x").at(4)
#let division-verdict(name) = claim-check(name, "y != x").at(3)
// The box, from the state "y=[a,b], x=[c,d]", as ((x-lo, x-hi), (y-lo, y-hi)).
#let division-box(name) = {
  let m = division-state(name).match(regex("^y=\[(-?\d+),(-?\d+)\], x=\[(-?\d+),(-?\d+)\]$"))
  assert(m != none, message: "unexpected state " + division-state(name))
  let (y0, y1, x0, x1) = m.captures.map(int)
  ((x0, x1), (y0, y1))
}

#let division-source(name) = read("/shared/programs/" + name + ".vimp").trim()
// The characters where the two programs differ, marked in each listing.
#let division-diff(name) = {
  let ours = division-source(name).split("\n")
  let other = division-source(if name == "division-proved" { "division-alarm" } else {
    "division-proved"
  }).split("\n")
  assert(ours.len() == other.len(), message: "the division programs differ in their line count")
  let marks = ()
  for (i, (l, r)) in ours.zip(other).enumerate() {
    if l == r { continue }
    let a = l.clusters()
    let b = r.clusters()
    let first = range(calc.min(a.len(), b.len())).find(j => a.at(j) != b.at(j))
    let last = range(1, calc.min(a.len(), b.len()) + 1).find(j => (
      a.at(a.len() - j) != b.at(b.len() - j)
    ))
    marks.push((line: i + 1, start: first + 1, end: a.len() - last + 1, fill: marker.darken(10%)))
  }
  marks
}

#let division-plot(name, show-box: true) = cetz.canvas(length: 1cm, {
  import cetz.draw: *
  let runs = division-runs.at(name)
  let s = 1.2
  let p((x, y)) = (x * s, y * s)
  // The bad states of 1 / (y - x).
  line(p((0, 0)), p((6, 6)), stroke: 2.5pt + red)
  content(p((6, 6)), anchor: "south-west", padding: 0.05, text(
    size: 16pt,
    fill: red,
    weight: "bold",
  )[y = x])
  // Axes.
  line(p((0, 0)), p((0, 6.4)), stroke: 1pt + grey, mark: (end: ">", fill: grey))
  content(p((0, 6.4)), anchor: "south", padding: 0.1, text(size: 16pt, fill: grey)[y])
  line(p((0, 0)), p((6.4, 0)), stroke: 1pt + grey, mark: (end: ">", fill: grey))
  content(p((6.4, 0)), anchor: "west", padding: 0.1, text(size: 16pt, fill: grey)[x])
  if show-box {
    let ((x0, x1), (y0, y1)) = division-box(name)
    let hull(i) = (calc.min(..runs.map(r => r.at(i))), calc.max(..runs.map(r => r.at(i))))
    assert(
      ((x0, x1), (y0, y1)) == (hull(0), hull(1)),
      message: name + ": the analyzer's box is not the box around the runs",
    )
    rect(
      p((x0 - 0.2, y0 - 0.2)),
      p((x1 + 0.2, y1 + 0.2)),
      radius: 0.15,
      fill: blue.transparentize(80%),
      stroke: 2.5pt + blue,
    )
  }
  for r in runs { circle(p(r), radius: 0.2, fill: amber, stroke: 1.5pt + white) }
})

#let division-panel(name, step, from) = {
  let verdict = division-verdict(name)
  let c = if verdict == "PROVED" { green } else { red }
  if step < from {
    hide(division-plot(name))
  } else {
    grid(
      columns: (auto, 1fr),
      column-gutter: 12pt,
      align: horizon,
      division-plot(name, show-box: step > from),
      vimp(division-source(name), claim: name, size: 14pt, highlights: division-diff(name)),
    )
  }
  v(8pt)
  // The verdict keeps its space before it appears, so the legend stays put.
  let shown = if step > from { x => x } else { hide }
  {
    shown(align(center, box(inset: (x: 14pt, y: 8pt), radius: 8pt, fill: c, text(
      size: 20pt,
      fill: white,
      weight: "bold",
    )[y ≠ x: #verdict])))
  }
}

#talk-slide(
  3,
  [Abstract interpretation computes with #b(blue)[sets of states]],
  60,
  section: [Motivation],
  steps: 4,
  step => [
    #grid(
      columns: (1fr, 1fr),
      column-gutter: 30pt,
      division-panel("division-proved", step, 1), division-panel("division-alarm", step, 3),
    )
    #v(14pt)
    #align(center, text(size: 22pt)[
      #text(fill: amber, weight: "bold")[●] values runs reach #h(28pt)
      #text(fill: blue, weight: "bold")[▭] the analysis's interval box #h(28pt)
      #text(fill: red, weight: "bold")[—] where `1 / (y - x)` fails
    ])
  ],
  sources: [Voblint's interval analysis (claims division-proved, division-alarm)],
  notes: [
    How can Goblint warn without running the program? Tests run finitely
    many inputs; an abstract interpreter covers every run at once.
    Before the division 1 / (y - x), the runs of this program reach three
    points (orange). It is safe if none lies on the line y = x. The analysis
    never enumerates runs. It keeps one interval per variable, a box (blue),
    and the box misses the line, so y ≠ x is proved for every run, tested or
    not. Move the points and still no run lies on the line, but the box meets
    it, so the check stays unknown and the division draws a warning. The box
    is sound but imprecise. A relational domain such as octagons, which keeps
    y − x between 1 and 3, would prove this one, and more precise domains and
    calling contexts are what the analyses add.
  ],
)

#talk-slide(
  4,
  [Goblint is a large program, and its claims #b(red)[can be wrong]],
  40,
  section: [Motivation],
  steps: 3,
  step => [
    #align(center, cetz.canvas(length: 1.22cm, {
      import cetz.draw: *
      // The program.
      merge-path(fill: white, stroke: 2pt + ink, close: true, {
        line((0, -2.6), (3.6, -2.6), (3.6, 1.8), (2.6, 2.8), (0, 2.8))
      })
      line((2.6, 2.8), (2.6, 1.8), (3.6, 1.8), stroke: 2pt + ink)
      for (i, w) in ((0, 2.2), (1, 2.8), (2, 1.6), (3, 2.6), (4, 2.0), (5, 2.4)) {
        line((0.45, 1.6 - i * 0.7), (0.45 + w, 1.6 - i * 0.7), stroke: 5pt + pale)
      }
      content((1.8, -3.0), anchor: "north", text(size: 20pt, weight: "bold")[program.c])
      line((4.0, 0.1), (5.4, 0.1), stroke: 3pt + grey, mark: (end: ">", fill: grey))

      // Goblint: closed, then opened onto its parts.
      let (x0, x1, y0, y1) = (5.7, 18.3, -3.6, 3.8)
      rect(
        (x0, y0),
        (x1, y1),
        radius: 0.4,
        fill: if step == 1 { night } else { white },
        stroke: 3pt + if step == 1 { night } else { blue },
      )
      if step == 1 {
        content(((x0 + x1) / 2, 0.6), image("assets/goblint.svg", width: 3.2cm))
        content(((x0 + x1) / 2, -2.4), text(size: 24pt, fill: white, weight: "bold")[Goblint])
      } else {
        content((x0 + 0.4, y1 - 0.35), anchor: "north-west", text(
          size: 18pt,
          fill: blue,
          weight: "bold",
        )[Goblint · ≈ 82,000 lines of OCaml])
        let part(cx, cy, big, small) = {
          rect(
            (cx - 1.85, cy - 1.05),
            (cx + 1.85, cy + 1.05),
            radius: 0.2,
            fill: paper,
            stroke: 1.5pt + pale,
          )
          content((cx, cy + 0.25), text(size: 22pt, weight: "bold", big))
          content((cx, cy - 0.5), text(size: 14pt, fill: grey, small))
        }
        let xs = (x0 + 2.2, (x0 + x1) / 2, x1 - 2.2)
        part(xs.at(0), 1.1, [CIL], [C front end])
        part(xs.at(1), 1.1, [≈ 60], [analyses])
        part(xs.at(2), 1.1, [domains], [intervals, sets, …])
        part(xs.at(0), -1.9, [contexts], [per call])
        part(xs.at(1), -1.9, [solvers], [TD3, SLR, worklist])
        part(xs.at(2), -1.9, [321], [options])
      }

      // Claims about the program.
      let claims = (
        ([no data race on `x`], green),
        ([`x / y` never divides by 0], green),
        ([`c % 2 == 1` always holds], if step >= 3 { red } else { green }),
      )
      for (i, (body, c)) in claims.enumerate() {
        let y = 2.2 - i * 2.2
        bezier(
          (x1 + 0.3, 0.1),
          (21.0, y),
          (x1 + 1.4, 0.1),
          (19.8, y),
          stroke: 2pt + c.lighten(25%),
          mark: (end: ">", fill: c),
        )
        content((21.2, y), anchor: "west", box(
          inset: (x: 12pt, y: 8pt),
          radius: 8pt,
          fill: c,
          text(size: 20pt, fill: white, weight: "bold")[#if c == red [✗] else [✓] #body],
        ))
      }
    }))
    // The issue tracker answers the claims: many of them did not hold.
    #reveal(step >= 3, align(center, text(size: 24pt)[
      A run with `c = -5` gives `c % 2 == -1`: C's remainder keeps the sign.
    ]))
  ],
  sources: [goblint/analyzer at 17d08e4 (src/, options.schema.json) · Goblint issue 1156, pull request 1161],
  notes: [
    Seen from outside, Goblint is a function: it takes a C program and returns
    claims about it, such as that there is no data race or that a check always
    holds. Inside, it is a large program with many moving parts: a C front end,
    about sixty analyses, their abstract domains, calling contexts, several
    solvers and over three hundred options, in about 82,000 lines of OCaml.
    Like any program of that size it has bugs, and some of them produce claims
    that do not hold for real runs. Goblint claimed c % 2 == 1 for c = −5 or
    −7. In C the remainder truncates toward zero, so the answer is −1; the
    congruence domain ignored the sign of the dividend.
  ],
)

// Goblint's own issue tracker, as the user captured it on 30 November 2026.
#talk-slide(
  5,
  [Not a single case: Goblint's issues labeled #b(red)[unsound]],
  25,
  section: [Motivation],
  align(center, block(radius: 10pt, clip: true, image(
    "assets/goblint-unsound-issues.png",
    height: 470pt,
  ))),
  notes: [
    This is not a single case. Goblint's own tracker on 30 November 2026:
    86 open and 285 closed issues and pull requests carry the label
    unsound, the latest from the last two weeks. A wrong claim is worse than
    no claim: nobody looks for the error.
  ],
)

// Theorems added per year: Isabelle's Archive of Formal Proofs counts the
// lemma/theorem/corollary/proposition commands of each entry under its
// submission year (mirror-afp-devel at 9ee8843, 28 Nov 2026); Lean's Mathlib
// counts theorem/lemma commands at each year's end (mathlib to 2022, mathlib4
// from 2023, to 1 Dec 2026). Both count source commands, not generated facts.
#let proof-years = csv("assets/theorems-per-year.csv", row-type: dictionary).map(r => (
  int(r.year),
  int(r.isabelle_afp),
  int(r.lean_mathlib),
))
#let theorems-per-dot = 5000


// A red wavy underline, as an editor draws under a warning.
#let squiggly(body, shown: true) = box({
  body
  if shown {
    place(bottom + left, dy: 5pt, context {
      let w = measure(body).width
      let n = calc.floor(w / 3pt)
      curve(
        stroke: 1.6pt + red,
        curve.move((0pt, 0pt)),
        ..range(1, n + 1).map(i => curve.line((i * 3pt, if calc.odd(i) { 3pt } else { 0pt }))),
      )
    })
  }
})

#talk-slide(
  6,
  [A third layer: #b(green)[a proof of the analyzer]],
  40,
  section: [Motivation],
  steps: 3,
  step => {
    let band(n, c, name, desc, visual) = block(
      width: 100%,
      height: 104pt,
      above: 0pt,
      below: 0pt,
      radius: 14pt,
      fill: c.lighten(92%),
      stroke: 2pt + c,
      inset: (x: 22pt, y: 10pt),
      grid(
        columns: (56pt, 470pt, 1fr),
        column-gutter: 22pt,
        align: horizon,
        circle(radius: 26pt, fill: c, stroke: none, align(center + horizon, text(
          size: 28pt,
          fill: white,
          weight: "bold",
          str(n),
        ))),
        [
          #text(size: 27pt, weight: "bold", fill: c.darken(10%), name)
          #v(-14pt)
          #text(size: 19pt, desc)
        ],
        align(right + horizon, visual),
      ),
    )
    let link-up(c, label) = block(height: 40pt, above: 0pt, below: 0pt, inset: (left: 41pt), align(
      horizon,
      text(
        size: 19pt,
        fill: c,
        weight: "bold",
      )[#text(size: 28pt)[↑] #h(10pt) #label],
    ))
    let code-line(body) = text(size: 17pt, fill: rgb("#D4D4D4"), body)
    let editor = block(width: 330pt, radius: 10pt, fill: night, inset: (x: 16pt, y: 12pt), align(
      left,
      {
        set par(leading: 0.5em)
        code-line(raw("int average(int sum, int n) {"))
        linebreak()
        code-line[#raw("  return ")#squiggly(raw("sum / n"), shown: step >= 2)#raw(";")]
        linebreak()
        code-line(raw("}"))
      },
    ))
    let hover = reveal(step >= 2, box(
      fill: white,
      stroke: 1pt + pale,
      radius: 6pt,
      inset: (x: 10pt, y: 7pt),
      text(size: 16pt)[#text(fill: red)[⚠] division might be zero],
    ))

    band(1, grey.darken(30%), [The program], [C code, as you write it], stack(
      dir: ltr,
      spacing: 14pt,
      align(horizon, hover),
      editor,
    ))
    reveal(step >= 2, link-up(blue, [warns about one program]))
    reveal(step >= 2, band(
      2,
      blue,
      [The analyzer],
      [reads the code without running it and underlines what might go wrong.
        Ideally, it never misses an error.],
      image("assets/goblint.svg", height: 84pt),
    ))
    reveal(step >= 3, link-up(green, [proves it right, for every program]))
    reveal(step >= 3, band(
      3,
      green,
      [A proof about the analyzer],
      [shows once that the analyzer never misses an error it looks for.
        A proof assistant checks every step.],
      stack(
        dir: ltr,
        spacing: 16pt,
        align(horizon, box(inset: (x: 12pt, y: 8pt), radius: 8pt, fill: green, text(
          size: 19pt,
          fill: white,
          weight: "bold",
        )[✓ every program])),
        image("assets/isabelle.svg", height: 84pt),
      ),
    ))
  },
  sources: [Illustrative program],
  notes: [
    Three layers. At the bottom is the program someone writes. Above it sits
    the analyzer: think of the squiggly lines your editor draws under code that
    might fail. It checks one program at a time, and ideally it never misses
    an error. Slides ago we saw that Goblint's claims can be wrong, so we add a
    third layer: a proof about the analyzer itself. It is done once, for every
    program the analyzer will ever see, and a proof assistant checks each
    step.
  ],
)

// Isabelle's generated OCaml for one function: build.py lifts it from the
// exported code and passes it in, so the slide shows what was generated.
#let plus-parity-ocaml = sys.inputs.at(
  "plus-parity-ocaml",
  default: "(* pixi run slides fills this in *)",
)

#talk-slide(
  7,
  [Isabelle is also a #b(blue)[programming language]],
  40,
  section: [Motivation],
  steps: 3,
  step => {
    let pane(c, header, body) = block(
      width: 100%,
      radius: 12pt,
      fill: c.lighten(93%),
      stroke: 2pt + c,
      inset: (x: 18pt, y: 14pt),
      {
        text(size: 20pt, weight: "bold", fill: c.darken(10%), header)
        v(2pt)
        body
      },
    )
    let target(what, how) = box(
      width: 100%,
      radius: 10pt,
      fill: white,
      stroke: 1.5pt + pale,
      inset: (x: 12pt, y: 10pt),
      align(center, text(size: 18pt)[#text(weight: "bold", what): #text(fill: grey, how)]),
    )
    align(center, text(size: 22pt)[
      Datatypes, functions and pattern matching, as in OCaml or Haskell, plus a logic to
      #b(green)[prove facts about them].
    ])
    v(10pt)
    grid(
      columns: (560pt, 110pt, 1fr),
      column-gutter: 14pt,
      align: horizon,
      pane(green, [Isabelle/HOL: a function and a lemma about it], {
        set text(size: 13pt)
        thy("plus_parity")
        thy("parity_plus_sound")
        align(right, text(size: 16pt, fill: green, weight: "bold")[✓ proved by case analysis])
      }),
      reveal(step >= 2, align(center, stack(
        spacing: 6pt,
        text(size: 17pt, fill: blue, raw("export_code")),
        text(size: 54pt, fill: blue)[⟶],
      ))),
      stack(
        spacing: 12pt,
        reveal(step >= 2, pane(blue, [Generated OCaml], {
          set par(leading: 0.42em)
          text(size: 12pt, raw(plus-parity-ocaml, lang: "ocaml", block: true))
        })),
        reveal(step >= 3, grid(
          columns: (1fr, 1fr),
          column-gutter: 10pt,
          target([native], [command line]), target([browser], [WebAssembly]),
        )),
      ),
    )
    v(8pt)
    reveal(step >= 3, align(center, text(size: 22pt)[
      The proofs are about #b(green)[the same function that runs].
      #text(size: 17pt, fill: grey)[Trusted: Isabelle's code generator and the OCaml compiler.]
    ]))
  },
  sources: [#isathm("parity_plus_sound") · `codegen/generated/ml/Voblint_Generated.ml` · thesis ch. 12, the executable analyzer],
  notes: [
    A proof assistant such as Isabelle or Lean is also a functional
    programming language: you define datatypes and functions with pattern
    matching, as in OCaml or Haskell, and then prove facts about them. Here
    is a real function from Voblint, addition on parities, and the lemma that
    it is sound. Because the analyzer is such a program, the whole analyzer
    can live inside Isabelle. Isabelle's code generator then exports it as
    OCaml, which we compile to a native command-line tool and, with
    WebAssembly, to the browser. The proofs are about the very function that
    runs. What we trust is the code generator and the OCaml compiler.
  ],
)



// ======================================================= Language, example

#talk-slide(
  8,
  [Our language: VIMP, #b(blue)[a small C]],
  40,
  section: [Example],
  [
    #set text(size: 22pt)
    // The grammar in the colours of the VIMP listings: keywords bold maroon,
    // operators red, alternatives grey; left-aligned so both columns line up.
    #let kw(w) = text(fill: vb.keyword, weight: "bold", w)
    #let o(x) = math.class("binary", text(fill: rgb("#D73A49"), x))
    #let alt = text(fill: grey)[$|$]
    #show math.equation.where(block: true): set align(left)
    #grid(
      columns: (1fr, 1fr),
      column-gutter: 50pt,
      [
        #text(weight: "bold")[Expressions] #h(8pt) #small[(#isatype("exp"))]
        $
          e ::= & n #alt x #alt e #o($+$) e #alt e #o($-$) e #alt e #o($*$) e #alt e #o($\/$) e #alt e #o($%$) e \
          #alt & e #o($<$) e #alt e #o($<=$) e #alt e #o($==$) e #alt dots \
          #alt & #o($!$) e #alt e #o($"&&"$) e #alt e #o($"||"$) e
        $
      ],
      [
        #text(weight: "bold")[Commands] #h(8pt) #small[(#isatype("gcom"))]
        $
          c ::= & x #o($:=$) e #alt kw("check")(e) #alt c; c \
           #alt & kw("if") (e) {c} kw("else") {c} #alt kw("while") (e) {c} \
           #alt & [x #o($:=$)] p(e, dots, e) #alt kw("return") e
        $
      ],
    )
    #v(1fr)
    #align(center, image(svg("island"), height: 300pt))
    #v(6pt)
    #align(center, text(size: 19pt, fill: rgb("#444"))[
      Why a new language: IMP2 and Simpl store operators as HOL functions, which the
      #b(blue)[executable] analyzer cannot inspect.
    ])
  ],
  sources: [Thesis §3.1 (syntax) and §3.7 (comparison with C11)],
  notes: [
    VIMP is a small imperative language modelled on C: integer expressions
    where comparisons yield 0 or 1, and commands with assignment, checks,
    conditionals, loops, calls with an optional result, and return. It has
    unbounded integers, globals, and recursive procedures with value
    parameters. It leaves out what makes C hard: pointers and the heap,
    arrays and structs, machine integers, threads. Every construct needs a
    semantics, a compiler case and a sound transfer function in every
    domain, so the language is kept small. The picture places VIMP inside
    the C that Goblint analyzes. Why not an existing Isabelle language? IMP2
    and Simpl represent an operator as a HOL function, and executable code
    cannot tell plus from times that way, but a domain picks its abstract operation
    by the operator.
  ],
)

#talk-slide(
  9,
  [A semantics defines #b(blue)[what a program does]],
  40,
  section: [Example],
  [
    #grid(
      columns: (1fr, auto),
      column-gutter: 50pt,
      align: horizon,
      [
        // Prose standards: a stack of pages.
        #align(center, cetz.canvas(length: 1cm, {
          import cetz.draw: *
          for i in range(7) {
            let d = (6 - i) * 0.18
            rect((d, d), (d + 3.6, d + 4.8), fill: white, stroke: 1.2pt + grey)
          }
          for j in range(8) {
            line((0.4, 4.2 - j * 0.45), (3.2, 4.2 - j * 0.45), stroke: 3pt + pale)
          }
        }))
        #v(6pt)
        #align(center)[
          #text(size: 24pt, weight: "bold")[C11: 701 pages of prose]\
          #text(size: 17pt, fill: grey)[ISO/IEC 9899, draft N1570]
          #v(10pt)
          #text(size: 22pt)[Python: "English rather than\ formal specifications"]\
          #text(size: 17pt, fill: grey)[Python Language Reference, §1]
        ]
      ],
      [
        #text(size: 24pt, weight: "bold")[VIMP: #b(blue)[`pstep`], one step at a time, in Isabelle]
        #v(10pt)
        #text(size: 22pt, fill: grey)[one run of `x = 1; y = x + 1`, one rule per step]
        #v(6pt)
        #let conf(c, s) = box(
          inset: (x: 10pt, y: 6pt),
          radius: 6pt,
          fill: white,
          stroke: 1.5pt + blue,
        )[#text(size: 26pt)[(#raw(c), #s)]]
        #let rule(r) = text(size: 20pt, fill: grey)[#r]
        #set par(leading: 0.4em)
        #grid(
          columns: (auto, auto),
          column-gutter: 14pt,
          row-gutter: 10pt,
          align: (left + horizon, left + horizon),
          conf("x = 1; y = x + 1", $s$), [],
          [#h(16pt)#text(size: 28pt, fill: blue)[$scripts(->)_p$] #h(
              10pt,
            ) #rule[assignment, inside a sequence]],
          [],

          conf("skip; y = x + 1", $s[x |-> 1]$), [],
          [#h(16pt)#text(size: 28pt, fill: blue)[$scripts(->)_p$] #h(
              10pt,
            ) #rule[drop the finished `skip`]],
          [],

          conf("y = x + 1", $s[x |-> 1]$), [],
          [#h(16pt)#text(size: 28pt, fill: blue)[$scripts(->)_p$] #h(10pt) #rule[assignment]], [],
          conf("skip", $s[x |-> 1, y |-> 2]$), [],
        )
        #v(10pt)
        #text(size: 20pt)[Every step follows one of #b(blue)[14 rules], one inductive definition.]
      ],
    )
  ],
  sources: [ISO/IEC 9899:201x, draft N1570 · The Python Language Reference, 1. Introduction · thesis, "Small-step source semantics"],
  notes: [
    To prove anything about VIMP programs, we need to say exactly what they
    do. For real languages that is written down in prose: the C11 standard
    draft has 701 pages, and Python's reference manual says it uses English
    rather than formal specifications. VIMP's semantics is a mathematical
    definition in Isabelle, pstep, in small-step style: one step at a time,
    from a configuration of remaining command and store to the next. Here is
    one run of x = 1; y = x + 1, each step justified by one rule. There are
    14 rules in total. The end-to-end theorem quantifies over exactly these
    runs. That they match C is argued in the thesis, not proved.
  ],
)

// ============================================================ Formal part


// One colour per activation of the bump example on every slide.
#let c-main = grey.darken(30%)
#let c-five = blue
#let c-four = vb.called
#let c-sem = amber

// Left figure, a labelled arrow, right figure.
#let step-slide(left, verb, note, right, cols: (1fr, auto, 1fr)) = grid(
  columns: cols,
  column-gutter: 20pt,
  align: horizon,
  align(center, left),
  align(center, stack(
    spacing: 8pt,
    text(size: 22pt, weight: "bold", fill: blue, verb),
    text(size: 60pt, fill: blue)[⟶],
    box(width: 170pt, text(size: 16pt, fill: grey, note)),
  )),
  align(center, right),
)

// The bump example's graph: `copies` lists (label, colour) per copy of bump,
// `states` maps "copy/node" to a note under that node.
#let bump-snap = claim-snapshot("bump-entry-snapshot")
#let bump-state(node, var) = (
  bump-snap.nodes.at(node).lines.find(l => l.starts-with(var + "=")).slice(var.len() + 1)
)
#let bump-graph(copies, states: (:)) = cetz.canvas(length: 1.4cm, {
  import cetz.draw: *
  let node(pos, name, c, key) = {
    rect(
      (pos.at(0) - 1.2, pos.at(1) - 0.32),
      (pos.at(0) + 1.2, pos.at(1) + 0.32),
      radius: 0.12,
      fill: c.lighten(88%),
      stroke: 1.5pt + c,
    )
    content(pos, text(size: 13pt, font: "DejaVu Sans Mono", name))
    let note = states.at(key, default: none)
    if note != none {
      content((pos.at(0) + 1.3, pos.at(1)), anchor: "west", text(
        size: 14pt,
        fill: c,
        weight: "bold",
        note,
      ))
    }
  }
  let edge(a, b, c) = line(a, b, stroke: 1.5pt + c, mark: (end: ">", fill: c, size: 0.22))
  let mains = ("entry_main", "pp2", "pp3", "pp4", "exit_main")
  let my(i) = -i * 1.4
  for (i, n) in mains.enumerate() {
    node((0, my(i)), n, c-main, "main/" + n)
    if i > 0 {
      let style = if n == "exit_main" { (paint: c-main, thickness: 1.5pt, dash: "dotted") } else {
        1.5pt + c-main
      }
      line((0, my(i - 1) - 0.32), (0, my(i) + 0.32), stroke: style, mark: (
        end: ">",
        fill: c-main,
        size: 0.22,
      ))
    }
  }
  content((0, 0.7), text(size: 16pt, weight: "bold", fill: c-main)[main])
  // A later copy starts level with pp3, so its call runs straight through the
  // first copy's gap between pp0 and exit_bump and its return passes below it.
  let cols = copies
    .enumerate()
    .map(((k, (label, c))) => (3.9 + k * 3.0, if k == 0 { -0.7 } else { my(2) }, label, c))
  for (k, (x, top, label, c)) in cols.enumerate() {
    content((x, if k == 0 { 0.7 } else { top + 0.75 }), text(
      size: 16pt,
      weight: "bold",
      fill: c,
    )[bump #label])
    for (i, n) in ("entry_bump", "pp0", "exit_bump").enumerate() {
      node((x, top - i * 1.4), n, c, label + "/" + n)
      if i > 0 { edge((x, top - (i - 1) * 1.4 - 0.32), (x, top - i * 1.4 + 0.32), c) }
    }
  }
  // Leaves and enters nodes horizontally; `dy` ports keep edges sharing a side apart.
  // `lead-out` and `lead-in` set how far each end runs horizontally before turning.
  let link(a, b, c, dashed: false, lead-out: 0.9, lead-in: 0.9) = {
    let s = if b.at(0) > a.at(0) { 1 } else { -1 }
    bezier(
      a,
      b,
      (a.at(0) + s * lead-out, a.at(1)),
      (b.at(0) - s * lead-in, b.at(1)),
      stroke: if dashed { (paint: c, thickness: 1.5pt, dash: "dashed") } else { 1.5pt + c },
      mark: (end: ">", fill: c, size: 0.22),
    )
  }
  let port = 0.12
  let (x0, top0, _, c0) = cols.first()
  let (x1, top1, _, c1) = cols.last()
  let shared = cols.len() == 1
  // pp2 enters the first copy and pp3 the last; their exits return to the next node.
  // Sharing one entry, pp2's call turns early and pp3's late, so they never meet.
  let (early, late) = if shared { ((0.25, 1.3), (1.3, 0.5)) } else { ((0.9, 0.9), (0.9, 0.9)) }
  link(
    (1.2, my(1)),
    (x0 - 1.2, top0 + if shared { port } else { 0 }),
    c0,
    dashed: true,
    lead-out: early.at(0),
    lead-in: early.at(1),
  )
  link(
    (1.2, my(2) + port),
    (x1 - 1.2, top1 - if shared { port } else { 0 }),
    c1,
    dashed: true,
    lead-out: late.at(0),
    lead-in: late.at(1),
  )
  link((x0 - 1.2, top0 - 2.8 + if shared { port } else { 0 }), (1.2, my(2) - port), c0)
  link((x1 - 1.2, top1 - 2.8 - if shared { port } else { 0 }), (1.2, my(3)), c1)
})

// One run of the bump example as (node, store) steps, numbered; the store
// shows the variables that matter. The activation picks the colour.
#let act-colours = (c-main, c-five, c-four)
#let bump-run = (
  (0, 1, "entry_main", [·]),
  (0, 2, "pp2", [·]),
  (1, 3, "entry_bump", $n = 5$),
  (1, 4, "pp0", $n = 5$),
  (1, 5, "exit_bump", $arrow.hook.l 6$),
  (0, 6, "pp3", $a = 6$),
  (2, 7, "entry_bump", $n = 4$),
  (2, 8, "pp0", $n = 4$),
  (2, 9, "exit_bump", $arrow.hook.l 5$),
  (0, 10, "pp4", $a = 6, b = 5$),
  (0, 11, "exit_main", $a = 6, b = 5$),
)
#let tup(a, k, node, store) = box(
  inset: (x: 6pt, y: 4pt),
  radius: 5pt,
  fill: act-colours.at(a).lighten(85%),
  stroke: 1.2pt + act-colours.at(a),
  text(size: 16pt)[#text(fill: c-sem, weight: "bold", str(k)) #h(2pt) (#raw(node), #store)],
)
#let trace-box(a, name, ctx) = block(
  width: 100%,
  inset: 8pt,
  radius: 8pt,
  stroke: 2pt + act-colours.at(a),
  fill: white,
  below: 8pt,
)[
  #text(size: 18pt, weight: "bold", fill: act-colours.at(a), name) #h(8pt) #text(
    size: 16pt,
    fill: act-colours.at(a),
    ctx,
  )\
  #bump-run.filter(r => r.at(0) == a).map(((a, k, n, s)) => tup(a, k, n, s)).join(h(5pt))
]

// Soundness at a node as nested sets, after the thesis's Fig. "intro-nest".
#let ring(c, title, rel, body, inner) = block(
  width: 100%,
  inset: (x: 16pt, top: 10pt, bottom: 12pt),
  radius: 14pt,
  fill: c.lighten(93%),
  stroke: 2pt + c,
)[
  #grid(
    columns: (1fr, auto),
    align: (left + horizon, right + horizon),
    [#text(size: 22pt, weight: "bold", fill: c, title) #h(10pt) #text(
        size: 17pt,
        fill: rgb("#444"),
        body,
      )],
    text(size: 22pt, fill: c, rel),
  )
  #if inner != none {
    v(4pt)
    inner
  }
]

// The analyzer's pipeline below, the theorem's chain of inclusions above,
// column by column. Activation traces have no stage in the pipeline: the
// analyzer never builds them, the proof only uses them to say what a
// per-context state has to cover.
#let chain-cell(c, title, sub, dashed: false) = box(
  width: 100%,
  height: 112pt,
  radius: 12pt,
  fill: if dashed { white } else { c.lighten(92%) },
  stroke: if dashed { (paint: c, thickness: 2pt, dash: "dashed") } else { 2pt + c },
  inset: (x: 8pt, y: 8pt),
  align(center + horizon, {
    text(size: 21pt, weight: "bold", fill: c.darken(10%), title)
    linebreak()
    text(size: 15pt, fill: rgb("#444"), sub)
  }),
)
#let chain-op(body, c: grey) = align(center + horizon, text(
  size: 34pt,
  fill: c,
  weight: "bold",
  body,
))

#talk-slide(
  10,
  [What runs, and #b(blue)[what is proved about it]],
  65,
  section: [Proof],
  steps: 3,
  step => {
    let c-gap = vb.cong
    let row-label(body, c) = align(right + horizon, text(size: 20pt, weight: "bold", fill: c, body))
    let tie(shown, body: none) = reveal(shown, align(center, stack(
      spacing: 2pt,
      line(length: 34pt, angle: 90deg, stroke: (paint: grey, thickness: 1.5pt, dash: "dotted")),
      if body != none { text(size: 14pt, fill: grey, body) },
    )))
    let proved = step >= 2
    grid(
      columns: (96pt, 1fr, 40pt, 1fr, 40pt, 1fr, 40pt, 1fr, 40pt, 1fr),
      column-gutter: 4pt,
      row-gutter: 6pt,
      align: horizon,
      // What is proved: each set lies inside the next.
      reveal(proved, row-label([proved], green)),
      reveal(proved, chain-cell(ink, [source runs], [stores #raw("pstep") reaches at $v$])),
      reveal(proved, chain-op[⊆]),
      reveal(proved, chain-cell(vb.called, [graph runs], [stores #raw("cstep") reaches at $v$])),
      reveal(proved, chain-op[⊆]),
      reveal(proved, chain-cell(c-gap, [traces in context $c$], [$cal(A)(v, c)$])),
      reveal(proved, chain-op[⊆]),
      reveal(proved, chain-cell(blue, [report], [$gamma(sigma(v, c))$])),
      reveal(proved, chain-op[⇒]),
      reveal(proved, chain-cell(green, [verdicts hold], [at $v$, in every such store])),
      // Which stage each inclusion is about.
      [], tie(proved), [], tie(proved), [],
      reveal(step >= 3, align(center, text(size: 15pt, weight: "bold", fill: c-gap)[no stage])),
      [], tie(proved), [], tie(proved),
      // What runs: the analyzer's pipeline.
      row-label([runs], grey.darken(30%)),
      chain-cell(ink, [program.vimp], [source text]),
      chain-op[→],
      chain-cell(vb.called, [CFG], [compiled]),
      // The pipeline skips the trace column: CFG feeds the equations directly.
      grid.cell(colspan: 3, layout(size => cetz.canvas(length: 1pt, {
        import cetz.draw: *
        let w = size.width / 1pt
        if step >= 3 {
          rect((44, -56), (w - 44, 56), radius: 12, fill: white, stroke: (
            paint: c-gap,
            thickness: 2pt,
            dash: "dashed",
          ))
          content((w / 2, 34), text(
            size: 15pt,
            fill: c-gap.darken(10%),
            weight: "bold",
          )[exists only])
          content((w / 2, -34), text(
            size: 15pt,
            fill: c-gap.darken(10%),
            weight: "bold",
          )[in the proof])
        }
        line((8, 0), (w - 8, 0), stroke: 3pt + grey, mark: (end: ">", fill: grey))
      }))),
      chain-cell(blue, [equations, TD solver], [σ per (node, context)]),
      chain-op[→],
      chain-cell(green, [verdicts], [PROVED, …]),
    )
    v(22pt)
    reveal(proved, align(center, text(size: 24pt)[
      Each ⊆ is #b(green)[one theorem]. A step may add stores, which costs precision, but it
      #b(green)[never loses one].
    ]))
  },
  sources: [#isathm("source_reaches_node_collect") · #isathm("node_collect_eq_Union_activation_of_has_context") · #isathm("run_voblint_covers") · #isathm("analysis_report_verdicts_sound")],
  notes: [
    Bottom row: what runs. A VIMP program is compiled to a control-flow
    graph, the analysis sets up one equation per node and context, the
    verified TD solver solves them, and the result becomes verdicts. Click:
    the top row is what we prove, at one program point v. The stores real
    runs reach lie inside the stores of graph runs, those inside the stores
    of activation traces in each context, those inside what the analysis
    state describes, and there the verdicts hold. Each inclusion is one
    theorem. Precision may be lost along the chain, real stores never.
    Click: almost every inclusion sits above a stage of the analyzer. One
    does not: activation traces. The analyzer never builds a trace, because
    there are infinitely many runs. Traces exist only in the proof, to say
    which stores the state of one context has to cover. That column is the
    new idea of this thesis, and the next slides explain why it is needed.
  ],
)


#talk-slide(
  11,
  [Split each procedure #b(blue)[by context]],
  40,
  section: [Proof],
  [
    #step-slide(
      bump-graph((("", c-five),)),
      [contexts],
      [the context policy picks a copy at each call],
      bump-graph((("n = [5,5]", c-five), ("n = [4,4]", c-four))),
    )
    #v(10pt)
    #let policy(name, copies, desc, on) = box(
      width: 340pt,
      inset: 10pt,
      radius: 8pt,
      fill: if on { marker.lighten(40%) } else { white },
      stroke: 1.5pt + if on { ink } else { pale },
    )[
      #text(size: 18pt, weight: "bold", name) #h(4pt) #text(size: 15pt, fill: grey, copies)\
      #text(size: 15pt, desc)]
    #align(center, stack(
      dir: ltr,
      spacing: 14pt,
      policy([none], [1 copy], [all calls share one entry], false),
      policy([call string, $k = 1$], [a copy per call site], [`bump` from pp2, from pp3], false),
      policy(
        [entry state],
        [a copy per argument value],
        [the abstract values of the parameters],
        true,
      ),
    ))
  ],
  sources: [Thesis ch. 8, context policies; entry-state contexts list the abstract values of the formal parameters],
  notes: [
    A context-sensitive analysis keeps a copy of a procedure per calling
    context. Voblint offers three policies: none, where all calls share one
    copy; call strings, a copy per call site; and entry states, a copy per
    abstract value of the parameters, close to Goblint, which keys contexts
    by the callee's abstract entry state. Here bump gets one copy for n = 5
    and one for n = 4. For the analysis this is easy. For the proof it raises
    a question: which runs must the copy for n = 5 cover? A run of the graph
    does not say.
  ],
)

#talk-slide(
  12,
  [Solve: one state per #b(blue)[(node, context)]],
  35,
  section: [Proof],
  [
    #step-slide(
      cols: (auto, auto, 1fr),
      bump-graph((("n = [5,5]", c-five), ("n = [4,4]", c-four))),
      [solve],
      [one equation per (node, context); the verified TD solver computes the map σ],
      {
        // The solution as a map from (node, context) to the state there.
        let entry(node, name, ctx, c) = {
          // Variable bindings only; the snapshot also lists the node's checks.
          let lines = bump-snap
            .nodes
            .at(node)
            .lines
            .filter(l => l.match(regex("^[a-z_]\\w*=")) != none or l == "unreachable")
          let state = if lines.len() == 0 or lines.first() == "unreachable" { "⊥" } else {
            "{" + lines.map(l => l.replace("=", ": ")).join(", ") + "}"
          }
          (
            text(fill: c)[(#name, #ctx)],
            text(fill: grey)[↦],
            text(fill: c, weight: "bold", state),
          )
        }
        set text(size: 15pt, font: "DejaVu Sans Mono")
        block(inset: 14pt, radius: 10pt, fill: white, stroke: 1.5pt + pale, align(left, {
          [σ = {]
          grid(
            columns: (auto, auto, auto),
            column-gutter: 8pt,
            row-gutter: 7pt,
            inset: (left: 14pt),
            ..entry("main_pp2_ctx0", "pp2", "()", c-main),
            ..entry("main_pp3_ctx0", "pp3", "()", c-main),
            ..entry("main_pp4_ctx0", "pp4", "()", c-main),
            ..entry("bump_entry_bump_ctx1", "entry_bump", "[5,5]", c-five),
            ..entry("bump_exit_bump_ctx1", "exit_bump", "[5,5]", c-five),
            ..entry("bump_entry_bump_ctx0", "entry_bump", "[4,4]", c-four),
            ..entry("bump_exit_bump_ctx0", "exit_bump", "[4,4]", c-four),
          )
          [#h(14pt)…\ }]
        }))
      },
    )
    #v(12pt)
    #align(center, text(size: 24pt)[
      #text(fill: c-five)[$sigma("exit_bump", [5,5])$] covers #b(red)[which runs?]
    ])
  ],
  sources: [States from Voblint's interval analysis with entry-state contexts (claim bump-entry-snapshot) · TD solver: Tilscher, Graß, Seidl, NFM 2026],
  notes: [
    On the analysis side, the context graph gives one equation per node and
    context. The verified top-down solver solves them. Its result is a map
    sigma from each pair of node and context to an abstract state, and its
    theorem says the map is a post-solution. Here bump's copies get n = 5 and
    n = 4, and main gets a = 6 and b = 5. The solver's proof is prior work; what is
    missing is the link to the runs on the left.
  ],
)

// The steps of bump-run with the given numbers.
#let steps(..ks) = (
  bump-run.filter(r => r.at(1) in ks.pos()).map(((a, k, n, s)) => tup(a, k, n, s)).join(h(5pt))
)

// Why the graph semantics cannot define "stores at v in context c": a state of
// cstep is a snapshot (node, store, frames). Once a procedure overwrites its
// parameter, the snapshot no longer shows the entry value, which is what an
// entry-state context is made of. A trace starts at the entry and keeps it.
#let dec-src = "fun dec(x) {\n  x = x - 1;\n  return x;\n}\n\nfun main() {\n  a = dec(1);\n  b = dec(5);\n}"
#let state-chip(c, body) = box(
  inset: (x: 10pt, y: 6pt),
  radius: 6pt,
  fill: c.lighten(88%),
  stroke: 1.5pt + c,
  text(size: 19pt, body),
)

#talk-slide(
  13,
  [A graph state #b(red)[forgets how the call began]],
  60,
  section: [Proof],
  steps: 2,
  step => {
    let panel(c, head, body) = block(
      width: 100%,
      radius: 12pt,
      fill: white,
      stroke: 2pt + c,
      inset: (x: 18pt, y: 14pt),
      below: 0pt,
      {
        text(size: 21pt, weight: "bold", fill: c.darken(10%), head)
        v(4pt)
        body
      },
    )
    grid(
      columns: (300pt, 1fr),
      column-gutter: 40pt,
      align: horizon,
      vimp(dec-src, size: 19pt),
      {
        panel(red, [Graph run: a snapshot at #raw("exit_dec")], {
          state-chip(
            red,
          )[(#raw("exit_dec"), #h(4pt) $x = 0$, #h(4pt) frames: resume #raw("main") after call 1)]
          v(8pt)
          text(
            size: 20pt,
          )[Context "$x = 1$ on entry"? The store says #b(red)[$x = 0$]: the entry value is overwritten.]
        })
        v(18pt)
        reveal(step >= 2, panel(blue, [Activation trace of #raw("dec(1)")], {
          stack(
            dir: ltr,
            spacing: 8pt,
            state-chip(blue)[entry #h(3pt) $x = 1$],
            align(horizon, text(size: 22pt, fill: blue)[→]),
            state-chip(blue)[$x = 0$],
            align(horizon, text(size: 22pt, fill: blue)[→]),
            state-chip(blue)[#raw("exit_dec") #h(3pt) $x = 0$],
          )
          v(8pt)
          text(size: 20pt)[Starts at the entry, so the context #b(blue)[can be read off]: $x = 1$.]
        }))
      },
    )
    v(16pt)
    reveal(step >= 2, align(center, text(size: 22pt)[
      Call sites survive on the stack. Entry values do not.
      #b(blue)[Traces keep both], for every context policy.
    ]))
  },
  sources: [Illustrative program; node and frame shown schematically · #isatype("cconf") · thesis ch. 4, "Calling contexts and the collecting semantics"],
  notes: [
    Why can't we define "the stores at a node in context c" with graph runs?
    A graph run is a sequence of snapshots: node, current store, frame stack.
    Take dec(1) here. At exit_dec the snapshot holds x = 0 and a frame that
    says where to return. With entry-state contexts, the context is x = 1 on
    entry, and that value is gone: the assignment overwrote it. The frame
    only says where to resume. Click: an activation trace records one call
    from its entry, so the context can be read off its first store. Call-site
    contexts could be recovered from the stack, entry values cannot, and a
    trace keeps its caller too, so traces carry everything a snapshot has and
    more. One semantics serves every context policy, and the proof is done
    once.
  ],
)


#talk-slide(
  14,
  [Grouped by activation: #b(blue)[each call remembers its caller]],
  45,
  section: [Proof],
  [
    #let marker-chip(a, name) = box(
      inset: (x: 6pt, y: 4pt),
      radius: 5pt,
      stroke: (paint: act-colours.at(a), thickness: 1.2pt, dash: "dashed"),
      text(size: 16pt, fill: act-colours.at(a), weight: "bold")[↪ #name],
    )
    #let act-box(a, name, tag, body, ..inner) = block(
      width: 100%,
      inset: 10pt,
      radius: 10pt,
      stroke: 2pt + act-colours.at(a),
      fill: act-colours.at(a).lighten(95%),
      below: 8pt,
    )[
      #text(size: 19pt, weight: "bold", fill: act-colours.at(a), name) #h(8pt) #text(
        size: 17pt,
        fill: act-colours.at(a),
        tag,
      )
      #h(10pt) #body
      #inner.pos().map(x => pad(left: 28pt, x)).join()
    ]
    #act-box(
      0,
      [main],
      [],
      [#steps(1, 2) #marker-chip(1, [bump(5)]) #steps(6) #marker-chip(2, [bump(4)]) #steps(10, 11)],
      act-box(1, [bump(5)], [context $n = [5,5]$], steps(3, 4, 5)),
      act-box(2, [bump(4)], [context $n = [4,4]$], steps(7, 8, 9)),
    )
    #v(14pt)
    #align(center, text(size: 24pt)[
      #text(fill: c-five)[$cal(A)("exit_bump", [5,5]) = {arrow.hook.l 6}$] #h(30pt)
      #text(fill: c-four)[$cal(A)("exit_bump", [4,4]) = {arrow.hook.l 5}$]
    ])
  ],
  sources: [#isaconst("caller_of") · #isaconst("activation_collect") · #isathm("node_collect_eq_Union_activation_of_has_context") · after the thesis figure of a run grouped by activation],
  notes: [
    Activation traces group a run's steps by activation: one box per call,
    nested inside the activation that called it. Every call knows
    its caller, and every trace carries its context, here the value of n on
    entry. So the stores at exit_bump now split by context: the copy for
    n = 5 has to cover the return 6, the copy for n = 4 the return 5. Since
    every trace carries a context, their union is the classical collecting
    semantics.
  ],
)

#talk-slide(
  15,
  [Cover: #b(green)[five simple rules]],
  60,
  section: [Proof],
  [
    #grid(
      columns: (1fr, 380pt),
      column-gutter: 30pt,
      align: horizon,
      [
        #set text(size: 22pt)
        A #b(blue)[cover] claims a set of stores for every (node, context).
        #v(10pt)
        #let rule(name, body) = block(below: 10pt, grid(
          columns: (120pt, 1fr),
          align: (left + horizon, left + horizon),
          ob(name), body,
        ))
        #rule([Init], [the start stores are covered])
        #rule([Intra], [a step inside a procedure stays covered])
        #rule([Call], [entering a callee stays covered])
        #rule([Return], [returning to the caller stays covered])
        #rule([Total], [every call gets a context])
        #v(10pt)
        #block(inset: 14pt, radius: 10pt, fill: marker.lighten(40%))[
          *Any* cover that keeps the five rules contains every trace:
          $cal(A)(v, c) subset.eq "cover"(v, c)$, #h(2pt) however it was computed.
        ]
        #v(8pt)
        #text(
          size: 21pt,
        )[The analyses are #b(blue)[built to keep them]: $"cover"(v, c) = gamma(sigma(v, c))$.]
        #v(4pt)
        #text(
          size: 19pt,
          fill: rgb("#444"),
        )[Proof: induction over the trace rules, one case per kind of step.]
      ],
      cetz.canvas(length: 1cm, {
        import cetz.draw: *
        let box-at(pos, label, c) = {
          rect(
            (pos.at(0) - 2.0, pos.at(1) - 0.55),
            (pos.at(0) + 2.0, pos.at(1) + 0.55),
            radius: 0.2,
            fill: white,
            stroke: 2pt + c,
          )
          content(pos, text(size: 16pt, label))
        }
        box-at((0, 0), [start], ink)
        box-at((0, -3.2), [call site], ink)
        box-at((7.0, -3.2), [callee entry], c-five)
        box-at((7.0, -6.4), [callee exit], c-five)
        box-at((0, -6.4), [after the call], ink)
        let arr(a, b, label, anchor, c) = {
          line(a, b, stroke: 2pt + c, mark: (end: ">", fill: c))
          content((a, 50%, b), anchor: anchor, padding: 0.2, text(size: 15pt, label))
        }
        arr((0, 1.6), (0, 0.6), ob([Init]), "west", ink)
        arr((0, -0.6), (0, -2.6), ob([Intra]), "west", ink)
        arr((2.05, -3.2), (4.95, -3.2), [#ob([Call])\ #ob([Total])], "south", c-five)
        arr((7.0, -3.8), (7.0, -5.8), ob([Intra]), "west", c-five)
        arr((4.95, -6.4), (2.05, -6.4), ob([Return]), "north", c-five)
        line((0, -3.8), (0, -5.8), stroke: (paint: grey, thickness: 1.5pt, dash: "dashed"))
      }),
    )
  ],
  sources: [#isalocale("activation_coverage") · #isathm("activation_collect_sound") · Return shown simplified],
  notes: [
    How do we connect the two sides without following every trace? Think of
    a cover: a claimed set of stores for each node and context. If the cover
    keeps five simple rules, it contains every trace. The start stores are
    in it. A step inside a procedure stays in it. Entering a callee and
    returning to the caller stay in it. And every call gets some context.
    The theorem holds for any cover that keeps the rules, however it was
    computed. The proof is an induction over the rules that build traces,
    one case per kind of step, and never enumerates the infinitely many
    runs. That is what makes the proof modular: each analysis is built
    so that the concretization of its solution keeps the rules, and inherits
    the inclusion. Without the last rule, totality, the theorem fails; the
    thesis has a machine-checked counterexample.
  ],
)

#talk-slide(
  16,
  [The end-to-end theorem],
  45,
  section: [Proof],
  [
    #v(30pt)
    #set text(size: 26pt)
    #align(center)[
      $
        underbrace(("main", s_0, []) ->_p^* (r, s, F), "a finite source run")
        quad ==> quad
        underbrace(exists v. med (r, s, F) ⊳ v, "observed at a node")
      $
      #v(10pt)
      $
        and quad forall v. med (r, s, F) ⊳ v ==>
        underbrace(s in cal(C)(v), "collected")
        and underbrace(s in cal(R)_"res" (v), "described by the report")
        and underbrace(s in cal(V)_"res" (v), "satisfies the verdicts")
      $
    ]
    #v(20pt)
    #align(center, text(
      size: 22pt,
    )[whenever #raw("run_voblint") returns a report #raw("res"), for every start store with globals 0])
    #v(10pt)
    #align(center, text(
      size: 22pt,
    )[The command line and the browser run code #b(green)[generated from this same #raw("run_voblint")].])
  ],
  sources: [#isathm("run_voblint_source_sound"); the four links: #isathm("source_reaches_node_collect"), #isathm("node_collect_eq_Union_activation_of_has_context"), #isathm("run_voblint_covers"), #isathm("analysis_report_verdicts_sound")],
  notes: [
    Chaining the links gives the end-to-end theorem about run_voblint, the
    function the command line and the browser call. Take any finite run of
    the source program from a start store. Then the run is observed at some
    node, and at every node it is observed at, its store is collected, is
    described by the report, and satisfies every definite verdict. The run
    may be a prefix of a non-terminating one. If the solver does not finish
    there is no report and nothing is claimed: partial correctness. And
    the code you are about to see in the browser is generated from this very
    function.
  ],
)

#let formal-link(body) = box(
  inset: (x: 12pt, y: 7pt),
  radius: 8pt,
  fill: white,
  stroke: 1.5pt + green,
  text(size: 20pt, body),
)




// ================================================================== Demo

#let domain-card(name, fig, line) = box(
  width: 186pt,
  height: 215pt,
  radius: 12pt,
  fill: white,
  stroke: 1.5pt + pale,
  inset: 12pt,
)[
  #align(center, box(height: 100pt, align(horizon, fig)))
  #v(4pt)
  #text(size: 22pt, weight: "bold", name)\
  #text(size: 16pt, fill: rgb("#444"), line)
]
#let lattice(top, mid, bot) = cetz.canvas(length: 0.68cm, {
  import cetz.draw: *
  // Each element is a pill sized to its label, so longer names fit.
  let dot(pos, label) = content(pos, box(
    inset: (x: 4pt, y: 3pt),
    radius: 8pt,
    fill: white,
    stroke: 1.5pt + ink,
    text(size: 11pt, label),
  ))
  let w = (mid.len() - 1) * 1.9
  for (i, m) in mid.enumerate() {
    let x = i * 1.9 - w / 2
    line((0, 2.2), (x, 0), stroke: 1pt + grey)
    line((x, 0), (0, -2.2), stroke: 1pt + grey)
  }
  dot((0, 2.2), top)
  for (i, m) in mid.enumerate() { dot((i * 1.9 - w / 2, 0), m) }
  dot((0, -2.2), bot)
})


#let try-row(what, links) = block(below: 14pt, grid(
  columns: (340pt, 580pt),
  column-gutter: 20pt,
  align: (left + horizon, left + horizon),
  text(size: 24pt, weight: "bold", what),
  links
    .map(((label, url)) => link(url, box(
      inset: (x: 12pt, y: 7pt),
      radius: 8pt,
      fill: white,
      stroke: 1.5pt + blue,
      text(size: 20pt, fill: blue)[#label ↗],
    )))
    .join(h(10pt)),
))

#talk-slide(
  17,
  [The theorem's subject, #b(blue)[running live]],
  120,
  section: [Demo],
  [
    #v(10pt)
    #align(center, block(width: 920pt)[
      #try-row([Calling contexts], (
        ([none], claim-playground-link("ctx-demo-none")),
        ([call string 1], claim-playground-link("ctx-demo-k1")),
        ([call string 2], claim-playground-link("ctx-demo-k2")),
        ([entry state], claim-playground-link("ctx-demo-entry")),
      ))
      #try-row([Mixed flow sensitivity: globals], (
        ([flow-sensitive], claim-playground-link("mixed-flow-sign")),
        ([flow-insensitive], claim-playground-link("mixed-flow-sign-shared", graph: "analysis")),
      ))
      #try-row([The remainder bug], (
        ([congruence], claim-playground-link("goblint-1161-congruence")),
        ([Int], claim-playground-link("goblint-1161-int")),
      ))
      #try-row([All four verdicts], (([clamp], claim-playground-link("intro-answers")),))
    ])
    #v(16pt)
    #align(center, text(size: 22pt)[
      Generated from #raw("run_voblint"): every PROVED here is covered by the theorem,\
      in each of the #b(blue)[1,890 configurations].
    ])
    #v(6pt)
    #align(center, small[Compiled to WebAssembly. Each link opens the program with its settings.])
  ],
  notes: [
    Live demo, about two minutes; click the links. 1. Contexts: the scale/wrap
    program under none, call string 1, call string 2, entry state; watch the
    graph grow a box per context and a == 2 flip to PROVED. 2. Mixed flow
    sensitivity: the same program with globals carried in each point's state,
    then on one shared, flow-insensitive unknown per global; 0 < y is proved
    only in the first. This is the D/G split Goblint uses for threads. 3. The
    remainder bug: congruence says UNKNOWN, Int refutes the wrong check. 4.
    Clamp shows all four verdicts: PROVED holds whenever a run reaches the
    check, REFUTED fails whenever one does but is no counterexample, DEAD is
    unreachable, UNKNOWN undecided. Say it: this is not a mock-up, it is
    code generated from run_voblint, so every PROVED on screen is covered by
    the theorem, for every one of the 1,890 configurations.
  ],
)

// ============================================================ Conclusion

#let alignment = json("/shared/generated/goblint-alignment.json").rows
#let count(status) = alignment.filter(r => r.status == status).len()

// Analyzer size in lines of OCaml: Goblint's src/ without vendored code at
// goblint/analyzer 17d08e4, measured for this talk; Voblint's analyzer is the
// code generated from Isabelle. Circle areas follow the line counts.
#let goblint-ocaml-lines = 82187

#let claim-col(c, head, body, dashed: false) = block(
  width: 100%,
  height: 400pt,
  radius: 14pt,
  fill: c.lighten(93%),
  stroke: if dashed { (paint: c, thickness: 2pt, dash: "dashed") } else { 2pt + c },
  inset: (x: 20pt, y: 16pt),
  {
    text(size: 26pt, weight: "bold", fill: c.darken(10%), head)
    v(8pt)
    set text(size: 22pt)
    set list(spacing: 16pt)
    body
  },
)

#talk-slide(
  18,
  [Proved, trusted, #b(blue)[argued]],
  60,
  section: [Conclusion],
  {
    grid(
      columns: (1fr, 1fr, 1fr),
      column-gutter: 22pt,
      claim-col(green, [Proved], [
        - from #raw("pstep") runs to the verdicts of #raw("run_voblint")
        - for every program and every configuration
        - #stat("isabelle.lines") lines of Isabelle, checked by its kernel
      ]),
      claim-col(amber, dashed: true, [Trusted], [
        - Isabelle's code generator
        - the OCaml and WebAssembly toolchains, Zarith
        - #stat("handwritten_ocaml") lines of handwritten parser and rendering glue, tested on
          #stat("corpus.cases") regression programs
      ]),
      claim-col(blue, [Argued], [
        Does #raw("pstep") mean what C means? Not a theorem: the thesis compares VIMP with C11
        rule by rule.
        #v(6pt)
        #box(inset: 10pt, radius: 8pt, fill: white, stroke: 1.5pt + blue)[
          `-5 % 2` is $-1$: #isaconst("c_mod") truncates, as C11 §6.5.5p6 requires, the rule
          Goblint's bug broke.
        ]
        #v(6pt)
        Differs on purpose: unbounded integers, `x / 0 = 0`.
      ]),
    )
  },
  sources: [Thesis: "Scope of the soundness theorem" (ch. 1), the executable analyzer (ch. 12), "Comparison of VIMP with C" (ch. 3)],
  notes: [
    A committee member asks: you say verified, what could still be wrong?
    Three different answers. Proved: Isabelle checks that every verdict of
    run_voblint holds for every run of pstep, for every program and every
    configuration. Trusted: what turns the proved function into running
    code, the code generator, the OCaml and WebAssembly toolchains and the
    integer library, plus the handwritten parser and rendering glue, which
    the regression corpus tests. Argued: whether pstep describes C at all.
    That cannot be a theorem, because pstep is the definition. The thesis
    argues it rule by rule against the C11 standard. Remember Goblint's
    remainder bug: VIMP's remainder truncates toward zero, as C11 requires,
    so -5 % 2 is -1. Where VIMP differs on purpose, unbounded integers and
    division by zero, the thesis lists it.
  ],
)

#talk-slide(
  19,
  [What is #b(green)[new], and what is #b(grey.darken(30%))[inherited]],
  45,
  section: [Conclusion],
  {
    let col(c, head, body) = block(
      width: 100%,
      height: 360pt,
      radius: 14pt,
      fill: c.lighten(93%),
      stroke: 2pt + c,
      inset: (x: 22pt, y: 16pt),
      {
        text(size: 26pt, weight: "bold", fill: c.darken(10%), head)
        v(6pt)
        set text(size: 24pt)
        set list(spacing: 18pt)
        body
      },
    )
    grid(
      columns: (1fr, 1fr),
      column-gutter: 26pt,
      col(green, [New in this work], [
        - #b(green)[end-to-end soundness] of #raw("run_voblint"), the function that runs
        - #b(green)[activation traces]: a concrete meaning for calling contexts
        - separately proved domains, context policies and analyses, composed for every
          configuration
      ]),
      col(grey.darken(30%), [Inherited], [
        - TD solver and its proof: Tilscher, Graß, Seidl
        - update rules for globals: Stemmler et al.
        - local traces, the model for activation traces: Schwarz et al.
        - the architecture: Goblint
        - abstract interpretation, widening: Cousot and Cousot
      ]),
    )
    v(14pt)
    align(center, text(size: 20pt, fill: grey)[
      As far as I know, no earlier mechanization connects source runs through calling contexts to a
      verified solver.
    ])
  },
  sources: [Thesis: contributions (ch. 1), "Closest prior work and reused components" (ch. 14) · TD solver: NFM 2026 · local traces: SAS 2021],
  notes: [
    What is mine and what is not. New: the end-to-end theorem about
    run_voblint, the same function the command line and the browser run;
    activation traces, which give calling contexts a concrete meaning; and
    the split into separately proved components that generic theorems
    compose for every configuration. Inherited: the TD solver and its proof,
    by Tilscher, Graß and Seidl; the update rules for globals, Stemmler et
    al.; local traces, the model for activation traces, Schwarz et al.;
    Goblint's architecture; and abstract interpretation itself, Cousot and
    Cousot. As far as I know, no earlier mechanization connects source runs
    through calling contexts to a verified solver.
  ],
)

#talk-slide(
  20,
  [Next: grow VIMP #b(blue)[towards C]],
  30,
  section: [Conclusion],
  [
    #align(center, cetz.canvas(length: 1cm, {
      import cetz.draw: *
      // Rings of C around VIMP: what each step costs the proof.
      let ring(r, c, label, y) = {
        circle((0, 0), radius: (r * 2.1, r), fill: c.lighten(90%), stroke: 2pt + c)
        content((0, r - 0.35), anchor: "north", text(
          size: 17pt,
          weight: "bold",
          fill: c.darken(15%),
          label,
        ))
      }
      ring(5.4, red, [new trace semantics], 0)
      ring(3.7, amber, [new step functions], 0)
      ring(2.2, green, [VIMP today], 0)
      content((0, -0.2), text(size: 15pt)[integers · globals · procedures · checks])
      let feature(pos, body, c) = content(pos, box(
        inset: (x: 10pt, y: 6pt),
        radius: 12pt,
        fill: white,
        stroke: 2pt + c,
        text(size: 17pt, body),
      ))
      feature((-5.4, -1.6), [machine integers, then bitfields], amber)
      feature((5.4, -1.6), [heap], amber)
      feature((-6.4, -3.9), [pointers into frames], red)
      feature((6.4, -3.9), [threads], red)
    }))
    #v(12pt)
    #align(center, box(
      inset: 12pt,
      radius: 10pt,
      stroke: 2pt + green,
      fill: green.lighten(90%),
      text(size: 20pt)[
        #b(green)[More analyses, same proof:] #h(6pt) relational domains · path-sensitive analyses
      ],
    ))
  ],
  sources: [Thesis §15.3 · Voblint PR 357 (machine integers) · Goblint PR 1623 (bitfield domain)],
  notes: [
    Where it goes from here. Some extensions fit the current proof, because
    each soundness proof stays within its own obligations: more analyses,
    such as relational domains or path-sensitive analyses. Others need new
    step functions in the semantics: machine integers, developed separately
    in pull request 357, after which Goblint's bitfield domain is a natural
    next analysis, and a heap. Pointers into a caller's frame and threads
    break the separation the trace semantics relies on, so they require a
    new trace semantics.
  ],
)

#talk-slide(
  21,
  [Conclusion: claims #b(green)[with a proof]],
  30,
  section: [Conclusion],
  [
    // The picture of the Goblint slide, answered: the same shape, with every
    // claim backed by the end-to-end theorem.
    #align(center, cetz.canvas(length: 1.22cm, {
      import cetz.draw: *
      merge-path(fill: white, stroke: 2pt + ink, close: true, {
        line((0, -2.6), (3.6, -2.6), (3.6, 1.8), (2.6, 2.8), (0, 2.8))
      })
      line((2.6, 2.8), (2.6, 1.8), (3.6, 1.8), stroke: 2pt + ink)
      for (i, w) in ((0, 2.2), (1, 2.8), (2, 1.6), (3, 2.6), (4, 2.0), (5, 2.4)) {
        line((0.45, 1.6 - i * 0.7), (0.45 + w, 1.6 - i * 0.7), stroke: 5pt + pale)
      }
      content((1.8, -3.0), anchor: "north", text(size: 20pt, weight: "bold")[program.vimp])
      line((4.0, 0.1), (5.4, 0.1), stroke: 3pt + grey, mark: (end: ">", fill: grey))
      let (x0, x1, y0, y1) = (5.7, 18.3, -3.6, 3.8)
      rect((x0, y0), (x1, y1), radius: 0.4, fill: green.lighten(90%), stroke: 3pt + green)
      content(((x0 + x1) / 2, 0.9), image("assets/isabelle.svg", height: 2.6cm))
      content(((x0 + x1) / 2, -1.6), text(size: 28pt, weight: "bold")[Voblint])
      content(((x0 + x1) / 2, -2.5), text(
        size: 17pt,
        fill: grey,
      )[proved in Isabelle · runs in a terminal and the browser])
      let claims = ([`y != x`], [`a == 6`], [`b == 5`])
      for (i, body) in claims.enumerate() {
        let y = 2.2 - i * 2.2
        bezier(
          (x1 + 0.3, 0.1),
          (21.0, y),
          (x1 + 1.4, 0.1),
          (19.8, y),
          stroke: 2pt + green.lighten(25%),
          mark: (end: ">", fill: green),
        )
        content((21.2, y), anchor: "west", box(
          inset: (x: 12pt, y: 8pt),
          radius: 8pt,
          fill: green,
          text(
            size: 20pt,
            fill: white,
            weight: "bold",
          )[✓ #body PROVED],
        ))
      }
    }))
    #v(18pt)
    #align(center, text(size: 26pt)[Machine-checked #b(green)[from source runs to verdicts].])
  ],
  sources: [The claims are the talk's examples (slides 3 and 12) · #isathm("run_voblint_source_sound")],
  notes: [
    We started with Goblint as a box whose claims can turn out wrong. Here is
    the same picture for Voblint: an analyzer with Goblint's architecture,
    calling contexts, side effects and a verified solver, whose every verdict
    is backed by one theorem, machine-checked from the runs of the source
    program to the verdicts it reports. And it is not only a definition:
    Isabelle exports it as code, which runs in the terminal and in the
    browser. A PROVED verdict now rests on a proof, not on the tests the
    analyzer has passed.
  ],
)

// The closing page, in the style of the title page.
#page(fill: night, margin: 0pt)[
  #metadata((
    id: 22,
    title: [Thank you],
    seconds: 5,
    notes: [Thank you. Questions?],
  )) <talk-slide>
  #set text(fill: white)
  #block(height: 400pt, clip: true, width: 100%, image("assets/banner.png", width: 100%))
  #align(center)[
    #v(24pt)
    #text(size: 60pt, weight: "bold")[Thank you]
    #v(-10pt)
    #text(size: 36pt, fill: marker)[Questions?]
    #v(14pt)
    #text(size: 20pt, fill: grey)[
      #link(site("index.html"))[project site] · #link(site("playground.html"))[playground] · #link(site("formalization.pdf"))[formalization]
    ]
  ]
]

// ================================================================ Backup
// Shown only for questions; build.py keeps them out of the 20 minutes.

#talk-slide(
  101,
  [Tests check #b(amber)[some] runs. An analysis covers #b(blue)[all] of them.],
  0,
  section: [Motivation],
  [
    #v(20pt)
    #align(center, image(svg("runs"), width: 1080pt))
  ],
  notes: [
    How can Goblint warn without running the program? A passing test suite
    has seen finitely many runs (left). An abstract interpreter computes one
    region containing every run, tried or not (right), and answers questions
    such as "can this divisor be zero" for all of them at once. Developers act
    on these answers without running the program, so the answers have to be
    right.
  ],
)

#talk-slide(
  102,
  [Machine-checked proofs are #b(blue)[everywhere now]],
  0,
  section: [Motivation],
  [
    #align(center, cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let (first, last) = (proof-years.first().at(0), proof-years.last().at(0))
      let step = 1.75
      let x(year) = (year - first) * step
      let dot = 0.34
      let per-row = 4
      // Milestones: leader lines first, so the dots and cards sit on top.
      let milestones = (
        (2009, 1.9, "south", [seL4 kernel], "Isabelle", green),
        (2009, 3.0, "south", [CompCert], "Coq", green),
        (2015, 5.0, "south-east", [Kepler conjecture], "HOL Light, Isabelle", blue),
        (2022, 7.0, "south", [Liquid Tensor], "Lean", blue),
        (2025, 9.4, "south-east", [Busy Beaver 5], "Coq", blue),
        (2026, 10.5, "south-east", [AWS Nitro hypervisor], "Isabelle", green),
        (2026, 11.6, "south-east", [Navier–Stokes blow-up], "Lean", red),
        (2026, 12.7, "south-east", [Riemann Hypothesis], "Lean", red),
      )
      for (year, y, _, _, _, c) in milestones {
        line((x(year) + dot, 0), (x(year) + dot, y), stroke: 1.2pt + c.lighten(30%))
      }
      // Cumulative theorems at each year's end, one dot per 5,000:
      // Isabelle below, Lean on top.
      let (isa, lean) = (0, 0)
      for (year, i, l) in proof-years {
        isa += i
        lean += l
        let ni = int(calc.round(isa / theorems-per-dot))
        let nl = int(calc.round((isa + lean) / theorems-per-dot)) - ni
        for k in range(ni + nl) {
          let col = calc.rem(k, per-row)
          let row = calc.floor(k / per-row)
          circle(
            (x(year) + col * dot - 0.1, 0.25 + row * dot),
            radius: 0.135,
            fill: if k < ni { blue.lighten(40%) } else { vb.called.lighten(35%) },
            stroke: none,
          )
        }
      }
      line((-0.5, 0), (x(last) + 1.6, 0), stroke: 2pt + grey, mark: (end: ">", fill: grey))
      for year in (2004, 2010, 2015, 2020, 2026) {
        content((x(year) + dot, -0.2), anchor: "north", text(size: 16pt, fill: grey, str(year)))
      }
      for (year, y, anchor, name, tool, c) in milestones {
        content((x(year) + dot, y), anchor: anchor, padding: 0.05, box(
          inset: (x: 8pt, y: 5pt),
          radius: 6pt,
          fill: white,
          stroke: 1.5pt + c,
          text(size: 17pt)[#text(weight: "bold", name) #text(size: 13pt, fill: grey)[#tool]],
        ))
      }
      let total(i) = proof-years.map(r => r.at(i)).sum()
      let thousands(n) = str(calc.round(n / 1000)) + ",000"
      content((-0.3, 13.4), anchor: "north-west", text(size: 18pt)[
        machine-checked theorems, one dot per #thousands(theorems-per-dot):\
        #text(fill: blue.lighten(40%))[●] Isabelle, Archive of Formal Proofs (#thousands(total(1)))\
        #text(fill: vb.called.lighten(35%))[●] Lean, Mathlib (#thousands(total(2)))
      ])
    }))
  ],
  sources: [Theorem commands in the AFP (by entry year) and Mathlib (at each year's end), Nov 2026 · red: produced with AI systems],
  notes: [
    Fixing one bug does not rule out the next. Ruling out all of them needs a
    proof that the answers hold for every run, and an analyzer is too complex
    for a proof checked by reading it. Proof assistants do this at scale, and
    they are no longer rare. Each dot is five thousand machine-checked
    theorems: Isabelle's Archive of Formal Proofs below, Lean's Mathlib on top,
    together about half a million, and growing every year. On top sit the landmarks: the seL4 kernel and the
    CompCert compiler, the Kepler conjecture, and in 2026 AI-produced Lean
    proofs of a Navier–Stokes blow-up result and of the Riemann Hypothesis.
    Check the status of both the week of the talk.
  ],
)

#talk-slide(
  103,
  [Voblint: Goblint's architecture, #b(green)[with a proof]],
  0,
  section: [Motivation],
  [
    #align(center, cetz.canvas(length: 1.1cm, {
      import cetz.draw: *
      let arrow(a, b) = line(a, b, stroke: 3pt + grey, mark: (end: ">", fill: grey))
      // The program.
      merge-path(fill: white, stroke: 2pt + ink, close: true, {
        line((0, -2.2), (3.0, -2.2), (3.0, 1.4), (2.1, 2.3), (0, 2.3))
      })
      line((2.1, 2.3), (2.1, 1.4), (3.0, 1.4), stroke: 2pt + ink)
      for (i, w) in ((0, 1.8), (1, 2.3), (2, 1.3), (3, 2.1), (4, 1.6)) {
        line((0.4, 1.2 - i * 0.7), (0.4 + w, 1.2 - i * 0.7), stroke: 5pt + pale)
      }
      content((1.5, -2.6), anchor: "north", text(size: 18pt, weight: "bold")[program.vimp])

      // Trusted stages outside the proof.
      let outside(cx, title, sub) = {
        rect((cx - 1.5, -1.2), (cx + 1.5, 1.2), radius: 0.25, fill: white, stroke: (
          paint: amber,
          thickness: 2pt,
          dash: "dashed",
        ))
        content((cx, 0.25), text(size: 19pt, weight: "bold", title))
        content((cx, -0.5), text(size: 13pt, fill: grey, sub))
      }
      arrow((3.3, 0), (4.3, 0))
      outside(5.9, [parser], [text → AST])

      // The proved core.
      let (x0, x1, y0, y1) = (8.0, 19.6, -3.4, 3.6)
      arrow((7.5, 0), (x0 - 0.1, 0))
      rect((x0, y0), (x1, y1), radius: 0.4, fill: green.lighten(92%), stroke: 3pt + green)
      content((x0 + 0.35, y1 - 0.25), anchor: "north-west", image(
        "assets/isabelle.svg",
        height: 1.0cm,
      ))
      content((x0 + 1.75, y1 - 0.75), anchor: "west", text(
        size: 19pt,
        fill: green,
        weight: "bold",
      )[proved in Isabelle/HOL])
      let part(cx, cy, big, small) = {
        rect(
          (cx - 1.65, cy - 0.95),
          (cx + 1.65, cy + 0.95),
          radius: 0.2,
          fill: white,
          stroke: 1.5pt + green,
        )
        content((cx, cy + 0.22), text(size: 20pt, weight: "bold", big))
        content((cx, cy - 0.48), text(size: 13pt, fill: grey, small))
        circle((cx + 1.65, cy + 0.95), radius: 0.34, fill: green, stroke: 2pt + white)
        content((cx + 1.65, cy + 0.95), text(size: 15pt, fill: white, weight: "bold")[✓])
      }
      let xs = (x0 + 2.0, (x0 + x1) / 2, x1 - 2.0)
      part(xs.at(0), 0.9, [CFG], [compiled])
      part(xs.at(1), 0.9, [domains], [sign … int])
      part(xs.at(2), 0.9, [contexts], [3 policies])
      let td = (xs.at(0) + xs.at(1)) / 2
      part(td, -1.9, [TD solver], [prior work])
      // The solver's proof is not this thesis's: it was verified before.
      let gold = rgb("#E8A600")
      let star(c, r) = {
        let pts = range(10).map(i => {
          let a = 90deg + i * 36deg
          let k = if calc.rem(i, 2) == 0 { r } else { r * 0.42 }
          (c.at(0) + k * calc.cos(a), c.at(1) + k * calc.sin(a))
        })
        line(..pts, close: true, fill: gold, stroke: 2pt + white)
      }
      star((td - 2.45, -1.9), 0.75)
      content((td, y0 - 0.25), anchor: "north", text(
        size: 15pt,
        fill: gold.darken(25%),
        weight: "bold",
      )[★ verified before: Tilscher, Graß, Seidl, NFM 2026])
      part((xs.at(1) + xs.at(2)) / 2, -1.9, [verdicts], [PROVED, …])

      arrow((x1 + 0.1, 0), (x1 + 1.1, 0))
      outside(x1 + 2.7, [renderer], [report, graph])

      // Claims.
      let claims = ([`y != x`: PROVED], [`a == 2`: PROVED])
      for (i, body) in claims.enumerate() {
        let y = 1.1 - i * 2.2
        bezier(
          (x1 + 4.3, 0),
          (x1 + 5.6, y),
          (x1 + 4.9, 0),
          (x1 + 5.0, y),
          stroke: 2pt + green.lighten(25%),
          mark: (end: ">", fill: green),
        )
        content((x1 + 5.75, y), anchor: "west", box(
          inset: (x: 10pt, y: 7pt),
          radius: 8pt,
          fill: green,
          text(size: 18pt, fill: white, weight: "bold")[✓ #body],
        ))
      }
    }))
    #v(16pt)
    #align(center, text(
      size: 24pt,
    )[Every part proves #b(green)[its own obligation], and one theorem covers the analyzer that runs.])
  ],
  sources: [#text(fill: amber)[dashed]: trusted, outside the proof · the thesis's trust-boundary figure],
  notes: [
    This thesis builds Voblint: an analyzer with Goblint's architecture whose
    claims come with a proof. A VIMP program is parsed, then compiled to a
    control-flow graph; abstract domains and calling contexts define the
    equations, the top-down solver solves them, and the result becomes
    verdicts. Every part inside the green box proves its own obligation in
    Isabelle, and generic theorems combine them into one theorem about the
    analyzer that actually runs: the code we execute is exported from the same
    Isabelle definition. The parser and the renderer stay outside the proof;
    they are tested, not proved. The solver was verified before, by Tilscher,
    Graß and Seidl; the trace idea comes from Schwarz et al. I built the rest
    definition by definition, and AI agents wrote many of the proofs.
  ],
)

#talk-slide(
  104,
  [What the user sees: #b(blue)[four verdicts]],
  0,
  section: [Motivation],
  [
    #grid(
      columns: (560pt, 1fr),
      column-gutter: 40pt,
      align: horizon,
      image(pg("clamp.png"), width: 100%),
      [
        #set text(size: 23pt)
        #let row(v, body) = block(below: 18pt, grid(
          columns: (150pt, 1fr),
          align: (left + horizon, left + horizon),
          verdict-tag(v), body,
        ))
        #row("PROVED", [holds whenever a run reaches the check])
        #row("REFUTED", [fails whenever a run reaches it; not a counterexample])
        #row("DEAD", [no run reaches the check])
        #row("UNKNOWN", [the analysis cannot decide])
        #small[Plus a warning at every division whose divisor might be zero.]
      ],
    )
  ],
  sources: [Playground run of the regression test 48-clamp_every_answer (thesis fig:intro-answers)],
  notes: [
    From the user's side, Voblint answers each check with one of four
    verdicts. PROVED and REFUTED say nothing about reachability; only DEAD
    does. A REFUTED check is a real error only if some run reaches it, which
    Voblint does not prove. This is the playground, which we will use live
    later.
  ],
)

#talk-slide(
  105,
  [What we prove: #b(blue)[each set lies inside the next]],
  0,
  section: [Proof],
  [
    #ring(
      green,
      [Verdicts],
      $cal(V)_"res" (v)$,
      [stores in which every definite verdict at $v$ holds],
      ring(
        blue,
        [Report],
        $cal(R)_"res" (v)$,
        [stores the analysis's state at $v$ describes],
        ring(
          vb.cong,
          [Collecting semantics],
          $cal(C)(v) = union.big_c cal(A)(v, c)$,
          [stores of activation traces at $v$, split by context],
          ring(
            vb.called,
            [Graph runs],
            [#raw("cstep")],
            [stores runs of the compiled graph hold at $v$],
            ring(
              ink,
              [Source runs],
              [#raw("pstep")],
              [stores that runs of the VIMP program reach at $v$],
              none,
            ),
          ),
        ),
      ),
    )
  ],
  sources: [After the thesis figure "Soundness at a program point as nested sets" · #isathm("run_voblint_source_sound")],
  notes: [
    Here is what the theorem says, at one program point v. Innermost are the
    stores that real runs of the VIMP program reach there. They are also
    stores of runs of the compiled graph. Those are collected, and the
    collection splits by calling context. The analysis's state at v describes
    all of them, and the verdicts at v hold in all of those stores. Each set
    lies inside the next. A step may add stores no run reaches, which costs
    precision, but it never loses one. The next slides go through the steps
    from the inside out, on a small example.
  ],
)

#talk-slide(
  106,
  [Compile: every source run is #b(blue)[a graph run]],
  0,
  section: [Proof],
  step-slide(
    box(width: 330pt, vimp(
      read("/shared/generated/playground/contexts.vimp").trim(),
      size: 18pt,
      claim: "bump-entry-snapshot",
    )),
    [compile],
    [every source run (#raw("pstep")) is matched by a graph run (#raw("cstep")): $s in cal(C)(v)$],
    bump-graph((("", c-five),)),
  ),
  sources: [#isathm("source_reaches_node_collect") · thesis ch. 3],
  notes: [
    Our running example: bump adds one to its argument, and main calls it
    with 5 and 4. The compiler turns the program into a control-flow graph,
    one node per program point, with call and return edges. The first theorem
    matches every run of the source semantics with a run of the graph. So
    every store a source run reaches at a point is collected at the node for
    that point.
  ],
)

#talk-slide(
  107,
  [The usual collecting semantics #b(red)[forgets the caller]],
  0,
  section: [Proof],
  steps: 2,
  step => [
    #grid(
      columns: (1fr, 1fr),
      column-gutter: 40pt,
      align: top,
      [
        #text(size: 20pt, weight: "bold")[One set of stores per node]
        #v(6pt)
        #align(center, bump-graph((("", grey.darken(30%)),), states: (
          "/exit_bump": [$cal(C) = {arrow.hook.l 6, arrow.hook.l 5}$],
        )))
        #align(center, text(
          size: 20pt,
        )[#text(font: "DejaVu Sans Mono", size: 0.9em)[exit_bump] collects $cal(C) = {arrow.hook.l 6, arrow.hook.l 5}$])
        #align(center, text(
          size: 18pt,
          fill: red,
        )[$a = 5$ at pp3? #h(4pt) no run])
        #v(6pt)
        #text(size: 22pt)[#b(red)[both calls mixed]]
      ],
      reveal(step >= 2)[
        #text(size: 20pt, weight: "bold")[Keep the run instead]
        #v(6pt)
        #steps(2, 3, 4, 5, 6)
        #v(10pt)
        #text(size: 22pt)[return at 5 #sym.arrow.r call at 2]
        #v(6pt)
        #text(size: 22pt)[#b(blue)[keep the path], not only the node]
      ],
    )
  ],
  sources: [Thesis ch. 4, "Calling contexts and the collecting semantics"],
  notes: [
    The classical collecting semantics keeps one set of stores per node. At
    exit_bump it holds both returns, 6 and 5. For a context-insensitive
    analysis that is all it needs. A context-sensitive analysis keeps one
    state per call, and the proof must say which stores each state covers:
    the set cannot, it has forgotten which call produced which store. The
    same gap shows at returns: from the set alone, the return 5 could go back
    to the first call and give a = 5, which no run does. The run itself does
    not have this problem: it shows that the return at step 5 belongs to the
    call at step 2. To match returns to their callers, we have to keep the
    path.
  ],
)

#talk-slide(
  108,
  [Activation traces: #b(blue)[runs, as terms]],
  0,
  section: [Proof],
  [
    #align(center, text(size: 28pt)[
      $t ::= "Root"(pi) | "Call"(t, pi) | "Resume"(t, t', pi)$
    ])
    #v(6pt)
    // The whole run as one term: the root trace on top, the last trace, t4, below.
    // A subterm that occurs twice is drawn once in full and once as a dashed
    // reference.
    #align(center, cetz.canvas(length: 1.45cm, {
      import cetz.draw: *
      let term(pos, ctor, name, a, ref: false) = {
        let c = act-colours.at(a)
        content(pos, box(
          inset: (x: 10pt, y: 6pt),
          radius: 8pt,
          fill: if ref { white } else { c.lighten(88%) },
          stroke: if ref { (paint: c, thickness: 1.5pt, dash: "dashed") } else { 2pt + c },
          text(size: 19pt, fill: c)[#if not ref [*#ctor* ] #name],
        ))
      }
      let path(pos, name, ks, a) = content(pos, box(
        inset: (x: 8pt, y: 5pt),
        radius: 6pt,
        fill: white,
        stroke: 1.2pt + act-colours.at(a),
        text(size: 17pt)[$#name$ #h(2pt) #text(fill: c-sem, weight: "bold", ks.map(str).join(" "))],
      ))
      let edge(a, b) = line(a, b, stroke: 1.2pt + grey)
      // positions
      let t4 = (8.5, -5.4)
      let (t2, t3, p4) = ((3.5, -3.6), (11.5, -3.6), (15.8, -3.6))
      let (t0, t1, p2) = ((0.8, -1.8), (4.6, -1.8), (8.0, -1.8))
      let (t2r, p3) = ((11.0, -1.8), (14.2, -1.8))
      let (p0, t0r, p1) = ((0.8, 0), (3.4, 0), (6.0, 0))
      for (x, y) in (
        (t4, t2),
        (t4, t3),
        (t4, p4),
        (t2, t0),
        (t2, t1),
        (t2, p2),
        (t3, t2r),
        (t3, p3),
        (t0, p0),
        (t1, t0r),
        (t1, p1),
      ) {
        edge((x.at(0), x.at(1) + 0.35), (y.at(0), y.at(1) - 0.35))
      }
      term(t4, [Resume], $t_4$, 0)
      term(t2, [Resume], $t_2$, 0)
      term(t3, [Call], $t_3$, 2)
      path(p4, $pi_4$, (10, 11), 0)
      term(t0, [Root], $t_0$, 0)
      term(t1, [Call], $t_1$, 1)
      path(p2, $pi_2$, (6,), 0)
      term(t2r, [], $t_2$, 0, ref: true)
      path(p3, $pi_3$, (7, 8, 9), 2)
      path(p0, $pi_0$, (1, 2), 0)
      term(t0r, [], $t_0$, 0, ref: true)
      path(p1, $pi_1$, (3, 4, 5), 1)
    }))
    #v(10pt)
    #align(center, text(
      size: 22pt,
    )[A #b(blue)[Call] keeps its caller; a #b(blue)[Resume] pairs that caller with its finished callee.])
  ],
  sources: [#isatype("activation_trace") · numbers: the steps of the example run, 1 to 11 · after the local traces of Schwarz et al., SAS 2021],
  notes: [
    Keeping whole runs as lists makes proofs awkward: every lemma would have
    to search the list for the matching call. Activation traces store the
    same run as a term. A trace is a root for main, a call that records the
    trace that made it, or a resumption that records the suspended caller and
    the finished callee. Here is our run as one term: the last trace t4
    resumes main after bump(4), so it holds t2, the state of main before that
    call, and t3, the finished call. t2 in turn holds t0 and the first call
    t1. The numbers are the steps from the previous slide. A return resumes
    exactly the trace its call recorded; there is no stack to get wrong.
  ],
)

#talk-slide(
  109,
  [Now: #b(green)[the formalization] (interactive)],
  0,

  section: [Proof],
  [
    #v(10pt)
    #set text(size: 24pt)
    #grid(
      columns: (330pt, 1fr),
      column-gutter: 20pt,
      row-gutter: 18pt,
      align: (left + horizon, left + horizon),
      text(weight: "bold")[The whole development],
      formal-link(link(site("formalization.pdf"))[formalization.pdf ↗]),

      text(weight: "bold")[Source semantics], formal-link(isaconst("pstep")),
      text(weight: "bold")[Activation traces],
      [#formal-link(isatype("activation_trace")) #formal-link(isaconst("valid_activation_trace"))],

      text(weight: "bold")[The proof contract],
      [#formal-link(isalocale("activation_coverage")) #formal-link(
          isathm("activation_collect_sound"),
        )],

      text(weight: "bold")[A domain obligation],
      [#formal-link(isathm("congruence_mod_sound")) #formal-link(
          isathm("prefix_congruence_mod_unsound"),
        )],

      text(weight: "bold")[The end-to-end theorem], formal-link(isathm("run_voblint_source_sound")),
    )
    #v(20pt)
    #small[Each name opens its definition in the rendered Isabelle theories on the project site.]
  ],
  notes: [
    Switch to the browser and click through. Start with the PDF to show the
    size. Then the source semantics pstep, the activation trace datatype and
    its validity rules, the coverage locale with its five assumptions and
    the soundness theorem, one domain obligation together with the
    counterexample theorem for Goblint's old remainder operator, and finally
    the end-to-end theorem. Keep it to the statements; do not open proofs.
  ],
)

#talk-slide(
  110,
  [What runs, and #b(blue)[what holds it up]],
  0,
  section: [Proof],
  [
    #align(center, cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let ice = rgb("#7A9AA3")
      rect((-17, -9.4), (17, 0), fill: rgb("#C9D8DD"), stroke: none)
      line((-17, 0), (17, 0), stroke: 2pt + ice)
      line(
        (-0.9, 0),
        (-0.4, 4),
        (0, 2.5),
        (0.4, 4.8),
        (0.9, 0),
        close: true,
        fill: white,
        stroke: 2pt + ice,
      )
      line(
        (-0.9, 0),
        (-3, -1.2),
        (-4, -4),
        (-3.3, -7),
        (0, -8.2),
        (2.9, -7),
        (3.9, -3.6),
        (3, -1.1),
        (0.9, 0),
        close: true,
        fill: rgb("#EEF3F4"),
        stroke: 2pt + ice,
      )
      line(
        (7, -5.6),
        (8.8, -5.1),
        (9.8, -6.4),
        (9.3, -8.2),
        (7.5, -8.5),
        (6.5, -7.3),
        close: true,
        fill: rgb("#EEF3F4"),
        stroke: 2pt + ice,
      )
      let label(pos, anchor, body) = content(pos, anchor: anchor, align(
        if anchor.contains("east") { right } else { left },
        body,
      ))
      label((1.6, 3.4), "west")[#text(
          size: 30pt,
          weight: "bold",
        )[#stat("generated_ocaml") lines] \ #text(
          size: 18pt,
        )[generated OCaml: the analyzer that runs]]
      label((4.4, -2.4), "west")[#text(
          size: 30pt,
          weight: "bold",
        )[#stat("isabelle.lines") lines of Isabelle] \ #text(
          size: 18pt,
        )[#stat("isabelle.theories") theories · #stat("isabelle.proofs") lemmas · #stat("isabelle.defs") definitions]]
      label((-4.6, -1.6), "east")[#text(
        size: 18pt,
      )[#stat("handwritten_ocaml") lines of handwritten OCaml \ parser glue, renderers, CLI, browser \ #emph[outside the proof]]]
      label((-4.6, -5.4), "east")[#text(
        size: 18pt,
      )[#stat("corpus.cases") regression programs \ #stat("eval_witnesses") evaluation witnesses \ #emph[tested, not proved]]]
      label((10.2, -6.8), "west")[#text(
          size: 24pt,
          weight: "bold",
        )[#stat("solver.used.lines") lines] \ #text(
          size: 16pt,
        )[of the vendored TD solver \ proof that Voblint imports]]
    }))
  ],
  sources: [Repository figures measured at build time (thesis stats)],
  notes: [
    What runs above the waterline is the generated OCaml, about thirteen
    thousand lines. Below it, about sixty thousand lines of Isabelle hold it
    up, plus the part of the verified solver proof it imports. Beside the
    proof: handwritten OCaml glue outside the proof, and the regression
    programs and evaluation witnesses, which are tested, not proved.
  ],
)

#talk-slide(
  111,
  [What Voblint #b(blue)[supports]],
  0,
  section: [Demo],
  [
    #grid(
      columns: 6,
      column-gutter: 10pt,
      domain-card([Sign], lattice([⊤], ([\<0], [0], [\>0]), [⊥]), [signs and their unions]),
      domain-card(
        [Interval],
        cetz.canvas(length: 1cm, {
          import cetz.draw: *
          line((0, 0), (4.6, 0), stroke: 1.5pt + grey)
          rect((1.2, -0.3), (3.2, 0.3), radius: 0.1, fill: pale, stroke: 1.5pt + ink)
          content((2.2, 0.9), text(size: 15pt, font: "DejaVu Sans Mono")[[−2, 5]])
        }),
        [bounds, with widening],
      ),
      domain-card([Parity], lattice([⊤], ([even], [odd]), [⊥]), [even or odd]),
      domain-card(
        [Congruence],
        cetz.canvas(length: 1cm, {
          import cetz.draw: *
          line((0, 0), (4.6, 0), stroke: 1.5pt + grey)
          for i in range(10) {
            let hit = calc.rem(i, 3) == 2
            circle(
              (0.3 + i * 0.45, 0),
              radius: if hit { 0.16 } else { 0.07 },
              fill: if hit { amber } else { grey },
              stroke: none,
            )
          }
          content((2.3, 0.8), text(size: 15pt, font: "DejaVu Sans Mono")[x ≡ 2 mod 3])
        }),
        [remainders],
      ),
      domain-card(
        [Int],
        block(inset: 4pt, {
          set text(size: 12pt, font: "DejaVu Sans Mono")
          grid(
            columns: 2,
            column-gutter: 8pt,
            row-gutter: 6pt,
            [sign], [\>0],
            [interval], [[1,9]],
            [parity], [odd],
            [congr.], [1 mod 4],
          )
        }),
        [the four, combined],
      ),
      domain-card(
        [Order],
        text(size: 22pt)[$x < y$\ $y <= z$],
        [relations $x <= y$],
      ),
    )
    #v(12pt)
    #set text(size: 21pt)
    #grid(
      columns: (auto, 1fr),
      column-gutter: 20pt,
      row-gutter: 12pt,
      text(weight: "bold")[Contexts], [none · entry state · call string of length $k$],
      text(weight: "bold")[Global updates],
      [join · join per origin · warrow · warrow per origin · bounded narrowing],

      text(weight: "bold")[Program globals], [flow-sensitive · flow-insensitive],
    )
    #v(10pt)
    // Every option is chosen independently: any non-empty set of the
    // domains, a context kind, a rule for global updates and a placement of
    // program globals.
    #let domains = 6
    #let analyses = calc.pow(2, domains) - 1
    #let total = analyses * 3 * 5 * 2
    #align(center, block(inset: 10pt, radius: 10pt, fill: marker.lighten(40%), text(size: 23pt)[
      #analyses sets of the #domains domains × 3 contexts × 5 update rules × 2 placements\
      = #b(blue)[#(str(calc.floor(total / 1000)) + "," + str(calc.rem(total, 1000))) ways] to analyze a program, every report #b(green)[proved sound]
    ]))
  ],
  sources: [Thesis ch. 11 (instances) · the end-to-end theorem holds under every configuration run_voblint offers (§10.4)],
  notes: [
    What you can select, before we try it. Four non-relational numeric
    domains: sign, interval, parity, congruence. Int is their reduced
    product, where the components sharpen one another. Order is a relational
    analysis that tracks facts like x < y between variables; it shows the
    framework is not limited to per-variable maps. Analyses can be combined
    and answer each other's queries. Contexts: none, the entry state, or
    call strings of bounded length. Several update rules for shared values,
    and globals kept per point or shared. The end-to-end theorem holds for
    every one of these configurations.
  ],
)

#talk-slide(
  112,
  [What this means #b(blue)[for Goblint]],
  0,
  section: [Conclusion],
  [
    #let voblint-lines = int(stat("generated_ocaml").replace(",", ""))
    #grid(
      columns: (auto, 1fr),
      column-gutter: 40pt,
      align: horizon,
      cetz.canvas(length: 0.78cm, {
        import cetz.draw: *
        let rg = 3.3
        let rv = rg * calc.sqrt(voblint-lines / goblint-ocaml-lines)
        let (xg, xv) = (0, 17)
        circle((xg, 0), radius: rg, fill: white, stroke: 3pt + blue)
        content((xg, 0), image("assets/goblint.svg", width: 2.65cm))
        content((xg, -rg - 0.3), anchor: "north", align(center)[
          #text(size: 19pt, weight: "bold")[Goblint]\
          #text(size: 14pt, fill: grey)[≈ 82,000 lines of OCaml]
        ])
        // Voblint, drawn to scale against Goblint.
        circle((xv, 0), radius: rv, fill: green.lighten(85%), stroke: 3pt + green)
        content((xv, 0), image("assets/isabelle.svg", height: 1.3 * rv * 0.78cm))
        content((xv, -rv - 0.3), anchor: "north", align(center)[
          #text(size: 19pt, weight: "bold")[Voblint]\
          #text(size: 14pt, fill: grey)[#stat("generated_ocaml") lines, proved]
        ])
        // Today: Voblint follows Goblint's architecture.
        bezier(
          (xg + rg * 0.7, rg * 0.7),
          (xv - rv * 0.7, rv * 0.7),
          (6.5, 4.6),
          (11.5, 4.6),
          stroke: 4pt + blue,
          mark: (end: ">", fill: blue),
        )
        content((8.5, 4.2), anchor: "south", text(
          size: 19pt,
          weight: "bold",
        )[today: #b(blue)[the architecture]])
        // Hoped for: verified parts flow back.
        bezier(
          (xv - rv * 0.7, -rv * 0.7),
          (xg + rg * 0.7, -rg * 0.7),
          (11.5, -4.6),
          (6.5, -4.6),
          stroke: (paint: green, thickness: 4pt, dash: "dashed"),
          mark: (end: ">", fill: green),
        )
        content((8.5, -4.2), anchor: "north", text(
          size: 19pt,
          weight: "bold",
        )[next: #b(green)[verified parts back]])
      }),
      [
        #set text(size: 21pt)
        #text(size: 22pt, weight: "bold", fill: green)[Verified, could go back]
        #set list(spacing: 14pt)
        - abstract domains: sign, interval, parity, congruence, their product
        - interval widening and narrowing
        - the congruence remainder, proved after Goblint's bug
        - the TD solver and its update rules #text(size: 16pt, fill: grey)[(verified before)]
        - context policies, as obligations to check
        #v(10pt)
        #text(
          size: 18pt,
          fill: grey,
        )[First needed: machine integers; Goblint computes with C's integer kinds.]
      ],
    )
  ],
  sources: [Circle areas to scale: Voblint's generated OCaml vs. Goblint's src/ without vendored code (goblint/analyzer 17d08e4) · thesis §15.2],
  notes: [
    Today the dependency runs one way: Voblint is built after Goblint's
    architecture, and it is much smaller. The circles are drawn to scale by
    lines of OCaml, about thirteen thousand against eighty-two thousand, and
    Voblint covers a small language and six domains. So the proofs do not
    show Goblint correct; they show that its architecture admits a modular
    soundness proof. The hope is the other direction: a bug such as the
    remainder one replayed as a counterexample theorem, a new domain
    operation checked against its obligation before it lands, and verified
    components, exported as OCaml, finding their way back into Goblint's
    source.
  ],
)
