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
#import "../lib/figures.typ": snapshot-var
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

// The two concrete semantics, styled alike on every slide.
#let sem(name) = text(fill: blue, weight: "bold", raw(name))

// A coverage obligation's name, in the thesis's small capitals.
#let ob(name) = text(fill: vb.locale, weight: "bold", smallcaps(name))

// ============================================================ Motivation

#page(fill: night, margin: 0pt)[
  #metadata((
    id: 1,
    title: [Voblint],
    seconds: 25,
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
  85,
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
  [#b(red)[Unsound claims] in a large analyzer],
  80,
  section: [Motivation],
  steps: 2,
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
        ([`c % 2 == 1` always holds], if step >= 2 { red } else { green }),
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
        // The question mark asks whether the claim can be trusted.
        content(
          (21.2, y),
          anchor: "west",
          box(
            inset: (x: 12pt, y: 8pt),
            radius: 8pt,
            fill: c,
            text(size: 20pt, fill: white, weight: "bold")[#if c == red [✗] else [✓] #body],
          )
            + h(10pt)
            + text(size: 30pt, fill: marker.darken(15%), weight: "black")[?],
        )
      }
    }))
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
  4,
  [Isabelle: #b(green)[programs and their proofs]],
  55,
  section: [Motivation],
  [
    #v(1fr)
    #grid(
      columns: (300pt, 1fr),
      column-gutter: 50pt,
      align: horizon,
      align(center, stack(
        spacing: 24pt,
        image("assets/isabelle.svg", height: 220pt),
        text(size: 22pt)[A functional language #linebreak() with a #b(green)[proof checker]],
      )),
      // The plan: Goblint's design, rebuilt in Isabelle with a proof.
      align(center, grid(
        columns: (auto, auto, auto),
        column-gutter: 28pt,
        align: center + horizon,
        stack(
          spacing: 14pt,
          circle(radius: 95pt, fill: white, stroke: 3pt + blue, align(
            center + horizon,
            image("assets/goblint.svg", width: 130pt),
          )),
          text(size: 24pt, weight: "bold")[Goblint],
          text(size: 18pt, fill: grey)[OCaml, tested],
        ),
        stack(
          spacing: 8pt,
          text(size: 20pt, fill: green, weight: "bold")[rebuild in Isabelle],
          text(size: 60pt, fill: green)[⟶],
        ),
        stack(
          spacing: 14pt,
          box(radius: 95pt, clip: true, stroke: 3pt + green, image(
            "assets/voblint.png",
            width: 190pt,
          )),
          text(size: 24pt, weight: "bold")[Voblint],
          text(size: 18pt, fill: grey)[Isabelle, #b(green)[proved]],
        ),
      )),
    )
    #v(1fr)
  ],
  notes: [
    Proof assistants such as Isabelle or Lean are known for checking
    mathematics. Most of them are also functional programming languages with
    a rich type system: you write a program and prove facts about it in the
    same file, and a small kernel checks every proof. So the plan of this
    thesis: rebuild a Goblint-style analyzer inside Isabelle, Voblint, short
    for verified Goblint, and prove that its answers hold for every run of
    the program.
  ],
)

// Isabelle's generated OCaml for one function: build.py lifts it from the
// exported code and passes it in, so the slide shows what was generated.
#let plus-parity-ocaml = sys.inputs.at(
  "plus-parity-ocaml",
  default: "(* pixi run slides fills this in *)",
)

// ======================================================= Language, example

#talk-slide(
  5,
  [Our language: VIMP, #b(blue)[a small C]],
  90,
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
    #align(center, image(svg("island"), height: 340pt))
    #v(1fr)
  ],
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
  6,
  [Small-step #b(blue)[source semantics]],
  55,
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
        ]
      ],
      [
        #text(size: 24pt, weight: "bold")[VIMP: #sem("pstep"), one step at a time, in Isabelle]
        #v(10pt)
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
  notes: [
    To prove anything about VIMP programs, we need to say exactly what they
    do. For C that is written down in prose: the C11 standard draft has 701
    pages. VIMP's semantics is a mathematical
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


// The bump example's graph: `copies` lists (label, colour) per copy of bump,
// `states` maps "copy/node" to a note under that node.
#let bump-snap = claim-snapshot("bump-entry-snapshot")
#let bump-state(node, var) = (
  bump-snap.nodes.at(node).lines.find(l => l.starts-with(var + "=")).slice(var.len() + 1)
)
#let bump-graph(copies, states: (:), hl: ()) = cetz.canvas(length: 1.4cm, {
  import cetz.draw: *
  let node(pos, name, c, key) = {
    let on = key in hl
    rect(
      (pos.at(0) - 1.2, pos.at(1) - 0.32),
      (pos.at(0) + 1.2, pos.at(1) + 0.32),
      radius: 0.12,
      fill: if on { marker } else { c.lighten(88%) },
      stroke: (if on { 3.5pt } else { 1.5pt }) + c,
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


// The steps of bump-run with the given numbers.
#let steps(..ks) = (
  bump-run.filter(r => r.at(1) in ks.pos()).map(((a, k, n, s)) => tup(a, k, n, s)).join(h(5pt))
)

#let tup-plain(a, node, store, size: 18pt) = box(
  inset: (x: 6pt, y: 4pt),
  radius: 5pt,
  fill: act-colours.at(a).lighten(85%),
  stroke: 1.2pt + act-colours.at(a),
  text(size: size)[(#raw(node), #store)],
)

// One graph state as a tower: frames at the bottom, the current node and
// store on top. `frames` lists (activation, return node), bottom first.
#let tower(a, node, store, frames) = {
  let cell(c, body, top: false) = box(
    width: 160pt,
    inset: (x: 6pt, y: 8pt),
    fill: c.lighten(if top { 82% } else { 92% }),
    stroke: (if top { 2pt } else { 1.2pt }) + c,
    align(center, {
      show raw: set text(size: 16pt)
      text(size: 17pt, body)
    }),
  )
  stack(
    cell(act-colours.at(a), [#raw(node) \ #store], top: true),
    ..frames.rev().map(((fa, ret)) => cell(act-colours.at(fa))[frame: ↩ #raw(ret)]),
  )
}

// A call inside an activation's path, and one activation's box.
#let call-tag(a, name) = box(
  inset: (x: 6pt, y: 4pt),
  radius: 5pt,
  stroke: (paint: act-colours.at(a), thickness: 1.2pt, dash: "dashed"),
  text(size: 17pt, fill: act-colours.at(a), weight: "bold")[↪ #name],
)
#let act-block(a, name, tag, body, ..inner) = block(
  width: 100%,
  inset: 10pt,
  radius: 10pt,
  stroke: 2pt + act-colours.at(a),
  fill: act-colours.at(a).lighten(95%),
  below: 8pt,
)[
  #text(size: 20pt, weight: "bold", fill: act-colours.at(a), name) #h(8pt) #text(
    size: 18pt,
    fill: act-colours.at(a),
    tag,
  )
  #h(10pt) #body
  #inner.pos().map(x => pad(left: 28pt, x)).join()
]
#let ctor-tag(body) = text(size: 17pt, fill: c-sem, weight: "bold", body)
// The bump-run steps with the given numbers, without their numbers.
#let plain-steps(..ks) = (
  bump-run
    .filter(r => r.at(1) in ks.pos())
    .map(((a, k, n, st)) => tup-plain(a, n, st, size: 17pt))
    .join(h(4pt))
)

#talk-slide(
  7,
  [Compilation and #b(blue)[lockstep simulation]],
  100,
  section: [Proof],
  steps: 4,
  step => {
    // One point of the run per click: the source line, the graph node, and
    // both configurations, which hold the same store.
    let points = (
      (6, "main/pp2", "a = bump(5); …", [·], [], []),
      (
        2,
        "/pp0",
        "return n + 1; restore; …",
        $n = 5$,
        [(#raw("a"), ·)],
        [(#raw("pp3"), #raw("a"), ·)],
      ),
      (7, "main/pp3", "b = bump(4); …", $a = 6$, [], []),
      (8, "main/pp4", "check(a == 6); …", $a = 6, b = 5$, [], []),
    )
    let (line, node, cmd, store, src-frames, gstack) = points.at(step - 1)
    let same(body) = box(inset: (x: 5pt, y: 2pt), radius: 4pt, fill: green.lighten(80%), body)
    // The configuration style of the pstep slide before.
    let conf(head, body) = box(
      inset: (x: 12pt, y: 8pt),
      radius: 6pt,
      fill: white,
      stroke: 1.5pt + blue,
      text(size: 19pt)[#text(fill: grey, head) #h(6pt) #body],
    )
    grid(
      columns: (auto, auto, auto),
      column-gutter: 24pt,
      align: horizon,
      box(width: 330pt, vimp(
        read("/shared/generated/playground/contexts.vimp").trim(),
        size: 18pt,
        claim: "bump-entry-snapshot",
        highlights: ((line: line, fill: marker),),
      )),
      align(center, stack(
        spacing: 6pt,
        text(size: 22pt, weight: "bold", fill: blue)[compile],
        text(size: 50pt, fill: blue)[⟶],
        box(width: 150pt, text(size: 15pt, fill: grey)[Goblint analyzes the control-flow graph,
          so Voblint does too]),
      )),
      scale(80%, reflow: true, bump-graph((("", c-five),), hl: (node,))),
    )
    v(1fr)
    align(center, grid(
      columns: (auto, auto),
      column-gutter: 16pt,
      row-gutter: 10pt,
      align: (right + horizon, left + horizon),
      text(size: 18pt, fill: grey)[source, #sem("pstep"):],
      conf([(command, store, stack)], [(#raw(cmd), #same(store), [#src-frames])]),

      text(size: 18pt, fill: grey)[graph, #sem("cstep"):],
      conf([(node, store, stack)], [(#raw(node.split("/").last()), #same(store), [#gstack])]),
    ))
    v(1fr)
    align(center, text(size: 22pt)[Every source step is matched by #b(blue)[zero or more graph
        steps] that reach #b(green)[the same store].])
  },
  sources: [#isathm("csim_step") · #isathm("source_reaches_node_collect") · #isatype("cconf")],
  notes: [
    Goblint does not analyze the source text. It analyzes a control-flow
    graph: one node per program point, and call and return edges between
    procedures. All its equations are written over that graph, so Voblint
    compiles VIMP to a graph too. To trust the analysis of the graph, we need
    a second semantics, cstep, that runs on the graph. A graph configuration
    is a node, a store, and a stack: a call pushes where to return, the
    variable that receives the result, and the caller's store; a return pops
    it. The source keeps a stack too, but without the return point: there the
    caller's remaining work stays in the command, after restore. Inside bump,
    both stacks hold one entry, with result variable a and main's empty store.
    The proof puts one finger on
    the source and one on the graph and steps them together. Click through:
    the call to bump, inside bump with n = 5, back in main with a = 6, then
    the checks. At every point both sides hold the same store. Formally a
    forward simulation: every source step is matched by zero or more graph
    steps, because some source steps only rearrange the command. Only this
    direction is proved, and it is all soundness needs: an analysis that
    covers every graph run also covers every source run.
  ],
)

#talk-slide(
  8,
  [A concrete semantics #b(blue)[for contexts]],
  60,
  section: [Proof],
  {
    let yes = text(size: 30pt, fill: green, weight: "bold")[✓]
    let no = text(size: 30pt, fill: red, weight: "bold")[✗]
    let head(body) = text(size: 21pt, weight: "bold", body)
    let kind(body) = text(size: 15pt, weight: "regular", fill: grey, body)
    let row(what, why, p, c, t) = (
      [#text(size: 22pt, what) \ #text(size: 16pt, fill: grey, why)],
      p,
      c,
      t,
    )
    v(1fr)
    align(center, text(size: 28pt)[
      $t ::=$ #h(4pt) #ctor-tag(text(size: 28pt)[Root]) $pi$ #h(14pt) | #h(10pt)
      #ctor-tag(text(size: 28pt)[Call]) $t space pi$ #h(14pt) | #h(10pt)
      #ctor-tag(text(size: 28pt)[Resume]) $t space t' space pi$
    ])
    v(1fr)
    align(center, table(
      columns: (auto, 150pt, 150pt, 190pt),
      align: (left + horizon, center + horizon, center + horizon, center + horizon),
      inset: (x: 14pt, y: 9pt),
      stroke: (x, y) => if y == 0 { (bottom: 1.5pt + grey) } else if y > 1 {
        (top: 0.6pt + pale)
      },
      head[the proof has to …],
      head[source \ #sem("pstep") \ #kind[small-step]],
      head[graph \ #sem("cstep") \ #kind[small-step]],
      head[activation traces \ #sem("valid_activation_trace") \ #kind[trace semantics]],
      ..row([attach a state to a program point], [one fixed place per statement], no, yes, yes),
      ..row([read the call string], [the return nodes on the stack], no, yes, yes),
      ..row(
        [keep the execution history],
        [each call's path, and its caller's],
        no,
        no,
        yes,
      ),
      ..row(
        [read the call's entry store],
        [a frame keeps the caller's store, not the callee's],
        no,
        no,
        yes,
      ),
      ..row(
        [cover every context policy at once],
        [one semantics, one proof],
        no,
        no,
        yes,
      ),
    ))
    v(1fr)
  },
  sources: [#isatype("activation_trace") · #isaconst("valid_activation_trace") · #isaconst("activation_context_rel") · after the local traces of Schwarz et al., SAS 2021],
  notes: [
    The analysis keeps one state per node and context, and the proof has to
    show that each of these states covers the right concrete stores. Each row
    is one thing the proof needs from the concrete semantics. First, a place
    to attach a state to: pstep has none, its state is the rewritten
    remaining program, and with recursion one function body appears in many
    shapes at once. cstep has the node. It also has the call string: the
    return nodes on its stack. Both semantics, however, only keep the current
    state: what happened before is gone. Contexts are made from that history.
    Entry-state contexts, for example, need the store a call started with, and a frame keeps only the caller's store, so the callee's
    first assignment loses it. One could add the entry store to every frame,
    but then the semantics is built for one policy, and the next policy needs
    a new frame and a new proof. An activation trace keeps the whole call:
    its path, its entry store and its caller. Every policy is a function on
    traces, so call strings, entry-state contexts and no contexts share one
    proof. The idea follows Michael Schwarz's local traces.
  ],
)

#talk-slide(
  9,
  [Activation traces: #b(blue)[a run as a tree of calls]],
  150,
  section: [Proof],
  steps: 12,
  click => {
    // The last click regroups the finished run as nested activations.
    let grouped = click == 12
    let step = calc.min(click, 11)
    // The current step of bump-run, on the graph and in the trace.
    let (a, k, node, store) = bump-run.find(r => r.at(1) == step)
    let key = (if a == 0 { "main/" } else { "/" }) + node
    let gstack = if step in (3, 4, 5) { [(#raw("pp3"), #raw("a"), ·)] } else if step in (7, 8, 9) {
      [(#raw("pp4"), #raw("b"), $a = 6$)]
    } else { [] }
    // The run as one term, root on top. The paths are the leaves, in run order
    // along the bottom; a trace appears at the step that creates it.
    let tree = cetz.canvas(length: 1.25cm, {
      import cetz.draw: *
      let current = if step <= 2 { 0 } else if step <= 5 { 1 } else if step == 6 { 2 } else if (
        step <= 9
      ) { 3 } else { 4 }
      let born = (1, 3, 6, 7, 10)
      let acts = (0, 1, 0, 2, 0)
      let ctors = ([Root], [Call], [Resume], [Call], [Resume])
      let ctxs = ([], [$n = 5$], [], [$n = 4$], [])
      let terms = ((1.4, 2.6), (5.2, 3.3), (7.0, 5.0), (12.4, 5.7), (14.6, 7.4))
      let paths = (
        ((1.4, 0), (1, 2)),
        ((5.2, 0), (3, 4, 5)),
        ((8.9, 0), (6,)),
        (
          (12.4, 0),
          (7, 8, 9),
        ),
        ((16.6, 0), (10, 11)),
      )
      // Children of each trace: earlier traces, then its own path.
      let kids = ((), (0,), (0, 1), (2,), (2, 3))
      let alive(i) = step >= born.at(i)
      // The final extent, so the tree does not shift while it grows.
      rect((-0.6, -0.6), (18.4, 8.0), stroke: none)
      for i in range(5) {
        if alive(i) {
          for j in kids.at(i) { line(terms.at(i), terms.at(j), stroke: 1.5pt + grey) }
          line(terms.at(i), paths.at(i).at(0), stroke: 1.5pt + grey)
        }
      }
      for i in range(5) {
        let c = act-colours.at(acts.at(i))
        let chip(k) = {
          let body = box(
            inset: (x: 5pt, y: 3pt),
            radius: 4pt,
            fill: if k == step { marker } else { c.lighten(85%) },
            stroke: (if k == step { 2.5pt } else { 1.2pt }) + c,
            text(size: 16pt, weight: "bold", fill: c-sem, str(k)),
          )
          // hide() has no effect inside a cetz canvas, so a future step is drawn transparent.
          if k <= step { body } else {
            text(fill: white.transparentize(100%), box(
              inset: (x: 5pt, y: 3pt),
              stroke: 1.2pt + white.transparentize(100%),
              text(size: 16pt, weight: "bold", str(k)),
            ))
          }
        }
        let (pos, ks) = paths.at(i)
        let leaf = box(
          inset: (x: 7pt, y: 5pt),
          radius: 6pt,
          fill: white,
          stroke: 1.5pt + c,
          [#text(size: 18pt)[$pi_#i$] #h(3pt) #ks.map(chip).join(h(3pt))],
        )
        if alive(i) {
          content(pos, leaf)
          content(terms.at(i), box(
            inset: (x: 9pt, y: 6pt),
            radius: 8pt,
            fill: if i == current { c.lighten(70%) } else { c.lighten(90%) },
            stroke: (if i == current { 3pt } else { 1.5pt }) + c,
            text(size: 18pt, fill: c)[*#ctors.at(i)* $t_#i$ #ctxs.at(i)],
          ))
        }
      }
    })
    grid(
      columns: (auto, 1fr),
      column-gutter: 24pt,
      align: horizon,
      {
        align(center, bump-graph((("", c-five),), hl: (key,)))
        v(6pt)
        align(center, box(
          inset: (x: 10pt, y: 7pt),
          radius: 6pt,
          fill: white,
          stroke: 1.5pt + blue,
          text(
            size: 16pt,
          )[#text(fill: c-sem, weight: "bold", str(step)) #h(3pt) #sem("cstep") #h(3pt) (#raw(node), #store, [#gstack])],
        ))
      },
      if grouped {
        let chips(..ks) = ks
          .pos()
          .map(k => {
            let (a, _, n, st) = bump-run.find(r => r.at(1) == k)
            tup-plain(a, n, st, size: 16pt)
          })
          .join(h(4pt))
        act-block(
          0,
          [main],
          [],
          [#chips(1, 2) #call-tag(1, [bump(5)]) #chips(6) #call-tag(2, [bump(4)]) #chips(10, 11)],
          act-block(1, [bump(5)], [context $n = 5$], chips(3, 4, 5)),
          act-block(2, [bump(4)], [context $n = 4$], chips(7, 8, 9)),
        )
      } else { align(center, tree) },
    )
  },
  sources: [#isatype("activation_trace") · after the local traces of Schwarz et al., SAS 2021 · the project site's run explorer],
  notes: [
    Click through the run. Left, the graph semantics: one node, the store,
    the stack. Right, the same run as one activation trace. Its paths sit
    along the bottom in run order, and above them the trace term that owns
    each path. main starts as Root t0. The call bump(5) creates Call t1,
    which points back to its caller t0 and carries its context n = 5. The
    return creates Resume t2, which holds both the caller and the finished
    call. The second call and its return repeat this with t3 and t4. Compare
    steps 5 and 9: both at exit_bump, and the stack only says where to
    continue. In the term, they sit under different calls with different
    contexts. The last click regroups the finished run by activation: each
    call is one box with its context, nested in its caller. The analyzer
    never builds a trace; they exist only in the proof.
  ],
)

#talk-slide(
  10,
  [The collecting semantics, #b(blue)[split by context]],
  60,
  section: [Proof],
  {
    let pp0(c, body) = text(size: 15pt, fill: c, weight: "bold", body)
    let caption(body) = align(center, text(size: 20pt, body))
    v(1fr)
    grid(
      columns: (1fr, 1fr),
      row-gutter: 14pt,
      align: (center + bottom, center + bottom),
      scale(85%, reflow: true, bump-graph((("", c-main),), states: (
        "/pp0": pp0(c-main)[$n in {4, 5}$],
      ))),
      scale(85%, reflow: true, bump-graph((("n = 5", c-five), ("n = 4", c-four)))),

      caption[$cal(C)(v)$: the stores of all traces at $v$],
      caption[$cal(A)(v, c)$: only the traces with context $c$],
    )
    v(1fr)
    align(center, block(inset: 14pt, radius: 10pt, fill: marker.lighten(40%), text(size: 26pt)[
      $cal(A)(v, c) = {"store"(t) | t in cal(T), #h(4pt) t "ends at" v, #h(4pt) t "has context" c}$
      #v(8pt)
      $cal(C)(v) = union.big_c cal(A)(v, c)$
    ]))
    v(1fr)
  },
  sources: [#isaconst("node_collect") · #isaconst("activation_collect") · #isathm("node_collect_eq_Union_activation_of_has_context")],
  notes: [
    Before the abstract side, one more concrete object. The collecting
    semantics C of v is the set of all stores that valid traces reach at
    node v. With contexts we split it: A of v and c keeps only the traces
    whose context is c. Picture it as a graph where every function is
    copied once per context: bump with n = 5 and bump with n = 4. At pp0,
    C holds both stores, and each copy holds one. Every trace has a context,
    so the pieces add up to the whole: C is the union of the A's. The
    analysis computes one abstract state per node of this split graph, and
    A of v and c is exactly what that state has to cover.
  ],
)

#talk-slide(
  11,
  [Connection to #b(green)[abstract interpretation]],
  60,
  section: [Proof],
  {
    grid(
      columns: (1fr, auto),
      column-gutter: 30pt,
      align: horizon,
      {
        set text(size: 23pt)
        let stage(n, head, body) = grid(
          columns: (44pt, 1fr),
          align: (center + top, left + top),
          text(size: 26pt, weight: "bold", fill: grey, str(n)),
          [#text(weight: "bold", head) \ #text(size: 20pt, fill: rgb("#444"), body)],
        )
        let down = align(center, text(size: 26pt, fill: grey)[↓])
        stage(1, [Equations], [one unknown $sigma(v, c)$ per node, one inequality per edge])
        down
        stage(2, [Obligations], [each equation covers its concrete step: #ob[Init], #ob[Intra],
          #ob[Call], #ob[Return], #ob[Total]])
        down
        block(inset: 14pt, radius: 10pt, fill: marker.lighten(40%), stage(
          3,
          [Sound],
          [every solution over-approximates the activation semantics:
            #align(center, text(
              size: 24pt,
              fill: black,
            )[$cal(A)(v, c) subset.eq gamma(sigma(v, c))$])],
        ))
      },
      {
        bump-graph((("n = 5", c-five), ("n = 4", c-four)))
        v(8pt)
        align(center, text(size: 19pt)[one unknown $sigma(v, c)$ per node])
      },
    )
  },
  sources: [#isalocale("activation_coverage") · #isathm("activation_collect_sound") · the theorem holds for any cover; here $"cover" = gamma compose sigma$],
  notes: [
    This is the bridge from the concrete side to the abstract one. The
    analysis builds equations over the split graph: one unknown per node and
    context, one inequality per edge. If these equations meet five local
    obligations, each saying that one kind of step is covered, then every
    solution over-approximates the activation semantics. That is all the
    analyzer needs: whatever the solver returns, if it solves the equations,
    the result is sound.
  ],
)

#talk-slide(
  12,
  [#b(blue)[Interval equations] for #raw("bump")],
  45,
  section: [Proof],
  {
    // Right-hand sides follow the graph's edges.
    let five = $[5, 5]$
    let four = $[4, 4]$
    let at(node, c) = if c == none { $sigma(#raw(node))$ } else { $sigma(#raw(node), #c)$ }
    let row(c, lhs, rhs) = (text(fill: c, lhs), $supset.eq.sq$, text(fill: c, rhs))
    let enter = $"enter"^sharp$
    let combine = $"combine"^sharp$
    grid(
      columns: (auto, 1fr),
      column-gutter: 16pt,
      align: (left + horizon, right + horizon),
      scale(90%, reflow: true, bump-graph((("n = 5", c-five), ("n = 4", c-four)))),
      {
        set text(size: 22pt)
        table(
          columns: 3,
          stroke: none,
          inset: (x: 6pt, y: 5pt),
          align: (right, center, left),
          ..row(c-main, at("entry_main", none), $top$),
          ..row(c-main, at("pp2", none), at("entry_main", none)),
          ..row(
            c-five,
            at("entry_bump", five),
            $enter(#at("pp2", none), 5)$,
          ),
          ..row(c-five, at("pp0", five), at("entry_bump", five)),
          ..row(
            c-five,
            at("exit_bump", five),
            $[| "ret" := n + 1 |]^sharp #at("pp0", five)$,
          ),
          ..row(
            c-main,
            at("pp3", none),
            $combine(#at("pp2", none), #at("exit_bump", five))$,
          ),
          ..row(
            c-four,
            at("entry_bump", four),
            $enter(#at("pp3", none), 4)$,
          ),
          ..row(c-four, at("pp0", four), at("entry_bump", four)),
          ..row(
            c-four,
            at("exit_bump", four),
            $[| "ret" := n + 1 |]^sharp #at("pp0", four)$,
          ),
          ..row(
            c-main,
            at("pp4", none),
            $combine(#at("pp3", none), #at("exit_bump", four))$,
          ),
        )
      },
    )
  },
  sources: [Interval analysis, entry-state contexts · $"ret"$ is the callee's result slot · main's context omitted],
  notes: [
    Here is what the equations look like for our example, with intervals.
    One unknown per node of the split graph, one inequality per edge. The
    call bump(5) enters the copy with context [5, 5], and the return combines
    the caller's state at pp2 with the callee's result. The solver then
    computes a solution: n = [5, 5] in the first copy, a = [6, 6] at pp3.
    The obligations from the previous slide are
    about these right-hand sides: each one must cover its concrete step.
  ],
)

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

#talk-slide(
  13,
  [Available #b(blue)[Voblint features]],
  45,
  section: [Proof],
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



// The chain at the check m >= 2 of a program that calls f twice, after the
// thesis's figure "The sets of stores at the check": the report and the verdict
// are analyzer output (claim chain-split-entry), the sets of runs are by hand.
#let chain-example = {
  let snap = claim-snapshot("chain-split-entry")
  let ctx(node) = snapshot-cluster-of(snap, node).ctx
  let range-of(state) = {
    let m = state.match(regex("\[(-?\d+),(-?\d+)\]"))
    assert(m != none, message: "unexpected state " + state)
    (int(m.captures.at(0)), int(m.captures.at(1)))
  }
  let r1 = range-of(snapshot-var("chain-split-entry", "f_pp1_ctx0", "m"))
  let r2 = range-of(snapshot-var("chain-split-entry", "f_pp1_ctx1", "m"))
  let verdict = snapshot-verdict(snap, "m >= 2")
  let code = box(width: 400pt, vimp(
    "fun f(n) {\n  m = 2 * n;\n  __voblint_check(m >= 2);\n  __voblint_check(m == 2);\n  return m;\n}\n\nfun main() {\n  a = f(1);\n  x = __voblint_nondet_int();\n  if (0 < x && x < 4) {\n    b = f(x);\n  }\n}",
    size: 14pt,
    claim: "chain-split-entry",
    highlights: ((line: 3, fill: marker),),
  ))
  let chain = cetz.canvas(length: 1cm, {
    import cetz.draw: *
    let (lo, hi, u) = (-1, 8, 0.95)
    let X(m) = (m - lo) * u
    // The source runs reach m = 2 through f(1) and m = 2, 4, 6 through f(x), 0 < x < 4.
    let rows = (
      ([$cal(S)(v)$], "dots", (2, 4, 6), ink),
      ([$cal(A)(v,$ #raw(ctx("f_pp1_ctx0"))$)$], "dots", (2,), vb.called),
      ([$cal(A)(v,$ #raw(ctx("f_pp1_ctx1"))$)$], "dots", (2, 4, 6), vb.called),
      ([#text(fill: vb.cong)[$cal(C)(v)$], collected], "dots", (2, 4, 6), vb.cong),
      (
        [#text(fill: blue)[$cal(R)_"res" (v)$], the report],
        "bar",
        (calc.min(r1.at(0), r2.at(0)), calc.max(r1.at(1), r2.at(1))),
        blue,
      ),
      ([#text(fill: green)[$cal(V)_"res" (v)$], #verdict-tag(verdict)], "from", 2, green),
    )
    for (k, (name, kind, vals, col)) in rows.enumerate() {
      let y = -1.1 * k
      content((-0.4, y), text(size: 18pt, name), anchor: "east")
      line((X(lo), y), (X(hi), y), stroke: 0.8pt + pale)
      if kind == "dots" {
        for m in vals { circle((X(m), y), radius: 0.18, fill: col, stroke: none) }
      } else if kind == "bar" {
        line((X(vals.at(0)), y), (X(vals.at(1)), y), stroke: 7pt + col.lighten(40%))
        for m in range(vals.at(0), vals.at(1) + 1) {
          circle((X(m), y), radius: 0.18, fill: col, stroke: none)
        }
      } else {
        line((X(vals), y), (X(hi), y), stroke: 7pt + col.lighten(60%), mark: (
          end: ">",
          fill: col.lighten(60%),
        ))
        for m in range(vals, hi) { circle((X(m), y), radius: 0.18, fill: col, stroke: none) }
      }
    }
    // Which side of the theorem each row belongs to.
    let group(k0, k1, label) = {
      let (y0, y1) = (-1.1 * k0 + 0.35, -1.1 * k1 - 0.35)
      cetz.decorations.brace(
        (X(hi) + 0.6, y0),
        (X(hi) + 0.6, y1),
        stroke: 1.2pt + grey,
        amplitude: 0.3,
      )
      content((X(hi) + 1.1, (y0 + y1) / 2), anchor: "west", text(size: 17pt, fill: grey, label))
    }
    group(0, 3, [concrete semantics])
    group(4, 4, [analyzer])
    group(5, 5, [what the user sees])
    let ya = -1.1 * rows.len() + 0.4
    for m in range(lo + 1, hi) {
      content((X(m), ya - 0.2), text(size: 15pt, fill: grey)[$#m$])
    }
    content((X(hi) + 0.2, ya - 0.2), text(size: 16pt)[$m$], anchor: "west")
  })
  grid(
    columns: (auto, 1fr),
    column-gutter: 20pt,
    align: horizon,
    code, align(right, chain),
  )
}

#talk-slide(
  14,
  [The end-to-end soundness theorem],
  80,
  section: [Proof],
  [
    #set text(size: 22pt)
    #align(center)[
      $
        underbrace(("main", s_0, []) ->_p^* (r, s, F), "a finite source run")
        quad ==> quad
        underbrace(exists v. med (r, s, F) ⊳ v, "observed at a node")
      $
      #v(2pt)
      $
        and quad forall v. med (r, s, F) ⊳ v ==>
        underbrace(s in #text(fill: vb.cong)[$cal(C)(v)$], "collected")
        and underbrace(s in #text(fill: blue)[$cal(R)_"res" (v)$], "described by the report")
        and underbrace(s in #text(fill: green)[$cal(V)_"res" (v)$], "satisfies the verdicts")
      $
    ]
    #v(10pt)
    #align(center, block(inset: (x: 16pt, y: 10pt), radius: 10pt, fill: marker.lighten(40%))[
      $
        underbrace(cal(S)(v), #sem("pstep") "runs")
        subset.eq #text(fill: vb.cong)[$cal(C)(v)$] = scripts(union.big)_c cal(A)(v, c)
        subset.eq #text(fill: blue)[$cal(R)_"res" (v)$]
        subset.eq #text(fill: green)[$cal(V)_"res" (v)$]
      $
    ])
    #v(1fr)
    // The statement on a concrete program, after the thesis's figure of the chain.
    #align(center, scale(82%, reflow: true, chain-example))
    #v(1fr)
  ],
  sources: [#isathm("run_voblint_source_sound"); the four links: #isathm("source_reaches_node_collect"), #isathm("node_collect_eq_Union_activation_of_has_context"), #isathm("run_voblint_covers"), #isathm("analysis_report_verdicts_sound")],
  notes: [
    Chaining the links gives the end-to-end theorem about run_voblint, the
    function the command line and the browser call. Take any finite run of
    the source program from a start store. Then the run is observed at some
    node, and at every node it is observed at, its store is collected, is
    described by the report, and satisfies every definite verdict. The run
    may be a prefix of a non-terminating one. This holds whenever
    run_voblint returns a report, for every start store with globals 0. If
    the solver does not finish there is no report and nothing is claimed:
    partial correctness. Below, the same statement on a concrete program:
    the stores real runs reach lie inside the collected stores, those inside
    what the report describes, and there every definite verdict holds. Each
    step may add stores, which costs precision, but never loses one.
  ],
)






// ================================================================== Demo



// ============================================================ Conclusion

#let alignment = json("/shared/generated/goblint-alignment.json").rows
#let count(status) = alignment.filter(r => r.status == status).len()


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
  15,
  [Goblint's architecture, #b(green)[proved in Isabelle]],
  35,
  section: [Conclusion],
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
      star((td + 1.65, -1.9 - 0.95), 0.5)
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
  16,
  [The formalization #b(green)[at a glance]],
  20,
  section: [Proof],
  {
    align(center, grid(
      columns: (auto, auto),
      column-gutter: 48pt,
      align: horizon,
      link(site("proof-map.html?view=treemap"), block(
        radius: 10pt,
        clip: true,
        stroke: 1.5pt + pale,
        image(
          "/assets/proof-map-treemap.png",
          height: 480pt,
        ),
      )),
      {
        set text(size: 24pt)
        let fig(n, what) = block(below: 18pt)[#text(
            size: 40pt,
            weight: "bold",
            fill: green,
            n,
          )\ #what]
        fig(stat("isabelle.lines"), [lines of Isabelle])
        fig(stat("isabelle.theories"), [theory files])
        fig(stat("isabelle.kinds.statements.lemma"), [lemmas])
        v(6pt)
        // Goblint's src/ without vendored code at goblint/analyzer 17d08e4, as on the Goblint slide.
        text(size: 20pt, fill: rgb("#444"))[for scale: Goblint has \ ≈ 82,000 lines of OCaml]
      },
    ))
  },
  sources: [Captured from the project site's interactive proof map (treemap view) · counts without the vendored TD solver],
  notes: [
    For time reasons I will not walk through the proof. This is its size: every
    mark is a definition or a lemma in Isabelle, grouped by session. The
    block at the top left is the reused TD solver; everything else was
    written for this thesis. The red star at the bottom is the end-to-end
    theorem. I am happy to go into any part of it in the questions.
  ],
)

#talk-slide(
  17,
  [The executable analyzer #b(blue)[and its proof]],
  40,
  section: [Proof],
  [
    #align(center, cetz.canvas(length: 1cm, {
      import cetz.draw: *
      let ice = rgb("#7A9AA3")
      // The water starts closer on the left, where no label sits, so the
      // iceberg and its labels are centred together.
      rect((-9, -9.4), (17, 0), fill: rgb("#C9D8DD"), stroke: none)
      line((-9, 0), (17, 0), stroke: 2pt + ice)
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
        )[#stat("isabelle.theories") theories · #stat("isabelle.proofs") lemmas \ #stat("isabelle.defs") definitions]]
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
  18,
  [Interactive: #b(blue)[try it in the browser]],
  40,
  section: [Demo],
  {
    let chip(label, url) = link(url, box(
      inset: (x: 10pt, y: 6pt),
      radius: 8pt,
      fill: white,
      stroke: 1.5pt + blue,
      text(size: 17pt, fill: blue)[#label ↗],
    ))
    let group(what, links) = block(below: 30pt, stack(
      spacing: 10pt,
      text(size: 21pt, weight: "bold", what),
      links.map(((label, url)) => chip(label, url)).join(h(8pt)),
    ))
    grid(
      columns: (560pt, 1fr),
      column-gutter: 40pt,
      align: horizon,
      image(pg("clamp.png"), width: 100%),
      {
        group([All four verdicts], (([clamp], claim-playground-link("intro-answers")),))
        group([Calling contexts], (
          ([none], claim-playground-link("ctx-demo-none")),
          ([call string 1], claim-playground-link("ctx-demo-k1")),
          ([call string 2], claim-playground-link("ctx-demo-k2")),
          ([entry state], claim-playground-link("ctx-demo-entry")),
        ))
        group([Mixed flow sensitivity: globals], (
          ([flow-sensitive], claim-playground-link("mixed-flow-sign")),
          ([flow-insensitive], claim-playground-link("mixed-flow-sign-shared", graph: "analysis")),
        ))
        group([The remainder bug], (
          ([congruence], claim-playground-link("goblint-1161-congruence")),
          ([Int], claim-playground-link("goblint-1161-int")),
        ))
      },
    )
  },
  sources: [Playground run of the regression test 48-clamp_every_answer (thesis fig:intro-answers)],
  notes: [
    From the user's side, Voblint answers each check with one of four
    verdicts. PROVED holds whenever a run reaches the check. REFUTED fails
    whenever one does, but is no counterexample. DEAD means no run reaches
    the check, and UNKNOWN that the analysis cannot decide. Only DEAD says
    anything about reachability. Live demo, click the links. 1. Clamp shows
    all four verdicts. 2. Contexts: the scale/wrap program under none, call
    string 1, call string 2, entry state; watch the graph grow a box per
    context and a == 2 flip to PROVED. 3. Mixed flow sensitivity: the same
    program with globals carried in each point's state, then on one shared,
    flow-insensitive unknown per global; 0 < y is proved only in the first.
    4. The remainder bug: congruence says UNKNOWN, Int refutes the wrong
    check. Say it: this is not a mock-up, it is code generated from
    run_voblint, so every PROVED on screen is covered by the theorem, for
    every one of the 1,890 configurations.
  ],
)

// The closing page, in the style of the title page.
#page(fill: night, margin: 0pt)[
  #metadata((
    id: 19,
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
  [#b(amber)[Tests] and #b(blue)[sound analyses]],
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
  [Machine-checked proofs #b(blue)[in practice]],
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
  116,
  [Abstract interpretation over #b(blue)[sets of states]],
  0,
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
