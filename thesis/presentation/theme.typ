// Visual language of the talk: 16:9 pages on a light ground, a thin dark
// brand bar, one bold claim per slide with its key words coloured, and
// figures instead of bullet text.
#import "@preview/cetz:0.5.2"
#import "../lib/theme.typ": vb
#import "@preview/codly:1.3.0": codly, codly-init

#let ink = rgb("#111111")
#let paper = rgb("#F4F5F5")
#let night = rgb("#0F1E25")
#let blue = vb.accent
#let red = vb.unproved
#let green = vb.proved
#let amber = vb.trusted
#let marker = rgb("#FFF200")
#let grey = rgb("#8C969B")
#let pale = rgb("#E3E6E7")

#let width = 1280pt
#let height = 720pt
#let margin = (x: 64pt, y: 48pt)

#let deck(body) = {
  set document(
    title: [Voblint: Towards a Verified Goblint-Style Analysis Pipeline in Isabelle/HOL],
    author: (
      "Manuel Lerchner",
    ),
  )
  set page(width: width, height: height, margin: margin, fill: paper)
  // Arrows, crosses and check marks Roboto lacks come from DejaVu Sans Mono.
  set text(font: ("Roboto", "DejaVu Sans Mono"), size: 28pt, fill: ink)
  set par(leading: 0.55em)
  show raw: set text(font: "Isabelle DejaVu Sans Mono", size: 0.9em)
  show math.equation: set text(font: "Latin Modern Math")
  // VIMP listings use the thesis's codly frame, highlighted as C, with a
  // playground link in the language tag.
  show: codly-init.with()
  codly(
    zebra-fill: none,
    fill: rgb("#EAEFEF"),
    stroke: 1pt + pale,
    radius: 10pt,
    display-icon: false,
    number-format: n => text(fill: grey, size: 0.75em, str(n)),
    lang-format: (lang, icon, color) => box(
      radius: 4pt,
      fill: color.lighten(80%),
      stroke: 0.8pt + color,
      inset: (x: 0.4em, y: 0.15em),
      text(size: 0.7em, fill: color.darken(20%), lang),
    ),
  )
  body
}

// Coloured, bold key word inside a claim.
#let b(c, body) = text(fill: c, weight: "bold", body)
#let small(body) = text(size: 18pt, fill: grey, body)

#let brand-bar(section) = place(top + left, dx: -margin.x, dy: -margin.y, block(
  width: width,
  height: 56pt,
  fill: night,
  inset: (x: 28pt),
  align(horizon, grid(
    columns: (auto, auto, 1fr),
    column-gutter: 12pt,
    align: horizon,
    image("assets/voblint.png", height: 36pt),
    text(fill: white, size: 22pt)[Voblint],
    align(right, text(fill: grey, size: 18pt, section)),
  )),
))

// The number of main-talk slides, for the "n / total" page label.
#let main-slides() = context calc.max(
  ..query(<talk-slide>).map(m => m.value.id).filter(i => i < 100),
)

// One logical slide: its timing and notes feed build.py; `steps` repeats the
// page for a build, passing the step number (1-based) to `body`.
#let talk-slide(
  id,
  title,
  seconds,
  body,
  section: none,
  notes: [],
  // Where the slide's claims come from; recorded here, not printed.
  sources: none,
  steps: 1,
) = {
  for step in range(1, steps + 1) {
    page[
      #if step == 1 [
        #metadata((id: id, title: title, seconds: seconds, notes: notes)) <talk-slide>
      ]
      #brand-bar(section)
      #v(40pt)
      #let heading = text(size: 44pt, weight: "bold", title)
      // A title is one line; the build fails on one that would wrap.
      #context assert(
        measure(heading).width <= width - 2 * margin.x,
        message: "slide " + str(id) + ": the title wraps onto a second line",
      )
      #block(below: 24pt, heading)
      // Centre the body below the title. A build must keep its height fixed
      // across steps (hide what is not shown yet), or its figure would move.
      #v(1fr)
      #if type(body) == function { body(step) } else { body }
      #v(1fr)
      #place(bottom + right, small(if id < 100 { [#id / #main-slides()] } else {
        "B" + str(id - 100)
      }))
    ]
  }
}

// A part's opening page: every part of the talk, the current one highlighted. It
// carries no talk-slide metadata, so it adds neither a page number nor time.
// `parts` holds (title, section label) pairs.
#let part-slide(parts, current) = page[
  #brand-bar(parts.at(current).at(1))
  #v(1fr)
  #pad(left: 80pt, grid(
    columns: (60pt, auto),
    row-gutter: 22pt,
    align: (right + horizon, left + horizon),
    column-gutter: 20pt,
    ..parts
      .enumerate()
      .map(((i, (title, _))) => {
        let here = i == current
        let c = if here { blue } else { grey }
        let size = if here { 40pt } else { 26pt }
        (
          text(size: size, fill: c, weight: "bold", str(i + 1)),
          text(
            size: size,
            fill: if here { ink } else { grey },
            weight: if here { "bold" } else { "regular" },
            title,
          ),
        )
      })
      .flatten(),
  ))
  #v(1fr)
]

// Content of a later build step: laid out from the first step on, so the
// centred slide keeps its height, and drawn once the step is reached.
#let reveal(shown, body) = if shown { body } else { hide(body) }

// A slide whose only content is one sentence.
#let statement-slide(id, seconds, kicker, body, notes: []) = page[
  #metadata((id: id, title: kicker, seconds: seconds, notes: notes)) <talk-slide>
  #align(horizon)[
    #text(size: 22pt, style: "italic", weight: "bold", kicker)
    #v(24pt)
    #text(size: 52pt, weight: "bold", body)
  ]
]

// Crop a region, in source pixels, out of a raster image of size (iw, ih).
#let crop(path, iw, ih, x, y, w, h, width: auto, height: auto) = {
  let scale = if width != auto { width / w } else { height / h }
  block(width: w * scale, height: h * scale, clip: true, radius: 10pt, place(
    top + left,
    dx: -x * scale,
    dy: -y * scale,
    image(path, width: iw * scale, height: ih * scale),
  ))
}

#let card(body, c, w: 300pt, h: 170pt) = box(
  width: w,
  height: h,
  radius: 12pt,
  fill: white,
  stroke: 2pt + c,
  inset: 18pt,
  align(center + horizon, text(size: 26pt, weight: "bold", body)),
)

#let link-mark(mark, c, label) = box(width: 130pt, align(center + horizon)[
  #text(size: 60pt, fill: c, weight: "bold", mark)\
  #text(size: 18pt, fill: c, label)
])

// The claim → statement → proof picture of slide 6.
#let checked-chain(meaning, statement, proof) = align(center, grid(
  columns: 5,
  align: horizon,
  card(meaning, grey),
  link-mark([?], red, [humans review]),
  card(statement, grey),
  link-mark([✓], green, [kernel checks]),
  card(proof, grey),
))

#let checklist(items, step, colours: none) = for (i, name) in items.enumerate() {
  let done = i < step
  let now = i + 1 == step
  let c = if colours == none { ink } else { colours.at(i) }
  block(
    below: 10pt,
    inset: (x: 10pt, y: 8pt),
    fill: if now { marker } else if done { pale } else { none },
    text(
      size: 32pt,
      fill: if done { c } else { grey.lighten(30%) },
      weight: if now { "bold" } else { "regular" },
    )[#if done [✓] else [#h(0.9em)] #h(6pt) #name],
  )
}
