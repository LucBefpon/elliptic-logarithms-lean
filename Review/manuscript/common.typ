// Shared article definitions. This file has no external resources.
#let article(body) = {
  set page(paper: "a4", margin: (left: 28mm, right: 28mm, top: 24mm, bottom: 24mm),
    numbering: "1", number-align: center + bottom,
    header: context {
      if counter(page).get().first() > 1 {
        set text(size: 8.4pt, fill: rgb("#435365"))
        smallcaps[Deterministic elliptic logarithms]
        h(1fr)
        [Research preprint]
        v(3pt)
        line(length: 100%, stroke: 0.4pt + rgb("#a9b4bd"))
      }
    })
  set text(font: "Libertinus Serif", size: 10.8pt, lang: "en")
  set par(justify: true, leading: 0.67em, spacing: 0.78em)
  set heading(numbering: "1.1")
  show heading.where(level: 1): it => block(above: 1.55em, below: 0.88em, sticky: true)[
    #set text(size: 15.5pt, weight: "bold", fill: rgb("#172f46"))
    #if it.numbering != none [#context counter(heading).display()#h(0.35em)]#it.body
  ]
  show heading.where(level: 2): it => block(above: 1.15em, below: 0.58em, sticky: true)[
    #set text(size: 12.2pt, weight: "bold")
    #if it.numbering != none [#context counter(heading).display()#h(0.3em)]#it.body
  ]
  show <grp-order-support>: set math.equation(numbering: "(1)")
  show <grp-log-support>: set math.equation(numbering: "(1)")
  show <grp-agreement>: set math.equation(numbering: "(1)")
  show <geo-room>: set math.equation(numbering: "(1)")
  show <clear-target>: set math.equation(numbering: "(1)")
  show <recover-request>: set math.equation(numbering: "(1)")
  show <laurent-sum>: set math.equation(numbering: "(1)")
  show <laurent-polynomial>: set math.equation(numbering: "(1)")
  show <laurent-label>: set math.equation(numbering: "(1)")
  show <laurent-accuracy>: set math.equation(numbering: "(1)")
  show <grid-l1>: set math.equation(numbering: "(1)")
  show <grid-omission>: set math.equation(numbering: "(1)")
  show <grid-delta>: set math.equation(numbering: "(1)")
  show <grid-refine>: set math.equation(numbering: "(1)")
  show <grid-form>: set math.equation(numbering: "(1)")
  show <grid-complete>: set math.equation(numbering: "(1)")
  show <num-accuracy>: set math.equation(numbering: "(1)")
  show <num-budget-form>: set math.equation(numbering: "(1)")
  show <mach-sweep>: set math.equation(numbering: "(1)")
  show <corr-telescope>: set math.equation(numbering: "(1)")
  show <marker-rec>: set math.equation(numbering: "(1)")
  show raw: set text(size: 8.8pt)
  show link: set text(fill: rgb("#1b557c"))
  body
}
#let stmt(kind, name, body) = block(above: 0.95em, below: 0.65em, breakable: true)[
  #counter("statement").step()#strong[#kind #context counter("statement").display()#if name != none [ (#name)].] #body
]
#let theorem(name, body) = stmt("Theorem", name, body)
#let lemma(name, body) = stmt("Lemma", name, body)
#let prop(name, body) = stmt("Proposition", name, body)
#let corollary(name, body) = stmt("Corollary", name, body)
#let proof(body) = block(above: 0.4em, below: 0.9em, breakable: true)[
  #emph[Proof.] #body#h(1fr)#box[$square.stroked$]
]
#let works = csv("references.tsv", delimiter: "\t")
#let ref-keys = works.map(row => row.first())
#let prior(key, loc: none) = {
  let i = ref-keys.position(k => k == key)
  assert(i != none, message: "Missing reference " + key)
  link(label("ref-" + key))[\[#(i+1)#if loc != none [, #loc]\]]
}
