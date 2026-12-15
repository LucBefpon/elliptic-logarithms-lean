#import "common.typ": *
#pagebreak(weak: true)
= References <refs>

#text(size: 9.5pt)[The linked titles identify the editions consulted. The dates of recent preprints refer to those versions. A Hexagon identifier is local to that archive. Jarvis is described by Sulmone as an AI system. Software credits here supplement the licenses in the source package.]

#v(0.3em)
#for (i, item) in works.enumerate() {
  let (key, authors, title, venue, url) = item
  [#block(above: 0.52em, below: 0.52em, breakable: false, width: 100%)[
    #set text(size: 9.6pt)
    #set par(justify: false, leading: 0.5em)
    #grid(columns: (2.2em, 1fr), column-gutter: 0.65em,
      align(right)[\[#(i+1)\]],
      [#authors. #link(url)[#emph(title)]. #venue])
  ]#label("ref-" + key)]
}
