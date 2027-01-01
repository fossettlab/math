# Starting a study

Copy [the note](mathematical-note.tex) or [the paper](research-paper.tex)
and [the style](fossett.sty) into a new directory under `preprints/`.
Name the main file `paper.tex`. Keep the local copy of the style so that
future design changes cannot alter earlier releases. The byline and PDF
author are both **Fossett Laboratory**. Use a short running title.

Build with `tectonic paper.tex`. Include the PDF, source, citation.bib,
METHODS.md, proof scope, and reproducible checks with the study.
Add links in [the catalogue](../CONTENTS.md), a [history entry](../HISTORY.md)
and a CI matrix entry. Give new Lean studies their own library and document
the entry points in [the proof index](../lean/README.md).
