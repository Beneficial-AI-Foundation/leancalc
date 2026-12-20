Files written by LeanCalc 0.7.2, kept unchanged so that the tests can check that newer
versions still open them. version3-100-rows.lcalc is SRC/examples/Advanced-workbook.lcalc
and version4-100-rows.lcalc is SRC/examples/Pivot-gallery.lcalc as released in 0.7.2
(both have sheets of 100 rows). Versions 1 and 2 are SRC/examples/Getting-started.lcalc
and SRC/examples/Phase2-workbook.lcalc, which the tests do not rewrite.

To make the two files again: build LeanCalc 0.7.2 (commit 88f5ee6), run
`LeanCalc --ods-test` and `LeanCalc --features-test` from the repository root, and
copy SRC/examples/Advanced-workbook.lcalc and SRC/examples/Pivot-gallery.lcalc. Made
this way on 20 December 2026, both are byte-for-byte the same as the files here.
