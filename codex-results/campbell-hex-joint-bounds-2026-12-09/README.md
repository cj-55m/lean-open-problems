# Campbell Hex joint-bounds research draft

The revised 19-page [manuscript](joint-bounds-review.pdf) combines the earlier six-by-six and height-five results with a new six-row section. The first two settings reuse the Lean-checked proof archive in [PR #1](https://github.com/cj-55m/lean-open-problems/pull/1). On the six-row strip the minimal pairs are (7 crossing cells, 9 Blue placements) and (8 cells, 8 placements). Ten columns are necessary and sufficient for the first pair on a fixed rectangle.

The [six-row companion](strip-six/README.md) records the analytic reduction for distant moves and the finite checks. Running `sh strip-six/replay.sh` from this directory compiles the two checkers and reproduces the upper and lower certificates. We replayed both checkers independently of the archived swarm shell and reviewed the generated PDFs. The height-six checks are computational. The original six-by-six and height-five Lean archive is linked above.

This AI-assisted version is a research review draft. The author line is pending. Seven-by-seven and eight-by-eight open-board exact values are outside this result.
