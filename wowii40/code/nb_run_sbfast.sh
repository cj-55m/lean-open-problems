#!/bin/sh
# R3b: existential Theorem-SB check: full n=12 domain (1,214,810 graphs), all connected n=10 (40 geng shards), H2 n=18 family
cd <repo>/pipeline/attempts/wowii40/code
split -n l/20 -d cx2_dom_n12.g6 nb_out/sbf/dom12_
ls nb_out/sbf/dom12_?? | xargs -P 20 -I{} sh -c "nice ./nb_sbfast 64 < {} > {}.out; echo done >> {}.out"
seq 0 39 | xargs -P 40 -I{} sh -c "./geng -cq 10 {}/40 | nice ./nb_sbfast 64 > nb_out/sbf/n10_{}.out; echo done >> nb_out/sbf/n10_{}.out"
nice ./nb_sbfast 256 < cx2_h2_n18_family.g6 > nb_out/sbf/h2_18.out; echo done >> nb_out/sbf/h2_18.out
