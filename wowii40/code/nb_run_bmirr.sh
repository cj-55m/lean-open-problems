#!/bin/sh
# R3b: BM- via the reduction lemma (nb_BMred): only IRREDUCIBLE pairs of 2-connected bipartite graphs need checking.
cd <repo>/pipeline/attempts/wowii40/code
for k in 4 5 6 7 8 9 10 11; do ./geng -Cbq $k | ./nb_bmirr > nb_out/irr/n$k.out; echo done >> nb_out/irr/n$k.out; done
seq 0 99 | xargs -P 60 -I{} sh -c "./geng -Cbq 12 {}/100 | nice ./nb_bmirr > nb_out/irr/n12_{}.out; echo done >> nb_out/irr/n12_{}.out"
seq 0 1999 | xargs -P 60 -I{} sh -c "./geng -Cbq 13 {}/2000 | nice ./nb_bmirr > nb_out/irr/n13_{}.out; echo done >> nb_out/irr/n13_{}.out"
