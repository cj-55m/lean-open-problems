#!/bin/sh
# R3b: Theorem-SB inequality for EVERY minimum OCT O and every colouring (<=64 per O): full n=12 domain + H2 n=18 family
cd <repo>/pipeline/attempts/wowii40/code
ls nb_out/sbf/dom12_?? | xargs -P 20 -I{} sh -c "nice ./nb_sball 64 1 < {} > nb_out/sball/\$(basename {}).out; echo done >> nb_out/sball/\$(basename {}).out"
nice ./nb_sball 256 1 < cx2_h2_n18_family.g6 > nb_out/sball/h2_18.out; echo done >> nb_out/sball/h2_18.out
