#!/bin/sh
# R3: exhaustive BM-minus, all connected bipartite graphs n = 11 (30 shards) and n = 12 (240 shards), ALL matchings
cd <repo>/pipeline/attempts/wowii40/code
seq 0 29 | xargs -P 30 -I{} sh -c "./geng -cbq 11 {}/30 | ./nb_bmm 0 > nb_out/bmm11_{}.out; echo done >> nb_out/bmm11_{}.out"
seq 0 239 | xargs -P 80 -I{} sh -c "./geng -cbq 12 {}/240 | ./nb_bmm 0 > nb_out/bmm12_{}.out; echo done >> nb_out/bmm12_{}.out"
