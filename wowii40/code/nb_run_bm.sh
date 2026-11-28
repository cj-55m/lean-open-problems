#!/bin/sh
# R3 nonbipartite-KB-bridge: exhaustive BM for all connected bipartite graphs n = 12 (110 shards), n = 13 (440 shards)
cd <repo>/pipeline/attempts/wowii40/code
seq 0 109 | xargs -P 70 -I{} sh -c "./geng -cbq 12 {}/110 | ./nb_bm > nb_out/bm12_{}.out; echo done >> nb_out/bm12_{}.out"
seq 0 439 | xargs -P 70 -I{} sh -c "./geng -cbq 13 {}/440 | ./nb_bm > nb_out/bm13_{}.out; echo done >> nb_out/bm13_{}.out"
