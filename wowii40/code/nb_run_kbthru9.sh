#!/bin/sh
cd <repo>/pipeline/attempts/wowii40/code
seq 0 59 | xargs -P 60 -I{} sh -c "./geng -cq 9 {}/60 | ./nb_kbthru 1 8 0 > nb_out/kbthru9_{}.out; echo done >> nb_out/kbthru9_{}.out"
