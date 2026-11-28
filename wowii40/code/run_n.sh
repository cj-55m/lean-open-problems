#!/bin/bash
# usage: run_n.sh n jobs T   (exhaustive over connected graphs via geng res/mod splitting)
n=$1; J=$2; T=$3
for i in $(seq 0 $((J-1))); do ( <scratch>/cx/nautysrc/nauty2_8_9/geng -cq $n $i/$J | ./cx_check $T 1 99 > run$n/out_$i.txt 2> run$n/hist_$i.txt ) & done; wait; echo done > run$n/DONE
