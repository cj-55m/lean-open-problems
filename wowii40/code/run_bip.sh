#!/bin/bash
# exhaustive connected bipartite min-degree>=2 graphs on n vertices
n=$1; J=$2
for i in $(seq 0 $((J-1))); do ( <scratch>/cx/nautysrc/nauty2_8_9/geng -cbd2q $n $i/$J | ./cx_check 0 1 99 > runb/out_${n}_$i.txt 2> runb/hist_${n}_$i.txt ) & done; wait; echo done > runb/DONE_$n
