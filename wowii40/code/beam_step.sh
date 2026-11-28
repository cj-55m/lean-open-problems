#!/bin/bash
# beam_step.sh n T J : extend beam/L$n.g6 by one vertex, keep domain children with slack<=T -> beam/C$((n+1)).txt
n=$1; T=$2; J=${3:-16}; m=$((n+1))
rm -f beam/part_${n}_*; split -n l/$J beam/L$n.g6 beam/part_${n}_
for x in beam/part_${n}_??; do ./cx_extend $T < $x > $x.out & done; wait
cat beam/part_${n}_*.out > beam/C$m.txt; rm -f beam/part_${n}_*
