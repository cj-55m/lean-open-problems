#!/bin/bash
# peel-critical enumeration driver
cd <repo>/pipeline/attempts/wowii40/code
O=peel_out
./geng -Cq 9 2>/dev/null | ./peel_tool c > $O/crit_all_n9.txt 2> $O/crit_all_n9.err &
for r in $(seq 0 39); do ./geng -Cq 10 $r/40 2>/dev/null | ./peel_tool c > $O/crit_all_n10_$r.txt 2> $O/crit_all_n10_$r.err & done
for n in 4 5 6 7 8 9 10 11 12; do for a in $(seq 2 $((n/2))); do b=$((n-a)); ./genbg -cq -d2 $a $b 2>/dev/null | ./peel_tool c > $O/crit_bip_${a}_${b}.txt 2> $O/crit_bip_${a}_${b}.err & done; done
for a in 2 3 4 5 6; do b=$((13-a)); for r in $(seq 0 7); do ./genbg -cq -d2 $a $b $r/8 2>/dev/null | ./peel_tool c > $O/crit_bip_${a}_${b}_$r.txt 2> $O/crit_bip_${a}_${b}_$r.err & done; done
wait
touch $O/CRIT_DONE
