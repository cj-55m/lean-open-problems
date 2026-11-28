#!/bin/bash
cd <repo>/pipeline/attempts/wowii40/code
O=peel_out
./peel_tool s < h1dom_n14.g6 > $O/star_h1_14.txt 2> $O/star_h1_14.err &
printf 'Q?ABAaoq??????@?_AO_WAB??@w\nQ?ABAaoq?????????_W?eCB?GK?\n' | ./peel_tool s > $O/star_ex18.txt 2> $O/star_ex18.err &
split -n l/8 -d h1dom_n16_grown.g6 $O/d16_
split -n l/16 -d h1dom_n18_grown_from_sttight.g6 $O/d18_
for f in $O/d16_* $O/d18_*; do ./peel_tool s < $f > $f.out 2> $f.err & done
wait
touch $O/DOM_DONE
