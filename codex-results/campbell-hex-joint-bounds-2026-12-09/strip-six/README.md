# The height-six Hex strip

On the empty infinite six-row strip, Blue plays first without swap and aims to join the top and bottom rows. For a cap L on crossing cells and a deadline K on all Blue placements, the Pareto-optimal guarantees are (7, 9) and (8, 8). The smallest fixed rectangle supporting (7, 9) has ten columns.

[strip-six.tex](strip-six.tex) describes the residual-target game and the reduction accounting for distant moves. [strip-six.pdf](strip-six.pdf) is the compiled research companion to the previously archived Campbell paper draft.

Run the certificate checks with compilers supporting the unsigned 128-bit integer type:

~~~sh
sh replay.sh
~~~

The replays verify the ten-column win against the 59 on-board initial Red replies and an exterior reply, the nine-column defense for all 27 opening classes and 1,404 second Blue moves, the cap-seven defense through eight placements on the full strip using 27,699 representative third Blue moves, and the ordinary eight-placement upper bound. The permanent cap-six obstruction is the published theorem of Stromquist. The analytic localization of the finite checks is described in the companion. The new computations were replayed on macOS, and the height-six result has no Lean certificate in this bundle.

This is an AI-assisted research artifact for review, with author information pending on the paper draft.
