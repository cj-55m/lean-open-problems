# A support-constrained extremum for four-uniform matchings

Let F be a four-uniform family on 25 vertices with matching number at most five and support of size at least 24. The maximum size is 7,945. The equality family consists of all quadruples of a fixed 22-set C and all triples of C through a fixed vertex extended by exactly one of the three outside vertices. Equality is unique up to relabelling.

[PROOF.md](replay/PROOF.md) gives the reduction to shifted families, the logic of the finite refutations, the support-preservation argument, and the inverse-shift argument. From this directory run:

~~~sh
python3 replay/replay.py
~~~

The replay requires Python 3, a C compiler available as cc, and an ordinary temporary directory. The fixed seed generates candidate partition constraints. The program checks each partition, uses only verified rows in the refutation, and fails if a branch reaches the search limit or survives the supplied constraints. The three finite searches close after 6, 8,224 and 9,764 visits. The final integer scan checks 237,999 admissible points for support preservation.

The archived computation was ported from Linux-specific in-memory linking to normal temporary-directory compilation. The port reproduced all three search counts and the integer test on macOS. This is a computer-assisted research artifact with AI assistance. Its scope is the support-constrained case above. The general Erdős matching problem and the 26-vertex refinement are outside the theorem. No Lean certificate is included.
