# Partial-results handoff from the Betelgeuse swarm

This handoff records what can be reused from four ongoing tracks. The scoped finite checks and the remaining proof obligations are kept together. The original research used Codex. The notebooks, raw chat logs and cloud-specific paths are omitted.

| Track | Archived result | Outstanding research |
| --- | --- | --- |
| WOWII #40 | The rooted representative-pair theorem for interval and circular-interval families, and its graph application, are in [personal PR #2](https://github.com/cj-55m/lean-open-problems/pull/2). Later review isolates a shortage-at-most-five case where rooted selections can be made at both ends of a common retained edge. | Reproduce the full profile enumeration for the shortage-five extension; connect a scoped theorem to the exact upstream statement. General WOWII #40 remains open. [Upstream problem](https://lefttosolve.com/p/WrittenOnTheWallII.GraphConjecture40.conjecture40). |
| Square-lattice site percolation | Candidate bounds 0.560235 and 0.6244246489202974220. This handoff rechecks one upper-bound passage polynomial and one exact positive lower-bound margin. | Establish coverage of the entire exterior wiring enumeration and independently reproduce the lower-bound induction over all reachable exploration histories. The attached finite checks alone do not prove the candidate interval. [Earlier public bounds](https://hexagonmath.org/2611.01212v1). |
| Packing colourings of a width-nine strip | The swarm reports an internal range of 11–13 colours and exclusion of ordinary period 12. The wraparound distance is the usual cylindrical distance. A label i in period p requires p > i even when its only occurrence in a period is repeated by translation. | Recover the latest published numerical bounds with their precolouring hypotheses, and make the period exclusion self-contained. A single period exclusion does not decide unrestricted colourability. |
| Harmonic-chain thermal transport | The included exact covariance solver reproduces finite stationary currents, including 9/34 for three masses and 34/151 for four masses at unit rates with bath temperatures 2 and 1. The follow-up isolates a fixed acoustic summand in the comparison with the limiting boundary operator. | Control the sum uniformly, including its sign cancellations. Establish the proposed full boundary coefficient and the remaining stationary covariance fluctuation limit. The finite covariance check does not test either limit. [Reference chain](https://arxiv.org/html/2505.06952v8). |

## Reproduce the finite examples

Use Python 3.10 or later and run from this directory:

~~~sh
python3 percolation_finite_checks.py
python3 stationary_covariance.py --max-atoms 7
~~~

The first script enumerates all 65,536 masks of a 4-by-4 tile and checks a rational inequality. The second solves the stationary covariance equations with rational coefficients and checks the two-end and bond current identities. The exact checks passed locally before this snapshot was prepared.
