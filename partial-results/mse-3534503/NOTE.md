# mse-3534503: partial results

**Problem (lefttosolve.com id `mse-3534503`).** For k >= 1, sigma((2k+1)^2) divides no power of (2k+1)^2.

**Status (2026-11-28): not solved.** Proved: prime-power case n = p^(2a) and a coprime case, plus a prime-witness reformulation. Open: general case.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_mse-3534503_split__h_mse3534503_split_partial.lean` | `main_iff_witness`: The conjecture is equivalent to the prime-witness form. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_mse-3534503_prove`

OPEN

- **Reformulation:** with N = 2k+1 = ∏ p^{a_p}, the statement says σ(N²) = ∏ σ(p^{2a_p}) always has a prime factor not dividing N. A counterexample is exactly a finite set S of odd primes with exponents a_p ≥ 1 such that every prime factor of (p^{2a_p+1}−1)/(p−1) lies in S, for every p in S.
- **Counterexample search:** a fixpoint elimination over all odd primes below B with exponents a ≤ A found no closed set, for (B, A) = (2000, 30) and (20000, 12). This is not a vacuous-truth or formalization bug; the statement looks true as far as tested.
- **What blocked a proof:** the only local constraint I could extract is that a prime q dividing σ(p^{2a}) has ord_q(p) = d dividing 2a+1, so either d = 1 (then q | 2a+1 and p ≡ 1 mod q) or q ≡ 1 mod 2d. That gives no descent: edges p → q go both up and down in size (13 → 3, 61; 61 → 3, 13, 97; 3 → 11 via σ(3⁴) = 11²), so neither the largest nor the smallest prime of S yields a contradiction. Size and parity arguments also give nothing, since σ(p^{2a}) is odd.
- **Assessment:** ruling out such closed prime sets appears to need control of the prime factors of the cyclotomic values Φ_d(p) well beyond Mathlib, so I judge it genuinely open, consistent with the scouts.

Files are in <repo>/pipeline/attempts/swarm200/h_mse-3534503_prove/:
- search.py

### Job `h_mse-3534503_refute`

OPEN

No counterexample found and no formalization bug: `main` as formalized is a faithful statement of the MSE conjecture, which remains open.

**Audit of the statement** (`<repo>/oma/statements/mse-3534503.lean`):
- `σ 1 ((2k+1)^2)` is the true divisor sum and the argument is never 0, so there is no junk value.
- `1 ≤ k` gives n ≥ 9, so σ(n) > 1 and the `m = 0` case is true rather than vacuous.
- There is no Nat subtraction, `sInf` or `tsum`, and the quantifier order is correct.
- Because `m` is unrestricted, the statement is equivalent to: for odd s ≥ 3, some prime divides σ(s²) but not s.

**Refutation attempts** (both negative):
- **Exhaustive search:** no odd s with 3 ≤ s ≤ 3·10^7 has rad(σ(s²)) dividing s (`srch_refute.c`).
- **Closed prime-set search:** a counterexample needs a finite set S of odd primes with exponents a_p such that every prime of σ(p^(2a_p)) lies in S. A depth-first search from each seed prime below 200, with a_p ≤ 4, |S| ≤ 14 and all primes ≤ 10^7, found no such set (`dfs_refute.py`, 373,734 nodes).

Disproving it needs such a closed set, and proving it needs control of the prime factors of σ(p^(2a)) for all p, which is beyond Mathlib. Nothing was submitted.

Files are in `<repo>/pipeline/attempts/swarm200/h_mse-3534503_refute/`:
- `srch_refute.c`
- `dfs_refute.py`

### Job `h_mse-3534503_split`

PARTIAL prime-power case (2k+1 = p^a) and the coprime case are proved in Lean, along with the equivalence to a prime-witness form; the general statement remains open and nothing was submitted.

**Statement check.** `main` says: for odd n = 2k+1 > 1, σ(n²) divides no power of n². The formalization is faithful — hypotheses are not contradictory and it is not vacuous. A brute-force search over all odd n < 3,000,000 found no counterexample.

**Proved in Lean** (compiles with 0 errors and 0 sorry under `oma_lean_check.sh`; not run through `oma_check.sh`, since it is not a proof of `main`):
- `of_prime_witness`: a prime q with q ∣ σ(n²) and q ∤ n gives ¬ σ(n²) ∣ (n²)^m for every m.
- `prime_witness_of`: the converse for n ≠ 0, so the exponent m is irrelevant.
- `main_iff_witness`: `main` ⇔ for every k ≥ 1 there is a prime q ∣ σ((2k+1)²) with q ∤ 2k+1.
- `of_coprime`: if n > 1 and gcd(σ(n²), n) = 1, the conclusion holds for n.
- `sigma_prime_pow_coprime`: σ(p^i) ≡ 1 (mod p), so it is coprime to p.
- `prime_pow_case`: the exact `main` conclusion whenever 2k+1 = p^a with p prime and a ≥ 1.

**Residual.** What is left is n odd with at least two distinct prime factors: show some prime q divides σ(p^(2a)) for a prime power p^(2a) exactly dividing n², with q ∤ n. Equivalently, no finite set S of odd primes with |S| ≥ 2 and exponents a_p ≥ 1 has every prime factor of every σ(p^(2a_p)) lying in S. The constraints I could derive do not rule this out:
- Any such q has p of odd order d mod q with d ∣ 2a+1, so either q ≡ 1 (mod d) or q ∣ 2a+1.
- p is a quadratic residue mod q, which is compatible with reciprocity (e.g. 13 ∣ σ(3²) and 3 ∣ σ(13²)).

I found no elementary argument that closes this.

Files are in `<repo>/pipeline/attempts/swarm200/h_mse-3534503_split/`:
- h_mse3534503_split_partial.lean

The search script is at `<scratch>/s3534503.py`.
