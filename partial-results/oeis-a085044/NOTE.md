# oeis-a085044: partial results

**Problem (lefttosolve.com id `oeis-a085044`).** A085044: tau(n) + tau(k) = tau(n + k) is always solvable.

**Status (2026-11-28): not solved.** Proved: odd n and three even sub-families. Open: the general even case.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a085044_split__a085044_split_partial.lean` | `good_eight`: n = 8m, gcd(m,66)=1: k = 11n | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a085044_prove`

OPEN

- **Statement:** for all n ≥ 1 there is k ≥ 1 with τ(n) + τ(k) = τ(n+k). It is faithful to the OEIS conjecture; I saw no formalization bug or vacuity.
- **Numerics:** every even n ≤ 20000 has a witness with n+k ≤ 3·10^6, so there is no counterexample. Record-setting minimal witnesses are erratic and large, and the late records are all at square n: n=64 → k=3905, n=576 → k=121924, n=3600 → k=250416, n=14400 → k=2668644.
- **Easy half (PARTIAL, not formalized):** for odd n, k = n works, since τ(2n) = 2τ(n).
- **Obstacle for even n = 2^a·m:**
  - With k = n·j the condition becomes A − B = 1, where A and B are the τ-ratios contributed by j+1 and j. Every family I tried (j = 2, 3, 8, a prime, a prime square, 2^t) either holds only for special exponent patterns of n or needs a prime of a constrained shape (e.g. q and q+1 both of prescribed form), which is twin-prime/Sophie-Germain type.
  - Dirichlet's theorem controls only one of k and n+k; the other has an uncontrolled divisor count.
  - For square n, τ(n) is odd, so exactly one of k, n+k must be a square with an exact prescribed divisor count on a value of a quadratic (x² + n or y² − n). I know of no unconditional technique for that.
- **Scout note:** none existed at `<repo>/pipeline/r4plans/oeis-a085044.txt`.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a085044_prove:
- num.py

### Job `h_oeis-a085044_refute`

OPEN

- **Formalization is faithful.** `1 ≤ k` blocks the junk case `Nat.divisors 0 = ∅`, and `1 ≤ n` blocks n = 0. The statement uses only addition, with no Nat subtraction, sInf or tsum, and the quantifier order matches OEIS A085044.
- **No counterexample.** Every n ≤ 20000 has a witness k ≤ 3·10^6. The largest least witness is k = 2668644 at n = 14400; witnesses for highly 2-divisible and square-rich n are erratic and large.
- **Odd n is easy.** For odd n, k = n works, since τ(2n) = 2τ(n) = τ(n) + τ(n). This is a paper argument, not compiled in Lean.
- **Even n is the open part.** Write n = 2^a·u with u odd and a ≥ 1. The natural ansatz k = u·j needs τ(2^a + j) = (a + 1) + τ(j) with j(2^a + j) coprime to u, for arbitrary odd u. The sub-families I tried (j = 2^e, j prime, j = 2^a·(2^c − 1)) each reduce to conditions like τ(2^d + 1) = t + 2 with d = (a + 1)t, or primes of the form r^(a+2) − 2^a. No uniform construction came out of this, which is consistent with the conjecture's open status.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a085044_refute/:
- scan_a085044.py

### Job `h_oeis-a085044_split`

PARTIAL odd n, plus three even sub-families, proved in Lean; the general even case is open and nothing was submitted.

**Statement check.** `main` is not vacuous, has no contradictory hypotheses, and I found no formalization bug (n = 1 works with k = 1). A numeric search found a witness k for every n ≤ 3000 (largest least-k is 121924), so there is no sign it is false.

**Proved** (file compiles with 0 errors, 0 sorries; `Good n` is exactly the body of `main` for that n):
- **Generic lemma `good_of`:** if A + B = C, τ(A) + τ(B) = τ(C), and m is coprime to A, B and C, then n = A·m is solved by k = B·m.
- **`good_odd`:** every odd n ≥ 1, with k = n (τ(2n) = 2τ(n)).
- **`good_two`:** n = 2m with gcd(m, 30) = 1, with k = 5n.
- **`good_two'`:** n = 2m with gcd(m, 182) = 1, with k = 13n.
- **`good_four`:** n = 4m with gcd(m, 6) = 1, with k = 8n.
- **`good_eight`:** n = 8m with gcd(m, 66) = 1, with k = 11n.

**Residual (open).** All even n outside those families, where m is the odd part of n:
- n = 2m with gcd(m, 30) ≠ 1 and gcd(m, 182) ≠ 1;
- n = 4m with 3 | m;
- n = 8m with gcd(m, 33) ≠ 1;
- every n with 16 | n.

**What blocked.** The k = c·n method needs both c and c+1 to have a prescribed factorisation coprime to m. For n = 2m, for example, it needs a prime p with (p+1)/2 also prime and neither dividing m. That is a Sophie-Germain-type prime-pair condition, which Dirichlet's theorem in Mathlib cannot supply, since it controls only one prime. A uniform proof for all even n would need a new idea.

**File:** <repo>/pipeline/attempts/swarm200/h_oeis-a085044_split/a085044_split_partial.lean

### Job `v2_h_oeis-a085044_A`

OPEN

No proof and no submission: `main` for oeis-a085044 is the open OEIS conjecture itself, and I found no route to the residual case with Mathlib. Nothing was compiled or written this wave; the work dir was not created.

**Earlier material read** (nothing exists under `wowii_swarm` for this id, and there is no `r4plans` scout file):
- `<repo>/pipeline/attempts/swarm200/h_oeis-a085044_split/a085044_split_partial.lean` has the generic template `good_of`: n = A·m, k = B·m, with m coprime to A, B and A+B, and τ(A)+τ(B)=τ(A+B). I did not recompile it.
- Its instances cover odd n (k = n), and n = 2m, 4m, 8m with m coprime to 30 (or 182), 6 and 66 respectively.
- `h_oeis-a085044_prove/num.py` and `h_oeis-a085044_refute/scan_a085044.py` are brute-force searches for n ≤ 20000 with k up to 3·10^6. Neither directory keeps any output or notes, and I did not rerun them.

**Residual case:** even n whose odd part shares factors with the small template constants. The extreme form is n with large exponents at every small prime, such as (N!)^N.

**Why the template approach cannot close it** (hand analysis, not formalised):
- **Multiples of n.** For k = n·j, write f(j) = τ(nj)/τ(n) = ∏_{p|j}(1 + e_p/(a_p+1)), where a_p = v_p(n). The requirement is f(j+1) = 1 + f(j).
  - j = 1 forces n odd, j = 2 is impossible, and j = 3 forces gcd(n,6) = 1.
  - When every small a_p is large, any fixed j gives f(j) and f(j+1) both close to 1, so no finite set of templates covers all exponent patterns.
  - Then j+1 must contain a prime not dividing n, or a prime power beyond a_p. For example j+1 = q² needs f(q²−1) = 2; its simplest realisation, q²−1 = p^(a_p+1), is excluded by Catalan/Mihailescu.
- **General k = n·j/d with d | n.** This reduces to conditions such as p^e + r^f being a prime not dividing n, with f·(a_p+1−e) = e·(a_r+1). That is a prime-value statement tied to n's exponents.
- **Dirichlet's theorem** (which Mathlib has) does not help: every construction needs simultaneous control of τ on two linear forms, k and n+k. Dirichlet gives control of one.

The only extension available by the existing method is more `good_of` instances (for example A=1, B=3, C=4 for gcd(n,6)=1, or k = 13m for n = 2m with gcd(m,195)=1). These are the same kind of result and leave the same residual, so I did not add them.

### Job `v2_h_oeis-a085044_C`

OPEN

**What is proved in Lean** (compiles with 0 errors, 0 sorries; carried over unchanged from the first-wave split file, re-verified here):
- **Kernel lemma `good_of`:** if `A + B = C`, `τ(A) + τ(B) = τ(C)`, and `m` is coprime to `A`, `B` and `C`, then `n = A*m` has the witness `k = B*m`.
- **Odd `n`:** `k = n` works.
- **`n = 2m`:** `gcd(m,30)=1` gives `k = 5n`; `gcd(m,182)=1` gives `k = 13n`.
- **`n = 4m`:** `gcd(m,6)=1` gives `k = 8n`.
- **`n = 8m`:** `gcd(m,66)=1` gives `k = 11n`.

**Why the split does not close:**
- **Kernel family is infinite.** Each kernel `(A,B,C)` only covers `n` whose cofactor avoids the primes of `A*B*C`. Covering all even `n` needs a kernel for every 2-adic valuation and every pattern of small-prime exponents, and no uniform family exists.
- **Pure powers of two already fail to reduce.** For `n = 2^a`, every parametrisation I tried reduces to an unprovable coincidence:
  - `k = 2^a*m` with `m = 2^b*w - 1` needs `(a+b+1)*τ(w) = (a+1)*(1+τ(m))`.
  - `k = 2^c*m` with `c < a` and `m` odd needs `τ(2^(a-c)+m) - τ(m) = (a+1)/(c+1)`.
  - `k = 2^(a+j)` needs `τ(2^j+1) = 2 + j/(a+1)`.

  Each requires `τ` of a shifted number to hit an exact value for every `a`, which is a Dirichlet/Schinzel-type statement far outside Mathlib.
- **No pattern to induct on.** The smallest `k` for `n = 2^a`, `a = 1..16`, is 10, 32, 22, 209, 4, 3905, 22, 4, 13, 4601, 10, 46529, 19, 516, 37, 197633.

The statement is not vacuous and I found no formalization bug. The scan only confirms a witness exists for each of those sixteen powers of two.

Files are in `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a085044_C/`:
- a085044_C_partial.lean
- scanC.py
