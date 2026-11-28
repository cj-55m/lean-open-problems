# oeis-a279884: partial results

**Problem (lefttosolve.com id `oeis-a279884`).** A279884: for n >= 1, if (n-1)^(n+1) + 1 is prime then n is prime.

**Status (2026-11-28): not solved.** Claimed, NOT re-verified: the conjecture except possibly for n = 2^k - 1 with k >= 13 (via a Fermat-witness chain that certifies compositeness). The Lean file timed out (30 min) when re-checked on a loaded machine and is in unverified/. Open: those Mersenne-type n.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a279884_split__a279884_partial.lean` (moved to `unverified/partial-results/oeis-a279884/h_oeis-a279884_split__a279884_partial.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: TIMEOUT after 1800 s on the loaded machine (no error reported before the timeout) |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a279884_prove`

OPEN

**Statement:** for n ≥ 1, if (n-1)^(n+1)+1 is prime then n is prime. It is not vacuous and I found no formalization bug: n=1 gives f=1 (not prime), and n=2, 3, 31 give genuine primes.

**Reduction (elementary, would formalize easily):**
- If n is even and n > 2, f(n) is even and greater than 2, so n is odd.
- If n+1 has an odd divisor d > 1, then (n-1)^((n+1)/d)+1 properly divides f(n) for n ≥ 3. So n+1 = 2^k and n = 2^k - 1.
- The statement is therefore equivalent to: for every k with 2^k - 1 composite, the generalized Fermat number (2^k - 2)^(2^k) + 1 is composite.

**What blocks:** that remaining claim covers an infinite family of generalized Fermat numbers with no algebraic factorization or covering congruence that I could find. Any prime factor must be ≡ 1 mod 2^(k+1). I searched p = c·2^(k+1)+1 for c up to 3·10^6, for k = 2..16:

| k | n = 2^k - 1 | n prime? | smallest factor found |
|---|---|---|---|
| 4 | 15 | no | 193 |
| 6 | 63 | no | 257 |
| 8 | 255 | no | none |
| 9 | 511 | no | none |
| 10 | 1023 | no | none |
| 11 | 2047 | no | 16515073 |
| 12 | 4095 | no | none |
| 14 | 16383 | no | 65537 |
| 15 | 32767 | no | 65537 |
| 16 | 65535 | no | 1855193089 |

The factors that do appear follow no pattern, and four composite cases have no factor in range. Proving compositeness for every such k amounts to an open problem about generalized Fermat numbers, and a kernel-checkable Lean proof is out of reach. The statement is probably true heuristically, but not provable with current methods.

No scout note existed at `<repo>/pipeline/r4plans/oeis-a279884.txt`.

Files are in `<repo>/pipeline/attempts/swarm200/h_oeis-a279884_prove/`:
- `num2_a279884.py` (the factor search above)
- `num_a279884.py` (first version, fails because sympy is not installed)

### Job `h_oeis-a279884_refute`

OPEN

Audit of `oeis-a279884` (`main`: for n ≥ 1, `(n-1)^(n+1)+1` prime implies n prime): no formalization bug and no counterexample found; the statement as formalized is equivalent to a genuinely open problem.

- **Literal reading is sound.** For n = 1, `f 1 = 0^2 + 1 = 1`, which is not prime, so the case holds without vacuity. Nat subtraction is exact for n ≥ 1, and there is no sInf, tsum or junk-value issue. The statement matches the OEIS conjecture.
- **Reduction (by hand, not formalized in Lean).**
  - n = 2 gives f = 2, and 2 is prime.
  - Even n ≥ 4: the exponent n+1 is odd, so n divides `(n-1)^(n+1)+1`, and f(n) > n, so f(n) is composite.
  - Odd n ≥ 3: the base n-1 is even, and if n+1 has an odd factor then f(n) factors, so f(n) prime forces n = 2^k − 1.
  - So `main` is equivalent to: no composite n = 2^k − 1 makes the generalized Fermat number `(2^k−2)^(2^k)+1` prime.
- **Counterexample search.** I ran a Fermat test base 3 on `(2^k−2)^(2^k)+1` for k = 1..12. It passes only for k = 2 and k = 5 (n = 3 and n = 31, both prime). Every composite candidate n = 15, 63, 255, 511, 1023, 2047, 4095 is certainly composite, since failing the Fermat test is a proof of compositeness. k = 13 (about 106k bits) did not finish in the time budget and I killed it.
- **Why neither direction is reachable.** A disproof would need a prime generalized Fermat number with k ≥ 13 and k composite. A proof would need compositeness of infinitely many such numbers, which is far outside Mathlib.

Files are in `<repo>/pipeline/attempts/swarm200/h_oeis-a279884_refute/`:
- `scan_refute.py`
