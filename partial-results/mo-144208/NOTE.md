# mo-144208: partial results

**Problem (lefttosolve.com id `mo-144208`).** If (1^a + ... + n^a)^b = 1^c + ... + n^c for some n >= 2, must (a,b,c) = (1,2,3)?

**Status (2026-11-28): not solved.** Proved: n <= 4 (all a, b, c); b = 2 (all n); n = 0, 3 (mod 4) (all b); further residue classes mod 36. Open: b >= 3 with n = 1, 2 (mod 4), n >= 5.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_mo-144208_split__mo144208_partial.lean` | general n: a = 1, b = 2 forces c = 3 | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_mo-144208_A__mo144208_partial_v2A.lean` | general n: a = 1, b = 2 forces c = 3 | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_mo-144208_C__mo144208_C_mod4.lean` | a = 1, b = 2 forces c = 3 (from the first wave) | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `v2_h_mo-144208_A__part_new.lean` (moved to `unverified/partial-results/mo-144208/v2_h_mo-144208_A__part_new.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=7 sorry_decls=0 |

Related draft reductions (packaging these partial results in the site's reduction format, not submitted): `unsubmitted/reductions/mo-144208.R1.lean`.

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_mo-144208_prove`

OPEN

No complete proof and no submission: `main` for general n looks like a genuinely open exponential Diophantine problem. I got a pen-and-paper proof for n ≡ 0 or 3 (mod 4) and for n = 2, but nothing for n ≡ 1 or 2 (mod 4) with n ≥ 5. Nothing was formalized in Lean and `oma_check.sh` was never run.

**Numerical check:** exhaustive search over n ≤ 40 and a < c ≤ 150 finds only (a, b, c) = (1, 2, 3), so there is no counterexample in that range.

**What is proved on paper** (writing S_e for 1^e + … + n^e):
- **Size bound:** for b ≥ 2 and n ≥ 2, S_a^b > S_{ab}, and comparing with powers of n gives ab < c < ab + b. For b = 2 this forces c = 2a + 1.
- **Strict inequality:** S_a² < S_{2a+1} for a ≥ 2 and n ≥ 2, with equality exactly at a = 1. The proof is induction on n, using k^a + (n−k)^a ≤ n^a to get 2·S_a(n−1) ≤ (n−1)·n^a.
- **2-adic valuation:** with v = v_2(n(n+1)/2), v_2(S_c) = v when c = 1 or c is even, and 2v when c is odd and ≥ 3. I am quoting this from memory of the MacMillan–Sondow power-sum divisibility result, not proving it; it checks out numerically for n < 60, c < 40.
- **Case n ≡ 0 or 3 (mod 4):** here v ≥ 1, so the valuations force b = 2 with c odd, hence c = 2a + 1. The strict inequality then forces a = 1 and c = 3.
- **Case n = 2:** (1 + 2^a)^b = 1 + 2^c is elementary. For even b, factor x^b − 1 as (x^{b/2} − 1)(x^{b/2} + 1), which gives x = 3, b = 2, c = 3. For odd b, the cofactor of x − 1 is odd and greater than 1, which is impossible.

**What blocks the rest:** for n ≡ 1 or 2 (mod 4), every S_c is odd, so the 2-adic argument gives nothing. A probe for n = 5 and n = 6 over moduli below 400 (exponent period ≤ 60) found no modulus that excludes large exponents. Real-size heuristics also allow near-solutions when a is small relative to n. I see no uniform argument, and handling each n separately would need its own ad hoc congruences for infinitely many n.

**If a reduction is wanted:** the natural split is one hypothesis for the 2-adic valuation formula (provable, but hours of Lean work) and one for the residual case n ≡ 1, 2 (mod 4), n ≥ 5 (open).

Files are in <repo>/pipeline/attempts/swarm200/h_mo-144208_prove:
- search_h.py
- probe_h.py

### Job `h_mo-144208_refute`

OPEN

No counterexample found, and the formalization is not buggy, so there is nothing to disprove or submit. The statement is the open MathOverflow conjecture, faithfully stated.

- **Audit:** `main` reads literally as intended. All variables are in ℕ with `0 < a`, `2 ≤ b`, `0 < c`, `2 ≤ n`, and the sums run over `Finset.Icc 1 n`. There is no Nat subtraction, division, `sInf`, `tsum` or junk value anywhere. The hypotheses are satisfiable (a=1, b=2, c=3 works for every n), so it is not vacuous, and the quantifier order is the natural one.
- **Search:** an exhaustive exact-integer search found only (a,b,c) = (1,2,3), once for each n (299 hits, zero others). It covered n = 2..300, with a ≤ 60 and c ≤ 480 for n ≤ 30, and a ≤ 25 and c ≤ 200 for n > 30. It checked every b ≥ 2 for which the power stays within the largest right-hand sum.
- **n = 2:** the equation becomes (1+2^a)^b = 1+2^c, which Mihailescu's theorem (Catalan's conjecture) forces to 3^2 = 1+2^3, i.e. (1,2,3). I did not formalize this; it is not in Mathlib, and it would not settle `main` anyway.

Files are in <repo>/pipeline/attempts/swarm200/h_mo-144208_refute:
- search_refute.py

### Job `h_mo-144208_split`

PARTIAL the conjecture is proved in Lean for n ≤ 4 (all a, b, c) and for a = 1, b = 2 (all n); n ≥ 5 is still open, and nothing was submitted.

**Statement check:** not vacuous and no formalization bug. (a,b,c) = (1,2,3) satisfies the hypotheses for every n ≥ 2, and the `Finset.Icc 1 n` sums over ℕ match the source statement. A brute-force search over n ≤ 80, a ≤ 40, b ≤ 8 (c found by monotone search) found only (1,2,3), so there is no evidence the statement is false.

**Proved in Lean:**
- **`main_le_four`**: the exact statement of `main` with the extra hypothesis `n ≤ 4`.
  - **n = 2 (`n2`)**: (1+2^a)^b = 1+2^c is an elementary special case of Catalan. For even b, writing y = (1+2^a)^(b/2) = 2t+1 gives 4t(t+1) = 2^c, so t = 1, y = 3, and (a,b,c) = (1,2,3). For odd b, the geometric-sum cofactor is an odd divisor of 2^c, hence 1, which forces a = c and contradicts b ≥ 2.
  - **n = 3 (`n3`) and n = 4 (`n4`)**: S_a(n) and S_c(n) are each ≡ 4 mod 8 (odd exponent ≥ 3) or ≡ 2 mod 4 (exponent 1 or even). Lemma `core` then forces b = 2, a = 1 or a even, and c odd ≥ 3. If a = 1, a size bound gives c = 3. If a is even, mod 3 gives a contradiction: for n = 3, X² ≡ 1 but Y ≡ 0; for n = 4, X² ≡ 0 but Y ≡ 1.
- **`main_a1_b2`**: the exact statement of `main` with the extra hypotheses `a = 1`, `b = 2`, for all n ≥ 2. It uses Nicomachus (`nico`: (Σk)² = Σk³) and strict monotonicity of c ↦ S_c(n) for n ≥ 2 (`strictMono_c`).

**Residual (open):** n ≥ 5 with (a,b) ≠ (1,2).
- **n ≡ 0 or 3 mod 4:** the same 2-adic argument would reduce to b = 2, a even, c odd ≥ 3, but it needs the general formula for v2(S_k(n)) (MacMillan–Sondow, not in Mathlib; not formalized here). The mod-3 step that finishes n = 3, 4 does not generalize: X² ≡ (n − ⌊n/3⌋)² and Y ≡ [n ≡ 1 mod 3] are compatible for many n.
- **n ≡ 1 or 2 mod 4 (n = 5, 6, 9, …):** S_a(n) is odd, so there is no 2-adic constraint and b is unrestricted. I found no elementary route.

No scout note existed at `r4plans/mo-144208.txt`.

### Job `v2_h_mo-144208_A`

PARTIAL — b = 2 (all n), n ≡ 0, 3 (mod 4) (all b), and n ≤ 4 are proved; residual open case is b ≥ 3 with n ≡ 1, 2 (mod 4), n ≥ 5. Nothing submitted.

**File:** `<repo>/pipeline/attempts/swarm200/v2_h_mo-144208_A/mo144208_partial_v2A.lean` compiles with `oma_lean_check.sh` (0 errors, 0 sorries, about 15 s). It is not in site format and has no `OMA.solution`, since `main` is not fully proved. It copies the first-wave lemmas from `h_mo-144208_split/mo144208_partial.lean` (n = 2, 3, 4 and a = 1, b = 2) and adds the following.

**New results** (writing S_e(n) = 1^e + ... + n^e):
- **`b2` — b = 2 for every n ≥ 2.** For a ≥ 2, S_{2a}(n) < S_a(n)^2 < S_{2a+1}(n), and S_c(n) is strictly increasing in c, so no c fits. The upper bound is by induction on n using 2·S_e(n) ≤ n(n+1)^e. For a = 1, the sum-of-cubes identity gives c = 3.
- **`b_eq_two` — b = 2 whenever n ≡ 0 or 3 (mod 4).** Write N for whichever of n, n+1 is divisible by 4, with N = 2^(v+1)·m, m odd, v ≥ 1. Then 2^v divides S_a(n) for every a ≥ 1 (`val_low`), and 2^(2v+1) does not divide S_c(n) for any c ≥ 1 (`val_up`). So b ≥ 3 would force 2^(3v) to divide S_c(n), a contradiction.
  - `evenc`: for even c, the sum of k^c over k < 2^(v+1)·m is ≡ 2^v mod 2^(v+1), by doubling induction.
  - `refl_cong` / `oddc`: for odd c ≥ 3, the reflection k ↔ N−k gives 2·T_c ≡ c·N·T_{c−1} (mod N^2), where T_e is the sum of k^e over k < N.
- **`main_partial`** — the exact statement of `main` under the extra hypothesis `b = 2 ∨ n % 4 = 0 ∨ n % 4 = 3 ∨ n ≤ 4`.

**What blocked:** for b ≥ 3 and n ≡ 1, 2 (mod 4), n ≥ 5, S_e(n) is always odd, so the 2-adic argument gives nothing. I only considered odd primes on paper (nothing run or formalised): v_p(S_c(n)) appears to grow with v_p(c), so I see no bounded-valuation obstruction there. This looks like the genuinely open core of the MO question (first instance: n = 5, (1+2^a+3^a+4^a+5^a)^b with b ≥ 3). I did not attempt it further and found no counterexample evidence; the first-wave searches in `h_mo-144208_prove/` and `h_mo-144208_refute/` are scripts only, with no recorded output.

### Job `v2_h_mo-144208_C`

PARTIAL — the conjecture is now proved in Lean for every n with n % 4 ∈ {0, 3} and n % 9 ∈ {2,…,6}; `main` itself is not proved and nothing was submitted.

File: `<repo>/pipeline/attempts/swarm200/v2_h_mo-144208_C/mo144208_C_mod4.lean` (compiles with `oma_lean_check.sh`: errors=0, sorry_decls=0; standalone `import Mathlib`, namespace `OMA.MO144208C`, not in submission format).

**What was proved (all n, not just small cases):**
- **`S_shape`**: if n or n+1 equals 2^(s+1)·odd, then S_c(n) = Σ_{k≤n} k^c is 2^s·odd for c = 1 or c even, and 2^(2s)·odd for c odd ≥ 3.
- **`main_mod4`**: for n ≡ 0 or 3 (mod 4), any solution is either (1,2,3) or has b = 2, a even, c odd ≥ 3. This uses `S_shape` plus the first-wave result that a = 1, b = 2 forces c = 3.
- **`mod3_kill`**: for any n with n % 9 ∈ {2,3,4,5,6}, there is no solution with b = 2, a even, c odd (S_a ≡ S_2 and S_c ≡ S_1 mod 3, and S_2² ≢ S_1).
- **`main_mod36`**: the full conjecture holds for n % 4 ∈ {0,3} and n % 9 ∈ {2,…,6}, i.e. n % 36 ∈ {3, 4, 11, 12, 15, 20, 23, 24, 31, 32}. This generalises the first-wave n = 3, 4 cases to 10 of 36 residue classes.

**What blocks a full proof:**
- **n ≡ 1, 2 (mod 4):** every S_c(n) is odd, so the 2-adic argument gives nothing. The only case proved there is n = 2, from the first wave.
- **n ≡ 0, 3 (mod 4) with n % 9 ∈ {0, 1, 7, 8}:** the family b = 2, a even, c odd ≥ 3 survives (S_a(n)² = S_c(n)). The mod-3 test is consistent there, and I found no uniform local obstruction.

The general statement looks genuinely open: a single fixed n ≥ 5 gives an exponential Diophantine equation with no elementary handle that I could find.

### Job `red_04`

READY mo-144208.R1

**What `main` proves** (`H1 → H2 → type_of% @OMA.S_mo_144208.main`), writing S_e(n) = 1^e + ... + n^e:
- **b = 2, all n ≥ 2:** for a ≥ 2 the squeeze S_{2a} < S_a^2 < S_{2a+1} leaves no c; for a = 1, Nicomachus plus strict monotonicity in c gives c = 3.
- **n ≡ 0, 3 (mod 4), all b:** a 2-adic valuation argument on the power sums forces b = 2, which the previous case then settles.
- **n = 2, 3, 4:** direct 2-adic and 3-adic arguments.

This is stronger than the "n ≤ 4 and (a,b)=(1,2)" result named in the job. I reused the later file `v2_h_mo-144208_A/mo144208_partial_v2A.lean`, which already had the b = 2 and mod-4 cases, and it compiled unchanged inside the reduction.

**Hypotheses** (the exact residual; each is strictly narrower than the target):
- **H1:** `∀ a b c n, 0 < a → 3 ≤ b → 0 < c → 5 ≤ n → n % 4 = 1 → (∑ k ∈ Finset.Icc 1 n, k ^ a) ^ b ≠ ∑ k ∈ Finset.Icc 1 n, k ^ c`
- **H2:** the same with `6 ≤ n` and `n % 4 = 2`.

In both residual classes every power sum is odd, so the 2-adic method gives nothing there.

**Evidence that H1 and H2 hold:** an exact integer search found no solution in either range.

| n (both classes) | a | b | (n, a, b) triples |
|---|---|---|---|
| ≤ 200 | ≤ 12 | 3 to 8 | 7056 |
| ≤ 30 | ≤ 40 | 3 to 20 | 10080 |

For each triple, c was scanned from ab up to the first S_c ≥ S_a^b.

Files are in `<repo>/pipeline`:
- `reductions_out/mo-144208.R1.lean` (30980 bytes)
- `reductions_out/mo-144208.R1.body.md`
- `attempts/swarm200/red_04/` (working copy, `ev_red04.py`, `ev_red04_out1.txt`, `ev_red04_out2.txt`)
