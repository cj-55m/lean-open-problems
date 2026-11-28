# oeis-a162657: partial results

**Problem (lefttosolve.com id `oeis-a162657`).** A162657: every positive integer is the denominator of sigma(m)/m for some m.

**Status (2026-11-28): not solved.** Proved: four special cases and one infinite family (n = 2p). Open: the general statement.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a162657_split__split_partial.lean` | `case_small`: Case 4: every n < 330 (explicit witnesses). | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `red_02__red02_v2.lean` | `repair`: One-prime repair: for n = p^a * u, the number m = p^(a + v_p(sigma u)) * u is a witness as soon as u is prime to sigma(u) * sigma(p^(a + v_p(sigma u))). | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0; oma_check_reduction.sh: VERDICT: PASS |
| `v2_h_oeis-a162657_C__partC.lean` | `case_two_mul_prime`: Unconditional infinite family: n = 2 * p for every prime p. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |
| `h_oeis-a162657_split__split_t1.lean` (moved to `unverified/partial-results/oeis-a162657/h_oeis-a162657_split__split_t1.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=2 sorry_decls=0 |
| `h_oeis-a162657_split__split_t2.lean` (moved to `unverified/partial-results/oeis-a162657/h_oeis-a162657_split__split_t2.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: TIMEOUT after 1800 s on the loaded machine (no error reported before the timeout) |
| `red_02__red02_v1.lean` (moved to `unverified/partial-results/oeis-a162657/red_02__red02_v1.lean`) | did not pass the re-check in this assembly (error or timeout) | FAIL (re-checked 2026-11-28): oma_lean_check.sh: errors=1 sorry_decls=0; oma_check_reduction.sh: VERDICT: FAIL |

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a162657_prove`

OPEN

No proof and no disproof of `main` for oeis-a162657; nothing was submitted. I stopped after about 20 minutes of analysis and numerics rather than persisting for hours, because the statement is equivalent to a problem of the multiperfect-number type with no known construction.

**Reformulation.** The denominator of sigma(m)/m is m/gcd(m, sigma(m)). So `main` asks, for every n, for an m with n·sigma(m)/m an integer coprime to n. That is: some k coprime to n such that k/n is an abundancy index. The case n = 1 is "m divides sigma(m)", and prime powers are trivial with m = n.

**What I tried.**
- **Same prime support as n.** Restricting m to the primes of n turns the condition into a fixed-point system on the exponents (via lifting-the-exponent). A bounded search over exponents found no solution for 279 of the n below 3000, starting with 18, 20, 45, 66, 72, 90; the smallest true witnesses for these do use extra primes.
- **Extra primes.** Every added prime Q must itself divide sigma(m), and Q+1 feeds back into the valuations at the primes of n. Closing that loop would need control of the residues of prime factors of (p^l − 1)/(p − 1), which is Chebotarev/Kummer-type input not in Mathlib and not obviously sufficient anyway.
- **Brute force.** Computing the least m for n ≤ 400 with m ≤ 3·10^7 found a witness for every n except 330, whose least witness (if any) exceeds 3·10^7. The witnesses are sporadic with no uniform pattern, for example:
  - a(18) = 468 = 2^2·3^2·13
  - a(96) = 56064 = 2^8·3·73
  - a(210) = 26611200 = 2^9·3^3·5^2·7·11

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a162657_prove:
- explore1.py
- explore2.py
- a_small.txt

### Job `h_oeis-a162657_refute`

OPEN

- **Audit of the statement:** `main` matches the Adams-Watters conjecture as written in the OEIS entry. The sum is over `m.divisors` with `0 < m`, the division is done in `ℚ`, and `Rat.den` is the lowest-terms denominator. There is no Nat subtraction, `sInf`, `tsum` or junk-value path, and the quantifier order (for all n, exists m) is the intended one. It is neither vacuous nor easier than intended, so this is not a BUG.
- **Counterexample search:** an exhaustive sieve over all m ≤ 2·10^8 hits every n ≤ 3000 as a denominator of sigma(m)/m except 11 values: 330, 636, 642, 1122, 1320, 1428, 1518, 2310, 2640, 2730, 2790. This is consistent with these needing a larger m rather than being counterexamples.
- **Why no disproof:** refuting it would mean proving that some n is never a denominator for any m, and I see no finite obstruction that would give that. The statement is the genuinely open conjecture and the numerical evidence supports it being true.

No Lean file was written, since there was nothing to gate.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a162657_refute/:
- search_a162657.c
- search_a162657 (compiled binary)
- search_a162657.py (unused; numpy is not installed)

### Job `h_oeis-a162657_split`

PARTIAL — `main` (OEIS A162657, Adams-Watters conjecture) is not proved; four cases are proved in Lean and nothing was submitted.

**Formalization check:** the statement is faithful and not vacuous. There are no contradictory hypotheses, n = 1 is witnessed by m = 1, and the denominator equals m / gcd(m, σ(m)) as intended. No BUG, and no counterexample found.

**Proved** in `<repo>/pipeline/attempts/swarm200/h_oeis-a162657_split/split_partial.lean` (compiles under `oma_lean_check.sh` with 0 errors, 0 sorry, no `native_decide`, about 56 s):
- **Key lemma `den_eq`:** for m > 0, `(σ(m)/m : ℚ).den = m / Nat.gcd m (sg m)`, where `sg m = ∑ d ∈ m.divisors, d`. The criteria `witness` and `witness_mul` (coprime factor split via `Nat.Coprime.sum_divisors_mul`) follow from it.
- **Case 1 `case_coprime`:** if gcd(n, σ(n)) = 1 then m = n works.
- **Case 2 `case_prime_pow`:** every prime power p^k is attained, since σ(p^k) ≡ 1 mod p.
- **Case 3 `case_two_pow_mul_prime`:** n = 2^a·p is attained by m = 2^(a+v)·p, for p an odd prime with p + 1 = 2^v·t, t odd, and p ∤ 2^(a+v+1) − 1.
- **Case 4 `case_small`:** every n with 0 < n < 330 is attained, using 329 explicit witnesses checked by `decide +kernel`. This includes n = 210 with m = 26611200.

**Residual:** n ≥ 330 with gcd(n, σ(n)) > 1 that Case 3 does not cover. A sieve over m ≤ 6·10^7 leaves only n = 330, 612, 636, 642, 660, 690, 924, 966 without a witness among n ≤ 1000. That only means their witnesses, if any, are larger; it is not evidence of falsity. No general construction is known, so the full statement stays open.

Supporting files in the same directory: `gen_split.py` (generates the Lean file), `sieve_split.c` and `wit1000.json` (least witnesses for n ≤ 1000), `search_split.py`, `search210_split.py`.

### Job `v2_h_oeis-a162657_A`

OPEN

Problem `oeis-a162657` (Adams-Watters 2009: every n ≥ 1 is the denominator of sigma(m)/m) is not proved; nothing was submitted and no new Lean was written.

- **Earlier work:** the three first-wave directories contain no notes, only code. The only Lean partials are in `h_oeis-a162657_split/split_partial.lean`; I did not recompile it.
  - `den_eq` / `witness`: the denominator equals m / gcd(m, sigma m).
  - `case_coprime`: n works as its own witness when gcd(n, sigma n) = 1.
  - `case_prime_pow`: all prime powers.
  - `case_two_pow_mul_prime`: n = 2^a·p with witness 2^(a+v)·p, under the side condition that p does not divide 2^(a+v+1) − 1.
  - `case_small`: explicit witnesses for n < 330.
- **Residual case:** everything else, i.e. n ≥ 330 with gcd(n, sigma n) > 1 that is not of the 2^a·p form with the side condition.

Why I stopped rather than attacking further:

1. **Witnesses supported only on the primes of n do not suffice.** Re-running `h_oeis-a162657_prove/explore1.py 200` finds no such witness for 18 values of n below 200 within its exponent bounds: 18, 20, 45, 66, 72, 90, 96, 102, 108, 117, 130, 165, 168, 170, 182, 190, 195, 196. For n = 18 the exponent equations for m = 2^x·3^y cycle with no fixed point (y=2 forces x=1, which forces y=3, which forces x=4, which forces y=2). The least witness, 468 = 4·9·13, needs the extra prime 13 = sigma(9).
2. **Extra primes cannot be supplied by Dirichlet's theorem.** An extra prime q with exponent 1 in m must divide sigma(m). Among exponent-1 extras, the largest cannot divide r+1 for a smaller one, so every chain must end in a prime factor of some sigma(p^e) with p | n or of a higher-power sigma(r^f). Those factors are fixed by the factorisation of (p^(e+1) − 1)/(p − 1), and the power of each prime of n dividing q+1 is then not ours to choose.
3. **The easy way to make sigma(p^e) coprime to n gains nothing.** Taking e+1 a prime larger than every prime of n does this, but then the exponents are forced back to those of n, which is just `case_coprime`.

I see no route to a uniform construction with Mathlib-level tools; the general statement needs control over prime factors of numbers like 2^k − 1 that is not available. Further finite or family partials are possible but cannot be submitted against `main`.

Files: none created; my work directory `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a162657_A/` is empty. The files I relied on are `<repo>/pipeline/attempts/swarm200/h_oeis-a162657_split/split_partial.lean` and `<repo>/pipeline/attempts/swarm200/h_oeis-a162657_prove/explore1.py`.

### Job `v2_h_oeis-a162657_C`

PARTIAL general lemmas and one new unconditional infinite family (n = 2p) proved in Lean; the full statement stays open and nothing was submitted.

**Proved** in `<repo>/pipeline/attempts/swarm200/v2_h_oeis-a162657_C/partC.lean` (compiles with `oma_lean_check.sh`: errors=0, sorry_decls=0):
- **Cleaner criterion:** `den_eq` and `witness` show den(sigma(m)/m) = m / gcd(m, sigma m). So `main` follows from: for every n > 0 there is m > 0 with m / gcd(m, sigma m) = n.
- **Split lemma (new):** `witness_compose` says that if m1 witnesses n1 and m2 witnesses n2, with gcd(m1,m2) = 1, gcd(m1, sigma m2) = 1 and gcd(m2, sigma m1) = 1, then m1*m2 witnesses n1*n2.
- **n = 2p for every prime p (new, unconditional):** `case_two_mul_prime`. The witness is m = 2^(1+v) * p where 2^v exactly divides p+1, with 18 for p = 3 and 4 for p = 2.
- **Carried over from the first wave and recompiled:** `case_coprime` (gcd(n, sigma n) = 1, witness m = n), `coprime_prime_pow` (the coprimality fact behind the prime-power case), `witness_mul`, and `case_two_pow_mul_prime` (n = 2^a * p when p does not divide 2^(a+v+1) - 1).

**What blocks a full proof:**
- **No same-support induction:** writing n = prod p^a_p and m = prod p^e_p, m works iff v_p(sigma(m)) = e_p - a_p for each p dividing n, and v_q(sigma(m)) >= e_q for every extra prime q. The first-wave `explore1.py`, rerun for n < 400, finds no witness supported only on the primes of n (within its exponent bounds) for 37 values: 18, 20, 45, 66, 72, 90, 96, 102, ... So "m supported on the primes of n" is not a usable strengthening as far as that search shows.
- **Extra primes do not close:** each extra prime q must itself divide sigma(m) to its full power, which pulls in further primes; I found no way to close that loop in general.
- **Split lemma is not enough:** `witness_compose` needs cross-coprimality, which fails exactly in the hard cases, so it does not give an induction on the number of prime factors.
- **Small cases:** the first-wave table `wit1000.json` has no witness for n = 330, 612, 636, 642, 660, 690, 924, 966. I did not try to fill these in.
