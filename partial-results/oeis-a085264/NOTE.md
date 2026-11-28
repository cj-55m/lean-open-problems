# oeis-a085264: partial results

**Problem (lefttosolve.com id `oeis-a085264`).** A085264: the sets of n with a given number of representations as positive square + positive squarefree number are finite, have maxima, and match the OEIS tables.

**Status (2026-11-28): not solved.** Proved: growth of representation counts implies finiteness of every level (main reduced to six precise hypotheses). Open: those hypotheses (effective analytic bounds plus a large computation). A draft reduction (R1) is in unsubmitted/reductions/.

Nothing in this directory was submitted. These are lemmas and special cases proved in Lean 4 against the site statement
(they `import OMAStatements.S_<id>` or `OMAReductions.R_<id>`), plus the agents' notes.

## Files

| File | What it proves (from its docstring) | Verification |
|---|---|---|
| `h_oeis-a085264_split__a085264_split_reduction.lean` | `main_of`: Full reduction of `main` to: growth (effective Estermann), surjectivity, the explicit threshold 187425 for count > 100, and three finite decidable statements below the threshold. | PASS (re-checked 2026-11-28): oma_lean_check.sh: errors=0 sorry_decls=0 |

Related draft reductions (packaging these partial results in the site's reduction format, not submitted): `unsubmitted/reductions/oeis-a085264.R1.lean`.

## Agent notes

These are the final reports of the AI agents (Claude Code) that worked on this problem, lightly edited: file paths are shortened to `<repo>`,
and coordination details (desk leases, submission commands, other participants' names) are removed. These are working notes, not
refereed mathematics. Only claims marked as compiled in Lean are machine-checked; numerical claims were not re-run here.

### Job `h_oeis-a085264_prove`

OPEN

No proof was produced and nothing was submitted; the statement looks true but is out of reach for a Lean proof under the site limits.

- **Statement:** `main` asks five things about `representations n` (the number of k ≥ 1 with k² < n and n − k² squarefree): every level j has a greatest element, every level is finite, level 0 = {1, 13}, 81 exact last-occurrence values, and 101 exact level cardinalities (j = 0..100).
- **Numerical check:** a brute-force run over all n ≤ 4,000,000 matched all 81 `lastTable` entries and all 101 `frequencyTable` entries with 0 mismatches. The last n with `representations n ≤ 100` is 187425. So there is no evidence the statement is false and no formalization bug (not vacuous).
- **What blocks a proof:** every conjunct needs an explicit lower bound of the form `representations n > 100` for all n > N0, i.e. an effective version of Estermann's 1931 square-plus-squarefree theorem.
  - The ratio `representations n / sqrt n` has no uniform positive lower bound: it is about 0.204 at n = 3186225 = (3·5·7·17)², and shrinks like Π(1 − 1/p) when n is divisible by many prime squares.
  - The large-prime error term in the sieve is about 2π(√n) ≈ 4√n / ln n. By my rough estimate this only drops below the main term for n well above 5·10^8, so a realistic N0 is 10^9 or more.
  - The range between 187425 and N0 would then need kernel verification without `native_decide`, at roughly √n work per n. That is far beyond the 30-minute / 512 KiB limits.
  - Mathlib has no explicit prime-counting or sieve bounds of this kind, and even "level 0 = {1, 13}" alone needs the same effective bound.
- **Scout note:** none existed at `<repo>/pipeline/r4plans/oeis-a085264.txt`.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a085264_prove/:
- chk.c
- chk
- chk.py (unused; numpy is not installed)

### Job `h_oeis-a085264_refute`

OPEN

Not refutable and not vacuous: the statement as formalized is true as far as computation can see, so no disproof was written and nothing was submitted.

**Audit of the formalization**
- `representations n` counts k with 1 ≤ k, k² < n and n − k² squarefree. The strict `k ^ 2 < n` means natural-number subtraction never truncates, and the range bound `n.sqrt + 1` loses no k.
- `level 0` requires 0 < n, so n = 0 is excluded and n = 1 is correctly in it.
- The table indexing is consistent: `lastTable[0] = 13` and `frequencyTable[0] = 2` both agree with `level 0 = {1, 13}`.
- `ncard` would return the junk value 0 only if a level were infinite, which is not the case here.

**Numerical check**
- An exhaustive scan of n ≤ 3,000,000 reproduces all 81 `lastTable` entries and all 101 `frequencyTable` entries exactly.
- The only n with zero representations are 1 and 13.
- The minimum of `representations n` on [1.5M, 3M] is 269, far above 100, so nothing near the scan limit threatens the tables.

**Why it stays open**
- Proving `main` needs an explicit bound `representations n > 100` for every n beyond a computable cutoff.
- Qualitatively this is Estermann's 1931 square-plus-squarefree asymptotic, so finiteness of each level is a known theorem, not a conjecture.
- An elementary sieve only becomes effective for astronomically large n: primes p with p² > √n contribute an error of about 4√n / log n against a main term of about √n / log log n. That leaves a gap no finite check can cover.
- None of this is in Mathlib.

Files are in `<repo>/pipeline/attempts/swarm200/h_oeis-a085264_refute/`:
- `scan_a085264.c`
- `scan_out.txt` (columns: j, last n, count; for j = 0..100, N = 3,000,000)

### Job `h_oeis-a085264_split`

OPEN
No full proof and no submission: `main` for oeis-a085264 looks true as formalized, but it needs effective analytic number theory far outside Mathlib plus a large finite computation. I proved a sorry-free reduction to six precise hypotheses instead.

**Falsity / vacuity check (numeric, all n ≤ 2·10^7)**
- All 81 `lastTable` entries and all 101 `frequencyTable` entries match the formal definitions exactly; there is no offset or indexing bug.
- `level 0 = {1, 13}` holds numerically.
- There are no contradictory hypotheses and nothing vacuous, so this is neither BUG nor FALSE.
- The largest n with `representations n ≤ 100` is 187425, and the largest with `≤ 80` is 132300 (the last `lastTable` entry).
- For n > 1000 the minimum of `representations n / sqrt n` is about 0.198, at n = 12006225.
- Consecutive values jump by up to 3333, so no continuity argument gives surjectivity.

**Proved in Lean** (compiles with `oma_lean_check.sh`: errors=0, sorry_decls=0; not gated or submitted because it is a reduction)
- `fin_of_grow`: growth (`∀ j, ∃ N, ∀ n > N, j < representations n`) implies clause 2, every level finite.
- `greatest_of`: growth plus surjectivity implies clause 1.
- `surj_of_greatest`: clause 1 implies surjectivity of `representations` on positive n, so surjectivity is a necessary residual.
- `level_eq`: given a threshold B with `representations n > J` for n > B, each `level j` with j ≤ J equals an explicit filter over `Finset.range (B+1)`.
- `one_mem`, `thirteen_mem`, `sixtyone_mem`: 1 ∈ level 0, 13 ∈ level 0, 61 ∈ level 1, by `decide +kernel`.
- `main_of`: the exact type of `main` follows from the six hypotheses below.

**Precise residual (hypotheses of `main_of`)**
1. `hgrow`: `∀ j, ∃ N, ∀ n, N < n → j < representations n`. This is an effective form of Estermann's 1931 theorem on square plus squarefree. A union bound over p² fails (for n ≡ 1 mod 4 with 9 | n and 25 | n the densities sum to more than 1), so it needs a real sieve plus a Chebyshev-type bound.
2. `hsurj`: `∀ j, ∃ n, 0 < n ∧ representations n = j`. Clause 1 forces this; I know of no proof route, and it may be genuinely open.
3. `hB`: `∀ n, 187425 < n → 100 < representations n`. This needs residual 1 with explicit constants, plus computation from 187425 up to whatever threshold those constants give.
4. `h0`, `hlast`, `hfreq`: three decidable statements over n < 187426 (zero level is {1, 13}; the 81 greatest elements; the 101 cardinalities). True numerically, but about 6·10^7 squarefree tests, which is likely too heavy for `decide +kernel` within the 30-minute limit with `native_decide` banned.

Files are in <repo>/pipeline/attempts/swarm200/h_oeis-a085264_split:
- a085264_split_reduction.lean
- num.py (run with ~/evalenv/bin/python)

### Job `red_08`

READY oeis-a085264.R1

**Quality caveat for the orchestrator:** `main` is structural bookkeeping, not analytic number theory. It separates a known theorem (H1), an open surjectivity claim (H2), one explicit bound (H3) and one finite computation (H4). I judged that worth packaging, but it is borderline against the "real proved mathematics" bar.

The earlier agents' six hypotheses are regrouped into four, with two of them weakened so that `main` proves more:

- **H1 (growth):** `∀ j, ∃ N, ∀ n, N < n → j < representations n`. This is the qualitative form of Estermann's 1931 result, which is not in Mathlib, and is equivalent to clause 2 of the target.
- **H2 (attainment):** `∀ j, 100 < j → ∃ n, representations n = j`. This is the genuinely open part. It is now only needed above 100, because `main` derives nonemptiness for j ≤ 100 from the frequency table.
- **H3 (explicit threshold):** `∀ n, 187425 < n → 100 < representations n`.
- **H4 (finite, decidable):** on 1..187425, each of the 81 last-occurrence entries has its count with no later n in range sharing it, and each of the 101 frequency entries equals the filtered-range cardinality.

The separate "zeros are only 1 and 13" hypothesis is gone. `main` now proves `level 0 = {1, 13}` from kernel-checked membership of 1 and 13 plus the table saying that level has 2 elements.

H1 and H2 are necessary for the target; H3 and H4 are sufficient but not necessary for clauses 3–5.

Numeric evidence, from a fresh C sieve to 10^7:

- **H4:** all 81 last-occurrence and 101 frequency entries are reproduced.
- **H3:** the minimum count over 187425 < n ≤ 10^7 is 101, at n = 189225; over 5·10^6..10^7 it is 461.
- **H2:** every j < 3148 is attained by some n ≤ 10^7.

Files are in <repo>/pipeline:
- reductions_out/oeis-a085264.R1.lean
- reductions_out/oeis-a085264.R1.body.md
- attempts/swarm200/red_08/red08_scan.c
- attempts/swarm200/red_08/red08_scan_out.txt
