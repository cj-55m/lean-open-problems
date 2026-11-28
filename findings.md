# Findings: formalization bugs and false reduction steps

While working on lefttosolve.com problems we found several statements or reduction steps that are wrong.
In most cases they are provable or refutable for a reason that has nothing to do with the intended
mathematics. Each finding below carries one of these labels:

- **proved**: machine-checked in Lean 4 (file given), or settled by an exact finite computation that anyone can re-run.
- **hand-verified**: a complete argument or computer search that has been checked by hand, but not formalized in Lean.
- **suspected**: strong numerical evidence only. No proof exists either way.

Identifiers are lefttosolve.com problem / step ids. Statements are pinned to formal-conjectures commit `9097e2f`.
As of 2026-11-28, none of these findings has been filed upstream as an issue.

| # | Item | Finding | Label |
|---|------|---------|-------|
| 1 | `mo-364611` | Statement is vacuously true (empty space) | **proved** (Lean) |
| 2 | `oeis-a002162` | Statement is false at `k = 0` (junk `tsum`) | **proved** in Lean up to the classical irrationality of log 2 |
| 3 | `Erdos207.erdos_207.R1.H2` | Reduction step is false (Pasch configurations) | **hand-verified** |
| 4 | `Erdos366.erdos_366.variants.weaker.R1.H1` | Reduction step is false (finite check) | **hand-verified** (computer search, re-run during assembly; not in Lean) |
| 5 | `Erdos1191.erdos_1191.parts.i.R1.H2.R1.H1` | Reduction step is false (powers of two) | **hand-verified** |
| 6 | `OeisA255916.conjecture_2`, `OeisA255916.conjecture_3` | Probably false as formalized: Sun's lists seem to omit universal pairs | **suspected** |
| 7 | `oeis-a240562` | Statement header omits the known terms 56 and 103 | **proved** (exact computation; documentation only) |
| 8 | `mo-435208` | Formalization is degenerate: the formal "yes" can only hold vacuously | **proved** (Lean) |

---

## 1. `mo-364611` is vacuously true (proved)

The statement asks for spaces `X`, `Y` and a quotient map `q : X → Y`. `X` must be second countable, locally compact
and Hausdorff, and `Y` must be Fréchet–Urysohn and Tychonoff, with `∀ y : Y, ¬ (𝓝 y).IsCountablyGenerated`. Nothing
requires `Y` to be nonempty. So `X = Y = Empty` with `q = id` satisfies every clause, and the last clause holds
vacuously.

- Lean proof of the statement as published (the bug witness): `partial-results/mo-364611/mo-364611.vacuous.lean`
  (compiles, 0 sorry; it is a bug report, not an answer to the MathOverflow question).
- Repaired statement adding `Nonempty Y`: `unsubmitted/fixes/mo-364611.lean`. Not submitted. The repaired question is
  open as far as we know, and we have no proof of it.

## 2. `oeis-a002162` is false at `k = 0` (proved, modulo irrationality of log 2)

`main` quantifies over all `k : ℕ`. At `k = 0` the series `S 0` is the alternating harmonic series. That series is
only conditionally convergent, so Mathlib's unconditional `tsum` assigns it the junk value `0`. Then `main 0` says that
`log 2` is rational, which is false. (The statement's docstring claims absolute convergence; that holds only for
`k ≥ 1`.)

- Lean: `unsubmitted/fixes/oeis-a002162.k0_false.lean` proves `S 0 = 0` and `main → ∃ c : ℚ, Real.log 2 = c`. The
  irrationality of `log 2` is classical, but it is not in the pinned Mathlib, so `¬ main` itself is not stated in Lean.
- Repaired statement (`∀ k ≥ 1`): `unsubmitted/fixes/oeis-a002162.lean`.
- Complete Lean proof of the repaired statement: `unsubmitted/fixes/oeis-a002162.proof.lean`. It uses a WZ-style
  certificate plus Abel's limit theorem for the base case; see `unsubmitted/fixes/oeis-a002162.PROOF.md`.
  The proof imports `OMAStatements.S_oeis_a002162`, so it is checked against the *repaired* statement compiled
  under that module name (see MANIFEST.md for how it was checked). Not submitted.

## 3. `Erdos207.erdos_207.R1.H2` is false (hand-verified)

The step says: for every `g ≥ 2`, for all sufficiently large `n ≡ 1, 3 (mod 6)`, every Steiner triple system on `n`
points has the property that every set `E` of `2 ≤ |E| ≤ g` blocks spans at least `|E| + 3` points.

Take `g = 4` and `n = 2^k − 1` with `k ≥ 3`. Then `n ≡ 1` or `3 (mod 6)`. The projective Steiner triple system
(the lines of PG(k−1, 2)) contains a Fano plane. Delete one point of that plane, and the 4 lines that miss it form a
Pasch configuration: 4 blocks on 6 points, and 6 < 4 + 3. So there are counterexamples for infinitely many `n`, and
the "eventually" claim fails. The original Erdős problem asks only that *some* high-girth system exists. The
reduction wrongly splits this into "a design exists" and "every design is sparse".

## 4. `Erdos366.erdos_366.variants.weaker.R1.H1` is false (hand-verified by exhaustive search)

`H1 : ∃ n, 0 < n ∧ n ≤ 100000 ∧ Nat.Full 3 n ∧ Nat.Full 3 (n + 1)`. An exhaustive search over `1 ≤ n ≤ 100000`
(prime-factor sieve) finds no `n` with both `n` and `n + 1` 3-full. We re-ran this search while assembling this
repository and got the same result. So `H1` is false and this reduction can never be closed through `H1`. We have
not formalized the negation in Lean; it is a finite `decide`-style check.

## 5. `Erdos1191.erdos_1191.parts.i.R1.H2.R1.H1` is false (hand-verified)

The step asks, for every `16 ≤ R₀ ≤ 85` and `L ≥ 1`, for some `K ≥ 2R₀ + L` such that every Sidon set
`S ⊆ [1, 2^K]` has some `R ∈ [R₀, 2R₀]` with
`2^L · |S ∩ (2^R, 2^(R+L)]|² · (R + L) ≤ 2^(R+L)`, i.e. `|S ∩ (2^R, 2^(R+L)]|² · (R + L) ≤ 2^R`.

Counterexample: take `R₀ = 16`, `L = 70000`, any `K ≥ 70032`, and `S = {2^j : 33 ≤ j ≤ 70016}`. Powers of two form a
Sidon set. For every `R ∈ [16, 32]` all of `S` lies in `(2^R, 2^(R+L)]`, so the count is 69984. Its square,
4,897,760,256, already exceeds `2^32 ≥ 2^R`. So no `R` works, and a larger `K` only allows more sets `S`.

## 6. `OeisA255916.conjecture_2` and `conjecture_3` are probably false as formalized (suspected)

Both statements say that a mixed sum of polygonal numbers is universal *if and only if* the pair `(j, k)` is in
Z.-W. Sun's list.

- `conjecture_3`: the pair (3, 57), i.e. generalized pentagonal + triangular + 57-gonal, is not in
  `sunPolygonalPairsSet2`. Yet every `n ≤ 3·10^8` is representable. Every other unlisted pair already has a small
  non-representable `n`, and the existing reduction `conjecture_3.R1` kernel-checks those cases.
- `conjecture_2`: eight unlisted pairs, (3,34), (3,35), (3,36), (3,37), (3,38), (3,40), (3,43) and (4,38), represent
  every `n ≤ 3·10^6`; (3,34), (3,43) and (4,38) do so up to `10^8`.

If any of these pairs is universal, the "only if" direction fails. A disproof in Lean would need a universality
theorem for an inhomogeneous ternary form, which is out of reach. The definitions themselves match Sun's text, so this
looks like an omission in the conjectured list, or else very large exceptions.

## 7. `oeis-a240562`: header misses two known terms (proved by computation; harmless)

The statement says the set `{k | k² is a tribonacci number}` is finite, and its header lists the known elements
0, 1, 2, 9. But T(16) = 3136 = 56² and T(18) = 10609 = 103², with T(0) = T(1) = 0 and T(2) = 1 as in the statement.
So 56 and 103 are also elements. This is a documentation error only; the theorem statement is unaffected. A search
of T(n) for n < 20000 finds no further squares.

## 8. `mo-435208`: degenerate formalization (proved)

Lean (`partial-results/mo-435208/`, both files compile with 0 sorry) proves two facts:

- `concl_infinite`: the conclusion set `{n | Odd n ∧ Squarefree n ∧ ¬ IsWieferich n}` is infinite *unconditionally*.
  The witnesses are `3q` for primes `q ≡ 2 (mod 3)`.
- `main_iff`: `main ↔ {p | p.Prime ∧ p ≠ 2 ∧ ¬ IsWieferich p}.Infinite`.

So the formal "yes" answer is an implication whose conclusion cannot fail. It holds exactly when its hypothesis fails,
which is the famous open question of whether there are infinitely many non-Wieferich primes (known only under abc).
The MathOverflow question's first part has the answer "no" as formalized. The statement should probably be
restated; we have not filed this.
