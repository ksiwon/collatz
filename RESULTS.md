# Verified results — headline theorem catalogue

Use the [full build](README.md#setup) to check the Lean modules.
The only `sorry` is `collatz_conjecture` itself. Most results use at most
`[propext, Classical.choice, Quot.sound]`. Results marked ★pure use only
`[propext, Quot.sound]`. Two older bounds in `CycleCF` also rely on
`Lean.ofReduceBool`. Python calculations are reported separately.

> **Scope, stated honestly.** This does **not** prove the Collatz conjecture. It
> (1) proves the conjecture *equivalent* to a cofinal mean-drift bound and to finite
> stopping times (Module RS) and confines every counterexample to slopes below
> `log₂(3 + 1/B)` given a verification floor `B` (Modules MD, RS), (2) builds the cycle
> case's Diophantine skeleton and excludes every cycle with fewer than
> `72 057 431 991` odd steps given the floor `2⁷¹` (Module CL), and (3) gives a
> **complete** elementary proof of Terras's density-1 theorem. The two walls
> (divergence = measure barrier; cycles = Baker) remain. Unproved / external inputs
> are listed in the last section.

---

## Module M1–M2 — affine envelope ⇒ conditional Case-I divergence exclusion

`Collatz/Envelope.lean` (core, no Mathlib), `Collatz/M2c.lean`, `Collatz/M2d.lean`.

| Theorem | Statement (informal) | Axioms |
|---|---|---|
| `Envelope.affine_envelope` | `ρ(V)² ≤ (7/9)²·(81/35)^(V−1)` for all `V≥1` | ★pure |
| `Envelope.prod_envelope` | product of the envelope over a block list | ★pure |
| `Envelope.prod_contracts` | below-threshold ⟹ `∏rhoNum < ∏rhoDen` | full |
| `M2c.block_ratio` | tight per-block bound `w'·rhoDen V ≤ rhoNum V·(y+1)`, all `V` (Lemma 15.1.1) | full |
| `M2d.iter_block_bound` | telescope: `w_N·∏rhoDen ≤ ∏rhoNum·w_0` | ★pure |
| `M2d.caseI_orbit` | real anchor orbit + below-threshold-for-N ⟹ `w_N < w_0` | full |
| `M2d.caseI_no_div` | below threshold **cofinally** ⟹ orbit `¬Tendsto atTop atTop` | full |
| `M2d.caseI_dichotomy` | divergent anchor orbit ⟹ eventually at/above the envelope threshold | full |

**Hypothesis (corrected 2026-11-14 — this is *not* the wall):** `caseI_no_div` assumes
`hinf`, that the mean block length dips below `V_env ≈ 1.599` infinitely often. The
finite [sampling experiment](scripts/experiments/h1_typicality.py) gives a mean
`V` of 2.00, with 0/300 random orbits below threshold at N = 600. This observation
leaves the infinite-time hypothesis open. The envelope
bounds each block by its worst case `R = 2` and so misses the contraction that comes
from `R`. The hypothesis that does capture the measure barrier is the mean-drift
condition of Modules MD / RS.

---

## Module C — cycle case (Diophantine skeleton)

`Collatz/Cycle.lean`.

| Theorem | Statement | Axioms |
|---|---|---|
| `only_trivial_1_cycle` | the only length-1 Syracuse cycle is `x=1` | full |
| `only_trivial_2_cycle` | no nontrivial length-2 cycle (`(a,b)=(2,2)⇒x=y=1`) | full |
| `cycle_needs_2S_gt_3n` | any `n`-cycle forces `3^n < 2^S` | full |
| `cycle_eq` | closed form `2^S·x₀ = 3^n·x₀ + cycAcc a n` | full |
| `cycle_diophantine` | `(2^S − 3^n)·x₀ = cycAcc a n` | full |
| `two_pow_ne_three_pow` | `2^m ≠ 3^n` (`n≥1`) | full |
| `irrational_logb_two_three` | `Irrational (Real.logb 2 3)` — **not in Mathlib** | full |
| `cycle_from_gap` | `G ≤ 2^S−3^n ⟹ G·x₀ ≤ cycAcc a n` | full |
| `cycle_min_le` | **Steiner lever:** `0<G ≤ 2^S−3^n ⟹ x₀ ≤ cycAcc a n / G` | full |
| `no_cycle_of_gap` | `G ≤ 2^S−3^n ∧ cycAcc a n < G ⟹ False` — **degenerate** (hypotheses jointly unsatisfiable for a cycle: `gap ≤ cycAcc`); kept for completeness, *not* the operative lever | full |
| `cycle_prod` | `∏(3xᵢ+1) = 2^S·∏xᵢ` (log-free multiplicative cycle identity) | full |
| `cycle_smallness` | `2^S·M^n ≤ (3M+1)^n` when all `xᵢ ≥ M` (Steiner smallness, log-free) | full |
| `cycle_gap_ineq` | **machine interface:** `3^n+G ≤ 2^S ⟹ (3^n+G)·M^n ≤ (3M+1)^n` | full |

**Open input (the wall):** an effective lower bound `G ≤ 2^S − 3^n` on the 2–3 gap
(equivalently an effective irrationality measure of `log₂3`). This is the **Baker
barrier**. The operative lever is **`cycle_min_le`** (`x₀ ≤ cycAcc/G`): an effective
`G` caps the minimal cycle element (Steiner / Simons–de Weger). The measure is known
explicitly — Rhin's linear independence measure of `{1,log2,log3}` `< 7.616`, Wu's
`μ(log3) ≤ 5.116` — and with computation excludes cycles up to length ≈ 2.17×10¹¹;
full exclusion is gated by the measure being ≈5 (vs the conjectured 2), which makes
the `x₀`-bound astronomical outside the verified range. The single genuinely new 2026
candidate to improve the measure is the **arithmetic-holonomy bounds** of
Calegari–Dimitrov–Tang (arXiv 2510.04156); their `log₂3` case is "future work".

---

## Module S — sharp Steiner extraction (★ verification machine, kernel-checked)

`Collatz/Steiner.lean`. Completes the cycle wall's *verification side* as a script:
the gap `G` (irrationality-measure input) is the **only** external research quantity;
the implication from `G` to a polynomial bound on the minimal cycle element is
entirely kernel-verified.

| Theorem | Statement | Axioms |
|---|---|---|
| `exp_sub_one_le` | `e^x − 1 ≤ x·e^x` (all `x`) | full |
| `steiner_extract` | `(3^n+G)·M^n ≤ (3M+1)^n ∧ n ≤ 3M ⟹ G·M ≤ n·3^n` (real analysis) | full |
| `cycle_steiner` | a nontrivial cycle (`xᵢ ≥ M`, `n ≤ 3M`) with gap `3^n+G ≤ 2^S` has `G·M ≤ n·3^n`, i.e. **`M ≤ n·3^n / G`** | full |
| `cycle_length_lower_bound` | **capstone:** measure exponent `κ` (`3^n ≤ G·n^κ`) + floor `V ≤ M` ⟹ **`V ≤ n^{κ+1}`** (i.e. `n ≥ V^{1/(κ+1)}`) | full |
| `no_cycle_below` | **punchline:** same inputs + `n^{κ+1} < V` ⟹ `False` — no short nontrivial cycle (`V=2⁷¹, κ=5 ⟹ n ≲ 3640` excluded) | full |

Plugging an effective measure `G ≥ 3^n/n^κ` gives the Steiner polynomial bound
`M ≤ n^{κ+1}`; with a verification floor `V ≤ M` this becomes an explicit
**cycle-length lower bound** `n ≥ V^{1/(κ+1)}` (e.g. `V = 2⁷¹, κ = 5 ⟹ n ≳ 3640`)
— the formal Simons–de Weger principle. Real-analytic core: `1+t ≤ e^t`,
`e^x−1 ≤ x·e^x`, `e^{n/3M} ≤ 3`.
**The discovery of a smaller measure (better `G`/`κ`) is the open research input;
this module verifies that any such input instantly yields a kernel-checked cycle
bound.** Numerical fits to finite sequences of linear forms cannot establish
the asymptotic estimates required by this argument.

---

## Module CW — cycle wall, reduced to ONE named hypothesis

`Collatz/CycleWall.lean`. Collapses the two abstract per-cycle inputs of
`cycle_length_lower_bound` (`hgap` + `hmeasure`) into a single global hypothesis
matching the exact shape an effective irrationality measure for `log₂3` provides.

| Theorem | Statement | Axioms |
|---|---|---|
| `not_gapMeasure_naive` | **soundness guard:** the constant-free shape `3ⁿ ≤ (2ˢ−3ⁿ)·nᵏ` is **false for every κ** (`n=1,S=2`) | full |
| `GapMeasure C κ` (def) | `∀ n≥1, S, 3ⁿ<2ˢ → 3ⁿ ≤ (2ˢ−3ⁿ)·C·nᵏ` — gap measure with constant | — |
| `cycle_length_from_measure` | `GapMeasure C κ` + floor `V` ⟹ every nontrivial cycle has `V ≤ C·n^{κ+1}` | full |
| `no_cycle_below_from_measure` | `GapMeasure C κ` + `C·n^{κ+1} < V` ⟹ `False` (no short cycle) | full |

**Correction (2026-11-13).** The original `GapMeasure κ` had no constant and no
`n ≥ 1` guard; it is unsatisfiable (`n=1, S=2 ⟹ 3 ≤ 1`), so the two theorems above
were *vacuous*. `not_gapMeasure_naive` kernel-proves this. The corrected
`GapMeasure C κ` is classically true (Rhin's explicit `|Λ| ≥ H^{-13.3}` gives e.g.
`C=3¹⁴, κ=14`; asymptotically `κ≈7`). Note: **no** `(C,κ)` excludes all cycles —
`V ≤ C·n^{κ+1}` is always satisfiable for large `n`. The measure route only ever
yields a cycle-*length* lower bound.

---

## Module CA — cycle forces a convergent-quality approximation (Baker-free)

`Collatz/CycleApprox.lean`. The *complement* of the effective-measure route: a cycle
**by itself**, with no transcendence input, pins `S/n` to `log₂3`.

| Theorem | Statement | Axioms |
|---|---|---|
| `cycle_logb_approx` | nontrivial `n`-cycle, elements `≥ M` ⟹ `0 < S/n − log₂3 ≤ 1/(3M·ln2)` | full |

Only inputs: the kernel-proved gateway `cycle_needs_2S_gt_3n` (`3ⁿ<2ˢ`, lower bound)
and multiplicative smallness `cycle_smallness` (`2ˢMⁿ≤(3M+1)ⁿ`) + `log(1+t)≤t`
(upper bound). Since Barina forces `M ≳ 2⁷¹`, this says `S/n` approximates `log₂3`
to `~2⁻⁷¹` — i.e. `S/n` is a **near-convergent** of the continued fraction of
`log₂3`. This is the Simons–de Weger entry point, **with no Baker bound**. The
remaining (open) step — "near-convergent ⟹ no cycle" — still needs the CF expansion
of `log₂3` (effective Diophantine), so it isolates the *Baker-free half* of the
cycle case rather than closing it.

## Module CF — unconditional short-cycle exclusion (★ no measure, no Baker)

`Collatz/CycleCF.lean`. Closes the step Module CA left open ("near-convergent ⟹ no
cycle") for all lengths below an explicit bound.

| Theorem | Statement | Axioms |
|---|---|---|
| `best_approx_neg` | unimodular pair `(p,q),(p',q')`, `2^p<3^q`, `3^q'<2^p'` ⟹ for `1≤n<q'`, `3ⁿ<2ˢ`: `3^q·3ⁿ ≤ 2ˢ·2^p` (best approximation, integer form) | full |
| `no_cycle_lt_of_convergents` | + one check `q'·2^p ≤ (3^q−2^p)·M` ⟹ **no** nontrivial cycle of length `n<q'` with elements `≥ M` | full |
| `no_cycle_below_397573379` | floor `2⁷¹` ⟹ no nontrivial cycle of length `n < 397 573 379` (superseded by CL) | full + `Lean.ofReduceBool` |
| `best_approx_pos` | same pair, mirrored: for `1≤n<q`, `3ⁿ<2ˢ`: `2^p'·3ⁿ ≤ 2ˢ·3^q'` | full |
| `no_cycle_lt_of_convergents_pos` | + one check `q·3^q' ≤ (2^p'−3^q')·M` ⟹ **no** nontrivial cycle of length `n<q` with elements `≥ M` | full |
| `no_cycle_below_2611084880` | floor `2⁷¹` ⟹ no nontrivial cycle of length `n < 2 611 084 880` (superseded by CL) | full + `Lean.ofReduceBool` |

Only external input: the verification floor (`∀ i, 2⁷¹ ≤ x i`). The three
big-integer facts (`2^357638239 < 3^225644606`, `3^397573379 < 2^630138897`, the
check) are `native_decide`. This replaces the (formerly vacuous) measure route as
the operative cycle bound: `n ≥ 3.9×10⁸` vs `n ≳ 10³` from `κ≈7`.

**Extension (2026-11-14).** The mirrored lemma lets `(p,q)` be a *semiconvergent*:
`4138471621/2611084880 = (357638239+6·630138897)/(225644606+6·397573379)`, still unimodular
with `630138897/397573379`. Facts by `native_decide`: `2^4138471621 < 3^2611084880`
(4.14×10⁹ bits, just under the Windows 2³²-bit limit), `3^397573379 < 2^630138897`, and
`2611084880·3^397573379 ≤ (2^630138897−3^397573379)·2^71`. Bound from this module:
`n ≥ 2.61×10⁹` (superseded by Module CL).

---

## Module CL — cycle exclusion without giant powers (★ operative cycle bound)

`Collatz/CycleLog.lean`. Replaces `native_decide` on `2^p` vs `3^q` (capped by the
platform big-integer limit) with **certified rational enclosures of `log 2`, `log 3`**.

| Theorem | Statement | Axioms |
|---|---|---|
| `log_two_enclosure`, `log_three_halves_enclosure` | `|s2 − log 2| ≤ e2`, `|s3 − log(3/2)| ≤ e3`; `s2`,`s3` Mercator partial sums in ℚ, `e2 = 2⁻⁹⁵`, `e3 ≈ 1.2×10⁻²⁹` | full |
| `best_approx_log` | unimodular pair, `p·log2 < q·log3`, `q'·log3 < p'·log2`; for `1≤n<q+q'`, `n·log3 < S·log2`: `p'·log2 − q'·log3 ≤ S·log2 − n·log3` | full |
| `cycle_log_gap_le` | cycle with elements `≥ M`: `S·log2 − n·log3 ≤ n/(3M)` | full |
| `no_cycle_lt_of_log` | + `N ≤ q+q'`, `N ≤ 3M·(p'·log2 − q'·log3)` ⟹ no cycle of length `n < N` | full |
| `no_cycle_below_71707000000` | floor `2⁷¹` ⟹ no nontrivial cycle of length `n < 71 707 000 000` | full (kernel-only since 2026-11-21) |
| `farey_gap` | `p'q − pq' = 1`, `p·n < S·q`, `n < q+q'` ⟹ `p'·n ≤ S·q'` (every slope above `p/q` with small denominator is `≥ p'/q'`) | full |
| `cycle_slope_lt` | cycle with elements `≥ M`, `(3M+1)^v < 2^u·M^v` ⟹ `v·S < u·n` (cycle slope `< log₂(3+1/M)`) | full |
| `no_cycle_lt_of_farey` | Farey pair, `q' < 3M·(p'·log2 − q'·log3)` ⟹ no cycle of length `n < q+q'` | full |
| **`no_cycle_below_72057431991`** | floor `2⁷¹` ⟹ no nontrivial cycle of length `n < 72 057 431 991` (i.e. `S ≥ 114 208 327 604` halvings) | full (kernel-only since 2026-11-21) |

Convergents used: `103768467013/65470613321` (below), `10439860591/6586818670` (above),
determinant −1. The numeric facts are inequalities between rationals of a few hundred
digits; they were `native_decide` and are now `decide +kernel` (kernel-evaluated, no
`Lean.ofReduceBool`). `n` counts odd (Syracuse) steps.

**Sharpening (2026-11-14, second pass).** `no_cycle_lt_of_log` compares the linear forms
`S·log2 − n·log3` and loses a factor `n/q'` (hence `7.1707×10¹⁰`). Comparing *slopes* via
`farey_gap` needs only `q' < 3M·β` (true with a factor 10.9 to spare) and excludes the
whole range `n < q + q' = 72 057 431 991`. This is **exactly the elementary (Eliahou-type)
bound** `S ≥ 114 208 327 604` and is the end of the road for the product bound
`2^S·M^n ≤ (3M+1)^n` at this floor: the next candidate slope `114208327604/72057431991`
is excluded only for `M > 1/(2^{P/Q} − 3) ≈ 2^71.88`. Hercher (2023, Cor. 29)
reports `n > 1.375·10¹¹` at a verified floor of `3·2⁶⁹`. The separate computation
is outside this formalisation. The corrigendum concerns the proof of Thm. 21.
See [cycle analysis](CYCLE_REVIEW_2026-12-16.md) for a separate bound on the reciprocal mean.

---

## Module D — drift contraction (★ divergence-side conditional capstone)

`Collatz/Drift.lean`. The dual of the cycle wall: a trajectory diverges only if
its 2-adic drift stays small. Built on the non-periodic telescoping identity
`Cycle.cycle_equation` (`2^{S_m}·x_m = 3^m·x₀ + cycAcc a m`).

| Theorem | Statement | Axioms |
|---|---|---|
| `cycAcc_le_of_drift` | drift `aᵢ ≥ 2` ⟹ `cycAcc a m ≤ 2^{S_m}` | full |
| `drift_pow` | drift `aᵢ ≥ 2` ⟹ `3^m ≤ 2^{S_m}` (mean drift `≥ 2 > log₂3`) | full |
| `traj_contraction` | drift ⟹ `2^{S_m}·x_m ≤ 3^m·x₀ + 2^{S_m}` | full |
| `traj_bounded` | **no divergence:** drift ⟹ `x_m ≤ x₀ + 1` (trajectory bounded) | full |
| `traj_reaches_one_of_drift` | drift + `3^m·x₀ < 2^{S_m}` + `x_m > 0` ⟹ `x_m = 1` | full |
| `reaches_one_under_global_drift` | global drift (`aᵢ ≥ 2` ∀i) + positivity ⟹ `∃ m, x_m = 1` (reaches 1) | full |
| `trajectory_trichotomy` | every trajectory: reaches 1 ∨ bounded-nonterminating (cycle) ∨ `Diverges` | full |
| `drift_resolution` | **unifying capstone:** global drift collapses the trichotomy to branch 1 — `(∃ m, x_m = 1) ∧ ¬ Diverges x` | full |

**Hypothesis (corrected 2026-11-14 — too strong to be the wall):** the per-step drift
`aᵢ ≥ 2` for *every* `i` holds essentially only on the orbit of `1`, and
`trajectory_trichotomy` is the propositional tautology `P ∨ (¬P ∧ ¬D) ∨ D`. The
implication **drift ⟹ bounded / reaches 1** is kernel-verified but is superseded by
Module MD, which uses the *mean* drift (equivalent to reaching 1) and proves the
trichotomy with real content.

---

## Module M3 — Terras density-1 theorem (★ COMPLETE, barrier-free)

`Collatz/Terras.lean`. Shortcut map `T n = n/2` (even) `| (3n+1)/2` (odd).

| Theorem | Statement | Axioms |
|---|---|---|
| `step_two` | `2·T n = 3^{n%2}·n + n%2` | ★pure |
| `terras_encoding` | `2^k·T^[k]n = 3^{#odd}·n + terrasC n k` | full |
| `parity_periodic` + `parity_inj` | Terras bijection `ℤ/2^k ≅ {0,1}^k` | full |
| `card_oddSteps_eq_choose` | `#{r<2^k : #odd = j} = C(k,j)` (exact binomial) | full |
| `binom_var` | `Σ(2j−k)²·C(k,j) = k·2^k` (exact variance) | full |
| `binom_chebyshev` | `(Σ_{|2j−k|≥d}C(k,j))·d² ≤ k·2^k` (concentration) | full |
| `density_concentration` | `#{r<2^k : |2·#odd−k|≥d}·d² ≤ k·2^k` | full |
| `drops` | below threshold ∧ `n≥3^k` ⟹ `T^[k]n < n` | full |
| **`density_one_limit`** | **∀ε>0 ∃K ∀k≥K, non-dropping fraction `< ε`** | full |

**No open input — complete.** `density_one_limit` is Terras/Everett (1976/77):
*almost every integer falls below itself*, here fully machine-verified by
elementary means (Chebyshev; no probability-measure framework, no Mathlib
Chernoff). This is a real classical Collatz theorem, barrier-free.

---

## Module DD — divergence-side drop-count (★ the "almost all" family, sharpened)

`Collatz/Density.lean`. Takes the *complement* of `density_one_limit`: a positive,
`→1` lower bound on the count of integers that DO drop.

| Theorem | Statement | Axioms |
|---|---|---|
| `window_card_split` | droppers + non-droppers `= 2ᵏ` in a window | full |
| `drop_frac_lower` | dropping fraction `≥ 1 − k/d²` (complement of `window_drop_frac`) | full |
| `density_one_drop_limit` | `∀ε>0 ∃K ∀k≥K`, dropping fraction `> 1 − ε` | full |

This is the formalizable, kernel-checked core shared by the whole **divergence-side
"almost all" family**: Terras–Everett density-1 (have it), Korec (`θ>log3/log4≈0.7924`),
Applegate–Lagarias `x^{0.81}` / **Krasikov–Lagarias `x^{0.84}`** (unconditional
positive-exponent counts of `n` reaching 1), Tao 2019 (log-density almost-bounded).
All prove *almost-all / positive-count*; **none crosses to "all"** — that is the
measure barrier.

**2026 survey verdict (divergence wall).** No surveyed technique breaks it:
- harmonic / 2-adic **transfer operator** is rank-1 with subdominant eigenvalue `0`
  (ergodic) — yields density-1 but provably *cannot* remove the measure-zero
  exceptional set: it **restates** the barrier;
- **near-conjugacy to a circle rotation** (arXiv 2601.04289) is only *approximate*;
- thermodynamic-entropy / spectral-calculus preprints isolate "mechanisms to be
  ruled out" = the barrier, not a closure;
- the several non-peer-reviewed **"complete proofs"** (Medium "SNSFL", preprints.org
  Isabelle, an April-2026 "zero-sorry" Lean claim, SSRN) are unverified and treated
  as flawed-until-refereed.

So the honest divergence-side deliverable is this sharpened count, **not** a closure.

---

## Module MD — mean-drift resolution (★ correct divergence-side statement)

`Collatz/MeanDrift.lean`. Trajectory `3x_i+1 = 2^{a_i}x_{i+1}`, `S_m = Σ_{i<m} a_i`;
`(u,v,M)` admissible if `(3M+1)^v < 2^u·M^v` (i.e. `u/v > log₂(3+1/M)`).

| Theorem | Statement | Axioms |
|---|---|---|
| `window_bound` | `x_i ≥ M` for `i ≥ K` ⟹ `x_{K+m}·2^{S_{K+m}}·M^m ≤ (3M+1)^m·x_K·2^{S_K}` | full |
| `mean_drift_returns` | admissible `(u,v,M)`, `v·S_m ≥ u·m` cofinally ⟹ `x_i < M` infinitely often | full |
| `reaches_one_iff_mean_drift` | odd trajectory: reaches 1 ⟺ `6·S_m ≥ 11·m` cofinally | full |
| `mean_drift_lt_of_tendsto`, `mean_drift_lt_of_diverges` | `x → ∞` (odd: unbounded) ⟹ `v·S_m < u·m` eventually; instances `S_m/m < 8/5`, `< 27/17 ≈ 1.5882` | full |
| `odd_part_unique`, `eventually_periodic_of_bounded`, `tendsto_of_diverges` | determinism of odd trajectories; bounded ⟹ eventually periodic; unbounded ⟹ tends to ∞ | full |
| `trichotomy_tendsto` | odd trajectory: reaches 1 ∨ (never 1 ∧ eventually periodic) ∨ tends to ∞ | full |
| `exists_admissible` | `3^v < 2^u` ⟹ `∃ M ≥ 1, (3M+1)^v < 2^u·M^v` (every slope above `log₂3` is admissible) | full |
| **`mean_drift_limsup_of_tendsto`** | `x → ∞` ⟹ for **every** `u/v` with `3^v < 2^u`: `v·S_m < u·m` eventually, i.e. `limsup S_m/m ≤ log₂3` | full |
| `mean_drift_lt_of_eventually_ge` | `x_i ≥ M` eventually, `(u,v,M)` admissible ⟹ `v·S_m < u·m` eventually | full |

`Drift.lean` needs `a_i ≥ 2` for **every** step, and `M2d.caseI_no_div` needs the
mean block length to fall below the threshold infinitely often. The mean-drift hypothesis is
satisfied by every orbit that reaches 1 and is *equivalent* to reaching 1. Given a verification
floor, `Resolution.counterexample_drift_of_floor` confines every counterexample to slopes
`< log₂(3+1/B)`; for `B = 2⁷¹` that is `< log₂3 + 2⁻⁷²`.

---

## Module RS — sound reductions of the conjecture (★ replaces a vacuous one)

`Collatz/Resolution.lean`. `T` = shortcut map, `E_k(n)` = `oddSteps k n`.

| Theorem | Statement | Axioms |
|---|---|---|
| `not_T_descent` | `¬ ∀ n>1, T n < n` (`T 3 = 5`) — the hypothesis of `Reduction.collatz_of_T_descent` is false, that theorem is vacuous | full |
| `T_stopping_iff`, `collatz_of_T_stopping` | (`T` reaches 1 from all `n>0`) ⟺ (`∀ n>1 ∃ k, T^[k] n < n`); either ⟹ `∀ n>0, ReachesOne n` | `[propext, Quot.sound]` |
| `T_mean_drift_returns` | admissible `(u,v,M)`, `u·E_k(n) ≤ v·k` cofinally ⟹ `T^[i] n < M` infinitely often | full |
| `T_reaches_one_iff_mean_drift` | `n>0`: `T` reaches 1 from `n` ⟺ `11·E_k(n) ≤ 6·k` cofinally | full |
| `collatz_of_mean_drift` | (`∀ n>0`, `11·E_k(n) ≤ 6·k` cofinally) ⟹ `∀ n>0, ReachesOne n` | full |
| `T_reaches_one_iff_reachesOne` | `n>0`: `T` reaches 1 from `n` ⟺ `ReachesOne n` (classic map) | full |
| **`collatz_iff_mean_drift`** | **(`∀ n>0, ReachesOne n`) ⟺ (`∀ n>0`, `11·E_k(n) ≤ 6·k` cofinally)** — the conjecture, as stated in `Basic.lean`, is equivalent to a mean-drift bound | full |
| **`collatz_iff_T_stopping`** | **(`∀ n>0, ReachesOne n`) ⟺ (`∀ n>1 ∃ k, T^[k] n < n`)** | `[propext, Quot.sound]` |
| **`counterexample_drift_of_floor`** | if every `0<m<B` reaches 1 and `n>0` does not, then for every admissible `(u,v,M)`, `M ≤ B`: `v·k < u·E_k(n)` for all large `k` (slope `k/E_k < u/v`); covers divergent **and** cyclic counterexamples | full |
| `mean_drift_density` | `11d ≤ k` ⟹ `#{r<2^k : 11·E_k(r) > 6k}·d² ≤ k·2^k` (almost-all version) | full |

---

## Visits to an initial interval along one orbit

[OrbitVisits.lean](Collatz/OrbitVisits.lean) proves `orbit_visits` and
`summable_orbit_reciprocal`. For an injective shortcut trajectory y, every finite
set of times with yᵢ < 32^l has size at most 12·29^l. Summing by bands gives
∑ 1/yᵢ ≤ 3712. Both theorems use only propext, Classical.choice and Quot.sound.
The proof counts words of length 5l with at least 3l odd steps using weights
3 and 2. Every other start below 32^l lands below 32^(l−1) for l ≥ 25.
A fixed time shift preserves distinct indices. No assumption on the spacing
of visits is needed. The result leaves existence of such a trajectory open.

[OrbitLog.lean](Collatz/OrbitLog.lean) now proves a necessary condition for
divergence. For a positive injective shortcut orbit, let Dₖ = Eₖ ln 3 − k ln 2,
where Eₖ counts odd inputs to T at times 0 through k−1. Then ln yₖ − Dₖ converges to
ln x + ∑ (yᵢ mod 2) ln(1 + 1/(3yᵢ)). In particular Dₖ → +∞. The error in
the log increment on [k,k+m] tends to zero uniformly in m. Build with
`lake build Collatz.OrbitLog`. The log identity, summability, limit, uniform
estimate and divergence of Dₖ all use only the three standard axioms.

### Odd-time logarithmic gap

[OddOrbitLog.lean](Collatz/OddOrbitLog.lean) transfers these results to an
odd orbit satisfying 3xᵢ + 1 = 2^aᵢ xᵢ₊₁. At Sₘ = ∑_{i<m} aᵢ shortcut steps the
value is xₘ and the number of odd inputs is m. Thus Gₘ = m ln 3 − Sₘ ln 2
is exactly the shortcut drift at that time. For an injective odd orbit,
ln xₘ − Gₘ has a finite limit. The gap tends to +∞ exactly for unbounded
orbits and to −∞ for bounded orbits. This leaves both the existence of
unbounded orbits and that of nontrivial cycles unresolved.

Build with `lake build Collatz.OddOrbitLog`. The seven printed axiom lists
contain only propext, Classical.choice and Quot.sound.

### Records on the odd orbit

[OddRecords.lean](Collatz/OddRecords.lean) proves that on an unbounded odd
orbit, at every strict record m,

    Gₘ ≥ (ln 32 / ln 29) (ln(m+1) − ln 348) − ln x₀ − 3712/3.

Indeed the first m+1 odd times are distinct, so the visit bound implies
m+1 ≤ 12·29^l if xₘ < 32^l. Taking l = 1 + floor(log₃₂ xₘ) gives the
coefficient ln 32 / ln 29 ≈ 1.029234. In particular Gₘ − ln(m+1) is
arbitrarily large at arbitrarily late records. The converse also holds.
This criterion does not establish an upper bound for Gₘ. Build with
`lake build Collatz.OddRecords`. The nine printed axiom lists contain
only propext, Classical.choice and Quot.sound.

The separate [cycle calculation](CYCLE_REVIEW_2026-12-16.md) bounds the
normalized reciprocal mean by 0.614910911 at floor 2⁷¹. It uses integer and
rational Python computations outside Lean.

[DivergenceObstruction.lean](Collatz/DivergenceObstruction.lean) proves that
arbitrarily long strictly increasing prefixes exist, with a different seed for each length.
[ShortBlock.lean](Collatz/ShortBlock.lean) gives an exact 34-step obstruction to a proposed
local reciprocal estimate. Build all three using
`lake build Collatz.OrbitVisits Collatz.DivergenceObstruction Collatz.ShortBlock`.

## Module KL — Krasikov–Lagarias density exponent (integer check at level 19, outside Lean)

Independent recomputation of the Krasikov–Lagarias linear-program family `L_k^NT(λ)`
([Krasikov–Lagarias](https://arxiv.org/abs/math/0205002), Thm 2.2 and proof of Thm 6.1).
For a positive feasible `c` at `λ`, fixed positive `a ≢ 0 (mod 3)` and any `γ < log₂ λ`,
one has `π_a(x) ≥ x^γ` for large `x` (`π_a` counts `n ≤ x` whose orbit hits `a`).
Feasibility ⇔ `∃ c ≥ 1, c ≤ F_λ(c)` with
`F_λ(c)_m = λ⁻²·c_{4m} + [m≡2 (9)] λ^{α−2}·min_lifts c_{(4m−2)/3} + [m≡8 (9)] λ^{α−1}·min_lifts c_{(2m−1)/3}`,
`m ≡ 2 (mod 3)` mod `3^k`, `α = log₂3`. Solved by damped log-domain power iteration + secant in `λ`,
warm-started from the lifted level-(k−1) solution (`scripts/kl_solve.py`); every certificate
re-checked by a separate residue-level script (`scripts/kl_check.py`).

| k | classes 3^(k−1) | trial λ | log₂λ | min RHS/LHS | C_max |
|---|---|---|---|---|---|
| 11 (K–L 2003) | 59 049 | 1.7922277 | 0.84175 | 1.0000011 | 98.40 |
| 12 | 177 147 | 1.8064206 | 0.85313 | 1.0000010 | 146.96 |
| 13 | 531 441 | 1.8188207 | 0.86300 | 1.0000010 | 223.52 |
| 14 | 1 594 323 | 1.8307694 | 0.87245 | 1.0000009 | 339.25 |
| 15 | 4 782 969 | 1.8419655 | 0.88125 | 1.0000009 | 516.31 |
| 16 | 14 348 907 | 1.8522319 | 0.88926 | 1.0000009 | 793.04 |
| 17 | 43 046 721 | 1.8616859 | 0.89661 | 1.0000008 | 1207.41 |
| 18 | 129 140 163 | 1.8703223 | 0.90329 | 1.0000007 | 1834.74 |
| 19 | 387 420 489 | 1.8783104 | 0.90943 | 1.0000007 | 2782.55 |

The table records the floating-point search. The independent integer checks below
use λ = 2^(8626/9485) ≈ 1.878310994185. Only level 19 has this separate check.

```sh
python -m pip install numpy
# Optional if you already have a candidate vector. Generates levels 13 through 19.
python scripts/kl_solve.py 13 19 1.8188
python scripts/kl_check_exact.py scripts/c_19.npy
python scripts/kl_index_check.py scripts/c_19.npy
```

The solver writes `c_k.npy` files under `scripts/` and can take several hours.
Level 19 alone occupies 3.1 GB. Generated vectors are excluded from Git.
For an existing vector, pass its path directly to both checkers. Floating-point
searches can yield different candidates. The hash and slack below refer to
the vector used for the reported run.

The binary64 vector (SHA-256 `f8bba002b8be7effbd7f5e02bb59a9c97884be719afa51c4d817c947c8f0939b`)
defines new witness numerators floor(2²⁴ cᵐ). The lower weight numerators for
(1/4, 3/4, 3/2)^(8626/9485) are (19021505, 51660203, 97033927) over 2²⁶.
Exact power comparisons certify rounding. All signed terms and both possible
positive sums are bounded by 4096·2²⁴·(19021505+97033927) < 2⁶³.
One program computes residue representatives directly. With m=3i+2, i=3j+r,
the other uses base index 4i+2 modulo 3¹⁸ and lift indices 4j (r=0) or 2j+1
(r=2) modulo 3¹⁷. Both checked **387,420,489 rows**. Minimum slack is
169547896/2⁵⁰ at m=987801476. Use `--fraction 2159 2374` for the earlier check.
No priority claim is made.

* **Consequence.** One counterexample forces ≥ X^0.90943595 counterexamples
  up to X for all sufficiently large X, since 0.90943595 < 8626/9485.
* **Observation:** `1 − γ_k` shrinks by a factor ≈ 0.93 per level for k = 9..19
  (consistent with the Applegate–Lagarias conjecture `λ_k → 2`); at that rate γ = 0.99 needs k ≈ 50,
  out of reach of brute force (k = 19 took ≈ 8 GB RAM and 2.7 h wall time on a busy machine; k = 20 needs ≈ 20 GB).

## The two walls (confirmed across arXiv + viXra + 2026 AI)

- **Divergence** — measure barrier (Tao 2019). **No surviving 2026 thread.**
  Stochastic/density models (Chang 2603.11066; viXra) give *almost all*, not all;
  spectral-gap "proofs" assume the gap (circular); "fresh-bits" arguments are
  vacuous against divergence (fixed-precision bound, but divergence escapes every
  precision). AI (AlphaProof Nexus) solved only non-barrier problems.
- **Cycles** — Baker barrier. One genuine new thread: arithmetic-holonomy bounds
  (CDT 2025), not yet realized for `log₂3`. Otherwise incremental (Hercher m≤91).

Verdict: of the two walls, **only the cycle wall has an in-principle path**
(holonomy ⇒ `log₂3` ⇒ the `cycle_from_gap` slot). The divergence wall has none.

---

## Open questions and external inputs (updated 2026-12-16)

1. **The conjecture** — `Collatz.collatz_conjecture` is the only `sorry`. Kernel-checked
   equivalents: `collatz_iff_mean_drift`, `collatz_iff_T_stopping`.
2. **No divergent orbit.** Proved: a divergent orbit has `limsup S_m/m ≤ log₂3`
   (`mean_drift_limsup_of_tendsto`). Not proved: that no orbit does this.
3. **No nontrivial cycle.** Proved (given the floor): none with `n < 72 057 431 991` odd
   steps; any cycle has slope in `(log₂3, log₂(3+2⁻⁷¹))`. Not proved: all `n`. The
   product-bound method ends here. Hercher’s Cor. 29 (`n > 1.375·10¹¹`) and the
   Simons–de Weger / Hercher `m`-cycle results (`m ≤ 91`, Baker-type) are not formalised.
4. **External input: the verification floor** (every `n < 2⁷¹` reaches 1; Barina 2025) is a
   *hypothesis* of `no_cycle_below_*` (`hxM`) and of `counterexample_drift_of_floor`
   (`hfloor`). It is not re-verified here.
5. **Effective irrationality measure of `log₂3`** (`GapMeasure C κ`, Baker/Rhin) — a named
   hypothesis of Module CW; true classically, not in Mathlib, not formalised.
6. **Krasikov–Lagarias exponent** (Module KL). The published theorem and the
   two integer checks of the level-19 witness remain outside Lean.
7. **`native_decide`** (`Lean.ofReduceBool`) is trusted **only in `CycleCF`**
   (`no_cycle_below_397573379`, `no_cycle_below_2611084880`; 6 uses; not imported by any
   other module, superseded by `CycleLog.no_cycle_below_72057431991`). As of 2026-11-21
   `CycleLog`'s rational checks and `Envelope.envelope_checked_200` use `decide +kernel`
   (kernel-evaluated). Verified by build: `no_cycle_below_72057431991` and
   `no_cycle_below_71707000000` depend on `[propext, Classical.choice, Quot.sound]` only;
   `envelope_checked_200` on no axioms.
   **Kernel trust (added 2026-11-21):** toolchain is Lean v4.15.0; the kernel soundness
   bug lean4#14576 (fixed in v4.32.2; reachable only via metaprograms per the release
   notes/postmortem; advisory lists ≤ v4.31.0 as affected) is assumed to apply to it.
   No metaprograms in this development (grep), so not expected to be reachable; no
   independent re-check (lean4checker/nanoda) and no toolchain upgrade done. See README
   "Trusted base".
8. Hypotheses that are *not* walls (do not build on them): `M2d` `hinf`, `Drift` `aᵢ ≥ 2`,
   `Reduction.collatz_of_T_descent` (false hypothesis, see `not_T_descent`).
