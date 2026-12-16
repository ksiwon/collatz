import Collatz.Steiner

/-!
# The cycle wall, reduced to a single named hypothesis

`Steiner.cycle_length_lower_bound` takes *two* abstract per-cycle inputs — a gap
witness `hgap : 3ⁿ + G ≤ 2ˢ` and a measure `hmeasure : 3ⁿ ≤ G·nᵏ`.  Here we
collapse them into **one** global hypothesis `GapMeasure κ` that matches, exactly,
the shape an effective irrationality / linear-independence measure for `log₂ 3`
provides; everything else (the existence of the gap `3ⁿ < 2ˢ`) is supplied by the
kernel-proved gateway `Cycle.cycle_needs_2S_gt_3n`.

The upshot (`cycle_length_from_measure`, `no_cycle_below_from_measure`): **the
entire cycle case of Collatz reduces to producing one number `κ` with
`GapMeasure κ`.**

## Status of `GapMeasure κ` (2026)

* It is **known unconditionally** for a fixed `κ ≈ 7`: Rhin's linear-independence
  measure of `{1, log 2, log 3}` below `7.616` (Rhin 1987) and Wu's
  `μ(log 3) ≤ 5.116` (Wu 2014) both yield an effective `2`–`3` gap bound
  `2ˢ − 3ⁿ ≥ 3ⁿ / nᵏ` of this fixed-exponent form.  It is *classical* mathematics,
  merely not in Mathlib (it needs Padé approximants / `p`-adic analysis).
* With `κ ≈ 7` and the Barina verification floor `V ≈ 2⁷¹`, the resulting bound
  `n ≥ V^{1/(κ+1)}` only excludes cycles up to `n ≈ 10³` — far weaker than the
  `n ≳ 10¹¹` from Hercher's `m ≥ 92` plus continued fractions.  The exponent `κ`
  is the bottleneck.
* The conjectural truth is `μ(log₂ 3) = 2`, i.e. `κ = 1`, which would give
  `n ≥ √V ≈ 2³⁵` — strong.  Shrinking `κ` toward `1` is precisely the goal of the
  **arithmetic-holonomy** programme of Calegari–Dimitrov–Tang
  (arXiv:2510.04156, 2025); their `log₂ 3` / multiplicative-group case is
  explicitly deferred to future work.

So this file pins the cycle wall to a single, named, currently-open-in-Mathlib
(but classically-true) quantity, and isolates exactly the input the 2026 frontier
is trying to improve.
-/

namespace Collatz

open Finset

/-- **Soundness guard.**  The constant-free shape `3ⁿ ≤ (2ˢ−3ⁿ)·nᵏ` (the original
definition of `GapMeasure`) is **false for every `κ`**: `n = 1, S = 2` gives
`3 ≤ 1`.  A hypothesis of that shape is unsatisfiable, so any theorem assuming it
is vacuous.  The corrected `GapMeasure C κ` below carries the multiplicative
constant and the `1 ≤ n` guard that the literature bounds actually have. -/
theorem not_gapMeasure_naive (κ : ℕ) :
    ¬ (∀ n S : ℕ, 3 ^ n < 2 ^ S →
        (3 : ℝ) ^ n ≤ ((2 ^ S - 3 ^ n : ℕ) : ℝ) * (n : ℝ) ^ κ) := by
  intro h
  have h12 := h 1 2 (by norm_num)
  norm_num at h12

/-- **The single external input the cycle case needs.**  An effective `2`–`3` gap
measure with constant `C` and exponent `κ`: for `n ≥ 1`, whenever `3ⁿ < 2ˢ`, the
gap is at least `3ⁿ / (C·nᵏ)`.

This is the fixed-exponent (irrationality-measure) shape.  It is classically true:
Rhin's explicit bound `|u₀ + u₁ log 2 + u₂ log 3| ≥ H^{-13.3}` (1987) gives it with
e.g. `C = 3¹⁴, κ = 14`; the asymptotic measures (Rhin `7.616`, Wu `5.116`) give
smaller `κ` with a larger, effectively computable `C`. -/
def GapMeasure (C κ : ℕ) : Prop :=
  ∀ n S : ℕ, 1 ≤ n → 3 ^ n < 2 ^ S →
    (3 : ℝ) ^ n ≤ ((2 ^ S - 3 ^ n : ℕ) : ℝ) * ((C : ℝ) * (n : ℝ) ^ κ)

/-- **Cycle-length lower bound from one measure.**  Given `GapMeasure C κ` and a
verification floor `V` (all cycle elements `≥ V`), every nontrivial Syracuse
`n`-cycle (with `n ≤ 3M`) satisfies `V ≤ C·n^{κ+1}`. -/
theorem cycle_length_from_measure (C κ V : ℕ) (hmeas : GapMeasure C κ)
    (n : ℕ) (x a : ℕ → ℕ) (M : ℕ)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hnM : n ≤ 3 * M) (hV : V ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    (V : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (κ + 1) := by
  have hgt : 3 ^ n < 2 ^ (∑ j ∈ Finset.range n, a j) :=
    Cycle.cycle_needs_2S_gt_3n n hn x a hpos hstep hper
  have hgap : 3 ^ n + (2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n)
      ≤ 2 ^ (∑ j ∈ Finset.range n, a j) := by omega
  have hmeasure := hmeas n (∑ j ∈ Finset.range n, a j) hn hgt
  have hsteiner : ((2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n : ℕ) : ℝ) * M ≤ n * 3 ^ n :=
    cycle_steiner n x a M (2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n) hM hn hnM hpos hxM
      hstep hper hgap
  have hGpos : (0 : ℝ) < ((2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n : ℕ) : ℝ) := by
    have : 0 < 2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n := Nat.sub_pos_of_lt hgt
    exact_mod_cast this
  generalize ((2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n : ℕ) : ℝ) = G
    at hmeasure hsteiner hGpos
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hVM : (V : ℝ) ≤ (M : ℝ) := by exact_mod_cast hV
  have h1 : G * V ≤ G * ((C : ℝ) * (n : ℝ) ^ (κ + 1)) := by
    calc G * V ≤ G * M := mul_le_mul_of_nonneg_left hVM hGpos.le
      _ ≤ n * 3 ^ n := hsteiner
      _ ≤ n * (G * ((C : ℝ) * (n : ℝ) ^ κ)) := mul_le_mul_of_nonneg_left hmeasure hnpos.le
      _ = G * ((C : ℝ) * (n : ℝ) ^ (κ + 1)) := by ring
  exact le_of_mul_le_mul_left h1 hGpos

/-- **No short cycle, from one measure.**  Under `GapMeasure C κ` and floor `V`,
there is no nontrivial Syracuse cycle whose length satisfies `C·n^{κ+1} < V`.
(For the measure-free, unconditional version see `Collatz/CycleCF.lean`.) -/
theorem no_cycle_below_from_measure (C κ V : ℕ) (hmeas : GapMeasure C κ)
    (n : ℕ) (x a : ℕ → ℕ) (M : ℕ)
    (hn : 1 ≤ n) (hM : 1 ≤ M) (hnM : n ≤ 3 * M) (hV : V ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (hshort : (C : ℝ) * (n : ℝ) ^ (κ + 1) < V) : False := by
  have hge : (V : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ (κ + 1) :=
    cycle_length_from_measure C κ V hmeas n x a M hn hM hnM hV hpos hxM hstep hper
  linarith

end Collatz

#print axioms Collatz.not_gapMeasure_naive
#print axioms Collatz.cycle_length_from_measure
#print axioms Collatz.no_cycle_below_from_measure
