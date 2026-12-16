import Collatz.Cycle

/-!
# A nontrivial cycle forces a convergent-quality approximation of `log₂ 3`
  (Baker-free — the Simons–de Weger continued-fraction entry point)

The cycle wall's *effective* side (`CycleWall.GapMeasure`) needs a Baker / holonomy
lower bound on the `2`–`3` gap.  This file develops the **complementary, fully
elementary** constraint: a cycle, by itself, pins `S/n` to `log₂ 3` with quality
`O(1/M)`.  Concretely, for a Syracuse `n`-cycle with minimal element `≥ M`,

        0  <  S/n − log₂ 3  ≤  1 / (3M·ln 2),        S = Σ aᵢ .

Since the Barina verification forces `M ≳ 2⁷¹`, this says `S/n` over-approximates
`log₂ 3` to within `~2⁻⁷¹` — i.e. `S/n` must be a *near-convergent* of the
continued fraction of `log₂ 3`.  This is exactly the Simons–de Weger mechanism
(admissible cycle lengths = denominators of convergents of `log₂ 3`), here reduced
to a kernel-checked inequality with **no transcendence input** — only the cycle's
own multiplicative smallness (`cycle_smallness`) and gateway (`cycle_needs_2S_gt_3n`).

The remaining (open) step — turning "near-convergent" into "no cycle" — still needs
the continued-fraction expansion of `log₂ 3` (an effective Diophantine input), so
this does not close the cycle case; it isolates the *Baker-free half* of it.
-/

namespace Collatz.Cycle

open Real

/-- **Convergent-quality approximation forced by a cycle.**  For a Syracuse
`n`-cycle (`3xᵢ+1 = 2^{aᵢ}x_{i+1}`, cyclic) with every element `≥ M ≥ 1`, the ratio
`S/n` (`S = Σaᵢ`) over-approximates `log₂ 3`:
`0 < S/n − log₂3 ≤ 1/(3M·ln2)`.  Elementary: the lower bound is the gateway
`3ⁿ < 2ˢ`; the upper bound is the multiplicative smallness `2ˢ·Mⁿ ≤ (3M+1)ⁿ` plus
`log(1+t) ≤ t`. -/
theorem cycle_logb_approx (n : ℕ) (x a : ℕ → ℕ) (M : ℕ)
    (hn : 1 ≤ n) (hM : 1 ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    0 < ((∑ j ∈ Finset.range n, a j : ℕ) : ℝ) / n - Real.logb 2 3
    ∧ ((∑ j ∈ Finset.range n, a j : ℕ) : ℝ) / n - Real.logb 2 3
        ≤ 1 / (3 * (M : ℝ) * Real.log 2) := by
  set S := ∑ j ∈ Finset.range n, a j with hSdef
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlogb2 : Real.logb 2 2 = 1 := by rw [← Real.log_div_log]; exact div_self hlog2.ne'
  -- lower bound: 3^n < 2^S  ⟹  n·logb 2 3 < S
  have hgt : 3 ^ n < 2 ^ S := cycle_needs_2S_gt_3n n hn x a hpos hstep hper
  have hgtR : (3 : ℝ) ^ n < (2 : ℝ) ^ S := by exact_mod_cast hgt
  have hlow : (n : ℝ) * Real.logb 2 3 < (S : ℝ) := by
    have h1 : Real.logb 2 ((3 : ℝ) ^ n) < Real.logb 2 ((2 : ℝ) ^ S) :=
      Real.logb_lt_logb (by norm_num) (by positivity) hgtR
    rw [Real.logb_pow, Real.logb_pow, hlogb2, mul_one] at h1
    linarith [h1]
  -- upper bound: 2^S·M^n ≤ (3M+1)^n  ⟹  2^S ≤ (3+1/M)^n  ⟹  S ≤ n·logb 2 (3+1/M)
  have hsmall := cycle_smallness n x a M hM hpos hxM hstep hper
  have hsmallR : (2 : ℝ) ^ S * (M : ℝ) ^ n ≤ (3 * (M : ℝ) + 1) ^ n := by exact_mod_cast hsmall
  have hMn : (0 : ℝ) < (M : ℝ) ^ n := by positivity
  have h2S : (2 : ℝ) ^ S ≤ (3 + 1 / (M : ℝ)) ^ n := by
    have e : (3 * (M : ℝ) + 1) ^ n = ((3 + 1 / (M : ℝ)) * (M : ℝ)) ^ n := by
      congr 1; field_simp
    rw [e, mul_pow] at hsmallR
    exact le_of_mul_le_mul_right hsmallR hMn
  have hpos31M : (0 : ℝ) < 3 + 1 / (M : ℝ) := by positivity
  have hup : (S : ℝ) ≤ (n : ℝ) * Real.logb 2 (3 + 1 / (M : ℝ)) := by
    have h1 : Real.logb 2 ((2 : ℝ) ^ S) ≤ Real.logb 2 ((3 + 1 / (M : ℝ)) ^ n) := by
      gcongr <;> first | exact h2S | norm_num | positivity
    rw [Real.logb_pow, Real.logb_pow, hlogb2, mul_one] at h1
    exact h1
  -- logb 2 (3+1/M) = logb 2 3 + logb 2 (1 + 1/(3M))
  have hsplit : Real.logb 2 (3 + 1 / (M : ℝ))
      = Real.logb 2 3 + Real.logb 2 (1 + 1 / (3 * (M : ℝ))) := by
    rw [show (3 : ℝ) + 1 / (M : ℝ) = 3 * (1 + 1 / (3 * (M : ℝ))) from by field_simp; ring]
    rw [Real.logb_mul (by norm_num) (ne_of_gt (by positivity))]
  -- logb 2 (1+1/(3M)) ≤ (1/(3M))/log 2
  have hlogb1t : Real.logb 2 (1 + 1 / (3 * (M : ℝ))) ≤ (1 / (3 * (M : ℝ))) / Real.log 2 := by
    have hpt : (0 : ℝ) < 1 + 1 / (3 * (M : ℝ)) := by positivity
    have hlog := Real.log_le_sub_one_of_pos hpt
    have ht : Real.log (1 + 1 / (3 * (M : ℝ))) ≤ 1 / (3 * (M : ℝ)) := by linarith
    rw [← Real.log_div_log, div_le_div_iff₀ hlog2 hlog2]
    nlinarith [ht, hlog2]
  -- assemble the upper bound
  have hUP : ((S : ℝ) / n - Real.logb 2 3) ≤ 1 / (3 * (M : ℝ) * Real.log 2) := by
    have h2 : (S : ℝ) / n ≤ Real.logb 2 3 + (1 / (3 * (M : ℝ))) / Real.log 2 := by
      rw [div_le_iff₀ hnpos]
      calc (S : ℝ) ≤ (n : ℝ) * Real.logb 2 (3 + 1 / (M : ℝ)) := hup
        _ = (n : ℝ) * (Real.logb 2 3 + Real.logb 2 (1 + 1 / (3 * (M : ℝ)))) := by rw [hsplit]
        _ ≤ (n : ℝ) * (Real.logb 2 3 + (1 / (3 * (M : ℝ))) / Real.log 2) := by
              apply mul_le_mul_of_nonneg_left _ hnpos.le; linarith [hlogb1t]
        _ = (Real.logb 2 3 + (1 / (3 * (M : ℝ))) / Real.log 2) * n := by ring
    have he : (1 / (3 * (M : ℝ))) / Real.log 2 = 1 / (3 * (M : ℝ) * Real.log 2) := by
      rw [div_div]
    linarith [h2, he.le, he.ge]
  -- assemble the lower bound
  have hLOW : 0 < (S : ℝ) / n - Real.logb 2 3 := by
    rw [sub_pos, lt_div_iff₀ hnpos]
    linarith [hlow]
  exact ⟨hLOW, hUP⟩

end Collatz.Cycle

#print axioms Collatz.Cycle.cycle_logb_approx
