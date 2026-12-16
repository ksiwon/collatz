import Collatz.Cycle

/-!
# Sharp Steiner extraction: gap lower bound ⟹ minimal element is small

This completes the *verification side* of the cycle wall as a kernel-checked
script.  `Cycle.cycle_gap_ineq` turns any effective gap lower bound
`3^n + G ≤ 2^S` into the constraint `(3^n + G)·M^n ≤ (3M+1)^n`.  Here we extract
the **polynomial smallness** of the minimal cycle element:

    (3^n + G)·M^n ≤ (3M+1)^n   ∧   n ≤ 3M   ⟹   G·M ≤ n·3^n,   i.e.  M ≤ n·3^n / G.

With an irrationality-measure input `G ≥ 3^n / n^κ` this gives `M ≤ n^{κ+1}`
(Steiner's smallness of the minimal element).  The only external input is the
gap `G` (the open research quantity); everything here is kernel-verified.

Real-analytic core: `1 + t ≤ e^t`, `e^x - 1 ≤ x·e^x`, and `e^{n/3M} ≤ 3` for
`n ≤ 3M`.
-/

namespace Collatz

open Real

/-- `e^x - 1 ≤ x·e^x` for all real `x` (from `1 - x ≤ e^{-x}`). -/
lemma exp_sub_one_le (x : ℝ) : Real.exp x - 1 ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-x)            -- -x + 1 ≤ exp (-x)
  have hpos := Real.exp_pos x
  have key : (1 - x) * Real.exp x ≤ Real.exp (-x) * Real.exp x := by
    have e : -x + 1 = 1 - x := by ring
    rw [e] at h
    exact mul_le_mul_of_nonneg_right h hpos.le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at key
  have expand : (1 - x) * Real.exp x = Real.exp x - x * Real.exp x := by ring
  rw [expand] at key
  linarith

/-- **Sharp Steiner extraction (pure real analysis).**  From the smallness
constraint `(3^n + G)·M^n ≤ (3M+1)^n` and the mild bound `n ≤ 3M`, the gap `G`
forces `G·M ≤ n·3^n`. -/
theorem steiner_extract (n : ℕ) (M G : ℝ) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hnM : (n : ℝ) ≤ 3 * M) (_hG : 0 ≤ G)
    (h : (3 ^ n + G) * M ^ n ≤ (3 * M + 1) ^ n) : G * M ≤ n * 3 ^ n := by
  have hMpos : (0 : ℝ) < M := lt_of_lt_of_le one_pos hM
  have hMne : M ≠ 0 := ne_of_gt hMpos
  have h3M : (0 : ℝ) < 3 * M := by linarith
  have hPpos : (0 : ℝ) < M ^ n := pow_pos hMpos n
  have h3npos : (0 : ℝ) < 3 ^ n := by positivity
  set t : ℝ := 1 / (3 * M) with ht
  have htnn : 0 ≤ t := by positivity
  -- (3M+1)^n = 3^n · M^n · (1+t)^n
  have hfac : 3 * M + 1 = 3 * M * (1 + t) := by
    rw [ht]; field_simp
  have hexpand : (3 * M + 1) ^ n = 3 ^ n * M ^ n * (1 + t) ^ n := by
    rw [hfac, mul_pow, mul_pow]
  rw [hexpand] at h
  -- divide by M^n > 0
  have hdiv : 3 ^ n + G ≤ 3 ^ n * (1 + t) ^ n := by
    have h' : (3 ^ n + G) * M ^ n ≤ (3 ^ n * (1 + t) ^ n) * M ^ n := by
      calc (3 ^ n + G) * M ^ n ≤ 3 ^ n * M ^ n * (1 + t) ^ n := h
        _ = (3 ^ n * (1 + t) ^ n) * M ^ n := by ring
    exact le_of_mul_le_mul_right h' hPpos
  -- (1+t)^n - 1 ≤ n/M
  have hbound : (1 + t) ^ n - 1 ≤ (n : ℝ) / M := by
    have h1t : (1 : ℝ) + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have h1tnn : (0 : ℝ) ≤ 1 + t := by linarith
    have hpow : (1 + t) ^ n ≤ Real.exp ((n : ℝ) * t) := by
      calc (1 + t) ^ n ≤ (Real.exp t) ^ n := pow_le_pow_left₀ h1tnn h1t n
        _ = Real.exp ((n : ℝ) * t) := by rw [← Real.exp_nat_mul]
    have hnt : (n : ℝ) * t ≤ 1 := by
      rw [ht, mul_one_div, div_le_one h3M]; exact hnM
    have hntnn : 0 ≤ (n : ℝ) * t := by positivity
    have hexp3 : Real.exp ((n : ℝ) * t) ≤ 3 := by
      calc Real.exp ((n : ℝ) * t) ≤ Real.exp 1 := Real.exp_le_exp.mpr hnt
        _ ≤ 3 := by have := Real.exp_one_lt_d9; linarith
    have hes : Real.exp ((n : ℝ) * t) - 1 ≤ (n : ℝ) * t * Real.exp ((n : ℝ) * t) :=
      exp_sub_one_le _
    have h3nt : (n : ℝ) * t * Real.exp ((n : ℝ) * t) ≤ (n : ℝ) * t * 3 :=
      mul_le_mul_of_nonneg_left hexp3 hntnn
    have hntM : (n : ℝ) * t * 3 = (n : ℝ) / M := by
      rw [ht]; field_simp; ring
    calc (1 + t) ^ n - 1 ≤ Real.exp ((n : ℝ) * t) - 1 := by linarith [hpow]
      _ ≤ (n : ℝ) * t * Real.exp ((n : ℝ) * t) := hes
      _ ≤ (n : ℝ) * t * 3 := h3nt
      _ = (n : ℝ) / M := hntM
  -- combine
  have step1 : G ≤ 3 ^ n * ((1 + t) ^ n - 1) := by
    have e : 3 ^ n * ((1 + t) ^ n - 1) = 3 ^ n * (1 + t) ^ n - 3 ^ n := by ring
    rw [e]; linarith [hdiv]
  have step2 : 3 ^ n * ((1 + t) ^ n - 1) ≤ 3 ^ n * ((n : ℝ) / M) :=
    mul_le_mul_of_nonneg_left hbound h3npos.le
  have step3 : G ≤ 3 ^ n * ((n : ℝ) / M) := le_trans step1 step2
  have step4 : G * M ≤ 3 ^ n * ((n : ℝ) / M) * M := mul_le_mul_of_nonneg_right step3 hMpos.le
  have step5 : 3 ^ n * ((n : ℝ) / M) * M = (n : ℝ) * 3 ^ n := by field_simp; ring
  rw [step5] at step4
  exact step4

/-- **Conditional cycle smallness (kernel-verified).**  A nontrivial cycle with
minimal element `≥ M`, length `n ≤ 3M`, and *any* gap lower bound `3^n + G ≤ 2^S`
has `G·M ≤ n·3^n`, hence `M ≤ n·3^n / G`.  Plugging an effective irrationality
measure `G ≥ 3^n/n^κ` gives the polynomial Steiner bound `M ≤ n^{κ+1}`.  The gap
`G` is the only external (research) input. -/
theorem cycle_steiner (n : ℕ) (x a : ℕ → ℕ) (M G : ℕ) (hM : 1 ≤ M) (hn : 1 ≤ n)
    (hnM : n ≤ 3 * M) (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (hgap : 3 ^ n + G ≤ 2 ^ (∑ j ∈ Finset.range n, a j)) :
    (G : ℝ) * M ≤ n * 3 ^ n := by
  have hnat := Cycle.cycle_gap_ineq n x a M G hM hpos hxM hstep hper hgap
  have hreal : ((3 : ℝ) ^ n + (G : ℝ)) * (M : ℝ) ^ n ≤ (3 * (M : ℝ) + 1) ^ n := by
    exact_mod_cast hnat
  exact steiner_extract n M G (by exact_mod_cast hM) hn (by exact_mod_cast hnM)
    (Nat.cast_nonneg G) hreal

/-- **Capstone: the cycle wall reduces to the measure (kernel-checked).**  An
effective irrationality measure with exponent `κ` (`3^n ≤ G·n^κ`, i.e.
`G ≥ 3^n/n^κ`) together with a verification floor `V ≤ M` (all cycle elements
`≥ V`) forces every nontrivial cycle to have length `n` satisfying
`V ≤ n^{κ+1}`, i.e. `n ≥ V^{1/(κ+1)}`.  This is the formal Simons–de Weger
principle: *known measure + known verification ⟹ explicit cycle-length lower
bound*.  The measure `G` and the floor `V` are the only external inputs; the
implication is fully verified. -/
theorem cycle_length_lower_bound (n : ℕ) (x a : ℕ → ℕ) (M G V κ : ℕ)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hnM : n ≤ 3 * M) (hV : V ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (hgap : 3 ^ n + G ≤ 2 ^ (∑ j ∈ Finset.range n, a j))
    (hmeasure : (3 : ℝ) ^ n ≤ (G : ℝ) * (n : ℝ) ^ κ) :
    (V : ℝ) ≤ (n : ℝ) ^ (κ + 1) := by
  have hsteiner : (G : ℝ) * M ≤ (n : ℝ) * 3 ^ n :=
    cycle_steiner n x a M G hM hn hnM hpos hxM hstep hper hgap
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h3npos : (0 : ℝ) < (3 : ℝ) ^ n := by positivity
  have hGne : (G : ℝ) ≠ 0 := by
    rintro h; rw [h, zero_mul] at hmeasure; linarith [h3npos]
  have hGpos : (0 : ℝ) < (G : ℝ) := lt_of_le_of_ne (Nat.cast_nonneg G) (Ne.symm hGne)
  have hVM : (V : ℝ) ≤ (M : ℝ) := by exact_mod_cast hV
  -- G·V ≤ G·M ≤ n·3^n ≤ n·(G·n^κ) = G·n^{κ+1}
  have h1 : (G : ℝ) * V ≤ (n : ℝ) * 3 ^ n :=
    le_trans (mul_le_mul_of_nonneg_left hVM hGpos.le) hsteiner
  have h2 : (n : ℝ) * 3 ^ n ≤ (G : ℝ) * (n : ℝ) ^ (κ + 1) := by
    calc (n : ℝ) * 3 ^ n ≤ (n : ℝ) * ((G : ℝ) * (n : ℝ) ^ κ) :=
          mul_le_mul_of_nonneg_left hmeasure hnpos.le
      _ = (G : ℝ) * (n : ℝ) ^ (κ + 1) := by ring
  exact le_of_mul_le_mul_left (le_trans h1 h2) hGpos

/-- **Short cycles are excluded (kernel-checked).**  The contrapositive punchline:
under an effective measure (exponent `κ`) and a verification floor `V ≤ M`, there
is *no* nontrivial cycle whose length `n` satisfies `n^{κ+1} < V`.  With
`V = 2⁷¹` and `κ = 5` this rules out every cycle of length `n` with `n⁶ < 2⁷¹`,
i.e. `n ≲ 3640` — the Simons–de Weger / Steiner exclusion, fully verified given
the two named inputs. -/
theorem no_cycle_below (n M G V κ : ℕ) (x a : ℕ → ℕ)
    (hM : 1 ≤ M) (hn : 1 ≤ n) (hnM : n ≤ 3 * M) (hV : V ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (hgap : 3 ^ n + G ≤ 2 ^ (∑ j ∈ Finset.range n, a j))
    (hmeasure : (3 : ℝ) ^ n ≤ (G : ℝ) * (n : ℝ) ^ κ)
    (hshort : (n : ℝ) ^ (κ + 1) < V) : False := by
  have hge : (V : ℝ) ≤ (n : ℝ) ^ (κ + 1) :=
    cycle_length_lower_bound n x a M G V κ hM hn hnM hV hpos hxM hstep hper hgap hmeasure
  linarith

end Collatz

#print axioms Collatz.steiner_extract
#print axioms Collatz.cycle_steiner
#print axioms Collatz.cycle_length_lower_bound
#print axioms Collatz.no_cycle_below
