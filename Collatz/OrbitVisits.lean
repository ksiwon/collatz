import Collatz.Terras

/-! A uniform sublinear bound on visits to an initial interval by an
injective shortcut orbit. The time set can be arbitrary and finite. -/
namespace Collatz.Terras
open Finset

/-- Integer exponential moment, with weights 3 for odd and 2 for even. -/
theorem heavy_words (l : ℕ) :
    ((range (2 ^ (5*l))).filter (fun r => 3*l ≤ oddSteps (5*l) r)).card ≤ 29^l := by
  rw [card_filter_oddSteps (5*l) (fun j => 3*l ≤ j)]
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 108^l by positivity)
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ j ∈ (range (5*l+1)).filter (fun j => 3*l ≤ j),
          3^j * 2^(5*l-j) * (5*l).choose j := by
      apply sum_le_sum
      intro j hj
      simp only [mem_filter, mem_range] at hj
      apply Nat.mul_le_mul_right
      calc
        108^l = 3^(3*l) * 2^(2*l) := by rw [pow_mul, pow_mul, ← mul_pow]; norm_num
        _ = 3^(3*l) * 2^(j-3*l) * 2^(5*l-j) := by
          rw [mul_assoc, ← pow_add, show j-3*l+(5*l-j) = 2*l by omega]
        _ ≤ 3^(3*l) * 3^(j-3*l) * 2^(5*l-j) := by
          gcongr
          norm_num
        _ = _ := by rw [← pow_add, Nat.add_sub_of_le hj.2]
    _ ≤ ∑ j ∈ range (5*l+1), 3^j * 2^(5*l-j) * (5*l).choose j :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; omega)
    _ = (3+2)^(5*l) := (add_pow _ _ _).symm
    _ ≤ 108^l * 29^l := by rw [pow_mul, ← mul_pow]; exact Nat.pow_le_pow_left (by decide) _

private theorem small_image (l r : ℕ) (hl : 25 ≤ l) (hr : r < 32^l)
    (he : oddSteps (5*l) r < 3*l) : T^[5*l] r < 32^(l-1) := by
  have h : 2 * 27^l < 32^(l-1) := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
    rw [show 25+t-1 = 24+t by omega, pow_add, pow_add, ← mul_assoc]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by decide : 2*27^25 < 32^24)
      (by positivity : 0 < 27^t)) (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
  have hN : 2^(5*l) = 32^l := by rw [pow_mul]; norm_num
  have hC : terrasC r (5*l) ≤ 32^l * 27^l := by
    refine (terrasC_le r _).trans ((Nat.sub_le _ _).trans ?_)
    rw [pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (by decide) _
  apply Nat.lt_of_mul_lt_mul_left (a := 2^(5*l))
  rw [terras_encoding, hN]
  change 3^(oddSteps (5*l) r) * r + _ < _
  calc
    _ ≤ 3^(3*l) * 32^l + 32^l * 27^l :=
      Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) he.le) hr.le) hC
    _ = 32^l * (2 * 27^l) := by rw [pow_mul]; ring
    _ < _ := Nat.mul_lt_mul_of_pos_left h (by positivity)

/-- No assumption on the spacing of visits or the starting value. -/
theorem orbit_visits (x : ℕ) (hinj : Function.Injective (fun i : ℕ => T^[i] x))
    (l : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, T^[i] x < 32^l) : s.card ≤ 12 * 29^l := by
  induction l generalizing s with
  | zero =>
    have h := card_le_card_of_injOn (s := s) (t := range (32^0))
      (fun i => T^[i] x) (fun i hi => mem_range.mpr (hs i hi)) hinj.injOn
    simp at h ⊢
    omega
  | succ k ih =>
    by_cases hl : k+1 < 25
    · have hc := card_le_card_of_injOn (s := s) (t := range (32^(k+1)))
        (fun i => T^[i] x) (fun i hi => mem_range.mpr (hs i hi)) hinj.injOn
      rw [card_range] at hc
      apply hc.trans
      have hk : k ≤ 23 := by omega
      interval_cases k <;> decide
    let l := k+1
    let A := s.filter (fun i => 3*l ≤ oddSteps (5*l) (T^[i] x))
    let B := s.filter (fun i => oddSteps (5*l) (T^[i] x) < 3*l)
    have ha : A.card ≤ 29^l := by
      refine le_trans (card_le_card_of_injOn (fun i => T^[i] x) ?_ hinj.injOn) (heavy_words l)
      intro i hi
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      rw [mem_filter, mem_range, pow_mul]
      exact ⟨hs i hi, he⟩
    have hb : B.card ≤ 12 * 29^k := by
      have hg : Function.Injective (fun i : ℕ => 5*l+i) := fun _ _ h => Nat.add_left_cancel h
      rw [← card_image_of_injective B hg]
      apply ih
      intro j hj
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
      obtain ⟨hi, he⟩ := mem_filter.mp hi
      rw [Function.iterate_add_apply]
      exact small_image l _ (by omega) (hs i hi) he
    have hu : s ⊆ A ∪ B := by
      intro i hi
      simp only [A, B, mem_union, mem_filter, hi, true_and]
      omega
    have hc := (card_le_card hu).trans (card_union_le A B)
    unfold l at ha
    rw [pow_succ] at ha ⊢
    omega

private theorem reciprocal_window (x : ℕ) (hinj : Function.Injective (fun i : ℕ => T^[i] x))
    (l : ℕ) (s : Finset ℕ) (hs : ∀ i ∈ s, T^[i] x < 32^l) :
    ∑ i ∈ s, (1 : ℝ) / (T^[i] x : ℝ) ≤ 3712 * (1 - (29/32 : ℝ)^l) := by
  induction l generalizing s with
  | zero =>
    have hz : ∀ i ∈ s, (1 : ℝ) / (T^[i] x : ℝ) = 0 := by
      intro i hi
      have hi' : T^[i] x = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (hs i hi))
      simp [hi']
    rw [sum_eq_zero hz]
    norm_num
  | succ k ih =>
    let P := fun i : ℕ => T^[i] x < 32^k
    let B := s.filter (fun i => ¬ P i)
    have hb : (B.card : ℝ) ≤ 12 * (29:ℝ)^(k+1) := by
      exact_mod_cast (card_le_card (show B ⊆ s from filter_subset _ _)).trans
        (orbit_visits x hinj (k+1) s hs)
    have ht : ∑ i ∈ B, (1 : ℝ) / (T^[i] x : ℝ) ≤ 348 * (29/32 : ℝ)^k := by
      calc
        _ ≤ ∑ _i ∈ B, (1:ℝ) / 32^k := by
          apply sum_le_sum
          intro i hi
          have hh : 32^k ≤ T^[i] x := le_of_not_gt (mem_filter.mp hi).2
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hh)
        _ = (B.card : ℝ) * (1 / 32^k) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (12 * (29:ℝ)^(k+1)) * (1 / 32^k) :=
          mul_le_mul_of_nonneg_right hb (by positivity)
        _ = _ := by rw [div_pow, pow_succ]; ring
    rw [← sum_filter_add_sum_filter_not s P]
    refine le_trans (add_le_add (ih (s.filter P) (fun _ hi => (mem_filter.mp hi).2)) ht) ?_
    rw [pow_succ]
    linarith

/-- Uniform over all starting points and all finite selections of times. -/
theorem orbit_reciprocal_bound (x : ℕ)
    (hinj : Function.Injective (fun i : ℕ => T^[i] x)) (s : Finset ℕ) :
    ∑ i ∈ s, (1 : ℝ) / (T^[i] x : ℝ) ≤ 3712 := by
  obtain ⟨l, hl⟩ := pow_unbounded_of_one_lt (s.sup (fun i => T^[i] x)) (by decide : 1 < (32:ℕ))
  have hs : ∀ i ∈ s, T^[i] x < 32^l := fun i hi =>
    lt_of_le_of_lt (Finset.le_sup (f := fun j => T^[j] x) hi) hl
  refine (reciprocal_window x hinj l s hs).trans ?_
  have : 0 ≤ (29/32 : ℝ)^l := by positivity
  linarith

/-- The reciprocal series converges along every nonrepeating shortcut orbit. -/
theorem summable_orbit_reciprocal (x : ℕ)
    (hinj : Function.Injective (fun i : ℕ => T^[i] x)) :
    Summable (fun i : ℕ => (1 : ℝ) / (T^[i] x : ℝ)) :=
  summable_of_sum_le (by intro i; dsimp; positivity) (orbit_reciprocal_bound x hinj)

#print axioms orbit_visits
#print axioms orbit_reciprocal_bound
#print axioms summable_orbit_reciprocal
end Collatz.Terras
