import Collatz.OddOrbitLog

/-! A quantitative logarithmic gap on the record subsequence of an unbounded
odd orbit. The bound uses only the elementary 32/29 visit estimate. -/

namespace Collatz.Cycle
open Collatz.Terras Finset Filter

def OddRecord (x : ℕ → ℕ) (m : ℕ) : Prop := ∀ i < m, x i < x m

/-- Strict record times occur arbitrarily late in any unbounded sequence. -/
theorem records_cofinal {x : ℕ → ℕ} (hd : Diverges x) (K : ℕ) :
    ∃ m ≥ K, OddRecord x m := by
  obtain ⟨j, hj⟩ := hd ((range K).sup x)
  let P := fun n => (range K).sup x < x n
  have hex : ∃ n, P n := ⟨j, hj⟩
  refine ⟨Nat.find hex, ?_, ?_⟩
  · by_contra! h
    exact (not_le_of_gt (Nat.find_spec hex)) (le_sup (f := x) (mem_range.mpr h))
  · intro i hi
    exact lt_of_le_of_lt (le_of_not_gt (Nat.find_min hex hi)) (Nat.find_spec hex)

noncomputable def recordExponent : ℝ := Real.log 32 / Real.log 29

theorem one_lt_recordExponent : 1 < recordExponent := by
  rw [recordExponent, lt_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 29)), one_mul]
  exact Real.log_lt_log (by norm_num) (by norm_num)

variable {x a : ℕ → ℕ}
    (hs : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i+1)) (ho : ∀ i, x i % 2 = 1)
include hs ho

theorem odd_time_injective : Function.Injective (oddTime a) := by
  intro i j hij
  exact (odd_time_embedding hs ho i).2.symm.trans
    ((congrArg (fun k => oddSteps k (x 0)) hij).trans (odd_time_embedding hs ho j).2)

variable (hd : Diverges x)
include hd

/-- Count any finite set of visits, without a spacing assumption. -/
theorem odd_orbit_visits (l : ℕ) (s : Finset ℕ) (hb : ∀ i ∈ s, x i < 32^l) :
    s.card ≤ 12 * 29^l := by
  rw [← card_image_of_injective s (odd_time_injective hs ho)]
  apply orbit_visits (x 0) (shortcut_injective_of_diverges hs ho hd)
  intro t ht
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ht
  rw [(odd_time_embedding hs ho i).1]
  exact hb i hi

theorem odd_record_count {m l : ℕ} (hr : OddRecord x m) (hb : x m < 32^l) :
    m+1 ≤ 12 * 29^l := by
  rw [← card_range (m+1)]
  apply odd_orbit_visits hs ho hd
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (mem_range.mp hi)) with h | rfl
  · exact (hr i h).trans hb
  · exact hb

theorem odd_record_log_lower {m : ℕ} (hr : OddRecord x m) :
    recordExponent * (Real.log ((m:ℝ)+1) - Real.log 348) ≤ Real.log (x m : ℝ) := by
  let k := Nat.log 32 (x m)
  have h0 : x m ≠ 0 := by have := ho m; omega
  have h1 : (32 : ℕ)^k ≤ x m := Nat.pow_log_le_self 32 h0
  have h2 : x m < 32^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  have hc : m+1 ≤ 348 * 29^k := by
    have h := odd_record_count hs ho hd hr h2
    rw [pow_succ] at h
    omega
  have hm : Real.log ((m:ℝ)+1) ≤ Real.log (348 * (29:ℝ)^k) :=
    Real.log_le_log (by positivity) (by exact_mod_cast hc)
  have hx : Real.log ((32:ℝ)^k) ≤ Real.log (x m : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast h1)
  rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hm
  rw [Real.log_pow] at hx
  have h29 := Real.log_pos (by norm_num : (1:ℝ) < 29)
  have he := one_lt_recordExponent
  calc
    _ ≤ recordExponent * (k * Real.log 29) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    _ = k * Real.log 32 := by unfold recordExponent; field_simp; ring
    _ ≤ _ := hx

/-- The constant is uniform in the record time and depends on the seed only. -/
theorem odd_record_gap {m : ℕ} (hr : OddRecord x m) :
    recordExponent * (Real.log ((m:ℝ)+1) - Real.log 348) - Real.log (x 0 : ℝ)
      - 3712 / 3 ≤ oddLogGap a m := by
  have hx : 0 < x 0 := by have := ho 0; omega
  have he := orbit_log_identity hx (oddTime a m)
  rw [(odd_time_embedding hs ho m).1, ← odd_gap_eq_drift hs ho] at he
  have hb : ∑ i ∈ range (oddTime a m), logCorrection (T^[i] (x 0)) ≤ 3712 / 3 := by
    calc
      _ ≤ ∑ i ∈ range (oddTime a m), (1 / (T^[i] (x 0) : ℝ)) / 3 :=
        sum_le_sum (fun _ _ => (logCorrection_bounds _).2)
      _ ≤ _ := by
        rw [← Finset.sum_div]
        exact div_le_div_of_nonneg_right
          (orbit_reciprocal_bound (x 0) (shortcut_injective_of_diverges hs ho hd) _)
          (by norm_num)
  linarith only [he, hb, odd_record_log_lower hs ho hd hr]

/-- In particular, any fixed logarithmic bound with coefficient one fails
at arbitrarily late record times on an unbounded trajectory. -/
theorem odd_gap_beats_log (C : ℝ) (K : ℕ) :
    ∃ m ≥ K, OddRecord x m ∧ Real.log ((m:ℝ)+1) + C < oddLogGap a m := by
  let D := C + recordExponent * Real.log 348 + Real.log (x 0 : ℝ) + 3712/3
  have he : 0 < recordExponent - 1 := sub_pos.mpr one_lt_recordExponent
  obtain ⟨N, hn⟩ := exists_nat_gt (Real.exp (D / (recordExponent - 1)))
  obtain ⟨m, hm, hr⟩ := records_cofinal hd (max N K)
  have hl : D / (recordExponent - 1) < Real.log ((m:ℝ)+1) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hnm : (N:ℝ) ≤ m := by exact_mod_cast (le_max_left N K).trans hm
    linarith
  have h := (div_lt_iff₀ he).mp hl
  unfold D at h
  refine ⟨m, (le_max_right N K).trans hm, hr, ?_⟩
  linarith only [h, odd_record_gap hs ho hd hr]

omit hd in
/-- Unboundedness is equivalent to arbitrarily large logarithmic excess at late records. -/
theorem diverges_iff_record_excess :
    Diverges x ↔ ∀ (C : ℝ) (K : ℕ), ∃ m ≥ K, OddRecord x m ∧
      Real.log ((m:ℝ)+1) + C < oddLogGap a m := by
  constructor
  · exact fun h => odd_gap_beats_log hs ho h
  · intro h
    by_contra hb
    unfold Diverges at hb
    push_neg at hb
    obtain ⟨B, hB⟩ := hb
    obtain ⟨K, hK⟩ := eventually_atTop.1
      ((odd_gap_of_bounded hs ho B hB).eventually (eventually_le_atBot (0:ℝ)))
    obtain ⟨m, hm, _, hg⟩ := h 0 K
    have hl := Real.log_nonneg (show (1:ℝ) ≤ (m:ℝ)+1 by simp)
    linarith [hK m hm]

#print axioms records_cofinal
#print axioms one_lt_recordExponent
#print axioms odd_time_injective
#print axioms odd_orbit_visits
#print axioms odd_record_count
#print axioms odd_record_log_lower
#print axioms odd_record_gap
#print axioms odd_gap_beats_log
#print axioms diverges_iff_record_excess
end Collatz.Cycle
