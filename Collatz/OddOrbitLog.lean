import Collatz.OrbitLog

/-! Transfer from shortcut time to the successive odd terms of a trajectory.
A divergent odd orbit is characterized by the *unscaled* logarithmic gap. -/

namespace Collatz.Cycle
open Collatz.Terras Collatz.Resolution Finset Filter
open scoped Topology

def oddTime (a : ℕ → ℕ) (m : ℕ) : ℕ := ∑ i ∈ range m, a i

noncomputable def oddLogGap (a : ℕ → ℕ) (m : ℕ) : ℝ :=
  (m : ℝ) * Real.log 3 - (oddTime a m : ℝ) * Real.log 2

private theorem even_run (b y : ℕ) :
    T^[b] (2^b * y) = y ∧ oddSteps b (2^b * y) = 0 := by
  induction b with
  | zero => simp [oddSteps]
  | succ b ih =>
    have ht : T (2 * (2^b * y)) = 2^b * y := by unfold T; split <;> omega
    rw [pow_succ', mul_assoc]
    constructor
    · rw [Function.iterate_succ_apply, ht, ih.1]
    · rw [Nat.add_comm b 1, oddSteps_add, Function.iterate_one, ht, ih.2]
      simp [oddSteps]

/-- A single accelerated odd step contains exactly one odd input. -/
theorem odd_block {x y a : ℕ} (hx : x % 2 = 1) (hy : y % 2 = 1)
    (hs : 3*x+1 = 2^a*y) : T^[a] x = y ∧ oddSteps a x = 1 := by
  cases a with
  | zero => simp at hs; omega
  | succ b =>
    have ht : T x = 2^b*y := by
      rw [pow_succ', mul_assoc] at hs
      unfold T
      rw [if_neg (by omega), hs]
      omega
    obtain ⟨he, hc⟩ := even_run b y
    constructor
    · rw [Function.iterate_succ_apply, ht, he]
    · rw [Nat.add_comm, oddSteps_add, Function.iterate_one, ht, hc]
      simp [oddSteps, hx]

variable {x a : ℕ → ℕ}
    (hs : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i+1)) (ho : ∀ i, x i % 2 = 1)
include hs ho

theorem odd_time_embedding (m : ℕ) :
    T^[oddTime a m] (x 0) = x m ∧ oddSteps (oddTime a m) (x 0) = m := by
  induction m with
  | zero => simp [oddTime, oddSteps]
  | succ m ih =>
    obtain ⟨ht, hc⟩ := odd_block (ho m) (ho (m+1)) (hs m)
    have htime : oddTime a (m+1) = oddTime a m + a m := sum_range_succ a m
    rw [htime, oddSteps_add, Nat.add_comm (oddTime a m) (a m),
      Function.iterate_add_apply, ih.1, ih.2, ht, hc]
    exact ⟨rfl, rfl⟩

theorem odd_time_tendsto : Tendsto (oddTime a) atTop atTop := by
  apply tendsto_atTop_mono (f := fun m : ℕ => m) _ tendsto_id
  intro m
  exact (odd_time_embedding hs ho m).2.symm.le.trans (Collatz.Terras.oddSteps_le _ _)

theorem shortcut_injective_of_diverges (hd : Diverges x) :
    Function.Injective (fun k : ℕ => T^[k] (x 0)) := by
  have distinct : ∀ i j : ℕ, i < j → T^[i] (x 0) ≠ T^[j] (x 0) := by
    intro i j hij he
    have hp : ∀ k, T^[i + (j-i) + k] (x 0) = T^[i+k] (x 0) := by
      intro k
      rw [Nat.add_sub_of_le hij.le, Nat.add_comm j k, Nat.add_comm i k,
        Function.iterate_add_apply, Function.iterate_add_apply, he]
    obtain ⟨B, hb⟩ := bounded_of_eventually_periodic (fun k => T^[k] (x 0))
      i (j-i) (by omega) hp
    obtain ⟨m, hm⟩ := hd B
    have hb' : T^[oddTime a m] (x 0) ≤ B := hb (oddTime a m)
    rw [(odd_time_embedding hs ho m).1] at hb'
    exact (not_le_of_gt hm) hb'
  intro i j he
  exact le_antisymm (le_of_not_gt (fun h => distinct j i h he.symm))
    (le_of_not_gt (fun h => distinct i j h he))

theorem shortcut_injective_of_odd_injective (hi : Function.Injective x) :
    Function.Injective (fun k : ℕ => T^[k] (x 0)) := by
  apply shortcut_injective_of_diverges hs ho
  intro B
  by_contra! h
  obtain ⟨i, j, hij, he⟩ := exists_repeat x B h
  exact hij.ne (hi he)

theorem odd_gap_eq_drift (m : ℕ) :
    oddLogGap a m = logDrift (x 0) (oddTime a m) := by
  unfold oddLogGap logDrift
  rw [(odd_time_embedding hs ho m).2]

theorem odd_orbit_log_limit (hi : Function.Injective x) :
    Tendsto (fun m => Real.log (x m : ℝ) - oddLogGap a m) atTop
      (𝓝 (Real.log (x 0 : ℝ) + ∑' k : ℕ, logCorrection (T^[k] (x 0)))) := by
  have hx : 0 < x 0 := by have := ho 0; omega
  have h := (orbit_log_limit hx (shortcut_injective_of_odd_injective hs ho hi)).comp
    (odd_time_tendsto hs ho)
  apply h.congr
  intro m
  simp only [Function.comp_apply, (odd_time_embedding hs ho m).1, odd_gap_eq_drift hs ho m]

/-- No normalization by m. A bounded orbit cannot have gap tending to +∞. -/
theorem diverges_iff_odd_gap :
    Diverges x ↔ Tendsto (oddLogGap a) atTop atTop := by
  have hx : 0 < x 0 := by have := ho 0; omega
  constructor
  · intro hd
    have h := (logDrift_tendsto_atTop hx (shortcut_injective_of_diverges hs ho hd)).comp
      (odd_time_tendsto hs ho)
    exact h.congr (fun m => (odd_gap_eq_drift hs ho m).symm)
  · intro ht B
    obtain ⟨m, hm⟩ := (ht.eventually (eventually_gt_atTop (B : ℝ))).exists
    have h := orbit_log_identity hx (oddTime a m)
    rw [(odd_time_embedding hs ho m).1, ← odd_gap_eq_drift hs ho] at h
    have hn : 0 ≤ ∑ i ∈ range (oddTime a m), logCorrection (T^[i] (x 0)) :=
      sum_nonneg (fun _ _ => (logCorrection_bounds _).1)
    have hl := Real.log_nonneg (show (1:ℝ) ≤ x 0 by exact_mod_cast hx)
    have hmpos : 0 < x m := by have := ho m; omega
    have hu := Real.log_le_sub_one_of_pos (show 0 < (x m : ℝ) by exact_mod_cast hmpos)
    refine ⟨m, ?_⟩
    exact_mod_cast (show (B : ℝ) < x m by linarith)

/-- Every bounded odd orbit has logarithmic gap tending to minus infinity. -/
theorem odd_gap_of_bounded (B : ℕ) (hb : ∀ i, x i ≤ B) :
    Tendsto (oddLogGap a) atTop atBot := by
  have hx : ∀ i, 0 < x i := fun i => by have := ho i; omega
  have hB : 0 < B := (hx 0).trans_le (hb 0)
  let c := Real.log (1 + 1 / (3 * (B : ℝ)))
  have hc : 0 < c := Real.log_pos (by
    have : 0 < 1 / (3 * (B : ℝ)) := by positivity
    linarith)
  have lower : ∀ m : ℕ, (m : ℝ) * c ≤ Real.log (x m : ℝ) - oddLogGap a m := by
    intro m
    induction m with
    | zero =>
      simpa [oddLogGap, oddTime] using
        Real.log_nonneg (show (1:ℝ) ≤ x 0 by exact_mod_cast hx 0)
    | succ m ih =>
      have hp : 0 < (x m : ℝ) := by exact_mod_cast hx m
      have hq : 0 < (x (m+1) : ℝ) := by exact_mod_cast hx (m+1)
      have hle : c ≤ Real.log (1 + 1 / (3 * (x m : ℝ))) := by
        apply Real.log_le_log (by positivity)
        have hxm : (x m : ℝ) ≤ B := by exact_mod_cast hb m
        gcongr
      have he : 3 * (x m : ℝ) + 1 = 2 ^ a m * (x (m+1) : ℝ) := by exact_mod_cast hs m
      have hf : 3 * (x m : ℝ) + 1 = 3 * x m * (1 + 1 / (3 * x m)) := by field_simp
      have hl := congrArg Real.log he
      rw [hf, Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) hp.ne',
        Real.log_mul (by positivity) hq.ne', Real.log_pow] at hl
      unfold oddLogGap oddTime at ih ⊢
      rw [sum_range_succ]
      push_cast at ih ⊢
      linarith only [ih, hl, hle]
  apply tendsto_atBot.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.log (B : ℝ) - b) / c)
  filter_upwards [eventually_ge_atTop N] with m hm
  have hmc := (div_lt_iff₀ hc).mp (hN.trans_le (show (N : ℝ) ≤ m by exact_mod_cast hm))
  have hlog : Real.log (x m : ℝ) ≤ Real.log (B : ℝ) :=
    Real.log_le_log (by exact_mod_cast hx m) (by exact_mod_cast hb m)
  linarith [lower m]

theorem odd_gap_dichotomy :
    Tendsto (oddLogGap a) atTop atTop ∨ Tendsto (oddLogGap a) atTop atBot := by
  by_cases hd : Diverges x
  · exact Or.inl ((diverges_iff_odd_gap hs ho).mp hd)
  · unfold Diverges at hd
    push_neg at hd
    obtain ⟨B, hb⟩ := hd
    exact Or.inr (odd_gap_of_bounded hs ho B hb)

#print axioms odd_block
#print axioms odd_time_embedding
#print axioms shortcut_injective_of_odd_injective
#print axioms odd_orbit_log_limit
#print axioms diverges_iff_odd_gap
#print axioms odd_gap_of_bounded
#print axioms odd_gap_dichotomy
end Collatz.Cycle
