import Collatz.OrbitVisits
import Collatz.Resolution

/-! Logarithmic drift on a single injective shortcut trajectory.
The limit identifies the accumulated error from the additive term in 3n+1.
All logarithms are natural. -/

namespace Collatz.Terras
open Collatz.Resolution Filter
open scoped Topology

noncomputable def logCorrection (y : ℕ) : ℝ :=
  ((y % 2 : ℕ) : ℝ) * Real.log (1 + 1 / (3 * (y : ℝ)))

noncomputable def logDrift (x k : ℕ) : ℝ :=
  (oddSteps k x : ℝ) * Real.log 3 - (k : ℝ) * Real.log 2

theorem logCorrection_bounds (y : ℕ) :
    0 ≤ logCorrection y ∧ logCorrection y ≤ (1 / (y : ℝ)) / 3 := by
  have h : 0 ≤ 1 / (3 * (y : ℝ)) := by positivity
  have hlog := Real.log_nonneg (show 1 ≤ 1 + 1 / (3 * (y : ℝ)) by linarith)
  have hu := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (3 * (y : ℝ)) by positivity)
  unfold logCorrection
  constructor
  · exact mul_nonneg (by positivity) hlog
  · have hb : ((y % 2 : ℕ) : ℝ) ≤ 1 := by exact_mod_cast (show y % 2 ≤ 1 by omega)
    refine (mul_le_of_le_one_left hlog hb).trans ?_
    rw [div_div, mul_comm (y : ℝ) 3]
    linarith

theorem summable_logCorrection (x : ℕ) (hi : Function.Injective (fun i : ℕ => T^[i] x)) :
    Summable (fun i : ℕ => logCorrection (T^[i] x)) :=
  Summable.of_nonneg_of_le (fun _ => (logCorrection_bounds _).1)
    (fun _ => (logCorrection_bounds _).2) ((summable_orbit_reciprocal x hi).div_const 3)

private theorem log_step {y : ℕ} (hy : 0 < y) :
    Real.log (T y : ℝ) = Real.log (y : ℝ) + ((y % 2 : ℕ) : ℝ) * Real.log 3
      - Real.log 2 + logCorrection y := by
  have hy' : 0 < (y : ℝ) := by exact_mod_cast hy
  have ht : 0 < (T y : ℝ) := by exact_mod_cast T_pos hy
  have he : (2 : ℝ) * T y = 3^(y%2) * (y : ℝ) + ((y % 2 : ℕ) : ℝ) := by
    exact_mod_cast step_two y
  have h := congrArg Real.log he
  rw [Real.log_mul (by norm_num) ht.ne'] at h
  unfold logCorrection
  rcases Nat.mod_two_eq_zero_or_one y with hb | hb
  · rw [hb] at h ⊢
    simp only [pow_zero, Nat.cast_zero, one_mul, add_zero, zero_mul] at h ⊢
    linarith
  · rw [hb] at h ⊢
    simp only [pow_one, Nat.cast_one, one_mul] at h ⊢
    have hf : 3 * (y : ℝ) + 1 = 3 * y * (1 + 1 / (3 * y)) := by
      field_simp
    rw [hf, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by norm_num) hy'.ne'] at h
    linarith

theorem orbit_log_identity {x : ℕ} (hx : 0 < x) (k : ℕ) :
    Real.log (T^[k] x : ℝ) - logDrift x k =
      Real.log (x : ℝ) + ∑ i ∈ Finset.range k, logCorrection (T^[i] x) := by
  induction k with
  | zero => simp [logDrift, oddSteps]
  | succ k ih =>
    unfold logDrift at ih ⊢
    rw [Function.iterate_succ_apply', log_step (iterate_T_pos k hx),
      Finset.sum_range_succ, oddSteps_succ]
    push_cast
    linarith

theorem orbit_log_limit {x : ℕ} (hx : 0 < x)
    (hi : Function.Injective (fun i : ℕ => T^[i] x)) :
    Tendsto (fun k : ℕ => Real.log (T^[k] x : ℝ) - logDrift x k) atTop
      (𝓝 (Real.log (x : ℝ) + ∑' i : ℕ, logCorrection (T^[i] x))) := by
  simp_rw [orbit_log_identity hx]
  exact tendsto_const_nhds.add (summable_logCorrection x hi).hasSum.tendsto_sum_nat

/-- The additive error is negligible uniformly over all future block lengths. -/
theorem orbit_log_uniform {x : ℕ} (hx : 0 < x)
    (hi : Function.Injective (fun i : ℕ => T^[i] x)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
      |(Real.log (T^[k+m] x : ℝ) - Real.log (T^[k] x : ℝ)) -
        (logDrift x (k+m) - logDrift x k)| < ε := by
  have h := Metric.tendsto_atTop.mp (orbit_log_limit hx hi) (ε/2) (by positivity)
  obtain ⟨N, hN⟩ := h
  filter_upwards [eventually_ge_atTop N] with k hk
  intro m
  have h₁ := hN (k+m) (by omega)
  have h₂ := hN k hk
  simp only [Real.dist_eq, abs_lt] at h₁ h₂
  rw [abs_lt]
  constructor <;> linarith

/-- Drift must eventually exceed every fixed real bound on any nonrepeating orbit. -/
theorem logDrift_tendsto_atTop {x : ℕ} (hx : 0 < x)
    (hi : Function.Injective (fun i : ℕ => T^[i] x)) :
    Tendsto (logDrift x) atTop atTop := by
  have ht : Tendsto (fun k : ℕ => T^[k] x) atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using hi.tendsto_cofinite
  have hlog : Tendsto (fun k : ℕ => Real.log (T^[k] x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp ht)
  let C := Real.log (x : ℝ) + ∑' i : ℕ, logCorrection (T^[i] x)
  have hu := (orbit_log_limit hx hi).eventually (gt_mem_nhds (show C < C + 1 by linarith))
  apply tendsto_atTop.2
  intro b
  filter_upwards [hu, hlog.eventually (eventually_ge_atTop (b+C+1))] with k hk hk'
  change Real.log (T^[k] x : ℝ) - logDrift x k < C + 1 at hk
  change b+C+1 ≤ Real.log (T^[k] x : ℝ) at hk'
  linarith

#print axioms orbit_log_identity
#print axioms summable_logCorrection
#print axioms orbit_log_limit
#print axioms orbit_log_uniform
#print axioms logDrift_tendsto_atTop
end Collatz.Terras
