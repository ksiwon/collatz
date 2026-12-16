/-
  Collatz/Dynamics.lean
  M2c step 1: the 2-adic valuation `v2`, the foundation for connecting the
  closed-form ρ(V) to actual Collatz block ratios.  Core Lean 4 only.
-/

namespace Collatz

/-- 2-adic valuation: the number of factors of 2 in `n` (with `v2 0 = 0`). -/
def v2 (n : Nat) : Nat :=
  if h : 2 ≤ n ∧ n % 2 = 0 then v2 (n / 2) + 1 else 0
decreasing_by
  obtain ⟨h1, _⟩ := h
  exact Nat.div_lt_self (by omega) (by omega)

/-- Odd numbers have valuation 0. -/
theorem v2_odd {n : Nat} (h : n % 2 = 1) : v2 n = 0 := by
  unfold v2
  rw [dif_neg]
  rintro ⟨_, h2⟩
  omega

/-- The defining step for positive even numbers. -/
theorem v2_even {n : Nat} (h1 : 2 ≤ n) (h2 : n % 2 = 0) : v2 n = v2 (n / 2) + 1 := by
  rw [v2.eq_def, dif_pos ⟨h1, h2⟩]

/-- Multiplicativity by 2: `v2 (2n) = v2 n + 1` for `n ≥ 1`. -/
theorem v2_two_mul {n : Nat} (h : 1 ≤ n) : v2 (2 * n) = v2 n + 1 := by
  rw [v2_even (by omega) (by omega), (by omega : 2 * n / 2 = n)]

end Collatz
