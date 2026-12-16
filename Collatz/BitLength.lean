import Collatz.Resolution

/-!
# Bit-length drift identity for the shortcut Collatz map

Let `bitlen n = Nat.log 2 n + 1` (the binary length of `n` for `n > 0`).  Along the
shortcut map `T` (`Collatz.Terras.T`):

* an even step (`x ≥ 2`) removes exactly one bit;
* an odd step keeps the bit length or adds exactly one bit; it adds one iff the
  *top carry* `carry x` is `1`, i.e. iff `(3x+1)/2 ≥ 2^{bitlen x}`.

Telescoping over `N` steps gives the exact identity (`bitlen_drift_identity`)

  `bitlen (T^[N] n) + N = bitlen n + E_N(n) + C_N(n)`,

where `E_N = oddSteps N n` and `C_N = carryCount N n` is the number of odd steps among
the first `N` that produce a top carry.  Hence the bit length strictly drops after `N`
steps iff `C_N < N − E_N`, and `collatz_iff_bitlength_drop` restates the conjecture as
"every `n ≥ 2` eventually has `C_N(n) < N − E_N(n)`".

**Scope.**  This is an exact re-statement of the mean-drift reformulation
(`Collatz.Resolution.collatz_iff_mean_drift` / `collatz_iff_T_stopping`) in bit-length
form, NOT a new result about the conjecture.  Its only content is to isolate the
carry term: heuristically a top carry occurs on a fraction `log₂ 3 − 1 ≈ 0.585` of
odd steps, which recovers the usual `log₂ 3` drift bookkeeping.
-/

namespace Collatz.BitLength

open Collatz.Terras Collatz.Resolution

/-- Bit length: `Nat.log 2 n + 1` (equals the binary length for `n > 0`). -/
def bitlen (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Top carry of an odd step: `1` iff `(3x+1)/2` reaches the next power of two. -/
def carry (x : ℕ) : ℕ := if 2 ^ bitlen x ≤ (3 * x + 1) / 2 then 1 else 0

/-- Number of odd steps among the first `N` that produce a top carry. -/
def carryCount (N n : ℕ) : ℕ := ∑ i ∈ Finset.range N, (T^[i] n % 2) * carry (T^[i] n)

theorem carry_le_one (x : ℕ) : carry x ≤ 1 := by
  unfold carry; split_ifs <;> omega

theorem carry_eq_one_iff (x : ℕ) : carry x = 1 ↔ 2 ^ bitlen x ≤ (3 * x + 1) / 2 := by
  unfold carry; split_ifs with h <;> simp [h]

theorem carryCount_succ (N n : ℕ) :
    carryCount (N + 1) n = carryCount N n + (T^[N] n % 2) * carry (T^[N] n) := by
  unfold carryCount; exact Finset.sum_range_succ _ N

/-- Even step: one bit is removed. -/
theorem bitlen_T_even {x : ℕ} (hx : 0 < x) (he : x % 2 = 0) : bitlen (T x) + 1 = bitlen x := by
  have hT : T x = x / 2 := by unfold T; rw [if_pos he]
  have hlog : 0 < Nat.log 2 x := Nat.log_pos (by norm_num) (by omega)
  unfold bitlen
  rw [hT, Nat.log_div_base]
  omega

/-- Odd step: the bit length grows by exactly the top carry. -/
theorem bitlen_T_odd {x : ℕ} (ho : x % 2 = 1) : bitlen (T x) = bitlen x + carry x := by
  have hT : T x = (3 * x + 1) / 2 := by unfold T; rw [if_neg (by omega)]
  have hx0 : x ≠ 0 := by omega
  have hlo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx0
  have hhi : x < 2 ^ (Nat.log 2 x).succ := Nat.lt_pow_succ_log_self (by norm_num) x
  set k := Nat.log 2 x with hk
  set P := 2 ^ k with hP
  have h1 : 2 ^ (k + 1) = 2 * P := by rw [pow_succ]; ring
  have h2 : 2 ^ (k + 1 + 1) = 4 * P := by rw [pow_succ, pow_succ]; ring
  rw [Nat.succ_eq_add_one, h1] at hhi
  have hy0 : (3 * x + 1) / 2 ≠ 0 := by omega
  unfold carry bitlen
  rw [hT, ← hk, h1]
  split_ifs with hc
  · have : Nat.log 2 ((3 * x + 1) / 2) = k + 1 := by
      rw [Nat.log_eq_iff (Or.inl (by omega)), h1, h2]; omega
    omega
  · have : Nat.log 2 ((3 * x + 1) / 2) = k := by
      rw [Nat.log_eq_iff (Or.inr ⟨by norm_num, hy0⟩), h1]; omega
    omega

/-- Odd step bounds: `bitlen x ≤ bitlen (T x) ≤ bitlen x + 1`. -/
theorem bitlen_T_odd_bounds {x : ℕ} (ho : x % 2 = 1) :
    bitlen x ≤ bitlen (T x) ∧ bitlen (T x) ≤ bitlen x + 1 := by
  rw [bitlen_T_odd ho]; have := carry_le_one x; omega

/-- One-step form, both parities. -/
theorem bitlen_T_step {x : ℕ} (hx : 0 < x) :
    bitlen (T x) + 1 = bitlen x + x % 2 + (x % 2) * carry x := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [bitlen_T_even hx h, h]; simp
  · rw [bitlen_T_odd h, h]; ring

/-- **Bit-length drift identity.**  For `n > 0` and every `N`:
`bitlen (T^[N] n) + N = bitlen n + E_N(n) + C_N(n)`. -/
theorem bitlen_drift_identity {n : ℕ} (hn : 0 < n) (N : ℕ) :
    bitlen (T^[N] n) + N = bitlen n + oddSteps N n + carryCount N n := by
  induction N with
  | zero => simp [oddSteps, carryCount]
  | succ N ih =>
    have hstep := bitlen_T_step (iterate_T_pos N hn)
    rw [Function.iterate_succ_apply', oddSteps_succ, carryCount_succ]
    omega

theorem oddSteps_le (N n : ℕ) : oddSteps N n ≤ N := by
  induction N with
  | zero => simp [oddSteps]
  | succ N ih => rw [oddSteps_succ]; have := Nat.mod_lt (T^[N] n) (by norm_num : 0 < 2); omega

/-- Subtraction form of the identity (`N − E_N` = number of even steps). -/
theorem bitlen_drift_identity' {n : ℕ} (hn : 0 < n) (N : ℕ) :
    bitlen (T^[N] n) + (N - oddSteps N n) = bitlen n + carryCount N n := by
  have h := bitlen_drift_identity hn N
  have := oddSteps_le N n
  omega

/-- Bit length strictly drops after `N` steps iff `C_N < N − E_N`. -/
theorem bitlen_lt_iff {n : ℕ} (hn : 0 < n) (N : ℕ) :
    bitlen (T^[N] n) < bitlen n ↔ carryCount N n < N - oddSteps N n := by
  have := bitlen_drift_identity' hn N
  omega

theorem lt_of_bitlen_lt {m n : ℕ} (h : bitlen m < bitlen n) : m < n := by
  by_contra hc
  have := Nat.log_mono_right (b := 2) (Nat.le_of_not_lt hc)
  unfold bitlen at h
  omega

/-- **The Collatz conjecture ⟺ every `n ≥ 2` eventually loses bit length**, i.e. the
carries among the first `N` steps are fewer than the even steps. -/
theorem collatz_iff_bitlength_drop :
    (∀ n, 0 < n → Collatz.ReachesOne n) ↔
      (∀ n, 2 ≤ n → ∃ N, carryCount N n < N - oddSteps N n) := by
  constructor
  · intro h n hn
    obtain ⟨N, hN⟩ := (T_reaches_one_iff_reachesOne n (by omega)).mpr (h n (by omega))
    refine ⟨N, (bitlen_lt_iff (by omega) N).mp ?_⟩
    have hlog : 0 < Nat.log 2 n := Nat.log_pos (by norm_num) hn
    rw [hN]
    unfold bitlen
    rw [Nat.log_one_right]
    omega
  · intro h
    refine collatz_iff_T_stopping.mpr (fun n hn => ?_)
    obtain ⟨N, hN⟩ := h n hn
    exact ⟨N, lt_of_bitlen_lt ((bitlen_lt_iff (by omega) N).mpr hN)⟩

end Collatz.BitLength

#print axioms Collatz.BitLength.bitlen_T_even
#print axioms Collatz.BitLength.bitlen_T_odd
#print axioms Collatz.BitLength.bitlen_drift_identity
#print axioms Collatz.BitLength.collatz_iff_bitlength_drop
