import Collatz.Terras

namespace Collatz.Terras

/-- One odd shortcut step sends 2m-1 to 3m-1. -/
private theorem odd_step (m : ℕ) (hm : 0 < m) : T (2*m-1) = 3*m-1 := by
  unfold T
  split <;> omega

/-- A positive start with k trailing ones follows the growing branch k times. -/
theorem growing_prefix (j r q : ℕ) (hq : 0 < q) :
    T^[j] (2^(j+r)*q-1) = 2^r*(3^j*q)-1 := by
  induction j generalizing q with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    rw [show j+1+r = (j+r)+1 by omega, pow_succ]
    rw [show 2^(j+r)*2*q = 2*(2^(j+r)*q) by ring, odd_step _ (by positivity)]
    rw [show 3*(2^(j+r)*q) = 2^(j+r)*(3*q) by ring, ih _ (by positivity)]
    rw [pow_succ]
    ring_nf

/-- Every proposed uniform finite time bound misses some strictly growing prefix. -/
theorem no_uniform_descent (k : ℕ) :
    ∃ n : ℕ, 1 < n ∧ ∀ j < k, T^[j] n < T^[j+1] n := by
  refine ⟨2^k*4-1, ?_, ?_⟩
  · have : 0 < (2:ℕ)^k := by positivity
    omega
  · intro j hj
    obtain ⟨r, hr⟩ : ∃ r, k = j+1+r := ⟨k-(j+1), by omega⟩
    have h := growing_prefix j (r+1) 4 (by decide)
    have h' := growing_prefix (j+1) r 4 (by decide)
    rw [← show k = j+(r+1) by omega] at h
    rw [← hr] at h'
    rw [h,h',pow_succ,pow_succ]
    have hp : 0 < (2:ℕ)^r * 3^j := by positivity
    ring_nf at *
    omega

end Collatz.Terras
