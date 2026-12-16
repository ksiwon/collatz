/-
  Collatz/Basic.lean
  The Collatz map and the statement of the conjecture.
  Core Lean 4 only (no Mathlib dependency).
-/

namespace Collatz

/-- Classic Collatz map: `n/2` if even, `3n+1` if odd. -/
def collatz (n : Nat) : Nat := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- Iterate `collatz` `k` times (self-contained; no Mathlib/core-name dependency). -/
def iterCollatz : Nat → Nat → Nat
  | 0,     n => n
  | (k+1), n => iterCollatz k (collatz n)

/-- `n` reaches `1` under iteration of `collatz`. -/
def ReachesOne (n : Nat) : Prop := ∃ k : Nat, iterCollatz k n = 1

/--
  **Collatz conjecture.** Every positive integer eventually reaches `1`.

  This is an OPEN problem (verified < 2.36×10²¹, no proof as of 2026).
  The `sorry` is an HONEST, flagged gap — not a fake proof.
  A wrong argument would normally fail to compile (trusted base: see README).
-/
theorem collatz_conjecture : ∀ n : Nat, 0 < n → ReachesOne n := by
  sorry

end Collatz
