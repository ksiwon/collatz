import Mathlib
import Collatz.Basic
import Collatz.Terras

/-!
# Reduction: shortcut map ⇒ classic Collatz

Connects the Terras shortcut map `T` (on which the density-1 theorem and the
block/envelope framework are stated) to the *classic* Collatz map and the actual
`Collatz.collatz_conjecture`.

Each `T`-step is one or two classic `collatz` steps:
* `n` even: `T n = n/2 = collatz n`;
* `n` odd : `T n = (3n+1)/2 = collatz (collatz n)`  (since `collatz n = 3n+1`).

Hence a `T`-orbit reaching `1` embeds into a `collatz`-orbit reaching `1`, so
**`T` reaching `1` from every positive `n` implies the Collatz conjecture.**
This makes the Terras results (e.g. `density_one_limit`) genuine partial progress
on the actual conjecture statement, not a different problem.
-/

namespace Collatz.Reduction

/-- Iteration composes: `iterCollatz (a+b) = iterCollatz a ∘ iterCollatz b`. -/
theorem iterCollatz_add (a b n : ℕ) :
    Collatz.iterCollatz (a + b) n = Collatz.iterCollatz a (Collatz.iterCollatz b n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    have h1 : Collatz.iterCollatz (b + 1) n = Collatz.iterCollatz b (Collatz.collatz n) := rfl
    have h2 : Collatz.iterCollatz (a + (b + 1)) n
        = Collatz.iterCollatz (a + b) (Collatz.collatz n) := rfl
    rw [h2, h1, ih (Collatz.collatz n)]

/-- One `T`-step is realised by one or two classic `collatz` steps. -/
theorem T_step (n : ℕ) : ∃ j, Collatz.iterCollatz j n = Collatz.Terras.T n := by
  rcases Nat.even_or_odd n with he | ho
  · refine ⟨1, ?_⟩
    have h0 : n % 2 = 0 := Nat.even_iff.mp he
    show Collatz.collatz n = Collatz.Terras.T n
    unfold Collatz.collatz Collatz.Terras.T
    rw [if_pos h0, if_pos h0]
  · refine ⟨2, ?_⟩
    have h1 : n % 2 = 1 := Nat.odd_iff.mp ho
    show Collatz.collatz (Collatz.collatz n) = Collatz.Terras.T n
    have hcn : Collatz.collatz n = 3 * n + 1 := by
      unfold Collatz.collatz; rw [if_neg (by omega)]
    rw [hcn]
    unfold Collatz.collatz Collatz.Terras.T
    rw [if_pos (by omega : (3 * n + 1) % 2 = 0), if_neg (by omega : ¬ n % 2 = 0)]

/-- A `k`-fold `T`-orbit is realised by some number of classic `collatz` steps. -/
theorem iterCollatz_of_T (k : ℕ) : ∀ n, ∃ j, Collatz.iterCollatz j n = (Collatz.Terras.T)^[k] n := by
  induction k with
  | zero => intro n; exact ⟨0, rfl⟩
  | succ k ih =>
    intro n
    obtain ⟨j0, hj0⟩ := T_step n
    obtain ⟨j1, hj1⟩ := ih (Collatz.Terras.T n)
    refine ⟨j1 + j0, ?_⟩
    rw [iterCollatz_add, hj0, hj1, Function.iterate_succ_apply]

/-- **Reduction.**  If the shortcut map `T` reaches `1` from `n`, so does the
classic Collatz map. -/
theorem reachesOne_of_T {n : ℕ} (h : ∃ k, (Collatz.Terras.T)^[k] n = 1) :
    Collatz.ReachesOne n := by
  obtain ⟨k, hk⟩ := h
  obtain ⟨j, hj⟩ := iterCollatz_of_T k n
  exact ⟨j, by rw [hj, hk]⟩

/-- **The Collatz conjecture reduces to shortcut-map convergence.**  If `T` reaches
`1` from every positive integer, the Collatz conjecture holds.  (So the Terras
density-1 theorem — almost every `n` drops under `T` — is genuine partial progress
toward this hypothesis.) -/
theorem collatz_of_T_reaches_one
    (hT : ∀ n, 0 < n → ∃ k, (Collatz.Terras.T)^[k] n = 1) :
    ∀ n, 0 < n → Collatz.ReachesOne n :=
  fun n hn => reachesOne_of_T (hT n hn)

/-- **Infinite descent.**  If *every* `n > 1` strictly drops under one `T`-step
(`T n < n`), then `T` reaches `1` from every positive `n` (strong induction). -/
theorem T_descent_reaches_one (hdrop : ∀ n, 1 < n → Collatz.Terras.T n < n) :
    ∀ n, 0 < n → ∃ k, (Collatz.Terras.T)^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · have hlt : Collatz.Terras.T n < n := hdrop n h1
      have hpos : 0 < Collatz.Terras.T n := by
        rcases Nat.even_or_odd n with he | ho
        · have hp : n % 2 = 0 := Nat.even_iff.mp he
          unfold Collatz.Terras.T; rw [if_pos hp]; omega
        · have hp : n % 2 = 1 := Nat.odd_iff.mp ho
          unfold Collatz.Terras.T; rw [if_neg (by omega)]; omega
      obtain ⟨k, hk⟩ := ih (Collatz.Terras.T n) hlt hpos
      exact ⟨k + 1, by rw [Function.iterate_succ_apply, hk]⟩
    · have hn1 : n = 1 := by omega
      exact ⟨0, by subst hn1; rfl⟩

/-- **The Collatz conjecture reduces to a one-step drop for the shortcut map.**
If every `n > 1` satisfies `T n < n`, the Collatz conjecture holds.  This is the
target of the Terras density-1 theorem (`density_one_limit`), which establishes
the *almost-all* version; the gap from "almost all drop" to "all drop" is exactly
the divergence wall. -/
theorem collatz_of_T_descent (hdrop : ∀ n, 1 < n → Collatz.Terras.T n < n) :
    ∀ n, 0 < n → Collatz.ReachesOne n :=
  collatz_of_T_reaches_one (T_descent_reaches_one hdrop)

end Collatz.Reduction

#print axioms Collatz.Reduction.iterCollatz_add
#print axioms Collatz.Reduction.T_step
#print axioms Collatz.Reduction.reachesOne_of_T
#print axioms Collatz.Reduction.collatz_of_T_reaches_one
#print axioms Collatz.Reduction.T_descent_reaches_one
#print axioms Collatz.Reduction.collatz_of_T_descent
