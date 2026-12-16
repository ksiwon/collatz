import Collatz.Reduction
import Collatz.MeanDrift

/-!
# Sound reductions of the Collatz conjecture

`Reduction.collatz_of_T_descent` assumes the one-step drop `∀ n > 1, T n < n`,
which is **false** (`T 3 = 5`), so that theorem is vacuous.  This file records the
guard and proves the reductions with satisfiable hypotheses:

* `not_T_descent` — the one-step-drop hypothesis is refutable.
* `T_stopping_reaches_one`, `T_stopping_iff`, `collatz_of_T_stopping` — the
  conjecture follows from a **finite stopping time** (`∀ n > 1, ∃ k, T^[k] n < n`),
  which is exactly what the Terras density-1 theorem proves for almost all `n`.
* `T_window_bound`, `T_mean_drift_returns` — mean-drift return theorem for the
  shortcut map: if `(3M+1)^v < 2^u·M^v` and `u·E_k(n) ≤ v·k` for infinitely many `k`
  (`E_k` = number of odd steps among the first `k`), the orbit is `< M` infinitely often.
* `T_reaches_one_iff_mean_drift` — `T` reaches `1` from `n` ⟺ `11·E_k(n) ≤ 6·k`
  for infinitely many `k`.
* `collatz_of_mean_drift` — hence the Collatz conjecture (as stated in `Basic.lean`)
  follows from: every positive `n` has odd-step frequency `≤ 6/11` cofinally.
* `mean_drift_density` — for each `k`, the residues `r < 2^k` violating
  `11·E_k(r) ≤ 6·k` number at most `k·2^k/d²` whenever `11·d ≤ k`
  (fraction `≲ 121/k`): the almost-all version of that hypothesis.
-/

namespace Collatz.Resolution

open Finset Collatz.Terras

/-- **Soundness guard.**  The one-step drop `∀ n > 1, T n < n` is false (`T 3 = 5`). -/
theorem not_T_descent : ¬ (∀ n, 1 < n → T n < n) := by
  intro h
  have h3 := h 3 (by norm_num)
  have h5 : T 3 = 5 := by decide
  omega

theorem T_pos {n : ℕ} (hn : 0 < n) : 0 < T n := by
  unfold T
  split_ifs <;> omega

theorem iterate_T_pos (k : ℕ) {n : ℕ} (hn : 0 < n) : 0 < T^[k] n := by
  induction k with
  | zero => simpa using hn
  | succ k ih => rw [Function.iterate_succ_apply']; exact T_pos ih

/-- **Stopping-time descent.**  If every `n > 1` eventually drops below itself,
`T` reaches `1` from every positive `n`. -/
theorem T_stopping_reaches_one (hdrop : ∀ n, 1 < n → ∃ k, T^[k] n < n) :
    ∀ n, 0 < n → ∃ k, T^[k] n = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with h1 | h1
    · obtain ⟨k, hk⟩ := hdrop n h1
      obtain ⟨j, hj⟩ := ih _ hk (iterate_T_pos k hn)
      exact ⟨j + k, by rw [Function.iterate_add_apply]; exact hj⟩
    · exact ⟨0, by show n = 1; omega⟩

/-- Reaching `1` everywhere ⟺ finite stopping time everywhere. -/
theorem T_stopping_iff :
    (∀ n, 0 < n → ∃ k, T^[k] n = 1) ↔ (∀ n, 1 < n → ∃ k, T^[k] n < n) :=
  ⟨fun h n hn => by
      obtain ⟨k, hk⟩ := h n (by omega)
      exact ⟨k, by omega⟩,
   T_stopping_reaches_one⟩

/-- **The Collatz conjecture follows from finite stopping times.** -/
theorem collatz_of_T_stopping (hdrop : ∀ n, 1 < n → ∃ k, T^[k] n < n) :
    ∀ n, 0 < n → Collatz.ReachesOne n :=
  Collatz.Reduction.collatz_of_T_reaches_one (T_stopping_reaches_one hdrop)

theorem oddSteps_succ (k n : ℕ) : oddSteps (k + 1) n = oddSteps k n + (T^[k] n) % 2 := by
  unfold oddSteps
  exact Finset.sum_range_succ _ k

theorem oddSteps_add (K k n : ℕ) :
    oddSteps (K + k) n = oddSteps K n + oddSteps k (T^[K] n) := by
  unfold oddSteps
  rw [Finset.sum_range_add]
  congr 1
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Nat.add_comm K i, Function.iterate_add_apply]

theorem oddSteps_mono {j k : ℕ} (h : j ≤ k) (n : ℕ) : oddSteps j n ≤ oddSteps k n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [oddSteps_add]
  exact Nat.le_add_right _ _

/-- **Window bound for `T`.**  If the first `k` iterates are all `≥ M`, then
`T^[k] n · 2^k · M^E ≤ (3M+1)^E · n` with `E = oddSteps k n`. -/
theorem T_window_bound (n M : ℕ) (k : ℕ) (hM : ∀ i, i < k → M ≤ T^[i] n) :
    T^[k] n * 2 ^ k * M ^ oddSteps k n ≤ (3 * M + 1) ^ oddSteps k n * n := by
  induction k with
  | zero => simp [oddSteps]
  | succ k ih =>
    have ih' := ih (fun i hi => hM i (Nat.lt_succ_of_lt hi))
    have hy := hM k (Nat.lt_succ_self k)
    have hst := step_two (T^[k] n)
    rw [Function.iterate_succ_apply', oddSteps_succ]
    rcases Nat.mod_two_eq_zero_or_one (T^[k] n) with h0 | h1
    · rw [h0] at hst ⊢
      have hst' : 2 * T (T^[k] n) = T^[k] n := by simpa using hst
      calc T (T^[k] n) * 2 ^ (k + 1) * M ^ (oddSteps k n + 0)
          = (2 * T (T^[k] n)) * 2 ^ k * M ^ oddSteps k n := by ring
        _ = T^[k] n * 2 ^ k * M ^ oddSteps k n := by rw [hst']
        _ ≤ (3 * M + 1) ^ oddSteps k n * n := ih'
        _ = (3 * M + 1) ^ (oddSteps k n + 0) * n := by ring
    · rw [h1] at hst ⊢
      have hst' : 2 * T (T^[k] n) = 3 * T^[k] n + 1 := by simpa using hst
      have h2 : (3 * T^[k] n + 1) * M ≤ (3 * M + 1) * T^[k] n := by nlinarith
      calc T (T^[k] n) * 2 ^ (k + 1) * M ^ (oddSteps k n + 1)
          = (2 * T (T^[k] n)) * M * (2 ^ k * M ^ oddSteps k n) := by ring
        _ = (3 * T^[k] n + 1) * M * (2 ^ k * M ^ oddSteps k n) := by rw [hst']
        _ ≤ (3 * M + 1) * T^[k] n * (2 ^ k * M ^ oddSteps k n) :=
            Nat.mul_le_mul_right _ h2
        _ = (3 * M + 1) * (T^[k] n * 2 ^ k * M ^ oddSteps k n) := by ring
        _ ≤ (3 * M + 1) * ((3 * M + 1) ^ oddSteps k n * n) := Nat.mul_le_mul_left _ ih'
        _ = (3 * M + 1) ^ (oddSteps k n + 1) * n := by ring

/-- Every positive integer has an odd iterate (halving cannot go on forever). -/
theorem exists_odd_iterate : ∀ y, 0 < y → ∃ i, (T^[i] y) % 2 = 1 := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro hy
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · have hT : T y = y / 2 := by unfold T; rw [if_pos h0]
      obtain ⟨i, hi⟩ := ih (y / 2) (by omega) (by omega)
      exact ⟨i + 1, by rw [Function.iterate_succ_apply, hT]; exact hi⟩
    · exact ⟨0, h1⟩

/-- The number of odd steps along a positive orbit is unbounded. -/
theorem oddSteps_unbounded (n : ℕ) (hn : 0 < n) : ∀ B, ∃ k, B ≤ oddSteps k n := by
  intro B
  induction B with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨i, hi⟩ := exists_odd_iterate (T^[k] n) (iterate_T_pos k hn)
    refine ⟨i + k + 1, ?_⟩
    rw [oddSteps_succ, Function.iterate_add_apply, hi]
    have := oddSteps_mono (show k ≤ i + k by omega) n
    omega

/-- **Mean-drift return theorem for the shortcut map.**  Let `(3M+1)^v < 2^u·M^v`.
If `u·E_k(n) ≤ v·k` for infinitely many `k`, the orbit of `n` is below `M`
infinitely often. -/
theorem T_mean_drift_returns (n u v M : ℕ) (hn : 0 < n)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v)
    (hdrift : ∀ N, ∃ k, N ≤ k ∧ u * oddSteps k n ≤ v * k) :
    ∀ K, ∃ i, K ≤ i ∧ T^[i] n < M := by
  intro K
  by_contra hcon
  push_neg at hcon
  obtain ⟨A, hA⟩ : ∃ A, A = (3 * M + 1) ^ v := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = (T^[K] n) ^ v * 2 ^ (v * K) := ⟨_, rfl⟩
  obtain ⟨k0, hk0⟩ := oddSteps_unbounded (T^[K] n) (iterate_T_pos K hn) (C * A + 1)
  obtain ⟨k', hk', hdr⟩ := hdrift (K + k0)
  obtain ⟨k, rfl⟩ : ∃ k, k' = K + k := ⟨k' - K, by omega⟩
  have hkk : k0 ≤ k := by omega
  have hE := oddSteps_mono hkk (T^[K] n)
  rw [oddSteps_add] at hdr
  have hw := T_window_bound (T^[K] n) M k (fun i _ => by
    have := hcon (K + i) (Nat.le_add_right K i)
    rw [Nat.add_comm K i, Function.iterate_add_apply] at this
    exact this)
  obtain ⟨E, hEdef⟩ : ∃ E, E = oddSteps k (T^[K] n) := ⟨_, rfl⟩
  rw [← hEdef] at hdr hE hw
  rw [Nat.mul_add, Nat.mul_add] at hdr
  have huE : u * E ≤ v * K + v * k := by omega
  have hwv := Nat.pow_le_pow_left hw v
  have hx1 : 0 < (T^[k] (T^[K] n)) ^ v :=
    pow_pos (iterate_T_pos k (iterate_T_pos K hn)) v
  have h2 : 2 ^ (u * E) ≤ 2 ^ (v * K + v * k) := Nat.pow_le_pow_right (by norm_num) huE
  have hB : (2 ^ u * M ^ v) ^ E ≤ A ^ E * C := by
    calc (2 ^ u * M ^ v) ^ E = 2 ^ (u * E) * (M ^ E) ^ v := by ring
      _ ≤ 2 ^ (v * K + v * k) * (M ^ E) ^ v := Nat.mul_le_mul_right _ h2
      _ ≤ (T^[k] (T^[K] n)) ^ v * (2 ^ (v * K + v * k) * (M ^ E) ^ v) :=
          Nat.le_mul_of_pos_left _ hx1
      _ = (T^[k] (T^[K] n) * 2 ^ k * M ^ E) ^ v * 2 ^ (v * K) := by ring
      _ ≤ ((3 * M + 1) ^ E * T^[K] n) ^ v * 2 ^ (v * K) := Nat.mul_le_mul_right _ hwv
      _ = A ^ E * C := by rw [hA, hC]; ring
  have hAB : A + 1 ≤ 2 ^ u * M ^ v := by rw [hA]; exact hM
  have h3 : (A + 1) ^ E ≤ (2 ^ u * M ^ v) ^ E := Nat.pow_le_pow_left hAB E
  have h4 : A ^ E * (A + E) ≤ A ^ E * (C * A) := by
    calc A ^ E * (A + E) ≤ (A + 1) ^ E * A := Collatz.Cycle.bernoulli_nat A E
      _ ≤ (2 ^ u * M ^ v) ^ E * A := Nat.mul_le_mul_right _ h3
      _ ≤ A ^ E * C * A := Nat.mul_le_mul_right _ hB
      _ = A ^ E * (C * A) := by ring
  have hA0 : 0 < A := by rw [hA]; positivity
  have h5 : A + E ≤ C * A := Nat.le_of_mul_le_mul_left h4 (pow_pos hA0 E)
  omega

/-- Odd-step frequency `≤ 6/11` cofinally ⟹ `T` reaches `1`. -/
theorem T_reaches_one_of_mean_drift (n : ℕ) (hn : 0 < n)
    (hdrift : ∀ N, ∃ k, N ≤ k ∧ 11 * oddSteps k n ≤ 6 * k) : ∃ k, T^[k] n = 1 := by
  obtain ⟨i, _, hi⟩ := T_mean_drift_returns n 11 6 2 hn (by norm_num) hdrift 0
  exact ⟨i, by have := iterate_T_pos i hn; omega⟩

/-- On the trivial cycle `1 → 2 → 1`: after `2j` steps we are at `1` with `j` odd steps. -/
theorem T_one_cycle (j : ℕ) : T^[2 * j] 1 = 1 ∧ oddSteps (2 * j) 1 = j := by
  induction j with
  | zero => simp [oddSteps]
  | succ j ih =>
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by ring
    have hT1 : T 1 = 2 := by decide
    have hT2 : T 2 = 1 := by decide
    have a1 : T^[2 * j + 1] 1 = 2 := by rw [Function.iterate_succ_apply', ih.1, hT1]
    have a2 : T^[2 * j + 1 + 1] 1 = 1 := by rw [Function.iterate_succ_apply', a1, hT2]
    have o1 : oddSteps (2 * j + 1) 1 = j + 1 := by
      have h := oddSteps_succ (2 * j) 1
      rw [ih.2, ih.1] at h
      simpa using h
    have o2 : oddSteps (2 * j + 1 + 1) 1 = j + 1 := by
      have h := oddSteps_succ (2 * j + 1) 1
      rw [o1, a1] at h
      simpa using h
    rw [e]
    exact ⟨a2, o2⟩

/-- Conversely, an orbit reaching `1` has odd-step frequency `≤ 6/11` cofinally. -/
theorem T_mean_drift_of_reaches_one (n : ℕ) (h1 : ∃ k, T^[k] n = 1) :
    ∀ N, ∃ k, N ≤ k ∧ 11 * oddSteps k n ≤ 6 * k := by
  obtain ⟨k0, hk0⟩ := h1
  intro N
  refine ⟨k0 + 2 * (N + 11 * k0), by omega, ?_⟩
  rw [oddSteps_add, hk0, (T_one_cycle (N + 11 * k0)).2]
  have := oddSteps_le k0 n
  omega

/-- **Equivalence.**  `T` reaches `1` from `n` ⟺ `11·E_k(n) ≤ 6·k` infinitely often. -/
theorem T_reaches_one_iff_mean_drift (n : ℕ) (hn : 0 < n) :
    (∃ k, T^[k] n = 1) ↔ ∀ N, ∃ k, N ≤ k ∧ 11 * oddSteps k n ≤ 6 * k :=
  ⟨T_mean_drift_of_reaches_one n, T_reaches_one_of_mean_drift n hn⟩

/-- **The Collatz conjecture follows from a cofinal mean-drift bound.** -/
theorem collatz_of_mean_drift
    (h : ∀ n, 0 < n → ∀ N, ∃ k, N ≤ k ∧ 11 * oddSteps k n ≤ 6 * k) :
    ∀ n, 0 < n → Collatz.ReachesOne n :=
  Collatz.Reduction.collatz_of_T_reaches_one
    (fun n hn => T_reaches_one_of_mean_drift n hn (h n hn))

/-- **Almost-all version of the mean-drift hypothesis.**  Among the residues
`r < 2^k`, those with `11·E_k(r) > 6·k` number at most `k·2^k/d²` for any `d` with
`11·d ≤ k`. -/
theorem mean_drift_density (k d : ℕ) (hd : 11 * d ≤ k) :
    (((Finset.range (2 ^ k)).filter
        (fun r => 6 * k < 11 * oddSteps k r)).card : ℤ) * (d : ℤ) ^ 2
      ≤ (k : ℤ) * 2 ^ k := by
  have hsub : (Finset.range (2 ^ k)).filter (fun r => 6 * k < 11 * oddSteps k r)
      ⊆ (Finset.range (2 ^ k)).filter
          (fun r => (d : ℤ) ≤ |2 * (oddSteps k r : ℤ) - (k : ℤ)|) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have h1 : (6 * k : ℤ) < 11 * (oddSteps k r : ℤ) := by exact_mod_cast hr.2
    have h2 : (11 * d : ℤ) ≤ k := by exact_mod_cast hd
    exact le_trans (by linarith) (le_abs_self _)
  have hc : (((Finset.range (2 ^ k)).filter
        (fun r => 6 * k < 11 * oddSteps k r)).card : ℤ)
      ≤ ((Finset.range (2 ^ k)).filter
          (fun r => (d : ℤ) ≤ |2 * (oddSteps k r : ℤ) - (k : ℤ)|)).card := by
    exact_mod_cast Finset.card_le_card hsub
  exact le_trans (mul_le_mul_of_nonneg_right hc (sq_nonneg _)) (density_concentration k d)

/-- Converse embedding: if the classic map reaches `1` from `n > 0` in `j` steps,
the shortcut map reaches `1` from `n` (the only points `T` skips are of the form
`3m+1 ≠ 1`). -/
theorem T_reaches_one_of_iterCollatz :
    ∀ j n, 0 < n → Collatz.iterCollatz j n = 1 → ∃ k, T^[k] n = 1 := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro n hn h
    rcases Nat.even_or_odd n with he | ho
    · have h0 : n % 2 = 0 := Nat.even_iff.mp he
      cases j with
      | zero => exact ⟨0, h⟩
      | succ j =>
        have hc : Collatz.collatz n = T n := by
          unfold Collatz.collatz T
          rw [if_pos h0, if_pos h0]
        have h' : Collatz.iterCollatz j (T n) = 1 := by rw [← hc]; exact h
        obtain ⟨k, hk⟩ := ih j (Nat.lt_succ_self j) (T n) (T_pos hn) h'
        exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩
    · have h1 : n % 2 = 1 := Nat.odd_iff.mp ho
      have hcn : Collatz.collatz n = 3 * n + 1 := by
        unfold Collatz.collatz; rw [if_neg (by omega)]
      cases j with
      | zero => exact ⟨0, h⟩
      | succ j =>
        cases j with
        | zero =>
          exfalso
          have h1' : Collatz.iterCollatz 1 n = Collatz.collatz n := rfl
          rw [h1', hcn] at h
          omega
        | succ j =>
          have hcc : Collatz.collatz (Collatz.collatz n) = T n := by
            rw [hcn]
            unfold Collatz.collatz T
            rw [if_pos (by omega : (3 * n + 1) % 2 = 0), if_neg (by omega : ¬ n % 2 = 0)]
          have h' : Collatz.iterCollatz j (T n) = 1 := by rw [← hcc]; exact h
          obtain ⟨k, hk⟩ := ih j (by omega) (T n) (T_pos hn) h'
          exact ⟨k + 1, by rw [Function.iterate_succ_apply]; exact hk⟩

/-- For `n > 0`: the shortcut map reaches `1` ⟺ the classic map does. -/
theorem T_reaches_one_iff_reachesOne (n : ℕ) (hn : 0 < n) :
    (∃ k, T^[k] n = 1) ↔ Collatz.ReachesOne n :=
  ⟨Collatz.Reduction.reachesOne_of_T, fun ⟨j, hj⟩ => T_reaches_one_of_iterCollatz j n hn hj⟩

/-- **The Collatz conjecture is equivalent to a cofinal mean-drift bound**: every
positive `n` has at most `6k/11` odd steps among its first `k` shortcut steps, for
infinitely many `k`. -/
theorem collatz_iff_mean_drift :
    (∀ n, 0 < n → Collatz.ReachesOne n)
      ↔ (∀ n, 0 < n → ∀ N, ∃ k, N ≤ k ∧ 11 * oddSteps k n ≤ 6 * k) :=
  ⟨fun h n hn =>
      T_mean_drift_of_reaches_one n ((T_reaches_one_iff_reachesOne n hn).mpr (h n hn)),
   collatz_of_mean_drift⟩

/-- **The Collatz conjecture is equivalent to finite stopping times** of the
shortcut map. -/
theorem collatz_iff_T_stopping :
    (∀ n, 0 < n → Collatz.ReachesOne n) ↔ (∀ n, 1 < n → ∃ k, T^[k] n < n) :=
  ⟨fun h => T_stopping_iff.mp
      (fun n hn => (T_reaches_one_iff_reachesOne n hn).mpr (h n hn)),
   collatz_of_T_stopping⟩

/-- **Counterexamples under a verification floor.**  Assume every positive
`m < B` reaches `1` (external computation; `B = 2^71` at the time of writing).  If
`n` does not reach `1`, then for every admissible `(u,v,M)` with `M ≤ B` the orbit
of `n` eventually has more than `(v/u)·k` odd steps among its first `k` shortcut
steps: its slope `k/E_k` is eventually `< u/v`.  With `M = B` this confines every
counterexample — divergent or cyclic — to slopes below `log₂(3 + 1/B)`. -/
theorem counterexample_drift_of_floor (B u v M : ℕ) (hMB : M ≤ B)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v)
    (hfloor : ∀ m, 0 < m → m < B → Collatz.ReachesOne m)
    (n : ℕ) (hn : 0 < n) (hne : ¬ Collatz.ReachesOne n) :
    ∃ N, ∀ k, N ≤ k → v * k < u * oddSteps k n := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, _, hi⟩ := T_mean_drift_returns n u v M hn hM hcon 0
  have hpos := iterate_T_pos i hn
  have h1 := hfloor (T^[i] n) hpos (lt_of_lt_of_le hi hMB)
  obtain ⟨k, hk⟩ := (T_reaches_one_iff_reachesOne _ hpos).mpr h1
  exact hne ((T_reaches_one_iff_reachesOne n hn).mp
    ⟨k + i, by rw [Function.iterate_add_apply]; exact hk⟩)

end Collatz.Resolution

#print axioms Collatz.Resolution.counterexample_drift_of_floor

#print axioms Collatz.Resolution.collatz_iff_mean_drift
#print axioms Collatz.Resolution.collatz_iff_T_stopping
#print axioms Collatz.Resolution.not_T_descent
#print axioms Collatz.Resolution.collatz_of_T_stopping
#print axioms Collatz.Resolution.T_mean_drift_returns
#print axioms Collatz.Resolution.T_reaches_one_iff_mean_drift
#print axioms Collatz.Resolution.collatz_of_mean_drift
#print axioms Collatz.Resolution.mean_drift_density
