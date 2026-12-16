import Collatz.Drift

/-!
# Mean-drift resolution (replaces the per-step drift hypothesis)

`Drift.lean` resolves a trajectory under the *per-step* hypothesis `a_i ≥ 2` for
all `i`, which essentially only the orbit of `1` satisfies.  The envelope route
(`M2d.caseI_no_div`) assumes `V̄ < 1.599` cofinally, which fails on typical orbits
(mean block length is `2`).  This file proves the statement with the *right*
hypothesis — a cofinal **mean** drift — which every trajectory reaching `1`
satisfies:

* `window_bound` — on a window where all elements are `≥ M`,
  `x_{K+m}·2^{S_{K+m}}·M^m ≤ (3M+1)^m·x_K·2^{S_K}`.
* `mean_drift_returns` — if `(3M+1)^v < 2^u·M^v` and `v·S_m ≥ u·m` for infinitely
  many `m`, the trajectory is `< M` infinitely often.
* `reaches_one_of_mean_drift` — `(u,v,M) = (11,6,2)`: mean drift `≥ 11/6`
  cofinally ⟹ the trajectory reaches `1`.
* `reaches_one_iff_mean_drift` — for odd trajectories this is an equivalence.
* `mean_drift_lt_of_tendsto` — a trajectory tending to infinity has
  `S_m/m < u/v` eventually, for every admissible `(u,v,M)`; instances `8/5`
  and `27/17 ≈ 1.5882` (vs `log₂ 3 ≈ 1.5850`).
* `odd_part_unique`, `eventually_periodic_of_bounded`, `trichotomy_strong` — the
  trichotomy with real content: a bounded odd trajectory is eventually periodic.
* `eventually_periodic_of_mean_drift` — cofinal mean drift ⟹ eventually periodic.
* `tendsto_of_diverges`, `trichotomy_tendsto`, `mean_drift_lt_of_diverges` — an
  unbounded odd trajectory tends to infinity; the classical trichotomy
  (reaches `1` / enters a nontrivial cycle / tends to infinity).
* `exists_admissible`, `mean_drift_limsup_of_tendsto` — every `u/v` with
  `3^v < 2^u` is admissible for some `M`; hence `limsup S_m/m ≤ log₂ 3` on a
  trajectory tending to infinity.
* `mean_drift_lt_of_eventually_ge` — the same conclusion from an eventual floor.
-/

namespace Collatz.Cycle

open Finset

/-- Bernoulli in `ℕ`: `A^m·(A+m) ≤ (A+1)^m·A`. -/
theorem bernoulli_nat (A m : ℕ) : A ^ m * (A + m) ≤ (A + 1) ^ m * A := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : A ^ m ≤ (A + 1) ^ m := Nat.pow_le_pow_left (Nat.le_succ A) m
    calc A ^ (m + 1) * (A + (m + 1)) = A * (A ^ m * (A + m)) + A ^ m * A := by ring
      _ ≤ A * ((A + 1) ^ m * A) + (A + 1) ^ m * A :=
          Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.mul_le_mul_right _ h1)
      _ = (A + 1) ^ (m + 1) * A := by ring

/-- **Window bound.**  If `x_i ≥ M` for all `i ≥ K`, then
`x_{K+m}·2^{S_{K+m}}·M^m ≤ (3M+1)^m·(x_K·2^{S_K})`. -/
theorem window_bound (x a : ℕ → ℕ) (M K : ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1))
    (hM : ∀ i, K ≤ i → M ≤ x i) (m : ℕ) :
    x (K + m) * 2 ^ (∑ j ∈ range (K + m), a j) * M ^ m
      ≤ (3 * M + 1) ^ m * (x K * 2 ^ (∑ j ∈ range K, a j)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs := hstep (K + m)
    have hx := hM (K + m) (Nat.le_add_right K m)
    have h1 : (3 * x (K + m) + 1) * M ≤ (3 * M + 1) * x (K + m) := by nlinarith
    have hsum : ∑ j ∈ range (K + (m + 1)), a j
        = (∑ j ∈ range (K + m), a j) + a (K + m) := Finset.sum_range_succ a (K + m)
    rw [hsum]
    calc x (K + (m + 1)) * 2 ^ ((∑ j ∈ range (K + m), a j) + a (K + m)) * M ^ (m + 1)
        = (2 ^ a (K + m) * x (K + m + 1)) * M
            * (2 ^ (∑ j ∈ range (K + m), a j) * M ^ m) := by
          rw [show K + (m + 1) = K + m + 1 from rfl]; ring
      _ = (3 * x (K + m) + 1) * M * (2 ^ (∑ j ∈ range (K + m), a j) * M ^ m) := by
          rw [← hs]
      _ ≤ (3 * M + 1) * x (K + m) * (2 ^ (∑ j ∈ range (K + m), a j) * M ^ m) :=
          Nat.mul_le_mul_right _ h1
      _ = (3 * M + 1) * (x (K + m) * 2 ^ (∑ j ∈ range (K + m), a j) * M ^ m) := by ring
      _ ≤ (3 * M + 1) * ((3 * M + 1) ^ m * (x K * 2 ^ (∑ j ∈ range K, a j))) :=
          Nat.mul_le_mul_left _ ih
      _ = (3 * M + 1) ^ (m + 1) * (x K * 2 ^ (∑ j ∈ range K, a j)) := by ring

/-- **Mean-drift return theorem.**  Let `(3M+1)^v < 2^u·M^v` (so `u/v > log₂(3+1/M)`).
If `v·S_m ≥ u·m` for infinitely many `m`, the trajectory is below `M` infinitely
often. -/
theorem mean_drift_returns (x a : ℕ → ℕ) (u v M : ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hpos : ∀ i, 0 < x i)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v)
    (hdrift : ∀ N, ∃ m, N ≤ m ∧ u * m ≤ v * ∑ j ∈ range m, a j) :
    ∀ K, ∃ i, K ≤ i ∧ x i < M := by
  intro K
  by_contra hcon
  push_neg at hcon
  obtain ⟨A, hA⟩ : ∃ A, A = (3 * M + 1) ^ v := ⟨_, rfl⟩
  obtain ⟨C, hC⟩ : ∃ C, C = x K ^ v * 2 ^ (v * ∑ j ∈ range K, a j) := ⟨_, rfl⟩
  obtain ⟨m', hm', hdr⟩ := hdrift (K + A * C + 1)
  obtain ⟨m, rfl⟩ : ∃ m, m' = K + m := ⟨m' - K, by omega⟩
  have hmbig : A * C + 1 ≤ m := by omega
  have hw := window_bound x a M K hstep hcon m
  have hwv := Nat.pow_le_pow_left hw v
  have hx1 : 0 < x (K + m) ^ v := pow_pos (hpos _) v
  have h2 : 2 ^ (u * (K + m)) ≤ 2 ^ (v * ∑ j ∈ range (K + m), a j) :=
    Nat.pow_le_pow_right (by norm_num) hdr
  have hB : (2 ^ u * M ^ v) ^ m ≤ A ^ m * C := by
    calc (2 ^ u * M ^ v) ^ m ≤ 2 ^ (u * K) * (2 ^ u * M ^ v) ^ m :=
          Nat.le_mul_of_pos_left _ (by positivity)
      _ = 2 ^ (u * (K + m)) * (M ^ m) ^ v := by ring
      _ ≤ 2 ^ (v * ∑ j ∈ range (K + m), a j) * (M ^ m) ^ v := Nat.mul_le_mul_right _ h2
      _ ≤ x (K + m) ^ v * (2 ^ (v * ∑ j ∈ range (K + m), a j) * (M ^ m) ^ v) :=
          Nat.le_mul_of_pos_left _ hx1
      _ = (x (K + m) * 2 ^ (∑ j ∈ range (K + m), a j) * M ^ m) ^ v := by ring
      _ ≤ ((3 * M + 1) ^ m * (x K * 2 ^ (∑ j ∈ range K, a j))) ^ v := hwv
      _ = A ^ m * C := by rw [hA, hC]; ring
  have hAB : A + 1 ≤ 2 ^ u * M ^ v := by rw [hA]; exact hM
  have h3 : (A + 1) ^ m ≤ (2 ^ u * M ^ v) ^ m := Nat.pow_le_pow_left hAB m
  have h4 : A ^ m * (A + m) ≤ A ^ m * (C * A) := by
    calc A ^ m * (A + m) ≤ (A + 1) ^ m * A := bernoulli_nat A m
      _ ≤ (2 ^ u * M ^ v) ^ m * A := Nat.mul_le_mul_right _ h3
      _ ≤ A ^ m * C * A := Nat.mul_le_mul_right _ hB
      _ = A ^ m * (C * A) := by ring
  have hA0 : 0 < A := by rw [hA]; positivity
  have h5 : A + m ≤ C * A := Nat.le_of_mul_le_mul_left h4 (pow_pos hA0 m)
  have h6 : C * A = A * C := Nat.mul_comm _ _
  omega

/-- **Mean drift `≥ 11/6` cofinally ⟹ the trajectory reaches `1`** (infinitely often). -/
theorem reaches_one_of_mean_drift (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hpos : ∀ i, 0 < x i)
    (hdrift : ∀ N, ∃ m, N ≤ m ∧ 11 * m ≤ 6 * ∑ j ∈ range m, a j) :
    ∀ K, ∃ i, K ≤ i ∧ x i = 1 := by
  intro K
  obtain ⟨i, hi, hlt⟩ := mean_drift_returns x a 11 6 2 hstep hpos (by norm_num) hdrift K
  exact ⟨i, hi, by have := hpos i; omega⟩

/-- At `1`, an odd successor forces `a = 2` and the successor is `1`. -/
theorem step_at_one (a y : ℕ) (hy : y % 2 = 1) (h : 3 * 1 + 1 = 2 ^ a * y) :
    a = 2 ∧ y = 1 := by
  have hdvd : y ∣ 4 := ⟨2 ^ a, by rw [Nat.mul_comm]; exact h⟩
  have hle : y ≤ 4 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases y
  · omega
  · refine ⟨?_, rfl⟩
    have h4 : 2 ^ a = 2 ^ 2 := by omega
    exact Nat.pow_right_injective (le_refl 2) h4
  · omega
  · omega
  · omega

/-- Converse: an odd trajectory reaching `1` has mean drift `≥ 11/6` cofinally. -/
theorem mean_drift_of_reaches_one (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1)
    (h1 : ∃ i, x i = 1) :
    ∀ N, ∃ m, N ≤ m ∧ 11 * m ≤ 6 * ∑ j ∈ range m, a j := by
  obtain ⟨i0, hi0⟩ := h1
  have hall : ∀ k, x (i0 + k) = 1 ∧ a (i0 + k) = 2 := by
    intro k
    induction k with
    | zero =>
      have hs := hstep i0
      rw [hi0] at hs
      exact ⟨hi0, (step_at_one _ _ (hodd _) hs).1⟩
    | succ k ih =>
      have hs := hstep (i0 + k)
      rw [ih.1] at hs
      have hx : x (i0 + (k + 1)) = 1 := (step_at_one _ _ (hodd _) hs).2
      have hs' := hstep (i0 + (k + 1))
      rw [hx] at hs'
      exact ⟨hx, (step_at_one _ _ (hodd _) hs').1⟩
  intro N
  refine ⟨i0 + (N + 11 * i0), by omega, ?_⟩
  have hsum : ∑ j ∈ range (i0 + (N + 11 * i0)), a j
      = (∑ j ∈ range i0, a j) + ∑ j ∈ range (N + 11 * i0), a (i0 + j) :=
    Finset.sum_range_add a i0 (N + 11 * i0)
  have hconst : ∑ j ∈ range (N + 11 * i0), a (i0 + j) = (N + 11 * i0) * 2 := by
    rw [Finset.sum_congr rfl (fun j _ => (hall j).2)]
    simp
  rw [hsum, hconst]
  omega

/-- **Equivalence** for odd positive trajectories: reaching `1` ⟺ cofinal mean drift
`≥ 11/6`. -/
theorem reaches_one_iff_mean_drift (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1) :
    (∃ i, x i = 1) ↔ ∀ N, ∃ m, N ≤ m ∧ 11 * m ≤ 6 * ∑ j ∈ range m, a j := by
  have hpos : ∀ i, 0 < x i := fun i => by have := hodd i; omega
  constructor
  · exact mean_drift_of_reaches_one x a hstep hodd
  · intro h
    obtain ⟨i, _, hi⟩ := reaches_one_of_mean_drift x a hstep hpos h 0
    exact ⟨i, hi⟩

/-- **A trajectory tending to infinity has small mean drift.**  For admissible
`(u,v,M)`: eventually `v·S_m < u·m`. -/
theorem mean_drift_lt_of_tendsto (x a : ℕ → ℕ) (u v M : ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hpos : ∀ i, 0 < x i)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v)
    (hdiv : ∀ B, ∃ K, ∀ i, K ≤ i → B ≤ x i) :
    ∃ N, ∀ m, N ≤ m → v * ∑ j ∈ range m, a j < u * m := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨K, hK⟩ := hdiv M
  obtain ⟨i, hi, hlt⟩ := mean_drift_returns x a u v M hstep hpos hM hcon K
  have := hK i hi
  omega

/-- Instance: a trajectory tending to infinity has `S_m/m < 8/5` eventually. -/
theorem mean_drift_lt_8_5_of_tendsto (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hpos : ∀ i, 0 < x i)
    (hdiv : ∀ B, ∃ K, ∀ i, K ≤ i → B ≤ x i) :
    ∃ N, ∀ m, N ≤ m → 5 * ∑ j ∈ range m, a j < 8 * m :=
  mean_drift_lt_of_tendsto x a 8 5 32 hstep hpos (by norm_num) hdiv

/-- Instance: a trajectory tending to infinity has `S_m/m < 27/17 ≈ 1.5882`
eventually (`log₂ 3 ≈ 1.5850`). -/
theorem mean_drift_lt_27_17_of_tendsto (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hpos : ∀ i, 0 < x i)
    (hdiv : ∀ B, ∃ K, ∀ i, K ≤ i → B ≤ x i) :
    ∃ N, ∀ m, N ≤ m → 17 * ∑ j ∈ range m, a j < 27 * m :=
  mean_drift_lt_of_tendsto x a 27 17 200 hstep hpos (by norm_num) hdiv

/-- Uniqueness of the odd part: `2^a·y = 2^b·z` with `y`, `z` odd forces `a = b`, `y = z`. -/
theorem odd_part_unique (a b y z : ℕ) (hy : y % 2 = 1) (hz : z % 2 = 1)
    (h : 2 ^ a * y = 2 ^ b * z) : a = b ∧ y = z := by
  wlog hab : a ≤ b generalizing a b y z
  · have := this b a z y hz hy h.symm (le_of_not_le hab)
    exact ⟨this.1.symm, this.2.symm⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  rw [pow_add, mul_assoc] at h
  have h' : y = 2 ^ d * z := Nat.eq_of_mul_eq_mul_left (by positivity) h
  cases d with
  | zero => exact ⟨by simp, by simpa using h'⟩
  | succ d =>
    exfalso
    have : 2 ∣ y := ⟨2 ^ d * z, by rw [h', pow_succ]; ring⟩
    omega

/-- A bounded sequence of naturals repeats a value. -/
theorem exists_repeat (x : ℕ → ℕ) (B : ℕ) (hB : ∀ i, x i ≤ B) :
    ∃ i j, i < j ∧ x i = x j := by
  by_contra h
  push_neg at h
  have hinj : Function.Injective
      (fun i : Fin (B + 2) => (⟨x i, Nat.lt_succ_of_le (hB i)⟩ : Fin (B + 1))) := by
    intro i j hij
    have hv : x i = x j := congrArg Fin.val hij
    by_contra hne
    rcases Nat.lt_or_gt_of_ne (fun h' => hne (Fin.ext h')) with hlt | hgt
    · exact h i j hlt hv
    · exact h j i hgt hv.symm
  have hcard := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, Fintype.card_fin] at hcard
  omega

/-- A repeated value in an odd trajectory propagates: the trajectory is periodic
from there on. -/
theorem periodic_of_repeat (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1)
    (i j : ℕ) (he : x i = x j) : ∀ k, x (j + k) = x (i + k) := by
  intro k
  induction k with
  | zero => exact he.symm
  | succ k ih =>
    have h : 2 ^ a (j + k) * x (j + k + 1) = 2 ^ a (i + k) * x (i + k + 1) := by
      rw [← hstep, ← hstep, ih]
    exact (odd_part_unique _ _ _ _ (hodd _) (hodd _) h).2

/-- **A bounded odd trajectory is eventually periodic.** -/
theorem eventually_periodic_of_bounded (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1)
    (B : ℕ) (hB : ∀ i, x i ≤ B) :
    ∃ i p, 0 < p ∧ ∀ k, x (i + p + k) = x (i + k) := by
  obtain ⟨i, j, hij, he⟩ := exists_repeat x B hB
  refine ⟨i, j - i, by omega, fun k => ?_⟩
  have hj : i + (j - i) = j := by omega
  rw [hj]
  exact periodic_of_repeat x a hstep hodd i j he k

/-- **Trichotomy with content.**  An odd trajectory reaches `1`, or never reaches
`1` and is eventually periodic (a nontrivial cycle), or is unbounded. -/
theorem trichotomy_strong (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1) :
    (∃ m, x m = 1)
      ∨ ((∀ m, x m ≠ 1) ∧ ∃ i p, 0 < p ∧ ∀ k, x (i + p + k) = x (i + k))
      ∨ Diverges x := by
  by_cases hd : Diverges x
  · exact Or.inr (Or.inr hd)
  · by_cases h1 : ∃ m, x m = 1
    · exact Or.inl h1
    · push_neg at h1
      unfold Diverges at hd
      push_neg at hd
      obtain ⟨B, hB⟩ := hd
      exact Or.inr (Or.inl ⟨h1, eventually_periodic_of_bounded x a hstep hodd B hB⟩)

/-- Infinitely many returns below `M` force eventual periodicity (odd trajectories). -/
theorem eventually_periodic_of_returns (x a : ℕ → ℕ) (M : ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1)
    (hret : ∀ K, ∃ i, K ≤ i ∧ x i < M) :
    ∃ i p, 0 < p ∧ ∀ k, x (i + p + k) = x (i + k) := by
  have hinf : {i | x i < M}.Infinite := by
    rw [← Nat.frequently_atTop_iff_infinite, Filter.frequently_atTop]
    intro K
    obtain ⟨i, hi, hlt⟩ := hret K
    exact ⟨i, hi, hlt⟩
  obtain ⟨i, _, j, _, hne, he⟩ :=
    hinf.exists_ne_map_eq_of_mapsTo (f := x) (t := Set.Iio M)
      (fun i hi => hi) (Set.finite_Iio M)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · refine ⟨i, j - i, by omega, fun k => ?_⟩
    have hj : i + (j - i) = j := by omega
    rw [hj]
    exact periodic_of_repeat x a hstep hodd i j he k
  · refine ⟨j, i - j, by omega, fun k => ?_⟩
    have hj : j + (i - j) = i := by omega
    rw [hj]
    exact periodic_of_repeat x a hstep hodd j i he.symm k

/-- **Cofinal mean drift ⟹ eventually periodic** (odd trajectories, any admissible
`(u,v,M)`). -/
theorem eventually_periodic_of_mean_drift (x a : ℕ → ℕ) (u v M : ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v)
    (hdrift : ∀ N, ∃ m, N ≤ m ∧ u * m ≤ v * ∑ j ∈ range m, a j) :
    ∃ i p, 0 < p ∧ ∀ k, x (i + p + k) = x (i + k) :=
  eventually_periodic_of_returns x a M hstep hodd
    (mean_drift_returns x a u v M hstep
      (fun i => by have := hodd i; omega) hM hdrift)

/-- An eventually periodic sequence is bounded. -/
theorem bounded_of_eventually_periodic (x : ℕ → ℕ) (i p : ℕ) (hp : 0 < p)
    (hper : ∀ k, x (i + p + k) = x (i + k)) : ∃ B, ∀ n, x n ≤ B := by
  refine ⟨(Finset.range (i + p)).sup x, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n (i + p) with h | h
    · exact Finset.le_sup (f := x) (Finset.mem_range.mpr h)
    · obtain ⟨k, rfl⟩ : ∃ k, n = i + p + k := ⟨n - (i + p), by omega⟩
      rw [hper k]
      exact ih (i + k) (by omega)

/-- **An unbounded odd trajectory tends to infinity.** -/
theorem tendsto_of_diverges (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1)
    (hd : Diverges x) : ∀ B, ∃ K, ∀ i, K ≤ i → B ≤ x i := by
  intro B
  by_contra hcon
  push_neg at hcon
  obtain ⟨i, p, hp, hper⟩ := eventually_periodic_of_returns x a B hstep hodd hcon
  obtain ⟨C, hC⟩ := bounded_of_eventually_periodic x i p hp hper
  obtain ⟨j, hj⟩ := hd C
  have := hC j
  omega

/-- **The classical trichotomy.**  An odd trajectory reaches `1`, or enters a
nontrivial cycle, or tends to infinity. -/
theorem trichotomy_tendsto (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1) :
    (∃ m, x m = 1)
      ∨ ((∀ m, x m ≠ 1) ∧ ∃ i p, 0 < p ∧ ∀ k, x (i + p + k) = x (i + k))
      ∨ (∀ B, ∃ K, ∀ i, K ≤ i → B ≤ x i) := by
  rcases trichotomy_strong x a hstep hodd with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (tendsto_of_diverges x a hstep hodd h))

/-- **An unbounded odd trajectory has small mean drift**: for admissible `(u,v,M)`,
eventually `v·S_m < u·m`. -/
theorem mean_drift_lt_of_diverges (x a : ℕ → ℕ) (u v M : ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hodd : ∀ i, x i % 2 = 1)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v) (hd : Diverges x) :
    ∃ N, ∀ m, N ≤ m → v * ∑ j ∈ range m, a j < u * m :=
  mean_drift_lt_of_tendsto x a u v M hstep (fun i => by have := hodd i; omega) hM
    (tendsto_of_diverges x a hstep hodd hd)

/-! ## The sharp form: `limsup S_m/m ≤ log₂ 3` on divergent trajectories -/

/-- `(A+1)^v·(A − v) ≤ A^(v+1)` for `A ≥ 0` (upper Bernoulli, in `ℤ`). -/
theorem pow_succ_mul_sub_le (A : ℤ) (hA : 0 ≤ A) (v : ℕ) :
    (A + 1) ^ v * (A - v) ≤ A ^ (v + 1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    push_cast
    have h1 : (0 : ℤ) ≤ (A + 1) ^ v := pow_nonneg (by linarith) v
    have h2 : (A + 1) ^ (v + 1) * (A - ((v : ℤ) + 1))
        = A * ((A + 1) ^ v * (A - v)) - (A + 1) ^ v * ((v : ℤ) + 1) := by ring
    have h3 : (0 : ℤ) ≤ (A + 1) ^ v * ((v : ℤ) + 1) := mul_nonneg h1 (by positivity)
    have h5 : A * ((A + 1) ^ v * (A - v)) ≤ A * A ^ (v + 1) :=
      mul_le_mul_of_nonneg_left ih hA
    have h6 : A * A ^ (v + 1) = A ^ (v + 1 + 1) := by ring
    linarith

/-- **Every slope above `log₂ 3` is admissible.**  If `3^v < 2^u` there is a
threshold `M` with `(3M+1)^v < 2^u·M^v`. -/
theorem exists_admissible (u v : ℕ) (h : 3 ^ v < 2 ^ u) :
    ∃ M, 1 ≤ M ∧ (3 * M + 1) ^ v < 2 ^ u * M ^ v := by
  obtain ⟨M, hMdef⟩ : ∃ M, M = v * (3 ^ v + 1) + 1 := ⟨_, rfl⟩
  refine ⟨M, by rw [hMdef]; exact Nat.le_add_left 1 _, ?_⟩
  have hMv : (M : ℤ) = v * (3 ^ v + 1) + 1 := by exact_mod_cast hMdef
  have h3 : (0 : ℤ) < 3 ^ v := by positivity
  have hv0 : (0 : ℤ) ≤ v := Nat.cast_nonneg v
  have hv3 : (0 : ℤ) ≤ v * 3 ^ v := mul_nonneg hv0 h3.le
  have hM0 : (0 : ℤ) < M := by rw [hMv]; nlinarith
  have hD : (0 : ℤ) < 3 * (M : ℤ) - v := by rw [hMv]; nlinarith
  have h2u : (3 : ℤ) ^ v + 1 ≤ 2 ^ u := by exact_mod_cast h
  have hk : (3 : ℤ) ^ v * (3 * M) < (3 ^ v + 1) * (3 * (M : ℤ) - v) := by
    rw [hMv]; nlinarith
  have hk2 : ((3 : ℤ) ^ v + 1) * (3 * (M : ℤ) - v) ≤ 2 ^ u * (3 * (M : ℤ) - v) :=
    mul_le_mul_of_nonneg_right h2u hD.le
  have hMpow : (0 : ℤ) < (M : ℤ) ^ v := pow_pos hM0 v
  have hb := pow_succ_mul_sub_le (3 * (M : ℤ)) (by linarith) v
  have e : (3 * (M : ℤ)) ^ (v + 1) = (3 ^ v * (3 * M)) * (M : ℤ) ^ v := by ring
  have hlt : (3 * (M : ℤ) + 1) ^ v * (3 * (M : ℤ) - v)
      < (2 ^ u * (M : ℤ) ^ v) * (3 * (M : ℤ) - v) := by
    calc (3 * (M : ℤ) + 1) ^ v * (3 * (M : ℤ) - v) ≤ (3 * (M : ℤ)) ^ (v + 1) := hb
      _ = (3 ^ v * (3 * M)) * (M : ℤ) ^ v := e
      _ < ((3 ^ v + 1) * (3 * (M : ℤ) - v)) * (M : ℤ) ^ v :=
          mul_lt_mul_of_pos_right hk hMpow
      _ ≤ (2 ^ u * (3 * (M : ℤ) - v)) * (M : ℤ) ^ v :=
          mul_le_mul_of_nonneg_right hk2 hMpow.le
      _ = (2 ^ u * (M : ℤ) ^ v) * (3 * (M : ℤ) - v) := by ring
  have hZ : (3 * (M : ℤ) + 1) ^ v < 2 ^ u * (M : ℤ) ^ v := lt_of_mul_lt_mul_right hlt hD.le
  exact_mod_cast hZ

/-- **Eventual floor ⟹ small mean drift.**  If the trajectory stays `≥ M` from some
point on, then for admissible `(u,v,M)` eventually `v·S_m < u·m`. -/
theorem mean_drift_lt_of_eventually_ge (x a : ℕ → ℕ) (u v M : ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hpos : ∀ i, 0 < x i)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v)
    (hfloor : ∃ K, ∀ i, K ≤ i → M ≤ x i) :
    ∃ N, ∀ m, N ≤ m → v * ∑ j ∈ range m, a j < u * m := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨K, hK⟩ := hfloor
  obtain ⟨i, hi, hlt⟩ := mean_drift_returns x a u v M hstep hpos hM hcon K
  have := hK i hi
  omega

/-- **`limsup S_m/m ≤ log₂ 3` on a trajectory tending to infinity**, in rational
form: for *every* `u/v` with `3^v < 2^u`, eventually `S_m/m < u/v`. -/
theorem mean_drift_limsup_of_tendsto (x a : ℕ → ℕ)
    (hstep : ∀ i, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hpos : ∀ i, 0 < x i)
    (hdiv : ∀ B, ∃ K, ∀ i, K ≤ i → B ≤ x i) (u v : ℕ) (h : 3 ^ v < 2 ^ u) :
    ∃ N, ∀ m, N ≤ m → v * ∑ j ∈ range m, a j < u * m := by
  obtain ⟨M, _, hM⟩ := exists_admissible u v h
  exact mean_drift_lt_of_tendsto x a u v M hstep hpos hM hdiv

end Collatz.Cycle

#print axioms Collatz.Cycle.exists_admissible
#print axioms Collatz.Cycle.mean_drift_limsup_of_tendsto

#print axioms Collatz.Cycle.mean_drift_returns
#print axioms Collatz.Cycle.reaches_one_iff_mean_drift
#print axioms Collatz.Cycle.mean_drift_lt_27_17_of_tendsto
#print axioms Collatz.Cycle.trichotomy_strong
#print axioms Collatz.Cycle.eventually_periodic_of_mean_drift
#print axioms Collatz.Cycle.trichotomy_tendsto
#print axioms Collatz.Cycle.mean_drift_lt_of_diverges
