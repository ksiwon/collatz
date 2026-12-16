import Mathlib

/-!
# M3 — Terras coefficient identity (classical, barrier-free)

The **shortcut Collatz map** `T n = n/2` (n even) or `(3n+1)/2` (n odd).
Terras (1976) showed the first-`k` iterates admit an exact affine encoding:
`2^k · T^[k] n = 3^{(#odd steps)} · n + (path-dependent constant)`.
This is the foundation of the parity-vector bijection and the density-1
("almost all n have finite stopping time") theorem.  It is *barrier-free* —
pure telescoping, the same shape as the cycle equation — and is genuinely new
in this corpus.
-/

namespace Collatz.Terras
open Nat

/-- The shortcut Collatz map: `n/2` if even, `(3n+1)/2` if odd. -/
def T (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- **One-step encoding.**  `2 · T n = 3^{n%2} · n + n%2`: the per-step affine
multiplier is `3^{parity}`.  (Even: `2·(n/2)=n`; odd: `2·((3n+1)/2)=3n+1`.) -/
theorem step_two (n : ℕ) : 2 * T n = 3 ^ (n % 2) * n + n % 2 := by
  rcases Nat.even_or_odd n with he | ho
  · have h0 : n % 2 = 0 := Nat.even_iff.mp he
    have hdvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero h0
    unfold T
    rw [if_pos h0, h0, pow_zero, one_mul, Nat.add_zero, Nat.mul_div_cancel' hdvd]
  · have h1 : n % 2 = 1 := Nat.odd_iff.mp ho
    have hdvd : 2 ∣ (3 * n + 1) := Nat.dvd_of_mod_eq_zero (by omega)
    unfold T
    rw [if_neg (by omega : ¬ n % 2 = 0), h1, pow_one, Nat.mul_div_cancel' hdvd]

/-- Telescoping accumulator for the Terras encoding (the path-dependent constant).
`terrasC n (k+1) = 3^{(T^[k] n)%2}·terrasC n k + 2^k·((T^[k] n)%2)`. -/
def terrasC (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | (k + 1) => 3 ^ ((T^[k] n) % 2) * terrasC n k + 2 ^ k * ((T^[k] n) % 2)

/-- **Terras coefficient identity.**  For the shortcut map,
`2^k · T^[k] n = 3^{Σ_{i<k} (T^[i] n)%2} · n + terrasC n k`,
the exponent being the number of odd steps among the first `k`. -/
theorem terras_encoding (n k : ℕ) :
    2 ^ k * (T^[k] n)
      = 3 ^ (∑ i ∈ Finset.range k, (T^[i] n) % 2) * n + terrasC n k := by
  induction k with
  | zero => simp [terrasC]
  | succ k ih =>
    have hfun : T^[k + 1] n = T (T^[k] n) := Function.iterate_succ_apply' T k n
    have hstep : 2 * T (T^[k] n)
        = 3 ^ ((T^[k] n) % 2) * (T^[k] n) + (T^[k] n) % 2 := step_two (T^[k] n)
    have hE : (∑ i ∈ Finset.range (k + 1), (T^[i] n) % 2)
        = (∑ i ∈ Finset.range k, (T^[i] n) % 2) + (T^[k] n) % 2 :=
      Finset.sum_range_succ _ k
    have hrec : terrasC n (k + 1)
        = 3 ^ ((T^[k] n) % 2) * terrasC n k + 2 ^ k * ((T^[k] n) % 2) := rfl
    calc 2 ^ (k + 1) * (T^[k + 1] n)
        = 2 ^ k * (2 * T (T^[k] n)) := by rw [hfun, pow_succ]; ring
      _ = 2 ^ k * (3 ^ ((T^[k] n) % 2) * (T^[k] n) + (T^[k] n) % 2) := by rw [hstep]
      _ = 3 ^ ((T^[k] n) % 2) * (2 ^ k * (T^[k] n)) + 2 ^ k * ((T^[k] n) % 2) := by ring
      _ = 3 ^ ((T^[k] n) % 2) * (3 ^ (∑ i ∈ Finset.range k, (T^[i] n) % 2) * n + terrasC n k)
            + 2 ^ k * ((T^[k] n) % 2) := by rw [ih]
      _ = 3 ^ ((∑ i ∈ Finset.range k, (T^[i] n) % 2) + (T^[k] n) % 2) * n
            + (3 ^ ((T^[k] n) % 2) * terrasC n k + 2 ^ k * ((T^[k] n) % 2)) := by
          rw [pow_add]; ring
      _ = 3 ^ (∑ i ∈ Finset.range (k + 1), (T^[i] n) % 2) * n + terrasC n (k + 1) := by
          rw [hE, hrec]

/-- **One-step 2-adic contraction.**  If `n ≡ m (mod 2^{k+1})` then
`T n ≡ T m (mod 2^k)`.  Proof via `step_two`: `2(T n − T m) = 3^{parity}(n − m)`,
and `2^{k+1} ∣ (n − m)` forces `2^k ∣ (T n − T m)` after cancelling one `2`. -/
theorem T_modeq {k n m : ℕ} (h : n ≡ m [MOD 2 ^ (k + 1)]) : T n ≡ T m [MOD 2 ^ k] := by
  have hp : n % 2 = m % 2 := h.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero k))
  have sn : (2 : ℤ) * (T n : ℤ) = 3 ^ (n % 2) * (n : ℤ) + ((n % 2 : ℕ) : ℤ) := by
    exact_mod_cast step_two n
  have sm : (2 : ℤ) * (T m : ℤ) = 3 ^ (n % 2) * (m : ℤ) + ((n % 2 : ℕ) : ℤ) := by
    rw [hp]; exact_mod_cast step_two m
  have key : (3 : ℤ) ^ (n % 2) * ((m : ℤ) - (n : ℤ)) = 2 * ((T m : ℤ) - (T n : ℤ)) := by
    linear_combination sn - sm
  rw [Nat.modEq_iff_dvd] at h ⊢
  have hd : ((2 ^ (k + 1) : ℕ) : ℤ) ∣ 2 * ((T m : ℤ) - (T n : ℤ)) := by
    rw [← key]; exact h.mul_left _
  have hcast : ((2 ^ (k + 1) : ℕ) : ℤ) = 2 * ((2 ^ k : ℕ) : ℤ) := by push_cast; ring
  rw [hcast] at hd
  exact (mul_dvd_mul_iff_left (two_ne_zero)).mp hd

/-- **Terras parity-vector periodicity.**  The parities of the first `k` iterates
of the shortcut map depend only on `n mod 2^k`: if `n ≡ m (mod 2^k)` then
`(T^[j] n) % 2 = (T^[j] m) % 2` for every `j < k`.  This is the structural heart
of Terras's bijection `ℤ/2^k ≅ {0,1}^k` and the density-1 theorem. -/
theorem parity_periodic (k : ℕ) :
    ∀ n m : ℕ, n ≡ m [MOD 2 ^ k] → ∀ j < k, (T^[j] n) % 2 = (T^[j] m) % 2 := by
  induction k with
  | zero => intro n m _ j hj; exact absurd hj (Nat.not_lt_zero j)
  | succ k ih =>
    intro n m h j hj
    rcases Nat.eq_zero_or_pos j with hj0 | hjpos
    · subst hj0
      simp only [Function.iterate_zero_apply]
      exact h.of_dvd (dvd_pow_self 2 (Nat.succ_ne_zero k))
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hi : i < k := by omega
      have hTm : T n ≡ T m [MOD 2 ^ k] := T_modeq h
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
      exact ih (T n) (T m) hTm i hi

/-- The accumulator depends only on the parity vector: if `n` and `m` share the
first `k` parities, then `terrasC n k = terrasC m k`. -/
theorem terrasC_eq {n m : ℕ} :
    ∀ k, (∀ j < k, (T^[j] n) % 2 = (T^[j] m) % 2) → terrasC n k = terrasC m k := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hpar
    have hk : (T^[k] n) % 2 = (T^[k] m) % 2 := hpar k (by omega)
    have hC : terrasC n k = terrasC m k := ih (fun j hj => hpar j (by omega))
    show 3 ^ ((T^[k] n) % 2) * terrasC n k + 2 ^ k * ((T^[k] n) % 2)
       = 3 ^ ((T^[k] m) % 2) * terrasC m k + 2 ^ k * ((T^[k] m) % 2)
    rw [hk, hC]

/-- **Terras injectivity (the bijection's hard direction).**  If `n` and `m` have
the same first-`k` parity vector, then `n ≡ m (mod 2^k)`.  With `parity_periodic`
(the converse), this is Terras's bijection `ℤ/2^k ≅ {0,1}^k`.

Proof: by `terras_encoding` the exponent `E` and accumulator `C` depend only on
the parity vector, so `2^k·(T^[k]n − T^[k]m) = 3^E·(n − m)`, giving
`2^k ∣ 3^E·(n − m)`; since `2^k ⊥ 3^E`, we get `2^k ∣ (n − m)`. -/
theorem parity_inj {k n m : ℕ} (hpar : ∀ j < k, (T^[j] n) % 2 = (T^[j] m) % 2) :
    n ≡ m [MOD 2 ^ k] := by
  have hE : (∑ i ∈ Finset.range k, (T^[i] n) % 2)
      = (∑ i ∈ Finset.range k, (T^[i] m) % 2) :=
    Finset.sum_congr rfl (fun i hi => hpar i (Finset.mem_range.mp hi))
  have hC : terrasC n k = terrasC m k := terrasC_eq k hpar
  have en : (2 : ℤ) ^ k * (T^[k] n : ℤ)
      = (3 : ℤ) ^ (∑ i ∈ Finset.range k, (T^[i] m) % 2) * (n : ℤ) + (terrasC m k : ℤ) := by
    have h := terras_encoding n k
    rw [hE, hC] at h
    exact_mod_cast h
  have em : (2 : ℤ) ^ k * (T^[k] m : ℤ)
      = (3 : ℤ) ^ (∑ i ∈ Finset.range k, (T^[i] m) % 2) * (m : ℤ) + (terrasC m k : ℤ) := by
    exact_mod_cast terras_encoding m k
  have key : (2 : ℤ) ^ k * ((T^[k] n : ℤ) - (T^[k] m : ℤ))
      = (3 : ℤ) ^ (∑ i ∈ Finset.range k, (T^[i] m) % 2) * ((n : ℤ) - (m : ℤ)) := by
    linear_combination en - em
  have hdvd : (2 : ℤ) ^ k ∣
      (3 : ℤ) ^ (∑ i ∈ Finset.range k, (T^[i] m) % 2) * ((n : ℤ) - (m : ℤ)) :=
    ⟨(T^[k] n : ℤ) - (T^[k] m : ℤ), key.symm⟩
  have h23 : IsCoprime (2 : ℤ) 3 := by rw [Int.isCoprime_iff_gcd_eq_one]; decide
  have hcop : IsCoprime ((2 : ℤ) ^ k)
      ((3 : ℤ) ^ (∑ i ∈ Finset.range k, (T^[i] m) % 2)) := h23.pow
  have hdvd2 : (2 : ℤ) ^ k ∣ ((n : ℤ) - (m : ℤ)) := hcop.dvd_of_dvd_mul_left hdvd
  rw [Nat.modEq_iff_dvd]
  have hcast : ((2 ^ k : ℕ) : ℤ) = (2 : ℤ) ^ k := by push_cast; ring
  rw [hcast, show ((m : ℤ) - (n : ℤ)) = -((n : ℤ) - (m : ℤ)) by ring]
  exact (dvd_neg).mpr hdvd2

/-- **Equidistribution (injectivity form).**  On a full period `[0, 2^k)`, the
parity-vector map `n ↦ (i ↦ (T^[i] n) % 2)` is injective: distinct residues give
distinct parity vectors.  (Combined with `parity_periodic`, the map factors
through `ℤ/2^k` as a bijection.) -/
theorem parity_injOn (k : ℕ) :
    Set.InjOn (fun n => fun i : Fin k => (T^[(i : ℕ)] n) % 2)
      (Finset.range (2 ^ k)) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have hpar : ∀ j < k, (T^[j] a) % 2 = (T^[j] b) % 2 := by
    intro j hj
    simpa using congrFun hab ⟨j, hj⟩
  have hmod : a ≡ b [MOD 2 ^ k] := parity_inj hpar
  rwa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod

/-- **Equidistribution (counting form).**  All `2^k` length-`k` parity vectors are
realized by the residues in `[0, 2^k)` — exactly once each.  This is the exact
equidistribution underlying Terras's density-1 theorem (almost all `n` have finite
stopping time): the number of odd steps in the first `k` is *exactly* binomially
distributed over a period. -/
theorem parity_image_card (k : ℕ) :
    ((Finset.range (2 ^ k)).image (fun n => fun i : Fin k => (T^[(i : ℕ)] n) % 2)).card
      = 2 ^ k := by
  rw [Finset.card_image_of_injOn (parity_injOn k), Finset.card_range]

/-- Number of odd steps among the first `k` iterates of `n`. -/
def oddSteps (k n : ℕ) : ℕ := ∑ i ∈ Finset.range k, (T^[i] n) % 2

/-- The set of odd positions among the first `k` iterates of `n`. -/
def oddSet (k n : ℕ) : Finset (Fin k) :=
  Finset.univ.filter (fun i => (T^[(i : ℕ)] n) % 2 = 1)

/-- The odd-position set has cardinality equal to the odd-step count. -/
theorem oddSet_card (k n : ℕ) : (oddSet k n).card = oddSteps k n := by
  unfold oddSet oddSteps
  rw [← Fin.sum_univ_eq_sum_range (fun i => (T^[i] n) % 2) k, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  rcases Nat.mod_two_eq_zero_or_one (T^[(i : ℕ)] n) with h | h <;> simp [h]

/-- `oddSet` is injective on a period (reduces to `parity_injOn`). -/
theorem oddSet_injOn (k : ℕ) : Set.InjOn (oddSet k) (Finset.range (2 ^ k)) := by
  intro a ha b hb hab
  apply parity_injOn k ha hb
  funext i
  have hi : (i ∈ oddSet k a) ↔ (i ∈ oddSet k b) := by rw [hab]
  simp only [oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rcases Nat.mod_two_eq_zero_or_one (T^[(i : ℕ)] a) with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one (T^[(i : ℕ)] b) with h2 | h2 <;> simp_all

/-- Every subset of `Fin k` is the odd-position set of some residue in `[0, 2^k)`
(surjectivity, by cardinality: an injection between two `2^k`-element sets). -/
theorem oddSet_surjective (k : ℕ) :
    (Finset.range (2 ^ k)).image (oddSet k) = Finset.univ := by
  apply Finset.eq_univ_of_card
  rw [Finset.card_image_of_injOn (oddSet_injOn k), Finset.card_range,
      Fintype.card_finset, Fintype.card_fin]

/-- **Exact binomial equidistribution.**  Over a period `[0, 2^k)`, the number of
residues with exactly `j` odd steps in the first `k` is `C(k, j)`.  This is the
precise quantitative form of Terras equidistribution and the combinatorial engine
of the density-1 theorem (the odd-step count is exactly `Binomial(k, 1/2)`). -/
theorem card_oddSteps_eq_choose (k j : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun r => oddSteps k r = j)).card = Nat.choose k j := by
  have hcard : ((Finset.range (2 ^ k)).filter (fun r => oddSteps k r = j)).card
      = (Finset.powersetCard j (Finset.univ : Finset (Fin k))).card := by
    apply Finset.card_bij (fun r _ => oddSet k r)
    · intro r hr
      simp only [Finset.mem_filter, Finset.mem_range] at hr
      rw [Finset.mem_powersetCard]
      exact ⟨Finset.subset_univ _, by rw [oddSet_card]; exact hr.2⟩
    · intro r1 h1 r2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at h1 h2
      exact oddSet_injOn k (Finset.mem_coe.mpr (Finset.mem_range.mpr h1.1))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr h2.1)) heq
    · intro S hS
      rw [Finset.mem_powersetCard] at hS
      have hSi : S ∈ (Finset.range (2 ^ k)).image (oddSet k) := by
        rw [oddSet_surjective]; exact Finset.mem_univ S
      rw [Finset.mem_image] at hSi
      obtain ⟨r, hr, hrS⟩ := hSi
      rw [Finset.mem_range] at hr
      refine ⟨r, ?_, hrS⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨hr, by rw [← oddSet_card, hrS]; exact hS.2⟩
  rw [hcard, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-! ## Toward density-1: binomial moments (Chebyshev route)

The odd-step count is `Binomial(k, 1/2)` over a period (`card_oddSteps_eq_choose`).
To show *almost all* residues contract (`#odd < k·log₃2`, above the mean `k/2`),
we use Chebyshev — needing the first and second binomial moments. -/

/-- **First binomial moment.**  `∑ j·C(k,j) = k·2^{k-1}` — the mean number of odd
steps over a period is exactly `k/2`. -/
theorem binom_first_moment (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), j * (k.choose j) = k * 2 ^ (k - 1) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Finset.sum_range_succ']
    simp only [Nat.zero_mul, Nat.add_zero, Nat.add_sub_cancel]
    have hterm : ∀ j ∈ Finset.range (k + 1),
        (j + 1) * ((k + 1).choose (j + 1)) = (k + 1) * (k.choose j) := by
      intro j _
      have h := Nat.succ_mul_choose_eq k j
      simp only [Nat.succ_eq_add_one] at h
      rw [h]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Nat.sum_range_choose]

/-- **Pascal sum identity.**  `∑_{j<n+2} f(j)·C(n+1,j) = ∑_{j<n+1} (f j + f(j+1))·C(n,j)`.
The workhorse for the variance computation (a single induction via this). -/
theorem pascal_sum (n : ℕ) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range (n + 2), f j * ((n + 1).choose j : ℤ)
      = ∑ j ∈ Finset.range (n + 1), (f j + f (j + 1)) * (n.choose j : ℤ) := by
  rw [Finset.sum_range_succ' (fun j => f j * ((n + 1).choose j : ℤ)) (n + 1)]
  have hC0 : ((n + 1).choose 0 : ℤ) = 1 := by simp
  rw [hC0, mul_one]
  have hpascal : ∑ j ∈ Finset.range (n + 1), f (j + 1) * ((n + 1).choose (j + 1) : ℤ)
      = (∑ j ∈ Finset.range (n + 1), f (j + 1) * (n.choose j : ℤ))
        + (∑ j ∈ Finset.range (n + 1), f (j + 1) * (n.choose (j + 1) : ℤ)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [Nat.choose_succ_succ]; push_cast; ring
  have hshift : (∑ j ∈ Finset.range (n + 1), f (j + 1) * (n.choose (j + 1) : ℤ)) + f 0
      = ∑ j ∈ Finset.range (n + 1), f j * (n.choose j : ℤ) := by
    have hA : ∑ j ∈ Finset.range (n + 1), f j * (n.choose j : ℤ)
        = (∑ j ∈ Finset.range n, f (j + 1) * (n.choose (j + 1) : ℤ)) + f 0 := by
      rw [Finset.sum_range_succ' (fun j => f j * (n.choose j : ℤ)) n]; simp
    have hB : ∑ j ∈ Finset.range (n + 1), f (j + 1) * (n.choose (j + 1) : ℤ)
        = ∑ j ∈ Finset.range n, f (j + 1) * (n.choose (j + 1) : ℤ) := by
      rw [Finset.sum_range_succ (fun j => f (j + 1) * (n.choose (j + 1) : ℤ)) n,
          Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)]; simp
    rw [hA, hB]
  have hexp : ∑ j ∈ Finset.range (n + 1), (f j + f (j + 1)) * (n.choose j : ℤ)
      = (∑ j ∈ Finset.range (n + 1), f j * (n.choose j : ℤ))
        + (∑ j ∈ Finset.range (n + 1), f (j + 1) * (n.choose j : ℤ)) := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro j _; ring
  rw [hpascal, hexp, ← hshift]; ring

/-- **Binomial variance (integer form).**  `∑ (2j−k)²·C(k,j) = k·2^k`.
Single induction via `pascal_sum`, using `(u−1)²+(u+1)² = 2u²+2`. -/
theorem binom_var (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), (2 * (j : ℤ) - k) ^ 2 * (k.choose j : ℤ) = (k : ℤ) * 2 ^ k := by
  induction k with
  | zero => simp [Finset.sum_range_one]
  | succ k ih =>
    have hsum_choose : ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) = 2 ^ k := by
      rw [← Nat.cast_sum, Nat.sum_range_choose]; push_cast; ring
    show ∑ j ∈ Finset.range (k + 2),
        (2 * (j : ℤ) - ((k + 1 : ℕ) : ℤ)) ^ 2 * ((k + 1).choose j : ℤ)
        = ((k + 1 : ℕ) : ℤ) * 2 ^ (k + 1)
    rw [pascal_sum k]
    trans (∑ j ∈ Finset.range (k + 1),
        (2 * ((2 * (j : ℤ) - k) ^ 2 * (k.choose j : ℤ)) + 2 * (k.choose j : ℤ)))
    · exact Finset.sum_congr rfl (fun j _ => by push_cast; ring)
    · rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ih, hsum_choose]
      push_cast; ring

/-- **Binomial Chebyshev bound.**  The weight of residues whose odd-step count
deviates from the mean `k/2` by at least `d/2` (i.e. `|2j−k| ≥ d`) is at most
`k·2^k / d²`:  `(∑_{|2j−k|≥d} C(k,j))·d² ≤ k·2^k`.  Markov applied to the squared
deviation, using `binom_var`. -/
theorem binom_chebyshev (k d : ℕ) :
    (∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (d : ℤ) ≤ |2 * (j : ℤ) - (k : ℤ)|),
      (k.choose j : ℤ)) * (d : ℤ) ^ 2 ≤ (k : ℤ) * 2 ^ k := by
  rw [Finset.sum_mul]
  calc ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (d : ℤ) ≤ |2 * (j : ℤ) - (k : ℤ)|),
        (k.choose j : ℤ) * (d : ℤ) ^ 2
      ≤ ∑ j ∈ (Finset.range (k + 1)).filter (fun j : ℕ => (d : ℤ) ≤ |2 * (j : ℤ) - (k : ℤ)|),
          (2 * (j : ℤ) - (k : ℤ)) ^ 2 * (k.choose j : ℤ) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [Finset.mem_filter] at hj
        calc (k.choose j : ℤ) * (d : ℤ) ^ 2
            ≤ (k.choose j : ℤ) * (2 * (j : ℤ) - (k : ℤ)) ^ 2 := by
              apply mul_le_mul_of_nonneg_left _ (by positivity)
              rw [← sq_abs (2 * (j : ℤ) - (k : ℤ))]
              exact pow_le_pow_left₀ (by positivity) hj.2 2
          _ = (2 * (j : ℤ) - (k : ℤ)) ^ 2 * (k.choose j : ℤ) := mul_comm _ _
    _ ≤ ∑ j ∈ Finset.range (k + 1), (2 * (j : ℤ) - (k : ℤ)) ^ 2 * (k.choose j : ℤ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro j _ _; positivity
    _ = (k : ℤ) * 2 ^ k := binom_var k

/-- The odd-step count is at most `k`. -/
theorem oddSteps_le (k r : ℕ) : oddSteps k r ≤ k := by
  unfold oddSteps
  calc ∑ i ∈ Finset.range k, (T^[i] r) % 2
      ≤ ∑ _i ∈ Finset.range k, 1 := Finset.sum_le_sum (fun i _ => by omega)
    _ = k := by simp

/-- **Fiber count.**  The residues in `[0, 2^k)` whose odd-step count satisfies a
predicate `P` are counted by the binomial sum over `{j ≤ k : P j}`. -/
theorem card_filter_oddSteps (k : ℕ) (P : ℕ → Prop) [DecidablePred P] :
    ((Finset.range (2 ^ k)).filter (fun r => P (oddSteps k r))).card
      = ∑ j ∈ (Finset.range (k + 1)).filter P, k.choose j := by
  rw [Finset.card_eq_sum_card_fiberwise
        (f := oddSteps k) (t := (Finset.range (k + 1)).filter P)
        (fun r hr => by
          rw [Finset.mem_filter] at hr
          rw [Finset.mem_filter, Finset.mem_range]
          exact ⟨Nat.lt_succ_of_le (oddSteps_le k r), hr.2⟩)]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_filter, Finset.mem_range] at hj
  rw [← card_oddSteps_eq_choose k j]
  congr 1
  ext r
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨⟨hr, _⟩, hrj⟩; exact ⟨hr, hrj⟩
  · rintro ⟨hr, hrj⟩; exact ⟨⟨hr, by rw [hrj]; exact hj.2⟩, hrj⟩

/-- **Density concentration (Terras).**  At most `k·2^k / d²` of the residues in
`[0, 2^k)` have an odd-step count deviating from the mean `k/2` by `≥ d/2`:
`#{r < 2^k : |2·oddSteps r − k| ≥ d} · d² ≤ k·2^k`.  Taking `d = ⌈εk⌉` makes the
fraction `≤ 1/(ε²k) → 0` — *almost every* residue's odd-step count concentrates
at `k/2`, the engine of Terras's density-1 theorem. -/
theorem density_concentration (k d : ℕ) :
    (((Finset.range (2 ^ k)).filter
        (fun r => (d : ℤ) ≤ |2 * (oddSteps k r : ℤ) - (k : ℤ)|)).card : ℤ) * (d : ℤ) ^ 2
      ≤ (k : ℤ) * 2 ^ k := by
  rw [card_filter_oddSteps k (fun j => (d : ℤ) ≤ |2 * (j : ℤ) - (k : ℤ)|)]
  push_cast
  exact binom_chebyshev k d

/-- **Contraction (dynamics link).**  If the encoding's value `3^{oddSteps}·r + C`
is below `2^k·r`, then the orbit drops after `k` shortcut steps: `T^[k] r < r`.
Just divide the Terras encoding `2^k·T^[k]r = 3^{oddSteps r}·r + terrasC r k` by
`2^k`. -/
theorem contraction (k r : ℕ)
    (h : 3 ^ (oddSteps k r) * r + terrasC r k < 2 ^ k * r) : T^[k] r < r := by
  have henc : 2 ^ k * T^[k] r = 3 ^ (oddSteps k r) * r + terrasC r k := terras_encoding r k
  have hlt : 2 ^ k * T^[k] r < 2 ^ k * r := by rw [henc]; exact h
  exact lt_of_mul_lt_mul_left hlt (Nat.zero_le _)

/-- The telescoping accumulator is bounded: `terrasC r k ≤ 3^k − 2^k`. -/
theorem terrasC_le (r k : ℕ) : terrasC r k ≤ 3 ^ k - 2 ^ k := by
  induction k with
  | zero => simp [terrasC]
  | succ k ih =>
    have hrec : terrasC r (k + 1)
        = 3 ^ ((T^[k] r) % 2) * terrasC r k + 2 ^ k * ((T^[k] r) % 2) := rfl
    have hp : (T^[k] r) % 2 ≤ 1 := by omega
    have h3p : 3 ^ ((T^[k] r) % 2) ≤ 3 :=
      (Nat.pow_le_pow_right (by norm_num) hp).trans_eq (pow_one 3)
    have h2le3 : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
    calc terrasC r (k + 1)
        = 3 ^ ((T^[k] r) % 2) * terrasC r k + 2 ^ k * ((T^[k] r) % 2) := hrec
      _ ≤ 3 * (3 ^ k - 2 ^ k) + 2 ^ k * 1 :=
          Nat.add_le_add (Nat.mul_le_mul h3p ih) (Nat.mul_le_mul_left _ hp)
      _ = 3 ^ (k + 1) - 2 ^ (k + 1) := by rw [pow_succ, pow_succ]; omega

/-- **Concrete contraction.**  If the first `k` shortcut steps are *below the
multiplicative threshold* (`3^{oddSteps r} < 2^k`, i.e. fewer than `k·log₃2`
odd steps) and `r` is large (`r ≥ 3^k`), then the orbit drops: `T^[k] r < r`.
Combines `contraction` with the accumulator bound `terrasC_le`. -/
theorem drops (k r : ℕ) (hE : 3 ^ (oddSteps k r) < 2 ^ k) (hr : 3 ^ k ≤ r) :
    T^[k] r < r := by
  apply contraction
  have hCle : terrasC r k ≤ 3 ^ k - 2 ^ k := terrasC_le r k
  have h2le3 : (2 : ℕ) ^ k ≤ 3 ^ k := Nat.pow_le_pow_left (by norm_num) k
  have h2pos : 1 ≤ (2 : ℕ) ^ k := Nat.one_le_two_pow
  have hBr : r ≤ 2 ^ k * r := Nat.le_mul_of_pos_left r (by positivity)
  have hmul : 3 ^ (oddSteps k r) * r ≤ (2 ^ k - 1) * r :=
    mul_le_mul_right' (by omega) r
  rw [Nat.sub_mul, Nat.one_mul] at hmul
  omega

/-- **Threshold bridge.**  `5E < 3k ⟹ 3^E < 2^k` (i.e. `E < (3/5)k` puts the
block below the multiplicative threshold `log₃2 ≈ 0.631 > 3/5`).  Engine: the
rational certificate `3^3 = 27 < 32 = 2^5`.  Connects the concentration window
`oddSteps ≈ k/2 < 3k/5` to the hypothesis of `drops`. -/
theorem threshold_pow (E k : ℕ) (h : 5 * E < 3 * k) : 3 ^ E < 2 ^ k := by
  have h3 : 3 ^ (5 * E) < 2 ^ (5 * k) :=
    calc 3 ^ (5 * E) < 3 ^ (3 * k) := Nat.pow_lt_pow_right (by norm_num) h
      _ = 27 ^ k := by rw [pow_mul]; norm_num
      _ < 32 ^ k := Nat.pow_lt_pow_left (by norm_num) (by omega)
      _ = 2 ^ (5 * k) := by rw [pow_mul]; norm_num
  have h4 : (3 ^ E) ^ 5 < (2 ^ k) ^ 5 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm E 5, Nat.mul_comm k 5]; exact h3
  exact lt_of_pow_lt_pow_left₀ 5 (by positivity) h4

/-- **Periodicity of the odd-step count.**  `oddSteps k r` depends only on
`r mod 2^k` (immediate from `parity_periodic`).  This lets the concentration over
one period `[0, 2^k)` transfer to any aligned window of large integers. -/
theorem oddSteps_mod (k r : ℕ) : oddSteps k r = oddSteps k (r % 2 ^ k) := by
  unfold oddSteps
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  exact parity_periodic k r (r % 2 ^ k) (Nat.mod_modEq r (2 ^ k)).symm j hj

/-- **Almost every residue class is contracting (density-1 in class form).**
The number of residues `r ∈ [0, 2^k)` whose class is *non-contracting* (i.e.
`3^{oddSteps r} ≥ 2^k`, so the multiplier ≥ 1 and `drops` cannot apply) is at most
`k·2^k / d²` whenever `5d ≤ k`:
`#{r < 2^k : 2^k ≤ 3^{oddSteps r}} · d² ≤ k·2^k`.
Taking `d = ⌊k/5⌋` gives fraction `≤ 25/k → 0`: **almost every residue class has
`oddSteps < (3/5)k`, hence `3^{oddSteps} < 2^k`, hence (by `drops`) every large
member of the class falls below itself.**  This is the residue-class form of
Terras's density-1 theorem.  (Combines `threshold_pow`'s contrapositive with
`density_concentration`.) -/
theorem non_contract_bound (k d : ℕ) (hd : 5 * d ≤ k) :
    (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℤ)
        * (d : ℤ) ^ 2 ≤ (k : ℤ) * 2 ^ k := by
  have hsub : (Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))
      ⊆ (Finset.range (2 ^ k)).filter (fun r => (d : ℤ) ≤ |2 * (oddSteps k r : ℤ) - (k : ℤ)|) := by
    intro r hr
    rw [Finset.mem_filter] at hr ⊢
    refine ⟨hr.1, ?_⟩
    have h35 : 3 * k ≤ 5 * (oddSteps k r) := by
      by_contra hc
      push_neg at hc
      exact absurd (threshold_pow (oddSteps k r) k hc) (not_lt.mpr hr.2)
    have h5d : (5 : ℤ) * d ≤ k := by exact_mod_cast hd
    have h3k : (3 : ℤ) * k ≤ 5 * (oddSteps k r) := by exact_mod_cast h35
    have hle : (d : ℤ) ≤ 2 * (oddSteps k r : ℤ) - k := by omega
    exact le_trans hle (le_abs_self _)
  calc (((Finset.range (2 ^ k)).filter (fun r => 2 ^ k ≤ 3 ^ (oddSteps k r))).card : ℤ)
          * (d : ℤ) ^ 2
      ≤ (((Finset.range (2 ^ k)).filter
            (fun r => (d : ℤ) ≤ |2 * (oddSteps k r : ℤ) - (k : ℤ)|)).card : ℤ) * (d : ℤ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (k : ℤ) * 2 ^ k := density_concentration k d

/-- **Density-1 (window form).**  In any aligned window of `2^k` consecutive
integers all `≥ 3^k` (i.e. `[m·2^k, m·2^k + 2^k)` with `m·2^k ≥ 3^k`), the number
that do **not** drop within `k` shortcut steps is `≤ k·2^k / d²` (for `5d ≤ k`):
`#{i < 2^k : ¬(T^[k](m·2^k+i) < m·2^k+i)} · d² ≤ k·2^k`.

With `d = ⌊k/5⌋` the fraction of non-dropping integers in the window is `≤ 25/k → 0`.
This is the quantitative, finite form of Terras's density-1 theorem: *almost every*
integer drops below itself within `k` steps.  Proof: a non-dropping `i` must lie in
a non-contracting class (contrapositive of `drops`, using `oddSteps_mod` to read the
class off `i mod 2^k`), and those are few by `non_contract_bound`. -/
theorem window_drop (k d m : ℕ) (hd : 5 * d ≤ k) (hm : 3 ^ k ≤ m * 2 ^ k) :
    (((Finset.range (2 ^ k)).filter
        (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℤ) * (d : ℤ) ^ 2
      ≤ (k : ℤ) * 2 ^ k := by
  have hsub : (Finset.range (2 ^ k)).filter
        (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))
      ⊆ (Finset.range (2 ^ k)).filter (fun i => 2 ^ k ≤ 3 ^ (oddSteps k i)) := by
    intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra hcon
    push_neg at hcon
    have hi2k : i < 2 ^ k := Finset.mem_range.mp hi.1
    have hmod : (m * 2 ^ k + i) % 2 ^ k = i := by
      rw [Nat.add_comm, Nat.mul_comm m (2 ^ k), Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt hi2k]
    have hodd_eq : oddSteps k (m * 2 ^ k + i) = oddSteps k i := by
      rw [oddSteps_mod k (m * 2 ^ k + i), hmod]
    have hthr : 3 ^ (oddSteps k (m * 2 ^ k + i)) < 2 ^ k := by rw [hodd_eq]; exact hcon
    have hlarge : 3 ^ k ≤ m * 2 ^ k + i := le_trans hm (Nat.le_add_right _ _)
    exact hi.2 (drops k (m * 2 ^ k + i) hthr hlarge)
  calc (((Finset.range (2 ^ k)).filter
          (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℤ) * (d : ℤ) ^ 2
      ≤ (((Finset.range (2 ^ k)).filter (fun i => 2 ^ k ≤ 3 ^ (oddSteps k i))).card : ℤ)
          * (d : ℤ) ^ 2 := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact_mod_cast Finset.card_le_card hsub
    _ ≤ (k : ℤ) * 2 ^ k := non_contract_bound k d hd

/-- **Density-1 (fraction form).**  The *fraction* of non-dropping integers in an
aligned large window is `≤ k/d²`:
`#{i < 2^k : ¬(T^[k](m·2^k+i) < m·2^k+i)} / 2^k ≤ k/d²`  (for `0 < d`, `5d ≤ k`).
With `d = ⌊k/5⌋` this is `≤ 25/k → 0` — the recognizable density-1 limit form. -/
theorem window_drop_frac (k d m : ℕ) (hd0 : 0 < d) (hd : 5 * d ≤ k) (hm : 3 ^ k ≤ m * 2 ^ k) :
    (((Finset.range (2 ^ k)).filter
        (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℝ) / 2 ^ k
      ≤ (k : ℝ) / (d : ℝ) ^ 2 := by
  have hdR : (0 : ℝ) < (d : ℝ) ^ 2 := by
    have : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
    positivity
  rw [div_le_div_iff₀ (by positivity) hdR]
  calc (((Finset.range (2 ^ k)).filter
          (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℝ) * (d : ℝ) ^ 2
      ≤ (k : ℝ) * 2 ^ k := by exact_mod_cast window_drop k d m hd hm
    _ = (k : ℝ) * 2 ^ k := rfl

/-- **Density-1 (limit form) — the Terras theorem.**  For every `ε > 0` there is a
`K` such that for all `k ≥ K` and every aligned large window
(`m·2^k ≥ 3^k`), the fraction of integers in the window that do **not** drop within
`k` shortcut steps is `< ε`:
`#{i < 2^k : ¬(T^[k](m·2^k+i) < m·2^k+i)} / 2^k < ε`.
I.e. *almost every integer drops below itself* — Terras/Everett 1976/77, here
fully machine-verified by elementary means (Chebyshev, no probability framework). -/
theorem density_one_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → 3 ^ k ≤ m * 2 ^ k →
      (((Finset.range (2 ^ k)).filter
          (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℝ) / 2 ^ k < ε := by
  obtain ⟨K0, hK0⟩ := exists_nat_gt (81 / ε)
  refine ⟨max 8 K0, fun k m hk hm => ?_⟩
  have hk8 : 8 ≤ k := le_trans (le_max_left _ _) hk
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hkK0 : (81 : ℝ) / ε < k :=
    lt_of_lt_of_le hK0 (by exact_mod_cast le_trans (le_max_right _ _) hk)
  set d := k / 5 with hd_def
  have hd5 : 5 * d ≤ k := by omega
  have hd0 : 0 < d := by omega
  have hk9 : k ≤ 9 * d := by omega
  have hdR0 : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd0
  have hfrac := window_drop_frac k d m hd0 hd5 hm
  have hd_ge : (k : ℝ) / 9 ≤ d := by
    have : (k : ℝ) ≤ 9 * d := by exact_mod_cast hk9
    linarith
  have hdsq : (k : ℝ) ^ 2 / 81 ≤ (d : ℝ) ^ 2 := by nlinarith [hd_ge, hkpos.le]
  have hbound : (k : ℝ) / (d : ℝ) ^ 2 ≤ 81 / k := by
    rw [div_le_div_iff₀ (pow_pos hdR0 2) hkpos]; nlinarith [hdsq]
  have h81 : (81 : ℝ) / k < ε := by
    rw [div_lt_iff₀ hkpos, mul_comm]; exact (div_lt_iff₀ hε).mp hkK0
  exact lt_of_le_of_lt (hfrac.trans hbound) h81

end Collatz.Terras

#print axioms Collatz.Terras.pascal_sum
#print axioms Collatz.Terras.binom_var
#print axioms Collatz.Terras.binom_chebyshev
#print axioms Collatz.Terras.density_concentration
#print axioms Collatz.Terras.contraction
#print axioms Collatz.Terras.terrasC_le
#print axioms Collatz.Terras.drops
#print axioms Collatz.Terras.threshold_pow
#print axioms Collatz.Terras.oddSteps_mod
#print axioms Collatz.Terras.non_contract_bound
#print axioms Collatz.Terras.window_drop
#print axioms Collatz.Terras.window_drop_frac
#print axioms Collatz.Terras.density_one_limit
#print axioms Collatz.Terras.binom_first_moment
#print axioms Collatz.Terras.step_two
#print axioms Collatz.Terras.terras_encoding
#print axioms Collatz.Terras.T_modeq
#print axioms Collatz.Terras.parity_periodic
#print axioms Collatz.Terras.parity_inj
#print axioms Collatz.Terras.parity_injOn
#print axioms Collatz.Terras.parity_image_card
#print axioms Collatz.Terras.card_oddSteps_eq_choose
