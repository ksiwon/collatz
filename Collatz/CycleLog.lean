import Collatz.Steiner

/-!
# Short-cycle exclusion without giant powers: certified enclosures of `log 2`, `log 3`

`CycleCF` evaluates `2^p` vs `3^q` by `native_decide`, which caps the reachable
cycle length at the big-integer limit of the build platform (`n < 2.61·10⁹`).
This file removes that cap:

* `log_two_enclosure`, `log_three_halves_enclosure` — rational enclosures of
  `log 2` and `log (3/2)` to `~10⁻²⁸` from the Mercator series with explicit
  remainder (`Real.abs_log_sub_add_sum_range_le`).
* `best_approx_log` — best approximation of a unimodular pair, in log form, valid
  for every `1 ≤ n < q + q'`: `S·log 2 − n·log 3 ≥ p'·log 2 − q'·log 3`.
* `cycle_log_gap_le` — the product bound `2^S·M^n ≤ (3M+1)^n` (`cycle_smallness`)
  in log form: `S·log 2 − n·log 3 ≤ n/(3M)` (a factor 3 sharper than the
  Steiner form used in `CycleCF`).
* `no_cycle_lt_of_log` — hence no cycle of length `n < N` when
  `N ≤ q + q'` and `N ≤ 3M·(p'·log 2 − q'·log 3)`.
* `no_cycle_below_71707000000` — instance with the convergents
  `103768467013/65470613321`, `10439860591/6586818670` of `log₂ 3`, floor `2^71`.
* `farey_gap`, `cycle_slope_lt`, `no_cycle_lt_of_farey` — comparing slopes instead
  of linear forms: no cycle of length `n < q + q'` as soon as
  `q' < 3M·(p'·log 2 − q'·log 3)`.
* `no_cycle_below_72057431991` — the same pair and floor; this is the full range of
  the product bound (the next candidate slope needs a floor above `2^71.88`).

All numeric facts are rational-arithmetic checks on `ℚ` (numbers of a few hundred
digits), discharged by `decide +kernel`: the kernel itself evaluates them (GMP-backed
`Nat` literals), so no `Lean.ofReduceBool` / compiler trust is involved.
-/

namespace Collatz

open Finset

/-- Partial sum of `log 2 = Σ (1/2)^(i+1)/(i+1)`. -/
def s2 : ℚ := ∑ i ∈ Finset.range 95, (1 / 2 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)
/-- Remainder bound for `s2`. -/
def e2 : ℚ := (1 / 2 : ℚ) ^ (95 + 1) / (1 - 1 / 2)
/-- Partial sum of `log (3/2) = Σ (1/3)^(i+1)/(i+1)`. -/
def s3 : ℚ := ∑ i ∈ Finset.range 60, (1 / 3 : ℚ) ^ (i + 1) / ((i : ℚ) + 1)
/-- Remainder bound for `s3`. -/
def e3 : ℚ := (1 / 3 : ℚ) ^ (60 + 1) / (1 - 1 / 3)

theorem log_two_enclosure : |(s2 : ℝ) - Real.log 2| ≤ (e2 : ℝ) := by
  have habs : |(1 / 2 : ℝ)| = 1 / 2 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 2 : ℝ)) (by rw [habs]; norm_num) 95
  have hlog : Real.log (1 - (1 / 2 : ℝ)) = -Real.log 2 := by
    rw [show (1 - (1 / 2 : ℝ)) = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hs : ((s2 : ℚ) : ℝ) = ∑ i ∈ Finset.range 95, (1 / 2 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp only [s2]; push_cast; rfl
  have he : ((e2 : ℚ) : ℝ) = (1 / 2 : ℝ) ^ (95 + 1) / (1 - 1 / 2) := by
    simp only [e2]; push_cast; rfl
  rw [hlog, habs, ← sub_eq_add_neg] at h
  rw [hs, he]
  exact h

theorem log_three_halves_enclosure : |(s3 : ℝ) - Real.log (3 / 2)| ≤ (e3 : ℝ) := by
  have habs : |(1 / 3 : ℝ)| = 1 / 3 := abs_of_pos (by norm_num)
  have h := Real.abs_log_sub_add_sum_range_le (x := (1 / 3 : ℝ)) (by rw [habs]; norm_num) 60
  have hlog : Real.log (1 - (1 / 3 : ℝ)) = -Real.log (3 / 2) := by
    rw [show (1 - (1 / 3 : ℝ)) = (3 / 2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hs : ((s3 : ℚ) : ℝ) = ∑ i ∈ Finset.range 60, (1 / 3 : ℝ) ^ (i + 1) / ((i : ℝ) + 1) := by
    simp only [s3]; push_cast; rfl
  have he : ((e3 : ℚ) : ℝ) = (1 / 3 : ℝ) ^ (60 + 1) / (1 - 1 / 3) := by
    simp only [e3]; push_cast; rfl
  rw [hlog, habs, ← sub_eq_add_neg] at h
  rw [hs, he]
  exact h

theorem log_two_bounds :
    (s2 : ℝ) - e2 ≤ Real.log 2 ∧ Real.log 2 ≤ (s2 : ℝ) + e2 := by
  have h := abs_le.mp log_two_enclosure
  constructor <;> linarith [h.1, h.2]

theorem log_three_bounds :
    ((s2 : ℝ) - e2) + ((s3 : ℝ) - e3) ≤ Real.log 3 ∧
      Real.log 3 ≤ ((s2 : ℝ) + e2) + ((s3 : ℝ) + e3) := by
  have h2 := abs_le.mp log_two_enclosure
  have h3 := abs_le.mp log_three_halves_enclosure
  have hsplit : Real.log 3 = Real.log 2 + Real.log (3 / 2) := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]

/-- **Best approximation, log form, range `n < q + q'`.**  For a unimodular pair
straddling `log₂ 3` (`p/q` below, `p'/q'` above) every `(S,n)` with `1 ≤ n < q + q'`
and `S·log 2 > n·log 3` has gap at least that of `(p',q')`. -/
theorem best_approx_log (p q p' q' : ℕ) (e : ℤ)
    (hdet : (p : ℤ) * q' - p' * q = e) (he : e * e = 1)
    (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hα : (p : ℝ) * Real.log 2 < q * Real.log 3)
    (hβ : (q' : ℝ) * Real.log 3 < p' * Real.log 2)
    (n S : ℕ) (hn : 1 ≤ n) (hnq : n < q + q')
    (hΛ : (n : ℝ) * Real.log 3 < S * Real.log 2) :
    (p' : ℝ) * Real.log 2 - q' * Real.log 3 ≤ S * Real.log 2 - n * Real.log 3 := by
  obtain ⟨a, ha⟩ : ∃ a : ℤ, a = e * ((S : ℤ) * q' - n * p') := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℤ, b = e * ((n : ℤ) * p - S * q) := ⟨_, rfl⟩
  have h1 : a * p + b * p' = S := by
    rw [ha, hb]; linear_combination (e * S) * hdet + (S : ℤ) * he
  have h2 : a * q + b * q' = n := by
    rw [ha, hb]; linear_combination (e * n) * hdet + (n : ℤ) * he
  have h1R : (a : ℝ) * p + b * p' = S := by exact_mod_cast h1
  have h2R : (a : ℝ) * q + b * q' = n := by exact_mod_cast h2
  have hq0 : (0 : ℤ) < q := by exact_mod_cast hq
  have hq'0 : (0 : ℤ) < q' := by exact_mod_cast hq'
  have hn0 : (1 : ℤ) ≤ n := by exact_mod_cast hn
  have hnq0 : (n : ℤ) < q + q' := by exact_mod_cast hnq
  have hS' : (S : ℝ) * Real.log 2 = ((a : ℝ) * p + b * p') * Real.log 2 := by rw [h1R]
  have hn' : (n : ℝ) * Real.log 3 = ((a : ℝ) * q + b * q') * Real.log 3 := by rw [h2R]
  rcases le_or_lt a 0 with ha0 | ha1
  · -- a ≤ 0 forces b ≥ 1, giving the bound.
    have hb1 : 1 ≤ b := by
      by_contra hcon
      have hb0 : b ≤ 0 := by omega
      have e1 : 0 ≤ (-a) * q := mul_nonneg (by linarith) hq0.le
      have e2 : 0 ≤ (-b) * q' := mul_nonneg (by linarith) hq'0.le
      linarith [e1, e2, h2]
    have haR : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
    have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb1
    have t1 : 0 ≤ (-(a : ℝ)) * (q * Real.log 3 - p * Real.log 2) :=
      mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ ((b : ℝ) - 1) * (p' * Real.log 2 - q' * Real.log 3) :=
      mul_nonneg (by linarith) (by linarith)
    linarith [t1, t2, hS', hn']
  · exfalso
    have ha1' : (1 : ℤ) ≤ a := by omega
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1'
    rcases le_or_lt b 0 with hb0 | hb1
    · -- a ≥ 1, b ≤ 0: `S log 2 − n log 3 < 0`.
      have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
      have t1 : 0 ≤ ((a : ℝ) - 1) * (q * Real.log 3 - p * Real.log 2) :=
        mul_nonneg (by linarith) (by linarith)
      have t2 : 0 ≤ (-(b : ℝ)) * (p' * Real.log 2 - q' * Real.log 3) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [t1, t2, hΛ, hα, hS', hn']
    · -- a ≥ 1, b ≥ 1: `n ≥ q + q'`.
      have hb1' : (1 : ℤ) ≤ b := by omega
      have e1 : 0 ≤ (a - 1) * q := mul_nonneg (by linarith) hq0.le
      have e2 : 0 ≤ (b - 1) * q' := mul_nonneg (by linarith) hq'0.le
      linarith [e1, e2, h2]

/-- **Product bound in log form.**  On a cycle with all elements `≥ M`,
`S·log 2 − n·log 3 ≤ n/(3M)`. -/
theorem cycle_log_gap_le (n : ℕ) (x a : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    ((∑ j ∈ Finset.range n, a j : ℕ) : ℝ) * Real.log 2 - n * Real.log 3
      ≤ (n : ℝ) / (3 * M) := by
  have h := Cycle.cycle_smallness n x a M hM hpos hxM hstep hper
  generalize (∑ j ∈ Finset.range n, a j) = S at h ⊢
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have hR : (2 : ℝ) ^ S * (M : ℝ) ^ n ≤ (3 * (M : ℝ) + 1) ^ n := by exact_mod_cast h
  have hlog : Real.log ((2 : ℝ) ^ S * (M : ℝ) ^ n) ≤ Real.log ((3 * (M : ℝ) + 1) ^ n) :=
    Real.log_le_log (by positivity) hR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  have h1 : Real.log (3 * (M : ℝ) + 1) ≤ Real.log 3 + Real.log M + 1 / (3 * M) := by
    have hy : Real.log ((3 * (M : ℝ) + 1) / (3 * M)) ≤ (3 * (M : ℝ) + 1) / (3 * M) - 1 :=
      Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div (by positivity) (by positivity),
      Real.log_mul (by norm_num) (ne_of_gt hM0)] at hy
    have he : (3 * (M : ℝ) + 1) / (3 * M) - 1 = 1 / (3 * M) := by field_simp
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have h2 := mul_le_mul_of_nonneg_left h1 hn0
  have h3 : (n : ℝ) * (Real.log 3 + Real.log M + 1 / (3 * M))
      = n * Real.log 3 + n * Real.log M + n / (3 * M) := by ring
  linarith

/-- **No cycle shorter than `N`, log form.**  No giant powers: the hypotheses are
real inequalities between `log 2` and `log 3`. -/
theorem no_cycle_lt_of_log (p q p' q' M N : ℕ) (e : ℤ)
    (hdet : (p : ℤ) * q' - p' * q = e) (he : e * e = 1)
    (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hα : (p : ℝ) * Real.log 2 < q * Real.log 3)
    (hβ : (q' : ℝ) * Real.log 3 < p' * Real.log 2)
    (hN : N ≤ q + q')
    (hchk : (N : ℝ) ≤ 3 * M * ((p' : ℝ) * Real.log 2 - q' * Real.log 3))
    (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n) (hnN : n < N) (hM : 1 ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  have hgt : 3 ^ n < 2 ^ (∑ j ∈ Finset.range n, a j) :=
    Cycle.cycle_needs_2S_gt_3n n hn x a hpos hstep hper
  have hgap := cycle_log_gap_le n x a M hM hpos hxM hstep hper
  generalize (∑ j ∈ Finset.range n, a j) = S at hgt hgap
  have hΛ : (n : ℝ) * Real.log 3 < S * Real.log 2 := by
    have h : ((3 : ℝ) ^ n) < (2 : ℝ) ^ S := by exact_mod_cast hgt
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hba := best_approx_log p q p' q' e hdet he hq hq' hα hβ n S hn
    (lt_of_lt_of_le hnN hN) hΛ
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have h5 : 3 * (M : ℝ) * ((n : ℝ) / (3 * M)) = n := by field_simp
  have h6 : 3 * (M : ℝ) * ((p' : ℝ) * Real.log 2 - q' * Real.log 3)
      ≤ 3 * (M : ℝ) * ((n : ℝ) / (3 * M)) :=
    mul_le_mul_of_nonneg_left (le_trans hba hgap) (by positivity)
  have h7 : (N : ℝ) ≤ n := by linarith
  have h8 : N ≤ n := by exact_mod_cast h7
  omega

/-- **Short-cycle exclusion beyond the big-integer limit.**  No Syracuse cycle of
length `1 ≤ n < 71707000000` all of whose elements are `≥ 2^71`. -/
theorem no_cycle_below_71707000000 (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n)
    (hnq : n < 71707000000) (hxM : ∀ i, 2 ^ 71 ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  obtain ⟨l2lo, l2hi⟩ := log_two_bounds
  obtain ⟨l3lo, l3hi⟩ := log_three_bounds
  have QA : (103768467013 : ℚ) * (s2 + e2) < 65470613321 * ((s2 - e2) + (s3 - e3)) := by
    decide +kernel
  have QB : (6586818670 : ℚ) * ((s2 + e2) + (s3 + e3)) < 10439860591 * (s2 - e2) := by
    decide +kernel
  have QC : (71707000000 : ℚ)
      ≤ 3 * 2 ^ 71 * (10439860591 * (s2 - e2) - 6586818670 * ((s2 + e2) + (s3 + e3))) := by
    decide +kernel
  have RA : (103768467013 : ℝ) * ((s2 : ℝ) + e2)
      < 65470613321 * (((s2 : ℝ) - e2) + ((s3 : ℝ) - e3)) := by exact_mod_cast QA
  have RB : (6586818670 : ℝ) * (((s2 : ℝ) + e2) + ((s3 : ℝ) + e3))
      < 10439860591 * ((s2 : ℝ) - e2) := by exact_mod_cast QB
  have RC : (71707000000 : ℝ)
      ≤ 3 * 2 ^ 71 * (10439860591 * ((s2 : ℝ) - e2)
          - 6586818670 * (((s2 : ℝ) + e2) + ((s3 : ℝ) + e3))) := by exact_mod_cast QC
  have hα : ((103768467013 : ℕ) : ℝ) * Real.log 2 < ((65470613321 : ℕ) : ℝ) * Real.log 3 := by
    push_cast; linarith
  have hβ : ((6586818670 : ℕ) : ℝ) * Real.log 3 < ((10439860591 : ℕ) : ℝ) * Real.log 2 := by
    push_cast; linarith
  have hchk : ((71707000000 : ℕ) : ℝ)
      ≤ 3 * ((2 ^ 71 : ℕ) : ℝ)
        * (((10439860591 : ℕ) : ℝ) * Real.log 2 - ((6586818670 : ℕ) : ℝ) * Real.log 3) := by
    push_cast
    have hmono : (10439860591 : ℝ) * ((s2 : ℝ) - e2)
          - 6586818670 * (((s2 : ℝ) + e2) + ((s3 : ℝ) + e3))
        ≤ 10439860591 * Real.log 2 - 6586818670 * Real.log 3 := by linarith
    have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 71)
    linarith
  exact no_cycle_lt_of_log 103768467013 65470613321 10439860591 6586818670 (2 ^ 71)
    71707000000 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hα hβ
    (by norm_num) hchk n x a hn hnq Nat.one_le_two_pow
    (fun i => lt_of_lt_of_le (by positivity) (hxM i)) hxM hstep hper

/-! ## Farey sharpening: the full elementary range

`best_approx_log` bounds the linear form `S·log 2 − n·log 3` from below by its value
at the upper convergent, and loses a factor `n/q'`.  Comparing *slopes* instead is
sharp: by Farey adjacency every fraction `S/n > log₂3` with `n < q + q'` satisfies
`S/n ≥ p'/q'`.  With floor `2^71` this excludes every `n < q + q' = 72057431991`,
which is exactly the range the product bound can reach (the next candidate,
`S/n = 114208327604/72057431991`, would need a floor above `2^71.88`). -/

/-- **Farey gap.**  If `p'q − pq' = 1`, `p/q < S/n` and `n < q + q'`, then
`p'/q' ≤ S/n`. -/
theorem farey_gap (p q p' q' n S : ℕ) (hdet : p' * q = p * q' + 1)
    (hlow : p * n < S * q) (hn : n < q + q') : p' * n ≤ S * q' := by
  by_contra hcon
  push_neg at hcon
  have h1 : (S : ℤ) * q' + 1 ≤ p' * n := by exact_mod_cast hcon
  have h2 : (p : ℤ) * n + 1 ≤ S * q := by exact_mod_cast hlow
  have hd : (p' : ℤ) * q = p * q' + 1 := by exact_mod_cast hdet
  have hn' : (n : ℤ) < q + q' := by exact_mod_cast hn
  have e1 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg q : (0 : ℤ) ≤ q)
  have e2 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg q' : (0 : ℤ) ≤ q')
  have key : (n : ℤ) = q * (p' * n) - q' * (p * n) := by
    have : (q : ℤ) * (p' * n) - q' * (p * n) = n * (p' * q - p * q') := by ring
    rw [this, hd]; ring
  nlinarith [e1, e2, key, hn']

/-- **Cycle slope bound.**  On a cycle of length `n ≥ 1` with all elements `≥ M`,
for every admissible `(u,v,M)` (`(3M+1)^v < 2^u·M^v`): `S/n < u/v`.  Together with
`3^n < 2^S` this confines the slope of a cycle to `(log₂3, log₂(3+1/M))`. -/
theorem cycle_slope_lt (n : ℕ) (x a : ℕ → ℕ) (u v M : ℕ) (hn : 1 ≤ n) (hM1 : 1 ≤ M)
    (hM : (3 * M + 1) ^ v < 2 ^ u * M ^ v)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    v * ∑ j ∈ Finset.range n, a j < u * n := by
  have h := Cycle.cycle_smallness n x a M hM1 hpos hxM hstep hper
  generalize (∑ j ∈ Finset.range n, a j) = S at h ⊢
  by_contra hcon
  push_neg at hcon
  have h1 : (2 ^ u * M ^ v) ^ n ≤ ((3 * M + 1) ^ v) ^ n := by
    calc (2 ^ u * M ^ v) ^ n = 2 ^ (u * n) * M ^ (v * n) := by
          rw [mul_pow, ← pow_mul, ← pow_mul]
      _ ≤ 2 ^ (v * S) * M ^ (v * n) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hcon)
      _ = (2 ^ S * M ^ n) ^ v := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm S v, mul_comm n v]
      _ ≤ ((3 * M + 1) ^ n) ^ v := Nat.pow_le_pow_left h v
      _ = ((3 * M + 1) ^ v) ^ n := by rw [← pow_mul, ← pow_mul, mul_comm n v]
  have h2 : ((3 * M + 1) ^ v) ^ n < (2 ^ u * M ^ v) ^ n :=
    Nat.pow_lt_pow_left hM (by omega)
  exact absurd h1 (not_le.mpr h2)

/-- **No cycle shorter than `q + q'`, slope form.**  `p/q < log₂3 < p'/q'` Farey
neighbours; the only numeric input is `q' < 3M·(p'·log 2 − q'·log 3)`. -/
theorem no_cycle_lt_of_farey (p q p' q' M : ℕ)
    (hdet : p' * q = p * q' + 1)
    (hα : (p : ℝ) * Real.log 2 < q * Real.log 3)
    (hchk : (q' : ℝ) < 3 * M * ((p' : ℝ) * Real.log 2 - q' * Real.log 3))
    (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n) (hnN : n < q + q') (hM : 1 ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  have hgt : 3 ^ n < 2 ^ (∑ j ∈ Finset.range n, a j) :=
    Cycle.cycle_needs_2S_gt_3n n hn x a hpos hstep hper
  have hgap := cycle_log_gap_le n x a M hM hpos hxM hstep hper
  generalize (∑ j ∈ Finset.range n, a j) = S at hgt hgap
  have hΛ : (n : ℝ) * Real.log 3 < S * Real.log 2 := by
    have h : ((3 : ℝ) ^ n) < (2 : ℝ) ^ S := by exact_mod_cast hgt
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlow : p * n < S * q := by
    have h1 : (n : ℝ) * ((p : ℝ) * Real.log 2) < n * (q * Real.log 3) :=
      mul_lt_mul_of_pos_left hα hnR
    have h2 : (q : ℝ) * (n * Real.log 3) ≤ q * (S * Real.log 2) :=
      mul_le_mul_of_nonneg_left hΛ.le (Nat.cast_nonneg q)
    have h3 : ((p : ℝ) * n) * Real.log 2 < ((S : ℝ) * q) * Real.log 2 := by nlinarith
    have h4 : (p : ℝ) * n < S * q := lt_of_mul_lt_mul_right h3 hl2.le
    exact_mod_cast h4
  have hf := farey_gap p q p' q' n S hdet hlow hnN
  have hfR : (p' : ℝ) * n ≤ S * q' := by exact_mod_cast hf
  have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hM0 : (0 : ℝ) < M := by linarith
  have h5 : ((p' : ℝ) * n) * Real.log 2 ≤ ((S : ℝ) * q') * Real.log 2 :=
    mul_le_mul_of_nonneg_right hfR hl2.le
  have h6 : (q' : ℝ) * ((S : ℝ) * Real.log 2 - n * Real.log 3) ≤ q' * ((n : ℝ) / (3 * M)) :=
    mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg q')
  have h9 : (q' : ℝ) * ((n : ℝ) / (3 * M)) = n * (q' / (3 * M)) := by ring
  have h7 : (n : ℝ) * ((p' : ℝ) * Real.log 2 - q' * Real.log 3) ≤ n * (q' / (3 * M)) := by
    rw [← h9]; nlinarith
  have h10 : (p' : ℝ) * Real.log 2 - q' * Real.log 3 ≤ q' / (3 * M) :=
    le_of_mul_le_mul_left h7 hnR
  have h11 : ((p' : ℝ) * Real.log 2 - q' * Real.log 3) * (3 * M) ≤ q' :=
    (le_div_iff₀ (by positivity)).mp h10
  linarith

/-- **Short-cycle exclusion, full elementary range.**  No Syracuse cycle of length
`1 ≤ n < 72057431991` all of whose elements are `≥ 2^71`.  Equivalently such a cycle
has at least `114208327604` halvings. -/
theorem no_cycle_below_72057431991 (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n)
    (hnq : n < 72057431991) (hxM : ∀ i, 2 ^ 71 ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  obtain ⟨l2lo, l2hi⟩ := log_two_bounds
  obtain ⟨l3lo, l3hi⟩ := log_three_bounds
  have QA : (103768467013 : ℚ) * (s2 + e2) < 65470613321 * ((s2 - e2) + (s3 - e3)) := by
    decide +kernel
  have QC : (71707000000 : ℚ)
      ≤ 3 * 2 ^ 71 * (10439860591 * (s2 - e2) - 6586818670 * ((s2 + e2) + (s3 + e3))) := by
    decide +kernel
  have RA : (103768467013 : ℝ) * ((s2 : ℝ) + e2)
      < 65470613321 * (((s2 : ℝ) - e2) + ((s3 : ℝ) - e3)) := by exact_mod_cast QA
  have RC : (71707000000 : ℝ)
      ≤ 3 * 2 ^ 71 * (10439860591 * ((s2 : ℝ) - e2)
          - 6586818670 * (((s2 : ℝ) + e2) + ((s3 : ℝ) + e3))) := by exact_mod_cast QC
  have hα : ((103768467013 : ℕ) : ℝ) * Real.log 2 < ((65470613321 : ℕ) : ℝ) * Real.log 3 := by
    push_cast; linarith
  have hchk : ((6586818670 : ℕ) : ℝ)
      < 3 * ((2 ^ 71 : ℕ) : ℝ)
        * (((10439860591 : ℕ) : ℝ) * Real.log 2 - ((6586818670 : ℕ) : ℝ) * Real.log 3) := by
    push_cast
    have hmono : (10439860591 : ℝ) * ((s2 : ℝ) - e2)
          - 6586818670 * (((s2 : ℝ) + e2) + ((s3 : ℝ) + e3))
        ≤ 10439860591 * Real.log 2 - 6586818670 * Real.log 3 := by linarith
    have := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 3 * 2 ^ 71)
    linarith
  exact no_cycle_lt_of_farey 103768467013 65470613321 10439860591 6586818670 (2 ^ 71)
    (by norm_num) hα hchk n x a hn (lt_of_lt_of_le hnq (by norm_num)) Nat.one_le_two_pow
    (fun i => lt_of_lt_of_le (by positivity) (hxM i)) hxM hstep hper

end Collatz

#print axioms Collatz.farey_gap
#print axioms Collatz.cycle_slope_lt
#print axioms Collatz.no_cycle_below_72057431991

#print axioms Collatz.log_two_enclosure
#print axioms Collatz.best_approx_log
#print axioms Collatz.cycle_log_gap_le
#print axioms Collatz.no_cycle_lt_of_log
#print axioms Collatz.no_cycle_below_71707000000
