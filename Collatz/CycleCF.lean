import Collatz.Steiner

/-!
# Unconditional short-cycle exclusion via continued-fraction convergents of `log₂ 3`

`CycleApprox.cycle_logb_approx` left one step open: "near-convergent ⟹ no cycle".
This file closes it for every cycle length below an explicit bound, with **no
transcendence input** (no Baker, no irrationality measure, no `GapMeasure`).

* `best_approx_neg` — the best-approximation property of a unimodular pair
  `(p,q)`, `(p',q')` (`|pq' − p'q| = 1`, `2^p < 3^q`, `3^q' < 2^p'`), in purely
  multiplicative integer form: for `1 ≤ n < q'`, `3^n < 2^S ⟹ 2^S/3^n ≥ 3^q/2^p`.
* `no_cycle_lt_of_convergents` — combined with the Steiner bound
  `(2^S − 3^n)·M ≤ n·3^n` (`cycle_steiner`), one integer check
  `q'·2^p ≤ (3^q − 2^p)·M` excludes **every** nontrivial cycle of length `n < q'`
  whose elements are all `≥ M`.
* `no_cycle_below_397573379` — instance with the convergents `357638239/225644606`,
  `630138897/397573379` of `log₂ 3` and the verification floor `M = 2^71`.
* `best_approx_pos`, `no_cycle_lt_of_convergents_pos` — the mirrored statements
  (bound `n < q` on the lower-side denominator, gap measured by `2^p'/3^q'`), which
  admit a semiconvergent for `(p,q)`.
* `no_cycle_below_2611084880` — instance with the semiconvergent
  `4138471621/2611084880`; supersedes the bound above.

The only external input is the floor (`∀ i, 2^71 ≤ x i`, Barina's computation).
The three big-integer facts are discharged by `native_decide`.
-/

namespace Collatz

open Finset

/-- **Best approximation, multiplicative form.**  If `(p,q)`, `(p',q')` is a
unimodular pair straddling `log₂ 3` (`2^p < 3^q`, `3^q' < 2^p'`), then any `(S,n)`
with `1 ≤ n < q'` and `3^n < 2^S` satisfies `2^S/3^n ≥ 3^q/2^p`. -/
theorem best_approx_neg (p q p' q' : ℕ) (e : ℤ)
    (hdet : (p : ℤ) * q' - p' * q = e) (he : e * e = 1)
    (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hA : 2 ^ p < 3 ^ q) (hB : 3 ^ q' < 2 ^ p')
    (n S : ℕ) (hn : 1 ≤ n) (hnq : n < q') (hgt : 3 ^ n < 2 ^ S) :
    3 ^ q * 3 ^ n ≤ 2 ^ S * 2 ^ p := by
  have hα : (p : ℝ) * Real.log 2 < q * Real.log 3 := by
    have h : ((2 : ℝ) ^ p) < (3 : ℝ) ^ q := by exact_mod_cast hA
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hβ : (q' : ℝ) * Real.log 3 < p' * Real.log 2 := by
    have h : ((3 : ℝ) ^ q') < (2 : ℝ) ^ p' := by exact_mod_cast hB
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hΛ : (n : ℝ) * Real.log 3 < S * Real.log 2 := by
    have h : ((3 : ℝ) ^ n) < (2 : ℝ) ^ S := by exact_mod_cast hgt
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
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
  have hnq0 : (n : ℤ) < q' := by exact_mod_cast hnq
  suffices hlog : ((q : ℝ) + n) * Real.log 3 ≤ ((S : ℝ) + p) * Real.log 2 by
    have h3 : Real.log ((3 : ℝ) ^ q * 3 ^ n) ≤ Real.log ((2 : ℝ) ^ S * 2 ^ p) := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      linarith
    have h4 : (3 : ℝ) ^ q * 3 ^ n ≤ (2 : ℝ) ^ S * 2 ^ p :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
    exact_mod_cast h4
  rcases le_or_lt b 0 with hb0 | hb1
  · -- b ≤ 0 forces a ≥ 1, making `S log 2 − n log 3 < 0`: impossible.
    exfalso
    have ha1 : 1 ≤ a := by
      by_contra hcon
      have ha0 : a ≤ 0 := by omega
      have e1 : 0 ≤ (-a) * q := mul_nonneg (by linarith) hq0.le
      have e2 : 0 ≤ (-b) * q' := mul_nonneg (by linarith) hq'0.le
      linarith [e1, e2, h2]
    have haR : (1 : ℝ) ≤ a := by exact_mod_cast ha1
    have hbR : (b : ℝ) ≤ 0 := by exact_mod_cast hb0
    have t1 : 0 ≤ ((a : ℝ) - 1) * (q * Real.log 3 - p * Real.log 2) :=
      mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (-(b : ℝ)) * (p' * Real.log 2 - q' * Real.log 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hS' : (S : ℝ) * Real.log 2 = ((a : ℝ) * p + b * p') * Real.log 2 := by rw [h1R]
    have hn' : (n : ℝ) * Real.log 3 = ((a : ℝ) * q + b * q') * Real.log 3 := by rw [h2R]
    linarith [t1, t2, hΛ, hα, hS', hn']
  · -- b ≥ 1 forces a ≤ −1, giving the bound.
    have ha1 : a ≤ -1 := by
      by_contra hcon
      have ha0 : 0 ≤ a := by omega
      have e1 : 0 ≤ a * q := mul_nonneg ha0 hq0.le
      have e2 : 0 ≤ (b - 1) * q' := mul_nonneg (by linarith) hq'0.le
      linarith [e1, e2, h2]
    have haR : (a : ℝ) ≤ -1 := by exact_mod_cast ha1
    have hbR : (0 : ℝ) ≤ b := by
      have : (0 : ℤ) ≤ b := by omega
      exact_mod_cast this
    have t1 : 0 ≤ (-(a : ℝ) - 1) * (q * Real.log 3 - p * Real.log 2) :=
      mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (b : ℝ) * (p' * Real.log 2 - q' * Real.log 3) :=
      mul_nonneg hbR (by linarith)
    have hS' : (S : ℝ) * Real.log 2 = ((a : ℝ) * p + b * p') * Real.log 2 := by rw [h1R]
    have hn' : (n : ℝ) * Real.log 3 = ((a : ℝ) * q + b * q') * Real.log 3 := by rw [h2R]
    linarith [t1, t2, hS', hn']

/-- **No cycle shorter than `q'`, from one convergent pair and one integer check.**
No transcendence hypothesis: only the unimodular pair, its two sign facts, and
`q'·2^p ≤ (3^q − 2^p)·M`. -/
theorem no_cycle_lt_of_convergents (p q p' q' M : ℕ) (e : ℤ)
    (hdet : (p : ℤ) * q' - p' * q = e) (he : e * e = 1)
    (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hA : 2 ^ p < 3 ^ q) (hB : 3 ^ q' < 2 ^ p')
    (hchk : q' * 2 ^ p ≤ (3 ^ q - 2 ^ p) * M)
    (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n) (hnq : n < q') (hM : 1 ≤ M) (hnM : n ≤ 3 * M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  have hgt : 3 ^ n < 2 ^ (∑ j ∈ Finset.range n, a j) :=
    Cycle.cycle_needs_2S_gt_3n n hn x a hpos hstep hper
  have hgap : 3 ^ n + (2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n)
      ≤ 2 ^ (∑ j ∈ Finset.range n, a j) := by omega
  have hst : ((2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n : ℕ) : ℝ) * M ≤ n * 3 ^ n :=
    cycle_steiner n x a M (2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n) hM hn hnM hpos hxM
      hstep hper hgap
  generalize (∑ j ∈ Finset.range n, a j) = S at hgt hgap hst
  have hba : 3 ^ q * 3 ^ n ≤ 2 ^ S * 2 ^ p :=
    best_approx_neg p q p' q' e hdet he hq hq' hA hB n S hn hnq hgt
  have hstN : (2 ^ S - 3 ^ n) * M ≤ n * 3 ^ n := by exact_mod_cast hst
  have h1 : (3 ^ q - 2 ^ p) * 3 ^ n ≤ (2 ^ S - 3 ^ n) * 2 ^ p := by
    rw [Nat.sub_mul, Nat.sub_mul]
    have hc : 2 ^ p * 3 ^ n = 3 ^ n * 2 ^ p := Nat.mul_comm _ _
    omega
  have h2 : q' * (2 ^ p * 3 ^ n) ≤ n * (2 ^ p * 3 ^ n) := by
    calc q' * (2 ^ p * 3 ^ n) = q' * 2 ^ p * 3 ^ n := by ring
      _ ≤ (3 ^ q - 2 ^ p) * M * 3 ^ n := Nat.mul_le_mul_right _ hchk
      _ = (3 ^ q - 2 ^ p) * 3 ^ n * M := by ring
      _ ≤ (2 ^ S - 3 ^ n) * 2 ^ p * M := Nat.mul_le_mul_right _ h1
      _ = (2 ^ S - 3 ^ n) * M * 2 ^ p := by ring
      _ ≤ n * 3 ^ n * 2 ^ p := Nat.mul_le_mul_right _ hstN
      _ = n * (2 ^ p * 3 ^ n) := by ring
  have hpp : 0 < 2 ^ p * 3 ^ n := by positivity
  have := Nat.le_of_mul_le_mul_right h2 hpp
  omega

/-- **Unconditional (modulo the verification floor) short-cycle exclusion.**
There is no Syracuse cycle of length `1 ≤ n < 397573379` all of whose elements are
`≥ 2^71`.  No measure / Baker hypothesis. -/
theorem no_cycle_below_397573379 (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n)
    (hnq : n < 397573379) (hxM : ∀ i, 2 ^ 71 ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  have hA : 2 ^ 357638239 < 3 ^ 225644606 := by native_decide
  have hB : 3 ^ 397573379 < 2 ^ 630138897 := by native_decide
  have hchk : 397573379 * 2 ^ 357638239 ≤ (3 ^ 225644606 - 2 ^ 357638239) * 2 ^ 71 := by
    native_decide
  have hbig : (397573379 : ℕ) ≤ 3 * 2 ^ 71 := by norm_num
  exact no_cycle_lt_of_convergents 357638239 225644606 630138897 397573379 (2 ^ 71) (-1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hB hchk n x a hn hnq
    Nat.one_le_two_pow (le_trans hnq.le hbig)
    (fun i => lt_of_lt_of_le (by positivity) (hxM i)) hxM hstep hper

/-- **Best approximation, mirrored form.**  Same unimodular pair, but now the bound
on `n` is the *lower-side* denominator `q` (`2^p < 3^q`) and the gap is measured by
the *upper-side* fraction: for `1 ≤ n < q`, `3^n < 2^S ⟹ 2^S/3^n ≥ 2^p'/3^q'`.
Applied with `(p,q)` a **semiconvergent**, this reaches cycle lengths beyond the
next convergent denominator that fits in machine big-integers. -/
theorem best_approx_pos (p q p' q' : ℕ) (e : ℤ)
    (hdet : (p : ℤ) * q' - p' * q = e) (he : e * e = 1)
    (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hA : 2 ^ p < 3 ^ q) (hB : 3 ^ q' < 2 ^ p')
    (n S : ℕ) (hn : 1 ≤ n) (hnq : n < q) (hgt : 3 ^ n < 2 ^ S) :
    2 ^ p' * 3 ^ n ≤ 2 ^ S * 3 ^ q' := by
  have hα : (p : ℝ) * Real.log 2 < q * Real.log 3 := by
    have h : ((2 : ℝ) ^ p) < (3 : ℝ) ^ q := by exact_mod_cast hA
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hβ : (q' : ℝ) * Real.log 3 < p' * Real.log 2 := by
    have h : ((3 : ℝ) ^ q') < (2 : ℝ) ^ p' := by exact_mod_cast hB
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
  have hΛ : (n : ℝ) * Real.log 3 < S * Real.log 2 := by
    have h : ((3 : ℝ) ^ n) < (2 : ℝ) ^ S := by exact_mod_cast hgt
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Real.log_pow] at this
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
  have hnq0 : (n : ℤ) < q := by exact_mod_cast hnq
  suffices hlog : (p' : ℝ) * Real.log 2 + n * Real.log 3
      ≤ (S : ℝ) * Real.log 2 + q' * Real.log 3 by
    have h3 : Real.log ((2 : ℝ) ^ p' * 3 ^ n) ≤ Real.log ((2 : ℝ) ^ S * 3 ^ q') := by
      rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      linarith
    have h4 : (2 : ℝ) ^ p' * 3 ^ n ≤ (2 : ℝ) ^ S * 3 ^ q' :=
      (Real.log_le_log_iff (by positivity) (by positivity)).mp h3
    exact_mod_cast h4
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
    have hS' : (S : ℝ) * Real.log 2 = ((a : ℝ) * p + b * p') * Real.log 2 := by rw [h1R]
    have hn' : (n : ℝ) * Real.log 3 = ((a : ℝ) * q + b * q') * Real.log 3 := by rw [h2R]
    linarith [t1, t2, hS', hn']
  · -- a ≥ 1 forces b ≤ −1, making `S log 2 − n log 3 < 0`: impossible.
    exfalso
    have hb1 : b ≤ -1 := by
      by_contra hcon
      have hb0 : 0 ≤ b := by omega
      have e1 : 0 ≤ (a - 1) * q := mul_nonneg (by linarith) hq0.le
      have e2 : 0 ≤ b * q' := mul_nonneg hb0 hq'0.le
      linarith [e1, e2, h2]
    have haR : (1 : ℝ) ≤ a := by
      have : (1 : ℤ) ≤ a := by omega
      exact_mod_cast this
    have hbR : (b : ℝ) ≤ -1 := by exact_mod_cast hb1
    have t1 : 0 ≤ (a : ℝ) * (q * Real.log 3 - p * Real.log 2) :=
      mul_nonneg (by linarith) (by linarith)
    have t2 : 0 ≤ (-(b : ℝ)) * (p' * Real.log 2 - q' * Real.log 3) :=
      mul_nonneg (by linarith) (by linarith)
    have hS' : (S : ℝ) * Real.log 2 = ((a : ℝ) * p + b * p') * Real.log 2 := by rw [h1R]
    have hn' : (n : ℝ) * Real.log 3 = ((a : ℝ) * q + b * q') * Real.log 3 := by rw [h2R]
    linarith [t1, t2, hΛ, hS', hn']

/-- **No cycle shorter than `q` (mirrored check).**  Same pair, bound on the
lower-side denominator `q`; the integer check is `q·3^q' ≤ (2^p' − 3^q')·M`. -/
theorem no_cycle_lt_of_convergents_pos (p q p' q' M : ℕ) (e : ℤ)
    (hdet : (p : ℤ) * q' - p' * q = e) (he : e * e = 1)
    (hq : 1 ≤ q) (hq' : 1 ≤ q')
    (hA : 2 ^ p < 3 ^ q) (hB : 3 ^ q' < 2 ^ p')
    (hchk : q * 3 ^ q' ≤ (2 ^ p' - 3 ^ q') * M)
    (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n) (hnq : n < q) (hM : 1 ≤ M) (hnM : n ≤ 3 * M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  have hgt : 3 ^ n < 2 ^ (∑ j ∈ Finset.range n, a j) :=
    Cycle.cycle_needs_2S_gt_3n n hn x a hpos hstep hper
  have hgap : 3 ^ n + (2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n)
      ≤ 2 ^ (∑ j ∈ Finset.range n, a j) := by omega
  have hst : ((2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n : ℕ) : ℝ) * M ≤ n * 3 ^ n :=
    cycle_steiner n x a M (2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n) hM hn hnM hpos hxM
      hstep hper hgap
  generalize (∑ j ∈ Finset.range n, a j) = S at hgt hgap hst
  have hba : 2 ^ p' * 3 ^ n ≤ 2 ^ S * 3 ^ q' :=
    best_approx_pos p q p' q' e hdet he hq hq' hA hB n S hn hnq hgt
  have hstN : (2 ^ S - 3 ^ n) * M ≤ n * 3 ^ n := by exact_mod_cast hst
  have h1 : (2 ^ p' - 3 ^ q') * 3 ^ n ≤ (2 ^ S - 3 ^ n) * 3 ^ q' := by
    rw [Nat.sub_mul, Nat.sub_mul]
    have hc : 3 ^ q' * 3 ^ n = 3 ^ n * 3 ^ q' := Nat.mul_comm _ _
    omega
  have h2 : q * (3 ^ q' * 3 ^ n) ≤ n * (3 ^ q' * 3 ^ n) := by
    calc q * (3 ^ q' * 3 ^ n) = q * 3 ^ q' * 3 ^ n := by ring
      _ ≤ (2 ^ p' - 3 ^ q') * M * 3 ^ n := Nat.mul_le_mul_right _ hchk
      _ = (2 ^ p' - 3 ^ q') * 3 ^ n * M := by ring
      _ ≤ (2 ^ S - 3 ^ n) * 3 ^ q' * M := Nat.mul_le_mul_right _ h1
      _ = (2 ^ S - 3 ^ n) * M * 3 ^ q' := by ring
      _ ≤ n * 3 ^ n * 3 ^ q' := Nat.mul_le_mul_right _ hstN
      _ = n * (3 ^ q' * 3 ^ n) := by ring
  have hpp : 0 < 3 ^ q' * 3 ^ n := by positivity
  have := Nat.le_of_mul_le_mul_right h2 hpp
  omega

/-- **Extended short-cycle exclusion.**  No Syracuse cycle of length
`1 ≤ n < 2611084880` all of whose elements are `≥ 2^71`.  Uses the semiconvergent
`4138471621/2611084880 = (357638239 + 6·630138897)/(225644606 + 6·397573379)`
(the largest one whose powers stay below the `2^32`-bit big-integer limit on
Windows) together with the convergent `630138897/397573379`. -/
theorem no_cycle_below_2611084880 (n : ℕ) (x a : ℕ → ℕ) (hn : 1 ≤ n)
    (hnq : n < 2611084880) (hxM : ∀ i, 2 ^ 71 ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) : False := by
  have hA : 2 ^ 4138471621 < 3 ^ 2611084880 := by native_decide
  have hB : 3 ^ 397573379 < 2 ^ 630138897 := by native_decide
  have hchk : 2611084880 * 3 ^ 397573379 ≤ (2 ^ 630138897 - 3 ^ 397573379) * 2 ^ 71 := by
    native_decide
  have hbig : (2611084880 : ℕ) ≤ 3 * 2 ^ 71 := by norm_num
  exact no_cycle_lt_of_convergents_pos 4138471621 2611084880 630138897 397573379 (2 ^ 71) (-1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hA hB hchk n x a hn hnq
    Nat.one_le_two_pow (le_trans hnq.le hbig)
    (fun i => lt_of_lt_of_le (by positivity) (hxM i)) hxM hstep hper

end Collatz

#print axioms Collatz.best_approx_pos
#print axioms Collatz.no_cycle_lt_of_convergents_pos
#print axioms Collatz.no_cycle_below_2611084880
#print axioms Collatz.best_approx_neg
#print axioms Collatz.no_cycle_lt_of_convergents
#print axioms Collatz.no_cycle_below_397573379
