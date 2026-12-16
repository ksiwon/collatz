import Mathlib

/-!
# Cycle case — the Diophantine half of Collatz

The Collatz problem splits into two independent statements:
* **no divergence** — measure-theoretic / Tao barrier (formalized conditionally in
  `Collatz.M2d.caseI_no_div`);
* **no nontrivial cycle** — a Diophantine / S-unit (Baker) problem.

The cycle half is *search-shaped* (rule out solutions of an explicit equation),
which is the kind of problem where AI-assisted methods (AlphaEvolve-style search
+ Lean verification) have a 2025–2026 track record.  The full result needs
Baker's theorem on linear forms in logarithms (not in Mathlib), but the algebraic
skeleton and small-length cases are fully elementary and machine-verifiable here.

This file is the cycle-case analogue of the `M1`–`M2d` envelope work: it does the
*real, honest, elementary* pieces and isolates the Baker input as the open gap.
-/

namespace Collatz.Cycle
open Nat

/-- **The only length-1 Syracuse cycle is the trivial one.**
A length-1 cycle is an odd `x > 0` fixed by the Syracuse map `x ↦ (3x+1)/2^a`
with `a` the 2-adic valuation of `3x+1` (so `2^a ∣ 3x+1`).  The only solution is
`x = 1` (with `a = 2`), i.e. the trivial cycle `1 → 4 → 2 → 1`.  Elementary —
no Baker bound needed. -/
theorem only_trivial_1_cycle (x a : ℕ) (hx : 0 < x)
    (ha : 2 ^ a ∣ (3 * x + 1)) (hfix : (3 * x + 1) / 2 ^ a = x) :
    x = 1 ∧ a = 2 := by
  -- clear the division: 3x+1 = 2^a · x
  have hkey : 3 * x + 1 = 2 ^ a * x := Nat.eq_mul_of_div_eq_right ha hfix
  -- x divides both 3x+1 (= 2^a·x) and 3x, hence x ∣ 1, hence x = 1
  have hxdvd : x ∣ 1 := by
    have h1 : x ∣ 3 * x + 1 := by rw [hkey]; exact dvd_mul_left x (2 ^ a)
    have h2 : x ∣ 3 * x := dvd_mul_left x 3
    simpa using Nat.dvd_sub' h1 h2
  have hx1 : x = 1 := Nat.dvd_one.mp hxdvd
  subst hx1
  -- now 3·1+1 = 2^a·1, so 2^a = 4 = 2^2, so a = 2
  have ha4 : (2 : ℕ) ^ a = 2 ^ 2 := by omega
  exact ⟨rfl, Nat.pow_right_injective (by norm_num) ha4⟩

/-- **Every nontrivial cycle needs `2^S > 3^n`.**  For a Syracuse `n`-cycle of
positive integers `x₀,…,x_{n-1}` with deep-step exponents `a₀,…,a_{n-1}`
(`3xᵢ+1 = 2^{aᵢ}·x_{i+1}`, cyclic `x n = x 0`), the total exponent
`S = Σ aᵢ` satisfies `3^n < 2^S`.

Proof: take the product of all `n` step equations.
`∏(3xᵢ+1) = 2^S·∏xᵢ` (the `x_{i+1}` product re-indexes to `∏xᵢ` by the cyclic
condition), while termwise `3xᵢ < 3xᵢ+1` gives `3ⁿ·∏xᵢ < ∏(3xᵢ+1)`.  Cancel the
positive `∏xᵢ`.  Elementary — this is the gateway constraint behind the
continued-fraction / Baker analysis of cycle length. -/
theorem cycle_needs_2S_gt_3n (n : ℕ) (hn : 0 < n) (x a : ℕ → ℕ)
    (hpos : ∀ i, 0 < x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1))
    (hper : x n = x 0) :
    3 ^ n < 2 ^ (∑ j ∈ Finset.range n, a j) := by
  set S := ∑ j ∈ Finset.range n, a j with hS
  set P := ∏ i ∈ Finset.range n, x i with hP
  have hPpos : 0 < P := Finset.prod_pos (fun i _ => hpos i)
  -- the cyclic re-indexing ∏ x(i+1) = ∏ x i = P
  have hshift : ∏ i ∈ Finset.range n, x (i + 1) = P := by
    have e1 : ∏ i ∈ Finset.range (n + 1), x i
        = (∏ i ∈ Finset.range n, x (i + 1)) * x 0 := Finset.prod_range_succ' x n
    have e2 : ∏ i ∈ Finset.range (n + 1), x i
        = (∏ i ∈ Finset.range n, x i) * x n := Finset.prod_range_succ x n
    rw [hper] at e2
    exact Nat.eq_of_mul_eq_mul_right (hpos 0) (e1.symm.trans e2)
  -- ∏ (3 xᵢ + 1) = 2^S · P
  have hprodstep : ∏ i ∈ Finset.range n, (3 * x i + 1) = 2 ^ S * P := by
    rw [Finset.prod_congr rfl (fun i hi => hstep i (Finset.mem_range.mp hi)),
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hshift]
  -- 3^n · P < ∏ (3 xᵢ + 1)
  have hconst : ∏ i ∈ Finset.range n, (3 * x i) = 3 ^ n * P := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hP]
  have hgt : 3 ^ n * P < ∏ i ∈ Finset.range n, (3 * x i + 1) := by
    rw [← hconst]
    exact Finset.prod_lt_prod_of_nonempty (fun i _ => by have := hpos i; omega)
      (fun i _ => by omega) ⟨0, Finset.mem_range.mpr hn⟩
  rw [hprodstep] at hgt
  exact lt_of_mul_lt_mul_right hgt (Nat.zero_le _)

/-- **Multiplicative cycle relation.**  Taking the product of the `n` deep-step
identities over the cycle, `∏(3xᵢ+1) = 2^S · ∏xᵢ`.  Dividing by `∏(3xᵢ) = 3^n·∏xᵢ`
gives `2^S/3^n = ∏(1+1/(3xᵢ))`, the starting point of Steiner's analysis: the linear
form `S·log2 − n·log3` is small (`≤ n/(3·x_min)`), which against an effective
irrationality lower bound forces `x_min` polynomially bounded in `n`.  (That
real-analytic step --- product `⇒` small linear form, combined with the measure ---
is the Baker barrier and is not formalized here.) -/
theorem cycle_prod (n : ℕ) (x a : ℕ → ℕ) (hpos : ∀ i, 0 < x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    ∏ i ∈ Finset.range n, (3 * x i + 1)
      = 2 ^ (∑ j ∈ Finset.range n, a j) * ∏ i ∈ Finset.range n, x i := by
  have hshift : ∏ i ∈ Finset.range n, x (i + 1) = ∏ i ∈ Finset.range n, x i := by
    have e1 : ∏ i ∈ Finset.range (n + 1), x i
        = (∏ i ∈ Finset.range n, x (i + 1)) * x 0 := Finset.prod_range_succ' x n
    have e2 : ∏ i ∈ Finset.range (n + 1), x i
        = (∏ i ∈ Finset.range n, x i) * x n := Finset.prod_range_succ x n
    rw [hper] at e2
    exact Nat.eq_of_mul_eq_mul_right (hpos 0) (e1.symm.trans e2)
  rw [Finset.prod_congr rfl (fun i hi => hstep i (Finset.mem_range.mp hi)),
      Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hshift]

/-- **Multiplicative smallness (log-free Steiner bound).**  If every cycle element
is `≥ M ≥ 1`, then `2^S · M^n ≤ (3M+1)^n`, i.e. `2^S/3^n ≤ (1+1/(3M))^n`.  Pure ℕ,
no logarithms: the per-term inequality `(3xᵢ+1)·M ≤ (3M+1)·xᵢ` is just `M ≤ xᵢ`;
take the product and cancel `∏xᵢ` against `cycle_prod`.  Combined with an effective
\emph{lower} bound `2^S ≥ 3^n(1+c/n^κ)` (irrationality of `log₂3`), the squeeze
`1+c/n^κ ≤ (1+1/(3M))^n` forces the minimal element `M` polynomially bounded in `n`
(Steiner); that last step needs `(1+t)^n ≤ e^{nt}`, i.e. real analysis. -/
theorem cycle_smallness (n : ℕ) (x a : ℕ → ℕ) (M : ℕ) (hM : 1 ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    2 ^ (∑ j ∈ Finset.range n, a j) * M ^ n ≤ (3 * M + 1) ^ n := by
  have hterm : ∀ i ∈ Finset.range n, (3 * x i + 1) * M ≤ (3 * M + 1) * x i :=
    fun i _ => by nlinarith [hxM i]
  have hprodle : (∏ i ∈ Finset.range n, (3 * x i + 1)) * M ^ n
               ≤ (3 * M + 1) ^ n * ∏ i ∈ Finset.range n, x i := by
    have h1 : ∏ i ∈ Finset.range n, ((3 * x i + 1) * M)
            ≤ ∏ i ∈ Finset.range n, ((3 * M + 1) * x i) := Finset.prod_le_prod' hterm
    rwa [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
         Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range] at h1
  rw [cycle_prod n x a hpos hstep hper] at hprodle
  have hPpos : 0 < ∏ i ∈ Finset.range n, x i := Finset.prod_pos (fun i _ => hpos i)
  have key : (2 ^ (∑ j ∈ Finset.range n, a j) * M ^ n) * (∏ i ∈ Finset.range n, x i)
           ≤ (3 * M + 1) ^ n * (∏ i ∈ Finset.range n, x i) := by
    rw [show (2 ^ (∑ j ∈ Finset.range n, a j) * M ^ n) * (∏ i ∈ Finset.range n, x i)
          = 2 ^ (∑ j ∈ Finset.range n, a j) * (∏ i ∈ Finset.range n, x i) * M ^ n from by ring]
    exact hprodle
  exact Nat.le_of_mul_le_mul_right key hPpos

/-- **Machine interface for the cycle wall.**  Given *any* effective gap lower
bound `3^n + G ≤ 2^S` (the irrationality-measure input — Baker, Rhin/Wu, or a
future holonomy result), the cycle with all elements `≥ M` satisfies the
kernel-checked constraint `(3^n + G)·M^n ≤ (3M+1)^n`.  This is the *verification*
side as a script: plug in any verified `G` and the constraint follows; the sharp
extraction `M ≤ poly(n)` from it uses `(1+1/(3M))^n ≤ e^{n/(3M)}` (real analysis).
Producing a better `G` (smaller irrationality measure) is the open research input. -/
theorem cycle_gap_ineq (n : ℕ) (x a : ℕ → ℕ) (M G : ℕ) (hM : 1 ≤ M)
    (hpos : ∀ i, 0 < x i) (hxM : ∀ i, M ≤ x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (hgap : 3 ^ n + G ≤ 2 ^ (∑ j ∈ Finset.range n, a j)) :
    (3 ^ n + G) * M ^ n ≤ (3 * M + 1) ^ n :=
  (mul_le_mul_right' hgap (M ^ n)).trans
    (cycle_smallness n x a M hM hpos hxM hstep hper)

/-- Telescoping accumulator for the cycle equation:
`cycAcc a m = Σ_{i<m} 3^{m-1-i} · 2^{a₀+⋯+a_{i-1}}`, defined by the clean
recurrence `cycAcc a (m+1) = 3·cycAcc a m + 2^{a₀+⋯+a_{m-1}}` (avoids ℕ
exponent subtraction). -/
def cycAcc (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | (m + 1) => 3 * cycAcc a m + 2 ^ (∑ j ∈ Finset.range m, a j)

/-- **The cycle equation (telescoped), general partial form.**  Unrolling the
Syracuse deep steps `3xᵢ+1 = 2^{aᵢ}·x_{i+1}` for `m ≤ n` steps gives
`2^{a₀+⋯+a_{m-1}}·x_m = 3^m·x₀ + cycAcc a m`. -/
theorem cycle_equation (n : ℕ) (x a : ℕ → ℕ)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) :
    ∀ m, m ≤ n → 2 ^ (∑ j ∈ Finset.range m, a j) * x m = 3 ^ m * x 0 + cycAcc a m := by
  intro m
  induction m with
  | zero => intro _; simp [cycAcc]
  | succ k ih =>
    intro hm
    have hk : k ≤ n := by omega
    have hkn : k < n := by omega
    have ihk := ih hk
    have hsk := hstep k hkn
    have hSp : (∑ j ∈ Finset.range (k + 1), a j) = (∑ j ∈ Finset.range k, a j) + a k :=
      Finset.sum_range_succ a k
    have hrec : cycAcc a (k + 1) = 3 * cycAcc a k + 2 ^ (∑ j ∈ Finset.range k, a j) := rfl
    calc 2 ^ (∑ j ∈ Finset.range (k + 1), a j) * x (k + 1)
        = 2 ^ (∑ j ∈ Finset.range k, a j) * (2 ^ a k * x (k + 1)) := by rw [hSp, pow_add]; ring
      _ = 2 ^ (∑ j ∈ Finset.range k, a j) * (3 * x k + 1) := by rw [← hsk]
      _ = 3 * (2 ^ (∑ j ∈ Finset.range k, a j) * x k) + 2 ^ (∑ j ∈ Finset.range k, a j) := by ring
      _ = 3 * (3 ^ k * x 0 + cycAcc a k) + 2 ^ (∑ j ∈ Finset.range k, a j) := by rw [ihk]
      _ = 3 ^ (k + 1) * x 0 + cycAcc a (k + 1) := by rw [hrec]; ring

/-- **The cycle equation (closed form).**  A Syracuse `n`-cycle satisfies
`2^S·x₀ = 3^n·x₀ + cycAcc a n` with `S = Σaᵢ`.  Equivalently
`x₀·(2^S − 3^n) = cycAcc a n` — the exact Diophantine constraint whose
solvability the Baker / continued-fraction analysis bounds. -/
theorem cycle_eq (n : ℕ) (x a : ℕ → ℕ)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    2 ^ (∑ j ∈ Finset.range n, a j) * x 0 = 3 ^ n * x 0 + cycAcc a n := by
  have h := cycle_equation n x a hstep n (le_refl n)
  rwa [hper] at h

/-- **Cycle Diophantine constraint.**  Combining `cycle_eq` with the gateway
inequality, a Syracuse `n`-cycle forces `(2^S − 3^n)·x₀ = cycAcc a n`.  Since
`2^S − 3^n > 0`, the minimal element is `x₀ = cycAcc a n / (2^S − 3^n)`; bounding
when this can be a positive integer is exactly the Baker / continued-fraction
problem (how close `S·log 2` can be to `n·log 3`).  This is where Mathlib stops
(no linear-forms-in-logarithms) — the isolated open gap for the cycle case. -/
theorem cycle_diophantine (n : ℕ) (x a : ℕ → ℕ)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0) :
    (2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n) * x 0 = cycAcc a n := by
  have heq := cycle_eq n x a hstep hper
  rw [Nat.sub_mul]
  omega

/-- `2^m ≠ 3^n` for `n ≥ 1` (parity: `3^n` is odd, `2^m` is a power of two).
The `n = 0` rung of the Diophantine ladder behind the cycle case: the gap
`2^S − 3^n` is never zero — the elementary root of why `S·log2 ≠ n·log3`. -/
theorem two_pow_ne_three_pow (m n : ℕ) (hn : 0 < n) : 2 ^ m ≠ 3 ^ n := by
  intro h
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [pow_zero] at h
    have h3 : (3 : ℕ) ≤ 3 ^ n := by
      calc (3 : ℕ) = 3 ^ 1 := (pow_one 3).symm
        _ ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hn
    omega
  · have hL : (2 : ℕ) ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
    rw [h] at hL
    exact absurd (Nat.Prime.dvd_of_dvd_pow Nat.prime_two hL) (by decide)

/-- **`log₂ 3` is irrational.**  (Not in Mathlib.)  If `logb 2 3 = q ∈ ℚ`, then
`2^q = 3`; raising to `q.den` gives `2^{q.num} = 3^{q.den}`, contradicting
`two_pow_ne_three_pow`.  This is the irrationality underlying `2^S ≠ 3^n`; the
*effective* version (a lower bound on `|S·log2 − n·log3|`) is the Baker input that
Mathlib lacks. -/
theorem irrational_logb_two_three : Irrational (Real.logb 2 3) := by
  rintro ⟨q, hq⟩
  have hb3 : (2 : ℝ) ^ (q : ℝ) = 3 := by
    rw [hq]; exact Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)
  have hqpos : 0 < q := by
    have h0 : (0 : ℝ) < (q : ℝ) := by
      rw [hq]; exact Real.logb_pos (by norm_num) (by norm_num)
    exact_mod_cast h0
  have hnumpos : 0 < q.num := Rat.num_pos.mpr hqpos
  have hdR : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
  have hkey : (2 : ℝ) ^ (q.num : ℝ) = (3 : ℝ) ^ (q.den : ℝ) := by
    have e : ((2 : ℝ) ^ (q : ℝ)) ^ (q.den : ℝ) = (3 : ℝ) ^ (q.den : ℝ) := by rw [hb3]
    rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)] at e
    have hqd : (q : ℝ) * (q.den : ℝ) = (q.num : ℝ) := by rw [Rat.cast_def]; field_simp
    rwa [hqd] at e
  rw [Real.rpow_intCast, Real.rpow_natCast] at hkey
  obtain ⟨M, hM⟩ : ∃ M : ℕ, q.num = (M : ℤ) :=
    ⟨q.num.toNat, (Int.toNat_of_nonneg hnumpos.le).symm⟩
  rw [hM, zpow_natCast] at hkey
  have hnat : (2 : ℕ) ^ M = 3 ^ q.den := by exact_mod_cast hkey
  exact two_pow_ne_three_pow M q.den q.den_pos hnat

/-- **The only length-2 Syracuse cycle is trivial.**  Two odd positives `x, y`
with `3x+1 = 2^a·y` and `3y+1 = 2^b·x` (`a,b ≥ 1`) force `x = y = 1`.  Elementary:
substituting gives `2^{a+b}·x = 9x + 3 + 2^a`, which bounds `a,b ≤ 3`; the finite
check leaves only `(a,b) = (2,2)`, giving `x = y = 1`. -/
theorem only_trivial_2_cycle (x y a b : ℕ) (hx : 0 < x) (hy : 0 < y)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hxy : 3 * x + 1 = 2 ^ a * y) (hyx : 3 * y + 1 = 2 ^ b * x) :
    x = 1 ∧ y = 1 := by
  have hkey : 2 ^ (a + b) * x = 9 * x + 3 + 2 ^ a := by
    calc 2 ^ (a + b) * x = 2 ^ a * (2 ^ b * x) := by rw [pow_add]; ring
      _ = 2 ^ a * (3 * y + 1) := by rw [hyx]
      _ = 3 * (2 ^ a * y) + 2 ^ a := by ring
      _ = 3 * (3 * x + 1) + 2 ^ a := by rw [← hxy]
      _ = 9 * x + 3 + 2 ^ a := by ring
  have hab : 2 ^ (a + b) = 2 ^ a * 2 ^ b := pow_add 2 a b
  have h2a : 2 ≤ 2 ^ a :=
    (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) ha)
  have h2b : 2 ≤ 2 ^ b :=
    (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hb)
  have hge9 : 9 < 2 ^ (a + b) := by
    rcases Nat.lt_or_ge 9 (2 ^ (a + b)) with h | h
    · exact h
    · exfalso; have := mul_le_mul_right' h x; omega
  have hsub : (2 ^ (a + b) - 9) * x = 3 + 2 ^ a := by rw [Nat.sub_mul]; omega
  have hbd : 2 ^ (a + b) - 9 ≤ 3 + 2 ^ a :=
    le_trans (Nat.le_mul_of_pos_right _ hx) hsub.le
  have hbd2 : 2 ^ a * 2 ^ b ≤ 12 + 2 ^ a := by rw [← hab]; omega
  have hale : 2 ^ a ≤ 12 := by have := mul_le_mul_left' h2b (2 ^ a); omega
  have hble : 2 ^ b ≤ 12 := by have := mul_le_mul_right' h2a (2 ^ b); omega
  have ha3 : a ≤ 3 := by
    by_contra h; push_neg at h
    have : 2 ^ 4 ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  have hb3 : b ≤ 3 := by
    by_contra h; push_neg at h
    have : 2 ^ 4 ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    norm_num at this; omega
  interval_cases a <;> interval_cases b <;> norm_num at hkey hxy hyx <;> omega

/-! ## The Diophantine bridge (where Baker / arithmetic-holonomy bounds enter)

`cycle_diophantine` gives `(2^S − 3^n)·x₀ = cycAcc a n`.  The number `2^S − 3^n`
is the **2–3 gap** `|2^S − 3^n|`; an *effective lower bound* `G ≤ 2^S − 3^n`
(from `|S·log2 − n·log3|` bounds — Baker, or the 2025 Calegari–Dimitrov–Tang
arithmetic-holonomy effective irrationality measures) is exactly the Diophantine
input that the cycle case needs.  These two lemmas isolate that input as a
hypothesis: a large gap forces the minimal cycle element small, and if the gap
exceeds the accumulator there is **no cycle**. -/

/-- **Gap ⇒ small minimal element.**  If `G` lower-bounds the 2–3 gap `2^S − 3^n`,
then `G·x₀ ≤ cycAcc a n`: a Diophantine lower bound on the gap pins the minimal
cycle element. -/
theorem cycle_from_gap (n : ℕ) (x a : ℕ → ℕ)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (G : ℕ) (hgap : G ≤ 2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n) :
    G * x 0 ≤ cycAcc a n :=
  (mul_le_mul_right' hgap (x 0)).trans_eq (cycle_diophantine n x a hstep hper)

/-- **Steiner lever: an effective gap bound bounds the minimal element.**
If `0 < G ≤ 2^S − 3^n`, then `x₀ ≤ cycAcc a n / G`.  This is the genuine mechanism
behind Steiner's and Simons–de Weger's cycle exclusions: an effective lower bound
`G` on the 2–3 gap (from the irrationality measure of `log₂ 3`: Rhin's linear
independence measure `< 7.616`, Wu's `μ(log 3) ≤ 5.116`) caps the minimal cycle
element; combined with the structure of `cycAcc` and computational verification of
small starts, this excludes cycles up to large lengths. -/
theorem cycle_min_le (n : ℕ) (x a : ℕ → ℕ)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (G : ℕ) (hG : 0 < G) (hgap : G ≤ 2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n) :
    x 0 ≤ cycAcc a n / G := by
  rw [Nat.le_div_iff_mul_le hG, Nat.mul_comm]
  exact cycle_from_gap n x a hstep hper G hgap

/-- **(Degenerate form — kept for completeness, not the operative lever.)**
The hypotheses below are jointly *unsatisfiable* for an actual cycle: the cycle
equation forces `2^S − 3^n = cycAcc/x₀ ≤ cycAcc` (as `x₀ ≥ 1`), so `G ≤ 2^S − 3^n`
already gives `G ≤ cycAcc`, contradicting `cycAcc < G`.  Hence one cannot exclude a
cycle by exhibiting such a `G`; the real lever is `cycle_min_le` (it bounds `x₀`,
it does not by itself yield a contradiction).  This lemma merely records that the
two bounds cannot co-occur. -/
theorem no_cycle_of_gap (n : ℕ) (x a : ℕ → ℕ) (hpos : ∀ i, 0 < x i)
    (hstep : ∀ i < n, 3 * x i + 1 = 2 ^ a i * x (i + 1)) (hper : x n = x 0)
    (G : ℕ) (hgap : G ≤ 2 ^ (∑ j ∈ Finset.range n, a j) - 3 ^ n)
    (hsmall : cycAcc a n < G) : False := by
  have hle : G * x 0 ≤ cycAcc a n := cycle_from_gap n x a hstep hper G hgap
  have hG : G ≤ G * x 0 := Nat.le_mul_of_pos_right G (hpos 0)
  omega

end Collatz.Cycle

#print axioms Collatz.Cycle.only_trivial_1_cycle
#print axioms Collatz.Cycle.cycle_needs_2S_gt_3n
#print axioms Collatz.Cycle.cycle_prod
#print axioms Collatz.Cycle.cycle_smallness
#print axioms Collatz.Cycle.cycle_eq
#print axioms Collatz.Cycle.cycle_diophantine
#print axioms Collatz.Cycle.only_trivial_2_cycle
#print axioms Collatz.Cycle.cycle_from_gap
#print axioms Collatz.Cycle.cycle_min_le
#print axioms Collatz.Cycle.no_cycle_of_gap
#print axioms Collatz.Cycle.two_pow_ne_three_pow
#print axioms Collatz.Cycle.irrational_logb_two_three
