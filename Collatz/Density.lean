import Collatz.Terras

/-!
# Divergence side: explicit drop-count lower bound (the Korec / Krasikov–Lagarias / Tao shadow)

`Terras.density_one_limit` says the *non-dropping* fraction in an aligned window
`→ 0`.  This file takes the complement: the **count of integers that DO drop below
themselves** within `k` shortcut steps is at least `(1 − k/d²)·2ᵏ`, a fraction
`→ 1`.  This is the formalizable, kernel-checked core shared by the whole
"almost all" family on the divergence side:

* Terras–Everett (1976/77): density-1 of finite stopping time — *have it*.
* Korec (1994): `Col_min(N) ≤ N^θ` for `θ > log3/log4 ≈ 0.7924`, almost all.
* Applegate–Lagarias (1995) `x^{0.81}`, **Krasikov–Lagarias (2003) `x^{0.84}`**:
  unconditional lower bounds on `#{n ≤ x : n reaches 1}` — *a positive-exponent
  count*, exactly the shape of `drop_frac_lower` below.
* Tao (2019): `Col_min(N)` is almost-bounded in logarithmic density.

**The wall.**  Every member of this family proves an *almost-all* / positive-count
statement; upgrading "almost all drop" to "**all** drop" is the measure-theoretic
barrier (the `T`-map's `2`-adic transfer operator is rank-1 with subdominant
eigenvalue `0` — ergodic, so measure methods yield density-1 but cannot remove the
measure-zero exceptional set).  No 2025–2026 technique surveyed (harmonic /
transfer-operator, near-conjugacy to a circle rotation, thermodynamic-entropy, the
several non-peer-reviewed "complete proofs") crosses it: they either *restate* the
barrier (operator-theoretic "criteria to be ruled out") or are unverified.  So the
honest divergence-side deliverable is this sharpened count — not a closure.
-/

namespace Collatz.Terras

open Finset

/-- The window splits into droppers and non-droppers: their counts sum to `2ᵏ`. -/
theorem window_card_split (k m : ℕ) :
    ((Finset.range (2 ^ k)).filter (fun i => T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i)).card
      + ((Finset.range (2 ^ k)).filter
          (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card
      = 2 ^ k := by
  rw [Finset.filter_card_add_filter_neg_card_eq_card, Finset.card_range]

/-- The dropping and non-dropping fractions of an aligned window sum to `1`. -/
theorem window_frac_split (k m : ℕ) :
    (((Finset.range (2 ^ k)).filter
        (fun i => T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i)).card : ℝ) / 2 ^ k
    + (((Finset.range (2 ^ k)).filter
        (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℝ) / 2 ^ k = 1 := by
  have h2k : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [div_add_div_same]
  have hsum : (((Finset.range (2 ^ k)).filter
        (fun i => T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i)).card : ℝ)
      + (((Finset.range (2 ^ k)).filter
        (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℝ)
      = (2 : ℝ) ^ k := by
    have := window_card_split k m
    have : (((Finset.range (2 ^ k)).filter
          (fun i => T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i)).card
        + ((Finset.range (2 ^ k)).filter
          (fun i => ¬ (T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i))).card : ℝ)
        = ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast this
    push_cast at this; linarith [this]
  rw [hsum]; exact div_self (ne_of_gt h2k)

/-- **Drop-count lower bound (fraction form).**  In an aligned large window
(`m·2ᵏ ≥ 3ᵏ`), with `0 < d`, `5d ≤ k`, the fraction of integers carried **below
themselves** within `k` shortcut steps is at least `1 − k/d²`:
`#{i < 2ᵏ : T^[k](m·2ᵏ+i) < m·2ᵏ+i} / 2ᵏ ≥ 1 − k/d²`.
(Complement of `window_drop_frac`.) -/
theorem drop_frac_lower (k d m : ℕ) (hd0 : 0 < d) (hd : 5 * d ≤ k) (hm : 3 ^ k ≤ m * 2 ^ k) :
    (1 : ℝ) - (k : ℝ) / (d : ℝ) ^ 2
      ≤ (((Finset.range (2 ^ k)).filter
          (fun i => T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i)).card : ℝ) / 2 ^ k := by
  have hsplit := window_frac_split k m
  have hnd := window_drop_frac k d m hd0 hd hm
  linarith

/-- **Density-1 of dropping (limit form).**  For every `ε > 0` there is `K` such
that for all `k ≥ K` and every aligned large window (`m·2ᵏ ≥ 3ᵏ`), the fraction of
integers in the window carried below themselves within `k` steps **exceeds**
`1 − ε`:
`#{i < 2ᵏ : T^[k](m·2ᵏ+i) < m·2ᵏ+i} / 2ᵏ > 1 − ε`.
The positive-count companion to `density_one_limit`: *almost every integer has
finite (≤ k-step) stopping time* — the strongest unconditional divergence-side
statement, with the gap to "every integer" being exactly the measure barrier. -/
theorem density_one_drop_limit (ε : ℝ) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ k m : ℕ, K ≤ k → 3 ^ k ≤ m * 2 ^ k →
      (1 : ℝ) - ε < (((Finset.range (2 ^ k)).filter
          (fun i => T^[k] (m * 2 ^ k + i) < m * 2 ^ k + i)).card : ℝ) / 2 ^ k := by
  obtain ⟨K, hK⟩ := density_one_limit ε hε
  refine ⟨K, fun k m hk hm => ?_⟩
  have hsplit := window_frac_split k m
  have hnd := hK k m hk hm
  linarith

end Collatz.Terras

#print axioms Collatz.Terras.window_card_split
#print axioms Collatz.Terras.drop_frac_lower
#print axioms Collatz.Terras.density_one_drop_limit
