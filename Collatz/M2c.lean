/-
  Collatz/M2c.lean
  M2c: connecting ρ(V) to actual Collatz block ratios, using Mathlib.

  Strategy (w = x+1 coordinates):
   • shallow step  x ↦ (3x+1)/2  on x ≡ 3 (mod 4)  multiplies w by 3/2;
   • m shallow steps multiply w by 3^m / 2^m  (telescoping);
   • the deep step y ↦ z = (3y+1)/2^R gives z+1 = (3w - 2 + 2^R)/2^R;
   • composing yields the anchor transition  w' = 3^(V-1)(3w+2^R-2)/2^(R+V-1),
     hence the block ratio bound  w'/w ≤ ρ(V).
-/
import Mathlib
import Collatz.Envelope

namespace Collatz.M2c
open Nat

/-- **Shallow step in the w-coordinate.**  For `x ≡ 3 (mod 4)` the Syracuse shallow
    step `x ↦ (3x+1)/2` sends `w = x+1` to `3w/2` (an exact Nat identity, since
    `x ≡ 3 (mod 4)` makes `x+1` divisible by 4). -/
theorem shallow_w (x : ℕ) (hx : x % 4 = 3) :
    ((3 * x + 1) / 2 + 1) = 3 * (x + 1) / 2 := by
  omega

/-- After a shallow step from `x ≡ 3 (mod 4)`, the new `w` value `3w/2` is even iff the
    block continues; the 2-adic valuation of `w` drops by exactly 1 (ladder descent). -/
theorem shallow_v2_drop (x : ℕ) (hx : x % 4 = 3) :
    padicValNat 2 ((3 * x + 1) / 2 + 1) = padicValNat 2 (x + 1) - 1 := by
  rw [shallow_w x hx]
  have hw4 : (x + 1) % 4 = 0 := by omega
  have hwpos : 0 < x + 1 := by omega
  -- 3 * (x+1) / 2 = 3 * ((x+1)/2), and (x+1)/2 is even
  have hdiv : 3 * (x + 1) / 2 = 3 * ((x + 1) / 2) := by omega
  rw [hdiv, padicValNat.mul (by norm_num) (by omega),
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3), zero_add]
  -- now: padicValNat 2 ((x+1)/2) = padicValNat 2 (x+1) - 1
  obtain ⟨k, hk⟩ : 2 ∣ (x + 1) := by omega
  rw [hk, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2),
      padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
  omega

/-- The shallow `w`-map `w ↦ 3w/2`. -/
def wstep (w : ℕ) : ℕ := 3 * w / 2

/-- **Telescoping.**  Applying the shallow `w`-map `m` times to `2^m · t` gives `3^m · t`.
    (Equivalently `m` shallow steps multiply `w` by `3^m/2^m`.) -/
theorem wstep_iter : ∀ (m t : ℕ), wstep^[m] (2 ^ m * t) = 3 ^ m * t := by
  intro m
  induction m with
  | zero => intro t; simp [wstep]
  | succ k ih =>
    intro t
    rw [Function.iterate_succ', Function.comp_apply,
        (by ring : 2 ^ (k + 1) * t = 2 ^ k * (2 * t)), ih (2 * t)]
    unfold wstep
    rw [(by ring : 3 * (3 ^ k * (2 * t)) = 3 ^ (k + 1) * t * 2)]
    generalize 3 ^ (k + 1) * t = A
    omega

/-- **Deep step in the w-coordinate.**  With `R = v₂(3y+1)` and `z = (3y+1)/2^R` the
    post-deep odd value, `z + 1 = (3w - 2 + 2^R)/2^R` where `w = y+1`. -/
theorem deep_w (y : ℕ) :
    (3 * y + 1) / 2 ^ (padicValNat 2 (3 * y + 1)) + 1
      = (3 * (y + 1) - 2 + 2 ^ (padicValNat 2 (3 * y + 1))) / 2 ^ (padicValNat 2 (3 * y + 1)) := by
  have hpos : 0 < 2 ^ (padicValNat 2 (3 * y + 1)) := by positivity
  rw [(by omega : 3 * (y + 1) - 2 = 3 * y + 1), Nat.add_div_right _ hpos]

/-- Telescoping in division form: `m` shallow steps send `wz` (with `2^m ∣ wz`) to
    `3^m · wz / 2^m`. -/
theorem wstep_block (m wz : ℕ) (hdvd : 2 ^ m ∣ wz) :
    wstep^[m] wz = 3 ^ m * wz / 2 ^ m := by
  obtain ⟨t, rfl⟩ := hdvd
  rw [wstep_iter m t, (by ring : 3 ^ m * (2 ^ m * t) = 2 ^ m * (3 ^ m * t)),
      Nat.mul_div_cancel_left _ (by positivity)]

/-- **Anchor transition formula** (cleared of division).
    With `R = v₂(3y+1)`, `wz = z+1` the post-deep `w`-value, and `m = V-1 = v₂(wz)-1`
    shallow steps, the next anchor's `w'` satisfies
    `w' · 2^(R+m) = 3^m · (3y+1 + 2^R)`,  i.e. `w' = 3^m (3w+2^R-2) / 2^(R+m)`. -/
theorem anchor_transition (y : ℕ) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let m := padicValNat 2 wz - 1
    wstep^[m] wz * 2 ^ (R + m) = 3 ^ m * ((3 * y + 1) + 2 ^ R) := by
  intro R wz m
  have hRdvd : 2 ^ R ∣ (3 * y + 1) := pow_padicValNat_dvd
  have hVdvd : 2 ^ m ∣ wz :=
    dvd_trans (pow_dvd_pow 2 (Nat.sub_le _ 1)) pow_padicValNat_dvd
  have hwzR : wz * 2 ^ R = (3 * y + 1) + 2 ^ R := by
    show ((3 * y + 1) / 2 ^ R + 1) * 2 ^ R = (3 * y + 1) + 2 ^ R
    rw [Nat.add_mul, Nat.div_mul_cancel hRdvd, one_mul]
  rw [wstep_block m wz hVdvd, ← hwzR]
  obtain ⟨s, hs⟩ := hVdvd
  rw [hs, (by ring : 3 ^ m * (2 ^ m * s) = 2 ^ m * (3 ^ m * s)),
      Nat.mul_div_cancel_left _ (by positivity), pow_add]
  ring

/-- **R-dominance (toward the ratio bound).**  Given the transition in the form
    `w'·2^(R+m) = 3^m·(a + 2^R)` with deep depth `R ≥ 2`, the block growth is largest
    at `R = 2`:  `w'·2^(m+2) ≤ 3^m·(a + 4)`  (equality at `R = 2`). -/
theorem ratio_R_reduce (m a R wp : ℕ) (hR : 2 ≤ R)
    (htrans : wp * 2 ^ (R + m) = 3 ^ m * (a + 2 ^ R)) :
    wp * 2 ^ (m + 2) ≤ 3 ^ m * (a + 4) := by
  obtain ⟨j, rfl⟩ : ∃ j, R = j + 2 := ⟨R - 2, by omega⟩
  refine Nat.le_of_mul_le_mul_right ?_ (by positivity : (0 : ℕ) < 2 ^ j)
  have hexp : wp * 2 ^ (m + 2) * 2 ^ j = 3 ^ m * (a + 2 ^ (j + 2)) := by
    rw [mul_assoc, ← pow_add, (by omega : m + 2 + j = j + 2 + m), htrans]
  have hpow : (2 : ℕ) ^ (j + 2) = 4 * 2 ^ j := by rw [pow_add]; ring
  have hle : a ≤ a * 2 ^ j := Nat.le_mul_of_pos_right a (by positivity)
  calc wp * 2 ^ (m + 2) * 2 ^ j
      = 3 ^ m * (a + 2 ^ (j + 2)) := hexp
    _ = 3 ^ m * (a + 4 * 2 ^ j) := by rw [hpow]
    _ ≤ 3 ^ m * (a * 2 ^ j + 4 * 2 ^ j) := by
          apply Nat.mul_le_mul (le_refl _); omega
    _ = 3 ^ m * (a + 4) * 2 ^ j := by ring

/-- **A-anchors are deep** (admissibility): if `y ≡ 1 (mod 4)` then `R = v₂(3y+1) ≥ 2`. -/
theorem R_ge_two {y : ℕ} (hy : y % 4 = 1) : 2 ≤ padicValNat 2 (3 * y + 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hne : (3 * y + 1) ≠ 0 := by omega
  have hdvd : (2 : ℕ) ^ 2 ∣ (3 * y + 1) := by
    have h4 : (4 : ℕ) ∣ (3 * y + 1) := by omega
    simpa using h4
  exact (padicValNat_dvd_iff_le hne).mp hdvd

/-- **Module 1: ratio is decreasing in the odd part `u`** (cross-multiplied form).
    `w'/w = 3^V·u/(2^(V+1)u-1)` is decreasing in `u`, so bounded by its value at `u_min`.
    Here `A` stands for `2^(V+1)`. -/
theorem ratio_mono (A umin u : ℕ) (hum : 1 ≤ umin) (h : umin ≤ u) :
    u * (A * umin - 1) ≤ umin * (A * u - 1) := by
  have h1 : 1 ≤ A * umin ∨ A = 0 := by
    rcases Nat.eq_zero_or_pos A with hA | hA
    · right; exact hA
    · left; calc 1 ≤ A * 1 := by simpa using hA
        _ ≤ A * umin := Nat.mul_le_mul (le_refl A) hum
  rcases h1 with h1 | hA0
  · have h2 : 1 ≤ A * u := h1.trans (Nat.mul_le_mul (le_refl A) h)
    zify [h1, h2]
    nlinarith [h, hum]
  · subst hA0; simp

/-- **Module 2a: key factorization.**  With `R = v₂(3y+1)`, `wz = z+1`, `V = v₂(wz)`,
    and `u = wz / 2^V` the odd part, `3y+1 + 2^R = 2^(R+V) · u`. -/
theorem block_factor (y : ℕ) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    3 * y + 1 + 2 ^ R = 2 ^ (R + V) * (wz / 2 ^ V) := by
  intro R wz V
  have hRdvd : 2 ^ R ∣ (3 * y + 1) := pow_padicValNat_dvd
  have hVdvd : 2 ^ V ∣ wz := pow_padicValNat_dvd
  have h1 : 3 * y + 1 + 2 ^ R = 2 ^ R * wz := by
    show 3 * y + 1 + 2 ^ R = 2 ^ R * ((3 * y + 1) / 2 ^ R + 1)
    rw [Nat.mul_add, Nat.mul_div_cancel' hRdvd, Nat.mul_one]
  rw [h1, pow_add, Nat.mul_assoc, Nat.mul_div_cancel' hVdvd]

/-- **Module 2b: `w' = 2·3^(V-1)·u`** (R-independent).  Composes the transition
    formula with the factorization and cancels `2^(R+V-1)`. -/
theorem block_w' (y : ℕ)
    (hVpos : 1 ≤ padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1)) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    wstep^[V - 1] wz = 2 * 3 ^ (V - 1) * (wz / 2 ^ V) := by
  intro R wz V
  have hV1 : 1 ≤ V := hVpos
  have htrans := anchor_transition y
  have hfac := block_factor y
  simp only at htrans hfac
  rw [hfac] at htrans
  have hexp : (2 : ℕ) ^ (R + V) = 2 * 2 ^ (R + (V - 1)) := by
    rw [(by omega : R + V = R + (V - 1) + 1), pow_succ]; ring
  have key : 2 * 3 ^ (V - 1) * (wz / 2 ^ V) * 2 ^ (R + (V - 1))
      = 3 ^ (V - 1) * (2 ^ (R + V) * (wz / 2 ^ V)) := by
    rw [hexp]; ring
  rw [← key] at htrans
  exact Nat.eq_of_mul_eq_mul_right (by positivity) htrans

/-- **Module 3a: the `w`-relation.**  `3·(y+1) = 2^(R+V)·u − 2^R + 2`. -/
theorem block_w_rel (y : ℕ) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    3 * (y + 1) = 2 ^ (R + V) * (wz / 2 ^ V) - 2 ^ R + 2 := by
  intro R wz V
  have hRdvd : 2 ^ R ∣ (3 * y + 1) := pow_padicValNat_dvd
  have hVdvd : 2 ^ V ∣ wz := pow_padicValNat_dvd
  have h1 : 3 * y + 1 + 2 ^ R = 2 ^ R * wz := by
    show 3 * y + 1 + 2 ^ R = 2 ^ R * ((3 * y + 1) / 2 ^ R + 1)
    rw [Nat.mul_add, Nat.mul_div_cancel' hRdvd, Nat.mul_one]
  have h2 : 2 ^ R * wz = 2 ^ (R + V) * (wz / 2 ^ V) := by
    rw [pow_add, Nat.mul_assoc, Nat.mul_div_cancel' hVdvd]
  omega

/-- **Core arithmetic inequality** behind the block-ratio bound.  With `A = 2^V ≥ 2`,
    `B = 2^R ≥ 4`, `u ≥ 1`:  `2u(2A-1) ≤ A·B·u − B + 2`.
    (Decomposition: `A·B·u − B + 2 − 2u(2A−1) = (B−4)(A·u−1) + 2(u−1) ≥ 0`.) -/
theorem key_ineq (A B u : ℕ) (hA : 2 ≤ A) (hB : 4 ≤ B) (hu : 1 ≤ u) :
    2 * u * (2 * A - 1) ≤ A * B * u - B + 2 := by
  have h2A : 1 ≤ 2 * A := by omega
  have hAu : 1 ≤ A * u := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hBle : B ≤ A * B * u := by
    calc B = B * 1 := (Nat.mul_one B).symm
      _ ≤ B * (A * u) := Nat.mul_le_mul (le_refl B) hAu
      _ = A * B * u := by ring
  zify [h2A, hBle]
  nlinarith [mul_nonneg (by linarith : (0:ℤ) ≤ (B:ℤ) - 4) (by linarith : (0:ℤ) ≤ (A:ℤ) * u - 1),
    hu, hA, hB, hAu]

/-- **Module 4: general per-block ratio bound.**  Every A-anchor block satisfies
    `w' · (2^(V+1) − 1) ≤ 3^V · (y+1)`, i.e. `w'/w ≤ 3^V/(2^(V+1)−1)`.
    This is exactly `ρ(V)` for odd `V ≥ 3`; a valid (looser) bound for other `V`. -/
theorem block_ratio_general (y : ℕ) (hy : y % 4 = 1)
    (hVpos : 1 ≤ padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1)) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    wstep^[V - 1] wz * (2 ^ (V + 1) - 1) ≤ 3 ^ V * (y + 1) := by
  intro R wz V
  have hV1 : 1 ≤ V := hVpos
  have hR : 2 ≤ R := R_ge_two hy
  have hw' : wstep^[V - 1] wz = 2 * 3 ^ (V - 1) * (wz / 2 ^ V) := block_w' y hVpos
  have hwrel : 3 * (y + 1) = 2 ^ (R + V) * (wz / 2 ^ V) - 2 ^ R + 2 := block_w_rel y
  have hwzpos : 0 < wz := by positivity
  have hu : 1 ≤ wz / 2 ^ V :=
    (Nat.one_le_div_iff (by positivity)).mpr (Nat.le_of_dvd hwzpos pow_padicValNat_dvd)
  have hA : 2 ≤ 2 ^ V := by calc 2 = 2 ^ 1 := rfl
                              _ ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) hV1
  have hB : 4 ≤ 2 ^ R := by calc 4 = 2 ^ 2 := rfl
                              _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hkey := key_ineq (2 ^ V) (2 ^ R) (wz / 2 ^ V) hA hB hu
  have e1 : 2 * 2 ^ V = 2 ^ (V + 1) := by rw [pow_succ]; ring
  have e2 : 2 ^ V * 2 ^ R = 2 ^ (R + V) := by rw [← pow_add]; ring_nf
  rw [e1, e2, ← hwrel] at hkey
  have e3 : 3 ^ (V - 1) * 3 = 3 ^ V := by rw [← pow_succ]; congr 1; omega
  rw [hw']
  calc 2 * 3 ^ (V - 1) * (wz / 2 ^ V) * (2 ^ (V + 1) - 1)
      = 3 ^ (V - 1) * (2 * (wz / 2 ^ V) * (2 ^ (V + 1) - 1)) := by ring
    _ ≤ 3 ^ (V - 1) * (3 * (y + 1)) := Nat.mul_le_mul (le_refl _) hkey
    _ = 3 ^ V * (y + 1) := by rw [← e3]; ring

/-- The odd part `u = wz / 2^V` is odd (since `V = v₂(wz)` exactly). -/
theorem u_odd (y : ℕ) (hwz : 0 < (3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    (wz / 2 ^ V) % 2 = 1 := by
  intro R wz V
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hVdvd : 2 ^ V ∣ wz := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hVdvd
  have hu_eq : wz / 2 ^ V = u := by rw [hu, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hu_eq]
  by_contra hodd
  have h2u : 2 ∣ u := by omega
  obtain ⟨v, rfl⟩ := h2u
  have hdvd2 : 2 ^ (V + 1) ∣ wz := ⟨v, by rw [hu, pow_succ]; ring⟩
  exact pow_succ_padicValNat_not_dvd hwz.ne' hdvd2

/-- **Core arithmetic inequality for the EVEN tight bound.**  `A = 2^V (≥4)`, `B = 2^R (≥4)`,
    `u ≥ 1`, with `u ≥ 5` required exactly when `B = 4` (R=2).
    `2u(10A−1) ≤ 5(A·B·u − B + 2)` — this is `w'/w ≤ 5·3^V/(5·2^(V+1)−1)`. -/
theorem key_ineq_even (A B u : ℕ) (hA : 4 ≤ A) (hB : 4 ≤ B) (hu : 1 ≤ u)
    (hB4 : B = 4 → 5 ≤ u) : 2 * u * (10 * A - 1) ≤ 5 * (A * B * u - B + 2) := by
  have h1 : 1 ≤ 10 * A := by omega
  have hAu : 1 ≤ A * u := by nlinarith
  have h2 : B ≤ A * B * u := by nlinarith [hAu]
  rcases eq_or_lt_of_le hB with hB' | hB'
  · subst hB'
    have hu5 : 5 ≤ u := hB4 rfl
    zify [h1, h2]
    nlinarith [hu5, hA]
  · have hB5 : 5 ≤ B := hB'
    zify [h1, h2]
    nlinarith [hA, hu, hB5,
      mul_nonneg (by linarith : (0:ℤ) ≤ (A:ℤ) - 4)
        (mul_nonneg (by linarith : (0:ℤ) ≤ (u:ℤ)) (by linarith : (0:ℤ) ≤ (B:ℤ) - 4)),
      mul_nonneg (by linarith : (0:ℤ) ≤ (u:ℤ) - 1) (by linarith : (0:ℤ) ≤ 20 * (B:ℤ) - 78)]

/-- `2^(2k) ≡ 1 (mod 3)`. -/
theorem two_pow_two_mul_mod3 (k : ℕ) : 2 ^ (2 * k) % 3 = 1 := by
  induction k with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, pow_add, Nat.mul_mod, ih]; rfl

/-- `2^V ≡ 1 (mod 3)` when `V` is even. -/
theorem two_pow_even_mod3 {V : ℕ} (hV : V % 2 = 0) : 2 ^ V % 3 = 1 := by
  rw [(by omega : V = 2 * (V / 2))]; exact two_pow_two_mul_mod3 _

/-- **Integrality for V even:** at `R = 2`, the odd part satisfies `u ≥ 5`.
    (u odd by `u_odd`; `u ≡ 2 (mod 3)` from `3y+1 = 4s`, `s ≡ 1`, `2^V ≡ 1` (V even).) -/
theorem u_ge_5_of_R2 (y : ℕ) (hy : y % 4 = 1) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    R = 2 → V % 2 = 0 → 0 < wz → 5 ≤ wz / 2 ^ V := by
  intro R wz V hR2 hVeven hwzpos
  have huodd : (wz / 2 ^ V) % 2 = 1 := u_odd y hwzpos
  have hwz3 : wz % 3 = 2 := by
    show ((3 * y + 1) / 2 ^ R + 1) % 3 = 2
    simp only [hR2]; omega
  have h2V3 : 2 ^ V % 3 = 1 := two_pow_even_mod3 hVeven
  obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 2 ^ V ∣ wz)
  have hueq : wz / 2 ^ V = u := by rw [hu, Nat.mul_div_cancel_left _ (by positivity)]
  have hu3 : u % 3 = 2 := by
    have hh : wz % 3 = (2 ^ V * u) % 3 := by rw [hu]
    rw [Nat.mul_mod, h2V3] at hh
    omega
  rw [hueq]; rw [hueq] at huodd; omega

/-- **V even tight ratio bound:** `w'·(5·2^(V+1)−1) ≤ 5·3^V·(y+1)`, i.e. `w'/w ≤ ρ(V)`
    for even `V` (the tight even formula).  Uses `key_ineq_even` + integrality `u_ge_5_of_R2`. -/
theorem block_ratio_even (y : ℕ) (hy : y % 4 = 1)
    (hVpos : 1 ≤ padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1))
    (hVeven : padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1) % 2 = 0) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    wstep^[V - 1] wz * (5 * 2 ^ (V + 1) - 1) ≤ 5 * 3 ^ V * (y + 1) := by
  intro R wz V
  have hV1 : 1 ≤ V := hVpos
  have hVe : V % 2 = 0 := hVeven
  have hR : 2 ≤ R := R_ge_two hy
  have hw' : wstep^[V - 1] wz = 2 * 3 ^ (V - 1) * (wz / 2 ^ V) := block_w' y hVpos
  have hwrel : 3 * (y + 1) = 2 ^ (R + V) * (wz / 2 ^ V) - 2 ^ R + 2 := block_w_rel y
  have hwzpos : 0 < wz := by positivity
  have hu : 1 ≤ wz / 2 ^ V :=
    (Nat.one_le_div_iff (by positivity)).mpr (Nat.le_of_dvd hwzpos pow_padicValNat_dvd)
  have hA : 4 ≤ 2 ^ V := by calc 4 = 2 ^ 2 := rfl
                              _ ≤ 2 ^ V := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hB : 4 ≤ 2 ^ R := by calc 4 = 2 ^ 2 := rfl
                              _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) hR
  have hB4 : (2 : ℕ) ^ R = 4 → 5 ≤ wz / 2 ^ V := by
    intro hh
    have hR2 : R = 2 :=
      Nat.pow_right_injective (by norm_num) (hh.trans (by norm_num : (4 : ℕ) = 2 ^ 2))
    exact u_ge_5_of_R2 y hy hR2 hVe hwzpos
  have hkey := key_ineq_even (2 ^ V) (2 ^ R) (wz / 2 ^ V) hA hB hu hB4
  have e1 : 10 * 2 ^ V = 5 * 2 ^ (V + 1) := by rw [pow_succ]; ring
  have e2 : 2 ^ V * 2 ^ R = 2 ^ (R + V) := by rw [← pow_add]; ring_nf
  rw [e1, e2, ← hwrel] at hkey
  have e3 : 3 ^ (V - 1) * 3 = 3 ^ V := by rw [← pow_succ]; congr 1; omega
  rw [hw']
  calc 2 * 3 ^ (V - 1) * (wz / 2 ^ V) * (5 * 2 ^ (V + 1) - 1)
      = 3 ^ (V - 1) * (2 * (wz / 2 ^ V) * (5 * 2 ^ (V + 1) - 1)) := by ring
    _ ≤ 3 ^ (V - 1) * (5 * (3 * (y + 1))) := Nat.mul_le_mul (le_refl _) hkey
    _ = 5 * 3 ^ V * (y + 1) := by rw [← e3]; ring

/-- **Core arithmetic inequality for V=1** (`ρ(1)=7/9`).  `B = 2^R ∈ {4}∪[8,∞)`,
    `u ≥ 1`, with `u ≥ 7` required exactly at `B = 4` (R=2).
    `54u ≤ 7(2Bu − B + 2)` — this is `w'/w ≤ 7/9`. -/
theorem key_ineq_v1 (B u : ℕ) (hu : 1 ≤ u) (hB8 : B = 4 ∨ 8 ≤ B)
    (hB4 : B = 4 → 7 ≤ u) : 54 * u ≤ 7 * (2 * B * u - B + 2) := by
  rcases hB8 with rfl | hB8'
  · have h7 : 7 ≤ u := hB4 rfl
    have h2 : (4 : ℕ) ≤ 2 * 4 * u := by nlinarith
    zify [h2]; nlinarith [h7]
  · have h2 : B ≤ 2 * B * u := by nlinarith
    zify [h2]
    nlinarith [hu, hB8',
      mul_nonneg (by linarith : (0:ℤ) ≤ (u:ℤ) - 1) (by linarith : (0:ℤ) ≤ 14 * (B:ℤ) - 54)]

/-- **Integrality for V=1:** at `R = 2` with `y > 1`, the odd part satisfies `u ≥ 7`.
    (`u ≡ 1 (mod 3)`, u odd, and `u = 1 ⟺ y = 1` excluded by `y > 1`.) -/
theorem u_ge_7_of_R2 (y : ℕ) (hy : y % 4 = 1) (hy1 : 1 < y) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    R = 2 → V = 1 → 0 < wz → 7 ≤ wz / 2 ^ V := by
  intro R wz V hR2 hV1 hwzpos
  have huodd : (wz / 2 ^ V) % 2 = 1 := u_odd y hwzpos
  have hwz3 : wz % 3 = 2 := by
    show ((3 * y + 1) / 2 ^ R + 1) % 3 = 2
    simp only [hR2]; omega
  have hwz5 : 5 ≤ wz := by
    show 5 ≤ (3 * y + 1) / 2 ^ R + 1
    simp only [hR2]; omega
  have h2V3 : 2 ^ V % 3 = 2 := by simp [hV1]
  obtain ⟨u, hu⟩ := (pow_padicValNat_dvd : 2 ^ V ∣ wz)
  have hueq : wz / 2 ^ V = u := by rw [hu, Nat.mul_div_cancel_left _ (by positivity)]
  have hu3 : u % 3 = 1 := by
    have hh : wz % 3 = (2 ^ V * u) % 3 := by rw [hu]
    rw [Nat.mul_mod, h2V3] at hh; omega
  have h2Vval : (2 : ℕ) ^ V = 2 := by rw [hV1, pow_one]
  have huval : wz = 2 * u := by rw [hu, h2Vval]
  rw [hueq]; rw [hueq] at huodd; omega

/-- **V=1 tight ratio bound:** `w'·9 ≤ 7·(y+1)`, i.e. `w'/w ≤ 7/9 = ρ(1)`. -/
theorem block_ratio_v1 (y : ℕ) (hy : y % 4 = 1) (hy1 : 1 < y)
    (hVpos : 1 ≤ padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1))
    (hV1 : padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1) = 1) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    wstep^[V - 1] wz * 9 ≤ 7 * (y + 1) := by
  intro R wz V
  have hVe : V = 1 := hV1
  have hR : 2 ≤ R := R_ge_two hy
  have hw' : wstep^[V - 1] wz = 2 * 3 ^ (V - 1) * (wz / 2 ^ V) := block_w' y hVpos
  have hwrel : 3 * (y + 1) = 2 ^ (R + V) * (wz / 2 ^ V) - 2 ^ R + 2 := block_w_rel y
  have hwzpos : 0 < wz := by positivity
  have hu : 1 ≤ wz / 2 ^ V :=
    (Nat.one_le_div_iff (by positivity)).mpr (Nat.le_of_dvd hwzpos pow_padicValNat_dvd)
  have hB8 : (2 : ℕ) ^ R = 4 ∨ 8 ≤ 2 ^ R := by
    rcases Nat.lt_or_ge R 3 with h | h
    · left; have hR2 : R = 2 := by omega
      rw [hR2]; norm_num
    · right; calc (8 : ℕ) = 2 ^ 3 := by norm_num
                _ ≤ 2 ^ R := Nat.pow_le_pow_right (by norm_num) h
  have hB4 : (2 : ℕ) ^ R = 4 → 7 ≤ wz / 2 ^ V := by
    intro hh
    have hR2 : R = 2 :=
      Nat.pow_right_injective (by norm_num) (hh.trans (by norm_num : (4 : ℕ) = 2 ^ 2))
    exact u_ge_7_of_R2 y hy hy1 hR2 hVe hwzpos
  have hkey := key_ineq_v1 (2 ^ R) (wz / 2 ^ V) hu hB8 hB4
  have hpow : 2 * 2 ^ R = 2 ^ (R + V) := by rw [hVe, pow_add, pow_one]; ring
  rw [hpow, ← hwrel] at hkey
  have h3 : (3 : ℕ) ^ (V - 1) = 1 := by simp [hVe]
  have hw'val : wstep^[V - 1] wz = 2 * (wz / 2 ^ V) := by rw [hw', h3, mul_one]
  rw [hw'val]; omega

/-- **Lemma 15.1.1 (unified).** The tight per-block ratio bound in canonical
`rhoNum/rhoDen` form, valid for ALL block lengths `V ≥ 1`:
`w' · rhoDen V ≤ rhoNum V · w` with `w = y+1`, `w' = wstep^[V-1] wz`.
Cases on `V` (=1 / even / odd ≥ 3) and dispatches to the three tight bounds. -/
theorem block_ratio (y : ℕ) (hy : y % 4 = 1) (hy1 : 1 < y)
    (hVpos : 1 ≤ padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1)) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    wstep^[V - 1] wz * Collatz.Envelope.rhoDen V ≤ Collatz.Envelope.rhoNum V * (y + 1) := by
  intro R wz V
  have hVp : 1 ≤ V := hVpos
  rcases Nat.lt_or_ge V 2 with hVlt | hVge2
  · -- V = 1
    have hV1 : V = 1 := by omega
    have hrn : Collatz.Envelope.rhoNum V = 7 := by simp [Collatz.Envelope.rhoNum, hV1]
    have hrd : Collatz.Envelope.rhoDen V = 9 := by simp [Collatz.Envelope.rhoDen, hV1]
    rw [hrn, hrd]
    exact block_ratio_v1 y hy hy1 hVpos hV1
  · rcases Nat.even_or_odd V with hVe | hVo
    · -- V even (≥ 2)
      have hVeven : V % 2 = 0 := Nat.even_iff.mp hVe
      have hVne1 : V ≠ 1 := by omega
      have hrn : Collatz.Envelope.rhoNum V = 5 * 3 ^ V := by
        simp [Collatz.Envelope.rhoNum, hVne1, hVeven]
      have hrd : Collatz.Envelope.rhoDen V = 5 * 2 ^ (V + 1) - 1 := by
        simp [Collatz.Envelope.rhoDen, hVne1, hVeven]
      rw [hrn, hrd]
      exact block_ratio_even y hy hVpos hVeven
    · -- V odd (≥ 3)
      have hVodd : V % 2 = 1 := Nat.odd_iff.mp hVo
      have hVne1 : V ≠ 1 := by omega
      have hrn : Collatz.Envelope.rhoNum V = 3 ^ V := by
        simp [Collatz.Envelope.rhoNum, hVne1, hVodd]
      have hrd : Collatz.Envelope.rhoDen V = 2 ^ (V + 1) - 1 := by
        simp [Collatz.Envelope.rhoDen, hVne1, hVodd]
      rw [hrn, hrd]
      exact block_ratio_general y hy hVpos

/-- The odd part `s = (3y+1)/2^R` is odd (`R = v₂(3y+1)` is the *full* 2-adic
valuation, so the quotient carries no further factor of 2). -/
theorem s_odd (y : ℕ) :
    ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1)) % 2 = 1 := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set N := 3 * y + 1 with hN
  set R := padicValNat 2 N with hR
  have hRdvd : 2 ^ R ∣ N := pow_padicValNat_dvd
  obtain ⟨s, hs⟩ := hRdvd
  have hs_eq : N / 2 ^ R = s := by rw [hs, Nat.mul_div_cancel_left _ (by positivity)]
  rw [hs_eq]
  by_contra hodd
  have h2s : 2 ∣ s := by omega
  obtain ⟨v, rfl⟩ := h2s
  have hdvd2 : 2 ^ (R + 1) ∣ N := ⟨v, by rw [hs, pow_succ]; ring⟩
  exact pow_succ_padicValNat_not_dvd (by omega) hdvd2

/-- For an A-anchor block the block length is `≥ 1`: `wz = s + 1` is even because
the odd part `s` is odd. This produces the `hVpos` hypothesis from `y % 4 = 1`. -/
theorem V_ge_one (y : ℕ) :
    1 ≤ padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1) := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hsodd := s_odd y
  have hwzeven : (2 : ℕ) ∣ ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1) := by omega
  have hpos : 0 < (3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1 := by positivity
  exact (padicValNat_dvd_iff_le hpos.ne').mp (by rw [pow_one]; exact hwzeven)

/-- The next anchor weight `w' = wstep^[V-1] wz` satisfies `w' ≡ 2 (mod 4)`:
it equals `2 · (odd)` since `3^(V-1)` and `u = wz/2^V` are both odd.
Hence the next anchor `y' = w' - 1 ≡ 1 (mod 4)` — the block map sends
A-anchors to A-anchors. -/
theorem w'_mod4 (y : ℕ) (_hy : y % 4 = 1)
    (hVpos : 1 ≤ padicValNat 2 ((3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1)) :
    let R := padicValNat 2 (3 * y + 1)
    let wz := (3 * y + 1) / 2 ^ R + 1
    let V := padicValNat 2 wz
    wstep^[V - 1] wz % 4 = 2 := by
  intro R wz V
  have hwzpos : 0 < wz := by positivity
  have hw' : wstep^[V - 1] wz = 2 * 3 ^ (V - 1) * (wz / 2 ^ V) := block_w' y hVpos
  have hu : (wz / 2 ^ V) % 2 = 1 := u_odd y hwzpos
  have h3 : (3 : ℕ) ^ (V - 1) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  have hodd : (3 ^ (V - 1) * (wz / 2 ^ V)) % 2 = 1 := by rw [Nat.mul_mod, h3, hu]
  rw [hw', Nat.mul_assoc]
  omega

end Collatz.M2c

#print axioms Collatz.M2c.block_ratio_general
#print axioms Collatz.M2c.block_ratio_even
#print axioms Collatz.M2c.block_ratio_v1
#print axioms Collatz.M2c.block_ratio
#print axioms Collatz.M2c.s_odd
#print axioms Collatz.M2c.V_ge_one
#print axioms Collatz.M2c.w'_mod4
