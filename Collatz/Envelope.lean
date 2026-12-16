/-
  Collatz/Envelope.lean
  The exact block-growth ratio ρ(V) and the affine upper envelope.

  RIGOROUS partial result ("Part 1"): any divergent orbit has
  liminf V̄_N ≥ V_env ≈ 1.599.  Engine:
      log₂ ρ(V) ≤ d₁ + σ*·(V-1),   d₁=log₂(7/9), σ*=½log₂(81/35).
  (Proved here by decomposition + monotonicity.)

  Encoded Mathlib-free as a denominator-cleared ℕ inequality:
      log₂ρ(V) ≤ d₁+σ*(V-1)  ⇔  ρ(V)² ≤ (7/9)²(81/35)^(V-1)
                              ⇔  num²·81·35^(V-1) ≤ 49·81^(V-1)·den².
  Core Lean 4 only.
-/

namespace Collatz.Envelope

/-- Numerator of the exact maximal block-growth ratio ρ(V) (Lemma 15.1.1, proved). -/
def rhoNum (V : Nat) : Nat := if V = 1 then 7 else if V % 2 = 1 then 3 ^ V else 5 * 3 ^ V

/-- Denominator of ρ(V). -/
def rhoDen (V : Nat) : Nat :=
  if V = 1 then 9 else if V % 2 = 1 then 2 ^ (V + 1) - 1 else 5 * 2 ^ (V + 1) - 1

/-- The affine upper envelope, denominator-cleared to a pure ℕ inequality. -/
abbrev EnvelopeBoundNat (V : Nat) : Prop :=
  rhoNum V ^ 2 * 81 * 35 ^ (V - 1) ≤ 49 * 81 ^ (V - 1) * rhoDen V ^ 2

/-- Boolean checker: the envelope holds for every `V` with `1 ≤ V ≤ N`. -/
def checkEnvelope (N : Nat) : Bool :=
  (List.range (N + 1)).all (fun V => decide (1 ≤ V → EnvelopeBoundNat V))

#eval checkEnvelope 200   -- expected: true

/-- Kernel-verified (`decide +kernel`, no `Lean.ofReduceBool`): the envelope holds for
    all 1 ≤ V ≤ 200 (equality at V=1,3).  An independent finite check; the general
    statement is `affine_envelope` below. -/
theorem envelope_checked_200 : checkEnvelope 200 = true := by decide +kernel

/-! ### M1: closed-form reductions and the multiplicative step lemmas -/

theorem rhoNum_odd (m : Nat) : rhoNum (2 * m + 3) = 3 ^ (2 * m + 3) := by
  unfold rhoNum; rw [if_neg (by omega), if_pos (by omega)]

theorem rhoDen_odd (m : Nat) : rhoDen (2 * m + 3) = 2 ^ (2 * m + 3 + 1) - 1 := by
  unfold rhoDen; rw [if_neg (by omega), if_pos (by omega)]

theorem rhoNum_even (m : Nat) : rhoNum (2 * m + 2) = 5 * 3 ^ (2 * m + 2) := by
  unfold rhoNum; rw [if_neg (by omega), if_neg (by omega)]

theorem rhoDen_even (m : Nat) : rhoDen (2 * m + 2) = 5 * 2 ^ (2 * m + 2 + 1) - 1 := by
  unfold rhoDen; rw [if_neg (by omega), if_neg (by omega)]

/-- The reduced quadratic step (odd chain), via linear `omega` + squaring. -/
theorem quadOdd (t : Nat) : 99225 * (t - 1) ^ 2 ≤ 6561 * (4 * t - 1) ^ 2 := by
  have h : 315 * (t - 1) ≤ 81 * (4 * t - 1) := by omega
  have h2 : (315 * (t - 1)) ^ 2 ≤ (81 * (4 * t - 1)) ^ 2 := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  exact h2

/-- The reduced quadratic step (even chain). -/
theorem quadEven (s : Nat) : 99225 * (5 * s - 1) ^ 2 ≤ 6561 * (20 * s - 1) ^ 2 := by
  have h : 315 * (5 * s - 1) ≤ 81 * (20 * s - 1) := by omega
  have h2 : (315 * (5 * s - 1)) ^ 2 ≤ (81 * (20 * s - 1)) ^ 2 := Nat.pow_le_pow_left h 2
  rw [Nat.mul_pow, Nat.mul_pow] at h2
  exact h2

/-- Odd chain, raw exponential form, by induction (step = ih·99225 + quadOdd). -/
theorem odd_chain_raw (m : Nat) :
    (3 ^ (2 * m + 3)) ^ 2 * 81 * 35 ^ (2 * m + 2)
      ≤ 49 * 81 ^ (2 * m + 2) * (2 ^ (2 * m + 3 + 1) - 1) ^ 2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have eN : ((3 : Nat) ^ (2 * (k + 1) + 3)) ^ 2 = (3 ^ (2 * k + 3)) ^ 2 * 81 := by
      rw [(by omega : 2 * (k + 1) + 3 = (2 * k + 3) + 2), Nat.pow_add, Nat.mul_pow]
    have e35 : (35 : Nat) ^ (2 * (k + 1) + 2) = 35 ^ (2 * k + 2) * 1225 := by
      rw [(by omega : 2 * (k + 1) + 2 = (2 * k + 2) + 2), Nat.pow_add]
    have e81 : (81 : Nat) ^ (2 * (k + 1) + 2) = 81 ^ (2 * k + 2) * 6561 := by
      rw [(by omega : 2 * (k + 1) + 2 = (2 * k + 2) + 2), Nat.pow_add]
    have eD : (2 : Nat) ^ (2 * (k + 1) + 3 + 1) = 4 * 2 ^ (2 * k + 3 + 1) := by
      rw [(by omega : 2 * (k + 1) + 3 + 1 = (2 * k + 3 + 1) + 2), Nat.pow_add, Nat.mul_comm]
    rw [eN, e35, e81, eD]
    calc (3 ^ (2 * k + 3)) ^ 2 * 81 * 81 * (35 ^ (2 * k + 2) * 1225)
        = ((3 ^ (2 * k + 3)) ^ 2 * 81 * 35 ^ (2 * k + 2)) * 99225 := by
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (49 * 81 ^ (2 * k + 2) * (2 ^ (2 * k + 3 + 1) - 1) ^ 2) * 99225 :=
          Nat.mul_le_mul ih (Nat.le_refl _)
      _ = (49 * 81 ^ (2 * k + 2)) * (99225 * (2 ^ (2 * k + 3 + 1) - 1) ^ 2) := by
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (49 * 81 ^ (2 * k + 2)) * (6561 * (4 * 2 ^ (2 * k + 3 + 1) - 1) ^ 2) :=
          Nat.mul_le_mul (Nat.le_refl _) (quadOdd (2 ^ (2 * k + 3 + 1)))
      _ = 49 * (81 ^ (2 * k + 2) * 6561) * (4 * 2 ^ (2 * k + 3 + 1) - 1) ^ 2 := by
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

/-- Even chain, raw exponential form. -/
theorem even_chain_raw (m : Nat) :
    (5 * 3 ^ (2 * m + 2)) ^ 2 * 81 * 35 ^ (2 * m + 1)
      ≤ 49 * 81 ^ (2 * m + 1) * (5 * 2 ^ (2 * m + 2 + 1) - 1) ^ 2 := by
  induction m with
  | zero => decide
  | succ k ih =>
    have eNbase : 5 * (3 : Nat) ^ (2 * (k + 1) + 2) = (5 * 3 ^ (2 * k + 2)) * 9 := by
      rw [(by omega : 2 * (k + 1) + 2 = (2 * k + 2) + 2), Nat.pow_add]
      simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    have eN : (5 * (3 : Nat) ^ (2 * (k + 1) + 2)) ^ 2 = (5 * 3 ^ (2 * k + 2)) ^ 2 * 81 := by
      rw [eNbase, Nat.mul_pow]
    have e35 : (35 : Nat) ^ (2 * (k + 1) + 1) = 35 ^ (2 * k + 1) * 1225 := by
      rw [(by omega : 2 * (k + 1) + 1 = (2 * k + 1) + 2), Nat.pow_add]
    have e81 : (81 : Nat) ^ (2 * (k + 1) + 1) = 81 ^ (2 * k + 1) * 6561 := by
      rw [(by omega : 2 * (k + 1) + 1 = (2 * k + 1) + 2), Nat.pow_add]
    have eD : 5 * (2 : Nat) ^ (2 * (k + 1) + 2 + 1) = 20 * 2 ^ (2 * k + 2 + 1) := by
      rw [(by omega : 2 * (k + 1) + 2 + 1 = (2 * k + 2 + 1) + 2), Nat.pow_add]
      simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
    rw [eN, e35, e81, eD]
    calc (5 * 3 ^ (2 * k + 2)) ^ 2 * 81 * 81 * (35 ^ (2 * k + 1) * 1225)
        = ((5 * 3 ^ (2 * k + 2)) ^ 2 * 81 * 35 ^ (2 * k + 1)) * 99225 := by
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (49 * 81 ^ (2 * k + 1) * (5 * 2 ^ (2 * k + 2 + 1) - 1) ^ 2) * 99225 :=
          Nat.mul_le_mul ih (Nat.le_refl _)
      _ = (49 * 81 ^ (2 * k + 1)) * (99225 * (5 * 2 ^ (2 * k + 2 + 1) - 1) ^ 2) := by
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (49 * 81 ^ (2 * k + 1)) * (6561 * (20 * 2 ^ (2 * k + 2 + 1) - 1) ^ 2) :=
          Nat.mul_le_mul (Nat.le_refl _) (quadEven (2 ^ (2 * k + 2 + 1)))
      _ = 49 * (81 ^ (2 * k + 1) * 6561) * (20 * 2 ^ (2 * k + 2 + 1) - 1) ^ 2 := by
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

/-- Odd chain in `EnvelopeBoundNat` form. -/
theorem odd_chain (m : Nat) : EnvelopeBoundNat (2 * m + 3) := by
  show rhoNum (2 * m + 3) ^ 2 * 81 * 35 ^ (2 * m + 3 - 1)
        ≤ 49 * 81 ^ (2 * m + 3 - 1) * rhoDen (2 * m + 3) ^ 2
  rw [rhoNum_odd, rhoDen_odd]
  exact odd_chain_raw m

/-- Even chain in `EnvelopeBoundNat` form. -/
theorem even_chain (m : Nat) : EnvelopeBoundNat (2 * m + 2) := by
  show rhoNum (2 * m + 2) ^ 2 * 81 * 35 ^ (2 * m + 2 - 1)
        ≤ 49 * 81 ^ (2 * m + 2 - 1) * rhoDen (2 * m + 2) ^ 2
  rw [rhoNum_even, rhoDen_even]
  exact even_chain_raw m

/-- **Affine envelope, all V ≥ 1** (M1 — now proved, no `sorry`). -/
theorem affine_envelope (V : Nat) (hV : 1 ≤ V) : EnvelopeBoundNat V := by
  match V, hV with
  | 1, _ => decide
  | (n + 2), _ =>
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with h | h
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j := ⟨n / 2, by omega⟩
      exact even_chain j
    · obtain ⟨j, rfl⟩ : ∃ j, n = 2 * j + 1 := ⟨n / 2, by omega⟩
      exact odd_chain j

/-- List product / sum (core Lean 4 has no `List.prod`/`List.sum`). -/
def lprod : List Nat → Nat := List.foldr (· * ·) 1
def lsum : List Nat → Nat := List.foldr (· + ·) 0

@[simp] theorem lprod_nil : lprod [] = 1 := rfl
@[simp] theorem lsum_nil : lsum [] = 0 := rfl
@[simp] theorem lprod_cons (a : Nat) (l : List Nat) : lprod (a :: l) = a * lprod l := rfl
@[simp] theorem lsum_cons (a : Nat) (l : List Nat) : lsum (a :: l) = a + lsum l := rfl

/-- **Global product envelope (M2a).**  Composing `affine_envelope` over an arbitrary
    list of block lengths `Vs` (each ≥ 1).  In ρ-terms this is
    `∏ ρ(Vₙ)² ≤ (7/9)^(2N) · (81/35)^E`  with `N = |Vs|`, `E = Σ(Vₙ-1)`:
    the multiplicative form of `Σ log₂ρ(Vₙ) ≤ N·d₁ + σ*·E` — the summation step of
    the Case-I divergence-exclusion argument.  Denominator-cleared, pure ℕ. -/
theorem prod_envelope (Vs : List Nat) (h : ∀ V ∈ Vs, 1 ≤ V) :
    lprod (Vs.map rhoNum) ^ 2 * 9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1))
      ≤ 7 ^ (2 * Vs.length) * 81 ^ lsum (Vs.map (· - 1)) * lprod (Vs.map rhoDen) ^ 2 := by
  revert h
  induction Vs with
  | nil => intro _; simp
  | cons V rest ih =>
    intro h
    have hV : 1 ≤ V := h V (List.mem_cons_self V rest)
    have hrest : ∀ W ∈ rest, 1 ≤ W := fun W hW => h W (List.mem_cons_of_mem V hW)
    have key := Nat.mul_le_mul (affine_envelope V hV) (ih hrest)
    simp only [List.map_cons, List.length_cons, lprod_cons, lsum_cons]
    calc (rhoNum V * lprod (rest.map rhoNum)) ^ 2 * 9 ^ (2 * (rest.length + 1))
            * 35 ^ ((V - 1) + lsum (rest.map (· - 1)))
        = (rhoNum V ^ 2 * 81 * 35 ^ (V - 1))
            * (lprod (rest.map rhoNum) ^ 2 * 9 ^ (2 * rest.length)
                * 35 ^ lsum (rest.map (· - 1))) := by
          rw [(by omega : 2 * (rest.length + 1) = 2 * rest.length + 2), Nat.mul_pow,
            Nat.pow_add, Nat.pow_add]
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]
      _ ≤ (49 * 81 ^ (V - 1) * rhoDen V ^ 2)
            * (7 ^ (2 * rest.length) * 81 ^ lsum (rest.map (· - 1))
                * lprod (rest.map rhoDen) ^ 2) := key
      _ = 7 ^ (2 * (rest.length + 1)) * 81 ^ ((V - 1) + lsum (rest.map (· - 1)))
            * (rhoDen V * lprod (rest.map rhoDen)) ^ 2 := by
          rw [(by omega : 2 * (rest.length + 1) = 2 * rest.length + 2), Nat.mul_pow,
            Nat.pow_add, Nat.pow_add]
          simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]

/-- Positivity of powers (bulletproof, core-only). -/
theorem npow_pos (b n : Nat) (hb : 0 < b) : 0 < b ^ n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ k ih => rw [Nat.pow_succ]; exact Nat.mul_pos ih hb

/-- Each denominator is positive. -/
theorem rhoDen_pos (V : Nat) : 0 < rhoDen V := by
  have h1 : 1 ≤ 2 ^ V := npow_pos 2 V (by omega)
  have hge2 : 2 ≤ 2 ^ (V + 1) := by
    calc 2 = 1 * 2 := by omega
      _ ≤ 2 ^ V * 2 := Nat.mul_le_mul h1 (Nat.le_refl 2)
      _ = 2 ^ (V + 1) := (Nat.pow_succ 2 V).symm
  have hgt : 1 < 2 ^ (V + 1) := Nat.lt_of_lt_of_le (by omega) hge2
  have hgt5 : 1 < 5 * 2 ^ (V + 1) :=
    Nat.lt_of_lt_of_le hgt
      (by calc 2 ^ (V + 1) = 1 * 2 ^ (V + 1) := by omega
            _ ≤ 5 * 2 ^ (V + 1) := Nat.mul_le_mul (by omega) (Nat.le_refl _))
  unfold rhoDen
  split
  · omega
  · split
    · exact Nat.sub_pos_of_lt hgt
    · exact Nat.sub_pos_of_lt hgt5

/-- The product of denominators is positive. -/
theorem lprod_rhoDen_pos (Vs : List Nat) : 0 < lprod (Vs.map rhoDen) := by
  induction Vs with
  | nil => exact Nat.one_pos
  | cons V t ih =>
    simp only [List.map_cons, lprod_cons]
    exact Nat.mul_pos (rhoDen_pos V) ih

/-- **Strict contraction (M2b).**  If the block sequence is "below threshold" in the
    explicit sense `7^(2N)·81^E < 9^(2N)·35^E` (the ℕ form of mean block length
    `V̄ < V_env`, i.e. `∏ρ(Vₙ) < 1`), then the product of the block ratios contracts
    strictly: `∏ rhoNum(Vₙ) < ∏ rhoDen(Vₙ)`.  This is the contraction conclusion of the
    Case-I argument, modulo (i) ρ(V) = block-ratio sup and (ii) the dynamics, which
    remain for M2c. -/
theorem prod_contracts (Vs : List Nat) (h : ∀ V ∈ Vs, 1 ≤ V)
    (hthr : 7 ^ (2 * Vs.length) * 81 ^ lsum (Vs.map (· - 1))
              < 9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1))) :
    lprod (Vs.map rhoNum) < lprod (Vs.map rhoDen) := by
  have hpe := prod_envelope Vs h
  have hPd2 : 0 < lprod (Vs.map rhoDen) ^ 2 := npow_pos _ _ (lprod_rhoDen_pos Vs)
  have step1 :
      7 ^ (2 * Vs.length) * 81 ^ lsum (Vs.map (· - 1)) * lprod (Vs.map rhoDen) ^ 2
        < 9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1)) * lprod (Vs.map rhoDen) ^ 2 :=
    (Nat.mul_lt_mul_right hPd2).mpr hthr
  have hlt :
      lprod (Vs.map rhoNum) ^ 2 * 9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1))
        < 9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1)) * lprod (Vs.map rhoDen) ^ 2 :=
    Nat.lt_of_le_of_lt hpe step1
  rw [show lprod (Vs.map rhoNum) ^ 2 * 9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1))
        = (9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1))) * lprod (Vs.map rhoNum) ^ 2 from by
        simp [Nat.mul_comm, Nat.mul_assoc, Nat.mul_left_comm]] at hlt
  have hsq : lprod (Vs.map rhoNum) ^ 2 < lprod (Vs.map rhoDen) ^ 2 :=
    Nat.lt_of_mul_lt_mul_left hlt
  rcases Nat.lt_or_ge (lprod (Vs.map rhoNum)) (lprod (Vs.map rhoDen)) with hlt' | hge
  · exact hlt'
  · exact absurd (Nat.pow_le_pow_left hge 2) (Nat.not_le.mpr hsq)

end Collatz.Envelope

-- axiom audit
#print axioms Collatz.Envelope.envelope_checked_200
#print axioms Collatz.Envelope.affine_envelope
#print axioms Collatz.Envelope.prod_envelope
#print axioms Collatz.Envelope.prod_contracts
