import Mathlib
import Collatz.Envelope
import Collatz.M2c

/-!
# M2d — Case-I summation / contraction layer

Turns the per-block ratio bound (`Collatz.M2c.block_ratio`, in `rhoNum/rhoDen`
form) into a statement about a whole orbit of anchor blocks.

The orbit is modelled abstractly by two sequences
* `w : ℕ → ℕ` — the anchor weights `wₙ = yₙ + 1`,
* `V : ℕ → ℕ` — the block lengths,
linked by the per-block hypothesis
`w (n+1) * rhoDen (V n) ≤ rhoNum (V n) * w n`   (one `block_ratio` per block).

Two results:
* `iter_block_bound` — telescopes the per-block bounds into the cumulative
  product bound `w_N · ∏ rhoDen ≤ (∏ rhoNum) · w₀`.
* `caseI_contraction` — combines it with `prod_contracts` (M2b): if the first
  `N` blocks are *below the envelope threshold* (mean block length `< V_env`),
  then `w_N < w₀`.  This is the contraction half of the Case-I argument, fully
  in ℕ (no real analysis yet).
-/

namespace Collatz.M2d
open Collatz.Envelope

/-- `lprod` distributes over append (core had only `nil`/`cons`). -/
theorem lprod_append (l m : List ℕ) : lprod (l ++ m) = lprod l * lprod m := by
  induction l with
  | nil => simp [lprod_nil]
  | cons a t ih => simp only [List.cons_append, lprod_cons, ih, Nat.mul_assoc]

/-- **Iterated block bound (telescoping).**  Given per-block ratio bounds
`w (n+1) · rhoDen (V n) ≤ rhoNum (V n) · w n`, the cumulative product bound holds:
`w N · ∏_{n<N} rhoDen (V n) ≤ (∏_{n<N} rhoNum (V n)) · w 0`. -/
theorem iter_block_bound (w V : ℕ → ℕ)
    (hstep : ∀ n, w (n + 1) * rhoDen (V n) ≤ rhoNum (V n) * w n) (N : ℕ) :
    w N * lprod ((List.range N).map (fun n => rhoDen (V n)))
      ≤ lprod ((List.range N).map (fun n => rhoNum (V n))) * w 0 := by
  induction N with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_append, lprod_append, lprod_append]
    simp only [List.map_cons, List.map_nil, lprod_cons, lprod_nil, Nat.mul_one]
    set Dk := lprod ((List.range k).map (fun n => rhoDen (V n))) with hDk
    set Nk := lprod ((List.range k).map (fun n => rhoNum (V n))) with hNk
    calc w (k + 1) * (Dk * rhoDen (V k))
        = (w (k + 1) * rhoDen (V k)) * Dk := by ring
      _ ≤ (rhoNum (V k) * w k) * Dk := mul_le_mul_right' (hstep k) Dk
      _ = rhoNum (V k) * (w k * Dk) := by ring
      _ ≤ rhoNum (V k) * (Nk * w 0) := mul_le_mul_left' ih (rhoNum (V k))
      _ = (Nk * rhoNum (V k)) * w 0 := by ring

/-- **Case-I contraction (ℕ form).**  If the first `N` block lengths are below the
affine-envelope threshold (`7^(2N)·81^E < 9^(2N)·35^E`, the ℕ form of mean block
length `V̄_N < V_env`), then the anchor weight strictly contracts: `w N < w 0`.

Combines `iter_block_bound` (telescoped per-block bounds) with `prod_contracts`
(the below-threshold ⟹ `∏rhoNum < ∏rhoDen` strict contraction from M2b). -/
theorem caseI_contraction (w V : ℕ → ℕ) (hw0 : 0 < w 0)
    (hV : ∀ n, 1 ≤ V n)
    (hstep : ∀ n, w (n + 1) * rhoDen (V n) ≤ rhoNum (V n) * w n)
    (N : ℕ)
    (hthr : 7 ^ (2 * N) * 81 ^ lsum ((List.range N).map (fun n => V n - 1))
              < 9 ^ (2 * N) * 35 ^ lsum ((List.range N).map (fun n => V n - 1))) :
    w N < w 0 := by
  set Vs := (List.range N).map V with hVs
  have hlen : Vs.length = N := by rw [hVs, List.length_map, List.length_range]
  have hmem : ∀ U ∈ Vs, 1 ≤ U := by
    intro U hU
    rw [hVs, List.mem_map] at hU
    obtain ⟨n, _, rfl⟩ := hU
    exact hV n
  have hsub : Vs.map (· - 1) = (List.range N).map (fun n => V n - 1) := by
    simp [hVs, List.map_map, Function.comp]
  have hnum : Vs.map rhoNum = (List.range N).map (fun n => rhoNum (V n)) := by
    simp [hVs, List.map_map, Function.comp]
  have hden : Vs.map rhoDen = (List.range N).map (fun n => rhoDen (V n)) := by
    simp [hVs, List.map_map, Function.comp]
  have hthr' : 7 ^ (2 * Vs.length) * 81 ^ lsum (Vs.map (· - 1))
                < 9 ^ (2 * Vs.length) * 35 ^ lsum (Vs.map (· - 1)) := by
    rw [hlen, hsub]; exact hthr
  have hcon : lprod (Vs.map rhoNum) < lprod (Vs.map rhoDen) :=
    prod_contracts Vs hmem hthr'
  have hib := iter_block_bound w V hstep N
  rw [← hnum, ← hden] at hib
  have h1 : lprod (Vs.map rhoNum) * w 0 < lprod (Vs.map rhoDen) * w 0 :=
    mul_lt_mul_of_pos_right hcon hw0
  have h2 : w N * lprod (Vs.map rhoDen) < lprod (Vs.map rhoDen) * w 0 :=
    lt_of_le_of_lt hib h1
  rw [Nat.mul_comm (lprod (Vs.map rhoDen)) (w 0)] at h2
  by_contra hc
  push_neg at hc
  exact absurd (mul_le_mul_right' hc (lprod (Vs.map rhoDen))) (Nat.not_le.mpr h2)

/-! ## The Collatz anchor-block map (dynamics bridge)

Instantiates the abstract `caseI_contraction` by a real Collatz anchor orbit.
An A-anchor `y` (with `y % 4 = 1`) determines:
* `wzval y` — the post-deep odd-ish value `wz = (3y+1)/2^R + 1`,
* `Vbar  y` — the block length `V = v₂(wz)`,
* `anchorNext y` — the next A-anchor `y' = wstep^[V-1] wz - 1`.
-/

/-- Post-deep value `wz = (3y+1)/2^R + 1`, `R = v₂(3y+1)`. -/
def wzval (y : ℕ) : ℕ := (3 * y + 1) / 2 ^ padicValNat 2 (3 * y + 1) + 1

/-- Block length `V = v₂(wz)`. -/
def Vbar (y : ℕ) : ℕ := padicValNat 2 (wzval y)

/-- The next A-anchor after `y`: `y' = wstep^[V-1] wz - 1`. -/
def anchorNext (y : ℕ) : ℕ := Collatz.M2c.wstep^[Vbar y - 1] (wzval y) - 1

/-- The block map sends A-anchors to A-anchors (`w' ≡ 2 mod 4 ⟹ y' ≡ 1 mod 4`). -/
theorem anchorNext_mod4 (y : ℕ) (hy : y % 4 = 1) : anchorNext y % 4 = 1 := by
  have hw : Collatz.M2c.wstep^[Vbar y - 1] (wzval y) % 4 = 2 :=
    Collatz.M2c.w'_mod4 y hy (Collatz.M2c.V_ge_one y)
  unfold anchorNext
  omega

/-- Every iterate of the anchor orbit is an A-anchor (`y_n ≡ 1 mod 4`). -/
theorem orbit_anchor (Y : ℕ → ℕ) (h0 : Y 0 % 4 = 1)
    (hrec : ∀ n, Y (n + 1) = anchorNext (Y n)) : ∀ n, Y n % 4 = 1 := by
  intro n
  induction n with
  | zero => exact h0
  | succ k ih => rw [hrec k]; exact anchorNext_mod4 (Y k) ih

/-- **Per-step ratio bound for the block map.**  For an A-anchor `y > 1`, the next
anchor weight `w' = y'+1 = anchorNext y + 1` satisfies the tight ratio bound
`w' · rhoDen V ≤ rhoNum V · (y+1)` — this is `block_ratio` re-expressed via the
explicit block map. -/
theorem orbit_step (y : ℕ) (hy : y % 4 = 1) (hy1 : 1 < y) :
    (anchorNext y + 1) * rhoDen (Vbar y) ≤ rhoNum (Vbar y) * (y + 1) := by
  have hbr := Collatz.M2c.block_ratio y hy hy1 (Collatz.M2c.V_ge_one y)
  have hw : Collatz.M2c.wstep^[Vbar y - 1] (wzval y) % 4 = 2 :=
    Collatz.M2c.w'_mod4 y hy (Collatz.M2c.V_ge_one y)
  have heq : anchorNext y + 1 = Collatz.M2c.wstep^[Vbar y - 1] (wzval y) := by
    unfold anchorNext; omega
  rw [heq]
  exact hbr

/-- **Case-I contraction for an actual Collatz anchor orbit.**  If `Y` is an orbit
of the anchor-block map (`Y 0 ≡ 1 mod 4`, `Y (n+1) = anchorNext (Y n)`) that stays
`> 1`, and the first `N` block lengths are below the affine-envelope threshold,
then the anchor weight strictly contracts: `Y N + 1 < Y 0 + 1`. -/
theorem caseI_orbit (Y : ℕ → ℕ) (h0 : Y 0 % 4 = 1)
    (hrec : ∀ n, Y (n + 1) = anchorNext (Y n))
    (hgt : ∀ n, 1 < Y n)
    (N : ℕ)
    (hthr : 7 ^ (2 * N) * 81 ^ lsum ((List.range N).map (fun n => Vbar (Y n) - 1))
              < 9 ^ (2 * N) * 35 ^ lsum ((List.range N).map (fun n => Vbar (Y n) - 1))) :
    Y N + 1 < Y 0 + 1 := by
  have hanchor := orbit_anchor Y h0 hrec
  refine caseI_contraction (fun n => Y n + 1) (fun n => Vbar (Y n)) ?_ ?_ ?_ N ?_
  · positivity
  · intro n; exact Collatz.M2c.V_ge_one (Y n)
  · intro n
    show (Y (n + 1) + 1) * rhoDen (Vbar (Y n)) ≤ rhoNum (Vbar (Y n)) * (Y n + 1)
    rw [hrec n]
    exact orbit_step (Y n) (hanchor n) (hgt n)
  · exact hthr

/-- **Case-I divergence exclusion (conditional).**  If an anchor orbit `Y` (staying
`> 1`) is *below the affine-envelope threshold for cofinally many `N`* — i.e. the
mean block length `V̄_N` dips below `V_env ≈ 1.599` infinitely often — then `Y`
does **not** tend to `∞`.

Proof: divergence would force `Y N ≥ Y 0 + 1` for all large `N`; but
`caseI_orbit` gives `Y N < Y 0` at each below-threshold `N`, of which there are
arbitrarily large ones — contradiction.

⚠️ This is **conditional** on the cofinal below-threshold hypothesis `hinf`.
Discharging `hinf` unconditionally is exactly the *measure-theoretic barrier*
(Tao 2019: the block coordinates `R_n ⊥ V_n` are 2-adically independent, so
`V̄_N < V_env` cannot be forced). This theorem isolates the genuine envelope
mathematics from that open input. -/
theorem caseI_no_div (Y : ℕ → ℕ) (h0 : Y 0 % 4 = 1)
    (hrec : ∀ n, Y (n + 1) = anchorNext (Y n))
    (hgt : ∀ n, 1 < Y n)
    (hinf : ∀ K, ∃ N ≥ K,
        7 ^ (2 * N) * 81 ^ lsum ((List.range N).map (fun n => Vbar (Y n) - 1))
          < 9 ^ (2 * N) * 35 ^ lsum ((List.range N).map (fun n => Vbar (Y n) - 1))) :
    ¬ Filter.Tendsto Y Filter.atTop Filter.atTop := by
  intro hdiv
  rw [Filter.tendsto_atTop_atTop] at hdiv
  obtain ⟨K, hK⟩ := hdiv (Y 0 + 1)
  obtain ⟨N, hNK, hthr⟩ := hinf K
  have hcon : Y N + 1 < Y 0 + 1 := caseI_orbit Y h0 hrec hgt N hthr
  have hge : Y 0 + 1 ≤ Y N := hK N hNK
  omega

/-- **Case-I dichotomy (the recognizable form).**  A divergent Collatz anchor orbit
(staying `> 1`) eventually stays *at or above* the affine-envelope threshold: there
is a `K` past which no prefix is below threshold (mean block length `V̄_N ≥ V_env`).
This is the contrapositive of `caseI_no_div` — the genuine Case-I conclusion of the
manuscript, now machine-verified. -/
theorem caseI_dichotomy (Y : ℕ → ℕ) (h0 : Y 0 % 4 = 1)
    (hrec : ∀ n, Y (n + 1) = anchorNext (Y n))
    (hgt : ∀ n, 1 < Y n)
    (hdiv : Filter.Tendsto Y Filter.atTop Filter.atTop) :
    ∃ K, ∀ N ≥ K, 9 ^ (2 * N) * 35 ^ lsum ((List.range N).map (fun n => Vbar (Y n) - 1))
          ≤ 7 ^ (2 * N) * 81 ^ lsum ((List.range N).map (fun n => Vbar (Y n) - 1)) := by
  by_contra hc
  push_neg at hc
  exact caseI_no_div Y h0 hrec hgt hc hdiv

end Collatz.M2d

#print axioms Collatz.M2d.iter_block_bound
#print axioms Collatz.M2d.caseI_contraction
#print axioms Collatz.M2d.anchorNext_mod4
#print axioms Collatz.M2d.orbit_step
#print axioms Collatz.M2d.caseI_orbit
#print axioms Collatz.M2d.caseI_no_div
#print axioms Collatz.M2d.caseI_dichotomy
