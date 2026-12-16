# Collatz in Lean 4

**The Collatz conjecture remains open.** Its statement in
[Basic.lean](Collatz/Basic.lean) contains the project's only `sorry`.
The formalization covers Terras's density-one theorem, conditional cycle
bounds, and growth estimates for unbounded odd orbits.

See the [theorem catalogue](RESULTS.md) for assumptions and the
[setup instructions](#setup) to build all modules. The Python checks
are separate from the Lean proofs.

The point of doing this in Lean: **kernel acceptance is strong evidence, not a
guarantee.** A `sorry` is an explicit, flagged gap. A *wrong* argument normally
**does not compile** — which makes the confident-but-false failure mode of
informal attempts much harder. It is not impossible: see *Trusted base* below.

Core modules (`Basic`, `Envelope`, `Dynamics`) use core Lean 4 only. From M2c on,
the project **requires Mathlib** (`rev = "v4.15.0"`, see `lakefile.toml`); fetch
its oleans with `lake exe cache get` to avoid compiling it.

## Trusted base (read this before trusting any "✅")

- **Lean kernel `v4.15.0`** (see `lean-toolchain`) plus the axioms printed by
  `#print axioms` for each theorem. The strongest results depend only on
  `[propext, Quot.sound]`; most Mathlib-based ones also use `Classical.choice`.
- **`native_decide` (`Lean.ofReduceBool`)** is now used **only in `CycleCF`**
  (`no_cycle_below_397573379`, `no_cycle_below_2611084880`; 6 uses). Those two results
  additionally trust the Lean compiler, the bignum (GMP) code and the runtime — there is
  **no kernel check** of that step. `CycleCF` is superseded by the kernel-checked
  `CycleLog.no_cycle_below_72057431991` and no other module imports it.
  `CycleLog`'s rational checks and `Envelope.envelope_checked_200` were converted
  (2026-11-21) to `decide +kernel`, which the kernel evaluates itself (axioms of
  `no_cycle_below_72057431991`: `[propext, Classical.choice, Quot.sound]`).
- **Known kernel bug (lean4#14576, fixed in Lean v4.32.2, 2026-07-28).** Per the
  v4.32.2 release notes, a malicious *metaprogram* that submits a hand-built nested
  inductive declaration to the kernel can make it accept a proof of `False`; the
  ordinary `inductive` command is reported not to reach it. A security advisory
  states all versions up to v4.31.0 are affected, so `v4.15.0` should be assumed
  vulnerable. This development defines **no** metaprograms, `addDecl`, `elab`,
  `macro`, `unsafe` or `implemented_by` (checked by grep, 2026-11-21), so the
  bug is not expected to affect these proofs; a compromised dependency would
  be the only remaining route (Mathlib and its dependencies are pinned upstream
  revisions, not audited here). Upgrading the toolchain to ≥ v4.32.2 would remove
  the concern but requires a Mathlib migration; it has not been done.
- Not independently re-checked by a second kernel/checker (lean4checker, nanoda).

## What is actually verified here

The default `lake build` checks the core modules. The full build below includes
the Mathlib-based results.

- **`Collatz.Envelope.affine_envelope (V) (hV : 1 ≤ V)`** — ✅ *machine-verified for
  ALL V ≥ 1*: the affine growth envelope
  ```
  log₂ ρ(V) ≤ d₁ + σ*·(V-1)   ⇔   ρ(V)² ≤ (7/9)²·(81/35)^(V-1)
  ```
  (denominator-cleared to a pure ℕ inequality
  `rhoNum V² · 81 · 35^(V-1) ≤ 49 · 81^(V-1) · rhoDen V²`).
  This is proved rigorously by
  a parity induction whose hard step reduces to a *linear* inequality (`omega`) plus
  squaring (`Nat.pow_le_pow_left`).  Equality at V=1, V=3 (tangent points).
  **Axiom audit: `affine_envelope` depends only on `[propext, Quot.sound]`** —
  no `sorryAx`, no `Lean.ofReduceBool` (i.e. not even `native_decide`'s compiler
  trust). Maximal-rigor pure-kernel proof.

- **`Collatz.Envelope.envelope_checked_200`** — independent kernel check (`decide +kernel`,
  no axioms) of the same bound for V ≤ 200 (subsumed by `affine_envelope`, kept as a fast sanity gate).

- **`Collatz.BitLength`** (new, 2026-11-21; not imported by `Collatz.lean`, build with
  `lake build Collatz.BitLength`) — exact bit-length drift identity for the shortcut map,
  `bitlen (T^[N] n) + N = bitlen n + oddSteps N n + carryCount N n`, and
  `collatz_iff_bitlength_drop`. **A restatement of the mean-drift reformulation, not new
  progress on the conjecture**; it isolates the "top carry" term (frequency ≈ log₂3 − 1 on
  odd steps). Axioms `[propext, Classical.choice, Quot.sound]`.

## What is `sorry` (honest open gaps)

| Theorem | Status |
|---|---|
| `Collatz.collatz_conjecture` | **OPEN** (the conjecture itself; verified <2.36×10²¹, no proof) |

That is the *only* `sorry` in the project.

## Scope of the M1–M2 result (precise, no overclaim)

Now machine-verified, end to end:

- **M1** `affine_envelope` — the affine envelope `ρ(V)² ≤ (7/9)²·(81/35)^(V-1)`
  for the closed form `rhoNum/rhoDen`, all `V ≥ 1`.
- **M2c** `block_ratio` — that closed form really is a valid per-block bound
  `w'·rhoDen V ≤ rhoNum V·w`, tight for every `V`.
- **M2a/b/d** the summation: `iter_block_bound` telescopes the per-block bounds
  into `w_N·∏rhoDen ≤ ∏rhoNum·w_0`; `caseI_contraction` + `prod_contracts` turn
  a below-threshold block sequence into a strict weight contraction
  `w_N < w_0`; the dynamics bridge (`caseI_orbit`) instantiates this by a real
  Collatz anchor orbit; and `caseI_no_div` concludes that a below-threshold-
  cofinally orbit cannot diverge.

**What this is NOT.** `caseI_no_div` is **conditional** on the cofinal
below-threshold hypothesis (mean block length `V̄_N < V_env ≈ 1.599` infinitely
often). At 600 blocks, none of the 300 sampled orbits fell below the
threshold. This finite experiment leaves the infinite-time question open.
See `Resolution.lean` for the mean-drift equivalence. The Case-II regime (`V̄ ≥ V_env`) and the cycle case
are also not addressed. **This does not prove Collatz** — it is the honest,
verified envelope mathematics, with the open input cleanly isolated as a hypothesis.

## Roadmap

| Phase | Goal | Status |
|---|---|---|
| **M0** | Statement + maps + finite envelope check | ✅ done |
| **M1** | `affine_envelope` for all V, `sorry`-free, pure kernel | ✅ **done** ([propext, Quot.sound]) |
| **M2a** | `prod_envelope`: compose the envelope over a block-length list (summation step) | ✅ **done** ([propext, Quot.sound]) |
| **M2b** | `prod_contracts`: below-threshold ⟹ strict contraction ∏rhoNum < ∏rhoDen | ✅ **done** ([propext, Classical.choice, Quot.sound]) |
| **M2c** | ρ(V) = block-ratio bound, tight for ALL V (Lemma 15.1.1) | ✅ **done** |
| ↳ | v₂, shallow/deep step, telescoping, `anchor_transition` | ✅ |
| ↳ | `block_ratio_general` (odd V≥3), `block_ratio_even` (even V), `block_ratio_v1` (V=1) — all `w'/w ≤ ρ(V)`, tight | ✅ |
| ↳ | uniform odd-part design: `ratio_mono`, `block_factor/w'/w_rel`, `key_ineq(_even/_v1)`, integrality `u_ge_5/7_of_R2` | ✅ |
| **M2d** | Case-I exclusion: telescope block bounds → conditional divergence-exclusion | ✅ **done** ([propext, Classical.choice, Quot.sound]) |
| ↳ | `block_ratio` (unify the 3 tight bounds into `w'·rhoDen V ≤ rhoNum V·w`, all V) | ✅ |
| ↳ | `iter_block_bound` (telescope: `w_N·∏rhoDen ≤ ∏rhoNum·w_0`) — pure kernel `[propext, Quot.sound]` | ✅ |
| ↳ | `caseI_contraction` (below-threshold ⟹ `w_N < w_0`), via `prod_contracts` | ✅ |
| ↳ | dynamics bridge: `wzval/Vbar/anchorNext`, `s_odd`, `V_ge_one`, `w'_mod4`, `anchorNext_mod4`, `orbit_step`, `caseI_orbit` | ✅ |
| ↳ | `caseI_no_div` (below-threshold cofinally ⟹ orbit ¬`Tendsto atTop atTop`) — **conditional on the cofinal block-length hypothesis** (see MD/RS) | ✅ |
| **C (cycle case)** | Diophantine skeleton of the no-nontrivial-cycle half | ✅ **skeleton done** ([propext, Classical.choice, Quot.sound]) |
| ↳ | `only_trivial_1_cycle` (the only length-1 cycle is `x=1`), `cycle_needs_2S_gt_3n` (gateway `2^S>3^n`) | ✅ |
| ↳ | `cycle_eq` (closed form `2^S·x₀ = 3^n·x₀ + cycAcc`), `cycle_diophantine` (`(2^S−3^n)·x₀ = cycAcc`) | ✅ |
| ↳ | full cycle exclusion ⟸ Baker bound on `|S·log2 − n·log3|` (not in Mathlib) | 🧱 open gap |
| ↳ | **CF** (`CycleCF.lean`): measure-free, Baker-free exclusion of every cycle of length `n < 2 611 084 880` (elements `≥ 2⁷¹`), via continued-fraction (semi)convergents of `log₂3` + Steiner bound — `no_cycle_below_2611084880` (**superseded by CL**) | ✅ ([…, `Lean.ofReduceBool`]) |
| ↳ | **CL** (`CycleLog.lean`): same exclusion **without giant powers** — certified rational enclosures of `log 2`, `log 3` + product bound `S·log2 − n·log3 ≤ n/(3M)`: no cycle of length `n < 72 057 431 991` (elements `≥ 2⁷¹`; Farey slope comparison, the full elementary range) — `no_cycle_below_72057431991` | ✅ ([propext, Classical.choice, Quot.sound]; kernel-only since 2026-11-21) |
| **MD** (`MeanDrift.lean`) | mean-drift resolution: odd trajectory reaches 1 ⟺ `6·S_m ≥ 11·m` cofinally; `x→∞` ⟹ `limsup S_m/m ≤ log₂3` (`mean_drift_limsup_of_tendsto`); real trichotomy (reaches 1 / nontrivial cycle / tends to ∞) | ✅ **done** ([propext, Classical.choice, Quot.sound]) |
| **RS** (`Resolution.lean`) | kernel-checked **equivalences** of the conjecture as stated: Collatz ⟺ finite stopping times (`collatz_iff_T_stopping`) ⟺ `11·E_k(n) ≤ 6k` cofinally for every `n` (`collatz_iff_mean_drift`), + almost-all version (`mean_drift_density`); `counterexample_drift_of_floor` (floor `B` ⟹ every counterexample has slope `< log₂(3+1/B)`); guard `not_T_descent` (old one-step-drop reduction was vacuous) | ✅ **done** |
| **Visits** | [OrbitVisits](Collatz/OrbitVisits.lean) proves a uniform visit bound for injective shortcut orbits and convergence of their reciprocal series | ✅ Lean |
| **Logarithmic drift** | [OrbitLog](Collatz/OrbitLog.lean) proves Eₖ ln 3 − k ln 2 → +∞ for positive injective shortcut orbits, with a convergent correction to ln yₖ | ✅ Lean |
| **Odd orbit** | [OddOrbitLog](Collatz/OddOrbitLog.lean) proves the gap m ln 3 − Sₘ ln 2 tends to +∞ exactly on unbounded odd orbits and to −∞ on bounded ones | ✅ Lean |
| **Record growth** | [OddRecords](Collatz/OddRecords.lean) gives an explicit lower bound with coefficient ln 32 / ln 29 for the gap at strict records of unbounded odd orbits | ✅ Lean |
| **KL** | Two integer checks at level 19 give `π_a(x) ≥ x^0.90943595` for fixed positive a coprime to 3 and large x. See [Module KL](RESULTS.md). | Python, outside Lean |
| **M3** | Terras parity theory + **density-1 theorem** (classical, **barrier-free**, complete) | ✅ **done** ([propext, Classical.choice, Quot.sound]) |
| ↳ | `step_two` (`2·T n = 3^{n%2}·n + n%2`), `terras_encoding` (`2^k·T^[k]n = 3^{#odd}·n + C`) | ✅ |
| ↳ | `T_modeq` + `parity_periodic` (first-k parity vector depends only on `n mod 2^k`) | ✅ |
| ↳ | `terrasC_eq` + `parity_inj` (injectivity) ⟹ Terras bijection `ℤ/2^k ≅ {0,1}^k` | ✅ |
| ↳ | `parity_injOn`/`parity_image_card` (equidistribution), `card_oddSteps_eq_choose`: `#{r<2^k : #odd=j} = C(k,j)` (exact binomial) | ✅ |
| ↳ | density-1 engine: `binom_first_moment`, `pascal_sum`, `binom_var` (`Σ(2j−k)²C=k·2^k`), `binom_chebyshev`, `density_concentration` | ✅ |
| ↳ | `contraction`/`terrasC_le`/`drops` (below-threshold ∧ `n≥3^k` ⟹ `T^[k]n<n`), `threshold_pow`, `oddSteps_mod` | ✅ |
| ↳ | `non_contract_bound` (almost every class contracts), `window_drop`/`window_drop_frac` (window form) | ✅ |
| ↳ | **`density_one_limit`**: `∀ε>0 ∃K ∀k≥K`, non-dropping fraction `< ε` — **Terras density-1 theorem, complete** (almost every integer falls below itself) | ✅ **done** |
| **M4** | Point an autonomous prover (AlphaProof-style: LLM/RL proposes, Lean verifies) at open sub-lemmas | experimental |

## Setup

Install [elan](https://github.com/leanprover/elan) and use the pinned Lean
and Mathlib versions. Run these commands to build all modules, including
the ones outside the default import list.

```bash
git clone https://github.com/ksiwon/collatz.git
cd collatz
lake exe cache get
lake build Collatz Collatz.M2d Collatz.CycleApprox Collatz.CycleCF Collatz.CycleLog Collatz.CycleWall Collatz.Density Collatz.DivergenceObstruction Collatz.BitLength Collatz.OddRecords Collatz.ShortBlock
```

### Python checks

The [cycle calculation](CYCLE_REVIEW_2026-12-16.md) and its tests use
only the Python 3.9+ standard library.

```bash
python scripts/test_cycle_refinement.py -v
python scripts/cycle_refinement.py
```

The Krasikov–Lagarias checks require NumPy. See [RESULTS.md](RESULTS.md)
for the level-19 data generation command and integer checks.
The [block-length experiment](scripts/experiments/h1_typicality.py)
uses a fixed seed and the standard library.

## The barrier map (why the full proof is hard)

The full proof is blocked by two well-known walls:
- **Divergence** → measure-theoretic barrier (Tao 2019: "at least as hard as
  Baker's theorem"). Mechanism: the block parameters R_n = v₂(3y_n+1) and
  V_n = v₂(q_n+1) are *independent* 2-adic coordinates — no deterministic coupling.
- **Cycles** → Diophantine barrier (continued fractions / Baker; Hercher 2022:
  m ≥ 92). No elementary 2-adic reformulation is known to succeed.

This scaffold doesn't claim to break those walls. It preserves what is *true and
verifiable*, and provides a machine-checked substrate (modulo the trusted base
above) to build on.
