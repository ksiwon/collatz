# M2c design: the block-ratio bound `w'/w ≤ ρ(V)` (Lemma 15.1.1)

The naive route (per-V 2-adic residue analysis of which `y` give block length `V`)
is unbounded. We avoid it with a **uniform odd-part parameterization**.

## Key identity (R-independent)

For an A-anchor block (`y ≡ 1 mod 4`, depth `R = v₂(3y+1) ≥ 2`, length `V = v₂(z+1)`):
write `3y+1 = 2^R · s` (s odd), and `s+1 = 2^V · u` (u odd, since `V = v₂(s+1)`).
Then the transition `anchor_transition` gives, after simplification,

    w' = 2 · 3^(V-1) · u          (independent of R!)
    3w = 2^(R+V) · u − 2^R + 2

so the block ratio is

    w'/w = 3^V · u / (2^(R+V-1)·u − 2^(R-1) + 1).

## R = 2 is the worst case

The denominator is increasing in `R` (for `R ≥ 2`), so the ratio is largest at `R=2`
(this is the content of `ratio_R_reduce`, already proved). At `R = 2`:

    w'/w = 3^V · u / (2^(V+1)·u − 1).

## Monotone in `u` ⟹ maximum at `u_min`

`u ↦ 3^V u/(2^(V+1)u−1)` is **decreasing in u** (cross-multiplied: the bound
`w'/w ≤ ρ(V)` is equivalent to `u ≥ u_min`). Core lemma `ratio_mono`.

## `u_min` from integrality + non-triviality

`w = (2^(R+V)u − 2^R + 2)/3` must be a positive integer with `y = w−1 > 1`.
The `mod 3` condition + `y > 1` pin the minimal odd `u`:

| V            | u_min | ρ(V) = 3^V·u_min/(2^(V+1)·u_min − 1) | rhoNum/rhoDen |
|--------------|-------|--------------------------------------|---------------|
| odd ≥ 3      | 1     | 3^V/(2^(V+1)−1)                      | 3^V / (2^(V+1)−1) |
| even ≥ 2     | 5     | 5·3^V/(5·2^(V+1)−1)                  | 5·3^V / (5·2^(V+1)−1) |
| 1 (special)  | 7     | 21/27 = 7/9                          | 7 / 9 |

These match `rhoNum/rhoDen` exactly (V=1 in reduced form).

## Proof modules (in order)

1. `ratio_mono`            — decreasing-in-u (cross form).            [arith; zify+nlinarith]   ← START
2. `block_uparam`         — extract `s, u`; prove `w' = 2·3^(V-1)·u`, `3w = 2^(R+V)u − 2^R + 2`. [padicValNat]
3. `u_min_of_block`        — `u ≥ u_min(V)` from integrality + `y > 1`. [3 cases: V odd≥3 / even / =1]
4. `ratio_le_rho`          — combine 1–3 (+ `ratio_R_reduce`, `R_ge_two`): `w'·rhoDen V ≤ rhoNum V · w`.
5. `caseI_exclusion`       — sum over blocks (`prod_envelope`/`prod_contracts`) ⟹ liminf bound. [later, M2d]

Each module is bounded and uniform; no per-V residue enumeration.
