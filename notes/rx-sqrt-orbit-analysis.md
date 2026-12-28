# rx_sqrt_spec value-level orbit analysis (2026-12-28)

Goal: discharge `rxSqrtSpec_fips_hi_bounds_of_iter_low` unconditionally by
proving `2^58 <= rxSqrtIter 8 (rxShr12 a.normalize) rxSqrtInit` for every
normalized `Rx` with `6328 <= hi <= 16822` and arbitrary 64 fractional bits.

## Real (unrounded) Newton map

`rx_sqrt_spec` runs `x <- x*(3 - B*x^2)/2` with `B = a/2^12` and
`x0 = (0.64)*2^64` in Q64. Let `e = 1 - B*x^2`. Substituting
`B*(x*(3 - B*x^2)/2)^2 = B*x^2*(3 - B*x^2)^2/4` gives the exact
deviation-squaring identity

    e' = e^2 * (3 + e) / 4.

For `|e0| < 0.7` (true since `B in [1.5, 4.1)` and `x0 = 0.64`),
`|e|` shrinks rapidly: 0.7 -> 0.45 -> 0.18 -> 0.025 -> ... so after
8 iterations the real deviation is below 1e-30 and `xf/2^64` is in
`(0.49, 0.82)`, far above `2^58/2^64 = 2^-6 = 0.015625`.

## Empirical observations on the integer map (Python model of sign_rx.c)

- After 1,2,3 iterations for random `b` in signed `[2^64, 5*2^64)`:
  - k=1: xf in [5.6205e18, 1.5290e19]
  - k=2: xf in [7.1267e18, 1.7683e19]
  - k=3: xf in [8.0306e18, 1.8399e19]
- `rxSqrtStep` IS empirically non-increasing in signed `b` (0/5000
  violations at xf=init).
- `rxSqrtStep` is NOT monotone in `xf`: the map is unimodal on
  `[5e18, 2e19)` (~50% pairwise violations both directions). No tested
  interval `[L,U]` is closed under `rxSqrtStep` (14k-20k/200k violations),
  and `xf >= 2^58` does not imply `step >= 2^58` (1765/500k violations for
  xf in [2^62,2^64)). Only the actual Newton orbit stays high.

## Consequence

Endpoint sampling plus monotonicity in `xf` cannot discharge the lower
invariant. A value-level proof must control the rounding error in the
integer Newton map relative to the exact identity `e' = e^2(3+e)/4`,
tracking the orbit rather than an arbitrary interval. The algebraic core
`(1-u)*(1-u)*(4-u) = 4 - u*(3-u)*(3-u)` is now formally proved in
`FixedPoint/RxSqrtModel.lean` as `newton_dev_sq_int`; the rounding-error
propagation through `rxMulUfrac`/`rxMulUfracUfrac`/`rxHalf` plus the orbit
invariant remain open.

## Coarse invariant that avoids tight convergence (2026-12-28, later)

Instead of tracking tight convergence to `1/sqrt(B)`, track

    E = B * (xf / 2^64)^2.

For the exact map `x' = x(3 - B x^2)/2`, `E' = E(3 - E)^2 / 4`.
On `E in [0.3, 2.2]` this maps into `[0.3, 2.2]` (min at E=2.2 is
2.2*0.8^2/4 = 0.352; max at E=1 is 1). Initial `E0 = B*0.64^2` is in
`[0.4096, 2.048]` for `B in [1, 5)`. Since `E >= 0.3` and `B < 5`,
`xf / 2^64 >= sqrt(0.3/5) ~= 0.245`, which is far above
`2^58/2^64 = 0.015625`.

Python checks over the *integer* map (20k random `b`, 8 iterations; 181k
random `(B, xf)` pairs with `E in [0.3,2.2]`): 0 violations; observed
`E' in [0.352, 1.0]`. This is a much coarser target for the Lean
rounding-error bound than the tight `|e| < 1e-30` analysis: margins are
~0.05 absolute on the lower edge, so explicit remainder bounds from the
decompositions should suffice without delicate constants.
