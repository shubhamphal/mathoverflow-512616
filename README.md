# mathoverflow-512616

Lean 4 / Mathlib formalization resolving MathOverflow question 512616 posed by
user672587 (*Does this gamma-ratio moment inequality hold?*,
[mathoverflow.net/questions/512616](https://mathoverflow.net/questions/512616),
June 25, 2026).

## Main results

For `0 < alpha < 1`, integer `k >= 1`, positive Borel measure

```text
d nu_alpha(a) = 2 * (2 * a)^(-1 - alpha) * Gamma(2 * a + 1)
                  / (2^(2 * a) * Gamma(a) * Gamma(a + 2)) da
```

on `(0, inf)`, and sign-changing rational product
`q_k(a) = prod_{j=1}^{k-1} (a - j) / (a + j + 1)` (`q_1(a) = 1`), let
`M_k(alpha) = int_0^inf q_k(a) d nu_alpha(a)`. The module
`Mathoverflow512616.lean` proves:

1. **Absolute integrability, spectral Laplace representation, and odd moments**
   (`gammaWeight_eq_legendre`, `integrableOn_gammaMoment`,
   `spectral_laplace_representation`, `odd_gammaMoment_pos`): every
   `M_k(alpha)` converges absolutely and satisfies
   `(-1)^k M_k(alpha) = -(2^(1 - alpha) Gamma(1 - alpha) / (pi alpha)) * int_0^inf exp(-2 k u) (H^+_alpha(u) + (-1)^(k - 1) H^-_alpha(u)) du`
   with positive kernels `H^+_alpha(u) = R(u)^alpha sin(alpha theta(u))` and
   `H^-_alpha(u) = sin(pi alpha) (2 log(cosh u))^alpha`, where
   `R(u) = sqrt(4 log^2(sinh u) + pi^2)` and
   `theta(u) = pi / 2 + arctan(2 log(sinh u) / pi)`. Every odd moment
   `M_{2n+1}(alpha)` is strictly positive and strictly decreasing in `n`.
2. **Spectral single-crossing dichotomy and Laplace sign propagation**
   (`evenSpectralDiff_pos_of_half_le`, `evenSpectralDiff_unique_crossing`,
   `evenSpectralLaplace_propagation`): the even-mode kernel
   `D_alpha = H^+_alpha - H^-_alpha` is strictly positive on `(0, inf)` when
   `1 / 2 <= alpha < 1`, and has a unique zero `u_*(alpha) > 0` (positive on
   `(0, u_*(alpha))`, negative on `(u_*(alpha), inf)`) when
   `0 < alpha < 1 / 2`, forcing
   `exp(-(mu - lam) u_*(alpha)) J_alpha(lam) < J_alpha(mu)` for
   `0 < lam < mu` and a unique zero `lam_*(alpha) > 0` of the Laplace
   transform `J_alpha`.
3. **Even-mode hierarchy and affirmative resolution of MathOverflow 512616**
   (`even_gammaMoment_hierarchy`, `mathoverflow_512616`,
   `mathoverflow_512616_strict`): for all `0 < alpha < 1` and `1 <= n < m`,
   `M_{2n}(alpha) <= 0` implies `M_{2m}(alpha) < 0`; in particular,
   `M_2(alpha) <= 0` implies `(-1)^k M_k(alpha) <= 0` for all `k >= 1`, with
   strict inequality `(-1)^k M_k(alpha) < 0` for all `k != 2`.
4. **Even-mode thresholds, rational enclosures, and pairwise implications**
   (`even_mode_unique_threshold`, `evenThreshold_strictAnti`,
   `evenThreshold_two_four_bounds`, `signed_moment_implication_iff`,
   `unique_governing_index`): each `M_{2n}` (`n >= 1`) has a unique sign-change
   threshold `alpha_{2n}` in `(0, 1 / 2)`, strictly decreasing in `n` with
   `alpha_4 < 1 / 4 < alpha_2 < 7 / 25`; across `k_0, k >= 1`, the implication
   `(-1)^(k_0) M_{k_0}(alpha) <= 0 -> (-1)^k M_k(alpha) <= 0` holds for all
   `alpha` in `(0, 1)` iff `k` is odd or (`k_0` is even and `k_0 <= k`), so
   `k_0 = 2` is the unique universal governing index.
5. **Double-logarithmic threshold and large-`k` moment asymptotics**
   (`evenThreshold_tendsto_double_log`, `signed_gammaMoment_asymptotic`):
   `2 log(2 n) alpha_{2n} / log(log(2 n)) -> 1` as `n -> inf`, and for fixed
   `0 < alpha < 1`,
   `k (log k)^(1 - alpha) (-1)^k M_k(alpha) -> -Gamma(1 - alpha) / 2` as
   `k -> inf`.

## Repository layout

- `Mathoverflow512616.lean` - self-contained definitions and proofs in namespace
  `Mathoverflow512616` (no `sorry`, standard Lean axioms only).
- `Challenge.lean` and `Solution.lean` - statement/solution pair with
  `comparator.json` for kernel-level verification via `comparator`.
- `paper/mathoverflow_512616.tex` and `paper/mathoverflow_512616.pdf` -
  mathematical exposition.
- `formalization.yaml` - Palomar metadata (`v0.4`).

## Building

Requires Lean `v4.35.0-rc2` (specified in `lean-toolchain`) and Lake:

```sh
lake exe cache get
lake build
python3 scripts/check-lean-sources.py
ruby scripts/validate-formalization.rb formalization.yaml
```

## License

Apache-2.0 (see `LICENSE`).
