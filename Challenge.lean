module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Mathoverflow512616

open Real

/-- The positive weight density
`w_α(a) = 2 * (2 * a) ^ (-1 - α) * Γ(2 * a + 1) / (2 ^ (2 * a) * Γ(a) * Γ(a + 2))`
defining `dν_α(a) = w_α(a) da` on `(0, ∞)` for `0 < α < 1`. -/
noncomputable def gammaWeight (α a : ℝ) : ℝ :=
  2 * (2 * a) ^ (-1 - α) * Gamma (2 * a + 1) / (2 ^ (2 * a) * Gamma a * Gamma (a + 2))

/-- The positive Borel measure `ν_α` on `(0, ∞)` with density `gammaWeight α`. -/
noncomputable def gammaMeasure (α : ℝ) : Measure ℝ :=
  (volume.restrict (Ioi (0 : ℝ))).withDensity (fun a => ENNReal.ofReal (gammaWeight α a))

/-- The sign-changing rational product `q_k(a) = ∏_{j=1}^{k-1} (a - j) / (a + j + 1)`
for `k ≥ 1`, with `q_1(a) = 1`. -/
noncomputable def momentPoly (k : ℕ) (a : ℝ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 k, (a - (j : ℝ)) / (a + (j : ℝ) + 1)

/-- The `k`-th gamma-ratio moment `M_k(α) = ∫_{a ∈ (0, ∞)} q_k(a) dν_α(a)`. -/
noncomputable def gammaMoment (α : ℝ) (k : ℕ) : ℝ :=
  ∫ a in Ioi (0 : ℝ), momentPoly k a * gammaWeight α a

/-- Spectral modulus `R(u) = √(4 log²(sinh u) + π²)` for `u > 0`. -/
noncomputable def spectralRadius (u : ℝ) : ℝ :=
  sqrt (4 * log (sinh u) ^ 2 + π ^ 2)

/-- Spectral argument `θ(u) = π / 2 + arctan(2 log(sinh u) / π) ∈ (0, π)` for `u > 0`. -/
noncomputable def spectralAngle (u : ℝ) : ℝ :=
  π / 2 + arctan (2 * log (sinh u) / π)

/-- Upper-cut spectral kernel `H^+_α(u) = R(u)^α sin(α θ(u))` on `(0, ∞)`. -/
noncomputable def upperSpectralKernel (α u : ℝ) : ℝ :=
  spectralRadius u ^ α * sin (α * spectralAngle u)

/-- Lower-cut spectral kernel `H^-_α(u) = sin(π α) (2 log(cosh u))^α` on `(0, ∞)`. -/
noncomputable def lowerSpectralKernel (α u : ℝ) : ℝ :=
  sin (π * α) * (2 * log (cosh u)) ^ α

/-- Even-mode spectral difference kernel `D_α(u) = H^+_α(u) - H^-_α(u)` on `(0, ∞)`. -/
noncomputable def evenSpectralDiff (α u : ℝ) : ℝ :=
  upperSpectralKernel α u - lowerSpectralKernel α u

/-- Continuous even-mode Laplace transform `J_α(λ) = ∫_{u > 0} e^{-λ u} D_α(u) du`. -/
noncomputable def evenSpectralLaplace (α lam : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), exp (-(lam * u)) * evenSpectralDiff α u

/-- The unique sign-change threshold `α_{2n} ∈ (0, 1 / 2)` of the `n`-th even moment
`M_{2n}(α)` (`n ≥ 1`). -/
noncomputable def evenThreshold (n : ℕ) : ℝ :=
  sInf {α : ℝ | 0 < α ∧ α < 1 ∧ gammaMoment α (2 * n) ≤ 0}

/-- Legendre duplication identity and strict positivity for the weight `gammaWeight α a`. -/
theorem gammaWeight_eq_legendre (α : ℝ) {a : ℝ} (ha : 0 < a) :
    gammaWeight α a = 2 ^ (-α) / sqrt π * a ^ (-α) *
        (Gamma (a + 1 / 2) / Gamma (a + 2)) ∧ 0 < gammaWeight α a := by
  sorry

/-- Absolute integrability of `q_k(a) w_α(a)` on `(0, ∞)` and measure-integral representation
of `M_k(α)` for all `0 < α < 1` and `k ≥ 1`. -/
theorem integrableOn_gammaMoment {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun a : ℝ => momentPoly k a * gammaWeight α a) (Ioi 0) ∧
      gammaMoment α k = ∫ a, momentPoly k a ∂gammaMeasure α := by
  sorry

theorem spectral_laplace_representation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun u : ℝ => exp (-(2 * (k : ℝ) * u)) * upperSpectralKernel α u) (Ioi 0) ∧
      IntegrableOn (fun u : ℝ => exp (-(2 * (k : ℝ) * u)) * lowerSpectralKernel α u) (Ioi 0) ∧
      (-1 : ℝ) ^ k * gammaMoment α k = -(2 ^ (1 - α) * Gamma (1 - α) / (π * α)) *
          ∫ u in Ioi (0 : ℝ), exp (-(2 * (k : ℝ) * u)) *
              (upperSpectralKernel α u + (-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α u) := by
  sorry

/-- Unconditional strict positivity and strict decrease of all odd gamma-ratio moments
`M_{2n+1}(α)` across `0 < α < 1` (equivalently `(-1)^k M_k(α) < 0` for all odd `k ≥ 1`). -/
theorem odd_gammaMoment_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ n : ℕ, 0 < gammaMoment α (2 * n + 1)) ∧
      (∀ k : ℕ, Odd k → (-1 : ℝ) ^ k * gammaMoment α k < 0) ∧
      (∀ ⦃n m : ℕ⦄, n < m → gammaMoment α (2 * m + 1) < gammaMoment α (2 * n + 1)) := by
  sorry

/-- For every `1 / 2 ≤ α < 1`, the even-mode spectral difference `evenSpectralDiff α u`
is strictly positive for all `u > 0`, its Laplace transform `evenSpectralLaplace α lam`
is strictly positive for all `lam > 0`, and every even moment `M_{2n}(α)` (`n ≥ 1`) is
strictly negative. -/
theorem evenSpectralDiff_pos_of_half_le {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    (∀ u : ℝ, 0 < u → 0 < evenSpectralDiff α u) ∧
      (∀ lam : ℝ, 0 < lam → 0 < evenSpectralLaplace α lam) ∧
      (∀ n : ℕ, 1 ≤ n → gammaMoment α (2 * n) < 0) := by
  sorry

/-- For every `0 < α < 1 / 2`, the even-mode spectral difference `evenSpectralDiff α`
has a unique zero `u₀ > 0`, being strictly positive on `(0, u₀)` and strictly negative
on `(u₀, ∞)`. -/
theorem evenSpectralDiff_unique_crossing {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / 2) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ evenSpectralDiff α u₀ = 0 ∧
      (∀ u : ℝ, 0 < u → u < u₀ → 0 < evenSpectralDiff α u) ∧
      (∀ u : ℝ, u₀ < u → evenSpectralDiff α u < 0) ∧
      (∀ u : ℝ, 0 < u → evenSpectralDiff α u = 0 → u = u₀) := by
  sorry

/-- Variation-diminishing Laplace propagation for `0 < α < 1 / 2`: with `u₀ > 0` the unique
zero of `evenSpectralDiff α`, every `0 < lam < mu` satisfies
`exp(-((mu - lam) * u₀)) * J_α(lam) < J_α(mu)`, and `J_α` has a unique positive zero `lam₀`,
switching strictly from negative on `(0, lam₀)` to positive on `(lam₀, ∞)`. -/
theorem evenSpectralLaplace_propagation {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / 2) :
    (∃ u₀ : ℝ, 0 < u₀ ∧ evenSpectralDiff α u₀ = 0 ∧ ∀ lam mu : ℝ, 0 < lam → lam < mu →
        exp (-((mu - lam) * u₀)) * evenSpectralLaplace α lam <
          evenSpectralLaplace α mu) ∧ (∃ lam₀ : ℝ, 0 < lam₀ ∧
      evenSpectralLaplace α lam₀ = 0 ∧
      (∀ lam : ℝ, 0 < lam → lam < lam₀ → evenSpectralLaplace α lam < 0) ∧
      (∀ lam : ℝ, lam₀ < lam → 0 < evenSpectralLaplace α lam) ∧
      (∀ lam : ℝ, 0 < lam → evenSpectralLaplace α lam = 0 → lam = lam₀)) := by
  sorry

/-- Strict even-mode propagation hierarchy: for every `0 < α < 1` and all integers
`1 ≤ n < m`, if `M_{2n}(α) ≤ 0`, then `M_{2m}(α) < 0`. -/
theorem even_gammaMoment_hierarchy {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hM : gammaMoment α (2 * n) ≤ 0) :
    gammaMoment α (2 * m) < 0 := by
  sorry

/-- Affirmative solution of MathOverflow Question 512616: for every `0 < α < 1`,
if `M_2(α) ≤ 0`, then `(-1)^k M_k(α) ≤ 0` for every integer `k ≥ 1`. -/
theorem mathoverflow_512616 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hM2 : gammaMoment α 2 ≤ 0) (k : ℕ) (hk : 1 ≤ k) :
    (-1 : ℝ) ^ k * gammaMoment α k ≤ 0 := by
  sorry

/-- Strict strengthening of MathOverflow Question 512616: for every `0 < α < 1`,
if `M_2(α) ≤ 0`, then `(-1)^k M_k(α) < 0` for every integer `k ≥ 1` with `k ≠ 2`. -/
theorem mathoverflow_512616_strict {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM2 : gammaMoment α 2 ≤ 0) {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) :
    (-1 : ℝ) ^ k * gammaMoment α k < 0 := by
  sorry

/-- For every integer `n ≥ 1`, `evenThreshold n` is the unique sign-change threshold of
`M_{2n}(α)` in `(0, 1)`: it lies strictly in `(0, 1 / 2)`, satisfies
`M_{2n}(evenThreshold n) = 0`, with `M_{2n}(α) > 0` for `0 < α < evenThreshold n` and
`M_{2n}(α) < 0` for `evenThreshold n < α < 1`. -/
theorem even_mode_unique_threshold {n : ℕ} (hn : 1 ≤ n) :
    0 < evenThreshold n ∧ evenThreshold n < 1 / 2 ∧ gammaMoment (evenThreshold n) (2 * n) = 0 ∧
      (∀ α : ℝ, 0 < α → α < evenThreshold n → 0 < gammaMoment α (2 * n)) ∧
      (∀ α : ℝ, evenThreshold n < α → α < 1 → gammaMoment α (2 * n) < 0) ∧
      (∀ α : ℝ, 0 < α → α < 1 → gammaMoment α (2 * n) = 0 → α = evenThreshold n) := by
  sorry

/-- The even-mode thresholds form a strictly decreasing sequence in `(0, 1 / 2)`:
for all integers `1 ≤ n < m`, `0 < evenThreshold m < evenThreshold n < 1 / 2`. -/
theorem evenThreshold_strictAnti {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    0 < evenThreshold m ∧ evenThreshold m < evenThreshold n ∧ evenThreshold n < 1 / 2 := by
  sorry

theorem evenThreshold_two_four_bounds :
    evenThreshold 2 < 1 / 4 ∧ 1 / 4 < evenThreshold 1 ∧ evenThreshold 1 < 7 / 25 ∧
      gammaMoment (1 / 4) 4 < 0 ∧ 0 < gammaMoment (1 / 4) 2 := by
  sorry

/-- Complete two-dimensional characterization of all pairwise sign implications among
gamma-ratio moments: for integers `k₀ ≥ 1` and `k ≥ 1`, the implication
`(-1)^{k₀} M_{k₀}(α) ≤ 0 → (-1)^k M_k(α) ≤ 0` holds across all `α ∈ (0, 1)` if and only if
`k` is odd or (`k₀` is even and `k₀ ≤ k`). -/
theorem signed_moment_implication_iff {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : 1 ≤ k) :
    (∀ α : ℝ, 0 < α → α < 1 →
      (-1 : ℝ) ^ k₀ * gammaMoment α k₀ ≤ 0 → (-1 : ℝ) ^ k * gammaMoment α k ≤ 0) ↔
      (Odd k ∨ (Even k₀ ∧ k₀ ≤ k)) := by
  sorry

/-- Uniqueness of the governing index `k₀ = 2`: among all integers `k₀ ≥ 1`, `k₀ = 2` is the
unique index such that `(-1)^{k₀} M_{k₀}(α) ≤ 0` implies `(-1)^k M_k(α) ≤ 0` for all `k ≥ 1`
and all `α ∈ (0, 1)`. -/
theorem unique_governing_index {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (∀ α : ℝ, 0 < α → α < 1 → (-1 : ℝ) ^ k₀ * gammaMoment α k₀ ≤ 0 →
      ∀ k : ℕ, 1 ≤ k → (-1 : ℝ) ^ k * gammaMoment α k ≤ 0) ↔ k₀ = 2 := by
  sorry

/-- Double-logarithmic threshold asymptotic: as `n → ∞`,
`evenThreshold n ~ log(log(2n)) / (2 log(2n))`, and in particular `evenThreshold n → 0`. -/
theorem evenThreshold_tendsto_double_log :
    Tendsto (fun n : ℕ =>
        2 * log (2 * (n : ℝ)) * evenThreshold n / log (log (2 * (n : ℝ))))
      atTop (𝓝 1) ∧ Tendsto evenThreshold atTop (𝓝 0) := by
  sorry

/-- Exact large-`k` asymptotic of the signed gamma-ratio moments: for every fixed
`0 < α < 1`, `k * (log k)^(1 - α) * (-1)^k M_k(α) → -Γ(1 - α) / 2` as `k → ∞`. -/
theorem signed_gammaMoment_asymptotic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun k : ℕ =>
        (k : ℝ) * log (k : ℝ) ^ (1 - α) * ((-1 : ℝ) ^ k * gammaMoment α k))
      atTop (𝓝 (-(Gamma (1 - α) / 2))) := by
  sorry

end Mathoverflow512616

end
