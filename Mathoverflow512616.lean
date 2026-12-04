module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Spectral Single-Crossing and Sign Propagation for Gamma-Ratio Moments

For $0 < \alpha < 1$, consider the positive measure
$$
  d\nu_\alpha(a)
  = 2 (2a)^{-1-\alpha} \frac{\Gamma(2a+1)}{2^{2a}\Gamma(a)\Gamma(a+2)}\,da
$$
on $(0, \infty)$, the sign-changing rational products
$q_k(a) = \prod_{j=1}^{k-1} \frac{a-j}{a+j+1}$ ($k \ge 1$, $q_1(a) = 1$), and the
moments $M_k(\alpha) = \int_0^\infty q_k(a)\,d\nu_\alpha(a)$.

We resolve MathOverflow Question 512616 (posed by user672587) affirmatively and
establish a complete sign, threshold, and asymptotic theory for the family
$\{M_k(\alpha)\}_{k \ge 1}$:
* Every moment $M_k(\alpha)$ ($0 < \alpha < 1$, $k \ge 1$) converges absolutely and
  has the exact spectral Laplace representation
  $$
    (-1)^k M_k(\alpha)
    = -\frac{2^{1-\alpha}\Gamma(1-\alpha)}{\pi\alpha}
      \int_0^\infty e^{-2ku}\bigl(H^+_\alpha(u) + (-1)^{k-1} H^-_\alpha(u)\bigr)\,du,
  $$
  where $H^+_\alpha(u) = R(u)^\alpha \sin(\alpha\theta(u)) > 0$ and
  $H^-_\alpha(u) = \sin(\pi\alpha)(2\log\cosh u)^\alpha > 0$ with
  $R(u) = \sqrt{4\log^2(\sinh u) + \pi^2}$ and
  $\theta(u) = \frac{\pi}{2} + \arctan\bigl(\frac{2\log\sinh u}{\pi}\bigr)$.
* For all $0 < \alpha < 1$, every odd moment satisfies $M_{2n+1}(\alpha) > 0$
  (equivalently $(-1)^k M_k(\alpha) < 0$ for all odd $k \ge 1$), and
  $n \mapsto M_{2n+1}(\alpha)$ is strictly decreasing.
* The even-mode difference kernel $D_\alpha = H^+_\alpha - H^-_\alpha$ is strictly
  positive on $(0, \infty)$ for $\frac{1}{2} \le \alpha < 1$, and has a unique zero
  $u_*(\alpha) \in (0, \infty)$ (switching once from positive to negative) for
  $0 < \alpha < \frac{1}{2}$. Variation-diminishing Laplace propagation yields the
  strict even-mode hierarchy $M_{2n}(\alpha) \le 0 \implies M_{2m}(\alpha) < 0$ for
  all $1 \le n < m$, and in particular $M_2(\alpha) \le 0 \implies (-1)^k M_k(\alpha) \le 0$
  for all $k \ge 1$ (with strict inequality for every $k \ne 2$).
* Each even mode $k = 2n \ge 2$ admits a unique sign-change threshold
  $\alpha_{2n} \in (0, \frac{1}{2})$, forming a strictly decreasing sequence
  $\frac{1}{2} > \alpha_2 > \alpha_4 > \alpha_6 > \cdots > 0$ with
  $\alpha_4 < \frac{1}{4} < \alpha_2 < \frac{7}{25}$ and exact double-logarithmic
  asymptotic $\alpha_{2n} \sim \frac{\log\log(2n)}{2\log(2n)}$ as $n \to \infty$.
* For all $k_0, k \ge 1$, the implication
  $(-1)^{k_0} M_{k_0}(\alpha) \le 0 \implies (-1)^k M_k(\alpha) \le 0$ holds across
  $\alpha \in (0, 1)$ if and only if $k$ is odd or ($k_0$ is even and $k_0 \le k$),
  characterizing $k_0 = 2$ as the unique universal governing index; and for every
  fixed $0 < \alpha < 1$,
  $\lim_{k \to \infty} k (\log k)^{1-\alpha} (-1)^k M_k(\alpha) = -\frac{1}{2}\Gamma(1-\alpha)$.
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Mathoverflow512616

open Real
open Complex (I I_im I_re abs_im_le_norm abs_re_le_norm
  add_im add_re arg continuous_ofReal log_im log_re
  mem_slitPlane_iff mul_im mul_re neg_im neg_re norm_real ofReal_add ofReal_div ofReal_im
  ofReal_intCast ofReal_mul ofReal_natCast ofReal_neg ofReal_one ofReal_pow ofReal_re ofReal_sub
  ofReal_zero slitPlane sub_im sub_re)
open ENNReal (ofReal_le_ofReal ofReal_lt_top ofReal_ne_top ofReal_pos toReal_ofReal)
open intervalIntegral (integral_add_adjacent_intervals integral_of_le integral_sub)
open Finset (range sum_range_one sum_range_succ sum_range_zero)

/-! ### Public definitions -/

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

/-! ### Part 1: Legendre simplification, absolute integrability, and Mellin-Rodrigues reduction -/
private lemma pi_mul_lt {α : ℝ} (h1 : α < 1) : π * α < π := mul_lt_of_lt_one_right pi_pos h1
private lemma sin_pi_mul_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) : 0 < sin (π * α) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h0) (pi_mul_lt h1)
private lemma mul_lt_pi {α θ : ℝ} (h1 : α < 1) (hθ : θ ∈ Ioo 0 π) : α * θ < π :=
  (mul_lt_of_lt_one_left hθ.1 h1).trans hθ.2

/-- Legendre duplication identity and strict positivity for the weight `gammaWeight α a`. -/
theorem gammaWeight_eq_legendre (α : ℝ) {a : ℝ} (ha : 0 < a) :
    gammaWeight α a = 2 ^ (-α) / sqrt π * a ^ (-α) *
        (Gamma (a + 1 / 2) / Gamma (a + 2)) ∧ 0 < gammaWeight α a := by
  have h2a : (0 : ℝ) < 2 * a := by linarith
  have hGa : 0 < Gamma a := Gamma_pos_of_pos ha
  have hGah : 0 < Gamma (a + 1 / 2) := Gamma_pos_of_pos (by linarith)
  have hGa2 : 0 < Gamma (a + 2) := Gamma_pos_of_pos (by linarith)
  have hsq : 0 < sqrt π := sqrt_pos.mpr pi_pos; have hdup := Gamma_mul_Gamma_add_half a
  have hstep : Gamma (2 * a + 1) = 2 * a * Gamma (2 * a) := Gamma_add_one h2a.ne'
  have hrp1 : (2 * a) ^ (-1 - α) * (2 * a) = 2 ^ (-α) * a ^ (-α) := by
    have h1 : (2 * a) ^ (-1 - α) * (2 * a) ^ (1 : ℝ) = (2 * a) ^ (-α) := by
      rw [← rpow_add h2a]
      congr 1
      ring
    rw [rpow_one] at h1; rw [h1, mul_rpow (by norm_num) ha.le]
  have hrp2 : (2 : ℝ) ^ (1 - 2 * a) * (2 : ℝ) ^ (2 * a) = 2 := by
    rw [← rpow_add (by norm_num : (0 : ℝ) < 2)]; norm_num
  have hG2a : 2 * Gamma (2 * a) = Gamma a * Gamma (a + 1 / 2) * (2 : ℝ) ^ (2 * a) / sqrt π := by
    rw [eq_div_iff hsq.ne']
    calc 2 * Gamma (2 * a) * sqrt π
          = Gamma (2 * a) * ((2 : ℝ) ^ (1 - 2 * a) * (2 : ℝ) ^ (2 * a)) *
              sqrt π := by rw [hrp2]; ring
      _ = (Gamma (2 * a) * (2 : ℝ) ^ (1 - 2 * a) * sqrt π) * (2 : ℝ) ^ (2 * a) := by ring
      _ = Gamma a * Gamma (a + 1 / 2) * (2 : ℝ) ^ (2 * a) := by rw [← hdup]
  have heq : gammaWeight α a = 2 ^ (-α) / sqrt π * a ^ (-α) *
        (Gamma (a + 1 / 2) / Gamma (a + 2)) := by
    unfold gammaWeight
    have h2pow : (0 : ℝ) < (2 : ℝ) ^ (2 * a) := rpow_pos_of_pos (by norm_num) _
    calc 2 * (2 * a) ^ (-1 - α) * Gamma (2 * a + 1) / (2 ^ (2 * a) * Gamma a * Gamma (a + 2))
          = ((2 * a) ^ (-1 - α) * (2 * a)) * (2 * Gamma (2 * a)) /
              (2 ^ (2 * a) * Gamma a * Gamma (a + 2)) := by rw [hstep]; ring
      _ = (2 ^ (-α) * a ^ (-α)) * (Gamma a * Gamma (a + 1 / 2) * (2 : ℝ) ^ (2 * a) / sqrt π) /
              (2 ^ (2 * a) * Gamma a * Gamma (a + 2)) := by rw [hrp1, hG2a]
      _ = 2 ^ (-α) / sqrt π * a ^ (-α) * (Gamma (a + 1 / 2) / Gamma (a + 2)) := by
            field_simp [hsq.ne', h2pow.ne', hGa.ne', hGa2.ne']
  refine ⟨heq, ?_⟩
  rw [heq]; positivity
private lemma real_beta_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) = Gamma u * Gamma v / Gamma (u + v) := by
  have hcu : 0 < ((u : ℂ)).re := by simpa using hu
  have hcv : 0 < ((v : ℂ)).re := by simpa using hv
  have hcb := Complex.betaIntegral_eq_Gamma_mul_div (u : ℂ) (v : ℂ) hcu hcv
  unfold Complex.betaIntegral at hcb
  have hre := congr_arg Complex.re hcb
  rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hre
  have hconv : ∀ t ∈ Ioo (0 : ℝ) 1, (((t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ)) =
        (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1) := by
    intro t ht
    have h1 : (0 : ℝ) < 1 - t := sub_pos.mpr ht.2
    rw [ofReal_mul, Complex.ofReal_cpow ht.1.le, Complex.ofReal_cpow h1.le]; simp [ofReal_sub]
  have hsub : ∫ t in Ioo (0 : ℝ) 1, (t : ℂ) ^ ((u : ℂ) - 1) * (1 - (t : ℂ)) ^ ((v : ℂ) - 1) =
      ((∫ t in Ioo (0 : ℝ) 1, t ^ (u - 1) * (1 - t) ^ (v - 1) : ℝ) : ℂ) := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun t ht => (hconv t ht).symm]
    exact integral_ofReal
  rw [hsub, ofReal_re] at hre
  have hrhs : (Complex.Gamma (u : ℂ) * Complex.Gamma (v : ℂ) /
      Complex.Gamma ((u : ℂ) + (v : ℂ))).re = Gamma u * Gamma v / Gamma (u + v) := by
    rw [← ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
      Complex.Gamma_ofReal, ← ofReal_mul, ← ofReal_div, ofReal_re]
  exact hre.trans hrhs
private lemma integrableOn_beta_real {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    IntegrableOn (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) (Ioo 0 1) := by
  have h1 : IntegrableOn (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) (Ioo 0 (1 / 2)) := by
    have hi : IntegrableOn (fun t : ℝ => (2 : ℝ) ^ (|v - 1|) * t ^ (u - 1)) (Ioo 0 (1 / 2)) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2)
        (by linarith)).const_mul _).1
    refine hi.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    · exact ((continuousOn_id.rpow_const fun x hx => Or.inl hx.1.ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun x hx => Or.inl (sub_pos.mpr (by linarith [hx.2] : x < 1)).ne')).aestronglyMeasurable
        measurableSet_Ioo
    · have h1t : (1 : ℝ) / 2 ≤ 1 - t := by linarith [ht.2]
      have h1tle : 1 - t ≤ 1 := by linarith [ht.1]
      rw [norm_of_nonneg (mul_nonneg (rpow_nonneg ht.1.le _)
        (rpow_nonneg (by linarith) _)), mul_comm ((2 : ℝ) ^ _)]
      refine mul_le_mul_of_nonneg_left ?_ (rpow_nonneg ht.1.le _)
      rcases le_or_gt 0 (v - 1) with hvp | hvn
      · calc
          (1 - t) ^ (v - 1) ≤ 1 ^ (v - 1) := rpow_le_rpow (by linarith) h1tle hvp
          _ = 1 := one_rpow _
          _ ≤ (2 : ℝ) ^ |v - 1| := one_le_rpow (by norm_num) (abs_nonneg _)
      · rw [abs_of_neg hvn]
        calc (1 - t) ^ (v - 1) ≤ ((1 : ℝ) / 2) ^ (v - 1) :=
            rpow_le_rpow_of_nonpos (by norm_num) h1t hvn.le
          _ = (2 : ℝ) ^ (-(v - 1)) := by
            rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num)]
  have h2 : IntegrableOn (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) (Ioo (1 / 2) 1) := by
    have hi : IntegrableOn (fun t : ℝ => (2 : ℝ) ^ |u - 1| * (1 - t) ^ (v - 1))
        (Ioo (1 / 2) 1) := by
      have hr : IntervalIntegrable (fun s : ℝ => s ^ (v - 1)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hc : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (v - 1)) volume (1 / 2) 1 := by
        have h' := (hr.comp_sub_left (c := (1 : ℝ))).symm
        rwa [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h'
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]; exact (hc.const_mul _).1
    refine hi.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    · exact ((continuousOn_id.rpow_const fun x hx =>
        Or.inl (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx.1).ne').mul
        ((continuousOn_const.sub continuousOn_id).rpow_const
          fun x hx => Or.inl (sub_pos.mpr hx.2).ne')).aestronglyMeasurable measurableSet_Ioo
    · rw [norm_of_nonneg (mul_nonneg (rpow_nonneg (by linarith [ht.1]) _)
        (rpow_nonneg (sub_pos.mpr ht.2).le _))]
      refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (sub_pos.mpr ht.2).le _)
      rcases le_or_gt 0 (u - 1) with hup | hun
      · calc
          t ^ (u - 1) ≤ 1 ^ (u - 1) := rpow_le_rpow (by linarith [ht.1]) ht.2.le hup
          _ = 1 := one_rpow _
          _ ≤ (2 : ℝ) ^ |u - 1| := one_le_rpow (by norm_num) (abs_nonneg _)
      · rw [abs_of_neg hun]
        calc t ^ (u - 1) ≤ ((1 : ℝ) / 2) ^ (u - 1) :=
            rpow_le_rpow_of_nonpos (by norm_num) ht.1.le hun.le
          _ = (2 : ℝ) ^ (-(u - 1)) := by
            rw [one_div, inv_rpow (by norm_num), ← rpow_neg (by norm_num)]
  have h12 : IntegrableOn (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1))
      (Ioo 0 (1 / 2) ∪ Ioc (1 / 2) 1) := by
    refine h1.union ?_
    rw [integrableOn_Ioc_iff_integrableOn_Ioo]; exact h2
  have hunion : Ioo (0 : ℝ) 1 ⊆ Ioc 0 (1 / 2) ∪ Ioo (1 / 2) 1 := by
    intro t ht
    rcases le_or_gt t (1 / 2) with hle | hgt
    · exact Or.inl ⟨ht.1, hle⟩
    · exact Or.inr ⟨hgt, ht.2⟩
  refine ((by rwa [integrableOn_Ioc_iff_integrableOn_Ioo] :
    IntegrableOn (fun t : ℝ => t ^ (u - 1) * (1 - t) ^ (v - 1)) (Ioc 0 (1 / 2))).union h2).mono_set
    hunion
private lemma gamma_add_half_div_gamma_add_two_le {a : ℝ} (ha : 1 / 2 ≤ a) :
    Gamma (a + 1 / 2) / Gamma (a + 2) ≤ 2 / (sqrt π * (a + 1)) := by
  have ha1 : (0 : ℝ) < a + 1 := by linarith
  have hGa1 : 0 < Gamma (a + 1) := Gamma_pos_of_pos ha1
  have hsq : Gamma (1 / 2) = sqrt π := Gamma_one_half_eq
  have hbeta := real_beta_integral (u := a + 1 / 2) (v := 1 / 2) (by linarith) (by norm_num)
  have hsum : a + 1 / 2 + 1 / 2 = a + 1 := by ring
  rw [hsum, hsq] at hbeta
  have hle : ∫ t in Ioo (0 : ℝ) 1, t ^ (a + 1 / 2 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1) ≤
      ∫ t in Ioo (0 : ℝ) 1, t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1) := by
    refine setIntegral_mono_on (integrableOn_beta_real (by linarith) (by norm_num))
      (integrableOn_beta_real (by norm_num) (by norm_num)) measurableSet_Ioo fun t ht => ?_
    refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg (sub_pos.mpr ht.2).le _)
    calc t ^ (a + 1 / 2 - 1) ≤ 1 ^ (a + 1 / 2 - 1) := rpow_le_rpow ht.1.le ht.2.le (by linarith)
      _ = t ^ ((1 : ℝ) - 1) := by simp
  have hbeta1 := real_beta_integral (u := 1) (v := 1 / 2) (by norm_num) (by norm_num)
  have hval1 : Gamma 1 * Gamma (1 / 2) / Gamma (1 + 1 / 2) = 2 := by
    have h32 : Gamma (1 + 1 / 2) = (1 / 2) * Gamma (1 / 2) := by
      have : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by ring
      rw [this, Gamma_add_one (by norm_num)]
    rw [Gamma_one, one_mul, h32, hsq]
    have hsp : 0 < sqrt π := sqrt_pos.mpr pi_pos
    field_simp [hsp.ne']
  rw [hbeta, hbeta1, hval1] at hle
  have hGa2 : Gamma (a + 2) = (a + 1) * Gamma (a + 1) := by
    have : a + 2 = (a + 1) + 1 := by ring
    rw [this, Gamma_add_one ha1.ne']
  have hsp : 0 < sqrt π := sqrt_pos.mpr pi_pos
  rw [hGa2, div_le_div_iff₀ (mul_pos ha1 hGa1) (mul_pos hsp ha1)]
  have hle' : Gamma (a + 1 / 2) * sqrt π ≤ 2 * Gamma (a + 1) := (div_le_iff₀ hGa1).mp hle
  nlinarith

/-- Absolute integrability of `q_k(a) w_α(a)` on `(0, ∞)` and measure-integral representation
of `M_k(α)` for all `0 < α < 1` and `k ≥ 1`. -/
theorem integrableOn_gammaMoment {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun a : ℝ => momentPoly k a * gammaWeight α a) (Ioi 0) ∧
      gammaMoment α k = ∫ a, momentPoly k a ∂gammaMeasure α := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmeas_poly : ContinuousOn (momentPoly k) (Ici (0 : ℝ)) := by
    unfold momentPoly
    refine continuousOn_finsetProd _ fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjpos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    exact (continuousOn_id.sub continuousOn_const).div
      ((continuousOn_id.add continuousOn_const).add continuousOn_const)
      fun a (ha : 0 ≤ a) => by dsimp; linarith
  have hcont_ratio : ContinuousOn (fun a : ℝ => Gamma (a + 1 / 2) / Gamma (a + 2)) (Ici 0) := by
    refine ContinuousOn.div ?_ ?_ fun a (ha : 0 ≤ a) => (Gamma_pos_of_pos (by linarith)).ne'
    · intro a (ha : 0 ≤ a)
      refine ((differentiableAt_Gamma fun m => ?_).continuousAt.comp
        (continuous_id.add continuous_const).continuousAt).continuousWithinAt
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      change a + 1 / 2 ≠ -(m : ℝ); linarith
    · intro a (ha : 0 ≤ a)
      refine ((differentiableAt_Gamma fun m => ?_).continuousAt.comp
        (continuous_id.add continuous_const).continuousAt).continuousWithinAt
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      change a + 2 ≠ -(m : ℝ); linarith
  have hcont_w : ContinuousOn (gammaWeight α) (Ioi 0) := by
    refine ContinuousOn.congr ?_ fun a (ha : 0 < a) => (gammaWeight_eq_legendre α ha).1
    exact ((continuousOn_const.mul (continuousOn_id.rpow_const fun a (ha : 0 < a) =>
      Or.inl ha.ne')).mul (hcont_ratio.mono Ioi_subset_Ici_self))
  have hint1 : IntegrableOn (fun a : ℝ => momentPoly k a * gammaWeight α a) (Ioc 0 (k : ℝ)) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hmeas_poly.mono Icc_subset_Ici_self).mul (hcont_ratio.mono Icc_subset_Ici_self))
    set C : ℝ := 2 ^ (-α) / sqrt π * max M 0
    have hrp : IntegrableOn (fun a : ℝ => C * a ^ (-α)) (Ioc 0 (k : ℝ)) :=
      ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := (k : ℝ))
        (by linarith)).const_mul C).1
    refine hrp.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun a ha => ?_)
    · exact ((hmeas_poly.mono (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self)).mul
        (hcont_w.mono Ioc_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioc
    · rw [(gammaWeight_eq_legendre α ha.1).1]
      have hb := hM a ⟨ha.1.le, ha.2⟩; have hc0 : 0 ≤ (2 : ℝ) ^ (-α) / sqrt π := by positivity
      have ha0 : 0 ≤ a ^ (-α) := rpow_nonneg ha.1.le _
      have heq : momentPoly k a * (2 ^ (-α) / sqrt π * a ^ (-α) *
            (Gamma (a + 1 / 2) / Gamma (a + 2))) = (2 ^ (-α) / sqrt π) * a ^ (-α) *
            (momentPoly k a * (Gamma (a + 1 / 2) / Gamma (a + 2))) := by ring
      rw [heq, norm_mul, norm_mul, norm_of_nonneg hc0, norm_of_nonneg ha0]
      have hMle : ‖momentPoly k a * (Gamma (a + 1 / 2) / Gamma (a + 2))‖ ≤ max M 0 :=
        hb.trans (le_max_left _ _)
      calc 2 ^ (-α) / sqrt π * a ^ (-α) * ‖momentPoly k a * (Gamma (a + 1 / 2) / Gamma (a + 2))‖
            ≤ 2 ^ (-α) / sqrt π * a ^ (-α) * max M 0 :=
              mul_le_mul_of_nonneg_left hMle (mul_nonneg hc0 ha0)
        _ = C * a ^ (-α) := by simp only [C]; ring
  have hint2 : IntegrableOn (fun a : ℝ => momentPoly k a * gammaWeight α a) (Ioi (k : ℝ)) := by
    set D : ℝ := 2 ^ (-α) / sqrt π * (2 / sqrt π)
    have hrp : IntegrableOn (fun a : ℝ => D * a ^ (-1 - α)) (Ioi (k : ℝ)) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith) hkpos).const_mul D
    refine hrp.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioi fun a (ha : (k : ℝ) < a) => ?_)
    · have hsub : Ioi (k : ℝ) ⊆ Ioi 0 := Ioi_subset_Ioi hkpos.le
      exact ((hmeas_poly.mono (hsub.trans Ioi_subset_Ici_self)).mul
        (hcont_w.mono hsub)).aestronglyMeasurable measurableSet_Ioi
    · have hapos : 0 < a := lt_trans hkpos ha
      have hpoly : |momentPoly k a| ≤ 1 := by
        unfold momentPoly; rw [Finset.abs_prod]
        refine (Finset.prod_induction _ (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
          (fun _ _ h₁ h₂ => ⟨mul_nonneg h₁.1 h₂.1, by nlinarith⟩) ⟨zero_le_one, le_rfl⟩
          fun j hj => ⟨abs_nonneg _, ?_⟩).2
        have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1; have hjk : j < k := (Finset.mem_Ico.mp hj).2
        have hja : (j : ℝ) ≤ a := le_trans (Nat.cast_le.mpr hjk.le) ha.le
        have hj0 : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [abs_of_nonneg (div_nonneg (by linarith) (by linarith)), div_le_one (by linarith)]
        linarith
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
      have hrat := gamma_add_half_div_gamma_add_two_le (a := a) (by linarith)
      have hwpos := (gammaWeight_eq_legendre α hapos).2
      rw [norm_eq_abs, abs_mul, abs_of_pos hwpos, (gammaWeight_eq_legendre α hapos).1]
      have hwle : 2 ^ (-α) / sqrt π * a ^ (-α) *
          (Gamma (a + 1 / 2) / Gamma (a + 2)) ≤ D * a ^ (-1 - α) := by
        have h1 : 2 / (sqrt π * (a + 1)) ≤ 2 / sqrt π * a⁻¹ := by
          rw [div_mul_eq_div_div, div_eq_mul_inv]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact inv_anti₀ hapos (by linarith)
        have h2 : a ^ (-α) * a⁻¹ = a ^ (-1 - α) := by
          rw [← rpow_neg_one, ← rpow_add hapos]
          congr 1
          ring
        calc 2 ^ (-α) / sqrt π * a ^ (-α) * (Gamma (a + 1 / 2) / Gamma (a + 2))
              ≤ 2 ^ (-α) / sqrt π * a ^ (-α) *
                  (2 / sqrt π * a⁻¹) := mul_le_mul_of_nonneg_left (hrat.trans h1) (by positivity)
          _ = D * (a ^ (-α) * a⁻¹) := by simp only [D]; ring
          _ = D * a ^ (-1 - α) := by rw [h2]
      calc
        |momentPoly k a| * (2 ^ (-α) / sqrt π * a ^ (-α) * (Gamma (a + 1 / 2) / Gamma (a + 2)))
            ≤ 1 * (D * a ^ (-1 - α)) := mul_le_mul hpoly hwle (by positivity) zero_le_one
        _ = D * a ^ (-1 - α) := one_mul _
  have hint : IntegrableOn (fun a : ℝ => momentPoly k a * gammaWeight α a) (Ioi 0) := by
    have hun : Ioc (0 : ℝ) (k : ℝ) ∪ Ioi (k : ℝ) = Ioi 0 := Ioc_union_Ioi_eq_Ioi hkpos.le
    rw [← hun]; exact hint1.union hint2
  refine ⟨hint, ?_⟩
  unfold gammaMoment gammaMeasure
  have hmeas_w : AEMeasurable (fun a => ENNReal.ofReal (gammaWeight α a))
      (volume.restrict (Ioi (0 : ℝ))) :=
    (hcont_w.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas_w
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a _ => ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
  rw [smul_eq_mul, toReal_ofReal (gammaWeight_eq_legendre α ha).2.le, mul_comm]

/-! #### Explicit Rodrigues polynomials and iterated integration by parts -/
private noncomputable def rodCoeff (m : ℕ) : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | j + 1, 0 => ((m : ℝ) + 1 / 2 - (j : ℝ)) * rodCoeff m j 0
  | j + 1, i + 1 =>
    (((i + 1 : ℕ) : ℝ) + ((m : ℝ) + 1 / 2 - (j : ℝ))) * rodCoeff m j (i + 1) -
      ((i : ℝ) + 2 * ((m : ℝ) + 1 / 2 - (j : ℝ))) * rodCoeff m j i
private lemma rodCoeff_eq_zero (m : ℕ) : ∀ (j i : ℕ), j < i → rodCoeff m j i = 0
  | 0, 0, h => absurd h (lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | j + 1, 0, h => absurd h (Nat.not_lt_zero _)
  | j + 1, i + 1, h => by
    simp only [rodCoeff, rodCoeff_eq_zero m j i (Nat.lt_of_succ_lt_succ h),
      rodCoeff_eq_zero m j (i + 1) (Nat.lt_of_succ_lt h), mul_zero, sub_zero]
private noncomputable def rodEval (m j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (j + 1), rodCoeff m j i * t ^ i
private noncomputable def rodEvalDeriv (m j : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ range (j + 1), rodCoeff m j i * ((i : ℝ) * t ^ (i - 1))
private lemma continuous_rodEval (m j : ℕ) : Continuous (rodEval m j) :=
  continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_pow _)
private lemma hasDerivAt_rodEval (m j : ℕ) (t : ℝ) :
    HasDerivAt (rodEval m j) (rodEvalDeriv m j t) t := by
  unfold rodEval rodEvalDeriv
  refine HasDerivAt.fun_sum fun i _ => ?_
  rcases i with _ | k
  · simpa using hasDerivAt_const t (rodCoeff m j 0)
  · simpa using (hasDerivAt_pow (k + 1) t).const_mul (rodCoeff m j (k + 1))
private lemma rodEval_recurrence (m j : ℕ) (t : ℝ) :
    rodEval m (j + 1) t = rodEvalDeriv m j t * (t * (1 - t)) +
        ((m : ℝ) + 1 / 2 - (j : ℝ)) * (1 - 2 * t) * rodEval m j t := by
  set α : ℝ := (m : ℝ) + 1 / 2 - (j : ℝ)
  have h1 : rodEval m (j + 1) t = rodCoeff m (j + 1) 0 +
      ∑ i ∈ range (j + 1), rodCoeff m (j + 1) (i + 1) * t ^ (i + 1) := by
    unfold rodEval; rw [Finset.sum_range_succ']; ring
  have h2 : rodEvalDeriv m j t * t =
      ∑ i ∈ range (j + 1), ((i + 1 : ℕ) : ℝ) * rodCoeff m j (i + 1) * t ^ (i + 1) := by
    unfold rodEvalDeriv; rw [Finset.sum_mul, Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
    rw [sum_range_succ, rodCoeff_eq_zero m j (j + 1) (Nat.lt_succ_self j)]
    simp only [mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Nat.add_sub_cancel]; rw [pow_succ]; ring
  have h3 : rodEvalDeriv m j t * t ^ 2 =
      ∑ i ∈ range (j + 1), (i : ℝ) * rodCoeff m j i * t ^ (i + 1) := by
    unfold rodEvalDeriv; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rcases i with _ | k
    · simp
    · simp only [Nat.add_sub_cancel]
      ring
  have h4 : rodEval m j t = rodCoeff m j 0 +
      ∑ i ∈ range (j + 1), rodCoeff m j (i + 1) * t ^ (i + 1) := by
    unfold rodEval
    rw [Finset.sum_range_succ', sum_range_succ, rodCoeff_eq_zero m j (j + 1) (Nat.lt_succ_self j)]
    ring
  have h5 : t * rodEval m j t = ∑ i ∈ range (j + 1), rodCoeff m j i * t ^ (i + 1) := by
    unfold rodEval; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring
  have hsplit : rodEvalDeriv m j t * (t * (1 - t)) + α * (1 - 2 * t) * rodEval m j t =
      α * rodCoeff m j 0 + ((rodEvalDeriv m j t * t - rodEvalDeriv m j t * t ^ 2) +
          α * (∑ i ∈ range (j + 1), rodCoeff m j (i + 1) * t ^ (i + 1)) -
          2 * α * (t * rodEval m j t)) := by
    have h4' : α * (1 - 2 * t) * rodEval m j t =
        α * (rodCoeff m j 0 + ∑ i ∈ range (j + 1), rodCoeff m j (i + 1) * t ^ (i + 1)) -
          2 * α * (t * rodEval m j t) := by
      conv_lhs => rw [show α * (1 - 2 * t) * rodEval m j t =
        α * rodEval m j t - 2 * α * (t * rodEval m j t) by ring]
      rw [← h4]
    rw [h4']; ring
  rw [h1, hsplit, h2, h3, h5]
  simp only [rodCoeff, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [α]; ring
private noncomputable def rodFunc (m j : ℕ) (t : ℝ) : ℝ :=
  rodEval m j t * (t * (1 - t)) ^ ((m : ℝ) + 1 / 2 - (j : ℝ))
private lemma hasDerivAt_rodFunc (m j : ℕ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (rodFunc m j) (rodFunc m (j + 1) t) t := by
  have hpos : 0 < t * (1 - t) := mul_pos ht.1 (sub_pos.mpr ht.2)
  have hquad : HasDerivAt (fun s : ℝ => s * (1 - s)) (1 - 2 * t) t := by
    have h := (hasDerivAt_id t).mul ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
    refine h.congr_deriv ?_
    dsimp
    ring
  have hrp := hquad.rpow_const (p := (m : ℝ) + 1 / 2 - (j : ℝ)) (Or.inl hpos.ne')
  have hmul := (hasDerivAt_rodEval m j t).mul hrp
  refine hmul.congr_deriv ?_
  unfold rodFunc; rw [rodEval_recurrence]
  have hexp : (m : ℝ) + 1 / 2 - ((j + 1 : ℕ) : ℝ) = (m : ℝ) + 1 / 2 - (j : ℝ) - 1 := by
    push_cast; ring
  have hsplit : (t * (1 - t)) ^ ((m : ℝ) + 1 / 2 - (j : ℝ)) =
      (t * (1 - t)) * (t * (1 - t)) ^ ((m : ℝ) + 1 / 2 - (j : ℝ) - 1) := by
    have h1 := (rpow_add hpos 1 ((m : ℝ) + 1 / 2 - (j : ℝ) - 1)).symm; rw [rpow_one] at h1; rw [h1]
    congr 1
    ring
  rw [hexp, hsplit]; ring
private lemma continuousOn_rodFunc {m j : ℕ} (hj : j ≤ m) :
    ContinuousOn (rodFunc m j) (Icc 0 1) := by
  have hjr : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
  have hexp : 0 < (m : ℝ) + 1 / 2 - (j : ℝ) := by linarith
  unfold rodFunc
  exact (continuous_rodEval m j).continuousOn.mul
    ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
      fun _ _ => Or.inr hexp.le)
private lemma rodFunc_zero {m j : ℕ} (hj : j ≤ m) : rodFunc m j 0 = 0 := by
  have hjr : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
  unfold rodFunc; rw [zero_mul, zero_rpow (by linarith), mul_zero]
private lemma rodFunc_one {m j : ℕ} (hj : j ≤ m) : rodFunc m j 1 = 0 := by
  have hjr : (j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hj
  unfold rodFunc; rw [sub_self, mul_zero, zero_rpow (by linarith), mul_zero]
private lemma rodEval_one_sub (m : ℕ) :
    ∀ (j : ℕ) (t : ℝ), rodEval m j (1 - t) = (-1 : ℝ) ^ j * rodEval m j t
  | 0, _ => by simp [rodEval, rodCoeff]
  | j + 1, t => by
    have ih := rodEval_one_sub m j
    have hder : rodEvalDeriv m j (1 - t) = -((-1 : ℝ) ^ j * rodEvalDeriv m j t) := by
      have h1 : HasDerivAt (fun s : ℝ => rodEval m j (1 - s)) (-rodEvalDeriv m j (1 - t)) t := by
        have hc := (hasDerivAt_rodEval m j (1 - t)).comp t
          ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
        simpa [Function.comp_def] using hc
      have h2 : HasDerivAt (fun s : ℝ => (-1 : ℝ) ^ j * rodEval m j s)
          ((-1 : ℝ) ^ j * rodEvalDeriv m j t) t := (hasDerivAt_rodEval m j t).const_mul _
      have heq : (fun s : ℝ => rodEval m j (1 - s)) =
          fun s : ℝ => (-1 : ℝ) ^ j * rodEval m j s := funext ih
      rw [heq] at h1; linarith [h1.unique h2]
    rw [rodEval_recurrence, rodEval_recurrence, hder, ih t, pow_succ]; ring
private lemma rodFunc_one_sub (m j : ℕ) (t : ℝ) :
    rodFunc m j (1 - t) = (-1 : ℝ) ^ j * rodFunc m j t := by
  unfold rodFunc
  rw [rodEval_one_sub, show (1 - t) * (1 - (1 - t)) = t * (1 - t) by ring, mul_assoc]
private lemma rodFunc_bound (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Icc (0 : ℝ) 1,
      |rodFunc m m t| ≤ C * (t * (1 - t)) ^ ((1 : ℝ) / 2) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (continuous_rodEval m m).continuousOn
  refine ⟨max M 0 + 1, by positivity, fun t ht => ?_⟩
  unfold rodFunc
  have hexp : (m : ℝ) + 1 / 2 - (m : ℝ) = 1 / 2 := by ring
  have hnn : 0 ≤ t * (1 - t) := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  rw [hexp, abs_mul, abs_of_nonneg (rpow_nonneg hnn _)]
  refine mul_le_mul_of_nonneg_right ?_ (rpow_nonneg hnn _)
  have hb : |rodEval m m t| ≤ M := by simpa [norm_eq_abs] using hM t ht
  linarith [le_max_left M 0]
private lemma rodFunc_mellin_step {m j : ℕ} (hj : j < m) {b : ℝ}
    (hb : (j : ℝ) - (m : ℝ) - 1 / 2 < b) :
    ∫ t in Ioo (0 : ℝ) 1, t ^ b * rodFunc m (j + 1) t =
      -b * ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * rodFunc m j t := by
  have hjr : (j : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hj
  have hint_lhs : IntegrableOn (fun t : ℝ => t ^ b * rodFunc m (j + 1) t) (Ioo 0 1) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) (continuous_rodEval m (j + 1)).continuousOn
    set p : ℝ := (m : ℝ) + 1 / 2 - ((j + 1 : ℕ) : ℝ)
    have hp : 0 < p := by simp only [p]; push_cast; linarith
    have hbp : 0 < b + p + 1 := by simp only [p]; push_cast; linarith
    have hbeta := (integrableOn_beta_real hbp (by linarith : 0 < p + 1)).const_mul (max M 0)
    refine hbeta.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    · exact ((continuousOn_id.rpow_const fun x hx => Or.inl hx.1.ne').mul
        ((continuousOn_rodFunc hj).mono Ioo_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioo
    · unfold rodFunc
      rw [norm_eq_abs, abs_mul, abs_mul, mul_rpow ht.1.le (sub_pos.mpr ht.2).le,
        abs_mul, abs_of_pos (rpow_pos_of_pos ht.1 _), abs_of_pos (rpow_pos_of_pos ht.1 _),
        abs_of_pos (rpow_pos_of_pos (sub_pos.mpr ht.2) _)]
      have h1 : t ^ b * (|rodEval m (j + 1) t| * (t ^ p * (1 - t) ^ p)) =
          |rodEval m (j + 1) t| * ((t ^ b * t ^ p) * (1 - t) ^ p) := by ring
      rw [h1, ← rpow_add ht.1]
      have h2 : (t ^ (b + p) * (1 - t) ^ p) = t ^ (b + p + 1 - 1) * (1 - t) ^ (p + 1 - 1) := by
        congr 2 <;> ring
      rw [h2]
      have hMt : |rodEval m (j + 1) t| ≤ max M 0 := by
        have h0 := hM t ⟨ht.1.le, ht.2.le⟩; rw [norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right hMt
        (mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_pos.mpr ht.2).le _))
  have hint_rhs : IntegrableOn (fun t : ℝ => b * t ^ (b - 1) * rodFunc m j t) (Ioo 0 1) := by
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) (continuous_rodEval m j).continuousOn
    set p : ℝ := (m : ℝ) + 1 / 2 - (j : ℝ); have hp : 0 < p := by simp only [p]; linarith
    have hbp : 0 < b + p := by simp only [p]; linarith
    have hbeta := (integrableOn_beta_real hbp (by linarith : 0 < p + 1)).const_mul (|b| * max M 0)
    refine hbeta.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    · exact (((continuousOn_id.rpow_const fun x hx => Or.inl hx.1.ne').const_mul b).mul
        ((continuousOn_rodFunc hj.le).mono Ioo_subset_Icc_self)).aestronglyMeasurable
        measurableSet_Ioo
    · unfold rodFunc
      rw [norm_eq_abs, abs_mul, abs_mul, abs_mul,
        mul_rpow ht.1.le (sub_pos.mpr ht.2).le, abs_mul,
        abs_of_pos (rpow_pos_of_pos ht.1 _), abs_of_pos (rpow_pos_of_pos ht.1 _),
        abs_of_pos (rpow_pos_of_pos (sub_pos.mpr ht.2) _)]
      have h1 : |b| * t ^ (b - 1) * (|rodEval m j t| * (t ^ p * (1 - t) ^ p)) =
          (|b| * |rodEval m j t|) * ((t ^ (b - 1) * t ^ p) * (1 - t) ^ p) := by ring
      rw [h1, ← rpow_add ht.1]
      have h2 : t ^ (b - 1 + p) * (1 - t) ^ p = t ^ (b + p - 1) * (1 - t) ^ (p + 1 - 1) := by
        congr 2 <;> ring
      rw [h2]
      have hMt : |rodEval m j t| ≤ max M 0 := by
        have h0 := hM t ⟨ht.1.le, ht.2.le⟩; rw [norm_eq_abs] at h0; exact h0.trans (le_max_left _ _)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMt (abs_nonneg b))
        (mul_nonneg (rpow_nonneg ht.1.le _) (rpow_nonneg (sub_pos.mpr ht.2).le _))
  set G : ℝ → ℝ := fun s => if s ≤ 0 then 0 else s ^ b * rodFunc m j s
  have hG_eq : ∀ s ∈ Ioo (0 : ℝ) 1, G s = s ^ b * rodFunc m j s := fun s hs =>
    if_neg (not_le.mpr hs.1)
  have hprod_deriv : ∀ t ∈ Ioo (0 : ℝ) 1,
      HasDerivAt G (b * t ^ (b - 1) * rodFunc m j t + t ^ b * rodFunc m (j + 1) t) t := by
    intro t ht
    refine ((hasDerivAt_rpow_const (Or.inl ht.1.ne')).mul
      (hasDerivAt_rodFunc m j ht)).congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hG_eq s hs
  have hlim0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    set q : ℝ := b + ((m : ℝ) + 1 / 2 - (j : ℝ)); have hq : 0 < q := by simp only [q]; linarith
    set p : ℝ := (m : ℝ) + 1 / 2 - (j : ℝ); have hp : 0 < p := by simp only [p]; linarith
    have hcongr : G =ᶠ[𝓝[>] 0] fun s : ℝ => rodEval m j s * s ^ q * (1 - s) ^ p := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      rw [hG_eq s hs]; unfold rodFunc; rw [mul_rpow hs.1.le (sub_pos.mpr hs.2).le]; simp only [q, p]
      rw [rpow_add hs.1]; ring
    rw [tendsto_congr' hcongr]
    have hc : ContinuousAt (fun s : ℝ => rodEval m j s * s ^ q * (1 - s) ^ p) 0 :=
      (((continuous_rodEval m j).continuousAt.mul
        (continuousAt_rpow_const 0 q (Or.inr hq.le))).mul
        (((continuous_const.sub continuous_id).continuousAt).rpow_const (Or.inr hp.le)))
    have h0 : rodEval m j 0 * (0 : ℝ) ^ q * (1 - (0 : ℝ)) ^ p = 0 := by
      rw [zero_rpow hq.ne', mul_zero, zero_mul]
    have htr := hc.tendsto; rw [h0] at htr; exact htr.mono_left nhdsWithin_le_nhds
  have hlim1 : Tendsto G (𝓝[<] 1) (𝓝 0) := by
    have hcongr : G =ᶠ[𝓝[<] 1] fun s : ℝ => s ^ b * rodFunc m j s := by
      filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with s hs using hG_eq s hs
    rw [tendsto_congr' hcongr]
    have h1 : Tendsto (fun s : ℝ => s ^ b) (𝓝[<] 1) (𝓝 ((1 : ℝ) ^ b)) :=
      (continuousAt_rpow_const 1 b (Or.inl one_ne_zero)).continuousWithinAt
    have h2 : Tendsto (rodFunc m j) (𝓝[<] 1) (𝓝 0) := by
      rw [← rodFunc_one hj.le]
      exact ((continuousOn_rodFunc hj.le 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLT zero_lt_one))
    simpa using h1.mul h2
  have hcont0 : ContinuousWithinAt G (Ici 0) 0 :=
    (continuousWithinAt_Ioi_iff_Ici (f := G) (a := 0)).mp
      (by rwa [ContinuousWithinAt, show G 0 = 0 by simp [G]])
  have hcont1 : ContinuousWithinAt G (Iic 1) 1 :=
    (continuousWithinAt_Iio_iff_Iic (f := G) (a := 1)).mp
      (by rwa [ContinuousWithinAt, show G 1 = 0 by simp [G, rodFunc_one hj.le]])
  have hftc : ∫ t in (0 : ℝ)..1,
      (b * t ^ (b - 1) * rodFunc m j t + t ^ b * rodFunc m (j + 1) t) = G 1 - G 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one (fun x hx => by
        rcases eq_or_lt_of_le hx.1 with rfl | hx0
        · exact hcont0.mono Icc_subset_Ici_self
        · rcases eq_or_lt_of_le hx.2 with rfl | hx1
          · exact hcont1.mono Icc_subset_Iic_self
          · exact (hprod_deriv x ⟨hx0, hx1⟩).continuousAt.continuousWithinAt)
      hprod_deriv
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr (hint_rhs.add hint_lhs))
  have hG10 : G 1 - G 0 = 0 := by simp [G, rodFunc_one hj.le]
  rw [hG10, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_add hint_rhs hint_lhs] at hftc
  have hpull : ∫ t in Ioo (0 : ℝ) 1, b * t ^ (b - 1) * rodFunc m j t =
      b * ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * rodFunc m j t := by
    simp_rw [mul_assoc]
    exact integral_const_mul b _
  linarith
private lemma rodFunc_mellin (m : ℕ) {a : ℝ} (ha : 0 < a) :
    (-1 : ℝ) ^ (m + 1) * momentPoly (m + 1) a *
        (Gamma (a + 1 / 2) / Gamma (a + 2)) = -(1 / Gamma ((m : ℝ) + 3 / 2)) *
        ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * rodFunc m m t := by
  have hrec : ∀ r : ℕ, r ≤ m →
      ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1 - ((m - r : ℕ) : ℝ)) * rodFunc m r t =
        (∏ i ∈ Finset.Ico (m - r + 1) (m + 1), -(a - (i : ℝ))) *
          ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1 - (m : ℝ)) * rodFunc m 0 t := by
    intro r hr
    induction r with
    | zero =>
      simp
    | succ r ihr =>
      have hrl : r < m := Nat.lt_of_succ_le hr
      have hstep := rodFunc_mellin_step hrl (b := a - 1 - ((m - (r + 1) : ℕ) : ℝ)) (by
        rw [Nat.cast_sub hr]; push_cast; linarith)
      have hbsub : a - 1 - ((m - (r + 1) : ℕ) : ℝ) - 1 = a - 1 - ((m - r : ℕ) : ℝ) := by
        rw [Nat.cast_sub hr, Nat.cast_sub hrl.le]; push_cast; ring
      have hbfac : -(a - 1 - ((m - (r + 1) : ℕ) : ℝ)) = -(a - ((m - r : ℕ) : ℝ)) := by
        rw [Nat.cast_sub hr, Nat.cast_sub hrl.le]; push_cast; ring
      rw [hstep, hbsub, hbfac, ihr hrl.le, ← mul_assoc]
      congr 1
      have hmr : m - (r + 1) + 1 = m - r := by omega
      have hmem : m - r ∈ Finset.Ico (m - r) (m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [hmr, ← Finset.mul_prod_erase _ _ hmem]
      have hset : (Finset.Ico (m - r) (m + 1)).erase (m - r) = Finset.Ico (m - r + 1) (m + 1) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hset]
  have hm := hrec m le_rfl
  simp only [Nat.sub_self, Nat.cast_zero, sub_zero, zero_add] at hm
  have hbase : ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1 - (m : ℝ)) * rodFunc m 0 t =
      Gamma (a + 1 / 2) * Gamma ((m : ℝ) + 3 / 2) / Gamma (a + (m : ℝ) + 2) := by
    have hcongr : ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1 - (m : ℝ)) * rodFunc m 0 t =
        ∫ t in Ioo (0 : ℝ) 1, t ^ (a + 1 / 2 - 1) * (1 - t) ^ ((m : ℝ) + 3 / 2 - 1) := by
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
      have hrf : rodFunc m 0 t = (t * (1 - t)) ^ ((m : ℝ) + 1 / 2) := by
        simp [rodFunc, rodEval, rodCoeff]
      rw [hrf, mul_rpow ht.1.le (sub_pos.mpr ht.2).le, ← mul_assoc, ← rpow_add ht.1]
      congr 2 <;> ring
    rw [hcongr, real_beta_integral (by linarith) (by positivity)]
    congr 2
    ring
  have hpoch : ∀ n : ℕ, Gamma (a + (n : ℝ) + 2) =
        (∏ j ∈ Finset.Ico 1 (n + 1), (a + (j : ℝ) + 1)) * Gamma (a + 2) := by
    intro n
    induction n with
    | zero => simp
    | succ n ihn =>
      have harg : a + ((n + 1 : ℕ) : ℝ) + 2 = (a + (n : ℝ) + 2) + 1 := by push_cast; ring
      have hpos : 0 < a + (n : ℝ) + 2 := by positivity
      rw [harg, Gamma_add_one hpos.ne', ihn, Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1)]
      push_cast; ring
  have hprod_neg : (∏ i ∈ Finset.Ico 1 (m + 1), -(a - (i : ℝ))) =
      (-1 : ℝ) ^ m * ∏ i ∈ Finset.Ico 1 (m + 1), (a - (i : ℝ)) := by
    have : (∏ i ∈ Finset.Ico 1 (m + 1), (-1 : ℝ) * (a - (i : ℝ))) =
        (∏ _i ∈ Finset.Ico 1 (m + 1), (-1 : ℝ)) *
          ∏ i ∈ Finset.Ico 1 (m + 1), (a - (i : ℝ)) := Finset.prod_mul_distrib
    simpa [Finset.prod_const, Nat.add_sub_cancel] using this
  have hGm : 0 < Gamma ((m : ℝ) + 3 / 2) := Gamma_pos_of_pos (by positivity)
  have hGa2 : 0 < Gamma (a + 2) := Gamma_pos_of_pos (by linarith)
  have hden : 0 < ∏ j ∈ Finset.Ico 1 (m + 1), (a + (j : ℝ) + 1) :=
    Finset.prod_pos fun j _ => by positivity
  rw [hm, hbase, hpoch m, hprod_neg]; unfold momentPoly; rw [Finset.prod_div_distrib]
  have hsign : (-1 : ℝ) ^ (m + 1) = -((-1 : ℝ) ^ m) := by rw [pow_succ]; ring
  rw [hsign]; field_simp [hGm.ne', hGa2.ne', hden.ne']
private lemma rodFunc_cauchy_kernel (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioo (0 : ℝ) 1, (t + r)⁻¹ * rodFunc m m t = (m.factorial : ℝ) *
        ∫ t in Ioo (0 : ℝ) 1, (t * (1 - t)) ^ ((m : ℝ) + 1 / 2) / (t + r) ^ (m + 1) := by
  have hstep : ∀ (j s : ℕ), j < m →
      ∫ t in Ioo (0 : ℝ) 1, ((t + r) ^ (s + 1))⁻¹ * rodFunc m (j + 1) t = ((s + 1 : ℕ) : ℝ) *
          ∫ t in Ioo (0 : ℝ) 1, ((t + r) ^ (s + 2))⁻¹ * rodFunc m j t := by
    intro j s hj
    have hcu : ContinuousOn (fun t : ℝ => ((t + r) ^ (s + 1))⁻¹) (uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact ((continuousOn_id.add continuousOn_const).pow (s + 1)).inv₀
        fun t ht => pow_ne_zero _ (by dsimp; linarith [ht.1])
    have hcv : ContinuousOn (rodFunc m j) (uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_rodFunc hj.le
    have hdu : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1), HasDerivAt (fun x : ℝ => ((x + r) ^ (s + 1))⁻¹)
          (-(((s + 1 : ℕ) : ℝ) * ((t + r) ^ (s + 2))⁻¹)) t := by
      intro t ht; rw [min_eq_left zero_le_one] at ht
      have htr : 0 < t + r := by linarith [ht.1]
      have h1 : HasDerivAt (fun x : ℝ => (x + r) ^ (s + 1))
          (((s + 1 : ℕ) : ℝ) * (t + r) ^ s) t := by
        have hp := ((hasDerivAt_id t).add (hasDerivAt_const t r)).pow (s + 1)
        refine hp.congr_deriv ?_
        simp
      refine (h1.inv (pow_ne_zero _ htr.ne')).congr_deriv ?_
      have htr1 : (t + r) ^ (s + 1) = (t + r) ^ s * (t + r) := pow_succ _ _
      have htr2 : (t + r) ^ (s + 2) = (t + r) ^ s * (t + r) ^ 2 := by ring
      rw [htr1, htr2]; field_simp [htr.ne']
    have hdv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max 0 1),
        HasDerivAt (rodFunc m j) (rodFunc m (j + 1) t) t := by
      rw [min_eq_left zero_le_one, max_eq_right zero_le_one]
      exact fun t ht => hasDerivAt_rodFunc m j ht
    have hiu : IntervalIntegrable
        (fun t : ℝ => -(((s + 1 : ℕ) : ℝ) * ((t + r) ^ (s + 2))⁻¹)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      exact (continuousOn_const.mul (((continuousOn_id.add continuousOn_const).pow (s + 2)).inv₀
        fun t ht => pow_ne_zero _ (by dsimp; linarith [ht.1]))).neg
    have hiv : IntervalIntegrable (rodFunc m (j + 1)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]; exact continuousOn_rodFunc hj
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hcu hcv hdu hdv hiu hiv
    rw [rodFunc_one hj.le, rodFunc_zero hj.le, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one, hibp]
    simp_rw [neg_mul, intervalIntegral.integral_neg, neg_neg, mul_assoc,
      intervalIntegral.integral_const_mul, integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo]
  have hrec : ∀ d : ℕ, d ≤ m → ∫ t in Ioo (0 : ℝ) 1, ((t + r) ^ (m - d + 1))⁻¹ * rodFunc m d t =
        (∏ i ∈ Finset.Ico (m - d + 1) (m + 1), (i : ℝ)) *
          ∫ t in Ioo (0 : ℝ) 1, ((t + r) ^ (m + 1))⁻¹ * rodFunc m 0 t := by
    intro d hd
    induction d with
    | zero => simp
    | succ d ihd =>
      have hdl : d < m := Nat.lt_of_succ_le hd
      rw [hstep d (m - (d + 1)) hdl, show m - (d + 1) + 2 = m - d + 1 by omega,
        ihd hdl.le, ← mul_assoc]
      congr 1
      have h1 : m - (d + 1) + 1 = m - d := by omega
      have hmem : m - d ∈ Finset.Ico (m - d) (m + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      rw [h1, ← Finset.mul_prod_erase _ _ hmem]
      have hset : (Finset.Ico (m - d) (m + 1)).erase (m - d) = Finset.Ico (m - d + 1) (m + 1) := by
        ext x; simp only [Finset.mem_erase, Finset.mem_Ico]; omega
      rw [hset]
  have hm := hrec m le_rfl
  simp only [Nat.sub_self, zero_add, pow_one] at hm
  have hfac : (∏ i ∈ Finset.Ico 1 (m + 1), (i : ℝ)) = (m.factorial : ℝ) := by
    clear hm hrec hstep
    induction m with
    | zero => simp
    | succ n ihn =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ihn, Nat.factorial_succ]; push_cast; ring
  rw [hm, hfac]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ => ?_
  unfold rodFunc rodEval rodCoeff; simp [div_eq_mul_inv, mul_comm]
private lemma rodFunc_cauchy_kernel_sub (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioo (0 : ℝ) 1, (1 + r - t)⁻¹ * rodFunc m m t = (-1 : ℝ) ^ m * (m.factorial : ℝ) *
        ∫ t in Ioo (0 : ℝ) 1, (t * (1 - t)) ^ ((m : ℝ) + 1 / 2) / (t + r) ^ (m + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_of_le zero_le_one]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => (1 + r - t)⁻¹ * rodFunc m m t) (1 : ℝ) (a := 0) (b := 1)
  rw [sub_self, sub_zero] at hsub; rw [← hsub]
  have hcongr : ∫ t in (0 : ℝ)..1, (1 + r - (1 - t))⁻¹ * rodFunc m m (1 - t) =
      (-1 : ℝ) ^ m * ∫ t in (0 : ℝ)..1, (t + r)⁻¹ * rodFunc m m t := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [show 1 + r - (1 - t) = t + r by ring, rodFunc_one_sub]; ring
  rw [hcongr, integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    rodFunc_cauchy_kernel m hr, mul_assoc]
private lemma mellin_log_kernel {α t : ℝ} (_hα0 : 0 < α) (hα1 : α < 1) (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun a : ℝ => a ^ (-α) * t ^ (a - 1)) (Ioi 0) ∧
      ∫ a in Ioi (0 : ℝ), a ^ (-α) * t ^ (a - 1) = Gamma (1 - α) * (t⁻¹ * (-log t) ^ (α - 1)) := by
  set L : ℝ := -log t; have hL : 0 < L := neg_pos.mpr (log_neg ht.1 ht.2)
  have hrew : ∀ a ∈ Ioi (0 : ℝ), a ^ (-α) * t ^ (a - 1) = t⁻¹ * (a ^ (-α) * exp (-L * a)) := by
    intro a _
    rw [rpow_sub ht.1, rpow_one, div_eq_mul_inv, rpow_def_of_pos ht.1,
      show log t * a = -L * a by simp only [L]; ring]
    ring
  have hgam := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := -α) (b := L)
    zero_lt_one (by linarith) hL
  have hgam' : ∫ a in Ioi (0 : ℝ), a ^ (-α) * exp (-L * a) = L ^ (α - 1) * Gamma (1 - α) := by
    have hcongr : ∫ a in Ioi (0 : ℝ), a ^ (-α) * exp (-L * a) =
        ∫ a in Ioi (0 : ℝ), a ^ (-α) * exp (-L * a ^ (1 : ℝ)) :=
      setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => by rw [rpow_one]
    rw [hcongr, hgam, show (1 : ℝ) / 1 = 1 by norm_num, mul_one,
      show -(-α + 1) / (1 : ℝ) = α - 1 by ring, show (-α + 1) / (1 : ℝ) = 1 - α by ring]
  have hint0 : IntegrableOn (fun a : ℝ => a ^ (-α) * exp (-L * a)) (Ioi 0) := by
    have hpos_int : 0 < L ^ (α - 1) * Gamma (1 - α) :=
      mul_pos (rpow_pos_of_pos hL _) (Gamma_pos_of_pos (by linarith))
    by_contra hni
    rw [integral_undef hni] at hgam'; exact hpos_int.ne' hgam'.symm
  have hint : IntegrableOn (fun a : ℝ => a ^ (-α) * t ^ (a - 1)) (Ioi 0) :=
    IntegrableOn.congr_fun (hint0.const_mul t⁻¹) (fun a ha => (hrew a ha).symm) measurableSet_Ioi
  refine ⟨hint, ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hrew, integral_const_mul, hgam']; ring
private lemma integrableOn_log_weight_half {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IntegrableOn (fun t : ℝ => t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2))
      (Ioo 0 1) := by
  have h1 : IntegrableOn (fun t : ℝ => t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2))
      (Ioo 0 (1 / 2)) := by
    have hbd : IntegrableOn (fun t : ℝ => (log 2) ^ (α - 1) * t ^ (-(1 : ℝ) / 2))
        (Ioo 0 (1 / 2)) := by
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]
      exact ((intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1 / 2)
        (by norm_num)).const_mul _).1
    refine hbd.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    · refine (((continuousOn_id.inv₀ fun x hx => hx.1.ne').mul
        ((Real.continuousOn_log.mono fun x hx => hx.1.ne').neg.rpow_const
          fun x hx => Or.inl (neg_pos.mpr (log_neg hx.1 (by linarith [hx.2]))).ne')).mul
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
          fun _ _ => Or.inr (by positivity))).aestronglyMeasurable measurableSet_Ioo
    · have hlog : log 2 ≤ -log t := by
        have hlt : log t ≤ log (1 / 2) := log_le_log ht.1 ht.2.le
        rw [one_div, log_inv] at hlt; linarith
      have hl2 : 0 < log 2 := log_pos (by norm_num)
      have hlogp : (-log t) ^ (α - 1) ≤ (log 2) ^ (α - 1) :=
        rpow_le_rpow_of_nonpos hl2 hlog (by linarith)
      have hnn : 0 ≤ t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr ht.1.le)
          (rpow_nonneg (lt_of_lt_of_le hl2 hlog).le _))
          (rpow_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) _)
      rw [norm_of_nonneg hnn, mul_rpow ht.1.le (by linarith [ht.2])]
      have htpow : t⁻¹ * t ^ ((1 : ℝ) / 2) = t ^ (-(1 : ℝ) / 2) := by
        rw [← rpow_neg_one, ← rpow_add ht.1]; norm_num
      have h1t : (1 - t) ^ ((1 : ℝ) / 2) ≤ 1 :=
        (rpow_le_rpow (by linarith [ht.2]) (by linarith [ht.1]) (by norm_num)).trans
          (one_rpow _).le
      calc t⁻¹ * (-log t) ^ (α - 1) * (t ^ ((1 : ℝ) / 2) * (1 - t) ^ ((1 : ℝ) / 2))
            = (-log t) ^ (α - 1) * (t⁻¹ * t ^ ((1 : ℝ) / 2)) * (1 - t) ^ ((1 : ℝ) / 2) := by ring
        _ = (-log t) ^ (α - 1) * t ^ (-(1 : ℝ) / 2) * (1 - t) ^ ((1 : ℝ) / 2) := by
              rw [htpow]
        _ ≤ (log 2) ^ (α - 1) * t ^ (-(1 : ℝ) / 2) * 1 := by
              refine mul_le_mul (mul_le_mul_of_nonneg_right hlogp (rpow_nonneg ht.1.le _)) h1t
                (rpow_nonneg (by linarith [ht.2]) _)
                (mul_nonneg (rpow_nonneg hl2.le _) (rpow_nonneg ht.1.le _))
        _ = (log 2) ^ (α - 1) * t ^ (-(1 : ℝ) / 2) := mul_one _
  have h2 : IntegrableOn (fun t : ℝ => t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2))
      (Ioo (1 / 2) 1) := by
    have hbd : IntegrableOn (fun t : ℝ => 2 * (1 - t) ^ (α - 1 / 2)) (Ioo (1 / 2) 1) := by
      have hr : IntervalIntegrable (fun s : ℝ => s ^ (α - 1 / 2)) volume 0 (1 / 2) :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      have hc : IntervalIntegrable (fun t : ℝ => (1 - t) ^ (α - 1 / 2)) volume (1 / 2) 1 := by
        have h' := (hr.comp_sub_left (c := (1 : ℝ))).symm
        rwa [sub_zero, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h'
      rw [← integrableOn_Ioc_iff_integrableOn_Ioo]; exact (hc.const_mul 2).1
    refine hbd.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
    · refine (((continuousOn_id.inv₀ fun x (hx : x ∈ Ioo (1 / 2 : ℝ) 1) =>
        (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx.1).ne').mul
        ((Real.continuousOn_log.mono fun x (hx : x ∈ Ioo (1 / 2 : ℝ) 1) =>
          (lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hx.1).ne').neg.rpow_const
          fun x (hx : x ∈ Ioo (1 / 2 : ℝ) 1) => Or.inl (neg_pos.mpr
            (log_neg (by linarith [hx.1]) hx.2)).ne')).mul
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).rpow_const
          fun _ _ => Or.inr (by positivity))).aestronglyMeasurable measurableSet_Ioo
    · have h1t : 0 < 1 - t := sub_pos.mpr ht.2
      have htp : 0 < t := by linarith [ht.1]
      have hlog : 1 - t ≤ -log t := by linarith [log_le_sub_one_of_pos htp]
      have hlogp : (-log t) ^ (α - 1) ≤ (1 - t) ^ (α - 1) :=
        rpow_le_rpow_of_nonpos h1t hlog (by linarith)
      have hnn : 0 ≤ t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2) :=
        mul_nonneg (mul_nonneg (inv_nonneg.mpr htp.le)
          (rpow_nonneg (lt_of_lt_of_le h1t hlog).le _))
          (rpow_nonneg (mul_nonneg htp.le h1t.le) _)
      rw [norm_of_nonneg hnn, mul_rpow htp.le h1t.le]
      have hinv : t⁻¹ ≤ 2 := by rw [← one_div]; exact (div_le_iff₀ htp).mpr (by linarith [ht.1])
      have hth : t ^ ((1 : ℝ) / 2) ≤ 1 :=
        (rpow_le_rpow htp.le ht.2.le (by norm_num)).trans (one_rpow _).le
      have hcomb : (1 - t) ^ (α - 1) * (1 - t) ^ ((1 : ℝ) / 2) = (1 - t) ^ (α - 1 / 2) := by
        rw [← rpow_add h1t]
        congr 1
        ring
      calc t⁻¹ * (-log t) ^ (α - 1) * (t ^ ((1 : ℝ) / 2) * (1 - t) ^ ((1 : ℝ) / 2))
            = (t⁻¹ * t ^ ((1 : ℝ) / 2)) * ((-log t) ^ (α - 1) * (1 - t) ^ ((1 : ℝ) / 2)) := by ring
        _ ≤ (2 * 1) * ((1 - t) ^ (α - 1) * (1 - t) ^ ((1 : ℝ) / 2)) := by
              refine mul_le_mul (mul_le_mul hinv hth (rpow_nonneg htp.le _) zero_le_two)
                (mul_le_mul_of_nonneg_right hlogp (rpow_nonneg h1t.le _))
                (mul_nonneg (rpow_nonneg (lt_of_lt_of_le h1t hlog).le _)
                  (rpow_nonneg h1t.le _)) (by norm_num)
        _ = 2 * (1 - t) ^ (α - 1 / 2) := by rw [mul_one, hcomb]
  have h1' : IntegrableOn (fun t : ℝ => t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2))
      (Ioc 0 (1 / 2)) := by rwa [integrableOn_Ioc_iff_integrableOn_Ioo]
  refine (h1'.union h2).mono_set fun t ht => ?_
  rcases le_or_gt t (1 / 2) with hle | hgt
  · exact Or.inl ⟨ht.1, hle⟩
  · exact Or.inr ⟨hgt, ht.2⟩
private lemma gammaMoment_eq_rodFunc_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    (-1 : ℝ) ^ (m + 1) * gammaMoment α (m + 1) = -(2 ^ (-α) * Gamma (1 - α) /
          (sqrt π * Gamma ((m : ℝ) + 3 / 2))) *
        ∫ t in Ioo (0 : ℝ) 1, t⁻¹ * (-log t) ^ (α - 1) * rodFunc m m t := by
  unfold gammaMoment; rw [← integral_const_mul]
  have hrew : ∫ a in Ioi (0 : ℝ), (-1 : ℝ) ^ (m + 1) * (momentPoly (m + 1) a * gammaWeight α a) =
      -(2 ^ (-α) / (sqrt π * Gamma ((m : ℝ) + 3 / 2))) * ∫ a in Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1,
          a ^ (-α) * t ^ (a - 1) * rodFunc m m t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun a (ha : 0 < a) => ?_
    rw [(gammaWeight_eq_legendre α ha).1]
    have hrod := rodFunc_mellin m ha
    have hpull : ∫ t in Ioo (0 : ℝ) 1, a ^ (-α) * t ^ (a - 1) * rodFunc m m t =
        a ^ (-α) * ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * rodFunc m m t := by
      simp_rw [mul_assoc]
      exact integral_const_mul _ _
    rw [hpull]
    calc (-1 : ℝ) ^ (m + 1) * (momentPoly (m + 1) a * (2 ^ (-α) / sqrt π * a ^ (-α) *
            (Gamma (a + 1 / 2) / Gamma (a + 2))))
          = 2 ^ (-α) / sqrt π * a ^ (-α) * ((-1 : ℝ) ^ (m + 1) * momentPoly (m + 1) a *
                (Gamma (a + 1 / 2) / Gamma (a + 2))) := by ring
      _ = 2 ^ (-α) / sqrt π * a ^ (-α) * (-(1 / Gamma ((m : ℝ) + 3 / 2)) *
              ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * rodFunc m m t) := by rw [hrod]
      _ = -(2 ^ (-α) / (sqrt π * Gamma ((m : ℝ) + 3 / 2))) *
            (a ^ (-α) * ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * rodFunc m m t) := by ring
  rw [hrew]; obtain ⟨C, _, hC⟩ := rodFunc_bound m
  have hprod_int : Integrable (fun p : ℝ × ℝ => p.1 ^ (-α) * p.2 ^ (p.1 - 1) * rodFunc m m p.2)
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
    have hmeas : AEStronglyMeasurable
        (fun p : ℝ × ℝ => p.1 ^ (-α) * p.2 ^ (p.1 - 1) * rodFunc m m p.2)
        ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioi.prod measurableSet_Ioo)
      refine ((ContinuousOn.rpow_const continuousOn_fst fun p hp => Or.inl hp.1.ne').mul ?_).mul
        ((continuousOn_rodFunc le_rfl).comp continuousOn_snd fun p hp => ⟨hp.2.1.le, hp.2.2.le⟩)
      exact ContinuousOn.rpow continuousOn_snd (continuousOn_fst.sub continuousOn_const)
        fun p hp => Or.inl hp.2.1.ne'
    rw [integrable_prod_iff' hmeas]
    refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_, ?_⟩
    · exact (mellin_log_kernel hα0 hα1 ht).1.mul_const (rodFunc m m t)
    · have hbd := (integrableOn_log_weight_half hα0 hα1).const_mul (Gamma (1 - α) * C)
      refine hbd.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
      · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
        have hce : ∀ x ∈ Ioo (0 : ℝ) 1,
            ∫ a in Ioi (0 : ℝ), ‖a ^ (-α) * x ^ (a - 1) * rodFunc m m x‖ =
              Gamma (1 - α) * (x⁻¹ * (-log x) ^ (α - 1)) * |rodFunc m m x| := by
          intro x hx
          have h1 : ∀ a ∈ Ioi (0 : ℝ), ‖a ^ (-α) * x ^ (a - 1) * rodFunc m m x‖ =
                (a ^ (-α) * x ^ (a - 1)) * |rodFunc m m x| := fun a (ha : 0 < a) => by
            rw [norm_eq_abs, abs_mul, abs_of_pos (mul_pos (rpow_pos_of_pos ha _)
              (rpow_pos_of_pos hx.1 _))]
          rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_mul_const,
            (mellin_log_kernel hα0 hα1 hx).2]
        refine ContinuousOn.congr ?_ hce
        exact ((((continuousOn_id.inv₀ fun x hx => hx.1.ne').mul
          ((Real.continuousOn_log.mono fun x hx => hx.1.ne').neg.rpow_const fun x hx =>
            Or.inl (neg_pos.mpr (log_neg hx.1 hx.2)).ne')).const_mul _).mul
          ((continuousOn_rodFunc le_rfl).mono Ioo_subset_Icc_self).abs)
      · have h1 : ∀ a ∈ Ioi (0 : ℝ), ‖a ^ (-α) * t ^ (a - 1) * rodFunc m m t‖ =
              (a ^ (-α) * t ^ (a - 1)) * |rodFunc m m t| := fun a (ha : 0 < a) => by
          rw [norm_eq_abs, abs_mul, abs_of_pos (mul_pos (rpow_pos_of_pos ha _)
            (rpow_pos_of_pos ht.1 _))]
        rw [setIntegral_congr_fun measurableSet_Ioi h1, integral_mul_const,
          (mellin_log_kernel hα0 hα1 ht).2]
        have hgpos : 0 < Gamma (1 - α) := Gamma_pos_of_pos (by linarith)
        have hwpos : 0 < t⁻¹ * (-log t) ^ (α - 1) :=
          mul_pos (inv_pos.mpr ht.1) (rpow_pos_of_pos (neg_pos.mpr (log_neg ht.1 ht.2)) _)
        rw [norm_of_nonneg (by positivity)]
        calc Gamma (1 - α) * (t⁻¹ * (-log t) ^ (α - 1)) * |rodFunc m m t|
              ≤ Gamma (1 - α) * (t⁻¹ * (-log t) ^ (α - 1)) * (C * (t * (1 - t)) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul_of_nonneg_left (hC t ⟨ht.1.le, ht.2.le⟩) (by positivity)
          _ = Gamma (1 - α) * C *
                (t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2)) := by ring
  have hswap : ∫ a in Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1,
      a ^ (-α) * t ^ (a - 1) * rodFunc m m t = ∫ t in Ioo (0 : ℝ) 1, ∫ a in Ioi (0 : ℝ),
        a ^ (-α) * t ^ (a - 1) * rodFunc m m t := integral_integral_swap hprod_int
  rw [hswap]
  have heval : ∫ t in Ioo (0 : ℝ) 1, ∫ a in Ioi (0 : ℝ),
      a ^ (-α) * t ^ (a - 1) * rodFunc m m t = Gamma (1 - α) *
        ∫ t in Ioo (0 : ℝ) 1, t⁻¹ * (-log t) ^ (α - 1) * rodFunc m m t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [integral_mul_const, (mellin_log_kernel hα0 hα1 ht).2, mul_assoc]
  rw [heval]; ring

/-! ### Part 2: Elementary evaluation of the Poisson-Beta kernel -/
private lemma poisson_sin_integral (m : ℕ) {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∫ φ in (0 : ℝ)..Real.pi, (sin φ ^ 2 / (1 - 2 * q * cos φ + q ^ 2)) ^ (m + 1) =
      ∫ ψ in (0 : ℝ)..Real.pi, sin ψ ^ (2 * m + 2) := by
  set Φ : ℝ → ℝ := fun ψ => ψ - arcsin (q * sin ψ)
  set Φ' : ℝ → ℝ := fun ψ => 1 - q * cos ψ / sqrt (1 - (q * sin ψ) ^ 2)
  have hqsin : ∀ ψ : ℝ, |q * sin ψ| < 1 := fun ψ => by
    rw [abs_mul, abs_of_pos hq0]
    calc q * |sin ψ| ≤ q * 1 := mul_le_mul_of_nonneg_left (abs_sin_le_one ψ) hq0.le
      _ = q := mul_one q
      _ < 1 := hq1
  have hsq_pos : ∀ ψ : ℝ, 0 < 1 - (q * sin ψ) ^ 2 := fun ψ => by
    have h1 := neg_lt_of_abs_lt (hqsin ψ); have h2 := lt_of_abs_lt (hqsin ψ)
    nlinarith
  have hdΦ : ∀ ψ : ℝ, HasDerivAt Φ (Φ' ψ) ψ := fun ψ => by
    have h1 : HasDerivAt (fun s => q * sin s) (q * cos ψ) ψ := (hasDerivAt_sin ψ).const_mul q
    have h2 : HasDerivAt (fun s => arcsin (q * sin s))
        (q * cos ψ / sqrt (1 - (q * sin ψ) ^ 2)) ψ := by
      have ha := (hasDerivAt_arcsin (ne_of_lt (neg_lt_of_abs_lt (hqsin ψ))).symm
        (ne_of_lt (lt_of_abs_lt (hqsin ψ)))).comp ψ h1
      refine ha.congr_deriv ?_
      ring
    exact (hasDerivAt_id ψ).sub h2
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦπ : Φ π = π := by simp [Φ]
  have hden_pos : ∀ φ : ℝ, 0 < 1 - 2 * q * cos φ + q ^ 2 := fun φ => by
    nlinarith only [cos_le_one φ, sq_pos_of_ne_zero (sub_ne_zero.mpr hq1.ne), hq0]
  set F : ℝ → ℝ := fun φ => (sin φ ^ 2 / (1 - 2 * q * cos φ + q ^ 2)) ^ (m + 1)
  have hcontF : Continuous F := ((continuous_sin.pow 2).div
      (((continuous_const.sub (continuous_const.mul continuous_cos)).add continuous_const))
      fun φ => (hden_pos φ).ne').pow (m + 1)
  have hcontΦ' : Continuous Φ' :=
    continuous_const.sub ((continuous_const.mul continuous_cos).div
      ((continuous_const.sub ((continuous_const.mul continuous_sin).pow 2)).sqrt)
      fun ψ => (sqrt_pos.mpr (hsq_pos ψ)).ne')
  have hsub := intervalIntegral.integral_comp_mul_deriv (f := Φ) (f' := Φ') (g := F)
    (a := 0) (b := π) (fun ψ _ => hdΦ ψ) hcontΦ'.continuousOn hcontF
  rw [hΦ0, hΦπ] at hsub; rw [← hsub]; change ∫ ψ in (0 : ℝ)..Real.pi, F (Φ ψ) * Φ' ψ = _
  have halg : ∀ ψ : ℝ, F (Φ ψ) = sin ψ ^ (2 * m + 2) := by
    intro ψ; set δ : ℝ := arcsin (q * sin ψ)
    have hsinδ : sin δ = q * sin ψ :=
      sin_arcsin (neg_le_of_abs_le (hqsin ψ).le) (le_of_abs_le (hqsin ψ).le)
    have hcosδ : cos δ = sqrt (1 - (q * sin ψ) ^ 2) := cos_arcsin _
    have hcosδ2 : cos δ ^ 2 = 1 - q ^ 2 * sin ψ ^ 2 := by rw [hcosδ, sq_sqrt (hsq_pos ψ).le]; ring
    have hsφ : sin (Φ ψ) = sin ψ * (cos δ - q * cos ψ) := by
      change sin (ψ - δ) = _; rw [sin_sub, hsinδ]; ring
    have hcφ : cos (Φ ψ) = cos ψ * cos δ + q * sin ψ ^ 2 := by
      change cos (ψ - δ) = _; rw [cos_sub, hsinδ]; ring
    have hden_eq : 1 - 2 * q * cos (Φ ψ) + q ^ 2 = (cos δ - q * cos ψ) ^ 2 := by
      have hsc : sin ψ ^ 2 + cos ψ ^ 2 = 1 := sin_sq_add_cos_sq ψ
      calc 1 - 2 * q * cos (Φ ψ) + q ^ 2
            = 1 - 2 * q * (cos ψ * cos δ + q * sin ψ ^ 2) + q ^ 2 := by rw [hcφ]
        _ = (1 - q ^ 2 * sin ψ ^ 2) - 2 * q * cos ψ * cos δ + q ^ 2 * (1 - sin ψ ^ 2) := by ring
        _ = cos δ ^ 2 - 2 * q * cos ψ * cos δ + q ^ 2 * cos ψ ^ 2 := by
              rw [hcosδ2, show 1 - sin ψ ^ 2 = cos ψ ^ 2 by linarith]
        _ = (cos δ - q * cos ψ) ^ 2 := by ring
    have hfac_ne : (cos δ - q * cos ψ) ^ 2 ≠ 0 := by rw [← hden_eq]; exact (hden_pos (Φ ψ)).ne'
    have hbase : sin (Φ ψ) ^ 2 / (1 - 2 * q * cos (Φ ψ) + q ^ 2) = sin ψ ^ 2 := by
      rw [hsφ, hden_eq, mul_pow, mul_div_cancel_right₀ _ hfac_ne]
    simp only [F, hbase, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
  have hcongr : ∫ ψ in (0 : ℝ)..Real.pi, F (Φ ψ) * Φ' ψ =
      (∫ ψ in (0 : ℝ)..Real.pi, sin ψ ^ (2 * m + 2)) - ∫ ψ in (0 : ℝ)..Real.pi,
          sin ψ ^ (2 * m + 2) * (q * cos ψ / sqrt (1 - (q * sin ψ) ^ 2)) := by
    have hi1 : IntervalIntegrable (fun ψ => sin ψ ^ (2 * m + 2)) volume 0 π :=
      (continuous_sin.pow _).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun ψ => sin ψ ^ (2 * m + 2) * (q * cos ψ / sqrt (1 - (q * sin ψ) ^ 2))) volume 0 π :=
      ((continuous_sin.pow _).mul ((continuous_const.mul continuous_cos).div
        ((continuous_const.sub ((continuous_const.mul continuous_sin).pow 2)).sqrt)
        fun ψ => (sqrt_pos.mpr (hsq_pos ψ)).ne')).intervalIntegrable _ _
    rw [← integral_sub hi1 hi2]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    rw [halg ψ]; simp only [Φ']; ring
  rw [hcongr]
  set G : ℝ → ℝ := fun ψ => sin ψ ^ (2 * m + 2) * (q * cos ψ / sqrt (1 - (q * sin ψ) ^ 2))
  have hodd : ∫ ψ in (0 : ℝ)..Real.pi, G ψ = 0 := by
    have href := intervalIntegral.integral_comp_sub_left G π (a := 0) (b := π)
    rw [sub_self, sub_zero] at href
    have hneg : ∫ ψ in (0 : ℝ)..Real.pi, G (π - ψ) = -∫ ψ in (0 : ℝ)..Real.pi, G ψ := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun ψ _ => ?_
      simp only [G, sin_pi_sub, cos_pi_sub]; ring
    linarith
  change _ - ∫ ψ in (0 : ℝ)..Real.pi, G ψ = _; rw [hodd, sub_zero]
private lemma poisson_beta_kernel (m : ℕ) {r : ℝ} (hr : 0 < r) :
    ∫ t in Ioo (0 : ℝ) 1, (t * (1 - t)) ^ ((m : ℝ) + 1 / 2) / (t + r) ^ (m + 1) =
      sqrt π * Gamma ((m : ℝ) + 3 / 2) / ((m + 1).factorial : ℝ) *
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) := by
  set q : ℝ := (sqrt (1 + r) - sqrt r) ^ 2
  have hprod_sq : (sqrt (1 + r) - sqrt r) * (sqrt (1 + r) + sqrt r) = 1 := by
    rw [mul_comm, ← sq_sub_sq, sq_sqrt (by linarith : (0 : ℝ) ≤ 1 + r), sq_sqrt hr.le]; ring
  have hdiff_pos : 0 < sqrt (1 + r) - sqrt r := sub_pos.mpr (sqrt_lt_sqrt hr.le (by linarith))
  have hdiff_lt : sqrt (1 + r) - sqrt r < 1 := by
    have h1 : 1 < sqrt (1 + r) := by
      calc (1 : ℝ) = sqrt 1 := sqrt_one.symm
        _ < sqrt (1 + r) := sqrt_lt_sqrt zero_le_one (by linarith)
    have hsum : 1 < sqrt (1 + r) + sqrt r := by linarith [sqrt_pos.mpr hr]
    nlinarith
  have hq0 : 0 < q := sq_pos_of_pos hdiff_pos; have hq1 : q < 1 := by nlinarith
  have hrq : r = (1 - q) ^ 2 / (4 * q) := by
    have h1mq : (1 - q) / (sqrt (1 + r) - sqrt r) = 2 * sqrt r := by
      have hinv : 1 / (sqrt (1 + r) - sqrt r) = sqrt (1 + r) + sqrt r := by
        rw [one_div]; exact (eq_inv_of_mul_eq_one_right hprod_sq).symm
      have hqd : q / (sqrt (1 + r) - sqrt r) = sqrt (1 + r) - sqrt r := by
        simp only [q, sq, mul_div_cancel_right₀ _ hdiff_pos.ne']
      rw [sub_div, hinv, hqd]; ring
    have hsq := congr_arg (· ^ 2) h1mq
    rw [div_pow, show (sqrt (1 + r) - sqrt r) ^ 2 = q from rfl, mul_pow, sq_sqrt hr.le] at hsq
    field_simp [hq0.ne'] at hsq ⊢; linarith
  set T : ℝ → ℝ := fun φ => (1 - cos φ) / 2
  set T' : ℝ → ℝ := fun φ => sin φ / 2
  have hdT : ∀ φ : ℝ, HasDerivAt T (T' φ) φ := fun φ => by
    have h := ((hasDerivAt_const φ (1 : ℝ)).sub (hasDerivAt_cos φ)).div_const 2
    simpa [T, T'] using h
  set H : ℝ → ℝ := fun t =>
    (max (t * (1 - t)) 0) ^ ((m : ℝ) + 1 / 2) / (max (t + r) (r / 2)) ^ (m + 1)
  have hcontH : Continuous H := by
    refine Continuous.div ?_ ?_ fun t => pow_ne_zero _ (lt_of_lt_of_le (half_pos hr)
      (le_max_right _ _)).ne'
    · exact ((continuous_id.mul (continuous_const.sub continuous_id)).max
        continuous_const).rpow_const fun _ => Or.inr (by positivity)
    · exact ((continuous_id.add continuous_const).max continuous_const).pow _
  have hsub := intervalIntegral.integral_comp_mul_deriv (f := T) (f' := T') (g := H)
    (a := 0) (b := π) (fun φ _ => hdT φ)
    (continuous_sin.div_const 2).continuousOn hcontH
  have hT0 : T 0 = 0 := by simp [T]
  have hTpi : T π = 1 := by norm_num [T]
  rw [hT0, hTpi] at hsub
  have hlhs : ∫ t in Ioo (0 : ℝ) 1, (t * (1 - t)) ^ ((m : ℝ) + 1 / 2) / (t + r) ^ (m + 1) =
      ∫ t in (0 : ℝ)..1, H t := by
    rw [integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [H, max_eq_left (mul_nonneg ht.1.le (sub_pos.mpr ht.2).le),
      max_eq_left (by linarith [ht.1] : r / 2 ≤ t + r)]
  rw [hlhs, ← hsub]; change ∫ φ in (0 : ℝ)..Real.pi, H (T φ) * T' φ = _
  have htrig : ∫ φ in (0 : ℝ)..Real.pi, H (T φ) * T' φ = q ^ (m + 1) * ∫ φ in (0 : ℝ)..Real.pi,
        (sin φ ^ 2 / (1 - 2 * q * cos φ + q ^ 2)) ^ (m + 1) := by
    rw [← intervalIntegral.integral_const_mul, integral_of_le pi_pos.le,
      integral_of_le pi_pos.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun φ hφ => ?_
    have hspos : 0 < sin φ := sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hprod : T φ * (1 - T φ) = (sin φ / 2) ^ 2 := by
      simp only [T]
      have hsc := sin_sq_add_cos_sq φ; linarith
    have hTnn : 0 ≤ T φ := by simp only [T]; linarith [cos_le_one φ]
    have hTr : T φ + r = (1 - 2 * q * cos φ + q ^ 2) / (4 * q) := by
      simp only [T, hrq]; field_simp [hq0.ne']; ring
    have hnum : (max (T φ * (1 - T φ)) 0) ^ ((m : ℝ) + 1 / 2) * T' φ =
        (sin φ ^ 2) ^ (m + 1) / (2 : ℝ) ^ (2 * (m + 1)) := by
      rw [hprod, max_eq_left (sq_nonneg _), ← rpow_natCast _ 2, ← rpow_mul (by positivity)]
      simp only [T', Nat.cast_ofNat]
      rw [show (2 : ℝ) * ((m : ℝ) + 1 / 2) = ((2 * m + 1 : ℕ) : ℝ) by push_cast; ring,
        rpow_natCast, div_pow, div_mul_div_comm]
      have hs1 : sin φ ^ (2 * m + 1) * sin φ = (sin φ ^ 2) ^ (m + 1) := by
        rw [← pow_succ, ← pow_mul, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      have hs2 : (2 : ℝ) ^ (2 * m + 1) * 2 = (2 : ℝ) ^ (2 * (m + 1)) := by
        rw [← pow_succ, show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      rw [hs1, hs2]
    simp only [H, max_eq_left (by linarith : r / 2 ≤ T φ + r)]
    rw [div_mul_eq_mul_div, hnum, hTr, div_pow, div_pow]
    have hden_ne : (1 - 2 * q * cos φ + q ^ 2) ^ (m + 1) ≠ 0 := by
      refine pow_ne_zero _ (ne_of_gt ?_)
      nlinarith only [cos_le_one φ, sq_pos_of_ne_zero (sub_ne_zero.mpr hq1.ne), hq0]
    have h4 : (4 * q) ^ (m + 1) = (2 : ℝ) ^ (2 * (m + 1)) * q ^ (m + 1) := by
      rw [mul_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
    have h2ne : (2 : ℝ) ^ (2 * (m + 1)) ≠ 0 := by positivity
    have hqne : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0.ne'; rw [h4]; field_simp [hden_ne, h2ne, hqne]
  rw [htrig, poisson_sin_integral m hq0 hq1]
  have hwall : ∀ n : ℕ, ∫ ψ in (0 : ℝ)..Real.pi, sin ψ ^ (2 * n + 2) =
      sqrt π * Gamma ((n : ℝ) + 3 / 2) / ((n + 1).factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      rw [zero_add, Nat.mul_zero, zero_add, Nat.factorial_one, Nat.cast_one, div_one,
        Nat.cast_zero, zero_add,
        show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
        Gamma_one_half_eq, integral_sin_pow]
      have h0 : ∫ x in (0 : ℝ)..Real.pi, sin x ^ 0 = π := by simp
      rw [h0, sin_zero, sin_pi]
      linarith [mul_self_sqrt pi_pos.le]
    | succ n ihn =>
      rw [show 2 * (n + 1) + 2 = (2 * n + 2) + 2 by ring, integral_sin_pow]
      simp only [sin_zero, sin_pi, zero_pow (by omega : 2 * n + 2 + 1 ≠ 0),
        zero_mul, sub_self, zero_div, zero_add]
      have hng : Gamma (((n + 1 : ℕ) : ℝ) + 3 / 2) =
          ((n : ℝ) + 3 / 2) * Gamma ((n : ℝ) + 3 / 2) := by
        rw [show ((n + 1 : ℕ) : ℝ) + 3 / 2 = ((n : ℝ) + 3 / 2) + 1 by push_cast; ring,
          Gamma_add_one (by positivity)]
      rw [ihn, hng, show (n + 1 + 1).factorial = (n + 2) * (n + 1).factorial from
        Nat.factorial_succ (n + 1), Nat.cast_mul]
      have hfn : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have h2n : ((2 * n + 2 : ℕ) : ℝ) + 2 ≠ 0 := by positivity
      have hn2 : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp [hfn, h2n, hn2]; push_cast; ring
  have hqp : q ^ (m + 1) = (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) := by
    simp only [q, ← pow_mul, show 2 * (m + 1) = 2 * m + 2 by ring]
  rw [hwall m, hqp, mul_comm]

/-! ### Part 3: Double-Stieltjes Cauchy representation and spectral Laplace formula -/
private noncomputable def upperCutWeight (α r : ℝ) : ℝ :=
  (π * r)⁻¹ * (log r ^ 2 + π ^ 2) ^ ((α - 1) / 2) * sin ((1 - α) * (π / 2 + arctan (log r / π)))
private noncomputable def lowerCutWeight (α r : ℝ) : ℝ :=
  sin (π * α) / (π * (1 + r)) * (log (1 + r)) ^ (α - 1)
private lemma upperCutAngle_mem_Ioo (x : ℝ) :
    π / 2 + arctan (x / π) ∈ Ioo 0 π :=
  ⟨by linarith [neg_pi_div_two_lt_arctan (x / π)],
    by linarith [arctan_lt_pi_div_two (x / π)]⟩
private lemma upperCutWeight_pos {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    0 < upperCutWeight α r := by
  unfold upperCutWeight
  have hθ := upperCutAngle_mem_Ioo (log r)
  have hsin : 0 < sin ((1 - α) * (π / 2 + arctan (log r / π))) :=
    sin_pos_of_pos_of_lt_pi (mul_pos (by linarith) hθ.1) (mul_lt_pi (by linarith only [hα0]) hθ)
  have hrad : 0 < log r ^ 2 + π ^ 2 := by positivity
  exact mul_pos (mul_pos (inv_pos.mpr (mul_pos pi_pos hr)) (rpow_pos_of_pos hrad _)) hsin
private lemma lowerCutWeight_pos {α r : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hr : 0 < r) :
    0 < lowerCutWeight α r := by
  unfold lowerCutWeight
  have hsin : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  have hlog : 0 < log (1 + r) := log_pos (by linarith)
  exact mul_pos (div_pos hsin (mul_pos pi_pos (by linarith))) (rpow_pos_of_pos hlog _)
private lemma arg_of_re_pos_eq_arctan {z : ℂ} (hz : 0 < z.re) :
    arg z = arctan (z.im / z.re) := by
  have habs : |arg z| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hz)
  rw [← Complex.tan_arg z]; exact (arctan_tan (neg_lt_of_abs_lt habs) (lt_of_abs_lt habs)).symm
private lemma arg_of_re_neg_of_im_nonneg_eq_arctan {z : ℂ} (hre : z.re < 0) (him : 0 ≤ z.im) :
    arg z = π + arctan (z.im / z.re) := by
  have h1 : (-z).re > 0 := by simp [hre]
  have h2 := arg_of_re_pos_eq_arctan (z := -z) h1
  have hdiv : (-z).im / (-z).re = z.im / z.re := by simp [neg_div_neg_eq]
  rw [hdiv] at h2
  rcases eq_or_lt_of_le him with him0 | himp
  · have harg : arg z = π := Complex.arg_eq_pi_iff.mpr ⟨hre, him0.symm⟩
    rw [harg, ← him0, zero_div, arctan_zero, add_zero]
  · have hneg : (-z).im < 0 := by simp [himp]
    have harg_neg : arg (-z) = arg z - π := by rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos himp]
    linarith
private lemma arg_of_re_neg_of_im_neg_eq_arctan {z : ℂ} (hre : z.re < 0) (him : z.im < 0) :
    arg z = -π + arctan (z.im / z.re) := by
  have h1 : 0 < (-z).re := by simp [hre]
  have h2 := arg_of_re_pos_eq_arctan (z := -z) h1
  have hdiv : (-z).im / (-z).re = z.im / z.re := by simp [neg_div_neg_eq]
  rw [hdiv] at h2
  have harg_neg : arg (-z) = arg z + π := Complex.arg_neg_eq_arg_add_pi_of_im_neg him; linarith
private lemma arg_neg_add_pi_div_two {x : ℝ} :
    arg ((-x : ℝ) + (π : ℂ) * I) = π / 2 + arctan (x / π) := by
  set z : ℂ := (-x : ℝ) + (π : ℂ) * I; have hzim : z.im = π := by simp [z]
  have hzre : z.re = -x := by simp [z]
  have hpi : 0 < π := pi_pos
  rcases lt_trichotomy (-x) 0 with hneg | hzero | hpos
  · have hxpos : 0 < x := by linarith
    have hdiv : π / (-x) = -((x / π)⁻¹) := by field_simp
    rw [arg_of_re_neg_of_im_nonneg_eq_arctan (by rwa [hzre]) (by rw [hzim]; exact hpi.le),
      hzim, hzre, hdiv, arctan_neg, arctan_inv_of_pos (div_pos hxpos hpi)]
    ring
  · have hx0 : x = 0 := by linarith
    subst hx0
    have himz : 0 < z.im := by rw [hzim]; exact hpi
    have hrez : z.re = 0 := by rw [hzre, neg_zero]
    rw [Complex.arg_of_im_pos himz]
    have : z = (π : ℂ) * I := Complex.ext (by simp [hrez]) (by simp [hzim])
    simp [this]
  · have hxneg : x < 0 := by linarith
    have hdiv : π / (-x) = ((-x) / π)⁻¹ := by field_simp
    rw [arg_of_re_pos_eq_arctan (by rwa [hzre]), hzim, hzre, hdiv,
      arctan_inv_of_pos (div_pos (neg_pos.mpr hxneg) hpi),
      show (-x) / π = -(x / π) by ring, arctan_neg]
    ring
private lemma cpow_real_im (w : ℂ) (hw : w ≠ 0) (p : ℝ) :
    (w ^ (p : ℂ)).im = ‖w‖ ^ p * sin (p * arg w) := by
  rw [Complex.cpow_def_of_ne_zero hw]
  have hre : (Complex.log w * (p : ℂ)).re = log ‖w‖ * p := by simp [log_re, log_im]
  have him : (Complex.log w * (p : ℂ)).im = p * arg w := by simp [log_re, log_im, mul_comm]
  rw [Complex.exp_im, hre, him, rpow_def_of_pos (norm_pos_iff.mpr hw)]
private lemma cpow_conj_diff (w : ℂ) (hw : 0 < w.im) (p : ℝ) :
    (starRingEnd ℂ w) ^ (p : ℂ) - w ^ (p : ℂ) =
      -(2 * I * ((‖w‖ ^ p * sin (p * arg w) : ℝ) : ℂ)) := by
  have hw0 : w ≠ 0 := fun h => by simp [h] at hw
  have harg_ne : arg w ≠ π := fun h => by linarith [(Complex.arg_eq_pi_iff.mp h).2]
  have hconj : (starRingEnd ℂ w) ^ (p : ℂ) = starRingEnd ℂ (w ^ (p : ℂ)) := by
    have h1 := Complex.cpow_conj (starRingEnd ℂ w) (p : ℂ) (by
      rw [Complex.arg_conj, if_neg harg_ne]; intro h
      have hsin_pos : 0 < sin (arg w) := by
        rw [Complex.sin_arg]; exact div_pos hw (norm_pos_iff.mpr hw0)
      have harg_pos : 0 < arg w := by
        by_contra hle
        have h1 : arg w ≤ 0 := le_of_not_gt hle; have h2 : -π < arg w := Complex.neg_pi_lt_arg w
        have : sin (arg w) ≤ 0 := by
          rw [← neg_neg (arg w), sin_neg]
          linarith [sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h1) (by linarith)]
        linarith
      linarith [pi_pos])
    rw [Complex.conj_ofReal, starRingEnd_self_apply] at h1; exact h1
  rw [hconj]; set u : ℂ := w ^ (p : ℂ)
  have huim : u.im = ‖w‖ ^ p * sin (p * arg w) := cpow_real_im w hw0 p
  have hure : (starRingEnd ℂ u - u).re = 0 := by simp
  have huim2 : (starRingEnd ℂ u - u).im = -2 * (‖w‖ ^ p * sin (p * arg w)) := by
    rw [sub_im, Complex.conj_im, huim]; ring
  set r0 : ℝ := ‖w‖ ^ p * sin (p * arg w); have hrhs_re : (-(2 * I * (r0 : ℂ))).re = 0 := by simp
  have hrhs_im : (-(2 * I * (r0 : ℂ))).im = -2 * r0 := by simp
  exact Complex.ext (hure.trans hrhs_re.symm) (huim2.trans hrhs_im.symm)
private noncomputable def cauchyIntegrand (α t : ℝ) (z : ℂ) : ℂ :=
  (-Complex.log z) ^ ((α - 1 : ℝ) : ℂ) / (z * (z - (t : ℂ)))
private lemma neg_log_mem_slitPlane {z : ℂ} (hz : z.im ≠ 0 ∨ (0 < z.re ∧ z.re < 1)) :
    -Complex.log z ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  rcases hz with him | ⟨h0, h1⟩
  · right
    simp only [neg_im, log_im, neg_ne_zero]; intro harg0
    rcases eq_or_ne z 0 with rfl | hz0
    · exact him rfl
    · have := (Complex.sin_arg z).symm
      rw [harg0, sin_zero, div_eq_zero_iff] at this
      exact him (this.resolve_right (norm_ne_zero_iff.mpr hz0))
  · by_cases him : z.im = 0
    · left
      have hzeq : z = (z.re : ℂ) := Complex.ext rfl him
      rw [hzeq, neg_re, log_re, norm_real, norm_of_nonneg h0.le]
      exact neg_pos.mpr (log_neg h0 h1)
    · right
      simp only [neg_im, log_im, neg_ne_zero]; intro harg0
      have hz0 : z ≠ 0 := fun h => by simp [h] at him
      have hsin := (Complex.sin_arg z).symm; rw [harg0, sin_zero, div_eq_zero_iff] at hsin
      exact him (hsin.resolve_right (norm_ne_zero_iff.mpr hz0))
private lemma differentiableAt_cauchyIntegrand {α t : ℝ} (_ht : t ∈ Ioo (0 : ℝ) 1) {z : ℂ}
    (hz : z.im ≠ 0 ∨ (z.im = 0 ∧ 0 < z.re ∧ z.re < 1 ∧ z.re ≠ t)) :
    DifferentiableAt ℂ (cauchyIntegrand α t) z := by
  have hslit : z ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases hz with him | ⟨_, h0, _, _⟩
    · exact Or.inr him
    · exact Or.inl h0
  have hlog_slit : -Complex.log z ∈ slitPlane := by
    refine neg_log_mem_slitPlane ?_
    rcases hz with him | ⟨_, h0, h1, _⟩
    · exact Or.inl him
    · exact Or.inr ⟨h0, h1⟩
  have hzne : z ≠ 0 := Complex.slitPlane_ne_zero hslit
  have hzt : z - (t : ℂ) ≠ 0 := by
    intro h
    have heq : z = (t : ℂ) := sub_eq_zero.mp h
    rcases hz with him | ⟨_, _, _, hne⟩
    · exact him (by simp [heq])
    · exact hne (by simpa using congr_arg Complex.re heq)
  unfold cauchyIntegrand
  have hnum : DifferentiableAt ℂ (fun w => (-Complex.log w) ^ ((α - 1 : ℝ) : ℂ)) z :=
    (Complex.differentiableAt_log hslit).neg.cpow_const hlog_slit
  have hden : DifferentiableAt ℂ (fun w => w * (w - (t : ℂ))) z :=
    differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const _))
  exact hnum.div hden (mul_ne_zero hzne hzt)
private lemma norm_cpow_real_of_ne_zero (w : ℂ) (hw : w ≠ 0) (p : ℝ) :
    ‖w ^ (p : ℂ)‖ = ‖w‖ ^ p := by
  rw [Complex.norm_cpow_of_ne_zero hw, ofReal_re, ofReal_im, mul_zero, exp_zero, div_one]
private lemma rect_integral_inv_sub {a b δ t : ℝ} (hat : a < t) (htb : t < b) (hδ : 0 < δ) :
    (∫ x in a..b, ((x : ℂ) + (-δ : ℝ) * I - (t : ℂ))⁻¹) -
      (∫ x in a..b, ((x : ℂ) + (δ : ℝ) * I - (t : ℂ))⁻¹) +
      I * (∫ y in (-δ)..δ, ((b : ℂ) + (y : ℂ) * I - (t : ℂ))⁻¹) -
      I * (∫ y in (-δ)..δ, ((a : ℂ) + (y : ℂ) * I - (t : ℂ))⁻¹) = 2 * (π : ℂ) * I := by
  have hab : a ≤ b := (hat.trans htb).le
  have hbot : ∫ x in a..b, ((x : ℂ) + (-δ : ℝ) * I - (t : ℂ))⁻¹ =
      Complex.log ((b - t : ℝ) - (δ : ℝ) * I) - Complex.log ((a - t : ℝ) - (δ : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Complex.log (((s - t : ℝ) : ℂ) - (δ : ℝ) * I)) (fun x _ => ?_) ?_
    · have hsl : ((x - t : ℝ) - (δ : ℝ) * I) ∈ slitPlane :=
        mem_slitPlane_iff.mpr (Or.inr (by simp [hδ.ne']))
      have hd : HasDerivAt (fun s : ℝ => (s - t : ℝ) - (δ : ℝ) * I) 1 x := by
        have h1 : HasDerivAt (fun s : ℝ => ((s : ℂ) - (t : ℂ)) - (δ : ℝ) * I) 1 x := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (t : ℂ)).sub_const
            ((δ : ℝ) * I)
        simpa [ofReal_sub] using h1
      have hc : HasDerivAt (fun s : ℝ => Complex.log (((s - t : ℝ) : ℂ) - (δ : ℝ) * I))
          ((((x - t : ℝ) : ℂ) - (δ : ℝ) * I)⁻¹ * 1) x := HasDerivAt.comp (h₂ := Complex.log)
          (h := fun s : ℝ => ((s - t : ℝ) : ℂ) - (δ : ℝ) * I) x
          (Complex.hasDerivAt_log hsl) hd
      refine hc.congr_deriv ?_
      rw [mul_one]; congr 1; push_cast; ring
    · refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
      refine (((continuous_ofReal.continuousAt.add continuousAt_const).sub
        continuousAt_const).inv₀ ?_)
      intro h
      have := congr_arg Complex.im h
      simp at this
      linarith
  have htop : ∫ x in a..b, ((x : ℂ) + (δ : ℝ) * I - (t : ℂ))⁻¹ =
      Complex.log ((b - t : ℝ) + (δ : ℝ) * I) - Complex.log ((a - t : ℝ) + (δ : ℝ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => Complex.log (((s - t : ℝ) : ℂ) + (δ : ℝ) * I)) (fun x _ => ?_) ?_
    · have hsl : ((x - t : ℝ) + (δ : ℝ) * I) ∈ slitPlane :=
        mem_slitPlane_iff.mpr (Or.inr (by simp [hδ.ne']))
      have hd : HasDerivAt (fun s : ℝ => (s - t : ℝ) + (δ : ℝ) * I) 1 x := by
        simpa [ofReal_sub] using
          ((Complex.ofRealCLM.hasDerivAt (x := x)).sub_const (t : ℂ)).add_const ((δ : ℝ) * I)
      have hc : HasDerivAt (fun s : ℝ => Complex.log (((s - t : ℝ) : ℂ) + (δ : ℝ) * I))
          ((((x - t : ℝ) : ℂ) + (δ : ℝ) * I)⁻¹ * 1) x := HasDerivAt.comp (h₂ := Complex.log)
          (h := fun s : ℝ => ((s - t : ℝ) : ℂ) + (δ : ℝ) * I) x
          (Complex.hasDerivAt_log hsl) hd
      refine hc.congr_deriv ?_
      rw [mul_one]; congr 1; push_cast; ring
    · refine ContinuousOn.intervalIntegrable fun x _ => ContinuousAt.continuousWithinAt ?_
      refine ((continuous_ofReal.continuousAt.add continuousAt_const).sub
        continuousAt_const).inv₀ ?_
      intro h
      have := congr_arg Complex.im h
      simp at this
      linarith
  have hright : I * (∫ y in (-δ)..δ, ((b : ℂ) + (y : ℂ) * I - (t : ℂ))⁻¹) =
      Complex.log ((b - t : ℝ) + (δ : ℝ) * I) - Complex.log ((b - t : ℝ) - (δ : ℝ) * I) := by
    rw [← intervalIntegral.integral_const_mul]
    have hftc : ∫ y in (-δ)..δ,
        I * ((b : ℂ) + (y : ℂ) * I - (t : ℂ))⁻¹ = Complex.log ((b - t : ℝ) + (δ : ℝ) * I) -
          Complex.log ((b - t : ℝ) + (-δ : ℝ) * I) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Complex.log (((b - t : ℝ) : ℂ) + (s : ℂ) * I)) (fun y _ => ?_) ?_
      · have hsl : ((b - t : ℝ) + (y : ℂ) * I) ∈ slitPlane :=
          mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
        have hd : HasDerivAt (fun s : ℝ => ((b - t : ℝ) : ℂ) + (s : ℂ) * I) I y := by
          simpa using ((Complex.ofRealCLM.hasDerivAt (x := y)).mul_const I).const_add
            ((b - t : ℝ) : ℂ)
        have hc := (Complex.hasDerivAt_log hsl).comp y hd
        refine hc.congr_deriv ?_
        rw [mul_comm, show ((b - t : ℝ) : ℂ) + (y : ℂ) * I =
          (b : ℂ) + (y : ℂ) * I - (t : ℂ) by push_cast; ring]
      · refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
        refine continuousAt_const.mul (((continuousAt_const.add
          (continuous_ofReal.continuousAt.mul continuousAt_const)).sub
          continuousAt_const).inv₀ ?_)
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
    rw [hftc]
    congr 2
    push_cast; ring
  have hleft : I * (∫ y in (-δ)..δ, ((a : ℂ) + (y : ℂ) * I - (t : ℂ))⁻¹) =
      -I * ((2 * arctan (δ / (t - a)) : ℝ) : ℂ) := by
    have hta : 0 < t - a := sub_pos.mpr hat
    have hsplit : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I - (t : ℂ))⁻¹ =
        ((-(t - a) / ((t - a) ^ 2 + y ^ 2) : ℝ) : ℂ) -
          I * ((y / ((t - a) ^ 2 + y ^ 2) : ℝ) : ℂ) := by
      intro y
      have hne : (a : ℂ) + (y : ℂ) * I - (t : ℂ) ≠ 0 := by
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith
      have hden : (t - a) ^ 2 + y ^ 2 ≠ 0 := by positivity
      apply (mul_right_inj' hne).mp
      rw [mul_inv_cancel₀ hne]; apply Complex.ext
      · simp only [Complex.one_re, mul_re, sub_re, add_re,
          ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_im, zero_add, sub_zero]
        field_simp [hden]; ring
      · simp only [Complex.one_im, mul_im, sub_re, add_re,
          ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, add_zero, sub_im, add_im, mul_re, zero_add, sub_zero]
        field_simp [hden]; ring
    have hint1 : ∫ y in (-δ)..δ, (-(t - a) / ((t - a) ^ 2 + y ^ 2)) =
        -2 * arctan (δ / (t - a)) := by
      have hf : ∫ y in (-δ)..δ, (-(t - a) / ((t - a) ^ 2 + y ^ 2)) =
          (-arctan (δ / (t - a))) - (-arctan ((-δ) / (t - a))) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => -arctan (s / (t - a))) (fun y _ => ?_) ?_
        · have hd := ((hasDerivAt_arctan (y / (t - a))).comp y
            ((hasDerivAt_id y).div_const (t - a))).neg
          refine hd.congr_deriv ?_
          have hden : (t - a) ^ 2 + y ^ 2 ≠ 0 := by positivity
          field_simp [hta.ne', hden]
        · refine ContinuousOn.intervalIntegrable fun y _ => ContinuousAt.continuousWithinAt ?_
          exact continuousAt_const.div (continuousAt_const.add (continuousAt_id.pow 2))
            (by positivity)
      rw [hf, neg_div, arctan_neg]; ring
    have hint2 : ∫ y in (-δ)..δ, (y / ((t - a) ^ 2 + y ^ 2)) = 0 := by
      have href := intervalIntegral.integral_comp_neg
        (fun y : ℝ => y / ((t - a) ^ 2 + y ^ 2)) (a := -δ) (b := δ)
      simp only [neg_neg] at href
      have hneg : ∫ y in (-δ)..δ, (-y) / ((t - a) ^ 2 + (-y) ^ 2) =
          -∫ y in (-δ)..δ, y / ((t - a) ^ 2 + y ^ 2) := by
        rw [← intervalIntegral.integral_neg]
        exact intervalIntegral.integral_congr fun y _ => by ring
      linarith
    have hi1 : IntervalIntegrable
        (fun y : ℝ => ((-(t - a) / ((t - a) ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-δ) δ :=
      (Continuous.intervalIntegrable (continuous_ofReal.comp
        (continuous_const.div (continuous_const.add (continuous_id.pow 2))
          fun y => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hta) (sq_nonneg y)))) _ _)
    have hi2 : IntervalIntegrable
        (fun y : ℝ => I * ((y / ((t - a) ^ 2 + y ^ 2) : ℝ) : ℂ)) volume (-δ) δ :=
      (Continuous.intervalIntegrable (continuous_const.mul (continuous_ofReal.comp
        (continuous_id.div (continuous_const.add (continuous_id.pow 2))
          fun y => ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos hta) (sq_nonneg y))))) _ _)
    rw [intervalIntegral.integral_congr fun y _ => hsplit y,
      integral_sub hi1 hi2, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      hint1, hint2]
    simp only [ofReal_zero, mul_zero, sub_zero]; push_cast; ring
  rw [hbot, htop, hright, hleft]
  have hlog_diff : Complex.log ((a - t : ℝ) + (δ : ℝ) * I) -
      Complex.log ((a - t : ℝ) - (δ : ℝ) * I) =
      I * ((2 * π - 2 * arctan (δ / (t - a)) : ℝ) : ℂ) := by
    set w₁ : ℂ := (a - t : ℝ) + (δ : ℝ) * I; set w₂ : ℂ := (a - t : ℝ) - (δ : ℝ) * I
    have hnorm : ‖w₁‖ = ‖w₂‖ := by
      have : w₂ = starRingEnd ℂ w₁ := by apply Complex.ext <;> simp [w₁, w₂]
      rw [this, Complex.norm_conj]
    have hre1 : w₁.re < 0 := by simp [w₁]; linarith
    have him1 : 0 ≤ w₁.im := by simp [w₁, hδ.le]
    have hre2 : w₂.re < 0 := by simp [w₂]; linarith
    have him2 : w₂.im < 0 := by simp [w₂, hδ]
    have harg1 : arg w₁ = π - arctan (δ / (t - a)) := by
      have hw1im : w₁.im = δ := by simp [w₁]
      have hw1re : w₁.re = a - t := by simp [w₁]
      rw [arg_of_re_neg_of_im_nonneg_eq_arctan hre1 him1, hw1im, hw1re,
        show δ / (a - t) = -(δ / (t - a)) by rw [show a - t = -(t - a) by ring, div_neg],
        arctan_neg]
      ring
    have harg2 : arg w₂ = -π + arctan (δ / (t - a)) := by
      have hw2im : w₂.im = -δ := by simp [w₂]
      have hw2re : w₂.re = a - t := by simp [w₂]
      rw [arg_of_re_neg_of_im_neg_eq_arctan hre2 him2, hw2im, hw2re,
        show -δ / (a - t) = δ / (t - a) by rw [show a - t = -(t - a) by ring, neg_div_neg_eq]]
    apply Complex.ext
    · simp [log_re, hnorm]
    · simp [log_im, harg1, harg2]
      ring
  calc (Complex.log ((b - t : ℝ) - (δ : ℝ) * I) - Complex.log ((a - t : ℝ) - (δ : ℝ) * I)) -
      (Complex.log ((b - t : ℝ) + (δ : ℝ) * I) - Complex.log ((a - t : ℝ) + (δ : ℝ) * I)) +
      (Complex.log ((b - t : ℝ) + (δ : ℝ) * I) - Complex.log ((b - t : ℝ) - (δ : ℝ) * I)) -
      (-I * ((2 * arctan (δ / (t - a)) : ℝ) : ℂ))
        = (Complex.log ((a - t : ℝ) + (δ : ℝ) * I) - Complex.log ((a - t : ℝ) - (δ : ℝ) * I)) +
            I * ((2 * arctan (δ / (t - a)) : ℝ) : ℂ) := by ring
    _ = 2 * (π : ℂ) * I := by
      rw [hlog_diff]; push_cast; ring
private lemma strip_residue_integral {α t ε δ : ℝ} (_hα0 : 0 < α) (_hα1 : α < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hεt : ε < t) (hε1 : ε < 1 - t) (hδ : 0 < δ) :
    (∫ x in ε..(1 - ε), cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I)) -
      (∫ x in ε..(1 - ε), cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I)) +
      I * (∫ y in (-δ)..δ, cauchyIntegrand α t ((1 - ε : ℝ) + (y : ℂ) * I)) -
      I * (∫ y in (-δ)..δ, cauchyIntegrand α t ((ε : ℂ) + (y : ℂ) * I)) =
      2 * (π : ℂ) * I * ((t⁻¹ * (-log t) ^ (α - 1) : ℝ) : ℂ) := by
  set res : ℂ := ((t⁻¹ * (-log t) ^ (α - 1) : ℝ) : ℂ)
  set num : ℂ → ℂ := fun z => (-Complex.log z) ^ ((α - 1 : ℝ) : ℂ) / z
  have hnum_t : num (t : ℂ) = res := by
    have hlogt : -Complex.log (t : ℂ) = ((-log t : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log ht.1.le, ofReal_neg]
    have hlpos : 0 < -log t := neg_pos.mpr (log_neg ht.1 ht.2)
    simp only [num, res, hlogt, ← Complex.ofReal_cpow hlpos.le]; push_cast; ring
  have hdiff_num : ∀ z ∈ uIcc ε (1 - ε) ×ℂ uIcc (-δ) δ, DifferentiableAt ℂ num z := by
    intro z hz; rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)] at hz
    have hre0 : 0 < z.re := lt_of_lt_of_le hε0 hz.1.1
    have hre1 : z.re < 1 := lt_of_le_of_lt hz.1.2 (by linarith)
    have hsl : z ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl hre0)
    have hlsl : -Complex.log z ∈ slitPlane := neg_log_mem_slitPlane (Or.inr ⟨hre0, hre1⟩)
    exact ((Complex.differentiableAt_log hsl).neg.cpow_const hlsl).div differentiableAt_id
      (Complex.slitPlane_ne_zero hsl)
  set G : ℂ → ℂ := fun z => if z = (t : ℂ) then deriv num (t : ℂ) else (num z - res) / (z - (t : ℂ))
  have ht_mem : (t : ℂ) ∈ uIcc ε (1 - ε) ×ℂ uIcc (-δ) δ := by
    rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
    exact ⟨⟨by simp; linarith, by simp; linarith⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
  have hcontG : ContinuousOn G (uIcc ε (1 - ε) ×ℂ uIcc (-δ) δ) := by
    intro z hz
    by_cases hzt : z = (t : ℂ)
    · subst hzt
      have hd := (hdiff_num (t : ℂ) ht_mem).hasDerivAt; rw [hasDerivAt_iff_tendsto_slope] at hd
      have hslope : ContinuousAt G (t : ℂ) := by
        refine continuousWithinAt_compl_self.mp ?_
        rw [ContinuousWithinAt, show G (t : ℂ) = deriv num (t : ℂ) by simp [G]]
        refine hd.congr' (eventually_nhdsWithin_iff.mpr (Eventually.of_forall fun w hw => ?_))
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
        simp only [G, if_neg hw, slope_def_field, hnum_t]
      exact hslope.continuousWithinAt
    · refine ContinuousAt.continuousWithinAt ?_
      have hc : ContinuousAt (fun w => (num w - res) / (w - (t : ℂ))) z :=
        ((hdiff_num z hz).continuousAt.sub continuousAt_const).div
          (continuousAt_id.sub continuousAt_const) (sub_ne_zero.mpr hzt)
      refine hc.congr (eventually_iff_exists_mem.mpr ⟨{(t : ℂ)}ᶜ,
        isOpen_compl_singleton.mem_nhds hzt, fun w hw => ?_⟩)
      simp only [G, if_neg (Set.mem_compl_singleton_iff.mp hw)]
  have hdiffG : ∀ z ∈ Ioo (min ε (1 - ε)) (max ε (1 - ε)) ×ℂ
      Ioo (min (-δ) δ) (max (-δ) δ) \ {(t : ℂ)}, DifferentiableAt ℂ G z := by
    intro z ⟨hz, hzt⟩
    have hne : z ≠ (t : ℂ) := Set.mem_compl_singleton_iff.mp hzt
    have hzm : z ∈ uIcc ε (1 - ε) ×ℂ uIcc (-δ) δ := by
      rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
      rw [min_eq_left (by linarith), max_eq_right (by linarith),
        min_eq_left (by linarith), max_eq_right (by linarith)] at hz
      exact ⟨Ioo_subset_Icc_self hz.1, Ioo_subset_Icc_self hz.2⟩
    refine (((hdiff_num z hzm).sub (differentiableAt_const res)).div
      (differentiableAt_id.sub (differentiableAt_const _))
      (sub_ne_zero.mpr hne)).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_compl_singleton.mem_nhds hne] with w hw
    simp only [G, if_neg (Set.mem_compl_singleton_iff.mp hw)]; rfl
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    G ((ε : ℂ) + (-δ : ℝ) * I) ((1 - ε : ℝ) + (δ : ℝ) * I)
    {(t : ℂ)} (Set.countable_singleton _)
    (by simpa using hcontG) (by simpa using hdiffG)
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
    ofReal_im, I_im, mul_one, sub_self, add_zero, add_im,
    mul_im, zero_add, smul_eq_mul] at hrect
  have hG_split : ∀ z : ℂ, z ≠ (t : ℂ) → cauchyIntegrand α t z = G z + res * (z - (t : ℂ))⁻¹ := by
    intro z hne; simp only [G, if_neg hne, cauchyIntegrand, num]
    have hsub : z - (t : ℂ) ≠ 0 := sub_ne_zero.mpr hne
    rw [div_mul_eq_div_div, sub_div, div_eq_mul_inv res]; ring
  have hci : ∀ a b : ℝ, ∀ f : ℝ → ℂ, ContinuousOn f (uIcc a b) →
      (∀ s ∈ uIcc a b, f s ≠ (t : ℂ)) →
      (∀ s ∈ uIcc a b, f s ∈ uIcc ε (1 - ε) ×ℂ uIcc (-δ) δ) →
      ∫ s in a..b, cauchyIntegrand α t (f s) =
        (∫ s in a..b, G (f s)) + res * ∫ s in a..b, (f s - (t : ℂ))⁻¹ := by
    intro a b f hcf hne hmem
    have hiG : IntervalIntegrable (fun s => G (f s)) volume a b :=
      (hcontG.comp hcf hmem).intervalIntegrable
    have hiR : IntervalIntegrable (fun s => res * (f s - (t : ℂ))⁻¹) volume a b :=
      (continuousOn_const.mul ((hcf.sub continuousOn_const).inv₀
        fun s hs => sub_ne_zero.mpr (hne s hs))).intervalIntegrable
    rw [intervalIntegral.integral_congr fun s hs => hG_split (f s) (hne s hs),
      intervalIntegral.integral_add hiG hiR, intervalIntegral.integral_const_mul]
  have hu1 : uIcc ε (1 - ε) = Icc ε (1 - ε) := Set.uIcc_of_le (by linarith)
  have hu2 : uIcc (-δ) δ = Icc (-δ) δ := Set.uIcc_of_le (by linarith)
  have hb1 := hci ε (1 - ε) (fun x => (x : ℂ) + (-δ : ℝ) * I)
    (continuous_ofReal.add continuous_const).continuousOn
    (fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
    (fun x hx => by rw [hu1] at hx ⊢; rw [hu2]; exact ⟨by simpa using hx, by simp [hδ.le]⟩)
  have hb2 := hci ε (1 - ε) (fun x => (x : ℂ) + (δ : ℝ) * I)
    (continuous_ofReal.add continuous_const).continuousOn
    (fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
    (fun x hx => by rw [hu1] at hx ⊢; rw [hu2]; exact ⟨by simpa using hx, by simp [hδ.le]⟩)
  have hb3 := hci (-δ) δ (fun y => ((1 - ε : ℝ) : ℂ) + (y : ℂ) * I)
    (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
    (fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
    (fun y hy => by
      rw [hu2] at hy ⊢; rw [hu1]
      refine ⟨?_, by simpa using hy⟩
      have hre1 : (((1 - ε : ℝ) : ℂ) + (y : ℂ) * I).re = 1 - ε := by simp
      exact ⟨by rw [hre1]; linarith, by rw [hre1]⟩)
  have hb4 := hci (-δ) δ (fun y => (ε : ℂ) + (y : ℂ) * I)
    (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousOn
    (fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
    (fun y hy => by
      rw [hu2] at hy ⊢; rw [hu1]
      refine ⟨?_, by simpa using hy⟩
      have hre2 : ((ε : ℂ) + (y : ℂ) * I).re = ε := by simp
      exact ⟨by rw [hre2], by rw [hre2]; linarith⟩)
  rw [hb1, hb2, hb3, hb4]
  have hinv := rect_integral_inv_sub hεt (by linarith : t < 1 - ε) hδ
  have hcomb : ((∫ s in ε..(1 - ε), G ((s : ℂ) + (-δ : ℝ) * I)) +
        res * ∫ s in ε..(1 - ε), ((s : ℂ) + (-δ : ℝ) * I - (t : ℂ))⁻¹) -
      ((∫ s in ε..(1 - ε), G ((s : ℂ) + (δ : ℝ) * I)) +
        res * ∫ s in ε..(1 - ε), ((s : ℂ) + (δ : ℝ) * I - (t : ℂ))⁻¹) +
      I * ((∫ s in (-δ)..δ, G (((1 - ε : ℝ) : ℂ) + (s : ℂ) * I)) +
        res * ∫ s in (-δ)..δ, (((1 - ε : ℝ) : ℂ) + (s : ℂ) * I - (t : ℂ))⁻¹) -
      I * ((∫ s in (-δ)..δ, G ((ε : ℂ) + (s : ℂ) * I)) +
        res * ∫ s in (-δ)..δ, ((ε : ℂ) + (s : ℂ) * I - (t : ℂ))⁻¹) =
      ((∫ s in ε..(1 - ε), G ((s : ℂ) + (-δ : ℝ) * I)) -
        (∫ s in ε..(1 - ε), G ((s : ℂ) + (δ : ℝ) * I)) +
        I * (∫ s in (-δ)..δ, G (((1 - ε : ℝ) : ℂ) + (s : ℂ) * I)) -
        I * (∫ s in (-δ)..δ, G ((ε : ℂ) + (s : ℂ) * I))) +
      res * ((∫ s in ε..(1 - ε), ((s : ℂ) + (-δ : ℝ) * I - (t : ℂ))⁻¹) -
        (∫ s in ε..(1 - ε), ((s : ℂ) + (δ : ℝ) * I - (t : ℂ))⁻¹) +
        I * (∫ s in (-δ)..δ, (((1 - ε : ℝ) : ℂ) + (s : ℂ) * I - (t : ℂ))⁻¹) -
        I * (∫ s in (-δ)..δ, ((ε : ℂ) + (s : ℂ) * I - (t : ℂ))⁻¹)) := by ring
  rw [hcomb, hrect, zero_add]
  have hinv' : (∫ s in ε..(1 - ε), ((s : ℂ) + (-δ : ℝ) * I - (t : ℂ))⁻¹) -
      (∫ s in ε..(1 - ε), ((s : ℂ) + (δ : ℝ) * I - (t : ℂ))⁻¹) +
      I * (∫ s in (-δ)..δ, (((1 - ε : ℝ) : ℂ) + (s : ℂ) * I - (t : ℂ))⁻¹) -
      I * (∫ s in (-δ)..δ, ((ε : ℂ) + (s : ℂ) * I - (t : ℂ))⁻¹) =
      2 * (π : ℂ) * I := by simpa [ofReal_sub] using hinv
  rw [hinv', mul_comm]
private lemma halfplane_rect_zero {α t a b y₁ y₂ : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hy : (0 < y₁ ∧ y₁ < y₂) ∨ (y₁ < y₂ ∧ y₂ < 0)) :
    (∫ x in a..b, cauchyIntegrand α t ((x : ℂ) + (y₁ : ℂ) * I)) -
      (∫ x in a..b, cauchyIntegrand α t ((x : ℂ) + (y₂ : ℂ) * I)) +
      I * (∫ y in y₁..y₂, cauchyIntegrand α t ((b : ℂ) + (y : ℂ) * I)) -
      I * (∫ y in y₁..y₂, cauchyIntegrand α t ((a : ℂ) + (y : ℂ) * I)) = 0 := by
  have him_ne : ∀ z ∈ uIcc a b ×ℂ uIcc y₁ y₂, z.im ≠ 0 := by
    intro z hz
    rcases hy with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hmem : z.im ∈ Icc y₁ y₂ := by rw [← Set.uIcc_of_le h2.le]; exact hz.2
      exact ne_of_gt (lt_of_lt_of_le h1 hmem.1)
    · have hmem : z.im ∈ Icc y₁ y₂ := by rw [← Set.uIcc_of_le h1.le]; exact hz.2
      exact ne_of_lt (lt_of_le_of_lt hmem.2 h2)
  have hdiff : ∀ z ∈ uIcc a b ×ℂ uIcc y₁ y₂, DifferentiableAt ℂ (cauchyIntegrand α t) z :=
    fun z hz => differentiableAt_cauchyIntegrand ht (Or.inl (him_ne z hz))
  have h := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    (cauchyIntegrand α t) ((a : ℂ) + (y₁ : ℂ) * I) ((b : ℂ) + (y₂ : ℂ) * I)
    ∅ Set.countable_empty
    (fun z hz => (hdiff z (by simpa using hz)).continuousAt.continuousWithinAt)
    (by
      intro z ⟨hz, _⟩
      refine hdiff z ⟨?_, ?_⟩
      · exact Ioo_subset_Icc_self (by simpa using hz.1)
      · exact Ioo_subset_Icc_self (by simpa using hz.2))
  simpa [smul_eq_mul] using h
private lemma norm_cauchyIntegrand_le_of_ne_zero {α t : ℝ} (hα1 : α < 1) {z : ℂ} (_hz : z ≠ 0)
    (_hzt : z - (t : ℂ) ≠ 0) (hl0 : log ‖z‖ ≠ 0) :
    ‖cauchyIntegrand α t z‖ ≤ |log ‖z‖| ^ (α - 1) / (‖z‖ * ‖z - (t : ℂ)‖) := by
  have hlog : -Complex.log z ≠ 0 := by
    intro h; apply hl0
    have := congr_arg Complex.re h; simpa [log_re] using this
  unfold cauchyIntegrand; rw [norm_div, norm_mul, norm_cpow_real_of_ne_zero _ hlog]
  refine div_le_div_of_nonneg_right ?_ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  refine rpow_le_rpow_of_nonpos (abs_pos.mpr hl0) ?_ (by linarith)
  rw [norm_neg]; simpa [log_re] using abs_re_le_norm (Complex.log z)
private lemma slit_jump_neg_cut {α t ε R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hεR : ε < R) :
    Tendsto (fun δ : ℝ =>
        ∫ x in (-R)..(-ε), (cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
            cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I)))
      (𝓝[>] 0)
      (𝓝 (-(2 * (π : ℂ) * I) * ((∫ r in ε..R, upperCutWeight α r / (t + r) : ℝ) : ℂ))) := by
  set limF : ℝ → ℂ := fun r => -(2 * (π : ℂ) * I) * ((upperCutWeight α r / (t + r) : ℝ) : ℂ)
  have hpt : ∀ r ∈ uIcc ε R, Tendsto (fun δ : ℝ =>
          cauchyIntegrand α t ((-r : ℝ) + (-δ : ℝ) * I) -
            cauchyIntegrand α t ((-r : ℝ) + (δ : ℝ) * I))
        (𝓝[>] 0) (𝓝 (limF r)) := by
    intro r hr; rw [Set.uIcc_of_le hεR.le] at hr
    have hrpos : 0 < r := lt_of_lt_of_le hε hr.1; set w₀ : ℂ := (-log r : ℝ) - (π : ℂ) * I
    set w₁ : ℂ := (-log r : ℝ) + (π : ℂ) * I; have hw1_im : 0 < w₁.im := by simp [w₁, pi_pos]
    have hw0_conj : w₀ = starRingEnd ℂ w₁ := by apply Complex.ext <;> simp [w₀, w₁]
    have hw1_slit : w₁ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr hw1_im.ne')
    have hw0_slit : w₀ ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inr (by simp [w₀, pi_pos.ne']))
    have hlog_up : Tendsto (fun δ : ℝ => -Complex.log ((-r : ℝ) + (δ : ℝ) * I))
        (𝓝[>] 0) (𝓝 w₀) := by
      have hre : Tendsto (fun δ : ℝ => -log ‖((-r : ℝ) : ℂ) + (δ : ℝ) * I‖)
          (𝓝[>] 0) (𝓝 (-log r)) := by
        have hc : ContinuousAt (fun δ : ℝ => -log ‖((-r : ℝ) : ℂ) + (δ : ℝ) * I‖) 0 :=
          ((continuous_const.add (continuous_ofReal.mul
            continuous_const)).norm.continuousAt.log (by simp [hrpos.ne'])).neg
        simpa [abs_of_pos hrpos] using hc.continuousWithinAt.tendsto
      have him : Tendsto (fun δ : ℝ => -arg (((-r : ℝ) : ℂ) + (δ : ℝ) * I))
          (𝓝[>] 0) (𝓝 (-π)) := by
        have heq : (fun δ : ℝ => -arg (((-r : ℝ) : ℂ) + (δ : ℝ) * I)) =ᶠ[𝓝[>] 0]
            fun δ : ℝ => -(π + arctan (δ / (-r))) := by
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          rw [arg_of_re_neg_of_im_nonneg_eq_arctan (by simp [hrpos]) (by simp [hδ.le])]
          congr 1; simp
        rw [tendsto_congr' heq]
        have hc : ContinuousAt (fun δ : ℝ => -(π + arctan (δ / (-r)))) 0 :=
          (continuous_const.add (Real.continuous_arctan.comp
            (continuous_id.div_const _))).neg.continuousAt
        simpa using hc.continuousWithinAt.tendsto
      refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
      have hcomb : ∀ δ : ℝ, -Complex.log (((-r : ℝ) : ℂ) + (δ : ℝ) * I) - w₀ =
            ((-log ‖((-r : ℝ) : ℂ) + (δ : ℝ) * I‖ - (-log r) : ℝ) : ℂ) +
              ((-arg (((-r : ℝ) : ℂ) + (δ : ℝ) * I) - (-π) : ℝ) : ℂ) * I := fun δ => by
        apply Complex.ext <;> simp [w₀, log_re, log_im]
      simp_rw [hcomb]
      have h1 : Tendsto (fun δ : ℝ =>
          ((-log ‖((-r : ℝ) : ℂ) + (δ : ℝ) * I‖ - (-log r) : ℝ) : ℂ) +
            ((-arg (((-r : ℝ) : ℂ) + (δ : ℝ) * I) - (-π) : ℝ) : ℂ) *
              I) (𝓝[>] 0) (𝓝 0) := by
        have hre0 := hre.sub (tendsto_const_nhds (x := -log r)); rw [sub_self] at hre0
        have him0 := him.sub (tendsto_const_nhds (x := -π)); rw [sub_self] at him0
        have h1a := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hre0
        have h1b := ((continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp him0).mul
          (tendsto_const_nhds (x := I))
        simpa using h1a.add h1b
      simpa using h1.norm
    have hlog_dn : Tendsto (fun δ : ℝ => -Complex.log ((-r : ℝ) + (-δ : ℝ) * I))
        (𝓝[>] 0) (𝓝 w₁) := by
      have hre : Tendsto (fun δ : ℝ => -log ‖((-r : ℝ) : ℂ) + (-δ : ℝ) * I‖)
          (𝓝[>] 0) (𝓝 (-log r)) := by
        have hc : ContinuousAt (fun δ : ℝ => -log ‖((-r : ℝ) : ℂ) + (-δ : ℝ) * I‖) 0 :=
          ((continuous_const.add ((continuous_ofReal.comp continuous_neg).mul
            continuous_const)).norm.continuousAt.log (by simp [hrpos.ne'])).neg
        simpa [abs_of_pos hrpos] using hc.continuousWithinAt.tendsto
      have him : Tendsto (fun δ : ℝ => -arg (((-r : ℝ) : ℂ) + (-δ : ℝ) * I))
          (𝓝[>] 0) (𝓝 π) := by
        have heq : (fun δ : ℝ => -arg (((-r : ℝ) : ℂ) + (-δ : ℝ) * I)) =ᶠ[𝓝[>] 0]
            fun δ : ℝ => -(-π + arctan ((-δ) / (-r))) := by
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          rw [arg_of_re_neg_of_im_neg_eq_arctan (by simp [hrpos]) (by simp [hδ])]
          congr 2; simp [neg_div_neg_eq]
        rw [tendsto_congr' heq]
        have hc : ContinuousAt (fun δ : ℝ => -(-π + arctan ((-δ) / (-r)))) 0 :=
          (continuous_const.add (Real.continuous_arctan.comp
            (continuous_neg.div_const _))).neg.continuousAt
        simpa using hc.continuousWithinAt.tendsto
      have h1 : Tendsto (fun δ : ℝ =>
          ((-log ‖((-r : ℝ) : ℂ) + (-δ : ℝ) * I‖ - (-log r) : ℝ) : ℂ) +
            ((-arg (((-r : ℝ) : ℂ) + (-δ : ℝ) * I) - π : ℝ) : ℂ) * I) (𝓝[>] 0) (𝓝 0) := by
        have hre0 := hre.sub (tendsto_const_nhds (x := -log r)); rw [sub_self] at hre0
        have him0 := him.sub (tendsto_const_nhds (x := π)); rw [sub_self] at him0
        have h1a := (continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp hre0
        have h1b := ((continuous_ofReal.continuousAt (x := (0 : ℝ))).tendsto.comp him0).mul
          (tendsto_const_nhds (x := I))
        simpa using h1a.add h1b
      refine tendsto_sub_nhds_zero_iff.mp (h1.congr fun δ => ?_)
      apply Complex.ext <;> simp [w₁, log_re, log_im]
    have hcpow_up : Tendsto
        (fun δ : ℝ => (-Complex.log ((-r : ℝ) + (δ : ℝ) * I)) ^ ((α - 1 : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (w₀ ^ ((α - 1 : ℝ) : ℂ))) :=
      ((differentiableAt_id.cpow_const hw0_slit).continuousAt.tendsto).comp hlog_up
    have hcpow_dn : Tendsto
        (fun δ : ℝ => (-Complex.log ((-r : ℝ) + (-δ : ℝ) * I)) ^ ((α - 1 : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (w₁ ^ ((α - 1 : ℝ) : ℂ))) :=
      ((differentiableAt_id.cpow_const hw1_slit).continuousAt.tendsto).comp hlog_dn
    have hden_ne : ((-r : ℝ) : ℂ) * (((-r : ℝ) : ℂ) - (t : ℂ)) ≠ 0 :=
      mul_ne_zero (by simp [hrpos.ne']) (by
        intro h
        have := congr_arg Complex.re h
        simp at this
        linarith [ht.1])
    have hden_up : Tendsto (fun δ : ℝ =>
        (((-r : ℝ) : ℂ) + (δ : ℝ) * I) * (((-r : ℝ) : ℂ) + (δ : ℝ) * I - (t : ℂ)))
        (𝓝[>] 0) (𝓝 (((-r : ℝ) : ℂ) * (((-r : ℝ) : ℂ) - (t : ℂ)))) := by
      have hc : Continuous (fun δ : ℝ =>
          (((-r : ℝ) : ℂ) + (δ : ℝ) * I) * (((-r : ℝ) : ℂ) + (δ : ℝ) * I - (t : ℂ))) :=
        (continuous_const.add (continuous_ofReal.mul continuous_const)).mul
          ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    have hden_dn : Tendsto (fun δ : ℝ =>
        (((-r : ℝ) : ℂ) + (-δ : ℝ) * I) * (((-r : ℝ) : ℂ) + (-δ : ℝ) * I - (t : ℂ)))
        (𝓝[>] 0) (𝓝 (((-r : ℝ) : ℂ) * (((-r : ℝ) : ℂ) - (t : ℂ)))) := by
      have hc : Continuous (fun δ : ℝ =>
          (((-r : ℝ) : ℂ) + (-δ : ℝ) * I) * (((-r : ℝ) : ℂ) + (-δ : ℝ) * I - (t : ℂ))) :=
        (continuous_const.add ((continuous_ofReal.comp continuous_neg).mul continuous_const)).mul
          ((continuous_const.add ((continuous_ofReal.comp continuous_neg).mul
            continuous_const)).sub continuous_const)
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    have hlim := (hcpow_dn.div hden_dn hden_ne).sub (hcpow_up.div hden_up hden_ne)
    have hlim' : Tendsto (fun δ : ℝ => cauchyIntegrand α t ((-r : ℝ) + (-δ : ℝ) * I) -
        cauchyIntegrand α t ((-r : ℝ) + (δ : ℝ) * I)) (𝓝[>] 0) _ := hlim
    convert hlim' using 2
    rw [← sub_div, ← neg_sub (w₀ ^ _), hw0_conj, cpow_conj_diff w₁ hw1_im (α - 1), neg_neg]
    have harg : arg w₁ = π / 2 + arctan (log r / π) := arg_neg_add_pi_div_two
    have hnw1 : ‖w₁‖ ^ (α - 1) = (log r ^ 2 + π ^ 2) ^ ((α - 1) / 2) := by
      have hnsq : ‖w₁‖ = sqrt (log r ^ 2 + π ^ 2) := by
        rw [Complex.norm_def, Complex.normSq_apply]
        simp only [w₁, add_re, ofReal_re, mul_re, I_re, mul_zero,
          ofReal_im, I_im, mul_one, sub_self, add_zero, add_im,
          mul_im, zero_add]
        congr 1
        ring
      rw [hnsq, sqrt_eq_rpow, ← rpow_mul (by positivity)]
      congr 1
      ring
    have hsin_neg : sin ((α - 1) * arg w₁) =
        -sin ((1 - α) * (π / 2 + arctan (log r / π))) := by
      rw [harg, show (α - 1) * (π / 2 + arctan (log r / π)) =
        -((1 - α) * (π / 2 + arctan (log r / π))) by ring, sin_neg]
    have hden_real : ((-r : ℝ) : ℂ) * (((-r : ℝ) : ℂ) - (t : ℂ)) = ((r * (t + r) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hnw1, hsin_neg, hden_real]; simp only [limF, upperCutWeight]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrpos.ne'
    have htrc : ((t + r : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [ht.1])
    push_cast; field_simp [hpi, hrc, htrc]
  have hsub_neg : ∀ δ : ℝ, ∫ x in (-R)..(-ε), (cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
          cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I)) = ∫ r in ε..R,
        (cauchyIntegrand α t (((-r : ℝ) : ℂ) + (-δ : ℝ) * I) -
          cauchyIntegrand α t (((-r : ℝ) : ℂ) + (δ : ℝ) * I)) := fun δ => by
    have h := intervalIntegral.integral_comp_neg
      (fun x : ℝ => cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
        cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I)) (a := ε) (b := R)
    simpa [ofReal_neg] using h.symm
  simp_rw [hsub_neg]
  set B : ℝ := 2 * (π ^ (α - 1) / ε ^ 2)
  have hdom2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ r ∈ uIcc ε R,
      ‖cauchyIntegrand α t (((-r : ℝ) : ℂ) + (-δ : ℝ) * I) -
        cauchyIntegrand α t (((-r : ℝ) : ℂ) + (δ : ℝ) * I)‖ ≤ 2 * B := by
    filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ r hr
    rw [Set.uIcc_of_le hεR.le] at hr
    have hrpos : 0 < r := lt_of_lt_of_le hε hr.1
    have hsingle : ∀ s : ℝ, s ≠ 0 → ‖cauchyIntegrand α t (((-r : ℝ) : ℂ) + (s : ℂ) * I)‖ ≤
          (π / 2) ^ (α - 1) / ε ^ 2 := by
      intro s hs; set z : ℂ := ((-r : ℝ) : ℂ) + (s : ℂ) * I
      have harg : π / 2 ≤ |arg z| := by
        have hre : z.re < 0 := by simp [z, hrpos]
        rcases lt_or_gt_of_ne hs with hsn | hsp
        · rw [arg_of_re_neg_of_im_neg_eq_arctan hre (by simp [z, hsn])]
          have h1 : arctan (z.im / z.re) < π / 2 := arctan_lt_pi_div_two _
          have h2 : 0 < arctan (z.im / z.re) :=
            arctan_pos.mpr (div_pos_of_neg_of_neg (by simp [z, hsn]) hre)
          rw [abs_of_neg (by linarith)]; linarith
        · rw [arg_of_re_neg_of_im_nonneg_eq_arctan hre (by simp [z, hsp.le])]
          have h1 : -(π / 2) < arctan (z.im / z.re) := neg_pi_div_two_lt_arctan _
          have h2 : arctan (z.im / z.re) < 0 :=
            arctan_lt_zero.mpr (div_neg_of_pos_of_neg (by simp [z, hsp]) hre)
          rw [abs_of_pos (by linarith)]; linarith
      have hlog_norm : π / 2 ≤ ‖-Complex.log z‖ := by
        rw [norm_neg]
        exact harg.trans ((by rw [log_im] : |arg z| = |(Complex.log z).im|).le.trans
          (abs_im_le_norm _))
      have hlog_ne : -Complex.log z ≠ 0 := fun h => by
        rw [h, norm_zero] at hlog_norm; linarith [pi_pos]
      have hznorm : ε ≤ ‖z‖ := hr.1.trans ((by simp [z, abs_of_pos hrpos] : r = |z.re|).le.trans
          (abs_re_le_norm z))
      have hztnorm : ε ≤ ‖z - (t : ℂ)‖ := (by linarith [hr.1, ht.1] : ε ≤ r + t).trans ((by
            have hzre : (z - (t : ℂ)).re = -(r + t) := by simp [z]; ring
            rw [hzre, abs_neg, abs_of_pos (by linarith [ht.1] : 0 < r + t)] :
            r + t = |(z - (t : ℂ)).re|).le.trans (abs_re_le_norm _))
      unfold cauchyIntegrand; rw [norm_div, norm_mul, norm_cpow_real_of_ne_zero _ hlog_ne]
      exact div_le_div₀ (by positivity)
        (rpow_le_rpow_of_nonpos (half_pos pi_pos) hlog_norm (by linarith))
        (sq_pos_of_pos hε) (by rw [sq]; exact mul_le_mul hznorm hztnorm hε.le (hε.le.trans hznorm))
    have h2b : (π / 2) ^ (α - 1) / ε ^ 2 ≤ B := by
      simp only [B]; rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg ε)
      rw [div_eq_mul_inv, mul_rpow pi_pos.le (by norm_num),
        inv_rpow (by norm_num), ← rpow_neg (by norm_num),
        show -(α - 1) = 1 - α by ring, mul_comm]
      have h2le : (2 : ℝ) ^ (1 - α) ≤ 2 := by
        calc (2 : ℝ) ^ (1 - α) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              rpow_le_rpow_of_exponent_le one_le_two (by linarith [hα0])
          _ = 2 := rpow_one 2
      exact mul_le_mul_of_nonneg_right h2le (rpow_nonneg pi_pos.le _)
    exact (norm_sub_le _ _).trans (by
      linarith [hsingle (-δ) (neg_ne_zero.mpr hδ.1.ne'), hsingle δ hδ.1.ne', h2b])
  have hmeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun r : ℝ => cauchyIntegrand α t (((-r : ℝ) : ℂ) + (-δ : ℝ) * I) -
        cauchyIntegrand α t (((-r : ℝ) : ℂ) + (δ : ℝ) * I))
      (volume.restrict (Set.uIoc ε R)) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    refine ContinuousOn.aestronglyMeasurable (fun r _ => ContinuousAt.continuousWithinAt ?_)
      measurableSet_uIoc
    exact ((differentiableAt_cauchyIntegrand ht (Or.inl (by simp [hδ.ne']))).continuousAt.comp
      ((continuous_ofReal.comp continuous_neg).add continuous_const).continuousAt).sub
      ((differentiableAt_cauchyIntegrand ht (Or.inl (by simp [hδ.ne']))).continuousAt.comp
        ((continuous_ofReal.comp continuous_neg).add continuous_const).continuousAt)
  have hres := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => 2 * B) hmeas (by
      filter_upwards [hdom2] with δ hδ
      exact ae_of_all _ fun r hr => hδ r (Set.uIoc_subset_uIcc hr))
    intervalIntegrable_const (ae_of_all _ fun r hr => hpt r (Set.uIoc_subset_uIcc hr))
  have hlim_int : ∫ r in ε..R, limF r = -(2 * (π : ℂ) * I) *
        ((∫ r in ε..R, upperCutWeight α r / (t + r) : ℝ) : ℂ) := by
    simp only [limF, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  rwa [hlim_int] at hres
private lemma slit_jump_pos_cut {α t ε R : ℝ} (_hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hε : 0 < ε) (hεR : 1 + ε < R) :
    Tendsto (fun δ : ℝ =>
        ∫ x in (1 + ε)..R, (cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
            cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I)))
      (𝓝[>] 0)
      (𝓝 (-(2 * (π : ℂ) * I) *
        ((∫ r in ε..(R - 1), lowerCutWeight α r / (1 + r - t) : ℝ) : ℂ))) := by
  set limF : ℝ → ℂ := fun x => -(2 * (π : ℂ) * I) * ((lowerCutWeight α (x - 1) / (x - t) : ℝ) : ℂ)
  have hpt : ∀ x ∈ uIcc (1 + ε) R, Tendsto (fun δ : ℝ =>
          cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
            cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I))
        (𝓝[>] 0) (𝓝 (limF x)) := by
    intro x hx; rw [Set.uIcc_of_le hεR.le] at hx
    have hx1 : 1 < x := by linarith [hx.1]
    have hlogx : 0 < log x := log_pos hx1
    have hup : Tendsto (fun δ : ℝ =>
        (-Complex.log ((x : ℂ) + (δ : ℝ) * I)) ^ ((α - 1 : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (((log x ^ (α - 1) : ℝ) : ℂ) * Complex.exp (((-(α - 1) * π : ℝ) : ℂ) * I))) := by
      have heq : (fun δ : ℝ =>
          (-Complex.log ((x : ℂ) + (δ : ℝ) * I)) ^ ((α - 1 : ℝ) : ℂ)) =ᶠ[𝓝[>] 0]
          fun δ : ℝ => Complex.exp (Complex.log (-Complex.log ((x : ℂ) + (δ : ℝ) * I)) *
            ((α - 1 : ℝ) : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        exact Complex.cpow_def_of_ne_zero
          (Complex.slitPlane_ne_zero (neg_log_mem_slitPlane (Or.inl (by simp [hδ.ne'])))) _
      rw [tendsto_congr' heq]
      have hre : Tendsto (fun δ : ℝ =>
          log ‖-Complex.log ((x : ℂ) + (δ : ℝ) * I)‖)
          (𝓝[>] 0) (𝓝 (log (log x))) := by
        have hc : ContinuousAt (fun δ : ℝ => log ‖-Complex.log ((x : ℂ) + (δ : ℝ) * I)‖) 0 := by
          have hsl : (x : ℂ) ∈ slitPlane := mem_slitPlane_iff.mpr (Or.inl (by simp; linarith))
          have hln : ‖-Complex.log (x : ℂ)‖ ≠ 0 := by
            rw [norm_neg, ← Complex.ofReal_log (by linarith), norm_real,
              norm_of_nonneg hlogx.le]
            exact hlogx.ne'
          have hlin : ContinuousAt (fun δ : ℝ => (x : ℂ) + (δ : ℝ) * I) 0 :=
            (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt
          have hlog0 : ContinuousAt Complex.log ((x : ℂ) + ((0 : ℝ) : ℂ) * I) := by
            simpa using (Complex.differentiableAt_log hsl).continuousAt
          have hlogc : ContinuousAt (fun δ : ℝ => Complex.log ((x : ℂ) + (δ : ℝ) * I)) 0 :=
            ContinuousAt.comp (g := Complex.log) hlog0 hlin
          have hln' : ‖-Complex.log ((x : ℂ) + ((0 : ℝ) : ℂ) * I)‖ ≠ 0 := by simpa using hln
          exact hlogc.neg.norm.log hln'
        have h0 : log ‖-Complex.log ((x : ℂ) + ((0 : ℝ) : ℂ) * I)‖ = log (log x) := by
          simp only [ofReal_zero, zero_mul, add_zero]
          rw [norm_neg, ← Complex.ofReal_log (by linarith), norm_real, norm_of_nonneg hlogx.le]
        rw [← h0]; exact hc.tendsto.mono_left nhdsWithin_le_nhds
      have him : Tendsto (fun δ : ℝ =>
          arg (-Complex.log ((x : ℂ) + (δ : ℝ) * I)))
          (𝓝[>] 0) (𝓝 (-π)) := by
        have heq2 : (fun δ : ℝ =>
            arg (-Complex.log ((x : ℂ) + (δ : ℝ) * I))) =ᶠ[𝓝[>] 0]
            fun δ : ℝ => -π + arctan ((-arctan (δ / x)) / (-log ‖(x : ℂ) + (δ : ℝ) * I‖)) := by
          filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
          have hnorm_gt : 1 < ‖(x : ℂ) + (δ : ℝ) * I‖ :=
            lt_of_lt_of_le hx1 ((by simp [abs_of_pos (by linarith : 0 < x)] :
              x = |((x : ℂ) + (δ : ℝ) * I).re|).le.trans (abs_re_le_norm _))
          have harg_pos : 0 < arg ((x : ℂ) + (δ : ℝ) * I) := by
            rw [arg_of_re_pos_eq_arctan (by simp; linarith)]
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
              ofReal_im, I_im, mul_one, sub_self, add_zero, add_im,
              mul_im, zero_add]
            exact arctan_pos.mpr (div_pos hδ (by linarith))
          rw [arg_of_re_neg_of_im_neg_eq_arctan (by simp [log_re, log_pos hnorm_gt])
            (by simp [log_im, harg_pos])]
          congr 2
          rw [neg_im, log_im, neg_re, log_re,
            arg_of_re_pos_eq_arctan (by simp; linarith : 0 < ((x : ℂ) + (δ : ℝ) * I).re)]
          simp
        rw [tendsto_congr' heq2]
        have hc : ContinuousAt (fun δ : ℝ => -π +
            arctan ((-arctan (δ / x)) / (-log ‖(x : ℂ) + (δ : ℝ) * I‖)))
            0 := by
          refine continuousAt_const.add (Real.continuous_arctan.continuousAt.comp ?_)
          refine ((Real.continuous_arctan.comp (continuous_id.div_const x)).neg.continuousAt).div ?_
            (by simp [abs_of_pos (by linarith : 0 < x), hlogx.ne'])
          exact (((continuous_const.add (continuous_ofReal.mul
            continuous_const)).norm.continuousAt).log
            (by simp [(by linarith : x ≠ 0)])).neg
        simpa using hc.continuousWithinAt.tendsto
      have hlog2 : Tendsto (fun δ : ℝ =>
          Complex.log (-Complex.log ((x : ℂ) + (δ : ℝ) * I)))
          (𝓝[>] 0) (𝓝 (((log (log x) : ℝ) : ℂ) + ((-π : ℝ) : ℂ) * I)) := by
        have h1 : Tendsto (fun δ : ℝ =>
            ((log ‖-Complex.log ((x : ℂ) + (δ : ℝ) * I)‖ : ℝ) : ℂ) +
              ((arg (-Complex.log ((x : ℂ) + (δ : ℝ) * I)) : ℝ) : ℂ) * I) (𝓝[>] 0)
            (𝓝 (((log (log x) : ℝ) : ℂ) + ((-π : ℝ) : ℂ) * I)) :=
          (continuous_ofReal.continuousAt.tendsto.comp hre).add
            ((continuous_ofReal.continuousAt.tendsto.comp him).mul tendsto_const_nhds)
        exact h1.congr fun δ => by apply Complex.ext <;> simp [log_re, log_im]
      have hexp := Complex.continuous_exp.continuousAt.tendsto.comp
        (hlog2.mul (tendsto_const_nhds (x := ((α - 1 : ℝ) : ℂ))))
      have hval : Complex.exp ((((log (log x) : ℝ) : ℂ) +
          ((-π : ℝ) : ℂ) * I) * ((α - 1 : ℝ) : ℂ)) = ((log x ^ (α - 1) : ℝ) : ℂ) *
            Complex.exp (((-(α - 1) * π : ℝ) : ℂ) * I) := by
        rw [add_mul, Complex.exp_add, ← ofReal_mul, ← Complex.ofReal_exp, rpow_def_of_pos hlogx]
        congr 2; push_cast; ring
      rwa [Function.comp_def, hval] at hexp
    have hdn : Tendsto (fun δ : ℝ =>
        (-Complex.log ((x : ℂ) + (-δ : ℝ) * I)) ^ ((α - 1 : ℝ) : ℂ))
        (𝓝[>] 0)
        (𝓝 (((log x ^ (α - 1) : ℝ) : ℂ) * Complex.exp ((((α - 1) * π : ℝ) : ℂ) * I))) := by
      have hconj : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          (-Complex.log ((x : ℂ) + (-δ : ℝ) * I)) ^ ((α - 1 : ℝ) : ℂ) = starRingEnd ℂ
              ((-Complex.log ((x : ℂ) + (δ : ℝ) * I)) ^ ((α - 1 : ℝ) : ℂ)) := by
        filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
        have hzc : ((x : ℂ) + (-δ : ℝ) * I) = starRingEnd ℂ ((x : ℂ) + (δ : ℝ) * I) := by simp
        have harg1 : arg ((x : ℂ) + (δ : ℝ) * I) ≠ π := fun h => by
          have := (Complex.arg_eq_pi_iff.mp h).2; simp [hδ.ne'] at this
        have hlogc : -Complex.log ((x : ℂ) + (-δ : ℝ) * I) =
            starRingEnd ℂ (-Complex.log ((x : ℂ) + (δ : ℝ) * I)) := by
          rw [hzc, Complex.log_conj _ harg1, map_neg]
        have harg2 : arg (-Complex.log ((x : ℂ) + (δ : ℝ) * I)) ≠ π :=
          fun h => by
            have him := (Complex.arg_eq_pi_iff.mp h).2
            simp only [neg_im, log_im, neg_eq_zero] at him
            have hpos : 0 < arg ((x : ℂ) + (δ : ℝ) * I) := by
              have hxpos : 0 < x := by linarith [hε, hx.1]
              rw [arg_of_re_pos_eq_arctan (by simp [hxpos])]
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero,
                ofReal_im, I_im, mul_one, sub_self, add_zero, add_im,
                mul_im, zero_add]
              exact arctan_pos.mpr (div_pos hδ hxpos)
            linarith
        have hcc := Complex.cpow_conj (starRingEnd ℂ (-Complex.log ((x : ℂ) + (δ : ℝ) * I)))
          ((α - 1 : ℝ) : ℂ) (by
            rw [Complex.arg_conj, if_neg harg2]; intro h
            have hneg_im : (-Complex.log ((x : ℂ) + (δ : ℝ) * I)).im < 0 := by
              rw [neg_im, log_im, neg_lt_zero,
                arg_of_re_pos_eq_arctan (by simp; linarith [hε, hx.1])]
              have hxpos : 0 < x := by linarith [hε, hx.1]
              have : (((x : ℂ) + (δ : ℝ) * I).im) / (((x : ℂ) + (δ : ℝ) * I).re) = δ / x := by simp
              rw [this]; exact arctan_pos.mpr (div_pos hδ hxpos)
            linarith [Complex.neg_pi_lt_arg (-Complex.log ((x : ℂ) + (δ : ℝ) * I))])
        rw [Complex.conj_ofReal, starRingEnd_self_apply] at hcc; rw [hlogc, hcc]
      rw [tendsto_congr' hconj]
      have hc := (Complex.continuous_conj.continuousAt.tendsto).comp hup
      have hval : (starRingEnd ℂ) (((log x ^ (α - 1) : ℝ) : ℂ) *
          Complex.exp (((-(α - 1) * π : ℝ) : ℂ) * I)) = ((log x ^ (α - 1) : ℝ) : ℂ) *
            Complex.exp ((((α - 1) * π : ℝ) : ℂ) * I) := by
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        congr 2; apply Complex.ext
        · simp
        · simp; ring
      rwa [Function.comp_def, hval] at hc
    have hden_ne : (x : ℂ) * ((x : ℂ) - (t : ℂ)) ≠ 0 := mul_ne_zero (by simp; linarith) (by
        intro h; have := congr_arg Complex.re h; simp at this; linarith [ht.2])
    have hden_up : Tendsto (fun δ : ℝ =>
        ((x : ℂ) + (δ : ℝ) * I) * ((x : ℂ) + (δ : ℝ) * I - (t : ℂ)))
        (𝓝[>] 0) (𝓝 ((x : ℂ) * ((x : ℂ) - (t : ℂ)))) := by
      have hc : Continuous (fun δ : ℝ =>
          ((x : ℂ) + (δ : ℝ) * I) * ((x : ℂ) + (δ : ℝ) * I - (t : ℂ))) :=
        (continuous_const.add (continuous_ofReal.mul continuous_const)).mul
          ((continuous_const.add (continuous_ofReal.mul continuous_const)).sub continuous_const)
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    have hden_dn : Tendsto (fun δ : ℝ =>
        ((x : ℂ) + (-δ : ℝ) * I) * ((x : ℂ) + (-δ : ℝ) * I - (t : ℂ)))
        (𝓝[>] 0) (𝓝 ((x : ℂ) * ((x : ℂ) - (t : ℂ)))) := by
      have hc : Continuous (fun δ : ℝ =>
          ((x : ℂ) + (-δ : ℝ) * I) * ((x : ℂ) + (-δ : ℝ) * I - (t : ℂ))) :=
        (continuous_const.add ((continuous_ofReal.comp continuous_neg).mul continuous_const)).mul
          ((continuous_const.add ((continuous_ofReal.comp continuous_neg).mul
            continuous_const)).sub continuous_const)
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    have hlim : Tendsto (fun δ : ℝ => cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
        cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I)) (𝓝[>] 0) _ :=
      (hdn.div hden_dn hden_ne).sub (hup.div hden_up hden_ne)
    convert hlim using 2
    rw [← sub_div, ← mul_sub]
    have hexp_diff : Complex.exp ((((α - 1) * π : ℝ) : ℂ) * I) -
        Complex.exp (((-(α - 1) * π : ℝ) : ℂ) * I) = -(2 * I * ((sin (π * α) : ℝ) : ℂ)) := by
      have hsin : sin ((1 - α) * π) = sin (π * α) := by
        rw [show (1 - α) * π = π - π * α by ring, sin_pi_sub]
      set θ₀ : ℝ := (1 - α) * π
      have he1 : (((α - 1) * π : ℝ) : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I := by
        simp only [θ₀]; push_cast; ring
      have he2 : (((-(α - 1) * π : ℝ) : ℂ)) * I = ((θ₀ : ℝ) : ℂ) * I := by
        simp only [θ₀]; push_cast; ring
      rw [he1, he2, Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        cos_neg, sin_neg, hsin]
      set s₀ : ℝ := sin (π * α); set c₀ : ℝ := cos θ₀
      apply Complex.ext
      · simp
      · simp; ring
    have hexp_sign : Complex.exp ((((α - 1) * π : ℝ) : ℂ) * I) -
        Complex.exp (((-(α - 1) * π : ℝ) : ℂ) * I) =
        -(2 * I * ((sin (π * α) : ℝ) : ℂ)) := hexp_diff
    rw [hexp_sign]; simp only [limF, lowerCutWeight, show 1 + (x - 1) = x by ring]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_pos.ne'
    have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    have hxtc : (x : ℂ) - (t : ℂ) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith [ht.2]
    push_cast; field_simp [hpi, hxc, hxtc]
  set B : ℝ := 2 * (log (1 + ε) ^ (α - 1) / ε)
  have hdom : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ x ∈ uIcc (1 + ε) R,
      ‖cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
        cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I)‖ ≤ B := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ) x hx
    rw [Set.uIcc_of_le hεR.le] at hx
    have hsingle : ∀ s : ℝ, s ≠ 0 → ‖cauchyIntegrand α t ((x : ℂ) + (s : ℂ) * I)‖ ≤
          log (1 + ε) ^ (α - 1) / ε := by
      intro s hs; set z : ℂ := (x : ℂ) + (s : ℂ) * I
      have hzn : 1 + ε ≤ ‖z‖ := hx.1.trans ((by
          have hxpos : 0 < x := by linarith [hε, hx.1]
          simp [z, abs_of_pos hxpos] : x = |z.re|).le.trans
          (abs_re_le_norm z))
      have hztn : ε ≤ ‖z - (t : ℂ)‖ := (by linarith [hx.1, ht.2] : ε ≤ x - t).trans
          ((by simp [z, abs_of_pos (by linarith [hx.1, ht.2] : 0 < x - t)] :
            x - t = |(z - (t : ℂ)).re|).le.trans (abs_re_le_norm _))
      have hlogz : log (1 + ε) ≤ log ‖z‖ := log_le_log (by linarith) hzn
      have hlpos : 0 < log (1 + ε) := log_pos (by linarith)
      have hb := norm_cauchyIntegrand_le_of_ne_zero (t := t) hα1
        (fun h => by rw [h, norm_zero] at hzn; linarith)
        (fun h => by rw [h, norm_zero] at hztn; linarith)
        (lt_of_lt_of_le hlpos hlogz).ne'
      refine hb.trans ?_
      rw [abs_of_pos (lt_of_lt_of_le hlpos hlogz)]
      exact div_le_div₀ (by positivity) (rpow_le_rpow_of_nonpos hlpos hlogz (by linarith))
        hε (by nlinarith)
    exact (norm_sub_le _ _).trans
      (by simp only [B]; linarith [hsingle (-δ) (neg_ne_zero.mpr hδ.ne'), hsingle δ hδ.ne'])
  have hmeas : ∀ᶠ δ in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
      (fun x : ℝ => cauchyIntegrand α t ((x : ℂ) + (-δ : ℝ) * I) -
        cauchyIntegrand α t ((x : ℂ) + (δ : ℝ) * I))
      (volume.restrict (Set.uIoc (1 + ε) R)) := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    refine ContinuousOn.aestronglyMeasurable (fun x _ => ContinuousAt.continuousWithinAt ?_)
      measurableSet_uIoc
    exact ((differentiableAt_cauchyIntegrand ht (Or.inl (by simp [hδ.ne']))).continuousAt.comp
      (continuous_ofReal.add continuous_const).continuousAt).sub
      ((differentiableAt_cauchyIntegrand ht (Or.inl (by simp [hδ.ne']))).continuousAt.comp
        (continuous_ofReal.add continuous_const).continuousAt)
  have hres := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun _ => B) hmeas (by
      filter_upwards [hdom] with δ hδ
      exact ae_of_all _ fun x hx => hδ x (Set.uIoc_subset_uIcc hx))
    intervalIntegrable_const (ae_of_all _ fun x hx => hpt x (Set.uIoc_subset_uIcc hx))
  have hlim_int : ∫ x in (1 + ε)..R, limF x = -(2 * (π : ℂ) * I) *
        ((∫ r in ε..(R - 1), lowerCutWeight α r / (1 + r - t) : ℝ) : ℂ) := by
    simp only [limF, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
    congr 2
    have hsh := intervalIntegral.integral_comp_add_left
      (fun x : ℝ => lowerCutWeight α (x - 1) / (x - t)) (1 : ℝ) (a := ε) (b := R - 1)
    rw [show 1 + (R - 1) = R by ring] at hsh; rw [← hsh]
    exact intervalIntegral.integral_congr fun r _ => by rw [show 1 + r - 1 = r by ring]
  rwa [hlim_int] at hres
private lemma cauchyIntegrand_box1_bound {α t ε x y : ℝ} (hα1 : α < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hε1 : ε < (1 - t) / 2) (hε4 : ε < 1 / 4)
    (hx : |x - 1| ≤ ε) (hy : |y| ≤ ε) (hmax : |x - 1| = ε ∨ |y| = ε) :
    ‖cauchyIntegrand α t ((x : ℂ) + (y : ℂ) * I)‖ ≤ 2 * ((ε / 2) ^ (α - 1) / ((1 - t) / 2)) := by
  set z : ℂ := (x : ℂ) + (y : ℂ) * I
  have hzn1 : 3 / 4 ≤ ‖z‖ := by
    have h2 : x ≤ |z.re| := by simp [z, le_abs_self]
    linarith [(abs_le.mp hx).1, h2.trans (abs_re_le_norm z)]
  have hztn : (1 - t) / 2 ≤ ‖z - (t : ℂ)‖ := by
    have h2 : x - t ≤ |(z - (t : ℂ)).re| := by simp [z, le_abs_self]
    linarith [hε1, (abs_le.mp hx).1, h2.trans (abs_re_le_norm (z - (t : ℂ)))]
  have hlog_lo : ε / 2 ≤ ‖-Complex.log z‖ := by
    rw [norm_neg]
    rcases hmax with hxe | hye
    · have hxc : x = 1 + ε ∨ x = 1 - ε := by
        rcases eq_or_eq_neg_of_abs_eq hxe with h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (by linarith)
      rcases hxc with rfl | rfl
      · have hzl : 1 + ε ≤ ‖z‖ :=
          (by simp [z, abs_of_pos (by linarith : 0 < 1 + ε)] : 1 + ε = |z.re|).le.trans
            (abs_re_le_norm z)
        have h1e : 0 < 1 + ε := by linarith
        have hlg : ε / 2 ≤ log (1 + ε) := by
          have hl := log_le_sub_one_of_pos (inv_pos.mpr h1e)
          rw [log_inv, show (1 + ε)⁻¹ - 1 = -(ε / (1 + ε)) by field_simp [h1e.ne']; ring,
            neg_le_neg_iff] at hl
          exact ((div_le_div_iff₀ zero_lt_two h1e).mpr (by nlinarith)).trans hl
        have hre_le : log ‖z‖ ≤ |(Complex.log z).re| := by rw [log_re]; exact le_abs_self _
        exact (hlg.trans (log_le_log h1e hzl)).trans (hre_le.trans (abs_re_le_norm (Complex.log z)))
      · have hzu : ‖z‖ ^ 2 ≤ (1 - ε) ^ 2 + ε ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [z, add_re, ofReal_re, mul_re, I_re, mul_zero,
            ofReal_im, I_im, mul_one, sub_self, add_zero, add_im,
            mul_im, zero_add]
          nlinarith [abs_le.mp hy]
        have hzu2 : ‖z‖ ≤ 1 - ε / 2 := by nlinarith only [hzu, hε0, hε4, norm_nonneg z]
        have hlg := log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) hzn1)
        exact (by linarith : ε / 2 ≤ -log ‖z‖).trans ((neg_le_abs _).trans
          (by rw [← log_re]; exact abs_re_le_norm (Complex.log z)))
    · have hre : 0 < z.re := by simp [z]; linarith [(abs_le.mp hx).1]
      have hrat : ε / (1 + ε) ≤ |y| / z.re := by
        rw [hye]
        exact div_le_div_of_nonneg_left hε0.le hre (by simp [z]; linarith [(abs_le.mp hx).2])
      have harg : ε / 2 ≤ |arg z| := by
        rw [arg_of_re_pos_eq_arctan hre]
        have hs : |arctan (z.im / z.re)| = arctan (|y| / z.re) := by
          simp only [z, add_im, ofReal_im, mul_im, ofReal_re,
            I_im, mul_one, I_re, mul_zero, add_zero, zero_add]
          rcases le_or_gt 0 y with hyn | hyn
          · rw [abs_of_nonneg hyn, abs_of_nonneg (arctan_nonneg.mpr (div_nonneg hyn hre.le))]
          · rw [abs_of_neg hyn, show y / z.re = -(-y / z.re) by ring, arctan_neg, abs_neg,
              abs_of_nonneg (arctan_nonneg.mpr (div_nonneg (by linarith) hre.le))]
        rw [hs]; set u : ℝ := ε / (1 + ε)
        have hup : 0 < u := div_pos hε0 (by linarith)
        obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope arctan (fun s => (1 + s ^ 2)⁻¹) hup
          (fun _ _ => Real.continuous_arctan.continuousAt.continuousWithinAt)
          (fun _ _ => hasDerivAt_arctan' _)
        rw [arctan_zero, sub_zero, sub_zero, eq_div_iff hup.ne'] at hceq
        have hlb : u / (1 + u ^ 2) ≤ arctan u := by
          rw [← hceq, inv_mul_eq_div]
          exact div_le_div_of_nonneg_left hup.le (by positivity) (by nlinarith [hc.1, hc.2])
        have h1 : ε / 2 ≤ u / (1 + u ^ 2) := by
          have hp : 0 < 1 + ε := by linarith
          have hp2 : 0 < (1 + ε) ^ 2 + ε ^ 2 := by positivity
          have huq : u / (1 + u ^ 2) = ε * (1 + ε) / ((1 + ε) ^ 2 + ε ^ 2) := by
            simp only [u]; field_simp [hp.ne', hp2.ne']
          rw [huq, div_le_div_iff₀ zero_lt_two hp2]; nlinarith
        exact h1.trans (hlb.trans (arctan_mono hrat))
      exact harg.trans (by simpa [log_im] using abs_im_le_norm (Complex.log z))
  have hlog_ne : -Complex.log z ≠ 0 := fun h => by rw [h, norm_zero] at hlog_lo; linarith
  unfold cauchyIntegrand; rw [norm_div, norm_mul, norm_cpow_real_of_ne_zero _ hlog_ne]
  have htp : 0 < (1 - t) / 2 := half_pos (sub_pos.mpr ht.2)
  have hp : 0 < (ε / 2) ^ (α - 1) := rpow_pos_of_pos (half_pos hε0) _
  refine (div_le_div₀ hp.le (rpow_le_rpow_of_nonpos (half_pos hε0) hlog_lo (by linarith))
    (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) htp)
    (mul_le_mul hzn1 hztn htp.le (le_trans (by norm_num) hzn1))).trans ?_
  rw [div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 3 / 4) htp)]
  have hc : (ε / 2) ^ (α - 1) / ((1 - t) / 2) * ((1 - t) / 2) = (ε / 2) ^ (α - 1) :=
    div_mul_cancel₀ _ htp.ne'
  linarith
private lemma double_stieltjes_finite_bound {α t ε R : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) (hε0 : 0 < ε) (hεm : ε < min (t / 2) ((1 - t) / 2))
    (hε4 : ε < 1 / 4) (hR : 3 < R) :
    |((∫ r in ε..R, upperCutWeight α r / (t + r)) +
        (∫ r in ε..(R - 1), lowerCutWeight α r / (1 + r - t))) -
      t⁻¹ * (-log t) ^ (α - 1)| ≤
    4 / π * (|log (2 * ε)| ^ (α - 1) / (t / 2)) + 8 / π * ((ε / 2) ^ (α - 1) * ε / ((1 - t) / 2)) +
      8 / π * (log R ^ (α - 1) / (R - 1)) := by
  have hεt : ε < t / 2 := (lt_min_iff.mp hεm).1; have hε1 : ε < (1 - t) / 2 := (lt_min_iff.mp hεm).2
  have hεR : 1 + ε < R := by linarith
  set F : ℝ → ℝ → ℂ := fun x y => cauchyIntegrand α t ((x : ℂ) + (y : ℂ) * I)
  set pbox : ℝ → ℝ → ℝ → ℂ := fun x₀ c δ =>
    (∫ x in (x₀ - c)..(x₀ + c), F x c) - (∫ x in (x₀ - c)..(x₀ + c), F x (-c)) -
      I * (∫ y in δ..c, F (x₀ + c) y) + I * (∫ y in δ..c, F (x₀ - c) y) -
      I * (∫ y in (-c)..(-δ), F (x₀ + c) y) + I * (∫ y in (-c)..(-δ), F (x₀ - c) y)
  have hci_hor : ∀ (y : ℝ), y ≠ 0 → ∀ a b : ℝ, IntervalIntegrable (fun x => F x y) volume a b :=
    fun y hy a b => ContinuousOn.intervalIntegrable fun _ _ =>
      ((differentiableAt_cauchyIntegrand ht (Or.inl (by simp [hy]))).continuousAt.comp
        (continuous_ofReal.add continuous_const).continuousAt).continuousWithinAt
  have hpbox : ∀ (x₀ c δ M : ℝ), 0 < δ → δ < c → 0 ≤ M →
      (∀ x y : ℝ, |x - x₀| ≤ c → |y| ≤ c → (|x - x₀| = c ∨ |y| = c) → y ≠ 0 → ‖F x y‖ ≤ M) →
      ‖pbox x₀ c δ‖ ≤ 8 * (M * c) := by
    intro x₀ c δ M hδ0 hδc hM hbd
    have hc0 : 0 < c := hδ0.trans hδc
    have hh : ∀ y : ℝ, |y| = c → ‖∫ x in (x₀ - c)..(x₀ + c), F x y‖ ≤ M * (2 * c) := fun y hy => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun x hx => ?_).trans
        (by rw [show x₀ + c - (x₀ - c) = 2 * c by ring, abs_of_pos (by linarith)])
      rw [Set.uIoc_of_le (by linarith)] at hx
      exact hbd x y (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩) hy.le (Or.inr hy)
        (fun h => by rw [h, abs_zero] at hy; linarith)
    have hv : ∀ x a b : ℝ, |x - x₀| = c → -c ≤ a → a ≤ b → b ≤ c → (b < 0 ∨ 0 < a) →
        ‖∫ y in a..b, F x y‖ ≤ M * c := fun x a b hx ha hab hb hs => by
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun y hy => ?_).trans
        (by rw [abs_of_nonneg (by linarith)]
            refine mul_le_mul_of_nonneg_left ?_ hM
            rcases hs with h | h <;> linarith)
      rw [Set.uIoc_of_le hab] at hy
      exact hbd x y hx.le (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) (Or.inl hx)
        (by rcases hs with h | h <;> linarith [hy.1, hy.2])
    have h1 := hh c (abs_of_pos hc0); have h2 := hh (-c) (by rw [abs_neg, abs_of_pos hc0])
    have hxp : |x₀ + c - x₀| = c := by simp [abs_of_pos hc0]
    have hxm : |x₀ - c - x₀| = c := by simp [abs_of_pos hc0]
    have h3 := hv (x₀ + c) δ c hxp (by linarith) hδc.le le_rfl (Or.inr hδ0)
    have h4 := hv (x₀ - c) δ c hxm (by linarith) hδc.le le_rfl (Or.inr hδ0)
    have h5 := hv (x₀ + c) (-c) (-δ) hxp le_rfl (by linarith) (by linarith) (Or.inl (by linarith))
    have h6 := hv (x₀ - c) (-c) (-δ) hxm le_rfl (by linarith) (by linarith) (Or.inl (by linarith))
    have htri : ∀ a₁ a₂ a₃ a₄ a₅ a₆ : ℂ, ‖a₁ - a₂ - I * a₃ + I * a₄ - I * a₅ + I * a₆‖ ≤
          ‖a₁‖ + ‖a₂‖ + ‖a₃‖ + ‖a₄‖ + ‖a₅‖ + ‖a₆‖ := fun a₁ a₂ a₃ a₄ a₅ a₆ => by
      have s1 := norm_add_le (a₁ - a₂ - I * a₃ + I * a₄ - I * a₅) (I * a₆)
      have s2 := norm_sub_le (a₁ - a₂ - I * a₃ + I * a₄) (I * a₅)
      have s3 := norm_add_le (a₁ - a₂ - I * a₃) (I * a₄); have s4 := norm_sub_le (a₁ - a₂) (I * a₃)
      have s5 := norm_sub_le a₁ a₂
      simp only [norm_mul, Complex.norm_I, one_mul] at s1 s2 s3 s4; linarith
    exact (htri _ _ _ _ _ _).trans (by linarith)
  have hseam : ∀ x δ M : ℝ, 0 < δ → δ < ε → 0 < x → x < 1 → x ≠ t →
      (∀ y : ℝ, |y| ≤ ε → y ≠ 0 → ‖F x y‖ ≤ M) → ‖∫ y in (-δ)..δ, F x y‖ ≤ M * (2 * δ) := by
    intro x δ M hδ0 hδε hx0 hx1 hxt hbd
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := M) fun y hy => ?_).trans
      (by rw [show δ - -δ = 2 * δ by ring, abs_of_pos (by linarith)])
    rw [Set.uIoc_of_le (by linarith)] at hy
    rcases eq_or_ne y 0 with rfl | hy0
    · have hc : ContinuousAt (fun s : ℝ => ‖F x s‖) 0 := ((differentiableAt_cauchyIntegrand ht
          (Or.inr ⟨by simp, by simp [hx0], by simp [hx1], by simp [hxt]⟩)).continuousAt.comp
          (continuous_const.add (continuous_ofReal.mul continuous_const)).continuousAt).norm
      refine le_of_tendsto (hc.continuousWithinAt (s := Ioi 0)).tendsto ?_
      filter_upwards [Ioo_mem_nhdsGT hε0] with s hs
      exact hbd s (by rw [abs_of_pos hs.1]; exact hs.2.le) hs.1.ne'
    · exact hbd y (abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩) hy0
  have halg_δ : ∀ δ ∈ Ioo (0 : ℝ) ε,
      (∫ x in (-R)..(-ε), (F x (-δ) - F x δ)) + (∫ x in (1 + ε)..R, (F x (-δ) - F x δ)) +
        2 * (π : ℂ) * I * ((t⁻¹ * (-log t) ^ (α - 1) : ℝ) : ℂ) =
      -pbox 0 R δ + pbox 0 ε δ + pbox 1 ε δ +
        I * (∫ y in (-δ)..δ, F (1 - ε) y) - I * (∫ y in (-δ)..δ, F ε y) := by
    intro δ ⟨hδ0, hδε⟩
    have hup := halfplane_rect_zero (α := α) ht (a := -R) (b := R) (y₁ := δ) (y₂ := R)
      (Or.inl ⟨hδ0, by linarith⟩)
    have hdn := halfplane_rect_zero (α := α) ht (a := -R) (b := R) (y₁ := -R) (y₂ := -δ)
      (Or.inr ⟨by linarith, by linarith⟩)
    have hb0u := halfplane_rect_zero (α := α) ht (a := -ε) (b := ε) (y₁ := δ) (y₂ := ε)
      (Or.inl ⟨hδ0, hδε⟩)
    have hb0d := halfplane_rect_zero (α := α) ht (a := -ε) (b := ε) (y₁ := -ε) (y₂ := -δ)
      (Or.inr ⟨by linarith, by linarith⟩)
    have hb1u := halfplane_rect_zero (α := α) ht (a := 1 - ε) (b := 1 + ε) (y₁ := δ) (y₂ := ε)
      (Or.inl ⟨hδ0, hδε⟩)
    have hb1d := halfplane_rect_zero (α := α) ht (a := 1 - ε) (b := 1 + ε) (y₁ := -ε) (y₂ := -δ)
      (Or.inr ⟨by linarith, by linarith⟩)
    have hstr := strip_residue_integral hα0 hα1 ht hε0 (by linarith) (by linarith) hδ0
    have hsp : ∀ y : ℝ, y ≠ 0 → ∫ x in (-R)..R, F x y =
        (∫ x in (-R)..(-ε), F x y) + (∫ x in (-ε)..ε, F x y) + (∫ x in ε..(1 - ε), F x y) +
          (∫ x in (1 - ε)..(1 + ε), F x y) + (∫ x in (1 + ε)..R, F x y) := fun y hy => by
      rw [integral_add_adjacent_intervals (hci_hor y hy _ _) (hci_hor y hy _ _),
        integral_add_adjacent_intervals (hci_hor y hy _ _) (hci_hor y hy _ _),
        integral_add_adjacent_intervals (hci_hor y hy _ _) (hci_hor y hy _ _),
        integral_add_adjacent_intervals (hci_hor y hy _ _) (hci_hor y hy _ _)]
    have hsp_u := hsp δ hδ0.ne'; have hδn : -δ ≠ 0 := neg_ne_zero.mpr hδ0.ne'
    have hsp_d := hsp (-δ) hδn
    rw [integral_sub (hci_hor (-δ) hδn _ _) (hci_hor δ hδ0.ne' _ _),
      integral_sub (hci_hor (-δ) hδn _ _) (hci_hor δ hδ0.ne' _ _)]
    dsimp only [pbox, F] at hup hdn hb0u hb0d hb1u hb1d hstr hsp_u hsp_d ⊢
    simp only [zero_sub, zero_add, ofReal_neg, ofReal_sub,
      ofReal_add, ofReal_one] at hup hdn hb0u hb0d hb1u hb1d hstr hsp_u hsp_d ⊢
    linear_combination -hup - hdn + hb0u + hb0d + hb1u + hb1d - hstr + hsp_u - hsp_d
  set M₀ : ℝ := |log (2 * ε)| ^ (α - 1) / (ε * (t / 2))
  have hM₀_nn : 0 ≤ M₀ := div_nonneg (rpow_nonneg (abs_nonneg _) _) (mul_pos hε0 (half_pos ht.1)).le
  have hbd0 : ∀ x y : ℝ, |x| ≤ ε → |y| ≤ ε → (|x| = ε ∨ |y| = ε) → y ≠ 0 → ‖F x y‖ ≤ M₀ := by
    intro x y hx hy hmax _; set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hzl : ε ≤ ‖z‖ := by
      rcases hmax with h | h
      · exact (by simp [z, h] : |z.re| = ε).symm.le.trans (abs_re_le_norm z)
      · exact (by simp [z, h] : |z.im| = ε).symm.le.trans (abs_im_le_norm z)
    have hzh : ‖z‖ ≤ 2 * ε := (norm_add_le _ _).trans (by simpa [two_mul] using add_le_add hx hy)
    have h2ε1 : 2 * ε < 1 := by linarith
    have hlz : |log (2 * ε)| ≤ |log ‖z‖| := by
      rw [abs_of_neg (log_neg (by linarith) h2ε1),
        abs_of_neg (log_neg (lt_of_lt_of_le hε0 hzl) (lt_of_le_of_lt hzh h2ε1))]
      linarith [log_le_log (lt_of_lt_of_le hε0 hzl) hzh]
    have hztn : t / 2 ≤ ‖z - (t : ℂ)‖ := by
      have hre : t - x ≤ |(z - (t : ℂ)).re| := by
        simpa [z] using (by linarith : t - x ≤ -(x - t)).trans (neg_le_abs (x - t))
      linarith [(abs_le.mp hx).2, hre.trans (abs_re_le_norm (z - (t : ℂ)))]
    have hl2 : 0 < |log (2 * ε)| := abs_pos.mpr (log_neg (by linarith) h2ε1).ne
    refine (norm_cauchyIntegrand_le_of_ne_zero hα1
      (fun h => by change z = 0 at h; rw [h, norm_zero] at hzl; linarith)
      (fun h => by change z - (t : ℂ) = 0 at h; rw [h, norm_zero] at hztn; linarith [ht.1])
      (fun h => by rw [h, abs_zero] at hlz; linarith)).trans ?_
    exact div_le_div₀ (by positivity) (rpow_le_rpow_of_nonpos hl2 hlz (by linarith))
      (mul_pos hε0 (half_pos ht.1)) (mul_le_mul hzl hztn (half_pos ht.1).le (hε0.le.trans hzl))
  set M₁ : ℝ := (ε / 2) ^ (α - 1) / ((1 - t) / 2)
  have hM₁_nn : 0 ≤ M₁ :=
    div_nonneg (rpow_nonneg (half_pos hε0).le _) (half_pos (sub_pos.mpr ht.2)).le
  set M₂ : ℝ := log R ^ (α - 1) / (R * (R - 1))
  have hM₂_nn : 0 ≤ M₂ := div_nonneg (rpow_nonneg (log_pos (by linarith : (1 : ℝ) < R)).le _)
    (mul_pos (by linarith) (by linarith)).le
  have hbdR : ∀ x y : ℝ, (|x| = R ∨ |y| = R) → y ≠ 0 → ‖F x y‖ ≤ M₂ := by
    intro x y hmax _; set z : ℂ := (x : ℂ) + (y : ℂ) * I
    have hzn : R ≤ ‖z‖ := by
      rcases hmax with h | h
      · exact (by simp [z, h] : |z.re| = R).symm.le.trans (abs_re_le_norm z)
      · exact (by simp [z, h] : |z.im| = R).symm.le.trans (abs_im_le_norm z)
    have hztn : R - 1 ≤ ‖z - (t : ℂ)‖ := by
      have h2 : ‖(t : ℂ)‖ ≤ 1 := by simp [abs_of_pos ht.1, ht.2.le]
      linarith [norm_sub_norm_le z (t : ℂ)]
    have hlR : 0 < log R := log_pos (by linarith)
    have hlz : log R ≤ log ‖z‖ := log_le_log (by linarith) hzn
    refine (norm_cauchyIntegrand_le_of_ne_zero hα1 (fun h => by rw [h, norm_zero] at hzn; linarith)
      (fun h => by rw [h, norm_zero] at hztn; linarith) (lt_of_lt_of_le hlR hlz).ne').trans ?_
    rw [abs_of_pos (lt_of_lt_of_le hlR hlz)]
    exact div_le_div₀ (rpow_pos_of_pos hlR _).le (rpow_le_rpow_of_nonpos hlR hlz (by linarith))
      (mul_pos (by linarith) (by linarith)) (mul_le_mul hzn hztn (by linarith) (by linarith))
  have hrhs_bound : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      ‖(∫ x in (-R)..(-ε), (F x (-δ) - F x δ)) + (∫ x in (1 + ε)..R, (F x (-δ) - F x δ)) +
        2 * (π : ℂ) * I * ((t⁻¹ * (-log t) ^ (α - 1) : ℝ) : ℂ)‖ ≤
        8 * (M₀ * ε) + 16 * (M₁ * ε) + 8 * (M₂ * R) + (2 * M₀ + 4 * M₁) * δ := by
    filter_upwards [Ioo_mem_nhdsGT hε0] with δ ⟨hδ0, hδε⟩
    rw [halg_δ δ ⟨hδ0, hδε⟩]
    have hA := hpbox 0 R δ M₂ hδ0 (by linarith) hM₂_nn fun x y _ _ hm hy0 =>
      hbdR x y (by simpa using hm) hy0
    have hB := hpbox 0 ε δ M₀ hδ0 hδε hM₀_nn fun x y hx hy hm hy0 =>
      hbd0 x y (by simpa using hx) hy (by simpa using hm) hy0
    have hC := hpbox 1 ε δ (2 * M₁) hδ0 hδε (by positivity) fun x y hx hy hm _ =>
      cauchyIntegrand_box1_bound hα1 ht hε0 hε1 hε4 hx hy hm
    have hs1 := hseam (1 - ε) δ (2 * M₁) hδ0 hδε (by linarith) (by linarith) (by linarith)
      fun y hy _ => cauchyIntegrand_box1_bound hα1 ht hε0 hε1 hε4
        (by simp [abs_of_pos hε0]) hy (Or.inl (by simp [abs_of_pos hε0]))
    have hs2 := hseam ε δ M₀ hδ0 hδε hε0 (by linarith) (by linarith)
      fun y hy hy0 => hbd0 ε y (abs_of_pos hε0).le hy (Or.inl (abs_of_pos hε0)) hy0
    have t1 := norm_sub_le (-pbox 0 R δ + pbox 0 ε δ + pbox 1 ε δ +
      I * ∫ y in (-δ)..δ, F (1 - ε) y) (I * ∫ y in (-δ)..δ, F ε y)
    have t2 := norm_add_le (-pbox 0 R δ + pbox 0 ε δ + pbox 1 ε δ) (I * ∫ y in (-δ)..δ, F (1 - ε) y)
    have t3 := norm_add_le (-pbox 0 R δ + pbox 0 ε δ) (pbox 1 ε δ)
    have t4 := norm_add_le (-pbox 0 R δ) (pbox 0 ε δ)
    simp only [norm_mul, Complex.norm_I, one_mul, norm_neg] at t1 t2 t4; linarith
  have hlhs_lim := ((slit_jump_neg_cut hα0 hα1 ht hε0 (show ε < R by linarith)).add
    (slit_jump_pos_cut hα0 hα1 ht hε0 hεR)).add
    (tendsto_const_nhds (x := 2 * (π : ℂ) * I * ((t⁻¹ * (-log t) ^ (α - 1) : ℝ) : ℂ)))
  have hrhs_lim : Tendsto
      (fun δ : ℝ => 8 * (M₀ * ε) + 16 * (M₁ * ε) + 8 * (M₂ * R) + (2 * M₀ + 4 * M₁) * δ)
      (𝓝[>] 0) (𝓝 (8 * (M₀ * ε) + 16 * (M₁ * ε) + 8 * (M₂ * R))) := by
    have hc : Continuous (fun δ : ℝ =>
        8 * (M₀ * ε) + 16 * (M₁ * ε) + 8 * (M₂ * R) + (2 * M₀ + 4 * M₁) * δ) :=
      continuous_const.add (continuous_const.mul continuous_id')
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hfin := le_of_tendsto_of_tendsto hlhs_lim.norm hrhs_lim hrhs_bound
  have hdiv : |(∫ r in ε..R, upperCutWeight α r / (t + r)) +
      (∫ r in ε..(R - 1), lowerCutWeight α r / (1 + r - t)) -
      t⁻¹ * (-log t) ^ (α - 1)| ≤
      (8 * (M₀ * ε) + 16 * (M₁ * ε) + 16 * (M₂ * R)) / (2 * π) := by
    rw [le_div_iff₀ (mul_pos zero_lt_two pi_pos), mul_comm _ (2 * π)]
    refine le_trans ?_ (hfin.trans (by nlinarith only [hM₀_nn, hM₁_nn, hM₂_nn, hε0, hR]))
    have hfac : -(2 * (π : ℂ) * I) * (((∫ r in ε..R, upperCutWeight α r / (t + r)) : ℝ) : ℂ) +
        -(2 * (π : ℂ) * I) * (((∫ r in ε..(R - 1), lowerCutWeight α r / (1 + r - t)) : ℝ) : ℂ) +
        2 * (π : ℂ) * I * ((t⁻¹ * (-log t) ^ (α - 1) : ℝ) : ℂ) = -(2 * (π : ℂ) * I *
          ((((∫ r in ε..R, upperCutWeight α r / (t + r)) +
            (∫ r in ε..(R - 1), lowerCutWeight α r / (1 + r - t)) -
            t⁻¹ * (-log t) ^ (α - 1) : ℝ) : ℂ))) := by push_cast; ring
    rw [hfac, norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, norm_real,
      norm_of_nonneg pi_pos.le, Complex.norm_I, mul_one, norm_real,
      norm_eq_abs]
  refine hdiv.trans_eq ?_
  simp only [M₀, M₁, M₂]
  have hpi : π ≠ 0 := pi_pos.ne'; have hRne : R ≠ 0 := by linarith
  field_simp [hpi, hε0.ne', hRne]; ring
private lemma double_stieltjes_log_kernel {α t : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (ht : t ∈ Ioo (0 : ℝ) 1) :
    IntegrableOn (fun r : ℝ => upperCutWeight α r / (t + r)) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ => lowerCutWeight α r / (1 + r - t)) (Ioi 0) ∧
      t⁻¹ * (-log t) ^ (α - 1) = (∫ r in Ioi (0 : ℝ), upperCutWeight α r / (t + r)) +
          (∫ r in Ioi (0 : ℝ), lowerCutWeight α r / (1 + r - t)) := by
  set f₁ : ℝ → ℝ := fun r => upperCutWeight α r / (t + r)
  set f₂ : ℝ → ℝ := fun r => lowerCutWeight α r / (1 + r - t)
  have hf₁_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < f₁ r := fun r (hr : 0 < r) =>
    div_pos (upperCutWeight_pos hα0 hα1 hr) (by linarith [ht.1])
  have hf₂_pos : ∀ r ∈ Ioi (0 : ℝ), 0 < f₂ r := fun r (hr : 0 < r) =>
    div_pos (lowerCutWeight_pos hα0 hα1 hr) (by linarith [ht.2])
  have hf₁_cont : ContinuousOn f₁ (Ioi 0) := by
    refine ContinuousOn.div ?_ (continuousOn_const.add continuousOn_id)
      fun r (hr : 0 < r) => by dsimp; linarith [ht.1]
    unfold upperCutWeight
    refine (((continuousOn_const.mul continuousOn_id).inv₀ fun r (hr : 0 < r) =>
      mul_ne_zero pi_pos.ne' hr.ne').mul
      ((((Real.continuousOn_log.mono fun r (hr : 0 < r) => hr.ne').pow 2).add
        continuousOn_const).rpow_const fun _ _ => Or.inl (by dsimp; positivity))).mul
      (continuous_sin.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add
        (Real.continuous_arctan.comp_continuousOn
          ((Real.continuousOn_log.mono fun r (hr : 0 < r) => hr.ne').div_const _)))))
  have hf₂_cont : ContinuousOn f₂ (Ioi 0) := by
    refine ContinuousOn.div ?_ ((continuousOn_const.add continuousOn_id).sub continuousOn_const)
      fun r (hr : 0 < r) => by dsimp; linarith [ht.2]
    unfold lowerCutWeight
    exact (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
      fun r (hr : 0 < r) => mul_ne_zero pi_pos.ne' (by dsimp; linarith)).mul
      (((continuousOn_const.add continuousOn_id).log fun r (hr : 0 < r) =>
        by dsimp; linarith).rpow_const fun r (hr : 0 < r) =>
        Or.inl (log_pos (by dsimp; linarith)).ne')
  set ε₀ : ℝ := min (min (t / 2) ((1 - t) / 2)) (1 / 4) / 2
  have hε₀ : 0 < ε₀ := by
    simp only [ε₀]
    exact half_pos (lt_min (lt_min (half_pos ht.1) (half_pos (sub_pos.mpr ht.2))) (by norm_num))
  have hε₀_m : ∀ ε ∈ Ioo (0 : ℝ) (2 * ε₀),
      ε < min (t / 2) ((1 - t) / 2) ∧ ε < 1 / 4 := fun ε hε => by
    have h2 : 2 * ε₀ = min (min (t / 2) ((1 - t) / 2)) (1 / 4) := by simp only [ε₀]; ring
    rw [h2] at hε
    exact ⟨lt_of_lt_of_le hε.2 (min_le_left _ _), lt_of_lt_of_le hε.2 (min_le_right _ _)⟩
  set K_bd : ℝ := t⁻¹ * (-log t) ^ (α - 1) + (4 / π) * (|log (2 * ε₀)| ^ (α - 1) / (t / 2)) +
    (8 / π) * ((ε₀ / 2) ^ (α - 1) * ε₀ / ((1 - t) / 2)) +
    (8 / π) * (log 4 ^ (α - 1) / 3)
  have hbox_le : ∀ ε ∈ Ioo (0 : ℝ) ε₀, ∀ R : ℝ, 4 ≤ R →
      (∫ r in ε..R, f₁ r) + (∫ r in ε..(R - 1), f₂ r) ≤ K_bd := by
    intro ε hε R hR
    have ⟨hm1, hm2⟩ := hε₀_m ε ⟨hε.1, by linarith [hε.2]⟩
    have hf := (abs_le.mp (double_stieltjes_finite_bound (R := R) hα0 hα1 ht hε.1 hm1 hm2
      (by linarith [hR]))).2
    have h2ε0 : 2 * ε₀ < 1 := by
      have ⟨_, h4⟩ := hε₀_m ε₀ ⟨hε₀, by linarith⟩; linarith
    have he1 : |log (2 * ε)| ^ (α - 1) ≤ |log (2 * ε₀)| ^ (α - 1) := by
      have hl : |log (2 * ε₀)| ≤ |log (2 * ε)| := by
        rw [abs_of_neg (log_neg (by linarith) h2ε0),
          abs_of_neg (log_neg (by linarith [hε.1]) (by linarith [hε.2, h2ε0]))]
        have hll := log_le_log (by linarith [hε.1] : 0 < 2 * ε)
          (by linarith [hε.2] : 2 * ε ≤ 2 * ε₀)
        linarith
      exact rpow_le_rpow_of_nonpos (abs_pos.mpr (log_neg (by linarith) h2ε0).ne) hl (by linarith)
    have he2 : (ε / 2) ^ (α - 1) * ε ≤ (ε₀ / 2) ^ (α - 1) * ε₀ := by
      have h1 : (ε / 2) ^ (α - 1) * ε = 2 * (ε / 2) ^ α := by
        have hp1 := (rpow_add (half_pos hε.1) (α - 1) 1).symm
        rw [rpow_one, show α - 1 + 1 = α by ring] at hp1
        calc (ε / 2) ^ (α - 1) * ε = 2 * ((ε / 2) ^ (α - 1) * (ε / 2)) := by ring
          _ = 2 * (ε / 2) ^ α := by rw [hp1]
      have h2 : (ε₀ / 2) ^ (α - 1) * ε₀ = 2 * (ε₀ / 2) ^ α := by
        have hp1 := (rpow_add (half_pos hε₀) (α - 1) 1).symm
        rw [rpow_one, show α - 1 + 1 = α by ring] at hp1
        calc (ε₀ / 2) ^ (α - 1) * ε₀ = 2 * ((ε₀ / 2) ^ (α - 1) * (ε₀ / 2)) := by ring
          _ = 2 * (ε₀ / 2) ^ α := by rw [hp1]
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_left
        (rpow_le_rpow (by linarith [hε.1]) (by linarith [hε.2]) hα0.le) zero_le_two
    have he3 : log R ^ (α - 1) / (R - 1) ≤ log 4 ^ (α - 1) / 3 := div_le_div₀ (by positivity)
        (rpow_le_rpow_of_nonpos (log_pos (by norm_num))
          (log_le_log (by norm_num) hR) (by linarith))
        (by norm_num) (by linarith)
    have hd1 : (4 / π) * (|log (2 * ε)| ^ (α - 1) / (t / 2)) ≤
        (4 / π) * (|log (2 * ε₀)| ^ (α - 1) / (t / 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he1 (by linarith [ht.1]))
        (by positivity)
    have hd2 : (8 / π) * ((ε / 2) ^ (α - 1) * ε / ((1 - t) / 2)) ≤
        (8 / π) * ((ε₀ / 2) ^ (α - 1) * ε₀ / ((1 - t) / 2)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he2 (by linarith [ht.2]))
        (by positivity)
    have hd3 : (8 / π) * (log R ^ (α - 1) / (R - 1)) ≤
        (8 / π) * (log 4 ^ (α - 1) / 3) := mul_le_mul_of_nonneg_left he3 (by positivity)
    simp only [f₁, f₂, K_bd] at hf ⊢; linarith
  have hint_of_bdd : ∀ (g : ℝ → ℝ), ContinuousOn g (Ioi 0) → (∀ r ∈ Ioi (0 : ℝ), 0 < g r) →
      (∀ n : ℕ, ∫ r in (ε₀ / ((n : ℝ) + 2))..((n : ℝ) + 5), g r ≤ K_bd) →
      IntegrableOn g (Ioi 0) := by
    intro g hgc hgp hgb
    have hmeas : AEMeasurable (fun r => ENNReal.ofReal (g r)) (volume.restrict (Ioi 0)) :=
      (hgc.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal
    set seq : ℕ → ℝ → ℝ≥0∞ := fun n r =>
      (Ioc (ε₀ / ((n : ℝ) + 2)) ((n : ℝ) + 5)).indicator (fun x => ENNReal.ofReal (g x)) r
    have hmono : Monotone seq := fun m n hmn r => by
      have hmnr : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      by_cases hrm : r ∈ Ioc (ε₀ / ((m : ℝ) + 2)) ((m : ℝ) + 5)
      · have hrn : r ∈ Ioc (ε₀ / ((n : ℝ) + 2)) ((n : ℝ) + 5) :=
          ⟨lt_of_le_of_lt (div_le_div_of_nonneg_left hε₀.le (by positivity) (by linarith)) hrm.1,
            by linarith [hrm.2]⟩
        simp only [seq, Set.indicator_of_mem hrm, Set.indicator_of_mem hrn, le_rfl]
      · simp only [seq, Set.indicator_of_notMem hrm, zero_le]
    have hsup : ∀ r ∈ Ioi (0 : ℝ), (⨆ n : ℕ, seq n r) = ENNReal.ofReal (g r) := by
      intro r (hr : 0 < r)
      refine le_antisymm (iSup_le fun n => Set.indicator_le_self _ _ r) ?_
      obtain ⟨n₁, hn₁⟩ := exists_nat_gt (ε₀ / r)
      obtain ⟨n₂, hn₂⟩ := exists_nat_gt r; set N : ℕ := max n₁ n₂
      refine le_trans ?_ (le_iSup (fun n => seq n r) N)
      have hlo : ε₀ / ((N : ℝ) + 2) < r := by
        rw [div_lt_iff₀ (by positivity)]
        have : ε₀ / r < (N : ℝ) := lt_of_lt_of_le hn₁ (Nat.cast_le.mpr (le_max_left _ _))
        have := (div_lt_iff₀ hr).mp this
        nlinarith
      have hhi : r ≤ (N : ℝ) + 5 := by
        have : r < (N : ℝ) := lt_of_lt_of_le hn₂ (Nat.cast_le.mpr (le_max_right _ _)); linarith
      have hmem : r ∈ Ioc (ε₀ / ((N : ℝ) + 2)) ((N : ℝ) + 5) := ⟨hlo, hhi⟩
      simp only [seq, Set.indicator_of_mem hmem, le_rfl]
    have hlint : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) ≤ ENNReal.ofReal K_bd := by
      rw [← setLIntegral_congr_fun measurableSet_Ioi (fun r hr => hsup r hr)]
      have hseq_m : ∀ n : ℕ, AEMeasurable (seq n) (volume.restrict (Ioi 0)) := fun n =>
        ((hgc.aestronglyMeasurable measurableSet_Ioi).aemeasurable.ennreal_ofReal).indicator
          measurableSet_Ioc
      have hmono_ae : ∀ᵐ r ∂volume.restrict (Ioi (0 : ℝ)), Monotone (fun n => seq n r) :=
        ae_of_all _ fun r m n hmn => hmono hmn r
      rw [lintegral_iSup' hseq_m hmono_ae]
      refine iSup_le fun n => ?_
      simp only [seq]
      rw [lintegral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (by positivity)))]
      have ha : ε₀ / ((n : ℝ) + 2) ≤ (n : ℝ) + 5 :=
        le_trans (div_le_self hε₀.le (by linarith)) (by linarith [hε₀_m ε₀ ⟨hε₀, by linarith⟩])
      have hsub_i : Icc (ε₀ / ((n : ℝ) + 2)) ((n : ℝ) + 5) ⊆ Ioi (0 : ℝ) := fun x hx =>
        lt_of_lt_of_le (div_pos hε₀ (by linarith)) hx.1
      have hgi : IntegrableOn g (Ioc (ε₀ / ((n : ℝ) + 2)) ((n : ℝ) + 5)) :=
        (hgc.mono hsub_i).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      rw [← ofReal_integral_eq_lintegral_ofReal hgi
        (ae_restrict_of_forall_mem measurableSet_Ioc fun x hx =>
          (hgp x (lt_of_lt_of_le (by positivity) hx.1.le)).le),
        ← integral_of_le ha]
      exact ofReal_le_ofReal (hgb n)
    refine ⟨hgc.aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    have hcongr : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal ‖g r‖ =
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (g r) :=
      setLIntegral_congr_fun measurableSet_Ioi fun r hr => by
        rw [norm_of_nonneg (hgp r hr).le]
    rw [hcongr]; exact lt_of_le_of_lt hlint ofReal_lt_top
  have hnn_int : ∀ (g : ℝ → ℝ), (∀ r ∈ Ioi (0 : ℝ), 0 < g r) →
      ∀ a b : ℝ, 0 < a → a ≤ b → 0 ≤ ∫ r in a..b, g r := fun g hgp a b ha hab => by
    rw [integral_of_le hab]
    exact setIntegral_nonneg measurableSet_Ioc fun r hr => (hgp r (lt_trans ha hr.1)).le
  have hint1 : IntegrableOn f₁ (Ioi 0) := hint_of_bdd f₁ hf₁_cont hf₁_pos fun n => by
    have ha : ε₀ / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) ε₀ := ⟨by positivity, div_lt_self hε₀ (by linarith)⟩
    have h2nn := hnn_int f₂ hf₂_pos (ε₀ / ((n : ℝ) + 2)) ((n : ℝ) + 5 - 1) ha.1
      (by linarith [ha.2, (hε₀_m ε₀ ⟨hε₀, by linarith⟩).2])
    linarith [hbox_le _ ha ((n : ℝ) + 5) (by linarith)]
  have hint2 : IntegrableOn f₂ (Ioi 0) := hint_of_bdd f₂ hf₂_cont hf₂_pos fun n => by
    have ha : ε₀ / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) ε₀ := ⟨by positivity, div_lt_self hε₀ (by linarith)⟩
    have h1nn := hnn_int f₁ hf₁_pos (ε₀ / ((n : ℝ) + 2)) ((n : ℝ) + 6) ha.1
      (by linarith [ha.2, (hε₀_m ε₀ ⟨hε₀, by linarith⟩).2])
    have hb := hbox_le _ ha ((n : ℝ) + 6) (by linarith)
    rw [show (n : ℝ) + 6 - 1 = (n : ℝ) + 5 by ring] at hb; linarith
  refine ⟨hint1, hint2, ?_⟩
  have hseq_a : Tendsto (fun n : ℕ => ε₀ / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hseq_b1 : Tendsto (fun n : ℕ => (n : ℝ) + 6) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hseq_b2 : Tendsto (fun n : ℕ => (n : ℝ) + 5) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlim_int : ∀ (g : ℝ → ℝ), IntegrableOn g (Ioi 0) → ∀ b : ℕ → ℝ, Tendsto b atTop atTop →
      Tendsto (fun n : ℕ => ∫ r in (ε₀ / ((n : ℝ) + 2))..(b n), g r) atTop
        (𝓝 (∫ r in Ioi (0 : ℝ), g r)) := by
    intro g hgi b hb
    have h1 : Tendsto (fun n : ℕ => ∫ r in (ε₀ / ((n : ℝ) + 2))..(1 : ℝ), g r) atTop
        (𝓝 (∫ r in (0 : ℝ)..1, g r)) := by
      have hg01 : IntegrableOn g (Ioc 0 1) := hgi.mono_set Ioc_subset_Ioi_self
      have hrew : ∀ n : ℕ, ∫ r in (ε₀ / ((n : ℝ) + 2))..(1 : ℝ), g r =
          ∫ r in Ioc (0 : ℝ) 1, (Ioc (ε₀ / ((n : ℝ) + 2)) 1).indicator g r := fun n => by
        have han : 0 < ε₀ / ((n : ℝ) + 2) := div_pos hε₀ (by positivity)
        have han1 : ε₀ / ((n : ℝ) + 2) ≤ 1 := le_trans (div_le_self hε₀.le (by linarith))
          (by linarith [(hε₀_m ε₀ ⟨hε₀, by linarith⟩).2])
        rw [integral_of_le han1, integral_indicator measurableSet_Ioc,
          Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (Ioc_subset_Ioc han.le le_rfl)]
      simp_rw [hrew, integral_of_le zero_le_one]
      refine tendsto_integral_of_dominated_convergence (fun r => ‖g r‖)
        (fun _ => hg01.aestronglyMeasurable.indicator measurableSet_Ioc) hg01.norm
        (fun _ => ae_of_all _ fun r => norm_indicator_le_norm_self g r)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr => ?_)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hseq_a.eventually (gt_mem_nhds hr.1)] with n hn
      have hrm : r ∈ Ioc (ε₀ / ((n : ℝ) + 2)) 1 := ⟨hn, hr.2⟩
      exact (Set.indicator_of_mem hrm g).symm
    have h2 : Tendsto (fun n : ℕ => ∫ r in (1 : ℝ)..(b n), g r) atTop
        (𝓝 (∫ r in Ioi (1 : ℝ), g r)) :=
      intervalIntegral_tendsto_integral_Ioi 1 (hgi.mono_set (Ioi_subset_Ioi zero_le_one)) hb
    have hsum : (∫ r in (0 : ℝ)..1, g r) + (∫ r in Ioi (1 : ℝ), g r) =
        ∫ r in Ioi (0 : ℝ), g r := by
      have hdisj : Disjoint (Ioc (0 : ℝ) 1) (Ioi 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2 h2
      have hunion := setIntegral_union hdisj measurableSet_Ioi
        (hgi.mono_set Ioc_subset_Ioi_self) (hgi.mono_set (Ioi_subset_Ioi zero_le_one))
      rw [Ioc_union_Ioi_eq_Ioi zero_le_one] at hunion
      rw [integral_of_le zero_le_one, ← hunion]
    rw [← hsum]
    refine (h1.add h2).congr' ?_
    filter_upwards [hb.eventually_ge_atTop 1] with n hbn
    have han : 0 < ε₀ / ((n : ℝ) + 2) := by positivity
    have han1 : ε₀ / ((n : ℝ) + 2) ≤ 1 := le_trans (div_le_self hε₀.le (by linarith))
        (by linarith [(hε₀_m ε₀ ⟨hε₀, by linarith⟩).2])
    exact (integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le han1).mpr
        (hgi.mono_set fun x hx => lt_trans han hx.1))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hbn).mpr
        (hgi.mono_set fun x hx => lt_trans zero_lt_one hx.1)))
  have hl1 := hlim_int f₁ hint1 _ hseq_b1; have hl2 := hlim_int f₂ hint2 _ hseq_b2
  have herr : Tendsto (fun n : ℕ =>
      (4 / π) * (|log (2 * (ε₀ / ((n : ℝ) + 2)))| ^ (α - 1) / (t / 2)) +
      (8 / π) * (((ε₀ / ((n : ℝ) + 2)) / 2) ^ (α - 1) * (ε₀ / ((n : ℝ) + 2)) / ((1 - t) / 2)) +
      (8 / π) * (log ((n : ℝ) + 6) ^ (α - 1) / (((n : ℝ) + 6) - 1)))
      atTop (𝓝 0) := by
    have he1 : Tendsto (fun n : ℕ => |log (2 * (ε₀ / ((n : ℝ) + 2)))| ^ (α - 1)) atTop (𝓝 0) := by
      have ha2 : Tendsto (fun n : ℕ => 2 * (ε₀ / ((n : ℝ) + 2))) atTop (𝓝 0) := by
        simpa using hseq_a.const_mul 2
      have hlog : Tendsto (fun n : ℕ => |log (2 * (ε₀ / ((n : ℝ) + 2)))|) atTop atTop :=
        tendsto_abs_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ha2
            (Eventually.of_forall fun n => mul_pos zero_lt_two (div_pos hε₀ (by positivity)))))
      exact ((tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).comp hlog).congr
        fun _ => by dsimp; congr 1; ring
    have he2 : Tendsto (fun n : ℕ =>
        ((ε₀ / ((n : ℝ) + 2)) / 2) ^ (α - 1) * (ε₀ / ((n : ℝ) + 2))) atTop (𝓝 0) := by
      have hcongr : ∀ n : ℕ, ((ε₀ / ((n : ℝ) + 2)) / 2) ^ (α - 1) * (ε₀ / ((n : ℝ) + 2)) =
            2 * ((ε₀ / ((n : ℝ) + 2)) / 2) ^ α := fun n => by
        set u : ℝ := (ε₀ / ((n : ℝ) + 2)) / 2; have hu : 0 < u := by positivity
        have : ε₀ / ((n : ℝ) + 2) = 2 * u := by simp [u]; ring
        rw [this, mul_comm (2 : ℝ) u, ← mul_assoc, ← rpow_add_one hu.ne',
          show α - 1 + 1 = α by ring, mul_comm]
      simp_rw [hcongr]
      have h0 : Tendsto (fun n : ℕ => ((ε₀ / ((n : ℝ) + 2)) / 2) ^ α) atTop (𝓝 0) := by
        have hd2 : Tendsto (fun n : ℕ => (ε₀ / ((n : ℝ) + 2)) / 2) atTop (𝓝 0) := by
          simpa using hseq_a.div_const 2
        have hrc := (continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto
        rw [zero_rpow hα0.ne'] at hrc; exact hrc.comp hd2
      simpa using h0.const_mul 2
    have he3 : Tendsto (fun n : ℕ =>
        log ((n : ℝ) + 6) ^ (α - 1) / (((n : ℝ) + 6) - 1)) atTop (𝓝 0) := by
      have hnum : Tendsto (fun n : ℕ => log ((n : ℝ) + 6) ^ (α - 1)) atTop (𝓝 0) :=
        ((tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).comp
          (tendsto_log_atTop.comp hseq_b1)).congr fun _ => by dsimp; congr 1; ring
      have hden : Tendsto (fun n : ℕ => (((n : ℝ) + 6) - 1)⁻¹) atTop (𝓝 0) := by
        have hb : Tendsto (fun n : ℕ => ((n : ℝ) + 6) - 1) atTop atTop :=
          hseq_b2.congr fun _ => by ring
        exact tendsto_inv_atTop_zero.comp hb
      simpa [div_eq_mul_inv] using hnum.mul hden
    simpa using (((he1.div_const _).const_mul _).add
      ((he2.div_const _).const_mul _)).add (he3.const_mul _)
  have hdiff_zero : Tendsto (fun n : ℕ =>
      |(∫ r in (ε₀ / ((n : ℝ) + 2))..((n : ℝ) + 6), f₁ r) +
        (∫ r in (ε₀ / ((n : ℝ) + 2))..((n : ℝ) + 5), f₂ r) -
        t⁻¹ * (-log t) ^ (α - 1)|) atTop (𝓝 0) := squeeze_zero (fun _ => abs_nonneg _) (fun n => by
      have ha : ε₀ / ((n : ℝ) + 2) ∈ Ioo (0 : ℝ) ε₀ :=
        ⟨by positivity, div_lt_self hε₀ (by linarith)⟩
      have ⟨hm1, hm2⟩ := hε₀_m _ ⟨ha.1, by linarith [ha.2]⟩
      have hn6 : (3 : ℝ) < (n : ℝ) + 6 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hf := double_stieltjes_finite_bound hα0 hα1 ht ha.1 hm1 hm2 hn6
      simpa [f₁, f₂, show (n : ℝ) + 6 - 1 = (n : ℝ) + 5 by ring] using hf) herr
  have hlim_abs := ((hl1.add hl2).sub (tendsto_const_nhds (x := t⁻¹ * (-log t) ^ (α - 1)))).abs
  have habs0 := tendsto_nhds_unique hlim_abs hdiff_zero; linarith [abs_eq_zero.mp habs0]

/-! #### Assembly of the exact spectral Laplace representation -/
private lemma moment_eq_stieltjes_integral {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (m : ℕ) :
    IntegrableOn (fun r : ℝ =>
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * upperCutWeight α r) (Ioi 0) ∧
      IntegrableOn (fun r : ℝ =>
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * lowerCutWeight α r) (Ioi 0) ∧
      (-1 : ℝ) ^ (m + 1) * gammaMoment α (m + 1) =
        -(2 ^ (-α) * Gamma (1 - α) / ((m + 1 : ℕ) : ℝ)) * ∫ r in Ioi (0 : ℝ),
            (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) *
              (upperCutWeight α r + (-1 : ℝ) ^ m * lowerCutWeight α r) := by
  obtain ⟨C, hCpos, hC⟩ := rodFunc_bound m
  have hfub : ∀ (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ),
      ContinuousOn w (Ioi 0) → (∀ r ∈ Ioi (0 : ℝ), 0 < w r) →
      ContinuousOn (fun p : ℝ × ℝ => K p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) →
      (∀ t ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioi (0 : ℝ), 0 < K t r) →
      (∀ t ∈ Ioo (0 : ℝ) 1, IntegrableOn (fun r => w r * K t r) (Ioi 0) ∧
        ∫ r in Ioi (0 : ℝ), w r * K t r ≤ t⁻¹ * (-log t) ^ (α - 1)) →
      IntegrableOn (fun r => w r * ∫ t in Ioo (0 : ℝ) 1, K t r * rodFunc m m t) (Ioi 0) ∧
        ∫ t in Ioo (0 : ℝ) 1, (∫ r in Ioi (0 : ℝ), w r * K t r) * rodFunc m m t =
          ∫ r in Ioi (0 : ℝ), w r * ∫ t in Ioo (0 : ℝ) 1, K t r * rodFunc m m t := by
    intro w K hwc hwp hKc hKp hKbd
    have hprod : Integrable (fun p : ℝ × ℝ => w p.2 * K p.1 p.2 * rodFunc m m p.1)
        ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
      have hmeas : AEStronglyMeasurable (fun p : ℝ × ℝ => w p.2 * K p.1 p.2 * rodFunc m m p.1)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        rw [Measure.prod_restrict]
        refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioi)
        exact ((hwc.comp continuousOn_snd fun p hp => hp.2).mul hKc).mul
          ((continuousOn_rodFunc le_rfl).comp continuousOn_fst fun p hp => ⟨hp.1.1.le, hp.1.2.le⟩)
      rw [integrable_prod_iff hmeas]
      refine ⟨ae_restrict_of_forall_mem measurableSet_Ioo fun t ht =>
        Integrable.mul_const (hKbd t ht).1 (rodFunc m m t), ?_⟩
      refine ((integrableOn_log_weight_half hα0 hα1).const_mul C).mono' ?_
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
      · exact hmeas.norm.integral_prod_right'
      · have h1 : ∫ r in Ioi (0 : ℝ), ‖w r * K t r * rodFunc m m t‖ =
            (∫ r in Ioi (0 : ℝ), w r * K t r) * |rodFunc m m t| := by
          rw [← integral_mul_const]
          exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by
            rw [norm_eq_abs, abs_mul, abs_of_pos (mul_pos (hwp r hr) (hKp t ht r hr))]
        rw [h1, norm_of_nonneg (mul_nonneg (setIntegral_nonneg measurableSet_Ioi fun r hr =>
          (mul_pos (hwp r hr) (hKp t ht r hr)).le) (abs_nonneg _))]
        calc (∫ r in Ioi (0 : ℝ), w r * K t r) * |rodFunc m m t|
              ≤ (t⁻¹ * (-log t) ^ (α - 1)) * (C * (t * (1 - t)) ^ ((1 : ℝ) / 2)) :=
                mul_le_mul (hKbd t ht).2 (hC t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _)
                  (mul_nonneg (inv_nonneg.mpr ht.1.le)
                    (rpow_nonneg (neg_pos.mpr (log_neg ht.1 ht.2)).le _))
          _ = C * (t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2)) := by ring
    refine ⟨?_, ?_⟩
    · have hint_r : IntegrableOn (fun r => ∫ t in Ioo (0 : ℝ) 1,
          w r * K t r * rodFunc m m t) (Ioi 0) := hprod.integral_prod_right
      refine IntegrableOn.congr_fun hint_r (fun r _ => ?_) measurableSet_Ioi
      simp_rw [mul_assoc]
      exact integral_const_mul (w r) _
    · have hsw : (∫ t in Ioo (0 : ℝ) 1, ∫ r in Ioi (0 : ℝ), w r * K t r * rodFunc m m t) =
          ∫ r in Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1, w r * K t r * rodFunc m m t :=
        integral_integral_swap hprod
      have hl : ∫ t in Ioo (0 : ℝ) 1, (∫ r in Ioi (0 : ℝ), w r * K t r) * rodFunc m m t =
          ∫ t in Ioo (0 : ℝ) 1, ∫ r in Ioi (0 : ℝ), w r * K t r * rodFunc m m t :=
        setIntegral_congr_fun measurableSet_Ioo fun t _ => (integral_mul_const _ _).symm
      have hr : ∫ r in Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1, w r * K t r * rodFunc m m t =
          ∫ r in Ioi (0 : ℝ), w r * ∫ t in Ioo (0 : ℝ) 1, K t r * rodFunc m m t :=
        setIntegral_congr_fun measurableSet_Ioi fun r _ => by
          simp_rw [mul_assoc]; exact integral_const_mul (w r) _
      exact hl.trans (hsw.trans hr)
  have hcw1 : ContinuousOn (upperCutWeight α) (Ioi 0) := by
    unfold upperCutWeight
    exact (((continuousOn_const.mul continuousOn_id).inv₀ fun r (hr : 0 < r) =>
      mul_ne_zero pi_pos.ne' hr.ne').mul
      ((((Real.continuousOn_log.mono fun r (hr : 0 < r) => hr.ne').pow 2).add
        continuousOn_const).rpow_const fun _ _ => Or.inl (by dsimp; positivity))).mul
      (continuous_sin.comp_continuousOn (continuousOn_const.mul (continuousOn_const.add
        (Real.continuous_arctan.comp_continuousOn
          ((Real.continuousOn_log.mono fun r (hr : 0 < r) => hr.ne').div_const _)))))
  have hcw2 : ContinuousOn (lowerCutWeight α) (Ioi 0) := by
    unfold lowerCutWeight
    exact (continuousOn_const.div (continuousOn_const.mul (continuousOn_const.add continuousOn_id))
      fun r (hr : 0 < r) => mul_ne_zero pi_pos.ne' (by dsimp; linarith)).mul
      (((continuousOn_const.add continuousOn_id).log fun r (hr : 0 < r) =>
        by dsimp; linarith).rpow_const fun r (hr : 0 < r) =>
        Or.inl (log_pos (by dsimp; linarith)).ne')
  have hf1 := hfub (upperCutWeight α) (fun t r => (t + r)⁻¹) hcw1
    (fun r hr => upperCutWeight_pos hα0 hα1 hr)
    ((continuousOn_fst.add continuousOn_snd).inv₀ fun p hp => ne_of_gt (add_pos hp.1.1 hp.2))
    (fun t ht r (hr : 0 < r) => inv_pos.mpr (by linarith [ht.1]))
    (fun t ht => by
      obtain ⟨hi1, _, heq⟩ := double_stieltjes_log_kernel hα0 hα1 ht
      refine ⟨by simpa [div_eq_mul_inv] using hi1, ?_⟩
      have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ), lowerCutWeight α r / (1 + r - t) :=
        setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) =>
          (div_pos (lowerCutWeight_pos hα0 hα1 hr) (by linarith [ht.2])).le
      simp_rw [← div_eq_mul_inv]
      linarith)
  have hf2 := hfub (lowerCutWeight α) (fun t r => (1 + r - t)⁻¹) hcw2
    (fun r hr => lowerCutWeight_pos hα0 hα1 hr)
    (((continuousOn_const.add continuousOn_snd).sub continuousOn_fst).inv₀
      fun p hp => ne_of_gt (by
          have h1 : p.1 < 1 := hp.1.2; have h2 : 0 < p.2 := hp.2; dsimp; linarith))
    (fun t ht r (hr : 0 < r) => inv_pos.mpr (by linarith [ht.2]))
    (fun t ht => by
      obtain ⟨_, hi2, heq⟩ := double_stieltjes_log_kernel hα0 hα1 ht
      refine ⟨by simpa [div_eq_mul_inv] using hi2, ?_⟩
      have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ), upperCutWeight α r / (t + r) :=
        setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) =>
          (div_pos (upperCutWeight_pos hα0 hα1 hr) (by linarith [ht.1])).le
      simp_rw [← div_eq_mul_inv]
      linarith)
  set c_m : ℝ := sqrt π * Gamma ((m : ℝ) + 3 / 2) / ((m + 1 : ℕ) : ℝ)
  have hcm_pos : 0 < c_m := div_pos (mul_pos (sqrt_pos.mpr pi_pos)
    (Gamma_pos_of_pos (by positivity))) (by positivity)
  have hker1 : ∀ r ∈ Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1, (t + r)⁻¹ * rodFunc m m t =
        c_m * (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) := fun r (hr : 0 < r) => by
    rw [rodFunc_cauchy_kernel m hr, poisson_beta_kernel m hr, Nat.factorial_succ]; simp only [c_m]
    have hfm : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [hfm, hm1]
  have hker2 : ∀ r ∈ Ioi (0 : ℝ), ∫ t in Ioo (0 : ℝ) 1, (1 + r - t)⁻¹ * rodFunc m m t =
        (-1 : ℝ) ^ m * c_m * (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) :=
    fun r (hr : 0 < r) => by
      rw [rodFunc_cauchy_kernel_sub m hr, mul_assoc, ← rodFunc_cauchy_kernel m hr, hker1 r hr,
        ← mul_assoc]
  have hint_q1 : IntegrableOn (fun r : ℝ =>
      (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * upperCutWeight α r) (Ioi 0) := by
    refine IntegrableOn.congr_fun (hf1.1.const_mul c_m⁻¹) (fun r hr => ?_) measurableSet_Ioi
    rw [hker1 r hr]; field_simp [hcm_pos.ne']
  have hint_q2 : IntegrableOn (fun r : ℝ =>
      (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * lowerCutWeight α r) (Ioi 0) := by
    have hcm' : (-1 : ℝ) ^ m * c_m ≠ 0 := mul_ne_zero (pow_ne_zero _ (by norm_num)) hcm_pos.ne'
    refine IntegrableOn.congr_fun (hf2.1.const_mul ((-1 : ℝ) ^ m * c_m)⁻¹) (fun r hr => ?_)
      measurableSet_Ioi
    rw [hker2 r hr]; field_simp [hcm']
  refine ⟨hint_q1, hint_q2, ?_⟩
  rw [gammaMoment_eq_rodFunc_integral hα0 hα1 m]
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, t⁻¹ * (-log t) ^ (α - 1) * rodFunc m m t =
      (∫ t in Ioo (0 : ℝ) 1,
        (∫ r in Ioi (0 : ℝ), upperCutWeight α r * (t + r)⁻¹) * rodFunc m m t) +
      (∫ t in Ioo (0 : ℝ) 1,
        (∫ r in Ioi (0 : ℝ), lowerCutWeight α r * (1 + r - t)⁻¹) * rodFunc m m t) := by
    have hbi : ∀ (w : ℝ → ℝ) (K : ℝ → ℝ → ℝ),
        ContinuousOn (fun p : ℝ × ℝ => w p.2 * K p.1 p.2) (Ioo (0 : ℝ) 1 ×ˢ Ioi (0 : ℝ)) →
        (∀ t ∈ Ioo (0 : ℝ) 1, ∀ r ∈ Ioi (0 : ℝ), 0 < w r * K t r) →
        (∀ t ∈ Ioo (0 : ℝ) 1, ∫ r in Ioi (0 : ℝ), w r * K t r ≤ t⁻¹ * (-log t) ^ (α - 1)) →
        IntegrableOn (fun t => (∫ r in Ioi (0 : ℝ), w r * K t r) * rodFunc m m t) (Ioo 0 1) := by
      intro w K hcont hpos hle
      have hm_f : AEStronglyMeasurable (fun p : ℝ × ℝ => w p.2 * K p.1 p.2)
          ((volume.restrict (Ioo (0 : ℝ) 1)).prod (volume.restrict (Ioi (0 : ℝ)))) := by
        rw [Measure.prod_restrict]
        exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioi)
      refine ((integrableOn_log_weight_half hα0 hα1).const_mul C).mono'
        (hm_f.integral_prod_right'.mul
          (((continuousOn_rodFunc le_rfl).mono Ioo_subset_Icc_self).aestronglyMeasurable
            measurableSet_Ioo))
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => ?_)
      rw [norm_eq_abs, abs_mul, abs_of_nonneg
        (setIntegral_nonneg measurableSet_Ioi fun r hr => (hpos t ht r hr).le)]
      calc (∫ r in Ioi (0 : ℝ), w r * K t r) * |rodFunc m m t|
            ≤ (t⁻¹ * (-log t) ^ (α - 1)) * (C * (t * (1 - t)) ^ ((1 : ℝ) / 2)) :=
              mul_le_mul (hle t ht) (hC t ⟨ht.1.le, ht.2.le⟩) (abs_nonneg _)
                (mul_nonneg (inv_nonneg.mpr ht.1.le)
                  (rpow_nonneg (neg_pos.mpr (log_neg ht.1 ht.2)).le _))
        _ = C * (t⁻¹ * (-log t) ^ (α - 1) * (t * (1 - t)) ^ ((1 : ℝ) / 2)) := by ring
    have hti1 := hbi (upperCutWeight α) (fun t r => (t + r)⁻¹)
      ((hcw1.comp continuousOn_snd fun _ hp => hp.2).mul
        ((continuousOn_fst.add continuousOn_snd).inv₀ fun _ hp => ne_of_gt (add_pos hp.1.1 hp.2)))
      (fun t ht r (hr : 0 < r) => mul_pos (upperCutWeight_pos hα0 hα1 hr)
        (inv_pos.mpr (by linarith [ht.1])))
      (fun t ht => by
        obtain ⟨_, _, heq⟩ := double_stieltjes_log_kernel hα0 hα1 ht
        have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ), lowerCutWeight α r / (1 + r - t) :=
          setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) =>
            (div_pos (lowerCutWeight_pos hα0 hα1 hr) (by linarith [ht.2])).le
        simp_rw [← div_eq_mul_inv]; linarith)
    have hti2 := hbi (lowerCutWeight α) (fun t r => (1 + r - t)⁻¹)
      ((hcw2.comp continuousOn_snd fun _ hp => hp.2).mul
        (((continuousOn_const.add continuousOn_snd).sub continuousOn_fst).inv₀
          fun p hp => ne_of_gt (by
          have h1 : p.1 < 1 := hp.1.2; have h2 : 0 < p.2 := hp.2; dsimp; linarith)))
      (fun t ht r (hr : 0 < r) => mul_pos (lowerCutWeight_pos hα0 hα1 hr)
        (inv_pos.mpr (by linarith [ht.2])))
      (fun t ht => by
        obtain ⟨_, _, heq⟩ := double_stieltjes_log_kernel hα0 hα1 ht
        have hnn : 0 ≤ ∫ r in Ioi (0 : ℝ), upperCutWeight α r / (t + r) :=
          setIntegral_nonneg measurableSet_Ioi fun r (hr : 0 < r) =>
            (div_pos (upperCutWeight_pos hα0 hα1 hr) (by linarith [ht.1])).le
        simp_rw [← div_eq_mul_inv]; linarith)
    rw [← integral_add hti1 hti2]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    rw [(double_stieltjes_log_kernel hα0 hα1 ht).2.2, add_mul]
    simp_rw [div_eq_mul_inv]
  rw [hsplit, hf1.2, hf2.2]
  have hev1 : ∫ r in Ioi (0 : ℝ), upperCutWeight α r *
      (∫ t in Ioo (0 : ℝ) 1, (t + r)⁻¹ * rodFunc m m t) = c_m * ∫ r in Ioi (0 : ℝ),
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * upperCutWeight α r := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [hker1 r hr]; ring
  have hev2 : ∫ r in Ioi (0 : ℝ), lowerCutWeight α r *
      (∫ t in Ioo (0 : ℝ) 1, (1 + r - t)⁻¹ * rodFunc m m t) =
      c_m * ((-1 : ℝ) ^ m * ∫ r in Ioi (0 : ℝ),
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * lowerCutWeight α r) := by
    rw [← integral_const_mul, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun r hr => by rw [hker2 r hr]; ring
  rw [hev1, hev2]
  have hsum_int : ∫ r in Ioi (0 : ℝ), (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) *
        (upperCutWeight α r + (-1 : ℝ) ^ m * lowerCutWeight α r) = (∫ r in Ioi (0 : ℝ),
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * upperCutWeight α r) +
      (-1 : ℝ) ^ m * ∫ r in Ioi (0 : ℝ),
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * lowerCutWeight α r := by
    simp_rw [mul_add]
    have hcongr : ∀ r : ℝ,
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * ((-1 : ℝ) ^ m * lowerCutWeight α r) =
          (-1 : ℝ) ^ m * ((sqrt (1 + r) - sqrt r) ^ (2 * m + 2) *
            lowerCutWeight α r) := fun _ => by ring
    simp_rw [hcongr]
    rw [integral_add hint_q1 (hint_q2.const_mul _), integral_const_mul]
  rw [hsum_int]; simp only [c_m]
  have hsp : sqrt π ≠ 0 := (sqrt_pos.mpr pi_pos).ne'
  have hgm : Gamma ((m : ℝ) + 3 / 2) ≠ 0 := (Gamma_pos_of_pos (by positivity)).ne'
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hsp, hgm, hm1]
private lemma spectralAngle_mem_Ioo {u : ℝ} : spectralAngle u ∈ Ioo 0 π :=
  upperCutAngle_mem_Ioo (2 * log (sinh u))
private lemma spectralRadius_pos (u : ℝ) : 0 < spectralRadius u :=
  sqrt_pos.mpr (by positivity)
private lemma upperSpectralKernel_pos {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    0 < upperSpectralKernel α u := by
  unfold upperSpectralKernel
  have hθ := spectralAngle_mem_Ioo (u := u)
  exact mul_pos (rpow_pos_of_pos (spectralRadius_pos u) α)
    (sin_pos_of_pos_of_lt_pi (mul_pos hα0 hθ.1) (mul_lt_pi (by linarith) hθ))
private lemma sin_half_pi_add (y : ℝ) : sin (π / 2 + y) = cos y := by
  rw [sin_add, sin_pi_div_two, cos_pi_div_two]; ring
private lemma cos_half_pi_add (y : ℝ) : cos (π / 2 + y) = -sin y := by
  rw [cos_add, sin_pi_div_two, cos_pi_div_two]; ring
private lemma hasDerivAt_sinh_real (u : ℝ) : HasDerivAt sinh (cosh u) u := by
  have hn : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-u) * (-1)) u :=
    (hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
  have h1 := ((hasDerivAt_exp u).sub hn).div_const 2
  have hfn : sinh = fun s : ℝ => (exp s - exp (-s)) / 2 := funext sinh_eq
  rw [hfn]; refine h1.congr_deriv ?_; rw [cosh_eq]; ring
private lemma hasDerivAt_cosh_real (u : ℝ) : HasDerivAt cosh (sinh u) u := by
  have hn : HasDerivAt (fun s : ℝ => exp (-s)) (exp (-u) * (-1)) u :=
    (hasDerivAt_exp (-u)).comp u (hasDerivAt_id u).neg
  have h1 := ((hasDerivAt_exp u).add hn).div_const 2
  have hfn : cosh = fun s : ℝ => (exp s + exp (-s)) / 2 := funext cosh_eq
  rw [hfn]; refine h1.congr_deriv ?_; rw [sinh_eq]; ring
private lemma sinh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < sinh u := by
  rw [sinh_eq]; linarith [exp_lt_exp.mpr (by linarith : -u < u)]
private lemma log_cosh_pos {u : ℝ} (hu : 0 < u) : 0 < log (cosh u) := by
  refine log_pos ?_
  rw [cosh_eq]
  have hp : 0 < exp u := exp_pos u; have hne : exp u ≠ 1 := (one_lt_exp_iff.mpr hu).ne'
  have hsq : 0 < (exp u - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne); rw [exp_neg]
  have hprod : exp u * (exp u)⁻¹ = 1 := mul_inv_cancel₀ hp.ne'
  have : 2 * exp u < exp u * (exp u + (exp u)⁻¹) := by nlinarith
  nlinarith
private lemma lowerSpectralKernel_pos {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    0 < lowerSpectralKernel α u := by
  unfold lowerSpectralKernel
  exact mul_pos (sin_pi_mul_pos hα0 hα1) (rpow_pos_of_pos (mul_pos zero_lt_two (log_cosh_pos hu)) α)
private lemma hasDerivAt_upperSpectralKernel {α u : ℝ} (hu : 0 < u) :
    HasDerivAt (upperSpectralKernel α) (2 * α * (cosh u / sinh u) * spectralRadius u ^ (α - 1) *
        sin ((1 - α) * spectralAngle u)) u := by
  have hsh : 0 < sinh u := sinh_pos_of_pos hu; set x : ℝ := 2 * log (sinh u)
  have hdx : HasDerivAt (fun s : ℝ => 2 * log (sinh s)) (2 * (cosh u / sinh u)) u := by
    have h := ((hasDerivAt_sinh_real u).log hsh.ne').const_mul 2
    simpa [div_eq_mul_inv, mul_comm] using h
  set R : ℝ := spectralRadius u; have hRpos : 0 < R := spectralRadius_pos u
  have hRsq : R ^ 2 = x ^ 2 + π ^ 2 := by
    have hnn : 0 ≤ 4 * log (sinh u) ^ 2 + π ^ 2 := by positivity
    change sqrt (4 * log (sinh u) ^ 2 + π ^ 2) ^ 2 = _; rw [sq_sqrt hnn]; simp only [x]; ring
  have hdR : HasDerivAt spectralRadius (x / R * (2 * (cosh u / sinh u))) u := by
    unfold spectralRadius
    have h1 : HasDerivAt (fun s : ℝ => 4 * log (sinh s) ^ 2 + π ^ 2)
        (2 * x * (2 * (cosh u / sinh u))) u := by
      have hl := (hasDerivAt_sinh_real u).log hsh.ne'
      have hp := ((hl.pow 2).const_mul 4).add_const (π ^ 2)
      refine hp.congr_deriv ?_
      simp only [x]; ring
    refine (h1.sqrt (by positivity)).congr_deriv ?_
    change _ / (2 * R) = _; field_simp [hRpos.ne']
  have hdθ : HasDerivAt spectralAngle (π / R ^ 2 * (2 * (cosh u / sinh u))) u := by
    unfold spectralAngle
    have h1 := ((hasDerivAt_arctan (x / π)).comp u (hdx.div_const π)).const_add (π / 2)
    refine h1.congr_deriv ?_
    have hpi : π ≠ 0 := pi_pos.ne'
    have hden : 1 + (x / π) ^ 2 = R ^ 2 / π ^ 2 := by rw [hRsq]; field_simp [hpi]; ring
    rw [one_div, hden, inv_div]; field_simp [hpi, hRpos.ne']
  have hdRα := hdR.rpow_const (p := α) (Or.inl hRpos.ne')
  have hdsin := (hasDerivAt_sin (α * spectralAngle u)).comp u (hdθ.const_mul α)
  refine (hdRα.mul hdsin).congr_deriv ?_
  set θ : ℝ := spectralAngle u
  have hsinθ : sin θ = π / R := by
    simp only [θ, spectralAngle, sin_half_pi_add, cos_arctan]
    have hpi : 0 < π := pi_pos
    have h1 : sqrt (1 + (x / π) ^ 2) = R / π := by
      rw [show 1 + (x / π) ^ 2 = R ^ 2 / π ^ 2 by rw [hRsq]; field_simp [hpi.ne']; ring,
        sqrt_div (sq_nonneg R), sqrt_sq hRpos.le, sqrt_sq hpi.le]
    rw [h1, one_div, inv_div]
  have hcosθ : cos θ = -x / R := by
    simp only [θ, spectralAngle, cos_half_pi_add, sin_arctan]
    have hpi : 0 < π := pi_pos
    have h1 : sqrt (1 + (x / π) ^ 2) = R / π := by
      rw [show 1 + (x / π) ^ 2 = R ^ 2 / π ^ 2 by rw [hRsq]; field_simp [hpi.ne']; ring,
        sqrt_div (sq_nonneg R), sqrt_sq hRpos.le, sqrt_sq hpi.le]
    rw [show 2 * log (sinh u) = x from rfl, h1]; field_simp [hpi.ne', hRpos.ne']
  have hadd : sin ((1 - α) * θ) = sin θ * cos (α * θ) - cos θ * sin (α * θ) := by
    rw [show (1 - α) * θ = θ - α * θ by ring, sin_sub]
  have hRpow : R ^ α = R * R ^ (α - 1) := by
    have h1 := (rpow_add hRpos 1 (α - 1)).symm; rw [rpow_one] at h1; rw [h1]; congr 1; ring
  rw [hadd, hsinθ, hcosθ]
  change (x / R * (2 * (cosh u / sinh u)) * α * R ^ (α - 1)) * sin (α * θ) +
    R ^ α * (cos (α * θ) * (α * (π / R ^ 2 * (2 * (cosh u / sinh u))))) = _
  rw [hRpow]; field_simp [hRpos.ne']; ring
private lemma hasDerivAt_lowerSpectralKernel {α u : ℝ} (hu : 0 < u) :
    HasDerivAt (lowerSpectralKernel α)
      (2 * α * sin (π * α) * (sinh u / cosh u) * (2 * log (cosh u)) ^ (α - 1)) u := by
  have hlc : 0 < 2 * log (cosh u) := mul_pos zero_lt_two (log_cosh_pos hu)
  have h1 : HasDerivAt (fun s : ℝ => 2 * log (cosh s))
      (2 * (sinh u / cosh u)) u := ((hasDerivAt_cosh_real u).log (cosh_pos u).ne').const_mul 2
  refine ((h1.rpow_const (p := α) (Or.inl hlc.ne')).const_mul (sin (π * α))).congr_deriv ?_
  ring
private lemma tendsto_upperSpectralKernel_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (upperSpectralKernel α) (𝓝[>] 0) (𝓝 0) := by
  have hbd2 : ∀ᶠ u in 𝓝[>] (0 : ℝ), 0 ≤ upperSpectralKernel α u ∧
        upperSpectralKernel α u ≤ α * (π ^ 2 / 2) * spectralRadius u ^ (α - 1) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2)] with u hu
    refine ⟨(upperSpectralKernel_pos hα0 hα1).le, ?_⟩
    have hsh_lt : sinh u < 1 := by
      rw [sinh_eq]
      have h1 : exp u < exp (1 / 2) := exp_lt_exp.mpr hu.2
      have hm : (1 : ℝ) / 2 ≤ exp (-(1 / 2 : ℝ)) := by linarith [add_one_le_exp (-(1 / 2 : ℝ))]
      have hprod : exp (1 / 2 : ℝ) * exp (-(1 / 2 : ℝ)) = 1 := by rw [← exp_add]; norm_num
      have h1b : exp (1 / 2 : ℝ) ≤ 2 := by nlinarith [exp_pos (1 / 2 : ℝ)]
      have h2 : 0 < exp (-u) := exp_pos (-u); linarith
    have hlog_neg : log (sinh u) < 0 := log_neg (sinh_pos_of_pos hu.1) hsh_lt
    have hθ_lt : spectralAngle u < π / 2 := by
      unfold spectralAngle
      have : arctan (2 * log (sinh u) / π) < 0 :=
        arctan_lt_zero.mpr (div_neg_of_neg_of_pos (by linarith) pi_pos)
      linarith
    have hθ0 : 0 < spectralAngle u := spectralAngle_mem_Ioo.1
    have hjordan : 2 / π * spectralAngle u ≤ sin (spectralAngle u) := by
      have := mul_le_sin hθ0.le hθ_lt.le; linarith
    have hsinθ : sin (spectralAngle u) = π / spectralRadius u := by
      unfold spectralAngle spectralRadius; rw [sin_half_pi_add, cos_arctan]
      have hpi : 0 < π := pi_pos
      have h1 : 1 + (2 * log (sinh u) / π) ^ 2 = (4 * log (sinh u) ^ 2 + π ^ 2) / π ^ 2 := by
        field_simp [hpi.ne']; ring
      rw [h1, sqrt_div (by positivity), sqrt_sq hpi.le, one_div, inv_div]
    have hθ_le : spectralAngle u ≤ π ^ 2 / 2 * (spectralRadius u)⁻¹ := by
      rw [hsinθ] at hjordan
      have hpi : 0 < π := pi_pos
      have := (div_le_div_iff₀ hpi (spectralRadius_pos u)).mp (by
        rwa [mul_comm, ← mul_div_assoc] at hjordan)
      have hR : 0 < spectralRadius u := spectralRadius_pos u
      rw [show π ^ 2 / 2 * (spectralRadius u)⁻¹ = π ^ 2 / (2 * spectralRadius u) by
        ring, le_div_iff₀ (mul_pos zero_lt_two hR)]
      nlinarith
    unfold upperSpectralKernel
    have hR : 0 < spectralRadius u := spectralRadius_pos u
    have hsin_le : sin (α * spectralAngle u) ≤
        α * (π ^ 2 / 2) * (spectralRadius u)⁻¹ := (sin_le (mul_pos hα0 hθ0).le).trans (by
        calc α * spectralAngle u ≤ α * (π ^ 2 / 2 * (spectralRadius u)⁻¹) :=
            mul_le_mul_of_nonneg_left hθ_le hα0.le
          _ = α * (π ^ 2 / 2) * (spectralRadius u)⁻¹ := by ring)
    calc spectralRadius u ^ α * sin (α * spectralAngle u)
          ≤ spectralRadius u ^ α * (α * (π ^ 2 / 2) * (spectralRadius u)⁻¹) :=
            mul_le_mul_of_nonneg_left hsin_le (rpow_nonneg hR.le _)
      _ = α * (π ^ 2 / 2) * (spectralRadius u ^ α * (spectralRadius u)⁻¹) := by ring
      _ = α * (π ^ 2 / 2) * spectralRadius u ^ (α - 1) := by
            rw [← rpow_neg_one, ← rpow_add hR, show α + -1 = α - 1 by ring]
  have hR_top : Tendsto spectralRadius (𝓝[>] 0) atTop := by
    have hsh : Tendsto sinh (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within sinh ?_ ?_
      · have hc := (continuous_sinh.continuousAt (x := (0 : ℝ))).tendsto
        rw [sinh_zero] at hc; exact hc.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using sinh_pos_of_pos hu
    have hlog : Tendsto (fun u => |log (sinh u)|) (𝓝[>] 0) atTop :=
      tendsto_abs_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hsh)
    refine tendsto_atTop_mono (fun u => ?_) (hlog.const_mul_atTop zero_lt_two)
    unfold spectralRadius
    calc 2 * |log (sinh u)| = sqrt (4 * log (sinh u) ^ 2) := by
          rw [show (4 : ℝ) * log (sinh u) ^ 2 = (2 * |log (sinh u)|) ^ 2 by
          rw [mul_pow, sq_abs]; ring, sqrt_sq (by positivity)]
      _ ≤ sqrt (4 * log (sinh u) ^ 2 + π ^ 2) := sqrt_le_sqrt (by linarith [sq_nonneg π])
  have hrhs : Tendsto (fun u => α * (π ^ 2 / 2) * spectralRadius u ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun u => spectralRadius u ^ (α - 1)) (𝓝[>] 0) (𝓝 0) := by
      have ht := (tendsto_rpow_neg_atTop (by linarith : 0 < -(α - 1))).comp hR_top
      exact ht.congr fun u => by dsimp; congr 1; ring
    simpa using h0.const_mul (α * (π ^ 2 / 2))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
    (hbd2.mono fun _ h => h.1) (hbd2.mono fun _ h => h.2)
private lemma tendsto_lowerSpectralKernel_zero {α : ℝ} (hα0 : 0 < α) :
    Tendsto (lowerSpectralKernel α) (𝓝[>] 0) (𝓝 0) := by
  unfold lowerSpectralKernel
  have hc : ContinuousAt (fun u : ℝ => sin (π * α) * (2 * log (cosh u)) ^ α)
      0 := continuousAt_const.mul (((continuous_const.mul
      (continuous_cosh.log fun u => (cosh_pos u).ne')).continuousAt).rpow_const
      (Or.inr hα0.le))
  simpa [zero_rpow hα0.ne'] using hc.continuousWithinAt.tendsto
private lemma integrableOn_exp_mul_linear {c : ℝ} (hc : 0 < c) (A B : ℝ) :
    IntegrableOn (fun u : ℝ => exp (-(c * u)) * (A + B * u)) (Ioi 0) := by
  have h1 : IntegrableOn (fun u : ℝ => A * exp (-c * u)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -c < 0) 0).const_mul A
  have h2 : IntegrableOn (fun u : ℝ => B * (u * exp (-c * u))) (Ioi 0) := by
    have hg := integral_rpow_mul_exp_neg_mul_rpow (p := 1) (q := 1) (b := c)
      zero_lt_one (by linarith) hc
    have hpos : 0 < c ^ (-(1 + (1 : ℝ)) / 1) * (1 / 1) * Gamma ((1 + 1) / 1) :=
      mul_pos (mul_pos (rpow_pos_of_pos hc _) (by norm_num)) (Gamma_pos_of_pos (by norm_num))
    have hi : IntegrableOn (fun u : ℝ => u ^ (1 : ℝ) * exp (-c * u ^ (1 : ℝ))) (Ioi 0) := by
      by_contra hni; rw [integral_undef hni] at hg; exact hpos.ne' hg.symm
    exact (IntegrableOn.congr_fun hi
      (fun u (_ : 0 < u) => by simp only [rpow_one]) measurableSet_Ioi).const_mul B
  exact IntegrableOn.congr_fun (h1.add h2) (fun u _ => by dsimp; ring_nf) measurableSet_Ioi
private lemma upperSpectralKernel_le_linear {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    upperSpectralKernel α u ≤ 5 + 2 * u := by
  rcases lt_or_ge (sinh u) 1 with hlt | hge
  · have hθ := spectralAngle_mem_Ioo (u := u)
    have hθ2 : spectralAngle u < π / 2 := by
      unfold spectralAngle
      have hln : 2 * log (sinh u) < 0 := by linarith [log_neg (sinh_pos_of_pos hu) hlt]
      linarith [arctan_lt_zero.mpr (div_neg_of_neg_of_pos hln pi_pos)]
    have hj := mul_le_sin hθ.1.le hθ2.le
    have hsinθ : sin (spectralAngle u) = π / spectralRadius u := by
      unfold spectralAngle spectralRadius; rw [sin_half_pi_add, cos_arctan]
      have hpi : 0 < π := pi_pos
      rw [show 1 + (2 * log (sinh u) / π) ^ 2 =
        (4 * log (sinh u) ^ 2 + π ^ 2) / π ^ 2 by field_simp [hpi.ne']; ring,
        sqrt_div (by positivity), sqrt_sq hpi.le, one_div, inv_div]
    have hR : 0 < spectralRadius u := spectralRadius_pos u
    rw [hsinθ, mul_comm, ← mul_div_assoc, div_le_div_iff₀ pi_pos hR] at hj
    have hRge : π ≤ spectralRadius u := by
      unfold spectralRadius
      exact (sqrt_sq pi_pos.le).symm.trans_le
        (sqrt_le_sqrt (by linarith only [sq_nonneg (log (sinh u))]))
    have hθle : spectralAngle u ≤ π ^ 2 / 2 * (spectralRadius u)⁻¹ := by
      rw [show π ^ 2 / 2 * (spectralRadius u)⁻¹ = π ^ 2 / (2 * spectralRadius u) by
        ring, le_div_iff₀ (mul_pos zero_lt_two hR)]; nlinarith
    unfold upperSpectralKernel
    have h1 : spectralRadius u ^ α * sin (α * spectralAngle u) ≤ π ^ 2 / 2 * π ^ (α - 1) := calc
      spectralRadius u ^ α * sin (α * spectralAngle u)
          ≤ spectralRadius u ^ α * (1 * (π ^ 2 / 2 * (spectralRadius u)⁻¹)) :=
            mul_le_mul_of_nonneg_left ((sin_le (mul_pos hα0 hθ.1).le).trans
              (mul_le_mul hα1.le hθle hθ.1.le zero_le_one)) (by positivity)
      _ = π ^ 2 / 2 * spectralRadius u ^ (α - 1) := by
            rw [one_mul, ← mul_assoc, mul_comm (spectralRadius u ^ α), mul_assoc,
              ← rpow_neg_one, ← rpow_add hR, show α + -1 = α - 1 by ring]
      _ ≤ π ^ 2 / 2 * π ^ (α - 1) := mul_le_mul_of_nonneg_left
              (rpow_le_rpow_of_nonpos pi_pos hRge (by linarith)) (by positivity)
    have h2 : π ^ (α - 1) ≤ 1 :=
      rpow_le_one_of_one_le_of_nonpos (by linarith only [pi_gt_three]) (by linarith only [hα1])
    refine h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans ?_)
    nlinarith only [pi_lt_d2, pi_pos, hu]
  · have hlu : log (sinh u) ≤ u := (log_le_log (sinh_pos_of_pos hu)
        (by rw [sinh_eq]; linarith [exp_pos (-u), exp_pos u])).trans_eq
        (log_exp u)
    have hR_le : spectralRadius u ≤ 2 * u + π := by
      unfold spectralRadius; rw [← sqrt_sq (by linarith [pi_pos] : 0 ≤ 2 * u + π)]
      exact sqrt_le_sqrt (by nlinarith only [hlu, log_nonneg hge, pi_pos])
    unfold upperSpectralKernel
    calc spectralRadius u ^ α * sin (α * spectralAngle u)
        ≤ (1 + spectralRadius u) ^ (1 : ℝ) := ((mul_le_mul_of_nonneg_left (sin_le_one _)
            (rpow_nonneg (spectralRadius_pos u).le _)).trans_eq
            (mul_one _)).trans ((rpow_le_rpow (spectralRadius_pos u).le (by linarith)
            hα0.le).trans (rpow_le_rpow_of_exponent_le
              (by linarith [spectralRadius_pos u]) hα1.le))
      _ ≤ 5 + 2 * u := by rw [rpow_one]; linarith [pi_lt_four]
private lemma lowerSpectralKernel_le_linear {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    lowerSpectralKernel α u ≤ 5 + 2 * u := by
  have hlc : 2 * log (cosh u) ≤ 2 * u := by
    have hc : cosh u ≤ exp u := by rw [cosh_eq]; linarith [exp_le_exp.mpr (by linarith : -u ≤ u)]
    linarith [log_le_log (cosh_pos u) hc, log_exp u]
  unfold lowerSpectralKernel
  calc sin (π * α) * (2 * log (cosh u)) ^ α
      ≤ 1 * (1 + 2 * log (cosh u)) ^ (1 : ℝ) := mul_le_mul (sin_le_one _)
          ((rpow_le_rpow (mul_pos zero_lt_two (log_cosh_pos hu)).le (by linarith)
            hα0.le).trans (rpow_le_rpow_of_exponent_le (by linarith [log_cosh_pos hu])
            hα1.le)) (rpow_nonneg (mul_pos zero_lt_two (log_cosh_pos hu)).le _) zero_le_one
    _ ≤ 5 + 2 * u := by rw [one_mul, rpow_one]; linarith
private lemma spectralAngle_eq_arctan_inv {u : ℝ} (hu : 0 < u) (hlt : sinh u < 1) :
    spectralAngle u = arctan (π / (2 * (-log (sinh u)))) := by
  have hneg : 0 < -log (sinh u) := neg_pos.mpr (log_neg (sinh_pos_of_pos hu) hlt)
  have hq : 0 < 2 * (-log (sinh u)) / π := div_pos (mul_pos zero_lt_two hneg) pi_pos
  have hat := arctan_inv_of_pos hq; rw [inv_div] at hat; unfold spectralAngle
  rw [show 2 * log (sinh u) / π = -(2 * (-log (sinh u)) / π) by ring, arctan_neg, hat]; ring
private lemma integrableOn_exp_mul_spectralKernels {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ => exp (-(lam * u)) * upperSpectralKernel α u) (Ioi 0) ∧
      IntegrableOn (fun u : ℝ => exp (-(lam * u)) * lowerSpectralKernel α u) (Ioi 0) := by
  have hdom := integrableOn_exp_mul_linear hlam 5 2
  have hcu : ContinuousOn (upperSpectralKernel α) (Ioi 0) := fun _ hu =>
    (hasDerivAt_upperSpectralKernel hu).continuousAt.continuousWithinAt
  have hcl : ContinuousOn (lowerSpectralKernel α) (Ioi 0) := fun _ hu =>
    (hasDerivAt_lowerSpectralKernel hu).continuousAt.continuousWithinAt
  have hec : ContinuousOn (fun u : ℝ => exp (-(lam * u))) (Ioi 0) :=
    (continuous_exp.comp (continuous_const.mul continuous_id).neg).continuousOn
  refine ⟨hdom.mono' ((hec.mul hcu).aestronglyMeasurable measurableSet_Ioi)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
      rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (upperSpectralKernel_pos hα0 hα1).le)]
      exact mul_le_mul_of_nonneg_left (upperSpectralKernel_le_linear hα0 hα1 hu) (exp_pos _).le),
    hdom.mono' ((hec.mul hcl).aestronglyMeasurable measurableSet_Ioi)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu => by
        rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (lowerSpectralKernel_pos hα0 hα1 hu).le)]
        exact mul_le_mul_of_nonneg_left (lowerSpectralKernel_le_linear hα0 hα1 hu) (exp_pos _).le)⟩

/-- Exact spectral Laplace representation of all gamma-ratio moments `M_k(α)` for `0 < α < 1`
and `k ≥ 1`. -/
private lemma sinh_sq_laplace_ibp {α : ℝ} (hα0 : 0 < α) (m : ℕ) (w H : ℝ → ℝ)
    (hwi : IntegrableOn (fun r : ℝ =>
      (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * w r) (Ioi 0))
    (hHi : IntegrableOn (fun u : ℝ =>
      exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * H u) (Ioi 0))
    (hdH : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt H (π * α * ((2 * sinh u * cosh u) * w (sinh u ^ 2))) u)
    (hH0 : Tendsto H (𝓝[>] 0) (𝓝 0))
    (hHtop : Tendsto (fun u : ℝ =>
      exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * H u) atTop (𝓝 0)) :
    ∫ r in Ioi (0 : ℝ), (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * w r = (2 * ((m + 1 : ℕ) : ℝ)) *
        (∫ u in Ioi (0 : ℝ), exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * H u) /
        (π * α) := by
  set lam : ℝ := 2 * ((m + 1 : ℕ) : ℝ)
  have hφ_img : (fun u : ℝ => sinh u ^ 2) '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r
    simp only [mem_image, mem_Ioi]
    refine ⟨fun ⟨u, hu, he⟩ => he ▸ sq_pos_of_pos (sinh_pos_of_pos hu), fun hr => ?_⟩
    set s : ℝ := sqrt r; have hs : 0 < s := sqrt_pos.mpr hr
    have h1 : 1 ≤ sqrt (s ^ 2 + 1) := by
      calc (1 : ℝ) = sqrt 1 := sqrt_one.symm
        _ ≤ sqrt (s ^ 2 + 1) := sqrt_le_sqrt (by nlinarith)
    have hp : 0 < s + sqrt (s ^ 2 + 1) := by linarith
    refine ⟨log (s + sqrt (s ^ 2 + 1)), log_pos (by linarith), ?_⟩
    have hinv : (s + sqrt (s ^ 2 + 1))⁻¹ = sqrt (s ^ 2 + 1) - s :=
      inv_eq_of_mul_eq_one_right (by nlinarith [sq_sqrt (by positivity : 0 ≤ s ^ 2 + 1)])
    rw [sinh_eq, exp_neg, exp_log hp, hinv]
    calc ((s + sqrt (s ^ 2 + 1) - (sqrt (s ^ 2 + 1) - s)) / 2) ^ 2 = s ^ 2 := by ring
      _ = r := sq_sqrt hr.le
  have hdφ : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ => sinh x ^ 2)
      (2 * sinh u * cosh u) (Ioi 0) u := fun u _ =>
    (((hasDerivAt_sinh_real u).pow 2).congr_deriv (by ring)).hasDerivWithinAt
  have hφ_inj : InjOn (fun u : ℝ => sinh u ^ 2) (Ioi 0) :=
    fun u (hu : 0 < u) v (hv : 0 < v) huv => by
      have hsu : 0 < sinh u := sinh_pos_of_pos hu; have hsv : 0 < sinh v := sinh_pos_of_pos hv
      have heq : sinh u = sinh v := by dsimp only at huv; nlinarith
      have hsm : StrictMono sinh := fun a b hab => by
        simp only [sinh_eq]; linarith [exp_lt_exp.mpr hab, exp_lt_exp.mpr (neg_lt_neg hab)]
      exact hsm.injective heq
  have hq_exp : ∀ u ∈ Ioi (0 : ℝ), (sqrt (1 + sinh u ^ 2) - sqrt (sinh u ^ 2)) ^ (2 * m + 2) =
        exp (-(lam * u)) := fun u (hu : 0 < u) => by
    have hc2 : 1 + sinh u ^ 2 = cosh u ^ 2 := by linarith [cosh_sq_sub_sinh_sq u]
    have hdiff : cosh u - sinh u = exp (-u) := by rw [cosh_eq, sinh_eq]; ring
    rw [hc2, sqrt_sq (cosh_pos u).le, sqrt_sq (sinh_pos_of_pos hu).le, hdiff, ← exp_nat_mul]
    congr 1; simp only [lam]; push_cast; ring
  have hch : ∫ r in Ioi (0 : ℝ), (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * w r = ∫ u in Ioi (0 : ℝ),
        exp (-(lam * u)) * ((2 * sinh u * cosh u) * w (sinh u ^ 2)) := by
    conv_lhs => rw [← hφ_img]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun u hu => hdφ u hu) hφ_inj]
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) => ?_
    have hp : 0 < 2 * sinh u * cosh u :=
      mul_pos (mul_pos zero_lt_two (sinh_pos_of_pos hu)) (cosh_pos u)
    rw [abs_of_pos hp, smul_eq_mul, hq_exp u hu]; ring
  have hwi_u : IntegrableOn (fun u : ℝ =>
      exp (-(lam * u)) * ((2 * sinh u * cosh u) * w (sinh u ^ 2)))
      (Ioi 0) := by
    rw [← hφ_img] at hwi
    have h1 := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      (fun u hu => hdφ u hu) hφ_inj _).mp hwi
    refine IntegrableOn.congr_fun h1 (fun u (hu : 0 < u) => ?_) measurableSet_Ioi
    have hp : 0 < 2 * sinh u * cosh u :=
      mul_pos (mul_pos zero_lt_two (sinh_pos_of_pos hu)) (cosh_pos u)
    rw [abs_of_pos hp, smul_eq_mul, hq_exp u hu]; ring
  set G : ℝ → ℝ := fun u => if u ≤ 0 then 0 else exp (-(lam * u)) * H u
  have hG0 : Tendsto G (𝓝[>] 0) (𝓝 0) := by
    have heq : G =ᶠ[𝓝[>] 0] fun u => exp (-(lam * u)) * H u := by
      filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u) using if_neg (not_le.mpr hu)
    rw [tendsto_congr' heq]
    have hcf : Continuous (fun s : ℝ => exp (-(lam * s))) :=
      continuous_exp.comp (continuous_const.mul continuous_id').neg
    have hc : Tendsto (fun s : ℝ => exp (-(lam * s))) (𝓝 0) (𝓝 1) := by
      simpa using (hcf.continuousAt (x := (0 : ℝ))).tendsto
    simpa using (hc.mono_left nhdsWithin_le_nhds).mul hH0
  have hGtop : Tendsto G atTop (𝓝 0) := hHtop.congr' (by
      filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u) using
        (if_neg (not_le.mpr hu)).symm)
  have hdG : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt G (-lam * (exp (-(lam * u)) * H u) + (π * α) *
        (exp (-(lam * u)) * ((2 * sinh u * cosh u) * w (sinh u ^ 2)))) u := by
    intro u (hu : 0 < u)
    have he : HasDerivAt (fun s : ℝ => exp (-(lam * s))) (-lam * exp (-(lam * u))) u :=
      (((hasDerivAt_id' u).const_mul lam).fun_neg.exp).congr_deriv (by ring)
    refine ((he.mul (hdH u hu)).congr_deriv (by ring)).congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hu] with s (hs : 0 < s) using if_neg (not_le.mpr hs)
  have hcontG : ContinuousWithinAt G (Ici 0) 0 := by
    refine (continuousWithinAt_Ioi_iff_Ici (f := G) (a := 0)).mp ?_
    simpa [ContinuousWithinAt, G] using hG0
  have hftc := integral_Ioi_of_hasDerivAt_of_tendsto hcontG hdG
    ((hHi.const_mul (-lam)).add (hwi_u.const_mul (π * α))) hGtop
  rw [zero_sub, integral_add (hHi.const_mul (-lam)) (hwi_u.const_mul (π * α)),
    integral_const_mul, integral_const_mul] at hftc
  have hG0v : G 0 = 0 := if_pos le_rfl
  rw [neg_mul, hG0v, neg_zero] at hftc; rw [hch, eq_div_iff (mul_pos pi_pos hα0).ne']; linarith

theorem spectral_laplace_representation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {k : ℕ} (hk : 1 ≤ k) :
    IntegrableOn (fun u : ℝ => exp (-(2 * (k : ℝ) * u)) * upperSpectralKernel α u) (Ioi 0) ∧
      IntegrableOn (fun u : ℝ => exp (-(2 * (k : ℝ) * u)) * lowerSpectralKernel α u) (Ioi 0) ∧
      (-1 : ℝ) ^ k * gammaMoment α k = -(2 ^ (1 - α) * Gamma (1 - α) / (π * α)) *
          ∫ u in Ioi (0 : ℝ), exp (-(2 * (k : ℝ) * u)) *
              (upperSpectralKernel α u + (-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α u) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hlam : (0 : ℝ) < 2 * ((m + 1 : ℕ) : ℝ) := by positivity
  obtain ⟨hiu, hil⟩ := integrableOn_exp_mul_spectralKernels hα0 hα1 hlam
  refine ⟨hiu, hil, ?_⟩
  obtain ⟨hq1, hq2, hmom⟩ := moment_eq_stieltjes_integral hα0 hα1 m
  set φ : ℝ → ℝ := fun u => sinh u ^ 2
  set φ' : ℝ → ℝ := fun u => 2 * sinh u * cosh u
  have hcosh_sq : ∀ u : ℝ, 1 + φ u = cosh u ^ 2 := fun u => by
    simp only [φ]; linarith [cosh_sq_sub_sinh_sq u]
  have htail : Tendsto (fun u : ℝ => exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * (6 + 2 * u))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => 6 * exp (-(2 * ((m + 1 : ℕ) : ℝ)) * u)) atTop (𝓝 0) := by
      simpa using (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_id.const_mul_atTop hlam)).const_mul 6
    have h2 : Tendsto (fun u : ℝ =>
        (2 / (2 * ((m + 1 : ℕ) : ℝ))) *
          ((2 * ((m + 1 : ℕ) : ℝ) * u) * exp (-(2 * ((m + 1 : ℕ) : ℝ) * u))))
        atTop (𝓝 0) := by
      have ht := (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp (tendsto_id.const_mul_atTop hlam)
      simpa [pow_one] using ht.const_mul (2 / (2 * ((m + 1 : ℕ) : ℝ)))
    have hsum := h1.add h2; rw [add_zero] at hsum
    refine hsum.congr' (Eventually.of_forall fun u => ?_)
    dsimp; field_simp [hlam.ne']
  have htop_u : Tendsto (fun u : ℝ =>
      exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * upperSpectralKernel α u) atTop (𝓝 0) := by
    refine squeeze_zero' (by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (_ : 0 < u)
        exact mul_nonneg (exp_pos _).le (upperSpectralKernel_pos hα0 hα1).le)
      (by filter_upwards [Ioi_mem_atTop (2 : ℝ)] with u (hu : 2 < u)
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          have hsh : 1 ≤ sinh u := by
            have h1 : (3 : ℝ) ≤ exp u := by linarith [add_one_le_exp u]
            have henu : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith); rw [sinh_eq]; linarith
          have hlu : log (sinh u) ≤ u := by
            have hshle : sinh u ≤ exp u := by rw [sinh_eq]; linarith [exp_pos (-u), exp_pos u]
            calc log (sinh u) ≤ log (exp u) := log_le_log (by linarith) hshle
              _ = u := log_exp u
          have hRle : spectralRadius u ≤ 2 * u + π := by
            unfold spectralRadius; rw [← sqrt_sq (by linarith [pi_pos] : 0 ≤ 2 * u + π)]
            exact sqrt_le_sqrt (by nlinarith only [log_nonneg hsh, hlu, pi_pos])
          unfold upperSpectralKernel
          calc spectralRadius u ^ α * sin (α * spectralAngle u)
                ≤ (1 + spectralRadius u) ^ (1 : ℝ) := by
                  calc spectralRadius u ^ α * sin (α * spectralAngle u)
                        ≤ spectralRadius u ^ α * 1 := mul_le_mul_of_nonneg_left (sin_le_one _)
                            (rpow_nonneg (spectralRadius_pos u).le _)
                    _ ≤ (1 + spectralRadius u) ^ (1 : ℝ) := by
                          rw [mul_one]
                          exact (rpow_le_rpow (spectralRadius_pos u).le (by linarith)
                            hα0.le).trans (rpow_le_rpow_of_exponent_le
                            (by linarith [spectralRadius_pos u]) hα1.le)
            _ ≤ 6 + 2 * u := by rw [rpow_one]; linarith [pi_lt_four]) htail
  have htop_l : Tendsto (fun u : ℝ =>
      exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * lowerSpectralKernel α u) atTop (𝓝 0) := by
    refine squeeze_zero' (by
        filter_upwards [Ioi_mem_atTop (0 : ℝ)] with u (hu : 0 < u)
        exact mul_nonneg (exp_pos _).le (lowerSpectralKernel_pos hα0 hα1 hu).le)
      (by filter_upwards [Ioi_mem_atTop 0] with u (hu : 0 < u)
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          have hlc : 2 * log (cosh u) ≤ 2 * u := by
            have : cosh u ≤ exp u := by
              rw [cosh_eq]; linarith [exp_le_exp.mpr (by linarith : -u ≤ u)]
            linarith [log_le_log (cosh_pos u) this, log_exp u]
          unfold lowerSpectralKernel
          calc sin (π * α) * (2 * log (cosh u)) ^ α
                ≤ 1 * (1 + 2 * log (cosh u)) ^ (1 : ℝ) := mul_le_mul (sin_le_one _)
                    ((rpow_le_rpow (by linarith [log_cosh_pos hu]) (by linarith) hα0.le).trans
                      (rpow_le_rpow_of_exponent_le (by linarith [log_cosh_pos hu]) hα1.le))
                    (rpow_nonneg (mul_pos zero_lt_two (log_cosh_pos hu)).le _) zero_le_one
            _ ≤ 6 + 2 * u := by rw [one_mul, rpow_one]; linarith) htail
  have hev_u := sinh_sq_laplace_ibp hα0 m (upperCutWeight α) (upperSpectralKernel α) hq1 hiu
    (fun u (hu : 0 < u) => (hasDerivAt_upperSpectralKernel hu).congr_deriv (by
      have hsh : 0 < sinh u := sinh_pos_of_pos hu
      have hlog : log (φ u) = 2 * log (sinh u) := by simp only [φ, log_pow, Nat.cast_ofNat]
      have hrad : (log (φ u) ^ 2 + π ^ 2) ^ ((α - 1) / 2) = spectralRadius u ^ (α - 1) := by
        unfold spectralRadius
        rw [hlog, show (2 * log (sinh u)) ^ 2 = 4 * log (sinh u) ^ 2 by ring,
          sqrt_eq_rpow, ← rpow_mul (by positivity)]
        congr 1; ring
      unfold upperCutWeight spectralAngle; rw [hrad, hlog]
      have hpi : π ≠ 0 := pi_pos.ne'
      field_simp [hpi, hsh.ne']))
    (tendsto_upperSpectralKernel_zero hα0 hα1) htop_u
  have hev_l := sinh_sq_laplace_ibp hα0 m (lowerCutWeight α) (lowerSpectralKernel α) hq2 hil
    (fun u (hu : 0 < u) => (hasDerivAt_lowerSpectralKernel hu).congr_deriv (by
      have hlog : log (1 + φ u) = 2 * log (cosh u) := by rw [hcosh_sq u, log_pow, Nat.cast_ofNat]
      unfold lowerCutWeight; rw [hlog, hcosh_sq u]
      have hpi : π ≠ 0 := pi_pos.ne'; have hch : cosh u ≠ 0 := (cosh_pos u).ne'
      field_simp [hpi, hch]))
    (tendsto_lowerSpectralKernel_zero hα0) htop_l
  rw [hmom]
  have hsplit1 : ∫ r in Ioi (0 : ℝ), (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) *
        (upperCutWeight α r + (-1 : ℝ) ^ m * lowerCutWeight α r) = (∫ r in Ioi (0 : ℝ),
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * upperCutWeight α r) +
      (-1 : ℝ) ^ m * ∫ r in Ioi (0 : ℝ),
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * lowerCutWeight α r := by
    have hcongr : ∀ r : ℝ, (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) *
          (upperCutWeight α r + (-1 : ℝ) ^ m * lowerCutWeight α r) =
        (sqrt (1 + r) - sqrt r) ^ (2 * m + 2) * upperCutWeight α r +
          (-1 : ℝ) ^ m * ((sqrt (1 + r) - sqrt r) ^ (2 * m + 2) *
            lowerCutWeight α r) := fun _ => by ring
    simp_rw [hcongr]
    rw [integral_add hq1 (hq2.const_mul _), integral_const_mul]
  have hsplit2 : ∫ u in Ioi (0 : ℝ), exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) *
        (upperSpectralKernel α u + (-1 : ℝ) ^ m * lowerSpectralKernel α u) =
      (∫ u in Ioi (0 : ℝ), exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * upperSpectralKernel α u) +
      (-1 : ℝ) ^ m * ∫ u in Ioi (0 : ℝ),
        exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * lowerSpectralKernel α u := by
    have hcongr : ∀ u : ℝ, exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) *
          (upperSpectralKernel α u + (-1 : ℝ) ^ m * lowerSpectralKernel α u) =
        exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * upperSpectralKernel α u +
          (-1 : ℝ) ^ m * (exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) *
            lowerSpectralKernel α u) := fun _ => by ring
    simp_rw [hcongr]
    rw [integral_add hiu (hil.const_mul _), integral_const_mul]
  have hm1_sub : m + 1 - 1 = m := Nat.add_sub_cancel m 1; rw [hsplit1, hev_u, hev_l, hm1_sub]
  have hpull : 2 * ((m + 1 : ℕ) : ℝ) * (∫ u in Ioi (0 : ℝ),
        exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * upperSpectralKernel α u) / (π * α) +
      (-1 : ℝ) ^ m * (2 * ((m + 1 : ℕ) : ℝ) * (∫ u in Ioi (0 : ℝ),
        exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * lowerSpectralKernel α u) / (π * α)) =
      (2 * ((m + 1 : ℕ) : ℝ) / (π * α)) *
        ((∫ u in Ioi (0 : ℝ), exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) * upperSpectralKernel α u) +
          (-1 : ℝ) ^ m * ∫ u in Ioi (0 : ℝ), exp (-(2 * ((m + 1 : ℕ) : ℝ) * u)) *
            lowerSpectralKernel α u) := by ring
  rw [hpull, ← hsplit2]
  have h2pow : (2 : ℝ) ^ (1 - α) = 2 * (2 : ℝ) ^ (-α) := by
    rw [show (1 : ℝ) - α = 1 + (-α) by ring, rpow_add (by norm_num), rpow_one]
  rw [h2pow]
  have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hpa : π * α ≠ 0 := (mul_pos pi_pos hα0).ne'
  field_simp [hm1, hpa]

/-- Unconditional strict positivity and strict decrease of all odd gamma-ratio moments
`M_{2n+1}(α)` across `0 < α < 1` (equivalently `(-1)^k M_k(α) < 0` for all odd `k ≥ 1`). -/
theorem odd_gammaMoment_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    (∀ n : ℕ, 0 < gammaMoment α (2 * n + 1)) ∧
      (∀ k : ℕ, Odd k → (-1 : ℝ) ^ k * gammaMoment α k < 0) ∧
      (∀ ⦃n m : ℕ⦄, n < m → gammaMoment α (2 * m + 1) < gammaMoment α (2 * n + 1)) := by
  have hodd_formula : ∀ n : ℕ,
      gammaMoment α (2 * n + 1) = (2 ^ (1 - α) * Gamma (1 - α) / (π * α)) * ∫ u in Ioi (0 : ℝ),
            exp (-(2 * ((2 * n + 1 : ℕ) : ℝ) * u)) *
              (upperSpectralKernel α u + lowerSpectralKernel α u) := by
    intro n
    obtain ⟨_, _, hrep⟩ := spectral_laplace_representation hα0 hα1 (k := 2 * n + 1) (by omega)
    have hs1 : (-1 : ℝ) ^ (2 * n + 1) = -1 := Odd.neg_one_pow ⟨n, rfl⟩
    have hs2 : (-1 : ℝ) ^ (2 * n + 1 - 1) = 1 := by
      rw [Nat.add_sub_cancel]; exact Even.neg_one_pow ⟨n, by ring⟩
    rw [hs1, hs2] at hrep; simp only [one_mul] at hrep; linarith
  have hpref : 0 < 2 ^ (1 - α) * Gamma (1 - α) / (π * α) :=
    div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _) (Gamma_pos_of_pos (by linarith)))
      (mul_pos pi_pos hα0)
  have hpos : ∀ n : ℕ, 0 < gammaMoment α (2 * n + 1) := by
    intro n; rw [hodd_formula n]
    refine mul_pos hpref ?_
    obtain ⟨hiu, hil, _⟩ := spectral_laplace_representation hα0 hα1 (k := 2 * n + 1) (by omega)
    have hint : IntegrableOn (fun u : ℝ =>
        exp (-(2 * ((2 * n + 1 : ℕ) : ℝ) * u)) *
          (upperSpectralKernel α u + lowerSpectralKernel α u)) (Ioi 0) :=
      (hiu.add hil).congr_fun (fun _ _ => (mul_add _ _ _).symm) measurableSet_Ioi
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) =>
        mul_nonneg (exp_pos _).le (add_pos (upperSpectralKernel_pos hα0 hα1)
          (lowerSpectralKernel_pos hα0 hα1 hu)).le) hint]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun u : ℝ =>
        exp (-(2 * ((2 * n + 1 : ℕ) : ℝ) * u)) *
          (upperSpectralKernel α u + lowerSpectralKernel α u)) ∩ Ioi 0 := fun u hu =>
      ⟨(mul_pos (exp_pos _) (add_pos (upperSpectralKernel_pos hα0 hα1)
        (lowerSpectralKernel_pos hα0 hα1 hu.1))).ne', hu.1⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)
  refine ⟨hpos, fun k hk => ?_, fun n m hnm => ?_⟩
  · obtain ⟨n, rfl⟩ := hk
    rw [Odd.neg_one_pow ⟨n, rfl⟩, neg_one_mul, neg_lt_zero]; exact hpos n
  · rw [hodd_formula m, hodd_formula n]
    refine mul_lt_mul_of_pos_left ?_ hpref
    obtain ⟨hiu_m, hil_m, _⟩ := spectral_laplace_representation hα0 hα1 (k := 2 * m + 1) (by omega)
    obtain ⟨hiu_n, hil_n, _⟩ := spectral_laplace_representation hα0 hα1 (k := 2 * n + 1) (by omega)
    have him : IntegrableOn (fun u : ℝ =>
        exp (-(2 * ((2 * m + 1 : ℕ) : ℝ) * u)) *
          (upperSpectralKernel α u + lowerSpectralKernel α u)) (Ioi 0) :=
      (hiu_m.add hil_m).congr_fun (fun _ _ => (mul_add _ _ _).symm) measurableSet_Ioi
    have hin : IntegrableOn (fun u : ℝ =>
        exp (-(2 * ((2 * n + 1 : ℕ) : ℝ) * u)) *
          (upperSpectralKernel α u + lowerSpectralKernel α u)) (Ioi 0) :=
      (hiu_n.add hil_n).congr_fun (fun _ _ => (mul_add _ _ _).symm) measurableSet_Ioi
    rw [← sub_pos, ← integral_sub hin him]
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => sub_nonneg.mpr <|
        mul_le_mul_of_nonneg_right (exp_le_exp.mpr <| by
          have : ((2 * n + 1 : ℕ) : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
          nlinarith) (add_pos (upperSpectralKernel_pos hα0 hα1)
            (lowerSpectralKernel_pos hα0 hα1 hu)).le) (hin.sub him)]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support (fun u : ℝ =>
        exp (-(2 * ((2 * n + 1 : ℕ) : ℝ) * u)) *
          (upperSpectralKernel α u + lowerSpectralKernel α u) -
        exp (-(2 * ((2 * m + 1 : ℕ) : ℝ) * u)) *
          (upperSpectralKernel α u + lowerSpectralKernel α u)) ∩ Ioi 0 := fun u hu => by
      refine ⟨(sub_pos.mpr <| mul_lt_mul_of_pos_right (exp_lt_exp.mpr ?_)
        (add_pos (upperSpectralKernel_pos hα0 hα1)
          (lowerSpectralKernel_pos hα0 hα1 hu.1))).ne', hu.1⟩
      have : ((2 * n + 1 : ℕ) : ℝ) < ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      nlinarith [hu.1]
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)

/-! ### Part 4: Universal single-crossing, Laplace sign propagation, and main theorem -/
private lemma strictAnti_of_hasDerivAt_neg' {f f' : ℝ → ℝ}
    (hd : ∀ x : ℝ, HasDerivAt f (f' x) x) (hneg : ∀ x : ℝ, f' x < 0) : StrictAnti f :=
  strictAntiOn_univ.mp (strictAntiOn_of_hasDerivWithinAt_neg convex_univ
    (fun x _ => (hd x).continuousAt.continuousWithinAt)
    (fun x _ => (hd x).hasDerivWithinAt) (fun x _ => hneg x))
private lemma mono_nonneg_Ici {f f' : ℝ → ℝ} (h0 : f 0 = 0)
    (hd : ∀ x : ℝ, 0 ≤ x → HasDerivAt f (f' x) x)
    (hnn : ∀ x : ℝ, 0 ≤ x → 0 ≤ f' x) {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hm : MonotoneOn f (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx => hnn x (interior_subset hx))
  have hv := hm self_mem_Ici hu hu; rwa [h0] at hv
private lemma arctan_le_self_nonneg {u : ℝ} (hu : 0 ≤ u) : arctan u ≤ u := by
  suffices h : 0 ≤ u - arctan u by linarith
  exact mono_nonneg_Ici (by simp) (fun x _ => (hasDerivAt_id' x).sub (hasDerivAt_arctan x))
    (fun x _ => sub_nonneg.mpr (div_le_one_of_le₀ (le_add_of_nonneg_right (sq_nonneg x))
      (by positivity))) hu
private lemma sinh_ge_self_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ sinh u := by
  suffices h : 0 ≤ sinh u - u by linarith
  exact mono_nonneg_Ici (by simp) (fun x _ => (hasDerivAt_sinh_real x).sub (hasDerivAt_id' x))
    (fun x _ => by
      have he := exp_pos x
      have hi : (exp x - 1) ^ 2 * (exp x)⁻¹ = exp x + (exp x)⁻¹ - 2 := by field_simp [he.ne']; ring
      rw [cosh_eq, exp_neg]
      linarith [mul_nonneg (sq_nonneg (exp x - 1)) (inv_nonneg.mpr he.le)]) hu
private lemma log_one_add_pade {u : ℝ} (hu : 0 ≤ u) :
    2 * u / (2 + u) ≤ log (1 + u) ∧ log (1 + u) ≤ u * (6 + u) / (6 + 4 * u) := by
  have h1 : 0 ≤ log (1 + u) - 2 * u / (2 + u) :=
    mono_nonneg_Ici (f := fun t => log (1 + t) - 2 * t / (2 + t))
      (f' := fun x => x ^ 2 / ((1 + x) * (2 + x) ^ 2)) (by norm_num)
      (fun x hx => by
        have hp1 : 0 < 1 + x := by linarith
        have hp2 : 0 < 2 + x := by linarith
        have hd1 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + x)⁻¹) x := by
          simpa using ((hasDerivAt_id' x).const_add 1).log hp1.ne'
        have hd2 : HasDerivAt (fun t : ℝ => 2 * t / (2 + t)) (4 / (2 + x) ^ 2) x :=
          (((hasDerivAt_id' x).const_mul 2).fun_div
            ((hasDerivAt_id' x).const_add 2) hp2.ne').congr_deriv (by field_simp [hp2.ne']; ring)
        exact (hd1.sub hd2).congr_deriv (by field_simp [hp1.ne', hp2.ne']; ring))
      (fun x hx => div_nonneg (sq_nonneg x) (mul_nonneg (by linarith) (sq_nonneg _))) hu
  have h2 : 0 ≤ u * (6 + u) / (6 + 4 * u) - log (1 + u) :=
    mono_nonneg_Ici (f := fun t => t * (6 + t) / (6 + 4 * t) - log (1 + t))
      (f' := fun x => 4 * x ^ 3 / ((1 + x) * (6 + 4 * x) ^ 2)) (by norm_num)
      (fun x hx => by
        have hp1 : 0 < 1 + x := by linarith
        have hp6 : 0 < 6 + 4 * x := by linarith
        have hnum : HasDerivAt (fun t : ℝ => t * (6 + t)) (6 + 2 * x) x :=
          ((hasDerivAt_id' x).fun_mul ((hasDerivAt_id' x).const_add 6)).congr_deriv (by ring)
        have hden : HasDerivAt (fun t : ℝ => 6 + 4 * t) 4 x :=
          (((hasDerivAt_id' x).const_mul 4).const_add 6).congr_deriv (by ring)
        have hd2 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + x)⁻¹) x := by
          simpa using ((hasDerivAt_id' x).const_add 1).log hp1.ne'
        exact ((hnum.fun_div hden hp6.ne').sub hd2).congr_deriv
          (by field_simp [hp1.ne', hp6.ne']; ring))
      (fun x hx => div_nonneg (by positivity) (mul_nonneg (by linarith) (sq_nonneg _))) hu
  exact ⟨by linarith, by linarith⟩
private lemma log_one_add_le_seven_div {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    log (1 + u) ≤ 7 * u / (7 + 3 * u) := by
  set f : ℝ → ℝ := fun t => 7 * t / (7 + 3 * t) - log (1 + t)
  have hd : ∀ x : ℝ, 0 ≤ x →
      HasDerivAt f (x * (7 - 9 * x) / ((1 + x) * (7 + 3 * x) ^ 2)) x := fun x hx => by
    have hp1 : 0 < 1 + x := by linarith
    have hp7 : 0 < 7 + 3 * x := by linarith
    have hd1 := ((hasDerivAt_id' x).const_mul 7).fun_div
      (((hasDerivAt_id' x).const_mul 3).const_add 7) hp7.ne'
    have hd2 : HasDerivAt (fun t : ℝ => log (1 + t)) ((1 + x)⁻¹) x := by
      simpa using ((hasDerivAt_id' x).const_add 1).log hp1.ne'
    exact (hd1.sub hd2).congr_deriv (by field_simp [hp1.ne', hp7.ne']; ring)
  suffices hf : 0 ≤ f u by dsimp only [f] at hf; linarith
  rcases le_total u (7 / 9) with hle | hge
  · have hm : MonotoneOn f (Icc 0 (7 / 9)) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (7 / 9))
        (fun x hx => (hd x hx.1).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (interior_subset hx).1).hasDerivWithinAt)
        (fun x hx => by
          have hx' : x ∈ Ioo (0 : ℝ) (7 / 9) := by rwa [interior_Icc] at hx
          exact div_nonneg (mul_nonneg hx'.1.le (by linarith [hx'.2]))
            (mul_nonneg (by linarith [hx'.1]) (sq_nonneg _)))
    simpa [f] using hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hle⟩ hu0
  · have ha : AntitoneOn f (Icc (7 / 9) 1) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (7 / 9) 1)
        (fun x hx => (hd x (by linarith [hx.1])).continuousAt.continuousWithinAt)
        (fun x hx => (hd x (by linarith [(interior_subset hx).1])).hasDerivWithinAt)
        (fun x hx => by
          have hx' : x ∈ Ioo (7 / 9 : ℝ) 1 := by rwa [interior_Icc] at hx
          exact div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (by linarith [hx'.1]) (by linarith [hx'.1]))
            (mul_nonneg (by linarith [hx'.1]) (sq_nonneg _)))
    have hv := ha ⟨hge, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
    have hf1 : 0 ≤ f 1 := by simp only [f]; linarith [log_two_lt_d9]
    exact hf1.trans hv
private lemma exp_neg_pade {s : ℝ} (hs : 0 ≤ s) :
    (6 - 2 * s) / (6 + 4 * s + s ^ 2) ≤ exp (-s) ∧
      exp (-s) ≤ (6 - 4 * s + s ^ 2) / (6 + 2 * s) := by
  have hf2 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 2 - exp x * (2 - 2 * x) := fun x hx =>
    mono_nonneg_Ici (by norm_num) (fun t _ => (((hasDerivAt_exp t).fun_mul
        (((hasDerivAt_id' t).const_mul 2).const_sub 2)).const_sub 2).congr_deriv
        (show -(exp t * (2 - 2 * t) + exp t * -(2 * 1)) = 2 * t * exp t by ring))
      (fun t (ht : 0 ≤ t) => by positivity) hx
  have hf1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ 4 + 2 * x - exp x * (4 - 2 * x) := fun x hx =>
    mono_nonneg_Ici (by norm_num)
      (fun t _ => ((((hasDerivAt_id' t).const_mul 2).const_add 4).fun_sub
        ((hasDerivAt_exp t).fun_mul (((hasDerivAt_id' t).const_mul 2).const_sub 4))).congr_deriv
        (show 2 * 1 - (exp t * (4 - 2 * t) + exp t * -(2 * 1)) =
          2 - exp t * (2 - 2 * t) by ring)) hf2 hx
  have hf0 : 0 ≤ 6 + 4 * s + s ^ 2 - exp s * (6 - 2 * s) := mono_nonneg_Ici (by norm_num)
      (fun t _ => (((((hasDerivAt_id' t).const_mul 4).const_add 6).fun_add
        (hasDerivAt_pow 2 t)).fun_sub ((hasDerivAt_exp t).fun_mul
        (((hasDerivAt_id' t).const_mul 2).const_sub 6))).congr_deriv (by norm_num; ring)) hf1 hs
  have hg1 : ∀ x : ℝ, 0 ≤ x → 0 ≤ exp x * (2 - 2 * x + x ^ 2) - 2 := fun x hx =>
    mono_nonneg_Ici (by norm_num) (fun t _ => (((hasDerivAt_exp t).fun_mul
        ((((hasDerivAt_id' t).const_mul 2).const_sub 2).fun_add (hasDerivAt_pow 2 t))).sub_const
        2).congr_deriv (show exp t * (2 - 2 * t + t ^ 2) +
          exp t * (-(2 * 1) + ↑(2 : ℕ) * t ^ (2 - 1)) = t ^ 2 * exp t by norm_num; ring))
      (fun t (_ : 0 ≤ t) => by positivity) hx
  have hg0 : 0 ≤ exp s * (6 - 4 * s + s ^ 2) - (6 + 2 * s) := mono_nonneg_Ici (by norm_num)
      (fun t _ => (((hasDerivAt_exp t).fun_mul
        ((((hasDerivAt_id' t).const_mul 4).const_sub 6).fun_add (hasDerivAt_pow 2 t))).fun_sub
        (((hasDerivAt_id' t).const_mul 2).const_add 6)).congr_deriv (by norm_num; ring)) hg1 hs
  refine ⟨?_, ?_⟩
  · rw [div_le_iff₀ (by positivity), exp_neg, ← div_eq_inv_mul,
      le_div_iff₀ (exp_pos s), mul_comm]; linarith
  · rw [le_div_iff₀ (by positivity), exp_neg, inv_mul_eq_div, div_le_iff₀ (exp_pos s)]; linarith
private lemma exp_ge_deg5 {s : ℝ} (hs : 0 ≤ s) :
    1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120 ≤ exp s := by
  have h := sum_le_exp_of_nonneg hs 6
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h; norm_num at h; linarith
private noncomputable def radX (x : ℝ) : ℝ :=
  sqrt (π ^ 2 + x ^ 2)
private noncomputable def thetaX (x : ℝ) : ℝ :=
  π / 2 + arctan (x / π)
private noncomputable def logExpAux (x : ℝ) : ℝ :=
  (1 + exp (-x)) * log (1 + exp x)
private noncomputable def logExpAuxDeriv (x : ℝ) : ℝ :=
  1 - exp (-x) * log (1 + exp x)
private noncomputable def halfAngleNumer (x : ℝ) : ℝ :=
  (radX x + x) * logExpAux x ^ 2 - radX x * (radX x + 2 * x) * logExpAux x +
    radX x ^ 3 * logExpAuxDeriv x
private lemma radX_pos (x : ℝ) : 0 < radX x :=
  sqrt_pos.mpr (by positivity)
private lemma radX_sq (x : ℝ) : radX x ^ 2 = π ^ 2 + x ^ 2 :=
  sq_sqrt (by positivity)
private lemma abs_lt_radX (x : ℝ) : |x| < radX x := by
  rw [← sqrt_sq_eq_abs]; exact sqrt_lt_sqrt (sq_nonneg x)
    (lt_add_of_pos_left _ (sq_pos_of_pos pi_pos))
private lemma radX_add_pos (x : ℝ) : 0 < radX x + x := by
  linarith [abs_lt_radX x, neg_abs_le x]
private lemma radX_sub_pos (x : ℝ) : 0 < radX x - x := by
  linarith [abs_lt_radX x, le_abs_self x]
private lemma hasDerivAt_radX (x : ℝ) : HasDerivAt radX (x / radX x) x := by
  unfold radX
  have hp : 0 < π ^ 2 + x ^ 2 := by positivity
  exact (((hasDerivAt_pow 2 x).const_add (π ^ 2)).sqrt hp.ne').congr_deriv (by ring)
private lemma hasDerivAt_thetaX (x : ℝ) :
    HasDerivAt thetaX (π / (π ^ 2 + x ^ 2)) x := by
  unfold thetaX
  have hp := pi_pos; have h1 := ((hasDerivAt_id' x).div_const π).arctan.const_add (π / 2)
  exact h1.congr_deriv (by
    have h2 : 0 < π ^ 2 + x ^ 2 := by positivity
    field_simp [hp.ne', h2.ne'])
private lemma thetaX_mem_Ioo (x : ℝ) : thetaX x ∈ Ioo 0 π :=
  ⟨by unfold thetaX; linarith [neg_pi_div_two_lt_arctan (x / π)],
   by unfold thetaX; linarith [arctan_lt_pi_div_two (x / π)]⟩
private lemma logExpAux_pos (x : ℝ) : 0 < logExpAux x :=
  mul_pos (by positivity) (log_pos (by linarith [exp_pos x]))
private lemma logExpAuxDeriv_pos (x : ℝ) : 0 < logExpAuxDeriv x := by
  unfold logExpAuxDeriv
  have he : 0 < exp x := exp_pos x
  have hlt : log (1 + exp x) < exp x := by
    have h := add_one_lt_exp he.ne'; rw [← exp_lt_exp, exp_log (by linarith)]; linarith
  rw [exp_neg, sub_pos, inv_mul_lt_iff₀ he, mul_one]; exact hlt
private lemma hasDerivAt_logExpAux (x : ℝ) :
    HasDerivAt logExpAux (logExpAuxDeriv x) x := by
  unfold logExpAux logExpAuxDeriv
  have he : 0 < exp x := exp_pos x; have hp : 0 < 1 + exp x := by linarith
  have h1 : HasDerivAt (fun t : ℝ => 1 + exp (-t)) (-exp (-x)) x := by
    simpa using ((hasDerivAt_id' x).neg.exp).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => log (1 + exp t)) (exp x / (1 + exp x)) x := by
    simpa using ((hasDerivAt_exp x).const_add 1).log hp.ne'
  exact (h1.mul h2).congr_deriv (by
    have hmul : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    field_simp [hp.ne']; linarith [hmul])
private lemma log_one_add_exp_eq (x : ℝ) :
    log (1 + exp x) = x + log (1 + exp (-x)) := by
  have h1 : 1 + exp x = exp x * (1 + exp (-x)) := by
    rw [mul_add, mul_one, ← exp_add, add_neg_cancel, exp_zero, add_comm]
  rw [h1, log_mul (exp_pos x).ne' (by positivity), log_exp]
private lemma halfAngleNumer_pos_decomp (x : ℝ) :
    halfAngleNumer x = π ^ 4 / (radX x + x) + (x ^ 2 - π ^ 2) * (logExpAux x - x) +
        (radX x + x) * (logExpAux x - x) ^ 2 -
        radX x ^ 3 * exp (-x) * (x + log (1 + exp (-x))) ∧ halfAngleNumer x =
      (3 * π ^ 4 + 2 * π ^ 2 * x ^ 2 - x ^ 4) / (4 * (radX x + x)) + (radX x + x) *
          (logExpAux x - x - (π ^ 2 - x ^ 2) / (2 * (radX x + x))) ^ 2 -
        radX x ^ 3 * exp (-x) * (x + log (1 + exp (-x))) := by
  set r := radX x; set g := logExpAux x
  set h := g - x; have hrp : 0 < r + x := radX_add_pos x
  have hrsq : r ^ 2 = π ^ 2 + x ^ 2 := radX_sq x
  have hpi4 : (r - x) * π ^ 2 * (r + x) = π ^ 4 := by
    calc (r - x) * π ^ 2 * (r + x) = (r ^ 2 - x ^ 2) * π ^ 2 := by ring
      _ = π ^ 4 := by rw [hrsq]; ring
  have hgd : logExpAuxDeriv x = 1 - exp (-x) * (x + log (1 + exp (-x))) := by
    unfold logExpAuxDeriv; rw [log_one_add_exp_eq]
  have hg_eq : g = x + h := by simp [h]
  have hfirst : halfAngleNumer x = π ^ 4 / (r + x) + (x ^ 2 - π ^ 2) * h + (r + x) * h ^ 2 -
        r ^ 3 * exp (-x) * (x + log (1 + exp (-x))) := by
    unfold halfAngleNumer
    change (r + x) * g ^ 2 - r * (r + 2 * x) * g + r ^ 3 * logExpAuxDeriv x = _; rw [hgd, hg_eq]
    field_simp [hrp.ne']
    have hsub : ((r + x) * (x + h) ^ 2 - r * (r + 2 * x) * (x + h) +
          r ^ 3 * (1 - exp (-x) * (x + log (1 + exp (-x))))) * (r + x) -
        (π ^ 4 + ((x ^ 2 - π ^ 2) * h + (r + x) * h ^ 2 -
          r ^ 3 * exp (-x) * (x + log (1 + exp (-x)))) * (r + x)) = (r ^ 2 - (π ^ 2 + x ^ 2)) *
          (r ^ 2 + π ^ 2 - x ^ 2 - r * h - x * h) := by ring
    have hz : r ^ 2 - (π ^ 2 + x ^ 2) = 0 := by linarith [hrsq]
    rw [hz, zero_mul] at hsub; linarith
  refine ⟨hfirst, ?_⟩
  rw [hfirst]; field_simp [hrp.ne']; ring
private lemma halfAngleNumer_pos_aux_neg {x : ℝ} (hx1 : -15 / 8 < x) (hx2 : x < 0) :
    0 < halfAngleNumer x := by
  have hpi_lo : (3141 / 1000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi_hi : π < (1571 / 500 : ℝ) := by linarith [pi_lt_d4]
  set r := radX x; have hr_pos : 0 < r := radX_pos x
  have hrsq : r ^ 2 = π ^ 2 + x ^ 2 := radX_sq x; set s := -x
  have hs0 : 0 < s := by simp [s]; linarith
  have hs1 : s < 15 / 8 := by simp [s]; linarith
  rcases le_or_gt r (2 * s) with hr2s | hr2s
  · unfold halfAngleNumer
    have ht1 : 0 < (r + x) * logExpAux x ^ 2 :=
      mul_pos (radX_add_pos x) (sq_pos_of_pos (logExpAux_pos x))
    have ht2 : r * (r + 2 * x) * logExpAux x ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos hr_pos.le (by simp [s] at hr2s; linarith))
        (logExpAux_pos x).le
    have ht3 : 0 < r ^ 3 * logExpAuxDeriv x := mul_pos (pow_pos hr_pos 3) (logExpAuxDeriv_pos x)
    linarith
  set rl : ℝ := 3141 / 1000 + 7 / 50 * s ^ 2; set rh : ℝ := 1571 / 500 + 4 / 25 * s ^ 2
  have hrl_le : rl ≤ r := by
    have hsq : rl ^ 2 ≤ r ^ 2 := by
      rw [hrsq]; have hs2 : s ^ 2 ≤ (15 / 8) ^ 2 := (pow_lt_pow_left₀ hs1 hs0.le (by omega)).le
      have hs4 : s ^ 4 ≤ (15 / 8) ^ 2 * s ^ 2 := by nlinarith only [hs2, sq_nonneg s]
      have hp2 : (3141 / 1000 : ℝ) ^ 2 ≤ π ^ 2 :=
        pow_le_pow_left₀ (by norm_num) (by linarith only [pi_gt_d4]) 2
      dsimp only [rl]; rw [show x ^ 2 = s ^ 2 by dsimp only [s]; ring]
      linarith only [hp2, hs4, sq_nonneg s]
    exact (sq_le_sq₀ (by positivity) hr_pos.le).mp hsq
  have hr_le : r ≤ rh := by
    have hsq : r ^ 2 ≤ rh ^ 2 := by
      have hp2 : π ^ 2 ≤ (1571 / 500 : ℝ) ^ 2 :=
        pow_le_pow_left₀ pi_pos.le (by linarith only [pi_lt_d4]) 2
      rw [hrsq]; dsimp only [rh, s]; linarith only [hp2, sq_nonneg x, sq_nonneg (x ^ 2)]
    exact (sq_le_sq₀ hr_pos.le (by positivity)).mp hsq
  set w := exp (-s); have hw_pos : 0 < w := exp_pos (-s)
  obtain ⟨hwl, hwh⟩ := exp_neg_pade hs0.le
  obtain ⟨hlog_lo, hlog_hi⟩ := log_one_add_pade hw_pos.le; set wln : ℝ := 6 - 2 * s
  set wld : ℝ := 6 + 4 * s + s ^ 2; set whn : ℝ := 6 - 4 * s + s ^ 2
  set whd : ℝ := 6 + 2 * s; have hwln_pos : 0 < wln := by simp only [wln]; linarith
  have hwld_pos : 0 < wld := by simp only [wld]; positivity
  have hwhn_pos : 0 < whn := by dsimp only [whn]; linarith only [sq_nonneg (s - 2)]
  have hwhd_pos : 0 < whd := by simp only [whd]; positivity
  have hg_eq : logExpAux x = (1 + w) / w * log (1 + w) := by
    unfold logExpAux
    have hnx : -x = s := rfl; have hx_eq : x = -s := by simp [s]
    rw [hnx, hx_eq]; change (1 + exp s) * log (1 + w) = (1 + w) / w * log (1 + w)
    congr 1
    have hmw : w * exp s = 1 := by simp only [w, ← exp_add, neg_add_cancel, exp_zero]
    field_simp [hw_pos.ne']; linarith
  have hg_lo : 2 * (wld + wln) / (2 * wld + wln) ≤ logExpAux x := by
    have h1 : 2 * (1 + w) / (2 + w) ≤ logExpAux x := by
      rw [hg_eq]
      have := mul_le_mul_of_nonneg_left hlog_lo (by positivity : 0 ≤ (1 + w) / w)
      refine le_trans ?_ this
      field_simp [hw_pos.ne', (show (0 : ℝ) < 2 + w by positivity).ne']; exact le_rfl
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; rw [div_le_iff₀ hwld_pos] at hwl
    nlinarith
  have hg_hi : logExpAux x ≤ (whd + whn) * (6 * whd + whn) / (whd * (6 * whd + 4 * whn)) := by
    have h1 : logExpAux x ≤ (1 + w) * (6 + w) / (6 + 4 * w) := by
      rw [hg_eq]
      have := mul_le_mul_of_nonneg_left hlog_hi (by positivity : 0 ≤ (1 + w) / w)
      refine le_trans this ?_
      field_simp [hw_pos.ne', (show (0 : ℝ) < 6 + 4 * w by positivity).ne']; exact le_rfl
    refine le_trans h1 ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; rw [le_div_iff₀ hwhd_pos] at hwh
    have hdiff : 0 ≤ (whn - w * whd) * (18 * whd + 6 * whn + 6 * w * whd + 4 * w * whn) :=
      mul_nonneg (by linarith) (by positivity)
    linarith
  have hgp_lo : 3 * wln / (6 * wld + 4 * wln) ≤ logExpAuxDeriv x := by
    have hgd_eq : logExpAuxDeriv x = 1 - log (1 + w) / w := by
      unfold logExpAuxDeriv
      have hnx : -x = s := rfl; have hx_eq : x = -s := by simp [s]
      rw [hnx, hx_eq, div_eq_inv_mul, show w⁻¹ = exp s by simp only [w, exp_neg, inv_inv]]
    have h1 : 3 * w / (6 + 4 * w) ≤ logExpAuxDeriv x := by
      rw [hgd_eq]
      have hdiv : log (1 + w) / w ≤ (6 + w) / (6 + 4 * w) := by
        rw [div_le_div_iff₀ hw_pos (by positivity)]
        linarith [(le_div_iff₀ (show (0 : ℝ) < 6 + 4 * w by positivity)).mp hlog_hi]
      have hsub : 1 - (6 + w) / (6 + 4 * w) = 3 * w / (6 + 4 * w) := by
        field_simp [(show (0 : ℝ) < 6 + 4 * w by positivity).ne']; ring
      linarith
    refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; rw [div_le_iff₀ hwld_pos] at hwl
    nlinarith
  have hrl_sub : 0 < rl - s := by dsimp only [rl]; linarith only [hs1, sq_nonneg s]
  have hterm1 : (rl - s) * (2 * (wld + wln) / (2 * wld + wln)) ^ 2 ≤
      (r + x) * logExpAux x ^ 2 := by
    have hrx : rl - s ≤ r + x := by simp only [s]; linarith
    exact mul_le_mul hrx
      (pow_le_pow_left₀ (by positivity) hg_lo 2) (by positivity) (radX_add_pos x).le
  have hterm2 : r * (r + 2 * x) * logExpAux x ≤
      rh * (rh - 2 * s) * ((whd + whn) * (6 * whd + whn) / (whd * (6 * whd + 4 * whn))) := by
    have hrr : r * (r + 2 * x) ≤ rh * (rh - 2 * s) := by
      have : r + 2 * x = r - 2 * s := by simp [s]
      rw [this]; exact mul_le_mul hr_le (by linarith) (by linarith) (by linarith)
    exact mul_le_mul hrr hg_hi (logExpAux_pos x).le (mul_nonneg (by linarith) (by linarith))
  have hterm3 : rl ^ 3 * (3 * wln / (6 * wld + 4 * wln)) ≤ r ^ 3 * logExpAuxDeriv x :=
    mul_le_mul (pow_le_pow_left₀ (by positivity) hrl_le 3) hgp_lo
      (by positivity) (pow_nonneg hr_pos.le 3)
  suffices hcomb : 0 < (rl - s) * (2 * (wld + wln) / (2 * wld + wln)) ^ 2 -
      rh * (rh - 2 * s) * ((whd + whn) * (6 * whd + whn) / (whd * (6 * whd + 4 * whn))) +
      rl ^ 3 * (3 * wln / (6 * wld + 4 * wln)) by
    unfold halfAngleNumer; linarith
  set gld : ℝ := 2 * wld + wln; set ghd : ℝ := whd * (6 * whd + 4 * whn)
  set gpd : ℝ := 6 * wld + 4 * wln; have hgld : 0 < gld := by positivity
  have hghd : 0 < ghd := by positivity
  have hgpd : 0 < gpd := by positivity
  set t : ℝ := s / (15 / 8 - s); have ht_pos : 0 < t := div_pos hs0 (by linarith)
  have ht1 : 0 < 1 + t := by linarith
  have hs_eq : s = 15 / 8 * t / (1 + t) := by
    have hd : (15 : ℝ) - s * 8 ≠ 0 := by linarith
    have hd' : (15 : ℝ) / 8 - s ≠ 0 := by linarith
    have h1t : 1 + t = (15 / 8) / (15 / 8 - s) := by simp only [t]; field_simp [hd, hd']; ring
    rw [eq_div_iff ht1.ne', h1t]; simp only [t]; field_simp [hd, hd']
  have hnum_pos : 0 < ((rl - s) * (2 * (wld + wln)) ^ 2 * (ghd * gpd) -
        rh * (rh - 2 * s) * ((whd + whn) * (6 * whd + whn) * (gld ^ 2 * gpd)) +
        rl ^ 3 * (3 * wln) * (gld ^ 2 * ghd)) * (1 + t) ^ 14 := by
    have hid : ((rl - s) * (2 * (wld + wln)) ^ 2 * (ghd * gpd) -
        rh * (rh - 2 * s) * ((whd + whn) * (6 * whd + whn) * (gld ^ 2 * gpd)) +
        rl ^ 3 * (3 * wln) * (gld ^ 2 * ghd)) * (1 + t) ^ 14 =
          (23173234749981 / 3125000 : ℝ) + (3976020704647701 / 25000000 : ℝ) * t +
            (58389350600409003 / 40000000 : ℝ) * t ^ 2 +
            (1585146723621903207 / 200000000 : ℝ) * t ^ 3 +
            (46375703100940047003 / 1600000000 : ℝ) * t ^ 4 +
            (244113628488267162393 / 3200000000 : ℝ) * t ^ 5 +
            (122785764288743212573131 / 819200000000 : ℝ) * t ^ 6 +
            (293809277086602855286491 / 1310720000000 : ℝ) * t ^ 7 +
            (13476918701415105026721621 / 52428800000000 : ℝ) * t ^ 8 +
            (23626554007378579763000931 / 104857600000000 : ℝ) * t ^ 9 +
            (62415297930140145237963753 / 419430400000000 : ℝ) * t ^ 10 +
            (120593729618370699530351499 / 1677721600000000 : ℝ) * t ^ 11 +
            (64491880436687252397648951 / 2684354560000000 : ℝ) * t ^ 12 +
            (133600465862719259464653381 / 26843545600000000 : ℝ) * t ^ 13 +
            (103571677014532640930798379 / 214748364800000000 : ℝ) * t ^ 14 := by
      dsimp only [rl, rh, gld, ghd, gpd, wln, wld, whn, whd]; rw [hs_eq]
      have hne : 1 + t ≠ 0 := ht1.ne'; clear * - hne; field_simp [hne]; ring
    rw [hid]; positivity
  have hraw : 0 < (rl - s) * (2 * (wld + wln)) ^ 2 * (ghd * gpd) -
      rh * (rh - 2 * s) * ((whd + whn) * (6 * whd + whn) * (gld ^ 2 * gpd)) +
      rl ^ 3 * (3 * wln) * (gld ^ 2 * ghd) := pos_of_mul_pos_left hnum_pos (by positivity)
  have hfrac : (rl - s) * (2 * (wld + wln) / gld) ^ 2 -
      rh * (rh - 2 * s) * ((whd + whn) * (6 * whd + whn) / ghd) +
      rl ^ 3 * (3 * wln / gpd) = ((rl - s) * (2 * (wld + wln)) ^ 2 * (ghd * gpd) -
        rh * (rh - 2 * s) * ((whd + whn) * (6 * whd + whn) * (gld ^ 2 * gpd)) +
        rl ^ 3 * (3 * wln) * (gld ^ 2 * ghd)) / (gld ^ 2 * ghd * gpd) := by
    field_simp [hgld.ne', hghd.ne', hgpd.ne']
  rw [hfrac]; exact div_pos hraw (by positivity)
private lemma halfAngleNumer_pos_aux_c1 {x : ℝ} (hx2 : 0 ≤ x) (hx3 : x < 3 / 2) :
    0 < halfAngleNumer x := by
  have hpi_lo : (3141 / 1000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi_hi : π < (1571 / 500 : ℝ) := by linarith [pi_lt_d4]
  set r := radX x; have hr_pos : 0 < r := radX_pos x
  have hrsq : r ^ 2 = π ^ 2 + x ^ 2 := radX_sq x; have hcs := (halfAngleNumer_pos_decomp x).2
  have hsq_nn : 0 ≤ (r + x) * (logExpAux x - x - (π ^ 2 - x ^ 2) / (2 * (r + x))) ^ 2 :=
    mul_nonneg (radX_add_pos x).le (sq_nonneg _)
  set pl : ℝ := 3141 / 1000; set rh : ℝ := 1571 / 500 + 4 / 25 * x ^ 2
  have hr_le : r ≤ rh := (sq_le_sq₀ hr_pos.le (by simp only [rh]; positivity)).mp
    (by have hp2 : π ^ 2 ≤ (1571 / 500 : ℝ) ^ 2 :=
          pow_le_pow_left₀ pi_pos.le (by linarith only [pi_lt_d4]) 2
        rw [hrsq]; dsimp only [rh]; linarith only [hp2, sq_nonneg x, sq_nonneg (x ^ 2)])
  have hnum_cs : 3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4 ≤
      3 * π ^ 4 + 2 * π ^ 2 * x ^ 2 - x ^ 4 := by
    have hp2 : pl ^ 2 ≤ π ^ 2 := (sq_le_sq₀ (by positivity) pi_pos.le).mpr hpi_lo.le
    have hp4 : pl ^ 4 ≤ π ^ 4 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg pl) hp2 2
    linarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg x)]
  have hcs_pos : 0 < 3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4 := by
    have hx2' : x ^ 2 ≤ 9 / 4 := by nlinarith only [hx2, hx3]
    have hx4' : x ^ 4 ≤ 81 / 16 := by nlinarith only [hx2', sq_nonneg x]
    dsimp only [pl]; linarith only [hx4', sq_nonneg x]
  have hcs_lb : (3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) / (4 * (rh + x)) ≤
      (3 * π ^ 4 + 2 * π ^ 2 * x ^ 2 - x ^ 4) / (4 * (r + x)) :=
    div_le_div₀ (by linarith) hnum_cs (by linarith [radX_add_pos x]) (by linarith)
  set E : ℝ := 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120
  have hE_pos : 0 < E := by simp only [E]; positivity
  have hE_le : E ≤ exp x := exp_ge_deg5 hx2; set w := exp (-x)
  have hw_pos : 0 < w := exp_pos (-x); have hw1 : w ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hw_le : w ≤ 1 / E := by
    rw [le_div_iff₀ hE_pos]
    have hwx : w * exp x = 1 := by
      change exp (-x) * exp x = 1; rw [← exp_add, neg_add_cancel, exp_zero]
    exact (mul_le_mul_of_nonneg_left hE_le hw_pos.le).trans_eq hwx
  have hlw : log (1 + w) ≤ 7 / (7 * E + 3) := by
    refine (log_one_add_le_seven_div hw_pos.le hw1).trans ?_
    rw [div_le_div_iff₀ (by positivity) (by positivity)]; rw [le_div_iff₀ hE_pos] at hw_le; linarith
  have hrhs_ub : r ^ 3 * w * (x + log (1 + w)) ≤
      rh ^ 3 * (x * (7 * E + 3) + 7) / (E * (7 * E + 3)) := by
    have h1 : w * (x + log (1 + w)) ≤ (1 / E) * (x + 7 / (7 * E + 3)) :=
      mul_le_mul hw_le (by linarith) (add_nonneg hx2 (log_nonneg (by linarith))) (by positivity)
    have h2 : r ^ 3 * (w * (x + log (1 + w))) ≤ rh ^ 3 * ((1 / E) * (x + 7 / (7 * E + 3))) :=
      mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_le 3) h1
        (mul_nonneg hw_pos.le (add_nonneg hx2 (log_nonneg (by linarith))))
        (by positivity)
    exact ((by ring : r ^ 3 * w * (x + log (1 + w)) =
        r ^ 3 * (w * (x + log (1 + w)))).trans_le h2).trans_eq
      (by field_simp [hE_pos.ne', (show (0 : ℝ) < 7 * E + 3 by positivity).ne'])
  set t : ℝ := x / (3 / 2 - x); have ht_nn : 0 ≤ t := div_nonneg hx2 (by linarith)
  have ht1 : 0 < 1 + t := by linarith
  have hx_eq : x = 3 / 2 * t / (1 + t) := by
    have hd : (3 : ℝ) - x * 2 ≠ 0 := by linarith
    have hd' : (3 : ℝ) / 2 - x ≠ 0 := by linarith
    have h1t : 1 + t = (3 / 2) / (3 / 2 - x) := by simp only [t]; field_simp [hd, hd']; ring
    rw [eq_div_iff ht1.ne', h1t]; simp only [t]; field_simp [hd, hd']
  have hpoly : 0 < ((3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
      4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7)) * (1 + t) ^ 14 := by
    have hid : ((3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
        4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7)) * (1 + t) ^ 14 =
          (95599409991871 / 500000000000 : ℝ) + (5945219823847889 / 2000000000000 : ℝ) * t +
            (34704436310333189 / 1600000000000 : ℝ) * t ^ 2 +
            (1570802718410471249 / 16000000000000 : ℝ) * t ^ 3 +
            (39326339134624173803 / 128000000000000 : ℝ) * t ^ 4 +
            (898439938603612882501 / 1280000000000000 : ℝ) * t ^ 5 +
            (617011130854552105221 / 512000000000000 : ℝ) * t ^ 6 +
            (201796807088526963411 / 128000000000000 : ℝ) * t ^ 7 +
            (129032692522972038617433 / 81920000000000000 : ℝ) * t ^ 8 +
            (97583155153797306115981 / 81920000000000000 : ℝ) * t ^ 9 +
            (1092392312076494557461421 / 1638400000000000000 : ℝ) * t ^ 10 +
            (108363187294866473229191 / 409600000000000000 : ℝ) * t ^ 11 +
            (56209546630320674537473 / 819200000000000000 : ℝ) * t ^ 12 +
            (2007048465524803188353 / 204800000000000000 : ℝ) * t ^ 13 +
            (766090542209130272261 / 1638400000000000000 : ℝ) * t ^ 14 := by
      have hxc : x * (1 + t) = 3 / 2 * t := by rw [hx_eq, div_mul_cancel₀ _ ht1.ne']
      have hrhc : rh * (1 + t) ^ 2 = 1571 / 500 * (1 + t) ^ 2 + 4 / 25 * (3 / 2 * t) ^ 2 := by
        calc rh * (1 + t) ^ 2 = 1571 / 500 * (1 + t) ^ 2 + 4 / 25 * (x * (1 + t)) ^ 2 := by
              simp only [rh]; ring
          _ = _ := by rw [hxc]
      have hEc : E * (1 + t) ^ 5 = (1 + t) ^ 5 + 3 / 2 * t * (1 + t) ^ 4 +
          (3 / 2 * t) ^ 2 / 2 * (1 + t) ^ 3 + (3 / 2 * t) ^ 3 / 6 * (1 + t) ^ 2 +
          (3 / 2 * t) ^ 4 / 24 * (1 + t) + (3 / 2 * t) ^ 5 / 120 := by
        calc E * (1 + t) ^ 5 = (1 + t) ^ 5 + x * (1 + t) * (1 + t) ^ 4 +
              (x * (1 + t)) ^ 2 / 2 * (1 + t) ^ 3 + (x * (1 + t)) ^ 3 / 6 * (1 + t) ^ 2 +
              (x * (1 + t)) ^ 4 / 24 * (1 + t) + (x * (1 + t)) ^ 5 / 120 := by
                simp only [E]; ring
          _ = _ := by rw [hxc]
      calc ((3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
            4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7)) * (1 + t) ^ 14
          = (3 * pl ^ 4 * (1 + t) ^ 4 + 2 * pl ^ 2 * (x * (1 + t)) ^ 2 * (1 + t) ^ 2 -
              (x * (1 + t)) ^ 4) * (E * (1 + t) ^ 5 *
              (7 * (E * (1 + t) ^ 5) + 3 * (1 + t) ^ 5)) -
            4 * (rh * (1 + t) ^ 2 + x * (1 + t) * (1 + t)) * (rh * (1 + t) ^ 2) ^ 3 *
              (x * (1 + t) * (7 * (E * (1 + t) ^ 5) + 3 * (1 + t) ^ 5) +
                7 * (1 + t) ^ 6) := by ring
        _ = _ := by rw [hxc, hrhc, hEc]; simp only [pl]; ring
    rw [hid]; positivity
  have hraw : 0 < (3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
      4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7) := pos_of_mul_pos_left hpoly (by positivity)
  have hdiff : rh ^ 3 * (x * (7 * E + 3) + 7) / (E * (7 * E + 3)) <
      (3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) / (4 * (rh + x)) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
  rw [hcs]
  change 0 < (3 * π ^ 4 + 2 * π ^ 2 * x ^ 2 - x ^ 4) / (4 * (r + x)) +
    (r + x) * (logExpAux x - x - (π ^ 2 - x ^ 2) / (2 * (r + x))) ^ 2 -
    r ^ 3 * w * (x + log (1 + w))
  linarith
private lemma halfAngleNumer_c2_poly {x s t pl rh E : ℝ} (ht_nn : 0 ≤ t) (ht1 : 0 < 1 + t)
    (hs_eq : s = 2 * t / (1 + t)) (hx_s : x = 3 / 2 + s) (hpl : pl = 3141 / 1000)
    (hrh : rh = 1741 / 500 + 431 / 1000 * s + 29 / 250 * s ^ 2 - 1 / 100 * s ^ 3)
    (hE : E = 112 / 25 * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120)) :
    0 < ((3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
      4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7)) * (1 + t) ^ 18 := by
  have hid : ((3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
      4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7)) * (1 + t) ^ 18 =
        (68539546972823429 / 39062500000000 : ℝ) + (380168286042443197 / 9765625000000 : ℝ) * t +
          (16128262688502664341 / 39062500000000 : ℝ) * t ^ 2 +
          (1696511098906562777 / 610351562500 : ℝ) * t ^ 3 +
          (97382699239684207483 / 7324218750000 : ℝ) * t ^ 4 +
          (7020317702457621401063 / 146484375000000 : ℝ) * t ^ 5 +
          (1315272977861122322237 / 9765625000000 : ℝ) * t ^ 6 +
          (22058690646097429549361 / 73242187500000 : ℝ) * t ^ 7 +
          (158818670388809006429843 / 292968750000000 : ℝ) * t ^ 8 +
          (115631235123603291809227 / 146484375000000 : ℝ) * t ^ 9 +
          (4084524721006866777600727 / 4394531250000000 : ℝ) * t ^ 10 +
          (53699421935424459174153 / 61035156250000 : ℝ) * t ^ 11 +
          (726879872908377028789489 / 1098632812500000 : ℝ) * t ^ 12 +
          (851542109437238862304871 / 2197265625000000 : ℝ) * t ^ 13 +
          (3012388717265154638561 / 17578125000000 : ℝ) * t ^ 14 +
          (59746326417959814017543 / 1098632812500000 : ℝ) * t ^ 15 +
          (33216663554639428918979 / 2929687500000000 : ℝ) * t ^ 16 +
          (1425509291087553213239 / 1098632812500000 : ℝ) * t ^ 17 +
          (425754568282361359349 / 8789062500000000 : ℝ) * t ^ 18 := by
    have hsc : s * (1 + t) = 2 * t := by rw [hs_eq, div_mul_cancel₀ _ ht1.ne']
    have hxc : x * (1 + t) = 3 / 2 * (1 + t) + 2 * t := by linear_combination hx_s * (1 + t) + hsc
    have hrhc : rh * (1 + t) ^ 3 = 1741 / 500 * (1 + t) ^ 3 +
        431 / 1000 * (2 * t) * (1 + t) ^ 2 + 29 / 250 * (2 * t) ^ 2 * (1 + t) -
        1 / 100 * (2 * t) ^ 3 := by
      calc rh * (1 + t) ^ 3 = 1741 / 500 * (1 + t) ^ 3 + 431 / 1000 * (s * (1 + t)) * (1 + t) ^ 2 +
            29 / 250 * (s * (1 + t)) ^ 2 * (1 + t) - 1 / 100 * (s * (1 + t)) ^ 3 := by
              rw [hrh]; ring
        _ = _ := by rw [hsc]
    have hEc : E * (1 + t) ^ 5 = 112 / 25 * ((1 + t) ^ 5 + 2 * t * (1 + t) ^ 4 +
        (2 * t) ^ 2 / 2 * (1 + t) ^ 3 + (2 * t) ^ 3 / 6 * (1 + t) ^ 2 +
        (2 * t) ^ 4 / 24 * (1 + t) + (2 * t) ^ 5 / 120) := by
      calc E * (1 + t) ^ 5 = 112 / 25 * ((1 + t) ^ 5 + s * (1 + t) * (1 + t) ^ 4 +
            (s * (1 + t)) ^ 2 / 2 * (1 + t) ^ 3 + (s * (1 + t)) ^ 3 / 6 * (1 + t) ^ 2 +
            (s * (1 + t)) ^ 4 / 24 * (1 + t) + (s * (1 + t)) ^ 5 / 120) := by
              rw [hE]; ring
        _ = _ := by rw [hsc]
    calc ((3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
          4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7)) * (1 + t) ^ 18
        = (3 * pl ^ 4 * (1 + t) ^ 4 + 2 * pl ^ 2 * (x * (1 + t)) ^ 2 * (1 + t) ^ 2 -
            (x * (1 + t)) ^ 4) * (E * (1 + t) ^ 5 *
            (7 * (E * (1 + t) ^ 5) + 3 * (1 + t) ^ 5)) * (1 + t) ^ 4 -
          4 * (rh * (1 + t) ^ 3 + x * (1 + t) * (1 + t) ^ 2) * (rh * (1 + t) ^ 3) ^ 3 *
            (x * (1 + t) * (7 * (E * (1 + t) ^ 5) + 3 * (1 + t) ^ 5) + 7 * (1 + t) ^ 6) := by ring
      _ = _ := by rw [hxc, hrhc, hEc]; rw [hpl]; ring
  rw [hid]; positivity
private lemma halfAngleNumer_c2_rad {x s t rh : ℝ} (ht_nn : 0 ≤ t) (ht1 : 0 < 1 + t)
    (hs_eq : s = 2 * t / (1 + t)) (hx_s : x = 3 / 2 + s)
    (hrh : rh = 1741 / 500 + 431 / 1000 * s + 29 / 250 * s ^ 2 - 1 / 100 * s ^ 3)
    (hrh_pos : 0 < rh) : radX x ≤ rh := by
  have h1 : 0 < rh ^ 2 - ((1571 / 500 : ℝ) ^ 2 + x ^ 2) :=
    pos_of_mul_pos_left (b := (1 + t) ^ 6) (by
      rw [show (rh ^ 2 - ((1571 / 500 : ℝ) ^ 2 + x ^ 2)) * (1 + t) ^ 6 =
        (27 / 12500 : ℝ) + (1991 / 125000 : ℝ) * t + (1079 / 50000 : ℝ) * t ^ 2 +
          (3329 / 15625 : ℝ) * t ^ 3 + (89243 / 125000 : ℝ) * t ^ 4 +
          (18353 / 25000 : ℝ) * t ^ 5 + (11591 / 50000 : ℝ) * t ^ 6 by
        rw [hrh, hx_s, hs_eq]; field_simp [ht1.ne']; ring]
      positivity) (pow_pos ht1 6).le
  have hpi2 : π ^ 2 ≤ (1571 / 500 : ℝ) ^ 2 :=
    (sq_le_sq₀ pi_pos.le (by norm_num)).mpr (by linarith [pi_lt_d4])
  exact (sq_le_sq₀ (radX_pos x).le hrh_pos.le).mp (by linarith [radX_sq x, h1, hpi2])
private lemma halfAngleNumer_pos_aux_c2 {x : ℝ} (hx3 : 3 / 2 ≤ x) (hx4 : x < 7 / 2) :
    0 < halfAngleNumer x := by
  have hpi_lo : (3141 / 1000 : ℝ) < π := by linarith [pi_gt_d4]
  have he_lo : (271828 / 100000 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  set r := radX x; have hr_pos : 0 < r := radX_pos x
  have hrsq : r ^ 2 = π ^ 2 + x ^ 2 := radX_sq x; have hcs := (halfAngleNumer_pos_decomp x).2
  have hsq_nn : 0 ≤ (r + x) * (logExpAux x - x - (π ^ 2 - x ^ 2) / (2 * (r + x))) ^ 2 :=
    mul_nonneg (radX_add_pos x).le (sq_nonneg _)
  set s : ℝ := x - 3 / 2; have hs0 : 0 ≤ s := by simp [s]; linarith
  have hs2 : s < 2 := by simp [s]; linarith
  set t : ℝ := s / (2 - s); have ht_nn : 0 ≤ t := div_nonneg hs0 (by linarith)
  have ht1 : 0 < 1 + t := by linarith
  have hs_eq : s = 2 * t / (1 + t) := by
    have hd : (2 : ℝ) - s ≠ 0 := by linarith
    rw [eq_div_iff ht1.ne']; simp only [t]; field_simp [hd]; ring
  have hx_s : x = 3 / 2 + s := by simp [s]
  set pl : ℝ := 3141 / 1000
  set rh : ℝ := 1741 / 500 + 431 / 1000 * s + 29 / 250 * s ^ 2 - 1 / 100 * s ^ 3
  have hrh_pos : 0 < rh := by
    have hs3 : s ^ 3 ≤ 4 * s := by
      nlinarith only [show 0 ≤ s by linarith, show s ≤ 2 by linarith, sq_nonneg s]
    simp only [rh]; linarith [sq_nonneg s]
  have hr_le : r ≤ rh := halfAngleNumer_c2_rad ht_nn ht1 hs_eq hx_s rfl hrh_pos
  have hnum_cs : 3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4 ≤
      3 * π ^ 4 + 2 * π ^ 2 * x ^ 2 - x ^ 4 := by
    have hp2 : pl ^ 2 ≤ π ^ 2 := (sq_le_sq₀ (by positivity) pi_pos.le).mpr hpi_lo.le
    have hp4 : pl ^ 4 ≤ π ^ 4 := by
      simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg pl) hp2 2
    linarith [mul_le_mul_of_nonneg_right hp2 (sq_nonneg x)]
  have hcs_pos : 0 < 3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4 := by
    have hx2 : x ^ 2 ≤ 49 / 4 := by nlinarith only [hx3, hx4]
    have hx4' : x ^ 4 ≤ 2401 / 16 :=
      ((by ring : x ^ 4 = (x ^ 2) ^ 2).trans_le (pow_le_pow_left₀ (sq_nonneg x) hx2 2)).trans_eq
        (by norm_num)
    have hpl : (2401 / 16 : ℝ) < 3 * pl ^ 4 := by simp only [pl]; norm_num
    have hpl2 : 0 ≤ 2 * pl ^ 2 * x ^ 2 := mul_nonneg (by simp only [pl]; norm_num) (sq_nonneg x)
    have hsub : 0 < 3 * pl ^ 4 - x ^ 4 := sub_pos.mpr (lt_of_le_of_lt hx4' hpl)
    exact (lt_of_lt_of_le hsub (le_add_of_nonneg_right hpl2)).trans_eq (by ring)
  have hcs_lb : (3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) / (4 * (rh + x)) ≤
      (3 * π ^ 4 + 2 * π ^ 2 * x ^ 2 - x ^ 4) / (4 * (r + x)) :=
    div_le_div₀ (by linarith) hnum_cs (by linarith [radX_add_pos x]) (by linarith)
  have he32 : (112 / 25 : ℝ) ≤ exp (3 / 2) := (sq_le_sq₀ (by norm_num) (exp_pos _).le).mp (by
    rw [← exp_nat_mul, show ((2 : ℕ) * (3 / 2 : ℝ)) = (3 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact (by norm_num : (112 / 25 : ℝ) ^ 2 ≤ (271828 / 100000 : ℝ) ^ 3).trans
      (pow_le_pow_left₀ (by norm_num) he_lo.le 3))
  set E : ℝ := (112 / 25) * (1 + s + s ^ 2 / 2 + s ^ 3 / 6 + s ^ 4 / 24 + s ^ 5 / 120)
  have hE_pos : 0 < E := by simp only [E]; positivity
  have hE_le : E ≤ exp x := by
    rw [hx_s, exp_add]; exact mul_le_mul he32 (exp_ge_deg5 hs0) (by positivity) (exp_pos _).le
  have hpoly :=
    halfAngleNumer_c2_poly (pl := pl) (rh := rh) (E := E) ht_nn ht1 hs_eq hx_s rfl rfl rfl
  clear_value E rh pl s t
  set w := exp (-x); have hw_pos : 0 < w := exp_pos (-x)
  have hw1 : w ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hw_le : w ≤ 1 / E := by
    rw [le_div_iff₀ hE_pos]
    have hwx : w * exp x = 1 := by
      change exp (-x) * exp x = 1; rw [← exp_add, neg_add_cancel, exp_zero]
    exact (mul_le_mul_of_nonneg_left hE_le hw_pos.le).trans_eq hwx
  have hlw : log (1 + w) ≤ 7 / (7 * E + 3) := by
    refine (log_one_add_le_seven_div hw_pos.le hw1).trans ?_
    rw [div_le_div_iff₀ (add_pos (by norm_num) (mul_pos (by norm_num) hw_pos))
      (add_pos (mul_pos (by norm_num) hE_pos) (by norm_num))]
    rw [le_div_iff₀ hE_pos] at hw_le; linarith
  clear hpi_lo he_lo hrsq hs0 hs2 ht_nn hs_eq hx_s hnum_cs he32 hE_le hw1
  have h7E : 0 < 7 * E + 3 := add_pos (mul_pos (by norm_num) hE_pos) (by norm_num)
  have hx0 : 0 ≤ x := le_trans (by norm_num) hx3
  have hrhs_ub : r ^ 3 * w * (x + log (1 + w)) ≤
      rh ^ 3 * (x * (7 * E + 3) + 7) / (E * (7 * E + 3)) := by
    have hxl : 0 ≤ x + log (1 + w) := add_nonneg hx0 (log_nonneg (le_add_of_nonneg_right hw_pos.le))
    have h1 : w * (x + log (1 + w)) ≤ (1 / E) * (x + 7 / (7 * E + 3)) :=
      mul_le_mul hw_le (add_le_add_right hlw x) hxl (one_div_nonneg.mpr hE_pos.le)
    have h2 : r ^ 3 * (w * (x + log (1 + w))) ≤ rh ^ 3 * ((1 / E) * (x + 7 / (7 * E + 3))) :=
      mul_le_mul (pow_le_pow_left₀ hr_pos.le hr_le 3) h1
        (mul_nonneg hw_pos.le hxl) (pow_nonneg hrh_pos.le 3)
    have hcl : rh ^ 3 * ((1 / E) * (x + 7 / (7 * E + 3))) =
        rh ^ 3 * (x * (7 * E + 3) + 7) / (E * (7 * E + 3)) := by
      rw [one_div, eq_div_iff (mul_pos hE_pos h7E).ne']
      calc rh ^ 3 * (E⁻¹ * (x + 7 / (7 * E + 3))) * (E * (7 * E + 3))
          = rh ^ 3 * (E⁻¹ * E) * (x * (7 * E + 3) + 7 / (7 * E + 3) * (7 * E + 3)) := by ring
        _ = rh ^ 3 * (x * (7 * E + 3) + 7) := by
            rw [inv_mul_cancel₀ hE_pos.ne', div_mul_cancel₀ _ h7E.ne', mul_one]
    exact ((by ring : r ^ 3 * w * (x + log (1 + w)) =
      r ^ 3 * (w * (x + log (1 + w)))).trans_le h2).trans_eq hcl
  have hraw : 0 < (3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) * (E * (7 * E + 3)) -
      4 * (rh + x) * rh ^ 3 * (x * (7 * E + 3) + 7) := pos_of_mul_pos_left hpoly (pow_pos ht1 18).le
  have hdiff : rh ^ 3 * (x * (7 * E + 3) + 7) / (E * (7 * E + 3)) <
      (3 * pl ^ 4 + 2 * pl ^ 2 * x ^ 2 - x ^ 4) / (4 * (rh + x)) := by
    rw [div_lt_div_iff₀ (mul_pos hE_pos h7E) (by linarith [hrh_pos, hx3])]; linarith [hraw]
  rw [hcs]
  change 0 < (3 * π ^ 4 + 2 * π ^ 2 * x ^ 2 - x ^ 4) / (4 * (r + x)) +
    (r + x) * (logExpAux x - x - (π ^ 2 - x ^ 2) / (2 * (r + x))) ^ 2 -
    r ^ 3 * w * (x + log (1 + w))
  linarith
private lemma halfAngleNumer_pos_aux_d {x : ℝ} (hx4 : 7 / 2 ≤ x) :
    0 < halfAngleNumer x := by
  have hpi_lo : (3141 / 1000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi_hi : π < (1571 / 500 : ℝ) := by linarith [pi_lt_d4]
  have he_lo : (271828 / 100000 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  set r := radX x; have hr_pos : 0 < r := radX_pos x
  have hrsq : r ^ 2 = π ^ 2 + x ^ 2 := radX_sq x; have hd1 := (halfAngleNumer_pos_decomp x).1
  set t : ℝ := x - 7 / 2; have ht_nn : 0 ≤ t := by simp [t]; linarith
  have hx_t : x = 7 / 2 + t := by simp [t]
  have hh_pos : 0 < logExpAux x - x := by
    unfold logExpAux; rw [log_one_add_exp_eq]
    have : (1 + exp (-x)) * (x + log (1 + exp (-x))) - x =
        x * exp (-x) + (1 + exp (-x)) * log (1 + exp (-x)) := by ring
    rw [this]
    exact add_pos (mul_pos (by linarith) (exp_pos _))
      (mul_pos (by positivity) (log_pos (by linarith [exp_pos (-x)])))
  have hpi2 : π ^ 2 ≤ 247 / 25 :=
    ((sq_le_sq₀ pi_pos.le (by norm_num)).mpr hpi_hi.le).trans (by norm_num)
  have hx2_gt : 0 < x ^ 2 - π ^ 2 := sub_pos.mpr (lt_of_le_of_lt hpi2
    ((by norm_num : (247 / 25 : ℝ) < (7 / 2) ^ 2).trans_le
      ((sq_le_sq₀ (by norm_num) (by linarith)).mpr hx4)))
  have hr_le : r ≤ x * (x ^ 2 + 7) / (x ^ 2 + 2) := by
    have hd_pos : 0 < x ^ 2 + 2 := by positivity
    rw [le_div_iff₀ hd_pos]
    refine (sq_le_sq₀ (mul_nonneg hr_pos.le hd_pos.le) (by positivity)).mp ?_
    rw [mul_pow, hrsq]
    have hpos : 0 ≤ (x * (x ^ 2 + 7)) ^ 2 - (247 / 25 + x ^ 2) * (x ^ 2 + 2) ^ 2 := by
      rw [show (x * (x ^ 2 + 7)) ^ 2 - (247 / 25 + x ^ 2) * (x ^ 2 + 2) ^ 2 =
        (18247 / 400 : ℝ) + (2947 / 50 : ℝ) * t + (143 / 10 : ℝ) * t ^ 2 +
          (42 / 25 : ℝ) * t ^ 3 + (3 / 25 : ℝ) * t ^ 4 by rw [hx_t]; ring]; positivity
    linarith [mul_le_mul_of_nonneg_right (add_le_add_right hpi2 (x ^ 2)) (sq_nonneg (x ^ 2 + 2))]
  have he72 : (33 : ℝ) ≤ exp (7 / 2) := (sq_le_sq₀ (by norm_num) (exp_pos _).le).mp (by
    rw [← exp_nat_mul, show ((2 : ℕ) * (7 / 2 : ℝ)) = (7 : ℕ) * (1 : ℝ) by norm_num, exp_nat_mul]
    exact (by norm_num : (33 : ℝ) ^ 2 ≤ (271828 / 100000 : ℝ) ^ 7).trans
      (pow_le_pow_left₀ (by norm_num) he_lo.le 7))
  set T : ℝ := 1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120
  have hT_pos : 0 < T := by simp only [T]; positivity
  have hexp_lb : 33 * T ≤ exp x := by
    rw [hx_t, exp_add]; exact mul_le_mul he72 (exp_ge_deg5 ht_nn) hT_pos.le (exp_pos _).le
  have hw_le : exp (-x) ≤ 1 / (33 * T) := by
    rw [le_div_iff₀ (by positivity)]
    calc exp (-x) * (33 * T) ≤ exp (-x) * exp x := mul_le_mul_of_nonneg_left hexp_lb (exp_pos _).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hlw : log (1 + exp (-x)) ≤ 1 / 33 := by
    have h1 : log (1 + exp (-x)) ≤ exp (-x) :=
      (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
    have h1T : (1 : ℝ) ≤ T := by
      simp only [T]
      linarith [show 0 ≤ t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120 by positivity]
    exact h1.trans (hw_le.trans (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith)))
  have hpi4 : (973 / 10 : ℝ) ≤ π ^ 4 :=
    le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) pi_gt_d4.le 4)
  set d : ℝ := x ^ 2 + 2; have hd_pos : 0 < d := by simp only [d]; positivity
  have hlb : (973 / 10 : ℝ) * d / (x * (2 * x ^ 2 + 9)) ≤ π ^ 4 / (r + x) := by
    have hrx : r + x ≤ x * (2 * x ^ 2 + 9) / d := by
      calc r + x ≤ x * (x ^ 2 + 7) / d + x := by linarith
        _ = x * (2 * x ^ 2 + 9) / d := by field_simp [hd_pos.ne']; ring
    rw [div_le_div_iff₀ (by positivity) (radX_add_pos x)]
    have hrx' := (le_div_iff₀ hd_pos).mp hrx
    calc (973 / 10 : ℝ) * d * (r + x) = (973 / 10 : ℝ) * ((r + x) * d) := by ring
      _ ≤ π ^ 4 * (x * (2 * x ^ 2 + 9)) := mul_le_mul hpi4 hrx' (by positivity) (by positivity)
  have hub : r ^ 3 * exp (-x) * (x + log (1 + exp (-x))) ≤
      (x * (x ^ 2 + 7)) ^ 3 * (x + 1 / 33) / (d ^ 3 * (33 * T)) := by
    have h1 : r ^ 3 ≤ (x * (x ^ 2 + 7)) ^ 3 / d ^ 3 := by
      rw [← div_pow]; exact pow_le_pow_left₀ hr_pos.le hr_le 3
    have h2 : exp (-x) * (x + log (1 + exp (-x))) ≤
        (1 / (33 * T)) * (x + 1 / 33) := mul_le_mul hw_le (by linarith)
        (add_nonneg (by linarith) (log_nonneg (by linarith [exp_pos (-x)])))
        (by positivity)
    calc r ^ 3 * exp (-x) * (x + log (1 + exp (-x)))
        = r ^ 3 * (exp (-x) * (x + log (1 + exp (-x)))) := by ring
      _ ≤ ((x * (x ^ 2 + 7)) ^ 3 / d ^ 3) * ((1 / (33 * T)) * (x + 1 / 33)) := mul_le_mul h1 h2
            (mul_nonneg (exp_pos _).le
              (add_nonneg (by linarith) (log_nonneg (by linarith [exp_pos (-x)]))))
            (by positivity)
      _ = (x * (x ^ 2 + 7)) ^ 3 * (x + 1 / 33) / (d ^ 3 * (33 * T)) := by
          field_simp [hd_pos.ne', hT_pos.ne']
  have hpoly : 0 < (33 * (973 / 10 : ℝ)) * d ^ 4 * T -
      (x * (x ^ 2 + 7)) ^ 3 * (x * (2 * x ^ 2 + 9)) * (x + 1 / 33) := by
    have hid : (33 * (973 / 10 : ℝ)) * d ^ 4 * T -
        (x * (x ^ 2 + 7)) ^ 3 * (x * (2 * x ^ 2 + 9)) * (x + 1 / 33) =
          (356543753951 / 61440 : ℝ) + (215043254657 / 10240 : ℝ) * t +
            (228317606629 / 5120 : ℝ) * t ^ 2 + (709870324121 / 11264 : ℝ) * t ^ 3 +
            (13948383526581 / 225280 : ℝ) * t ^ 4 + (49735338871253 / 1126400 : ℝ) * t ^ 5 +
            (2484899189087 / 105600 : ℝ) * t ^ 6 + (667678157447 / 70400 : ℝ) * t ^ 7 +
            (101478717613 / 35200 : ℝ) * t ^ 8 + (68712692293 / 105600 : ℝ) * t ^ 9 +
            (29081397 / 275 : ℝ) * t ^ 10 + (51517563 / 4400 : ℝ) * t ^ 11 +
            (10453567 / 13200 : ℝ) * t ^ 12 + (9903 / 400 : ℝ) * t ^ 13 := by
      dsimp only [d, T]; rw [hx_t]; clear * -; ring
    rw [hid]; positivity
  have hlt : (x * (x ^ 2 + 7)) ^ 3 * (x + 1 / 33) / (d ^ 3 * (33 * T)) <
      (973 / 10 : ℝ) * d / (x * (2 * x ^ 2 + 9)) := by
    have hxp : 0 < x * (2 * x ^ 2 + 9) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hxp]; linarith
  rw [hd1]
  have hdrop1 : 0 < (x ^ 2 - π ^ 2) * (logExpAux x - x) := mul_pos hx2_gt hh_pos
  have hdrop2 : 0 < (r + x) * (logExpAux x - x) ^ 2 :=
    mul_pos (radX_add_pos x) (sq_pos_of_pos hh_pos)
  linarith
private lemma halfAngleNumer_pos (x : ℝ) : 0 < halfAngleNumer x := by
  have hpi_lo : (3141 / 1000 : ℝ) < π := by linarith [pi_gt_d4]
  have hpi_hi : π < (1571 / 500 : ℝ) := by linarith [pi_lt_d4]
  have he_lo : (271828 / 100000 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
  set r := radX x; have hr_pos : 0 < r := radX_pos x
  have hrsq : r ^ 2 = π ^ 2 + x ^ 2 := radX_sq x
  rcases le_or_gt x (-15 / 8) with hx1 | hx1
  · unfold halfAngleNumer
    have hr_lt : r + 2 * x < 0 := by
      have h2x : 0 < -2 * x := by linarith
      have hsq : r ^ 2 < (-2 * x) ^ 2 := by rw [hrsq]; nlinarith [pi_pos]
      have habs : r < -2 * x := by nlinarith
      linarith
    have ht1 : 0 < (r + x) * logExpAux x ^ 2 :=
      mul_pos (radX_add_pos x) (sq_pos_of_pos (logExpAux_pos x))
    have ht2 : 0 < -(r * (r + 2 * x) * logExpAux x) := by
      have : r * (r + 2 * x) * logExpAux x < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr_pos hr_lt) (logExpAux_pos x)
      linarith
    have ht3 : 0 < r ^ 3 * logExpAuxDeriv x := mul_pos (pow_pos hr_pos 3) (logExpAuxDeriv_pos x)
    linarith
  rcases lt_or_ge x 0 with hx2 | hx2
  · exact halfAngleNumer_pos_aux_neg hx1 hx2
  rcases lt_or_ge x (3 / 2) with hx3 | hx3
  · exact halfAngleNumer_pos_aux_c1 hx2 hx3
  rcases lt_or_ge x (7 / 2) with hx4 | hx4
  · exact halfAngleNumer_pos_aux_c2 hx3 hx4
  · exact halfAngleNumer_pos_aux_d hx4
private noncomputable def angleSlopeX (x : ℝ) : ℝ :=
  ((π ^ 2 + x ^ 2) / logExpAux x - x) / π
private noncomputable def halfAngleProd (x : ℝ) : ℝ :=
  (radX x + x) / π ^ 2 * ((π ^ 2 + x ^ 2) / logExpAux x - x)
private lemma hasDerivAt_halfAngleProd (x : ℝ) :
    HasDerivAt halfAngleProd
      (-((radX x + x) * halfAngleNumer x) / (π ^ 2 * radX x * logExpAux x ^ 2)) x := by
  unfold halfAngleProd halfAngleNumer; set r := radX x; set g := logExpAux x
  have hr : 0 < r := radX_pos x; have hg : 0 < g := logExpAux_pos x
  have hpi : 0 < π := pi_pos; have hrsq : r ^ 2 = π ^ 2 + x ^ 2 := radX_sq x
  have hd1 : HasDerivAt (fun t : ℝ => (radX t + t) / π ^ 2)
      ((x / r + 1) / π ^ 2) x := ((hasDerivAt_radX x).add (hasDerivAt_id' x)).div_const (π ^ 2)
  have hd_num : HasDerivAt (fun t : ℝ => π ^ 2 + t ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).const_add (π ^ 2)
  have hd2 : HasDerivAt (fun t : ℝ => (π ^ 2 + t ^ 2) / logExpAux t - t)
      ((2 * x * g - (π ^ 2 + x ^ 2) * logExpAuxDeriv x) / g ^ 2 - 1) x :=
    (hd_num.fun_div (hasDerivAt_logExpAux x) hg.ne').sub (hasDerivAt_id' x)
  refine (hd1.fun_mul hd2).congr_deriv ?_
  change (x / r + 1) / π ^ 2 * ((π ^ 2 + x ^ 2) / g - x) +
      (r + x) / π ^ 2 * ((2 * x * g - (π ^ 2 + x ^ 2) * logExpAuxDeriv x) / g ^ 2 - 1) =
    -((r + x) * ((r + x) * g ^ 2 - r * (r + 2 * x) * g + r ^ 3 * logExpAuxDeriv x)) /
      (π ^ 2 * r * g ^ 2)
  rw [← hrsq]; field_simp [hr.ne', hg.ne', hpi.ne']; ring
private lemma halfAngleProd_strictAnti : StrictAnti halfAngleProd :=
  strictAnti_of_hasDerivAt_neg' hasDerivAt_halfAngleProd fun x => by
    rw [neg_div, neg_lt_zero]
    exact div_pos (mul_pos (radX_add_pos x) (halfAngleNumer_pos x))
      (mul_pos (mul_pos (sq_pos_of_pos pi_pos) (radX_pos x)) (sq_pos_of_pos (logExpAux_pos x)))
private lemma tendsto_x_mul_exp_neg :
    Tendsto (fun x : ℝ => x * exp (-x)) atTop (𝓝 0) := by
  have h := tendsto_pow_mul_exp_neg_atTop_nhds_zero 1; simpa using h
private lemma tendsto_x_mul_logExpAux_sub :
    Tendsto (fun x : ℝ => x * (logExpAux x - x)) atTop (𝓝 0) := by
  have hsq : Tendsto (fun x : ℝ => x ^ 2 * exp (-x)) atTop (𝓝 0) :=
    tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hx1 : Tendsto (fun x : ℝ => 2 * (x * exp (-x))) atTop (𝓝 0) := by
    simpa using tendsto_x_mul_exp_neg.const_mul 2
  refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
    (by simpa using hsq.add hx1)
  have hh : logExpAux x - x = x * exp (-x) + (1 + exp (-x)) * log (1 + exp (-x)) := by
    unfold logExpAux; rw [log_one_add_exp_eq]; ring
  rw [hh]
  have hw0 : 0 < exp (-x) := exp_pos (-x)
  have hw1 : exp (-x) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have hlog : log (1 + exp (-x)) ≤ exp (-x) :=
    (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
  have hnn : 0 ≤ x * (x * exp (-x) + (1 + exp (-x)) * log (1 + exp (-x))) :=
    mul_nonneg (by linarith) (add_nonneg (by positivity)
      (mul_nonneg (by positivity) (log_nonneg (by linarith))))
  rw [norm_of_nonneg hnn]
  have h1 : (1 + exp (-x)) * log (1 + exp (-x)) ≤ 2 * exp (-x) := by nlinarith
  nlinarith
private lemma tendsto_radX_div_atTop :
    Tendsto (fun x : ℝ => radX x / x) atTop (𝓝 1) := by
  have h : Tendsto (fun x : ℝ => sqrt ((π / x) ^ 2 + 1)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => π / x) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
    have hs := ((h0.pow 2).add (tendsto_const_nhds (x := (1 : ℝ)))).sqrt
    have h1 : sqrt ((0 : ℝ) ^ 2 + 1) = 1 := by norm_num
    rwa [h1] at hs
  refine h.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
  dsimp [radX]
  rw [show √(π ^ 2 + x ^ 2) / x = √((π ^ 2 + x ^ 2) / x ^ 2) by
    rw [sqrt_div (by positivity), sqrt_sq hx.le]]
  congr 1; field_simp [hx.ne']
private lemma tendsto_logExpAux_div_atTop :
    Tendsto (fun x : ℝ => logExpAux x / x) atTop (𝓝 1) := by
  have h0 : Tendsto (fun x : ℝ => (logExpAux x - x) / x) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
      tendsto_x_mul_logExpAux_sub
    have hpos : 0 < logExpAux x - x := by
      unfold logExpAux; rw [log_one_add_exp_eq]
      have : (1 + exp (-x)) * (x + log (1 + exp (-x))) - x =
          x * exp (-x) + (1 + exp (-x)) * log (1 + exp (-x)) := by ring
      rw [this]
      exact add_pos (by positivity) (mul_pos (by positivity) (log_pos (by linarith [exp_pos (-x)])))
    rw [norm_of_nonneg (div_nonneg hpos.le (by linarith)),
      div_le_iff₀ (by linarith : (0 : ℝ) < x)]
    have h1 : 1 ≤ x ^ 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 hpos.le]
  have h1 : Tendsto (fun x : ℝ => 1 + (logExpAux x - x) / x) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add h0
  rw [add_zero] at h1
  refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
  field_simp [hx.ne']; ring
private lemma tendsto_halfAngleProd_atTop :
    Tendsto halfAngleProd atTop (𝓝 2) := by
  have h1 : Tendsto (fun x : ℝ => radX x / x + 1) atTop (𝓝 (1 + 1)) :=
    tendsto_radX_div_atTop.add tendsto_const_nhds
  have h2 : Tendsto (fun x : ℝ => (π ^ 2 - x * (logExpAux x - x)) / π ^ 2)
      atTop (𝓝 ((π ^ 2 - 0) / π ^ 2)) :=
    (tendsto_const_nhds.sub tendsto_x_mul_logExpAux_sub).div_const _
  have h3 : Tendsto (fun x : ℝ => (logExpAux x / x)⁻¹) atTop (𝓝 1⁻¹) :=
    tendsto_logExpAux_div_atTop.inv₀ one_ne_zero
  have hprod := (h1.mul h2).mul h3
  have hlim : (1 + 1) * ((π ^ 2 - 0) / π ^ 2) * (1 : ℝ)⁻¹ = 2 := by field_simp [pi_ne_zero]; ring
  rw [hlim] at hprod
  refine hprod.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
  unfold halfAngleProd
  have hg : 0 < logExpAux x := logExpAux_pos x
  field_simp [hx.ne', hg.ne', pi_ne_zero]; ring
private lemma two_lt_halfAngleProd (x : ℝ) : 2 < halfAngleProd x := by
  by_contra hle
  have hlt : halfAngleProd (x + 1) < 2 :=
    lt_of_lt_of_le (halfAngleProd_strictAnti (lt_add_one x)) (le_of_not_gt hle)
  have hev : ∀ᶠ y : ℝ in atTop, halfAngleProd y ≤ halfAngleProd (x + 1) :=
    (eventually_ge_atTop (x + 1)).mono fun y hy => halfAngleProd_strictAnti.antitone hy
  have hlim : 2 ≤ halfAngleProd (x + 1) := le_of_tendsto tendsto_halfAngleProd_atTop hev; linarith
private lemma halfAngleProd_eq_mul (x : ℝ) :
    halfAngleProd x = (radX x + x) / π * angleSlopeX x := by
  unfold halfAngleProd angleSlopeX; field_simp [pi_ne_zero]
private lemma angleSlopeX_pos (x : ℝ) : 0 < angleSlopeX x := by
  have h2 : 0 < halfAngleProd x := lt_trans zero_lt_two (two_lt_halfAngleProd x)
  rw [halfAngleProd_eq_mul] at h2
  exact pos_of_mul_pos_right h2 (div_nonneg (radX_add_pos x).le pi_pos.le)
private lemma sin_cos_thetaX (x : ℝ) :
    sin (thetaX x) = π / radX x ∧ cos (thetaX x) = -x / radX x ∧
      tan (thetaX x / 2) = (radX x + x) / π := by
  have hpi := pi_pos
  have hsq : sqrt (1 + (x / π) ^ 2) = radX x / π := by
    unfold radX
    rw [show √(π ^ 2 + x ^ 2) / π = √((π ^ 2 + x ^ 2) / π ^ 2) by
      rw [sqrt_div (by positivity), sqrt_sq hpi.le]]
    congr 1; field_simp [hpi.ne']
  have hs : sin (thetaX x) = π / radX x := by
    unfold thetaX; rw [sin_half_pi_add, cos_arctan, hsq, one_div, inv_div]
  have hc : cos (thetaX x) = -x / radX x := by
    unfold thetaX; rw [cos_half_pi_add, sin_arctan, hsq]; field_simp [hpi.ne', (radX_pos x).ne']
  refine ⟨hs, hc, ?_⟩
  set h := thetaX x / 2
  have hh : h ∈ Ioo 0 (π / 2) := by
    obtain ⟨h1, h2⟩ := thetaX_mem_Ioo x; exact ⟨by simp [h]; linarith, by simp [h]; linarith⟩
  have h2h : thetaX x = 2 * h := by simp [h]; ring
  have hsh : 0 < sin h := sin_pos_of_pos_of_lt_pi hh.1 (by linarith [hh.2])
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [hh.1], hh.2⟩
  have hid : tan h = (1 - cos (2 * h)) / sin (2 * h) := by
    rw [tan_eq_sin_div_cos, sin_two_mul, cos_two_mul']
    have hcs : 1 - (cos h ^ 2 - sin h ^ 2) = 2 * sin h ^ 2 := by linarith [sin_sq_add_cos_sq h]
    rw [hcs]; field_simp [hsh.ne', hch.ne']
  rw [hid, ← h2h, hs, hc]; field_simp [hpi.ne', (radX_pos x).ne']; ring
private noncomputable def logRatioX (α x : ℝ) : ℝ :=
  log (sin (α * thetaX x) / sin (π * α)) / α + log (radX x) - log (log (1 + exp x))
private lemma sin_alpha_thetaX_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    0 < sin (α * thetaX x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos hα0 (thetaX_mem_Ioo x).1)
    (by simpa only [one_mul] using
      mul_lt_mul'' hα1 (thetaX_mem_Ioo x).2 hα0.le (thetaX_mem_Ioo x).1.le)
private lemma logRatioX_spectral {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    upperSpectralKernel α u =
      lowerSpectralKernel α u * exp (α * logRatioX α (2 * log (sinh u))) := by
  set x := 2 * log (sinh u); have hsh : 0 < sinh u := sinh_pos_of_pos hu
  have hch : 0 < cosh u := cosh_pos u
  have hlc : 0 < 2 * log (cosh u) := mul_pos zero_lt_two (log_cosh_pos hu)
  have hrad : radX x = spectralRadius u := by
    unfold radX spectralRadius; congr 1; simp only [x]; ring
  have hth : thetaX x = spectralAngle u := by unfold thetaX spectralAngle; rfl
  have hlexp : log (1 + exp x) = 2 * log (cosh u) := by
    have hex : 1 + exp x = cosh u ^ 2 := by
      have : exp x = sinh u ^ 2 := by
        simp only [x]
        rw [show 2 * log (sinh u) = log (sinh u ^ 2) by
          rw [log_pow]; push_cast; rfl, exp_log (sq_pos_of_pos hsh)]
      rw [this]; linarith [cosh_sq_sub_sinh_sq u]
    rw [hex, log_pow]; push_cast; rfl
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  have hst : 0 < sin (α * thetaX x) := sin_alpha_thetaX_pos hα0 hα1 x
  have hmul : α * logRatioX α x = log (sin (α * thetaX x) / sin (π * α)) +
        α * log (radX x) - α * log (2 * log (cosh u)) := by
    unfold logRatioX; rw [hlexp]; field_simp [hα0.ne']
  rw [hmul, sub_eq_add_neg, exp_add, exp_add, exp_log (div_pos hst hsp), hrad, hth]
  have hr1 : exp (α * log (spectralRadius u)) = spectralRadius u ^ α := by
    rw [rpow_def_of_pos (spectralRadius_pos u), mul_comm]
  have hr2 : exp (-(α * log (2 * log (cosh u)))) = ((2 * log (cosh u)) ^ α)⁻¹ := by
    rw [exp_neg, rpow_def_of_pos hlc, mul_comm]
  rw [hr1, hr2]; unfold upperSpectralKernel lowerSpectralKernel
  have hlp : 0 < (2 * log (cosh u)) ^ α := rpow_pos_of_pos hlc α
  have hsp' : sin (α * π) ≠ 0 := by rw [mul_comm]; exact hsp.ne'
  field_simp [hsp.ne', hsp', hlp.ne']
private lemma hasDerivAt_logRatioX {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (x : ℝ) :
    HasDerivAt (logRatioX α)
      (π / (π ^ 2 + x ^ 2) * (cos (α * thetaX x) / sin (α * thetaX x) - angleSlopeX x)) x := by
  unfold logRatioX angleSlopeX
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  have hst : 0 < sin (α * thetaX x) := sin_alpha_thetaX_pos hα0 hα1 x
  have hth' := hasDerivAt_thetaX x
  have hd1 : HasDerivAt (fun t : ℝ => log (sin (α * thetaX t) / sin (π * α)) / α)
      (π / (π ^ 2 + x ^ 2) * (cos (α * thetaX x) / sin (α * thetaX x))) x := by
    have hs : HasDerivAt (fun t : ℝ => sin (α * thetaX t) / sin (π * α))
        (cos (α * thetaX x) * (α * (π / (π ^ 2 + x ^ 2))) /
          sin (π * α)) x := ((hth'.const_mul α).sin).div_const _
    exact ((hs.log (div_pos hst hsp).ne').div_const α).congr_deriv
      (by have hsp' : sin (α * π) ≠ 0 := by rw [mul_comm]; exact hsp.ne'
          field_simp [hsp.ne', hsp', hst.ne', hα0.ne'])
  have hd2 : HasDerivAt (fun t : ℝ => log (radX t)) (x / (π ^ 2 + x ^ 2)) x := by
    exact ((hasDerivAt_radX x).log (radX_pos x).ne').congr_deriv (by rw [div_div, ← sq, radX_sq])
  have hd3 : HasDerivAt (fun t : ℝ => log (log (1 + exp t))) (1 / logExpAux x) x := by
    have hp : 0 < 1 + exp x := by linarith [exp_pos x]
    have hl : 0 < log (1 + exp x) := log_pos (by linarith [exp_pos x])
    have hlog : HasDerivAt (fun t : ℝ => log (1 + exp t)) (exp x / (1 + exp x)) x := by
      simpa using ((hasDerivAt_exp x).const_add 1).log hp.ne'
    refine (hlog.log hl.ne').congr_deriv ?_
    unfold logExpAux
    have hm : exp (-x) * exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
    have he : 0 < exp x := exp_pos x
    have h1 : 1 + exp (-x) = (1 + exp x) / exp x := by field_simp [he.ne']; linarith
    rw [h1]; field_simp [he.ne', hp.ne', hl.ne']
  exact ((hd1.add hd2).sub hd3).congr_deriv (by
    have hden : 0 < π ^ 2 + x ^ 2 := by positivity
    have hg : 0 < logExpAux x := logExpAux_pos x
    field_simp [pi_ne_zero, hden.ne', hg.ne', hst.ne']; ring)
private lemma tendsto_thetaX_atTop : Tendsto thetaX atTop (𝓝 π) := by
  unfold thetaX
  have h1 : Tendsto (fun x : ℝ => x / π) atTop atTop := tendsto_id.atTop_div_const pi_pos
  have h2 : Tendsto (fun x : ℝ => π / 2 + arctan (x / π)) atTop (𝓝 (π / 2 + π / 2)) :=
    tendsto_const_nhds.add (tendsto_nhds_of_tendsto_nhdsWithin (tendsto_arctan_atTop.comp h1))
  simpa [add_halves] using h2
private lemma tendsto_logRatioX_atTop {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (logRatioX α) atTop (𝓝 0) := by
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  have ht1 : Tendsto (fun x : ℝ => log (sin (α * thetaX x) / sin (π * α)) / α)
      atTop (𝓝 0) := by
    have hs : Tendsto (fun x : ℝ => sin (α * thetaX x) / sin (π * α))
        atTop (𝓝 (sin (α * π) / sin (π * α))) := ((continuous_sin.tendsto _).comp
        (tendsto_const_nhds.mul tendsto_thetaX_atTop)).div_const _
    rw [mul_comm α π, div_self hsp.ne'] at hs; simpa using (hs.log one_ne_zero).div_const α
  have hlog_div : Tendsto (fun x : ℝ => log (1 + exp x) / x) atTop (𝓝 1) := by
    have h0 : Tendsto (fun x : ℝ => log (1 + exp (-x)) / x) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => ?_)
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      have hl0 : 0 < log (1 + exp (-x)) := log_pos (by linarith [exp_pos (-x)])
      have hl1 : log (1 + exp (-x)) ≤ 1 :=
        ((log_le_sub_one_of_pos (by positivity)).trans (by linarith)).trans
          (exp_le_one_iff.mpr (by linarith))
      rw [norm_of_nonneg (div_nonneg hl0.le (by linarith))]
      exact div_le_div_of_nonneg_right hl1 (by linarith)
    have h1 := (tendsto_const_nhds (x := (1 : ℝ))).add h0; rw [add_zero] at h1
    refine h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
    dsimp; rw [log_one_add_exp_eq]; field_simp [hx.ne']; ring
  have ht2 : Tendsto (fun x : ℝ => log (radX x) - log (log (1 + exp x))) atTop (𝓝 0) := by
    have hq : Tendsto (fun x : ℝ => (radX x / x) / (log (1 + exp x) / x))
        atTop (𝓝 (1 / 1)) := tendsto_radX_div_atTop.div hlog_div one_ne_zero
    rw [div_one] at hq
    have hl := hq.log one_ne_zero; rw [log_one] at hl
    refine hl.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun x hx => ?_)
    have hlp : 0 < log (1 + exp x) := log_pos (by linarith [exp_pos x])
    rw [div_div_div_cancel_right₀ hx.ne', log_div (radX_pos x).ne' hlp.ne']
  have h := ht1.add ht2; rw [add_zero] at h; exact h.congr fun _ => by unfold logRatioX; ring

/-- For every `1 / 2 ≤ α < 1`, the even-mode spectral difference `evenSpectralDiff α u`
is strictly positive for all `u > 0`, its Laplace transform `evenSpectralLaplace α lam`
is strictly positive for all `lam > 0`, and every even moment `M_{2n}(α)` (`n ≥ 1`) is
strictly negative. -/
theorem evenSpectralDiff_pos_of_half_le {α : ℝ} (hα_half : 1 / 2 ≤ α) (hα1 : α < 1) :
    (∀ u : ℝ, 0 < u → 0 < evenSpectralDiff α u) ∧
      (∀ lam : ℝ, 0 < lam → 0 < evenSpectralLaplace α lam) ∧
      (∀ n : ℕ, 1 ≤ n → gammaMoment α (2 * n) < 0) := by
  have hα0 : 0 < α := by linarith
  have hanti : StrictAnti (logRatioX α) := by
    refine strictAnti_of_hasDerivAt_neg' (hasDerivAt_logRatioX hα0 hα1) fun x => ?_
    refine mul_neg_of_pos_of_neg (div_pos pi_pos (by positivity)) (sub_neg.mpr ?_)
    set θ := thetaX x; have ⟨hθ1, hθ2⟩ : 0 < θ ∧ θ < π := thetaX_mem_Ioo x
    have hsh : 0 < sin (θ / 2) := sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hch : 0 < cos (θ / 2) := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hsa : 0 < sin (α * θ) := sin_alpha_thetaX_pos hα0 hα1 x
    have hcot_le : cos (α * θ) / sin (α * θ) ≤ cos (θ / 2) / sin (θ / 2) := by
      rw [div_le_div_iff₀ hsa hsh]
      have hsub : sin (α * θ) * cos (θ / 2) - cos (α * θ) * sin (θ / 2) =
          sin (α * θ - θ / 2) := (sin_sub _ _).symm
      have hnn : 0 ≤ sin (α * θ - θ / 2) :=
        sin_nonneg_of_nonneg_of_le_pi (by nlinarith) (by nlinarith)
      linarith
    have hcot_eq : cos (θ / 2) / sin (θ / 2) = angleSlopeX x / halfAngleProd x := by
      have htan : (tan (θ / 2))⁻¹ = cos (θ / 2) / sin (θ / 2) := by rw [tan_eq_sin_div_cos, inv_div]
      rw [← htan, (sin_cos_thetaX x).2.2, inv_div, halfAngleProd_eq_mul]
      field_simp [(radX_add_pos x).ne', pi_ne_zero, (angleSlopeX_pos x).ne']
    have hlt : angleSlopeX x / halfAngleProd x < angleSlopeX x :=
      div_lt_self (angleSlopeX_pos x) (lt_trans one_lt_two (two_lt_halfAngleProd x))
    linarith
  have hlr_pos : ∀ x : ℝ, 0 < logRatioX α x := fun x => by
    by_contra hle
    have hlt : logRatioX α (x + 1) < 0 := lt_of_lt_of_le (hanti (lt_add_one x)) (le_of_not_gt hle)
    have hlim : 0 ≤ logRatioX α (x + 1) := le_of_tendsto (tendsto_logRatioX_atTop hα0 hα1)
        ((eventually_ge_atTop (x + 1)).mono fun y hy => hanti.antitone hy)
    linarith
  have hD : ∀ u : ℝ, 0 < u → 0 < evenSpectralDiff α u := fun u hu => by
    unfold evenSpectralDiff; rw [logRatioX_spectral hα0 hα1 hu, sub_pos]
    exact lt_mul_of_one_lt_right (lowerSpectralKernel_pos hα0 hα1 hu)
      (one_lt_exp_iff.mpr (mul_pos hα0 (hlr_pos _)))
  have hJ : ∀ lam : ℝ, 0 < lam → 0 < evenSpectralLaplace α lam := fun lam hlam => by
    unfold evenSpectralLaplace
    obtain ⟨hiu, hil⟩ := integrableOn_exp_mul_spectralKernels hα0 hα1 hlam
    have hint : IntegrableOn (fun u : ℝ => exp (-(lam * u)) * evenSpectralDiff α u) (Ioi 0) :=
      (hiu.sub hil).congr_fun (fun _ _ => (mul_sub _ _ _).symm) measurableSet_Ioi
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) =>
        mul_nonneg (exp_pos _).le (hD u hu).le) hint]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support
        (fun u : ℝ => exp (-(lam * u)) * evenSpectralDiff α u) ∩ Ioi 0 := fun u hu =>
      ⟨(mul_pos (exp_pos _) (hD u hu.1)).ne', hu.1⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)
  refine ⟨hD, hJ, fun n hn => ?_⟩
  obtain ⟨_, _, hrep⟩ := spectral_laplace_representation hα0 hα1 (k := 2 * n) (by omega)
  have hev : (-1 : ℝ) ^ (2 * n) = 1 := Even.neg_one_pow ⟨n, by ring⟩
  have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := Odd.neg_one_pow ⟨n - 1, by omega⟩
  rw [hev, one_mul, hodd] at hrep
  have hcongr : ∫ u in Ioi (0 : ℝ), exp (-(2 * ((2 * n : ℕ) : ℝ) * u)) *
        (upperSpectralKernel α u + -1 * lowerSpectralKernel α u) =
      evenSpectralLaplace α (4 * (n : ℝ)) := by
    unfold evenSpectralLaplace evenSpectralDiff
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    push_cast; ring_nf
  rw [hcongr] at hrep
  have hpref : 0 < 2 ^ (1 - α) * Gamma (1 - α) / (π * α) :=
    div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _) (Gamma_pos_of_pos (by linarith)))
      (mul_pos pi_pos hα0)
  have hJn : 0 < evenSpectralLaplace α (4 * (n : ℝ)) := hJ _ (by positivity)
  rw [hrep, neg_mul, neg_lt_zero]; exact mul_pos hpref hJn
private lemma self_div_sin_strictMono :
    StrictMonoOn (fun s : ℝ => s / sin s) (Ioo 0 π) := by
  have hnum_pos : ∀ s ∈ Ioo (0 : ℝ) π, 0 < sin s - s * cos s := by
    intro s hs
    rcases lt_or_ge s (π / 2) with hlt | hge
    · have hd : ∀ t ∈ Icc (0 : ℝ) s,
          HasDerivAt (fun y : ℝ => sin y - y * cos y) (t * sin t) t := by
        intro t _
        exact ((hasDerivAt_sin t).sub
          ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).congr_deriv (by ring)
      have hsm : StrictMonoOn (fun y : ℝ => sin y - y * cos y) (Icc 0 s) :=
        strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 s)
          (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
          (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht => by
            have ht' : t ∈ Ioo 0 s := by rwa [interior_Icc] at ht
            exact mul_pos ht'.1 (sin_pos_of_pos_of_lt_pi ht'.1 (lt_trans ht'.2 hs.2)))
      have hv := hsm ⟨le_rfl, hs.1.le⟩ ⟨hs.1.le, le_rfl⟩ hs.1; simpa using hv
    · have hs_pos : 0 < sin s := sin_pos_of_pos_of_lt_pi hs.1 hs.2
      have hc_np : cos s ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hge (by linarith [hs.2])
      have : s * cos s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.1.le hc_np; linarith
  have hd : ∀ s ∈ Ioo (0 : ℝ) π, HasDerivAt (fun y : ℝ => y / sin y)
        ((sin s - s * cos s) / sin s ^ 2) s := fun s hs => by
    exact ((hasDerivAt_id' s).div (hasDerivAt_sin s)
      (sin_pos_of_pos_of_lt_pi hs.1 hs.2).ne').congr_deriv (by ring)
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 π)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (by simpa using hs)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Ioo (0 : ℝ) π := by simpa using hs
      exact div_pos (hnum_pos s hs') (sq_pos_of_pos (sin_pos_of_pos_of_lt_pi hs'.1 hs'.2)))
private noncomputable def prodSlope (α x : ℝ) : ℝ :=
  tan (α * thetaX x) * angleSlopeX x
private lemma prodSlope_strictAnti {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / 2) :
    StrictAnti (prodSlope α) := by
  have hpos : ∀ x : ℝ, 0 < prodSlope α x := fun x => by
    unfold prodSlope
    have hθ := thetaX_mem_Ioo x
    exact mul_pos (tan_pos_of_pos_of_lt_pi_div_two (mul_pos hα0 hθ.1)
      (by nlinarith only [hα0, hαh, hθ.1, hθ.2, pi_pos])) (angleSlopeX_pos x)
  have heq : ∀ x : ℝ, log (prodSlope α x) = log (halfAngleProd x) + log (tan (α * thetaX x)) -
        log (tan (thetaX x / 2)) := fun x => by
    have hθ := thetaX_mem_Ioo x
    have hta : 0 < tan (α * thetaX x) := tan_pos_of_pos_of_lt_pi_div_two (mul_pos hα0 hθ.1)
        (by nlinarith only [hα0, hαh, hθ.1, hθ.2, pi_pos])
    have hth : 0 < tan (thetaX x / 2) :=
      tan_pos_of_pos_of_lt_pi_div_two (by linarith [hθ.1]) (by linarith [hθ.2])
    have hw : 0 < halfAngleProd x := lt_trans zero_lt_two (two_lt_halfAngleProd x)
    have hmul : prodSlope α x = halfAngleProd x * tan (α * thetaX x) / tan (thetaX x / 2) := by
      unfold prodSlope; rw [halfAngleProd_eq_mul, (sin_cos_thetaX x).2.2]
      field_simp [hth.ne', (radX_add_pos x).ne', pi_ne_zero]
    rw [hmul, log_div (mul_pos hw hta).ne' hth.ne', log_mul hw.ne' hta.ne']
  have hlog_tan : ∀ (c x : ℝ), 0 < c * thetaX x → c * thetaX x < π / 2 →
      HasDerivAt (fun t : ℝ => log (tan (c * thetaX t)))
        (π / (π ^ 2 + x ^ 2) * (2 * c / sin (2 * c * thetaX x))) x := by
    intro c x hc0 hc1; set y := c * thetaX x
    have hsy : 0 < sin y := sin_pos_of_pos_of_lt_pi hc0 (by linarith)
    have hcy : 0 < cos y := cos_pos_of_mem_Ioo ⟨by linarith, hc1⟩
    have hty : 0 < tan y := by rw [tan_eq_sin_div_cos]; exact div_pos hsy hcy
    have hdt : HasDerivAt (fun t : ℝ => tan (c * thetaX t))
        ((1 / cos y ^ 2) * (c * (π / (π ^ 2 + x ^ 2)))) x := by
      change HasDerivAt (tan ∘ fun t : ℝ => c * thetaX t) _ x
      exact (HasDerivAt.comp x (hasDerivAt_tan hcy.ne')
        ((hasDerivAt_thetaX x).const_mul c)).congr_deriv (by rw [one_div])
    exact (hdt.log hty.ne').congr_deriv (by
      have hs2 : sin (2 * c * thetaX x) = 2 * sin y * cos y := by
        rw [show 2 * c * thetaX x = 2 * y by simp [y]; ring, sin_two_mul]
      rw [hs2, tan_eq_sin_div_cos]; dsimp only [y]; field_simp [hsy.ne', hcy.ne'])
  have hlog_anti : StrictAnti (fun x : ℝ => log (prodSlope α x)) := by
    have hd : ∀ x : ℝ, HasDerivAt (fun t : ℝ => log (prodSlope α t))
        ((-(radX x + x) * halfAngleNumer x /
            (π ^ 2 * radX x * logExpAux x ^ 2)) / halfAngleProd x +
          π / (π ^ 2 + x ^ 2) * (2 * α / sin (2 * α * thetaX x) - 1 / sin (thetaX x))) x := by
      intro x
      have hθ := thetaX_mem_Ioo x
      have hw : 0 < halfAngleProd x := lt_trans zero_lt_two (two_lt_halfAngleProd x)
      have hd1 := (hasDerivAt_halfAngleProd x).log hw.ne'
      have hd2 := hlog_tan α x (mul_pos hα0 hθ.1) (by nlinarith only [hα0, hαh, hθ.2, pi_pos])
      have hd3 := hlog_tan (1 / 2) x (by linarith [hθ.1]) (by linarith [hθ.2])
      have hcomb := (hd1.add hd2).sub hd3
      rw [show (fun t : ℝ => log (prodSlope α t)) = _ from funext heq]; clear hcomb
      have h3eq : HasDerivAt (fun t : ℝ => log (tan (thetaX t / 2)))
          (π / (π ^ 2 + x ^ 2) * (1 / sin (thetaX x))) x := by
        have hfn : (fun t : ℝ => log (tan (1 / 2 * thetaX t))) =
            (fun t : ℝ => log (tan (thetaX t / 2))) := by ext t; congr 2; ring
        rw [hfn] at hd3
        exact hd3.congr_deriv (by
          rw [show (2 : ℝ) * (1 / 2) * thetaX x = thetaX x by ring,
            show (2 : ℝ) * (1 / 2) = 1 by norm_num])
      exact ((hd1.add hd2).sub h3eq).congr_deriv (by ring)
    refine strictAnti_of_hasDerivAt_neg' hd fun x => ?_
    have ht1 : (-(radX x + x) * halfAngleNumer x /
        (π ^ 2 * radX x * logExpAux x ^ 2)) / halfAngleProd x < 0 := by
      rw [neg_mul, neg_div, neg_div, neg_lt_zero]
      have hden : 0 < π ^ 2 * radX x * logExpAux x ^ 2 :=
        mul_pos (mul_pos (sq_pos_of_pos pi_pos) (radX_pos x)) (sq_pos_of_pos (logExpAux_pos x))
      exact div_pos (div_pos (mul_pos (radX_add_pos x) (halfAngleNumer_pos x)) hden)
        (lt_trans zero_lt_two (two_lt_halfAngleProd x))
    have hθ := thetaX_mem_Ioo x
    have hlt : 2 * α / sin (2 * α * thetaX x) < 1 / sin (thetaX x) := by
      have h2p : 0 < 2 * α * thetaX x := mul_pos (mul_pos zero_lt_two hα0) hθ.1
      have hm := self_div_sin_strictMono ⟨h2p, mul_lt_pi (by linarith only [hαh]) hθ⟩ hθ
        (mul_lt_of_lt_one_left hθ.1 (by linarith only [hαh]))
      have hd := (div_lt_div_iff_of_pos_right hθ.1).mpr hm
      have e1 : 2 * α / sin (2 * α * thetaX x) =
          2 * α * thetaX x / sin (2 * α * thetaX x) / thetaX x := by
        rw [div_right_comm, mul_div_cancel_right₀ _ hθ.1.ne']
      have e2 : thetaX x / sin (thetaX x) / thetaX x = 1 / sin (thetaX x) := by
        rw [div_right_comm, div_self hθ.1.ne']
      exact e1.trans_lt (hd.trans_eq e2)
    have ht2 : π / (π ^ 2 + x ^ 2) * (2 * α / sin (2 * α * thetaX x) - 1 / sin (thetaX x)) < 0 :=
      mul_neg_of_pos_of_neg (div_pos pi_pos (by positivity)) (sub_neg.mpr hlt)
    linarith
  intro x y hxy
  have hl := hlog_anti hxy; exact (log_lt_log_iff (hpos y) (hpos x)).mp hl
private lemma arctan_inv_bound {s : ℝ} (hs : π ≤ s) :
    π / (2 * s) ≤ thetaX (-s) := by
  have hs0 : 0 < s := lt_of_lt_of_le pi_pos hs
  have hth : thetaX (-s) = arctan (π / s) := by
    unfold thetaX; rw [neg_div, arctan_neg, ← sub_eq_add_neg]
    have hinv := arctan_inv_of_pos (div_pos hs0 pi_pos); rw [inv_div] at hinv; linarith
  rw [hth]; set u := π / s
  have hu0 : 0 < u := div_pos pi_pos hs0; have hu1 : u ≤ 1 := (div_le_one hs0).mpr hs
  have hd : ∀ t ∈ Icc (0 : ℝ) u,
      HasDerivAt (fun y : ℝ => arctan y - y / 2) ((1 - t ^ 2) / (2 * (1 + t ^ 2))) t := by
    intro t _
    exact ((hasDerivAt_arctan t).sub ((hasDerivAt_id' t).div_const 2)).congr_deriv
      (by have hp : (1 : ℝ) + t ^ 2 ≠ 0 := by positivity
          field_simp [hp]; ring)
  have hm : MonotoneOn (fun y : ℝ => arctan y - y / 2) (Icc 0 u) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 u)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
      (fun t ht => by
        have ht' := interior_subset ht; have ht1 : t ≤ 1 := ht'.2.trans hu1
        exact div_nonneg (by nlinarith [ht'.1]) (by positivity))
  have hv := hm ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0.le
  simp only [arctan_zero, zero_div, sub_zero] at hv
  have : u / 2 = π / (2 * s) := by simp only [u]; ring
  linarith

/-- For every `0 < α < 1 / 2`, the even-mode spectral difference `evenSpectralDiff α`
has a unique zero `u₀ > 0`, being strictly positive on `(0, u₀)` and strictly negative
on `(u₀, ∞)`. -/
theorem evenSpectralDiff_unique_crossing {α : ℝ} (hα0 : 0 < α) (hαh : α < 1 / 2) :
    ∃ u₀ : ℝ, 0 < u₀ ∧ evenSpectralDiff α u₀ = 0 ∧
      (∀ u : ℝ, 0 < u → u < u₀ → 0 < evenSpectralDiff α u) ∧
      (∀ u : ℝ, u₀ < u → evenSpectralDiff α u < 0) ∧
      (∀ u : ℝ, 0 < u → evenSpectralDiff α u = 0 → u = u₀) := by
  have hα1 : α < 1 := by linarith
  have hps_anti := prodSlope_strictAnti hα0 hαh
  have hps_top : ∃ x_hi : ℝ, prodSlope α x_hi < 1 := by
    have htan : Tendsto (fun x : ℝ => tan (α * thetaX x)) atTop (𝓝 (tan (α * π))) := by
      have hc : cos (α * π) ≠ 0 :=
        (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos, mul_pos hα0 pi_pos],
          by nlinarith only [hαh, pi_pos]⟩).ne'
      exact (continuousAt_tan.mpr hc).tendsto.comp (tendsto_const_nhds.mul tendsto_thetaX_atTop)
    have hsl : Tendsto angleSlopeX atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => halfAngleProd x * (π / (radX x + x)))
          atTop (𝓝 (2 * 0)) := tendsto_halfAngleProd_atTop.mul (tendsto_const_nhds.div_atTop
          (tendsto_atTop_mono (fun x => le_add_of_nonneg_left (radX_pos x).le) tendsto_id))
      rw [mul_zero] at h1
      refine h1.congr' (Eventually.of_forall fun x => ?_)
      rw [halfAngleProd_eq_mul]; field_simp [(radX_add_pos x).ne', pi_ne_zero]
    have h0 : Tendsto (prodSlope α) atTop (𝓝 0) := by
      have h := htan.mul hsl; rw [mul_zero] at h; exact h
    exact ((h0.eventually (gt_mem_nhds zero_lt_one))).exists
  have hps_bot : ∃ x_lo : ℝ, 1 < prodSlope α x_lo := by
    set s : ℝ := max π (4 / α); have hsp : π ≤ s := le_max_left _ _
    have hsa : 4 / α ≤ s := le_max_right _ _; have hs0 : 0 < s := lt_of_lt_of_le pi_pos hsp
    refine ⟨-s, ?_⟩
    unfold prodSlope angleSlopeX
    have hθ_lb : π / (2 * s) ≤ thetaX (-s) := arctan_inv_bound hsp; have hθ := thetaX_mem_Ioo (-s)
    have htan_lb : α * (π / (2 * s)) ≤ tan (α * thetaX (-s)) := by
      have ha1 : 0 < α * thetaX (-s) := mul_pos hα0 hθ.1
      have ha2 : α * thetaX (-s) < π / 2 := by nlinarith only [hα0, hαh, hθ.1, hθ.2, pi_pos]
      have hsin_le : sin (α * thetaX (-s)) ≤ tan (α * thetaX (-s)) := by
        rw [tan_eq_sin_div_cos]
        exact le_div_self (sin_pos_of_pos_of_lt_pi ha1 (by linarith)).le
          (cos_pos_of_mem_Ioo ⟨by linarith, ha2⟩) (cos_le_one _)
      have : α * (π / (2 * s)) ≤ α * thetaX (-s) := mul_le_mul_of_nonneg_left hθ_lb hα0.le
      have htan_ge_id : α * thetaX (-s) ≤ tan (α * thetaX (-s)) := by
        have hd : ∀ t ∈ Icc (0 : ℝ) (α * thetaX (-s)),
            HasDerivAt (fun y : ℝ => tan y - y) (tan t ^ 2) t := fun t ht => by
          have hc : 0 < cos t := cos_pos_of_mem_Ioo ⟨by linarith [ht.1], by linarith [ht.2]⟩
          exact ((hasDerivAt_tan hc.ne').sub (hasDerivAt_id' t)).congr_deriv (by
            rw [tan_eq_sin_div_cos, one_div, div_pow]
            have := sin_sq_add_cos_sq t; field_simp [hc.ne']; linarith)
        have hm : MonotoneOn (fun y : ℝ => tan y - y) (Icc 0 (α * thetaX (-s))) :=
          monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
            (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
            (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
            (fun t _ => sq_nonneg _)
        have hv := hm ⟨le_rfl, ha1.le⟩ ⟨ha1.le, le_rfl⟩ ha1.le; simpa using hv
      exact this.trans htan_ge_id
    have hg_ub : logExpAux (-s) ≤ 2 := by
      unfold logExpAux
      have hw : exp (-s) ≤ 1 := exp_le_one_iff.mpr (by linarith)
      have hlog : log (1 + exp (-s)) ≤ exp (-s) :=
        (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      rw [neg_neg]
      calc (1 + exp s) * log (1 + exp (-s))
          ≤ (1 + exp s) * exp (-s) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ = exp (-s) + 1 := by
            rw [add_mul, one_mul, ← exp_add, add_neg_cancel, exp_zero]
        _ ≤ 2 := by linarith
    have hsl_lb : (s ^ 2 / 2 + s) / π ≤ ((π ^ 2 + (-s) ^ 2) / logExpAux (-s) - -s) / π := by
      refine div_le_div_of_nonneg_right ?_ pi_pos.le
      have : s ^ 2 / 2 ≤ (π ^ 2 + (-s) ^ 2) / logExpAux (-s) := by
        calc s ^ 2 / 2 ≤ (π ^ 2 + (-s) ^ 2) / 2 :=
              div_le_div_of_nonneg_right (by linarith only [sq_nonneg π]) zero_le_two
          _ ≤ (π ^ 2 + (-s) ^ 2) / logExpAux (-s) :=
              div_le_div_of_nonneg_left (by positivity) (logExpAux_pos _) hg_ub
      linarith
    have hprod_lb : α * (π / (2 * s)) * ((s ^ 2 / 2 + s) / π) ≤
        tan (α * thetaX (-s)) * (((π ^ 2 + (-s) ^ 2) / logExpAux (-s) - -s) / π) :=
      mul_le_mul htan_lb hsl_lb (by positivity) (le_trans (by positivity) htan_lb)
    have hsimp : α * (π / (2 * s)) * ((s ^ 2 / 2 + s) / π) = α * s / 4 + α / 2 := by
      field_simp [hs0.ne', pi_ne_zero]; ring
    rw [hsimp] at hprod_lb
    have has : 4 ≤ α * s := by rw [div_le_iff₀ hα0] at hsa; linarith
    linarith
  obtain ⟨x_hi, hx_hi⟩ := hps_top
  obtain ⟨x_lo, hx_lo⟩ := hps_bot
  have hlo_lt_hi : x_lo < x_hi := by
    by_contra hge
    exact not_lt.mpr (hps_anti.antitone (le_of_not_gt hge)) (lt_trans hx_hi hx_lo)
  have hps_cont : Continuous (prodSlope α) := by
    unfold prodSlope angleSlopeX
    have hc_th : Continuous thetaX :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_thetaX x).continuousAt
    have hc_tan : Continuous (fun x : ℝ => tan (α * thetaX x)) :=
      continuous_iff_continuousAt.mpr fun x =>
        (continuousAt_tan.mpr (cos_pos_of_mem_Ioo
          ⟨by linarith [pi_pos, mul_pos hα0 (thetaX_mem_Ioo x).1],
           by nlinarith only [hα0, hαh, (thetaX_mem_Ioo x).2, pi_pos]⟩).ne').comp
          (continuous_const.mul hc_th).continuousAt
    have hc_g : Continuous logExpAux :=
      continuous_iff_continuousAt.mpr fun x => (hasDerivAt_logExpAux x).continuousAt
    exact hc_tan.mul ((((continuous_const.add (continuous_pow 2)).div hc_g
      fun x => (logExpAux_pos x).ne').sub continuous_id).div_const _)
  have hivt1 : (1 : ℝ) ∈ prodSlope α '' Icc x_lo x_hi :=
    intermediate_value_Icc' hlo_lt_hi.le hps_cont.continuousOn ⟨hx_hi.le, hx_lo.le⟩
  obtain ⟨x₁, _, hx₁⟩ := hivt1
  have hderiv_sign : ∀ x : ℝ, deriv (logRatioX α) x = π / ((π ^ 2 + x ^ 2) * tan (α * thetaX x)) *
          (1 - prodSlope α x) := fun x => by
    rw [(hasDerivAt_logRatioX hα0 hα1 x).deriv]; unfold prodSlope
    have hθ := thetaX_mem_Ioo x; have hs : 0 < sin (α * thetaX x) := sin_alpha_thetaX_pos hα0 hα1 x
    have hc : 0 < cos (α * thetaX x) :=
      cos_pos_of_mem_Ioo
        ⟨by linarith [pi_pos, mul_pos hα0 hθ.1], by nlinarith only [hα0, hαh, hθ.2, pi_pos]⟩
    rw [tan_eq_sin_div_cos]
    field_simp [hs.ne', hc.ne', (show (0 : ℝ) < π ^ 2 + x ^ 2 by positivity).ne']
  have hpref_pos : ∀ x : ℝ, 0 < π / ((π ^ 2 + x ^ 2) * tan (α * thetaX x)) := fun x => by
    have hθ := thetaX_mem_Ioo x
    exact div_pos pi_pos (mul_pos (by positivity)
      (tan_pos_of_pos_of_lt_pi_div_two (mul_pos hα0 hθ.1)
        (by nlinarith only [hα0, hαh, hθ.2, pi_pos])))
  have hlr_anti : StrictAntiOn (logRatioX α) (Iic x₁) := strictAntiOn_of_deriv_neg (convex_Iic x₁)
      (fun x _ => (hasDerivAt_logRatioX hα0 hα1 x).continuousAt.continuousWithinAt)
      fun x hx => by
        have hx' : x < x₁ := by simpa using hx
        rw [hderiv_sign]
        exact mul_neg_of_pos_of_neg (hpref_pos x) (sub_neg.mpr (hx₁ ▸ hps_anti hx'))
  have hlr_mono : StrictMonoOn (logRatioX α) (Ici x₁) := strictMonoOn_of_deriv_pos (convex_Ici x₁)
      (fun x _ => (hasDerivAt_logRatioX hα0 hα1 x).continuousAt.continuousWithinAt)
      fun x hx => by
        have hx' : x₁ < x := by simpa using hx
        rw [hderiv_sign]; exact mul_pos (hpref_pos x) (sub_pos.mpr (hx₁ ▸ hps_anti hx'))
  have hlr_neg_ge : ∀ x : ℝ, x₁ ≤ x → logRatioX α x < 0 := fun x hx => by
    have hlt : logRatioX α x < logRatioX α (x + 1) :=
      hlr_mono hx (by linarith : x₁ ≤ x + 1) (lt_add_one x)
    have hle : logRatioX α (x + 1) ≤ 0 := ge_of_tendsto (tendsto_logRatioX_atTop hα0 hα1)
        ((eventually_ge_atTop (x + 1)).mono fun y (hy : x + 1 ≤ y) =>
          hlr_mono.monotoneOn (show x₁ ≤ x + 1 by linarith) (show x₁ ≤ y by linarith) hy)
    linarith
  have hlr_pos_neg : ∃ x_neg : ℝ, x_neg < x₁ ∧ 0 < logRatioX α x_neg := by
    have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1; set C : ℝ := log (α / sin (π * α)) / α
    set s : ℝ := max (max π (-x₁ + 1)) (max (16 / α ^ 2) (2 * (|C| + 1)))
    have hsp_le : π ≤ s := (le_max_left _ _).trans (le_max_left _ _)
    have hsx1 : -x₁ + 1 ≤ s := (le_max_right _ _).trans (le_max_left _ _)
    have hsa2 : 16 / α ^ 2 ≤ s := (le_max_left _ _).trans (le_max_right _ _)
    have hsC : 2 * (|C| + 1) ≤ s := (le_max_right _ _).trans (le_max_right _ _)
    have hs0 : 0 < s := lt_of_lt_of_le pi_pos hsp_le
    refine ⟨-s, by linarith, ?_⟩
    unfold logRatioX
    have hθ_lb : π / (2 * s) ≤ thetaX (-s) := arctan_inv_bound hsp_le
    have hθ := thetaX_mem_Ioo (-s)
    have hsin_lb : α / s ≤ sin (α * thetaX (-s)) := by
      have ha2 : α * thetaX (-s) ≤ π / 2 := by nlinarith only [hα0, hαh, hθ.1, hθ.2, pi_pos]
      have hjo := mul_le_sin (mul_pos hα0 hθ.1).le ha2
      calc α / s = 2 / π * (α * (π / (2 * s))) := by
            field_simp [pi_ne_zero, hs0.ne']
        _ ≤ 2 / π * (α * thetaX (-s)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hθ_lb hα0.le) (by positivity)
        _ ≤ sin (α * thetaX (-s)) := hjo
    have ht1 : C - log s / α ≤ log (sin (α * thetaX (-s)) / sin (π * α)) / α := by
      have hl : log (α / sin (π * α)) - log s ≤ log (sin (α * thetaX (-s)) / sin (π * α)) := by
        rw [← log_div (div_pos hα0 hsp).ne' hs0.ne', div_right_comm]
        exact log_le_log (div_pos (div_pos hα0 hs0) hsp) (div_le_div_of_nonneg_right hsin_lb hsp.le)
      simp only [C, ← sub_div]; exact div_le_div_of_nonneg_right hl hα0.le
    have ht2 : log s ≤ log (radX (-s)) := log_le_log hs0 (by
        have := abs_lt_radX (-s); rw [abs_neg, abs_of_pos hs0] at this; exact this.le)
    have ht3 : s ≤ -log (log (1 + exp (-s))) := by
      have h1 : log (1 + exp (-s)) ≤ exp (-s) :=
        (log_le_sub_one_of_pos (by positivity)).trans (by linarith)
      have h2 : log (log (1 + exp (-s))) ≤ -s := by
        calc log (log (1 + exp (-s)))
            ≤ log (exp (-s)) := log_le_log (log_pos (by linarith [exp_pos (-s)])) h1
          _ = -s := log_exp (-s)
      linarith
    have hlog_bd : log s / α ≤ s / 2 := by
      rw [div_le_iff₀ hα0]; set y := sqrt s
      have hy : 0 < y := sqrt_pos.mpr hs0; have hysq : y ^ 2 = s := sq_sqrt hs0.le
      have hl : log s ≤ 2 * y := by
        rw [← hysq, log_pow]; push_cast
        have : log y ≤ y := (log_le_sub_one_of_pos hy).trans (by linarith); linarith
      have h2y : 2 * y ≤ s / 2 * α := by
        have hsq : (2 * y) ^ 2 ≤ (s / 2 * α) ^ 2 := by
          rw [mul_pow, hysq]
          have h1 : 16 ≤ s * α ^ 2 := by rwa [div_le_iff₀ (sq_pos_of_pos hα0)] at hsa2
          have heq : (s / 2 * α) ^ 2 = s * (s * α ^ 2) / 4 := by ring
          rw [heq]; nlinarith [hs0, h1]
        nlinarith [mul_pos hs0 hα0]
      linarith
    have hlog_nn : 0 ≤ log s := log_nonneg (by linarith [pi_gt_three])
    have hC_ge : -|C| ≤ C := neg_abs_le C; linarith
  obtain ⟨x_neg, hx_neg_lt, hx_neg_pos⟩ := hlr_pos_neg
  have hlr_cont : Continuous (logRatioX α) :=
    continuous_iff_continuousAt.mpr fun x => (hasDerivAt_logRatioX hα0 hα1 x).continuousAt
  have hivt0 : (0 : ℝ) ∈ logRatioX α '' Icc x_neg x₁ :=
    intermediate_value_Icc' hx_neg_lt.le hlr_cont.continuousOn
      ⟨(hlr_neg_ge x₁ le_rfl).le, hx_neg_pos.le⟩
  obtain ⟨x₀, hx₀_mem, hx₀_zero⟩ := hivt0
  have hlr_pos_lt : ∀ x : ℝ, x < x₀ → 0 < logRatioX α x := fun x hx => by
    rw [← hx₀_zero]; exact hlr_anti (hx.le.trans hx₀_mem.2) hx₀_mem.2 hx
  have hlr_neg_gt : ∀ x : ℝ, x₀ < x → logRatioX α x < 0 := fun x hx => by
    rcases le_or_gt x x₁ with hle | hgt
    · rw [← hx₀_zero]; exact hlr_anti hx₀_mem.2 hle hx
    · exact hlr_neg_ge x hgt.le
  set s₀ : ℝ := exp (x₀ / 2); have hs₀ : 0 < s₀ := exp_pos _
  set u₀ : ℝ := log (s₀ + sqrt (s₀ ^ 2 + 1))
  have hu₀_pos : 0 < u₀ := log_pos (by
    have : 1 < sqrt (s₀ ^ 2 + 1) := by exact lt_sqrt_of_sq_lt (by linarith [sq_pos_of_pos hs₀])
    linarith)
  have hsinh_u₀ : sinh u₀ = s₀ := by
    set w := s₀ + sqrt (s₀ ^ 2 + 1); have hw : 0 < w := by positivity
    have hinv : w⁻¹ = sqrt (s₀ ^ 2 + 1) - s₀ := by
      refine inv_eq_of_mul_eq_one_right ?_
      have : w * (sqrt (s₀ ^ 2 + 1) - s₀) = sqrt (s₀ ^ 2 + 1) ^ 2 - s₀ ^ 2 := by simp only [w]; ring
      rw [this, sq_sqrt (by positivity)]; ring
    rw [sinh_eq, exp_log hw, exp_neg, exp_log hw, hinv]; ring
  have hx_u₀ : 2 * log (sinh u₀) = x₀ := by rw [hsinh_u₀]; simp only [s₀, log_exp]; ring
  have hphi_mono : ∀ {u v : ℝ}, 0 < u → u < v →
      2 * log (sinh u) < 2 * log (sinh v) := fun hu huv =>
    mul_lt_mul_of_pos_left (log_lt_log (sinh_pos_of_pos hu) (strictMono_of_deriv_pos
        (fun t => (hasDerivAt_sinh_real t).deriv.symm ▸ cosh_pos t) huv)) zero_lt_two
  have hsign : ∀ u : ℝ, 0 < u → (0 < evenSpectralDiff α u ↔ 0 < logRatioX α (2 * log (sinh u))) ∧
      (evenSpectralDiff α u = 0 ↔ logRatioX α (2 * log (sinh u)) = 0) ∧
      (evenSpectralDiff α u < 0 ↔ logRatioX α (2 * log (sinh u)) < 0) := by
    intro u hu
    have hlp := lowerSpectralKernel_pos hα0 hα1 hu; have hsp := logRatioX_spectral hα0 hα1 hu
    refine ⟨?_, ?_, ?_⟩
    · unfold evenSpectralDiff
      rw [hsp, sub_pos, lt_mul_iff_one_lt_right hlp, one_lt_exp_iff, mul_pos_iff_of_pos_left hα0]
    · unfold evenSpectralDiff
      rw [hsp, sub_eq_zero, mul_eq_left₀ hlp.ne', exp_eq_one_iff, mul_eq_zero, or_iff_right hα0.ne']
    · unfold evenSpectralDiff
      rw [hsp, sub_neg, mul_lt_iff_lt_one_right hlp, exp_lt_one_iff]
      exact ⟨fun h => neg_of_mul_neg_right h hα0.le, mul_neg_of_pos_of_neg hα0⟩
  refine ⟨u₀, hu₀_pos, (hsign u₀ hu₀_pos).2.1.mpr (by rw [hx_u₀]; exact hx₀_zero),
    fun u hu hlt => (hsign u hu).1.mpr (hlr_pos_lt _ (hx_u₀ ▸ hphi_mono hu hlt)),
    fun u hgt => (hsign u (lt_trans hu₀_pos hgt)).2.2.mpr
      (hlr_neg_gt _ (hx_u₀ ▸ hphi_mono hu₀_pos hgt)),
    fun u hu hz => ?_⟩
  rcases lt_trichotomy u u₀ with hlt | rfl | hgt
  · exact absurd ((hsign u hu).1.mpr (hlr_pos_lt _ (hx_u₀ ▸ hphi_mono hu hlt)))
      (by rw [hz]; exact lt_irrefl 0)
  · rfl
  · exact absurd ((hsign u hu).2.2.mpr (hlr_neg_gt _ (hx_u₀ ▸ hphi_mono hu₀_pos hgt)))
      (by rw [hz]; exact lt_irrefl 0)
private lemma upper_lower_dom_bound {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    |evenSpectralDiff α u| ≤ 10 + 4 * u := by
  unfold evenSpectralDiff
  exact abs_le.mpr ⟨by linarith [upperSpectralKernel_pos (u := u) hα0 hα1,
        lowerSpectralKernel_le_linear hα0 hα1 hu],
     by linarith [lowerSpectralKernel_pos hα0 hα1 hu, upperSpectralKernel_le_linear hα0 hα1 hu]⟩
private lemma integrableOn_evenSpectralLaplace {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ => exp (-(lam * u)) * evenSpectralDiff α u) (Ioi 0) := by
  obtain ⟨hiu, hil⟩ := integrableOn_exp_mul_spectralKernels hα0 hα1 hlam
  exact (hiu.sub hil).congr_fun (fun _ _ => (mul_sub _ _ _).symm) measurableSet_Ioi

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
  have hα1 : α < 1 := by linarith
  obtain ⟨u₀, hu₀, hz₀, hpos_lt, hneg_gt, _⟩ := evenSpectralDiff_unique_crossing hα0 hαh
  have hprop : ∀ lam mu : ℝ, 0 < lam → lam < mu →
      exp (-((mu - lam) * u₀)) * evenSpectralLaplace α lam < evenSpectralLaplace α mu := by
    intro lam mu hlam hlm
    have hmu : 0 < mu := lt_trans hlam hlm
    have hil := integrableOn_evenSpectralLaplace hα0 hα1 hlam
    have him := integrableOn_evenSpectralLaplace hα0 hα1 hmu; set c := exp (-((mu - lam) * u₀))
    rw [← sub_pos]; unfold evenSpectralLaplace
    rw [← integral_const_mul, ← integral_sub him (hil.const_mul c)]
    have hpt : ∀ u : ℝ, 0 < u → u ≠ u₀ → 0 < exp (-(mu * u)) * evenSpectralDiff α u -
          c * (exp (-(lam * u)) * evenSpectralDiff α u) := by
      intro u hu hne
      have hfac : exp (-(mu * u)) * evenSpectralDiff α u -
          c * (exp (-(lam * u)) * evenSpectralDiff α u) = exp (-(lam * u)) *
            ((exp (-((mu - lam) * u)) - exp (-((mu - lam) * u₀))) * evenSpectralDiff α u) := by
        simp only [c]
        have : exp (-(mu * u)) = exp (-(lam * u)) * exp (-((mu - lam) * u)) := by
          rw [← exp_add]; congr 1; ring
        rw [this]; ring
      rw [hfac]
      refine mul_pos (exp_pos _) ?_
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact mul_pos (sub_pos.mpr (exp_lt_exp.mpr (by nlinarith only [hlm, hlt])))
          (hpos_lt u hu hlt)
      · exact mul_pos_of_neg_of_neg
          (sub_neg.mpr (exp_lt_exp.mpr (by nlinarith only [hlm, hgt]))) (hneg_gt u hgt)
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
        dsimp
        by_cases h : u = u₀
        · subst h; simp [hz₀]
        · exact (hpt u hu h).le) (him.sub (hil.const_mul c))).mpr ?_
    have hsub : Ioo (0 : ℝ) u₀ ⊆ Function.support (fun u : ℝ =>
        exp (-(mu * u)) * evenSpectralDiff α u -
          c * (exp (-(lam * u)) * evenSpectralDiff α u)) ∩ Ioi 0 :=
      fun u hu => ⟨(hpt u hu.1 hu.2.ne).ne', hu.1⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo, hu₀]) (measure_mono hsub)
  refine ⟨⟨u₀, hu₀, hz₀, hprop⟩, ?_⟩
  have hcont : ContinuousOn (evenSpectralLaplace α) (Ioi 0) := by
    rw [isOpen_Ioi.continuousOn_iff]; intro lam₀ (hlam₀ : 0 < lam₀)
    have hmeas : ∀ lam : ℝ, AEStronglyMeasurable
          (fun u : ℝ => exp (-(lam * u)) * evenSpectralDiff α u)
          (volume.restrict (Ioi 0)) := fun lam => by
      rcases le_or_gt lam 0 with _ | hl
      · have hm := (integrableOn_evenSpectralLaplace hα0 hα1 one_pos).aestronglyMeasurable
        have hcf : Continuous (fun u : ℝ => exp (-(lam * u)) * exp (1 * u)) :=
          (continuous_exp.comp (continuous_const.mul continuous_id').neg).mul
            (continuous_exp.comp (continuous_const.mul continuous_id'))
        exact ((hcf.continuousOn.aestronglyMeasurable measurableSet_Ioi).mul hm).congr
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => by
            dsimp; rw [← mul_assoc, ← exp_add, ← exp_add]; congr 2; ring)
      · exact (integrableOn_evenSpectralLaplace hα0 hα1 hl).aestronglyMeasurable
    refine continuousAt_of_dominated (bound := fun u =>
        exp (-(lam₀ / 2 * u)) * (10 + 4 * u))
      (Eventually.of_forall hmeas)
      ((eventually_gt_nhds (half_lt_self hlam₀)).mono fun lam hlam =>
        ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
          rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs]
          exact mul_le_mul (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hlam.le hu.le)))
            (upper_lower_dom_bound hα0 hα1 hu) (abs_nonneg _) (exp_pos _).le)
      (integrableOn_exp_mul_linear (half_pos hlam₀) 10 4)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ =>
        ((continuous_exp.comp (continuous_id'.mul continuous_const).neg).mul
          continuous_const).continuousAt)
  have hex_pos : ∃ lam₂ : ℝ, 0 < lam₂ ∧ 0 < evenSpectralLaplace α lam₂ := by
    have hi1 := integrableOn_evenSpectralLaplace hα0 hα1 one_pos
    have hIpos : 0 < ∫ u in Ioo (0 : ℝ) (u₀ / 2), exp (-(1 * u)) * evenSpectralDiff α u := by
      have hi_sub := hi1.mono_set (Ioo_subset_Ioi_self : Ioo (0 : ℝ) (u₀ / 2) ⊆ Ioi 0)
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu =>
          mul_nonneg (exp_pos _).le (hpos_lt u hu.1 (by linarith [hu.2])).le) hi_sub]
      have hsub : Ioo (0 : ℝ) (u₀ / 2) ⊆ Function.support
          (fun u : ℝ => exp (-(1 * u)) * evenSpectralDiff α u) ∩ Ioo 0 (u₀ / 2) :=
        fun u hu => ⟨(mul_pos (exp_pos _) (hpos_lt u hu.1 (by linarith [hu.2]))).ne', hu⟩
      exact lt_of_lt_of_le (by simp [Real.volume_Ioo, hu₀]) (measure_mono hsub)
    set A := ∫ u in Ioo (0 : ℝ) (u₀ / 2), exp (-(1 * u)) * evenSpectralDiff α u
    set B := ∫ u in Ioi (0 : ℝ), exp (-(1 * u)) * (10 + 4 * u)
    have hB_nn : 0 ≤ B := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) => by positivity
    set K : ℝ := max 0 (2 * log ((B + 1) / A) / u₀); set lam₂ : ℝ := 1 + K
    have hK_nn : 0 ≤ K := le_max_left _ _; have hlam₂ : 0 < lam₂ := by simp [lam₂]; linarith
    refine ⟨lam₂, hlam₂, ?_⟩
    have hi2 := integrableOn_evenSpectralLaplace hα0 hα1 hlam₂
    have hsplit : evenSpectralLaplace α lam₂ =
        (∫ u in Ioc (0 : ℝ) u₀, exp (-(lam₂ * u)) * evenSpectralDiff α u) +
        (∫ u in Ioi u₀, exp (-(lam₂ * u)) * evenSpectralDiff α u) := by
      unfold evenSpectralLaplace
      rw [show Ioi (0 : ℝ) = Ioc 0 u₀ ∪ Ioi u₀ from (Ioc_union_Ioi_eq_Ioi hu₀.le).symm,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hi2.mono_set Ioc_subset_Ioi_self) (hi2.mono_set (Ioi_subset_Ioi hu₀.le))]
    have hlb1 : exp (-(K * (u₀ / 2))) * A ≤
        ∫ u in Ioc (0 : ℝ) u₀, exp (-(lam₂ * u)) * evenSpectralDiff α u := by
      have hsub1 : ∫ u in Ioo (0 : ℝ) (u₀ / 2), exp (-(lam₂ * u)) * evenSpectralDiff α u ≤
          ∫ u in Ioc (0 : ℝ) u₀, exp (-(lam₂ * u)) * evenSpectralDiff α u :=
        setIntegral_mono_set (hi2.mono_set Ioc_subset_Ioi_self)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => by
            rcases eq_or_lt_of_le hu.2 with rfl | hlt
            · simp [hz₀]
            · exact mul_nonneg (exp_pos _).le (hpos_lt u hu.1 hlt).le)
          (Eventually.of_forall fun u hu => ⟨hu.1, by linarith [hu.2]⟩)
      refine le_trans ?_ hsub1
      simp only [A, ← integral_const_mul]
      refine setIntegral_mono_on ((hi1.mono_set Ioo_subset_Ioi_self).const_mul _)
        (hi2.mono_set Ioo_subset_Ioi_self) measurableSet_Ioo fun u hu => ?_
      have hdp := (hpos_lt u hu.1 (by linarith [hu.2])).le; rw [← mul_assoc, ← exp_add]
      refine mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) hdp
      dsimp only [lam₂]; nlinarith only [hK_nn, hu.1, hu.2, hu₀]
    have hub2 : -(exp (-(K * u₀)) * B) ≤
        ∫ u in Ioi u₀, exp (-(lam₂ * u)) * evenSpectralDiff α u := by
      have hdom := integrableOn_exp_mul_linear one_pos 10 4
      have h1 : ∫ u in Ioi u₀, -(exp (-(K * u₀)) * (exp (-(1 * u)) * (10 + 4 * u))) ≤
          ∫ u in Ioi u₀, exp (-(lam₂ * u)) * evenSpectralDiff α u := by
        refine setIntegral_mono_on ((hdom.mono_set (Ioi_subset_Ioi hu₀.le)).const_mul _).neg
          (hi2.mono_set (Ioi_subset_Ioi hu₀.le)) measurableSet_Ioi fun u (hu : u₀ < u) => ?_
        have habs := (abs_le.mp (upper_lower_dom_bound hα0 hα1 (lt_trans hu₀ hu))).1
        have hexp : exp (-(lam₂ * u)) ≤ exp (-(K * u₀)) * exp (-(1 * u)) := by
          rw [← exp_add]
          exact exp_le_exp.mpr (by dsimp only [lam₂]; nlinarith only [hK_nn, hu, hu₀])
        calc -(exp (-(K * u₀)) * (exp (-(1 * u)) * (10 + 4 * u)))
            ≤ -(exp (-(lam₂ * u)) * (10 + 4 * u)) := neg_le_neg (by
                have hup : 0 ≤ 10 + 4 * u := by linarith [lt_trans hu₀ hu]
                rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hexp hup)
          _ ≤ exp (-(lam₂ * u)) * evenSpectralDiff α u := by
              rw [← mul_neg]
              exact mul_le_mul_of_nonneg_left (by linarith only [habs]) (exp_pos _).le
      have h2 : ∫ u in Ioi u₀, exp (-(1 * u)) * (10 + 4 * u) ≤ B := setIntegral_mono_set hdom
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by positivity)
          (Eventually.of_forall fun u (hu : u₀ < u) => lt_trans hu₀ hu)
      rw [integral_neg, integral_const_mul] at h1
      have : exp (-(K * u₀)) * (∫ u in Ioi u₀, exp (-(1 * u)) * (10 + 4 * u)) ≤
          exp (-(K * u₀)) * B := mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      linarith
    have hgap : exp (-(K * u₀)) * B < exp (-(K * (u₀ / 2))) * A := by
      have hK_ge : 2 * log ((B + 1) / A) / u₀ ≤ K := le_max_right _ _
      have hku : log ((B + 1) / A) ≤ K * (u₀ / 2) := by have := (div_le_iff₀ hu₀).mp hK_ge; linarith
      have hexp : (B + 1) / A ≤ exp (K * (u₀ / 2)) := by
        rw [← exp_log (div_pos (by linarith) hIpos)]; exact exp_le_exp.mpr hku
      have hmul : B < exp (K * (u₀ / 2)) * A := by have := (div_le_iff₀ hIpos).mp hexp; linarith
      have := mul_lt_mul_of_pos_left hmul (exp_pos (-(K * u₀)))
      rwa [← mul_assoc, ← exp_add, show -(K * u₀) + K * (u₀ / 2) = -(K * (u₀ / 2)) by ring] at this
    linarith
  have hex_neg : ∃ lam₁ : ℝ, 0 < lam₁ ∧ evenSpectralLaplace α lam₁ < 0 := by
    have hcpa : 0 < cos (π * α) :=
      cos_pos_of_mem_Ioo
          ⟨by linarith [pi_pos, mul_pos pi_pos hα0], by nlinarith only [hαh, pi_pos]⟩
    have hspa : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
    set X₀ : ℝ := max π (π ^ 2 * sin (π * α) / cos (π * α)); set U : ℝ := max (u₀ + 1) (X₀ / 2 + 2)
    have hU_pos : 0 < U := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hU_u0 : u₀ < U := lt_of_lt_of_le (lt_add_one u₀) (le_max_left _ _)
    set c₀ : ℝ := α * cos (π * α) / 2 * (2 : ℝ) ^ (α - 1)
    have hc₀_pos : 0 < c₀ := by simp only [c₀]; positivity
    have htail_lb : ∀ u : ℝ, U ≤ u → c₀ * u ^ (α - 1) ≤ -evenSpectralDiff α u := by
      intro u hu
      have hu2 : 2 ≤ u := by
        have : X₀ / 2 + 2 ≤ U := le_max_right _ _
        have : 0 < X₀ := lt_of_lt_of_le pi_pos (le_max_left _ _); linarith
      set x := 2 * log (sinh u)
      have hx_lb : X₀ ≤ x := by
        have hsh : exp (u - 1) ≤ sinh u := by
          rw [sinh_eq, exp_sub]
          have he1 : (271828 / 100000 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
          have h1 : exp (-u) ≤ exp u * (1 - 2 / exp 1) := by
            have he2 : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
            have heu : exp 1 * exp 1 ≤ exp u := by
              rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
            have hfac : 1 / 4 ≤ 1 - 2 / exp 1 := by
              rw [le_sub_comm, div_le_iff₀ (exp_pos 1)]; linarith
            nlinarith only [he1, he2, heu, hfac, exp_pos u]
          linarith [show exp u * (1 - 2 / exp 1) = exp u - 2 * (exp u / exp 1) by ring]
        have hlog := log_le_log (exp_pos _) hsh; rw [log_exp] at hlog
        have : X₀ / 2 + 2 ≤ u := (le_max_right _ _).trans hu
        simp only [x]; linarith
      have hx_pi : π ≤ x := (le_max_left _ _).trans hx_lb
      have hx_pos : 0 < x := lt_of_lt_of_le pi_pos hx_pi
      have hx_ub : x ≤ 2 * u := by
        simp only [x]
        have : sinh u ≤ exp u := by rw [sinh_eq]; linarith [exp_pos (-u), exp_pos u]
        linarith [log_le_log (sinh_pos_of_pos (by linarith)) this, log_exp u]
      have hlc_ge : x ≤ 2 * log (cosh u) := by
        simp only [x]
        refine mul_le_mul_of_nonneg_left (log_le_log (sinh_pos_of_pos (by linarith)) ?_) zero_le_two
        rw [sinh_eq, cosh_eq]; linarith [exp_pos (-u)]
      have hth_sub : spectralAngle u = π - arctan (π / x) := by
        unfold spectralAngle; change π / 2 + arctan (x / π) = _
        have := arctan_inv_of_pos (div_pos hx_pos pi_pos); rw [inv_div] at this; linarith
      have hsin_ub : sin (α * spectralAngle u) ≤ sin (π * α) - cos (π * α) * (α / x) := by
        rw [hth_sub, mul_sub, mul_comm α π, sin_sub]; set y := α * arctan (π / x)
        have hat_pos : 0 < arctan (π / x) := arctan_pos.mpr (div_pos pi_pos hx_pos)
        have hat_ub : arctan (π / x) < π / 2 := arctan_lt_pi_div_two _
        have hy_lb : α * (π / (2 * x)) ≤ y := by
          simp only [y]
          refine mul_le_mul_of_nonneg_left ?_ hα0.le
          have := arctan_inv_bound hx_pi
          unfold thetaX at this; rw [neg_div, arctan_neg, ← sub_eq_add_neg] at this
          have hinv := arctan_inv_of_pos (div_pos hx_pos pi_pos); rw [inv_div] at hinv; linarith
        have hsy : α / x ≤ sin y := by
          calc α / x = 2 / π * (α * (π / (2 * x))) := by
                field_simp [pi_ne_zero, hx_pos.ne']
            _ ≤ 2 / π * y := mul_le_mul_of_nonneg_left hy_lb (by positivity)
            _ ≤ sin y := mul_le_sin (mul_pos hα0 hat_pos).le (by nlinarith)
        have h1 : sin (π * α) * cos y ≤ sin (π * α) := mul_le_of_le_one_right hspa.le (cos_le_one y)
        have h2 : cos (π * α) * (α / x) ≤ cos (π * α) * sin y :=
          mul_le_mul_of_nonneg_left hsy hcpa.le
        linarith
      have hr_rpow : spectralRadius u ^ α ≤ x ^ α + α * π ^ 2 / 2 * x ^ (α - 2) := by
        have hr_ub : spectralRadius u ≤ x + π ^ 2 / (2 * x) := by
          unfold spectralRadius
          refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          have : 4 * log (sinh u) ^ 2 = x ^ 2 := by simp only [x]; ring
          rw [this]
          have : (x + π ^ 2 / (2 * x)) ^ 2 = x ^ 2 + π ^ 2 + (π ^ 2 / (2 * x)) ^ 2 := by
            field_simp [hx_pos.ne']; ring
          rw [this]; linarith [sq_nonneg (π ^ 2 / (2 * x))]
        have hber : (1 + π ^ 2 / (2 * x ^ 2)) ^ α ≤ 1 + α * (π ^ 2 / (2 * x ^ 2)) := by
          set z := π ^ 2 / (2 * x ^ 2); have hz_pos : 0 < z := by positivity
          have hd : ∀ t ∈ Icc (0 : ℝ) z, HasDerivAt (fun w : ℝ => 1 + α * w - (1 + w) ^ α)
                (α * (1 - (1 + t) ^ (α - 1))) t := fun t ht => by
            have hp : 0 < 1 + t := by linarith [ht.1]
            have h1 : HasDerivAt (fun w : ℝ => 1 + α * w) α t := by
              simpa using ((hasDerivAt_id' t).const_mul α).const_add 1
            have h2 : HasDerivAt (fun w : ℝ => (1 + w) ^ α) (α * (1 + t) ^ (α - 1)) t := by
              simpa using ((hasDerivAt_id' t).const_add 1).rpow_const (Or.inl hp.ne')
            exact (h1.sub h2).congr_deriv (by ring)
          have hm : MonotoneOn (fun w : ℝ => 1 + α * w - (1 + w) ^ α) (Icc 0 z) :=
            monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 z)
              (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
              (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
              (fun t ht => mul_nonneg hα0.le (sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos
                  (by linarith [(interior_subset ht).1]) (by linarith))))
          have hv := hm ⟨le_rfl, hz_pos.le⟩ ⟨hz_pos.le, le_rfl⟩ hz_pos.le
          simp only [mul_zero, add_zero, one_rpow, sub_self] at hv; linarith
        calc spectralRadius u ^ α
            ≤ (x + π ^ 2 / (2 * x)) ^ α := rpow_le_rpow (spectralRadius_pos u).le hr_ub hα0.le
          _ = x ^ α * (1 + π ^ 2 / (2 * x ^ 2)) ^ α := by
              rw [← mul_rpow hx_pos.le (by positivity)]
              congr 1; field_simp [hx_pos.ne']
          _ ≤ x ^ α * (1 + α * (π ^ 2 / (2 * x ^ 2))) :=
              mul_le_mul_of_nonneg_left hber (rpow_pos_of_pos hx_pos α).le
          _ = x ^ α + α * π ^ 2 / 2 * x ^ (α - 2) := by
              have hx2 : x ^ α / x ^ 2 = x ^ (α - 2) := by
                rw [← rpow_natCast x 2, ← rpow_sub hx_pos]; push_cast; rfl
              rw [mul_add, mul_one]
              have : x ^ α * (α * (π ^ 2 / (2 * x ^ 2))) =
                  α * π ^ 2 / 2 * (x ^ α / x ^ 2) := by ring
              rw [this, hx2]
      have hup_ub : upperSpectralKernel α u ≤
          sin (π * α) * x ^ α - α * cos (π * α) / 2 * x ^ (α - 1) := by
        unfold upperSpectralKernel
        have hsp_nn : 0 ≤ sin (α * spectralAngle u) :=
          (sin_pos_of_pos_of_lt_pi (mul_pos hα0 (spectralAngle_mem_Ioo (u := u)).1)
            (mul_lt_pi hα1 (spectralAngle_mem_Ioo (u := u)))).le
        have h1 : spectralRadius u ^ α * sin (α * spectralAngle u) ≤
            (x ^ α + α * π ^ 2 / 2 * x ^ (α - 2)) * (sin (π * α) - cos (π * α) * (α / x)) :=
          mul_le_mul hr_rpow hsin_ub hsp_nn (by positivity)
        refine h1.trans ?_
        have hx1 : x ^ α / x = x ^ (α - 1) := by simpa using (rpow_sub_one hx_pos.ne' α).symm
        have hx2 : x ^ (α - 2) = x ^ (α - 1) / x := by
          rw [show α - 2 = (α - 1) - 1 by ring, rpow_sub_one hx_pos.ne']
        have hdrop : 0 ≤ α * π ^ 2 / 2 * x ^ (α - 2) * (cos (π * α) * (α / x)) := by positivity
        have hsmall : π ^ 2 * sin (π * α) / x ≤ cos (π * α) := by
          rw [div_le_iff₀ hx_pos]
          have : π ^ 2 * sin (π * α) / cos (π * α) ≤ x := (le_max_right _ _).trans hx_lb
          linarith [(div_le_iff₀ hcpa).mp this]
        have hexp1 : x ^ α * (cos (π * α) * (α / x)) = α * cos (π * α) * x ^ (α - 1) := by
          rw [← hx1]; ring
        have hexp2 : α * π ^ 2 / 2 * x ^ (α - 2) * sin (π * α) =
            α / 2 * (π ^ 2 * sin (π * α) / x) * x ^ (α - 1) := by
          rw [hx2]; ring
        have hle2 : α / 2 * (π ^ 2 * sin (π * α) / x) * x ^ (α - 1) ≤
            α / 2 * cos (π * α) * x ^ (α - 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsmall (by positivity))
            (rpow_pos_of_pos hx_pos _).le
        linarith
      have hlo_lb : sin (π * α) * x ^ α ≤ lowerSpectralKernel α u :=
        mul_le_mul_of_nonneg_left (rpow_le_rpow hx_pos.le hlc_ge hα0.le) hspa.le
      have hx_rpow : (2 * u) ^ (α - 1) ≤ x ^ (α - 1) :=
        rpow_le_rpow_of_nonpos hx_pos hx_ub (by linarith)
      have hsplit_rp : (2 * u) ^ (α - 1) = (2 : ℝ) ^ (α - 1) * u ^ (α - 1) :=
        mul_rpow zero_le_two (by linarith)
      unfold evenSpectralDiff
      have : c₀ * u ^ (α - 1) ≤ α * cos (π * α) / 2 * x ^ (α - 1) := by
        simp only [c₀]
        calc α * cos (π * α) / 2 * (2 : ℝ) ^ (α - 1) * u ^ (α - 1)
            = α * cos (π * α) / 2 * (2 * u) ^ (α - 1) := by rw [hsplit_rp]; ring
          _ ≤ α * cos (π * α) / 2 * x ^ (α - 1) :=
              mul_le_mul_of_nonneg_left hx_rpow (by positivity)
      linarith
    set M₀ : ℝ := U * (10 + 4 * U); set W : ℝ := (U ^ α + α * exp 1 * (M₀ + 1) / c₀) ^ (1 / α)
    have hW_gt : U < W := by
      have hbase : U ^ α < U ^ α + α * exp 1 * (M₀ + 1) / c₀ :=
        lt_add_of_pos_right _ (by positivity)
      have := rpow_lt_rpow (rpow_pos_of_pos hU_pos α).le hbase (one_div_pos.mpr hα0)
      rwa [← rpow_mul hU_pos.le, mul_one_div_cancel hα0.ne', rpow_one] at this
    have hW_pos : 0 < W := lt_trans hU_pos hW_gt; set lam₁ : ℝ := 1 / W
    have hlam₁ : 0 < lam₁ := one_div_pos.mpr hW_pos
    refine ⟨lam₁, hlam₁, ?_⟩
    have hi := integrableOn_evenSpectralLaplace hα0 hα1 hlam₁
    have hsplit : evenSpectralLaplace α lam₁ =
        (∫ u in Ioc (0 : ℝ) U, exp (-(lam₁ * u)) * evenSpectralDiff α u) +
        (∫ u in Ioi U, exp (-(lam₁ * u)) * evenSpectralDiff α u) := by
      unfold evenSpectralLaplace
      rw [show Ioi (0 : ℝ) = Ioc 0 U ∪ Ioi U from (Ioc_union_Ioi_eq_Ioi hU_pos.le).symm,
        setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
          (hi.mono_set Ioc_subset_Ioi_self) (hi.mono_set (Ioi_subset_Ioi hU_pos.le))]
    have hub_head : ∫ u in Ioc (0 : ℝ) U, exp (-(lam₁ * u)) * evenSpectralDiff α u ≤ M₀ := by
      have h1 : ∫ u in Ioc (0 : ℝ) U, exp (-(lam₁ * u)) * evenSpectralDiff α u ≤
          ∫ _u in Ioc (0 : ℝ) U, (10 + 4 * U) := by
        refine setIntegral_mono_on (hi.mono_set Ioc_subset_Ioi_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun u hu => ?_
        have hex : exp (-(lam₁ * u)) ≤ 1 :=
        exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hlam₁.le hu.1.le))
        have hd := (abs_le.mp (upper_lower_dom_bound hα0 hα1 hu.1)).2
        calc exp (-(lam₁ * u)) * evenSpectralDiff α u ≤ exp (-(lam₁ * u)) * (10 + 4 * U) :=
              mul_le_mul_of_nonneg_left (by linarith [hu.2]) (exp_pos _).le
          _ ≤ 1 * (10 + 4 * U) := mul_le_mul_of_nonneg_right hex (by positivity)
          _ = 10 + 4 * U := one_mul _
      simpa [M₀, max_eq_left hU_pos.le] using h1
    have htail_neg : ∫ u in Ioi U, exp (-(lam₁ * u)) * evenSpectralDiff α u ≤ -(M₀ + 1) := by
      have hneg_eq : ∫ u in Ioi U, exp (-(lam₁ * u)) * evenSpectralDiff α u =
          -(∫ u in Ioi U, exp (-(lam₁ * u)) * (-evenSpectralDiff α u)) := by
        rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun u _ => by ring
      rw [hneg_eq, neg_le_neg_iff]
      have hhi_neg : IntegrableOn
          (fun u : ℝ => exp (-(lam₁ * u)) * (-evenSpectralDiff α u)) (Ioi U) :=
        (hi.mono_set (Ioi_subset_Ioi hU_pos.le)).neg.congr_fun
          (fun _ _ => by dsimp; ring) measurableSet_Ioi
      have hsub1 : ∫ u in Ioc U W, exp (-(lam₁ * u)) * (-evenSpectralDiff α u) ≤
          ∫ u in Ioi U, exp (-(lam₁ * u)) * (-evenSpectralDiff α u) := setIntegral_mono_set hhi_neg
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : U < u) =>
            mul_nonneg (exp_pos _).le (neg_nonneg.mpr (hneg_gt u (lt_trans hU_u0 hu)).le))
          (Eventually.of_forall fun u hu => hu.1)
      have hrp_cont : ContinuousOn (fun u : ℝ => u ^ (α - 1)) (Icc U W) :=
        continuousOn_id.rpow_const fun u hu => Or.inl (lt_of_lt_of_le hU_pos hu.1).ne'
      have hftc : ∫ u in Ioc U W, u ^ (α - 1) = (W ^ α - U ^ α) / α := by
        rw [← integral_of_le hW_gt.le]
        have hd : ∀ u ∈ Ioo U W, HasDerivAt (fun t : ℝ => t ^ α / α) (u ^ (α - 1)) u :=
          fun u hu => ((hasDerivAt_rpow_const
            (Or.inl (lt_trans hU_pos hu.1).ne')).div_const α).congr_deriv
            (by field_simp [hα0.ne'])
        have hc : ContinuousOn (fun t : ℝ => t ^ α / α) (Icc U W) :=
          (continuousOn_id.rpow_const fun u _ => Or.inr hα0.le).div_const α
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hW_gt.le hc hd
          (hrp_cont.intervalIntegrable_of_Icc hW_gt.le), sub_div]
      have hsub2 : exp (-1) * c₀ * ((W ^ α - U ^ α) / α) ≤
          ∫ u in Ioc U W, exp (-(lam₁ * u)) * (-evenSpectralDiff α u) := by
        rw [← hftc, ← integral_const_mul]
        refine setIntegral_mono_on
          ((hrp_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
          (hhi_neg.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_
        have hex : exp (-1) ≤ exp (-(lam₁ * u)) := by
          refine exp_le_exp.mpr (neg_le_neg ?_)
          simp only [lam₁]; rw [one_div, inv_mul_le_iff₀ hW_pos, mul_one]; exact hu.2
        calc exp (-1) * c₀ * u ^ (α - 1) = exp (-1) * (c₀ * u ^ (α - 1)) := by ring
          _ ≤ exp (-(lam₁ * u)) * (-evenSpectralDiff α u) := mul_le_mul hex (htail_lb u hu.1.le)
                (mul_nonneg hc₀_pos.le (rpow_nonneg (lt_trans hU_pos hu.1).le _))
                (exp_pos _).le
      have hWα : W ^ α = U ^ α + α * exp 1 * (M₀ + 1) / c₀ := by
        simp only [W]; rw [← rpow_mul (by positivity), one_div_mul_cancel hα0.ne', rpow_one]
      have hval : exp (-1) * c₀ * ((W ^ α - U ^ α) / α) = M₀ + 1 := by
        rw [hWα, add_sub_cancel_left]
        have he : exp (-1) * exp 1 = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
        field_simp [hα0.ne', hc₀_pos.ne']
        linear_combination (M₀ + 1) * he
      linarith
    linarith
  obtain ⟨lam₁, hlam₁, hJ1⟩ := hex_neg
  obtain ⟨lam₂, hlam₂, hJ2⟩ := hex_pos
  have h12 : lam₁ < lam₂ := by
    by_contra hge
    rcases eq_or_lt_of_le (le_of_not_gt hge) with rfl | hgt
    · linarith
    · have := hprop lam₂ lam₁ hlam₂ hgt
      have : 0 < exp (-((lam₁ - lam₂) * u₀)) * evenSpectralLaplace α lam₂ := mul_pos (exp_pos _) hJ2
      linarith
  have hivt : (0 : ℝ) ∈ evenSpectralLaplace α '' Icc lam₁ lam₂ :=
    intermediate_value_Icc h12.le (hcont.mono (fun x hx => lt_of_lt_of_le hlam₁ hx.1))
      ⟨hJ1.le, hJ2.le⟩
  obtain ⟨lam₀, hlam₀_mem, hJ0⟩ := hivt; have hlam₀ : 0 < lam₀ := lt_of_lt_of_le hlam₁ hlam₀_mem.1
  have hneg : ∀ lam : ℝ, 0 < lam → lam < lam₀ → evenSpectralLaplace α lam < 0 := by
    intro lam hlam hlt
    have hp := hprop lam lam₀ hlam hlt; rw [hJ0] at hp; exact neg_of_mul_neg_right hp (exp_pos _).le
  have hpos : ∀ lam : ℝ, lam₀ < lam → 0 < evenSpectralLaplace α lam := by
    intro lam hgt
    have hp := hprop lam₀ lam hlam₀ hgt; rwa [hJ0, mul_zero] at hp
  refine ⟨lam₀, hlam₀, hJ0, hneg, hpos, fun lam hlam hz => ?_⟩
  rcases lt_trichotomy lam lam₀ with hlt | rfl | hgt
  · exact absurd (hneg lam hlam hlt) (by rw [hz]; exact lt_irrefl 0)
  · rfl
  · exact absurd (hpos lam hgt) (by rw [hz]; exact lt_irrefl 0)
private lemma even_gammaMoment_eq_laplace {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    gammaMoment α (2 * n) = -(2 ^ (1 - α) * Gamma (1 - α) / (π * α)) *
        evenSpectralLaplace α (4 * (n : ℝ)) := by
  obtain ⟨_, _, hrep⟩ := spectral_laplace_representation hα0 hα1 (k := 2 * n) (by omega)
  have hev : (-1 : ℝ) ^ (2 * n) = 1 := Even.neg_one_pow ⟨n, by ring⟩
  have hodd : (-1 : ℝ) ^ (2 * n - 1) = -1 := Odd.neg_one_pow ⟨n - 1, by omega⟩
  rw [hev, one_mul, hodd] at hrep; rw [hrep]; congr 1; unfold evenSpectralLaplace evenSpectralDiff
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  push_cast; ring_nf

/-- Strict even-mode propagation hierarchy: for every `0 < α < 1` and all integers
`1 ≤ n < m`, if `M_{2n}(α) ≤ 0`, then `M_{2m}(α) < 0`. -/
theorem even_gammaMoment_hierarchy {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) (hM : gammaMoment α (2 * n) ≤ 0) :
    gammaMoment α (2 * m) < 0 := by
  rcases le_or_gt (1 / 2 : ℝ) α with hge | hlt
  · exact (evenSpectralDiff_pos_of_half_le hge hα1).2.2 m (by omega)
  · have hpref : 0 < 2 ^ (1 - α) * Gamma (1 - α) / (π * α) :=
      div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _) (Gamma_pos_of_pos (by linarith)))
        (mul_pos pi_pos hα0)
    rw [even_gammaMoment_eq_laplace hα0 hα1 hn, neg_mul, neg_nonpos] at hM
    have hJn : 0 ≤ evenSpectralLaplace α (4 * (n : ℝ)) := nonneg_of_mul_nonneg_right hM hpref
    obtain ⟨⟨u₀, _, _, hprop⟩, _⟩ := evenSpectralLaplace_propagation hα0 hlt
    have hlt4 : (4 : ℝ) * (n : ℝ) < 4 * (m : ℝ) := by
      have : (n : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hnm; linarith
    have hJm : 0 < evenSpectralLaplace α (4 * (m : ℝ)) :=
      lt_of_le_of_lt (mul_nonneg (exp_pos _).le hJn) (hprop _ _ (by positivity) hlt4)
    rw [even_gammaMoment_eq_laplace hα0 hα1 (by omega), neg_mul, neg_lt_zero]
    exact mul_pos hpref hJm

/-- Affirmative solution of MathOverflow Question 512616: for every `0 < α < 1`,
if `M_2(α) ≤ 0`, then `(-1)^k M_k(α) ≤ 0` for every integer `k ≥ 1`. -/
theorem mathoverflow_512616 (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1)
    (hM2 : gammaMoment α 2 ≤ 0) (k : ℕ) (hk : 1 ≤ k) :
    (-1 : ℝ) ^ k * gammaMoment α k ≤ 0 := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [Even.neg_one_pow ⟨n, by ring⟩, one_mul]
    rcases eq_or_lt_of_le (show 1 ≤ n by omega) with rfl | hgt
    · simpa using hM2
    · exact (even_gammaMoment_hierarchy hα0 hα1 le_rfl hgt hM2).le
  · exact ((odd_gammaMoment_pos hα0 hα1).2.1 (2 * n + 1) ⟨n, rfl⟩).le

/-- Strict strengthening of MathOverflow Question 512616: for every `0 < α < 1`,
if `M_2(α) ≤ 0`, then `(-1)^k M_k(α) < 0` for every integer `k ≥ 1` with `k ≠ 2`. -/
theorem mathoverflow_512616_strict {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hM2 : gammaMoment α 2 ≤ 0) {k : ℕ} (hk : 1 ≤ k) (hk2 : k ≠ 2) :
    (-1 : ℝ) ^ k * gammaMoment α k < 0 := by
  rcases Nat.even_or_odd' k with ⟨n, rfl | rfl⟩
  · rw [Even.neg_one_pow ⟨n, by ring⟩, one_mul]
    exact even_gammaMoment_hierarchy hα0 hα1 le_rfl (by omega) hM2
  · exact (odd_gammaMoment_pos hα0 hα1).2.1 (2 * n + 1) ⟨n, rfl⟩

/-! ### Part 5: Even-mode thresholds, governing index characterization, and asymptotics -/
private noncomputable def normEvenKernel (α u : ℝ) : ℝ :=
  spectralRadius u ^ α * (sin (α * spectralAngle u) / sin (π * α)) - (2 * log (cosh u)) ^ α
private noncomputable def normEvenLaplace (α lam : ℝ) : ℝ :=
  ∫ u in Ioi (0 : ℝ), exp (-(lam * u)) * normEvenKernel α u
private lemma evenSpectralLaplace_eq_sin_mul {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    evenSpectralLaplace α lam = sin (π * α) * normEvenLaplace α lam := by
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  unfold evenSpectralLaplace normEvenLaplace; rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
  unfold evenSpectralDiff upperSpectralKernel lowerSpectralKernel normEvenKernel
  have hsp' : sin (α * π) ≠ 0 := by rw [mul_comm]; exact hsp.ne'
  field_simp [hsp.ne', hsp']
private lemma integrableOn_normEvenLaplace {α lam : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hlam : 0 < lam) :
    IntegrableOn (fun u : ℝ => exp (-(lam * u)) * normEvenKernel α u) (Ioi 0) := by
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  exact IntegrableOn.congr_fun ((integrableOn_evenSpectralLaplace hα0 hα1 hlam).const_mul
    (sin (π * α))⁻¹)
    (fun u _ => by
      unfold evenSpectralDiff upperSpectralKernel lowerSpectralKernel normEvenKernel
      field_simp [hsp.ne'])
    measurableSet_Ioi
private lemma sin_lt_self_pos {y : ℝ} (hy : 0 < y) : sin y < y := by
  rcases lt_or_ge 1 y with hgt | hle
  · exact lt_of_le_of_lt (sin_le_one y) hgt
  · have hsm : StrictMonoOn (fun t : ℝ => t - sin t) (Icc 0 y) :=
      strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 y) (fun t _ =>
          ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).continuousAt.continuousWithinAt)
        (fun t _ => ((hasDerivAt_id' t).sub (hasDerivAt_sin t)).hasDerivWithinAt)
        (fun t ht => by
          have ht' : t ∈ Ioo 0 y := by rwa [interior_Icc] at ht
          have hne : cos t ≠ 1 := fun hc => by
            have hs0 : sin t = 0 := by nlinarith only [hc, sq_nonneg (sin t), sin_sq_add_cos_sq t]
            exact (sin_pos_of_pos_of_lt_pi ht'.1 (by linarith [ht'.2, pi_gt_three])).ne' hs0
          exact sub_pos.mpr (lt_of_le_of_ne (cos_le_one t) hne))
    have hv := hsm ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy; simpa using hv
private lemma self_mul_cot_strictAnti :
    StrictAntiOn (fun s : ℝ => s * (cos s / sin s)) (Ioo 0 π) := by
  have hd : ∀ s ∈ Ioo (0 : ℝ) π, HasDerivAt (fun t : ℝ => t * (cos t / sin t))
        ((sin (2 * s) - 2 * s) / (2 * sin s ^ 2)) s := fun s hs => by
    have hsp := sin_pos_of_pos_of_lt_pi hs.1 hs.2
    have hq := (hasDerivAt_cos s).fun_div (hasDerivAt_sin s) hsp.ne'
    exact ((hasDerivAt_id' s).fun_mul hq).congr_deriv (by
      have hne : sin s ≠ 0 := hsp.ne'; have h2ne : sin s ^ 2 ≠ 0 := pow_ne_zero 2 hne
      have h1 : cos s / sin s * (2 * sin s ^ 2) = 2 * sin s * cos s := by
        rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
      have h2 : s * ((-sin s * sin s - cos s * cos s) / sin s ^ 2) * (2 * sin s ^ 2) =
          -2 * s * (sin s ^ 2 + cos s ^ 2) := by
        calc s * ((-sin s * sin s - cos s * cos s) / sin s ^ 2) * (2 * sin s ^ 2)
            = 2 * s * ((-sin s * sin s - cos s * cos s) / sin s ^ 2 * sin s ^ 2) := by ring
          _ = -2 * s * (sin s ^ 2 + cos s ^ 2) := by rw [div_mul_cancel₀ _ h2ne]; ring
      rw [one_mul, sin_two_mul, eq_div_iff (mul_ne_zero two_ne_zero h2ne),
        add_mul, h1, h2, sin_sq_add_cos_sq]; ring)
  exact strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioo 0 π)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (by simpa using hs)).hasDerivWithinAt)
    (fun s hs => by
      have hs' : s ∈ Ioo (0 : ℝ) π := by simpa using hs
      exact div_neg_of_neg_of_pos (sub_neg.mpr (sin_lt_self_pos (by linarith [hs'.1])))
        (by positivity [sin_pos_of_pos_of_lt_pi hs'.1 hs'.2]))
private lemma normEvenLaplace_strictMono_alpha {lam : ℝ} (hlam : 4 ≤ lam) :
    StrictMonoOn (fun α : ℝ => normEvenLaplace α lam) (Ioc 0 (1 / 2)) := by
  have hlam_pos : 0 < lam := by linarith
  have hderiv : ∀ (u α : ℝ), 0 < u → α ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (fun β : ℝ => normEvenKernel β u)
        (spectralRadius u ^ α * (sin (α * spectralAngle u) / sin (π * α)) *
            (log (spectralRadius u) +
              spectralAngle u * (cos (α * spectralAngle u) / sin (α * spectralAngle u)) -
              π * (cos (π * α) / sin (π * α))) -
          (2 * log (cosh u)) ^ α * log (2 * log (cosh u))) α := by
    intro u α hu hα; set R := spectralRadius u; set θ := spectralAngle u
    set T := 2 * log (cosh u); have hR : 0 < R := spectralRadius_pos u
    have hT : 0 < T := mul_pos zero_lt_two (log_cosh_pos hu)
    have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα.1 (by linarith [hα.2])
    have hst : 0 < sin (α * θ) := sin_pos_of_pos_of_lt_pi (mul_pos hα.1 spectralAngle_mem_Ioo.1)
        (calc α * θ < 1 * π :=
              mul_lt_mul'' hα.2 spectralAngle_mem_Ioo.2 hα.1.le spectralAngle_mem_Ioo.1.le
          _ = π := one_mul _)
    have hdR : HasDerivAt (fun β : ℝ => R ^ β) (R ^ α * log R) α := by
      simpa only [one_mul, mul_comm (log R)] using (hasDerivAt_id' α).const_rpow hR
    have hdT : HasDerivAt (fun β : ℝ => T ^ β) (T ^ α * log T) α := by
      simpa only [one_mul, mul_comm (log T)] using (hasDerivAt_id' α).const_rpow hT
    have hds1 : HasDerivAt (fun β : ℝ => sin (β * θ)) (cos (α * θ) * θ) α := by
      simpa using ((hasDerivAt_id' α).mul_const θ).sin
    have hds2 : HasDerivAt (fun β : ℝ => sin (π * β)) (cos (π * α) * π) α := by
      simpa using ((hasDerivAt_id' α).const_mul π).sin
    have hdq := hds1.fun_div hds2 hsp.ne'
    unfold normEvenKernel
    exact ((hdR.fun_mul hdq).sub hdT).congr_deriv (by
      change R ^ α * log R * (sin (α * θ) / sin (π * α)) +
          R ^ α * ((cos (α * θ) * θ * sin (π * α) - sin (α * θ) * (cos (π * α) * π)) /
            sin (π * α) ^ 2) - T ^ α * log T = R ^ α * (sin (α * θ) / sin (π * α)) *
          (log R + θ * (cos (α * θ) / sin (α * θ)) - π * (cos (π * α) / sin (π * α))) -
        T ^ α * log T
      have hsp' : sin (α * π) ≠ 0 := by rw [mul_comm]; exact hsp.ne'
      field_simp [hsp.ne', hsp', hst.ne']; ring)
  have hcosh1_lt : 2 * log (cosh 1) < 1 := by
    have he_hi : exp 1 < 27183 / 10000 := by linarith [exp_one_lt_d9]
    have he_lo : (27182 / 10000 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have hch : cosh 1 < 1544 / 1000 := by
      rw [cosh_eq, exp_neg]
      have hinv : (exp 1)⁻¹ < 368 / 1000 := by rw [inv_lt_iff_one_lt_mul₀ (exp_pos 1)]; linarith
      linarith
    have hsq : cosh 1 ^ 2 < exp 1 := by
      exact (pow_lt_pow_left₀ hch (cosh_pos 1).le (by omega)).trans (by linarith only [he_lo])
    have hlog := log_lt_log (sq_pos_of_pos (cosh_pos 1)) hsq
    rw [log_pow, log_exp] at hlog; push_cast at hlog; linarith
  have hsinh_ge : ∀ u : ℝ, 0 ≤ u → u ≤ sinh u := fun u hu => by
    have hm : MonotoneOn (fun t : ℝ => sinh t - t) (Ici 0) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) (fun t _ =>
          ((hasDerivAt_sinh_real t).sub (hasDerivAt_id' t)).continuousAt.continuousWithinAt)
        (fun t _ => ((hasDerivAt_sinh_real t).sub (hasDerivAt_id' t)).hasDerivWithinAt)
        (fun t _ => by
          have he := exp_pos t
          have hi : (exp t - 1) ^ 2 * (exp t)⁻¹ = exp t + (exp t)⁻¹ - 2 := by
            field_simp [he.ne']; ring
          rw [cosh_eq, exp_neg]
          linarith [mul_nonneg (sq_nonneg (exp t - 1)) (inv_nonneg.mpr he.le)])
    have hv := hm self_mem_Ici hu hu; simpa using hv
  have hpt_lb : ∀ (u α : ℝ), 0 < u → α ∈ Ioo (0 : ℝ) (1 / 2) → (u ≤ 1 → 0 ≤ spectralRadius u ^ α *
          (sin (α * spectralAngle u) / sin (π * α)) *
          (log (spectralRadius u) +
            spectralAngle u * (cos (α * spectralAngle u) / sin (α * spectralAngle u)) -
            π * (cos (π * α) / sin (π * α))) -
        (2 * log (cosh u)) ^ α * log (2 * log (cosh u))) ∧
      (1 / 4 ≤ u → u ≤ 1 → (1 / 4 : ℝ) ≤ spectralRadius u ^ α *
          (sin (α * spectralAngle u) / sin (π * α)) *
          (log (spectralRadius u) +
            spectralAngle u * (cos (α * spectralAngle u) / sin (α * spectralAngle u)) -
            π * (cos (π * α) / sin (π * α))) -
        (2 * log (cosh u)) ^ α * log (2 * log (cosh u))) ∧
      (1 < u → -(2 * u - 1) ≤ spectralRadius u ^ α * (sin (α * spectralAngle u) / sin (π * α)) *
          (log (spectralRadius u) +
            spectralAngle u * (cos (α * spectralAngle u) / sin (α * spectralAngle u)) -
            π * (cos (π * α) / sin (π * α))) -
        (2 * log (cosh u)) ^ α * log (2 * log (cosh u))) := by
    intro u α hu hα; set R := spectralRadius u; set θ := spectralAngle u
    set T := 2 * log (cosh u); have hθ := spectralAngle_mem_Ioo (u := u)
    have hR_ge_pi : π ≤ R := by
      simp only [R, spectralRadius]
      conv_lhs => rw [← sqrt_sq pi_pos.le]
      exact sqrt_le_sqrt (le_add_of_nonneg_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4)
        (sq_nonneg (log (sinh u)))))
    have hlogR_gt1 : 1 ≤ log R := by
      have : exp 1 ≤ R := by linarith [exp_one_lt_d9, pi_gt_three]
      exact (log_exp 1).symm.le.trans (log_le_log (exp_pos 1) this)
    have hRα_ge1 : 1 ≤ R ^ α := one_le_rpow (by linarith [pi_gt_three]) hα.1.le
    have hcot_diff : 0 < θ * (cos (α * θ) / sin (α * θ)) - π * (cos (π * α) / sin (π * α)) := by
      have hlt : α * θ < π * α := mul_comm α π ▸ mul_lt_mul_of_pos_left hθ.2 hα.1
      have hm := self_mul_cot_strictAnti ⟨mul_pos hα.1 hθ.1, mul_lt_pi (by linarith [hα.2]) hθ⟩
        ⟨mul_pos pi_pos hα.1, pi_mul_lt (by linarith [hα.2])⟩ hlt
      have : α * (π * (cos (π * α) / sin (π * α))) < α * (θ * (cos (α * θ) / sin (α * θ))) := by
        simpa only [mul_assoc, mul_left_comm α π] using hm
      exact sub_pos.mpr (lt_of_mul_lt_mul_left this hα.1.le)
    have hsin_ratio : θ / π ≤ sin (α * θ) / sin (π * α) := by
      have hlt : α * θ < π * α := mul_comm α π ▸ mul_lt_mul_of_pos_left hθ.2 hα.1
      have hm := (self_div_sin_strictMono ⟨mul_pos hα.1 hθ.1, mul_lt_pi (by linarith [hα.2]) hθ⟩
        ⟨mul_pos pi_pos hα.1, pi_mul_lt (by linarith [hα.2])⟩ hlt).le
      have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα.1 (by linarith [hα.2])
      have hst : 0 < sin (α * θ) := sin_pos_of_pos_of_lt_pi (mul_pos hα.1 hθ.1)
          (by nlinarith only [hθ.1, hθ.2, pi_pos, hα.1, hα.2])
      rw [div_le_div_iff₀ hst hsp] at hm; rw [div_le_div_iff₀ pi_pos hsp]
      have : α * (θ * sin (π * α)) ≤ α * (sin (α * θ) * π) := by linarith
      exact le_of_mul_le_mul_left this hα.1
    have hfirst_lb : θ / π ≤ R ^ α * (sin (α * θ) / sin (π * α)) *
        (log R + θ * (cos (α * θ) / sin (α * θ)) - π * (cos (π * α) / sin (π * α))) := by
      calc θ / π = 1 * (θ / π) * 1 := by ring
        _ ≤ R ^ α * (sin (α * θ) / sin (π * α)) * (log R + θ * (cos (α * θ) / sin (α * θ)) -
              π * (cos (π * α) / sin (π * α))) :=
          mul_le_mul (mul_le_mul hRα_ge1 hsin_ratio (div_pos hθ.1 pi_pos).le
            (by linarith)) (by linarith) zero_le_one
            (mul_nonneg (by linarith) ((div_pos hθ.1 pi_pos).le.trans hsin_ratio))
    have hT_pos : 0 < T := mul_pos zero_lt_two (log_cosh_pos hu)
    have hT_le1_nn : u ≤ 1 → T ^ α * log T ≤ 0 := fun hu1 => by
      have hch_le : cosh u ≤ cosh 1 := by
        have hm : MonotoneOn cosh (Ici 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
            (fun t _ => (hasDerivAt_cosh_real t).continuousAt.continuousWithinAt)
            (fun t _ => (hasDerivAt_cosh_real t).hasDerivWithinAt)
            (fun t ht => (sinh_pos_of_pos (by simpa using ht)).le)
        exact hm (mem_Ici.mpr hu.le) (mem_Ici.mpr zero_le_one) hu1
      have hT1 : T ≤ 1 := (mul_le_mul_of_nonneg_left
        (log_le_log (cosh_pos u) hch_le) zero_le_two).trans hcosh1_lt.le
      exact mul_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos hT_pos α).le (log_nonpos hT_pos.le hT1)
    refine ⟨fun hu1 => by linarith [hT_le1_nn hu1, div_pos hθ.1 pi_pos],
      fun hu14 hu1 => ?_, fun hu1 => ?_⟩
    · have hθ_ge : π / 4 ≤ θ := by
        simp only [θ, spectralAngle]
        have hsh : (1 / 4 : ℝ) ≤ sinh u := hu14.trans (hsinh_ge u hu.le)
        have hlog : -1 ≤ 2 * log (sinh u) / π := by
          rw [le_div_iff₀ pi_pos]
          have h1 : log (1 / 4) ≤ log (sinh u) := log_le_log (by norm_num) hsh
          have h2 : log (1 / 4 : ℝ) = -2 * log 2 := by
            rw [one_div, log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
          linarith [log_two_lt_d9, pi_gt_three]
        have hat : -(π / 4) ≤ arctan (2 * log (sinh u) / π) := by
          rw [← arctan_one, ← arctan_neg]; exact arctan_mono hlog
        linarith
      have hdiv : (1 / 4 : ℝ) ≤ θ / π := by rw [div_le_div_iff₀ (by norm_num) pi_pos]; linarith
      linarith [hT_le1_nn hu1]
    · have hT_ub : T ^ α * log T ≤ 2 * u - 1 := by
        rcases le_or_gt T 1 with hT1 | hT1
        · exact (mul_nonpos_of_nonneg_of_nonpos (rpow_pos_of_pos hT_pos α).le
            (log_nonpos hT_pos.le hT1)).trans (by linarith)
        · set s := sqrt T
          have hs1 : 1 ≤ s := by simp only [s]; rw [← sqrt_one]; exact sqrt_le_sqrt hT1.le
          have hs_pos : 0 < s := by linarith
          have hlog_s : 2 * log s ≤ s - s⁻¹ := by
            have hd : ∀ t ∈ Icc (1 : ℝ) s, HasDerivAt (fun w : ℝ => w - w⁻¹ - 2 * log w)
                  ((t - 1) ^ 2 / t ^ 2) t := fun t ht => by
              have htp : 0 < t := by linarith [ht.1]
              exact (((hasDerivAt_id' t).sub (hasDerivAt_inv htp.ne')).sub
                ((hasDerivAt_log htp.ne').const_mul 2)).congr_deriv
                (by field_simp [htp.ne']; ring)
            have hm : MonotoneOn (fun w : ℝ => w - w⁻¹ - 2 * log w) (Icc 1 s) :=
              monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 s)
                (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
                (fun t ht => (hd t (interior_subset ht)).hasDerivWithinAt)
                (fun t _ => by positivity)
            have hv := hm ⟨le_rfl, hs1⟩ ⟨hs1, le_rfl⟩ hs1
            simp only [inv_one, sub_self, log_one, mul_zero] at hv; linarith
          have hsT : T ^ (1 / 2 : ℝ) * log T ≤ T - 1 := by
            rw [← sqrt_eq_rpow]; change s * log T ≤ T - 1
            have hTsq : s ^ 2 = T := sq_sqrt hT_pos.le
            have hlT : log T = 2 * log s := by rw [← hTsq, log_pow]; push_cast; rfl
            rw [hlT]
            calc s * (2 * log s) ≤ s * (s - s⁻¹) := mul_le_mul_of_nonneg_left hlog_s hs_pos.le
              _ = s ^ 2 - 1 := by field_simp [hs_pos.ne']
              _ = T - 1 := by rw [hTsq]
          have hT_lt : T ≤ 2 * u := by
            simp only [T]
            have : cosh u ≤ exp u := by
              rw [cosh_eq]; linarith [exp_le_exp.mpr (show -u ≤ u by linarith)]
            linarith [log_le_log (cosh_pos u) this, log_exp u]
          calc T ^ α * log T ≤ T ^ (1 / 2 : ℝ) * log T := mul_le_mul_of_nonneg_right
                  (rpow_le_rpow_of_exponent_le hT1.le hα.2.le)
                  (log_pos hT1).le
            _ ≤ T - 1 := hsT
            _ ≤ 2 * u - 1 := by linarith
      linarith [div_pos hθ.1 pi_pos]
  intro α₁ hα₁ α₂ hα₂ hlt
  have h1 := integrableOn_normEvenLaplace hα₁.1 (by linarith [hα₁.2]) hlam_pos
  have h2 := integrableOn_normEvenLaplace hα₂.1 (by linarith [hα₂.2]) hlam_pos
  rw [← sub_pos]; unfold normEvenLaplace; rw [← integral_sub h2 h1]
  have hmvt : ∀ u : ℝ, 0 < u → (u ≤ 1 → 0 ≤ normEvenKernel α₂ u - normEvenKernel α₁ u) ∧
      (1 / 4 ≤ u → u ≤ 1 → (α₂ - α₁) * (1 / 4) ≤ normEvenKernel α₂ u - normEvenKernel α₁ u) ∧
      (1 < u → -((α₂ - α₁) * (2 * u - 1)) ≤ normEvenKernel α₂ u - normEvenKernel α₁ u) := by
    intro u hu
    obtain ⟨ξ, hξ, heq⟩ := exists_hasDerivAt_eq_slope (fun β => normEvenKernel β u) _ hlt
      (fun β hβ => (hderiv u β hu ⟨lt_of_lt_of_le hα₁.1 hβ.1,
        by linarith [hβ.2, hα₂.2]⟩).continuousAt.continuousWithinAt)
      (fun β hβ => hderiv u β hu ⟨lt_trans hα₁.1 hβ.1, by linarith [hβ.2, hα₂.2]⟩)
    have hξ' : ξ ∈ Ioo (0 : ℝ) (1 / 2) := ⟨lt_trans hα₁.1 hξ.1, lt_of_lt_of_le hξ.2 hα₂.2⟩
    obtain ⟨hb1, hb2, hb3⟩ := hpt_lb u ξ hu hξ'; have hda : 0 < α₂ - α₁ := sub_pos.mpr hlt
    rw [eq_div_iff hda.ne'] at heq
    exact ⟨fun h => by nlinarith only [hda, heq, hb1 h],
      fun ha hb => by nlinarith only [hda, heq, hb2 ha hb],
      fun h => by nlinarith only [hda, heq, hb3 h]⟩
  set f : ℝ → ℝ := fun u => exp (-(lam * u)) * (normEvenKernel α₂ u - normEvenKernel α₁ u)
  have hf_int : IntegrableOn f (Ioi 0) :=
    (h2.sub h1).congr_fun (fun u _ => (mul_sub _ _ _).symm) measurableSet_Ioi
  have hcongr : ∫ u in Ioi (0 : ℝ), (exp (-(lam * u)) * normEvenKernel α₂ u -
        exp (-(lam * u)) * normEvenKernel α₁ u) = ∫ u in Ioi (0 : ℝ), f u :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ => (mul_sub _ _ _).symm
  rw [hcongr]
  have hsplit : ∫ u in Ioi (0 : ℝ), f u =
      (∫ u in Ioc (0 : ℝ) 1, f u) + (∫ u in Ioi (1 : ℝ), f u) := by
    rw [show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hf_int.mono_set Ioc_subset_Ioi_self) (hf_int.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hftc_exp : ∀ a b : ℝ, a ≤ b → ∫ u in Ioc a b, exp (-(lam * u)) =
        (exp (-(lam * a)) - exp (-(lam * b))) / lam := fun a b hab => by
    rw [← integral_of_le hab]
    have hd : ∀ u : ℝ, HasDerivAt (fun t : ℝ => -(exp (-(lam * t)) / lam))
        (exp (-(lam * u))) u := fun u => by
      exact ((((hasDerivAt_id' u).const_mul lam).fun_neg.exp.div_const lam).neg).congr_deriv
        (by field_simp [hlam_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
      ((continuous_exp.comp (continuous_const.mul continuous_id).neg).intervalIntegrable a b)]
    ring
  have hhead : (α₂ - α₁) * ((exp (-(lam / 4)) - exp (-lam)) / (4 * lam)) ≤
      ∫ u in Ioc (0 : ℝ) 1, f u := by
    have hsub : ∫ u in Ioc (1 / 4 : ℝ) 1, f u ≤ ∫ u in Ioc (0 : ℝ) 1, f u :=
      setIntegral_mono_set (hf_int.mono_set Ioc_subset_Ioi_self)
        (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu =>
          mul_nonneg (exp_pos _).le ((hmvt u hu.1).1 hu.2))
        (Eventually.of_forall fun u hu => ⟨by linarith [hu.1], hu.2⟩)
    refine le_trans ?_ hsub
    have h1 : ∫ u in Ioc (1 / 4 : ℝ) 1,
        ((α₂ - α₁) * (1 / 4)) * exp (-(lam * u)) ≤ ∫ u in Ioc (1 / 4 : ℝ) 1, f u :=
      setIntegral_mono_on
        (((continuous_exp.comp (continuous_const.mul continuous_id').neg).integrableOn_Ioc
          ).const_mul _)
        (hf_int.mono_set fun _ h => lt_trans (by norm_num) h.1) measurableSet_Ioc fun u hu => by
          simp only [f]
          have := mul_le_mul_of_nonneg_left ((hmvt u (by linarith [hu.1])).2.1 hu.1.le hu.2)
            (exp_pos (-(lam * u))).le
          linarith
    rw [integral_const_mul, hftc_exp (1 / 4) 1 (by norm_num)] at h1
    refine le_trans (le_of_eq ?_) h1
    rw [show lam * (1 / 4 : ℝ) = lam / 4 by ring, mul_one]; ring
  have htail_val : ∫ u in Ioi (1 : ℝ), exp (-(lam * u)) * (2 * u - 1) =
      exp (-lam) * (1 / lam + 2 / lam ^ 2) := by
    set F : ℝ → ℝ := fun u => -(exp (-(lam * u)) * ((2 * u - 1) / lam + 2 / lam ^ 2))
    have hdF : ∀ u ∈ Ici (1 : ℝ), HasDerivAt F (exp (-(lam * u)) * (2 * u - 1)) u := fun u _ => by
      simp only [F]
      have h1 : HasDerivAt (fun t : ℝ => exp (-(lam * t))) (exp (-(lam * u)) * (-lam)) u := by
        change HasDerivAt (exp ∘ fun t : ℝ => -(lam * t)) _ u
        exact (HasDerivAt.comp u (hasDerivAt_exp (-(lam * u)))
          ((hasDerivAt_id' u).const_mul lam).fun_neg).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ => (2 * t - 1) / lam + 2 / lam ^ 2) (2 / lam) u := by
        simpa using ((((hasDerivAt_id' u).const_mul 2).sub_const 1).div_const lam).add_const
          (2 / lam ^ 2)
      exact ((h1.fun_mul h2).fun_neg).congr_deriv (by field_simp [hlam_pos.ne']; ring)
    have hlim : Tendsto F atTop (𝓝 0) := by
      have h1 : Tendsto (fun u : ℝ => exp (-u) * u) atTop (𝓝 0) := by
        simpa [mul_comm] using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
      have h2 : Tendsto (fun u : ℝ => exp (-u)) atTop (𝓝 0) := tendsto_exp_neg_atTop_nhds_zero
      have hlin : Tendsto (fun u : ℝ =>
          (2 / lam) * (exp (-u) * u) + (1 / lam + 2 / lam ^ 2) * exp (-u))
          atTop (𝓝 0) := by
        simpa using (h1.const_mul (2 / lam)).add (h2.const_mul (1 / lam + 2 / lam ^ 2))
      refine squeeze_zero_norm' ((eventually_ge_atTop (1 : ℝ)).mono fun u hu => ?_) hlin
      simp only [F, norm_neg, norm_mul, norm_of_nonneg (exp_pos _).le]
      have hnn : 0 ≤ (2 * u - 1) / lam + 2 / lam ^ 2 :=
        add_nonneg (div_nonneg (by linarith) hlam_pos.le) (by positivity)
      rw [norm_of_nonneg hnn]
      have hex : exp (-(lam * u)) ≤ exp (-u) := exp_le_exp.mpr (neg_le_neg
        (le_mul_of_one_le_left (by linarith) (by linarith)))
      calc exp (-(lam * u)) * ((2 * u - 1) / lam + 2 / lam ^ 2)
          ≤ exp (-u) * ((2 * u) / lam + (1 / lam + 2 / lam ^ 2)) := mul_le_mul hex (by
              have : (2 * u - 1) / lam ≤ 2 * u / lam + 1 / lam := by
                rw [← add_div]; exact div_le_div_of_nonneg_right (by linarith) hlam_pos.le
              linarith) hnn (exp_pos _).le
        _ = 2 / lam * (exp (-u) * u) + (1 / lam + 2 / lam ^ 2) * exp (-u) := by ring
    have hi : IntegrableOn (fun u : ℝ => exp (-(lam * u)) * (2 * u - 1)) (Ioi 1) :=
      ((integrableOn_exp_mul_linear hlam_pos (-1) 2).mono_set
        (Ioi_subset_Ioi zero_le_one)).congr_fun (fun _ _ => by dsimp; ring) measurableSet_Ioi
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto
      (hdF 1 self_mem_Ici).continuousAt.continuousWithinAt
      (fun u (hu : 1 < u) => hdF u hu.le) hi hlim
    rw [hftc]; simp only [F, mul_one]; ring
  have htail : -((α₂ - α₁) * (exp (-lam) * (1 / lam + 2 / lam ^ 2))) ≤
      ∫ u in Ioi (1 : ℝ), f u := by
    rw [← htail_val, ← integral_const_mul, ← integral_neg]
    have hi : IntegrableOn (fun u : ℝ => exp (-(lam * u)) * (2 * u - 1)) (Ioi 1) :=
      ((integrableOn_exp_mul_linear hlam_pos (-1) 2).mono_set
        (Ioi_subset_Ioi zero_le_one)).congr_fun (fun u _ => by ring) measurableSet_Ioi
    refine setIntegral_mono_on (hi.const_mul _).neg
      (hf_int.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi fun u (hu : 1 < u) => ?_
    simp only [f]
    have := mul_le_mul_of_nonneg_left ((hmvt u (by linarith)).2.2 hu) (exp_pos (-(lam * u))).le
    linarith
  have hgap : exp (-lam) * (1 / lam + 2 / lam ^ 2) <
      (exp (-(lam / 4)) - exp (-lam)) / (4 * lam) := by
    have he3 : (19 : ℝ) < exp (3 * lam / 4) := by
      have h1 : exp 3 ≤ exp (3 * lam / 4) := exp_le_exp.mpr (by linarith)
      have h2 : (19 : ℝ) < exp 1 ^ 3 := by
        have : (19 : ℝ) < (271 / 100 : ℝ) ^ 3 := by norm_num
        exact this.trans (pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]) (by norm_num)
          (by norm_num))
      rw [← exp_nat_mul] at h2; norm_num at h2; linarith
    have hex_eq : exp (-(lam / 4)) = exp (-lam) * exp (3 * lam / 4) := by
      rw [← exp_add]; congr 1; ring
    have hhalf : 2 / lam ≤ 1 / 2 := by rw [div_le_div_iff₀ hlam_pos zero_lt_two]; linarith
    have hmain : 1 + 2 / lam < (exp (3 * lam / 4) - 1) / 4 := by linarith
    have hm := mul_lt_mul_of_pos_left hmain (div_pos (exp_pos (-lam)) hlam_pos)
    have e1 : exp (-lam) * (1 / lam + 2 / lam ^ 2) =
        exp (-lam) / lam * (1 + 2 / lam) := by field_simp [hlam_pos.ne']
    have e2 : exp (-lam) / lam * ((exp (3 * lam / 4) - 1) / 4) =
        (exp (-(lam / 4)) - exp (-lam)) / (4 * lam) := by
      rw [hex_eq]; field_simp [hlam_pos.ne']
    exact e1.trans_lt (hm.trans_eq e2)
  have hda : 0 < α₂ - α₁ := sub_pos.mpr hlt; linarith [mul_lt_mul_of_pos_left hgap hda]
private lemma normEvenKernel_dom {α u : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hu : 0 < u) :
    |normEvenKernel α u| ≤ (10 + 4 * u) / sin (π * α) + (1 + 2 * u) := by
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  have h1 : 0 < spectralRadius u ^ α * (sin (α * spectralAngle u) / sin (π * α)) :=
    by have h := div_pos (upperSpectralKernel_pos (u := u) hα0 hα1) hsp
       unfold upperSpectralKernel at h; rwa [mul_div_assoc] at h
  have h1u : spectralRadius u ^ α * (sin (α * spectralAngle u) / sin (π * α)) ≤
      (10 + 4 * u) / sin (π * α) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      ((upperSpectralKernel_le_linear hα0 hα1 hu).trans (by linarith)) hsp.le
  have hlc : 0 < 2 * log (cosh u) := mul_pos zero_lt_two (log_cosh_pos hu)
  have h2u : (2 * log (cosh u)) ^ α ≤ 1 + 2 * u := by
    rcases le_or_gt (2 * log (cosh u)) 1 with hle | hgt
    · exact (rpow_le_one hlc.le hle hα0.le).trans (by linarith)
    · have : cosh u ≤ exp u := by
        rw [cosh_eq]; linarith [exp_le_exp.mpr (show -u ≤ u by linarith)]
      have hlu : log (cosh u) ≤ u := (log_le_log (cosh_pos u) this).trans (log_exp u).le
      exact (rpow_le_rpow_of_exponent_le hgt.le hα1.le).trans (by rw [rpow_one]; linarith)
  have h2p : 0 < (2 * log (cosh u)) ^ α := rpow_pos_of_pos hlc α
  unfold normEvenKernel; rw [abs_le]
  exact ⟨by linarith [div_pos (show (0 : ℝ) < 10 + 4 * u by positivity) hsp], by linarith⟩
private lemma continuousOn_normEvenLaplace {lam : ℝ} (hlam : 0 < lam) :
    ContinuousOn (fun α : ℝ => normEvenLaplace α lam) (Ioo 0 1) := by
  rw [isOpen_Ioo.continuousOn_iff]; intro α₀ hα₀; set a : ℝ := α₀ / 2
  set b : ℝ := (α₀ + 1) / 2; have ha0 : 0 < a := by simp [a]; linarith [hα₀.1]
  have hb1 : b < 1 := by simp [b]; linarith [hα₀.2]
  set m : ℝ := min (sin (π * a)) (sin (π * b))
  have hm_pos : 0 < m := lt_min (sin_pi_mul_pos ha0 (by simp [a]; linarith [hα₀.2]))
    (sin_pi_mul_pos (by simp [b]; linarith [hα₀.1]) hb1)
  have hsin_ge : ∀ α ∈ Ioo a b, m ≤ sin (π * α) := fun α hα => by
    rcases le_or_gt α (1 / 2) with hle | hgt
    · exact (min_le_left _ _).trans (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [pi_pos, mul_pos pi_pos ha0])
        ((mul_le_mul_of_nonneg_left hle pi_pos.le).trans_eq (by ring))
        (mul_le_mul_of_nonneg_left hα.1.le pi_pos.le))
    · refine (min_le_right _ _).trans ?_
      rw [← sin_pi_sub (π * α), ← sin_pi_sub (π * b)]
      exact (sin_le_sin_of_le_of_le_pi_div_two
        (by linarith only [pi_pos, pi_mul_lt hb1])
        (by linarith [mul_le_mul_of_nonneg_left hgt.le pi_pos.le])
        (sub_le_sub_left (mul_le_mul_of_nonneg_left hα.2.le pi_pos.le) π))
  have hnhds : Ioo a b ∈ 𝓝 α₀ := Ioo_mem_nhds (by simp [a]; linarith [hα₀.1])
    (by simp [b]; linarith [hα₀.2])
  refine continuousAt_of_dominated
    (bound := fun u => exp (-(lam * u)) * ((10 / m + 1) + (4 / m + 2) * u))
    (eventually_of_mem hnhds fun α hα =>
      (integrableOn_normEvenLaplace (lt_trans ha0 hα.1) (lt_trans hα.2 hb1)
        hlam).aestronglyMeasurable)
    (eventually_of_mem hnhds fun α hα =>
      ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
        rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have hd := normEvenKernel_dom (lt_trans ha0 hα.1) (lt_trans hα.2 hb1) hu
        have hdm : (10 + 4 * u) / sin (π * α) ≤ (10 + 4 * u) / m :=
          div_le_div_of_nonneg_left (by positivity) hm_pos (hsin_ge α hα)
        have heq : (10 + 4 * u) / m + (1 + 2 * u) = (10 / m + 1) + (4 / m + 2) * u := by
          field_simp [hm_pos.ne']; ring
        linarith)
    (integrableOn_exp_mul_linear hlam (10 / m + 1) (4 / m + 2))
    (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
      have hsp : sin (π * α₀) ≠ 0 := (sin_pi_mul_pos hα₀.1 hα₀.2).ne'
      unfold normEvenKernel
      exact continuousAt_const.mul
        (((((hasDerivAt_id' α₀).const_rpow (spectralRadius_pos u)).continuousAt).mul
          (((continuous_sin.continuousAt.comp (continuousAt_id.mul continuousAt_const)).div
            (continuous_sin.continuousAt.comp
              (continuousAt_const.mul continuousAt_id)) hsp))).sub
          (((hasDerivAt_id' α₀).const_rpow (mul_pos zero_lt_two (log_cosh_pos hu))).continuousAt)))
private lemma tendsto_normEvenLaplace_zero {lam : ℝ} (hlam : 0 < lam) :
    Tendsto (fun α : ℝ => normEvenLaplace α lam) (𝓝[>] 0)
      (𝓝 (∫ u in Ioi (0 : ℝ), exp (-(lam * u)) * (spectralAngle u / π - 1))) := by
  have hpt : ∀ u : ℝ, 0 < u → Tendsto (fun α : ℝ => exp (-(lam * u)) * normEvenKernel α u) (𝓝[>] 0)
        (𝓝 (exp (-(lam * u)) * (spectralAngle u / π - 1))) := by
    intro u hu
    have hR : Tendsto (fun α : ℝ => spectralRadius u ^ α) (𝓝[>] 0) (𝓝 1) := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_rpow
        (spectralRadius_pos u)).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hT : Tendsto (fun α : ℝ => (2 * log (cosh u)) ^ α) (𝓝[>] 0) (𝓝 1) := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_rpow
        (mul_pos zero_lt_two (log_cosh_pos hu))).continuousAt.tendsto).mono_left
        nhdsWithin_le_nhds
    have hθ := spectralAngle_mem_Ioo (u := u)
    have hds1 : Tendsto (fun α : ℝ => sin (α * spectralAngle u) / α) (𝓝[>] 0)
        (𝓝 (spectralAngle u)) := by
      have hd : HasDerivAt (fun α : ℝ => sin (α * spectralAngle u)) (spectralAngle u) 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (spectralAngle u)).sin
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hds2 : Tendsto (fun α : ℝ => sin (π * α) / α) (𝓝[>] 0) (𝓝 π) := by
      have hd : HasDerivAt (fun α : ℝ => sin (π * α)) π 0 := by
        simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul π).sin
      simpa [div_eq_inv_mul] using hd.tendsto_slope_zero_right
    have hq : Tendsto (fun α : ℝ => sin (α * spectralAngle u) / sin (π * α))
        (𝓝[>] 0) (𝓝 (spectralAngle u / π)) := (hds1.div hds2 pi_ne_zero).congr'
        (Eventually.mono self_mem_nhdsWithin fun α (hα : 0 < α) => by
          dsimp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hα.ne'])
    unfold normEvenKernel; simpa using tendsto_const_nhds.mul ((hR.mul hq).sub hT)
  have hnhds : Ioo (0 : ℝ) (1 / 4) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (by norm_num)
  refine tendsto_integral_filter_of_dominated_convergence
    (bound := fun u => exp (-(lam * u)) * (21 + 6 * u))
    (eventually_of_mem hnhds fun α hα =>
      (integrableOn_normEvenLaplace hα.1 (by linarith [hα.2]) hlam).aestronglyMeasurable)
    (eventually_of_mem hnhds fun α hα =>
      ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) => by
        rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_eq_abs]
        refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
        have hsin_ge : 2 * α ≤ sin (π * α) := by
          have := mul_le_sin (mul_pos pi_pos hα.1).le (by nlinarith only [pi_pos, hα.2])
          have heq : 2 / π * (π * α) = 2 * α := by field_simp [pi_ne_zero]
          rwa [heq] at this
        have hsp : 0 < sin (π * α) := by linarith [hα.1]
        have hq_ub : sin (α * spectralAngle u) / sin (π * α) ≤ 2 := by
          rw [div_le_iff₀ hsp]
          calc sin (α * spectralAngle u)
              ≤ α * spectralAngle u := sin_le (mul_pos hα.1 spectralAngle_mem_Ioo.1).le
            _ ≤ α * 4 := mul_le_mul_of_nonneg_left
                (spectralAngle_mem_Ioo.2.le.trans pi_lt_four.le) hα.1.le
            _ ≤ 2 * sin (π * α) := by linarith
        have hq_pos : 0 < sin (α * spectralAngle u) / sin (π * α) :=
          div_pos (sin_pos_of_pos_of_lt_pi (mul_pos hα.1 (spectralAngle_mem_Ioo (u := u)).1)
            (mul_lt_pi (by linarith [hα.2]) (spectralAngle_mem_Ioo (u := u)))) hsp
        have hlc : 0 < 2 * log (cosh u) := mul_pos zero_lt_two (log_cosh_pos hu)
        have h2_ub : (2 * log (cosh u)) ^ α ≤ 1 + 2 * u := by
          rcases le_or_gt (2 * log (cosh u)) 1 with hle | hgt
          · exact (rpow_le_one hlc.le hle hα.1.le).trans (by linarith)
          · have : cosh u ≤ exp u := by
              rw [cosh_eq]; linarith [exp_le_exp.mpr (show -u ≤ u by linarith)]
            have hlu : log (cosh u) ≤ u := (log_le_log (cosh_pos u) this).trans (log_exp u).le
            have hα1 : α ≤ 1 := by linarith [hα.2]
            exact (rpow_le_rpow_of_exponent_le hgt.le hα1).trans (by rw [rpow_one]; linarith)
        have h1_pos : 0 < spectralRadius u ^ α * (sin (α * spectralAngle u) / sin (π * α)) :=
          mul_pos (rpow_pos_of_pos (spectralRadius_pos u) α) hq_pos
        have h2_pos : 0 < (2 * log (cosh u)) ^ α := rpow_pos_of_pos hlc α
        have hα1 : α < 1 := by linarith [hα.2]
        have h1_ub : spectralRadius u ^ α *
            (sin (α * spectralAngle u) / sin (π * α)) ≤ 20 + 4 * u := by
          rcases lt_or_ge (sinh u) 1 with hsh1 | hsh1
          · set s := -(2 * log (sinh u))
            have hs0 : 0 < s := by simp only [s]; linarith [log_neg (sinh_pos_of_pos hu) hsh1]
            rcases le_or_gt π s with hps | hps
            · have hr2 : spectralRadius u ≤ 2 * s := sqrt_le_iff.mpr ⟨by positivity,
                by rw [show 4 * log (sinh u) ^ 2 = s ^ 2 by simp only [s]; ring]
                   nlinarith only [hps, pi_pos]⟩
              have hth : spectralAngle u ≤ π / s := by
                rw [spectralAngle_eq_arctan_inv hu hsh1, show 2 * -log (sinh u) = s by simp [s]]
                exact arctan_le_self_nonneg (by positivity)
              have hθ := spectralAngle_mem_Ioo (u := u); rw [← mul_div_assoc, div_le_iff₀ hsp]
              calc spectralRadius u ^ α * sin (α * spectralAngle u)
                  ≤ (2 * s) ^ (1 : ℝ) * (α * (π / s)) := mul_le_mul
                    ((rpow_le_rpow (spectralRadius_pos u).le hr2 hα.1.le).trans
                      (rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three]) hα1.le))
                    ((sin_le (mul_pos hα.1 hθ.1).le).trans (mul_le_mul_of_nonneg_left hth hα.1.le))
                    (sin_pos_of_pos_of_lt_pi (mul_pos hα.1 hθ.1)
                      (mul_lt_pi (by linarith [hα.2]) hθ)).le (by positivity)
                _ = π * (2 * α) := by rw [rpow_one]; field_simp [hs0.ne']
                _ ≤ (20 + 4 * u) * sin (π * α) := mul_le_mul
                    (by linarith [pi_lt_four]) hsin_ge (by linarith [hα.1]) (by positivity)
            · have hRu : spectralRadius u ≤ 2 * π := sqrt_le_iff.mpr ⟨by positivity,
                by rw [show 4 * log (sinh u) ^ 2 = s ^ 2 by simp only [s]; ring]
                   nlinarith [pi_pos]⟩
              calc _ ≤ 2 * π * 2 := mul_le_mul
                    ((rpow_le_rpow (spectralRadius_pos u).le hRu hα.1.le).trans
                      ((rpow_le_rpow_of_exponent_le (by linarith [pi_gt_three])
                        hα1.le).trans_eq (rpow_one _))) hq_ub hq_pos.le (by positivity)
                _ ≤ 20 + 4 * u := by linarith [pi_lt_four]
          · have hlu : log (sinh u) ≤ u := (log_le_log (sinh_pos_of_pos hu)
              (by rw [sinh_eq]; linarith [exp_pos (-u), exp_pos u])).trans_eq
              (log_exp u)
            have hRu : spectralRadius u ≤ 2 * u + π := sqrt_le_iff.mpr
              ⟨by linarith [pi_pos], by nlinarith only [hlu, log_nonneg hsh1, pi_pos]⟩
            calc _ ≤ (1 + spectralRadius u) * 2 := mul_le_mul
                  (((rpow_le_rpow (spectralRadius_pos u).le (by linarith) hα.1.le).trans
                    (rpow_le_rpow_of_exponent_le (by linarith [spectralRadius_pos u])
                      hα1.le)).trans_eq (rpow_one _)) hq_ub hq_pos.le
                  (by linarith [spectralRadius_pos u])
              _ ≤ 20 + 4 * u := by linarith [pi_lt_four]
        unfold normEvenKernel; rw [abs_le]; exact ⟨by linarith, by linarith⟩)
    (integrableOn_exp_mul_linear hlam 21 6)
    (ae_restrict_of_forall_mem measurableSet_Ioi hpt)
private lemma even_gammaMoment_sign_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    (0 < gammaMoment α (2 * n) ↔ normEvenLaplace α (4 * (n : ℝ)) < 0) ∧
      (gammaMoment α (2 * n) = 0 ↔ normEvenLaplace α (4 * (n : ℝ)) = 0) ∧
      (gammaMoment α (2 * n) < 0 ↔ 0 < normEvenLaplace α (4 * (n : ℝ))) := by
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  have hpref : 0 < 2 ^ (1 - α) * Gamma (1 - α) / (π * α) * sin (π * α) :=
    mul_pos (div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _)
      (Gamma_pos_of_pos (by linarith))) (mul_pos pi_pos hα0)) hsp
  have heq : gammaMoment α (2 * n) = -(2 ^ (1 - α) * Gamma (1 - α) / (π * α) * sin (π * α)) *
        normEvenLaplace α (4 * (n : ℝ)) := by
    rw [even_gammaMoment_eq_laplace hα0 hα1 hn, evenSpectralLaplace_eq_sin_mul hα0 hα1]; ring
  rw [heq]
  exact ⟨⟨fun h => by nlinarith, fun h => by nlinarith⟩,
    by rw [neg_mul, neg_eq_zero, mul_eq_zero, or_iff_right hpref.ne'],
    ⟨fun h => by nlinarith, fun h => by nlinarith⟩⟩

/-- For every integer `n ≥ 1`, `evenThreshold n` is the unique sign-change threshold of
`M_{2n}(α)` in `(0, 1)`: it lies strictly in `(0, 1 / 2)`, satisfies
`M_{2n}(evenThreshold n) = 0`, with `M_{2n}(α) > 0` for `0 < α < evenThreshold n` and
`M_{2n}(α) < 0` for `evenThreshold n < α < 1`. -/
theorem even_mode_unique_threshold {n : ℕ} (hn : 1 ≤ n) :
    0 < evenThreshold n ∧ evenThreshold n < 1 / 2 ∧ gammaMoment (evenThreshold n) (2 * n) = 0 ∧
      (∀ α : ℝ, 0 < α → α < evenThreshold n → 0 < gammaMoment α (2 * n)) ∧
      (∀ α : ℝ, evenThreshold n < α → α < 1 → gammaMoment α (2 * n) < 0) ∧
      (∀ α : ℝ, 0 < α → α < 1 → gammaMoment α (2 * n) = 0 → α = evenThreshold n) := by
  set lam : ℝ := 4 * (n : ℝ)
  have hlam4 : 4 ≤ lam := by
    simp only [lam]; have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn; linarith
  have hlam_pos : 0 < lam := by linarith
  have hmono := normEvenLaplace_strictMono_alpha hlam4
  have hcont := continuousOn_normEvenLaplace hlam_pos
  have hlim0_neg : ∫ u in Ioi (0 : ℝ), exp (-(lam * u)) * (spectralAngle u / π - 1) < 0 := by
    have hneg_eq : ∫ u in Ioi (0 : ℝ), exp (-(lam * u)) * (spectralAngle u / π - 1) =
        -(∫ u in Ioi (0 : ℝ), exp (-(lam * u)) * (1 - spectralAngle u / π)) := by
      rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
    rw [hneg_eq, neg_lt_zero]
    have hca : ContinuousOn (fun u : ℝ => 1 - spectralAngle u / π) (Ioi 0) :=
      continuousOn_const.sub ((continuousOn_const.add (Real.continuous_arctan.comp_continuousOn
          ((continuousOn_const.mul (Real.continuousOn_log.comp
            continuous_sinh.continuousOn fun u (hu : 0 < u) =>
              (sinh_pos_of_pos hu).ne')).div_const _))).div_const _)
    have hint : IntegrableOn
        (fun u : ℝ => exp (-(lam * u)) * (1 - spectralAngle u / π)) (Ioi 0) := by
      refine ((integrableOn_exp_mul_Ioi (by linarith : -lam < 0) 0).congr_fun
        (fun u _ => by ring) measurableSet_Ioi).mono'
        (((continuous_exp.comp (continuous_const.mul continuous_id').neg).continuousOn.mul
          hca).aestronglyMeasurable
          measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => ?_)
      have hθ := spectralAngle_mem_Ioo (u := u)
      have h0 : 0 < 1 - spectralAngle u / π := sub_pos.mpr ((div_lt_one pi_pos).mpr hθ.2)
      have h1 : 1 - spectralAngle u / π ≤ 1 := sub_le_self _ (div_pos hθ.1 pi_pos).le
      rw [norm_mul, norm_of_nonneg (exp_pos _).le, norm_of_nonneg h0.le]
      exact (mul_le_of_le_one_right (exp_pos _).le h1).trans_eq (by ring_nf)
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ =>
        mul_nonneg (exp_pos _).le
          (sub_pos.mpr ((div_lt_one pi_pos).mpr spectralAngle_mem_Ioo.2)).le) hint]
    have hsub : Ioo (0 : ℝ) 1 ⊆ Function.support
        (fun u : ℝ => exp (-(lam * u)) * (1 - spectralAngle u / π)) ∩ Ioi 0 :=
      fun u hu => ⟨(mul_pos (exp_pos _)
        (sub_pos.mpr ((div_lt_one pi_pos).mpr spectralAngle_mem_Ioo.2))).ne', hu.1⟩
    exact lt_of_lt_of_le (by simp [Real.volume_Ioo]) (measure_mono hsub)
  have hex_lo : ∃ a ∈ Ioo (0 : ℝ) (1 / 2), normEvenLaplace a lam < 0 := by
    have hev := ((tendsto_normEvenLaplace_zero hlam_pos).eventually
      (gt_mem_nhds hlim0_neg)).and (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 2))
    obtain ⟨a, ha1, ha2⟩ := hev.exists; exact ⟨a, ha2, ha1⟩
  obtain ⟨a, ha, hKa⟩ := hex_lo
  have hKhalf : 0 < normEvenLaplace (1 / 2) lam :=
    ((even_gammaMoment_sign_iff (by norm_num) (by norm_num) hn).2.2).mp
      ((evenSpectralDiff_pos_of_half_le le_rfl (by norm_num)).2.2 n hn)
  have hivt : (0 : ℝ) ∈ (fun α => normEvenLaplace α lam) '' Icc a (1 / 2) :=
    intermediate_value_Icc ha.2.le
      (hcont.mono fun α hα => ⟨lt_of_lt_of_le ha.1 hα.1, by linarith [hα.2]⟩)
      ⟨hKa.le, hKhalf.le⟩
  obtain ⟨α₀, hα₀_mem, hK0⟩ := hivt; have hα₀_pos : 0 < α₀ := lt_of_lt_of_le ha.1 hα₀_mem.1
  have hα₀_half : α₀ < 1 / 2 := lt_of_le_of_ne hα₀_mem.2 fun heq => by rw [heq] at hK0; linarith
  have hM_pos : ∀ α : ℝ, 0 < α → α < α₀ → 0 < gammaMoment α (2 * n) := fun α h0 hlt =>
    ((even_gammaMoment_sign_iff h0 (by linarith) hn).1).mpr
      (hK0 ▸ hmono ⟨h0, by linarith⟩ ⟨hα₀_pos, hα₀_half.le⟩ hlt)
  have hM_neg : ∀ α : ℝ, α₀ < α → α < 1 → gammaMoment α (2 * n) < 0 := fun α hgt h1 => by
    rcases le_or_gt α (1 / 2) with hle | hgt2
    · exact ((even_gammaMoment_sign_iff (lt_trans hα₀_pos hgt) h1 hn).2.2).mpr
        (hK0 ▸ hmono ⟨hα₀_pos, hα₀_half.le⟩ ⟨lt_trans hα₀_pos hgt, hle⟩ hgt)
    · exact (evenSpectralDiff_pos_of_half_le hgt2.le h1).2.2 n hn
  have hM_zero : gammaMoment α₀ (2 * n) = 0 :=
    ((even_gammaMoment_sign_iff hα₀_pos (by linarith) hn).2.1).mpr hK0
  have hset : {α : ℝ | 0 < α ∧ α < 1 ∧ gammaMoment α (2 * n) ≤ 0} = Ico α₀ 1 := by
    ext α
    change (0 < α ∧ α < 1 ∧ gammaMoment α (2 * n) ≤ 0) ↔ α ∈ Ico α₀ 1; rw [mem_Ico]
    constructor
    · rintro ⟨h0, h1, hle⟩
      refine ⟨?_, h1⟩
      by_contra hlt
      linarith [hM_pos α h0 (lt_of_not_ge hlt)]
    · rintro ⟨hge, h1⟩
      refine ⟨lt_of_lt_of_le hα₀_pos hge, h1, ?_⟩
      rcases eq_or_lt_of_le hge with rfl | hgt
      · exact hM_zero.le
      · exact (hM_neg α hgt h1).le
  have heq_th : evenThreshold n = α₀ := by
    unfold evenThreshold; rw [hset]; exact csInf_Ico (by linarith : α₀ < 1)
  rw [heq_th]
  refine ⟨hα₀_pos, hα₀_half, hM_zero, hM_pos, hM_neg, fun α h0 h1 hz => ?_⟩
  rcases lt_trichotomy α α₀ with hlt | rfl | hgt
  · linarith [hM_pos α h0 hlt]
  · rfl
  · linarith [hM_neg α hgt h1]

/-- The even-mode thresholds form a strictly decreasing sequence in `(0, 1 / 2)`:
for all integers `1 ≤ n < m`, `0 < evenThreshold m < evenThreshold n < 1 / 2`. -/
theorem evenThreshold_strictAnti {n m : ℕ} (hn : 1 ≤ n) (hnm : n < m) :
    0 < evenThreshold m ∧ evenThreshold m < evenThreshold n ∧ evenThreshold n < 1 / 2 := by
  obtain ⟨hn0, hnh, hnz, _, _, _⟩ := even_mode_unique_threshold hn
  obtain ⟨hm0, _, hmz, hmp, _, _⟩ := even_mode_unique_threshold (show 1 ≤ m by omega)
  have hlt_mom : gammaMoment (evenThreshold n) (2 * m) < 0 :=
    even_gammaMoment_hierarchy hn0 (by linarith) hn hnm hnz.le
  refine ⟨hm0, ?_, hnh⟩
  by_contra hge
  rcases eq_or_lt_of_le (le_of_not_gt hge) with heq | hgt
  · rw [heq] at hlt_mom; linarith
  · linarith [hmp (evenThreshold n) hn0 hgt]
private noncomputable def sqrtBinom : ℕ → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | j + 2 => (2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 4) * sqrtBinom (j + 1)
private lemma sqrtBinom_pos (j : ℕ) : 0 < sqrtBinom j := by
  induction j with
  | zero => simp [sqrtBinom]
  | succ k ih =>
    cases k with
    | zero => simp [sqrtBinom]
    | succ m => simp only [sqrtBinom]; exact mul_pos (by positivity) ih
private lemma sqrtBinom_le_inv (j : ℕ) : sqrtBinom j ≤ 1 / ((j : ℝ) + 1) := by
  induction j with
  | zero => simp [sqrtBinom]
  | succ k ih =>
    cases k with
    | zero => norm_num [sqrtBinom]
    | succ m =>
      simp only [sqrtBinom]
      have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      calc (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 4) * sqrtBinom (m + 1)
          ≤ (2 * (m : ℝ) + 1) / (2 * (m : ℝ) + 4) * (1 / (((m + 1 : ℕ) : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
        _ ≤ 1 / (((m + 2 : ℕ) : ℝ) + 1) := by
            push_cast; rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith
private lemma hasSum_sqrt_one_sub {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    HasSum (fun j : ℕ => sqrtBinom (j + 1) * t ^ (j + 1)) (1 - sqrt (1 - t)) := by
  let b : ℕ → ℝ := fun j => 2 * ((j + 1 : ℕ) : ℝ) * sqrtBinom (j + 1)
  have hb0 : b 0 = 1 := by norm_num [b, sqrtBinom]
  have hbrec : ∀ j : ℕ, (2 * (j : ℝ) + 2) * b (j + 1) = (2 * (j : ℝ) + 1) * b j := fun j => by
    simp only [b, sqrtBinom]; push_cast
    have hd : (0 : ℝ) < 2 * (j : ℝ) + 4 := by positivity
    field_simp [hd.ne']; ring
  have hb_pos : ∀ j : ℕ, 0 < b j := fun j => mul_pos (by positivity) (sqrtBinom_pos (j + 1))
  have hb_le1 : ∀ j : ℕ, b j ≤ 1 := by
    intro j; induction j with
    | zero => exact hb0.le
    | succ k ih =>
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k; have hr := hbrec k
      have : b (k + 1) ≤ b k := by
        have : (2 * (k : ℝ) + 1) * b k ≤ (2 * (k : ℝ) + 2) * b k :=
          mul_le_mul_of_nonneg_right (by linarith) (hb_pos k).le
        nlinarith
      exact this.trans ih
  let R : ℕ → ℝ → ℝ := fun N x =>
    1 - sqrt (1 - x) * ∑ j ∈ range N, b j * x ^ j
  have hR_deriv : ∀ (N : ℕ), 1 ≤ N → ∀ x ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (R N) ((2 * ((N - 1 : ℕ) : ℝ) + 1) * b (N - 1) * x ^ (N - 1) /
        (2 * sqrt (1 - x))) x := by
    intro N hN x hx; obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2; have hsq : 0 < sqrt (1 - x) := sqrt_pos.mpr h1x
    have hd1 : HasDerivAt (fun y : ℝ => sqrt (1 - y)) (-1 / (2 * sqrt (1 - x))) x := by
      exact (((hasDerivAt_id' x).const_sub 1).sqrt h1x.ne').congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => ∑ j ∈ range (M + 1), b j * y ^ j)
        (∑ j ∈ range M, b (j + 1) * (((j + 1 : ℕ) : ℝ) * x ^ j)) x := by
      have hsum : HasDerivAt (fun y : ℝ => ∑ j ∈ range (M + 1), b j * y ^ j)
          (∑ j ∈ range (M + 1), b j * ((j : ℝ) * x ^ (j - 1))) x :=
        HasDerivAt.fun_sum fun j _ => by
          cases j with
          | zero => simpa using hasDerivAt_const x (b 0)
          | succ k => simpa using (hasDerivAt_pow (k + 1) x).const_mul (b (k + 1))
      convert hsum using 1
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero, Nat.add_sub_cancel]
    have htel : ∀ m : ℕ, (∑ j ∈ range (m + 1), b j * x ^ j) -
        2 * (1 - x) * (∑ j ∈ range m, b (j + 1) * (((j + 1 : ℕ) : ℝ) * x ^ j)) =
        (2 * (m : ℝ) + 1) * b m * x ^ m := fun m => by
      induction m with
      | zero => simp
      | succ K ih =>
        rw [sum_range_succ (fun j => b j * x ^ j) (K + 1),
          sum_range_succ (fun j => b (j + 1) * (((j + 1 : ℕ) : ℝ) * x ^ j)) K]
        have hbr := hbrec K
        calc (∑ j ∈ range (K + 1), b j * x ^ j + b (K + 1) * x ^ (K + 1)) -
              2 * (1 - x) * (∑ j ∈ range K, b (j + 1) * (((j + 1 : ℕ) : ℝ) * x ^ j) +
                b (K + 1) * (((K + 1 : ℕ) : ℝ) * x ^ K))
            = ((∑ j ∈ range (K + 1), b j * x ^ j) -
                2 * (1 - x) * ∑ j ∈ range K, b (j + 1) * (((j + 1 : ℕ) : ℝ) * x ^ j)) -
              2 * ((K + 1 : ℕ) : ℝ) * b (K + 1) * x ^ K +
              (2 * ((K + 1 : ℕ) : ℝ) + 1) * b (K + 1) * x ^ (K + 1) := by rw [pow_succ]; ring
          _ = (2 * ((K + 1 : ℕ) : ℝ) + 1) * b (K + 1) * x ^ (K + 1) := by
              rw [ih]; push_cast at hbr ⊢; linear_combination -x ^ K * hbr
    simp only [R]
    refine ((hd1.fun_mul hd2).const_sub 1).congr_deriv ?_
    have hsq2 : sqrt (1 - x) ^ 2 = 1 - x := sq_sqrt h1x.le; have htM := htel M
    rw [show M + 1 - 1 = M from Nat.add_sub_cancel M 1]
    field_simp [hsq.ne']; rw [hsq2]; simp only [mul_assoc] at htM ⊢; linear_combination htM
  have hR_bounds : ∀ (N : ℕ), 1 ≤ N → ∀ x ∈ Icc (0 : ℝ) t,
      0 ≤ R N x ∧ R N x ≤ x ^ N / sqrt (1 - t) := by
    intro N hN x hx; obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    have hR0 : R (M + 1) 0 = 0 := by
      simp only [R, sub_zero, sqrt_one, Finset.sum_range_succ',
        pow_succ, mul_zero, Finset.sum_const_zero, zero_add, hb0, pow_zero, mul_one, sub_self]
    have hm1 : MonotoneOn (R (M + 1)) (Icc 0 x) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) (fun y hy => by
          simp only [R]
          exact (continuous_const.sub ((continuous_const.sub continuous_id).sqrt.mul
            (continuous_finsetSum _ fun j _ =>
              continuous_const.mul (continuous_pow j)))).continuousAt.continuousWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (hR_deriv (M + 1) (by omega) y
            ⟨hy.1, lt_of_lt_of_le hy.2 (hx.2.trans ht1.le)⟩).hasDerivWithinAt)
        (fun y hy => by
          have hy' : y ∈ Ioo 0 x := by rwa [interior_Icc] at hy
          have h1y : 0 < 1 - y := by linarith [hy'.2, hx.2]
          simp only [Nat.add_sub_cancel]
          exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hb_pos M).le)
            (pow_nonneg hy'.1.le M)) (by positivity))
    have hnn : 0 ≤ R (M + 1) x := by
      have := hm1 ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1; rwa [hR0] at this
    have hub_fn : MonotoneOn (fun y : ℝ => y ^ (M + 1) / sqrt (1 - t) - R (M + 1) y)
        (Icc 0 x) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
        (fun y _ => (((continuous_pow (M + 1)).div_const _).sub
          (continuous_const.sub ((continuous_const.sub continuous_id).sqrt.mul
            (continuous_finsetSum _ fun j _ =>
              continuous_const.mul (continuous_pow j))))).continuousAt.continuousWithinAt)
        (fun y hy => by
          rw [interior_Icc] at hy
          exact (((hasDerivAt_pow (M + 1) y).div_const _).sub (hR_deriv (M + 1) (by omega) y
              ⟨hy.1, lt_of_lt_of_le hy.2 (hx.2.trans ht1.le)⟩)).hasDerivWithinAt)
        (fun y hy => by
          have hy' : y ∈ Ioo 0 x := by rwa [interior_Icc] at hy
          simp only [Nat.add_sub_cancel]
          refine sub_nonneg.mpr ?_
          have hsq_le : sqrt (1 - t) ≤ sqrt (1 - y) := sqrt_le_sqrt (by linarith [hy'.2, hx.2])
          have hcoef : (2 * (M : ℝ) + 1) * b M ≤ 2 * ((M + 1 : ℕ) : ℝ) := by
            push_cast
            calc (2 * (M : ℝ) + 1) * b M ≤ (2 * (M : ℝ) + 1) * 1 :=
                  mul_le_mul_of_nonneg_left (hb_le1 M) (by positivity)
              _ ≤ 2 * ((M : ℝ) + 1) := by linarith
          rw [div_le_div_iff₀ (mul_pos zero_lt_two (sqrt_pos.mpr (by linarith [hy'.2, hx.2])))
            (sqrt_pos.mpr (sub_pos.mpr ht1))]
          have : (2 * (M : ℝ) + 1) * b M * y ^ M * sqrt (1 - t) ≤
              (2 * ((M + 1 : ℕ) : ℝ)) * y ^ M * sqrt (1 - y) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hcoef (pow_nonneg hy'.1.le M)) hsq_le
              (sqrt_pos.mpr (sub_pos.mpr ht1)).le
              (mul_nonneg (by positivity) (pow_nonneg hy'.1.le M))
          push_cast at this ⊢; linarith)
    have hv2 := hub_fn ⟨le_rfl, hx.1⟩ ⟨hx.1, le_rfl⟩ hx.1
    dsimp only at hv2
    rw [zero_pow (Nat.succ_ne_zero M), zero_div, hR0, sub_zero, sub_nonneg] at hv2; exact ⟨hnn, hv2⟩
  rw [hasSum_iff_tendsto_nat_of_nonneg fun j =>
    mul_nonneg (sqrtBinom_pos (j + 1)).le (pow_nonneg ht0 _)]
  let S : ℕ → ℝ → ℝ := fun N x =>
    1 - sqrt (1 - x) - ∑ j ∈ range N, sqrtBinom (j + 1) * x ^ (j + 1)
  have hS_deriv : ∀ (N : ℕ) (x : ℝ), x ∈ Ioo (0 : ℝ) 1 →
      HasDerivAt (S N) (R N x / (2 * sqrt (1 - x))) x := fun N x hx => by
    have h1x : 0 < 1 - x := sub_pos.mpr hx.2
    have hd1 : HasDerivAt (fun y : ℝ => 1 - sqrt (1 - y)) (1 / (2 * sqrt (1 - x))) x := by
      exact ((((hasDerivAt_id' x).const_sub 1).sqrt h1x.ne').const_sub 1).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun y : ℝ => ∑ j ∈ range N, sqrtBinom (j + 1) * y ^ (j + 1))
        (∑ j ∈ range N, b j * x ^ j / 2) x := by
      refine HasDerivAt.fun_sum fun j _ => ?_
      exact ((hasDerivAt_pow (j + 1) x).const_mul (sqrtBinom (j + 1))).congr_deriv
        (by dsimp only [b]; push_cast; ring)
    refine (hd1.sub hd2).congr_deriv ?_
    simp only [R]
    have hsq := sqrt_pos.mpr h1x; rw [← Finset.sum_div]; field_simp [hsq.ne']
  have hS_bd : ∀ N : ℕ, 1 ≤ N → 0 ≤ S N t ∧ S N t ≤ t ^ (N + 1) / (2 * (1 - t)) := by
    intro N hN
    have hS0 : S N 0 = 0 := by simp [S]
    have hS_cont : ContinuousOn (S N) (Icc 0 t) :=
      ((continuous_const.sub (continuous_const.sub continuous_id).sqrt).sub
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow _))).continuousOn
    have hm1 : MonotoneOn (S N) (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t) hS_cont (fun x hx => by
          rw [interior_Icc] at hx; exact (hS_deriv N x ⟨hx.1, lt_trans hx.2 ht1⟩).hasDerivWithinAt)
        (fun x hx => by
          have hx' := interior_subset hx
          exact div_nonneg (hR_bounds N hN x hx').1
            (mul_pos zero_lt_two (sqrt_pos.mpr (by linarith [hx'.2]))).le)
    have hm2 : MonotoneOn (fun x : ℝ => x ^ (N + 1) / (2 * (1 - t)) - S N x) (Icc 0 t) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
        (((continuous_pow (N + 1)).div_const _).continuousOn.sub hS_cont)
        (fun x hx => by
          rw [interior_Icc] at hx
          exact (((hasDerivAt_pow (N + 1) x).div_const _).sub
            (hS_deriv N x ⟨hx.1, lt_trans hx.2 ht1⟩)).hasDerivWithinAt)
        (fun x hx => by
          have hx' : x ∈ Ioo 0 t := by rwa [interior_Icc] at hx
          refine sub_nonneg.mpr ?_
          have hR := (hR_bounds N hN x ⟨hx'.1.le, hx'.2.le⟩).2
          have hsq : sqrt (1 - t) ≤ sqrt (1 - x) := sqrt_le_sqrt (by linarith [hx'.2])
          have h1t : 0 < 1 - t := sub_pos.mpr ht1
          calc R N x / (2 * sqrt (1 - x)) ≤ (x ^ N / sqrt (1 - t)) / (2 * sqrt (1 - t)) :=
                div_le_div₀ (div_nonneg (pow_nonneg hx'.1.le N) (sqrt_nonneg _)) hR
                  (mul_pos zero_lt_two (sqrt_pos.mpr h1t)) (by linarith)
            _ = x ^ N / (2 * (1 - t)) := by
                rw [div_div, show sqrt (1 - t) * (2 * sqrt (1 - t)) =
                  2 * sqrt (1 - t) ^ 2 by ring, sq_sqrt h1t.le]
            _ ≤ ((N + 1 : ℕ) : ℝ) * x ^ N / (2 * (1 - t)) := div_le_div_of_nonneg_right
                  (le_mul_of_one_le_left (pow_nonneg hx'.1.le N)
                    (by exact_mod_cast (by omega : 1 ≤ N + 1))) (by positivity))
    have hv1 := hm1 ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0; have hv2 := hm2 ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    simp only [hS0, zero_pow (Nat.succ_ne_zero N), zero_div, sub_zero] at hv1 hv2
    exact ⟨hv1, by linarith⟩
  have hzero : Tendsto (fun N : ℕ => S N t) atTop (𝓝 0) :=
    squeeze_zero_norm' ((eventually_ge_atTop 1).mono fun N hN =>
      (norm_of_nonneg (hS_bd N hN).1).trans_le (hS_bd N hN).2)
      (by
        have hp := ((tendsto_pow_atTop_nhds_zero_of_lt_one ht0 ht1).comp
          (tendsto_add_atTop_nat 1)).div_const (2 * (1 - t))
        rw [zero_div] at hp; exact hp)
  have := (tendsto_const_nhds (x := 1 - sqrt (1 - t))).sub hzero; simpa [S] using this
private lemma mellin_pow_log_integral {α b : ℝ} (hα0 : 0 < α) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ => t ^ (b - 1) * (-log t) ^ (α - 1)) (Ioo 0 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, t ^ (b - 1) * (-log t) ^ (α - 1) = Gamma α * b ^ (-α) := by
  have hg := integral_rpow_mul_exp_neg_mul_rpow (b := b) one_pos (by linarith : -1 < α - 1) hb
  have hval : b ^ (-(α - 1 + 1) / 1) * (1 / 1) * Gamma ((α - 1 + 1) / 1) = Gamma α * b ^ (-α) := by
    have : α - 1 + 1 = α := by ring
    rw [this, div_one, div_one, div_one, mul_one, mul_comm]
  rw [hval] at hg
  have hpos : 0 < Gamma α * b ^ (-α) := mul_pos (Gamma_pos_of_pos hα0) (rpow_pos_of_pos hb _)
  have hi_u : IntegrableOn (fun u : ℝ => u ^ (α - 1) * exp (-b * u ^ (1 : ℝ))) (Ioi 0) := by
    by_contra hni; rw [integral_undef hni] at hg; exact hpos.ne' hg.symm
  have him : MapsTo (fun u : ℝ => exp (-u)) (Ioi 0) (Ioo 0 1) :=
    fun u (hu : 0 < u) => ⟨exp_pos _, exp_lt_one_iff.mpr (by linarith)⟩
  have hbij : (fun u : ℝ => exp (-u)) '' Ioi (0 : ℝ) = Ioo 0 1 := by
    ext t; simp only [mem_image, mem_Ioi, mem_Ioo]
    constructor
    · rintro ⟨u, hu, rfl⟩; exact him hu
    · rintro ⟨ht0, ht1⟩
      exact ⟨-log t, neg_pos.mpr (log_neg ht0 ht1), by rw [neg_neg, exp_log ht0]⟩
  set g : ℝ → ℝ := fun t => t ^ (b - 1) * (-log t) ^ (α - 1)
  have hpull : ∀ u : ℝ, 0 < u →
      |(-exp (-u))| • g (exp (-u)) = u ^ (α - 1) * exp (-b * u ^ (1 : ℝ)) := fun u hu => by
    simp only [g, abs_neg, abs_of_pos (exp_pos _), smul_eq_mul, log_exp, neg_neg, rpow_one]
    rw [← exp_mul]
    have : exp (-u) * exp (-u * (b - 1)) = exp (-b * u) := by rw [← exp_add]; congr 1; ring
    rw [← mul_assoc, this, mul_comm]
  have hderiv : ∀ u ∈ Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ => exp (-x)) (-exp (-u)) (Ioi 0) u :=
    fun u _ => (by simpa using (hasDerivAt_id' u).neg.exp : HasDerivAt _ _ u).hasDerivWithinAt
  have hinj : InjOn (fun u : ℝ => exp (-u)) (Ioi 0) :=
    fun u _ v _ h => neg_injective (exp_injective h)
  have hi_t : IntegrableOn g (Ioo 0 1) := by
    rw [← hbij]
    refine (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi
      hderiv hinj _).mpr ?_
    exact hi_u.congr_fun (fun u hu => (hpull u hu).symm) measurableSet_Ioi
  refine ⟨hi_t, ?_⟩
  rw [← hbij, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv hinj,
    setIntegral_congr_fun measurableSet_Ioi hpull, hg]
private lemma sqrt_one_sub_mellin_series {α : ℝ} (hα0 : 0 < α) (r : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) *
        sqrt (1 - t)) (Ioo 0 1) ∧
      Summable (fun j : ℕ => sqrtBinom (j + 1) * (2 / (2 * ((j + r + 1 : ℕ) : ℝ) + 1)) ^ α) ∧
      ∫ t in Ioo (0 : ℝ) 1, t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * sqrt (1 - t) = Gamma α *
          ((2 / (2 * (r : ℝ) + 1)) ^ α -
            ∑' j : ℕ, sqrtBinom (j + 1) * (2 / (2 * ((j + r + 1 : ℕ) : ℝ) + 1)) ^ α) := by
  obtain ⟨hi0, hv0⟩ := mellin_pow_log_integral hα0 (b := (r : ℝ) + 1 / 2) (by positivity)
  have hsub_exp : (r : ℝ) + 1 / 2 - 1 = (r : ℝ) - 1 / 2 := by ring
  rw [hsub_exp] at hi0 hv0
  have hmeas_sq : AEStronglyMeasurable
      (fun t : ℝ => t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * sqrt (1 - t))
      (volume.restrict (Ioo 0 1)) :=
    (((continuousOn_id.rpow_const fun t ht => Or.inl (ht.1 : 0 < t).ne').mul
      ((Real.continuousOn_log.comp continuousOn_id fun t ht => (ht.1 : 0 < t).ne').neg.rpow_const
        fun t ht => Or.inl (neg_pos.mpr (log_neg ht.1 ht.2)).ne')).mul
      (continuousOn_const.sub continuousOn_id).sqrt).aestronglyMeasurable measurableSet_Ioo
  have hi_sq : IntegrableOn (fun t : ℝ => t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) *
      sqrt (1 - t)) (Ioo 0 1) :=
    hi0.mono' hmeas_sq (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht => by
      have h1 : 0 < t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) := mul_pos (rpow_pos_of_pos ht.1 _)
          (rpow_pos_of_pos (neg_pos.mpr (log_neg ht.1 ht.2)) _)
      have h2 : sqrt (1 - t) ≤ 1 := by exact sqrt_le_one.mpr (by linarith [ht.1])
      rw [norm_of_nonneg (mul_nonneg h1.le (sqrt_nonneg _))]
      exact mul_le_of_le_one_right h1.le h2)
  have hdiff_int : IntegrableOn (fun t : ℝ => t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) *
      (1 - sqrt (1 - t))) (Ioo 0 1) :=
    (hi0.sub hi_sq).congr_fun (fun t _ => by dsimp; ring) measurableSet_Ioo
  let F : ℕ → ℝ → ℝ := fun j t =>
    sqrtBinom (j + 1) * (t ^ (((j + r + 1 : ℕ) : ℝ) - 1 / 2) * (-log t) ^ (α - 1))
  have hF_eq : ∀ j : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, F j t = t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) *
        (sqrtBinom (j + 1) * t ^ (j + 1)) := fun j t ht => by
    simp only [F]
    have : t ^ ((r : ℝ) - 1 / 2) * t ^ (j + 1) = t ^ (((j + r + 1 : ℕ) : ℝ) - 1 / 2) := by
      rw [← rpow_natCast t (j + 1), ← rpow_add ht.1]; congr 1; push_cast; ring
    rw [← this]; ring
  have hF_int : ∀ j : ℕ, IntegrableOn (F j) (Ioo 0 1) ∧ ∫ t in Ioo (0 : ℝ) 1, F j t = Gamma α *
          (sqrtBinom (j + 1) * (2 / (2 * ((j + r + 1 : ℕ) : ℝ) + 1)) ^ α) := fun j => by
    obtain ⟨hi, hv⟩ := mellin_pow_log_integral hα0
      (b := ((j + r + 1 : ℕ) : ℝ) + 1 / 2) (by positivity)
    have hex : ((j + r + 1 : ℕ) : ℝ) + 1 / 2 - 1 = ((j + r + 1 : ℕ) : ℝ) - 1 / 2 := by ring
    rw [hex] at hi hv
    refine ⟨hi.const_mul _, ?_⟩
    simp only [F]; rw [integral_const_mul, hv]
    have hrp : (((j + r + 1 : ℕ) : ℝ) + 1 / 2) ^ (-α) =
        (2 / (2 * ((j + r + 1 : ℕ) : ℝ) + 1)) ^ α := by
      have hd : (0 : ℝ) < 2 * ((j + r + 1 : ℕ) : ℝ) + 1 := by positivity
      rw [show ((j + r + 1 : ℕ) : ℝ) + 1 / 2 = (2 * ((j + r + 1 : ℕ) : ℝ) + 1) / 2 by ring,
        rpow_neg (by positivity), div_rpow hd.le zero_le_two, inv_div,
        div_rpow zero_le_two hd.le]
    rw [hrp]; ring
  have hF_nn : ∀ j : ℕ, ∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ F j t := fun j t ht =>
    mul_nonneg (sqrtBinom_pos (j + 1)).le (mul_nonneg (rpow_pos_of_pos ht.1 _).le
      (rpow_pos_of_pos (neg_pos.mpr (log_neg ht.1 ht.2)) _).le)
  have hF_hasSum : ∀ t ∈ Ioo (0 : ℝ) 1, HasSum (fun j => F j t)
      (t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * (1 - sqrt (1 - t))) :=
    fun t ht => by
      simpa only [funext fun j => hF_eq j t ht] using (hasSum_sqrt_one_sub ht.1.le ht.2).mul_left _
  have hsum_norm : Summable (fun j : ℕ => ∫ t in Ioo (0 : ℝ) 1, ‖F j t‖) := by
    refine summable_of_sum_range_le (c := ∫ t in Ioo (0 : ℝ) 1,
      t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * (1 - sqrt (1 - t)))
      (fun j => setIntegral_nonneg measurableSet_Ioo
      fun _ _ => norm_nonneg _) fun N => ?_
    have hnorm : ∀ j : ℕ, ∫ t in Ioo (0 : ℝ) 1, ‖F j t‖ = ∫ t in Ioo (0 : ℝ) 1, F j t :=
      fun j => setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        norm_of_nonneg (hF_nn j t ht)
    simp_rw [hnorm]
    rw [← integral_finsetSum _ fun j _ => (hF_int j).1]
    exact setIntegral_mono_on (integrable_finsetSum _ fun j _ => (hF_int j).1)
      hdiff_int measurableSet_Ioo fun t ht =>
      (hF_hasSum t ht).tsum_eq ▸ (hF_hasSum t ht).summable.sum_le_tsum _ fun j _ => hF_nn j t ht
  have hsumm : Summable (fun j : ℕ =>
      sqrtBinom (j + 1) * (2 / (2 * ((j + r + 1 : ℕ) : ℝ) + 1)) ^ α) := by
    have hs1 : Summable (fun j : ℕ => ∫ t in Ioo (0 : ℝ) 1, F j t) :=
      hsum_norm.congr fun j => setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        norm_of_nonneg (hF_nn j t ht)
    simp_rw [(hF_int _).2] at hs1
    exact (summable_mul_left_iff (Gamma_pos_of_pos hα0).ne').mp hs1
  have htsum_eq : ∫ t in Ioo (0 : ℝ) 1,
      t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * (1 - sqrt (1 - t)) =
      ∑' j : ℕ, ∫ t in Ioo (0 : ℝ) 1, F j t := by
    rw [← integral_tsum (fun j => (hF_int j).1.aestronglyMeasurable) (ne_of_lt (by
        have he : ∀ j, ∫⁻ t in Ioo (0 : ℝ) 1, ‖F j t‖ₑ =
            ENNReal.ofReal (∫ t in Ioo (0 : ℝ) 1, ‖F j t‖) := fun j =>
          (ofReal_integral_norm_eq_lintegral_enorm (hF_int j).1).symm
        simp_rw [he, ← ENNReal.ofReal_tsum_of_nonneg
          (fun j => setIntegral_nonneg measurableSet_Ioo fun _ _ => norm_nonneg _) hsum_norm]
        exact ofReal_lt_top))]
    exact setIntegral_congr_fun measurableSet_Ioo fun t ht => (hF_hasSum t ht).tsum_eq.symm
  refine ⟨hi_sq, hsumm, ?_⟩
  have hsplit : ∫ t in Ioo (0 : ℝ) 1, t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * sqrt (1 - t) =
      (∫ t in Ioo (0 : ℝ) 1, t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1)) -
      (∫ t in Ioo (0 : ℝ) 1, t ^ ((r : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * (1 - sqrt (1 - t))) := by
    rw [← integral_sub hi0 hdiff_int]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ _ => by ring
  rw [hsplit, hv0, htsum_eq]
  simp_rw [(hF_int _).2]
  rw [tsum_mul_left]
  have hrp0 : ((r : ℝ) + 1 / 2) ^ (-α) = (2 / (2 * (r : ℝ) + 1)) ^ α := by
    have hd : (0 : ℝ) < 2 * (r : ℝ) + 1 := by positivity
    rw [show (r : ℝ) + 1 / 2 = (2 * (r : ℝ) + 1) / 2 by ring, rpow_neg (by positivity),
      div_rpow hd.le zero_le_two, inv_div, div_rpow zero_le_two hd.le]
  rw [hrp0]; ring
private noncomputable def coeffD2 : ℕ → ℝ
  | 0 => 1
  | 1 => -5 / 2
  | j => (2 * (j : ℝ) + 3) / (2 * (j : ℝ) - 3) * sqrtBinom j
private noncomputable def coeffD4 : ℕ → ℝ
  | 0 => 1
  | 1 => -21 / 2
  | 2 => 231 / 8
  | 3 => -429 / 16
  | j => (2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 5) * (2 * (j : ℝ) + 7) /
      ((2 * (j : ℝ) - 7) * (2 * (j : ℝ) - 5) * (2 * (j : ℝ) - 3)) * sqrtBinom j
private lemma gosper_tsum_le {u R : ℕ → ℝ} (hu : ∀ k, 0 ≤ u k) (hR : ∀ k, 1 ≤ R k)
    (hstep : ∀ k, R (k + 1) * u (k + 1) ≤ (R k - 1) * u k) :
    Summable u ∧ ∑' k : ℕ, u k ≤ R 0 * u 0 := by
  have hsum : ∀ M : ℕ, ∑ k ∈ range (M + 1), u k ≤ R 0 * u 0 - (R M - 1) * u M := by
    intro M; induction M with
    | zero => simp only [zero_add, sum_range_one]; linarith
    | succ m ih =>
      rw [sum_range_succ]; linarith [hstep m]
  have hbd : ∀ N : ℕ, ∑ k ∈ range N, u k ≤ R 0 * u 0 := fun N => by
    cases N with
    | zero => simp only [sum_range_zero]; exact mul_nonneg (by linarith [hR 0]) (hu 0)
    | succ M => linarith [hsum M, mul_nonneg (sub_nonneg.mpr (hR M)) (hu M)]
  have hs := summable_of_sum_range_le hu hbd; exact ⟨hs, hs.tsum_le_of_sum_range_le hbd⟩
private lemma gosper_le_tsum {u R : ℕ → ℝ} (hs : Summable u)
    (hstep : ∀ k, (R k - 1) * u k ≤ R (k + 1) * u (k + 1))
    (hlim : Tendsto (fun k => (R k - 1) * u k) atTop (𝓝 0)) :
    R 0 * u 0 ≤ ∑' k : ℕ, u k := by
  have hsum : ∀ M : ℕ, R 0 * u 0 - (R M - 1) * u M ≤ ∑ k ∈ range (M + 1), u k := by
    intro M; induction M with
    | zero => simp only [zero_add, sum_range_one]; linarith
    | succ m ih => rw [sum_range_succ]; linarith [hstep m]
  have ht1 : Tendsto (fun M : ℕ => R 0 * u 0 - (R M - 1) * u M) atTop (𝓝 (R 0 * u 0)) := by
    simpa using tendsto_const_nhds.sub hlim
  have ht2 : Tendsto (fun M : ℕ => ∑ k ∈ range (M + 1), u k) atTop (𝓝 (∑' k : ℕ, u k)) :=
    (hs.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
  exact le_of_tendsto_of_tendsto' ht1 ht2 hsum
private lemma gammaMoment_two_series {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ Summable (fun j : ℕ => coeffD2 j * (2 / (2 * (j : ℝ) + 1)) ^ α) ∧
      gammaMoment α 2 = -C * ∑' j : ℕ, coeffD2 j * (2 / (2 * (j : ℝ) + 1)) ^ α := by
  have hgm := gammaMoment_eq_rodFunc_integral hα0 hα1 1
  simp only [show (-1 : ℝ) ^ (1 + 1) = 1 by norm_num, one_mul] at hgm
  have hrf : ∀ t ∈ Ioo (0 : ℝ) 1, t⁻¹ * (-log t) ^ (α - 1) * rodFunc 1 1 t =
        (3 / 2 : ℝ) * (t ^ ((0 : ℕ) - (1 / 2 : ℝ)) * (-log t) ^ (α - 1) * sqrt (1 - t) -
          2 * (t ^ ((1 : ℕ) - (1 / 2 : ℝ)) * (-log t) ^ (α - 1) * sqrt (1 - t))) := by
    intro t ht
    have hre : rodEval 1 1 t = (3 / 2 : ℝ) * (1 - 2 * t) := by
      have := rodEval_recurrence 1 0 t
      simp only [rodEval, rodEvalDeriv, rodCoeff, sum_range_one, pow_zero, mul_one,
        Nat.cast_zero, zero_mul, mul_zero, zero_add, sub_zero, Nat.cast_one] at this ⊢
      linarith
    unfold rodFunc
    rw [hre, show ((1 : ℕ) : ℝ) + 1 / 2 - ((1 : ℕ) : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow,
      sqrt_mul ht.1.le]
    have ht1 : t⁻¹ * sqrt t = t ^ (-(1 / 2 : ℝ)) := by
      rw [sqrt_eq_rpow, ← rpow_neg_one, ← rpow_add ht.1]; norm_num
    have ht2 : t⁻¹ * (t * sqrt t) = t ^ ((1 : ℝ) - 1 / 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul, sqrt_eq_rpow]; norm_num
    simp only [Nat.cast_zero, zero_sub, Nat.cast_one]
    linear_combination (3 / 2 : ℝ) * (-log t) ^ (α - 1) * sqrt (1 - t) * ht1 -
      3 * (-log t) ^ (α - 1) * sqrt (1 - t) * ht2
  obtain ⟨hi0, hs0, hv0⟩ := sqrt_one_sub_mellin_series hα0 0
  obtain ⟨hi1, hs1, hv1⟩ := sqrt_one_sub_mellin_series hα0 1
  have hrel : ∀ k : ℕ, coeffD2 (k + 2) = 2 * sqrtBinom (k + 1) - sqrtBinom (k + 2) := fun k => by
    change (2 * ((k + 2 : ℕ) : ℝ) + 3) / (2 * ((k + 2 : ℕ) : ℝ) - 3) *
      ((2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4) * sqrtBinom (k + 1)) =
      2 * sqrtBinom (k + 1) - (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4) * sqrtBinom (k + 1)
    push_cast
    have hd1 : 2 * ((k : ℝ) + 2) - 3 ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hd2 : 2 * (k : ℝ) + 4 ≠ 0 := by positivity
    field_simp [hd1, hd2]; ring
  have hs_tail : Summable (fun k : ℕ =>
      coeffD2 (k + 2) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α) := by
    have h0' : Summable (fun k : ℕ =>
        sqrtBinom (k + 2) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α) := by
      simpa [Nat.add_assoc] using (_root_.summable_nat_add_iff 1).mpr hs0
    have h1' : Summable (fun k : ℕ =>
        2 * (sqrtBinom (k + 1) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α)) :=
      (by simpa [Nat.add_assoc] using hs1 : Summable _).mul_left 2
    exact (h1'.sub h0').congr fun k => by rw [hrel k]; ring
  have hs_all : Summable (fun j : ℕ => coeffD2 j * (2 / (2 * (j : ℝ) + 1)) ^ α) :=
    (_root_.summable_nat_add_iff 2).mp hs_tail
  have hsum_eq : ((2 / (2 * ((0 : ℕ) : ℝ) + 1)) ^ α -
        ∑' j : ℕ, sqrtBinom (j + 1) * (2 / (2 * ((j + 0 + 1 : ℕ) : ℝ) + 1)) ^ α) -
      2 * ((2 / (2 * ((1 : ℕ) : ℝ) + 1)) ^ α -
        ∑' j : ℕ, sqrtBinom (j + 1) * (2 / (2 * ((j + 1 + 1 : ℕ) : ℝ) + 1)) ^ α) =
      ∑' j : ℕ, coeffD2 j * (2 / (2 * (j : ℝ) + 1)) ^ α := by
    rw [hs0.tsum_eq_zero_add, ← hs_all.sum_add_tsum_nat_add 2]
    have h0' : Summable (fun k : ℕ =>
        sqrtBinom (k + 2) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α) := by
      simpa [Nat.add_assoc] using (_root_.summable_nat_add_iff 1).mpr hs0
    have h1' : Summable (fun k : ℕ =>
        sqrtBinom (k + 1) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α) := by
      simpa [Nat.add_assoc] using hs1
    have htail : ∑' k : ℕ, coeffD2 (k + 2) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α =
        2 * (∑' k : ℕ, sqrtBinom (k + 1) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α) -
          ∑' k : ℕ, sqrtBinom (k + 2) * (2 / (2 * ((k + 2 : ℕ) : ℝ) + 1)) ^ α := by
      rw [← h1'.tsum_mul_left, ← (h1'.mul_left 2).tsum_sub h0']
      exact tsum_congr fun k => by rw [hrel k]; ring
    rw [sum_range_succ, sum_range_one, htail]
    simp only [coeffD2, sqrtBinom, Nat.cast_zero, Nat.cast_one, Nat.add_zero]; ring_nf
  set p := 2 ^ (-α) * Gamma (1 - α) / (sqrt π * Gamma ((1 : ℝ) + 3 / 2))
  have hp : 0 < p := div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _)
    (Gamma_pos_of_pos (by linarith)))
    (mul_pos (sqrt_pos.mpr pi_pos) (Gamma_pos_of_pos (by norm_num)))
  refine ⟨p * (3 / 2) * Gamma α, mul_pos (mul_pos hp (by norm_num)) (Gamma_pos_of_pos hα0),
    hs_all, ?_⟩
  rw [hgm, setIntegral_congr_fun measurableSet_Ioo hrf, integral_const_mul,
    integral_sub hi0 (hi1.const_mul 2), integral_const_mul, hv0, hv1]
  have : Gamma α * ((2 / (2 * ((0 : ℕ) : ℝ) + 1)) ^ α -
          ∑' j : ℕ, sqrtBinom (j + 1) * (2 / (2 * ((j + 0 + 1 : ℕ) : ℝ) + 1)) ^ α) -
      2 * (Gamma α * ((2 / (2 * ((1 : ℕ) : ℝ) + 1)) ^ α -
          ∑' j : ℕ, sqrtBinom (j + 1) * (2 / (2 * ((j + 1 + 1 : ℕ) : ℝ) + 1)) ^ α)) = Gamma α *
        ∑' j : ℕ, coeffD2 j * (2 / (2 * (j : ℝ) + 1)) ^ α := by
    rw [← hsum_eq]; ring
  rw [this]; simp only [p, Nat.cast_one]; ring
private lemma gammaMoment_four_series {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 < C ∧ Summable (fun j : ℕ => coeffD4 j * (2 / (2 * (j : ℝ) + 1)) ^ α) ∧
      gammaMoment α 4 = -C * ∑' j : ℕ, coeffD4 j * (2 / (2 * (j : ℝ) + 1)) ^ α := by
  have hgm := gammaMoment_eq_rodFunc_integral hα0 hα1 3
  simp only [show (-1 : ℝ) ^ (3 + 1) = 1 by norm_num, one_mul] at hgm
  have hre3 : ∀ t : ℝ, rodEval 3 3 t = (105 / 8 : ℝ) * (1 - 10 * t + 24 * t ^ 2 - 16 * t ^ 3) := by
    intro t
    have hr0 : rodEval 3 0 t = 1 := by simp [rodEval, rodCoeff]
    have hd0 : rodEvalDeriv 3 0 t = 0 := by simp [rodEvalDeriv]
    have hr1 : rodEval 3 1 t = (7 / 2 : ℝ) - 7 * t := by
      have := rodEval_recurrence 3 0 t; rw [hr0, hd0] at this; push_cast at this; linarith
    have hd1 : ∀ s : ℝ, rodEvalDeriv 3 1 s = -7 := fun s =>
      (hasDerivAt_rodEval 3 1 s).unique (by
        rw [show rodEval 3 1 = fun y => (7 / 2 : ℝ) - 7 * y from funext fun y => by
          have := rodEval_recurrence 3 0 y
          simp [rodEval, rodEvalDeriv, rodCoeff] at this ⊢; linarith]
        simpa using ((hasDerivAt_id' s).const_mul 7).const_sub (7 / 2))
    have hr2 : ∀ s : ℝ, rodEval 3 2 s = (35 / 4 : ℝ) - 42 * s + 42 * s ^ 2 := fun s => by
      have := rodEval_recurrence 3 1 s
      have h1s : rodEval 3 1 s = (7 / 2 : ℝ) - 7 * s := by
        have h := rodEval_recurrence 3 0 s
        simp [rodEval, rodEvalDeriv, rodCoeff] at h ⊢; linarith
      rw [h1s, hd1 s] at this; push_cast at this; linarith
    have hd2 : rodEvalDeriv 3 2 t = -42 + 84 * t := (hasDerivAt_rodEval 3 2 t).unique (by
        rw [show rodEval 3 2 = fun s => (35 / 4 : ℝ) - 42 * s + 42 * s ^ 2 from funext hr2]
        exact ((((hasDerivAt_id' t).const_mul 42).const_sub (35 / 4)).fun_add
          ((hasDerivAt_pow 2 t).const_mul 42)).congr_deriv (by norm_num; ring))
    have h3 := rodEval_recurrence 3 2 t; rw [hr2 t, hd2] at h3; push_cast at h3; linarith
  have hrf : ∀ t ∈ Ioo (0 : ℝ) 1, t⁻¹ * (-log t) ^ (α - 1) * rodFunc 3 3 t = (105 / 8 : ℝ) *
          ((t ^ (((0 : ℕ) : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * sqrt (1 - t) -
            10 * (t ^ (((1 : ℕ) : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * sqrt (1 - t))) +
          (24 * (t ^ (((2 : ℕ) : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * sqrt (1 - t)) -
            16 * (t ^ (((3 : ℕ) : ℝ) - 1 / 2) * (-log t) ^ (α - 1) * sqrt (1 - t)))) := by
    intro t ht; unfold rodFunc
    rw [hre3 t, show ((3 : ℕ) : ℝ) + 1 / 2 - ((3 : ℕ) : ℝ) = 1 / 2 by norm_num, ← sqrt_eq_rpow,
      sqrt_mul ht.1.le]
    have h0 : t⁻¹ * sqrt t = t ^ (((0 : ℕ) : ℝ) - 1 / 2) := by
      rw [sqrt_eq_rpow, ← rpow_neg_one, ← rpow_add ht.1]; norm_num
    have h1 : t⁻¹ * (t * sqrt t) = t ^ (((1 : ℕ) : ℝ) - 1 / 2) := by
      rw [← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul, sqrt_eq_rpow]; norm_num
    have h2 : t⁻¹ * (t ^ 2 * sqrt t) = t ^ (((2 : ℕ) : ℝ) - 1 / 2) := by
      rw [sq, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul, sqrt_eq_rpow,
        ← rpow_one_add' ht.1.le (by norm_num)]; norm_num
    have h3 : t⁻¹ * (t ^ 3 * sqrt t) = t ^ (((3 : ℕ) : ℝ) - 1 / 2) := by
      rw [pow_succ', ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ ht.1.ne', one_mul,
        sqrt_eq_rpow, ← rpow_natCast t 2, ← rpow_add ht.1]; norm_num
    set L := (-log t) ^ (α - 1) * sqrt (1 - t)
    linear_combination (105 / 8 : ℝ) * L * (h0 - 10 * h1 + 24 * h2 - 16 * h3)
  obtain ⟨hi0, hs0, hv0⟩ := sqrt_one_sub_mellin_series hα0 0
  obtain ⟨hi1, hs1, hv1⟩ := sqrt_one_sub_mellin_series hα0 1
  obtain ⟨hi2, hs2, hv2⟩ := sqrt_one_sub_mellin_series hα0 2
  obtain ⟨hi3, hs3, hv3⟩ := sqrt_one_sub_mellin_series hα0 3
  have hrel : ∀ k : ℕ, coeffD4 (k + 4) = 16 * sqrtBinom (k + 1) - 24 * sqrtBinom (k + 2) +
        10 * sqrtBinom (k + 3) - sqrtBinom (k + 4) := fun k => by
    have hc2 : sqrtBinom (k + 2) =
        (2 * (k : ℝ) + 1) / (2 * (k : ℝ) + 4) * sqrtBinom (k + 1) := by simp [sqrtBinom]
    have hc3 : sqrtBinom (k + 3) = (2 * (k : ℝ) + 3) / (2 * (k : ℝ) + 6) * sqrtBinom (k + 2) := by
      simp only [sqrtBinom]; push_cast; ring
    have hc4 : sqrtBinom (k + 4) = (2 * (k : ℝ) + 5) / (2 * (k : ℝ) + 8) * sqrtBinom (k + 3) := by
      simp only [sqrtBinom]; push_cast; ring
    change (2 * ((k + 4 : ℕ) : ℝ) + 3) * (2 * ((k + 4 : ℕ) : ℝ) + 5) *
      (2 * ((k + 4 : ℕ) : ℝ) + 7) / ((2 * ((k + 4 : ℕ) : ℝ) - 7) *
      (2 * ((k + 4 : ℕ) : ℝ) - 5) * (2 * ((k + 4 : ℕ) : ℝ) - 3)) * sqrtBinom (k + 4) = _
    rw [hc4, hc3, hc2]; push_cast
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have d1 : 2 * ((k : ℝ) + 4) - 7 ≠ 0 := by linarith
    have d2 : 2 * ((k : ℝ) + 4) - 5 ≠ 0 := by linarith
    have d3 : 2 * ((k : ℝ) + 4) - 3 ≠ 0 := by linarith
    have d4 : 2 * (k : ℝ) + 4 ≠ 0 := by linarith
    have d5 : 2 * (k : ℝ) + 6 ≠ 0 := by linarith
    have d6 : 2 * (k : ℝ) + 8 ≠ 0 := by linarith
    field_simp [d1, d2, d3, d4, d5, d6]; ring
  let g : ℕ → ℝ := fun j => (2 / (2 * (j : ℝ) + 1)) ^ α
  have h0t : Summable (fun k : ℕ => sqrtBinom (k + 4) * g (k + 4)) := by
    simpa [g, Nat.add_assoc] using (_root_.summable_nat_add_iff 3).mpr hs0
  have h1t : Summable (fun k : ℕ => sqrtBinom (k + 3) * g (k + 4)) := by
    simpa [g, Nat.add_assoc] using (_root_.summable_nat_add_iff 2).mpr hs1
  have h2t : Summable (fun k : ℕ => sqrtBinom (k + 2) * g (k + 4)) := by
    simpa [g, Nat.add_assoc] using (_root_.summable_nat_add_iff 1).mpr hs2
  have h3t : Summable (fun k : ℕ => sqrtBinom (k + 1) * g (k + 4)) := by
    simpa [g, Nat.add_assoc] using hs3
  have hs_tail : Summable (fun k : ℕ => coeffD4 (k + 4) * g (k + 4)) :=
    ((((h3t.mul_left 16).sub (h2t.mul_left 24)).add (h1t.mul_left 10)).sub h0t).congr
      fun k => by rw [hrel k]; ring
  have hs_all : Summable (fun j : ℕ => coeffD4 j * g j) :=
    (_root_.summable_nat_add_iff 4).mp hs_tail
  have hpeel0 := hs0.sum_add_tsum_nat_add 3; have hpeel1 := hs1.sum_add_tsum_nat_add 2
  have hpeel2 := hs2.sum_add_tsum_nat_add 1
  have hsum_eq : ((g 0 - ∑' j, sqrtBinom (j + 1) * g (j + 1)) -
        10 * (g 1 - ∑' j, sqrtBinom (j + 1) * g (j + 2))) +
      (24 * (g 2 - ∑' j, sqrtBinom (j + 1) * g (j + 3)) -
        16 * (g 3 - ∑' j, sqrtBinom (j + 1) * g (j + 4))) = ∑' j : ℕ, coeffD4 j * g j := by
    have hp0 : ∑' j, sqrtBinom (j + 1) * g (j + 1) =
        sqrtBinom 1 * g 1 + sqrtBinom 2 * g 2 + sqrtBinom 3 * g 3 +
          ∑' k, sqrtBinom (k + 4) * g (k + 4) := by
      rw [← hpeel0]; simp only [sum_range_succ, sum_range_zero, Nat.add_assoc]; ring
    have hp1 : ∑' j, sqrtBinom (j + 1) * g (j + 2) =
        sqrtBinom 1 * g 2 + sqrtBinom 2 * g 3 + ∑' k, sqrtBinom (k + 3) * g (k + 4) := by
      rw [← hpeel1]; simp only [sum_range_succ, sum_range_zero, Nat.add_assoc]; ring
    have hp2 : ∑' j, sqrtBinom (j + 1) * g (j + 3) =
        sqrtBinom 1 * g 3 + ∑' k, sqrtBinom (k + 2) * g (k + 4) := by
      simpa [g, sum_range_one, Nat.add_assoc] using hpeel2.symm
    have htail : ∑' k, coeffD4 (k + 4) * g (k + 4) = 16 * (∑' k, sqrtBinom (k + 1) * g (k + 4)) -
          24 * (∑' k, sqrtBinom (k + 2) * g (k + 4)) +
          10 * (∑' k, sqrtBinom (k + 3) * g (k + 4)) -
          ∑' k, sqrtBinom (k + 4) * g (k + 4) := by
      rw [← h3t.tsum_mul_left, ← h2t.tsum_mul_left, ← h1t.tsum_mul_left,
        ← (h3t.mul_left 16).tsum_sub (h2t.mul_left 24),
        ← ((h3t.mul_left 16).sub (h2t.mul_left 24)).tsum_add (h1t.mul_left 10),
        ← (((h3t.mul_left 16).sub (h2t.mul_left 24)).add (h1t.mul_left 10)).tsum_sub h0t]
      exact tsum_congr fun k => by rw [hrel k]; ring
    rw [← hs_all.sum_add_tsum_nat_add 4, hp0, hp1, hp2, htail]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    have sb1 : sqrtBinom 1 = 1 / 2 := rfl; have sb2 : sqrtBinom 2 = 1 / 8 := by norm_num [sqrtBinom]
    have sb3 : sqrtBinom 3 = 1 / 16 := by norm_num [sqrtBinom]
    rw [sb1, sb2, sb3]; simp only [coeffD4]; ring
  set p := 2 ^ (-α) * Gamma (1 - α) / (sqrt π * Gamma ((3 : ℝ) + 3 / 2))
  have hp : 0 < p := div_pos (mul_pos (rpow_pos_of_pos zero_lt_two _)
    (Gamma_pos_of_pos (by linarith)))
    (mul_pos (sqrt_pos.mpr pi_pos) (Gamma_pos_of_pos (by norm_num)))
  refine ⟨p * (105 / 8) * Gamma α, mul_pos (mul_pos hp (by norm_num)) (Gamma_pos_of_pos hα0),
    hs_all, ?_⟩
  rw [hgm, setIntegral_congr_fun measurableSet_Ioo hrf, integral_const_mul]
  have s1 := integral_sub hi0 (hi1.const_mul 10)
  have s2 := integral_sub (hi2.const_mul 24) (hi3.const_mul 16)
  have s0 := integral_add (hi0.sub (hi1.const_mul 10)) ((hi2.const_mul 24).sub (hi3.const_mul 16))
  dsimp only [Pi.add_apply, Pi.sub_apply] at s0 s1 s2
  rw [s0, s1, s2, integral_const_mul, integral_const_mul, integral_const_mul, hv0, hv1, hv2, hv3]
  change -p * ((105 / 8) * ((Gamma α * (g 0 - ∑' j, sqrtBinom (j + 1) * g (j + 1)) -
      10 * (Gamma α * (g 1 - ∑' j, sqrtBinom (j + 1) * g (j + 2)))) +
    (24 * (Gamma α * (g 2 - ∑' j, sqrtBinom (j + 1) * g (j + 3))) -
      16 * (Gamma α * (g 3 - ∑' j, sqrtBinom (j + 1) * g (j + 4)))))) = _
  rw [← hsum_eq]; ring
private lemma rpow_nat_lb (a c j p q : ℕ) (hc : 0 < c) (hq : 0 < q)
    (h : a ^ q * (2 * j + 1) ^ p ≤ 2 ^ p * c ^ q) :
    (a : ℝ) / c ≤ (2 / (2 * (j : ℝ) + 1)) ^ ((p : ℝ) / q) := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hle : ((a : ℝ) / c) ^ q ≤ (2 / (2 * (j : ℝ) + 1)) ^ p := by
    rw [div_pow, div_pow, div_le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hc) q) (by positivity)]
    exact_mod_cast h
  rw [show (a : ℝ) / c = (((a : ℝ) / c) ^ q) ^ (1 / (q : ℝ)) by
      rw [← rpow_natCast, ← rpow_mul (by positivity), mul_one_div_cancel hqr.ne', rpow_one],
    show (2 / (2 * (j : ℝ) + 1)) ^ ((p : ℝ) / q) =
        ((2 / (2 * (j : ℝ) + 1)) ^ p) ^ (1 / (q : ℝ)) by
      rw [← rpow_natCast, ← rpow_mul (by positivity), ← div_eq_mul_one_div]]
  exact rpow_le_rpow (by positivity) hle (by positivity)
private lemma rpow_nat_ub (a c j p q : ℕ) (hc : 0 < c) (hq : 0 < q)
    (h : 2 ^ p * c ^ q ≤ a ^ q * (2 * j + 1) ^ p) :
    (2 / (2 * (j : ℝ) + 1)) ^ ((p : ℝ) / q) ≤ (a : ℝ) / c := by
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hle : (2 / (2 * (j : ℝ) + 1)) ^ p ≤ ((a : ℝ) / c) ^ q := by
    rw [div_pow, div_pow, div_le_div_iff₀ (by positivity) (pow_pos (Nat.cast_pos.mpr hc) q)]
    exact_mod_cast h
  rw [show (2 / (2 * (j : ℝ) + 1)) ^ ((p : ℝ) / q) =
      ((2 / (2 * (j : ℝ) + 1)) ^ p) ^ (1 / (q : ℝ)) by
    rw [← rpow_natCast, ← rpow_mul (by positivity), ← div_eq_mul_one_div]]
  refine (rpow_le_rpow (by positivity) hle (by positivity)).trans_eq ?_
  rw [← rpow_natCast, ← rpow_mul (by positivity), mul_one_div_cancel hqr.ne', rpow_one]
private lemma sb2_val : sqrtBinom 2 = 1 / 8 := by norm_num [sqrtBinom]
private lemma sb3_val : sqrtBinom 3 = 1 / 16 := by rw [sqrtBinom, sb2_val]; norm_num
private lemma sb4_val : sqrtBinom 4 = 5 / 128 := by rw [sqrtBinom, sb3_val]; norm_num
private lemma sb5_val : sqrtBinom 5 = 7 / 256 := by rw [sqrtBinom, sb4_val]; norm_num
private lemma weighted_bernoulli {u α : ℝ} (hu : 0 < u) (hα0 : 0 < α) (hα1 : α < 1) :
    u ^ α ≤ (1 - α) + α * u := by
  have h := geom_mean_le_arith_mean2_weighted (show 0 ≤ 1 - α by linarith) hα0.le
    zero_le_one hu.le (by ring)
  simpa using h

/-- Explicit rational separation of the first two even-mode thresholds:
`evenThreshold 2 < 1 / 4 < evenThreshold 1 < 7 / 25`, witnessed by `M_4(1 / 4) < 0` and
`0 < M_2(1 / 4)` (so `α = 1 / 4` satisfies `M_4(1 / 4) < 0` while violating `M_2(1 / 4) ≤ 0`). -/
private lemma coeffD2_pos {j : ℕ} (hj : 2 ≤ j) : 0 < coeffD2 j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  change 0 < (2 * ((k + 2 : ℕ) : ℝ) + 3) / (2 * ((k + 2 : ℕ) : ℝ) - 3) * sqrtBinom (k + 2)
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast; exact mul_pos (div_pos (by linarith) (by linarith)) (sqrtBinom_pos _)
private lemma coeffD2_ratio {j : ℕ} (hj : 2 ≤ j) :
    coeffD2 (j + 1) = (2 * (j : ℝ) + 5) * (2 * (j : ℝ) - 3) /
      ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2)) * coeffD2 j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  change (2 * ((k + 3 : ℕ) : ℝ) + 3) / (2 * ((k + 3 : ℕ) : ℝ) - 3) *
      ((2 * ((k + 1 : ℕ) : ℝ) + 1) / (2 * ((k + 1 : ℕ) : ℝ) + 4) * sqrtBinom (k + 2)) =
    _ * ((2 * ((k + 2 : ℕ) : ℝ) + 3) / (2 * ((k + 2 : ℕ) : ℝ) - 3) * sqrtBinom (k + 2))
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  push_cast
  have e1 : 2 * ((k : ℝ) + 2) - 3 ≠ 0 := by linarith
  have e2 : 2 * ((k : ℝ) + 3) - 3 ≠ 0 := by linarith
  have e3 : 2 * ((k : ℝ) + 1) + 4 ≠ 0 := by linarith
  have e4 : 2 * ((k : ℝ) + 2) + 3 ≠ 0 := by linarith
  have e5 : 2 * ((k : ℝ) + 2) + 2 ≠ 0 := by linarith
  field_simp [e1, e2, e3, e4, e5]; ring
private lemma rpow_step_ub {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) :
    (2 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) ^ α ≤
      (1 - 2 * α / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (2 / (2 * (j : ℝ) + 1)) ^ α := by
  have hd0 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have hd1 : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) + 1 := by positivity
  have hq : ((2 * (j : ℝ) + 1) / (2 * ((j + 1 : ℕ) : ℝ) + 1)) ^ α ≤
      1 - 2 * α / (2 * ((j + 1 : ℕ) : ℝ) + 1) :=
    (weighted_bernoulli (by positivity) hα0 hα1).trans_eq
      (by push_cast; field_simp [hd1.ne']; ring)
  rw [show (2 : ℝ) / (2 * ((j + 1 : ℕ) : ℝ) + 1) =
    ((2 * (j : ℝ) + 1) / (2 * ((j + 1 : ℕ) : ℝ) + 1)) * (2 / (2 * (j : ℝ) + 1)) by
      field_simp [hd0.ne'], mul_rpow (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_right hq (by positivity)
private lemma rpow_step_lb {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (j : ℕ) :
    ((2 * (j : ℝ) + 1) / (2 * (j : ℝ) + 1 + 2 * α)) * (2 / (2 * (j : ℝ) + 1)) ^ α ≤
      (2 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) ^ α := by
  have hd0 : (0 : ℝ) < 2 * (j : ℝ) + 1 := by positivity
  have hd1 : (0 : ℝ) < 2 * ((j + 1 : ℕ) : ℝ) + 1 := by positivity
  have hda : (0 : ℝ) < 2 * (j : ℝ) + 1 + 2 * α := by positivity
  have hq : ((2 * ((j + 1 : ℕ) : ℝ) + 1) / (2 * (j : ℝ) + 1)) ^ α ≤
      (2 * (j : ℝ) + 1 + 2 * α) / (2 * (j : ℝ) + 1) :=
    (weighted_bernoulli (by positivity) hα0 hα1).trans_eq
      (by push_cast; field_simp [hd0.ne']; ring)
  rw [div_mul_eq_mul_div, div_le_iff₀ hda]
  have hm := mul_le_mul_of_nonneg_right ((le_div_iff₀ hd0).mp hq)
    (by positivity : 0 ≤ (2 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) ^ α)
  refine le_trans ?_ (hm.trans_eq (by ring))
  rw [show (2 : ℝ) / (2 * (j : ℝ) + 1) =
    ((2 * ((j + 1 : ℕ) : ℝ) + 1) / (2 * (j : ℝ) + 1)) * (2 / (2 * ((j + 1 : ℕ) : ℝ) + 1)) by
      field_simp [hd1.ne'], mul_rpow (by positivity) (by positivity)]
  exact le_of_eq (by ring)
private lemma tendsto_rpow_tail_zero {α : ℝ} (hα0 : 0 < α) (N : ℕ) (C : ℝ) :
    Tendsto (fun k : ℕ => C * (2 / (2 * ((k + N : ℕ) : ℝ) + 1)) ^ α) atTop (𝓝 0) := by
  have h1 : Tendsto (fun k : ℕ => (2 : ℝ) / (2 * ((k + N : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((((tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat N)).const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
  have h2 := ((continuousAt_rpow_const 0 α (Or.inr hα0.le)).tendsto.comp h1).const_mul C
  simpa [zero_rpow hα0.ne'] using h2
private lemma gammaMoment_two_quarter_pos : 0 < gammaMoment (1 / 4) 2 := by
  obtain ⟨C, hC, hs, heq⟩ := gammaMoment_two_series (α := 1 / 4) (by norm_num) (by norm_num)
  rw [heq, neg_mul, neg_pos]
  refine mul_neg_of_pos_of_neg hC ?_
  rw [← hs.sum_add_tsum_nat_add 5]
  let g : ℕ → ℝ := fun j => (2 / (2 * (j : ℝ) + 1)) ^ (1 / 4 : ℝ)
  let u : ℕ → ℝ := fun k => coeffD2 (k + 5) * g (k + 5)
  let R : ℕ → ℝ := fun k => (4 / 3 : ℝ) * ((k : ℝ) + 4)
  have hstep : ∀ k : ℕ, R (k + 1) * u (k + 1) ≤ (R k - 1) * u k := fun k => by
    have hup : 0 < u k := mul_pos (coeffD2_pos (by omega)) (by positivity)
    have hr := rpow_step_ub (α := 1 / 4) (by norm_num) (by norm_num) (k + 5)
    simp only [u, g, show k + 1 + 5 = (k + 5) + 1 by omega, coeffD2_ratio (show 2 ≤ k + 5 by omega)]
    set s : ℝ := ((k + 5 : ℕ) : ℝ)
    have hs5 : (5 : ℝ) ≤ s := by simp only [s]; exact_mod_cast Nat.le_add_left 5 k
    have hRn : 0 ≤ R (k + 1) := by simp only [R]; positivity
    have hrat : R (k + 1) * ((2 * s + 5) * (2 * s - 3) / ((2 * s + 3) * (2 * s + 2))) *
        (1 - 2 * (1 / 4) / (2 * (s + 1) + 1)) ≤ R k - 1 := by
      dsimp only [R]; push_cast; simp only [s]; push_cast; set s' : ℝ := (k : ℝ) + 5
      have hs5' : (5 : ℝ) ≤ s' := by simp only [s']; exact_mod_cast Nat.le_add_left 5 k
      set d1 := (2 * s' + 3) * (2 * s' + 2); set d2 := 2 * (s' + 1) + 1
      have hd1 : 0 < d1 := by positivity
      have hd2 : 0 < d2 := by linarith
      have hsub : 0 ≤ (4 / 3 * ((k : ℝ) + 4) - 1) * (d1 * d2) -
          4 / 3 * ((k : ℝ) + 1 + 4) * ((2 * s' + 5) * (2 * s' - 3)) * (d2 - 2 * (1 / 4)) := by
        rw [show (4 / 3 * ((k : ℝ) + 4) - 1) * (d1 * d2) -
            4 / 3 * ((k : ℝ) + 1 + 4) * ((2 * s' + 5) * (2 * s' - 3)) * (d2 - 2 * (1 / 4)) =
          38 + 56 * (k : ℝ) + 8 * (k : ℝ) ^ 2 by simp only [d1, d2, s']; ring]
        positivity
      change 4 / 3 * ((k : ℝ) + 1 + 4) * ((2 * s' + 5) * (2 * s' - 3) / d1) *
        (1 - 2 * (1 / 4) / d2) ≤ 4 / 3 * ((k : ℝ) + 4) - 1
      field_simp [hd1.ne', hd2.ne']; linarith
    set a := (2 * s + 5) * (2 * s - 3) / ((2 * s + 3) * (2 * s + 2))
    have ha : 0 ≤ a :=
      div_nonneg (mul_nonneg (by linarith only [hs5]) (by linarith only [hs5])) (by positivity)
    have hc := coeffD2_pos (show 2 ≤ k + 5 by omega)
    calc R (k + 1) * (a * coeffD2 (k + 5) * (2 / (2 * ((k + 5 + 1 : ℕ) : ℝ) + 1)) ^ (1 / 4 : ℝ))
        ≤ R (k + 1) * (a * coeffD2 (k + 5) *
            ((1 - 2 * (1 / 4) / (2 * (s + 1) + 1)) * (2 / (2 * s + 1)) ^ (1 / 4 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (by rw [show s + 1 = ((k + 5 + 1 : ℕ) : ℝ) by
              simp only [s, Nat.cast_add, Nat.cast_one]]; exact hr)
            (mul_nonneg ha hc.le)) hRn
      _ = R (k + 1) * a * (1 - 2 * (1 / 4) / (2 * (s + 1) + 1)) * u k := by
          dsimp only [u, g, s]; push_cast; ring
      _ ≤ (R k - 1) * u k := mul_le_mul_of_nonneg_right hrat hup.le
  have htail : ∑' k : ℕ, u k ≤ (16 / 3 : ℝ) * u 0 := by
    have hg := (gosper_tsum_le (u := u) (R := R)
      (fun k => mul_nonneg (coeffD2_pos (show 2 ≤ k + 5 by omega)).le (by positivity))
      (fun k => by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) k]) hstep).2
    have hR0 : R 0 = 16 / 3 := by dsimp only [R]; norm_num
    rwa [hR0] at hg
  clear hstep
  have b0 : g 0 ≤ (2379 : ℝ) / 2000 := by
    simpa [g] using rpow_nat_ub 2379 2000 0 1 4 (by omega) (by omega) (by norm_num)
  have b1 : (1807 : ℝ) / 2000 ≤ g 1 := by
    simpa [g] using rpow_nat_lb 1807 2000 1 1 4 (by omega) (by omega) (by norm_num)
  have b2 : g 2 ≤ (1591 : ℝ) / 2000 := by
    simpa [g] using rpow_nat_ub 1591 2000 2 1 4 (by omega) (by omega) (by norm_num)
  have b3 : g 3 ≤ (1463 : ℝ) / 2000 := by
    simpa [g] using rpow_nat_ub 1463 2000 3 1 4 (by omega) (by omega) (by norm_num)
  have b4 : g 4 ≤ (687 : ℝ) / 1000 := by
    simpa [g] using rpow_nat_ub 687 1000 4 1 4 (by omega) (by omega) (by norm_num)
  have b5 : g 5 ≤ (653 : ℝ) / 1000 := by
    simpa [g] using rpow_nat_ub 653 1000 5 1 4 (by omega) (by omega) (by norm_num)
  have hu0 : u 0 = (13 / 256 : ℝ) * g 5 := by
    change coeffD2 5 * g 5 = _; simp only [coeffD2, sb5_val]; norm_num
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change coeffD2 0 * g 0 + coeffD2 1 * g 1 + coeffD2 2 * g 2 + coeffD2 3 * g 3 +
    coeffD2 4 * g 4 + ∑' k : ℕ, u k < 0
  simp only [coeffD2, sb2_val, sb3_val, sb4_val]; norm_num; linarith
private lemma gammaMoment_two_seven25_neg : gammaMoment (7 / 25) 2 < 0 := by
  obtain ⟨C, hC, hs, heq⟩ := gammaMoment_two_series (α := 7 / 25) (by norm_num) (by norm_num)
  rw [heq, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hC, ← hs.sum_add_tsum_nat_add 5]
  let g : ℕ → ℝ := fun j => (2 / (2 * (j : ℝ) + 1)) ^ (7 / 25 : ℝ)
  let u : ℕ → ℝ := fun k => coeffD2 (k + 5) * g (k + 5)
  let R : ℕ → ℝ := fun k =>
    (50 * ((k : ℝ) + 5) ^ 2 - 35 * ((k : ℝ) + 5) + 65) / (39 * ((k : ℝ) + 6))
  have hstep : ∀ k : ℕ, (R k - 1) * u k ≤ R (k + 1) * u (k + 1) := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hup : 0 < u k := mul_pos (coeffD2_pos (by omega)) (by positivity)
    have hr := rpow_step_lb (α := 7 / 25) (by norm_num) (by norm_num) (k + 5)
    have hRn : 0 ≤ R (k + 1) := by
      have hk0 := Nat.cast_nonneg (α := ℝ) k
      dsimp only [R]; exact div_nonneg (by nlinarith only [hk0]) (by positivity)
    simp only [u, g, show k + 1 + 5 = (k + 5) + 1 by omega, coeffD2_ratio (show 2 ≤ k + 5 by omega)]
    set s : ℝ := ((k + 5 : ℕ) : ℝ)
    have hs5 : (5 : ℝ) ≤ s := by simp only [s]; exact_mod_cast Nat.le_add_left 5 k
    have hrat : R k - 1 ≤ R (k + 1) * ((2 * s + 5) * (2 * s - 3) / ((2 * s + 3) * (2 * s + 2))) *
        ((2 * s + 1) / (2 * s + 1 + 2 * (7 / 25))) := by
      set d1 := 39 * ((k : ℝ) + 6); set d2 := 39 * ((k : ℝ) + 1 + 6)
      set d3 := (2 * s + 3) * (2 * s + 2); set d4 := 2 * s + 1 + 2 * (7 / 25)
      have hd1 : 0 < d1 := by positivity
      have hd2 : 0 < d2 := by positivity
      have hd3 : 0 < d3 := by positivity
      have hd4 : 0 < d4 := by simp only [d4]; positivity
      have hsub : 0 ≤ (50 * (s + 1) ^ 2 - 35 * (s + 1) + 65) * ((2 * s + 5) * (2 * s - 3)) *
          (2 * s + 1) * d1 - ((50 * s ^ 2 - 35 * s + 65) - d1) * (d2 * d3 * d4) := by
        rw [show (50 * (s + 1) ^ 2 - 35 * (s + 1) + 65) * ((2 * s + 5) * (2 * s - 3)) *
            (2 * s + 1) * d1 - ((50 * s ^ 2 - 35 * s + 65) - d1) * (d2 * d3 * d4) =
            (31434858 / 25 : ℝ) + (60987537 / 25) * (k : ℝ) + (23286471 / 25) * (k : ℝ) ^ 2 +
              (3232008 / 25) * (k : ℝ) ^ 3 + (149916 / 25) * (k : ℝ) ^ 4 by
          simp only [d1, d2, d3, d4, s]; push_cast; ring]
        positivity
      have hse : (k : ℝ) + 5 = s := by simp [s]
      have hse1 : (k : ℝ) + 1 + 5 = s + 1 := by rw [← hse]; ring
      change (50 * ((k : ℝ) + 5) ^ 2 - 35 * ((k : ℝ) + 5) + 65) / d1 - 1 ≤
        (50 * (((k + 1 : ℕ) : ℝ) + 5) ^ 2 - 35 * (((k + 1 : ℕ) : ℝ) + 5) + 65) /
          (39 * (((k + 1 : ℕ) : ℝ) + 6)) * ((2 * s + 5) * (2 * s - 3) / d3) * ((2 * s + 1) / d4)
      push_cast; change _ ≤ _ / d2 * _ * _; rw [hse, hse1]
      field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne']; linarith
    have hfp : 0 ≤ (2 * s + 5) * (2 * s - 3) / ((2 * s + 3) * (2 * s + 2)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    calc (R k - 1) * u k ≤ R (k + 1) * (((2 * s + 5) * (2 * s - 3) / ((2 * s + 3) * (2 * s + 2)) *
            coeffD2 (k + 5)) * (((2 * s + 1) / (2 * s + 1 + 2 * (7 / 25))) * g (k + 5))) :=
          (mul_le_mul_of_nonneg_right hrat hup.le).trans_eq (by dsimp [u]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
          (mul_nonneg hfp (coeffD2_pos (show 2 ≤ k + 5 by omega)).le)) hRn
  have hlim : Tendsto (fun k : ℕ => (R k - 1) * u k) atTop (𝓝 0) := squeeze_zero_norm (fun k => by
      set s : ℝ := (k : ℝ) + 5
      have hs5 : (5 : ℝ) ≤ s := by simp only [s]; exact_mod_cast Nat.le_add_left 5 k
      have hR0 : 0 ≤ R k - 1 := by
        simp only [R]; rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith only [hs5]
      have hRu : R k - 1 ≤ 2 * (s + 1) := by
        simp only [R]; rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith only [hs5]
      have hdu : coeffD2 (k + 5) ≤ 3 / (s + 1) := by
        change (2 * ((k + 5 : ℕ) : ℝ) + 3) / (2 * ((k + 5 : ℕ) : ℝ) - 3) *
          sqrtBinom (k + 5) ≤ 3 / (s + 1)
        have hsb : sqrtBinom (k + 5) ≤ 1 / (s + 1) := by
          simpa [s, add_assoc] using sqrtBinom_le_inv (k + 5)
        have hfr : (2 * ((k + 5 : ℕ) : ℝ) + 3) / (2 * ((k + 5 : ℕ) : ℝ) - 3) ≤ 3 := by
          rw [show ((k + 5 : ℕ) : ℝ) = s by simp [s], div_le_iff₀ (by linarith)]; linarith
        simpa [div_eq_mul_inv, mul_comm] using
          mul_le_mul hfr hsb (sqrtBinom_pos _).le (by norm_num)
      have hgp : 0 < g (k + 5) := by positivity
      rw [norm_of_nonneg (mul_nonneg hR0 (mul_nonneg (coeffD2_pos (by omega)).le hgp.le))]
      calc (R k - 1) * (coeffD2 (k + 5) * g (k + 5))
          ≤ 2 * (s + 1) * (3 / (s + 1) * g (k + 5)) := mul_le_mul hRu
            (mul_le_mul_of_nonneg_right hdu hgp.le)
            (mul_nonneg (coeffD2_pos (by omega)).le hgp.le) (by linarith)
        _ = 6 * g (k + 5) := by field_simp [(show (0 : ℝ) < s + 1 by linarith).ne']; ring)
      (tendsto_rpow_tail_zero (by norm_num) 5 6)
  have htail : (190 / 39 : ℝ) * u 0 ≤ ∑' k : ℕ, u k := by
    have h := gosper_le_tsum ((_root_.summable_nat_add_iff 5).mpr hs) hstep hlim
    rwa [show R 0 = 190 / 39 by norm_num [R]] at h
  clear hstep hlim
  have b0 : (607 : ℝ) / 500 ≤ g 0 :=
    rpow_nat_lb 607 500 0 7 25 (by omega) (by omega) (by norm_num)
  have b1 : g 1 ≤ (558 : ℝ) / 625 :=
    rpow_nat_ub 558 625 1 7 25 (by omega) (by omega) (by norm_num)
  have b2 : (967 : ℝ) / 1250 ≤ g 2 :=
    rpow_nat_lb 967 1250 2 7 25 (by omega) (by omega) (by norm_num)
  have b3 : (88 : ℝ) / 125 ≤ g 3 :=
    rpow_nat_lb 88 125 3 7 25 (by omega) (by omega) (by norm_num)
  have b4 : (3281 : ℝ) / 5000 ≤ g 4 :=
    rpow_nat_lb 3281 5000 4 7 25 (by omega) (by omega) (by norm_num)
  have b5 : (1551 : ℝ) / 2500 ≤ g 5 :=
    rpow_nat_lb 1551 2500 5 7 25 (by omega) (by omega) (by norm_num)
  have hu0 : u 0 = (13 / 256 : ℝ) * g 5 := by
    change coeffD2 5 * g 5 = _; simp only [coeffD2, sb5_val]; norm_num
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 < coeffD2 0 * g 0 + coeffD2 1 * g 1 + coeffD2 2 * g 2 + coeffD2 3 * g 3 +
    coeffD2 4 * g 4 + ∑' k : ℕ, u k
  simp only [coeffD2, sb2_val, sb3_val, sb4_val]; norm_num; linarith
private lemma gammaMoment_four_quarter_neg : gammaMoment (1 / 4) 4 < 0 := by
  obtain ⟨C, hC, hs, heq⟩ := gammaMoment_four_series (α := 1 / 4) (by norm_num) (by norm_num)
  rw [heq, neg_mul, neg_lt_zero, mul_pos_iff_of_pos_left hC, ← hs.sum_add_tsum_nat_add 14]
  have hd4_pos : ∀ j : ℕ, 4 ≤ j → 0 < coeffD4 j := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    change 0 < (2 * ((k + 4 : ℕ) : ℝ) + 3) * (2 * ((k + 4 : ℕ) : ℝ) + 5) *
      (2 * ((k + 4 : ℕ) : ℝ) + 7) / ((2 * ((k + 4 : ℕ) : ℝ) - 7) *
      (2 * ((k + 4 : ℕ) : ℝ) - 5) * (2 * ((k + 4 : ℕ) : ℝ) - 3)) * sqrtBinom (k + 4)
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast; exact mul_pos (div_pos (by positivity)
      (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))) (sqrtBinom_pos _)
  have hd4_ratio : ∀ j : ℕ, 4 ≤ j → coeffD4 (j + 1) = (2 * (j : ℝ) + 9) * (2 * (j : ℝ) - 7) /
        ((2 * (j : ℝ) + 3) * (2 * (j : ℝ) + 2)) * coeffD4 j := fun j hj => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
    change (2 * ((k + 5 : ℕ) : ℝ) + 3) * (2 * ((k + 5 : ℕ) : ℝ) + 5) *
        (2 * ((k + 5 : ℕ) : ℝ) + 7) / ((2 * ((k + 5 : ℕ) : ℝ) - 7) *
        (2 * ((k + 5 : ℕ) : ℝ) - 5) * (2 * ((k + 5 : ℕ) : ℝ) - 3)) *
        ((2 * ((k + 3 : ℕ) : ℝ) + 1) / (2 * ((k + 3 : ℕ) : ℝ) + 4) * sqrtBinom (k + 4)) =
      _ * ((2 * ((k + 4 : ℕ) : ℝ) + 3) * (2 * ((k + 4 : ℕ) : ℝ) + 5) *
        (2 * ((k + 4 : ℕ) : ℝ) + 7) / ((2 * ((k + 4 : ℕ) : ℝ) - 7) *
        (2 * ((k + 4 : ℕ) : ℝ) - 5) * (2 * ((k + 4 : ℕ) : ℝ) - 3)) * sqrtBinom (k + 4))
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k; have e1 : 2 * ((k : ℝ) + 4) - 7 ≠ 0 := by linarith
    have e2 : 2 * ((k : ℝ) + 4) - 5 ≠ 0 := by linarith
    have e3 : 2 * ((k : ℝ) + 4) - 3 ≠ 0 := by linarith
    have e4 : 2 * ((k : ℝ) + 5) - 7 ≠ 0 := by linarith
    have e5 : 2 * ((k : ℝ) + 5) - 5 ≠ 0 := by linarith
    have e6 : 2 * ((k : ℝ) + 5) - 3 ≠ 0 := by linarith
    have e7 : 2 * ((k : ℝ) + 3) + 4 ≠ 0 := by linarith
    have e8 : 2 * ((k : ℝ) + 4) + 3 ≠ 0 := by linarith
    have e9 : 2 * ((k : ℝ) + 4) + 2 ≠ 0 := by linarith
    field_simp [e1, e2, e3, e4, e5, e6, e7, e8, e9]; ring
  let g : ℕ → ℝ := fun j => (2 / (2 * (j : ℝ) + 1)) ^ (1 / 4 : ℝ)
  let u : ℕ → ℝ := fun k => coeffD4 (k + 14) * g (k + 14)
  let R : ℕ → ℝ := fun k =>
    (4 * ((k : ℝ) + 14) ^ 2 - 10 * ((k : ℝ) + 14) + 8) / (3 * ((k : ℝ) + 20))
  have hstep : ∀ k : ℕ, (R k - 1) * u k ≤ R (k + 1) * u (k + 1) := fun k => by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have hup : 0 < u k := mul_pos (hd4_pos _ (by omega)) (by positivity)
    have hr := rpow_step_lb (α := 1 / 4) (by norm_num) (by norm_num) (k + 14)
    have hRn : 0 ≤ R (k + 1) := by
      have hk0 := Nat.cast_nonneg (α := ℝ) k
      dsimp only [R]; exact div_nonneg (by nlinarith only [hk0]) (by positivity)
    simp only [u, g, show k + 1 + 14 = (k + 14) + 1 by omega, hd4_ratio (k + 14) (by omega)]
    set s : ℝ := ((k + 14 : ℕ) : ℝ)
    have hs14 : (14 : ℝ) ≤ s := by simp only [s]; exact_mod_cast Nat.le_add_left 14 k
    have hrat : R k - 1 ≤ R (k + 1) * ((2 * s + 9) * (2 * s - 7) / ((2 * s + 3) * (2 * s + 2))) *
        ((2 * s + 1) / (2 * s + 1 + 2 * (1 / 4))) := by
      set d1 := 3 * ((k : ℝ) + 20); set d2 := 3 * ((k : ℝ) + 1 + 20)
      set d3 := (2 * s + 3) * (2 * s + 2); set d4 := 2 * s + 1 + 2 * (1 / 4)
      have hd1 : 0 < d1 := by positivity
      have hd2 : 0 < d2 := by positivity
      have hd3 : 0 < d3 := by positivity
      have hd4 : 0 < d4 := by simp only [d4]; positivity
      have hsub : 0 ≤ (4 * (s + 1) ^ 2 - 10 * (s + 1) + 8) * ((2 * s + 9) * (2 * s - 7)) *
          (2 * s + 1) * d1 - ((4 * s ^ 2 - 10 * s + 8) - d1) * (d2 * d3 * d4) := by
        rw [show (4 * (s + 1) ^ 2 - 10 * (s + 1) + 8) * ((2 * s + 9) * (2 * s - 7)) *
            (2 * s + 1) * d1 - ((4 * s ^ 2 - 10 * s + 8) - d1) * (d2 * d3 * d4) =
            1585080 + 192963 * (k : ℝ) + 7248 * (k : ℝ) ^ 2 + 363 * (k : ℝ) ^ 3 +
              18 * (k : ℝ) ^ 4 by
          simp only [d1, d2, d3, d4, s]; push_cast; ring]
        positivity
      have hse : (k : ℝ) + 14 = s := by simp [s]
      have hse1 : (k : ℝ) + 1 + 14 = s + 1 := by rw [← hse]; ring
      change (4 * ((k : ℝ) + 14) ^ 2 - 10 * ((k : ℝ) + 14) + 8) / d1 - 1 ≤
        (4 * (((k + 1 : ℕ) : ℝ) + 14) ^ 2 - 10 * (((k + 1 : ℕ) : ℝ) + 14) + 8) /
          (3 * (((k + 1 : ℕ) : ℝ) + 20)) * ((2 * s + 9) * (2 * s - 7) / d3) * ((2 * s + 1) / d4)
      push_cast; change _ ≤ _ / d2 * _ * _; rw [hse, hse1]
      field_simp [hd1.ne', hd2.ne', hd3.ne', hd4.ne']; linarith
    have hfp : 0 ≤ (2 * s + 9) * (2 * s - 7) / ((2 * s + 3) * (2 * s + 2)) :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)
    calc (R k - 1) * u k ≤ R (k + 1) * (((2 * s + 9) * (2 * s - 7) / ((2 * s + 3) * (2 * s + 2)) *
            coeffD4 (k + 14)) * (((2 * s + 1) / (2 * s + 1 + 2 * (1 / 4))) * g (k + 14))) :=
          (mul_le_mul_of_nonneg_right hrat hup.le).trans_eq (by dsimp [u]; ring)
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr
          (mul_nonneg hfp (hd4_pos (k + 14) (by omega)).le)) hRn
  have hlim : Tendsto (fun k : ℕ => (R k - 1) * u k) atTop (𝓝 0) := squeeze_zero_norm (fun k => by
      set s : ℝ := (k : ℝ) + 14
      have hs14 : (14 : ℝ) ≤ s := by simp only [s]; exact_mod_cast Nat.le_add_left 14 k
      have hR0 : 0 ≤ R k - 1 := by
        simp only [R]; rw [sub_nonneg, le_div_iff₀ (by positivity)]; nlinarith only [hs14]
      have hRu : R k - 1 ≤ 2 * (s + 1) := by
        simp only [R]; rw [sub_le_iff_le_add, div_le_iff₀ (by positivity)]; nlinarith only [hs14]
      have hdu : coeffD4 (k + 14) ≤ 8 / (s + 1) := by
        change (2 * ((k + 14 : ℕ) : ℝ) + 3) * (2 * ((k + 14 : ℕ) : ℝ) + 5) *
          (2 * ((k + 14 : ℕ) : ℝ) + 7) / ((2 * ((k + 14 : ℕ) : ℝ) - 7) *
          (2 * ((k + 14 : ℕ) : ℝ) - 5) * (2 * ((k + 14 : ℕ) : ℝ) - 3)) *
          sqrtBinom (k + 14) ≤ 8 / (s + 1)
        have hsb : sqrtBinom (k + 14) ≤ 1 / (s + 1) := by
          simpa [s, add_assoc] using sqrtBinom_le_inv (k + 14)
        have hfr : (2 * ((k + 14 : ℕ) : ℝ) + 3) * (2 * ((k + 14 : ℕ) : ℝ) + 5) *
            (2 * ((k + 14 : ℕ) : ℝ) + 7) / ((2 * ((k + 14 : ℕ) : ℝ) - 7) *
            (2 * ((k + 14 : ℕ) : ℝ) - 5) * (2 * ((k + 14 : ℕ) : ℝ) - 3)) ≤ 8 := by
          rw [show ((k + 14 : ℕ) : ℝ) = s by simp [s],
            div_le_iff₀ (mul_pos (mul_pos (by linarith) (by linarith)) (by linarith))]
          have m1 : (2 * s + 3) * (2 * s + 5) ≤ 4 * ((2 * s - 7) * (2 * s - 5)) := by
            nlinarith only [hs14]
          have m2 : 0 ≤ (2 * s - 7) * (2 * s - 5) := mul_nonneg (by linarith) (by linarith)
          nlinarith only [hs14, m1, m2]
        simpa [div_eq_mul_inv, mul_comm] using
          mul_le_mul hfr hsb (sqrtBinom_pos _).le (by norm_num)
      have hgp : 0 < g (k + 14) := by positivity
      rw [norm_of_nonneg (mul_nonneg hR0 (mul_nonneg (hd4_pos _ (by omega)).le hgp.le))]
      calc (R k - 1) * (coeffD4 (k + 14) * g (k + 14))
          ≤ 2 * (s + 1) * (8 / (s + 1) * g (k + 14)) := mul_le_mul hRu
            (mul_le_mul_of_nonneg_right hdu hgp.le)
            (mul_nonneg (hd4_pos _ (by omega)).le hgp.le) (by linarith)
        _ = 16 * g (k + 14) := by field_simp [(show (0 : ℝ) < s + 1 by linarith).ne']; ring)
      (tendsto_rpow_tail_zero (by norm_num) 14 16)
  have htail : (163 / 15 : ℝ) * u 0 ≤ ∑' k : ℕ, u k := by
    have h := gosper_le_tsum ((_root_.summable_nat_add_iff 14).mpr hs) hstep hlim
    rwa [show R 0 = 163 / 15 by norm_num [R]] at h
  clear hd4_pos hd4_ratio hstep hlim
  have ql : ∀ a c j : ℕ, 0 < c → a ^ 4 * (2 * j + 1) ≤ 2 * c ^ 4 → (a : ℝ) / c ≤ g j :=
    fun a c j hc h => by simpa [g] using rpow_nat_lb a c j 1 4 hc (by omega) (by simpa using h)
  have qu : ∀ a c j : ℕ, 0 < c → 2 * c ^ 4 ≤ a ^ 4 * (2 * j + 1) → g j ≤ (a : ℝ) / c :=
    fun a c j hc h => by simpa [g] using rpow_nat_ub a c j 1 4 hc (by omega) (by simpa using h)
  have sb6 : sqrtBinom 6 = 21 / 1024 := by rw [sqrtBinom, sb5_val]; norm_num
  have sb7 : sqrtBinom 7 = 33 / 2048 := by rw [sqrtBinom, sb6]; norm_num
  have sb8 : sqrtBinom 8 = 429 / 32768 := by rw [sqrtBinom, sb7]; norm_num
  have sb9 : sqrtBinom 9 = 715 / 65536 := by rw [sqrtBinom, sb8]; norm_num
  have sb10 : sqrtBinom 10 = 2431 / 262144 := by rw [sqrtBinom, sb9]; norm_num
  have sb11 : sqrtBinom 11 = 4199 / 524288 := by rw [sqrtBinom, sb10]; norm_num
  have sb12 : sqrtBinom 12 = 29393 / 4194304 := by rw [sqrtBinom, sb11]; norm_num
  have sb13 : sqrtBinom 13 = 52003 / 8388608 := by rw [sqrtBinom, sb12]; norm_num
  have sb14 : sqrtBinom 14 = 185725 / 33554432 := by rw [sqrtBinom, sb13]; norm_num
  have b0 : (237841 : ℝ) / 200000 ≤ g 0 := ql 237841 200000 0 (by omega) (by norm_num)
  have b1 : g 1 ≤ (180721 : ℝ) / 200000 := qu 180721 200000 1 (by omega) (by norm_num)
  have b2 : (79527 : ℝ) / 100000 ≤ g 2 := ql 79527 100000 2 (by omega) (by norm_num)
  have b3 : g 3 ≤ (146223 : ℝ) / 200000 := qu 146223 200000 3 (by omega) (by norm_num)
  have b4 : (137317 : ℝ) / 200000 ≤ g 4 := ql 137317 200000 4 (by omega) (by norm_num)
  have b5 : (65299 : ℝ) / 100000 ≤ g 5 := ql 65299 100000 5 (by omega) (by norm_num)
  have b6 : (15657 : ℝ) / 25000 ≤ g 6 := ql 15657 25000 6 (by omega) (by norm_num)
  have b7 : (24171 : ℝ) / 40000 ≤ g 7 := ql 24171 40000 7 (by omega) (by norm_num)
  have b8 : (117131 : ℝ) / 200000 ≤ g 8 := ql 117131 200000 8 (by omega) (by norm_num)
  have b9 : (113919 : ℝ) / 200000 ≤ g 9 := ql 113919 200000 9 (by omega) (by norm_num)
  have b10 : (1736 : ℝ) / 3125 ≤ g 10 := ql 1736 3125 10 (by omega) (by norm_num)
  have b11 : (54303 : ℝ) / 100000 ≤ g 11 := ql 54303 100000 11 (by omega) (by norm_num)
  have b12 : (21273 : ℝ) / 40000 ≤ g 12 := ql 21273 40000 12 (by omega) (by norm_num)
  have b13 : (52169 : ℝ) / 100000 ≤ g 13 := ql 52169 100000 13 (by omega) (by norm_num)
  have b14 : (102491 : ℝ) / 200000 ≤ g 14 := ql 102491 200000 14 (by omega) (by norm_num)
  have hd4e : ∀ m : ℕ, coeffD4 (m + 4) =
      (2 * ((m + 4 : ℕ) : ℝ) + 3) * (2 * ((m + 4 : ℕ) : ℝ) + 5) *
        (2 * ((m + 4 : ℕ) : ℝ) + 7) / ((2 * ((m + 4 : ℕ) : ℝ) - 7) *
        (2 * ((m + 4 : ℕ) : ℝ) - 5) * (2 * ((m + 4 : ℕ) : ℝ) - 3)) * sqrtBinom (m + 4) :=
    fun _ => rfl
  have hu0 : u 0 = (550715 / 33554432 : ℝ) * g 14 := by
    change coeffD4 (10 + 4) * g 14 = _; rw [hd4e 10, sb14]; norm_num
  simp only [sum_range_succ, sum_range_zero, zero_add]
  change 0 < coeffD4 0 * g 0 + coeffD4 1 * g 1 + coeffD4 2 * g 2 + coeffD4 3 * g 3 +
    coeffD4 (0 + 4) * g 4 + coeffD4 (1 + 4) * g 5 + coeffD4 (2 + 4) * g 6 +
    coeffD4 (3 + 4) * g 7 + coeffD4 (4 + 4) * g 8 + coeffD4 (5 + 4) * g 9 +
    coeffD4 (6 + 4) * g 10 + coeffD4 (7 + 4) * g 11 + coeffD4 (8 + 4) * g 12 +
    coeffD4 (9 + 4) * g 13 + ∑' k : ℕ, u k
  simp only [hd4e]
  rw [show coeffD4 0 = 1 from rfl, show coeffD4 1 = -21 / 2 from rfl,
    show coeffD4 2 = 231 / 8 from rfl, show coeffD4 3 = -429 / 16 from rfl,
    sb4_val, sb5_val, sb6, sb7, sb8, sb9, sb10, sb11, sb12, sb13]
  norm_num; linarith

theorem evenThreshold_two_four_bounds :
    evenThreshold 2 < 1 / 4 ∧ 1 / 4 < evenThreshold 1 ∧ evenThreshold 1 < 7 / 25 ∧
      gammaMoment (1 / 4) 4 < 0 ∧ 0 < gammaMoment (1 / 4) 2 := by
  have h2p := gammaMoment_two_quarter_pos; have h2n := gammaMoment_two_seven25_neg
  have h4n := gammaMoment_four_quarter_neg
  obtain ⟨_, _, hz1, hp1, hn1, _⟩ := even_mode_unique_threshold (n := 1) le_rfl
  obtain ⟨_, _, hz2, hp2, _, _⟩ := even_mode_unique_threshold (n := 2) (by omega)
  refine ⟨?_, ?_, ?_, h4n, h2p⟩
  · by_contra h; rcases eq_or_lt_of_le (le_of_not_gt h) with e | g
    · rw [← e] at hz2; norm_num at hz2 h4n; linarith
    · have := hp2 (1 / 4) (by norm_num) g; norm_num at this; linarith
  · by_contra h; rcases eq_or_lt_of_le (le_of_not_gt h) with e | g
    · rw [e] at hz1; norm_num at hz1 h2p; linarith
    · have := hn1 (1 / 4) g (by norm_num); norm_num at this; linarith
  · by_contra h; rcases eq_or_lt_of_le (le_of_not_gt h) with e | g
    · rw [← e] at hz1; norm_num at hz1 h2n; linarith
    · have := hp1 (7 / 25) (by norm_num) g; norm_num at this; linarith

/-- Complete two-dimensional characterization of all pairwise sign implications among
gamma-ratio moments: for integers `k₀ ≥ 1` and `k ≥ 1`, the implication
`(-1)^{k₀} M_{k₀}(α) ≤ 0 → (-1)^k M_k(α) ≤ 0` holds across all `α ∈ (0, 1)` if and only if
`k` is odd or (`k₀` is even and `k₀ ≤ k`). -/
theorem signed_moment_implication_iff {k₀ k : ℕ} (hk₀ : 1 ≤ k₀) (hk : 1 ≤ k) :
    (∀ α : ℝ, 0 < α → α < 1 →
      (-1 : ℝ) ^ k₀ * gammaMoment α k₀ ≤ 0 → (-1 : ℝ) ^ k * gammaMoment α k ≤ 0) ↔
      (Odd k ∨ (Even k₀ ∧ k₀ ≤ k)) := by
  constructor
  · intro himp
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · right
      have hm : 1 ≤ m := by omega
      rcases Nat.even_or_odd' k₀ with ⟨n, rfl | rfl⟩
      · refine ⟨⟨n, by ring⟩, ?_⟩
        by_contra hgt
        have hmn : m < n := by omega
        obtain ⟨_, hlt, hnh⟩ := evenThreshold_strictAnti hm hmn
        obtain ⟨hn0, _, _, _, hn_neg, _⟩ := even_mode_unique_threshold (show 1 ≤ n by omega)
        obtain ⟨_, _, _, hm_pos, _, _⟩ := even_mode_unique_threshold hm
        set α := (evenThreshold n + evenThreshold m) / 2; have hα0 : 0 < α := by simp [α]; linarith
        have hα1 : α < 1 := by simp [α]; linarith
        have h1 : (-1 : ℝ) ^ (2 * n) * gammaMoment α (2 * n) ≤ 0 := by
          rw [Even.neg_one_pow ⟨n, by ring⟩, one_mul]
          exact (hn_neg α (by simp [α]; linarith) hα1).le
        have h2 := himp α hα0 hα1 h1; rw [Even.neg_one_pow ⟨m, by ring⟩, one_mul] at h2
        linarith [hm_pos α hα0 (by simp [α]; linarith)]
      · exfalso
        obtain ⟨hm0, hmh, _, hm_pos, _, _⟩ := even_mode_unique_threshold hm
        set α := evenThreshold m / 2; have hα0 : 0 < α := half_pos hm0
        have hα1 : α < 1 := by simp [α]; linarith
        have h1 : (-1 : ℝ) ^ (2 * n + 1) * gammaMoment α (2 * n + 1) ≤ 0 :=
          ((odd_gammaMoment_pos hα0 hα1).2.1 _ ⟨n, rfl⟩).le
        have h2 := himp α hα0 hα1 h1; rw [Even.neg_one_pow ⟨m, by ring⟩, one_mul] at h2
        linarith [hm_pos α hα0 (by simp [α]; linarith)]
    · exact Or.inl ⟨m, rfl⟩
  · rintro (hodd | ⟨heven, hle⟩) α hα0 hα1 hM
    · exact ((odd_gammaMoment_pos hα0 hα1).2.1 k hodd).le
    · rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
      · obtain ⟨n, rfl⟩ := heven
        rw [← two_mul] at hM hle; rw [Even.neg_one_pow ⟨n, by ring⟩, one_mul] at hM
        rw [Even.neg_one_pow ⟨m, by ring⟩, one_mul]
        rcases eq_or_lt_of_le (show n ≤ m by omega) with rfl | hlt
        · exact hM
        · exact (even_gammaMoment_hierarchy hα0 hα1 (by omega) hlt hM).le
      · exact ((odd_gammaMoment_pos hα0 hα1).2.1 _ ⟨m, rfl⟩).le

/-- Uniqueness of the governing index `k₀ = 2`: among all integers `k₀ ≥ 1`, `k₀ = 2` is the
unique index such that `(-1)^{k₀} M_{k₀}(α) ≤ 0` implies `(-1)^k M_k(α) ≤ 0` for all `k ≥ 1`
and all `α ∈ (0, 1)`. -/
theorem unique_governing_index {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    (∀ α : ℝ, 0 < α → α < 1 → (-1 : ℝ) ^ k₀ * gammaMoment α k₀ ≤ 0 →
      ∀ k : ℕ, 1 ≤ k → (-1 : ℝ) ^ k * gammaMoment α k ≤ 0) ↔ k₀ = 2 := by
  constructor
  · intro h
    have h2 : Odd 2 ∨ (Even k₀ ∧ k₀ ≤ 2) :=
      (signed_moment_implication_iff hk₀ (by omega : 1 ≤ 2)).mp
        fun α h0 h1 hm => h α h0 h1 hm 2 (by omega)
    rcases h2 with ⟨m, hm⟩ | ⟨⟨m, rfl⟩, hle⟩ <;> omega
  · rintro rfl α h0 h1 hm k hk
    rw [show (-1 : ℝ) ^ 2 = 1 by norm_num, one_mul] at hm; exact mathoverflow_512616 α h0 h1 hm k hk
private lemma two_log_cosh_le_sq {u : ℝ} (hu : 0 ≤ u) :
    2 * log (cosh u) ≤ u ^ 2 := by
  have hsh : ∀ t : ℝ, 0 ≤ t → 0 ≤ t * cosh t - sinh t := fun t ht =>
    mono_nonneg_Ici (f' := fun s => s * sinh s) (by simp) (fun s _ => (((hasDerivAt_id' s).fun_mul
        (hasDerivAt_cosh_real s)).sub (hasDerivAt_sinh_real s)).congr_deriv (by ring))
      (fun s hs => mul_nonneg hs (le_trans hs (sinh_ge_self_nonneg hs))) ht
  have hv := mono_nonneg_Ici (f := fun w => w ^ 2 - 2 * log (cosh w))
    (f' := fun t => 2 * (t * cosh t - sinh t) / cosh t) (by simp)
    (fun t _ => ((hasDerivAt_pow 2 t).sub
      (((hasDerivAt_cosh_real t).log (cosh_pos t).ne').const_mul 2)).congr_deriv
      (by field_simp [(cosh_pos t).ne']; norm_num; ring))
    (fun t ht => div_nonneg (by linarith [hsh t ht]) (cosh_pos t).le) hu
  linarith
private lemma two_log_cosh_ge_half_sq {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 / 2 ≤ 2 * log (cosh u) := by
  have g1 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - exp (-s) := fun s hs =>
    sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith))
  have g2 : ∀ s : ℝ, 0 ≤ s → 0 ≤ exp (-s) - (1 - s) := fun s hs =>
    mono_nonneg_Ici (by simp) (fun t _ => (((hasDerivAt_id' t).fun_neg.exp).fun_sub
      ((hasDerivAt_id' t).const_sub 1)).congr_deriv (by ring)) g1 hs
  have g3 : ∀ s : ℝ, 0 ≤ s → 0 ≤ 1 - s + s ^ 2 / 2 - exp (-s) := fun s hs =>
    mono_nonneg_Ici (by norm_num) (fun t _ => ((((hasDerivAt_id' t).const_sub 1).fun_add
      ((hasDerivAt_pow 2 t).div_const 2)).fun_sub ((hasDerivAt_id' t).fun_neg.exp)).congr_deriv
      (by norm_num; ring)) g2 hs
  have h2 : 0 ≤ exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6) :=
    mono_nonneg_Ici (by norm_num) (fun t _ => (((hasDerivAt_id' t).fun_neg.exp).fun_sub
      ((((hasDerivAt_id' t).const_sub 1).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
        ((hasDerivAt_pow 3 t).div_const 6))).congr_deriv (by norm_num; ring)) g3 hu0
  have h1 := sum_le_exp_of_nonneg hu0 4
  simp only [sum_range_succ, sum_range_zero, Nat.factorial] at h1; norm_num at h1
  have hch : 1 + u ^ 2 / 2 ≤ cosh u := by rw [cosh_eq]; linarith [pow_nonneg hu0 4]
  have hlog := (log_one_add_pade (by positivity : 0 ≤ u ^ 2 / 2)).1.trans
    (log_le_log (by positivity) hch)
  have hq : u ^ 2 / 4 ≤ 2 * (u ^ 2 / 2) / (2 + u ^ 2 / 2) := by
    have hu2 : u ^ 2 ≤ 1 := by nlinarith only [hu0, hu1]
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith only [hu2, sq_nonneg u]
  linarith
private lemma sinh_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    sinh u ≤ 2 * u := by
  have hd : ∀ t : ℝ, HasDerivAt (fun w : ℝ => 2 * w - sinh w) (2 - cosh t) t :=
    fun t => (((hasDerivAt_id' t).const_mul 2).sub (hasDerivAt_sinh_real t)).congr_deriv (by ring)
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (1 / 2))
    (fun t _ => (hd t).continuousAt.continuousWithinAt)
    (fun t _ => (hd t).hasDerivWithinAt) fun t ht => by
      have ⟨h0, h1⟩ := interior_subset ht; rw [cosh_eq]
      linarith [exp_le_exp.mpr (by linarith : t ≤ 1),
        exp_le_one_iff.mpr (by linarith : -t ≤ 0), exp_one_lt_d9]
  simpa using hm ⟨le_rfl, by norm_num⟩ ⟨hu0, hu1⟩ hu0
private lemma normEvenLaplace_split {α L : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hL : 0 < L) :
    IntegrableOn (fun u : ℝ => exp (-(L * u)) * (upperSpectralKernel α u / sin (π * α))) (Ioi 0) ∧
    IntegrableOn (fun u : ℝ => exp (-(L * u)) * (2 * log (cosh u)) ^ α) (Ioi 0) ∧
    normEvenLaplace α L = (∫ u in Ioi (0 : ℝ), exp (-(L * u)) *
        (upperSpectralKernel α u / sin (π * α))) -
      ∫ u in Ioi (0 : ℝ), exp (-(L * u)) * (2 * log (cosh u)) ^ α := by
  have hsp : 0 < sin (π * α) := sin_pi_mul_pos hα0 hα1
  obtain ⟨hiu, hil⟩ := integrableOn_exp_mul_spectralKernels hα0 hα1 hL
  have h1 : IntegrableOn (fun u : ℝ => exp (-(L * u)) *
      (upperSpectralKernel α u / sin (π * α))) (Ioi 0) :=
    IntegrableOn.congr_fun (hiu.div_const _) (fun _ _ => mul_div_assoc _ _ _) measurableSet_Ioi
  have h2 : IntegrableOn (fun u : ℝ =>
      exp (-(L * u)) * (2 * log (cosh u)) ^ α) (Ioi 0) :=
    IntegrableOn.congr_fun (hil.div_const (sin (π * α)))
      (fun _ _ => by dsimp [lowerSpectralKernel]; field_simp [hsp.ne']) measurableSet_Ioi
  refine ⟨h1, h2, ?_⟩
  rw [← integral_sub h1 h2]; unfold normEvenLaplace normEvenKernel upperSpectralKernel
  exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
private lemma normEvenLaplace_pos_above {L ε : ℝ} (hε0 : 0 < ε) (hL : 40 ≤ L)
    (hlog : 10 ≤ log L)
    (hαp : (1 + ε) * log (log L) / (2 * log L) < 1 / 4)
    (hG : Gamma (2 * ((1 + ε) * log (log L) / (2 * log L)) + 1) ≤ 2)
    (hpe : 32 * exp 1 < log L ^ ε) :
    0 < normEvenLaplace ((1 + ε) * log (log L) / (2 * log L)) L := by
  set αp := (1 + ε) * log (log L) / (2 * log L); have hLp : 0 < L := by linarith
  have hlgp : 0 < log L := by linarith
  have hllp : 0 < log (log L) := log_pos (by linarith); have hα0 : 0 < αp := by positivity
  have hsp : 0 < sin (π * αp) := sin_pi_mul_pos hα0 (by linarith [hαp])
  obtain ⟨hi1, hi2, hspK⟩ := normEvenLaplace_split hα0 (by linarith) hLp; rw [hspK, sub_pos]
  have hIm : ∫ u in Ioi (0 : ℝ), exp (-(L * u)) * (2 * log (cosh u)) ^ αp ≤
      2 * L⁻¹ * log L ^ (-(1 + ε)) := by
    have hg := integral_rpow_mul_exp_neg_mul_rpow (b := L) one_pos (by linarith : -1 < 2 * αp) hLp
    simp only [div_one, mul_one, rpow_one] at hg
    have hgp : 0 < L ^ (-(2 * αp + 1)) * Gamma (2 * αp + 1) :=
      mul_pos (rpow_pos_of_pos hLp _) (Gamma_pos_of_pos (by linarith))
    have hgi : IntegrableOn (fun u : ℝ => u ^ (2 * αp) * exp (-L * u)) (Ioi 0) := by
      by_contra hni; rw [integral_undef hni] at hg; exact hgp.ne' hg.symm
    refine ((setIntegral_mono_on hi2 hgi measurableSet_Ioi fun u (hu : 0 < u) => ?_).trans_eq
      hg).trans ?_
    · have hlc := rpow_le_rpow (mul_pos zero_lt_two (log_cosh_pos hu)).le
        (two_log_cosh_le_sq hu.le) hα0.le
      rw [← rpow_natCast u 2, ← rpow_mul hu.le, Nat.cast_ofNat] at hlc
      simpa only [neg_mul, mul_comm (exp _)] using mul_le_mul_of_nonneg_left hlc (exp_pos _).le
    · have hLr : L ^ (-(2 * αp + 1)) = L⁻¹ * log L ^ (-(1 + ε)) := by
        rw [show -(2 * αp + 1) = -1 + -(2 * αp) by ring, rpow_add hLp, rpow_neg_one,
          rpow_def_of_pos hLp, rpow_def_of_pos hlgp]
        congr 2; simp only [αp]; field_simp [hlgp.ne']
      rw [hLr]; exact (mul_le_mul_of_nonneg_left hG (by positivity)).trans_eq (by ring)
  have hIp : 1 / (16 * exp 1) * L⁻¹ * (log L)⁻¹ ≤
      ∫ u in Ioi (0 : ℝ), exp (-(L * u)) * (upperSpectralKernel αp u / sin (π * αp)) := by
    set c := exp (-1) / (8 * log L); have h2Li : 0 < 1 / (2 * L) := by positivity
    refine le_trans (le_of_eq ?_) ((setIntegral_mono_on
      (s := Ioc (1 / (2 * L)) (1 / L)) (integrableOn_const (C := c) (hs := by simp))
      (hi1.mono_set (fun _ h => lt_trans h2Li h.1)) measurableSet_Ioc fun u hu => ?_).trans
      (setIntegral_mono_set hi1
        (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ => mul_nonneg (exp_pos _).le
          (div_pos (upperSpectralKernel_pos hα0 (by linarith)) hsp).le)
        (Eventually.of_forall fun u hu => lt_trans h2Li hu.1)))
    · rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
        show 1 / L - 1 / (2 * L) = (2 * L)⁻¹ by field_simp [hLp.ne']; ring,
        toReal_ofReal (by positivity)]
      simp only [c, exp_neg]; field_simp [hLp.ne', hlgp.ne', (exp_pos 1).ne']; ring
    · have hu0 : 0 < u := lt_trans (by positivity) hu.1
      have hex : exp (-1) ≤ exp (-(L * u)) := exp_le_exp.mpr (neg_le_neg
        ((mul_le_mul_of_nonneg_left hu.2 hLp.le).trans_eq (mul_one_div_cancel hLp.ne')))
      have hR1 : 1 ≤ spectralRadius u ^ αp := one_le_rpow (by
        unfold spectralRadius
        exact one_le_sqrt.mpr (by nlinarith only [pi_gt_three, sq_nonneg (log (sinh u))])) hα0.le
      set s := -(2 * log (sinh u))
      have hhu : u ≤ 1 / 2 :=
        hu.2.trans (by rw [one_div, one_div]; exact inv_anti₀ zero_lt_two (by linarith))
      have hshu : sinh u ≤ 2 / L := (sinh_le_two_mul hu0.le hhu).trans
        (by rw [show 2 / L = 2 * (1 / L) by ring]; exact mul_le_mul_of_nonneg_left hu.2 zero_le_two)
      have hs_pi : π ≤ s := by
        have hl := log_le_log (sinh_pos_of_pos hu0) hshu
        rw [log_div two_ne_zero hLp.ne'] at hl; simp only [s]; linarith [log_two_lt_d9, pi_lt_four]
      have hs_ub : s ≤ 4 * log L := by
        have hl := log_le_log (by positivity) (hu.1.le.trans (sinh_ge_self_nonneg hu0.le))
        rw [one_div, log_inv, log_mul two_ne_zero hLp.ne'] at hl
        simp only [s]; linarith [log_two_lt_d9]
      have hθ := spectralAngle_mem_Ioo (u := u)
      have hθl : π / (8 * log L) ≤ spectralAngle u := by
        rw [show spectralAngle u = thetaX (-s) by unfold spectralAngle thetaX; simp [s]]
        exact (div_le_div_of_nonneg_left pi_pos.le
          (mul_pos zero_lt_two (lt_of_lt_of_le pi_pos hs_pi))
          (by linarith [hs_ub])).trans (arctan_inv_bound hs_pi)
      have hst : 0 < sin (αp * spectralAngle u) :=
        sin_pos_of_pos_of_lt_pi (mul_pos hα0 hθ.1) (mul_lt_pi (by linarith) hθ)
      have hm := (div_le_div_iff₀ hst hsp).mp ((self_div_sin_strictMono
        ⟨mul_pos hα0 hθ.1, mul_lt_pi (by linarith) hθ⟩
        ⟨mul_pos pi_pos hα0, pi_mul_lt (by linarith)⟩
        (by linarith only [mul_lt_mul_of_pos_left hθ.2 hα0])).le)
      have hsr : 1 / (8 * log L) ≤ sin (αp * spectralAngle u) / sin (π * αp) :=
        calc 1 / (8 * log L) ≤ spectralAngle u / π := (div_le_div_iff₀ (by positivity) pi_pos).mpr
                (by have := (div_le_iff₀ (by positivity : 0 < 8 * log L)).mp hθl; linarith)
          _ ≤ sin (αp * spectralAngle u) / sin (π * αp) := (div_le_div_iff₀ pi_pos hsp).mpr
                (le_of_mul_le_mul_left (a := αp) (by linarith [hm]) hα0)
      rw [show c = exp (-1) * (1 * (1 / (8 * log L))) by simp only [c]; ring,
        show upperSpectralKernel αp u / sin (π * αp) =
          spectralRadius u ^ αp * (sin (αp * spectralAngle u) / sin (π * αp)) by
          unfold upperSpectralKernel; ring]
      exact mul_le_mul hex (mul_le_mul hR1 hsr (by positivity) (by positivity))
        (by positivity) (exp_pos _).le
  have hinv : (log L ^ ε)⁻¹ < (32 * exp 1)⁻¹ := inv_strictAnti₀ (by positivity) hpe
  have hrp : log L ^ (-(1 + ε)) = (log L)⁻¹ * (log L ^ ε)⁻¹ := by
    rw [show -(1 + ε) = -1 + -ε by ring, rpow_add hlgp, rpow_neg_one, rpow_neg hlgp.le]
  have hcmp := mul_lt_mul_of_pos_left hinv (show 0 < 2 * L⁻¹ * (log L)⁻¹ by positivity)
  rw [hrp] at hIm
  have heq : 2 * L⁻¹ * (log L)⁻¹ * (32 * exp 1)⁻¹ = 1 / (16 * exp 1) * L⁻¹ * (log L)⁻¹ := by ring
  linarith
private lemma normEvenLaplace_lower_lb {L ε αm : ℝ} (hL : 40 ≤ L) (hLp : 0 < L)
    (hlgp : 0 < log L) (hα0 : 0 < αm) (hα14 : αm < 1 / 4)
    (hαm : αm = (1 - ε) * log (log L) / (2 * log L))
    (hi2 : IntegrableOn (fun u : ℝ => exp (-(L * u)) * (2 * log (cosh u)) ^ αm) (Ioi 0)) :
    1 / (8 * exp 1) * L⁻¹ * log L ^ (-(1 - ε)) ≤
      ∫ u in Ioi (0 : ℝ), exp (-(L * u)) * (2 * log (cosh u)) ^ αm := by
  set c := exp (-1) * ((1 / 4 : ℝ) * L ^ (-(2 * αm))); have h2Li : 0 < 1 / (2 * L) := by positivity
  refine le_trans (le_of_eq ?_) ((setIntegral_mono_on
    (s := Ioc (1 / (2 * L)) (1 / L)) (integrableOn_const (C := c) (hs := by simp))
    (hi2.mono_set (fun _ h => lt_trans h2Li h.1)) measurableSet_Ioc fun u hu => ?_).trans
    (setIntegral_mono_set hi2 (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) =>
        mul_nonneg (exp_pos _).le (rpow_pos_of_pos (mul_pos zero_lt_two (log_cosh_pos hu)) _).le)
      (Eventually.of_forall fun u hu => lt_trans h2Li hu.1)))
  · have hLr : L ^ (-(2 * αm)) = log L ^ (-(1 - ε)) := by
      rw [rpow_def_of_pos hLp, rpow_def_of_pos hlgp]
      congr 1; rw [hαm]; field_simp [hlgp.ne']
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
      show 1 / L - 1 / (2 * L) = (2 * L)⁻¹ by field_simp [hLp.ne']; ring,
      toReal_ofReal (by positivity)]
    simp only [c, hLr, exp_neg]; field_simp [hLp.ne', (exp_pos 1).ne']; ring
  · have hu0 : 0 < u := lt_trans (by positivity) hu.1
    have hex : exp (-1) ≤ exp (-(L * u)) := exp_le_exp.mpr (neg_le_neg
      ((mul_le_mul_of_nonneg_left hu.2 hLp.le).trans_eq (mul_one_div_cancel hLp.ne')))
    have h1 : 1 / (8 * L ^ 2) ≤ 2 * log (cosh u) :=
      ((by field_simp [hLp.ne']; ring : (1 : ℝ) / (8 * L ^ 2) = (1 / (2 * L)) ^ 2 / 2).trans_le
        (div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hu.1.le) zero_le_two)).trans
        (two_log_cosh_ge_half_sq hu0.le (hu.2.trans (div_le_one_of_le₀ (by linarith) hLp.le)))
    have h8 : (8 : ℝ) ^ αm ≤ 4 :=
      (rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : αm ≤ 1 / 2)).trans
        (by rw [← sqrt_eq_rpow]; exact sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
    have hlc : (1 / 4 : ℝ) * L ^ (-(2 * αm)) ≤ (2 * log (cosh u)) ^ αm := by
      refine le_trans ?_ (rpow_le_rpow (by positivity) h1 hα0.le)
      rw [one_div (8 * L ^ 2), inv_rpow (by positivity),
        mul_rpow (by norm_num) (sq_nonneg L), mul_inv, ← rpow_natCast L 2,
        ← rpow_mul hLp.le, ← rpow_neg hLp.le, Nat.cast_ofNat, one_div]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) h8) (by positivity)
    exact mul_le_mul (a := exp (-1)) hex hlc (by positivity) (exp_pos _).le
private lemma normEvenLaplace_neg_below {L ε : ℝ} (hε14 : ε ≤ 1 / 4) (hL : 40 ≤ L)
    (hlog : 10 ≤ log L) (hll : 1 ≤ log (log L))
    (hαm : (1 - ε) * log (log L) / (2 * log L) < 1 / 4)
    (hsq : log (log L) ^ 2 / (2 * log L) < log 2)
    (hpe : 8 * exp 1 * (4 * π + 1) < log L ^ ε)
    (hts : L * log L ^ 2 * exp (-(sqrt L / 2)) *
      (2 * ∫ u in Ioi (0 : ℝ), exp (-(1 * u)) * (5 + 2 * u)) ≤ 1) :
    normEvenLaplace ((1 - ε) * log (log L) / (2 * log L)) L < 0 := by
  set αm := (1 - ε) * log (log L) / (2 * log L); have hLp : 0 < L := by linarith
  have hlgp : 0 < log L := by linarith
  have hα0 : 0 < αm := div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  have hsp : 0 < sin (π * αm) := sin_pi_mul_pos hα0 (by linarith [hαm])
  have hsg : 2 * αm ≤ sin (π * αm) :=
    (by field_simp [pi_ne_zero] : 2 * αm = 2 / π * (π * αm)).trans_le
      (mul_le_sin (mul_pos pi_pos hα0).le (by nlinarith only [pi_pos, hαm]))
  obtain ⟨hi1, hi2, hspK⟩ := normEvenLaplace_split hα0 (by linarith) hLp; rw [hspK, sub_neg]
  have hIm := normEvenLaplace_lower_lb hL hLp hlgp hα0 hαm rfl hi2; set r := (sqrt L)⁻¹
  have hrp : 0 < r := inv_pos.mpr (sqrt_pos.mpr hLp)
  have hspI : ∫ u in Ioi (0 : ℝ), exp (-(L * u)) *
      (upperSpectralKernel αm u / sin (π * αm)) = (∫ u in Ioc 0 r, exp (-(L * u)) *
        (upperSpectralKernel αm u / sin (π * αm))) +
      ∫ u in Ioi r, exp (-(L * u)) * (upperSpectralKernel αm u / sin (π * αm)) := by
    rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hi1.mono_set Ioc_subset_Ioi_self) (hi1.mono_set (Ioi_subset_Ioi hrp.le)),
      Ioc_union_Ioi_eq_Ioi hrp.le]
  have hp1 : ∫ u in Ioc 0 r, exp (-(L * u)) * (upperSpectralKernel αm u / sin (π * αm)) ≤
      4 * π * L⁻¹ * (log L)⁻¹ := by
    set M := 2 * π * log L ^ (αm - 1)
    have hei := (integrableOn_exp_mul_Ioi (by linarith : -L < 0) 0).const_mul M
    have h1 : ∫ u in Ioc 0 r, exp (-(L * u)) *
        (upperSpectralKernel αm u / sin (π * αm)) ≤ M * L⁻¹ := by
      refine ((setIntegral_mono_on (hi1.mono_set Ioc_subset_Ioi_self)
        (IntegrableOn.mono_set hei Ioc_subset_Ioi_self) measurableSet_Ioc fun u hu => ?_).trans
        (setIntegral_mono_set hei (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ =>
          by positivity) (Eventually.of_forall fun _ hu => hu.1))).trans_eq ?_
      · have hsh : sinh u ≤ 2 * r := (sinh_le_two_mul hu.1.le (hu.2.trans
          (by rw [one_div]
              exact inv_anti₀ zero_lt_two (le_sqrt_of_sq_le (by linarith))))).trans
          (by linarith [hu.2])
        set s := -(2 * log (sinh u))
        have hsl : log L / 2 ≤ s := by
          have hl := log_le_log (sinh_pos_of_pos hu.1) hsh
          rw [log_mul two_ne_zero hrp.ne', log_inv, log_sqrt hLp.le] at hl
          simp only [s]; linarith [log_two_lt_d9]
        have hs0 : 0 < s := by linarith
        have hr2 : spectralRadius u ≤ 2 * s := sqrt_le_iff.mpr ⟨by positivity,
          by rw [show 4 * log (sinh u) ^ 2 = s ^ 2 by simp only [s]; ring]
             nlinarith only [hlog, hsl, pi_lt_four, pi_pos]⟩
        have hlt1 : sinh u < 1 := by by_contra hge; linarith [log_nonneg (le_of_not_gt hge)]
        have hth : spectralAngle u ≤ π / s := by
          rw [spectralAngle_eq_arctan_inv hu.1 hlt1, show 2 * -log (sinh u) = s by simp [s]]
          exact arctan_le_self_nonneg (by positivity)
        have hθ := spectralAngle_mem_Ioo (u := u)
        have hq : sin (αm * spectralAngle u) / sin (π * αm) ≤ π / (2 * s) := by
          rw [div_le_div_iff₀ hsp (by positivity)]
          calc sin (αm * spectralAngle u) * (2 * s)
              ≤ αm * (π / s) * (2 * s) := mul_le_mul_of_nonneg_right
                ((sin_le (mul_pos hα0 hθ.1).le).trans
                  (mul_le_mul_of_nonneg_left hth hα0.le)) (by positivity)
            _ = π * (2 * αm) := by field_simp [hs0.ne']
            _ ≤ π * sin (π * αm) := mul_le_mul_of_nonneg_left hsg pi_pos.le
        have hst : 0 ≤ sin (αm * spectralAngle u) :=
          (sin_pos_of_pos_of_lt_pi (mul_pos hα0 hθ.1) (mul_lt_pi (by linarith) hθ)).le
        have hk : upperSpectralKernel αm u / sin (π * αm) ≤ M := by
          rw [show upperSpectralKernel αm u / sin (π * αm) =
            spectralRadius u ^ αm * (sin (αm * spectralAngle u) / sin (π * αm)) by
            unfold upperSpectralKernel; ring]
          calc _ ≤ (2 * s) ^ αm * (π / (2 * s)) := mul_le_mul
                  (rpow_le_rpow (spectralRadius_pos u).le hr2 hα0.le) hq
                  (div_nonneg hst hsp.le) (by positivity)
            _ = π * (2 * s) ^ (αm - 1) := by rw [rpow_sub_one (by positivity)]; ring
            _ ≤ π * log L ^ (αm - 1) := mul_le_mul_of_nonneg_left
                (rpow_le_rpow_of_nonpos hlgp (by linarith) (by linarith)) pi_pos.le
            _ ≤ M := by
              simp only [M]; linarith [mul_pos pi_pos (rpow_pos_of_pos hlgp (αm - 1))]
        simpa only [neg_mul, mul_comm M] using mul_le_mul_of_nonneg_left hk (exp_pos _).le
      · rw [integral_const_mul]
        have he : ∫ x in Ioi (0 : ℝ), exp (-L * x) = L⁻¹ := by
          simpa only [rpow_one, div_one, show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two,
            mul_one, rpow_neg_one] using integral_exp_neg_mul_rpow one_pos hLp
        rw [he]
    have hlam : log L ^ αm ≤ 2 := by
      rw [rpow_def_of_pos hlgp, ← exp_log zero_lt_two]
      refine exp_le_exp.mpr ?_
      rw [show log (log L) * αm = (1 - ε) * (log (log L) ^ 2 / (2 * log L)) by simp only [αm]; ring]
      have hεp : 0 < ε := by
        have hεnn : 0 ≤ ε := by_contra fun hn => absurd hpe (not_lt.mpr
          ((rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)).trans
            (by nlinarith only [pi_gt_three, exp_one_gt_d9])))
        by_contra h; have he0 : ε = 0 := by linarith
        rw [he0, rpow_zero] at hpe; nlinarith only [hpe, pi_gt_three, exp_one_gt_d9]
      exact (mul_le_of_le_one_left (by positivity) (by linarith only [hεp])).trans hsq.le
    refine h1.trans ?_
    simp only [M]; rw [rpow_sub_one hlgp.ne',
      show 2 * π * (log L ^ αm / log L) * L⁻¹ = 2 * log L ^ αm * (π * L⁻¹ * (log L)⁻¹) by ring]
    have hp0 : 0 ≤ π * L⁻¹ * (log L)⁻¹ := by positivity
    exact (mul_le_mul_of_nonneg_right (by linarith only [hlam] : 2 * log L ^ αm ≤ 4) hp0).trans_eq
      (by ring)
  have hp2 : ∫ u in Ioi r, exp (-(L * u)) *
      (upperSpectralKernel αm u / sin (π * αm)) ≤ L⁻¹ * (log L)⁻¹ := by
    set K := exp (-(sqrt L / 2)) / (2 * αm); have hdom := integrableOn_exp_mul_linear one_pos 5 2
    set Cd := ∫ u in Ioi (0 : ℝ), exp (-(1 * u)) * (5 + 2 * u)
    have hCd : 0 ≤ Cd := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) =>
      mul_nonneg (exp_pos _).le (by linarith)
    have h1 : ∫ u in Ioi r, exp (-(L * u)) * (upperSpectralKernel αm u / sin (π * αm)) ≤ K * Cd :=
      ((setIntegral_mono_on (hi1.mono_set (Ioi_subset_Ioi hrp.le))
        ((hdom.mono_set (Ioi_subset_Ioi hrp.le)).const_mul K) measurableSet_Ioi
        fun u (hu : r < u) => by
          have hu0 := lt_trans hrp hu
          have hex : exp (-(L * u)) ≤ exp (-(sqrt L / 2)) * exp (-(1 * u)) := by
            rw [← exp_add]; refine exp_le_exp.mpr ?_
            have h1 : sqrt L / 2 ≤ L / 2 * u := by
              rw [show sqrt L / 2 = L / 2 * r by
                simp only [r]; field_simp [(sqrt_pos.mpr hLp).ne']; linarith [sq_sqrt hLp.le]]
              exact mul_le_mul_of_nonneg_left hu.le (by positivity)
            have h2 : (2 : ℝ) ≤ L := by linarith
            nlinarith only [h1, h2, hu0]
          have hk : upperSpectralKernel αm u / sin (π * αm) ≤ (5 + 2 * u) / (2 * αm) :=
            div_le_div₀ (by positivity) (upperSpectralKernel_le_linear hα0 (by linarith) hu0)
              (by positivity) hsg
          exact (mul_le_mul hex hk (div_pos (upperSpectralKernel_pos hα0 (by linarith)) hsp).le
            (by positivity)).trans_eq (by simp only [K]; ring)).trans
        (setIntegral_mono_set (hdom.const_mul K)
          (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) =>
            mul_nonneg (by positivity) (mul_nonneg (exp_pos _).le (by linarith)))
          (Eventually.of_forall fun _ hu => lt_trans hrp hu))).trans_eq (integral_const_mul K _)
    clear_value Cd
    have h2a : (1 / 2 : ℝ) / log L ≤ 2 * αm := by
      rw [show 2 * αm = (1 - ε) * log (log L) / log L by simp only [αm]; ring]
      have h34 : (3 / 4 : ℝ) ≤ 1 - ε := by linarith [hε14]
      have h12 : (1 / 2 : ℝ) ≤ (1 - ε) * log (log L) :=
        (by norm_num : (1 / 2 : ℝ) ≤ 3 / 4 * 1).trans
          (mul_le_mul h34 hll zero_le_one (by linarith [h34]))
      exact div_le_div_of_nonneg_right h12 hlgp.le
    have hKu : K ≤ 2 * log L * exp (-(sqrt L / 2)) :=
      (div_le_div_of_nonneg_left (exp_pos _).le (div_pos (by norm_num) hlgp) h2a).trans_eq
        (by rw [div_eq_iff (div_pos (by norm_num) hlgp).ne', mul_div_assoc',
              eq_div_iff hlgp.ne']; ring)
    refine h1.trans ((mul_le_mul_of_nonneg_right hKu hCd).trans ?_)
    have hpos : 0 < L * log L := mul_pos hLp hlgp; rw [← mul_inv, ← one_div, le_div_iff₀ hpos]
    have hid : 2 * log L * exp (-(sqrt L / 2)) * Cd * (L * log L) =
        L * log L ^ 2 * exp (-(sqrt L / 2)) * (2 * Cd) := by ring
    exact hid.trans_le hts
  have hrp2 : log L ^ (-(1 - ε)) = (log L)⁻¹ * log L ^ ε := by
    rw [show -(1 - ε) = -1 + ε by ring, rpow_add hlgp, rpow_neg_one]
  rw [hrp2] at hIm
  clear_value αm r
  have h8e : 0 < 8 * exp 1 := mul_pos (by norm_num) (exp_pos 1)
  have hfac : 0 < L⁻¹ * (log L)⁻¹ := mul_pos (inv_pos.mpr hLp) (inv_pos.mpr hlgp)
  have hcmp := mul_lt_mul_of_pos_left hpe (mul_pos (one_div_pos.mpr h8e) hfac)
  have heq : 1 / (8 * exp 1) * (L⁻¹ * (log L)⁻¹) * (8 * exp 1 * (4 * π + 1)) =
      (4 * π + 1) * L⁻¹ * (log L)⁻¹ := by
    calc 1 / (8 * exp 1) * (L⁻¹ * (log L)⁻¹) * (8 * exp 1 * (4 * π + 1))
        = 8 * exp 1 * (1 / (8 * exp 1)) * ((4 * π + 1) * L⁻¹ * (log L)⁻¹) := by ring
      _ = (4 * π + 1) * L⁻¹ * (log L)⁻¹ := by rw [mul_one_div_cancel h8e.ne', one_mul]
  rw [mul_assoc (1 / (8 * exp 1))] at hIm; linarith

/-- Double-logarithmic threshold asymptotic: as `n → ∞`,
`evenThreshold n ~ log(log(2n)) / (2 log(2n))`, and in particular `evenThreshold n → 0`. -/
theorem evenThreshold_tendsto_double_log :
    Tendsto (fun n : ℕ =>
        2 * log (2 * (n : ℝ)) * evenThreshold n / log (log (2 * (n : ℝ))))
      atTop (𝓝 1) ∧ Tendsto evenThreshold atTop (𝓝 0) := by
  have h4 : Tendsto (fun n : ℕ => 2 * log (4 * (n : ℝ)) * evenThreshold n /
      log (log (4 * (n : ℝ)))) atTop (𝓝 1) := by
    rw [Metric.tendsto_atTop]; intro ε₀ hε₀; set ε : ℝ := min (ε₀ / 2) (1 / 4)
    have hε0 : 0 < ε := lt_min (half_pos hε₀) (by norm_num)
    have hε14 : ε ≤ 1 / 4 := min_le_right _ _
    have hLt : Tendsto (fun n : ℕ => 4 * (n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
    have hlogL : Tendsto (fun n : ℕ => log (4 * (n : ℝ))) atTop atTop := tendsto_log_atTop.comp hLt
    have hllL : Tendsto (fun n : ℕ => log (log (4 * (n : ℝ)))) atTop atTop :=
      tendsto_log_atTop.comp hlogL
    have hrat0 : Tendsto (fun n : ℕ =>
        log (log (4 * (n : ℝ))) / log (4 * (n : ℝ))) atTop (𝓝 0) :=
      ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hlogL).congr fun _ => by simp
    have hsq0 : Tendsto (fun n : ℕ =>
        log (log (4 * (n : ℝ))) ^ 2 / (2 * log (4 * (n : ℝ)))) atTop (𝓝 0) := by
      simpa [div_div, mul_comm (2 : ℝ)] using
        ((tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero).comp hlogL).div_const 2
    have htail : Tendsto (fun n : ℕ => 4 * (n : ℝ) * log (4 * (n : ℝ)) ^ 2 *
        exp (-(sqrt (4 * (n : ℝ)) / 2))) atTop (𝓝 0) := by
      have hs : Tendsto (fun n : ℕ => sqrt (4 * (n : ℝ)) / 2) atTop atTop :=
        (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp hLt).atTop_div_const
          zero_lt_two).congr fun _ => by dsimp; rw [sqrt_eq_rpow]
      have h6 : Tendsto (fun n : ℕ => (64 : ℝ) * ((sqrt (4 * (n : ℝ)) / 2) ^ 6 *
          exp (-(sqrt (4 * (n : ℝ)) / 2)))) atTop (𝓝 0) := by
        simpa using ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp hs).const_mul 64
      refine squeeze_zero_norm' ((hLt.eventually_ge_atTop 4).mono fun n (hn : 4 ≤ 4 * (n : ℝ)) =>
        by
          have hl : log (4 * (n : ℝ)) ≤ 4 * (n : ℝ) :=
            (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
          have hln := log_nonneg (by linarith : (1 : ℝ) ≤ 4 * n)
          rw [norm_of_nonneg (by positivity)]
          rw [← mul_assoc, show (64 : ℝ) * (sqrt (4 * (n : ℝ)) / 2) ^ 6 = (4 * (n : ℝ)) ^ 3 by
              rw [div_pow, show sqrt (4 * (n : ℝ)) ^ 6 = (sqrt (4 * (n : ℝ)) ^ 2) ^ 3 by
                ring, sq_sqrt (by linarith)]; ring]
          exact mul_le_mul_of_nonneg_right (by nlinarith [pow_le_pow_left₀ hln hl 2])
            (exp_pos _).le) h6
    have hcG : ContinuousAt (fun x : ℝ => Gamma (1 + x)) 0 :=
      (differentiableAt_Gamma (s := 1 + 0) fun m =>
        by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
        (continuousAt_const.add continuousAt_id)
    obtain ⟨δG, hδG, hGb⟩ := Metric.eventually_nhds_iff.mp
      (hcG.eventually (gt_mem_nhds (by simp [Gamma_one] : Gamma (1 + (0 : ℝ)) < 2)))
    set Cd := ∫ u in Ioi (0 : ℝ), exp (-(1 * u)) * (5 + 2 * u)
    have hCd : 0 ≤ Cd := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) =>
      mul_nonneg (exp_pos _).le (by linarith)
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((eventually_ge_atTop (10 : ℕ)).and ((hlogL.eventually_ge_atTop 10).and
        ((hllL.eventually_ge_atTop 1).and ((hrat0.eventually (gt_mem_nhds
          (lt_min (by norm_num : (0 : ℝ) < 1 / 4) (half_pos hδG)))).and
          ((hsq0.eventually (gt_mem_nhds (log_pos one_lt_two))).and
            ((((tendsto_rpow_atTop hε0).comp hlogL).eventually_gt_atTop
              (max (32 * exp 1) (8 * exp 1 * (4 * π + 1)))).and
              (htail.eventually (gt_mem_nhds (inv_pos.mpr (by linarith : 0 < 2 * Cd + 1))))))))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨hn10, hlg10, hll1, hrats, hsqs, hpe, hts⟩ := hN n hn; set L : ℝ := 4 * (n : ℝ)
    have hL40 : 40 ≤ L := by
      have : (10 : ℝ) ≤ n := by exact_mod_cast hn10
      dsimp only [L]; linarith
    have hlgp : 0 < log L := by linarith
    have hllp : 0 < log (log L) := by linarith
    obtain ⟨hr14, hrdG⟩ := lt_min_iff.mp hrats; set αp := (1 + ε) * log (log L) / (2 * log L)
    set αm := (1 - ε) * log (log L) / (2 * log L)
    have hαp14 : αp < 1 / 4 := by
      rw [show αp = (1 + ε) / 2 * (log (log L) / log L) by simp [αp]; ring]
      exact (mul_lt_mul_of_pos_left hr14 (by linarith)).trans_le (by linarith)
    have hαm14 : αm < 1 / 4 := by
      rw [show αm = (1 - ε) / 2 * (log (log L) / log L) by simp [αm]; ring]
      exact (mul_lt_mul_of_pos_left hr14 (by linarith)).trans_le (by linarith)
    have hG2 : Gamma (2 * αp + 1) ≤ 2 := by
      rw [add_comm]; refine (hGb ?_).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity),
        show 2 * αp = (1 + ε) * (log (log L) / log L) by simp [αp]; ring]
      exact (mul_lt_mul_of_pos_left hrdG (by linarith)).trans_le (by nlinarith only [hε14, hδG])
    have hKp := normEvenLaplace_pos_above hε0 hL40 hlg10 hαp14 hG2
      (lt_of_le_of_lt (le_max_left _ _) hpe)
    have hts' : L * log L ^ 2 * exp (-(sqrt L / 2)) * (2 * Cd) ≤ 1 := by
      have h1 : L * log L ^ 2 * exp (-(sqrt L / 2)) * (2 * Cd + 1) < 1 :=
        (lt_div_iff₀ (by linarith : 0 < 2 * Cd + 1)).mp (by simpa only [one_div] using hts)
      linarith [show 0 ≤ L * log L ^ 2 * exp (-(sqrt L / 2)) by positivity]
    have hKm := normEvenLaplace_neg_below hε14 hL40 hlg10 hll1 hαm14 hsqs
      (lt_of_le_of_lt (le_max_right _ _) hpe) hts'
    obtain ⟨_, _, htz, htp, htn, _⟩ := even_mode_unique_threshold (show 1 ≤ n by omega)
    have hαp0 : 0 < αp := by positivity
    have hαm0 : 0 < αm := div_pos (mul_pos (by linarith) hllp) (by positivity)
    have hlt_p : evenThreshold n < αp := by
      have hM := ((even_gammaMoment_sign_iff hαp0 (by linarith) (by omega)).2.2).mpr hKp
      by_contra h; rcases eq_or_lt_of_le (le_of_not_gt h) with e | g
      · linarith [e ▸ hM]
      · linarith [htp αp hαp0 g]
    have hgt_m : αm < evenThreshold n := by
      have hM := ((even_gammaMoment_sign_iff hαm0 (by linarith) (by omega)).1).mpr hKm
      by_contra h; rcases eq_or_lt_of_le (le_of_not_gt h) with e | g
      · linarith [e ▸ hM]
      · linarith [htn αm g (by linarith)]
    rw [Real.dist_eq, abs_lt]
    have hlo : 1 - ε < 2 * log L * evenThreshold n / log (log L) := by
      rw [lt_div_iff₀ hllp]; linarith [(div_lt_iff₀ (mul_pos zero_lt_two hlgp)).mp hgt_m]
    have hhi : 2 * log L * evenThreshold n / log (log L) < 1 + ε := by
      rw [div_lt_iff₀ hllp]; linarith [(lt_div_iff₀ (mul_pos zero_lt_two hlgp)).mp hlt_p]
    have hεh : ε ≤ ε₀ / 2 := min_le_left _ _; exact ⟨by linarith, by linarith⟩
  have hl2t : Tendsto (fun n : ℕ => log (2 * (n : ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have h10_pos : ∀ {n : ℕ}, 10 ≤ n →
      1 < log (2 * (n : ℝ)) ∧ 1 < log (4 * (n : ℝ)) := fun {n} hn => by
    have h : (10 : ℝ) ≤ n := by exact_mod_cast hn
    exact ⟨(log_exp 1).symm.trans_lt (log_lt_log (exp_pos 1)
      (by linarith [exp_one_lt_d9])), (log_exp 1).symm.trans_lt
      (log_lt_log (exp_pos 1) (by linarith [exp_one_lt_d9]))⟩
  have hr1 : Tendsto (fun n : ℕ => log (2 * (n : ℝ)) / log (4 * (n : ℝ))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => (1 + log 2 / log (2 * (n : ℝ)))⁻¹) atTop (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
        (tendsto_const_nhds.div_atTop hl2t)).inv₀ (by norm_num)
    refine h1.congr' ((eventually_ge_atTop (10 : ℕ)).mono fun n hn => ?_)
    have hl := zero_lt_one.trans (h10_pos hn).1
    have hne : log 2 + log (2 * (n : ℝ)) ≠ 0 := (add_pos (log_pos one_lt_two) hl).ne'
    dsimp only; rw [one_add_div hl.ne', inv_div, add_comm,
      ← log_mul two_ne_zero (by positivity), show (2 : ℝ) * (2 * n) = 4 * n by ring]
  have hr2 : Tendsto (fun n : ℕ =>
      log (log (4 * (n : ℝ))) / log (log (2 * (n : ℝ)))) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => log (log (4 * (n : ℝ)) / log (2 * (n : ℝ))))
        atTop (𝓝 0) := by simpa using (hr1.inv₀ (by norm_num)).log (by norm_num)
    have h2 : Tendsto (fun n : ℕ => 1 + log (log (4 * (n : ℝ)) /
        log (2 * (n : ℝ))) / log (log (2 * (n : ℝ)))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (h1.div_atTop (tendsto_log_atTop.comp hl2t))
    refine h2.congr' ((eventually_ge_atTop (10 : ℕ)).mono fun n hn => ?_)
    obtain ⟨p1, p2⟩ := h10_pos hn
    dsimp only; rw [log_div (zero_lt_one.trans p2).ne' (zero_lt_one.trans p1).ne',
      one_add_div (log_pos p1).ne', add_sub_cancel]
  have hmain : Tendsto (fun n : ℕ => 2 * log (2 * (n : ℝ)) * evenThreshold n /
      log (log (2 * (n : ℝ)))) atTop (𝓝 1) := by
    have hp := (h4.mul hr1).mul hr2; simp only [mul_one] at hp
    refine hp.congr' ((eventually_ge_atTop (10 : ℕ)).mono fun n hn => ?_)
    obtain ⟨h1, h2⟩ := h10_pos hn
    field_simp [(zero_lt_one.trans h1).ne', (zero_lt_one.trans h2).ne',
      (log_pos h1).ne', (log_pos h2).ne']
  refine ⟨hmain, ?_⟩
  have hfac := ((tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp hl2t).div_const 2
  have h0 := hmain.mul hfac; simp only [zero_div, mul_zero] at h0
  refine h0.congr' ((eventually_ge_atTop (10 : ℕ)).mono fun n hn => ?_)
  have h1 := (h10_pos hn).1
  dsimp only [Function.comp_def, one_mul, add_zero, pow_one]
  field_simp [(zero_lt_one.trans h1).ne', (log_pos h1).ne']; ring
private lemma upperSpectralKernel_rescaled_pt {α v : ℝ} (hα0 : 0 < α) (hv : 0 < v) :
    Tendsto (fun k : ℕ => log (k : ℝ) ^ (1 - α) * upperSpectralKernel α (v / (2 * (k : ℝ))))
      atTop (𝓝 ((2 : ℝ) ^ (α - 1) * π * α)) := by
  let u : ℕ → ℝ := fun k => v / (2 * (k : ℝ))
  let s : ℕ → ℝ := fun k => -(2 * log (sinh (u k)))
  have hu0 : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two)
  have hsl0 : ∀ {f : ℝ → ℝ}, f 0 = 0 → HasDerivAt f 1 0 →
      Tendsto (fun x => f x / x) (𝓝[≠] 0) (𝓝 1) :=
    fun {f} hf0 hd => by simpa [hf0, div_eq_inv_mul] using hd.tendsto_slope_zero
  have hshd : Tendsto (fun k : ℕ => sinh (u k) / u k) atTop (𝓝 1) :=
    (hsl0 sinh_zero (by simpa using hasDerivAt_sinh_real 0)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu0
        ((eventually_ge_atTop (1 : ℕ)).mono fun k (_ : 1 ≤ k) => (div_pos hv (by positivity)).ne'))
  have hlk2 : Tendsto (fun k : ℕ => 2 * log (k : ℝ)) atTop atTop :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop zero_lt_two
  have hsr : Tendsto (fun k : ℕ => s k / (2 * log (k : ℝ))) atTop (𝓝 1) := by
    have hn : Tendsto (fun k : ℕ => 2 * log 2 - 2 * log v -
        2 * log (sinh (u k) / u k)) atTop (𝓝 (2 * log 2 - 2 * log v - 0)) :=
      tendsto_const_nhds.sub (by simpa using (hshd.log one_ne_zero).const_mul 2)
    have hp := (tendsto_const_nhds (x := (1 : ℝ))).add (hn.div_atTop hlk2); rw [add_zero] at hp
    refine hp.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun k hk => by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have huk : 0 < u k := div_pos hv (by positivity)
        have hl : 0 < log (k : ℝ) := log_pos (by linarith)
        dsimp [s, u]
        rw [log_div (sinh_pos_of_pos huk).ne' huk.ne',
          log_div hv.ne' (by positivity), log_mul two_ne_zero (by linarith)]
        field_simp [hl.ne']; ring)
  have hst : Tendsto s atTop atTop := tendsto_atTop_mono' atTop
    (((hsr.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
      (eventually_ge_atTop (3 : ℕ))).mono fun k ⟨hr, hk⟩ => by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        linarith [(lt_div_iff₀ (mul_pos zero_lt_two (log_pos (by linarith)))).mp hr])
    (hlk2.atTop_div_const zero_lt_two)
  have hRl : Tendsto (fun k : ℕ => (spectralRadius (u k) / log (k : ℝ)) ^ α)
      atTop (𝓝 ((2 : ℝ) ^ α)) := by
    have hb := (((hsr.const_mul 2).pow 2).add (((tendsto_const_nhds (x := π)).div_atTop
      (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).pow 2)).sqrt
    rw [show sqrt ((2 * (1 : ℝ)) ^ 2 + 0 ^ 2) = 2 by
      rw [show (2 * (1 : ℝ)) ^ 2 + 0 ^ 2 = 2 ^ 2 by ring, sqrt_sq zero_le_two]] at hb
    refine (hb.rpow_const (Or.inr hα0.le)).congr' ((eventually_ge_atTop (3 : ℕ)).mono fun k hk => by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hl : 0 < log (k : ℝ) := log_pos (by linarith)
      dsimp [spectralRadius, s]; congr 1
      rw [show √(4 * log (sinh (u k)) ^ 2 + π ^ 2) / log (k : ℝ) =
        √((4 * log (sinh (u k)) ^ 2 + π ^ 2) / log (k : ℝ) ^ 2) by
        rw [sqrt_div (by positivity), sqrt_sq hl.le]]
      congr 1; field_simp [hl.ne']; ring)
  have hth_eq : ∀ {k : ℕ}, 1 ≤ k → 0 < s k → spectralAngle (u k) = arctan (π / s k) :=
    fun {k} hk hsk => by
      have huk : 0 < u k := div_pos hv (by positivity)
      have hlt1 : sinh (u k) < 1 := by by_contra h; linarith [log_nonneg (le_of_not_gt h)]
      rw [spectralAngle_eq_arctan_inv huk hlt1, show 2 * -log (sinh (u k)) = s k by simp [s]]
  have hθ0 : Tendsto (fun k : ℕ => spectralAngle (u k)) atTop (𝓝 0) := by
    have hp := (Real.continuous_arctan.tendsto 0).comp ((tendsto_const_nhds (x := π)).div_atTop hst)
    rw [arctan_zero] at hp
    exact hp.congr' (((eventually_ge_atTop 1).and (hst.eventually_gt_atTop 0)).mono
      fun k ⟨hk, hs⟩ => (hth_eq hk hs).symm)
  have hθl : Tendsto (fun k : ℕ => log (k : ℝ) * spectralAngle (u k)) atTop (𝓝 (π / 2)) := by
    have hat := (hsl0 arctan_zero (by simpa using hasDerivAt_arctan 0)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun k => π / s k)
        (tendsto_const_nhds.div_atTop hst)
        ((hst.eventually_gt_atTop 0).mono fun _ h => (div_pos pi_pos h).ne'))
    have hp := (hat.mul (hsr.inv₀ one_ne_zero)).mul_const (π / 2)
    simp only [inv_one, mul_one, one_mul] at hp
    refine hp.congr'
      (((hst.eventually_gt_atTop 0).and (eventually_ge_atTop (3 : ℕ))).mono fun k ⟨hsk, hk⟩ => by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hl : 0 < log (k : ℝ) := log_pos (by linarith)
        dsimp; rw [← hth_eq (by omega) hsk]; field_simp [pi_ne_zero, hsk.ne', hl.ne'])
  have hsl : Tendsto (fun k : ℕ => log (k : ℝ) * sin (α * spectralAngle (u k)))
      atTop (𝓝 (α * (π / 2))) := by
    have h1 := (hsl0 sin_zero (by simpa using hasDerivAt_sin 0)).comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by simpa using hθ0.const_mul α) (Eventually.of_forall fun k =>
          (mul_pos hα0 (spectralAngle_mem_Ioo (u := u k)).1).ne'))
    have hp := h1.mul (hθl.const_mul α); rw [one_mul] at hp
    refine hp.congr' (Eventually.of_forall fun k => by
      dsimp; field_simp [hα0.ne', (spectralAngle_mem_Ioo (u := u k)).1.ne'])
  have hp := hRl.mul hsl
  rw [show (2 : ℝ) ^ α * (α * (π / 2)) = (2 : ℝ) ^ (α - 1) * π * α by
    rw [rpow_sub_one two_ne_zero]; ring] at hp
  refine hp.congr' ((eventually_ge_atTop (3 : ℕ)).mono fun k hk => by
      have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
      have hl : 0 < log (k : ℝ) := log_pos (by linarith)
      dsimp [upperSpectralKernel]
      rw [div_rpow (spectralRadius_pos _).le hl.le, sub_eq_add_neg, rpow_add hl,
        rpow_one, rpow_neg hl.le]
      field_simp [(rpow_pos_of_pos hl α).ne']; rfl)

/-- Exact large-`k` asymptotic of the signed gamma-ratio moments: for every fixed
`0 < α < 1`, `k * (log k)^(1 - α) * (-1)^k M_k(α) → -Γ(1 - α) / 2` as `k → ∞`. -/
theorem signed_gammaMoment_asymptotic {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    Tendsto (fun k : ℕ =>
        (k : ℝ) * log (k : ℝ) ^ (1 - α) * ((-1 : ℝ) ^ k * gammaMoment α k))
      atTop (𝓝 (-(Gamma (1 - α) / 2))) := by
  have hsub : ∀ (f : ℝ → ℝ) (c : ℝ), 0 < c →
      ∫ u in Ioi (0 : ℝ), f u = c⁻¹ * ∫ v in Ioi (0 : ℝ), f (v / c) := fun f c hc => by
    have hbij : (fun v : ℝ => v / c) '' Ioi (0 : ℝ) = Ioi 0 := by
      ext u; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨v, hv, he⟩ => he ▸ div_pos hv hc,
        fun hu => ⟨u * c, mul_pos hu hc, mul_div_cancel_right₀ u hc.ne'⟩⟩
    conv_lhs => rw [← hbij]
    rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi (fun v _ =>
        (by simpa using (hasDerivAt_id' v).div_const c : HasDerivAt _ _ v).hasDerivWithinAt)
      (fun _ _ _ _ h => (div_left_inj' hc.ne').mp h)]
    simp_rw [abs_of_pos (inv_pos.mpr hc), smul_eq_mul]; rw [integral_const_mul]
  have hlo : Tendsto (fun k : ℕ => log (k : ℝ) ^ (1 - α) * ∫ v in Ioi (0 : ℝ),
      exp (-v) * ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α (v / (2 * (k : ℝ)))))
      atTop (𝓝 0) := by
    have hg := integral_rpow_mul_exp_neg_mul_rpow (b := 1) one_pos (by linarith : -1 < 2 * α)
      one_pos
    simp only [one_rpow, div_one, one_mul, neg_one_mul, rpow_one] at hg
    have hgp : 0 < Gamma (2 * α + 1) := Gamma_pos_of_pos (by linarith)
    have hgi : IntegrableOn (fun v : ℝ => v ^ (2 * α) * exp (-v)) (Ioi 0) := by
      by_contra hni; rw [integral_undef hni] at hg; exact hgp.ne' hg.symm
    have hrate : Tendsto (fun k : ℕ =>
        log (k : ℝ) ^ (1 - α) * ((2 * (k : ℝ)) ^ (2 * α))⁻¹ * Gamma (2 * α + 1))
        atTop (𝓝 0) := squeeze_zero_norm' ((eventually_ge_atTop (3 : ℕ)).mono fun k hk => by
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
        have hlk : 1 ≤ log (k : ℝ) := (log_exp 1).symm.trans_le
          (log_le_log (exp_pos 1) (by linarith [exp_one_lt_d9]))
        have hrp : log (k : ℝ) ^ (1 - α) ≤ log (k : ℝ) := by
          simpa using rpow_le_rpow_of_exponent_le hlk (by linarith : 1 - α ≤ 1)
        rw [norm_of_nonneg (by positivity), mul_rpow zero_le_two (by linarith), mul_inv,
          rpow_neg zero_le_two]
        dsimp [div_eq_mul_inv]
        refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hrp (by positivity))
          hgp.le).trans_eq (by ring))
        ((by
          have hlr : Tendsto (fun x : ℝ => log x / x ^ (2 * α)) atTop (𝓝 0) :=
            squeeze_zero' (g := fun x : ℝ => (1 / α) * x ^ (-α))
              ((eventually_ge_atTop (1 : ℝ)).mono fun _ hx =>
                div_nonneg (log_nonneg hx) (rpow_nonneg (zero_le_one.trans hx) _))
              ((eventually_ge_atTop (1 : ℝ)).mono fun x hx => by
                have hxp : 0 < x := zero_lt_one.trans_le hx
                have hle : α * log x ≤ x ^ α := by
                  rw [rpow_def_of_pos hxp]; linarith [add_one_le_exp (log x * α)]
                have h2a : x ^ (2 * α) = x ^ α * x ^ α := by
                  rw [show 2 * α = α + α by ring, rpow_add hxp]
                rw [h2a, show (1 / α) * x ^ (-α) = 1 / (α * x ^ α) by rw [rpow_neg hxp.le]; ring]
                have hxa : 0 < x ^ α := rpow_pos_of_pos hxp α
                rw [div_le_div_iff₀ (mul_pos hxa hxa) (mul_pos hα0 hxa)]
                linarith only [mul_le_mul_of_nonneg_right hle hxa.le])
              (by simpa using (tendsto_rpow_neg_atTop hα0).const_mul (1 / α))
          simpa using (hlr.mul_const ((2 : ℝ) ^ (-(2 * α)))).mul_const (Gamma (2 * α + 1)) :
          Tendsto (fun x : ℝ => log x / x ^ (2 * α) * (2 : ℝ) ^ (-(2 * α)) *
            Gamma (2 * α + 1)) atTop (𝓝 0)).comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero_norm' ((eventually_ge_atTop (3 : ℕ)).mono fun k hk => ?_) hrate
    have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hlk : 0 < log (k : ℝ) := log_pos (by linarith)
    have hptb : ∀ v : ℝ, 0 < v →
        ‖exp (-v) * ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α (v / (2 * (k : ℝ))))‖ ≤
        ((2 * (k : ℝ)) ^ (2 * α))⁻¹ * (v ^ (2 * α) * exp (-v)) := fun v hv => by
      have hu : 0 < v / (2 * (k : ℝ)) := div_pos hv (by positivity)
      rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
        norm_of_nonneg (exp_pos _).le,
        norm_of_nonneg (lowerSpectralKernel_pos hα0 hα1 hu).le]
      unfold lowerSpectralKernel
      have hlc : (2 * log (cosh (v / (2 * (k : ℝ))))) ^ α ≤
          ((2 * (k : ℝ)) ^ (2 * α))⁻¹ * v ^ (2 * α) :=
        (rpow_le_rpow (mul_pos zero_lt_two (log_cosh_pos hu)).le (two_log_cosh_le_sq hu.le)
          hα0.le).trans_eq (by
            rw [div_pow, div_rpow (sq_nonneg v) (by positivity), ← rpow_natCast v 2,
              ← rpow_natCast (2 * (k : ℝ)) 2, ← rpow_mul hv.le,
              ← rpow_mul (by positivity)]; push_cast; ring)
      exact (mul_le_mul_of_nonneg_left (mul_le_mul (sin_le_one _) hlc
        (rpow_nonneg (mul_nonneg zero_le_two (log_cosh_pos (div_pos hv (by positivity))).le) α)
        zero_le_one) (exp_pos _).le).trans_eq (by ring)
    have hcl : ContinuousOn (fun v : ℝ => exp (-v) *
        ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α (v / (2 * (k : ℝ))))) (Ioi 0) :=
      (continuous_exp.comp continuous_neg).continuousOn.mul
        (continuousOn_const.mul fun v (hv : 0 < v) => by
          have h2k : (0 : ℝ) < 2 * k := by positivity
          change ContinuousWithinAt (lowerSpectralKernel α ∘ fun w : ℝ => w / (2 * (k : ℝ)))
            (Ioi 0) v
          exact (HasDerivAt.comp v
            (hasDerivAt_lowerSpectralKernel (α := α) (u := v / (2 * (k : ℝ))) (div_pos hv h2k))
            ((hasDerivAt_id' v).div_const (2 * (k : ℝ)))).continuousAt.continuousWithinAt)
    have hbd : ∫ v in Ioi (0 : ℝ), ‖exp (-v) *
        ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α (v / (2 * (k : ℝ))))‖ ≤
        ((2 * (k : ℝ)) ^ (2 * α))⁻¹ * Gamma (2 * α + 1) := by
      rw [← hg, ← integral_const_mul]
      exact setIntegral_mono_on ((hgi.const_mul _).mono'
        (hcl.norm.aestronglyMeasurable measurableSet_Ioi)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv => by
          rw [norm_of_nonneg (norm_nonneg _)]; exact hptb v hv))
        (hgi.const_mul _) measurableSet_Ioi hptb
    rw [norm_mul, norm_of_nonneg (by positivity)]
    exact ((mul_le_mul_of_nonneg_left ((norm_integral_le_integral_norm _).trans hbd)
      (by positivity)).trans_eq (by ring))
  have hup : Tendsto (fun k : ℕ => ∫ v in Ioi (0 : ℝ), exp (-v) *
      (log (k : ℝ) ^ (1 - α) * upperSpectralKernel α (v / (2 * (k : ℝ)))))
      atTop (𝓝 ((2 : ℝ) ^ (α - 1) * π * α)) := by
    have hli : ∫ v in Ioi (0 : ℝ), exp (-v) * ((2 : ℝ) ^ (α - 1) * π * α) =
        (2 : ℝ) ^ (α - 1) * π * α := by
      have he : ∫ v in Ioi (0 : ℝ), exp (-v) = 1 := by
        simpa only [rpow_one, div_one, neg_one_mul, one_rpow, one_mul,
          show (1 : ℝ) + 1 = 2 by norm_num, Gamma_two] using
          integral_exp_neg_mul_rpow one_pos one_pos
      rw [integral_mul_const, he, one_mul]
    rw [← hli]
    refine tendsto_integral_filter_of_dominated_convergence
      (bound := fun v => exp (-(1 / 2 * v)) * (80 + 16 * v))
      ((eventually_ge_atTop (1 : ℕ)).mono fun k (hk1 : 1 ≤ k) =>
        (ContinuousOn.aestronglyMeasurable
          ((continuous_exp.comp continuous_neg).continuousOn.mul
            (continuousOn_const.mul fun v (hv : 0 < v) => by
              have h2k : (0 : ℝ) < 2 * k := mul_pos zero_lt_two (Nat.cast_pos.mpr hk1)
              change ContinuousWithinAt (upperSpectralKernel α ∘ fun w : ℝ => w / (2 * (k : ℝ)))
                (Ioi 0) v
              exact (HasDerivAt.comp v
                (hasDerivAt_upperSpectralKernel (α := α) (u := v / (2 * (k : ℝ))) (div_pos hv h2k))
                ((hasDerivAt_id' v).div_const (2 * (k : ℝ)))).continuousAt.continuousWithinAt))
          measurableSet_Ioi))
      ((eventually_ge_atTop (16 : ℕ)).mono fun k hk =>
        ae_restrict_of_forall_mem measurableSet_Ioi fun v (hv : 0 < v) => ?_)
      (integrableOn_exp_mul_linear (by norm_num) 80 16)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun v hv =>
        tendsto_const_nhds.mul (upperSpectralKernel_rescaled_pt hα0 hv))
    have hk16 : (16 : ℝ) ≤ k := by exact_mod_cast hk
    have hlk : 2 ≤ log (k : ℝ) := by
      have h1 := log_le_log (by norm_num) hk16
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow, Nat.cast_ofNat] at h1
      linarith [log_two_gt_d9]
    set u := v / (2 * (k : ℝ)); have hu : 0 < u := div_pos hv (by positivity)
    have hup0 := upperSpectralKernel_pos (u := u) hα0 hα1
    rw [norm_mul, norm_mul, norm_of_nonneg (exp_pos _).le,
      norm_of_nonneg (by positivity), norm_of_nonneg hup0.le]
    rcases le_or_gt v (sqrt (k : ℝ)) with hle | hgt
    · have huu : u ≤ (2 * sqrt (k : ℝ))⁻¹ :=
        (div_le_div_of_nonneg_right hle (by positivity)).trans_eq (by
          have hsp := sqrt_pos.mpr (show (0 : ℝ) < k by linarith)
          field_simp [hsp.ne']; linarith [sq_sqrt (show (0 : ℝ) ≤ k by linarith)])
      have h4 : (4 : ℝ) ≤ sqrt (k : ℝ) := le_sqrt_of_sq_le (by linarith)
      have hhu : u ≤ 1 / 2 := huu.trans (by rw [one_div]; exact inv_anti₀ zero_lt_two (by linarith))
      have hsh : sinh u ≤ (sqrt (k : ℝ))⁻¹ :=
        (sinh_le_two_mul hu.le hhu).trans ((mul_le_mul_of_nonneg_left huu zero_le_two).trans_eq
          (by rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ two_ne_zero, one_mul]))
      set s := -(2 * log (sinh u))
      have hsg : log (k : ℝ) ≤ s := by
        have hl := log_le_log (sinh_pos_of_pos hu) hsh
        rw [log_inv, log_sqrt (by linarith)] at hl; simp only [s]; linarith
      have hs0 : 0 < s := by linarith
      have hR3 : spectralRadius u ≤ 3 * s := sqrt_le_iff.mpr ⟨by positivity,
        by rw [show 4 * log (sinh u) ^ 2 = s ^ 2 by simp only [s]; ring]
           have hs2' : (2 : ℝ) ≤ s := by linarith
           nlinarith only [hs2', pi_lt_four, pi_pos]⟩
      have hlt1 : sinh u < 1 := hsh.trans_lt (inv_lt_one_of_one_lt₀ (by linarith))
      have hth : spectralAngle u ≤ π / s := by
        rw [spectralAngle_eq_arctan_inv hu hlt1, show 2 * -log (sinh u) = s by simp [s]]
        exact arctan_le_self_nonneg (by positivity)
      have hθ := spectralAngle_mem_Ioo (u := u)
      have hsu : sin (α * spectralAngle u) ≤ π / s := (sin_le (mul_pos hα0 hθ.1).le).trans
          ((mul_le_mul hα1.le hth hθ.1.le zero_le_one).trans_eq (one_mul _))
      have hst : 0 ≤ sin (α * spectralAngle u) :=
        (sin_pos_of_pos_of_lt_pi (mul_pos hα0 hθ.1) (mul_lt_pi (by linarith) hθ)).le
      have hpr : log (k : ℝ) ^ (1 - α) * upperSpectralKernel α u ≤ 3 * π := by
        unfold upperSpectralKernel
        calc _ ≤ s ^ (1 - α) * ((3 * s) ^ α * (π / s)) := mul_le_mul
                (rpow_le_rpow (by linarith) hsg (by linarith))
                (mul_le_mul (rpow_le_rpow (spectralRadius_pos u).le hR3 hα0.le) hsu hst
                  (by positivity)) hup0.le (by positivity)
          _ = (3 : ℝ) ^ α * π := by
              rw [mul_rpow (by norm_num) hs0.le, show s ^ (1 - α) * ((3 : ℝ) ^ α * s ^ α *
                (π / s)) = (3 : ℝ) ^ α * π * (s ^ (1 - α) * s ^ α / s) by ring,
                ← rpow_add hs0, sub_add_cancel, rpow_one, div_self hs0.ne', mul_one]
          _ ≤ 3 * π := mul_le_mul_of_nonneg_right
              ((rpow_le_rpow_of_exponent_le (by norm_num) hα1.le).trans_eq (rpow_one 3))
              pi_pos.le
      exact mul_le_mul (exp_le_exp.mpr (by linarith))
        (hpr.trans (by linarith [pi_lt_four])) (mul_nonneg (by positivity) hup0.le)
        (exp_pos _).le
    · have hex : exp (-v) ≤ exp (-(1 / 2 * v)) * exp (-(sqrt (k : ℝ) / 2)) := by
        rw [← exp_add]; exact exp_le_exp.mpr (by linarith)
      set w := sqrt (k : ℝ) / 2
      have hle8 : log (k : ℝ) ^ (1 - α) * exp (-w) ≤ 8 := by
        have hkl : log (k : ℝ) ≤ k := (log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have hl1 : log (k : ℝ) ^ (1 - α) ≤ 4 * w ^ 2 :=
          (((rpow_le_rpow_of_exponent_le (by linarith) (by linarith : 1 - α ≤ 1)).trans_eq
            (rpow_one _)).trans hkl).trans_eq (by
              simp only [w, div_pow, sq_sqrt (show (0 : ℝ) ≤ k by linarith)]; ring)
        have hew := sum_le_exp_of_nonneg (show 0 ≤ w by positivity) 3
        simp only [sum_range_succ, sum_range_zero, Nat.factorial] at hew; norm_num at hew
        have hw0 : 0 ≤ w := by positivity
        calc _ ≤ 8 * exp w * exp (-w) :=
              mul_le_mul_of_nonneg_right (by linarith [hl1, hew, sq_nonneg w]) (exp_pos _).le
          _ = 8 := by rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
      have h2u : 2 * u ≤ v := by
        rw [show 2 * u = v / k by simp only [u]; field_simp]; exact div_le_self hv.le (by linarith)
      have hub : upperSpectralKernel α u ≤ 5 + v := by
        linarith [upperSpectralKernel_le_linear hα0 hα1 hu]
      calc exp (-v) * (log (k : ℝ) ^ (1 - α) * upperSpectralKernel α u)
          ≤ (exp (-(1 / 2 * v)) * exp (-w)) * (log (k : ℝ) ^ (1 - α) * (5 + v)) :=
            mul_le_mul hex (mul_le_mul_of_nonneg_left hub (by positivity))
              (mul_nonneg (by positivity) hup0.le) (by positivity)
        _ = exp (-(1 / 2 * v)) * ((log (k : ℝ) ^ (1 - α) * exp (-w)) * (5 + v)) :=
            by ring
        _ ≤ exp (-(1 / 2 * v)) * (80 + 16 * v) := mul_le_mul_of_nonneg_left
            ((mul_le_mul_of_nonneg_right hle8 (by positivity)).trans (by linarith))
            (exp_pos _).le
  set pref := (2 : ℝ) ^ (1 - α) * Gamma (1 - α) / (2 * π * α)
  have hcomb := (hup.add hlo).const_mul (-pref)
  rw [show -pref * ((2 : ℝ) ^ (α - 1) * π * α + 0) = -(Gamma (1 - α) / 2) by
    simp only [pref, add_zero]
    have h2 : (2 : ℝ) ^ (1 - α) * (2 : ℝ) ^ (α - 1) = 1 := by rw [← rpow_add zero_lt_two]; norm_num
    have hne : 2 * π * α ≠ 0 := by positivity
    field_simp [hne]; linear_combination -Gamma (1 - α) * h2] at hcomb
  refine hcomb.congr' ((eventually_ge_atTop (1 : ℕ)).mono fun k hk => ?_)
  obtain ⟨hiu, hil, hrep⟩ := spectral_laplace_representation hα0 hα1 hk
  have hc : (0 : ℝ) < 2 * (k : ℝ) := by positivity
  have hil' : IntegrableOn (fun u : ℝ => exp (-(2 * (k : ℝ) * u)) *
      ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α u)) (Ioi 0) :=
    IntegrableOn.congr_fun (hil.const_mul ((-1 : ℝ) ^ (k - 1)))
      (fun _ _ => by ring) measurableSet_Ioi
  have hsp_i : ∫ u in Ioi (0 : ℝ), exp (-(2 * (k : ℝ) * u)) *
      (upperSpectralKernel α u + (-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α u) =
      (∫ u in Ioi (0 : ℝ), exp (-(2 * (k : ℝ) * u)) * upperSpectralKernel α u) +
      ∫ u in Ioi (0 : ℝ), exp (-(2 * (k : ℝ) * u)) *
        ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α u) := by
    rw [← integral_add hiu hil']; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  dsimp only
  rw [hrep, hsp_i, hsub (fun u => exp (-(2 * (k : ℝ) * u)) * upperSpectralKernel α u) _ hc,
    hsub (fun u => exp (-(2 * (k : ℝ) * u)) * ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α u)) _ hc]
  have hce : ∀ g : ℝ → ℝ, (∫ v in Ioi (0 : ℝ), exp (-(2 * (k : ℝ) * (v / (2 * (k : ℝ))))) * g v) =
      ∫ v in Ioi (0 : ℝ), exp (-v) * g v := fun g =>
    setIntegral_congr_fun measurableSet_Ioi fun v _ => by rw [mul_div_cancel₀ v hc.ne']
  rw [hce (fun v => upperSpectralKernel α (v / (2 * (k : ℝ)))),
    hce (fun v => (-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α (v / (2 * (k : ℝ))))]
  have hmv : ∫ v in Ioi (0 : ℝ), exp (-v) *
      (log (k : ℝ) ^ (1 - α) * upperSpectralKernel α (v / (2 * (k : ℝ)))) = log (k : ℝ) ^ (1 - α) *
        ∫ v in Ioi (0 : ℝ), exp (-v) * upperSpectralKernel α (v / (2 * (k : ℝ))) := by
    rw [← integral_const_mul]; exact setIntegral_congr_fun measurableSet_Ioi fun _ _ => by ring
  rw [hmv]; simp only [pref]
  generalize (∫ v in Ioi (0 : ℝ), exp (-v) * upperSpectralKernel α (v / (2 * (k : ℝ)))) = I₁
  generalize (∫ v in Ioi (0 : ℝ),
    exp (-v) * ((-1 : ℝ) ^ (k - 1) * lowerSpectralKernel α (v / (2 * (k : ℝ))))) = I₂
  have hkn : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  field_simp [hkn, pi_ne_zero, hα0.ne']

end Mathoverflow512616

end
