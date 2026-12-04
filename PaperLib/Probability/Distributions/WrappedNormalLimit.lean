module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Probability.Distributions.VonMises.Angle
public import TauCeti.Probability.Distributions.VonMises.Basic
public import TauCeti.Probability.Distributions.WrappedNormal.Angle
public import TauCeti.Probability.Distributions.WrappedNormal.Density

import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Asymptotics
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Periodization
import TauCeti.Probability.Density

/-!
# Large-Concentration Wrapped Normal Limit of the von Mises Law

As the concentration `κ → ∞`, the von Mises distribution `vonMisesMeasure m κ` on the circle
`AddCircle (2 * π)` approaches the wrapped normal distribution
`wrappedNormalMeasure m (Real.toNNReal κ⁻¹)` with the same location `m` and variance `κ⁻¹`.
Because the peak Haar density grows on the order of `√(2 * π * κ)` while the relative Bessel
normalizer discrepancy and fourth-order cosine phase error are both `O(κ⁻¹)`, the uniform
supremum-norm discrepancy between the two Haar densities decays at the exact sharp rate
`O(κ ^ (-1 / 2))`.

## Main declarations

* `ProbabilityTheory.two_mul_sq_div_pi_sq_le_one_sub_cos`,
  `ProbabilityTheory.sq_div_two_sub_one_sub_cos_bounds`,
  `ProbabilityTheory.sqrt_two_pi_mul_abs_exp_cos_sub_exp_le`: small-angle cosine Taylor bounds on
  `[-π, π]` and uniform `O(κ ^ (-1 / 2))` exponential phase comparison.
* `ProbabilityTheory.exists_abs_inv_exp_neg_mul_besselI_sub_sqrt_le`,
  `ProbabilityTheory.tendsto_inv_exp_neg_mul_besselI_div_sqrt`: large-concentration asymptotic for
  the inverse modified Bessel normalizer `(exp (-κ) * I₀(κ))⁻¹ = √(2 * π * κ) + O(κ ^ (-1 / 2))`.
* `ProbabilityTheory.abs_wrappedNormalPDFReal_zero_sub_principal_le_exp`,
  `ProbabilityTheory.abs_wrappedNormalPDFReal_zero_sub_principal_le`: exponential decay and
  `O(κ ^ (-1 / 2))` control of the wrap-around series tail in `wrappedNormalPDFReal` on `[-π, π]`.
* `ProbabilityTheory.exists_uniform_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le`,
  `ProbabilityTheory.exists_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le`,
  `ProbabilityTheory.tendstoUniformly_vonMisesPDFReal_sub_wrappedNormalPDFReal`,
  `ProbabilityTheory.eventually_forall_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_lt`,
  `ProbabilityTheory.tendsto_iSup_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal`: sharp uniform
  `O(κ ^ (-1 / 2))` rate and supremum convergence on `AddCircle (2 * π)`.
* `ProbabilityTheory.exists_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity_le`,
  `ProbabilityTheory.tendstoUniformly_vonMisesAngleDensity_sub_wrappedNormalAngleDensity`,
  `ProbabilityTheory.tendsto_sSup_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity`: uniform
  and `sSup` convergence of `(2 * π)⁻¹`-rescaled fixed-chart angle densities on `Set.Ico (-π) π`.
* `ProbabilityTheory.exists_abs_measureReal_vonMisesMeasure_sub_wrappedNormalMeasure_le`,
  `ProbabilityTheory.exists_abs_measureReal_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure_le`
  and `ProbabilityTheory.exists_abs_cdf_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure_le`,
  `ProbabilityTheory.tendstoUniformly_cdf_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure`:
  uniform `O(κ ^ (-1 / 2))` total-variation-type set bounds and uniform CDF convergence for the
  circle and fixed-chart angle laws.
* `ProbabilityTheory.tendsto_iSup_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_zero`,
  `ProbabilityTheory.tendsto_sSup_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity_zero`,
  `ProbabilityTheory.abs_vonMisesPDFReal_zero_sub_wrappedNormalPDFReal_zero`,
  `ProbabilityTheory.vonMisesPDFReal_one_lt_wrappedNormalPDFReal_one`,
  `ProbabilityTheory.iSup_abs_vonMisesPDFReal_one_sub_wrappedNormalPDFReal_pos`: non-vacuity and
  sharpness witnesses at `m = 0`, `κ = 0`, and `κ = 1`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability Topology
open scoped NNReal

namespace ProbabilityTheory

local instance instFactTwoPiPosWrappedNormalLimit : Fact (0 < 2 * π) := ⟨two_pi_pos⟩

/-! ### Small-angle cosine Taylor bounds and exponential phase comparison -/

/-- Jordan-type quadratic lower bound for `1 - cos t` on `[-π, π]`:
`2 * t ^ 2 / π ^ 2 ≤ 1 - cos t`. -/
theorem two_mul_sq_div_pi_sq_le_one_sub_cos {t : ℝ} (ht : t ∈ Set.Icc (-π) π) :
    2 * t ^ 2 / π ^ 2 ≤ 1 - Real.cos t := by
  have hcos := Real.cos_le_one_sub_mul_cos_sq (abs_le.mpr ⟨ht.1, ht.2⟩)
  linarith [show 2 / π ^ 2 * t ^ 2 = 2 * t ^ 2 / π ^ 2 by ring]

/-- Fourth-order Taylor error bounds for `1 - cos t` on `ℝ`:
`0 ≤ t ^ 2 / 2 - (1 - cos t) ≤ t ^ 4 / 24`. -/
theorem sq_div_two_sub_one_sub_cos_bounds (t : ℝ) :
    0 ≤ t ^ 2 / 2 - (1 - Real.cos t) ∧ t ^ 2 / 2 - (1 - Real.cos t) ≤ t ^ 4 / 24 := by
  refine ⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := t)], ?_⟩
  let f : ℝ → ℝ := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x
  have hf_deriv (x : ℝ) : HasDerivAt f (Real.sin x - (x - x ^ 3 / 6)) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_pow 2 x).div_const 2))
    have h2 := h1.add (((hasDerivAt_pow 4 x).div_const 24))
    have h3 := h2.sub (Real.hasDerivAt_cos x)
    refine h3.congr_deriv ?_
    ring
  have hf_mono : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf_deriv x).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    rw [interior_Ici] at hx
    rw [(hf_deriv x).deriv]
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube hx.le)
  have hf_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
    have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hx hx
    simpa [f] using h0
  have hf_all : 0 ≤ f t := by
    rcases le_total 0 t with ht | ht
    · exact hf_nonneg ht
    · have heq : f (-t) = f t := by
        simp only [f, Even.neg_pow ⟨1, rfl⟩, Even.neg_pow ⟨2, rfl⟩, Real.cos_neg]
      simpa [heq] using hf_nonneg (neg_nonneg.mpr ht)
  dsimp only [f] at hf_all
  linarith

private lemma abs_exp_neg_sub_exp_neg_le (a b : ℝ) :
    |Real.exp (-a) - Real.exp (-b)| ≤ Real.exp (-min a b) * |a - b| := by
  wlog hab : a ≤ b
  · rw [abs_sub_comm, min_comm, abs_sub_comm a b]
    exact this b a (le_of_not_ge hab)
  have hneg : -b ≤ -a := neg_le_neg hab
  have hbound : ∀ s ∈ Set.Icc (-b) (-a), ‖Real.exp s‖ ≤ Real.exp (-a) := by
    intro s hs
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_exp]
    exact hs.2
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ ↦ (Real.hasDerivAt_exp s).hasDerivWithinAt) hbound (convex_Icc _ _)
    (Set.right_mem_Icc.mpr hneg) (Set.left_mem_Icc.mpr hneg)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm,
    show -b - -a = a - b by ring] at hmv
  rwa [min_eq_left hab]

private lemma sq_mul_exp_neg_mul_le {c u : ℝ} (hc : 0 < c) (hu : 0 ≤ u) :
    u ^ 2 * Real.exp (-(c * u)) ≤ 2 / c ^ 2 := by
  have hpow : (c * u) ^ 2 / (Nat.factorial 2 : ℝ) ≤ Real.exp (c * u) :=
    Real.pow_div_factorial_le_exp (c * u) (mul_nonneg hc.le hu) 2
  have hexp : Real.exp (-(c * u)) = (Real.exp (c * u))⁻¹ := Real.exp_neg (c * u)
  have hpos : 0 < Real.exp (c * u) := Real.exp_pos _
  rw [hexp]
  have hfac : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  rw [hfac, mul_pow, div_le_iff₀ two_pos] at hpow
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hc
  rw [← div_eq_mul_inv, div_le_div_iff₀ hpos hc2]
  nlinarith

/-- Uniform exponential phase comparison on `[-π, π]`: for all `κ > 0` and `t ∈ [-π, π]`,
`√(2 * π * κ) * |exp (κ * (cos t - 1)) - exp (-κ * t ^ 2 / 2)| ≤ C * κ ^ (-1 / 2)` with explicit
constant `C = √(2 * π) * π ^ 4 / 48`. -/
theorem sqrt_two_pi_mul_abs_exp_cos_sub_exp_le {κ t : ℝ} (hκ : 0 < κ)
    (ht : t ∈ Set.Icc (-π) π) :
    Real.sqrt (2 * π * κ) *
        |Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2)| ≤
      (Real.sqrt (2 * π) * π ^ 4 / 48) * κ ^ (-1 / 2 : ℝ) := by
  let a : ℝ := κ * (1 - Real.cos t)
  let b : ℝ := κ * t ^ 2 / 2
  have hcos_bounds := sq_div_two_sub_one_sub_cos_bounds t
  have hcos_low := two_mul_sq_div_pi_sq_le_one_sub_cos ht
  have hab_le : a ≤ b := by
    dsimp [a, b]
    have hcos_ub : 1 - Real.cos t ≤ t ^ 2 / 2 := by linarith [hcos_bounds.1]
    linarith [mul_le_mul_of_nonneg_left hcos_ub hκ.le]
  have hmin : min a b = a := min_eq_left hab_le
  have ha_ge : (2 / π ^ 2) * (κ * t ^ 2) ≤ a := by
    dsimp [a]
    calc (2 / π ^ 2) * (κ * t ^ 2) = κ * (2 * t ^ 2 / π ^ 2) := by ring
      _ ≤ κ * (1 - Real.cos t) := mul_le_mul_of_nonneg_left hcos_low hκ.le
  have hdiff_le : |a - b| ≤ κ * t ^ 4 / 24 := by
    have hdiff_eq : a - b = -(κ * (t ^ 2 / 2 - (1 - Real.cos t))) := by
      dsimp [a, b]; ring
    rw [hdiff_eq, abs_neg, abs_of_nonneg (mul_nonneg hκ.le hcos_bounds.1)]
    calc κ * (t ^ 2 / 2 - (1 - Real.cos t)) ≤ κ * (t ^ 4 / 24) :=
        mul_le_mul_of_nonneg_left hcos_bounds.2 hκ.le
      _ = κ * t ^ 4 / 24 := by ring
  have hexp_mv :
      |Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2)| ≤
        Real.exp (-((2 / π ^ 2) * (κ * t ^ 2))) * (κ * t ^ 4 / 24) := by
    have h1 : κ * (Real.cos t - 1) = -a := by dsimp [a]; ring
    have h2 : -κ * t ^ 2 / 2 = -b := by dsimp [b]; ring
    rw [h1, h2]
    refine (abs_exp_neg_sub_exp_neg_le a b).trans ?_
    rw [hmin]
    exact mul_le_mul (Real.exp_le_exp.mpr (neg_le_neg ha_ge)) hdiff_le (abs_nonneg _)
      (Real.exp_pos _).le
  have hc : 0 < (2 : ℝ) / π ^ 2 := div_pos two_pos (sq_pos_of_pos pi_pos)
  have hu : 0 ≤ κ * t ^ 2 := mul_nonneg hκ.le (sq_nonneg t)
  have hpoly := sq_mul_exp_neg_mul_le hc hu
  have hc_val : (2 : ℝ) / (2 / π ^ 2) ^ 2 = π ^ 4 / 2 := by
    have hpi : π ≠ 0 := pi_pos.ne'
    field_simp [hpi]
  rw [hc_val] at hpoly
  have hsqrt_pow : Real.sqrt (2 * π * κ) * κ⁻¹ = Real.sqrt (2 * π) * κ ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow κ, mul_assoc, ← Real.rpow_neg_one κ,
      ← Real.rpow_add hκ]
    congr 2
    norm_num
  have hterm_eq : Real.sqrt (2 * π * κ) * (Real.exp (-((2 / π ^ 2) * (κ * t ^ 2))) *
      (κ * t ^ 4 / 24)) =
      (Real.sqrt (2 * π) / 24) * ((κ * t ^ 2) ^ 2 * Real.exp (-((2 / π ^ 2) * (κ * t ^ 2)))) *
        κ ^ (-1 / 2 : ℝ) := by
    have hkt : (κ * t ^ 2) ^ 2 * κ⁻¹ = κ * t ^ 4 := by
      have hκ0 : κ ≠ 0 := hκ.ne'
      field_simp [hκ0]
    calc Real.sqrt (2 * π * κ) * (Real.exp (-((2 / π ^ 2) * (κ * t ^ 2))) * (κ * t ^ 4 / 24))
        = (Real.sqrt (2 * π * κ) * κ⁻¹) * ((κ * t ^ 2) ^ 2 *
            Real.exp (-((2 / π ^ 2) * (κ * t ^ 2)))) / 24 := by
          rw [← hkt]
          ring
      _ = (Real.sqrt (2 * π) / 24) * ((κ * t ^ 2) ^ 2 * Real.exp (-((2 / π ^ 2) * (κ * t ^ 2)))) *
            κ ^ (-1 / 2 : ℝ) := by
          rw [hsqrt_pow]
          ring
  calc Real.sqrt (2 * π * κ) *
        |Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2)|
      ≤ Real.sqrt (2 * π * κ) * (Real.exp (-((2 / π ^ 2) * (κ * t ^ 2))) *
          (κ * t ^ 4 / 24)) :=
        mul_le_mul_of_nonneg_left hexp_mv (Real.sqrt_nonneg _)
    _ = (Real.sqrt (2 * π) / 24) * ((κ * t ^ 2) ^ 2 * Real.exp (-((2 / π ^ 2) * (κ * t ^ 2)))) *
          κ ^ (-1 / 2 : ℝ) := hterm_eq
    _ ≤ (Real.sqrt (2 * π) / 24) * (π ^ 4 / 2) * κ ^ (-1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hκ.le _)
        exact mul_le_mul_of_nonneg_left hpoly (by positivity)
    _ = (Real.sqrt (2 * π) * π ^ 4 / 48) * κ ^ (-1 / 2 : ℝ) := by ring

/-! ### Inverse modified Bessel normalizer asymptotic -/

/-- Large-concentration asymptotic for the inverse modified Bessel normalizer: there exists `C > 0`
such that `|(exp (-κ) * I₀(κ))⁻¹ - √(2 * π * κ)| ≤ C * κ ^ (-1 / 2)` for all `κ ≥ 1`. -/
theorem exists_abs_inv_exp_neg_mul_besselI_sub_sqrt_le :
    ∃ C > 0, ∀ κ : ℝ, 1 ≤ κ →
      |(Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)| ≤
        C * κ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₀, hC₀, hlarge⟩ := Real.exists_abs_besselI_sub_leading_le_large 0
  obtain ⟨c₁, _, hc₁, _, hlow⟩ := Real.exists_besselI_bounds (ν := 0) (by norm_num)
  refine ⟨2 * Real.sqrt π * C₀ / c₁, by positivity, fun κ hκ1 ↦ ?_⟩
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  have hg_pos : 0 < Real.exp (-κ) * Real.besselI 0 κ :=
    mul_pos (Real.exp_pos _) (Real.besselI_zero_left_pos κ)
  have hsqrt_pos : 0 < Real.sqrt (2 * π * κ) := Real.sqrt_pos.mpr (by positivity)
  have hlead_eq : (2 * π * κ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt (2 * π * κ))⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have hdiff_bd :
      |Real.exp (-κ) * Real.besselI 0 κ - (Real.sqrt (2 * π * κ))⁻¹| ≤
        C₀ * κ ^ (-(3 / 2 : ℝ)) := by
    have hcancel : Real.exp (-κ) * Real.exp κ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have heq : Real.exp (-κ) * Real.besselI 0 κ - (Real.sqrt (2 * π * κ))⁻¹ =
        Real.exp (-κ) * (Real.besselI 0 κ - (2 * π * κ) ^ (-(1 / 2 : ℝ)) * Real.exp κ) := by
      calc Real.exp (-κ) * Real.besselI 0 κ - (Real.sqrt (2 * π * κ))⁻¹
          = Real.exp (-κ) * Real.besselI 0 κ -
              (Real.sqrt (2 * π * κ))⁻¹ * (Real.exp (-κ) * Real.exp κ) := by
            rw [hcancel, mul_one]
        _ = Real.exp (-κ) * (Real.besselI 0 κ - (2 * π * κ) ^ (-(1 / 2 : ℝ)) * Real.exp κ) := by
            rw [hlead_eq]; ring
    rw [heq, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc Real.exp (-κ) * |Real.besselI 0 κ - (2 * π * κ) ^ (-(1 / 2 : ℝ)) * Real.exp κ|
        ≤ Real.exp (-κ) * (C₀ * κ ^ (-(3 / 2 : ℝ)) * Real.exp κ) :=
          mul_le_mul_of_nonneg_left (hlarge κ hκ1) (Real.exp_pos _).le
      _ = C₀ * κ ^ (-(3 / 2 : ℝ)) * (Real.exp (-κ) * Real.exp κ) := by ring
      _ = C₀ * κ ^ (-(3 / 2 : ℝ)) := by rw [hcancel, mul_one]
  have hg_low : c₁ / Real.sqrt 2 * κ ^ (-1 / 2 : ℝ) ≤ Real.exp (-κ) * Real.besselI 0 κ := by
    have hb := (hlow κ hκ).1
    simp only [Real.rpow_zero, mul_one, zero_sub, neg_zero] at hb
    have h1κ : 1 + κ ≤ 2 * κ := by linarith
    have hrpow : (2 * κ) ^ (-(1 / 2 : ℝ)) ≤ (1 + κ) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith) h1κ (by norm_num)
    have h2κ : (2 * κ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ * κ ^ (-1 / 2 : ℝ) := by
      rw [Real.mul_rpow zero_le_two hκ.le, Real.rpow_neg zero_le_two, Real.sqrt_eq_rpow,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
    have hcancel : Real.exp (-κ) * Real.exp κ = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    calc c₁ / Real.sqrt 2 * κ ^ (-1 / 2 : ℝ) = c₁ * (2 * κ) ^ (-(1 / 2 : ℝ)) := by
          rw [h2κ]; ring
      _ ≤ c₁ * (1 + κ) ^ (-(1 / 2 : ℝ)) := mul_le_mul_of_nonneg_left hrpow hc₁.le
      _ = Real.exp (-κ) * (c₁ * (1 + κ) ^ (-(1 / 2 : ℝ)) * Real.exp κ) := by
          calc c₁ * (1 + κ) ^ (-(1 / 2 : ℝ))
              = c₁ * (1 + κ) ^ (-(1 / 2 : ℝ)) * (Real.exp (-κ) * Real.exp κ) := by
                rw [hcancel, mul_one]
            _ = Real.exp (-κ) * (c₁ * (1 + κ) ^ (-(1 / 2 : ℝ)) * Real.exp κ) := by ring
      _ ≤ Real.exp (-κ) * Real.besselI 0 κ := mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le
  have hinv_eq :
      (Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ) =
        -(Real.sqrt (2 * π * κ) / (Real.exp (-κ) * Real.besselI 0 κ)) *
          (Real.exp (-κ) * Real.besselI 0 κ - (Real.sqrt (2 * π * κ))⁻¹) := by
    have hg0 : Real.exp (-κ) * Real.besselI 0 κ ≠ 0 := hg_pos.ne'
    have hs0 : Real.sqrt (2 * π * κ) ≠ 0 := hsqrt_pos.ne'
    calc (Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)
        = (Real.exp (-κ) * Real.besselI 0 κ)⁻¹ *
              (Real.sqrt (2 * π * κ) * (Real.sqrt (2 * π * κ))⁻¹) -
            (Real.sqrt (2 * π * κ) / (Real.exp (-κ) * Real.besselI 0 κ)) *
              (Real.exp (-κ) * Real.besselI 0 κ) := by
          rw [mul_inv_cancel₀ hs0, mul_one, div_mul_cancel₀ _ hg0]
      _ = -(Real.sqrt (2 * π * κ) / (Real.exp (-κ) * Real.besselI 0 κ)) *
            (Real.exp (-κ) * Real.besselI 0 κ - (Real.sqrt (2 * π * κ))⁻¹) := by
          rw [div_eq_mul_inv]
          ring
  have hratio :
      Real.sqrt (2 * π * κ) / (Real.exp (-κ) * Real.besselI 0 κ) ≤
        2 * Real.sqrt π / c₁ * κ := by
    have hsqrt_id : Real.sqrt (2 * π * κ) / (c₁ / Real.sqrt 2 * κ ^ (-1 / 2 : ℝ)) =
        2 * Real.sqrt π / c₁ * κ := by
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      have hdiv_pow : Real.sqrt κ = κ * κ ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow]
        nth_rw 2 [← Real.rpow_one κ]
        rw [← Real.rpow_add hκ]
        congr 1
        norm_num
      rw [Real.sqrt_mul (by positivity), Real.sqrt_mul zero_le_two, hdiv_pow]
      have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      have hk : κ ^ (-1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
      field_simp [hc₁.ne', h2, hk]
      rw [hsq2]
    refine (div_le_div_of_nonneg_left hsqrt_pos.le (by positivity) hg_low).trans_eq hsqrt_id
  have hpow_mul : κ * κ ^ (-(3 / 2 : ℝ)) = κ ^ (-1 / 2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one κ]
    rw [← Real.rpow_add hκ]
    congr 1
    norm_num
  rw [hinv_eq, abs_mul, abs_neg, abs_of_pos (div_pos hsqrt_pos hg_pos)]
  calc Real.sqrt (2 * π * κ) / (Real.exp (-κ) * Real.besselI 0 κ) *
        |Real.exp (-κ) * Real.besselI 0 κ - (Real.sqrt (2 * π * κ))⁻¹|
      ≤ (2 * Real.sqrt π / c₁ * κ) * (C₀ * κ ^ (-(3 / 2 : ℝ))) :=
        mul_le_mul hratio hdiff_bd (abs_nonneg _) (by positivity)
    _ = (2 * Real.sqrt π * C₀ / c₁) * (κ * κ ^ (-(3 / 2 : ℝ))) := by ring
    _ = (2 * Real.sqrt π * C₀ / c₁) * κ ^ (-1 / 2 : ℝ) := by rw [hpow_mul]

/-- Ratio asymptotic for the inverse modified Bessel normalizer:
`(exp (-κ) * I₀(κ))⁻¹ / √(2 * π * κ) → 1` as `κ → ∞`. -/
theorem tendsto_inv_exp_neg_mul_besselI_div_sqrt :
    Tendsto (fun κ : ℝ ↦ (Real.exp (-κ) * Real.besselI 0 κ)⁻¹ / Real.sqrt (2 * π * κ))
      atTop (𝓝 1) := by
  have h := (Real.tendsto_sqrt_mul_exp_neg_mul_besselI 0).inv₀ one_ne_zero
  rw [inv_one] at h
  refine h.congr fun κ ↦ ?_
  rw [div_eq_mul_inv, mul_inv, mul_inv]
  ring

/-! ### Wrapped normal tail bound -/

private lemma two_pi_mul_gaussianPDFReal_zero_inv {κ x : ℝ} (hκ : 0 < κ) :
    2 * π * gaussianPDFReal 0 (Real.toNNReal κ⁻¹) x =
      Real.sqrt (2 * π * κ) * Real.exp (-κ * x ^ 2 / 2) := by
  let v : ℝ≥0 := Real.toNNReal κ⁻¹
  have hv_coe : (v : ℝ) = κ⁻¹ := Real.coe_toNNReal κ⁻¹ (inv_nonneg.mpr hκ.le)
  rw [gaussianPDFReal_eq_gaussianPDFReal_zero_one, gaussianPDFReal_zero_one, hv_coe, sub_zero]
  have hsqrt_κ : Real.sqrt κ⁻¹ = (Real.sqrt κ)⁻¹ := Real.sqrt_inv κ
  have hsqrt_2π : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr two_pi_pos).ne'
  have hsqrt_κ0 : Real.sqrt κ ≠ 0 := (Real.sqrt_pos.mpr hκ).ne'
  have hsq2π : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π :=
    Real.mul_self_sqrt two_pi_pos.le
  have hpref :
      2 * π * ((Real.sqrt (2 * π))⁻¹ / Real.sqrt κ⁻¹) = Real.sqrt (2 * π * κ) := by
    rw [hsqrt_κ, Real.sqrt_mul two_pi_pos.le]
    nth_rw 1 [← hsq2π]
    field_simp [hsqrt_2π, hsqrt_κ0]
  have hexp :
      -((x / Real.sqrt κ⁻¹) ^ 2 / 2) = -κ * x ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (inv_nonneg.mpr hκ.le), div_inv_eq_mul]
    ring
  have hfac :
      2 * π * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-((x / Real.sqrt κ⁻¹) ^ 2 / 2)) / Real.sqrt κ⁻¹) =
        (2 * π * ((Real.sqrt (2 * π))⁻¹ / Real.sqrt κ⁻¹)) *
          Real.exp (-((x / Real.sqrt κ⁻¹) ^ 2 / 2)) := by
    ring
  rw [hfac, hpref, hexp]

private lemma wrappedNormalPDFReal_zero_sub_principal_eq {κ t : ℝ} (hκ : 0 < κ) :
    wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
        Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2) =
      Real.sqrt (2 * π * κ) *
        ((∑' n : ℕ, Real.exp (-κ * (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 / 2)) +
          ∑' n : ℕ, Real.exp (-κ * (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 / 2)) := by
  let v : ℝ≥0 := Real.toNNReal κ⁻¹
  let f : ℤ → ℝ := fun k ↦ gaussianPDFReal 0 v (t + 2 * π * k)
  have hf_sum : Summable f := by
    simpa [f, zsmul_eq_mul, mul_comm (2 * π) _] using
      summable_gaussianPDFReal_add_zsmul 0 v two_pi_pos.ne' t
  have hf1 : Summable fun n : ℕ ↦ f (n + 1) :=
    hf_sum.comp_injective (fun a b h ↦ by omega)
  have hf2 : Summable fun n : ℕ ↦ f (-(n + 1)) :=
    hf_sum.comp_injective (fun a b h ↦ by omega)
  have hsplit : ∑' k : ℤ, f k =
      (∑' n : ℕ, f (n + 1)) + f 0 + ∑' n : ℕ, f (-(n + 1)) :=
    tsum_of_add_one_of_neg_add_one hf1 hf2
  have hf0 : 2 * π * f 0 = Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2) := by
    simp only [f, Int.cast_zero, mul_zero, add_zero]
    exact two_pi_mul_gaussianPDFReal_zero_inv hκ
  have hf_eq (k : ℤ) :
      2 * π * f k = Real.sqrt (2 * π * κ) * Real.exp (-κ * (t + 2 * π * k) ^ 2 / 2) :=
    two_pi_mul_gaussianPDFReal_zero_inv hκ
  have hw : wrappedNormalPDFReal (0 : ℝ) v t = 2 * π * ∑' k : ℤ, f k := by
    simpa [f] using wrappedNormalPDFReal_coe (0 : ℝ) v t
  have h1 : 2 * π * ∑' n : ℕ, f (n + 1) =
      Real.sqrt (2 * π * κ) *
        ∑' n : ℕ, Real.exp (-κ * (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 / 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simpa [Nat.cast_add, Nat.cast_one] using hf_eq ((n + 1 : ℕ) : ℤ)
  have h2 : 2 * π * ∑' n : ℕ, f (-(n + 1)) =
      Real.sqrt (2 * π * κ) *
        ∑' n : ℕ, Real.exp (-κ * (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 / 2) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    simpa [Nat.cast_add, Nat.cast_one] using hf_eq (-((n + 1 : ℕ) : ℤ))
  rw [hw, hsplit, mul_add, mul_add, hf0, h1, h2]
  ring

/-- Exponential tail bound for the wrap-around sum in `wrappedNormalPDFReal` on `[-π, π]`: for
`κ ≥ 1` and `t ∈ [-π, π]`, the difference between `wrappedNormalPDFReal 0 (toNNReal κ⁻¹) t` and
its principal `k = 0` Gaussian term is nonnegative and bounded by
`4 * √(2 * π * κ) * exp (-κ * π ^ 2 / 2)`. -/
theorem abs_wrappedNormalPDFReal_zero_sub_principal_le_exp {κ t : ℝ} (hκ : 1 ≤ κ)
    (ht : t ∈ Set.Icc (-π) π) :
    0 ≤ wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
        Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2) ∧
      wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
          Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2) ≤
        4 * Real.sqrt (2 * π * κ) * Real.exp (-κ * π ^ 2 / 2) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  rw [wrappedNormalPDFReal_zero_sub_principal_eq hκ0]
  let r : ℝ := Real.exp (-κ * π ^ 2 / 2)
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt_half : r ≤ 1 / 2 := by
    have hexp_ge : 2 ≤ κ * π ^ 2 / 2 := by
      have hπ : 2 ≤ π := Real.two_le_pi
      have hπ2 : 4 ≤ π ^ 2 := by nlinarith
      nlinarith
    have hle : r ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h3 : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
    have hinv : Real.exp (-2) ≤ 1 / 3 := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity)]
      linarith
    linarith
  have hr_lt_one : r < 1 := lt_of_le_of_lt hr_lt_half (by norm_num)
  have hgeom_sum : Summable fun n : ℕ ↦ r ^ (n + 1) :=
    (summable_geometric_of_lt_one hr_pos.le hr_lt_one).mul_left r |>.congr fun n ↦ by
      rw [pow_succ']
  have hterm_pos (n : ℕ) :
      Real.exp (-κ * (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 / 2) ≤ r ^ (n + 1) := by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hlow : π * ((n + 1 : ℕ) : ℝ) ≤ t + 2 * π * ((n + 1 : ℕ) : ℤ) := by
      push_cast
      nlinarith [ht.1, pi_pos]
    have hsq : π ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 := by
      have hsub : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [hn1]
      have h1 : π ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (sq_nonneg π)
      have h2 : (π * ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 := by
        nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg (n + 1))]
      linarith
    have hrpow : r ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * (-κ * π ^ 2 / 2)) := by
      rw [← Real.exp_nat_mul]
    rw [hrpow, Real.exp_le_exp]
    nlinarith
  have hterm_neg (n : ℕ) :
      Real.exp (-κ * (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 / 2) ≤ r ^ (n + 1) := by
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.succ_pos n
    have hupp : t + 2 * π * -((n + 1 : ℕ) : ℤ) ≤ -(π * ((n + 1 : ℕ) : ℝ)) := by
      push_cast
      nlinarith [ht.2, pi_pos]
    have hsq : π ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 := by
      have hsub : ((n + 1 : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by nlinarith [hn1]
      have h1 : π ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ π ^ 2 * ((n + 1 : ℕ) : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left hsub (sq_nonneg π)
      have h2 : (-(π * ((n + 1 : ℕ) : ℝ))) ^ 2 ≤ (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 := by
        nlinarith [mul_nonneg pi_pos.le (Nat.cast_nonneg (n + 1))]
      linarith
    have hrpow : r ^ (n + 1) = Real.exp (((n + 1 : ℕ) : ℝ) * (-κ * π ^ 2 / 2)) := by
      rw [← Real.exp_nat_mul]
    rw [hrpow, Real.exp_le_exp]
    nlinarith
  have hsum_pos : Summable fun n : ℕ ↦
      Real.exp (-κ * (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 / 2) :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm_pos
  have hsum_neg : Summable fun n : ℕ ↦
      Real.exp (-κ * (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 / 2) :=
    hgeom_sum.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hterm_neg
  refine ⟨mul_nonneg (Real.sqrt_nonneg _)
      (add_nonneg (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)
        (tsum_nonneg fun _ ↦ (Real.exp_pos _).le)), ?_⟩
  have hgeom_val : ∑' n : ℕ, r ^ (n + 1) = r * (1 - r)⁻¹ := by
    simp_rw [pow_succ']
    rw [tsum_mul_left, tsum_geometric_of_lt_one hr_pos.le hr_lt_one]
  have hgeom_le : ∑' n : ℕ, r ^ (n + 1) ≤ 2 * r := by
    rw [hgeom_val]
    have h1r : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hinv : (1 - r)⁻¹ ≤ 2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]
      linarith
    calc r * (1 - r)⁻¹ ≤ r * 2 := mul_le_mul_of_nonneg_left hinv hr_pos.le
      _ = 2 * r := by ring
  have htsum_pos_le :
      ∑' n : ℕ, Real.exp (-κ * (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 / 2) ≤ 2 * r :=
    (hsum_pos.tsum_le_tsum hterm_pos hgeom_sum).trans hgeom_le
  have htsum_neg_le :
      ∑' n : ℕ, Real.exp (-κ * (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 / 2) ≤ 2 * r :=
    (hsum_neg.tsum_le_tsum hterm_neg hgeom_sum).trans hgeom_le
  calc Real.sqrt (2 * π * κ) *
        ((∑' n : ℕ, Real.exp (-κ * (t + 2 * π * ((n + 1 : ℕ) : ℤ)) ^ 2 / 2)) +
          ∑' n : ℕ, Real.exp (-κ * (t + 2 * π * -((n + 1 : ℕ) : ℤ)) ^ 2 / 2))
      ≤ Real.sqrt (2 * π * κ) * (2 * r + 2 * r) :=
        mul_le_mul_of_nonneg_left (add_le_add htsum_pos_le htsum_neg_le) (Real.sqrt_nonneg _)
    _ = 4 * Real.sqrt (2 * π * κ) * r := by ring

/-- Uniform `O(κ ^ (-1 / 2))` tail bound for `wrappedNormalPDFReal` on `[-π, π]`: for `κ ≥ 1` and
`t ∈ [-π, π]`,
`|wrappedNormalPDFReal 0 (toNNReal κ⁻¹) t - √(2 * π * κ) * exp (-κ * t ^ 2 / 2)| ≤
(8 * √(2 * π) / π ^ 2) * κ ^ (-1 / 2)`. -/
theorem abs_wrappedNormalPDFReal_zero_sub_principal_le {κ t : ℝ} (hκ : 1 ≤ κ)
    (ht : t ∈ Set.Icc (-π) π) :
    |wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
        Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2)| ≤
      (8 * Real.sqrt (2 * π) / π ^ 2) * κ ^ (-1 / 2 : ℝ) := by
  have hκ0 : 0 < κ := lt_of_lt_of_le zero_lt_one hκ
  have hbd := abs_wrappedNormalPDFReal_zero_sub_principal_le_exp hκ ht
  rw [abs_of_nonneg hbd.1]
  have hc : 0 < π ^ 2 / 2 := div_pos (sq_pos_of_pos pi_pos) two_pos
  have hexp_mul : κ * Real.exp (-κ * π ^ 2 / 2) ≤ 2 / π ^ 2 := by
    have hadd : π ^ 2 / 2 * κ ≤ Real.exp (π ^ 2 / 2 * κ) := by
      linarith [Real.add_one_le_exp (π ^ 2 / 2 * κ)]
    have hpos : 0 < Real.exp (π ^ 2 / 2 * κ) := Real.exp_pos _
    rw [show -κ * π ^ 2 / 2 = -(π ^ 2 / 2 * κ) by ring, Real.exp_neg, ← div_eq_mul_inv,
      div_le_div_iff₀ hpos (sq_pos_of_pos pi_pos)]
    linarith
  have hsqrt_id : Real.sqrt (2 * π * κ) = Real.sqrt (2 * π) * κ * κ ^ (-1 / 2 : ℝ) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow κ]
    nth_rw 2 [← Real.rpow_one κ]
    rw [mul_assoc, ← Real.rpow_add hκ0]
    congr 2
    norm_num
  calc wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
        Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2)
      ≤ 4 * Real.sqrt (2 * π * κ) * Real.exp (-κ * π ^ 2 / 2) := hbd.2
    _ = 4 * Real.sqrt (2 * π) * (κ * Real.exp (-κ * π ^ 2 / 2)) * κ ^ (-1 / 2 : ℝ) := by
        rw [hsqrt_id]; ring
    _ ≤ 4 * Real.sqrt (2 * π) * (2 / π ^ 2) * κ ^ (-1 / 2 : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hκ0.le _)
        exact mul_le_mul_of_nonneg_left hexp_mul (by positivity)
    _ = (8 * Real.sqrt (2 * π) / π ^ 2) * κ ^ (-1 / 2 : ℝ) := by ring

/-! ### Uniform quantitative convergence on the circle and fixed angle chart -/

private lemma tendsto_const_mul_rpow_neg_half (C : ℝ) :
    Tendsto (fun κ : ℝ ↦ C * κ ^ (-1 / 2 : ℝ)) atTop (𝓝 0) := by
  have h := (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  rw [mul_zero] at h
  refine h.congr fun κ ↦ ?_
  rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]

private lemma tendstoUniformly_zero_of_abs_le_rpow {α : Type*} {F : ℝ → α → ℝ} (C : ℝ)
    (hbd : ∀ κ : ℝ, 1 ≤ κ → ∀ x : α, |F κ x| ≤ C * κ ^ (-1 / 2 : ℝ)) :
    TendstoUniformly F 0 atTop := by
  refine Metric.tendstoUniformly_iff.mpr fun ε hε ↦ ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (tendsto_const_mul_rpow_neg_half C).eventually (Iio_mem_nhds hε)] with κ hκ1 hκlt x
  rw [Pi.zero_apply, Real.dist_eq, zero_sub, abs_neg]
  exact (hbd κ hκ1 x).trans_lt hκlt

/-- Uniform quantitative asymptotic approximation across all locations and angles on
`AddCircle (2 * π)`: there exists `C > 0` such that for all `κ ≥ 1` and all `m, θ`,
`|vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (toNNReal κ⁻¹) θ| ≤ C * κ ^ (-1 / 2)`. -/
theorem exists_uniform_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le :
    ∃ C > 0, ∀ κ : ℝ, 1 ≤ κ → ∀ m θ : AddCircle (2 * π),
      |vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ| ≤
        C * κ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hBessel⟩ := exists_abs_inv_exp_neg_mul_besselI_sub_sqrt_le
  let C₂ : ℝ := Real.sqrt (2 * π) * π ^ 4 / 48
  let C₃ : ℝ := 8 * Real.sqrt (2 * π) / π ^ 2
  refine ⟨C₁ + C₂ + C₃, by positivity, fun κ hκ1 m θ ↦ ?_⟩
  have hκ : 0 < κ := lt_of_lt_of_le zero_lt_one hκ1
  let t : ℝ := (AddCircle.equivIco (2 * π) (-π) (θ - m) : ℝ)
  have ht_ico : t ∈ Set.Ico (-π) π := by
    have hprop := (AddCircle.equivIco (2 * π) (-π) (θ - m)).property
    simpa [show -π + 2 * π = π by ring] using hprop
  have ht_icc : t ∈ Set.Icc (-π) π := Set.Ico_subset_Icc_self ht_ico
  have ht_coe : (t : AddCircle (2 * π)) = θ - m := AddCircle.coe_equivIco
  have hvm : vonMisesPDFReal m κ θ =
      (Real.exp (-κ) * Real.besselI 0 κ)⁻¹ * Real.exp (κ * (Real.cos t - 1)) := by
    have hvm0 : vonMisesPDFReal m κ θ = vonMisesPDFReal (0 : ℝ) κ t := by
      simp only [vonMisesPDFReal_def, ← ht_coe, AddCircle.coe_zero, sub_zero]
    rw [hvm0, vonMisesPDFReal_coe_coe, sub_zero]
    have hexp_eq : Real.exp (κ * (Real.cos t - 1)) = Real.exp (κ * Real.cos t) * Real.exp (-κ) := by
      rw [mul_sub, mul_one, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
    have hcancel : Real.exp κ * Real.exp (-κ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [hexp_eq, mul_inv, ← Real.exp_neg (-κ), neg_neg, div_eq_mul_inv]
    calc Real.exp (κ * Real.cos t) * (Real.besselI 0 κ)⁻¹
        = (Real.besselI 0 κ)⁻¹ * Real.exp (κ * Real.cos t) * (Real.exp κ * Real.exp (-κ)) := by
          rw [hcancel, mul_one, mul_comm]
      _ = Real.exp κ * (Real.besselI 0 κ)⁻¹ * (Real.exp (κ * Real.cos t) * Real.exp (-κ)) := by
          ring
  have hwn : wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ =
      wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t := by
    simp only [wrappedNormalPDFReal_def, ← ht_coe, AddCircle.coe_zero, sub_zero]
  have hexp_le_one : Real.exp (κ * (Real.cos t - 1)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonneg_of_nonpos hκ.le (sub_nonpos.mpr (Real.cos_le_one t))
  have hsplit :
      vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ =
        ((Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)) *
            Real.exp (κ * (Real.cos t - 1)) +
          Real.sqrt (2 * π * κ) *
            (Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2)) -
          (wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
            Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2)) := by
    rw [hvm, hwn]
    ring
  have h1 :
      |((Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)) *
          Real.exp (κ * (Real.cos t - 1))| ≤ C₁ * κ ^ (-1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |(Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)| *
          Real.exp (κ * (Real.cos t - 1))
        ≤ (C₁ * κ ^ (-1 / 2 : ℝ)) * 1 :=
          mul_le_mul (hBessel κ hκ1) hexp_le_one (Real.exp_pos _).le
            (mul_nonneg hC₁.le (Real.rpow_nonneg hκ.le _))
      _ = C₁ * κ ^ (-1 / 2 : ℝ) := mul_one _
  have h2 :
      |Real.sqrt (2 * π * κ) *
          (Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2))| ≤
        C₂ * κ ^ (-1 / 2 : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact sqrt_two_pi_mul_abs_exp_cos_sub_exp_le hκ ht_icc
  have h3 :
      |wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
          Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2)| ≤
        C₃ * κ ^ (-1 / 2 : ℝ) :=
    abs_wrappedNormalPDFReal_zero_sub_principal_le hκ1 ht_icc
  rw [hsplit]
  calc |((Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)) *
            Real.exp (κ * (Real.cos t - 1)) +
          Real.sqrt (2 * π * κ) *
            (Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2)) -
          (wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
            Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2))|
      ≤ |((Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)) *
            Real.exp (κ * (Real.cos t - 1)) +
          Real.sqrt (2 * π * κ) *
            (Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2))| +
          |wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
            Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2)| := abs_sub _ _
    _ ≤ |((Real.exp (-κ) * Real.besselI 0 κ)⁻¹ - Real.sqrt (2 * π * κ)) *
            Real.exp (κ * (Real.cos t - 1))| +
          |Real.sqrt (2 * π * κ) *
            (Real.exp (κ * (Real.cos t - 1)) - Real.exp (-κ * t ^ 2 / 2))| +
          |wrappedNormalPDFReal (0 : ℝ) (Real.toNNReal κ⁻¹) t -
            Real.sqrt (2 * π * κ) * Real.exp (-κ * t ^ 2 / 2)| :=
        add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C₁ * κ ^ (-1 / 2 : ℝ) + C₂ * κ ^ (-1 / 2 : ℝ) + C₃ * κ ^ (-1 / 2 : ℝ) :=
        add_le_add (add_le_add h1 h2) h3
    _ = (C₁ + C₂ + C₃) * κ ^ (-1 / 2 : ℝ) := by ring

/-- Quantitative large-concentration convergence rate on `AddCircle (2 * π)` for a fixed location
`m`: there exists `C > 0` such that for all `κ ≥ 1` and all `θ : AddCircle (2 * π)`,
`|vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (toNNReal κ⁻¹) θ| ≤ C * κ ^ (-1 / 2)`. -/
theorem exists_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le (m : AddCircle (2 * π)) :
    ∃ C > 0, ∀ κ : ℝ, 1 ≤ κ → ∀ θ : AddCircle (2 * π),
      |vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ| ≤
        C * κ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_uniform_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le
  exact ⟨C, hC, fun κ hκ θ ↦ hbd κ hκ m θ⟩

/-- Uniform convergence on `AddCircle (2 * π)` of
`vonMisesPDFReal m κ - wrappedNormalPDFReal m (toNNReal κ⁻¹)` to `0` as `κ → ∞`. -/
theorem tendstoUniformly_vonMisesPDFReal_sub_wrappedNormalPDFReal (m : AddCircle (2 * π)) :
    TendstoUniformly
      (fun κ : ℝ ↦ fun θ : AddCircle (2 * π) ↦
        vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ)
      0 atTop := by
  obtain ⟨C, _, hbd⟩ := exists_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le m
  exact tendstoUniformly_zero_of_abs_le_rpow C hbd

/-- Uniform epsilon-delta form of convergence of `vonMisesPDFReal m κ` to
`wrappedNormalPDFReal m (toNNReal κ⁻¹)` on `AddCircle (2 * π)`. -/
theorem eventually_forall_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_lt
    (m : AddCircle (2 * π)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ in atTop, ∀ θ : AddCircle (2 * π),
      |vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ| < ε := by
  have h := (Metric.tendstoUniformly_iff.mp
    (tendstoUniformly_vonMisesPDFReal_sub_wrappedNormalPDFReal m)) ε hε
  filter_upwards [h] with κ hκ θ
  simpa [Real.dist_eq, abs_sub_comm] using hκ θ

/-- Supremum-norm convergence of the Haar density difference on `AddCircle (2 * π)` as `κ → ∞`:
`⨆ θ, |vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (toNNReal κ⁻¹) θ| → 0`. -/
theorem tendsto_iSup_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal (m : AddCircle (2 * π)) :
    Tendsto
      (fun κ : ℝ ↦ ⨆ θ : AddCircle (2 * π),
        |vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ|)
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le m
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_rpow_neg_half C) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ1
    have hbdd : BddAbove (Set.range fun θ : AddCircle (2 * π) ↦
        |vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ|) :=
      ⟨C * κ ^ (-1 / 2 : ℝ), Set.forall_mem_range.mpr (hbd κ hκ1)⟩
    exact (abs_nonneg _).trans (le_ciSup hbdd 0)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ1
    exact ciSup_le (hbd κ hκ1)

/-- Quantitative rate for the `(2 * π)⁻¹`-rescaled fixed-chart angle densities on all of `ℝ`:
there exists `C > 0` such that for all `κ ≥ 1` and all `z : ℝ`,
`|vonMisesPDFReal m κ z / (2 * π) - wrappedNormalPDFReal m (toNNReal κ⁻¹) z / (2 * π)| ≤
C * κ ^ (-1 / 2)`. -/
theorem exists_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity_le
    (m : AddCircle (2 * π)) :
    ∃ C > 0, ∀ κ : ℝ, 1 ≤ κ → ∀ z : ℝ,
      |vonMisesPDFReal m κ z / (2 * π) -
          wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) z / (2 * π)| ≤
        C * κ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le m
  refine ⟨C / (2 * π), div_pos hC two_pi_pos, fun κ hκ1 z ↦ ?_⟩
  rw [← sub_div, abs_div, abs_of_pos two_pi_pos, div_eq_mul_inv]
  calc |vonMisesPDFReal m κ z - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) z| * (2 * π)⁻¹
      ≤ (C * κ ^ (-1 / 2 : ℝ)) * (2 * π)⁻¹ :=
        mul_le_mul_of_nonneg_right (hbd κ hκ1 z) (inv_nonneg.mpr two_pi_pos.le)
    _ = C / (2 * π) * κ ^ (-1 / 2 : ℝ) := by ring

/-- Uniform convergence of the `(2 * π)⁻¹`-rescaled angle density difference on all of `ℝ` as
`κ → ∞`. -/
theorem tendstoUniformly_vonMisesAngleDensity_sub_wrappedNormalAngleDensity
    (m : AddCircle (2 * π)) :
    TendstoUniformly
      (fun κ z : ℝ ↦
        vonMisesPDFReal m κ z / (2 * π) -
          wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) z / (2 * π))
      0 atTop := by
  obtain ⟨C, _, hbd⟩ := exists_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity_le m
  exact tendstoUniformly_zero_of_abs_le_rpow C hbd

/-- Supremum convergence of the `(2 * π)⁻¹`-rescaled angle density difference on the fixed chart
`Set.Ico (-π) π` as `κ → ∞`. -/
theorem tendsto_sSup_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity
    (m : AddCircle (2 * π)) :
    Tendsto
      (fun κ : ℝ ↦ sSup
        ((fun z : ℝ ↦
          |vonMisesPDFReal m κ z / (2 * π) -
              wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) z / (2 * π)|) '' Set.Ico (-π) π))
      atTop (𝓝 0) := by
  obtain ⟨C, _, hbd⟩ := exists_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity_le m
  have hmem : -π ∈ Set.Ico (-π) π := Set.left_mem_Ico.mpr (neg_lt_self pi_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_const_mul_rpow_neg_half C) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ1
    have hbdd : BddAbove ((fun z : ℝ ↦
        |vonMisesPDFReal m κ z / (2 * π) -
            wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) z / (2 * π)|) '' Set.Ico (-π) π) := by
      refine ⟨C * κ ^ (-1 / 2 : ℝ), ?_⟩
      rintro y ⟨z, _, rfl⟩
      exact hbd κ hκ1 z
    exact (abs_nonneg _).trans (le_csSup hbdd ⟨-π, hmem, rfl⟩)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ1
    refine csSup_le ⟨_, ⟨-π, hmem, rfl⟩⟩ ?_
    rintro y ⟨z, _, rfl⟩
    exact hbd κ hκ1 z

/-! ### Total-variation-type set bounds and uniform CDF convergence -/

/-- Uniform `O(κ ^ (-1 / 2))` total-variation-type bound for measurable sets under
`vonMisesMeasure m κ` and `wrappedNormalMeasure m (toNNReal κ⁻¹)` on `AddCircle (2 * π)`. -/
theorem exists_abs_measureReal_vonMisesMeasure_sub_wrappedNormalMeasure_le
    (m : AddCircle (2 * π)) :
    ∃ C > 0, ∀ κ : ℝ, 1 ≤ κ → ∀ s : Set (AddCircle (2 * π)), MeasurableSet s →
      |(vonMisesMeasure m κ).real s -
          (wrappedNormalMeasure m (Real.toNNReal κ⁻¹)).real s| ≤
        C * κ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_le m
  refine ⟨C, hC, fun κ hκ1 s hs ↦ ?_⟩
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  have hv_ne : Real.toNNReal κ⁻¹ ≠ 0 := by
    rw [ne_eq, Real.toNNReal_eq_zero, not_le]
    exact inv_pos.mpr (lt_of_lt_of_le zero_lt_one hκ1)
  have hvm_int : IntegrableOn (vonMisesPDFReal m κ) s AddCircle.haarAddCircle :=
    (continuous_vonMisesPDFReal m κ).continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ |>.mono_set (Set.subset_univ s)
  have hwn_int : IntegrableOn (wrappedNormalPDFReal m (Real.toNNReal κ⁻¹)) s
      AddCircle.haarAddCircle :=
    (continuous_wrappedNormalPDFReal m (Real.toNNReal κ⁻¹)).continuousOn.integrableOn_compact'
      isCompact_univ MeasurableSet.univ |>.mono_set (Set.subset_univ s)
  have hvm_real : (vonMisesMeasure m κ).real s = ∫ θ in s, vonMisesPDFReal m κ θ
      ∂AddCircle.haarAddCircle := by
    rw [vonMisesMeasure_of_nonneg hκ0, vonMisesPDF_def]
    exact measureReal_withDensity_ofReal
      (ae_of_all _ fun θ ↦ (vonMisesPDFReal_pos m κ θ).le) hs
      hvm_int.aestronglyMeasurable.aemeasurable
  have hwn_real : (wrappedNormalMeasure m (Real.toNNReal κ⁻¹)).real s =
      ∫ θ in s, wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ ∂AddCircle.haarAddCircle := by
    have hwn_def : wrappedNormalPDF m (Real.toNNReal κ⁻¹) =
        fun θ ↦ ENNReal.ofReal (wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ) :=
      funext fun θ ↦ wrappedNormalPDF_apply m _ θ
    rw [wrappedNormalMeasure_eq_withDensity m hv_ne, hwn_def]
    exact measureReal_withDensity_ofReal
      (ae_of_all _ fun θ ↦ wrappedNormalPDFReal_nonneg m _ θ) hs
      hwn_int.aestronglyMeasurable.aemeasurable
  rw [hvm_real, hwn_real, ← integral_sub hvm_int hwn_int]
  calc |∫ θ in s, (vonMisesPDFReal m κ θ -
          wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ) ∂AddCircle.haarAddCircle|
      ≤ ∫ θ in s, |vonMisesPDFReal m κ θ -
          wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ| ∂AddCircle.haarAddCircle := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun θ ↦ vonMisesPDFReal m κ θ - wrappedNormalPDFReal m (Real.toNNReal κ⁻¹) θ)
          (μ := AddCircle.haarAddCircle.restrict s)
    _ ≤ ∫ _ in s, (C * κ ^ (-1 / 2 : ℝ)) ∂AddCircle.haarAddCircle := by
        refine setIntegral_mono_on (hvm_int.sub hwn_int).norm
          (integrable_const (C * κ ^ (-1 / 2 : ℝ))).integrableOn hs fun θ _ ↦ hbd κ hκ1 θ
    _ = C * κ ^ (-1 / 2 : ℝ) * AddCircle.haarAddCircle.real s := by
        rw [setIntegral_const, smul_eq_mul, mul_comm]
    _ ≤ C * κ ^ (-1 / 2 : ℝ) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC.le (Real.rpow_nonneg hκ0 _))
        exact measureReal_le_one
    _ = C * κ ^ (-1 / 2 : ℝ) := mul_one _

/-- Uniform `O(κ ^ (-1 / 2))` total-variation-type bound for measurable subsets of `ℝ` under the
fixed-chart angle laws `vonMisesAngleMeasure m κ` and
`wrappedNormalAngleMeasure m (toNNReal κ⁻¹)`. -/
theorem exists_abs_measureReal_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure_le
    (m : AddCircle (2 * π)) :
    ∃ C > 0, ∀ κ : ℝ, 1 ≤ κ → ∀ s : Set ℝ, MeasurableSet s →
      |(vonMisesAngleMeasure m κ).real s -
          (wrappedNormalAngleMeasure m (Real.toNNReal κ⁻¹)).real s| ≤
        C * κ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_measureReal_vonMisesMeasure_sub_wrappedNormalMeasure_le m
  refine ⟨C, hC, fun κ hκ1 s hs ↦ ?_⟩
  let φ : AddCircle (2 * π) → ℝ := fun θ ↦ (AddCircle.equivIco (2 * π) (-π) θ : ℝ)
  have hφ : Measurable φ :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (2 * π) (-π)).measurable
  rw [vonMisesAngleMeasure_def, wrappedNormalAngleMeasure_def,
    measureReal_def, measureReal_def,
    Measure.map_apply hφ hs, Measure.map_apply hφ hs]
  exact hbd κ hκ1 (φ ⁻¹' s) (hφ hs)

/-- Uniform `O(κ ^ (-1 / 2))` bound on the fixed-chart angle CDF difference
`|cdf (vonMisesAngleMeasure m κ) x - cdf (wrappedNormalAngleMeasure m (toNNReal κ⁻¹)) x|`. -/
theorem exists_abs_cdf_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure_le
    (m : AddCircle (2 * π)) :
    ∃ C > 0, ∀ κ : ℝ, 1 ≤ κ → ∀ x : ℝ,
      |cdf (vonMisesAngleMeasure m κ) x -
          cdf (wrappedNormalAngleMeasure m (Real.toNNReal κ⁻¹)) x| ≤
        C * κ ^ (-1 / 2 : ℝ) := by
  obtain ⟨C, hC, hbd⟩ :=
    exists_abs_measureReal_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure_le m
  refine ⟨C, hC, fun κ hκ1 x ↦ ?_⟩
  have hκ0 : 0 ≤ κ := zero_le_one.trans hκ1
  have _ : IsProbabilityMeasure (vonMisesAngleMeasure m κ) :=
    isProbabilityMeasure_vonMisesAngleMeasure m hκ0
  rw [cdf_eq_real, cdf_eq_real]
  exact hbd κ hκ1 (Set.Iic x) measurableSet_Iic

/-- Uniform convergence of the fixed-chart angle CDFs `cdf (vonMisesAngleMeasure m κ)` to
`cdf (wrappedNormalAngleMeasure m (toNNReal κ⁻¹))` on `ℝ` as `κ → ∞`. -/
theorem tendstoUniformly_cdf_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure
    (m : AddCircle (2 * π)) :
    TendstoUniformly
      (fun κ x : ℝ ↦
        cdf (vonMisesAngleMeasure m κ) x -
          cdf (wrappedNormalAngleMeasure m (Real.toNNReal κ⁻¹)) x)
      0 atTop := by
  obtain ⟨C, _, hbd⟩ := exists_abs_cdf_vonMisesAngleMeasure_sub_wrappedNormalAngleMeasure_le m
  exact tendstoUniformly_zero_of_abs_le_rpow C hbd

/-! ### Non-vacuity and sharpness witnesses -/

/-- Non-vacuity witness at `m = 0`: the circle supremum-norm difference tends to `0` as `κ → ∞`. -/
theorem tendsto_iSup_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal_zero :
    Tendsto
      (fun κ : ℝ ↦ ⨆ θ : AddCircle (2 * π),
        |vonMisesPDFReal 0 κ θ - wrappedNormalPDFReal 0 (Real.toNNReal κ⁻¹) θ|)
      atTop (𝓝 0) :=
  tendsto_iSup_abs_vonMisesPDFReal_sub_wrappedNormalPDFReal 0

/-- Non-vacuity witness at `m = 0`: the fixed-chart angle-density `sSup` difference on
`Set.Ico (-π) π` tends to `0` as `κ → ∞`. -/
theorem tendsto_sSup_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity_zero :
    Tendsto
      (fun κ : ℝ ↦ sSup
        ((fun z : ℝ ↦
          |vonMisesPDFReal 0 κ z / (2 * π) -
              wrappedNormalPDFReal 0 (Real.toNNReal κ⁻¹) z / (2 * π)|) '' Set.Ico (-π) π))
      atTop (𝓝 0) :=
  tendsto_sSup_abs_vonMisesAngleDensity_sub_wrappedNormalAngleDensity 0

/-- Sharpness witness at `κ = 0`: the zero-concentration von Mises density is identically `1`
whereas the totalized zero-variance wrapped normal density is identically `0`, so
large-concentration scaling is essential. -/
theorem abs_vonMisesPDFReal_zero_sub_wrappedNormalPDFReal_zero (m θ : AddCircle (2 * π)) :
    vonMisesPDFReal m 0 θ = 1 ∧
      wrappedNormalPDFReal m (Real.toNNReal (0 : ℝ)⁻¹) θ = 0 ∧
      |vonMisesPDFReal m 0 θ - wrappedNormalPDFReal m (Real.toNNReal (0 : ℝ)⁻¹) θ| = 1 := by
  have hvm : vonMisesPDFReal m 0 θ = 1 := by
    simp only [vonMisesPDFReal_def, zero_mul, Real.exp_zero, Real.besselI_zero, ↓reduceIte,
      div_one]
  have hwn : wrappedNormalPDFReal m (Real.toNNReal (0 : ℝ)⁻¹) θ = 0 := by
    simp [wrappedNormalPDFReal_zero_var]
  refine ⟨hvm, hwn, ?_⟩
  rw [hvm, hwn, sub_zero, abs_one]

/-- Strict disagreement witness at unit concentration `κ = 1`: at the mode `θ = m`,
`vonMisesPDFReal m 1 m < wrappedNormalPDFReal m (toNNReal 1⁻¹) m`. -/
theorem vonMisesPDFReal_one_lt_wrappedNormalPDFReal_one (m : AddCircle (2 * π)) :
    vonMisesPDFReal m 1 m < wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹) m := by
  have hvm_eq : vonMisesPDFReal m 1 m = Real.exp 1 / Real.besselI 0 1 := by
    simp only [vonMisesPDFReal_def, sub_self, ← AddCircle.coe_zero, Function.Periodic.lift_coe,
      Real.cos_zero, mul_one]
  have hwn_eq : wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹) m =
      wrappedNormalPDFReal (0 : ℝ) 1 (0 : ℝ) := by
    simp only [wrappedNormalPDFReal_def, sub_self, AddCircle.coe_zero, inv_one, Real.toNNReal_one]
  have hI0 : (5 / 4 : ℝ) ≤ Real.besselI 0 1 := by
    have hs := Real.hasSum_besselI_natCast 0 1
    have hsum2 := sum_le_hasSum (Finset.range 2) (fun j _ ↦ by positivity) hs
    have hval :
        ∑ j ∈ Finset.range 2, ((1 : ℝ) / 2) ^ (2 * j + 0) /
          ((Nat.factorial j : ℝ) * (Nat.factorial (j + 0) : ℝ)) = 5 / 4 := by
      simp [Finset.sum_range_succ, Nat.factorial]
      norm_num
    linarith
  have hvm_lt : vonMisesPDFReal m 1 m < (2.4 : ℝ) := by
    rw [hvm_eq]
    have hexp1 : Real.exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    calc Real.exp 1 / Real.besselI 0 1
        < 2.72 / Real.besselI 0 1 :=
          div_lt_div_of_pos_right hexp1 (Real.besselI_zero_left_pos 1)
      _ ≤ 2.72 / (5 / 4 : ℝ) :=
          div_le_div_of_nonneg_left (by norm_num) (by norm_num) hI0
      _ < 2.4 := by norm_num
  have hwn_gt : (2.4 : ℝ) < wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹) m := by
    rw [hwn_eq, wrappedNormalPDFReal_coe]
    have hsum := summable_gaussianPDFReal_add_zsmul 0 (1 : ℝ≥0) two_pi_pos.ne' 0
    have hk0 : gaussianPDFReal 0 1 0 ≤ ∑' k : ℤ, gaussianPDFReal 0 1 (0 + 2 * π * k) := by
      have hterm := hsum.le_tsum 0 fun k _ ↦ gaussianPDFReal_nonneg _ _ _
      simpa [zsmul_eq_mul, mul_comm] using hterm
    have h0_eq : 2 * π * gaussianPDFReal 0 1 0 = Real.sqrt (2 * π) := by
      rw [gaussianPDFReal_zero_one]
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        Real.exp_zero, mul_one]
      have hsq : Real.sqrt (2 * π) * Real.sqrt (2 * π) = 2 * π :=
        Real.mul_self_sqrt two_pi_pos.le
      have hpos : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr two_pi_pos).ne'
      nth_rw 1 [← hsq]
      field_simp [hpos]
    have h24_lt : (2.4 : ℝ) < Real.sqrt (2 * π) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.4)]
      refine Real.sqrt_lt_sqrt (by norm_num) ?_
      linarith [Real.pi_gt_three]
    calc (2.4 : ℝ) < Real.sqrt (2 * π) := h24_lt
      _ = 2 * π * gaussianPDFReal 0 1 0 := h0_eq.symm
      _ ≤ 2 * π * ∑' k : ℤ, gaussianPDFReal 0 1 (0 + 2 * π * k) :=
          mul_le_mul_of_nonneg_left hk0 two_pi_pos.le
  exact hvm_lt.trans hwn_gt

/-- Positivity of the circle supremum discrepancy at unit concentration `κ = 1`. -/
theorem iSup_abs_vonMisesPDFReal_one_sub_wrappedNormalPDFReal_pos (m : AddCircle (2 * π)) :
    0 < ⨆ θ : AddCircle (2 * π),
      |vonMisesPDFReal m 1 θ - wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹) θ| := by
  have hlt := vonMisesPDFReal_one_lt_wrappedNormalPDFReal_one m
  have hpos : 0 < |vonMisesPDFReal m 1 m - wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹) m| :=
    abs_pos.mpr (sub_ne_zero.mpr hlt.ne)
  have hcont : Continuous fun θ : AddCircle (2 * π) ↦
      |vonMisesPDFReal m 1 θ - wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹) θ| :=
    ((continuous_vonMisesPDFReal m 1).sub
      (continuous_wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹))).abs
  have hbdd : BddAbove (Set.range fun θ : AddCircle (2 * π) ↦
      |vonMisesPDFReal m 1 θ - wrappedNormalPDFReal m (Real.toNNReal (1 : ℝ)⁻¹) θ|) := by
    rw [← Set.image_univ]
    exact isCompact_univ.bddAbove_image hcont.continuousOn
  exact hpos.trans_le (le_ciSup hbdd m)

end ProbabilityTheory

end
