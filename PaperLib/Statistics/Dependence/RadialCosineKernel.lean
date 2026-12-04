module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Székely Radial Cosine and Capped Singular Kernels

Schwinger-parameter theory of radial singular-kernel integrals on finite-dimensional Euclidean
spaces underlying population distance covariance and energy statistics, following Székely, Rizzo,
and Bakirov (2007) and Székely and Rizzo (2013), proved under standard Lean axioms.

## Main declarations

- `ProbabilityTheory.szekelyConstant`: normalizing constant
  $c_p = \pi^{(p+1)/2} / \Gamma((p+1)/2)$, with `ProbabilityTheory.szekelyConstant_def`,
  `ProbabilityTheory.szekelyConstant_one`, `ProbabilityTheory.szekelyConstant_pos`,
  `ProbabilityTheory.szekelyConstant_ne_zero`, and
  `ProbabilityTheory.inv_szekelyConstant_one_mul`.
- `ProbabilityTheory.integrable_one_sub_cos_inner_div_norm_pow`,
  `ProbabilityTheory.integral_one_sub_cos_inner_div_norm_pow`: radial cosine singular integral
  $\int_{\mathbb{R}^p} (1 - \cos\langle s, x\rangle) / \|s\|^{p+1}\,\mathrm{d}s = c_p \|x\|$.
- `ProbabilityTheory.cappedRadialConstant`,
  `ProbabilityTheory.integrable_min_four_mul_sq_div_norm_pow`,
  `ProbabilityTheory.integral_min_four_mul_sq_div_norm_pow`: integrability and homogeneous linear
  scaling of the radial capped-quadratic singular kernel
  $s \mapsto \min(4, \|s\|^2 a^2) / \|s\|^{p+1}$.
- `ProbabilityTheory.szekelyFourPointFactor`, `ProbabilityTheory.szekelyFourPointKernel`,
  `ProbabilityTheory.integrable_szekelyFourPointKernel_slice`,
  `ProbabilityTheory.integral_norm_szekelyFourPointKernel_le`,
  `ProbabilityTheory.integral_szekelyFourPointKernel_slice`: four-point product Fourier cosine
  kernel and its exact Euclidean slice integral and first-moment norm bound.
-/

public section

open MeasureTheory Filter Set
open scoped Topology ENNReal NNReal InnerProductSpace

namespace ProbabilityTheory

/-! ### Székely normalizing constant and radial cosine integral -/

section RadialCosine

/-- **Székely normalizing constant.** For dimension $p \in \mathbb{N}$, the radial singular-kernel
constant $c_p = \pi^{(p+1)/2} / \Gamma((p+1)/2)$ governing the Fourier representation of Euclidean
norms. -/
noncomputable def szekelyConstant (p : ℕ) : ℝ :=
  Real.pi ^ (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2)

theorem szekelyConstant_def (p : ℕ) :
    szekelyConstant p = Real.pi ^ (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2) := by
  rfl

@[simp, grind =]
theorem szekelyConstant_one : szekelyConstant 1 = Real.pi := by
  rw [szekelyConstant_def]
  have h1 : (((1 : ℕ) : ℝ) + 1) / 2 = 1 := by norm_num
  rw [h1, Real.rpow_one, Real.Gamma_one, div_one]

/-- Positivity of `szekelyConstant p` for every positive dimension `1 ≤ p`. -/
theorem szekelyConstant_pos {p : ℕ} (hp : 1 ≤ p) : 0 < szekelyConstant p := by
  rw [szekelyConstant_def]
  have hp_cast : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
  have hexp : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by linarith
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos hexp)

/-- Nonvanishing of `szekelyConstant p` for `1 ≤ p`. -/
theorem szekelyConstant_ne_zero {p : ℕ} (hp : 1 ≤ p) : szekelyConstant p ≠ 0 :=
  (szekelyConstant_pos hp).ne'

/-- Product-inverse closed form $(c_1 c_n)^{-1} = \Gamma((n+1)/2) / \pi^{(n+3)/2}$ appearing in
scalar-against-$n$-vector distance covariance. -/
theorem inv_szekelyConstant_one_mul (n : ℕ) :
    (szekelyConstant 1 * szekelyConstant n)⁻¹ =
      Real.Gamma (((n : ℝ) + 1) / 2) / Real.pi ^ (((n : ℝ) + 3) / 2) := by
  rw [szekelyConstant_one, szekelyConstant_def]
  have hpi : Real.pi * Real.pi ^ (((n : ℝ) + 1) / 2) = Real.pi ^ (((n : ℝ) + 3) / 2) := by
    calc
      Real.pi * Real.pi ^ (((n : ℝ) + 1) / 2)
          = Real.pi ^ (1 : ℝ) * Real.pi ^ (((n : ℝ) + 1) / 2) := by rw [Real.rpow_one]
      _ = Real.pi ^ ((1 : ℝ) + ((n : ℝ) + 1) / 2) := (Real.rpow_add Real.pi_pos _ _).symm
      _ = Real.pi ^ (((n : ℝ) + 3) / 2) := by congr 1; ring
  rw [mul_div_assoc', hpi, inv_div]

private lemma schwinger_inner_u_eq {r u : ℝ} (hr : 0 < r) (hu : 0 < u) :
    u ^ (-(1 / 2 : ℝ)) * ((r / (2 * u)) * Real.exp (-r ^ 2 / (4 * u))) =
      u ^ ((-1 : ℝ) - 1) *
        ((r ^ 2 / 4) * (Real.exp (-((r ^ 2 / 4) * u ^ (-1 : ℝ))) *
          ((r ^ 2 / 4) * u ^ (-1 : ℝ)) ^ ((1 / 2 : ℝ) - 1))) := by
  have hu_inv_pos : 0 < u ^ (-1 : ℝ) := Real.rpow_pos_of_pos hu _
  have hr_sq_pos : 0 < r ^ 2 / 4 := by positivity
  have h1 : ((r ^ 2 / 4) * u ^ (-1 : ℝ)) ^ ((1 / 2 : ℝ) - 1) =
      (2 / r) * u ^ (1 / 2 : ℝ) := by
    have heq : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
    rw [heq, Real.mul_rpow hr_sq_pos.le hu_inv_pos.le, ← Real.rpow_mul hu.le]
    have hexp : (-1 : ℝ) * -(1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hexp]
    have hr2 : r ^ 2 / 4 = (r / 2) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
    rw [hr2, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ r / 2)]
    have hexp2 : (2 : ℝ) * -(1 / 2 : ℝ) = -1 := by norm_num
    rw [hexp2, Real.rpow_neg_one]; ring
  have h2 : u ^ ((-1 : ℝ) - 1) * u ^ (1 / 2 : ℝ) = u ^ (-(1 / 2 : ℝ)) / u := by
    calc
      u ^ ((-1 : ℝ) - 1) * u ^ (1 / 2 : ℝ)
          = u ^ (((-1 : ℝ) - 1) + 1 / 2) := (Real.rpow_add hu _ _).symm
      _ = u ^ (-(1 / 2 : ℝ) + -1) := by congr 1; norm_num
      _ = u ^ (-(1 / 2 : ℝ)) * u ^ (-1 : ℝ) := Real.rpow_add hu _ _
      _ = u ^ (-(1 / 2 : ℝ)) / u := by rw [Real.rpow_neg_one, ← div_eq_mul_inv]
  have h3 : -((r ^ 2 / 4) * u ^ (-1 : ℝ)) = -r ^ 2 / (4 * u) := by
    rw [Real.rpow_neg_one]; ring
  rw [h1, h3]
  calc
    u ^ (-(1 / 2 : ℝ)) * (r / (2 * u) * Real.exp (-r ^ 2 / (4 * u)))
        = (r / 2) * (u ^ (-(1 / 2 : ℝ)) / u) * Real.exp (-r ^ 2 / (4 * u)) := by ring
    _ = (r / 2) * (u ^ ((-1 : ℝ) - 1) * u ^ (1 / 2 : ℝ)) * Real.exp (-r ^ 2 / (4 * u)) := by
          rw [h2]
    _ = u ^ ((-1 : ℝ) - 1) *
          ((r ^ 2 / 4) * (Real.exp (-r ^ 2 / (4 * u)) * (2 / r * u ^ (1 / 2 : ℝ)))) := by
          field_simp [hr.ne']; ring

private lemma integrableOn_and_integral_rpow_neg_half_one_sub_exp {a : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun u : ℝ ↦ u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a ^ 2 / (4 * u)))) (Ioi 0) ∧
      (∫ u in Ioi 0, u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a ^ 2 / (4 * u)))) =
        √Real.pi * a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  let H : ℝ × ℝ → ℝ := fun ur ↦
    ur.1 ^ (-(1 / 2 : ℝ)) * ((ur.2 / (2 * ur.1)) * Real.exp (-ur.2 ^ 2 / (4 * ur.1)))
  let μ₁ : Measure ℝ := volume.restrict (Ioi 0)
  let μ₂ : Measure ℝ := volume.restrict (Ioc 0 a)
  have hH_meas : Measurable H := by fun_prop
  have hH_nonneg : ∀ u ∈ Ioi (0 : ℝ), ∀ r ∈ Ioc (0 : ℝ) a, 0 ≤ H (u, r) := fun u hu r hr ↦ by
    have hu_pos : 0 < u := hu
    exact mul_nonneg (Real.rpow_nonneg hu_pos.le _)
      (mul_nonneg (div_nonneg hr.1.le (by linarith)) (Real.exp_pos _).le)
  have hu_slice : ∀ r ∈ Ioc (0 : ℝ) a,
      IntegrableOn (fun u ↦ H (u, r)) (Ioi 0) ∧
        (∫ u in Ioi 0, H (u, r)) = √Real.pi := by
    intro r hr
    have hr_pos : 0 < r := hr.1
    have hb_pos : 0 < r ^ 2 / 4 := by positivity
    let h : ℝ → ℝ := fun z ↦ Real.exp (-z) * z ^ ((1 / 2 : ℝ) - 1)
    let g : ℝ → ℝ := fun y ↦ (r ^ 2 / 4) * h ((r ^ 2 / 4) * y)
    have hh_int : IntegrableOn h (Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
    have hg_int : IntegrableOn g (Ioi 0) := by
      have hcomp : IntegrableOn (fun y ↦ h ((r ^ 2 / 4) * y)) (Ioi 0) := by
        rw [integrableOn_Ioi_comp_mul_left_iff h 0 hb_pos, mul_zero]; exact hh_int
      exact hcomp.const_mul (r ^ 2 / 4)
    have hinv_int : IntegrableOn (fun u : ℝ ↦ u ^ ((-1 : ℝ) - 1) • g (u ^ (-1 : ℝ))) (Ioi 0) :=
      (integrableOn_Ioi_comp_rpow_iff' g (by norm_num : (-1 : ℝ) ≠ 0)).mpr hg_int
    have hcongr : EqOn (fun u : ℝ ↦ u ^ ((-1 : ℝ) - 1) • g (u ^ (-1 : ℝ)))
        (fun u ↦ H (u, r)) (Ioi 0) := fun u hu ↦ by
      simpa [H, g, h, smul_eq_mul] using (schwinger_inner_u_eq hr_pos hu).symm
    refine ⟨hinv_int.congr_fun hcongr measurableSet_Ioi, ?_⟩
    rw [← setIntegral_congr_fun measurableSet_Ioi hcongr]
    have hcomp_eq : (∫ u in Ioi 0, u ^ ((-1 : ℝ) - 1) • g (u ^ (-1 : ℝ))) =
        ∫ y in Ioi 0, g y := by
      simpa [abs_neg, abs_one, one_mul] using
        integral_comp_rpow_Ioi g (by norm_num : (-1 : ℝ) ≠ 0)
    have hmul_eq : (∫ y in Ioi 0, g y) = ∫ z in Ioi 0, h z := by
      change ∫ y in Ioi 0, (r ^ 2 / 4) • h ((r ^ 2 / 4) * y) = ∫ z in Ioi 0, h z
      rw [integral_smul, integral_comp_mul_left_Ioi' h 0 hb_pos, mul_zero]
    rw [hcomp_eq, hmul_eq, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2),
      Real.Gamma_one_half_eq]
  have hr_slice : ∀ u ∈ Ioi (0 : ℝ),
      (∫ r in Ioc 0 a, H (u, r)) =
        u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a ^ 2 / (4 * u))) := by
    intro u hu
    have hderiv : ∀ r ∈ Set.uIcc 0 a,
        HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / (4 * u)))
          ((r / (2 * u)) * Real.exp (-r ^ 2 / (4 * u))) r := fun r _ ↦ by
      have hd0 : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * r) r := by simpa using hasDerivAt_pow 2 r
      have hd1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (4 * u)) (-(2 * r) / (4 * u)) r :=
        hd0.neg.div_const (4 * u)
      have hd2 : HasDerivAt (fun x : ℝ ↦ -Real.exp (-x ^ 2 / (4 * u)))
          (-(Real.exp (-r ^ 2 / (4 * u)) * (-(2 * r) / (4 * u)))) r :=
        ((Real.hasDerivAt_exp _).comp r hd1).neg
      convert hd2 using 1
      ring
    have hint_ivl : IntervalIntegrable
        (fun r : ℝ ↦ (r / (2 * u)) * Real.exp (-r ^ 2 / (4 * u))) volume 0 a :=
      (by fun_prop : Continuous _).intervalIntegrable 0 a
    have hivl := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl
    have hsub : -Real.exp (-a ^ 2 / (4 * u)) - -Real.exp (-0 ^ 2 / (4 * u)) =
        1 - Real.exp (-a ^ 2 / (4 * u)) := by simp [sub_eq_add_neg, add_comm]
    rw [hsub] at hivl
    calc
      (∫ r in Ioc 0 a, H (u, r))
          = u ^ (-(1 / 2 : ℝ)) *
              ∫ r in (0 : ℝ)..a, (r / (2 * u)) * Real.exp (-r ^ 2 / (4 * u)) := by
            simp only [H, integral_const_mul, intervalIntegral.integral_of_le ha_pos.le]
      _ = u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a ^ 2 / (4 * u))) := by rw [hivl]
  have hH_int : Integrable H (μ₁.prod μ₂) := by
    rw [integrable_prod_iff' hH_meas.aestronglyMeasurable]
    have hae_r : ∀ᵐ r ∂μ₂, r ∈ Ioc (0 : ℝ) a := ae_restrict_mem measurableSet_Ioc
    refine ⟨hae_r.mono fun r hr ↦ (hu_slice r hr).1, ?_⟩
    have hnorm_eq : (fun r ↦ ∫ u, ‖H (u, r)‖ ∂μ₁) =ᵐ[μ₂] fun _ ↦ √Real.pi := by
      refine hae_r.mono fun r hr ↦ ?_
      have hnn : EqOn (fun u ↦ ‖H (u, r)‖) (fun u ↦ H (u, r)) (Ioi 0) := fun u hu ↦
        Real.norm_of_nonneg (hH_nonneg u hu r hr)
      change (∫ u in Ioi 0, ‖H (u, r)‖) = √Real.pi
      rw [setIntegral_congr_fun measurableSet_Ioi hnn, (hu_slice r hr).2]
    have : IsFiniteMeasure μ₂ := ⟨by simp [μ₂, Real.volume_Ioc]⟩
    exact (integrable_const (√Real.pi)).congr hnorm_eq.symm
  have hcongr_u : (fun u ↦ ∫ r, H (u, r) ∂μ₂) =ᵐ[μ₁]
      fun u ↦ u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-a ^ 2 / (4 * u))) :=
    (ae_restrict_mem measurableSet_Ioi).mono hr_slice
  refine ⟨hH_int.integral_prod_left.congr hcongr_u, ?_⟩
  rw [← integral_congr_ae hcongr_u, ← integral_prod H hH_int, integral_prod_symm H hH_int]
  have hcongr_r : (fun r ↦ ∫ u, H (u, r) ∂μ₁) =ᵐ[μ₂] fun _ ↦ √Real.pi :=
    (ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ (hu_slice r hr).2
  rw [integral_congr_ae hcongr_r, integral_const, Measure.real,
    Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal ha_pos.le, smul_eq_mul, mul_comm]

private lemma integrable_rexp_neg_mul_sq_norm {p : ℕ} {u : ℝ} (hu : 0 < u) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦ Real.exp (-u * ‖s‖ ^ 2)) volume := by
  have hb_re : 0 < ((u : ℂ)).re := by simpa using hu
  have h := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (u : ℂ)) hb_re 0 (0 : EuclideanSpace ℝ (Fin p))
  refine h.re.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  dsimp only [RCLike.re_to_complex]
  have heq : -(u : ℂ) * (‖s‖ : ℂ) ^ 2 + 0 * (⟪(0 : EuclideanSpace ℝ (Fin p)), s⟫_ℝ : ℂ) =
      ((-u * ‖s‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [heq, ← Complex.ofReal_exp, Complex.ofReal_re]

private lemma integrable_and_integral_gaussian_one_sub_cos {p : ℕ} {u : ℝ} (hu : 0 < u)
    (x : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦
      Real.exp (-u * ‖s‖ ^ 2) * (1 - Real.cos ⟪s, x⟫_ℝ)) volume ∧
      (∫ s : EuclideanSpace ℝ (Fin p), Real.exp (-u * ‖s‖ ^ 2) * (1 - Real.cos ⟪s, x⟫_ℝ)) =
        (Real.pi / u) ^ ((p : ℝ) / 2) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u))) := by
  have hb_re : 0 < ((u : ℂ)).re := by simpa using hu
  have hint_c := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (u : ℂ)) hb_re Complex.I x
  have hint_g := integrable_rexp_neg_mul_sq_norm (p := p) hu
  have hre_eq : ∀ s : EuclideanSpace ℝ (Fin p),
      (Complex.exp (-(u : ℂ) * (‖s‖ : ℂ) ^ 2 + Complex.I * (⟪x, s⟫_ℝ : ℂ))).re =
        Real.exp (-u * ‖s‖ ^ 2) * Real.cos ⟪s, x⟫_ℝ := fun s ↦ by
    have heq : -(u : ℂ) * (‖s‖ : ℂ) ^ 2 + Complex.I * (⟪x, s⟫_ℝ : ℂ) =
        ((-u * ‖s‖ ^ 2 : ℝ) : ℂ) + (⟪s, x⟫_ℝ : ℂ) * Complex.I := by
      rw [real_inner_comm]; push_cast; ring
    rw [heq, Complex.exp_add, ← Complex.ofReal_exp, Complex.re_ofReal_mul,
      Complex.exp_ofReal_mul_I_re]
  have hint_cos : Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦
      Real.exp (-u * ‖s‖ ^ 2) * Real.cos ⟪s, x⟫_ℝ) volume :=
    hint_c.re.congr (Filter.Eventually.of_forall hre_eq)
  have hint_diff : Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦
      Real.exp (-u * ‖s‖ ^ 2) * (1 - Real.cos ⟪s, x⟫_ℝ)) volume :=
    (hint_g.sub hint_cos).congr (Filter.Eventually.of_forall fun s ↦ by
      dsimp only [Pi.sub_apply]; ring)
  refine ⟨hint_diff, ?_⟩
  have hval_c := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (b := (u : ℂ)) hb_re Complex.I x
  have hval_re : (∫ s : EuclideanSpace ℝ (Fin p),
      Real.exp (-u * ‖s‖ ^ 2) * Real.cos ⟪s, x⟫_ℝ) =
        (Real.pi / u) ^ ((p : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)) := by
    calc
      (∫ s : EuclideanSpace ℝ (Fin p), Real.exp (-u * ‖s‖ ^ 2) * Real.cos ⟪s, x⟫_ℝ)
          = (∫ s : EuclideanSpace ℝ (Fin p),
              Complex.exp (-(u : ℂ) * (‖s‖ : ℂ) ^ 2 + Complex.I * (⟪x, s⟫_ℝ : ℂ))).re := by
            rw [integral_congr_ae (Filter.Eventually.of_forall fun s ↦ (hre_eq s).symm)]
            exact Complex.reCLM.integral_comp_comm hint_c
      _ = ((Real.pi / (u : ℂ)) ^ (Fintype.card (Fin p) / 2 : ℂ) *
            Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (u : ℂ)))).re := by rw [hval_c]
      _ = (Real.pi / u) ^ ((p : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)) := by
            have hdiv_nn : 0 ≤ Real.pi / u := div_nonneg Real.pi_pos.le hu.le
            have h1 : (Real.pi / (u : ℂ)) ^ (Fintype.card (Fin p) / 2 : ℂ) =
                (((Real.pi / u) ^ ((p : ℝ) / 2) : ℝ) : ℂ) := by
              rw [Fintype.card_fin]
              have hc1 : (Real.pi : ℂ) / (u : ℂ) = ((Real.pi / u : ℝ) : ℂ) := by push_cast; rfl
              have hc2 : ((p : ℂ) / 2 : ℂ) = (((p : ℝ) / 2 : ℝ) : ℂ) := by push_cast; rfl
              rw [hc1, hc2, ← Complex.ofReal_cpow hdiv_nn]
            have h2 : Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (u : ℂ))) =
                ((Real.exp (-‖x‖ ^ 2 / (4 * u)) : ℝ) : ℂ) := by
              rw [Complex.ofReal_exp]; congr 1; rw [Complex.I_sq]; push_cast; ring
            rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hval_g : (∫ s : EuclideanSpace ℝ (Fin p), Real.exp (-u * ‖s‖ ^ 2)) =
      (Real.pi / u) ^ ((p : ℝ) / 2) := by
    simpa [finrank_euclideanSpace_fin] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin p)) hu
  calc
    (∫ s : EuclideanSpace ℝ (Fin p), Real.exp (-u * ‖s‖ ^ 2) * (1 - Real.cos ⟪s, x⟫_ℝ))
        = (∫ s : EuclideanSpace ℝ (Fin p), Real.exp (-u * ‖s‖ ^ 2)) -
            (∫ s : EuclideanSpace ℝ (Fin p), Real.exp (-u * ‖s‖ ^ 2) * Real.cos ⟪s, x⟫_ℝ) := by
          rw [← integral_sub hint_g hint_cos]
          exact integral_congr_ae (Filter.Eventually.of_forall fun _ ↦ by ring)
    _ = (Real.pi / u) ^ ((p : ℝ) / 2) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u))) := by
          rw [hval_g, hval_re]; ring

private lemma inv_norm_pow_eq_schwinger_integral {p : ℕ} {s : EuclideanSpace ℝ (Fin p)}
    (hs : s ≠ 0) :
    (‖s‖ ^ (p + 1))⁻¹ =
      (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ *
        ∫ u in Ioi (0 : ℝ), u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖s‖ ^ 2) := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hb_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos hs_pos
  have hα : 0 < ((p : ℝ) + 1) / 2 := by positivity
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ (((p : ℝ) + 1) / 2 - 1)
  have hsub := integral_comp_mul_right_Ioi' g 0 hb_pos
  rw [zero_mul, ← Real.Gamma_eq_integral hα] at hsub
  have hpoint : EqOn (fun u : ℝ ↦ ‖s‖ ^ 2 • g (u * ‖s‖ ^ 2))
      (fun u : ℝ ↦ ‖s‖ ^ (p + 1) * (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖s‖ ^ 2)))
      (Ioi 0) := fun u hu ↦ by
    have hu_pos : 0 < u := hu
    have hexp1 : ((p : ℝ) + 1) / 2 - 1 = ((p : ℝ) - 1) / 2 := by ring
    have hs_pow : (‖s‖ ^ 2) * (‖s‖ ^ 2) ^ (((p : ℝ) - 1) / 2) = ‖s‖ ^ (p + 1) := by
      calc
        (‖s‖ ^ 2) * (‖s‖ ^ 2) ^ (((p : ℝ) - 1) / 2)
            = ‖s‖ ^ (2 : ℝ) * (‖s‖ ^ (2 : ℝ)) ^ (((p : ℝ) - 1) / 2) := by rw [Real.rpow_two]
        _ = ‖s‖ ^ (2 : ℝ) * ‖s‖ ^ ((2 : ℝ) * (((p : ℝ) - 1) / 2)) := by
              rw [← Real.rpow_mul hs_pos.le]
        _ = ‖s‖ ^ ((2 : ℝ) + (2 : ℝ) * (((p : ℝ) - 1) / 2)) :=
              (Real.rpow_add hs_pos _ _).symm
        _ = ‖s‖ ^ (((p + 1 : ℕ) : ℝ)) := by congr 1; push_cast; ring
        _ = ‖s‖ ^ (p + 1) := Real.rpow_natCast ‖s‖ (p + 1)
    change ‖s‖ ^ 2 * (Real.exp (-(u * ‖s‖ ^ 2)) * (u * ‖s‖ ^ 2) ^ (((p : ℝ) + 1) / 2 - 1)) = _
    rw [hexp1, ← neg_mul, Real.mul_rpow hu_pos.le hb_pos.le]
    calc
      ‖s‖ ^ 2 * (Real.exp (-u * ‖s‖ ^ 2) *
          (u ^ (((p : ℝ) - 1) / 2) * (‖s‖ ^ 2) ^ (((p : ℝ) - 1) / 2)))
          = (‖s‖ ^ 2 * (‖s‖ ^ 2) ^ (((p : ℝ) - 1) / 2)) *
              (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖s‖ ^ 2)) := by ring
      _ = ‖s‖ ^ (p + 1) * (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖s‖ ^ 2)) := by rw [hs_pow]
  have hGamma_eq : Real.Gamma (((p : ℝ) + 1) / 2) =
      ‖s‖ ^ (p + 1) *
        ∫ u in Ioi (0 : ℝ), u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖s‖ ^ 2) := by
    rw [← hsub, ← integral_smul, setIntegral_congr_fun measurableSet_Ioi hpoint,
      integral_const_mul]
  have hGamma_pos : 0 < Real.Gamma (((p : ℝ) + 1) / 2) := Real.Gamma_pos_of_pos hα
  have hnorm_pos : 0 < ‖s‖ ^ (p + 1) := pow_pos hs_pos _
  refine mul_left_cancel₀ hnorm_pos.ne' ?_
  rw [mul_inv_cancel₀ hnorm_pos.ne']
  calc
    (1 : ℝ) = (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ * Real.Gamma (((p : ℝ) + 1) / 2) :=
      (inv_mul_cancel₀ hGamma_pos.ne').symm
    _ = ‖s‖ ^ (p + 1) * ((Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ *
          ∫ u in Ioi (0 : ℝ), u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖s‖ ^ 2)) := by
          rw [hGamma_eq]; ring

private lemma ae_ne_zero_euclideanSpace {p : ℕ} (hp : 1 ≤ p) :
    ∀ᵐ s : EuclideanSpace ℝ (Fin p) ∂volume, s ≠ 0 := by
  have : Nonempty (Fin p) := ⟨⟨0, by omega⟩⟩
  rw [ae_iff]
  have hset : {s : EuclideanSpace ℝ (Fin p) | ¬ s ≠ 0} = {(0 : EuclideanSpace ℝ (Fin p))} := by
    ext s; simp
  rw [hset]
  exact measure_singleton 0

private lemma integrable_and_integral_one_sub_cos_inner_div_norm_pow_aux {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦ (1 - Real.cos ⟪s, x⟫_ℝ) / ‖s‖ ^ (p + 1))
        volume ∧
      (∫ s : EuclideanSpace ℝ (Fin p), (1 - Real.cos ⟪s, x⟫_ℝ) / ‖s‖ ^ (p + 1)) =
        szekelyConstant p * ‖x‖ := by
  let K : EuclideanSpace ℝ (Fin p) × ℝ → ℝ := fun su ↦
    su.2 ^ (((p : ℝ) - 1) / 2) *
      (Real.exp (-su.2 * ‖su.1‖ ^ 2) * (1 - Real.cos ⟪su.1, x⟫_ℝ))
  let μu : Measure ℝ := volume.restrict (Ioi 0)
  have hK_meas : Measurable K := by fun_prop
  have hK_nonneg : ∀ s : EuclideanSpace ℝ (Fin p), ∀ u ∈ Ioi (0 : ℝ), 0 ≤ K (s, u) :=
    fun s u hu ↦ mul_nonneg (Real.rpow_nonneg hu.le _)
      (mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one ⟪s, x⟫_ℝ]))
  have hu_pow : ∀ u ∈ Ioi (0 : ℝ),
      u ^ (((p : ℝ) - 1) / 2) * (Real.pi / u) ^ ((p : ℝ) / 2) =
        Real.pi ^ ((p : ℝ) / 2) * u ^ (-(1 / 2 : ℝ)) := fun u hu ↦ by
    have hu_pos : 0 < u := hu
    calc
      u ^ (((p : ℝ) - 1) / 2) * (Real.pi / u) ^ ((p : ℝ) / 2)
          = u ^ (((p : ℝ) - 1) / 2) * (Real.pi ^ ((p : ℝ) / 2) / u ^ ((p : ℝ) / 2)) := by
            rw [Real.div_rpow Real.pi_pos.le hu_pos.le]
      _ = Real.pi ^ ((p : ℝ) / 2) * (u ^ (((p : ℝ) - 1) / 2) * (u ^ ((p : ℝ) / 2))⁻¹) := by ring
      _ = Real.pi ^ ((p : ℝ) / 2) * (u ^ (((p : ℝ) - 1) / 2) * u ^ (-((p : ℝ) / 2))) := by
            rw [← Real.rpow_neg hu_pos.le]
      _ = Real.pi ^ ((p : ℝ) / 2) * u ^ (-(1 / 2 : ℝ)) := by
            rw [← Real.rpow_add hu_pos]; congr 2; ring
  have hs_slice : ∀ u ∈ Ioi (0 : ℝ),
      Integrable (fun s ↦ K (s, u)) volume ∧
        (∫ s, K (s, u)) =
          Real.pi ^ ((p : ℝ) / 2) *
            (u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u)))) := fun u hu ↦ by
    obtain ⟨hint, hval⟩ := integrable_and_integral_gaussian_one_sub_cos hu x
    refine ⟨hint.const_mul (u ^ (((p : ℝ) - 1) / 2)), ?_⟩
    simp only [K, integral_const_mul, hval]
    rw [← mul_assoc, hu_pow u hu, mul_assoc]
  obtain ⟨hu_int_final, hu_val_final⟩ :=
    integrableOn_and_integral_rpow_neg_half_one_sub_exp (norm_nonneg x)
  have hK_int : Integrable K (volume.prod μu) := by
    rw [integrable_prod_iff' hK_meas.aestronglyMeasurable]
    have hae_u : ∀ᵐ u ∂μu, u ∈ Ioi (0 : ℝ) := ae_restrict_mem measurableSet_Ioi
    refine ⟨hae_u.mono fun u hu ↦ (hs_slice u hu).1, ?_⟩
    have hnorm_eq : (fun u ↦ ∫ s, ‖K (s, u)‖) =ᵐ[μu]
        fun u ↦ Real.pi ^ ((p : ℝ) / 2) *
          (u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u)))) := by
      refine hae_u.mono fun u hu ↦ ?_
      have hnn : ∀ s, ‖K (s, u)‖ = K (s, u) := fun s ↦ Real.norm_of_nonneg (hK_nonneg s u hu)
      simp_rw [hnn, (hs_slice u hu).2]
    exact (hu_int_final.const_mul (Real.pi ^ ((p : ℝ) / 2))).congr hnorm_eq.symm
  have hs_int_u : Integrable (fun s ↦ (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ * ∫ u, K (s, u) ∂μu)
      volume :=
    hK_int.integral_prod_left.const_mul _
  have hae_s : (fun s : EuclideanSpace ℝ (Fin p) ↦
      (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ * ∫ u, K (s, u) ∂μu) =ᵐ[volume]
        fun s ↦ (1 - Real.cos ⟪s, x⟫_ℝ) / ‖s‖ ^ (p + 1) := by
    refine (ae_ne_zero_euclideanSpace hp).mono fun s hs ↦ ?_
    have hpull : (∫ u, K (s, u) ∂μu) =
        (1 - Real.cos ⟪s, x⟫_ℝ) *
          ∫ u in Ioi (0 : ℝ), u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖s‖ ^ 2) := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by simp only [K]; ring
    change (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ * (∫ u, K (s, u) ∂μu) =
      (1 - Real.cos ⟪s, x⟫_ℝ) / ‖s‖ ^ (p + 1)
    rw [hpull, ← mul_assoc, mul_comm (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹, mul_assoc,
      ← inv_norm_pow_eq_schwinger_integral hs, div_eq_mul_inv]
  refine ⟨hs_int_u.congr hae_s, ?_⟩
  rw [← integral_congr_ae hae_s, integral_const_mul, ← integral_prod K hK_int,
    integral_prod_symm K hK_int]
  have hcongr_u : (fun u ↦ ∫ s, K (s, u)) =ᵐ[μu]
      fun u ↦ Real.pi ^ ((p : ℝ) / 2) *
        (u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u)))) :=
    (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ (hs_slice u hu).2
  rw [integral_congr_ae hcongr_u, integral_const_mul]
  change (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ *
      (Real.pi ^ ((p : ℝ) / 2) *
        ∫ u in Ioi (0 : ℝ), u ^ (-(1 / 2 : ℝ)) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u)))) = _
  rw [hu_val_final, szekelyConstant_def]
  have hpi_pow : Real.pi ^ ((p : ℝ) / 2) * √Real.pi = Real.pi ^ (((p : ℝ) + 1) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]; congr 1; ring
  calc
    (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ * (Real.pi ^ ((p : ℝ) / 2) * (√Real.pi * ‖x‖))
        = (Real.Gamma (((p : ℝ) + 1) / 2))⁻¹ *
            ((Real.pi ^ ((p : ℝ) / 2) * √Real.pi) * ‖x‖) := by ring
    _ = Real.pi ^ (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2) * ‖x‖ := by
          rw [hpi_pow, div_eq_inv_mul]; ring

/-- **Integrability of the Székely–Rizzo–Bakirov radial cosine kernel.** For every `1 ≤ p` and
`x : EuclideanSpace ℝ (Fin p)`, the function `s ↦ (1 - cos ⟪s, x⟫) / ‖s‖ ^ (p + 1)` is Lebesgue
integrable on `ℝ^p`. -/
theorem integrable_one_sub_cos_inner_div_norm_pow {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦ (1 - Real.cos ⟪s, x⟫_ℝ) / ‖s‖ ^ (p + 1))
      volume :=
  (integrable_and_integral_one_sub_cos_inner_div_norm_pow_aux hp x).1

/-- **Székely–Rizzo–Bakirov radial cosine integral.** For every `1 ≤ p` and
`x : EuclideanSpace ℝ (Fin p)`,
`∫ s, (1 - cos ⟪s, x⟫) / ‖s‖ ^ (p + 1) = szekelyConstant p * ‖x‖`. -/
theorem integral_one_sub_cos_inner_div_norm_pow {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    (∫ s : EuclideanSpace ℝ (Fin p), (1 - Real.cos ⟪s, x⟫_ℝ) / ‖s‖ ^ (p + 1)) =
      szekelyConstant p * ‖x‖ :=
  (integrable_and_integral_one_sub_cos_inner_div_norm_pow_aux hp x).2

end RadialCosine

/-! ### Capped radial singular kernel and homogeneous scaling -/

section CappedRadialKernel

private lemma min_four_le_eight_one_sub_exp {u : ℝ} (hu : 0 ≤ u) :
    min (4 : ℝ) u ≤ 8 * (1 - Real.exp (-u / 4)) := by
  by_cases h4 : u ≤ 4
  · rw [min_eq_right h4]
    have h1 : Real.exp (-u / 4) ≤ 1 - u / 8 := by
      have hexp : 1 + u / 4 ≤ Real.exp (u / 4) := by linarith [Real.add_one_le_exp (u / 4)]
      have hpos : 0 < 1 + u / 4 := by linarith
      have hinv : Real.exp (-u / 4) ≤ (1 + u / 4)⁻¹ := by
        have : -u / 4 = -(u / 4) := by ring
        rw [this, Real.exp_neg]
        exact (inv_le_inv₀ (Real.exp_pos _) hpos).mpr hexp
      have hrat : (1 + u / 4)⁻¹ ≤ 1 - u / 8 := by
        rw [inv_le_iff_one_le_mul₀ hpos]; nlinarith
      exact hinv.trans hrat
    linarith
  · push Not at h4
    rw [min_eq_left h4.le]
    have h1 : Real.exp (-u / 4) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-1) ≤ 1 / 2 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      rw [Real.exp_neg, one_div]
      exact (inv_le_inv₀ (Real.exp_pos 1) (by norm_num)).mpr he
    linarith

private lemma integrable_one_sub_exp_sq_div_norm_pow_unit {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦
      (1 - Real.exp (-‖s‖ ^ 2 / 4)) / ‖s‖ ^ (p + 1)) volume := by
  let M : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin p) → ℝ := fun sx ↦
    Real.exp (-1 * ‖sx.2‖ ^ 2) * ((1 - Real.cos ⟪sx.1, sx.2⟫_ℝ) / ‖sx.1‖ ^ (p + 1))
  have hM_meas : Measurable M :=
    (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((continuous_norm.measurable.comp measurable_snd).pow_const 2))).mul
      ((measurable_const.sub (Real.continuous_cos.measurable.comp continuous_inner.measurable)).div
        ((continuous_norm.measurable.comp measurable_fst).pow_const (p + 1)))
  have hM_nn : ∀ s x : EuclideanSpace ℝ (Fin p), 0 ≤ M (s, x) := fun s x ↦
    mul_nonneg (Real.exp_pos _).le
      (div_nonneg (by linarith [Real.cos_le_one ⟪s, x⟫_ℝ]) (pow_nonneg (norm_nonneg _) _))
  have hM_int : Integrable M (volume.prod volume) := by
    rw [integrable_prod_iff' hM_meas.aestronglyMeasurable]
    refine ⟨Filter.Eventually.of_forall fun x ↦
      (integrable_one_sub_cos_inner_div_norm_pow hp x).const_mul (Real.exp (-1 * ‖x‖ ^ 2)), ?_⟩
    have hdom := (integrable_rexp_neg_mul_sq_norm (p := p)
      (by norm_num : (0 : ℝ) < 1 / 2)).const_mul (szekelyConstant p)
    have hmeas_norm : AEStronglyMeasurable
        (fun x : EuclideanSpace ℝ (Fin p) ↦ ∫ s, ‖M (s, x)‖) volume := by
      have hcongr : (fun x : EuclideanSpace ℝ (Fin p) ↦ ∫ s, ‖M (s, x)‖) =
          fun x ↦ Real.exp (-1 * ‖x‖ ^ 2) * (szekelyConstant p * ‖x‖) := funext fun x ↦ by
        simp_rw [show ∀ s, ‖M (s, x)‖ = M (s, x) from fun s ↦ Real.norm_of_nonneg (hM_nn s x)]
        simp only [M, integral_const_mul, integral_one_sub_cos_inner_div_norm_pow hp x]
      rw [hcongr]
      fun_prop
    refine hdom.mono' hmeas_norm (Filter.Eventually.of_forall fun x ↦ ?_)
    have hval : (∫ s, ‖M (s, x)‖) = Real.exp (-1 * ‖x‖ ^ 2) * (szekelyConstant p * ‖x‖) := by
      simp_rw [show ∀ s, ‖M (s, x)‖ = M (s, x) from fun s ↦ Real.norm_of_nonneg (hM_nn s x)]
      simp only [M, integral_const_mul, integral_one_sub_cos_inner_div_norm_pow hp x]
    rw [hval, Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
      (mul_nonneg (szekelyConstant_pos hp).le (norm_nonneg x)))]
    have hx_le : ‖x‖ ≤ Real.exp (‖x‖ ^ 2 / 2) := by
      have hquad : ‖x‖ ≤ ‖x‖ ^ 2 / 2 + 1 := by nlinarith [sq_nonneg (‖x‖ - 1)]
      exact hquad.trans (Real.add_one_le_exp (‖x‖ ^ 2 / 2))
    have hexp_le : Real.exp (-1 * ‖x‖ ^ 2) * ‖x‖ ≤ Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
      calc
        Real.exp (-1 * ‖x‖ ^ 2) * ‖x‖
            ≤ Real.exp (-1 * ‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2 / 2) :=
              mul_le_mul_of_nonneg_left hx_le (Real.exp_pos _).le
        _ = Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) := by
              rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp (-1 * ‖x‖ ^ 2) * (szekelyConstant p * ‖x‖)
          = szekelyConstant p * (Real.exp (-1 * ‖x‖ ^ 2) * ‖x‖) := by ring
      _ ≤ szekelyConstant p * Real.exp (-(1 / 2 : ℝ) * ‖x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hexp_le (szekelyConstant_pos hp).le
  have hs_int := hM_int.integral_prod_left.const_mul ((Real.pi ^ ((p : ℝ) / 2))⁻¹)
  refine hs_int.congr (Filter.Eventually.of_forall fun s ↦ ?_)
  have hslice : (∫ x, M (s, x)) =
      Real.pi ^ ((p : ℝ) / 2) * ((1 - Real.exp (-‖s‖ ^ 2 / 4)) / ‖s‖ ^ (p + 1)) := by
    have hrew : (fun x : EuclideanSpace ℝ (Fin p) ↦ M (s, x)) =
        fun x ↦ (Real.exp (-1 * ‖x‖ ^ 2) * (1 - Real.cos ⟪x, s⟫_ℝ)) / ‖s‖ ^ (p + 1) :=
      funext fun x ↦ by simp only [M, real_inner_comm s x, mul_div_assoc]
    rw [hrew, integral_div, (integrable_and_integral_gaussian_one_sub_cos one_pos s).2]
    have h1 : Real.pi / 1 = Real.pi := div_one _
    have h4 : 4 * (1 : ℝ) = 4 := mul_one 4
    rw [h1, h4, mul_div_assoc]
  dsimp only
  rw [hslice, ← mul_assoc, inv_mul_cancel₀ (Real.rpow_pos_of_pos Real.pi_pos _).ne', one_mul]

/-- **Capped radial singular-kernel constant (`cappedRadialConstant`).** The finite radial integral
$\int_{\mathbb{R}^p} \min(4, \|s\|^2) / \|s\|^{p+1}\,\mathrm{d}s$ governing first-moment bounds on
characteristic-function deficits. -/
noncomputable def cappedRadialConstant (p : ℕ) : ℝ :=
  ∫ s : EuclideanSpace ℝ (Fin p), min (4 : ℝ) (‖s‖ ^ 2) / ‖s‖ ^ (p + 1)

theorem cappedRadialConstant_def (p : ℕ) :
    cappedRadialConstant p =
      ∫ s : EuclideanSpace ℝ (Fin p), min (4 : ℝ) (‖s‖ ^ 2) / ‖s‖ ^ (p + 1) := by
  rfl

/-- Nonnegativity of `cappedRadialConstant p`. -/
theorem cappedRadialConstant_nonneg (p : ℕ) : 0 ≤ cappedRadialConstant p := by
  rw [cappedRadialConstant_def]
  exact integral_nonneg fun _ ↦
    div_nonneg (le_min (by norm_num) (sq_nonneg _)) (pow_nonneg (norm_nonneg _) _)

private lemma integrable_min_four_norm_sq_div_norm_pow_unit {p : ℕ} (hp : 1 ≤ p) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦ min (4 : ℝ) (‖s‖ ^ 2) / ‖s‖ ^ (p + 1))
      volume := by
  have hdom := (integrable_one_sub_exp_sq_div_norm_pow_unit hp).const_mul 8
  have hmeas : Measurable (fun s : EuclideanSpace ℝ (Fin p) ↦
      min (4 : ℝ) (‖s‖ ^ 2) / ‖s‖ ^ (p + 1)) :=
    (measurable_const.min (continuous_norm.measurable.pow_const 2)).div
      (continuous_norm.measurable.pow_const (p + 1))
  refine hdom.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun s ↦ ?_)
  have hnn : 0 ≤ min (4 : ℝ) (‖s‖ ^ 2) / ‖s‖ ^ (p + 1) :=
    div_nonneg (le_min (by norm_num) (sq_nonneg _)) (pow_nonneg (norm_nonneg _) _)
  rw [Real.norm_of_nonneg hnn, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (min_four_le_eight_one_sub_exp (sq_nonneg ‖s‖))
    (pow_nonneg (norm_nonneg _) _)

private lemma integrable_and_integral_min_four_mul_sq_div_norm_pow_aux {p : ℕ} (hp : 1 ≤ p)
    {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦
        min (4 : ℝ) (‖s‖ ^ 2 * a ^ 2) / ‖s‖ ^ (p + 1)) volume ∧
      (∫ s : EuclideanSpace ℝ (Fin p), min (4 : ℝ) (‖s‖ ^ 2 * a ^ 2) / ‖s‖ ^ (p + 1)) =
        cappedRadialConstant p * a := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · simp
  let f : EuclideanSpace ℝ (Fin p) → ℝ := fun u ↦ min (4 : ℝ) (‖u‖ ^ 2) / ‖u‖ ^ (p + 1)
  have hf_int : Integrable f volume := integrable_min_four_norm_sq_div_norm_pow_unit hp
  have hcomp_int : Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦ f (a • s)) volume :=
    (integrable_comp_smul_iff volume f ha_pos.ne').mpr hf_int
  have hscale : ∀ s : EuclideanSpace ℝ (Fin p),
      min (4 : ℝ) (‖s‖ ^ 2 * a ^ 2) / ‖s‖ ^ (p + 1) = a ^ (p + 1) * f (a • s) := fun s ↦ by
    have hnorm : ‖a • s‖ = a * ‖s‖ := by rw [norm_smul, Real.norm_of_nonneg ha_pos.le]
    dsimp only [f]
    rw [hnorm, mul_pow, mul_pow, mul_comm (a ^ 2)]
    field_simp [ha_pos.ne']
  refine ⟨(hcomp_int.const_mul (a ^ (p + 1))).congr
      (Filter.Eventually.of_forall fun s ↦ (hscale s).symm), ?_⟩
  rw [integral_congr_ae (Filter.Eventually.of_forall hscale), integral_const_mul,
    Measure.integral_comp_smul_of_nonneg volume f a (hR := ha_pos.le),
    finrank_euclideanSpace_fin, smul_eq_mul, ← mul_assoc]
  have hpow : a ^ (p + 1) * (a ^ p)⁻¹ = a := by rw [pow_succ]; field_simp [ha_pos.ne']
  rw [hpow, cappedRadialConstant_def, mul_comm]

/-- **Integrability of the scaled capped radial singular kernel.** For `1 ≤ p` and `0 ≤ a`,
`s ↦ min 4 (‖s‖^2 * a^2) / ‖s‖^(p+1)` is Lebesgue integrable on `ℝ^p`. -/
theorem integrable_min_four_mul_sq_div_norm_pow {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    Integrable (fun s : EuclideanSpace ℝ (Fin p) ↦
      min (4 : ℝ) (‖s‖ ^ 2 * a ^ 2) / ‖s‖ ^ (p + 1)) volume :=
  (integrable_and_integral_min_four_mul_sq_div_norm_pow_aux hp ha).1

/-- **Homogeneous linear scaling of the capped radial singular kernel.** For `1 ≤ p` and `0 ≤ a`,
`∫ s, min 4 (‖s‖^2 * a^2) / ‖s‖^(p+1) = cappedRadialConstant p * a`. -/
theorem integral_min_four_mul_sq_div_norm_pow {p : ℕ} (hp : 1 ≤ p) {a : ℝ} (ha : 0 ≤ a) :
    (∫ s : EuclideanSpace ℝ (Fin p), min (4 : ℝ) (‖s‖ ^ 2 * a ^ 2) / ‖s‖ ^ (p + 1)) =
      cappedRadialConstant p * a :=
  (integrable_and_integral_min_four_mul_sq_div_norm_pow_aux hp ha).2

end CappedRadialKernel

/-! ### Four-point product cosine singular kernel -/

section FourPointCosineKernel

private lemma integral_add_sub_add {α G : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup G] [NormedSpace ℝ G] {f₁ f₂ f₃ f₄ : α → G}
    (h₁ : Integrable f₁ μ) (h₂ : Integrable f₂ μ)
    (h₃ : Integrable f₃ μ) (h₄ : Integrable f₄ μ) :
    (∫ x, (f₁ x + f₂ x) - (f₃ x + f₄ x) ∂μ) =
      ((∫ x, f₁ x ∂μ) + (∫ x, f₂ x ∂μ)) - ((∫ x, f₃ x ∂μ) + (∫ x, f₄ x ∂μ)) := by
  have h12 := integral_add h₁ h₂
  have h34 := integral_add h₃ h₄
  have h := integral_sub (h₁.add h₂) (h₃.add h₄)
  dsimp only [Pi.add_apply] at h12 h34 h
  rw [h, h12, h34]

private lemma norm_exp_I_mul_sub_one_le_min {θ : ℝ} :
    ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖ ≤ min 2 |θ| := by
  refine le_min ?_ ?_
  · calc
      ‖Complex.exp (Complex.I * (θ : ℂ)) - 1‖
          ≤ ‖Complex.exp (Complex.I * (θ : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by rw [Complex.norm_exp_I_mul_ofReal, norm_one]; norm_num
  · simpa [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := θ)

private lemma norm_exp_I_mul_sub_exp_le_min {a b : ℝ} :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ min 2 |a - b| := by
  have hfac : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [hfac, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  exact norm_exp_I_mul_sub_one_le_min

/-- **Székely four-point exponential-difference factor.** For frequency `t ∈ ℝ^p` and four vectors
`x₀, x₁, x₂, x₃ ∈ ℝ^p`, the product `(e^{i⟪t, x₀⟫} - e^{i⟪t, x₁⟫})(e^{i⟪-t, x₂⟫} - e^{i⟪-t, x₃⟫})`
whose real part decomposes into pairwise cosine differences. -/
noncomputable def szekelyFourPointFactor {p : ℕ}
    (t x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) : ℂ :=
  (Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) - Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ))) *
    (Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) - Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ)))

theorem szekelyFourPointFactor_def {p : ℕ}
    (t x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    szekelyFourPointFactor t x₀ x₁ x₂ x₃ =
      (Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) - Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ))) *
        (Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ))) := by
  rfl

/-- `szekelyFourPointFactor` vanishes at zero frequency `t = 0`. -/
@[simp, grind =]
theorem szekelyFourPointFactor_zero {p : ℕ}
    (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    szekelyFourPointFactor 0 x₀ x₁ x₂ x₃ = 0 := by
  rw [szekelyFourPointFactor_def]
  simp

/-- Uniform bound `‖szekelyFourPointFactor t x₀ x₁ x₂ x₃‖ ≤ 4`. -/
theorem norm_szekelyFourPointFactor_le_four {p : ℕ}
    (t x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    ‖szekelyFourPointFactor t x₀ x₁ x₂ x₃‖ ≤ 4 := by
  rw [szekelyFourPointFactor_def, norm_mul]
  have h1 := norm_exp_I_mul_sub_exp_le_min (a := ⟪t, x₀⟫_ℝ) (b := ⟪t, x₁⟫_ℝ) |>.trans
    (min_le_left _ _)
  have h2 := norm_exp_I_mul_sub_exp_le_min (a := ⟪-t, x₂⟫_ℝ) (b := ⟪-t, x₃⟫_ℝ) |>.trans
    (min_le_left _ _)
  nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) -
    Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ))),
    norm_nonneg (Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ)))]

private lemma szekelyFourPointFactor_re {p : ℕ} (t x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    (szekelyFourPointFactor t x₀ x₁ x₂ x₃).re =
      ((1 - Real.cos ⟪t, x₀ - x₃⟫_ℝ) + (1 - Real.cos ⟪t, x₁ - x₂⟫_ℝ)) -
        ((1 - Real.cos ⟪t, x₀ - x₂⟫_ℝ) + (1 - Real.cos ⟪t, x₁ - x₃⟫_ℝ)) := by
  have hexp : ∀ x y : EuclideanSpace ℝ (Fin p),
      (Complex.exp (Complex.I * (⟪t, x⟫_ℝ : ℂ)) *
        Complex.exp (Complex.I * (⟪-t, y⟫_ℝ : ℂ))).re = Real.cos ⟪t, x - y⟫_ℝ := fun x y ↦ by
    rw [← Complex.exp_add]
    have harg : Complex.I * (⟪t, x⟫_ℝ : ℂ) + Complex.I * (⟪-t, y⟫_ℝ : ℂ) =
        (⟪t, x - y⟫_ℝ : ℂ) * Complex.I := by
      rw [inner_neg_left, inner_sub_right]; push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  have hmul : szekelyFourPointFactor t x₀ x₁ x₂ x₃ =
      Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) +
      Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ)) * Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ)) := by
    rw [szekelyFourPointFactor_def]; ring
  rw [hmul, Complex.add_re, Complex.sub_re, Complex.sub_re, hexp, hexp, hexp, hexp]
  ring

private lemma integral_odd_euclideanSpace_eq_zero {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hodd : ∀ t, f (-t) = -f t) :
    (∫ t : EuclideanSpace ℝ (Fin p), f t) = 0 := by
  let eneg : EuclideanSpace ℝ (Fin p) ≃ᵐ EuclideanSpace ℝ (Fin p) :=
    (LinearIsometryEquiv.neg ℝ).toHomeomorph.toMeasurableEquiv
  have heq : (∫ t : EuclideanSpace ℝ (Fin p), f (-t)) = ∫ t, f t :=
    (LinearIsometryEquiv.neg ℝ).measurePreserving.integral_comp eneg.measurableEmbedding f
  have hneg : (∫ t : EuclideanSpace ℝ (Fin p), f (-t)) = -∫ t, f t := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hodd), integral_neg]
  linarith

private lemma integral_szekelyFourPointFactor_re {p : ℕ} (hp : 1 ≤ p)
    (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    (∫ t : EuclideanSpace ℝ (Fin p), (szekelyFourPointFactor t x₀ x₁ x₂ x₃).re / ‖t‖ ^ (p + 1)) =
      szekelyConstant p * (‖x₀ - x₃‖ + ‖x₁ - x₂‖ - ‖x₀ - x₂‖ - ‖x₁ - x₃‖) := by
  have hrew : ∀ t : EuclideanSpace ℝ (Fin p),
      (szekelyFourPointFactor t x₀ x₁ x₂ x₃).re / ‖t‖ ^ (p + 1) =
        ((1 - Real.cos ⟪t, x₀ - x₃⟫_ℝ) / ‖t‖ ^ (p + 1) +
          (1 - Real.cos ⟪t, x₁ - x₂⟫_ℝ) / ‖t‖ ^ (p + 1)) -
        ((1 - Real.cos ⟪t, x₀ - x₂⟫_ℝ) / ‖t‖ ^ (p + 1) +
          (1 - Real.cos ⟪t, x₁ - x₃⟫_ℝ) / ‖t‖ ^ (p + 1)) := fun t ↦ by
    rw [szekelyFourPointFactor_re]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hrew),
    integral_add_sub_add
      (integrable_one_sub_cos_inner_div_norm_pow hp (x₀ - x₃))
      (integrable_one_sub_cos_inner_div_norm_pow hp (x₁ - x₂))
      (integrable_one_sub_cos_inner_div_norm_pow hp (x₀ - x₂))
      (integrable_one_sub_cos_inner_div_norm_pow hp (x₁ - x₃)),
    integral_one_sub_cos_inner_div_norm_pow hp (x₀ - x₃),
    integral_one_sub_cos_inner_div_norm_pow hp (x₁ - x₂),
    integral_one_sub_cos_inner_div_norm_pow hp (x₀ - x₂),
    integral_one_sub_cos_inner_div_norm_pow hp (x₁ - x₃)]
  ring

private lemma integral_szekelyFourPointFactor_im_eq_zero {p : ℕ}
    (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    (∫ t : EuclideanSpace ℝ (Fin p),
      (szekelyFourPointFactor t x₀ x₁ x₂ x₃).im / ‖t‖ ^ (p + 1)) = 0 := by
  refine integral_odd_euclideanSpace_eq_zero fun t ↦ ?_
  have hexp_conj : ∀ (s x : EuclideanSpace ℝ (Fin p)),
      starRingEnd ℂ (Complex.exp (Complex.I * (⟪s, x⟫_ℝ : ℂ))) =
        Complex.exp (Complex.I * (⟪-s, x⟫_ℝ : ℂ)) := fun _ _ ↦ by
    rw [← Complex.exp_conj]; congr 1; simp [inner_neg_left]
  have hneg : szekelyFourPointFactor (-t) x₀ x₁ x₂ x₃ =
      starRingEnd ℂ (szekelyFourPointFactor t x₀ x₁ x₂ x₃) := by
    rw [szekelyFourPointFactor_def, szekelyFourPointFactor_def]
    simp only [map_mul, map_sub, hexp_conj, neg_neg]
  rw [hneg, Complex.conj_im, norm_neg, neg_div]

private lemma norm_exp_I_inner_sub_sq_le_min {p : ℕ}
    (t x y : EuclideanSpace ℝ (Fin p)) :
    ‖Complex.exp (Complex.I * (⟪t, x⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ))‖ ^ 2 ≤
      min (4 : ℝ) (‖t‖ ^ 2 * ‖x - y‖ ^ 2) := by
  have hle : ‖Complex.exp (Complex.I * (⟪t, x⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ))‖ ≤ min 2 (‖t‖ * ‖x - y‖) :=
    norm_exp_I_mul_sub_exp_le_min.trans (by
      rw [← inner_sub_right]; exact min_le_min_left 2 (abs_real_inner_le_norm t (x - y)))
  refine le_min ?_ ?_
  · have hle2 := hle.trans (min_le_left _ _)
    nlinarith [norm_nonneg (Complex.exp (Complex.I * (⟪t, x⟫_ℝ : ℂ)) -
      Complex.exp (Complex.I * (⟪t, y⟫_ℝ : ℂ)))]
  · linarith [pow_le_pow_left₀ (norm_nonneg _) (hle.trans (min_le_right _ _)) 2,
      mul_pow ‖t‖ ‖x - y‖ 2]

private lemma integrable_norm_szekelyFourPointFactor_div {p : ℕ} (hp : 1 ≤ p)
    (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
        ‖szekelyFourPointFactor t x₀ x₁ x₂ x₃‖ / ‖t‖ ^ (p + 1)) volume ∧
      (∫ t : EuclideanSpace ℝ (Fin p),
        ‖szekelyFourPointFactor t x₀ x₁ x₂ x₃‖ / ‖t‖ ^ (p + 1)) ≤
        cappedRadialConstant p * (‖x₀ - x₁‖ + ‖x₂ - x₃‖) / 2 := by
  have h1 := integrable_min_four_mul_sq_div_norm_pow hp (norm_nonneg (x₀ - x₁))
  have h2 := integrable_min_four_mul_sq_div_norm_pow hp (norm_nonneg (x₂ - x₃))
  have hdom_int : Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
      (min (4 : ℝ) (‖t‖ ^ 2 * ‖x₀ - x₁‖ ^ 2) / ‖t‖ ^ (p + 1) +
        min (4 : ℝ) (‖t‖ ^ 2 * ‖x₂ - x₃‖ ^ 2) / ‖t‖ ^ (p + 1)) / 2) volume :=
    (h1.add h2).div_const 2
  have hpt : ∀ t : EuclideanSpace ℝ (Fin p),
      ‖szekelyFourPointFactor t x₀ x₁ x₂ x₃‖ / ‖t‖ ^ (p + 1) ≤
        (min (4 : ℝ) (‖t‖ ^ 2 * ‖x₀ - x₁‖ ^ 2) / ‖t‖ ^ (p + 1) +
          min (4 : ℝ) (‖t‖ ^ 2 * ‖x₂ - x₃‖ ^ 2) / ‖t‖ ^ (p + 1)) / 2 := fun t ↦ by
    have ha := norm_exp_I_inner_sub_sq_le_min t x₀ x₁
    have hb : ‖Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) -
        Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ))‖ ^ 2 ≤
        min (4 : ℝ) (‖t‖ ^ 2 * ‖x₂ - x₃‖ ^ 2) := by
      simpa [norm_neg] using norm_exp_I_inner_sub_sq_le_min (-t) x₂ x₃
    have hamgm : ‖szekelyFourPointFactor t x₀ x₁ x₂ x₃‖ ≤
        (min (4 : ℝ) (‖t‖ ^ 2 * ‖x₀ - x₁‖ ^ 2) +
          min (4 : ℝ) (‖t‖ ^ 2 * ‖x₂ - x₃‖ ^ 2)) / 2 := by
      rw [szekelyFourPointFactor_def, norm_mul]
      nlinarith [sq_nonneg (‖Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) -
        Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ))‖ -
        ‖Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ))‖)]
    have hrew : (min (4 : ℝ) (‖t‖ ^ 2 * ‖x₀ - x₁‖ ^ 2) / ‖t‖ ^ (p + 1) +
        min (4 : ℝ) (‖t‖ ^ 2 * ‖x₂ - x₃‖ ^ 2) / ‖t‖ ^ (p + 1)) / 2 =
        ((min (4 : ℝ) (‖t‖ ^ 2 * ‖x₀ - x₁‖ ^ 2) +
          min (4 : ℝ) (‖t‖ ^ 2 * ‖x₂ - x₃‖ ^ 2)) / 2) / ‖t‖ ^ (p + 1) := by ring
    rw [hrew]
    exact div_le_div_of_nonneg_right hamgm (pow_nonneg (norm_nonneg _) _)
  have hmeas_fac : Measurable (fun t : EuclideanSpace ℝ (Fin p) ↦
      szekelyFourPointFactor t x₀ x₁ x₂ x₃) := by
    have hfun : (fun t : EuclideanSpace ℝ (Fin p) ↦ szekelyFourPointFactor t x₀ x₁ x₂ x₃) =
        fun t ↦ (Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ))) *
          (Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ))) :=
      funext fun t ↦ szekelyFourPointFactor_def t x₀ x₁ x₂ x₃
    rw [hfun]; fun_prop
  have hmeas : Measurable (fun t : EuclideanSpace ℝ (Fin p) ↦
      ‖szekelyFourPointFactor t x₀ x₁ x₂ x₃‖ / ‖t‖ ^ (p + 1)) :=
    hmeas_fac.norm.div (continuous_norm.measurable.pow_const (p + 1))
  have hint_lhs := hdom_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ by
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))]
    exact hpt t)
  refine ⟨hint_lhs, (integral_mono hint_lhs hdom_int hpt).trans_eq ?_⟩
  rw [integral_div, integral_add (f := fun t : EuclideanSpace ℝ (Fin p) ↦
      min (4 : ℝ) (‖t‖ ^ 2 * ‖x₀ - x₁‖ ^ 2) / ‖t‖ ^ (p + 1))
      (g := fun t : EuclideanSpace ℝ (Fin p) ↦
        min (4 : ℝ) (‖t‖ ^ 2 * ‖x₂ - x₃‖ ^ 2) / ‖t‖ ^ (p + 1)) h1 h2,
    integral_min_four_mul_sq_div_norm_pow hp (norm_nonneg (x₀ - x₁)),
    integral_min_four_mul_sq_div_norm_pow hp (norm_nonneg (x₂ - x₃))]
  ring

private lemma integrable_proj_szekelyFourPointFactor_div {p : ℕ} (hp : 1 ≤ p)
    {L : ℂ → ℝ} (hL_meas : Measurable L) (hL_le : ∀ z : ℂ, |L z| ≤ ‖z‖)
    (x₀ x₁ x₂ x₃ : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
      L (szekelyFourPointFactor t x₀ x₁ x₂ x₃) / ‖t‖ ^ (p + 1)) volume := by
  have hmeas_fac : Measurable (fun t : EuclideanSpace ℝ (Fin p) ↦
      szekelyFourPointFactor t x₀ x₁ x₂ x₃) := by
    have hfun : (fun t : EuclideanSpace ℝ (Fin p) ↦ szekelyFourPointFactor t x₀ x₁ x₂ x₃) =
        fun t ↦ (Complex.exp (Complex.I * (⟪t, x₀⟫_ℝ : ℂ)) -
          Complex.exp (Complex.I * (⟪t, x₁⟫_ℝ : ℂ))) *
          (Complex.exp (Complex.I * (⟪-t, x₂⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪-t, x₃⟫_ℝ : ℂ))) :=
      funext fun t ↦ szekelyFourPointFactor_def t x₀ x₁ x₂ x₃
    rw [hfun]; fun_prop
  have hm : Measurable (fun t : EuclideanSpace ℝ (Fin p) ↦
      L (szekelyFourPointFactor t x₀ x₁ x₂ x₃) / ‖t‖ ^ (p + 1)) :=
    (hL_meas.comp hmeas_fac).div (continuous_norm.measurable.pow_const (p + 1))
  refine (integrable_norm_szekelyFourPointFactor_div hp x₀ x₁ x₂ x₃).1.mono' hm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ ?_)
  rw [norm_div, Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
  exact div_le_div_of_nonneg_right (hL_le _) (pow_nonneg (norm_nonneg _) _)

/-- **Four-point product singular kernel (`szekelyFourPointKernel`).** For frequencies
`(t, s) ∈ ℝ^p × ℝ^q` and a four-tuple `f : Fin 4 → ℝ^p × ℝ^q`, the real-valued singular kernel
`Re(szekelyFourPointFactor t x₀ x₁ x₂ x₃ * szekelyFourPointFactor s y₀ y₁ y₂ y₃) /`
`(‖t‖^(p+1) * ‖s‖^(q+1))`. -/
noncomputable def szekelyFourPointKernel {p q : ℕ}
    (tsf : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) : ℝ :=
  (szekelyFourPointFactor tsf.1.1 (tsf.2 0).1 (tsf.2 1).1 (tsf.2 2).1 (tsf.2 3).1 *
    szekelyFourPointFactor tsf.1.2 (tsf.2 0).2 (tsf.2 1).2 (tsf.2 2).2 (tsf.2 3).2).re /
    (‖tsf.1.1‖ ^ (p + 1) * ‖tsf.1.2‖ ^ (q + 1))

theorem szekelyFourPointKernel_def {p q : ℕ}
    (tsf : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))) :
    szekelyFourPointKernel tsf =
      (szekelyFourPointFactor tsf.1.1 (tsf.2 0).1 (tsf.2 1).1 (tsf.2 2).1 (tsf.2 3).1 *
        szekelyFourPointFactor tsf.1.2 (tsf.2 0).2 (tsf.2 1).2 (tsf.2 2).2 (tsf.2 3).2).re /
        (‖tsf.1.1‖ ^ (p + 1) * ‖tsf.1.2‖ ^ (q + 1)) := by
  rfl

/-- Joint measurability of `szekelyFourPointKernel`. -/
theorem measurable_szekelyFourPointKernel {p q : ℕ} :
    Measurable (@szekelyFourPointKernel p q) := by
  have hfac_meas : ∀ {r : ℕ}
      (v : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →
        EuclideanSpace ℝ (Fin r))
      (c₀ c₁ c₂ c₃ : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
        (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) →
        EuclideanSpace ℝ (Fin r)),
      Measurable v → Measurable c₀ → Measurable c₁ → Measurable c₂ → Measurable c₃ →
      Measurable (fun tsf ↦ szekelyFourPointFactor (v tsf) (c₀ tsf) (c₁ tsf) (c₂ tsf) (c₃ tsf)) :=
    fun v c₀ c₁ c₂ c₃ hv h0 h1 h2 h3 ↦ by
      have hfun : (fun tsf ↦ szekelyFourPointFactor (v tsf) (c₀ tsf) (c₁ tsf) (c₂ tsf) (c₃ tsf)) =
          fun tsf ↦ (Complex.exp (Complex.I * (⟪v tsf, c₀ tsf⟫_ℝ : ℂ)) -
            Complex.exp (Complex.I * (⟪v tsf, c₁ tsf⟫_ℝ : ℂ))) *
            (Complex.exp (Complex.I * (⟪-v tsf, c₂ tsf⟫_ℝ : ℂ)) -
              Complex.exp (Complex.I * (⟪-v tsf, c₃ tsf⟫_ℝ : ℂ))) :=
        funext fun tsf ↦ szekelyFourPointFactor_def (v tsf) (c₀ tsf) (c₁ tsf) (c₂ tsf) (c₃ tsf)
      rw [hfun]; fun_prop
  have hm1 := hfac_meas (fun tsf ↦ tsf.1.1) (fun tsf ↦ (tsf.2 0).1) (fun tsf ↦ (tsf.2 1).1)
    (fun tsf ↦ (tsf.2 2).1) (fun tsf ↦ (tsf.2 3).1)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hm2 := hfac_meas (fun tsf ↦ tsf.1.2) (fun tsf ↦ (tsf.2 0).2) (fun tsf ↦ (tsf.2 1).2)
    (fun tsf ↦ (tsf.2 2).2) (fun tsf ↦ (tsf.2 3).2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hnum := (Complex.continuous_re.measurable.comp (hm1.mul hm2))
  have hden : Measurable (fun tsf : (EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ×
      (Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) ↦
      ‖tsf.1.1‖ ^ (p + 1) * ‖tsf.1.2‖ ^ (q + 1)) := by fun_prop
  exact hnum.div hden

private lemma norm_szekelyFourPointKernel_le {p q : ℕ}
    (ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q))
    (f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    ‖szekelyFourPointKernel (ts, f)‖ ≤
      (‖szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1‖ / ‖ts.1‖ ^ (p + 1)) *
        (‖szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2‖ / ‖ts.2‖ ^ (q + 1)) := by
  rw [szekelyFourPointKernel_def, norm_div,
    Real.norm_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg _) _)
      (pow_nonneg (norm_nonneg _) _)),
    div_mul_div_comm]
  exact div_le_div_of_nonneg_right
    ((Complex.abs_re_le_norm _).trans_eq (norm_mul _ _))
    (mul_nonneg (pow_nonneg (norm_nonneg _) _) (pow_nonneg (norm_nonneg _) _))

/-- **Integrability of each Euclidean frequency slice of `szekelyFourPointKernel`.** -/
theorem integrable_szekelyFourPointKernel_slice {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    Integrable (fun ts ↦ szekelyFourPointKernel (ts, f)) volume := by
  have hX_s := (integrable_norm_szekelyFourPointFactor_div hp (f 0).1 (f 1).1 (f 2).1 (f 3).1).1
  have hY_s := (integrable_norm_szekelyFourPointFactor_div hq (f 0).2 (f 1).2 (f 2).2 (f 3).2).1
  have hm : AEStronglyMeasurable (fun ts ↦ szekelyFourPointKernel (ts, f)) volume :=
    (measurable_szekelyFourPointKernel.comp
      (measurable_id.prodMk (measurable_const (a := f)))).aestronglyMeasurable
  exact (hX_s.mul_prod hY_s).mono' hm
    (Filter.Eventually.of_forall fun ts ↦ norm_szekelyFourPointKernel_le ts f)

/-- **$L^1$ bound on each Euclidean frequency slice of `szekelyFourPointKernel`.** -/
theorem integral_norm_szekelyFourPointKernel_le {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    (∫ ts, ‖szekelyFourPointKernel (ts, f)‖) ≤
      (cappedRadialConstant p * (‖(f 0).1 - (f 1).1‖ + ‖(f 2).1 - (f 3).1‖) / 2) *
        (cappedRadialConstant q * (‖(f 0).2 - (f 1).2‖ + ‖(f 2).2 - (f 3).2‖) / 2) := by
  obtain ⟨hX_s, hX_bd⟩ :=
    integrable_norm_szekelyFourPointFactor_div hp (f 0).1 (f 1).1 (f 2).1 (f 3).1
  obtain ⟨hY_s, hY_bd⟩ :=
    integrable_norm_szekelyFourPointFactor_div hq (f 0).2 (f 1).2 (f 2).2 (f 3).2
  have hmono : (∫ ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        ‖szekelyFourPointKernel (ts, f)‖) ≤
      ∫ ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
        (‖szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1‖ / ‖ts.1‖ ^ (p + 1)) *
          (‖szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2‖ / ‖ts.2‖ ^ (q + 1)) :=
    integral_mono (integrable_szekelyFourPointKernel_slice hp hq f).norm (hX_s.mul_prod hY_s)
      (fun ts ↦ norm_szekelyFourPointKernel_le ts f)
  have hprod_eq := integral_prod_mul
    (fun t : EuclideanSpace ℝ (Fin p) ↦
      ‖szekelyFourPointFactor t (f 0).1 (f 1).1 (f 2).1 (f 3).1‖ / ‖t‖ ^ (p + 1))
    (fun s : EuclideanSpace ℝ (Fin q) ↦
      ‖szekelyFourPointFactor s (f 0).2 (f 1).2 (f 2).2 (f 3).2‖ / ‖s‖ ^ (q + 1))
    (μ := volume) (ν := volume)
  refine (hmono.trans_eq hprod_eq).trans (mul_le_mul hX_bd hY_bd ?_ ?_)
  · exact integral_nonneg fun _ ↦ div_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
  · exact div_nonneg (mul_nonneg (cappedRadialConstant_nonneg p)
      (add_nonneg (norm_nonneg _) (norm_nonneg _))) (by norm_num)

/-- **Exact Euclidean slice evaluation of `szekelyFourPointKernel`.** -/
theorem integral_szekelyFourPointKernel_slice {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (f : Fin 4 → EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q)) :
    (∫ ts, szekelyFourPointKernel (ts, f)) =
      szekelyConstant p * szekelyConstant q *
        ((‖(f 0).1 - (f 3).1‖ + ‖(f 1).1 - (f 2).1‖ -
          ‖(f 0).1 - (f 2).1‖ - ‖(f 1).1 - (f 3).1‖) *
         (‖(f 0).2 - (f 3).2‖ + ‖(f 1).2 - (f 2).2‖ -
          ‖(f 0).2 - (f 2).2‖ - ‖(f 1).2 - (f 3).2‖)) := by
  have hreX := integrable_proj_szekelyFourPointFactor_div hp Complex.continuous_re.measurable
    Complex.abs_re_le_norm (f 0).1 (f 1).1 (f 2).1 (f 3).1
  have himX := integrable_proj_szekelyFourPointFactor_div hp Complex.continuous_im.measurable
    Complex.abs_im_le_norm (f 0).1 (f 1).1 (f 2).1 (f 3).1
  have hreY := integrable_proj_szekelyFourPointFactor_div hq Complex.continuous_re.measurable
    Complex.abs_re_le_norm (f 0).2 (f 1).2 (f 2).2 (f 3).2
  have himY := integrable_proj_szekelyFourPointFactor_div hq Complex.continuous_im.measurable
    Complex.abs_im_le_norm (f 0).2 (f 1).2 (f 2).2 (f 3).2
  have hF_split : (fun ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q) ↦
        szekelyFourPointKernel (ts, f)) =
      fun ts ↦
        ((szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1).re / ‖ts.1‖ ^ (p + 1)) *
          ((szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2).re / ‖ts.2‖ ^ (q + 1)) -
        ((szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1).im / ‖ts.1‖ ^ (p + 1)) *
          ((szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2).im / ‖ts.2‖ ^ (q + 1)) :=
    funext fun ts ↦ by rw [szekelyFourPointKernel_def, Complex.mul_re]; ring
  have hprod_re := integral_prod_mul
    (fun t : EuclideanSpace ℝ (Fin p) ↦
      (szekelyFourPointFactor t (f 0).1 (f 1).1 (f 2).1 (f 3).1).re / ‖t‖ ^ (p + 1))
    (fun s : EuclideanSpace ℝ (Fin q) ↦
      (szekelyFourPointFactor s (f 0).2 (f 1).2 (f 2).2 (f 3).2).re / ‖s‖ ^ (q + 1))
    (μ := volume) (ν := volume)
  have hprod_im := integral_prod_mul
    (fun t : EuclideanSpace ℝ (Fin p) ↦
      (szekelyFourPointFactor t (f 0).1 (f 1).1 (f 2).1 (f 3).1).im / ‖t‖ ^ (p + 1))
    (fun s : EuclideanSpace ℝ (Fin q) ↦
      (szekelyFourPointFactor s (f 0).2 (f 1).2 (f 2).2 (f 3).2).im / ‖s‖ ^ (q + 1))
    (μ := volume) (ν := volume)
  rw [hF_split]
  change (∫ ts : EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin q),
      ((szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1).re / ‖ts.1‖ ^ (p + 1)) *
        ((szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2).re / ‖ts.2‖ ^ (q + 1)) -
      ((szekelyFourPointFactor ts.1 (f 0).1 (f 1).1 (f 2).1 (f 3).1).im / ‖ts.1‖ ^ (p + 1)) *
        ((szekelyFourPointFactor ts.2 (f 0).2 (f 1).2 (f 2).2 (f 3).2).im / ‖ts.2‖ ^ (q + 1))
      ∂(volume.prod volume)) = _
  rw [integral_sub (hreX.mul_prod hreY) (himX.mul_prod himY), hprod_re, hprod_im,
    integral_szekelyFourPointFactor_re hp (f 0).1 (f 1).1 (f 2).1 (f 3).1,
    integral_szekelyFourPointFactor_re hq (f 0).2 (f 1).2 (f 2).2 (f 3).2,
    integral_szekelyFourPointFactor_im_eq_zero (f 0).1 (f 1).1 (f 2).1 (f 3).1]
  ring

end FourPointCosineKernel

end ProbabilityTheory
