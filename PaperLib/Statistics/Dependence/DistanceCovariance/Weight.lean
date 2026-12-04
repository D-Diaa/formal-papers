module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Singular Cosine-Weight Subordination Identity for Distance Covariance

This module defines the Székely–Rizzo–Bakirov singular weight function on
`EuclideanSpace ℝ (Fin p)` and proves the fundamental cosine-weight subordination identity
`∫ t, (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t = ‖x‖` for every `p ≥ 1` and every
`x : EuclideanSpace ℝ (Fin p)`, together with integrability and the one-dimensional specialization
via the linear isometry equivalence `ProbabilityTheory.realEquivEuclideanFinOne`.

## Main declarations

- `ProbabilityTheory.distCovWeightConst`: normalizing constant
  `c_p = π ^ ((p + 1) / 2) / Γ((p + 1) / 2)`.
- `ProbabilityTheory.distCovWeight`: singular weight `w_p(t) = (c_p * ‖t‖ ^ (p + 1))⁻¹`.
- `ProbabilityTheory.realEquivEuclideanFinOne`: canonical linear isometry equivalence
  `ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1)`.
- `ProbabilityTheory.integrable_one_sub_cos_mul_distCovWeight`: Bochner integrability of
  `t ↦ (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t` for `p ≥ 1`.
- `ProbabilityTheory.integral_one_sub_cos_mul_distCovWeight`: Székely–Rizzo–Bakirov cosine-weight
  identity `∫ t, (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t = ‖x‖` for `p ≥ 1`.
- `ProbabilityTheory.integrable_one_sub_cos_div_pi_sq`,
  `ProbabilityTheory.integral_one_sub_cos_div_pi_sq`: one-dimensional specialization on `ℝ`.
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace ProbabilityTheory

/-- The Székely–Rizzo–Bakirov singular weight normalizing constant
$c_p = \pi^{(p + 1) / 2} / \Gamma((p + 1) / 2)$ for dimension $p$. -/
@[expose] public def distCovWeightConst (p : ℕ) : ℝ :=
  Real.pi ^ (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2)

/-- Definitional unfolding of `ProbabilityTheory.distCovWeightConst`. -/
public lemma distCovWeightConst_def (p : ℕ) :
    distCovWeightConst p = Real.pi ^ (((p : ℝ) + 1) / 2) / Real.Gamma (((p : ℝ) + 1) / 2) :=
  rfl

/-- The weight constant `distCovWeightConst p` is strictly positive for every `p : ℕ`. -/
public theorem distCovWeightConst_pos (p : ℕ) : 0 < distCovWeightConst p := by
  rw [distCovWeightConst_def]
  have harg : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by positivity
  exact div_pos (Real.rpow_pos_of_pos Real.pi_pos _) (Real.Gamma_pos_of_pos harg)

/-- In dimension `1`, `distCovWeightConst 1 = Real.pi`. -/
@[simp, grind =]
public theorem distCovWeightConst_one : distCovWeightConst 1 = Real.pi := by
  rw [distCovWeightConst_def]
  norm_num [Real.Gamma_one]

/-- The Székely–Rizzo–Bakirov singular weight $w_p(t) = (c_p \|t\|^{p + 1})^{-1}$ on
`EuclideanSpace ℝ (Fin p)`, totalized to `0` at `t = 0`. -/
@[expose] public def distCovWeight (p : ℕ) (t : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (distCovWeightConst p * ‖t‖ ^ (p + 1))⁻¹

/-- Definitional unfolding of `ProbabilityTheory.distCovWeight`. -/
public lemma distCovWeight_def (p : ℕ) (t : EuclideanSpace ℝ (Fin p)) :
    distCovWeight p t = (distCovWeightConst p * ‖t‖ ^ (p + 1))⁻¹ :=
  rfl

/-- The singular weight vanishes at the origin by totalization of `0⁻¹`. -/
@[simp, grind =]
public theorem distCovWeight_zero (p : ℕ) : distCovWeight p 0 = 0 := by
  simp [distCovWeight_def]

/-- The singular weight is even: `distCovWeight p (-t) = distCovWeight p t`. -/
@[simp, grind =]
public theorem distCovWeight_neg (p : ℕ) (t : EuclideanSpace ℝ (Fin p)) :
    distCovWeight p (-t) = distCovWeight p t := by
  simp [distCovWeight_def]

/-- The singular weight is nonnegative everywhere. -/
public theorem distCovWeight_nonneg (p : ℕ) (t : EuclideanSpace ℝ (Fin p)) :
    0 ≤ distCovWeight p t := by
  rw [distCovWeight_def]
  have hc := (distCovWeightConst_pos p).le
  positivity

/-- The singular weight is strictly positive away from the origin. -/
public theorem distCovWeight_pos {p : ℕ} {t : EuclideanSpace ℝ (Fin p)} (ht : t ≠ 0) :
    0 < distCovWeight p t := by
  rw [distCovWeight_def]
  have hc := distCovWeightConst_pos p
  have hnorm : 0 < ‖t‖ := norm_pos_iff.mpr ht
  positivity

/-- The singular weight is Borel measurable on `EuclideanSpace ℝ (Fin p)`. -/
public theorem measurable_distCovWeight (p : ℕ) : Measurable (distCovWeight p) := by
  unfold distCovWeight
  fun_prop

/-- Canonical linear isometry equivalence identifying `ℝ` with `EuclideanSpace ℝ (Fin 1)`. -/
@[expose] public def realEquivEuclideanFinOne : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := WithLp.toLp 2 (fun _ : Fin 1 ↦ x)
  invFun v := v 0
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp
  left_inv _ := rfl
  right_inv v := by
    ext i
    rw [Fin.eq_zero i]
  norm_map' x := by
    change ‖WithLp.toLp 2 (fun _ : Fin 1 ↦ x)‖ = ‖x‖
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

/-- Pointwise evaluation of `realEquivEuclideanFinOne`. -/
@[simp, grind =]
public lemma realEquivEuclideanFinOne_apply (x : ℝ) (i : Fin 1) :
    realEquivEuclideanFinOne x i = x :=
  rfl

/-- Pointwise evaluation of `realEquivEuclideanFinOne.symm`. -/
@[simp, grind =]
public lemma realEquivEuclideanFinOne_symm_apply (v : EuclideanSpace ℝ (Fin 1)) :
    realEquivEuclideanFinOne.symm v = v 0 :=
  rfl

/-- Inner product transport under `realEquivEuclideanFinOne`. -/
@[grind =]
public lemma inner_realEquivEuclideanFinOne (x y : ℝ) :
    ⟪realEquivEuclideanFinOne x, realEquivEuclideanFinOne y⟫_ℝ = x * y := by
  simp [mul_comm]

/-- Singular weight formula in dimension `1` under `realEquivEuclideanFinOne`. -/
@[simp, grind =]
public lemma distCovWeight_one_realEquivEuclideanFinOne (t : ℝ) :
    distCovWeight 1 (realEquivEuclideanFinOne t) = (Real.pi * t ^ 2)⁻¹ := by
  rw [distCovWeight_def, distCovWeightConst_one, LinearIsometryEquiv.norm_map,
    Real.norm_eq_abs, sq_abs]

/-- For `p ≥ 1`, Lebesgue measure on `EuclideanSpace ℝ (Fin p)` gives measure zero to `{0}`. -/
public theorem volume_singleton_zero_euclideanSpace {p : ℕ} (hp : 1 ≤ p) :
    (volume : Measure (EuclideanSpace ℝ (Fin p))) {0} = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) :=
    ⟨⟨WithLp.toLp 2 (fun _ : Fin p ↦ (1 : ℝ)), 0, fun h ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v ⟨0, by omega⟩) h
      simp at h0⟩⟩
  exact measure_singleton (0 : EuclideanSpace ℝ (Fin p))

private lemma integrableOn_rpow_mul_exp_neg_mul_Ioi {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    IntegrableOn (fun u : ℝ ↦ u ^ (α - 1) * Real.exp (-a * u)) (Set.Ioi 0) := by
  have hgam : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) * x ^ (α - 1)) (Set.Ioi 0) :=
    Real.GammaIntegral_convergent hα
  have hcomp : IntegrableOn (fun u : ℝ ↦ Real.exp (-(a * u)) * (a * u) ^ (α - 1)) (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ Real.exp (-x) * x ^ (α - 1)) 0 ha).mpr (by simpa using hgam)
    simpa [mul_zero] using h
  refine IntegrableOn.congr_fun (hcomp.const_mul (a ^ (1 - α))) (fun u hu ↦ ?_) measurableSet_Ioi
  have hu' : 0 < u := hu
  rw [Real.mul_rpow ha.le hu'.le]
  have hpow : a ^ (1 - α) * a ^ (α - 1) = 1 := by
    rw [← Real.rpow_add ha]
    norm_num
  calc
    a ^ (1 - α) * (Real.exp (-(a * u)) * (a ^ (α - 1) * u ^ (α - 1)))
        = (a ^ (1 - α) * a ^ (α - 1)) * (u ^ (α - 1) * Real.exp (-a * u)) := by
          rw [neg_mul]; ring
    _ = u ^ (α - 1) * Real.exp (-a * u) := by rw [hpow, one_mul]

private lemma integral_rpow_mul_exp_neg_mul_Ioi {a α : ℝ} (ha : 0 < a) (hα : 0 < α) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-a * u) = Real.Gamma α * a ^ (-α) := by
  have hcomp := integral_comp_mul_left_Ioi (fun x : ℝ ↦ Real.exp (-x) * x ^ (α - 1)) 0 ha
  rw [mul_zero, ← Real.Gamma_eq_integral hα, smul_eq_mul] at hcomp
  have hfactor : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(a * u)) * (a * u) ^ (α - 1) =
      a ^ (α - 1) * ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-a * u) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    rw [Real.mul_rpow ha.le (le_of_lt hu), neg_mul]
    ring
  rw [hfactor] at hcomp
  have hpow_ne : a ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos ha _).ne'
  have hdiv : ∫ u in Set.Ioi (0 : ℝ), u ^ (α - 1) * Real.exp (-a * u) =
      (a⁻¹ * Real.Gamma α) / a ^ (α - 1) :=
    eq_div_of_mul_eq hpow_ne (by linarith)
  rw [hdiv]
  have hcomb : a⁻¹ / a ^ (α - 1) = a ^ (-α) := by
    rw [← Real.rpow_neg_one a, ← Real.rpow_sub ha]
    congr 1
    ring
  calc
    a⁻¹ * Real.Gamma α / a ^ (α - 1) = Real.Gamma α * (a⁻¹ / a ^ (α - 1)) := by ring
    _ = Real.Gamma α * a ^ (-α) := by rw [hcomb]

private lemma distCovWeight_eq_subordination {p : ℕ} {t : EuclideanSpace ℝ (Fin p)} (ht : t ≠ 0) :
    distCovWeight p t =
      Real.pi ^ (-(((p : ℝ) + 1) / 2)) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2) := by
  have hnorm_pos : 0 < ‖t‖ := norm_pos_iff.mpr ht
  have ha : 0 < ‖t‖ ^ 2 := sq_pos_of_pos hnorm_pos
  have hα : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by positivity
  have hsub : ((p : ℝ) + 1) / 2 - 1 = ((p : ℝ) - 1) / 2 := by ring
  have hint := integral_rpow_mul_exp_neg_mul_Ioi ha hα
  rw [hsub] at hint
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (((p : ℝ) - 1) / 2) * Real.exp (-‖t‖ ^ 2 * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    congr 2; ring
  rw [hcongr, hint, distCovWeight_def, distCovWeightConst_def]
  have hpow : (‖t‖ ^ 2) ^ (-(((p : ℝ) + 1) / 2)) = (‖t‖ ^ (p + 1))⁻¹ := by
    rw [← Real.rpow_natCast ‖t‖ 2, ← Real.rpow_mul hnorm_pos.le]
    have hexp : (2 : ℕ) * -(((p : ℝ) + 1) / 2) = -((p + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg hnorm_pos.le, Real.rpow_natCast]
  rw [hpow, Real.rpow_neg Real.pi_pos.le]
  have hpi_ne : Real.pi ^ (((p : ℝ) + 1) / 2) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hgam_ne : Real.Gamma (((p : ℝ) + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hα).ne'
  have ht_ne : ‖t‖ ^ (p + 1) ≠ 0 := pow_ne_zero _ hnorm_pos.ne'
  field_simp

private lemma integrable_exp_neg_mul_sq_norm (p : ℕ) {u : ℝ} (hu : 0 < u) :
    Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦ Real.exp (-u * ‖t‖ ^ 2)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin p) (b := (u : ℂ)) (by simpa using hu) 0 0
  refine hc.norm.congr (ae_of_all _ fun t ↦ ?_)
  simp only [zero_mul, add_zero, Complex.norm_exp, neg_mul, Complex.neg_re]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]

private lemma integrable_one_sub_cos_mul_exp_neg_mul_sq_norm (p : ℕ) {u : ℝ} (hu : 0 < u)
    (x : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
      (1 - Real.cos ⟪t, x⟫_ℝ) * Real.exp (-u * ‖t‖ ^ 2)) := by
  refine ((integrable_exp_neg_mul_sq_norm p hu).const_mul 2).mono' (by fun_prop)
    (ae_of_all _ fun t ↦ ?_)
  have h1 : 0 ≤ 1 - Real.cos ⟪t, x⟫_ℝ := sub_nonneg.mpr (Real.cos_le_one _)
  have h2 : 1 - Real.cos ⟪t, x⟫_ℝ ≤ 2 := by linarith [Real.neg_one_le_cos ⟪t, x⟫_ℝ]
  rw [Real.norm_of_nonneg (mul_nonneg h1 (Real.exp_pos _).le)]
  exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le

private lemma integral_one_sub_cos_mul_exp_neg_mul_sq_norm (p : ℕ) {u : ℝ} (hu : 0 < u)
    (x : EuclideanSpace ℝ (Fin p)) :
    ∫ t : EuclideanSpace ℝ (Fin p), (1 - Real.cos ⟪t, x⟫_ℝ) * Real.exp (-u * ‖t‖ ^ 2) =
      (Real.pi / u) ^ ((p : ℝ) / 2) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u))) := by
  have hb : (0 : ℝ) < ((u : ℂ)).re := by simpa using hu
  have hc_int := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin p) (b := (u : ℂ)) hb Complex.I x
  have hc_val := GaussianFourier.integral_cexp_neg_mul_sq_norm_add_of_euclideanSpace
    (ι := Fin p) (b := (u : ℂ)) hb Complex.I x
  have hre : ∫ t : EuclideanSpace ℝ (Fin p),
      (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪x, t⟫_ℝ : ℂ))).re =
      ((Real.pi / (u : ℂ)) ^ ((Fintype.card (Fin p) : ℂ) / 2) *
        Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (u : ℂ)))).re := by
    rw [← hc_val]
    exact Complex.reCLM.integral_comp_comm hc_int
  have hcos_eq : ∫ t : EuclideanSpace ℝ (Fin p),
      Real.cos ⟪t, x⟫_ℝ * Real.exp (-u * ‖t‖ ^ 2) =
      (Real.pi / u) ^ ((p : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)) := by
    have hlhs : ∀ t : EuclideanSpace ℝ (Fin p),
        (Complex.exp (-(u : ℂ) * (‖t‖ : ℂ) ^ 2 + Complex.I * (⟪x, t⟫_ℝ : ℂ))).re =
        Real.cos ⟪t, x⟫_ℝ * Real.exp (-u * ‖t‖ ^ 2) := by
      intro t
      rw [Complex.exp_add, ← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_mul,
        ← Complex.ofReal_exp, mul_comm Complex.I, Complex.exp_mul_I, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
        ← Complex.ofReal_cos, Complex.ofReal_re, ← Complex.ofReal_sin, Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, real_inner_comm]
      ring
    have hrhs : ((Real.pi / (u : ℂ)) ^ ((Fintype.card (Fin p) : ℂ) / 2) *
        Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (u : ℂ)))).re =
        (Real.pi / u) ^ ((p : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / (4 * u)) := by
      have h1 : (Real.pi / (u : ℂ)) ^ ((Fintype.card (Fin p) : ℂ) / 2) =
          (((Real.pi / u) ^ ((p : ℝ) / 2) : ℝ) : ℂ) := by
        rw [Fintype.card_fin, Complex.ofReal_cpow (div_nonneg Real.pi_pos.le hu.le),
          Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      have h2 : Complex.exp (Complex.I ^ 2 * (‖x‖ : ℂ) ^ 2 / (4 * (u : ℂ))) =
          ((Real.exp (-‖x‖ ^ 2 / (4 * u)) : ℝ) : ℂ) := by
        rw [Complex.I_sq, neg_one_mul, ← Complex.ofReal_pow, ← Complex.ofReal_neg,
          ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div, Complex.ofReal_exp]
      rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
    simpa only [hlhs, hrhs] using hre
  have hbase_int := integrable_exp_neg_mul_sq_norm p hu
  have hcos_int : Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
      Real.cos ⟪t, x⟫_ℝ * Real.exp (-u * ‖t‖ ^ 2)) := by
    refine hbase_int.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hbase_val : ∫ t : EuclideanSpace ℝ (Fin p), Real.exp (-u * ‖t‖ ^ 2) =
      (Real.pi / u) ^ ((p : ℝ) / 2) := by
    simpa [finrank_euclideanSpace_fin] using
      GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin p)) hu
  have hsplit : (fun t : EuclideanSpace ℝ (Fin p) ↦
      (1 - Real.cos ⟪t, x⟫_ℝ) * Real.exp (-u * ‖t‖ ^ 2)) =
      fun t ↦ Real.exp (-u * ‖t‖ ^ 2) - Real.cos ⟪t, x⟫_ℝ * Real.exp (-u * ‖t‖ ^ 2) := by
    ext t; ring
  rw [hsplit, integral_sub hbase_int hcos_int, hbase_val, hcos_eq]
  ring

private lemma lintegral_one_sub_exp_mul_rpow_neg_three_halves :
    ∫⁻ v in Set.Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-v)) * v ^ (-3 / 2 : ℝ)) =
      ENNReal.ofReal (2 * √Real.pi) := by
  have hexp_rep : ∀ v : ℝ, 0 < v →
      ENNReal.ofReal (1 - Real.exp (-v)) =
        ∫⁻ s in Set.Ioi (0 : ℝ),
          (Set.Iio v).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) s := by
    intro v hv
    have hset : ∫⁻ s in Set.Ioi (0 : ℝ),
        (Set.Iio v).indicator (fun s ↦ ENNReal.ofReal (Real.exp (-s))) s =
        ∫⁻ s in Set.Ioo (0 : ℝ) v, ENNReal.ofReal (Real.exp (-s)) := by
      rw [lintegral_indicator measurableSet_Iio, Measure.restrict_restrict measurableSet_Iio,
        Set.Iio_inter_Ioi]
    rw [hset]
    have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-s)) (Set.Ioo 0 v) :=
      (integrableOn_exp_neg_Ioi 0).mono_set Set.Ioo_subset_Ioi_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun s ↦ (Real.exp_pos _).le),
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hv.le]
    congr 1
    have hprim : ∀ x ∈ Set.uIcc 0 v,
        HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (Real.exp (-x)) x := fun x _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -Real.exp (-s)) (-(Real.exp (-x) * -1)) x :=
        ((hasDerivAt_neg x).exp).neg
      simpa using h1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hprim
      (Continuous.intervalIntegrable (by fun_prop) 0 v)]
    simp
    ring
  have hrewrite : ∫⁻ v in Set.Ioi (0 : ℝ),
      ENNReal.ofReal ((1 - Real.exp (-v)) * v ^ (-3 / 2 : ℝ)) =
      ∫⁻ v in Set.Ioi (0 : ℝ), ∫⁻ s in Set.Ioi (0 : ℝ),
        (if s < v then ENNReal.ofReal (Real.exp (-s) * v ^ (-3 / 2 : ℝ)) else 0) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun v hv ↦ ?_
    have hv' : 0 < v := hv
    have h1 : 0 ≤ 1 - Real.exp (-v) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [ENNReal.ofReal_mul h1, hexp_rep v hv', ← lintegral_mul_const]
    · refine lintegral_congr fun s ↦ ?_
      by_cases hsv : s < v
      · simp [hsv, ENNReal.ofReal_mul (Real.exp_pos _).le]
      · simp [hsv]
    · exact Measurable.indicator (by fun_prop) measurableSet_Iio
  rw [hrewrite, lintegral_lintegral_swap]
  · have hinner : ∀ s : ℝ, 0 < s →
        ∫⁻ v in Set.Ioi (0 : ℝ),
          (if s < v then ENNReal.ofReal (Real.exp (-s) * v ^ (-3 / 2 : ℝ)) else 0) =
        ENNReal.ofReal (2 * (Real.exp (-s) * s ^ (1 / 2 - 1 : ℝ))) := by
      intro s hs
      have hite : (fun v : ℝ ↦
          if s < v then ENNReal.ofReal (Real.exp (-s) * v ^ (-3 / 2 : ℝ)) else 0) =
          (Set.Ioi s).indicator (fun v ↦ ENNReal.ofReal (Real.exp (-s) * v ^ (-3 / 2 : ℝ))) := by
        ext v; by_cases hsv : s < v <;> simp [hsv]
      rw [hite, lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
        Set.Ioi_inter_Ioi, max_eq_left hs.le]
      have hint : IntegrableOn (fun v : ℝ ↦ Real.exp (-s) * v ^ (-3 / 2 : ℝ)) (Set.Ioi s) :=
        (integrableOn_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hs).const_mul _
      rw [← ofReal_integral_eq_lintegral_ofReal hint]
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-3 / 2 : ℝ) < -1) hs]
        congr 1
        have hexp : (-3 / 2 : ℝ) + 1 = 1 / 2 - 1 := by norm_num
        rw [hexp]; ring
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
        exact mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg (hs.trans hv).le _)
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
    have hgam_int : IntegrableOn (fun s : ℝ ↦ 2 * (Real.exp (-s) * s ^ (1 / 2 - 1 : ℝ)))
        (Set.Ioi 0) :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2
    rw [← ofReal_integral_eq_lintegral_ofReal hgam_int]
    · rw [integral_const_mul, ← Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2),
        Real.Gamma_one_half_eq]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      exact mul_nonneg (by norm_num) (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg hs.le _))
  · refine Measurable.aemeasurable ?_
    have hset : MeasurableSet {p : ℝ × ℝ | p.2 < p.1} :=
      (isOpen_lt continuous_snd continuous_fst).measurableSet
    exact Measurable.ite hset (by fun_prop) measurable_const

private lemma lintegral_u_inv_sqrt_one_sub_exp_div {c : ℝ} (hc : 0 < c) :
    ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-c / u))) =
      ENNReal.ofReal (2 * √Real.pi * √c) := by
  have hint_v : IntegrableOn (fun v : ℝ ↦ (1 - Real.exp (-v)) * v ^ (-3 / 2 : ℝ)) (Set.Ioi 0) := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · rw [lintegral_one_sub_exp_mul_rpow_neg_three_halves]
      exact ENNReal.ofReal_lt_top
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hv])))
        (Real.rpow_nonneg (le_of_lt hv) _)
  have hval_v : ∫ v in Set.Ioi (0 : ℝ), (1 - Real.exp (-v)) * v ^ (-3 / 2 : ℝ) = 2 * √Real.pi := by
    have hnn : ∀ᵐ v ∂(volume.restrict (Set.Ioi (0 : ℝ))),
        0 ≤ (1 - Real.exp (-v)) * v ^ (-3 / 2 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
      exact mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [mem_Ioi.mp hv])))
        (Real.rpow_nonneg (le_of_lt hv) _)
    have h := ofReal_integral_eq_lintegral_ofReal hint_v hnn
    rw [lintegral_one_sub_exp_mul_rpow_neg_three_halves] at h
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hnn) (by positivity)).mp h
  let g : ℝ → ℝ := fun y ↦ (1 - Real.exp (-y)) * y ^ (-3 / 2 : ℝ)
  have hcongr_rpow : ∀ x : ℝ, 0 < x →
      (|(-1 : ℝ)| * x ^ ((-1 : ℝ) - 1)) • g (x ^ (-1 : ℝ)) =
      x ^ (-1 / 2 : ℝ) * (1 - Real.exp (-x⁻¹)) := by
    intro x hx
    simp only [g, smul_eq_mul, abs_neg, abs_one, one_mul, Real.rpow_neg_one]
    have hpow : x ^ (-1 - 1 : ℝ) * (x⁻¹) ^ (-3 / 2 : ℝ) = x ^ (-1 / 2 : ℝ) := by
      rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, ← Real.rpow_add hx]
      congr 1; norm_num
    calc
      x ^ (-1 - 1 : ℝ) * ((1 - Real.exp (-x⁻¹)) * (x⁻¹) ^ (-3 / 2 : ℝ))
          = (x ^ (-1 - 1 : ℝ) * (x⁻¹) ^ (-3 / 2 : ℝ)) * (1 - Real.exp (-x⁻¹)) := by ring
      _ = x ^ (-1 / 2 : ℝ) * (1 - Real.exp (-x⁻¹)) := by rw [hpow]
  have hrpow_int : IntegrableOn (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ) * (1 - Real.exp (-x⁻¹)))
      (Set.Ioi 0) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_comp_rpow_iff g (p := -1) (by norm_num)).mpr hint_v)
      (fun x hx ↦ hcongr_rpow x hx) measurableSet_Ioi
  have hrpow_val : ∫ x in Set.Ioi (0 : ℝ), x ^ (-1 / 2 : ℝ) * (1 - Real.exp (-x⁻¹)) =
      2 * √Real.pi := by
    have h := integral_comp_rpow_Ioi g (p := -1) (by norm_num)
    rw [hval_v] at h
    rw [← h]
    exact setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ (hcongr_rpow x hx).symm
  have hscale_int : IntegrableOn (fun u : ℝ ↦ u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-c / u)))
      (Set.Ioi 0) := by
    have h := (integrableOn_Ioi_comp_mul_left_iff
      (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ) * (1 - Real.exp (-x⁻¹))) 0 (inv_pos.mpr hc)).mpr
      (by simpa [mul_zero] using hrpow_int)
    refine IntegrableOn.congr_fun (h.const_mul (c ^ (-1 / 2 : ℝ))) (fun u hu ↦ ?_) measurableSet_Ioi
    have hu' : 0 < u := hu
    rw [Real.mul_rpow (inv_pos.mpr hc).le hu'.le, Real.inv_rpow hc.le, ← mul_assoc,
      ← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul]
    congr 3
    field_simp
  have hscale_val : ∫ u in Set.Ioi (0 : ℝ), u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-c / u)) =
      2 * √Real.pi * √c := by
    have h := integral_comp_mul_left_Ioi
      (fun x : ℝ ↦ x ^ (-1 / 2 : ℝ) * (1 - Real.exp (-x⁻¹))) 0 (inv_pos.mpr hc)
    rw [mul_zero, hrpow_val, inv_inv, smul_eq_mul] at h
    have hfactor : ∫ u in Set.Ioi (0 : ℝ),
        (c⁻¹ * u) ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(c⁻¹ * u)⁻¹)) =
        (c ^ (-1 / 2 : ℝ))⁻¹ *
          ∫ u in Set.Ioi (0 : ℝ), u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-c / u)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [Real.mul_rpow (inv_pos.mpr hc).le (le_of_lt hu), Real.inv_rpow hc.le, mul_assoc]
      congr 3
      field_simp
    rw [hfactor] at h
    have hres : ∫ u in Set.Ioi (0 : ℝ), u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-c / u)) =
        c ^ (-1 / 2 : ℝ) * (c * (2 * √Real.pi)) := by
      have hmul := congrArg (fun z ↦ c ^ (-1 / 2 : ℝ) * z) h
      rwa [← mul_assoc, mul_inv_cancel₀ (Real.rpow_pos_of_pos hc _).ne', one_mul] at hmul
    rw [hres]
    have hcpow : c ^ (-1 / 2 : ℝ) * c = √c := by
      rw [Real.sqrt_eq_rpow]
      conv_lhs => rhs; rw [← Real.rpow_one c]
      rw [← Real.rpow_add hc]
      congr 1; norm_num
    calc
      c ^ (-1 / 2 : ℝ) * (c * (2 * √Real.pi)) = 2 * √Real.pi * (c ^ (-1 / 2 : ℝ) * c) := by ring
      _ = 2 * √Real.pi * √c := by rw [hcpow]
  rw [← ofReal_integral_eq_lintegral_ofReal hscale_int, hscale_val]
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  have hu' : 0 < u := hu
  exact mul_nonneg (Real.rpow_nonneg hu'.le _)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) hu'.le)))

private lemma lintegral_one_sub_cos_mul_distCovWeight {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    ∫⁻ t : EuclideanSpace ℝ (Fin p),
      ENNReal.ofReal ((1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t) =
      ENNReal.ofReal ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hpi_nonneg : 0 ≤ Real.pi ^ (-(((p : ℝ) + 1) / 2)) :=
      Real.rpow_nonneg Real.pi_pos.le _
    have hstep1 : ∫⁻ t : EuclideanSpace ℝ (Fin p),
        ENNReal.ofReal ((1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t) =
        ENNReal.ofReal (Real.pi ^ (-(((p : ℝ) + 1) / 2))) *
          ∫⁻ t : EuclideanSpace ℝ (Fin p), ∫⁻ u in Set.Ioi (0 : ℝ),
            ENNReal.ofReal ((1 - Real.cos ⟪t, x⟫_ℝ) *
              (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2))) := by
      rw [← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr_ae ?_
      have hne0 : ∀ᵐ t : EuclideanSpace ℝ (Fin p), t ≠ 0 := by
        rw [ae_iff]
        convert volume_singleton_zero_euclideanSpace hp using 2
        ext t; simp
      filter_upwards [hne0] with t ht
      rw [distCovWeight_eq_subordination ht]
      have hcos_nn : 0 ≤ 1 - Real.cos ⟪t, x⟫_ℝ := sub_nonneg.mpr (Real.cos_le_one _)
      have ha : 0 < ‖t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr ht)
      have hα : (0 : ℝ) < ((p : ℝ) + 1) / 2 := by positivity
      have hint_u : IntegrableOn (fun u : ℝ ↦
          u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2)) (Set.Ioi 0) := by
        have h := integrableOn_rpow_mul_exp_neg_mul_Ioi ha hα
        rw [show ((p : ℝ) + 1) / 2 - 1 = ((p : ℝ) - 1) / 2 by ring] at h
        exact IntegrableOn.congr_fun h (fun u _ ↦ by congr 2; ring) measurableSet_Ioi
      have hint_u' : IntegrableOn (fun u : ℝ ↦
          (1 - Real.cos ⟪t, x⟫_ℝ) * (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2)))
          (Set.Ioi 0) := hint_u.const_mul _
      rw [← mul_assoc, mul_comm (1 - Real.cos ⟪t, x⟫_ℝ), mul_assoc,
        ENNReal.ofReal_mul hpi_nonneg, ← integral_const_mul,
        ofReal_integral_eq_lintegral_ofReal hint_u']
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg hcos_nn (mul_nonneg (Real.rpow_nonneg (le_of_lt hu) _) (Real.exp_pos _).le)
    rw [hstep1, lintegral_lintegral_swap (by fun_prop)]
    have hinner : ∀ u : ℝ, 0 < u →
        ∫⁻ t : EuclideanSpace ℝ (Fin p),
          ENNReal.ofReal ((1 - Real.cos ⟪t, x⟫_ℝ) *
            (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2))) =
        ENNReal.ofReal (u ^ (((p : ℝ) - 1) / 2) *
          ((Real.pi / u) ^ ((p : ℝ) / 2) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u))))) := by
      intro u hu
      have hint_t : Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
          (1 - Real.cos ⟪t, x⟫_ℝ) * (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2))) :=
        ((integrable_one_sub_cos_mul_exp_neg_mul_sq_norm p hu x).const_mul
          (u ^ (((p : ℝ) - 1) / 2))).congr (ae_of_all _ fun t ↦ by ring)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_t (ae_of_all _ fun t ↦
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _))
          (mul_nonneg (Real.rpow_nonneg hu.le _) (Real.exp_pos _).le))]
      congr 1
      calc
        ∫ t : EuclideanSpace ℝ (Fin p),
            (1 - Real.cos ⟪t, x⟫_ℝ) * (u ^ (((p : ℝ) - 1) / 2) * Real.exp (-u * ‖t‖ ^ 2))
            = ∫ t : EuclideanSpace ℝ (Fin p),
                u ^ (((p : ℝ) - 1) / 2) * ((1 - Real.cos ⟪t, x⟫_ℝ) * Real.exp (-u * ‖t‖ ^ 2)) := by
              congr 1; ext t; ring
        _ = u ^ (((p : ℝ) - 1) / 2) *
              ((Real.pi / u) ^ ((p : ℝ) / 2) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u)))) := by
              rw [integral_const_mul, integral_one_sub_cos_mul_exp_neg_mul_sq_norm p hu x]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← lintegral_const_mul _ (by fun_prop)]
    have hsimp : ∀ u : ℝ, 0 < u →
        ENNReal.ofReal (Real.pi ^ (-(((p : ℝ) + 1) / 2))) *
          ENNReal.ofReal (u ^ (((p : ℝ) - 1) / 2) *
            ((Real.pi / u) ^ ((p : ℝ) / 2) * (1 - Real.exp (-‖x‖ ^ 2 / (4 * u))))) =
        ENNReal.ofReal (Real.pi ^ (-1 / 2 : ℝ)) *
          ENNReal.ofReal (u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(‖x‖ ^ 2 / 4) / u))) := by
      intro u hu
      have h1 : 0 ≤ Real.pi ^ (-1 / 2 : ℝ) := Real.rpow_nonneg Real.pi_pos.le _
      rw [← ENNReal.ofReal_mul hpi_nonneg, ← ENNReal.ofReal_mul h1]
      congr 1
      rw [Real.div_rpow Real.pi_pos.le hu.le]
      have hpi : Real.pi ^ (-(((p : ℝ) + 1) / 2)) * Real.pi ^ ((p : ℝ) / 2) =
          Real.pi ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_add Real.pi_pos]; congr 1; ring
      have hu_pow : u ^ (((p : ℝ) - 1) / 2) / u ^ ((p : ℝ) / 2) = u ^ (-1 / 2 : ℝ) := by
        rw [← Real.rpow_sub hu]; congr 1; ring
      rw [show -‖x‖ ^ 2 / (4 * u) = -(‖x‖ ^ 2 / 4) / u by ring]
      calc
        Real.pi ^ (-(((p : ℝ) + 1) / 2)) *
            (u ^ (((p : ℝ) - 1) / 2) *
              (Real.pi ^ ((p : ℝ) / 2) / u ^ ((p : ℝ) / 2) *
                (1 - Real.exp (-(‖x‖ ^ 2 / 4) / u))))
            = (Real.pi ^ (-(((p : ℝ) + 1) / 2)) * Real.pi ^ ((p : ℝ) / 2)) *
                ((u ^ (((p : ℝ) - 1) / 2) / u ^ ((p : ℝ) / 2)) *
                  (1 - Real.exp (-(‖x‖ ^ 2 / 4) / u))) := by ring
        _ = Real.pi ^ (-1 / 2 : ℝ) *
              (u ^ (-1 / 2 : ℝ) * (1 - Real.exp (-(‖x‖ ^ 2 / 4) / u))) := by rw [hpi, hu_pow]
    rw [setLIntegral_congr_fun measurableSet_Ioi hsimp, lintegral_const_mul _ (by fun_prop),
      lintegral_u_inv_sqrt_one_sub_exp_div (by positivity : 0 < ‖x‖ ^ 2 / 4),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg Real.pi_pos.le _)]
    congr 1
    have hsqrt_c : √(‖x‖ ^ 2 / 4) = ‖x‖ / 2 := by
      rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq hx_pos.le,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi_cancel : Real.pi ^ (-1 / 2 : ℝ) * √Real.pi = 1 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
      norm_num
    rw [hsqrt_c]
    calc
      Real.pi ^ (-1 / 2 : ℝ) * (2 * √Real.pi * (‖x‖ / 2))
          = (Real.pi ^ (-1 / 2 : ℝ) * √Real.pi) * ‖x‖ := by ring
      _ = ‖x‖ := by rw [hpi_cancel, one_mul]

/-- Integrability of the cosine-weighted kernel `(1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t` on
`EuclideanSpace ℝ (Fin p)` for every `p ≥ 1` and every `x`. -/
public theorem integrable_one_sub_cos_mul_distCovWeight {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    Integrable (fun t : EuclideanSpace ℝ (Fin p) ↦
      (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t) := by
  have hm : Measurable (fun t : EuclideanSpace ℝ (Fin p) ↦
      (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t) :=
    (measurable_const.sub (Real.continuous_cos.measurable.comp
      (continuous_id.inner continuous_const).measurable)).mul (measurable_distCovWeight p)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun t ↦
    mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (distCovWeight_nonneg p t)),
    lintegral_one_sub_cos_mul_distCovWeight hp x]
  exact ENNReal.ofReal_lt_top

/-- **Székely–Rizzo–Bakirov cosine-weight identity**: for every `p ≥ 1` and every
`x : EuclideanSpace ℝ (Fin p)`,
`∫ t, (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t = ‖x‖`. -/
public theorem integral_one_sub_cos_mul_distCovWeight {p : ℕ} (hp : 1 ≤ p)
    (x : EuclideanSpace ℝ (Fin p)) :
    ∫ t : EuclideanSpace ℝ (Fin p), (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t = ‖x‖ := by
  have hnn : ∀ t : EuclideanSpace ℝ (Fin p), 0 ≤ (1 - Real.cos ⟪t, x⟫_ℝ) * distCovWeight p t :=
    fun t ↦ mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (distCovWeight_nonneg p t)
  have h := ofReal_integral_eq_lintegral_ofReal
    (integrable_one_sub_cos_mul_distCovWeight hp x) (ae_of_all _ hnn)
  rw [lintegral_one_sub_cos_mul_distCovWeight hp x] at h
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) (norm_nonneg x)).mp h

/-- One-dimensional integrability of `(1 - Real.cos (t * x)) / (Real.pi * t ^ 2)` on `ℝ`. -/
public theorem integrable_one_sub_cos_div_pi_sq (x : ℝ) :
    Integrable (fun t : ℝ ↦ (1 - Real.cos (t * x)) / (Real.pi * t ^ 2)) := by
  have hmp : MeasurePreserving realEquivEuclideanFinOne volume volume :=
    realEquivEuclideanFinOne.measurePreserving
  have hint := (hmp.integrable_comp_emb
    realEquivEuclideanFinOne.toHomeomorph.measurableEmbedding).mpr
    (integrable_one_sub_cos_mul_distCovWeight (p := 1) le_rfl (realEquivEuclideanFinOne x))
  refine hint.congr (ae_of_all _ fun t ↦ ?_)
  simp [div_eq_mul_inv, mul_comm]

/-- One-dimensional cosine-weight identity: for every `x : ℝ`,
`∫ t : ℝ, (1 - Real.cos (t * x)) / (Real.pi * t ^ 2) = |x|`. -/
public theorem integral_one_sub_cos_div_pi_sq (x : ℝ) :
    ∫ t : ℝ, (1 - Real.cos (t * x)) / (Real.pi * t ^ 2) = |x| := by
  have hmp : MeasurePreserving realEquivEuclideanFinOne volume volume :=
    realEquivEuclideanFinOne.measurePreserving
  have hval := hmp.integral_comp realEquivEuclideanFinOne.toHomeomorph.measurableEmbedding
    (fun v : EuclideanSpace ℝ (Fin 1) ↦
      (1 - Real.cos ⟪v, realEquivEuclideanFinOne x⟫_ℝ) * distCovWeight 1 v)
  rw [integral_one_sub_cos_mul_distCovWeight (p := 1) le_rfl (realEquivEuclideanFinOne x),
    LinearIsometryEquiv.norm_map, Real.norm_eq_abs] at hval
  rw [← hval]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  simp [div_eq_mul_inv, mul_comm]

end ProbabilityTheory
