/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Electromagnetism.IsotropicTensor
public import PaperLib.Analysis.Matrix.ParameterSeparableGradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Group.Continuity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.OddSymmetric
import TauCeti.MeasureTheory.Integral.PolarCoord

/-!
# Three-Dimensional Lebesgue Half-Space Integrals of Isotropic Rank-2 Tensor Fields

This module proves exact three-dimensional Bochner/Lebesgue half-space integral formulas over
`Electromagnetism.halfSpacePos n = {x | 0 < ⟪x, n⟫_ℝ}` for any unit normal vector
$n \in \mathbb{R}^3$ and radial profile functions $a, b : \mathbb{R} \to \mathbb{R}$, together
with concrete exponential non-vacuity and anisotropy witnesses, under standard Lean axioms.

## Main declarations

* `Electromagnetism.integrableOn_halfSpacePos_isotropicRankTwoTensor`,
  `Electromagnetism.integral_halfSpacePos_isotropicRankTwoTensor`: half-space integrability and
  exact zeroth-moment evaluation
  $$\int_{\{x \mid \langle x, n \rangle > 0\}} F_{a, b}(x)\, dx
    = \frac{2 M_0(a) + M_0(b)}{6} I_3.$$
* `Electromagnetism.integrableOn_halfSpacePos_inner_mul_isotropicRankTwoTensor`,
  `Electromagnetism.integral_halfSpacePos_inner_mul_isotropicRankTwoTensor`: half-space
  integrability and exact first-moment evaluation
  $$\int_{\{x \mid \langle x, n \rangle > 0\}} \langle x, n \rangle F_{a, b}(x)\, dx
    = \frac{3 M_1(a) + M_1(b)}{16} P_\perp(n) + \frac{M_1(a) + M_1(b)}{8} P_\parallel(n).$$
* `Electromagnetism.integral_halfSpacePos_inner_mul_scalarRankTwoTensor`,
  `Electromagnetism.integral_halfSpacePos_inner_mul_smul_one`: scalar-isotropy reduction to
  $(M_1(a) / 4) I_3$ when $a = b$.
* `Electromagnetism.integral_halfSpacePos_isotropicRankTwoTensor_exp_neg_witness`,
  `Electromagnetism.integral_halfSpacePos_inner_mul_scalarRankTwoTensor_exp_neg_witness`,
  `Electromagnetism.integral_halfSpacePos_inner_mul_isotropicRankTwoTensor_anisotropy_witness`:
  concrete exponential non-vacuity and genuine anisotropy witnesses on
  `halfSpacePos (stdBasisVec 2)`.
-/

public section

noncomputable section

namespace Electromagnetism

open MeasureTheory Metric Set
open scoped ENNReal InnerProductSpace Matrix RealInnerProductSpace

/-- Elementwise `ContinuousENorm` aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
private def matrixElementwiseContinuousENorm
    {m n E : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup E] :
    ContinuousENorm (Matrix m n E) :=
  @ESeminormedAddMonoid.toContinuousENorm (Matrix m n E)
    (Matrix.seminormedAddCommGroup (m := m) (n := n) (α := E)).toUniformSpace.toTopologicalSpace
    (@SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
      (Matrix.seminormedAddCommGroup (m := m) (n := n) (α := E)).toSeminormedAddGroup)

/-- Elementwise `ESeminormedAddMonoid` aligned with `Matrix`'s default product topology. -/
@[instance_reducible]
private def matrixElementwiseESeminormedAddMonoid
    {m n E : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup E] :
    ESeminormedAddMonoid (Matrix m n E) :=
  @SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
    (Matrix.seminormedAddCommGroup (m := m) (n := n) (α := E)).toSeminormedAddGroup

namespace MatrixElementwiseENorm
attribute [scoped instance] matrixElementwiseESeminormedAddMonoid
end MatrixElementwiseENorm

section HalfSpaceIntegrals

@[instance_reducible]
private def matrixFrobeniusESeminormedAddMonoid
    {m n E : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup E] :
    ESeminormedAddMonoid (Matrix m n E) :=
  @SeminormedAddGroup.toESeminormedAddMonoid (Matrix m n E)
    (Matrix.frobeniusSeminormedAddCommGroup (m := m) (n := n) (α := E)).toSeminormedAddGroup

attribute [local instance] matrixFrobeniusESeminormedAddMonoid

open scoped Matrix.Norms.Frobenius

private def cylindricalEquiv : ℝ × ℂ ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
  (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ) Complex.measurableEquivPi).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm.trans
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)))

private lemma cylindricalEquiv_apply (z : ℝ) (w : ℂ) :
    cylindricalEquiv (z, w) = WithLp.toLp 2 ![w.re, w.im, z] := by ext i; fin_cases i <;> rfl

private lemma volume_preserving_cylindricalEquiv :
    MeasurePreserving cylindricalEquiv volume volume :=
  (PiLp.volume_preserving_toLp (Fin 3)).comp
    ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 ↦ ℝ) 2).symm) |>.comp
    ((MeasurePreserving.id volume).prod Complex.volume_preserving_equiv_pi)

private lemma integral_cos_mul_sin_pow (n : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ * Real.sin φ ^ n = 1 / ((n : ℝ) + 1) := by
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun φ ↦ Real.sin φ ^ (n + 1) / ((n : ℝ) + 1)) (Real.cos φ * Real.sin φ ^ n) φ :=
    fun φ _ ↦ by
      convert ((Real.hasDerivAt_sin φ).pow (n + 1)).div_const ((n : ℝ) + 1) using 1
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      rw [Nat.add_sub_cancel]; push_cast; field_simp
  have hi : IntervalIntegrable (fun φ ↦ Real.cos φ * Real.sin φ ^ n) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.mul (Real.continuous_sin.pow n)).intervalIntegrable 0 (Real.pi / 2)
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi
  exact h.trans (by simp)

private lemma integral_cos_cube_mul_sin_pow (n : ℕ) :
    ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ ^ 3 * Real.sin φ ^ n =
      2 / (((n : ℝ) + 1) * ((n : ℝ) + 3)) := by
  have hi1 : IntervalIntegrable (fun φ ↦ Real.cos φ * Real.sin φ ^ n) volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.mul (Real.continuous_sin.pow n)).intervalIntegrable 0 (Real.pi / 2)
  have hi2 : IntervalIntegrable (fun φ ↦ Real.cos φ * Real.sin φ ^ (n + 2))
      volume 0 (Real.pi / 2) :=
    (Real.continuous_cos.mul (Real.continuous_sin.pow (n + 2))).intervalIntegrable 0 (Real.pi / 2)
  rw [show (fun φ : ℝ ↦ Real.cos φ ^ 3 * Real.sin φ ^ n) =
      fun φ : ℝ ↦ Real.cos φ * Real.sin φ ^ n - Real.cos φ * Real.sin φ ^ (n + 2) from by
    ext φ; have hcs := Real.cos_sq_add_sin_sq φ
    calc Real.cos φ ^ 3 * Real.sin φ ^ n
        = Real.cos φ * (1 - Real.sin φ ^ 2) * Real.sin φ ^ n := by
            rw [show (1 : ℝ) - Real.sin φ ^ 2 = Real.cos φ ^ 2 by linarith]; ring
      _ = Real.cos φ * Real.sin φ ^ n - Real.cos φ * Real.sin φ ^ (n + 2) := by
            rw [pow_add]; ring,
    intervalIntegral.integral_sub hi1 hi2, integral_cos_mul_sin_pow n,
    integral_cos_mul_sin_pow (n + 2)]
  push_cast; have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n : ℝ) + 2 + 1 ≠ 0 := by positivity
  field_simp; ring

private lemma integral_cos_sq_neg_pi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.cos θ ^ 2 = Real.pi := by
  have hderiv : ∀ θ ∈ uIcc (-Real.pi) Real.pi,
      HasDerivAt (fun θ ↦ (θ + Real.sin θ * Real.cos θ) / 2) (Real.cos θ ^ 2) θ :=
    fun θ _ ↦ by
      refine (((hasDerivAt_id θ).add ((Real.hasDerivAt_sin θ).mul
        (Real.hasDerivAt_cos θ))).div_const 2).congr_deriv ?_
      rw [show Real.sin θ * -Real.sin θ = -(Real.sin θ ^ 2) by ring, ← sq]
      linarith [Real.cos_sq_add_sin_sq θ]
  have hi : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable (-Real.pi) Real.pi
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]; simp; ring

private lemma integral_sin_sq_neg_pi_pi :
    ∫ θ in (-Real.pi)..Real.pi, Real.sin θ ^ 2 = Real.pi := by
  have hi1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume (-Real.pi) Real.pi :=
    continuous_const.intervalIntegrable (-Real.pi) Real.pi
  have hi2 : IntervalIntegrable (fun θ ↦ Real.cos θ ^ 2) volume (-Real.pi) Real.pi :=
    (Real.continuous_cos.pow 2).intervalIntegrable (-Real.pi) Real.pi
  rw [show (fun θ : ℝ ↦ Real.sin θ ^ 2) = fun θ : ℝ ↦ (1 : ℝ) - Real.cos θ ^ 2 by
      ext θ; linarith [Real.cos_sq_add_sin_sq θ],
    intervalIntegral.integral_sub hi1 hi2, intervalIntegral.integral_const,
    integral_cos_sq_neg_pi_pi]
  simp only [smul_eq_mul, mul_one]; ring

private lemma integral_Ioi_pow_mul_exp_neg (n : ℕ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-r) = (n.factorial : ℝ) := by
  have h := integral_rpow_mul_exp_neg_rpow (p := 1) (q := (n : ℝ)) zero_lt_one
    (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [show (fun x : ℝ ↦ x ^ (n : ℝ) * Real.exp (-x ^ (1 : ℝ))) =
      fun x : ℝ ↦ x ^ n * Real.exp (-x) by ext x; simp [Real.rpow_natCast, Real.rpow_one]] at h
  rw [h]; simp [Real.Gamma_nat_eq_factorial]

private lemma integrableOn_Ioi_pow_mul_exp_neg (n : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * Real.exp (-r)) (Ioi 0) :=
  (integrableOn_rpow_mul_exp_neg_rpow (p := 1) (s := (n : ℝ))
    (by linarith [Nat.cast_nonneg (α := ℝ) n]) zero_lt_one).congr_fun
    (fun x _ ↦ by simp [Real.rpow_natCast, Real.rpow_one]) measurableSet_Ioi

private def extendSphere (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if hx : x = 0 then 0
  else h ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩

private lemma extendSphere_of_ne_zero (h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ 0) :
    ∃ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      extendSphere h x = h u ∧ ∀ k : Fin 3, (u : EuclideanSpace ℝ (Fin 3)) k = x k / ‖x‖ := by
  refine ⟨⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg x)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩, by simp [extendSphere, hx],
    fun k ↦ by simp [div_eq_inv_mul]⟩

private lemma integral_radial_mul_extendSphere {w : ℝ → ℝ}
    (hw : IntegrableOn (fun r : ℝ ↦ r ^ 2 * w r) (Ioi 0))
    {h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    {C : ℝ} (hh_bound : ∀ u, ‖h u‖ ≤ C) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ w ‖x‖ * extendSphere h x) volume ∧
      ∫ x : EuclideanSpace ℝ (Fin 3), w ‖x‖ * extendSphere h x =
        (∫ r in Ioi (0 : ℝ), r ^ 2 * w r) *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h u ∂volume.toSphere := by
  have hh_int := Integrable.of_bound hh_meas C (ae_of_all _ hh_bound)
  have hw_int : Integrable (fun r : Ioi (0 : ℝ) ↦ w r) (Measure.volumeIoiPow 2) := by
    rw [Measure.volumeIoiPow, integrable_withDensity_iff_integrable_smul' (by fun_prop) (by simp)]
    rw [integrableOn_iff_comap_subtypeVal (by measurability)] at hw
    exact hw.congr (.of_forall fun ⟨r, (hr : 0 < r)⟩ ↦ by
      simp [ENNReal.toReal_ofReal (sq_nonneg r), smul_eq_mul])
  have hprod_int := hh_int.mul_prod hw_int
  have hmp :=
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).measurePreserving_homeomorphUnitSphereProd
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1 = 2 := by simp
  rw [hfin] at hmp
  have hemb := (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3))).measurableEmbedding
  have hfun : (fun p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ) ↦
      h p.1 * w p.2) ∘ homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) =
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ w ‖x‖ * extendSphere h x) ∘ Subtype.val := by
    funext x; have hx0 : (x : EuclideanSpace ℝ (Fin 3)) ≠ 0 := x.2
    have hnorm : ((homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) x).2 : ℝ) =
        ‖(x : EuclideanSpace ℝ (Fin 3))‖ :=
      homeomorphUnitSphereProd_apply_snd_coe (EuclideanSpace ℝ (Fin 3)) x
    have hsph : (homeomorphUnitSphereProd (EuclideanSpace ℝ (Fin 3)) x).1 =
        ⟨‖(x : EuclideanSpace ℝ (Fin 3))‖⁻¹ • (x : EuclideanSpace ℝ (Fin 3)),
          mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
              inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx0)])⟩ :=
      Subtype.ext (homeomorphUnitSphereProd_apply_fst_coe (EuclideanSpace ℝ (Fin 3)) x)
    simp only [Function.comp_apply, extendSphere, hx0, ↓reduceDIte, hnorm, hsph, mul_comm]
  have hcomp_int := (hmp.integrable_comp_emb hemb).mpr hprod_int
  rw [hfun] at hcomp_int
  have huniv : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) =ᵐ[volume] univ := ae_eq_univ.mpr (by simp)
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ w ‖x‖ * extendSphere h x) volume := by
    rw [← integrableOn_univ, ← integrableOn_congr_set_ae huniv,
      integrableOn_iff_comap_subtypeVal (measurableSet_singleton _).compl]
    exact hcomp_int
  refine ⟨hint, ?_⟩
  calc ∫ x : EuclideanSpace ℝ (Fin 3), w ‖x‖ * extendSphere h x
      = ∫ x in ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), w ‖x‖ * extendSphere h x := by
          rw [← setIntegral_univ, setIntegral_congr_set huniv]
    _ = ∫ x : ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))),
          w ‖(x : EuclideanSpace ℝ (Fin 3))‖ * extendSphere h (x : EuclideanSpace ℝ (Fin 3))
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).comap Subtype.val) :=
          (integral_subtype_comap (measurableSet_singleton _).compl _).symm
    _ = ∫ p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioi (0 : ℝ), h p.1 * w p.2
          ∂((volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere.prod
            (Measure.volumeIoiPow 2)) := by
          rw [← hmp.integral_comp hemb]
          exact integral_congr_ae (ae_of_all _ fun x ↦ (congrFun hfun x).symm)
    _ = (∫ r in Ioi (0 : ℝ), r ^ 2 * w r) *
          ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h u ∂volume.toSphere := by
          rw [integral_prod_mul h (fun r : Ioi (0 : ℝ) ↦ w r),
            TauCeti.integral_volumeIoiPow 2 w, mul_comm]; simp [smul_eq_mul]

private lemma integrable_even_of_Ioi {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x : ℝ ↦ f |x|) volume := by
  have hneg : IntegrableOn (fun x : ℝ ↦ f (-x)) (Iio 0) := by
    rw [show Iio (0 : ℝ) = (Neg.neg : ℝ → ℝ) ⁻¹' Ioi 0 from by ext x; simp]
    exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding).mpr hf
  have huniv : (Iio (0 : ℝ) ∪ Ioi 0) =ᵐ[volume] univ := by
    rw [ae_eq_univ, show (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = {0} from by ext x; simp [le_antisymm_iff],
      measure_singleton]
  rw [← integrableOn_univ, ← integrableOn_congr_set_ae huniv, integrableOn_union]
  exact ⟨hneg.congr_fun (fun x (hx : x < 0) ↦ by simp [abs_of_neg hx]) measurableSet_Iio,
    hf.congr_fun (fun x (hx : 0 < x) ↦ by simp [abs_of_pos hx]) measurableSet_Ioi⟩

private lemma integrable_complex_norm_mul_exp_neg :
    Integrable (fun ζ : ℂ ↦ ‖ζ‖ * Real.exp (-‖ζ‖)) volume := by
  have h1 : Integrable (fun x : ℝ ↦ |x| * Real.exp (-|x| / 2)) volume := by
    refine integrable_even_of_Ioi (f := fun x : ℝ ↦ x * Real.exp (-x / 2)) ?_
    have h : IntegrableOn (fun x : ℝ ↦ (1 / 2 * x) * Real.exp (-(1 / 2 * x))) (Ioi 0) :=
      (integrableOn_Ioi_comp_mul_left_iff (fun y : ℝ ↦ y * Real.exp (-y)) 0
        (by norm_num : (0 : ℝ) < 1 / 2)).mpr (by simpa using integrableOn_Ioi_pow_mul_exp_neg 1)
    exact IntegrableOn.congr_fun (h.const_mul 2) (fun x _ ↦ by ring_nf) measurableSet_Ioi
  have h2 : Integrable (fun y : ℝ ↦ Real.exp (-|y| / 2)) volume :=
    integrable_even_of_Ioi (f := fun y : ℝ ↦ Real.exp (-y / 2)) (by
      simpa [div_eq_inv_mul, mul_comm] using
        integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0)
  have hmp := Complex.volume_preserving_equiv_real_prod
  have hcomp : Integrable (fun p : ℝ × ℝ ↦ ‖Complex.measurableEquivRealProd.symm p‖ *
      Real.exp (-‖Complex.measurableEquivRealProd.symm p‖)) volume := by
    refine ((h1.mul_prod h2).add (h2.mul_prod h1)).mono' (by fun_prop) (ae_of_all _ fun ⟨x, y⟩ ↦ ?_)
    have hn_eq : ‖Complex.measurableEquivRealProd.symm (x, y)‖ = √(x ^ 2 + y ^ 2) := by
      simp [Complex.norm_def, Complex.normSq_apply, sq]
    rw [hn_eq, Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)]
    have htri : √(x ^ 2 + y ^ 2) ≤ |x| + |y| := by
      calc √(x ^ 2 + y ^ 2)
          ≤ √((|x| + |y|) ^ 2) := Real.sqrt_le_sqrt
              (by rw [← sq_abs x, ← sq_abs y]; nlinarith [abs_nonneg x, abs_nonneg y])
        _ = |x| + |y| := Real.sqrt_sq (by positivity)
    have hlow : (|x| + |y|) / 2 ≤ √(x ^ 2 + y ^ 2) := by
      rw [div_le_iff₀ zero_lt_two]
      calc |x| + |y| = √((|x| + |y|) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ ≤ √((x ^ 2 + y ^ 2) * 2 ^ 2) := Real.sqrt_le_sqrt (by
            rw [← sq_abs x, ← sq_abs y]; nlinarith [sq_nonneg (|x| - |y|)])
        _ = √(x ^ 2 + y ^ 2) * 2 := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
    calc √(x ^ 2 + y ^ 2) * Real.exp (-√(x ^ 2 + y ^ 2))
        ≤ (|x| + |y|) * Real.exp (-(|x| + |y|) / 2) :=
            mul_le_mul htri (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity)
      _ = |x| * Real.exp (-|x| / 2) * Real.exp (-|y| / 2) +
            Real.exp (-|x| / 2) * (|y| * Real.exp (-|y| / 2)) := by
            rw [show -(|x| + |y|) / 2 = -|x| / 2 + -|y| / 2 by ring, Real.exp_add]; ring
  exact (hmp.symm.integrable_comp_emb
    Complex.measurableEquivRealProd.symm.measurableEmbedding).mp hcomp

private lemma integral_quadrant_polar_pow (p q : ℕ) :
    ∫ z in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ),
      ρ * Real.exp (-√(ρ ^ 2 + z ^ 2)) *
        (ρ / √(ρ ^ 2 + z ^ 2)) ^ p * (z / √(ρ ^ 2 + z ^ 2)) ^ q =
      2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ ^ (p + 1) * Real.sin φ ^ q := by
  let G : ℂ → ℝ := fun ζ ↦
    if 0 < ζ.re ∧ 0 < ζ.im then
      ζ.re * Real.exp (-‖ζ‖) * (ζ.re / ‖ζ‖) ^ p * (ζ.im / ‖ζ‖) ^ q
    else 0
  have hG_meas : Measurable G := Measurable.ite
    ((measurableSet_lt measurable_const Complex.continuous_re.measurable).inter
      (measurableSet_lt measurable_const Complex.continuous_im.measurable))
    (by fun_prop) measurable_const
  have hG_int : Integrable G volume := by
    refine integrable_complex_norm_mul_exp_neg.mono' hG_meas.aestronglyMeasurable
      (ae_of_all _ fun ζ ↦ ?_)
    by_cases hζ : 0 < ζ.re ∧ 0 < ζ.im
    · simp only [G, hζ.1, hζ.2, and_self, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_pow]
      have hn : 0 < ‖ζ‖ := norm_pos_iff.mpr (fun h0 ↦ by simp [h0] at hζ)
      have hdiv1 : |ζ.re / ‖ζ‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hn]; exact div_le_one_of_le₀ (Complex.abs_re_le_norm ζ) hn.le
      have hdiv2 : |ζ.im / ‖ζ‖| ≤ 1 := by
        rw [abs_div, abs_of_pos hn]; exact div_le_one_of_le₀ (Complex.abs_im_le_norm ζ) hn.le
      calc |ζ.re| * |Real.exp (-‖ζ‖)| * |ζ.re / ‖ζ‖| ^ p * |ζ.im / ‖ζ‖| ^ q
          ≤ ‖ζ‖ * Real.exp (-‖ζ‖) * 1 ^ p * 1 ^ q := by
              gcongr; exacts [Complex.abs_re_le_norm ζ, (abs_of_pos (Real.exp_pos _)).le]
        _ = ‖ζ‖ * Real.exp (-‖ζ‖) := by simp
    · simp only [G, hζ, ↓reduceIte, norm_zero]; positivity
  have hcart : ∫ ζ : ℂ, G ζ =
      ∫ z in Ioi (0 : ℝ), ∫ ρ in Ioi (0 : ℝ),
        ρ * Real.exp (-√(ρ ^ 2 + z ^ 2)) *
          (ρ / √(ρ ^ 2 + z ^ 2)) ^ p * (z / √(ρ ^ 2 + z ^ 2)) ^ q := by
    have hmp := Complex.volume_preserving_equiv_real_prod.symm
    have hcomp : Integrable (fun p : ℝ × ℝ ↦ G (Complex.measurableEquivRealProd.symm p)) volume :=
      (hmp.integrable_comp_emb Complex.measurableEquivRealProd.symm.measurableEmbedding).mpr hG_int
    rw [← hmp.integral_comp Complex.measurableEquivRealProd.symm.measurableEmbedding G,
      Measure.volume_eq_prod,
      integral_prod_symm (fun p : ℝ × ℝ ↦ G (Complex.measurableEquivRealProd.symm p)) hcomp]
    have houter : ∀ z : ℝ, (∫ ρ : ℝ, G (Complex.measurableEquivRealProd.symm (ρ, z))) =
        (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ ∫ ρ in Ioi (0 : ℝ),
          ρ * Real.exp (-√(ρ ^ 2 + z ^ 2)) *
            (ρ / √(ρ ^ 2 + z ^ 2)) ^ p * (z / √(ρ ^ 2 + z ^ 2)) ^ q) z := fun z ↦ by
      by_cases hz : 0 < z
      · rw [indicator_of_mem (mem_Ioi.mpr hz),
          ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ioi (0 : ℝ))
            fun ρ (hρ : ¬ (0 < ρ)) ↦ by simp [G, hρ]]
        refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
        have hn_eq : ‖({ re := ρ, im := z } : ℂ)‖ = √(ρ ^ 2 + z ^ 2) := by
          simp [Complex.norm_def, Complex.normSq_apply, sq]
        simp only [G, Complex.measurableEquivRealProd_symm_apply, hρ, hz, and_self, ↓reduceIte,
          hn_eq]
      · rw [indicator_of_notMem hz]
        simp only [show ∀ ρ : ℝ, G (Complex.measurableEquivRealProd.symm (ρ, z)) = 0 from
          fun ρ ↦ by simp [G, hz], integral_zero]
    rw [integral_congr_ae (ae_of_all _ houter), integral_indicator measurableSet_Ioi]
  have hpol : ∫ ζ : ℂ, G ζ =
      2 * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ ^ (p + 1) * Real.sin φ ^ q := by
    rw [hG_int.integral_eq_integral_circleMap 0]
    have hinner : ∀ r ∈ Ioi (0 : ℝ),
        r • ∫ θ in (-Real.pi)..Real.pi, G (circleMap 0 r θ) =
          (r ^ 2 * Real.exp (-r)) *
            ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ ^ (p + 1) * Real.sin φ ^ q :=
      fun r (hr : 0 < r) ↦ by
      have hcongr : ∀ᵐ θ ∂volume, θ ∈ uIoc (-Real.pi) Real.pi →
          G (circleMap 0 r θ) =
            (Ioo 0 (Real.pi / 2)).indicator
              (fun φ ↦ (r * Real.exp (-r)) * (Real.cos φ ^ (p + 1) * Real.sin φ ^ q)) θ :=
        ae_of_all _ fun θ hmem ↦ by
        rw [uIoc_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)] at hmem
        have hre : (circleMap 0 r θ).re = r * Real.cos θ := by simp [circleMap]
        have him : (circleMap 0 r θ).im = r * Real.sin θ := by simp [circleMap]
        have hn : ‖circleMap 0 r θ‖ = r := by simp [hr.le]
        by_cases hθ : θ ∈ Ioo 0 (Real.pi / 2)
        · rw [indicator_of_mem hθ]
          have hcond : 0 < r * Real.cos θ ∧ 0 < r * Real.sin θ :=
            ⟨mul_pos hr (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩),
             mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos]))⟩
          simp only [G, hre, him, hn, hcond, and_self, ↓reduceIte,
            mul_div_cancel_left₀ _ hr.ne', pow_succ]; ring
        · rw [indicator_of_notMem hθ]
          have hnot : ¬ (0 < r * Real.cos θ ∧ 0 < r * Real.sin θ) := by
            rintro ⟨hre_pos, him_pos⟩
            have hcos_pos : 0 < Real.cos θ := pos_of_mul_pos_right hre_pos hr.le
            have hsin_pos : 0 < Real.sin θ := pos_of_mul_pos_right him_pos hr.le
            rcases le_or_gt θ 0 with hle0 | hgt0
            · linarith [Real.sin_nonpos_of_nonpos_of_neg_pi_le hle0 hmem.1.le]
            · have hle_pi2 : Real.pi / 2 ≤ θ := by
                by_contra hlt; exact hθ ⟨hgt0, not_le.mp hlt⟩
              linarith [Real.cos_nonpos_of_pi_div_two_le_of_le hle_pi2
                (by linarith [hmem.2, Real.pi_pos])]
          simp only [G, hre, him, hnot, ↓reduceIte]
      rw [intervalIntegral.integral_congr_ae hcongr,
        intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi),
        setIntegral_indicator measurableSet_Ioo,
        show Ioc (-Real.pi) Real.pi ∩ Ioo 0 (Real.pi / 2) = Ioo 0 (Real.pi / 2) from by
          ext φ; simp only [mem_inter_iff, mem_Ioc, mem_Ioo]
          exact ⟨fun h ↦ h.2,
            fun h ↦ ⟨⟨by linarith [h.1, Real.pi_pos], by linarith [h.2, Real.pi_pos]⟩, h⟩⟩,
        ← integral_Ioc_eq_integral_Ioo,
        ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 2),
        intervalIntegral.integral_const_mul, smul_eq_mul]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hinner, integral_mul_const,
      show ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-r) = 2 from by
        simpa using integral_Ioi_pow_mul_exp_neg 2]
  rw [← hcart, hpol]

private lemma integral_exp_neg_mul_extendSphere_of_circleAvg
    {h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ}
    (hh_meas : AEStronglyMeasurable h (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere)
    (hh_bound : ∀ u, ‖h u‖ ≤ 1)
    (hh_lower : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      (u : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 → h u = 0)
    (c : ℝ) (p q : ℕ)
    (hcircle : ∀ z ρ : ℝ, 0 < z → 0 < ρ →
      (∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-‖cylindricalEquiv (z, circleMap 0 ρ θ)‖) *
          extendSphere h (cylindricalEquiv (z, circleMap 0 ρ θ))) =
        c * Real.exp (-√(ρ ^ 2 + z ^ 2)) *
          (ρ / √(ρ ^ 2 + z ^ 2)) ^ p * (z / √(ρ ^ 2 + z ^ 2)) ^ q) :
    ∫ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, h u ∂volume.toSphere =
      c * ∫ φ in (0 : ℝ)..(Real.pi / 2), Real.cos φ ^ (p + 1) * Real.sin φ ^ q := by
  have hfac := integral_radial_mul_extendSphere (w := fun r ↦ Real.exp (-r))
    (integrableOn_Ioi_pow_mul_exp_neg 2) hh_meas hh_bound
  rw [show ∫ r in Ioi (0 : ℝ), r ^ 2 * Real.exp (-r) = 2 from by
    simpa using integral_Ioi_pow_mul_exp_neg 2] at hfac
  have hmp := volume_preserving_cylindricalEquiv
  have hcomp : Integrable (fun p : ℝ × ℂ ↦
      Real.exp (-‖cylindricalEquiv p‖) * extendSphere h (cylindricalEquiv p)) volume :=
    (hmp.integrable_comp_emb cylindricalEquiv.measurableEmbedding).mpr hfac.1
  have hcyl : (∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖) * extendSphere h x) =
      ∫ z in Ioi (0 : ℝ), ∫ w : ℂ,
        Real.exp (-‖cylindricalEquiv (z, w)‖) * extendSphere h (cylindricalEquiv (z, w)) := by
    rw [← hmp.integral_comp cylindricalEquiv.measurableEmbedding
        (fun x ↦ Real.exp (-‖x‖) * extendSphere h x),
      Measure.volume_eq_prod, integral_prod (fun p : ℝ × ℂ ↦
        Real.exp (-‖cylindricalEquiv p‖) * extendSphere h (cylindricalEquiv p)) hcomp]
    have houter : ∀ z : ℝ,
        (∫ w : ℂ, Real.exp (-‖cylindricalEquiv (z, w)‖) *
          extendSphere h (cylindricalEquiv (z, w))) =
        (Ioi (0 : ℝ)).indicator (fun z : ℝ ↦ ∫ w : ℂ,
          Real.exp (-‖cylindricalEquiv (z, w)‖) *
            extendSphere h (cylindricalEquiv (z, w))) z := fun z ↦ by
      by_cases hz : 0 < z
      · rw [indicator_of_mem (mem_Ioi.mpr hz)]
      · rw [indicator_of_notMem hz]
        have hzero : ∀ w : ℂ, Real.exp (-‖cylindricalEquiv (z, w)‖) *
            extendSphere h (cylindricalEquiv (z, w)) = 0 := fun w ↦ by
          by_cases hx0 : cylindricalEquiv (z, w) = 0
          · simp [extendSphere, hx0]
          · obtain ⟨u, hext, hcu⟩ := extendSphere_of_ne_zero h hx0
            have hu2 : (u : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 := by
              rw [hcu 2, cylindricalEquiv_apply]
              exact div_nonpos_of_nonpos_of_nonneg (not_lt.mp hz) (norm_nonneg _)
            rw [hext, hh_lower u hu2, mul_zero]
        simp only [hzero, integral_zero]
    rw [integral_congr_ae (ae_of_all _ houter), integral_indicator measurableSet_Ioi]
  have hinner_eq : ∀ᵐ z : ℝ, z ∈ Ioi (0 : ℝ) →
      (∫ w : ℂ, Real.exp (-‖cylindricalEquiv (z, w)‖) *
          extendSphere h (cylindricalEquiv (z, w))) =
        ∫ ρ in Ioi (0 : ℝ), c * (ρ * Real.exp (-√(ρ ^ 2 + z ^ 2)) *
          (ρ / √(ρ ^ 2 + z ^ 2)) ^ p * (z / √(ρ ^ 2 + z ^ 2)) ^ q) := by
    rw [← ae_restrict_iff' measurableSet_Ioi]
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae hcomp.prod_right_ae] with z (hz : 0 < z) hw_int
    rw [hw_int.integral_eq_integral_circleMap 0]
    refine setIntegral_congr_fun measurableSet_Ioi fun ρ (hρ : 0 < ρ) ↦ ?_
    rw [smul_eq_mul, hcircle z ρ hz hρ]; ring
  rw [setIntegral_congr_ae measurableSet_Ioi hinner_eq] at hcyl
  simp_rw [integral_const_mul] at hcyl
  rw [integral_quadrant_polar_pow p q] at hcyl
  linarith [hfac.2, hcyl]

private lemma norm_cylindricalEquiv_circleMap (z ρ θ : ℝ) :
    ‖cylindricalEquiv (z, circleMap 0 ρ θ)‖ = √(ρ ^ 2 + z ^ 2) := by
  rw [EuclideanSpace.norm_eq]
  simp only [cylindricalEquiv_apply, Real.norm_eq_abs, sq_abs, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have hre : (circleMap 0 ρ θ).re = ρ * Real.cos θ := by simp [circleMap]
  have him : (circleMap 0 ρ θ).im = ρ * Real.sin θ := by simp [circleMap]
  rw [hre, him]
  calc √((ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 + z ^ 2)
      = √(ρ ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) + z ^ 2) := by ring_nf
    _ = √(ρ ^ 2 + z ^ 2) := by rw [Real.cos_sq_add_sin_sq, mul_one]

private def cylTrig (k : Fin 3) (θ : ℝ) : ℝ :=
  if k = 0 then Real.cos θ else if k = 1 then Real.sin θ else 1

private lemma integral_cylTrig_mul (i j : Fin 3) :
    ∫ θ in (-Real.pi)..Real.pi, cylTrig i θ * cylTrig j θ =
      if i ≠ j then 0 else if i = 2 then 2 * Real.pi else Real.pi := by
  have hcs : ∫ θ in (-Real.pi)..Real.pi, Real.cos θ * Real.sin θ = 0 :=
    intervalIntegral.integral_eq_zero_of_odd (fun θ ↦ by simp) Real.pi
  have hs : ∫ θ in (-Real.pi)..Real.pi, Real.sin θ = 0 :=
    intervalIntegral.integral_eq_zero_of_odd (fun θ ↦ by simp) Real.pi
  fin_cases i <;> fin_cases j
  · simp [cylTrig, ← sq]
  · simp [cylTrig, hcs]
  · simp [cylTrig]
  · simp [cylTrig, mul_comm, hcs]
  · simp [cylTrig, ← sq]
  · simp [cylTrig, hs]
  · simp [cylTrig]
  · simp [cylTrig, hs]
  · simp [cylTrig]; ring

private lemma integral_halfSpacePos_stdBasisVec_two_prod (m : ℕ) (i j : Fin 3) {w : ℝ → ℝ}
    (hw : IntegrableOn (fun r : ℝ ↦ r ^ 2 * w r) (Ioi 0)) :
    IntegrableOn
        (fun x : EuclideanSpace ℝ (Fin 3) ↦
          ((x 2 / ‖x‖) ^ m * normalProjMatrix x i j) * w ‖x‖)
        (halfSpacePos (stdBasisVec 2)) ∧
      (∫ x in halfSpacePos (stdBasisVec 2),
          ((x 2 / ‖x‖) ^ m * normalProjMatrix x i j) * w ‖x‖) =
        (if i ≠ j then 0
          else if i = 2 then 2 * Real.pi / ((m : ℝ) + 3)
          else 2 * Real.pi / (((m : ℝ) + 1) * ((m : ℝ) + 3))) *
          ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
  let h : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℝ := fun u ↦
    if 0 < (u : EuclideanSpace ℝ (Fin 3)) 2 then
      ((u : EuclideanSpace ℝ (Fin 3)) 2) ^ m *
        (u : EuclideanSpace ℝ (Fin 3)) i * (u : EuclideanSpace ℝ (Fin 3)) j
    else 0
  have hh_meas : Measurable h :=
    Measurable.ite (measurableSet_lt measurable_const (by fun_prop)) (by fun_prop) measurable_const
  have hh_bound : ∀ u, ‖h u‖ ≤ 1 := fun u ↦ by
    dsimp only [h]; split_ifs
    · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      calc |(u : EuclideanSpace ℝ (Fin 3)) 2| ^ m *
              |(u : EuclideanSpace ℝ (Fin 3)) i| * |(u : EuclideanSpace ℝ (Fin 3)) j|
          ≤ 1 ^ m * 1 * 1 := by
              gcongr <;> simpa [norm_eq_of_mem_sphere u] using
                PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin 3)) _
        _ = 1 := by simp
    · simp
  have hfac := integral_radial_mul_extendSphere hw hh_meas.aestronglyMeasurable hh_bound
  have hmatch : ∀ x : EuclideanSpace ℝ (Fin 3),
      w ‖x‖ * extendSphere h x =
        (halfSpacePos (stdBasisVec 2)).indicator
          (fun x : EuclideanSpace ℝ (Fin 3) ↦
            ((x 2 / ‖x‖) ^ m * normalProjMatrix x i j) * w ‖x‖) x := by
    intro x; by_cases hx : x ∈ halfSpacePos (stdBasisVec 2)
    · rw [indicator_of_mem hx]
      have hx2 : 0 < x 2 := by simpa using hx
      have hx0 : x ≠ 0 := fun h0 ↦ by simp [h0] at hx2
      obtain ⟨u, hext, hcu⟩ := extendSphere_of_ne_zero h hx0
      have hu2_pos : 0 < (u : EuclideanSpace ℝ (Fin 3)) 2 :=
        (hcu 2).symm ▸ div_pos hx2 (norm_pos_iff.mpr hx0)
      rw [hext]; dsimp only [h]; split_ifs
      · rw [hcu 2, hcu i, hcu j, normalProjMatrix_of_ne_zero hx0]; ring
      · contradiction
    · rw [indicator_of_notMem hx]
      have hx2 : x 2 ≤ 0 := by simpa using hx
      by_cases hx0 : x = 0
      · simp [extendSphere, hx0]
      · obtain ⟨u, hext, hcu⟩ := extendSphere_of_ne_zero h hx0
        have hu2 : (u : EuclideanSpace ℝ (Fin 3)) 2 ≤ 0 :=
          (hcu 2).symm ▸ div_nonpos_of_nonpos_of_nonneg hx2 (norm_nonneg x)
        rw [hext]; dsimp only [h]; split_ifs
        · linarith
        · simp
  have hint_ind := hfac.1.congr (ae_of_all _ hmatch)
  refine ⟨(integrable_indicator_iff (measurableSet_halfSpacePos (stdBasisVec 2))).mp hint_ind, ?_⟩
  rw [← integral_indicator (measurableSet_halfSpacePos (stdBasisVec 2))]; simp_rw [← hmatch]
  let pExp : Fin 3 → ℕ := fun k ↦ if k = 2 then 0 else 1
  let qExp : Fin 3 → ℕ := fun k ↦ if k = 2 then 1 else 0
  have hcoord : ∀ z ρ θ : ℝ, ∀ k : Fin 3,
      (cylindricalEquiv (z, circleMap 0 ρ θ)) k / √(ρ ^ 2 + z ^ 2) =
        (ρ / √(ρ ^ 2 + z ^ 2)) ^ pExp k * (z / √(ρ ^ 2 + z ^ 2)) ^ qExp k * cylTrig k θ := by
    intro z ρ θ k; fin_cases k
    · simp [pExp, qExp, cylTrig, cylindricalEquiv_apply, circleMap]; ring
    · simp [pExp, qExp, cylTrig, cylindricalEquiv_apply, circleMap]; ring
    · simp [pExp, qExp, cylTrig, cylindricalEquiv_apply]
  let c : ℝ := if i ≠ j then 0 else if i = 2 then 2 * Real.pi else Real.pi
  let p : ℕ := pExp i + pExp j
  let q : ℕ := m + qExp i + qExp j
  have hcircle : ∀ z ρ : ℝ, 0 < z → 0 < ρ →
      (∫ θ in (-Real.pi)..Real.pi,
        Real.exp (-‖cylindricalEquiv (z, circleMap 0 ρ θ)‖) *
          extendSphere h (cylindricalEquiv (z, circleMap 0 ρ θ))) =
        c * Real.exp (-√(ρ ^ 2 + z ^ 2)) *
          (ρ / √(ρ ^ 2 + z ^ 2)) ^ p * (z / √(ρ ^ 2 + z ^ 2)) ^ q := by
    intro z ρ hz _
    have hr_pos : 0 < √(ρ ^ 2 + z ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hintegrand : ∀ θ : ℝ,
        Real.exp (-‖cylindricalEquiv (z, circleMap 0 ρ θ)‖) *
          extendSphere h (cylindricalEquiv (z, circleMap 0 ρ θ)) =
        (Real.exp (-√(ρ ^ 2 + z ^ 2)) * (ρ / √(ρ ^ 2 + z ^ 2)) ^ p *
          (z / √(ρ ^ 2 + z ^ 2)) ^ q) * (cylTrig i θ * cylTrig j θ) := by
      intro θ
      have hn_eq := norm_cylindricalEquiv_circleMap z ρ θ
      have hne : cylindricalEquiv (z, circleMap 0 ρ θ) ≠ 0 := norm_pos_iff.mp (hn_eq ▸ hr_pos)
      obtain ⟨u, hext, hcu⟩ := extendSphere_of_ne_zero h hne
      have hu_coord : ∀ k : Fin 3, (u : EuclideanSpace ℝ (Fin 3)) k =
          (ρ / √(ρ ^ 2 + z ^ 2)) ^ pExp k * (z / √(ρ ^ 2 + z ^ 2)) ^ qExp k * cylTrig k θ := by
        intro k; rw [hcu k, hn_eq, hcoord z ρ θ k]
      have hu2_eq : (u : EuclideanSpace ℝ (Fin 3)) 2 = z / √(ρ ^ 2 + z ^ 2) := by
        rw [hu_coord 2]; simp [pExp, qExp, cylTrig]
      have hu2_pos : 0 < (u : EuclideanSpace ℝ (Fin 3)) 2 := hu2_eq ▸ div_pos hz hr_pos
      rw [hn_eq, hext]; dsimp only [h]; split_ifs
      · rw [hu2_eq, hu_coord i, hu_coord j]; simp only [p, q, pow_add]; ring
      · contradiction
    simp_rw [hintegrand, intervalIntegral.integral_const_mul, integral_cylTrig_mul i j]
    dsimp only [c]; ring
  rw [hfac.2, mul_comm]; congr 1
  rw [integral_exp_neg_mul_extendSphere_of_circleAvg hh_meas.aestronglyMeasurable
    hh_bound (fun u hu ↦ by simp [h, not_lt.mpr hu]) c p q hcircle]
  fin_cases i <;> fin_cases j <;>
    simp [c, p, q, pExp, qExp, integral_cos_mul_sin_pow, integral_cos_cube_mul_sin_pow] <;> ring

private lemma integral_halfSpacePos_stdBasisVec_two_const (m : ℕ) {w : ℝ → ℝ}
    (hw : IntegrableOn (fun r : ℝ ↦ r ^ 2 * w r) (Ioi 0)) :
    IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2 / ‖x‖) ^ m * w ‖x‖)
        (halfSpacePos (stdBasisVec 2)) ∧
      ∫ x in halfSpacePos (stdBasisVec 2), (x 2 / ‖x‖) ^ m * w ‖x‖ =
        (2 * Real.pi / ((m : ℝ) + 1)) * ∫ r in Ioi (0 : ℝ), r ^ 2 * w r := by
  have h0 := integral_halfSpacePos_stdBasisVec_two_prod m 0 0 hw
  have h1 := integral_halfSpacePos_stdBasisVec_two_prod m 1 1 hw
  have h2 := integral_halfSpacePos_stdBasisVec_two_prod m 2 2 hw
  have hcongr : EqOn
      (fun x : EuclideanSpace ℝ (Fin 3) ↦ (x 2 / ‖x‖) ^ m * w ‖x‖)
      (fun x : EuclideanSpace ℝ (Fin 3) ↦
        (((x 2 / ‖x‖) ^ m * normalProjMatrix x 0 0) * w ‖x‖ +
         ((x 2 / ‖x‖) ^ m * normalProjMatrix x 1 1) * w ‖x‖) +
         ((x 2 / ‖x‖) ^ m * normalProjMatrix x 2 2) * w ‖x‖)
      (halfSpacePos (stdBasisVec 2)) := by
    intro x hx
    have hx2 : 0 < x 2 := by simpa using hx
    have htr := trace_normalProjMatrix (show x ≠ 0 from fun h0 ↦ by simp [h0] at hx2)
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_three] at htr
    calc (x 2 / ‖x‖) ^ m * w ‖x‖
        = (x 2 / ‖x‖) ^ m * (normalProjMatrix x 0 0 +
            normalProjMatrix x 1 1 + normalProjMatrix x 2 2) * w ‖x‖ := by rw [htr, mul_one]
      _ = _ := by ring
  refine ⟨((h0.1.add h1.1).add h2.1).congr_fun hcongr.symm
    (measurableSet_halfSpacePos (stdBasisVec 2)), ?_⟩
  refine (setIntegral_congr_fun (measurableSet_halfSpacePos (stdBasisVec 2)) hcongr).trans ?_
  refine ((integral_add (h0.1.add h1.1) h2.1).trans
    (congrArg (· + _) (integral_add h0.1 h1.1))).trans ?_
  rw [h0.2, h1.2, h2.2]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, Fin.isValue, Fin.reduceEq]
  have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
  have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
  field_simp; ring

private def singleMatrixCLM (i j : Fin 3) : ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun c ↦ Matrix.of fun r s ↦ if r = i ∧ s = j then c else 0
      map_add' := fun x y ↦ by ext r s; by_cases h : r = i ∧ s = j <;> simp [h]
      map_smul' := fun c x ↦ by ext r s; by_cases h : r = i ∧ s = j <;> simp [h] }

private lemma sum_singleMatrixCLM (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (∑ i : Fin 3, ∑ j : Fin 3, singleMatrixCLM i j (M i j)) = M := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [singleMatrixCLM, Fin.sum_univ_three]

private lemma integrableOn_fin3 {S : Set (EuclideanSpace ℝ (Fin 3))}
    {g : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ k : Fin 3, IntegrableOn (g k) S) :
    IntegrableOn (fun x ↦ ∑ k : Fin 3, g k x) S := by
  simp only [Fin.sum_univ_three]; exact ((hg 0).add (hg 1)).add (hg 2)

private lemma integral_fin3 {S : Set (EuclideanSpace ℝ (Fin 3))}
    {g : Fin 3 → EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    (hg : ∀ k : Fin 3, IntegrableOn (g k) S) :
    ∫ x in S, (∑ k : Fin 3, g k x) = ∑ k : Fin 3, ∫ x in S, g k x := by
  simp only [Fin.sum_univ_three]
  exact (integral_add ((hg 0).add (hg 1)) (hg 2)).trans
    (congrArg (· + _) (integral_add (hg 0) (hg 1)))

private lemma integrableOn_and_integral_matrix_of_entries
    {S : Set (EuclideanSpace ℝ (Fin 3))}
    (F : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ)
    (C : Fin 3 → Fin 3 → ℝ)
    (h_int : ∀ i j : Fin 3, IntegrableOn (fun x ↦ F x i j) S)
    (h_val : ∀ i j : Fin 3, ∫ x in S, F x i j = C i j) :
    IntegrableOn F S ∧ ∫ x in S, F x = Matrix.of C := by
  have hdecomp : F = fun x ↦ ∑ i : Fin 3, ∑ j : Fin 3, singleMatrixCLM i j (F x i j) :=
    funext fun x ↦ (sum_singleMatrixCLM (F x)).symm
  have hterm : ∀ i j : Fin 3,
      IntegrableOn (fun x ↦ singleMatrixCLM i j (F x i j)) S ∧
        ∫ x in S, singleMatrixCLM i j (F x i j) = singleMatrixCLM i j (C i j) := fun i j ↦
    ⟨(singleMatrixCLM i j).integrable_comp (h_int i j),
      ((singleMatrixCLM i j).integral_comp_comm (h_int i j)).trans
        (congrArg (singleMatrixCLM i j) (h_val i j))⟩
  have hrow_int : ∀ i : Fin 3,
      IntegrableOn (fun x ↦ ∑ j : Fin 3, singleMatrixCLM i j (F x i j)) S :=
    fun i ↦ integrableOn_fin3 fun j ↦ (hterm i j).1
  refine ⟨hdecomp ▸ integrableOn_fin3 hrow_int, ?_⟩
  rw [hdecomp, integral_fin3 hrow_int]
  have h1 : ∀ i : Fin 3, (∫ x in S, ∑ j : Fin 3, singleMatrixCLM i j (F x i j)) =
      ∑ j : Fin 3, ∫ x in S, singleMatrixCLM i j (F x i j) :=
    fun i ↦ integral_fin3 fun j ↦ (hterm i j).1
  have h2 : ∀ i j : Fin 3,
      (∫ x in S, singleMatrixCLM i j (F x i j)) = singleMatrixCLM i j (C i j) :=
    fun i j ↦ (hterm i j).2
  simp_rw [h1, h2]
  exact sum_singleMatrixCLM (Matrix.of C)

private lemma integrableOn_and_integral_halfSpacePos_pow_inner
    (m : ℕ) {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {a b : ℝ → ℝ}
    (ha : IntegrableOn (fun r : ℝ ↦ r ^ (m + 2) * a r) (Ioi 0))
    (hb : IntegrableOn (fun r : ℝ ↦ r ^ (m + 2) * b r) (Ioi 0)) :
    let Ia := ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * a r
    let Ib := ∫ r in Ioi (0 : ℝ), r ^ (m + 2) * b r
    let cT : ℝ := 2 * Real.pi * Ia / ((m : ℝ) + 1) +
      2 * Real.pi * (Ib - Ia) / (((m : ℝ) + 1) * ((m : ℝ) + 3))
    let cN : ℝ := 2 * Real.pi * Ia / ((m : ℝ) + 1) +
      2 * Real.pi * (Ib - Ia) / ((m : ℝ) + 3)
    IntegrableOn (fun x ↦ ⟪x, n⟫_ℝ ^ m • isotropicRankTwoTensor a b x) (halfSpacePos n) ∧
      ∫ x in halfSpacePos n, ⟪x, n⟫_ℝ ^ m • isotropicRankTwoTensor a b x =
        cT • tangentProjMatrix n + cN • normalProjMatrix n := by
  intro Ia Ib cT cN
  let aₘ : ℝ → ℝ := fun r ↦ r ^ m * a r
  let abₘ : ℝ → ℝ := fun r ↦ r ^ m * (b r - a r)
  have haₘ : IntegrableOn (fun r : ℝ ↦ r ^ 2 * aₘ r) (Ioi 0) :=
    ha.congr_fun (fun r _ ↦ by dsimp [aₘ]; ring) measurableSet_Ioi
  have habₘ : IntegrableOn (fun r : ℝ ↦ r ^ 2 * abₘ r) (Ioi 0) :=
    (hb.sub ha).congr_fun (fun r _ ↦ by dsimp [abₘ]; ring) measurableSet_Ioi
  let C : Fin 3 → Fin 3 → ℝ := fun i j ↦ if i ≠ j then 0 else if i = 2 then cN else cT
  have hentry : ∀ i j : Fin 3,
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        (⟪y, stdBasisVec 2⟫_ℝ ^ m • isotropicRankTwoTensor a b y) i j) =
      fun y : EuclideanSpace ℝ (Fin 3) ↦
        (1 : Matrix (Fin 3) (Fin 3) ℝ) i j * ((y 2 / ‖y‖) ^ m * aₘ ‖y‖) +
        ((y 2 / ‖y‖) ^ m * normalProjMatrix y i j) * abₘ ‖y‖ := by
    intro i j; ext y
    by_cases hy0 : y = 0
    · subst hy0; rcases m with _ | m' <;> simp [aₘ, abₘ, mul_comm]
    · have hn0 : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
      simp only [Matrix.smul_apply, smul_eq_mul, inner_stdBasisVec_right,
        isotropicRankTwoTensor_apply, div_pow]
      dsimp only [aₘ, abₘ]
      have hpow : ‖y‖ ^ m ≠ 0 := pow_ne_zero m hn0
      field_simp
  have hcanon_pair :
      IntegrableOn (fun y ↦ ⟪y, stdBasisVec 2⟫_ℝ ^ m • isotropicRankTwoTensor a b y)
          (halfSpacePos (stdBasisVec 2)) ∧
        ∫ y in halfSpacePos (stdBasisVec 2),
            ⟪y, stdBasisVec 2⟫_ℝ ^ m • isotropicRankTwoTensor a b y =
          Matrix.of C := by
    refine integrableOn_and_integral_matrix_of_entries (S := halfSpacePos (stdBasisVec 2))
      (fun y ↦ ⟪y, stdBasisVec 2⟫_ℝ ^ m • isotropicRankTwoTensor a b y) C
      (fun i j ↦ ?_) (fun i j ↦ ?_)
    · rw [hentry i j]
      exact ((integral_halfSpacePos_stdBasisVec_two_const m haₘ).1.const_mul _).add
        (integral_halfSpacePos_stdBasisVec_two_prod m i j habₘ).1
    · rw [hentry i j, integral_add
        ((integral_halfSpacePos_stdBasisVec_two_const m haₘ).1.const_mul _)
        (integral_halfSpacePos_stdBasisVec_two_prod m i j habₘ).1,
        integral_const_mul, (integral_halfSpacePos_stdBasisVec_two_const m haₘ).2,
        (integral_halfSpacePos_stdBasisVec_two_prod m i j habₘ).2]
      have ha_eq : ∫ r in Ioi (0 : ℝ), r ^ 2 * aₘ r = Ia :=
        setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [aₘ]; ring
      have hab_eq : ∫ r in Ioi (0 : ℝ), r ^ 2 * abₘ r = Ib - Ia := by
        rw [← integral_sub hb ha]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by dsimp [abₘ]; ring
      rw [ha_eq, hab_eq]
      fin_cases i <;> fin_cases j <;> simp [C, cT, cN] <;> ring
  have hcanon_eq : Matrix.of C =
      cT • tangentProjMatrix (stdBasisVec 2) + cN • normalProjMatrix (stdBasisVec 2) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [C, tangentProjMatrix_apply]
  obtain ⟨Q, hQ⟩ := exists_so3_mulVec_stdBasisVec_two hn
  let U : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Q.1, Q.2.1⟩
  have hU_apply : ∀ y : EuclideanSpace ℝ (Fin 3),
      U y = (EuclideanSpace.equiv (Fin 3) ℝ).symm
        ((Q : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ EuclideanSpace.equiv (Fin 3) ℝ y) :=
    fun y ↦ Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨Q.1, Q.2.1⟩ y
  have hU_e2 : U (stdBasisVec 2) = n := (hU_apply (stdBasisVec 2)).trans hQ
  have hU_pre : U ⁻¹' halfSpacePos n = halfSpacePos (stdBasisVec 2) := by
    ext y; simp only [mem_preimage, mem_halfSpacePos_iff, ← hU_e2, U.inner_map_map]
  have hmp : MeasurePreserving U volume volume := U.measurePreserving
  let L : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun M ↦ (Q : Matrix (Fin 3) (Fin 3) ℝ) * M * (Q : Matrix (Fin 3) (Fin 3) ℝ)ᵀ
        map_add' := fun M₁ M₂ ↦ by simp [Matrix.mul_add, Matrix.add_mul]
        map_smul' := fun c M ↦ by simp }
  have hcomp : (fun y ↦ ⟪U y, n⟫_ℝ ^ m • isotropicRankTwoTensor a b (U y)) =
      fun y ↦ L (⟪y, stdBasisVec 2⟫_ℝ ^ m • isotropicRankTwoTensor a b y) := by
    ext y i j
    have hinn : ⟪U y, n⟫_ℝ = ⟪y, stdBasisVec 2⟫_ℝ := by rw [← hU_e2, U.inner_map_map]
    rw [hinn, hU_apply y,
      ((isO3Equivariant_def _).mp (isO3Equivariant_isotropicRankTwoTensor a b)) ⟨Q.1, Q.2.1⟩ y]
    simp [L]
  refine ⟨?_, ?_⟩
  · rw [← hmp.integrableOn_comp_preimage U.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
      hU_pre]
    change IntegrableOn (fun y ↦ ⟪U y, n⟫_ℝ ^ m • isotropicRankTwoTensor a b (U y))
      (halfSpacePos (stdBasisVec 2))
    rw [hcomp]; exact L.integrable_comp hcanon_pair.1
  · rw [← hmp.setIntegral_preimage_emb U.toHomeomorph.toMeasurableEquiv.measurableEmbedding
        (fun x ↦ ⟪x, n⟫_ℝ ^ m • isotropicRankTwoTensor a b x) (halfSpacePos n),
      hU_pre]
    change (∫ y in halfSpacePos (stdBasisVec 2),
        ⟪U y, n⟫_ℝ ^ m • isotropicRankTwoTensor a b (U y)) = _
    rw [hcomp]
    have hcc := L.integral_comp_comm hcanon_pair.1
    rw [show (∫ y in halfSpacePos (stdBasisVec 2),
        L (⟪y, stdBasisVec 2⟫_ℝ ^ m • isotropicRankTwoTensor a b y)) =
      L (∫ y in halfSpacePos (stdBasisVec 2),
        ⟪y, stdBasisVec 2⟫_ℝ ^ m • isotropicRankTwoTensor a b y) from hcc,
      hcanon_pair.2, hcanon_eq]
    have hN_eq : L (normalProjMatrix (stdBasisVec 2)) = normalProjMatrix n := by
      have h := normalProjMatrix_orthogonalGroup Q.2.1 (stdBasisVec 2); rw [hQ] at h; exact h.symm
    have hT_eq : L (tangentProjMatrix (stdBasisVec 2)) = tangentProjMatrix n := by
      have h := tangentProjMatrix_orthogonalGroup Q.2.1 (stdBasisVec 2); rw [hQ] at h; exact h.symm
    rw [map_add, map_smul, map_smul, hT_eq, hN_eq]

/-- Half-space integrability of `Electromagnetism.isotropicRankTwoTensor a b` on
`Electromagnetism.halfSpacePos n`. -/
theorem integrableOn_halfSpacePos_isotropicRankTwoTensor
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {a b : ℝ → ℝ}
    (ha : IntegrableOn (fun r : ℝ ↦ r ^ 2 * a r) (Ioi 0))
    (hb : IntegrableOn (fun r : ℝ ↦ r ^ 2 * b r) (Ioi 0)) :
    IntegrableOn (isotropicRankTwoTensor a b) (halfSpacePos n) := by
  exact (integrableOn_and_integral_halfSpacePos_pow_inner 0 hn ha hb).1.congr_fun
    (fun x _ ↦ by simp) (measurableSet_halfSpacePos n)

/-- **Exact 3D Lebesgue half-space integral of an isotropic rank-2 tensor field**: for any unit
vector $n \in \mathbb{R}^3$ and radial functions $a, b : \mathbb{R} \to \mathbb{R}$ with finite
zeroth radial moments,
$$\int_{\{x \mid \langle x, n \rangle > 0\}} F_{a, b}(x)\, dx
  = \frac{2 M_0(a) + M_0(b)}{6} I_3.$$ -/
theorem integral_halfSpacePos_isotropicRankTwoTensor
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {a b : ℝ → ℝ}
    (ha : IntegrableOn (fun r : ℝ ↦ r ^ 2 * a r) (Ioi 0))
    (hb : IntegrableOn (fun r : ℝ ↦ r ^ 2 * b r) (Ioi 0)) :
    ∫ x in halfSpacePos n, isotropicRankTwoTensor a b x =
      ((2 * radialMoment 0 a + radialMoment 0 b) / 6) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h := (integrableOn_and_integral_halfSpacePos_pow_inner 0 hn ha hb).2
  simp only [pow_zero, one_smul, Nat.cast_zero, zero_add] at h
  rw [h, show 2 * Real.pi * (∫ r in Ioi (0 : ℝ), r ^ 2 * a r) / 1 +
      2 * Real.pi * ((∫ r in Ioi (0 : ℝ), r ^ 2 * b r) -
        ∫ r in Ioi (0 : ℝ), r ^ 2 * a r) / (1 * 3) =
      (2 * radialMoment 0 a + radialMoment 0 b) / 6 by simp only [radialMoment_def, zero_add]; ring,
    show 2 * Real.pi * (∫ r in Ioi (0 : ℝ), r ^ 2 * a r) / 1 +
      2 * Real.pi * ((∫ r in Ioi (0 : ℝ), r ^ 2 * b r) -
        ∫ r in Ioi (0 : ℝ), r ^ 2 * a r) / 3 =
      (2 * radialMoment 0 a + radialMoment 0 b) / 6 by simp only [radialMoment_def, zero_add]; ring,
    ← smul_add, tangentProjMatrix_add_normalProjMatrix]

/-- Half-space integrability of `x ↦ ⟪x, n⟫_ℝ • isotropicRankTwoTensor a b x` on
`Electromagnetism.halfSpacePos n`. -/
theorem integrableOn_halfSpacePos_inner_mul_isotropicRankTwoTensor
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {a b : ℝ → ℝ}
    (ha : IntegrableOn (fun r : ℝ ↦ r ^ 3 * a r) (Ioi 0))
    (hb : IntegrableOn (fun r : ℝ ↦ r ^ 3 * b r) (Ioi 0)) :
    IntegrableOn (fun x ↦ ⟪x, n⟫_ℝ • isotropicRankTwoTensor a b x) (halfSpacePos n) := by
  exact (integrableOn_and_integral_halfSpacePos_pow_inner 1 hn ha hb).1.congr_fun
    (fun x _ ↦ by simp) (measurableSet_halfSpacePos n)

/-- **Exact 3D Lebesgue half-space first-moment integral of an isotropic rank-2 tensor field**:
for any unit vector $n \in \mathbb{R}^3$ and radial functions $a, b : \mathbb{R} \to \mathbb{R}$
with finite first radial moments,
$$\int_{\{x \mid \langle x, n \rangle > 0\}} \langle x, n \rangle F_{a, b}(x)\, dx
  = \frac{3 M_1(a) + M_1(b)}{16} P_\perp(n) + \frac{M_1(a) + M_1(b)}{8} P_\parallel(n).$$ -/
theorem integral_halfSpacePos_inner_mul_isotropicRankTwoTensor
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {a b : ℝ → ℝ}
    (ha : IntegrableOn (fun r : ℝ ↦ r ^ 3 * a r) (Ioi 0))
    (hb : IntegrableOn (fun r : ℝ ↦ r ^ 3 * b r) (Ioi 0)) :
    ∫ x in halfSpacePos n, ⟪x, n⟫_ℝ • isotropicRankTwoTensor a b x =
      ((3 * radialMoment 1 a + radialMoment 1 b) / 16) • tangentProjMatrix n +
        ((radialMoment 1 a + radialMoment 1 b) / 8) • normalProjMatrix n := by
  have h := (integrableOn_and_integral_halfSpacePos_pow_inner 1 hn ha hb).2
  simp only [pow_one, Nat.cast_one] at h
  rw [h, show 2 * Real.pi * (∫ r in Ioi (0 : ℝ), r ^ (1 + 2) * a r) / (1 + 1) +
      2 * Real.pi * ((∫ r in Ioi (0 : ℝ), r ^ (1 + 2) * b r) -
        ∫ r in Ioi (0 : ℝ), r ^ (1 + 2) * a r) / ((1 + 1) * (1 + 3)) =
      (3 * radialMoment 1 a + radialMoment 1 b) / 16 by simp only [radialMoment_def]; ring,
    show 2 * Real.pi * (∫ r in Ioi (0 : ℝ), r ^ (1 + 2) * a r) / (1 + 1) +
      2 * Real.pi * ((∫ r in Ioi (0 : ℝ), r ^ (1 + 2) * b r) -
        ∫ r in Ioi (0 : ℝ), r ^ (1 + 2) * a r) / (1 + 3) =
      (radialMoment 1 a + radialMoment 1 b) / 8 by simp only [radialMoment_def]; ring]

/-- **Scalar isotropy corollary**: when $a = b$, the first-moment half-space integral reduces to
a scalar multiple of $I_3$:
$$\int_{\{x \mid \langle x, n \rangle > 0\}} \langle x, n \rangle F_{a, a}(x)\, dx
  = \frac{M_1(a)}{4} I_3.$$ -/
theorem integral_halfSpacePos_inner_mul_scalarRankTwoTensor
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {a : ℝ → ℝ}
    (ha : IntegrableOn (fun r : ℝ ↦ r ^ 3 * a r) (Ioi 0)) :
    ∫ x in halfSpacePos n, ⟪x, n⟫_ℝ • isotropicRankTwoTensor a a x =
      (radialMoment 1 a / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [integral_halfSpacePos_inner_mul_isotropicRankTwoTensor hn ha ha,
    show (3 * radialMoment 1 a + radialMoment 1 a) / 16 = radialMoment 1 a / 4 by ring,
    show (radialMoment 1 a + radialMoment 1 a) / 8 = radialMoment 1 a / 4 by ring,
    ← smul_add, tangentProjMatrix_add_normalProjMatrix]

/-- Scalar-kernel form of `Electromagnetism.integral_halfSpacePos_inner_mul_scalarRankTwoTensor`:
$$\int_{\{x \mid \langle x, n \rangle > 0\}} \langle x, n \rangle a(\|x\|) I_3\, dx
  = \frac{M_1(a)}{4} I_3.$$ -/
theorem integral_halfSpacePos_inner_mul_smul_one
    {n : EuclideanSpace ℝ (Fin 3)} (hn : ‖n‖ = 1) {a : ℝ → ℝ}
    (ha : IntegrableOn (fun r : ℝ ↦ r ^ 3 * a r) (Ioi 0)) :
    ∫ x in halfSpacePos n, ⟪x, n⟫_ℝ • (a ‖x‖ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
      (radialMoment 1 a / 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have h := integral_halfSpacePos_inner_mul_scalarRankTwoTensor hn ha
  simpa only [isotropicRankTwoTensor_self] using h

/-! ### Concrete Exponential Radial Moments, Non-Vacuity, and Anisotropy Witnesses -/

/-- Integrability of `r ↦ r ^ (k + 2) * Real.exp (-r)` on `(0, ∞)` for every `k : ℕ`. -/
theorem integrableOn_rpow_mul_exp_neg (k : ℕ) :
    IntegrableOn (fun r : ℝ ↦ r ^ (k + 2) * Real.exp (-r)) (Ioi 0) := by
  exact integrableOn_Ioi_pow_mul_exp_neg (k + 2)

/-- Exact exponential radial moment:
`radialMoment k (fun r ↦ Real.exp (-r)) = 4 * Real.pi * ((k + 2).factorial : ℝ)`. -/
theorem radialMoment_exp_neg (k : ℕ) :
    radialMoment k (fun r ↦ Real.exp (-r)) = 4 * Real.pi * ((k + 2).factorial : ℝ) := by
  rw [radialMoment_def, integral_Ioi_pow_mul_exp_neg (k + 2)]

/-- Non-vacuity witness for `Electromagnetism.integral_halfSpacePos_isotropicRankTwoTensor`
with $a(r) = e^{-r}$ and $b(r) = 2 e^{-r}$, yielding $(16\pi / 3) I_3 \neq 0$. -/
theorem integral_halfSpacePos_isotropicRankTwoTensor_exp_neg_witness :
    ∫ x in halfSpacePos (stdBasisVec 2),
        isotropicRankTwoTensor (fun r ↦ Real.exp (-r)) (fun r ↦ 2 * Real.exp (-r)) x =
      (16 * Real.pi / 3) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  have ha := integrableOn_rpow_mul_exp_neg 0
  have hb : IntegrableOn (fun r : ℝ ↦ r ^ 2 * (2 * Real.exp (-r))) (Ioi 0) :=
    IntegrableOn.congr_fun (ha.const_mul 2) (fun r _ ↦ by ring) measurableSet_Ioi
  rw [integral_halfSpacePos_isotropicRankTwoTensor (norm_stdBasisVec 2) ha hb,
    radialMoment_smul 0 2 (fun r ↦ Real.exp (-r)), radialMoment_exp_neg 0]
  congr 1; norm_num [Nat.factorial]; ring

/-- Scalar isotropy witness for
`Electromagnetism.integral_halfSpacePos_inner_mul_scalarRankTwoTensor` with $a(r) = e^{-r}$,
yielding $6\pi I_3$. -/
theorem integral_halfSpacePos_inner_mul_scalarRankTwoTensor_exp_neg_witness :
    ∫ x in halfSpacePos (stdBasisVec 2),
        ⟪x, stdBasisVec 2⟫_ℝ •
          isotropicRankTwoTensor (fun r ↦ Real.exp (-r)) (fun r ↦ Real.exp (-r)) x =
      (6 * Real.pi) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  rw [integral_halfSpacePos_inner_mul_scalarRankTwoTensor (norm_stdBasisVec 2)
      (integrableOn_rpow_mul_exp_neg 1),
    radialMoment_exp_neg 1]
  congr 1; norm_num [Nat.factorial]; ring

/-- Anisotropy witness for
`Electromagnetism.integral_halfSpacePos_inner_mul_isotropicRankTwoTensor` with $a(r) = e^{-r}$
and $b(r) = 0$: the half-space first-moment tensor equals
$\frac{9\pi}{2} P_\perp(e_2) + 3\pi P_\parallel(e_2)$, which is not a scalar multiple of $I_3$. -/
theorem integral_halfSpacePos_inner_mul_isotropicRankTwoTensor_anisotropy_witness :
    let M : Matrix (Fin 3) (Fin 3) ℝ :=
      ∫ x in halfSpacePos (stdBasisVec 2),
        ⟪x, stdBasisVec 2⟫_ℝ • isotropicRankTwoTensor (fun r ↦ Real.exp (-r)) (fun _ ↦ 0) x
    M = (9 * Real.pi / 2) • tangentProjMatrix (stdBasisVec 2) +
        (3 * Real.pi) • normalProjMatrix (stdBasisVec 2) ∧
      ¬ ∃ c : ℝ, M = c • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  intro M
  have ha := integrableOn_rpow_mul_exp_neg 1
  have hb : IntegrableOn (fun r : ℝ ↦ r ^ 3 * (0 : ℝ)) (Ioi 0) := by simp
  have hM : M = (9 * Real.pi / 2) • tangentProjMatrix (stdBasisVec 2) +
      (3 * Real.pi) • normalProjMatrix (stdBasisVec 2) := by
    dsimp only [M]
    rw [integral_halfSpacePos_inner_mul_isotropicRankTwoTensor (norm_stdBasisVec 2) ha hb,
      radialMoment_exp_neg 1, show radialMoment 1 (fun _ : ℝ ↦ 0) = 0 by simp [radialMoment_def]]
    congr 1 <;> · congr 1; norm_num [Nat.factorial]; ring
  refine ⟨hM, ?_⟩
  rintro ⟨c, hc⟩
  have h00 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 0 0) (hM.symm.trans hc)
  have h22 := congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ ↦ A 2 2) (hM.symm.trans hc)
  simp [tangentProjMatrix_apply] at h00 h22
  linarith [Real.pi_pos]

end HalfSpaceIntegrals

end Electromagnetism
