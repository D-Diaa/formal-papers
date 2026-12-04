module

public import PaperLib.Analysis.PDE.ElasticWave.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Set.Function
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.ContinuousOn
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Finite Propagation Speed and Uniqueness for Planar Elastic Waves

Backward light-cone energy estimates, finite speed of propagation, and uniqueness for the
two-dimensional isotropic linear elastic wave equation on `EuclideanSpace ℝ (Fin 2)` with shear
wave speed `a`, compressional wave speed `b`, and nonnegative spatial damping potential `V`.

## Main definitions

- `PaperLib.Elasticity.elasticWaveFluxInner`

## Main results

- `PaperLib.Elasticity.elasticWaveFluxInner_sos`, `PaperLib.Elasticity.abs_elasticWaveFlux_le`
- `PaperLib.Elasticity.integral_inner_elasticWaveSpatialOp_smul`
- `PaperLib.Elasticity.eq_zero_on_cone_of_eq_zero_on_ball`,
  `PaperLib.Elasticity.eqOn_uIcc_cone_of_eq_zero_on_ball`,
  `PaperLib.Elasticity.eq_zero_of_lt_norm`, `PaperLib.Elasticity.eq_zero_of_lt_norm_nonneg`,
  `PaperLib.Elasticity.eqOn_uIcc_of_eq_on_ball`,
  `PaperLib.Elasticity.eq_of_isSmoothElasticWaveCauchy`

## References

- L. C. Evans, *Partial Differential Equations*, 2nd ed., Graduate Studies in Mathematics 19,
  AMS, 2010, DOI:10.1090/gsm/019.
- M. Ainsworth et al., *Topics in Computational Wave Propagation*, Lecture Notes in Computational
  Science and Engineering, Springer, 2003, DOI:10.1007/978-3-642-55483-4.
- R. Weder, *Spectral and Scattering Theory for Wave Propagation in Perturbed Stratified Media*,
  Applied Mathematical Sciences, Springer, 1991, DOI:10.1007/978-1-4612-4430-1.
-/

public section

noncomputable section

namespace PaperLib.Elasticity

open _root_.Elasticity (vectorDiv vectorDiv_def vectorDiv_eq_sum_fderiv)
open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology
open scoped ContDiff Gradient InnerProductSpace Interval RealInnerProductSpace

local notation "E2" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Pointwise Cone-Flux Sum-of-Squares Inequality -/

section ConeFlux

/-- Pointwise isotropic elastic wave spatial energy flux inner product
`⟪a ^ 2 • fderiv ℝ u x nu + (b ^ 2 - a ^ 2) • vectorDiv u x • nu, v⟫_ℝ` along `nu`. -/
def elasticWaveFluxInner (a b : ℝ) (u : E2 → E2) (nu v x : E2) : ℝ :=
  ⟪a ^ 2 • fderiv ℝ u x nu + (b ^ 2 - a ^ 2) • vectorDiv u x • nu, v⟫_ℝ

theorem elasticWaveFluxInner_def (a b : ℝ) (u : E2 → E2) (nu v x : E2) :
    elasticWaveFluxInner a b u nu v x =
      ⟪a ^ 2 • fderiv ℝ u x nu + (b ^ 2 - a ^ 2) • vectorDiv u x • nu, v⟫_ℝ := by rfl

@[simp, grind =] theorem elasticWaveFluxInner_zero_left (a b : ℝ) (nu v x : E2) :
    elasticWaveFluxInner a b 0 nu v x = 0 := by simp [elasticWaveFluxInner]

@[simp, grind =] theorem elasticWaveFluxInner_zero_right (a b : ℝ) (u : E2 → E2) (nu x : E2) :
    elasticWaveFluxInner a b u nu 0 x = 0 := by simp [elasticWaveFluxInner]

@[simp, grind =] theorem elasticWaveFluxInner_zero_dir (a b : ℝ) (u : E2 → E2) (v x : E2) :
    elasticWaveFluxInner a b u 0 v x = 0 := by simp [elasticWaveFluxInner]

@[simp, grind =] theorem elasticWaveFluxInner_smul_dir (a b c : ℝ) (u : E2 → E2)
    (nu v x : E2) :
    elasticWaveFluxInner a b u (c • nu) v x = c * elasticWaveFluxInner a b u nu v x := by
  simp only [elasticWaveFluxInner, map_smul, smul_comm (a ^ 2) c, smul_comm (vectorDiv u x) c,
    smul_comm (b ^ 2 - a ^ 2) c, ← smul_add, real_inner_smul_left]

@[simp, grind =] theorem elasticWaveFluxInner_neg_dir (a b : ℝ) (u : E2 → E2) (nu v x : E2) :
    elasticWaveFluxInner a b u (-nu) v x = -elasticWaveFluxInner a b u nu v x := by
  rw [← neg_one_smul ℝ nu, elasticWaveFluxInner_smul_dir]; ring

private lemma inner_fin2 (u v : E2) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [RCLike.inner_apply, mul_comm]

private lemma norm_sq_fin2 (v : E2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin2, sq, sq]

private lemma eq_sum_single_fin2 (z : E2) :
    z = z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      z 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp

private lemma differentiableAt_proj_fin2 {u : E2 → E2} {x : E2}
    (hu : DifferentiableAt ℝ u x) (i : Fin 2) : DifferentiableAt ℝ (fun y ↦ u y i) x :=
  ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).differentiableAt

private lemma fderiv_proj_apply_fin2 {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x)
    (i : Fin 2) (v : E2) : fderiv ℝ (fun y ↦ u y i) x v = (fderiv ℝ u x v) i :=
  DFunLike.congr_fun ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hu.hasFDerivAt).fderiv v

private lemma gradient_proj_apply_fin2 {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x)
    (i j : Fin 2) :
    ∇ (fun y ↦ u y i) x j = (fderiv ℝ u x (EuclideanSpace.single j (1 : ℝ))) i := by
  have hj : ∇ (fun y ↦ u y i) x j = ⟪∇ (fun y ↦ u y i) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ := by
    rw [inner_fin2]; fin_cases j <;> simp
  rw [hj, inner_gradient_left, fderiv_proj_apply_fin2 hu]

private lemma fderiv_inner_fin2 {u : E2 → E2} {x : E2} (z w : E2) :
    ⟪fderiv ℝ u x z, w⟫_ℝ =
      ((fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ))) 0 * z 0 +
        (fderiv ℝ u x (EuclideanSpace.single 1 (1 : ℝ))) 0 * z 1) * w 0 +
      ((fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ))) 1 * z 0 +
        (fderiv ℝ u x (EuclideanSpace.single 1 (1 : ℝ))) 1 * z 1) * w 1 := by
  conv_lhs => rw [eq_sum_single_fin2 z]
  simp only [map_add, map_smul, inner_fin2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

private lemma vectorDiv_fin2 {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x) :
    vectorDiv u x = (fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ))) 0 +
      (fderiv ℝ u x (EuclideanSpace.single 1 (1 : ℝ))) 1 := by
  rw [vectorDiv_eq_sum_fderiv hu, Fin.sum_univ_two,
    fderiv_proj_apply_fin2 hu 0, fderiv_proj_apply_fin2 hu 1]

private lemma gradNormSq_fin2 {u : E2 → E2} {x : E2} (hu : DifferentiableAt ℝ u x) :
    gradNormSq u x = (fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ))) 0 ^ 2 +
      (fderiv ℝ u x (EuclideanSpace.single 1 (1 : ℝ))) 0 ^ 2 +
      (fderiv ℝ u x (EuclideanSpace.single 0 (1 : ℝ))) 1 ^ 2 +
      (fderiv ℝ u x (EuclideanSpace.single 1 (1 : ℝ))) 1 ^ 2 := by
  rw [gradNormSq_def, Fin.sum_univ_two, norm_sq_fin2, norm_sq_fin2,
    gradient_proj_apply_fin2 hu 0 0, gradient_proj_apply_fin2 hu 0 1,
    gradient_proj_apply_fin2 hu 1 0, gradient_proj_apply_fin2 hu 1 1]; ring

private lemma flux_sos_poly (a b nu0 nu1 v0 v1 J00 J01 J10 J11 σ : ℝ)
    (hnu : nu0 ^ 2 + nu1 ^ 2 = 1) (hσ : σ ^ 2 = 1) :
    b * (b * (v0 ^ 2 + v1 ^ 2 + a ^ 2 * (J00 ^ 2 + J01 ^ 2 + J10 ^ 2 + J11 ^ 2) +
        (b ^ 2 - a ^ 2) * (J00 + J11) ^ 2) +
      2 * σ * (a ^ 2 * ((J00 * nu0 + J01 * nu1) * v0 + (J10 * nu0 + J11 * nu1) * v1) +
        (b ^ 2 - a ^ 2) * (J00 + J11) * (nu0 * v0 + nu1 * v1))) =
    (b * (v0 * nu0 + v1 * nu1) + σ * (b ^ 2 * (nu0 * (J00 * nu0 + J01 * nu1) +
      nu1 * (J10 * nu0 + J11 * nu1)) + (b ^ 2 - a ^ 2) *
      ((-nu1) * (J00 * (-nu1) + J01 * nu0) + nu0 * (J10 * (-nu1) + J11 * nu0)))) ^ 2 +
    (b * (v0 * (-nu1) + v1 * nu0) + σ * a ^ 2 *
      ((-nu1) * (J00 * nu0 + J01 * nu1) + nu0 * (J10 * nu0 + J11 * nu1))) ^ 2 +
    b ^ 2 * a ^ 2 * (nu0 * (J00 * (-nu1) + J01 * nu0) + nu1 * (J10 * (-nu1) + J11 * nu0)) ^ 2 +
    a ^ 2 * (b ^ 2 - a ^ 2) *
      ((-nu1) * (J00 * nu0 + J01 * nu1) + nu0 * (J10 * nu0 + J11 * nu1)) ^ 2 +
    a ^ 2 * (2 * b ^ 2 - a ^ 2) *
      ((-nu1) * (J00 * (-nu1) + J01 * nu0) + nu0 * (J10 * (-nu1) + J11 * nu0)) ^ 2 := by
  set vN := v0 * nu0 + v1 * nu1; set vT := v0 * (-nu1) + v1 * nu0
  set aNN := nu0 * (J00 * nu0 + J01 * nu1) + nu1 * (J10 * nu0 + J11 * nu1)
  set aTN := (-nu1) * (J00 * nu0 + J01 * nu1) + nu0 * (J10 * nu0 + J11 * nu1)
  set aNT := nu0 * (J00 * (-nu1) + J01 * nu0) + nu1 * (J10 * (-nu1) + J11 * nu0)
  set aTT := (-nu1) * (J00 * (-nu1) + J01 * nu0) + nu0 * (J10 * (-nu1) + J11 * nu0)
  have hv : v0 ^ 2 + v1 ^ 2 = vN ^ 2 + vT ^ 2 := by rw [← mul_one (v0 ^ 2 + v1 ^ 2), ← hnu]; ring
  have htr : J00 + J11 = aNN + aTT := by rw [← mul_one (J00 + J11), ← hnu]; ring
  have hfrob : J00 ^ 2 + J01 ^ 2 + J10 ^ 2 + J11 ^ 2 = aNN ^ 2 + aTN ^ 2 + aNT ^ 2 + aTT ^ 2 := by
    rw [← mul_one (J00 ^ 2 + J01 ^ 2 + J10 ^ 2 + J11 ^ 2), ← one_pow 2, ← hnu]; ring
  have hcross :
      (J00 * nu0 + J01 * nu1) * v0 + (J10 * nu0 + J11 * nu1) * v1 = vN * aNN + vT * aTN := by
    rw [← mul_one ((J00 * nu0 + J01 * nu1) * v0 + (J10 * nu0 + J11 * nu1) * v1), ← hnu]; ring
  rw [hv, hfrob, hcross, show nu0 * v0 + nu1 * v1 = vN by ring, htr]
  calc b * (b * (vN ^ 2 + vT ^ 2 + a ^ 2 * (aNN ^ 2 + aTN ^ 2 + aNT ^ 2 + aTT ^ 2) +
          (b ^ 2 - a ^ 2) * (aNN + aTT) ^ 2) +
        2 * σ * (a ^ 2 * (vN * aNN + vT * aTN) + (b ^ 2 - a ^ 2) * (aNN + aTT) * vN))
      = (b * vN) ^ 2 + 2 * b * σ * vN * (b ^ 2 * aNN + (b ^ 2 - a ^ 2) * aTT) +
        1 * (b ^ 2 * aNN + (b ^ 2 - a ^ 2) * aTT) ^ 2 +
        ((b * vT) ^ 2 + 2 * b * σ * vT * (a ^ 2 * aTN) + 1 * (a ^ 2 * aTN) ^ 2) +
        b ^ 2 * a ^ 2 * aNT ^ 2 + a ^ 2 * (b ^ 2 - a ^ 2) * aTN ^ 2 +
        a ^ 2 * (2 * b ^ 2 - a ^ 2) * aTT ^ 2 := by ring
    _ = (b * vN) ^ 2 + 2 * b * σ * vN * (b ^ 2 * aNN + (b ^ 2 - a ^ 2) * aTT) +
        σ ^ 2 * (b ^ 2 * aNN + (b ^ 2 - a ^ 2) * aTT) ^ 2 +
        ((b * vT) ^ 2 + 2 * b * σ * vT * (a ^ 2 * aTN) + σ ^ 2 * (a ^ 2 * aTN) ^ 2) +
        b ^ 2 * a ^ 2 * aNT ^ 2 + a ^ 2 * (b ^ 2 - a ^ 2) * aTN ^ 2 +
        a ^ 2 * (2 * b ^ 2 - a ^ 2) * aTT ^ 2 := by rw [hσ]
    _ = (b * vN + σ * (b ^ 2 * aNN + (b ^ 2 - a ^ 2) * aTT)) ^ 2 +
        (b * vT + σ * a ^ 2 * aTN) ^ 2 + b ^ 2 * a ^ 2 * aNT ^ 2 +
        a ^ 2 * (b ^ 2 - a ^ 2) * aTN ^ 2 + a ^ 2 * (2 * b ^ 2 - a ^ 2) * aTT ^ 2 := by ring

/-- Exact five-term sum-of-squares decomposition for `b * elasticEnergyDensity ± flux` along
any unit vector `nu` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem elasticWaveFluxInner_sos (a b σ : ℝ) {u : E2 → E2} {nu v x : E2}
    (hnu : ‖nu‖ = 1) (hu : DifferentiableAt ℝ u x) (hσ : σ ^ 2 = 1) :
    let tau : E2 := !₂[-nu 1, nu 0]
    2 * b * (b * elasticEnergyDensity a b u (fun _ ↦ v) x +
        σ * elasticWaveFluxInner a b u nu v x) =
      (b * ⟪v, nu⟫_ℝ + σ * (b ^ 2 * ⟪fderiv ℝ u x nu, nu⟫_ℝ +
        (b ^ 2 - a ^ 2) * ⟪fderiv ℝ u x tau, tau⟫_ℝ)) ^ 2 +
      (b * ⟪v, tau⟫_ℝ + σ * a ^ 2 * ⟪fderiv ℝ u x nu, tau⟫_ℝ) ^ 2 +
      b ^ 2 * a ^ 2 * ⟪fderiv ℝ u x tau, nu⟫_ℝ ^ 2 +
      a ^ 2 * (b ^ 2 - a ^ 2) * ⟪fderiv ℝ u x nu, tau⟫_ℝ ^ 2 +
      a ^ 2 * (2 * b ^ 2 - a ^ 2) * ⟪fderiv ℝ u x tau, tau⟫_ℝ ^ 2 := by
  intro tau
  have hnu_sq : nu 0 ^ 2 + nu 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hnu; rw [norm_sq_fin2, one_pow] at h; exact h
  have htau0 : tau 0 = -nu 1 := rfl; have htau1 : tau 1 = nu 0 := rfl
  rw [elasticEnergyDensity_def, elasticWaveFluxInner_def, inner_add_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    norm_sq_fin2, gradNormSq_fin2 hu, vectorDiv_fin2 hu,
    fderiv_inner_fin2 nu v, inner_fin2 nu v, inner_fin2 v nu, inner_fin2 v tau,
    fderiv_inner_fin2 nu nu, fderiv_inner_fin2 tau tau,
    fderiv_inner_fin2 nu tau, fderiv_inner_fin2 tau nu, htau0, htau1]
  calc _ = _ := by ring
    _ = _ := flux_sos_poly a b (nu 0) (nu 1) (v 0) (v 1)
        ((fderiv ℝ u x (EuclideanSpace.single 0 1)) 0)
        ((fderiv ℝ u x (EuclideanSpace.single 1 1)) 0)
        ((fderiv ℝ u x (EuclideanSpace.single 0 1)) 1)
        ((fderiv ℝ u x (EuclideanSpace.single 1 1)) 1) σ hnu_sq hσ
    _ = _ := by ring

/-- **Pointwise cone-flux bound.** For `0 < a ≤ b` and any unit vector `nu` (`‖nu‖ = 1`),
`|elasticWaveFluxInner a b u nu v x| ≤ b * elasticEnergyDensity a b u (fun _ ↦ v) x`. -/
theorem abs_elasticWaveFlux_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {u : E2 → E2} {nu v x : E2} (hnu : ‖nu‖ = 1) (hu : DifferentiableAt ℝ u x) :
    |elasticWaveFluxInner a b u nu v x| ≤ b * elasticEnergyDensity a b u (fun _ ↦ v) x := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hba : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
  have h2ba : 0 ≤ 2 * b ^ 2 - a ^ 2 := by nlinarith
  have hsign : ∀ σ : ℝ, σ ^ 2 = 1 →
      0 ≤ b * elasticEnergyDensity a b u (fun _ ↦ v) x +
        σ * elasticWaveFluxInner a b u nu v x := fun σ hσ ↦ by
    have hmul : 0 ≤ 2 * b * (b * elasticEnergyDensity a b u (fun _ ↦ v) x +
        σ * elasticWaveFluxInner a b u nu v x) := by
      rw [elasticWaveFluxInner_sos a b σ hnu hu hσ]; positivity
    exact nonneg_of_mul_nonneg_right hmul (by positivity)
  have hpos := hsign 1 (one_pow 2); have hneg := hsign (-1) (by ring)
  rw [one_mul] at hpos; rw [neg_one_mul] at hneg; exact abs_le.mpr ⟨by linarith, by linarith⟩

end ConeFlux

/-! ### 2. Localized Green Identity -/

section LocalizedGreen

private lemma gradInner_smul_right_fun {u w : E2 → E2} {χ : E2 → ℝ} {x : E2}
    (hu : DifferentiableAt ℝ u x) (hw : DifferentiableAt ℝ w x) (hχ : DifferentiableAt ℝ χ x) :
    gradInner u (fun y ↦ χ y • w y) x =
      χ x * gradInner u w x + ⟪fderiv ℝ u x (∇ χ x), w x⟫_ℝ := by
  rw [gradInner_def, gradInner_def, Fin.sum_univ_two, Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2, ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ (χ y • w y) i) x⟫_ℝ =
      χ x * ⟪∇ (fun y ↦ u y i) x, ∇ (fun y ↦ w y i) x⟫_ℝ +
        w x i * ⟪∇ (fun y ↦ u y i) x, ∇ χ x⟫_ℝ := fun i ↦ by
    have hprod : HasFDerivAt (fun y ↦ χ y * w y i)
        (χ x • fderiv ℝ (fun y ↦ w y i) x + w x i • fderiv ℝ χ x) x :=
      (hχ.hasFDerivAt.mul (differentiableAt_proj_fin2 hw i).hasFDerivAt).congr_fderiv
        (by ext v; simp [add_comm])
    have hgrad : ∇ (fun y ↦ (χ y • w y) i) x = χ x • ∇ (fun y ↦ w y i) x + w x i • ∇ χ x := by
      change (toDual ℝ E2).symm (fderiv ℝ (fun y ↦ χ y * w y i) x) = _
      rw [hprod.fderiv, map_add, map_smul, map_smul]; rfl
    rw [hgrad, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  rw [hterm 0, hterm 1]
  have h0 : ⟪∇ (fun y ↦ u y 0) x, ∇ χ x⟫_ℝ = (fderiv ℝ u x (∇ χ x)) 0 := by
    rw [inner_gradient_left, fderiv_proj_apply_fin2 hu 0]
  have h1 : ⟪∇ (fun y ↦ u y 1) x, ∇ χ x⟫_ℝ = (fderiv ℝ u x (∇ χ x)) 1 := by
    rw [inner_gradient_left, fderiv_proj_apply_fin2 hu 1]
  have hcross : w x 0 * (fderiv ℝ u x (∇ χ x)) 0 + w x 1 * (fderiv ℝ u x (∇ χ x)) 1 =
      ⟪fderiv ℝ u x (∇ χ x), w x⟫_ℝ := by rw [inner_fin2]; ring
  rw [h0, h1]; linear_combination hcross

private lemma vectorDiv_smul_fun {w : E2 → E2} {χ : E2 → ℝ} {x : E2}
    (hw : DifferentiableAt ℝ w x) (hχ : DifferentiableAt ℝ χ x) :
    vectorDiv (fun y ↦ χ y • w y) x = χ x * vectorDiv w x + ⟪∇ χ x, w x⟫_ℝ := by
  have hsmul : (fun y ↦ χ y • w y) = χ • w := rfl
  rw [hsmul, vectorDiv_eq_sum_fderiv (hχ.smul hw), vectorDiv_eq_sum_fderiv hw,
    Fin.sum_univ_two, Fin.sum_univ_two]
  have hterm : ∀ i : Fin 2, fderiv ℝ (fun y ↦ (χ • w) y i) x (EuclideanSpace.single i (1 : ℝ)) =
      χ x * fderiv ℝ (fun y ↦ w y i) x (EuclideanSpace.single i (1 : ℝ)) +
        (∇ χ x) i * w x i := fun i ↦ by
    have hprod : HasFDerivAt (fun y ↦ χ y * w y i)
        (χ x • fderiv ℝ (fun y ↦ w y i) x + w x i • fderiv ℝ χ x) x :=
      (hχ.hasFDerivAt.mul (differentiableAt_proj_fin2 hw i).hasFDerivAt).congr_fderiv
        (by ext v; simp [add_comm])
    have hgrad : fderiv ℝ χ x (EuclideanSpace.single i (1 : ℝ)) = (∇ χ x) i := by
      rw [← inner_gradient_left, inner_fin2]; fin_cases i <;> simp
    rw [show (fun y ↦ (χ • w) y i) = fun y ↦ χ y * w y i from rfl, hprod.fderiv]
    simp [hgrad, mul_comm]
  rw [hterm 0, hterm 1, inner_fin2]; ring

private lemma continuous_gradInner {u w : E2 → E2} (hu : ContDiff ℝ 1 u) (hw : ContDiff ℝ 1 w) :
    Continuous (gradInner u w) := by
  have hiu : ∀ i : Fin 2, Continuous (gradient (fun y ↦ u y i)) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hu).continuous_gradient one_ne_zero
  have hiw : ∀ i : Fin 2, Continuous (gradient (fun y ↦ w y i)) := fun i ↦
    ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hw).continuous_gradient one_ne_zero
  have heq : gradInner u w = fun x ↦ ⟪∇ (fun y ↦ u y 0) x, ∇ (fun y ↦ w y 0) x⟫_ℝ +
      ⟪∇ (fun y ↦ u y 1) x, ∇ (fun y ↦ w y 1) x⟫_ℝ := by ext x; rw [gradInner_def, Fin.sum_univ_two]
  rw [heq]; exact ((hiu 0).inner (hiw 0)).add ((hiu 1).inner (hiw 1))

private lemma continuous_vectorDiv {v : E2 → E2} (hv : ContDiff ℝ 1 v) :
    Continuous (vectorDiv v) := by
  have hiv : ∀ i : Fin 2, Continuous
      (fun y ↦ fderiv ℝ (fun z ↦ v z i) y (EuclideanSpace.single i (1 : ℝ))) := fun i ↦
    (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hv).continuous_fderiv
      one_ne_zero).clm_apply continuous_const
  have heq : vectorDiv v = fun y ↦
      fderiv ℝ (fun z ↦ v z 0) y (EuclideanSpace.single 0 (1 : ℝ)) +
        fderiv ℝ (fun z ↦ v z 1) y (EuclideanSpace.single 1 (1 : ℝ)) := by
    ext y; rw [vectorDiv_eq_sum_fderiv (hv.differentiable one_ne_zero y), Fin.sum_univ_two]
  rw [heq]; exact (hiv 0).add (hiv 1)

/-- **Localized Green identity** for `elasticWaveSpatialOp a b` against a compactly supported
`C¹` scalar cutoff `χ`. -/
theorem integral_inner_elasticWaveSpatialOp_smul (a b : ℝ) {u w : E2 → E2} {χ : E2 → ℝ}
    (hu : ContDiff ℝ 2 u) (hw : ContDiff ℝ 1 w) (hχ : ContDiff ℝ 1 χ)
    (hχc : HasCompactSupport χ) :
    ∫ x, ⟪elasticWaveSpatialOp a b u x, χ x • w x⟫_ℝ =
      -(∫ x, χ x * (a ^ 2 * gradInner u w x +
          (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv w x)) -
        ∫ x, ⟪a ^ 2 • fderiv ℝ u x (∇ χ x) + (b ^ 2 - a ^ 2) • vectorDiv u x • ∇ χ x,
          w x⟫_ℝ := by
  let wCut : E2 → E2 := χ • w
  have hgreen := integral_inner_elasticWaveSpatialOp_eq a b hu (hχ.smul hw) hχc.smul_right
  have hu_diff := hu.differentiable (by norm_num)
  have hw_diff := hw.differentiable one_ne_zero
  have hχ_diff := hχ.differentiable one_ne_zero
  let f₁ : E2 → ℝ := fun x ↦
    χ x * (a ^ 2 * gradInner u w x + (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv w x)
  let f₂ : E2 → ℝ := fun x ↦
    ⟪a ^ 2 • fderiv ℝ u x (∇ χ x) + (b ^ 2 - a ^ 2) • vectorDiv u x • ∇ χ x, w x⟫_ℝ
  have hf₁_int : Integrable f₁ volume :=
    (hχ.continuous.mul ((continuous_const.mul (continuous_gradInner (hu.of_le one_le_two) hw)).add
      ((continuous_const.mul (continuous_vectorDiv (hu.of_le one_le_two))).mul
        (continuous_vectorDiv hw)))).integrable_of_hasCompactSupport hχc.mul_right
  have hf₂_int : Integrable f₂ volume := by
    have hGradChi : Continuous (gradient χ) := hχ.continuous_gradient one_ne_zero
    have hcont : Continuous f₂ :=
      (((continuous_const (y := a ^ 2)).smul ((hu.of_le one_le_two).continuous_fderiv
        one_ne_zero |>.clm_apply hGradChi)).add
        ((continuous_const (y := b ^ 2 - a ^ 2)).smul
          ((continuous_vectorDiv (hu.of_le one_le_two)).smul hGradChi))).inner hw.continuous
    refine hcont.integrable_of_hasCompactSupport (hχc.mono' fun x hx ↦ ?_)
    by_contra hxn; apply hx
    have h0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
    have hgrad0 : ∇ χ x = 0 := by rw [gradient, h0.fderiv_eq]; simp
    simp [f₂, hgrad0]
  have hpt : (fun x ↦ a ^ 2 * gradInner u wCut x +
      (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv wCut x) = fun x ↦ f₁ x + f₂ x := by
    ext x
    change a ^ 2 * gradInner u (fun y ↦ χ y • w y) x +
      (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv (fun y ↦ χ y • w y) x = f₁ x + f₂ x
    rw [gradInner_smul_right_fun (hu_diff x) (hw_diff x) (hχ_diff x),
      vectorDiv_smul_fun (hw_diff x) (hχ_diff x)]
    dsimp only [f₁, f₂]
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left]; ring
  have hgreen' : ∫ x, ⟪elasticWaveSpatialOp a b u x, χ x • w x⟫_ℝ =
      -∫ x, (a ^ 2 * gradInner u wCut x +
        (b ^ 2 - a ^ 2) * vectorDiv u x * vectorDiv wCut x) := hgreen
  rw [hgreen', hpt, integral_add hf₁_int hf₂_int, neg_add, ← sub_eq_add_neg]

end LocalizedGreen

private lemma integrable_of_continuous_support_closedBall {f : E2 → ℝ} (hf : Continuous f)
    (x₀ : E2) (R : ℝ) (hsupp : ∀ x ∉ Metric.closedBall x₀ R, f x = 0) : Integrable f volume :=
  hf.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ R) fun x hx ↦
      by_contra fun h ↦ hx (hsupp x h))

private lemma continuousOn_integral_Icc_of_support {f : ℝ → E2 → ℝ}
    (hf : Continuous (Function.uncurry f)) {t R : ℝ}
    (hsupp : ∀ s ∈ Icc 0 t, ∀ x ∉ Metric.closedBall (0 : E2) R, f s x = 0) :
    ContinuousOn (fun s ↦ ∫ x, f s x) (Icc 0 t) := by
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := 0) (b := t)).prod
    (isCompact_closedBall (0 : E2) R)).exists_bound_of_continuousOn hf.continuousOn
  let bound : E2 → ℝ := (Metric.closedBall (0 : E2) R).indicator (fun _ ↦ max M 0)
  have hbound_int : Integrable bound volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (integrableOn_const (hs := measure_closedBall_lt_top.ne))
  refine continuousOn_of_dominated (bound := bound)
    (fun s _ ↦ (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun s hs ↦ Filter.Eventually.of_forall fun x ↦ ?_) hbound_int
    (Filter.Eventually.of_forall fun x ↦
      (hf.comp (continuous_id.prodMk continuous_const)).continuousOn)
  by_cases hx : x ∈ Metric.closedBall (0 : E2) R
  · exact (Real.norm_eq_abs (f s x) ▸ hM (s, x) ⟨hs, hx⟩).trans (le_max_left M 0) |>.trans_eq
      (by simp [bound, hx])
  · rw [hsupp s hs x hx, norm_zero]; simp [bound, hx]

/-! ### 3. Backward Light-Cone Vanishing, Finite Speed of Propagation, and Uniqueness -/

section ConeAndUniqueness

private noncomputable def coneTimeClamp (b t₁ r₀ s : ℝ) : ℝ :=
  t₁ - (t₁ - s) * (1 - Real.smoothTransition ((s - t₁) / (r₀ / (4 * b))))

private noncomputable def coneRadius (b t₁ r₀ s : ℝ) : ℝ :=
  b * (t₁ - coneTimeClamp b t₁ r₀ s) + r₀

private noncomputable def coneCutoff (b t₁ r₀ : ℝ) (x₀ : E2) (s : ℝ) (x : E2) : ℝ :=
  Real.smoothTransition ((coneRadius b t₁ r₀ s - ‖x - x₀‖) / (r₀ / 4))

private lemma contDiff_coneTimeClamp {b t₁ r₀ : ℝ} :
    ContDiff ℝ ∞ (coneTimeClamp b t₁ r₀) := by unfold coneTimeClamp; fun_prop

private lemma coneTimeClamp_eq_of_le {b t₁ r₀ s : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀)
    (hs : s ≤ t₁) : coneTimeClamp b t₁ r₀ s = s := by
  have hη : 0 < r₀ / (4 * b) := by positivity
  simp [coneTimeClamp, Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hs) hη.le)]

private lemma coneTimeClamp_sub_le {b t₁ r₀ : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀) (s : ℝ) :
    coneTimeClamp b t₁ r₀ s - t₁ ≤ r₀ / (4 * b) := by
  set η := r₀ / (4 * b); have hη : 0 < η := by positivity
  rcases le_or_gt s t₁ with hs | _
  · rw [coneTimeClamp_eq_of_le hb hr₀ hs]; linarith
  · rcases le_or_gt s (t₁ + η) with hsη | hsη
    · have h0 := sub_nonneg.mpr (Real.smoothTransition.le_one ((s - t₁) / η))
      have h1 := sub_le_self (1 : ℝ) (Real.smoothTransition.nonneg ((s - t₁) / η))
      calc coneTimeClamp b t₁ r₀ s - t₁
          = (s - t₁) * (1 - Real.smoothTransition ((s - t₁) / η)) := by
            simp only [coneTimeClamp]; ring
        _ ≤ η * 1 := mul_le_mul (by linarith) h1 h0 hη.le
        _ = η := mul_one _
    · have hge : 1 ≤ (s - t₁) / η := (one_le_div hη).mpr (by linarith)
      simp [coneTimeClamp, η, Real.smoothTransition.one_of_one_le hge, hη.le]

private lemma coneTimeClamp_ge_of_gt {b t₁ r₀ : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀)
    {s : ℝ} (hs : -1 < s) (ht₁ : 0 < t₁) : -1 < coneTimeClamp b t₁ r₀ s := by
  rcases le_or_gt s t₁ with hst | hst
  · rwa [coneTimeClamp_eq_of_le hb hr₀ hst]
  · have h0 := sub_nonneg.mpr (Real.smoothTransition.le_one ((s - t₁) / (r₀ / (4 * b))))
    have hge : t₁ ≤ coneTimeClamp b t₁ r₀ s := by
      calc t₁ = t₁ + 0 := (add_zero _).symm
        _ ≤ t₁ + (s - t₁) * (1 - Real.smoothTransition ((s - t₁) / (r₀ / (4 * b)))) :=
          add_le_add_right (mul_nonneg (sub_pos.mpr hst).le h0) t₁
        _ = coneTimeClamp b t₁ r₀ s := by simp only [coneTimeClamp]; ring
    linarith

private lemma contDiff_coneCutoff {b t₁ r₀ : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀) (x₀ : E2) :
    ContDiff ℝ ∞ (Function.uncurry (coneCutoff b t₁ r₀ x₀)) := by
  set δ := r₀ / 4; have hδ : 0 < δ := by positivity
  have hR_cd : ContDiff ℝ ∞ (coneRadius b t₁ r₀) :=
    (contDiff_const.mul (contDiff_const.sub contDiff_coneTimeClamp)).add contDiff_const
  have hR_ge : ∀ s : ℝ, (3 / 4 : ℝ) * r₀ ≤ coneRadius b t₁ r₀ s := fun s ↦ by
    have h1 : -(r₀ / (4 * b)) ≤ t₁ - coneTimeClamp b t₁ r₀ s := by
      linarith [coneTimeClamp_sub_le (t₁ := t₁) hb hr₀ s]
    have h2 : -(r₀ / 4) ≤ b * (t₁ - coneTimeClamp b t₁ r₀ s) := by
      have hb0 : b ≠ 0 := hb.ne'
      calc -(r₀ / 4) = b * (-(r₀ / (4 * b))) := by field_simp
        _ ≤ b * (t₁ - coneTimeClamp b t₁ r₀ s) := mul_le_mul_of_nonneg_left h1 hb.le
    rw [coneRadius]; linarith
  rw [contDiff_iff_contDiffAt]; rintro ⟨t, x⟩
  rcases lt_or_ge ‖x - x₀‖ (r₀ / 2) with hx | hx
  · have hopen := (isOpen_univ (X := ℝ)).prod (Metric.isOpen_ball (x := x₀) (ε := r₀ / 2))
    have hev : Function.uncurry (coneCutoff b t₁ r₀ x₀) =ᶠ[𝓝 (t, x)] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hopen.mem_nhds ⟨Set.mem_univ t,
        Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hx)⟩] with ⟨s, y⟩ ⟨_, hy⟩
      rw [Metric.mem_ball, dist_eq_norm] at hy
      exact Real.smoothTransition.one_of_one_le
        ((one_le_div hδ).mpr (by have hRs := hR_ge s; dsimp only [δ]; linarith))
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hne : x - x₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let g : ℝ × E2 → ℝ := fun q ↦ ⟪q.2 - x₀, q.2 - x₀⟫_ℝ
    have hg_cd : ContDiff ℝ ∞ g :=
      ((contDiff_snd (E := ℝ) (F := E2)).sub contDiff_const).inner ℝ
        ((contDiff_snd (E := ℝ) (F := E2)).sub contDiff_const)
    have hg_ne : g (t, x) ≠ 0 := by
      dsimp only [g]; rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have hnorm_cd : ContDiffAt ℝ ∞ (fun q : ℝ × E2 ↦ ‖q.2 - x₀‖) (t, x) := by
      rw [show (fun q : ℝ × E2 ↦ ‖q.2 - x₀‖) = fun q ↦ Real.sqrt (g q) from
        funext fun q ↦ norm_eq_sqrt_real_inner (q.2 - x₀)]
      exact (Real.contDiffAt_sqrt hg_ne).comp (t, x) hg_cd.contDiffAt
    exact Real.smoothTransition.contDiff.contDiffAt.comp (t, x)
      (((hR_cd.contDiffAt.comp (t, x) contDiffAt_fst).sub hnorm_cd).div_const δ)

private lemma hasFDerivAt_norm_sub {x x₀ : E2} (hne : x - x₀ ≠ 0) :
    HasFDerivAt (fun y : E2 ↦ ‖y - x₀‖) (toDual ℝ E2 (‖x - x₀‖⁻¹ • (x - x₀))) x := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) (E := E2) x).sub_const x₀
  have hsq : HasFDerivAt (fun y : E2 ↦ ⟪y - x₀, y - x₀⟫_ℝ)
      (toDual ℝ E2 ((2 : ℝ) • (x - x₀))) x := by
    refine (hsub.inner ℝ hsub).congr_fderiv ?_; ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_id', id_eq, fderivInnerCLM_apply, toDual_apply_apply]
    rw [real_inner_comm (x - x₀) v, two_smul, inner_add_left]
  have hg_ne : ⟪x - x₀, x - x₀⟫_ℝ ≠ 0 := by
    rw [real_inner_self_eq_norm_sq]; exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hsqrt := ((Real.hasDerivAt_sqrt hg_ne).comp_hasFDerivAt x hsq).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun y ↦ norm_eq_sqrt_real_inner (y - x₀))
  refine hsqrt.congr_fderiv ?_; ext v
  have : 0 < ‖x - x₀‖ := norm_pos_iff.mpr hne
  have hsq_eq : Real.sqrt ⟪x - x₀, x - x₀⟫_ℝ = ‖x - x₀‖ := (norm_eq_sqrt_real_inner (x - x₀)).symm
  simp only [smul_apply, toDual_apply_apply, real_inner_smul_left, smul_eq_mul, hsq_eq]; field_simp

private lemma coneRadius_hasDerivAt {b t₁ r₀ t : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀) (ht : t < t₁) :
    HasDerivAt (coneRadius b t₁ r₀) (-b) t := by
  have hev : coneRadius b t₁ r₀ =ᶠ[𝓝 t] fun r ↦ b * (t₁ - r) + r₀ := by
    filter_upwards [Iio_mem_nhds ht] with r hr
    simp only [coneRadius, coneTimeClamp_eq_of_le hb hr₀ (le_of_lt hr)]
  exact HasDerivAt.congr_of_eventuallyEq
    (by simpa using ((hasDerivAt_const t t₁).sub (hasDerivAt_id t)).const_mul b |>.add_const r₀)
    hev

private lemma coneCutoff_flux_nonpos {a b r₀ t₁ t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr₀ : 0 < r₀) (ht : t ∈ Ioo 0 t₁) {x₀ x : E2} {u : E2 → E2} (hu : ContDiff ℝ 2 u)
    (w : E2) :
    deriv (fun r ↦ coneCutoff b t₁ r₀ x₀ r x) t * elasticEnergyDensity a b u (fun _ ↦ w) x -
      ⟪a ^ 2 • fderiv ℝ u x (∇ (coneCutoff b t₁ r₀ x₀ t) x) +
        (b ^ 2 - a ^ 2) • vectorDiv u x • ∇ (coneCutoff b t₁ r₀ x₀ t) x, w⟫_ℝ ≤ 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  set δ := r₀ / 4; have hδ : 0 < δ := by positivity
  set R := coneRadius b t₁ r₀; set χ := coneCutoff b t₁ r₀ x₀
  have hχ_deriv : deriv (fun r ↦ χ r x) t =
      -(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) * b := by
    simp only [χ, coneCutoff]
    rw [(((coneRadius_hasDerivAt hb hr₀ ht.2).sub_const ‖x - x₀‖).div_const
      δ).smoothTransition.deriv]
    ring
  rcases lt_or_ge ‖x - x₀‖ (r₀ / 2) with hx | hx
  · have hRt : R t = b * (t₁ - t) + r₀ := by
      simp only [R, coneRadius, coneTimeClamp_eq_of_le hb hr₀ ht.2.le]
    have hgt1 : 1 < (R t - ‖x - x₀‖) / δ := by
      rw [one_lt_div hδ, hRt]; dsimp only [δ]; nlinarith [ht.2]
    have hT1_0 : deriv (fun r ↦ χ r x) t = 0 := by
      rw [hχ_deriv, Real.smoothTransition.deriv_of_one_lt hgt1]; simp
    have hgrad0 : ∇ (χ t) x = 0 := by
      have hev : χ t =ᶠ[𝓝 x] fun _ ↦ (1 : ℝ) := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        rw [Metric.mem_ball, dist_eq_norm] at hy
        exact Real.smoothTransition.one_of_one_le
          ((one_le_div hδ).mpr (by
            change δ ≤ R t - ‖y - x₀‖; rw [hRt]; dsimp only [δ]; nlinarith [ht.2]))
      rw [gradient, hev.fderiv_eq]; simp
    simp [hT1_0, hgrad0]
  · have hne : x - x₀ ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    let nu : E2 := ‖x - x₀‖⁻¹ • (x - x₀)
    have hnu_norm : ‖nu‖ = 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hne)]
    have hgrad_eq : ∇ (χ t) x =
        -(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) • nu := by
      have hsub' := (hasFDerivAt_const (R t) x).sub (hasFDerivAt_norm_sub hne)
      have harg : HasFDerivAt (fun y ↦ (R t - ‖y - x₀‖) / δ)
          ((-δ⁻¹) • (toDual ℝ E2 nu : E2 →L[ℝ] ℝ)) x := by
        refine (hsub'.mul_const δ⁻¹).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm) |>.congr_fderiv ?_
        ext v; simp [nu]
      simp only [χ]
      change (toDual ℝ E2).symm
        (fderiv ℝ (fun y ↦ Real.smoothTransition ((R t - ‖y - x₀‖) / δ)) x) = _
      rw [harg.smoothTransition.fderiv, smul_smul, map_smul, LinearIsometryEquiv.symm_apply_apply]
      congr 1; ring
    have hT4_eq : -⟪a ^ 2 • fderiv ℝ u x (∇ (χ t) x) +
        (b ^ 2 - a ^ 2) • vectorDiv u x • ∇ (χ t) x, w⟫_ℝ =
        (δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) *
          elasticWaveFluxInner a b u nu w x := by
      rw [hgrad_eq]
      have hlin : fderiv ℝ u x
          (-(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) • nu) =
          -(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) • fderiv ℝ u x nu :=
        (fderiv ℝ u x).map_smul _ _
      rw [hlin, smul_comm (a ^ 2), smul_comm (vectorDiv u x), smul_comm (b ^ 2 - a ^ 2),
        ← smul_add, neg_smul, inner_neg_left, real_inner_smul_left, ← elasticWaveFluxInner_def]
      ring
    have hflux' := (le_abs_self _).trans (abs_elasticWaveFlux_le ha hab hnu_norm
      (hu.differentiable (by norm_num) x) (v := w))
    have hcoeff := mul_nonneg (inv_nonneg.mpr hδ.le)
      (Real.smoothTransition.monotone.deriv_nonneg (x := (R t - ‖x - x₀‖) / δ))
    rw [sub_eq_add_neg, hT4_eq, hχ_deriv]; nlinarith

private lemma eq_zero_of_exp_mul_deriv_le {Eχ : ℝ → ℝ} {t₁ M : ℝ} (ht₁ : 0 < t₁)
    (hcont : ContinuousOn Eχ (Icc 0 t₁)) (hzero : Eχ 0 = 0)
    (hnn : ∀ t ∈ Icc 0 t₁, 0 ≤ Eχ t)
    (hderiv : ∀ t ∈ Ioo 0 t₁, ∃ E' : ℝ, HasDerivAt Eχ E' t ∧ E' ≤ 2 * M * Eχ t) :
    ∀ t ∈ Icc 0 t₁, Eχ t = 0 := by
  let G : ℝ → ℝ := fun s ↦ Real.exp (-2 * M * s) * Eχ s
  have hG_cont : ContinuousOn G (Icc 0 t₁) :=
    (Real.continuous_exp.comp
      (Continuous.mul (continuous_const (y := (-2 * M : ℝ))) continuous_id)).continuousOn.mul
      hcont
  have hG_deriv : ∀ s ∈ Ioo 0 t₁, ∃ G' : ℝ, HasDerivAt G G' s ∧ G' ≤ 0 := fun s hs ↦ by
    obtain ⟨E', hE', hE'le⟩ := hderiv s hs
    have hexp : HasDerivAt (fun r ↦ Real.exp (-2 * M * r))
        (Real.exp (-2 * M * s) * (-2 * M)) s := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_exp (-2 * M * s)).comp s ((hasDerivAt_id s).const_mul (-2 * M))
    refine ⟨(Real.exp (-2 * M * s) * (-2 * M)) * Eχ s + Real.exp (-2 * M * s) * E',
      hexp.mul hE', ?_⟩
    calc (Real.exp (-2 * M * s) * (-2 * M)) * Eχ s + Real.exp (-2 * M * s) * E'
        = Real.exp (-2 * M * s) * (E' - 2 * M * Eχ s) := by ring
      _ ≤ Real.exp (-2 * M * s) * 0 :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos (-2 * M * s)).le
      _ = 0 := mul_zero _
  have hG_anti : AntitoneOn G (Icc 0 t₁) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t₁) hG_cont ?_ ?_
    · intro s hs; rw [interior_Icc] at hs
      exact (hG_deriv s hs).choose_spec.1.differentiableAt.differentiableWithinAt
    · intro s hs; rw [interior_Icc] at hs
      obtain ⟨G', hG', _⟩ := hG_deriv s hs; rwa [hG'.deriv]
  intro t ht
  have hle : G t ≤ G 0 := hG_anti ⟨le_rfl, ht₁.le⟩ ht ht.1
  have hG0 : G 0 = 0 := by simp [G, hzero]
  rw [hG0] at hle; dsimp only [G] at hle
  have hle' : Eχ t ≤ 0 := by
    by_contra hgt; push Not at hgt
    exact absurd hle (not_le.mpr (mul_pos (Real.exp_pos (-2 * M * t)) hgt))
  exact le_antisymm hle' (hnn t ht)

private lemma coneCutoff_energy_deriv_le {a b r₀ t₁ M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr₀ : 0 < r₀) (_ht₁ : 0 < t₁) (hM : 0 ≤ M) {x₀ : E2} {V : E2 → ℝ} {u : ℝ → E2 → E2}
    (hV_lb : ∀ x ∈ Metric.closedBall x₀ (b * t₁ + r₀), -M ≤ V x)
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hpde : ∀ t ∈ Icc 0 t₁, ∀ x ∈ Metric.closedBall x₀ (b * t₁ + r₀),
      timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
        V x • timeDeriv u t x = 0)
    (hχ_supp_Icc : ∀ s ∈ Icc 0 t₁,
      Function.support (coneCutoff b t₁ r₀ x₀ s) ⊆ Metric.closedBall x₀ (b * t₁ + r₀))
    (hφ_supp_Ioo : ∀ s ∈ Ioo (-1) (t₁ + 1),
      Function.support (fun x ↦ coneCutoff b t₁ r₀ x₀ s x *
        elasticEnergyDensity a b (u s) (timeDeriv u s) x) ⊆
        Metric.closedBall 0 (‖x₀‖ + b * (t₁ + 1) + r₀))
    (Eχ : ℝ → ℝ)
    (hEχ_def : Eχ = fun s ↦ ∫ x, coneCutoff b t₁ r₀ x₀ s x *
      elasticEnergyDensity a b (u s) (timeDeriv u s) x)
    {t : ℝ} (ht : t ∈ Ioo 0 t₁) :
    ∃ E' : ℝ, HasDerivAt Eχ E' t ∧ E' ≤ 2 * M * Eχ t := by
  subst hEχ_def
  have hb : 0 < b := lt_of_lt_of_le ha hab; have h1Top : (1 : ℕ∞ω) ≤ ∞ := by norm_num
  set δ := r₀ / 4; have hδ : 0 < δ := by positivity
  set R := coneRadius b t₁ r₀; set χ := coneCutoff b t₁ r₀ x₀
  let e : ℝ → E2 → ℝ := fun s x ↦ elasticEnergyDensity a b (u s) (timeDeriv u s) x
  let φ : ℝ → E2 → ℝ := fun s x ↦ χ s x * e s x
  have hχ_cd := contDiff_coneCutoff (t₁ := t₁) hb hr₀ x₀
  have he_cd := contDiff_uncurry_elasticEnergyDensity a b hu
  have hφ_cd : ContDiff ℝ ∞ (Function.uncurry φ) := hχ_cd.mul he_cd
  let Rmax := ‖x₀‖ + b * (t₁ + 1) + r₀
  have hnhds : ∀ᶠ s in 𝓝 t, Function.support (φ s) ⊆ Metric.closedBall 0 Rmax := by
    filter_upwards [Ioo_mem_nhds (a := -1) (b := t₁ + 1) (by linarith [ht.1])
      (by linarith [ht.2])] with s hs
    exact hφ_supp_Ioo s hs
  refine ⟨∫ x, deriv (fun r ↦ φ r x) t,
    hasDerivAt_integral_of_support_subset (hφ_cd.of_le h1Top) hnhds, ?_⟩
  have htIcc : t ∈ Icc 0 t₁ := Ioo_subset_Icc_self ht
  have hχt_cd : ContDiff ℝ 1 (χ t) :=
    (hχ_cd.comp (contDiff_const.prodMk contDiff_id)).of_le h1Top
  have hχt_cs : HasCompactSupport (χ t) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x₀ (b * t₁ + r₀))
      (hχ_supp_Icc t htIcc)
  have hχ_out : ∀ x ∉ Metric.closedBall x₀ (b * t₁ + r₀), χ t x = 0 := fun x hx ↦
    Function.notMem_support.mp fun h ↦ hx (hχ_supp_Icc t htIcc h)
  have hut_cd := contDiff_slice hu t; let w : E2 → E2 := timeDeriv u t
  have hw_cd := contDiff_slice (contDiff_uncurry_timeDeriv hu) t
  have hgreen := integral_inner_elasticWaveSpatialOp_smul a b
    (hut_cd.of_le (by simp)) (hw_cd.of_le h1Top) hχt_cd hχt_cs
  let T₁ : E2 → ℝ := fun x ↦ deriv (fun r ↦ χ r x) t * e t x
  let T₂ : E2 → ℝ := fun x ↦ χ t x * ⟪timeDeriv (timeDeriv u) t x, w x⟫_ℝ
  let T₃ : E2 → ℝ := fun x ↦ χ t x * (a ^ 2 * gradInner (u t) w x +
    (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv w x)
  let T₂' : E2 → ℝ := fun x ↦ -⟪elasticWaveSpatialOp a b (u t) x, χ t x • w x⟫_ℝ
  let T₄ : E2 → ℝ := fun x ↦ -⟪a ^ 2 • fderiv ℝ (u t) x (∇ (χ t) x) +
    (b ^ 2 - a ^ 2) • vectorDiv (u t) x • ∇ (χ t) x, w x⟫_ℝ
  have hχ_deriv_eq : ∀ x, deriv (fun r ↦ χ r x) t =
      -(δ⁻¹ * deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) * b := fun x ↦ by
    simp only [χ, coneCutoff]
    rw [(((coneRadius_hasDerivAt hb hr₀ ht.2).sub_const ‖x - x₀‖).div_const
      δ).smoothTransition.deriv]
    ring
  have hT₁_int : Integrable T₁ volume := by
    have hderiv_cont : Continuous (fun x : E2 ↦
        deriv Real.smoothTransition ((R t - ‖x - x₀‖) / δ)) :=
      ((Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl).comp
        (((continuous_const (y := R t)).sub (continuous_id.sub
          (continuous_const (y := x₀))).norm).div_const δ)
    have he_t_cont : Continuous (fun x : E2 ↦ e t x) :=
      (he_cd.comp ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
    have hcont : Continuous T₁ := by
      simp_rw [T₁, hχ_deriv_eq]
      exact (((continuous_const (y := δ⁻¹)).mul hderiv_cont).neg.mul
        (continuous_const (y := b))).mul he_t_cont
    refine integrable_of_continuous_support_closedBall hcont x₀ (b * t₁ + r₀) fun x hx ↦ ?_
    rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hx
    have hRt : R t ≤ b * t₁ + r₀ := by
      simp only [R, coneRadius, coneTimeClamp_eq_of_le hb hr₀ ht.2.le]; nlinarith [ht.1]
    have hneg : (R t - ‖x - x₀‖) / δ < 0 := div_neg_of_neg_of_pos (by linarith) hδ
    simp [T₁, hχ_deriv_eq, Real.smoothTransition.deriv_of_neg hneg]
  have hT₂_int : Integrable T₂ volume := integrable_of_continuous_support_closedBall
    (hχt_cd.continuous.mul ((contDiff_slice (contDiff_uncurry_timeDeriv
      (contDiff_uncurry_timeDeriv hu)) t).continuous.inner hw_cd.continuous))
    x₀ (b * t₁ + r₀) fun x hx ↦ by simp [T₂, hχ_out x hx]
  have hT₂'_int : Integrable T₂' volume := integrable_of_continuous_support_closedBall
    ((contDiff_elasticWaveSpatialOp a b hut_cd).continuous.inner
      (hχt_cd.continuous.smul hw_cd.continuous)).neg x₀ (b * t₁ + r₀)
    fun x hx ↦ by simp [T₂', hχ_out x hx]
  have hT₄_int : Integrable T₄ volume := by
    have hGradChi := hχt_cd.continuous_gradient one_ne_zero
    have hcont : Continuous T₄ :=
      (((continuous_const (y := a ^ 2)).smul ((hut_cd.of_le h1Top).continuous_fderiv
        one_ne_zero |>.clm_apply hGradChi)).add
        ((continuous_const (y := b ^ 2 - a ^ 2)).smul
          ((continuous_vectorDiv (hut_cd.of_le h1Top)).smul hGradChi))).inner
            hw_cd.continuous |>.neg
    refine hcont.integrable_of_hasCompactSupport (hχt_cs.mono' fun x hx ↦ ?_)
    by_contra hxn; apply hx
    have h0 : χ t =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hxn
    have hgrad0 : ∇ (χ t) x = 0 := by rw [gradient, h0.fderiv_eq]; simp
    simp [T₄, hgrad0]
  have hT₃_eq : ∫ x, T₃ x = (∫ x, T₂' x) + ∫ x, T₄ x := by
    dsimp only [T₃, T₂', T₄]; rw [integral_neg, integral_neg, hgreen]; ring
  have hT₃_int : Integrable T₃ volume := integrable_of_continuous_support_closedBall
    (hχt_cd.continuous.mul ((continuous_const.mul
      (continuous_gradInner (hut_cd.of_le h1Top) (hw_cd.of_le h1Top))).add
      ((continuous_const.mul (continuous_vectorDiv (hut_cd.of_le h1Top))).mul
        (continuous_vectorDiv (hw_cd.of_le h1Top)))))
    x₀ (b * t₁ + r₀) fun x hx ↦ by simp [T₃, hχ_out x hx]
  have hderiv_split : (fun x ↦ deriv (fun r ↦ φ r x) t) = fun x ↦ T₁ x + (T₂ x + T₃ x) := by
    ext x
    have hχ_diff_t : DifferentiableAt ℝ (fun r ↦ χ r x) t :=
      ((hχ_cd.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t)
    have he_diff_t := hasDerivAt_elasticEnergyDensity_time (hu.of_le (by simp)) a b t x
    have hprod : HasDerivAt (fun r ↦ φ r x)
        (deriv (fun r ↦ χ r x) t * e t x + χ t x * (⟪timeDeriv (timeDeriv u) t x, w x⟫_ℝ +
          a ^ 2 * gradInner (u t) w x + (b ^ 2 - a ^ 2) * vectorDiv (u t) x * vectorDiv w x))
        t := hχ_diff_t.hasDerivAt.mul he_diff_t
    rw [hprod.deriv]; dsimp only [T₁, T₂, T₃]; ring
  have h_int_eq : ∫ x, deriv (fun r ↦ φ r x) t = ∫ x, (T₁ x + T₄ x) + (T₂ x + T₂' x) := by
    have h23 : Integrable (fun x ↦ T₂ x + T₃ x) volume := hT₂_int.add hT₃_int
    have h14 : Integrable (fun x ↦ T₁ x + T₄ x) volume := hT₁_int.add hT₄_int
    have h22' : Integrable (fun x ↦ T₂ x + T₂' x) volume := hT₂_int.add hT₂'_int
    rw [hderiv_split, integral_add hT₁_int h23, integral_add hT₂_int hT₃_int, hT₃_eq,
      integral_add h14 h22', integral_add hT₁_int hT₄_int, integral_add hT₂_int hT₂'_int]; ring
  have h_pt_le : ∀ x : E2, (T₁ x + T₄ x) + (T₂ x + T₂' x) ≤ 2 * M * φ t x := by
    intro x
    have h14_le := coneCutoff_flux_nonpos ha hab hr₀ ht (x₀ := x₀) (x := x)
      (hut_cd.of_le (by simp)) (w x)
    have h22_le : T₂ x + T₂' x ≤ 2 * M * φ t x := by
      have h22_eq : T₂ x + T₂' x =
          χ t x * ⟪timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x, w x⟫_ℝ := by
        dsimp only [T₂, T₂']; rw [real_inner_smul_right, inner_sub_left]; ring
      rw [h22_eq]
      by_cases hx : x ∈ Metric.closedBall x₀ (b * t₁ + r₀)
      · have hpde_eq : timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x =
            -(V x • w x) := by
          have h := hpde t htIcc x hx; dsimp only [w]; rw [← sub_eq_zero]
          calc timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x -
                -(V x • timeDeriv u t x)
              = timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
                  V x • timeDeriv u t x := by abel
            _ = 0 := h
        rw [hpde_eq, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        have hχ_nn := Real.smoothTransition.nonneg ((R t - ‖x - x₀‖) / δ)
        have hVx : -V x ≤ M := by linarith [hV_lb x hx]
        have hw_le : ‖w x‖ ^ 2 ≤ 2 * e t x := by
          dsimp only [e, w]; rw [elasticEnergyDensity_def]
          have hba : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
          have hg := gradNormSq_nonneg (u t) x
          have hdiv : 0 ≤ (b ^ 2 - a ^ 2) * vectorDiv (u t) x ^ 2 := by positivity
          have ha2 : 0 ≤ a ^ 2 * gradNormSq (u t) x := by positivity
          linarith
        calc χ t x * -(V x * ‖w x‖ ^ 2) = χ t x * ((-V x) * ‖w x‖ ^ 2) := by ring
          _ ≤ χ t x * (M * (2 * e t x)) := by gcongr
          _ = 2 * M * φ t x := by dsimp only [φ]; ring
      · simp [φ, hχ_out x hx]
    have h14_le' : T₁ x + T₄ x ≤ 0 := by
      have he_eq : elasticEnergyDensity a b (u t) (fun _ ↦ w x) x = e t x := by
        dsimp only [e, w]; rw [elasticEnergyDensity_def, elasticEnergyDensity_def]
      rw [he_eq] at h14_le
      exact h14_le
    linarith
  have h_int_rhs : Integrable (fun x ↦ 2 * M * φ t x) volume :=
    (integrable_of_continuous_support_closedBall
      (hφ_cd.continuous.comp (continuous_const.prodMk continuous_id)) 0 Rmax
      fun x hx ↦ Function.notMem_support.mp fun h ↦
        hx (hφ_supp_Ioo t ⟨by linarith [ht.1], by linarith [ht.2]⟩ h)).const_mul (2 * M)
  rw [h_int_eq]
  exact (integral_mono ((hT₁_int.add hT₄_int).add (hT₂_int.add hT₂'_int)) h_int_rhs
    h_pt_le).trans_eq (integral_const_mul (2 * M) (φ t))

private lemma coneCutoff_energy_zero_at_zero {a b r₀ t₁ : ℝ} (hb : 0 < b) (hr₀ : 0 < r₀)
    (ht₁ : 0 < t₁) {x₀ : E2} {u : ℝ → E2 → E2} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hinit : ∀ y ∈ Metric.closedBall x₀ (b * t₁ + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    (∫ x, coneCutoff b t₁ r₀ x₀ 0 x *
      elasticEnergyDensity a b (u 0) (timeDeriv u 0) x) = 0 := by
  have hδ : 0 < r₀ / 4 := by positivity
  have hφ0 : (fun x ↦ coneCutoff b t₁ r₀ x₀ 0 x *
      elasticEnergyDensity a b (u 0) (timeDeriv u 0) x) = 0 := by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ (b * t₁ + r₀)
    · have hu0 : u 0 =ᶠ[𝓝 x] 0 := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hx] with y hy
        exact (hinit y (Metric.ball_subset_closedBall hy)).1
      have hu_diff0 := (contDiff_slice hu 0).differentiable (by simp) x
      have hfderiv0 : fderiv ℝ (u 0) x = 0 := by rw [hu0.fderiv_eq]; simp
      have hgrad0 := (gradNormSq_eq_zero_iff_fderiv hu_diff0).mpr hfderiv0
      have hdiv0 : vectorDiv (u 0) x = 0 := by
        rw [vectorDiv_eq_sum_fderiv hu_diff0]; simp [fderiv_proj_apply_fin2 hu_diff0, hfderiv0]
      rw [elasticEnergyDensity_def, hgrad0, hdiv0, (hinit x (Metric.ball_subset_closedBall hx)).2]
      simp
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
      have hR0 : coneRadius b t₁ r₀ 0 = b * t₁ + r₀ := by
        simp only [coneRadius, coneTimeClamp_eq_of_le hb hr₀ ht₁.le]; ring
      have hχ0 : coneCutoff b t₁ r₀ x₀ 0 x =
          Real.smoothTransition ((coneRadius b t₁ r₀ 0 - ‖x - x₀‖) / (r₀ / 4)) := rfl
      exact mul_eq_zero_of_left (hχ0.trans (Real.smoothTransition.zero_of_nonpos
        (div_nonpos_of_nonpos_of_nonneg (by rw [hR0]; linarith) hδ.le))) _
  simp [hφ0]

private lemma vel_eq_zero_at_center_of_coneCutoff_integral_zero {a b r₀ t₁ t Rmax : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hr₀ : 0 < r₀) (ht : t ∈ Icc 0 t₁)
    {x₀ : E2} {u : ℝ → E2 → E2} (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hsupp : Function.support (fun x ↦ coneCutoff b t₁ r₀ x₀ t x *
      elasticEnergyDensity a b (u t) (timeDeriv u t) x) ⊆ Metric.closedBall 0 Rmax)
    (hint0 : (∫ x, coneCutoff b t₁ r₀ x₀ t x *
      elasticEnergyDensity a b (u t) (timeDeriv u t) x) = 0) :
    timeDeriv u t x₀ = 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hδ : 0 < r₀ / 4 := by positivity
  let ψ : E2 → ℝ := fun x ↦ coneCutoff b t₁ r₀ x₀ t x *
    elasticEnergyDensity a b (u t) (timeDeriv u t) x
  have hψ_nn : ∀ x, 0 ≤ ψ x := fun x ↦ mul_nonneg (Real.smoothTransition.nonneg _)
    (elasticEnergyDensity_nonneg ha.le hab (u t) (timeDeriv u t) x)
  have hψ_cont : Continuous ψ :=
    ((contDiff_coneCutoff (t₁ := t₁) hb hr₀ x₀).comp
      ((contDiff_const (c := t)).prodMk contDiff_id)).continuous.mul
      ((contDiff_uncurry_elasticEnergyDensity a b hu).comp
        ((contDiff_const (c := t)).prodMk contDiff_id)).continuous
  have hψ_int : Integrable ψ volume :=
    integrable_of_continuous_support_closedBall hψ_cont 0 Rmax fun x hx ↦
      Function.notMem_support.mp fun h ↦ hx (hsupp h)
  have hψ_all : ψ = 0 := (hψ_cont.ae_eq_iff_eq volume (continuous_const (y := (0 : ℝ)))).mp
    ((integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall hψ_nn) hψ_int).mp hint0)
  have hχ_x₀ : coneCutoff b t₁ r₀ x₀ t x₀ = 1 := by
    have hRt : coneRadius b t₁ r₀ t = b * (t₁ - t) + r₀ := by
      simp only [coneRadius, coneTimeClamp_eq_of_le hb hr₀ ht.2]
    exact Real.smoothTransition.one_of_one_le
      ((one_le_div hδ).mpr (by
        change r₀ / 4 ≤ coneRadius b t₁ r₀ t - ‖x₀ - x₀‖
        rw [sub_self, norm_zero, sub_zero, hRt]; nlinarith [ht.2]))
  have he0 : elasticEnergyDensity a b (u t) (timeDeriv u t) x₀ = 0 := by
    have hpt0 := congrFun hψ_all x₀
    dsimp only [ψ] at hpt0; rw [hχ_x₀, one_mul] at hpt0; exact hpt0
  rw [elasticEnergyDensity_def] at he0
  have hba : 0 ≤ b ^ 2 - a ^ 2 := sub_nonneg.mpr (sq_le_sq' (by linarith) hab)
  have hg := gradNormSq_nonneg (u t) x₀
  have hdiv : 0 ≤ (b ^ 2 - a ^ 2) * vectorDiv (u t) x₀ ^ 2 := by positivity
  have ha2 : 0 ≤ a ^ 2 * gradNormSq (u t) x₀ := by positivity
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _)))

private lemma eq_zero_on_cone_pos_of_lower_bound {a b r₀ t₁ M : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr₀ : 0 < r₀) (ht₁ : 0 < t₁) (hM : 0 ≤ M) {x₀ : E2} {V : E2 → ℝ} {u : ℝ → E2 → E2}
    (hV_lb : ∀ x ∈ Metric.closedBall x₀ (b * t₁ + r₀), -M ≤ V x)
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hpde : ∀ t ∈ Icc 0 t₁, ∀ x ∈ Metric.closedBall x₀ (b * t₁ + r₀),
      timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
        V x • timeDeriv u t x = 0)
    (hinit : ∀ y ∈ Metric.closedBall x₀ (b * t₁ + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    ∀ t ∈ Icc 0 t₁, u t x₀ = 0 := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have hδ : 0 < r₀ / 4 := by positivity
  let Rmax := ‖x₀‖ + b * (t₁ + 1) + r₀
  have hχ_lt : ∀ s x, coneCutoff b t₁ r₀ x₀ s x ≠ 0 → ‖x - x₀‖ < coneRadius b t₁ r₀ s :=
    fun s x hx ↦ by
      have hpos : 0 < (coneRadius b t₁ r₀ s - ‖x - x₀‖) / (r₀ / 4) := by
        by_contra hle; exact hx (Real.smoothTransition.zero_of_nonpos (not_lt.mp hle))
      linarith [(div_pos_iff_of_pos_right hδ).mp hpos]
  have hφ_supp_Ioo : ∀ s ∈ Ioo (-1) (t₁ + 1),
      Function.support (fun x ↦ coneCutoff b t₁ r₀ x₀ s x *
        elasticEnergyDensity a b (u s) (timeDeriv u s) x) ⊆ Metric.closedBall 0 Rmax := by
    intro s hs x hx
    have hlt := hχ_lt s x (left_ne_zero_of_mul hx)
    have hclamp := coneTimeClamp_ge_of_gt hb hr₀ hs.1 ht₁
    have hRs_le : coneRadius b t₁ r₀ s ≤ b * (t₁ + 1) + r₀ := by
      simp only [coneRadius]; nlinarith
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖x‖ = ‖(x - x₀) + x₀‖ := by simp
      _ ≤ ‖x - x₀‖ + ‖x₀‖ := norm_add_le _ _
      _ ≤ Rmax := by dsimp only [Rmax]; linarith
  have hχ_supp_Icc : ∀ s ∈ Icc 0 t₁,
      Function.support (coneCutoff b t₁ r₀ x₀ s) ⊆ Metric.closedBall x₀ (b * t₁ + r₀) := by
    intro s hs x hx
    have hlt := hχ_lt s x hx
    have hRs_eq : coneRadius b t₁ r₀ s = b * (t₁ - s) + r₀ := by
      simp only [coneRadius, coneTimeClamp_eq_of_le hb hr₀ hs.2]
    rw [Metric.mem_closedBall, dist_eq_norm]; exact hlt.le.trans (by rw [hRs_eq]; nlinarith [hs.1])
  let Eχ : ℝ → ℝ := fun s ↦ ∫ x, coneCutoff b t₁ r₀ x₀ s x *
    elasticEnergyDensity a b (u s) (timeDeriv u s) x
  have hφ_cont : Continuous (Function.uncurry fun s x ↦ coneCutoff b t₁ r₀ x₀ s x *
      elasticEnergyDensity a b (u s) (timeDeriv u s) x) :=
    ((contDiff_coneCutoff (t₁ := t₁) hb hr₀ x₀).mul
      (contDiff_uncurry_elasticEnergyDensity a b hu)).continuous
  have hEχ_cont : ContinuousOn Eχ (Icc 0 t₁) :=
    continuousOn_integral_Icc_of_support hφ_cont (R := Rmax) fun s hs x hx ↦
      Function.notMem_support.mp fun h ↦
        hx (hφ_supp_Ioo s ⟨by linarith [hs.1], by linarith [hs.2]⟩ h)
  have hEχ_eq0 : ∀ t ∈ Icc 0 t₁, Eχ t = 0 :=
    eq_zero_of_exp_mul_deriv_le ht₁ hEχ_cont
      (coneCutoff_energy_zero_at_zero hb hr₀ ht₁ hu hinit)
      (fun t _ ↦ integral_nonneg fun x ↦ mul_nonneg (Real.smoothTransition.nonneg _)
        (elasticEnergyDensity_nonneg ha.le hab (u t) (timeDeriv u t) x))
      fun t ht ↦ coneCutoff_energy_deriv_le ha hab hr₀ ht₁ hM hV_lb hu hpde hχ_supp_Icc
        hφ_supp_Ioo Eχ rfl ht
  intro t ht
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    ((contDiff_timeCurve hu x₀).continuous.continuousOn)
    (fun s hs ↦ ((contDiff_timeCurve hu x₀).differentiable (by simp) s).hasDerivAt.congr_deriv
      ((timeDeriv_def u s x₀).symm.trans
        (vel_eq_zero_at_center_of_coneCutoff_integral_zero ha hab hr₀
          (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) hs) hu
          (hφ_supp_Ioo s ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩)
          (hEχ_eq0 s (Ioo_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) hs)))))
    intervalIntegrable_const
  have hu0 : u 0 x₀ = 0 := (hinit x₀ (Metric.mem_closedBall_self (by positivity))).1
  rw [intervalIntegral.integral_zero, hu0, sub_zero] at hFTC; exact hFTC.symm

/-- **Unconditional backward light-cone vanishing** for the damped isotropic elastic wave equation.
If `0 < a ≤ b`, `r₀ > 0`, `V` is continuous and nonnegative on `closedBall x₀ (b * |t₀| + r₀)`,
`u` is `C^∞` in spacetime and solves the homogeneous damped elastic wave equation on
`(uIcc 0 t₀) ×ˢ closedBall x₀ (b * |t₀| + r₀)` with vanishing initial data `(u 0, ∂ₜ u 0) = (0, 0)`
on `closedBall x₀ (b * |t₀| + r₀)`, then `u t x₀ = 0` for all `t ∈ uIcc 0 t₀`. -/
theorem eqOn_uIcc_cone_of_eq_zero_on_ball {a b r₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr₀ : 0 < r₀) {t₀ : ℝ} {x₀ : E2} {V : E2 → ℝ} {u : ℝ → E2 → E2}
    (hV_cont : ContinuousOn V (Metric.closedBall x₀ (b * |t₀| + r₀)))
    (hV_nonneg : ∀ x ∈ Metric.closedBall x₀ (b * |t₀| + r₀), 0 ≤ V x)
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hpde : ∀ t ∈ Set.uIcc 0 t₀, ∀ x ∈ Metric.closedBall x₀ (b * |t₀| + r₀),
      timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
        V x • timeDeriv u t x = 0)
    (hinit : ∀ y ∈ Metric.closedBall x₀ (b * |t₀| + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    ∀ t ∈ Set.uIcc 0 t₀, u t x₀ = 0 := by
  rcases lt_trichotomy t₀ 0 with ht₀ | rfl | ht₀
  · set t₁ := -t₀; have ht₁ : 0 < t₁ := neg_pos.mpr ht₀
    rw [abs_of_neg ht₀] at hV_cont hpde hinit
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall x₀ (b * t₁ + r₀)).exists_bound_of_continuousOn hV_cont
    set M := max M₀ 0
    let w : ℝ → E2 → E2 := fun s x ↦ u (-s) x
    have hw_cd : ContDiff ℝ ∞ (Function.uncurry w) := hu.comp (contDiff_fst.neg.prodMk contDiff_snd)
    have hw_vel : ∀ s x, timeDeriv w s x = -timeDeriv u (-s) x := fun s x ↦ by
      have hd := ((contDiff_timeCurve hu x).differentiable (by simp) (-s)).hasDerivAt.scomp s
        (hasDerivAt_neg s)
      rw [timeDeriv_def, timeDeriv_def]
      exact hd.deriv.trans (by simp)
    have hw_acc : ∀ s x, timeDeriv (timeDeriv w) s x = timeDeriv (timeDeriv u) (-s) x :=
      fun s x ↦ by
        rw [show timeDeriv w = fun r y ↦ -timeDeriv u (-r) y from funext₂ hw_vel]
        have hd := (((contDiff_timeCurve (contDiff_uncurry_timeDeriv hu) x).differentiable
          (by simp) (-s)).hasDerivAt.scomp s (hasDerivAt_neg s)).neg
        rw [timeDeriv_def, timeDeriv_def]
        exact hd.deriv.trans (by simp)
    have hw_res := eq_zero_on_cone_pos_of_lower_bound ha hab hr₀ ht₁ (le_max_right M₀ 0)
      (x₀ := x₀) (V := fun x ↦ -V x) (u := w)
      (fun x hx ↦ by
        have hle := (le_abs_self (V x)).trans
          ((Real.norm_eq_abs (V x) ▸ hM₀ x hx).trans (le_max_left M₀ 0))
        linarith)
      hw_cd
      (fun s hs x hx ↦ by
        have hneg_mem : -s ∈ Set.uIcc 0 t₀ := by
          rw [Set.uIcc_of_ge ht₀.le, Set.mem_Icc]; exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
        rw [hw_acc s x, hw_vel s x]
        have h := hpde (-s) hneg_mem x hx
        calc timeDeriv (timeDeriv u) (-s) x - elasticWaveSpatialOp a b (u (-s)) x +
              (-V x) • (-timeDeriv u (-s) x)
            = timeDeriv (timeDeriv u) (-s) x - elasticWaveSpatialOp a b (u (-s)) x +
                V x • timeDeriv u (-s) x := by simp
          _ = 0 := h)
      (fun y hy ↦ ⟨by simpa [w] using (hinit y hy).1,
        by rw [hw_vel 0 y, neg_zero, (hinit y hy).2, neg_zero]⟩)
    intro t ht; rw [Set.uIcc_of_ge ht₀.le, Set.mem_Icc] at ht
    simpa [w] using hw_res (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro t ht; rw [Set.uIcc_self, Set.mem_singleton_iff] at ht
    subst ht; exact (hinit x₀ (Metric.mem_closedBall_self (by simp [hr₀.le]))).1
  · rw [abs_of_pos ht₀] at hV_nonneg hpde hinit
    have hres := eq_zero_on_cone_pos_of_lower_bound ha hab hr₀ ht₀ le_rfl (x₀ := x₀)
      (V := V) (u := u) (fun x hx ↦ by simpa using hV_nonneg x hx) hu
      (fun t ht x hx ↦ hpde t (Set.uIcc_of_le ht₀.le ▸ ht) x hx) hinit
    intro t ht; exact hres t (Set.uIcc_of_le ht₀.le ▸ ht)

/-- **Unconditional backward light-cone vanishing** at the apex `(t₀, x₀)`. -/
theorem eq_zero_on_cone_of_eq_zero_on_ball {a b r₀ : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (hr₀ : 0 < r₀) {t₀ : ℝ} {x₀ : E2} {V : E2 → ℝ} {u : ℝ → E2 → E2}
    (hV_cont : ContinuousOn V (Metric.closedBall x₀ (b * |t₀| + r₀)))
    (hV_nonneg : ∀ x ∈ Metric.closedBall x₀ (b * |t₀| + r₀), 0 ≤ V x)
    (hu : ContDiff ℝ ∞ (Function.uncurry u))
    (hpde : ∀ t ∈ Set.uIcc 0 t₀, ∀ x ∈ Metric.closedBall x₀ (b * |t₀| + r₀),
      timeDeriv (timeDeriv u) t x - elasticWaveSpatialOp a b (u t) x +
        V x • timeDeriv u t x = 0)
    (hinit : ∀ y ∈ Metric.closedBall x₀ (b * |t₀| + r₀), u 0 y = 0 ∧ timeDeriv u 0 y = 0) :
    u t₀ x₀ = 0 :=
  eqOn_uIcc_cone_of_eq_zero_on_ball ha hab hr₀ hV_cont hV_nonneg hu hpde hinit t₀
    Set.right_mem_uIcc

/-- **Finite speed of propagation.** If `u` is a smooth Cauchy solution of the homogeneous
damped elastic wave equation with `0 < a ≤ b`, `V` continuous and nonnegative, and initial data
`(u₀, u₁)` vanishing for `L < ‖y‖`, then `u t x = 0` whenever `b * |t| + L < ‖x‖`. -/
theorem eq_zero_of_lt_norm {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} {x : E2} (htx : b * |t| + L < ‖x‖) :
    u t x = 0 := by
  set r₀ := (‖x‖ - (b * |t| + L)) / 2; have hr₀ : 0 < r₀ := by dsimp only [r₀]; linarith
  refine eq_zero_on_cone_of_eq_zero_on_ball ha hab hr₀ hV_cont.continuousOn
    (fun y _ ↦ hV_nonneg y) hcauchy.toSolution.contDiff
    (fun s _ y _ ↦ hcauchy.toSolution.pde s y) (fun y hy ↦ ?_)
  rw [Metric.mem_closedBall, dist_comm, dist_eq_norm] at hy
  have hy_norm : L < ‖y‖ := by have := norm_sub_norm_le x y; dsimp only [r₀] at hy; linarith
  rw [hcauchy.initial_pos, hcauchy.initial_vel]; exact hsupp y hy_norm

/-- Nonnegative-time version of `eq_zero_of_lt_norm`: for `0 ≤ t` and `b * t + L < ‖x‖`,
`u t x = 0`. -/
theorem eq_zero_of_lt_norm_nonneg {a b L : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {u : ℝ → E2 → E2}
    (hcauchy : IsSmoothElasticWaveCauchy a b V u₀ u₁ u)
    (hsupp : ∀ y, L < ‖y‖ → u₀ y = 0 ∧ u₁ y = 0)
    {t : ℝ} (ht : 0 ≤ t) {x : E2} (htx : b * t + L < ‖x‖) :
    u t x = 0 :=
  eq_zero_of_lt_norm ha hab hV_cont hV_nonneg hcauchy hsupp (by rwa [abs_of_nonneg ht])

private lemma pde_sub_eq_of_eq {a b : ℝ} {V₁ V₂ : E2 → ℝ} {w₁ w₂ : ℝ → E2 → E2}
    (hcd₁ : ContDiff ℝ ∞ (Function.uncurry w₁)) (hcd₂ : ContDiff ℝ ∞ (Function.uncurry w₂))
    (hpde₁ : ∀ s y, timeDeriv (timeDeriv w₁) s y - elasticWaveSpatialOp a b (w₁ s) y +
      V₁ y • timeDeriv w₁ s y = 0)
    (hpde₂ : ∀ s y, timeDeriv (timeDeriv w₂) s y - elasticWaveSpatialOp a b (w₂ s) y +
      V₂ y • timeDeriv w₂ s y = 0)
    {s : ℝ} {y : E2} (hV : V₁ y = V₂ y) :
    timeDeriv (timeDeriv (w₁ - w₂)) s y - elasticWaveSpatialOp a b ((w₁ - w₂) s) y +
      V₁ y • timeDeriv (w₁ - w₂) s y = 0 := by
  have ht₁ := (contDiff_timeCurve hcd₁ y).differentiable (by simp) s
  have ht₂ := (contDiff_timeCurve hcd₂ y).differentiable (by simp) s
  have hvel_eq : timeDeriv (w₁ - w₂) = timeDeriv w₁ - timeDeriv w₂ :=
    funext₂ fun r z ↦ timeDeriv_sub ((contDiff_timeCurve hcd₁ z).differentiable (by simp) r)
      ((contDiff_timeCurve hcd₂ z).differentiable (by simp) r)
  have ha₁ := (contDiff_timeCurve (contDiff_uncurry_timeDeriv hcd₁) y).differentiable (by simp) s
  have ha₂ := (contDiff_timeCurve (contDiff_uncurry_timeDeriv hcd₂) y).differentiable (by simp) s
  have hacc_pt : timeDeriv (timeDeriv (w₁ - w₂)) s y =
      timeDeriv (timeDeriv w₁) s y - timeDeriv (timeDeriv w₂) s y := by
    rw [hvel_eq]; exact timeDeriv_sub ha₁ ha₂
  have hvel_pt := timeDeriv_sub ht₁ ht₂
  have hs₁ : ContDiff ℝ 2 (w₁ s) := (contDiff_slice hcd₁ s).of_le (by simp)
  have hs₂ : ContDiff ℝ 2 (w₂ s) := (contDiff_slice hcd₂ s).of_le (by simp)
  have hs₂_neg : ContDiff ℝ 2 (-w₂ s) := hs₂.neg
  have hsub_slice : (w₁ - w₂) s = w₁ s + (-w₂ s) := rfl
  have hneg_op := elasticWaveSpatialOp_neg a b hs₂ y
  rw [hacc_pt, hvel_pt, hsub_slice, elasticWaveSpatialOp_add a b hs₁ hs₂_neg y, hneg_op]
  have h1 := hpde₁ s y; have h2 := hpde₂ s y
  calc timeDeriv (timeDeriv w₁) s y - timeDeriv (timeDeriv w₂) s y -
        (elasticWaveSpatialOp a b (w₁ s) y + -elasticWaveSpatialOp a b (w₂ s) y) +
        V₁ y • (timeDeriv w₁ s y - timeDeriv w₂ s y)
      = (timeDeriv (timeDeriv w₁) s y - elasticWaveSpatialOp a b (w₁ s) y +
          V₁ y • timeDeriv w₁ s y) -
        (timeDeriv (timeDeriv w₂) s y - elasticWaveSpatialOp a b (w₂ s) y +
          V₂ y • timeDeriv w₂ s y) := by rw [hV, smul_sub]; abel
    _ = 0 := by rw [h1, h2, sub_self]

private lemma isSmoothElasticWaveCauchy_sub {a b : ℝ} {V : E2 → ℝ} {u₀ u₁ : E2 → E2}
    {w₁ w₂ : ℝ → E2 → E2}
    (hw₁ : IsSmoothElasticWaveCauchy a b V u₀ u₁ w₁)
    (hw₂ : IsSmoothElasticWaveCauchy a b V u₀ u₁ w₂) :
    IsSmoothElasticWaveCauchy a b V 0 0 (w₁ - w₂) := by
  have hcd₁ := hw₁.toSolution.contDiff; have hcd₂ := hw₂.toSolution.contDiff
  rw [isSmoothElasticWaveCauchy_iff, isSmoothElasticWaveSolution_iff]
  refine ⟨⟨hcd₁.sub hcd₂, fun t x ↦ pde_sub_eq_of_eq hcd₁ hcd₂
    hw₁.toSolution.pde hw₂.toSolution.pde rfl⟩, ?_, ?_⟩
  · funext x; simp [hw₁.initial_pos, hw₂.initial_pos]
  · funext x; change timeDeriv (w₁ - w₂) 0 x = 0
    rw [timeDeriv_sub ((contDiff_timeCurve hcd₁ x).differentiable (by simp) 0)
      ((contDiff_timeCurve hcd₂ x).differentiable (by simp) 0),
      hw₁.initial_vel, hw₂.initial_vel, sub_self]

/-- **Domain-of-dependence uniqueness** when two smooth homogeneous Cauchy solutions with
potentials `V₁, V₂` agree on `closedBall 0 R`, have spatial support in `closedBall 0 R` on
`uIcc (-T) T`, and share initial data `(u₀, u₁)`. -/
theorem eqOn_uIcc_of_eq_on_ball {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V₁ V₂ : E2 → ℝ} (hV₁_cont : Continuous V₁) (hV₁_nonneg : ∀ x, 0 ≤ V₁ x)
    {u₀ u₁ : E2 → E2} {w₁ w₂ : ℝ → E2 → E2}
    (hw₁ : IsSmoothElasticWaveCauchy a b V₁ u₀ u₁ w₁)
    (hw₂ : IsSmoothElasticWaveCauchy a b V₂ u₀ u₁ w₂)
    {R T : ℝ} (hV_eq : ∀ x ∈ Metric.closedBall (0 : E2) R, V₁ x = V₂ x)
    (hsupp₁ : ∀ t ∈ Set.uIcc (-T) T, Function.support (w₁ t) ⊆ Metric.closedBall 0 R)
    (hsupp₂ : ∀ t ∈ Set.uIcc (-T) T, Function.support (w₂ t) ⊆ Metric.closedBall 0 R) :
    Set.EqOn w₁ w₂ (Set.uIcc (-T) T) := by
  set T' := |T|
  have huIcc_eq : Set.uIcc (-T) T = Icc (-T') T' := by
    rcases le_total T 0 with hT | hT
    · simp [Set.uIcc, T', abs_of_nonpos hT, min_eq_right (by linarith : T ≤ -T),
        max_eq_left (by linarith : T ≤ -T)]
    · simp [Set.uIcc, T', abs_of_nonneg hT, min_eq_left (by linarith : -T ≤ T),
        max_eq_right (by linarith : -T ≤ T)]
  rw [huIcc_eq] at hsupp₁ hsupp₂ ⊢
  rcases eq_or_lt_of_le (abs_nonneg T) with hT0 | hTpos
  · intro t ht; rw [show T' = 0 from hT0.symm, neg_zero, Icc_self, Set.mem_singleton_iff] at ht
    subst ht; rw [hw₁.initial_pos, hw₂.initial_pos]
  · let d : ℝ → E2 → E2 := w₁ - w₂
    have hcd₁ := hw₁.toSolution.contDiff; have hcd₂ := hw₂.toSolution.contDiff
    have hd_cd : ContDiff ℝ ∞ (Function.uncurry d) := hcd₁.sub hcd₂
    have hpde_d : ∀ s ∈ Icc (-T') T', ∀ y : E2,
        timeDeriv (timeDeriv d) s y - elasticWaveSpatialOp a b (d s) y +
          V₁ y • timeDeriv d s y = 0 := by
      intro s hs y
      by_cases hy : y ∈ Metric.closedBall (0 : E2) R
      · exact pde_sub_eq_of_eq hcd₁ hcd₂ hw₁.toSolution.pde hw₂.toSolution.pde (hV_eq y hy)
      · have h_udiff : UniqueDiffOn ℝ (Icc (-T') T') := uniqueDiffOn_Icc (by linarith)
        have hd_out : ∀ z ∉ Metric.closedBall (0 : E2) R, ∀ r ∈ Icc (-T') T', d r z = 0 :=
          fun z hz r hr ↦ by
            simp [d, Function.notMem_support.mp fun h ↦ hz (hsupp₁ r hr h),
              Function.notMem_support.mp fun h ↦ hz (hsupp₂ r hr h)]
        have hvel_Icc : ∀ r ∈ Icc (-T') T', timeDeriv d r y = 0 := fun r hr ↦ by
          rw [timeDeriv_def, ← ((contDiff_timeCurve hd_cd y).differentiable
            (by simp) r).derivWithin (h_udiff r hr),
            derivWithin_congr (fun q hq ↦ hd_out y hy q hq) (hd_out y hy r hr)]; simp
        have hacc_0 : timeDeriv (timeDeriv d) s y = 0 := by
          rw [timeDeriv_def, ← ((contDiff_timeCurve (contDiff_uncurry_timeDeriv hd_cd)
            y).differentiable (by simp) s).derivWithin (h_udiff s hs),
            derivWithin_congr (fun q hq ↦ hvel_Icc q hq) (hvel_Icc s hs)]; simp
        have hslice_0 : d s =ᶠ[𝓝 y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
          exact hd_out z hz s hs
        have hlap_0 : Δ (d s) y = 0 := by
          have h := (laplacian_congr_nhds hslice_0).eq_of_nhds
          have h0 : Δ (0 : E2 → E2) y = 0 := by change Δ (fun _ : E2 ↦ (0 : E2)) y = 0; simp
          exact h.trans h0
        have hdiv_0 : vectorDiv (d s) =ᶠ[𝓝 y] 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hy] with z hz
          have hsz : d s =ᶠ[𝓝 z] 0 := by
            filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with q hq
            exact hd_out q hq s hs
          rw [vectorDiv_eq_sum_fderiv ((contDiff_slice hd_cd s).differentiable (by simp) z)]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          have hi : (fun q ↦ d s q i) =ᶠ[𝓝 z] 0 := by filter_upwards [hsz] with q hq; simp [hq]
          rw [hi.fderiv_eq]; simp
        have hgraddiv_0 : ∇ (vectorDiv (d s)) y = 0 := by rw [gradient, hdiv_0.fderiv_eq]; simp
        have hop_0 : elasticWaveSpatialOp a b (d s) y = 0 := by
          rw [elasticWaveSpatialOp_def, hlap_0, hgraddiv_0, smul_zero, smul_zero, add_zero]
        rw [hacc_0, hop_0, hvel_Icc s hs]; simp
    intro t ht; funext x
    have hsub_Icc : Set.uIcc 0 t ⊆ Icc (-T') T' := fun s hs ↦ by
      rw [Set.mem_uIcc] at hs
      rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by dsimp only [T']; linarith [ht.1, ht.2, h1, h2, abs_nonneg T],
          by dsimp only [T']; linarith [ht.1, ht.2, h1, h2, abs_nonneg T]⟩
    have hd0 : ∀ y, d 0 y = 0 ∧ timeDeriv d 0 y = 0 := fun y ↦ by
      refine ⟨by simp [d, hw₁.initial_pos, hw₂.initial_pos], ?_⟩
      change timeDeriv (w₁ - w₂) 0 y = 0
      rw [timeDeriv_sub ((contDiff_timeCurve hcd₁ y).differentiable (by simp) 0)
        ((contDiff_timeCurve hcd₂ y).differentiable (by simp) 0),
        hw₁.initial_vel, hw₂.initial_vel, sub_self]
    exact sub_eq_zero.mp (eq_zero_on_cone_of_eq_zero_on_ball ha hab zero_lt_one
      hV₁_cont.continuousOn (fun y _ ↦ hV₁_nonneg y) hd_cd
      (fun s hs y _ ↦ hpde_d s (hsub_Icc hs) y) (fun y _ ↦ hd0 y) (t₀ := t) (x₀ := x))

/-- **Unconditional global uniqueness** for smooth Cauchy solutions of the damped isotropic
elastic wave equation when `0 < a ≤ b` and `V` is continuous and nonnegative. -/
theorem eq_of_isSmoothElasticWaveCauchy {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    {V : E2 → ℝ} (hV_cont : Continuous V) (hV_nonneg : ∀ x, 0 ≤ V x)
    {u₀ u₁ : E2 → E2} {w₁ w₂ : ℝ → E2 → E2}
    (hw₁ : IsSmoothElasticWaveCauchy a b V u₀ u₁ w₁)
    (hw₂ : IsSmoothElasticWaveCauchy a b V u₀ u₁ w₂) :
    w₁ = w₂ := by
  have hdiff := isSmoothElasticWaveCauchy_sub hw₁ hw₂
  funext t x
  exact sub_eq_zero.mp (eq_zero_on_cone_of_eq_zero_on_ball ha hab zero_lt_one
    hV_cont.continuousOn (fun y _ ↦ hV_nonneg y) hdiff.toSolution.contDiff
    (fun s _ y _ ↦ hdiff.toSolution.pde s y)
    (fun y _ ↦ ⟨by simp [hdiff.initial_pos], by simp [hdiff.initial_vel]⟩) (t₀ := t) (x₀ := x))

end ConeAndUniqueness

end PaperLib.Elasticity

end
