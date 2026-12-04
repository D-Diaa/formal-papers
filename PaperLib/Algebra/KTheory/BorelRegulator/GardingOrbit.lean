/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
public import PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms

import all PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
import all PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# `C¹` Orbit Regularity of Product Gårding Vectors along `projSL`

Proves under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`), building on
`CartanCoframe`, `ProductGardingMollifier`, and `ProductKugaForms`, that `P ↦ ρ (projSL hN P) u` is
`C¹` on `archPosConeOpens F₀ N` for every `u ∈ gardingProdSub μR μC ρ`, with basepoint Fréchet
derivative `∑ α, cartanCoordCLM α I₀ V • lieDerivSym ρ α u` (`contDiffOn_garding_orbit`).
-/

public noncomputable section

open Bundle Filter Function Matrix MeasureTheory Metric Module NumberField Set Topology TauCeti
open PaperLib.Algebra.KTheory.BorelRegulator.CartanCoframe
  PaperLib.Algebra.KTheory.BorelRegulator.PosDefPolar
  PaperLib.Algebra.KTheory.BorelRegulator.ProductGardingMollifier
  PaperLib.Algebra.KTheory.BorelRegulator.ProductKugaForms
  PaperLib.Algebra.KTheory.BorelRegulator.ProductSpectralGap
  PaperLib.Algebra.KTheory.BorelRegulator.SymmetricConeForms
  PaperLib.Algebra.KTheory.BorelRegulator.VoronoiCechComplex
  PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
  PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
  PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
  PaperLib.Algebra.KTheory.GarlandSiegel.KugaFormSpace
  PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieAction
  PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
open scoped BigOperators ComplexOrder ContDiff ENNReal InnerProductSpace Manifold Matrix
  MatrixGroups MatrixOrder NNReal NumberField
  PaperLib.Algebra.KTheory.GarlandSiegel.ArchimedeanProductSiegel
  PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
  PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
  PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

namespace PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit
section GardingOrbit
open scoped Matrix.Norms.L2Operator
attribute [local instance] Matrix.l2OpNormedAlgebraReal
variable {F₀ : Type} [Field F₀] [NumberField F₀] {N : ℕ}

/-- Ambient extension of the `projSL` orbit map `P ↦ ρ (projSL hN P) u`
(`\label{def:br-pfl-orbit}`). -/
@[expose]
def orbitAmb (hN : 1 ≤ N) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (u : W) (P : ArchHermSpace F₀ N) : W :=
  @dite _ (P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) (Classical.propDecidable _)
    (fun hP ↦ ρ (projSL hN ⟨P, hP⟩) u) (fun _ ↦ 0)

@[simp]
theorem orbitAmb_eq (hN : 1 ≤ N) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (u : W) (P : ArchPosCone F₀ N) :
    orbitAmb hN ρ u P.1 = ρ (projSL hN P) u := by
  simp [orbitAmb]

private theorem contDiff_comp_linearMap {E₁ E₂ : Type}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →ₗ[ℝ] E₂) {f : E₂ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    ContDiff ℝ ∞ (f ∘ L) :=
  hf.comp L.toContinuousLinearMap.contDiff

private theorem contDiff_l2Op_of_opNorm {𝕜 : Type} [RCLike 𝕜] {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : @ContDiff ℝ _ (Matrix (Fin N) (Fin N) 𝕜) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) f) :
    ContDiff ℝ ∞ f := by
  have hfd : FiniteDimensional ℝ (Matrix (Fin N) (Fin N) 𝕜) :=
    inferInstanceAs (FiniteDimensional ℝ (Fin N → Fin N → 𝕜))
  exact @contDiff_comp_linearMap (Matrix (Fin N) (Fin N) 𝕜) (Matrix (Fin N) (Fin N) 𝕜)
    inferInstance inferInstance hfd
    Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace LinearMap.id f hf

private theorem integrable_sum_finset {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self _ _)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem integral_sum_finset {α E ι : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Finset ι} {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) : ∫ a, ∑ i ∈ s, f i a ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      simp_rw [Finset.sum_insert hi]
      rw [integral_add (hf i (Finset.mem_insert_self _ _))
        (integrable_sum_finset fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
        ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem hasFDerivAt_matInvSqrt (hN : 1 ≤ N) {𝕜 : Type} [RCLike 𝕜] :
    HasFDerivAt
      (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦
        (matPiNorm N P.1) ^ (-(1 / 2 : ℝ)))
      ((-(1 / 2 : ℝ)) • (CartanCoframe.selfAdjointValL 𝕜 N -
        ((1 / (N : ℝ)) • ((RCLike.reCLM.comp
          (((Matrix.traceLinearMap (Fin N) 𝕜 𝕜).toContinuousLinearMap.restrictScalars ℝ).comp
            (CartanCoframe.selfAdjointValL 𝕜 N))).smulRight
          (1 : Matrix (Fin N) (Fin N) 𝕜))))) (saOne 𝕜 N) := by
  have hpi := (CartanCoframe.selfAdjointProjL 𝕜 N).hasFDerivAt.comp (saOne 𝕜 N)
    ((hasFDerivAt_matPiNorm (N := N) (𝕜 := 𝕜) hN Matrix.PosDef.one).comp
      (saOne 𝕜 N) (CartanCoframe.selfAdjointValL 𝕜 N).hasFDerivAt)
  have h1eq : CartanCoframe.selfAdjointProjL 𝕜 N (matPiNorm N (saOne 𝕜 N).1) = saOne 𝕜 N :=
    Subtype.ext (by
      change (CartanCoframe.selfAdjointProjL 𝕜 N
        (matPiNorm N (1 : Matrix (Fin N) (Fin N) 𝕜))).1 = 1
      rw [matPiNorm_one, selfAdjointProjL_val (IsSelfAdjoint.one _)])
  have hcomp := (h1eq ▸ hasFDerivAt_rpow_one_sa (N := N) (𝕜 := 𝕜) (-(1 / 2 : ℝ))).comp
    (saOne 𝕜 N) hpi
  have hev : (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) 𝕜) ↦
        (matPiNorm N P.1) ^ (-(1 / 2 : ℝ))) =ᶠ[𝓝 (saOne 𝕜 N)]
      fun P ↦ ((CartanCoframe.selfAdjointProjL 𝕜 N (matPiNorm N P.1)).1) ^ (-(1 / 2 : ℝ)) :=
    Filter.eventually_of_mem
      ((isOpen_posDef_sa 𝕜 N).mem_nhds Matrix.PosDef.one) fun P hP ↦ by
        dsimp only; rw [selfAdjointProjL_val (matPiNorm_posDef hP).1]
  refine (hcomp.congr_of_eventuallyEq hev).congr_fderiv (ContinuousLinearMap.ext fun V ↦ ?_)
  have hsa : IsSelfAdjoint (V.1 - (1 / (N : ℝ) * RCLike.re V.1.trace) •
      (1 : Matrix (Fin N) (Fin N) 𝕜)) :=
    V.2.sub ((IsSelfAdjoint.all _).smul (IsSelfAdjoint.one _))
  change (-(1 / 2 : ℝ)) • (CartanCoframe.selfAdjointProjL 𝕜 N
      ((RCLike.re (1 : Matrix (Fin N) (Fin N) 𝕜).det ^ (-(1 / (N : ℝ)))) • V.1 -
        ((RCLike.re (1 : Matrix (Fin N) (Fin N) 𝕜).det ^ (-(1 / (N : ℝ)))) / (N : ℝ)) •
          (RCLike.re ((1 : Matrix (Fin N) (Fin N) 𝕜)⁻¹ * V.1).trace •
            (1 : Matrix (Fin N) (Fin N) 𝕜)))).1 =
    (-(1 / 2 : ℝ)) • (V.1 - (1 / (N : ℝ)) • (RCLike.re V.1.trace •
      (1 : Matrix (Fin N) (Fin N) 𝕜)))
  have h1inv : (1 : Matrix (Fin N) (Fin N) 𝕜)⁻¹ = 1 :=
    calc (1 : Matrix (Fin N) (Fin N) 𝕜)⁻¹
        = (1 : Matrix (Fin N) (Fin N) 𝕜)⁻¹ * 1 := (Matrix.mul_one _).symm
      _ = 1 := Matrix.nonsing_inv_mul _ (by simp [Matrix.det_one])
  simp only [Matrix.det_one, RCLike.one_re, Real.one_rpow, one_smul, h1inv,
    Matrix.one_mul, smul_smul]
  rw [selfAdjointProjL_val hsa]

private theorem hasDerivAt_slExp_l2Op {𝕜 : Type} [RCLike 𝕜]
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    HasDerivAt (fun t : ℝ ↦ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1) Y 0 := by
  have hfun : (fun t : ℝ ↦ (slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])).1) =
      fun t : ℝ ↦ NormedSpace.exp (t • Y) := funext fun t ↦ slExp_val _ _
  rw [hfun]
  have h0 : HasDerivAt (fun t : ℝ ↦ t • Y) Y (0 : ℝ) := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const Y
  have h0' : HasFDerivAt NormedSpace.exp
      (ContinuousLinearMap.id ℝ (Matrix (Fin N) (Fin N) 𝕜)) ((0 : ℝ) • Y) := by
    simpa only [zero_smul] using hasFDerivAt_exp_zero_mat (N := N) (𝕜 := 𝕜)
  have h1 := h0'.comp_hasDerivAt (0 : ℝ) h0
  simpa only [Function.comp_def, ContinuousLinearMap.id_apply] using h1

private theorem fderiv_neg_mul_eq_leftDiff {𝕜 : Type} [RCLike 𝕜]
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : @ContDiff ℝ _ (Matrix (Fin N) (Fin N) 𝕜) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) f)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    fderiv ℝ f g.1 ((-Y) * g.1) = leftDiff Y f g.1 := by
  have hf_l2 : ContDiff ℝ ∞ f := contDiff_l2Op_of_opNorm hf
  have hcurve : (fun s : ℝ ↦
        f (slExp ((-s) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g).1) =
      fun s ↦ f (NormedSpace.exp (s • (-Y)) * g.1) := funext fun s ↦ by
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, smul_neg, neg_smul]
  have hd1 := hasDerivAt_leftDiff Y hY hf g 0
  have h0 : slExp ((-(0 : ℝ)) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) * g = g := by
    ext i j
    rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, neg_zero, zero_smul, NormedSpace.exp_zero,
      Matrix.one_mul]
  rw [h0] at hd1
  have hnegY : (-Y).trace = 0 := by rw [Matrix.trace_neg, hY, neg_zero]
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-Y))) (-Y) 0 := by
    simpa [slExp_val] using hasDerivAt_slExp_l2Op (-Y) hnegY
  have hmul : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-Y)) * g.1) ((-Y) * g.1) 0 := by
    simpa using hexp.mul_const g.1
  have hd2 : HasDerivAt (fun s : ℝ ↦ f (NormedSpace.exp (s • (-Y)) * g.1))
      (fderiv ℝ f g.1 ((-Y) * g.1)) 0 := by
    have hAt : NormedSpace.exp ((0 : ℝ) • (-Y)) * g.1 = g.1 := by
      rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mul]
    have hfd : HasFDerivAt f (fderiv ℝ f g.1) (NormedSpace.exp ((0 : ℝ) • (-Y)) * g.1) := by
      rw [hAt]
      exact (hf_l2.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hmul
  rw [hcurve] at hd1
  exact hd2.unique hd1

private theorem contDiffOn_single_conv_orbit {𝕜 : Type} [RCLike 𝕜]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U)
    {ginv : E → Matrix (Fin N) (Fin N) 𝕜} (hginv_cd : ContDiffOn ℝ ∞ ginv U)
    {gsl : ∀ x ∈ U, Matrix.SpecialLinearGroup (Fin N) 𝕜}
    (hgsl_inv : ∀ x (hx : x ∈ U), ((gsl x hx)⁻¹).1 = ginv x)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : @ContDiff ℝ _ (Matrix (Fin N) (Fin N) 𝕜) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace
      ℝ _ _ (⊤ : ℕ∞) f)
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    {F : E → W} (hF_cd : ContDiffOn ℝ 1 F U) :
    let Φ : E → W := fun x ↦
      ∫ h : Matrix.SpecialLinearGroup (Fin N) 𝕜, f (ginv x * h.1) • ρ h (F x) ∂μ
    ContDiffOn ℝ 1 Φ U ∧
      ∀ x (hx : x ∈ U),
        Φ x = ρ (gsl x hx) (convOp μ ρ f (F x)) ∧
        ∀ V : E, fderiv ℝ Φ x V =
          ∫ h : Matrix.SpecialLinearGroup (Fin N) 𝕜,
            (fderiv ℝ f (ginv x * h.1) (fderiv ℝ ginv x V * h.1)) • ρ h (F x) +
              f (ginv x * h.1) • ρ h (fderiv ℝ F x V) ∂μ := by
  have _ : LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜) := slLocallyCompact
  have hf_l2 : ContDiff ℝ ∞ f := contDiff_l2Op_of_opNorm hf
  have hcont_f : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1) :=
    hf_l2.continuous.comp continuous_subtype_val
  let K₀ : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
    tsupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1)
  let Φ : E → W := fun x ↦
    ∫ h : Matrix.SpecialLinearGroup (Fin N) 𝕜, f (ginv x * h.1) • ρ h (F x) ∂μ
  let dfAt (x : E) (h : Matrix.SpecialLinearGroup (Fin N) 𝕜) : E →L[ℝ] ℝ :=
    fderiv ℝ (fun y ↦ f (ginv y * h.1)) x
  let DTerm (x : E) (h : Matrix.SpecialLinearGroup (Fin N) 𝕜) : E →L[ℝ] W :=
    (dfAt x h).smulRight (ρ h (F x)) + f (ginv x * h.1) • ((ρ h).comp (fderiv ℝ F x))
  let DΦ : E → E →L[ℝ] W := fun x ↦
    ∫ h : Matrix.SpecialLinearGroup (Fin N) 𝕜, DTerm x h ∂μ
  have hchain : ∀ x ∈ U, ∀ h : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      HasFDerivAt (fun y ↦ f (ginv y * h.1))
        ((fderiv ℝ f (ginv x * h.1)).comp
          (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
            (fderiv ℝ ginv x))) x := fun x hx h ↦ by
    have hginv_d : DifferentiableAt ℝ ginv x :=
      ((hginv_cd.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp))
    have hmul_d : HasFDerivAt (fun y ↦ ginv y * h.1)
        (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
          (fderiv ℝ ginv x)) x :=
      ((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).hasFDerivAt.comp x
        hginv_d.hasFDerivAt
    have hf_d : HasFDerivAt f (fderiv ℝ f (ginv x * h.1)) (ginv x * h.1) :=
      (hf_l2.differentiable (by simp)).differentiableAt.hasFDerivAt
    exact hf_d.comp x hmul_d
  have hdfAt_eq : ∀ x ∈ U, ∀ h : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      dfAt x h = (fderiv ℝ f (ginv x * h.1)).comp
        (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
          (fderiv ℝ ginv x)) := fun x hx h ↦ (hchain x hx h).fderiv
  have hΦ_eq : ∀ x (hx : x ∈ U), Φ x = ρ (gsl x hx) (convOp μ ρ f (F x)) := fun x hx ↦ by
    rw [convOp_def, ← (ρ (gsl x hx)).integral_comp_comm (integrable_conv μ hsc hcont_f hfc (F x))]
    have hmul := integral_mul_left_eq_self
      (f := fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f (ginv x * h.1) • ρ h (F x))
      (μ := μ) (gsl x hx)
    dsimp only [Φ]
    rw [← hmul]
    refine integral_congr_ae (.of_forall fun h ↦ ?_)
    dsimp only
    rw [map_smul, ← rep_mul_apply, Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mul_assoc,
      ← hgsl_inv x hx, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
      Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  have hloc_fd : ∀ x₀ ∈ U, HasFDerivAt Φ (DΦ x₀) x₀ ∧ ContinuousAt DΦ x₀ ∧
      Integrable (DTerm x₀) μ := fun x₀ hx₀ ↦ by
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x₀ hx₀
    have hcl_sub : Metric.closedBall x₀ (r / 2) ⊆ U :=
      (Metric.closedBall_subset_ball (by linarith)).trans hr_sub
    have hball_sub : Metric.ball x₀ (r / 2) ⊆ U :=
      Metric.ball_subset_closedBall.trans hcl_sub
    have hball_mem : Metric.ball x₀ (r / 2) ∈ 𝓝 x₀ := Metric.ball_mem_nhds x₀ (by positivity)
    let B := Metric.closedBall x₀ (r / 2)
    have hB_cpt : IsCompact B := isCompact_closedBall x₀ (r / 2)
    have hginv_cont : ContinuousOn ginv B := hginv_cd.continuousOn.mono hcl_sub
    have hF_cont : ContinuousOn F B := hF_cd.continuousOn.mono hcl_sub
    have hdginv_cont : ContinuousOn (fderiv ℝ ginv) B :=
      (((hginv_cd.of_le (by simp) : ContDiffOn ℝ 1 ginv U).fderiv_of_isOpen (m := 0) hU
        le_rfl).continuousOn).mono hcl_sub
    have hdF_cont : ContinuousOn (fderiv ℝ F) B :=
      ((hF_cd.fderiv_of_isOpen (m := 0) hU le_rfl).continuousOn).mono hcl_sub
    classical
    let gSLFun : E → Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
      fun x ↦ if hx : x ∈ U then gsl x hx else 1
    have hgSL_cont : ContinuousOn gSLFun B := by
      have hinv_cont : ContinuousOn (fun x ↦ (gSLFun x)⁻¹) B := by
        rw [continuousOn_iff_continuous_domRestrict]
        refine Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous_iff.mpr ?_
        have heq : (Subtype.val ∘ B.domRestrict fun x ↦ (gSLFun x)⁻¹) = ginv ∘ Subtype.val :=
          funext fun x ↦ by
            change ((gSLFun x.1)⁻¹).1 = ginv x.1
            dsimp only [gSLFun]
            split_ifs with hx
            · exact hgsl_inv x.1 hx
            · exact absurd (hcl_sub x.2) hx
        rw [heq]
        exact hginv_cont.comp_continuous continuous_subtype_val fun x ↦ x.2
      have hinv_inv : (fun x ↦ ((gSLFun x)⁻¹)⁻¹) = gSLFun := funext fun _ ↦ inv_inv _
      exact hinv_inv ▸ hinv_cont.inv
    let K₁ : Set (Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
      (fun p : E × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ gSLFun p.1 * p.2) '' (B ×ˢ K₀)
    have hK₁_cpt : IsCompact K₁ :=
      (hB_cpt.prod hfc).image_of_continuousOn
        ((hgSL_cont.comp (continuousOn_fst (s := B ×ˢ K₀)) fun _ hp ↦ hp.1).mul continuousOn_snd)
    have hzero_ball : ∀ x ∈ Metric.ball x₀ (r / 2),
        ∀ h : Matrix.SpecialLinearGroup (Fin N) 𝕜, h ∉ K₁ →
          f (ginv x * h.1) = 0 ∧ dfAt x h = 0 := fun x hx h hnot ↦ by
      have hsub_ev : (fun y ↦ f (ginv y * h.1)) =ᶠ[𝓝 x] 0 := by
        refine Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hx) fun y hy ↦ ?_
        have hyB : y ∈ B := Metric.ball_subset_closedBall hy
        have hnotK₀ : (gsl y (hcl_sub hyB))⁻¹ * h ∉ K₀ := fun hm ↦ hnot
          ⟨(y, (gsl y (hcl_sub hyB))⁻¹ * h), ⟨hyB, hm⟩, by
            dsimp only [gSLFun]
            split_ifs with hyU
            · exact mul_inv_cancel_left _ _
            · exact absurd (hcl_sub hyB) hyU⟩
        change f (ginv y * h.1) = 0
        rw [← hgsl_inv y (hcl_sub hyB), ← Matrix.SpecialLinearGroup.coe_mul]
        exact image_eq_zero_of_notMem_tsupport
          (f := fun z : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f z.1) hnotK₀
      refine ⟨hsub_ev.self_of_nhds, ?_⟩
      dsimp only [dfAt]
      rw [hsub_ev.fderiv_eq]
      change fderiv ℝ (fun _ : E ↦ (0 : ℝ)) x = 0
      exact fderiv_const_apply (0 : ℝ)
    have hB_f : ContinuousOn (fun p : E × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        |f (ginv p.1 * p.2.1)|) (B ×ˢ K₁) :=
      continuous_abs.comp_continuousOn <| hf_l2.continuous.comp_continuousOn <|
        (hginv_cont.comp (continuousOn_fst (s := B ×ˢ K₁)) fun _ hp ↦ hp.1).mul
          (continuous_subtype_val.comp continuous_snd).continuousOn
    have hB_df : ContinuousOn (fun p : E × Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        ‖fderiv ℝ f (ginv p.1 * p.2.1)‖) (B ×ˢ K₁) :=
      continuous_norm.comp_continuousOn <|
        (hf_l2.continuous_fderiv (by simp)).comp_continuousOn <|
          (hginv_cont.comp (continuousOn_fst (s := B ×ˢ K₁)) fun _ hp ↦ hp.1).mul
            (continuous_subtype_val.comp continuous_snd).continuousOn
    have hB_dginv : ContinuousOn (fun x : E ↦ ‖fderiv ℝ ginv x‖) B :=
      continuous_norm.comp_continuousOn hdginv_cont
    have hB_F : ContinuousOn (fun x : E ↦ ‖F x‖) B := continuous_norm.comp_continuousOn hF_cont
    have hB_dF : ContinuousOn (fun x : E ↦ ‖fderiv ℝ F x‖) B :=
      continuous_norm.comp_continuousOn hdF_cont
    have hK₁_mat : ContinuousOn (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ ‖h.1‖) K₁ :=
      continuous_norm.comp_continuousOn continuous_subtype_val.continuousOn
    obtain ⟨M₁, hM₁⟩ := (hB_cpt.prod hK₁_cpt).exists_bound_of_continuousOn hB_f
    obtain ⟨M₂, hM₂⟩ := (hB_cpt.prod hK₁_cpt).exists_bound_of_continuousOn hB_df
    obtain ⟨M₃, hM₃⟩ := hB_cpt.exists_bound_of_continuousOn hB_dginv
    obtain ⟨M₄, hM₄⟩ := hB_cpt.exists_bound_of_continuousOn hB_F
    obtain ⟨M₅, hM₅⟩ := hB_cpt.exists_bound_of_continuousOn hB_dF
    obtain ⟨M₆, hM₆⟩ := hK₁_cpt.exists_bound_of_continuousOn hK₁_mat
    let C₁ : ℝ := max M₁ 0; let C₂ : ℝ := max M₂ 0; let C₃ : ℝ := max M₃ 0
    let C₄ : ℝ := max M₄ 0; let C₅ : ℝ := max M₅ 0; let C₆ : ℝ := max M₆ 0
    let Ctot : ℝ := C₂ * C₆ * C₃ * C₄ + C₁ * C₅
    let bound : Matrix.SpecialLinearGroup (Fin N) 𝕜 → ℝ := K₁.indicator fun _ ↦ Ctot
    have hbound_int : Integrable bound μ :=
      (integrableOn_const hK₁_cpt.measure_lt_top.ne).integrable_indicator hK₁_cpt.measurableSet
    have hDTerm_bd : ∀ x ∈ Metric.ball x₀ (r / 2), ∀ h : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        ‖DTerm x h‖ ≤ bound h := fun x hx h ↦ by
      by_cases hh : h ∈ K₁
      · dsimp only [bound]
        rw [Set.indicator_of_mem hh]
        have hxB : x ∈ B := Metric.ball_subset_closedBall hx
        have hxU : x ∈ U := hcl_sub hxB
        dsimp only [DTerm]
        rw [hdfAt_eq x hxU h]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · have h1 : ‖((fderiv ℝ f (ginv x * h.1)).comp
              (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                (fderiv ℝ ginv x))).smulRight (ρ h (F x))‖ ≤
              ‖(fderiv ℝ f (ginv x * h.1)).comp
                (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                  (fderiv ℝ ginv x))‖ * ‖ρ h (F x)‖ :=
            ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              fun V ↦ by
                rw [ContinuousLinearMap.smulRight_apply, norm_smul]
                calc ‖(fderiv ℝ f (ginv x * h.1)).comp
                        (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                          (fderiv ℝ ginv x)) V‖ * ‖ρ h (F x)‖
                    ≤ (‖(fderiv ℝ f (ginv x * h.1)).comp
                        (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                          (fderiv ℝ ginv x))‖ * ‖V‖) * ‖ρ h (F x)‖ :=
                      mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ V) (norm_nonneg _)
                  _ = _ := by ring
          have h2 : ‖(fderiv ℝ f (ginv x * h.1)).comp
              (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                (fderiv ℝ ginv x))‖ ≤
              ‖fderiv ℝ f (ginv x * h.1)‖ * (‖h.1‖ * ‖fderiv ℝ ginv x‖) := by
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
            refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun A ↦ ?_
            exact (Matrix.l2_opNorm_mul A h.1).trans_eq (mul_comm _ _)
          have hf_le : ‖fderiv ℝ f (ginv x * h.1)‖ ≤ C₂ := by
            have := hM₂ (x, h) ⟨hxB, hh⟩; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            exact this.trans (le_max_left _ _)
          have hmat_le : ‖h.1‖ ≤ C₆ := by
            have := hM₆ h hh; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            exact this.trans (le_max_left _ _)
          have hdg_le : ‖fderiv ℝ ginv x‖ ≤ C₃ := by
            have := hM₃ x hxB; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            exact this.trans (le_max_left _ _)
          have hF_le : ‖F x‖ ≤ C₄ := by
            have := hM₄ x hxB; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            exact this.trans (le_max_left _ _)
          rw [hunit.norm_map h (F x)] at h1
          have hC_nn : 0 ≤ C₂ ∧ 0 ≤ C₆ ∧ 0 ≤ C₃ ∧ 0 ≤ C₄ :=
            ⟨le_max_right _ _, le_max_right _ _, le_max_right _ _, le_max_right _ _⟩
          calc _ ≤ (‖fderiv ℝ f (ginv x * h.1)‖ * (‖h.1‖ * ‖fderiv ℝ ginv x‖)) * ‖F x‖ :=
                h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
            _ ≤ (C₂ * (C₆ * C₃)) * C₄ :=
                mul_le_mul (mul_le_mul hf_le (mul_le_mul hmat_le hdg_le (norm_nonneg _) hC_nn.2.1)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hC_nn.1) hF_le (norm_nonneg _)
                  (mul_nonneg hC_nn.1 (mul_nonneg hC_nn.2.1 hC_nn.2.2.1))
            _ = C₂ * C₆ * C₃ * C₄ := by ring
        · rw [norm_smul, Real.norm_eq_abs]
          have hcomp : ‖(ρ h).comp (fderiv ℝ F x)‖ ≤ ‖fderiv ℝ F x‖ := by
            refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun V ↦ ?_
            simp only [ContinuousLinearMap.comp_apply, hunit.norm_map h]
            exact (fderiv ℝ F x).le_opNorm V
          have hf_le : |f (ginv x * h.1)| ≤ C₁ := by
            have := hM₁ (x, h) ⟨hxB, hh⟩; rw [Real.norm_eq_abs, abs_abs] at this
            exact this.trans (le_max_left _ _)
          have hdF_le : ‖fderiv ℝ F x‖ ≤ C₅ := by
            have := hM₅ x hxB; rw [Real.norm_of_nonneg (norm_nonneg _)] at this
            exact this.trans (le_max_left _ _)
          exact mul_le_mul hf_le (hcomp.trans hdF_le) (norm_nonneg _) (le_max_right _ _)
      · dsimp only [bound]
        rw [Set.indicator_of_notMem hh]
        obtain ⟨h0, hd0⟩ := hzero_ball x hx h hh
        dsimp only [DTerm]; rw [h0, hd0, zero_smul, add_zero]
        have hz : (0 : E →L[ℝ] ℝ).smulRight (ρ h (F x)) = 0 := by ext V; simp
        rw [hz, norm_zero]
    have hDTerm_meas : ∀ x ∈ Metric.ball x₀ (r / 2), AEStronglyMeasurable (DTerm x) μ := by
      intro x hx
      have hxU : x ∈ U := hball_sub hx
      have hterm1 : Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          (dfAt x h).smulRight (ρ h (F x))) := by
        have heq : (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            (dfAt x h).smulRight (ρ h (F x))) = fun h ↦
              ContinuousLinearMap.smulRightL ℝ E W
                ((fderiv ℝ f (ginv x * h.1)).comp
                  (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                    (fderiv ℝ ginv x))) (ρ h (F x)) :=
          funext fun h ↦ by rw [hdfAt_eq x hxU h]; rfl
        rw [heq]
        have hL_cont : Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            (fderiv ℝ f (ginv x * h.1)).comp
              (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                (fderiv ℝ ginv x))) :=
          ((hf_l2.continuous_fderiv (by simp)).comp
            (continuous_const.mul continuous_subtype_val)).clm_comp
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip.continuous.comp
              continuous_subtype_val).clm_comp continuous_const)
        exact ((ContinuousLinearMap.smulRightL ℝ E W).continuous.comp hL_cont).clm_apply
          (hsc.continuous_apply (F x))
      have hterm2 : Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          f (ginv x * h.1) • ((ρ h).comp (fderiv ℝ F x))) := by
        have hcomp_cont : Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
            (ρ h).comp (fderiv ℝ F x)) := by
          let b := Module.finBasis ℝ E
          have heq : (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
              (ρ h).comp (fderiv ℝ F x)) =
              fun h ↦ ∑ i : Fin (Module.finrank ℝ E),
                (b.coord i).toContinuousLinearMap.smulRight (ρ h (fderiv ℝ F x (b i))) := by
            funext h; ext V
            simp only [ContinuousLinearMap.comp_apply, sum_apply,
              ContinuousLinearMap.smulRight_apply, LinearMap.coe_toContinuousLinearMap']
            conv_lhs => rw [← b.sum_repr V]
            rw [map_sum, map_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, map_smul]; rfl
          rw [heq]
          have hsum_c : ∀ s : Finset (Fin (Module.finrank ℝ E)),
              Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ ∑ i ∈ s,
                (b.coord i).toContinuousLinearMap.smulRight (ρ h (fderiv ℝ F x (b i)))) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simpa using continuous_const
            | insert a s ha ih =>
                simp_rw [Finset.sum_insert ha]
                exact ((ContinuousLinearMap.smulRightL ℝ E W
                  (b.coord a).toContinuousLinearMap).continuous.comp
                  (hsc.continuous_apply (fderiv ℝ F x (b a)))).add ih
          exact hsum_c Finset.univ
        exact (hf_l2.continuous.comp (continuous_const.mul continuous_subtype_val)).smul hcomp_cont
      exact (hterm1.add hterm2).aestronglyMeasurable
    have hdiff_pt : ∀ h : Matrix.SpecialLinearGroup (Fin N) 𝕜, ∀ x ∈ Metric.ball x₀ (r / 2),
        HasFDerivAt (fun y ↦ f (ginv y * h.1) • ρ h (F y)) (DTerm x h) x := fun h x hx ↦ by
      have hxU : x ∈ U := hball_sub hx
      have h1 : HasFDerivAt (fun y ↦ f (ginv y * h.1)) (dfAt x h) x := by
        rw [hdfAt_eq x hxU h]; exact hchain x hxU h
      have h2 : HasFDerivAt (fun y ↦ ρ h (F y)) ((ρ h).comp (fderiv ℝ F x)) x :=
        (ρ h).hasFDerivAt.comp x
          ((hF_cd.contDiffAt (hU.mem_nhds hxU)).differentiableAt one_ne_zero).hasFDerivAt
      exact (h1.smul h2).congr_fderiv (by dsimp only [DTerm]; rw [add_comm])
    have hF_meas : ∀ᶠ x in 𝓝 x₀,
        AEStronglyMeasurable (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          f (ginv x * h.1) • ρ h (F x)) μ :=
      Filter.eventually_of_mem hball_mem fun x _ ↦ by
        have hfc1 : Continuous (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f (ginv x * h.1)) :=
          hf_l2.continuous.comp (continuous_const.mul continuous_subtype_val)
        exact (hfc1.smul (hsc.continuous_apply (F x))).aestronglyMeasurable
    have hF_int : Integrable (fun h : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        f (ginv x₀ * h.1) • ρ h (F x₀)) μ := by
      have hmeas := hF_meas.self_of_nhds
      have hbd_int : Integrable (K₁.indicator fun _ : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
          C₁ * C₄) μ :=
        (integrableOn_const hK₁_cpt.measure_lt_top.ne).integrable_indicator hK₁_cpt.measurableSet
      refine hbd_int.mono' hmeas (.of_forall fun h ↦ ?_)
      by_cases hh : h ∈ K₁
      · rw [Set.indicator_of_mem hh, norm_smul, Real.norm_eq_abs, hunit.norm_map h]
        have hf_le : |f (ginv x₀ * h.1)| ≤ C₁ := by
          have := hM₁ (x₀, h) ⟨Metric.mem_closedBall_self (by positivity), hh⟩
          rw [Real.norm_eq_abs, abs_abs] at this; exact this.trans (le_max_left _ _)
        have hF_le : ‖F x₀‖ ≤ C₄ := by
          have := hM₄ x₀ (Metric.mem_closedBall_self (by positivity))
          rw [Real.norm_of_nonneg (norm_nonneg _)] at this; exact this.trans (le_max_left _ _)
        exact mul_le_mul hf_le hF_le (norm_nonneg _) (le_max_right _ _)
      · rw [Set.indicator_of_notMem hh,
          (hzero_ball x₀ (Metric.mem_ball_self (by positivity)) h hh).1, zero_smul, norm_zero]
    have hfd_x₀ : HasFDerivAt Φ (DΦ x₀) x₀ :=
      hasFDerivAt_integral_of_dominated_of_fderiv_le hball_mem hF_meas hF_int
        (hDTerm_meas x₀ (Metric.mem_ball_self (by positivity)))
        (.of_forall fun h x hx ↦ hDTerm_bd x hx h) hbound_int (.of_forall hdiff_pt)
    have hDTerm_int : Integrable (DTerm x₀) μ :=
      hbound_int.mono' (hDTerm_meas x₀ (Metric.mem_ball_self (by positivity)))
        (.of_forall fun h ↦ hDTerm_bd x₀ (Metric.mem_ball_self (by positivity)) h)
    have hcont_DΦ : ContinuousAt DΦ x₀ := by
      refine continuousAt_of_dominated
        (Filter.eventually_of_mem hball_mem hDTerm_meas)
        (Filter.eventually_of_mem hball_mem fun x hx ↦ .of_forall fun h ↦ hDTerm_bd x hx h)
        hbound_int (.of_forall fun h ↦ ?_)
      have h1 : ContinuousAt (fun x ↦ (dfAt x h).smulRight (ρ h (F x))) x₀ := by
        have heq : (fun x ↦ (dfAt x h).smulRight (ρ h (F x))) =ᶠ[𝓝 x₀] fun x ↦
            ContinuousLinearMap.smulRightL ℝ E W
              ((fderiv ℝ f (ginv x * h.1)).comp
                (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
                  (fderiv ℝ ginv x))) (ρ h (F x)) :=
          Filter.eventually_of_mem hball_mem fun x hx ↦ by
            dsimp only; rw [hdfAt_eq x (hball_sub hx) h]; rfl
        refine ContinuousAt.congr ?_ heq.symm
        have hL_ca : ContinuousAt (fun x ↦ (fderiv ℝ f (ginv x * h.1)).comp
            (((ContinuousLinearMap.mul ℝ (Matrix (Fin N) (Fin N) 𝕜)).flip h.1).comp
              (fderiv ℝ ginv x))) x₀ :=
          (((hf_l2.continuous_fderiv (by simp)).continuousAt.comp
            ((hginv_cd.continuousOn.continuousAt (hU.mem_nhds hx₀)).mul
              continuousAt_const)).clm_comp
            (continuousAt_const.clm_comp
              ((((hginv_cd.of_le (by simp) : ContDiffOn ℝ 1 ginv U).fderiv_of_isOpen (m := 0) hU
                le_rfl).continuousOn).continuousAt (hU.mem_nhds hx₀))))
        exact ((ContinuousLinearMap.smulRightL ℝ E W).continuous.continuousAt.comp hL_ca).clm_apply
          ((ρ h).continuous.continuousAt.comp (hF_cd.continuousOn.continuousAt (hU.mem_nhds hx₀)))
      have h2 : ContinuousAt (fun x ↦ f (ginv x * h.1) • ((ρ h).comp (fderiv ℝ F x))) x₀ :=
        (hf_l2.continuous.continuousAt.comp
          ((hginv_cd.continuousOn.continuousAt (hU.mem_nhds hx₀)).mul continuousAt_const)).smul
          ((ContinuousLinearMap.compL ℝ E W W (ρ h)).continuous.continuousAt.comp
            ((hF_cd.fderiv_of_isOpen (m := 0) hU le_rfl).continuousOn.continuousAt
              (hU.mem_nhds hx₀)))
      exact h1.add h2
    exact ⟨hfd_x₀, hcont_DΦ, hDTerm_int⟩
  have hΦ_cd : ContDiffOn ℝ 1 Φ U := by
    have hDΦ_cont : ContinuousOn DΦ U := fun x hx ↦ (hloc_fd x hx).2.1.continuousWithinAt
    intro x hx
    refine ContDiffAt.contDiffWithinAt ?_
    rw [show (1 : WithTop ℕ∞) = ((0 : ℕ) : WithTop ℕ∞) + 1 by rfl,
      contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨DΦ, ⟨U, hU.mem_nhds hx, fun y hy ↦ (hloc_fd y hy).1⟩,
      (contDiffOn_zero.mpr hDΦ_cont).contDiffAt (hU.mem_nhds hx)⟩
  refine ⟨hΦ_cd, fun x hx ↦ ⟨hΦ_eq x hx, fun V ↦ ?_⟩⟩
  rw [(hloc_fd x hx).1.fderiv]
  dsimp only [DΦ]
  rw [ContinuousLinearMap.integral_apply (hloc_fd x hx).2.2 V]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  dsimp only [DTerm]
  rw [hdfAt_eq x hx h]
  simp only [add_apply, ContinuousLinearMap.smulRight_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, ContinuousLinearMap.mul_apply']

omit [NumberField F₀] in
private theorem realFactorHom_fst (w v : RealPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℝ) :
    (realFactorHom F₀ N w g).1 v = @ite _ (v = w) (Classical.propDecidable _) g 1 := rfl

omit [NumberField F₀] in
private theorem realFactorHom_snd (w : RealPlace F₀) (v : ComplexPlace F₀)
    (g : Matrix.SpecialLinearGroup (Fin N) ℝ) : (realFactorHom F₀ N w g).2 v = 1 := rfl

omit [NumberField F₀] in
private theorem cpxFactorHom_fst (w : ComplexPlace F₀) (v : RealPlace F₀)
    (g : Matrix.SpecialLinearGroup (Fin N) ℂ) : (cpxFactorHom F₀ N w g).1 v = 1 := rfl

omit [NumberField F₀] in
private theorem cpxFactorHom_snd (w v : ComplexPlace F₀) (g : Matrix.SpecialLinearGroup (Fin N) ℂ) :
    (cpxFactorHom F₀ N w g).2 v = @ite _ (v = w) (Classical.propDecidable _) g 1 := rfl

private def projSLPart (hN : 1 ≤ N) :
    List (ProdPlace F₀) → ArchPosCone F₀ N → ArchProd F₀ N
  | [], _ => 1
  | Sum.inl w :: ps, P => realFactorHom F₀ N w ((projSL hN P).1 w) * projSLPart hN ps P
  | Sum.inr w :: ps, P => cpxFactorHom F₀ N w ((projSL hN P).2 w) * projSLPart hN ps P

private def projSLPartAmb (hN : 1 ≤ N) {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ρ : ContRepresentation ℝ (ArchProd F₀ N) W) (ps : List (ProdPlace F₀)) (u : W)
    (P : ArchHermSpace F₀ N) : W :=
  @dite _ (P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))) (Classical.propDecidable _)
    (fun hP ↦ ρ (projSLPart hN ps ⟨P, hP⟩) u) (fun _ ↦ 0)

private theorem projSLPart_basepoint (hN : 1 ≤ N) (ps : List (ProdPlace F₀)) :
    projSLPart hN ps (archConeBasepoint F₀ N) = 1 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      cases p with
      | inl w =>
          rw [projSLPart, projSL_basepoint, ih, mul_one]
          exact map_one (realFactorHom F₀ N w)
      | inr w =>
          rw [projSLPart, projSL_basepoint, ih, mul_one]
          exact map_one (cpxFactorHom F₀ N w)

private theorem projSLPart_fst_of_nodup
    (hN : 1 ≤ N) {ps : List (ProdPlace F₀)} (hnd : ps.Nodup) (P : ArchPosCone F₀ N)
    (w : RealPlace F₀) :
    (projSLPart hN ps P).1 w =
      @ite _ (Sum.inl w ∈ ps) (Classical.propDecidable _) ((projSL hN P).1 w) 1 := by
  classical
  induction ps with
  | nil => simp [projSLPart]; rfl
  | cons p ps ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_ps⟩
      cases p with
      | inl w' =>
          change (realFactorHom F₀ N w' ((projSL hN P).1 w')).1 w * (projSLPart hN ps P).1 w = _
          rw [realFactorHom_fst, ih hnd_ps]
          by_cases hw : w = w'
          · subst hw
            simp [hnot]
          · have hne : (Sum.inl w : ProdPlace F₀) ≠ Sum.inl w' := fun h ↦ hw (by cases h; rfl)
            simp [hw, hne]
      | inr w' =>
          change (cpxFactorHom F₀ N w' ((projSL hN P).2 w')).1 w * (projSLPart hN ps P).1 w = _
          rw [cpxFactorHom_fst, one_mul, ih hnd_ps]
          simp

private theorem projSLPart_snd_of_nodup
    (hN : 1 ≤ N) {ps : List (ProdPlace F₀)} (hnd : ps.Nodup) (P : ArchPosCone F₀ N)
    (w : ComplexPlace F₀) :
    (projSLPart hN ps P).2 w =
      @ite _ (Sum.inr w ∈ ps) (Classical.propDecidable _) ((projSL hN P).2 w) 1 := by
  classical
  induction ps with
  | nil => simp [projSLPart]; rfl
  | cons p ps ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_ps⟩
      cases p with
      | inl w' =>
          change (realFactorHom F₀ N w' ((projSL hN P).1 w')).2 w * (projSLPart hN ps P).2 w = _
          rw [realFactorHom_snd, one_mul, ih hnd_ps]
          simp
      | inr w' =>
          change (cpxFactorHom F₀ N w' ((projSL hN P).2 w')).2 w * (projSLPart hN ps P).2 w = _
          rw [cpxFactorHom_snd, ih hnd_ps]
          by_cases hw : w = w'
          · subst hw
            simp [hnot]
          · have hne : (Sum.inr w : ProdPlace F₀) ≠ Sum.inr w' := fun h ↦ hw (by cases h; rfl)
            simp [hw, hne]

private theorem projSLPart_allPlacesList (hN : 1 ≤ N) (P : ArchPosCone F₀ N) :
    projSLPart hN (allPlacesList F₀) P = projSL hN P := by
  refine Prod.ext (funext fun w ↦ ?_) (funext fun w ↦ ?_)
  · rw [projSLPart_fst_of_nodup hN (allPlacesList_nodup F₀) P w]; simp [mem_allPlacesList]
  · rw [projSLPart_snd_of_nodup hN (allPlacesList_nodup F₀) P w]; simp [mem_allPlacesList]

private theorem projSLPart_comm_real (hN : 1 ≤ N) {ps : List (ProdPlace F₀)} (hnd : ps.Nodup)
    (w : RealPlace F₀) (hnot : Sum.inl w ∉ ps) (P : ArchPosCone F₀ N)
    (h : Matrix.SpecialLinearGroup (Fin N) ℝ) :
    projSLPart hN ps P * realFactorHom F₀ N w h = realFactorHom F₀ N w h * projSLPart hN ps P := by
  classical
  refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · change (projSLPart hN ps P).1 v * (realFactorHom F₀ N w h).1 v =
      (realFactorHom F₀ N w h).1 v * (projSLPart hN ps P).1 v
    rw [realFactorHom_fst, projSLPart_fst_of_nodup hN hnd P v]
    by_cases hv : v = w
    · subst hv; simp [hnot]
    · simp [hv]
  · change (projSLPart hN ps P).2 v * (realFactorHom F₀ N w h).2 v =
      (realFactorHom F₀ N w h).2 v * (projSLPart hN ps P).2 v
    rw [realFactorHom_snd, mul_one, one_mul]

private theorem projSLPart_comm_cpx (hN : 1 ≤ N) {ps : List (ProdPlace F₀)} (hnd : ps.Nodup)
    (w : ComplexPlace F₀) (hnot : Sum.inr w ∉ ps) (P : ArchPosCone F₀ N)
    (h : Matrix.SpecialLinearGroup (Fin N) ℂ) :
    projSLPart hN ps P * cpxFactorHom F₀ N w h = cpxFactorHom F₀ N w h * projSLPart hN ps P := by
  classical
  refine Prod.ext (funext fun v ↦ ?_) (funext fun v ↦ ?_)
  · change (projSLPart hN ps P).1 v * (cpxFactorHom F₀ N w h).1 v =
      (cpxFactorHom F₀ N w h).1 v * (projSLPart hN ps P).1 v
    rw [cpxFactorHom_fst, mul_one, one_mul]
  · change (projSLPart hN ps P).2 v * (cpxFactorHom F₀ N w h).2 v =
      (cpxFactorHom F₀ N w h).2 v * (projSLPart hN ps P).2 v
    rw [cpxFactorHom_snd, projSLPart_snd_of_nodup hN hnd P v]
    by_cases hv : v = w
    · subst hv; simp [hnot]
    · simp [hv]

private theorem matInvSqrt_fderiv_eq_sum (hN : 1 ≤ N) {𝕜 : Type} [RCLike 𝕜]
    {V : Matrix (Fin N) (Fin N) 𝕜} (hV : IsSelfAdjoint V) :
    ((-(1 / 2 : ℝ)) • (V - ((1 / (N : ℝ) * RCLike.re V.trace) • (1 : Matrix (Fin N) (Fin N) 𝕜)))) =
      ∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        ((1 / 2 : ℝ) * RCLike.re (V * (symBasis 𝕜 N a).val).trace) • (-(symBasis 𝕜 N a).val) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hV_herm : V.IsHermitian := Matrix.isHermitian_iff_isSelfAdjoint.mpr hV
  have htr_real : ((RCLike.re V.trace : ℝ) : 𝕜) = V.trace := by
    simpa only [Matrix.mul_one] using trace_herm_real hV_herm Matrix.isHermitian_one
  let d : ℝ := RCLike.re V.trace / (N : ℝ)
  let V₀ : SymLie 𝕜 N :=
    ⟨V - (d : 𝕜) • (1 : Matrix (Fin N) (Fin N) 𝕜),
      hV_herm.sub (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, RCLike.star_def,
          RCLike.conj_ofReal, Matrix.conjTranspose_one]),
      by
        rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, ← htr_real]
        dsimp only [d]
        rw [RCLike.ofReal_div, RCLike.ofReal_natCast, div_mul_cancel₀ _ (by exact_mod_cast hNne),
          sub_self]⟩
  have hV₀_sum : V₀.val = ∑ a, RCLike.re (V * (symBasis 𝕜 N a).val).trace •
      (symBasis 𝕜 N a).val := by
    have hrepr : V₀ = ∑ a, inner ℝ (symBasis 𝕜 N a) V₀ • symBasis 𝕜 N a :=
      ((symBasis 𝕜 N).sum_repr' V₀).symm
    have hsum_val : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie 𝕜 N))))
        (F : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → SymLie 𝕜 N),
        (∑ a ∈ s, F a).val = ∑ a ∈ s, (F a).val := fun s F ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => rfl
      | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, ih]
    conv_lhs => rw [hrepr]
    rw [hsum_val]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [SymLie.val_smul, real_inner_comm, SymLie.inner_def]
    have heq : RCLike.re (V₀.val * (symBasis 𝕜 N a).val).trace =
        RCLike.re (V * (symBasis 𝕜 N a).val).trace := by
      change RCLike.re ((V - (d : 𝕜) • 1) * (symBasis 𝕜 N a).val).trace = _
      rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
        (symBasis 𝕜 N a).tr, smul_zero, sub_zero]
    rw [heq]; exact (RCLike.real_smul_eq_coe_smul (K := 𝕜) _ _).symm
  have hV₀_eq :
      V - (1 / (N : ℝ) * RCLike.re V.trace) • (1 : Matrix (Fin N) (Fin N) 𝕜) = V₀.val := by
    change V - (1 / (N : ℝ) * RCLike.re V.trace) • 1 = V - (d : 𝕜) • 1
    rw [← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    congr 2; dsimp only [d]; ring
  rw [hV₀_eq, hV₀_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_neg, smul_smul, ← neg_smul]; congr 1; ring

private theorem contDiffOn_projSLPart_cons_real (hN : 1 ≤ N)
    [DecidableEq (RealPlace F₀)] [DecidableEq (ComplexPlace F₀)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ))
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (hfR : ∀ v, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℝ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fR v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1))
    (z : W) (w : RealPlace F₀) (ps : List (ProdPlace F₀))
    (hnot : Sum.inl w ∉ ps) (hnd_ps : ps.Nodup)
    (hih_cd : ContDiffOn ℝ 1 (projSLPartAmb hN ρ ps (convList μR μC ρ fR fC ps z))
      (archPosConeOpens F₀ N))
    (hih_fd : ∀ V : ArchHermSpace F₀ N,
      fderiv ℝ (projSLPartAmb hN ρ ps (convList μR μC ρ fR fC ps z))
        (archConeBasepoint F₀ N).1 V =
        (∑ w' : RealPlace F₀,
          if Sum.inl w' ∈ ps then
            ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
              cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
                convList μR μC ρ (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w')))
                  fC ps z else 0) +
        (∑ w' : ComplexPlace F₀,
          if Sum.inr w' ∈ ps then
            ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
              cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
                convList μR μC ρ fR
                  (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w'))) ps z
            else 0)) :
    let Φ : ArchHermSpace F₀ N → W :=
      projSLPartAmb hN ρ (Sum.inl w :: ps) (convList μR μC ρ fR fC (Sum.inl w :: ps) z)
    ContDiffOn ℝ 1 Φ (archPosConeOpens F₀ N) ∧
      ∀ V : ArchHermSpace F₀ N,
        fderiv ℝ Φ (archConeBasepoint F₀ N).1 V =
          (∑ w' : RealPlace F₀,
            if Sum.inl w' ∈ Sum.inl w :: ps then
              ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
                cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
                  convList μR μC ρ (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w')))
                    fC (Sum.inl w :: ps) z else 0) +
          (∑ w' : ComplexPlace F₀,
            if Sum.inr w' ∈ Sum.inl w :: ps then
              ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
                cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
                  convList μR μC ρ fR
                    (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')))
                    (Sum.inl w :: ps) z else 0) := by
  let F : ArchHermSpace F₀ N → W := projSLPartAmb hN ρ ps (convList μR μC ρ fR fC ps z)
  let Φ : ArchHermSpace F₀ N → W :=
    projSLPartAmb hN ρ (Sum.inl w :: ps) (convList μR μC ρ fR fC (Sum.inl w :: ps) z)
  have hF_base : F (archConeBasepoint F₀ N).1 = convList μR μC ρ fR fC ps z := by
    dsimp only [F, projSLPartAmb]; simp [projSLPart_basepoint]
  let ginv : ArchHermSpace F₀ N → Matrix (Fin N) (Fin N) ℝ :=
    fun P ↦ (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ))
  have hginv_cd : ContDiffOn ℝ ∞ ginv (archPosConeOpens F₀ N) :=
    ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℝ) (-(1 / 2 : ℝ))
      (k := ∞)).restrict_scalars ℝ).comp
      (contDiffOn_matPiNorm.comp
        ((CartanCoframe.selfAdjointValL ℝ N).comp
          (CartanCoframe.realPlaceProj w)).contDiff.contDiffOn
        fun _ hP ↦ cone_posDef_real ⟨_, hP⟩ w)
      fun _ hP ↦ matPiNorm_posDef (cone_posDef_real ⟨_, hP⟩ w)
  have hginv_inv : ∀ P (hP : P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))),
      (((projSL hN ⟨P, hP⟩).1 w)⁻¹).1 = ginv P := fun P hP ↦ by
    have hpos := matPiNorm_posDef (cone_posDef_real ⟨P, hP⟩ w)
    have hmul : ((projSL hN ⟨P, hP⟩).1 w).1 * ginv P = 1 := by
      change (matPiNorm N (P.1 w).1) ^ (1 / 2 : ℝ) *
        (matPiNorm N (P.1 w).1) ^ (-(1 / 2 : ℝ)) = 1
      rw [← posDef_rpow_add hpos, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
        posDef_rpow_zero hpos]
    calc (((projSL hN ⟨P, hP⟩).1 w)⁻¹).1
        = (((projSL hN ⟨P, hP⟩).1 w)⁻¹).1 *
            (((projSL hN ⟨P, hP⟩).1 w).1 * ginv P) := by rw [hmul, Matrix.mul_one]
      _ = (((projSL hN ⟨P, hP⟩).1 w)⁻¹ * (projSL hN ⟨P, hP⟩).1 w).1 * ginv P := by
            rw [← Matrix.mul_assoc]; rfl
      _ = ginv P := by
            rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  obtain ⟨hstep_cd, hstep_eq⟩ := contDiffOn_single_conv_orbit μR (hunit.restrict _)
    (hsc.restrict (realFactorHom F₀ N w)) (archPosConeOpens F₀ N).isOpen hginv_cd
    (gsl := fun P hP ↦ (projSL hN ⟨P, hP⟩).1 w) hginv_inv (hfR w).1 (hfR w).2 hih_cd
  have hcont_f : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR w g.1) :=
    (contDiff_l2Op_of_opNorm (hfR w).1).continuous.comp continuous_subtype_val
  have hagree : ∀ P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      Φ P = ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
        fR w (ginv P * h.1) • ρReal ρ w h (F P) ∂μR := fun P hP ↦ by
    have h1 : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
        fR w (ginv P * h.1) • ρReal ρ w h (F P) ∂μR =
        ρReal ρ w ((projSL hN ⟨P, hP⟩).1 w) (convOp μR (ρReal ρ w) (fR w) (F P)) :=
      (hstep_eq P hP).1
    rw [h1]
    dsimp only [Φ, F, projSLPartAmb, projSLPart]
    simp only [convList_cons_inl, hP, ↓reduceDIte, rep_mul_apply]
    congr 1
    exact clm_comm_convOp μR (hsc.restrict (realFactorHom F₀ N w))
      (ρ (projSLPart hN ps ⟨P, hP⟩))
      (fun g u ↦ by
        change ρ (projSLPart hN ps ⟨P, hP⟩) (ρ (realFactorHom F₀ N w g) u) =
          ρ (realFactorHom F₀ N w g) (ρ (projSLPart hN ps ⟨P, hP⟩) u)
        rw [← rep_mul_apply, ← rep_mul_apply, projSLPart_comm_real hN hnd_ps w hnot])
      hcont_f (hfR w).2 _
  refine ⟨hstep_cd.congr hagree, fun V ↦ ?_⟩
  have hev : Φ =ᶠ[𝓝 (archConeBasepoint F₀ N).1] fun P ↦
      ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
        fR w (ginv P * h.1) • ρReal ρ w h (F P) ∂μR :=
    Filter.eventually_of_mem
      ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2) hagree
  have h2 : fderiv ℝ (fun P ↦ ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
      fR w (ginv P * h.1) • ρReal ρ w h (F P) ∂μR) (archConeBasepoint F₀ N).1 V =
      ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
        (fderiv ℝ (fR w) (ginv (archConeBasepoint F₀ N).1 * h.1)
          (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
          ρReal ρ w h (F (archConeBasepoint F₀ N).1) +
        fR w (ginv (archConeBasepoint F₀ N).1 * h.1) •
          ρReal ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V) ∂μR :=
    (hstep_eq _ (archConeBasepoint F₀ N).2).2 V
  rw [hev.fderiv_eq, h2]
  have hginv_0 : ginv (archConeBasepoint F₀ N).1 = 1 := by
    dsimp only [ginv]
    change (matPiNorm N (1 : Matrix (Fin N) (Fin N) ℝ)) ^ (-(1 / 2 : ℝ)) = 1
    rw [matPiNorm_one, one_rpow]
  have hginv_fd : fderiv ℝ ginv (archConeBasepoint F₀ N).1 V =
      ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
        cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V •
          (-(symBasis ℝ N a).val) := by
    have hfd := (hasFDerivAt_matInvSqrt (N := N) (𝕜 := ℝ) hN).comp
      (archConeBasepoint F₀ N).1 (CartanCoframe.realPlaceProj w).hasFDerivAt
    have hginv_eq : ginv = (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ) ↦
        (matPiNorm N P.1) ^ (-(1 / 2 : ℝ))) ∘ CartanCoframe.realPlaceProj w := rfl
    rw [hginv_eq, hfd.fderiv]
    have hcoord : ∀ a, cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V =
        (1 / 2 : ℝ) * RCLike.re ((V.1 w).1 * (symBasis ℝ N a).val).trace := fun a ↦ by
      rw [cartanCoordCLM_apply_real]
      have h1 : ((archConeBasepoint F₀ N).1.1 w).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
      rw [h1, Matrix.one_mul, Matrix.mul_one, RCLike.re_to_real]
    simp_rw [hcoord]
    have hval : ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℝ),
        CartanCoframe.selfAdjointValL ℝ N X = X.1 := fun _ ↦ rfl
    have hpr : CartanCoframe.realPlaceProj w V = V.1 w := rfl
    simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, RCLike.reCLM_apply,
      hval, hpr, Pi.smul_apply, Pi.sub_apply, smul_smul] using
      matInvSqrt_fderiv_eq_sum hN (V.1 w).2
  have hint_t1 : ∀ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
      Integrable (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
        leftDiff (symBasis ℝ N a).val (fR w) h.1 •
          ρReal ρ w h (F (archConeBasepoint F₀ N).1)) μR := fun a ↦
    integrable_conv μR (hsc.restrict (realFactorHom F₀ N w))
      ((contDiff_l2Op_of_opNorm (contDiff_leftDiff _ (hfR w).1)).continuous.comp
        continuous_subtype_val)
      (compact_leftDiff _ (symBasis ℝ N a).tr (hfR w).1 (hfR w).2) _
  have heq_t1 : (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
      (fderiv ℝ (fR w) (ginv (archConeBasepoint F₀ N).1 * h.1)
        (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
        ρReal ρ w h (F (archConeBasepoint F₀ N).1)) =
      fun h ↦ ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
        cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V •
          (leftDiff (symBasis ℝ N a).val (fR w) h.1 •
            ρReal ρ w h (F (archConeBasepoint F₀ N).1)) := funext fun h ↦ by
    rw [hginv_0, Matrix.one_mul, hginv_fd, Matrix.sum_mul, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_mul, map_smul, fderiv_neg_mul_eq_leftDiff (hfR w).1 _
      (symBasis ℝ N a).tr h, smul_eq_mul, smul_smul]
  have hint_1 : Integrable (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
      (fderiv ℝ (fR w) (ginv (archConeBasepoint F₀ N).1 * h.1)
        (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
        ρReal ρ w h (F (archConeBasepoint F₀ N).1)) μR :=
    heq_t1 ▸ integrable_sum_finset fun a _ ↦ (hint_t1 a).smul _
  have hint_2 : Integrable (fun h : Matrix.SpecialLinearGroup (Fin N) ℝ ↦
      fR w (ginv (archConeBasepoint F₀ N).1 * h.1) •
        ρReal ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V)) μR := by
    simp_rw [hginv_0, Matrix.one_mul]
    exact integrable_conv μR (hsc.restrict (realFactorHom F₀ N w)) hcont_f (hfR w).2 _
  rw [integral_add hint_1 hint_2]
  have hI1 : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
      (fderiv ℝ (fR w) (ginv (archConeBasepoint F₀ N).1 * h.1)
        (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
        ρReal ρ w h (F (archConeBasepoint F₀ N).1) ∂μR =
      ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
        cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V •
          convList μR μC ρ
            (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w))) fC
            (Sum.inl w :: ps) z := by
    rw [heq_t1, integral_sum_finset
      (f := fun a h ↦ cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V •
        (leftDiff (symBasis ℝ N a).val (fR w) h.1 •
          ρReal ρ w h (F (archConeBasepoint F₀ N).1)))
      fun a _ ↦ (hint_t1 a).smul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul, hF_base]
    congr 1
    change convOp μR (ρReal ρ w) (leftDiff (symBasis ℝ N a).val (fR w))
        (convList μR μC ρ fR fC ps z) =
      convOp μR (ρReal ρ w)
        (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)) w)
        (convList μR μC ρ
          (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w))) fC ps z)
    rw [Function.update_self]
    congr 1
    exact convList_congr_notMem_real μR μC ρ fR _ fC w
      (fun w' hne ↦ (Function.update_of_ne hne _ fR).symm) ps hnot z
  have hI2 : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
      fR w (ginv (archConeBasepoint F₀ N).1 * h.1) •
        ρReal ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V) ∂μR =
      (∑ w' : RealPlace F₀,
        if Sum.inl w' ∈ ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
            cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ
                (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w'))) fC
                (Sum.inl w :: ps) z else 0) +
      (∑ w' : ComplexPlace F₀,
        if Sum.inr w' ∈ ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
            cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ fR
                (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')))
                (Sum.inl w :: ps) z else 0) := by
    let T := convCLM μR (hunit.restrict _) (hsc.restrict (realFactorHom F₀ N w))
      hcont_f (hfR w).2
    have hT_eq : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℝ,
        fR w (ginv (archConeBasepoint F₀ N).1 * h.1) •
          ρReal ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V) ∂μR =
        T (fderiv ℝ F (archConeBasepoint F₀ N).1 V) := by
      simp_rw [hginv_0, Matrix.one_mul]; rfl
    rw [hT_eq, hih_fd V, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases hw' : Sum.inl w' ∈ ps
      · have hne : w ≠ w' := fun h ↦ hnot (h ▸ hw')
        simp only [hw', ↓reduceIte]; rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul]
        congr 1
        change convOp μR (ρReal ρ w) (fR w) _ =
          convOp μR (ρReal ρ w)
            (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w')) w) _
        rw [Function.update_of_ne hne]
      · rw [ite_eq_right hw', ite_eq_right hw', map_zero]
    · refine Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases hw' : Sum.inr w' ∈ ps
      · simp only [hw', ↓reduceIte]; rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul]; rfl
      · rw [ite_eq_right hw', ite_eq_right hw', map_zero]
  rw [hI1, hI2, ← add_assoc]
  congr 1
  · have hsplit : ∀ w' : RealPlace F₀,
        (if Sum.inl w' ∈ Sum.inl w :: ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
            cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ
                (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w'))) fC
                (Sum.inl w :: ps) z else 0) =
        (if w' = w then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
            cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ
                (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w'))) fC
                (Sum.inl w :: ps) z else 0) +
        (if Sum.inl w' ∈ ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
            cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ
                (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w'))) fC
                (Sum.inl w :: ps) z else 0) := fun w' ↦ by
      by_cases hw' : w' = w
      · subst hw'; simp [hnot]
      · have hne : (Sum.inl w' : ProdPlace F₀) ≠ Sum.inl w :=
          fun h ↦ hw' (by cases h; rfl)
        simp [hw', hne]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  · refine Finset.sum_congr rfl fun w' _ ↦ by simp

private theorem contDiffOn_projSLPart_cons_cpx (hN : 1 ≤ N)
    [DecidableEq (RealPlace F₀)] [DecidableEq (ComplexPlace F₀)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ))
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (hfC : ∀ v, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℂ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fC v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1))
    (z : W) (w : ComplexPlace F₀) (ps : List (ProdPlace F₀))
    (hnot : Sum.inr w ∉ ps) (hnd_ps : ps.Nodup)
    (hih_cd : ContDiffOn ℝ 1 (projSLPartAmb hN ρ ps (convList μR μC ρ fR fC ps z))
      (archPosConeOpens F₀ N))
    (hih_fd : ∀ V : ArchHermSpace F₀ N,
      fderiv ℝ (projSLPartAmb hN ρ ps (convList μR μC ρ fR fC ps z))
        (archConeBasepoint F₀ N).1 V =
        (∑ w' : RealPlace F₀,
          if Sum.inl w' ∈ ps then
            ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
              cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
                convList μR μC ρ (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w')))
                  fC ps z else 0) +
        (∑ w' : ComplexPlace F₀,
          if Sum.inr w' ∈ ps then
            ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
              cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
                convList μR μC ρ fR
                  (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w'))) ps z
            else 0)) :
    let Φ : ArchHermSpace F₀ N → W :=
      projSLPartAmb hN ρ (Sum.inr w :: ps) (convList μR μC ρ fR fC (Sum.inr w :: ps) z)
    ContDiffOn ℝ 1 Φ (archPosConeOpens F₀ N) ∧
      ∀ V : ArchHermSpace F₀ N,
        fderiv ℝ Φ (archConeBasepoint F₀ N).1 V =
          (∑ w' : RealPlace F₀,
            if Sum.inl w' ∈ Sum.inr w :: ps then
              ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
                cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
                  convList μR μC ρ (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w')))
                    fC (Sum.inr w :: ps) z else 0) +
          (∑ w' : ComplexPlace F₀,
            if Sum.inr w' ∈ Sum.inr w :: ps then
              ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
                cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
                  convList μR μC ρ fR
                    (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')))
                    (Sum.inr w :: ps) z else 0) := by
  let F : ArchHermSpace F₀ N → W := projSLPartAmb hN ρ ps (convList μR μC ρ fR fC ps z)
  let Φ : ArchHermSpace F₀ N → W :=
    projSLPartAmb hN ρ (Sum.inr w :: ps) (convList μR μC ρ fR fC (Sum.inr w :: ps) z)
  have hF_base : F (archConeBasepoint F₀ N).1 = convList μR μC ρ fR fC ps z := by
    dsimp only [F, projSLPartAmb]; simp [projSLPart_basepoint]
  let ginv : ArchHermSpace F₀ N → Matrix (Fin N) (Fin N) ℂ :=
    fun P ↦ (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ))
  have hginv_cd : ContDiffOn ℝ ∞ ginv (archPosConeOpens F₀ N) :=
    ((Matrix.contDiffOn_rpow (n := Fin N) (𝕜 := ℂ) (-(1 / 2 : ℝ))
      (k := ∞)).restrict_scalars ℝ).comp
      (contDiffOn_matPiNorm.comp
        ((CartanCoframe.selfAdjointValL ℂ N).comp
          (CartanCoframe.cpxPlaceProj w)).contDiff.contDiffOn
        fun _ hP ↦ cone_posDef_cpx ⟨_, hP⟩ w)
      fun _ hP ↦ matPiNorm_posDef (cone_posDef_cpx ⟨_, hP⟩ w)
  have hginv_inv : ∀ P (hP : P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N))),
      (((projSL hN ⟨P, hP⟩).2 w)⁻¹).1 = ginv P := fun P hP ↦ by
    have hpos := matPiNorm_posDef (cone_posDef_cpx ⟨P, hP⟩ w)
    have hmul : ((projSL hN ⟨P, hP⟩).2 w).1 * ginv P = 1 := by
      change (matPiNorm N (P.2 w).1) ^ (1 / 2 : ℝ) *
        (matPiNorm N (P.2 w).1) ^ (-(1 / 2 : ℝ)) = 1
      rw [← posDef_rpow_add hpos, show (1 / 2 : ℝ) + -(1 / 2) = 0 by norm_num,
        posDef_rpow_zero hpos]
    calc (((projSL hN ⟨P, hP⟩).2 w)⁻¹).1
        = (((projSL hN ⟨P, hP⟩).2 w)⁻¹).1 *
            (((projSL hN ⟨P, hP⟩).2 w).1 * ginv P) := by rw [hmul, Matrix.mul_one]
      _ = (((projSL hN ⟨P, hP⟩).2 w)⁻¹ * (projSL hN ⟨P, hP⟩).2 w).1 * ginv P := by
            rw [← Matrix.mul_assoc]; rfl
      _ = ginv P := by
            rw [inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
  obtain ⟨hstep_cd, hstep_eq⟩ := contDiffOn_single_conv_orbit μC (hunit.restrict _)
    (hsc.restrict (cpxFactorHom F₀ N w)) (archPosConeOpens F₀ N).isOpen hginv_cd
    (gsl := fun P hP ↦ (projSL hN ⟨P, hP⟩).2 w) hginv_inv (hfC w).1 (hfC w).2 hih_cd
  have hcont_f : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC w g.1) :=
    (contDiff_l2Op_of_opNorm (hfC w).1).continuous.comp continuous_subtype_val
  have hagree : ∀ P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
      Φ P = ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
        fC w (ginv P * h.1) • ρCpx ρ w h (F P) ∂μC := fun P hP ↦ by
    have h1 : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
        fC w (ginv P * h.1) • ρCpx ρ w h (F P) ∂μC =
        ρCpx ρ w ((projSL hN ⟨P, hP⟩).2 w) (convOp μC (ρCpx ρ w) (fC w) (F P)) :=
      (hstep_eq P hP).1
    rw [h1]
    dsimp only [Φ, F, projSLPartAmb, projSLPart]
    simp only [convList_cons_inr, hP, ↓reduceDIte, rep_mul_apply]
    congr 1
    exact clm_comm_convOp μC (hsc.restrict (cpxFactorHom F₀ N w))
      (ρ (projSLPart hN ps ⟨P, hP⟩))
      (fun g u ↦ by
        change ρ (projSLPart hN ps ⟨P, hP⟩) (ρ (cpxFactorHom F₀ N w g) u) =
          ρ (cpxFactorHom F₀ N w g) (ρ (projSLPart hN ps ⟨P, hP⟩) u)
        rw [← rep_mul_apply, ← rep_mul_apply, projSLPart_comm_cpx hN hnd_ps w hnot])
      hcont_f (hfC w).2 _
  refine ⟨hstep_cd.congr hagree, fun V ↦ ?_⟩
  have hev : Φ =ᶠ[𝓝 (archConeBasepoint F₀ N).1] fun P ↦
      ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
        fC w (ginv P * h.1) • ρCpx ρ w h (F P) ∂μC :=
    Filter.eventually_of_mem
      ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2) hagree
  have h2 : fderiv ℝ (fun P ↦ ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
      fC w (ginv P * h.1) • ρCpx ρ w h (F P) ∂μC) (archConeBasepoint F₀ N).1 V =
      ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
        (fderiv ℝ (fC w) (ginv (archConeBasepoint F₀ N).1 * h.1)
          (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
          ρCpx ρ w h (F (archConeBasepoint F₀ N).1) +
        fC w (ginv (archConeBasepoint F₀ N).1 * h.1) •
          ρCpx ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V) ∂μC :=
    (hstep_eq _ (archConeBasepoint F₀ N).2).2 V
  rw [hev.fderiv_eq, h2]
  have hginv_0 : ginv (archConeBasepoint F₀ N).1 = 1 := by
    dsimp only [ginv]
    change (matPiNorm N (1 : Matrix (Fin N) (Fin N) ℂ)) ^ (-(1 / 2 : ℝ)) = 1
    rw [matPiNorm_one, one_rpow]
  have hginv_fd : fderiv ℝ ginv (archConeBasepoint F₀ N).1 V =
      ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
        cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V •
          (-(symBasis ℂ N a).val) := by
    have hfd := (hasFDerivAt_matInvSqrt (N := N) (𝕜 := ℂ) hN).comp
      (archConeBasepoint F₀ N).1 (CartanCoframe.cpxPlaceProj w).hasFDerivAt
    have hginv_eq : ginv = (fun P : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ) ↦
        (matPiNorm N P.1) ^ (-(1 / 2 : ℝ))) ∘ CartanCoframe.cpxPlaceProj w := rfl
    rw [hginv_eq, hfd.fderiv]
    have hcoord : ∀ a, cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V =
        (1 / 2 : ℝ) * RCLike.re ((V.2 w).1 * (symBasis ℂ N a).val).trace := fun a ↦ by
      rw [cartanCoordCLM_apply_cpx]
      have h1 : ((archConeBasepoint F₀ N).1.2 w).1 ^ (-(1 / 2 : ℝ)) = 1 := one_rpow _
      rw [h1, Matrix.one_mul, Matrix.mul_one, RCLike.re_to_complex]
    simp_rw [hcoord]
    have hval : ∀ X : selfAdjoint.submodule ℝ (Matrix (Fin N) (Fin N) ℂ),
        CartanCoframe.selfAdjointValL ℂ N X = X.1 := fun _ ↦ rfl
    have hpr : CartanCoframe.cpxPlaceProj w V = V.2 w := rfl
    simpa only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, FunLike.coe_sub,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.coe_restrictScalars',
      LinearMap.coe_toContinuousLinearMap', Matrix.traceLinearMap_apply, RCLike.reCLM_apply,
      hval, hpr, Pi.smul_apply, Pi.sub_apply, smul_smul] using
      matInvSqrt_fderiv_eq_sum hN (V.2 w).2
  have hint_t1 : ∀ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
      Integrable (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
        leftDiff (symBasis ℂ N a).val (fC w) h.1 •
          ρCpx ρ w h (F (archConeBasepoint F₀ N).1)) μC := fun a ↦
    integrable_conv μC (hsc.restrict (cpxFactorHom F₀ N w))
      ((contDiff_l2Op_of_opNorm (contDiff_leftDiff _ (hfC w).1)).continuous.comp
        continuous_subtype_val)
      (compact_leftDiff _ (symBasis ℂ N a).tr (hfC w).1 (hfC w).2) _
  have heq_t1 : (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
      (fderiv ℝ (fC w) (ginv (archConeBasepoint F₀ N).1 * h.1)
        (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
        ρCpx ρ w h (F (archConeBasepoint F₀ N).1)) =
      fun h ↦ ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
        cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V •
          (leftDiff (symBasis ℂ N a).val (fC w) h.1 •
            ρCpx ρ w h (F (archConeBasepoint F₀ N).1)) := funext fun h ↦ by
    rw [hginv_0, Matrix.one_mul, hginv_fd, Matrix.sum_mul, map_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.smul_mul, map_smul, fderiv_neg_mul_eq_leftDiff (hfC w).1 _
      (symBasis ℂ N a).tr h, smul_eq_mul, smul_smul]
  have hint_1 : Integrable (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
      (fderiv ℝ (fC w) (ginv (archConeBasepoint F₀ N).1 * h.1)
        (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
        ρCpx ρ w h (F (archConeBasepoint F₀ N).1)) μC :=
    heq_t1 ▸ integrable_sum_finset fun a _ ↦ (hint_t1 a).smul _
  have hint_2 : Integrable (fun h : Matrix.SpecialLinearGroup (Fin N) ℂ ↦
      fC w (ginv (archConeBasepoint F₀ N).1 * h.1) •
        ρCpx ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V)) μC := by
    simp_rw [hginv_0, Matrix.one_mul]
    exact integrable_conv μC (hsc.restrict (cpxFactorHom F₀ N w)) hcont_f (hfC w).2 _
  rw [integral_add hint_1 hint_2]
  have hI1 : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
      (fderiv ℝ (fC w) (ginv (archConeBasepoint F₀ N).1 * h.1)
        (fderiv ℝ ginv (archConeBasepoint F₀ N).1 V * h.1)) •
        ρCpx ρ w h (F (archConeBasepoint F₀ N).1) ∂μC =
      ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
        cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V •
          convList μR μC ρ fR
            (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)))
            (Sum.inr w :: ps) z := by
    rw [heq_t1, integral_sum_finset
      (f := fun a h ↦ cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V •
        (leftDiff (symBasis ℂ N a).val (fC w) h.1 •
          ρCpx ρ w h (F (archConeBasepoint F₀ N).1)))
      fun a _ ↦ (hint_t1 a).smul _]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [integral_smul, hF_base]
    congr 1
    change convOp μC (ρCpx ρ w) (leftDiff (symBasis ℂ N a).val (fC w))
        (convList μR μC ρ fR fC ps z) =
      convOp μC (ρCpx ρ w)
        (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w)) w)
        (convList μR μC ρ fR
          (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w))) ps z)
    rw [Function.update_self]
    congr 1
    exact convList_congr_notMem_cpx μR μC ρ fR fC _ w
      (fun w' hne ↦ (Function.update_of_ne hne _ fC).symm) ps hnot z
  have hI2 : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
      fC w (ginv (archConeBasepoint F₀ N).1 * h.1) •
        ρCpx ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V) ∂μC =
      (∑ w' : RealPlace F₀,
        if Sum.inl w' ∈ ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
            cartanCoordCLM (Sum.inl (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ
                (Function.update fR w' (leftDiff (symBasis ℝ N a).val (fR w'))) fC
                (Sum.inr w :: ps) z else 0) +
      (∑ w' : ComplexPlace F₀,
        if Sum.inr w' ∈ ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
            cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ fR
                (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')))
                (Sum.inr w :: ps) z else 0) := by
    let T := convCLM μC (hunit.restrict _) (hsc.restrict (cpxFactorHom F₀ N w))
      hcont_f (hfC w).2
    have hT_eq : ∫ h : Matrix.SpecialLinearGroup (Fin N) ℂ,
        fC w (ginv (archConeBasepoint F₀ N).1 * h.1) •
          ρCpx ρ w h (fderiv ℝ F (archConeBasepoint F₀ N).1 V) ∂μC =
        T (fderiv ℝ F (archConeBasepoint F₀ N).1 V) := by
      simp_rw [hginv_0, Matrix.one_mul]; rfl
    rw [hT_eq, hih_fd V, map_add, map_sum, map_sum]
    congr 1
    · refine Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases hw' : Sum.inl w' ∈ ps
      · simp only [hw', ↓reduceIte]; rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ by rw [map_smul]; rfl
      · rw [ite_eq_right hw', ite_eq_right hw', map_zero]
    · refine Finset.sum_congr rfl fun w' _ ↦ ?_
      by_cases hw' : Sum.inr w' ∈ ps
      · have hne : w ≠ w' := fun h ↦ hnot (h ▸ hw')
        simp only [hw', ↓reduceIte]; rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul]
        congr 1
        change convOp μC (ρCpx ρ w) (fC w) _ =
          convOp μC (ρCpx ρ w)
            (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')) w) _
        rw [Function.update_of_ne hne]
      · rw [ite_eq_right hw', ite_eq_right hw', map_zero]
  rw [hI1, hI2, add_left_comm]
  congr 1
  · refine Finset.sum_congr rfl fun w' _ ↦ by simp
  · have hsplit : ∀ w' : ComplexPlace F₀,
        (if Sum.inr w' ∈ Sum.inr w :: ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
            cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ fR
                (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')))
                (Sum.inr w :: ps) z else 0) =
        (if w' = w then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
            cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ fR
                (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')))
                (Sum.inr w :: ps) z else 0) +
        (if Sum.inr w' ∈ ps then
          ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
            cartanCoordCLM (Sum.inr (w', a)) (archConeBasepoint F₀ N).1 V •
              convList μR μC ρ fR
                (Function.update fC w' (leftDiff (symBasis ℂ N a).val (fC w')))
                (Sum.inr w :: ps) z else 0) := fun w' ↦ by
      by_cases hw' : w' = w
      · subst hw'; simp [hnot]
      · have hne : (Sum.inr w' : ProdPlace F₀) ≠ Sum.inr w :=
          fun h ↦ hw' (by cases h; rfl)
        simp [hw', hne]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single w]
    · simp
    · intro w' _ hne; simp [hne]
    · intro hm; exact absurd (Finset.mem_univ _) hm

private theorem contDiffOn_projSLPart_convList (hN : 1 ≤ N)
    [DecidableEq (RealPlace F₀)] [DecidableEq (ComplexPlace F₀)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    (fR : RealPlace F₀ → Matrix (Fin N) (Fin N) ℝ → ℝ)
    (fC : ComplexPlace F₀ → Matrix (Fin N) (Fin N) ℂ → ℝ)
    (hfR : ∀ v, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℝ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fR v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℝ ↦ fR v g.1))
    (hfC : ∀ v, @ContDiff ℝ _ (Matrix (Fin N) (Fin N) ℂ) Matrix.linftyOpNormedAddCommGroup
      Matrix.linftyOpNormedSpace ℝ _ _ (⊤ : ℕ∞) (fC v) ∧
      HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) ℂ ↦ fC v g.1))
    (z : W) (ps : List (ProdPlace F₀)) (hnd : ps.Nodup) :
    let Φ : ArchHermSpace F₀ N → W := projSLPartAmb hN ρ ps (convList μR μC ρ fR fC ps z)
    ContDiffOn ℝ 1 Φ (archPosConeOpens F₀ N) ∧
      ∀ V : ArchHermSpace F₀ N,
        fderiv ℝ Φ (archConeBasepoint F₀ N).1 V =
          (∑ w : RealPlace F₀,
            if Sum.inl w ∈ ps then
              ∑ a : Fin (Module.finrank ℝ (SymLie ℝ N)),
                cartanCoordCLM (Sum.inl (w, a)) (archConeBasepoint F₀ N).1 V •
                  convList μR μC ρ (Function.update fR w (leftDiff (symBasis ℝ N a).val (fR w)))
                    fC ps z else 0) +
          (∑ w : ComplexPlace F₀,
            if Sum.inr w ∈ ps then
              ∑ a : Fin (Module.finrank ℝ (SymLie ℂ N)),
                cartanCoordCLM (Sum.inr (w, a)) (archConeBasepoint F₀ N).1 V •
                  convList μR μC ρ fR
                    (Function.update fC w (leftDiff (symBasis ℂ N a).val (fC w))) ps z
              else 0) := by
  induction ps with
  | nil =>
      refine ⟨(contDiffOn_const (c := z)).congr fun P hP ↦ by
        simp [hP, projSLPartAmb, projSLPart], fun V ↦ ?_⟩
      have hev : projSLPartAmb hN ρ [] (convList μR μC ρ fR fC [] z) =ᶠ[
          𝓝 (archConeBasepoint F₀ N).1] fun _ ↦ z :=
        Filter.eventually_of_mem
          ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2)
          fun P hP ↦ by simp [hP, projSLPartAmb, projSLPart]
      rw [hev.fderiv_eq, fderiv_const_apply]; simp
  | cons p ps ih =>
      rcases List.nodup_cons.mp hnd with ⟨hnot, hnd_ps⟩
      obtain ⟨hih_cd, hih_fd⟩ := ih hnd_ps
      cases p with
      | inl w =>
        exact contDiffOn_projSLPart_cons_real hN μR μC hunit hsc fR fC hfR z w ps
          hnot hnd_ps hih_cd hih_fd
      | inr w =>
        exact contDiffOn_projSLPart_cons_cpx hN μR μC hunit hsc fR fC hfC z w ps
          hnot hnd_ps hih_cd hih_fd

/-- `C¹` regularity and exact basepoint Fréchet derivative of `P ↦ ρ (projSL hN P) u` for every
product Gårding vector `u ∈ gardingProdSub μR μC ρ` (`\label{prop:br-pfl-orbit}`). -/
theorem contDiffOn_garding_orbit (hN : 1 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℝ)]
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) ℂ)]
    (μR : Measure (Matrix.SpecialLinearGroup (Fin N) ℝ)) [μR.IsHaarMeasure]
    (μC : Measure (Matrix.SpecialLinearGroup (Fin N) ℂ)) [μC.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (ArchProd F₀ N) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {u : W} (hu : u ∈ gardingProdSub μR μC ρ) :
    ContDiffOn ℝ 1 (orbitAmb hN ρ u) (archPosConeOpens F₀ N) ∧
      ∀ V : ArchHermSpace F₀ N,
        fderiv ℝ (orbitAmb hN ρ u) (archConeBasepoint F₀ N).1 V =
          ∑ α : ProdSymIdx F₀ N,
            cartanCoordCLM α (archConeBasepoint F₀ N).1 V • lieDerivSym ρ α u := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · rintro x ⟨fR, fC, z, hfR, hfC, rfl⟩
    obtain ⟨hcd, hfd⟩ := contDiffOn_projSLPart_convList hN μR μC hunit hsc fR fC hfR hfC z
      (allPlacesList F₀) (allPlacesList_nodup F₀)
    have hagree : ∀ P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)),
        orbitAmb hN ρ (convList μR μC ρ fR fC (allPlacesList F₀) z) P =
          projSLPartAmb hN ρ (allPlacesList F₀)
            (convList μR μC ρ fR fC (allPlacesList F₀) z) P := fun P hP ↦ by
      simp [orbitAmb, projSLPartAmb, hP, projSLPart_allPlacesList]
    refine ⟨hcd.congr hagree, fun V ↦ ?_⟩
    have hev : orbitAmb hN ρ (convList μR μC ρ fR fC (allPlacesList F₀) z) =ᶠ[
        𝓝 (archConeBasepoint F₀ N).1]
        projSLPartAmb hN ρ (allPlacesList F₀)
          (convList μR μC ρ fR fC (allPlacesList F₀) z) :=
      Filter.eventually_of_mem
        ((archPosConeOpens F₀ N).isOpen.mem_nhds (archConeBasepoint F₀ N).2) hagree
    rw [hev.fderiv_eq, hfd V, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [mem_allPlacesList, ↓reduceIte]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [show lieDerivSym ρ (Sum.inl (w, a)) _ = lieDeriv (ρReal ρ w) (symBasis ℝ N a).val
          (symBasis ℝ N a).tr _ from rfl, convList_lieDeriv_real μR μC hunit hsc fR fC hfR hfC w]
    · refine Finset.sum_congr rfl fun w _ ↦ ?_; simp only [mem_allPlacesList, ↓reduceIte]
      exact Finset.sum_congr rfl fun a _ ↦ by
        rw [show lieDerivSym ρ (Sum.inr (w, a)) _ = lieDeriv (ρCpx ρ w) (symBasis ℂ N a).val
          (symBasis ℂ N a).tr _ from rfl, convList_lieDeriv_cpx μR μC hunit hsc fR fC hfR hfC w]
  · have hz : orbitAmb (F₀ := F₀) hN ρ (0 : W) = fun _ ↦ 0 := funext fun P ↦ by
      by_cases hP : P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) <;> simp [orbitAmb, hP]
    refine ⟨hz ▸ contDiffOn_const, fun V ↦ ?_⟩
    rw [hz, fderiv_const_apply]; symm; refine Finset.sum_eq_zero fun α _ ↦ ?_
    have h0 : lieDerivSym ρ α (0 : W) = 0 := by
      rcases α with ⟨w, a⟩ | ⟨w, a⟩
      · exact (hasLieDeriv_zero (ρReal ρ w) (symBasis ℝ N a).val (symBasis ℝ N a).tr).eq_lieDeriv
      · exact (hasLieDeriv_zero (ρCpx ρ w) (symBasis ℂ N a).val (symBasis ℂ N a).tr).eq_lieDeriv
    rw [h0, smul_zero]
  · intro x y hx hy ⟨hx_cd, hx_fd⟩ ⟨hy_cd, hy_fd⟩
    have hadd : orbitAmb hN ρ (x + y) = orbitAmb hN ρ x + orbitAmb hN ρ y := funext fun P ↦ by
      by_cases hP : P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) <;>
        simp [orbitAmb, hP, map_add]
    refine ⟨hadd ▸ hx_cd.add hy_cd, fun V ↦ ?_⟩
    have hdx := (hx_cd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeBasepoint F₀ N).2)).differentiableAt one_ne_zero
    have hdy := (hy_cd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeBasepoint F₀ N).2)).differentiableAt one_ne_zero
    rw [hadd, fderiv_add hdx hdy, add_apply, hx_fd V, hy_fd V, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun α _ ↦ ?_; rw [← smul_add]; congr 1
    have hd1 := gardingProd_isDiffProd μR μC hunit hsc hx
    have hd2 := gardingProd_isDiffProd μR μC hunit hsc hy
    rcases α with ⟨w, a⟩ | ⟨w, a⟩
    · exact ((hasLieDeriv_add
        (isDiffVec_hasDeriv (hd1.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)
        (isDiffVec_hasDeriv (hd2.1 w) (symBasis ℝ N a).val (symBasis ℝ N a).tr)).eq_lieDeriv).symm
    · exact ((hasLieDeriv_add
        (isDiffVec_hasDeriv (hd1.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)
        (isDiffVec_hasDeriv (hd2.2 w) (symBasis ℂ N a).val (symBasis ℂ N a).tr)).eq_lieDeriv).symm
  · intro c x hx ⟨hx_cd, hx_fd⟩
    have hsm : orbitAmb hN ρ (c • x) = c • orbitAmb hN ρ x := funext fun P ↦ by
      by_cases hP : P ∈ (archPosConeOpens F₀ N : Set (ArchHermSpace F₀ N)) <;>
        simp [orbitAmb, hP, map_smul]
    refine ⟨hsm ▸ hx_cd.const_smul c, fun V ↦ ?_⟩
    have hdx := (hx_cd.contDiffAt ((archPosConeOpens F₀ N).isOpen.mem_nhds
      (archConeBasepoint F₀ N).2)).differentiableAt one_ne_zero
    rw [hsm, fderiv_const_smul hdx, _root_.smul_apply, hx_fd V, Finset.smul_sum]
    exact Finset.sum_congr rfl fun α _ ↦ by
      rw [lieDerivSym_lin_smul μR μC hunit hsc α c hx, smul_comm]
end GardingOrbit
/-- Ground witness over `ℚ` at rank `12` (`\label{prop:br-go-ground}`). -/
theorem ground_garding_orbit (ρ : ContRepresentation ℝ (ArchProd ℚ 12) ℝ) (u : ℝ) :
    orbitAmb (F₀ := ℚ) (N := 12) (by omega) ρ u (archConeBasepoint ℚ 12).1 = u := by
  rw [orbitAmb_eq, projSL_basepoint, rep_one_apply]
end PaperLib.Algebra.KTheory.BorelRegulator.GardingOrbit
end
