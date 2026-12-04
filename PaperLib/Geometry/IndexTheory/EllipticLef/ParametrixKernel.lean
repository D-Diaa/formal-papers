/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.EllipticLef.SemiclassicalParametrix
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.Pseudodifferential.Kernel
import PaperLib.Geometry.IndexTheory.EllipticLef.SemiclassicalBounds
import TauCeti.Analysis.Distribution.TemperedDistribution.SmulLeft

/-!
# Parametrix Kernel Representation, Off-Fixed-Point Decay, and Localization

This module replaces the resolvent kernel by the global semiclassical parametrix kernel and
establishes the exact integral representation and localization estimates needed for the small-`ε`
trace limit:

1. **Parametrix–resolvent replacement**: `exists_norm_evRecover_parametrix_sub_resolvent_le` shows
   that for `N ≥ dim M`, the paired evaluation kernel of `globalParametrix` agrees with that of
   `resolventPowLift` up to `O(ε)` uniformly in chart indices and coordinates.
2. **Exact parametrix kernel representation**: `paramKernelTerm`, `paramKernel`, `paramSlotKernel`,
   and `evRecover_globalParametrix_comp_adjoint_eq_integral` express
   `(evRecover j z ∘L globalParametrix) ∘L (evRecover i y ∘L globalParametrix)†` as an explicit
   finite sum of Bochner integrals of quantization kernels and transition matrices.
3. **Off-fixed-point decay and near-fixed-point localization**:
   `exists_norm_evRecover_globalParametrix_offFixedPt_le` gives a uniform `O(ε)` bound outside
   the union of fixed-point inner balls, and
   `exists_norm_evRecover_globalParametrix_fixChart_sub_le` localizes the kernel near each fixed
   point `p` to `∫ w in ball 0 (A.fixOuterRadius p), paramKernel l₀ z w ∘L (paramKernel l₀ y w)†`
   up to `O(ε)`.
-/

open scoped Manifold ContDiff InnerProductSpace FourierTransform SchwartzMap LineDeriv
  BesselPotentialSpace
open Bundle MeasureTheory Metric Set Filter Topology ContinuousLinearMap
open PaperLib

namespace TauCeti

open PaperLib.Geometry.IndexTheory

noncomputable section

public section

section ParametrixKernel

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [CompactSpace M]
  [T2Space M] [IsManifold I ∞ M]
  {f : M → M} {U : M → Set M} {A : FixedPtAtlas I f U}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

/-! ### Part 1: Adjoint Gluing Identities and Integral Kernel Evaluation -/

private theorem comp_finset_sum' {ι E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (s : Finset ι) (A : E₂ →L[ℂ] E₃) (B : ι → E₁ →L[ℂ] E₂) :
    A ∘L (∑ i ∈ s, B i) = ∑ i ∈ s, A ∘L B i :=
  ContinuousLinearMap.ext fun v ↦ by simp [map_sum]

private theorem finset_sum_comp' {ι E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (s : Finset ι) (A : ι → E₂ →L[ℂ] E₃) (B : E₁ →L[ℂ] E₂) :
    (∑ i ∈ s, A i) ∘L B = ∑ i ∈ s, A i ∘L B :=
  ContinuousLinearMap.ext fun v ↦ by simp

private theorem norm_adjoint_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) : ‖ContinuousLinearMap.adjoint T‖ = ‖T‖ :=
  ContinuousLinearMap.adjoint.norm_map T

private theorem norm_comp_adjoint_sub_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (AP AR BP BR : H₁ →L[ℂ] H₂) :
    ‖AP ∘L BP.adjoint - AR ∘L BR.adjoint‖ ≤ ‖AP - AR‖ * ‖BP‖ + ‖AR‖ * ‖BP - BR‖ := by
  have hsplit : AP ∘L BP.adjoint - AR ∘L BR.adjoint =
      (AP - AR) ∘L BP.adjoint + AR ∘L (BP - BR).adjoint := by
    rw [sub_comp, map_sub, comp_sub]; abel
  rw [hsplit]
  calc ‖(AP - AR) ∘L BP.adjoint + AR ∘L (BP - BR).adjoint‖
      ≤ ‖(AP - AR) ∘L BP.adjoint‖ + ‖AR ∘L (BP - BR).adjoint‖ := norm_add_le _ _
    _ ≤ ‖AP - AR‖ * ‖BP.adjoint‖ + ‖AR‖ * ‖(BP - BR).adjoint‖ :=
        add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
    _ = ‖AP - AR‖ * ‖BP‖ + ‖AR‖ * ‖BP - BR‖ := by
        rw [norm_adjoint_eq BP, norm_adjoint_eq (BP - BR)]

private theorem sum_comp_adjoint_eq_sum {ι H₁ H₂ : Type*} [Fintype ι]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (A B : ι → H₁ →L[ℂ] H₂) :
    (∑ s : ι, A s) ∘L (∑ s : ι, B s).adjoint =
      ∑ s₁ : ι, ∑ s₂ : ι, A s₁ ∘L (B s₂).adjoint := by
  rw [map_sum, finset_sum_comp']
  exact Finset.sum_congr rfl fun s₁ _ ↦ comp_finset_sum' _ _ _

private theorem triple_comp_adjoint_triple {H₀ H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃] [CompleteSpace H₃]
    (A₁ A₂ : H₂ →L[ℂ] H₃) (B₁ B₂ : H₁ →L[ℂ] H₂) (C : H₀ →L[ℂ] H₁) :
    (A₁ ∘L B₁ ∘L C) ∘L (A₂ ∘L B₂ ∘L C).adjoint =
      A₁ ∘L (B₁ ∘L (C ∘L C.adjoint) ∘L B₂.adjoint) ∘L A₂.adjoint := by
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp]
  simp only [ContinuousLinearMap.comp_assoc]

/-- Paired evaluation operator `(evRecover O hk j z ∘L P) ∘L (evRecover O hk i y ∘L P)†`
packaged as a single definition on `GlobalSobolev O 0`. -/
def globalPair (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (P : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O k)
    (i j : Fin A.m) (y z : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  (evRecover O hk j z ∘L P) ∘L
    ContinuousLinearMap.adjoint (E := GlobalSobolev O 0) (evRecover O hk i y ∘L P)

/-- Unfolding lemma for `globalPair`. -/
theorem globalPair_eq (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (P : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O k)
    (i j : Fin A.m) (y z : CoordinateSpace (Module.finrank ℝ E)) :
    globalPair O hk P i j y z =
      (evRecover O hk j z ∘L P) ∘L
        ContinuousLinearMap.adjoint (E := GlobalSobolev O 0) (evRecover O hk i y ∘L P) := by
  rfl

private theorem norm_globalPair_sub_le (O : OrthoFrame A F V) {k : ℤ}
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) < 2 * (k : ℝ))
    (P R : GlobalSobolev O 0 →L[ℂ] GlobalSobolev O k)
    (i j : Fin A.m) (y z : CoordinateSpace (Module.finrank ℝ E)) :
    ‖globalPair O hk P i j y z - globalPair O hk R i j y z‖ ≤
      ‖evRecover O hk j z ∘L P - evRecover O hk j z ∘L R‖ * ‖evRecover O hk i y ∘L P‖ +
        ‖evRecover O hk j z ∘L R‖ * ‖evRecover O hk i y ∘L P - evRecover O hk i y ∘L R‖ :=
  norm_comp_adjoint_sub_le (H₁ := GlobalSobolev O 0)
    (evRecover O hk j z ∘L P) (evRecover O hk j z ∘L R)
    (evRecover O hk i y ∘L P) (evRecover O hk i y ∘L R)

private theorem subtypeL_adjoint_eq_globalProj (O : OrthoFrame A F V) :
    ContinuousLinearMap.adjoint (E := GlobalSobolev O 0) (GlobalSobolev O 0).subtypeL =
      globalProj O 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ext_inner_left ℂ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  change inner ℂ (v : ChartSobolev _ _ _ 0) u =
    inner ℂ (v : ChartSobolev _ _ _ 0) (glueProj O 0 u)
  rw [← inner_glueProj_zero O v.1 u, (mem_globalSobolev_iff O 0 v.1).mp v.2]

private theorem subtypeL_comp_subtypeL_adjoint (O : OrthoFrame A F V) :
    (GlobalSobolev O 0).subtypeL ∘L
        ContinuousLinearMap.adjoint (E := GlobalSobolev O 0) (GlobalSobolev O 0).subtypeL =
      glueProj O 0 := by
  rw [subtypeL_adjoint_eq_globalProj]
  refine ContinuousLinearMap.ext fun _ ↦ rfl

private theorem chartProjCLM_adjoint (n r m : ℕ) (i : Fin m) :
    (chartProjCLM n r m 0 i).adjoint = chartSingleCLM n r m 0 i := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_left ℂ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, chartProjCLM_apply]
  symm
  rw [Finset.sum_eq_single i]
  · simp [chartSingleCLM_apply_ofLp]
  · intro j _ hji; simp [chartSingleCLM_apply_ofLp, hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem chartProjCLM_comp_glueProj_comp_chartSingleCLM (O : OrthoFrame A F V)
    (s₁ s₂ : Fin A.m) :
    chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 s₁ ∘L
        glueProj O 0 ∘L
        chartSingleCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 s₂ =
      transSobolevOp O s₁ s₂ (A.γ s₁) (A.dom_eq s₁ ▸ A.tsupport_γ_subset s₁) true 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have h1 : (chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 s₁ ∘L
        glueProj O 0 ∘L
        chartSingleCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 s₂) v =
      (chartTupleCLM (fun i ↦ ∑ j : Fin A.m,
        transSobolevOp O i j (A.γ i) (A.dom_eq i ▸ A.tsupport_γ_subset i) true 0 ∘L
          chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 j)
        (chartSingleCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 s₂ v)).ofLp s₁ := rfl
  rw [h1, chartTupleCLM_apply_ofLp, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single s₂]
  · simp [chartSingleCLM_apply_ofLp]
  · intro j _ hjs; simp [chartSingleCLM_apply_ofLp, hjs]
  · intro h; exact absurd (Finset.mem_univ s₂) h

private theorem memLp_two_of_continuous_hasCompactSupport {n : ℕ} {G : Type*}
    [NormedAddCommGroup G]
    {g : CoordinateSpace n → G} (hg_cont : Continuous g) (hg_cs : HasCompactSupport g) :
    MemLp g 2 volume := by
  rw [memLp_two_iff_integrable_sq_norm hg_cont.aestronglyMeasurable]
  refine (hg_cont.norm.pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact hg_cs fun x hx ↦ ?_)
  rw [Function.mem_support] at hx
  exact subset_tsupport _ fun h0 ↦ hx (by simp [h0])

private theorem toLp_toBesselPotentialSpaceCLM_int_zero {n : ℕ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]
    (u : 𝓢(CoordinateSpace n, G)) :
    (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 u).toLp = u.toLp 2 := by
  simp [SchwartzMap.toLp_toBesselPotentialSpaceCLM, SchwartzMap.fourierMultiplierCLM_const]

private theorem integral_pullback_inner {n r₁ r₂ : ℕ} (φ : LocalDiffeo n)
    (M : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (hMs : tsupport M ⊆ φ.source)
    (h : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁))
    (ψ : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r₂))) :
    ∫ y, inner ℂ (ψ y) (M y (h (φ.toFun y))) =
      ∫ z, inner ℂ
        (φ.target.indicator (fun z ↦
          ((|(fderiv ℝ φ.invFun z).det| : ℝ) : ℂ) • (M (φ.invFun z)).adjoint (ψ (φ.invFun z))) z)
        (h z) := by
  have h1 : ∫ y, inner ℂ (ψ y) (M y (h (φ.toFun y))) =
      ∫ y in φ.source, inner ℂ (ψ y) (M y (h (φ.toFun y))) := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ ?_
    have hM0 : M y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hy (hMs hmem)
    simp [hM0]
  have hf' : ∀ z ∈ φ.target, HasFDerivWithinAt φ.invFun (fderiv ℝ φ.invFun z) φ.target z :=
    fun z hz ↦ ((φ.contDiffOn_invFun.contDiffAt (φ.isOpen_target.mem_nhds hz)).differentiableAt
      (by simp)).hasFDerivAt.hasFDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    φ.isOpen_target.measurableSet hf' φ.rightInvOn.injOn
    (fun y ↦ inner ℂ (ψ y) (M y (h (φ.toFun y))))
  have himg : φ.invFun '' φ.target = φ.source := φ.symm.image_source
  rw [himg] at hcov
  rw [h1, hcov]
  have h2 : ∫ z, inner ℂ
        (φ.target.indicator (fun z ↦
          ((|(fderiv ℝ φ.invFun z).det| : ℝ) : ℂ) • (M (φ.invFun z)).adjoint (ψ (φ.invFun z))) z)
        (h z) =
      ∫ z in φ.target, inner ℂ
        (((|(fderiv ℝ φ.invFun z).det| : ℝ) : ℂ) • (M (φ.invFun z)).adjoint (ψ (φ.invFun z)))
        (h z) := by
    rw [← integral_indicator φ.isOpen_target.measurableSet]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    by_cases hz : z ∈ φ.target
    · simp [Set.indicator_of_mem hz]
    · simp [Set.indicator_of_notMem hz]
  rw [h2]
  refine setIntegral_congr_fun φ.isOpen_target.measurableSet fun z hz ↦ ?_
  rw [φ.rightInvOn hz, inner_smul_left, Complex.conj_ofReal,
    ContinuousLinearMap.adjoint_inner_left, Complex.real_smul]

private theorem pullbackSobolevInt_zero_toLpₗᵢ_symm {n r₁ r₂ : ℕ} (φ : LocalDiffeo n)
    (M : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) →L[ℂ] EuclideanSpace ℂ (Fin r₂))
    (hM : ContDiff ℝ ∞ M) (hMc : HasCompactSupport M) (hMs : tsupport M ⊆ φ.source)
    {g : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁)}
    (hg : MemLp g 2 volume)
    (hf : MemLp (fun y ↦ M y (g (φ.toFun y))) 2 volume) :
    pullbackSobolevInt φ M hM hMc hMs 0
        ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
          (EuclideanSpace ℂ (Fin r₁)) ((0 : ℤ) : ℝ) 2).symm (hg.toLp g)) =
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
        (EuclideanSpace ℂ (Fin r₂)) ((0 : ℤ) : ℝ) 2).symm
          (hf.toLp (fun y ↦ M y (g (φ.toFun y)))) := by
  have hinner_eq : ∀ ψ : 𝓢(CoordinateSpace n, EuclideanSpace ℂ (Fin r₂)),
      inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 ψ)
          (pullbackSobolevInt φ M hM hMc hMs 0
            ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
              (EuclideanSpace ℂ (Fin r₁)) ((0 : ℤ) : ℝ) 2).symm (hg.toLp g))) =
        inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 ψ)
          ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
            (EuclideanSpace ℂ (Fin r₂)) ((0 : ℤ) : ℝ) 2).symm
            (hf.toLp (fun y ↦ M y (g (φ.toFun y))))) := by
    intro ψ
    let ψ' : CoordinateSpace n → EuclideanSpace ℂ (Fin r₁) :=
      φ.target.indicator fun z ↦
        ((|(fderiv ℝ φ.invFun z).det| : ℝ) : ℂ) • (M (φ.invFun z)).adjoint (ψ (φ.invFun z))
    let K' : Set (CoordinateSpace n) := φ.toFun '' tsupport M
    have hK'_comp : IsCompact K' :=
      hMc.image_of_continuousOn (φ.contDiffOn_toFun.continuousOn.mono hMs)
    have hK'_sub : K' ⊆ φ.target := by
      rintro _ ⟨y, hy, rfl⟩
      exact φ.mapsTo_toFun (hMs hy)
    have hψ'_supp : Function.support ψ' ⊆ K' := by
      intro z hz
      rw [Function.mem_support] at hz
      by_cases hzt : z ∈ φ.target
      · have hMne : M (φ.invFun z) ≠ 0 := by
          intro h0
          apply hz
          dsimp only [ψ']
          rw [Set.indicator_of_mem hzt, h0, map_zero, zero_apply, smul_zero]
        exact ⟨φ.invFun z, subset_tsupport _ hMne, φ.rightInvOn hzt⟩
      · exact absurd (Set.indicator_of_notMem hzt _) hz
    have hψ'_cs : HasCompactSupport ψ' :=
      HasCompactSupport.of_support_subset_isCompact hK'_comp hψ'_supp
    have hψ'_cont : Continuous ψ' := by
      rw [continuous_iff_continuousAt]
      intro z
      by_cases hzt : z ∈ φ.target
      · have hinv_at : ContinuousAt φ.invFun z :=
          φ.contDiffOn_invFun.continuousOn.continuousAt (φ.isOpen_target.mem_nhds hzt)
        have hdet_at : ContinuousAt (fun x ↦ ((|(fderiv ℝ φ.invFun x).det| : ℝ) : ℂ)) z :=
          Complex.continuous_ofReal.continuousAt.comp
            (φ.symm.contDiffAt_abs_det_fderiv hzt).continuousAt
        have hM_at : ContinuousAt (fun x ↦ (M (φ.invFun x)).adjoint) z :=
          ContinuousLinearMap.adjoint.continuous.continuousAt.comp
            (hM.continuous.continuousAt.comp hinv_at)
        have hψ_at : ContinuousAt (fun x ↦ ψ (φ.invFun x)) z :=
          ψ.continuous.continuousAt.comp hinv_at
        have hraw : ContinuousAt (fun x ↦
            ((|(fderiv ℝ φ.invFun x).det| : ℝ) : ℂ) •
              (M (φ.invFun x)).adjoint (ψ (φ.invFun x))) z :=
          hdet_at.smul (hM_at.clm_apply hψ_at)
        refine hraw.congr ?_
        filter_upwards [φ.isOpen_target.mem_nhds hzt] with x hx
        simp only [ψ', Set.indicator_of_mem hx]
      · have hzK : z ∉ K' := fun h ↦ hzt (hK'_sub h)
        refine (continuousAt_const (y := (0 : EuclideanSpace ℂ (Fin r₁)))).congr ?_
        filter_upwards [hK'_comp.isClosed.isOpen_compl.mem_nhds hzK] with x hx
        by_contra hne
        exact hx (hψ'_supp (Function.mem_support.mpr (Ne.symm hne)))
    have hψ'_mem : MemLp ψ' 2 volume :=
      memLp_two_of_continuous_hasCompactSupport hψ'_cont hψ'_cs
    let wψ : H^{((0 : ℤ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r₁)) :=
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
        (EuclideanSpace ℂ (Fin r₁)) ((0 : ℤ) : ℝ) 2).symm (hψ'_mem.toLp ψ')
    have hdense_eq : ∀ v : H^{((0 : ℤ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r₁)),
        inner ℂ (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 ψ)
            (pullbackSobolevInt φ M hM hMc hMs 0 v) =
          inner ℂ wψ v := by
      have hclm :
          innerSL ℂ (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 ψ) ∘L
              pullbackSobolevInt φ M hM hMc hMs 0 =
            innerSL ℂ wψ := by
        refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
        simp only [comp_apply, innerSL_apply_apply,
          pullbackSobolevInt_toBesselPotentialSpaceCLM]
        rw [← BesselPotentialSpace.inner_toLp_toLp, ← BesselPotentialSpace.inner_toLp_toLp,
          toLp_toBesselPotentialSpaceCLM_int_zero, toLp_toBesselPotentialSpaceCLM_int_zero,
          toLp_toBesselPotentialSpaceCLM_int_zero]
        dsimp only [wψ]
        rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
          L2.inner_def, L2.inner_def]
        have hL : ∫ y, inner ℂ ((ψ.toLp 2) y)
              (((pullbackSchwartz φ M hM hMc hMs u).toLp 2) y) =
            ∫ y, inner ℂ (ψ y) (M y (u (φ.toFun y))) := by
          refine integral_congr_ae ?_
          filter_upwards [ψ.coeFn_toLp 2 volume,
            (pullbackSchwartz φ M hM hMc hMs u).coeFn_toLp 2 volume] with y h1 h2
          rw [h1, h2, pullbackSchwartz_apply]
        have hR : ∫ z, inner ℂ (hψ'_mem.toLp ψ' z) ((u.toLp 2) z) =
            ∫ z, inner ℂ (ψ' z) (u z) := by
          refine integral_congr_ae ?_
          filter_upwards [hψ'_mem.coeFn_toLp, u.coeFn_toLp 2 volume] with z h1 h2
          rw [h1, h2]
        rw [hL, hR]
        exact integral_pullback_inner φ M hMs u ψ
      intro v
      simpa only [comp_apply, innerSL_apply_apply] using congrArg (fun T ↦ T v) hclm
    rw [hdense_eq, ← BesselPotentialSpace.inner_toLp_toLp, ← BesselPotentialSpace.inner_toLp_toLp,
      toLp_toBesselPotentialSpaceCLM_int_zero]
    dsimp only [wψ]
    rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
      ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
      ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply,
      L2.inner_def, L2.inner_def]
    have hL : ∫ z, inner ℂ (hψ'_mem.toLp ψ' z) (hg.toLp g z) = ∫ z, inner ℂ (ψ' z) (g z) := by
      refine integral_congr_ae ?_
      filter_upwards [hψ'_mem.coeFn_toLp, hg.coeFn_toLp] with z h1 h2
      rw [h1, h2]
    have hR : ∫ y, inner ℂ ((ψ.toLp 2) y) (hf.toLp (fun y ↦ M y (g (φ.toFun y))) y) =
        ∫ y, inner ℂ (ψ y) (M y (g (φ.toFun y))) := by
      refine integral_congr_ae ?_
      filter_upwards [ψ.coeFn_toLp 2 volume, hf.coeFn_toLp] with y h1 h2
      rw [h1, h2]
    rw [hL, hR]
    exact (integral_pullback_inner φ M hMs g ψ).symm
  let lhs := pullbackSobolevInt φ M hM hMc hMs 0
    ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
      (EuclideanSpace ℂ (Fin r₁)) ((0 : ℤ) : ℝ) 2).symm (hg.toLp g))
  let rhs := (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
    (EuclideanSpace ℂ (Fin r₂)) ((0 : ℤ) : ℝ) 2).symm
      (hf.toLp (fun y ↦ M y (g (φ.toFun y))))
  have hclm_eq : innerSL ℂ lhs = innerSL ℂ rhs := by
    refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun ψ ↦ ?_
    simp only [innerSL_apply_apply]
    rw [← inner_conj_symm lhs, ← inner_conj_symm rhs, hinner_eq ψ]
  refine ext_inner_right ℂ fun w ↦ ?_
  simpa only [innerSL_apply_apply] using congrArg (fun T ↦ T w) hclm_eq

private theorem memLp_kerAdj {n r : ℕ}
    (K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (ξ : EuclideanSpace ℂ (Fin r)) :
    MemLp (fun w ↦ (K w).adjoint ξ) 2 volume :=
  memLp_two_of_continuous_hasCompactSupport
    ((ContinuousLinearMap.adjoint.continuous.comp hK_cont).clm_apply continuous_const)
    (HasCompactSupport.of_support_subset_isCompact hK_cs fun w hw ↦ by
      rw [Function.mem_support] at hw
      exact subset_tsupport _ fun h0 ↦ hw (by simp [h0]))

private def kerEvalAdjCLM {n r : ℕ}
    (K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K) :
    EuclideanSpace ℂ (Fin r) →L[ℂ]
      H^{((0 : ℤ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ξ ↦
        (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace n)
          (EuclideanSpace ℂ (Fin r)) ((0 : ℤ) : ℝ) 2).symm
          ((memLp_kerAdj K hK_cont hK_cs ξ).toLp (fun w ↦ (K w).adjoint ξ))
      map_add' := fun ξ₁ ξ₂ ↦ by
        rw [← map_add]
        congr 1
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_kerAdj K hK_cont hK_cs (ξ₁ + ξ₂)).coeFn_toLp,
          Lp.coeFn_add ((memLp_kerAdj K hK_cont hK_cs ξ₁).toLp _)
            ((memLp_kerAdj K hK_cont hK_cs ξ₂).toLp _),
          (memLp_kerAdj K hK_cont hK_cs ξ₁).coeFn_toLp,
          (memLp_kerAdj K hK_cont hK_cs ξ₂).coeFn_toLp] with w h0 hadd h1 h2
        rw [h0, hadd, Pi.add_apply, h1, h2, map_add]
      map_smul' := fun c ξ ↦ by
        simp only [RingHom.id_apply]
        rw [← map_smul]
        congr 1
        refine Lp.ext_iff.mpr ?_
        filter_upwards [(memLp_kerAdj K hK_cont hK_cs (c • ξ)).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_kerAdj K hK_cont hK_cs ξ).toLp _),
          (memLp_kerAdj K hK_cont hK_cs ξ).coeFn_toLp] with w h0 hs h1
        rw [h0, hs, Pi.smul_apply, h1, map_smul] }

private theorem kerEvalAdjCLM_toLp_ae {n r : ℕ}
    (K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (ξ : EuclideanSpace ℂ (Fin r)) :
    (kerEvalAdjCLM K hK_cont hK_cs ξ).toLp =ᵐ[volume] fun w ↦ (K w).adjoint ξ := by
  dsimp only [kerEvalAdjCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
  exact (memLp_kerAdj K hK_cont hK_cs ξ).coeFn_toLp

private def kerEvalCLM {n r : ℕ}
    (K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K) :
    H^{((0 : ℤ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)) →L[ℂ]
      EuclideanSpace ℂ (Fin r) :=
  (kerEvalAdjCLM K hK_cont hK_cs).adjoint

private theorem kerEvalCLM_adjoint {n r : ℕ}
    (K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K) :
    (kerEvalCLM K hK_cont hK_cs).adjoint = kerEvalAdjCLM K hK_cont hK_cs :=
  ContinuousLinearMap.adjoint_adjoint _

private theorem kerEvalCLM_apply_of_ae_eq {n r : ℕ}
    (K : CoordinateSpace n → EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))
    (hK_cont : Continuous K) (hK_cs : HasCompactSupport K)
    (v : H^{((0 : ℤ) : ℝ)}(CoordinateSpace n, EuclideanSpace ℂ (Fin r)))
    {g : CoordinateSpace n → EuclideanSpace ℂ (Fin r)} (hg : v.toLp =ᵐ[volume] g) :
    kerEvalCLM K hK_cont hK_cs v = ∫ w, K w (g w) := by
  have hK_mem : MemLp (fun w ↦ ‖K w‖) 2 volume :=
    memLp_two_of_continuous_hasCompactSupport hK_cont.norm hK_cs.norm
  have hg_mem : MemLp (fun w ↦ ‖g w‖) 2 volume :=
    ((Lp.memLp v.toLp).ae_eq hg).norm
  have hint : Integrable (fun w ↦ K w (g w)) volume := by
    refine (hK_mem.integrable_mul hg_mem).mono' ?_
      (ae_of_all _ fun w ↦ ContinuousLinearMap.le_opNorm _ _)
    have hK_m : AEStronglyMeasurable K volume := hK_cont.aestronglyMeasurable
    have hg_m : AEStronglyMeasurable g volume := (Lp.aestronglyMeasurable v.toLp).congr hg
    exact (isBoundedBilinearMap_apply (𝕜 := ℂ) (E := EuclideanSpace ℂ (Fin r))
      (F := EuclideanSpace ℂ (Fin r))).continuous.comp_aestronglyMeasurable (hK_m.prodMk hg_m)
  refine ext_inner_left ℂ fun ξ ↦ ?_
  rw [kerEvalCLM, ContinuousLinearMap.adjoint_inner_right, ← BesselPotentialSpace.inner_toLp_toLp,
    L2.inner_def, ← integral_inner hint]
  refine integral_congr_ae ?_
  filter_upwards [kerEvalAdjCLM_toLp_ae K hK_cont hK_cs ξ, hg] with w h1 h2
  rw [h1, h2, ContinuousLinearMap.adjoint_inner_left]

/-! ### Part 2: Elementary Matrix, Weight, and Separation Bounds -/

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
private theorem norm_evalLiftMatCLM_le (O : OrthoFrame A F V) (l s : Fin A.m)
    (z : CoordinateSpace (Module.finrank ℝ E)) :
    ‖evalLiftMatCLM O l s z‖ ≤ (Module.finrank ℝ F : ℝ) := by
  rw [evalLiftMatCLM_eq]
  by_cases hzv : z ∈ A.overlap l s
  · rw [Set.indicator_of_mem hzv, norm_smul, Complex.norm_real]
    have hηl : |A.η l (A.csymm l z)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(A.η_mem_Icc l (A.csymm l z)).1], (A.η_mem_Icc l (A.csymm l z)).2⟩
    have hηs : |A.η s (A.csymm l z)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [(A.η_mem_Icc s (A.csymm l z)).1], (A.η_mem_Icc s (A.csymm l z)).2⟩
    have hη_prod : ‖A.η l (A.csymm l z) * A.η s (A.csymm l z)‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul hηl hηs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hzv' := (A.overlap_eq l s).subset hzv
    have hxl : A.csymm l z ∈ A.bigDom l := by
      rw [A.bigDom_eq, A.csymm_eq]; exact ⟨z, hzv'.1, rfl⟩
    have hxs : A.csymm l z ∈ A.bigDom s := hzv'.2
    have hentry : ∀ a b : Fin (Module.finrank ℝ F), |O.transMat l s (A.csymm l z) a b| ≤ 1 := by
      intro a b
      have hsq : (O.transMat l s (A.csymm l z) a b) ^ 2 ≤ 1 := by
        have hmul := congrArg (fun T ↦ T a a) (O.transMat_mul_transpose hxl hxs)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hmul
        have hle : O.transMat l s (A.csymm l z) a b * O.transMat l s (A.csymm l z) a b ≤
            ∑ c : Fin (Module.finrank ℝ F),
              O.transMat l s (A.csymm l z) a c * O.transMat l s (A.csymm l z) a c :=
          Finset.single_le_sum (fun c _ ↦ mul_self_nonneg _) (Finset.mem_univ b)
        linarith [sq (O.transMat l s (A.csymm l z) a b)]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hmat :
        ‖matrixCLM (fun a b w ↦ O.transMat l s (A.csymm l w) a b) z‖ ≤
          (Module.finrank ℝ F : ℝ) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun v ↦ ?_
      refine le_of_sq_le_sq ?_ (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg v))
      rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq]
      have hrow : ∀ a : Fin (Module.finrank ℝ F),
          ‖(matrixCLM (fun a b w ↦ O.transMat l s (A.csymm l w) a b) z v).ofLp a‖ ^ 2 ≤
            (Module.finrank ℝ F : ℝ) * ∑ b : Fin (Module.finrank ℝ F), ‖v.ofLp b‖ ^ 2 := by
        intro a
        rw [matrixCLM_apply]
        have hsum_le : ‖∑ b : Fin (Module.finrank ℝ F),
              (O.transMat l s (A.csymm l z) a b : ℂ) * v.ofLp b‖ ≤
            ∑ b : Fin (Module.finrank ℝ F), ‖v.ofLp b‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          exact (mul_le_mul_of_nonneg_right (hentry a b) (norm_nonneg _)).trans_eq (one_mul _)
        calc ‖∑ b, (O.transMat l s (A.csymm l z) a b : ℂ) * v.ofLp b‖ ^ 2
            ≤ (∑ b : Fin (Module.finrank ℝ F), ‖v.ofLp b‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
          _ ≤ (Finset.univ : Finset (Fin (Module.finrank ℝ F))).card *
                ∑ b : Fin (Module.finrank ℝ F), ‖v.ofLp b‖ ^ 2 :=
              sq_sum_le_card_mul_sum_sq
          _ = (Module.finrank ℝ F : ℝ) * ∑ b : Fin (Module.finrank ℝ F), ‖v.ofLp b‖ ^ 2 := by
              simp
      calc ∑ a : Fin (Module.finrank ℝ F),
              ‖(matrixCLM (fun a b w ↦ O.transMat l s (A.csymm l w) a b) z v).ofLp a‖ ^ 2
          ≤ ∑ _a : Fin (Module.finrank ℝ F),
              ((Module.finrank ℝ F : ℝ) * ∑ b : Fin (Module.finrank ℝ F), ‖v.ofLp b‖ ^ 2) :=
            Finset.sum_le_sum fun a _ ↦ hrow a
        _ = (Module.finrank ℝ F : ℝ) ^ 2 * ∑ b : Fin (Module.finrank ℝ F), ‖v.ofLp b‖ ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    calc ‖A.η l (A.csymm l z) * A.η s (A.csymm l z)‖ *
          ‖matrixCLM (fun a b w ↦ O.transMat l s (A.csymm l w) a b) z‖
        ≤ 1 * (Module.finrank ℝ F : ℝ) :=
          mul_le_mul hη_prod hmat (norm_nonneg _) zero_le_one
      _ = (Module.finrank ℝ F : ℝ) := one_mul _
  · rw [Set.indicator_of_notMem hzv, norm_zero]
    exact Nat.cast_nonneg _

omit [T2Space M] in
private theorem exists_norm_chartGammaInvSqrtSchwartz_le (A : FixedPtAtlas I f U) (s : Fin A.m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : CoordinateSpace (Module.finrank ℝ E),
      ‖chartGammaInvSqrtSchwartz A s w‖ ≤ C := by
  obtain ⟨C, hC⟩ := (hasCompactSupport_chartGammaInvSqrtSchwartz A s).exists_bound_of_continuous
    (chartGammaInvSqrtSchwartz A s).continuous
  exact ⟨max C 0, le_max_right _ _, fun w ↦ (hC w).trans (le_max_left _ _)⟩

private theorem exists_norm_transMatCLM_le (O : OrthoFrame A F V) (s₁ s₂ : Fin A.m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : CoordinateSpace (Module.finrank ℝ E),
      ‖transMatCLM O (A.γ s₁) s₁ s₂ true w‖ ≤ C := by
  have hT := contDiff_hasCompactSupport_tsupport_transMatCLM O s₁ s₂ (A.γ s₁)
    (A.dom_eq s₁ ▸ A.tsupport_γ_subset s₁) true
  obtain ⟨C, hC⟩ := hT.2.1.exists_bound_of_continuous hT.1.continuous
  exact ⟨max C 0, le_max_right _ _, fun w ↦ (hC w).trans (le_max_left _ _)⟩

private theorem norm_kernel_pair_of_sep {n : ℕ} {C0 CK δ ε a b x₁ x₂ : ℝ}
    (hC0 : 0 ≤ C0) (hCK : 0 ≤ CK) (hδ : 0 < δ) (hε : 0 < ε) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hsep : δ ≤ x₁ + x₂)
    (h10 : a ≤ C0 * (ε ^ n)⁻¹) (h20 : b ≤ C0 * (ε ^ n)⁻¹)
    (h1K : (1 + x₁ / ε) ^ (2 * n + 1) * a ≤ CK * (ε ^ n)⁻¹)
    (h2K : (1 + x₂ / ε) ^ (2 * n + 1) * b ≤ CK * (ε ^ n)⁻¹) :
    a * b ≤ C0 * CK * (2 / δ) ^ (2 * n + 1) * ε := by
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hinv_eq : (δ / 2)⁻¹ = 2 / δ := by field_simp
  have hpow_step : ∀ {u t : ℝ}, 0 ≤ t → δ / 2 ≤ u →
      (1 + u / ε) ^ (2 * n + 1) * t ≤ CK * (ε ^ n)⁻¹ →
      t ≤ CK * (2 / δ) ^ (2 * n + 1) * ε ^ (n + 1) := by
    intro u t ht hu hbd
    have hlow : (δ / 2 / ε) ^ (2 * n + 1) ≤ (1 + u / ε) ^ (2 * n + 1) :=
      pow_le_pow_left₀ (by positivity) (by
        have hdiv : δ / 2 / ε ≤ u / ε := div_le_div_of_nonneg_right hu hε.le
        linarith) _
    have hmul : (δ / 2 / ε) ^ (2 * n + 1) * t ≤ CK * (ε ^ n)⁻¹ :=
      (mul_le_mul_of_nonneg_right hlow ht).trans hbd
    have hpos : 0 < (δ / 2 / ε) ^ (2 * n + 1) := by positivity
    calc t = ((δ / 2 / ε) ^ (2 * n + 1))⁻¹ * ((δ / 2 / ε) ^ (2 * n + 1) * t) := by
          rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
      _ ≤ ((δ / 2 / ε) ^ (2 * n + 1))⁻¹ * (CK * (ε ^ n)⁻¹) :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hpos.le)
      _ = CK * (2 / δ) ^ (2 * n + 1) * ε ^ (n + 1) := by
          rw [← inv_pow, inv_div, div_eq_mul_inv, hinv_eq, mul_pow,
            show ε ^ (2 * n + 1) = ε ^ n * ε ^ (n + 1) by rw [← pow_add]; congr 1; omega]
          have hεn : ε ^ n ≠ 0 := (pow_pos hε n).ne'
          field_simp [hεn]
  have hcancel : (ε ^ n)⁻¹ * ε ^ (n + 1) = ε := by
    rw [pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_pos hε n).ne', one_mul]
  rcases le_or_gt (δ / 2) x₁ with h1 | h1
  · have ha' := hpow_step ha h1 h1K
    calc a * b ≤ (CK * (2 / δ) ^ (2 * n + 1) * ε ^ (n + 1)) * (C0 * (ε ^ n)⁻¹) :=
          mul_le_mul ha' h20 hb (by positivity)
      _ = C0 * CK * (2 / δ) ^ (2 * n + 1) * ((ε ^ n)⁻¹ * ε ^ (n + 1)) := by ring
      _ = C0 * CK * (2 / δ) ^ (2 * n + 1) * ε := by rw [hcancel]
  · have h2 : δ / 2 ≤ x₂ := by linarith
    have hb' := hpow_step hb h2 h2K
    calc a * b ≤ (C0 * (ε ^ n)⁻¹) * (CK * (2 / δ) ^ (2 * n + 1) * ε ^ (n + 1)) :=
          mul_le_mul h10 hb' hb (by positivity)
      _ = C0 * CK * (2 / δ) ^ (2 * n + 1) * ((ε ^ n)⁻¹ * ε ^ (n + 1)) := by ring
      _ = C0 * CK * (2 / δ) ^ (2 * n + 1) * ε := by rw [hcancel]

omit [CompactSpace M] [T2Space M] [IsManifold I ∞ M] in
private theorem transMatCLM_fixChart_eq_id (O : OrthoFrame A F V) (p : {x : M // f x = x})
    {w : CoordinateSpace (Module.finrank ℝ E)} (hw : w ∈ ball 0 (A.fixOuterRadius p)) :
    transMatCLM O (A.γ (A.fixChart p)) (A.fixChart p) (A.fixChart p) true w =
      ContinuousLinearMap.id ℂ _ := by
  let l₀ := A.fixChart p
  have hw_rad : w ∈ ball 0 (A.radius l₀) :=
    ball_subset_ball (le_of_lt (A.fixOuterRadius_le p)) hw
  have hw2 : w ∈ ball 0 (2 * A.radius l₀) :=
    ball_subset_ball (by linarith [A.radius_pos l₀]) hw_rad
  have hx_fb : A.csymm l₀ w ∈ A.fixBall p := by
    rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]
    exact ⟨w, hw, rfl⟩
  have hx_big : A.csymm l₀ w ∈ A.bigDom l₀ := by
    rw [A.bigDom_eq, A.csymm_eq]; exact ⟨w, hw2, rfl⟩
  have hov : w ∈ A.overlap l₀ l₀ := by rw [A.overlap_eq]; exact ⟨hw2, hx_big⟩
  have htr : A.transition l₀ l₀ w = w := by
    rw [A.transition_apply]; exact A.cmap_csymm (ball_subset_closedBall hw2)
  have hwt : lefTransWt A (A.γ l₀) l₀ l₀ true w = 1 := by
    change (A.overlap l₀ l₀).indicator (fun z ↦
      A.γ l₀ (A.csymm l₀ z) * A.γ l₀ (A.csymm l₀ z) *
        (if true then Real.sqrt (A.density l₀ z) else 1) /
        Real.sqrt (A.density l₀ (A.transition l₀ l₀ z))) w = 1
    rw [Set.indicator_of_mem hov, htr, A.γ_fixChart_eq_one hx_fb, A.density_fixChart_eq_one hw]
    simp
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun a ↦ ?_
  rw [transMatCLM_apply_ofLp, hwt, Complex.ofReal_one, one_mul, ContinuousLinearMap.id_apply]
  dsimp only [l₀] at hx_big
  rw [Finset.sum_eq_single a]
  · simp [O.transMat_self hx_big]
  · intro b _ hba
    have h0 : O.transMat (A.fixChart p) (A.fixChart p) (A.csymm (A.fixChart p) w) a b = 0 := by
      rw [O.transMat_self hx_big, Matrix.one_apply_ne (Ne.symm hba)]
    simp [h0]
  · intro h; exact absurd (Finset.mem_univ a) h

section WithLaplacian

variable [BoundarylessManifold I M]
  (O : OrthoFrame A F V) {d : ℕ} (hd : 0 < d)
  (L : differentialOperators ℝ C^∞⟮I, M; ℝ⟯ Cₛ^∞⟮I; F, V⟯ Cₛ^∞⟮I; F, V⟯ (d + d))
  (hL_pos : ∀ (x : M) (ξ : TangentSpace I x →L[ℝ] ℝ) (v : V x),
    ξ ≠ 0 → v ≠ 0 →
    0 < (-1 : ℝ) ^ d * O.fiberInner x
      (bundlePrincipalSymbol I F V F V L x BoundarylessManifold.isInteriorPoint ξ v) v)

/-! ### Part 3: Uniform `O(ε)` Parametrix–Resolvent Replacement -/

/-- **Uniform `O(ε)` parametrix–resolvent kernel replacement**: for `N ≥ dim M`, replacing
`resolventPowLift ... mPow` by `globalParametrix ... mPow N` in
`(evRecover j z ∘L ·) ∘L (evRecover i y ∘L ·)†` incurs an error bounded by `C * ε` uniformly
in `i, j, y, z` and `0 < ε ≤ 1`. -/
theorem exists_norm_evRecover_parametrix_sub_resolvent_le
    (hL_symm : ∀ s₁ s₂ : Cₛ^∞⟮I; F, V⟯,
      A.atlasIntegral (fun x ↦ O.fiberInner x (L.1 s₁ x) (s₂ x)) =
        A.atlasIntegral (fun x ↦ O.fiberInner x (s₁ x) (L.1 s₂ x)))
    (hL_nonneg : ∀ s : Cₛ^∞⟮I; F, V⟯,
      0 ≤ A.atlasIntegral (fun x ↦ O.fiberInner x (s x) (L.1 s x)))
    (mPow N : ℕ) (hN : Module.finrank ℝ E ≤ N)
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * mPow : ℕ) : ℤ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (i j : Fin A.m) (y z : CoordinateSpace (Module.finrank ℝ E)),
        ‖globalPair O hk (globalParametrix O hd L hL_pos mPow N hε) i j y z -
          globalPair O hk (resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε mPow)
            i j y z‖ ≤ C * ε := by
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨CR, hCR_pos, hCR⟩ :=
    exists_norm_evRecover_resolventPowLift_le O L hL_pos hL_symm hL_nonneg hd hk
  obtain ⟨Crem, hCrem_nn, hCrem⟩ := exists_norm_globalParametrixRem_le O hd L hL_pos mPow N
  let D₁ : ℝ := CR * Crem
  let D₂ : ℝ := CR
  let Ctot : ℝ := D₁ * (D₁ + D₂) + D₂ * D₁
  have hD1_nn : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hD2_nn : 0 ≤ D₂ := hCR_pos.le
  refine ⟨Ctot, by dsimp only [Ctot]; positivity, fun {ε} hε hε1 i j y z ↦ ?_⟩
  let P := globalParametrix O hd L hL_pos mPow N hε
  let R := resolventPowLift O L hL_pos hL_symm hL_nonneg hd hε mPow
  let Rem := globalParametrixRem O hd L hL_pos mPow N hε
  have hPR : P - R = R ∘L Rem :=
    globalParametrix_sub_resolventPowLift O hd L hL_pos hL_symm hL_nonneg mPow N hε
  have hRem_bd : ‖Rem‖ ≤ Crem * ε ^ (N + 1) := hCrem hε hε1
  have hAR_bd : ∀ (l : Fin A.m) (w : CoordinateSpace n),
      ‖evRecover O hk l w ∘L R‖ ≤ D₂ * ε ^ (-(n : ℝ) / 2) :=
    fun l w ↦ (hCR l w hε hε1).1
  have hdiff_bd : ∀ (l : Fin A.m) (w : CoordinateSpace n),
      ‖evRecover O hk l w ∘L P - evRecover O hk l w ∘L R‖ ≤
        D₁ * (ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1)) := fun l w ↦ by
    rw [← comp_sub, hPR, ← comp_assoc]
    calc ‖(evRecover O hk l w ∘L R) ∘L Rem‖
        ≤ ‖evRecover O hk l w ∘L R‖ * ‖Rem‖ := opNorm_comp_le _ _
      _ ≤ (D₂ * ε ^ (-(n : ℝ) / 2)) * (Crem * ε ^ (N + 1)) :=
          mul_le_mul (hAR_bd l w) hRem_bd (norm_nonneg _) (by positivity)
      _ = D₁ * (ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1)) := by dsimp only [D₁, D₂]; ring
  have hBP_bd : ‖evRecover O hk i y ∘L P‖ ≤ (D₁ + D₂) * ε ^ (-(n : ℝ) / 2) := by
    have hsub_le : ‖evRecover O hk i y ∘L P - evRecover O hk i y ∘L R‖ ≤
        D₁ * ε ^ (-(n : ℝ) / 2) := by
      refine (hdiff_bd i y).trans ?_
      have h1 : ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1) ≤ ε ^ (-(n : ℝ) / 2) * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ hε.le hε1) (Real.rpow_nonneg hε.le _)
      simpa only [mul_one] using mul_le_mul_of_nonneg_left h1 hD1_nn
    calc ‖evRecover O hk i y ∘L P‖
        = ‖(evRecover O hk i y ∘L P - evRecover O hk i y ∘L R) + evRecover O hk i y ∘L R‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖evRecover O hk i y ∘L P - evRecover O hk i y ∘L R‖ + ‖evRecover O hk i y ∘L R‖ :=
          norm_add_le _ _
      _ ≤ D₁ * ε ^ (-(n : ℝ) / 2) + D₂ * ε ^ (-(n : ℝ) / 2) := add_le_add hsub_le (hAR_bd i y)
      _ = (D₁ + D₂) * ε ^ (-(n : ℝ) / 2) := by ring
  have hε_pow : (ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1)) * ε ^ (-(n : ℝ) / 2) ≤ ε := by
    have h1 : ε ^ (-(n : ℝ) / 2) * ε ^ (-(n : ℝ) / 2) = ε ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add hε]
      congr 1; ring
    have h2 : ε ^ (-(n : ℝ)) * ε ^ (N + 1) = ε ^ (-(n : ℝ) + ((N + 1 : ℕ) : ℝ)) := by
      rw [← Real.rpow_natCast ε (N + 1), ← Real.rpow_add hε]
    have hexp : (1 : ℝ) ≤ -(n : ℝ) + ((N + 1 : ℕ) : ℝ) := by
      have hle : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      push_cast
      linarith
    calc (ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1)) * ε ^ (-(n : ℝ) / 2)
        = (ε ^ (-(n : ℝ) / 2) * ε ^ (-(n : ℝ) / 2)) * ε ^ (N + 1) := by ring
      _ = ε ^ (-(n : ℝ) + ((N + 1 : ℕ) : ℝ)) := by rw [h1, h2]
      _ ≤ ε ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hε hε1 hexp
      _ = ε := Real.rpow_one ε
  have ht1 : ‖evRecover O hk j z ∘L P - evRecover O hk j z ∘L R‖ *
      ‖evRecover O hk i y ∘L P‖ ≤ D₁ * (D₁ + D₂) * ε := by
    calc _ ≤ (D₁ * (ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1))) * ((D₁ + D₂) * ε ^ (-(n : ℝ) / 2)) :=
          mul_le_mul (hdiff_bd j z) hBP_bd (norm_nonneg _) (by positivity)
      _ = D₁ * (D₁ + D₂) * ((ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1)) * ε ^ (-(n : ℝ) / 2)) := by ring
      _ ≤ D₁ * (D₁ + D₂) * ε := by gcongr
  have ht2 : ‖evRecover O hk j z ∘L R‖ *
      ‖evRecover O hk i y ∘L P - evRecover O hk i y ∘L R‖ ≤ D₂ * D₁ * ε := by
    calc _ ≤ (D₂ * ε ^ (-(n : ℝ) / 2)) * (D₁ * (ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1))) :=
          mul_le_mul (hAR_bd j z) (hdiff_bd i y) (norm_nonneg _) (by positivity)
      _ = D₂ * D₁ * ((ε ^ (-(n : ℝ) / 2) * ε ^ (N + 1)) * ε ^ (-(n : ℝ) / 2)) := by ring
      _ ≤ D₂ * D₁ * ε := by gcongr
  refine (norm_globalPair_sub_le O hk P R i j y z).trans ?_
  dsimp only [Ctot]
  linarith

/-! ### Part 4: Parametrix Kernel Definitions and Master Integral Representation -/

/-- The `k`-th semiclassical quantization kernel `K_{s,mPow,k,ε}(x, w)` of `cutParametrixSym`. -/
def paramKernelTerm (s : Fin A.m) (mPow k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x w : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  quantizationKernel
    ((PaperLib.cutParametrixSym (localCoeffCLM O O L s) (contDiff_localCoeffCLM O O L s)
      (contDiff_chartCutoff1 A s) d
      (localExtPrincipalInv O hd L hL_pos s (contDiff_chartCutoff1 A s)
        (chartCutoff1_mem_Icc A s) (hasCompactSupport_chartCutoff1 A s)
        (tsupport_chartCutoff1_subset A s))
      (contDiff_chartCutoff0 A s) mPow k).scaleFreq hε).coefficient x w

/-- Total order-`N` semiclassical parametrix kernel on chart `s`:
`∑_{k=0}^N ε^k K_{s,mPow,k,ε}(x, w)`. -/
def paramKernel (s : Fin A.m) (mPow N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x w : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  ∑ k ∈ Finset.range (N + 1),
    ((ε : ℂ) ^ k) • paramKernelTerm O hd L hL_pos s mPow k hε x w

/-- Weighted chart-slot kernel representing `evRecover O hk l z ∘L globalParametrix` on slot `s`. -/
def paramSlotKernel (mPow N : ℕ) {ε : ℝ} (hε : 0 < ε) (l : Fin A.m)
    (z : CoordinateSpace (Module.finrank ℝ E)) (s : Fin A.m)
    (w : CoordinateSpace (Module.finrank ℝ E)) :
    EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
  (chartGammaInvSqrtSchwartz A s w) •
    (evalLiftMatCLM O l s z ∘L
      paramKernel O hd L hL_pos s mPow N hε (A.transition l s z) w)

theorem paramKernelTerm_eq (s : Fin A.m) (mPow k : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x w : CoordinateSpace (Module.finrank ℝ E)) :
    paramKernelTerm O hd L hL_pos s mPow k hε x w =
      quantizationKernel
        ((PaperLib.cutParametrixSym (localCoeffCLM O O L s) (contDiff_localCoeffCLM O O L s)
          (contDiff_chartCutoff1 A s) d
          (localExtPrincipalInv O hd L hL_pos s (contDiff_chartCutoff1 A s)
            (chartCutoff1_mem_Icc A s) (hasCompactSupport_chartCutoff1 A s)
            (tsupport_chartCutoff1_subset A s))
          (contDiff_chartCutoff0 A s) mPow k).scaleFreq hε).coefficient x w := by
  rfl

theorem paramKernel_eq_sum (s : Fin A.m) (mPow N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (x w : CoordinateSpace (Module.finrank ℝ E)) :
    paramKernel O hd L hL_pos s mPow N hε x w =
      ∑ k ∈ Finset.range (N + 1),
        ((ε : ℂ) ^ k) • paramKernelTerm O hd L hL_pos s mPow k hε x w := by
  rfl

@[simp]
theorem paramSlotKernel_eq_zero_of_notMem_ball (mPow N : ℕ) {ε : ℝ} (hε : 0 < ε) (l : Fin A.m)
    (z : CoordinateSpace (Module.finrank ℝ E)) (s : Fin A.m)
    {w : CoordinateSpace (Module.finrank ℝ E)} (hw : w ∉ ball 0 (A.radius s)) :
    paramSlotKernel O hd L hL_pos mPow N hε l z s w = 0 := by
  dsimp only [paramSlotKernel]
  rw [chartGammaInvSqrtSchwartz_apply, Set.indicator_of_notMem hw, zero_smul]

@[simp]
theorem paramSlotKernel_fixChart_eq_zero_of_ne (mPow N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (p : {x : M // f x = x}) {s : Fin A.m}
    (hs : s ≠ A.fixChart p) {z : CoordinateSpace (Module.finrank ℝ E)}
    (hz : z ∈ ball 0 (A.fixOuterRadius p)) (w : CoordinateSpace (Module.finrank ℝ E)) :
    paramSlotKernel O hd L hL_pos mPow N hε (A.fixChart p) z s w = 0 := by
  dsimp only [paramSlotKernel]
  rw [evalLiftMatCLM_fixChart_eq_zero_of_ne O p hs hz, zero_comp, smul_zero]

theorem continuous_paramKernelTerm (s : Fin A.m) {mPow : ℕ}
    (hmPow : Module.finrank ℝ E < 2 * d * mPow) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (Function.uncurry (paramKernelTerm O hd L hL_pos s mPow k hε)) := by
  have hm : -((2 * d * mPow + k : ℕ) : ℝ) < -(Module.finrank ℝ E : ℝ) :=
    neg_lt_neg (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * d * mPow + k))
  let g₀ := localExtPrincipalInv O hd L hL_pos s (contDiff_chartCutoff1 A s)
    (chartCutoff1_mem_Icc A s) (hasCompactSupport_chartCutoff1 A s)
    (tsupport_chartCutoff1_subset A s)
  exact Symbol.continuous_quantizationKernel
    ((PaperLib.cutParametrixSym (localCoeffCLM O O L s) (contDiff_localCoeffCLM O O L s)
      (contDiff_chartCutoff1 A s) d g₀ (contDiff_chartCutoff0 A s) mPow k).scaleFreq hε) hm

theorem continuous_paramKernel (s : Fin A.m) {mPow : ℕ}
    (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N : ℕ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (Function.uncurry (paramKernel O hd L hL_pos s mPow N hε)) := by
  have heq : Function.uncurry (paramKernel O hd L hL_pos s mPow N hε) =
      fun q ↦ ∑ k ∈ Finset.range (N + 1),
        ((ε : ℂ) ^ k) • Function.uncurry (paramKernelTerm O hd L hL_pos s mPow k hε) q := by
    funext ⟨x, w⟩; rfl
  rw [heq]
  have hsum : ∀ t : Finset ℕ, Continuous (fun q ↦ ∑ k ∈ t,
      ((ε : ℂ) ^ k) • Function.uncurry (paramKernelTerm O hd L hL_pos s mPow k hε) q) := by
    intro t
    induction t using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a t ha ih =>
      simp only [Finset.sum_cons]
      exact ((continuous_const (y := (ε : ℂ) ^ a)).smul
        (continuous_paramKernelTerm O hd L hL_pos s hmPow a hε)).add ih
  exact hsum _

theorem continuous_paramSlotKernel {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow)
    (N : ℕ) {ε : ℝ} (hε : 0 < ε) (l : Fin A.m) (z : CoordinateSpace (Module.finrank ℝ E))
    (s : Fin A.m) :
    Continuous (paramSlotKernel O hd L hL_pos mPow N hε l z s) := by
  have hpk : Continuous (paramKernel O hd L hL_pos s mPow N hε (A.transition l s z)) :=
    (continuous_paramKernel O hd L hL_pos s hmPow N hε).comp (continuous_const.prodMk continuous_id)
  have hcomp : Continuous (fun w ↦
      evalLiftMatCLM O l s z ∘L paramKernel O hd L hL_pos s mPow N hε (A.transition l s z) w) :=
    (ContinuousLinearMap.compL ℂ _ _ _ (evalLiftMatCLM O l s z)).continuous.comp hpk
  exact (chartGammaInvSqrtSchwartz A s).continuous.smul hcomp

theorem hasCompactSupport_paramSlotKernel (mPow N : ℕ) {ε : ℝ} (hε : 0 < ε) (l : Fin A.m)
    (z : CoordinateSpace (Module.finrank ℝ E)) (s : Fin A.m) :
    HasCompactSupport (paramSlotKernel O hd L hL_pos mPow N hε l z s) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (hasCompactSupport_chartGammaInvSqrtSchwartz A s) fun w hw ↦ ?_
  rw [Function.mem_support, paramSlotKernel] at hw
  exact subset_tsupport _ fun h0 ↦ hw (by rw [h0, zero_smul])

private theorem evRecover_comp_globalParametrix_eq_sum_kerEvalCLM
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * mPow : ℕ) : ℤ) : ℝ))
    (l : Fin A.m) (z : CoordinateSpace (Module.finrank ℝ E)) :
    evRecover O hk l z ∘L globalParametrix O hd L hL_pos mPow N hε =
      ∑ s : Fin A.m,
        kerEvalCLM (paramSlotKernel O hd L hL_pos mPow N hε l z s)
            (continuous_paramSlotKernel O hd L hL_pos hmPow N hε l z s)
            (hasCompactSupport_paramSlotKernel O hd L hL_pos mPow N hε l z s) ∘L
          chartProjCLM (Module.finrank ℝ E) (Module.finrank ℝ F) A.m 0 s ∘L
          (GlobalSobolev O 0).subtypeL := by
  rw [globalParametrix_eq, comp_finset_sum']
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [chartProjZero_eq]; simp only [← ContinuousLinearMap.comp_assoc]; congr 2
  refine BesselPotentialSpace.continuousLinearMap_ext ENNReal.ofNat_ne_top fun u ↦ ?_
  simp only [comp_apply, BesselPotentialSpace.inclusion_toBesselPotentialSpaceCLM]
  have hsm :
      BesselPotentialSpace.smulLeftCLM 0 (chartGammaInvSqrtSchwartz A s)
          (SchwartzMap.toBesselPotentialSpaceCLM 0 2 u) =
        SchwartzMap.toBesselPotentialSpaceCLM 0 2
          (SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A s : _ → ℂ) u) := by
    refine BesselPotentialSpace.ext ?_
    simp only [BesselPotentialSpace.toDistr_smulLeftCLM,
      SchwartzMap.toDistr_toBesselPotentialSpaceCLM,
      TemperedDistribution.smulLeftCLM_toTemperedDistributionCLM_eq]
  rw [hsm, localParametrixOp_toBesselPotentialSpaceCLM, map_sum, map_sum]
  let g₀ := localExtPrincipalInv O hd L hL_pos s (contDiff_chartCutoff1 A s)
    (chartCutoff1_mem_Icc A s) (hasCompactSupport_chartCutoff1 A s)
    (tsupport_chartCutoff1_subset A s)
  have hterm : ∀ k ∈ Finset.range (N + 1),
      evRecover O hk l z
          (chartLiftGlobal O s (((d + d) * mPow : ℕ) : ℤ)
            (((ε : ℂ) ^ k) •
              SchwartzMap.toBesselPotentialSpaceCLM ((((d + d) * mPow : ℕ) : ℤ) : ℝ) 2
                (Symbol.quantizeUniformCLM
                  ((PaperLib.cutParametrixSym (localCoeffCLM O O L s)
                    (contDiff_localCoeffCLM O O L s) (contDiff_chartCutoff1 A s) d g₀
                    (contDiff_chartCutoff0 A s) mPow k).scaleFreq hε)
                  ((PaperLib.isUniform_cutParametrixSym (localCoeffCLM O O L s)
                    (contDiff_localCoeffCLM O O L s) (contDiff_chartCutoff1 A s) d g₀
                    (contDiff_chartCutoff0 A s) (hasCompactSupport_chartCutoff0 A s)
                    mPow k).scaleFreq hε)
                  (SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A s : _ → ℂ) u)))) =
        ∫ w, (((ε : ℂ) ^ k) • ((chartGammaInvSqrtSchwartz A s w) •
          (evalLiftMatCLM O l s z ∘L
            paramKernelTerm O hd L hL_pos s mPow k hε (A.transition l s z) w))) (u w) := by
    intro k _
    rw [map_smul, map_smul, evRecover_chartLiftGlobal, besselToC0_toBesselPotentialSpaceCLM,
      Symbol.quantizeUniformCLM_apply]
    have hm : -((2 * d * mPow + k : ℕ) : ℝ) < -(Module.finrank ℝ E : ℝ) :=
      neg_lt_neg (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * d * mPow + k))
    have ha_int : Integrable (fun ξ ↦
        ((PaperLib.cutParametrixSym (localCoeffCLM O O L s) (contDiff_localCoeffCLM O O L s)
          (contDiff_chartCutoff1 A s) d g₀ (contDiff_chartCutoff0 A s) mPow k).scaleFreq
          hε).coefficient (A.transition l s z, ξ)) :=
      Symbol.integrable_coefficient _ hm _
    rw [quantizeSchwartzValue_eq_integral_quantizationKernel ha_int]
    dsimp only [g₀]; simp only [← paramKernelTerm_eq]
    have hker_cont : Continuous (paramKernelTerm O hd L hL_pos s mPow k hε (A.transition l s z)) :=
      (continuous_paramKernelTerm O hd L hL_pos s hmPow k hε).comp
        (continuous_const.prodMk continuous_id)
    have hsm_cs : HasCompactSupport
        (SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A s : _ → ℂ) u :
          CoordinateSpace (Module.finrank ℝ E) → _) :=
      HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_chartGammaInvSqrtSchwartz A s) fun w hw ↦ by
          rw [Function.mem_support, SchwartzMap.smulLeftCLM_apply_apply
            (chartGammaInvSqrtSchwartz A s).hasTemperateGrowth] at hw
          exact subset_tsupport _ fun h0 ↦ hw (by rw [h0, zero_smul])
    have hint_k : Integrable (fun w ↦
        paramKernelTerm O hd L hL_pos s mPow k hε (A.transition l s z) w
          ((SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A s : _ → ℂ) u) w)) volume := by
      refine (hker_cont.clm_apply
        (SchwartzMap.smulLeftCLM _ (chartGammaInvSqrtSchwartz A s : _ → ℂ) u).continuous
        ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hsm_cs fun w hw ↦ by
            rw [Function.mem_support] at hw
            exact subset_tsupport _ fun h0 ↦ hw (by rw [h0, map_zero]))
    rw [← (evalLiftMatCLM O l s z).integral_comp_comm hint_k, ← integral_smul]
    refine integral_congr_ae (.of_forall fun w ↦ ?_)
    dsimp only
    rw [SchwartzMap.smulLeftCLM_apply_apply (chartGammaInvSqrtSchwartz A s).hasTemperateGrowth]
    simp only [smul_apply, comp_apply, map_smul]
  rw [Finset.sum_congr rfl hterm]
  have hint_term : ∀ k ∈ Finset.range (N + 1), Integrable (fun w ↦
      (((ε : ℂ) ^ k) • ((chartGammaInvSqrtSchwartz A s w) •
        (evalLiftMatCLM O l s z ∘L
          paramKernelTerm O hd L hL_pos s mPow k hε (A.transition l s z) w))) (u w)) volume := by
    intro k _
    have hker_cont : Continuous (paramKernelTerm O hd L hL_pos s mPow k hε (A.transition l s z)) :=
      (continuous_paramKernelTerm O hd L hL_pos s hmPow k hε).comp
        (continuous_const.prodMk continuous_id)
    have hf_cont : Continuous (fun w ↦
        (((ε : ℂ) ^ k) • ((chartGammaInvSqrtSchwartz A s w) •
          (evalLiftMatCLM O l s z ∘L
            paramKernelTerm O hd L hL_pos s mPow k hε (A.transition l s z) w))) (u w)) := by
      have h1 : Continuous (fun w ↦
          evalLiftMatCLM O l s z ∘L
            paramKernelTerm O hd L hL_pos s mPow k hε (A.transition l s z) w) :=
        (ContinuousLinearMap.compL ℂ _ _ _ (evalLiftMatCLM O l s z)).continuous.comp hker_cont
      exact ((continuous_const (y := (ε : ℂ) ^ k)).smul
        ((chartGammaInvSqrtSchwartz A s).continuous.smul h1)).clm_apply u.continuous
    refine hf_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact
        (hasCompactSupport_chartGammaInvSqrtSchwartz A s) fun w hw ↦ by
          rw [Function.mem_support] at hw; exact subset_tsupport _ fun h0 ↦ hw (by simp [h0]))
  rw [← integral_finsetSum _ hint_term]
  have hae : (SchwartzMap.toBesselPotentialSpaceCLM ((0 : ℤ) : ℝ) 2 u).toLp =ᵐ[volume] u := by
    rw [toLp_toBesselPotentialSpaceCLM_int_zero]; exact u.coeFn_toLp 2 volume
  rw [kerEvalCLM_apply_of_ae_eq _ _ _ _ hae]
  refine integral_congr_ae (.of_forall fun w ↦ ?_)
  dsimp only [paramSlotKernel, paramKernel]
  rw [comp_finset_sum']
  simp only [Finset.smul_sum, FunLike.coe_sum, Finset.sum_apply, smul_apply, comp_apply, map_smul]
  refine Finset.sum_congr rfl fun k _ ↦ by rw [smul_comm]

omit [BoundarylessManifold I M] in
private theorem kerEvalCLM_comp_transSobolevOp_comp_kerEvalAdjCLM (O : OrthoFrame A F V)
    (s₁ s₂ : Fin A.m)
    (K₁ K₂ : CoordinateSpace (Module.finrank ℝ E) →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)))
    (hK₁_cont : Continuous K₁) (hK₁_cs : HasCompactSupport K₁)
    (hK₂_cont : Continuous K₂) (hK₂_cs : HasCompactSupport K₂) :
    kerEvalCLM K₁ hK₁_cont hK₁_cs ∘L
        transSobolevOp O s₁ s₂ (A.γ s₁) (A.dom_eq s₁ ▸ A.tsupport_γ_subset s₁) true 0 ∘L
        kerEvalAdjCLM K₂ hK₂_cont hK₂_cs =
      ∫ w₁, K₁ w₁ ∘L transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ∘L
        (K₂ (A.transition s₁ s₂ w₁)).adjoint := by
  have hT := contDiff_hasCompactSupport_tsupport_transMatCLM O s₁ s₂ (A.γ s₁)
    (A.dom_eq s₁ ▸ A.tsupport_γ_subset s₁) true
  have hpair_cont : Continuous (fun w₁ ↦
      transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ∘L (K₂ (A.transition s₁ s₂ w₁)).adjoint) := by
    rw [continuous_iff_continuousAt]
    intro w₁
    by_cases hw : w₁ ∈ (chartTransitionDiffeo A s₁ s₂).source
    · have htr : ContinuousAt (A.transition s₁ s₂) w₁ :=
        (chartTransitionDiffeo A s₁ s₂).contDiffOn_toFun.continuousOn.continuousAt
          ((chartTransitionDiffeo A s₁ s₂).isOpen_source.mem_nhds hw)
      have h3 : ContinuousAt (fun x ↦ (K₂ (A.transition s₁ s₂ x)).adjoint) w₁ :=
        ContinuousLinearMap.adjoint.continuous.continuousAt.comp
          (hK₂_cont.continuousAt.comp htr)
      exact ((ContinuousLinearMap.compL ℂ _ _ _).continuous.continuousAt.comp
        hT.1.continuous.continuousAt).clm_apply h3
    · have hw_not : w₁ ∉ tsupport (transMatCLM O (A.γ s₁) s₁ s₂ true) := fun h ↦ hw (hT.2.2 h)
      refine (continuousAt_const (y := (0 : EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F))))).congr ?_
      filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw_not] with x hx
      simp [image_eq_zero_of_notMem_tsupport hx]
  have hint_op : Integrable (fun w₁ ↦
      K₁ w₁ ∘L transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ∘L (K₂ (A.transition s₁ s₂ w₁)).adjoint)
      volume := by
    have hcont : Continuous (fun w₁ ↦
        K₁ w₁ ∘L transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ∘L (K₂ (A.transition s₁ s₂ w₁)).adjoint) :=
      ((ContinuousLinearMap.compL ℂ _ _ _).continuous.comp hK₁_cont).clm_apply hpair_cont
    refine hcont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hK₁_cs fun w₁ hw₁ ↦ ?_)
    rw [Function.mem_support] at hw₁
    exact subset_tsupport _ fun h0 ↦ hw₁ (by simp [h0])
  refine ContinuousLinearMap.ext fun ξ ↦ ?_
  rw [ContinuousLinearMap.integral_apply hint_op ξ]
  simp only [comp_apply]
  have hK₂ξ_mem : MemLp (fun w₂ ↦ (K₂ w₂).adjoint ξ) 2 volume :=
    memLp_kerAdj K₂ hK₂_cont hK₂_cs ξ
  have hpull_mem : MemLp (fun w₁ ↦
      transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ((K₂ (A.transition s₁ s₂ w₁)).adjoint ξ)) 2 volume :=
    memLp_two_of_continuous_hasCompactSupport (hpair_cont.clm_apply continuous_const)
      (HasCompactSupport.of_support_subset_isCompact hT.2.1 fun w₁ hw₁ ↦ by
        rw [Function.mem_support] at hw₁
        exact subset_tsupport _ fun h0 ↦ hw₁ (by simp [h0]))
  have hstep := pullbackSobolevInt_zero_toLpₗᵢ_symm (chartTransitionDiffeo A s₁ s₂)
    (transMatCLM O (A.γ s₁) s₁ s₂ true) hT.1 hT.2.1 hT.2.2 hK₂ξ_mem hpull_mem
  have hae :
      (transSobolevOp O s₁ s₂ (A.γ s₁) (A.dom_eq s₁ ▸ A.tsupport_γ_subset s₁) true 0
          (kerEvalAdjCLM K₂ hK₂_cont hK₂_cs ξ)).toLp =ᵐ[volume]
        fun w₁ ↦ transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ((K₂ (A.transition s₁ s₂ w₁)).adjoint ξ) := by
    rw [show transSobolevOp O s₁ s₂ (A.γ s₁) (A.dom_eq s₁ ▸ A.tsupport_γ_subset s₁) true 0
        (kerEvalAdjCLM K₂ hK₂_cont hK₂_cs ξ) = _ from hstep,
      ← BesselPotentialSpace.toLpₗᵢ_apply, LinearIsometryEquiv.apply_symm_apply]
    exact hpull_mem.coeFn_toLp
  rw [kerEvalCLM_apply_of_ae_eq K₁ hK₁_cont hK₁_cs _ hae]

/-- **Master integral representation of the paired parametrix kernel**:
`globalPair O hk (globalParametrix ...) i j y z` equals an explicit finite sum of Bochner
integrals of `paramSlotKernel` and `transMatCLM`. -/
theorem evRecover_globalParametrix_comp_adjoint_eq_integral
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N : ℕ) {ε : ℝ} (hε : 0 < ε)
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * mPow : ℕ) : ℤ) : ℝ))
    (i j : Fin A.m) (y z : CoordinateSpace (Module.finrank ℝ E)) :
    globalPair O hk (globalParametrix O hd L hL_pos mPow N hε) i j y z =
      ∑ s₁ : Fin A.m, ∑ s₂ : Fin A.m,
        ∫ w₁, paramSlotKernel O hd L hL_pos mPow N hε j z s₁ w₁ ∘L
          transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ∘L
          (paramSlotKernel O hd L hL_pos mPow N hε i y s₂ (A.transition s₁ s₂ w₁)).adjoint := by
  rw [globalPair_eq,
    evRecover_comp_globalParametrix_eq_sum_kerEvalCLM O hd L hL_pos hmPow N hε hk j z,
    evRecover_comp_globalParametrix_eq_sum_kerEvalCLM O hd L hL_pos hmPow N hε hk i y,
    sum_comp_adjoint_eq_sum (H₁ := GlobalSobolev O 0)]
  refine Finset.sum_congr rfl fun s₁ _ ↦ Finset.sum_congr rfl fun s₂ _ ↦ ?_
  rw [triple_comp_adjoint_triple (H₀ := GlobalSobolev O 0),
    subtypeL_comp_subtypeL_adjoint, chartProjCLM_adjoint,
    chartProjCLM_comp_glueProj_comp_chartSingleCLM, kerEvalCLM_adjoint]
  exact kerEvalCLM_comp_transSobolevOp_comp_kerEvalAdjCLM O s₁ s₂
    (paramSlotKernel O hd L hL_pos mPow N hε j z s₁)
    (paramSlotKernel O hd L hL_pos mPow N hε i y s₂)
    (continuous_paramSlotKernel O hd L hL_pos hmPow N hε j z s₁)
    (hasCompactSupport_paramSlotKernel O hd L hL_pos mPow N hε j z s₁)
    (continuous_paramSlotKernel O hd L hL_pos hmPow N hε i y s₂)
    (hasCompactSupport_paramSlotKernel O hd L hL_pos mPow N hε i y s₂)

/-! ### Part 5: Rapid Off-Diagonal Decay, Off-Fixed-Point `O(ε)` Bound, and Localization -/

/-- Uniform rapid off-diagonal decay of a single `paramKernelTerm`. -/
theorem exists_one_add_norm_div_pow_mul_norm_paramKernelTerm_le (s : Fin A.m) {mPow : ℕ}
    (hmPow : Module.finrank ℝ E < 2 * d * mPow) (k K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε)
      (x w : CoordinateSpace (Module.finrank ℝ E)),
        (1 + ‖x - w‖ / ε) ^ K * ‖paramKernelTerm O hd L hL_pos s mPow k hε x w‖ ≤
          C * (ε ^ Module.finrank ℝ E)⁻¹ := by
  have hm : -((2 * d * mPow + k : ℕ) : ℝ) < -(Module.finrank ℝ E : ℝ) :=
    neg_lt_neg (by exact_mod_cast (by omega : Module.finrank ℝ E < 2 * d * mPow + k))
  let g₀ := localExtPrincipalInv O hd L hL_pos s (contDiff_chartCutoff1 A s)
    (chartCutoff1_mem_Icc A s) (hasCompactSupport_chartCutoff1 A s)
    (tsupport_chartCutoff1_subset A s)
  exact Symbol.exists_one_add_norm_div_pow_mul_norm_quantizationKernel_scaleFreq_le
    (PaperLib.cutParametrixSym (localCoeffCLM O O L s) (contDiff_localCoeffCLM O O L s)
      (contDiff_chartCutoff1 A s) d g₀ (contDiff_chartCutoff0 A s) mPow k)
    (PaperLib.isUniform_cutParametrixSym (localCoeffCLM O O L s) (contDiff_localCoeffCLM O O L s)
      (contDiff_chartCutoff1 A s) d g₀ (contDiff_chartCutoff0 A s)
      (hasCompactSupport_chartCutoff0 A s) mPow k)
    hm K

/-- Uniform rapid off-diagonal decay of the summed `paramKernel` on `0 < ε ≤ 1`. -/
theorem exists_one_add_norm_div_pow_mul_norm_paramKernel_le (s : Fin A.m) {mPow : ℕ}
    (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (x w : CoordinateSpace (Module.finrank ℝ E)),
        (1 + ‖x - w‖ / ε) ^ K * ‖paramKernel O hd L hL_pos s mPow N hε x w‖ ≤
          C * (ε ^ Module.finrank ℝ E)⁻¹ := by
  choose Ck hCk_nn hCk using fun k : ℕ ↦
    exists_one_add_norm_div_pow_mul_norm_paramKernelTerm_le O hd L hL_pos s hmPow k K
  refine ⟨∑ k ∈ Finset.range (N + 1), Ck k,
    Finset.sum_nonneg fun k _ ↦ hCk_nn k, fun {ε} hε hε1 x w ↦ ?_⟩
  rw [paramKernel_eq_sum]
  have hnn : 0 ≤ (1 + ‖x - w‖ / ε) ^ K := by positivity
  calc (1 + ‖x - w‖ / ε) ^ K * ‖∑ k ∈ Finset.range (N + 1),
          ((ε : ℂ) ^ k) • paramKernelTerm O hd L hL_pos s mPow k hε x w‖
      ≤ (1 + ‖x - w‖ / ε) ^ K * ∑ k ∈ Finset.range (N + 1),
          ‖((ε : ℂ) ^ k) • paramKernelTerm O hd L hL_pos s mPow k hε x w‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hnn
    _ = ∑ k ∈ Finset.range (N + 1), (1 + ‖x - w‖ / ε) ^ K *
          (ε ^ k * ‖paramKernelTerm O hd L hL_pos s mPow k hε x w‖) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [norm_smul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hε.le]
    _ ≤ ∑ k ∈ Finset.range (N + 1), Ck k * (ε ^ Module.finrank ℝ E)⁻¹ := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        calc (1 + ‖x - w‖ / ε) ^ K * (ε ^ k * ‖paramKernelTerm O hd L hL_pos s mPow k hε x w‖)
            = ε ^ k * ((1 + ‖x - w‖ / ε) ^ K * ‖paramKernelTerm O hd L hL_pos s mPow k hε x w‖) :=
              by ring
          _ ≤ 1 * (Ck k * (ε ^ Module.finrank ℝ E)⁻¹) :=
              mul_le_mul (pow_le_one₀ hε.le hε1) (hCk k hε x w)
                (by positivity) zero_le_one
          _ = Ck k * (ε ^ Module.finrank ℝ E)⁻¹ := one_mul _
    _ = (∑ k ∈ Finset.range (N + 1), Ck k) * (ε ^ Module.finrank ℝ E)⁻¹ := by
        rw [Finset.sum_mul]

/-- **Uniform off-fixed-point `O(ε)` bound**: away from the fixed-point inner balls, the paired
parametrix kernel `(evRecover j (cmap j (f x)) ∘L P_ε) ∘L (evRecover i y ∘L P_ε)†` is `O(ε)`
uniformly in `i, j, y` and `0 < ε ≤ 1`. -/
theorem exists_norm_evRecover_globalParametrix_offFixedPt_le
    (hf : Continuous f)
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N : ℕ)
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * mPow : ℕ) : ℤ) : ℝ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (i j : Fin A.m) (y : CoordinateSpace (Module.finrank ℝ E)),
        y ∈ ball 0 (A.radius i) →
        A.csymm i y ∉ ⋃ p : {x : M // f x = x}, A.fixInnerBall p →
        f (A.csymm i y) ∈ A.dom j →
        ‖globalPair O hk (globalParametrix O hd L hL_pos mPow N hε) i j y
          (A.cmap j (f (A.csymm i y)))‖ ≤ C * ε := by
  obtain ⟨δ, hδ, hsep_atlas⟩ := A.exists_offFixedPt_sep hf
  let n : ℕ := Module.finrank ℝ E
  choose C0s hC0s_nn hC0s using fun s : Fin A.m ↦
    exists_one_add_norm_div_pow_mul_norm_paramKernel_le O hd L hL_pos s hmPow N 0
  choose CKs hCKs_nn hCKs using fun s : Fin A.m ↦
    exists_one_add_norm_div_pow_mul_norm_paramKernel_le O hd L hL_pos s hmPow N (2 * n + 1)
  choose Cγ hCγ_nn hCγ using fun s : Fin A.m ↦ exists_norm_chartGammaInvSqrtSchwartz_le A s
  choose Ctm hCtm_nn hCtm using fun s₁ s₂ : Fin A.m ↦ exists_norm_transMatCLM_le O s₁ s₂
  let C0 : ℝ := ∑ s : Fin A.m, C0s s
  let CK : ℝ := ∑ s : Fin A.m, CKs s
  let Mγ : ℝ := ∑ s : Fin A.m, Cγ s
  let Mtm : ℝ := ∑ s₁ : Fin A.m, ∑ s₂ : Fin A.m, Ctm s₁ s₂
  let rF : ℝ := (Module.finrank ℝ F : ℝ)
  have hC0_nn : 0 ≤ C0 := Finset.sum_nonneg fun s _ ↦ hC0s_nn s
  have hCK_nn : 0 ≤ CK := Finset.sum_nonneg fun s _ ↦ hCKs_nn s
  have hMγ_nn : 0 ≤ Mγ := Finset.sum_nonneg fun s _ ↦ hCγ_nn s
  have hMtm_nn : 0 ≤ Mtm :=
    Finset.sum_nonneg fun s₁ _ ↦ Finset.sum_nonneg fun s₂ _ ↦ hCtm_nn s₁ s₂
  let Kpt : ℝ := Mγ * Mγ * rF * rF * Mtm * (C0 * CK * (2 / δ) ^ (2 * n + 1))
  let Ctot : ℝ :=
    ∑ s₁ : Fin A.m, ∑ _s₂ : Fin A.m, volume.real (ball (0 : CoordinateSpace n) (A.radius s₁)) * Kpt
  refine ⟨Ctot,
    Finset.sum_nonneg fun s₁ _ ↦ Finset.sum_nonneg fun _ _ ↦ by dsimp only [Kpt]; positivity,
    fun {ε} hε hε1 i j y _ hnot_fix hfx_dom ↦ ?_⟩
  let x : M := A.csymm i y
  let z : CoordinateSpace n := A.cmap j (f x)
  rw [evRecover_globalParametrix_comp_adjoint_eq_integral O hd L hL_pos hmPow N hε hk i j y z]
  refine (norm_sum_le _ _).trans ?_
  dsimp only [Ctot]
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s₁ _ ↦ (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun s₂ _ ↦ ?_
  let Fint : CoordinateSpace n →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
    fun w₁ ↦ paramSlotKernel O hd L hL_pos mPow N hε j z s₁ w₁ ∘L
      transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ∘L
      (paramSlotKernel O hd L hL_pos mPow N hε i y s₂ (A.transition s₁ s₂ w₁)).adjoint
  have hF_ball : ∫ w₁, Fint w₁ = ∫ w₁ in ball (0 : CoordinateSpace n) (A.radius s₁), Fint w₁ := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w₁ hw₁ ↦ ?_
    dsimp only [Fint]
    rw [paramSlotKernel_eq_zero_of_notMem_ball O hd L hL_pos mPow N hε j z s₁ hw₁, zero_comp]
  rw [hF_ball]
  have hpk0 : ∀ s a b, ‖paramKernel O hd L hL_pos s mPow N hε a b‖ ≤ C0 * (ε ^ n)⁻¹ := by
    intro s a b
    have h := hC0s s hε hε1 a b
    rw [pow_zero, one_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun t _ ↦ hC0s_nn t) (Finset.mem_univ s)) (by positivity))
  have hpkK : ∀ s a b, (1 + ‖a - b‖ / ε) ^ (2 * n + 1) *
      ‖paramKernel O hd L hL_pos s mPow N hε a b‖ ≤ CK * (ε ^ n)⁻¹ := fun s a b ↦
    (hCKs s hε hε1 a b).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun t _ ↦ hCKs_nn t) (Finset.mem_univ s)) (by positivity))
  have hslot : ∀ l u s w, ‖paramSlotKernel O hd L hL_pos mPow N hε l u s w‖ ≤
      Mγ * rF * ‖paramKernel O hd L hL_pos s mPow N hε (A.transition l s u) w‖ := by
    intro l u s w
    dsimp only [paramSlotKernel]
    rw [norm_smul]
    have hc : ‖chartGammaInvSqrtSchwartz A s w‖ ≤ Mγ :=
      (hCγ s w).trans (Finset.single_le_sum (fun t _ ↦ hCγ_nn t) (Finset.mem_univ s))
    calc ‖chartGammaInvSqrtSchwartz A s w‖ * _
        ≤ Mγ * (‖evalLiftMatCLM O l s u‖ * _) :=
          mul_le_mul hc (opNorm_comp_le _ _) (norm_nonneg _) hMγ_nn
      _ ≤ Mγ * (rF * _) := by gcongr; exact norm_evalLiftMatCLM_le O l s u
      _ = Mγ * rF * _ := by ring
  have hpt : ∀ w₁ ∈ ball (0 : CoordinateSpace n) (A.radius s₁), ‖Fint w₁‖ ≤ Kpt * ε := by
    intro w₁ _
    by_cases hcond : z ∈ A.overlap j s₁ ∧ y ∈ A.overlap i s₂ ∧ w₁ ∈ A.overlap s₁ s₂
    · rcases hcond with ⟨hz_ov, hy_ov, hw_ov⟩
      rw [A.overlap_eq] at hz_ov hy_ov hw_ov
      have hfx_eq : A.csymm j z = f x :=
        A.csymm_cmap (A.bigDom_subset_closedBigDom j (A.dom_subset_bigDom j hfx_dom))
      have hsep := hsep_atlas s₁ s₂ x (A.csymm s₁ w₁) hnot_fix
        (A.bigDom_subset_closedBigDom s₂ hy_ov.2)
        (by rw [← hfx_eq]; exact A.bigDom_subset_closedBigDom s₁ hz_ov.2)
        ⟨A.bigDom_subset_closedBigDom s₁
            (by rw [A.bigDom_eq, A.csymm_eq]; exact ⟨w₁, hw_ov.1, rfl⟩),
          A.bigDom_subset_closedBigDom s₂ hw_ov.2⟩
      have htr1 : A.cmap s₁ (f x) = A.transition j s₁ z := by rw [A.transition_apply, hfx_eq]
      have htr2 : A.cmap s₁ (A.csymm s₁ w₁) = w₁ :=
        A.cmap_csymm (ball_subset_closedBall hw_ov.1)
      rw [htr1, htr2, ← A.transition_apply s₁ s₂ w₁,
        show A.cmap s₂ x = A.transition i s₂ y from (A.transition_apply i s₂ y).symm,
        norm_sub_rev (A.transition s₁ s₂ w₁)] at hsep
      have hpair := norm_kernel_pair_of_sep (n := n) hC0_nn hCK_nn hδ hε (norm_nonneg _)
        (norm_nonneg _) hsep (hpk0 s₁ _ _) (hpk0 s₂ _ _) (hpkK s₁ _ _) (hpkK s₂ _ _)
      have htm_bd : ‖transMatCLM O (A.γ s₁) s₁ s₂ true w₁‖ ≤ Mtm :=
        (hCtm s₁ s₂ w₁).trans ((Finset.single_le_sum (fun s _ ↦ hCtm_nn s₁ s)
          (Finset.mem_univ s₂)).trans (Finset.single_le_sum
            (fun s _ ↦ Finset.sum_nonneg fun s' _ ↦ hCtm_nn s s') (Finset.mem_univ s₁)))
      calc ‖Fint w₁‖
          ≤ ‖paramSlotKernel O hd L hL_pos mPow N hε j z s₁ w₁‖ *
              (‖transMatCLM O (A.γ s₁) s₁ s₂ true w₁‖ *
                ‖(paramSlotKernel O hd L hL_pos mPow N hε i y s₂
                  (A.transition s₁ s₂ w₁)).adjoint‖) :=
            (opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _)
              (norm_nonneg _))
        _ = ‖paramSlotKernel O hd L hL_pos mPow N hε j z s₁ w₁‖ *
              (‖transMatCLM O (A.γ s₁) s₁ s₂ true w₁‖ *
                ‖paramSlotKernel O hd L hL_pos mPow N hε i y s₂ (A.transition s₁ s₂ w₁)‖) := by
            rw [norm_adjoint_eq]
        _ ≤ (Mγ * rF * ‖paramKernel O hd L hL_pos s₁ mPow N hε (A.transition j s₁ z) w₁‖) *
              (Mtm * (Mγ * rF * ‖paramKernel O hd L hL_pos s₂ mPow N hε (A.transition i s₂ y)
                (A.transition s₁ s₂ w₁)‖)) := by
            gcongr; exacts [hslot j z s₁ w₁, hslot i y s₂ _]
        _ = Mγ * Mγ * rF * rF * Mtm *
              (‖paramKernel O hd L hL_pos s₁ mPow N hε (A.transition j s₁ z) w₁‖ *
                ‖paramKernel O hd L hL_pos s₂ mPow N hε (A.transition i s₂ y)
                  (A.transition s₁ s₂ w₁)‖) := by ring
        _ ≤ Mγ * Mγ * rF * rF * Mtm * (C0 * CK * (2 / δ) ^ (2 * n + 1) * ε) := by gcongr
        _ = Kpt * ε := by dsimp only [Kpt]; ring
    · have hzero : Fint w₁ = 0 := by
        dsimp only [Fint, paramSlotKernel]
        by_cases h1 : z ∈ A.overlap j s₁
        · by_cases h2 : y ∈ A.overlap i s₂
          · have h3 : w₁ ∉ A.overlap s₁ s₂ := fun h ↦ hcond ⟨h1, h2, h⟩
            have htm0 : transMatCLM O (A.γ s₁) s₁ s₂ true w₁ = 0 :=
              image_eq_zero_of_notMem_tsupport fun hmem ↦ h3 <|
                (contDiff_hasCompactSupport_tsupport_transMatCLM O s₁ s₂
                  (A.γ s₁) (A.dom_eq s₁ ▸ A.tsupport_γ_subset s₁) true).2.2 hmem
            simp [htm0]
          · simp [evalLiftMatCLM_eq, Set.indicator_of_notMem h2]
        · simp [evalLiftMatCLM_eq, Set.indicator_of_notMem h1]
      rw [hzero, norm_zero]
      dsimp only [Kpt]
      positivity
  calc ‖∫ w₁ in ball (0 : CoordinateSpace n) (A.radius s₁), Fint w₁‖
      ≤ (Kpt * ε) * volume.real (ball (0 : CoordinateSpace n) (A.radius s₁)) :=
        norm_setIntegral_le_of_norm_le_const measure_ball_lt_top hpt
    _ = volume.real (ball (0 : CoordinateSpace n) (A.radius s₁)) * Kpt * ε := by ring

/-- **Near-fixed-point localization**: on the dedicated chart `l₀ = A.fixChart p` of a fixed point
`p`, for `y ∈ ball 0 (A.fixInnerRadius p)` and `z ∈ ball 0 (A.fixOuterRadius p)`, the paired
parametrix kernel equals the localized integral
`∫ w in ball 0 (A.fixOuterRadius p), paramKernel l₀ z w ∘L (paramKernel l₀ y w)†` up to `O(ε)`. -/
theorem exists_norm_evRecover_globalParametrix_fixChart_sub_le
    {mPow : ℕ} (hmPow : Module.finrank ℝ E < 2 * d * mPow) (N : ℕ)
    (hk : Module.finrank ℝ (CoordinateSpace (Module.finrank ℝ E)) <
      2 * ((((d + d) * mPow : ℕ) : ℤ) : ℝ))
    (p : {x : M // f x = x}) :
    let l₀ := A.fixChart p
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ε : ℝ} (hε : 0 < ε), ε ≤ 1 →
      ∀ (y z : CoordinateSpace (Module.finrank ℝ E)),
        y ∈ ball 0 (A.fixInnerRadius p) →
        z ∈ ball 0 (A.fixOuterRadius p) →
        ‖globalPair O hk (globalParametrix O hd L hL_pos mPow N hε) l₀ l₀ y z -
          ∫ w in ball 0 (A.fixOuterRadius p),
            paramKernel O hd L hL_pos l₀ mPow N hε z w ∘L
              (paramKernel O hd L hL_pos l₀ mPow N hε y w).adjoint‖ ≤ C * ε := by
  intro l₀
  let n : ℕ := Module.finrank ℝ E
  obtain ⟨C0, hC0_nn, hC0⟩ :=
    exists_one_add_norm_div_pow_mul_norm_paramKernel_le O hd L hL_pos l₀ hmPow N 0
  obtain ⟨CK, hCK_nn, hCK⟩ :=
    exists_one_add_norm_div_pow_mul_norm_paramKernel_le O hd L hL_pos l₀ hmPow N (2 * n + 1)
  obtain ⟨Cγ, hCγ_nn, hCγ⟩ := exists_norm_chartGammaInvSqrtSchwartz_le A l₀
  obtain ⟨Ctm, hCtm_nn, hCtm⟩ := exists_norm_transMatCLM_le O l₀ l₀
  let r_in : ℝ := A.fixInnerRadius p
  have hr_pos : 0 < r_in := A.fixInnerRadius_pos p
  let Kpt : ℝ := Cγ * Cγ * Ctm * (C0 * CK * (2 / r_in) ^ (2 * n + 1))
  let Ctot : ℝ := volume.real (ball (0 : CoordinateSpace n) (A.radius l₀)) * Kpt
  refine ⟨Ctot, by dsimp only [Ctot, Kpt]; positivity, fun {ε} hε hε1 y z hy hz ↦ ?_⟩
  have hsub_ball : ball (0 : CoordinateSpace n) (A.fixOuterRadius p) ⊆
      ball (0 : CoordinateSpace n) (A.radius l₀) :=
    ball_subset_ball (le_of_lt (A.fixOuterRadius_le p))
  have hy_out : y ∈ ball 0 (A.fixOuterRadius p) :=
    ball_subset_ball (by linarith [A.two_mul_fixInnerRadius_le p, A.fixInnerRadius_pos p]) hy
  have htr_ball : ∀ w ∈ ball (0 : CoordinateSpace n) (A.radius l₀), A.transition l₀ l₀ w = w := by
    intro w hw; rw [A.transition_apply]
    exact A.cmap_csymm (ball_subset_closedBall
      (ball_subset_ball (by linarith [A.radius_pos l₀]) hw))
  have hev_out : ∀ w ∈ ball (0 : CoordinateSpace n) (A.fixOuterRadius p),
      evalLiftMatCLM O l₀ l₀ w = ContinuousLinearMap.id ℂ _ := fun w hw ↦
    evalLiftMatCLM_self_eq_id O l₀ (hsub_ball hw)
      (A.η_fixChart_eq_one
        (by rw [A.fixBall_eq, A.csymm_eq, A.center_fixChart p]; exact ⟨w, hw, rfl⟩))
  rw [evRecover_globalParametrix_comp_adjoint_eq_integral O hd L hL_pos hmPow N hε hk l₀ l₀ y z]
  have hsum_single :
      (∑ s₁ : Fin A.m, ∑ s₂ : Fin A.m,
        ∫ w₁, paramSlotKernel O hd L hL_pos mPow N hε l₀ z s₁ w₁ ∘L
          transMatCLM O (A.γ s₁) s₁ s₂ true w₁ ∘L
          (paramSlotKernel O hd L hL_pos mPow N hε l₀ y s₂ (A.transition s₁ s₂ w₁)).adjoint) =
      ∫ w₁, paramSlotKernel O hd L hL_pos mPow N hε l₀ z l₀ w₁ ∘L
        transMatCLM O (A.γ l₀) l₀ l₀ true w₁ ∘L
        (paramSlotKernel O hd L hL_pos mPow N hε l₀ y l₀ (A.transition l₀ l₀ w₁)).adjoint := by
    rw [Finset.sum_eq_single l₀]
    · rw [Finset.sum_eq_single l₀]
      · intro s₂ _ hs₂
        refine integral_eq_zero_of_ae (.of_forall fun w₁ ↦ ?_)
        dsimp only [l₀]
        rw [paramSlotKernel_fixChart_eq_zero_of_ne O hd L hL_pos mPow N hε p hs₂
          hy_out (A.transition (A.fixChart p) s₂ w₁), map_zero, comp_zero, comp_zero]
        rfl
      · intro h; exact absurd (Finset.mem_univ l₀) h
    · intro s₁ _ hs₁
      refine Finset.sum_eq_zero fun s₂ _ ↦ integral_eq_zero_of_ae (.of_forall fun w₁ ↦ ?_)
      dsimp only [l₀]
      rw [paramSlotKernel_fixChart_eq_zero_of_ne O hd L hL_pos mPow N hε p hs₁ hz w₁, zero_comp]
      rfl
    · intro h; exact absurd (Finset.mem_univ l₀) h
  rw [hsum_single]
  let Fint : CoordinateSpace n →
      EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
        EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) :=
    fun w₁ ↦ paramSlotKernel O hd L hL_pos mPow N hε l₀ z l₀ w₁ ∘L
      transMatCLM O (A.γ l₀) l₀ l₀ true w₁ ∘L
      (paramSlotKernel O hd L hL_pos mPow N hε l₀ y l₀ (A.transition l₀ l₀ w₁)).adjoint
  have hF_ball : ∫ w₁, Fint w₁ = ∫ w₁ in ball (0 : CoordinateSpace n) (A.radius l₀), Fint w₁ := by
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun w₁ hw₁ ↦ ?_
    dsimp only [Fint]
    rw [paramSlotKernel_eq_zero_of_notMem_ball O hd L hL_pos mPow N hε l₀ z l₀ hw₁, zero_comp]
  have hF_int_on : IntegrableOn Fint (ball (0 : CoordinateSpace n) (A.radius l₀)) volume := by
    have hK₁ := continuous_paramSlotKernel O hd L hL_pos hmPow N hε l₀ z l₀
    have hK₂ := continuous_paramSlotKernel O hd L hL_pos hmPow N hε l₀ y l₀
    have hT := contDiff_hasCompactSupport_tsupport_transMatCLM O l₀ l₀ (A.γ l₀)
      (A.dom_eq l₀ ▸ A.tsupport_γ_subset l₀) true
    have hF_cont : ContinuousOn Fint (ball (0 : CoordinateSpace n) (A.radius l₀)) := by
      have h3 : ContinuousOn (fun w ↦
          (paramSlotKernel O hd L hL_pos mPow N hε l₀ y l₀ (A.transition l₀ l₀ w)).adjoint)
          (ball 0 (A.radius l₀)) :=
        ContinuousLinearMap.adjoint.continuous.comp_continuousOn
          (hK₂.comp_continuousOn (continuousOn_id.congr fun w hw ↦ htr_ball w hw))
      have h23 : ContinuousOn (fun w ↦
          transMatCLM O (A.γ l₀) l₀ l₀ true w ∘L
            (paramSlotKernel O hd L hL_pos mPow N hε l₀ y l₀ (A.transition l₀ l₀ w)).adjoint)
          (ball 0 (A.radius l₀)) :=
        ((ContinuousLinearMap.compL ℂ _ _ _).continuous.comp_continuousOn
          hT.1.continuous.continuousOn).clm_apply h3
      exact ((ContinuousLinearMap.compL ℂ _ _ _).continuous.comp_continuousOn
        hK₁.continuousOn).clm_apply h23
    have hcomp_F : Continuous Fint := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hw : w ∈ ball (0 : CoordinateSpace n) (A.radius l₀)
      · exact hF_cont.continuousAt (isOpen_ball.mem_nhds hw)
      · have hw_not : w ∉ tsupport (paramSlotKernel O hd L hL_pos mPow N hε l₀ z l₀) := by
          intro hmem
          have hts : tsupport (paramSlotKernel O hd L hL_pos mPow N hε l₀ z l₀) ⊆
              tsupport (A.chartWeight l₀) := by
            rw [← tsupport_chartGammaInvSqrtSchwartz]
            refine closure_mono fun x hx ↦ ?_
            rw [Function.mem_support, paramSlotKernel] at hx
            exact Function.mem_support.mpr fun h0 ↦ hx (by rw [h0, zero_smul])
          exact hw (A.tsupport_chartWeight_subset l₀ (hts hmem))
        refine (continuousAt_const (y := (0 : EuclideanSpace ℂ (Fin (Module.finrank ℝ F)) →L[ℂ]
          EuclideanSpace ℂ (Fin (Module.finrank ℝ F))))).congr ?_
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hw_not] with x hx
        simp [Fint, image_eq_zero_of_notMem_tsupport hx]
    obtain ⟨B, hB⟩ := (HasCompactSupport.of_support_subset_isCompact
      (hasCompactSupport_paramSlotKernel O hd L hL_pos mPow N hε l₀ z l₀) fun w hw ↦ by
        rw [Function.mem_support] at hw
        exact subset_tsupport _ fun h0 ↦ hw (by simp [Fint, h0])).exists_bound_of_continuous
      hcomp_F
    exact IntegrableOn.of_bound measure_ball_lt_top
      (hF_cont.aestronglyMeasurable measurableSet_ball) B
      (ae_restrict_of_forall_mem measurableSet_ball fun w _ ↦ hB w)
  have hF_split :
      ∫ w₁ in ball (0 : CoordinateSpace n) (A.radius l₀), Fint w₁ =
        (∫ w₁ in ball (0 : CoordinateSpace n) (A.fixOuterRadius p), Fint w₁) +
          ∫ w₁ in ball (0 : CoordinateSpace n) (A.radius l₀) \
            ball (0 : CoordinateSpace n) (A.fixOuterRadius p), Fint w₁ := by
    have h := setIntegral_union (μ := volume) (f := Fint) disjoint_sdiff_self_right
      (measurableSet_ball.diff measurableSet_ball)
      (hF_int_on.mono_set hsub_ball) (hF_int_on.mono_set Set.sdiff_subset)
    rwa [Set.union_sdiff_cancel hsub_ball] at h
  have hinner_eq :
      ∫ w₁ in ball (0 : CoordinateSpace n) (A.fixOuterRadius p), Fint w₁ =
        ∫ w₁ in ball (0 : CoordinateSpace n) (A.fixOuterRadius p),
          paramKernel O hd L hL_pos l₀ mPow N hε z w₁ ∘L
            (paramKernel O hd L hL_pos l₀ mPow N hε y w₁).adjoint := by
    refine setIntegral_congr_fun measurableSet_ball fun w₁ hw₁ ↦ ?_
    dsimp only [Fint, paramSlotKernel]
    rw [htr_ball w₁ (hsub_ball hw₁), htr_ball z (hsub_ball hz), htr_ball y (hsub_ball hy_out),
      hev_out z hz, hev_out y hy_out, id_comp, id_comp,
      chartGammaInvSqrtSchwartz_fixChart_eq_one A p hw₁, one_smul, one_smul,
      transMatCLM_fixChart_eq_id O p hw₁, id_comp]
  rw [hF_ball, hF_split, hinner_eq, add_sub_cancel_left]
  have htail_pt : ∀ w₁ ∈ ball (0 : CoordinateSpace n) (A.radius l₀) \
      ball (0 : CoordinateSpace n) (A.fixOuterRadius p), ‖Fint w₁‖ ≤ Kpt * ε := by
    intro w₁ ⟨hw_in, hw_out⟩
    have hsep : r_in ≤ ‖z - w₁‖ + ‖y - w₁‖ := by
      have hy_lt : ‖y‖ < r_in := by simpa [Metric.mem_ball, dist_zero_right] using hy
      have hw_ge : A.fixOuterRadius p ≤ ‖w₁‖ := by
        simpa [Metric.mem_ball, dist_zero_right, not_lt] using hw_out
      have htri : ‖w₁‖ - ‖y‖ ≤ ‖y - w₁‖ := by
        rw [norm_sub_rev]; exact norm_sub_norm_le w₁ y
      linarith [A.two_mul_fixInnerRadius_le p, norm_nonneg (z - w₁)]
    have hpair := norm_kernel_pair_of_sep (n := n) hC0_nn hCK_nn hr_pos hε (norm_nonneg _)
      (norm_nonneg _) hsep
      (by simpa only [pow_zero, one_mul] using hC0 hε hε1 z w₁)
      (by simpa only [pow_zero, one_mul] using hC0 hε hε1 y w₁)
      (hCK hε hε1 z w₁) (hCK hε hε1 y w₁)
    dsimp only [Fint, paramSlotKernel]
    rw [htr_ball w₁ hw_in, htr_ball z (hsub_ball hz), htr_ball y (hsub_ball hy_out),
      hev_out z hz, hev_out y hy_out, id_comp, id_comp]
    calc _ ≤ ‖chartGammaInvSqrtSchwartz A l₀ w₁ • paramKernel O hd L hL_pos l₀ mPow N hε z w₁‖ *
            (‖transMatCLM O (A.γ l₀) l₀ l₀ true w₁‖ *
              ‖(chartGammaInvSqrtSchwartz A l₀ w₁ •
                paramKernel O hd L hL_pos l₀ mPow N hε y w₁).adjoint‖) :=
          (opNorm_comp_le _ _).trans
            (mul_le_mul_of_nonneg_left (opNorm_comp_le _ _) (norm_nonneg _))
      _ = (‖chartGammaInvSqrtSchwartz A l₀ w₁‖ * ‖paramKernel O hd L hL_pos l₀ mPow N hε z w₁‖) *
            (‖transMatCLM O (A.γ l₀) l₀ l₀ true w₁‖ *
              (‖chartGammaInvSqrtSchwartz A l₀ w₁‖ *
                ‖paramKernel O hd L hL_pos l₀ mPow N hε y w₁‖)) := by
          rw [norm_adjoint_eq, norm_smul, norm_smul]
      _ ≤ (Cγ * ‖paramKernel O hd L hL_pos l₀ mPow N hε z w₁‖) *
            (Ctm * (Cγ * ‖paramKernel O hd L hL_pos l₀ mPow N hε y w₁‖)) := by
          gcongr; exacts [hCγ w₁, hCtm w₁, hCγ w₁]
      _ = Cγ * Cγ * Ctm * (‖paramKernel O hd L hL_pos l₀ mPow N hε z w₁‖ *
            ‖paramKernel O hd L hL_pos l₀ mPow N hε y w₁‖) := by ring
      _ ≤ Cγ * Cγ * Ctm * (C0 * CK * (2 / r_in) ^ (2 * n + 1) * ε) := by gcongr
      _ = Kpt * ε := by dsimp only [Kpt]; ring
  have hvol_lt : volume (ball (0 : CoordinateSpace n) (A.radius l₀) \
      ball (0 : CoordinateSpace n) (A.fixOuterRadius p)) < ⊤ :=
    (measure_mono Set.sdiff_subset).trans_lt measure_ball_lt_top
  have hvol_le : volume.real (ball (0 : CoordinateSpace n) (A.radius l₀) \
      ball (0 : CoordinateSpace n) (A.fixOuterRadius p)) ≤
      volume.real (ball (0 : CoordinateSpace n) (A.radius l₀)) :=
    measureReal_mono Set.sdiff_subset measure_ball_lt_top.ne
  calc ‖∫ w₁ in ball (0 : CoordinateSpace n) (A.radius l₀) \
          ball (0 : CoordinateSpace n) (A.fixOuterRadius p), Fint w₁‖
      ≤ (Kpt * ε) * volume.real (ball (0 : CoordinateSpace n) (A.radius l₀) \
          ball (0 : CoordinateSpace n) (A.fixOuterRadius p)) :=
        norm_setIntegral_le_of_norm_le_const hvol_lt htail_pt
    _ ≤ (Kpt * ε) * volume.real (ball (0 : CoordinateSpace n) (A.radius l₀)) :=
        mul_le_mul_of_nonneg_left hvol_le (by dsimp only [Kpt]; positivity)
    _ = Ctot * ε := by dsimp only [Ctot]; ring

end WithLaplacian
end ParametrixKernel
end
end
end TauCeti
