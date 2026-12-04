/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.WeightedManifoldH1
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Basic

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import PaperLib.Analysis.EllipticPDE.InteriorH2Estimate
import PaperLib.Analysis.Sobolev.WeightedManifoldCompactness
import TauCeti.Analysis.Sobolev.W1p.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.Truncation
import TauCeti.Analysis.Sobolev.Wkp.LineDeriv
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.DivergenceTheorem
import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Chart
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.Topology.VectorBundle.Riemannian.Basic

/-!
# Elliptic Regularity and Unique-Continuation Witnesses for Manifold Schrödinger Operators

On a smooth boundaryless Lindelöf Riemannian manifold `(M, g)` with Riemannian volume
`riemannianVolume I M` and an admissible potential `V : M → ℝ`
(`RiemannianSobolev.IsAdmissiblePotential`), this module proves local `H²` regularity and zero-set
vanishing for weak Schrödinger solutions together with unconditional base cases and sharpness
witnesses under standard Lean axioms.

## Main results

* `PaperLib.RiemannianSobolev.gilbargTrudinger_weakSchrodinger_zero_ae_on_zeroSet`: if
  `w ∈ H¹_V(M)` and `h ∈ L²(M)` satisfy `⟪w, φ⟫_{H¹_V} = ⟪h, toL2 φ⟫_{L²}` for all
  `φ ∈ H¹_V(M)`, with `V` locally essentially bounded, then `h x = 0` almost everywhere on
  `{toL2 w = 0}`.
* `PaperLib.RiemannianSobolev.weakSolution_zero_bounded_decay`: zero-solution `L^∞` and decay
  base case.
* `PaperLib.RiemannianSobolev.smoothCompact_weakSchrodinger_zero_on_open`: smooth compactly
  supported base case on an open vanishing set.
* `PaperLib.RiemannianSobolev.not_garofaloLin_without_nonzero`: sharpness of the nontriviality
  hypothesis `w ≠ 0` for almost-everywhere non-vanishing of weak eigenfunctions.
* `PaperLib.RiemannianSobolev.not_gilbargTrudinger_without_pde`: sharpness of the weak Schrödinger
  equation hypothesis in `gilbargTrudinger_weakSchrodinger_zero_ae_on_zeroSet`.

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  2nd ed., Grundlehren der mathematischen Wissenschaften, vol. 224, Springer-Verlag, Berlin, 1983.
* G. Stampacchia, *Le problème de Dirichlet pour les équations elliptiques du second ordre à
  coefficients discontinus*, Ann. Inst. Fourier (Grenoble) **15** (1965), no. 1, 189–258.
-/

public section

open Bundle FiberBundle Filter Function MeasureTheory Metric Module Riemannian.Tensor
  RiemannianSobolev Set TauCeti TauCeti.Manifold TauCeti.PDE TopologicalSpace
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace Manifold Matrix NNReal
  RealInnerProductSpace Topology

noncomputable section

namespace PaperLib.RiemannianSobolev

private theorem secondCountable_of_lindelof_ser {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
    [LindelofSpace M] : SecondCountableTopology M := by
  have : SecondCountableTopology H := I.secondCountableTopology
  obtain ⟨s, hsc, hsU⟩ := LindelofSpace.elim_nhds_subcover (fun x : M ↦ (chartAt H x).source)
    fun x ↦ chart_source_mem_nhds H x
  exact ChartedSpace.secondCountable_of_countable_cover H hsU hsc

/-! ### 1. Chart Localization and `H²_loc` Zero-Set Vanishing -/

section ChartLocalization

private def modelToEuclidean (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
  ((Module.finBasis ℝ E).equiv (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).toBasis
    (Equiv.refl _)).toContinuousLinearEquiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma modelToEuclidean_symm_basisFun (i : Fin (Module.finrank ℝ E)) :
    (modelToEuclidean E).symm (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i) =
      Module.finBasis ℝ E i := by
  simpa using (congrArg (modelToEuclidean E).symm
    (show modelToEuclidean E (Module.finBasis ℝ E i) =
      EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i by
        simp [modelToEuclidean])).symm

private lemma map_addHaar_modelToEuclidean :
    let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
    (Module.finBasis ℝ E).addHaar.map (modelToEuclidean E) = volume := by
  dsimp only; let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  rw [← (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ).addHaar_eq_volume,
    (Module.finBasis ℝ E).map_addHaar (modelToEuclidean E)]
  congr 1; ext i; simp [modelToEuclidean]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

private def chartOpen (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) : Set M :=
  (extChartAt I p).source ∩ (extChartAt I p) ⁻¹' ((modelToEuclidean E).symm '' (B : Set _))

private lemma chartOpen_props (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target) :
    IsOpen (chartOpen (I := I) p B) ∧ chartOpen (I := I) p B ⊆ (chartAt H p).source ∧
      extChartAt I p '' chartOpen (I := I) p B = (modelToEuclidean E).symm '' (B : Set _) ∧
      modelToEuclidean E ⁻¹' (B : Set _) = (modelToEuclidean E).symm '' (B : Set _) := by
  have hLB : IsOpen ((modelToEuclidean E).symm '' (B : Set _)) :=
    (modelToEuclidean E).symm.toHomeomorph.isOpenMap _ B.isOpen
  have hU_sub : chartOpen (I := I) p B ⊆ (chartAt H p).source := by
    rw [chartOpen, ← extChartAt_source (I := I)]; exact inter_subset_left
  refine ⟨isOpen_extChartAt_preimage' p hLB, hU_sub, ?_, ?_⟩
  · rw [chartOpen, PartialEquiv.image_source_inter_eq',
      PartialEquiv.target_inter_inv_preimage_preimage, inter_eq_right.2]
    rintro _ ⟨ξ, hξ, rfl⟩; exact hB_target ξ hξ
  · ext y; exact ⟨fun hy ↦ ⟨modelToEuclidean E y, hy, (modelToEuclidean E).symm_apply_apply y⟩,
      fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simpa using hξ⟩

private lemma chartOpen_mem_self (p : M) {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (hξ₀ : ξ₀ = modelToEuclidean E (extChartAt I p p))
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))} (hmem : ξ₀ ∈ (B : Set _)) :
    p ∈ chartOpen (I := I) p B :=
  ⟨mem_extChartAt_source p, ⟨ξ₀, hmem, by rw [hξ₀, (modelToEuclidean E).symm_apply_apply]⟩⟩

private def chartPullbackFn (p : M) (f : M → ℝ)
    (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  f ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

private lemma chartSymm_contMDiffOn [IsManifold I ∞ M] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) I ∞
      (fun ξ ↦ (extChartAt I p).symm ((modelToEuclidean E).symm ξ)) s :=
  (contMDiffOn_extChartAt_symm p).comp (modelToEuclidean E).symm.contDiff.contMDiff.contMDiffOn hs

private lemma exists_chart_lifted_smoothCompactFun [T2Space M] [IsManifold I ∞ M] (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (φ : 𝓓(B, ℝ)) :
    ∃ Φ : SmoothCompactFun I M, tsupport (Φ : M → ℝ) ⊆ chartOpen (I := I) p B ∧
      ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p (Φ : M → ℝ) ξ = φ ξ := by
  let L := modelToEuclidean E
  let φE : E → ℝ := fun y ↦ φ (L y)
  have hφE_cd : ContDiff ℝ ∞ φE := φ.contDiff.comp L.contDiff
  have hφE_supp_eq : tsupport φE = L.symm '' tsupport (φ : EuclideanSpace ℝ _ → ℝ) := by
    rw [tsupport, show Function.support φE =
        L.toHomeomorph ⁻¹' Function.support (φ : EuclideanSpace ℝ _ → ℝ) from rfl,
      ← L.toHomeomorph.preimage_closure]
    exact Set.ext fun y ↦ ⟨fun hy ↦ ⟨L y, hy, L.symm_apply_apply y⟩,
      fun ⟨ξ, hξ, h⟩ ↦ h ▸ by simpa [tsupport] using hξ⟩
  have hφE_comp : HasCompactSupport φE := by
    rw [HasCompactSupport, hφE_supp_eq]; exact φ.hasCompactSupport.isCompact.image L.symm.continuous
  have hφE_sub : tsupport φE ⊆ (extChartAt I p).target := by
    rw [hφE_supp_eq]; rintro _ ⟨ξ, hξ, rfl⟩; exact hB_target ξ (φ.tsupport_subset hξ)
  obtain ⟨Φfun, hΦ_cd, hΦ_comp, hΦ_supp, hΦ_eq⟩ :=
    TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq hφE_cd hφE_comp hφE_sub
  let Φ : SmoothCompactFun I M := SmoothCompactFun.mk ⟨Φfun, hΦ_cd⟩ hΦ_comp
  have hΦ_coe : (Φ : M → ℝ) = Φfun := SmoothCompactFun.coe_mk ⟨Φfun, hΦ_cd⟩ hΦ_comp
  refine ⟨Φ, ?_, fun ξ hξ ↦ ?_⟩
  · rw [hΦ_coe]
    refine hΦ_supp.trans ?_
    rw [hφE_supp_eq]; rintro _ ⟨y, ⟨ξ, hξ, rfl⟩, rfl⟩
    have ht : L.symm ξ ∈ (extChartAt I p).target := hB_target ξ (φ.tsupport_subset hξ)
    refine ⟨(extChartAt I p).map_target ht, ?_⟩
    rw [mem_preimage, (extChartAt I p).right_inv ht]; exact ⟨ξ, φ.tsupport_subset hξ, rfl⟩
  · rw [chartPullbackFn, hΦ_coe]
    simpa [φE, L] using hΦ_eq (L.symm ξ) (hB_target ξ hξ)

private def chartDensity [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : ℝ :=
  chartVolumeDensity (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

private def chartDivCoeff [IsManifold I 1 M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (p : M) (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  chartDensity (I := I) p ξ •
    chartInvGramMatrix (I := I) p ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))

private lemma chartDensity_contDiffOn [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M)
    {s : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    (hs : s ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    ContDiffOn ℝ ∞ (chartDensity (I := I) p) s := by
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  refine contMDiffOn_iff_contDiffOn.1
    ((contMDiffOn_chartVolumeDensity (I := I) p).comp (chartSymm_contMDiffOn (I := I) p hs)
      fun ξ hξ ↦ ?_)
  simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
    (extChartAt I p).map_target (hs hξ)

private lemma inner_mgradient_inChart [I.Boundaryless] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (p : M) {y : M}
    (hy : y ∈ (extChartAt I p).source) (u v : SmoothCompactFun I M) :
    let ξ := modelToEuclidean E (extChartAt I p y)
    inner ℝ (mgradient I (u : M → ℝ) y) (mgradient I (v : M → ℝ) y) =
      (∇ (chartPullbackFn (I := I) p v) ξ).ofLp ⬝ᵥ
        ((chartInvGramMatrix (I := I) p y) *ᵥ (∇ (chartPullbackFn (I := I) p u) ξ).ofLp) := by
  intro ξ
  let L := modelToEuclidean E
  have hy_src : y ∈ (chartAt H p).source := by rwa [← extChartAt_source (I := I)]
  have hsymm_G : (chartInvGramMatrix (I := I) p y)ᵀ = chartInvGramMatrix (I := I) p y := by
    have hG : (chartGramMatrix (I := I) p y)ᵀ = chartGramMatrix (I := I) p y := by
      ext i j; simp only [Matrix.transpose_apply, chartGramMatrix_apply]; exact real_inner_comm _ _
    rw [chartInvGramMatrix_def, Matrix.transpose_nonsing_inv, hG]
  have hcoord (w : SmoothCompactFun I M) (j : Fin (Module.finrank ℝ E)) :
      inner ℝ (chartLocalFrame (I := I) p j y) (mgradient I (w : M → ℝ) y) =
        ∇ (chartPullbackFn (I := I) p w) ξ j := by
    rw [inner_mgradient_right,
      mvfderiv_chartLocalFrame p hy_src (w.contMDiff.mdifferentiable (by simp) y) j]
    have hwc : DifferentiableAt ℝ ((w : M → ℝ) ∘ (extChartAt I p).symm) (extChartAt I p y) :=
      ((contMDiffOn_iff_contDiffOn.1 ((w.contMDiff.of_le (by simp)).comp_contMDiffOn
        (contMDiffOn_extChartAt_symm p))).contDiffAt
        ((isOpen_extChartAt_target p).mem_nhds ((extChartAt I p).map_source hy))).differentiableAt
        one_ne_zero
    have hξeq : L.symm ξ = extChartAt I p y := L.symm_apply_apply _
    have hcomp := ((hξeq ▸ hwc.hasFDerivAt).comp ξ L.symm.hasFDerivAt).fderiv
    have hgrad : ∇ (chartPullbackFn (I := I) p w) ξ j = fderiv ℝ (chartPullbackFn (I := I) p w) ξ
        (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j) := by
      have h1 : ⟪∇ (chartPullbackFn (I := I) p w) ξ,
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ j⟫_ℝ =
          ∇ (chartPullbackFn (I := I) p w) ξ j := by
        rw [real_inner_comm, EuclideanSpace.basisFun_inner]
      rw [← h1, gradient, InnerProductSpace.toDual_symm_apply]
    rw [hgrad, show chartPullbackFn (I := I) p w = ((w : M → ℝ) ∘ (extChartAt I p).symm) ∘ L.symm
      from rfl, hcomp, ContinuousLinearMap.comp_apply, hξeq]
    exact congrArg _ (modelToEuclidean_symm_basisFun (E := E) j).symm
  conv_lhs =>
    rw [← (sum_inner_chartDualFrame_smul (I := I) p hy_src (mgradient I (u : M → ℝ) y)).2]
  rw [sum_inner]
  simp only [real_inner_smul_left, hcoord u, chartDualFrame_apply, sum_inner,
    real_inner_smul_left, hcoord v, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show chartInvGramMatrix (I := I) p y j k = chartInvGramMatrix (I := I) p y k j from by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsymm_G k) j]; ring

private lemma chartCoeff_smooth_and_elliptic [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] (p : M)
    {ξ₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hcl : closedBall ξ₀ r ⊆ (modelToEuclidean E).symm ⁻¹' (extChartAt I p).target) :
    (∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ chartDivCoeff (I := I) p ξ i j) (closedBall ξ₀ r)) ∧
      ∃ lam Lam : ℝ, UniformlyEllipticOn (ball ξ₀ r) (chartDivCoeff (I := I) p) lam Lam := by
  let L := modelToEuclidean E
  let a := chartDivCoeff (I := I) p
  let _ : IsManifold I ((∞ : ℕ∞ω) + 1) M := by
    simpa using (inferInstance : IsManifold I (∞ : ℕ∞ω) M)
  have hmem_base : ∀ ξ ∈ closedBall ξ₀ r,
      (extChartAt I p).symm (L.symm ξ) ∈ (trivializationAt E (TangentSpace I) p).baseSet :=
    fun ξ hξ ↦ by simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I p).map_target (hcl hξ)
  have ha_cd (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) (closedBall ξ₀ r) :=
    (chartDensity_contDiffOn (I := I) p hcl).mul (contMDiffOn_iff_contDiffOn.1
      ((contMDiffOn_chartInvGramMatrix_entry (I := I) p i j).comp
        (chartSymm_contMDiffOn (I := I) p hcl) hmem_base))
  refine ⟨ha_cd, ?_⟩
  have ha_cont : ContinuousOn a (closedBall ξ₀ r) :=
    continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦ (ha_cd i j).continuousOn
  obtain ⟨M_up, hM_up⟩ := ((isCompact_closedBall ξ₀ r).image_of_continuousOn
    (continuousOn_finsetSum _ fun i _ ↦ continuousOn_finsetSum _ fun j _ ↦
      continuous_abs.comp_continuousOn (ha_cd i j).continuousOn)).bddAbove
  have hM_bound (ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) (hξ : ξ ∈ closedBall ξ₀ r)
      (η ζ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
      |η.ofLp ⬝ᵥ (a ξ *ᵥ ζ.ofLp)| ≤ max M_up 1 * ‖η‖ * ‖ζ‖ := by
    have h2 := (matrixBilinearForm (a ξ)).le_opNorm₂ η ζ
    rw [matrixBilinearForm_apply, Real.norm_eq_abs] at h2
    exact h2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((norm_matrixBilinearForm_le_sum_abs (a ξ)).trans ((hM_up ⟨ξ, hξ, rfl⟩).trans
        (le_max_left _ _))) (norm_nonneg η)) (norm_nonneg ζ))
  by_cases hd : Module.finrank ℝ E = 0
  · refine ⟨1, max M_up 1, uniformlyEllipticOn_iff.mpr ⟨one_pos, le_max_right _ _,
      fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    have hv0 : v = 0 := by ext i; exact Fin.elim0 (hd ▸ i)
    simp [hv0]
  · have hpos_d : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero hd
    let e0 := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ ⟨0, hpos_d⟩
    let K := closedBall ξ₀ r ×ˢ Metric.sphere (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) 1
    let Q : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
          fun p' ↦ (a p'.1).toQuadraticForm' p'.2.ofLp
    have hQ_cont : ContinuousOn Q K := by
      have hmat : ContinuousOn (fun p' : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ×
          EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦ matrixBilinearForm (a p'.1)) K :=
        continuous_matrixBilinearForm.comp_continuousOn
          (ha_cont.comp continuousOn_fst fun _ h ↦ h.1)
      exact ((hmat.clm_apply continuousOn_snd).clm_apply continuousOn_snd).congr fun p' _ ↦ by
        simp [Q, matrixBilinearForm_apply, Matrix.toQuadraticForm'_apply]
    obtain ⟨⟨ξ_min, v_min⟩, hmin_mem, hmin⟩ := ((isCompact_closedBall ξ₀ r).prod
      (isCompact_sphere 0 1)).exists_isMinOn ⟨(ξ₀, e0), mem_closedBall_self hr.le, by simp [e0]⟩
      hQ_cont
    have hlam_pos : 0 < Q (ξ_min, v_min) := by
      let y_min := (extChartAt I p).symm (L.symm ξ_min)
      have hGinv_pd : (chartInvGramMatrix (I := I) p y_min).PosDef := by
        rw [chartInvGramMatrix_def]
        exact (posDef_chartGramMatrix p (hmem_base ξ_min hmin_mem.1)).inv
      have hv_ne' : v_min.ofLp ≠ 0 := fun h0 ↦ by
        have := hmin_mem.2; simp [WithLp.ofLp_injective 2 h0] at this
      have hquad : 0 < v_min.ofLp ⬝ᵥ (chartInvGramMatrix (I := I) p y_min *ᵥ v_min.ofLp) := by
        simpa [star_trivial] using hGinv_pd.dotProduct_mulVec_pos hv_ne'
      have hQeq : Q (ξ_min, v_min) = chartDensity (I := I) p ξ_min *
          (v_min.ofLp ⬝ᵥ (chartInvGramMatrix (I := I) p y_min *ᵥ v_min.ofLp)) := by
        dsimp only [Q, a, chartDivCoeff, chartDensity, y_min, L]
        rw [Matrix.toQuadraticForm'_apply, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      exact hQeq ▸ mul_pos (chartVolumeDensity_pos p (hmem_base ξ_min hmin_mem.1)) hquad
    refine ⟨min (Q (ξ_min, v_min)) 1, max M_up 1, uniformlyEllipticOn_iff.mpr
      ⟨lt_min hlam_pos one_pos, (min_le_right _ _).trans (le_max_right _ _),
        fun ξ hξ ↦ ⟨fun v ↦ ?_, hM_bound ξ (ball_subset_closedBall hξ)⟩⟩⟩
    by_cases hv : v = 0
    · simp [hv]
    · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hle_min : min (Q (ξ_min, v_min)) 1 ≤ Q (ξ, ‖v‖⁻¹ • v) :=
        (min_le_left _ _).trans (hmin ⟨ball_subset_closedBall hξ, by simp [norm_smul, hvn.ne']⟩)
      have hscale : Q (ξ, ‖v‖⁻¹ • v) = (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v.ofLp := by
        simp only [Q, Matrix.toQuadraticForm'_apply, WithLp.ofLp_smul, Matrix.mulVec_smul,
          dotProduct_smul, smul_dotProduct, smul_eq_mul]; field_simp [hvn.ne']
      rw [hscale] at hle_min
      have hmul := mul_le_mul_of_nonneg_right hle_min (sq_nonneg ‖v‖)
      have hcancel : (‖v‖ ^ 2)⁻¹ * (a ξ).toQuadraticForm' v.ofLp * ‖v‖ ^ 2 =
          (a ξ).toQuadraticForm' v.ofLp := by field_simp [hvn.ne']
      linarith

section MeasureTransfer

variable [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma setIntegral_chartOpen_eq (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (g : M → ℝ) :
    ∫ x in chartOpen (I := I) p B, g x ∂riemannianVolume I M =
      ∫ ξ in B, chartDensity (I := I) p ξ * chartPullbackFn (I := I) p g ξ := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ := chartOpen_props (I := I) p B hB_target
  rw [setIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet g, hU_img, ← hL_preimg]
  have hmeasL : MeasurableEmbedding (modelToEuclidean E) :=
    (modelToEuclidean E).toHomeomorph.measurableEmbedding
  have hchg := hmeasL.setIntegral_map (μ := (Module.finBasis ℝ E).addHaar)
    (fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p g ξ) (B : Set _)
  rw [map_addHaar_modelToEuclidean (E := E)] at hchg; rw [hchg]
  exact setIntegral_congr_fun (B.isOpen.measurableSet.preimage hmeasL.measurable)
    fun y _ ↦ by simp [chartDensity, chartPullbackFn, smul_eq_mul]

private lemma setLIntegral_chartOpen_eq (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (g : M → ℝ≥0∞) :
    ∫⁻ x in chartOpen (I := I) p B, g x ∂riemannianVolume I M =
      ∫⁻ ξ in B, ENNReal.ofReal (chartDensity (I := I) p ξ) *
        g ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) := by
  let _ : MeasurableSpace E := borel E; let _ : BorelSpace E := ⟨rfl⟩
  obtain ⟨hU_open, hU_src, hU_img, hL_preimg⟩ := chartOpen_props (I := I) p B hB_target
  rw [setLIntegral_riemannianVolume_of_subset hU_src hU_open.measurableSet g, hU_img, ← hL_preimg]
  have hmeasL : MeasurableEmbedding (modelToEuclidean E) :=
    (modelToEuclidean E).toHomeomorph.measurableEmbedding
  have hchg : ∫⁻ ξ in (B : Set _), ENNReal.ofReal (chartDensity (I := I) p ξ) *
        g ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) ∂volume =
      ∫⁻ y in (modelToEuclidean E) ⁻¹' (B : Set _),
        ENNReal.ofReal (chartDensity (I := I) p ((modelToEuclidean E) y)) *
          g ((extChartAt I p).symm ((modelToEuclidean E).symm ((modelToEuclidean E) y)))
        ∂(Module.finBasis ℝ E).addHaar := by
    rw [← map_addHaar_modelToEuclidean (E := E),
      Measure.restrict_map hmeasL.measurable B.isOpen.measurableSet, hmeasL.lintegral_map]
  rw [setLIntegral_congr_fun (B.isOpen.measurableSet.preimage hmeasL.measurable)
      (f := fun y ↦ ENNReal.ofReal (chartVolumeDensity (I := I) p ((extChartAt I p).symm y)) *
        g ((extChartAt I p).symm y))
      (g := fun y ↦ ENNReal.ofReal (chartDensity (I := I) p ((modelToEuclidean E) y)) *
        g ((extChartAt I p).symm ((modelToEuclidean E).symm ((modelToEuclidean E) y))))
      fun y _ ↦ by simp [chartDensity], ← hchg]

private def chartInvMap (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) :
    EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → M :=
  @Set.piecewise _ _ (B : Set _)
    (fun ξ ↦ (extChartAt I p).symm ((modelToEuclidean E).symm ξ)) (fun _ ↦ p)
    (Classical.decPred _)

omit [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma chartInvMap_of_mem {p : M}
    {B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))}
    {ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hξ : ξ ∈ (B : Set _)) :
    chartInvMap (I := I) p B ξ = (extChartAt I p).symm ((modelToEuclidean E).symm ξ) := by
  classical
  exact piecewise_eq_of_mem _ _ _ hξ

omit [IsManifold I 1 M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private lemma measurable_chartInvMap (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target) :
    Measurable (chartInvMap (I := I) p B) := by
  classical
  have hcont : ContinuousOn (fun ξ ↦ (extChartAt I p).symm ((modelToEuclidean E).symm ξ))
      (B : Set _) :=
    (continuousOn_extChartAt_symm p).comp (modelToEuclidean E).symm.continuous.continuousOn
      hB_target
  exact hcont.measurable_piecewise continuousOn_const B.isOpen.measurableSet

private lemma map_restrict_chartInvMap_le (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    {K : Set M} (hK_meas : MeasurableSet K) (hBK : ∀ ξ ∈ (B : Set _),
      (extChartAt I p).symm ((modelToEuclidean E).symm ξ) ∈ K)
    {m : ℝ} (hm : 0 < m)
    (hρ : ∀ ξ ∈ (B : Set _), m ≤ chartDensity (I := I) p ξ) :
    ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict (B : Set _)).map
        (chartInvMap (I := I) p B) ≤
      ENNReal.ofReal m⁻¹ • (riemannianVolume I M).restrict K := by
  classical
  refine Measure.le_iff.2 fun s hs ↦ ?_
  have hf := measurable_chartInvMap (I := I) p B hB_target
  rw [Measure.map_apply hf hs, smul_apply, smul_eq_mul,
    ← lintegral_indicator_one (hf hs)]
  have h1 : ∫⁻ ξ in (B : Set _), (chartInvMap (I := I) p B ⁻¹' s).indicator 1 ξ ∂volume ≤
      ENNReal.ofReal m⁻¹ * ∫⁻ ξ in (B : Set _), ENNReal.ofReal (chartDensity (I := I) p ξ) *
        (s ∩ K).indicator 1 ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)) ∂volume := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' B.isOpen.measurableSet fun ξ hξ ↦ ?_
    rw [indicator_apply, indicator_apply, mem_preimage, chartInvMap_of_mem hξ]
    by_cases hxs : (extChartAt I p).symm ((modelToEuclidean E).symm ξ) ∈ s
    · simp only [hxs, mem_inter_iff, hBK ξ hξ, and_self, ↓reduceIte, Pi.one_apply, mul_one]
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hm.le), ENNReal.one_le_ofReal]
      exact (inv_mul_cancel₀ hm.ne').symm.trans_le
        (mul_le_mul_of_nonneg_left (hρ ξ hξ) (inv_nonneg.2 hm.le))
    · rw [ite_eq_right (fun h ↦ hxs h), ite_eq_right (fun h ↦ hxs h.1), mul_zero, mul_zero]
  refine h1.trans ?_
  rw [← setLIntegral_chartOpen_eq (I := I) p B hB_target]
  gcongr
  calc ∫⁻ x in chartOpen (I := I) p B, (s ∩ K).indicator 1 x ∂riemannianVolume I M
      ≤ ∫⁻ x, (s ∩ K).indicator 1 x ∂riemannianVolume I M := setLIntegral_le_lintegral _ _
    _ = ((riemannianVolume I M).restrict K) s := by
        rw [lintegral_indicator_one (hs.inter hK_meas), Measure.restrict_apply' hK_meas]

end MeasureTransfer

section DirichletBridge

variable [I.Boundaryless] [T2Space M] [IsManifold I ∞ M]
  [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

private lemma energyIntegrand_zero_apply {d : ℕ} {B : Opens (EuclideanSpace ℝ (Fin d))}
    (A : Matrix (Fin d) (Fin d) ℝ) (u v : W1p volume B 2) (ξ : EuclideanSpace ℝ (Fin d)) :
    energyIntegrand A 0 0 (jetField u ξ) (jetField v ξ) =
      (W1p.gradient v ξ).ofLp ⬝ᵥ (A *ᵥ (W1p.gradient u ξ).ofLp) := by
  rw [energyIntegrand_apply, jetField_apply u ξ, jetField_apply v ξ,
    matrixBilinearForm_apply, driftForm_apply, massForm_apply]
  simp only [inner_zero_left, zero_mul, add_zero]

omit [T2Space M] in
private lemma chart_dirichletForm_integrand_eq {V : M → ℝ} [IsAdmissiblePotential I M V]
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (TB : WeightedSobolevH1 I M V →L[ℝ] W1p volume B 2)
    (u0 Φ : SmoothCompactFun I M) (φ : 𝓓(B, ℝ)) {ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
    (ht : (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (hΦ : ∇ (chartPullbackFn (I := I) p (Φ : M → ℝ)) ξ =
      ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ)
    (hgu : W1p.gradient (TB (ofSmoothCompact (V := V) u0)) ξ =
      ∇ (chartPullbackFn (I := I) p (u0 : M → ℝ)) ξ)
    (hgφ : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) ξ =
      ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ) :
    chartDensity (I := I) p ξ *
        chartPullbackFn (I := I) p (fun x ↦ ⟪mgradient I (u0 : M → ℝ) x,
          mgradient I (Φ : M → ℝ) x⟫_ℝ) ξ =
      energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0
        (jetField (TB (ofSmoothCompact (V := V) u0)) ξ)
        (jetField (W1p.ofTestFunctionₗ volume B 2 φ) ξ) := by
  have hinner := inner_mgradient_inChart (I := I) p ((extChartAt I p).map_target ht) u0 Φ
  dsimp only at hinner
  rw [(extChartAt I p).right_inv ht, (modelToEuclidean E).apply_symm_apply] at hinner
  have hlhs : chartPullbackFn (I := I) p (fun x ↦ ⟪mgradient I (u0 : M → ℝ) x,
      mgradient I (Φ : M → ℝ) x⟫_ℝ) ξ =
      ⟪mgradient I (u0 : M → ℝ) ((extChartAt I p).symm ((modelToEuclidean E).symm ξ)),
        mgradient I (Φ : M → ℝ) ((extChartAt I p).symm ((modelToEuclidean E).symm ξ))⟫_ℝ := rfl
  have hrhs := energyIntegrand_zero_apply (chartDivCoeff (I := I) p ξ)
    (TB (ofSmoothCompact (V := V) u0)) (W1p.ofTestFunctionₗ volume B 2 φ) ξ
  rw [hlhs, hinner, hΦ, hrhs, hgu, hgφ, chartDivCoeff,
    Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

omit [T2Space M] in
private lemma chart_dirichletForm_eq {V : M → ℝ} [IsAdmissiblePotential I M V]
    (w : WeightedSobolevH1 I M V) (p : M)
    (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : WeightedSobolevH1 I M V →L[ℝ] W1p volume B 2)
    (hTB_grad : ∀ u0 : SmoothCompactFun I M,
      W1p.gradient (TB (ofSmoothCompact (V := V) u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (chartPullbackFn (I := I) p (u0 : M → ℝ)))
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0)
      ⊤ (volume.restrict (B : Set _)))
    (φ : 𝓓(B, ℝ)) (Φ : SmoothCompactFun I M)
    (hΦ_supp_U : tsupport (Φ : M → ℝ) ⊆ chartOpen (I := I) p B)
    (hΦ_on_B : ∀ ξ ∈ (B : Set _), chartPullbackFn (I := I) p (Φ : M → ℝ) ξ = φ ξ) :
    dirichletForm w (ofSmoothCompact (V := V) Φ) =
      energyFormH1 (chartDivCoeff (I := I) p) 0 0 (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
  have hclosed : IsClosed {w' : WeightedSobolevH1 I M V |
      dirichletForm w' (ofSmoothCompact (V := V) Φ) =
        energyFormH1L ha_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)} :=
    isClosed_eq ((dirichletForm.flip (ofSmoothCompact (V := V) Φ)).continuous)
      (((energyFormH1L ha_memLp).flip (W1p.ofTestFunctionₗ volume B 2 φ)).comp TB).continuous
  have hmain : dirichletForm w (ofSmoothCompact (V := V) Φ) =
      energyFormH1L ha_memLp (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) := by
    refine induction_on
      (p := fun w' ↦ dirichletForm w' (ofSmoothCompact (V := V) Φ) =
        energyFormH1L ha_memLp (TB w') (W1p.ofTestFunctionₗ volume B 2 φ)) w hclosed fun u0 ↦ ?_
    simp only [energyFormH1L_apply, dirichletForm_ofSmoothCompact]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B)
      fun x hx ↦ by
        rw [mgradient_eq_zero_iff.2 ((notMem_tsupport_iff_eventuallyEq.1
          fun h ↦ hx (hΦ_supp_U h)).mvfderiv_eq.trans mvfderiv_zero), inner_zero_right],
      setIntegral_chartOpen_eq (I := I) p B hB_target, energyFormH1_def]
    have hφ_grad : W1p.gradient (W1p.ofTestFunctionₗ volume B 2 φ) =ᵐ[volume.restrict (B : Set _)]
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) :=
      W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := B) (p := 2) φ ▸
        gradientTestFunctionLp_apply_ae (mu := volume) (Omega := B) 2 φ
    have hgrad_Φ : ∀ ξ ∈ (B : Set _), ∇ (chartPullbackFn (I := I) p (Φ : M → ℝ)) ξ =
        ∇ (φ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ) ξ := fun ξ hξ ↦ by
      have hev : chartPullbackFn (I := I) p (Φ : M → ℝ) =ᶠ[𝓝 ξ]
          (φ : EuclideanSpace ℝ _ → ℝ) :=
        Filter.eventually_of_mem (B.isOpen.mem_nhds hξ) fun ξ' hξ' ↦ hΦ_on_B ξ' hξ'
      rw [gradient, gradient, hev.fderiv_eq]
    exact integral_congr_ae ((hTB_grad u0).mp <| hφ_grad.mp <|
      (ae_restrict_mem B.isOpen.measurableSet).mono fun ξ hξB hgφ hgu ↦
        chart_dirichletForm_integrand_eq p B TB u0 Φ φ (hB_target ξ hξB) (hgrad_Φ ξ hξB) hgu hgφ)
  rw [energyFormH1L_apply] at hmain; exact hmain

end DirichletBridge

section LocalZeroSetVanishing

private lemma continuous_mul_testFun_of_continuousOn {d : ℕ}
    {V₀ : Opens (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hg : ContinuousOn g V₀) (φ : 𝓓(V₀, ℝ)) : Continuous (fun ξ ↦ g ξ * φ ξ) := by
  rw [continuous_iff_continuousAt]; intro ξ
  by_cases hξV : ξ ∈ (V₀ : Set _)
  · exact (hg.continuousAt (V₀.isOpen.mem_nhds hξV)).mul φ.continuous.continuousAt
  · exact (continuousAt_const (y := (0 : ℝ))).congr <| Filter.Eventually.mono
      ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hξV (φ.tsupport_subset h))
      fun ξ' hξ' ↦ by simp [image_eq_zero_of_notMem_tsupport hξ']

private lemma chart_ibp_term_eq {d : ℕ} {V₀ : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_cd_V₀ : ∀ j i : Fin d, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ j i) V₀)
    (d_i : Fin d → W1p volume V₀ 2) (φ : 𝓓(V₀, ℝ)) (i j : Fin d) :
    let eb := EuclideanSpace.basisFun (Fin d) ℝ
    ∫ ξ in V₀, a ξ j i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) *
        W1p.value (d_i i) ξ =
      ∫ ξ in V₀, (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ) * φ ξ := by
  intro eb
  let ψ : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦ a ξ j i * φ ξ
  have hψ_supp : tsupport ψ ⊆ V₀ := tsupport_mul_subset_right.trans φ.tsupport_subset
  have hψ_comp : HasCompactSupport ψ := φ.hasCompactSupport.mul_left
  have hψ_cd : ContDiff ℝ 1 ψ := contDiff_iff_contDiffAt.2 fun ξ ↦ by
    by_cases hξV : ξ ∈ (V₀ : Set _)
    · exact ((ha_cd_V₀ j i).contDiffAt (V₀.isOpen.mem_nhds hξV) |>.of_le (by simp)).mul
        (φ.contDiff.contDiffAt.of_le (by simp))
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq <| Filter.Eventually.mono
        ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hξV (φ.tsupport_subset h))
        fun ξ' hξ' ↦ by simp [ψ, image_eq_zero_of_notMem_tsupport hξ']
  obtain ⟨_, hψ_lip⟩ := hψ_cd.lipschitzWith_of_hasCompactSupport hψ_comp one_ne_zero
  have hibp := W1p.setIntegral_lineDeriv_mul_value_eq_neg (mu := volume) (Omega := V₀)
    (by norm_num : (2 : ENNReal) ≠ ⊤) (d_i i) hψ_lip hψ_comp hψ_supp (eb j)
  have hintA := W1p.integrable_lineDeriv_mul_value (d_i i) hψ_lip hψ_comp (eb j)
  have hderiv_cont : Continuous (fun ξ ↦ fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * φ ξ) :=
    continuous_mul_testFun_of_continuousOn
      ((((ha_cd_V₀ j i).of_le (by simp)).continuousOn_fderiv_of_isOpen V₀.isOpen
        le_rfl).clm_apply (continuousOn_const (c := eb j))) φ
  have hintC : Integrable (fun ξ ↦ fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * φ ξ *
      W1p.value (d_i i) ξ) (volume.restrict (V₀ : Set _)) :=
    (((hderiv_cont.memLp_of_hasCompactSupport (p := (2 : ENNReal))
      φ.hasCompactSupport.mul_left).restrict _).integrable_mul
      (Lp.memLp (W1p.value (d_i i)))).congr (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hneg_int : Integrable (fun ξ ↦ -(ψ ξ * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ))
      (volume.restrict (V₀ : Set _)) :=
    (W1p.integrable_mul_inner_gradient (d_i i) hψ_cd.continuous hψ_comp (eb j)).neg
  have hae_eq : (fun ξ ↦ a ξ j i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) *
        W1p.value (d_i i) ξ) =ᵐ[volume.restrict (V₀ : Set _)]
      fun ξ ↦ lineDeriv ℝ ψ ξ (eb j) * W1p.value (d_i i) ξ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * φ ξ * W1p.value (d_i i) ξ := by
    filter_upwards [ae_restrict_mem V₀.isOpen.measurableSet] with ξ hξ
    have hda := ((ha_cd_V₀ j i).differentiableOn (by simp) ξ hξ).differentiableAt
      (V₀.isOpen.mem_nhds hξ)
    have hdφ := φ.contDiff.differentiable (by simp) ξ
    have hmul : ψ = (fun ξ' ↦ a ξ' j i) * (φ : EuclideanSpace ℝ (Fin d) → ℝ) := rfl
    rw [hmul, (hda.mul hdφ).lineDeriv_eq_fderiv, fderiv_mul hda hdφ, hdφ.lineDeriv_eq_fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]; ring
  rw [integral_congr_ae hae_eq, integral_sub hintA hintC, hibp, ← integral_neg,
    ← integral_sub hneg_int hintC]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by dsimp only [ψ]; ring)

private lemma chart_ibp_residual_integral_eq_zero {d : ℕ}
    {V₀ : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_cd_V₀ : ∀ j i : Fin d, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ j i) V₀)
    {c f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_V₀ : MemLp c ⊤ (volume.restrict (V₀ : Set _)))
    (hf_V₀ : MemLp f 2 (volume.restrict (V₀ : Set _)))
    (u_V₀ : W1p volume V₀ 2) (d_i : Fin d → W1p volume V₀ 2)
    (hd_val : ∀ i : Fin d,
      (W1p.value (d_i i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (V₀ : Set _)]
        fun ξ ↦ ⟪W1p.gradient u_V₀ ξ, EuclideanSpace.basisFun (Fin d) ℝ i⟫_ℝ)
    (hu_V₀ : ∀ φ : 𝓓(V₀, ℝ),
      energyFormH1 a 0 c u_V₀ (W1p.ofTestFunctionₗ volume V₀ 2 φ) = ∫ ξ in V₀, f ξ * φ ξ)
    (φ : 𝓓(V₀, ℝ)) :
    let eb := EuclideanSpace.basisFun (Fin d) ℝ
    ∫ ξ, φ ξ • ((∑ i : Fin d, ∑ j : Fin d,
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) +
      c ξ * W1p.value u_V₀ ξ - f ξ) = 0 := by
  intro eb
  have hV₀_eq := hu_V₀ φ
  have hφ_grad : W1p.gradient (W1p.ofTestFunctionₗ volume V₀ 2 φ) =ᵐ[volume.restrict (V₀ : Set _)]
      ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    W1p.gradient_ofTestFunctionₗ (mu := volume) (Omega := V₀) (p := 2) φ ▸
      gradientTestFunctionLp_apply_ae (mu := volume) (Omega := V₀) 2 φ
  have hφ_val : W1p.value (W1p.ofTestFunctionₗ volume V₀ 2 φ) =ᵐ[volume.restrict (V₀ : Set _)]
      (φ : EuclideanSpace ℝ (Fin d) → ℝ) :=
    W1p.value_ofTestFunctionₗ_ae (p := 2) φ
  have hint_lhs (i j : Fin d) : Integrable (fun ξ ↦
      a ξ j i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) *
        W1p.value (d_i i) ξ) (volume.restrict (V₀ : Set _)) := by
    have hld : Continuous (fun ξ ↦ lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j)) :=
      ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun ξ ↦
        (φ.contDiff.differentiable (by simp) ξ).lineDeriv_eq_fderiv.symm
    have hcont : Continuous (fun ξ ↦
        a ξ j i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j)) := by
      rw [continuous_iff_continuousAt]; intro ξ
      by_cases hξV : ξ ∈ (V₀ : Set _)
      · exact ((ha_cd_V₀ j i).continuousOn.continuousAt (V₀.isOpen.mem_nhds hξV)).mul
          hld.continuousAt
      · exact (continuousAt_const (y := (0 : ℝ))).congr <| Filter.Eventually.mono
          ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hξV (φ.tsupport_subset h))
          fun ξ' hξ' ↦ by simp [lineDeriv_of_notMem_tsupport hξ']
    have hcomp : HasCompactSupport (fun ξ ↦
        a ξ j i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j)) :=
      φ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun ξ hξ ↦ by
          by_contra hnot; exact hξ (by simp [lineDeriv_of_notMem_tsupport hnot]))
          (isClosed_tsupport _))
    exact ((hcont.memLp_of_hasCompactSupport (p := (2 : ENNReal)) hcomp).restrict _).integrable_mul
      (Lp.memLp (W1p.value (d_i i)))
  have hint_rhs (i j : Fin d) : Integrable (fun ξ ↦
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ) * φ ξ)
      (volume.restrict (V₀ : Set _)) := by
    have h1 := W1p.integrable_mul_inner_gradient (d_i i)
      (continuous_mul_testFun_of_continuousOn (ha_cd_V₀ j i).continuousOn.neg φ)
      φ.hasCompactSupport.mul_left (eb j)
    have hderiv_cont := continuous_mul_testFun_of_continuousOn
      ((((ha_cd_V₀ j i).of_le (by simp)).continuousOn_fderiv_of_isOpen V₀.isOpen
        le_rfl).clm_apply (continuousOn_const (c := eb j))) φ
    have h2 := ((hderiv_cont.memLp_of_hasCompactSupport (p := (2 : ENNReal))
      φ.hasCompactSupport.mul_left).restrict _).integrable_mul (Lp.memLp (W1p.value (d_i i)))
    exact (h1.sub h2).congr (Filter.Eventually.of_forall fun ξ ↦ by
      simp only [Pi.sub_apply, Pi.mul_apply, Pi.neg_apply]; ring)
  have hgrad_sum :
      ∫ ξ in V₀,
          (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ).ofLp ⬝ᵥ
            (a ξ).mulVec (W1p.gradient u_V₀ ξ).ofLp =
        ∫ ξ in V₀, (∑ i : Fin d, ∑ j : Fin d,
          (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
            fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) * φ ξ := by
    have hae_dot : (fun ξ ↦ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ).ofLp ⬝ᵥ
          (a ξ).mulVec (W1p.gradient u_V₀ ξ).ofLp) =ᵐ[volume.restrict (V₀ : Set _)]
        fun ξ ↦ ∑ i : Fin d, ∑ j : Fin d,
          a ξ j i * lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) *
            W1p.value (d_i i) ξ := by
      have hd_all : ∀ᵐ ξ ∂volume.restrict (V₀ : Set _), ∀ i : Fin d,
          W1p.value (d_i i) ξ = ⟪W1p.gradient u_V₀ ξ, eb i⟫_ℝ := ae_all_iff.2 hd_val
      filter_upwards [hd_all] with ξ hξ
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      have hgi : ⟪W1p.gradient u_V₀ ξ, eb i⟫_ℝ = W1p.gradient u_V₀ ξ i := by
        rw [real_inner_comm]
        exact EuclideanSpace.basisFun_inner (Fin d) ℝ (W1p.gradient u_V₀ ξ) i
      have hfj : lineDeriv ℝ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ (eb j) =
          ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ j := by
        have h1 : ⟪eb j, ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ⟫_ℝ =
            ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ j :=
          EuclideanSpace.basisFun_inner (Fin d) ℝ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ) j
        rw [← h1, gradient, real_inner_comm, InnerProductSpace.toDual_symm_apply,
          (φ.contDiff.differentiable (by simp) ξ).lineDeriv_eq_fderiv]
      rw [hξ i, hgi, hfj]; ring
    rw [integral_congr_ae hae_dot, integral_finsetSum _ fun i _ ↦
        integrable_finsetSum _ fun j _ ↦ hint_lhs i j]
    refine (Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_lhs i j).trans
      (Finset.sum_congr rfl fun j _ ↦ chart_ibp_term_eq ha_cd_V₀ d_i φ i j)).trans ?_
    rw [Finset.sum_congr rfl fun i _ ↦ (integral_finsetSum _ fun j _ ↦ hint_rhs i j).symm,
      ← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_rhs i j]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp_rw [← Finset.sum_mul]
  have hm_int : Integrable (fun ξ ↦ c ξ * W1p.value u_V₀ ξ * φ ξ)
      (volume.restrict (V₀ : Set _)) := by
    have hφ2 : MemLp (φ : EuclideanSpace ℝ (Fin d) → ℝ) 2 (volume.restrict (V₀ : Set _)) :=
      (φ.contDiff.continuous.memLp_of_hasCompactSupport (p := (2 : ENNReal))
        φ.hasCompactSupport).restrict _
    have hc_u : MemLp (fun ξ ↦ c ξ * W1p.value u_V₀ ξ) 2 (volume.restrict (V₀ : Set _)) :=
      hc_V₀.fun_mul (Lp.memLp (W1p.value u_V₀))
    exact hc_u.integrable_mul hφ2
  have hf_int : Integrable (fun ξ ↦ f ξ * φ ξ) (volume.restrict (V₀ : Set _)) :=
    hf_V₀.integrable_mul
      ((φ.contDiff.continuous.memLp_of_hasCompactSupport (p := (2 : ENNReal))
        φ.hasCompactSupport).restrict _)
  have henergy :
      energyFormH1 a 0 c u_V₀ (W1p.ofTestFunctionₗ volume V₀ 2 φ) =
        ∫ ξ in V₀, ((∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ).ofLp ⬝ᵥ
            (a ξ).mulVec (W1p.gradient u_V₀ ξ).ofLp +
          c ξ * W1p.value u_V₀ ξ * φ ξ) := by
    rw [energyFormH1_def]
    refine integral_congr_ae ?_
    filter_upwards [hφ_grad, hφ_val] with ξ hg hv
    simp only [energyIntegrand_apply, jetField_apply, matrixBilinearForm_apply,
      driftForm_apply, massForm_apply, Pi.zero_apply, inner_zero_left, zero_mul, add_zero, hg, hv]
  have hint1 : Integrable (fun ξ ↦ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ).ofLp ⬝ᵥ
      (a ξ).mulVec (W1p.gradient u_V₀ ξ).ofLp) (volume.restrict (V₀ : Set _)) := by
    rw [show (fun ξ ↦ (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ).ofLp ⬝ᵥ
        (a ξ).mulVec (W1p.gradient u_V₀ ξ).ofLp) =
        fun ξ ↦ ∑ j : Fin d, ∑ i : Fin d,
          a ξ j i * (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ j) * W1p.gradient u_V₀ ξ i from
      funext fun ξ ↦ by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring]
    refine integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun i _ ↦ ?_
    have hcont : Continuous (fun ξ ↦ a ξ j i * (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ j)) := by
      have hgn : Continuous (fun ξ ↦ ∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ j) :=
        ((φ.contDiff.continuous_fderiv (by simp)).clm_apply continuous_const).congr fun ξ ↦ by
          rw [← EuclideanSpace.basisFun_inner (Fin d) ℝ
              (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ) j,
            real_inner_comm, gradient, InnerProductSpace.toDual_symm_apply]
      rw [continuous_iff_continuousAt]; intro ξ
      by_cases hξV : ξ ∈ (V₀ : Set _)
      · exact ((ha_cd_V₀ j i).continuousOn.continuousAt (V₀.isOpen.mem_nhds hξV)).mul
          hgn.continuousAt
      · exact (continuousAt_const (y := (0 : ℝ))).congr <| Filter.Eventually.mono
          ((isClosed_tsupport _).isOpen_compl.mem_nhds fun h ↦ hξV (φ.tsupport_subset h))
          fun ξ' hξ' ↦ by
            have hev : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 ξ'] 0 :=
              notMem_tsupport_iff_eventuallyEq.1 hξ'
            simp [gradient, hev.fderiv_eq]
    have hcomp : HasCompactSupport (fun ξ ↦ a ξ j i *
        (∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) ξ j)) :=
      φ.hasCompactSupport.isCompact.of_isClosed_subset (isClosed_tsupport _)
        (closure_minimal (fun ξ hξ ↦ by
          by_contra hnot
          have hev : (φ : EuclideanSpace ℝ (Fin d) → ℝ) =ᶠ[𝓝 ξ] 0 :=
            notMem_tsupport_iff_eventuallyEq.1 hnot
          exact hξ (by simp [gradient, hev.fderiv_eq])) (isClosed_tsupport _))
    have hg_lp : MemLp (fun ξ ↦ W1p.gradient u_V₀ ξ i) 2 (volume.restrict (V₀ : Set _)) := by
      have hinner : MemLp (fun ξ ↦ innerSL ℝ (eb i) (W1p.gradient u_V₀ ξ)) 2
          (volume.restrict (V₀ : Set _)) :=
        (innerSL ℝ (eb i)).comp_memLp (W1p.gradient u_V₀)
      have hae : (fun ξ ↦ W1p.gradient u_V₀ ξ i) =ᵐ[volume.restrict (V₀ : Set _)]
          fun ξ ↦ innerSL ℝ (eb i) (W1p.gradient u_V₀ ξ) :=
        Filter.Eventually.of_forall fun ξ ↦ by
          simp only [innerSL_apply_apply]
          exact (EuclideanSpace.basisFun_inner (Fin d) ℝ (W1p.gradient u_V₀ ξ) i).symm
      rw [MemLp, eLpNorm_congr_ae hae]; exact hinner
    exact ((hcont.memLp_of_hasCompactSupport (p := (2 : ENNReal)) hcomp).restrict _).integrable_mul
      hg_lp
  rw [henergy, integral_add hint1 hm_int, hgrad_sum] at hV₀_eq
  have hsum_int : Integrable (fun ξ ↦ (∑ i : Fin d, ∑ j : Fin d,
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) * φ ξ)
      (volume.restrict (V₀ : Set _)) := by
    have : (fun ξ ↦ (∑ i : Fin d, ∑ j : Fin d,
        (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
          fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) * φ ξ) =
        fun ξ ↦ ∑ i : Fin d, ∑ j : Fin d,
          (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
            fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ) * φ ξ := by
      ext ξ; simp_rw [Finset.sum_mul]
    rw [this]
    exact integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_rhs i j
  have hsum_add : Integrable (fun ξ ↦ (∑ i : Fin d, ∑ j : Fin d,
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) * φ ξ +
      c ξ * W1p.value u_V₀ ξ * φ ξ) (volume.restrict (V₀ : Set _)) := hsum_int.add hm_int
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := (V₀ : Set _)) fun ξ hξ ↦ by
      rw [image_eq_zero_of_notMem_tsupport fun h ↦ hξ (φ.tsupport_subset h), zero_smul]]
  have hR_eq : (fun ξ ↦ φ ξ • ((∑ i : Fin d, ∑ j : Fin d,
        (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
          fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) +
        c ξ * W1p.value u_V₀ ξ - f ξ)) = fun ξ ↦
      ((∑ i : Fin d, ∑ j : Fin d,
        (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
          fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) * φ ξ +
        c ξ * W1p.value u_V₀ ξ * φ ξ) - f ξ * φ ξ := by
    ext ξ; dsimp only [smul_eq_mul]; ring
  rw [hR_eq, integral_sub hsum_add hf_int, integral_add hsum_int hm_int, hV₀_eq, sub_self]

private lemma chart_ibp_residual_locallyIntegrableOn {d : ℕ}
    {V₀ : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_cd_V₀ : ∀ j i : Fin d, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ j i) V₀)
    {c f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc_V₀ : MemLp c ⊤ (volume.restrict (V₀ : Set _)))
    (hf_V₀ : MemLp f 2 (volume.restrict (V₀ : Set _)))
    (u_V₀ : W1p volume V₀ 2) (d_i : Fin d → W1p volume V₀ 2) :
    let eb := EuclideanSpace.basisFun (Fin d) ℝ
    LocallyIntegrableOn (fun ξ ↦ (∑ i : Fin d, ∑ j : Fin d,
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) +
      c ξ * W1p.value u_V₀ ξ - f ξ) V₀ volume := by
  intro eb x hx
  obtain ⟨ε, hε, hcl⟩ := nhds_basis_closedBall.mem_iff.1 (V₀.isOpen.mem_nhds hx)
  have hK_cpt : IsCompact (closedBall x ε) := isCompact_closedBall x ε
  have : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (closedBall x ε)) := isFiniteMeasure_restrict.2 hK_cpt.measure_lt_top.ne
  have hμK : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (closedBall x ε) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (V₀ : Set _) :=
    Measure.restrict_mono hcl le_rfl
  have hmem_top {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : ContinuousOn g V₀) :
      MemLp g ⊤ (volume.restrict (closedBall x ε)) := by
    obtain ⟨C, hC⟩ := hK_cpt.exists_bound_of_continuousOn (hg.mono hcl)
    exact MemLp.of_bound ((hg.mono hcl).aestronglyMeasurable measurableSet_closedBall) C
      (ae_restrict_of_forall_mem measurableSet_closedBall hC)
  have hint_ij (i j : Fin d) : Integrable (fun ξ ↦
      -(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)
      (volume.restrict (closedBall x ε)) := by
    have ha_top := hmem_top (ha_cd_V₀ j i).continuousOn.neg
    have hda_top := hmem_top ((((ha_cd_V₀ j i).of_le (by simp)).continuousOn_fderiv_of_isOpen
      V₀.isOpen le_rfl).clm_apply (continuousOn_const (c := eb j)))
    have hg_lp : MemLp (fun ξ ↦ ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ) 2
        (volume.restrict (closedBall x ε)) := by
      have hinner := ((innerSL ℝ (eb j)).comp_memLp (W1p.gradient (d_i i))).mono_measure hμK
      have hae : (fun ξ ↦ ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ) =ᵐ[volume.restrict (closedBall x ε)]
          fun ξ ↦ innerSL ℝ (eb j) (W1p.gradient (d_i i) ξ) :=
        Filter.Eventually.of_forall fun ξ ↦ by
          simp only [innerSL_apply_apply]; exact real_inner_comm _ _
      rw [MemLp, eLpNorm_congr_ae hae]; exact hinner
    have hv_lp : MemLp (W1p.value (d_i i) : EuclideanSpace ℝ (Fin d) → ℝ) 2
        (volume.restrict (closedBall x ε)) := (Lp.memLp (W1p.value (d_i i))).mono_measure hμK
    exact ((ha_top.fun_mul hg_lp).integrable one_le_two).sub
      ((hda_top.fun_mul hv_lp).integrable one_le_two)
  have hsum_int : Integrable (fun ξ ↦ ∑ i : Fin d, ∑ j : Fin d,
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ))
      (volume.restrict (closedBall x ε)) :=
    integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j
  have hcu_int : Integrable (fun ξ ↦ c ξ * W1p.value u_V₀ ξ) (volume.restrict (closedBall x ε)) :=
    ((hc_V₀.mono_measure hμK).fun_mul ((Lp.memLp (W1p.value u_V₀)).mono_measure hμK)).integrable
      one_le_two
  have hf_int : Integrable f (volume.restrict (closedBall x ε)) :=
    (hf_V₀.mono_measure hμK).integrable one_le_two
  exact ⟨closedBall x ε, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds x hε),
    (hsum_int.add hcu_int).sub hf_int⟩

private lemma double_stampacchia_ibp_zero_ae {d : ℕ}
    {B V₀ : Opens (EuclideanSpace ℝ (Fin d))}
    (hV₀B : V₀ ≤ B)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_cd : ∀ i j, ContDiffOn ℝ ∞ (fun ξ ↦ a ξ i j) B)
    {c f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : MemLp c ⊤ (volume.restrict (B : Set _)))
    (hf : MemLp f 2 (volume.restrict (B : Set _)))
    (u_B : W1p volume B 2)
    (U : Wkp volume V₀ 2 2)
    (hU_lo : Wkp.lowerOrder 1 U = W1p.restrictL hV₀B u_B)
    (hu : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 a 0 c u_B (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ ξ in B, f ξ * φ ξ) :
    ∀ᵐ ξ ∂volume.restrict (V₀ : Set _), W1p.value (W1p.restrictL hV₀B u_B) ξ = 0 → f ξ = 0 := by
  let eb := EuclideanSpace.basisFun (Fin d) ℝ
  let u_V₀ : W1p volume V₀ 2 := W1p.restrictL hV₀B u_B
  have hu_V₀ : ∀ φ : 𝓓(V₀, ℝ),
      energyFormH1 a 0 c u_V₀ (W1p.ofTestFunctionₗ volume V₀ 2 φ) = ∫ ξ in V₀, f ξ * φ ξ :=
    fun φ ↦ EllipticPDE.energyFormH1_restrictL_ofTestFunctionₗ_eq_setIntegral hV₀B hu φ
  have hval_U : Wkp.value 2 U = W1p.value u_V₀ := by
    rw [Wkp.value_succ, Wkp.value_one, hU_lo]
  choose d_i hd_line _ using fun i : Fin d ↦
    Wkp.exists_hasWeakLineDerivOn_value_and_inner_gradient_ae_eq U (eb i)
  have hd_val (i : Fin d) :
      (W1p.value (d_i i) : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume.restrict (V₀ : Set _)]
        fun ξ ↦ ⟪W1p.gradient u_V₀ ξ, eb i⟫_ℝ := by
    have hw1 : HasWeakLineDerivOn volume V₀ (Wkp.value 2 U)
        (fun ξ ↦ ⟪W1p.gradient u_V₀ ξ, eb i⟫_ℝ) (eb i) := by
      have hfd := Wkp.hasWeakFDerivOn_value (Wkp.lowerOrder 1 U)
      rw [Wkp.value_one, Wkp.iteratedGradient_zero, hU_lo] at hfd
      exact (hfd.hasWeakLineDerivOn (eb i)).congr_ae (by rw [hval_U])
    exact (hd_line i).ae_eq hw1
  have hstamp1 : ∀ᵐ ξ ∂volume.restrict (V₀ : Set _),
      W1p.value u_V₀ ξ = 0 → W1p.gradient u_V₀ ξ = 0 :=
    W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top u_V₀ 0
  have hstamp2 (i : Fin d) : ∀ᵐ ξ ∂volume.restrict (V₀ : Set _),
      W1p.value (d_i i) ξ = 0 → W1p.gradient (d_i i) ξ = 0 :=
    W1p.gradient_ae_eq_zero_on_level_set ENNReal.ofNat_ne_top (d_i i) 0
  have ha_cd_V₀ (j i : Fin d) : ContDiffOn ℝ ∞ (fun ξ ↦ a ξ j i) V₀ := (ha_cd j i).mono hV₀B
  have hμV₀ : (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (V₀ : Set _) ≤
      (volume : Measure (EuclideanSpace ℝ (Fin d))).restrict (B : Set _) :=
    Measure.restrict_mono (SetLike.coe_subset_coe.2 hV₀B) le_rfl
  have hc_V₀ : MemLp c ⊤ (volume.restrict (V₀ : Set _)) := hc.mono_measure hμV₀
  have hf_V₀ : MemLp f 2 (volume.restrict (V₀ : Set _)) := hf.mono_measure hμV₀
  let R : EuclideanSpace ℝ (Fin d) → ℝ := fun ξ ↦
    (∑ i : Fin d, ∑ j : Fin d,
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ)) +
      c ξ * W1p.value u_V₀ ξ - f ξ
  have hR_int (φ : 𝓓(V₀, ℝ)) : ∫ ξ, φ ξ • R ξ = 0 :=
    chart_ibp_residual_integral_eq_zero ha_cd_V₀ hc_V₀ hf_V₀ u_V₀ d_i hd_val hu_V₀ φ
  have hR_loc : LocallyIntegrableOn R V₀ volume :=
    chart_ibp_residual_locallyIntegrableOn ha_cd_V₀ hc_V₀ hf_V₀ u_V₀ d_i
  have hR_zero : ∀ᵐ ξ ∂volume.restrict (V₀ : Set _), R ξ = 0 :=
    (ae_restrict_iff' V₀.isOpen.measurableSet).2
      (V₀.isOpen.ae_eq_zero_of_integral_contDiff_smul_eq_zero hR_loc fun g hg_cd hg_supp hg_V₀ ↦
        hR_int ⟨g, hg_cd, hg_supp, hg_V₀⟩)
  filter_upwards [hR_zero, hstamp1, ae_all_iff.2 hd_val, ae_all_iff.2 hstamp2]
    with ξ hR0 hs1 hdv hs2 hu0
  have hgrad0 : W1p.gradient u_V₀ ξ = 0 := hs1 hu0
  have hd0 : ∀ i : Fin d, W1p.value (d_i i) ξ = 0 := fun i ↦ by
    rw [hdv i, hgrad0, inner_zero_left]
  have hdg0 : ∀ i : Fin d, W1p.gradient (d_i i) ξ = 0 := fun i ↦ hs2 i (hd0 i)
  have hsum0 : ∑ i : Fin d, ∑ j : Fin d,
      (-(a ξ j i) * ⟪W1p.gradient (d_i i) ξ, eb j⟫_ℝ -
        fderiv ℝ (fun ξ' ↦ a ξ' j i) ξ (eb j) * W1p.value (d_i i) ξ) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun j _ ↦ by
      rw [hdg0 i, hd0 i, inner_zero_left, mul_zero, mul_zero, sub_zero]
  dsimp only [R] at hR0
  rw [hsum0, hu0, mul_zero, add_zero, zero_sub, neg_eq_zero] at hR0
  exact hR0

end LocalZeroSetVanishing

end ChartLocalization

/-! ### 2. Main Theorem and Unconditional Base Cases and Sharpness Witnesses -/

section MainResults

private lemma energyFormH1_zero_drift_eq_add_mass {d : ℕ}
    {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {c : EuclideanSpace ℝ (Fin d) → ℝ} (u v : W1p volume B 2)
    (ha_int : Integrable (fun ξ ↦
      energyIntegrand (a ξ) 0 0 (jetField u ξ) (jetField v ξ)) (volume.restrict (B : Set _)))
    (hc_int : Integrable (fun ξ ↦ c ξ * W1p.value u ξ * W1p.value v ξ)
      (volume.restrict (B : Set _))) :
    energyFormH1 a 0 c u v =
      energyFormH1 a 0 0 u v + ∫ ξ in B, c ξ * W1p.value u ξ * W1p.value v ξ := by
  have heq : (fun ξ ↦ energyIntegrand (a ξ) 0 (c ξ) (jetField u ξ) (jetField v ξ)) =
      fun ξ ↦ energyIntegrand (a ξ) 0 0 (jetField u ξ) (jetField v ξ) +
        c ξ * W1p.value u ξ * W1p.value v ξ := funext fun ξ ↦ by
    rw [energyIntegrand_apply, energyIntegrand_apply, jetField_apply u ξ, jetField_apply v ξ,
      massForm_apply, massForm_apply]
    simp only [zero_mul, add_zero]
  rw [energyFormH1_def, energyFormH1_def]
  simp only [Pi.zero_apply]
  rw [heq, integral_add ha_int hc_int]

private lemma energyFormH1_add_chart_mass
    {d : ℕ} {B : Opens (EuclideanSpace ℝ (Fin d))}
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (a ξ) 0 0) ⊤ (volume.restrict (B : Set _)))
    {c_B : EuclideanSpace ℝ (Fin d) → ℝ} (hc_B : MemLp c_B ⊤ (volume.restrict (B : Set _)))
    (u : W1p volume B 2) (φ : 𝓓(B, ℝ)) :
    energyFormH1 a 0 c_B u (W1p.ofTestFunctionₗ volume B 2 φ) =
      energyFormH1 a 0 0 u (W1p.ofTestFunctionₗ volume B 2 φ) +
        ∫ ξ in B, c_B ξ * W1p.value u ξ * φ ξ := by
  have hint_a := integrable_energyIntegrand_jetField ha_memLp u (W1p.ofTestFunctionₗ volume B 2 φ)
  have hcw : MemLp (fun ξ ↦ c_B ξ * W1p.value u ξ) 2 (volume.restrict (B : Set _)) :=
    hc_B.fun_mul (Lp.memLp (W1p.value u))
  have hint_c : Integrable (fun ξ ↦ c_B ξ * W1p.value u ξ * φ ξ)
      (volume.restrict (B : Set _)) :=
    hcw.integrable_mul ((φ.contDiff.continuous.memLp_of_hasCompactSupport (p := (2 : ENNReal))
      φ.hasCompactSupport).restrict _)
  have hint_c' : Integrable (fun ξ ↦ c_B ξ * W1p.value u ξ *
      W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) ξ) (volume.restrict (B : Set _)) :=
    hint_c.congr <| (W1p.value_ofTestFunctionₗ_ae (p := 2) φ).symm.mono fun ξ hφv ↦ by
      simp only [hφv]
  have hsplit := energyFormH1_zero_drift_eq_add_mass u (W1p.ofTestFunctionₗ volume B 2 φ)
    hint_a hint_c'
  have hint_eq : ∫ ξ in B, c_B ξ * W1p.value u ξ *
      W1p.value (W1p.ofTestFunctionₗ volume B 2 φ) ξ = ∫ ξ in B, c_B ξ * W1p.value u ξ * φ ξ := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.value_ofTestFunctionₗ_ae (p := 2) φ] with ξ hφv
    simp only [hφv]
  rw [hsplit, hint_eq]

private lemma chart_weak_pde_of_weighted
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [IsAdmissiblePotential I M V]
    {w : WeightedSobolevH1 I M V} {h : Lp ℝ 2 (riemannianVolume I M)}
    (hw_eq : ∀ φ : WeightedSobolevH1 I M V, ⟪w, φ⟫_ℝ = ⟪h, toL2 φ⟫_ℝ)
    (p : M) (B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hB_target : ∀ ξ ∈ (B : Set _), (modelToEuclidean E).symm ξ ∈ (extChartAt I p).target)
    (TB : WeightedSobolevH1 I M V →L[ℝ] W1p volume B 2)
    (hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (toL2 w))
    (hTB_grad : ∀ u0 : SmoothCompactFun I M,
      W1p.gradient (TB (ofSmoothCompact (V := V) u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (chartPullbackFn (I := I) p (u0 : M → ℝ)))
    (ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0) ⊤
      (volume.restrict (B : Set _)))
    {c_B f_B : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ}
    (hc_B_eq : c_B = fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p V ξ)
    (hf_B_eq : f_B = fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p (h : M → ℝ) ξ)
    (hc_B : MemLp c_B ⊤ (volume.restrict (B : Set _)))
    (hf_B : MemLp f_B 2 (volume.restrict (B : Set _)))
    (f_Lp : Lp ℝ 2 (volume.restrict (B : Set _)))
    (hf_Lp_eq : f_Lp = hf_B.toLp f_B)
    (φ : 𝓓(B, ℝ)) :
    energyFormH1 (chartDivCoeff (I := I) p) 0 c_B (TB w) (W1p.ofTestFunctionₗ volume B 2 φ) =
      ∫ ξ in B, f_Lp ξ * φ ξ := by
  obtain ⟨Φ, hΦ_supp, hΦ_on_B⟩ :=
    exists_chart_lifted_smoothCompactFun (I := I) p B hB_target φ
  have hdir := chart_dirichletForm_eq w p B hB_target TB hTB_grad ha_memLp φ Φ
    hΦ_supp hΦ_on_B
  have hpot : potentialForm w (ofSmoothCompact (V := V) Φ) =
      ∫ ξ in B, c_B ξ * W1p.value (TB w) ξ * φ ξ := by
    rw [potentialForm_eq_integral]
    have hae1 : (fun x ↦ V x * (toL2 w x * toL2 (ofSmoothCompact (V := V) Φ) x)) =ᵐ[
        riemannianVolume I M] fun x ↦ V x * (toL2 w x * Φ x) :=
      (toL2_ofSmoothCompact_ae (V := V) Φ).mono fun x hx ↦
        congrArg (V x * ·) (congrArg (toL2 w x * ·) hx)
    rw [integral_congr_ae hae1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B)
        fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hΦ_supp hmem), mul_zero,
            mul_zero],
      setIntegral_chartOpen_eq (I := I) p B hB_target]
    refine integral_congr_ae ?_
    filter_upwards [hTB_val, ae_restrict_mem B.isOpen.measurableSet] with ξ hval hξB
    rw [hc_B_eq]; dsimp only; rw [hval, ← hΦ_on_B ξ hξB]; dsimp only [chartPullbackFn]; ring
  have hrhs : ⟪h, toL2 (ofSmoothCompact (V := V) Φ)⟫_ℝ = ∫ ξ in B, f_B ξ * φ ξ := by
    rw [L2.inner_def]
    have hae1 : (fun x ↦ inner ℝ (h x) (toL2 (ofSmoothCompact (V := V) Φ) x)) =ᵐ[
        riemannianVolume I M] fun x ↦ h x * Φ x :=
      (toL2_ofSmoothCompact_ae (V := V) Φ).mono fun x hx ↦ by
        dsimp only; rw [hx, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [integral_congr_ae hae1,
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := chartOpen (I := I) p B)
        fun x hx ↦ by
          rw [image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hΦ_supp hmem), mul_zero],
      setIntegral_chartOpen_eq (I := I) p B hB_target]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with ξ hξB
    rw [hf_B_eq]; dsimp only; rw [← hΦ_on_B ξ hξB]; dsimp only [chartPullbackFn]; ring
  have hcomb := energyFormH1_add_chart_mass ha_memLp hc_B (TB w) φ
  have hrhs_lp : ∫ ξ in B, f_B ξ * φ ξ = ∫ ξ in B, f_Lp ξ * φ ξ :=
    integral_congr_ae (hf_B.coeFn_toLp.mono fun ξ hξ ↦ by
      dsimp only; rw [hf_Lp_eq]; exact congrArg (· * φ ξ) hξ.symm)
  exact hcomb.trans <| (congrArg₂ (· + ·) hdir.symm hpot.symm).trans <|
    (inner_eq_dirichletForm_add_potentialForm w (ofSmoothCompact (V := V) Φ)).symm.trans <|
      (hw_eq (ofSmoothCompact (V := V) Φ)).trans (hrhs.trans hrhs_lp)

private lemma local_weakSchrodinger_zero_ae_on_zeroSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [IsAdmissiblePotential I M V]
    (hV_loc : ∀ K : Set M, IsCompact K →
      ∃ C : ℝ, ∀ᵐ x ∂(riemannianVolume I M).restrict K, |V x| ≤ C)
    {w : WeightedSobolevH1 I M V} {h : Lp ℝ 2 (riemannianVolume I M)}
    (hw_eq : ∀ φ : WeightedSobolevH1 I M V, ⟪w, φ⟫_ℝ = ⟪h, toL2 φ⟫_ℝ)
    (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ᵐ x ∂(riemannianVolume I M).restrict U, toL2 w x = 0 → h x = 0 := by
  let L := modelToEuclidean E
  obtain ⟨Ω, hpΩ, hΩt, T, hT_smooth, hT_val⟩ :=
    exists_continuousLinearMap_w1p_extChartAt_weighted (I := I) (M := M) (V := V) p L
  obtain ⟨r, hr, hclΩ⟩ := nhds_basis_closedBall.mem_iff.1 (Ω.isOpen.mem_nhds hpΩ)
  let ξ₀ := L (extChartAt I p p)
  let B : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball ξ₀ (r / 2), isOpen_ball⟩
  let V₀ : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨ball ξ₀ (r / 4), isOpen_ball⟩
  have hV₀_cl_B : closure (V₀ : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ⊆
      (B : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) := by
    dsimp only [V₀, B]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball (by linarith))
  have hV₀B : V₀ ≤ B := subset_closure.trans hV₀_cl_B
  have hB_sub_r : (B : Set _) ⊆ ball ξ₀ r := ball_subset_ball (by linarith)
  have hBcl_r2 : closure (B : Set _) ⊆ closedBall ξ₀ (r / 2) := closure_ball_subset_closedBall
  have hBcl : closure (B : Set _) ⊆ closedBall ξ₀ r :=
    hBcl_r2.trans ((closedBall_subset_ball (by linarith)).trans ball_subset_closedBall)
  have hBΩ : B ≤ Ω := fun _ hξ ↦ hclΩ (hBcl (subset_closure hξ))
  have hcl_target : closedBall ξ₀ r ⊆ L.symm ⁻¹' (extChartAt I p).target :=
    fun _ hξ ↦ hΩt (hclΩ hξ)
  have hcr2_target : closedBall ξ₀ (r / 2) ⊆ L.symm ⁻¹' (extChartAt I p).target :=
    (closedBall_subset_closedBall (by linarith)).trans hcl_target
  have hB_target : ∀ ξ ∈ (B : Set _), L.symm ξ ∈ (extChartAt I p).target :=
    fun _ hξ ↦ hcl_target (hBcl (subset_closure hξ))
  have hV₀_target : ∀ ξ ∈ (V₀ : Set _), L.symm ξ ∈ (extChartAt I p).target :=
    fun _ hξ ↦ hB_target _ (hV₀B hξ)
  let TB : WeightedSobolevH1 I M V →L[ℝ] W1p volume B 2 := (W1p.restrictL hBΩ).comp T
  have hTB_val : W1p.value (TB w) =ᵐ[volume.restrict (B : Set _)]
      chartPullbackFn (I := I) p (toL2 w) :=
    (W1p.value_restrictL_ae hBΩ (T w)).trans (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_val w))
  have hTB_grad (u0 : SmoothCompactFun I M) :
      W1p.gradient (TB (ofSmoothCompact (V := V) u0)) =ᵐ[volume.restrict (B : Set _)]
        ∇ (chartPullbackFn (I := I) p (u0 : M → ℝ)) :=
    (W1p.gradient_restrictL_ae hBΩ (T (ofSmoothCompact (V := V) u0))).trans
      (ae_restrict_of_ae_restrict_of_subset hBΩ (hT_smooth u0).2)
  obtain ⟨ha_cd_cl, lam, Lam, ha_ell⟩ := chartCoeff_smooth_and_elliptic (I := I) p hr hcl_target
  have ha_cd_B (i j : Fin (Module.finrank ℝ E)) :
      ContDiffOn ℝ ∞ (fun ξ ↦ chartDivCoeff (I := I) p ξ i j) B :=
    (ha_cd_cl i j).mono (hB_sub_r.trans ball_subset_closedBall)
  have hρc_cd := chartDensity_contDiffOn (I := I) p hcl_target
  have hB_cpt : IsCompact (closure (B : Set _)) :=
    (isCompact_closedBall ξ₀ r).of_isClosed_subset isClosed_closure hBcl
  have : IsFiniteMeasure
      ((volume : Measure (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))).restrict (B : Set _)) :=
    isFiniteMeasure_restrict.2 ((measure_mono subset_closure).trans_lt hB_cpt.measure_lt_top).ne
  have hV₀_cpt : IsCompact (closure (V₀ : Set _)) :=
    hB_cpt.of_isClosed_subset isClosed_closure (closure_mono hV₀B)
  have ha_cont : ContinuousOn (chartDivCoeff (I := I) p) (closure (B : Set _)) :=
    (continuousOn_pi.2 fun i ↦ continuousOn_pi.2 fun j ↦
      (ha_cd_cl i j).continuousOn).mono hBcl
  have ha_memLp : MemLp (fun ξ ↦ energyIntegrand (chartDivCoeff (I := I) p ξ) 0 0) ⊤
      (volume.restrict (B : Set _)) :=
    memLp_energyIntegrand_of_continuousOn hB_cpt ha_cont continuousOn_const continuousOn_const
  let K : Set M := (extChartAt I p).symm '' (L.symm '' closedBall ξ₀ (r / 2))
  have hK_cpt : IsCompact K :=
    ((isCompact_closedBall ξ₀ (r / 2)).image L.symm.continuous).image_of_continuousOn
      ((continuousOn_extChartAt_symm p).mono fun y ⟨ξ, hξ, hy⟩ ↦ hy ▸ hcr2_target hξ)
  have hK_meas : MeasurableSet K := hK_cpt.measurableSet
  have hBK : ∀ ξ ∈ (B : Set _), (extChartAt I p).symm (L.symm ξ) ∈ K := fun ξ hξ ↦
    ⟨L.symm ξ, ⟨ξ, hBcl_r2 (subset_closure hξ), rfl⟩, rfl⟩
  have hρ_cr2_cont : ContinuousOn (chartDensity (I := I) p) (closedBall ξ₀ (r / 2)) :=
    (hρc_cd.mono (closedBall_subset_closedBall (by linarith))).continuousOn
  obtain ⟨ξ_min, hξ_min, hmin⟩ := (isCompact_closedBall ξ₀ (r / 2)).exists_isMinOn
    ⟨ξ₀, mem_closedBall_self (by linarith)⟩ hρ_cr2_cont
  have hm_pos : 0 < chartDensity (I := I) p ξ_min := by
    refine chartVolumeDensity_pos p ?_
    simpa [TangentBundle.trivializationAt_baseSet, extChartAt_source] using
      (extChartAt I p).map_target (hcr2_target hξ_min)
  have hρ_lb : ∀ ξ ∈ (B : Set _), chartDensity (I := I) p ξ_min ≤ chartDensity (I := I) p ξ :=
    fun ξ hξ ↦ hmin (hBcl_r2 (subset_closure hξ))
  obtain ⟨M_ρ, hM_ρ⟩ := (isCompact_closedBall ξ₀ (r / 2)).exists_bound_of_continuousOn hρ_cr2_cont
  have hmap_le := map_restrict_chartInvMap_le p B hB_target hK_meas hBK hm_pos hρ_lb
  have hqmp : QuasiMeasurePreserving (chartInvMap (I := I) p B)
      (volume.restrict (B : Set _)) ((riemannianVolume I M).restrict K) :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_chartInvMap p B hB_target) hmap_le
  obtain ⟨C_V, hC_V⟩ := hV_loc K hK_cpt
  let c_B : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p V ξ
  let f_B : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ :=
    fun ξ ↦ chartDensity (I := I) p ξ * chartPullbackFn (I := I) p (h : M → ℝ) ξ
  have hρ_top : MemLp (chartDensity (I := I) p) ⊤ (volume.restrict (B : Set _)) :=
    MemLp.of_bound
      ((hρ_cr2_cont.mono (subset_closure.trans hBcl_r2)).aestronglyMeasurable
        B.isOpen.measurableSet) M_ρ
      (ae_restrict_of_forall_mem B.isOpen.measurableSet fun ξ hξ ↦
        hM_ρ ξ (hBcl_r2 (subset_closure hξ)))
  have hc_B : MemLp c_B ⊤ (volume.restrict (B : Set _)) := by
    have hV_aesm : AEStronglyMeasurable (chartPullbackFn (I := I) p V)
        (volume.restrict (B : Set _)) := by
      have hcomp := (IsAdmissiblePotential.aestronglyMeasurable (I := I) (M := M)
        (V := V)).restrict.comp_quasiMeasurePreserving hqmp
      refine hcomp.congr ?_
      filter_upwards [ae_restrict_mem B.isOpen.measurableSet] with ξ hξ
      simp [Function.comp_apply, chartInvMap_of_mem hξ, chartPullbackFn]
    have hV_bdd : ∀ᵐ ξ ∂volume.restrict (B : Set _), |chartPullbackFn (I := I) p V ξ| ≤ C_V := by
      filter_upwards [hqmp.ae hC_V, ae_restrict_mem B.isOpen.measurableSet] with ξ hξ hξB
      simpa [Function.comp_apply, chartInvMap_of_mem hξB, chartPullbackFn] using hξ
    exact hρ_top.fun_mul (MemLp.of_bound (p := (⊤ : ENNReal)) hV_aesm C_V
      (hV_bdd.mono fun ξ hξ ↦ by simpa [Real.norm_eq_abs] using hξ))
  have hf_B : MemLp f_B 2 (volume.restrict (B : Set _)) := by
    have hh_eLp : eLpNorm (chartPullbackFn (I := I) p (h : M → ℝ)) 2
        (volume.restrict (B : Set _)) < ⊤ := by
      have hmeas_inv := measurable_chartInvMap p B hB_target
      have hcomp_eq : eLpNorm (chartPullbackFn (I := I) p (h : M → ℝ)) 2
          (volume.restrict (B : Set _)) =
          eLpNorm ((h : M → ℝ) ∘ chartInvMap (I := I) p B) 2 (volume.restrict (B : Set _)) :=
        eLpNorm_congr_ae ((ae_restrict_mem B.isOpen.measurableSet).mono fun ξ hξ ↦ by
          simp [Function.comp_apply, chartInvMap_of_mem hξ, chartPullbackFn])
      have hh_ac : AEStronglyMeasurable (h : M → ℝ)
          (((volume : Measure _).restrict (B : Set _)).map (chartInvMap (I := I) p B)) :=
        (Lp.aestronglyMeasurable h).restrict.mono_ac
          (Measure.absolutelyContinuous_of_le_smul hmap_le)
      rw [hcomp_eq, ← eLpNorm_map_measure hh_ac hmeas_inv.aemeasurable]
      refine (eLpNorm_mono_measure _ (hmap_le.trans
        (_root_.smul_le_smul_left _ Measure.restrict_le_self))).trans_lt ?_
      rw [eLpNorm_smul_measure_of_ne_zero (ENNReal.ofReal_pos.2 (inv_pos.2 hm_pos)).ne']
      exact ENNReal.mul_lt_top
        (ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top) (Lp.eLpNorm_lt_top h)
    exact hρ_top.fun_mul hh_eLp
  let f_Lp : Lp ℝ 2 (volume.restrict (B : Set _)) := hf_B.toLp f_B
  have hw_B : ∀ φ : 𝓓(B, ℝ),
      energyFormH1 (chartDivCoeff (I := I) p) 0 c_B (TB w)
        (W1p.ofTestFunctionₗ volume B 2 φ) = ∫ ξ in B, f_Lp ξ * φ ξ :=
    fun φ ↦ chart_weak_pde_of_weighted hw_eq p B hB_target TB hTB_val hTB_grad ha_memLp
      rfl rfl hc_B hf_B f_Lp rfl φ
  have hell : ∀ᵐ ξ ∂volume.restrict (B : Set _),
      ∀ η : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        lam * ‖η‖ ^ 2 ≤ (chartDivCoeff (I := I) p ξ).toQuadraticForm' η.ofLp :=
    ae_restrict_of_forall_mem B.isOpen.measurableSet fun ξ hξ ↦
      ((uniformlyEllipticOn_iff.1 (ha_ell.mono_set hB_sub_r)).2.2 hξ).1
  obtain ⟨_, _, hEst⟩ := EllipticPDE.interior_h2_estimate_of_contDiffOn
    (fun i j ↦ (ha_cd_B i j).of_le (by simp))
    (MemLp.zero : MemLp (fun _ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      (0 : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ⊤ (volume.restrict (B : Set _)))
    hc_B ha_ell.pos hell hV₀_cpt hV₀_cl_B
  obtain ⟨U_wk, hU_lo, _⟩ := hEst f_Lp (TB w) hw_B
  have hzero_V₀ : ∀ᵐ ξ ∂volume.restrict (V₀ : Set _),
      W1p.value (W1p.restrictL hV₀B (TB w)) ξ = 0 → f_Lp ξ = 0 :=
    double_stampacchia_ibp_zero_ae hV₀B ha_cd_B hc_B (Lp.memLp f_Lp) (TB w) U_wk hU_lo hw_B
  have hzero_chart : ∀ᵐ ξ ∂volume.restrict (V₀ : Set _),
      chartPullbackFn (I := I) p (toL2 w) ξ = 0 →
        chartPullbackFn (I := I) p (h : M → ℝ) ξ = 0 := by
    have hval_V₀ : W1p.value (W1p.restrictL hV₀B (TB w)) =ᵐ[volume.restrict (V₀ : Set _)]
        chartPullbackFn (I := I) p (toL2 w) :=
      (W1p.value_restrictL_ae hV₀B (TB w)).trans
        (ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hV₀B) hTB_val)
    filter_upwards [hzero_V₀, hval_V₀,
      ae_restrict_of_ae_restrict_of_subset (SetLike.coe_subset_coe.2 hV₀B) hf_B.coeFn_toLp,
      ae_restrict_mem V₀.isOpen.measurableSet] with ξ hz hv hflp hξV₀ htw0
    have hf0 : f_B ξ = 0 := by
      have hflp' : f_Lp ξ = f_B ξ := hflp
      rw [← hflp']; exact hz (by rw [hv, htw0])
    have hρ_pos := lt_of_lt_of_le hm_pos (hρ_lb ξ (hV₀B hξV₀))
    exact (mul_eq_zero.1 hf0).resolve_left hρ_pos.ne'
  refine ⟨chartOpen (I := I) p V₀, (chartOpen_props (I := I) p V₀ hV₀_target).1,
    chartOpen_mem_self p rfl (mem_ball_self (by linarith)), ?_⟩
  let g_w : M → ℝ := (Lp.aestronglyMeasurable (toL2 w)).mk (toL2 w)
  have hg_w_ae : (toL2 w : M → ℝ) =ᵐ[riemannianVolume I M] g_w :=
    (Lp.aestronglyMeasurable (toL2 w)).ae_eq_mk
  have hg_w_meas : Measurable g_w :=
    (Lp.aestronglyMeasurable (toL2 w)).stronglyMeasurable_mk.measurable
  let Z : Set M := {x | g_w x = 0}
  have herr_meas : AEMeasurable (Z.indicator fun x ↦ ‖h x‖ₑ) (riemannianVolume I M) :=
    (Lp.aestronglyMeasurable h).eNorm.indicator (hg_w_meas (measurableSet_singleton 0))
  have hqmp_V₀ : QuasiMeasurePreserving (chartInvMap (I := I) p V₀)
      (volume.restrict (V₀ : Set _)) ((riemannianVolume I M).restrict K) :=
    QuasiMeasurePreserving.of_map_le_smul (measurable_chartInvMap p V₀ hV₀_target)
      (map_restrict_chartInvMap_le p V₀ hV₀_target hK_meas
        (fun ξ hξ ↦ hBK ξ (hV₀B hξ)) hm_pos (fun ξ hξ ↦ hρ_lb ξ (hV₀B hξ)))
  have hgw_chart_ae : ∀ᵐ ξ ∂volume.restrict (V₀ : Set _),
      toL2 w ((extChartAt I p).symm (L.symm ξ)) =
        g_w ((extChartAt I p).symm (L.symm ξ)) := by
    filter_upwards [hqmp_V₀.ae (ae_restrict_of_ae hg_w_ae),
      ae_restrict_mem V₀.isOpen.measurableSet] with ξ hξ hξV₀
    simpa [Function.comp_apply, chartInvMap_of_mem hξV₀] using hξ
  have hlint0 : ∫⁻ x in chartOpen (I := I) p V₀,
      Z.indicator (fun x ↦ ‖h x‖ₑ) x ∂riemannianVolume I M = 0 := by
    rw [setLIntegral_chartOpen_eq (I := I) p V₀ hV₀_target,
      lintegral_congr_ae (f := fun ξ ↦ ENNReal.ofReal (chartDensity (I := I) p ξ) *
        Z.indicator (fun x ↦ ‖h x‖ₑ) ((extChartAt I p).symm (L.symm ξ))) (g := fun _ ↦ 0) _]
    · simp
    · filter_upwards [hzero_chart, hgw_chart_ae] with ξ hξ hgw
      dsimp only [Z]; rw [indicator_apply]; simp only [mem_ofPred_eq, ← hgw]
      by_cases htw : toL2 w ((extChartAt I p).symm (L.symm ξ)) = 0
      · have h0 : h ((extChartAt I p).symm (L.symm ξ)) = 0 := hξ htw
        rw [ite_eq_left htw, h0, eNorm_zero, mul_zero]
      · rw [ite_eq_right htw, mul_zero]
  have hae_err := (lintegral_eq_zero_iff' herr_meas.restrict).1 hlint0
  filter_upwards [hae_err, ae_restrict_of_ae hg_w_ae] with x hx hgw htw
  have hgx0 : g_w x = 0 := hgw.symm.trans htw
  exact eNorm_eq_zero.1 (by simpa [Z, hgx0] using hx)

/-- **Gilbarg–Trudinger `H²_loc` Regularity and Vanishing on the Zero Set**
(D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
2nd ed., Grundlehren der mathematischen Wissenschaften, vol. 224, Springer-Verlag, Berlin, 1983):
on a Hausdorff smooth boundaryless Lindelöf Riemannian manifold `(M, g)` with a locally bounded
admissible potential `V : M → ℝ`, if `w ∈ H¹_V(M)` and `h ∈ L²(M)` satisfy the weak Schrödinger
equation `⟪w, φ⟫_{H¹_V} = ⟪h, toL2 φ⟫_{L²}` for all `φ ∈ H¹_V(M)`, then `w ∈ H²_loc(M)` and
Stampacchia's derivative-vanishing property on `{toL2 w = 0}` yields `h x = 0` for almost every
`x` where `toL2 w x = 0`. -/
theorem gilbargTrudinger_weakSchrodinger_zero_ae_on_zeroSet
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [IsAdmissiblePotential I M V]
    (hV_loc : ∀ K : Set M, IsCompact K →
      ∃ C : ℝ, ∀ᵐ x ∂(riemannianVolume I M).restrict K, |V x| ≤ C)
    {w : WeightedSobolevH1 I M V} {h : Lp ℝ 2 (riemannianVolume I M)}
    (hw_eq : ∀ φ : WeightedSobolevH1 I M V, ⟪w, φ⟫_ℝ = ⟪h, toL2 φ⟫_ℝ) :
    ∀ᵐ x ∂riemannianVolume I M, toL2 w x = 0 → h x = 0 := by
  choose U hU_open hpU hU_ae using local_weakSchrodinger_zero_ae_on_zeroSet hV_loc hw_eq
  obtain ⟨s, hs_cnt, hs_cov⟩ := LindelofSpace.elim_nhds_subcover U
    fun p ↦ (hU_open p).mem_nhds (hpU p)
  rw [ae_iff]
  refine measure_mono_null
    (t := ⋃ p ∈ s, (U p ∩ {x : M | ¬ (toL2 w x = 0 → h x = 0)}))
    (fun x hx ↦ let ⟨p, hp, hxp⟩ := mem_iUnion₂.1 (hs_cov.symm ▸ mem_univ x)
      mem_iUnion₂.2 ⟨p, hp, hxp, hx⟩)
    ((measure_biUnion_null_iff hs_cnt).2 fun p _ ↦ ?_)
  have h0 := ae_iff.1 (hU_ae p)
  rwa [Measure.restrict_apply' (hU_open p).measurableSet, inter_comm] at h0

/-- **Zero-solution base case** (under standard Lean axioms): the zero element
`0 : WeightedSobolevH1 I M V` has `eLpNorm (toL2 0) ⊤ (riemannianVolume I M) = 0 < ⊤` and admits
the zero representative `u = 0`, which is globally bounded and tends to `0` as `dist σ₀ x → ∞`. -/
theorem weakSolution_zero_bounded_decay
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [IsAdmissiblePotential I M V] (σ₀ : M) :
    eLpNorm (toL2 (0 : WeightedSobolevH1 I M V)) ⊤ (riemannianVolume I M) = 0 ∧
      eLpNorm (toL2 (0 : WeightedSobolevH1 I M V)) ⊤ (riemannianVolume I M) < ⊤ ∧
      ∃ u : M → ℝ, u = 0 ∧ (toL2 (0 : WeightedSobolevH1 I M V) =ᵐ[riemannianVolume I M] u) ∧
        (∃ M₀ : ℝ, ∀ x : M, |u x| ≤ M₀) ∧ Tendsto u (Filter.comap (dist σ₀) atTop) (𝓝 0) := by
  have hzero : (toL2 (0 : WeightedSobolevH1 I M V) : M → ℝ) =ᵐ[riemannianVolume I M] 0 := by
    rw [map_zero]; exact Lp.coeFn_zero ℝ 2 (riemannianVolume I M)
  have hnorm : eLpNorm (toL2 (0 : WeightedSobolevH1 I M V)) ⊤ (riemannianVolume I M) = 0 := by
    rw [eLpNorm_congr_ae hzero, eLpNorm_zero]
  refine ⟨hnorm, hnorm ▸ ENNReal.zero_lt_top, 0, rfl, hzero, ⟨0, fun _ ↦ by simp⟩,
    tendsto_const_nhds⟩

/-- **Smooth compactly supported base case** (under standard Lean axioms): if
`u : SmoothCompactFun I M` vanishes identically on an open set `U : Set M` and
`h : Lp ℝ 2 (riemannianVolume I M)` satisfies `⟪ofSmoothCompact u, φ⟫_ℝ = ⟪h, toL2 φ⟫_ℝ` for all
`φ ∈ H¹_V(M)`, then `h = 0` almost everywhere on `U`. -/
theorem smoothCompact_weakSchrodinger_zero_on_open
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {V : M → ℝ} [IsAdmissiblePotential I M V]
    {U : Set M} (hU : IsOpen U) {u : SmoothCompactFun I M} (hu : ∀ x ∈ U, u x = 0)
    {h : Lp ℝ 2 (riemannianVolume I M)}
    (hw_eq : ∀ φ : WeightedSobolevH1 I M V, ⟪ofSmoothCompact (V := V) u, φ⟫_ℝ = ⟪h, toL2 φ⟫_ℝ) :
    ∀ᵐ x ∂(riemannianVolume I M).restrict U, h x = 0 := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have : SecondCountableTopology M := secondCountable_of_lindelof_ser I M
  have : SigmaCompactSpace M := inferInstance
  have hloc : LocallyIntegrableOn (h : M → ℝ) U (riemannianVolume I M) :=
    ((Lp.memLp h).locallyIntegrable one_le_two).locallyIntegrableOn U
  refine (ae_restrict_iff' hU.measurableSet).2
    (IsOpen.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I hU hloc fun g hg_sm hg_supp hg_U ↦ ?_)
  let φ : SmoothCompactFun I M := SmoothCompactFun.mk (I := I) (M := M) ⟨g, hg_sm⟩ hg_supp
  have hφ_eq : (φ : M → ℝ) = g := SmoothCompactFun.coe_mk ⟨g, hg_sm⟩ hg_supp
  have hint_eq : ∫ x, g x • h x ∂riemannianVolume I M =
      ⟪h, toL2 (ofSmoothCompact (V := V) φ)⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ((toL2_ofSmoothCompact_ae (V := V) φ).symm.mono fun x hx ↦ ?_)
    dsimp only; rw [← hx, hφ_eq, RCLike.inner_apply, conj_trivial, smul_eq_mul, mul_comm]
  rw [hint_eq, ← hw_eq (ofSmoothCompact (V := V) φ), inner_ofSmoothCompact]
  have hgrad_zero : ∀ x : M, ⟪mgradient I (u : M → ℝ) x, mgradient I (φ : M → ℝ) x⟫_ℝ = 0 := by
    intro x
    by_cases hx : x ∈ U
    · have hu_ev : (u : M → ℝ) =ᶠ[𝓝 x] 0 :=
        Filter.eventually_of_mem (hU.mem_nhds hx) fun y hy ↦ hu y hy
      rw [mgradient_eq_zero_iff.2 (hu_ev.mvfderiv_eq.trans mvfderiv_zero), inner_zero_left]
    · have hφ_ev : (φ : M → ℝ) =ᶠ[𝓝 x] 0 := by
        rw [hφ_eq]; exact notMem_tsupport_iff_eventuallyEq.1 fun hmem ↦ hx (hg_U hmem)
      rw [mgradient_eq_zero_iff.2 (hφ_ev.mvfderiv_eq.trans mvfderiv_zero), inner_zero_right]
  have hpot_zero : ∀ x : M, V x * (u x * φ x) = 0 := by
    intro x
    by_cases hx : x ∈ U
    · rw [hu x hx, zero_mul, mul_zero]
    · have hφ0 : φ x = 0 := by
        rw [hφ_eq]; exact image_eq_zero_of_notMem_tsupport fun hmem ↦ hx (hg_U hmem)
      rw [hφ0, mul_zero, mul_zero]
  simp only [hgrad_zero, hpot_zero, integral_zero, add_zero]

/-- **Sharpness of `w ≠ 0` for almost-everywhere non-vanishing of eigenfunctions** (under
standard Lean axioms): on `ℝ³` (`EuclideanSpace ℝ (Fin 3)`) with the standard metric and
admissible potential `V ≡ 1`, the zero element `w = 0` satisfies the eigenvalue equation for
`λ = 1` and `V` is locally bounded, `riemannianVolume 𝓘(ℝ, ℝ³) ℝ³ ≠ 0`, yet `toL2 w` vanishes
almost everywhere. -/
theorem not_garofaloLin_without_nonzero :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
    let _ : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let _ : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) V :=
      IsAdmissiblePotential.of_continuous continuous_const ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
    let w : WeightedSobolevH1 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) V := 0
    (∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K →
      ∃ C : ℝ, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3))).restrict K, |V x| ≤ C) ∧
      (∀ φ : WeightedSobolevH1 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) V,
        ⟪w, φ⟫_ℝ = (1 : ℝ) * ⟪toL2 w, toL2 φ⟫_ℝ) ∧
      riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ≠ 0 ∧
      ¬ (∀ᵐ x ∂riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        toL2 w x ≠ 0) := by
  intro _ _ _ V _ w
  have hvol_ne : riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) ≠ 0 :=
    fun h0 ↦ (isOpen_univ.measure_pos (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))) Set.univ_nonempty).ne' (Measure.measure_univ_eq_zero.2 h0)
  refine ⟨fun _ _ ↦ ⟨1, Filter.Eventually.of_forall fun _ ↦ by norm_num [V]⟩, ?_, hvol_ne, ?_⟩
  · intro φ; dsimp only [w]; rw [map_zero, inner_zero_left, inner_zero_left, mul_zero]
  · intro hne
    have hzero : (toL2 w : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[riemannianVolume
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))] 0 := by
      dsimp only [w]; rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hfalse : ∀ᵐ _ ∂riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)), False := (hzero.and hne).mono fun _ ⟨h0, h1⟩ ↦ h1 h0
    rw [ae_iff] at hfalse
    exact hvol_ne (Measure.measure_univ_eq_zero.1 (by simpa using hfalse))

/-- **Sharpness of the weak PDE hypothesis in
`gilbargTrudinger_weakSchrodinger_zero_ae_on_zeroSet`** (under standard Lean axioms): on `ℝ³`
(`EuclideanSpace ℝ (Fin 3)`) with the standard metric and admissible potential `V ≡ 1`, choosing
`w = 0` and `h = toL2 (ofSmoothCompact φ)` for a smooth compactly supported bump function `φ`
violates `∀ᵐ x, toL2 w x = 0 → h x = 0`. -/
theorem not_gilbargTrudinger_without_pde :
    let _ : MeasurableSpace (EuclideanSpace ℝ (Fin 3)) := borel _
    let _ : BorelSpace (EuclideanSpace ℝ (Fin 3)) := ⟨rfl⟩
    let _ : IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 3))
        (fun x : EuclideanSpace ℝ (Fin 3) ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x) :=
      IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
        (IB := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) (n := ∞)
    let V : EuclideanSpace ℝ (Fin 3) → ℝ := fun _ ↦ 1
    let _ : IsAdmissiblePotential 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) V :=
      IsAdmissiblePotential.of_continuous continuous_const ⟨1, zero_lt_one, fun _ ↦ le_rfl⟩
    ∃ (w : WeightedSobolevH1 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) V)
      (h : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)))),
      w = 0 ∧ h ≠ 0 ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin 3)), IsCompact K →
        ∃ C : ℝ, ∀ᵐ x ∂(riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
          (EuclideanSpace ℝ (Fin 3))).restrict K, |V x| ≤ C) ∧
      ¬ (∀ᵐ x ∂riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)),
        toL2 w x = 0 → h x = 0) := by
  intro _ _ _ V _
  let φ₀ : SmoothBumpFunction 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (0 : EuclideanSpace ℝ (Fin 3)) :=
    Classical.arbitrary _
  let φ₀' : C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3)), EuclideanSpace ℝ (Fin 3); ℝ⟯ :=
    ⟨φ₀, φ₀.contMDiff⟩
  let φ : SmoothCompactFun 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) :=
    SmoothCompactFun.mk φ₀' φ₀.hasCompactSupport
  have hφ_eq : (φ : EuclideanSpace ℝ (Fin 3) → ℝ) = φ₀ :=
    SmoothCompactFun.coe_mk φ₀' φ₀.hasCompactSupport
  let h : Lp ℝ 2 (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))) := toL2 (V := V) (ofSmoothCompact φ)
  have hnot : ¬ (∀ᵐ x ∂riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3)), toL2 (0 : WeightedSobolevH1 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) V) x = 0 → h x = 0) := by
    intro himp
    have hw0 : (toL2 (0 : WeightedSobolevH1 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) V) : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[riemannianVolume
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))] 0 := by
      rw [map_zero]; exact Lp.coeFn_zero ℝ 2 _
    have hh0 : (h : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[riemannianVolume
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))] 0 :=
      (hw0.and himp).mono fun _ ⟨hx0, hximp⟩ ↦ hximp hx0
    have hφ0 : (φ₀ : EuclideanSpace ℝ (Fin 3) → ℝ) =ᵐ[riemannianVolume
        𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))] 0 := by
      filter_upwards [hh0, toL2_ofSmoothCompact_ae (V := V) φ] with x hxh hxφ
      have hxφ' : h x = φ₀ x := by dsimp only [h]; rw [hxφ, hφ_eq]
      rw [← hxφ', hxh]
    let U : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < φ₀ x}
    have hUopen : IsOpen U := isOpen_lt continuous_const φ₀.continuous
    have hUne : U.Nonempty := ⟨0, by simp only [U, mem_ofPred_eq, φ₀.eq_one, zero_lt_one]⟩
    have hUpos := hUopen.measure_pos (riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      (EuclideanSpace ℝ (Fin 3))) hUne
    have hU0 : riemannianVolume 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
        (EuclideanSpace ℝ (Fin 3)) U = 0 :=
      measure_mono_null (fun x (hx : 0 < φ₀ x) ↦ hx.ne') (ae_iff.1 hφ0)
    exact hUpos.ne' hU0
  have hh_ne : h ≠ 0 := fun h0 ↦
    hnot ((Lp.coeFn_zero ℝ 2 _).mono fun x hx _ ↦ by rw [h0, hx, Pi.zero_apply])
  refine ⟨0, h, rfl, hh_ne, fun _ _ ↦ ⟨1, Filter.Eventually.of_forall fun _ ↦ by norm_num [V]⟩,
    hnot⟩

end MainResults

end PaperLib.RiemannianSobolev

end
