module

public import PaperLib.Analysis.BoundedVariation.LipschitzZeroExtension
public import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability

import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.Analysis.Distribution.AELeOfIntegral
import TauCeti.Analysis.Distribution.TestFunction.Integral
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Subtype

/-!
# Exact Lipschitz Epigraph Gauss–Green, Reduced-Boundary Fullness, and Sobolev Integration by Parts

Let `E` and `F` be finite-dimensional real inner product spaces. On a bounded Lipschitz domain `Ω`
(`Set.IsLipschitzDomainWith L` on `WithLp 2 (ℝ × E)` or `Set.IsLipschitzDomain E` on `F`), this
module establishes under standard Lean axioms:

1. **Exact Lipschitz epigraph divergence identity**
   (`PaperLib.AnisotropicBV.integral_normalEpigraph_divergenceCLM_eq`):
   for a globally `K`-Lipschitz height function `φ : E → ℝ` and any smooth compactly supported
   vector field `V`, `∫_{normalEpigraph φ} div V` equals the surface integral over the graph of `φ`
   against the downward unit normal `PaperLib.AnisotropicBV.graphUnitNormal φ`.
2. **Full Hausdorff measure of the reduced boundary**
   (`PaperLib.AnisotropicBV.euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero`,
   `euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero_of_isLipschitzDomain`):
   comparing the localized epigraph divergence identity with De Giorgi's Gauss–Green theorem on each
   Lipschitz boundary chart shows `μHE(∂Ω \ ∂*Ω) = 0`.
3. **Exact Sobolev `W^{1,p}` Gauss–Green integration by parts**
   (`PaperLib.AnisotropicBV.sobolev_gaussGreen_of_trace`,
   `PaperLib.AnisotropicBV.W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq`):
   extending the test-function Gauss–Green identity by density to every `u ∈ W^{1,p}(Ω)`
   (`1 ≤ p < ∞`) on any domain with locally finite perimeter, finite boundary Hausdorff measure,
   reduced-boundary fullness, and a compatible boundary trace operator.

## Main declarations

* `PaperLib.AnisotropicBV.graphUnitNormal`, `PaperLib.AnisotropicBV.graphUnitNormal_def`,
  `PaperLib.AnisotropicBV.norm_graphUnitNormal`,
  `PaperLib.AnisotropicBV.integral_normalEpigraph_divergenceCLM_eq`.
* `PaperLib.AnisotropicBV.perimeter_lt_top_of_isLipschitzDomainWith`,
  `PaperLib.AnisotropicBV.hasLocallyFinitePerimeterOn_of_isLipschitzDomainWith`,
  `PaperLib.AnisotropicBV.norm_outerNormalBorel_le_one`,
  `PaperLib.AnisotropicBV.euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero`,
  `PaperLib.AnisotropicBV.ae_norm_outerNormalBorel_frontier_eq_one`,
  `PaperLib.AnisotropicBV.mem_reducedBoundary_top_preimage_affineIsometryEquiv`,
  `PaperLib.AnisotropicBV.mem_reducedBoundary_top_image_affineIsometryEquiv`,
  `PaperLib.AnisotropicBV.outerNormalBorel_top_image_affineIsometryEquiv`, and
  `euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero_of_isLipschitzDomain`
  (in `PaperLib.AnisotropicBV`).
* `PaperLib.AnisotropicBV.sobolev_gaussGreen_of_trace`,
  `PaperLib.AnisotropicBV.W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq`.
-/

public section

noncomputable section

namespace PaperLib.AnisotropicBV

open Bornology Filter MeasureTheory Metric Module Set TauCeti TopologicalSpace TestFunction
open PaperLib.Geometry.MeasureTheory
open scoped ContDiff Convolution Distributions ENNReal Gradient InnerProductSpace NNReal
open scoped RealInnerProductSpace Topology

/-! ### 1. Exact Lipschitz epigraph divergence identity -/

section EpigraphDivergenceIdentity

/-- Outward unit normal vector `(1 + ‖fderiv ℝ φ z.snd‖ ^ 2)⁻¹/² • (-1, ∇ φ z.snd)` to the strict
epigraph `{z : WithLp 2 (ℝ × E) | φ z.snd < z.fst}` along the graph of `φ : E → ℝ`. -/
def graphUnitNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (φ : E → ℝ) (z : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) :=
  (Real.sqrt (1 + ‖fderiv ℝ φ z.snd‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), ∇ φ z.snd)

/-- Definitional unfolding of `PaperLib.AnisotropicBV.graphUnitNormal`. -/
theorem graphUnitNormal_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (z : WithLp 2 (ℝ × E)) :
    graphUnitNormal φ z =
      (Real.sqrt (1 + ‖fderiv ℝ φ z.snd‖ ^ 2))⁻¹ • WithLp.toLp 2 ((-1 : ℝ), ∇ φ z.snd) :=
  (rfl)

/-- `PaperLib.AnisotropicBV.graphUnitNormal φ z` has Euclidean norm `1` at every point
`z : WithLp 2 (ℝ × E)`. -/
@[simp]
theorem norm_graphUnitNormal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (φ : E → ℝ) (z : WithLp 2 (ℝ × E)) :
    ‖graphUnitNormal φ z‖ = 1 := by
  have hpos : 0 < Real.sqrt (1 + ‖fderiv ℝ φ z.snd‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hv : ‖(WithLp.toLp 2 ((-1 : ℝ), ∇ φ z.snd) : WithLp 2 (ℝ × E))‖ =
      Real.sqrt (1 + ‖fderiv ℝ φ z.snd‖ ^ 2) := by
    rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, norm_neg, norm_one, one_pow]
    simp only [WithLp.toLp_snd, norm_gradient_eq_norm_fderiv]
  rw [graphUnitNormal_def, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hpos.le), hv,
    inv_mul_cancel₀ hpos.ne']

section BasisAndSmooth

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private def prodBasis (b : Module.Basis (Fin (finrank ℝ E)) ℝ E) :
    Module.Basis (Unit ⊕ Fin (finrank ℝ E)) ℝ (WithLp 2 (ℝ × E)) :=
  ((Module.Basis.singleton Unit ℝ).prod b).map (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm

@[simp] private lemma prodBasis_inl (b : Module.Basis (Fin (finrank ℝ E)) ℝ E) :
    prodBasis b (Sum.inl ()) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) := by simp [prodBasis]

@[simp] private lemma prodBasis_inr (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (i : Fin (finrank ℝ E)) :
    prodBasis b (Sum.inr i) = WithLp.toLp 2 ((0 : ℝ), b i) := by simp [prodBasis]

@[simp] private lemma prodBasis_repr_inl (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (x : WithLp 2 (ℝ × E)) :
    (prodBasis b).repr x (Sum.inl ()) = x.fst := by simp [prodBasis]

@[simp] private lemma prodBasis_repr_inr (b : Module.Basis (Fin (finrank ℝ E)) ℝ E)
    (x : WithLp 2 (ℝ × E)) (i : Fin (finrank ℝ E)) :
    (prodBasis b).repr x (Sum.inr i) = b.repr x.snd i := by simp [prodBasis]

private lemma continuous_normalGraphEmbedding {φ : E → ℝ} (hφ : Continuous φ) :
    Continuous (normalGraphEmbedding φ) := by
  have heq : normalGraphEmbedding φ =
      fun y ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y) :=
    funext fun y ↦ (WithLp.ext_iff 2).2
      (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
    (hφ.prodMk continuous_id)

variable [FiniteDimensional ℝ E]

private lemma divergenceCLM_shear_exists {φ : E → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    let S := (graphFlattening φ hφ.continuous).symm
    ∃ W : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)),
      (∀ z, W z = WithLp.toLp 2
        ((V (S z)).fst - fderiv ℝ φ z.snd (V (S z)).snd, (V (S z)).snd)) ∧
      (∀ z, divergenceCLM W z = divergenceCLM V (S z)) := by
  intro S
  let Wfun : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦
    WithLp.toLp 2 ((V (S z)).fst - fderiv ℝ φ z.snd (V (S z)).snd, (V (S z)).snd)
  have hVS : ContDiff ℝ ∞ (fun z ↦ V (S z)) := V.contDiff.comp (contDiff_graphFlattening_symm hφ)
  have hfst : ContDiff ℝ ∞ (fun z ↦ (V (S z)).fst) := (WithLp.fstL 2 ℝ ℝ E).contDiff.comp hVS
  have hsnd : ContDiff ℝ ∞ (fun z ↦ (V (S z)).snd) := (WithLp.sndL 2 ℝ ℝ E).contDiff.comp hVS
  have hDf_raw : ContDiff ℝ ∞ (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hDf : ContDiff ℝ ∞ (fun z : WithLp 2 (ℝ × E) ↦ fderiv ℝ φ z.snd) :=
    hDf_raw.comp (WithLp.sndL 2 ℝ ℝ E).contDiff
  have hWcd : ContDiff ℝ ∞ Wfun :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      ((hfst.sub (hDf.clm_apply hsnd)).prodMk hsnd)
  have hWsupp : HasCompactSupport Wfun :=
    HasCompactSupport.intro (S.isCompact_preimage.2 V.hasCompactSupport.isCompact) fun z hz ↦ by
      simp [Wfun, image_eq_zero_of_notMem_tsupport (fun h ↦ hz h : S z ∉ tsupport V)]
  let W : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) :=
    ⟨Wfun, hWcd, hWsupp, fun _ _ ↦ trivial⟩
  refine ⟨W, fun _ ↦ rfl, fun z ↦ ?_⟩
  let bE := (stdOrthonormalBasis ℝ E).toBasis
  let b := prodBasis bE
  rw [divergenceCLM_apply_eq_sum b W z, divergenceCLM_apply_eq_sum b V (S z),
    Fintype.sum_sum_type, Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton,
    Finset.sum_singleton]
  have hVd : DifferentiableAt ℝ (V : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) (S z) :=
    V.contDiff.differentiable (by simp) (S z)
  have hφd : DifferentiableAt ℝ φ z.snd := hφ.differentiable (by simp) z.snd
  have hSd : HasFDerivAt (⇑S) (graphFlatteningL (-fderiv ℝ φ z.snd)).toContinuousLinearMap z := by
    simpa [S, graphFlattening_symm] using
      hasFDerivAt_graphFlattening hφ.continuous.neg hφd.hasFDerivAt.neg
  have hVSd : HasFDerivAt (fun w ↦ V (S w)) _ z := hVd.hasFDerivAt.comp z hSd
  have hV_fst : HasFDerivAt (fun y ↦ (V (S y)).fst) _ z :=
    (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp z hVSd
  have hV_snd : HasFDerivAt (fun y ↦ (V (S y)).snd) _ z :=
    (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp z hVSd
  have hDf_d : HasFDerivAt (fun y : WithLp 2 (ℝ × E) ↦ fderiv ℝ φ y.snd) _ z :=
    ((hDf_raw.differentiable (by simp) z.snd).hasFDerivAt).comp z (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt
  have h_inl : lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) =
      lineDeriv ℝ (fun y ↦ b.repr (V y) (Sum.inl ())) (S z) (b (Sum.inl ())) -
        fderiv ℝ φ z.snd ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) := by
    have hfun : (fun y ↦ b.repr (W y) (Sum.inl ())) =
        (fun y ↦ (V (S y)).fst) - fun y ↦ fderiv ℝ φ y.snd (V (S y)).snd := by
      ext y; simp only [b, prodBasis_repr_inl]; rfl
    have hW_inl := (hV_fst.sub (hDf_d.clm_apply hV_snd)).hasLineDerivAt (b (Sum.inl ()))
    have hVf : HasLineDerivAt ℝ
        (⇑(LinearMap.toContinuousLinearMap (b.coord (Sum.inl ()))) ∘ ⇑V)
        (((LinearMap.toContinuousLinearMap (b.coord (Sum.inl ()))) ∘L fderiv ℝ (⇑V) (S z))
          (b (Sum.inl ()))) (S z) (b (Sum.inl ())) :=
      ((LinearMap.toContinuousLinearMap (b.coord (Sum.inl ()))).hasFDerivAt.comp (S z)
        hVd.hasFDerivAt).hasLineDerivAt (b (Sum.inl ()))
    have hVf_eq : lineDeriv ℝ (fun y ↦ b.repr (V y) (Sum.inl ())) (S z) (b (Sum.inl ())) =
        (((LinearMap.toContinuousLinearMap (b.coord (Sum.inl ()))) ∘L fderiv ℝ (⇑V) (S z))
          (b (Sum.inl ()))) := hVf.lineDeriv
    rw [hfun, hW_inl.lineDeriv, hVf_eq]
    simp only [b, prodBasis_inl, sub_apply, ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.flip_apply, LinearMap.coe_toContinuousLinearMap',
      Module.Basis.coord_apply, WithLp.fstL_apply, WithLp.sndL_apply, WithLp.toLp_snd, map_zero,
      zero_apply, add_zero, ContinuousLinearEquiv.coe_coe, graphFlatteningL_apply, sub_zero,
      prodBasis_repr_inl, WithLp.toLp_fst]
  have h_inr (i : Fin (finrank ℝ E)) :
      lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) =
        lineDeriv ℝ (fun y ↦ b.repr (V y) (Sum.inr i)) (S z) (b (Sum.inr i)) +
          fderiv ℝ φ z.snd (bE i) *
            bE.repr ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) i := by
    have hWf : HasFDerivAt (fun y ↦ b.repr (W y) (Sum.inr i))
        ((LinearMap.toContinuousLinearMap (bE.coord i)) ∘L
          (WithLp.sndL 2 ℝ ℝ E ∘L fderiv ℝ (⇑V) (S z) ∘L ↑(graphFlatteningL (-fderiv ℝ φ z.snd))))
        z := by
      have hfun : (fun y ↦ b.repr (W y) (Sum.inr i)) = fun y ↦ bE.repr (V (S y)).snd i := by
        ext y; simp only [b, prodBasis_repr_inr]; rfl
      rw [hfun]
      exact (LinearMap.toContinuousLinearMap (bE.coord i)).hasFDerivAt.comp z hV_snd
    have hVf : HasLineDerivAt ℝ
        (⇑(LinearMap.toContinuousLinearMap (b.coord (Sum.inr i))) ∘ ⇑V)
        (((LinearMap.toContinuousLinearMap (b.coord (Sum.inr i))) ∘L fderiv ℝ (⇑V) (S z))
          (b (Sum.inr i))) (S z) (b (Sum.inr i)) :=
      ((LinearMap.toContinuousLinearMap (b.coord (Sum.inr i))).hasFDerivAt.comp (S z)
        hVd.hasFDerivAt).hasLineDerivAt (b (Sum.inr i))
    have hVf_eq : lineDeriv ℝ (fun y ↦ b.repr (V y) (Sum.inr i)) (S z) (b (Sum.inr i)) =
        (((LinearMap.toContinuousLinearMap (b.coord (Sum.inr i))) ∘L fderiv ℝ (⇑V) (S z))
          (b (Sum.inr i))) := hVf.lineDeriv
    rw [(hWf.hasLineDerivAt (b (Sum.inr i))).lineDeriv, hVf_eq]
    simp only [b, prodBasis_inr, ContinuousLinearMap.comp_apply,
      LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, WithLp.sndL_apply,
      ContinuousLinearEquiv.coe_coe, graphFlatteningL_apply, WithLp.toLp_fst, WithLp.toLp_snd,
      neg_apply, sub_neg_eq_add, zero_add]
    have harg : WithLp.toLp 2 (fderiv ℝ φ z.snd (bE i), bE i) =
        WithLp.toLp 2 ((0 : ℝ), bE i) + fderiv ℝ φ z.snd (bE i) • WithLp.toLp 2 ((1 : ℝ), 0) :=
      (WithLp.ext_iff 2).2 (by simp)
    rw [harg, map_add, map_smul, WithLp.add_snd, WithLp.smul_snd, map_add, Finsupp.coe_add,
      Pi.add_apply, map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, prodBasis_repr_inr]
  rw [h_inl]
  simp_rw [h_inr, Finset.sum_add_distrib]
  have hcancel : ∑ i : Fin (finrank ℝ E),
      fderiv ℝ φ z.snd (bE i) *
        bE.repr ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) i =
      fderiv ℝ φ z.snd ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd) := by
    have hrep := bE.sum_repr ((fderiv ℝ (V : _ → _) (S z) (WithLp.toLp 2 (1, 0))).snd)
    conv_rhs => rw [← hrep, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rw [hcancel]; ring

variable [MeasurableSpace E] [BorelSpace E]

/-- Exact divergence identity on the strict epigraph of a smooth height function `φ : E → ℝ`. -/
private lemma integral_normalEpigraph_divergenceCLM_eq_of_contDiff {φ : E → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    ∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x =
      ∫ y : E, ⟪V (normalGraphEmbedding φ y), WithLp.toLp 2 ((-1 : ℝ), ∇ φ y)⟫_ℝ := by
  let S := (graphFlattening φ hφ.continuous).symm
  obtain ⟨W, hW_apply, hWdiv⟩ := divergenceCLM_shear_exists hφ V
  have hpre : S ⁻¹' (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))) =
      (normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) := by
    ext z; simp [S, mem_normalHalfSpace, mem_normalEpigraph]
  have hmp := measurePreserving_graphFlattening_symm φ hφ.continuous
  have hint_eq : ∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x =
      ∫ z in normalHalfSpace (E := E) 0, divergenceCLM W z := by
    rw [← hmp.setIntegral_preimage_emb S.measurableEmbedding _
        (normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))), hpre]
    exact setIntegral_congr_fun (normalHalfSpace (E := E) 0).isOpen.measurableSet fun z _ ↦
      (hWdiv z).symm
  let bE := (stdOrthonormalBasis ℝ E).toBasis
  let b := prodBasis bE
  have hW_div_sum : ∫ z in normalHalfSpace (E := E) 0, divergenceCLM W z =
      - ∫ y : E, (W (WithLp.toLp 2 (0, y))).fst := by
    have hsum : (fun z ↦ divergenceCLM W z) = fun z ↦
        lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) +
          ∑ i : Fin (finrank ℝ E),
            lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) := by
      ext z
      rw [divergenceCLM_apply_eq_sum b W z, Fintype.sum_sum_type, Finset.univ_unique,
        Finset.sum_singleton]
    have hcd (j : Unit ⊕ Fin (finrank ℝ E)) : ContDiff ℝ 1 (fun y ↦ b.repr (W y) j) :=
      ((LinearMap.toContinuousLinearMap (b.coord j)).contDiff.comp W.contDiff).of_le (by simp)
    have hcs (j : Unit ⊕ Fin (finrank ℝ E)) : HasCompactSupport (fun y ↦ b.repr (W y) j) :=
      W.hasCompactSupport.comp_left (g := fun y : WithLp 2 (ℝ × E) ↦ b.repr y j)
        (by rw [map_zero, Finsupp.coe_zero, Pi.zero_apply])
    have hld (j : Unit ⊕ Fin (finrank ℝ E)) (z : WithLp 2 (ℝ × E)) :
        lineDeriv ℝ (fun y ↦ b.repr (W y) j) z (b j) =
          fderiv ℝ (fun y ↦ b.repr (W y) j) z (b j) :=
      ((hcd j).differentiable one_ne_zero z).lineDeriv_eq_fderiv
    have hint (j : Unit ⊕ Fin (finrank ℝ E)) :
        IntegrableOn (fun z ↦ lineDeriv ℝ (fun y ↦ b.repr (W y) j) z (b j))
          (normalHalfSpace (E := E) 0) := by
      simp_rw [hld j]
      exact ((((hcd j).continuous_fderiv one_ne_zero).clm_apply
        continuous_const).integrable_of_hasCompactSupport
        (((hcs j).fderiv ℝ).comp_left (g := fun A : _ →L[ℝ] ℝ ↦ A (b j)) rfl)).integrableOn
    rw [integral_congr_ae (ae_of_all _ fun z ↦ congrFun hsum z),
      integral_add (hint _) (integrable_finsetSum _ fun i _ ↦ hint _),
      integral_finsetSum _ fun i _ ↦ hint _]
    have h1 : ∫ z in normalHalfSpace (E := E) 0,
          lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inl ())) z (b (Sum.inl ())) =
        - ∫ y : E, (W (WithLp.toLp 2 (0, y))).fst := by
      simp_rw [hld (Sum.inl ())]
      rw [setIntegral_normalHalfSpace_fderiv_apply (hcd _) (hcs _) 0 _,
        show b (Sum.inl ()) = WithLp.toLp 2 ((1 : ℝ), (0 : E)) from prodBasis_inl bE,
        WithLp.toLp_fst, one_mul]
      simp_rw [b, prodBasis_repr_inl]
    have h2 (i : Fin (finrank ℝ E)) : ∫ z in normalHalfSpace (E := E) 0,
          lineDeriv ℝ (fun y ↦ b.repr (W y) (Sum.inr i)) z (b (Sum.inr i)) = 0 := by
      simp_rw [hld (Sum.inr i)]
      rw [setIntegral_normalHalfSpace_fderiv_apply (hcd _) (hcs _) 0 _,
        show b (Sum.inr i) = WithLp.toLp 2 ((0 : ℝ), bE i) from prodBasis_inr bE i,
        WithLp.toLp_fst, zero_mul, neg_zero]
    simp only [h1, h2, Finset.sum_const_zero, add_zero]
  rw [hint_eq, hW_div_sum, ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hS0 : S (WithLp.toLp 2 (0, y)) = normalGraphEmbedding φ y := by
    apply (WithLp.ext_iff 2).2
    exact Prod.ext (by simp [S]) (by simp [S])
  rw [hW_apply, WithLp.toLp_fst, hS0, WithLp.prod_inner_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    RCLike.inner_apply, starRingEnd_apply, star_trivial, real_inner_comm, inner_gradient_left]
  change -((V (normalGraphEmbedding φ y)).fst -
      fderiv ℝ φ y (V (normalGraphEmbedding φ y)).snd) =
    -1 * (V (normalGraphEmbedding φ y)).fst + fderiv ℝ φ y (V (normalGraphEmbedding φ y)).snd
  ring

private lemma ae_tendsto_gradient_normed_convolution {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) :
    let ρ := fun n : ℕ ↦ ContDiffBump.shrinking (c := (0 : E)) one_pos n
    let φn : ℕ → E → ℝ :=
      fun n ↦ ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
    ∀ᵐ y ∂(volume : Measure E), Tendsto (fun n ↦ ∇ (φn n) y) atTop (𝓝 (∇ φ y)) := by
  intro ρ φn
  let bE := stdOrthonormalBasis ℝ E
  have hratio : ∀ᶠ n in atTop, (ρ n).rOut ≤ 2 * (ρ n).rIn :=
    Eventually.of_forall fun n ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos n).le
  have hcomp := ae_all_iff.2 fun i : Fin (finrank ℝ E) ↦
    _root_.LipschitzWith.ae_tendsto_fderiv_normed_convolution_apply hφ (μ := (volume : Measure E))
      (ContDiffBump.tendsto_rOut_shrinking one_pos) hratio (bE i)
  filter_upwards [hcomp, hφ.ae_differentiableAt (μ := volume)] with y hy hdiff
  have hgrad_rep (g : E → ℝ) : ∇ g y = ∑ i : Fin (finrank ℝ E), fderiv ℝ g y (bE i) • bE i := by
    conv_lhs => rw [← bE.sum_repr' (∇ g y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_gradient_left]
  simp_rw [hgrad_rep]
  have hsum_t (s : Finset (Fin (finrank ℝ E))) :
      Tendsto (fun n ↦ ∑ i ∈ s, fderiv ℝ (φn n) y (bE i) • bE i) atTop
        (𝓝 (∑ i ∈ s, fderiv ℝ φ y (bE i) • bE i)) := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have hlim : Tendsto (fun n ↦ fderiv ℝ (φn n) y (bE a)) atTop (𝓝 (fderiv ℝ φ y (bE a))) := by
        simpa [(hdiff.hasFDerivAt.hasLineDerivAt (bE a)).lineDeriv] using hy a
      exact (hlim.smul_const (bE a)).add ih
  exact hsum_t Finset.univ

private lemma aestronglyMeasurable_graphUnitNormal {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) :
    AEStronglyMeasurable (graphUnitNormal φ)
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (normalGraphEmbedding φ '' univ)) := by
  let ρ := fun n : ℕ ↦ ContDiffBump.shrinking (c := (0 : E)) one_pos n
  let φn : ℕ → E → ℝ := fun n ↦ ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hφn_cd (n : ℕ) : ContDiff ℝ ∞ (φn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hφ.continuous.locallyIntegrable
  have hcont_n (n : ℕ) : Continuous (graphUnitNormal (φn n)) := by
    have hdf : Continuous (fun z : WithLp 2 (ℝ × E) ↦ fderiv ℝ (φn n) z.snd) :=
      ((hφn_cd n).continuous_fderiv (by simp)).comp (WithLp.sndL 2 ℝ ℝ E).continuous
    have hgr : Continuous (fun z : WithLp 2 (ℝ × E) ↦ ∇ (φn n) z.snd) :=
      (InnerProductSpace.toDual ℝ E).symm.continuous.comp hdf
    have hsc : Continuous (fun z : WithLp 2 (ℝ × E) ↦
        (Real.sqrt (1 + ‖fderiv ℝ (φn n) z.snd‖ ^ 2))⁻¹) :=
      ((continuous_const.add (hdf.norm.pow 2)).sqrt).inv₀
        fun z ↦ (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'
    have hvec : Continuous (fun z : WithLp 2 (ℝ × E) ↦
        WithLp.toLp 2 ((-1 : ℝ), ∇ (φn n) z.snd)) :=
      (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
        (continuous_const.prodMk hgr)
    exact hsc.smul hvec
  obtain ⟨N, hNd, hNmeas, hNnull⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (ae_tendsto_gradient_normed_convolution hφ))
  have himg_null : μHE[finrank ℝ E] (normalGraphEmbedding φ '' N) = 0 :=
    (hφ.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff N).2 hNnull
  have hmeas_img : MeasurableSet (normalGraphEmbedding φ '' univ) := by
    rw [image_univ]; exact hφ.continuous.isClosed_range_normalGraphEmbedding.measurableSet
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n ↦ (hcont_n n).aestronglyMeasurable) ?_
  rw [ae_restrict_iff' hmeas_img]
  have hae_not_N : ∀ᵐ z ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))),
      z ∉ normalGraphEmbedding φ '' N := compl_mem_ae_iff.2 himg_null
  filter_upwards [hae_not_N] with z hzN ⟨y, _, hyz⟩
  subst hyz
  have hy_not_N : y ∉ N := fun hyN ↦ hzN ⟨y, hyN, rfl⟩
  have hy_lim : Tendsto (fun n ↦ ∇ (φn n) y) atTop (𝓝 (∇ φ y)) :=
    of_not_not fun h ↦ hy_not_N (hNd h)
  have hnorm_lim : Tendsto (fun n ↦ ‖fderiv ℝ (φn n) y‖) atTop (𝓝 ‖fderiv ℝ φ y‖) := by
    simp_rw [← norm_gradient_eq_norm_fderiv]
    exact hy_lim.norm
  have hsc_lim : Tendsto (fun n ↦ (Real.sqrt (1 + ‖fderiv ℝ (φn n) y‖ ^ 2))⁻¹) atTop
      (𝓝 ((Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2))⁻¹)) :=
    ((tendsto_const_nhds.add (hnorm_lim.pow 2)).sqrt).inv₀
      (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (sq_nonneg _))).ne'
  have hvec_lim : Tendsto (fun n ↦ (WithLp.toLp 2 ((-1 : ℝ), ∇ (φn n) y) : WithLp 2 (ℝ × E)))
      atTop (𝓝 (WithLp.toLp 2 ((-1 : ℝ), ∇ φ y))) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
      (tendsto_const_nhds.prodMk_nhds hy_lim)
  simpa only [graphUnitNormal_def, normalGraphEmbedding_snd] using hsc_lim.smul hvec_lim

/-- **Exact Gauss–Green divergence identity on a Lipschitz epigraph.** For every globally
`K`-Lipschitz height function `φ : E → ℝ` and every test vector field
`V : 𝓓(⊤, WithLp 2 (ℝ × E))`, the integral of `divergenceCLM V` over `normalEpigraph φ` equals the
surface integral of `⟪V z, graphUnitNormal φ z⟫_ℝ` over the graph of `φ` with respect to
`μHE[finrank ℝ E]`. -/
theorem integral_normalEpigraph_divergenceCLM_eq {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) (V : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    ∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x =
      ∫ z in normalGraphEmbedding φ '' univ, ⟪V z, graphUnitNormal φ z⟫_ℝ ∂μHE[finrank ℝ E] := by
  let ρ := fun n : ℕ ↦ ContDiffBump.shrinking (c := (0 : E)) one_pos n
  let φn : ℕ → E → ℝ := fun n ↦ ((ρ n).normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hφn_cd (n : ℕ) : ContDiff ℝ ∞ (φn n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hφ.continuous.locallyIntegrable
  have hφn_lip (n : ℕ) : LipschitzWith K (φn n) := hφ.normed_convolution (ρ n)
  have heq_n (n : ℕ) :
      ∫ x in normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩, divergenceCLM V x =
        ∫ y : E, ⟪V (normalGraphEmbedding (φn n) y), WithLp.toLp 2 ((-1 : ℝ), ∇ (φn n) y)⟫_ℝ :=
    integral_normalEpigraph_divergenceCLM_eq_of_contDiff (hφn_cd n) V
  have hunif : TendstoUniformly φn φ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (ContDiffBump.tendsto_rOut_shrinking one_pos)
      hφ.uniformContinuous
  have hgraph_null : volume {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} = 0 := by
    have hmp := measurePreserving_graphFlattening φ hφ.continuous
    have hs : NullMeasurableSet {x : WithLp 2 (ℝ × E) | x.fst = 0} volume :=
      (isClosed_eq (WithLp.fstL 2 ℝ ℝ E).continuous continuous_const).nullMeasurableSet
    have hpre : (graphFlattening φ hφ.continuous) ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst = 0} =
        {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} := by ext x; simp [sub_eq_zero]
    rw [← hpre, hmp.measure_preimage hs,
      ← (WithLp.volume_preserving_toLp ℝ E).measure_preimage hs,
      show WithLp.toLp 2 ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst = 0} = {0} ×ˢ (univ : Set E) by
        ext ⟨a, y⟩; simp,
      Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hLHS : Tendsto (fun n ↦ ∫ x in normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩,
        divergenceCLM V x)
      atTop (𝓝 (∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x)) := by
    simp_rw [← integral_indicator (normalEpigraph _).isOpen.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖divergenceCLM V x‖)
      (fun n ↦ ((divergenceCLM V).continuous.aestronglyMeasurable.indicator
        (normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩).isOpen.measurableSet))
      ((divergenceCLM V).continuous.integrable_of_hasCompactSupport
        (divergenceCLM V).hasCompactSupport).norm
      (fun n ↦ ae_of_all _ fun x ↦ ?_) ?_
    · by_cases hx : x ∈ normalEpigraph ⟨φn n, (hφn_cd n).continuous⟩ <;> simp [hx]
    · filter_upwards [compl_mem_ae_iff.2 hgraph_null] with x (hne : x.fst ≠ φ x.snd)
      have hlim := hunif.tendsto_at x.snd
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [indicator_of_notMem fun h ↦ hlt.not_gt ((mem_normalEpigraph _ _).1 h)]
        refine tendsto_const_nhds.congr' ((hlim.eventually (eventually_gt_nhds hlt)).mono
          fun n hn ↦ ?_)
        dsimp only
        rw [indicator_of_notMem fun h ↦ hn.not_gt ((mem_normalEpigraph _ _).1 h)]
      · rw [indicator_of_mem ((mem_normalEpigraph _ _).2 hgt)]
        refine tendsto_const_nhds.congr' ((hlim.eventually (eventually_lt_nhds hgt)).mono
          fun n hn ↦ ?_)
        dsimp only
        rw [indicator_of_mem ((mem_normalEpigraph _ _).2 hn)]
  obtain ⟨R, _, hRV⟩ : ∃ R > 0, tsupport V ⊆ ball 0 R := by
    obtain ⟨R, hR⟩ := V.hasCompactSupport.isBounded.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (ball_subset_ball (le_max_left _ _))⟩
  obtain ⟨M, hM⟩ := V.hasCompactSupport.norm.exists_bound_of_continuous V.continuous.norm
  have hM_nn : 0 ≤ M := (norm_nonneg (V 0)).trans (by simpa using hM 0)
  have hRHS_dom : Integrable (fun y : E ↦
      (ball (0 : E) R).indicator (fun _ ↦ M * Real.sqrt (1 + (K : ℝ) ^ 2)) y) :=
    (integrableOn_const (hs := measure_ball_lt_top.ne)).integrable_indicator measurableSet_ball
  have hRHS : Tendsto (fun n ↦
        ∫ y : E, ⟪V (normalGraphEmbedding (φn n) y), WithLp.toLp 2 ((-1 : ℝ), ∇ (φn n) y)⟫_ℝ)
      atTop (𝓝 (∫ y : E, ⟪V (normalGraphEmbedding φ y), WithLp.toLp 2 ((-1 : ℝ), ∇ φ y)⟫_ℝ)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y : E ↦ (ball (0 : E) R).indicator (fun _ ↦ M * Real.sqrt (1 + (K : ℝ) ^ 2)) y)
      (fun n ↦ ?_) hRHS_dom (fun n ↦ ae_of_all _ fun y ↦ ?_) ?_
    · have hc1 : Continuous (fun y : E ↦ V (normalGraphEmbedding (φn n) y)) :=
        V.continuous.comp (continuous_normalGraphEmbedding (hφn_cd n).continuous)
      have hc2 : Continuous (fun y : E ↦ (WithLp.toLp 2 ((-1 : ℝ), ∇ (φn n) y) :
          WithLp 2 (ℝ × E))) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
          (continuous_const.prodMk ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
            ((hφn_cd n).continuous_fderiv (by simp))))
      exact (hc1.inner hc2).aestronglyMeasurable
    · by_cases hy : y ∈ ball (0 : E) R
      · rw [indicator_of_mem hy, Real.norm_eq_abs]
        have hK : ‖fderiv ℝ (φn n) y‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ (hφn_lip n)
        have hvec : ‖(WithLp.toLp 2 ((-1 : ℝ), ∇ (φn n) y) : WithLp 2 (ℝ × E))‖ ≤
            Real.sqrt (1 + (K : ℝ) ^ 2) := by
          rw [WithLp.prod_norm_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, norm_neg, norm_one,
            one_pow, norm_gradient_eq_norm_fderiv]
          exact Real.sqrt_le_sqrt (by gcongr)
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul (by simpa using hM _) hvec (norm_nonneg _) hM_nn)
      · have hnot : normalGraphEmbedding (φn n) y ∉ tsupport V := fun h ↦ hy <| by
          have hb := (WithLp.norm_snd_le (x := normalGraphEmbedding (φn n) y)).trans_lt
            (mem_ball_zero_iff.1 (hRV h))
          rw [normalGraphEmbedding_snd] at hb
          exact mem_ball_zero_iff.2 hb
        rw [indicator_of_notMem hy, image_eq_zero_of_notMem_tsupport hnot]; simp
    · filter_upwards [ae_tendsto_gradient_normed_convolution hφ] with y hy
      have hVlim : Tendsto (fun n ↦ V (normalGraphEmbedding (φn n) y)) atTop
          (𝓝 (V (normalGraphEmbedding φ y))) := by
        refine (V.continuous.tendsto _).comp ?_
        have heq1 : (fun n ↦ normalGraphEmbedding (φn n) y) =
            fun n ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φn n y, y) :=
          funext fun n ↦ (WithLp.ext_iff 2).2
            (Prod.ext (normalGraphEmbedding_fst _ _) (normalGraphEmbedding_snd _ _))
        have heq2 : normalGraphEmbedding φ y =
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y) :=
          (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst _ _)
            (normalGraphEmbedding_snd _ _))
        rw [heq1, heq2]
        exact ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
          ((hunif.tendsto_at y).prodMk_nhds tendsto_const_nhds)
      have hWlim : Tendsto (fun n ↦ (WithLp.toLp 2 ((-1 : ℝ), ∇ (φn n) y) : WithLp 2 (ℝ × E)))
          atTop (𝓝 (WithLp.toLp 2 ((-1 : ℝ), ∇ φ y))) :=
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.tendsto _).comp
          (tendsto_const_nhds.prodMk_nhds hy)
      exact hVlim.inner hWlim
  have heq_param : ∫ x in normalEpigraph ⟨φ, hφ.continuous⟩, divergenceCLM V x =
      ∫ y : E, ⟪V (normalGraphEmbedding φ y), WithLp.toLp 2 ((-1 : ℝ), ∇ φ y)⟫_ℝ :=
    tendsto_nhds_unique hLHS (hRHS.congr fun n ↦ (heq_n n).symm)
  rw [heq_param]
  obtain ⟨N, hNd, hNmeas, hNnull⟩ := exists_measurable_superset_of_null
    (ae_iff.1 (hφ.ae_differentiableAt (μ := volume)))
  let s₀ : Set E := Nᶜ
  have hs₀ : MeasurableSet s₀ := hNmeas.compl
  have hs₀_diff : ∀ y ∈ s₀, DifferentiableAt ℝ φ y := fun y hy ↦ of_not_not fun hnd ↦ hy (hNd hnd)
  have himg_null : μHE[finrank ℝ E] (normalGraphEmbedding φ '' N) = 0 :=
    (hφ.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff N).2 hNnull
  have himg_union : normalGraphEmbedding φ '' univ =
      normalGraphEmbedding φ '' s₀ ∪ normalGraphEmbedding φ '' N := by
    rw [← image_union, compl_union_self]
  symm
  rw [himg_union,
    Measure.restrict_congr_set (union_ae_eq_left_of_ae_eq_empty (ae_eq_empty.2 himg_null)),
    integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul hs₀ hs₀_diff,
    setIntegral_eq_integral_of_ae_compl_eq_zero (by
      filter_upwards [compl_mem_ae_iff.2 hNnull] with y hy hy'
      exact absurd hy hy')]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  have hpos : 0 < Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) := Real.sqrt_pos.2 (by positivity)
  rw [smul_eq_mul, graphUnitNormal_def, normalGraphEmbedding_snd, inner_smul_right,
    ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]

end BasisAndSmooth

end EpigraphDivergenceIdentity

/-! ### 2. Full Hausdorff measure of the reduced boundary on bounded Lipschitz domains -/

section ReducedBoundaryFullness

section ModelSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` has finite De Giorgi perimeter in the
whole space (`perimeter volume ⊤ Ω < ∞`). -/
theorem perimeter_lt_top_of_isLipschitzDomainWith {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    perimeter volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) < (∞ : ℝ≥0∞) := by
  let _ : IsFiniteMeasure ((volume : Measure (WithLp 2 (ℝ × E))).restrict (Ω : Set _)) :=
    isFiniteMeasure_restrict.2 hb.measure_lt_top.ne
  let u : W1p volume Ω 1 := W1p.const 1
  have hbv := memBV_indicator_w1p ENNReal.one_ne_top hΩ hb u
  have hu_ae : W1p.value u =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))] fun _ ↦ (1 : ℝ) := by
    rw [W1p.value_const]; exact Lp.coeFn_const _ _ _
  have hae : (Ω : Set (WithLp 2 (ℝ × E))).indicator (W1p.value u) =ᵐ[volume]
      (Ω : Set (WithLp 2 (ℝ × E))).indicator (1 : WithLp 2 (ℝ × E) → ℝ) :=
    (ae_eq_restrict_iff_indicator_ae_eq Ω.isOpen.measurableSet).1 hu_ae
  rw [perimeter_def, totalVariationOn_congr_ae (ae_restrict_of_ae hae.symm)]
  exact hbv.totalVariationOn_lt_top

/-- Every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)` has locally finite perimeter on `⊤`. -/
theorem hasLocallyFinitePerimeterOn_of_isLipschitzDomainWith
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) :=
  HasLocallyFinitePerimeterOn.of_perimeter_ne_top
    (Ω.isOpen.measurableSet.nullMeasurableSet.mono Measure.restrict_le_self)
    (perimeter_lt_top_of_isLipschitzDomainWith hΩ hb).ne

private lemma tsupport_divergenceCLM_subset {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {U : Opens F} (Φ : 𝓓(U, F)) :
    tsupport (divergenceCLM Φ) ⊆ tsupport Φ := by
  have hcoe : (divergenceCLM Φ : F → ℝ) =
      fun x ↦ TauCeti.traceCLM ℝ F (fderiv ℝ (Φ : F → F) x) := by
    ext x; simp [divergenceCLM_apply]
  rw [hcoe]
  exact (tsupport_comp_subset (map_zero _) _).trans (tsupport_fderiv_subset ℝ)

private lemma chart_patch_measure_lt_top {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) :
    μHE[finrank ℝ E] (frontier Ω ∩ e ⁻¹' normalCylinder a b) < (∞ : ℝ≥0∞) := by
  refine hc.euclideanHausdorffMeasure_frontier_inter_le.trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top) ?_)
  have hball : normalGraphEmbedding φ ⁻¹' normalCylinder a b ⊆ ball (0 : E) b := fun y hy ↦ by
    rw [mem_preimage, mem_normalCylinder] at hy
    simpa [mem_ball, dist_zero_right] using hy.2.2
  exact (measure_mono hball).trans_lt measure_ball_lt_top

private lemma aestronglyMeasurable_chartUnitNormal {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) :
    AEStronglyMeasurable (fun y ↦ e.linearIsometryEquiv.symm (graphUnitNormal φ (e y)))
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
        (frontier Ω ∩ e ⁻¹' normalCylinder a b)) := by
  let F_patch := frontier Ω ∩ e ⁻¹' normalCylinder a b
  have hsub_graph : e '' F_patch ⊆ normalGraphEmbedding φ '' univ := by
    dsimp only [F_patch]
    rw [← hc.image_boundaryParametrization, image_image]
    simp only [e.apply_symm_apply]
    exact image_mono (subset_univ _)
  have haesm_img : AEStronglyMeasurable (graphUnitNormal φ)
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (e '' F_patch)) :=
    (aestronglyMeasurable_graphUnitNormal hc.lipschitzWith).mono_set hsub_graph
  have hmpH := e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ E)
  have hemb_iso : MeasurableEmbedding (⇑e.toIsometryEquiv) :=
    e.toIsometryEquiv.toHomeomorph.measurableEmbedding
  have hmp_res : MeasurePreserving (⇑e.toIsometryEquiv)
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict F_patch)
      ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict (e '' F_patch)) := by
    have hr := hmpH.restrict_preimage_emb hemb_iso (e '' F_patch)
    rwa [AffineIsometryEquiv.coe_toIsometryEquiv, preimage_image_eq _ e.injective] at hr
  exact e.linearIsometryEquiv.symm.continuous.comp_aestronglyMeasurable
    (haesm_img.comp_quasiMeasurePreserving hmp_res.quasiMeasurePreserving)

/-- Pointwise Euclidean norm bound `‖outerNormalBorel volume U s y‖ ≤ 1`. -/
theorem norm_outerNormalBorel_le_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    {U : Opens F} {s : Set F} (y : F) :
    ‖outerNormalBorel volume U s y‖ ≤ 1 := by
  by_cases hy : y ∈ reducedBoundary volume U s
  · rw [outerNormalBorel_of_mem hy, norm_outerNormal hy]
  · rw [outerNormalBorel_of_notMem hy, norm_zero]; exact zero_le_one

private lemma chart_patch_wayA {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (Φ' : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)))
    (hts : tsupport Φ' ⊆ e ⁻¹' normalCylinder a b) :
    ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM Φ' y =
      ∫ y in frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b,
        ⟪Φ' y, e.linearIsometryEquiv.symm (graphUnitNormal φ (e y))⟫_ℝ ∂μHE[finrank ℝ E] := by
  let F_patch := frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  have hts_div : tsupport (divergenceCLM Φ') ⊆ e ⁻¹' normalCylinder a b :=
    (tsupport_divergenceCLM_subset Φ').trans hts
  have hφ_lip := hc.lipschitzWith
  have hset_eq : (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b =
      (e ⁻¹' (normalEpigraph ⟨φ, hφ_lip.continuous⟩ : Set (WithLp 2 (ℝ × E)))) ∩
        e ⁻¹' normalCylinder a b := by
    ext y
    have hchart_mem := hc.toIsLipschitzChart.image_inter_normalCylinder
    constructor
    · rintro ⟨hyΩ, hyC⟩
      have hey : e y ∈ e '' (Ω : Set _) ∩ normalCylinder a b := ⟨⟨y, hyΩ, rfl⟩, hyC⟩
      rw [hchart_mem] at hey
      exact ⟨(mem_normalEpigraph _ _).2 hey.1, hyC⟩
    · rintro ⟨hyE, hyC⟩
      have hey : e y ∈ {z : WithLp 2 (ℝ × E) | φ z.snd < z.fst} ∩ normalCylinder a b :=
        ⟨(mem_normalEpigraph _ _).1 hyE, hyC⟩
      rw [← hchart_mem] at hey
      obtain ⟨⟨z, hzΩ, hze⟩, -⟩ := hey
      exact ⟨e.injective hze ▸ hzΩ, hyC⟩
  have hΦ'_zero : ∀ y ∉ e ⁻¹' normalCylinder a b, divergenceCLM Φ' y = 0 := fun y hy ↦
    image_eq_zero_of_notMem_tsupport fun h ↦ hy (hts_div h)
  let L_symm : WithLp 2 (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
    e.linearIsometryEquiv.toContinuousLinearEquiv.symm.toContinuousLinearMap
  have hsym_eq : ⇑e.symm = fun z ↦ L_symm z + e.symm 0 :=
    funext fun z ↦ e.injective <| by
      change e (e.symm z) = e (e.linearIsometryEquiv.symm z +ᵥ e.symm 0)
      rw [AffineIsometryEquiv.map_vadd, e.apply_symm_apply, e.apply_symm_apply,
        LinearIsometryEquiv.apply_symm_apply, vadd_eq_add, add_zero]
  have hsym_cd : ContDiff ℝ ∞ (⇑e.symm) := by rw [hsym_eq]; exact L_symm.contDiff.add contDiff_const
  let Vx : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) :=
    ⟨fun z ↦ e.linearIsometryEquiv (Φ' (e.symm z)),
      e.linearIsometryEquiv.contDiff.comp (Φ'.contDiff.comp hsym_cd),
      (Φ'.hasCompactSupport.comp_isClosedEmbedding
        e.symm.isometry.isClosedEmbedding).comp_left (map_zero _),
      fun _ _ ↦ trivial⟩
  have hVx_div (y : WithLp 2 (ℝ × E)) : divergenceCLM Vx (e y) = divergenceCLM Φ' y := by
    have hfd : fderiv ℝ (⇑Vx) (e y) =
        e.linearIsometryEquiv.toContinuousLinearEquiv.toContinuousLinearMap ∘L
          fderiv ℝ (⇑Φ') y ∘L L_symm := by
      have hsym := L_symm.hasFDerivAt.add_const (e.symm 0) (x := e y)
      rw [← hsym_eq] at hsym
      have hux := (Φ'.contDiff.differentiable (by simp) y).hasFDerivAt
      rw [← e.symm_apply_apply y] at hux
      have h1 := hux.comp (e y) hsym
      rw [e.symm_apply_apply y] at h1
      exact (e.linearIsometryEquiv.hasFDerivAt.comp (e y) h1).fderiv
    rw [divergenceCLM_apply, divergenceCLM_apply, hfd]
    simpa only [traceCLM_apply] using
      e.linearIsometryEquiv.toContinuousLinearEquiv.traceCLM_comp_comp_symm (fderiv ℝ (⇑Φ') y)
  have hemb_e : MeasurableEmbedding (⇑e) := e.toIsometryEquiv.toHomeomorph.measurableEmbedding
  have hrest (s : Set (WithLp 2 (ℝ × E))) (hms : MeasurableSet s) :
      ∫ y in s, divergenceCLM Φ' y = ∫ y in s ∩ e ⁻¹' normalCylinder a b, divergenceCLM Φ' y :=
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hms.nullMeasurableSet inter_subset_left
      (Eventually.of_forall fun y hy ↦ hΦ'_zero y fun hc' ↦ hy.2 ⟨hy.1, hc'⟩)
  have hint_trans : ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM Φ' y =
      ∫ z in normalEpigraph ⟨φ, hφ_lip.continuous⟩, divergenceCLM Vx z := by
    rw [hrest _ Ω.isOpen.measurableSet, hset_eq,
      ← hrest _ ((normalEpigraph ⟨φ, hφ_lip.continuous⟩).isOpen.preimage
        e.continuous).measurableSet,
      ← e.measurePreserving.setIntegral_preimage_emb hemb_e _
        (normalEpigraph ⟨φ, hφ_lip.continuous⟩ : Set (WithLp 2 (ℝ × E)))]
    exact setIntegral_congr_fun
      ((normalEpigraph _).isOpen.preimage e.continuous).measurableSet
      fun y _ ↦ (hVx_div y).symm
  rw [hint_trans, integral_normalEpigraph_divergenceCLM_eq hφ_lip Vx]
  have hVx_zero : ∀ z ∉ normalCylinder a b, Vx z = 0 := fun z hz ↦ by
    have hnt : e.symm z ∉ tsupport Φ' := fun h ↦ hz (by simpa using hts h)
    rw [show Vx z = e.linearIsometryEquiv (Φ' (e.symm z)) from rfl,
      image_eq_zero_of_notMem_tsupport hnt, map_zero]
  have hinter_eq : normalGraphEmbedding φ '' univ ∩ normalCylinder a b = e '' F_patch := by
    dsimp only [F_patch]
    rw [← hc.image_boundaryParametrization, image_image]
    simp only [e.apply_symm_apply]
    ext z
    constructor
    · rintro ⟨⟨y, -, rfl⟩, hzC⟩; exact ⟨y, by simpa using hzC, rfl⟩
    · rintro ⟨y, hyC, rfl⟩; exact ⟨⟨y, trivial, rfl⟩, by simpa using hyC⟩
  have hind_eq : (normalGraphEmbedding φ '' univ).indicator
        (fun z ↦ ⟪Vx z, graphUnitNormal φ z⟫_ℝ) =
      (e '' F_patch).indicator (fun z ↦ ⟪Vx z, graphUnitNormal φ z⟫_ℝ) := by
    ext z
    by_cases hz : z ∈ e '' F_patch
    · rw [indicator_of_mem (hinter_eq ▸ hz).1, indicator_of_mem hz]
    · rw [indicator_of_notMem hz]
      by_cases hzA : z ∈ normalGraphEmbedding φ '' univ
      · rw [indicator_of_mem hzA, hVx_zero z fun hc' ↦ hz (hinter_eq ▸ ⟨hzA, hc'⟩), inner_zero_left]
      · rw [indicator_of_notMem hzA]
  have hmeas_img : MeasurableSet (normalGraphEmbedding φ '' univ) := by
    rw [image_univ]; exact hφ_lip.continuous.isClosed_range_normalGraphEmbedding.measurableSet
  have hmeas_patch : MeasurableSet F_patch :=
    measurableSet_frontier_inter_preimage_normalCylinder _ e a b
  rw [← integral_indicator hmeas_img, hind_eq,
    integral_indicator (hemb_e.measurableSet_image.2 hmeas_patch)]
  have hmpH := e.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ E)
  have hemb_iso : MeasurableEmbedding (⇑e.toIsometryEquiv) :=
    e.toIsometryEquiv.toHomeomorph.measurableEmbedding
  have hpre_patch : e.toIsometryEquiv ⁻¹' (e '' F_patch) = F_patch := by
    rw [AffineIsometryEquiv.coe_toIsometryEquiv]
    exact preimage_image_eq _ e.injective
  rw [← hmpH.setIntegral_preimage_emb hemb_iso (fun z ↦ ⟪Vx z, graphUnitNormal φ z⟫_ℝ) _,
    hpre_patch]
  refine setIntegral_congr_fun hmeas_patch fun y _ ↦ ?_
  have hVxy : Vx (e.toIsometryEquiv y) = e.linearIsometryEquiv (Φ' y) := by
    change e.linearIsometryEquiv (Φ' (e.symm (e y))) = _
    rw [e.symm_apply_apply]
  rw [AffineIsometryEquiv.coe_toIsometryEquiv] at hVxy ⊢
  rw [hVxy, LinearIsometryEquiv.inner_map_eq_flip]

private lemma chart_patch_integral_eq {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))))
    (Φ' : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)))
    (hts : tsupport Φ' ⊆ e ⁻¹' normalCylinder a b) :
    ∫ y in frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b,
        ⟪Φ' y, e.linearIsometryEquiv.symm (graphUnitNormal φ (e y)) -
          outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y⟫_ℝ ∂μHE[finrank ℝ E] = 0 := by
  let F_patch := frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  have hwayA := chart_patch_wayA hc Φ' hts
  have hfin_dim : finrank ℝ (WithLp 2 (ℝ × E)) - 1 = finrank ℝ E := by
    rw [← (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.finrank_eq, finrank_prod, finrank_self]; omega
  have hwayB : ∫ y in (Ω : Set (WithLp 2 (ℝ × E))), divergenceCLM Φ' y =
      ∫ y in F_patch, ⟪Φ' y, outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y⟫_ℝ
        ∂μHE[finrank ℝ E] := by
    have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal
      (Φ'.contDiff.of_le (by simp)) Φ'.hasCompactSupport (subset_univ _)
    simp_rw [← divergenceCLM_apply Φ'] at hGG
    rw [hGG, hfin_dim]
    rw [← integral_indicator measurableSet_reducedBoundary_measurability,
      ← integral_indicator (measurableSet_frontier_inter_preimage_normalCylinder _ e a b)]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hyC : y ∈ e ⁻¹' normalCylinder a b
    · by_cases hyR : y ∈ reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E)))
      · have hyF : y ∈ F_patch := And.intro (reducedBoundary_subset_frontier hyR) hyC
        rw [indicator_of_mem hyR, indicator_of_mem hyF, outerNormalBorel_of_mem hyR]
      · rw [indicator_of_notMem hyR]
        by_cases hyF : y ∈ F_patch
        · rw [indicator_of_mem hyF, outerNormalBorel_of_notMem hyR, inner_zero_right]
        · rw [indicator_of_notMem hyF]
    · have h0 : Φ' y = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hyC (hts h)
      have hynotF : y ∉ F_patch := fun h ↦ hyC h.2
      rw [indicator_of_notMem hynotF]
      by_cases hyR : y ∈ reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E)))
      · rw [indicator_of_mem hyR, h0, inner_zero_left]
      · rw [indicator_of_notMem hyR]
  obtain ⟨C, hC⟩ := Φ'.hasCompactSupport.norm.exists_bound_of_continuous Φ'.continuous.norm
  let _ : IsFiniteMeasure ((μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict F_patch) :=
    isFiniteMeasure_restrict.2 (chart_patch_measure_lt_top hc).ne
  have hint1 : IntegrableOn
      (fun y ↦ ⟪Φ' y, e.linearIsometryEquiv.symm (graphUnitNormal φ (e y))⟫_ℝ)
      F_patch μHE[finrank ℝ E] :=
    Integrable.of_bound
      (Φ'.continuous.aestronglyMeasurable.inner (aestronglyMeasurable_chartUnitNormal hc)) C
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        rw [LinearIsometryEquiv.norm_map, norm_graphUnitNormal, mul_one]
        exact (le_abs_self _).trans (hC y))
  have hint2 : IntegrableOn
      (fun y ↦ ⟪Φ' y, outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y⟫_ℝ)
      F_patch μHE[finrank ℝ E] :=
    Integrable.of_bound
      (Φ'.continuous.aestronglyMeasurable.inner measurable_outerNormalBorel.aestronglyMeasurable) C
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _)
              (norm_outerNormalBorel_le_one y)).trans
            ((le_abs_self _).trans (hC y))))
  simp_rw [inner_sub_right]
  rw [integral_sub hint1 hint2, ← hwayA, hwayB, sub_self]

private lemma chart_patch_sdiff_null {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzChartWith L e φ a b)
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set (WithLp 2 (ℝ × E)))) :
    μHE[finrank ℝ E]
      ((frontier (Ω : Set (WithLp 2 (ℝ × E))) \
          reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E)))) ∩
        e ⁻¹' normalCylinder a b) = 0 := by
  let U_chart : Opens (WithLp 2 (ℝ × E)) :=
    ⟨e ⁻¹' normalCylinder a b, (isOpen_normalCylinder a b).preimage e.continuous⟩
  let F_patch := frontier (Ω : Set (WithLp 2 (ℝ × E))) ∩ e ⁻¹' normalCylinder a b
  let μF := (μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict F_patch
  let ρ : Measure U_chart := μF.comap Subtype.val
  have hemb_U : MeasurableEmbedding (Subtype.val : U_chart → WithLp 2 (ℝ × E)) :=
    MeasurableEmbedding.subtype_coe U_chart.isOpen.measurableSet
  have hmap_ρ : Measure.map (Subtype.val : U_chart → WithLp 2 (ℝ × E)) ρ = μF := by
    rw [hemb_U.map_comap, Subtype.range_coe, Measure.restrict_restrict U_chart.isOpen.measurableSet]
    have hinter : (U_chart : Set (WithLp 2 (ℝ × E))) ∩ F_patch = F_patch :=
      inter_eq_right.2 inter_subset_right
    rw [hinter]
  have hmp_U : MeasurePreserving (Subtype.val : U_chart → WithLp 2 (ℝ × E)) ρ μF :=
    ⟨measurable_subtype_coe, hmap_ρ⟩
  let _ : IsFiniteMeasure μF := isFiniteMeasure_restrict.2 (chart_patch_measure_lt_top hc).ne
  have hρ_univ : ρ univ < (∞ : ℝ≥0∞) :=
    (hemb_U.comap_apply μF univ).trans_lt (measure_lt_top μF _)
  let _ : IsFiniteMeasure ρ := ⟨hρ_univ⟩
  let hdiff : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun y ↦
    e.linearIsometryEquiv.symm (graphUnitNormal φ (e y)) -
      outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y
  have hint_ρ : Integrable (fun z : U_chart ↦ hdiff z.1) ρ := by
    refine Integrable.of_bound
      (((aestronglyMeasurable_chartUnitNormal hc).sub
          measurable_outerNormalBorel.aestronglyMeasurable).comp_quasiMeasurePreserving
        hmp_U.quasiMeasurePreserving) 2 (Eventually.of_forall fun z ↦ ?_)
    calc ‖hdiff z.1‖ ≤ ‖e.linearIsometryEquiv.symm (graphUnitNormal φ (e z.1))‖ +
          ‖outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) z.1‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
          rw [LinearIsometryEquiv.norm_map, norm_graphUnitNormal]
          linarith [norm_outerNormalBorel_le_one (U := ⊤) (s := (Ω : Set _)) z.1]
      _ = 2 := by ring
  have hae0 := ae_enorm_le_of_forall_enorm_integral_inner_le (k := 0) hint_ρ.locallyIntegrable
    measurable_const (by simp) fun U _ Φ _ _ ↦ by
      let Φ' : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E)) := monoCLM ℝ Φ
      have hΦ'_apply : (Φ' : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) = Φ := by
        ext y; simp [Φ', monoCLM_apply]
      have hts : tsupport Φ' ⊆ e ⁻¹' normalCylinder a b := hΦ'_apply ▸ Φ.tsupport_subset
      have heq_int : ∫ z : U_chart, ⟪Φ z, hdiff z.1⟫_ℝ ∂ρ = ∫ y in F_patch, ⟪Φ' y, hdiff y⟫_ℝ
          ∂μHE[finrank ℝ E] := by
        simpa [μF, hΦ'_apply] using hmp_U.integral_comp hemb_U (fun y ↦ ⟪Φ y, hdiff y⟫_ℝ)
      rw [heq_int, chart_patch_integral_eq hc hs Φ' hts]
      simp
  have hae_red_ρ : ∀ᵐ z : U_chart ∂ρ,
      z.1 ∈ reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) := by
    filter_upwards [hae0] with z hz
    by_contra hnot
    have h0 : hdiff z.1 = 0 := by simpa [sub_eq_zero] using hz
    have h1 : ‖hdiff z.1‖ = 1 := by
      simp only [hdiff, outerNormalBorel_of_notMem hnot, sub_zero, LinearIsometryEquiv.norm_map,
        norm_graphUnitNormal]
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  have hae_red_μF : ∀ᵐ y ∂μF, y ∈ reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) := by
    rw [← hmap_ρ]
    exact (ae_map_iff measurable_subtype_coe.aemeasurable
      measurableSet_reducedBoundary_measurability).2 hae_red_ρ
  have hzero : μF (reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))))ᶜ = 0 :=
    ae_iff.1 hae_red_μF
  rw [Measure.restrict_apply measurableSet_reducedBoundary_measurability.compl] at hzero
  simpa only [F_patch, sdiff_eq_compl_inter, inter_assoc, inter_left_comm, inter_comm] using hzero

/-- **Full Hausdorff measure of the reduced boundary on bounded model-space Lipschitz domains.**
For every bounded Lipschitz domain `Ω` in `WithLp 2 (ℝ × E)`, the topological frontier `frontier Ω`
and De Giorgi's reduced boundary `reducedBoundary volume ⊤ Ω` coincide up to `μHE[finrank ℝ E]`-null
sets. -/
theorem euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    μHE[finrank ℝ E]
      (frontier (Ω : Set (WithLp 2 (ℝ × E))) \
        reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E)))) = 0 := by
  have hs := hasLocallyFinitePerimeterOn_of_isLipschitzDomainWith hΩ hb
  obtain ⟨t, e, φ, a, b, hchart, hcover⟩ := hΩ.exists_finset_isLipschitzChartWith_cover hb
  have hsub : frontier (Ω : Set (WithLp 2 (ℝ × E))) \
        reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) ⊆
      ⋃ x ∈ t, (frontier (Ω : Set (WithLp 2 (ℝ × E))) \
          reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E)))) ∩
        e x ⁻¹' normalCylinder (a x) (b x) := fun y hy ↦ by
    obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hcover hy.1)
    exact mem_iUnion₂.2 ⟨x, hxt, hy, hyx⟩
  refine measure_mono_null hsub (measure_biUnion_null_iff t.countable_toSet |>.2 fun x hx ↦ ?_)
  exact chart_patch_sdiff_null (hchart x hx).2.2 hs

/-- On a bounded Lipschitz domain `Ω ⊆ WithLp 2 (ℝ × E)`, `outerNormalBorel volume ⊤ Ω` has unit
norm at `μHE[finrank ℝ E]`-almost every point of `frontier Ω`. -/
theorem ae_norm_outerNormalBorel_frontier_eq_one {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E)))) :
    ∀ᵐ y ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      ‖outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y‖ = 1 := by
  have h0 := euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero hΩ hb
  have hae : ∀ᵐ y ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier (Ω : Set (WithLp 2 (ℝ × E)))),
      y ∈ reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) := by
    rw [ae_iff, Measure.restrict_apply' isClosed_frontier.measurableSet]
    have hset : {y | y ∉ reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E)))} ∩
          frontier (Ω : Set (WithLp 2 (ℝ × E))) =
        frontier (Ω : Set (WithLp 2 (ℝ × E))) \
          reducedBoundary volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) := by
      ext y; simp [and_comm]
    rwa [hset]
  filter_upwards [hae] with y hy
  rw [outerNormalBorel_of_mem hy, norm_outerNormal hy]

end ModelSpace

section AffineEquivarianceAndAmbient

variable {F G E : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
  [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Pullback equivariance of `reducedBoundary volume ⊤` under an affine isometry equivalence. -/
theorem mem_reducedBoundary_top_preimage_affineIsometryEquiv (g : F ≃ᵃⁱ[ℝ] G) {s : Set G}
    {x : F} :
    x ∈ reducedBoundary volume ⊤ (g ⁻¹' s) ↔ g x ∈ reducedBoundary volume ⊤ s := by
  have hg_eq : ∀ y : F, g y = g.linearIsometryEquiv y + g 0 := fun y ↦ by
    have h := g.map_vadd 0 y
    simpa [vadd_eq_add] using h
  have hpre : g ⁻¹' s = g.linearIsometryEquiv ⁻¹' ((· + g 0) ⁻¹' s) := by
    ext y; change y ∈ g ⁻¹' s ↔ g.linearIsometryEquiv y + g 0 ∈ s; rw [← hg_eq]; rfl
  have htop1 : Opens.comap (g.linearIsometryEquiv : C(F, G)) (⊤ : Opens G) = ⊤ := by ext; rfl
  have htop2 : Opens.comap (ContinuousMap.addRight (g 0)) (⊤ : Opens G) = ⊤ := by ext; rfl
  have h1 := mem_reducedBoundary_preimage_lie g.linearIsometryEquiv
    g.linearIsometryEquiv.measurePreserving (Ω := ⊤) (s := (· + g 0) ⁻¹' s) (x := x)
  rw [htop1] at h1
  have h2 := mem_reducedBoundary_preimage_addRight (μ := volume) (g 0) (Ω := ⊤) (s := s)
    (x := g.linearIsometryEquiv x)
  rw [htop2, ← hg_eq] at h2
  rw [hpre, h1, h2]

/-- Pushforward equivariance of `reducedBoundary volume ⊤` under an affine isometry equivalence. -/
theorem mem_reducedBoundary_top_image_affineIsometryEquiv (g : F ≃ᵃⁱ[ℝ] G) {s : Set F} {x : F} :
    g x ∈ reducedBoundary volume ⊤ (g '' s) ↔ x ∈ reducedBoundary volume ⊤ s := by
  have h := (mem_reducedBoundary_top_preimage_affineIsometryEquiv g (s := g '' s) (x := x)).symm
  rwa [preimage_image_eq _ g.injective] at h

/-- Equivariance of `outerNormalBorel volume ⊤` under an affine isometry equivalence. -/
theorem outerNormalBorel_top_image_affineIsometryEquiv (g : F ≃ᵃⁱ[ℝ] G) (s : Set F) (x : F) :
    outerNormalBorel volume ⊤ (g '' s) (g x) =
      g.linearIsometryEquiv (outerNormalBorel volume ⊤ s x) := by
  have hg_eq : ∀ y : F, g y = g.linearIsometryEquiv y + g 0 := fun y ↦ by
    have h := g.map_vadd 0 y
    simpa [vadd_eq_add] using h
  have hpre : g.linearIsometryEquiv ⁻¹' ((· + g 0) ⁻¹' (g '' s)) = s := by
    ext y
    change g.linearIsometryEquiv y + g 0 ∈ g '' s ↔ y ∈ s
    rw [← hg_eq, g.injective.mem_set_image]
  have htop1 : Opens.comap (g.linearIsometryEquiv : C(F, G)) (⊤ : Opens G) = ⊤ := by ext; rfl
  have htop2 : Opens.comap (ContinuousMap.addRight (g 0)) (⊤ : Opens G) = ⊤ := by ext; rfl
  by_cases hx : x ∈ reducedBoundary volume ⊤ s
  · have hgx : g x ∈ reducedBoundary volume ⊤ (g '' s) :=
      (mem_reducedBoundary_top_image_affineIsometryEquiv g).2 hx
    have hgx' : g.linearIsometryEquiv x + g 0 ∈ reducedBoundary volume ⊤ (g '' s) := by
      rwa [← hg_eq]
    have h1 := outerNormal_preimage_addRight (μ := volume) (g 0) (Ω := ⊤) (s := g '' s) hgx'
    rw [htop2] at h1
    have hmem_add : g.linearIsometryEquiv x ∈
        reducedBoundary volume ⊤ ((· + g 0) ⁻¹' (g '' s)) := by
      have hm := (mem_reducedBoundary_preimage_addRight (μ := volume) (g 0)
        (Ω := ⊤) (s := g '' s) (x := g.linearIsometryEquiv x)).2 hgx'
      rwa [htop2] at hm
    have h2 := outerNormal_preimage_lie g.linearIsometryEquiv
      g.linearIsometryEquiv.measurePreserving (Ω := ⊤) (s := (· + g 0) ⁻¹' (g '' s)) hmem_add
    rw [htop1, hpre] at h2
    rw [outerNormalBorel_of_mem hgx, outerNormalBorel_of_mem hx, h2,
      LinearIsometryEquiv.apply_symm_apply, h1, ← hg_eq]
  · have hgx : g x ∉ reducedBoundary volume ⊤ (g '' s) :=
      mt (mem_reducedBoundary_top_image_affineIsometryEquiv g).1 hx
    rw [outerNormalBorel_of_notMem hgx, outerNormalBorel_of_notMem hx, map_zero]

/-- **Full Hausdorff measure of the reduced boundary on bounded Lipschitz domains in any
finite-dimensional real inner product space `F`.** -/
theorem euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero_of_isLipschitzDomain
    {Ω : Set F} (hΩ : Ω.IsLipschitzDomain E) (hb : IsBounded Ω) :
    μHE[finrank ℝ F - 1] (frontier Ω \ reducedBoundary volume ⊤ Ω) = 0 := by
  by_cases hne : (frontier Ω).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨L₀, hAt⟩ := Set.isLipschitzDomain_iff_forall_exists_isLipschitzDomainAtWith.1 hΩ x₀ hx₀
    obtain ⟨g, -, -, -, -, -⟩ := (Set.isLipschitzDomainAtWith_iff ..).1 hAt
    have hrank : finrank ℝ F - 1 = finrank ℝ E := by
      rw [g.linearIsometryEquiv.toLinearEquiv.finrank_eq,
        ← (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.finrank_eq, finrank_prod, finrank_self]
      omega
    have hb_img : IsBounded (g '' Ω) := g.lipschitzWith.isBounded_image hb
    have hLip_img : (g '' Ω).IsLipschitzDomain E := (Set.isLipschitzDomain_image_iff g).2 hΩ
    have hcpt_fr : IsCompact (frontier (g '' Ω)) :=
      isCompact_of_isClosed_isBounded isClosed_frontier
        (hb_img.closure.subset frontier_subset_closure)
    obtain ⟨L, hL⟩ := hLip_img.exists_isLipschitzDomainWith hcpt_fr
    let Ω_img : Opens (WithLp 2 (ℝ × E)) := ⟨g '' Ω, ((Set.isLipschitzDomainWith_iff ..).1 hL).1⟩
    have h0 := euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero (Ω := Ω_img) hL
      hb_img
    have hmpH := g.toIsometryEquiv.measurePreserving_euclideanHausdorffMeasure (finrank ℝ E)
    have hpre_eq : g.toIsometryEquiv ⁻¹'
        (frontier (Ω_img : Set _) \ reducedBoundary volume ⊤ (Ω_img : Set _)) =
        frontier Ω \ reducedBoundary volume ⊤ Ω := by
      ext x
      simp only [mem_preimage, Set.mem_sdiff, AffineIsometryEquiv.coe_toIsometryEquiv, Ω_img,
        Opens.coe_mk]
      have hfr : g x ∈ frontier (g '' Ω) ↔ x ∈ frontier Ω := by
        rw [← g.coe_toHomeomorph, ← g.toHomeomorph.image_frontier, g.coe_toHomeomorph,
          g.injective.mem_set_image]
      rw [hfr, mem_reducedBoundary_top_image_affineIsometryEquiv g]
    rw [hrank, ← hpre_eq,
      hmpH.measure_preimage (isClosed_frontier.measurableSet.diff
        measurableSet_reducedBoundary_measurability).nullMeasurableSet]
    exact h0
  · rw [not_nonempty_iff_eq_empty.1 hne, empty_sdiff, measure_empty]

end AffineEquivarianceAndAmbient

end ReducedBoundaryFullness

/-! ### 3. Exact Sobolev Gauss–Green integration by parts -/

section SobolevGaussGreen

/-- **General Sobolev `W^{1,p}` Gauss–Green integration by parts** (`1 ≤ p < ∞`) on an open set
`Ω ⊆ X` with locally finite perimeter, finite boundary `(dim X - 1)`-Hausdorff measure,
reduced-boundary fullness `μHE[k](∂Ω \ ∂*Ω) = 0`, and a bounded linear trace operator `T` agreeing
with pointwise restrictions on `𝓓(⊤, ℝ)`. -/
theorem sobolev_gaussGreen_of_trace {X : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
    [MeasurableSpace X] [BorelSpace X]
    {Ω : Opens X} {k : ℕ} (hk : finrank ℝ X - 1 = k)
    (hs : HasLocallyFinitePerimeterOn volume ⊤ (Ω : Set X))
    (hHfin : μHE[k] (frontier (Ω : Set X)) < (∞ : ℝ≥0∞))
    (hsdiff : μHE[k] (frontier (Ω : Set X) \ reducedBoundary volume ⊤ (Ω : Set X)) = 0)
    {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (T : W1p volume Ω p →L[ℝ] Lp ℝ p ((μHE[k] : Measure X).restrict (frontier (Ω : Set X))))
    (hdense : DenseRange fun f : 𝓓((⊤ : Opens X), ℝ) ↦
      W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p f))
    (hT_test : ∀ f : 𝓓((⊤ : Opens X), ℝ),
      T (W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p f)) =ᵐ[
        (μHE[k] : Measure X).restrict (frontier (Ω : Set X))] f)
    (u : W1p volume Ω p) (Φ : 𝓓((⊤ : Opens X), X)) :
    ∫ x in (Ω : Set X), (W1p.value u x * divergenceCLM Φ x + ⟪W1p.gradient u x, Φ x⟫_ℝ) =
      ∫ y in frontier (Ω : Set X),
        T u y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k] := by
  let _ : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  let μΩ := (volume : Measure X).restrict (Ω : Set X)
  let σ := (μHE[k] : Measure X).restrict (frontier (Ω : Set X))
  let _ : IsFiniteMeasure σ := isFiniteMeasure_restrict.2 hHfin.ne
  have hD : MemLp (fun x ↦ divergenceCLM Φ x) p.conjExponent μΩ :=
    ((divergenceCLM Φ).continuous.memLp_of_hasCompactSupport
      (divergenceCLM Φ).hasCompactSupport).restrict _
  have hV : MemLp (fun x ↦ Φ x) p.conjExponent μΩ :=
    (Φ.continuous.memLp_of_hasCompactSupport Φ.hasCompactSupport).restrict _
  let D := (ContinuousLinearMap.mul ℝ ℝ).lpPairing μΩ p.conjExponent p (hD.toLp _)
  let G := (innerSL ℝ).lpPairing μΩ p.conjExponent p (hV.toLp _)
  have hcLHS : Continuous fun w : W1p volume Ω p ↦
      ∫ x in (Ω : Set X), (W1p.value w x * divergenceCLM Φ x + ⟪W1p.gradient w x, Φ x⟫_ℝ) := by
    have hL (w : W1p volume Ω p) :
        ∫ x in (Ω : Set X), (W1p.value w x * divergenceCLM Φ x + ⟪W1p.gradient w x, Φ x⟫_ℝ) =
          D (W1p.value w) + G (W1p.gradient w) := by
      simp only [D, G, ContinuousLinearMap.lpPairing_eq_integral]
      rw [← integral_add
        (memLp_one_iff_integrable.mp <| (ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1
          (Lp.memLp (hD.toLp _)) (Lp.memLp (W1p.value w)))
        (memLp_one_iff_integrable.mp <| (innerSL ℝ).memLp_of_bilin 1
          (Lp.memLp (hV.toLp _)) (Lp.memLp (W1p.gradient w)))]
      refine integral_congr_ae ?_
      filter_upwards [hD.coeFn_toLp, hV.coeFn_toLp] with x h1 h2
      rw [ContinuousLinearMap.mul_apply', h1, h2, innerSL_apply_apply, mul_comm, real_inner_comm]
    simp_rw [hL]
    exact ((D.comp (W1p.valueL (p := p))) + (G.comp (W1p.gradientL (p := p)))).continuous.congr
      fun w ↦ congrArg₂ (· + ·) (congrArg D (TauCeti.W1p.valueL_apply w))
        (congrArg G (TauCeti.W1p.gradientL_apply w))
  obtain ⟨M, hM⟩ := Φ.hasCompactSupport.norm.exists_bound_of_continuous Φ.continuous.norm
  have hBn : MemLp (fun y ↦ ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ) p.conjExponent σ :=
    MemLp.of_bound
      (Φ.continuous.aestronglyMeasurable.inner measurable_outerNormalBorel.aestronglyMeasurable) M
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_of_le_one_right (norm_nonneg _) (norm_outerNormalBorel_le_one y)).trans
            ((le_abs_self _).trans (hM y))))
  let B := (ContinuousLinearMap.mul ℝ ℝ).lpPairing σ p.conjExponent p (hBn.toLp _)
  have hcRHS : Continuous fun w : W1p volume Ω p ↦
      ∫ y in frontier (Ω : Set X),
        T w y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k] := by
    have hR (w : W1p volume Ω p) :
        (∫ y in frontier (Ω : Set X),
            T w y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k]) = B (T w) := by
      simp only [B, ContinuousLinearMap.lpPairing_eq_integral, ContinuousLinearMap.mul_apply']
      refine integral_congr_ae ?_
      filter_upwards [hBn.coeFn_toLp] with y hy
      rw [hy, mul_comm]
    simp_rw [hR]
    exact B.continuous.comp T.continuous
  refine hdense.induction_on u (isClosed_eq hcLHS hcRHS) fun f ↦ ?_
  set uf := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ p f)
  have hval_ae : W1p.value uf =ᵐ[μΩ] f := W1p.value_restrictL_ofTestFunctionₗ_ae le_top f
  have hgrad_ae : W1p.gradient uf =ᵐ[μΩ] ∇ (f : X → ℝ) :=
    (W1p.gradient_restrictL_ae le_top _).trans <| ae_restrict_of_ae_restrict_of_subset
      (subset_univ _)
      ((W1p.gradient_ofTestFunctionₗ (mu := volume) (p := p) f) ▸
        gradientTestFunctionLp_apply_ae p f)
  have hL_f :
      ∫ x in (Ω : Set X), (W1p.value uf x * divergenceCLM Φ x + ⟪W1p.gradient uf x, Φ x⟫_ℝ) =
        ∫ x in (Ω : Set X), (f x * divergenceCLM Φ x + ⟪∇ (f : X → ℝ) x, Φ x⟫_ℝ) := by
    refine integral_congr_ae ?_
    filter_upwards [hval_ae, hgrad_ae] with x h1 h2
    rw [h1, h2]
  have hR_f : ∫ y in frontier (Ω : Set X),
        T uf y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k] =
      ∫ y in frontier (Ω : Set X),
        f y * ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set X) y⟫_ℝ ∂μHE[k] := by
    refine integral_congr_ae ?_
    filter_upwards [hT_test f] with y hy
    rw [hy]
  rw [hL_f, hR_f]
  have hGG := hs.integral_trace_fderiv_eq_integral_inner_outerNormal
    ((f.contDiff.smul Φ.contDiff).of_le (by simp)) Φ.hasCompactSupport.smul_left (subset_univ _)
  have hprod (x : X) :
      LinearMap.trace ℝ X (fderiv ℝ ((f : X → ℝ) • (Φ : X → X)) x : X →ₗ[ℝ] X) =
        f x * divergenceCLM Φ x + ⟪∇ (f : X → ℝ) x, Φ x⟫_ℝ := by
    have hsm : ((f : X → ℝ) • (Φ : X → X)) = fun z ↦ f z • Φ z := rfl
    rw [hsm, trace_fderiv_smul (f.contDiff.differentiable (by simp) x)
      (Φ.contDiff.differentiable (by simp) x), divergenceCLM_apply, inner_gradient_left]
  simp_rw [hprod] at hGG
  rw [hGG, hk, ← integral_indicator measurableSet_reducedBoundary_measurability,
    ← integral_indicator isClosed_frontier.measurableSet]
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 hsdiff] with y hy
  by_cases hyR : y ∈ reducedBoundary volume ⊤ (Ω : Set X)
  · rw [indicator_of_mem hyR, indicator_of_mem (reducedBoundary_subset_frontier hyR),
      outerNormalBorel_of_mem hyR]
    change ⟪f y • Φ y, outerNormal volume ⊤ (Ω : Set X) y⟫_ℝ = _
    rw [real_inner_smul_left]
  · rw [indicator_of_notMem hyR]
    by_cases hyF : y ∈ frontier (Ω : Set X)
    · exact absurd ⟨hyF, hyR⟩ hy
    · rw [indicator_of_notMem hyF]

/-- **Exact Sobolev `W^{1,p}` Gauss–Green integration by parts on a bounded model-space Lipschitz
domain.** For every `1 ≤ p < ∞`, `u ∈ W^{1,p}(Ω)`, and `Φ ∈ 𝓓(⊤, WithLp 2 (ℝ × E))`,
`∫_Ω (u div Φ + ⟪∇u, Φ⟫) = ∫_{∂Ω} (Tr u) ⟪Φ, ν_Ω⟫ dμHE[finrank ℝ E]`. -/
theorem W1p.integral_value_mul_divergenceCLM_add_inner_gradient_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ (∞ : ℝ≥0∞))
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume Ω p) (Φ : 𝓓((⊤ : Opens (WithLp 2 (ℝ × E))), WithLp 2 (ℝ × E))) :
    ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (W1p.value u x * divergenceCLM Φ x + ⟪W1p.gradient u x, Φ x⟫_ℝ) =
      ∫ y in frontier (Ω : Set (WithLp 2 (ℝ × E))),
        W1p.frontierTrace hp hΩ hb u y *
          ⟪Φ y, outerNormalBorel volume ⊤ (Ω : Set (WithLp 2 (ℝ × E))) y⟫_ℝ
        ∂μHE[finrank ℝ E] := by
  have hk : finrank ℝ (WithLp 2 (ℝ × E)) - 1 = finrank ℝ E := by
    rw [← (WithLp.linearEquiv 2 ℝ (ℝ × E)).symm.finrank_eq, finrank_prod, finrank_self]; omega
  exact sobolev_gaussGreen_of_trace hk
    (hasLocallyFinitePerimeterOn_of_isLipschitzDomainWith hΩ hb)
    (euclideanHausdorffMeasure_frontier_lt_top_of_isLipschitzDomainWith hΩ hb)
    (euclideanHausdorffMeasure_frontier_sdiff_reducedBoundary_eq_zero hΩ hb)
    (W1p.frontierTrace hp hΩ hb)
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top hp hΩ hb)
    (fun f ↦ W1p.frontierTrace_ae_eq_of_continuousOn hp hΩ hb f.continuous.continuousOn
      (W1p.value_restrictL_ofTestFunctionₗ_ae le_top f))
    u Φ

end SobolevGaussGreen

end PaperLib.AnisotropicBV

end
