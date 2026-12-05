module

public import PaperLib.Analysis.EllipticBoundarySystems.DomainRegularity
public import PaperLib.Analysis.EllipticBoundarySystems.VectorSobolev
public import PaperLib.Analysis.LipschitzMaxwellRegularity.RealMaxwellBridge
public import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Measurability
public import Mathlib.LinearAlgebra.CrossProduct

import PaperLib.Analysis.Sobolev.LipschitzGaussGreen.Basic
import PaperLib.Geometry.MeasureTheory.DeGiorgiStructure.GaussGreen
import PaperLib.Geometry.MeasureTheory.ReducedBoundary.Equivariance
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Topology.MetricSpace.Lipschitz
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure
import TauCeti.Analysis.Sobolev.LipschitzDomain.Trace.Frontier
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.Analysis.Sobolev.Trace.IntegrationByParts
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv

/-!
# Exact Lipschitz Gauss–Green Identity, Outward Normal, and `H¹` Curl Integration by Parts

Exact Gauss–Green divergence and 3D curl integration-by-parts theorems on bounded Lipschitz domains
`Ω ⊆ EuclideanSpace ℝ (Fin d)` (and `Euclid3`), Euclidean `H¹` frontier traces, weak curl on
`TauCeti.PDE.SobolevH1Vec`, and Lipschitz boundary-multiplier lifting.

## Main declarations
* `lipschitzOutwardNormal`, `IsBoundedLipschitzDomain.{volume_frontier_eq_zero,
  ae_mem_reducedBoundary, restrict_reducedBoundary_eq_euclideanSurfaceMeasure,
  norm_lipschitzOutwardNormal_ae, integral_trace_fderiv_eq_surfaceIntegral}`.
* `euclid3Cross`, `euclid3CrossL`, `trace_fderiv_euclid3Cross`,
  `IsBoundedLipschitzDomain.integral_curl_ibp_contDiff`.
* `euclidFrontierTraceL`, `vecEuclidFrontierTraceL`, `sobolevH1VecValueEuclidL`,
  `sobolevH1VecCurlL`, `sobolevH1VecValueEuclidL_hasRealWeakCurlOn`,
  `sobolevH1Vec_hasRealWeakCurlOn`, `IsBoundedLipschitzDomain.integral_curl_ibp_sobolevH1Vec`,
  `IsBoundedLipschitzDomain.exists_sobolevH1Vec_trace_smul_lipschitz`,
  `lipschitzGaussGreen_unitBall3_witness`.
-/

public section
noncomputable section
namespace MeasureTheory
open Filter Metric Module Set TopologicalSpace
open scoped ContDiff Convolution Distributions ENNReal InnerProductSpace Matrix NNReal
  RealInnerProductSpace Topology

/-! ### 1. Outward Normal, Null Frontier, Full Reduced Boundary, and Exact Gauss–Green -/
section ExactGaussGreen
/-- Borel-measurable outward unit normal of `Ω ⊆ ℝ^d` (`TauCeti.outerNormalBorel volume ⊤ Ω`). -/
def lipschitzOutwardNormal {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) := TauCeti.outerNormalBorel volume ⊤ Ω

/-- Unfolding definition of `lipschitzOutwardNormal`. -/
theorem lipschitzOutwardNormal_def {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    lipschitzOutwardNormal Ω = TauCeti.outerNormalBorel volume ⊤ Ω := by rfl

@[simp, grind =] theorem lipschitzOutwardNormal_apply {d : ℕ}
    (Ω : Set (EuclideanSpace ℝ (Fin d))) (x : EuclideanSpace ℝ (Fin d)) :
    lipschitzOutwardNormal Ω x = TauCeti.outerNormalBorel volume ⊤ Ω x := by rfl

/-- `lipschitzOutwardNormal Ω` is Borel measurable on `ℝ^d`. -/
theorem measurable_lipschitzOutwardNormal {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    Measurable (lipschitzOutwardNormal Ω) := TauCeti.measurable_outerNormalBorel

private lemma norm_outerNormalBorel_le_one {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    (Ω : Set F) (x : F) : ‖TauCeti.outerNormalBorel volume (⊤ : Opens F) Ω x‖ ≤ 1 := by
  by_cases hx : x ∈ TauCeti.reducedBoundary volume (⊤ : Opens F) Ω
  · rw [TauCeti.outerNormalBorel_of_mem hx, TauCeti.norm_outerNormal hx]
  · rw [TauCeti.outerNormalBorel_of_notMem hx, norm_zero]; exact zero_le_one

/-- Pointwise unit-ball bound `‖lipschitzOutwardNormal Ω x‖ ≤ 1` everywhere on `ℝ^d`. -/
theorem norm_lipschitzOutwardNormal_le_one {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) : ‖lipschitzOutwardNormal Ω x‖ ≤ 1 :=
  norm_outerNormalBorel_le_one Ω x

private lemma ae_mem_restrict_iff_diff_null {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : MeasurableSet t) : (∀ᵐ x ∂μ.restrict s, x ∈ t) ↔ μ (s \ t) = 0 := by
  rw [ae_iff]; change (μ.restrict s) tᶜ = 0 ↔ μ (s \ t) = 0
  rw [Measure.restrict_apply ht.compl, inter_comm, ← Set.sdiff_eq]

private lemma preimage_frontier_image_lie {F G : Type*} [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [SeminormedAddCommGroup G] [NormedSpace ℝ G] (e : F ≃ₗᵢ[ℝ] G) (s : Set F) :
    e ⁻¹' frontier (e '' s) = frontier s := by
  rw [show frontier (e '' s) = e '' frontier s from (e.toHomeomorph.image_frontier s).symm,
    preimage_image_eq _ e.injective]

private lemma measurePreserving_affineIsometryEquiv_vol {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G] [MeasurableSpace G]
    [BorelSpace G] (e : F ≃ᵃⁱ[ℝ] G) : MeasurePreserving e volume volume := by
  rw [show (e : F → G) = (· + e 0) ∘ e.linearIsometryEquiv from
    funext fun x ↦ by simpa [vadd_eq_add] using e.map_vadd 0 x]
  exact (measurePreserving_add_right volume (e 0)).comp e.linearIsometryEquiv.measurePreserving

private lemma measurePreserving_affineIsometryEquiv_eucH {F G : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [MeasurableSpace G] [BorelSpace G] (k : ℕ) (e : F ≃ᵃⁱ[ℝ] G) :
    MeasurePreserving e μHE[k] μHE[k] where
  measurable := e.continuous.measurable
  map_eq := by
    ext s hs; rw [Measure.map_apply e.continuous.measurable hs,
      show e ⁻¹' s = e.symm '' s from by ext x; simp [e.symm_apply_eq]]
    simpa using e.symm.isometry.euclideanHausdorffMeasure_image (d := k) (s := s)

private lemma integrable_trace_fderiv' {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] {ψ : F → F} (hψ : ContDiff ℝ 1 ψ)
    (hψc : HasCompactSupport ψ) :
    Integrable (fun x ↦ LinearMap.trace ℝ F (fderiv ℝ ψ x : F →ₗ[ℝ] F)) volume :=
  Continuous.integrable_of_hasCompactSupport (by
      simp_rw [fun x ↦ LinearMap.trace_eq_sum_inner (fderiv ℝ ψ x : F →ₗ[ℝ] F)
        (stdOrthonormalBasis ℝ F)]
      exact continuous_finsetSum _ fun i _ ↦
        continuous_const.inner ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
    (HasCompactSupport.of_support_subset_isCompact hψc.isCompact fun x hx ↦ by
      by_contra hnx; exact hx (by simp [(notMem_tsupport_iff_eventuallyEq.1 hnx).fderiv_eq]))

private lemma trace_fderiv_conj_lie {F G : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]
    (e : F ≃ₗᵢ[ℝ] G) (f : F → F) (hf : Differentiable ℝ f) (w : G) :
    LinearMap.trace ℝ G (fderiv ℝ (fun z ↦ e (f (e.symm z))) w : G →ₗ[ℝ] G) =
      LinearMap.trace ℝ F (fderiv ℝ f (e.symm w) : F →ₗ[ℝ] F) := by
  have hf_at := e.toContinuousLinearMap.hasFDerivAt.comp w
    ((hf (e.symm w)).hasFDerivAt.comp w e.symm.toContinuousLinearMap.hasFDerivAt)
  let b := stdOrthonormalBasis ℝ F
  rw [show fderiv ℝ (fun z ↦ e (f (e.symm z))) w = _ from hf_at.fderiv,
    LinearMap.trace_eq_sum_inner _ (b.map e), LinearMap.trace_eq_sum_inner _ b]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change ⟪e (b i), e ((fderiv ℝ f (e.symm w)) (e.symm (e (b i))))⟫_ℝ = _
  rw [e.symm_apply_apply, e.inner_map_map]; rfl

section EpigraphGaussGreen
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
private lemma volume_normalGraph_eq_zero {φ : E → ℝ} (hφ : Continuous φ) :
    volume {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} = 0 := by
  let fstL : WithLp 2 (ℝ × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
  have h0 : volume {z : WithLp 2 (ℝ × E) | z.fst = 0} = 0 := by
    rw [show {z : WithLp 2 (ℝ × E) | z.fst = 0} = (fstL : WithLp 2 (ℝ × E) →ₗ[ℝ] ℝ).ker from by
      ext z; simp [fstL]]
    refine Measure.addHaar_submodule volume _ fun htop ↦ ?_
    have hmem : WithLp.toLp 2 ((1 : ℝ), (0 : E)) ∈ (fstL : WithLp 2 (ℝ × E) →ₗ[ℝ] ℝ).ker :=
      htop.symm ▸ Submodule.mem_top
    simp [fstL] at hmem
  have hmeas : MeasurableSet {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} :=
    measurableSet_eq_fun (WithLp.prod_continuous_ofLp 2 ℝ E).fst.measurable
      (hφ.comp (WithLp.prod_continuous_ofLp 2 ℝ E).snd).measurable
  rwa [show {z : WithLp 2 (ℝ × E) | z.fst = 0} =
      (TauCeti.graphFlattening φ hφ).symm ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} from by
        ext z; simp [TauCeti.graphFlattening_symm_apply],
    (TauCeti.measurePreserving_graphFlattening_symm φ hφ).measure_preimage
      hmeas.nullMeasurableSet] at h0

private lemma setIntegral_normalEpigraph_trace_fderiv_smooth' {γ : E → ℝ} (hγ : ContDiff ℝ ∞ γ)
    {ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x in (TauCeti.normalEpigraph ⟨γ, hγ.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ψ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ y : E, (-(ψ (WithLp.toLp 2 (γ y, y))).fst +
        fderiv ℝ γ y (ψ (WithLp.toLp 2 (γ y, y))).snd) := by
  let b := stdOrthonormalBasis ℝ E
  let Φ : WithLp 2 (ℝ × E) ≃ₜ WithLp 2 (ℝ × E) := (TauCeti.graphFlattening γ hγ.continuous).symm
  let fstL : WithLp 2 (ℝ × E) →L[ℝ] ℝ := (ContinuousLinearMap.fst ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
  let sndL : WithLp 2 (ℝ × E) →L[ℝ] E := (ContinuousLinearMap.snd ℝ ℝ E).comp
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toContinuousLinearMap
  let v₀ : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((1 : ℝ), (0 : E))
  let v (i : Fin (finrank ℝ E)) : WithLp 2 (ℝ × E) := WithLp.toLp 2 ((0 : ℝ), b i)
  let g₀ (z : WithLp 2 (ℝ × E)) : ℝ := fstL (ψ (Φ z)) - fderiv ℝ γ (sndL z) (sndL (ψ (Φ z)))
  let g (i : Fin (finrank ℝ E)) (z : WithLp 2 (ℝ × E)) : ℝ := innerSL ℝ (b i) (sndL (ψ (Φ z)))
  have hΦ_cd1 : ContDiff ℝ 1 Φ := (TauCeti.contDiff_graphFlattening_symm hγ).of_le (by simp)
  have hfγ : ContDiff ℝ ∞ (fderiv ℝ γ) := hγ.fderiv_right (m := ∞) (by simp)
  have hg₀_cd : ContDiff ℝ 1 g₀ := (fstL.contDiff.comp (hψ.comp hΦ_cd1)).sub
    (((hfγ.comp sndL.contDiff).of_le (by simp)).clm_apply (sndL.contDiff.comp (hψ.comp hΦ_cd1)))
  have hg_cd (i) : ContDiff ℝ 1 (g i) :=
    (innerSL ℝ (b i)).contDiff.comp (sndL.contDiff.comp (hψ.comp hΦ_cd1))
  have hcpt {f : WithLp 2 (ℝ × E) → ℝ} (h0 : ∀ z, ψ (Φ z) = 0 → f z = 0) : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (hψc.comp_homeomorph Φ).isCompact fun z hz ↦ by
      by_contra hnz; exact hz (h0 z (notMem_tsupport_iff_eventuallyEq.1 hnz).eq_of_nhds)
  have hg₀_cpt : HasCompactSupport g₀ := hcpt fun z h0 ↦ by simp [g₀, h0]
  have hg_cpt (i) : HasCompactSupport (g i) := hcpt fun z h0 ↦ by simp [g, h0]
  have htrace_pt (z : WithLp 2 (ℝ × E)) : LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ ψ (Φ z) : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      fderiv ℝ g₀ z v₀ + ∑ i : Fin (finrank ℝ E), fderiv ℝ (g i) z (v i) := by
    have hΦd : HasFDerivAt Φ
        (TauCeti.graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap z := by
      simpa [Φ, TauCeti.graphFlattening_symm] using TauCeti.hasFDerivAt_graphFlattening (γ := -γ)
        hγ.continuous.neg (hγ.differentiable (by simp) z.snd).hasFDerivAt.neg
    have hψΦ := (hψ.differentiable one_ne_zero (Φ z)).hasFDerivAt.comp z hΦd
    have hg₀_fd : HasFDerivAt g₀ _ z := (fstL.hasFDerivAt.comp z hψΦ).sub
      (((hfγ.differentiable (by simp) z.snd).hasFDerivAt.comp z sndL.hasFDerivAt).clm_apply
        (sndL.hasFDerivAt.comp z hψΦ))
    have hgv₀ : (TauCeti.graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap v₀ = v₀ := by
      apply WithLp.ofLp_injective 2; ext1 <;> simp [v₀]
    have hg₀_apply : fderiv ℝ g₀ z v₀ =
        fstL (fderiv ℝ ψ (Φ z) v₀) - fderiv ℝ γ z.snd (sndL (fderiv ℝ ψ (Φ z) v₀)) := by
      rw [hg₀_fd.fderiv]; simp [v₀, sndL, fstL, hgv₀]
    have hg_apply (i) : fderiv ℝ (g i) z (v i) =
        fderiv ℝ γ z.snd (b i) * ⟪sndL (fderiv ℝ ψ (Φ z) v₀), b i⟫_ℝ +
          ⟪sndL (fderiv ℝ ψ (Φ z) (v i)), b i⟫_ℝ := by
      have hg_fd : HasFDerivAt (g i) _ z :=
        (innerSL ℝ (b i)).hasFDerivAt.comp z (sndL.hasFDerivAt.comp z hψΦ)
      have hgv : (TauCeti.graphFlatteningL (-fderiv ℝ γ z.snd)).toContinuousLinearMap (v i) =
          fderiv ℝ γ z.snd (b i) • v₀ + v i := by
        apply WithLp.ofLp_injective 2; ext1 <;> simp [v, v₀]
      rw [hg_fd.fderiv]; simp only [ContinuousLinearMap.comp_apply, hgv, map_add, map_smul,
        innerSL_apply_apply, real_inner_comm, smul_eq_mul]
    have hsum : ∑ i : Fin (finrank ℝ E),
        fderiv ℝ γ z.snd (b i) * ⟪sndL (fderiv ℝ ψ (Φ z) v₀), b i⟫_ℝ =
        fderiv ℝ γ z.snd (sndL (fderiv ℝ ψ (Φ z) v₀)) := by
      conv_rhs => rw [← b.sum_repr' (sndL (fderiv ℝ ψ (Φ z) v₀)), map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm, real_inner_comm]
    let B := (OrthonormalBasis.singleton Unit ℝ).prod b
    rw [hg₀_apply, LinearMap.trace_eq_sum_inner _ B, Fintype.sum_sum_type, Finset.univ_unique,
      Finset.sum_singleton]
    change ⟪B (Sum.inl ()), fderiv ℝ ψ (Φ z) (B (Sum.inl ()))⟫_ℝ +
      ∑ i, ⟪B (Sum.inr i), fderiv ℝ ψ (Φ z) (B (Sum.inr i))⟫_ℝ = _
    rw [show B (Sum.inl ()) = v₀ from by
      apply WithLp.ofLp_injective 2; ext1 <;> simp [B, v₀, OrthonormalBasis.prod_apply]]
    simp_rw [show ∀ i, B (Sum.inr i) = v i from fun i ↦ by
        apply WithLp.ofLp_injective 2; ext1 <;> simp [B, v, OrthonormalBasis.prod_apply],
      hg_apply, Finset.sum_add_distrib, hsum, show ⟪v₀, fderiv ℝ ψ (Φ z) v₀⟫_ℝ =
        fstL (fderiv ℝ ψ (Φ z) v₀) by simp [v₀, fstL, WithLp.prod_inner_apply],
      show ∀ i, ⟪v i, fderiv ℝ ψ (Φ z) (v i)⟫_ℝ = ⟪sndL (fderiv ℝ ψ (Φ z) (v i)), b i⟫_ℝ from
        fun i ↦ by simp [v, sndL, WithLp.prod_inner_apply, real_inner_comm]]; ring
  have hint_dir {f : WithLp 2 (ℝ × E) → ℝ} (hf : ContDiff ℝ 1 f) (hfc : HasCompactSupport f) (w) :
      IntegrableOn (fun z ↦ fderiv ℝ f z w)
        (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) :=
    (((hf.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hfc.fderiv_apply (𝕜 := ℝ) w)).integrableOn
  rw [← (TauCeti.measurePreserving_graphFlattening_symm γ hγ.continuous).setIntegral_preimage_emb
      Φ.toMeasurableEquiv.measurableEmbedding,
    show Φ ⁻¹' (TauCeti.normalEpigraph ⟨γ, hγ.continuous⟩ : Set (WithLp 2 (ℝ × E))) =
      (TauCeti.normalHalfSpace (E := E) 0 : Set (WithLp 2 (ℝ × E))) from by
        ext z; simp [Φ, TauCeti.mem_normalEpigraph, TauCeti.mem_normalHalfSpace],
    setIntegral_congr_fun (TauCeti.normalHalfSpace (E := E) 0).isOpen.measurableSet
      (fun z _ ↦ htrace_pt z), integral_add (hint_dir hg₀_cd hg₀_cpt v₀)
      (integrable_finsetSum _ fun i _ ↦ hint_dir (hg_cd i) (hg_cpt i) (v i)),
    integral_finsetSum _ fun i _ ↦ hint_dir (hg_cd i) (hg_cpt i) (v i),
    TauCeti.setIntegral_normalHalfSpace_fderiv_apply hg₀_cd hg₀_cpt 0 v₀]
  simp_rw [fun i ↦ show ∫ z in TauCeti.normalHalfSpace (E := E) 0, fderiv ℝ (g i) z (v i) = 0 by
      rw [TauCeti.setIntegral_normalHalfSpace_fderiv_apply (hg_cd i) (hg_cpt i) 0 (v i)]; simp [v],
    Finset.sum_const_zero, add_zero, v₀, WithLp.toLp_fst, one_mul, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hfst (w : WithLp 2 (ℝ × E)) : fstL w = w.fst := rfl
  have hsnd (w : WithLp 2 (ℝ × E)) : sndL w = w.snd := rfl
  simp only [g₀, Φ, TauCeti.graphFlattening_symm_apply, WithLp.toLp_fst, WithLp.toLp_snd,
    zero_add, hfst, hsnd]; ring

private lemma setIntegral_normalEpigraph_trace_fderiv_lipschitz {φ : E → ℝ} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) {ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ) :
    ∫ x in (TauCeti.normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        LinearMap.trace ℝ (WithLp 2 (ℝ × E))
          (fderiv ℝ ψ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ y : E, (-(ψ (WithLp.toLp 2 (φ y, y))).fst +
        fderiv ℝ φ y (ψ (WithLp.toLp 2 (φ y, y))).snd) := by
  let b := stdOrthonormalBasis ℝ E
  let ρ (n : ℕ) : ContDiffBump (0 : E) := ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹, by positivity,
    inv_strictAnti₀ (by positivity) (by linarith [show (0 : ℝ) < (n : ℝ) + 1 by positivity])⟩
  have hρ_out : Tendsto (fun n ↦ (ρ n).rOut) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hρ_ratio : ∀ᶠ n in atTop, (ρ n).rOut ≤ (2 : ℝ) * (ρ n).rIn :=
    Eventually.of_forall fun n ↦ le_of_eq <| by
      change ((n : ℝ) + 1)⁻¹ = 2 * (2 * ((n : ℝ) + 1))⁻¹; field_simp
  let γ (n : ℕ) : E → ℝ := (ρ n).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hγ_unif : TendstoUniformly γ φ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_out hφ.uniformContinuous
  have hγ_cd (n) : ContDiff ℝ ∞ (γ n) :=
    (ρ n).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ n).contDiff_normed hφ.continuous.locallyIntegrable
  let divψ (x : WithLp 2 (ℝ × E)) : ℝ :=
    LinearMap.trace ℝ (WithLp 2 (ℝ × E)) (fderiv ℝ ψ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E))
  have hdivψ_int : Integrable divψ volume := integrable_trace_fderiv' hψ hψc
  have hLHS : Tendsto (fun n ↦
      ∫ x in (TauCeti.normalEpigraph ⟨γ n, (hγ_cd n).continuous⟩ : Set (WithLp 2 (ℝ × E))), divψ x)
      atTop (𝓝 (∫ x in (TauCeti.normalEpigraph ⟨φ, hφ.continuous⟩ : Set (WithLp 2 (ℝ × E))),
        divψ x)) := by
    simp_rw [← integral_indicator (TauCeti.normalEpigraph _).isOpen.measurableSet]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖divψ x‖)
      (fun _ ↦ hdivψ_int.aestronglyMeasurable.indicator
        (TauCeti.normalEpigraph _).isOpen.measurableSet)
      hdivψ_int.norm (fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [show ∀ᵐ (x : WithLp 2 (ℝ × E)), x.fst ≠ φ x.snd from by
      rw [ae_iff]; simpa [Classical.not_not] using volume_normalGraph_eq_zero hφ.continuous]
      with x hx
    rcases lt_trichotomy (φ x.snd) x.fst with hlt | heq | hgt
    · exact tendsto_const_nhds.congr' (((hγ_unif.tendsto_at x.snd).eventually
        (Iio_mem_nhds hlt)).mono fun _ hn ↦ by simp [TauCeti.mem_normalEpigraph, hn, hlt])
    · exact absurd heq.symm hx
    · exact tendsto_const_nhds.congr' (((hγ_unif.tendsto_at x.snd).eventually
        (Ioi_mem_nhds hgt)).mono fun _ hn ↦ by
          simp [TauCeti.mem_normalEpigraph, not_lt.2 hn.le, not_lt.2 hgt.le])
  obtain ⟨R, hR⟩ := hψc.isCompact.isBounded.subset_closedBall (0 : WithLp 2 (ℝ × E))
  obtain ⟨M, hM⟩ := hψc.exists_bound_of_continuous hψ.continuous
  have hnorm_fst (w : WithLp 2 (ℝ × E)) : ‖w.fst‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖w.snd‖]
  have hnorm_snd (w : WithLp 2 (ℝ × E)) : ‖w.snd‖ ≤ ‖w‖ := by
    rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    nlinarith [sq_nonneg ‖w.fst‖]
  have hRHS : Tendsto (fun n ↦ ∫ y : E, (-(ψ (WithLp.toLp 2 (γ n y, y))).fst +
        fderiv ℝ (γ n) y (ψ (WithLp.toLp 2 (γ n y, y))).snd)) atTop
      (𝓝 (∫ y : E, (-(ψ (WithLp.toLp 2 (φ y, y))).fst +
        fderiv ℝ φ y (ψ (WithLp.toLp 2 (φ y, y))).snd))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y ↦ (closedBall (0 : E) R).indicator (fun _ ↦ (1 + (L : ℝ)) * max M 0) y)
      (fun n ↦
        have hψγ : Continuous (fun y ↦ ψ (WithLp.toLp 2 (γ n y, y))) := hψ.continuous.comp
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp
            ((hγ_cd n).continuous.prodMk continuous_id))
        ((((WithLp.prod_continuous_ofLp 2 ℝ E).fst.comp hψγ).neg).add
          (((hγ_cd n).continuous_fderiv (by simp)).clm_apply
            ((WithLp.prod_continuous_ofLp 2 ℝ E).snd.comp hψγ))).aestronglyMeasurable)
      ((integrableOn_const (hs := (isCompact_closedBall (0 : E) R).measure_lt_top.ne)
        ).integrable_indicator isClosed_closedBall.measurableSet)
      (fun n ↦ Eventually.of_forall fun y ↦ ?_) ?_
    · by_cases hy : y ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hy]; let w := ψ (WithLp.toLp 2 (γ n y, y))
        have hM' : ‖w‖ ≤ max M 0 := (hM _).trans (le_max_left _ _)
        have hDf0 : ‖fderiv ℝ (γ n) y w.snd‖ ≤ L * ‖w.snd‖ := by
          simpa [γ] using hφ.norm_fderiv_normed_convolution_apply_le (ρ n) y w.snd
        have hDf : ‖fderiv ℝ (γ n) y w.snd‖ ≤ (L : ℝ) * max M 0 :=
          hDf0.trans (mul_le_mul_of_nonneg_left ((hnorm_snd w).trans hM') L.coe_nonneg)
        exact (norm_add_le _ _).trans <| by rw [norm_neg]; linarith [hnorm_fst w, hM', hDf]
      · have h0 : ψ (WithLp.toLp 2 (γ n y, y)) = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hy (mem_closedBall_zero_iff.2 ((hnorm_snd _).trans (mem_closedBall_zero_iff.1 (hR hm))))
        rw [indicator_of_notMem hy, h0]; simp
    · filter_upwards [hφ.ae_differentiableAt (μ := volume), ae_all_iff.2 fun i ↦
        hφ.ae_tendsto_fderiv_normed_convolution_apply (μ := volume) hρ_out hρ_ratio (b i)]
        with y hy hlim
      have hexp (f : E → ℝ) (A : E →L[ℝ] ℝ) : A (ψ (WithLp.toLp 2 (f y, y))).snd =
          ∑ i : Fin (finrank ℝ E), ⟪b i, (ψ (WithLp.toLp 2 (f y, y))).snd⟫_ℝ * A (b i) := by
        conv_lhs => rw [← b.sum_repr' (ψ (WithLp.toLp 2 (f y, y))).snd, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      simp_rw [hexp (γ _) (fderiv ℝ (γ _) y), hexp φ (fderiv ℝ φ y)]
      have hψ_lim : Tendsto (fun n ↦ ψ (WithLp.toLp 2 (γ n y, y))) atTop
          (𝓝 (ψ (WithLp.toLp 2 (φ y, y)))) := hψ.continuous.continuousAt.tendsto.comp
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.continuousAt.tendsto.comp
          ((hγ_unif.tendsto_at y).prodMk_nhds tendsto_const_nhds))
      exact (((WithLp.prod_continuous_ofLp 2 ℝ E).fst.continuousAt.tendsto.comp hψ_lim).neg).add
        (tendsto_finsetSum _ fun i _ ↦ (tendsto_const_nhds.inner
          ((WithLp.prod_continuous_ofLp 2 ℝ E).snd.continuousAt.tendsto.comp hψ_lim)).mul
          (by simpa only [γ, hy.lineDeriv_eq_fderiv] using hlim i))
  exact tendsto_nhds_unique
    (hLHS.congr fun n ↦ setIntegral_normalEpigraph_trace_fderiv_smooth' (hγ_cd n) hψ hψc) hRHS

private def chartNormal (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ)
    (x : WithLp 2 (ℝ × E)) : WithLp 2 (ℝ × E) := e.linearIsometryEquiv.symm
  ((Real.sqrt (1 + ‖fderiv ℝ φ (e x).snd‖ ^ 2))⁻¹ •
    WithLp.toLp 2 ((-1 : ℝ), (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ (e x).snd)))

omit [MeasurableSpace E] [BorelSpace E] in
private lemma norm_chartNormal (e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)) (φ : E → ℝ)
    (x : WithLp 2 (ℝ × E)) : ‖chartNormal e φ x‖ = 1 := by
  let y := (e x).snd; have hpos : 0 < Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) :=
    Real.sqrt_pos.2 (by positivity)
  have hv : ‖WithLp.toLp 2 ((-1 : ℝ), (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y))‖ =
      Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) := by
    rw [← sq_eq_sq₀ (norm_nonneg _) hpos.le, WithLp.prod_norm_sq_eq_of_L2,
      Real.sq_sqrt (by positivity)]; simp
  dsimp only [chartNormal]; rw [LinearIsometryEquiv.norm_map, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.2 hpos.le), hv, inv_mul_cancel₀ hpos.ne']

private lemma chart_setIntegral_trace_fderiv_eq {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩopen : IsOpen Ω) {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) {ψ : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hψ_cd : ContDiff ℝ 1 ψ) (hψ_cpt : HasCompactSupport ψ)
    (hψ_supp : tsupport ψ ⊆ e ⁻¹' TauCeti.normalCylinder a b) :
    ∫ x in Ω, LinearMap.trace ℝ (WithLp 2 (ℝ × E))
        (fderiv ℝ ψ x : WithLp 2 (ℝ × E) →ₗ[ℝ] WithLp 2 (ℝ × E)) =
      ∫ x in frontier Ω ∩ e ⁻¹' TauCeti.normalCylinder a b,
        ⟪ψ x, chartNormal e φ x⟫_ℝ ∂μHE[finrank ℝ E] := by
  let W := WithLp 2 (ℝ × E); let m := finrank ℝ E; let U : Set W := e ⁻¹' TauCeti.normalCylinder a b
  let Ψ (w : W) : W := e.linearIsometryEquiv (ψ (e.symm w))
  have he_symm_eq (z : W) : e.symm z = e.linearIsometryEquiv.symm z + e.symm 0 :=
    eq_add_of_sub_eq (e.linearIsometryEquiv.symm_apply_eq.2 (by
      simpa [vsub_eq_sub, e.apply_symm_apply] using (e.map_vsub (e.symm z) (e.symm 0)).symm)).symm
  have hlin : Ψ = fun z ↦ e.linearIsometryEquiv (ψ (e.linearIsometryEquiv.symm z + e.symm 0)) :=
    funext fun z ↦ by dsimp only [Ψ]; rw [he_symm_eq z]
  have hΨ_cd : ContDiff ℝ 1 Ψ := hlin ▸ e.linearIsometryEquiv.contDiff.comp
    (hψ_cd.comp (e.linearIsometryEquiv.symm.contDiff.add contDiff_const))
  have h_epi : ∫ z in Ω, LinearMap.trace ℝ W (fderiv ℝ ψ z : W →ₗ[ℝ] W) =
      ∫ w in (TauCeti.normalEpigraph ⟨φ, hc.lipschitzWith.continuous⟩ : Set W),
        LinearMap.trace ℝ W (fderiv ℝ Ψ w : W →ₗ[ℝ] W) := by
    have h1 : ∫ z in Ω, LinearMap.trace ℝ W (fderiv ℝ ψ z : W →ₗ[ℝ] W) =
        ∫ z in (TauCeti.chartEpigraph e hc.lipschitzWith.continuous : Set W),
          LinearMap.trace ℝ W (fderiv ℝ ψ z : W →ₗ[ℝ] W) := by
      rw [← integral_indicator hΩopen.measurableSet, ← integral_indicator
        (TauCeti.chartEpigraph e hc.lipschitzWith.continuous).isOpen.measurableSet]
      refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_); by_cases htz : z ∈ tsupport ψ
      · have hmem : z ∈ Ω ↔ z ∈ (TauCeti.chartEpigraph e hc.lipschitzWith.continuous : Set W) := by
          simpa [TauCeti.mem_chartEpigraph] using hc.mem_iff (hψ_supp htz)
        by_cases hzΩ : z ∈ Ω <;> simp [hzΩ, hmem.1, mt hmem.2]
      · have h0 : LinearMap.trace ℝ W (fderiv ℝ ψ z : W →ₗ[ℝ] W) = 0 := by
          simp [(notMem_tsupport_iff_eventuallyEq.1 htz).fderiv_eq]
        by_cases hzΩ : z ∈ Ω <;>
          by_cases hzc : z ∈ (TauCeti.chartEpigraph e hc.lipschitzWith.continuous : Set W) <;>
            simp [hzΩ, hzc, h0]
    rw [h1, ← (measurePreserving_affineIsometryEquiv_vol e.symm).setIntegral_preimage_emb
        e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
      show e.symm ⁻¹' (TauCeti.chartEpigraph e hc.lipschitzWith.continuous : Set W) =
        (TauCeti.normalEpigraph ⟨φ, hc.lipschitzWith.continuous⟩ : Set W) from by
          ext z; simp [TauCeti.mem_normalEpigraph]]
    refine setIntegral_congr_fun
      (TauCeti.normalEpigraph ⟨φ, hc.lipschitzWith.continuous⟩).isOpen.measurableSet fun w _ ↦ ?_
    rw [hlin, trace_fderiv_conj_lie e.linearIsometryEquiv (fun u ↦ ψ (u + e.symm 0))
      ((hψ_cd.comp (contDiff_id.add contDiff_const)).differentiable one_ne_zero) w,
      show fderiv ℝ (fun u ↦ ψ (u + e.symm 0)) (e.linearIsometryEquiv.symm w) =
          fderiv ℝ ψ (e.linearIsometryEquiv.symm w + e.symm 0) by
        simpa [Function.comp_def] using ((hψ_cd.differentiable one_ne_zero _).hasFDerivAt.comp
          (e.linearIsometryEquiv.symm w) ((hasFDerivAt_id (𝕜 := ℝ) _).add_const (e.symm 0))).fderiv,
      ← he_symm_eq w]
  rw [h_epi, setIntegral_normalEpigraph_trace_fderiv_lipschitz hc.lipschitzWith hΨ_cd
    ((hψ_cpt.comp_homeomorph e.symm.toHomeomorph).comp_left (map_zero e.linearIsometryEquiv))]
  let S : Set E := TauCeti.normalGraphEmbedding φ ⁻¹' TauCeti.normalCylinder a b
  let D : Set E := {y : E | DifferentiableAt ℝ φ y}
  have hSD_null : volume (S \ D) = 0 := measure_mono_null (fun _ hy ↦ hy.2)
    (ae_iff.1 (hc.lipschitzWith.ae_differentiableAt (μ := volume)))
  have hSD_ae : S =ᵐ[volume] S ∩ D := ae_eq_set.2
    ⟨measure_mono_null (by rintro y ⟨hyS, hnot⟩; exact ⟨hyS, fun hD ↦ hnot ⟨hyS, hD⟩⟩) hSD_null,
      measure_mono_null (fun _ hy ↦ absurd hy.1.1 hy.2) measure_empty⟩
  have hFU_ae : frontier Ω ∩ U =ᵐ[μHE[m]]
      (fun y ↦ e.symm (TauCeti.normalGraphEmbedding φ y)) '' (S ∩ D) := by
    rw [← hc.image_boundaryParametrization]; refine ae_eq_set.2 ⟨measure_mono_null (by
      rintro _ ⟨⟨y, hyS, rfl⟩, hnot⟩; exact ⟨y, ⟨hyS, fun hD ↦ hnot ⟨y, ⟨hyS, hD⟩, rfl⟩⟩, rfl⟩)
      ((hc.euclideanHausdorffMeasure_image_boundaryParametrization_eq_zero_iff (S \ D)).2 hSD_null),
      measure_mono_null (fun _ hx ↦ absurd (image_mono inter_subset_left hx.1) hx.2) measure_empty⟩
  change _ = ∫ x in frontier Ω ∩ U, ⟪ψ x, chartNormal e φ x⟫_ℝ ∂μHE[m]
  rw [setIntegral_congr_set hFU_ae, ← image_image,
    (measurePreserving_affineIsometryEquiv_eucH m e.symm).setIntegral_image_emb
      e.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding,
    TauCeti.integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul
      (hc.measurableSet_normalGraphEmbedding_preimage_normalCylinder.inter
        (measurableSet_of_differentiableAt ℝ φ)) (fun _ hy ↦ hy.2),
    setIntegral_congr_set hSD_ae.symm, setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦ by
      have hψ0 : ψ (e.symm (TauCeti.normalGraphEmbedding φ y)) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ hy <| by
          have hmem : e.symm (TauCeti.normalGraphEmbedding φ y) ∈ U := hψ_supp hm
          simpa [S, U, e.apply_symm_apply] using hmem;
      simp [hψ0]]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hng : TauCeti.normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) :=
    WithLp.ofLp_injective 2 (Prod.ext (TauCeti.normalGraphEmbedding_fst φ y)
      (TauCeti.normalGraphEmbedding_snd φ y))
  have hsnd : (e (e.symm (TauCeti.normalGraphEmbedding φ y))).snd = y := by
    rw [e.apply_symm_apply, hng]; rfl
  dsimp only [Ψ, chartNormal]; rw [hsnd, hng, ← LinearIsometryEquiv.inner_map_eq_flip, smul_eq_mul,
    ← real_inner_smul_right, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 (by positivity)).ne',
    one_smul, WithLp.prod_inner_apply]
  change -(e.linearIsometryEquiv (ψ (e.symm (WithLp.toLp 2 (φ y, y))))).fst +
      fderiv ℝ φ y (e.linearIsometryEquiv (ψ (e.symm (WithLp.toLp 2 (φ y, y))))).snd =
    ⟪(e.linearIsometryEquiv (ψ (e.symm (WithLp.toLp 2 (φ y, y))))).fst, (-1 : ℝ)⟫_ℝ +
      ⟪(e.linearIsometryEquiv (ψ (e.symm (WithLp.toLp 2 (φ y, y))))).snd,
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y)⟫_ℝ
  rw [real_inner_comm ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ φ y)),
    InnerProductSpace.toDual_symm_apply, real_inner_comm (-1 : ℝ), RCLike.inner_apply,
    conj_trivial]; ring

private lemma chart_ae_mem_reducedBoundary {Ω : Set (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : Ω.IsLipschitzDomainWith L) (hb : Bornology.IsBounded Ω)
    {e : WithLp 2 (ℝ × E) ≃ᵃⁱ[ℝ] WithLp 2 (ℝ × E)} {φ : E → ℝ} {a b : ℝ}
    (hc : Ω.IsLipschitzChartWith L e φ a b) :
    ∀ᵐ x ∂(μHE[finrank ℝ E] : Measure (WithLp 2 (ℝ × E))).restrict
      (frontier Ω ∩ e ⁻¹' TauCeti.normalCylinder a b),
      x ∈ TauCeti.reducedBoundary volume (⊤ : Opens (WithLp 2 (ℝ × E))) Ω := by
  let W := WithLp 2 (ℝ × E); let m := finrank ℝ E; let U : Set W := e ⁻¹' TauCeti.normalCylinder a b
  have hΩopen : IsOpen Ω := ((Set.isLipschitzDomainWith_iff ..).1 hΩ).1
  have hdim : finrank ℝ W - 1 = m := by
    have : finrank ℝ W = 1 + m := by
      rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).toLinearEquiv.finrank_eq,
        finrank_prod, finrank_self]
    omega
  have hνc_meas : Measurable (chartNormal e φ) :=
    e.linearIsometryEquiv.symm.continuous.measurable.comp <|
      ((Real.continuous_sqrt.measurable.comp
        (measurable_const.add ((measurable_fderiv ℝ φ).norm.pow_const 2))).inv.smul
        ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.measurable.comp
          (measurable_const.prodMk ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable.comp
            (measurable_fderiv ℝ φ))))).comp e.measurable_snd_apply
  let μU : Measure W := (μHE[m] : Measure W).restrict (frontier Ω ∩ U)
  have : IsFiniteMeasure μU := ⟨by
    rw [Measure.restrict_apply_univ]; exact (measure_mono inter_subset_left).trans_lt
      (hdim ▸ hΩ.euclideanHausdorffMeasure_frontier_lt_top hb)⟩
  have hpair (g : W → ℝ) (v : W) (hg_cd : ContDiff ℝ ∞ g) (hg_cpt : HasCompactSupport g)
      (hg_supp : tsupport g ⊆ U) : ∫ x, g x * ⟪v,
        TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x - chartNormal e φ x⟫_ℝ ∂μU = 0 := by
    let ψ (x : W) : W := g x • v
    have hψ_cd : ContDiff ℝ 1 ψ := (hg_cd.of_le (by simp)).smul contDiff_const
    have hψ_supp : tsupport ψ ⊆ U := (tsupport_smul_subset_left g (fun _ ↦ v)).trans hg_supp
    have hGG_μU : ∫ x in Ω, LinearMap.trace ℝ W (fderiv ℝ ψ x : W →ₗ[ℝ] W) =
        ∫ x, ⟪ψ x, TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x⟫_ℝ ∂μU := by
      rw [(hΩ.hasLocallyFinitePerimeterOn hb).integral_trace_fderiv_eq_integral_inner_outerNormal
        hψ_cd hg_cpt.smul_right (subset_univ _), hdim]
      change ∫ y in TauCeti.reducedBoundary volume (⊤ : Opens W) Ω,
          ⟪ψ y, TauCeti.outerNormal volume (⊤ : Opens W) Ω y⟫_ℝ ∂μHE[m] =
        ∫ y in frontier Ω ∩ U, ⟪ψ y, TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω y⟫_ℝ ∂μHE[m]
      rw [← integral_indicator TauCeti.measurableSet_reducedBoundary_measurability,
        ← integral_indicator
          (TauCeti.measurableSet_frontier_inter_preimage_normalCylinder Ω e a b)]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      by_cases hyR : y ∈ TauCeti.reducedBoundary volume (⊤ : Opens W) Ω
      · by_cases hyU : y ∈ U
        · rw [indicator_of_mem hyR, indicator_of_mem (show y ∈ frontier Ω ∩ U from
              ⟨TauCeti.reducedBoundary_subset_frontier hyR, hyU⟩),
            TauCeti.outerNormalBorel_of_mem hyR]
        · rw [indicator_of_mem hyR,
            indicator_of_notMem (show y ∉ frontier Ω ∩ U from fun h ↦ hyU h.2),
            image_eq_zero_of_notMem_tsupport (fun hm ↦ hyU (hψ_supp hm)), inner_zero_left]
      · by_cases hyFU : y ∈ frontier Ω ∩ U
        · rw [indicator_of_notMem hyR, indicator_of_mem hyFU,
            TauCeti.outerNormalBorel_of_notMem hyR, inner_zero_right]
        · rw [indicator_of_notMem hyR, indicator_of_notMem hyFU]
    obtain ⟨C, hC⟩ := hg_cpt.exists_bound_of_continuous hg_cd.continuous
    have hint_of {w : W → W} (hwm : Measurable w) (hwb : ∀ x, ‖w x‖ ≤ 1) :
        Integrable (fun x ↦ ⟪ψ x, w x⟫_ℝ) μU :=
      Integrable.mono' (integrable_const (max C 0 * ‖v‖)) (continuous_inner.measurable.comp
          (hψ_cd.continuous.measurable.prodMk hwm)).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (abs_real_inner_le_norm _ _).trans <| by
          have : ‖ψ x‖ ≤ max C 0 * ‖v‖ := (norm_smul _ _).trans_le
            (mul_le_mul_of_nonneg_right ((hC x).trans (le_max_left _ _)) (norm_nonneg _))
          simpa [mul_one] using mul_le_mul this (hwb x) (norm_nonneg _) (by positivity))
    have hsub := sub_eq_zero.2 <| hGG_μU.symm.trans
      (chart_setIntegral_trace_fderiv_eq hΩopen hc hψ_cd hg_cpt.smul_right hψ_supp)
    rw [← integral_sub (hint_of TauCeti.measurable_outerNormalBorel
        (norm_outerNormalBorel_le_one Ω))
      (hint_of hνc_meas fun x ↦ (norm_chartNormal e φ x).le)] at hsub
    refine (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)).symm.trans hsub
    simp only [ψ, real_inner_smul_left, inner_sub_right]; ring
  let B := stdOrthonormalBasis ℝ W
  have hae_coord (i : Fin (finrank ℝ W)) : ∀ᵐ x ∂μU, x ∈ U →
      ⟪B i, TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x - chartNormal e φ x⟫_ℝ = 0 := by
    have hint : Integrable (fun x ↦
        ⟪B i, TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x - chartNormal e φ x⟫_ℝ) μU :=
      Integrable.mono' (integrable_const (2 : ℝ))
        (continuous_inner.measurable.comp (measurable_const.prodMk
          (TauCeti.measurable_outerNormalBorel.sub hνc_meas))).aestronglyMeasurable
        (Eventually.of_forall fun x ↦ (abs_real_inner_le_norm _ _).trans <| by
          rw [B.orthonormal.1 i, one_mul]; linarith [
            norm_sub_le (TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x) (chartNormal e φ x),
            norm_outerNormalBorel_le_one Ω x, norm_chartNormal e φ x])
    exact ((TauCeti.isOpen_normalCylinder a b).preimage e.continuous
      ).ae_eq_zero_of_integral_contDiff_smul_eq_zero hint.integrableOn.locallyIntegrableOn
        fun g hcd hcpt hsupp ↦ by simpa only [smul_eq_mul] using hpair g (B i) hcd hcpt hsupp
  filter_upwards [ae_all_iff.2 hae_coord,
    ae_restrict_mem (TauCeti.measurableSet_frontier_inter_preimage_normalCylinder Ω e a b)]
    with x hx hxFU
  have hdiff0 : TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x = chartNormal e φ x :=
    sub_eq_zero.1 <| by
      rw [← B.sum_repr' (TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x - chartNormal e φ x)]
      exact Finset.sum_eq_zero fun i _ ↦ by rw [hx i hxFU.2, zero_smul]
  by_contra hnot
  have h0 : ‖TauCeti.outerNormalBorel volume (⊤ : Opens W) Ω x‖ = 0 := by
    rw [TauCeti.outerNormalBorel_of_notMem hnot, norm_zero]
  rw [hdiff0, norm_chartNormal] at h0; exact one_ne_zero h0
end EpigraphGaussGreen

/-- The topological frontier of every bounded Lipschitz domain `Ω ⊆ ℝ^d` has volume zero. -/
theorem IsBoundedLipschitzDomain.volume_frontier_eq_zero {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    volume (frontier Ω) = 0 := by
  have hd : 0 < d := hΩ.dim_pos; let e := TauCeti.PDE.euclideanSplitEquiv hd
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  have hfr_img : volume (frontier (e '' Ω)) = 0 := by
    obtain ⟨t, ec, φ, a, b, hchart, hcover⟩ := hLD.exists_finset_isLipschitzChartWith_cover hbdd
    have hsub : frontier (e '' Ω) ⊆ ⋃ x ∈ t, (ec x) ⁻¹' {z | z.fst = φ x z.snd} := fun z hz ↦ by
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcover hz)
      exact mem_iUnion₂.2 ⟨x, hxt,
        (hchart x hxt).2.2.toIsLipschitzChart.fst_apply_eq_of_mem_frontier hz hzx⟩
    refine measure_mono_null hsub (measure_biUnion_null_iff t.countable_toSet |>.2 fun x hx ↦ ?_)
    have hmeas : MeasurableSet
        {z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) | z.fst = φ x z.snd} :=
      measurableSet_eq_fun (WithLp.prod_continuous_ofLp 2 ℝ _).fst.measurable
        ((hchart x hx).2.2.lipschitzWith.continuous.comp
          (WithLp.prod_continuous_ofLp 2 ℝ _).snd).measurable
    rw [(measurePreserving_affineIsometryEquiv_vol (ec x)).measure_preimage hmeas.nullMeasurableSet]
    exact volume_normalGraph_eq_zero (hchart x hx).2.2.lipschitzWith.continuous
  rwa [← preimage_frontier_image_lie e Ω,
    (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hd).measure_preimage
      isClosed_frontier.measurableSet.nullMeasurableSet]

/-- Surface-a.e. frontier point of a bounded Lipschitz domain `Ω ⊆ ℝ^d` lies in `∂*Ω`. -/
theorem IsBoundedLipschitzDomain.ae_mem_reducedBoundary {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, x ∈ TauCeti.reducedBoundary volume ⊤ Ω := by
  have hd : 0 < d := hΩ.dim_pos; let e := TauCeti.PDE.euclideanSplitEquiv hd
  obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let E := EuclideanSpace ℝ (Fin (d - 1)); let W := WithLp 2 (ℝ × E)
  have hae_img : ∀ᵐ z ∂(μHE[finrank ℝ E] : Measure W).restrict (frontier (e '' Ω)),
      z ∈ TauCeti.reducedBoundary volume (⊤ : Opens W) (e '' Ω) := by
    obtain ⟨t, ec, φ, a, b, hchart, hcover⟩ := hLD.exists_finset_isLipschitzChartWith_cover hbdd
    rw [ae_mem_restrict_iff_diff_null TauCeti.measurableSet_reducedBoundary_measurability]
    refine measure_mono_null (fun z ⟨hzF, hzR⟩ ↦ by
      obtain ⟨x, hxt, hzx⟩ := mem_iUnion₂.1 (hcover hzF)
      exact mem_iUnion₂.2 ⟨x, hxt, ⟨hzF, hzx⟩, hzR⟩)
      (measure_biUnion_null_iff t.countable_toSet |>.2 fun x hx ↦
        (ae_mem_restrict_iff_diff_null TauCeti.measurableSet_reducedBoundary_measurability).1
          (chart_ae_mem_reducedBoundary hLD hbdd (hchart x hx).2.2))
  have hmp_surf : MeasurePreserving e (TauCeti.PDE.euclideanSurfaceMeasure Ω)
      ((μHE[finrank ℝ E] : Measure W).restrict (frontier (e '' Ω))) := by
    rw [finrank_euclideanSpace_fin, TauCeti.PDE.euclideanSurfaceMeasure_def,
      ← preimage_frontier_image_lie e Ω]
    exact (measurePreserving_affineIsometryEquiv_eucH (d - 1)
      e.toAffineIsometryEquiv).restrict_preimage isClosed_frontier.measurableSet
  filter_upwards [hmp_surf.quasiMeasurePreserving.ae hae_img] with x hx
  have hmem := (TauCeti.mem_reducedBoundary_preimage_lie e
    (TauCeti.PDE.measurePreserving_euclideanSplitEquiv hd) (Ω := (⊤ : Opens W))
    (s := e '' Ω) (x := x)).2 hx
  rwa [show Opens.comap (e : C(EuclideanSpace ℝ (Fin d), W)) (⊤ : Opens W) = ⊤ from rfl,
    preimage_image_eq Ω e.injective] at hmem

/-- Restriction of `μHE[d - 1]` to `∂*Ω` equals `TauCeti.PDE.euclideanSurfaceMeasure Ω`. -/
theorem IsBoundedLipschitzDomain.restrict_reducedBoundary_eq_euclideanSurfaceMeasure {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))).restrict
      (TauCeti.reducedBoundary volume ⊤ Ω) = TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
  refine Measure.restrict_congr_set (ae_eq_set.2 ⟨measure_mono_null
    (fun _ hx ↦ absurd (TauCeti.reducedBoundary_subset_frontier hx.1) hx.2) measure_empty, ?_⟩)
  have h := hΩ.ae_mem_reducedBoundary
  rwa [TauCeti.PDE.euclideanSurfaceMeasure_def,
    ae_mem_restrict_iff_diff_null TauCeti.measurableSet_reducedBoundary_measurability] at h

/-- On a bounded Lipschitz domain `Ω ⊆ ℝ^d`, `‖lipschitzOutwardNormal Ω x‖ = 1` surface-a.e. -/
theorem IsBoundedLipschitzDomain.norm_lipschitzOutwardNormal_ae {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω) :
    ∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure Ω, ‖lipschitzOutwardNormal Ω x‖ = 1 := by
  filter_upwards [hΩ.ae_mem_reducedBoundary] with x hx
  rw [lipschitzOutwardNormal_apply, TauCeti.outerNormalBorel_of_mem hx]
  exact TauCeti.norm_outerNormal hx

/-- **Exact Gauss–Green divergence theorem on bounded Lipschitz domains.** -/
theorem IsBoundedLipschitzDomain.integral_trace_fderiv_eq_surfaceIntegral {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsBoundedLipschitzDomain Ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : ContDiff ℝ 1 φ) :
    ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ y, ⟪φ y, lipschitzOutwardNormal Ω y⟫_ℝ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  have hKc : IsCompact (closure Ω) :=
    isCompact_of_isClosed_isBounded isClosed_closure (isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  obtain ⟨χ, hχ, _, hχ1, hχc, _⟩ := hKc.exists_contDiff_cutoff isOpen_univ (subset_univ _)
  have h_eq_on (x) (hx : x ∈ closure Ω) : (χ • φ) =ᶠ[𝓝 x] φ := by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hx)] with y hy
    change χ y • φ y = φ y; simp [show χ y = 1 from interior_subset hy]
  have hGG := hΩ.hasLocallyFinitePerimeterOn.integral_trace_fderiv_eq_integral_inner_outerNormal
    ((hχ.of_le (by simp)).smul hφ) hχc.smul_right (subset_univ _)
  have hLHS : ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ φ x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      ∫ x in Ω, LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
        (fderiv ℝ (χ • φ) x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :=
    setIntegral_congr_fun hΩ.isOpen.measurableSet fun x hx ↦ by
      rw [(h_eq_on x (subset_closure hx)).fderiv_eq]
  have hRHS : ∫ y in TauCeti.reducedBoundary volume ⊤ Ω,
        ⟪(χ • φ) y, TauCeti.outerNormal volume ⊤ Ω y⟫_ℝ ∂μHE[d - 1] =
      ∫ y, ⟪φ y, lipschitzOutwardNormal Ω y⟫_ℝ ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
    rw [← hΩ.restrict_reducedBoundary_eq_euclideanSurfaceMeasure]
    refine setIntegral_congr_fun TauCeti.measurableSet_reducedBoundary_measurability fun y hy ↦ ?_
    rw [(h_eq_on y (frontier_subset_closure
      (TauCeti.reducedBoundary_subset_frontier hy))).eq_of_nhds,
      lipschitzOutwardNormal_apply, TauCeti.outerNormalBorel_of_mem hy]
  rw [hLHS, hGG, finrank_euclideanSpace_fin, hRHS]
end ExactGaussGreen

/-! ### 2. Three-Dimensional Euclidean Cross Product and `C¹` Curl Integration by Parts -/
section CrossProductAndC1CurlIBP
/-- The real three-dimensional vector cross product on `Euclid3`. -/
def euclid3Cross (u v : Euclid3) : Euclid3 := WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)

/-- Unfolding definition of `euclid3Cross`. -/
theorem euclid3Cross_def (u v : Euclid3) :
    euclid3Cross u v = WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp) := by rfl

@[simp, grind =] theorem euclid3Cross_apply_zero (u v : Euclid3) :
    euclid3Cross u v 0 = u 1 * v 2 - u 2 * v 1 := by rfl

@[simp, grind =] theorem euclid3Cross_apply_one (u v : Euclid3) :
    euclid3Cross u v 1 = u 2 * v 0 - u 0 * v 2 := by rfl

@[simp, grind =] theorem euclid3Cross_apply_two (u v : Euclid3) :
    euclid3Cross u v 2 = u 0 * v 1 - u 1 * v 0 := by rfl

@[simp] theorem euclid3Cross_zero_left (v : Euclid3) : euclid3Cross 0 v = 0 := by
  ext i; fin_cases i <;> simp

@[simp] theorem euclid3Cross_zero_right (u : Euclid3) : euclid3Cross u 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Skew-symmetry `u × v = -(v × u)` of `euclid3Cross`. -/
theorem euclid3Cross_anticomm (u v : Euclid3) : euclid3Cross u v = -euclid3Cross v u := by
  ext i; fin_cases i <;> simp <;> ring

@[simp] theorem euclid3Cross_self (u : Euclid3) : euclid3Cross u u = 0 := by
  ext i; fin_cases i <;> simp <;> ring

theorem euclid3Cross_add_left (u₁ u₂ v : Euclid3) :
    euclid3Cross (u₁ + u₂) v = euclid3Cross u₁ v + euclid3Cross u₂ v := by
  ext i; fin_cases i <;> simp <;> ring

theorem euclid3Cross_add_right (u v₁ v₂ : Euclid3) :
    euclid3Cross u (v₁ + v₂) = euclid3Cross u v₁ + euclid3Cross u v₂ := by
  ext i; fin_cases i <;> simp <;> ring

theorem euclid3Cross_smul_left (c : ℝ) (u v : Euclid3) :
    euclid3Cross (c • u) v = c • euclid3Cross u v := by ext i; fin_cases i <;> simp <;> ring

theorem euclid3Cross_smul_right (c : ℝ) (u v : Euclid3) :
    euclid3Cross u (c • v) = c • euclid3Cross u v := by ext i; fin_cases i <;> simp <;> ring

/-- Lagrange's identity `‖u × v‖² = ‖u‖² ‖v‖² - ⟪u, v⟫²`. -/
theorem norm_euclid3Cross_sq (u v : Euclid3) :
    ‖euclid3Cross u v‖ ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 - ⟪u, v⟫_ℝ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Fin.sum_univ_three, euclid3Cross_apply_zero, euclid3Cross_apply_one, euclid3Cross_apply_two,
    Real.norm_eq_abs, sq_abs]; ring

/-- Submultiplicativity `‖u × v‖ ≤ ‖u‖ * ‖v‖` of `euclid3Cross`. -/
theorem norm_euclid3Cross_le (u v : Euclid3) : ‖euclid3Cross u v‖ ≤ ‖u‖ * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _)), mul_pow,
    norm_euclid3Cross_sq]; linarith [sq_nonneg ⟪u, v⟫_ℝ]

/-- Cyclic triple-product identity `⟪a × b, c⟫ = ⟪a, b × c⟫`. -/
theorem inner_euclid3Cross_left (a b c : Euclid3) :
    ⟪euclid3Cross a b, c⟫_ℝ = ⟪a, euclid3Cross b c⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    euclid3Cross_apply_zero, euclid3Cross_apply_one, euclid3Cross_apply_two]; ring

/-- Skew-symmetric triple-product identity `⟪a, b × c⟫ = -⟪b × a, c⟫`. -/
theorem inner_euclid3Cross_right (a b c : Euclid3) :
    ⟪a, euclid3Cross b c⟫_ℝ = -⟪euclid3Cross b a, c⟫_ℝ := by
  rw [← inner_euclid3Cross_left, euclid3Cross_anticomm, inner_neg_left]

/-- Swapping the last two arguments in the scalar triple product negates it. -/
theorem inner_euclid3Cross_swap (a b c : Euclid3) :
    ⟪euclid3Cross a b, c⟫_ℝ = -⟪euclid3Cross a c, b⟫_ℝ := by
  rw [inner_euclid3Cross_left, euclid3Cross_anticomm b c, inner_neg_right, inner_euclid3Cross_left]

@[simp] theorem inner_euclid3Cross_self_left (a b : Euclid3) : ⟪euclid3Cross a b, a⟫_ℝ = 0 := by
  rw [inner_euclid3Cross_swap, euclid3Cross_self, inner_zero_left, neg_zero]

@[simp] theorem inner_euclid3Cross_self_right (a b : Euclid3) : ⟪euclid3Cross a b, b⟫_ℝ = 0 := by
  rw [inner_euclid3Cross_left, euclid3Cross_self, inner_zero_right]

/-- Vector triple-product ("BAC-CAB") identity `a × (b × c) = ⟪a, c⟫ • b - ⟪a, b⟫ • c`. -/
theorem euclid3Cross_double (a b c : Euclid3) :
    euclid3Cross a (euclid3Cross b c) = ⟪a, c⟫_ℝ • b - ⟪a, b⟫_ℝ • c := by
  ext i; fin_cases i <;>
  · simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, euclid3Cross_apply_zero,
      euclid3Cross_apply_one, euclid3Cross_apply_two, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]; ring

/-- The continuous bilinear map bundling `euclid3Cross`. -/
def euclid3CrossL : Euclid3 →L[ℝ] Euclid3 →L[ℝ] Euclid3 :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦ ⟨⟨fun v ↦ euclid3Cross u v, euclid3Cross_add_right u⟩,
        fun c v ↦ euclid3Cross_smul_right c u v⟩
      map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ euclid3Cross_add_left u₁ u₂ v
      map_smul' := fun c u ↦ LinearMap.ext fun v ↦ euclid3Cross_smul_left c u v }
    1 fun u v ↦ by simpa [one_mul] using norm_euclid3Cross_le u v

@[simp, grind =] theorem euclid3CrossL_apply (u v : Euclid3) :
    euclid3CrossL u v = euclid3Cross u v := by rfl

/-- Joint continuity of `euclid3Cross`. -/
theorem continuous_euclid3Cross : Continuous (fun p : Euclid3 × Euclid3 ↦ euclid3Cross p.1 p.2) :=
  euclid3CrossL.isBoundedBilinearMap.continuous

/-- Divergence of a 3D `C¹` cross product: `div (u × Φ) = ⟪curl u, Φ⟫ - ⟪u, curl Φ⟫`. -/
theorem trace_fderiv_euclid3Cross {u Φ : Euclid3 → Euclid3}
    (hu : ContDiff ℝ 1 u) (hΦ : ContDiff ℝ 1 Φ) (x : Euclid3) :
    LinearMap.trace ℝ Euclid3
        (fderiv ℝ (fun y ↦ euclid3Cross (u y) (Φ y)) x : Euclid3 →ₗ[ℝ] Euclid3) =
      ⟪classicalCurlReal u x, Φ x⟫_ℝ - ⟪u x, classicalCurlReal Φ x⟫_ℝ := by
  have hw : ContDiff ℝ 1 (fun y ↦ euclid3Cross (u y) (Φ y)) :=
    euclid3CrossL.isBoundedBilinearMap.contDiff.comp (hu.prodMk hΦ)
  have htr : LinearMap.trace ℝ Euclid3
        (fderiv ℝ (fun y ↦ euclid3Cross (u y) (Φ y)) x : Euclid3 →ₗ[ℝ] Euclid3) =
      ∑ i : Fin 3, partialDerivReal i (fun y ↦ euclid3Cross (u y) (Φ y) i) x := by
    rw [LinearMap.trace_eq_sum_inner _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcomp : HasFDerivAt (fun y ↦ euclid3Cross (u y) (Φ y) i)
        ((EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).comp
          (fderiv ℝ (fun y ↦ euclid3Cross (u y) (Φ y)) x)) x :=
      (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).hasFDerivAt.comp x
        (hw.differentiable one_ne_zero x).hasFDerivAt
    rw [show EuclideanSpace.basisFun (Fin 3) ℝ i = EuclideanSpace.single i (1 : ℝ) from by
        ext j; simp [EuclideanSpace.basisFun_apply],
      real_inner_comm, EuclideanSpace.inner_single_right, one_mul, conj_trivial,
      partialDerivReal_apply, hcomp.fderiv]; rfl
  have hdu (j : Fin 3) : DifferentiableAt ℝ (fun y ↦ u y j) x :=
    (EuclideanSpace.proj j : Euclid3 →L[ℝ] ℝ).differentiableAt.comp x
      (hu.differentiable one_ne_zero x)
  have hdΦ (k : Fin 3) : DifferentiableAt ℝ (fun y ↦ Φ y k) x :=
    (EuclideanSpace.proj k : Euclid3 →L[ℝ] ℝ).differentiableAt.comp x
      (hΦ.differentiable one_ne_zero x)
  have hprod (i j k : Fin 3) : partialDerivReal i (fun y ↦ u y j * Φ y k) x =
      partialDerivReal i (fun y ↦ u y j) x * Φ x k + u x j * partialDerivReal i (fun y ↦ Φ y k) x :=
    by rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply,
        ((hdu j).hasFDerivAt.fun_mul (hdΦ k).hasFDerivAt).fderiv]
       simp only [add_apply, smul_apply, smul_eq_mul]; ring
  have hsub (i j₁ k₁ j₂ k₂ : Fin 3) :
      partialDerivReal i (fun y ↦ u y j₁ * Φ y k₁ - u y j₂ * Φ y k₂) x =
        partialDerivReal i (fun y ↦ u y j₁ * Φ y k₁) x -
          partialDerivReal i (fun y ↦ u y j₂ * Φ y k₂) x := by
    have hfd : HasFDerivAt (fun y ↦ u y j₁ * Φ y k₁ - u y j₂ * Φ y k₂)
        (fderiv ℝ (fun y ↦ u y j₁ * Φ y k₁) x - fderiv ℝ (fun y ↦ u y j₂ * Φ y k₂) x) x :=
      ((hdu j₁).mul (hdΦ k₁)).hasFDerivAt.fun_sub ((hdu j₂).mul (hdΦ k₂)).hasFDerivAt
    rw [partialDerivReal_apply, partialDerivReal_apply, partialDerivReal_apply, hfd.fderiv]; rfl
  rw [htr, Fin.sum_univ_three]
  simp only [euclid3Cross_apply_zero, euclid3Cross_apply_one, euclid3Cross_apply_two, hsub, hprod,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
    classicalCurlReal_apply_zero, classicalCurlReal_apply_one, classicalCurlReal_apply_two]; ring

/-- **3D `C¹` curl integration by parts on bounded Lipschitz domains.** -/
theorem IsBoundedLipschitzDomain.integral_curl_ibp_contDiff {Ω : Set Euclid3}
    (hΩ : IsBoundedLipschitzDomain Ω) {u Φ : Euclid3 → Euclid3}
    (hu : ContDiff ℝ 1 u) (hΦ : ContDiff ℝ 1 Φ) :
    ∫ x in Ω, (⟪classicalCurlReal u x, Φ x⟫_ℝ - ⟪u x, classicalCurlReal Φ x⟫_ℝ) =
      -∫ y, ⟪euclid3Cross (u y) (lipschitzOutwardNormal Ω y), Φ y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure Ω := by
  have hw : ContDiff ℝ 1 (fun y ↦ euclid3Cross (u y) (Φ y)) :=
    euclid3CrossL.isBoundedBilinearMap.contDiff.comp (hu.prodMk hΦ)
  rw [setIntegral_congr_fun hΩ.isOpen.measurableSet fun x _ ↦
      (trace_fderiv_euclid3Cross hu hΦ x).symm,
    hΩ.integral_trace_fderiv_eq_surfaceIntegral hw, ← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun y ↦ inner_euclid3Cross_swap _ _ _)
end CrossProductAndC1CurlIBP

/-! ### 3. Euclidean Scalar and Vector `H¹` Frontier Trace Operators -/
section FrontierTraces
private abbrev splitOpens {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Opens (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))) :=
  ⟨TauCeti.PDE.euclideanSplitEquiv hd '' (Ω : Set _),
    (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.isOpenMap _ Ω.isOpen⟩

private lemma splitOpens_eq_preimage {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (splitOpens hd Ω : Set _) =
      (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv.symm ⁻¹' (Ω : Set _) :=
  (TauCeti.PDE.euclideanSplitEquiv hd).toEquiv.image_eq_preimage_symm _

private lemma preimage_splitOpens {d : ℕ} (hd : 0 < d) (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    (Ω : Set _) =
      (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv ⁻¹' (splitOpens hd Ω : Set _) :=
  ((TauCeti.PDE.euclideanSplitEquiv hd).injective.preimage_image _).symm

private lemma measurePreserving_euclideanSplitEquiv_surface {d : ℕ} (hd : 0 < d)
    (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    MeasurePreserving (TauCeti.PDE.euclideanSplitEquiv hd)
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      ((μHE[finrank ℝ (EuclideanSpace ℝ (Fin (d - 1)))] :
          Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))))).restrict
        (frontier (splitOpens hd Ω : Set _))) := by
  let e := TauCeti.PDE.euclideanSplitEquiv hd
  rw [finrank_euclideanSpace_fin, TauCeti.PDE.euclideanSurfaceMeasure_def]
  change MeasurePreserving e ((μHE[d - 1]).restrict (frontier (Ω : Set _)))
    ((μHE[d - 1]).restrict (frontier (e '' (Ω : Set _))))
  rw [← preimage_frontier_image_lie e (Ω : Set _)]
  exact (measurePreserving_affineIsometryEquiv_eucH (d - 1)
    e.toAffineIsometryEquiv).restrict_preimage isClosed_frontier.measurableSet

private def singleCompLpL {d : ℕ} {α : Type*} [MeasurableSpace α] (μ : Measure α) (i : Fin d) :
    Lp ℝ 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 μ :=
  (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
    (EuclideanSpace.single i (1 : ℝ))).compLpL 2 μ

private lemma sum_singleCompLpL_apply_ae {d : ℕ} {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f : Fin d → Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (∑ i : Fin d, singleCompLpL μ i (f i)) x = WithLp.toLp 2 (fun i ↦ f i x) := by
  have hsingle (i : Fin d) : ∀ᵐ x ∂μ,
      singleCompLpL μ i (f i) x = f i x • EuclideanSpace.single i (1 : ℝ) :=
    (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
      (EuclideanSpace.single i (1 : ℝ))).coeFn_compLpL (f i)
  filter_upwards [Lp.coeFn_finsetSum (μ := μ) Finset.univ (fun i ↦ singleCompLpL μ i (f i)),
    ae_all_iff.2 hsingle] with x hx hcomp
  rw [hx, Finset.sum_apply]; ext j
  change EuclideanSpace.proj j (∑ i : Fin d, singleCompLpL μ i (f i) x) = f j x; rw [map_sum]
  have hterm (i : Fin d) : EuclideanSpace.proj j (singleCompLpL μ i (f i) x) =
      if j = i then f i x else 0 := by
    change (singleCompLpL μ i (f i) x) j = _; rw [hcomp i]; simp [PiLp.single_apply]
  simp only [hterm, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
variable {d : ℕ} (hd : 0 < d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
/-- **Euclidean scalar `H¹` frontier trace operator** `W^{1,2}(Ω) →L[ℝ] L²(∂Ω, σ_Ω)`. -/
def euclidFrontierTraceL : TauCeti.W1p volume Ω 2 →L[ℝ]
    Lp ℝ 2 (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  let hEx := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  ((Lp.compMeasurePreservingₗᵢ (E := ℝ) (p := 2) ℝ (TauCeti.PDE.euclideanSplitEquiv hd)
      (measurePreserving_euclideanSplitEquiv_surface hd Ω)).toContinuousLinearMap).comp
    ((TauCeti.W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
        hEx.choose_spec.1 hEx.choose_spec.2).comp
      (TauCeti.W1p.compAffineIsometryEquivL (p := 2)
        (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv.symm
        (splitOpens_eq_preimage hd Ω)))

/-- Trace compatibility with `ContinuousOn f (closure Ω)` for `euclidFrontierTraceL`. -/
theorem euclidFrontierTraceL_ae_eq_of_continuousOn {u : TauCeti.W1p volume Ω 2}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] f) :
    euclidFrontierTraceL hd hΩ u =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  let e := (TauCeti.PDE.euclideanSplitEquiv hd).toAffineIsometryEquiv
  let hEx := TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  let hmp := measurePreserving_euclideanSplitEquiv_surface hd Ω
  let u' := TauCeti.W1p.compAffineIsometryEquivL e.symm (splitOpens_eq_preimage hd Ω) u
  have hsymm (x) : e.symm (TauCeti.PDE.euclideanSplitEquiv hd x) = x := e.symm_apply_apply x
  have hcl : MapsTo e.symm (closure (splitOpens hd Ω : Set _)) (closure (Ω : Set _)) := fun y hy ↦
    by change y ∈ closure ((TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph '' (Ω : Set _)) at hy
       rw [← (TauCeti.PDE.euclideanSplitEquiv hd).toHomeomorph.image_closure] at hy
       rcases hy with ⟨x, hx, rfl⟩; change e.symm (TauCeti.PDE.euclideanSplitEquiv hd x) ∈ _
       rwa [hsymm x]
  have hmp_vol : MeasurePreserving e.symm
      (volume.restrict (splitOpens hd Ω : Set _)) (volume.restrict (Ω : Set _)) := by
    have h1 := (measurePreserving_affineIsometryEquiv_vol e.symm).restrict_preimage
      Ω.isOpen.measurableSet
    rwa [(splitOpens_eq_preimage hd Ω).symm] at h1
  have htr' := TauCeti.W1p.frontierTrace_ae_eq_of_continuousOn (Ω := splitOpens hd Ω) (p := 2)
    (by simp) hEx.choose_spec.1 hEx.choose_spec.2 (hf.comp e.symm.continuous.continuousOn hcl)
    ((TauCeti.W1p.value_compAffineIsometryEquivL_ae e.symm (splitOpens_eq_preimage hd Ω) u).trans
      (hmp_vol.quasiMeasurePreserving.ae hu))
  filter_upwards [Lp.coeFn_compMeasurePreserving (TauCeti.W1p.frontierTrace (Ω := splitOpens hd Ω)
      (p := 2) (by simp) hEx.choose_spec.1 hEx.choose_spec.2 u') hmp,
    hmp.quasiMeasurePreserving.ae htr'] with x hx1 hx2
  change (Lp.compMeasurePreserving (TauCeti.PDE.euclideanSplitEquiv hd) hmp
    (TauCeti.W1p.frontierTrace (Ω := splitOpens hd Ω) (p := 2) (by simp)
      hEx.choose_spec.1 hEx.choose_spec.2 u')) x = f x
  rw [hx1, Function.comp_apply, hx2, Function.comp_apply, hsymm x]

/-- **Euclidean vector `H¹` frontier trace operator** `SobolevH1Vec Ω →L[ℝ] L²(∂Ω, ℝ^d)`. -/
def vecEuclidFrontierTraceL : TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
    Lp (EuclideanSpace ℝ (Fin d)) 2
      (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d, (singleCompLpL
    (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) i).comp
      ((euclidFrontierTraceL hd hΩ).comp (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.W1p volume Ω 2) i))

/-- Coordinatewise a.e. formula for `vecEuclidFrontierTraceL`. -/
theorem vecEuclidFrontierTraceL_apply_ae (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))),
      vecEuclidFrontierTraceL hd hΩ u y =
        WithLp.toLp 2 (fun i : Fin d ↦ euclidFrontierTraceL hd hΩ (u i) y) := by
  rw [show vecEuclidFrontierTraceL hd hΩ u = ∑ i : Fin d, singleCompLpL
        (TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) i
        (euclidFrontierTraceL hd hΩ (u i)) from by
      simp only [vecEuclidFrontierTraceL, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, PiLp.proj_apply]]
  exact sum_singleCompLpL_apply_ae _ _

/-- Trace compatibility with `ContinuousOn f (closure Ω)` for `vecEuclidFrontierTraceL`. -/
theorem vecEuclidFrontierTraceL_ae_eq_of_continuousOn {u : TauCeti.PDE.SobolevH1Vec Ω}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hf : ContinuousOn f (closure (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (hu : ∀ i : Fin d, TauCeti.W1p.value (u i) =ᵐ[
      volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))] fun x ↦ f x i) :
    vecEuclidFrontierTraceL hd hΩ u =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))] f := by
  filter_upwards [vecEuclidFrontierTraceL_apply_ae hd hΩ u,
    ae_all_iff.2 fun i : Fin d ↦ euclidFrontierTraceL_ae_eq_of_continuousOn hd hΩ
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).continuous.comp_continuousOn hf)
      (hu i)] with y hy hfi
  rw [hy]; ext i; exact hfi i
end FrontierTraces

/-! ### 4. Vector `H¹` Value/Curl Operators, `H¹` Curl IBP, and Lipschitz Multiplier Lifting -/
section SobolevCurlAndLifting
/-- Continuous linear map bundling `u : SobolevH1Vec Ω` into `Lp (ℝ^d) 2 (volume.restrict Ω)`. -/
def sobolevH1VecValueEuclidL {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
  ∑ i : Fin d, (singleCompLpL (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) i).comp
    (TauCeti.W1p.valueL.comp (PiLp.proj 2 (fun _ : Fin d ↦ TauCeti.W1p volume Ω 2) i))

/-- Coordinatewise a.e. formula for `sobolevH1VecValueEuclidL`. -/
theorem sobolevH1VecValueEuclidL_apply_ae {d : ℕ} (Ω : Opens (EuclideanSpace ℝ (Fin d)))
    (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), sobolevH1VecValueEuclidL Ω u x =
      WithLp.toLp 2 (fun i : Fin d ↦ TauCeti.W1p.value (u i) x) := by
  rw [show sobolevH1VecValueEuclidL Ω u = ∑ i : Fin d,
        singleCompLpL (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) i
          (TauCeti.W1p.value (u i)) from by
      simp only [sobolevH1VecValueEuclidL, FunLike.coe_sum, Finset.sum_apply,
        ContinuousLinearMap.comp_apply, TauCeti.W1p.valueL_apply, PiLp.proj_apply]]
  exact sum_singleCompLpL_apply_ae _ _

/-- Bounded weak curl operator `curl : H¹(Ω; ℝ³) →L[ℝ] L²(Ω; ℝ³)` on `SobolevH1Vec Ω`. -/
def sobolevH1VecCurlL (Ω : Opens Euclid3) :
    TauCeti.PDE.SobolevH1Vec Ω →L[ℝ] Lp Euclid3 2 (volume.restrict (Ω : Set Euclid3)) :=
  let μ := volume.restrict (Ω : Set Euclid3)
  let p (i : Fin 3) := PiLp.proj 2 (fun _ : Fin 3 ↦ TauCeti.W1p volume Ω 2) i
  (singleCompLpL μ 0).comp ((TauCeti.PDE.w1pPartialDerivL 1).comp (p 2) -
      (TauCeti.PDE.w1pPartialDerivL 2).comp (p 1)) +
    (singleCompLpL μ 1).comp ((TauCeti.PDE.w1pPartialDerivL 2).comp (p 0) -
      (TauCeti.PDE.w1pPartialDerivL 0).comp (p 2)) +
    (singleCompLpL μ 2).comp ((TauCeti.PDE.w1pPartialDerivL 0).comp (p 1) -
      (TauCeti.PDE.w1pPartialDerivL 1).comp (p 0))

private lemma sum_three_singleCompLpL_apply_ae {α : Type*} [MeasurableSpace α]
    (μ : Measure α) (f0 f1 f2 : Lp ℝ 2 μ) :
    ∀ᵐ x ∂μ, (singleCompLpL μ (0 : Fin 3) f0 + singleCompLpL μ (1 : Fin 3) f1 +
      singleCompLpL μ (2 : Fin 3) f2) x = WithLp.toLp 2 ![f0 x, f1 x, f2 x] := by
  have h := sum_singleCompLpL_apply_ae μ ![f0, f1, f2]; rw [Fin.sum_univ_three] at h
  filter_upwards [h] with x hx; exact hx.trans (by ext i; fin_cases i <;> rfl)

private theorem sobolevH1VecCurlL_apply_ae (Ω : Opens Euclid3) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), sobolevH1VecCurlL Ω u x = WithLp.toLp 2
      ![TauCeti.PDE.w1pPartialDerivL 1 (u 2) x - TauCeti.PDE.w1pPartialDerivL 2 (u 1) x,
        TauCeti.PDE.w1pPartialDerivL 2 (u 0) x - TauCeti.PDE.w1pPartialDerivL 0 (u 2) x,
        TauCeti.PDE.w1pPartialDerivL 0 (u 1) x - TauCeti.PDE.w1pPartialDerivL 1 (u 0) x] := by
  let μ := volume.restrict (Ω : Set Euclid3)
  let c0 := TauCeti.PDE.w1pPartialDerivL 1 (u 2) - TauCeti.PDE.w1pPartialDerivL 2 (u 1)
  let c1 := TauCeti.PDE.w1pPartialDerivL 2 (u 0) - TauCeti.PDE.w1pPartialDerivL 0 (u 2)
  let c2 := TauCeti.PDE.w1pPartialDerivL 0 (u 1) - TauCeti.PDE.w1pPartialDerivL 1 (u 0)
  have heq : sobolevH1VecCurlL Ω u =
      singleCompLpL μ 0 c0 + singleCompLpL μ 1 c1 + singleCompLpL μ 2 c2 := by
    simp only [sobolevH1VecCurlL, add_apply, ContinuousLinearMap.comp_apply, sub_apply,
      PiLp.proj_apply, c0, c1, c2, μ]
  have h1 : ∀ᵐ x ∂μ, sobolevH1VecCurlL Ω u x = WithLp.toLp 2 ![c0 x, c1 x, c2 x] :=
    heq.symm ▸ sum_three_singleCompLpL_apply_ae μ c0 c1 c2
  filter_upwards [h1,
    Lp.coeFn_sub (TauCeti.PDE.w1pPartialDerivL 1 (u 2)) (TauCeti.PDE.w1pPartialDerivL 2 (u 1)),
    Lp.coeFn_sub (TauCeti.PDE.w1pPartialDerivL 2 (u 0)) (TauCeti.PDE.w1pPartialDerivL 0 (u 2)),
    Lp.coeFn_sub (TauCeti.PDE.w1pPartialDerivL 0 (u 1)) (TauCeti.PDE.w1pPartialDerivL 1 (u 0))]
    with x hx hs0 hs1 hs2
  exact hx.trans (by ext i; fin_cases i <;> [exact hs0; exact hs1; exact hs2])

/-- Zeroth coordinate a.e. formula `(curl u)_0 = ∂_1 u_2 - ∂_2 u_1` for `sobolevH1VecCurlL`. -/
theorem sobolevH1VecCurlL_apply_zero_ae (Ω : Opens Euclid3) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), sobolevH1VecCurlL Ω u x 0 =
      TauCeti.PDE.w1pPartialDerivL 1 (u 2) x - TauCeti.PDE.w1pPartialDerivL 2 (u 1) x := by
  filter_upwards [sobolevH1VecCurlL_apply_ae Ω u] with x hx; rw [hx]; rfl

/-- First coordinate a.e. formula `(curl u)_1 = ∂_2 u_0 - ∂_0 u_2` for `sobolevH1VecCurlL`. -/
theorem sobolevH1VecCurlL_apply_one_ae (Ω : Opens Euclid3) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), sobolevH1VecCurlL Ω u x 1 =
      TauCeti.PDE.w1pPartialDerivL 2 (u 0) x - TauCeti.PDE.w1pPartialDerivL 0 (u 2) x := by
  filter_upwards [sobolevH1VecCurlL_apply_ae Ω u] with x hx; rw [hx]; rfl

/-- Second coordinate a.e. formula `(curl u)_2 = ∂_0 u_1 - ∂_1 u_0` for `sobolevH1VecCurlL`. -/
theorem sobolevH1VecCurlL_apply_two_ae (Ω : Opens Euclid3) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set Euclid3), sobolevH1VecCurlL Ω u x 2 =
      TauCeti.PDE.w1pPartialDerivL 0 (u 1) x - TauCeti.PDE.w1pPartialDerivL 1 (u 0) x := by
  filter_upwards [sobolevH1VecCurlL_apply_ae Ω u] with x hx; rw [hx]; rfl

private lemma setIntegral_w1p_value_mul_partialDerivReal {Ω : Opens Euclid3}
    (w : TauCeti.W1p volume Ω 2) (j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn (Ω : Set Euclid3) φ) :
    ∫ x in (Ω : Set Euclid3), TauCeti.W1p.value w x * partialDerivReal j φ x =
      -∫ x in (Ω : Set Euclid3), TauCeti.PDE.w1pPartialDerivL j w x * φ x := by
  let ψ : 𝓓(Ω, ℝ) := TestFunction.mk φ hφ.2.1 hφ.1 hφ.2.2
  have hibp := ((TauCeti.hasWeakFDerivOn_iff.1 (TauCeti.W1p.hasWeakFDerivOn w))
    (EuclideanSpace.single j (1 : ℝ))).integral_lineDeriv_smul_eq_neg_integral_smul ψ
  have h1 : ∫ x, lineDeriv ℝ (ψ : Euclid3 → ℝ) x (EuclideanSpace.single j (1 : ℝ)) •
        TauCeti.W1p.value w x =
      ∫ x in (Ω : Set Euclid3), TauCeti.W1p.value w x * partialDerivReal j φ x := by
    rw [← TauCeti.setIntegral_lineDeriv_smul_eq_integral_lineDeriv_smul
      (v := EuclideanSpace.single j 1) ψ]
    refine setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ ?_
    simp only [smul_eq_mul, partialDerivReal_apply, mul_comm]; congr 1
    exact (hφ.2.1.differentiable (by simp) x).lineDeriv_eq_fderiv
  have h2 : ∫ x, (ψ : Euclid3 → ℝ) x •
        innerSL ℝ (TauCeti.W1p.gradient w x) (EuclideanSpace.single j (1 : ℝ)) =
      ∫ x in (Ω : Set Euclid3), TauCeti.PDE.w1pPartialDerivL j w x * φ x := by
    rw [← TauCeti.setIntegral_smul_eq_integral_smul ψ]; refine integral_congr_ae ?_
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j w] with x hx
    rw [hx, smul_eq_mul, innerSL_apply_apply, real_inner_comm, mul_comm]; rfl
  rw [← h1, hibp, h2]

/-- Every `u : SobolevH1Vec Ω` satisfies `HasRealWeakCurlOn Ω` via `sobolevH1VecCurlL`. -/
theorem sobolevH1VecValueEuclidL_hasRealWeakCurlOn (Ω : Opens Euclid3)
    (u : TauCeti.PDE.SobolevH1Vec Ω) : HasRealWeakCurlOn (Ω : Set Euclid3)
      (sobolevH1VecValueEuclidL Ω u) (sobolevH1VecCurlL Ω u) := by
  refine ⟨Lp.memLp _, Lp.memLp _, fun Φ hΦ ↦ ?_⟩; let μ := volume.restrict (Ω : Set Euclid3)
  let P (i j k : Fin 3) (x : Euclid3) : ℝ :=
    TauCeti.W1p.value (u i) x * partialDerivReal j (fun y ↦ Φ y k) x
  let Q (i j k : Fin 3) (x : Euclid3) : ℝ := TauCeti.PDE.w1pPartialDerivL j (u i) x * Φ x k
  have hP (i j k) : Integrable (P i j k) μ := (Lp.memLp (TauCeti.W1p.value (u i))).integrable_mul
    (((contDiff_partialDerivReal j (hΦ k).2.1).continuous.memLp_of_hasCompactSupport (p := 2)
      (hasCompactSupport_partialDerivReal j (hΦ k).1)).mono_measure Measure.restrict_le_self)
  have hQ (i j k) : Integrable (Q i j k) μ :=
    (Lp.memLp (TauCeti.PDE.w1pPartialDerivL j (u i))).integrable_mul
      (((hΦ k).2.1.continuous.memLp_of_hasCompactSupport (p := 2) (hΦ k).1).mono_measure
        Measure.restrict_le_self)
  have hsum6 {a b c d e f : Euclid3 → ℝ} (ha : Integrable a μ) (hb : Integrable b μ)
      (hc : Integrable c μ) (hd : Integrable d μ) (he : Integrable e μ) (hf : Integrable f μ) :
      ∫ x, ((a x - b x) + (c x - d x)) + (e x - f x) ∂μ =
        ((∫ x, a x ∂μ) - (∫ x, b x ∂μ)) + ((∫ x, c x ∂μ) - (∫ x, d x ∂μ)) +
          ((∫ x, e x ∂μ) - (∫ x, f x ∂μ)) := by
    have hab : Integrable (fun x ↦ a x - b x) μ := ha.sub hb
    have hcd : Integrable (fun x ↦ c x - d x) μ := hc.sub hd
    have habcd : Integrable (fun x ↦ (a x - b x) + (c x - d x)) μ := hab.add hcd
    have hef : Integrable (fun x ↦ e x - f x) μ := he.sub hf
    rw [integral_add habcd hef, integral_add hab hcd,
      integral_sub ha hb, integral_sub hc hd, integral_sub he hf]
  have hLHS : ∫ x in (Ω : Set Euclid3),
        ⟪sobolevH1VecValueEuclidL Ω u x, classicalCurlReal Φ x⟫_ℝ =
      ((∫ x, P 0 1 2 x ∂μ) - (∫ x, P 0 2 1 x ∂μ)) + ((∫ x, P 1 2 0 x ∂μ) - (∫ x, P 1 0 2 x ∂μ)) +
        ((∫ x, P 2 0 1 x ∂μ) - (∫ x, P 2 1 0 x ∂μ)) := by
    rw [← hsum6 (hP 0 1 2) (hP 0 2 1) (hP 1 2 0) (hP 1 0 2) (hP 2 0 1) (hP 2 1 0)]
    refine integral_congr_ae ?_; filter_upwards [sobolevH1VecValueEuclidL_apply_ae Ω u] with x hx
    rw [hx]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      classicalCurlReal_apply_zero, classicalCurlReal_apply_one, classicalCurlReal_apply_two,
      P]; ring
  have hRHS : ∫ x in (Ω : Set Euclid3), ⟪sobolevH1VecCurlL Ω u x, Φ x⟫_ℝ =
      ((∫ x, Q 2 1 0 x ∂μ) - (∫ x, Q 1 2 0 x ∂μ)) + ((∫ x, Q 0 2 1 x ∂μ) - (∫ x, Q 2 0 1 x ∂μ)) +
        ((∫ x, Q 1 0 2 x ∂μ) - (∫ x, Q 0 1 2 x ∂μ)) := by
    rw [← hsum6 (hQ 2 1 0) (hQ 1 2 0) (hQ 0 2 1) (hQ 2 0 1) (hQ 1 0 2) (hQ 0 1 2)]
    refine integral_congr_ae ?_; filter_upwards [sobolevH1VecCurlL_apply_zero_ae Ω u,
      sobolevH1VecCurlL_apply_one_ae Ω u, sobolevH1VecCurlL_apply_two_ae Ω u] with x h0 h1 h2
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three,
      h0, h1, h2, Q]; ring
  rw [hLHS, hRHS]; simp only [P, Q, μ, setIntegral_w1p_value_mul_partialDerivReal (u 0) 1 (hΦ 2),
    setIntegral_w1p_value_mul_partialDerivReal (u 0) 2 (hΦ 1),
    setIntegral_w1p_value_mul_partialDerivReal (u 1) 2 (hΦ 0),
    setIntegral_w1p_value_mul_partialDerivReal (u 1) 0 (hΦ 2),
    setIntegral_w1p_value_mul_partialDerivReal (u 2) 0 (hΦ 1),
    setIntegral_w1p_value_mul_partialDerivReal (u 2) 1 (hΦ 0)]; ring

/-- Componentwise weak curl identity `HasRealWeakCurlOn Ω` for `u : TauCeti.PDE.SobolevH1Vec Ω`. -/
theorem sobolevH1Vec_hasRealWeakCurlOn (Ω : Opens Euclid3) (u : TauCeti.PDE.SobolevH1Vec Ω) :
    HasRealWeakCurlOn (Ω : Set Euclid3)
      (fun x ↦ WithLp.toLp 2 fun i : Fin 3 ↦ TauCeti.W1p.value (u i) x)
      (sobolevH1VecCurlL Ω u) := by
  have h := sobolevH1VecValueEuclidL_hasRealWeakCurlOn Ω u
  have hae := sobolevH1VecValueEuclidL_apply_ae Ω u; refine ⟨h.1.ae_eq hae, h.2.1, fun Φ hΦ ↦ ?_⟩
  rw [← h.2.2 Φ hΦ]; refine integral_congr_ae ?_; filter_upwards [hae] with x hx; rw [hx]

private lemma crossNormal_memLp {Ω : Set Euclid3}
    (f : Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω)) :
    MemLp (fun y ↦ euclid3Cross (f y) (lipschitzOutwardNormal Ω y)) 2
      (TauCeti.PDE.euclideanSurfaceMeasure Ω) :=
  (Lp.memLp f).of_le (continuous_euclid3Cross.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable f).prodMk
        (measurable_lipschitzOutwardNormal Ω).aestronglyMeasurable))
    (Eventually.of_forall fun y ↦ (norm_euclid3Cross_le _ _).trans <| by
      simpa [mul_one] using mul_le_mul_of_nonneg_left
        (norm_lipschitzOutwardNormal_le_one Ω y) (norm_nonneg _))

private def crossNormalLpL {Ω : Set Euclid3} :
    Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) →L[ℝ]
      Lp Euclid3 2 (TauCeti.PDE.euclideanSurfaceMeasure Ω) := LinearMap.mkContinuous
  { toFun := fun f ↦ (crossNormal_memLp f).toLp _
    map_add' := fun f g ↦ Lp.ext <| by
      filter_upwards [(crossNormal_memLp (f + g)).coeFn_toLp,
        Lp.coeFn_add ((crossNormal_memLp f).toLp _) ((crossNormal_memLp g).toLp _),
        (crossNormal_memLp f).coeFn_toLp, (crossNormal_memLp g).coeFn_toLp, Lp.coeFn_add f g]
        with y hfg hadd hf hg hfg'
      rw [hfg, hadd, Pi.add_apply, hf, hg, hfg', Pi.add_apply, euclid3Cross_add_left]
    map_smul' := fun c f ↦ Lp.ext <| by
      filter_upwards [(crossNormal_memLp (c • f)).coeFn_toLp,
        Lp.coeFn_smul c ((crossNormal_memLp f).toLp _),
        (crossNormal_memLp f).coeFn_toLp, Lp.coeFn_smul c f] with y hcf hsm hf hcf'
      rw [hcf, RingHom.id_apply, hsm, Pi.smul_apply, hf, hcf', Pi.smul_apply,
        euclid3Cross_smul_left] } 1 fun f ↦ by
    rw [one_mul]; refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [(crossNormal_memLp f).coeFn_toLp] with y hy
    change ‖((crossNormal_memLp f).toLp _) y‖ ≤ ‖f y‖; rw [hy]
    exact (norm_euclid3Cross_le _ _).trans <| by
      simpa [mul_one] using mul_le_mul_of_nonneg_left
        (norm_lipschitzOutwardNormal_le_one Ω y) (norm_nonneg _)
section AffineComp
variable {F F' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup F'] [InnerProductSpace ℝ F']
  [FiniteDimensional ℝ F'] [MeasurableSpace F'] [BorelSpace F']
private lemma compAffineIsometryEquivL_surjective {U : Opens F} {V : Opens F'} (g : F ≃ᵃⁱ[ℝ] F')
    (hUV : (U : Set F) = g ⁻¹' V) (hVU : (V : Set F') = g.symm ⁻¹' U) :
    Function.Surjective (TauCeti.W1p.compAffineIsometryEquivL (p := 2) g hUV) := fun u ↦ by
  let u' := TauCeti.W1p.compAffineIsometryEquivL (p := 2) g.symm hVU u
  have hmp : MeasurePreserving g (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    have h1 := (measurePreserving_affineIsometryEquiv_vol g).restrict_preimage
      V.isOpen.measurableSet; rwa [← hUV] at h1
  refine ⟨u', TauCeti.W1p.ext_value (Lp.ext ?_)⟩
  filter_upwards [TauCeti.W1p.value_compAffineIsometryEquivL_ae g hUV u',
    hmp.quasiMeasurePreserving.ae (TauCeti.W1p.value_compAffineIsometryEquivL_ae g.symm hVU u)]
    with x h1 h2; rw [h1, h2, g.symm_apply_apply]

private lemma compAffineIsometryEquivL_ofTestFunction {U : Opens F} {V : Opens F'} (e : F ≃ₗᵢ[ℝ] F')
    (hUV : (U : Set F) = e.toAffineIsometryEquiv ⁻¹' V) (ψ : 𝓓((⊤ : Opens F'), ℝ)) :
    TauCeti.W1p.restrictL (le_top : U ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2
        (e.toContinuousLinearEquiv.symm.transportTestFunction (mapsTo_univ _ _) ψ)) =
      TauCeti.W1p.compAffineIsometryEquivL (p := 2) e.toAffineIsometryEquiv hUV
        (TauCeti.W1p.restrictL (le_top : V ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 ψ)) := by
  have hmp : MeasurePreserving e.toAffineIsometryEquiv
      (volume.restrict (U : Set F)) (volume.restrict (V : Set F')) := by
    have h1 := (measurePreserving_affineIsometryEquiv_vol e.toAffineIsometryEquiv).restrict_preimage
      V.isOpen.measurableSet; rwa [← hUV] at h1
  refine TauCeti.W1p.ext_value (Lp.ext ?_)
  filter_upwards [TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
      (le_top : U ≤ ⊤) _,
    TauCeti.W1p.value_compAffineIsometryEquivL_ae (p := 2) e.toAffineIsometryEquiv hUV _,
    hmp.quasiMeasurePreserving.ae (TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
      (p := 2) (le_top : V ≤ ⊤) ψ)] with x h1 h2 h3
  rw [h1, h2, h3]; simp [ContinuousLinearEquiv.transportTestFunction_apply]
end AffineComp
private lemma denseRange_w1p_euclid_of_testFunction {d : ℕ} (hd : 0 < d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    DenseRange (fun φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin d))), ℝ) ↦
      TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 φ)) := by
  let e := TauCeti.PDE.euclideanSplitEquiv hd; obtain ⟨L, hLD, hbdd⟩ :=
    TauCeti.PDE.IsBoundedLipschitzDomain.exists_isLipschitzDomainWith_image hΩ hd
  refine ((compAffineIsometryEquivL_surjective e.toAffineIsometryEquiv
      (preimage_splitOpens hd Ω) (splitOpens_eq_preimage hd Ω)).denseRange.comp
    (TauCeti.W1p.denseRange_restrictL_ofTestFunctionₗ_top (Ω := splitOpens hd Ω) (p := 2)
      (by simp) hLD hbdd) (TauCeti.W1p.compAffineIsometryEquivL (p := 2) e.toAffineIsometryEquiv
        (preimage_splitOpens hd Ω)).continuous).mono ?_
  rintro _ ⟨ψ, rfl⟩
  exact ⟨_, compAffineIsometryEquivL_ofTestFunction e (preimage_splitOpens hd Ω) ψ⟩

private lemma sobolevH1VecCurlL_ofTestFunction_ae (Ω : Opens Euclid3)
    (χ : Fin 3 → 𝓓((⊤ : Opens Euclid3), ℝ)) :
    let u : TauCeti.PDE.SobolevH1Vec Ω := WithLp.toLp 2 fun i ↦
      TauCeti.W1p.restrictL le_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ i))
    sobolevH1VecCurlL Ω u =ᵐ[volume.restrict (Ω : Set Euclid3)]
      classicalCurlReal (fun x ↦ WithLp.toLp 2 fun i ↦ χ i x) := by
  intro u; have hpd (i j : Fin 3) :
      TauCeti.PDE.w1pPartialDerivL j (u i) =ᵐ[volume.restrict (Ω : Set Euclid3)]
        partialDerivReal j (fun y ↦ (χ i : Euclid3 → ℝ) y) := by
    filter_upwards [TauCeti.PDE.w1pPartialDerivL_apply_ae j (u i), TauCeti.W1p.gradient_restrictL_ae
        (le_top : Ω ≤ ⊤) (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ i)),
      ae_restrict_of_ae (TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := 2) (χ i))]
      with x h1 h2 h3
    rw [h1]; change ⟪(TauCeti.W1p.gradient (TauCeti.W1p.restrictL (le_top : Ω ≤ ⊤)
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ i)))) x, EuclideanSpace.single j 1⟫_ℝ = _
    rw [h2, h3, inner_gradient_left, partialDerivReal_apply]
  filter_upwards [sobolevH1VecCurlL_apply_zero_ae Ω u, sobolevH1VecCurlL_apply_one_ae Ω u,
    sobolevH1VecCurlL_apply_two_ae Ω u, hpd 2 1, hpd 1 2, hpd 0 2, hpd 2 0, hpd 1 0, hpd 0 1]
    with x hc0 hc1 hc2 h21 h12 h02 h20 h10 h01; ext i; fin_cases i
  · change sobolevH1VecCurlL Ω u x 0 = classicalCurlReal _ x 0
    rw [hc0, classicalCurlReal_apply_zero, h21, h12]
  · change sobolevH1VecCurlL Ω u x 1 = classicalCurlReal _ x 1
    rw [hc1, classicalCurlReal_apply_one, h02, h20]
  · change sobolevH1VecCurlL Ω u x 2 = classicalCurlReal _ x 2
    rw [hc2, classicalCurlReal_apply_two, h10, h01]

private lemma curl_ibp_lhs_eq (Ω : Opens Euclid3) (a b : TauCeti.PDE.SobolevH1Vec Ω) :
    (∫ x in (Ω : Set Euclid3), (⟪sobolevH1VecCurlL Ω a x, sobolevH1VecValueEuclidL Ω b x⟫_ℝ -
        ⟪sobolevH1VecValueEuclidL Ω a x, sobolevH1VecCurlL Ω b x⟫_ℝ)) =
      ⟪sobolevH1VecCurlL Ω a, sobolevH1VecValueEuclidL Ω b⟫_ℝ -
        ⟪sobolevH1VecValueEuclidL Ω a, sobolevH1VecCurlL Ω b⟫_ℝ := by
  rw [integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _), L2.inner_def, L2.inner_def]

private lemma curl_ibp_rhs_eq {Ω : Opens Euclid3}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)) (a b : TauCeti.PDE.SobolevH1Vec Ω) :
    (-∫ y, ⟪euclid3Cross (vecEuclidFrontierTraceL (by omega) hΩ a y)
        (lipschitzOutwardNormal (Ω : Set Euclid3) y), vecEuclidFrontierTraceL (by omega) hΩ b y⟫_ℝ
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3)) =
      -⟪crossNormalLpL (vecEuclidFrontierTraceL (by omega) hΩ a),
        vecEuclidFrontierTraceL (by omega) hΩ b⟫_ℝ := by
  rw [L2.inner_def]; congr 1; exact integral_congr_ae (by
    filter_upwards [(crossNormal_memLp (vecEuclidFrontierTraceL (by omega) hΩ a)).coeFn_toLp]
      with y hy; exact congrArg (fun z ↦ ⟪z, _⟫_ℝ) hy.symm)

private lemma curl_ibp_inner_ofTestFunction {Ω : Opens Euclid3}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)) (φ ψ : Fin 3 → 𝓓((⊤ : Opens Euclid3), ℝ)) :
    let mk (χ : Fin 3 → 𝓓((⊤ : Opens Euclid3), ℝ)) : TauCeti.PDE.SobolevH1Vec Ω := WithLp.toLp 2
      fun i ↦ TauCeti.W1p.restrictL le_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ i))
    ⟪sobolevH1VecCurlL Ω (mk φ), sobolevH1VecValueEuclidL Ω (mk ψ)⟫_ℝ -
        ⟪sobolevH1VecValueEuclidL Ω (mk φ), sobolevH1VecCurlL Ω (mk ψ)⟫_ℝ =
      -⟪crossNormalLpL (vecEuclidFrontierTraceL (by omega) hΩ (mk φ)),
        vecEuclidFrontierTraceL (by omega) hΩ (mk ψ)⟫_ℝ := by
  intro mk; let vecOf (χ : Fin 3 → 𝓓((⊤ : Opens Euclid3), ℝ)) (x : Euclid3) : Euclid3 :=
    WithLp.toLp 2 fun i ↦ χ i x
  have hcd (χ) : ContDiff ℝ 1 (vecOf χ) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp
      (contDiff_pi.2 fun i ↦ (χ i).contDiff.of_le (by simp))
  have hval (χ) : sobolevH1VecValueEuclidL Ω (mk χ) =ᵐ[volume.restrict (Ω : Set Euclid3)]
      vecOf χ := by
    filter_upwards [sobolevH1VecValueEuclidL_apply_ae Ω (mk χ),
      ae_all_iff.2 fun i : Fin 3 ↦ TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume)
        (p := 2) (le_top : Ω ≤ ⊤) (χ i)] with x hx hi
    rw [hx]; ext i; exact hi i
  have htr (χ) : vecEuclidFrontierTraceL (by omega) hΩ (mk χ) =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3)] vecOf χ :=
    vecEuclidFrontierTraceL_ae_eq_of_continuousOn (by omega) hΩ (hcd χ).continuous.continuousOn
      fun i ↦ TauCeti.W1p.value_restrictL_ofTestFunctionₗ_ae (mu := volume) (p := 2)
        (le_top : Ω ≤ ⊤) (χ i)
  refine (curl_ibp_lhs_eq Ω (mk φ) (mk ψ)).symm.trans <| (integral_congr_ae (by
      filter_upwards [hval φ, hval ψ, sobolevH1VecCurlL_ofTestFunction_ae Ω φ,
        sobolevH1VecCurlL_ofTestFunction_ae Ω ψ] with x h1 h2 h3 h4; rw [h1, h2, h3, h4])).trans <|
    (hΩ.integral_curl_ibp_contDiff (hcd φ) (hcd ψ)).trans <|
    (congrArg Neg.neg (integral_congr_ae (by
      filter_upwards [htr φ, htr ψ] with y h1 h2; rw [h1, h2]))).symm.trans
    (curl_ibp_rhs_eq hΩ (mk φ) (mk ψ))

/-- **3D `H¹` curl integration by parts on bounded Lipschitz domains.** -/
theorem IsBoundedLipschitzDomain.integral_curl_ibp_sobolevH1Vec {Ω : Opens Euclid3}
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)) (u Φ : TauCeti.PDE.SobolevH1Vec Ω) :
    ∫ x in (Ω : Set Euclid3), (⟪sobolevH1VecCurlL Ω u x, sobolevH1VecValueEuclidL Ω Φ x⟫_ℝ -
        ⟪sobolevH1VecValueEuclidL Ω u x, sobolevH1VecCurlL Ω Φ x⟫_ℝ) =
      -∫ y, ⟪euclid3Cross (vecEuclidFrontierTraceL (by omega) hΩ u y)
          (lipschitzOutwardNormal (Ω : Set Euclid3) y), vecEuclidFrontierTraceL (by omega) hΩ Φ y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3) := by
  let mk (χ : Fin 3 → 𝓓((⊤ : Opens Euclid3), ℝ)) : TauCeti.PDE.SobolevH1Vec Ω := WithLp.toLp 2
    fun i ↦ TauCeti.W1p.restrictL le_top (TauCeti.W1p.ofTestFunctionₗ volume ⊤ 2 (χ i))
  have hdense : DenseRange mk := (WithLp.equiv 2 _).symm.surjective.denseRange.comp
    (DenseRange.piMap fun _ ↦ denseRange_w1p_euclid_of_testFunction (by omega : 0 < 3) hΩ)
    (PiLp.continuous_toLp 2 _)
  have hfinal : ⟪sobolevH1VecCurlL Ω u, sobolevH1VecValueEuclidL Ω Φ⟫_ℝ -
        ⟪sobolevH1VecValueEuclidL Ω u, sobolevH1VecCurlL Ω Φ⟫_ℝ =
      -⟪crossNormalLpL (vecEuclidFrontierTraceL (by omega) hΩ u),
        vecEuclidFrontierTraceL (by omega) hΩ Φ⟫_ℝ := hdense.induction_on Φ
    (isClosed_eq ((continuous_const.inner (sobolevH1VecValueEuclidL Ω).continuous).sub
        (continuous_const.inner (sobolevH1VecCurlL Ω).continuous))
      ((continuous_const.inner (vecEuclidFrontierTraceL (by omega) hΩ).continuous).neg))
    fun ψ ↦ hdense.induction_on u
      (isClosed_eq (((sobolevH1VecCurlL Ω).continuous.inner continuous_const).sub
          ((sobolevH1VecValueEuclidL Ω).continuous.inner continuous_const))
        (((crossNormalLpL.continuous.comp
          (vecEuclidFrontierTraceL (by omega) hΩ).continuous).inner continuous_const).neg))
      fun φ ↦ curl_ibp_inner_ofTestFunction hΩ φ ψ
  exact (curl_ibp_lhs_eq Ω u Φ).trans (hfinal.trans (curl_ibp_rhs_eq hΩ u Φ).symm)

/-- **Lipschitz boundary-multiplier lifting into `H¹(Ω; ℝ³)`.** -/
theorem IsBoundedLipschitzDomain.exists_sobolevH1Vec_trace_smul_lipschitz
    {Ω : Opens Euclid3} (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3))
    {ζ : Euclid3 → ℝ} (hζ : ∃ L : ℝ≥0, LipschitzOnWith L ζ (frontier (Ω : Set Euclid3)))
    {Φ : Euclid3 → Euclid3} (hΦ_cd : ContDiff ℝ ∞ Φ) (hΦ_cs : HasCompactSupport Φ) :
    ∃ Ψ : TauCeti.PDE.SobolevH1Vec Ω, vecEuclidFrontierTraceL (by omega) hΩ Ψ =ᵐ[
      TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3)] fun y ↦ ζ y • Φ y := by
  obtain ⟨L, hL⟩ := hζ; obtain ⟨ζExt, hζExt_lip, hζExt_eq⟩ := hL.extend_real
  have hK : IsCompact (closure (Ω : Set Euclid3)) :=
    isCompact_of_isClosed_isBounded isClosed_closure (isBoundedLipschitzDomain_iff.mp hΩ).1.closure
  have : IsFiniteMeasure (volume.restrict (Ω : Set Euclid3)) :=
    ⟨by simpa using (measure_mono subset_closure).trans_lt hK.measure_lt_top⟩
  obtain ⟨Mζ, hMζ⟩ := hK.exists_bound_of_continuousOn hζExt_lip.continuous.continuousOn
  obtain ⟨MΦ, hMΦ⟩ := hΦ_cs.exists_bound_of_continuous hΦ_cd.continuous
  have hcomp (i : Fin 3) : ∃ u : TauCeti.W1p volume Ω 2,
      TauCeti.W1p.value u =ᵐ[volume.restrict (Ω : Set Euclid3)] fun x ↦ ζExt x * Φ x i := by
    let Φi (x : Euclid3) : ℝ := Φ x i
    have hΦi_cd : ContDiff ℝ ∞ Φi := (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ).contDiff.comp hΦ_cd
    obtain ⟨CΦ, hCΦ⟩ := hΦi_cd.lipschitzWith_of_hasCompactSupport
      (hΦ_cs.comp_left (map_zero (EuclideanSpace.proj i : Euclid3 →L[ℝ] ℝ))) (by simp)
    let g (x : Euclid3) : ℝ := ζExt x * Φi x
    let K_lip : ℝ≥0 := L * (max MΦ 0).toNNReal + (max Mζ 0).toNNReal * CΦ
    have hg_lipOn : LipschitzOnWith K_lip g (Ω : Set Euclid3) :=
      LipschitzOnWith.of_dist_le_mul fun x _ y hy ↦ by
        rw [Real.dist_eq, show ζExt x * Φi x - ζExt y * Φi y =
          (ζExt x - ζExt y) * Φi x + ζExt y * (Φi x - Φi y) by ring]
        have hζd : |ζExt x - ζExt y| ≤ L * dist x y := by
          simpa [Real.dist_eq] using hζExt_lip.dist_le_mul x y
        have hΦb : |Φi x| ≤ max MΦ 0 :=
          (PiLp.norm_apply_le (Φ x) i).trans ((hMΦ x).trans (le_max_left MΦ 0))
        have h1 : |(ζExt x - ζExt y) * Φi x| ≤ (L : ℝ) * max MΦ 0 * dist x y := by
          rw [abs_mul]; nlinarith [mul_le_mul hζd hΦb (abs_nonneg _)
            (mul_nonneg L.coe_nonneg dist_nonneg)]
        have hΦd : |Φi x - Φi y| ≤ CΦ * dist x y := by
          simpa [Real.dist_eq] using hCΦ.dist_le_mul x y
        have hζb : |ζExt y| ≤ max Mζ 0 := (hMζ y (subset_closure hy)).trans (le_max_left Mζ 0)
        have h2 : |ζExt y * (Φi x - Φi y)| ≤ max Mζ 0 * (CΦ : ℝ) * dist x y := by
          rw [abs_mul]; nlinarith [mul_le_mul hζb hΦd (abs_nonneg _) (le_max_right Mζ 0)]
        have hKeq : (K_lip : ℝ) = (L : ℝ) * max MΦ 0 + max Mζ 0 * (CΦ : ℝ) := by
          simp only [K_lip, NNReal.coe_add, NNReal.coe_mul, Real.coe_toNNReal _ (le_max_right _ _)]
        rw [hKeq]; linarith [abs_add_le ((ζExt x - ζExt y) * Φi x) (ζExt y * (Φi x - Φi y))]
    have hg_loc : LocallyLipschitzOn (Ω : Set Euclid3) g := fun x hx ↦
      ⟨K_lip, (Ω : Set Euclid3), nhdsWithin_le_nhds (Ω.isOpen.mem_nhds hx), hg_lipOn⟩
    obtain ⟨u, hu_val, _⟩ := TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn
      ((hζExt_lip.continuous.mul hΦi_cd.continuous).continuousOn.memLp_restrict_of_subset_isCompact
        hK Ω.isOpen.measurableSet subset_closure 2)
      (MemLp.of_bound (measurable_fderiv ℝ g).aestronglyMeasurable (K_lip : ℝ) <| by
        filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
        exact norm_fderiv_le_of_lipschitzOn ℝ (Ω.isOpen.mem_nhds hx) hg_lipOn)
      (hg_loc.hasWeakFDerivOn_fderiv (μ := volume)); exact ⟨u, hu_val⟩
  choose u hu using hcomp; refine ⟨WithLp.toLp 2 u, ?_⟩
  filter_upwards [vecEuclidFrontierTraceL_ae_eq_of_continuousOn (by omega) hΩ
      (hζExt_lip.continuous.smul hΦ_cd.continuous).continuousOn fun i ↦ hu i,
    show ∀ᵐ y ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3),
        y ∈ frontier (Ω : Set Euclid3) from by
      rw [TauCeti.PDE.euclideanSurfaceMeasure_def]
      exact ae_restrict_mem isClosed_frontier.measurableSet] with y hy hyF
  rw [hy]; change ζExt y • Φ y = ζ y • Φ y; rw [← hζExt_eq hyF]
end SobolevCurlAndLifting
/-! ### 5. Concrete Non-Vacuity Witness on the 3D Unit Ball -/
section UnitBallWitness
private lemma exists_nonzero_curl_ibp_of_pos_vol (Ω : Opens Euclid3)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3))
    (hvol_pos : 0 < (volume : Measure Euclid3).real (Ω : Set Euclid3))
    (hfin : volume (Ω : Set Euclid3) < ⊤) : ∃ u Φ : TauCeti.PDE.SobolevH1Vec Ω,
      ∫ y, ⟪euclid3Cross (vecEuclidFrontierTraceL (by omega) hΩ u y)
          (lipschitzOutwardNormal (Ω : Set Euclid3) y), vecEuclidFrontierTraceL (by omega) hΩ Φ y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3) ≠ 0 := by
  let μ := volume.restrict (Ω : Set Euclid3); obtain ⟨ux, _, hux_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_continuousLinearMap (mu := volume) (p := 2)
      (isBoundedLipschitzDomain_iff.mp hΩ).1 (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ)
  let u : TauCeti.PDE.SobolevH1Vec Ω := WithLp.toLp 2 ![0, 0, ux]
  let Φ : TauCeti.PDE.SobolevH1Vec Ω :=
    TauCeti.PDE.constW1pVec hfin (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
  refine ⟨u, Φ, ?_⟩; have hibp := hΩ.integral_curl_ibp_sobolevH1Vec u Φ
  have hΦ_curl : ∀ᵐ x ∂μ, sobolevH1VecCurlL Ω Φ x = 0 := by
    have hpd0 (i j : Fin 3) : TauCeti.PDE.w1pPartialDerivL j (Φ i) = 0 := by simp [Φ]
    filter_upwards [sobolevH1VecCurlL_apply_ae Ω Φ] with x hx
    rw [hx]; ext k; fin_cases k <;> simp [hpd0]
  have hΦ_val : sobolevH1VecValueEuclidL Ω Φ =ᵐ[μ]
      fun _ ↦ EuclideanSpace.single (1 : Fin 3) (1 : ℝ) := by
    filter_upwards [sobolevH1VecValueEuclidL_apply_ae Ω Φ,
      ae_all_iff.2 fun i : Fin 3 ↦ TauCeti.PDE.value_constW1p_ae hfin
        ((EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) i)] with x hx hi
    rw [hx]; ext i; exact by simpa [Φ, TauCeti.PDE.constW1pVec_apply] using hi i
  have hu_curl1 : ∀ᵐ x ∂μ, sobolevH1VecCurlL Ω u x 1 = -1 := by
    have hu0 : TauCeti.PDE.w1pPartialDerivL (Ω := Ω) 2 (u 0) = 0 := by simp [u]
    have hdual : (InnerProductSpace.toDual ℝ Euclid3).symm
        (EuclideanSpace.proj (0 : Fin 3) : Euclid3 →L[ℝ] ℝ) =
        EuclideanSpace.single (0 : Fin 3) (1 : ℝ) :=
      (InnerProductSpace.toDual ℝ Euclid3).injective <| by
        ext v; simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_single_left]
    filter_upwards [sobolevH1VecCurlL_apply_one_ae Ω u,
      TauCeti.PDE.w1pPartialDerivL_apply_ae (0 : Fin 3) ux, hux_grad, Lp.coeFn_zero ℝ 2 μ]
      with x hx hpd hgr hzr; rw [hx, hu0, hzr, Pi.zero_apply, zero_sub]
    change -(TauCeti.PDE.w1pPartialDerivL (0 : Fin 3) ux x) = -1
    rw [hpd, hgr, hdual, EuclideanSpace.inner_single_right]; simp
  have hLHS : ∫ x in (Ω : Set Euclid3),
        (⟪sobolevH1VecCurlL Ω u x, sobolevH1VecValueEuclidL Ω Φ x⟫_ℝ -
          ⟪sobolevH1VecValueEuclidL Ω u x, sobolevH1VecCurlL Ω Φ x⟫_ℝ) =
      -(volume : Measure Euclid3).real (Ω : Set Euclid3) := by
    rw [integral_congr_ae (by filter_upwards [hu_curl1, hΦ_val, hΦ_curl] with x hc1 hfv hcz; rw [
        hfv, EuclideanSpace.inner_single_right, one_mul, hc1, conj_trivial, hcz, inner_zero_right,
        sub_zero]), setIntegral_const, smul_eq_mul, mul_neg_one]
  rw [hLHS] at hibp; linarith

/-- Concrete non-vacuity and nontriviality witness on the open 3D unit ball `B(0, 1) ⊂ ℝ³`. -/
theorem lipschitzGaussGreen_unitBall3_witness :
    let Ω : Opens Euclid3 := ⟨Metric.ball (0 : Euclid3) 1, isOpen_ball⟩
    ∃ (hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3)), volume (frontier (Ω : Set Euclid3)) = 0 ∧
      (∀ᵐ x ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3),
        ‖lipschitzOutwardNormal (Ω : Set Euclid3) x‖ = 1) ∧
      0 < ∫ y, ⟪y, lipschitzOutwardNormal (Ω : Set Euclid3) y⟫_ℝ
        ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3) ∧
      (∃ u Φ : TauCeti.PDE.SobolevH1Vec Ω,
        ∫ y, ⟪euclid3Cross (vecEuclidFrontierTraceL (by omega) hΩ u y)
            (lipschitzOutwardNormal (Ω : Set Euclid3) y),
          vecEuclidFrontierTraceL (by omega) hΩ Φ y⟫_ℝ
          ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3) ≠ 0) := by
  intro Ω; have hΩ : IsBoundedLipschitzDomain (Ω : Set Euclid3) :=
    isBoundedLipschitzDomain_ball (by omega) (0 : Euclid3) one_pos
  have hvol_pos : 0 < (volume : Measure Euclid3).real (Ω : Set Euclid3) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Euclid3) one_pos).ne' measure_ball_lt_top.ne
  have hflux : 0 < ∫ y, ⟪y, lipschitzOutwardNormal (Ω : Set Euclid3) y⟫_ℝ
      ∂TauCeti.PDE.euclideanSurfaceMeasure (Ω : Set Euclid3) := by
    have htr (x : Euclid3) : LinearMap.trace ℝ Euclid3
        (fderiv ℝ (fun x : Euclid3 ↦ x) x : Euclid3 →ₗ[ℝ] Euclid3) = 3 := by
      rw [fderiv_fun_id]; change LinearMap.trace ℝ Euclid3 LinearMap.id = 3
      rw [LinearMap.trace_id, finrank_euclideanSpace_fin]; norm_num
    rw [← hΩ.integral_trace_fderiv_eq_surfaceIntegral (φ := fun x : Euclid3 ↦ x) contDiff_id,
      setIntegral_congr_fun Ω.isOpen.measurableSet fun x _ ↦ htr x,
      setIntegral_const, smul_eq_mul]; positivity
  exact ⟨hΩ, hΩ.volume_frontier_eq_zero, hΩ.norm_lipschitzOutwardNormal_ae, hflux,
    exists_nonzero_curl_ibp_of_pos_vol Ω hΩ hvol_pos measure_ball_lt_top⟩
end UnitBallWitness
end MeasureTheory
end
