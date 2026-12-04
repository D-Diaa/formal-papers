/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainAtlas
public import PaperLib.Analysis.NonlinearParabolicRegularity.SmoothDomainGreen
public import PaperLib.Analysis.Sobolev.SobolevHalf

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Function.Lp.ExtendByZero
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Precomposition

/-!
# Fractional Boundary Sobolev Spaces $H^{k + 1/2}(\partial\Omega; \mathbb{C})$

Chart-atlas complex Hilbert fractional Sobolev spaces $H^{k + 1/2}(\partial\Omega; \mathbb{C})$ on
smooth bounded Euclidean domains $\Omega \subseteq \mathbb{R}^d$ ($d \ge 2$), together with
boundary chart pullbacks, lower $L^2(\partial\Omega)$ embeddings, vector-space closure, and all
norm axioms proved strictly under standard Lean axioms.

## Main declarations

* Smooth boundary chart pullbacks and lower $L^2(\partial\Omega)$ bounds:
  `ComplexSobolev.chartMap`, `ComplexSobolev.chartMap_def`, `ComplexSobolev.continuous_chartMap`,
  `ComplexSobolev.chartMap_mem_frontier_of_mem_ball`,
  `ComplexSobolev.ζ_chartMap_eq_zero_of_notMem_ball`,
  `ComplexSobolev.map_volume_chartMap_ball_le_surfaceMeasure`,
  `ComplexSobolev.chartPullbackRealL`, `ComplexSobolev.chartPullbackRealL_ae`,
  `ComplexSobolev.chartPullbackComplexL`, `ComplexSobolev.re_chartPullbackComplexL`,
  `ComplexSobolev.im_chartPullbackComplexL`.
* Atlas-dependent and canonical $H^{k+1/2}(\partial\Omega; \mathbb{C})$ spaces and norms:
  `ComplexSobolev.canonicalBoundaryAtlas`, `ComplexSobolev.MemBoundarySobolevHalfWith`,
  `ComplexSobolev.memBoundarySobolevHalfWith_def`,
  `ComplexSobolev.boundarySobolevHalfNormSqWith`,
  `ComplexSobolev.boundarySobolevHalfNormSqWith_def`,
  `ComplexSobolev.boundarySobolevHalfNormSqWith_nonneg`,
  `ComplexSobolev.boundarySobolevHalfNormWith`,
  `ComplexSobolev.boundarySobolevHalfNormWith_def`,
  `ComplexSobolev.boundarySobolevHalfNormWith_sq`,
  `ComplexSobolev.boundarySobolevHalfNormWith_nonneg`,
  `ComplexSobolev.MemBoundarySobolevHalf`, `ComplexSobolev.memBoundarySobolevHalf_def`,
  `ComplexSobolev.boundarySobolevHalfNormSq`, `ComplexSobolev.boundarySobolevHalfNormSq_def`,
  `ComplexSobolev.boundarySobolevHalfNorm`, `ComplexSobolev.boundarySobolevHalfNorm_def`,
  `ComplexSobolev.boundarySobolevHalfNorm_sq`,
  `ComplexSobolev.norm_le_boundarySobolevHalfNormWith`,
  `ComplexSobolev.norm_le_boundarySobolevHalfNorm`.
-/

public section

noncomputable section

namespace ComplexSobolev

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Boundary Chart Pullbacks and Lower $L^2(\partial\Omega)$ Bounds -/

section BoundaryCharts

private lemma ae_of_ae_restrict_top {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂(μ.restrict (⊤ : Opens E)), p x) :
    ∀ᵐ x ∂μ, p x := by
  have h' : (μ.restrict (⊤ : Opens E)) {x | ¬ p x} = 0 := ae_iff.mp h
  rw [Opens.coe_top, Measure.restrict_univ] at h'
  exact ae_iff.mpr h'

private def smulBddMeasurableLp2L {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ψ : α → ℝ) (hψ : AEStronglyMeasurable ψ μ) {M : ℝ} (_hM0 : 0 ≤ M)
    (hM : ∀ x, |ψ x| ≤ M) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  let hmem : ∀ f : Lp ℝ 2 μ, MemLp (fun x ↦ ψ x * f x) 2 μ := fun f ↦
    ((Lp.memLp f).norm.const_mul M).mono' (hψ.mul (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _))
  LinearMap.mkContinuous
    { toFun := fun f ↦ (hmem f).toLp (fun x ↦ ψ x * f x)
      map_add' := fun f g ↦ by
        apply Lp.ext
        filter_upwards [(hmem (f + g)).coeFn_toLp, (hmem f).coeFn_toLp, (hmem g).coeFn_toLp,
          Lp.coeFn_add ((hmem f).toLp _) ((hmem g).toLp _), Lp.coeFn_add f g]
          with x hfg hf hg hadd1 hadd2
        rw [hfg, hadd1, Pi.add_apply, hf, hg, hadd2, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(hmem (c • f)).coeFn_toLp, (hmem f).coeFn_toLp,
          Lp.coeFn_smul c ((hmem f).toLp _), Lp.coeFn_smul c f]
          with x hcf hf hsm1 hsm2
        simp only [RingHom.id_apply]
        rw [hcf, hsm1, Pi.smul_apply, hf, hsm2, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
          mul_left_comm] }
    M fun f ↦ by
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(hmem f).coeFn_toLp] with x hx
      change ‖((hmem f).toLp (fun y ↦ ψ y * f y)) x‖ ≤ M * ‖f x‖
      rw [hx, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _)

private lemma smulBddMeasurableLp2L_ae {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (ψ : α → ℝ) (hψ : AEStronglyMeasurable ψ μ) {M : ℝ} (_hM0 : 0 ≤ M)
    (hM : ∀ x, |ψ x| ≤ M) (f : Lp ℝ 2 μ) :
    (smulBddMeasurableLp2L μ ψ hψ _hM0 hM f : α → ℝ) =ᵐ[μ] fun x ↦ ψ x * f x :=
  (((Lp.memLp f).norm.const_mul M).mono' (hψ.mul (Lp.aestronglyMeasurable f))
    (Eventually.of_forall fun x ↦ by
      simp only [Real.norm_eq_abs]
      change |ψ x * f x| ≤ M * |f x|
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (abs_nonneg _))).coeFn_toLp

/-- Chart boundary parameterization `y' ↦ (A.coord i)⁻¹ (A.graph i y', y')` from `ℝ^{d-1}` to
`ℝ^d`. -/
@[expose] def chartMap {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) : EuclideanSpace ℝ (Fin d) :=
  (A.coord i).symm (TauCeti.normalGraphEmbedding (A.graph i) y')

theorem chartMap_def {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts)
    (y' : EuclideanSpace ℝ (Fin (d - 1))) :
    chartMap A i y' = (A.coord i).symm (TauCeti.normalGraphEmbedding (A.graph i) y') := rfl

private lemma exists_lipschitz_graph {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) : ∃ K : ℝ≥0, LipschitzWith K (A.graph i) := by
  obtain ⟨Mg, hMg⟩ :=
    ((A.graph_contDiff i).continuous_fderiv (by simp)).bounded_above_of_compact_support
      ((A.graph_compactSupport i).fderiv ℝ)
  refine ⟨⟨max Mg 0, le_max_right _ _⟩,
    lipschitzWith_of_nnNorm_fderiv_le ((A.graph_contDiff i).differentiable (by simp)) fun y' ↦ ?_⟩
  change ‖fderiv ℝ (A.graph i) y'‖ ≤ max Mg 0
  exact (hMg y').trans (le_max_left _ _)

theorem continuous_chartMap {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) :
    Continuous (chartMap A i) := by
  obtain ⟨_, hlip⟩ := exists_lipschitz_graph A i
  exact (A.coord i).symm.continuous.comp hlip.normalGraphEmbedding.continuous

private lemma normalGraphEmbedding_mem_normalCylinder {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) {y' : EuclideanSpace ℝ (Fin (d - 1))}
    (hy' : y' ∈ ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)) :
    TauCeti.normalGraphEmbedding (A.graph i) y' ∈ TauCeti.normalCylinder (A.a i) (A.b i) := by
  have hyb : ‖y'‖ < A.b i := by simpa [Metric.mem_ball, dist_zero_right] using hy'
  have hz0 : WithLp.toLp 2 ((0 : ℝ), y') ∈ TauCeti.normalCylinder (A.a i) (A.b i) := by
    rw [TauCeti.mem_normalCylinder]
    exact ⟨neg_lt_zero.mpr (A.a_pos i), A.a_pos i, hyb⟩
  have hgb := abs_lt.mp (A.graph_bound i (WithLp.toLp 2 (0, y')) hz0)
  rw [TauCeti.mem_normalCylinder, TauCeti.normalGraphEmbedding_fst,
    TauCeti.normalGraphEmbedding_snd]
  exact ⟨by linarith [A.a_pos i, hgb.1], by linarith [A.a_pos i, hgb.2], hyb⟩

theorem chartMap_mem_frontier_of_mem_ball {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) {y' : EuclideanSpace ℝ (Fin (d - 1))}
    (hy' : y' ∈ ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)) :
    chartMap A i y' ∈ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  have hnc := normalGraphEmbedding_mem_normalCylinder A i hy'
  rw [TauCeti.mem_normalCylinder, TauCeti.normalGraphEmbedding_fst] at hnc
  have hyb : ‖y'‖ < A.b i := by simpa [Metric.mem_ball, dist_zero_right] using hy'
  have hcl : chartMap A i y' ∈ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    set δ : ℝ := min (ε / 2) ((A.a i - |A.graph i y'|) / 2)
    have hδpos : 0 < δ := lt_min (half_pos hε)
      (half_pos (sub_pos.mpr (abs_lt.mpr ⟨hnc.1, hnc.2.1⟩)))
    let z : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) :=
      WithLp.toLp 2 (A.graph i y' + δ, y')
    have hz_nc : z ∈ TauCeti.normalCylinder (A.a i) (A.b i) := by
      rw [TauCeti.mem_normalCylinder]
      have h1 : |A.graph i y'| + δ < A.a i := by
        linarith [min_le_right (ε / 2) ((A.a i - |A.graph i y'|) / 2)]
      refine ⟨?_, ?_, hyb⟩
      · change -A.a i < A.graph i y' + δ
        linarith [neg_abs_le (A.graph i y'), hδpos]
      · change A.graph i y' + δ < A.a i
        linarith [le_abs_self (A.graph i y')]
    refine ⟨(A.coord i).symm z, (A.mem_domain_iff i z hz_nc).mpr (by simpa [z] using hδpos), ?_⟩
    rw [chartMap_def, (A.coord i).symm.isometry.dist_eq, dist_eq_norm]
    have hsub : TauCeti.normalGraphEmbedding (A.graph i) y' - z =
        WithLp.toLp 2 (-δ, (0 : EuclideanSpace ℝ (Fin (d - 1)))) := by
      refine (WithLp.ext_iff 2).2 (Prod.ext ?_ ?_)
      · change (TauCeti.normalGraphEmbedding (A.graph i) y').fst - z.fst = -δ
        rw [TauCeti.normalGraphEmbedding_fst]
        simp [z]
      · change (TauCeti.normalGraphEmbedding (A.graph i) y').snd - z.snd = 0
        rw [TauCeti.normalGraphEmbedding_snd]
        simp [z]
    have hnorm : ‖WithLp.toLp 2 (-δ, (0 : EuclideanSpace ℝ (Fin (d - 1))))‖ = δ := by
      rw [WithLp.prod_norm_eq_of_L2]
      simp [abs_of_pos hδpos, Real.sqrt_sq hδpos.le]
    rw [hsub, hnorm]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  have hnot : chartMap A i y' ∉ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    intro hmem
    have hlt := (A.mem_domain_iff i (TauCeti.normalGraphEmbedding (A.graph i) y')
      (normalGraphEmbedding_mem_normalCylinder A i hy')).mp hmem
    change A.graph i (TauCeti.normalGraphEmbedding (A.graph i) y').snd <
      (TauCeti.normalGraphEmbedding (A.graph i) y').fst at hlt
    rw [TauCeti.normalGraphEmbedding_fst, TauCeti.normalGraphEmbedding_snd] at hlt
    exact lt_irrefl _ hlt
  exact ⟨hcl, by rwa [Ω.isOpen.interior_eq]⟩

theorem ζ_chartMap_eq_zero_of_notMem_ball {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) {y' : EuclideanSpace ℝ (Fin (d - 1))}
    (hy' : y' ∉ ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)) :
    A.ζ i (chartMap A i y') = 0 := by
  refine image_eq_zero_of_notMem_tsupport fun hmem ↦ hy' ?_
  obtain ⟨z, hz, heq⟩ := A.ζ_tsupport i hmem
  have hz' : TauCeti.normalGraphEmbedding (A.graph i) y' = z :=
    (A.coord i).symm.injective (by simpa [chartMap_def] using heq.symm)
  rw [← hz', TauCeti.mem_normalCylinder, TauCeti.normalGraphEmbedding_snd] at hz
  simpa [Metric.mem_ball, dist_zero_right] using hz.2.2

theorem map_volume_chartMap_ball_le_surfaceMeasure {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) :
    Measure.map (chartMap A i)
        (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i))) ≤
      TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  rw [Measure.map_apply (continuous_chartMap A i).measurable hs, Measure.restrict_apply
    ((continuous_chartMap A i).measurable hs), TauCeti.PDE.surfaceMeasure_def,
    Measure.restrict_apply hs]
  have h1 : volume ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i)) ≤
      (μHE[d - 1] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
        (TauCeti.normalGraphEmbedding (A.graph i) ''
          ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i))) := by
    simpa only [finrank_euclideanSpace_fin] using
      TauCeti.volume_le_euclideanHausdorffMeasure_normalGraphEmbedding_image (A.graph i)
        ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i))
  have h2 : (μHE[d - 1] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
        (TauCeti.normalGraphEmbedding (A.graph i) ''
          ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i))) =
      (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        (chartMap A i '' ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i))) := by
    have himg : chartMap A i '' ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i)) =
        (A.coord i).symm '' (TauCeti.normalGraphEmbedding (A.graph i) ''
          ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i))) := Set.image_comp _ _ _
    rw [himg, (A.coord i).symm.isometry.euclideanHausdorffMeasure_image]
  have hsub : chartMap A i '' ((chartMap A i ⁻¹' s) ∩ ball 0 (A.b i)) ⊆
      s ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
    rintro _ ⟨y', ⟨hys, hyb⟩, rfl⟩
    exact ⟨hys, chartMap_mem_frontier_of_mem_ball A i hyb⟩
  exact h1.trans (h2.symm ▸ measure_mono hsub)

private lemma exists_bound_ζ {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |A.ζ i x| ≤ M := by
  obtain ⟨M, hM⟩ := (A.ζ_contDiff i).continuous.bounded_above_of_compact_support
    (A.ζ_compactSupport i)
  refine ⟨max M 0, le_max_right M 0, fun x ↦ ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hM x).trans (le_max_left M 0)

private def lp2RestrictUnivToUnivCLM (E : Type*) [MeasurableSpace E]
    (μ : Measure E) : Lp ℝ 2 (μ.restrict univ) →L[ℝ] Lp ℝ 2 μ :=
  Lp.LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by rw [one_smul ℝ≥0∞, Measure.restrict_univ])

private lemma lp2RestrictUnivToUnivCLM_ae (E : Type*) [MeasurableSpace E]
    (μ : Measure E) (f : Lp ℝ 2 (μ.restrict univ)) :
    (lp2RestrictUnivToUnivCLM E μ f : E → ℝ) =ᵐ[μ] f :=
  Lp.coeFn_LpToLpOfMeasureLeSMul (E := ℝ) (p := 2) (c := 1) ENNReal.one_ne_top
    (by rw [one_smul ℝ≥0∞, Measure.restrict_univ]) f

private lemma ae_of_ae_restrict_univ {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {p : E → Prop} (h : ∀ᵐ x ∂(μ.restrict univ), p x) :
    ∀ᵐ x ∂μ, p x := by
  rwa [Measure.restrict_univ] at h

/-- Real boundary chart pullback `f ↦ (ζ_i · f) ∘ chartMap_i` extended by zero to `ℝ^{d-1}`. -/
def chartPullbackRealL {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) :
    Lp ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℝ]
      Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) :=
  let B := ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)
  have hB : NullMeasurableSet B volume := measurableSet_ball.nullMeasurableSet
  let pullL := Lp.compOfMapLeSmul (E := ℝ) (p := 2)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).restrict B)
    (ν := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ℝ
    (continuous_chartMap A i).measurable ENNReal.one_ne_top
    (by rw [one_smul]; exact map_volume_chartMap_ball_le_surfaceMeasure A i)
  let extL := (TauCeti.extendByZeroLpₗᵢ (F := ℝ) (p := 2) ℝ
    (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) hB
    (subset_univ B)).toContinuousLinearMap
  let univL := lp2RestrictUnivToUnivCLM (EuclideanSpace ℝ (Fin (d - 1))) volume
  let hM := exists_bound_ζ A i
  let mulL := smulBddMeasurableLp2L (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
    (fun y' ↦ A.ζ i (chartMap A i y'))
    ((A.ζ_contDiff i).continuous.comp (continuous_chartMap A i)).aestronglyMeasurable
    hM.choose_spec.1 (fun y' ↦ hM.choose_spec.2 _)
  mulL.comp (univL.comp (extL.comp pullL))

theorem chartPullbackRealL_ae {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts)
    (f : Lp ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ∀ᵐ y' ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))),
      chartPullbackRealL A i f y' = A.ζ i (chartMap A i y') * f (chartMap A i y') := by
  let B := ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)
  have hB : NullMeasurableSet B volume := measurableSet_ball.nullMeasurableSet
  let pullL := Lp.compOfMapLeSmul (E := ℝ) (p := 2)
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).restrict B)
    (ν := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) ℝ
    (continuous_chartMap A i).measurable ENNReal.one_ne_top
    (by rw [one_smul]; exact map_volume_chartMap_ball_le_surfaceMeasure A i)
  let extLI := TauCeti.extendByZeroLpₗᵢ (F := ℝ) (p := 2) ℝ
    (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) hB (subset_univ B)
  let hM := exists_bound_ζ A i
  let mulL := smulBddMeasurableLp2L (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
    (fun y' ↦ A.ζ i (chartMap A i y'))
    ((A.ζ_contDiff i).continuous.comp (continuous_chartMap A i)).aestronglyMeasurable
    hM.choose_spec.1 (fun y' ↦ hM.choose_spec.2 _)
  have h1 := smulBddMeasurableLp2L_ae (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
    (fun y' ↦ A.ζ i (chartMap A i y'))
    ((A.ζ_contDiff i).continuous.comp (continuous_chartMap A i)).aestronglyMeasurable
    hM.choose_spec.1 (fun y' ↦ hM.choose_spec.2 _)
    (lp2RestrictUnivToUnivCLM _ volume (extLI (pullL f)))
  have h2 := lp2RestrictUnivToUnivCLM_ae (EuclideanSpace ℝ (Fin (d - 1))) volume (extLI (pullL f))
  have h3 := ae_of_ae_restrict_univ (TauCeti.ae_extendByZeroLpₗᵢ_eq_of_mem (𝕜 := ℝ) (F := ℝ)
    (p := 2) (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))) hB
    (subset_univ B) (pullL f))
  have h4 := ae_of_ae_restrict_univ (TauCeti.ae_extendByZeroLpₗᵢ_eq_zero_of_notMem (𝕜 := ℝ)
    (F := ℝ) (p := 2) (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))) hB
    (subset_univ B) (pullL f))
  have h5 : ∀ᵐ y' ∂(volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))),
      y' ∈ B → pullL f y' = f (chartMap A i y') := by
    have hcomp := Lp.coeFn_compOfMapLeSmul (𝕜 := ℝ) (E := ℝ) (p := 2)
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))).restrict B)
      (ν := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (continuous_chartMap A i).measurable ENNReal.one_ne_top
      (by rw [one_smul]; exact map_volume_chartMap_ball_le_surfaceMeasure A i) f
    exact (ae_restrict_iff' measurableSet_ball).mp hcomp
  filter_upwards [h1, h2, h3, h4, h5] with y' hm ht hmem hnot hpull
  change mulL (lp2RestrictUnivToUnivCLM _ volume (extLI (pullL f))) y' = _
  rw [hm, ht]
  by_cases hy' : y' ∈ B
  · rw [hmem hy', hpull hy']
  · rw [hnot hy', mul_zero, ζ_chartMap_eq_zero_of_notMem_ball A i hy', zero_mul]

private def liftLp2ComplexReal {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν) :
    Lp ℂ 2 μ →L[ℝ] Lp ℂ 2 ν :=
  ((Complex.ofRealCLM.compLpL 2 ν).comp (T.comp (lpComplexReL μ))) +
    ((((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 ν).comp
      (T.comp (lpComplexImL μ)))

private lemma liftLp2ComplexReal_apply_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν) (f : Lp ℂ 2 μ) :
    (liftLp2ComplexReal T f : β → ℂ) =ᵐ[ν]
      fun y ↦ (T (lpComplexReL μ f) y : ℂ) + Complex.I * (T (lpComplexImL μ f) y : ℂ) := by
  have hf : liftLp2ComplexReal T f = Complex.ofRealCLM.compLpL 2 ν (T (lpComplexReL μ f)) +
      ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 ν
        (T (lpComplexImL μ f)) := by
    simp only [liftLp2ComplexReal, add_apply, ContinuousLinearMap.comp_apply]
  rw [hf]
  filter_upwards [Lp.coeFn_add (Complex.ofRealCLM.compLpL 2 ν (T (lpComplexReL μ f)))
      (((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).compLpL 2 ν
        (T (lpComplexImL μ f))),
    Complex.ofRealCLM.coeFn_compLpL (T (lpComplexReL μ f)),
    ((ContinuousLinearMap.id ℝ ℝ).smulRight Complex.I).coeFn_compLpL (p := 2) (μ := ν)
      (T (lpComplexImL μ f))] with y hadd hr hi
  rw [hadd, Pi.add_apply, hr, hi]; simp [Complex.real_smul, mul_comm]

private def liftLp2Complex {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν) :
    Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 ν where
  toFun := liftLp2ComplexReal T
  map_add' := (liftLp2ComplexReal T).map_add
  map_smul' c f := by
    apply Lp.ext
    have hre : T (lpComplexReL μ (c • f)) =
        c.re • T (lpComplexReL μ f) - c.im • T (lpComplexImL μ f) := by
      rw [lpComplexReL_smul, map_sub, map_smul, map_smul]
    have him : T (lpComplexImL μ (c • f)) =
        c.im • T (lpComplexReL μ f) + c.re • T (lpComplexImL μ f) := by
      rw [lpComplexImL_smul, map_add, map_smul, map_smul]
    have hre_ae : (T (lpComplexReL μ (c • f)) : β → ℝ) =ᵐ[ν]
        fun y ↦ c.re * T (lpComplexReL μ f) y - c.im * T (lpComplexImL μ f) y := by
      rw [hre]
      filter_upwards [Lp.coeFn_sub (c.re • T (lpComplexReL μ f)) (c.im • T (lpComplexImL μ f)),
        Lp.coeFn_smul c.re (T (lpComplexReL μ f)),
        Lp.coeFn_smul c.im (T (lpComplexImL μ f))] with y hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    have him_ae : (T (lpComplexImL μ (c • f)) : β → ℝ) =ᵐ[ν]
        fun y ↦ c.im * T (lpComplexReL μ f) y + c.re * T (lpComplexImL μ f) y := by
      rw [him]
      filter_upwards [Lp.coeFn_add (c.im • T (lpComplexReL μ f)) (c.re • T (lpComplexImL μ f)),
        Lp.coeFn_smul c.im (T (lpComplexReL μ f)),
        Lp.coeFn_smul c.re (T (lpComplexImL μ f))] with y hadd h1 h2
      rw [hadd, Pi.add_apply, h1, h2, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    filter_upwards [liftLp2ComplexReal_apply_ae T (c • f),
      Lp.coeFn_smul c (liftLp2ComplexReal T f), liftLp2ComplexReal_apply_ae T f, hre_ae, him_ae]
      with y hcf hsm hf hr hi
    change liftLp2ComplexReal T (c • f) y = (c • liftLp2ComplexReal T f) y
    rw [hcf, hr, hi, hsm, Pi.smul_apply, smul_eq_mul, hf]
    apply Complex.ext
    · simp
    · simp; ring
  cont := (liftLp2ComplexReal T).continuous

/-- Complex boundary chart pullback `L²(∂Ω; ℂ) →L[ℂ] L²(ℝ^{d-1}; ℂ)`. -/
def chartPullbackComplexL {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts) :
    Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin (d - 1)))) :=
  liftLp2Complex (chartPullbackRealL A i)

theorem re_chartPullbackComplexL {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lpComplexReL volume (chartPullbackComplexL A i f) =
      chartPullbackRealL A i (lpComplexReL _ f) := by
  apply Lp.ext
  have hre := lpComplexReL_ae volume (liftLp2Complex (chartPullbackRealL A i) f)
  filter_upwards [hre, liftLp2ComplexReal_apply_ae (chartPullbackRealL A i) f] with y' h1 h2
  change (lpComplexReL volume (liftLp2Complex (chartPullbackRealL A i) f)) y' = _
  rw [h1]
  change (liftLp2ComplexReal (chartPullbackRealL A i) f y').re = _
  rw [h2]; simp

theorem im_chartPullbackComplexL {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (i : Fin A.numCharts)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    lpComplexImL volume (chartPullbackComplexL A i f) =
      chartPullbackRealL A i (lpComplexImL _ f) := by
  apply Lp.ext
  have him := lpComplexImL_ae volume (liftLp2Complex (chartPullbackRealL A i) f)
  filter_upwards [him, liftLp2ComplexReal_apply_ae (chartPullbackRealL A i) f] with y' h1 h2
  change (lpComplexImL volume (liftLp2Complex (chartPullbackRealL A i) f)) y' = _
  rw [h1]
  change (liftLp2ComplexReal (chartPullbackRealL A i) f y').im = _
  rw [h2]; simp

private lemma surfaceMeasure_restrict_tsupport_le_map {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω)
    (i : Fin A.numCharts) :
    ∃ C : ℝ≥0,
      (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))).restrict
          (tsupport (A.ζ i)) ≤
        (C : ℝ≥0∞) • Measure.map (chartMap A i)
          (volume.restrict (ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i))) := by
  obtain ⟨K, hlip⟩ := exists_lipschitz_graph A i
  let C : ℝ≥0 := (K + 1) ^ (d - 1)
  refine ⟨C, Measure.le_iff.mpr fun s hs ↦ ?_⟩
  let T := tsupport (A.ζ i)
  let B := ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)
  rw [Measure.restrict_apply hs, TauCeti.PDE.surfaceMeasure_def,
    Measure.restrict_apply (hs.inter (isClosed_tsupport (A.ζ i)).measurableSet),
    smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_chartMap A i).measurable hs,
    Measure.restrict_apply ((continuous_chartMap A i).measurable hs)]
  let S' := (chartMap A i ⁻¹' (s ∩ T ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))) ∩ B
  have hsub_img : s ∩ T ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))) ⊆ chartMap A i '' S' := by
    rintro x ⟨⟨hxs, hxT⟩, hxfr⟩
    obtain ⟨z, hz_nc, rfl⟩ := A.ζ_tsupport i hxT
    let t := (WithLp.ofLp z).1
    let y' := (WithLp.ofLp z).2
    have hz_nc' := hz_nc
    rw [TauCeti.mem_normalCylinder] at hz_nc'
    have hyB : y' ∈ B := by
      rw [Metric.mem_ball, dist_zero_right]
      change ‖z.snd‖ < A.b i
      exact hz_nc'.2.2
    have ht_eq : t = A.graph i y' := by
      rcases lt_trichotomy t (A.graph i y') with hlt | heq | hgt
      · exfalso
        have hcont : ContinuousAt (fun y : EuclideanSpace ℝ (Fin (d - 1)) ↦ A.graph i y) y' :=
          (A.graph_contDiff i).continuous.continuousAt
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont ((A.graph i y' - t) / 2)
          (half_pos (sub_pos.mpr hlt))
        set r := min (min δ₁ (A.graph i y' - t) / 2)
          (min ((A.a i - |t|) / 2) ((A.b i - ‖y'‖) / 2))
        have hr_pos : 0 < r := lt_min (half_pos (lt_min hδ₁_pos (sub_pos.mpr hlt)))
          (lt_min (half_pos (sub_pos.mpr (abs_lt.mpr ⟨hz_nc'.1, hz_nc'.2.1⟩)))
            (half_pos (sub_pos.mpr hz_nc'.2.2)))
        have hball_sub : ball ((A.coord i).symm z) r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin d)))ᶜ := by
          intro x' hx'
          have hdist : ‖A.coord i x' - z‖ < r := by
            have hd := (A.coord i).isometry.dist_eq x' ((A.coord i).symm z)
            rw [(A.coord i).apply_symm_apply] at hd
            rw [← dist_eq_norm, hd]
            exact Metric.mem_ball.mp hx'
          let w := A.coord i x'
          have hw1 : |(WithLp.ofLp w).1 - t| < r := by
            have hc : ‖(WithLp.ofLp (w - z)).1‖ ≤ ‖w - z‖ := by
              rw [WithLp.prod_norm_eq_of_L2]
              exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
                (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
            exact hc.trans_lt hdist
          have hw2 : ‖(WithLp.ofLp w).2 - y'‖ < r := by
            have hc : ‖(WithLp.ofLp (w - z)).2‖ ≤ ‖w - z‖ := by
              rw [WithLp.prod_norm_eq_of_L2]
              exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le
                (Real.sqrt_le_sqrt (le_add_of_nonneg_left (sq_nonneg _)))
            exact hc.trans_lt hdist
          have hw_nc : w ∈ TauCeti.normalCylinder (A.a i) (A.b i) := by
            rw [TauCeti.mem_normalCylinder]
            have hr1 : r ≤ (A.a i - |t|) / 2 :=
              (min_le_right _ _).trans (min_le_left _ _)
            have hr2 : r ≤ (A.b i - ‖y'‖) / 2 :=
              (min_le_right _ _).trans (min_le_right _ _)
            have ha1 : |(WithLp.ofLp w).1| < A.a i := by
              have htri : |(WithLp.ofLp w).1| ≤ |(WithLp.ofLp w).1 - t| + |t| := by
                simpa using abs_add_le ((WithLp.ofLp w).1 - t) t
              linarith
            have hb1 : ‖(WithLp.ofLp w).2‖ < A.b i := by
              have htri : ‖(WithLp.ofLp w).2‖ ≤ ‖(WithLp.ofLp w).2 - y'‖ + ‖y'‖ := by
                simpa using norm_add_le ((WithLp.ofLp w).2 - y') y'
              linarith
            exact ⟨(abs_lt.mp ha1).1, (abs_lt.mp ha1).2, hb1⟩
          have hr_delta : r < δ₁ := by
            have hle : r ≤ min δ₁ (A.graph i y' - t) / 2 := min_le_left _ _
            have hle2 : min δ₁ (A.graph i y' - t) ≤ δ₁ := min_le_left _ _
            linarith [hδ₁_pos]
          have hg_close : dist (A.graph i (WithLp.ofLp w).2) (A.graph i y') <
              (A.graph i y' - t) / 2 :=
            hδ₁ (hw2.trans hr_delta)
          have hw_lt : (WithLp.ofLp w).1 < A.graph i (WithLp.ofLp w).2 := by
            rw [Real.dist_eq] at hg_close
            have hw1' : (WithLp.ofLp w).1 - (WithLp.ofLp z).1 < r := (abs_lt.mp hw1).2
            have hr_half : r ≤ (A.graph i (WithLp.ofLp z).2 - (WithLp.ofLp z).1) / 2 := by
              have hle : r ≤ min δ₁ (A.graph i y' - t) / 2 := min_le_left _ _
              have hle2 : min δ₁ (A.graph i y' - t) ≤ A.graph i y' - t := min_le_right _ _
              change r ≤ (A.graph i y' - t) / 2
              linarith
            have hg' : -((A.graph i (WithLp.ofLp z).2 - (WithLp.ofLp z).1) / 2) <
                A.graph i (WithLp.ofLp w).2 - A.graph i (WithLp.ofLp z).2 := (abs_lt.mp hg_close).1
            linarith
          intro hx'Ω
          have hx'Ω' : (A.coord i).symm w ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
            simpa [w, (A.coord i).symm_apply_apply] using hx'Ω
          linarith [(A.mem_domain_iff i w hw_nc).mp hx'Ω']
        have hnot_cl : (A.coord i).symm z ∉ closure (Ω : Set (EuclideanSpace ℝ (Fin d))) := by
          rw [Metric.mem_closure_iff]
          push Not
          refine ⟨r, hr_pos, fun x' hx'Ω ↦ ?_⟩
          change r ≤ dist ((A.coord i).symm z) x'
          by_contra! hlt_dist
          exact hball_sub (Metric.mem_ball.mpr (by rw [dist_comm]; exact hlt_dist)) hx'Ω
        exact hnot_cl hxfr.1
      · exact heq
      · exfalso
        have hxΩ : (A.coord i).symm z ∈ (Ω : Set (EuclideanSpace ℝ (Fin d))) :=
          (A.mem_domain_iff i z hz_nc).mpr hgt
        exact hxfr.2 (by rwa [Ω.isOpen.interior_eq])
    have hz_eq : z = TauCeti.normalGraphEmbedding (A.graph i) y' := by
      have hmem_rng : z ∈ range (TauCeti.normalGraphEmbedding (A.graph i)) := by
        rw [TauCeti.range_normalGraphEmbedding]
        exact ht_eq
      obtain ⟨y'', hy''⟩ := hmem_rng
      have hy''_eq : y'' = y' := by
        have hsnd := congrArg (fun w : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1))) ↦ w.snd) hy''
        rw [TauCeti.normalGraphEmbedding_snd] at hsnd
        exact hsnd
      exact (hy''_eq ▸ hy'').symm
    have hx_eq : (A.coord i).symm z = chartMap A i y' := by
      rw [chartMap_def, ← hz_eq]
    rw [hx_eq] at hxs hxT hxfr
    exact ⟨y', ⟨⟨⟨hxs, hxT⟩, hxfr⟩, hyB⟩, hx_eq.symm⟩
  have himg_eq : chartMap A i '' S' =
      (A.coord i).symm '' (TauCeti.normalGraphEmbedding (A.graph i) '' S') := Set.image_comp _ _ _
  have hsub_S' : S' ⊆ (chartMap A i ⁻¹' s) ∩ B :=
    inter_subset_inter_left B (preimage_mono (inter_subset_left.trans inter_subset_left))
  calc
    (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d)))
        (s ∩ T ∩ frontier (Ω : Set (EuclideanSpace ℝ (Fin d))))
        ≤ (μHE[d - 1] : Measure (EuclideanSpace ℝ (Fin d))) (chartMap A i '' S') :=
          measure_mono hsub_img
    _ = (μHE[d - 1] : Measure (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin (d - 1)))))
          (TauCeti.normalGraphEmbedding (A.graph i) '' S') := by
          rw [himg_eq, (A.coord i).symm.isometry.euclideanHausdorffMeasure_image]
    _ ≤ (↑(K + 1) : ℝ≥0∞) ^ (d - 1) * volume S' := by
          simpa only [finrank_euclideanSpace_fin] using
            hlip.euclideanHausdorffMeasure_normalGraphEmbedding_image_le S'
    _ ≤ (C : ℝ≥0∞) * volume ((chartMap A i ⁻¹' s) ∩ B) := by
          have hC_eq : (C : ℝ≥0∞) = (↑(K + 1) : ℝ≥0∞) ^ (d - 1) := by simp [C]
          rw [hC_eq]
          exact mul_le_mul_right (measure_mono hsub_S') _

private lemma exists_lower_l2_bound_real {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℝ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        ‖f‖ ^ 2 ≤ C * ∑ i : Fin A.numCharts, ‖chartPullbackRealL A i f‖ ^ 2 := by
  let σ := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
  have hchart : ∀ i : Fin A.numCharts, ∃ Ci : ℝ, 0 < Ci ∧
      ∀ f : Lp ℝ 2 σ,
        ‖smulBddMeasurableLp2L σ (A.ζ i) (A.ζ_contDiff i).continuous.aestronglyMeasurable
          (exists_bound_ζ A i).choose_spec.1 (exists_bound_ζ A i).choose_spec.2 f‖ ^ 2 ≤
          Ci * ‖chartPullbackRealL A i f‖ ^ 2 := by
    intro i
    obtain ⟨Ci, hCi⟩ := surfaceMeasure_restrict_tsupport_le_map A i
    refine ⟨(Ci : ℝ) + 1, by positivity, fun f ↦ ?_⟩
    let smZ := smulBddMeasurableLp2L σ (A.ζ i) (A.ζ_contDiff i).continuous.aestronglyMeasurable
      (exists_bound_ζ A i).choose_spec.1 (exists_bound_ζ A i).choose_spec.2
    let f_mk := (Lp.aestronglyMeasurable f).mk f
    let h : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ A.ζ i x * f_mk x
    have hh_meas : Measurable h :=
      (A.ζ_contDiff i).continuous.measurable.mul
        (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    have hsm_ae : (smZ f : _ → ℝ) =ᵐ[σ] h := by
      filter_upwards [smulBddMeasurableLp2L_ae σ (A.ζ i)
          (A.ζ_contDiff i).continuous.aestronglyMeasurable
          (exists_bound_ζ A i).choose_spec.1 (exists_bound_ζ A i).choose_spec.2 f,
        (Lp.aestronglyMeasurable f).ae_eq_mk] with x h1 h2
      rw [h1]; dsimp only [h]; rw [h2]
    let B := ball (0 : EuclideanSpace ℝ (Fin (d - 1))) (A.b i)
    have hmap_le : Measure.map (chartMap A i) (ν.restrict B) ≤ (1 : ℝ≥0∞) • σ := by
      rw [one_smul]; exact map_volume_chartMap_ball_le_surfaceMeasure A i
    have hqmp : QuasiMeasurePreserving (chartMap A i) (ν.restrict B) σ :=
      QuasiMeasurePreserving.of_map_le_smul (continuous_chartMap A i).measurable hmap_le
    have hpull_ae : (fun y' ↦ h (chartMap A i y')) =ᵐ[ν.restrict B]
        (chartPullbackRealL A i f : _ → ℝ) := by
      have hf_mk_ae : (fun y' ↦ f_mk (chartMap A i y')) =ᵐ[ν.restrict B]
          (fun y' ↦ f (chartMap A i y')) :=
        hqmp.ae (Lp.aestronglyMeasurable f).ae_eq_mk.symm
      filter_upwards [hf_mk_ae, ae_restrict_of_ae (chartPullbackRealL_ae A i f)] with y' h1 h2
      dsimp only [h]
      rw [h1, h2]
    have hlint : ENNReal.ofReal (‖smZ f‖ ^ 2) ≤
        ENNReal.ofReal (((Ci : ℝ) + 1) * ‖chartPullbackRealL A i f‖ ^ 2) := by
      have hnorm_lhs : ENNReal.ofReal (‖smZ f‖ ^ 2) =
          ∫⁻ x, ENNReal.ofReal (‖(smZ f : _ → ℝ) x‖ ^ 2) ∂σ := by
        rw [← Lp.integral_norm_sq_eq_norm_sq (smZ f)]
        have hint : Integrable (fun x ↦ ‖(smZ f : _ → ℝ) x‖ ^ 2) σ := by
          simpa using (Lp.memLp (smZ f)).integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ sq_nonneg _))
      have hnorm_rhs : ENNReal.ofReal (((Ci : ℝ) + 1) * ‖chartPullbackRealL A i f‖ ^ 2) =
          ENNReal.ofReal ((Ci : ℝ) + 1) *
            ∫⁻ y', ENNReal.ofReal (‖(chartPullbackRealL A i f : _ → ℝ) y'‖ ^ 2) ∂ν := by
        rw [ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← Lp.integral_norm_sq_eq_norm_sq (chartPullbackRealL A i f)]
        have hint : Integrable (fun y' ↦ ‖(chartPullbackRealL A i f : _ → ℝ) y'‖ ^ 2) ν := by
          simpa using (Lp.memLp (chartPullbackRealL A i f)).integrable_norm_rpow
            two_ne_zero ENNReal.ofNat_ne_top
        exact (ofReal_integral_eq_lintegral_ofReal hint
          (Eventually.of_forall fun _ ↦ sq_nonneg _))
      rw [hnorm_lhs, hnorm_rhs]
      calc
        ∫⁻ x, ENNReal.ofReal (‖(smZ f : _ → ℝ) x‖ ^ 2) ∂σ
            = ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2) ∂σ :=
              lintegral_congr_ae (hsm_ae.mono fun x hx ↦ by dsimp only; rw [hx])
        _ = ∫⁻ x in tsupport (A.ζ i), ENNReal.ofReal (‖h x‖ ^ 2) ∂σ := by
              rw [← lintegral_indicator (isClosed_tsupport (A.ζ i)).measurableSet]
              refine lintegral_congr fun x ↦ ?_
              by_cases hx : x ∈ tsupport (A.ζ i)
              · simp [hx]
              · simp [hx, h, image_eq_zero_of_notMem_tsupport hx]
        _ ≤ ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2)
              ∂((Ci : ℝ≥0∞) • Measure.map (chartMap A i) (ν.restrict B)) :=
              lintegral_mono' hCi le_rfl
        _ = (Ci : ℝ≥0∞) * ∫⁻ x, ENNReal.ofReal (‖h x‖ ^ 2)
              ∂(Measure.map (chartMap A i) (ν.restrict B)) :=
              lintegral_smul_measure _ _
        _ = (Ci : ℝ≥0∞) * ∫⁻ y' in B, ENNReal.ofReal (‖h (chartMap A i y')‖ ^ 2) ∂ν := by
              congr 1
              exact lintegral_map (ENNReal.continuous_ofReal.measurable.comp
                (hh_meas.norm.pow_const 2)) (continuous_chartMap A i).measurable
        _ = (Ci : ℝ≥0∞) * ∫⁻ y' in B,
              ENNReal.ofReal (‖(chartPullbackRealL A i f : _ → ℝ) y'‖ ^ 2) ∂ν := by
              congr 1
              refine lintegral_congr_ae (hpull_ae.mono fun y' hy' ↦ ?_)
              have hy'' : h (chartMap A i y') = (chartPullbackRealL A i f : _ → ℝ) y' := hy'
              change ENNReal.ofReal (‖h (chartMap A i y')‖ ^ 2) =
                ENNReal.ofReal (‖(chartPullbackRealL A i f : _ → ℝ) y'‖ ^ 2)
              rw [hy'']
        _ ≤ (Ci : ℝ≥0∞) * ∫⁻ y',
              ENNReal.ofReal (‖(chartPullbackRealL A i f : _ → ℝ) y'‖ ^ 2) ∂ν :=
              mul_le_mul_right (setLIntegral_le_lintegral _ _) _
        _ ≤ ENNReal.ofReal ((Ci : ℝ) + 1) *
              ∫⁻ y', ENNReal.ofReal (‖(chartPullbackRealL A i f : _ → ℝ) y'‖ ^ 2) ∂ν := by
              refine mul_le_mul_left ?_ _
              rw [ENNReal.ofReal_add (NNReal.coe_nonneg Ci) zero_le_one, ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_one]
              exact le_self_add
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hlint
  choose Ci hCi_pos hCi using hchart
  let Csum : ℝ := ∑ i : Fin A.numCharts, Ci i
  refine ⟨max ((A.numCharts : ℝ) * Csum) 1, by positivity, fun f ↦ ?_⟩
  let smZ : Fin A.numCharts → (Lp ℝ 2 σ →L[ℝ] Lp ℝ 2 σ) := fun i ↦
    smulBddMeasurableLp2L σ (A.ζ i) (A.ζ_contDiff i).continuous.aestronglyMeasurable
      (exists_bound_ζ A i).choose_spec.1 (exists_bound_ζ A i).choose_spec.2
  have hf_eq : f = ∑ i : Fin A.numCharts, smZ i f := by
    apply Lp.ext
    have hsm_all : ∀ᵐ x ∂σ, ∀ i : Fin A.numCharts, smZ i f x = A.ζ i x * f x :=
      ae_all_iff.mpr fun i ↦ smulBddMeasurableLp2L_ae σ (A.ζ i)
        (A.ζ_contDiff i).continuous.aestronglyMeasurable
        (exists_bound_ζ A i).choose_spec.1 (exists_bound_ζ A i).choose_spec.2 f
    filter_upwards [TauCeti.PDE.ae_surfaceMeasure_frontier (Ω : Set (EuclideanSpace ℝ (Fin d))),
      Lp.coeFn_fun_finsetSum Finset.univ (fun i : Fin A.numCharts ↦ smZ i f), hsm_all]
      with x hxfr hsum hterm
    rw [hsum, Finset.sum_congr rfl fun i _ ↦ hterm i, ← Finset.sum_mul]
    have hζ₀ : A.ζ₀ x = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hx0 ↦ hxfr.2 ?_
      rw [Ω.isOpen.interior_eq]
      exact A.ζ₀_tsupport hx0
    have h1 := A.sum_eq_one x (frontier_subset_closure hxfr)
    rw [hζ₀, zero_add] at h1
    rw [h1, one_mul]
  have hnorm_sum : ‖f‖ ≤ ∑ i : Fin A.numCharts, ‖smZ i f‖ := by
    conv_lhs => rw [hf_eq]
    exact norm_sum_le _ _
  have hcs : (∑ i : Fin A.numCharts, ‖smZ i f‖) ^ 2 ≤
      (A.numCharts : ℝ) * ∑ i : Fin A.numCharts, ‖smZ i f‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin A.numCharts))
      (fun _ ↦ (1 : ℝ)) (fun i ↦ ‖smZ i f‖)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] using h
  have hterm_le : ∀ i : Fin A.numCharts,
      ‖smZ i f‖ ^ 2 ≤ Csum * ‖chartPullbackRealL A i f‖ ^ 2 := fun i ↦
    (hCi i f).trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun j _ ↦ (hCi_pos j).le) (Finset.mem_univ i)) (sq_nonneg _))
  calc
    ‖f‖ ^ 2 ≤ (∑ i : Fin A.numCharts, ‖smZ i f‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg f) hnorm_sum 2
    _ ≤ (A.numCharts : ℝ) * ∑ i : Fin A.numCharts, ‖smZ i f‖ ^ 2 := hcs
    _ ≤ (A.numCharts : ℝ) * ∑ i : Fin A.numCharts, Csum * ‖chartPullbackRealL A i f‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm_le i) (Nat.cast_nonneg _)
    _ = ((A.numCharts : ℝ) * Csum) * ∑ i : Fin A.numCharts, ‖chartPullbackRealL A i f‖ ^ 2 := by
      rw [← Finset.mul_sum]; ring
    _ ≤ max ((A.numCharts : ℝ) * Csum) 1 *
          ∑ i : Fin A.numCharts, ‖chartPullbackRealL A i f‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

end BoundaryCharts

/-! ### Section 2: Atlas-Dependent and Canonical Spaces $H^{k + 1/2}(\partial\Omega; \mathbb{C})$ -/

section BoundarySobolevSpaces

/-- Atlas-dependent boundary fractional Sobolev membership `f ∈ H^{k + 1/2}(∂Ω; ℂ)` with respect
to a smooth boundary atlas `A`: every local pullback `chartPullbackComplexL A i f` lies in
`H^{k + 1/2}(ℝ^{d-1}; ℂ)`. -/
def MemBoundarySobolevHalfWith {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  ∀ i : Fin A.numCharts, MemSobolevHalf (d - 1) k (chartPullbackComplexL A i f)

theorem memBoundarySobolevHalfWith_def {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemBoundarySobolevHalfWith A k f =
      ∀ i : Fin A.numCharts, MemSobolevHalf (d - 1) k (chartPullbackComplexL A i f) := by rfl

/-- Squared Hilbert norm on `H^{k + 1/2}(∂Ω; ℂ)` with respect to boundary atlas `A`. -/
def boundarySobolevHalfNormSqWith {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  ∑ i : Fin A.numCharts, sobolevHalfNormSq (d - 1) k (chartPullbackComplexL A i f)

theorem boundarySobolevHalfNormSqWith_def {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNormSqWith A k f =
      ∑ i : Fin A.numCharts, sobolevHalfNormSq (d - 1) k (chartPullbackComplexL A i f) := by rfl

/-- Hilbert norm `‖f‖_{H^{k + 1/2}(∂Ω; ℂ), A}` with respect to boundary atlas `A`. Returns `0`
only when `f = 0` on `MemBoundarySobolevHalfWith A k`. -/
def boundarySobolevHalfNormWith {d : ℕ} {hd : 2 ≤ d} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  Real.sqrt (boundarySobolevHalfNormSqWith A k f)

theorem boundarySobolevHalfNormWith_def {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNormWith A k f = Real.sqrt (boundarySobolevHalfNormSqWith A k f) := by rfl

theorem boundarySobolevHalfNormSqWith_nonneg {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ boundarySobolevHalfNormSqWith A k f :=
  Finset.sum_nonneg fun _ _ ↦ sobolevHalfNormSq_nonneg (d - 1) k _

theorem boundarySobolevHalfNormWith_sq {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNormWith A k f ^ 2 = boundarySobolevHalfNormSqWith A k f := by
  rw [boundarySobolevHalfNormWith_def, Real.sq_sqrt (boundarySobolevHalfNormSqWith_nonneg A k f)]

theorem boundarySobolevHalfNormWith_nonneg {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ boundarySobolevHalfNormWith A k f :=
  Real.sqrt_nonneg _

theorem memBoundarySobolevHalfWith_zero {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ) :
    MemBoundarySobolevHalfWith A k 0 := fun i ↦ by
  rw [map_zero]; exact memSobolevHalf_zero (d - 1) k

@[simp] theorem boundarySobolevHalfNormWith_zero {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ) :
    boundarySobolevHalfNormWith A k 0 = 0 := by
  simp [boundarySobolevHalfNormWith, boundarySobolevHalfNormSqWith]

theorem memBoundarySobolevHalfWith_neg {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    {f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalfWith A k f) :
    MemBoundarySobolevHalfWith A k (-f) := fun i ↦ by
  rw [map_neg]; exact memSobolevHalf_neg (hf i)

@[simp] theorem boundarySobolevHalfNormWith_neg {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNormWith A k (-f) = boundarySobolevHalfNormWith A k f := by
  simp [boundarySobolevHalfNormWith, boundarySobolevHalfNormSqWith, sobolevHalfNormSq_neg]

theorem memBoundarySobolevHalfWith_smul {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (c : ℂ) {f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalfWith A k f) :
    MemBoundarySobolevHalfWith A k (c • f) := fun i ↦ by
  rw [map_smul]; exact memSobolevHalf_smul c (hf i)

theorem boundarySobolevHalfNormWith_smul {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    (c : ℂ) (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNormWith A k (c • f) = ‖c‖ * boundarySobolevHalfNormWith A k f := by
  rw [boundarySobolevHalfNormWith, boundarySobolevHalfNormWith]
  have hsq : boundarySobolevHalfNormSqWith A k (c • f) =
      ‖c‖ ^ 2 * boundarySobolevHalfNormSqWith A k f := by
    simp only [boundarySobolevHalfNormSqWith, map_smul, sobolevHalfNormSq_smul, Finset.mul_sum]
  rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]

theorem memBoundarySobolevHalfWith_add {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalfWith A k f) (hg : MemBoundarySobolevHalfWith A k g) :
    MemBoundarySobolevHalfWith A k (f + g) := fun i ↦ by
  rw [map_add]; exact memSobolevHalf_add (hf i) (hg i)

theorem memBoundarySobolevHalfWith_sub {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalfWith A k f) (hg : MemBoundarySobolevHalfWith A k g) :
    MemBoundarySobolevHalfWith A k (f - g) := by
  rw [sub_eq_add_neg]
  exact memBoundarySobolevHalfWith_add A k hf (memBoundarySobolevHalfWith_neg A k hg)

theorem boundarySobolevHalfNormWith_add_le {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalfWith A k f) (hg : MemBoundarySobolevHalfWith A k g) :
    boundarySobolevHalfNormWith A k (f + g) ≤
      boundarySobolevHalfNormWith A k f + boundarySobolevHalfNormWith A k g := by
  let a : Fin A.numCharts → ℝ := fun i ↦ sobolevHalfNorm (d - 1) k (chartPullbackComplexL A i f)
  let b : Fin A.numCharts → ℝ := fun i ↦ sobolevHalfNorm (d - 1) k (chartPullbackComplexL A i g)
  let c : Fin A.numCharts → ℝ :=
    fun i ↦ sobolevHalfNorm (d - 1) k (chartPullbackComplexL A i (f + g))
  have hca (i : Fin A.numCharts) : c i ≤ a i + b i := by
    change sobolevHalfNorm (d - 1) k (chartPullbackComplexL A i (f + g)) ≤ _
    rw [map_add]
    exact sobolevHalfNorm_add_le (hf i) (hg i)
  have hsq_eq (w : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
      boundarySobolevHalfNormSqWith A k w =
        ∑ i : Fin A.numCharts, sobolevHalfNorm (d - 1) k (chartPullbackComplexL A i w) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (sobolevHalfNorm_sq (d - 1) k (chartPullbackComplexL A i w)).symm
  have hcs : ∑ i : Fin A.numCharts, a i * b i ≤
      Real.sqrt (∑ i : Fin A.numCharts, a i ^ 2) * Real.sqrt (∑ i : Fin A.numCharts, b i ^ 2) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin A.numCharts)) a b
    have hpow : (∑ i : Fin A.numCharts, a i * b i) ^ 2 ≤
        (Real.sqrt (∑ i : Fin A.numCharts, a i ^ 2) *
          Real.sqrt (∑ i : Fin A.numCharts, b i ^ 2)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact h
    exact le_of_sq_le_sq hpow (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hsum_le : ∑ i : Fin A.numCharts, c i ^ 2 ≤
      (Real.sqrt (∑ i : Fin A.numCharts, a i ^ 2) +
        Real.sqrt (∑ i : Fin A.numCharts, b i ^ 2)) ^ 2 := by
    have h1 : ∑ i : Fin A.numCharts, c i ^ 2 ≤ ∑ i : Fin A.numCharts, (a i + b i) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (sobolevHalfNorm_nonneg _ _ _) (hca i) 2
    calc
      ∑ i : Fin A.numCharts, c i ^ 2
          ≤ ∑ i : Fin A.numCharts, (a i + b i) ^ 2 := h1
      _ = (∑ i : Fin A.numCharts, a i ^ 2) + 2 * (∑ i : Fin A.numCharts, a i * b i) +
            ∑ i : Fin A.numCharts, b i ^ 2 := by
            have hmul : ∑ i : Fin A.numCharts, 2 * (a i * b i) =
                2 * ∑ i : Fin A.numCharts, a i * b i := (Finset.mul_sum _ _ _).symm
            have hadd : ∑ i : Fin A.numCharts, (a i + b i) ^ 2 =
                ∑ i : Fin A.numCharts, (a i ^ 2 + 2 * (a i * b i) + b i ^ 2) :=
              Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [hadd, Finset.sum_add_distrib, Finset.sum_add_distrib, hmul]
      _ ≤ (∑ i : Fin A.numCharts, a i ^ 2) +
            2 * (Real.sqrt (∑ i : Fin A.numCharts, a i ^ 2) *
              Real.sqrt (∑ i : Fin A.numCharts, b i ^ 2)) +
            ∑ i : Fin A.numCharts, b i ^ 2 := by linarith
      _ = (Real.sqrt (∑ i : Fin A.numCharts, a i ^ 2) +
            Real.sqrt (∑ i : Fin A.numCharts, b i ^ 2)) ^ 2 := by
            rw [add_sq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]; ring
  rw [boundarySobolevHalfNormWith, boundarySobolevHalfNormWith, boundarySobolevHalfNormWith,
    hsq_eq (f + g), hsq_eq f, hsq_eq g]
  exact (Real.sqrt_le_sqrt hsum_le).trans_eq
    (Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))

theorem boundarySobolevHalfNormWith_sub_le {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalfWith A k f) (hg : MemBoundarySobolevHalfWith A k g) :
    boundarySobolevHalfNormWith A k (f - g) ≤
      boundarySobolevHalfNormWith A k f + boundarySobolevHalfNormWith A k g := by
  rw [sub_eq_add_neg]
  exact (boundarySobolevHalfNormWith_add_le A k hf (memBoundarySobolevHalfWith_neg A k hg)).trans_eq
    (by rw [boundarySobolevHalfNormWith_neg])

theorem norm_le_boundarySobolevHalfNormWith {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        MemBoundarySobolevHalfWith A k f → ‖f‖ ≤ C * boundarySobolevHalfNormWith A k f := by
  obtain ⟨C₀, hC₀, hbd⟩ := exists_lower_l2_bound_real A
  refine ⟨Real.sqrt C₀, Real.sqrt_pos.mpr hC₀, fun f hf ↦ ?_⟩
  let σ := TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))
  let ν := (volume : Measure (EuclideanSpace ℝ (Fin (d - 1))))
  have hre := hbd (lpComplexReL σ f)
  have him := hbd (lpComplexImL σ f)
  have hpull_sq (i : Fin A.numCharts) :
      ‖chartPullbackRealL A i (lpComplexReL σ f)‖ ^ 2 +
        ‖chartPullbackRealL A i (lpComplexImL σ f)‖ ^ 2 ≤
        sobolevHalfNormSq (d - 1) k (chartPullbackComplexL A i f) := by
    rw [← re_chartPullbackComplexL A i f, ← im_chartPullbackComplexL A i f,
      ← norm_sq_lpComplex_eq ν (chartPullbackComplexL A i f)]
    have hnorm := norm_le_sobolevHalfNorm (hf i)
    exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (sobolevHalfNorm_sq _ _ _)
  have hsq : ‖f‖ ^ 2 ≤ C₀ * boundarySobolevHalfNormSqWith A k f := by
    rw [norm_sq_lpComplex_eq σ f]
    calc
      ‖lpComplexReL σ f‖ ^ 2 + ‖lpComplexImL σ f‖ ^ 2
          ≤ C₀ * (∑ i : Fin A.numCharts, ‖chartPullbackRealL A i (lpComplexReL σ f)‖ ^ 2) +
              C₀ * (∑ i : Fin A.numCharts, ‖chartPullbackRealL A i (lpComplexImL σ f)‖ ^ 2) :=
            add_le_add hre him
      _ = C₀ * ∑ i : Fin A.numCharts,
            (‖chartPullbackRealL A i (lpComplexReL σ f)‖ ^ 2 +
              ‖chartPullbackRealL A i (lpComplexImL σ f)‖ ^ 2) := by
            rw [← mul_add, ← Finset.sum_add_distrib]
      _ ≤ C₀ * boundarySobolevHalfNormSqWith A k f :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hpull_sq i) hC₀.le
  have hsq2 : ‖f‖ ^ 2 ≤ (Real.sqrt C₀ * boundarySobolevHalfNormWith A k f) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC₀.le, boundarySobolevHalfNormWith,
      Real.sq_sqrt (boundarySobolevHalfNormSqWith_nonneg A k f)]
    exact hsq
  exact le_of_sq_le_sq hsq2
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

theorem boundarySobolevHalfNormWith_eq_zero_iff {d : ℕ} {hd : 2 ≤ d}
    {Ω : Opens (EuclideanSpace ℝ (Fin d))} (A : TauCeti.PDE.SmoothBoundaryAtlas hd Ω) (k : ℕ)
    {f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalfWith A k f) :
    boundarySobolevHalfNormWith A k f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    obtain ⟨C, _, hle⟩ := norm_le_boundarySobolevHalfNormWith A k
    have hnorm := hle f hf
    rw [h0, mul_zero] at hnorm
    exact norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg f))
  · intro h0
    rw [h0, boundarySobolevHalfNormWith_zero]

/-- Canonical smooth boundary atlas selected from `TauCeti.PDE.exists_smoothBoundaryAtlas`. -/
def canonicalBoundaryAtlas {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) :
    TauCeti.PDE.SmoothBoundaryAtlas hd Ω :=
  (TauCeti.PDE.exists_smoothBoundaryAtlas hd hΩ).some

/-- Canonical boundary fractional Sobolev space membership `f ∈ H^{k + 1/2}(∂Ω; ℂ)` for a smooth
bounded domain `Ω ⊆ ℝ^d` (`d ≥ 2`). -/
def MemBoundarySobolevHalf {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Prop :=
  MemBoundarySobolevHalfWith (canonicalBoundaryAtlas hd hΩ) k f

theorem memBoundarySobolevHalf_def {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    MemBoundarySobolevHalf hd hΩ k f =
      MemBoundarySobolevHalfWith (canonicalBoundaryAtlas hd hΩ) k f := by rfl

/-- Squared canonical Hilbert norm `‖f‖_{H^{k + 1/2}(∂Ω; ℂ)}^2`. -/
def boundarySobolevHalfNormSq {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  boundarySobolevHalfNormSqWith (canonicalBoundaryAtlas hd hΩ) k f

theorem boundarySobolevHalfNormSq_def {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNormSq hd hΩ k f =
      boundarySobolevHalfNormSqWith (canonicalBoundaryAtlas hd hΩ) k f := by rfl

/-- Canonical Hilbert norm `‖f‖_{H^{k + 1/2}(∂Ω; ℂ)}`. -/
def boundarySobolevHalfNorm {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) : ℝ :=
  boundarySobolevHalfNormWith (canonicalBoundaryAtlas hd hΩ) k f

theorem boundarySobolevHalfNorm_def {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNorm hd hΩ k f =
      boundarySobolevHalfNormWith (canonicalBoundaryAtlas hd hΩ) k f := by rfl

theorem boundarySobolevHalfNorm_sq {d : ℕ} (hd : 2 ≤ d) {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNorm hd hΩ k f ^ 2 = boundarySobolevHalfNormSq hd hΩ k f :=
  boundarySobolevHalfNormWith_sq (canonicalBoundaryAtlas hd hΩ) k f

theorem boundarySobolevHalfNormSq_nonneg {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ boundarySobolevHalfNormSq hd hΩ k f :=
  boundarySobolevHalfNormSqWith_nonneg (canonicalBoundaryAtlas hd hΩ) k f

theorem boundarySobolevHalfNorm_nonneg {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    0 ≤ boundarySobolevHalfNorm hd hΩ k f :=
  boundarySobolevHalfNormWith_nonneg (canonicalBoundaryAtlas hd hΩ) k f

theorem memBoundarySobolevHalf_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    MemBoundarySobolevHalf hd hΩ k 0 :=
  memBoundarySobolevHalfWith_zero (canonicalBoundaryAtlas hd hΩ) k

@[simp] theorem boundarySobolevHalfNorm_zero {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    boundarySobolevHalfNorm hd hΩ k 0 = 0 :=
  boundarySobolevHalfNormWith_zero (canonicalBoundaryAtlas hd hΩ) k

theorem memBoundarySobolevHalf_neg {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalf hd hΩ k f) :
    MemBoundarySobolevHalf hd hΩ k (-f) :=
  memBoundarySobolevHalfWith_neg (canonicalBoundaryAtlas hd hΩ) k hf

@[simp] theorem boundarySobolevHalfNorm_neg {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNorm hd hΩ k (-f) = boundarySobolevHalfNorm hd hΩ k f :=
  boundarySobolevHalfNormWith_neg (canonicalBoundaryAtlas hd hΩ) k f

theorem memBoundarySobolevHalf_smul {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (c : ℂ) {f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalf hd hΩ k f) :
    MemBoundarySobolevHalf hd hΩ k (c • f) :=
  memBoundarySobolevHalfWith_smul (canonicalBoundaryAtlas hd hΩ) k c hf

theorem boundarySobolevHalfNorm_smul {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    (c : ℂ) (f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    boundarySobolevHalfNorm hd hΩ k (c • f) = ‖c‖ * boundarySobolevHalfNorm hd hΩ k f :=
  boundarySobolevHalfNormWith_smul (canonicalBoundaryAtlas hd hΩ) k c f

theorem memBoundarySobolevHalf_add {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalf hd hΩ k f) (hg : MemBoundarySobolevHalf hd hΩ k g) :
    MemBoundarySobolevHalf hd hΩ k (f + g) :=
  memBoundarySobolevHalfWith_add (canonicalBoundaryAtlas hd hΩ) k hf hg

theorem memBoundarySobolevHalf_sub {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalf hd hΩ k f) (hg : MemBoundarySobolevHalf hd hΩ k g) :
    MemBoundarySobolevHalf hd hΩ k (f - g) :=
  memBoundarySobolevHalfWith_sub (canonicalBoundaryAtlas hd hΩ) k hf hg

theorem boundarySobolevHalfNorm_add_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalf hd hΩ k f) (hg : MemBoundarySobolevHalf hd hΩ k g) :
    boundarySobolevHalfNorm hd hΩ k (f + g) ≤
      boundarySobolevHalfNorm hd hΩ k f + boundarySobolevHalfNorm hd hΩ k g :=
  boundarySobolevHalfNormWith_add_le (canonicalBoundaryAtlas hd hΩ) k hf hg

theorem boundarySobolevHalfNorm_sub_le {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {f g : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalf hd hΩ k f) (hg : MemBoundarySobolevHalf hd hΩ k g) :
    boundarySobolevHalfNorm hd hΩ k (f - g) ≤
      boundarySobolevHalfNorm hd hΩ k f + boundarySobolevHalfNorm hd hΩ k g :=
  boundarySobolevHalfNormWith_sub_le (canonicalBoundaryAtlas hd hΩ) k hf hg

theorem norm_le_boundarySobolevHalfNorm {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d)))),
        MemBoundarySobolevHalf hd hΩ k f → ‖f‖ ≤ C * boundarySobolevHalfNorm hd hΩ k f :=
  norm_le_boundarySobolevHalfNormWith (canonicalBoundaryAtlas hd hΩ) k

theorem boundarySobolevHalfNorm_eq_zero_iff {d : ℕ} (hd : 2 ≤ d)
    {Ω : Opens (EuclideanSpace ℝ (Fin d))}
    (hΩ : TauCeti.PDE.IsSmoothBoundedDomain (Ω : Set (EuclideanSpace ℝ (Fin d)))) (k : ℕ)
    {f : Lp ℂ 2 (TauCeti.PDE.surfaceMeasure (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hf : MemBoundarySobolevHalf hd hΩ k f) :
    boundarySobolevHalfNorm hd hΩ k f = 0 ↔ f = 0 :=
  boundarySobolevHalfNormWith_eq_zero_iff (canonicalBoundaryAtlas hd hΩ) k hf

end BoundarySobolevSpaces

end ComplexSobolev

end
