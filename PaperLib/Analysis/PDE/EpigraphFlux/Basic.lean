module

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import TauCeti.Analysis.Normed.Lp.GraphDomain

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.Analysis.Calculus.FDeriv.WithLp
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.GraphFlattening
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.Mollification.Lipschitz
import TauCeti.MeasureTheory.Function.AreaFormula.Graph
import TauCeti.MeasureTheory.Integral.DivergenceTheorem.ProdHalfSpace

/-!
# Lipschitz Graph Surface Geometry, Area Cancellation, and $C^1$ Epigraph Divergence

This module develops geometric surface stretch factors and unit normals on normal graphs in
`WithLp 2 (ℝ × E)`, Rademacher-extended surface-flux area cancellation, and the divergence
theorem for compactly supported $C^1$ vector fields on Lipschitz epigraphs.

## Main declarations

* `TauCeti.PDE.graphSurfaceFactor`, `TauCeti.PDE.graphUpwardNormal`,
  `TauCeti.PDE.graphUpwardUnitNormal`, `TauCeti.PDE.graphDownwardUnitNormal`: geometric
  surface stretch factor $\sqrt{1 + \|\nabla \varphi\|^2}$ and upward/downward unit normals on
  normal graphs in `WithLp 2 (ℝ × E)`.
* `TauCeti.PDE.lintegral_normalGraphEmbedding_image_eq_of_lipschitz`,
  `TauCeti.PDE.integrableOn_normalGraphEmbedding_image_iff_of_lipschitz`,
  `TauCeti.PDE.integral_normalGraphEmbedding_image_eq_of_lipschitz`: Rademacher-extended
  area formulas on Lipschitz normal graphs.
* `TauCeti.PDE.integral_normalGraphEmbedding_flux_eq_of_lipschitz`,
  `TauCeti.PDE.integral_normalGraphEmbedding_flux_mul_fst_eq_of_lipschitz`,
  `TauCeti.PDE.integral_normalGraphEmbedding_surfaceFactor_mul_flux_sq_eq`: exact
  cancellation between the geometric Hausdorff surface factor and the unit normal denominator
  for normal-flux integrals and surface-weighted squared-flux integrals.
* `TauCeti.PDE.pointwiseDiv_withLp_eq`,
  `TauCeti.PDE.setIntegral_normalHalfSpace_pointwiseDiv`,
  `TauCeti.PDE.integral_pointwiseDiv_normalEpigraph_of_contDiff_two`,
  `TauCeti.PDE.integral_pointwiseDiv_normalEpigraph_of_contDiff`: coordinate divergence
  decomposition, half-space divergence theorem, and divergence theorem for compactly supported
  $C^1$ vector fields on Lipschitz epigraphs.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter InnerProductSpace MeasureTheory Metric Module Set TauCeti TopologicalSpace
open scoped ContDiff Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

/-! ### 1. Normal Graph Geometry, Surface Stretch Factor, and Unit Normals -/

section GraphGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Geometric surface stretch factor $\sqrt{1 + \|\nabla \varphi(y)\|^2}$ of a normal graph
$y \mapsto (\varphi(y), y)$ in `WithLp 2 (ℝ × E)`. -/
def graphSurfaceFactor (φ : E → ℝ) (y : E) : ℝ :=
  Real.sqrt (1 + ‖∇ φ y‖ ^ 2)

/-- Definitional unfolding of `TauCeti.PDE.graphSurfaceFactor`. -/
theorem graphSurfaceFactor_def (φ : E → ℝ) :
    graphSurfaceFactor φ = fun y ↦ Real.sqrt (1 + ‖∇ φ y‖ ^ 2) := rfl

/-- Pointwise evaluation of `TauCeti.PDE.graphSurfaceFactor`. -/
@[grind =]
theorem graphSurfaceFactor_apply (φ : E → ℝ) (y : E) :
    graphSurfaceFactor φ y = Real.sqrt (1 + ‖∇ φ y‖ ^ 2) := rfl

/-- The geometric surface stretch factor is always at least `1`. -/
theorem one_le_graphSurfaceFactor (φ : E → ℝ) (y : E) : 1 ≤ graphSurfaceFactor φ y := by
  rw [graphSurfaceFactor_apply]
  exact Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))

/-- The geometric surface stretch factor is strictly positive everywhere. -/
theorem graphSurfaceFactor_pos (φ : E → ℝ) (y : E) : 0 < graphSurfaceFactor φ y :=
  zero_lt_one.trans_le (one_le_graphSurfaceFactor φ y)

/-- Square of the geometric surface stretch factor. -/
@[simp]
theorem graphSurfaceFactor_sq (φ : E → ℝ) (y : E) :
    graphSurfaceFactor φ y ^ 2 = 1 + ‖∇ φ y‖ ^ 2 := by
  rw [graphSurfaceFactor_apply]
  exact Real.sq_sqrt (by positivity)

private lemma norm_gradient_eq_norm_fderiv (φ : E → ℝ) (y : E) :
    ‖∇ φ y‖ = ‖fderiv ℝ φ y‖ := by
  rw [_root_.gradient, LinearIsometryEquiv.norm_map]

/-- Surface stretch factor in terms of the Fréchet derivative norm. -/
theorem graphSurfaceFactor_eq_sqrt_one_add_norm_fderiv_sq (φ : E → ℝ) (y : E) :
    graphSurfaceFactor φ y = Real.sqrt (1 + ‖fderiv ℝ φ y‖ ^ 2) := by
  rw [graphSurfaceFactor_apply, norm_gradient_eq_norm_fderiv]

/-- For a `K`-Lipschitz scalar function `φ`, `‖∇ φ y‖ ≤ K` everywhere. -/
theorem norm_gradient_le_of_lipschitzWith {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ)
    (y : E) : ‖∇ φ y‖ ≤ K := by
  rw [norm_gradient_eq_norm_fderiv]
  exact norm_fderiv_le_of_lipschitz ℝ hφ

/-- For a `K`-Lipschitz scalar function `φ`, `graphSurfaceFactor φ y ≤ √(1 + K²)` everywhere. -/
theorem graphSurfaceFactor_le_of_lipschitzWith {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ)
    (y : E) : graphSurfaceFactor φ y ≤ Real.sqrt (1 + (K : ℝ) ^ 2) := by
  rw [graphSurfaceFactor_apply]
  refine Real.sqrt_le_sqrt ?_
  gcongr
  exact norm_gradient_le_of_lipschitzWith hφ y

/-- Unnormalized upward normal `(1, -∇ φ(y))` to the normal graph `z = φ(y)` in
`WithLp 2 (ℝ × E)`. -/
def graphUpwardNormal (φ : E → ℝ) (y : E) : WithLp 2 (ℝ × E) :=
  WithLp.toLp 2 (1, -∇ φ y)

/-- Definitional unfolding of `TauCeti.PDE.graphUpwardNormal`. -/
theorem graphUpwardNormal_def (φ : E → ℝ) :
    graphUpwardNormal φ = fun y ↦ WithLp.toLp 2 (1, -∇ φ y) := rfl

/-- First (vertical) coordinate of `TauCeti.PDE.graphUpwardNormal`. -/
@[simp, grind =]
theorem fst_graphUpwardNormal (φ : E → ℝ) (y : E) : (graphUpwardNormal φ y).fst = 1 := rfl

/-- Second (tangential) coordinate of `TauCeti.PDE.graphUpwardNormal`. -/
@[simp, grind =]
theorem snd_graphUpwardNormal (φ : E → ℝ) (y : E) : (graphUpwardNormal φ y).snd = -∇ φ y := rfl

/-- Euclidean norm of `TauCeti.PDE.graphUpwardNormal` equals `TauCeti.PDE.graphSurfaceFactor`. -/
@[simp]
theorem norm_graphUpwardNormal (φ : E → ℝ) (y : E) :
    ‖graphUpwardNormal φ y‖ = graphSurfaceFactor φ y := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (graphSurfaceFactor_pos φ y).le,
    WithLp.prod_norm_sq_eq_of_L2, fst_graphUpwardNormal, snd_graphUpwardNormal,
    Real.norm_eq_abs, sq_abs, one_pow, norm_neg, graphSurfaceFactor_sq]

/-- Inner product of any vector `v` with `graphUpwardNormal φ y`. -/
theorem inner_graphUpwardNormal (φ : E → ℝ) (y : E) (v : WithLp 2 (ℝ × E)) :
    ⟪v, graphUpwardNormal φ y⟫_ℝ = v.fst - ⟪v.snd, ∇ φ y⟫_ℝ := by
  rw [WithLp.prod_inner_apply]
  simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, fst_graphUpwardNormal, snd_graphUpwardNormal,
    RCLike.inner_apply, conj_trivial, one_mul, inner_neg_right]
  ring

/-- Normalized upward unit normal `(1 + ‖∇ φ(y)‖²)^(-1/2) (1, -∇ φ(y))` to the normal graph
`z = φ(y)` in `WithLp 2 (ℝ × E)`. -/
def graphUpwardUnitNormal (φ : E → ℝ) (y : E) : WithLp 2 (ℝ × E) :=
  (graphSurfaceFactor φ y)⁻¹ • graphUpwardNormal φ y

/-- Definitional unfolding of `TauCeti.PDE.graphUpwardUnitNormal`. -/
theorem graphUpwardUnitNormal_def (φ : E → ℝ) :
    graphUpwardUnitNormal φ = fun y ↦ (graphSurfaceFactor φ y)⁻¹ • graphUpwardNormal φ y := rfl

/-- First (vertical) coordinate of `TauCeti.PDE.graphUpwardUnitNormal`. -/
@[simp, grind =]
theorem fst_graphUpwardUnitNormal (φ : E → ℝ) (y : E) :
    (graphUpwardUnitNormal φ y).fst = (graphSurfaceFactor φ y)⁻¹ := by
  simp [graphUpwardUnitNormal_def]

/-- Second (tangential) coordinate of `TauCeti.PDE.graphUpwardUnitNormal`. -/
@[simp, grind =]
theorem snd_graphUpwardUnitNormal (φ : E → ℝ) (y : E) :
    (graphUpwardUnitNormal φ y).snd = -((graphSurfaceFactor φ y)⁻¹ • ∇ φ y) := by
  simp [graphUpwardUnitNormal_def]

/-- `TauCeti.PDE.graphUpwardUnitNormal` has unit Euclidean norm at every point. -/
@[simp]
theorem norm_graphUpwardUnitNormal (φ : E → ℝ) (y : E) : ‖graphUpwardUnitNormal φ y‖ = 1 := by
  rw [graphUpwardUnitNormal_def, norm_smul, norm_graphUpwardNormal, Real.norm_of_nonneg
    (inv_nonneg.2 (graphSurfaceFactor_pos φ y).le)]
  exact inv_mul_cancel₀ (graphSurfaceFactor_pos φ y).ne'

/-- Exact cancellation between `graphSurfaceFactor` and the inner product with
`graphUpwardUnitNormal`. -/
theorem graphSurfaceFactor_mul_inner_graphUpwardUnitNormal (φ : E → ℝ) (y : E)
    (v : WithLp 2 (ℝ × E)) :
    graphSurfaceFactor φ y * ⟪v, graphUpwardUnitNormal φ y⟫_ℝ = v.fst - ⟪v.snd, ∇ φ y⟫_ℝ := by
  rw [graphUpwardUnitNormal_def, real_inner_smul_right, inner_graphUpwardNormal]
  have hpos := (graphSurfaceFactor_pos φ y).ne'
  field_simp [hpos]

/-- Normalized downward unit normal `-graphUpwardUnitNormal φ y` (outward unit normal of the
epigraph `{x | φ x.snd < x.fst}`). -/
def graphDownwardUnitNormal (φ : E → ℝ) (y : E) : WithLp 2 (ℝ × E) :=
  -graphUpwardUnitNormal φ y

/-- Definitional unfolding of `TauCeti.PDE.graphDownwardUnitNormal`. -/
theorem graphDownwardUnitNormal_def (φ : E → ℝ) :
    graphDownwardUnitNormal φ = fun y ↦ -graphUpwardUnitNormal φ y := rfl

/-- First (vertical) coordinate of `TauCeti.PDE.graphDownwardUnitNormal`. -/
@[simp, grind =]
theorem fst_graphDownwardUnitNormal (φ : E → ℝ) (y : E) :
    (graphDownwardUnitNormal φ y).fst = -(graphSurfaceFactor φ y)⁻¹ := by
  simp [graphDownwardUnitNormal_def]

/-- Second (tangential) coordinate of `TauCeti.PDE.graphDownwardUnitNormal`. -/
@[simp, grind =]
theorem snd_graphDownwardUnitNormal (φ : E → ℝ) (y : E) :
    (graphDownwardUnitNormal φ y).snd = (graphSurfaceFactor φ y)⁻¹ • ∇ φ y := by
  simp [graphDownwardUnitNormal_def]

/-- `TauCeti.PDE.graphDownwardUnitNormal` has unit Euclidean norm at every point. -/
@[simp]
theorem norm_graphDownwardUnitNormal (φ : E → ℝ) (y : E) : ‖graphDownwardUnitNormal φ y‖ = 1 := by
  rw [graphDownwardUnitNormal_def, norm_neg, norm_graphUpwardUnitNormal]

/-- Exact cancellation between `graphSurfaceFactor` and the inner product with
`graphDownwardUnitNormal`. -/
theorem graphSurfaceFactor_mul_inner_graphDownwardUnitNormal (φ : E → ℝ) (y : E)
    (v : WithLp 2 (ℝ × E)) :
    graphSurfaceFactor φ y * ⟪v, graphDownwardUnitNormal φ y⟫_ℝ = ⟪v.snd, ∇ φ y⟫_ℝ - v.fst := by
  rw [graphDownwardUnitNormal_def, inner_neg_right, mul_neg,
    graphSurfaceFactor_mul_inner_graphUpwardUnitNormal]
  ring

end GraphGeometry

/-! ### 2. Lipschitz Graph Surface Integration and Exact Flux Cancellation -/

section LipschitzAreaFormula

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `gradient φ` for a `K`-Lipschitz function `φ : E → ℝ` with respect to
Lebesgue measure on `E`. -/
theorem aestronglyMeasurable_gradient_of_lipschitzWith {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) :
    AEStronglyMeasurable (fun y : E ↦ ∇ φ y) (volume : Measure E) := by
  let b := stdOrthonormalBasis ℝ E
  have hcoord : (fun y : E ↦ ∇ φ y) =ᵐ[volume]
      fun y : E ↦ ∑ i, lineDeriv ℝ φ y (b i) • b i := by
    filter_upwards [hφ.ae_differentiableAt (μ := volume)] with y hy
    rw [← b.sum_repr' (∇ φ y)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_comm, inner_gradient_left, (hy.hasFDerivAt.hasLineDerivAt (b i)).lineDeriv]
  refine AEStronglyMeasurable.congr ?_ hcoord.symm
  have hterm (i : Fin (finrank ℝ E)) :
      AEStronglyMeasurable (fun y : E ↦ lineDeriv ℝ φ y (b i)) volume :=
    aestronglyMeasurable_lineDeriv hφ.continuous volume
  exact Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ ↦ (hterm i).smul_const (b i)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] in
private lemma normalGraphEmbedding_eq {φ : E → ℝ} (y : E) :
    normalGraphEmbedding φ y = WithLp.toLp 2 (φ y, y) :=
  (WithLp.ext_iff 2).2 (Prod.ext (normalGraphEmbedding_fst φ y) (normalGraphEmbedding_snd φ y))

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma isClosedEmbedding_normalGraphEmbedding {φ : E → ℝ} (hφ : Continuous φ) :
    Topology.IsClosedEmbedding (normalGraphEmbedding φ) := by
  have heq : normalGraphEmbedding φ =
      (WithLp.homeomorphProd 2 ℝ E).symm ∘ fun y : E ↦ (φ y, y) := by
    funext y
    exact normalGraphEmbedding_eq y
  have h1 : Topology.IsClosedEmbedding (fun y : E ↦ (φ y, y)) := by
    refine .of_continuous_injective_isClosedMap (hφ.prodMk continuous_id)
      (fun a b h ↦ congrArg Prod.snd h) fun s hs ↦ ?_
    have hpre : (fun y : E ↦ (φ y, y)) '' s = {p : ℝ × E | p.1 = φ p.2} ∩ Prod.snd ⁻¹' s := by
      ext p
      simp only [mem_image, mem_inter_iff, Set.mem_ofPred_eq, mem_preimage]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨rfl, hy⟩
      · rintro ⟨h1, h2⟩
        exact ⟨p.2, h2, Prod.ext h1.symm rfl⟩
    rw [hpre]
    exact (isClosed_eq continuous_fst (hφ.comp continuous_snd)).inter (hs.preimage continuous_snd)
  rw [heq]
  exact (WithLp.homeomorphProd 2 ℝ E).symm.isClosedEmbedding.comp h1

private lemma exists_differentiable_fullSubset_of_lipschitzWith {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {s : Set E} (hs : MeasurableSet s) :
    ∃ s' : Set E, MeasurableSet s' ∧ s' ⊆ s ∧ volume (s \ s') = 0 ∧
      (∀ y ∈ s', DifferentiableAt ℝ φ y) ∧
      μHE[finrank ℝ E] (normalGraphEmbedding φ '' (s \ s')) = 0 := by
  have hnull : volume {y : E | ¬ DifferentiableAt ℝ φ y} = 0 :=
    ae_iff.mp (hφ.ae_differentiableAt (μ := volume))
  obtain ⟨N, hsubN, hNm, hN0⟩ := exists_measurable_superset_of_null hnull
  have hdiff0 : volume (s \ (s \ N)) = 0 :=
    measure_mono_null (fun y hy ↦ by
      by_contra hyN
      exact hy.2 ⟨hy.1, hyN⟩) hN0
  refine ⟨s \ N, hs.diff hNm, Set.sdiff_subset, hdiff0, fun y hy ↦ ?_, ?_⟩
  · by_contra hnd
    exact hy.2 (hsubN hnd)
  · rwa [hφ.euclideanHausdorffMeasure_normalGraphEmbedding_image_eq_zero_iff]

private lemma restrict_volume_eq_of_subset_null {s s' : Set E} (hs' : MeasurableSet s')
    (hs's : s' ⊆ s) (hnull : volume (s \ s') = 0) (hs : MeasurableSet s) :
    (volume : Measure E).restrict s = volume.restrict s' := by
  have hdecomp : s = s' ∪ (s \ s') := (Set.union_sdiff_cancel hs's).symm
  conv_lhs => rw [hdecomp]
  rw [Measure.restrict_union disjoint_sdiff_self_right (hs.diff hs'),
    Measure.restrict_eq_zero.2 hnull, add_zero]

private lemma restrict_graph_eq_of_subset_null {φ : E → ℝ} (hφ : Continuous φ)
    {s s' : Set E} (hs' : MeasurableSet s') (hs's : s' ⊆ s) (hs : MeasurableSet s)
    (hnull : μHE[finrank ℝ E] (normalGraphEmbedding φ '' (s \ s')) = 0) :
    (μHE[finrank ℝ E]).restrict (normalGraphEmbedding φ '' s) =
      (μHE[finrank ℝ E]).restrict (normalGraphEmbedding φ '' s') := by
  have hdecomp : normalGraphEmbedding φ '' s =
      normalGraphEmbedding φ '' s' ∪ normalGraphEmbedding φ '' (s \ s') := by
    rw [← image_union, Set.union_sdiff_cancel hs's]
  have hdisj : Disjoint (normalGraphEmbedding φ '' s')
      (normalGraphEmbedding φ '' (s \ s')) :=
    Set.disjoint_image_of_injective (injective_normalGraphEmbedding φ) disjoint_sdiff_self_right
  have hm : MeasurableSet (normalGraphEmbedding φ '' (s \ s')) :=
    (isClosedEmbedding_normalGraphEmbedding hφ).measurableEmbedding.measurableSet_image.mpr
      (hs.diff hs')
  rw [hdecomp, Measure.restrict_union hdisj hm, Measure.restrict_eq_zero.2 hnull, add_zero]

/-- **Rademacher-extended weighted area formula (extended nonnegative version)** on a
`K`-Lipschitz normal graph over any measurable set `s ⊆ E`. -/
theorem lintegral_normalGraphEmbedding_image_eq_of_lipschitz {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {s : Set E} (hs : MeasurableSet s)
    (g : WithLp 2 (ℝ × E) → ℝ≥0∞) :
    ∫⁻ z in normalGraphEmbedding φ '' s, g z ∂μHE[finrank ℝ E] =
      ∫⁻ y in s, ENNReal.ofReal (graphSurfaceFactor φ y) * g (normalGraphEmbedding φ y) := by
  obtain ⟨s', hs', hs's, hvol0, hdiff, hH0⟩ :=
    exists_differentiable_fullSubset_of_lipschitzWith hφ hs
  rw [restrict_graph_eq_of_subset_null hφ.continuous hs' hs's hs hH0,
    lintegral_normalGraphEmbedding_image_eq_lintegral_sqrt_one_add_norm_fderiv_sq_mul hs' hdiff g,
    restrict_volume_eq_of_subset_null hs' hs's hvol0 hs]
  refine setLIntegral_congr_fun hs' fun y _ ↦ ?_
  rw [graphSurfaceFactor_eq_sqrt_one_add_norm_fderiv_sq]

/-- **Rademacher-extended integrability equivalence** on a `K`-Lipschitz normal graph over any
measurable set `s ⊆ E`. -/
theorem integrableOn_normalGraphEmbedding_image_iff_of_lipschitz {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ)
    {s : Set E} (hs : MeasurableSet s) (g : WithLp 2 (ℝ × E) → F) :
    IntegrableOn g (normalGraphEmbedding φ '' s) μHE[finrank ℝ E] ↔
      IntegrableOn (fun y ↦ graphSurfaceFactor φ y • g (normalGraphEmbedding φ y)) s := by
  obtain ⟨s', hs', hs's, hvol0, hdiff, hH0⟩ :=
    exists_differentiable_fullSubset_of_lipschitzWith hφ hs
  rw [IntegrableOn, restrict_graph_eq_of_subset_null hφ.continuous hs' hs's hs hH0, ← IntegrableOn,
    integrableOn_normalGraphEmbedding_image_iff_integrableOn_sqrt_one_add_norm_fderiv_sq_smul
      hs' hdiff g,
    IntegrableOn, ← restrict_volume_eq_of_subset_null hs' hs's hvol0 hs]
  exact integrableOn_congr_fun (fun y _ ↦ by
    rw [graphSurfaceFactor_eq_sqrt_one_add_norm_fderiv_sq]) hs

/-- **Rademacher-extended Bochner surface integration** on a `K`-Lipschitz normal graph over any
measurable set `s ⊆ E`. -/
theorem integral_normalGraphEmbedding_image_eq_of_lipschitz {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {K : ℝ≥0} {φ : E → ℝ} (hφ : LipschitzWith K φ) {s : Set E}
    (hs : MeasurableSet s) (g : WithLp 2 (ℝ × E) → F) :
    ∫ z in normalGraphEmbedding φ '' s, g z ∂μHE[finrank ℝ E] =
      ∫ y in s, graphSurfaceFactor φ y • g (normalGraphEmbedding φ y) := by
  obtain ⟨s', hs', hs's, hvol0, hdiff, hH0⟩ :=
    exists_differentiable_fullSubset_of_lipschitzWith hφ hs
  rw [restrict_graph_eq_of_subset_null hφ.continuous hs' hs's hs hH0,
    integral_normalGraphEmbedding_image_eq_integral_sqrt_one_add_norm_fderiv_sq_smul hs' hdiff g,
    restrict_volume_eq_of_subset_null hs' hs's hvol0 hs]
  refine setIntegral_congr_fun hs' fun y _ ↦ ?_
  rw [graphSurfaceFactor_eq_sqrt_one_add_norm_fderiv_sq]

/-- **Exact graph vertical-flux identity**: the surface integral of
`⟪u z, graphUpwardUnitNormal φ z.snd⟫_ℝ * w z.snd` over `normalGraphEmbedding φ '' s` equals the
horizontal integral of `((u (φ y, y)).fst - ⟪(u (φ y, y)).snd, ∇ φ y⟫_ℝ) * w y` over `s`, with
exact cancellation of `graphSurfaceFactor φ y`. -/
theorem integral_normalGraphEmbedding_flux_eq_of_lipschitz {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {s : Set E} (hs : MeasurableSet s)
    (u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) (w : E → ℝ) :
    ∫ z in normalGraphEmbedding φ '' s,
        ⟪u z, graphUpwardUnitNormal φ z.snd⟫_ℝ * w z.snd ∂μHE[finrank ℝ E] =
      ∫ y in s,
        ((u (normalGraphEmbedding φ y)).fst -
          ⟪(u (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) * w y := by
  rw [integral_normalGraphEmbedding_image_eq_of_lipschitz hφ hs]
  refine setIntegral_congr_fun hs fun y _ ↦ ?_
  simp only [smul_eq_mul, normalGraphEmbedding_snd]
  rw [← mul_assoc, graphSurfaceFactor_mul_inner_graphUpwardUnitNormal]

/-- **Height-weighted graph vertical-flux identity** (case `w = φ`): on the graph surface
`normalGraphEmbedding φ '' s`, the factor `φ z.snd` equals `z.fst`. -/
theorem integral_normalGraphEmbedding_flux_mul_fst_eq_of_lipschitz {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {s : Set E} (hs : MeasurableSet s)
    (u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) :
    ∫ z in normalGraphEmbedding φ '' s,
        ⟪u z, graphUpwardUnitNormal φ z.snd⟫_ℝ * z.fst ∂μHE[finrank ℝ E] =
      ∫ y in s,
        ((u (normalGraphEmbedding φ y)).fst -
          ⟪(u (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) * φ y := by
  rw [← integral_normalGraphEmbedding_flux_eq_of_lipschitz hφ hs u φ]
  refine setIntegral_congr_fun
    ((isClosedEmbedding_normalGraphEmbedding hφ.continuous).measurableEmbedding.measurableSet_image
      |>.mpr hs) fun z hz ↦ ?_
  rcases hz with ⟨y, _, rfl⟩
  simp

/-- **Weighted squared normal-flux identity**: the surface integral of
`graphSurfaceFactor φ z.snd * ⟪u z, graphUpwardUnitNormal φ z.snd⟫_ℝ ^ 2` over
`normalGraphEmbedding φ '' s` equals
`∫ y in s, ((u (φ y, y)).fst - ⟪(u (φ y, y)).snd, ∇ φ y⟫)^2`. -/
theorem integral_normalGraphEmbedding_surfaceFactor_mul_flux_sq_eq {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {s : Set E} (hs : MeasurableSet s)
    (u : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)) :
    ∫ z in normalGraphEmbedding φ '' s,
        graphSurfaceFactor φ z.snd *
          ⟪u z, graphUpwardUnitNormal φ z.snd⟫_ℝ ^ 2 ∂μHE[finrank ℝ E] =
      ∫ y in s,
        ((u (normalGraphEmbedding φ y)).fst -
          ⟪(u (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) ^ 2 := by
  rw [integral_normalGraphEmbedding_image_eq_of_lipschitz hφ hs]
  refine setIntegral_congr_fun hs fun y _ ↦ ?_
  simp only [smul_eq_mul, normalGraphEmbedding_snd]
  have heq : graphSurfaceFactor φ y *
      (graphSurfaceFactor φ y *
        ⟪u (normalGraphEmbedding φ y), graphUpwardUnitNormal φ y⟫_ℝ ^ 2) =
      (graphSurfaceFactor φ y *
        ⟪u (normalGraphEmbedding φ y), graphUpwardUnitNormal φ y⟫_ℝ) ^ 2 := by
    ring
  rw [heq, graphSurfaceFactor_mul_inner_graphUpwardUnitNormal]

end LipschitzAreaFormula

/-! ### 3. Divergence Theorem on Lipschitz Epigraphs ($C^1$ Vector Fields) -/

section EpigraphDivergenceC1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma toLp_basis_inl_eq :
    ((OrthonormalBasis.singleton Unit ℝ).prod (stdOrthonormalBasis ℝ E)) (Sum.inl ()) =
      WithLp.toLp 2 (1, (0 : E)) := by
  apply (WithLp.ext_iff 2).2
  ext <;> simp [OrthonormalBasis.prod_apply]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma toLp_basis_inr_eq (i : Fin (finrank ℝ E)) :
    ((OrthonormalBasis.singleton Unit ℝ).prod (stdOrthonormalBasis ℝ E)) (Sum.inr i) =
      WithLp.toLp 2 (0, stdOrthonormalBasis ℝ E i) := by
  apply (WithLp.ext_iff 2).2
  ext <;> simp [OrthonormalBasis.prod_apply]

omit [MeasurableSpace E] [BorelSpace E] in
/-- Coordinate decomposition of `TauCeti.PDE.pointwiseDiv` on `WithLp 2 (ℝ × E)` at a
differentiability point of `F`. -/
theorem pointwiseDiv_withLp_eq {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    {x : WithLp 2 (ℝ × E)} (hF : DifferentiableAt ℝ F x) :
    pointwiseDiv F x =
      fderiv ℝ (fun z ↦ (F z).fst) x (WithLp.toLp 2 (1, (0 : E))) +
        pointwiseDiv (fun y ↦ (F (WithLp.toLp 2 (x.fst, y))).snd) x.snd := by
  rw [pointwiseDiv_apply, pointwiseDiv_apply]
  let b₀ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let b₁ := stdOrthonormalBasis ℝ E
  let be := b₀.prod b₁
  rw [LinearMap.trace_eq_sum_inner _ be, LinearMap.trace_eq_sum_inner _ b₁,
    Fintype.sum_sum_type, Fintype.sum_unique]
  congr 1
  · rw [toLp_basis_inl_eq, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
      inner_zero_left, add_zero, ContinuousLinearMap.coe_coe]
    have hfst : HasFDerivAt (fun z ↦ (F z).fst)
        ((WithLp.fstL 2 ℝ ℝ E).comp (fderiv ℝ F x)) x :=
      (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp x hF.hasFDerivAt
    rw [hfst.fderiv]
    simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [toLp_basis_inr_eq i, WithLp.prod_inner_apply]
    simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
      ContinuousLinearMap.coe_coe, mul_zero, zero_add]
    have hxt : WithLp.toLp 2 (x.fst, x.snd) = x := WithLp.toLp_ofLp 2 x
    have hsnd : DifferentiableAt ℝ (fun z ↦ (F z).snd) (WithLp.toLp 2 (x.fst, x.snd)) := by
      rw [hxt]
      exact (WithLp.sndL 2 ℝ ℝ E).differentiableAt.comp x hF
    rw [TauCeti.fderiv_comp_toLp_snd hsnd (b₁ i), hxt]
    have hfsnd : HasFDerivAt (fun z ↦ (F z).snd)
        ((WithLp.sndL 2 ℝ ℝ E).comp (fderiv ℝ F x)) x :=
      (WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp x hF.hasFDerivAt
    rw [hfsnd.fderiv]
    rfl

/-- **Half-space divergence theorem** for `TauCeti.PDE.pointwiseDiv` on `normalHalfSpace a`. -/
theorem setIntegral_normalHalfSpace_pointwiseDiv {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) (a : ℝ) :
    ∫ x in normalHalfSpace (E := E) a, pointwiseDiv F x =
      -∫ y : E, (F (WithLp.toLp 2 (a, y))).fst := by
  let b₀ : OrthonormalBasis Unit ℝ ℝ := OrthonormalBasis.singleton Unit ℝ
  let b₁ := stdOrthonormalBasis ℝ E
  let be := b₀.prod b₁
  have htr (x : WithLp 2 (ℝ × E)) : pointwiseDiv F x =
      fderiv ℝ (fun z ↦ (F z).fst) x (WithLp.toLp 2 (1, (0 : E))) +
        ∑ i : Fin (finrank ℝ E),
          fderiv ℝ (fun z ↦ ⟪b₁ i, (F z).snd⟫_ℝ) x (WithLp.toLp 2 (0, b₁ i)) := by
    rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ be, Fintype.sum_sum_type,
      Fintype.sum_unique]
    congr 1
    · rw [toLp_basis_inl_eq, WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
        inner_zero_left, add_zero, ContinuousLinearMap.coe_coe]
      have hfst : HasFDerivAt (fun z ↦ (F z).fst)
          ((WithLp.fstL 2 ℝ ℝ E).comp (fderiv ℝ F x)) x :=
        (WithLp.fstL 2 ℝ ℝ E).hasFDerivAt.comp x
          (hF.differentiable one_ne_zero x).hasFDerivAt
      rw [hfst.fderiv]
      simp
    · refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [toLp_basis_inr_eq i, WithLp.prod_inner_apply]
      simp only [WithLp.ofLp_fst, WithLp.ofLp_snd, RCLike.inner_apply, conj_trivial,
        ContinuousLinearMap.coe_coe, mul_zero, zero_add]
      have hinner : HasFDerivAt (fun z ↦ ⟪b₁ i, (F z).snd⟫_ℝ)
          ((innerSL ℝ (b₁ i)).comp ((WithLp.sndL 2 ℝ ℝ E).comp (fderiv ℝ F x))) x :=
        (innerSL ℝ (b₁ i)).hasFDerivAt.comp x
          ((WithLp.sndL 2 ℝ ℝ E).hasFDerivAt.comp x (hF.differentiable one_ne_zero x).hasFDerivAt)
      rw [hinner.fderiv]
      rfl
  have hf0 : ContDiff ℝ 1 (fun z ↦ (F z).fst) := (WithLp.fstL 2 ℝ ℝ E).contDiff.comp hF
  have hf0c : HasCompactSupport (fun z ↦ (F z).fst) :=
    hFc.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ w.fst) rfl
  have hfi (i : Fin (finrank ℝ E)) : ContDiff ℝ 1 (fun z ↦ ⟪b₁ i, (F z).snd⟫_ℝ) :=
    (innerSL ℝ (b₁ i)).contDiff.comp ((WithLp.sndL 2 ℝ ℝ E).contDiff.comp hF)
  have hfic (i : Fin (finrank ℝ E)) : HasCompactSupport (fun z ↦ ⟪b₁ i, (F z).snd⟫_ℝ) :=
    hFc.comp_left (g := fun w : WithLp 2 (ℝ × E) ↦ ⟪b₁ i, w.snd⟫_ℝ) (by simp)
  have hi0 : IntegrableOn (fun x ↦ fderiv ℝ (fun z ↦ (F z).fst) x (WithLp.toLp 2 (1, (0 : E))))
      (normalHalfSpace (E := E) a) :=
    ((hf0.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hf0c.fderiv_apply (𝕜 := ℝ) _) |>.integrableOn
  have hii (i : Fin (finrank ℝ E)) :
      IntegrableOn (fun x ↦ fderiv ℝ (fun z ↦ ⟪b₁ i, (F z).snd⟫_ℝ) x (WithLp.toLp 2 (0, b₁ i)))
        (normalHalfSpace (E := E) a) :=
    (((hfi i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hfic i).fderiv_apply (𝕜 := ℝ) _)
        |>.integrableOn
  have hvp := WithLp.volume_preserving_toLp ℝ E
  have hpre_nh : (WithLp.toLp 2) ⁻¹' (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))) =
      Ioi a ×ˢ univ := by
    ext p; simp [mem_normalHalfSpace]
  have hprod : (volume.restrict (Ioi a)).prod (volume : Measure E) =
      (volume : Measure (ℝ × E)).restrict (Ioi a ×ˢ univ) := by
    rw [← Measure.restrict_univ (μ := (volume : Measure E)), Measure.prod_restrict,
      Measure.volume_eq_prod]
  have hset_half (g : WithLp 2 (ℝ × E) → ℝ) (v : WithLp 2 (ℝ × E)) :
      ∫ x in normalHalfSpace (E := E) a, fderiv ℝ g x v =
        ∫ z, fderiv ℝ g (WithLp.toLp 2 z) v ∂((volume.restrict (Ioi a)).prod volume) := by
    rw [← hvp.setIntegral_preimage_emb (WithLp.homeomorphProd 2 ℝ E).symm.measurableEmbedding
      (fun x ↦ fderiv ℝ g x v) (normalHalfSpace (E := E) a : Set (WithLp 2 (ℝ × E))), hpre_nh,
      hprod]
  simp_rw [htr]
  rw [integral_add hi0 (integrable_finsetSum _ fun i _ ↦ hii i),
    integral_finsetSum _ fun i _ ↦ hii i,
    hset_half _ (WithLp.toLp 2 (1, (0 : E))),
    TauCeti.integral_prod_fderiv_normal hf0 hf0c a]
  have hzero (i : Fin (finrank ℝ E)) :
      ∫ x in normalHalfSpace (E := E) a,
        fderiv ℝ (fun z ↦ ⟪b₁ i, (F z).snd⟫_ℝ) x (WithLp.toLp 2 (0, b₁ i)) = 0 := by
    rw [hset_half _ (WithLp.toLp 2 (0, b₁ i))]
    exact TauCeti.integral_prod_fderiv_tangent (hfi i) (hfic i) a (b₁ i)
  simp [hzero]

omit [MeasurableSpace E] [BorelSpace E] in
private lemma linearMap_trace_rankOne_eq (u : E) (L : E →L[ℝ] ℝ) :
    LinearMap.trace ℝ E ((L.smulRight u : E →L[ℝ] E) : E →ₗ[ℝ] E) =
      ⟪u, (InnerProductSpace.toDual ℝ E).symm L⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ E
  rw [LinearMap.trace_eq_sum_inner _ b]
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
    inner_smul_right]
  have hsum : ∑ i : Fin (finrank ℝ E), L (b i) * ⟪b i, u⟫_ℝ =
      L (∑ i : Fin (finrank ℝ E), ⟪b i, u⟫_ℝ • b i) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, smul_eq_mul, mul_comm]
  rw [hsum, b.sum_repr' u, real_inner_comm]
  exact (InnerProductSpace.toDual_symm_apply).symm

/-- **Smooth epigraph divergence theorem**: if `φ : E → ℝ` is `C²` and `F` is `C¹` with compact
support on `WithLp 2 (ℝ × E)`, then
`∫_{φ x.snd < x.fst} pointwiseDiv F x = ∫_E (⟪F_snd(φ y, y), ∇ φ y⟫ - F_fst(φ y, y)) dy`. -/
theorem integral_pointwiseDiv_normalEpigraph_of_contDiff_two {φ : E → ℝ} (hφ : ContDiff ℝ 2 φ)
    {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)} (hF : ContDiff ℝ 1 F)
    (hFc : HasCompactSupport F) :
    ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv F x =
      ∫ y : E,
        ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ - (F (normalGraphEmbedding φ y)).fst := by
  let Φ := graphFlattening φ hφ.continuous
  let g_grad : E → E := fun y ↦ ∇ φ y
  have hg_grad : ContDiff ℝ 1 g_grad := by
    have heq : g_grad =
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap) ∘ fderiv ℝ φ := rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.contDiff.comp
      (hφ.fderiv_right (m := 1) (by norm_num))
  let Ftilde : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E) := fun z ↦
    WithLp.toLp 2 ((F (Φ.symm z)).fst - ⟪(F (Φ.symm z)).snd, g_grad z.snd⟫_ℝ, (F (Φ.symm z)).snd)
  have hΦsymm : ContDiff ℝ 1 Φ.symm := contDiff_graphFlattening_symm (hφ.of_le (by norm_num))
  have hFcomp : ContDiff ℝ 1 (fun z ↦ F (Φ.symm z)) := hF.comp hΦsymm
  have hFtilde : ContDiff ℝ 1 Ftilde :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.contDiff.comp
      ((((WithLp.fstL 2 ℝ ℝ E).contDiff.comp hFcomp).sub
        (((WithLp.sndL 2 ℝ ℝ E).contDiff.comp hFcomp).inner ℝ
          (hg_grad.comp (WithLp.sndL 2 ℝ ℝ E).contDiff))).prodMk
        ((WithLp.sndL 2 ℝ ℝ E).contDiff.comp hFcomp))
  have hFtilde_cpt : HasCompactSupport Ftilde := by
    refine HasCompactSupport.of_support_subset_isCompact
      (hFc.comp_homeomorph Φ.symm).isCompact fun z hz ↦ ?_
    refine subset_tsupport (F ∘ Φ.symm) fun h0 ↦ hz ?_
    dsimp only [Function.comp_def] at h0
    simp [Ftilde, h0]
  have hdiv_eq (z : WithLp 2 (ℝ × E)) : pointwiseDiv Ftilde z = pointwiseDiv F (Φ.symm z) := by
    have hFdz := hFtilde.differentiable one_ne_zero z
    have hFd := hF.differentiable one_ne_zero (Φ.symm z)
    rw [pointwiseDiv_withLp_eq hFdz, pointwiseDiv_withLp_eq hFd]
    have h1 : fderiv ℝ (fun w ↦ (Ftilde w).fst) z (WithLp.toLp 2 (1, (0 : E))) =
        fderiv ℝ (fun w ↦ (F w).fst) (Φ.symm z) (WithLp.toLp 2 (1, (0 : E))) -
          ⟪fderiv ℝ (fun w ↦ (F w).snd) (Φ.symm z) (WithLp.toLp 2 (1, (0 : E))),
            g_grad z.snd⟫_ℝ := by
      have hline : (fun s : ℝ ↦ (Ftilde (WithLp.toLp 2 (s, z.snd))).fst) =
          fun s : ℝ ↦ (F (WithLp.toLp 2 (s + φ z.snd, z.snd))).fst -
            ⟪(F (WithLp.toLp 2 (s + φ z.snd, z.snd))).snd, g_grad z.snd⟫_ℝ := by
        funext s; simp [Ftilde, Φ]
      have hz_eq : WithLp.toLp 2 (z.fst, z.snd) = z := WithLp.toLp_ofLp 2 z
      have hd1 : HasDerivAt (fun s : ℝ ↦ (Ftilde (WithLp.toLp 2 (s, z.snd))).fst)
          (fderiv ℝ (fun w ↦ (Ftilde w).fst) z (WithLp.toLp 2 (1, (0 : E)))) z.fst := by
        have hft : DifferentiableAt ℝ (fun w ↦ (Ftilde w).fst) (WithLp.toLp 2 (z.fst, z.snd)) := by
          rw [hz_eq]
          exact (WithLp.fstL 2 ℝ ℝ E).differentiableAt.comp z hFdz
        have hd1' := TauCeti.hasDerivAt_comp_toLp_fst hft
        rwa [hz_eq] at hd1'
      have hshift : HasDerivAt (fun s : ℝ ↦ s + φ z.snd) 1 z.fst :=
        (hasDerivAt_id z.fst).add_const (φ z.snd)
      have hΦ_eq : WithLp.toLp 2 (z.fst + φ z.snd, z.snd) = Φ.symm z := by
        apply (WithLp.ext_iff 2).2; ext <;> simp [Φ]
      have hF_fst_d : HasDerivAt
          (fun s : ℝ ↦ (F (WithLp.toLp 2 (s + φ z.snd, z.snd))).fst)
          (fderiv ℝ (fun w ↦ (F w).fst) (Φ.symm z) (WithLp.toLp 2 (1, (0 : E)))) z.fst := by
        have hd0 : DifferentiableAt ℝ (fun w ↦ (F w).fst)
            (WithLp.toLp 2 (z.fst + φ z.snd, z.snd)) := by
          rw [hΦ_eq]
          exact (WithLp.fstL 2 ℝ ℝ E).differentiableAt.comp (Φ.symm z) hFd
        simpa only [Function.comp_def, mul_one, hΦ_eq] using
          (TauCeti.hasDerivAt_comp_toLp_fst hd0).comp z.fst hshift
      have hF_snd_d : HasDerivAt
          (fun s : ℝ ↦ (F (WithLp.toLp 2 (s + φ z.snd, z.snd))).snd)
          (fderiv ℝ (fun w ↦ (F w).snd) (Φ.symm z) (WithLp.toLp 2 (1, (0 : E)))) z.fst := by
        have hd0 : DifferentiableAt ℝ (fun w ↦ (F w).snd)
            (WithLp.toLp 2 (z.fst + φ z.snd, z.snd)) := by
          rw [hΦ_eq]
          exact (WithLp.sndL 2 ℝ ℝ E).differentiableAt.comp (Φ.symm z) hFd
        simpa only [Function.comp_def, one_smul, hΦ_eq] using
          (TauCeti.hasDerivAt_comp_toLp_fst hd0).scomp z.fst hshift
      have hd2 := hF_fst_d.sub (hF_snd_d.inner ℝ (hasDerivAt_const z.fst (g_grad z.snd)))
      simp only [inner_zero_right, zero_add] at hd2
      rw [hline] at hd1
      exact hd1.unique hd2
    have h2 : pointwiseDiv (fun y ↦ (Ftilde (WithLp.toLp 2 (z.fst, y))).snd) z.snd =
        pointwiseDiv (fun y ↦ (F (WithLp.toLp 2 ((Φ.symm z).fst, y))).snd) (Φ.symm z).snd +
          ⟪fderiv ℝ (fun w ↦ (F w).snd) (Φ.symm z) (WithLp.toLp 2 (1, (0 : E))),
            g_grad z.snd⟫_ℝ := by
      have hfun : (fun y : E ↦ (Ftilde (WithLp.toLp 2 (z.fst, y))).snd) =
          fun y : E ↦ (F (WithLp.toLp 2 (z.fst + φ y, y))).snd := by
        funext y; simp [Ftilde, Φ]
      rw [pointwiseDiv_apply, pointwiseDiv_apply, hfun]
      have hφd : DifferentiableAt ℝ φ z.snd := hφ.differentiable (by norm_num) z.snd
      let prodL : (ℝ × E) →L[ℝ] WithLp 2 (ℝ × E) :=
        (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.toContinuousLinearMap
      let inlL : ℝ →L[ℝ] WithLp 2 (ℝ × E) := prodL.comp (ContinuousLinearMap.inl ℝ ℝ E)
      let inrL : E →L[ℝ] WithLp 2 (ℝ × E) := prodL.comp (ContinuousLinearMap.inr ℝ ℝ E)
      have hpath_eq : (fun y : E ↦ WithLp.toLp 2 (z.fst + φ y, y)) =
          fun y : E ↦ inlL (z.fst + φ y) + inrL y := by
        funext y
        apply (WithLp.ext_iff 2).2
        ext <;> simp [inlL, inrL, prodL]
      have hpath : HasFDerivAt (fun y : E ↦ WithLp.toLp 2 (z.fst + φ y, y))
          (inlL.comp (fderiv ℝ φ z.snd) + inrL) z.snd := by
        rw [hpath_eq]
        have h1 : HasFDerivAt (fun y : E ↦ inlL (z.fst + φ y))
            (inlL.comp (fderiv ℝ φ z.snd)) z.snd := by
          simpa only [Function.comp_def, Pi.add_apply, zero_add] using
            inlL.hasFDerivAt.comp z.snd ((hasFDerivAt_const z.fst z.snd).add hφd.hasFDerivAt)
        exact h1.add inrL.hasFDerivAt
      have hFsnd_d : DifferentiableAt ℝ (fun w ↦ (F w).snd) (Φ.symm z) :=
        (WithLp.sndL 2 ℝ ℝ E).differentiableAt.comp _ hFd
      have hΦ_eq : WithLp.toLp 2 (z.fst + φ z.snd, z.snd) = Φ.symm z := by
        apply (WithLp.ext_iff 2).2; ext <;> simp [Φ]
      have hcomp : HasFDerivAt (fun y : E ↦ (F (WithLp.toLp 2 (z.fst + φ y, y))).snd)
          ((fderiv ℝ (fun w ↦ (F w).snd) (Φ.symm z)).comp
            (inlL.comp (fderiv ℝ φ z.snd) + inrL)) z.snd := by
        have hbase : HasFDerivAt (fun w ↦ (F w).snd) (fderiv ℝ (fun w ↦ (F w).snd) (Φ.symm z))
            (WithLp.toLp 2 (z.fst + φ z.snd, z.snd)) := by
          simpa only [hΦ_eq] using hFsnd_d.hasFDerivAt
        exact hbase.comp z.snd hpath
      have hsplit_map : ((fderiv ℝ (fun w ↦ (F w).snd) (Φ.symm z)).comp
          (inlL.comp (fderiv ℝ φ z.snd) + inrL)) =
          ((fderiv ℝ φ z.snd).smulRight
            (fderiv ℝ (fun w ↦ (F w).snd) (Φ.symm z) (WithLp.toLp 2 (1, (0 : E)))) +
            (fderiv ℝ (fun y ↦ (F (WithLp.toLp 2 ((Φ.symm z).fst, y))).snd) (Φ.symm z).snd)) := by
        ext v
        simp only [ContinuousLinearMap.comp_apply, add_apply, ContinuousLinearMap.smulRight_apply,
          map_add]
        let w0 := Φ.symm z
        have hw0 : WithLp.toLp 2 (w0.fst, w0.snd) = w0 := WithLp.toLp_ofLp 2 w0
        have hsnd_at : DifferentiableAt ℝ (fun w ↦ (F w).snd) (WithLp.toLp 2 (w0.fst, w0.snd)) := by
          rwa [hw0]
        have hinl_s (s : ℝ) : inlL s = s • WithLp.toLp 2 (1, (0 : E)) := by
          apply (WithLp.ext_iff 2).2; ext <;> simp [inlL, prodL]
        have hinr_v : inrL v = WithLp.toLp 2 (0, v) := by
          apply (WithLp.ext_iff 2).2; ext <;> simp [inrL, prodL]
        rw [TauCeti.fderiv_comp_toLp_snd hsnd_at v, hw0, hinl_s, hinr_v, map_smul, add_comm]
      rw [hcomp.fderiv, hsplit_map, ContinuousLinearMap.toLinearMap_add, LinearMap.map_add,
        linearMap_trace_rankOne_eq, add_comm]
      rfl
    rw [h1, h2]
    ring
  have hcov : ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv F x =
      ∫ z in normalHalfSpace (E := E) 0, pointwiseDiv F (Φ.symm z) := by
    have hpre : Φ.symm ⁻¹' {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst} =
        normalHalfSpace (E := E) 0 := by
      ext z; simp [Φ]
    have hmp := measurePreserving_graphFlattening_symm φ hφ.continuous
    rw [← hmp.setIntegral_preimage_emb Φ.symm.measurableEmbedding (pointwiseDiv F)
      {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, hpre]
  rw [hcov]
  have hcongr : ∫ z in normalHalfSpace (E := E) 0, pointwiseDiv F (Φ.symm z) =
      ∫ z in normalHalfSpace (E := E) 0, pointwiseDiv Ftilde z :=
    setIntegral_congr_fun (normalHalfSpace (E := E) 0).isOpen.measurableSet fun z _ ↦
      (hdiv_eq z).symm
  rw [hcongr, setIntegral_normalHalfSpace_pointwiseDiv hFtilde hFtilde_cpt 0, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  have hsymm : Φ.symm (WithLp.toLp 2 (0, y)) = normalGraphEmbedding φ y := by
    apply (WithLp.ext_iff 2).2; ext <;> simp [Φ]
  simp [Ftilde, hsymm, g_grad]

private lemma norm_fderiv_normed_convolution_le {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) (ρ : ContDiffBump (0 : E)) (y : E) :
    ‖∇ (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ) y‖ ≤ K := by
  rw [norm_gradient_eq_norm_fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ K.coe_nonneg fun v ↦ ?_
  exact hφ.norm_fderiv_normed_convolution_apply_le ρ y v

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma hasCompactSupport_fst_pair_norm_le {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hFc : HasCompactSupport F) :
    ∃ R : ℝ, 0 < R ∧ ∀ (t : ℝ) (y : E), R ≤ ‖y‖ → F (WithLp.toLp 2 (t, y)) = 0 := by
  obtain ⟨R, hR, hbd⟩ := hFc.isBounded.exists_pos_norm_lt
  refine ⟨R, hR, fun t y hy ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ?_⟩
  have hlt := hbd _ hm
  have hle : ‖y‖ ≤ ‖WithLp.toLp 2 (t, y)‖ := WithLp.norm_snd_le ℝ (WithLp.toLp 2 (t, y))
  linarith

private lemma integrable_of_continuous_of_vanish_outside_ball {G : Type*} [NormedAddCommGroup G]
    {g : E → G} (hg : Continuous g) {R : ℝ}
    (hvan : ∀ y : E, R ≤ ‖y‖ → g y = 0) : Integrable g volume := by
  refine hg.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E) R) fun y hy ↦ ?_)
  by_contra hnot
  have hge : R ≤ ‖y‖ := by
    have : R < dist y 0 := not_le.mp (by simpa [mem_closedBall] using hnot)
    simpa [dist_zero_right] using this.le
  exact hy (hvan y hge)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private lemma continuous_normalGraphEmbedding {φ : E → ℝ} (hφ : Continuous φ) :
    Continuous (normalGraphEmbedding φ) := by
  have heq : normalGraphEmbedding φ =
      fun y ↦ (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm (φ y, y) := by
    funext y
    exact normalGraphEmbedding_eq y
  rw [heq]
  exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ E).symm.continuous.comp (hφ.prodMk continuous_id)

/-- **Lipschitz epigraph divergence theorem ($C^1$ vector field)**: for any `K`-Lipschitz
`φ : E → ℝ` and any `F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)` with `ContDiff ℝ 1 F` and
`HasCompactSupport F`,
`∫_{φ x.snd < x.fst} pointwiseDiv F x = ∫_E (⟪F_snd(φ y, y), ∇ φ y⟫ - F_fst(φ y, y)) dy`. -/
theorem integral_pointwiseDiv_normalEpigraph_of_contDiff {K : ℝ≥0} {φ : E → ℝ}
    (hφ : LipschitzWith K φ) {F : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)}
    (hF : ContDiff ℝ 1 F) (hFc : HasCompactSupport F) :
    ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv F x =
      ∫ y : E,
        ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ - (F (normalGraphEmbedding φ y)).fst := by
  let ρ : ℕ → ContDiffBump (0 : E) := ContDiffBump.shrinking (one_pos : (0 : ℝ) < 1)
  have hρ_tend : Tendsto (fun k ↦ (ρ k).rOut) atTop (𝓝 0) :=
    ContDiffBump.tendsto_rOut_shrinking one_pos
  have hρ_ratio : ∀ᶠ k in atTop, (ρ k).rOut ≤ 2 * (ρ k).rIn :=
    Eventually.of_forall fun k ↦ (ContDiffBump.rOut_shrinking_eq_two_mul_rIn one_pos k).le
  let φk : ℕ → E → ℝ := fun k ↦ (ρ k).normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] φ
  have hφk_smooth (k : ℕ) : ContDiff ℝ 2 (φk k) :=
    ((ρ k).hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ρ k).contDiff_normed hφ.continuous.locallyIntegrable).of_le
        (by norm_num : (2 : ℕ∞ω) ≤ (∞ : ℕ∞ω))
  have hφk_unif : TendstoUniformly φk φ atTop :=
    ContDiffBump.tendstoUniformly_normed_convolution (μ := volume) hρ_tend hφ.uniformContinuous
  have hdiv_cont : Continuous (pointwiseDiv F) := by
    let be := (OrthonormalBasis.singleton Unit ℝ).prod (stdOrthonormalBasis ℝ E)
    have htr : pointwiseDiv F = fun x ↦ ∑ i, ⟪be i, fderiv ℝ F x (be i)⟫_ℝ := funext fun x ↦ by
      rw [pointwiseDiv_apply, LinearMap.trace_eq_sum_inner _ be]
      rfl
    rw [htr]
    exact continuous_finsetSum _ fun i _ ↦ continuous_const.inner
      ((hF.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hdiv_cpt : HasCompactSupport (pointwiseDiv F) :=
    HasCompactSupport.of_support_subset_isCompact hFc.isCompact fun x hx ↦ by
      by_contra hnot
      have h0 : fderiv ℝ F x = 0 := fderiv_of_notMem_tsupport ℝ hnot
      simp [pointwiseDiv_apply, h0] at hx
  have hdiv_int : Integrable (pointwiseDiv F) volume :=
    hdiv_cont.integrable_of_hasCompactSupport hdiv_cpt
  have hgraph_null : volume {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} = 0 := by
    let Φ := graphFlattening φ hφ.continuous
    have hpre : Φ ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst = 0} =
        {x : WithLp 2 (ℝ × E) | x.fst = φ x.snd} := by
      ext x; simp [Φ, sub_eq_zero]
    rw [← hpre, (measurePreserving_graphFlattening φ hφ.continuous).measure_preimage
      (s := {x : WithLp 2 (ℝ × E) | x.fst = 0})
      ((isClosed_eq (WithLp.prod_continuous_ofLp 2 ℝ E).fst continuous_const).measurableSet
        |>.nullMeasurableSet)]
    have hpre2 : (WithLp.toLp 2) ⁻¹' {x : WithLp 2 (ℝ × E) | x.fst = 0} =
        ({0} : Set ℝ) ×ˢ (univ : Set E) := by
      ext p; simp
    rw [← (WithLp.volume_preserving_toLp ℝ E).measure_preimage
      (s := {x : WithLp 2 (ℝ × E) | x.fst = 0})
      ((isClosed_eq (WithLp.prod_continuous_ofLp 2 ℝ E).fst continuous_const).measurableSet
        |>.nullMeasurableSet), hpre2]
    simp [Measure.volume_eq_prod, Measure.prod_prod]
  have hlhs_tend : Tendsto
      (fun k ↦ ∫ x in {x : WithLp 2 (ℝ × E) | φk k x.snd < x.fst}, pointwiseDiv F x)
      atTop (𝓝 (∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv F x)) := by
    have hrew (k : ℕ) :
        ∫ x in {x : WithLp 2 (ℝ × E) | φk k x.snd < x.fst}, pointwiseDiv F x =
          ∫ x, ({x : WithLp 2 (ℝ × E) | φk k x.snd < x.fst}).indicator (pointwiseDiv F) x :=
      (integral_indicator (isOpen_lt ((hφk_smooth k).continuous.comp
        (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
          (WithLp.prod_continuous_ofLp 2 ℝ E).fst).measurableSet).symm
    have hlhs_eq :
        ∫ x in {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}, pointwiseDiv F x =
          ∫ x, ({x : WithLp 2 (ℝ × E) | φ x.snd < x.fst}).indicator (pointwiseDiv F) x :=
      (integral_indicator (isOpen_lt (hφ.continuous.comp
        (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
          (WithLp.prod_continuous_ofLp 2 ℝ E).fst).measurableSet).symm
    simp_rw [hrew]
    rw [hlhs_eq]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖pointwiseDiv F x‖)
      (fun k ↦ (hdiv_cont.aestronglyMeasurable).indicator (isOpen_lt ((hφk_smooth k).continuous.comp
        (WithLp.prod_continuous_ofLp 2 ℝ E).snd)
          (WithLp.prod_continuous_ofLp 2 ℝ E).fst).measurableSet)
      hdiv_int.norm (fun k ↦ Eventually.of_forall fun x ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hgraph_null] with x hx
    rcases lt_or_gt_of_ne (Ne.symm hx) with hlt | hgt
    · have hev : ∀ᶠ k in atTop, φk k x.snd < x.fst :=
        (hφk_unif.tendsto_at x.snd).eventually (Iio_mem_nhds hlt)
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      dsimp only
      rw [indicator_of_mem (show x ∈ {x : WithLp 2 (ℝ × E) | φk k x.snd < x.fst} from hk),
        indicator_of_mem (show x ∈ {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst} from hlt)]
    · have hev : ∀ᶠ k in atTop, ¬ (φk k x.snd < x.fst) :=
        ((hφk_unif.tendsto_at x.snd).eventually (Ioi_mem_nhds hgt)).mono fun k hk ↦ not_lt_of_gt hk
      refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
      dsimp only
      rw [indicator_of_notMem (show x ∉ {x : WithLp 2 (ℝ × E) | φk k x.snd < x.fst} from hk),
        indicator_of_notMem (show x ∉ {x : WithLp 2 (ℝ × E) | φ x.snd < x.fst} from
          not_lt_of_gt hgt)]
  obtain ⟨R, _, hbd⟩ := hasCompactSupport_fst_pair_norm_le hFc
  obtain ⟨M_F, hMF⟩ := hF.continuous.bounded_above_of_compact_support hFc
  obtain ⟨L_F, hLF⟩ := hF.lipschitzWith_of_hasCompactSupport hFc one_ne_zero
  have hfst_tend : Tendsto (fun k ↦ ∫ y : E, (F (normalGraphEmbedding (φk k) y)).fst)
      atTop (𝓝 (∫ y : E, (F (normalGraphEmbedding φ y)).fst)) := by
    refine tendsto_integral_of_dominated_convergence
      ((closedBall (0 : E) R).indicator (fun _ ↦ M_F))
      (fun k ↦ ((WithLp.fstL 2 ℝ ℝ E).continuous.comp
        (hF.continuous.comp (continuous_normalGraphEmbedding
          (hφk_smooth k).continuous))).aestronglyMeasurable)
      (integrableOn_const (C := M_F) measure_closedBall_lt_top.ne
        |>.integrable_indicator measurableSet_closedBall)
      (fun k ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · by_cases hy : y ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hy]
        exact (WithLp.norm_fst_le ℝ _).trans (hMF (normalGraphEmbedding (φk k) y))
      · rw [indicator_of_notMem hy]
        have hlt : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
        rw [normalGraphEmbedding_eq, hbd (φk k y) y hlt.le]
        simp
    · have hcont : Continuous (fun t : ℝ ↦ WithLp.toLp 2 (t, y)) := by fun_prop
      simp_rw [normalGraphEmbedding_eq]
      exact ((WithLp.fstL 2 ℝ ℝ E).continuous.comp hF.continuous).continuousAt.tendsto.comp
        (hcont.continuousAt.tendsto.comp (hφk_unif.tendsto_at y))
  have hsnd_diff_tend : Tendsto
      (fun k ↦ ∫ y : E, ⟪(F (normalGraphEmbedding (φk k) y)).snd -
        (F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ)
      atTop (𝓝 0) := by
    rw [← integral_zero (μ := (volume : Measure E)) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence
      ((closedBall (0 : E) R).indicator (fun _ ↦ 2 * M_F * K))
      (fun k ↦ ?_)
      (integrableOn_const (C := 2 * M_F * K) measure_closedBall_lt_top.ne
        |>.integrable_indicator measurableSet_closedBall)
      (fun k ↦ Eventually.of_forall fun y ↦ ?_)
      (Eventually.of_forall fun y ↦ ?_)
    · have hc1 : Continuous (fun y : E ↦
          (F (normalGraphEmbedding (φk k) y)).snd - (F (normalGraphEmbedding φ y)).snd) :=
        ((WithLp.sndL 2 ℝ ℝ E).continuous.comp
          (hF.continuous.comp (continuous_normalGraphEmbedding (hφk_smooth k).continuous))).sub
          ((WithLp.sndL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp (continuous_normalGraphEmbedding hφ.continuous)))
      have hc2 : Continuous (fun y : E ↦ ∇ (φk k) y) :=
        (InnerProductSpace.toDual ℝ E).symm.continuous.comp
          ((hφk_smooth k).continuous_fderiv (by norm_num))
      exact (continuous_inner.comp (hc1.prodMk hc2)).aestronglyMeasurable
    · by_cases hy : y ∈ closedBall (0 : E) R
      · rw [indicator_of_mem hy, Real.norm_eq_abs]
        refine (abs_real_inner_le_norm _ _).trans ?_
        have hnorm1 : ‖(F (normalGraphEmbedding (φk k) y)).snd -
            (F (normalGraphEmbedding φ y)).snd‖ ≤ 2 * M_F := by
          refine (norm_sub_le _ _).trans ?_
          have a1 := (WithLp.norm_snd_le ℝ (F (normalGraphEmbedding (φk k) y))).trans (hMF _)
          have a2 := (WithLp.norm_snd_le ℝ (F (normalGraphEmbedding φ y))).trans (hMF _)
          linarith
        exact mul_le_mul hnorm1 (norm_fderiv_normed_convolution_le hφ (ρ k) y) (norm_nonneg _)
          (by have := (norm_nonneg (F 0)).trans (hMF 0); positivity)
      · rw [indicator_of_notMem hy]
        have hlt : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
        rw [normalGraphEmbedding_eq, normalGraphEmbedding_eq, hbd (φk k y) y hlt.le,
          hbd (φ y) y hlt.le]
        simp
    · have hnorm_zero : Tendsto (fun k ↦ ‖⟪(F (normalGraphEmbedding (φk k) y)).snd -
          (F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ‖) atTop (𝓝 0) := by
        have hbound (k : ℕ) :
            ‖⟪(F (normalGraphEmbedding (φk k) y)).snd -
              (F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ‖ ≤
              (L_F * ‖φk k y - φ y‖) * K := by
          rw [Real.norm_eq_abs]
          refine (abs_real_inner_le_norm _ _).trans ?_
          refine mul_le_mul ?_ (norm_fderiv_normed_convolution_le hφ (ρ k) y) (norm_nonneg _)
            (by positivity)
          have hsub_snd : (F (normalGraphEmbedding (φk k) y)).snd -
              (F (normalGraphEmbedding φ y)).snd =
              (F (normalGraphEmbedding (φk k) y) - F (normalGraphEmbedding φ y)).snd := rfl
          rw [hsub_snd]
          refine (WithLp.norm_snd_le ℝ _).trans ?_
          rw [← dist_eq_norm]
          refine (hLF.dist_le_mul _ _).trans ?_
          have hdist : dist (normalGraphEmbedding (φk k) y) (normalGraphEmbedding φ y) =
              ‖φk k y - φ y‖ := by
            rw [dist_eq_norm]
            have hsub : normalGraphEmbedding (φk k) y - normalGraphEmbedding φ y =
                WithLp.toLp 2 (φk k y - φ y, (0 : E)) := by
              rw [normalGraphEmbedding_eq, normalGraphEmbedding_eq]
              apply (WithLp.ext_iff 2).2; ext <;> simp
            rw [hsub, WithLp.norm_toLp_fst]
          rw [hdist]
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
          (fun _ ↦ norm_nonneg _) hbound
        have hdiff : Tendsto (fun k ↦ ‖φk k y - φ y‖) atTop (𝓝 0) := by
          simpa [dist_eq_norm] using (tendsto_iff_norm_sub_tendsto_zero.mp (hφk_unif.tendsto_at y))
        simpa using (hdiff.const_mul (L_F : ℝ)).mul_const (K : ℝ)
      exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm_zero
  let b₁ := stdOrthonormalBasis ℝ E
  have hw_int (i : Fin (finrank ℝ E)) :
      Integrable (fun y : E ↦ ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ) := by
    have hc : Continuous (fun y : E ↦ ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ) :=
      continuous_inner.comp (((WithLp.sndL 2 ℝ ℝ E).continuous.comp
        (hF.continuous.comp (continuous_normalGraphEmbedding hφ.continuous))).prodMk
        continuous_const)
    exact integrable_of_continuous_of_vanish_outside_ball hc fun y hy ↦ by
      rw [normalGraphEmbedding_eq, hbd (φ y) y hy]; simp
  have hsnd_base_tend : Tendsto
      (fun k ↦ ∫ y : E, ⟪(F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ)
      atTop (𝓝 (∫ y : E, ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ)) := by
    have hsplit (k : ℕ) (y : E) :
        ⟪(F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ =
          ∑ i : Fin (finrank ℝ E),
            fderiv ℝ (φk k) y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ := by
      rw [← b₁.sum_repr' (∇ (φk k) y), inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm (∇ (φk k) y) (b₁ i), inner_gradient_left]
    have hsplit_lim :
        (fun y : E ↦ ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) =ᵐ[volume]
          fun y : E ↦ ∑ i : Fin (finrank ℝ E),
            lineDeriv ℝ φ y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ := by
      filter_upwards [hφ.ae_differentiableAt (μ := volume)] with y hy
      rw [← b₁.sum_repr' (∇ φ y), inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [real_inner_smul_right, real_inner_comm (∇ φ y) (b₁ i), inner_gradient_left,
        (hy.hasFDerivAt.hasLineDerivAt (b₁ i)).lineDeriv]
    simp_rw [hsplit]
    rw [integral_congr_ae hsplit_lim]
    have hint_k (k : ℕ) (i : Fin (finrank ℝ E)) :
        Integrable (fun y : E ↦
          fderiv ℝ (φk k) y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ) := by
      have hc : Continuous (fun y : E ↦
          fderiv ℝ (φk k) y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ) :=
        (((hφk_smooth k).continuous_fderiv (by norm_num)).clm_apply continuous_const).mul
          (continuous_inner.comp (((WithLp.sndL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp (continuous_normalGraphEmbedding hφ.continuous))).prodMk
            continuous_const))
      exact integrable_of_continuous_of_vanish_outside_ball hc fun y hy ↦ by
        rw [normalGraphEmbedding_eq, hbd (φ y) y hy]; simp
    have hint_lim (i : Fin (finrank ℝ E)) :
        Integrable (fun y : E ↦
          lineDeriv ℝ φ y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ) := by
      refine Integrable.mono' ((hw_int i).norm.const_mul K) ?_ ?_
      · exact (aestronglyMeasurable_lineDeriv hφ.continuous volume).mul
          (hw_int i).aestronglyMeasurable
      · filter_upwards [hφ.ae_differentiableAt (μ := volume)] with y hy
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        rw [(hy.hasFDerivAt.hasLineDerivAt (b₁ i)).lineDeriv]
        calc ‖fderiv ℝ φ y (b₁ i)‖
            ≤ ‖fderiv ℝ φ y‖ * ‖b₁ i‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ K * 1 := mul_le_mul (norm_fderiv_le_of_lipschitz ℝ hφ) (b₁.orthonormal.1 i).le
              (norm_nonneg _) K.coe_nonneg
          _ = K := mul_one _
    have hsum_k (k : ℕ) :
        ∫ y : E, ∑ i : Fin (finrank ℝ E),
          fderiv ℝ (φk k) y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ =
          ∑ i : Fin (finrank ℝ E), ∫ y : E,
            fderiv ℝ (φk k) y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ :=
      integral_finsetSum _ fun i _ ↦ hint_k k i
    have hsum_lim :
        ∫ y : E, ∑ i : Fin (finrank ℝ E),
          lineDeriv ℝ φ y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ =
          ∑ i : Fin (finrank ℝ E), ∫ y : E,
            lineDeriv ℝ φ y (b₁ i) * ⟪(F (normalGraphEmbedding φ y)).snd, b₁ i⟫_ℝ :=
      integral_finsetSum _ fun i _ ↦ hint_lim i
    simp_rw [hsum_k]
    rw [hsum_lim]
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    simpa only [smul_eq_mul] using
      hφ.tendsto_integral_fderiv_normed_convolution_apply_smul hρ_tend hρ_ratio (b₁ i) (hw_int i)
  have hrhs_tend : Tendsto
      (fun k ↦ ∫ y : E, ⟪(F (normalGraphEmbedding (φk k) y)).snd, ∇ (φk k) y⟫_ℝ -
        (F (normalGraphEmbedding (φk k) y)).fst)
      atTop (𝓝 (∫ y : E, ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ -
        (F (normalGraphEmbedding φ y)).fst)) := by
    have hrhs_k (k : ℕ) :
        (∫ y : E, ⟪(F (normalGraphEmbedding (φk k) y)).snd, ∇ (φk k) y⟫_ℝ -
          (F (normalGraphEmbedding (φk k) y)).fst) =
          (∫ y : E, ⟪(F (normalGraphEmbedding (φk k) y)).snd -
            (F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ) +
            (∫ y : E, ⟪(F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ) -
            (∫ y : E, (F (normalGraphEmbedding (φk k) y)).fst) := by
      have hi1 : Integrable (fun y : E ↦
          ⟪(F (normalGraphEmbedding (φk k) y)).snd - (F (normalGraphEmbedding φ y)).snd,
            ∇ (φk k) y⟫_ℝ) := by
        have hc : Continuous (fun y : E ↦
            ⟪(F (normalGraphEmbedding (φk k) y)).snd - (F (normalGraphEmbedding φ y)).snd,
              ∇ (φk k) y⟫_ℝ) :=
          continuous_inner.comp ((((WithLp.sndL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp (continuous_normalGraphEmbedding (hφk_smooth k).continuous))).sub
            ((WithLp.sndL 2 ℝ ℝ E).continuous.comp
              (hF.continuous.comp (continuous_normalGraphEmbedding hφ.continuous)))).prodMk
            ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
              ((hφk_smooth k).continuous_fderiv (by norm_num))))
        exact integrable_of_continuous_of_vanish_outside_ball hc fun y hy ↦ by
          rw [normalGraphEmbedding_eq, normalGraphEmbedding_eq, hbd (φk k y) y hy, hbd (φ y) y hy]
          simp
      have hi2 : Integrable (fun y : E ↦
          ⟪(F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ) := by
        have hc : Continuous (fun y : E ↦
            ⟪(F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ) :=
          continuous_inner.comp (((WithLp.sndL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp (continuous_normalGraphEmbedding hφ.continuous))).prodMk
            ((InnerProductSpace.toDual ℝ E).symm.continuous.comp
              ((hφk_smooth k).continuous_fderiv (by norm_num))))
        exact integrable_of_continuous_of_vanish_outside_ball hc fun y hy ↦ by
          rw [normalGraphEmbedding_eq, hbd (φ y) y hy]; simp
      have hi3 : Integrable (fun y : E ↦ (F (normalGraphEmbedding (φk k) y)).fst) := by
        have hc : Continuous (fun y : E ↦ (F (normalGraphEmbedding (φk k) y)).fst) :=
          (WithLp.fstL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp (continuous_normalGraphEmbedding (hφk_smooth k).continuous))
        exact integrable_of_continuous_of_vanish_outside_ball hc fun y hy ↦ by
          rw [normalGraphEmbedding_eq, hbd (φk k y) y hy]; simp
      have hi12 : Integrable (fun y : E ↦
          ⟪(F (normalGraphEmbedding (φk k) y)).snd - (F (normalGraphEmbedding φ y)).snd,
            ∇ (φk k) y⟫_ℝ + ⟪(F (normalGraphEmbedding φ y)).snd, ∇ (φk k) y⟫_ℝ) := hi1.add hi2
      rw [← integral_add hi1 hi2, ← integral_sub hi12 hi3]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      rw [inner_sub_left]
      ring
    have hrhs_lim :
        (∫ y : E, ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ -
          (F (normalGraphEmbedding φ y)).fst) =
          0 + (∫ y : E, ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) -
            (∫ y : E, (F (normalGraphEmbedding φ y)).fst) := by
      have hi2 : Integrable (fun y : E ↦ ⟪(F (normalGraphEmbedding φ y)).snd, ∇ φ y⟫_ℝ) := by
        have hdom : Integrable ((closedBall (0 : E) R).indicator (fun _ ↦ M_F * K)) :=
          (integrableOn_const (C := M_F * K) measure_closedBall_lt_top.ne).integrable_indicator
            measurableSet_closedBall
        refine Integrable.mono' hdom ?_ ?_
        · exact continuous_inner.comp_aestronglyMeasurable
            (((WithLp.sndL 2 ℝ ℝ E).continuous.comp
              (hF.continuous.comp (continuous_normalGraphEmbedding
                hφ.continuous))).aestronglyMeasurable.prodMk
              (aestronglyMeasurable_gradient_of_lipschitzWith hφ))
        · refine Eventually.of_forall fun y ↦ ?_
          by_cases hy : y ∈ closedBall (0 : E) R
          · rw [indicator_of_mem hy, Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans <| mul_le_mul
              ((WithLp.norm_snd_le ℝ _).trans (hMF _))
              (norm_gradient_le_of_lipschitzWith hφ y) (norm_nonneg _)
              ((norm_nonneg (F 0)).trans (hMF 0))
          · rw [indicator_of_notMem hy]
            have hlt : R < ‖y‖ := by simpa [mem_closedBall, dist_zero_right] using hy
            rw [normalGraphEmbedding_eq, hbd (φ y) y hlt.le]
            simp
      have hi3 : Integrable (fun y : E ↦ (F (normalGraphEmbedding φ y)).fst) := by
        have hc : Continuous (fun y : E ↦ (F (normalGraphEmbedding φ y)).fst) :=
          (WithLp.fstL 2 ℝ ℝ E).continuous.comp
            (hF.continuous.comp (continuous_normalGraphEmbedding hφ.continuous))
        exact integrable_of_continuous_of_vanish_outside_ball hc fun y hy ↦ by
          rw [normalGraphEmbedding_eq, hbd (φ y) y hy]; simp
      rw [zero_add, integral_sub hi2 hi3]
    simp_rw [hrhs_k]
    rw [hrhs_lim]
    exact (hsnd_diff_tend.add hsnd_base_tend).sub hfst_tend
  have heq_k (k : ℕ) :
      (∫ x in {x : WithLp 2 (ℝ × E) | φk k x.snd < x.fst}, pointwiseDiv F x) =
        ∫ y : E, ⟪(F (normalGraphEmbedding (φk k) y)).snd, ∇ (φk k) y⟫_ℝ -
          (F (normalGraphEmbedding (φk k) y)).fst :=
    integral_pointwiseDiv_normalEpigraph_of_contDiff_two (hφk_smooth k) hF hFc
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun k ↦ (heq_k k).symm)

end EpigraphDivergenceC1

end TauCeti.PDE

end
