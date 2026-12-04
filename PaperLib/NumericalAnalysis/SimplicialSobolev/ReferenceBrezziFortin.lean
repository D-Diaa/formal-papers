module

public import PaperLib.NumericalAnalysis.SimplicialSobolev.HDivSpace
public import PaperLib.NumericalAnalysis.SimplicialSobolev.ReferenceSobolev

import PaperLib.NumericalAnalysis.FiniteElement.PolynomialInverse
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

/-!
# Reference-Triangle Brezzi–Fortin Unisolvency, Trace Bounds, and Dual Stability

This module develops the reference-triangle Brezzi–Fortin finite element unisolvency, trace
inverse, $W^{1, 2}$ facet trace, and dual moment stability theory for
`FiniteElement.physicalRTSpace k` on `refOpenPolyhedron`:

1. **Reference facets (`refFacet`)**: Cartesian descriptions of the three edges of
   `refOpenPolyhedron`, isometric 1D parameterizations, Hausdorff measure identifications, and
   pointwise vanishing of continuous nonnegative functions with zero $\mathcal{H}^1$ integral
   (`eqOn_zero_refFacet_of_setIntegral_eq_zero`).
2. **Brezzi–Fortin $\mathrm{RT}_k$ unisolvency (`eq_zero_of_ref_rt_moments_eq_zero`)**: vanishing
   edge normal moments against `Module.polyFunSubmodule Vec2 k` and interior $L^2$ moments against
   `physicalBDMSpace (k - 1)` (`1 ≤ k`) force `v = 0`.
3. **Trace inverse, $W^{1, 2}$ trace, and dual test bounds**: finite-dimensional trace inverse
   bounds (`exists_ref_poly_trace_bound`, `exists_ref_rt_normal_trace_bound`), $W^{1, 2}$ facet
   trace bound (`exists_ref_w12_facet_trace_bound`), and dual moment stability
   (`exists_ref_brezziFortin_dual_bound`).
4. **Witness**: nonzero element of `physicalRTSpace 1` with zero normal trace on all three edges
   (`exists_mem_physicalRTSpace_one_edge_moments_zero_ne_zero`).

## Main declarations

* `FiniteElement.SimplicialSobolev.refFacet`, `FiniteElement.SimplicialSobolev.refFacet_zero`,
  `FiniteElement.SimplicialSobolev.refFacet_one`, `FiniteElement.SimplicialSobolev.refFacet_two`,
  `FiniteElement.SimplicialSobolev.eqOn_zero_refFacet_of_setIntegral_eq_zero`.
* `FiniteElement.SimplicialSobolev.eq_zero_of_ref_rt_moments_eq_zero`.
* `FiniteElement.SimplicialSobolev.exists_ref_poly_trace_bound`,
  `FiniteElement.SimplicialSobolev.exists_ref_rt_normal_trace_bound`,
  `FiniteElement.SimplicialSobolev.exists_ref_w12_facet_trace_bound`,
  `FiniteElement.SimplicialSobolev.exists_ref_brezziFortin_dual_bound`.
* `FiniteElement.SimplicialSobolev.exists_mem_physicalRTSpace_one_edge_moments_zero_ne_zero`.
-/

public section

noncomputable section

namespace FiniteElement.SimplicialSobolev

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace
open FiniteElement PaperLib.FiniteElement.TaylorHood
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

/-! ### 1. Reference Triangle Facet Characterization and 1D Hausdorff Vanishing -/

section ReferenceFacets

/-- The `i`-th boundary edge (`i : Fin 3`) of `refOpenPolyhedron`. -/
def refFacet (i : Fin 3) : Set Vec2 := TauCeti.polyhedronFacet refNormal refOffset i

theorem refFacet_def (i : Fin 3) :
    refFacet i = TauCeti.polyhedronFacet refNormal refOffset i := by rfl

private lemma finrank_vec2_sub_one : finrank ℝ Vec2 - 1 = 1 := by
  rw [finrank_euclideanSpace_fin]

/-- Identification of the `(finrank ℝ Vec2 - 1)`-dimensional Hausdorff measure on
`TauCeti.polyhedronFacet refNormal refOffset i` with
`(μHE[1] : Measure Vec2).restrict (refFacet i)`. -/
theorem measure_polyhedronFacet_eq_refFacet (i : Fin 3) :
    ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet refNormal refOffset i)) =
      (μHE[1] : Measure Vec2).restrict (refFacet i) := by
  rw [finrank_vec2_sub_one, refFacet_def]

/-- Equality of facet integrals against `μHE[finrank ℝ Vec2 - 1]` and `μHE[1]` on `refFacet i`. -/
theorem setIntegral_polyhedronFacet_eq_refFacet (i : Fin 3) (F : Vec2 → ℝ) :
    ∫ y in TauCeti.polyhedronFacet refNormal refOffset i, F y ∂μHE[finrank ℝ Vec2 - 1] =
      ∫ y in refFacet i, F y ∂(μHE[1] : Measure Vec2) :=
  congrArg (fun μ : Measure Vec2 ↦ ∫ y, F y ∂μ) (measure_polyhedronFacet_eq_refFacet i)

private lemma inner_vec2_left (a₀ a₁ : ℝ) (u : Vec2) :
    ⟪vec2 a₀ a₁, u⟫_ℝ = a₀ * u 0 + a₁ * u 1 := by
  conv_lhs => rw [← vec2_eta u, inner_vec2]

/-- Each reference edge `refFacet i` is closed in `Vec2`. -/
theorem isClosed_refFacet (i : Fin 3) : IsClosed (refFacet i) :=
  TauCeti.isClosed_polyhedronFacet refNormal refOffset i

/-- Each reference edge `refFacet i` is Borel measurable. -/
theorem measurableSet_refFacet (i : Fin 3) : MeasurableSet (refFacet i) :=
  TauCeti.measurableSet_polyhedronFacet refNormal refOffset i

/-- Every reference edge `refFacet i` is contained in the closed reference triangle. -/
theorem refFacet_subset_closedPolyhedron (i : Fin 3) :
    refFacet i ⊆ TauCeti.closedPolyhedron refNormal refOffset := by
  rw [refFacet_def, TauCeti.polyhedronFacet_eq_closedPolyhedron_inter nonempty_refOpenPolyhedron]
  exact inter_subset_left

/-- Each reference edge `refFacet i` is bounded. -/
theorem isBounded_refFacet (i : Fin 3) : IsBounded (refFacet i) :=
  isBounded_closedPolyhedron_refNormal.subset (refFacet_subset_closedPolyhedron i)

/-- Each reference edge `refFacet i` is compact. -/
theorem isCompact_refFacet (i : Fin 3) : IsCompact (refFacet i) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_refFacet i) (isBounded_refFacet i)

/-- Each reference edge `refFacet i` has finite 1D Euclidean Hausdorff measure `μHE[1]`. -/
theorem euclideanHausdorffMeasure_refFacet_lt_top (i : Fin 3) :
    (μHE[1] : Measure Vec2) (refFacet i) < (∞ : ℝ≥0∞) := by
  have h := TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top norm_refNormal refOffset
    isBounded_refOpenPolyhedron i
  rwa [finrank_vec2_sub_one, ← refFacet_def] at h

private lemma mem_refFacet_iff_coord (i : Fin 3) (x : Vec2) :
    x ∈ refFacet i ↔
      (0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 ≤ 1) ∧ ⟪vec2 (x 0) (x 1), refNormal i⟫_ℝ = refOffset i := by
  rw [refFacet_def, TauCeti.polyhedronFacet_eq_closedPolyhedron_inter nonempty_refOpenPolyhedron,
    mem_inter_iff, mem_closedPolyhedron_refNormal_iff, TauCeti.mem_polyhedronHyperplane_iff]
  exact and_congr_right' (by conv_lhs => rw [← vec2_eta x])

@[simp, grind =]
theorem mem_refFacet_zero_iff (x : Vec2) :
    x ∈ refFacet 0 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1 := by
  have hpos : (0 : ℝ) < 1 / Real.sqrt 2 := by positivity
  rw [mem_refFacet_iff_coord, refNormal_zero, refOffset_zero, inner_vec2]
  exact ⟨fun ⟨⟨h0, h1, _⟩, _⟩ ↦ ⟨h0, h1, mul_right_cancel₀ hpos.ne' (by linarith)⟩,
    fun ⟨h0, h1, hsum⟩ ↦ ⟨⟨h0, h1, hsum.le⟩, by linear_combination (1 / Real.sqrt 2) * hsum⟩⟩

/-- Explicit characterization of the hypotenuse facet `refFacet 0`. -/
theorem refFacet_zero : refFacet 0 = {x : Vec2 | 0 ≤ x 0 ∧ 0 ≤ x 1 ∧ x 0 + x 1 = 1} := by
  ext x; exact mem_refFacet_zero_iff x

@[simp, grind =]
theorem mem_refFacet_one_iff (x : Vec2) : x ∈ refFacet 1 ↔ x 0 = 0 ∧ x 1 ∈ Set.Icc 0 1 := by
  rw [mem_refFacet_iff_coord, refNormal_one, refOffset_one, inner_vec2, Set.mem_Icc]
  exact ⟨fun ⟨⟨_, h1, _⟩, _⟩ ↦ ⟨by linarith, h1, by linarith⟩,
    fun ⟨_, h1, _⟩ ↦ ⟨⟨by linarith, h1, by linarith⟩, by linarith⟩⟩

/-- Explicit characterization of the vertical leg facet `refFacet 1 = {0} × [0, 1]`. -/
theorem refFacet_one : refFacet 1 = {x : Vec2 | x 0 = 0 ∧ x 1 ∈ Set.Icc 0 1} := by
  ext x; exact mem_refFacet_one_iff x

@[simp, grind =]
theorem mem_refFacet_two_iff (x : Vec2) : x ∈ refFacet 2 ↔ x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0 := by
  rw [mem_refFacet_iff_coord, refNormal_two, refOffset_two, inner_vec2, Set.mem_Icc]
  exact ⟨fun ⟨⟨h0, _, _⟩, _⟩ ↦ ⟨⟨h0, by linarith⟩, by linarith⟩,
    fun ⟨⟨h0, _⟩, _⟩ ↦ ⟨⟨h0, by linarith, by linarith⟩, by linarith⟩⟩

/-- Explicit characterization of the horizontal leg facet `refFacet 2 = [0, 1] × {0}`. -/
theorem refFacet_two : refFacet 2 = {x : Vec2 | x 0 ∈ Set.Icc 0 1 ∧ x 1 = 0} := by
  ext x; exact mem_refFacet_two_iff x

private def refFacetParam : Fin 3 → ℝ → Vec2
  | 0 => fun t ↦ vec2 (t / Real.sqrt 2) (1 - t / Real.sqrt 2)
  | 1 => fun t ↦ vec2 0 t
  | 2 => fun t ↦ vec2 t 0

private def refFacetLen : Fin 3 → ℝ | 0 => Real.sqrt 2 | 1 => 1 | 2 => 1

private lemma refFacetLen_pos (i : Fin 3) : 0 < refFacetLen i := by
  fin_cases i <;> simp [refFacetLen]

private lemma isometry_refFacetParam (i : Fin 3) : Isometry (refFacetParam i) := by
  refine Isometry.of_dist_eq fun t s ↦ ?_
  rw [dist_eq_norm, Real.dist_eq, ← Real.norm_eq_abs,
    ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Real.norm_eq_abs, sq_abs]
  fin_cases i
  · change ‖vec2 (t / Real.sqrt 2) (1 - t / Real.sqrt 2) -
        vec2 (s / Real.sqrt 2) (1 - s / Real.sqrt 2)‖ ^ 2 = (t - s) ^ 2
    rw [vec2_sub, norm_vec2_sq,
      show t / Real.sqrt 2 - s / Real.sqrt 2 = (t - s) / Real.sqrt 2 from (sub_div _ _ _).symm,
      show 1 - t / Real.sqrt 2 - (1 - s / Real.sqrt 2) = -((t - s) / Real.sqrt 2) by ring,
      neg_sq, div_pow, Real.sq_sqrt (by norm_num)]; ring
  · change ‖vec2 0 t - vec2 0 s‖ ^ 2 = (t - s) ^ 2; rw [vec2_sub, norm_vec2_sq]; ring
  · change ‖vec2 t 0 - vec2 s 0‖ ^ 2 = (t - s) ^ 2; rw [vec2_sub, norm_vec2_sq]; ring

private lemma image_refFacetParam (i : Fin 3) :
    refFacetParam i '' Set.Icc 0 (refFacetLen i) = refFacet i := by
  have hs2 : 0 < Real.sqrt 2 := by positivity
  fin_cases i
  · ext x; simp only [Fin.zero_eta, refFacetParam, refFacetLen, Set.mem_image, Set.mem_Icc,
      mem_refFacet_zero_iff]
    refine ⟨fun ⟨t, ⟨ht0, ht1⟩, htx⟩ ↦ htx ▸
      ⟨div_nonneg ht0 hs2.le, sub_nonneg.mpr ((div_le_one hs2).mpr ht1), by simp⟩,
      fun ⟨_, _, hsum⟩ ↦ ⟨Real.sqrt 2 * x 0, ⟨by positivity, by nlinarith⟩, ?_⟩⟩
    rw [mul_div_cancel_left₀ (x 0) hs2.ne', show 1 - x 0 = x 1 by linarith, vec2_eta]
  · ext x; simp only [Fin.mk_one, refFacetParam, refFacetLen, Set.mem_image, Set.mem_Icc,
      mem_refFacet_one_iff]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨rfl, ht⟩, fun ⟨hx0, ht⟩ ↦ ⟨x 1, ht, by rw [← hx0, vec2_eta]⟩⟩
  · ext x; simp only [Fin.reduceFinMk, refFacetParam, refFacetLen, Set.mem_image, Set.mem_Icc,
      mem_refFacet_two_iff]
    exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ ⟨ht, rfl⟩, fun ⟨ht, hx1⟩ ↦ ⟨x 0, ht, by rw [← hx1, vec2_eta]⟩⟩

private lemma measure_refFacet_restrict_eq_map (i : Fin 3) :
    (μHE[1] : Measure Vec2).restrict (refFacet i) =
      Measure.map (refFacetParam i) (volume.restrict (Set.Icc 0 (refFacetLen i))) := by
  have hf := isometry_refFacetParam i
  have hvol : (μHE[1] : Measure ℝ) = volume := by
    simpa [Module.finrank_self] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℝ))
  rw [← image_refFacetParam i, ← Measure.restrict_restrict_of_subset (Set.image_subset_range _ _),
    ← hf.map_euclideanHausdorffMeasure, hvol,
    hf.isClosedEmbedding.measurableEmbedding.restrict_map, hf.injective.preimage_image]

private lemma euclideanHausdorffMeasure_refFacet_pos (i : Fin 3) :
    0 < ((μHE[1] : Measure Vec2)).real (refFacet i) := by
  have h := congrArg (fun μ : Measure Vec2 ↦ μ Set.univ) (measure_refFacet_restrict_eq_map i)
  rw [Measure.restrict_apply_univ,
    Measure.map_apply (isometry_refFacetParam i).continuous.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Icc] at h
  rw [Measure.real, h, ENNReal.toReal_ofReal (by linarith [refFacetLen_pos i])]
  linarith [refFacetLen_pos i]

/-- **1D Hausdorff vanishing principle on `refFacet i`**: any continuous nonnegative function `g`
on `refFacet i` with `∫ y in refFacet i, g y ∂(μHE[1] : Measure Vec2) = 0` vanishes at every point
of `refFacet i`. -/
theorem eqOn_zero_refFacet_of_setIntegral_eq_zero {i : Fin 3} {g : Vec2 → ℝ}
    (hg_cont : ContinuousOn g (refFacet i)) (hg_nonneg : ∀ y ∈ refFacet i, 0 ≤ g y)
    (hint : ∫ y in refFacet i, g y ∂(μHE[1] : Measure Vec2) = 0) :
    Set.EqOn g 0 (refFacet i) := by
  set L := refFacetLen i
  let f : ℝ → ℝ := g ∘ refFacetParam i
  have hf_maps : MapsTo (refFacetParam i) (Set.Icc 0 L) (refFacet i) := by
    rw [← image_refFacetParam i]; exact mapsTo_image _ _
  have hf_cont := hg_cont.comp (isometry_refFacetParam i).continuous.continuousOn hf_maps
  have hf_nn : 0 ≤ᵐ[volume.restrict (Set.Icc 0 L)] f := (ae_restrict_iff' measurableSet_Icc).mpr
    (Eventually.of_forall fun _ ht ↦ hg_nonneg _ (hf_maps ht))
  rw [measure_refFacet_restrict_eq_map i,
    (isometry_refFacetParam i).isClosedEmbedding.measurableEmbedding.integral_map] at hint
  have hae_ioo := ae_restrict_of_ae_restrict_of_subset Set.Ioo_subset_Icc_self
    ((integral_eq_zero_iff_of_nonneg_ae hf_nn (hf_cont.integrableOn_compact isCompact_Icc)).mp hint)
  have heq_icc := (Measure.eqOn_open_of_ae_eq hae_ioo isOpen_Ioo
    (hf_cont.mono Set.Ioo_subset_Icc_self) continuousOn_const).of_subset_closure hf_cont
    continuousOn_const Set.Ioo_subset_Icc_self (by rw [closure_Ioo (refFacetLen_pos i).ne])
  intro y hy; rw [← image_refFacetParam i] at hy
  rcases hy with ⟨t, ht, rfl⟩; exact heq_icc ht

end ReferenceFacets

/-! ### 2. Reference Brezzi–Fortin $\mathrm{RT}_k$ Unisolvency -/

section BrezziFortinUnisolvency

private instance instIsFiniteMeasureRefOpenPolyhedron :
    IsFiniteMeasure (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact lt_of_le_of_lt (measure_mono subset_closure)
        isBounded_refOpenPolyhedron.isCompact_closure.measure_lt_top⟩

private instance instIsFiniteMeasureRefFacet (i : Fin 3) :
    IsFiniteMeasure ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact euclideanHausdorffMeasure_refFacet_lt_top i⟩

private instance instIsFiniteMeasurePolyhedronFacetRef (i : Fin 3) :
    IsFiniteMeasure ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
      (TauCeti.polyhedronFacet refNormal refOffset i)) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact TauCeti.euclideanHausdorffMeasure_polyhedronFacet_lt_top norm_refNormal refOffset
        isBounded_refOpenPolyhedron i⟩

private lemma memLp_of_continuous {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Vec2) {S : Set Vec2} (hS_meas : MeasurableSet S) (hS_bdd : IsBounded S)
    [IsFiniteMeasure (μ.restrict S)] (p : ℝ≥0∞) {f : Vec2 → E} (hf : Continuous f) :
    MemLp f p (μ.restrict S) := by
  obtain ⟨M, hM⟩ := hS_bdd.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  exact MemLp.of_bound hf.aestronglyMeasurable M
    ((ae_restrict_iff' hS_meas).mpr (Eventually.of_forall fun x hx ↦ hM x (subset_closure hx)))

private lemma memLp_refOpen {E : Type*} [NormedAddCommGroup E] {f : Vec2 → E}
    (hf : Continuous f) : MemLp f 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
  memLp_of_continuous volume refOpenPolyhedron.isOpen.measurableSet isBounded_refOpenPolyhedron 2 hf

private lemma integrableOn_refOpenPolyhedron {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (refOpenPolyhedron : Set Vec2) volume :=
  memLp_one_iff_integrable.mp
    (memLp_of_continuous volume refOpenPolyhedron.isOpen.measurableSet
      isBounded_refOpenPolyhedron 1 hf)

private lemma monomial_vec2_mem_polyFunSubmodule {k a b : ℕ} (hab : a + b ≤ k) :
    (fun x : Vec2 ↦ (x 0) ^ a * (x 1) ^ b) ∈ Module.polyFunSubmodule Vec2 k := by
  rw [polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]
  have hm : (fun x : Vec2 ↦ (x 0) ^ a * (x 1) ^ b) = monomialFun ![a, b] := by
    ext x; simp [monomialFun_def, Fin.prod_univ_two]
  rw [hm]; exact monomialFun_mem_totalDegreePolySubmodule (by simpa [Fin.sum_univ_two] using hab)

/-- Product-rule trace identity for `x ↦ φ x • w x` on `Vec2`. -/
theorem trace_fderiv_smul {φ : Vec2 → ℝ} {w : Vec2 → Vec2}
    (hφ : ContDiff ℝ 1 φ) (hw : ContDiff ℝ 1 w) (x : Vec2) :
    LinearMap.trace ℝ Vec2 (fderiv ℝ (fun y ↦ φ y • w y) x : Vec2 →ₗ[ℝ] Vec2) =
      φ x * divVec2 w x + ⟪w x, ∇ φ x⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hd := ((hφ.differentiable one_ne_zero x).hasGradientAt.hasFDerivAt).smul
    ((hw.differentiable one_ne_zero x).hasFDerivAt)
  change LinearMap.trace ℝ Vec2 (fderiv ℝ (φ • w) x : Vec2 →ₗ[ℝ] Vec2) = _
  rw [hd.fderiv, ContinuousLinearMap.toLinearMap_add, map_add]
  have h1 : LinearMap.trace ℝ Vec2 ((φ x • fderiv ℝ w x : Vec2 →L[ℝ] Vec2) : Vec2 →ₗ[ℝ] Vec2) =
      φ x * divVec2 w x := by
    rw [divVec2_def]; change LinearMap.trace ℝ Vec2 (φ x • (fderiv ℝ w x : Vec2 →ₗ[ℝ] Vec2)) = _
    rw [map_smul, smul_eq_mul]
  have h2 : LinearMap.trace ℝ Vec2
      (((InnerProductSpace.toDual ℝ Vec2 (∇ φ x)).smulRight (w x) : Vec2 →L[ℝ] Vec2) :
        Vec2 →ₗ[ℝ] Vec2) = ⟪w x, ∇ φ x⟫_ℝ := by
    rw [LinearMap.trace_eq_sum_inner _ b]
    simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply,
      InnerProductSpace.toDual_apply_apply, inner_smul_right]
    rw [show ∑ j : Fin 2, ⟪∇ φ x, b j⟫_ℝ * ⟪b j, w x⟫_ℝ =
        ∑ j : Fin 2, ⟪w x, b j⟫_ℝ * ⟪b j, ∇ φ x⟫_ℝ from
      Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm (∇ φ x), real_inner_comm (w x), mul_comm], b.sum_inner_mul_inner]
  rw [h1, h2]

/-- Coordinate representation of `∇ p x j` via `fderiv ℝ p x`. -/
theorem gradient_coord_eq_fderiv {p : Vec2 → ℝ} (hp : Differentiable ℝ p)
    (x : Vec2) (j : Fin 2) : ∇ p x j = fderiv ℝ p x (EuclideanSpace.single j (1 : ℝ)) := by
  rw [(hp x).hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
    EuclideanSpace.inner_single_right, starRingEnd_apply, star_trivial, one_mul]

/-- The gradient of any constant polynomial `p ∈ Module.polyFunSubmodule Vec2 0` vanishes. -/
theorem gradient_eq_zero_of_mem_polyFunSubmodule_zero {p : Vec2 → ℝ}
    (hp : p ∈ Module.polyFunSubmodule Vec2 0) : ∇ p = 0 := by
  have hp_diff := (contDiff_of_mem_polyFunSubmodule hp).differentiable (by simp)
  ext x j; rw [Pi.zero_apply, PiLp.zero_apply, gradient_coord_eq_fderiv hp_diff x j]
  simpa [iteratedFDeriv_one_apply] using
    congrArg (fun M : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Vec2) ℝ ↦
      M ![EuclideanSpace.single j (1 : ℝ)])
      (iteratedFDeriv_eq_zero_of_mem_polyFunSubmodule (by omega : 0 < 1) hp x)

private lemma hasFDerivAt_monomialFun_vec2 (α : Fin 2 → ℕ) (x : Vec2) :
    HasFDerivAt (monomialFun α)
      (∑ m : Fin 2, ((α m : ℝ) * monomialFun (Function.update α m (α m - 1)) x) •
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m)) x := by
  have hprod := HasFDerivAt.finsetProd (u := (Finset.univ : Finset (Fin 2)))
    (g := fun m (z : Vec2) ↦ (z m) ^ (α m))
    (g' := fun m ↦ ((α m : ℝ) * (x m) ^ (α m - 1)) •
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m))
    fun m _ ↦ (hasDerivAt_pow (α m) (x m)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 2) m).hasFDerivAt
  convert hprod using 1
  · ext z; exact monomialFun_def α z
  · ext w
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have herase : ∏ i ∈ Finset.univ.erase m, (x i) ^ (Function.update α m (α m - 1) i) =
        ∏ i ∈ Finset.univ.erase m, (x i) ^ (α i) :=
      Finset.prod_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [monomialFun_def, ← Finset.mul_prod_erase Finset.univ
      (fun i ↦ (x i) ^ (Function.update α m (α m - 1) i)) (Finset.mem_univ m),
      Function.update_self, herase]; ring

/-- For `1 ≤ k`, the gradient of `p ∈ Module.polyFunSubmodule Vec2 k` lies in
`physicalBDMSpace (k - 1)`. -/
theorem gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule {k : ℕ}
    (hk : 1 ≤ k) {p : Vec2 → ℝ} (hp : p ∈ Module.polyFunSubmodule Vec2 k) :
    ∇ p ∈ physicalBDMSpace (k - 1) := by
  have hp_tot : p ∈ totalDegreePolySubmodule 2 k := by
    rwa [← polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]
  have hcoord : ∀ j : Fin 2, Differentiable ℝ p ∧
      (fun x : Vec2 ↦ fderiv ℝ p x (EuclideanSpace.single j (1 : ℝ))) ∈
        totalDegreePolySubmodule 2 (k - 1) := fun j ↦ by
    rw [totalDegreePolySubmodule_def] at hp_tot
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp_tot
    · rintro _ ⟨α, hα, rfl⟩
      refine ⟨(contDiff_monomialFun α).differentiable (by simp), ?_⟩
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
      · by_cases hα0 : α 0 = 0
        · have h0 : (fun x : Vec2 ↦
              fderiv ℝ (monomialFun α) x (EuclideanSpace.single (0 : Fin 2) 1)) = 0 := by
            ext x; rw [Pi.zero_apply, (hasFDerivAt_monomialFun_vec2 α x).fderiv]
            simp [Fin.sum_univ_two, hα0]
          rw [h0]; exact Submodule.zero_mem _
        · have hfn : (fun x : Vec2 ↦
              fderiv ℝ (monomialFun α) x (EuclideanSpace.single (0 : Fin 2) 1)) =
              (α 0 : ℝ) • monomialFun (Function.update α 0 (α 0 - 1)) := by
            ext x; rw [Pi.smul_apply, smul_eq_mul, (hasFDerivAt_monomialFun_vec2 α x).fderiv]
            simp [Fin.sum_univ_two]
          rw [hfn]; refine Submodule.smul_mem _ _ (monomialFun_mem_totalDegreePolySubmodule ?_)
          simp only [Fin.sum_univ_two, Function.update_self,
            Function.update_of_ne one_ne_zero] at hα ⊢
          omega
      · by_cases hα1 : α 1 = 0
        · have h0 : (fun x : Vec2 ↦
              fderiv ℝ (monomialFun α) x (EuclideanSpace.single (1 : Fin 2) 1)) = 0 := by
            ext x; rw [Pi.zero_apply, (hasFDerivAt_monomialFun_vec2 α x).fderiv]
            simp [Fin.sum_univ_two, hα1]
          rw [h0]; exact Submodule.zero_mem _
        · have hfn : (fun x : Vec2 ↦
              fderiv ℝ (monomialFun α) x (EuclideanSpace.single (1 : Fin 2) 1)) =
              (α 1 : ℝ) • monomialFun (Function.update α 1 (α 1 - 1)) := by
            ext x; rw [Pi.smul_apply, smul_eq_mul, (hasFDerivAt_monomialFun_vec2 α x).fderiv]
            simp [Fin.sum_univ_two]
          rw [hfn]; refine Submodule.smul_mem _ _ (monomialFun_mem_totalDegreePolySubmodule ?_)
          simp only [Fin.sum_univ_two, Function.update_self,
            Function.update_of_ne zero_ne_one] at hα ⊢
          omega
    · refine ⟨differentiable_const (0 : ℝ), ?_⟩
      have h0 : (fun x : Vec2 ↦ fderiv ℝ (0 : Vec2 → ℝ) x (EuclideanSpace.single j 1)) = 0 := by
        ext x; simp
      rw [h0]; exact Submodule.zero_mem _
    · intro f₁ f₂ _ _ ih₁ ih₂; refine ⟨ih₁.1.add ih₂.1, ?_⟩
      have hadd : (fun x : Vec2 ↦ fderiv ℝ (f₁ + f₂) x (EuclideanSpace.single j 1)) =
          (fun x ↦ fderiv ℝ f₁ x (EuclideanSpace.single j 1)) +
            (fun x ↦ fderiv ℝ f₂ x (EuclideanSpace.single j 1)) := by
        ext x; rw [fderiv_add (ih₁.1 x) (ih₂.1 x), FunLike.coe_add, Pi.add_apply, Pi.add_apply]
      rw [hadd]; exact Submodule.add_mem _ ih₁.2 ih₂.2
    · intro c f₁ _ ih₁; refine ⟨ih₁.1.const_smul c, ?_⟩
      have hsm : (fun x : Vec2 ↦ fderiv ℝ (c • f₁) x (EuclideanSpace.single j 1)) =
          c • (fun x ↦ fderiv ℝ f₁ x (EuclideanSpace.single j 1)) := by
        ext x; rw [fderiv_const_smul (ih₁.1 x), FunLike.coe_smul, Pi.smul_apply, Pi.smul_apply]
      rw [hsm]; exact Submodule.smul_mem _ c ih₁.2
  rw [mem_physicalBDMSpace_iff, polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]
  have heq (j : Fin 2) : (fun x : Vec2 ↦ ∇ p x j) =
      fun x ↦ fderiv ℝ p x (EuclideanSpace.single j 1) :=
    funext fun x ↦ gradient_coord_eq_fderiv (hcoord j).1 x j
  rw [heq 0, heq 1]; exact ⟨(hcoord 0).2, (hcoord 1).2⟩

private lemma poly_factor_coord_zero {k : ℕ} {f : Vec2 → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Vec2 k)
    (hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (vec2 0 t) = 0) :
    (k = 0 → f = 0) ∧
      (1 ≤ k → ∃ g ∈ Module.polyFunSubmodule Vec2 (k - 1), ∀ x : Vec2, f x = x 0 * g x) := by
  classical
  rcases Module.mem_polyFunSubmodule_euclidean_iff.mp hf with ⟨P, hP, hfp⟩
  let Q : MvPolynomial (Fin 2) ℝ := ∑ s ∈ P.support.filter (fun s ↦ 1 ≤ s 0),
    MvPolynomial.monomial (s - Finsupp.single 0 1) (P.coeff s)
  let R : MvPolynomial (Fin 2) ℝ := ∑ s ∈ P.support.filter (fun s ↦ s 0 = 0),
    MvPolynomial.monomial s (P.coeff s)
  have hdeg_of_supp : ∀ s ∈ P.support, s.degree ≤ k := fun s hsP ↦ by
    by_contra hgt; exact (MvPolynomial.mem_support_iff.mp hsP)
      (MvPolynomial.coeff_eq_zero_of_mem_restrictTotalDegree hP (Nat.lt_of_not_ge hgt))
  have hne : Finsupp.single (0 : Fin 2) 1 1 = 0 := by simp
  have hP_split : ∀ x : Vec2,
      f x = x 0 * MvPolynomial.eval x.ofLp Q + MvPolynomial.eval x.ofLp R := fun x ↦ by
    rw [hfp x, P.as_sum, map_sum,
      ← Finset.sum_filter_add_sum_filter_not P.support (fun s ↦ 1 ≤ s 0),
      show P.support.filter (fun s ↦ ¬ 1 ≤ s 0) = P.support.filter (fun s ↦ s 0 = 0) from
        Finset.filter_congr fun _ _ ↦ by omega]
    congr 1
    · simp only [Q, map_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hs0 : 1 ≤ s 0 := (Finset.mem_filter.mp hs).2
      rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two]
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hne, Nat.sub_zero]
      have hpow : x.ofLp 0 ^ s 0 = x.ofLp 0 * x.ofLp 0 ^ (s 0 - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hs0]
      rw [hpow]; ring
    · simp only [R, map_sum]
  have hR_indep : ∀ x : Vec2, MvPolynomial.eval x.ofLp R =
      MvPolynomial.eval (vec2 0 (x 1)).ofLp R := fun x ↦ by
    simp only [R, map_sum]; refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial,
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_two, Fin.prod_univ_two,
      (Finset.mem_filter.mp hs).2]; simp
  have hR_mem : (fun x : Vec2 ↦ MvPolynomial.eval x.ofLp R) ∈ Module.polyFunSubmodule Vec2 k :=
    Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨R, Submodule.sum_mem _ fun s hs ↦
      MvPolynomial.monomial_mem_restrictTotalDegree
        (hdeg_of_supp s (Finset.mem_filter.mp hs).1) _, fun _ ↦ rfl⟩
  have hR_zero : ∀ x : Vec2, MvPolynomial.eval x.ofLp R = 0 := by
    have hbox_int : (interior (openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ) : Set Vec2)).Nonempty := by
      rw [(openBox (0 : Fin 2 → ℝ) (1 : Fin 2 → ℝ)).isOpen.interior_eq]
      exact nonempty_openBox fun _ ↦ zero_lt_one
    have heq0 := polyFunSubmodule_eq_zero_of_eqOn_zero hbox_int hR_mem fun x hx ↦ by
      have h1 := (mem_openBox_iff.mp hx) 1
      have hzt := hP_split (vec2 0 (x 1))
      rw [hzero (x 1) ⟨h1.1.le, h1.2.le⟩, vec2_zero, zero_mul, zero_add] at hzt
      exact (hR_indep x).trans hzt.symm
    exact fun x ↦ congrFun heq0 x
  have hdeg_fin2 (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
    rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ _)
      (fun _ _ h ↦ Finsupp.notMem_support_iff.mp h), Fin.sum_univ_two]
  refine ⟨fun hk0 ↦ ?_, fun hk1 ↦ ?_⟩
  · subst hk0
    have hQ0 : Q = 0 := Finset.sum_eq_zero fun s hs ↦ by
      have hdeg := hdeg_of_supp s (Finset.mem_filter.mp hs).1
      have hs1 : 1 ≤ s 0 := (Finset.mem_filter.mp hs).2
      rw [hdeg_fin2] at hdeg
      omega
    ext x; rw [hP_split x, hQ0, map_zero, mul_zero, hR_zero x, add_zero, Pi.zero_apply]
  · refine ⟨fun x ↦ MvPolynomial.eval x.ofLp Q, ?_,
      fun x ↦ by rw [hP_split x, hR_zero x, add_zero]⟩
    refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨Q, Submodule.sum_mem _ fun s hs ↦ ?_,
      fun _ ↦ rfl⟩
    have hdeg_s := hdeg_of_supp s (Finset.mem_filter.mp hs).1
    have hs1 : 1 ≤ s 0 := (Finset.mem_filter.mp hs).2
    have hdeg_sub : (s - Finsupp.single (0 : Fin 2) 1).degree ≤ k - 1 := by
      rw [hdeg_fin2] at hdeg_s ⊢
      simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, hne, Nat.sub_zero]
      omega
    exact MvPolynomial.monomial_mem_restrictTotalDegree hdeg_sub (P.coeff s)

private def swapVec2Equiv : Vec2 ≃ₗ[ℝ] Vec2 where
  toFun x := vec2 (x 1) (x 0)
  invFun x := vec2 (x 1) (x 0)
  left_inv _ := by simp
  right_inv _ := by simp
  map_add' _ _ := by ext i; fin_cases i <;> simp
  map_smul' _ _ := by ext i; fin_cases i <;> simp

private lemma comp_swapVec2Equiv_mem_polyFunSubmodule {k : ℕ} {f : Vec2 → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Vec2 k) :
    (f ∘ swapVec2Equiv) ∈ Module.polyFunSubmodule Vec2 k := by
  let e : Vec2 ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  rcases (Module.mem_polyFunSubmodule_iff_of_linearEquiv e).mp hf with ⟨p, hp, hfp⟩
  exact (Module.mem_polyFunSubmodule_iff_of_linearEquiv (swapVec2Equiv.trans e)).mpr
    ⟨p, hp, fun x ↦ hfp (swapVec2Equiv x)⟩

private lemma poly_factor_coord_one {k : ℕ} {f : Vec2 → ℝ}
    (hf : f ∈ Module.polyFunSubmodule Vec2 k)
    (hzero : ∀ t ∈ Set.Icc (0 : ℝ) 1, f (vec2 t 0) = 0) :
    (k = 0 → f = 0) ∧
      (1 ≤ k → ∃ g ∈ Module.polyFunSubmodule Vec2 (k - 1), ∀ x : Vec2, f x = x 1 * g x) := by
  have hswap := poly_factor_coord_zero (comp_swapVec2Equiv_mem_polyFunSubmodule hf) fun t ht ↦ by
    change f (vec2 t 0) = 0; exact hzero t ht
  refine ⟨fun hk0 ↦ funext (fun x ↦ by
    simpa [swapVec2Equiv] using congrFun (hswap.1 hk0) (swapVec2Equiv x)), fun hk1 ↦ ?_⟩
  obtain ⟨g, hg, hfg⟩ := hswap.2 hk1
  exact ⟨g ∘ swapVec2Equiv, comp_swapVec2Equiv_mem_polyFunSubmodule hg,
    fun x ↦ by simpa [swapVec2Equiv] using hfg (swapVec2Equiv x)⟩

private lemma eqOn_zero_refOpenPolyhedron_of_setIntegral_eq_zero {g : Vec2 → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ x ∈ (refOpenPolyhedron : Set Vec2), 0 ≤ g x)
    (hint : ∫ x in (refOpenPolyhedron : Set Vec2), g x = 0) :
    Set.EqOn g 0 (refOpenPolyhedron : Set Vec2) :=
  Measure.eqOn_open_of_ae_eq ((integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' refOpenPolyhedron.isOpen.measurableSet).mpr (Eventually.of_forall hg_nn))
    (integrableOn_refOpenPolyhedron hg_cont)).mp hint) refOpenPolyhedron.isOpen hg_cont.continuousOn
    continuousOn_const

/-- **Reference Brezzi–Fortin $\mathrm{RT}_k$ unisolvency** (`\label{thm:ss-ref-rt-unisolvency}`):
if `v ∈ physicalRTSpace k` has vanishing normal-trace moments against all
`q ∈ Module.polyFunSubmodule Vec2 k` on all three edges `refFacet i` (`i : Fin 3`) and vanishing
interior $L^2$ moments against all `r ∈ physicalBDMSpace (k - 1)` when `1 ≤ k`, then `v = 0`. -/
theorem eq_zero_of_ref_rt_moments_eq_zero {k : ℕ} {v : Vec2 → Vec2} (hv : v ∈ physicalRTSpace k)
    (hedge : ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
      ∫ y in refFacet i, ⟪v y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) = 0)
    (hint : ∀ r : Vec2 → Vec2, (1 ≤ k → r ∈ physicalBDMSpace (k - 1)) → (k = 0 → r = 0) →
      ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v x, r x⟫_ℝ = 0) : v = 0 := by
  have hv_cd := contDiff_of_mem_physicalRTSpace hv
  have hnorm_zero : ∀ (i : Fin 3), ∀ y ∈ refFacet i, ⟪v y, refNormal i⟫_ℝ = 0 := fun i ↦ by
    obtain ⟨q_i, hq_i, hagree⟩ :=
      exists_mem_polyFunSubmodule_inner_normal_of_mem_physicalRTSpace hv (refNormal i) (refOffset i)
    have hsq_int : ∫ y in refFacet i, ⟪v y, refNormal i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) = 0 := by
      rw [← hedge i q_i hq_i]
      exact setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [← hagree y hy.2, sq]
    have heq0 := eqOn_zero_refFacet_of_setIntegral_eq_zero
      (((Continuous.inner (𝕜 := ℝ) hv_cd.continuous
        (continuous_const (y := refNormal i))).pow 2).continuousOn)
      (fun _ _ ↦ sq_nonneg _) hsq_int
    exact fun y hy ↦ sq_eq_zero_iff.mp (heq0 hy)
  let p : Vec2 → ℝ := divVec2 v
  have hp_mem := divVec2_mem_polyFunSubmodule_of_mem_physicalRTSpace hv
  have hp_cd := contDiff_of_mem_polyFunSubmodule hp_mem
  have hgg := TauCeti.setIntegral_openPolyhedron_trace_fderiv norm_refNormal pairwise_ne_refNormal
    refOffset isBounded_refOpenPolyhedron (Φ := fun x ↦ p x • v x)
    ((hp_cd.of_le (by simp)).smul (hv_cd.of_le (by simp)))
  rw [finrank_vec2_sub_one] at hgg
  have hgg_rhs : (∑ i : Fin 3, ∫ x in TauCeti.polyhedronFacet refNormal refOffset i,
      ⟪p x • v x, refNormal i⟫_ℝ ∂(μHE[1] : Measure Vec2)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by
      rw [real_inner_smul_left, hnorm_zero i y hy, mul_zero]
  simp_rw [show ∀ x : Vec2, LinearMap.trace ℝ Vec2
      (fderiv ℝ (fun y ↦ p y • v y) x : Vec2 →ₗ[ℝ] Vec2) = (p x) ^ 2 + ⟪v x, ∇ p x⟫_ℝ from
    fun x ↦ by
      rw [trace_fderiv_smul (hp_cd.of_le (by simp)) (hv_cd.of_le (by simp)) x]
      change p x * p x + ⟪v x, ∇ p x⟫_ℝ = (p x) ^ 2 + ⟪v x, ∇ p x⟫_ℝ; rw [sq]] at hgg
  have hgrad_int : ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v x, ∇ p x⟫_ℝ = 0 :=
    hint (∇ p) (fun hk1 ↦ gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk1 hp_mem)
      fun hk0 ↦ by subst hk0; exact gradient_eq_zero_of_mem_polyFunSubmodule_zero hp_mem
  have hgrad_cont : Continuous (∇ p) := by
    rcases Nat.eq_zero_or_pos k with rfl | hk_pos
    · rw [gradient_eq_zero_of_mem_polyFunSubmodule_zero hp_mem]; exact continuous_const
    · exact (contDiff_of_mem_physicalBDMSpace
        (gradient_mem_physicalBDMSpace_pred_of_mem_polyFunSubmodule hk_pos hp_mem)).continuous
  have hint_ne : (interior (refOpenPolyhedron : Set Vec2)).Nonempty := by
    rw [refOpenPolyhedron.isOpen.interior_eq]; exact nonempty_refOpenPolyhedron
  have hp2_zero : ∫ x in (refOpenPolyhedron : Set Vec2), (p x) ^ 2 = 0 := by
    have hsplit : ∫ x in TauCeti.openPolyhedron refNormal refOffset, ((p x) ^ 2 + ⟪v x, ∇ p x⟫_ℝ) =
        (∫ x in (refOpenPolyhedron : Set Vec2), (p x) ^ 2) +
          ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v x, ∇ p x⟫_ℝ :=
      integral_add (integrableOn_refOpenPolyhedron (hp_cd.continuous.pow 2))
        (integrableOn_refOpenPolyhedron (Continuous.inner (𝕜 := ℝ) hv_cd.continuous hgrad_cont))
    linarith [hgg, hgg_rhs, hsplit, hgrad_int]
  have hp_zero : p = 0 := polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne hp_mem
    fun x hx ↦ sq_eq_zero_iff.mp (eqOn_zero_refOpenPolyhedron_of_setIntegral_eq_zero
      (hp_cd.continuous.pow 2) (fun _ _ ↦ sq_nonneg _) hp2_zero hx)
  rcases mem_physicalBDMSpace_iff.mp
      (mem_physicalBDMSpace_of_mem_physicalRTSpace_of_divVec2_eq_zero hv hp_zero) with ⟨hv₀, hv₁⟩
  have hf₀ := poly_factor_coord_zero hv₀ fun t ht ↦ by
    have h := hnorm_zero 1 (vec2 0 t) ((mem_refFacet_one_iff (vec2 0 t)).mpr ⟨rfl, ht⟩)
    rw [refNormal_one, real_inner_comm, inner_vec2_left] at h; linarith
  have hf₁ := poly_factor_coord_one hv₁ fun t ht ↦ by
    have h := hnorm_zero 2 (vec2 t 0) ((mem_refFacet_two_iff (vec2 t 0)).mpr ⟨ht, rfl⟩)
    rw [refNormal_two, real_inner_comm, inner_vec2_left] at h; linarith
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · ext x j; fin_cases j
    · exact congrFun (hf₀.1 rfl) x
    · exact congrFun (hf₁.1 rfl) x
  · obtain ⟨p₀, hp₀, hvp₀⟩ := hf₀.2 hk_pos
    obtain ⟨p₁, hp₁, hvp₁⟩ := hf₁.2 hk_pos
    let r : Vec2 → Vec2 := fun x ↦ vec2 (p₀ x) (p₁ x)
    have hr_int := hint r (fun _ ↦ mem_physicalBDMSpace_iff.mpr ⟨hp₀, hp₁⟩) (by omega)
    let g : Vec2 → ℝ := fun x ↦ x 0 * (p₀ x) ^ 2 + x 1 * (p₁ x) ^ 2
    simp_rw [show ∀ x : Vec2, ⟪v x, r x⟫_ℝ = g x from fun x ↦ by
      rw [real_inner_comm, inner_vec2_left, hvp₀ x, hvp₁ x]; simp only [g]; ring] at hr_int
    have hg_cont : Continuous g := ((EuclideanSpace.proj (0 : Fin 2)).continuous.mul
        ((contDiff_of_mem_polyFunSubmodule hp₀).continuous.pow 2)).add
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.mul
        ((contDiff_of_mem_polyFunSubmodule hp₁).continuous.pow 2))
    have hg_eqOn := eqOn_zero_refOpenPolyhedron_of_setIntegral_eq_zero hg_cont
      (fun x hx ↦ by
        obtain ⟨hx0, hx1, _⟩ := (mem_refOpenPolyhedron_iff x).mp hx
        exact add_nonneg (mul_nonneg hx0.le (sq_nonneg _)) (mul_nonneg hx1.le (sq_nonneg _))) hr_int
    have hp₀_zero : p₀ = 0 := polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne hp₀ fun x hx ↦
      sq_eq_zero_iff.mp <| by
        obtain ⟨hx0, hx1, _⟩ := (mem_refOpenPolyhedron_iff x).mp hx
        have hgx : x 0 * (p₀ x) ^ 2 + x 1 * (p₁ x) ^ 2 = 0 := hg_eqOn hx
        nlinarith [sq_nonneg (p₀ x), sq_nonneg (p₁ x)]
    have hp₁_zero : p₁ = 0 := polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne hp₁ fun x hx ↦
      sq_eq_zero_iff.mp <| by
        obtain ⟨hx0, hx1, _⟩ := (mem_refOpenPolyhedron_iff x).mp hx
        have hgx : x 0 * (p₀ x) ^ 2 + x 1 * (p₁ x) ^ 2 = 0 := hg_eqOn hx
        nlinarith [sq_nonneg (p₀ x), sq_nonneg (p₁ x)]
    ext x j; fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hvp₀ x, hp₀_zero, Pi.zero_apply, mul_zero, Pi.zero_apply, PiLp.zero_apply]
    · rw [hvp₁ x, hp₁_zero, Pi.zero_apply, mul_zero, Pi.zero_apply, PiLp.zero_apply]

end BrezziFortinUnisolvency

/-! ### 3. Reference Trace Inverse, $W^{1, 2}$ Facet Trace, and Brezzi–Fortin Dual Test Bounds -/

section TraceInverseAndDualBounds

private def refTr (i : Fin 3) :
    TauCeti.W1p volume refOpenPolyhedron 2 →L[ℝ]
      Lp ℝ 2 ((μHE[finrank ℝ Vec2 - 1] : Measure Vec2).restrict
        (TauCeti.polyhedronFacet refNormal refOffset i)) :=
  TauCeti.W1p.polyhedronFacetTrace (p := 2) (by simp) isBounded_refOpenPolyhedron i

private lemma refTr_eq (i : Fin 3) :
    refTr i = (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by simp) isBounded_refOpenPolyhedron i :
      TauCeti.W1p volume refOpenPolyhedron 2 →L[ℝ] _) := rfl

attribute [irreducible] refTr

private lemma exists_pos_norm_le_of_injective {V X Y : Type*}
    [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup X] [NormedSpace ℝ X] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J : V →ₗ[ℝ] X) (hJ : Function.Injective J) (A : V →ₗ[ℝ] Y) :
    ∃ C > 0, ∀ v : V, ‖A v‖ ≤ C * ‖J v‖ := by
  let e : (Fin (finrank ℝ V) → ℝ) ≃ₗ[ℝ] V := (Module.finBasis ℝ V).equivFun.symm
  obtain ⟨c, _, hc_anti⟩ := (J.comp e.toLinearMap).exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr (hJ.comp e.injective))
  obtain ⟨M, hM_pos, hM_bound⟩ := (A.comp e.toLinearMap).toContinuousLinearMap.bound
  refine ⟨M * (c : ℝ) + 1, by positivity, fun v ↦ ?_⟩
  let w := e.symm v
  have hew : e w = v := e.apply_symm_apply v
  have h1 : ‖A v‖ ≤ M * ‖w‖ := by simpa [hew] using hM_bound w
  have h2 : ‖w‖ ≤ (c : ℝ) * ‖J v‖ := by
    simpa [hew, dist_zero_right, map_zero] using hc_anti.le_mul_dist w 0
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 hM_pos.le)).trans
    (by nlinarith [norm_nonneg (J v), hM_pos.le, c.coe_nonneg])

private lemma norm_l2_real_sq {μ : Measure Vec2} (f : Lp ℝ 2 μ) : ‖f‖ ^ 2 = ∫ x, (f x) ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [sq])

private lemma norm_l2_vec2_sq {μ : Measure Vec2} (f : Lp Vec2 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  exact integral_congr_ae (Eventually.of_forall fun x ↦ real_inner_self_eq_norm_sq (f x))

private def rtToL2LM (k : ℕ) :
    physicalRTSpace k →ₗ[ℝ] Lp Vec2 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) where
  toFun v := (memLp_refOpen (contDiff_of_mem_physicalRTSpace v.2).continuous).toLp v.1
  map_add' _ _ := MemLp.toLp_add _ _
  map_smul' c _ := MemLp.toLp_const_smul c _

private lemma rtToL2LM_ae (k : ℕ) (v : physicalRTSpace k) :
    (rtToL2LM k v : Vec2 → Vec2) =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)] v.1 :=
  (memLp_refOpen (contDiff_of_mem_physicalRTSpace v.2).continuous).coeFn_toLp

private lemma norm_rtToL2LM_sq (k : ℕ) (v : physicalRTSpace k) :
    ‖rtToL2LM k v‖ ^ 2 = ∫ x in (refOpenPolyhedron : Set Vec2), ‖v.1 x‖ ^ 2 := by
  rw [norm_l2_vec2_sq]; refine integral_congr_ae ?_
  filter_upwards [rtToL2LM_ae k v] with x hx; rw [hx]

private lemma rtToL2LM_injective (k : ℕ) : Function.Injective (rtToL2LM k) := by
  intro v₁ v₂ hEq
  have hae : v₁.1 =ᵐ[volume.restrict (refOpenPolyhedron : Set Vec2)] v₂.1 :=
    (rtToL2LM_ae k v₁).symm.trans (hEq ▸ rtToL2LM_ae k v₂)
  have heqOn := Measure.eqOn_open_of_ae_eq hae refOpenPolyhedron.isOpen
    (contDiff_of_mem_physicalRTSpace v₁.2).continuous.continuousOn
    (contDiff_of_mem_physicalRTSpace v₂.2).continuous.continuousOn
  rcases mem_physicalBDMSpace_iff.mp
      (physicalRTSpace_le_physicalBDMSpace_succ k (v₁ - v₂).2) with ⟨h0, h1⟩
  have hint_ne : (interior (refOpenPolyhedron : Set Vec2)).Nonempty := by
    rw [refOpenPolyhedron.isOpen.interior_eq]; exact nonempty_refOpenPolyhedron
  have hc0 := polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne h0 fun x hx ↦ by
    change v₁.1 x 0 - v₂.1 x 0 = 0; rw [heqOn hx, sub_self]
  have hc1 := polyFunSubmodule_eq_zero_of_eqOn_zero hint_ne h1 fun x hx ↦ by
    change v₁.1 x 1 - v₂.1 x 1 = 0; rw [heqOn hx, sub_self]
  apply Subtype.ext; ext x j; fin_cases j
  · exact sub_eq_zero.mp (congrFun hc0 x)
  · exact sub_eq_zero.mp (congrFun hc1 x)

private def rtNormalTraceLpLM (k : ℕ) (i : Fin 3) :
    physicalRTSpace k →ₗ[ℝ] Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (refFacet i)) where
  toFun v := (memLp_of_continuous (μHE[1] : Measure Vec2) (measurableSet_refFacet i)
    (isBounded_refFacet i) 2 (Continuous.inner (𝕜 := ℝ)
      (contDiff_of_mem_physicalRTSpace v.2).continuous
      (continuous_const (y := refNormal i)))).toLp (fun y ↦ ⟪v.1 y, refNormal i⟫_ℝ)
  map_add' v₁ v₂ :=
    (MemLp.toLp_congr _ _ (Eventually.of_forall fun y ↦ inner_add_left (v₁.1 y) (v₂.1 y) _)).trans
      (MemLp.toLp_add _ _)
  map_smul' c v := by
    simp only [RingHom.id_apply]
    exact (MemLp.toLp_congr _ _ (Eventually.of_forall fun y ↦
      real_inner_smul_left (v.1 y) _ c)).trans (MemLp.toLp_const_smul c _)

private lemma rtNormalTraceLpLM_ae (k : ℕ) (i : Fin 3) (v : physicalRTSpace k) :
    ∀ᵐ y ∂(μHE[1] : Measure Vec2).restrict (refFacet i),
      rtNormalTraceLpLM k i v y = ⟪v.1 y, refNormal i⟫_ℝ :=
  (memLp_of_continuous (μHE[1] : Measure Vec2) (measurableSet_refFacet i) (isBounded_refFacet i) 2
    (Continuous.inner (𝕜 := ℝ) (contDiff_of_mem_physicalRTSpace v.2).continuous
      (continuous_const (y := refNormal i)))).coeFn_toLp

private lemma norm_rtNormalTraceLpLM_sq (k : ℕ) (i : Fin 3) (v : physicalRTSpace k) :
    ‖rtNormalTraceLpLM k i v‖ ^ 2 =
      ∫ y in refFacet i, ⟪v.1 y, refNormal i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) := by
  rw [norm_l2_real_sq]; refine integral_congr_ae ?_
  filter_upwards [rtNormalTraceLpLM_ae k i v] with y hy; rw [hy]

/-- **Reference scalar polynomial trace inverse bound** (`\label{thm:ss-ref-rt-trace-dual}` (i)). -/
theorem exists_ref_poly_trace_bound (k : ℕ) :
    ∃ C > 0, ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
      ∫ y in refFacet i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2) ≤
        C ^ 2 * ∫ x in (refOpenPolyhedron : Set Vec2), (q x) ^ 2 := by
  have : FiniteDimensional ℝ (Module.polyFunSubmodule Vec2 k) := by
    rw [polyFunSubmodule_vec2_eq_totalDegreePolySubmodule]; infer_instance
  let J := (TauCeti.Wkp.valueL (mu := volume) (Omega := refOpenPolyhedron) (p := 2)
    0).toLinearMap.comp (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 0 k)
  have hJ_inj : Function.Injective J := fun q₁ q₂ h ↦
    value_polyFunToWkpLM_injective isBounded_refOpenPolyhedron nonempty_refOpenPolyhedron 0 k
      (by dsimp only; rw [← TauCeti.Wkp.valueL_apply, ← TauCeti.Wkp.valueL_apply]; exact h)
  let hmq (i : Fin 3) (qs : Module.polyFunSubmodule Vec2 k) :=
    memLp_of_continuous (μHE[1] : Measure Vec2) (measurableSet_refFacet i) (isBounded_refFacet i) 2
      (contDiff_of_mem_polyFunSubmodule qs.2).continuous
  let A_i (i : Fin 3) : Module.polyFunSubmodule Vec2 k →ₗ[ℝ]
      Lp ℝ 2 ((μHE[1] : Measure Vec2).restrict (refFacet i)) :=
    { toFun := fun qs ↦ (hmq i qs).toLp qs.1
      map_add' := fun _ _ ↦ MemLp.toLp_add _ _
      map_smul' := fun c _ ↦ MemLp.toLp_const_smul c _ }
  obtain ⟨C, hC, hbound⟩ := exists_pos_norm_le_of_injective J hJ_inj (LinearMap.pi A_i)
  refine ⟨C, hC, fun i q hq ↦ ?_⟩
  let qs : Module.polyFunSubmodule Vec2 k := ⟨q, hq⟩
  have hi : ‖A_i i qs‖ ≤ C * ‖J qs‖ := by
    simpa only [LinearMap.pi_apply] using
      (norm_le_pi_norm (LinearMap.pi A_i qs) i).trans (hbound qs)
  have hnn : 0 ≤ C * ‖J qs‖ := by positivity
  have hsq := sq_le_sq' (by linarith [norm_nonneg (A_i i qs)]) hi
  have hlhs : ‖A_i i qs‖ ^ 2 = ∫ y in refFacet i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2) := by
    rw [norm_l2_real_sq]; refine integral_congr_ae ?_
    filter_upwards [(hmq i qs).coeFn_toLp] with y hy; exact congrArg (· ^ 2) hy
  have hrhs : ‖J qs‖ ^ 2 = ∫ x in (refOpenPolyhedron : Set Vec2), (q x) ^ 2 := by
    have hJqs : J qs = TauCeti.Wkp.value 0
        (polyFunToWkpLM refOpenPolyhedron isBounded_refOpenPolyhedron 0 k qs) :=
      TauCeti.Wkp.valueL_apply 0 _
    rw [hJqs, norm_l2_real_sq]; refine integral_congr_ae ?_
    filter_upwards [value_polyFunToWkpLM_ae refOpenPolyhedron isBounded_refOpenPolyhedron 0 k qs]
      with x hx; exact congrArg (· ^ 2) hx
  rwa [hlhs, mul_pow, hrhs] at hsq

/-- **Reference $\mathrm{RT}_k$ normal-trace inverse bound**
(`\label{thm:ss-ref-rt-trace-dual}` (i)). -/
theorem exists_ref_rt_normal_trace_bound (k : ℕ) :
    ∃ C > 0, ∀ (i : Fin 3) (v : Vec2 → Vec2), v ∈ physicalRTSpace k →
      ∫ y in refFacet i, ⟪v y, refNormal i⟫_ℝ ^ 2 ∂(μHE[1] : Measure Vec2) ≤
        C ^ 2 * ∫ x in (refOpenPolyhedron : Set Vec2), ‖v x‖ ^ 2 := by
  obtain ⟨C, hC, hbound⟩ := exists_pos_norm_le_of_injective (rtToL2LM k) (rtToL2LM_injective k)
    (LinearMap.pi (rtNormalTraceLpLM k))
  refine ⟨C, hC, fun i v hv ↦ ?_⟩
  let vs : physicalRTSpace k := ⟨v, hv⟩
  have hi : ‖rtNormalTraceLpLM k i vs‖ ≤ C * ‖rtToL2LM k vs‖ := by
    simpa only [LinearMap.pi_apply] using
      (norm_le_pi_norm (LinearMap.pi (rtNormalTraceLpLM k) vs) i).trans (hbound vs)
  have hnn : 0 ≤ C * ‖rtToL2LM k vs‖ := by positivity
  have hsq := sq_le_sq' (by linarith [norm_nonneg (rtNormalTraceLpLM k i vs)]) hi
  rwa [norm_rtNormalTraceLpLM_sq, mul_pow, norm_rtToL2LM_sq] at hsq

/-- **Reference $W^{1, 2}$ facet trace bound** (`\label{thm:ss-ref-rt-trace-dual}` (ii)). -/
theorem exists_ref_w12_facet_trace_bound :
    ∃ C > 0, ∀ (i : Fin 3) (w : TauCeti.W1p volume refOpenPolyhedron 2),
      Real.sqrt (∫ y in refFacet i,
        (TauCeti.W1p.polyhedronFacetTrace (p := 2) (by simp) isBounded_refOpenPolyhedron i w y) ^ 2
          ∂(μHE[1] : Measure Vec2)) ≤
        C * (‖TauCeti.W1p.value w‖ + ‖TauCeti.W1p.gradient w‖) := by
  let C : ℝ := (∑ j : Fin 3, ‖refTr j‖) + 1
  have hC : 0 < C :=
    add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) zero_lt_one
  refine ⟨C, hC, fun i w ↦ ?_⟩
  simp_rw [← refTr_eq i]
  have hnorm_sq : ‖refTr i w‖ ^ 2 =
      ∫ y in refFacet i, (refTr i w y) ^ 2 ∂(μHE[1] : Measure Vec2) := by
    rw [norm_l2_real_sq, setIntegral_polyhedronFacet_eq_refFacet i]
  rw [← hnorm_sq, Real.sqrt_sq (norm_nonneg _)]
  have hi_le : ‖refTr i‖ ≤ C := by
    linarith [Finset.single_le_sum (fun j _ ↦ norm_nonneg (refTr j)) (Finset.mem_univ i)]
  exact ((refTr i).le_opNorm w).trans <| (mul_le_mul_of_nonneg_right hi_le (norm_nonneg w)).trans
    (mul_le_mul_of_nonneg_left (TauCeti.W1p.norm_le_norm_value_add_norm_gradient w) hC.le)

private def bdmToL2LM (d : ℕ) :
    physicalBDMSpace d →ₗ[ℝ] Lp Vec2 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
  (rtToL2LM d).comp (Submodule.inclusion (physicalBDMSpace_le_physicalRTSpace d))

private lemma bdmToL2LM_ae (d : ℕ) (r : physicalBDMSpace d) :
    ∀ᵐ x ∂volume.restrict (refOpenPolyhedron : Set Vec2), bdmToL2LM d r x = r.1 x :=
  rtToL2LM_ae d ⟨r.1, physicalBDMSpace_le_physicalRTSpace d r.2⟩

private def bdmLpSubmodule (d : ℕ) :
    Submodule ℝ (Lp Vec2 2 (volume.restrict (refOpenPolyhedron : Set Vec2))) :=
  LinearMap.range (bdmToL2LM d)

private instance instCompleteSpaceBdmLpSubmodule (d : ℕ) : CompleteSpace (bdmLpSubmodule d) := by
  have : FiniteDimensional ℝ (bdmLpSubmodule d) := LinearMap.finiteDimensional_range (bdmToL2LM d)
  exact FiniteDimensional.completeSpace ℝ (bdmLpSubmodule d)

/-- **Reference Brezzi–Fortin interior and edge dual test bound**
(`\label{thm:ss-ref-rt-trace-dual}` (iii)). -/
theorem exists_ref_brezziFortin_dual_bound (k : ℕ) :
    ∃ C > 0, ∀ (v : Vec2 → Vec2), v ∈ physicalRTSpace k →
      ∀ (M : Fin 3 → ℝ) (M_int : ℝ),
        (∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
          |∫ y in refFacet i, ⟪v y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2)| ≤
            M i * Real.sqrt (∫ y in refFacet i, (q y) ^ 2 ∂(μHE[1] : Measure Vec2))) →
        (1 ≤ k → ∀ (r : Vec2 → Vec2), r ∈ physicalBDMSpace (k - 1) →
          |∫ x in (refOpenPolyhedron : Set Vec2), ⟪v x, r x⟫_ℝ| ≤
            M_int * Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2), ‖r x‖ ^ 2)) →
        Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2), ‖v x‖ ^ 2) ≤
          C * ((∑ i : Fin 3, M i) + if 1 ≤ k then M_int else 0) := by
  let projBDM := (bdmLpSubmodule (k - 1)).starProjection
  let intComponentLM : physicalRTSpace k →ₗ[ℝ]
      Lp Vec2 2 (volume.restrict (refOpenPolyhedron : Set Vec2)) :=
    if 1 ≤ k then projBDM.toLinearMap.comp (rtToL2LM k) else 0
  let J := LinearMap.prod (LinearMap.pi (rtNormalTraceLpLM k)) intComponentLM
  have hJ_inj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro vs hvs; have hvs_eq : J vs = 0 := LinearMap.mem_ker.mp hvs
    have hedge_vs : ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 k →
        ∫ y in refFacet i, ⟪vs.1 y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) = 0 := by
      intro i q _; have hi0 : rtNormalTraceLpLM k i vs = 0 := congrFun (congrArg Prod.fst hvs_eq) i
      have hi0_ae := congrArg (fun f : Lp ℝ 2 _ ↦ (f : Vec2 → ℝ)) hi0
      refine integral_eq_zero_of_ae ?_
      filter_upwards [rtNormalTraceLpLM_ae k i vs,
        Lp.coeFn_zero ℝ 2 ((μHE[1] : Measure Vec2).restrict (refFacet i))] with y hy hz0
      have hy0 : (rtNormalTraceLpLM k i vs : Vec2 → ℝ) y = 0 :=
        (congrFun hi0_ae y).trans (hz0.trans (Pi.zero_apply y))
      change ⟪vs.1 y, refNormal i⟫_ℝ * q y = 0; rw [← hy, hy0, zero_mul]
    have hint_vs : ∀ r : Vec2 → Vec2, (1 ≤ k → r ∈ physicalBDMSpace (k - 1)) →
        (k = 0 → r = 0) → ∫ x in (refOpenPolyhedron : Set Vec2), ⟪vs.1 x, r x⟫_ℝ = 0 := by
      intro r hr1 hr0; rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
      · rw [hr0 hk0]; simp
      · have hproj0 : projBDM (rtToL2LM k vs) = 0 := by
          have hsnd := congrArg Prod.snd hvs_eq
          dsimp only [J, LinearMap.prod_apply, intComponentLM] at hsnd
          rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hk_pos (by omega))] at hsnd
          exact hsnd
        have horth := Submodule.starProjection_inner_eq_zero (K := bdmLpSubmodule (k - 1))
          (rtToL2LM k vs) (bdmToL2LM (k - 1) ⟨r, hr1 hk_pos⟩) ⟨⟨r, hr1 hk_pos⟩, rfl⟩
        rw [hproj0, sub_zero, L2.inner_def] at horth; rw [← horth]; refine integral_congr_ae ?_
        filter_upwards [rtToL2LM_ae k vs, bdmToL2LM_ae (k - 1) ⟨r, hr1 hk_pos⟩] with x hxv hxr
        rw [hxv, hxr]
    exact Subtype.ext (eq_zero_of_ref_rt_moments_eq_zero vs.2 hedge_vs hint_vs)
  obtain ⟨C, hC, hbound⟩ := exists_pos_norm_le_of_injective J hJ_inj (rtToL2LM k)
  refine ⟨C, hC, fun v hv M M_int hM_edge hM_int ↦ ?_⟩
  let vs : physicalRTSpace k := ⟨v, hv⟩
  have hS_edge : ∀ i : Fin 3, ‖rtNormalTraceLpLM k i vs‖ ≤ M i := fun i ↦ by
    have h1_mem : (fun _ : Vec2 ↦ (1 : ℝ)) ∈ Module.polyFunSubmodule Vec2 k := by
      simpa using monomial_vec2_mem_polyFunSubmodule (k := k) (a := 0) (b := 0) (by omega)
    have hM_nn : 0 ≤ M i := nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM_edge i _ h1_mem))
      (by rw [Real.sqrt_pos, one_pow, setIntegral_const, smul_eq_mul, mul_one]
          exact euclideanHausdorffMeasure_refFacet_pos i)
    obtain ⟨q_i, hq_i, hagree⟩ :=
      exists_mem_polyFunSubmodule_inner_normal_of_mem_physicalRTSpace hv (refNormal i) (refOffset i)
    have htest := hM_edge i q_i hq_i
    have hq_sq : ∫ y in refFacet i, (q_i y) ^ 2 ∂(μHE[1] : Measure Vec2) =
        ‖rtNormalTraceLpLM k i vs‖ ^ 2 := by
      rw [norm_rtNormalTraceLpLM_sq]
      exact setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [hagree y hy.2]
    have hq_prod : ∫ y in refFacet i, ⟪v y, refNormal i⟫_ℝ * q_i y ∂(μHE[1] : Measure Vec2) =
        ‖rtNormalTraceLpLM k i vs‖ ^ 2 := by
      rw [norm_rtNormalTraceLpLM_sq]
      exact setIntegral_congr_fun (measurableSet_refFacet i) fun y hy ↦ by rw [← hagree y hy.2, sq]
    rw [hq_prod, abs_of_nonneg (sq_nonneg _), hq_sq, Real.sqrt_sq (norm_nonneg _)] at htest
    rcases (norm_nonneg (rtNormalTraceLpLM k i vs)).eq_or_lt with h0 | hpos <;> nlinarith
  have hS_int : ‖intComponentLM vs‖ ≤ if 1 ≤ k then M_int else 0 := by
    by_cases hk : 1 ≤ k
    · simp only [intComponentLM, hk, ↓reduceIte, LinearMap.comp_apply,
        ContinuousLinearMap.coe_coe]
      have hMint_nn : 0 ≤ M_int := by
        let r1 : Vec2 → Vec2 := fun _ ↦ vec2 1 0
        have hr1_mem : r1 ∈ physicalBDMSpace (k - 1) := mem_physicalBDMSpace_iff.mpr
          ⟨by simpa [r1] using monomial_vec2_mem_polyFunSubmodule (a := 0) (b := 0) (by omega),
           Submodule.zero_mem _⟩
        have hvol_pos : 0 < volume.real (refOpenPolyhedron : Set Vec2) := by
          rw [Measure.real, ENNReal.toReal_pos_iff]
          exact ⟨refOpenPolyhedron.isOpen.measure_pos volume nonempty_refOpenPolyhedron,
            lt_of_le_of_lt (measure_mono subset_closure)
              isBounded_refOpenPolyhedron.isCompact_closure.measure_lt_top⟩
        have hpos : 0 < Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2), ‖r1 x‖ ^ 2) := by
          simp_rw [show ∀ x : Vec2, ‖r1 x‖ ^ 2 = 1 from fun _ ↦ by simp [r1]]
          rw [Real.sqrt_pos, setIntegral_const, smul_eq_mul, mul_one]; exact hvol_pos
        exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hM_int hk r1 hr1_mem)) hpos
      let p_vec := projBDM (rtToL2LM k vs)
      have hp_mem : p_vec ∈ bdmLpSubmodule (k - 1) :=
        Submodule.starProjection_apply_mem (bdmLpSubmodule (k - 1)) (rtToL2LM k vs)
      obtain ⟨r_sub, hr_eq⟩ := Submodule.starProjection_apply_mem (bdmLpSubmodule (k - 1))
        (rtToL2LM k vs)
      have htest := hM_int hk r_sub.1 r_sub.2
      have hr_eq_ae := congrArg (fun f : Lp Vec2 2 _ ↦ (f : Vec2 → Vec2)) hr_eq
      have hr_norm_sq : ∫ x in (refOpenPolyhedron : Set Vec2), ‖r_sub.1 x‖ ^ 2 = ‖p_vec‖ ^ 2 := by
        rw [norm_l2_vec2_sq]; refine integral_congr_ae ?_
        filter_upwards [bdmToL2LM_ae (k - 1) r_sub] with x hx
        rw [← hx, congrFun hr_eq_ae x]
      have hr_inner : ∫ x in (refOpenPolyhedron : Set Vec2), ⟪v x, r_sub.1 x⟫_ℝ = ‖p_vec‖ ^ 2 := by
        have horth := Submodule.starProjection_inner_eq_zero (K := bdmLpSubmodule (k - 1))
          (rtToL2LM k vs) p_vec hp_mem
        rw [inner_sub_left, sub_eq_zero, real_inner_self_eq_norm_sq, L2.inner_def] at horth
        rw [← horth]; change _ = ∫ x in _, ⟪rtToL2LM k vs x, p_vec x⟫_ℝ
        refine integral_congr_ae ?_
        filter_upwards [rtToL2LM_ae k vs, bdmToL2LM_ae (k - 1) r_sub] with x hxv hxr
        rw [hxv, ← congrFun hr_eq_ae x, hxr]
      rw [hr_inner, abs_of_nonneg (sq_nonneg _), hr_norm_sq, Real.sqrt_sq (norm_nonneg _)] at htest
      rcases (norm_nonneg p_vec).eq_or_lt with h0 | hpos <;> nlinarith
    · simp [intComponentLM, hk]
  have h1_nn : 0 ≤ ∑ i : Fin 3, M i :=
    Finset.sum_nonneg fun i _ ↦ (norm_nonneg _).trans (hS_edge i)
  have hpi_le : ‖LinearMap.pi (rtNormalTraceLpLM k) vs‖ ≤ ∑ i : Fin 3, M i :=
    (pi_norm_le_iff_of_nonneg h1_nn).mpr fun i ↦ (hS_edge i).trans
      (Finset.single_le_sum (fun j _ ↦ (norm_nonneg _).trans (hS_edge j)) (Finset.mem_univ i))
  have hJ_le : ‖J vs‖ ≤ (∑ i : Fin 3, M i) + if 1 ≤ k then M_int else 0 := by
    change max ‖LinearMap.pi (rtNormalTraceLpLM k) vs‖ ‖intComponentLM vs‖ ≤ _
    exact max_le (by linarith [(norm_nonneg _).trans hS_int]) (by linarith)
  rw [show Real.sqrt (∫ x in (refOpenPolyhedron : Set Vec2), ‖v x‖ ^ 2) = ‖rtToL2LM k vs‖ by
    rw [← norm_rtToL2LM_sq k vs, Real.sqrt_sq (norm_nonneg _)]]
  exact (hbound vs).trans (mul_le_mul_of_nonneg_left hJ_le hC.le)

end TraceInverseAndDualBounds

/-! ### 4. Hypothesis-Necessity Witness for Interior Moments in $\mathrm{RT}_1$ -/

section Witnesses

/-- **Interior-moment necessity witness in `physicalRTSpace 1`**: there exists a nonzero vector
field `v ∈ physicalRTSpace 1` whose normal component `⟪v y, refNormal i⟫_ℝ` vanishes identically on
all three edges `refFacet i` (`i : Fin 3`), showing that interior `physicalBDMSpace (k - 1)`
moments cannot be omitted when `1 ≤ k`. -/
theorem exists_mem_physicalRTSpace_one_edge_moments_zero_ne_zero :
    ∃ v ∈ physicalRTSpace 1, v ≠ 0 ∧ (∀ (i : Fin 3), ∀ y ∈ refFacet i, ⟪v y, refNormal i⟫_ℝ = 0) ∧
      ∀ (i : Fin 3) (q : Vec2 → ℝ), q ∈ Module.polyFunSubmodule Vec2 1 →
        ∫ y in refFacet i, ⟪v y, refNormal i⟫_ℝ * q y ∂(μHE[1] : Measure Vec2) = 0 := by
  let p : Vec2 → Vec2 := fun x ↦ vec2 (-x 0) (x 1)
  let q : Vec2 → ℝ := fun x ↦ x 0 - x 1
  let v : Vec2 → Vec2 := fun x ↦ p x + q x • x
  have hx0_mem : (fun x : Vec2 ↦ x 0) ∈ Module.polyFunSubmodule Vec2 1 := by
    simpa using monomial_vec2_mem_polyFunSubmodule (k := 1) (a := 1) (b := 0) le_rfl
  have hx1_mem : (fun x : Vec2 ↦ x 1) ∈ Module.polyFunSubmodule Vec2 1 := by
    simpa using monomial_vec2_mem_polyFunSubmodule (k := 1) (a := 0) (b := 1) le_rfl
  have hv_mem : v ∈ physicalRTSpace 1 := mem_physicalRTSpace_iff_polyFunSubmodule.mpr
    ⟨p, mem_physicalBDMSpace_iff.mpr ⟨Submodule.neg_mem _ hx0_mem, hx1_mem⟩,
     q, Submodule.sub_mem _ hx0_mem hx1_mem, fun _ ↦ rfl⟩
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have hx := congrArg (fun u : Vec2 → Vec2 ↦ u (vec2 (1 / 4) (1 / 4)) 0) h0
    simp only [v, p, q, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one,
      Pi.zero_apply, PiLp.zero_apply] at hx; norm_num at hx
  have hedge_pt : ∀ (i : Fin 3), ∀ y ∈ refFacet i, ⟪v y, refNormal i⟫_ℝ = 0 := fun i y hy ↦ by
    fin_cases i
    · obtain ⟨_, _, hsum⟩ := (mem_refFacet_zero_iff y).mp hy
      simp only [Fin.zero_eta, refNormal_zero, inner_eq_coord_sum, v, p, q, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, vec2_zero, vec2_one]
      linear_combination (y 0 - y 1) * (1 / Real.sqrt 2) * hsum
    · simp [Fin.mk_one, refNormal_one, inner_eq_coord_sum, v, p, q,
        ((mem_refFacet_one_iff y).mp hy).1]
    · simp [Fin.reduceFinMk, refNormal_two, inner_eq_coord_sum, v, p, q,
        ((mem_refFacet_two_iff y).mp hy).2]
  exact ⟨v, hv_mem, hv_ne, hedge_pt, fun i g _ ↦
    setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ by rw [hedge_pt i y hy, zero_mul]⟩

end Witnesses

end FiniteElement.SimplicialSobolev

end
