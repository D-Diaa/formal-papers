module

public import PaperLib.Geometry.DiscreteConformal.EquilateralPolyhedralSurface
public import PaperLib.Analysis.Complex.RiemannSurfaceAutomorphism.Orientation

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Surface Orientation Compatibility and Conjugate Polyhedral Metrics

This module establishes the homological and pointwise local orientation API for marked Euclidean
polyhedral metrics and geodesic triangulations, proves orientation preservation along Euclidean
similarity and marked isometry homeomorphisms, exhibits multi-vertex orientation-compatible
equilateral triangulations across positive, zero, and negative Euler characteristics, and constructs
the orientation-reversed conjugate polyhedral metric and geodesic triangulation separating Delaunay
admissibility from orientation compatibility:

1. **Surface, local, and ribbon-graph orientations**:
   - `DiscreteConformal.PolyhedralMetric.homologicalOrientation`
   - `DiscreteConformal.PolyhedralMetric.localOrientation`
   - `DiscreteConformal.PolyhedralMetric.localOrientation_ne_neg`
   - `DiscreteConformal.GeodesicTriangulation.ribbonOrientation`
   - `DiscreteConformal.GeodesicTriangulation.IsOrientationCompatible`
   - `DiscreteConformal.GeodesicTriangulation.isOrientationCompatible_iff_comap_eq`
   - `DiscreteConformal.GeodesicTriangulation.isOrientationCompatible_iff_degree_eq_one`
2. **Orientation reversal under complex conjugation**:
   - `DiscreteConformal.conjPolyhedralMetric`
   - `DiscreteConformal.localOrientation_conjPolyhedralMetric`
   - `DiscreteConformal.conjGeodesicTriangulation`
   - `DiscreteConformal.not_isOrientationCompatible_conjGeodesicTriangulation`
3. **Orientation preservation along flat similarities and marked isometries**:
   - `DiscreteConformal.localOrientation_map_of_flat_similarity`
   - `DiscreteConformal.PolyhedralMetric.localOrientation_scale`
   - `DiscreteConformal.localOrientation_map_of_flat_smul`
   - `DiscreteConformal.GeodesicTriangulation.isOrientationCompatible_of_flat_smul`
   - `DiscreteConformal.IsMarkedIsometric.localOrientation_eq`
   - `DiscreteConformal.not_isMarkedIsometric_conjPolyhedralMetric_scale`
4. **Concrete orientation-compatible triangulation producers and separating witnesses**:
   - `DiscreteConformal.isOrientationCompatible_equilateralGeodesicTriangulation`
   - `DiscreteConformal.isOrientationCompatible_tetraGeodesicTriangulation`
   - `DiscreteConformal.isOrientationCompatible_torusGeodesicTriangulation`
   - `DiscreteConformal.isOrientationCompatible_genusTwoGeodesicTriangulation`
   - `DiscreteConformal.tetra_conjGeodesicTriangulation_not_isOrientationCompatible`

## Main declarations

- `DiscreteConformal.PolyhedralMetric.homologicalOrientation`
- `DiscreteConformal.PolyhedralMetric.localOrientation`
- `DiscreteConformal.GeodesicTriangulation.ribbonOrientation`
- `DiscreteConformal.GeodesicTriangulation.IsOrientationCompatible`
- `PaperLib.DiscreteConformal.IsOrientationPreserving`
- `DiscreteConformal.conjPolyhedralMetric`
- `DiscreteConformal.localOrientation_conjPolyhedralMetric`
- `DiscreteConformal.conjGeodesicTriangulation`
- `DiscreteConformal.not_isOrientationCompatible_conjGeodesicTriangulation`
- `DiscreteConformal.localOrientation_map_of_flat_similarity`
- `DiscreteConformal.PolyhedralMetric.localOrientation_scale`
- `DiscreteConformal.localOrientation_map_of_flat_smul`
- `DiscreteConformal.GeodesicTriangulation.isOrientationCompatible_of_flat_smul`
- `DiscreteConformal.IsMarkedIsometric.localOrientation_eq`
- `DiscreteConformal.not_isMarkedIsometric_conjPolyhedralMetric_scale`
- `DiscreteConformal.isOrientationCompatible_equilateralGeodesicTriangulation`
- `DiscreteConformal.isOrientationCompatible_tetraGeodesicTriangulation`
- `DiscreteConformal.isOrientationCompatible_torusGeodesicTriangulation`
- `DiscreteConformal.isOrientationCompatible_genusTwoGeodesicTriangulation`
- `DiscreteConformal.tetra_conjGeodesicTriangulation_not_isOrientationCompatible`
-/

public section

noncomputable section

open Complex Filter Real Set TopologicalSpace Topology ChartedSpace StructureGroupoid
open scoped Manifold ContDiff

namespace DiscreteConformal

open PaperLib.Analysis.Complex PaperLib.Analysis.Complex.RiemannSurface.HomologicalOrientation

/-! ### Part 1: Canonical Homological, Local, and Ribbon-Graph Orientations -/

private lemma homologicalOrientation_apply_ne_neg {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (x : X) :
    RiemannSurface.homologicalOrientation X x ≠
      -(RiemannSurface.homologicalOrientation X x) := by
  intro h
  have hx0 : (RiemannSurface.homologicalOrientation X x).val =
      -((RiemannSurface.homologicalOrientation X x).val) :=
    congrArg Subtype.val h
  have hx : (1 : ℤ) • (RiemannSurface.homologicalOrientation X x).val =
      (-1 : ℤ) • (RiemannSurface.homologicalOrientation X x).val := by
    rw [one_zsmul, neg_one_zsmul]
    exact hx0
  exact absurd ((RiemannSurface.homologicalOrientation X).zsmul_left_injective
    Complex.finrank_real_complex x hx) (by decide)

private lemma comap_homeomorph_eq_iff_forall {X Y : Type} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    (oX : TauCeti.HomologicalOrientation X ℂ 2)
    (oY : TauCeti.HomologicalOrientation Y ℂ 2) (h : X ≃ₜ Y) :
    oY.comap h.isOpenEmbedding = oX ↔
      ∀ x : X, h.isOpenEmbedding.localOrientationEquiv x 2 (oX x) = oY (h x) := by
  rw [DFunLike.ext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [TauCeti.HomologicalOrientation.comap_apply, Equiv.symm_apply_eq, eq_comm]

private lemma comap_homeomorph_eq_iff_degree_eq_one {X Y : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ X] [ChartedSpace ℂ Y]
    (oX : TauCeti.HomologicalOrientation X ℂ 2)
    (oY : TauCeti.HomologicalOrientation Y ℂ 2) (h : X ≃ₜ Y) :
    oY.comap h.isOpenEmbedding = oX ↔
      oX.degree oY Complex.finrank_real_complex ⟨h, h.continuous⟩ = 1 :=
  comap_eq_iff_degree_eq_one oX oY Complex.finrank_real_complex h

private lemma localOrientationEquiv_homeomorph_refl {X : Type} [TopologicalSpace X] [T1Space X]
    (x : X) (z : TauCeti.LocalOrientation X x 2) :
    (Homeomorph.refl X).isOpenEmbedding.localOrientationEquiv x 2 z = z := by
  have hid : ∀ (f : X → X) (hf : f = id) (hemb : IsOpenEmbedding f),
      HEq (hemb.localOrientationEquiv x 2 z) z := by
    rintro _ rfl hemb
    rw [Subsingleton.elim hemb IsOpenEmbedding.id, IsOpenEmbedding.localOrientationEquiv_id]
    rfl
  exact eq_of_heq (hid (Homeomorph.refl X) rfl (Homeomorph.refl X).isOpenEmbedding)

/-- Canonical homological orientation of a Hausdorff marked polyhedral metric `g`, induced by its
underlying Riemann surface atlas `g.chartedSpace`. -/
def PolyhedralMetric.homologicalOrientation {S : Type} [TopologicalSpace S] [T2Space S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) :
    @TauCeti.HomologicalOrientation S ℂ _ _ _ _ _ g.chartedSpace 2 :=
  @RiemannSurface.homologicalOrientation S _ _ g.chartedSpace g.isManifold

/-- Definitional unfolding of `PolyhedralMetric.homologicalOrientation`. -/
theorem PolyhedralMetric.homologicalOrientation_def {S : Type} [TopologicalSpace S] [T2Space S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) :
    g.homologicalOrientation =
      @RiemannSurface.homologicalOrientation S _ _ g.chartedSpace g.isManifold := by
  rfl

/-- Canonical chart-independent local orientation `TauCeti.LocalOrientation S x 2` at `x : S`
induced by a Hausdorff marked polyhedral metric `g`. -/
def PolyhedralMetric.localOrientation {S : Type} [TopologicalSpace S] [T2Space S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) (x : S) :
    TauCeti.LocalOrientation S x 2 :=
  g.homologicalOrientation x

/-- Definitional unfolding of `PolyhedralMetric.localOrientation`. -/
theorem PolyhedralMetric.localOrientation_def {S : Type} [TopologicalSpace S] [T2Space S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) (x : S) :
    g.localOrientation x = g.homologicalOrientation x := by
  rfl

/-- At every point `x : S`, `g.localOrientation x` is distinct from `-g.localOrientation x`. -/
theorem PolyhedralMetric.localOrientation_ne_neg {S : Type} [TopologicalSpace S] [T2Space S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) (x : S) :
    g.localOrientation x ≠ -g.localOrientation x := by
  exact @homologicalOrientation_apply_ne_neg S _ _ g.chartedSpace g.isManifold x

/-- Canonical ribbon-graph homological orientation on `TauCeti.EquilateralSurface T.G T.hconn`
induced by the cyclic dart order and oriented triangle gluings of `T.G`. -/
def GeodesicTriangulation.ribbonOrientation {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed}
    (T : GeodesicTriangulation g) :
    @TauCeti.HomologicalOrientation (TauCeti.EquilateralSurface T.G T.hconn) ℂ _ _ _ _ _
      (TauCeti.equilateralChartedSpace T.hconn
        (faceDegree_ge_three_of_isTriangulation T.htri)) 2 :=
  let hface := faceDegree_ge_three_of_isTriangulation T.htri
  @RiemannSurface.homologicalOrientation
    (TauCeti.EquilateralSurface T.G T.hconn) _ _
    (TauCeti.equilateralChartedSpace T.hconn hface)
    (TauCeti.equilateralIsManifold T.hconn hface)

/-- Definitional unfolding of `GeodesicTriangulation.ribbonOrientation`. -/
theorem GeodesicTriangulation.ribbonOrientation_def {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed}
    (T : GeodesicTriangulation g) :
    T.ribbonOrientation =
      @RiemannSurface.homologicalOrientation
        (TauCeti.EquilateralSurface T.G T.hconn) _ _
        (TauCeti.equilateralChartedSpace T.hconn
          (faceDegree_ge_three_of_isTriangulation T.htri))
        (TauCeti.equilateralIsManifold T.hconn
          (faceDegree_ge_three_of_isTriangulation T.htri)) := by
  rfl

private lemma t1Space_of_t2Space (X : Type*) [TopologicalSpace X] [T2Space X] : T1Space X :=
  inferInstance

/-- A geodesic triangulation `T` of a marked polyhedral metric `g` is **orientation-compatible** if
its surface homeomorphism `T.surfHomeomorph : EquilateralSurface T.G T.hconn ≃ₜ S` maps the
canonical ribbon-graph local orientation `T.ribbonOrientation x` to `g.localOrientation` at every
point and `T` realizes every open face as an orientation-preserving Euclidean triangle
(`PaperLib.DiscreteConformal.IsFaceOrientationPreserving T`). By
`GeodesicTriangulation.isOrientationCompatible_iff`, these two conditions are equivalent. -/
def GeodesicTriangulation.IsOrientationCompatible {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed}
    (T : GeodesicTriangulation g) : Prop :=
  (have ht2 : T2Space S := T.surfHomeomorph.symm.isEmbedding.t2Space
   have ht1 : T1Space S := T.surfHomeomorph.symm.isEmbedding.t1Space
   ∀ x : TauCeti.EquilateralSurface T.G T.hconn,
     (@IsOpenEmbedding.localOrientationEquiv _ S _ _ ht1
       T.surfHomeomorph T.surfHomeomorph.isOpenEmbedding x 2) (T.ribbonOrientation x) =
       (@PolyhedralMetric.localOrientation S _ ht2 V embed g) (T.surfHomeomorph x)) ∧
    PaperLib.DiscreteConformal.IsFaceOrientationPreserving T

/-- Definitional unfolding of `GeodesicTriangulation.IsOrientationCompatible`. -/
theorem GeodesicTriangulation.isOrientationCompatible_def {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed}
    (T : GeodesicTriangulation g) :
    T.IsOrientationCompatible ↔
      (have ht2 : T2Space S := T.surfHomeomorph.symm.isEmbedding.t2Space
       have ht1 : T1Space S := T.surfHomeomorph.symm.isEmbedding.t1Space
       ∀ x : TauCeti.EquilateralSurface T.G T.hconn,
         (@IsOpenEmbedding.localOrientationEquiv _ S _ _ ht1
           T.surfHomeomorph T.surfHomeomorph.isOpenEmbedding x 2) (T.ribbonOrientation x) =
           (@PolyhedralMetric.localOrientation S _ ht2 V embed g) (T.surfHomeomorph x)) ∧
        PaperLib.DiscreteConformal.IsFaceOrientationPreserving T := by
  rfl

private lemma eventually_eq_affine_of_hasDerivAt_const {F : ℂ → ℂ} {c : ℂ}
    (hev : ∀ᶠ w in 𝓝 (0 : ℂ), HasDerivAt F c w) :
    ∃ z₀ : ℂ, ∀ᶠ w in 𝓝 (0 : ℂ), F w = c * w + z₀ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let H : ℂ → ℂ := fun w ↦ F w - c * w
  have hH_deriv : ∀ w ∈ Metric.ball (0 : ℂ) δ, HasDerivAt H 0 w := fun w hw ↦ by
    rw [show (0 : ℂ) = c - c * 1 by ring]; exact (hball w hw).sub ((hasDerivAt_id w).const_mul c)
  have hH_fderiv : ∀ w ∈ Metric.ball (0 : ℂ) δ, fderivWithin ℂ H (Metric.ball (0 : ℂ) δ) w = 0 :=
    fun w hw ↦ by
      rw [fderivWithin_of_isOpen Metric.isOpen_ball hw, (hH_deriv w hw).hasFDerivAt.fderiv]
      ext; simp
  refine ⟨F 0, Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) hδ) fun w hw ↦ ?_⟩
  have hconst := (convex_ball (0 : ℂ) δ).is_const_of_fderivWithin_eq_zero
    (fun w hw ↦ (hH_deriv w hw).differentiableAt.differentiableWithinAt) hH_fderiv
    hw (Metric.mem_ball_self hδ)
  dsimp only [H] at hconst; change F w = c * w + F 0; linear_combination hconst

private lemma clm_det_comp (A B : ℂ →L[ℝ] ℂ) : (A.comp B).det = A.det * B.det :=
  LinearMap.det_comp (A : ℂ →ₗ[ℝ] ℂ) (B : ℂ →ₗ[ℝ] ℂ)

private lemma det_restrictScalars_mul_pos {c : ℂ} (hc : c ≠ 0) :
    0 < ((c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ : ℂ →L[ℝ] ℂ).det := by
  change 0 < LinearMap.det ((c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ)).restrictScalars ℝ)
  rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_smul, Module.finrank_self, pow_one,
    LinearMap.det_id, mul_one, Complex.normSq_pos]; exact hc

private lemma chart_transition_hasFDerivAt_pos
    {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {e₁ e₂ : OpenPartialHomeomorph X ℂ} (he₁ : e₁ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X)
    (he₂ : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) {x : X} (hx₁ : x ∈ e₁.source)
    (hx₂ : x ∈ e₂.source) :
    let L := (fderiv ℂ (e₂ ∘ e₁.symm) (e₁ x)).restrictScalars ℝ
    HasFDerivAt (e₂ ∘ e₁.symm) L (e₁ x) ∧ 0 < L.det := by
  let τ := e₁.symm.trans e₂
  have hτ_mem := (contDiffGroupoid 1 𝓘(ℂ)).mem_maximalAtlas_of_mem_groupoid
    (IsManifold.compatible_of_mem_maximalAtlas he₁ he₂)
  have hx_src : e₁ x ∈ τ.source := ⟨e₁.map_source hx₁, by simp [e₁.left_inv hx₁, hx₂]⟩
  have hτ_diff : DifferentiableAt ℂ τ (e₁ x) :=
    (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_of_mem_maximalAtlas hτ_mem hx_src)).differentiableAt one_ne_zero
  have hτs_diff : DifferentiableAt ℂ τ.symm (τ (e₁ x)) :=
    (contMDiffAt_iff_contDiffAt.mp
      (contMDiffAt_symm_of_mem_maximalAtlas hτ_mem (τ.map_source hx_src))).differentiableAt
      one_ne_zero
  have hderiv_ne : deriv τ (e₁ x) ≠ 0 := fun h0 ↦ zero_ne_one <| by
    have h1 := ((hτs_diff.hasDerivAt.comp (e₁ x) hτ_diff.hasDerivAt).congr_of_eventuallyEq
      (Filter.EventuallyEq.symm (τ.eventually_left_inverse hx_src))).unique (hasDerivAt_id (e₁ x))
    rwa [h0, mul_zero] at h1
  have hτeq : (e₂ ∘ e₁.symm) = τ := rfl
  refine ⟨by
    rw [hτeq, ← hτ_diff.fderiv_restrictScalars ℝ]; exact (hτ_diff.restrictScalars ℝ).hasFDerivAt,
    ?_⟩
  have hf : fderiv ℂ τ (e₁ x) = deriv τ (e₁ x) • ContinuousLinearMap.id ℂ ℂ := by
    ext; simp [hτ_diff.hasDerivAt.hasFDerivAt.fderiv]
  rw [hτeq, hf]; exact det_restrictScalars_mul_pos hderiv_ne

private def euclidToBary (z : ℂ) : Fin 3 → ℝ
  | 0 => 1 - z.re - z.im / Real.sqrt 3
  | 1 => z.re - z.im / Real.sqrt 3
  | 2 => (2 / Real.sqrt 3) * z.im

private lemma euclidToBary_sum (z : ℂ) : ∑ k : Fin 3, euclidToBary z k = 1 := by
  simp only [Fin.sum_univ_three, euclidToBary]; ring

private lemma continuous_euclidToBary : Continuous euclidToBary :=
  continuous_pi fun k ↦ by fin_cases k <;> simp only [euclidToBary] <;> fun_prop

private lemma triEuclidPoint_ones_apply (w : Fin 3 → ℝ) :
    PaperLib.DiscreteConformal.triEuclidPoint (fun _ ↦ 1) w =
      ((w 1 + w 2 / 2 : ℝ) : ℂ) + ((w 2 * (Real.sqrt 3 / 2) : ℝ) : ℂ) * Complex.I := by
  have hv0 : PaperLib.DiscreteConformal.triEuclidVert (fun _ ↦ 1) 0 = 0 := rfl
  have hv1 : PaperLib.DiscreteConformal.triEuclidVert (fun _ ↦ 1) 1 = 1 := by
    change ((1 : ℝ) : ℂ) = 1; norm_num
  have hv2 : PaperLib.DiscreteConformal.triEuclidVert (fun _ ↦ 1) 2 =
      ((1 / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 : ℝ) : ℂ) * Complex.I := by
    change (((1 ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1) : ℝ) : ℂ) +
      (Real.sqrt (1 ^ 2 - ((1 ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1)) ^ 2) : ℂ) * Complex.I = _
    rw [show (1 : ℝ) ^ 2 - ((1 ^ 2 + 1 ^ 2 - 1 ^ 2) / (2 * 1)) ^ 2 = 3 / 2 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]; norm_num
  change (w 0 : ℂ) * PaperLib.DiscreteConformal.triEuclidVert (fun _ ↦ 1) 0 +
    (w 1 : ℂ) * PaperLib.DiscreteConformal.triEuclidVert (fun _ ↦ 1) 1 +
    (w 2 : ℂ) * PaperLib.DiscreteConformal.triEuclidVert (fun _ ↦ 1) 2 = _
  rw [hv0, hv1, hv2]; push_cast; ring

private lemma triEuclidPoint_ones_euclidToBary (z : ℂ) :
    PaperLib.DiscreteConformal.triEuclidPoint (fun _ ↦ 1) (euclidToBary z) = z := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [triEuclidPoint_ones_apply]
  apply Complex.ext <;> simp [euclidToBary] <;> field_simp [hne]; ring

private lemma euclidToBary_triEuclidPoint_ones (w : PaperLib.DiscreteConformal.openFaceSimplex) :
    euclidToBary (PaperLib.DiscreteConformal.triEuclidPoint (fun _ ↦ 1) w.1) = w.1 := by
  have hsum : w.1 0 + w.1 1 + w.1 2 = 1 := by simpa [Fin.sum_univ_three] using w.2.2
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [triEuclidPoint_ones_apply]
  ext k; fin_cases k <;> simp [euclidToBary] <;> field_simp [hne] <;> linarith

private def triEuclidLinear (l : Fin 3 → ℝ) : ℂ →L[ℝ] ℂ :=
  (Complex.reCLM - (1 / Real.sqrt 3) • Complex.imCLM).smulRight
      (PaperLib.DiscreteConformal.triEuclidVert l 1) +
    ((2 / Real.sqrt 3) • Complex.imCLM).smulRight
      (PaperLib.DiscreteConformal.triEuclidVert l 2)

private lemma triEuclidLinear_apply (l : Fin 3 → ℝ) (z : ℂ) :
    triEuclidLinear l z = PaperLib.DiscreteConformal.triEuclidPoint l (euclidToBary z) := by
  have h0 : PaperLib.DiscreteConformal.triEuclidVert l 0 = 0 := rfl
  change _ = (euclidToBary z 0 : ℂ) * PaperLib.DiscreteConformal.triEuclidVert l 0 +
    (euclidToBary z 1 : ℂ) * PaperLib.DiscreteConformal.triEuclidVert l 1 +
    (euclidToBary z 2 : ℂ) * PaperLib.DiscreteConformal.triEuclidVert l 2
  rw [h0]
  simp only [triEuclidLinear, add_apply, ContinuousLinearMap.smulRight_apply, sub_apply,
    smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, euclidToBary,
    Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat, mul_zero, zero_add]; ring

private lemma det_triEuclidLinear_pos {l : Fin 3 → ℝ} (hl_adm : IsVertexScalingAdmissible l 0) :
    0 < (triEuclidLinear l).det := by
  rcases mem_metricTriangleCone_iff.mp (isVertexScalingAdmissible_zero_iff.mp hl_adm) with
    ⟨hl_pos, hl_tri⟩
  have ⟨hl0, hl1, hl2⟩ : 0 < l 0 ∧ 0 < l 1 ∧ 0 < l 2 := ⟨hl_pos 0, hl_pos 1, hl_pos 2⟩
  have ⟨ht0, ht1, ht2⟩ : l 0 < l 1 + l 2 ∧ l 1 < l 2 + l 0 ∧ l 2 < l 0 + l 1 :=
    ⟨hl_tri 0, hl_tri 1, hl_tri 2⟩
  set x : ℝ := (l 1 ^ 2 + l 2 ^ 2 - l 0 ^ 2) / (2 * l 2)
  have hx_sq : 0 < l 1 ^ 2 - x ^ 2 := by
    have hmul : 4 * l 2 ^ 2 * (l 1 ^ 2 - x ^ 2) =
        (l 0 + l 1 - l 2) * (l 0 - l 1 + l 2) * (l 1 + l 2 - l 0) * (l 1 + l 2 + l 0) := by
      dsimp only [x]; field_simp [hl2.ne']; ring
    exact pos_of_mul_pos_right (by rw [hmul]; exact mul_pos (mul_pos (mul_pos (by linarith)
      (by linarith)) (by linarith)) (by linarith)) (by positivity)
  have him_pos : 0 < (PaperLib.DiscreteConformal.triEuclidVert l 2).im := by
    change 0 < ((x : ℂ) + (Real.sqrt (l 1 ^ 2 - x ^ 2) : ℂ) * Complex.I).im
    simpa using Real.sqrt_pos.mpr hx_sq
  have hv1 : PaperLib.DiscreteConformal.triEuclidVert l 1 = (l 2 : ℂ) := rfl
  change 0 < LinearMap.det ((triEuclidLinear l : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ)
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe, Complex.coe_basisOneI_repr,
    Complex.coe_basisOneI, triEuclidLinear, hv1, add_apply, ContinuousLinearMap.smulRight_apply,
    sub_apply, smul_apply, Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num [Complex.real_smul]; exact mul_pos hl2 (mul_pos (by positivity) him_pos)

private lemma coneChart_flat_affine {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ) 1 X] (c : TauCeti.EuclideanConeSurface X) {x : X} (hx : x ∉ c.coneSet) :
    ∃ (e : OpenPartialHomeomorph X ℂ) (a b : ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X ∧ x ∈ e.source ∧ e x = 0 ∧ a ≠ 0 ∧
      ∀ᶠ z in 𝓝 (0 : ℂ), ∃ hq : e.symm z ∉ c.coneSet,
        (@chartAt ℂ _ _ _ c.flatAtlas ⟨x, hx⟩) ⟨e.symm z, hq⟩ = a * z + b := by
  obtain ⟨_, e, _, he_max, hx_src, he_0, _, h_iso, hderiv⟩ := c.hasConeChart x
  obtain ⟨a, ha_ne, ha_ev⟩ := (hderiv ⟨x, hx⟩ hx_src).2 rfl
  obtain ⟨b, hb_ev⟩ := eventually_eq_affine_of_hasDerivAt_const ha_ev
  refine ⟨e, a, b, he_max, hx_src, he_0, ha_ne, ?_⟩
  filter_upwards [e.open_target.mem_nhds (he_0 ▸ e.map_source hx_src), hb_ev] with z hz_tgt hpb
  have hq : e.symm z ∉ c.coneSet := fun hqc ↦ hx (h_iso _ (e.map_target hz_tgt) hqc ▸ hqc)
  exact ⟨hq, by rwa [TauCeti.pullbackChart_apply_of_not_mem hq] at hpb⟩

private lemma localIndex_congr_source_chartedSpace {M N : Type} [TopologicalSpace M] [T2Space M]
    [TopologicalSpace N] [T2Space N] {cs₁ cs₂ : ChartedSpace ℂ M} (hcs : cs₁ = cs₂)
    {hm₁ : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 M _ cs₁}
    {hm₂ : @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 M _ cs₂} (hhm : HEq hm₁ hm₂)
    {csN : ChartedSpace ℂ N} (oN : @TauCeti.HomologicalOrientation N ℂ _ _ _ _ _ csN 2)
    (f : C(M, N)) (x : M) :
    @TauCeti.HomologicalOrientation.localIndex M N ℂ ℂ _ _ _ _ _ _ _ cs₁ _ _ _ csN 2
        (@RiemannSurface.homologicalOrientation M _ _ cs₁ hm₁) oN f x =
      @TauCeti.HomologicalOrientation.localIndex M N ℂ ℂ _ _ _ _ _ _ _ cs₂ _ _ _ csN 2
        (@RiemannSurface.homologicalOrientation M _ _ cs₂ hm₂) oN f x := by
  subst hcs; cases eq_of_heq hhm; rfl

private lemma localIndex_of_openFaceFlatRealization
    {M S : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M] [IsManifold 𝓘(ℂ) 1 M]
    [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) 1 S]
    (c₁ : TauCeti.EuclideanConeSurface M) (c₂ : TauCeti.EuclideanConeSurface S)
    (φ : M ≃ₜ S) (x₀ : M) (hx₀ : x₀ ∉ c₁.coneSet) (hy₀ : φ x₀ ∉ c₂.coneSet)
    (f : PaperLib.DiscreteConformal.openFaceSimplex → M) (hf_cont : Continuous f)
    (w₀ : PaperLib.DiscreteConformal.openFaceSimplex) (hf₀ : f w₀ = x₀)
    (hf_not₁ : ∀ w, f w ∉ c₁.coneSet) (hf_not₂ : ∀ w, φ (f w) ∉ c₂.coneSet)
    (hflat₁ : ∃ m₁ : TauCeti.EuclideanMotion2D, ∀ᶠ w in 𝓝 w₀,
      (@chartAt ℂ _ _ _ c₁.flatAtlas ⟨x₀, hx₀⟩) ⟨f w, hf_not₁ w⟩ =
        m₁ • PaperLib.DiscreteConformal.triEuclidPoint (fun _ ↦ 1) w.1)
    (l : Fin 3 → ℝ) (hl_adm : IsVertexScalingAdmissible l 0) (conj : Bool)
    (hflat₂ : ∃ m₂ : TauCeti.EuclideanMotion2D, ∀ᶠ w in 𝓝 w₀,
      (@chartAt ℂ _ _ _ c₂.flatAtlas ⟨φ x₀, hy₀⟩) ⟨φ (f w), hf_not₂ w⟩ =
        m₂ • (if conj then starRingEnd ℂ (PaperLib.DiscreteConformal.triEuclidPoint l w.1)
          else PaperLib.DiscreteConformal.triEuclidPoint l w.1)) :
    (RiemannSurface.homologicalOrientation M).localIndex
        (RiemannSurface.homologicalOrientation S) ⟨φ, φ.continuous⟩ x₀ =
      if conj then -1 else 1 := by
  classical
  obtain ⟨e₁, a₁, b₁, he₁_max, hx₁_src, he₁_0, ha₁_ne, hev_fl₁⟩ := coneChart_flat_affine c₁ hx₀
  obtain ⟨e₂, a₂, b₂, he₂_max, hy₂_src, he₂_0, ha₂_ne, hev_fl₂⟩ := coneChart_flat_affine c₂ hy₀
  have he₁_symm0 : e₁.symm 0 = x₀ := by rw [← he₁_0, e₁.left_inv hx₁_src]
  have h0_tgt₁ : (0 : ℂ) ∈ e₁.target := he₁_0 ▸ e₁.map_source hx₁_src
  let φ_fl₁ := @chartAt ℂ _ _ _ c₁.flatAtlas ⟨x₀, hx₀⟩
  let φ_fl₂ := @chartAt ℂ _ _ _ c₂.flatAtlas ⟨φ x₀, hy₀⟩
  have hb₁_eq : φ_fl₁ ⟨x₀, hx₀⟩ = b₁ := by
    obtain ⟨hq, hval⟩ := hev_fl₁.self_of_nhds
    rw [show (⟨e₁.symm 0, hq⟩ : c₁.SmoothLocus) = ⟨x₀, hx₀⟩ from Subtype.ext he₁_symm0] at hval
    simpa only [mul_zero, zero_add] using hval
  obtain ⟨m₁, hm₁_ev⟩ := hflat₁
  have hm₁_0 : m₁ • PaperLib.DiscreteConformal.triEuclidPoint (fun _ ↦ 1) w₀.1 = b₁ := by
    have h0 : φ_fl₁ ⟨f w₀, hf_not₁ w₀⟩ = _ := hm₁_ev.self_of_nhds
    rw [show (⟨f w₀, hf_not₁ w₀⟩ : c₁.SmoothLocus) = ⟨x₀, hx₀⟩ from Subtype.ext hf₀, hb₁_eq] at h0
    exact h0.symm
  let Z : ℂ → ℂ := fun z ↦ m₁⁻¹ • (a₁ * z + b₁); let c_Z : ℂ := (m₁.rot⁻¹ : ℂ) * a₁
  have hc_Z_ne : c_Z ≠ 0 := mul_ne_zero (Circle.coe_ne_zero m₁.rot⁻¹) ha₁_ne
  have hZ_eq : ∀ z : ℂ, Z z = c_Z * z + m₁⁻¹ • b₁ := fun z ↦ by
    dsimp only [Z, c_Z]; rw [TauCeti.EuclideanMotion2D.smul_def,
      TauCeti.EuclideanMotion2D.smul_def, TauCeti.EuclideanMotion2D.inv_rot, Circle.coe_inv]; ring
  have hZ0 : Z 0 = PaperLib.DiscreteConformal.triEuclidPoint (fun _ ↦ 1) w₀.1 := by
    dsimp only [Z]; rw [mul_zero, zero_add, ← hm₁_0, inv_smul_smul]
  have hZ_cont : Continuous Z :=
    (continuous_const_smul m₁⁻¹).comp ((continuous_const.mul continuous_id).add continuous_const)
  have hZ_open_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ k : Fin 3, 0 < euclidToBary (Z z) k :=
    Filter.eventually_all.mpr fun k ↦ ((continuous_apply k).comp
      (continuous_euclidToBary.comp hZ_cont)).continuousAt.eventually (Ioi_mem_nhds (by
        dsimp only [Function.comp_apply]; rw [hZ0, euclidToBary_triEuclidPoint_ones]
        exact w₀.2.1 k))
  let w_sub : ℂ → PaperLib.DiscreteConformal.openFaceSimplex := fun z ↦
    if hz : ∀ k : Fin 3, 0 < euclidToBary (Z z) k then
      ⟨euclidToBary (Z z), hz, euclidToBary_sum (Z z)⟩ else w₀
  have hw_sub_ev : ∀ᶠ z in 𝓝 (0 : ℂ), (w_sub z).1 = euclidToBary (Z z) :=
    hZ_open_ev.mono fun z hz ↦ by dsimp only [w_sub]; split_ifs; rfl
  have ht_w : Tendsto w_sub (𝓝 (0 : ℂ)) (𝓝 w₀) := by
    rw [nhds_subtype, tendsto_comap_iff]
    refine ((continuous_euclidToBary.comp hZ_cont).continuousAt.tendsto.congr'
      (hw_sub_ev.mono fun _ h ↦ h.symm)).trans ?_
    simp [hZ0, euclidToBary_triEuclidPoint_ones]
  have he₁_eq_f : ∀ᶠ z in 𝓝 (0 : ℂ), e₁.symm z = f (w_sub z) := by
    let _ := c₁.flatAtlas
    obtain ⟨V₁, hV₁_open, hV₁_eq⟩ := isOpen_induced_iff.mp φ_fl₁.open_source
    have hx₀_V₁ : x₀ ∈ V₁ := by
      have : (⟨x₀, hx₀⟩ : c₁.SmoothLocus) ∈ Subtype.val ⁻¹' V₁ :=
        hV₁_eq.symm ▸ mem_chart_source ℂ (⟨x₀, hx₀⟩ : c₁.SmoothLocus)
      exact this
    filter_upwards [hev_fl₁, ht_w.eventually hm₁_ev, hw_sub_ev,
      (he₁_symm0 ▸ (e₁.continuousAt_symm h0_tgt₁).tendsto).eventually (hV₁_open.mem_nhds hx₀_V₁),
      (hf₀ ▸ hf_cont.continuousAt.tendsto.comp ht_w).eventually
        (hV₁_open.mem_nhds hx₀_V₁)] with z ⟨_, hfl_e⟩ hfl_f hwu hV_e hV_f
    have hval_f : φ_fl₁ ⟨f (w_sub z), hf_not₁ (w_sub z)⟩ = a₁ * z + b₁ := by
      change φ_fl₁ ⟨f (w_sub z), hf_not₁ (w_sub z)⟩ = _ at hfl_f
      rw [hfl_f, hwu, triEuclidPoint_ones_euclidToBary]; dsimp only [Z]; rw [smul_inv_smul]
    exact congrArg Subtype.val
      (φ_fl₁.injOn (by rwa [← hV₁_eq]) (by rwa [← hV₁_eq]) (hfl_e.trans hval_f.symm))
  obtain ⟨m₂, hm₂_ev⟩ := hflat₂
  let mulL (c : ℂ) : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
  have hmulL : ∀ c z : ℂ, mulL c z = c * z := fun _ _ ↦ rfl
  let L_conj : ℂ →L[ℝ] ℂ :=
    if conj then (Complex.conjCLE : ℂ →L[ℝ] ℂ) else ContinuousLinearMap.id ℝ ℂ
  have hif : ∀ u : ℂ, (if conj then starRingEnd ℂ u else u) = L_conj u :=
    fun _ ↦ by cases conj <;> rfl
  let L₂ : ℂ →L[ℝ] ℂ := (mulL a₂⁻¹).comp ((mulL (m₂.rot : ℂ)).comp
    (L_conj.comp ((triEuclidLinear l).comp (mulL c_Z))))
  let C₂ : ℂ := a₂⁻¹ * ((m₂.rot : ℂ) * L_conj (triEuclidLinear l (m₁⁻¹ • b₁)) + m₂.trans - b₂)
  have hL₂_apply : ∀ z : ℂ, L₂ z + C₂ =
      a₂⁻¹ * (m₂ • L_conj (PaperLib.DiscreteConformal.triEuclidPoint l (euclidToBary (Z z))) -
        b₂) := fun z ↦ by
    simp only [L₂, C₂, ContinuousLinearMap.comp_apply, hmulL]
    rw [← triEuclidLinear_apply, hZ_eq z, (triEuclidLinear l).map_add, L_conj.map_add,
      TauCeti.EuclideanMotion2D.smul_def, TauCeti.EuclideanMotion2D.smul_def]; ring
  have ht_φe₁ : Tendsto (fun z ↦ φ (e₁.symm z)) (𝓝 (0 : ℂ)) (𝓝 (φ x₀)) :=
    he₁_symm0 ▸ (φ.continuous.continuousAt.tendsto.comp (e₁.continuousAt_symm h0_tgt₁).tendsto)
  have ht_e₂ : Tendsto (fun z ↦ e₂ (φ (e₁.symm z))) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [Function.comp_def, he₂_0] using (e₂.continuousAt hy₂_src).tendsto.comp ht_φe₁
  have he₂_eq : (fun z ↦ e₂ (φ (e₁.symm z))) =ᶠ[𝓝 (0 : ℂ)] fun z ↦ L₂ z + C₂ := by
    filter_upwards [he₁_eq_f, hw_sub_ev, ht_w.eventually hm₂_ev,
      ht_φe₁.eventually (e₂.open_source.mem_nhds hy₂_src),
      ht_e₂.eventually hev_fl₂] with z he₁f hwu hfl₂ hsrc₂ ⟨hq₂, hfl_e₂⟩
    change φ_fl₂ ⟨e₂.symm (e₂ (φ (e₁.symm z))), hq₂⟩ = _ at hfl_e₂
    rw [show (⟨e₂.symm (e₂ (φ (e₁.symm z))), hq₂⟩ : c₂.SmoothLocus) =
        ⟨φ (f (w_sub z)), hf_not₂ (w_sub z)⟩ from
      Subtype.ext ((e₂.left_inv hsrc₂).trans (congrArg φ he₁f)),
      show φ_fl₂ ⟨φ (f (w_sub z)), hf_not₂ (w_sub z)⟩ = _ from hfl₂, hwu, hif] at hfl_e₂
    rw [hL₂_apply z, hfl_e₂]; field_simp [ha₂_ne]; ring
  set φ_M := chartAt ℂ x₀; set χ_S := chartAt ℂ (φ x₀)
  have hx₀_φM := mem_chart_source ℂ x₀; have hφx₀_χS := mem_chart_source ℂ (φ x₀)
  obtain ⟨hL₁_deriv, hdet₁_pos⟩ := chart_transition_hasFDerivAt_pos
    (IsManifold.chart_mem_maximalAtlas x₀) he₁_max hx₀_φM hx₁_src
  obtain ⟨hL₃_deriv, hdet₃_pos⟩ := chart_transition_hasFDerivAt_pos
    he₂_max (IsManifold.chart_mem_maximalAtlas (φ x₀)) hy₂_src hφx₀_χS
  rw [he₂_0] at hL₃_deriv hdet₃_pos
  let d₁ := (fderiv ℂ (e₁ ∘ φ_M.symm) (φ_M x₀)).restrictScalars ℝ
  let d₃ := (fderiv ℂ (χ_S ∘ e₂.symm) 0).restrictScalars ℝ
  have he₁_0' : (e₁ ∘ φ_M.symm) (φ_M x₀) = 0 := by simp [φ_M.left_inv hx₀_φM, he₁_0]
  have hfderivR : HasFDerivAt (χ_S ∘ φ ∘ φ_M.symm) (d₃.comp (L₂.comp d₁)) (φ_M x₀) := by
    have hmid' : HasFDerivAt (fun z ↦ e₂ (φ (e₁.symm z))) L₂ ((e₁ ∘ φ_M.symm) (φ_M x₀)) := by
      rw [he₁_0']; exact (L₂.hasFDerivAt.add_const C₂).congr_of_eventuallyEq he₂_eq
    have hL₃' : HasFDerivAt (χ_S ∘ e₂.symm) d₃ (e₂ (φ (e₁.symm ((e₁ ∘ φ_M.symm) (φ_M x₀))))) := by
      rwa [he₁_0', he₁_symm0, he₂_0]
    refine (HasFDerivAt.comp (φ_M x₀) hL₃'
      (HasFDerivAt.comp (φ_M x₀) hmid' hL₁_deriv)).congr_of_eventuallyEq ?_
    filter_upwards [(φ_M.tendsto_symm hx₀_φM).eventually (e₁.open_source.mem_nhds hx₁_src),
      (φ.continuous.continuousAt.tendsto.comp (φ_M.tendsto_symm hx₀_φM)).eventually
        (e₂.open_source.mem_nhds hy₂_src)] with w hw₁ hw₂
    simp only [Function.comp_apply] at hw₂ ⊢; rw [e₁.left_inv hw₁, e₂.left_inv hw₂]
  have hP : 0 < d₃.det * ((mulL a₂⁻¹).det * ((mulL (m₂.rot : ℂ)).det *
      ((triEuclidLinear l).det * (mulL c_Z).det)) * d₁.det) :=
    mul_pos hdet₃_pos (mul_pos (mul_pos (det_restrictScalars_mul_pos (inv_ne_zero ha₂_ne))
      (mul_pos (det_restrictScalars_mul_pos (Circle.coe_ne_zero m₂.rot))
        (mul_pos (det_triEuclidLinear_pos hl_adm) (det_restrictScalars_mul_pos hc_Z_ne))))
      hdet₁_pos)
  have hdet_eq : (d₃.comp (L₂.comp d₁)).det = (if conj then -1 else 1) *
      (d₃.det * ((mulL a₂⁻¹).det * ((mulL (m₂.rot : ℂ)).det *
        ((triEuclidLinear l).det * (mulL c_Z).det)) * d₁.det)) := by
    have hconj : L_conj.det = if conj then -1 else 1 := by
      cases conj
      · change LinearMap.det (LinearMap.id : ℂ →ₗ[ℝ] ℂ) = 1; simp
      · exact Complex.det_conjAe
    simp only [L₂, clm_det_comp, hconj]; ring
  have hdet_ne : (d₃.comp (L₂.comp d₁)).det ≠ 0 := by
    rw [hdet_eq]; cases conj <;> simp [hP.ne']
  refine ((RiemannSurface.homologicalOrientation M).localIndex_eq_iff
    (RiemannSurface.homologicalOrientation S) Complex.finrank_real_complex
    ⟨φ, φ.continuous⟩ rfl isOpen_univ (mem_univ x₀) (fun z _ hz ↦ φ.injective hz)).2 ?_
  dsimp only [ContinuousMap.coe_mk]
  rw [RiemannSurface.homologicalOrientation_apply x₀,
    RiemannSurface.homologicalOrientation_apply (φ x₀)]
  have hmap := φ_M.localHomologyMap_restrict_localOrientationOfOrientedChart Complex.orientation
    Complex.finrank_real_complex χ_S ⟨φ, φ.continuous⟩ hx₀_φM hφx₀_χS isOpen_univ (mem_univ x₀)
    (fun z _ hz ↦ φ.injective hz) hfderivR hdet_ne
  cases conj
  · rw [sign_pos (by rw [hdet_eq]; simpa using hP), SignType.coe_one] at hmap; simpa using hmap
  · rw [sign_neg (by rw [hdet_eq]; simpa using hP), SignType.coe_neg, SignType.coe_one] at hmap
    simpa using hmap

private lemma localIndex_faceCenter_of_openFaceFlatRealization
    {S : Type} [TopologicalSpace S] [T2Space S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) (conj : Bool)
    (hflat : PaperLib.DiscreteConformal.OpenFaceFlatRealization g T.hconn T.htri T.vertEquiv
      T.surfHomeomorph T.surfHomeomorph_vertexPoint T.edgeLen conj) :
    ∃ x_c : TauCeti.EquilateralSurface T.G T.hconn,
      @TauCeti.HomologicalOrientation.localIndex
        (TauCeti.EquilateralSurface T.G T.hconn) S ℂ ℂ _ _ _ _ _ _ _
        (TauCeti.equilateralChartedSpace T.hconn (faceDegree_ge_three_of_isTriangulation T.htri))
        _ _ _ g.chartedSpace 2 T.ribbonOrientation g.homologicalOrientation
        ⟨T.surfHomeomorph, T.surfHomeomorph.continuous⟩ x_c = if conj then -1 else 1 := by
  obtain ⟨d₀, -, -⟩ := TauCeti.equilateralQuotMk_surjective (hconn := T.hconn)
    (@Nonempty.some _ ConnectedSpace.toNonempty)
  let g_eq := equilateralPolyhedralMetric T.hconn T.htri
  let w₀ := PaperLib.DiscreteConformal.faceBarycenter
  let x_c := PaperLib.DiscreteConformal.triFacePoint T.hconn T.htri d₀ w₀
  have hnot₁ : ∀ w : PaperLib.DiscreteConformal.openFaceSimplex,
      PaperLib.DiscreteConformal.triFacePoint T.hconn T.htri d₀ w ∉ g_eq.coneSet := fun w ↦
    PaperLib.DiscreteConformal.surfHomeomorph_triFacePoint_not_mem_coneSet g_eq T.hconn T.htri
      (Equiv.refl T.G.Vertex) (Homeomorph.refl _)
      (fun v ↦ (equilateralVertexEmbed_apply T.hconn v).symm) d₀ w
  have hnot₂ : ∀ w : PaperLib.DiscreteConformal.openFaceSimplex,
      T.surfHomeomorph (PaperLib.DiscreteConformal.triFacePoint T.hconn T.htri d₀ w) ∉
        g.coneSet := fun w ↦
    PaperLib.DiscreteConformal.surfHomeomorph_triFacePoint_not_mem_coneSet g T.hconn T.htri
      T.vertEquiv T.surfHomeomorph T.surfHomeomorph_vertexPoint d₀ w
  have h1 := PaperLib.DiscreteConformal.openFaceFlatRealization_equilateral T.hconn T.htri d₀ w₀
  simp only [Bool.false_eq_true, ↓reduceIte] at h1
  refine ⟨x_c, ?_⟩
  rw [T.ribbonOrientation_def, PolyhedralMetric.homologicalOrientation_def,
    localIndex_congr_source_chartedSpace
      (equilateralPolyhedralMetric_chartedSpace T.hconn T.htri).symm
      (equilateralPolyhedralMetric_isManifold_heq T.hconn T.htri).symm]
  exact @localIndex_of_openFaceFlatRealization
    (TauCeti.EquilateralSurface T.G T.hconn) S _ _ g_eq.chartedSpace g_eq.isManifold
    _ _ g.chartedSpace g.isManifold g_eq.coneSurface g.coneSurface T.surfHomeomorph x_c
    (hnot₁ w₀) (hnot₂ w₀) (PaperLib.DiscreteConformal.triFacePoint T.hconn T.htri d₀)
    (PaperLib.DiscreteConformal.continuous_triFacePoint T.hconn T.htri d₀) w₀ rfl hnot₁ hnot₂
    h1 (T.edgeLen ∘ triOppEdge T.G d₀) (T.edge_admissible d₀) conj (hflat d₀ w₀)

private lemma forall_localOrientation_eq_iff_isFaceOrientationPreserving
    {S : Type} [TopologicalSpace S] [T2Space S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    (∀ x : TauCeti.EquilateralSurface T.G T.hconn,
      T.surfHomeomorph.isOpenEmbedding.localOrientationEquiv x 2 (T.ribbonOrientation x) =
        g.localOrientation (T.surfHomeomorph x)) ↔
      PaperLib.DiscreteConformal.IsFaceOrientationPreserving T := by
  let : ChartedSpace ℂ (TauCeti.EquilateralSurface T.G T.hconn) :=
    TauCeti.equilateralChartedSpace T.hconn (faceDegree_ge_three_of_isTriangulation T.htri)
  let : ChartedSpace ℂ S := g.chartedSpace
  let o := T.ribbonOrientation; let o' := g.homologicalOrientation; let φ := T.surfHomeomorph
  have hcomap_iff : (∀ x, φ.isOpenEmbedding.localOrientationEquiv x 2 (o x) = o' (φ x)) ↔
      o'.comap φ.isOpenEmbedding = o := (comap_homeomorph_eq_iff_forall o o' φ).symm
  have hcomap_idx : ∀ (o₀ : TauCeti.HomologicalOrientation
      (TauCeti.EquilateralSurface T.G T.hconn) ℂ 2) x_c,
      o'.comap φ.isOpenEmbedding = o₀ → o₀.localIndex o' ⟨φ, φ.continuous⟩ x_c = 1 := by
    rintro o₀ x_c rfl
    exact localIndex_comap_homeomorph o' Complex.finrank_real_complex φ x_c
  simp only [PolyhedralMetric.localOrientation_def]
  constructor
  · intro hall
    rcases T.flat_face with hpres | hrev
    · exact hpres
    · exfalso
      obtain ⟨x_c, hidx⟩ := localIndex_faceCenter_of_openFaceFlatRealization T true hrev
      have h1 := hcomap_idx o x_c (hcomap_iff.mp hall)
      simp only [↓reduceIte] at hidx; exact absurd (h1.symm.trans hidx) (by decide)
  · intro hpres
    obtain ⟨x_c, hidx⟩ := localIndex_faceCenter_of_openFaceFlatRealization T false hpres
    simp only [Bool.false_eq_true, ↓reduceIte] at hidx
    rcases o.eq_or_eq_neg Complex.finrank_real_complex (o'.comap φ.isOpenEmbedding) with h | h
    · exact hcomap_iff.mpr h
    · exfalso
      have h1 := hcomap_idx (-o) x_c h
      rw [TauCeti.HomologicalOrientation.localIndex_neg_left o o'
        Complex.finrank_real_complex ⟨φ, φ.continuous⟩ x_c, hidx] at h1
      exact absurd h1 (by decide)

/-- Pointwise local-orientation characterization of `T.IsOrientationCompatible` on Hausdorff `S`. -/
theorem GeodesicTriangulation.isOrientationCompatible_iff {S : Type} [TopologicalSpace S]
    [T2Space S] {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed}
    (T : GeodesicTriangulation g) :
    T.IsOrientationCompatible ↔
      ∀ x : TauCeti.EquilateralSurface T.G T.hconn,
        T.surfHomeomorph.isOpenEmbedding.localOrientationEquiv x 2 (T.ribbonOrientation x) =
          g.localOrientation (T.surfHomeomorph x) := by
  rw [T.isOrientationCompatible_def]
  exact ⟨fun h ↦ h.1,
    fun h ↦ ⟨h, (forall_localOrientation_eq_iff_isFaceOrientationPreserving T).mp h⟩⟩

/-- On a Hausdorff surface `S`, `T.IsOrientationCompatible` holds if and only if pulling back
`g.homologicalOrientation` along `T.surfHomeomorph` equals `T.ribbonOrientation`. -/
theorem GeodesicTriangulation.isOrientationCompatible_iff_comap_eq
    {S : Type} [TopologicalSpace S] [T2Space S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    T.IsOrientationCompatible ↔
      @TauCeti.HomologicalOrientation.comap
        (TauCeti.EquilateralSurface T.G T.hconn) S ℂ _ _ _ _ _ _ _
        (TauCeti.equilateralChartedSpace T.hconn
          (faceDegree_ge_three_of_isTriangulation T.htri))
        g.chartedSpace 2 T.surfHomeomorph g.homologicalOrientation
        T.surfHomeomorph.isOpenEmbedding = T.ribbonOrientation := by
  rw [T.isOrientationCompatible_iff]
  simp only [PolyhedralMetric.localOrientation_def]
  exact (@comap_homeomorph_eq_iff_forall (TauCeti.EquilateralSurface T.G T.hconn) S _ _ _ _
    (TauCeti.equilateralChartedSpace T.hconn (faceDegree_ge_three_of_isTriangulation T.htri))
    g.chartedSpace T.ribbonOrientation g.homologicalOrientation T.surfHomeomorph).symm

/-- On a Hausdorff surface `S`, `T.IsOrientationCompatible` holds if and only if `T.surfHomeomorph`
has homological mapping degree `1` from `T.ribbonOrientation` to `g.homologicalOrientation`. -/
theorem GeodesicTriangulation.isOrientationCompatible_iff_degree_eq_one
    {S : Type} [TopologicalSpace S] [T2Space S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    T.IsOrientationCompatible ↔
      @TauCeti.HomologicalOrientation.degree
        (TauCeti.EquilateralSurface T.G T.hconn) S ℂ ℂ _ _ _ _ _ _ _
        (TauCeti.equilateralChartedSpace T.hconn
          (faceDegree_ge_three_of_isTriangulation T.htri))
        _ _ _ g.chartedSpace 2 T.ribbonOrientation g.homologicalOrientation
        Complex.finrank_real_complex ⟨T.surfHomeomorph, T.surfHomeomorph.continuous⟩ = 1 := by
  exact (T.isOrientationCompatible_iff_comap_eq).trans
    (@comap_homeomorph_eq_iff_degree_eq_one (TauCeti.EquilateralSurface T.G T.hconn) S _ _ _ _ _
      (TauCeti.equilateralChartedSpace T.hconn (faceDegree_ge_three_of_isTriangulation T.htri))
      g.chartedSpace T.ribbonOrientation g.homologicalOrientation T.surfHomeomorph)

/-! ### Part 2: Conjugate Polyhedral Metrics and Orientation Reversal -/

private def conjHomeo : ℂ ≃ₜ ℂ where
  toFun := starRingEnd ℂ
  invFun := starRingEnd ℂ
  left_inv := Complex.conj_conj
  right_inv := Complex.conj_conj
  continuous_toFun := Complex.continuous_conj
  continuous_invFun := Complex.continuous_conj

@[simp]
private lemma conjHomeo_apply (z : ℂ) : conjHomeo z = starRingEnd ℂ z := rfl

@[simp]
private lemma conjHomeo_symm : conjHomeo.symm = conjHomeo := rfl

private lemma hasDerivAt_conj_conj {f : ℂ → ℂ} {f' z : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ z)) :
    HasDerivAt (fun w : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') z := by
  rw [hasDerivAt_iff_tendsto] at hf ⊢
  refine (hf.comp Complex.continuous_conj.continuousAt).congr fun w ↦ ?_
  dsimp only [Function.comp_apply]; simp only [smul_eq_mul]
  rw [show ‖starRingEnd ℂ w - starRingEnd ℂ z‖ = ‖w - z‖ by rw [← map_sub, Complex.norm_conj],
    ← Complex.norm_conj (f (starRingEnd ℂ w) - f (starRingEnd ℂ z) -
      (starRingEnd ℂ w - starRingEnd ℂ z) * f')]
  simp [map_sub, map_mul, RingHomCompTriple.comp_apply]

private lemma contDiffOn_conj_conj {f : ℂ → ℂ} {s : Set ℂ} (hs : IsOpen s)
    (hf : ContDiffOn ℂ 1 f s) :
    ContDiffOn ℂ 1 (fun w : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ w)))
      ((starRingEnd ℂ) ⁻¹' s) := by
  refine DifferentiableOn.contDiffOn (fun w hw ↦ ?_) (hs.preimage Complex.continuous_conj)
  have hfw := (hf.contDiffAt (hs.mem_nhds hw)).differentiableAt one_ne_zero
  exact (hasDerivAt_conj_conj hfw.hasDerivAt).differentiableAt.differentiableWithinAt

@[instance_reducible]
private def conjChartedSpace (X : Type*) [TopologicalSpace X] [ChartedSpace ℂ X] :
    ChartedSpace ℂ X where
  atlas := (fun φ : OpenPartialHomeomorph X ℂ ↦
    φ.trans conjHomeo.toOpenPartialHomeomorph) '' atlas ℂ X
  chartAt x := (chartAt ℂ x).trans conjHomeo.toOpenPartialHomeomorph
  mem_chart_source x := by simp [mem_chart_source ℂ x]
  chart_mem_atlas x := ⟨chartAt ℂ x, chart_mem_atlas ℂ x, rfl⟩

private lemma conj_trans_eq {X : Type*} [TopologicalSpace X]
    (e₁ e₂ : OpenPartialHomeomorph X ℂ) :
    (e₁.trans conjHomeo.toOpenPartialHomeomorph).symm.trans
        (e₂.trans conjHomeo.toOpenPartialHomeomorph) =
      (conjHomeo.toOpenPartialHomeomorph.symm.trans (e₁.symm.trans e₂)).trans
        conjHomeo.toOpenPartialHomeomorph := by
  ext z <;> simp

private lemma conj_mem_contDiffGroupoid (e : OpenPartialHomeomorph ℂ ℂ)
    (he : e ∈ contDiffGroupoid 1 𝓘(ℂ)) :
    (conjHomeo.toOpenPartialHomeomorph.symm.trans e).trans conjHomeo.toOpenPartialHomeomorph ∈
      contDiffGroupoid 1 𝓘(ℂ) := by
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at he ⊢
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, preimage_id_eq, id_eq, range_id, inter_univ] at he ⊢
  refine ⟨?_, ?_⟩
  · rw [show ((conjHomeo.toOpenPartialHomeomorph.symm.trans e).trans
        conjHomeo.toOpenPartialHomeomorph).source = (starRingEnd ℂ) ⁻¹' e.source by ext z; simp]
    exact (contDiffOn_conj_conj e.open_source he.1).congr fun _ _ ↦ rfl
  · rw [show ((conjHomeo.toOpenPartialHomeomorph.symm.trans e).trans
        conjHomeo.toOpenPartialHomeomorph).target = (starRingEnd ℂ) ⁻¹' e.target by ext z; simp]
    exact (contDiffOn_conj_conj e.open_target he.2).congr fun _ _ ↦ rfl

private lemma hasGroupoid_conjChartedSpace_contDiff (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] :
    @HasGroupoid ℂ _ X _ (conjChartedSpace X) (contDiffGroupoid 1 𝓘(ℂ)) :=
  @HasGroupoid.mk ℂ _ X _ (conjChartedSpace X) (contDiffGroupoid 1 𝓘(ℂ))
    fun {_ _} ⟨_, he₁, heq₁⟩ ⟨_, he₂, heq₂⟩ ↦ by
      subst heq₁ heq₂; rw [conj_trans_eq]
      exact conj_mem_contDiffGroupoid _ (IsManifold.toHasGroupoid.compatible he₁ he₂)

private lemma isManifold_conjChartedSpace (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] :
    @IsManifold ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 X _ (conjChartedSpace X) :=
  @IsManifold.mk ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 X _ (conjChartedSpace X)
    (hasGroupoid_conjChartedSpace_contDiff X)

private lemma hasGroupoid_smulGroupoid_of_forall {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y]
    (h : ∀ e ∈ atlas ℂ Y, ∀ e' ∈ atlas ℂ Y, ∀ x ∈ (e.symm.trans e').source,
      ∃ g : TauCeti.EuclideanMotion2D, ∀ᶠ y in 𝓝 x, (e.symm.trans e') y = g • y) :
    HasGroupoid Y (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ) :=
  TauCeti.hasGroupoid_smulGroupoid_iff.mpr h

private lemma hasGroupoid_smulGroupoid_iff_forall {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y]
    (hgrp : HasGroupoid Y (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ)) :
    ∀ e ∈ atlas ℂ Y, ∀ e' ∈ atlas ℂ Y, ∀ x ∈ (e.symm.trans e').source,
      ∃ g : TauCeti.EuclideanMotion2D, ∀ᶠ y in 𝓝 x, (e.symm.trans e') y = g • y :=
  TauCeti.hasGroupoid_smulGroupoid_iff.mp hgrp

private lemma hasGroupoid_conjChartedSpace_flat (X : Type*) [TopologicalSpace X]
    [ChartedSpace ℂ X]
    (hgrp : HasGroupoid X (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ)) :
    @HasGroupoid ℂ _ X _ (conjChartedSpace X)
      (TauCeti.smulGroupoid TauCeti.EuclideanMotion2D ℂ) := by
  have hgrp' := hasGroupoid_smulGroupoid_iff_forall hgrp
  refine @hasGroupoid_smulGroupoid_of_forall X _ (conjChartedSpace X) ?_
  rintro _ ⟨e₁, he₁, rfl⟩ _ ⟨e₂, he₂, rfl⟩ w hw
  obtain ⟨m, hm⟩ := hgrp' e₁ he₁ e₂ he₂ (starRingEnd ℂ w) (by simpa using hw)
  refine ⟨⟨m.rot⁻¹, starRingEnd ℂ m.trans⟩, ?_⟩
  filter_upwards [Complex.continuous_conj.continuousAt.eventually hm] with z hz
  change starRingEnd ℂ (e₂ (e₁.symm (starRingEnd ℂ z))) = _
  rw [show e₂ (e₁.symm (starRingEnd ℂ z)) = m • starRingEnd ℂ z from hz,
    TauCeti.EuclideanMotion2D.smul_def, TauCeti.EuclideanMotion2D.smul_def, Circle.coe_inv_eq_conj]
  simp [map_add, map_mul, RingHomCompTriple.comp_apply]

private lemma mem_maximalAtlas_of_forall {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace ℂ Y] {f : OpenPartialHomeomorph Y ℂ}
    (h : ∀ g ∈ atlas ℂ Y,
      f.symm.trans g ∈ contDiffGroupoid 1 𝓘(ℂ) ∧ g.symm.trans f ∈ contDiffGroupoid 1 𝓘(ℂ)) :
    f ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y := by
  rw [IsManifold.mem_maximalAtlas_iff, mem_maximalAtlas_iff]; exact h

private lemma mem_maximalAtlas_conjChartedSpace {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] {e : OpenPartialHomeomorph X ℂ}
    (he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 X) :
    e.trans conjHomeo.toOpenPartialHomeomorph ∈
      @IsManifold.maximalAtlas ℂ _ ℂ _ _ ℂ _ 𝓘(ℂ) 1 X _ (conjChartedSpace X) := by
  have h1 := mem_maximalAtlas_iff.mp (IsManifold.mem_maximalAtlas_iff.mp he)
  refine @mem_maximalAtlas_of_forall X _ (conjChartedSpace X) _ ?_
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨conj_trans_eq e f ▸ conj_mem_contDiffGroupoid _ (h1 f hf).1,
    conj_trans_eq f e ▸ conj_mem_contDiffGroupoid _ (h1 f hf).2⟩

private def conjEuclideanConeSurface {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] (c : TauCeti.EuclideanConeSurface X) :
    @TauCeti.EuclideanConeSurface X _ (conjChartedSpace X) (isManifold_conjChartedSpace X) :=
  @TauCeti.EuclideanConeSurface.mk X _ (conjChartedSpace X) (isManifold_conjChartedSpace X)
    c.coneSet c.coneAngle c.coneAngle_pos c.coneAngle_eq_two_pi_of_not_mem
    c.coneAngle_ne_two_pi_of_mem (@conjChartedSpace _ _ c.flatAtlas)
    (@hasGroupoid_conjChartedSpace_flat _ _ c.flatAtlas c.hasGroupoid_flat)
    (fun p ↦ by
      obtain ⟨r, e, hr, he_max, hp_src, hep, he_tgt, h_iso, hderiv⟩ := c.hasConeChart p
      let e' := e.trans conjHomeo.toOpenPartialHomeomorph
      refine ⟨r, e', hr, mem_maximalAtlas_conjChartedSpace he_max, by simpa [e'] using hp_src,
        by simp [e', hep], by ext w; simp [e', he_tgt],
        fun q hq ↦ h_iso q (by simpa [e'] using hq), fun x hx ↦ ?_⟩
      obtain ⟨h_ne, h_eq⟩ := hderiv x (by simpa [e'] using hx)
      let φ₀ : OpenPartialHomeomorph {y : X // y ∉ c.coneSet} ℂ :=
        @chartAt ℂ _ _ _ c.flatAtlas x
      let φ' : OpenPartialHomeomorph {y : X // y ∉ c.coneSet} ℂ :=
        @chartAt ℂ _ _ _ (@conjChartedSpace _ _ c.flatAtlas) x
      have hpb : TauCeti.pullbackChart c.coneSet e' φ' =
          fun w ↦ starRingEnd ℂ (TauCeti.pullbackChart c.coneSet e φ₀ (starRingEnd ℂ w)) := by
        ext w; have hsymm : e'.symm w = e.symm (starRingEnd ℂ w) := rfl
        by_cases hw : e.symm (starRingEnd ℂ w) ∉ c.coneSet
        · have hw' : e'.symm w ∉ c.coneSet := hsymm ▸ hw
          rw [TauCeti.pullbackChart_apply_of_not_mem hw',
            TauCeti.pullbackChart_apply_of_not_mem hw]
          change (φ₀.trans conjHomeo.toOpenPartialHomeomorph) ⟨e'.symm w, hw'⟩ =
            starRingEnd ℂ (φ₀ ⟨e.symm (starRingEnd ℂ w), hw⟩)
          rw [show (⟨e'.symm w, hw'⟩ : {y : X // y ∉ c.coneSet}) =
            ⟨e.symm (starRingEnd ℂ w), hw⟩ from Subtype.ext hsymm]; rfl
        · rw [not_not] at hw; have hw' : e'.symm w ∈ c.coneSet := hsymm ▸ hw
          rw [TauCeti.pullbackChart_apply_of_mem hw',
            TauCeti.pullbackChart_apply_of_mem hw, map_zero]
      refine ⟨fun hne ↦ ?_, fun heq ↦ ?_⟩
      · obtain ⟨c₀, logBranch, hc₀_ne, hev⟩ := h_ne hne
        let logB' : ℂ → ℂ := fun w ↦ starRingEnd ℂ (logBranch (starRingEnd ℂ w))
        have hex' : starRingEnd ℂ (e' x.1) = e x.1 := by
          change starRingEnd ℂ (starRingEnd ℂ (e x.1)) = e x.1; simp
        refine ⟨starRingEnd ℂ c₀, logB',
          map_ne_zero_iff _ (RingHom.injective _) |>.mpr hc₀_ne, ?_⟩
        have hc_tend : Tendsto (starRingEnd ℂ) (𝓝 (e' x.1)) (𝓝 (e x.1)) :=
          hex' ▸ Complex.continuous_conj.continuousAt
        filter_upwards [hc_tend.eventually hev] with w ⟨hdiff, hexp, hd⟩
        refine ⟨(hasDerivAt_conj_conj hdiff.hasDerivAt).differentiableAt, ?_, ?_⟩
        · dsimp only [logB']
          rw [Complex.exp_conj, hexp, RingHomCompTriple.comp_apply, RingHom.id_apply]
        · rw [hpb]
          refine (hasDerivAt_conj_conj hd).congr_deriv ?_
          rw [map_mul, ← Complex.exp_conj]; congr 2; dsimp only [logB']
          rw [map_mul, Complex.conj_ofReal]
      · obtain ⟨c₀, hc₀_ne, hev⟩ := h_eq heq
        refine ⟨starRingEnd ℂ c₀,
          map_ne_zero_iff _ (RingHom.injective _) |>.mpr hc₀_ne, ?_⟩
        have hc0 : Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
          simpa only [map_zero] using
            (Complex.continuous_conj.continuousAt (x := (0 : ℂ))).tendsto
        filter_upwards [hc0.eventually hev] with w hd; rw [hpb]; exact hasDerivAt_conj_conj hd)

/-- Orientation-reversed **conjugate polyhedral metric** `conjPolyhedralMetric g` on `(S, embed)`,
obtained by post-composing both the complex coordinate charts of `g.chartedSpace` and the flat
Euclidean charts of `g.flatAtlas` with complex conjugation `starRingEnd ℂ`. It shares the exact cone
set, cone angles, discrete Gaussian curvatures, and intrinsic edge lengths of `g`, while reversing
the ambient surface orientation. -/
def conjPolyhedralMetric {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g : PolyhedralMetric S embed) : PolyhedralMetric S embed where
  chartedSpace := @conjChartedSpace S _ g.chartedSpace
  isManifold := @isManifold_conjChartedSpace S _ g.chartedSpace g.isManifold
  coneSurface := @conjEuclideanConeSurface S _ g.chartedSpace g.isManifold g.coneSurface
  coneSet_subset_range := g.coneSet_subset_range

/-- Cone set of `conjPolyhedralMetric g` equals `g.coneSet`. -/
@[simp, grind =]
theorem coneSet_conjPolyhedralMetric {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g : PolyhedralMetric S embed) :
    (conjPolyhedralMetric g).coneSet = g.coneSet := by
  unfold conjPolyhedralMetric conjEuclideanConeSurface; rfl

/-- Pointwise cone angle of `conjPolyhedralMetric g` equals `g.coneAngle`. -/
@[simp, grind =]
theorem coneAngle_conjPolyhedralMetric {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    (g : PolyhedralMetric S embed) (p : S) :
    (conjPolyhedralMetric g).coneAngle p = g.coneAngle p := by
  rw [PolyhedralMetric.coneAngle_def, PolyhedralMetric.coneAngle_def]
  unfold conjPolyhedralMetric conjEuclideanConeSurface; rfl

/-- Vertex cone angle of `conjPolyhedralMetric g` equals `g.vertexConeAngle`. -/
@[simp, grind =]
theorem vertexConeAngle_conjPolyhedralMetric {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} (g : PolyhedralMetric S embed) (v : V) :
    (conjPolyhedralMetric g).vertexConeAngle v = g.vertexConeAngle v := by
  rw [PolyhedralMetric.vertexConeAngle_def, PolyhedralMetric.vertexConeAngle_def,
    coneAngle_conjPolyhedralMetric]

/-- Discrete Gaussian curvature of `conjPolyhedralMetric g` equals `g.vertexCurvature`. -/
@[simp, grind =]
theorem vertexCurvature_conjPolyhedralMetric {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} (g : PolyhedralMetric S embed) (v : V) :
    (conjPolyhedralMetric g).vertexCurvature v = g.vertexCurvature v := by
  rw [PolyhedralMetric.vertexCurvature_def, PolyhedralMetric.vertexCurvature_def,
    vertexConeAngle_conjPolyhedralMetric]

/-- Flat coordinate charts of `conjPolyhedralMetric g` are the complex conjugates of those of `g`.
-/
theorem flatChartAt_conjPolyhedralMetric_apply {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} (g : PolyhedralMetric S embed)
    {x z : S} (hx : x ∉ (conjPolyhedralMetric g).coneSet)
    (hz : z ∉ (conjPolyhedralMetric g).coneSet) :
    (conjPolyhedralMetric g).flatChartAt ⟨x, hx⟩ ⟨z, hz⟩ =
      starRingEnd ℂ (g.flatChartAt ⟨x, by rwa [coneSet_conjPolyhedralMetric] at hx⟩
        ⟨z, by rwa [coneSet_conjPolyhedralMetric] at hz⟩) := by
  unfold conjPolyhedralMetric conjEuclideanConeSurface conjChartedSpace; rfl

private lemma isAntiholomorphic_to_conjChartedSpace {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] :
    @RiemannSurface.IsAntiholomorphic X X _ _ _ (conjChartedSpace X)
      (Homeomorph.refl X) := fun x ↦ by
  refine ⟨continuous_id.continuousAt, differentiableAt_id.congr_of_eventuallyEq ?_⟩
  let φ : OpenPartialHomeomorph X ℂ := chartAt ℂ x
  filter_upwards [φ.open_target.mem_nhds (φ.map_source (mem_chart_source ℂ x))] with z hz
  change starRingEnd ℂ (starRingEnd ℂ (φ (φ.symm z))) = z
  rw [Complex.conj_conj, φ.right_inv hz]

private lemma isAntiholomorphic_from_conjChartedSpace {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] :
    @RiemannSurface.IsAntiholomorphic X X _ (conjChartedSpace X) _ _
      (Homeomorph.refl X) := fun x ↦ by
  refine ⟨continuous_id.continuousAt, differentiableAt_id.congr_of_eventuallyEq ?_⟩
  let φ : OpenPartialHomeomorph X ℂ := chartAt ℂ x
  let ψ : OpenPartialHomeomorph X ℂ := @chartAt ℂ _ X _ (conjChartedSpace X) x
  filter_upwards [ψ.open_target.mem_nhds
    (ψ.map_source (@mem_chart_source ℂ X _ _ (conjChartedSpace X) x))] with z hz
  have hzs : starRingEnd ℂ z ∈ φ.target := by
    rw [show ψ = φ.trans conjHomeo.toOpenPartialHomeomorph from rfl] at hz; simpa using hz
  change starRingEnd ℂ (φ (φ.symm (starRingEnd ℂ z))) = z
  rw [φ.right_inv hzs, Complex.conj_conj]

/-- Complex conjugation of a Hausdorff polyhedral metric negates its canonical local orientation at
every point. -/
@[simp, grind =]
theorem localOrientation_conjPolyhedralMetric {S : Type} [TopologicalSpace S] [T2Space S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) (x : S) :
    (conjPolyhedralMetric g).localOrientation x = -g.localOrientation x := by
  have hcomap := @RiemannSurface.homologicalOrientation_comap_of_isAntiholomorphic
    S S _ _ g.chartedSpace g.isManifold _ _ (conjPolyhedralMetric g).chartedSpace
    (conjPolyhedralMetric g).isManifold (Homeomorph.refl S)
    (@isAntiholomorphic_to_conjChartedSpace S _ g.chartedSpace)
    (@isAntiholomorphic_from_conjChartedSpace S _ g.chartedSpace)
  have hpt := (@comap_homeomorph_eq_iff_forall S S _ _ _ _ g.chartedSpace
    (conjPolyhedralMetric g).chartedSpace (-g.homologicalOrientation)
    (conjPolyhedralMetric g).homologicalOrientation (Homeomorph.refl S)).mp hcomap x
  rw [localOrientationEquiv_homeomorph_refl] at hpt
  exact hpt.symm

private lemma openFaceFlatRealization_conj {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) {conj : Bool}
    (h : PaperLib.DiscreteConformal.OpenFaceFlatRealization g T.hconn T.htri T.vertEquiv
      T.surfHomeomorph T.surfHomeomorph_vertexPoint T.edgeLen conj) :
    PaperLib.DiscreteConformal.OpenFaceFlatRealization (conjPolyhedralMetric g) T.hconn T.htri
      T.vertEquiv T.surfHomeomorph T.surfHomeomorph_vertexPoint T.edgeLen (!conj) := by
  intro d w₀
  obtain ⟨m, hm⟩ := h d w₀
  refine ⟨⟨m.rot⁻¹, starRingEnd ℂ m.trans⟩, ?_⟩
  filter_upwards [hm] with w hw
  rw [flatChartAt_conjPolyhedralMetric_apply, hw, TauCeti.EuclideanMotion2D.smul_def,
    TauCeti.EuclideanMotion2D.smul_def, map_add, map_mul, Circle.coe_inv_eq_conj]
  cases conj <;> simp

/-- Transport of a geodesic triangulation `T` of `g` to `conjPolyhedralMetric g` keeping the same
combinatorial ribbon graph `T.G`, edge lengths `T.edgeLen`, and surface homeomorphism
`T.surfHomeomorph` (hence reversing orientation compatibility). -/
def conjGeodesicTriangulation {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    GeodesicTriangulation (conjPolyhedralMetric g) where
  G := T.G
  hconn := T.hconn
  htri := T.htri
  vertEquiv := T.vertEquiv
  surfHomeomorph := T.surfHomeomorph
  surfHomeomorph_vertexPoint := T.surfHomeomorph_vertexPoint
  edgeLen := T.edgeLen
  edge_admissible := T.edge_admissible
  vertexConeAngle_eq_sum v := by
    rw [vertexConeAngle_conjPolyhedralMetric]
    exact T.vertexConeAngle_eq_sum v
  geodesic_edge d t₀ ht₀ := by
    obtain ⟨u, z₀, hev⟩ := T.geodesic_edge d t₀ ht₀
    refine ⟨u⁻¹, starRingEnd ℂ z₀, ?_⟩
    filter_upwards [hev] with t ⟨ht, hchart⟩
    refine ⟨ht, ?_⟩
    rw [flatChartAt_conjPolyhedralMetric_apply, hchart, map_add, map_mul, Circle.coe_inv_eq_conj]
    simp
  flat_face :=
    T.flat_face.elim (fun h ↦ Or.inr (openFaceFlatRealization_conj T h))
      (fun h ↦ Or.inl (openFaceFlatRealization_conj T h))

/-- Underlying ribbon graph of `conjGeodesicTriangulation T` equals `T.G`. -/
@[simp, grind =]
theorem conjGeodesicTriangulation_G {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    (conjGeodesicTriangulation T).G = T.G := by
  rfl

/-- Vertex bijection, surface homeomorphism, and edge-length projections of
`conjGeodesicTriangulation T` agree with those of `T`. -/
theorem conjGeodesicTriangulation_projections {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    HEq (conjGeodesicTriangulation T).vertEquiv T.vertEquiv ∧
    HEq (conjGeodesicTriangulation T).surfHomeomorph T.surfHomeomorph ∧
    HEq (conjGeodesicTriangulation T).edgeLen T.edgeLen := by
  exact ⟨HEq.rfl, HEq.rfl, HEq.rfl⟩

/-- `conjGeodesicTriangulation T` is Delaunay if and only if `T` is Delaunay. -/
@[simp, grind =]
theorem isDelaunay_conjGeodesicTriangulation_iff {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} {g : PolyhedralMetric S embed} (T : GeodesicTriangulation g) :
    (conjGeodesicTriangulation T).IsDelaunay ↔ T.IsDelaunay := by
  rw [GeodesicTriangulation.isDelaunay_def, GeodesicTriangulation.isDelaunay_def]
  simp only [← GeodesicTriangulation.dartCornerAngle_zero,
    GeodesicTriangulation.dartCornerAngle_def]
  rfl

/-- Negative orientation-compatibility theorem: for every orientation-compatible geodesic
triangulation `T` of `g`, `conjGeodesicTriangulation T` is **not** orientation-compatible with
`conjPolyhedralMetric g`. -/
theorem not_isOrientationCompatible_conjGeodesicTriangulation {S : Type} [TopologicalSpace S]
    {V : Type*} {embed : V ↪ S} {g : PolyhedralMetric S embed} {T : GeodesicTriangulation g}
    (hori : T.IsOrientationCompatible) :
    ¬ (conjGeodesicTriangulation T).IsOrientationCompatible := by
  have ht2 : T2Space S := T.surfHomeomorph.symm.isEmbedding.t2Space
  have ht1 : T1Space S := @t1Space_of_t2Space S _ ht2
  intro hconj
  obtain ⟨x₀⟩ : Nonempty (TauCeti.EquilateralSurface T.G T.hconn) := ConnectedSpace.toNonempty
  have h1 := (@GeodesicTriangulation.isOrientationCompatible_iff S _ ht2 V embed g T).mp hori x₀
  have h2 := (@GeodesicTriangulation.isOrientationCompatible_iff S _ ht2 V embed
    (conjPolyhedralMetric g) (conjGeodesicTriangulation T)).mp hconj x₀
  unfold conjGeodesicTriangulation GeodesicTriangulation.ribbonOrientation at h2
  dsimp only at h2
  rw [← T.ribbonOrientation_def] at h2
  have h2' : (@IsOpenEmbedding.localOrientationEquiv _ S _ _ ht1
      T.surfHomeomorph T.surfHomeomorph.isOpenEmbedding x₀ 2) (T.ribbonOrientation x₀) =
      -(@PolyhedralMetric.localOrientation S _ ht2 V embed g (T.surfHomeomorph x₀)) := by
    simpa only [@localOrientation_conjPolyhedralMetric S _ ht2 V embed g] using h2
  exact @PolyhedralMetric.localOrientation_ne_neg S _ ht2 V embed g (T.surfHomeomorph x₀)
    (h1.symm.trans h2')

/-! ### Part 3: Orientation Preservation Along Flat Similarities and Marked Isometries -/

private lemma isAntiholomorphic_of_flat_conj_coneSurface
    {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    (c₁ : TauCeti.EuclideanConeSurface X) (c₂ : TauCeti.EuclideanConeSurface Y)
    (φ : X ≃ₜ Y) (hcone : ∀ p : X, p ∈ c₁.coneSet ↔ φ p ∈ c₂.coneSet)
    (hflat : ∀ x : {p : X // p ∉ c₁.coneSet},
      let y : {q : Y // q ∉ c₂.coneSet} := ⟨φ x.1, mt (hcone x.1).mpr x.2⟩
      ∃ (A B : ℂ), A ≠ 0 ∧
        ∀ᶠ z : {p : X // p ∉ c₁.coneSet} in 𝓝 x,
          (@chartAt ℂ _ _ _ c₂.flatAtlas y) ⟨φ z.1, mt (hcone z.1).mpr z.2⟩ =
            A * starRingEnd ℂ ((@chartAt ℂ _ _ _ c₁.flatAtlas x) z) + B) :
    RiemannSurface.IsAntiholomorphic φ := by
  have hsmooth : ∀ p : X, p ∉ c₁.coneSet → RiemannSurface.IsAntiholomorphicAt φ p := by
    intro p hp
    let x : {q : X // q ∉ c₁.coneSet} := ⟨p, hp⟩
    let y : {q : Y // q ∉ c₂.coneSet} := ⟨φ p, mt (hcone p).mpr hp⟩
    obtain ⟨_, e₁, _, he₁_max, hx₁_src, he₁x, _, h_iso₁, hderiv₁⟩ := c₁.hasConeChart x.1
    obtain ⟨a₁, _, hev₁⟩ := (hderiv₁ x hx₁_src).2 rfl
    obtain ⟨z₁, hz₁⟩ := eventually_eq_affine_of_hasDerivAt_const hev₁
    obtain ⟨_, e₂, _, he₂_max, hy₂_src, he₂y, _, _, hderiv₂⟩ := c₂.hasConeChart y.1
    obtain ⟨a₂, ha₂_ne, hev₂⟩ := (hderiv₂ y hy₂_src).2 rfl
    obtain ⟨z₂, hz₂⟩ := eventually_eq_affine_of_hasDerivAt_const hev₂
    obtain ⟨A, B, _, hflat_ev⟩ := hflat x
    have hx₁_tgt : (0 : ℂ) ∈ e₁.target := he₁x ▸ e₁.map_source hx₁_src
    have he₁_symm0 : e₁.symm 0 = x.1 := by rw [← he₁x, e₁.left_inv hx₁_src]
    have ht_symm : Tendsto e₁.symm (𝓝 (0 : ℂ)) (𝓝 x.1) :=
      he₁_symm0 ▸ e₁.continuousAt_symm hx₁_tgt
    obtain ⟨U_fl, hU_fl, hU_open, hxU⟩ := eventually_nhds_iff.mp hflat_ev
    obtain ⟨V_fl, hV_open, hVU⟩ := isOpen_induced_iff.mp hU_open
    have hxV : x.1 ∈ V_fl := by
      have hx_pre : x ∈ Subtype.val ⁻¹' V_fl := hVU.symm ▸ hxU
      exact hx_pre
    have ht_φ : Tendsto (φ ∘ e₁.symm) (𝓝 (0 : ℂ)) (𝓝 y.1) :=
      φ.continuous.continuousAt.tendsto.comp ht_symm
    have ht_e₂ : Tendsto (e₂ ∘ φ ∘ e₁.symm) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) :=
      (he₂y ▸ (e₂.continuousAt hy₂_src).tendsto).comp ht_φ
    have hev_aff : (fun w : ℂ ↦ starRingEnd ℂ (e₂ (φ (e₁.symm w)))) =ᶠ[𝓝 (e₁ p)]
        fun w : ℂ ↦ (starRingEnd ℂ a₂)⁻¹ *
          (starRingEnd ℂ A * (a₁ * w + z₁) + starRingEnd ℂ B - starRingEnd ℂ z₂) := by
      rw [he₁x]
      filter_upwards [e₁.open_target.mem_nhds hx₁_tgt, ht_symm.eventually (hV_open.mem_nhds hxV),
        ht_φ.eventually (e₂.open_source.mem_nhds hy₂_src),
        hz₁, ht_e₂.eventually hz₂] with w hw_tgt hwV hw_e₂ hw_z₁ hw_z₂
      have hq_not : e₁.symm w ∉ c₁.coneSet :=
        fun hqc ↦ x.2 (h_iso₁ _ (e₁.map_target hw_tgt) hqc ▸ hqc)
      have hφq_not : φ (e₁.symm w) ∉ c₂.coneSet := mt (hcone _).mpr hq_not
      have hfl_w : (@chartAt ℂ _ _ _ c₂.flatAtlas y) ⟨φ (e₁.symm w), hφq_not⟩ =
          A * starRingEnd ℂ ((@chartAt ℂ _ _ _ c₁.flatAtlas x) ⟨e₁.symm w, hq_not⟩) + B :=
        hU_fl ⟨e₁.symm w, hq_not⟩ (hVU ▸ hwV)
      have hpb₁ : (@chartAt ℂ _ _ _ c₁.flatAtlas x) ⟨e₁.symm w, hq_not⟩ = a₁ * w + z₁ := by
        rwa [TauCeti.pullbackChart_apply_of_not_mem hq_not] at hw_z₁
      have he₂_left := e₂.left_inv hw_e₂
      have hnot_symm₂ : e₂.symm (e₂ (φ (e₁.symm w))) ∉ c₂.coneSet := he₂_left.symm ▸ hφq_not
      have hpb₂ : (@chartAt ℂ _ _ _ c₂.flatAtlas y) ⟨φ (e₁.symm w), hφq_not⟩ =
          a₂ * e₂ (φ (e₁.symm w)) + z₂ := by
        have hw_z₂' := hw_z₂; dsimp only [Function.comp_apply] at hw_z₂'
        rw [TauCeti.pullbackChart_apply_of_not_mem hnot_symm₂] at hw_z₂'
        exact (congrArg (@chartAt ℂ _ _ _ c₂.flatAtlas y) (show
          (⟨φ (e₁.symm w), hφq_not⟩ : {q : Y // q ∉ c₂.coneSet}) =
            ⟨e₂.symm (e₂ (φ (e₁.symm w))), hnot_symm₂⟩ from Subtype.ext he₂_left.symm)).trans
          hw_z₂'
      rw [hpb₁, hpb₂] at hfl_w
      have hconj := congrArg (starRingEnd ℂ) hfl_w
      simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
      have ha₂_conj_ne : starRingEnd ℂ a₂ ≠ 0 :=
        map_ne_zero_iff _ (RingHom.injective _) |>.mpr ha₂_ne
      field_simp [ha₂_conj_ne]; linear_combination hconj
    have hdiff_aff : DifferentiableAt ℂ
        (fun w : ℂ ↦ (starRingEnd ℂ a₂)⁻¹ *
          (starRingEnd ℂ A * (a₁ * w + z₁) + starRingEnd ℂ B - starRingEnd ℂ z₂)) (e₁ p) :=
      DifferentiableAt.const_mul
        (((differentiableAt_id.const_mul a₁ |>.add_const z₁).const_mul (starRingEnd ℂ A)
          |>.add_const (starRingEnd ℂ B)).sub_const (starRingEnd ℂ z₂))
        (starRingEnd ℂ a₂)⁻¹
    exact (RiemannSurface.isAntiholomorphicAt_iff_of_mem_maximalAtlas
      he₁_max he₂_max hx₁_src hy₂_src).mpr
      ⟨φ.continuous.continuousAt, hdiff_aff.congr_of_eventuallyEq hev_aff⟩
  intro p
  by_cases hp : p ∉ c₁.coneSet
  · exact hsmooth p hp
  · rw [not_not] at hp
    obtain ⟨_, e₁, _, he₁_max, hp_src, _, _, h_iso₁, _⟩ := c₁.hasConeChart p
    let e₂ := chartAt ℂ (φ p)
    have he₂_max : e₂ ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Y :=
      IsManifold.chart_mem_maximalAtlas (φ p)
    have hφp_src := mem_chart_source ℂ (φ p); have hp_tgt := e₁.map_source hp_src
    have ht_φ : Tendsto (φ ∘ e₁.symm) (𝓝 (e₁ p)) (𝓝 (φ p)) :=
      φ.continuous.continuousAt.tendsto.comp
        (by simpa only [e₁.left_inv hp_src] using (e₁.continuousAt_symm hp_tgt).tendsto)
    have hcont : ContinuousAt (fun w : ℂ ↦ starRingEnd ℂ (e₂ (φ (e₁.symm w)))) (e₁ p) :=
      Complex.continuous_conj.continuousAt.comp (ContinuousAt.comp_of_eq (e₂.continuousAt hφp_src)
        (ContinuousAt.comp_of_eq φ.continuous.continuousAt (e₁.continuousAt_symm hp_tgt)
          (e₁.left_inv hp_src)) (by simp [e₁.left_inv hp_src]))
    have hpunct : ∀ᶠ w in 𝓝[≠] (e₁ p),
        DifferentiableAt ℂ (fun z : ℂ ↦ starRingEnd ℂ (e₂ (φ (e₁.symm z)))) w := by
      refine eventually_nhdsWithin_iff.mpr ?_
      filter_upwards [e₁.open_target.mem_nhds hp_tgt,
        ht_φ.eventually (e₂.open_source.mem_nhds hφp_src)] with w hw_tgt hw_e₂ hw_ne
      have he₁q : e₁ (e₁.symm w) = w := e₁.right_inv hw_tgt
      have hq_not : e₁.symm w ∉ c₁.coneSet := fun hqc ↦
        hw_ne (Set.mem_singleton_iff.mpr (by rw [← he₁q, h_iso₁ _ (e₁.map_target hw_tgt) hqc]))
      have hanti_q := (RiemannSurface.isAntiholomorphicAt_iff_of_mem_maximalAtlas
        he₁_max he₂_max (e₁.map_target hw_tgt) hw_e₂).mp (hsmooth _ hq_not)
      simpa only [he₁q] using hanti_q.2
    exact (RiemannSurface.isAntiholomorphicAt_iff_of_mem_maximalAtlas
      he₁_max he₂_max hp_src hφp_src).mpr ⟨φ.continuous.continuousAt,
      (Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt
        hpunct hcont).differentiableAt⟩

/-- Any homeomorphism `φ : S₁ ≃ₜ S₂` between Hausdorff polyhedral surfaces preserving cone sets and
acting locally by orientation-preserving complex similarities `z ↦ a * z + b` (`a ≠ 0`) between
flat charts maps `g₁.localOrientation x` to `g₂.localOrientation (φ x)` at every point. -/
theorem localOrientation_map_of_flat_similarity
    {S₁ S₂ : Type} [TopologicalSpace S₁] [T2Space S₁] [TopologicalSpace S₂] [T2Space S₂]
    {V₁ V₂ : Type*} {embed₁ : V₁ ↪ S₁} {embed₂ : V₂ ↪ S₂}
    (g₁ : PolyhedralMetric S₁ embed₁) (g₂ : PolyhedralMetric S₂ embed₂) (φ : S₁ ≃ₜ S₂)
    (hcone : ∀ p : S₁, p ∈ g₁.coneSet ↔ φ p ∈ g₂.coneSet)
    (hflat : ∀ x : g₁.SmoothLocus,
      let y : g₂.SmoothLocus := ⟨φ x.1, mt (hcone x.1).mpr x.2⟩
      ∃ (a b : ℂ), a ≠ 0 ∧
        ∀ᶠ z : g₁.SmoothLocus in 𝓝 x,
          g₂.flatChartAt y ⟨φ z.1, mt (hcone z.1).mpr z.2⟩ =
            a * g₁.flatChartAt x z + b)
    (x : S₁) :
    φ.isOpenEmbedding.localOrientationEquiv x 2 (g₁.localOrientation x) =
      g₂.localOrientation (φ x) := by
  have hcone_conj : ∀ p : S₁, p ∈ g₁.coneSet ↔
      φ p ∈ (conjPolyhedralMetric g₂).coneSet := fun p ↦ by
    rw [coneSet_conjPolyhedralMetric]; exact hcone p
  have hanti₁ : @RiemannSurface.IsAntiholomorphic S₁ S₂ _ g₁.chartedSpace _
      (conjPolyhedralMetric g₂).chartedSpace φ := by
    refine @isAntiholomorphic_of_flat_conj_coneSurface S₁ S₂ _ g₁.chartedSpace g₁.isManifold
      _ (conjPolyhedralMetric g₂).chartedSpace (conjPolyhedralMetric g₂).isManifold
      g₁.coneSurface (conjPolyhedralMetric g₂).coneSurface φ hcone_conj fun x₀ ↦ ?_
    obtain ⟨a, b, ha, hm⟩ := hflat x₀
    refine ⟨starRingEnd ℂ a, starRingEnd ℂ b,
      map_ne_zero_iff _ (RingHom.injective _) |>.mpr ha, ?_⟩
    filter_upwards [hm] with z hz
    have hyc : φ x₀.1 ∉ (conjPolyhedralMetric g₂).coneSet := mt (hcone_conj x₀.1).mpr x₀.2
    have hzc : φ z.1 ∉ (conjPolyhedralMetric g₂).coneSet := mt (hcone_conj z.1).mpr z.2
    change (conjPolyhedralMetric g₂).flatChartAt ⟨φ x₀.1, hyc⟩ ⟨φ z.1, hzc⟩ =
      starRingEnd ℂ a * starRingEnd ℂ (g₁.flatChartAt x₀ z) + starRingEnd ℂ b
    rw [flatChartAt_conjPolyhedralMetric_apply g₂ hyc hzc, hz, map_add, map_mul]
  have hcone_symm : ∀ q : S₂, q ∈ (conjPolyhedralMetric g₂).coneSet ↔
      φ.symm q ∈ g₁.coneSet := fun q ↦ by
    rw [coneSet_conjPolyhedralMetric, hcone (φ.symm q), φ.apply_symm_apply]
  have hanti₂ : @RiemannSurface.IsAntiholomorphic S₂ S₁ _
      (conjPolyhedralMetric g₂).chartedSpace _ g₁.chartedSpace φ.symm := by
    refine @isAntiholomorphic_of_flat_conj_coneSurface S₂ S₁ _
      (conjPolyhedralMetric g₂).chartedSpace (conjPolyhedralMetric g₂).isManifold
      _ g₁.chartedSpace g₁.isManifold (conjPolyhedralMetric g₂).coneSurface g₁.coneSurface
      φ.symm hcone_symm fun y₀ ↦ ?_
    have hy₂ : y₀.1 ∉ g₂.coneSet := fun h : y₀.1 ∈ g₂.coneSet ↦
      y₀.2 (by change y₀.1 ∈ (conjPolyhedralMetric g₂).coneSet; rwa [coneSet_conjPolyhedralMetric])
    let x₀ : g₁.SmoothLocus := ⟨φ.symm y₀.1, mt (hcone_symm y₀.1).mpr y₀.2⟩
    have hy_eq : (⟨φ x₀.1, mt (hcone x₀.1).mpr x₀.2⟩ : g₂.SmoothLocus) = ⟨y₀.1, hy₂⟩ :=
      Subtype.ext (φ.apply_symm_apply y₀.1)
    obtain ⟨a, b, ha, hm⟩ := hflat x₀
    have hcont : Continuous (fun w : (conjPolyhedralMetric g₂).SmoothLocus ↦
        (⟨φ.symm w.1, mt (hcone_symm w.1).mpr w.2⟩ : g₁.SmoothLocus)) :=
      (φ.symm.continuous.comp continuous_subtype_val).subtype_mk _
    refine ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, ?_⟩
    filter_upwards [hcont.continuousAt.eventually hm] with w hw
    have hw₂ : w.1 ∉ g₂.coneSet := fun h : w.1 ∈ g₂.coneSet ↦
      w.2 (by change w.1 ∈ (conjPolyhedralMetric g₂).coneSet; rwa [coneSet_conjPolyhedralMetric])
    have hw_sub : (⟨φ (φ.symm w.1), mt (hcone (φ.symm w.1)).mpr
        (mt (hcone_symm w.1).mpr w.2)⟩ : g₂.SmoothLocus) = ⟨w.1, hw₂⟩ :=
      Subtype.ext (φ.apply_symm_apply w.1)
    have hw' : g₂.flatChartAt ⟨y₀.1, hy₂⟩ ⟨w.1, hw₂⟩ =
        a * g₁.flatChartAt x₀ ⟨φ.symm w.1, mt (hcone_symm w.1).mpr w.2⟩ + b := by
      have hw0 : g₂.flatChartAt ⟨φ x₀.1, mt (hcone x₀.1).mpr x₀.2⟩
          ⟨φ (φ.symm w.1), mt (hcone (φ.symm w.1)).mpr (mt (hcone_symm w.1).mpr w.2)⟩ =
          a * g₁.flatChartAt x₀ ⟨φ.symm w.1, mt (hcone_symm w.1).mpr w.2⟩ + b := hw
      simpa only [hy_eq, hw_sub] using hw0
    change g₁.flatChartAt x₀ ⟨φ.symm w.1, mt (hcone_symm w.1).mpr w.2⟩ =
      a⁻¹ * starRingEnd ℂ ((conjPolyhedralMetric g₂).flatChartAt ⟨y₀.1, y₀.2⟩ ⟨w.1, w.2⟩) +
        -(a⁻¹ * b)
    rw [flatChartAt_conjPolyhedralMetric_apply g₂ y₀.2 w.2, Complex.conj_conj, hw']
    field_simp [ha]; ring
  have hcomap := @RiemannSurface.homologicalOrientation_comap_of_isAntiholomorphic
    S₁ S₂ _ _ g₁.chartedSpace g₁.isManifold _ _ (conjPolyhedralMetric g₂).chartedSpace
    (conjPolyhedralMetric g₂).isManifold φ hanti₁ hanti₂
  have hpt := (@comap_homeomorph_eq_iff_forall S₁ S₂ _ _ _ _ g₁.chartedSpace
    (conjPolyhedralMetric g₂).chartedSpace (-g₁.homologicalOrientation)
    (conjPolyhedralMetric g₂).homologicalOrientation φ).mp hcomap x
  change φ.isOpenEmbedding.localOrientationEquiv x 2 (-g₁.localOrientation x) =
    (conjPolyhedralMetric g₂).localOrientation (φ x) at hpt
  rw [IsOpenEmbedding.localOrientationEquiv_neg, localOrientation_conjPolyhedralMetric] at hpt
  exact neg_inj.mp hpt

/-- Positive scalar rescaling `g.scale c hc` (`0 < c`) preserves `localOrientation` at every point.
-/
@[simp, grind =]
theorem PolyhedralMetric.localOrientation_scale {S : Type} [TopologicalSpace S] [T2Space S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) (c : ℝ) (hc : 0 < c) (x : S) :
    (g.scale c hc).localOrientation x = g.localOrientation x := by
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hmap := localOrientation_map_of_flat_similarity g (g.scale c hc) (Homeomorph.refl S)
    (fun p ↦ by simp [PolyhedralMetric.coneSet_scale])
    (fun x₀ ↦ ⟨(c : ℂ), 0, hc0, Filter.Eventually.of_forall fun z ↦ by
      rw [PolyhedralMetric.flatChartAt_scale_apply, add_zero]
      rfl⟩)
    x
  rw [localOrientationEquiv_homeomorph_refl] at hmap
  exact hmap.symm

/-- Any homeomorphism `φ : S₁ ≃ₜ S₂` preserving cone sets and acting locally by
`EuclideanMotion2D` transitions between flat charts maps `g₁.localOrientation x` to
`g₂.localOrientation (φ x)`. -/
theorem localOrientation_map_of_flat_smul
    {S₁ S₂ : Type} [TopologicalSpace S₁] [T2Space S₁] [TopologicalSpace S₂] [T2Space S₂]
    {V₁ V₂ : Type*} {embed₁ : V₁ ↪ S₁} {embed₂ : V₂ ↪ S₂}
    (g₁ : PolyhedralMetric S₁ embed₁) (g₂ : PolyhedralMetric S₂ embed₂) (φ : S₁ ≃ₜ S₂)
    (hcone : ∀ p : S₁, p ∈ g₁.coneSet ↔ φ p ∈ g₂.coneSet)
    (hflat : ∀ x : g₁.SmoothLocus,
      let y : g₂.SmoothLocus := ⟨φ x.1, mt (hcone x.1).mpr x.2⟩
      ∃ m : TauCeti.EuclideanMotion2D,
        ∀ᶠ z : g₁.SmoothLocus in 𝓝 x,
          g₂.flatChartAt y ⟨φ z.1, mt (hcone z.1).mpr z.2⟩ =
            m • g₁.flatChartAt x z)
    (x : S₁) :
    φ.isOpenEmbedding.localOrientationEquiv x 2 (g₁.localOrientation x) =
      g₂.localOrientation (φ x) := by
  refine localOrientation_map_of_flat_similarity g₁ g₂ φ hcone (fun x₀ ↦ ?_) x
  obtain ⟨m, hm⟩ := hflat x₀
  refine ⟨(m.rot : ℂ), m.trans, Circle.coe_ne_zero m.rot, ?_⟩
  filter_upwards [hm] with z hz
  rwa [TauCeti.EuclideanMotion2D.smul_def] at hz

/-- Functoriality of `IsOpenEmbedding.localOrientationEquiv` under `Homeomorph.trans`. -/
theorem localOrientationEquiv_homeomorph_trans {X Y Z : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] [TopologicalSpace Z] [T1Space Z]
    (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) (x : X) (z : TauCeti.LocalOrientation X x 2) :
    (e₁.trans e₂).isOpenEmbedding.localOrientationEquiv x 2 z =
      e₂.isOpenEmbedding.localOrientationEquiv (e₁ x) 2
        (e₁.isOpenEmbedding.localOrientationEquiv x 2 z) := by
  have hcomp : ∀ (f : X → Z) (hf : f = e₂ ∘ e₁) (hemb : IsOpenEmbedding f),
      HEq (hemb.localOrientationEquiv x 2 z)
        (e₂.isOpenEmbedding.localOrientationEquiv (e₁ x) 2
          (e₁.isOpenEmbedding.localOrientationEquiv x 2 z)) := by
    rintro _ rfl hemb
    rw [Subsingleton.elim hemb (e₂.isOpenEmbedding.comp e₁.isOpenEmbedding),
      ← IsOpenEmbedding.localOrientationEquiv_trans]
    rfl
  exact eq_of_heq (hcomp (e₁.trans e₂) rfl (e₁.trans e₂).isOpenEmbedding)

/-- Orientation compatibility transfers across any local `EuclideanMotion2D` isometry `φ : S ≃ₜ S`
between `g₁` and `g₂` when `T₂.G = T₁.G` and `T₂.surfHomeomorph` agrees with
`T₁.surfHomeomorph.trans φ`. -/
theorem GeodesicTriangulation.isOrientationCompatible_of_flat_smul
    {S : Type} [TopologicalSpace S] {V : Type*} {embed : V ↪ S}
    {g₁ g₂ : PolyhedralMetric S embed}
    (T₁ : GeodesicTriangulation g₁) (T₂ : GeodesicTriangulation g₂)
    (hG : T₁.G = T₂.G) (φ : S ≃ₜ S)
    (hcone : ∀ p : S, p ∈ g₁.coneSet ↔ φ p ∈ g₂.coneSet)
    (hflat : ∀ x : g₁.SmoothLocus,
      let y : g₂.SmoothLocus := ⟨φ x.1, mt (hcone x.1).mpr x.2⟩
      ∃ m : TauCeti.EuclideanMotion2D,
        ∀ᶠ z : g₁.SmoothLocus in 𝓝 x,
          g₂.flatChartAt y ⟨φ z.1, mt (hcone z.1).mpr z.2⟩ =
            m • g₁.flatChartAt x z)
    (hsurf : HEq T₂.surfHomeomorph (T₁.surfHomeomorph.trans φ)) :
    T₁.IsOrientationCompatible → T₂.IsOrientationCompatible := by
  rcases T₁ with ⟨G₁, hconn₁, htri₁, ve₁, sh₁, shv₁, el₁, eadm₁, vca₁, ge₁, ff₁⟩
  rcases T₂ with ⟨G₂, hconn₂, htri₂, ve₂, sh₂, shv₂, el₂, eadm₂, vca₂, ge₂, ff₂⟩
  dsimp only at hG hsurf
  cases hG
  cases Subsingleton.elim hconn₁ hconn₂
  cases Subsingleton.elim htri₁ htri₂
  cases eq_of_heq hsurf
  have ht2 : T2Space S := sh₁.symm.isEmbedding.t2Space
  have ht1 : T1Space S := @t1Space_of_t2Space S _ ht2
  intro hori₁
  rw [@GeodesicTriangulation.isOrientationCompatible_iff S _ ht2] at hori₁ ⊢
  intro x
  have hcomp := @localOrientationEquiv_homeomorph_trans _ S S _ _ ht1 _ ht1 sh₁ φ x
    ((@GeodesicTriangulation.mk S _ V embed g₁ G₁ hconn₁ htri₁ ve₁ sh₁ shv₁ el₁ eadm₁ vca₁
      ge₁ ff₁).ribbonOrientation x)
  change (@IsOpenEmbedding.localOrientationEquiv _ S _ _ ht1 (sh₁.trans φ)
      (sh₁.trans φ).isOpenEmbedding x 2)
      ((@GeodesicTriangulation.mk S _ V embed g₁ G₁ hconn₁ htri₁ ve₁ sh₁ shv₁ el₁ eadm₁ vca₁
        ge₁ ff₁).ribbonOrientation x) =
    (@PolyhedralMetric.localOrientation S _ ht2 V embed g₂) (φ (sh₁ x))
  rw [hcomp, hori₁ x]
  exact @localOrientation_map_of_flat_smul S S _ ht2 _ ht2 V V embed embed g₁ g₂ φ hcone hflat
    (sh₁ x)

private lemma localOrientationEquiv_homotopic_id {X : Type} [TopologicalSpace X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X] [Nonempty X] [ChartedSpace ℂ X]
    (o : TauCeti.HomologicalOrientation X ℂ 2) (φ : X ≃ₜ X)
    (H : ContinuousMap.Homotopy ⟨φ, φ.continuous⟩ (ContinuousMap.id X)) (x : X) :
    φ.isOpenEmbedding.localOrientationEquiv x 2 (o x) = o (φ x) := by
  have hcomap : o.comap φ.isOpenEmbedding = o := by
    rw [comap_eq_iff_degree_eq_one o o Complex.finrank_real_complex φ,
      o.degree_eq_of_homotopy o Complex.finrank_real_complex Complex.finrank_real_complex
        H H.continuous.isProperMap,
      o.degree_id Complex.finrank_real_complex]
  exact (comap_homeomorph_eq_iff_forall o o φ).mp hcomap x

/-- Any self-homeomorphism `φ : S ≃ₜ S` homotopic to `id_S` on a compact, Hausdorff, connected,
nonempty surface `S` preserves `g.localOrientation`. -/
theorem PolyhedralMetric.localOrientation_map_of_homotopic_id
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S] [Nonempty S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) (φ : S ≃ₜ S)
    (H : ContinuousMap.Homotopy ⟨φ, φ.continuous⟩ (ContinuousMap.id S)) (x : S) :
    φ.isOpenEmbedding.localOrientationEquiv x 2 (g.localOrientation x) =
      g.localOrientation (φ x) := by
  exact @localOrientationEquiv_homotopic_id S _ _ _ _ _ g.chartedSpace g.homologicalOrientation φ H
    x

/-- On a compact, Hausdorff, connected, nonempty surface `S`, any two marked-isometric polyhedral
metrics induce the **exact same** canonical local orientation at every point of `S`. -/
theorem IsMarkedIsometric.localOrientation_eq
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S] [Nonempty S]
    {V : Type*} {embed : V ↪ S} {g₁ g₂ : PolyhedralMetric S embed}
    (h : IsMarkedIsometric g₁ g₂) :
    g₁.localOrientation = g₂.localOrientation := by
  rw [isMarkedIsometric_def] at h
  obtain ⟨φ, hcone, ⟨H⟩, -, hflat⟩ := h
  ext x : 1
  apply (φ.isOpenEmbedding.localOrientationEquiv x 2).injective
  have h1 := localOrientation_map_of_flat_smul g₁ g₂ φ hcone hflat x
  have h2 := g₂.localOrientation_map_of_homotopic_id φ H.toHomotopy x
  exact h1.trans h2.symm

/-- On any compact, Hausdorff, connected, nonempty surface `S`, `conjPolyhedralMetric g` is never
marked-isometric to any positive scalar multiple `g.scale a ha` (`0 < a`). -/
theorem not_isMarkedIsometric_conjPolyhedralMetric_scale
    {S : Type} [TopologicalSpace S] [CompactSpace S] [T2Space S] [ConnectedSpace S] [Nonempty S]
    {V : Type*} {embed : V ↪ S} (g : PolyhedralMetric S embed) {a : ℝ} (ha : 0 < a) :
    ¬ IsMarkedIsometric (conjPolyhedralMetric g) (g.scale a ha) := by
  intro hiso
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have heq := congrFun hiso.localOrientation_eq x₀
  rw [localOrientation_conjPolyhedralMetric, PolyhedralMetric.localOrientation_scale] at heq
  exact g.localOrientation_ne_neg x₀ heq.symm

/-! ### Part 4: Concrete Orientation-Compatible Producers and Separating Witnesses -/

private lemma isOrientationCompatible_of_eq_equilateral {G : PaperLib.RibbonGraph.{0}}
    (hconn : G.IsConnected) (htri : G.IsTriangulation)
    (g : PolyhedralMetric (TauCeti.EquilateralSurface G hconn) (equilateralVertexEmbed hconn))
    (T : GeodesicTriangulation g)
    (hG : T.G = G)
    (hsh : HEq T.surfHomeomorph (Homeomorph.refl (TauCeti.EquilateralSurface G hconn)))
    (hcs : g.chartedSpace =
      TauCeti.equilateralChartedSpace hconn (faceDegree_ge_three_of_isTriangulation htri))
    (hhm : HEq g.isManifold
      (TauCeti.equilateralIsManifold hconn (faceDegree_ge_three_of_isTriangulation htri))) :
    T.IsOrientationCompatible := by
  rcases g with ⟨cs', hm', csurf', hsub'⟩
  rcases T with ⟨G', hconn', htri', ve', sh', shv', el', eadm', vca', ge', ff'⟩
  dsimp only at hG hsh hcs hhm
  cases hG; cases Subsingleton.elim hconn' hconn; cases Subsingleton.elim htri' htri
  cases eq_of_heq hsh; cases hcs; cases eq_of_heq hhm
  rw [GeodesicTriangulation.isOrientationCompatible_iff]
  intro x; rw [localOrientationEquiv_homeomorph_refl]; rfl

/-- Every canonical equilateral geodesic triangulation `equilateralGeodesicTriangulation hconn htri`
is orientation-compatible with `equilateralPolyhedralMetric hconn htri`. -/
theorem isOrientationCompatible_equilateralGeodesicTriangulation
    {G : PaperLib.RibbonGraph.{0}} (hconn : G.IsConnected) (htri : G.IsTriangulation) :
    (equilateralGeodesicTriangulation hconn htri).IsOrientationCompatible :=
  isOrientationCompatible_of_eq_equilateral hconn htri
    (equilateralPolyhedralMetric hconn htri)
    (equilateralGeodesicTriangulation hconn htri)
    (equilateralGeodesicTriangulation_G hconn htri)
    (equilateralGeodesicTriangulation_surfHomeomorph_heq hconn htri)
    (equilateralPolyhedralMetric_chartedSpace hconn htri)
    (equilateralPolyhedralMetric_isManifold_heq hconn htri)

/-- Concrete `[Nontrivial tetraRibbonGraph.Vertex]` positive producer ($\chi = 2$, `4` vertices):
the tetrahedral equilateral geodesic triangulation is orientation-compatible. -/
theorem isOrientationCompatible_tetraGeodesicTriangulation :
    (equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
      isTriangulation_tetraRibbonGraph).IsOrientationCompatible :=
  isOrientationCompatible_equilateralGeodesicTriangulation
    isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph

/-- Concrete `[Nontrivial torusTriRibbonGraph.Vertex]` positive producer ($\chi = 0$, `2` vertices):
the toroidal `(4, 8)` equilateral geodesic triangulation is orientation-compatible. -/
theorem isOrientationCompatible_torusGeodesicTriangulation :
    (equilateralGeodesicTriangulation isConnected_torusTriRibbonGraph
      isTriangulation_torusTriRibbonGraph).IsOrientationCompatible :=
  isOrientationCompatible_equilateralGeodesicTriangulation
    isConnected_torusTriRibbonGraph isTriangulation_torusTriRibbonGraph

/-- Concrete `[Nontrivial genusTwoTriRibbonGraph.Vertex]` positive producer ($\chi = -2$, `2`
vertices): the genus-`2` `(12, 12)` equilateral geodesic triangulation is orientation-compatible. -/
theorem isOrientationCompatible_genusTwoGeodesicTriangulation :
    (equilateralGeodesicTriangulation isConnected_genusTwoTriRibbonGraph
      isTriangulation_genusTwoTriRibbonGraph).IsOrientationCompatible :=
  isOrientationCompatible_equilateralGeodesicTriangulation
    isConnected_genusTwoTriRibbonGraph isTriangulation_genusTwoTriRibbonGraph

/-- Concrete `[Nontrivial tetraRibbonGraph.Vertex]` separating witness: the conjugate tetrahedral
geodesic triangulation is Delaunay yet fails `IsOrientationCompatible`. -/
theorem tetra_conjGeodesicTriangulation_not_isOrientationCompatible :
    let T := conjGeodesicTriangulation
      (equilateralGeodesicTriangulation isConnected_tetraRibbonGraph
        isTriangulation_tetraRibbonGraph)
    T.IsDelaunay ∧ ¬ T.IsOrientationCompatible :=
  ⟨(isDelaunay_conjGeodesicTriangulation_iff _).mpr
      (isDelaunay_equilateralGeodesicTriangulation
        isConnected_tetraRibbonGraph isTriangulation_tetraRibbonGraph),
    not_isOrientationCompatible_conjGeodesicTriangulation
      isOrientationCompatible_tetraGeodesicTriangulation⟩

end DiscreteConformal

namespace PaperLib.DiscreteConformal

/-- Orientation preservation of a geodesic triangulation `T` (alias of
`DiscreteConformal.GeodesicTriangulation.IsOrientationCompatible`). -/
abbrev IsOrientationPreserving {S : Type} [TopologicalSpace S] {V : Type*}
    {embed : V ↪ S} {g : DiscreteConformal.PolyhedralMetric S embed}
    (T : DiscreteConformal.GeodesicTriangulation g) : Prop :=
  T.IsOrientationCompatible

end PaperLib.DiscreteConformal

end
