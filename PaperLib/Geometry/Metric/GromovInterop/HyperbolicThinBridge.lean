module

public import PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic
public import PaperLib.Analysis.GromovHyperbolicDomains.ThinTriangles
public import PaperLib.GroupTheory.GeometricGroupTheory.RoughlyGeodesic
public import PaperLib.Topology.MetricSpace.GromovHyperbolic
public import PaperLib.Topology.MetricSpace.QuasiIsometry
public import Mathlib.Topology.MetricSpace.GromovProduct

/-!
# Gromov Four-Point Products, Thin Geodesic Triangles, and Geodesic Quasi-Isometry Bridges

This module establishes cross-stack quantitative and qualitative interoperability bridges across the
metric and geodesic Gromov-hyperbolicity hierarchies:

1. **Cross-stack predicate and rough-isometry unification**: exact equivalences uniting
   `Metric.IsGromovHyperbolicWith` with `Metric.IsDeltaHyperbolic`,
   `Metric.IsGromovHyperbolic` with `Metric.IsGromovHyperbolicSpace`
   (`Geometry.GromovInterop.isGromovHyperbolic_domain_bridge`), and
   `Metric.IsRoughIsometricEmbedding` with `Metric.IsRoughIsometry`, together with single-basepoint
   doubling (`2δ` in the Gromov product and `4δ` in the four-point distance sum).
2. **Quantitative four-point and thin/slim geodesic triangle bridges**: explicit two-way bounds with
   sharp constants (`Geometry.GromovInterop.thinTriangles_of_fourPoint_geodesic`,
   `Geometry.GromovInterop.fourPoint_of_thinTriangles_explicit`,
   `Geometry.GromovInterop.fourPoint_three_mul_of_ripsHyperbolic`, and
   `Geometry.GromovInterop.fourPoint_four_mul_of_ripsHyperbolic`) relating Gromov's four-point
   inequality, tripod `δ`-thin triangles, and Rips `δ`-slim triangles on geodesic spaces.
3. **Isometric, rough-similarity, and quasi-isometric transfer**: exact-constant isometric
   invariance of `Metric.IsThinHyperbolic` and `Metric.IsRipsHyperbolic`, quantitative
   rough-similarity pullback of `Metric.IsGromovHyperbolicWith`, upgrading geodesic spaces to
   `1`-roughly geodesic spaces, and full quasi-isometry invariance of Gromov, tripod-thin, and Rips
   hyperbolicity on geodesic spaces.
4. **Universe-polymorphic branching geodesic metric-tree witness**: the continuous ray-star tree
   `Geometry.GromovInterop.RayStarTree ι` (`Option (ι × (0, ∞))`), proved to be a geodesic metric
   space that is `0`-hyperbolic in all four senses
   (`Geometry.GromovInterop.treeMetric_zero_hyperbolic_witness`), quasi-isometric to
   `Metric.ThreeRayStar` at valence `3`, and non-elementarily hyperbolic (hence not
   quasi-isometrically embeddable into `ℝ`), contrasted with planar obstructions on `ℝ × ℝ`.

## Main declarations

* `Geometry.GromovInterop.isGromovHyperbolicWith_domain_bridge`
* `Geometry.GromovInterop.isGromovHyperbolic_domain_bridge`
* `Geometry.GromovInterop.isRoughIsometricEmbedding_iff_isRoughIsometry`
* `Geometry.GromovInterop.fourPoint_two_mul_of_basepoint`
* `Geometry.GromovInterop.thinTriangles_of_fourPoint_geodesic`
* `Geometry.GromovInterop.fourPoint_of_thinTriangles_explicit`
* `Geometry.GromovInterop.fourPoint_three_mul_of_ripsHyperbolic`
* `Geometry.GromovInterop.fourPoint_four_mul_of_ripsHyperbolic`
* `Geometry.GromovInterop.gromovHyperbolic_cross_stack_tfae`
* `Geometry.GromovInterop.isRoughlyGeodesicWith_one_of_isGeodesicSpace`
* `Geometry.GromovInterop.isGromovHyperbolic_iff_of_isQuasiIsometric_geodesic`
* `Geometry.GromovInterop.RayStarTree`
* `Geometry.GromovInterop.treeMetric_zero_hyperbolic_witness`
* `Geometry.GromovInterop.not_isElementarilyEmbeddable_rayStarTree_fin_three`
-/

public section

open Metric Set

namespace Geometry.GromovInterop

/-! ### 1. Cross-Stack Gromov-Hyperbolicity and Rough-Isometry Bridges -/

section DomainPredicateEquiv

/-- Exact quantitative equivalence between `Metric.IsGromovHyperbolicWith δ X` and
`Metric.IsDeltaHyperbolic X δ` on any pseudometric space `X`. -/
@[grind =]
theorem isGromovHyperbolicWith_domain_bridge (δ : ℝ) (X : Type*) [PseudoMetricSpace X] :
    Metric.IsGromovHyperbolicWith δ X ↔ Metric.IsDeltaHyperbolic X δ := by
  rfl

/-- Exact qualitative equivalence between `Metric.IsGromovHyperbolic X` and
`Metric.IsGromovHyperbolicSpace X` on any pseudometric space `X`. -/
theorem isGromovHyperbolic_domain_bridge (X : Type*) [PseudoMetricSpace X] :
    Metric.IsGromovHyperbolic X ↔ Metric.IsGromovHyperbolicSpace X := by
  rw [Metric.isGromovHyperbolic_iff, Metric.isGromovHyperbolicSpace_iff]
  rfl

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Exact equivalence between `Metric.IsRoughIsometricEmbedding C f` and
`Metric.IsRoughIsometry f C` for maps between pseudometric spaces. -/
@[grind =]
theorem isRoughIsometricEmbedding_iff_isRoughIsometry {C : ℝ} {f : X → Y} :
    Metric.IsRoughIsometricEmbedding C f ↔ Metric.IsRoughIsometry f C := by
  rw [Metric.isRoughIsometricEmbedding_iff_abs, Metric.isRoughIsometry_iff]

/-- Single-basepoint Gromov-product criterion with sharp `2δ` global hyperbolicity and `4δ`
four-point distance-sum defect. -/
theorem fourPoint_two_mul_of_basepoint {δ : ℝ} (hδ : 0 ≤ δ) (w₀ : X)
    (hw₀ : ∀ x y z : X,
      min (gromovProduct w₀ x y) (gromovProduct w₀ y z) - δ ≤ gromovProduct w₀ x z) :
    Metric.IsGromovHyperbolicWith (2 * δ) X ∧
      Metric.IsDeltaHyperbolic X (2 * δ) ∧
      ∀ x y z w : X,
        dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 4 * δ := by
  have h2 : Metric.IsGromovHyperbolicWith (2 * δ) X :=
    Metric.IsGromovHyperbolicWith.of_basepoint hδ w₀ hw₀
  refine ⟨h2, h2, fun x y z w ↦ ?_⟩
  linarith [h2.dist_add_dist_le x y z w]

/-- Quantitative pullback of `Metric.IsGromovHyperbolicWith` along a `(lam, C)`-rough similarity
`f : X → Y`, producing hyperbolicity constant `(δ + 2 * C) / lam`. -/
theorem isGromovHyperbolicWith_of_isRoughSimilarity {f : X → Y} {lam C δ : ℝ}
    (hf : Metric.IsRoughSimilarity f lam C) (hY : Metric.IsGromovHyperbolicWith δ Y) :
    Metric.IsGromovHyperbolicWith ((δ + 2 * C) / lam) X :=
  hf.isDeltaHyperbolic hY

end DomainPredicateEquiv

/-! ### 2. Quantitative Four-Point Product and Thin / Slim Triangle Bridges -/

section ThinProductBridges

variable {X : Type*} [PseudoMetricSpace X]

/-- For any geodesic segment `γ` from `x` to `y` and any basepoint `w : X`, every point `γ t`
(`t ∈ [0, 1]`) satisfies `gromovProduct w x y ≤ dist w (γ t)`. -/
theorem gromovProduct_le_dist_of_mem_geodesicSegment {γ : ℝ → X} {x y : X}
    (hγ : TauCeti.IsGeodesicSegment γ x y) (w : X) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    gromovProduct w x y ≤ dist w (γ t) := by
  have hsum : dist x (γ t) + dist (γ t) y = dist x y := by
    rw [hγ.dist_source_apply ht, hγ.dist_apply_target ht]
    ring
  have hwx : dist w x ≤ dist w (γ t) + dist x (γ t) := by
    simpa only [dist_comm (γ t) x] using dist_triangle w (γ t) x
  have hwy : dist w y ≤ dist w (γ t) + dist (γ t) y := dist_triangle w (γ t) y
  rw [gromovProduct_eq]
  linarith

/-- In a `δ`-hyperbolic pseudometric space (`Metric.IsGromovHyperbolicWith δ X`), every geodesic
triangle `(γxy, γyz, γxz)` with vertices `x, y, z` is tripod `(4 * δ)`-thin. -/
theorem isThinGeodesicTriangle_four_mul_of_fourPoint {δ : ℝ}
    (hX : Metric.IsGromovHyperbolicWith δ X) {x y z : X} {γxy γyz γxz : ℝ → X}
    (hxy : TauCeti.IsGeodesicSegment γxy x y) (hyz : TauCeti.IsGeodesicSegment γyz y z)
    (hxz : TauCeti.IsGeodesicSegment γxz x z) :
    Metric.IsThinGeodesicTriangle (4 * δ) x y z γxy γyz γxz :=
  Metric.IsDeltaHyperbolic.isThinGeodesicTriangle hX hxy hyz hxz

/-- In a `δ`-hyperbolic pseudometric space (`Metric.IsGromovHyperbolicWith δ X`), every geodesic
triangle `(γxy, γyz, γxz)` with vertices `x, y, z` is Rips `(4 * δ)`-slim. -/
theorem isSlimGeodesicTriangle_four_mul_of_fourPoint {δ : ℝ}
    (hX : Metric.IsGromovHyperbolicWith δ X) {x y z : X} {γxy γyz γxz : ℝ → X}
    (hxy : TauCeti.IsGeodesicSegment γxy x y) (hyz : TauCeti.IsGeodesicSegment γyz y z)
    (hxz : TauCeti.IsGeodesicSegment γxz x z) :
    Metric.IsSlimGeodesicTriangle (4 * δ) γxy γyz γxz :=
  (isThinGeodesicTriangle_four_mul_of_fourPoint hX hxy hyz hxz).isSlimGeodesicTriangle hxy hyz hxz

/-- Forward quantitative four-point-to-thin-triangles bridge: if `X` satisfies Gromov's four-point
product condition with constant `δ` (`Metric.IsGromovHyperbolicWith δ X`), then `X` is both tripod
`(4 * δ)`-thin hyperbolic and Rips `(4 * δ)`-slim hyperbolic. -/
theorem thinTriangles_of_fourPoint_geodesic {δ : ℝ} (hX : Metric.IsGromovHyperbolicWith δ X) :
    Metric.IsThinHyperbolic X (4 * δ) ∧ Metric.IsRipsHyperbolic X (4 * δ) := by
  have hthin : Metric.IsThinHyperbolic X (4 * δ) := Metric.IsDeltaHyperbolic.isThinHyperbolic hX
  exact ⟨hthin, hthin.isRipsHyperbolic⟩

/-- Distance-sum formulation of the forward quantitative bridge: if `0 ≤ δ` and every quadruple in
`X` obeys the symmetric four-point inequality with additive defect `2 * δ`, then `X` is both tripod
`(4 * δ)`-thin hyperbolic and Rips `(4 * δ)`-slim hyperbolic. -/
theorem thinTriangles_of_dist_fourPoint {δ : ℝ} (hδ : 0 ≤ δ)
    (hfp : ∀ x y z w : X,
      dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ) :
    Metric.IsThinHyperbolic X (4 * δ) ∧ Metric.IsRipsHyperbolic X (4 * δ) :=
  thinTriangles_of_fourPoint_geodesic
    (Metric.isGromovHyperbolicWith_iff_four_point.mpr ⟨hδ, hfp⟩)

/-- Converse quantitative thin-triangles-to-four-point bridge: in any geodesic space `X`, tripod
`δ`-thinness of geodesic triangles (`Metric.IsThinHyperbolic X δ`) implies
`Metric.IsGromovHyperbolicWith δ X` (with constant `δ`) and the symmetric four-point distance-sum
inequality with additive constant `2 * δ`. -/
theorem fourPoint_of_thinTriangles_explicit [TauCeti.IsGeodesicSpace X] {δ : ℝ}
    (hX : Metric.IsThinHyperbolic X δ) :
    Metric.IsGromovHyperbolicWith δ X ∧
      ∀ x y z w : X,
        dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 2 * δ := by
  have hgh : Metric.IsGromovHyperbolicWith δ X := hX.isDeltaHyperbolic
  exact ⟨hgh, hgh.dist_add_dist_le⟩

/-- Improved Rips-slim to Gromov-product quantitative bridge: in any geodesic space `X`, if every
geodesic triangle is Rips `δ`-slim (`Metric.IsRipsHyperbolic X δ`), then `X` satisfies
`Metric.IsGromovHyperbolicWith (3 * δ) X` (and hence the four-point distance-sum inequality with
defect `6 * δ`). -/
theorem fourPoint_three_mul_of_ripsHyperbolic [TauCeti.IsGeodesicSpace X] {δ : ℝ}
    (hX : Metric.IsRipsHyperbolic X δ) :
    Metric.IsGromovHyperbolicWith (3 * δ) X := by
  have hδ : 0 ≤ δ := hX.nonneg
  refine ⟨by linarith, fun w x y z ↦ ?_⟩
  set m := min (gromovProduct w x y) (gromovProduct w y z)
  rw [sub_le_iff_le_add]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rcases le_or_gt m (δ + ε) with hm_small | hm_big
  · linarith [gromovProduct_nonneg w x z]
  · set u := m - δ - ε
    have hu_pos : 0 < u := by dsimp [u]; linarith
    have hu_wy : u ∈ Icc 0 (dist w y) :=
      ⟨hu_pos.le,
        (by dsimp [u]; linarith : u ≤ m).trans
          ((min_le_left _ _).trans (gromovProduct_le_dist_right w x y))⟩
    obtain ⟨γwx, hwx⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w x
    obtain ⟨γwy, hwy⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w y
    obtain ⟨γwz, hwz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment w z
    obtain ⟨γxy, hxy⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
    obtain ⟨γyz, hyz⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment y z
    obtain ⟨t, ht, hwp, -⟩ := Metric.exists_mem_Icc_dist_source_eq hwy hu_wy
    set p := γwy t
    have hslim1 := (hX.2 w x y γwx γxy γwy hwx hxy hwy).2.2.2 t ht
    obtain ⟨qx, hqx_mem, hp_qx⟩ := hslim1
    have hqx_wx : qx ∈ γwx '' Icc 0 1 := by
      rcases hqx_mem with hqx_wx | ⟨s, hs, rfl⟩
      · exact hqx_wx
      · exfalso
        have hgp_le := gromovProduct_le_dist_of_mem_geodesicSegment hxy w hs
        have htri : dist w (γxy s) ≤ dist w p + dist p (γxy s) := dist_triangle w p (γxy s)
        have hm_le : m ≤ gromovProduct w x y := min_le_left _ _
        linarith
    have hslim2 := (hX.2 w y z γwy γyz γwz hwy hyz hwz).2.1 t ht
    obtain ⟨qz, hqz_mem, hp_qz⟩ := hslim2
    have hqz_wz : qz ∈ γwz '' Icc 0 1 := by
      rcases hqz_mem with hqz_wz | ⟨s, hs, rfl⟩
      · exact hqz_wz
      · exfalso
        have hgp_le := gromovProduct_le_dist_of_mem_geodesicSegment hyz w hs
        have htri : dist w (γyz s) ≤ dist w p + dist p (γyz s) := dist_triangle w p (γyz s)
        have hm_le : m ≤ gromovProduct w y z := min_le_right _ _
        linarith
    rcases hqx_wx with ⟨sx, hsx, rfl⟩
    rcases hqz_wz with ⟨sz, hsz, rfl⟩
    have hwx_sum : dist w (γwx sx) + dist (γwx sx) x = dist w x := by
      rw [hwx.dist_source_apply hsx, hwx.dist_apply_target hsx]
      ring
    have hwz_sum : dist w (γwz sz) + dist (γwz sz) z = dist w z := by
      rw [hwz.dist_source_apply hsz, hwz.dist_apply_target hsz]
      ring
    have hw_qx_ge : u - δ ≤ dist w (γwx sx) := by
      linarith [dist_triangle w (γwx sx) p, dist_comm (γwx sx) p]
    have hw_qz_ge : u - δ ≤ dist w (γwz sz) := by
      linarith [dist_triangle w (γwz sz) p, dist_comm (γwz sz) p]
    have hxz_le : dist x z ≤ dist (γwx sx) x + 2 * δ + dist (γwz sz) z := by
      have h1 := dist_triangle4 x (γwx sx) p z
      have h2 := dist_triangle p (γwz sz) z
      rw [dist_comm x (γwx sx)] at h1
      rw [dist_comm (γwx sx) p] at h1
      linarith
    rw [gromovProduct_eq]
    dsimp [u] at hw_qx_ge hw_qz_ge
    linarith

/-- Bridson–Haefliger `4δ` Rips-slim to four-point corollary: in any geodesic space `X`,
`Metric.IsRipsHyperbolic X δ` implies `Metric.IsGromovHyperbolicWith (4 * δ) X` and the symmetric
four-point distance-sum inequality with additive defect `8 * δ`. -/
theorem fourPoint_four_mul_of_ripsHyperbolic [TauCeti.IsGeodesicSpace X] {δ : ℝ}
    (hX : Metric.IsRipsHyperbolic X δ) :
    Metric.IsGromovHyperbolicWith (4 * δ) X ∧
      ∀ x y z w : X,
        dist x y + dist z w ≤ max (dist x z + dist y w) (dist x w + dist y z) + 8 * δ := by
  have h4 : Metric.IsGromovHyperbolicWith (4 * δ) X :=
    (fourPoint_three_mul_of_ripsHyperbolic hX).mono (by linarith [hX.nonneg])
  refine ⟨h4, fun x y z w ↦ ?_⟩
  linarith [h4.dist_add_dist_le x y z w]

end ThinProductBridges

/-- Four-way cross-stack equivalence of qualitative Gromov hyperbolicity on any geodesic space `X`,
uniting `Metric.IsGromovHyperbolic`, `Metric.IsGromovHyperbolicSpace`, tripod thinness, and Rips
slimness. -/
theorem gromovHyperbolic_cross_stack_tfae (X : Type*) [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] :
    List.TFAE [
      Metric.IsGromovHyperbolic X,
      Metric.IsGromovHyperbolicSpace X,
      ∃ δ : ℝ, Metric.IsThinHyperbolic X δ,
      ∃ δ : ℝ, Metric.IsRipsHyperbolic X δ ] := by
  tfae_have 1 ↔ 2 := isGromovHyperbolic_domain_bridge X
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨δ, hδ⟩ := (Metric.isGromovHyperbolicSpace_iff X).mp h
    exact ⟨4 * δ, (thinTriangles_of_fourPoint_geodesic hδ).1⟩
  tfae_have 3 → 4 := fun ⟨δ, hδ⟩ ↦ ⟨δ, hδ.isRipsHyperbolic⟩
  tfae_have 4 → 1 := fun ⟨δ, hδ⟩ ↦ (fourPoint_three_mul_of_ripsHyperbolic hδ).isGromovHyperbolic
  tfae_finish

/-! ### 3. Isometric and Quasi-Isometric Transfer Across Hyperbolicity Formulations -/

section IsometricAndQuasiIsometricTransfer

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Transport of tripod `δ`-thin hyperbolicity along an isometric equivalence `e : X ≃ᵢ Y` with no
loss in the constant `δ`. -/
theorem isThinHyperbolic_of_isometryEquiv (e : X ≃ᵢ Y) {δ : ℝ} (hX : Metric.IsThinHyperbolic X δ) :
    Metric.IsThinHyperbolic Y δ := by
  refine ⟨hX.nonneg, fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩
  have hxy' := hxy.comp_isometry e.symm.isometry
  have hyz' := hyz.comp_isometry e.symm.isometry
  have hxz' := hxz.comp_isometry e.symm.isometry
  have hthin := hX.2 (e.symm x) (e.symm y) (e.symm z) _ _ _ hxy' hyz' hxz'
  refine ⟨hthin.nonneg, ?_, ?_, ?_⟩
  · intro s hs t ht heq hle
    simpa only [Function.comp_apply, e.symm.dist_eq] using
      hthin.2.1 s hs t ht
        (by simpa only [Function.comp_apply, e.symm.dist_eq] using heq)
        (by simpa only [Function.comp_apply, e.symm.dist_eq, e.symm.gromovProduct_eq] using hle)
  · intro s hs t ht heq hle
    simpa only [Function.comp_apply, e.symm.dist_eq] using
      hthin.2.2.1 s hs t ht
        (by simpa only [Function.comp_apply, e.symm.dist_eq] using heq)
        (by simpa only [Function.comp_apply, e.symm.dist_eq, e.symm.gromovProduct_eq] using hle)
  · intro s hs t ht heq hle
    simpa only [Function.comp_apply, e.symm.dist_eq] using
      hthin.2.2.2 s hs t ht
        (by simpa only [Function.comp_apply, e.symm.dist_eq] using heq)
        (by simpa only [Function.comp_apply, e.symm.dist_eq, e.symm.gromovProduct_eq] using hle)

/-- Isometric equivalences preserve `Metric.IsThinHyperbolic` with the exact same constant `δ`. -/
theorem isThinHyperbolic_iff_of_isometryEquiv (e : X ≃ᵢ Y) {δ : ℝ} :
    Metric.IsThinHyperbolic X δ ↔ Metric.IsThinHyperbolic Y δ :=
  ⟨isThinHyperbolic_of_isometryEquiv e, isThinHyperbolic_of_isometryEquiv e.symm⟩

private lemma exists_mem_union_image_of_comp_symm (e : X ≃ᵢ Y) {α β : ℝ → Y} {q : X}
    (hq : q ∈ (e.symm ∘ α) '' Icc (0 : ℝ) 1 ∪ (e.symm ∘ β) '' Icc (0 : ℝ) 1) :
    e q ∈ α '' Icc (0 : ℝ) 1 ∪ β '' Icc (0 : ℝ) 1 := by
  rcases hq with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
  · exact Or.inl ⟨r, hr, by simp⟩
  · exact Or.inr ⟨r, hr, by simp⟩

/-- Transport of Rips `δ`-slim hyperbolicity along an isometric equivalence `e : X ≃ᵢ Y` with no
loss in the constant `δ`. -/
theorem isRipsHyperbolic_of_isometryEquiv (e : X ≃ᵢ Y) {δ : ℝ} (hX : Metric.IsRipsHyperbolic X δ) :
    Metric.IsRipsHyperbolic Y δ := by
  refine ⟨hX.nonneg, fun x y z γxy γyz γxz hxy hyz hxz ↦ ?_⟩
  have hslim := hX.2 (e.symm x) (e.symm y) (e.symm z) _ _ _
    (hxy.comp_isometry e.symm.isometry) (hyz.comp_isometry e.symm.isometry)
    (hxz.comp_isometry e.symm.isometry)
  refine ⟨hslim.nonneg, ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨q, hq, hd⟩ := hslim.2.1 t ht
    refine ⟨e q, exists_mem_union_image_of_comp_symm e hq, ?_⟩
    rw [← e.symm.dist_eq, e.symm_apply_apply]
    exact hd
  · intro t ht
    obtain ⟨q, hq, hd⟩ := hslim.2.2.1 t ht
    refine ⟨e q, exists_mem_union_image_of_comp_symm e hq, ?_⟩
    rw [← e.symm.dist_eq, e.symm_apply_apply]
    exact hd
  · intro t ht
    obtain ⟨q, hq, hd⟩ := hslim.2.2.2 t ht
    refine ⟨e q, exists_mem_union_image_of_comp_symm e hq, ?_⟩
    rw [← e.symm.dist_eq, e.symm_apply_apply]
    exact hd

/-- Isometric equivalences preserve `Metric.IsRipsHyperbolic` with the exact same constant `δ`. -/
theorem isRipsHyperbolic_iff_of_isometryEquiv (e : X ≃ᵢ Y) {δ : ℝ} :
    Metric.IsRipsHyperbolic X δ ↔ Metric.IsRipsHyperbolic Y δ :=
  ⟨isRipsHyperbolic_of_isometryEquiv e, isRipsHyperbolic_of_isometryEquiv e.symm⟩

/-- Every geodesic pseudometric space (`TauCeti.IsGeodesicSpace X`) is `1`-roughly geodesic
(`Metric.IsRoughlyGeodesicWith 1 X`) by sampling each geodesic segment at `max 1 ⌈dist x y⌉₊`
uniform steps. -/
theorem isRoughlyGeodesicWith_one_of_isGeodesicSpace [TauCeti.IsGeodesicSpace X] :
    Metric.IsRoughlyGeodesicWith 1 X := by
  refine ⟨zero_le_one, fun x y ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y
  let d : ℝ := dist x y
  let N : ℕ := max 1 ⌈d⌉₊
  have hN_pos : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one (by exact_mod_cast le_max_left 1 ⌈d⌉₊)
  have hd_le_N : d ≤ N := (Nat.le_ceil d).trans (by exact_mod_cast le_max_right 1 ⌈d⌉₊)
  have hN_le : (N : ℝ) ≤ d + 1 := by
    by_cases h0 : ⌈d⌉₊ = 0
    · rw [show N = 1 by simp [N, h0]]
      push_cast
      linarith [dist_nonneg (x := x) (y := y)]
    · rw [show N = ⌈d⌉₊ from max_eq_right (Nat.pos_of_ne_zero h0)]
      exact (Nat.ceil_lt_add_one dist_nonneg).le
  refine ⟨N, fun i ↦ γ ((i : ℝ) / N), by simp [hγ.source],
    by dsimp only; rw [div_self hN_pos.ne', hγ.target], fun i j hij hjN ↦ ?_⟩
  have hi : (i : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hij.trans hjN)⟩
  have hj : (j : ℝ) / N ∈ Icc (0 : ℝ) 1 :=
    ⟨by positivity, (div_le_one hN_pos).mpr (by exact_mod_cast hjN)⟩
  have hij_nn : (0 : ℝ) ≤ (j : ℝ) - i := sub_nonneg.mpr (Nat.cast_le.mpr hij)
  have hij_le : (j : ℝ) - i ≤ N := by
    linarith [(Nat.cast_le (α := ℝ)).mpr hjN, (Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hdist : dist (γ ((i : ℝ) / N)) (γ ((j : ℝ) / N)) = ((j : ℝ) - i) / N * d := by
    rw [hγ.dist_eq _ hi _ hj, ← sub_div, abs_div, abs_sub_comm, abs_of_nonneg hij_nn,
      abs_of_pos hN_pos]
  rw [hdist, show (j : ℝ) - i - ((j : ℝ) - i) / N * d = (((j : ℝ) - i) / N) * (N - d) by
      field_simp [hN_pos.ne'],
    abs_of_nonneg (mul_nonneg (div_nonneg hij_nn hN_pos.le) (sub_nonneg.mpr hd_le_N))]
  nlinarith [(div_le_one hN_pos).mpr hij_le, div_nonneg hij_nn hN_pos.le]

end IsometricAndQuasiIsometricTransfer

/-- Every geodesic pseudometric space is roughly geodesic (`Metric.IsRoughlyGeodesic X`). -/
theorem isRoughlyGeodesic_of_isGeodesicSpace (X : Type*) [PseudoMetricSpace X]
    [TauCeti.IsGeodesicSpace X] : Metric.IsRoughlyGeodesic X :=
  isRoughlyGeodesicWith_one_of_isGeodesicSpace.isRoughlyGeodesic

section QuasiIsometricTransfer

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Pullback of Gromov hyperbolicity along an `(L, C)`-quasi-isometric embedding between geodesic
spaces. -/
theorem isGromovHyperbolic_of_isQuasiIsometricEmbedding_geodesic
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y] [Metric.IsGromovHyperbolic Y]
    {L C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometricEmbedding L C f) :
    Metric.IsGromovHyperbolic X := by
  let _ : Metric.IsRoughlyGeodesic X := isRoughlyGeodesic_of_isGeodesicSpace X
  let _ : Metric.IsRoughlyGeodesic Y := isRoughlyGeodesic_of_isGeodesicSpace Y
  exact hf.isGromovHyperbolic_of_isRoughlyGeodesic

/-- Quasi-isometry invariance of Gromov hyperbolicity between geodesic pseudometric spaces (map
form). -/
theorem isGromovHyperbolic_iff_of_isQuasiIsometry_geodesic
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y]
    {L C : ℝ} {f : X → Y} (hf : Metric.IsQuasiIsometry L C f) :
    Metric.IsGromovHyperbolic X ↔ Metric.IsGromovHyperbolic Y := by
  let _ : Metric.IsRoughlyGeodesic X := isRoughlyGeodesic_of_isGeodesicSpace X
  let _ : Metric.IsRoughlyGeodesic Y := isRoughlyGeodesic_of_isGeodesicSpace Y
  exact hf.isGromovHyperbolic_iff

/-- Quasi-isometry invariance of Gromov hyperbolicity between geodesic pseudometric spaces
(coarse-equivalence form). -/
theorem isGromovHyperbolic_iff_of_isQuasiIsometric_geodesic
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y]
    (h : Metric.IsQuasiIsometric X Y) :
    Metric.IsGromovHyperbolic X ↔ Metric.IsGromovHyperbolic Y := by
  obtain ⟨L, C, f, hf⟩ := h
  exact isGromovHyperbolic_iff_of_isQuasiIsometry_geodesic hf

/-- Quasi-isometry invariance of tripod-thin hyperbolicity (`∃ δ, Metric.IsThinHyperbolic · δ`) on
geodesic spaces. -/
theorem exists_isThinHyperbolic_iff_of_isQuasiIsometric_geodesic
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y]
    (h : Metric.IsQuasiIsometric X Y) :
    (∃ δ : ℝ, Metric.IsThinHyperbolic X δ) ↔ (∃ δ : ℝ, Metric.IsThinHyperbolic Y δ) := by
  rw [← Metric.isGromovHyperbolicSpace_iff_exists_isThinHyperbolic X,
    ← Metric.isGromovHyperbolicSpace_iff_exists_isThinHyperbolic Y,
    ← isGromovHyperbolic_domain_bridge X, ← isGromovHyperbolic_domain_bridge Y]
  exact isGromovHyperbolic_iff_of_isQuasiIsometric_geodesic h

/-- Quasi-isometry invariance of Rips-slim hyperbolicity (`∃ δ, Metric.IsRipsHyperbolic · δ`) on
geodesic spaces. -/
theorem exists_isRipsHyperbolic_iff_of_isQuasiIsometric_geodesic
    [TauCeti.IsGeodesicSpace X] [TauCeti.IsGeodesicSpace Y]
    (h : Metric.IsQuasiIsometric X Y) :
    (∃ δ : ℝ, Metric.IsRipsHyperbolic X δ) ↔ (∃ δ : ℝ, Metric.IsRipsHyperbolic Y δ) := by
  rw [← Metric.isGromovHyperbolicSpace_iff_exists_isRipsHyperbolic X,
    ← Metric.isGromovHyperbolicSpace_iff_exists_isRipsHyperbolic Y,
    ← isGromovHyperbolic_domain_bridge X, ← isGromovHyperbolic_domain_bridge Y]
  exact isGromovHyperbolic_iff_of_isQuasiIsometric_geodesic h

end QuasiIsometricTransfer

/-! ### 4. Branching Geodesic Metric-Tree Witness and Planar Obstructions -/

section TreeWitnessAndObstructions

universe u

/-- Universe-polymorphic unbounded metric ray-star tree with branch set `ι : Type u`, formed by
gluing `ι`-many copies of `(0, ∞)` at their common central origin `center`. -/
inductive RayStarTree (ι : Type u) : Type u
  | /-- The central root vertex of `RayStarTree ι`. -/
    center : RayStarTree ι
  | /-- Point on ray `i : ι` at positive radial distance `r > 0` from `center`. -/
    spoke (i : ι) (r : ℝ) (hr : 0 < r) : RayStarTree ι

/-- Point at radial coordinate `r : ℝ` along ray `i : ι` in `RayStarTree ι` (collapsing `r ≤ 0` to
`RayStarTree.center`). -/
noncomputable def RayStarTree.rayPt {ι : Type u} (i : ι) (r : ℝ) : RayStarTree ι := by
  classical
  exact if hr : 0 < r then .spoke i r hr else .center

/-- Nonpositive radial coordinates map to `RayStarTree.center`. -/
@[simp, grind =]
theorem RayStarTree.rayPt_of_nonpos {ι : Type u} (i : ι) {r : ℝ} (hr : r ≤ 0) :
    RayStarTree.rayPt i r = RayStarTree.center := by
  simp [RayStarTree.rayPt, not_lt.mpr hr]

/-- Strictly positive radial coordinates map to `RayStarTree.spoke i r hr`. -/
theorem RayStarTree.rayPt_of_pos {ι : Type u} (i : ι) {r : ℝ} (hr : 0 < r) :
    RayStarTree.rayPt i r = RayStarTree.spoke i r hr := by
  simp [RayStarTree.rayPt, hr]

/-- Every `RayStarTree ι` is inhabited by its central vertex. -/
instance instNonemptyRayStarTree (ι : Type u) : Nonempty (RayStarTree ι) :=
  ⟨RayStarTree.center⟩

/-- Intrinsic tree distance function on `RayStarTree ι`. -/
noncomputable def RayStarTree.distFun {ι : Type u} : RayStarTree ι → RayStarTree ι → ℝ
  | .center, .center => 0
  | .center, .spoke _ s _ => s
  | .spoke _ r _, .center => r
  | .spoke i r _, .spoke j s _ => by
      classical
      exact if i = j then |r - s| else r + s

private lemma rayStarDist_self {ι : Type u} (x : RayStarTree ι) :
    RayStarTree.distFun x x = 0 := by
  cases x with
  | center => rfl
  | spoke i r hr => simp [RayStarTree.distFun]

private lemma rayStarDist_comm {ι : Type u} (x y : RayStarTree ι) :
    RayStarTree.distFun x y = RayStarTree.distFun y x := by
  cases x with
  | center => cases y <;> rfl
  | spoke i r hr =>
    cases y with
    | center => rfl
    | spoke j s hs =>
      dsimp [RayStarTree.distFun]
      by_cases hij : i = j
      · simp [hij, abs_sub_comm]
      · have hji : j ≠ i := Ne.symm hij
        simp [hij, hji, add_comm]

private lemma rayStarDist_triangle {ι : Type u} (x y z : RayStarTree ι) :
    RayStarTree.distFun x z ≤ RayStarTree.distFun x y + RayStarTree.distFun y z := by
  cases x with
  | center =>
    cases y with
    | center => simp [RayStarTree.distFun]
    | spoke j r hr =>
      cases z with
      | center =>
        dsimp [RayStarTree.distFun]
        linarith
      | spoke k s hs =>
        classical
        dsimp [RayStarTree.distFun]
        split_ifs
        · linarith [le_abs_self (s - r), abs_sub_comm r s]
        · linarith
  | spoke i r hr =>
    cases y with
    | center =>
      cases z with
      | center => simp [RayStarTree.distFun]
      | spoke k s hs =>
        classical
        dsimp [RayStarTree.distFun]
        split_ifs
        · exact abs_le.mpr ⟨by linarith, by linarith⟩
        · linarith
    | spoke j t ht =>
      cases z with
      | center =>
        dsimp [RayStarTree.distFun]
        split_ifs
        · linarith [le_abs_self (r - t)]
        · linarith
      | spoke k s hs =>
        classical
        dsimp [RayStarTree.distFun]
        by_cases hik : i = k
        · subst hik
          simp only [↓reduceIte]
          have h1 : |r - t| ≤ if i = j then |r - t| else r + t := by
            split_ifs
            · exact le_rfl
            · exact abs_le.mpr ⟨by linarith, by linarith⟩
          have h2 : |t - s| ≤ if j = i then |t - s| else t + s := by
            split_ifs
            · exact le_rfl
            · exact abs_le.mpr ⟨by linarith, by linarith⟩
          linarith [abs_sub_le r t s]
        · simp only [hik, ↓reduceIte]
          by_cases hij : i = j
          · have hjk : j ≠ k := fun h ↦ hik (hij.trans h)
            simp only [hij, hjk, ↓reduceIte]
            linarith [le_abs_self (r - t)]
          · simp only [hij, ↓reduceIte]
            by_cases hjk : j = k
            · simp only [hjk, ↓reduceIte]
              linarith [le_abs_self (s - t), abs_sub_comm t s]
            · simp only [hjk, ↓reduceIte]
              linarith

private lemma rayStarDist_eq_zero_iff {ι : Type u} (x y : RayStarTree ι) :
    RayStarTree.distFun x y = 0 ↔ x = y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rayStarDist_self x⟩
  cases x with
  | center =>
    cases y with
    | center => rfl
    | spoke j s hs => exact absurd h hs.ne'
  | spoke i r hr =>
    cases y with
    | center => exact absurd h hr.ne'
    | spoke j s hs =>
      dsimp [RayStarTree.distFun] at h
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, abs_eq_zero, sub_eq_zero] at h
        subst h
        rfl
      · simp only [hij, ↓reduceIte] at h
        linarith

/-- Tree metric space structure on `RayStarTree ι`. -/
noncomputable instance instMetricSpaceRayStarTree (ι : Type u) : MetricSpace (RayStarTree ι) where
  dist := RayStarTree.distFun
  dist_self x := by exact rayStarDist_self x
  dist_comm x y := by exact rayStarDist_comm x y
  dist_triangle x y z := by exact rayStarDist_triangle x y z
  eq_of_dist_eq_zero h := by exact (rayStarDist_eq_zero_iff _ _).mp h

/-- Distance from `RayStarTree.center` to `RayStarTree.rayPt i r` for `0 ≤ r`. -/
@[simp]
theorem RayStarTree.dist_center_rayPt {ι : Type u} (i : ι) {r : ℝ} (hr : 0 ≤ r) :
    dist (RayStarTree.center : RayStarTree ι) (RayStarTree.rayPt i r) = r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · simp
  · rw [RayStarTree.rayPt_of_pos i hpos]
    rfl

/-- Distance between two points with nonnegative coordinates on the same ray `i : ι`. -/
theorem RayStarTree.dist_rayPt_same {ι : Type u} (i : ι) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (RayStarTree.rayPt i r) (RayStarTree.rayPt i s) = |r - s| := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos <;> rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rw [RayStarTree.rayPt_of_nonpos i le_rfl, RayStarTree.dist_center_rayPt i hs_pos.le,
      zero_sub, abs_neg, abs_of_pos hs_pos]
  · rw [RayStarTree.rayPt_of_nonpos i le_rfl, dist_comm,
      RayStarTree.dist_center_rayPt i hr_pos.le, sub_zero, abs_of_pos hr_pos]
  · rw [RayStarTree.rayPt_of_pos i hr_pos, RayStarTree.rayPt_of_pos i hs_pos]
    change RayStarTree.distFun (.spoke i r hr_pos) (.spoke i s hs_pos) = |r - s|
    simp [RayStarTree.distFun]

/-- Distance between two points with nonnegative coordinates on distinct rays `i ≠ j`. -/
theorem RayStarTree.dist_rayPt_ne {ι : Type u} {i j : ι} (hij : i ≠ j) {r s : ℝ}
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (RayStarTree.rayPt i r) (RayStarTree.rayPt j s) = r + s := by
  rcases eq_or_lt_of_le hr with rfl | hr_pos <;> rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simp
  · rw [RayStarTree.rayPt_of_nonpos i le_rfl, RayStarTree.dist_center_rayPt j hs_pos.le, zero_add]
  · rw [RayStarTree.rayPt_of_nonpos j le_rfl, dist_comm,
      RayStarTree.dist_center_rayPt i hr_pos.le, add_zero]
  · rw [RayStarTree.rayPt_of_pos i hr_pos, RayStarTree.rayPt_of_pos j hs_pos]
    change RayStarTree.distFun (.spoke i r hr_pos) (.spoke j s hs_pos) = r + s
    simp [RayStarTree.distFun, hij]

private lemma exists_geodesicSegment_same_ray {ι : Type u} (i : ι) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ γ : ℝ → RayStarTree ι,
      TauCeti.IsGeodesicSegment γ (RayStarTree.rayPt i u) (RayStarTree.rayPt i v) := by
  refine ⟨fun t ↦ RayStarTree.rayPt i ((1 - t) * u + t * v),
    TauCeti.isGeodesicSegment_of_dist_le (by simp) (by simp) fun s hs t ht hst ↦ ?_⟩
  have hsu : 0 ≤ (1 - s) * u + s * v :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr hs.2) hu) (mul_nonneg hs.1 hv)
  have htu : 0 ≤ (1 - t) * u + t * v :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hu) (mul_nonneg ht.1 hv)
  rw [RayStarTree.dist_rayPt_same i hsu htu, RayStarTree.dist_rayPt_same i hu hv,
    show ((1 - s) * u + s * v) - ((1 - t) * u + t * v) = (t - s) * (u - v) by ring,
    abs_mul, abs_of_nonneg (sub_nonneg.mpr hst)]

private lemma exists_geodesicSegment_diff_ray {ι : Type u} {i j : ι} (hij : i ≠ j) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ γ : ℝ → RayStarTree ι,
      TauCeti.IsGeodesicSegment γ (RayStarTree.rayPt i u) (RayStarTree.rayPt j v) := by
  let L : ℝ := u + v
  let γ : ℝ → RayStarTree ι :=
    fun t ↦ if t * L ≤ u then RayStarTree.rayPt i (u - t * L) else RayStarTree.rayPt j (t * L - u)
  have h0 : γ 0 = RayStarTree.rayPt i u := by simp [γ, hu]
  have h1 : γ 1 = RayStarTree.rayPt j v := by
    dsimp [γ, L]
    split_ifs with hle
    · have hv0 : v = 0 := le_antisymm (by linarith) hv
      subst hv0
      simp
    · rw [show 1 * (u + v) - u = v by ring]
  refine ⟨γ, TauCeti.isGeodesicSegment_of_dist_le h0 h1 fun s hs t ht hst ↦ ?_⟩
  rw [RayStarTree.dist_rayPt_ne hij hu hv]
  dsimp [γ]
  have hL_nn : 0 ≤ L := add_nonneg hu hv
  have hts_nn : 0 ≤ t - s := sub_nonneg.mpr hst
  by_cases hsL : s * L ≤ u <;> by_cases htL : t * L ≤ u
  · simp only [hsL, htL, ↓reduceIte]
    rw [RayStarTree.dist_rayPt_same i (sub_nonneg.mpr hsL) (sub_nonneg.mpr htL),
      show (u - s * L) - (u - t * L) = (t - s) * L by ring,
      abs_of_nonneg (mul_nonneg hts_nn hL_nn)]
  · simp only [hsL, htL, ↓reduceIte]
    push Not at htL
    rw [RayStarTree.dist_rayPt_ne hij (sub_nonneg.mpr hsL) (sub_nonneg.mpr htL.le)]
    linarith
  · exfalso
    have hstL : s * L ≤ t * L := mul_le_mul_of_nonneg_right hst hL_nn
    exact hsL (hstL.trans htL)
  · simp only [hsL, htL, ↓reduceIte]
    push Not at hsL htL
    rw [RayStarTree.dist_rayPt_same j (sub_nonneg.mpr hsL.le) (sub_nonneg.mpr htL.le),
      show (s * L - u) - (t * L - u) = -((t - s) * L) by ring,
      abs_neg, abs_of_nonneg (mul_nonneg hts_nn hL_nn)]

/-- Every `RayStarTree ι` is a geodesic metric space (`TauCeti.IsGeodesicSpace`). -/
instance instIsGeodesicSpaceRayStarTree (ι : Type u) :
    TauCeti.IsGeodesicSpace (RayStarTree ι) where
  exists_isGeodesicSegment x y := by
    cases x with
    | center =>
      cases y with
      | center =>
        exact ⟨fun _ ↦ RayStarTree.center,
          TauCeti.isGeodesicSegment_const (RayStarTree.center : RayStarTree ι)⟩
      | spoke j s hs =>
        simpa [RayStarTree.rayPt_of_pos j hs] using
          exists_geodesicSegment_same_ray j le_rfl hs.le
    | spoke i r hr =>
      cases y with
      | center =>
        simpa [RayStarTree.rayPt_of_pos i hr] using
          exists_geodesicSegment_same_ray i hr.le le_rfl
      | spoke j s hs =>
        by_cases hij : i = j
        · subst hij
          simpa [RayStarTree.rayPt_of_pos i hr, RayStarTree.rayPt_of_pos i hs] using
            exists_geodesicSegment_same_ray i hr.le hs.le
        · simpa [RayStarTree.rayPt_of_pos i hr, RayStarTree.rayPt_of_pos j hs] using
            exists_geodesicSegment_diff_ray hij hr.le hs.le

private lemma gromovProduct_center_spoke_spoke {ι : Type u} [DecidableEq ι]
    (i j : ι) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    gromovProduct (RayStarTree.center : RayStarTree ι) (.spoke i r hr) (.spoke j s hs) =
      if i = j then min r s else 0 := by
  rw [gromovProduct_eq]
  change (RayStarTree.distFun .center (.spoke i r hr) +
      RayStarTree.distFun .center (.spoke j s hs) -
      RayStarTree.distFun (.spoke i r hr) (.spoke j s hs)) / 2 = _
  dsimp [RayStarTree.distFun]
  by_cases hij : i = j
  · simp only [hij, ↓reduceIte]
    rcases le_total r s with hrs | hsr
    · rw [abs_of_nonpos (sub_nonpos.mpr hrs), min_eq_left hrs]
      ring
    · rw [abs_of_nonneg (sub_nonneg.mpr hsr), min_eq_right hsr]
      ring
  · simp only [hij, ↓reduceIte]
    ring

/-- Every `RayStarTree ι` is Gromov `0`-hyperbolic (`Metric.IsGromovHyperbolicWith 0`). -/
theorem isGromovHyperbolicWith_zero_rayStarTree (ι : Type u) :
    Metric.IsGromovHyperbolicWith 0 (RayStarTree ι) := by
  classical
  have hbase : Metric.IsGromovHyperbolicWith (2 * 0) (RayStarTree ι) := by
    refine Metric.IsGromovHyperbolicWith.of_basepoint le_rfl RayStarTree.center fun x y z ↦ ?_
    rw [sub_zero]
    have hnn : 0 ≤ gromovProduct (RayStarTree.center : RayStarTree ι) x z :=
      gromovProduct_nonneg _ x z
    cases x with
    | center =>
      rw [gromovProduct_self_left, min_eq_left (gromovProduct_nonneg _ y z)]
      exact hnn
    | spoke i r hr =>
      cases y with
      | center =>
        rw [gromovProduct_self_right,
          min_eq_left (gromovProduct_nonneg (RayStarTree.center : RayStarTree ι)
            (RayStarTree.center : RayStarTree ι) z)]
        exact hnn
      | spoke j s hs =>
        cases z with
        | center =>
          rw [gromovProduct_self_right,
            min_eq_right (gromovProduct_nonneg (RayStarTree.center : RayStarTree ι)
              (.spoke i r hr) (.spoke j s hs))]
          exact hnn
        | spoke k t ht =>
          rw [gromovProduct_center_spoke_spoke, gromovProduct_center_spoke_spoke,
            gromovProduct_center_spoke_spoke]
          by_cases hij : i = j
          · by_cases hjk : j = k
            · have hik : i = k := hij.trans hjk
              simp only [hij, hjk, ↓reduceIte]
              exact le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)
            · simp only [hjk, ↓reduceIte]
              exact (min_le_right _ 0).trans (by split_ifs <;> positivity)
          · simp only [hij, ↓reduceIte]
            exact (min_le_left 0 _).trans (by split_ifs <;> positivity)
  simpa only [mul_zero] using hbase

/-- Unified `0`-hyperbolic metric-tree witness: for every universe-polymorphic branch index type
`ι : Type u`, the geodesic ray-star tree `RayStarTree ι` satisfies
`Metric.IsGromovHyperbolicWith 0`, `Metric.IsDeltaHyperbolic · 0`, `Metric.IsThinHyperbolic · 0`,
and `Metric.IsRipsHyperbolic · 0`. -/
theorem treeMetric_zero_hyperbolic_witness (ι : Type u) :
    Metric.IsGromovHyperbolicWith 0 (RayStarTree ι) ∧
      Metric.IsDeltaHyperbolic (RayStarTree ι) 0 ∧
      Metric.IsThinHyperbolic (RayStarTree ι) 0 ∧
      Metric.IsRipsHyperbolic (RayStarTree ι) 0 := by
  have h0 : Metric.IsGromovHyperbolicWith 0 (RayStarTree ι) :=
    isGromovHyperbolicWith_zero_rayStarTree ι
  obtain ⟨hthin, hrips⟩ := thinTriangles_of_fourPoint_geodesic h0
  rw [mul_zero] at hthin hrips
  exact ⟨h0, h0, hthin, hrips⟩

/-- Canonical embedding of the discrete three-ray star `Metric.ThreeRayStar` into the continuous
geodesic metric tree `RayStarTree (Fin 3)`. -/
noncomputable def threeRayStarToRayStarTree (x : Metric.ThreeRayStar) : RayStarTree (Fin 3) :=
  RayStarTree.rayPt x.val.1 (x.val.2 : ℝ)

/-- Definitional formula for `threeRayStarToRayStarTree`. -/
theorem threeRayStarToRayStarTree_def (x : Metric.ThreeRayStar) :
    threeRayStarToRayStarTree x = RayStarTree.rayPt x.val.1 (x.val.2 : ℝ) := by
  rfl

/-- The canonical inclusion `threeRayStarToRayStarTree` is an isometry. -/
theorem isometry_threeRayStarToRayStarTree : Isometry threeRayStarToRayStarTree := by
  refine Isometry.of_dist_eq fun x y ↦ ?_
  rw [threeRayStarToRayStarTree_def, threeRayStarToRayStarTree_def]
  have hx : (0 : ℝ) ≤ (x.val.2 : ℝ) := Nat.cast_nonneg _
  have hy : (0 : ℝ) ≤ (y.val.2 : ℝ) := Nat.cast_nonneg _
  by_cases h : x.val.1 = y.val.1
  · rw [h, RayStarTree.dist_rayPt_same y.val.1 hx hy]
    change _ = if x.val.1 = y.val.1 then |(x.val.2 : ℝ) - (y.val.2 : ℝ)|
      else (x.val.2 : ℝ) + (y.val.2 : ℝ)
    simp [h]
  · rw [RayStarTree.dist_rayPt_ne h hx hy]
    change _ = if x.val.1 = y.val.1 then |(x.val.2 : ℝ) - (y.val.2 : ℝ)|
      else (x.val.2 : ℝ) + (y.val.2 : ℝ)
    simp [h]

/-- The canonical inclusion `threeRayStarToRayStarTree` is a `(1, 1)`-quasi-isometry from
`Metric.ThreeRayStar` onto `RayStarTree (Fin 3)`. -/
theorem isQuasiIsometry_threeRayStarToRayStarTree :
    Metric.IsQuasiIsometry 1 1 threeRayStarToRayStarTree := by
  refine ⟨isometry_threeRayStarToRayStarTree.isQuasiIsometricEmbedding.mono le_rfl zero_le_one,
    fun y ↦ ?_⟩
  let oStar : Metric.ThreeRayStar := ⟨(0, 0), fun _ ↦ rfl⟩
  cases y with
  | center =>
    refine ⟨oStar, ?_⟩
    rw [threeRayStarToRayStarTree_def]
    simp [oStar]
  | spoke i r hr =>
    let n : ℕ := ⌊r⌋₊
    by_cases hn0 : n = 0
    · refine ⟨oStar, ?_⟩
      have hr_lt : r < 1 := by
        have hlt := Nat.lt_floor_add_one r
        change r < (n : ℝ) + 1 at hlt
        simpa [hn0] using hlt
      have hd : dist (threeRayStarToRayStarTree oStar) (.spoke i r hr) = r := by
        rw [threeRayStarToRayStarTree_def, ← RayStarTree.rayPt_of_pos i hr]
        simpa [oStar] using RayStarTree.dist_center_rayPt i hr.le
      linarith
    · let pStar : Metric.ThreeRayStar := ⟨(i, n), fun h ↦ absurd h hn0⟩
      refine ⟨pStar, ?_⟩
      have hlo : (n : ℝ) ≤ r := Nat.floor_le hr.le
      have hhi : r ≤ (n : ℝ) + 1 := (Nat.lt_floor_add_one r).le
      have hd : dist (threeRayStarToRayStarTree pStar) (.spoke i r hr) = |(n : ℝ) - r| := by
        rw [threeRayStarToRayStarTree_def, ← RayStarTree.rayPt_of_pos i hr]
        exact RayStarTree.dist_rayPt_same i (Nat.cast_nonneg n) hr.le
      rw [hd, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlo)]
      linarith

/-- Non-embeddability witness: the three-ray geodesic metric tree `RayStarTree (Fin 3)` admits no
quasi-isometric embedding into `ℝ`. -/
theorem not_isElementarilyEmbeddable_rayStarTree_fin_three :
    ¬ Metric.IsElementarilyEmbeddable (RayStarTree (Fin 3)) :=
  fun h ↦ Metric.not_isElementarilyEmbeddable_threeRayStar
    (isometry_threeRayStarToRayStarTree.isQuasiIsometricEmbedding.isElementarilyEmbeddable h)

/-- The three-ray geodesic metric tree `RayStarTree (Fin 3)` is non-elementarily Gromov
hyperbolic. -/
theorem isNonElementaryHyperbolic_rayStarTree_fin_three :
    Metric.IsNonElementaryHyperbolic (RayStarTree (Fin 3)) :=
  Metric.isNonElementaryHyperbolic_iff.mpr
    ⟨(isGromovHyperbolicWith_zero_rayStarTree (Fin 3)).isGromovHyperbolic,
      not_isElementarilyEmbeddable_rayStarTree_fin_three⟩

/-- Planar thin-triangle obstruction: for every `δ : ℝ`, the `ℓ^∞` plane `ℝ × ℝ` is not tripod
`δ`-thin hyperbolic. -/
theorem not_isThinHyperbolic_prod_real (δ : ℝ) : ¬ Metric.IsThinHyperbolic (ℝ × ℝ) δ :=
  fun h ↦ Metric.not_isGromovHyperbolicWith_prod_real δ (fourPoint_of_thinTriangles_explicit h).1

/-- Planar slim-triangle obstruction: for every `δ : ℝ`, the `ℓ^∞` plane `ℝ × ℝ` is not Rips
`δ`-slim hyperbolic. -/
theorem not_isRipsHyperbolic_prod_real (δ : ℝ) : ¬ Metric.IsRipsHyperbolic (ℝ × ℝ) δ :=
  fun h ↦ Metric.not_isGromovHyperbolicWith_prod_real (3 * δ)
    (fourPoint_three_mul_of_ripsHyperbolic h)

end TreeWitnessAndObstructions

end Geometry.GromovInterop

end
