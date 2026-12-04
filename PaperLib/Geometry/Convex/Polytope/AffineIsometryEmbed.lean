module

public import PaperLib.Geometry.Convex.PolygonWidth
public import PaperLib.Geometry.Polygon.Convex.Basic
public import Mathlib.Analysis.Normed.Affine.Isometry

import Mathlib.Analysis.Convex.KreinMilman
import PaperLib.Geometry.Polygon.Convex.WeylMinkowski

/-!
# Affine-Isometric Embeddings of Convex Polytopes, Extreme-Point Transport, and Width Chords

This module develops general convex-geometric invariants under affine-isometric embeddings,
polytope collinearity bounds from extreme-point cardinality, canonical planar-to-spatial embeddings
of strictly positively convex polygons, and double-chord minimum-width lower bounds:

1. **Polytope collinearity from fewer than three extreme points**:
   - `ConvexBody.collinear_of_isPolytope_of_ncard_extremePoints_lt_three`: in any finite-dimensional
     real normed space, a convex polytope with fewer than $3$ extreme points is collinear.
   - `ConvexBody.frontier_nonempty`: in any nontrivial real normed space, the topological frontier
     of every `ConvexBody` is nonempty.
2. **Affine-isometric transport of `ConvexBody`s (`ConvexBody.mapAffineIsometry`)**:
   - Preserves `Convex.IsPolytope`, transports `extremePoints ℝ` bijectively (`Set.ncard`
     invariant), and maps any body with `(interior K).Nonempty` in an $m$-dimensional space to an
     affinely $m$-dimensional body (hence non-collinear whenever $2 \le m$).
3. **Canonical planar-to-$3$D embedding and strictly positively convex polygon bodies**:
   - `EuclideanGeometry.planeToSpaceAffineIsometry`: coordinate isometric embedding
     $\mathbb{R}^2 \hookrightarrow \mathbb{R}^3$, $(x_0, x_1) \mapsto (x_0, x_1, 0)$.
   - `Polygon.IsStrictlyPosConvex.hullConvexBody`: packages `poly.hull ℝ` as a `ConvexBody` with
     `Convex.IsPolytope`, nonempty interior and frontier, and `Set.ncard (extremePoints ℝ) = n`.
4. **Orthogonal-support double-chord minimum-width bound**:
   - `ConvexBody.minimumWidth_le_dist_of_orthogonal_support`: if $p \ne q$ in $K \subset
     \mathbb{R}^2$ satisfy $\langle x - p, p - q \rangle \le 0$ and
     $\langle x - q, q - p \rangle \le 0$ for all $x \in K$, then
     `PaperLib.ConvexBody.minimumWidth K` $\le \mathrm{dist}\;p\;q$ (hence
     $2 \cdot \mathrm{minimumWidth}(K) \le 2 \cdot \mathrm{dist}\;p\;q$).

## Main declarations

- `ConvexBody.collinear_of_isPolytope_of_ncard_extremePoints_lt_three`,
  `ConvexBody.frontier_nonempty`
- `ConvexBody.mapAffineIsometry`, `ConvexBody.isPolytope_mapAffineIsometry`,
  `ConvexBody.extremePoints_mapAffineIsometry`, `ConvexBody.ncard_extremePoints_mapAffineIsometry`,
  `ConvexBody.finrank_direction_affineSpan_mapAffineIsometry`,
  `ConvexBody.not_collinear_mapAffineIsometry`
- `EuclideanGeometry.planeToSpaceAffineIsometry`, `Polygon.IsStrictlyPosConvex.hullConvexBody`
- `ConvexBody.minimumWidth_le_dist_of_orthogonal_support`
-/

public section

open Set Metric Topology Module EuclideanGeometry
open scoped RealInnerProductSpace EuclideanGeometry

namespace ConvexBody

section CollinearityAndFrontier

/-- **Polytope collinearity for fewer than three extreme points**: in any real normed space `E`,
if `K : ConvexBody E` is a polytope (`Convex.IsPolytope (K : Set E)`) with
`Set.ncard ((K : Set E).extremePoints ℝ) < 3`, then `(K : Set E)` is collinear. -/
theorem collinear_of_isPolytope_of_ncard_extremePoints_lt_three
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : ConvexBody E) (hpoly : Convex.IsPolytope (K : Set E))
    (hcard : Set.ncard ((K : Set E).extremePoints ℝ) < 3) :
    Collinear ℝ (K : Set E) := by
  classical
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  let T : Set E := (K : Set E).extremePoints ℝ
  have hT_sub : T ⊆ (S : Set E) := by
    dsimp [T]
    rw [← hS]
    exact extremePoints_convexHull_subset
  have hT_fin : T.Finite := S.finite_toSet.subset hT_sub
  have hT_hull : convexHull ℝ T = (K : Set E) := by
    have hcl := closure_convexHull_extremePoints K.isCompact K.convex
    rwa [(hT_fin.isClosed_convexHull ℝ).closure_eq] at hcl
  let FT : Finset E := hT_fin.toFinset
  have hFT_coe : (FT : Set E) = T := hT_fin.coe_toFinset
  have hFT_card : FT.card < 3 := by
    have hnc : Set.ncard (FT : Set E) = FT.card := Set.ncard_coe_finset FT
    rw [hFT_coe] at hnc
    exact hnc ▸ hcard
  have hT_col : Collinear ℝ T := by
    by_cases hle1 : FT.card ≤ 1
    · rcases Finset.card_le_one_iff_subset_singleton.mp hle1 with ⟨a, ha⟩
      have hsub : T ⊆ ({a} : Set E) := by
        rw [← hFT_coe]
        intro x hx
        simpa using ha hx
      exact (collinear_singleton ℝ a).subset hsub
    · have heq2 : FT.card = 2 := by omega
      rcases Finset.card_eq_two.mp heq2 with ⟨a, b, _, hFT_eq⟩
      have hT_eq : T = ({a, b} : Set E) := by
        rw [← hFT_coe, hFT_eq]
        simp
      rw [hT_eq]
      exact collinear_pair ℝ a b
  have hspan : affineSpan ℝ (convexHull ℝ T) = affineSpan ℝ T :=
    le_antisymm (affineSpan_le.mpr (convexHull_min (subset_affineSpan ℝ T) (affineSpan ℝ T).convex))
      (affineSpan_mono ℝ (subset_convexHull ℝ T))
  have hvspan : vectorSpan ℝ (convexHull ℝ T) = vectorSpan ℝ T := by
    rw [← direction_affineSpan, ← direction_affineSpan, hspan]
  rw [← hT_hull, collinear_iff_rank_le_one, hvspan, ← collinear_iff_rank_le_one]
  exact hT_col

/-- In any nontrivial real normed space `E`, every `K : ConvexBody E` has nonempty topological
frontier. -/
theorem frontier_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
    (K : ConvexBody E) :
    (frontier (K : Set E)).Nonempty := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  obtain ⟨R, hR⟩ := K.isCompact.isBounded.subset_closedBall (0 : E)
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by positivity
  let y : E := (M / ‖v‖) • v
  have hy_norm : ‖y‖ = M := by
    simp only [y, norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hM_pos, abs_norm]
    exact div_mul_cancel₀ M (norm_ne_zero_iff.mpr hv)
  have hy_not_K : y ∉ (K : Set E) := by
    intro hyK
    have hle : dist y 0 ≤ R := Metric.mem_closedBall.mp (hR hyK)
    rw [dist_zero_right, hy_norm] at hle
    have : R < M := lt_of_le_of_lt (le_max_left R 0) (by linarith)
    linarith
  by_contra hemp
  rw [Set.not_nonempty_iff_eq_empty] at hemp
  have hopen : IsOpen (K : Set E) := by
    rw [← interior_eq_iff_isOpen]
    refine Subset.antisymm interior_subset fun z hz ↦ ?_
    by_contra hz_int
    have hz_fr : z ∈ frontier (K : Set E) := ⟨subset_closure hz, hz_int⟩
    rw [hemp] at hz_fr
    exact hz_fr
  have hclopen : IsClopen (K : Set E) := ⟨K.isClosed, hopen⟩
  have huniv : (K : Set E) = Set.univ := hclopen.eq_univ ⟨x₀, hx₀⟩
  exact hy_not_K (huniv ▸ Set.mem_univ y)

end CollinearityAndFrontier

section MapAffineIsometry

variable {E F : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Image of a `ConvexBody E` under an affine isometry `ι : E →ᵃⁱ[ℝ] F`. -/
def mapAffineIsometry (ι : E →ᵃⁱ[ℝ] F) (K : ConvexBody E) : ConvexBody F where
  carrier := ι '' (K : Set E)
  convex' := K.convex.affine_image ι.toAffineMap
  isCompact' := K.isCompact.image ι.continuous
  nonempty' := K.nonempty.image ι

@[simp]
theorem coe_mapAffineIsometry (ι : E →ᵃⁱ[ℝ] F) (K : ConvexBody E) :
    ((K.mapAffineIsometry ι : ConvexBody F) : Set F) = ι '' (K : Set E) := by
  rfl

@[simp]
theorem mem_mapAffineIsometry_iff {ι : E →ᵃⁱ[ℝ] F} {K : ConvexBody E} {y : F} :
    y ∈ K.mapAffineIsometry ι ↔ y ∈ ι '' (K : Set E) :=
  Iff.rfl

/-- `mapAffineIsometry` preserves `Convex.IsPolytope`. -/
theorem isPolytope_mapAffineIsometry (ι : E →ᵃⁱ[ℝ] F) {K : ConvexBody E}
    (hpoly : Convex.IsPolytope (K : Set E)) :
    Convex.IsPolytope ((K.mapAffineIsometry ι : ConvexBody F) : Set F) := by
  classical
  obtain ⟨S, hS⟩ := Convex.isPolytope_iff.mp hpoly
  refine Convex.isPolytope_iff.mpr ⟨S.image ι, ?_⟩
  rw [coe_mapAffineIsometry, ← hS, Finset.coe_image]
  exact (ι.toAffineMap.image_convexHull (S : Set E)).symm

/-- `mapAffineIsometry` commutes with `Set.extremePoints ℝ`. -/
theorem extremePoints_mapAffineIsometry (ι : E →ᵃⁱ[ℝ] F) (K : ConvexBody E) :
    ((K.mapAffineIsometry ι : ConvexBody F) : Set F).extremePoints ℝ =
      ι '' ((K : Set E).extremePoints ℝ) := by
  ext y
  rw [coe_mapAffineIsometry]
  constructor
  · intro hy
    rcases mem_extremePoints_iff_left.mp hy with ⟨⟨x, hxK, rfl⟩, hextr⟩
    refine ⟨x, mem_extremePoints_iff_left.mpr ⟨hxK, fun x₁ hx₁ x₂ hx₂ hx_seg ↦ ?_⟩, rfl⟩
    rcases hx_seg with ⟨a, b, ha, hb, hab, hcomb⟩
    have himg_seg : ι x ∈ openSegment ℝ (ι x₁) (ι x₂) := by
      refine ⟨a, b, ha, hb, hab, ?_⟩
      have hlin := AffineMap.apply_lineMap ι.toAffineMap x₁ x₂ b
      have hb1 : 1 - b = a := by linarith
      rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, hb1] at hlin
      rw [← hcomb]
      simpa [AffineIsometry.coe_toAffineMap] using hlin.symm
    exact ι.injective (@hextr (ι x₁) ⟨x₁, hx₁, rfl⟩ (ι x₂) ⟨x₂, hx₂, rfl⟩ himg_seg)
  · rintro ⟨x, hx, rfl⟩
    rcases mem_extremePoints_iff_left.mp hx with ⟨hxK, hextr⟩
    refine mem_extremePoints_iff_left.mpr ⟨⟨x, hxK, rfl⟩, ?_⟩
    rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩ ⟨a, b, ha, hb, hab, hcomb⟩
    congr 1
    refine @hextr x₁ hx₁ x₂ hx₂ ⟨a, b, ha, hb, hab, ?_⟩
    apply ι.injective
    have hlin := AffineMap.apply_lineMap ι.toAffineMap x₁ x₂ b
    have hb1 : 1 - b = a := by linarith
    rw [AffineMap.lineMap_apply_module, AffineMap.lineMap_apply_module, hb1] at hlin
    simpa [AffineIsometry.coe_toAffineMap] using hlin.trans hcomb

/-- `mapAffineIsometry` preserves `Set.ncard` of `extremePoints ℝ`. -/
theorem ncard_extremePoints_mapAffineIsometry (ι : E →ᵃⁱ[ℝ] F) (K : ConvexBody E) :
    Set.ncard (((K.mapAffineIsometry ι : ConvexBody F) : Set F).extremePoints ℝ) =
      Set.ncard ((K : Set E).extremePoints ℝ) := by
  rw [extremePoints_mapAffineIsometry, Set.ncard_image_of_injective _ ι.injective]

/-- If `(interior (K : Set E)).Nonempty`, then `vectorSpan ℝ (K : Set E) = ⊤`. -/
theorem vectorSpan_eq_top_of_interior_nonempty {K : ConvexBody E}
    (hint : (interior (K : Set E)).Nonempty) :
    vectorSpan ℝ (K : Set E) = ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (IsOpen.mem_nhds isOpen_interior hx₀)
  rw [eq_top_iff]
  intro v _
  by_cases hv : v = 0
  · subst hv; exact Submodule.zero_mem _
  · let t : ℝ := r / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hr (mul_pos two_pos (norm_pos_iff.mpr hv))
    have hx_mem : x₀ + t • v ∈ (K : Set E) := by
      apply interior_subset (hball _)
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ = r / 2 := by
            dsimp [t]; field_simp [(norm_pos_iff.mpr hv).ne']
        _ < r := half_lt_self hr
    have hvsub : (x₀ + t • v) -ᵥ x₀ ∈ vectorSpan ℝ (K : Set E) :=
      vsub_mem_vectorSpan ℝ hx_mem (interior_subset hx₀)
    rw [vsub_eq_sub, add_sub_cancel_left] at hvsub
    have h1 := Submodule.smul_mem (vectorSpan ℝ (K : Set E)) t⁻¹ hvsub
    rwa [inv_smul_smul₀ ht_pos.ne'] at h1

/-- If `(interior (K : Set E)).Nonempty`, then the affine span of `K.mapAffineIsometry ι` has
direction of dimension `Module.finrank ℝ E`. -/
theorem finrank_direction_affineSpan_mapAffineIsometry
    (ι : E →ᵃⁱ[ℝ] F) {K : ConvexBody E} (hint : (interior (K : Set E)).Nonempty) :
    Module.finrank ℝ
        (affineSpan ℝ ((K.mapAffineIsometry ι : ConvexBody F) : Set F)).direction =
      Module.finrank ℝ E := by
  rw [coe_mapAffineIsometry, direction_affineSpan]
  have hv_eq : vectorSpan ℝ (ι '' (K : Set E)) =
      Submodule.map ι.linearIsometry.toLinearMap (vectorSpan ℝ (K : Set E)) := by
    obtain ⟨x₀, hx₀⟩ := K.nonempty
    rw [vectorSpan_eq_span_vsub_set_right ℝ hx₀,
      vectorSpan_eq_span_vsub_set_right ℝ (Set.mem_image_of_mem ι hx₀), Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, vsub_eq_sub]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x - x₀, ⟨x, hx, rfl⟩, by simpa using (ι.map_vsub x x₀)⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨ι x, ⟨x, hx, rfl⟩, by simpa using (ι.map_vsub x x₀).symm⟩
  rw [hv_eq, vectorSpan_eq_top_of_interior_nonempty hint, ← LinearMap.range_eq_map]
  exact LinearMap.finrank_range_of_inj ι.linearIsometry.injective

/-- If `2 ≤ Module.finrank ℝ E` and `(interior (K : Set E)).Nonempty`, then `K.mapAffineIsometry ι`
is non-collinear in `F`. -/
theorem not_collinear_mapAffineIsometry
    (ι : E →ᵃⁱ[ℝ] F) {K : ConvexBody E}
    (hrank : 2 ≤ Module.finrank ℝ E) (hint : (interior (K : Set E)).Nonempty) :
    ¬ Collinear ℝ ((K.mapAffineIsometry ι : ConvexBody F) : Set F) := by
  intro hcol
  have : FiniteDimensional ℝ (vectorSpan ℝ ((K.mapAffineIsometry ι : ConvexBody F) : Set F)) :=
    hcol.finiteDimensional_vectorSpan
  have hle1 : Module.finrank ℝ
      (vectorSpan ℝ ((K.mapAffineIsometry ι : ConvexBody F) : Set F)) ≤ 1 :=
    collinear_iff_finrank_le_one.mp hcol
  have heq : Module.finrank ℝ
      (vectorSpan ℝ ((K.mapAffineIsometry ι : ConvexBody F) : Set F)) = Module.finrank ℝ E := by
    rw [← direction_affineSpan]
    exact finrank_direction_affineSpan_mapAffineIsometry ι hint
  omega

end MapAffineIsometry

section OrthogonalSupportWidth

/-- **Orthogonal-support double-chord minimum-width lower bound**: for any planar convex body
`K : ConvexBody (EuclideanSpace ℝ (Fin 2))` and distinct points `p ≠ q` in `(K : Set _)`, if the
lines through `p` and `q` orthogonal to `q - p` support `K` (`∀ x ∈ K, ⟪x - p, p - q⟫ ≤ 0` and
`∀ x ∈ K, ⟪x - q, q - p⟫ ≤ 0`), then `PaperLib.ConvexBody.minimumWidth K ≤ dist p q`. -/
theorem minimumWidth_le_dist_of_orthogonal_support
    (K : ConvexBody (EuclideanSpace ℝ (Fin 2)))
    {p q : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hq : q ∈ (K : Set (EuclideanSpace ℝ (Fin 2))))
    (hpq : p ≠ q)
    (hsupp_p : ∀ x ∈ (K : Set (EuclideanSpace ℝ (Fin 2))), ⟪x - p, p - q⟫ ≤ 0)
    (hsupp_q : ∀ x ∈ (K : Set (EuclideanSpace ℝ (Fin 2))), ⟪x - q, q - p⟫ ≤ 0) :
    PaperLib.ConvexBody.minimumWidth K ≤ dist p q := by
  have hnorm_pos : 0 < ‖q - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq.symm)
  let u : EuclideanSpace ℝ (Fin 2) := (‖q - p‖⁻¹ : ℝ) • (q - p)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  let fu := InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) u
  have hfu_norm : ‖fu‖ = 1 := by rw [LinearIsometryEquiv.norm_map, hu_norm]
  have hsup_pos : K.supportFun fu ≤ ⟪q, u⟫ := by
    refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
    change ⟪u, x⟫ ≤ ⟪q, u⟫
    rw [real_inner_comm x u]
    have h1 := hsupp_q x hx
    have h2 : ⟪x - q, u⟫ ≤ 0 := by
      simp only [u, inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hnorm_pos.le) h1
    rw [inner_sub_left] at h2
    linarith
  have hsup_neg : K.supportFun (-fu) ≤ -⟪p, u⟫ := by
    refine K.supportFun_le_iff.mpr fun x hx ↦ ?_
    change -⟪u, x⟫ ≤ -⟪p, u⟫
    rw [real_inner_comm x u]
    have h1 := hsupp_p x hx
    have hpq_neg : p - q = -(q - p) := by abel
    rw [hpq_neg, inner_neg_right] at h1
    have h2 : 0 ≤ ⟪x - p, u⟫ := by
      simp only [u, inner_smul_right]
      exact mul_nonneg (inv_nonneg.mpr hnorm_pos.le) (by linarith)
    rw [inner_sub_left] at h2
    linarith
  have _ := hp
  have _ := hq
  have hw_le : K.width fu ≤ dist p q := by
    rw [K.width_def, dist_comm, dist_eq_norm]
    have hdiff : ⟪q, u⟫ - ⟪p, u⟫ = ‖q - p‖ := by
      rw [← inner_sub_left]
      simp only [u, inner_smul_right, real_inner_self_eq_norm_sq]
      field_simp [hnorm_pos.ne']
    linarith
  exact (PaperLib.ConvexBody.minimumWidth_le_width_of_norm_eq_one K hfu_norm).trans hw_le

end OrthogonalSupportWidth

end ConvexBody

/-! ### Canonical Planar-to-Spatial Affine Isometry and Strictly Positively Convex Polygon Bodies -/

namespace EuclideanGeometry

/-- Canonical coordinate linear isometry $\mathbb{R}^2 \hookrightarrow \mathbb{R}^3$ sending
$(x_0, x_1) \mapsto (x_0, x_1, 0)$. -/
noncomputable def planeToSpaceLinearIsometry :
    EuclideanSpace ℝ (Fin 2) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![x 0, x 1, 0]
  map_add' x y := by
    ext i
    fin_cases i <;> simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    have hsq : ‖(WithLp.toLp 2 ![x 0, x 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_three, Fin.sum_univ_two]
      simp
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Canonical coordinate affine isometry $\mathbb{R}^2 \hookrightarrow \mathbb{R}^3$ sending
$(x_0, x_1) \mapsto (x_0, x_1, 0)$. -/
noncomputable def planeToSpaceAffineIsometry :
    EuclideanSpace ℝ (Fin 2) →ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  planeToSpaceLinearIsometry.toAffineIsometry

@[simp]
theorem planeToSpaceAffineIsometry_apply (x : EuclideanSpace ℝ (Fin 2)) :
    planeToSpaceAffineIsometry x = WithLp.toLp 2 ![x 0, x 1, 0] := by
  rfl

end EuclideanGeometry

namespace Polygon

/-- Packages `poly.hull ℝ` of a strictly positively convex planar $n$-gon as a `ConvexBody`. -/
noncomputable def IsStrictlyPosConvex.hullConvexBody {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    ConvexBody (EuclideanSpace ℝ (Fin 2)) where
  carrier := poly.hull ℝ
  convex' := poly.convex_hull ℝ
  isCompact' := by
    rw [hull_def]
    exact (Set.finite_range poly).isCompact_convexHull ℝ
  nonempty' := ⟨_, interior_subset hconv.centroid_mem_interior_hull⟩

@[simp]
theorem IsStrictlyPosConvex.coe_hullConvexBody {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    ((hconv.hullConvexBody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) = poly.hull ℝ := by
  rfl

theorem IsStrictlyPosConvex.isPolytope_hullConvexBody {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    Convex.IsPolytope ((hconv.hullConvexBody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  refine Convex.isPolytope_iff.mpr ⟨Finset.univ.image poly, ?_⟩
  rw [hconv.coe_hullConvexBody, hull_def, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rfl

theorem IsStrictlyPosConvex.ncard_extremePoints_hullConvexBody {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (hconv : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    Set.ncard (((hconv.hullConvexBody : ConvexBody (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))).extremePoints ℝ) = n := by
  rw [hconv.coe_hullConvexBody, hconv.extremePoints_hull, vertexSet_def,
    Set.ncard_range_of_injective hconv.injective, Nat.card_fin]

end Polygon
