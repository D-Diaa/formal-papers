module

public import PaperLib.AlgebraicGeometry.CalabiYau.ReflexivePolytope
public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import TauCeti.Analysis.Convex.Caratheodory

/-!
# Direct Sums of Convex Polytopes, Polar Products, and Facet Multiplicativity

Theory of the $L^2$ direct sum of convex sets and polytopes in `WithLp 2 (E₁ × E₂)`, its
one-sided and Batyrev polar product laws, facet-count multiplicativity for origin-interior
polytopes, specializations on `Fin (m + n) → ℝ` and `EuclideanSpace ℝ (Fin (m + n))`, closure of
Batyrev reflexivity under direct sums, and two-dimensional benchmark and sharpness witnesses.

## Main declarations

- `Convex.inlL2`, `Convex.inrL2`, `Convex.inlL2_apply`, `Convex.inrL2_apply`,
  `Convex.inner_withLpProd`
- `Convex.directSum`, `Convex.directSum_def`, `Convex.convex_directSum`,
  `Convex.isCompact_directSum`, `Convex.isCompact_directSum_of_finiteDimensional`,
  `Convex.isPolytope_directSum`, `Convex.zero_mem_directSum`, `Convex.zero_mem_interior_directSum`
- `Convex.oneSidedPolar_directSum`, `AlgebraicGeometry.batyrevPolar_directSum`,
  `Convex.extremePoints_withLp_prod`
- `Convex.faceCount_facets_eq_ncard_extremePoints_oneSidedPolar`,
  `Convex.faceCount_directSum_facets`
- `Convex.piAppendLinearEquiv`, `Convex.withLpPiAppendLinearEquiv`, `Convex.piDirectSum`,
  `Convex.piDirectSum_def`, `Convex.piDirectSum_eq_convexHull`, `Convex.isPolytope_piDirectSum`,
  `Convex.zero_mem_interior_piDirectSum`, `Convex.faceCount_piDirectSum_facets`
- `AlgebraicGeometry.euclideanAppendEquiv`, `AlgebraicGeometry.euclideanDirectSum`,
  `AlgebraicGeometry.euclideanDirectSum_def`, `AlgebraicGeometry.euclideanDirectSum_eq_convexHull`,
  `AlgebraicGeometry.batyrevPolar_euclideanDirectSum`,
  `AlgebraicGeometry.isReflexivePolytope_euclideanDirectSum`,
  `AlgebraicGeometry.faceCount_euclideanDirectSum_facets`
- Witnesses: `Convex.symmUnitInterval`, `Convex.faceCount_piDirectSum_symmUnitInterval`,
  `Convex.faceCount_piDirectSum_unitInterval_ne`,
  `AlgebraicGeometry.euclideanDirectSum_hypercubePolytope_one_eq_crossPolytope_two`,
  `AlgebraicGeometry.isReflexivePolytope_euclideanDirectSum_hypercube_one`,
  `AlgebraicGeometry.faceCount_euclideanDirectSum_hypercube_one`,
  `AlgebraicGeometry.not_isReflexivePolytope_euclideanDirectSum_asymmetric`
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise Polynomial RealInnerProductSpace

namespace Convex

/-! ### 1. Orthogonal inclusions and `L²` direct sums -/

section Inclusions

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- Canonical linear isometric inclusion `x ↦ (x, 0)` of `E₁` into `WithLp 2 (E₁ × E₂)`. -/
noncomputable def inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ E₁ E₂
  norm_map' := WithLp.norm_toLp_fst 2 E₁ E₂

/-- Canonical linear isometric inclusion `y ↦ (0, y)` of `E₂` into `WithLp 2 (E₁ × E₂)`. -/
noncomputable def inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂) where
  toLinearMap := (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ E₁ E₂
  norm_map' := WithLp.norm_toLp_snd 2 E₁ E₂

/-- Definitional unfolding of `Convex.inlL2`. -/
theorem inlL2_def : (inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) =
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inl ℝ E₁ E₂
      norm_map' := WithLp.norm_toLp_fst 2 E₁ E₂ } := rfl

/-- Definitional unfolding of `Convex.inrL2`. -/
theorem inrL2_def : (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)) =
    { toLinearMap := (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm.toLinearMap ∘ₗ LinearMap.inr ℝ E₁ E₂
      norm_map' := WithLp.norm_toLp_snd 2 E₁ E₂ } := rfl

/-- Evaluation of `Convex.inlL2`: `inlL2 x = WithLp.toLp 2 (x, 0)`. -/
@[simp, grind =] theorem inlL2_apply (x : E₁) :
    (inlL2 x : WithLp 2 (E₁ × E₂)) = WithLp.toLp 2 (x, (0 : E₂)) := rfl

/-- Evaluation of `Convex.inrL2`: `inrL2 y = WithLp.toLp 2 (0, y)`. -/
@[simp, grind =] theorem inrL2_apply (y : E₂) :
    (inrL2 y : WithLp 2 (E₁ × E₂)) = WithLp.toLp 2 ((0 : E₁), y) := rfl

end Inclusions

section InnerProd

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]

/-- Inner product formula on `WithLp 2 (E₁ × E₂)` evaluated on pairs `WithLp.toLp 2 (x₁, x₂)` and
`WithLp.toLp 2 (y₁, y₂)`. -/
theorem inner_withLpProd (x₁ : E₁) (x₂ : E₂) (y₁ : E₁) (y₂ : E₂) :
    ⟪WithLp.toLp 2 (x₁, x₂), WithLp.toLp 2 (y₁, y₂)⟫ = ⟪x₁, y₁⟫ + ⟪x₂, y₂⟫ := rfl

end InnerProd

section DirectSumBasic

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]

/-- The **convex direct sum** `P ⊕ Q` of `P ⊆ E₁` and `Q ⊆ E₂` in `WithLp 2 (E₁ × E₂)`, defined as
`convexHull ℝ (inlL2 '' P ∪ inrL2 '' Q)`. -/
noncomputable def directSum (P : Set E₁) (Q : Set E₂) : Set (WithLp 2 (E₁ × E₂)) :=
  convexHull ℝ (inlL2 '' P ∪ inrL2 '' Q)

/-- Definitional unfolding of `Convex.directSum`. -/
theorem directSum_def (P : Set E₁) (Q : Set E₂) :
    directSum P Q = convexHull ℝ (inlL2 '' P ∪ inrL2 '' Q) := rfl

/-- The direct sum `directSum P Q` is convex over `ℝ`. -/
theorem convex_directSum (P : Set E₁) (Q : Set E₂) : Convex ℝ (directSum P Q) :=
  convex_convexHull ℝ _

/-- Every point of `P` embeds into `directSum P Q` via `inlL2`. -/
theorem inlL2_mem_directSum {P : Set E₁} (Q : Set E₂) {x : E₁} (hx : x ∈ P) :
    (inlL2 x : WithLp 2 (E₁ × E₂)) ∈ directSum P Q :=
  subset_convexHull ℝ _ (Or.inl ⟨x, hx, rfl⟩)

/-- Every point of `Q` embeds into `directSum P Q` via `inrL2`. -/
theorem inrL2_mem_directSum (P : Set E₁) {Q : Set E₂} {y : E₂} (hy : y ∈ Q) :
    (inrL2 y : WithLp 2 (E₁ × E₂)) ∈ directSum P Q :=
  subset_convexHull ℝ _ (Or.inr ⟨y, hy, rfl⟩)

private lemma exists_convex_combo_scaled {E : Type*} [AddCommGroup E] [Module ℝ E]
    {S : Set E} (hS : Convex ℝ S) (hSne : S.Nonempty) {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {x₁ x₂ : E} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) :
    ∃ x ∈ S, a • (s₁ • x₁) + b • (s₂ • x₂) = (a * s₁ + b * s₂) • x := by
  let t : ℝ := a * s₁ + b * s₂
  by_cases ht0 : t = 0
  · obtain ⟨x₀, hx₀⟩ := hSne
    exact ⟨x₀, hx₀, by rw [smul_smul, smul_smul, show a * s₁ = 0 by nlinarith,
      show b * s₂ = 0 by nlinarith, zero_add]; simp⟩
  · have ht_pos : 0 < t := lt_of_le_of_ne (by positivity) (Ne.symm ht0)
    refine ⟨(a * s₁ / t) • x₁ + (b * s₂ / t) • x₂, hS hx₁ hx₂ (by positivity) (by positivity)
      (by dsimp [t]; rw [← add_div, div_self ht_pos.ne']),
      by rw [smul_add, smul_smul, smul_smul, smul_smul, smul_smul,
        mul_div_cancel₀ _ ht_pos.ne', mul_div_cancel₀ _ ht_pos.ne']⟩

/-- Parametric convex-combination description of `directSum P Q` for nonempty convex sets. -/
theorem mem_directSum_iff_of_convex {P : Set E₁} {Q : Set E₂}
    (hP : Convex ℝ P) (hPne : P.Nonempty) (hQ : Convex ℝ Q) (hQne : Q.Nonempty)
    {z : WithLp 2 (E₁ × E₂)} :
    z ∈ directSum P Q ↔
      ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ P, ∃ y ∈ Q, z = WithLp.toLp 2 ((1 - t) • x, t • y) := by
  refine ⟨fun hz ↦ ?_, fun ⟨t, ht, x, hx, y, hy, hzeq⟩ ↦ ?_⟩
  · let S : Set (WithLp 2 (E₁ × E₂)) :=
      {w | ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ P, ∃ y ∈ Q, w = WithLp.toLp 2 ((1 - t) • x, t • y)}
    have hSconv : Convex ℝ S := by
      rintro _ ⟨t₁, ht₁, x₁, hx₁, y₁, hy₁, rfl⟩ _ ⟨t₂, ht₂, x₂, hx₂, y₂, hy₂, rfl⟩ a b ha hb hab
      obtain ⟨x, hxP, hx_eq⟩ := exists_convex_combo_scaled hP hPne (sub_nonneg.mpr ht₁.2)
        (sub_nonneg.mpr ht₂.2) ha hb hx₁ hx₂
      obtain ⟨y, hyQ, hy_eq⟩ := exists_convex_combo_scaled hQ hQne ht₁.1 ht₂.1 ha hb hy₁ hy₂
      refine ⟨a * t₁ + b * t₂, ⟨by nlinarith [ht₁.1, ht₂.1], by nlinarith [ht₁.2, ht₂.2]⟩,
        x, hxP, y, hyQ, by
          apply WithLp.ofLp_injective 2
          simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Prod.smul_mk, Prod.mk_add_mk, hx_eq,
            hy_eq, show a * (1 - t₁) + b * (1 - t₂) = 1 - (a * t₁ + b * t₂) by linarith]⟩
    refine convexHull_min ?_ hSconv hz
    rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · obtain ⟨y₀, hy₀⟩ := hQne; exact ⟨0, ⟨le_rfl, zero_le_one⟩, x, hx, y₀, hy₀, by simp⟩
    · obtain ⟨x₀, hx₀⟩ := hPne; exact ⟨1, ⟨zero_le_one, le_rfl⟩, x₀, hx₀, y, hy, by simp⟩
  · rw [hzeq, show WithLp.toLp 2 ((1 - t) • x, t • y) = (1 - t) • (inlL2 x : WithLp 2 (E₁ × E₂)) +
        t • (inrL2 y : WithLp 2 (E₁ × E₂)) from by apply WithLp.ofLp_injective 2; simp]
    exact (convex_directSum P Q) (inlL2_mem_directSum Q hx) (inrL2_mem_directSum P hy)
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- In arbitrary real normed spaces, the direct sum of two compact convex sets is compact. -/
theorem isCompact_directSum {P : Set E₁} {Q : Set E₂}
    (hP : IsCompact P) (hPconv : Convex ℝ P) (hQ : IsCompact Q) (hQconv : Convex ℝ Q) :
    IsCompact (directSum P Q) := by
  rcases P.eq_empty_or_nonempty with rfl | hPne
  · rw [directSum_def, image_empty, empty_union]
    have hlin := (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap.image_convexHull Q
    change IsCompact (convexHull ℝ ((inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap '' Q))
    rw [← hlin, hQconv.convexHull_eq]; exact hQ.image inrL2.continuous
  rcases Q.eq_empty_or_nonempty with rfl | hQne
  · rw [directSum_def, image_empty, union_empty]
    have hlin := (inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap.image_convexHull P
    change IsCompact (convexHull ℝ ((inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap '' P))
    rw [← hlin, hPconv.convexHull_eq]; exact hP.image inlL2.continuous
  let φ : ℝ × E₁ × E₂ → WithLp 2 (E₁ × E₂) :=
    fun a ↦ WithLp.toLp 2 ((1 - a.1) • a.2.1, a.1 • a.2.2)
  rw [show directSum P Q = φ '' (Icc (0 : ℝ) 1 ×ˢ P ×ˢ Q) from by
    ext z; rw [mem_directSum_iff_of_convex hPconv hPne hQconv hQne]
    simp only [mem_image, mem_prod, Prod.exists, φ]
    exact ⟨fun ⟨t, ht, x, hx, y, hy, h⟩ ↦ ⟨t, x, y, ⟨ht, hx, hy⟩, h.symm⟩,
      fun ⟨t, x, y, ⟨ht, hx, hy⟩, h⟩ ↦ ⟨t, ht, x, hx, y, hy, h.symm⟩⟩]
  exact (isCompact_Icc.prod (hP.prod hQ)).image <| (WithLp.prod_continuous_toLp 2 E₁ E₂).comp
    (((continuous_const.sub continuous_fst).smul (continuous_fst.comp continuous_snd)).prodMk
      (continuous_fst.smul (continuous_snd.comp continuous_snd)))

/-- In finite-dimensional real normed spaces, the direct sum of any two compact sets is compact. -/
theorem isCompact_directSum_of_finiteDimensional
    [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂]
    {P : Set E₁} {Q : Set E₂} (hP : IsCompact P) (hQ : IsCompact Q) :
    IsCompact (directSum P Q) :=
  ((hP.image inlL2.continuous).union (hQ.image inrL2.continuous)).convexHull

/-- The direct sum of two convex polytopes is a convex polytope. -/
theorem isPolytope_directSum {P : Set E₁} {Q : Set E₂} (hP : IsPolytope P) (hQ : IsPolytope Q) :
    IsPolytope (directSum P Q) := by
  classical
  obtain ⟨S, rfl⟩ := hP; obtain ⟨T, rfl⟩ := hQ
  refine ⟨S.image inlL2 ∪ T.image inrL2, ?_⟩
  rw [Finset.coe_union, Finset.coe_image, Finset.coe_image, directSum_def]
  have h1 := (inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap.image_convexHull (S : Set E₁)
  have h2 := (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap.image_convexHull (T : Set E₂)
  refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
    (convexHull_min (union_subset ?_ ?_) (convex_convexHull ℝ _))
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact subset_convexHull ℝ _ (Or.inl ⟨x, subset_convexHull ℝ _ hx, rfl⟩)
    · exact subset_convexHull ℝ _ (Or.inr ⟨y, subset_convexHull ℝ _ hy, rfl⟩)
  · change (inlL2 : E₁ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap '' convexHull ℝ (S : Set E₁) ⊆ _
    rw [h1]; exact convexHull_mono subset_union_left
  · change (inrL2 : E₂ →ₗᵢ[ℝ] WithLp 2 (E₁ × E₂)).toLinearMap '' convexHull ℝ (T : Set E₂) ⊆ _
    rw [h2]; exact convexHull_mono subset_union_right

/-- If `0 ∈ P` or `0 ∈ Q`, then `0 ∈ directSum P Q`. -/
theorem zero_mem_directSum {P : Set E₁} {Q : Set E₂} (h0 : (0 : E₁) ∈ P ∨ (0 : E₂) ∈ Q) :
    (0 : WithLp 2 (E₁ × E₂)) ∈ directSum P Q :=
  h0.elim (fun h ↦ by simpa [map_zero] using inlL2_mem_directSum Q h)
    (fun h ↦ by simpa [map_zero] using inrL2_mem_directSum P h)

/-- If `0 ∈ interior P` and `0 ∈ interior Q`, then `0 ∈ interior (directSum P Q)`. -/
theorem zero_mem_interior_directSum {P : Set E₁} {Q : Set E₂}
    (hP : (0 : E₁) ∈ interior P) (hQ : (0 : E₂) ∈ interior Q) :
    (0 : WithLp 2 (E₁ × E₂)) ∈ interior (directSum P Q) := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hP)
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hQ)
  refine mem_interior_iff_mem_nhds.mpr
    (Metric.mem_nhds_iff.mpr ⟨min r₁ r₂ / 2, half_pos (lt_min hr₁ hr₂), fun z hz ↦ ?_⟩)
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hfst_le := WithLp.norm_fst_le E₁ z; have hsnd_le := WithLp.norm_snd_le E₁ z
  have hz1 : (2 : ℝ) • z.fst ∈ P := hball₁ <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [hz.trans_le (div_le_div_of_nonneg_right (min_le_left r₁ r₂) zero_le_two)]
  have hz2 : (2 : ℝ) • z.snd ∈ Q := hball₂ <| by
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg zero_le_two]
    linarith [hz.trans_le (div_le_div_of_nonneg_right (min_le_right r₁ r₂) zero_le_two)]
  rw [show z = (1 / 2 : ℝ) • (inlL2 ((2 : ℝ) • z.fst) : WithLp 2 (E₁ × E₂)) +
      (1 / 2 : ℝ) • (inrL2 ((2 : ℝ) • z.snd) : WithLp 2 (E₁ × E₂)) from by
    apply WithLp.ofLp_injective 2; ext <;> simp [smul_smul]]
  exact (convex_directSum P Q) (inlL2_mem_directSum Q hz1) (inrL2_mem_directSum P hz2)
    (by norm_num) (by norm_num) (by norm_num)

end DirectSumBasic

/-! ### 2. Polar product and extreme points of `WithLp` products -/

section PolarAndExtreme

/-- **Polar product theorem**: the one-sided polar of `directSum P Q` in `WithLp 2 (E₁ × E₂)` is
the `WithLp 2` product of the one-sided polars of `P` and `Q`. -/
theorem oneSidedPolar_directSum {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (P : Set E₁) (Q : Set E₂) :
    InnerProductSpace.oneSidedPolar (directSum P Q) =
      WithLp.toLp 2 ''
        (InnerProductSpace.oneSidedPolar P ×ˢ InnerProductSpace.oneSidedPolar Q) := by
  rw [directSum_def, InnerProductSpace.oneSidedPolar_convexHull,
    InnerProductSpace.oneSidedPolar_union]
  ext z; simp only [mem_inter_iff, InnerProductSpace.mem_oneSidedPolar, mem_image, Prod.exists,
    mem_prod, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, inlL2_apply, inrL2_apply]
  exact ⟨fun ⟨hz₁, hz₂⟩ ↦ ⟨z.fst, z.snd,
      ⟨fun x hx ↦ by simpa [WithLp.prod_inner_apply] using hz₁ x hx,
       fun y hy ↦ by simpa [WithLp.prod_inner_apply] using hz₂ y hy⟩, rfl⟩,
    fun ⟨y₁, y₂, ⟨hy₁, hy₂⟩, heq⟩ ↦ heq ▸
      ⟨fun x hx ↦ by simpa [WithLp.prod_inner_apply] using hy₁ x hx,
       fun y hy ↦ by simpa [WithLp.prod_inner_apply] using hy₂ y hy⟩⟩

/-- Extreme points commute with `WithLp.toLp 2` products:
`(WithLp.toLp 2 '' (S ×ˢ T)).extremePoints ℝ =
WithLp.toLp 2 '' (S.extremePoints ℝ ×ˢ T.extremePoints ℝ)`. -/
theorem extremePoints_withLp_prod {E₁ E₂ : Type*} [AddCommGroup E₁] [Module ℝ E₁]
    [AddCommGroup E₂] [Module ℝ E₂] (S : Set E₁) (T : Set E₂) :
    (WithLp.toLp 2 '' (S ×ˢ T)).extremePoints ℝ =
      WithLp.toLp 2 '' (S.extremePoints ℝ ×ˢ T.extremePoints ℝ) := by
  let e := (WithLp.linearEquiv 2 ℝ (E₁ × E₂)).symm
  change (e '' (S ×ˢ T)).extremePoints ℝ = e '' (S.extremePoints ℝ ×ˢ T.extremePoints ℝ)
  rw [← image_extremePoints e (S ×ˢ T), extremePoints_prod]

end PolarAndExtreme

end Convex

namespace AlgebraicGeometry

open Convex

/-- **Batyrev polar product theorem**: the Batyrev polar of `Convex.directSum P Q` equals the
`WithLp 2` product of the Batyrev polars of `P` and `Q`. -/
theorem batyrevPolar_directSum {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] (P : Set E₁) (Q : Set E₂) :
    batyrevPolar (Convex.directSum P Q) =
      WithLp.toLp 2 '' (batyrevPolar P ×ˢ batyrevPolar Q) := by
  rw [batyrevPolar_eq_neg_oneSidedPolar, oneSidedPolar_directSum,
    batyrevPolar_eq_neg_oneSidedPolar, batyrevPolar_eq_neg_oneSidedPolar]
  ext z; simp only [Set.mem_neg, mem_image, mem_prod, Prod.exists]
  exact ⟨fun ⟨y₁, y₂, ⟨hy₁, hy₂⟩, hneg⟩ ↦ ⟨-y₁, -y₂, ⟨by simpa using hy₁, by simpa using hy₂⟩,
      by apply WithLp.ofLp_injective 2
         simpa [WithLp.ofLp_neg] using congrArg (fun w : WithLp 2 (E₁ × E₂) ↦ (-w).ofLp) hneg⟩,
    fun ⟨y₁, y₂, ⟨hy₁, hy₂⟩, heq⟩ ↦ heq ▸ ⟨-y₁, -y₂, ⟨hy₁, hy₂⟩,
      by apply WithLp.ofLp_injective 2; simp [WithLp.ofLp_neg]⟩⟩

end AlgebraicGeometry

namespace Convex

/-! ### 3. Facet multiplicativity under `L²` direct sums -/

section FacetMultiplicativity

private lemma affineDim_eq_finrank_of_interior_nonempty {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : (interior K).Nonempty) : affineDim K = Module.finrank ℝ E := by
  obtain ⟨p, hp⟩ := hK
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hp)
  refine le_antisymm (by rw [affineDim_def]; exact Submodule.finrank_le _) ?_
  rw [← affineDim_closedBall_eq_finrank p (half_pos hr)]
  exact affineDim_mono ((Metric.closedBall_subset_ball (half_lt_self hr)).trans hball)

/-- For any convex polytope `K` with `0 ∈ interior K` in a nontrivial finite-dimensional real inner
product space, the number of facets of `K` equals the number of extreme points of its one-sided
polar `K°`. -/
theorem faceCount_facets_eq_ncard_extremePoints_oneSidedPolar {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
    {K : Set E} (hK : IsPolytope K) (h0 : (0 : E) ∈ interior K) :
    faceCount K (Module.finrank ℝ E - 1) =
      ((InnerProductSpace.oneSidedPolar K).extremePoints ℝ).ncard := by
  let K' := InnerProductSpace.oneSidedPolar K
  obtain ⟨hK'_poly, h0', hK''⟩ := isPolytope_oneSidedPolar_of_zero_mem_interior hK h0
  have hdimK := affineDim_eq_finrank_of_interior_nonempty ⟨0, h0⟩
  have hpos : 1 ≤ affineDim K := by rw [hdimK]; exact Module.finrank_pos
  have hbij_face : Nat.card {F : Set E // IsKFace K (Module.finrank ℝ E - 1) F} =
      Nat.card {F : Set E // IsFacet K F} := Nat.card_congr
    { toFun := fun ⟨F, hF⟩ ↦ ⟨F, (isFacet_iff_isKFace_sub_one hpos).mpr (hdimK ▸ hF)⟩
      invFun := fun ⟨F, hF⟩ ↦ ⟨F, hdimK ▸ (isFacet_iff_isKFace_sub_one hpos).mp hF⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hdual_spec : ∀ w ∈ K'.extremePoints ℝ,
      IsFacet K (dualFace K {w}) ∧ dualFace K' (dualFace K {w}) = {w} := fun w hw ↦ by
    have h1 := isFacet_dualFace_singleton_of_mem_extremePoints hK'_poly h0' hw
    have h2 := dualFace_dualFace_of_zero_mem_interior hK'_poly h0'
      ((hK'_poly.isFace_iff_isExtreme (convex_singleton w)).mpr (isExtreme_singleton.mpr hw))
    rw [hK''] at h1 h2; exact ⟨h1, h2⟩
  have hbij : {F : Set E | IsFacet K F} =
      (fun w : E ↦ dualFace K {w}) '' (K'.extremePoints ℝ) := by
    ext F; simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hF ↦ ?_, fun ⟨w, hw, hwF⟩ ↦ hwF ▸ (hdual_spec w hw).1⟩
    obtain ⟨w, hw, hw_eq⟩ := exists_mem_extremePoints_dualFace_eq_singleton_of_isFacet hK h0 hF
    exact ⟨w, hw, by rw [← dualFace_dualFace_of_zero_mem_interior hK h0 hF.isFace, hw_eq]⟩
  have hinj : Set.InjOn (fun w : E ↦ dualFace K {w}) (K'.extremePoints ℝ) :=
    fun w₁ hw₁ w₂ hw₂ heq ↦ singleton_eq_singleton_iff.mp (((hdual_spec w₁ hw₁).2).symm.trans
      ((congrArg (dualFace K') heq).trans (hdual_spec w₂ hw₂).2))
  rw [faceCount_def, hbij_face, ← Set.ncard_ofPred (IsFacet K), hbij, hinj.ncard_image]

/-- **Facet multiplicativity under `L²` direct sums**: for origin-interior convex polytopes `P` and
`Q` in nontrivial finite-dimensional real inner product spaces `E₁` and `E₂`, the facet count of
`directSum P Q` equals the product of the facet counts of `P` and `Q`. -/
theorem faceCount_directSum_facets {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [FiniteDimensional ℝ E₁] [Nontrivial E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [FiniteDimensional ℝ E₂] [Nontrivial E₂]
    {P : Set E₁} {Q : Set E₂} (hP : IsPolytope P) (hQ : IsPolytope Q)
    (h0P : (0 : E₁) ∈ interior P) (h0Q : (0 : E₂) ∈ interior Q) :
    faceCount (directSum P Q) (Module.finrank ℝ (WithLp 2 (E₁ × E₂)) - 1) =
      faceCount P (Module.finrank ℝ E₁ - 1) * faceCount Q (Module.finrank ℝ E₂ - 1) := by
  have h1 := faceCount_facets_eq_ncard_extremePoints_oneSidedPolar (E := WithLp 2 (E₁ × E₂))
    (isPolytope_directSum hP hQ) (zero_mem_interior_directSum h0P h0Q)
  have h2 := faceCount_facets_eq_ncard_extremePoints_oneSidedPolar hP h0P
  have h3 := faceCount_facets_eq_ncard_extremePoints_oneSidedPolar hQ h0Q
  rw [h1, h2, h3, oneSidedPolar_directSum, extremePoints_withLp_prod,
    Set.ncard_image_of_injective _ (WithLp.toLp_injective 2), Set.ncard_prod]

end FacetMultiplicativity

/-! ### 4. `Fin (m + n)` and Euclidean specializations -/

section PiDirectSum

/-- Canonical `ℝ`-linear equivalence `((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (m + n) → ℝ)` via
`Fin.append`. -/
def piAppendLinearEquiv (m n : ℕ) : ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (m + n) → ℝ) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i ↦ f (Fin.castAdd n i), fun j ↦ f (Fin.natAdd m j))
  left_inv := (Fin.appendEquiv m n).left_inv; right_inv := (Fin.appendEquiv m n).right_inv
  map_add' _ _ := by ext k; exact Fin.addCases (by simp) (by simp) k
  map_smul' _ _ := by ext k; exact Fin.addCases (by simp) (by simp) k

/-- Forward evaluation of `piAppendLinearEquiv m n`. -/
@[simp, grind =]
theorem piAppendLinearEquiv_apply {m n : ℕ} (p : (Fin m → ℝ) × (Fin n → ℝ)) :
    piAppendLinearEquiv m n p = Fin.append p.1 p.2 := rfl

/-- Inverse evaluation of `piAppendLinearEquiv m n`. -/
@[simp, grind =]
theorem piAppendLinearEquiv_symm_apply {m n : ℕ} (f : Fin (m + n) → ℝ) :
    (piAppendLinearEquiv m n).symm f =
      (fun i ↦ f (Fin.castAdd n i), fun j ↦ f (Fin.natAdd m j)) := rfl

/-- Canonical `ℝ`-linear equivalence
`WithLp 2 ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (m + n) → ℝ)` via `Fin.append`. -/
def withLpPiAppendLinearEquiv (m n : ℕ) :
    WithLp 2 ((Fin m → ℝ) × (Fin n → ℝ)) ≃ₗ[ℝ] (Fin (m + n) → ℝ) :=
  (WithLp.linearEquiv 2 ℝ ((Fin m → ℝ) × (Fin n → ℝ))).trans (piAppendLinearEquiv m n)

/-- Forward evaluation of `withLpPiAppendLinearEquiv m n`. -/
@[simp, grind =]
theorem withLpPiAppendLinearEquiv_apply {m n : ℕ} (z : WithLp 2 ((Fin m → ℝ) × (Fin n → ℝ))) :
    withLpPiAppendLinearEquiv m n z = Fin.append z.fst z.snd := rfl

/-- The **coordinate direct sum** of `P ⊆ Fin m → ℝ` and `Q ⊆ Fin n → ℝ` in `Fin (m + n) → ℝ`,
obtained by transporting `directSum P Q` along `Fin.append`. -/
noncomputable def piDirectSum {m n : ℕ} (P : Set (Fin m → ℝ)) (Q : Set (Fin n → ℝ)) :
    Set (Fin (m + n) → ℝ) :=
  withLpPiAppendLinearEquiv m n '' directSum P Q

/-- Definitional unfolding of `Convex.piDirectSum`. -/
theorem piDirectSum_def {m n : ℕ} (P : Set (Fin m → ℝ)) (Q : Set (Fin n → ℝ)) :
    piDirectSum P Q = withLpPiAppendLinearEquiv m n '' directSum P Q := rfl

/-- Convex-hull presentation of `piDirectSum P Q` in `Fin (m + n) → ℝ`. -/
theorem piDirectSum_eq_convexHull {m n : ℕ} (P : Set (Fin m → ℝ)) (Q : Set (Fin n → ℝ)) :
    piDirectSum P Q = convexHull ℝ ((fun x : Fin m → ℝ ↦ Fin.append x 0) '' P ∪
      (fun y : Fin n → ℝ ↦ Fin.append 0 y) '' Q) := by
  rw [piDirectSum_def, directSum_def]
  have himg :=
    (withLpPiAppendLinearEquiv m n).toLinearMap.image_convexHull (inlL2 '' P ∪ inrL2 '' Q)
  change (withLpPiAppendLinearEquiv m n).toLinearMap '' convexHull ℝ (inlL2 '' P ∪ inrL2 '' Q) = _
  rw [himg, image_union, image_image, image_image]; rfl

/-- The coordinate direct sum of two convex polytopes in `Fin m → ℝ` and `Fin n → ℝ` is a convex
polytope in `Fin (m + n) → ℝ`. -/
theorem isPolytope_piDirectSum {m n : ℕ} {P : Set (Fin m → ℝ)} {Q : Set (Fin n → ℝ)}
    (hP : IsPolytope P) (hQ : IsPolytope Q) : IsPolytope (piDirectSum P Q) :=
  (isPolytope_directSum hP hQ).image_linearMap (withLpPiAppendLinearEquiv m n).toLinearMap

/-- Origin-interior preservation for `piDirectSum`: if `0 ∈ interior P` and `0 ∈ interior Q`, then
`0 ∈ interior (piDirectSum P Q)`. -/
theorem zero_mem_interior_piDirectSum {m n : ℕ} {P : Set (Fin m → ℝ)} {Q : Set (Fin n → ℝ)}
    (hP : (0 : Fin m → ℝ) ∈ interior P) (hQ : (0 : Fin n → ℝ) ∈ interior Q) :
    (0 : Fin (m + n) → ℝ) ∈ interior (piDirectSum P Q) := by
  let e := (withLpPiAppendLinearEquiv m n).toContinuousLinearEquiv
  have heq : e.toHomeomorph '' directSum P Q = piDirectSum P Q := rfl
  rw [← heq, ← e.toHomeomorph.image_interior]
  exact ⟨0, zero_mem_interior_directSum hP hQ, map_zero e⟩

/-- **Facet multiplicativity in `Fin (m + n) → ℝ`**: for `1 ≤ m`, `1 ≤ n` and origin-interior
polytopes `P ⊆ Fin m → ℝ`, `Q ⊆ Fin n → ℝ`, the facet count of `piDirectSum P Q` equals the
product of the facet counts of `P` and `Q`. -/
theorem faceCount_piDirectSum_facets {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {P : Set (Fin m → ℝ)} {Q : Set (Fin n → ℝ)}
    (hP : IsPolytope P) (hQ : IsPolytope Q)
    (h0P : (0 : Fin m → ℝ) ∈ interior P) (h0Q : (0 : Fin n → ℝ) ∈ interior Q) :
    faceCount (piDirectSum P Q) (Module.finrank ℝ (Fin (m + n) → ℝ) - 1) =
      faceCount P (Module.finrank ℝ (Fin m → ℝ) - 1) *
        faceCount Q (Module.finrank ℝ (Fin n → ℝ) - 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  let e₁ := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm.toContinuousLinearEquiv
  let e₂ := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toContinuousLinearEquiv
  let e₁₂ := ((WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).trans
    (((WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).prodCongr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))).trans
      (piAppendLinearEquiv m n))).toContinuousLinearEquiv
  let P' := e₁.toLinearEquiv.toAffineEquiv '' P; let Q' := e₂.toLinearEquiv.toAffineEquiv '' Q
  have h0P' : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior P' := by
    rw [show P' = e₁.toHomeomorph '' P from rfl, ← e₁.toHomeomorph.image_interior]
    exact ⟨0, h0P, map_zero e₁⟩
  have h0Q' : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Q' := by
    rw [show Q' = e₂.toHomeomorph '' Q from rfl, ← e₂.toHomeomorph.image_interior]
    exact ⟨0, h0Q, map_zero e₂⟩
  have hpi : piDirectSum P Q = e₁₂.toLinearEquiv.toAffineEquiv '' directSum P' Q' := by
    rw [piDirectSum_eq_convexHull, directSum_def]
    have himg := e₁₂.toLinearEquiv.toLinearMap.image_convexHull (inlL2 '' P' ∪ inrL2 '' Q')
    change _ = e₁₂.toLinearEquiv.toLinearMap '' convexHull ℝ (inlL2 '' P' ∪ inrL2 '' Q')
    rw [himg, image_union, image_image, image_image]; dsimp [P', Q']
    rw [image_image, image_image]; rfl
  rw [hpi, ← e₁₂.toLinearEquiv.finrank_eq,
    faceCount_image_affineEquiv e₁₂.toLinearEquiv.toAffineEquiv,
    faceCount_directSum_facets (hP.image_affineEquiv e₁.toLinearEquiv.toAffineEquiv)
      (hQ.image_affineEquiv e₂.toLinearEquiv.toAffineEquiv) h0P' h0Q',
    e₁.toLinearEquiv.symm.finrank_eq, e₂.toLinearEquiv.symm.finrank_eq,
    faceCount_image_affineEquiv e₁.toLinearEquiv.toAffineEquiv,
    faceCount_image_affineEquiv e₂.toLinearEquiv.toAffineEquiv]

end PiDirectSum

end Convex

namespace AlgebraicGeometry

open Convex

section EuclideanDirectSum

/-- Canonical linear isometry equivalence from `WithLp 2 (EuclideanSpace ℝ (Fin m) ×
EuclideanSpace ℝ (Fin n))` onto `EuclideanSpace ℝ (Fin (m + n))` via `Fin.append`. -/
noncomputable def euclideanAppendEquiv (m n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) where
  toFun z := WithLp.toLp 2 (Fin.append z.fst.ofLp z.snd.ofLp)
  invFun w := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ w (Fin.castAdd n i)), WithLp.toLp 2 (fun j ↦ w (Fin.natAdd m j)))
  left_inv z := by apply WithLp.ofLp_injective 2; ext <;> simp [Fin.append_left, Fin.append_right]
  right_inv _ := by apply WithLp.ofLp_injective 2; ext k; exact Fin.addCases (by simp) (by simp) k
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2; ext k; exact Fin.addCases (by simp) (by simp) k
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2; ext k; exact Fin.addCases (by simp) (by simp) k
  norm_map' z := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_add]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by simp [Fin.append_left, Fin.append_right]

/-- Forward evaluation of `euclideanAppendEquiv`. -/
@[simp, grind =]
theorem euclideanAppendEquiv_apply {m n : ℕ}
    (z : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) :
    euclideanAppendEquiv m n z = WithLp.toLp 2 (Fin.append z.fst.ofLp z.snd.ofLp) := rfl

/-- Inverse evaluation of `euclideanAppendEquiv`. -/
@[simp, grind =]
theorem euclideanAppendEquiv_symm_apply {m n : ℕ} (w : EuclideanSpace ℝ (Fin (m + n))) :
    (euclideanAppendEquiv m n).symm w =
      WithLp.toLp 2 (WithLp.toLp 2 (fun i ↦ w (Fin.castAdd n i)),
        WithLp.toLp 2 (fun j ↦ w (Fin.natAdd m j))) := rfl

/-- The **Euclidean direct sum** of `P ⊆ EuclideanSpace ℝ (Fin m)` and
`Q ⊆ EuclideanSpace ℝ (Fin n)` inside `EuclideanSpace ℝ (Fin (m + n))`. -/
noncomputable def euclideanDirectSum {m n : ℕ}
    (P : Set (EuclideanSpace ℝ (Fin m))) (Q : Set (EuclideanSpace ℝ (Fin n))) :
    Set (EuclideanSpace ℝ (Fin (m + n))) :=
  euclideanAppendEquiv m n '' Convex.directSum P Q

/-- Definitional unfolding of `AlgebraicGeometry.euclideanDirectSum`. -/
theorem euclideanDirectSum_def {m n : ℕ}
    (P : Set (EuclideanSpace ℝ (Fin m))) (Q : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanDirectSum P Q = euclideanAppendEquiv m n '' Convex.directSum P Q := rfl

/-- Convex-hull presentation of `euclideanDirectSum P Q`. -/
theorem euclideanDirectSum_eq_convexHull {m n : ℕ}
    (P : Set (EuclideanSpace ℝ (Fin m))) (Q : Set (EuclideanSpace ℝ (Fin n))) :
    euclideanDirectSum P Q = convexHull ℝ
      ((fun x : EuclideanSpace ℝ (Fin m) ↦ WithLp.toLp 2 (Fin.append x.ofLp 0)) '' P ∪
        (fun y : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (Fin.append 0 y.ofLp)) '' Q) := by
  rw [euclideanDirectSum_def, directSum_def]
  have himg := (euclideanAppendEquiv m n).toLinearEquiv.toLinearMap.image_convexHull
    (inlL2 '' P ∪ inrL2 '' Q)
  change (euclideanAppendEquiv m n).toLinearEquiv.toLinearMap ''
    convexHull ℝ (inlL2 '' P ∪ inrL2 '' Q) = _
  rw [himg, image_union, image_image, image_image]; rfl

private lemma batyrevPolar_image_linearIsometryEquiv {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (U : E ≃ₗᵢ[ℝ] F) (S : Set E) : batyrevPolar (U '' S) = U '' batyrevPolar S := by
  rw [batyrevPolar_eq_neg_oneSidedPolar, InnerProductSpace.oneSidedPolar_image_linearIsometryEquiv,
    batyrevPolar_eq_neg_oneSidedPolar]
  ext y; simp only [Set.mem_neg, mem_image]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by simp [hxy]⟩,
    fun ⟨x, hx, hxy⟩ ↦ ⟨-x, by simpa using hx, by simp [hxy]⟩⟩

/-- **Batyrev polar of a Euclidean direct sum**:
`batyrevPolar (euclideanDirectSum P Q)` equals the `Fin.append` image of
`batyrevPolar P ×ˢ batyrevPolar Q`. -/
theorem batyrevPolar_euclideanDirectSum {m n : ℕ}
    (P : Set (EuclideanSpace ℝ (Fin m))) (Q : Set (EuclideanSpace ℝ (Fin n))) :
    batyrevPolar (euclideanDirectSum P Q) =
      (fun p : EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (Fin.append p.1.ofLp p.2.ofLp)) '' (batyrevPolar P ×ˢ batyrevPolar Q) := by
  rw [euclideanDirectSum_def, batyrevPolar_image_linearIsometryEquiv, batyrevPolar_directSum,
    image_image]; rfl

private lemma intToEuclidean_append {m n : ℕ} (u : Fin m → ℤ) (v : Fin n → ℤ) :
    WithLp.toLp 2 (Fin.append (intToEuclidean m u).ofLp (intToEuclidean n v).ofLp) =
      intToEuclidean (m + n) (Fin.append u v) := by
  apply WithLp.ofLp_injective 2; ext k; exact Fin.addCases (by simp) (by simp) k

private lemma isPolytope_of_isLatticePolytope {n : ℕ} {P : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsLatticePolytope P) : Convex.IsPolytope P := by
  classical
  obtain ⟨S, rfl⟩ := hP
  exact ⟨S.image (intToEuclidean n), by rw [Finset.coe_image, latticePolytope_def]⟩

/-- **Closure of Batyrev reflexivity under Euclidean direct sums**: if `P` and `Q` are reflexive
lattice polytopes, then `euclideanDirectSum P Q` is a reflexive lattice polytope. -/
theorem isReflexivePolytope_euclideanDirectSum {m n : ℕ}
    {P : Set (EuclideanSpace ℝ (Fin m))} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hP : IsReflexivePolytope P) (hQ : IsReflexivePolytope Q) :
    IsReflexivePolytope (euclideanDirectSum P Q) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨S, hPS⟩ := hP.isLatticePolytope; obtain ⟨T, hQT⟩ := hQ.isLatticePolytope
    refine ⟨S.image (fun u ↦ Fin.append u 0) ∪ T.image (fun v ↦ Fin.append 0 v), ?_⟩
    rw [euclideanDirectSum_eq_convexHull, hPS, hQT, latticePolytope_def, latticePolytope_def,
      latticePolytope_def, Finset.coe_union, Finset.coe_image, Finset.coe_image]
    let L₁ := (euclideanAppendEquiv m n).toLinearEquiv.toLinearMap ∘ₗ inlL2.toLinearMap
    let L₂ := (euclideanAppendEquiv m n).toLinearEquiv.toLinearMap ∘ₗ inrL2.toLinearMap
    have hL₁_eq : L₁ '' (intToEuclidean m '' (S : Set _)) =
        intToEuclidean (m + n) '' ((fun u ↦ Fin.append u 0) '' (S : Set _)) := by
      rw [image_image, image_image]; congr 1; funext u; apply WithLp.ofLp_injective 2; ext k
      exact Fin.addCases (by simp [L₁, intToEuclidean_def]) (by simp [L₁, intToEuclidean_def]) k
    have hL₂_eq : L₂ '' (intToEuclidean n '' (T : Set _)) =
        intToEuclidean (m + n) '' ((fun v ↦ Fin.append 0 v) '' (T : Set _)) := by
      rw [image_image, image_image]; congr 1; funext v; apply WithLp.ofLp_injective 2; ext k
      exact Fin.addCases (by simp [L₂, intToEuclidean_def]) (by simp [L₂, intToEuclidean_def]) k
    have hL₁ := (L₁.image_convexHull _).trans (congrArg (convexHull ℝ) hL₁_eq)
    have hL₂ := (L₂.image_convexHull _).trans (congrArg (convexHull ℝ) hL₂_eq)
    change convexHull ℝ ((L₁ '' convexHull ℝ (intToEuclidean m '' (S : Set _))) ∪
      (L₂ '' convexHull ℝ (intToEuclidean n '' (T : Set _)))) = _
    rw [hL₁, hL₂]
    refine Subset.antisymm (convexHull_min (union_subset (convexHull_mono (image_mono
      subset_union_left)) (convexHull_mono (image_mono subset_union_right)))
      (convex_convexHull ℝ _)) (convexHull_min ?_ (convex_convexHull ℝ _))
    rintro _ ⟨w, ⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩, rfl⟩
    · exact subset_convexHull ℝ _
        (Or.inl (subset_convexHull ℝ _ ⟨Fin.append u 0, ⟨u, hu, rfl⟩, rfl⟩))
    · exact subset_convexHull ℝ _
        (Or.inr (subset_convexHull ℝ _ ⟨Fin.append 0 v, ⟨v, hv, rfl⟩, rfl⟩))
  · have heq : (euclideanAppendEquiv m n).toHomeomorph '' Convex.directSum P Q =
        euclideanDirectSum P Q := rfl
    rw [← heq, ← (euclideanAppendEquiv m n).toHomeomorph.image_interior]
    exact ⟨0, zero_mem_interior_directSum hP.zero_mem_interior hQ.zero_mem_interior,
      map_zero (euclideanAppendEquiv m n)⟩
  · obtain ⟨S', hS'⟩ := hP.isLatticePolytope_batyrevPolar
    obtain ⟨T', hT'⟩ := hQ.isLatticePolytope_batyrevPolar
    refine ⟨(S' ×ˢ T').image (fun p ↦ Fin.append p.1 p.2), ?_⟩
    rw [batyrevPolar_euclideanDirectSum, hS', hT', latticePolytope_def, latticePolytope_def,
      latticePolytope_def, Finset.coe_image, Finset.coe_product, ← convexHull_prod]
    let eW := (WithLp.linearEquiv 2 ℝ (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))).symm
    let L := (euclideanAppendEquiv m n).toLinearEquiv.toLinearMap ∘ₗ eW.toLinearMap
    change L '' convexHull ℝ _ = _
    rw [L.image_convexHull, image_image]; congr 1; ext z
    simp only [mem_image, mem_prod, Prod.exists]
    exact ⟨fun ⟨_, _, ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩⟩, hzu⟩ ↦
        ⟨u, v, ⟨hu, hv⟩, (intToEuclidean_append u v).symm.trans (by simpa [L, eW] using hzu)⟩,
      fun ⟨u, v, ⟨hu, hv⟩, hzw⟩ ↦ ⟨intToEuclidean m u, intToEuclidean n v, ⟨⟨u, hu, rfl⟩,
        ⟨v, hv, rfl⟩⟩, by simpa [L, eW] using (intToEuclidean_append u v).trans hzw⟩⟩

/-- **Facet multiplicativity for Euclidean direct sums**: for `1 ≤ m`, `1 ≤ n` and origin-interior
convex polytopes `P ⊆ EuclideanSpace ℝ (Fin m)` and `Q ⊆ EuclideanSpace ℝ (Fin n)`, the facet
count of `euclideanDirectSum P Q` equals the product of the facet counts of `P` and `Q`. -/
theorem faceCount_euclideanDirectSum_facets {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    {P : Set (EuclideanSpace ℝ (Fin m))} {Q : Set (EuclideanSpace ℝ (Fin n))}
    (hP : Convex.IsPolytope P) (hQ : Convex.IsPolytope Q)
    (h0P : (0 : EuclideanSpace ℝ (Fin m)) ∈ interior P)
    (h0Q : (0 : EuclideanSpace ℝ (Fin n)) ∈ interior Q) :
    faceCount (euclideanDirectSum P Q) (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + n))) - 1) =
      faceCount P (Module.finrank ℝ (EuclideanSpace ℝ (Fin m)) - 1) *
        faceCount Q (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) - 1) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩; have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp; omega)
  have hdim := (euclideanAppendEquiv m n).toLinearEquiv.finrank_eq
  rw [show euclideanDirectSum P Q =
        (euclideanAppendEquiv m n).toLinearEquiv.toAffineEquiv '' Convex.directSum P Q from rfl,
    ← hdim, faceCount_image_affineEquiv (euclideanAppendEquiv m n).toLinearEquiv.toAffineEquiv,
    faceCount_directSum_facets hP hQ h0P h0Q]

end EuclideanDirectSum

end AlgebraicGeometry

/-! ### 5. Benchmark and sharpness witnesses -/

private lemma fin_one_append_zero (x y : Fin 1 → ℝ) : Fin.append x y 0 = x 0 :=
  Fin.append_left x y 0

private lemma fin_one_append_one (x y : Fin 1 → ℝ) : Fin.append x y 1 = y 0 :=
  Fin.append_right x y 0

namespace Convex

section BenchmarkWitnesses

private lemma isPolytope_fin_one_Icc {a b : ℝ} (hab : a ≤ b) :
    IsPolytope ({x : Fin 1 → ℝ | x 0 ∈ Icc a b}) := by
  let S : Finset (Fin 1 → ℝ) := {fun _ ↦ a, fun _ ↦ b}
  have hconv : Convex ℝ ({x : Fin 1 → ℝ | x 0 ∈ Icc a b}) := fun x hx y hy u v hu hv huv ↦ by
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    have h1 : (u + v) * a = a := by rw [huv, one_mul]
    have h2 : (u + v) * b = b := by rw [huv, one_mul]
    exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hx.1 hu, mul_le_mul_of_nonneg_left hy.1 hv],
      by nlinarith [mul_le_mul_of_nonneg_left hx.2 hu, mul_le_mul_of_nonneg_left hy.2 hv]⟩
  refine ⟨S, Subset.antisymm (convexHull_min ?_ hconv) fun x hx ↦ ?_⟩
  · rintro y hy; simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff,
      mem_singleton_iff] at hy; rcases hy with rfl | rfl <;> exact ⟨by linarith, by linarith⟩
  · rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [show x = fun _ ↦ a from funext fun i ↦ by
        rw [Subsingleton.elim i 0]; exact le_antisymm hx.2 hx.1]
      exact subset_convexHull ℝ _ (Finset.mem_coe.mpr (by simp [S]))
    · have hba : 0 < b - a := sub_pos.mpr hlt
      have hmem := (convex_convexHull ℝ (S : Set (Fin 1 → ℝ)))
        (subset_convexHull ℝ _ (by simp [S] : (fun _ : Fin 1 ↦ a) ∈ _))
        (subset_convexHull ℝ _ (by simp [S] : (fun _ : Fin 1 ↦ b) ∈ _))
        (div_nonneg (sub_nonneg.mpr hx.2) hba.le) (div_nonneg (sub_nonneg.mpr hx.1) hba.le)
        (by field_simp; ring)
      rwa [show ((b - x 0) / (b - a)) • (fun _ : Fin 1 ↦ a) +
          ((x 0 - a) / (b - a)) • (fun _ : Fin 1 ↦ b) = x from by
        ext i; rw [Subsingleton.elim i 0]; simp; field_simp; ring] at hmem

private lemma extremePoints_fin_one_Icc {a b : ℝ} (hab : a < b) :
    ({x : Fin 1 → ℝ | x 0 ∈ Icc a b}).extremePoints ℝ = {fun _ ↦ a, fun _ ↦ b} := by
  ext x; simp only [mem_extremePoints_iff_left, mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
  refine ⟨fun ⟨⟨hlo, hhi⟩, h⟩ ↦ ?_, fun hx ↦ ?_⟩
  · by_contra hne; push Not at hne
    have hlt1 : a < x 0 :=
      lt_of_le_of_ne hlo fun e ↦ hne.1 (funext fun i ↦ by rw [Subsingleton.elim i 0, e])
    have hlt2 : x 0 < b :=
      lt_of_le_of_ne hhi fun e ↦ hne.2 (funext fun i ↦ by rw [Subsingleton.elim i 0, e])
    let ε := min (x 0 - a) (b - x 0) / 2
    have hε : 0 < ε := half_pos (lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2))
    have hε1 : ε ≤ (x 0 - a) / 2 := div_le_div_of_nonneg_right (min_le_left _ _) zero_le_two
    have hε2 : ε ≤ (b - x 0) / 2 := div_le_div_of_nonneg_right (min_le_right _ _) zero_le_two
    have h0 := congrFun (h (x₁ := _) (show (x - fun _ : Fin 1 ↦ ε) 0 ∈ Icc a b from
        ⟨by simp; linarith, by simp; linarith⟩) (x₂ := _) (show (x + fun _ : Fin 1 ↦ ε) 0 ∈ Icc a b
        from ⟨by simp; linarith, by simp; linarith⟩)
      ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by ext i; simp; ring⟩) 0
    simp at h0; linarith
  · rcases hx with rfl | rfl
    · refine ⟨⟨le_rfl, hab.le⟩, fun x₁ hx₁ x₂ hx₂ ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
      have h0 : u * x₁ 0 + v * x₂ 0 = a := by simpa using congrFun hcomb 0
      have hle : x₁ 0 ≤ a := by_contra fun hlt ↦ by
        push Not at hlt; have hsum0 : u * (x₁ 0 - a) + v * (x₂ 0 - a) = 0 := by
          linear_combination h0 - a * huv
        linarith [mul_pos hu (sub_pos.mpr hlt), mul_nonneg hv.le (sub_nonneg.mpr hx₂.1)]
      ext i; rw [Subsingleton.elim i 0]; exact le_antisymm hle hx₁.1
    · refine ⟨⟨hab.le, le_rfl⟩, fun x₁ hx₁ x₂ hx₂ ⟨u, v, hu, hv, huv, hcomb⟩ ↦ ?_⟩
      have h0 : u * x₁ 0 + v * x₂ 0 = b := by simpa using congrFun hcomb 0
      have hge : b ≤ x₁ 0 := by_contra fun hlt ↦ by
        push Not at hlt; have hsum0 : u * (b - x₁ 0) + v * (b - x₂ 0) = 0 := by
          linear_combination b * huv - h0
        linarith [mul_pos hu (sub_pos.mpr hlt), mul_nonneg hv.le (sub_nonneg.mpr hx₂.2)]
      ext i; rw [Subsingleton.elim i 0]; exact le_antisymm hx₁.2 hge

/-- The symmetric unit interval `[-1, 1]` in `Fin 1 → ℝ`. -/
def symmUnitInterval : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `Convex.symmUnitInterval`. -/
theorem symmUnitInterval_def : symmUnitInterval = {x : Fin 1 → ℝ | x 0 ∈ Icc (-1 : ℝ) 1} := rfl

/-- Membership characterization for `Convex.symmUnitInterval`. -/
@[simp, grind =]
theorem mem_symmUnitInterval_iff {x : Fin 1 → ℝ} :
    x ∈ symmUnitInterval ↔ x 0 ∈ Icc (-1 : ℝ) 1 := Iff.rfl

/-- `symmUnitInterval` is a convex polytope in `Fin 1 → ℝ`. -/
theorem isPolytope_symmUnitInterval : IsPolytope symmUnitInterval :=
  isPolytope_fin_one_Icc (by norm_num)

/-- The origin `0` lies in the interior of `symmUnitInterval`. -/
theorem zero_mem_interior_symmUnitInterval : (0 : Fin 1 → ℝ) ∈ interior symmUnitInterval := by
  refine mem_interior_iff_mem_nhds.mpr (Metric.mem_nhds_iff.mpr ⟨1 / 2, by norm_num, fun y hy ↦ ?_⟩)
  rw [Metric.mem_ball, dist_zero_right] at hy
  obtain ⟨h1, h2⟩ := abs_lt.mp ((norm_le_pi_norm y 0).trans_lt hy)
  exact mem_symmUnitInterval_iff.mpr ⟨by linarith, by linarith⟩

/-- **Benchmark witness (`Fin 2 → ℝ`)**: the direct sum `[-1, 1] ⊕ [-1, 1]` in `Fin 2 → ℝ` has
exactly `4` facets (edges). -/
theorem faceCount_piDirectSum_symmUnitInterval :
    faceCount (piDirectSum symmUnitInterval symmUnitInterval) 1 = 4 := by
  have hfc : faceCount symmUnitInterval 0 = 2 := by
    rw [faceCount_zero_eq_card_extremePoints isPolytope_symmUnitInterval, symmUnitInterval_def,
      extremePoints_fin_one_Icc (by norm_num), Nat.card_coe_set_eq, Set.ncard_pair]
    intro h; have h0 := congrFun h 0; norm_num at h0
  have h := faceCount_piDirectSum_facets (m := 1) (n := 1) le_rfl le_rfl
    isPolytope_symmUnitInterval isPolytope_symmUnitInterval
    zero_mem_interior_symmUnitInterval zero_mem_interior_symmUnitInterval
  simp only [Module.finrank_fin_fun] at h; rw [h, hfc]

/-- Sharpness witness for `0 ∈ interior`: `I = [0, 1]` has `faceCount I 0 = 2`, while `I ⊕ I`
in `Fin 2 → ℝ` is the standard triangle with `3` edges (`3 ≠ 2 * 2`). -/
theorem faceCount_piDirectSum_unitInterval_ne :
    let I : Set (Fin 1 → ℝ) := {x | x 0 ∈ Icc (0 : ℝ) 1}
    IsPolytope I ∧ faceCount I 0 = 2 ∧ faceCount (piDirectSum I I) 1 = 3 ∧
      faceCount (piDirectSum I I) 1 ≠ faceCount I 0 * faceCount I 0 := by
  intro I; have hI_poly : IsPolytope I := isPolytope_fin_one_Icc zero_le_one
  have hI_fc : faceCount I 0 = 2 := by
    rw [faceCount_zero_eq_card_extremePoints hI_poly, extremePoints_fin_one_Icc zero_lt_one,
      Nat.card_coe_set_eq, Set.ncard_pair]
    intro h; have h0 := congrFun h 0; norm_num at h0
  have htri : piDirectSum I I = pyramid (pyramid {(0 : Fin 2 → ℝ)} ![1, 0]) ![0, 1] := by
    rw [piDirectSum_eq_convexHull, pyramid_def, pyramid_def]
    refine Subset.antisymm (convexHull_min ?_ (convex_convexHull ℝ _))
      (convexHull_min ?_ (convex_convexHull ℝ _))
    · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
      · rw [show (fun x : Fin 1 → ℝ ↦ Fin.append x 0) x = (1 - x 0) • (0 : Fin 2 → ℝ) +
            x 0 • (![1, 0] : Fin 2 → ℝ) from by
          ext i; fin_cases i <;> simp [fin_one_append_zero, fin_one_append_one]]
        exact subset_convexHull ℝ _ (Or.inr ((convex_convexHull ℝ _) (subset_convexHull ℝ _
          (Or.inr rfl)) (subset_convexHull ℝ _ (Or.inl rfl)) (sub_nonneg.mpr hx.2) hx.1
          (sub_add_cancel 1 (x 0))))
      · rw [show (fun y : Fin 1 → ℝ ↦ Fin.append 0 y) y = (1 - y 0) • (0 : Fin 2 → ℝ) +
            y 0 • (![0, 1] : Fin 2 → ℝ) from by
          ext i; fin_cases i <;> simp [fin_one_append_zero, fin_one_append_one]]
        exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (Or.inr (subset_convexHull ℝ _
          (Or.inr rfl)))) (subset_convexHull ℝ _ (Or.inl rfl)) (sub_nonneg.mpr hy.2) hy.1
          (sub_add_cancel 1 (y 0))
    · rintro z (rfl | hz)
      · exact subset_convexHull ℝ _ (Or.inr ⟨fun _ ↦ 1, ⟨zero_le_one, le_rfl⟩, by
          ext i; fin_cases i <;> simp [fin_one_append_zero, fin_one_append_one]⟩)
      · refine convexHull_min ?_ (convex_convexHull ℝ _) hz; rintro w (rfl | hw)
        · exact subset_convexHull ℝ _ (Or.inl ⟨fun _ ↦ 1, ⟨zero_le_one, le_rfl⟩, by
            ext i; fin_cases i <;> simp [fin_one_append_zero, fin_one_append_one]⟩)
        · rw [mem_singleton_iff] at hw; subst hw; exact subset_convexHull ℝ _ (Or.inl ⟨0,
            ⟨le_rfl, zero_le_one⟩, by
              ext i; fin_cases i <;> simp [fin_one_append_zero, fin_one_append_one]⟩)
  have htri_fc : faceCount (piDirectSum I I) 1 = 3 := by
    rw [htri]; have hcoeff := congrArg (fun p : ℤ[X] ↦ p.coeff 1) facePoly_unitTriangle_fin_two
    rw [coeff_facePoly] at hcoeff
    have hX : (3 + 3 * Polynomial.X + Polynomial.X ^ 2 : ℤ[X]).coeff 1 = 3 := by
      simp [Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [hX] at hcoeff; omega
  exact ⟨hI_poly, hI_fc, htri_fc, by rw [htri_fc, hI_fc]; decide⟩

end BenchmarkWitnesses

end Convex

namespace AlgebraicGeometry

open Convex

section BenchmarkWitnesses

private lemma single_mem_crossPolytope_two {i : Fin 2} {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    WithLp.toLp 2 (Pi.single i t) ∈ crossPolytope 2 := by
  rw [crossPolytope_def, latticePolytope_def, show WithLp.toLp 2 (Pi.single i t) =
      ((1 - t) / 2) • intToEuclidean 2 (Pi.single i (-1 : ℤ)) +
      ((1 + t) / 2) • intToEuclidean 2 (Pi.single i (1 : ℤ)) from by
    apply WithLp.ofLp_injective 2; ext j; by_cases hji : j = i
    · subst hji; simp; ring
    · simp [Pi.single_eq_of_ne hji]]
  exact (convex_convexHull ℝ _) (subset_convexHull ℝ _ (mem_image_of_mem _ (Finset.mem_coe.mpr
      (mem_crossPolytopeIntVertices_iff.mpr (Or.inr ⟨i, rfl⟩)))))
    (subset_convexHull ℝ _ (mem_image_of_mem _ (Finset.mem_coe.mpr
      (mem_crossPolytopeIntVertices_iff.mpr (Or.inl ⟨i, rfl⟩)))))
    (div_nonneg (by linarith [ht.2]) zero_le_two) (div_nonneg (by linarith [ht.1]) zero_le_two)
    (by ring)

/-- The Euclidean direct sum `[-1, 1] ⊕ [-1, 1]` equals `crossPolytope 2` in
`EuclideanSpace ℝ (Fin 2)`. -/
theorem euclideanDirectSum_hypercubePolytope_one_eq_crossPolytope_two :
    euclideanDirectSum (hypercubePolytope 1) (hypercubePolytope 1) = crossPolytope 2 := by
  rw [euclideanDirectSum_eq_convexHull]
  refine Subset.antisymm (convexHull_min ?_ (convex_latticePolytope _)) ?_
  · rintro _ (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · rw [show (fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (Fin.append x.ofLp 0)) x =
          WithLp.toLp 2 (Pi.single 0 (x 0)) from by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [fin_one_append_zero, fin_one_append_one]]
      exact single_mem_crossPolytope_two ((mem_hypercubePolytope_iff.mp hx) 0)
    · rw [show (fun y : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (Fin.append 0 y.ofLp)) y =
          WithLp.toLp 2 (Pi.single 1 (y 0)) from by
        apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [fin_one_append_zero, fin_one_append_one]]
      exact single_mem_crossPolytope_two ((mem_hypercubePolytope_iff.mp hy) 0)
  · rw [crossPolytope_def, latticePolytope_def]; refine convexHull_min ?_ (convex_convexHull ℝ _)
    rintro _ ⟨v, hv, rfl⟩
    have hv_mem (c : ℤ) (hc : c = -1 ∨ c = 1) :
        intToEuclidean 1 (fun _ ↦ c) ∈ hypercubePolytope 1 :=
      intToEuclidean_mem_latticePolytope (mem_hypercubeVertices_iff.mpr fun _ ↦ hc)
    have hpt (i : Fin 2) (c : ℤ) (hc : c = -1 ∨ c = 1) : intToEuclidean 2 (Pi.single i c) ∈
        convexHull ℝ ((fun x : EuclideanSpace ℝ (Fin 1) ↦ WithLp.toLp 2 (Fin.append x.ofLp 0)) ''
          hypercubePolytope 1 ∪ (fun y : EuclideanSpace ℝ (Fin 1) ↦
          WithLp.toLp 2 (Fin.append 0 y.ofLp)) '' hypercubePolytope 1) := by
      fin_cases i
      · exact subset_convexHull ℝ _ (Or.inl ⟨intToEuclidean 1 (fun _ ↦ c), hv_mem c hc, by
          apply WithLp.ofLp_injective 2; ext j
          fin_cases j <;> simp [fin_one_append_zero, fin_one_append_one]⟩)
      · exact subset_convexHull ℝ _ (Or.inr ⟨intToEuclidean 1 (fun _ ↦ c), hv_mem c hc, by
          apply WithLp.ofLp_injective 2; ext j
          fin_cases j <;> simp [fin_one_append_zero, fin_one_append_one]⟩)
    rcases mem_crossPolytopeIntVertices_iff.mp (Finset.mem_coe.mp hv) with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact hpt i 1 (Or.inr rfl)
    · exact hpt i (-1) (Or.inl rfl)

/-- **Benchmark witness (`EuclideanSpace ℝ (Fin 2)`)**: `hypercubePolytope 1 ⊕ hypercubePolytope 1`
is a reflexive lattice polytope. -/
theorem isReflexivePolytope_euclideanDirectSum_hypercube_one :
    IsReflexivePolytope (euclideanDirectSum (hypercubePolytope 1) (hypercubePolytope 1)) :=
  isReflexivePolytope_euclideanDirectSum
    (isReflexivePolytope_hypercubePolytope le_rfl) (isReflexivePolytope_hypercubePolytope le_rfl)

/-- **Benchmark witness (`EuclideanSpace ℝ (Fin 2)`)**: `hypercubePolytope 1 ⊕ hypercubePolytope 1`
has `4` facets (edges). -/
theorem faceCount_euclideanDirectSum_hypercube_one :
    faceCount (euclideanDirectSum (hypercubePolytope 1) (hypercubePolytope 1)) 1 = 4 := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin 1 → ℝ)).symm.toContinuousLinearEquiv
  have he : e.toLinearEquiv.toAffineEquiv '' symmUnitInterval = hypercubePolytope 1 := by
    ext y; rw [mem_hypercubePolytope_iff]
    refine ⟨fun ⟨x, hx, hxy⟩ i ↦ ?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · fin_cases i; rw [← hxy]; exact mem_symmUnitInterval_iff.mp hx
    · exact mem_symmUnitInterval_iff.mpr (hy 0)
  have hfc_hyp : faceCount (hypercubePolytope 1) 0 = 2 := by
    rw [← he, faceCount_image_affineEquiv e.toLinearEquiv.toAffineEquiv,
      faceCount_zero_eq_card_extremePoints isPolytope_symmUnitInterval, symmUnitInterval_def,
      extremePoints_fin_one_Icc (by norm_num), Nat.card_coe_set_eq, Set.ncard_pair]
    intro h; have h0 := congrFun h 0; norm_num at h0
  have hpoly : Convex.IsPolytope (hypercubePolytope 1) :=
    isPolytope_of_isLatticePolytope (isReflexivePolytope_hypercubePolytope le_rfl).isLatticePolytope
  have h := faceCount_euclideanDirectSum_facets (m := 1) (n := 1) le_rfl le_rfl
    hpoly hpoly (zero_mem_interior_hypercubePolytope 1) (zero_mem_interior_hypercubePolytope 1)
  simp only [finrank_euclideanSpace_fin] at h; rw [h, hfc_hyp]

/-- Negative witness: `euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1)`
contains `(1, 0)` in its interior and therefore is not reflexive. -/
theorem not_isReflexivePolytope_euclideanDirectSum_asymmetric :
    ¬ IsReflexivePolytope
      (euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1)) := by
  intro hrefl; let z₀ : Fin (1 + 1) → ℤ := ![1, 0]
  have hz₀_int : intToEuclidean (1 + 1) z₀ ∈
      interior (euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1)) := by
    refine mem_interior_iff_mem_nhds.mpr
      (Metric.mem_nhds_iff.mpr ⟨1 / 4, by norm_num, fun w hw ↦ ?_⟩)
    rw [Metric.mem_ball, dist_eq_norm] at hw
    obtain ⟨h0lo, h0hi⟩ := abs_lt.mp <| by
      simpa [z₀] using (PiLp.norm_apply_le (w - intToEuclidean 2 z₀) 0).trans_lt hw
    obtain ⟨h1lo, h1hi⟩ := abs_lt.mp <| by
      simpa [z₀] using (PiLp.norm_apply_le (w - intToEuclidean 2 z₀) 1).trans_lt hw
    let v₁ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Fin.append (fun _ : Fin 1 ↦ (2 : ℝ)) (0 : Fin 1 → ℝ))
    let v₂ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Fin.append (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ (1 : ℝ)))
    let v₃ : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (Fin.append (0 : Fin 1 → ℝ) (fun _ : Fin 1 ↦ (-1 : ℝ)))
    have hv₁ : v₁ ∈ euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1) := by
      rw [euclideanDirectSum_eq_convexHull]; exact subset_convexHull ℝ _ (Or.inl ⟨intToEuclidean 1
        (fun _ ↦ 2), mem_asymmetricIntervalPolytope_iff.mpr (by simp; norm_num), rfl⟩)
    have hv₂ : v₂ ∈ euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1) := by
      rw [euclideanDirectSum_eq_convexHull]; exact subset_convexHull ℝ _ (Or.inr ⟨intToEuclidean 1
        (fun _ ↦ 1), mem_hypercubePolytope_iff.mpr (fun _ ↦ by simp),
        by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [v₂, fin_one_append_zero, fin_one_append_one]⟩)
    have hv₃ : v₃ ∈ euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1) := by
      rw [euclideanDirectSum_eq_convexHull]; exact subset_convexHull ℝ _ (Or.inr ⟨intToEuclidean 1
        (fun _ ↦ -1), mem_hypercubePolytope_iff.mpr (fun _ ↦ by simp),
        by apply WithLp.ofLp_injective 2; ext i; fin_cases i <;>
          simp [v₃, fin_one_append_zero, fin_one_append_one]⟩)
    let c₁ : ℝ := w 0 / 2
    let c₂ : ℝ := (1 - w 0 / 2 + w 1) / 2
    let c₃ : ℝ := (1 - w 0 / 2 - w 1) / 2
    have h23 : 0 < c₂ + c₃ := by dsimp [c₂, c₃]; linarith
    have hconv : Convex ℝ (euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1)) :=
      by rw [euclideanDirectSum_eq_convexHull]; exact convex_convexHull ℝ _
    let mid : EuclideanSpace ℝ (Fin 2) := (c₂ / (c₂ + c₃)) • v₂ + (c₃ / (c₂ + c₃)) • v₃
    have hmid : mid ∈ euclideanDirectSum asymmetricIntervalPolytope (hypercubePolytope 1) :=
      hconv (a := c₂ / (c₂ + c₃)) (b := c₃ / (c₂ + c₃)) hv₂ hv₃
        (div_nonneg (by dsimp [c₂]; linarith) h23.le)
        (div_nonneg (by dsimp [c₃]; linarith) h23.le)
        (by rw [← add_div, div_self h23.ne'])
    have hmem := hconv (a := c₁) (b := c₂ + c₃) hv₁ hmid (by dsimp [c₁]; linarith) h23.le
      (by dsimp [c₁, c₂, c₃]; ring)
    rwa [show c₁ • v₁ + (c₂ + c₃) • mid = w from by
      rw [show c₁ • v₁ + (c₂ + c₃) • mid = c₁ • v₁ + c₂ • v₂ + c₃ • v₃ from by
        dsimp [mid]; rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ h23.ne',
          mul_div_cancel₀ _ h23.ne', add_assoc]]
      apply WithLp.ofLp_injective 2; ext i; fin_cases i
      · dsimp [c₁, c₂, c₃, v₁, v₂, v₃]; simp [fin_one_append_zero]
      · dsimp [c₁, c₂, c₃, v₁, v₂, v₃]; simp [fin_one_append_one]; ring] at hmem
  have h0c := congrFun (hrefl.intToEuclidean_mem_interior_iff.mp hz₀_int) 0
  simp [z₀] at h0c

end BenchmarkWitnesses

end AlgebraicGeometry
