module

public import PaperLib.Geometry.Convex.PolyhedralFan.SimplicialCoordinates

import TauCeti.Analysis.Convex.Intrinsic

/-!
# Reduced Normal Fans, Quotient Normal Fans, and Minkowski Common Refinement

Reduced normal fans of arbitrary nonempty convex polytopes (without assuming nonempty interior),
quotient normal fans in `E ⧸ (vectorSpan ℝ P)ᗮ`, support-function linearity on reduced and
quotient cones, and Minkowski common refinements for compact convex sets and polytopes.

## Main declarations

- **Reduced polytope & interior criterion**:
  `Convex.nonempty_interior_of_vectorSpan_eq_top`, `Convex.reducedPolytope`,
  `Convex.reducedPolytope_def`, `Convex.mem_reducedPolytope_iff`,
  `Convex.image_subtype_reducedPolytope`, `Convex.isPolytope_reducedPolytope`,
  `Convex.nonempty_reducedPolytope`, `Convex.vectorSpan_reducedPolytope_eq_top`,
  `Convex.interior_reducedPolytope_nonempty`.
- **Normal-cone orthogonal splitting & reduced normal fan**:
  `Convex.mem_normalCone_iff_starProjection_mem`,
  `Convex.orthogonal_vectorSpan_subset_normalCone`, `Convex.normalCone_eq_inter_add_orthogonal`,
  `Convex.supportFaceSet_starProjection`, `Convex.mem_normalCone_reducedPolytope_iff`,
  `Convex.IsPolytope.reducedNormalFan`, `Convex.IsPolytope.reducedNormalFan_eq_of_mem`,
  `Convex.IsPolytope.mem_reducedNormalFan_cones`, `Convex.IsPolytope.isComplete_reducedNormalFan`,
  `Convex.IsPolytope.carrier_reducedNormalFan_orthogonalProjectionOnto`,
  `Convex.IsPolytope.carrier_reducedNormalFan_starProjection`,
  `Convex.IsPolytope.carrier_reducedNormalFan_coe`, `Convex.isConeLinearSupport_reducedNormalFan`.
- **Quotient normal fan**:
  `Convex.vectorSpanQuotientEquiv`, `Convex.IsPolytope.quotientNormalFan`,
  `Convex.IsPolytope.isComplete_quotientNormalFan`, `Convex.IsPolytope.mem_quotientNormalFan_cones`,
  `Convex.mem_map_mkQ_normalPointedCone_iff`, `Convex.mem_intrinsicInterior_quotientNormalFan_cone`,
  `Convex.innerSupportFun_add_of_mkQ_mem_quotientNormalFan`.
- **Minkowski common refinement**:
  `Convex.normalCone_add_supportFaceSet`, `Convex.isPolytope_add`,
  `Convex.vectorSpan_add_eq_right_of_le`, `Convex.interior_add_nonempty_of_nonempty`,
  `Convex.IsPolytope.reducedNormalFan_add_cone_subset`,
  `Convex.IsPolytope.reducedNormalFan_add_refines_right`,
  `Convex.IsPolytope.normalFan_add_eq_coarsestCommonRefinement`.
-/

@[expose] public section

open Set
open scoped Pointwise RealInnerProductSpace

namespace Convex

section ReducedBasic

/-- Any nonempty convex set `s` with `vectorSpan ℝ s = ⊤` in a finite-dimensional normed space has
nonempty interior. -/
theorem nonempty_interior_of_vectorSpan_eq_top {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {s : Set V} (hs : Convex ℝ s) (hne : s.Nonempty)
    (htop : vectorSpan ℝ s = ⊤) : (interior s).Nonempty := by
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hs
  have hx' := (TauCeti.mem_intrinsicInterior_iff_eventually).mp hx
  have haff : affineSpan ℝ s = ⊤ :=
    (AffineSubspace.direction_eq_top_iff_of_nonempty
      (hne.mono (subset_affineSpan ℝ s))).mp (by rwa [direction_affineSpan])
  exact ⟨x, mem_interior_iff_mem_nhds.mpr
    (Filter.mem_of_superset hx'.2 fun y hy ↦ hy (haff ▸ AffineSubspace.mem_top ℝ V y))⟩

/-- The translated polytope `(-p₀) +ᵥ P` pulled back into the linear subspace `vectorSpan ℝ P`. -/
def reducedPolytope {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V) (p₀ : V) :
    Set ↥(vectorSpan ℝ P) :=
  (vectorSpan ℝ P).subtype ⁻¹' ((-p₀) +ᵥ P)

/-- Definitional unfolding of `Convex.reducedPolytope`. -/
theorem reducedPolytope_def {V : Type*} [AddCommGroup V] [Module ℝ V] (P : Set V) (p₀ : V) :
    reducedPolytope P p₀ = (vectorSpan ℝ P).subtype ⁻¹' ((-p₀) +ᵥ P) := rfl

/-- Membership in `reducedPolytope P p₀`: `w` belongs to `reducedPolytope P p₀` iff `p₀ + w ∈ P`. -/
@[simp, grind =]
theorem mem_reducedPolytope_iff {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V} {p₀ : V}
    {w : ↥(vectorSpan ℝ P)} :
    w ∈ reducedPolytope P p₀ ↔ p₀ + (w : V) ∈ P := by
  simp [reducedPolytope, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add]

/-- The ambient image of `reducedPolytope P p₀` under `Submodule.subtype` when `p₀ ∈ P` is
`(-p₀) +ᵥ P`. -/
theorem image_subtype_reducedPolytope {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}
    {p₀ : V} (hp₀ : p₀ ∈ P) :
    (vectorSpan ℝ P).subtype '' reducedPolytope P p₀ = (-p₀) +ᵥ P := by
  refine Set.image_preimage_eq_iff.mpr fun z hz ↦ ?_
  obtain ⟨x, hxP, rfl⟩ := hz
  exact ⟨⟨x - p₀, vsub_mem_vectorSpan ℝ hxP hp₀⟩, by simp [vadd_eq_add, sub_eq_neg_add]⟩

/-- For `p₀ ∈ P`, `reducedPolytope P p₀` is a convex polytope in `↥(vectorSpan ℝ P)`. -/
theorem isPolytope_reducedPolytope {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}
    (hP : IsPolytope P) {p₀ : V} (hp₀ : p₀ ∈ P) :
    IsPolytope (reducedPolytope P p₀) := by
  classical
  obtain ⟨S, rfl⟩ := hP
  let W := vectorSpan ℝ (convexHull ℝ (S : Set V))
  let f : S → W := fun s ↦ ⟨s.1 - p₀, vsub_mem_vectorSpan ℝ (subset_convexHull ℝ _ s.2) hp₀⟩
  refine ⟨Finset.univ.image f, ?_⟩
  apply Set.image_injective.mpr W.subtype_injective
  rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, LinearMap.image_convexHull,
    image_subtype_reducedPolytope hp₀]
  have himg : W.subtype '' Set.range f = (-p₀) +ᵥ (S : Set V) := by
    ext z
    simp only [Set.mem_image, Set.mem_range, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨⟨s, hs⟩, rfl⟩, rfl⟩; exact ⟨s, hs, by simp [f]; abel⟩
    · rintro ⟨s, hs, rfl⟩; exact ⟨f ⟨s, hs⟩, ⟨⟨s, hs⟩, rfl⟩, by simp [f]; abel⟩
  rw [himg]
  have h1 : ((-p₀) +ᵥ (S : Set V)) =
      (AffineEquiv.constVAdd ℝ V (-p₀)).toAffineMap '' (S : Set V) := by
    ext y; simp only [mem_vadd_set, Set.mem_image]; rfl
  have h2 : ((-p₀) +ᵥ convexHull ℝ (S : Set V)) =
      (AffineEquiv.constVAdd ℝ V (-p₀)).toAffineMap '' convexHull ℝ (S : Set V) := by
    ext y; simp only [mem_vadd_set, Set.mem_image]; rfl
  rw [h1, h2, ← (AffineEquiv.constVAdd ℝ V (-p₀)).toAffineMap.image_convexHull (S : Set V)]

/-- For `p₀ ∈ P`, `reducedPolytope P p₀` is nonempty (containing `0`). -/
theorem nonempty_reducedPolytope {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}
    {p₀ : V} (hp₀ : p₀ ∈ P) : (reducedPolytope P p₀).Nonempty :=
  ⟨0, by simp [hp₀]⟩

/-- For `p₀ ∈ P`, `reducedPolytope P p₀` spans the whole subspace `↥(vectorSpan ℝ P)`. -/
theorem vectorSpan_reducedPolytope_eq_top {V : Type*} [AddCommGroup V] [Module ℝ V] {P : Set V}
    {p₀ : V} (hp₀ : p₀ ∈ P) : vectorSpan ℝ (reducedPolytope P p₀) = ⊤ := by
  let W := vectorSpan ℝ P
  apply Submodule.map_injective_of_injective W.subtype_injective
  have hmap : (vectorSpan ℝ (reducedPolytope P p₀)).map W.subtype =
      vectorSpan ℝ (W.subtype '' reducedPolytope P p₀) := by
    simpa using AffineMap.map_vectorSpan W.subtype.toAffineMap (s := reducedPolytope P p₀)
  rw [hmap, image_subtype_reducedPolytope hp₀, Submodule.map_top, Submodule.range_subtype]
  have hvadd : (-p₀) +ᵥ P = (AffineEquiv.constVAdd ℝ V (-p₀)).toAffineMap '' P := by
    ext y; simp only [mem_vadd_set, Set.mem_image]; rfl
  rw [hvadd]
  simpa [W] using ((AffineEquiv.constVAdd ℝ V (-p₀)).toAffineMap.map_vectorSpan (s := P)).symm

/-- For a nonempty polytope `P` and `p₀ ∈ P`, `reducedPolytope P p₀` has nonempty interior in
`↥(vectorSpan ℝ P)`. -/
theorem interior_reducedPolytope_nonempty {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {P : Set E} (hP : IsPolytope P) {p₀ : E} (hp₀ : p₀ ∈ P) :
    (interior (reducedPolytope P p₀)).Nonempty :=
  nonempty_interior_of_vectorSpan_eq_top (isPolytope_reducedPolytope hP hp₀).convex
    (nonempty_reducedPolytope hp₀) (vectorSpan_reducedPolytope_eq_top hp₀)

end ReducedBasic

section ReducedInnerBasic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The orthogonal complement `(vectorSpan ℝ P)ᗮ` is contained in `normalCone P F` for `F ⊆ P`. -/
theorem orthogonal_vectorSpan_subset_normalCone {P F : Set E} (hFP : F ⊆ P) :
    ((vectorSpan ℝ P)ᗮ : Set E) ⊆ normalCone P F := by
  intro z hz
  rw [mem_normalCone_iff_forall hFP]
  intro x hx y hy
  have h0 : ⟪y - x, z⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp hz _ (vsub_mem_vectorSpan ℝ hy (hFP hx))
  rw [inner_sub_left] at h0
  linarith

/-- For `F ⊆ P` and `p₀ ∈ P`, a vector `w ∈ vectorSpan ℝ P` lies in the normal cone of
`reducedPolytope P p₀` at the pulled-back face iff `(w : E) ∈ normalCone P F`. -/
theorem mem_normalCone_reducedPolytope_iff {P F : Set E} (hFP : F ⊆ P) {p₀ : E} (hp₀ : p₀ ∈ P)
    (w : ↥(vectorSpan ℝ P)) :
    w ∈ normalCone (reducedPolytope P p₀) ((vectorSpan ℝ P).subtype ⁻¹' ((-p₀) +ᵥ F)) ↔
      (w : E) ∈ normalCone P F := by
  let W := vectorSpan ℝ P
  have hsub : W.subtype ⁻¹' ((-p₀) +ᵥ F) ⊆ reducedPolytope P p₀ := fun _ hx ↦ by
    simpa [reducedPolytope, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using
      hFP (by simpa [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hx)
  rw [mem_normalCone_iff_forall hsub, mem_normalCone_iff_forall hFP]
  constructor
  · intro h x hxF y hyP
    let xW : W := ⟨x - p₀, vsub_mem_vectorSpan ℝ (hFP hxF) hp₀⟩
    let yW : W := ⟨y - p₀, vsub_mem_vectorSpan ℝ hyP hp₀⟩
    have hxW : xW ∈ W.subtype ⁻¹' ((-p₀) +ᵥ F) := by
      simpa [xW, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add] using hxF
    have hyW : yW ∈ reducedPolytope P p₀ := by
      rw [mem_reducedPolytope_iff]; simpa [yW] using hyP
    have hle := h xW hxW yW hyW
    simp only [Submodule.coe_inner, xW, yW, inner_sub_left] at hle
    linarith
  · intro h xW hxW yW hyW
    simp only [Set.mem_preimage, Submodule.coe_subtype, mem_vadd_set_iff_neg_vadd_mem,
      vadd_eq_add, neg_neg] at hxW
    rw [mem_reducedPolytope_iff] at hyW
    have hle := h (p₀ + (xW : E)) hxW (p₀ + (yW : E)) hyW
    simp only [Submodule.coe_inner] at hle ⊢
    rw [inner_add_left, inner_add_left] at hle
    linarith

/-- Preimage of a cone of `hP.quotientNormalFan hPne` under `(vectorSpan ℝ P)ᗮ.mkQ` coincides with
the ambient normal cone `normalCone P F`. -/
theorem mem_map_mkQ_normalPointedCone_iff {P F : Set E} (hFP : F ⊆ P) (u : E) :
    (vectorSpan ℝ P)ᗮ.mkQ u ∈
        PointedCone.map (vectorSpan ℝ P)ᗮ.mkQ (normalPointedCone P F hFP) ↔
      u ∈ normalCone P F := by
  constructor
  · rintro ⟨v, hv, huv⟩
    have hdiff : v - u ∈ (vectorSpan ℝ P)ᗮ := (Submodule.Quotient.eq _).mp huv
    have hneg : u - v ∈ (vectorSpan ℝ P)ᗮ := by
      simpa [sub_eq_add_neg, neg_sub] using (vectorSpan ℝ P)ᗮ.neg_mem hdiff
    have : u = v + (u - v) := by abel
    rw [this]
    exact add_mem_normalCone hv (orthogonal_vectorSpan_subset_normalCone hFP hneg)
  · intro hu; exact ⟨u, hu, rfl⟩

/-- **Minkowski common refinement** of normal cones for nonempty compact sets:
`normalCone (K + L) (supportFaceSet K u + supportFaceSet L u)` equals
`normalCone K (supportFaceSet K u) ∩ normalCone L (supportFaceSet L u)`. -/
theorem normalCone_add_supportFaceSet {K L : Set E} (hK : IsCompact K) (hKne : K.Nonempty)
    (hL : IsCompact L) (hLne : L.Nonempty) (u : E) :
    normalCone (K + L) (supportFaceSet K u + supportFaceSet L u) =
      normalCone K (supportFaceSet K u) ∩ normalCone L (supportFaceSet L u) := by
  have hFKne : (supportFaceSet K u).Nonempty := supportFaceSet_nonempty hK hKne u
  have hFLne : (supportFaceSet L u).Nonempty := supportFaceSet_nonempty hL hLne u
  have hsubK := supportFaceSet_subset K u
  have hsubL := supportFaceSet_subset L u
  have hsubKL : supportFaceSet K u + supportFaceSet L u ⊆ K + L := Set.add_subset_add hsubK hsubL
  ext v
  rw [Set.mem_inter_iff, mem_normalCone_iff_forall hsubKL, mem_normalCone_iff_forall hsubK,
    mem_normalCone_iff_forall hsubL]
  constructor
  · intro hv
    obtain ⟨x₀, hx₀⟩ := hFKne; obtain ⟨y₀, hy₀⟩ := hFLne
    refine ⟨fun x hx x' hx' ↦ ?_, fun y hy y' hy' ↦ ?_⟩
    · have hle := hv (x + y₀) (Set.add_mem_add hx hy₀)
        (x' + y₀) (Set.add_mem_add hx' (hsubL hy₀))
      rw [inner_add_left, inner_add_left] at hle; linarith
    · have hle := hv (x₀ + y) (Set.add_mem_add hx₀ hy)
        (x₀ + y') (Set.add_mem_add (hsubK hx₀) hy')
      rw [inner_add_left, inner_add_left] at hle; linarith
  · rintro ⟨hvK, hvL⟩ _ ⟨x, hx, y, hy, rfl⟩ _ ⟨x', hx', y', hy', rfl⟩
    rw [inner_add_left, inner_add_left]
    exact add_le_add (hvK x hx x' hx') (hvL y hy y' hy')

end ReducedInnerBasic

section ReducedNormalFan

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Orthogonal projection onto `vectorSpan ℝ P` preserves membership in `normalCone P F` for any
`F ⊆ P`. -/
theorem mem_normalCone_iff_starProjection_mem {P F : Set E} (hFP : F ⊆ P) (u : E) :
    u ∈ normalCone P F ↔ (vectorSpan ℝ P).starProjection u ∈ normalCone P F := by
  have horth (x y : E) (hx : x ∈ P) (hy : y ∈ P) :
      ⟪y - x, u - (vectorSpan ℝ P).starProjection u⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal u)
      _ (vsub_mem_vectorSpan ℝ hy hx)
  have hdiff (x y : E) (hx : x ∈ P) (hy : y ∈ P) :
      ⟪y, u⟫ - ⟪x, u⟫ = ⟪y, (vectorSpan ℝ P).starProjection u⟫ -
        ⟪x, (vectorSpan ℝ P).starProjection u⟫ := by
    have h0 := horth x y hx hy
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at h0
    linarith
  simp only [mem_normalCone_iff_forall hFP]
  refine forall₂_congr fun x hx ↦ forall₂_congr fun y hy ↦ ?_
  have hd := hdiff x y (hFP hx) hy
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Orthogonal decomposition of a normal cone of `P`:
`normalCone P F = (normalCone P F ∩ vectorSpan ℝ P) + (vectorSpan ℝ P)ᗮ`. -/
theorem normalCone_eq_inter_add_orthogonal {P F : Set E} (hFP : F ⊆ P) :
    normalCone P F = (normalCone P F ∩ (vectorSpan ℝ P : Set E)) + ((vectorSpan ℝ P)ᗮ : Set E) := by
  ext u
  constructor
  · intro hu
    refine ⟨(vectorSpan ℝ P).starProjection u,
      ⟨(mem_normalCone_iff_starProjection_mem hFP u).mp hu,
        Submodule.starProjection_apply_mem _ u⟩,
      u - (vectorSpan ℝ P).starProjection u,
      Submodule.sub_starProjection_mem_orthogonal u, add_sub_cancel _ u⟩
  · rintro ⟨w, ⟨hw, _⟩, z, hz, rfl⟩
    exact add_mem_normalCone hw (orthogonal_vectorSpan_subset_normalCone hFP hz)

/-- Projecting the direction `u` onto `vectorSpan ℝ P` preserves the supporting face
`supportFaceSet P u`. -/
theorem supportFaceSet_starProjection (P : Set E) (u : E) :
    supportFaceSet P ((vectorSpan ℝ P).starProjection u) = supportFaceSet P u := by
  ext x
  simp only [mem_supportFaceSet_iff]
  refine and_congr_right fun hxP ↦ forall₂_congr fun y hyP ↦ ?_
  have h0 : ⟪y - x, u - (vectorSpan ℝ P).starProjection u⟫ = 0 :=
    (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal u)
      _ (vsub_mem_vectorSpan ℝ hyP hxP)
  rw [inner_sub_left, inner_sub_right, inner_sub_right] at h0
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma supportFaceSet_reducedPolytope {P : Set E} {p₀ : E} (hp₀ : p₀ ∈ P) (u : E) :
    supportFaceSet (reducedPolytope P p₀) ((vectorSpan ℝ P).orthogonalProjectionOnto u) =
      (vectorSpan ℝ P).subtype ⁻¹' ((-p₀) +ᵥ supportFaceSet P u) := by
  let W := vectorSpan ℝ P
  let uW := W.orthogonalProjectionOnto u
  ext w
  simp only [mem_supportFaceSet_iff, mem_reducedPolytope_iff, Set.mem_preimage,
    Submodule.coe_subtype, mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_neg]
  refine and_congr_right fun _ ↦ ?_
  have hinner (z : W) : ⟪z, uW⟫ = ⟪(z : E), u⟫ := by
    rw [Submodule.coe_inner, Submodule.coe_orthogonalProjectionOnto_apply]
    have h0 : ⟪(z : E), u - W.starProjection u⟫ = 0 :=
      (Submodule.mem_orthogonal W _).mp (Submodule.sub_starProjection_mem_orthogonal u) z z.2
    rw [inner_sub_right] at h0; linarith
  constructor
  · intro h y hyP
    let yW : W := ⟨y - p₀, vsub_mem_vectorSpan ℝ hyP hp₀⟩
    have hyW : p₀ + (yW : E) ∈ P := by simpa [yW] using hyP
    have hle := h yW hyW
    rw [hinner yW, hinner w] at hle
    simp only [yW, inner_sub_left] at hle
    rw [inner_add_left]; linarith
  · intro h yW hyW
    rw [hinner yW, hinner w]
    have hle := h (p₀ + (yW : E)) hyW
    rw [inner_add_left, inner_add_left] at hle
    linarith

private lemma normalFan_reducedPolytope_cones_eq {P : Set E} (hP : IsPolytope P) {p₀ : E}
    (hp₀ : p₀ ∈ P) :
    ((isPolytope_reducedPolytope hP hp₀).normalFan
        (interior_reducedPolytope_nonempty hP hp₀)).cones =
      {σ | ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧
        σ = (normalPointedCone P F hF.subset).comap (vectorSpan ℝ P).subtype} := by
  let W := vectorSpan ℝ P
  let P_W := reducedPolytope P p₀
  let hP_W := isPolytope_reducedPolytope hP hp₀
  ext σ; rw [IsPolytope.mem_normalFan_cones]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨F_W, hF_W, hF_Wne, rfl⟩
    obtain ⟨v, hv⟩ := (isFace_iff_exists_supportFaceSet hF_Wne).mp hF_W
    have hv_eq : v = W.orthogonalProjectionOnto (v : E) := by
      apply Subtype.ext; rw [Submodule.coe_orthogonalProjectionOnto_apply]
      exact (Submodule.starProjection_eq_self_iff.mpr v.2).symm
    let F := supportFaceSet P (v : E)
    have hF : IsFace P F := isFace_supportFaceSet P (v : E)
    have hFne : F.Nonempty := supportFaceSet_nonempty hP.isCompact ⟨p₀, hp₀⟩ (v : E)
    have hFW_eq : F_W = W.subtype ⁻¹' ((-p₀) +ᵥ F) := by
      rw [hv, hv_eq, supportFaceSet_reducedPolytope hp₀ (v : E)]
    refine ⟨F, hF, hFne, ?_⟩
    ext w
    rw [mem_normalPointedCone_iff, PointedCone.mem_comap, mem_normalPointedCone_iff]
    change w ∈ normalCone P_W F_W ↔ (w : E) ∈ normalCone P F
    rw [hFW_eq]
    exact mem_normalCone_reducedPolytope_iff hF.subset hp₀ w
  · rintro ⟨F, hF, hFne, rfl⟩
    obtain ⟨u, rfl⟩ := (isFace_iff_exists_supportFaceSet hFne).mp hF
    let F_W := supportFaceSet P_W (W.orthogonalProjectionOnto u)
    have hFW : IsFace P_W F_W := isFace_supportFaceSet P_W _
    have hFWne : F_W.Nonempty :=
      supportFaceSet_nonempty hP_W.isCompact (nonempty_reducedPolytope hp₀) _
    refine ⟨F_W, hFW, hFWne, ?_⟩
    ext w
    rw [PointedCone.mem_comap, mem_normalPointedCone_iff, mem_normalPointedCone_iff]
    dsimp only [F_W]
    rw [supportFaceSet_reducedPolytope hp₀ u]
    exact (mem_normalCone_reducedPolytope_iff (supportFaceSet_subset P u) hp₀ w).symm

/-- The **reduced normal fan** of any nonempty convex polytope `P`, constructed in the inner
product subspace `↥(vectorSpan ℝ P)` by translating `P` by a basepoint `p₀ ∈ P` and applying
`IsPolytope.normalFan`. Independent of the choice of basepoint. -/
noncomputable def IsPolytope.reducedNormalFan {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty) :
    PolyhedralFan ↥(vectorSpan ℝ P) :=
  (isPolytope_reducedPolytope hP hPne.some_mem).normalFan
    (interior_reducedPolytope_nonempty hP hPne.some_mem)

/-- Independence of `IsPolytope.reducedNormalFan` from the chosen basepoint `p₀ ∈ P`. -/
theorem IsPolytope.reducedNormalFan_eq_of_mem {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) {p₀ : E} (hp₀ : p₀ ∈ P) :
    hP.reducedNormalFan hPne =
      (isPolytope_reducedPolytope hP hp₀).normalFan
        (interior_reducedPolytope_nonempty hP hp₀) := by
  apply PolyhedralFan.ext
  rw [reducedNormalFan, normalFan_reducedPolytope_cones_eq hP hPne.some_mem,
    normalFan_reducedPolytope_cones_eq hP hp₀]

/-- Characterization of the cones of `hP.reducedNormalFan hPne` as preimages of normal cones of
nonempty faces of `P` along `(vectorSpan ℝ P).subtype`. -/
@[simp, grind =]
theorem IsPolytope.mem_reducedNormalFan_cones {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty)
    {σ : PointedCone ℝ ↥(vectorSpan ℝ P)} :
    σ ∈ (hP.reducedNormalFan hPne).cones ↔
      ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧
        σ = (normalPointedCone P F hF.subset).comap (vectorSpan ℝ P).subtype := by
  rw [reducedNormalFan, normalFan_reducedPolytope_cones_eq hP hPne.some_mem]; rfl

/-- The reduced normal fan of any nonempty polytope is complete in `↥(vectorSpan ℝ P)`. -/
theorem IsPolytope.isComplete_reducedNormalFan {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) : (hP.reducedNormalFan hPne).IsComplete :=
  IsPolytope.isComplete_normalFan _ _

/-- Carrier cone of `(vectorSpan ℝ P).orthogonalProjectionOnto u` in `hP.reducedNormalFan hPne`. -/
@[simp, grind =]
theorem IsPolytope.carrier_reducedNormalFan_orthogonalProjectionOnto {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) (u : E) :
    (hP.reducedNormalFan hPne).carrier ((vectorSpan ℝ P).orthogonalProjectionOnto u) =
      (normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u)).comap
        (vectorSpan ℝ P).subtype := by
  rw [reducedNormalFan, IsPolytope.carrier_normalFan]
  ext w
  rw [mem_normalPointedCone_iff, PointedCone.mem_comap, mem_normalPointedCone_iff]
  change w ∈ normalCone (reducedPolytope P hPne.some)
      (supportFaceSet (reducedPolytope P hPne.some) ((vectorSpan ℝ P).orthogonalProjectionOnto u)) ↔
    (w : E) ∈ normalCone P (supportFaceSet P u)
  rw [supportFaceSet_reducedPolytope hPne.some_mem u]
  exact mem_normalCone_reducedPolytope_iff (supportFaceSet_subset P u) hPne.some_mem w

/-- Carrier cone of `⟨(vectorSpan ℝ P).starProjection u, _⟩` in `hP.reducedNormalFan hPne`. -/
theorem IsPolytope.carrier_reducedNormalFan_starProjection {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) (u : E) :
    (hP.reducedNormalFan hPne).carrier
        ⟨(vectorSpan ℝ P).starProjection u, Submodule.starProjection_apply_mem _ u⟩ =
      (normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u)).comap
        (vectorSpan ℝ P).subtype := by
  have heq : (⟨(vectorSpan ℝ P).starProjection u, Submodule.starProjection_apply_mem _ u⟩ :
      ↥(vectorSpan ℝ P)) = (vectorSpan ℝ P).orthogonalProjectionOnto u :=
    Subtype.ext (Submodule.coe_orthogonalProjectionOnto_apply _ u).symm
  rw [heq]
  exact hP.carrier_reducedNormalFan_orthogonalProjectionOnto hPne u

/-- Carrier cone of `w : ↥(vectorSpan ℝ P)` in `hP.reducedNormalFan hPne`. -/
theorem IsPolytope.carrier_reducedNormalFan_coe {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty)
    (w : ↥(vectorSpan ℝ P)) :
    (hP.reducedNormalFan hPne).carrier w =
      (normalPointedCone P (supportFaceSet P (w : E))
        (supportFaceSet_subset P (w : E))).comap (vectorSpan ℝ P).subtype := by
  have hw : w = (vectorSpan ℝ P).orthogonalProjectionOnto (w : E) := by
    apply Subtype.ext; rw [Submodule.coe_orthogonalProjectionOnto_apply]
    exact (Submodule.starProjection_eq_self_iff.mpr w.2).symm
  conv_lhs => rw [hw]
  exact hP.carrier_reducedNormalFan_orthogonalProjectionOnto hPne (w : E)

/-- For any polytope body `K` and `p₀ ∈ K`, the translated body `(-p₀) +ᵥ K` in
`↥(vectorSpan ℝ (K : Set E))` has cone-linear support function on `hK.reducedNormalFan`. -/
theorem isConeLinearSupport_reducedNormalFan (K : ConvexBody E)
    (hK : IsPolytope (K : Set E)) {p₀ : E} (hp₀ : p₀ ∈ (K : Set E)) :
    let K_W : ConvexBody ↥(vectorSpan ℝ (K : Set E)) :=
      ⟨reducedPolytope (K : Set E) p₀,
        (isPolytope_reducedPolytope hK hp₀).convex,
        (isPolytope_reducedPolytope hK hp₀).isCompact,
        nonempty_reducedPolytope hp₀⟩
    (hK.reducedNormalFan K.nonempty).IsConeLinearSupport K_W := by
  intro K_W
  rw [hK.reducedNormalFan_eq_of_mem K.nonempty hp₀]
  exact PolyhedralFan.isConeLinearSupport_normalFan K_W _ _

/-- Canonical linear equivalence `↥(vectorSpan ℝ P) ≃ₗ[ℝ] E ⧸ (vectorSpan ℝ P)ᗮ`, built from
`Submodule.isCompl_orthogonal` and `Submodule.quotientEquivOfIsCompl` via `(Wᗮ)ᗮ = W`. -/
noncomputable def vectorSpanQuotientEquiv (P : Set E) :
    ↥(vectorSpan ℝ P) ≃ₗ[ℝ] (E ⧸ (vectorSpan ℝ P)ᗮ) :=
  let W : Submodule ℝ E := vectorSpan ℝ P
  let W_orth : Submodule ℝ E := Wᗮ
  let hcompl : IsCompl W_orth W := W.orthogonal_orthogonal ▸ W_orth.isCompl_orthogonal
  (W_orth.quotientEquivOfIsCompl W hcompl).symm

@[simp]
theorem vectorSpanQuotientEquiv_apply (P : Set E) (w : ↥(vectorSpan ℝ P)) :
    vectorSpanQuotientEquiv P w = (vectorSpan ℝ P)ᗮ.mkQ (w : E) := rfl

@[simp]
theorem vectorSpanQuotientEquiv_symm_mk (P : Set E) (u : E) :
    (vectorSpanQuotientEquiv P).symm (Submodule.Quotient.mk (p := (vectorSpan ℝ P)ᗮ) u) =
      (vectorSpan ℝ P).orthogonalProjectionOnto u := by
  let W : Submodule ℝ E := vectorSpan ℝ P
  let W_orth : Submodule ℝ E := Wᗮ
  let hcompl : IsCompl W_orth W := W.orthogonal_orthogonal ▸ W_orth.isCompl_orthogonal
  change W_orth.quotientEquivOfIsCompl W hcompl (Submodule.Quotient.mk u) = _
  rw [Submodule.quotientEquivOfIsCompl_apply_mk,
    ← Submodule.orthogonalProjectionOnto_apply_eq_projectionOnto]

/-- The **quotient normal fan** of a nonempty convex polytope `P`, living in
`E ⧸ (vectorSpan ℝ P)ᗮ` via `PolyhedralFan.mapEquiv (vectorSpanQuotientEquiv P)`. -/
noncomputable def IsPolytope.quotientNormalFan {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) : PolyhedralFan (E ⧸ (vectorSpan ℝ P)ᗮ) :=
  (hP.reducedNormalFan hPne).mapEquiv (vectorSpanQuotientEquiv P)

/-- The quotient normal fan of any nonempty polytope is complete. -/
theorem IsPolytope.isComplete_quotientNormalFan {P : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) : (hP.quotientNormalFan hPne).IsComplete :=
  ((hP.reducedNormalFan hPne).isComplete_mapEquiv_iff _).mpr
    (hP.isComplete_reducedNormalFan hPne)

private lemma map_vectorSpanQuotientEquiv_comap {P F : Set E} (hFP : F ⊆ P) :
    PointedCone.map (vectorSpanQuotientEquiv P : _ →ₗ[ℝ] _)
        ((normalPointedCone P F hFP).comap (vectorSpan ℝ P).subtype) =
      PointedCone.map (vectorSpan ℝ P)ᗮ.mkQ (normalPointedCone P F hFP) := by
  let W := vectorSpan ℝ P
  ext q
  obtain ⟨u, rfl⟩ := Wᗮ.mkQ_surjective q
  simp only [PointedCone.mem_map, LinearEquiv.coe_coe, PointedCone.mem_comap,
    mem_normalPointedCone_iff]
  constructor
  · rintro ⟨w, hw, hwq⟩
    have hwu : (vectorSpanQuotientEquiv P).symm (Wᗮ.mkQ u) = w := by
      rw [← hwq]; exact (vectorSpanQuotientEquiv P).symm_apply_apply w
    rw [Submodule.mkQ_apply, vectorSpanQuotientEquiv_symm_mk] at hwu
    refine ⟨u, ?_, rfl⟩
    rw [mem_normalCone_iff_starProjection_mem hFP]
    simpa [← hwu, Submodule.coe_orthogonalProjectionOnto_apply] using hw
  · rintro ⟨v, hv, hvu⟩
    let w := W.orthogonalProjectionOnto v
    refine ⟨w, ?_, ?_⟩
    · simpa [w, Submodule.coe_orthogonalProjectionOnto_apply] using
        (mem_normalCone_iff_starProjection_mem hFP v).mp hv
    · rw [vectorSpanQuotientEquiv_apply, ← hvu, Submodule.coe_orthogonalProjectionOnto_apply]
      apply (Submodule.Quotient.eq Wᗮ).mpr
      have horth : v - W.starProjection v ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal v
      simpa [sub_eq_add_neg, neg_sub] using Wᗮ.neg_mem horth

/-- Characterization of the cones of `hP.quotientNormalFan hPne`: they are precisely the
quotient images `(vectorSpan ℝ P)ᗮ.mkQ '' normalCone P F` over nonempty faces `F` of `P`. -/
@[simp, grind =]
theorem IsPolytope.mem_quotientNormalFan_cones {P : Set E} (hP : IsPolytope P) (hPne : P.Nonempty)
    {τ : PointedCone ℝ (E ⧸ (vectorSpan ℝ P)ᗮ)} :
    τ ∈ (hP.quotientNormalFan hPne).cones ↔
      ∃ (F : Set E) (hF : IsFace P F), F.Nonempty ∧
        τ = PointedCone.map (vectorSpan ℝ P)ᗮ.mkQ (normalPointedCone P F hF.subset) := by
  rw [quotientNormalFan, PolyhedralFan.mem_mapEquiv_cones]
  constructor
  · rintro ⟨σ, hσ, rfl⟩
    rw [hP.mem_reducedNormalFan_cones hPne] at hσ
    obtain ⟨F, hF, hFne, rfl⟩ := hσ
    exact ⟨F, hF, hFne, map_vectorSpanQuotientEquiv_comap hF.subset⟩
  · rintro ⟨F, hF, hFne, rfl⟩
    exact ⟨(normalPointedCone P F hF.subset).comap (vectorSpan ℝ P).subtype,
      (hP.mem_reducedNormalFan_cones hPne).mpr ⟨F, hF, hFne, rfl⟩,
      map_vectorSpanQuotientEquiv_comap hF.subset⟩

private lemma carrier_mapEquiv {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (Δ : PolyhedralFan V) (e : V ≃ₗ[ℝ] W) (x : V) :
    (Δ.mapEquiv e).carrier (e x) = PointedCone.map (e : V →ₗ[ℝ] W) (Δ.carrier x) := by
  by_cases hx : x ∈ Δ.support
  · let he_cont : V ≃L[ℝ] W :=
      { toLinearEquiv := e
        continuous_toFun := e.toLinearMap.continuous_of_finiteDimensional
        continuous_invFun := e.symm.toLinearMap.continuous_of_finiteDimensional }
    have hint : e x ∈ intrinsicInterior ℝ
        ((PointedCone.map (e : V →ₗ[ℝ] W) (Δ.carrier x) : PointedCone ℝ W) : Set W) := by
      have himg : (PointedCone.map (e : V →ₗ[ℝ] W) (Δ.carrier x) : Set W) =
          he_cont.toContinuousAffineEquiv '' (Δ.carrier x : Set V) := by
        ext y; simp [he_cont]
      rw [himg, ContinuousAffineEquiv.intrinsicInterior_image]
      exact ⟨x, Δ.mem_intrinsicInterior_carrier hx, rfl⟩
    exact ((Δ.mapEquiv e).eq_carrier_of_mem_intrinsicInterior
      ((Δ.mem_mapEquiv_cones e).mpr ⟨Δ.carrier x, Δ.carrier_mem_cones_of_mem_support hx, rfl⟩)
      hint).symm
  · have hex : e x ∉ (Δ.mapEquiv e).support := by
      rw [Δ.support_mapEquiv]; rintro ⟨y, hy, hyx⟩; exact hx (e.injective hyx ▸ hy)
    rw [(Δ.mapEquiv e).carrier_of_notMem_support hex, Δ.carrier_of_notMem_support hx]
    ext y; simp [PointedCone.mem_map, eq_comm]

/-- Relative-interior characterization of `hP.quotientNormalFan hPne`:
`(vectorSpan ℝ P)ᗮ.mkQ u` lies in the relative interior of the quotient cone of `F` iff
`u ∈ intrinsicInterior ℝ (normalCone P F)`. -/
theorem mem_intrinsicInterior_quotientNormalFan_cone {P F : Set E} (hP : IsPolytope P)
    (hPne : P.Nonempty) (hF : IsFace P F) (hFne : F.Nonempty) (u : E) :
    (vectorSpan ℝ P)ᗮ.mkQ u ∈ intrinsicInterior ℝ
        (PointedCone.map (vectorSpan ℝ P)ᗮ.mkQ (normalPointedCone P F hF.subset) :
          Set (E ⧸ (vectorSpan ℝ P)ᗮ)) ↔
      u ∈ intrinsicInterior ℝ (normalCone P F) := by
  let W := vectorSpan ℝ P
  let _ : IsClosed (Wᗮ : Set E) := W.isClosed_orthogonal
  let he : ↥W ≃L[ℝ] (E ⧸ Wᗮ) :=
    { toLinearEquiv := vectorSpanQuotientEquiv P
      continuous_toFun := (vectorSpanQuotientEquiv P).toLinearMap.continuous_of_finiteDimensional
      continuous_invFun :=
        (vectorSpanQuotientEquiv P).symm.toLinearMap.continuous_of_finiteDimensional }
  have himg : (PointedCone.map Wᗮ.mkQ (normalPointedCone P F hF.subset) : Set (E ⧸ Wᗮ)) =
      he.toContinuousAffineEquiv ''
        ((normalPointedCone P F hF.subset).comap W.subtype : Set ↥W) := by
    rw [← map_vectorSpanQuotientEquiv_comap hF.subset]
    ext q
    simp only [SetLike.mem_coe, PointedCone.mem_map, LinearEquiv.coe_coe, PointedCone.mem_comap,
      mem_normalPointedCone_iff, Set.mem_image]
    constructor
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, rfl⟩
  rw [himg, ContinuousAffineEquiv.intrinsicInterior_image]
  have he_u : Wᗮ.mkQ u = he.toContinuousAffineEquiv (W.orthogonalProjectionOnto u) := by
    change Wᗮ.mkQ u = vectorSpanQuotientEquiv P (W.orthogonalProjectionOnto u)
    rw [vectorSpanQuotientEquiv_apply, Submodule.coe_orthogonalProjectionOnto_apply]
    exact (Submodule.Quotient.eq Wᗮ).mpr (Submodule.sub_starProjection_mem_orthogonal u)
  rw [he_u, he.toContinuousAffineEquiv.injective.mem_set_image]
  have hcar_iff (w : ↥W) :
      w ∈ intrinsicInterior ℝ ((normalPointedCone P F hF.subset).comap W.subtype : Set ↥W) ↔
        (hP.reducedNormalFan hPne).carrier w =
          (normalPointedCone P F hF.subset).comap W.subtype := by
    refine ⟨fun hw ↦ ((hP.reducedNormalFan hPne).eq_carrier_of_mem_intrinsicInterior
      ((hP.mem_reducedNormalFan_cones hPne).mpr ⟨F, hF, hFne, rfl⟩) hw).symm, fun hw ↦ ?_⟩
    rw [← hw]
    exact (hP.reducedNormalFan hPne).mem_intrinsicInterior_carrier
      ((hP.isComplete_reducedNormalFan hPne) ▸ Set.mem_univ w)
  rw [hcar_iff, hP.carrier_reducedNormalFan_orthogonalProjectionOnto hPne u,
    hP.mem_intrinsicInterior_normalCone_iff hF hFne]
  constructor
  · intro hEq
    have huF : u ∈ normalCone P F := by
      have hmem : W.orthogonalProjectionOnto u ∈
          (normalPointedCone P (supportFaceSet P u) (supportFaceSet_subset P u)).comap
            W.subtype := by
        rw [PointedCone.mem_comap, mem_normalPointedCone_iff]
        change (W.orthogonalProjectionOnto u : E) ∈ normalCone P (supportFaceSet P u)
        rw [Submodule.coe_orthogonalProjectionOnto_apply,
          ← mem_normalCone_iff_starProjection_mem (supportFaceSet_subset P u)]
        exact mem_normalCone_iff.mpr Subset.rfl
      rw [hEq, PointedCone.mem_comap, mem_normalPointedCone_iff] at hmem
      change (W.orthogonalProjectionOnto u : E) ∈ normalCone P F at hmem
      rwa [Submodule.coe_orthogonalProjectionOnto_apply,
        ← mem_normalCone_iff_starProjection_mem hF.subset] at hmem
    obtain ⟨v, hv_int⟩ := Set.Nonempty.intrinsicInterior
      (normalPointedCone P F hF.subset).convex ⟨0, zero_mem_normalCone hF.subset⟩
    have hv_supp : F = supportFaceSet P v :=
      (hP.mem_intrinsicInterior_normalCone_iff hF hFne).mp hv_int
    have hvu : v ∈ normalCone P (supportFaceSet P u) := by
      have hmem : W.orthogonalProjectionOnto v ∈
          (normalPointedCone P F hF.subset).comap W.subtype := by
        rw [PointedCone.mem_comap, mem_normalPointedCone_iff]
        change (W.orthogonalProjectionOnto v : E) ∈ normalCone P F
        rw [Submodule.coe_orthogonalProjectionOnto_apply,
          ← mem_normalCone_iff_starProjection_mem hF.subset]
        exact intrinsicInterior_subset hv_int
      rw [← hEq, PointedCone.mem_comap, mem_normalPointedCone_iff] at hmem
      change (W.orthogonalProjectionOnto v : E) ∈ normalCone P (supportFaceSet P u) at hmem
      rwa [Submodule.coe_orthogonalProjectionOnto_apply,
        ← mem_normalCone_iff_starProjection_mem (supportFaceSet_subset P u)] at hmem
    exact Subset.antisymm (fun x hx ↦ huF hx) (fun x hx ↦ hv_supp ▸ hvu hx)
  · rintro rfl; rfl

/-- Support-function linearity on `quotientNormalFan`: for any polytope body `K` and any cone
`τ ∈ (hK.quotientNormalFan K.nonempty).cones`, `K.innerSupportFun` is additive on
`(vectorSpan ℝ (K : Set E))ᗮ.mkQ ⁻¹' τ`. -/
theorem innerSupportFun_add_of_mkQ_mem_quotientNormalFan (K : ConvexBody E)
    (hK : IsPolytope (K : Set E)) {τ : PointedCone ℝ (E ⧸ (vectorSpan ℝ (K : Set E))ᗮ)}
    (hτ : τ ∈ (hK.quotientNormalFan K.nonempty).cones) {u v : E}
    (hu : (vectorSpan ℝ (K : Set E))ᗮ.mkQ u ∈ τ)
    (hv : (vectorSpan ℝ (K : Set E))ᗮ.mkQ v ∈ τ) :
    K.innerSupportFun (u + v) = K.innerSupportFun u + K.innerSupportFun v := by
  obtain ⟨F, hF, hFne, rfl⟩ := (hK.mem_quotientNormalFan_cones K.nonempty).mp hτ
  rw [mem_map_mkQ_normalPointedCone_iff hF.subset] at hu hv
  exact K.innerSupportFun_add_of_mem_normalCone hFne hu hv

/-- The Minkowski sum of two convex polytopes is a convex polytope. -/
theorem isPolytope_add {V : Type*} [AddCommGroup V] [Module ℝ V] {A B : Set V}
    (hA : IsPolytope A) (hB : IsPolytope B) : IsPolytope (A + B) := by
  classical
  obtain ⟨S₁, rfl⟩ := hA; obtain ⟨S₂, rfl⟩ := hB
  refine ⟨S₁ + S₂, ?_⟩
  rw [Finset.coe_add, convexHull_add]

/-- When `A, B` are nonempty and `vectorSpan ℝ A ≤ vectorSpan ℝ B`, we have
`vectorSpan ℝ (A + B) = vectorSpan ℝ B`. -/
theorem vectorSpan_add_eq_right_of_le {V : Type*} [AddCommGroup V] [Module ℝ V] {A B : Set V}
    (hAne : A.Nonempty) (_hBne : B.Nonempty) (hAB : vectorSpan ℝ A ≤ vectorSpan ℝ B) :
    vectorSpan ℝ (A + B) = vectorSpan ℝ B := by
  refine le_antisymm ?_ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨a₁, ha₁, b₁, hb₁, rfl⟩, _, ⟨a₂, ha₂, b₂, hb₂, rfl⟩, rfl⟩
    dsimp only
    rw [vsub_eq_sub, show (a₁ + b₁) - (a₂ + b₂) = (a₁ - a₂) + (b₁ - b₂) by abel]
    exact Submodule.add_mem _ (hAB (vsub_mem_vectorSpan ℝ ha₁ ha₂))
      (vsub_mem_vectorSpan ℝ hb₁ hb₂)
  · obtain ⟨a₀, ha₀⟩ := hAne
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨b₁, hb₁, b₂, hb₂, rfl⟩
    dsimp only
    rw [vsub_eq_sub, show b₁ - b₂ = (a₀ + b₁) - (a₀ + b₂) by abel]
    exact vsub_mem_vectorSpan ℝ (Set.add_mem_add ha₀ hb₁) (Set.add_mem_add ha₀ hb₂)

/-- When `vectorSpan ℝ A ≤ vectorSpan ℝ B`, every cone of `(hA.add hB).reducedNormalFan` transported
to `↥(vectorSpan ℝ B)` lies inside both `normalCone B (supportFaceSet B u)` and
`normalCone A (supportFaceSet A u)` for any `u` in its relative interior. -/
theorem IsPolytope.reducedNormalFan_add_cone_subset {A B : Set E} (hA : IsPolytope A)
    (hAne : A.Nonempty) (hB : IsPolytope B) (hBne : B.Nonempty)
    (hspan : vectorSpan ℝ A ≤ vectorSpan ℝ B) :
    let hAB := isPolytope_add hA hB
    let hABne := hAne.add hBne
    let e : ↥(vectorSpan ℝ (A + B)) ≃ₗ[ℝ] ↥(vectorSpan ℝ B) :=
      LinearEquiv.ofEq _ _ (vectorSpan_add_eq_right_of_le hAne hBne hspan)
    ∀ σ ∈ ((hAB.reducedNormalFan hABne).mapEquiv e).cones,
      ∀ u : ↥(vectorSpan ℝ B), u ∈ intrinsicInterior ℝ (σ : Set ↥(vectorSpan ℝ B)) →
        ∀ w ∈ σ,
          (w : E) ∈ normalCone B (supportFaceSet B (u : E)) ∧
          (w : E) ∈ normalCone A (supportFaceSet A (u : E)) := by
  intro hAB hABne e σ hσ u hu w hw
  have hσ_eq : σ = ((hAB.reducedNormalFan hABne).mapEquiv e).carrier u :=
    ((hAB.reducedNormalFan hABne).mapEquiv e).eq_carrier_of_mem_intrinsicInterior hσ hu
  have heu : e.symm u = (vectorSpan ℝ (A + B)).orthogonalProjectionOnto (u : E) := by
    apply Subtype.ext
    rw [Submodule.coe_orthogonalProjectionOnto_apply, Submodule.starProjection_eq_self_iff.mpr]
    · rfl
    · rw [vectorSpan_add_eq_right_of_le hAne hBne hspan]; exact u.2
  have hcar : ((hAB.reducedNormalFan hABne).mapEquiv e).carrier u =
      PointedCone.map (e : _ →ₗ[ℝ] _) ((hAB.reducedNormalFan hABne).carrier (e.symm u)) := by
    simpa using carrier_mapEquiv (hAB.reducedNormalFan hABne) e (e.symm u)
  rw [hcar, heu, hAB.carrier_reducedNormalFan_orthogonalProjectionOnto hABne (u : E)] at hσ_eq
  rw [hσ_eq] at hw
  obtain ⟨w', hw', hww'⟩ := hw
  change w' ∈ PointedCone.comap (vectorSpan ℝ (A + B)).subtype
    (normalPointedCone (A + B) (supportFaceSet (A + B) (u : E))
      (supportFaceSet_subset (A + B) (u : E))) at hw'
  rw [PointedCone.mem_comap, mem_normalPointedCone_iff,
    supportFaceSet_add hA.isCompact hAne hB.isCompact hBne (u : E),
    normalCone_add_supportFaceSet hA.isCompact hAne hB.isCompact hBne (u : E)] at hw'
  have hcoe : (w : E) = (w' : E) := by
    have := congrArg Subtype.val hww'; simpa [e] using this.symm
  rw [hcoe]
  exact ⟨hw'.2, hw'.1⟩

/-- For nonempty polytopes `A, B` with `vectorSpan ℝ A ≤ vectorSpan ℝ B`, the reduced normal fan of
`A + B` refines `hB.reducedNormalFan hBne`. -/
theorem IsPolytope.reducedNormalFan_add_refines_right {A B : Set E} (hA : IsPolytope A)
    (hAne : A.Nonempty) (hB : IsPolytope B) (hBne : B.Nonempty)
    (hspan : vectorSpan ℝ A ≤ vectorSpan ℝ B) :
    let hAB := isPolytope_add hA hB
    let hABne := hAne.add hBne
    let e : ↥(vectorSpan ℝ (A + B)) ≃ₗ[ℝ] ↥(vectorSpan ℝ B) :=
      LinearEquiv.ofEq _ _ (vectorSpan_add_eq_right_of_le hAne hBne hspan)
    ((hAB.reducedNormalFan hABne).mapEquiv e).Refines (hB.reducedNormalFan hBne) := by
  intro hAB hABne e
  have hcompAB : ((hAB.reducedNormalFan hABne).mapEquiv e).IsComplete :=
    ((hAB.reducedNormalFan hABne).isComplete_mapEquiv_iff e).mpr
      (hAB.isComplete_reducedNormalFan hABne)
  rw [PolyhedralFan.refines_iff]
  intro τ hτ
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (Set.iUnion₂_subset fun σ hσ ↦ hσ.2)
  obtain ⟨F, hF, hFne, rfl⟩ := (hB.mem_reducedNormalFan_cones hBne).mp hτ
  have hw_nc : (w : E) ∈ normalCone B F := by
    simpa [PointedCone.mem_comap, mem_normalPointedCone_iff] using hw
  let σ := ((hAB.reducedNormalFan hABne).mapEquiv e).carrier w
  have hσ_mem : σ ∈ ((hAB.reducedNormalFan hABne).mapEquiv e).cones :=
    ((hAB.reducedNormalFan hABne).mapEquiv e).carrier_mem_cones_of_mem_support
      (hcompAB ▸ Set.mem_univ w)
  have hw_int : w ∈ intrinsicInterior ℝ (σ : Set ↥(vectorSpan ℝ B)) :=
    ((hAB.reducedNormalFan hABne).mapEquiv e).mem_intrinsicInterior_carrier
      (hcompAB ▸ Set.mem_univ w)
  have hw_mem_σ : w ∈ σ := intrinsicInterior_subset hw_int
  have hσ_le : σ ≤ (normalPointedCone B F hF.subset).comap (vectorSpan ℝ B).subtype := by
    intro v hv
    have hv_B := (hA.reducedNormalFan_add_cone_subset hAne hB hBne hspan σ hσ_mem w hw_int v hv).1
    simpa [PointedCone.mem_comap, mem_normalPointedCone_iff] using
      normalCone_antitone B hw_nc hv_B
  exact Set.mem_biUnion ⟨hσ_mem, hσ_le⟩ hw_mem_σ

/-- If `A` has nonempty interior and `B` is nonempty, then `A + B` has nonempty interior. -/
theorem interior_add_nonempty_of_nonempty {V : Type*} [AddCommGroup V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] {A B : Set V} (hA : (interior A).Nonempty) (hB : B.Nonempty) :
    (interior (A + B)).Nonempty := by
  obtain ⟨a, ha⟩ := hA; obtain ⟨b, hb⟩ := hB
  have hmem : a + b ∈ interior ((Homeomorph.addRight b) '' A) := by
    rw [← (Homeomorph.addRight b).image_interior A]
    exact ⟨a, ha, rfl⟩
  refine ⟨a + b, interior_mono (fun _ hx ↦ ?_) hmem⟩
  obtain ⟨x, hxA, rfl⟩ := hx; exact Set.add_mem_add hxA hb

/-- In the full-dimensional case, the normal fan of the Minkowski sum `A + B` equals the coarsest
common refinement `(hA.normalFan hAint).coarsestCommonRefinement (hB.normalFan hBint)`. -/
theorem IsPolytope.normalFan_add_eq_coarsestCommonRefinement {A B : Set E} (hA : IsPolytope A)
    (hAint : (interior A).Nonempty) (hB : IsPolytope B) (hBint : (interior B).Nonempty) :
    (isPolytope_add hA hB).normalFan
        (interior_add_nonempty_of_nonempty hAint (hBint.mono interior_subset)) =
      (hA.normalFan hAint).coarsestCommonRefinement (hB.normalFan hBint) := by
  let hAB := isPolytope_add hA hB
  let Δ := (hA.normalFan hAint).coarsestCommonRefinement (hB.normalFan hBint)
  have hAne : A.Nonempty := hAint.mono interior_subset
  have hBne : B.Nonempty := hBint.mono interior_subset
  apply PolyhedralFan.ext; ext σ
  rw [IsPolytope.mem_normalFan_cones, PolyhedralFan.mem_coarsestCommonRefinement_cones]
  constructor
  · rintro ⟨F, hF, hFne, rfl⟩
    obtain ⟨u, rfl⟩ := (isFace_iff_exists_supportFaceSet hFne).mp hF
    refine ⟨normalPointedCone A (supportFaceSet A u) (supportFaceSet_subset A u),
      hA.normalPointedCone_supportFaceSet_mem_normalFan hAint u,
      normalPointedCone B (supportFaceSet B u) (supportFaceSet_subset B u),
      hB.normalPointedCone_supportFaceSet_mem_normalFan hBint u, ?_⟩
    ext v
    rw [Submodule.mem_inf, mem_normalPointedCone_iff, mem_normalPointedCone_iff,
      mem_normalPointedCone_iff, supportFaceSet_add hA.isCompact hAne hB.isCompact hBne u,
      normalCone_add_supportFaceSet hA.isCompact hAne hB.isCompact hBne u]
    rfl
  · rintro ⟨_, ⟨F₁, hF₁, hF₁ne, rfl⟩, _, ⟨F₂, hF₂, hF₂ne, rfl⟩, rfl⟩
    have hσ_mem : normalPointedCone A F₁ hF₁.subset ⊓ normalPointedCone B F₂ hF₂.subset ∈ Δ.cones :=
      (PolyhedralFan.mem_coarsestCommonRefinement_cones).mpr
        ⟨_, IsPolytope.mem_normalFan_cones.mpr ⟨F₁, hF₁, hF₁ne, rfl⟩,
          _, IsPolytope.mem_normalFan_cones.mpr ⟨F₂, hF₂, hF₂ne, rfl⟩, rfl⟩
    obtain ⟨u, hu_int⟩ := Set.Nonempty.intrinsicInterior
      (normalPointedCone A F₁ hF₁.subset ⊓ normalPointedCone B F₂ hF₂.subset).convex
      ⟨0, zero_mem_normalCone hF₁.subset, zero_mem_normalCone hF₂.subset⟩
    have hu_mem := intrinsicInterior_subset hu_int
    have hu₁ : u ∈ normalCone A F₁ := hu_mem.1
    have hu₂ : u ∈ normalCone B F₂ := hu_mem.2
    let τ := normalPointedCone (A + B) (supportFaceSet (A + B) u) (supportFaceSet_subset (A + B) u)
    have hτ_eq : τ = normalPointedCone A (supportFaceSet A u) (supportFaceSet_subset A u) ⊓
        normalPointedCone B (supportFaceSet B u) (supportFaceSet_subset B u) := by
      ext v
      rw [Submodule.mem_inf, mem_normalPointedCone_iff, mem_normalPointedCone_iff,
        mem_normalPointedCone_iff, supportFaceSet_add hA.isCompact hAne hB.isCompact hBne u,
        normalCone_add_supportFaceSet hA.isCompact hAne hB.isCompact hBne u]
      rfl
    have hτ_mem : τ ∈ Δ.cones := (PolyhedralFan.mem_coarsestCommonRefinement_cones).mpr
      ⟨_, hA.normalPointedCone_supportFaceSet_mem_normalFan hAint u,
        _, hB.normalPointedCone_supportFaceSet_mem_normalFan hBint u, hτ_eq⟩
    have hτ_le : τ ≤ normalPointedCone A F₁ hF₁.subset ⊓ normalPointedCone B F₂ hF₂.subset := by
      rw [hτ_eq]
      exact inf_le_inf (normalCone_antitone A hu₁) (normalCone_antitone B hu₂)
    have hτ_face :
        τ.IsFaceOf (normalPointedCone A F₁ hF₁.subset ⊓ normalPointedCone B F₂ hF₂.subset) := by
      simpa [inf_eq_right.mpr hτ_le] using Δ.inf_isFaceOf_left hσ_mem hτ_mem
    have huτ : u ∈ τ := by rw [mem_normalPointedCone_iff, mem_normalCone_iff]
    have hEq := hτ_face.eq_of_mem_intrinsicInterior hu_int huτ
    rw [← hEq]
    exact ⟨supportFaceSet (A + B) u, isFace_supportFaceSet (A + B) u,
      supportFaceSet_nonempty hAB.isCompact (hAne.add hBne) u, rfl⟩

end ReducedNormalFan
end Convex
