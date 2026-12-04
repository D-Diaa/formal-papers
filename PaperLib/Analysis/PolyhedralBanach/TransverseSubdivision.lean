module

public import PaperLib.Analysis.PolyhedralBanach.Subdivision

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Face-Number Inequality for Transverse Polyhedral Subdivisions

This module establishes the enumerative face-number inequality for two polyhedral subdivisions
$\mathcal{S}$ and $\mathcal{T}$ of a convex polytope $B$ that are transverse relative to every
face of $B$ (`Convex.AreTransverseSubdivisions`):
$$
  f_k(\mathcal{S}) + f_k(\mathcal{T})
    \le f_k(\mathcal{S} \vee \mathcal{T}) + f_k(B)
  \qquad (k \in \mathbb{N}),
$$
or equivalently $F_{\mathcal{S}}(t) + F_{\mathcal{T}}(t) \le F_{\mathcal{S} \vee
\mathcal{T}}(t) + F_B(t)$ coefficientwise, together with trivial-subdivision transversality and
concrete positive and sharpness witnesses on `Fin 2 → ℝ`.

## Main declarations

- `Convex.subdivisionFaceCount_nonemptyFacesFinset`: the cell-count identity
  `subdivisionFaceCount hQ.nonemptyFacesFinset k = faceCount Q k`.
- `Convex.subdivisionRefinement_self`: idempotence `subdivisionRefinement 𝒴 𝒴 = 𝒴` for any
  polyhedral subdivision.
- `Convex.subdivisionRestrict_refinement`: commutativity of face restriction and common refinement,
  `subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E = subdivisionRefinement
  (subdivisionRestrict 𝒮 E) (subdivisionRestrict 𝒯 E)`.
- `Convex.areTransverseSubdivisions_nonemptyFacesFinset_left`,
  `Convex.areTransverseSubdivisions_nonemptyFacesFinset_right`: the trivial face subdivision
  `hQ.nonemptyFacesFinset` is transverse to every polyhedral subdivision.
- `Convex.subdivisionFaceCount_add_le_of_areTransverseSubdivisions`,
  `Convex.coeff_subdivisionFacePoly_add_le_of_areTransverseSubdivisions`: the face-number
  inequality for relatively transverse subdivisions.
- `Convex.exists_areTransverseSubdivisions_fin_two`,
  `Convex.exists_subdivisionFaceCount_gt_fin_two`: positive and sharpness witnesses on
  `Fin 2 → ℝ`.
-/

@[expose] public section

open Set
open scoped Polynomial

namespace Convex

section RefinementAlg

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- Any polyhedral subdivision is idempotent under `subdivisionRefinement`. -/
theorem subdivisionRefinement_self {Q : Set E} {𝒴 : Finset (Set E)}
    (h𝒴 : IsPolyhedralSubdivision Q 𝒴) :
    subdivisionRefinement 𝒴 𝒴 = 𝒴 := by
  ext C
  rw [mem_subdivisionRefinement_iff]
  refine ⟨fun ⟨⟨C₁, h₁, C₂, h₂, hEq⟩, hne⟩ ↦ hEq ▸ h𝒴.inter_mem h₁ h₂ (hEq.symm ▸ hne),
    fun hC ↦ ⟨⟨C, hC, C, hC, inter_self C⟩, h𝒴.nonempty_of_mem hC⟩⟩

end RefinementAlg

section RefinementAndFaceCount

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a convex polytope `Q`, the `k`-cell count of `hQ.nonemptyFacesFinset` equals
`faceCount Q k`. -/
@[simp] theorem subdivisionFaceCount_nonemptyFacesFinset {Q : Set E} (hQ : IsPolytope Q) (k : ℕ) :
    subdivisionFaceCount hQ.nonemptyFacesFinset k = faceCount Q k := by
  zify
  rw [← coeff_subdivisionFacePoly, subdivisionFacePoly_nonemptyFacesFinset hQ, coeff_facePoly]

/-- Restricting the common refinement of two polyhedral subdivisions `𝒮` and `𝒯` to a face `E`
equals the common refinement of their restrictions to `E`. -/
theorem subdivisionRestrict_refinement {Q E₀ : Set E} {𝒮 𝒯 : Finset (Set E)}
    (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hE : IsFace Q E₀) :
    subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀ =
      subdivisionRefinement (subdivisionRestrict 𝒮 E₀) (subdivisionRestrict 𝒯 E₀) := by
  classical
  have hℛ := h𝒮.refinement h𝒯
  ext R
  rw [hℛ.subdivisionRestrict_eq_filter hE, Finset.mem_filter, mem_subdivisionRefinement_iff,
    mem_subdivisionRefinement_iff, h𝒮.subdivisionRestrict_eq_filter hE,
    h𝒯.subdivisionRestrict_eq_filter hE]
  constructor
  · rintro ⟨⟨⟨S, hS, T, hT, hEq⟩, hRne⟩, hRE⟩
    subst hEq
    obtain ⟨x, hxS, hxT⟩ := hRne
    have hSEne : (S ∩ E₀).Nonempty := ⟨x, hxS, hRE ⟨hxS, hxT⟩⟩
    have hTEne : (T ∩ E₀).Nonempty := ⟨x, hxT, hRE ⟨hxS, hxT⟩⟩
    have hSE : S ∩ E₀ ∈ 𝒮 := h𝒮.subdivisionRestrict_subset hE <|
      mem_subdivisionRestrict_iff.mpr ⟨⟨S, hS, rfl⟩, hSEne⟩
    have hTE : T ∩ E₀ ∈ 𝒯 := h𝒯.subdivisionRestrict_subset hE <|
      mem_subdivisionRestrict_iff.mpr ⟨⟨T, hT, rfl⟩, hTEne⟩
    refine ⟨⟨S ∩ E₀, Finset.mem_filter.mpr ⟨hSE, inter_subset_right⟩,
        T ∩ E₀, Finset.mem_filter.mpr ⟨hTE, inter_subset_right⟩, ?_⟩, ⟨x, hxS, hxT⟩⟩
    ext x
    exact ⟨fun hx ↦ ⟨hx.1.1, hx.2.1⟩, fun hx ↦ ⟨⟨hx.1, hRE hx⟩, ⟨hx.2, hRE hx⟩⟩⟩
  · rintro ⟨⟨S, hS, T, hT, hEq⟩, hRne⟩
    subst hEq
    rw [Finset.mem_filter] at hS hT
    exact ⟨⟨⟨S, hS.1, T, hT.1, rfl⟩, hRne⟩, inter_subset_left.trans hS.2⟩

/-- The trivial face subdivision `hQ.nonemptyFacesFinset` is transverse to every polyhedral
subdivision `𝒯` of `Q` on the left. -/
theorem areTransverseSubdivisions_nonemptyFacesFinset_left {Q : Set E} (hQ : IsPolytope Q)
    {𝒯 : Finset (Set E)} (h𝒯 : IsPolyhedralSubdivision Q 𝒯) :
    AreTransverseSubdivisions Q hQ.nonemptyFacesFinset 𝒯 := by
  classical
  have h𝒬 := isPolyhedralSubdivision_nonemptyFacesFinset hQ
  intro F hF hFne u huF S hS huS T hT huT
  have hFS : F ∈ subdivisionRestrict hQ.nonemptyFacesFinset F := by
    rw [h𝒬.subdivisionRestrict_eq_filter hF, Finset.mem_filter]
    exact ⟨hQ.mem_nonemptyFacesFinset_iff.mpr ⟨hF, hFne⟩, Subset.rfl⟩
  have hSeq : S = F := by_contra fun hne ↦
    Set.disjoint_left.mp ((h𝒬.restrict hF).disjoint_intrinsicInterior hS hFS hne) huS huF
  have hTF : T ⊆ F := (h𝒯.restrict hF).subset_of_mem hT
  rw [hSeq, inter_eq_right.mpr hTF, add_comm]

/-- Every polyhedral subdivision `𝒮` of `Q` is transverse to the trivial face subdivision
`hQ.nonemptyFacesFinset` on the right. -/
theorem areTransverseSubdivisions_nonemptyFacesFinset_right {Q : Set E} (hQ : IsPolytope Q)
    {𝒮 : Finset (Set E)} (h𝒮 : IsPolyhedralSubdivision Q 𝒮) :
    AreTransverseSubdivisions Q 𝒮 hQ.nonemptyFacesFinset := by
  intro F hF hFne u huF S hS huS T hT huT
  have h := areTransverseSubdivisions_nonemptyFacesFinset_left hQ h𝒮
    F hF hFne u huF T hT huT S hS huS
  rw [inter_comm] at h; omega

end RefinementAndFaceCount

/-! ### Helper lemmas for carrier decomposition and top-dimensional bipartite graphs -/

section Helpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private lemma affineDim_le_of_affineSpan_le {A B : Set E}
    (hle : affineSpan ℝ A ≤ affineSpan ℝ B) : affineDim A ≤ affineDim B := by
  have h := AffineSubspace.direction_le hle
  rw [direction_affineSpan, direction_affineSpan] at h
  exact Submodule.finrank_mono h

private lemma affineSpan_eq_of_subset_of_affineDim_eq {C Q : Set E}
    (hCne : C.Nonempty) (hCQ : C ⊆ Q) (hdim : affineDim C = affineDim Q) :
    affineSpan ℝ C = affineSpan ℝ Q := by
  obtain ⟨x, hxC⟩ := hCne
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨x, subset_affineSpan ℝ C hxC, subset_affineSpan ℝ Q (hCQ hxC)⟩
  rw [direction_affineSpan, direction_affineSpan]
  exact Submodule.eq_of_le_of_finrank_eq (vectorSpan_mono ℝ hCQ) hdim

private lemma intrinsicInterior_mono_of_affineDim_eq {C₁ C₂ : Set E} (hC₁ne : C₁.Nonempty)
    (hsub : C₁ ⊆ C₂) (hdim : affineDim C₁ = affineDim C₂) :
    intrinsicInterior ℝ C₁ ⊆ intrinsicInterior ℝ C₂ :=
  TauCeti.intrinsicInterior_mono_of_affineSpan_eq hsub
    (affineSpan_eq_of_subset_of_affineDim_eq hC₁ne hsub hdim)

private lemma exists_refinement_cell_subset_of_lt {Q E₀ A : Set E} {𝒮 𝒯 : Finset (Set E)}
    (hQ : IsPolytope Q) (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hE : IsFace Q E₀) {k : ℕ}
    (hA𝒮 : A ∈ 𝒮) (hAcar : faceCarrier Q A = E₀) (hAdim : affineDim A = k) :
    ∃ R ∈ subdivisionRefinement 𝒮 𝒯,
      R ⊆ A ∧ faceCarrier Q R = E₀ ∧ affineDim R = k := by
  classical
  set ℛ := subdivisionRefinement 𝒮 𝒯
  have hℛ := h𝒮.refinement h𝒯
  have hAne := h𝒮.nonempty_of_mem hA𝒮
  have hAconv := (h𝒮.isPolytope_of_mem hA𝒮).convex
  have hcover : A ⊆ ⋃ R ∈ ℛ.filter (fun R ↦ R ⊆ A), R := fun x hxA ↦ by
    obtain ⟨R, hRmem, hxR⟩ := mem_iUnion₂.mp (hℛ.biUnion_eq.symm ▸ h𝒮.subset_of_mem hA𝒮 hxA)
    obtain ⟨⟨S, hS, T, hT, rfl⟩, _⟩ := mem_subdivisionRefinement_iff.mp hRmem
    have hSA : S ∩ A ∈ 𝒮 := h𝒮.inter_mem hS hA𝒮 ⟨x, hxR.1, hxA⟩
    have hRA_mem : (S ∩ T) ∩ A ∈ ℛ := mem_subdivisionRefinement_iff.mpr
      ⟨⟨S ∩ A, hSA, T, hT, by ext y; exact ⟨fun ⟨⟨a, b⟩, c⟩ ↦ ⟨⟨a, c⟩, b⟩,
        fun ⟨⟨a, c⟩, b⟩ ↦ ⟨⟨a, b⟩, c⟩⟩⟩, ⟨x, hxR, hxA⟩⟩
    exact mem_iUnion₂.mpr ⟨(S ∩ T) ∩ A, Finset.mem_filter.mpr ⟨hRA_mem, inter_subset_right⟩,
      hxR, hxA⟩
  obtain ⟨R, hRfilt, hRdim⟩ : ∃ R ∈ ℛ.filter (fun R ↦ R ⊆ A), affineDim R = k := by
    by_contra hnot; push Not at hnot
    refine not_subset_biUnion_proper_affineSubspace hAne hAconv
      ((ℛ.filter (fun R ↦ R ⊆ A)).image (affineSpan ℝ)) (fun L hL hle ↦ ?_)
      (hcover.trans (iUnion₂_subset fun R hR x hxR ↦ mem_iUnion₂.mpr
        ⟨affineSpan ℝ R, Finset.mem_image_of_mem _ hR, subset_affineSpan ℝ R hxR⟩))
    obtain ⟨R, hR, rfl⟩ := Finset.mem_image.mp hL
    have hRsubA := (Finset.mem_filter.mp hR).2
    have hle' := affineDim_le_of_affineSpan_le hle
    have hlt' := lt_of_le_of_ne (affineDim_mono hRsubA) (by rw [hAdim]; exact hnot R hR)
    omega
  obtain ⟨hRℛ, hRA⟩ := Finset.mem_filter.mp hRfilt
  obtain ⟨x, hxR⟩ := (hℛ.nonempty_of_mem hRℛ).intrinsicInterior (hℛ.isPolytope_of_mem hRℛ).convex
  have hxA : x ∈ intrinsicInterior ℝ A :=
    intrinsicInterior_mono_of_affineDim_eq (hℛ.nonempty_of_mem hRℛ) hRA (hRdim.trans hAdim.symm) hxR
  have hxE : x ∈ intrinsicInterior ℝ E₀ :=
    hAcar ▸ intrinsicInterior_subset_intrinsicInterior_faceCarrier hQ (h𝒮.subset_of_mem hA𝒮) hxA
  have hER := eq_faceCarrier_of_mem_intrinsicInterior hQ (hℛ.subset_of_mem hRℛ) hE hxR hxE
  exact ⟨R, hRℛ, hRA, hER.symm, hRdim⟩

private lemma card_carrier_lt_cross_false {Q E₀ A C R : Set E} {𝒮 𝒯 : Finset (Set E)}
    (hQ : IsPolytope Q) (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hTrans : AreTransverseSubdivisions Q 𝒮 𝒯) (hE : IsFace Q E₀) (hEne : E₀.Nonempty)
    {k : ℕ} (hklt : k < affineDim E₀)
    (hA𝒮 : A ∈ 𝒮) (hAcar : faceCarrier Q A = E₀) (hAdim : affineDim A = k)
    (hC𝒯 : C ∈ 𝒯) (hCcar : faceCarrier Q C = E₀) (hCdim : affineDim C = k)
    (hRℛ : R ∈ subdivisionRefinement 𝒮 𝒯) (hRdim : affineDim R = k)
    (hRA : R ⊆ A) (hRC : R ⊆ C) : False := by
  classical
  have hℛ := h𝒮.refinement h𝒯
  have hRne := hℛ.nonempty_of_mem hRℛ
  obtain ⟨x, hxR⟩ := hRne.intrinsicInterior (hℛ.isPolytope_of_mem hRℛ).convex
  have hxA : x ∈ intrinsicInterior ℝ A :=
    intrinsicInterior_mono_of_affineDim_eq hRne hRA (hRdim.trans hAdim.symm) hxR
  have hxC : x ∈ intrinsicInterior ℝ C :=
    intrinsicInterior_mono_of_affineDim_eq hRne hRC (hRdim.trans hCdim.symm) hxR
  have hxE : x ∈ intrinsicInterior ℝ E₀ :=
    hAcar ▸ intrinsicInterior_subset_intrinsicInterior_faceCarrier hQ (h𝒮.subset_of_mem hA𝒮) hxA
  have hA_res : A ∈ subdivisionRestrict 𝒮 E₀ := by
    rw [h𝒮.subdivisionRestrict_eq_filter hE, Finset.mem_filter]
    exact ⟨hA𝒮, hAcar ▸ subset_faceCarrier Q A⟩
  have hC_res : C ∈ subdivisionRestrict 𝒯 E₀ := by
    rw [h𝒯.subdivisionRestrict_eq_filter hE, Finset.mem_filter]
    exact ⟨hC𝒯, hCcar ▸ subset_faceCarrier Q C⟩
  have htr := hTrans E₀ hE hEne x hxE A hA_res hxA C hC_res hxC
  have hle : affineDim R ≤ affineDim (A ∩ C) := affineDim_mono (subset_inter hRA hRC)
  rw [hAdim, hCdim] at htr
  omega

private lemma card_carrier_lt_le {Q E₀ : Set E} {𝒮 𝒯 : Finset (Set E)}
    (hQ : IsPolytope Q) (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hTrans : AreTransverseSubdivisions Q 𝒮 𝒯) (hE : IsFace Q E₀) (hEne : E₀.Nonempty)
    {k : ℕ} (hklt : k < affineDim E₀) :
    (𝒮.filter (fun A ↦ faceCarrier Q A = E₀ ∧ affineDim A = k)).card +
      (𝒯.filter (fun C ↦ faceCarrier Q C = E₀ ∧ affineDim C = k)).card ≤
    ((subdivisionRefinement 𝒮 𝒯).filter
      (fun R ↦ faceCarrier Q R = E₀ ∧ affineDim R = k)).card := by
  classical
  set ℛ := subdivisionRefinement 𝒮 𝒯
  have hℛ := h𝒮.refinement h𝒯
  set 𝒮Ek := 𝒮.filter fun A ↦ faceCarrier Q A = E₀ ∧ affineDim A = k
  set 𝒯Ek := 𝒯.filter fun C ↦ faceCarrier Q C = E₀ ∧ affineDim C = k
  set ℛEk := ℛ.filter fun R ↦ faceCarrier Q R = E₀ ∧ affineDim R = k
  let chooseLeft : ↥𝒮Ek → ↥ℛEk := fun A ↦
    have h := exists_refinement_cell_subset_of_lt hQ h𝒮 h𝒯 hE
      (Finset.mem_filter.mp A.2).1 (Finset.mem_filter.mp A.2).2.1 (Finset.mem_filter.mp A.2).2.2
    ⟨h.choose, Finset.mem_filter.mpr ⟨h.choose_spec.1, h.choose_spec.2.2⟩⟩
  let chooseRight : ↥𝒯Ek → ↥ℛEk := fun C ↦
    have h := exists_refinement_cell_subset_of_lt hQ h𝒯 h𝒮 hE
      (Finset.mem_filter.mp C.2).1 (Finset.mem_filter.mp C.2).2.1 (Finset.mem_filter.mp C.2).2.2
    ⟨h.choose, Finset.mem_filter.mpr ⟨by
        obtain ⟨⟨T, hT, S, hS, hEq⟩, hne⟩ := mem_subdivisionRefinement_iff.mp h.choose_spec.1
        exact mem_subdivisionRefinement_iff.mpr ⟨⟨S, hS, T, hT, (inter_comm S T).trans hEq⟩, hne⟩,
      h.choose_spec.2.2⟩⟩
  have hLsub (A : ↥𝒮Ek) : (chooseLeft A).1 ⊆ A.1 :=
    (exists_refinement_cell_subset_of_lt hQ h𝒮 h𝒯 hE
      (Finset.mem_filter.mp A.2).1 (Finset.mem_filter.mp A.2).2.1
      (Finset.mem_filter.mp A.2).2.2).choose_spec.2.1
  have hRsub (C : ↥𝒯Ek) : (chooseRight C).1 ⊆ C.1 :=
    (exists_refinement_cell_subset_of_lt hQ h𝒯 h𝒮 hE
      (Finset.mem_filter.mp C.2).1 (Finset.mem_filter.mp C.2).2.1
      (Finset.mem_filter.mp C.2).2.2).choose_spec.2.1
  have hinj : Function.Injective (Sum.elim chooseLeft chooseRight) := by
    rintro (A₁ | C₁) (A₂ | C₂) hEq
    · apply congrArg Sum.inl; apply Subtype.ext
      dsimp only [Sum.elim_inl] at hEq
      have hSub : (chooseLeft A₁).1 = (chooseLeft A₂).1 := congrArg Subtype.val hEq
      set R := chooseLeft A₁
      have hRne := hℛ.nonempty_of_mem (Finset.mem_filter.mp R.2).1
      have hRdim := (Finset.mem_filter.mp R.2).2.2
      obtain ⟨x, hxR⟩ := hRne.intrinsicInterior
        (hℛ.isPolytope_of_mem (Finset.mem_filter.mp R.2).1).convex
      have hx₁ : x ∈ intrinsicInterior ℝ A₁.1 := intrinsicInterior_mono_of_affineDim_eq
        hRne (hLsub A₁) (hRdim.trans (Finset.mem_filter.mp A₁.2).2.2.symm) hxR
      have hx₂ : x ∈ intrinsicInterior ℝ A₂.1 := intrinsicInterior_mono_of_affineDim_eq
        hRne (hSub ▸ hLsub A₂) (hRdim.trans (Finset.mem_filter.mp A₂.2).2.2.symm) hxR
      by_contra hne
      exact Set.disjoint_left.mp (h𝒮.disjoint_intrinsicInterior
        (Finset.mem_filter.mp A₁.2).1 (Finset.mem_filter.mp A₂.2).1 hne) hx₁ hx₂
    · dsimp only [Sum.elim_inl, Sum.elim_inr] at hEq
      have hSub : (chooseLeft A₁).1 = (chooseRight C₂).1 := congrArg Subtype.val hEq
      have hA := Finset.mem_filter.mp A₁.2; have hC := Finset.mem_filter.mp C₂.2
      have hR := Finset.mem_filter.mp (chooseLeft A₁).2
      exact False.elim (card_carrier_lt_cross_false hQ h𝒮 h𝒯 hTrans hE hEne hklt
        hA.1 hA.2.1 hA.2.2 hC.1 hC.2.1 hC.2.2 hR.1 hR.2.2 (hLsub A₁) (hSub ▸ hRsub C₂))
    · dsimp only [Sum.elim_inr, Sum.elim_inl] at hEq
      have hSub : (chooseRight C₁).1 = (chooseLeft A₂).1 := congrArg Subtype.val hEq
      have hA := Finset.mem_filter.mp A₂.2; have hC := Finset.mem_filter.mp C₁.2
      have hR := Finset.mem_filter.mp (chooseLeft A₂).2
      exact False.elim (card_carrier_lt_cross_false hQ h𝒮 h𝒯 hTrans hE hEne hklt
        hA.1 hA.2.1 hA.2.2 hC.1 hC.2.1 hC.2.2 hR.1 hR.2.2 (hLsub A₂) (hSub.symm ▸ hRsub C₁))
    · apply congrArg Sum.inr; apply Subtype.ext
      dsimp only [Sum.elim_inr] at hEq
      have hSub : (chooseRight C₁).1 = (chooseRight C₂).1 := congrArg Subtype.val hEq
      set R := chooseRight C₁
      have hRne := hℛ.nonempty_of_mem (Finset.mem_filter.mp R.2).1
      have hRdim := (Finset.mem_filter.mp R.2).2.2
      obtain ⟨x, hxR⟩ := hRne.intrinsicInterior
        (hℛ.isPolytope_of_mem (Finset.mem_filter.mp R.2).1).convex
      have hx₁ : x ∈ intrinsicInterior ℝ C₁.1 := intrinsicInterior_mono_of_affineDim_eq
        hRne (hRsub C₁) (hRdim.trans (Finset.mem_filter.mp C₁.2).2.2.symm) hxR
      have hx₂ : x ∈ intrinsicInterior ℝ C₂.1 := intrinsicInterior_mono_of_affineDim_eq
        hRne (hSub ▸ hRsub C₂) (hRdim.trans (Finset.mem_filter.mp C₂.2).2.2.symm) hxR
      by_contra hne
      exact Set.disjoint_left.mp (h𝒯.disjoint_intrinsicInterior
        (Finset.mem_filter.mp C₁.2).1 (Finset.mem_filter.mp C₂.2).1 hne) hx₁ hx₂
  have hcard := Fintype.card_le_of_injective _ hinj
  simpa only [Fintype.card_sum, Fintype.card_coe] using hcard

private lemma filter_carrier_top_eq_restrict {Q E₀ : Set E} {𝒴 : Finset (Set E)}
    (hQ : IsPolytope Q) (h𝒴 : IsPolyhedralSubdivision Q 𝒴) (hE : IsFace Q E₀) :
    𝒴.filter (fun C ↦ faceCarrier Q C = E₀ ∧ affineDim C = affineDim E₀) =
      (subdivisionRestrict 𝒴 E₀).filter (fun C ↦ affineDim C = affineDim E₀) := by
  classical
  rw [h𝒴.subdivisionRestrict_eq_filter hE]
  ext C
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hC, hcar, hdim⟩ ↦ ⟨⟨hC, hcar ▸ subset_faceCarrier Q C⟩, hdim⟩,
    fun ⟨⟨hC, hCE⟩, hdim⟩ ↦ ⟨hC,
      faceCarrier_eq_self_of_isFace_of_affineDim_eq hQ hE (h𝒴.nonempty_of_mem hC) hCE hdim, hdim⟩⟩

private noncomputable def edgeToSet {V₁ V₂ : Type*}
    (f₁ : V₁ → Set E) (f₂ : V₂ → Set E) : V₁ ⊕ V₂ → V₁ ⊕ V₂ → Set E
  | Sum.inl A, Sum.inr C => f₁ A ∩ f₂ C
  | Sum.inr C, Sum.inl A => f₁ A ∩ f₂ C
  | _, _ => ∅

private lemma exists_partner_top_cell {E₀ : Set E} {𝒮₁ 𝒯₁ : Finset (Set E)}
    (h𝒮₁ : IsPolyhedralSubdivision E₀ 𝒮₁) (h𝒯₁ : IsPolyhedralSubdivision E₀ 𝒯₁)
    (he : 0 < affineDim E₀) {A : Set E} (hA : A ∈ 𝒮₁) (hAdim : affineDim A = affineDim E₀) :
    ∃ C ∈ 𝒯₁, affineDim C = affineDim E₀ ∧
      (A ∩ C).Nonempty ∧ affineDim (A ∩ C) = affineDim E₀ := by
  classical
  have hAne := h𝒮₁.nonempty_of_mem hA
  have hAconv := (h𝒮₁.isPolytope_of_mem hA).convex
  have hcover : A ⊆ ⋃ C ∈ 𝒯₁, A ∩ C := fun x hxA ↦ by
    obtain ⟨C, hC, hxC⟩ := mem_iUnion₂.mp (h𝒯₁.biUnion_eq.symm ▸ h𝒮₁.subset_of_mem hA hxA)
    exact mem_iUnion₂.mpr ⟨C, hC, hxA, hxC⟩
  obtain ⟨C, hC, hdim⟩ : ∃ C ∈ 𝒯₁, affineDim (A ∩ C) = affineDim E₀ := by
    by_contra hnot; push Not at hnot
    refine not_subset_biUnion_proper_affineSubspace hAne hAconv
      (𝒯₁.image fun C ↦ affineSpan ℝ (A ∩ C)) (fun L hL hle ↦ ?_)
      (hcover.trans (iUnion₂_subset fun C hC x hx ↦ mem_iUnion₂.mpr
        ⟨affineSpan ℝ (A ∩ C), Finset.mem_image_of_mem _ hC, subset_affineSpan ℝ _ hx⟩))
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hL
    have := affineDim_le_of_affineSpan_le hle
    have := lt_of_le_of_ne (affineDim_mono (inter_subset_right.trans (h𝒯₁.subset_of_mem hC)))
      (hnot C hC)
    omega
  have hACne : (A ∩ C).Nonempty := by_contra fun hemp ↦ by
    rw [Set.not_nonempty_iff_eq_empty] at hemp; rw [hemp, affineDim_empty] at hdim; omega
  have hCdim : affineDim C = affineDim E₀ := le_antisymm
    (affineDim_mono (h𝒯₁.subset_of_mem hC)) (hdim ▸ affineDim_mono inter_subset_right)
  exact ⟨C, hC, hCdim, hACne, hdim⟩

private lemma filter_affineDim_zero_eq_singleton {E₀ : Set E} {𝒴 : Finset (Set E)}
    (hEne : E₀.Nonempty) (he0 : affineDim E₀ = 0) (h𝒴 : IsPolyhedralSubdivision E₀ 𝒴) :
    𝒴.filter (fun C ↦ affineDim C = 0) = {E₀} := by
  have hsubE := affineDim_eq_zero_iff_subsingleton.mp he0
  ext C; rw [Finset.mem_filter, Finset.mem_singleton]
  refine ⟨fun ⟨hC, _⟩ ↦ Subset.antisymm (h𝒴.subset_of_mem hC) fun x hxE ↦ by
      obtain ⟨y, hyC⟩ := h𝒴.nonempty_of_mem hC
      exact (hsubE hxE (h𝒴.subset_of_mem hC hyC)) ▸ hyC,
    fun hCE ↦ ?_⟩
  obtain ⟨x₀, hx₀E⟩ := hEne
  obtain ⟨C', hC', hx₀C⟩ := mem_iUnion₂.mp (h𝒴.biUnion_eq.symm ▸ hx₀E)
  have hC'E : C' = E₀ := Subset.antisymm (h𝒴.subset_of_mem hC') fun x hxE ↦
    (hsubE hxE hx₀E).symm ▸ hx₀C
  subst hCE
  exact ⟨hC'E ▸ hC', he0⟩

private def TopCell (𝒴 : Finset (Set E)) (e : ℕ) :=
  {C : Set E // C ∈ 𝒴 ∧ affineDim C = e}

private instance instFiniteTopCell (𝒴 : Finset (Set E)) (e : ℕ) : Finite (TopCell 𝒴 e) :=
  Finite.of_injective (fun C : TopCell 𝒴 e ↦ (⟨C.1, C.2.1⟩ : ↥𝒴))
    fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)

private def topBipartiteGraph (𝒮₁ 𝒯₁ : Finset (Set E)) (e : ℕ) :
    SimpleGraph (TopCell 𝒮₁ e ⊕ TopCell 𝒯₁ e) where
  Adj u v := match u, v with
    | Sum.inl A, Sum.inr C => (A.1 ∩ C.1).Nonempty ∧ affineDim (A.1 ∩ C.1) = e
    | Sum.inr C, Sum.inl A => (A.1 ∩ C.1).Nonempty ∧ affineDim (A.1 ∩ C.1) = e
    | _, _ => False
  symm := ⟨fun u v h ↦ by cases u <;> cases v <;> exact h⟩
  loopless := ⟨fun u h ↦ by cases u <;> exact h⟩

private lemma topBipartite_uniq_pair {E₀ : Set E} {𝒮E 𝒯E : Finset (Set E)} {e : ℕ}
    (h𝒮E : IsPolyhedralSubdivision E₀ 𝒮E) (h𝒯E : IsPolyhedralSubdivision E₀ 𝒯E)
    (A₁ A₂ : TopCell 𝒮E e) (C₁ C₂ : TopCell 𝒯E e)
    (hne : (A₁.1 ∩ C₁.1).Nonempty) (hdim : affineDim (A₁.1 ∩ C₁.1) = e)
    (hEq : A₁.1 ∩ C₁.1 = A₂.1 ∩ C₂.1) :
    A₁ = A₂ ∧ C₁ = C₂ := by
  have hconv : Convex ℝ (A₁.1 ∩ C₁.1) :=
    (h𝒮E.isPolytope_of_mem A₁.2.1).convex.inter (h𝒯E.isPolytope_of_mem C₁.2.1).convex
  obtain ⟨x, hx⟩ := hne.intrinsicInterior hconv
  have hxA₁ := intrinsicInterior_mono_of_affineDim_eq
    hne inter_subset_left (hdim.trans A₁.2.2.symm) hx
  have hxA₂ := intrinsicInterior_mono_of_affineDim_eq
    hne (hEq ▸ inter_subset_left) (hdim.trans A₂.2.2.symm) hx
  have hxC₁ := intrinsicInterior_mono_of_affineDim_eq
    hne inter_subset_right (hdim.trans C₁.2.2.symm) hx
  have hxC₂ := intrinsicInterior_mono_of_affineDim_eq
    hne (hEq ▸ inter_subset_right) (hdim.trans C₂.2.2.symm) hx
  refine ⟨Subtype.ext (by_contra fun hneA ↦
      Set.disjoint_left.mp (h𝒮E.disjoint_intrinsicInterior A₁.2.1 A₂.2.1 hneA) hxA₁ hxA₂),
    Subtype.ext (by_contra fun hneC ↦
      Set.disjoint_left.mp (h𝒯E.disjoint_intrinsicInterior C₁.2.1 C₂.2.1 hneC) hxC₁ hxC₂)⟩

private lemma topBipartite_refinement_pair {E₀ : Set E} {𝒮E 𝒯E ℛE : Finset (Set E)}
    (h𝒮E : IsPolyhedralSubdivision E₀ 𝒮E) (h𝒯E : IsPolyhedralSubdivision E₀ 𝒯E)
    (hℛE_ref : ℛE = subdivisionRefinement 𝒮E 𝒯E) (R : TopCell ℛE (affineDim E₀)) :
    ∃ A : TopCell 𝒮E (affineDim E₀), ∃ C : TopCell 𝒯E (affineDim E₀),
      (topBipartiteGraph 𝒮E 𝒯E (affineDim E₀)).Adj (Sum.inl A) (Sum.inr C) ∧ A.1 ∩ C.1 = R.1 := by
  have hR' : R.1 ∈ subdivisionRefinement 𝒮E 𝒯E := hℛE_ref ▸ R.2.1
  obtain ⟨⟨A, hA, C, hC, hAC⟩, hRne⟩ := mem_subdivisionRefinement_iff.mp hR'
  have hAdim : affineDim A = affineDim E₀ := le_antisymm (affineDim_mono (h𝒮E.subset_of_mem hA))
    (R.2.2 ▸ hAC ▸ affineDim_mono inter_subset_left)
  have hCdim : affineDim C = affineDim E₀ := le_antisymm (affineDim_mono (h𝒯E.subset_of_mem hC))
    (R.2.2 ▸ hAC ▸ affineDim_mono inter_subset_right)
  exact ⟨⟨A, hA, hAdim⟩, ⟨C, hC, hCdim⟩, ⟨hAC.symm ▸ hRne, hAC.symm ▸ R.2.2⟩, hAC⟩

private noncomputable def topBipartiteEdgeToVR {𝒮E 𝒯E ℛE : Finset (Set E)}
    {e : ℕ} (hℛE_ref : ℛE = subdivisionRefinement 𝒮E 𝒯E)
    (eG : (topBipartiteGraph 𝒮E 𝒯E e).edgeSet) : TopCell ℛE e :=
  ⟨Sym2.lift ⟨edgeToSet Subtype.val Subtype.val, fun u v ↦ by
      cases u <;> cases v <;> simp [edgeToSet]⟩ eG.1, by
    rcases eG with ⟨s, hs⟩
    induction s using Sym2.ind with
    | _ u v =>
      rw [SimpleGraph.mem_edgeSet] at hs
      cases u with
      | inl A => cases v with
        | inl _ => exact False.elim hs
        | inr C =>
          exact ⟨hℛE_ref ▸ mem_subdivisionRefinement_iff.mpr
            ⟨⟨A.1, A.2.1, C.1, C.2.1, rfl⟩, hs.1⟩, hs.2⟩
      | inr C => cases v with
        | inl A =>
          exact ⟨hℛE_ref ▸ mem_subdivisionRefinement_iff.mpr
            ⟨⟨A.1, A.2.1, C.1, C.2.1, rfl⟩, hs.1⟩, hs.2⟩
        | inr _ => exact False.elim hs⟩

private lemma topBipartiteEdgeToVR_bijective {E₀ : Set E} {𝒮E 𝒯E ℛE : Finset (Set E)}
    (h𝒮E : IsPolyhedralSubdivision E₀ 𝒮E) (h𝒯E : IsPolyhedralSubdivision E₀ 𝒯E)
    (hℛE_ref : ℛE = subdivisionRefinement 𝒮E 𝒯E) :
    Function.Bijective (topBipartiteEdgeToVR (e := affineDim E₀) hℛE_ref) := by
  refine ⟨fun ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ hEq ↦ Subtype.ext ?_, fun R ↦ ?_⟩
  · induction s₁ using Sym2.ind with | _ u₁ v₁ =>
    induction s₂ using Sym2.ind with | _ u₂ v₂ =>
    rw [SimpleGraph.mem_edgeSet] at hs₁ hs₂
    have hSet : edgeToSet Subtype.val Subtype.val u₁ v₁ =
        edgeToSet Subtype.val Subtype.val u₂ v₂ := congrArg Subtype.val hEq
    cases u₁ <;> cases v₁ <;> cases u₂ <;> cases v₂ <;>
      first
      | (change False at hs₁; exact hs₁.elim)
      | (change False at hs₂; exact hs₂.elim)
      | (dsimp only [edgeToSet] at hSet
         obtain ⟨hA, hC⟩ := topBipartite_uniq_pair h𝒮E h𝒯E _ _ _ _ hs₁.1 hs₁.2 hSet
         subst hA; subst hC
         first | rfl | exact Sym2.eq_swap)
  · obtain ⟨A, C, hadj, hAC⟩ := topBipartite_refinement_pair h𝒮E h𝒯E hℛE_ref R
    exact ⟨⟨s(Sum.inl A, Sum.inr C), hadj⟩, Subtype.ext hAC⟩

private lemma topBipartite_dualAdj_share_endpoint {Q E₀ : Set E} {𝒮 𝒯 : Finset (Set E)}
    (hQ : IsPolytope Q) (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hTrans : AreTransverseSubdivisions Q 𝒮 𝒯) (hE : IsFace Q E₀) (hEne : E₀.Nonempty)
    {edgeS : TopCell (subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀) (affineDim E₀) →
      TopCell (subdivisionRestrict 𝒮 E₀) (affineDim E₀)}
    {edgeT : TopCell (subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀) (affineDim E₀) →
      TopCell (subdivisionRestrict 𝒯 E₀) (affineDim E₀)}
    (hR_eq : ∀ R, (edgeS R).1 ∩ (edgeT R).1 = R.1)
    {R₁ R₂ : TopCell (subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀) (affineDim E₀)}
    (hAdj : (subdivisionDualGraph
      (subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀) (affineDim E₀)).Adj R₁ R₂) :
    edgeS R₁ = edgeS R₂ ∨ edgeT R₁ = edgeT R₂ := by
  have hEpoly : IsPolytope E₀ := hQ.of_isFace hE
  have h𝒮E := h𝒮.restrict hE
  have h𝒯E := h𝒯.restrict hE
  have hℛE := (h𝒮.refinement h𝒯).restrict hE
  by_contra hboth; push Not at hboth
  let A₁ := edgeS R₁; let A₂ := edgeS R₂
  let C₁ := edgeT R₁; let C₂ := edgeT R₂
  have hAne : A₁.1 ≠ A₂.1 := fun h ↦ hboth.1 (Subtype.ext h)
  have hCne : C₁.1 ≠ C₂.1 := fun h ↦ hboth.2 (Subtype.ext h)
  let D := R₁.1 ∩ R₂.1
  have hDne : D.Nonempty := hAdj.2.1
  have hDcar : faceCarrier E₀ D = E₀ :=
    hℛE.faceCarrier_sharedFacet_eq_self hEpoly R₁.2.1 R₂.2.1 hAdj.1 R₁.2.2 R₂.2.2 hDne hAdj.2.2
  obtain ⟨x, hxD⟩ := hDne.intrinsicInterior
    ((hℛE.isFace_inter_left R₁.2.1 R₂.2.1).convex (hℛE.isPolytope_of_mem R₁.2.1).convex)
  have hxE : x ∈ intrinsicInterior ℝ E₀ := hDcar ▸
    intrinsicInterior_subset_intrinsicInterior_faceCarrier hEpoly
      (inter_subset_left.trans (hℛE.subset_of_mem R₁.2.1)) hxD
  have hD_AA : D ⊆ A₁.1 ∩ A₂.1 := fun _ hx ↦ by
    dsimp only [D] at hx; rw [← hR_eq R₁, ← hR_eq R₂] at hx; exact ⟨hx.1.1, hx.2.1⟩
  have hD_CC : D ⊆ C₁.1 ∩ C₂.1 := fun _ hx ↦ by
    dsimp only [D] at hx; rw [← hR_eq R₁, ← hR_eq R₂] at hx; exact ⟨hx.1.2, hx.2.2⟩
  have hAA_mem := h𝒮E.inter_mem A₁.2.1 A₂.2.1 (hDne.mono hD_AA)
  have hCC_mem := h𝒯E.inter_mem C₁.2.1 C₂.2.1 (hDne.mono hD_CC)
  have hAA_lt : affineDim (A₁.1 ∩ A₂.1) < affineDim E₀ := by
    refine lt_of_le_of_ne ((affineDim_mono inter_subset_left).trans_eq A₁.2.2) fun heq ↦ ?_
    have hAAne := h𝒮E.nonempty_of_mem hAA_mem
    obtain ⟨y, hyAA⟩ := hAAne.intrinsicInterior (h𝒮E.isPolytope_of_mem hAA_mem).convex
    exact Set.disjoint_left.mp (h𝒮E.disjoint_intrinsicInterior A₁.2.1 A₂.2.1 hAne)
      (intrinsicInterior_mono_of_affineDim_eq hAAne inter_subset_left
        (heq.trans A₁.2.2.symm) hyAA)
      (intrinsicInterior_mono_of_affineDim_eq hAAne inter_subset_right
        (heq.trans A₂.2.2.symm) hyAA)
  have hCC_lt : affineDim (C₁.1 ∩ C₂.1) < affineDim E₀ := by
    refine lt_of_le_of_ne ((affineDim_mono inter_subset_left).trans_eq C₁.2.2) fun heq ↦ ?_
    have hCCne := h𝒯E.nonempty_of_mem hCC_mem
    obtain ⟨y, hyCC⟩ := hCCne.intrinsicInterior (h𝒯E.isPolytope_of_mem hCC_mem).convex
    exact Set.disjoint_left.mp (h𝒯E.disjoint_intrinsicInterior C₁.2.1 C₂.2.1 hCne)
      (intrinsicInterior_mono_of_affineDim_eq hCCne inter_subset_left
        (heq.trans C₁.2.2.symm) hyCC)
      (intrinsicInterior_mono_of_affineDim_eq hCCne inter_subset_right
        (heq.trans C₂.2.2.symm) hyCC)
  have hDdim : affineDim D + 1 = affineDim E₀ := hAdj.2.2
  have hAA_dim : affineDim (A₁.1 ∩ A₂.1) = affineDim D := by
    have := affineDim_mono hD_AA; omega
  have hCC_dim : affineDim (C₁.1 ∩ C₂.1) = affineDim D := by
    have := affineDim_mono hD_CC; omega
  have hxAA : x ∈ intrinsicInterior ℝ (A₁.1 ∩ A₂.1) :=
    intrinsicInterior_mono_of_affineDim_eq hDne hD_AA hAA_dim.symm hxD
  have hxCC : x ∈ intrinsicInterior ℝ (C₁.1 ∩ C₂.1) :=
    intrinsicInterior_mono_of_affineDim_eq hDne hD_CC hCC_dim.symm hxD
  have htr := hTrans E₀ hE hEne x hxE (A₁.1 ∩ A₂.1) hAA_mem hxAA (C₁.1 ∩ C₂.1) hCC_mem hxCC
  have hD_sub : D ⊆ (A₁.1 ∩ A₂.1) ∩ (C₁.1 ∩ C₂.1) := fun _ hx ↦ ⟨hD_AA hx, hD_CC hx⟩
  have := affineDim_mono hD_sub
  omega

private lemma topBipartite_connected {Q E₀ : Set E} {𝒮 𝒯 : Finset (Set E)}
    (hQ : IsPolytope Q) (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hTrans : AreTransverseSubdivisions Q 𝒮 𝒯) (hE : IsFace Q E₀) (hEne : E₀.Nonempty)
    (hepos : 0 < affineDim E₀) :
    (topBipartiteGraph (subdivisionRestrict 𝒮 E₀) (subdivisionRestrict 𝒯 E₀)
      (affineDim E₀)).Connected := by
  classical
  let e := affineDim E₀
  have hEpoly : IsPolytope E₀ := hQ.of_isFace hE
  let 𝒮E := subdivisionRestrict 𝒮 E₀
  let 𝒯E := subdivisionRestrict 𝒯 E₀
  let ℛE := subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀
  have h𝒮E := h𝒮.restrict hE
  have h𝒯E := h𝒯.restrict hE
  have hℛE : IsPolyhedralSubdivision E₀ ℛE := (h𝒮.refinement h𝒯).restrict hE
  have hℛE_ref : ℛE = subdivisionRefinement 𝒮E 𝒯E := subdivisionRestrict_refinement h𝒮 h𝒯 hE
  let G := topBipartiteGraph 𝒮E 𝒯E e
  have hR_pair := topBipartite_refinement_pair h𝒮E h𝒯E hℛE_ref
  let edgeS (R : TopCell ℛE e) : TopCell 𝒮E e := (hR_pair R).choose
  let edgeT (R : TopCell ℛE e) : TopCell 𝒯E e := (hR_pair R).choose_spec.choose
  have hR_adj (R : TopCell ℛE e) : G.Adj (Sum.inl (edgeS R)) (Sum.inr (edgeT R)) :=
    (hR_pair R).choose_spec.choose_spec.1
  have hR_eq (R : TopCell ℛE e) : (edgeS R).1 ∩ (edgeT R).1 = R.1 :=
    (hR_pair R).choose_spec.choose_spec.2
  have hconnR := hℛE.connected_subdivisionDualGraph hEpoly hEne
  have hreach_rep : ∀ R₁ R₂ : TopCell ℛE e,
      G.Reachable (Sum.inl (edgeS R₁)) (Sum.inl (edgeS R₂)) := fun R₁ R₂ ↦ by
    obtain ⟨w⟩ := hconnR.preconnected R₁ R₂
    induction w with
    | nil => exact SimpleGraph.Reachable.rfl
    | @cons u v _ hadj _ ih =>
      rcases topBipartite_dualAdj_share_endpoint hQ h𝒮 h𝒯 hTrans hE hEne hR_eq hadj with hS | hT
      · simpa [hS] using ih
      · exact ((hR_adj u).reachable.trans (by rw [hT]; exact (hR_adj v).symm.reachable)).trans ih
  have hreach_v : ∀ u : TopCell 𝒮E e ⊕ TopCell 𝒯E e,
      ∃ R : TopCell ℛE e, G.Reachable u (Sum.inl (edgeS R)) := by
    intro u
    cases u with
    | inl A =>
      obtain ⟨C, hC, hCdim, hne, hdim⟩ := exists_partner_top_cell h𝒮E h𝒯E hepos A.2.1 A.2.2
      let C' : TopCell 𝒯E e := ⟨C, hC, hCdim⟩
      let R : TopCell ℛE e := ⟨A.1 ∩ C'.1,
        hℛE_ref ▸ mem_subdivisionRefinement_iff.mpr ⟨⟨A.1, A.2.1, C'.1, C'.2.1, rfl⟩, hne⟩, hdim⟩
      obtain ⟨hSA, -⟩ := topBipartite_uniq_pair h𝒮E h𝒯E (edgeS R) A (edgeT R) C'
        (hR_adj R).1 (hR_adj R).2 (hR_eq R)
      exact ⟨R, hSA ▸ SimpleGraph.Reachable.rfl⟩
    | inr C =>
      obtain ⟨A, hA, hAdim, hne, hdim⟩ := exists_partner_top_cell h𝒯E h𝒮E hepos C.2.1 C.2.2
      let A' : TopCell 𝒮E e := ⟨A, hA, hAdim⟩
      have hne' : (A'.1 ∩ C.1).Nonempty := inter_comm C.1 A'.1 ▸ hne
      have hdim' : affineDim (A'.1 ∩ C.1) = e := inter_comm C.1 A'.1 ▸ hdim
      let R : TopCell ℛE e := ⟨A'.1 ∩ C.1,
        hℛE_ref ▸ mem_subdivisionRefinement_iff.mpr ⟨⟨A'.1, A'.2.1, C.1, C.2.1, rfl⟩, hne'⟩, hdim'⟩
      obtain ⟨-, hTC⟩ := topBipartite_uniq_pair h𝒮E h𝒯E (edgeS R) A' (edgeT R) C
        (hR_adj R).1 (hR_adj R).2 (hR_eq R)
      exact ⟨R, (hTC ▸ (hR_adj R).symm).reachable⟩
  refine @SimpleGraph.Connected.mk _ _ (fun u v ↦ ?_) ⟨Sum.inl (edgeS hconnR.nonempty.some)⟩
  obtain ⟨Ru, hu⟩ := hreach_v u
  obtain ⟨Rv, hv⟩ := hreach_v v
  exact (hu.trans (hreach_rep Ru Rv)).trans hv.symm

private lemma card_restrict_top_le {Q E₀ : Set E} {𝒮 𝒯 : Finset (Set E)}
    (hQ : IsPolytope Q) (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hTrans : AreTransverseSubdivisions Q 𝒮 𝒯) (hE : IsFace Q E₀) (hEne : E₀.Nonempty) :
    ((subdivisionRestrict 𝒮 E₀).filter (fun A ↦ affineDim A = affineDim E₀)).card +
      ((subdivisionRestrict 𝒯 E₀).filter (fun C ↦ affineDim C = affineDim E₀)).card ≤
    ((subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀).filter
      (fun R ↦ affineDim R = affineDim E₀)).card + 1 := by
  classical
  rcases Nat.eq_zero_or_pos (affineDim E₀) with he0 | hepos
  · rw [show (subdivisionRestrict 𝒮 E₀).filter (fun A ↦ affineDim A = affineDim E₀) = {E₀} by
        simpa [he0] using filter_affineDim_zero_eq_singleton hEne he0 (h𝒮.restrict hE),
      show (subdivisionRestrict 𝒯 E₀).filter (fun C ↦ affineDim C = affineDim E₀) = {E₀} by
        simpa [he0] using filter_affineDim_zero_eq_singleton hEne he0 (h𝒯.restrict hE),
      show (subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀).filter
          (fun R ↦ affineDim R = affineDim E₀) = {E₀} by
        simpa [he0] using
          filter_affineDim_zero_eq_singleton hEne he0 ((h𝒮.refinement h𝒯).restrict hE)]
    norm_num
  · have hGconn := topBipartite_connected hQ h𝒮 h𝒯 hTrans hE hEne hepos
    have hedge_bij := topBipartiteEdgeToVR_bijective (h𝒮.restrict hE) (h𝒯.restrict hE)
      (subdivisionRestrict_refinement h𝒮 h𝒯 hE)
    have hcard_le := hGconn.card_vert_le_card_edgeSet_add_one
    let eS : TopCell (subdivisionRestrict 𝒮 E₀) (affineDim E₀) ≃
        ↥((subdivisionRestrict 𝒮 E₀).filter fun A ↦ affineDim A = affineDim E₀) :=
      { toFun := fun A ↦ ⟨A.1, Finset.mem_filter.mpr A.2⟩
        invFun := fun A ↦ ⟨A.1, Finset.mem_filter.mp A.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eT : TopCell (subdivisionRestrict 𝒯 E₀) (affineDim E₀) ≃
        ↥((subdivisionRestrict 𝒯 E₀).filter fun C ↦ affineDim C = affineDim E₀) :=
      { toFun := fun C ↦ ⟨C.1, Finset.mem_filter.mpr C.2⟩
        invFun := fun C ↦ ⟨C.1, Finset.mem_filter.mp C.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    let eR : TopCell (subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀) (affineDim E₀) ≃
        ↥((subdivisionRestrict (subdivisionRefinement 𝒮 𝒯) E₀).filter
          fun R ↦ affineDim R = affineDim E₀) :=
      { toFun := fun R ↦ ⟨R.1, Finset.mem_filter.mpr R.2⟩
        invFun := fun R ↦ ⟨R.1, Finset.mem_filter.mp R.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr (Equiv.ofBijective _ hedge_bij), Nat.card_congr eR,
      Nat.card_congr (eS.sumCongr eT), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at hcard_le
    exact hcard_le

end Helpers

/-! ### Main subdivision face-number inequality -/

section Inequality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Transverse subdivision face-number inequality**: if polyhedral subdivisions `𝒮` and `𝒯` of a
convex polytope `Q` are transverse relative to the faces of `Q`, then for every dimension `k`,
`subdivisionFaceCount 𝒮 k + subdivisionFaceCount 𝒯 k ≤
  subdivisionFaceCount (subdivisionRefinement 𝒮 𝒯) k + faceCount Q k`. -/
theorem subdivisionFaceCount_add_le_of_areTransverseSubdivisions {Q : Set E} (hQ : IsPolytope Q)
    {𝒮 𝒯 : Finset (Set E)} (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hTrans : AreTransverseSubdivisions Q 𝒮 𝒯) (k : ℕ) :
    subdivisionFaceCount 𝒮 k + subdivisionFaceCount 𝒯 k ≤
      subdivisionFaceCount (subdivisionRefinement 𝒮 𝒯) k + faceCount Q k := by
  classical
  set ℛ := subdivisionRefinement 𝒮 𝒯
  have hℛ := h𝒮.refinement h𝒯
  have hsum_carrier (𝒴 : Finset (Set E)) (h𝒴 : IsPolyhedralSubdivision Q 𝒴) :
      subdivisionFaceCount 𝒴 k = ∑ F ∈ hQ.nonemptyFacesFinset,
        (𝒴.filter fun C ↦ faceCarrier Q C = F ∧ affineDim C = k).card := by
    have hpoly := congrArg (fun p : ℤ[X] ↦ p.coeff k) (subdivisionFacePoly_eq_sum_carriers hQ h𝒴)
    rw [coeff_subdivisionFacePoly] at hpoly
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hpoly
    have hterm : ∀ F ∈ hQ.nonemptyFacesFinset,
        (∑ C ∈ 𝒴.filter (fun C ↦ faceCarrier Q C = F),
          if k = affineDim C then (1 : ℤ) else 0) =
        ((𝒴.filter (fun C ↦ faceCarrier Q C = F ∧ affineDim C = k)).card : ℤ) := by
      intro F _
      rw [Finset.sum_boole, Finset.filter_filter]
      congr 2; ext C; simp [eq_comm]
    rw [Finset.sum_congr rfl hterm] at hpoly
    exact_mod_cast hpoly
  have hQsum : faceCount Q k =
      ∑ F ∈ hQ.nonemptyFacesFinset, (if affineDim F = k then (1 : ℕ) else 0) := by
    apply Nat.cast_injective (R := ℤ)
    have hpoly := congrArg (fun p : ℤ[X] ↦ p.coeff k) (facePoly_eq_sum_nonemptyFaces hQ)
    rw [coeff_facePoly] at hpoly
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow] at hpoly
    rw [hpoly, Nat.cast_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    rcases eq_or_ne (affineDim F) k with hk | hk
    · simp only [hk, ↓reduceIte, Nat.cast_one]
    · simp only [hk, ne_comm.mp hk, ↓reduceIte, Nat.cast_zero]
  rw [hsum_carrier 𝒮 h𝒮, hsum_carrier 𝒯 h𝒯, hsum_carrier ℛ hℛ, hQsum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun F hF ↦ ?_
  obtain ⟨hFface, hFne⟩ := hQ.mem_nonemptyFacesFinset_iff.mp hF
  rcases lt_trichotomy (affineDim F) k with hlt | heq | hgt
  · have hzero (𝒴 : Finset (Set E)) (h𝒴 : IsPolyhedralSubdivision Q 𝒴) :
        (𝒴.filter fun C ↦ faceCarrier Q C = F ∧ affineDim C = k).card = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro C hC ⟨hcar, hdim⟩
      have hCsubF : C ⊆ F := hcar ▸ subset_faceCarrier Q C
      have := affineDim_mono hCsubF
      omega
    rw [hzero 𝒮 h𝒮, hzero 𝒯 h𝒯, zero_add]
    exact Nat.zero_le _
  · subst heq
    have hite : (if affineDim F = affineDim F then (1 : ℕ) else 0) = 1 := by simp
    rw [hite,
      filter_carrier_top_eq_restrict hQ h𝒮 hFface,
      filter_carrier_top_eq_restrict hQ h𝒯 hFface,
      filter_carrier_top_eq_restrict hQ hℛ hFface]
    exact card_restrict_top_le hQ h𝒮 h𝒯 hTrans hFface hFne
  · exact (card_carrier_lt_le hQ h𝒮 h𝒯 hTrans hFface hFne hgt).trans (Nat.le_add_right _ _)

/-- Coefficientwise polynomial form of
`Convex.subdivisionFaceCount_add_le_of_areTransverseSubdivisions`. -/
theorem coeff_subdivisionFacePoly_add_le_of_areTransverseSubdivisions {Q : Set E}
    (hQ : IsPolytope Q) {𝒮 𝒯 : Finset (Set E)}
    (h𝒮 : IsPolyhedralSubdivision Q 𝒮) (h𝒯 : IsPolyhedralSubdivision Q 𝒯)
    (hTrans : AreTransverseSubdivisions Q 𝒮 𝒯) (k : ℕ) :
    (subdivisionFacePoly 𝒮 + subdivisionFacePoly 𝒯).coeff k ≤
      (subdivisionFacePoly (subdivisionRefinement 𝒮 𝒯) + facePoly Q).coeff k := by
  simp only [Polynomial.coeff_add, coeff_subdivisionFacePoly, coeff_facePoly]
  exact_mod_cast subdivisionFaceCount_add_le_of_areTransverseSubdivisions hQ h𝒮 h𝒯 hTrans k

end Inequality

/-! ### Positive and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Positive witness on `Fin 2 → ℝ`: the trivial face subdivision and diagonal split of `[0, 1]²`
are relatively transverse and satisfy the nontrivial 2-cell subdivision face-number inequality. -/
theorem exists_areTransverseSubdivisions_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒮 𝒯 : Finset (Set (Fin 2 → ℝ))),
      IsPolytope Q ∧ IsPolyhedralSubdivision Q 𝒮 ∧ IsPolyhedralSubdivision Q 𝒯 ∧
        AreTransverseSubdivisions Q 𝒮 𝒯 ∧
        subdivisionFaceCount 𝒮 2 + subdivisionFaceCount 𝒯 2 ≤
          subdivisionFaceCount (subdivisionRefinement 𝒮 𝒯) 2 + faceCount Q 2 := by
  obtain ⟨Q, 𝒯, hQ, h𝒯, -⟩ := exists_isPolyhedralSubdivision_fin_two
  have h𝒮 := isPolyhedralSubdivision_nonemptyFacesFinset hQ
  have hTrans := areTransverseSubdivisions_nonemptyFacesFinset_left hQ h𝒯
  exact ⟨Q, hQ.nonemptyFacesFinset, 𝒯, hQ, h𝒮, h𝒯, hTrans,
    subdivisionFaceCount_add_le_of_areTransverseSubdivisions hQ h𝒮 h𝒯 hTrans 2⟩

/-- Sharpness witness on `Fin 2 → ℝ`: dropping the transversality hypothesis allows
`subdivisionFaceCount 𝒮 2 + subdivisionFaceCount 𝒯 2 >
  subdivisionFaceCount (subdivisionRefinement 𝒮 𝒯) 2 + faceCount Q 2`,
attained with `𝒮 = 𝒯` on the two-triangle diagonal split of `[0, 1]²`. -/
theorem exists_subdivisionFaceCount_gt_fin_two :
    ∃ (Q : Set (Fin 2 → ℝ)) (𝒮 𝒯 : Finset (Set (Fin 2 → ℝ))),
      IsPolytope Q ∧ IsPolyhedralSubdivision Q 𝒮 ∧ IsPolyhedralSubdivision Q 𝒯 ∧
        subdivisionFaceCount (subdivisionRefinement 𝒮 𝒯) 2 + faceCount Q 2 <
          subdivisionFaceCount 𝒮 2 + subdivisionFaceCount 𝒯 2 := by
  obtain ⟨Q, 𝒴, hQ, h𝒴, h2⟩ := exists_isPolyhedralSubdivision_fin_two
  have hQne : Q.Nonempty := by
    rw [subdivisionFaceCount_def] at h2
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < (𝒴.filter fun C ↦ affineDim C = 2).card)
    exact (h𝒴.nonempty_of_mem (Finset.mem_filter.mp hC).1).mono
      (h𝒴.subset_of_mem (Finset.mem_filter.mp hC).1)
  have hQdim : affineDim Q = 2 := by
    rw [subdivisionFaceCount_def] at h2
    obtain ⟨C, hC⟩ := Finset.card_pos.mp (by omega : 0 < (𝒴.filter fun C ↦ affineDim C = 2).card)
    have hCdim : affineDim C = 2 := (Finset.mem_filter.mp hC).2
    have hle1 : 2 ≤ affineDim Q :=
      (le_of_eq hCdim.symm).trans (affineDim_mono (h𝒴.subset_of_mem (Finset.mem_filter.mp hC).1))
    have hle2 : affineDim Q ≤ 2 := by
      simpa [affineDim_def] using Submodule.finrank_le (vectorSpan ℝ Q)
    omega
  have hfc1 : faceCount Q 2 = 1 :=
    (congrArg (faceCount Q) hQdim.symm).trans (faceCount_affineDim_eq_one hQ.convex hQne)
  refine ⟨Q, 𝒴, 𝒴, hQ, h𝒴, h𝒴, ?_⟩
  rw [subdivisionRefinement_self h𝒴, hfc1]
  omega

end Witnesses

end Convex
