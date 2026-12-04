/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.Convex.Polytope.BinaryProjection

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Subspace Projection, the Kupavskii–Weltge Bound, and Simplex Dual Coordinates

This module completes the orthogonal subspace-projection fiber analysis on `U₀ = span A₀`, proves
the Kupavskii–Weltge cardinality bound, and establishes the simplex dual-evaluation
characterization needed for stability analysis (A. Kupavskii and S. Weltge,
*J. Combin. Theory Ser. B* **156** (2022), 18–30; A. Kupavskii and D. Tsarev, *European J. Combin.*
**135** (2026), 104376):

1. **Subspace projection and orthogonal fiber bound** (`Convex.projectedPair_in_span_sliceZero`,
   `Convex.card_image_orthLineProj_le`): under a face-dimension-maximizing pivot `b_d ∈ B \ {0}` of
   an inclusion-maximal spanning binary scalar product pair `(A, B)` with reference element
   `a₁_ref ∈ A₁(b_d)`, projecting `orthLineProj b_d` images orthogonally onto `U₀ = span A₀` yields
   a spanning binary pair `(A₀, Y)` in `U₀` whose fibers have size at most `2 ^ (d - 1 - dim U₀)`.
2. **Kupavskii–Weltge bound**
   (`Convex.IsInnerBinaryScalarProductPair.card_mul_le_succ_finrank_two_pow`): strong induction on
   `Module.finrank ℝ E` proves `A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E`
   for all finite-dimensional real inner product spaces.
3. **Simplex cardinality and dual evaluation equivalence**
   (`Convex.finrank_add_one_le_card_of_span_eq`,
   `Convex.exists_dualEvalEquiv_of_card_eq_finrank_succ`,
   `Convex.two_pow_finrank_le_card_of_dual_closed`): any finite spanning subset `W ⊆ V` containing
   `0` has size at least `dim V + 1`, and equality `|W| = dim V + 1` induces an inner-product
   evaluation isomorphism `V ≃ₗ[ℝ] (↥(W.erase 0) → ℝ)` realizing all `{0, 1}` dual patterns.

## Main declarations

- `Convex.starProjection_span_sliceZero_orthLineProj`,
  `Convex.projectedPair_in_span_sliceZero`, `Convex.card_image_orthLineProj_le`.
- `Convex.IsInnerBinaryScalarProductPair.card_mul_le_succ_finrank_two_pow`.
- `Convex.finrank_add_one_le_card_of_span_eq`,
  `Convex.exists_dualEvalEquiv_of_card_eq_finrank_succ`,
  `Convex.two_pow_finrank_le_card_of_dual_closed`.
-/

public section

open scoped RealInnerProductSpace

namespace Convex

/-! ### 1. Projected pair on `span A₀` and orthogonal fiber bound -/

section SubspaceProjection

/-- Orthogonal projection onto `U₀ = span(A₀(b_d))` absorbs `orthLineProj b_d` since `U₀ ⊥ b_d`. -/
theorem starProjection_span_sliceZero_orthLineProj {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (A : Finset E) (b_d x : E) :
    (Submodule.span ℝ (binarySliceZero A b_d : Set E)).starProjection (orthLineProj b_d x) =
      (Submodule.span ℝ (binarySliceZero A b_d : Set E)).starProjection x := by
  let U₀ : Submodule ℝ E := Submodule.span ℝ (binarySliceZero A b_d : Set E)
  have htau_bd : U₀.starProjection b_d = 0 := by
    refine U₀.eq_starProjection_of_mem_orthogonal U₀.zero_mem ?_
    rw [sub_zero, Submodule.mem_orthogonal']
    intro v hv
    rw [real_inner_comm]
    induction hv using Submodule.span_induction with
    | mem a ha => exact (mem_binarySliceZero.mp ha).2
    | zero => exact inner_zero_left b_d
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  rw [orthLineProj_apply, map_sub, map_smul, htau_bd, smul_zero, sub_zero]

/-- Projecting `(B̂.image (orthLineProj b_d))` orthogonally onto `U₀ = span A₀` forms a spanning
inner binary scalar product pair `(A₀, τ(π(B̂)))` in `U₀` containing `0` in both sets. -/
theorem projectedPair_in_span_sliceZero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E))
    (h0A : (0 : E) ∈ A) (h0B : (0 : E) ∈ B) (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d) :
    let A₀ := binarySliceZero A b_d
    let A₁ := binarySliceOne A b_d
    let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
    let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
    let Y := (B_hat.image (orthLineProj b_d)).image U₀.starProjection
    (A₀ : Set E) ⊆ U₀ ∧ (Y : Set E) ⊆ U₀ ∧
      Submodule.span ℝ (A₀ : Set E) = U₀ ∧
      Submodule.span ℝ (Y : Set E) = U₀ ∧
      (0 : E) ∈ A₀ ∧ (0 : E) ∈ Y ∧
      IsInnerBinaryScalarProductPair ℝ (A₀ : Set E) (Y : Set E) ∧
      Module.finrank ℝ U₀ ≤ Module.finrank ℝ E - 1 := by
  intro A₀ A₁ B_hat U₀ Y
  have hspec := signedFlipFinset_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  have hA₀_sub : (A₀ : Set E) ⊆ U₀ := Submodule.subset_span
  have hY_sub : (Y : Set E) ⊆ U₀ := by
    intro y hy
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    exact U₀.starProjection_apply_mem u
  have h0_A₀ : (0 : E) ∈ A₀ := mem_binarySliceZero.mpr ⟨h0A, inner_zero_left b_d⟩
  have h0_Y : (0 : E) ∈ Y := Finset.mem_image.mpr
    ⟨0, Finset.mem_image.mpr ⟨0, hspec.2.2.1, map_zero _⟩, map_zero _⟩
  have hU₀_orth_bd : ∀ v ∈ U₀, ⟪v, b_d⟫ = 0 := fun v hv ↦ by
    induction hv using Submodule.span_induction with
    | mem a ha => exact (mem_binarySliceZero.mp ha).2
    | zero => exact inner_zero_left b_d
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [real_inner_smul_left, hu, mul_zero]
  have hspan_Y : Submodule.span ℝ (Y : Set E) = U₀ := by
    refine le_antisymm (Submodule.span_le.mpr hY_sub) fun v hv ↦ ?_
    have hv_map : v ∈ Submodule.map (U₀.starProjection : E →ₗ[ℝ] E)
        (Submodule.span ℝ (B_hat : Set E)) := by
      rw [hspec.2.1]
      exact ⟨v, trivial, U₀.eq_starProjection_of_mem_orthogonal hv (by simp)⟩
    rw [Submodule.map_span] at hv_map
    refine Submodule.span_mono ?_ hv_map
    rintro _ ⟨x, hx, rfl⟩
    change U₀.starProjection x ∈ (Y : Set E)
    rw [← starProjection_span_sliceZero_orthLineProj A b_d x]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_image_of_mem _ hx))
  have hpair_Y : IsInnerBinaryScalarProductPair ℝ (A₀ : Set E) (Y : Set E) := by
    rw [isInnerBinaryScalarProductPair_iff]
    intro a ha y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have hproj1 : ⟪a, U₀.starProjection (orthLineProj b_d x)⟫ = ⟪a, orthLineProj b_d x⟫ := by
      have h0 := U₀.starProjection_inner_eq_zero (orthLineProj b_d x) a (hA₀_sub ha)
      rw [inner_sub_left, real_inner_comm a (orthLineProj b_d x),
        real_inner_comm a (U₀.starProjection (orthLineProj b_d x))] at h0
      linarith
    rw [hproj1, inner_orthLineProj_of_orth (mem_binarySliceZero.mp ha).2]
    exact hspec.2.2.2.2.2.2.1 a ha x hx
  let U : Submodule ℝ E := (Submodule.span ℝ ({b_d} : Set E))ᗮ
  have hU₀_le_U : U₀ ≤ U := fun v hv ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact hU₀_orth_bd v hv
  have hU_dim : Module.finrank ℝ U = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({b_d} : Set E))
    rw [finrank_span_singleton hbd_ne] at hsum
    change 1 + Module.finrank ℝ U = Module.finrank ℝ E at hsum
    omega
  exact ⟨hA₀_sub, hY_sub, rfl, hspan_Y, h0_A₀, h0_Y, hpair_Y,
    (Submodule.finrank_mono hU₀_le_U).trans_eq hU_dim⟩

private lemma contradiction_of_opposite_fiber_elem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {A B : Finset E}
    {b_d a₁_ref a_z a₁_star b₁ b₂ : E}
    (hmax : IsMaximalInnerBinaryPair ℝ (A : Set E) (B : Set E))
    (hbdB : b_d ∈ B) (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d)
    (ha_z : a_z ∈ binarySliceZero A b_d)
    (ha₁_star : a₁_star ∈ binarySliceOne A b_d)
    (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (hA₀_eq : ∀ a ∈ binarySliceZero A b_d, ⟪a, b₁⟫ = ⟪a, b₂⟫)
    (haz_ne : ⟪a_z, b₁⟫ ≠ 0)
    (hA₁_opp : ∀ a₁ ∈ binarySliceOne A b_d, ⟪a₁ - a₁_ref, b₁⟫ = -⟪a₁ - a₁_ref, b₂⟫)
    (hstar1 : ⟪a₁_star - a₁_ref, b₁⟫ = 1)
    (hphi_opt : ∀ b ∈ B, b ≠ 0 →
      max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A b : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A b : Set E))) ≤
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A b_d : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A b_d : Set E)))) :
    False := by
  have hpair := hmax.isInnerBinaryScalarProductPair ℝ
  have hmax_iff := (isMaximalInnerBinaryPair_iff ℝ).mp hmax
  have href_A : a₁_ref ∈ A := (mem_binarySliceOne.mp ha₁_ref).1
  have hstar_A : a₁_star ∈ A := (mem_binarySliceOne.mp ha₁_star).1
  have href_b₁ : ⟪a₁_ref, b₁⟫ = 0 := by
    have h1 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_star hstar_A b₁ hb₁
    have h2 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A b₁ hb₁
    rw [inner_sub_left] at hstar1
    rcases h1 with h0 | h1' <;> rcases h2 with h0' | h1'' <;> linarith
  have hstar_b₁ : ⟪a₁_star, b₁⟫ = 1 := by
    rw [inner_sub_left, href_b₁, sub_zero] at hstar1; exact hstar1
  have href_b₂ : ⟪a₁_ref, b₂⟫ = 1 := by
    have hm1 : ⟪a₁_star - a₁_ref, b₂⟫ = -1 := by
      have := hA₁_opp a₁_star ha₁_star; linarith
    have h1 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_star hstar_A b₂ hb₂
    have h2 := (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A b₂ hb₂
    rw [inner_sub_left] at hm1
    rcases h1 with h0 | h1' <;> rcases h2 with h0' | h1'' <;> linarith
  have hsum_A₁ : ∀ a₁ ∈ binarySliceOne A b_d, ⟪a₁, b₂⟫ = 1 - ⟪a₁, b₁⟫ := fun a₁ ha₁ ↦ by
    have hop := hA₁_opp a₁ ha₁
    rw [inner_sub_left, inner_sub_left, href_b₁, href_b₂] at hop
    linarith
  have hbd_bin : ∀ a ∈ A, ⟪a, b_d⟫ = 0 ∨ ⟪a, b_d⟫ = 1 :=
    fun a ha ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b_d hbdB
  let b_star : E := (2⁻¹ : ℝ) • (b₁ - b₂ + b_d)
  have hb_star_A₀ : ∀ a ∈ binarySliceZero A b_d, ⟪a, b_star⟫ = 0 := fun a ha ↦ by
    dsimp only [b_star]
    rw [real_inner_smul_right, inner_add_right, inner_sub_right, hA₀_eq a ha,
      (mem_binarySliceZero.mp ha).2]
    ring
  have hb_star_A₁ : ∀ a₁ ∈ binarySliceOne A b_d, ⟪a₁, b_star⟫ = ⟪a₁, b₁⟫ := fun a₁ ha₁ ↦ by
    dsimp only [b_star]
    rw [real_inner_smul_right, inner_add_right, inner_sub_right, hsum_A₁ a₁ ha₁,
      (mem_binarySliceOne.mp ha₁).2]
    ring
  have hb_star_B : b_star ∈ B := (hmax_iff.2 b_star).mpr fun a ha ↦ by
    rcases hbd_bin a ha with h0 | h1
    · rw [hb_star_A₀ a (mem_binarySliceZero.mpr ⟨ha, h0⟩)]; exact Or.inl rfl
    · rw [hb_star_A₁ a (mem_binarySliceOne.mpr ⟨ha, h1⟩)]
      exact (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b₁ hb₁
  have hb_star_ne : b_star ≠ 0 := fun h0 ↦ by
    have h := hb_star_A₁ a₁_star ha₁_star
    rw [h0, inner_zero_right, hstar_b₁] at h
    exact one_ne_zero h.symm
  have hsub_star : insert a₁_ref (binarySliceZero A b_d : Set E) ⊆
      (binarySliceZero A b_star : Set E) := by
    intro x hx
    rw [Finset.mem_coe, mem_binarySliceZero]
    rcases Set.mem_insert_iff.mp hx with hxref | hx0
    · rw [hxref]
      exact ⟨href_A, (hb_star_A₁ a₁_ref ha₁_ref).trans href_b₁⟩
    · exact ⟨(mem_binarySliceZero.mp hx0).1, hb_star_A₀ x hx0⟩
  have h0A : (0 : E) ∈ A := hmax.zero_mem_left
  have hA₀_ne : (binarySliceZero A b_d : Set E).Nonempty :=
    ⟨0, mem_binarySliceZero.mpr ⟨h0A, inner_zero_left b_d⟩⟩
  have hdim_star : Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A b_d : Set E)) + 1 ≤
      Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A b_star : Set E)) :=
    (finrank_vectorSpan_insert_gt_of_inner_ne hA₀_ne
      (fun x hx ↦ (mem_binarySliceZero.mp hx).2)
      (by rw [(mem_binarySliceOne.mp ha₁_ref).2]; exact one_ne_zero)).trans
      (Submodule.finrank_mono (vectorSpan_mono ℝ hsub_star))
  let b_new : E := (2⁻¹ : ℝ) • (b₁ + b₂ - b_d)
  have hb_new_A₀ : ∀ a ∈ binarySliceZero A b_d, ⟪a, b_new⟫ = ⟪a, b₁⟫ := fun a ha ↦ by
    dsimp only [b_new]
    rw [real_inner_smul_right, inner_sub_right, inner_add_right, ← hA₀_eq a ha,
      (mem_binarySliceZero.mp ha).2]
    ring
  have hb_new_A₁ : ∀ a₁ ∈ binarySliceOne A b_d, ⟪a₁, b_new⟫ = 0 := fun a₁ ha₁ ↦ by
    dsimp only [b_new]
    rw [real_inner_smul_right, inner_sub_right, inner_add_right, hsum_A₁ a₁ ha₁,
      (mem_binarySliceOne.mp ha₁).2]
    ring
  have hb_new_B : b_new ∈ B := (hmax_iff.2 b_new).mpr fun a ha ↦ by
    rcases hbd_bin a ha with h0 | h1
    · rw [hb_new_A₀ a (mem_binarySliceZero.mpr ⟨ha, h0⟩)]
      exact (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b₁ hb₁
    · rw [hb_new_A₁ a (mem_binarySliceOne.mpr ⟨ha, h1⟩)]; exact Or.inl rfl
  have hb_new_ne : b_new ≠ 0 := fun h0 ↦ haz_ne (by
    have h := hb_new_A₀ a_z ha_z
    rw [h0, inner_zero_right] at h
    exact h.symm)
  have hsub_new : insert (0 : E) (binarySliceOne A b_d : Set E) ⊆
      (binarySliceZero A b_new : Set E) := by
    intro x hx
    rw [Finset.mem_coe, mem_binarySliceZero]
    rcases Set.mem_insert_iff.mp hx with rfl | hx1
    · exact ⟨h0A, inner_zero_left b_new⟩
    · exact ⟨(mem_binarySliceOne.mp hx1).1, hb_new_A₁ x hx1⟩
  have hdim_new : Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A b_d : Set E)) + 1 ≤
      Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A b_new : Set E)) :=
    (finrank_vectorSpan_insert_gt_of_inner_ne ⟨a₁_ref, ha₁_ref⟩
      (fun x hx ↦ (mem_binarySliceOne.mp hx).2)
      (by rw [inner_zero_left]; exact zero_ne_one)).trans
      (Submodule.finrank_mono (vectorSpan_mono ℝ hsub_new))
  have hopt_star := hphi_opt b_star hb_star_B hb_star_ne
  have hopt_new := hphi_opt b_new hb_new_B hb_new_ne
  omega

/-- Orthogonal fiber bound for the signed-flip projection: if `(A, B)` is an inclusion-maximal
spanning binary scalar product pair, `b_d ∈ B \ {0}` maximizes `max(dim A₀(b), dim A₁(b))` over
`B \ {0}`, and `a₁_ref ∈ A₁(b_d)`, then every fiber of `U₀.starProjection` on
`(orthLineProj b_d) '' B̂` has size at most `2 ^ (d - 1 - dim U₀)`, and consequently
`|π(B̂)| ≤ 2 ^ (d - 1 - dim U₀) * |τ(π(B̂))|`. -/
theorem card_image_orthLineProj_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [DecidableEq E] {A B : Finset E} {b_d a₁_ref : E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hmax : IsMaximalInnerBinaryPair ℝ (A : Set E) (B : Set E))
    (hbdB : b_d ∈ B) (hbd_ne : b_d ≠ 0)
    (ha₁_ref : a₁_ref ∈ binarySliceOne A b_d)
    (hphi_opt : ∀ b ∈ B, b ≠ 0 →
      max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A b : Set E)))
          (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A b : Set E))) ≤
        max (Module.finrank ℝ (vectorSpan ℝ (binarySliceZero A b_d : Set E)))
            (Module.finrank ℝ (vectorSpan ℝ (binarySliceOne A b_d : Set E)))) :
    let A₀ := binarySliceZero A b_d
    let A₁ := binarySliceOne A b_d
    let B_hat := signedFlipFinset A₀ A₁ B a₁_ref
    let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
    let P := B_hat.image (orthLineProj b_d)
    let Y := P.image U₀.starProjection
    (∀ z ∈ Y, (P.filter fun u ↦ U₀.starProjection u = z).card ≤
      2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀)) ∧
      P.card ≤ 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) * Y.card := by
  intro A₀ A₁ B_hat U₀ P Y
  have hpair := hmax.isInnerBinaryScalarProductPair ℝ
  have h0B : (0 : E) ∈ B := hmax.zero_mem_right
  have hspec := signedFlipFinset_spec hspanA hspanB hpair h0B hbdB hbd_ne ha₁_ref
  let U : Submodule ℝ E := (Submodule.span ℝ ({b_d} : Set E))ᗮ
  have hU₀_le_U : U₀ ≤ U := by
    rw [Submodule.span_le]
    intro a ha
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
    exact (mem_binarySliceZero.mp ha).2
  have hU_dim : Module.finrank ℝ U = Module.finrank ℝ E - 1 := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({b_d} : Set E))
    rw [finrank_span_singleton hbd_ne] at hsum
    change 1 + Module.finrank ℝ U = Module.finrank ℝ E at hsum
    omega
  have hW_dim : Module.finrank ℝ (U₀ᗮ ⊓ U : Submodule ℝ E) =
      Module.finrank ℝ E - 1 - Module.finrank ℝ U₀ := by
    have hsum := Submodule.finrank_add_inf_finrank_orthogonal hU₀_le_U
    rw [hU_dim] at hsum
    omega
  let S : Finset E := A₁.image fun a₁ ↦ a₁ - a₁_ref
  have hS_orth_bd : ∀ s ∈ S, ⟪s, b_d⟫ = 0 := by
    intro s hs
    obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hs
    rw [inner_sub_left, (mem_binarySliceOne.mp ha₁).2, (mem_binarySliceOne.mp ha₁_ref).2, sub_self]
  have hspan_U₀_S : U₀ ⊔ Submodule.span ℝ (S : Set E) = U := by
    refine le_antisymm (sup_le hU₀_le_U ?_) fun u hu ↦ ?_
    · rw [Submodule.span_le]
      intro s hs
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      exact hS_orth_bd s hs
    · have htop : (U₀ ⊔ Submodule.span ℝ (S : Set E)) ⊔
          Submodule.span ℝ ({a₁_ref} : Set E) = ⊤ := by
        rw [eq_top_iff, ← hspanA, Submodule.span_le]
        intro a ha
        rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a ha b_d hbdB with h0 | h1
        · exact Submodule.mem_sup_left (Submodule.mem_sup_left
            (Submodule.subset_span (mem_binarySliceZero.mpr ⟨ha, h0⟩)))
        · have hs : a - a₁_ref ∈ S :=
            Finset.mem_image_of_mem _ (mem_binarySliceOne.mpr ⟨ha, h1⟩)
          rw [show a = (a - a₁_ref) + a₁_ref by abel]
          exact Submodule.add_mem _
            (Submodule.mem_sup_left (Submodule.mem_sup_right (Submodule.subset_span hs)))
            (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton a₁_ref)))
      have hu_top : u ∈ (U₀ ⊔ Submodule.span ℝ (S : Set E)) ⊔
          Submodule.span ℝ ({a₁_ref} : Set E) := htop ▸ trivial
      obtain ⟨w, hw, q, hq, rfl⟩ := Submodule.mem_sup.mp hu_top
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq
      have hw_U : w ∈ U := (sup_le hU₀_le_U (Submodule.span_le.mpr fun s hs ↦
        Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (hS_orth_bd s hs))) hw
      have hu_bd : ⟪w + c • a₁_ref, b_d⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hu
      have hw_bd : ⟪w, b_d⟫ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_left.mp hw_U
      rw [inner_add_left, hw_bd, zero_add, real_inner_smul_left,
        (mem_binarySliceOne.mp ha₁_ref).2, mul_one] at hu_bd
      rw [hu_bd, zero_smul, add_zero]
      exact hw
  have hfiber_bound : ∀ z ∈ Y, (P.filter fun u ↦ U₀.starProjection u = z).card ≤
      2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) := by
    intro z _
    let Fz := P.filter fun u ↦ U₀.starProjection u = z
    have hFz_dir : vectorSpan ℝ (Fz : Set E) ≤ U₀ᗮ ⊓ U := by
      rw [vectorSpan_def, Submodule.span_le]
      rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
      dsimp only
      rw [vsub_eq_sub]
      obtain ⟨hu₁P, htau₁⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu₁)
      obtain ⟨hu₂P, htau₂⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hu₂)
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp hu₁P
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp hu₂P
      refine ⟨?_, ?_⟩
      · have htau0 : U₀.starProjection (orthLineProj b_d x₁ - orthLineProj b_d x₂) = 0 := by
          rw [map_sub, htau₁, htau₂, sub_self]
        have hmem := U₀.sub_starProjection_mem_orthogonal
          (orthLineProj b_d x₁ - orthLineProj b_d x₂)
        rwa [htau0, sub_zero] at hmem
      · change _ ∈ (Submodule.span ℝ ({b_d} : Set E))ᗮ
        rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_sub_left,
          inner_orthLineProj_right hbd_ne, inner_orthLineProj_right hbd_ne, sub_self]
    have hFz_dim : Module.finrank ℝ (vectorSpan ℝ (Fz : Set E)) ≤
        Module.finrank ℝ E - 1 - Module.finrank ℝ U₀ :=
      (Submodule.finrank_mono hFz_dir).trans_eq hW_dim
    have hFz_bin : ∀ u ∈ Fz, (∀ s ∈ S, ⟪s, u⟫ = 0 ∨ ⟪s, u⟫ = 1) ∨
        (∀ s ∈ S, ⟪s, u⟫ = 0 ∨ ⟪s, u⟫ = -1) := by
      intro u hu
      obtain ⟨huP, _⟩ := Finset.mem_filter.mp hu
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp huP
      have href_A : a₁_ref ∈ A := (mem_binarySliceOne.mp ha₁_ref).1
      rcases hspec.2.2.2.2.1 x hx with hxB | hnxB
      · rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A x hxB with h0 | h1
        · left
          intro s hs
          obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hs
          rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs), inner_sub_left, h0, sub_zero]
          exact (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁
            (mem_binarySliceOne.mp ha₁).1 x hxB
        · right
          intro s hs
          obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hs
          rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs), inner_sub_left, h1]
          rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁
              (mem_binarySliceOne.mp ha₁).1 x hxB with hs0 | hs1
          · right; linarith
          · left; linarith
      · rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁_ref href_A (-x) hnxB with h0 | h1
        · right
          intro s hs
          obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hs
          have h0' : ⟪a₁_ref, x⟫ = 0 := by rw [inner_neg_right] at h0; linarith
          rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs), inner_sub_left, h0', sub_zero]
          rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁
              (mem_binarySliceOne.mp ha₁).1 (-x) hnxB with hs0 | hs1
          · left; rw [inner_neg_right] at hs0; linarith
          · right; rw [inner_neg_right] at hs1; linarith
        · left
          intro s hs
          obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hs
          have h1' : ⟪a₁_ref, x⟫ = -1 := by rw [inner_neg_right] at h1; linarith
          rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs), inner_sub_left, h1']
          rcases (isInnerBinaryScalarProductPair_iff ℝ).mp hpair a₁
              (mem_binarySliceOne.mp ha₁).1 (-x) hnxB with hs0 | hs1
          · right; rw [inner_neg_right] at hs0; linarith
          · left; rw [inner_neg_right] at hs1; linarith
    have hFz_inj : ∀ u₁ ∈ Fz, ∀ u₂ ∈ Fz, (∀ s ∈ S, ⟪s, u₁⟫ = ⟪s, u₂⟫) → u₁ = u₂ := by
      intro u₁ hu₁ u₂ hu₂ heq
      have hmem : u₁ - u₂ ∈ U₀ᗮ ⊓ U :=
        hFz_dir (vsub_mem_vectorSpan ℝ (Finset.mem_coe.mpr hu₁) (Finset.mem_coe.mpr hu₂))
      have horth_S : ∀ w ∈ Submodule.span ℝ (S : Set E), ⟪w, u₁ - u₂⟫ = 0 := fun w hw ↦ by
        induction hw using Submodule.span_induction with
        | mem s hs => rw [inner_sub_right, heq s hs, sub_self]
        | zero => exact inner_zero_left _
        | add v₁ v₂ _ _ hv₁ hv₂ => rw [inner_add_left, hv₁, hv₂, add_zero]
        | smul c v _ hv => rw [real_inner_smul_left, hv, mul_zero]
      have horth_U : ∀ w ∈ U, ⟪w, u₁ - u₂⟫ = 0 := fun w hw ↦ by
        have hw' : w ∈ U₀ ⊔ Submodule.span ℝ (S : Set E) := hspan_U₀_S.symm ▸ hw
        obtain ⟨w₀, hw₀, ws, hws, rfl⟩ := Submodule.mem_sup.mp hw'
        rw [inner_add_left, horth_S ws hws, add_zero, real_inner_comm]
        exact (Submodule.mem_orthogonal' U₀ (u₁ - u₂)).mp hmem.1 w₀ hw₀
      exact sub_eq_zero.mp (inner_self_eq_zero.mp (horth_U (u₁ - u₂) hmem.2))
    have hFz_ant : ∀ u₁ ∈ Fz, ∀ u₂ ∈ Fz, (∀ s ∈ S, ⟪s, u₁⟫ = -⟪s, u₂⟫) →
        ∀ s ∈ S, ⟪s, u₁⟫ = 0 := by
      intro u₁ hu₁ u₂ hu₂ hop s₀ hs₀
      by_contra hs₀_ne
      obtain ⟨hu₁P, htau₁⟩ := Finset.mem_filter.mp hu₁
      obtain ⟨hu₂P, htau₂⟩ := Finset.mem_filter.mp hu₂
      obtain ⟨x₁, hx₁, rfl⟩ := Finset.mem_image.mp hu₁P
      obtain ⟨x₂, hx₂, rfl⟩ := Finset.mem_image.mp hu₂P
      have htau_inner : ∀ (x : E) (a : E), a ∈ A₀ →
          ⟪a, x⟫ = ⟪a, U₀.starProjection (orthLineProj b_d x)⟫ := fun x a ha ↦ by
        have h0 := U₀.starProjection_inner_eq_zero (orthLineProj b_d x) a
          (Submodule.subset_span ha)
        rw [inner_sub_left, real_inner_comm a (orthLineProj b_d x),
          real_inner_comm a (U₀.starProjection (orthLineProj b_d x))] at h0
        rw [← inner_orthLineProj_of_orth (mem_binarySliceZero.mp ha).2]
        linarith
      by_cases hz0 : z = 0
      · have hx₁_A₀ : ∀ a ∈ A₀, ⟪a, x₁⟫ = 0 := fun a ha ↦ by
          rw [htau_inner x₁ a ha, htau₁, hz0, inner_zero_right]
        have hx₂_A₀ : ∀ a ∈ A₀, ⟪a, x₂⟫ = 0 := fun a ha ↦ by
          rw [htau_inner x₂ a ha, htau₂, hz0, inner_zero_right]
        obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hs₀
        have h1 : ⟪a₁ - a₁_ref, orthLineProj b_d x₁⟫ = 0 ∨
            ⟪a₁ - a₁_ref, orthLineProj b_d x₁⟫ = 1 := by
          rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs₀)]
          exact hspec.2.2.2.2.2.2.2.2.1 x₁ hx₁ hx₁_A₀ a₁ ha₁
        have h2 : ⟪a₁ - a₁_ref, orthLineProj b_d x₂⟫ = 0 ∨
            ⟪a₁ - a₁_ref, orthLineProj b_d x₂⟫ = 1 := by
          rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs₀)]
          exact hspec.2.2.2.2.2.2.2.2.1 x₂ hx₂ hx₂_A₀ a₁ ha₁
        have hop₀ := hop (a₁ - a₁_ref) hs₀
        rcases h1 with h0 | h1' <;> rcases h2 with h0' | h1''
        · exact hs₀_ne h0
        · linarith
        · linarith
        · linarith
      · have hex_az : ∃ a_z ∈ A₀, ⟪a_z, z⟫ ≠ 0 := by
          by_contra! hall0
          have hz_mem : z ∈ U₀ := htau₁ ▸ U₀.starProjection_apply_mem _
          have horth_z : ∀ w ∈ U₀, ⟪w, z⟫ = 0 := fun w hw ↦ by
            induction hw using Submodule.span_induction with
            | mem a ha => exact hall0 a ha
            | zero => exact inner_zero_left z
            | add v₁ v₂ _ _ hv₁ hv₂ => rw [inner_add_left, hv₁, hv₂, add_zero]
            | smul c v _ hv => rw [real_inner_smul_left, hv, mul_zero]
          exact hz0 (inner_self_eq_zero.mp (horth_z z hz_mem))
        obtain ⟨a_z, ha_z, haz_ne⟩ := hex_az
        have hx₁_B : x₁ ∈ B := hspec.2.2.2.2.2.2.2.1 x₁ hx₁
          ⟨a_z, ha_z, by rwa [htau_inner x₁ a_z ha_z, htau₁]⟩
        have hx₂_B : x₂ ∈ B := hspec.2.2.2.2.2.2.2.1 x₂ hx₂
          ⟨a_z, ha_z, by rwa [htau_inner x₂ a_z ha_z, htau₂]⟩
        have hA₀_eq : ∀ a ∈ A₀, ⟪a, x₁⟫ = ⟪a, x₂⟫ := fun a ha ↦ by
          rw [htau_inner x₁ a ha, htau₁, htau_inner x₂ a ha, htau₂]
        have haz_x₁ : ⟪a_z, x₁⟫ ≠ 0 := by rwa [htau_inner x₁ a_z ha_z, htau₁]
        have hA₁_opp : ∀ a₁ ∈ A₁, ⟪a₁ - a₁_ref, x₁⟫ = -⟪a₁ - a₁_ref, x₂⟫ := fun a₁ ha₁ ↦ by
          have hs_mem : a₁ - a₁_ref ∈ S := Finset.mem_image_of_mem _ ha₁
          have h := hop (a₁ - a₁_ref) hs_mem
          rwa [inner_orthLineProj_of_orth (hS_orth_bd _ hs_mem),
            inner_orthLineProj_of_orth (hS_orth_bd _ hs_mem)] at h
        obtain ⟨a₁_star, ha₁_star, rfl⟩ := Finset.mem_image.mp hs₀
        have hval_pm : ⟪a₁_star - a₁_ref, x₁⟫ = 1 ∨ ⟪a₁_star - a₁_ref, x₁⟫ = -1 := by
          rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs₀)] at hs₀_ne
          rcases hFz_bin (orthLineProj b_d x₁) hu₁ with hpos | hneg
          · rcases hpos (a₁_star - a₁_ref) hs₀ with h0 | h1
            · rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs₀)] at h0
              exact absurd h0 hs₀_ne
            · rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs₀)] at h1
              exact Or.inl h1
          · rcases hneg (a₁_star - a₁_ref) hs₀ with h0 | hm1
            · rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs₀)] at h0
              exact absurd h0 hs₀_ne
            · rw [inner_orthLineProj_of_orth (hS_orth_bd _ hs₀)] at hm1
              exact Or.inr hm1
        rcases hval_pm with h1 | hm1
        · exact contradiction_of_opposite_fiber_elem hmax hbdB ha₁_ref ha_z ha₁_star hx₁_B hx₂_B
            hA₀_eq haz_x₁ hA₁_opp h1 hphi_opt
        · have h1_swap : ⟪a₁_star - a₁_ref, x₂⟫ = 1 := by
            have := hA₁_opp a₁_star ha₁_star; linarith
          exact contradiction_of_opposite_fiber_elem hmax hbdB ha₁_ref ha_z ha₁_star hx₂_B hx₁_B
            (fun a ha ↦ (hA₀_eq a ha).symm)
            (by rw [← hA₀_eq a_z ha_z]; exact haz_x₁)
            (fun a₁ ha₁ ↦ by linarith [hA₁_opp a₁ ha₁]) h1_swap hphi_opt
    have hcard_Fz := card_le_two_pow_finrank_vectorSpan_of_signedInner S hFz_bin hFz_inj hFz_ant
    exact hcard_Fz.trans (Nat.pow_le_pow_right (by omega) hFz_dim)
  refine ⟨hfiber_bound, ?_⟩
  rw [Finset.card_eq_sum_card_image U₀.starProjection P]
  calc ∑ z ∈ Y, (P.filter fun u ↦ U₀.starProjection u = z).card
      ≤ ∑ _z ∈ Y, 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) :=
        Finset.sum_le_sum hfiber_bound
    _ = Y.card * 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 2 ^ (Module.finrank ℝ E - 1 - Module.finrank ℝ U₀) * Y.card := mul_comm _ _

end SubspaceProjection

/-! ### 2. Kupavskii–Weltge bound by strong induction on dimension -/

section KupavskiiWeltgeCore

private lemma kupavskiiWeltge_strong_ind :
    ∀ (d : ℕ) {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
      Module.finrank ℝ E = d →
      ∀ {A B : Finset E},
        Submodule.span ℝ (A : Set E) = ⊤ →
        Submodule.span ℝ (B : Set E) = ⊤ →
        IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E) →
        A.card * B.card ≤ (d + 1) * 2 ^ d := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro E _ _ _ hdim A B hspanA hspanB hpair
    by_cases hd2 : d ≤ 2
    · have hkw := kupavskiiWeltge_of_finrank_le_two (hdim ▸ hd2) hspanA hspanB hpair
      rwa [hdim] at hkw
    · classical
      have hd1 : 1 ≤ Module.finrank ℝ E := by omega
      obtain ⟨A', B', b_d, hsA', hsB', hmax', hmul', _, _, hbdB', hbd_ne', hcard_le', hphi_opt',
        _⟩ := exists_optimal_maximalInnerBinaryPair hd1 hspanA hspanB hpair
      have hpair' := hmax'.isInnerBinaryScalarProductPair ℝ
      have h0A' : (0 : E) ∈ A' := hmax'.zero_mem_left
      have h0B' : (0 : E) ∈ B' := hmax'.zero_mem_right
      have hbd_bin : ∀ a ∈ A', ⟪a, b_d⟫ = 0 ∨ ⟪a, b_d⟫ = 1 :=
        fun a ha ↦ (isInnerBinaryScalarProductPair_iff ℝ).mp hpair' a ha b_d hbdB'
      obtain ⟨a₁_ref, ha₁_ref⟩ := binarySliceOne_nonempty_of_span_top hsA' hbd_bin hbd_ne'
      let A₀ := binarySliceZero A' b_d
      let A₁ := binarySliceOne A' b_d
      let B_hat := signedFlipFinset A₀ A₁ B' a₁_ref
      let U₀ : Submodule ℝ E := Submodule.span ℝ (A₀ : Set E)
      let P := B_hat.image (orthLineProj b_d)
      let Y := P.image U₀.starProjection
      obtain ⟨hA₀_sub, hY_sub, hA₀_span, hY_span, _, _, hpair_Y, hr_le⟩ :=
        projectedPair_in_span_sliceZero hsA' hsB' hpair' h0A' h0B' hbdB' hbd_ne' ha₁_ref
      set r := Module.finrank ℝ U₀
      have hr_lt : r < d := by omega
      obtain ⟨X_U, Y_U, hcX, hcY, hspX, hspY, hpU⟩ :=
        exists_submodule_binaryPair U₀ hA₀_sub hY_sub hA₀_span hY_span hpair_Y
      have hih_U₀ : A₀.card * Y.card ≤ (r + 1) * 2 ^ r := by
        rw [← hcX, ← hcY]
        exact ih r hr_lt rfl hspX hspY hpU
      have hfiber := (card_image_orthLineProj_le hsA' hsB' hmax' hbdB' hbd_ne' ha₁_ref
        hphi_opt').2
      have hterm1 : 2 * A₀.card * P.card ≤ (r + 1) * 2 ^ d := by
        have h1 : 2 * A₀.card * P.card ≤
            2 * (2 ^ (Module.finrank ℝ E - 1 - r) * (A₀.card * Y.card)) := by
          calc 2 * A₀.card * P.card
              ≤ 2 * A₀.card * (2 ^ (Module.finrank ℝ E - 1 - r) * Y.card) :=
                Nat.mul_le_mul_left _ hfiber
            _ = 2 * (2 ^ (Module.finrank ℝ E - 1 - r) * (A₀.card * Y.card)) := by ring
        have h2 : 2 * (2 ^ (Module.finrank ℝ E - 1 - r) * ((r + 1) * 2 ^ r)) =
            (r + 1) * 2 ^ d := by
          have hexp : 1 + (Module.finrank ℝ E - 1 - r) + r = d := by omega
          calc 2 * (2 ^ (Module.finrank ℝ E - 1 - r) * ((r + 1) * 2 ^ r))
              = (r + 1) * (2 ^ 1 * 2 ^ (Module.finrank ℝ E - 1 - r) * 2 ^ r) := by ring
            _ = (r + 1) * 2 ^ (1 + (Module.finrank ℝ E - 1 - r) + r) := by
                rw [← pow_add, ← pow_add]
            _ = (r + 1) * 2 ^ d := by rw [hexp]
        exact h1.trans ((Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hih_U₀)).trans_eq h2)
      let B_zero := projZeroDoubles A₀ B_hat b_d
      let B_one := projOneDoubles A₀ B_hat b_d
      have hA₁_le_A₀ : A₁.card ≤ A₀.card := hcard_le'
      have hslack : A'.card * B'.card + (A₀.card - A₁.card) * (projSingletons B_hat b_d).card =
          2 * A₀.card * P.card + A₁.card * (B_zero.card + B_one.card) :=
        card_mul_add_slack_eq hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref hcard_le'
      obtain ⟨hB₁_le, hB₀_le'⟩ :
          A₁.card * B_one.card ≤ 2 ^ Module.finrank ℝ E ∧
            A₀.card * (B_zero.card + 2) ≤ 2 ^ Module.finrank ℝ E :=
        card_slice_mul_doubles_le hsA' hsB' hpair' h0B' hbdB' hbd_ne' ha₁_ref
      rw [hdim] at hB₁_le hB₀_le'
      have hineq2 : A'.card * B'.card ≤
          (r + 1) * 2 ^ d + A₀.card * B_zero.card + A₁.card * B_one.card := by
        have hle1 : A'.card * B'.card ≤ 2 * A₀.card * P.card + A₁.card * (B_zero.card + B_one.card)
            := by omega
        have hle2 : A₁.card * (B_zero.card + B_one.card) ≤
            A₀.card * B_zero.card + A₁.card * B_one.card := by
          rw [Nat.left_distrib]
          exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hA₁_le_A₀) _
        omega
      by_cases hr_eq : r = d - 1
      · have hB₀_emp : B_zero = ∅ :=
          projZeroDoubles_eq_empty_of_finrank_eq hd1 hbd_ne'
            (by change r = Module.finrank ℝ E - 1; omega)
        have hB₀_c : B_zero.card = 0 := by simp [hB₀_emp]
        rw [hB₀_c, mul_zero, add_zero, hr_eq] at hineq2
        have htop : (d - 1 + 1) * 2 ^ d + 2 ^ d = (d + 1) * 2 ^ d := by
          rw [Nat.sub_add_cancel (by omega)]; ring
        exact hmul'.trans (hineq2.trans ((Nat.add_le_add_left hB₁_le _).trans_eq htop))
      · have hr_le2 : r + 1 ≤ d - 1 := by omega
        have hB₀_le : A₀.card * B_zero.card ≤ 2 ^ d :=
          (Nat.mul_le_mul_left _ (Nat.le_add_right _ 2)).trans hB₀_le'
        have hstep : (r + 1) * 2 ^ d + A₀.card * B_zero.card + A₁.card * B_one.card ≤
            (d - 1) * 2 ^ d + 2 ^ d + 2 ^ d :=
          Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hr_le2) hB₀_le) hB₁_le
        have htop : (d - 1) * 2 ^ d + 2 ^ d + 2 ^ d = (d + 1) * 2 ^ d := by
          calc (d - 1) * 2 ^ d + 2 ^ d + 2 ^ d
              = (d - 1 + 2) * 2 ^ d := by ring
            _ = (d + 1) * 2 ^ d := by rw [show d - 1 + 2 = d + 1 by omega]
        exact hmul'.trans (hineq2.trans (hstep.trans_eq htop))

/-- **Kupavskii–Weltge Bound** (A. Kupavskii and S. Weltge, *J. Combin. Theory Ser. B*
**156** (2022), Theorem 1): for every finite-dimensional real inner product space `E` and every
spanning inner binary scalar product pair `A, B : Finset E`,
`A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E`. -/
theorem IsInnerBinaryScalarProductPair.card_mul_le_succ_finrank_two_pow {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {A B : Finset E}
    (hspanA : Submodule.span ℝ (A : Set E) = ⊤)
    (hspanB : Submodule.span ℝ (B : Set E) = ⊤)
    (hpair : IsInnerBinaryScalarProductPair ℝ (A : Set E) (B : Set E)) :
    A.card * B.card ≤ (Module.finrank ℝ E + 1) * 2 ^ Module.finrank ℝ E :=
  kupavskiiWeltge_strong_ind (Module.finrank ℝ E) rfl hspanA hspanB hpair

end KupavskiiWeltgeCore

/-! ### 3. Simplex cardinality lower bound and dual evaluation equivalence -/

section SimplexDualCoordinates

/-- Any finite spanning subset `W ⊆ V` containing `0` has cardinality at least `dim V + 1`. -/
theorem finrank_add_one_le_card_of_span_eq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]
    (V : Submodule ℝ E) {W : Finset E}
    (hWV : (W : Set E) ⊆ V) (hspanW : Submodule.span ℝ (W : Set E) = V)
    (h0W : (0 : E) ∈ W) :
    Module.finrank ℝ V + 1 ≤ W.card := by
  classical
  set W' : Finset E := W.erase 0
  have hcard_erase : W'.card + 1 = W.card := Finset.card_erase_add_one h0W
  have hspanW' : Submodule.span ℝ (W' : Set E) = V := by
    have hins : insert (0 : E) (W' : Set E) = (W : Set E) := by
      rw [← Finset.coe_insert, Finset.insert_erase h0W]
    rw [← hspanW, ← hins, Submodule.span_insert_zero]
  let L : (↥W' → ℝ) →ₗ[ℝ] V :=
    { toFun := fun c ↦ ∑ w : ↥W', c w • ⟨w.1, hWV (Finset.mem_of_mem_erase w.2)⟩
      map_add' := fun c₁ c₂ ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_smul,
        RingHom.id_apply, Finset.smul_sum] }
  have hsurj : Function.Surjective L := by
    intro ⟨v, hv⟩
    have hv' : v ∈ Submodule.span ℝ (W' : Set E) := hspanW' ▸ hv
    induction hv' using Submodule.span_induction with
    | mem x hx =>
      refine ⟨Pi.single ⟨x, hx⟩ 1, Subtype.ext ?_⟩
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_sum]
      rw [Finset.sum_eq_single ⟨x, hx⟩]
      · simp
      · intro b _ hb; simp [Pi.single_eq_of_ne hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    | zero => exact ⟨0, map_zero L⟩
    | add x y hx_m hy_m ihx ihy =>
      obtain ⟨cx, hcx⟩ := ihx (hspanW' ▸ hx_m)
      obtain ⟨cy, hcy⟩ := ihy (hspanW' ▸ hy_m)
      exact ⟨cx + cy, by rw [map_add, hcx, hcy]; rfl⟩
    | smul r x hx_m ihx =>
      obtain ⟨cx, hcx⟩ := ihx (hspanW' ▸ hx_m)
      exact ⟨r • cx, by rw [map_smul, hcx]; rfl⟩
  have hfin : Module.finrank ℝ V ≤ Module.finrank ℝ (↥W' → ℝ) :=
    LinearMap.finrank_le_finrank_of_surjective hsurj
  have hpi : Module.finrank ℝ (↥W' → ℝ) = W'.card := by
    rw [Module.finrank_pi]
    simp [Fintype.card_coe]
  omega

/-- When `W ⊆ V` spans `V`, `0 ∈ W`, and `W.card = Module.finrank ℝ V + 1`, inner-product
evaluation against `W \ {0}` defines a linear equivalence `V ≃ₗ[ℝ] (↥(W.erase 0) → ℝ)`. -/
theorem exists_dualEvalEquiv_of_card_eq_finrank_succ {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [DecidableEq E]
    (V : Submodule ℝ E) {W : Finset E}
    (_hWV : (W : Set E) ⊆ V) (hspanW : Submodule.span ℝ (W : Set E) = V)
    (h0W : (0 : E) ∈ W) (hcard : W.card = Module.finrank ℝ V + 1) :
    ∃ Φ : V ≃ₗ[ℝ] (↥(W.erase 0) → ℝ),
      ∀ (v : V) (w : ↥(W.erase 0)), Φ v w = ⟪(w : E), (v : E)⟫ := by
  let W' : Finset E := W.erase 0
  have hW'_card : W'.card = Module.finrank ℝ V := by
    have hcard_er : W'.card + 1 = W.card := Finset.card_erase_add_one h0W
    omega
  let Φ₀ : V →ₗ[ℝ] (↥W' → ℝ) :=
    { toFun := fun v w ↦ ⟪(w : E), (v : E)⟫
      map_add' := fun u v ↦ funext fun w ↦ inner_add_right (w : E) u.1 v.1
      map_smul' := fun c v ↦ funext fun w ↦ by
        simp only [SetLike.val_smul, real_inner_smul_right, RingHom.id_apply, Pi.smul_apply,
          smul_eq_mul] }
  have hΦ₀_inj : Function.Injective Φ₀ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    apply Subtype.ext
    have hallW : ∀ w ∈ W, ⟪w, v.1⟫ = 0 := fun w hw ↦ by
      by_cases hw0 : w = 0
      · subst hw0; exact inner_zero_left v.1
      · exact congrFun hv ⟨w, Finset.mem_erase.mpr ⟨hw0, hw⟩⟩
    have hallV : ∀ u ∈ Submodule.span ℝ (W : Set E), ⟪u, v.1⟫ = 0 := fun u hu ↦ by
      induction hu using Submodule.span_induction with
      | mem w hw => exact hallW w hw
      | zero => exact inner_zero_left v.1
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul c x _ hx => rw [real_inner_smul_left, hx, mul_zero]
    exact inner_self_eq_zero.mp (hallV v.1 (hspanW ▸ v.2))
  have hfin_eq : Module.finrank ℝ V = Module.finrank ℝ (↥W' → ℝ) := by
    rw [Module.finrank_pi]
    simp [Fintype.card_coe, hW'_card]
  have hsurj : Function.Surjective Φ₀ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hΦ₀_inj
  exact ⟨LinearEquiv.ofBijective Φ₀ ⟨hΦ₀_inj, hsurj⟩, fun _ _ ↦ rfl⟩

/-- If `W ⊆ V` spans `V` with `0 ∈ W` and `W.card = dim V + 1`, and `X : Finset E` contains every
vector of `V` whose inner products on `W` lie in `{0, 1}`, then `2 ^ dim V ≤ X.card`. -/
theorem two_pow_finrank_le_card_of_dual_closed {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Submodule ℝ E) {W X : Finset E}
    (hWV : (W : Set E) ⊆ V) (hspanW : Submodule.span ℝ (W : Set E) = V)
    (h0W : (0 : E) ∈ W) (hcard : W.card = Module.finrank ℝ V + 1)
    (hclosed : ∀ v ∈ V, (∀ w ∈ W, ⟪v, w⟫ = 0 ∨ ⟪v, w⟫ = 1) → v ∈ X) :
    2 ^ Module.finrank ℝ V ≤ X.card := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_dualEvalEquiv_of_card_eq_finrank_succ V hWV hspanW h0W hcard
  let W' : Finset E := W.erase 0
  have hW'_card : W'.card = Module.finrank ℝ V := by
    have hcard_er : W'.card + 1 = W.card := Finset.card_erase_add_one h0W
    omega
  let embed : (↥W' → Bool) → E := fun b ↦ (Φ.symm (fun w ↦ if b w then 1 else 0) : E)
  have hembed_inj : Function.Injective embed := by
    intro b₁ b₂ heq
    have hsymm := Φ.symm.injective (Subtype.ext heq)
    funext w
    have hw := congrFun hsymm w
    cases hb₁ : b₁ w <;> cases hb₂ : b₂ w <;> simp [hb₁, hb₂] at hw ⊢
  have hembed_mem : ∀ b : ↥W' → Bool, embed b ∈ X := by
    intro b
    refine hclosed (embed b) (Φ.symm _).2 fun w hw ↦ ?_
    by_cases hw0 : w = 0
    · subst hw0; exact Or.inl (inner_zero_right _)
    · let w' : ↥W' := ⟨w, Finset.mem_erase.mpr ⟨hw0, hw⟩⟩
      have hval : ⟪embed b, w⟫ = if b w' then (1 : ℝ) else 0 := by
        rw [real_inner_comm, ← hΦ (Φ.symm _) w', Φ.apply_symm_apply]
      rw [hval]
      cases b w'
      · exact Or.inl rfl
      · exact Or.inr rfl
  have hsub : Finset.univ.image embed ⊆ X := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hx
    exact hembed_mem b
  calc 2 ^ Module.finrank ℝ V
      = 2 ^ W'.card := by rw [hW'_card]
    _ = Fintype.card (↥W' → Bool) := by simp
    _ = (Finset.univ.image embed).card := by
        rw [Finset.card_image_of_injective _ hembed_inj, Finset.card_univ]
    _ ≤ X.card := Finset.card_le_card hsub

end SimplexDualCoordinates

end Convex
