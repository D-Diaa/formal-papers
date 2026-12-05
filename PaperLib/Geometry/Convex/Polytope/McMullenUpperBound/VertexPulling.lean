/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralBanach.FacePoly
public import PaperLib.Geometry.Convex.Polytope.SimplicialDuality

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import PaperLib.Geometry.Convex.Polytope.FaceGraph
import PaperLib.Geometry.Convex.Polytope.SimpleApprox
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Affine-Span Reduction and Outward Vertex Pulling for Convex Polytopes

This module establishes the geometric reduction ingredients underlying McMullen's asymptotic Upper
Bound Theorem for convex polytopes, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

- **Explicit UBT constant and affine-span reduction** (`PaperLib.Convex.mcmullenUpperBoundConst`,
  `PaperLib.Convex.affineSpan_reduction_faces`): explicit combinatorial constant
  $C_{\mathrm{UBT}}(d) = 2 + 2^{d+1}(\lfloor d/2 \rfloor + 1)$ and exact dimension-preserving
  bijection from faces of a nonempty polytope $P \subseteq E$ to faces of a full-dimensional
  translate inside $\mathrm{vectorSpan}_{\mathbb{R}}(P)$.
- **Outward vertex pulling and simplicial reduction**
  (`PaperLib.Convex.exists_isFacet_notMem_of_mem_extremePoints`,
  `PaperLib.Convex.exists_pulling_vertex`,
  `PaperLib.Convex.exists_isSimplicialPolytope_faceCount_ge`):
  every full-dimensional polytope can be deformed into a simplicial polytope with the same number of
  extreme points and at least as many faces in every dimension.

## Main definitions

- `PaperLib.Convex.mcmullenUpperBoundConst`: explicit asymptotic upper-bound constant
  $C_{\mathrm{UBT}}(d) = 2 + 2^{d+1}(\lfloor d/2 \rfloor + 1)$.

## Main results

- `PaperLib.Convex.affineSpan_reduction_faces`
- `PaperLib.Convex.exists_isFacet_notMem_of_mem_extremePoints`
- `PaperLib.Convex.exists_pulling_vertex`
- `PaperLib.Convex.exists_isSimplicialPolytope_faceCount_ge`

## References

- P. McMullen, *The maximum numbers of faces of a convex polytope*, Mathematika **17** (1970),
  179–184, `doi:10.1112/S0025579300002850`.
- R. Seidel, *The upper bound theorem for polytopes: an easy proof of its asymptotic version*,
  Computational Geometry **5** (1995), 115–116, `doi:10.1016/0925-7721(95)00013-Y`.
- B. Grünbaum, *Convex Polytopes*, 2nd ed., Graduate Texts in Mathematics **221**, Springer, 2003,
  `doi:10.1007/978-1-4613-0019-9`, ISBN `978-0-387-40409-7`.
- G. M. Ziegler, *Lectures on Polytopes*, Graduate Texts in Mathematics **152**, Springer, 1995,
  `doi:10.1007/978-1-4613-8431-1`, ISBN `0-387-94365-X`.
-/

public section

open Set Filter Topology Convex
open scoped Pointwise

namespace PaperLib.Convex

/-! ### 1. Total face-count constant and reduction to full-dimensional polytopes -/

section ConstantAndReduction

/-- Explicit combinatorial constant $C_{\mathrm{UBT}}(d) = 2 + 2^{d+1}(\lfloor d/2 \rfloor + 1)$
appearing in McMullen's asymptotic upper bound theorem. -/
@[expose] def mcmullenUpperBoundConst (d : ℕ) : ℕ := 2 + 2 ^ (d + 1) * (d / 2 + 1)

/-- Definitional unfolding of `PaperLib.Convex.mcmullenUpperBoundConst`. -/
theorem mcmullenUpperBoundConst_def (d : ℕ) :
    mcmullenUpperBoundConst d = 2 + 2 ^ (d + 1) * (d / 2 + 1) := rfl

/-- **Affine-span reduction for polytope faces**: translating a nonempty polytope
`P = convexHull ℝ ↑S` of affine dimension `k ≥ 1` by `p₀ ∈ P` and restricting to
`V = vectorSpan ℝ P` produces a full-dimensional polytope `P₀ = {v : V | p₀ + v ∈ P}` with the
same vertex count, `k`-face counts, and total face count. -/
theorem affineSpan_reduction_faces {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {S : Finset E} {P : Set E} (hPS : P = convexHull ℝ (S : Set E))
    (_hdim : 1 ≤ affineDim P) {p₀ : E} (hp₀ : p₀ ∈ P) :
    Module.finrank ℝ (vectorSpan ℝ P) = affineDim P ∧
    {v : vectorSpan ℝ P | p₀ + (v : E) ∈ (S : Set E)}.Finite ∧
    {v : vectorSpan ℝ P | p₀ + (v : E) ∈ (S : Set E)}.ncard = S.card ∧
    {v : vectorSpan ℝ P | p₀ + (v : E) ∈ P} =
      convexHull ℝ {v : vectorSpan ℝ P | p₀ + (v : E) ∈ (S : Set E)} ∧
    IsPolytope {v : vectorSpan ℝ P | p₀ + (v : E) ∈ P} ∧
    (interior {v : vectorSpan ℝ P | p₀ + (v : E) ∈ P}).Nonempty ∧
    Set.BijOn (fun F : Set E ↦ {v : vectorSpan ℝ P | p₀ + (v : E) ∈ F})
      {F : Set E | IsFace P F}
      {F₀ : Set (vectorSpan ℝ P) | IsFace {v : vectorSpan ℝ P | p₀ + (v : E) ∈ P} F₀} ∧
    (∀ F, IsFace P F →
      affineDim {v : vectorSpan ℝ P | p₀ + (v : E) ∈ F} = affineDim F) ∧
    {F : Set E | IsFace P F}.ncard =
      {F₀ : Set (vectorSpan ℝ P) |
        IsFace {v : vectorSpan ℝ P | p₀ + (v : E) ∈ P} F₀}.ncard ∧
    ∀ j : ℕ, faceCount P j = faceCount {v : vectorSpan ℝ P | p₀ + (v : E) ∈ P} j := by
  classical
  let V : Submodule ℝ E := vectorSpan ℝ P
  let P₀ : Set V := {v : V | p₀ + (v : E) ∈ P}
  let S₀ : Set V := {v : V | p₀ + (v : E) ∈ (S : Set E)}
  let ι : V →ᵃ[ℝ] E := (AffineEquiv.vaddConst ℝ p₀).toAffineMap.comp V.subtype.toAffineMap
  have hι_apply (v : V) : ι v = p₀ + (v : E) := by simp [ι, vadd_eq_add, add_comm]
  have hι_inj : Function.Injective ι := fun u v huv ↦ by
    rw [hι_apply, hι_apply] at huv; exact Subtype.ext (add_left_cancel huv)
  have hι_img {A : Set E} (hAP : A ⊆ P) : ι '' {v : V | p₀ + (v : E) ∈ A} = A := by
    ext x; refine ⟨by rintro ⟨v, hv, rfl⟩; rwa [hι_apply], fun hxA ↦
      ⟨⟨x - p₀, vsub_mem_vectorSpan ℝ (hAP hxA) hp₀⟩,
        by change p₀ + (x - p₀) ∈ A; simpa using hxA, by rw [hι_apply]; simp⟩⟩
  have hι_S₀ : ι '' S₀ = (S : Set E) := hι_img (hPS ▸ subset_convexHull ℝ (S : Set E))
  have hS₀_fin : S₀.Finite :=
    (Set.finite_image_iff hι_inj.injOn).mp (hι_S₀ ▸ S.finite_toSet)
  have hS₀_card : S₀.ncard = S.card := by
    rw [← Set.ncard_image_of_injective S₀ hι_inj, hι_S₀, Set.ncard_coe_finset]
  have hι_P₀ : ι '' P₀ = P := hι_img Subset.rfl
  have hP₀_eq : P₀ = convexHull ℝ S₀ :=
    hι_inj.image_injective (by rw [hι_P₀, AffineMap.image_convexHull, hι_S₀, hPS])
  have hP₀_poly : IsPolytope P₀ := ⟨hS₀_fin.toFinset, by rw [hP₀_eq, Set.Finite.coe_toFinset]⟩
  have hP₀_span : vectorSpan ℝ P₀ = ⊤ := by
    have hmap : (vectorSpan ℝ P₀).map V.subtype = vectorSpan ℝ (ι '' P₀) := by
      rw [← direction_affineSpan, ← direction_affineSpan, ← AffineSubspace.map_span,
        AffineSubspace.map_direction]; rfl
    rw [hι_P₀] at hmap; rw [eq_top_iff]; intro v _
    obtain ⟨w, hw, hweq⟩ := Submodule.mem_map.mp (by rw [hmap]; exact v.2 :
      (v : E) ∈ (vectorSpan ℝ P₀).map V.subtype)
    exact V.subtype_injective hweq ▸ hw
  have h0P₀ : (0 : V) ∈ P₀ := by change p₀ + (0 : E) ∈ P; simpa using hp₀
  have hP₀_int : (interior P₀).Nonempty :=
    hP₀_poly.convex.interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty ⟨0, subset_affineSpan ℝ _ h0P₀⟩).mp
        (direction_affineSpan ℝ P₀ ▸ hP₀_span))
  let φ : Set E → Set V := fun F ↦ {v : V | p₀ + (v : E) ∈ F}
  let ψ : Set V → Set E := fun F₀ ↦ ι '' F₀
  let proj : E →L[ℝ] V := V.starProjection.codRestrict V V.starProjection_apply_mem
  have hproj_self (v : V) : proj (v : E) = v := Subtype.ext (V.starProjection_eq_self_iff.mpr v.2)
  have hφ_ψ (F₀ : Set V) : φ (ψ F₀) = F₀ := by
    ext v; simp only [φ, ψ, Set.mem_ofPred_eq, Set.mem_image, hι_apply]
    exact ⟨fun ⟨w, hw, heq⟩ ↦ Subtype.ext (add_left_cancel heq) ▸ hw, fun hv ↦ ⟨v, hv, rfl⟩⟩
  have hψ_φ {A : Set E} (hAP : A ⊆ P) : ψ (φ A) = A := hι_img hAP
  have hface_fwd {F : Set E} (hF : IsFace P F) : IsFace P₀ (φ F) := by
    rintro ⟨x₀, hx₀⟩; obtain ⟨l, hl⟩ := hF ⟨p₀ + (x₀ : E), hx₀⟩
    refine ⟨l.comp V.subtypeL, ?_⟩; ext v
    simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply]
    have hv := Set.ext_iff.mp hl (p₀ + (v : E)); simp only [Set.mem_ofPred_eq] at hv
    refine ⟨fun hvF ↦ ?_, fun ⟨hvP₀, hmax⟩ ↦ hv.mpr ⟨hvP₀, fun y hyP ↦ ?_⟩⟩
    · obtain ⟨hvP₀, hmax⟩ := hv.mp hvF
      exact ⟨hvP₀, fun w hwP₀ ↦ by
        have := hmax (p₀ + (w : E)) hwP₀; simp only [map_add] at this; linarith⟩
    · have hmy := hmax ⟨y - p₀, vsub_mem_vectorSpan ℝ hyP hp₀⟩
        (by change p₀ + (y - p₀) ∈ P; simpa using hyP)
      simp only [map_sub] at hmy; linarith [l.map_add p₀ (v : E)]
  have hface_bwd {F₀ : Set V} (hF₀ : IsFace P₀ F₀) : IsFace P (ψ F₀) := by
    rintro ⟨_, v₀, hv₀, rfl⟩; obtain ⟨l₀, hl₀⟩ := hF₀ ⟨v₀, hv₀⟩
    refine ⟨l₀.comp proj, ?_⟩; ext y; simp only [Set.mem_ofPred_eq, ContinuousLinearMap.comp_apply]
    have hproj_sub (z : E) (hzV : z - p₀ ∈ V) : proj z = proj p₀ + ⟨z - p₀, hzV⟩ := by
      have h := congrArg proj (sub_add_cancel z p₀)
      rw [map_add, hproj_self ⟨z - p₀, hzV⟩, add_comm] at h; exact h.symm
    refine ⟨?_, fun ⟨hyP, hmax⟩ ↦ ?_⟩
    · rintro ⟨v, hvF₀, rfl⟩
      refine ⟨by rw [hι_apply]; exact hF₀.subset hvF₀, fun z hzP ↦ ?_⟩
      have hzV : z - p₀ ∈ V := vsub_mem_vectorSpan ℝ hzP hp₀
      have hmax := (hl₀ ▸ hvF₀).2 ⟨z - p₀, hzV⟩ (by change p₀ + (z - p₀) ∈ P; simpa using hzP)
      rw [hι_apply, map_add, hproj_self, hproj_sub z hzV, map_add, map_add]; linarith
    · have hyV : y - p₀ ∈ V := vsub_mem_vectorSpan ℝ hyP hp₀
      refine ⟨⟨y - p₀, hyV⟩, ?_, by rw [hι_apply]; simp⟩
      rw [hl₀]; refine ⟨by change p₀ + (y - p₀) ∈ P; simpa using hyP, fun w hwP₀ ↦ ?_⟩
      have hm := hmax (ι w) (by rw [hι_apply]; exact hwP₀)
      rw [hι_apply, map_add, hproj_self, hproj_sub y hyV, map_add, map_add] at hm; linarith
  have hbij : Set.BijOn φ {F : Set E | IsFace P F} {F₀ : Set V | IsFace P₀ F₀} :=
    ⟨fun _ hF ↦ hface_fwd hF, fun _ hF₁ _ hF₂ heq ↦ by
      have h1 := congrArg ψ heq; rwa [hψ_φ hF₁.subset, hψ_φ hF₂.subset] at h1,
     fun F₀ hF₀ ↦ ⟨ψ F₀, hface_bwd hF₀, hφ_ψ F₀⟩⟩
  have hdim_φ : ∀ F, IsFace P F → affineDim (φ F) = affineDim F := fun F hF ↦ by
    have hmap : (vectorSpan ℝ (φ F)).map V.subtype = vectorSpan ℝ (ψ (φ F)) := by
      rw [← direction_affineSpan, ← direction_affineSpan, ← AffineSubspace.map_span,
        AffineSubspace.map_direction]; rfl
    rw [hψ_φ hF.subset] at hmap
    rw [affineDim_def, affineDim_def, ← hmap, Submodule.finrank_map_subtype_eq]
  have hface_count : ∀ j : ℕ, faceCount P j = faceCount P₀ j := fun j ↦ by
    have hbij_k : Set.BijOn φ {F : Set E | IsKFace P j F} {F₀ : Set V | IsKFace P₀ j F₀} := by
      refine ⟨fun F hF ↦ ⟨hface_fwd hF.1, ?_, ?_⟩,
        fun _ hF₁ _ hF₂ heq ↦ hbij.injOn hF₁.1 hF₂.1 heq, fun F₀ hF₀ ↦ ?_⟩
      · obtain ⟨x, hx⟩ := hF.2.1
        exact ⟨⟨x - p₀, vsub_mem_vectorSpan ℝ (hF.1.subset hx) hp₀⟩,
          by change p₀ + (x - p₀) ∈ F; simpa using hx⟩
      · rw [hdim_φ F hF.1, hF.2.2]
      · refine ⟨ψ F₀, ⟨hface_bwd hF₀.1, hF₀.2.1.image ι, ?_⟩, hφ_ψ F₀⟩
        have hdim_ψ : affineDim (ψ F₀) = affineDim F₀ := by
          simpa [hφ_ψ F₀] using (hdim_φ (ψ F₀) (hface_bwd hF₀.1)).symm
        rw [hdim_ψ, hF₀.2.2]
    rw [faceCount_def, faceCount_def]; exact Nat.card_congr (hbij_k.equiv φ)
  exact ⟨rfl, hS₀_fin, hS₀_card, hP₀_eq, hP₀_poly, hP₀_int, hbij, hdim_φ, hbij.ncard_eq,
    hface_count⟩

end ConstantAndReduction

/-! ### 2. Outward vertex pulling and reduction to simplicial polytopes -/

section VertexPulling

private lemma faceCount_eq_ncard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Set E) (j : ℕ) :
    faceCount P j = {F : Set E | IsKFace P j F}.ncard := by
  rw [faceCount_def, Set.ncard_def]
  exact Nat.card_congr ⟨fun x ↦ ⟨x.1, x.2⟩, fun x ↦ ⟨x.1, x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma one_le_affineDim_of_ne_singleton {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : Set E} {v : E} (hv : v ∈ F) (hne : F ≠ {v}) :
    1 ≤ affineDim F := by
  by_contra hlt; push Not at hlt
  have hdim0 : affineDim F = 0 := by omega
  rw [affineDim_eq_zero_iff_subsingleton] at hdim0
  exact hne (Subset.antisymm (fun x hx ↦ hdim0 hx hv) (Set.singleton_subset_iff.mpr hv))

private lemma affineDim_insert_eq_add_one {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Set E} (hG : G.Nonempty) {w : E} (hw : w ∉ affineSpan ℝ G) :
    affineDim (insert w G) = affineDim G + 1 := by
  obtain ⟨g₀, hg₀⟩ := hG
  have hspan_ins : affineSpan ℝ (insert w G) = affineSpan ℝ (insert w (affineSpan ℝ G : Set E)) :=
    le_antisymm (affineSpan_mono ℝ (Set.insert_subset_insert (subset_affineSpan ℝ G)))
      (affineSpan_le.mpr (Set.insert_subset_iff.mpr ⟨subset_affineSpan ℝ _ (Or.inl rfl),
        affineSpan_le.mpr ((Set.subset_insert w G).trans (subset_affineSpan ℝ _))⟩))
  have hdir_eq : (affineSpan ℝ (insert w G)).direction =
      vectorSpan ℝ G ⊔ Submodule.span ℝ {w -ᵥ g₀} := by
    rw [hspan_ins, AffineSubspace.direction_affineSpan_insert (subset_affineSpan ℝ G hg₀),
      direction_affineSpan, sup_comm]
  have hw_not_vs : w -ᵥ g₀ ∉ vectorSpan ℝ G := fun hmem ↦ hw <| by
    rw [← vsub_vadd w g₀]
    exact AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan ℝ G ▸ hmem)
      (subset_affineSpan ℝ G hg₀)
  have hdisj : Disjoint (vectorSpan ℝ G) (Submodule.span ℝ {w -ᵥ g₀}) :=
    Submodule.disjoint_span_singleton.mpr fun hmem ↦ absurd hmem hw_not_vs
  have hfin :=
    Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ G) (Submodule.span ℝ {w -ᵥ g₀})
  have hv0 : w -ᵥ g₀ ≠ 0 := fun h0 ↦ hw_not_vs (h0.symm ▸ Submodule.zero_mem _)
  rw [hdisj.eq_bot, finrank_bot, add_zero, finrank_span_singleton hv0] at hfin
  rw [affineDim_def, ← direction_affineSpan, hdir_eq, hfin, ← affineDim_def]

private lemma affineSpan_insert_eq_of_dim_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F G : Set E} {v : E}
    (hvF : v ∈ F) (hGF : G ⊆ F) (hG : G.Nonempty) (hv_not : v ∉ affineSpan ℝ G)
    (hdim : affineDim G + 1 = affineDim F) :
    affineSpan ℝ (insert v G) = affineSpan ℝ F := by
  have hle : affineSpan ℝ (insert v G) ≤ affineSpan ℝ F := affineSpan_le.mpr
    (Set.insert_subset_iff.mpr ⟨subset_affineSpan ℝ F hvF, hGF.trans (subset_affineSpan ℝ F)⟩)
  have hdim_eq : Module.finrank ℝ (affineSpan ℝ (insert v G)).direction =
      Module.finrank ℝ (affineSpan ℝ F).direction := by
    rw [direction_affineSpan, direction_affineSpan, ← affineDim_def, ← affineDim_def,
      affineDim_insert_eq_add_one hG hv_not, hdim]
  exact AffineSubspace.ext_of_direction_eq
    (Submodule.eq_of_le_of_finrank_eq (AffineSubspace.direction_le hle) hdim_eq)
    ⟨v, subset_affineSpan ℝ _ (Or.inl rfl), subset_affineSpan ℝ F hvF⟩

private lemma exists_strongDual_eq_max_of_isFace {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {P F : Set E} (hF : IsFace P F) (hFne : F.Nonempty) (hFP : F ≠ P) :
    ∃ (l : StrongDual ℝ E) (c : ℝ), l ≠ 0 ∧ (∀ x ∈ P, l x ≤ c) ∧ F = {x ∈ P | l x = c} := by
  obtain ⟨x₀, hx₀⟩ := hFne; obtain ⟨l, hl⟩ := hF ⟨x₀, hx₀⟩
  let c : ℝ := l x₀
  have hle : ∀ x ∈ P, l x ≤ c := fun x hxP ↦ (hl ▸ hx₀).2 x hxP
  have hFeq : F = {x ∈ P | l x = c} := by
    ext x; rw [hl]; simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hxP ↦ ⟨fun hmax ↦ le_antisymm (hle x hxP)
      (hmax x₀ (hF.subset hx₀)), fun heq y hyP ↦ heq.symm ▸ hle y hyP⟩
  exact ⟨l, c, fun h0 ↦ hFP (by rw [hFeq]; ext x; simp [h0, c]), hle, hFeq⟩

private lemma apply_lt_of_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : Set E} {l : StrongDual ℝ E} {c : ℝ} (hle : ∀ x ∈ P, l x ≤ c) (hl : l ≠ 0)
    {p : E} (hp : p ∈ interior P) : l p < c := by
  refine lt_of_le_of_ne (hle p (interior_subset hp)) fun heq ↦ ?_
  obtain ⟨w, hw⟩ : ∃ w : E, 0 < l w := by
    by_contra hnone; push Not at hnone
    apply hl; ext w; exact le_antisymm (hnone w) (by simpa using hnone (-w))
  have hcont : Continuous (fun t : ℝ ↦ p + t • w) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hp_nh : ∀ᶠ y in 𝓝 (p + (0 : ℝ) • w), y ∈ P := by
    simpa using mem_interior_iff_mem_nhds.mp hp
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.continuousAt.eventually hp_nh)
  have hle' := hle _ (hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ))
  rw [map_add, map_smul, smul_eq_mul, heq] at hle'; nlinarith [half_pos hδ]

private lemma convexHull_inter_strongDual_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (V' : Set E) (l : StrongDual ℝ E) (c : ℝ) (hu : ∀ u ∈ V', l u ≤ c) :
    (∀ z ∈ convexHull ℝ V', l z ≤ c) ∧
      IsFace (convexHull ℝ V') {z ∈ convexHull ℝ V' | l z = c} ∧
      {z ∈ convexHull ℝ V' | l z = c} = convexHull ℝ {u ∈ V' | l u = c} := by
  have hle : ∀ z ∈ convexHull ℝ V', l z ≤ c :=
    convexHull_min (fun u hu' ↦ hu u hu') ((convex_Iic c).linear_preimage l.toLinearMap)
  have hface : IsFace (convexHull ℝ V') {z ∈ convexHull ℝ V' | l z = c} := by
    rintro ⟨z₀, hz₀⟩; refine ⟨l, ?_⟩; ext z; simp only [Set.mem_ofPred_eq]
    exact and_congr_right fun hz ↦ ⟨fun heq y hy ↦ heq.symm ▸ hle y hy,
      fun hmax ↦ le_antisymm (hle z hz) (hz₀.2 ▸ hmax z₀ hz₀.1)⟩
  have heq : {z ∈ convexHull ℝ V' | l z = c} = convexHull ℝ {u ∈ V' | l u = c} := by
    refine Subset.antisymm ?_ (convexHull_min (fun u hu' ↦ ⟨subset_convexHull ℝ V' hu'.1, hu'.2⟩)
      ((convex_convexHull ℝ V').inter ((convex_singleton c).linear_preimage l.toLinearMap)))
    have hsub := hface.isExtreme.convexHull_inter_subset (s := V') Subset.rfl
    intro z hz; have hz'' := hsub ⟨hz.1, hz⟩
    rwa [show V' ∩ {z ∈ convexHull ℝ V' | l z = c} = {u ∈ V' | l u = c} from by
      ext u; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
      intro hu'; exact ⟨fun h ↦ h.2, fun h ↦ ⟨subset_convexHull ℝ V' hu', h⟩⟩] at hz''
  exact ⟨hle, hface, heq⟩

private noncomputable def finsetMinPos {α : Type*} (S : Finset α) (f : α → ℝ) (init : ℝ) : ℝ :=
  if h : S.Nonempty then min init (S.inf' h f) else init

private lemma finsetMinPos_pos {α : Type*} (S : Finset α) (f : α → ℝ) (init : ℝ)
    (hinit : 0 < init) (hf : ∀ x ∈ S, 0 < f x) : 0 < finsetMinPos S f init := by
  dsimp [finsetMinPos]; split_ifs with h
  exacts [lt_min hinit ((Finset.lt_inf'_iff h).mpr hf), hinit]

private lemma finsetMinPos_le_init {α : Type*} (S : Finset α) (f : α → ℝ) (init : ℝ) :
    finsetMinPos S f init ≤ init := by dsimp [finsetMinPos]; split_ifs <;> simp

private lemma finsetMinPos_le_mem {α : Type*} (S : Finset α) (f : α → ℝ) (init : ℝ)
    {x : α} (hx : x ∈ S) : finsetMinPos S f init ≤ f x := by
  have hne : S.Nonempty := ⟨x, hx⟩
  dsimp [finsetMinPos]; split_ifs; exact (min_le_right _ _).trans (Finset.inf'_le f hx)

private lemma linear_eps_step_lt {a b ε γ δ Δ N : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) (hΔ : 0 < Δ) (hγ : 0 < γ) (hN : 0 < N)
    (hα : a ≤ (3 * δ / Δ) * ε) (hα_nn : 0 ≤ a)
    (habs : |b| + 1 ≤ N) (hb : ε ≤ (γ * Δ) / (2 * (3 * δ * N + 1))) : a * b < γ := by
  have hpos1 : 0 < 3 * δ * N + 1 := by positivity
  have hprod : ε * (3 * δ * N + 1) ≤ γ * Δ / 2 :=
    (mul_le_mul_of_nonneg_right hb hpos1.le).trans (by field_simp; rfl)
  have hprod2 : ε * (3 * δ * N) < γ * Δ := by linarith [mul_pos hγ hΔ]
  have hε_bound : (3 * δ / Δ) * ε * N < γ := by
    rw [mul_assoc, div_mul_eq_mul_div, div_lt_iff₀ hΔ]; linarith
  calc a * b ≤ a * |b| := mul_le_mul_of_nonneg_left (le_abs_self _) hα_nn
    _ ≤ (3 * δ / Δ) * ε * N := mul_le_mul hα (by linarith) (abs_nonneg _) (by positivity)
    _ < γ := hε_bound

/-- **Existence of a facet avoiding a given vertex**: every convex polytope `Q` with
`1 ≤ affineDim Q` has, for each extreme point `v ∈ Q.extremePoints ℝ`, a facet `G` with
`v ∉ G`. -/
theorem exists_isFacet_notMem_of_mem_extremePoints {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsPolytope Q)
    (hdim : 1 ≤ affineDim Q) {v : E} (hv : v ∈ Q.extremePoints ℝ) :
    ∃ G : Set E, IsFacet Q G ∧ v ∉ G := by
  have hQne : Q.Nonempty := ⟨v, hv.1⟩
  obtain ⟨p, hp_int⟩ := hQne.intrinsicInterior hQ.convex
  have hpQ : p ∈ Q := intrinsicInterior_subset hp_int
  have hpv : p ≠ v := fun hp_eq ↦ by
    have hp_int' : v ∈ intrinsicInterior ℝ Q := hp_eq ▸ hp_int
    have hns : ¬ Q.Subsingleton := fun hs ↦ by
      rw [← affineDim_eq_zero_iff_subsingleton] at hs; omega
    obtain ⟨w, hwQ, hwv⟩ : ∃ w ∈ Q, w ≠ v := by
      by_contra h; push Not at h; exact hns fun a ha b hb ↦ by rw [h a ha, h b hb]
    have haff (t : ℝ) : v + t • (v - w) ∈ affineSpan ℝ Q := by
      rw [add_comm, ← vadd_eq_add]
      exact AffineSubspace.vadd_mem_of_mem_direction
        (direction_affineSpan ℝ Q ▸ Submodule.smul_mem _ t (vsub_mem_vectorSpan ℝ hv.1 hwQ))
        (subset_affineSpan ℝ Q hv.1)
    have hcont : Continuous (fun t : ℝ ↦ v + t • (v - w)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hev : ∀ᶠ t : ℝ in 𝓝 0, v + t • (v - w) ∈ Q := by
      have hnh0 : ∀ᶠ y : E in 𝓝 (v + (0 : ℝ) • (v - w)), y ∈ affineSpan ℝ Q → y ∈ Q := by
        simpa using (TauCeti.mem_intrinsicInterior_iff_eventually.mp hp_int').2
      filter_upwards [hcont.continuousAt.eventually hnh0] with t ht using ht (haff t)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    let t : ℝ := δ / 2; have ht : 0 < t := half_pos hδ
    have hmem : v + t • (v - w) ∈ Q :=
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos ht]; exact half_lt_self hδ)
    have hcomb : (t / (1 + t)) • w + (1 / (1 + t)) • (v + t • (v - w)) = v := by
      have h1 : t / (1 + t) + 1 / (1 + t) = 1 := by field_simp; ring
      have h2 : t / (1 + t) - 1 / (1 + t) * t = 0 := by ring
      calc (t / (1 + t)) • w + (1 / (1 + t)) • (v + t • (v - w))
          = (t / (1 + t) + 1 / (1 + t)) • v + (t / (1 + t) - 1 / (1 + t) * t) • w := by module
        _ = v := by rw [h1, h2, one_smul, zero_smul, add_zero]
    exact hwv ((mem_extremePoints_iff_left.mp hv).2 w hwQ _ hmem
      ⟨t / (1 + t), 1 / (1 + t), div_pos ht (by positivity), div_pos one_pos (by positivity),
        by field_simp; ring, hcomb⟩)
  let q : ℝ → E := fun t ↦ p - t • (v - p)
  have hq_cont : Continuous q := continuous_const.sub (continuous_id.smul continuous_const)
  let T : Set ℝ := {t : ℝ | 0 ≤ t ∧ q t ∈ Q}
  have hT_ne : T.Nonempty := ⟨0, le_rfl, by simpa [q] using hpQ⟩
  have hT_closed : IsClosed T := isClosed_Ici.inter (hQ.isCompact.isClosed.preimage hq_cont)
  have hT_bdd : BddAbove T := by
    obtain ⟨R, hR⟩ := hQ.isCompact.isBounded.exists_norm_le
    have hvp_pos : 0 < ‖v - p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpv.symm)
    refine ⟨(R + ‖p‖) / ‖v - p‖, fun t ht ↦ (le_div_iff₀ hvp_pos).mpr ?_⟩
    have h2 : t * ‖v - p‖ = ‖q t - p‖ := by
      dsimp [q]; rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
    exact h2 ▸ (norm_sub_le _ _).trans (by linarith [hR (q t) ht.2])
  let tStar : ℝ := sSup T
  have htStar_mem : tStar ∈ T := hT_closed.csSup_mem hT_ne hT_bdd
  have hq_aff (t : ℝ) : q t ∈ affineSpan ℝ Q := by
    rw [show q t = t • (p - v) +ᵥ p by simp only [q, vadd_eq_add]; module]
    exact AffineSubspace.vadd_mem_of_mem_direction
      (direction_affineSpan ℝ Q ▸ Submodule.smul_mem _ t (vsub_mem_vectorSpan ℝ hpQ hv.1))
      (subset_affineSpan ℝ Q hpQ)
  have htStar_pos : 0 < tStar := by
    have hev : ∀ᶠ t : ℝ in 𝓝 0, q t ∈ Q := by
      have hnh0 : ∀ᶠ y : E in 𝓝 (q 0), y ∈ affineSpan ℝ Q → y ∈ Q := by
        simpa [q] using (TauCeti.mem_intrinsicInterior_iff_eventually.mp hp_int).2
      filter_upwards [hq_cont.continuousAt.eventually hnh0] with t ht using ht (hq_aff t)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    exact lt_of_lt_of_le (half_pos hδ) (le_csSup hT_bdd ⟨(half_pos hδ).le,
      hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)⟩)
  let qStar : E := q tStar
  have hqStar_not_int : qStar ∉ intrinsicInterior ℝ Q := fun hq_int ↦ by
    have hev : ∀ᶠ t : ℝ in 𝓝 tStar, q t ∈ Q := by
      filter_upwards [hq_cont.continuousAt.eventually
        (TauCeti.mem_intrinsicInterior_iff_eventually.mp hq_int).2] with t ht using ht (hq_aff t)
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hev
    have hmem : tStar + δ / 2 ∈ T := ⟨by linarith [htStar_mem.1, half_pos hδ], hball
      (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ)]; exact half_lt_self hδ)⟩
    linarith [le_csSup hT_bdd hmem, half_pos hδ]
  have hqStar_mem : qStar ∈ Q := htStar_mem.2
  rw [eq_biUnion_intrinsicInterior_nonemptyFaces hQ] at hqStar_mem
  obtain ⟨F, ⟨hF, hFne⟩, hqStar_intF⟩ := mem_iUnion₂.mp hqStar_mem
  obtain ⟨G, hG, hFG⟩ := exists_isFacet_superset hQ hF hFne fun heq ↦
    hqStar_not_int (heq ▸ hqStar_intF)
  refine ⟨G, hG, fun hvG ↦ ?_⟩
  have hp_comb : p = (1 / (1 + tStar)) • qStar + (tStar / (1 + tStar)) • v := by
    have ht_pos : 0 < 1 + tStar := by positivity
    have h1 : 1 / (1 + tStar) + 1 / (1 + tStar) * tStar = 1 := by field_simp
    have h2 : -(1 / (1 + tStar) * tStar) + tStar / (1 + tStar) = 0 := by ring
    calc p = (1 / (1 + tStar) + 1 / (1 + tStar) * tStar) • p +
          (-(1 / (1 + tStar) * tStar) + tStar / (1 + tStar)) • v := by
          rw [h1, h2, one_smul, zero_smul, add_zero]
      _ = (1 / (1 + tStar)) • qStar + (tStar / (1 + tStar)) • v := by dsimp [qStar, q]; module
  have hpG : p ∈ G := by
    rw [hp_comb]
    exact (hG.1.convex hQ.convex) (hFG (intrinsicInterior_subset hqStar_intF)) hvG
      (by positivity) (by positivity) (by rw [← add_div, div_self (by positivity)])
  exact hG.2.2.1 (hG.1.eq_of_mem_intrinsicInterior hpG hp_int)

/-- **Single-vertex outward pulling**: any extreme point `v` of a full-dimensional polytope
`P ⊆ E` (`dim E ≥ 1`) can be moved outward to a point `v' ∉ P` avoiding any finite set `A` of
proper affine subspaces, preserving `(interior P').Nonempty` and `ext(P') = (ext(P) \ {v}) ∪ {v'}`
without decreasing `faceCount P j` for any `j` or total face count. -/
theorem exists_pulling_vertex {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hE : 1 ≤ Module.finrank ℝ E) {P : Set E} (hP : IsPolytope P)
    (hPint : (interior P).Nonempty) {v : E} (hv : v ∈ P.extremePoints ℝ)
    (A : Finset (AffineSubspace ℝ E)) (hA : ∀ a ∈ A, a ≠ ⊤) :
    ∃ v' : E,
      (∀ a ∈ A, v' ∉ (a : Set E)) ∧
      v' ∉ P ∧
      (convexHull ℝ (insert v' (P.extremePoints ℝ \ {v}))).extremePoints ℝ =
        insert v' (P.extremePoints ℝ \ {v}) ∧
      (interior (convexHull ℝ (insert v' (P.extremePoints ℝ \ {v})))).Nonempty ∧
      (∀ j : ℕ, faceCount P j ≤
        faceCount (convexHull ℝ (insert v' (P.extremePoints ℝ \ {v}))) j) ∧
      {F : Set E | IsFace P F}.ncard ≤
        {F : Set E | IsFace (convexHull ℝ (insert v' (P.extremePoints ℝ \ {v}))) F}.ncard := by
  classical
  let V : Finset E := hP.extremePoints_finite.toFinset
  have hV_coe : (V : Set E) = P.extremePoints ℝ := hP.extremePoints_finite.coe_toFinset
  have hPV : P = convexHull ℝ (V : Set E) := by rw [hV_coe]; exact hP.convexHull_extremePoints
  have hvV : v ∈ V := by change v ∈ (V : Set E); rwa [hV_coe]
  obtain ⟨p₀, hp₀_int⟩ := hPint
  obtain ⟨r, hr_pos, hball_int⟩ := Metric.isOpen_iff.mp isOpen_interior p₀ hp₀_int
  have hdim_P : affineDim P = Module.finrank ℝ E := by
    rw [affineDim_def, ← direction_affineSpan, Convex.isFullDimensional_iff.mp
      (hP.convex.interior_nonempty_iff_affineSpan_eq_top.mp ⟨p₀, hp₀_int⟩),
      AffineSubspace.direction_top, finrank_top]
  let allF : Finset (Set E) := hP.nonemptyFacesFinset
  let F0 : Finset (Set E) := allF.filter fun F ↦ F ≠ P ∧ v ∉ F
  let Fv : Finset (Set E) := allF.filter fun F ↦ F ≠ P ∧ v ∈ F ∧ 1 ≤ affineDim F
  have hexp_spec : ∀ F ∈ allF, F ≠ P →
      ∃ (l : StrongDual ℝ E) (c : ℝ), l ≠ 0 ∧ (∀ x ∈ P, l x ≤ c) ∧ F = {x ∈ P | l x = c} :=
    fun F hFm hne ↦ let hFa := hP.mem_nonemptyFacesFinset_iff.mp hFm
      exists_strongDual_eq_max_of_isFace hFa.1 hFa.2 hne
  choose lF cF hlF_ne hlF_le hFeqF using fun F (hF : F ∈ F0) ↦
    hexp_spec F (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hF).2.1
  choose lFv cFv hlFv_ne hlFv_le hFeqFv using fun F (hF : F ∈ Fv) ↦
    hexp_spec F (Finset.mem_filter.mp hF).1 (Finset.mem_filter.mp hF).2.1
  have hv_face : IsFace P {v} :=
    (hP.isFace_iff_isExtreme (convex_singleton v)).mpr (isExtreme_singleton.mpr hv)
  have hv_ne_P : ({v} : Set E) ≠ P := fun heq ↦ by
    have h := congrArg affineDim heq; rw [affineDim_singleton, hdim_P] at h; omega
  obtain ⟨Hv, hHv, hv_sub_Hv⟩ := exists_isFacet_superset hP hv_face (singleton_nonempty v) hv_ne_P
  obtain ⟨lHv, cHv, hlHv_ne, hlHv_le, hHv_eq⟩ :=
    exists_strongDual_eq_max_of_isFace hHv.1 hHv.2.1 hHv.2.2.1
  have hlHv_v : lHv v = cHv := ((Set.ext_iff.mp hHv_eq v).mp (hv_sub_Hv rfl)).2
  obtain ⟨H0, hH0, hv_not_H0⟩ := exists_isFacet_notMem_of_mem_extremePoints hP (by omega) hv
  have hH0_F0 : H0 ∈ F0 := Finset.mem_filter.mpr
    ⟨hP.mem_nonemptyFacesFinset_iff.mpr ⟨hH0.1, hH0.2.1⟩, hH0.2.2.1, hv_not_H0⟩
  have hGF_spec : ∀ F ∈ Fv, ∃ G : Set E, IsFacet F G ∧ v ∉ G := fun F hF ↦ by
    have hFm := Finset.mem_filter.mp hF; have hFa := hP.mem_nonemptyFacesFinset_iff.mp hFm.1
    exact exists_isFacet_notMem_of_mem_extremePoints (hP.of_isFace hFa.1) hFm.2.2.2
      (hFa.1.extremePoints_eq.symm ▸ ⟨hv, hFm.2.2.1⟩)
  choose GF hGF hv_not_GF using hGF_spec
  choose lGF dF hlGF_ne hlGF_le hGFeq using fun (F : Set E) (hF : F ∈ Fv) ↦
    exists_strongDual_eq_max_of_isFace (hGF F hF).1 (hGF F hF).2.1 (hGF F hF).2.2.1
  let δFv : Fv → ℝ := fun F ↦ cFv F.1 F.2 - lFv F.1 F.2 p₀
  have hδFv_pos : ∀ F : Fv, 0 < δFv F := fun F ↦
    sub_pos.mpr (apply_lt_of_mem_interior (hlFv_le F.1 F.2) (hlFv_ne F.1 F.2) hp₀_int)
  let r₁ : ℝ := finsetMinPos Fv.attach (fun F ↦ δFv F / (2 * (‖lFv F.1 F.2‖ + 1))) r
  have hr₁_le_r : r₁ ≤ r := finsetMinPos_le_init _ _ _
  have hr₁_pos : 0 < r₁ :=
    finsetMinPos_pos _ _ _ hr_pos fun F _ ↦ div_pos (hδFv_pos F) (by positivity)
  have hr₁_bound : ∀ F (hF : F ∈ Fv), ‖lFv F hF‖ * r₁ ≤ δFv ⟨F, hF⟩ / 2 := fun F hF ↦ by
    have hle := finsetMinPos_le_mem Fv.attach (fun G ↦ δFv G / (2 * (‖lFv G.1 G.2‖ + 1))) r
      (Finset.mem_attach _ ⟨F, hF⟩)
    have hp : (0 : ℝ) < ‖lFv F hF‖ + 1 := by positivity
    calc ‖lFv F hF‖ * r₁ ≤ (‖lFv F hF‖ + 1) * r₁ :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hr₁_pos.le
      _ ≤ (‖lFv F hF‖ + 1) * (δFv ⟨F, hF⟩ / (2 * (‖lFv F hF‖ + 1))) :=
          mul_le_mul_of_nonneg_left hle hp.le
      _ = δFv ⟨F, hF⟩ / 2 := by field_simp
  let ΔF : Fv → ℝ := fun F ↦ dF F.1 F.2 - lGF F.1 F.2 v
  have hΔF_pos : ∀ F : Fv, 0 < ΔF F := fun F ↦
    have hvF : v ∈ F.1 := (Finset.mem_filter.mp F.2).2.2.1
    sub_pos.mpr (lt_of_le_of_ne (hlGF_le F.1 F.2 v hvF) fun heq ↦
      hv_not_GF F.1 F.2 (by rw [hGFeq F.1 F.2]; exact ⟨hvF, heq⟩))
  let MF : Fv → ℝ := fun F ↦ ‖lGF F.1 F.2‖ * (‖v - p₀‖ + r₁) + 1
  have hMF_pos : ∀ F : Fv, 0 < MF F := fun F ↦ by positivity
  let γF : Fv → ℝ := fun F ↦
    let S_out := V.filter fun z ↦ z ∉ F.1
    if hS : S_out.Nonempty then S_out.inf' hS fun z ↦ cFv F.1 F.2 - lFv F.1 F.2 z else 1
  have hV_out_ne : ∀ F : Fv, (V.filter fun z ↦ z ∉ F.1).Nonempty := fun F ↦ by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hVF : (V : Set E) ⊆ F.1 := fun z hz ↦ by
      by_contra hnz; have : z ∈ V.filter fun w ↦ w ∉ F.1 := Finset.mem_filter.mpr ⟨hz, hnz⟩
      rw [hemp] at this; exact Finset.notMem_empty z this
    have hFa := hP.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp F.2).1
    exact (Finset.mem_filter.mp F.2).2.1
      (Subset.antisymm hFa.1.subset (hPV ▸ convexHull_min hVF (hFa.1.convex hP.convex)))
  have hγF_pos : ∀ F : Fv, 0 < γF F := fun F ↦ by
    dsimp [γF]; split_ifs with hS
    · rw [Finset.lt_inf'_iff]; intro z hz; have hz' := Finset.mem_filter.mp hz
      have hzP : z ∈ P := hPV ▸ subset_convexHull ℝ (V : Set E) hz'.1
      exact sub_pos.mpr (lt_of_le_of_ne (hlFv_le F.1 F.2 z hzP) fun heq ↦
        hz'.2 (by rw [hFeqFv F.1 F.2]; exact ⟨hzP, heq⟩))
    · exact absurd (hV_out_ne F) hS
  let NF : Fv → ℝ := fun F ↦ V.sup' ⟨v, hvV⟩ (fun z ↦ |lGF F.1 F.2 z - dF F.1 F.2|) + 1
  have hNF_pos : ∀ F : Fv, 0 < NF F := fun F ↦ by
    dsimp [NF]
    linarith [Finset.le_sup'_of_le (fun z ↦ |lGF F.1 F.2 z - dF F.1 F.2|) hvV (abs_nonneg _)]
  have hcF_v_pos : ∀ F : F0, 0 < cF F.1 F.2 - lF F.1 F.2 v := fun F ↦
    sub_pos.mpr (lt_of_le_of_ne (hlF_le F.1 F.2 v hv.1) fun heq ↦
      (Finset.mem_filter.mp F.2).2.2 (by rw [hFeqF F.1 F.2]; exact ⟨hv.1, heq⟩))
  let b0 : F0 → ℝ := fun F ↦
    (cF F.1 F.2 - lF F.1 F.2 v) / (2 * (‖lF F.1 F.2‖ * (‖v - p₀‖ + r₁) + 1))
  let b1 : Fv → ℝ := fun F ↦ ΔF F / (2 * MF F)
  let b2 : Fv → ℝ := fun F ↦ (γF F * ΔF F) / (2 * (3 * δFv F * NF F + 1))
  let ε0 : ℝ := finsetMinPos F0.attach b0 1
  let ε1 : ℝ := finsetMinPos Fv.attach b1 ε0
  let ε : ℝ := finsetMinPos Fv.attach b2 ε1
  have hε0_pos : 0 < ε0 := finsetMinPos_pos _ _ _ zero_lt_one fun F _ ↦
    div_pos (hcF_v_pos F) (by positivity)
  have hε1_pos : 0 < ε1 := finsetMinPos_pos _ _ _ hε0_pos fun F _ ↦
    div_pos (hΔF_pos F) (by positivity)
  have hε_pos : 0 < ε := finsetMinPos_pos _ _ _ hε1_pos fun F _ ↦ by
    have := hδFv_pos F; have := hNF_pos F
    exact div_pos (mul_pos (hγF_pos F) (hΔF_pos F)) (by positivity)
  have hε_b0 : ∀ F (hF : F ∈ F0), ε ≤ b0 ⟨F, hF⟩ := fun F hF ↦ (finsetMinPos_le_init _ _ _).trans
    ((finsetMinPos_le_init _ _ _).trans
      (finsetMinPos_le_mem F0.attach b0 1 (Finset.mem_attach _ ⟨F, hF⟩)))
  have hε_b1 : ∀ F (hF : F ∈ Fv), ε ≤ b1 ⟨F, hF⟩ := fun F hF ↦ (finsetMinPos_le_init _ _ _).trans
    (finsetMinPos_le_mem Fv.attach b1 ε0 (Finset.mem_attach _ ⟨F, hF⟩))
  have hε_b2 : ∀ F (hF : F ∈ Fv), ε ≤ b2 ⟨F, hF⟩ := fun F hF ↦
    finsetMinPos_le_mem Fv.attach b2 ε1 (Finset.mem_attach _ ⟨F, hF⟩)
  let U : Set E := Metric.ball (v + ε • (v - p₀)) (ε * r₁)
  have hU_ne : U.Nonempty := ⟨v + ε • (v - p₀), Metric.mem_ball_self (mul_pos hε_pos hr₁_pos)⟩
  have hU_conv : Convex ℝ U := convex_ball _ _
  have hU_span : affineSpan ℝ U = ⊤ := hU_conv.interior_nonempty_iff_affineSpan_eq_top.mp
    (by rw [Metric.isOpen_ball.interior_eq]; exact hU_ne)
  obtain ⟨v', hv'U, hv'n⟩ := Set.not_subset.mp <| not_subset_biUnion_proper_affineSubspace hU_ne
    hU_conv A fun a ha ↦ by rw [hU_span]; exact fun htop ↦ hA a ha (top_le_iff.mp htop)
  have hv'_notA : ∀ a ∈ A, v' ∉ (a : Set E) := fun a ha hmem ↦
    hv'n (Set.mem_iUnion₂.mpr ⟨a, ha, hmem⟩)
  have hp_mem : ∃ p ∈ Metric.ball p₀ r₁, v' = v + ε • (v - p) := by
    let p : E := v - ε⁻¹ • (v' - v); refine ⟨p, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hv'U ⊢
      have heq : p - p₀ = (-ε⁻¹) • (v' - (v + ε • (v - p₀))) := by
        dsimp [p]
        rw [neg_smul, smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hε_pos.ne']; module
      rw [heq, norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      calc ε⁻¹ * ‖v' - (v + ε • (v - p₀))‖ < ε⁻¹ * (ε * r₁) :=
            mul_lt_mul_of_pos_left hv'U (inv_pos.mpr hε_pos)
        _ = r₁ := by field_simp
    · dsimp [p]; rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hε_pos.ne', one_smul]; abel
  obtain ⟨p, hp_ball, hv'_eq⟩ := hp_mem
  have hp_int : p ∈ interior P := hball_int (Metric.ball_subset_ball hr₁_le_r hp_ball)
  have hvp_norm : ‖v - p‖ < ‖v - p₀‖ + r₁ := by
    rw [show v - p = (v - p₀) - (p - p₀) by abel]
    have h2 : ‖p - p₀‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
    exact (norm_sub_le _ _).trans_lt (add_lt_add_right h2 _)
  have hlHv_p : lHv p < cHv := apply_lt_of_mem_interior hlHv_le hlHv_ne hp_int
  have hlHv_v' : cHv < lHv v' := by
    rw [hv'_eq, map_add, map_smul, smul_eq_mul, map_sub, hlHv_v]; nlinarith
  have hv'_not_P : v' ∉ P := fun hv'P ↦ by linarith [hlHv_le v' hv'P]
  let V' : Set E := insert v' ((V : Set E) \ {v}); let P' : Set E := convexHull ℝ V'
  have hu_Hv : ∀ u ∈ V', lHv u ≤ lHv v' := by
    rintro u (rfl | ⟨huV, _⟩); · exact le_rfl
    exact (hlHv_le u (hPV ▸ subset_convexHull ℝ (V : Set E) huV)).trans hlHv_v'.le
  have hHv_ch := convexHull_inter_strongDual_eq V' lHv (lHv v') hu_Hv
  have hV'_Hv_eq : {u ∈ V' | lHv u = lHv v'} = {v'} := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, V']
    refine ⟨?_, fun h ↦ h ▸ ⟨Or.inl rfl, rfl⟩⟩
    rintro ⟨rfl | ⟨huV, _⟩, heq⟩; · rfl
    linarith [hlHv_le u (hPV ▸ subset_convexHull ℝ (V : Set E) huV)]
  have hface_v' : IsFace P' {v'} := by
    have h := hHv_ch.2.1; rwa [hHv_ch.2.2, hV'_Hv_eq, convexHull_singleton] at h
  have hv'_ext : v' ∈ P'.extremePoints ℝ := by
    have h1 : v' ∈ ({v'} : Set E).extremePoints ℝ :=
      mem_extremePoints_iff_left.mpr ⟨rfl, fun _ hx _ _ _ ↦ hx⟩
    rw [hface_v'.isExtreme.extremePoints_eq] at h1; exact h1.2
  have hlF_v'_lt : ∀ F (hF : F ∈ F0), lF F hF v' < cF F hF := fun F hF ↦ by
    rw [hv'_eq, map_add, map_smul, smul_eq_mul]
    have h1 : |lF F hF (v - p)| ≤ ‖lF F hF‖ * (‖v - p₀‖ + r₁) :=
      ((lF F hF).le_opNorm _).trans (mul_le_mul_of_nonneg_left hvp_norm.le (norm_nonneg _))
    have hpos : (0 : ℝ) < ‖lF F hF‖ * (‖v - p₀‖ + r₁) + 1 := by positivity
    have h3 : ε * (‖lF F hF‖ * (‖v - p₀‖ + r₁) + 1) ≤ (cF F hF - lF F hF v) / 2 :=
      (mul_le_mul_of_nonneg_right (hε_b0 F hF) hpos.le).trans (by dsimp [b0]; field_simp; rfl)
    have := (le_abs_self _).trans h1; nlinarith [hcF_v_pos ⟨F, hF⟩]
  have hF0_in_P' : ∀ F (hF : F ∈ F0), IsFace P' F ∧ v' ∉ F := fun F hF ↦ by
    have hlF_v' := hlF_v'_lt F hF
    have hu_F : ∀ u ∈ V', lF F hF u ≤ cF F hF := by
      rintro u (rfl | ⟨huV, _⟩); · exact hlF_v'.le
      exact hlF_le F hF u (hPV ▸ subset_convexHull ℝ (V : Set E) huV)
    have hF_ch := convexHull_inter_strongDual_eq V' (lF F hF) (cF F hF) hu_F
    have hV'_F_eq : {u ∈ V' | lF F hF u = cF F hF} = (V : Set E) ∩ F := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, V']
      refine ⟨?_, fun ⟨huV, huF⟩ ↦ ⟨Or.inr ⟨huV, fun heq ↦ (Finset.mem_filter.mp hF).2.2
        (heq ▸ huF)⟩, ((Set.ext_iff.mp (hFeqF F hF) u).mp huF).2⟩⟩
      rintro ⟨rfl | ⟨huV, _⟩, heq⟩; · linarith
      exact ⟨huV, (hFeqF F hF).symm ▸ ⟨hPV ▸ subset_convexHull ℝ (V : Set E) huV, heq⟩⟩
    have hFa := hP.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hF).1
    have hF_conv : F = convexHull ℝ ((V : Set E) ∩ F) := by
      rw [hV_coe]; exact hFa.1.eq_convexHull_extremePoints hP
    have hface_F : IsFace P' F := by
      have h := hF_ch.2.1; rwa [hF_ch.2.2, hV'_F_eq, ← hF_conv] at h
    exact ⟨hface_F, fun hv'F ↦ hv'_not_P (hFa.1.subset hv'F)⟩
  have hV'_ext : P'.extremePoints ℝ = V' := by
    refine Subset.antisymm extremePoints_convexHull_subset ?_
    rintro u (rfl | ⟨huV, huv⟩); · exact hv'_ext
    have hu_face : IsFace P {u} :=
      (hP.isFace_iff_isExtreme (convex_singleton u)).mpr (isExtreme_singleton.mpr (hV_coe ▸ huV))
    have hu_ne_P : ({u} : Set E) ≠ P := fun heq ↦ by
      have h := congrArg affineDim heq; rw [affineDim_singleton, hdim_P] at h; omega
    have hu_F0 : ({u} : Set E) ∈ F0 := Finset.mem_filter.mpr
      ⟨hP.mem_nonemptyFacesFinset_iff.mpr ⟨hu_face, singleton_nonempty u⟩,
        hu_ne_P, fun hmem ↦ huv (Set.mem_singleton_iff.mp hmem).symm⟩
    have h1 : u ∈ ({u} : Set E).extremePoints ℝ :=
      mem_extremePoints_iff_left.mpr ⟨rfl, fun _ hx _ _ _ ↦ hx⟩
    rw [(hF0_in_P' {u} hu_F0).1.isExtreme.extremePoints_eq] at h1; exact h1.2
  have hP'_int : (interior P').Nonempty := by
    have hH0_P' := (hF0_in_P' H0 hH0_F0).1; have hlH0_v' := hlF_v'_lt H0 hH0_F0
    have hv'_not_aff : v' ∉ affineSpan ℝ H0 := fun hv'_aff ↦ by
      have hconst := AffineMap.eqOn_affineSpan (f := (lF H0 hH0_F0).toAffineMap)
        (g := AffineMap.const ℝ E (cF H0 hH0_F0))
        (fun x hx ↦ ((Set.ext_iff.mp (hFeqF H0 hH0_F0) x).mp hx).2) hv'_aff
      change lF H0 hH0_F0 v' = cF H0 hH0_F0 at hconst; linarith
    have hdim_ins := affineDim_insert_eq_add_one hH0.2.1 hv'_not_aff
    have hdim_le : affineDim (insert v' H0) ≤ affineDim P' := Submodule.finrank_mono
      (vectorSpan_mono ℝ
        (Set.insert_subset_iff.mpr ⟨subset_convexHull ℝ V' (Or.inl rfl), hH0_P'.subset⟩))
    have hdim_P'_le : affineDim P' ≤ Module.finrank ℝ E := Submodule.finrank_le _
    have hdim_H0 : affineDim H0 + 1 = Module.finrank ℝ E := hH0.2.2.2.trans hdim_P
    have hdim_P'_top : Module.finrank ℝ (affineSpan ℝ P').direction = Module.finrank ℝ E := by
      rw [direction_affineSpan, ← affineDim_def]; omega
    exact (convex_convexHull ℝ V').interior_nonempty_iff_affineSpan_eq_top.mpr
      ((AffineSubspace.direction_eq_top_iff_of_nonempty
        ⟨v', subset_affineSpan ℝ P' (subset_convexHull ℝ V' (Or.inl rfl))⟩).mp
        (Submodule.eq_top_of_finrank_eq hdim_P'_top))
  have hP'_poly : IsPolytope P' := ⟨insert v' (V.erase v), by simp [P', V', hV_coe]⟩
  let αF : ∀ (F : Set E) (_ : F ∈ Fv), ℝ := fun F hF ↦
    (ε * (cFv F hF - lFv F hF p)) / (ΔF ⟨F, hF⟩ - ε * (lGF F hF v - lGF F hF p))
  have hFv_bounds : ∀ F (hF : F ∈ Fv),
      |ε * (lGF F hF v - lGF F hF p)| < ΔF ⟨F, hF⟩ / 2 ∧
      0 < ΔF ⟨F, hF⟩ - ε * (lGF F hF v - lGF F hF p) ∧
      0 < αF F hF ∧ αF F hF ≤ (3 * δFv ⟨F, hF⟩ / ΔF ⟨F, hF⟩) * ε := by
    intro F hF
    have h1 : |lGF F hF v - lGF F hF p| < MF ⟨F, hF⟩ := by
      have hn := ((lGF F hF).le_opNorm (v - p)).trans
        (mul_le_mul_of_nonneg_left hvp_norm.le (norm_nonneg _))
      rw [Real.norm_eq_abs, map_sub] at hn; dsimp [MF]; linarith
    have h3 : ε * MF ⟨F, hF⟩ ≤ ΔF ⟨F, hF⟩ / 2 :=
      (mul_le_mul_of_nonneg_right (hε_b1 F hF) (hMF_pos ⟨F, hF⟩).le).trans
        (by have := (hMF_pos ⟨F, hF⟩).ne'; dsimp [b1]; field_simp; rfl)
    have h4 : |ε * (lGF F hF v - lGF F hF p)| < ΔF ⟨F, hF⟩ / 2 := by
      rw [abs_mul, abs_of_pos hε_pos]; nlinarith
    have h5 : ΔF ⟨F, hF⟩ / 2 < ΔF ⟨F, hF⟩ - ε * (lGF F hF v - lGF F hF p) := by
      linarith [(le_abs_self _).trans_lt h4, neg_le_abs (ε * (lGF F hF v - lGF F hF p))]
    have hden_pos : 0 < ΔF ⟨F, hF⟩ - ε * (lGF F hF v - lGF F hF p) := by linarith [hΔF_pos ⟨F, hF⟩]
    have hnum_upper : cFv F hF - lFv F hF p ≤ (3 / 2) * δFv ⟨F, hF⟩ := by
      have hp_sub : ‖p - p₀‖ < r₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
      have hdiff := ((lFv F hF).le_opNorm (p - p₀)).trans
        (mul_le_mul_of_nonneg_left hp_sub.le (norm_nonneg _))
      rw [map_sub] at hdiff; linarith [abs_le.mp hdiff, hr₁_bound F hF]
    have hnum_pos : 0 < cFv F hF - lFv F hF p :=
      sub_pos.mpr (apply_lt_of_mem_interior (hlFv_le F hF) (hlFv_ne F hF) hp_int)
    have hα_pos : 0 < αF F hF := div_pos (mul_pos hε_pos hnum_pos) hden_pos
    have hα_le : αF F hF ≤ (3 * δFv ⟨F, hF⟩ / ΔF ⟨F, hF⟩) * ε := by
      have := hδFv_pos ⟨F, hF⟩; have := (hΔF_pos ⟨F, hF⟩).ne'; dsimp [αF]
      calc (ε * (cFv F hF - lFv F hF p)) / (ΔF ⟨F, hF⟩ - ε * (lGF F hF v - lGF F hF p))
          ≤ (ε * ((3 / 2) * δFv ⟨F, hF⟩)) / (ΔF ⟨F, hF⟩ / 2) :=
            div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hnum_upper hε_pos.le)
              (half_pos (hΔF_pos ⟨F, hF⟩)) h5.le
        _ = (3 * δFv ⟨F, hF⟩ / ΔF ⟨F, hF⟩) * ε := by field_simp
    exact ⟨h4, hden_pos, hα_pos, hα_le⟩
  let ψF : ∀ (F : Set E) (_ : F ∈ Fv), StrongDual ℝ E := fun F hF ↦ lFv F hF + αF F hF • lGF F hF
  have hFv_face : ∀ F (hF : F ∈ Fv),
      let Q := {z ∈ P' | ψF F hF z = cFv F hF + αF F hF * dF F hF}
      IsFace P' Q ∧ Q = convexHull ℝ (insert v' ((V : Set E) ∩ GF F hF)) ∧
      Q.extremePoints ℝ = insert v' ((V : Set E) ∩ GF F hF) ∧ affineDim Q = affineDim F := by
    intro F hF Q
    obtain ⟨hden_abs, hden_pos, hα_pos, hα_le⟩ := hFv_bounds F hF
    have hψ_v' : ψF F hF v' = cFv F hF + αF F hF * dF F hF := by
      have hvF : v ∈ F := (Finset.mem_filter.mp hF).2.2.1
      have hlF_v : lFv F hF v = cFv F hF := ((Set.ext_iff.mp (hFeqFv F hF) v).mp hvF).2
      dsimp [ψF]; simp only [add_apply, smul_apply, smul_eq_mul]
      rw [hv'_eq]; simp only [map_add, map_smul, map_sub, smul_eq_mul, hlF_v]
      have hα_eq : αF F hF * (ΔF ⟨F, hF⟩ - ε * (lGF F hF v - lGF F hF p)) =
          ε * (cFv F hF - lFv F hF p) := by dsimp [αF]; exact div_mul_cancel₀ _ hden_pos.ne'
      dsimp [ΔF] at hα_eq; linarith
    have hout_lt : ∀ u ∈ V, u ∉ F → ψF F hF u < cFv F hF + αF F hF * dF F hF := fun u huV huF ↦ by
      have hlFu_le : lFv F hF u ≤ cFv F hF - γF ⟨F, hF⟩ := by
        dsimp [γF]; split_ifs with hS
        · linarith [Finset.inf'_le (fun z ↦ cFv F hF - lFv F hF z)
            (show u ∈ V.filter fun z ↦ z ∉ F from Finset.mem_filter.mpr ⟨huV, huF⟩)]
        · exact absurd (hV_out_ne ⟨F, hF⟩) hS
      have hNF_ge : |lGF F hF u - dF F hF| + 1 ≤ NF ⟨F, hF⟩ := by
        dsimp [NF]; linarith [Finset.le_sup' (fun z ↦ |lGF F hF z - dF F hF|) huV]
      have hstep := linear_eps_step_lt hε_pos (hδFv_pos ⟨F, hF⟩) (hΔF_pos ⟨F, hF⟩)
        (hγF_pos ⟨F, hF⟩) (hNF_pos ⟨F, hF⟩) hα_le hα_pos.le hNF_ge (hε_b2 F hF)
      dsimp [ψF]; simp only [add_apply, smul_apply, smul_eq_mul]; linarith
    have hu_le : ∀ u ∈ V', ψF F hF u ≤ cFv F hF + αF F hF * dF F hF := by
      rintro u (rfl | ⟨huV, _⟩); · exact hψ_v'.le
      by_cases huF : u ∈ F
      · have hlFu := ((Set.ext_iff.mp (hFeqFv F hF) u).mp huF).2
        have hlGu := hlGF_le F hF u huF
        dsimp [ψF]; simp only [add_apply, smul_apply, smul_eq_mul]; nlinarith
      · exact (hout_lt u huV huF).le
    have hQ_ch := convexHull_inter_strongDual_eq V' (ψF F hF) (cFv F hF + αF F hF * dF F hF) hu_le
    have hV'_Q_eq : {u ∈ V' | ψF F hF u = cFv F hF + αF F hF * dF F hF} =
        insert v' ((V : Set E) ∩ GF F hF) := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_inter_iff, V']; constructor
      · rintro ⟨rfl | ⟨huV, _⟩, heq⟩; · exact Or.inl rfl
        refine Or.inr ⟨huV, ?_⟩; by_contra huG
        by_cases huF : u ∈ F
        · have hlFu := ((Set.ext_iff.mp (hFeqFv F hF) u).mp huF).2
          have hlGu : lGF F hF u < dF F hF := lt_of_le_of_ne (hlGF_le F hF u huF)
            fun hdeq ↦ huG ((hGFeq F hF).symm ▸ ⟨huF, hdeq⟩)
          dsimp [ψF] at heq; simp only [add_apply, smul_apply, smul_eq_mul] at heq; nlinarith
        · exact absurd heq (hout_lt u huV huF).ne
      · rintro (rfl | ⟨huV, huG⟩); · exact ⟨Or.inl rfl, hψ_v'⟩
        have huF : u ∈ F := (hGF F hF).1.subset huG
        refine ⟨Or.inr ⟨huV, fun heq ↦ hv_not_GF F hF (heq ▸ huG)⟩, ?_⟩
        dsimp [ψF]; simp only [add_apply, smul_apply, smul_eq_mul,
          ((Set.ext_iff.mp (hFeqFv F hF) u).mp huF).2, ((Set.ext_iff.mp (hGFeq F hF) u).mp huG).2]
    have hQ_eq : Q = convexHull ℝ (insert v' ((V : Set E) ∩ GF F hF)) := by
      have h := hQ_ch.2.2; rwa [hV'_Q_eq] at h
    have hQ_ext : Q.extremePoints ℝ = insert v' ((V : Set E) ∩ GF F hF) := by
      refine Subset.antisymm (hQ_eq ▸ extremePoints_convexHull_subset) ?_
      rw [hQ_ch.2.1.isExtreme.extremePoints_eq, hV'_ext]
      rintro u (rfl | ⟨huV, huG⟩)
      · exact ⟨by change u ∈ Q; rw [hQ_eq]; exact subset_convexHull ℝ _ (Or.inl rfl), Or.inl rfl⟩
      · exact ⟨by change u ∈ Q; rw [hQ_eq]; exact subset_convexHull ℝ _ (Or.inr ⟨huV, huG⟩),
          Or.inr ⟨huV, fun heq ↦ hv_not_GF F hF (heq ▸ huG)⟩⟩
    have hdim_Q : affineDim Q = affineDim F := by
      have hFa := hP.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hF).1
      have hG_eq : GF F hF = convexHull ℝ ((V : Set E) ∩ GF F hF) := by
        rw [hV_coe]; exact (hFa.1.trans hP (hGF F hF).1).eq_convexHull_extremePoints hP
      have hv'_lG : lGF F hF v' < dF F hF := by
        rw [hv'_eq, map_add, map_smul, map_sub, smul_eq_mul]
        have hlt : dF F hF - ΔF ⟨F, hF⟩ + ε * (lGF F hF v - lGF F hF p) < dF F hF := by
          linarith [(le_abs_self _).trans_lt hden_abs, hΔF_pos ⟨F, hF⟩]
        dsimp [ΔF] at hlt; linarith
      have hv'_not_affG : v' ∉ affineSpan ℝ (GF F hF) := fun hv'_aff ↦ by
        have hconst := AffineMap.eqOn_affineSpan (f := (lGF F hF).toAffineMap)
          (g := AffineMap.const ℝ E (dF F hF))
          (fun x hx ↦ ((Set.ext_iff.mp (hGFeq F hF) x).mp hx).2) hv'_aff
        change lGF F hF v' = dF F hF at hconst; linarith
      have hG_sub_Q : GF F hF ⊆ Q := by
        rw [hQ_eq]; nth_rw 1 [hG_eq]; exact convexHull_mono (Set.subset_insert v' _)
      have haff_Q : affineSpan ℝ Q = affineSpan ℝ (insert v' (GF F hF)) := by
        refine le_antisymm (affineSpan_le.mpr ?_) (affineSpan_le.mpr ?_)
        · rw [hQ_eq]; refine convexHull_min ?_ (affineSpan ℝ (insert v' (GF F hF))).convex
          rintro u (rfl | ⟨_, huG⟩); · exact subset_affineSpan ℝ _ (Or.inl rfl)
          exact subset_affineSpan ℝ _ (Or.inr huG)
        · rintro u (rfl | huG)
          · exact subset_affineSpan ℝ Q (hQ_eq ▸ subset_convexHull ℝ _ (Or.inl rfl))
          · exact subset_affineSpan ℝ Q (hG_sub_Q huG)
      rw [affineDim_def, ← direction_affineSpan, haff_Q, direction_affineSpan, ← affineDim_def,
        affineDim_insert_eq_add_one (hGF F hF).2.1 hv'_not_affG]
      exact (hGF F hF).2.2.2
    exact ⟨hQ_ch.2.1, hQ_eq, hQ_ext, hdim_Q⟩
  let Φ : Set E → Set E := fun F ↦
    if F = ∅ then ∅ else if F = P then P' else if v ∉ F then F else if F = {v} then {v'}
    else if hFv : F ∈ Fv then {z ∈ P' | ψF F hFv z = cFv F hFv + αF F hFv * dF F hFv} else ∅
  have hP_ne_emp : P ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨v, hv.1⟩
  have hΦ_emp : Φ ∅ = ∅ := by simp [Φ]
  have hΦ_P : Φ P = P' := by simp [Φ, hP_ne_emp]
  have hΦ_F0 : ∀ {F}, F ≠ ∅ → F ≠ P → v ∉ F → Φ F = F := fun h1 h2 h3 ↦ by simp [Φ, h1, h2, h3]
  have hΦ_v : Φ {v} = {v'} := by simp [Φ, Set.singleton_ne_empty v, hv_ne_P]
  have hdim_P' : affineDim P' = Module.finrank ℝ E := by
    rw [affineDim_def, ← direction_affineSpan, Convex.isFullDimensional_iff.mp
      (hP'_poly.convex.interior_nonempty_iff_affineSpan_eq_top.mp hP'_int),
      AffineSubspace.direction_top, finrank_top]
  have hΦ_Fv_eq : ∀ F (hF : IsFace P F), F ≠ ∅ → F ≠ P → v ∈ F → F ≠ {v} →
      ∃ hFv : F ∈ Fv, Φ F = {z ∈ P' | ψF F hFv z = cFv F hFv + αF F hFv * dF F hFv} :=
    fun F hF hne hP_eq hvF hsv ↦ by
      have hFv : F ∈ Fv := Finset.mem_filter.mpr
        ⟨hP.mem_nonemptyFacesFinset_iff.mpr ⟨hF, Set.nonempty_iff_ne_empty.mpr hne⟩,
          hP_eq, hvF, one_le_affineDim_of_ne_singleton hvF hsv⟩
      exact ⟨hFv, by simp [Φ, hne, hP_eq, hvF, hsv, hFv]⟩
  have hΦ_spec : ∀ F, IsFace P F → IsFace P' (Φ F) ∧ affineDim (Φ F) = affineDim F := fun F hF ↦ by
    by_cases h1 : F = ∅; · subst h1; rw [hΦ_emp]; exact ⟨isFace_empty P', rfl⟩
    by_cases h2 : F = P; · subst h2; rw [hΦ_P]; exact ⟨isFace_self P', hdim_P'.trans hdim_P.symm⟩
    have hFne : F.Nonempty := Set.nonempty_iff_ne_empty.mpr h1
    by_cases h3 : v ∉ F
    · have hFF0 : F ∈ F0 := Finset.mem_filter.mpr
        ⟨hP.mem_nonemptyFacesFinset_iff.mpr ⟨hF, hFne⟩, h2, h3⟩
      rw [hΦ_F0 h1 h2 h3]; exact ⟨(hF0_in_P' F hFF0).1, rfl⟩
    push Not at h3
    by_cases h4 : F = {v}
    · subst h4; rw [hΦ_v]; exact ⟨hface_v', by simp only [affineDim_singleton]⟩
    obtain ⟨hFFv, hΦ_eq⟩ := hΦ_Fv_eq F hF h1 h2 h3 h4
    rw [hΦ_eq]; exact ⟨(hFv_face F hFFv).1, (hFv_face F hFFv).2.2.2⟩
  have hΦ_inj : Set.InjOn Φ {F : Set E | IsFace P F} := fun F₁ hF₁ F₂ hF₂ heq ↦ by
    have hΦ_ne_emp : ∀ F, IsFace P F → Φ F = ∅ → F = ∅ := fun F hF h ↦ by
      by_contra hne
      by_cases hP_eq : F = P
      · subst hP_eq; rw [hΦ_P] at h
        exact hP'_int.ne_empty (Set.eq_empty_of_subset_empty (h ▸ interior_subset))
      by_cases hvF : v ∉ F; · rw [hΦ_F0 hne hP_eq hvF] at h; exact hne h
      push Not at hvF
      by_cases hsv : F = {v}; · subst hsv; rw [hΦ_v] at h; exact Set.singleton_ne_empty v' h
      obtain ⟨hFv, hΦ_eq⟩ := hΦ_Fv_eq F hF hne hP_eq hvF hsv
      have hv'_in := (hFv_face F hFv).2.1 ▸ subset_convexHull ℝ _ (Or.inl rfl)
      rw [← hΦ_eq, h] at hv'_in; exact hv'_in
    by_cases h1e : F₁ = ∅; · subst h1e; rw [hΦ_emp] at heq; exact (hΦ_ne_emp F₂ hF₂ heq.symm).symm
    by_cases h2e : F₂ = ∅; · subst h2e; rw [hΦ_emp] at heq; exact hΦ_ne_emp F₁ hF₁ heq
    have h1ne : F₁.Nonempty := Set.nonempty_iff_ne_empty.mpr h1e
    have h2ne : F₂.Nonempty := Set.nonempty_iff_ne_empty.mpr h2e
    have hdim_eq : affineDim F₁ = affineDim F₂ := by
      rw [← (hΦ_spec F₁ hF₁).2, heq, (hΦ_spec F₂ hF₂).2]
    by_cases h1P : F₁ = P
    · by_cases h2P : F₂ = P; · exact h1P.trans h2P.symm
      exfalso; have hlt := affineDim_lt_of_isFace_ne hP.convex hF₂ h2ne h2P
      rw [← hdim_eq, h1P] at hlt; exact lt_irrefl _ hlt
    by_cases h2P : F₂ = P
    · exfalso; have hlt := affineDim_lt_of_isFace_ne hP.convex hF₁ h1ne h1P
      rw [hdim_eq, h2P] at hlt; exact lt_irrefl _ hlt
    have hv'_iff : ∀ F (hF : IsFace P F), F ≠ ∅ → F ≠ P → (v' ∈ Φ F ↔ v ∈ F) :=
        fun F hF hne hP_eq ↦ by
      by_cases hvF : v ∉ F
      · have hFF0 : F ∈ F0 := Finset.mem_filter.mpr
          ⟨hP.mem_nonemptyFacesFinset_iff.mpr ⟨hF, Set.nonempty_iff_ne_empty.mpr hne⟩, hP_eq, hvF⟩
        rw [hΦ_F0 hne hP_eq hvF]
        exact ⟨fun hv'F ↦ absurd hv'F (hF0_in_P' F hFF0).2, fun hvF' ↦ absurd hvF' hvF⟩
      push Not at hvF; refine ⟨fun _ ↦ hvF, fun _ ↦ ?_⟩
      by_cases hsv : F = {v}; · subst hsv; rw [hΦ_v]; rfl
      obtain ⟨hFv, hΦ_eq⟩ := hΦ_Fv_eq F hF hne hP_eq hvF hsv
      rw [hΦ_eq]; exact (hFv_face F hFv).2.1 ▸ subset_convexHull ℝ _ (Or.inl rfl)
    have hv_equiv : v ∈ F₁ ↔ v ∈ F₂ := by rw [← hv'_iff F₁ hF₁ h1e h1P, heq, hv'_iff F₂ hF₂ h2e h2P]
    by_cases hv1 : v ∉ F₁
    · have hv2 : v ∉ F₂ := fun h ↦ hv1 (hv_equiv.mpr h)
      rwa [hΦ_F0 h1e h1P hv1, hΦ_F0 h2e h2P hv2] at heq
    push Not at hv1; have hv2 : v ∈ F₂ := hv_equiv.mp hv1
    by_cases hs1 : F₁ = {v}
    · have hdim0 : affineDim F₂ = 0 := by rw [← hdim_eq, hs1, affineDim_singleton]
      rw [affineDim_eq_zero_iff_subsingleton] at hdim0
      exact hs1.trans
        (Subset.antisymm (fun x hx ↦ hdim0 hx hv2) (Set.singleton_subset_iff.mpr hv2)).symm
    by_cases hs2 : F₂ = {v}
    · have hdim0 : affineDim F₁ = 0 := by rw [hdim_eq, hs2, affineDim_singleton]
      rw [affineDim_eq_zero_iff_subsingleton] at hdim0
      exact (Subset.antisymm (fun x hx ↦ hdim0 hx hv1)
        (Set.singleton_subset_iff.mpr hv1)).trans hs2.symm
    obtain ⟨hFv1, hΦ1⟩ := hΦ_Fv_eq F₁ hF₁ h1e h1P hv1 hs1
    obtain ⟨hFv2, hΦ2⟩ := hΦ_Fv_eq F₂ hF₂ h2e h2P hv2 hs2
    have hext_eq : (Φ F₁).extremePoints ℝ = (Φ F₂).extremePoints ℝ := congrArg (extremePoints ℝ) heq
    rw [hΦ1, (hFv_face F₁ hFv1).2.2.1, hΦ2, (hFv_face F₂ hFv2).2.2.1] at hext_eq
    have hVG_eq : (V : Set E) ∩ GF F₁ hFv1 = (V : Set E) ∩ GF F₂ hFv2 := by
      ext u; constructor <;> intro hu
      · rcases (hext_eq ▸ Or.inr hu : u ∈ insert v' ((V : Set E) ∩ GF F₂ hFv2)) with rfl | hmem
        · exact absurd hu.1 (fun h ↦ hv'_not_P (hPV ▸ subset_convexHull ℝ (V : Set E) h))
        · exact hmem
      · rcases (hext_eq.symm ▸ Or.inr hu : u ∈ insert v' ((V : Set E) ∩ GF F₁ hFv1)) with
            rfl | hmem
        · exact absurd hu.1 (fun h ↦ hv'_not_P (hPV ▸ subset_convexHull ℝ (V : Set E) h))
        · exact hmem
    have hG_eq : GF F₁ hFv1 = GF F₂ hFv2 := by
      have he1 := (hF₁.trans hP (hGF F₁ hFv1).1).eq_convexHull_extremePoints hP
      have he2 := (hF₂.trans hP (hGF F₂ hFv2).1).eq_convexHull_extremePoints hP
      rw [← hV_coe] at he1 he2; rw [he1, he2, hVG_eq]
    have haff_eq : ∀ F (hF : F ∈ Fv), affineSpan ℝ F = affineSpan ℝ (insert v (GF F hF)) :=
        fun F hF ↦ by
      have hFa := hP.mem_nonemptyFacesFinset_iff.mp (Finset.mem_filter.mp hF).1
      have hvF : v ∈ F := (Finset.mem_filter.mp hF).2.2.1
      have hv_not_affG : v ∉ affineSpan ℝ (GF F hF) := fun hv_aff ↦ hv_not_GF F hF
        ((IsPolytope.affineSpan_inter_eq_of_isFace (hP.of_isFace hFa.1) (hGF F hF).1
          (hGF F hF).2.1) ▸ ⟨hv_aff, hvF⟩)
      exact (affineSpan_insert_eq_of_dim_eq hvF (hGF F hF).1.subset (hGF F hF).2.1
        hv_not_affG (hGF F hF).2.2.2).symm
    have hinter1 := IsPolytope.affineSpan_inter_eq_of_isFace hP hF₁ h1ne
    have hinter2 := IsPolytope.affineSpan_inter_eq_of_isFace hP hF₂ h2ne
    rw [← hinter1, ← hinter2, haff_eq F₁ hFv1, haff_eq F₂ hFv2, hG_eq]
  have hface_card_le : {F : Set E | IsFace P F}.ncard ≤ {F : Set E | IsFace P' F}.ncard :=
    Set.ncard_le_ncard_of_injOn Φ (fun F hF ↦ (hΦ_spec F hF).1) hΦ_inj hP'_poly.finite_faces
  have hfaceCount_le : ∀ j : ℕ, faceCount P j ≤ faceCount P' j := fun j ↦ by
    have hmaps : Set.MapsTo Φ {F : Set E | IsKFace P j F} {F' : Set E | IsKFace P' j F'} := by
      intro F hF; have hspec := hΦ_spec F hF.1
      have hne' : (Φ F).Nonempty := by
        by_contra hne_emp; rw [Set.not_nonempty_iff_eq_empty] at hne_emp
        exact hF.2.1.ne_empty (hΦ_inj hF.1 (isFace_empty P) (hne_emp.trans hΦ_emp.symm))
      exact ⟨hspec.1, hne', by rw [hspec.2, hF.2.2]⟩
    have hfin' : {F' : Set E | IsKFace P' j F'}.Finite := hP'_poly.finite_faces.subset fun _ h ↦ h.1
    rw [faceCount_eq_ncard, faceCount_eq_ncard]
    exact Set.ncard_le_ncard_of_injOn Φ hmaps (fun _ h₁ _ h₂ heq ↦ hΦ_inj h₁.1 h₂.1 heq) hfin'
  rw [← hV_coe]; exact ⟨v', hv'_notA, hv'_not_P, hV'_ext, hP'_int, hfaceCount_le, hface_card_le⟩

/-- **Simplicial reduction by iterated vertex pulling**: every full-dimensional convex polytope
`P ⊆ E` (`dim E ≥ 1`) admits a simplicial convex polytope `Q ⊆ E` with nonempty interior, the same
number of extreme points, and at least as many faces of every dimension as `P`. -/
theorem exists_isSimplicialPolytope_faceCount_ge {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] (hE : 1 ≤ Module.finrank ℝ E) {P : Set E}
    (hP : IsPolytope P) (hPint : (interior P).Nonempty) :
    ∃ Q : Set E, IsSimplicialPolytope Q ∧ (interior Q).Nonempty ∧
      (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard ∧
      (∀ j : ℕ, faceCount P j ≤ faceCount Q j) ∧
      {F : Set E | IsFace P F}.ncard ≤ {F : Set E | IsFace Q F}.ncard := by
  classical
  let V := hP.extremePoints_finite.toFinset; let m : ℕ := V.card
  have hm_eq : m = (P.extremePoints ℝ).ncard := by
    rw [← hP.extremePoints_finite.coe_toFinset, Set.ncard_coe_finset]
  let e : V ≃ Fin m := V.equivFin; let x₀ : Fin m → E := fun j ↦ (e.symm j).1
  have hx₀_inj : Function.Injective x₀ := fun a b hab ↦ e.symm.injective (Subtype.ext hab)
  have hx₀_range : Set.range x₀ = P.extremePoints ℝ := by
    ext z; refine ⟨by rintro ⟨j, rfl⟩; exact hP.extremePoints_finite.coe_toFinset ▸ (e.symm j).2,
      fun hz ↦ ⟨e ⟨z, by change z ∈ (V : Set E); rwa [hP.extremePoints_finite.coe_toFinset]⟩,
        by simp [x₀]⟩⟩
  have hstep : ∀ i : ℕ, i ≤ m → ∃ x : Fin m → E,
      (interior (convexHull ℝ (Set.range x))).Nonempty ∧ Function.Injective x ∧
      (convexHull ℝ (Set.range x)).extremePoints ℝ = Set.range x ∧
      (∀ s : Finset (Fin m), (∀ j ∈ s, j.val < i) → s.card ≤ Module.finrank ℝ E + 1 →
        AffineIndependent ℝ (fun j : s ↦ x j.1)) ∧
      (∀ j : ℕ, faceCount P j ≤ faceCount (convexHull ℝ (Set.range x)) j) ∧
      {F : Set E | IsFace P F}.ncard ≤
        {F : Set E | IsFace (convexHull ℝ (Set.range x)) F}.ncard := by
    intro i; induction i with
    | zero =>
      intro _; have hP_eq : convexHull ℝ (Set.range x₀) = P := by
        rw [hx₀_range]; exact hP.convexHull_extremePoints.symm
      refine ⟨x₀, hP_eq ▸ hPint, hx₀_inj, by rw [hP_eq, hx₀_range], fun s hs _ ↦ ?_,
        fun _ ↦ hP_eq ▸ le_rfl, hP_eq ▸ le_rfl⟩
      have hs_emp : s = ∅ :=
        Finset.eq_empty_of_forall_notMem fun j hj ↦ by have := hs j hj; omega
      have : IsEmpty s := ⟨fun j ↦ by rw [hs_emp] at j; exact Finset.notMem_empty j.1 j.2⟩
      exact affineIndependent_of_subsingleton ℝ _
    | succ i ih =>
      intro hi_le
      obtain ⟨x, hx_int, hx_inj, hx_ext, hx_ind, hx_fc, hx_nc⟩ := ih (Nat.le_of_succ_le hi_le)
      let iFin : Fin m := ⟨i, hi_le⟩; let Pi : Set E := convexHull ℝ (Set.range x)
      have hPi_poly : IsPolytope Pi := ⟨Finset.univ.image x, by simp [Pi, Finset.coe_image]⟩
      let Isub : Finset (Finset (Fin m)) :=
        ((Finset.univ : Finset (Fin m)).erase iFin).powerset.filter
          fun s ↦ s.card ≤ Module.finrank ℝ E
      let A : Finset (AffineSubspace ℝ E) :=
        Isub.image fun s : Finset (Fin m) ↦ affineSpan ℝ (x '' (s : Set (Fin m)))
      have hA : ∀ a ∈ A, a ≠ ⊤ := by
        intro a ha; obtain ⟨s, hsI, rfl⟩ := Finset.mem_image.mp ha
        have hs_card : s.card ≤ Module.finrank ℝ E := (Finset.mem_filter.mp hsI).2
        by_cases hs_ne : s.Nonempty
        · obtain ⟨j₀, hj₀⟩ := hs_ne
          have hsub_span : vectorSpan ℝ (x '' (s : Set (Fin m))) ≤
              Submodule.span ℝ (Set.range fun j : (s.erase j₀) ↦ x j.1 - x j₀) := by
            rw [vectorSpan_def, Submodule.span_le]
            rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
            have hmem (c : Fin m) (hc : c ∈ s) : x c - x j₀ ∈
                Submodule.span ℝ (Set.range fun j : (s.erase j₀) ↦ x j.1 - x j₀) := by
              by_cases hcj : c = j₀; · subst hcj; simp
              exact Submodule.subset_span ⟨⟨c, Finset.mem_erase.mpr ⟨hcj, hc⟩⟩, rfl⟩
            simpa [vsub_eq_sub, sub_sub_sub_cancel_right] using
              Submodule.sub_mem _ (hmem a ha) (hmem b hb)
          have hfin_le : Module.finrank ℝ (vectorSpan ℝ (x '' (s : Set (Fin m)))) ≤
              (s.erase j₀).card := by
            refine (Submodule.finrank_mono hsub_span).trans ((finrank_span_le_card _).trans ?_)
            rw [Set.toFinset_range]
            exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_coe])
          have hcard_er : (s.erase j₀).card = s.card - 1 := Finset.card_erase_of_mem hj₀
          intro htop
          have hdir := congrArg AffineSubspace.direction htop
          rw [direction_affineSpan, AffineSubspace.direction_top] at hdir
          have hfr : Module.finrank ℝ (vectorSpan ℝ (x '' (s : Set (Fin m)))) =
              Module.finrank ℝ (⊤ : Submodule ℝ E) := by rw [hdir]
          rw [finrank_top] at hfr; omega
        · rw [Finset.not_nonempty_iff_eq_empty] at hs_ne; subst hs_ne
          simp only [Finset.coe_empty, Set.image_empty, AffineSubspace.span_empty]; exact bot_ne_top
      obtain ⟨v', hv'_notA, _, hV'_ext, hP'_int, hfc', hnc'⟩ :=
        exists_pulling_vertex hE hPi_poly hx_int (hx_ext ▸ Set.mem_range_self iFin) A hA
      let x' : Fin m → E := Function.update x iFin v'
      have hx'_range : Set.range x' = insert v' (Pi.extremePoints ℝ \ {x iFin}) := by
        rw [hx_ext]; ext z; refine ⟨?_, ?_⟩
        · rintro ⟨j, rfl⟩; by_cases hj : j = iFin; · subst hj; simp [x']
          simp only [x', Function.update_of_ne hj, Set.mem_insert_iff, Set.mem_sdiff,
            Set.mem_singleton_iff]; exact Or.inr ⟨⟨j, rfl⟩, fun heq ↦ hj (hx_inj heq)⟩
        · rintro (rfl | ⟨⟨j, rfl⟩, hne⟩); · exact ⟨iFin, by simp [x']⟩
          exact ⟨j, by simp [x', show j ≠ iFin from fun heq ↦ hne (heq ▸ rfl)]⟩
      have hv'_ne_x : ∀ b : Fin m, b ≠ iFin → v' ≠ x b := fun b hb heq ↦ by
        have hb_mem : ({b} : Finset (Fin m)) ∈ Isub := Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr
            (Finset.mem_erase.mpr ⟨hb, Finset.mem_univ b⟩)), by simpa using hE⟩
        have hb_aff : x b ∈ affineSpan ℝ (x '' (({b} : Finset (Fin m)) : Set (Fin m))) :=
          subset_affineSpan ℝ _ (Set.mem_image_of_mem x (Finset.mem_coe.mpr
            (Finset.mem_singleton_self b)))
        exact hv'_notA _ (Finset.mem_image.mpr ⟨{b}, hb_mem, rfl⟩) (heq ▸ hb_aff)
      have hx'_inj : Function.Injective x' := fun a b hab ↦ by
        by_cases ha : a = iFin <;> by_cases hb : b = iFin
        · rw [ha, hb]
        · subst ha; exact absurd (by simpa [x', hb] using hab) (hv'_ne_x b hb)
        · subst hb; exact absurd (by simpa [x', ha] using hab.symm) (hv'_ne_x a ha)
        · simp only [x', Function.update_of_ne ha, Function.update_of_ne hb] at hab
          exact hx_inj hab
      refine ⟨x', hx'_range ▸ hP'_int, hx'_inj, hx'_range ▸ hV'_ext, fun s hs_lt hs_card ↦ ?_,
        fun j ↦ (hx_fc j).trans (hx'_range ▸ hfc' j), hx_nc.trans (hx'_range ▸ hnc')⟩
      change AffineIndepOn ℝ x' (s : Set (Fin m))
      by_cases his : iFin ∈ s
      · let s' : Finset (Fin m) := s.erase iFin
        have hs'_lt : ∀ j ∈ s', j.val < i := fun j hj ↦ by
          have hj' := Finset.mem_erase.mp hj
          have h1 := hs_lt j hj'.2; have h2 : j.val ≠ i := fun heq ↦ hj'.1 (Fin.ext heq); omega
        have hs'_card : s'.card ≤ Module.finrank ℝ E := by
          have := Finset.card_erase_add_one his; dsimp [s']; omega
        have hs'_Isub : s' ∈ Isub := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun j hj ↦
          Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩, hs'_card⟩
        have hs'_ind' : AffineIndepOn ℝ x' (s' : Set (Fin m)) := by
          have hfun : (fun j : s' ↦ x' j.1) = (fun j : s' ↦ x j.1) :=
            funext fun j ↦ by simp [x', (Finset.mem_erase.mp j.2).1]
          change AffineIndependent ℝ (fun j : s' ↦ x' j.1); rw [hfun]
          exact hx_ind s' hs'_lt (hs'_card.trans (Nat.le_succ _))
        have hs_eq : (s : Set (Fin m)) = insert iFin (s' : Set (Fin m)) := by
          ext j; by_cases hj : j = iFin <;> simp [s', hj, his]
        rw [hs_eq]; refine hs'_ind'.insert ?_
        have himg_eq : x' '' (s' : Set (Fin m)) = x '' (s' : Set (Fin m)) :=
          Set.image_congr fun j hj ↦ by simp [x', (Finset.mem_erase.mp hj).1]
        rw [himg_eq, show x' iFin = v' by simp [x']]
        exact hv'_notA _ (Finset.mem_image.mpr ⟨s', hs'_Isub, rfl⟩)
      · have hs_lt' : ∀ j ∈ s, j.val < i := fun j hj ↦ Nat.lt_of_le_of_ne
          (Nat.le_of_lt_succ (hs_lt j hj)) fun h ↦ his ((Fin.ext h : j = iFin) ▸ hj)
        have hfun : (fun j : s ↦ x' j.1) = (fun j : s ↦ x j.1) := funext fun j ↦ by
          have hj_ne : j.1 ≠ iFin := fun heq ↦ his (heq ▸ j.2); simp [x', hj_ne]
        change AffineIndependent ℝ (fun j : s ↦ x' j.1); rw [hfun]; exact hx_ind s hs_lt' hs_card
  obtain ⟨x, hx_int, hx_inj, hx_ext, hx_ind, hx_fc, hx_nc⟩ := hstep m le_rfl
  let Q : Set E := convexHull ℝ (Set.range x)
  have hQ_simp : IsSimplicialPolytope Q :=
    isSimplicialPolytope_convexHull_of_affineIndependent fun s hs ↦ hx_ind s (fun j _ ↦ j.isLt) hs
  have hQ_card : (Q.extremePoints ℝ).ncard = (P.extremePoints ℝ).ncard := by
    rw [hx_ext, Set.ncard_range_of_injective hx_inj, Nat.card_eq_fintype_card, Fintype.card_fin,
      hm_eq]
  exact ⟨Q, hQ_simp, hx_int, hQ_card, hx_fc, hx_nc⟩

end VertexPulling

end PaperLib.Convex
