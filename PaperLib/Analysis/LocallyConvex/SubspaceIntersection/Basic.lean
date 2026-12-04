/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.SubspaceIntersection.Defs
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Topology.Algebra.Module.Complement

import PaperLib.Analysis.LocallyConvex.SubspaceIntersection.Metrizable
import PaperLib.Topology.Algebra.Group.BirkhoffKakutani
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Real.Cardinality

/-!
# Permanence, Biorthogonal Obstructions, and Dual/Hilbert Equivalences for `(C₀)`

This module establishes the permanence properties of
`PaperLib.Submodule.HasSubspaceIntersectionCard` and
`PaperLib.Submodule.HasCountableSubspaceIntersection`, the biorthogonal and Markushevich-basis
obstructions in general topological vector spaces, Hahn–Banach dual separability and reflexivity
obstructions, the Hilbert-space equivalence
`SeparableSpace H ↔ PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 H`, and separable-step
LF-space `(C₀)` permanence with a genuine non-metrizable strict LF-space witness:

1. **Permanence**: invariance under `ContinuousLinearEquiv`, hereditary permanence on closed (and
   general TVS) submodules, permanence under continuous linear surjections and quotients `E ⧸ F`,
   construction of `PaperLib.Submodule.complementEquivQuotient : G ≃L[𝕜] E ⧸ F` from topological
   complements, continuous complementary projections, or product decompositions `G × F ≃L[𝕜] E`,
   and countable-covering / LF-space inductive-limit permanence
   (`PaperLib.TVS.HasSeparableSteps.separableSpace` and
   `PaperLib.Submodule.HasCountableSubspaceIntersection.of_hasSeparableSteps`).
2. **Biorthogonal and Markushevich obstructions**: every continuous biorthogonal system in a
   separable first-countable TVS has countable index type, and any total continuous biorthogonal
   system (in particular, any `PaperLib.TVS.IsMarkushevichBasis`) of cardinality strictly exceeding
   `κ` refutes `(C_κ)` and `(C₀)`.
3. **Dual separability, reflexivity, and Hilbert spaces**: separability of `StrongDual 𝕜 E`
   implies separability of `E`, every non-separable reflexive normed space fails `(C₀)` under
   standard Lean axioms via Hahn–Banach, and a Hilbert space `H` is separable if and only if it
   satisfies `PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 H`.

## Main definitions

- `PaperLib.Submodule.complementEquivQuotient`: canonical continuous linear equivalence
  `G ≃L[𝕜] E ⧸ F` for a topological complement `G` of `F`.
- `PaperLib.Submodule.complementEquivQuotientOfProjections`: equivalence `G ≃L[𝕜] E ⧸ F` induced
  by complementary continuous linear projections.
- `PaperLib.Submodule.complementEquivQuotientOfProdEquiv`: equivalence `G ≃L[𝕜] E ⧸ F` induced by
  a topological product decomposition `G × F ≃L[𝕜] E`.

## Main results

- `PaperLib.Submodule.HasSubspaceIntersectionCard.of_continuousLinear_surjective`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.of_continuousLinearEquiv`,
  `PaperLib.ContinuousLinearEquiv.hasSubspaceIntersectionCard_iff`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_continuousLinear_surjective`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_continuousLinearEquiv`,
  `PaperLib.ContinuousLinearEquiv.hasCountableSubspaceIntersection_iff`
- `PaperLib.Submodule.HasSubspaceIntersectionCard.submodule_of_isClosed`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.submodule`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.submodule_of_isClosed`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.submodule`
- `PaperLib.Submodule.HasSubspaceIntersectionCard.quotient`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.quotient`,
  `PaperLib.Submodule.complementEquivQuotient_apply`,
  `PaperLib.Submodule.complementEquivQuotient_symm_apply`,
  `PaperLib.Submodule.isTopCompl_of_projections`,
  `PaperLib.Submodule.isTopCompl_of_prodEquiv`,
  `PaperLib.Submodule.HasSubspaceIntersectionCard.quotient_of_isTopCompl`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.quotient_of_isTopCompl`
- `PaperLib.Submodule.HasSubspaceIntersectionCard.of_countable_range_continuous`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_countable_range_continuous`,
  `PaperLib.TVS.HasSeparableSteps.separableSpace`,
  `PaperLib.Submodule.HasCountableSubspaceIntersection.of_hasSeparableSteps`,
  `PaperLib.IsFrechetSpace.hasSeparableSteps`
- `PaperLib.TVS.IsBiorthogonal.discreteTopology_range`,
  `PaperLib.TVS.IsBiorthogonal.countable_of_separableSpace_firstCountableTopology`,
  `PaperLib.TVS.IsBiorthogonal.not_hasSubspaceIntersectionCard_of_lt`,
  `PaperLib.TVS.IsMarkushevichBasis.not_hasSubspaceIntersectionCard_of_lt`,
  `PaperLib.TVS.IsMarkushevichBasis.not_hasCountableSubspaceIntersection_of_uncountable`
- `PaperLib.TopologicalSpace.SeparableSpace.of_strongDual`,
  `PaperLib.Reflexive.not_hasCountableSubspaceIntersection_of_not_separableSpace`,
  `PaperLib.Reflexive.separableSpace_iff_hasCountableSubspaceIntersection`,
  `PaperLib.InnerProductSpace.surjective_inclusionInDoubleDual'`,
  `PaperLib.InnerProductSpace.separableSpace_iff_hasCountableSubspaceIntersection`
- Witnesses: `PaperLib.TVS.exists_isMarkushevichBasis_euclideanSpace_fin_two`,
  `PaperLib.TVS.exists_forall_not_isBiorthogonal_euclideanSpace_fin_two`,
  `PaperLib.Submodule.hasCountableSubspaceIntersection_euclideanSpace_fin_two`,
  `PaperLib.Submodule.not_hasCountableSubspaceIntersection_lp_two_real_complex`,
  `PaperLib.TVS.hasSeparableSteps_euclideanSpace_fin_two`,
  `PaperLib.TVS.exists_strictLFSpace_hasSeparableSteps_not_firstCountable`

## References

- I. Singer, *Bases in Banach Spaces II*, Springer, 1981, DOI:10.1007/978-3-642-67844-8,
  ISBN:9783642678462.
- H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*, Springer,
  2010, DOI:10.1007/978-0-387-70914-7, ISBN:9780387709130.
- R. Ovsepian and A. Pełczyński, "On the existence of a fundamental total and bounded biorthogonal
  sequence in every separable Banach space, and related constructions of uniformly bounded
  orthonormal systems in L²", *Studia Mathematica* 54 (1975), no. 2, 149–159,
  DOI:10.4064/sm-54-2-149-159.
- N. J. Kalton, "Basic sequences in F-spaces and their applications", *Proceedings of the Edinburgh
  Mathematical Society* 19 (1974), no. 2, 151–167, DOI:10.1017/s0013091500010282.
- R. M. Young, "On complete biorthogonal systems", *Proceedings of the American Mathematical
  Society* 83 (1981), no. 3, 537–537, DOI:10.1090/s0002-9939-1981-0627686-9.
- W. Robertson, "Completions of Topological Vector Spaces", *Proceedings of the London Mathematical
  Society* (3) 8 (1958), no. 2, 242–257, DOI:10.1112/plms/s3-8.2.242.
-/

public section

open Cardinal Filter Function Set Topology

universe w u v k

/-! ### Permanence under equivalences, submodules, quotients, and complements -/

namespace PaperLib.Submodule

section EquivAndSurj

variable {𝕜 : Type w} {E : Type u} {F : Type v} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- Continuous linear surjections preserve `Submodule.HasSubspaceIntersectionCard` across
arbitrary universes. -/
theorem HasSubspaceIntersectionCard.of_continuousLinear_surjective {κ : Cardinal.{k}}
    (q : E →L[𝕜] F) (hq : Function.Surjective q) (hE : HasSubspaceIntersectionCard 𝕜 E κ) :
    HasSubspaceIntersectionCard 𝕜 F κ := by
  classical
  intro S hS_cl
  let M : S → Submodule 𝕜 E := fun N ↦ N.1.comap (q : E →ₗ[𝕜] F)
  have hM_cl : ∀ N : S, IsClosed (M N : Set E) := fun N ↦
    (hS_cl N.1 N.2).preimage q.continuous
  obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := hE.iInter M hM_cl
  let S₀ : Set (Submodule 𝕜 F) := Subtype.val '' I₀
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨N, -, rfl⟩
    exact N.2
  have hS₀_card : Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{v} κ :=
    (Cardinal.lift_le.mpr
      (Cardinal.mk_image_le (f := (Subtype.val : S → Submodule 𝕜 F)))).trans hI₀_card
  refine ⟨S₀, hS₀_sub, hS₀_card, le_antisymm (fun y hy ↦ ?_) (sInf_le_sInf hS₀_sub)⟩
  obtain ⟨x, rfl⟩ := hq y
  have hx0 : x ∈ ⋂ N ∈ I₀, (M N : Set E) := Set.mem_iInter₂.mpr fun N hN ↦
    Submodule.mem_sInf.mp hy N.1 ⟨N, hN, rfl⟩
  have hxAll : x ∈ ⋂ N : S, (M N : Set E) := hI₀_eq ▸ hx0
  rw [Submodule.mem_sInf]
  intro N hN
  exact Set.mem_iInter.mp hxAll ⟨N, hN⟩

/-- Continuous linear equivalences preserve `Submodule.HasSubspaceIntersectionCard`. -/
theorem HasSubspaceIntersectionCard.of_continuousLinearEquiv {κ : Cardinal.{k}}
    (e : E ≃L[𝕜] F) (hE : HasSubspaceIntersectionCard 𝕜 E κ) :
    HasSubspaceIntersectionCard 𝕜 F κ :=
  hE.of_continuousLinear_surjective e.toContinuousLinearMap e.surjective

/-- Continuous linear surjections preserve `Submodule.HasCountableSubspaceIntersection`. -/
theorem HasCountableSubspaceIntersection.of_continuousLinear_surjective (q : E →L[𝕜] F)
    (hq : Function.Surjective q) (hE : HasCountableSubspaceIntersection 𝕜 E) :
    HasCountableSubspaceIntersection 𝕜 F := by
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}] at hE
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, v, 0}]
  exact hE.of_continuousLinear_surjective q hq

/-- Continuous linear equivalences preserve `Submodule.HasCountableSubspaceIntersection`. -/
theorem HasCountableSubspaceIntersection.of_continuousLinearEquiv (e : E ≃L[𝕜] F)
    (hE : HasCountableSubspaceIntersection 𝕜 E) : HasCountableSubspaceIntersection 𝕜 F :=
  hE.of_continuousLinear_surjective e.toContinuousLinearMap e.surjective

end EquivAndSurj

section SubmodulePermanence

variable {𝕜 : Type w} {E : Type u} [Semiring 𝕜] [AddCommMonoid E] [Module 𝕜 E]
  [TopologicalSpace E]

/-- Closed submodules inherit `Submodule.HasSubspaceIntersectionCard` from the ambient space. -/
theorem HasSubspaceIntersectionCard.submodule_of_isClosed {κ : Cardinal.{k}}
    (hE : HasSubspaceIntersectionCard 𝕜 E κ) {F : Submodule 𝕜 E} (hF : IsClosed (F : Set E)) :
    HasSubspaceIntersectionCard 𝕜 F κ := by
  classical
  intro S hS_cl
  let M : S → Submodule 𝕜 E := fun N ↦ N.1.map F.subtype
  have hM_cl : ∀ N : S, IsClosed (M N : Set E) := fun N ↦ by
    change IsClosed (Subtype.val '' (N.1 : Set F))
    exact hF.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp (hS_cl N.1 N.2)
  obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := hE.iInter M hM_cl
  let S₀ : Set (Submodule 𝕜 F) := Subtype.val '' I₀
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨N, -, rfl⟩
    exact N.2
  have hS₀_card : Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{u} κ :=
    (Cardinal.lift_le.mpr
      (Cardinal.mk_image_le (f := (Subtype.val : S → Submodule 𝕜 F)))).trans hI₀_card
  refine ⟨S₀, hS₀_sub, hS₀_card, le_antisymm (fun x hx ↦ ?_) (sInf_le_sInf hS₀_sub)⟩
  have hx0 : (x : E) ∈ ⋂ N ∈ I₀, (M N : Set E) := Set.mem_iInter₂.mpr fun N hN ↦
    ⟨x, Submodule.mem_sInf.mp hx N.1 ⟨N, hN, rfl⟩, rfl⟩
  have hxAll : (x : E) ∈ ⋂ N : S, (M N : Set E) := hI₀_eq ▸ hx0
  rw [Submodule.mem_sInf]
  intro N hN
  obtain ⟨y, hyN, hy_eq⟩ := Set.mem_iInter.mp hxAll ⟨N, hN⟩
  exact Subtype.ext hy_eq ▸ hyN

/-- Closed submodules inherit `Submodule.HasCountableSubspaceIntersection` from the ambient
space. -/
theorem HasCountableSubspaceIntersection.submodule_of_isClosed
    (hE : HasCountableSubspaceIntersection 𝕜 E) {F : Submodule 𝕜 E} (hF : IsClosed (F : Set E)) :
    HasCountableSubspaceIntersection 𝕜 F := by
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}] at hE ⊢
  exact hE.submodule_of_isClosed hF

/-- Any submodule of a topological `𝕜`-module with continuous addition and scalar multiplication
inherits `Submodule.HasSubspaceIntersectionCard`. -/
theorem HasSubspaceIntersectionCard.submodule [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
    {κ : Cardinal.{k}} (hE : HasSubspaceIntersectionCard 𝕜 E κ) (F : Submodule 𝕜 E) :
    HasSubspaceIntersectionCard 𝕜 F κ := by
  classical
  intro S hS_cl
  let M : S → Submodule 𝕜 E := fun N ↦ (N.1.map F.subtype).topologicalClosure
  have hM_cl : ∀ N : S, IsClosed (M N : Set E) := fun N ↦
    (N.1.map F.subtype).isClosed_topologicalClosure
  obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := hE.iInter M hM_cl
  let S₀ : Set (Submodule 𝕜 F) := Subtype.val '' I₀
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨N, -, rfl⟩
    exact N.2
  have hS₀_card : Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{u} κ :=
    (Cardinal.lift_le.mpr
      (Cardinal.mk_image_le (f := (Subtype.val : S → Submodule 𝕜 F)))).trans hI₀_card
  refine ⟨S₀, hS₀_sub, hS₀_card, le_antisymm (fun x hx ↦ ?_) (sInf_le_sInf hS₀_sub)⟩
  have hx0 : (x : E) ∈ ⋂ N ∈ I₀, (M N : Set E) := Set.mem_iInter₂.mpr fun N hN ↦
    Submodule.le_topologicalClosure _ ⟨x, Submodule.mem_sInf.mp hx N.1 ⟨N, hN, rfl⟩, rfl⟩
  have hxAll : (x : E) ∈ ⋂ N : S, (M N : Set E) := hI₀_eq ▸ hx0
  rw [Submodule.mem_sInf]
  intro N hN
  have hx_cl : (x : E) ∈ closure (Subtype.val '' (N : Set F)) := by
    have hmem := Set.mem_iInter.mp hxAll ⟨N, hN⟩
    dsimp only [M] at hmem
    change (x : E) ∈ ((N.map F.subtype).topologicalClosure : Set E) at hmem
    rwa [Submodule.topologicalClosure_coe, Submodule.map_coe] at hmem
  have hx_sub : x ∈ closure (N : Set F) := by
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    exact hx_cl
  rwa [(hS_cl N hN).closure_eq] at hx_sub

/-- Any submodule of a topological `𝕜`-module with continuous addition and scalar multiplication
inherits `Submodule.HasCountableSubspaceIntersection`. -/
theorem HasCountableSubspaceIntersection.submodule [ContinuousAdd E] [ContinuousConstSMul 𝕜 E]
    (hE : HasCountableSubspaceIntersection 𝕜 E) (F : Submodule 𝕜 E) :
    HasCountableSubspaceIntersection 𝕜 F := by
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}] at hE ⊢
  exact hE.submodule F

end SubmodulePermanence

section QuotientAndComplements

variable {𝕜 : Type w} {E : Type u} [Ring 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- Every quotient `E ⧸ F` inherits `Submodule.HasSubspaceIntersectionCard` from `E`. -/
theorem HasSubspaceIntersectionCard.quotient {κ : Cardinal.{k}}
    (hE : HasSubspaceIntersectionCard 𝕜 E κ) (F : Submodule 𝕜 E) :
    HasSubspaceIntersectionCard 𝕜 (E ⧸ F) κ :=
  hE.of_continuousLinear_surjective F.mkQL F.mkQ_surjective

/-- Every quotient `E ⧸ F` inherits `Submodule.HasCountableSubspaceIntersection` from `E`. -/
theorem HasCountableSubspaceIntersection.quotient
    (hE : HasCountableSubspaceIntersection 𝕜 E) (F : Submodule 𝕜 E) :
    HasCountableSubspaceIntersection 𝕜 (E ⧸ F) :=
  hE.of_continuousLinear_surjective F.mkQL F.mkQ_surjective

/-- A continuous linear equivalence `e : G × F ≃L[𝕜] E` respecting the canonical inclusions exhibits
`F` and `G` as topological complements. -/
theorem isTopCompl_of_prodEquiv {F G : Submodule 𝕜 E} (e : (↥G × ↥F) ≃L[𝕜] E)
    (hG : ∀ g : G, e.toContinuousLinearMap (g, 0) = (g : E))
    (hF : ∀ f : F, e.toContinuousLinearMap (0, f) = (f : E)) : Submodule.IsTopCompl F G := by
  have he_add : ∀ g : G, ∀ f : F, e.toContinuousLinearMap (g, f) = (g : E) + (f : E) :=
    fun g f ↦ by
      have hsplit : (g, f) = (g, (0 : F)) + ((0 : G), f) := by ext <;> simp
      rw [hsplit, map_add, hG g, hF f]
  have hcompl : IsCompl F G := by
    refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]
      intro x hx
      rcases hx with ⟨hxF, hxG⟩
      have heq : e.toContinuousLinearMap (0, ⟨x, hxF⟩) =
          e.toContinuousLinearMap (⟨x, hxG⟩, 0) := by
        rw [hF, hG]
      have hinj := congrArg Prod.fst (e.injective heq)
      simpa using congrArg Subtype.val hinj.symm
    · rw [codisjoint_iff, eq_top_iff]
      intro x _
      have hx := e.apply_symm_apply x
      change e.toContinuousLinearMap (e.symm x) = x at hx
      rw [← hx, he_add (e.symm x).1 (e.symm x).2]
      exact add_mem (Submodule.mem_sup_right (e.symm x).1.2)
        (Submodule.mem_sup_left (e.symm x).2.2)
  rw [Submodule.IsCompl.isTopCompl_iff hcompl]
  have hproj : F.projection G hcompl = fun x : E ↦ ((e.symm x).2 : E) := by
    ext x
    have hx : x = ((e.symm x).1 : E) + ((e.symm x).2 : E) := by
      have hxa : e.toContinuousLinearMap (e.symm x) = x := e.apply_symm_apply x
      rw [← he_add (e.symm x).1 (e.symm x).2, hxa]
    conv_lhs => rw [hx, map_add]
    have h1 : F.projection G hcompl ((e.symm x).1 : E) = 0 :=
      Submodule.projection_apply_right hcompl (e.symm x).1
    have h2 : F.projection G hcompl ((e.symm x).2 : E) = ((e.symm x).2 : E) :=
      Submodule.projection_apply_left hcompl (e.symm x).2
    rw [h1, h2, zero_add]
  rw [hproj]
  exact continuous_subtype_val.comp (continuous_snd.comp e.symm.continuous)

variable [IsTopologicalAddGroup E]

/-- Canonical continuous linear equivalence `G ≃L[𝕜] E ⧸ F` identifying a topological complement
`G` of `F` with the quotient `E ⧸ F`. -/
@[expose]
noncomputable def complementEquivQuotient (F G : Submodule 𝕜 E) (h : Submodule.IsTopCompl F G) :
    G ≃L[𝕜] E ⧸ F :=
  (F.quotientEquivOfIsTopCompl G h).symm

@[simp, grind =]
theorem complementEquivQuotient_apply (F G : Submodule 𝕜 E) (h : Submodule.IsTopCompl F G)
    (y : G) : complementEquivQuotient F G h y = F.mkQ y :=
  rfl

@[simp, grind =]
theorem complementEquivQuotient_symm_apply (F G : Submodule 𝕜 E) (h : Submodule.IsTopCompl F G)
    (x : E ⧸ F) :
    (complementEquivQuotient F G h).symm x = F.quotientEquivOfIsTopCompl G h x :=
  rfl

/-- Complementary continuous linear projections `P_F, P_G : E →L[𝕜] E` (`P_F + P_G = 1`,
`P_F ∘L P_G = 0`, `range P_F = F`, `range P_G = G`) exhibit `F` and `G` as topological
complements. -/
theorem isTopCompl_of_projections {F G : Submodule 𝕜 E} (P_F P_G : E →L[𝕜] E)
    (hsum : P_F + P_G = ContinuousLinearMap.id 𝕜 E) (hcomp : P_F.comp P_G = 0)
    (hrF : LinearMap.range (P_F : E →ₗ[𝕜] E) = F)
    (hrG : LinearMap.range (P_G : E →ₗ[𝕜] E) = G) : Submodule.IsTopCompl F G := by
  have hidem : IsIdempotentElem P_F := by
    ext x
    have h1 := DFunLike.congr_fun hsum x
    have h2 := DFunLike.congr_fun hcomp x
    simp only [add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
      zero_apply] at h1 h2
    have h3 := congrArg P_F h1
    rw [map_add, h2, add_zero] at h3
    change P_F (P_F x) = P_F x
    exact h3
  have hker : LinearMap.ker (P_F : E →ₗ[𝕜] E) = G := by
    rw [← hrG]
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe]
    refine ⟨fun hx ↦ ⟨x, ?_⟩, ?_⟩
    · have h1 := DFunLike.congr_fun hsum x
      simp only [add_apply, ContinuousLinearMap.id_apply, hx, zero_add] at h1
      exact h1
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun hcomp y
  simpa only [hrF, hker] using ContinuousLinearMap.IsIdempotentElem.isTopCompl hidem

/-- Continuous linear equivalence `G ≃L[𝕜] E ⧸ F` arising from complementary continuous
projections `P_F` and `P_G`. -/
@[expose]
noncomputable def complementEquivQuotientOfProjections {F G : Submodule 𝕜 E} (P_F P_G : E →L[𝕜] E)
    (hsum : P_F + P_G = ContinuousLinearMap.id 𝕜 E) (hcomp : P_F.comp P_G = 0)
    (hrF : LinearMap.range (P_F : E →ₗ[𝕜] E) = F)
    (hrG : LinearMap.range (P_G : E →ₗ[𝕜] E) = G) : G ≃L[𝕜] E ⧸ F :=
  complementEquivQuotient F G (isTopCompl_of_projections P_F P_G hsum hcomp hrF hrG)

/-- Continuous linear equivalence `G ≃L[𝕜] E ⧸ F` arising from a topological product
decomposition `G × F ≃L[𝕜] E`. -/
@[expose]
noncomputable def complementEquivQuotientOfProdEquiv {F G : Submodule 𝕜 E}
    (e : (↥G × ↥F) ≃L[𝕜] E) (hG : ∀ g : G, e.toContinuousLinearMap (g, 0) = (g : E))
    (hF : ∀ f : F, e.toContinuousLinearMap (0, f) = (f : E)) : G ≃L[𝕜] E ⧸ F :=
  complementEquivQuotient F G (isTopCompl_of_prodEquiv e hG hF)

/-- Complemented quotient permanence for `HasSubspaceIntersectionCard` from a topological
complement `G`. -/
theorem HasSubspaceIntersectionCard.quotient_of_isTopCompl {κ : Cardinal.{k}}
    {F G : Submodule 𝕜 E} (h : Submodule.IsTopCompl F G) (hG : HasSubspaceIntersectionCard 𝕜 G κ) :
    HasSubspaceIntersectionCard 𝕜 (E ⧸ F) κ :=
  hG.of_continuousLinearEquiv (complementEquivQuotient F G h)

/-- Complemented quotient permanence for `HasCountableSubspaceIntersection` from a topological
complement `G`. -/
theorem HasCountableSubspaceIntersection.quotient_of_isTopCompl {F G : Submodule 𝕜 E}
    (h : Submodule.IsTopCompl F G) (hG : HasCountableSubspaceIntersection 𝕜 G) :
    HasCountableSubspaceIntersection 𝕜 (E ⧸ F) :=
  hG.of_continuousLinearEquiv (complementEquivQuotient F G h)

end QuotientAndComplements

section InductiveLimitPermanence

private theorem hasSubspaceIntersectionCard_of_countable_range_linear {𝕜 : Type w} {ι : Type*}
    {B : ι → Type*} {E : Type u} [Semiring 𝕜]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module 𝕜 (B i)] (tB : ∀ i, TopologicalSpace (B i))
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [Countable ι]
    {κ : Cardinal.{k}} (hκ : Cardinal.aleph0 ≤ κ)
    (f : ∀ i, B i →ₗ[𝕜] E) (hf_cont : ∀ i, @Continuous (B i) E (tB i) inferInstance (f i))
    (hcov : ∀ x : E, ∃ i y, f i y = x)
    (hB : ∀ i, @HasSubspaceIntersectionCard 𝕜 (B i) _ _ _ (tB i) κ) :
    HasSubspaceIntersectionCard 𝕜 E κ := by
  classical
  obtain ⟨i₀, _, _⟩ := hcov 0
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨g, hg⟩ := exists_surjective_nat ι
  intro S hS_cl
  let M : ∀ i : ι, S → Submodule 𝕜 (B i) := fun i N ↦ N.1.comap (f i)
  have hM_cl : ∀ i (N : S), @IsClosed (B i) (tB i) (M i N : Set (B i)) := fun i N ↦
    (hS_cl N.1 N.2).preimage (hf_cont i)
  choose I₀ hI₀_card hI₀_eq using fun i ↦
    @HasSubspaceIntersectionCard.iInter 𝕜 (B i) _ _ _ (tB i) κ (hB i) S (M i) (hM_cl i)
  let I_all : Set S := ⋃ n : ULift.{u, 0} ℕ, I₀ (g n.down)
  let S₀ : Set (Submodule 𝕜 E) := Subtype.val '' I_all
  have hS₀_sub : S₀ ⊆ S := by
    rintro _ ⟨N, -, rfl⟩
    exact N.2
  have hI_all_card : Cardinal.lift.{k} #I_all ≤ Cardinal.lift.{u} κ := by
    have h1' : #I_all ≤ Cardinal.sum (fun n : ULift.{u, 0} ℕ ↦ #(I₀ (g n.down))) :=
      Cardinal.mk_iUnion_le_sum_mk (f := fun n : ULift.{u, 0} ℕ ↦ I₀ (g n.down))
    have h1 : Cardinal.lift.{k} #I_all ≤
        Cardinal.sum (fun n : ULift.{u, 0} ℕ ↦ Cardinal.lift.{k} #(I₀ (g n.down))) := by
      simpa only [Cardinal.lift_sum] using Cardinal.lift_le.{k}.mpr h1'
    have h2 : Cardinal.sum (fun n : ULift.{u, 0} ℕ ↦ Cardinal.lift.{k} #(I₀ (g n.down))) ≤
        Cardinal.aleph0 * Cardinal.lift.{u} κ := by
      calc
        Cardinal.sum (fun n : ULift.{u, 0} ℕ ↦ Cardinal.lift.{k} #(I₀ (g n.down))) ≤
            Cardinal.sum (fun _ : ULift.{u, 0} ℕ ↦ Cardinal.lift.{u} κ) :=
          Cardinal.sum_le_sum _ _ fun n ↦ hI₀_card (g n.down)
        _ = Cardinal.lift.{k} #(ULift.{u, 0} ℕ) * Cardinal.lift.{u} κ := by
          simp [Cardinal.sum_const]
        _ = Cardinal.aleph0 * Cardinal.lift.{u} κ := by
          rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0, Cardinal.lift_aleph0]
    have hinf : Cardinal.aleph0 ≤ Cardinal.lift.{u} κ := by
      simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.mpr hκ
    have h3 : Cardinal.aleph0 * Cardinal.lift.{u} κ ≤
        Cardinal.lift.{u} κ * Cardinal.lift.{u} κ := mul_le_mul' hinf le_rfl
    rw [Cardinal.mul_eq_self hinf] at h3
    exact h1.trans (h2.trans h3)
  have hS₀_card : Cardinal.lift.{k} #S₀ ≤ Cardinal.lift.{u} κ :=
    (Cardinal.lift_le.mpr
      (Cardinal.mk_image_le (f := (Subtype.val : S → Submodule 𝕜 E)))).trans hI_all_card
  refine ⟨S₀, hS₀_sub, hS₀_card, le_antisymm (fun x hx ↦ ?_) (sInf_le_sInf hS₀_sub)⟩
  obtain ⟨i, y, rfl⟩ := hcov x
  obtain ⟨n, rfl⟩ := hg i
  have hy0 : y ∈ ⋂ N ∈ I₀ (g n), (M (g n) N : Set (B (g n))) := Set.mem_iInter₂.mpr fun N hN ↦
    Submodule.mem_sInf.mp hx N.1 ⟨N, Set.mem_iUnion.mpr ⟨⟨n⟩, hN⟩, rfl⟩
  have hyAll : y ∈ ⋂ N : S, (M (g n) N : Set (B (g n))) := (hI₀_eq (g n)) ▸ hy0
  rw [Submodule.mem_sInf]
  intro N hN
  exact Set.mem_iInter.mp hyAll ⟨N, hN⟩

/-- Countable-covering permanence for `Submodule.HasSubspaceIntersectionCard`: if `ℵ₀ ≤ κ` and
`E` is covered by the images of a countable family of continuous `𝕜`-linear maps `f i : B i →L[𝕜] E`
from spaces satisfying `(C_κ)`, then `E` satisfies `(C_κ)`. -/
theorem HasSubspaceIntersectionCard.of_countable_range_continuous {𝕜 : Type w} {ι : Type*}
    {B : ι → Type*} {E : Type u} [Semiring 𝕜]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module 𝕜 (B i)] [tB : ∀ i, TopologicalSpace (B i)]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [Countable ι]
    {κ : Cardinal.{k}} (hκ : Cardinal.aleph0 ≤ κ)
    (f : ∀ i, B i →L[𝕜] E) (hcov : ∀ x : E, ∃ i y, f i y = x)
    (hB : ∀ i, HasSubspaceIntersectionCard 𝕜 (B i) κ) :
    HasSubspaceIntersectionCard 𝕜 E κ :=
  hasSubspaceIntersectionCard_of_countable_range_linear tB hκ (fun i ↦ (f i : B i →ₗ[𝕜] E))
    (fun i ↦ (f i).continuous) hcov hB

/-- Countable-covering permanence for `Submodule.HasCountableSubspaceIntersection`. -/
theorem HasCountableSubspaceIntersection.of_countable_range_continuous {𝕜 : Type w} {ι : Type*}
    {B : ι → Type*} {E : Type u} [Semiring 𝕜]
    [∀ i, AddCommMonoid (B i)] [∀ i, Module 𝕜 (B i)] [∀ i, TopologicalSpace (B i)]
    [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E] [Countable ι]
    (f : ∀ i, B i →L[𝕜] E) (hcov : ∀ x : E, ∃ i y, f i y = x)
    (hB : ∀ i, HasCountableSubspaceIntersection 𝕜 (B i)) :
    HasCountableSubspaceIntersection 𝕜 E := by
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}]
  exact HasSubspaceIntersectionCard.of_countable_range_continuous le_rfl f hcov fun i ↦
    hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, _, 0}.mp (hB i)

end InductiveLimitPermanence

end PaperLib.Submodule

namespace PaperLib.ContinuousLinearEquiv

variable {𝕜 : Type w} {E : Type u} {F : Type v} [Semiring 𝕜]
  [AddCommMonoid E] [Module 𝕜 E] [TopologicalSpace E]
  [AddCommMonoid F] [Module 𝕜 F] [TopologicalSpace F]

/-- Invariance of `PaperLib.Submodule.HasSubspaceIntersectionCard` under
`ContinuousLinearEquiv`. -/
theorem hasSubspaceIntersectionCard_iff {κ : Cardinal.{k}} (e : E ≃L[𝕜] F) :
    PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ ↔
      PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 F κ :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

/-- Invariance of `PaperLib.Submodule.HasCountableSubspaceIntersection` under
`ContinuousLinearEquiv`. -/
theorem hasCountableSubspaceIntersection_iff (e : E ≃L[𝕜] F) :
    PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 E ↔
      PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 F :=
  ⟨fun h ↦ h.of_continuousLinearEquiv e, fun h ↦ h.of_continuousLinearEquiv e.symm⟩

end PaperLib.ContinuousLinearEquiv

section LFCountableIntersection

namespace PaperLib.TVS

/-- Every Hausdorff LF-space with separable Fréchet steps is separable. -/
theorem HasSeparableSteps.separableSpace {𝕜 : Type w} {E : Type u} [RCLike 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [tE : TopologicalSpace E] (h : HasSeparableSteps 𝕜 E) :
    TopologicalSpace.SeparableSpace E := by
  classical
  obtain ⟨-, step, u, hmono, hsup, -, hsep, -, htop⟩ := h
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hcont_sub : ∀ n : ℕ, @Continuous (step n) E (u n).toTopologicalSpace
      tE (step n).subtype := fun n ↦ by
    have hc := @TauCeti.FinalLocallyConvexTopology.continuous ℕ (fun n ↦ ↥(step n)) E
      _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ) n
    change @Continuous (step n) E (u n).toTopologicalSpace tE (step n).subtype
    rwa [htop]
  have hD : ∀ n : ℕ, ∃ D : Set (step n), D.Countable ∧
      @Dense (step n) (u n).toTopologicalSpace D := fun n ↦ by
    let _ : TopologicalSpace (step n) := (u n).toTopologicalSpace
    let _ : TopologicalSpace.SeparableSpace (step n) := hsep n
    exact TopologicalSpace.exists_countable_dense (step n)
  choose D hD_cnt hD_dense using hD
  let D_all : Set E := ⋃ n : ℕ, Subtype.val '' D n
  refine ⟨⟨D_all, Set.countable_iUnion fun n ↦ (hD_cnt n).image _, ?_⟩⟩
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro x
  have hx_mem : ∃ n : ℕ, x ∈ step n := by
    have hx_top : x ∈ (⨆ n, step n : Submodule 𝕜 E) := hsup.symm ▸ Submodule.mem_top
    exact (Submodule.mem_iSup_of_directed step hmono.directed_le).mp hx_top
  obtain ⟨n, hxn⟩ := hx_mem
  have hsub_cl : (Subtype.val : step n → E) '' @closure (step n) (u n).toTopologicalSpace (D n) ⊆
      closure D_all :=
    (@image_closure_subset_closure_image (step n) E (u n).toTopologicalSpace _ _ _
      (hcont_sub n)).trans
      (closure_mono (Set.subset_iUnion (fun m ↦ Subtype.val '' D m) n))
  refine hsub_cl ⟨⟨x, hxn⟩, ?_, rfl⟩
  rw [@Dense.closure_eq (step n) (u n).toTopologicalSpace (D n) (hD_dense n)]
  trivial

end PaperLib.TVS

namespace PaperLib.Submodule

/-- Every Hausdorff LF-space with separable Fréchet steps satisfies `(C₀)`. -/
theorem HasCountableSubspaceIntersection.of_hasSeparableSteps
    {𝕜 : Type w} {E : Type u} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [tE : TopologicalSpace E]
    (h : PaperLib.TVS.HasSeparableSteps 𝕜 E) : HasCountableSubspaceIntersection 𝕜 E := by
  obtain ⟨-, step, u, hmono, hsup, hfrechet, hsep, -, htop⟩ := h
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  have hcont : ∀ n : ℕ, @Continuous (step n) E (u n).toTopologicalSpace
      tE (step n).subtype := fun n ↦ by
    have hc := @TauCeti.FinalLocallyConvexTopology.continuous ℕ (fun n ↦ ↥(step n)) E
      _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ) n
    change @Continuous (step n) E (u n).toTopologicalSpace tE (step n).subtype
    rwa [htop]
  have hcov : ∀ x : E, ∃ (n : ℕ) (y : ↥(step n)), (step n).subtype y = x := fun x ↦ by
    have hx_top : x ∈ (⨆ n, step n : Submodule 𝕜 E) := hsup.symm ▸ Submodule.mem_top
    obtain ⟨n, hxn⟩ := (Submodule.mem_iSup_of_directed step hmono.directed_le).mp hx_top
    exact ⟨n, ⟨x, hxn⟩, rfl⟩
  have hB : ∀ n, @HasSubspaceIntersectionCard 𝕜 ↥(step n) _ _ _
      (u n).toTopologicalSpace (Cardinal.aleph0.{0}) := fun n ↦ by
    have hc0 := @HasCountableSubspaceIntersection.of_separable_isFrechetSpace 𝕜
      ↥(step n) _ _ _ (u n) (hfrechet n) (hsep n)
    exact (@hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u,
      0} 𝕜 ↥(step n) _ _ _ (u n).toTopologicalSpace).mp hc0
  rw [hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w, u, 0}]
  exact hasSubspaceIntersectionCard_of_countable_range_linear
    (B := fun n ↦ ↥(step n)) (fun n ↦ (u n).toTopologicalSpace) le_rfl
    (fun n ↦ (step n).subtype) hcont hcov hB

end PaperLib.Submodule

end LFCountableIntersection

/-! ### Biorthogonal and Markushevich-basis obstructions -/

namespace PaperLib.TVS

section BiorthogonalObstructions

variable {𝕜 : Type w} {E : Type u} {ι : Type v}
  [Semiring 𝕜] [Nontrivial 𝕜] [TopologicalSpace 𝕜] [T1Space 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]

/-- The primal range `Set.range x` of a `PaperLib.TVS.IsBiorthogonal` system over a nontrivial
`T1Space` semiring carries the discrete induced subspace topology. -/
theorem IsBiorthogonal.discreteTopology_range {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜}
    (h : IsBiorthogonal x xStar) : DiscreteTopology (Set.range x) := by
  rw [discreteTopology_iff_isOpen_singleton]
  rintro ⟨_, i, rfl⟩
  have hopen : IsOpen ((Subtype.val : Set.range x → E) ⁻¹' ((xStar i) ⁻¹' ({0}ᶜ : Set 𝕜))) :=
    (isOpen_compl_singleton.preimage (xStar i).continuous).preimage continuous_subtype_val
  convert hopen using 1
  ext ⟨_, j, rfl⟩
  simp only [Set.mem_singleton_iff, Set.mem_preimage, Set.mem_compl_iff, Subtype.ext_iff]
  refine ⟨fun hxj ↦ ?_, fun hne ↦ ?_⟩
  · rw [hxj, h.apply_same i]
    exact one_ne_zero
  · by_contra hxj
    exact hne (h.apply_ne fun heq ↦ hxj (heq ▸ rfl))

/-- **Countability of biorthogonal systems in separable first-countable TVSs**: every continuous
biorthogonal system in a separable first-countable topological additive group over a nontrivial
`T1Space` topological semiring (in particular, over a nontrivially normed field) has a countable
index type. -/
theorem IsBiorthogonal.countable_of_separableSpace_firstCountableTopology
    [IsTopologicalAddGroup E] [FirstCountableTopology E] [TopologicalSpace.SeparableSpace E]
    {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜} (h : IsBiorthogonal x xStar) : Countable ι := by
  have : TopologicalSpace.PseudoMetrizableSpace E :=
    TopologicalAddGroup.pseudoMetrizableSpace_of_firstCountableTopology
  let _ := TopologicalSpace.pseudoMetrizableSpaceUniformity E
  have := TopologicalSpace.pseudoMetrizableSpaceUniformity_countably_generated E
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have : DiscreteTopology (Set.range x) := h.discreteTopology_range
  have : Countable (Set.range x) :=
    TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  have hinj : Function.Injective (Set.rangeFactorization x) := fun _ _ hij ↦
    h.toModule.injective_left (congrArg Subtype.val hij)
  exact hinj.countable

/-- A total continuous biorthogonal system indexed by `ι` with
`Cardinal.lift.{v} κ < Cardinal.lift.{k} #ι` refutes
`PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ`. -/
theorem IsBiorthogonal.not_hasSubspaceIntersectionCard_of_lt {κ : Cardinal.{k}}
    {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜} (h : IsBiorthogonal x xStar)
    (htot : ∀ v : E, (∀ i, xStar i v = 0) → v = 0)
    (hcard : Cardinal.lift.{v} κ < Cardinal.lift.{k} #ι) :
    ¬ PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ := by
  intro hC
  let M : ι → Submodule 𝕜 E := fun i ↦ LinearMap.ker (xStar i : E →ₗ[𝕜] 𝕜)
  have hM_cl : ∀ i, IsClosed (M i : Set E) := fun i ↦ (xStar i).isClosed_ker
  obtain ⟨I₀, hI₀_card, hI₀_eq⟩ := hC.iInter M hM_cl
  have hI₀_univ : I₀ = Set.univ := by
    rw [Set.eq_univ_iff_forall]
    intro j
    by_contra hj
    have hxj_mem : x j ∈ ⋂ i ∈ I₀, (M i : Set E) := Set.mem_iInter₂.mpr fun i hi ↦ by
      have hij : i ≠ j := fun heq ↦ hj (heq ▸ hi)
      exact h.apply_ne hij
    have hxj_all : x j ∈ ⋂ i, (M i : Set E) := hI₀_eq ▸ hxj_mem
    have hxj_zero : x j = 0 := htot (x j) fun i ↦ Set.mem_iInter.mp hxj_all i
    exact h.toModule.ne_zero_left j hxj_zero
  have hcard_univ : #I₀ = #ι := by rw [hI₀_univ, Cardinal.mk_univ]
  exact not_le_of_gt hcard (hcard_univ ▸ hI₀_card)

/-- A TVS Markushevich basis indexed by `ι` with `Cardinal.lift.{v} κ < Cardinal.lift.{k} #ι`
refutes `PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ`. -/
theorem IsMarkushevichBasis.not_hasSubspaceIntersectionCard_of_lt {κ : Cardinal.{k}}
    {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜} (h : IsMarkushevichBasis x xStar)
    (hcard : Cardinal.lift.{v} κ < Cardinal.lift.{k} #ι) :
    ¬ PaperLib.Submodule.HasSubspaceIntersectionCard 𝕜 E κ :=
  h.isBiorthogonal.not_hasSubspaceIntersectionCard_of_lt h.2.2 hcard

/-- An uncountable TVS Markushevich basis refutes
`PaperLib.Submodule.HasCountableSubspaceIntersection`. -/
theorem IsMarkushevichBasis.not_hasCountableSubspaceIntersection_of_uncountable
    {x : ι → E} {xStar : ι → E →L[𝕜] 𝕜} (h : IsMarkushevichBasis x xStar)
    (hι : ¬ Countable ι) : ¬ PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 E := by
  rw [PaperLib.Submodule.hasCountableSubspaceIntersection_iff_hasSubspaceIntersectionCard_aleph0.{w,
    u, 0}]
  have hlt : Cardinal.lift.{v, 0} Cardinal.aleph0 < Cardinal.lift.{0} #ι := by
    simpa only [Cardinal.lift_aleph0, Cardinal.lift_uzero, ← not_le,
      Cardinal.mk_le_aleph0_iff] using hι
  exact h.not_hasSubspaceIntersectionCard_of_lt hlt

end BiorthogonalObstructions

section Witnesses

/-- Positive witness on `EuclideanSpace ℝ (Fin 2)` for `PaperLib.TVS.IsMarkushevichBasis`. -/
theorem exists_isMarkushevichBasis_euclideanSpace_fin_two :
    ∃ (x : Fin 2 → EuclideanSpace ℝ (Fin 2)) (xStar : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ),
      IsMarkushevichBasis x xStar :=
  let ⟨x, f, hf⟩ := NormedSpace.exists_isMarkushevichBasis_euclideanSpace_fin_two
  ⟨x, f, isMarkushevichBasis_iff_normedSpace.mpr hf⟩

/-- Negative witness on `EuclideanSpace ℝ (Fin 2)` showing `PaperLib.TVS.IsBiorthogonal` and
`PaperLib.TVS.IsMarkushevichBasis` are non-tautological on nonzero unit vectors. -/
theorem exists_forall_not_isBiorthogonal_euclideanSpace_fin_two :
    ∃ x : Fin 2 → EuclideanSpace ℝ (Fin 2), (∀ i, ‖x i‖ = 1) ∧
      (∀ xStar : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ¬ IsBiorthogonal x xStar) ∧
      (∀ xStar : Fin 2 → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ, ¬ IsMarkushevichBasis x xStar) :=
  let ⟨x, hx, hnb, _⟩ := NormedSpace.exists_forall_not_isBiorthogonal_euclideanSpace_fin_two
  ⟨x, hx, fun xStar hbi ↦ hnb xStar (isBiorthogonal_iff_normedSpace.mp hbi),
    fun xStar hmb ↦ hnb xStar (isBiorthogonal_iff_normedSpace.mp hmb.isBiorthogonal)⟩

end Witnesses

end PaperLib.TVS

/-! ### Dual separability, reflexivity obstruction, and Hilbert space characterization -/

namespace PaperLib.TopologicalSpace

/-- **Dual separability criterion**: if the strong dual `StrongDual 𝕜 E` of a normed `𝕜`-space
`E` (`𝕜 = ℝ` or `ℂ`) is separable, then `E` itself is separable. -/
theorem SeparableSpace.of_strongDual {𝕜 : Type w} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
      [_root_.TopologicalSpace.SeparableSpace (StrongDual 𝕜 E)] :
    _root_.TopologicalSpace.SeparableSpace E := by
  classical
  obtain ⟨D₀, hD₀_cnt, hD₀_dense⟩ :=
    _root_.TopologicalSpace.exists_countable_dense (StrongDual 𝕜 E)
  have hpick : ∀ f : D₀, ∃ x : E, ‖x‖ ≤ 1 ∧ ‖f.1‖ / 2 ≤ ‖f.1 x‖ := fun f ↦ by
    by_cases hf0 : f.1 = 0
    · exact ⟨0, by simp, by simp [hf0]⟩
    · have hnorm_pos : 0 < ‖f.1‖ := norm_pos_iff.mpr hf0
      obtain ⟨y, hy_norm, hy_val⟩ :=
        f.1.exists_lt_apply_of_lt_opNorm (by linarith : ‖f.1‖ / 2 < ‖f.1‖)
      exact ⟨y, hy_norm.le, hy_val.le⟩
  choose x_of hx_norm hx_val using hpick
  let S : Set E := Set.range x_of
  have hS_cnt : S.Countable := by
    have : Countable D₀ := hD₀_cnt.to_subtype
    exact Set.countable_range x_of
  let V : Submodule 𝕜 E := (Submodule.span 𝕜 S).topologicalClosure
  have hV_top : V = ⊤ := by
    rw [eq_top_iff]
    intro y _
    by_contra hyV
    let π : E →L[𝕜] E ⧸ V := V.mkQL
    have hnorm_pi : ‖π y‖ ≠ 0 := by
      change ‖(y : E ⧸ V.toAddSubgroup)‖ ≠ 0
      rw [QuotientAddGroup.norm_mk]
      intro hd0
      apply hyV
      have hcl : y ∈ closure (V : Set E) :=
        (Metric.mem_closure_iff_infDist_zero ⟨0, V.zero_mem⟩).mpr hd0
      exact (Submodule.isClosed_topologicalClosure _).closure_eq.subset hcl
    obtain ⟨g, hg_norm, hg_val⟩ := exists_dual_vector 𝕜 (π y) hnorm_pi
    let φ : StrongDual 𝕜 E := g.comp π
    have hφ_V : ∀ z ∈ V, φ z = 0 := fun z hz ↦ by
      have hpz : π z = 0 := (Submodule.Quotient.mk_eq_zero V).mpr hz
      simp [φ, hpz]
    have hφ_le : ‖φ‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦
      (g.le_opNorm (π v)).trans <| by
        rw [hg_norm, one_mul, one_mul]
        exact Submodule.Quotient.norm_mk_le V v
    have hφ_ge : 1 ≤ ‖φ‖ := by
      by_contra! hlt
      have hπy_pos : 0 < ‖π y‖ := lt_of_le_of_ne (norm_nonneg _) hnorm_pi.symm
      have hε : 0 < (1 - ‖φ‖) * ‖π y‖ := mul_pos (sub_pos.mpr hlt) hπy_pos
      obtain ⟨z, hz_mk, hz_norm⟩ := Submodule.Quotient.norm_mk_lt (π y) hε
      have hfz : φ z = ‖π y‖ := by
        change g (π z) = ‖π y‖
        rw [show π z = π y from hz_mk, hg_val]
      have h1 : ‖π y‖ ≤ ‖φ‖ * ‖z‖ := by
        calc
          ‖π y‖ = ‖(‖π y‖ : 𝕜)‖ := by rw [RCLike.norm_ofReal, abs_of_pos hπy_pos]
          _ = ‖φ z‖ := by rw [hfz]
          _ ≤ ‖φ‖ * ‖z‖ := φ.le_opNorm z
      have h2 : ‖φ‖ * ‖z‖ ≤ ‖φ‖ * ((2 - ‖φ‖) * ‖π y‖) := by
        gcongr
        linarith
      have hsq : 0 < (1 - ‖φ‖) ^ 2 * ‖π y‖ :=
        mul_pos (sq_pos_of_pos (sub_pos.mpr hlt)) hπy_pos
      nlinarith
    have hφ_norm : ‖φ‖ = 1 := le_antisymm hφ_le hφ_ge
    obtain ⟨f, hf_ball, hfD₀⟩ := hD₀_dense.inter_open_nonempty
      (Metric.ball φ (1 / 3)) Metric.isOpen_ball ⟨φ, Metric.mem_ball_self (by norm_num)⟩
    rw [Metric.mem_ball, dist_eq_norm] at hf_ball
    have hf_ge : 2 / 3 < ‖f‖ := by
      have htri := norm_sub_norm_le φ f
      rw [hφ_norm, norm_sub_rev] at htri
      linarith
    have hxf_mem : x_of ⟨f, hfD₀⟩ ∈ V :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨f, hfD₀⟩, rfl⟩)
    have hφ_xf : φ (x_of ⟨f, hfD₀⟩) = 0 := hφ_V _ hxf_mem
    have hfx_lt : ‖f (x_of ⟨f, hfD₀⟩)‖ < 1 / 3 := by
      calc
        ‖f (x_of ⟨f, hfD₀⟩)‖ = ‖(f - φ) (x_of ⟨f, hfD₀⟩)‖ := by simp [hφ_xf]
        _ ≤ ‖f - φ‖ * ‖x_of ⟨f, hfD₀⟩‖ := (f - φ).le_opNorm _
        _ ≤ ‖f - φ‖ * 1 := mul_le_mul_of_nonneg_left (hx_norm ⟨f, hfD₀⟩) (norm_nonneg _)
        _ = ‖f - φ‖ := mul_one _
        _ < 1 / 3 := hf_ball
    have hfx_ge : 1 / 3 < ‖f (x_of ⟨f, hfD₀⟩)‖ := by
      have h := hx_val ⟨f, hfD₀⟩
      linarith
    linarith
  have hsep : _root_.TopologicalSpace.IsSeparable (Set.univ : Set E) := by
    have hcoe : (V : Set E) = Set.univ := by rw [hV_top]; rfl
    rw [← hcoe, Submodule.topologicalClosure_coe]
    exact (hS_cnt.isSeparable.span (R := 𝕜)).closure
  have : _root_.TopologicalSpace.SeparableSpace (Set.univ : Set E) := hsep.separableSpace
  exact (Homeomorph.Set.univ E).surjective.denseRange.separableSpace
    (Homeomorph.Set.univ E).continuous

end PaperLib.TopologicalSpace

namespace PaperLib.Reflexive

/-- **Hahn–Banach reflexivity obstruction to `(C₀)`**: every non-separable reflexive normed space
over `ℝ` or `ℂ` fails `PaperLib.Submodule.HasCountableSubspaceIntersection` in Lean with standard
axioms. -/
theorem not_hasCountableSubspaceIntersection_of_not_separableSpace {𝕜 : Type w} {E : Type u}
    [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E))
    (hns : ¬ TopologicalSpace.SeparableSpace E) :
    ¬ PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 E := by
  intro hC₀
  let M : StrongDual 𝕜 E → Submodule 𝕜 E := fun f ↦ LinearMap.ker (f : E →ₗ[𝕜] 𝕜)
  have hM_cl : ∀ f, IsClosed (M f : Set E) := fun f ↦ f.isClosed_ker
  obtain ⟨D, hD_cnt, hD_eq⟩ := hC₀.iInter M hM_cl
  have hsep_pts : ∀ x : E, (∀ f ∈ D, f x = 0) → x = 0 := fun x hx ↦ by
    have hxD : x ∈ ⋂ f ∈ D, (M f : Set E) := Set.mem_iInter₂.mpr hx
    have hxAll : x ∈ ⋂ f : StrongDual 𝕜 E, (M f : Set E) := hD_eq ▸ hxD
    by_contra hx0
    obtain ⟨g, -, hgx⟩ := exists_dual_vector 𝕜 x (norm_ne_zero_iff.mpr hx0)
    have hmem := Set.mem_iInter.mp hxAll g
    change g x = 0 at hmem
    rw [hgx] at hmem
    exact norm_ne_zero_iff.mpr hx0 (RCLike.ofReal_eq_zero.mp hmem)
  let W : Submodule 𝕜 (StrongDual 𝕜 E) := (Submodule.span 𝕜 D).topologicalClosure
  have hW_top : W = ⊤ := by
    rw [eq_top_iff]
    intro φ _
    by_contra hφW
    let π := W.mkQL
    have hnorm_pi : ‖π φ‖ ≠ 0 := by
      change ‖(φ : StrongDual 𝕜 E ⧸ W.toAddSubgroup)‖ ≠ 0
      rw [QuotientAddGroup.norm_mk]
      intro hd0
      apply hφW
      have hcl : φ ∈ closure (W : Set (StrongDual 𝕜 E)) := by
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨w, hwW, hwdist⟩ := (Metric.infDist_lt_iff ⟨0, W.zero_mem⟩).mp
          (hd0.symm ▸ hε : Metric.infDist φ (W : Set (StrongDual 𝕜 E)) < ε)
        exact ⟨w, hwW, hwdist⟩
      exact (Submodule.isClosed_topologicalClosure _).closure_eq.subset hcl
    obtain ⟨Ψ, -, hΨ⟩ := exists_dual_vector 𝕜 (π φ) hnorm_pi
    let Φ : StrongDual 𝕜 (StrongDual 𝕜 E) := Ψ.comp π
    obtain ⟨x, hxΦ⟩ := href Φ
    have hxD : ∀ f ∈ D, f x = 0 := fun f hf ↦ by
      have h1 : Φ f = 0 := by
        have hfW : f ∈ W := Submodule.le_topologicalClosure _ (Submodule.subset_span hf)
        have hpf : π f = 0 := (Submodule.Quotient.mk_eq_zero W).mpr hfW
        simp [Φ, hpf]
      have h2 := DFunLike.congr_fun hxΦ f
      change NormedSpace.inclusionInDoubleDual 𝕜 E x f = Φ f at h2
      simpa only [NormedSpace.dual_def] using h2.trans h1
    have hx0 : x = 0 := hsep_pts x hxD
    have hΦ0 : Φ = 0 := by rw [← hxΦ, hx0, map_zero]
    have hΦφ : Φ φ = ‖π φ‖ := hΨ
    rw [hΦ0, zero_apply] at hΦφ
    exact hnorm_pi (RCLike.ofReal_eq_zero.mp hΦφ.symm)
  have hsep_dual : TopologicalSpace.SeparableSpace (StrongDual 𝕜 E) := by
    have hsep : TopologicalSpace.IsSeparable (Set.univ : Set (StrongDual 𝕜 E)) := by
      have hcoe : (W : Set (StrongDual 𝕜 E)) = Set.univ := by rw [hW_top]; rfl
      rw [← hcoe, Submodule.topologicalClosure_coe]
      exact (hD_cnt.isSeparable.span (R := 𝕜)).closure
    have : TopologicalSpace.SeparableSpace (Set.univ : Set (StrongDual 𝕜 E)) := hsep.separableSpace
    exact (Homeomorph.Set.univ (StrongDual 𝕜 E)).surjective.denseRange.separableSpace
      (Homeomorph.Set.univ (StrongDual 𝕜 E)).continuous
  exact hns (PaperLib.TopologicalSpace.SeparableSpace.of_strongDual (𝕜 := 𝕜) (E := E))

/-- A reflexive normed space over `ℝ` or `ℂ` is separable if and only if it satisfies
`PaperLib.Submodule.HasCountableSubspaceIntersection`. -/
theorem separableSpace_iff_hasCountableSubspaceIntersection {𝕜 : Type w} {E : Type u} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    (href : Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 E)) :
    TopologicalSpace.SeparableSpace E ↔ PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 E :=
  ⟨fun _ ↦ PaperLib.Submodule.HasCountableSubspaceIntersection.of_separable_seminormed,
    fun hC₀ ↦ by
      by_contra hns
      exact not_hasCountableSubspaceIntersection_of_not_separableSpace href hns hC₀⟩

end PaperLib.Reflexive

namespace PaperLib.InnerProductSpace

/-- Every Hilbert space over `ℝ` or `ℂ` is reflexive. -/
theorem surjective_inclusionInDoubleDual' {𝕜 : Type w} {H : Type u} [RCLike 𝕜]
    [NormedAddCommGroup H] [_root_.InnerProductSpace 𝕜 H] [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual 𝕜 H) := by
  intro Φ
  let ψ : StrongDual 𝕜 H :=
    { toFun := fun y ↦ starRingEnd 𝕜 (Φ (_root_.InnerProductSpace.toDual 𝕜 H y))
      map_add' := fun y₁ y₂ ↦ by simp
      map_smul' := fun c y ↦ by
        simp only [map_smulₛₗ, RingHom.id_apply, smul_eq_mul, map_mul, RCLike.conj_conj]
      cont := RCLike.continuous_conj.comp
        (Φ.continuous.comp (_root_.InnerProductSpace.toDual 𝕜 H).continuous) }
  refine ⟨(_root_.InnerProductSpace.toDual 𝕜 H).symm ψ, ContinuousLinearMap.ext fun f ↦ ?_⟩
  obtain ⟨y, rfl⟩ := (_root_.InnerProductSpace.toDual 𝕜 H).surjective f
  simp only [NormedSpace.dual_def, _root_.InnerProductSpace.toDual_apply_apply]
  rw [← inner_conj_symm, _root_.InnerProductSpace.toDual_symm_apply]
  change starRingEnd 𝕜 (starRingEnd 𝕜 (Φ (_root_.InnerProductSpace.toDual 𝕜 H y))) =
    Φ (_root_.InnerProductSpace.toDual 𝕜 H y)
  simp

/-- **Hilbert-space separability characterization**: a Hilbert space `H` over `ℝ` or `ℂ` is
separable if and only if it satisfies
`PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 H`. -/
theorem separableSpace_iff_hasCountableSubspaceIntersection {𝕜 : Type w} {H : Type u} [RCLike 𝕜]
    [NormedAddCommGroup H] [_root_.InnerProductSpace 𝕜 H] [CompleteSpace H] :
    TopologicalSpace.SeparableSpace H ↔ PaperLib.Submodule.HasCountableSubspaceIntersection 𝕜 H :=
  PaperLib.Reflexive.separableSpace_iff_hasCountableSubspaceIntersection
    surjective_inclusionInDoubleDual'

end PaperLib.InnerProductSpace

/-! ### Non-vacuity and sharpness witnesses -/

namespace PaperLib.Submodule

/-- Positive witness: `EuclideanSpace 𝕜 (Fin 2)` satisfies `(C₀)`. -/
theorem hasCountableSubspaceIntersection_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧
      HasCountableSubspaceIntersection 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  ⟨inferInstance, HasCountableSubspaceIntersection.of_separable_banach⟩

/-- Negative witness: the non-separable Hilbert space `lp (fun _ : ℝ ↦ ℂ) 2` fails `(C₀)` and
cannot carry separable Fréchet LF steps. -/
theorem not_hasCountableSubspaceIntersection_lp_two_real_complex :
    ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℝ ↦ ℂ) 2) ∧
      ¬ HasCountableSubspaceIntersection ℂ (lp (fun _ : ℝ ↦ ℂ) 2) ∧
      ¬ PaperLib.TVS.HasSeparableSteps ℂ (lp (fun _ : ℝ ↦ ℂ) 2) := by
  have hns : ¬ TopologicalSpace.SeparableSpace (lp (fun _ : ℝ ↦ ℂ) 2) := by
    intro hsep
    obtain ⟨D, hD_cnt, hD_dense⟩ := TopologicalSpace.exists_countable_dense (lp (fun _ : ℝ ↦ ℂ) 2)
    have hpick : ∀ t : ℝ, ∃ d : D, dist d.1 (lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)) < 1 / 2 :=
      fun t ↦ by
        obtain ⟨d, hd_ball, hdD⟩ := hD_dense.inter_open_nonempty
          (Metric.ball (lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)) (1 / 2)) Metric.isOpen_ball
          ⟨lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ), Metric.mem_ball_self (by norm_num)⟩
        exact ⟨⟨d, hdD⟩, Metric.mem_ball.mp hd_ball⟩
    choose φ hφ using hpick
    have hinj : Function.Injective φ := fun s t hst ↦ by
      by_contra hne
      have hdiff_ge : (1 : ℝ) ≤ dist (lp.single (E := fun _ : ℝ ↦ ℂ) 2 s (1 : ℂ))
          (lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)) := by
        rw [dist_eq_norm]
        have hle : ‖(lp.single (E := fun _ : ℝ ↦ ℂ) 2 s (1 : ℂ) -
            lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)) s‖ ≤
            ‖lp.single (E := fun _ : ℝ ↦ ℂ) 2 s (1 : ℂ) -
              lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)‖ :=
          lp.norm_apply_le_norm (E := fun _ : ℝ ↦ ℂ) (by norm_num) _ s
        rw [lp.coeFn_sub, Pi.sub_apply, lp.single_apply, lp.single_apply,
          Pi.single_eq_same, Pi.single_eq_of_ne hne, sub_zero, norm_one] at hle
        exact hle
      have htri := dist_triangle (lp.single (E := fun _ : ℝ ↦ ℂ) 2 s (1 : ℂ)) (φ s).1
        (lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ))
      have h1 : dist (lp.single (E := fun _ : ℝ ↦ ℂ) 2 s (1 : ℂ)) (φ s).1 < 1 / 2 := by
        rw [dist_comm]
        exact hφ s
      have h2 : dist (φ s).1 (lp.single (E := fun _ : ℝ ↦ ℂ) 2 t (1 : ℂ)) < 1 / 2 := hst ▸ hφ t
      linarith
    have : Countable D := hD_cnt.to_subtype
    exact Cardinal.not_countable_real (Set.countable_univ_iff.mpr hinj.countable)
  exact ⟨hns,
    fun hC₀ ↦ hns ((PaperLib.InnerProductSpace.separableSpace_iff_hasCountableSubspaceIntersection
      (𝕜 := ℂ)).mpr hC₀),
    fun hLF ↦ hns (PaperLib.TVS.HasSeparableSteps.separableSpace hLF)⟩

end PaperLib.Submodule

namespace PaperLib.IsFrechetSpace

/-- Every separable Fréchet space over `𝕜` (`ℝ` or `ℂ`) satisfies
`PaperLib.TVS.HasSeparableSteps 𝕜 E` via the constant filtration `step n = ⊤`. -/
theorem hasSeparableSteps {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [UniformSpace E] (h : _root_.IsFrechetSpace 𝕜 E) [TopologicalSpace.SeparableSpace E] :
    PaperLib.TVS.HasSeparableSteps 𝕜 E := by
  let _ : Module ℝ E := Module.compHom E (algebraMap ℝ 𝕜)
  let _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let step : ℕ → Submodule 𝕜 E := fun _ ↦ ⊤
  let u : ∀ n, UniformSpace (step n) := fun _ ↦ UniformSpace.comap Subtype.val ‹UniformSpace E›
  have hfrechet : ∀ n, @_root_.IsFrechetSpace 𝕜 (step n) _ _ _ (u n) := fun n ↦
    let _ := h.polynormableSpace
    let _ : IsUniformAddGroup E := h.isUniformAddGroup
    let _ : FirstCountableTopology E := h.firstCountableTopology
    let _ : T2Space E := h.t2Space
    let _ : CompleteSpace E := h.completeSpace
    h.submodule_of_isClosed isClosed_univ
  have hsep : ∀ n, @TopologicalSpace.SeparableSpace (step n) (u n).toTopologicalSpace := fun n ↦ by
    let _ : TopologicalSpace (step n) := (u n).toTopologicalSpace
    let e : E ≃ₜ step n :=
      { toFun := fun x ↦ ⟨x, trivial⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := continuous_id.subtype_mk _
        continuous_invFun := continuous_subtype_val }
    exact e.surjective.denseRange.separableSpace e.continuous
  refine ⟨h.t2Space, step, u, fun _ _ _ ↦ le_rfl, iSup_const, hfrechet, hsep,
    fun _ _ ↦ continuous_id, ?_⟩
  let _ := h.polynormableSpace
  let _ := h.isUniformAddGroup; let _ : ContinuousSMul 𝕜 E := inferInstance
  let _ : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  let _ : LocallyConvexSpace ℝ E := (PolynormableSpace.withSeminorms 𝕜 E).toLocallyConvexSpace
  let s : E →L[ℝ] ↥(step 0) :=
    { toFun := fun x ↦ ⟨x, trivial⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, cont := continuous_id.subtype_mk _ }
  exact (@TauCeti.FinalLocallyConvexTopology.eq_of_rightInverse ℕ (fun n ↦ ↥(step n)) E
    _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ)
    ‹UniformSpace E›.toTopologicalSpace _ _ _ (fun _ ↦ continuous_subtype_val) 0 s
    fun _ ↦ rfl).symm

end PaperLib.IsFrechetSpace

namespace PaperLib.TVS

/-- Positive LF-space witness: `EuclideanSpace 𝕜 (Fin 2)` has separable Fréchet LF steps. -/
theorem hasSeparableSteps_euclideanSpace_fin_two (𝕜 : Type*) [RCLike 𝕜] :
    Nontrivial (EuclideanSpace 𝕜 (Fin 2)) ∧
      HasSeparableSteps 𝕜 (EuclideanSpace 𝕜 (Fin 2)) :=
  ⟨inferInstance, PaperLib.IsFrechetSpace.hasSeparableSteps _root_.IsFrechetSpace.of_normed⟩

/-- Non-metrizable strict LF-space witness: equipping `ℕ →₀ ℂ` with the final locally convex
topology of the strictly increasing finite-dimensional filtration
`step n = {f : ℕ →₀ ℂ | ∀ k, n ≤ k → f k = 0}` yields a Hausdorff strict LF-space with separable
Fréchet steps that is separable and satisfies `(C₀)` yet is not first-countable (hence not
metrizable). -/
theorem exists_strictLFSpace_hasSeparableSteps_not_firstCountable :
    ∃ (t : TopologicalSpace (ℕ →₀ ℂ)) (step : ℕ → Submodule ℂ (ℕ →₀ ℂ))
      (u : ∀ n, UniformSpace ↥(step n)),
      StrictMono step ∧ ⨆ n, step n = ⊤ ∧
      t = @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) (ℕ →₀ ℂ)
        _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
        (fun n ↦ (step n).subtype.restrictScalars ℝ) ∧
      @_root_.IsStrictLFSpace ℂ (ℕ →₀ ℂ) _ _ _ _ _ t ∧
      @HasSeparableSteps ℂ (ℕ →₀ ℂ) _ _ _ t ∧
      @TopologicalSpace.SeparableSpace (ℕ →₀ ℂ) t ∧
      @PaperLib.Submodule.HasCountableSubspaceIntersection ℂ (ℕ →₀ ℂ) _ _ _ t ∧
      ¬ @FirstCountableTopology (ℕ →₀ ℂ) t := by
  classical
  let step : ℕ → Submodule ℂ (ℕ →₀ ℂ) := fun n ↦
    { carrier := { f : ℕ →₀ ℂ | ∀ k, n ≤ k → f k = 0 }
      zero_mem' := fun _ _ ↦ rfl
      add_mem' := fun hf hg k hk ↦ by simp [hf k hk, hg k hk]
      smul_mem' := fun c _ hf k hk ↦ by simp [hf k hk] }
  have hmono : Monotone step := fun m n hmn f hf k hk ↦ hf k (hmn.trans hk)
  have hstrict : StrictMono step := strictMono_nat_of_lt_succ fun n ↦ by
    refine lt_of_le_of_ne (hmono (Nat.le_succ n)) fun heq ↦ ?_
    have hmem : Finsupp.single n (1 : ℂ) ∈ step (n + 1) := fun k hk ↦
      Finsupp.single_eq_of_ne (by omega)
    have hzero : Finsupp.single n (1 : ℂ) n = 0 := (heq ▸ hmem) n le_rfl
    rw [Finsupp.single_eq_same] at hzero
    exact one_ne_zero hzero
  have hsup : ⨆ n, step n = ⊤ := by
    rw [eq_top_iff]
    intro f _
    let n : ℕ := f.support.sup id + 1
    refine Submodule.mem_iSup_of_mem n fun k hk ↦ ?_
    by_contra hfk
    have hle : k ≤ f.support.sup id := Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr hfk)
    omega
  let evalk : ℕ → (ℕ →₀ ℂ) →+ ℂ := fun k ↦
    { toFun := fun f ↦ f k
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have heval_sum : ∀ {n : ℕ} (v : Fin n → ℂ) (k : ℕ),
      (∑ i : Fin n, Finsupp.single i.1 (v i)) k = ∑ i : Fin n, Finsupp.single i.1 (v i) k :=
    fun {n} v k ↦ map_sum (evalk k) (fun i : Fin n ↦ Finsupp.single i.1 (v i)) Finset.univ
  let e : ∀ n : ℕ, ↥(step n) ≃ₗ[ℂ] (Fin n → ℂ) := fun n ↦
    { toFun := fun f i ↦ f.1 i.1
      invFun := fun v ↦ ⟨∑ i : Fin n, Finsupp.single i.1 (v i), fun k hk ↦ by
        rw [heval_sum]
        exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by omega)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun f ↦ by
        apply Subtype.ext
        ext k
        change (∑ i : Fin n, Finsupp.single i.1 (f.1 i.1)) k = f.1 k
        rw [heval_sum]
        by_cases hk : k < n
        · rw [Finset.sum_eq_single ⟨k, hk⟩]
          · simp
          · intro i _ hi
            exact Finsupp.single_eq_of_ne fun h ↦ hi (Fin.ext h.symm)
          · intro h
            exact absurd (Finset.mem_univ _) h
        · rw [f.2 k (Nat.le_of_not_lt hk)]
          exact Finset.sum_eq_zero fun i _ ↦ Finsupp.single_eq_of_ne (by omega)
      right_inv := fun v ↦ by
        funext j
        change (∑ i : Fin n, Finsupp.single i.1 (v i)) j.1 = v j
        rw [heval_sum, Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          exact Finsupp.single_eq_of_ne fun h ↦ hi (Fin.ext h.symm)
        · intro h
          exact absurd (Finset.mem_univ _) h }
  let instNorm : ∀ n : ℕ, NormedAddCommGroup ↥(step n) := fun n ↦
    NormedAddCommGroup.induced ↥(step n) (Fin n → ℂ) (e n).toAddMonoidHom (e n).injective
  let instSpace : ∀ n : ℕ, @NormedSpace ℂ ↥(step n) _ (instNorm n).toSeminormedAddCommGroup :=
    fun n ↦
      let _ := instNorm n
      NormedSpace.induced ℂ ↥(step n) (Fin n → ℂ) (e n).toLinearMap
  let u : ∀ n : ℕ, UniformSpace ↥(step n) := fun n ↦ (instNorm n).toUniformSpace
  have he_isom : ∀ n : ℕ,
      @Isometry ↥(step n) (Fin n → ℂ) (instNorm n).toPseudoEMetricSpace inferInstance (e n) :=
    fun n ↦ by
      let _ := instNorm n
      refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
      change dist x y = dist (e n x) (e n y)
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      rfl
  have hcomplete : ∀ n : ℕ, @CompleteSpace ↥(step n) (u n) := fun n ↦ by
    let _ := instNorm n
    refine ⟨fun {F} hF ↦ ?_⟩
    obtain ⟨y, hy⟩ := CompleteSpace.complete (hF.map (he_isom n).uniformContinuous)
    refine ⟨(e n).symm y, ?_⟩
    rw [(he_isom n).isUniformInducing.isInducing.nhds_eq_comap, LinearEquiv.apply_symm_apply]
    exact Filter.map_le_iff_le_comap.mp hy
  have hfrechet : ∀ n : ℕ, @_root_.IsFrechetSpace ℂ ↥(step n) _ _ _ (u n) := fun n ↦ by
    let _ := instNorm n
    let _ := instSpace n
    let _ := hcomplete n
    exact _root_.IsFrechetSpace.of_normed
  have hsep : ∀ n : ℕ, @TopologicalSpace.SeparableSpace ↥(step n) (u n).toTopologicalSpace :=
    fun n ↦ by
      let _ := instNorm n
      have : SecondCountableTopology ↥(step n) :=
        (he_isom n).isUniformInducing.isInducing.secondCountableTopology
      infer_instance
  have hinc_isom : ∀ n (h : step n ≤ step (n + 1)),
      @Isometry ↥(step n) ↥(step (n + 1)) (instNorm n).toPseudoEMetricSpace
        (instNorm (n + 1)).toPseudoEMetricSpace (Submodule.inclusion h) := fun n h ↦ by
    have hnorm : ∀ f : step n,
        ‖e (n + 1) (Submodule.inclusion h f)‖ = ‖e n f‖ := fun f ↦ by
      refine le_antisymm ?_ ?_
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        by_cases hi : i.1 < n
        · exact norm_le_pi_norm (e n f) ⟨i.1, hi⟩
        · have h0 : f.1 i.1 = 0 := f.2 i.1 (Nat.le_of_not_lt hi)
          change ‖f.1 i.1‖ ≤ ‖e n f‖
          rw [h0, norm_zero]
          exact norm_nonneg _
      · rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
        intro i
        exact norm_le_pi_norm (e (n + 1) (Submodule.inclusion h f)) i.castSucc
    let _ := instNorm n
    let _ := instNorm (n + 1)
    refine isometry_iff_dist_eq.mpr fun x y ↦ ?_
    rw [← (he_isom (n + 1)).dist_eq, ← (he_isom n).dist_eq, dist_eq_norm, dist_eq_norm,
      ← map_sub, ← map_sub, ← map_sub]
    exact hnorm (x - y)
  have hcont : ∀ n (h : step n ≤ step (n + 1)),
      @Continuous ↥(step n) ↥(step (n + 1)) (u n).toTopologicalSpace
        (u (n + 1)).toTopologicalSpace (Submodule.inclusion h) :=
    fun n h ↦ (hinc_isom n h).continuous
  have hinc_emb : ∀ k : ℕ,
      @Topology.IsEmbedding ↥(step k) ↥(step (k + 1)) (u k).toTopologicalSpace
        (u (k + 1)).toTopologicalSpace (Submodule.inclusion (hmono (Nat.le_succ k))) :=
    fun k ↦
      @Isometry.isEmbedding ↥(step k) ↥(step (k + 1))
        (instNorm k).toEMetricSpace (instNorm (k + 1)).toPseudoEMetricSpace
        (Submodule.inclusion (hmono (Nat.le_succ k)))
        (hinc_isom k (hmono (Nat.le_succ k)))
  let t : TopologicalSpace (ℕ →₀ ℂ) :=
    @TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) (ℕ →₀ ℂ)
      _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ)
  have ht2 : @T2Space (ℕ →₀ ℂ) t := by
    let _ : TopologicalSpace (ℕ →₀ ℂ) := t
    let coordRe : ℕ → (ℕ →₀ ℂ) →ₗ[ℝ] ℝ := fun m ↦
      { toFun := fun f ↦ (f m).re
        map_add' := fun f g ↦ by simp
        map_smul' := fun c f ↦ by simp }
    let coordIm : ℕ → (ℕ →₀ ℂ) →ₗ[ℝ] ℝ := fun m ↦
      { toFun := fun f ↦ (f m).im
        map_add' := fun f g ↦ by simp
        map_smul' := fun c f ↦ by simp }
    have hcoordRe_cont : ∀ m : ℕ, @Continuous (ℕ →₀ ℂ) ℝ t inferInstance (coordRe m) := fun m ↦
      (@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ (fun n ↦ ↥(step n))
        (ℕ →₀ ℂ) _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
        (fun n ↦ (step n).subtype.restrictScalars ℝ) ℝ _ _ _ _ _ _ ℝ _ _ _ _ _ _
        (coordRe m)).mpr fun k ↦ by
        let _ : TopologicalSpace ↥(step k) := (u k).toTopologicalSpace
        have he_cont : Continuous (e k) := (he_isom k).continuous
        by_cases hm : m < k
        · have hfun : ((coordRe m) ∘ (step k).subtype.restrictScalars ℝ) =
              fun f : step k ↦ (e k f ⟨m, hm⟩).re := rfl
          rw [hfun]
          exact (Complex.continuous_re.comp (continuous_apply ⟨m, hm⟩)).comp he_cont
        · have hfun : ((coordRe m) ∘ (step k).subtype.restrictScalars ℝ) =
              fun _ : step k ↦ (0 : ℝ) := by
            funext f
            change (f.1 m).re = 0
            rw [f.2 m (Nat.le_of_not_lt hm), Complex.zero_re]
          rw [hfun]
          exact continuous_const
    have hcoordIm_cont : ∀ m : ℕ, @Continuous (ℕ →₀ ℂ) ℝ t inferInstance (coordIm m) := fun m ↦
      (@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ (fun n ↦ ↥(step n))
        (ℕ →₀ ℂ) _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
        (fun n ↦ (step n).subtype.restrictScalars ℝ) ℝ _ _ _ _ _ _ ℝ _ _ _ _ _ _
        (coordIm m)).mpr fun k ↦ by
        let _ : TopologicalSpace ↥(step k) := (u k).toTopologicalSpace
        have he_cont : Continuous (e k) := (he_isom k).continuous
        by_cases hm : m < k
        · have hfun : ((coordIm m) ∘ (step k).subtype.restrictScalars ℝ) =
              fun f : step k ↦ (e k f ⟨m, hm⟩).im := rfl
          rw [hfun]
          exact (Complex.continuous_im.comp (continuous_apply ⟨m, hm⟩)).comp he_cont
        · have hfun : ((coordIm m) ∘ (step k).subtype.restrictScalars ℝ) =
              fun _ : step k ↦ (0 : ℝ) := by
            funext f
            change (f.1 m).im = 0
            rw [f.2 m (Nat.le_of_not_lt hm), Complex.zero_im]
          rw [hfun]
          exact continuous_const
    refine @T2Space.mk (ℕ →₀ ℂ) t fun f g hne ↦ ?_
    have hcoord_ne : ∃ m : ℕ, f m ≠ g m := by
      by_contra! hall
      exact hne (Finsupp.ext hall)
    obtain ⟨m, hm⟩ := hcoord_ne
    have hre_or_im : (f m).re ≠ (g m).re ∨ (f m).im ≠ (g m).im := by
      by_contra! hboth
      exact hm (Complex.ext hboth.1 hboth.2)
    rcases hre_or_im with hre | him
    · obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation hre
      exact ⟨coordRe m ⁻¹' U, coordRe m ⁻¹' V,
        hUo.preimage (hcoordRe_cont m), hVo.preimage (hcoordRe_cont m),
        hfU, hgV, hUV.preimage (coordRe m)⟩
    · obtain ⟨U, V, hUo, hVo, hfU, hgV, hUV⟩ := t2_separation him
      exact ⟨coordIm m ⁻¹' U, coordIm m ⁻¹' V,
        hUo.preimage (hcoordIm_cont m), hVo.preimage (hcoordIm_cont m),
        hfU, hgV, hUV.preimage (coordIm m)⟩
  have hstrictLF : @_root_.IsStrictLFSpace ℂ (ℕ →₀ ℂ) _ _ _ _ _ t :=
    ⟨ht2, step, hmono, u, hsup, hfrechet, hinc_emb, rfl⟩
  have hsepSteps : @HasSeparableSteps ℂ (ℕ →₀ ℂ) _ _ _ t :=
    @HasSeparableSteps.of_finalLocallyConvexTopology ℂ (ℕ →₀ ℂ) _ _ _ _ _ t ht2
      step u hmono hsup hfrechet hsep hcont rfl
  have hsepSpace : @TopologicalSpace.SeparableSpace (ℕ →₀ ℂ) t :=
    @HasSeparableSteps.separableSpace ℂ (ℕ →₀ ℂ) _ _ _ t hsepSteps
  have hC₀ : @PaperLib.Submodule.HasCountableSubspaceIntersection ℂ (ℕ →₀ ℂ) _ _ _ t :=
    @PaperLib.Submodule.HasCountableSubspaceIntersection.of_hasSeparableSteps ℂ (ℕ →₀ ℂ)
      _ _ _ t hsepSteps
  have hnotFC : ¬ @FirstCountableTopology (ℕ →₀ ℂ) t := by
    intro hfc
    have hsmulR : @ContinuousSMul ℝ (ℕ →₀ ℂ) _ _ t := by
      change @ContinuousSMul ℝ (ℕ →₀ ℂ) _ _
        (@TauCeti.finalLocallyConvexTopology ℕ (fun n ↦ ↥(step n)) (ℕ →₀ ℂ)
          _ _ (fun n ↦ (u n).toTopologicalSpace) _ _ (fun n ↦ (step n).subtype.restrictScalars ℝ))
      infer_instance
    obtain ⟨V, hV⟩ := @Filter.exists_antitone_basis (ℕ →₀ ℂ) (@nhds (ℕ →₀ ℂ) t 0)
      (hfc.nhds_generated_countable 0)
    have hpick : ∀ n : ℕ, ∃ r : ℝ, 0 < r ∧ r • Finsupp.single n (1 : ℂ) ∈ V n := fun n ↦ by
      let _ : TopologicalSpace (ℕ →₀ ℂ) := t
      have hg_cont : Continuous (fun c : ℝ ↦ c • Finsupp.single n (1 : ℂ)) :=
        continuous_id.smul continuous_const
      have hpre : (fun c : ℝ ↦ c • Finsupp.single n (1 : ℂ)) ⁻¹' V n ∈ 𝓝 (0 : ℝ) :=
        hg_cont.continuousAt.preimage_mem_nhds (by simpa [zero_smul] using hV.mem n)
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hpre
      refine ⟨ε / 2, half_pos hε, hball ?_⟩
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
      linarith
    choose r hr_pos hr_mem using hpick
    let L : (ℕ →₀ ℂ) →ₗ[ℝ] ℝ :=
      { toFun := fun f ↦ f.sum fun n z ↦ (2 / r n) * z.re
        map_add' := fun f₁ f₂ ↦ Finsupp.sum_add_index' (fun _ ↦ by simp) fun _ _ _ ↦ by
          simp only [Complex.add_re, mul_add]
        map_smul' := fun c f ↦ by
          simp only [RingHom.id_apply, smul_eq_mul, Finsupp.sum, Finset.mul_sum]
          rw [Finset.sum_subset Finsupp.support_smul (fun n _ hn ↦ by
            simp [Finsupp.notMem_support_iff.mp hn])]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          change (2 / r n) * (c • f n).re = c * ((2 / r n) * (f n).re)
          rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero]
          ring }
    have hL_single : ∀ (n : ℕ) (z : ℂ), L (Finsupp.single n z) = (2 / r n) * z.re :=
      fun n z ↦ by
        change (Finsupp.single n z).sum (fun k w ↦ (2 / r k) * w.re) = (2 / r n) * z.re
        exact Finsupp.sum_single_index (by simp)
    have hL_step : ∀ k : ℕ, @Continuous ↥(step k) ℝ (u k).toTopologicalSpace inferInstance
        (L ∘ (step k).subtype.restrictScalars ℝ) := fun k ↦ by
      let _ := instNorm k
      have hfun : (L ∘ (step k).subtype.restrictScalars ℝ) =
          fun f : step k ↦ ∑ i : Fin k, (2 / r i.1) * (e k f i).re := by
        funext f
        have hf_eq : f.1 = ∑ i : Fin k, Finsupp.single i.1 (e k f i) :=
          (congrArg Subtype.val ((e k).left_inv f)).symm
        change L f.1 = _
        rw [hf_eq, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ hL_single i.1 (e k f i)
      have hL_fin : Continuous (fun v : Fin k → ℂ ↦ ∑ i : Fin k, (2 / r i.1) * (v i).re) :=
        continuous_finsetSum Finset.univ fun i _ ↦
          continuous_const.mul (Complex.continuous_re.comp (continuous_apply i))
      rw [hfun]
      exact @Continuous.comp ↥(step k) (Fin k → ℂ) ℝ (u k).toTopologicalSpace
        inferInstance inferInstance (e k) _ hL_fin (he_isom k).continuous
    have hL_cont : @Continuous (ℕ →₀ ℂ) ℝ t inferInstance L :=
      (@TauCeti.FinalLocallyConvexTopology.continuous_iff_continuous_comp ℕ (fun n ↦ ↥(step n))
        (ℕ →₀ ℂ) _ _ (fun n ↦ (u n).toTopologicalSpace) _ _
        (fun n ↦ (step n).subtype.restrictScalars ℝ) ℝ _ _ _ _ _ _ ℝ _ _ _ _ _ _ L).mpr hL_step
    have hW_nhds : L ⁻¹' Set.Ioo (-1 : ℝ) 1 ∈ @nhds (ℕ →₀ ℂ) t 0 := by
      let _ : TopologicalSpace (ℕ →₀ ℂ) := t
      refine hL_cont.continuousAt.preimage_mem_nhds ?_
      rw [map_zero]
      exact isOpen_Ioo.mem_nhds ⟨by norm_num, by norm_num⟩
    obtain ⟨m, hm⟩ := hV.mem_iff.mp hW_nhds
    have hmemW : L (r m • Finsupp.single m (1 : ℂ)) ∈ Set.Ioo (-1 : ℝ) 1 := hm (hr_mem m)
    have hval : L (r m • Finsupp.single m (1 : ℂ)) = 2 := by
      rw [map_smul, smul_eq_mul, hL_single, Complex.one_re, mul_one,
        mul_div_cancel₀ _ (hr_pos m).ne']
    rw [hval] at hmemW
    linarith [hmemW.2]
  exact ⟨t, step, u, hstrict, hsup, rfl, hstrictLF, hsepSteps, hsepSpace, hC₀, hnotFC⟩

end PaperLib.TVS

end
