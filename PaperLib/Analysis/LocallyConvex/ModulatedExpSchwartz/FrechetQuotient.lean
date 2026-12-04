/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.Completion
public import PaperLib.Analysis.LocallyConvex.OpenMapping.Webbed
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Quotient
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict

import PaperLib.Analysis.LocallyConvex.OpenMapping.DeWilde
import PaperLib.Analysis.LocallyConvex.OpenMapping.NonmeagreRange
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Baire.BaireMeasurable

/-!
# Fréchet Quotients, Open Mapping Corollaries, and Iterated Closed-Embedding Quotients

This module develops topological vector space properties of quotients of Fréchet spaces and
applies De Wilde's open mapping theorem to continuous linear maps between quotients and closed
embeddings between Fréchet spaces. It also packages the canonical quotient factorization and exact
sequence associated with a composition of two closed linear embeddings `P₁ ∘ P₂` on a Fréchet
space, together with surjective-lifting criteria for inductive support slices. All results are
proved unconditionally under standard Lean axioms.

## Main declarations

- `PaperLib.LocallyConvex.locallyConvexSpace_quotient`,
  `PaperLib.LocallyConvex.t2Space_quotient`,
  `PaperLib.LocallyConvex.firstCountableTopology_quotient`,
  `PaperLib.LocallyConvex.baireSpace_quotient`,
  `PaperLib.LocallyConvex.webbedSpace_quotient`: local convexity, Hausdorff separation,
  first-countability, Baire property, and webbedness of quotients of Fréchet spaces.
- `PaperLib.LocallyConvex.isOpenMap_quotient`,
  `PaperLib.LocallyConvex.quotientEquivOfBijective`,
  `PaperLib.LocallyConvex.quotientEquivOfBijective_apply`,
  `PaperLib.LocallyConvex.isClosedEmbedding_of_injective_isClosed_range`,
  `PaperLib.LocallyConvex.quotientEquivOfSurjective`,
  `PaperLib.LocallyConvex.quotientEquivOfSurjective_apply_mk`: De Wilde open mapping and
  topological isomorphism corollaries for Fréchet quotients and closed subspaces.
- `PaperLib.LocallyConvex.isClosed_range_of_isClosedEmbedding`,
  `PaperLib.LocallyConvex.isClosed_range_comp`,
  `PaperLib.LocallyConvex.range_comp_le_range`,
  `PaperLib.LocallyConvex.quotientFactorEquiv`,
  `PaperLib.LocallyConvex.quotientFactorEquiv_apply_mk`,
  `PaperLib.LocallyConvex.quotientSubmoduleInclCLM`,
  `PaperLib.LocallyConvex.quotientSubmoduleInclCLM_apply_mk`,
  `PaperLib.LocallyConvex.isClosedEmbedding_quotientSubmoduleInclCLM`,
  `PaperLib.LocallyConvex.quotientProjCLM`,
  `PaperLib.LocallyConvex.quotientProjCLM_apply_mk`,
  `PaperLib.LocallyConvex.isOpenQuotientMap_quotientProjCLM`,
  `PaperLib.LocallyConvex.range_quotientSubmoduleInclCLM_eq_ker_quotientProjCLM`,
  `PaperLib.LocallyConvex.quotientPushCLM`,
  `PaperLib.LocallyConvex.quotientPushCLM_apply_mk`,
  `PaperLib.LocallyConvex.quotientPushCLM_eq_comp`,
  `PaperLib.LocallyConvex.isClosedEmbedding_quotientPushCLM`,
  `PaperLib.LocallyConvex.range_quotientPushCLM_eq_ker_quotientProjCLM`: canonical quotient exact
  sequence and topological factorization for a pair of closed linear embeddings on a Fréchet
  space.
- `PaperLib.LocallyConvex.inductiveSupportSliceEquiv`,
  `PaperLib.LocallyConvex.inductiveSupportSliceEquiv_apply_mk`,
  `PaperLib.LocallyConvex.surjective_mkQ_comp_of_factor_surjective`: topological identification of
  support slices and two-step surjectivity lifting along a closed-embedding composition.

## References

- R. Meise and D. Vogt, *Introduction to Functional Analysis*, Oxford Graduate Texts in
  Mathematics **2**, Clarendon Press, Oxford (1997), doi:10.1093/oso/9780198514855.001.0001.
- G. Köthe, *Topological Vector Spaces I*, Grundlehren der mathematischen Wissenschaften **159**,
  Springer-Verlag, Berlin (1983), doi:10.1007/978-3-642-64988-2.
- M. Poppenberg and D. Vogt, *A tame splitting theorem for exact sequences of Fréchet spaces*,
  Math. Z. **219** (1995), 141–161, doi:10.1007/bf02572355.
- D. Vogt and M. J. Wagner, *Charakterisierung der Quotientenräume von s und eine Vermutung von
  Martineau*, Studia Math. **67** (1980), no. 3, 225–240, doi:10.4064/sm-67-3-225-240.
- D. Vogt and M. J. Wagner, *Charakterisierung der Unterräume und Quotientenräume der nuklearen
  stabilen Potenzreihenräume von unendlichem Typ*, Studia Math. **70** (1981), no. 1, 63–80,
  doi:10.4064/sm-70-1-63-80.

## Tags

Fréchet space, quotient space, De Wilde open mapping theorem, closed embedding, exact sequence
-/

public section

open Filter Function Set Topology
open scoped ComplexOrder

namespace PaperLib.LocallyConvex

/-! ### Quotients of Fréchet spaces and De Wilde open mapping corollaries -/

section QuotientProperties

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [UniformSpace E]
  [hE : IsFrechetSpace 𝕜 E]

/-- Any quotient of a Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is locally
convex over $\mathbb{R}$. -/
theorem locallyConvexSpace_quotient [Module ℝ E] [IsScalarTower ℝ 𝕜 E] (N : Submodule 𝕜 E) :
    LocallyConvexSpace ℝ (E ⧸ N) := by
  have _ := hE.isUniformAddGroup
  have _ : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  let qR : E →ₗ[ℝ] E ⧸ N := N.mkQ.restrictScalars ℝ
  refine LocallyConvexSpace.ofBasisZero ℝ (E ⧸ N) (qR '' ·) (fun s ↦ s ∈ 𝓝 0 ∧ Convex ℝ s)
    ⟨fun V ↦ ⟨fun hV ↦ ?_, fun ⟨U, ⟨hU, _⟩, hUV⟩ ↦
      mem_of_superset (by simpa [qR] using N.isOpenMap_mkQ.image_mem_nhds hU) hUV⟩⟩
    fun _ ⟨_, hsc⟩ ↦ hsc.linear_image qR
  obtain ⟨U, hU, hUV⟩ := (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp
    (N.continuous_mkQ.continuousAt.preimage_mem_nhds (by simpa using hV))
  exact ⟨U, hU, image_subset_iff.mpr hUV⟩

/-- The quotient of a Fréchet space by a closed submodule is Hausdorff. -/
theorem t2Space_quotient {N : Submodule 𝕜 E} (hN : IsClosed (N : Set E)) : T2Space (E ⧸ N) := by
  have _ := hE.isUniformAddGroup
  have _ : IsClosed (N : Set E) := hN
  infer_instance

/-- Any quotient of a Fréchet space is first-countable. -/
theorem firstCountableTopology_quotient (N : Submodule 𝕜 E) :
    FirstCountableTopology (E ⧸ N) := by
  have _ := hE.isUniformAddGroup
  have _ := hE.firstCountableTopology
  exact QuotientAddGroup.instFirstCountableTopology N.toAddSubgroup

/-- Any quotient of a Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is a Baire
space. -/
theorem baireSpace_quotient (N : Submodule 𝕜 E) : BaireSpace (E ⧸ N) := by
  have _ := hE.isUniformAddGroup
  have _ : BaireSpace E := hE.baireSpace
  have _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  let _ : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have _ : ContinuousSMul 𝕜 (E ⧸ N) := Submodule.continuousSMul_quotient N
  have _ : ContinuousSMul ℝ (E ⧸ N) := IsScalarTower.continuousSMul 𝕜
  refine baireSpace_of_not_isMeagre_univ fun hmeagre ↦ ?_
  have hpre : IsMeagre (univ : Set E) := by
    simpa only [preimage_univ] using
      IsMeagre.preimage_of_isOpenMap N.continuous_mkQ N.isOpenMap_mkQ hmeagre
  exact not_isMeagre_of_isOpen (isOpen_univ (X := E)) univ_nonempty hpre

/-- Any quotient of a Fréchet space over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$ is webbed. -/
theorem webbedSpace_quotient (N : Submodule 𝕜 E) : WebbedSpace 𝕜 (E ⧸ N) := by
  have _ : WebbedSpace 𝕜 E := hE.webbedSpace
  exact WebbedSpace.of_continuous_surjective N.mkQ N.continuous_mkQ N.mkQ_surjective

end QuotientProperties

section QuotientOpenMapping

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [hE : IsFrechetSpace 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [UniformSpace F] [hF : IsFrechetSpace 𝕜 F]

/-- Every surjective continuous $\mathbb{K}$-linear map from a quotient of a Fréchet space onto a
Hausdorff quotient of a Fréchet space is an open mapping. -/
theorem isOpenMap_quotient {M : Submodule 𝕜 E} {N : Submodule 𝕜 F} (hN : IsClosed (N : Set F))
    (T : (E ⧸ M) →L[𝕜] (F ⧸ N)) (hT : Surjective T) : IsOpenMap T := by
  have _ := hE.isUniformAddGroup
  have _ := hF.isUniformAddGroup
  have _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have _ : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let _ : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  let _ : Module ℝ F := Module.restrictScalars ℝ 𝕜 F
  have _ : IsScalarTower ℝ 𝕜 F := IsScalarTower.restrictScalars ℝ 𝕜 F
  have _ : LocallyConvexSpace ℝ (E ⧸ M) := locallyConvexSpace_quotient M
  have _ : WebbedSpace 𝕜 (E ⧸ M) := webbedSpace_quotient M
  have _ : T2Space (F ⧸ N) := t2Space_quotient hN
  have _ : FirstCountableTopology (F ⧸ N) := firstCountableTopology_quotient N
  have _ : BaireSpace (F ⧸ N) := baireSpace_quotient N
  exact ContinuousLinearMap.isOpenMap_of_webbedSpace T hT

/-- Every bijective continuous $\mathbb{K}$-linear map from a quotient of a Fréchet space onto a
Hausdorff quotient of a Fréchet space is a continuous linear equivalence. -/
noncomputable def quotientEquivOfBijective {M : Submodule 𝕜 E} {N : Submodule 𝕜 F}
    (hN : IsClosed (N : Set F)) (T : (E ⧸ M) →L[𝕜] (F ⧸ N)) (hT : Bijective T) :
    (E ⧸ M) ≃L[𝕜] (F ⧸ N) :=
  ContinuousLinearEquiv.ofIsHomeomorph (LinearEquiv.ofBijective T.toLinearMap hT)
    ⟨T.continuous, isOpenMap_quotient hN T hT.2, hT⟩

/-- Evaluation of `PaperLib.LocallyConvex.quotientEquivOfBijective` agrees with the underlying
map. -/
@[simp]
theorem quotientEquivOfBijective_apply {M : Submodule 𝕜 E} {N : Submodule 𝕜 F}
    (hN : IsClosed (N : Set F)) (T : (E ⧸ M) →L[𝕜] (F ⧸ N)) (hT : Bijective T) (x : E ⧸ M) :
    quotientEquivOfBijective hN T hT x = T x := by rfl

/-- An injective continuous $\mathbb{K}$-linear map between Fréchet spaces with closed range is a
closed topological embedding. -/
theorem isClosedEmbedding_of_injective_isClosed_range (P : E →L[𝕜] F) (hinj : Injective P)
    (hclosed : IsClosed (LinearMap.range P.toLinearMap : Set F)) : IsClosedEmbedding P := by
  have _ := hE.isUniformAddGroup
  have _ := hF.isUniformAddGroup
  have _ := hF.t2Space
  have _ := hF.firstCountableTopology
  have _ : ContinuousSMul 𝕜 E := (PolynormableSpace.withSeminorms 𝕜 E).continuousSMul
  have _ : ContinuousSMul 𝕜 F := (PolynormableSpace.withSeminorms 𝕜 F).continuousSMul
  let _ : Module ℝ E := Module.restrictScalars ℝ 𝕜 E
  have _ : IsScalarTower ℝ 𝕜 E := IsScalarTower.restrictScalars ℝ 𝕜 E
  have _ : LocallyConvexSpace ℝ E := hE.locallyConvexSpace
  have _ : WebbedSpace 𝕜 E := hE.webbedSpace
  let R : Submodule 𝕜 F := LinearMap.range P.toLinearMap
  have hR : IsFrechetSpace 𝕜 R := hF.submodule_of_isClosed hclosed
  have _ := hR.isUniformAddGroup
  have _ := hR.t2Space
  have _ := hR.firstCountableTopology
  have _ : BaireSpace R := hR.baireSpace
  have _ : ContinuousSMul 𝕜 R := (PolynormableSpace.withSeminorms 𝕜 R).continuousSMul
  let _ : Module ℝ R := Module.restrictScalars ℝ 𝕜 R
  have _ : IsScalarTower ℝ 𝕜 R := IsScalarTower.restrictScalars ℝ 𝕜 R
  let P0 : E →L[𝕜] R := P.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hP0_surj : Surjective P0 := fun ⟨_, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩
  have hP0_inj : Injective P0 := fun _ _ h ↦ hinj (congr_arg Subtype.val h)
  have hP0_open : IsOpenMap P0 := ContinuousLinearMap.isOpenMap_of_webbedSpace P0 hP0_surj
  have hP0_homeo : IsHomeomorph P0 := ⟨P0.continuous, hP0_open, hP0_inj, hP0_surj⟩
  have hcomp : (P : E → F) = Subtype.val ∘ P0 := by rfl
  rw [hcomp]
  exact hclosed.isClosedEmbedding_subtypeVal.comp hP0_homeo.isClosedEmbedding

/-- First isomorphism theorem for Fréchet quotients: a continuous $\mathbb{K}$-linear map
$j \colon E \to F$ between Fréchet spaces whose composition with the quotient map $F \to F / N$
modulo a closed submodule $N$ is surjective induces a continuous linear equivalence
$E / j^{-1}(N) \simeq_L F / N$. -/
noncomputable def quotientEquivOfSurjective (j : E →L[𝕜] F) {N : Submodule 𝕜 F}
    (hN : IsClosed (N : Set F)) (hsurj : Surjective (N.mkQ.comp j.toLinearMap)) :
    (E ⧸ N.comap j.toLinearMap) ≃L[𝕜] (F ⧸ N) :=
  let hle : N.comap j.toLinearMap ≤ LinearMap.ker (N.mkQL.comp j).toLinearMap := fun x hx ↦ by
    change N.mkQ (j x) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hx
  let T : (E ⧸ N.comap j.toLinearMap) →L[𝕜] (F ⧸ N) :=
    (N.comap j.toLinearMap).liftQL (N.mkQL.comp j) hle
  have hT_inj : Injective T := by
    change Injective ((N.comap j.toLinearMap).liftQ (N.mkQ.comp j.toLinearMap) hle)
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot (N.comap j.toLinearMap) (N.mkQ.comp j.toLinearMap) hle
      fun x hx ↦ ?_
    change N.mkQ (j x) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    exact hx
  have hT_surj : Surjective T := fun q ↦ by
    obtain ⟨x, hx⟩ := hsurj q
    exact ⟨Submodule.Quotient.mk x, hx⟩
  quotientEquivOfBijective hN T ⟨hT_inj, hT_surj⟩

/-- Evaluation of `PaperLib.LocallyConvex.quotientEquivOfSurjective` on quotient
representatives. -/
@[simp]
theorem quotientEquivOfSurjective_apply_mk (j : E →L[𝕜] F) {N : Submodule 𝕜 F}
    (hN : IsClosed (N : Set F)) (hsurj : Surjective (N.mkQ.comp j.toLinearMap)) (x : E) :
    quotientEquivOfSurjective j hN hsurj (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (j x) := by rfl

end QuotientOpenMapping

/-! ### Quotients and exact sequences for compositions of closed embeddings -/

section BasicClosedRange

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]

/-- The linear range of a closed linear embedding is a closed subset of the codomain. -/
theorem isClosed_range_of_isClosedEmbedding {P : X →L[𝕜] X} (hP : IsClosedEmbedding P) :
    IsClosed (LinearMap.range P.toLinearMap : Set X) := by
  simpa only [LinearMap.coe_range, ContinuousLinearMap.coe_coe] using hP.isClosed_range

/-- The range of the composition of two closed linear embeddings is closed. -/
theorem isClosed_range_comp {P₁ P₂ : X →L[𝕜] X} (hP₁ : IsClosedEmbedding P₁)
    (hP₂ : IsClosedEmbedding P₂) :
    IsClosed (LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap) : Set X) := by
  simpa only [LinearMap.coe_range, LinearMap.coe_comp, ContinuousLinearMap.coe_coe] using
    (hP₁.comp hP₂).isClosed_range

/-- The range of a composition $P_1 \circ P_2$ is contained in the range of $P_1$. -/
theorem range_comp_le_range (P₁ P₂ : X →L[𝕜] X) :
    LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap) ≤ LinearMap.range P₁.toLinearMap := by
  rintro _ ⟨x, rfl⟩
  exact ⟨P₂ x, rfl⟩

/-- Canonical continuous linear map from the quotient of $\mathrm{range}(P_1)$ modulo
$\mathrm{range}(P_1 \circ P_2)$ into $X / \mathrm{range}(P_1 \circ P_2)$. -/
def quotientSubmoduleInclCLM (P₁ P₂ : X →L[𝕜] X) :
    (LinearMap.range P₁.toLinearMap ⧸
      (LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).comap
        (LinearMap.range P₁.toLinearMap).subtype) →L[𝕜]
      (X ⧸ LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)) :=
  let R₁ : Submodule 𝕜 X := LinearMap.range P₁.toLinearMap
  let R₁₂ : Submodule 𝕜 X := LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)
  (R₁₂.comap R₁.subtype).liftQL (R₁₂.mkQL.comp R₁.subtypeL) fun x hx ↦ by
    change R₁₂.mkQ (x : X) = 0
    simpa [Submodule.Quotient.mk_eq_zero] using hx

/-- Evaluation of `PaperLib.LocallyConvex.quotientSubmoduleInclCLM` on quotient
representatives. -/
@[simp]
theorem quotientSubmoduleInclCLM_apply_mk (P₁ P₂ : X →L[𝕜] X)
    (x : LinearMap.range P₁.toLinearMap) :
    quotientSubmoduleInclCLM P₁ P₂ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (x : X) := by rfl

/-- Canonical continuous linear quotient projection
$X / \mathrm{range}(P_1 \circ P_2) \to X / \mathrm{range}(P_1)$. -/
def quotientProjCLM (P₁ P₂ : X →L[𝕜] X) :
    (X ⧸ LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)) →L[𝕜]
      (X ⧸ LinearMap.range P₁.toLinearMap) :=
  (LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).liftQL
    (LinearMap.range P₁.toLinearMap).mkQL fun x hx ↦ by
      change (LinearMap.range P₁.toLinearMap).mkQ x = 0
      simpa [Submodule.Quotient.mk_eq_zero] using range_comp_le_range P₁ P₂ hx

/-- Evaluation of `PaperLib.LocallyConvex.quotientProjCLM` on quotient representatives. -/
@[simp]
theorem quotientProjCLM_apply_mk (P₁ P₂ : X →L[𝕜] X) (x : X) :
    quotientProjCLM P₁ P₂ (Submodule.Quotient.mk x) = Submodule.Quotient.mk x := by rfl

/-- Exactness at the middle term: the range of `quotientSubmoduleInclCLM P₁ P₂` equals the kernel
of `quotientProjCLM P₁ P₂`. -/
theorem range_quotientSubmoduleInclCLM_eq_ker_quotientProjCLM (P₁ P₂ : X →L[𝕜] X) :
    LinearMap.range (quotientSubmoduleInclCLM P₁ P₂).toLinearMap =
      LinearMap.ker (quotientProjCLM P₁ P₂).toLinearMap := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [LinearMap.mem_range, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
    quotientProjCLM_apply_mk, Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ r
    rw [quotientSubmoduleInclCLM_apply_mk, Submodule.Quotient.eq] at hr
    have hsub : (y : X) - ((y : X) - x) ∈ LinearMap.range P₁.toLinearMap :=
      (LinearMap.range P₁.toLinearMap).sub_mem y.2 (range_comp_le_range P₁ P₂ hr)
    simpa using hsub
  · intro hx
    exact ⟨Submodule.Quotient.mk ⟨x, hx⟩, rfl⟩

/-- Canonical continuous linear pushforward
$X / \mathrm{range}(P_2) \to X / \mathrm{range}(P_1 \circ P_2)$ sending $[x] \mapsto [P_1 x]$. -/
def quotientPushCLM (P₁ P₂ : X →L[𝕜] X) :
    (X ⧸ LinearMap.range P₂.toLinearMap) →L[𝕜]
      (X ⧸ LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)) :=
  (LinearMap.range P₂.toLinearMap).liftQL
    ((LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).mkQL.comp P₁) fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx
      change (LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).mkQ (P₁ (P₂ y)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩

/-- Evaluation of `PaperLib.LocallyConvex.quotientPushCLM` on quotient representatives. -/
@[simp]
theorem quotientPushCLM_apply_mk (P₁ P₂ : X →L[𝕜] X) (x : X) :
    quotientPushCLM P₁ P₂ (Submodule.Quotient.mk x) = Submodule.Quotient.mk (P₁ x) := by rfl

end BasicClosedRange

section ClosedEmbeddingQuotients

variable {𝕜 X : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [hX : IsFrechetSpace 𝕜 X] {P₁ P₂ : X →L[𝕜] X}

/-- Canonical continuous linear equivalence identifying $X / \mathrm{range}(P_2)$ with
$\mathrm{range}(P_1) / (\mathrm{range}(P_1 \circ P_2) \cap \mathrm{range}(P_1))$ via $P_1$ for
closed linear embeddings $P_1, P_2$ on a Fréchet space $X$. -/
noncomputable def quotientFactorEquiv (hP₁ : IsClosedEmbedding P₁) (hP₂ : IsClosedEmbedding P₂) :
    (X ⧸ LinearMap.range P₂.toLinearMap) ≃L[𝕜]
      (LinearMap.range P₁.toLinearMap ⧸
        (LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).comap
          (LinearMap.range P₁.toLinearMap).subtype) :=
  let R₁ : Submodule 𝕜 X := LinearMap.range P₁.toLinearMap
  let R₁₂ : Submodule 𝕜 X := LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)
  let M : Submodule 𝕜 R₁ := R₁₂.comap R₁.subtype
  have hR₁ : IsClosed (R₁ : Set X) := isClosed_range_of_isClosedEmbedding hP₁
  have hR₁₂ : IsClosed (R₁₂ : Set X) := isClosed_range_comp hP₁ hP₂
  have _ : IsFrechetSpace 𝕜 R₁ := hX.submodule_of_isClosed hR₁
  have hM : IsClosed (M : Set R₁) := hR₁₂.preimage continuous_subtype_val
  let P₁R : X →L[𝕜] R₁ := P₁.codRestrict R₁ fun x ↦ ⟨x, rfl⟩
  let hle : LinearMap.range P₂.toLinearMap ≤ LinearMap.ker (M.mkQL.comp P₁R).toLinearMap :=
    fun x hx ↦ by
      obtain ⟨y, rfl⟩ := hx
      change M.mkQ (P₁R (P₂ y)) = 0
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact ⟨y, rfl⟩
  let T : (X ⧸ LinearMap.range P₂.toLinearMap) →L[𝕜] (R₁ ⧸ M) :=
    (LinearMap.range P₂.toLinearMap).liftQL (M.mkQL.comp P₁R) hle
  have hT_inj : Injective T := by
    change Injective ((LinearMap.range P₂.toLinearMap).liftQ (M.mkQ.comp P₁R.toLinearMap) hle)
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot (LinearMap.range P₂.toLinearMap)
      (M.mkQ.comp P₁R.toLinearMap) hle fun x hx ↦ ?_
    change M.mkQ (P₁R x) = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, hP₁.injective hy⟩
  have hT_surj : Surjective T := fun q ↦ by
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective M q
    exact ⟨Submodule.Quotient.mk x, rfl⟩
  quotientEquivOfBijective hM T ⟨hT_inj, hT_surj⟩

/-- Evaluation of `PaperLib.LocallyConvex.quotientFactorEquiv` on quotient representatives. -/
@[simp]
theorem quotientFactorEquiv_apply_mk (hP₁ : IsClosedEmbedding P₁) (hP₂ : IsClosedEmbedding P₂)
    (x : X) :
    quotientFactorEquiv hP₁ hP₂ (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk (⟨P₁ x, x, rfl⟩ : LinearMap.range P₁.toLinearMap) := by rfl

/-- The canonical inclusion
$\mathrm{range}(P_1) / \mathrm{range}(P_1 \circ P_2) \to X / \mathrm{range}(P_1 \circ P_2)$ is a
closed topological embedding when $P_1$ is a closed linear embedding. -/
theorem isClosedEmbedding_quotientSubmoduleInclCLM (hP₁ : IsClosedEmbedding P₁)
    (P₂ : X →L[𝕜] X) :
    IsClosedEmbedding (quotientSubmoduleInclCLM P₁ P₂) := by
  have _ := hX.isUniformAddGroup
  let R₁ : Submodule 𝕜 X := LinearMap.range P₁.toLinearMap
  let R₁₂ : Submodule 𝕜 X := LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)
  let M : Submodule 𝕜 R₁ := R₁₂.comap R₁.subtype
  have hR₁ : IsClosed (R₁ : Set X) := isClosed_range_of_isClosedEmbedding hP₁
  have hι_inj : Injective (quotientSubmoduleInclCLM P₁ P₂) := by
    intro q₁ q₂ hq
    obtain ⟨x₁, rfl⟩ := Submodule.Quotient.mk_surjective M q₁
    obtain ⟨x₂, rfl⟩ := Submodule.Quotient.mk_surjective M q₂
    rw [quotientSubmoduleInclCLM_apply_mk, quotientSubmoduleInclCLM_apply_mk,
      Submodule.Quotient.eq] at hq
    rw [Submodule.Quotient.eq]
    exact hq
  have hι_closed : IsClosedMap (quotientSubmoduleInclCLM P₁ P₂) := by
    intro C hC
    rw [← R₁₂.isQuotientMap_mkQ.isClosed_preimage]
    have hpre : R₁₂.mkQ ⁻¹' (quotientSubmoduleInclCLM P₁ P₂ '' C) =
        R₁.subtype '' (M.mkQ ⁻¹' C) := by
      ext x
      constructor
      · rintro ⟨q, hqC, hqx⟩
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective M q
        rw [quotientSubmoduleInclCLM_apply_mk] at hqx
        have hdiff : (y : X) - x ∈ R₁₂ := by
          change Submodule.Quotient.mk (y : X) = Submodule.Quotient.mk x at hqx
          rwa [Submodule.Quotient.eq] at hqx
        have hxR₁ : x ∈ R₁ := by
          have hsub : (y : X) - ((y : X) - x) ∈ R₁ :=
            R₁.sub_mem y.2 (range_comp_le_range P₁ P₂ hdiff)
          simpa using hsub
        refine ⟨⟨x, hxR₁⟩, ?_, rfl⟩
        have heq : M.mkQ ⟨x, hxR₁⟩ = M.mkQ y := by
          change Submodule.Quotient.mk ⟨x, hxR₁⟩ = Submodule.Quotient.mk y
          rw [Submodule.Quotient.eq]
          change x - (y : X) ∈ R₁₂
          simpa using R₁₂.neg_mem hdiff
        change M.mkQ ⟨x, hxR₁⟩ ∈ C
        rw [heq]
        exact hqC
      · rintro ⟨y, hyC, rfl⟩
        exact ⟨M.mkQ y, hyC, rfl⟩
    rw [hpre]
    exact hR₁.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage M.continuous_mkQ)
  exact IsClosedEmbedding.isClosedEmbedding_iff_continuous_injective_isClosedMap.mpr
    ⟨(quotientSubmoduleInclCLM P₁ P₂).continuous, hι_inj, hι_closed⟩

/-- The canonical quotient projection
$X / \mathrm{range}(P_1 \circ P_2) \to X / \mathrm{range}(P_1)$ is an open quotient map. -/
theorem isOpenQuotientMap_quotientProjCLM (P₁ P₂ : X →L[𝕜] X) :
    IsOpenQuotientMap (quotientProjCLM P₁ P₂) := by
  have _ := hX.isUniformAddGroup
  have hcomp : (quotientProjCLM P₁ P₂ : _ → _) ∘
      (LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).mkQ =
      (LinearMap.range P₁.toLinearMap).mkQ := by rfl
  exact
    ((LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).isOpenQuotientMap_mkQ.of_comp_iff).mp
      (hcomp.symm ▸ (LinearMap.range P₁.toLinearMap).isOpenQuotientMap_mkQ)

/-- The pushforward map `quotientPushCLM P₁ P₂` factors as `quotientSubmoduleInclCLM P₁ P₂`
composed with the equivalence `quotientFactorEquiv hP₁ hP₂`. -/
theorem quotientPushCLM_eq_comp (hP₁ : IsClosedEmbedding P₁) (hP₂ : IsClosedEmbedding P₂) :
    quotientPushCLM P₁ P₂ =
      (quotientSubmoduleInclCLM P₁ P₂).comp
        (quotientFactorEquiv hP₁ hP₂).toContinuousLinearMap := by
  ext q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    quotientPushCLM_apply_mk, quotientFactorEquiv_apply_mk, quotientSubmoduleInclCLM_apply_mk]

/-- The pushforward map $X / \mathrm{range}(P_2) \to X / \mathrm{range}(P_1 \circ P_2)$ is a
closed topological embedding when $P_1$ and $P_2$ are closed linear embeddings. -/
theorem isClosedEmbedding_quotientPushCLM (hP₁ : IsClosedEmbedding P₁)
    (hP₂ : IsClosedEmbedding P₂) :
    IsClosedEmbedding (quotientPushCLM P₁ P₂) := by
  rw [quotientPushCLM_eq_comp hP₁ hP₂]
  exact (isClosedEmbedding_quotientSubmoduleInclCLM hP₁ P₂).comp
    (quotientFactorEquiv hP₁ hP₂).toHomeomorph.isClosedEmbedding

/-- Exactness of the short sequence induced by $P_1$ and $P_2$: the range of `quotientPushCLM P₁ P₂`
equals the kernel of `quotientProjCLM P₁ P₂`. -/
theorem range_quotientPushCLM_eq_ker_quotientProjCLM (hP₁ : IsClosedEmbedding P₁)
    (hP₂ : IsClosedEmbedding P₂) :
    LinearMap.range (quotientPushCLM P₁ P₂).toLinearMap =
      LinearMap.ker (quotientProjCLM P₁ P₂).toLinearMap := by
  rw [quotientPushCLM_eq_comp hP₁ hP₂, ← range_quotientSubmoduleInclCLM_eq_ker_quotientProjCLM]
  change LinearMap.range
      ((quotientSubmoduleInclCLM P₁ P₂).toLinearMap.comp
        (quotientFactorEquiv hP₁ hP₂).toLinearEquiv.toLinearMap) =
    LinearMap.range (quotientSubmoduleInclCLM P₁ P₂).toLinearMap
  rw [LinearMap.range_comp_of_range_eq_top _ (quotientFactorEquiv hP₁ hP₂).toLinearEquiv.range]

section InductiveSupportSlice

variable {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [hY : IsFrechetSpace 𝕜 Y]

/-- Topological identification of the support slice
$j^{-1}(\mathrm{range}(P_1)) / j^{-1}(\mathrm{range}(P_1 \circ P_2))$ with
$X / \mathrm{range}(P_2)$ induced by `(quotientFactorEquiv hP₁ hP₂).symm`, under the lifting
assumption $\forall x \in X,\, \exists y \in Y,\, P_1 x - j y \in \mathrm{range}(P_1 \circ P_2)$. -/
noncomputable def inductiveSupportSliceEquiv (hP₁ : IsClosedEmbedding P₁)
    (hP₂ : IsClosedEmbedding P₂) (j : Y →L[𝕜] X)
    (hlift : ∀ x : X, ∃ y : Y, P₁ x - j y ∈ LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)) :
    ((LinearMap.range P₁.toLinearMap).comap j.toLinearMap ⧸
      ((LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).comap j.toLinearMap).comap
        ((LinearMap.range P₁.toLinearMap).comap j.toLinearMap).subtype) ≃L[𝕜]
      (X ⧸ LinearMap.range P₂.toLinearMap) :=
  let R₁ : Submodule 𝕜 X := LinearMap.range P₁.toLinearMap
  let R₁₂ : Submodule 𝕜 X := LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)
  let S₁ : Submodule 𝕜 Y := R₁.comap j.toLinearMap
  let N : Submodule 𝕜 R₁ := R₁₂.comap R₁.subtype
  let M₁ : Submodule 𝕜 S₁ := (R₁₂.comap j.toLinearMap).comap S₁.subtype
  have hR₁ : IsClosed (R₁ : Set X) := isClosed_range_of_isClosedEmbedding hP₁
  have hR₁₂ : IsClosed (R₁₂ : Set X) := isClosed_range_comp hP₁ hP₂
  have hS₁ : IsClosed (S₁ : Set Y) := hR₁.preimage j.continuous
  have _ : IsFrechetSpace 𝕜 S₁ := hY.submodule_of_isClosed hS₁
  have _ : IsFrechetSpace 𝕜 R₁ := hX.submodule_of_isClosed hR₁
  have hN : IsClosed (N : Set R₁) := hR₁₂.preimage continuous_subtype_val
  let j₁ : S₁ →L[𝕜] R₁ := (j.domRestrict S₁).codRestrict R₁ fun y ↦ y.2
  let hle : M₁ ≤ LinearMap.ker (N.mkQL.comp j₁).toLinearMap := fun y hy ↦ by
    change N.mkQ (j₁ y) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hy
  let T : (S₁ ⧸ M₁) →L[𝕜] (R₁ ⧸ N) := M₁.liftQL (N.mkQL.comp j₁) hle
  have hT_inj : Injective T := by
    change Injective (M₁.liftQ (N.mkQ.comp j₁.toLinearMap) hle)
    rw [← LinearMap.ker_eq_bot]
    refine Submodule.ker_liftQ_eq_bot M₁ (N.mkQ.comp j₁.toLinearMap) hle fun y hy ↦ ?_
    change N.mkQ (j₁ y) = 0 at hy
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hy
    exact hy
  have hT_surj : Surjective T := fun q ↦ by
    obtain ⟨⟨_, x, rfl⟩, rfl⟩ := Submodule.Quotient.mk_surjective N q
    obtain ⟨y, hy⟩ := hlift x
    have hyS₁ : y ∈ S₁ := by
      have hsub : P₁ x - (P₁ x - j y) ∈ R₁ :=
        R₁.sub_mem ⟨x, rfl⟩ (range_comp_le_range P₁ P₂ hy)
      simpa [S₁] using hsub
    refine ⟨Submodule.Quotient.mk ⟨y, hyS₁⟩, ?_⟩
    change Submodule.Quotient.mk (⟨j y, hyS₁⟩ : R₁) = Submodule.Quotient.mk (⟨P₁ x, x, rfl⟩ : R₁)
    rw [Submodule.Quotient.eq]
    change j y - P₁ x ∈ R₁₂
    simpa using R₁₂.neg_mem hy
  (quotientEquivOfBijective hN T ⟨hT_inj, hT_surj⟩).trans
    (quotientFactorEquiv hP₁ hP₂).symm

/-- Evaluation of `PaperLib.LocallyConvex.inductiveSupportSliceEquiv` on quotient representatives
`Submodule.Quotient.mk ⟨y, hy⟩`. -/
@[simp]
theorem inductiveSupportSliceEquiv_apply_mk (hP₁ : IsClosedEmbedding P₁)
    (hP₂ : IsClosedEmbedding P₂) (j : Y →L[𝕜] X)
    (hlift : ∀ x : X, ∃ y : Y, P₁ x - j y ∈ LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap))
    (y : Y) (hy : j y ∈ LinearMap.range P₁.toLinearMap) :
    inductiveSupportSliceEquiv hP₁ hP₂ j hlift
        (Submodule.Quotient.mk (⟨y, hy⟩ : (LinearMap.range P₁.toLinearMap).comap j.toLinearMap)) =
      (quotientFactorEquiv hP₁ hP₂).symm
        (Submodule.Quotient.mk (⟨j y, hy⟩ : LinearMap.range P₁.toLinearMap)) := by rfl

end InductiveSupportSlice

end ClosedEmbeddingQuotients

section TwoStepSurjectivity

variable {𝕜 X Y : Type*} [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y]

/-- Two-step surjectivity lifting: if $j \colon Y \to X$ surjects modulo $\mathrm{range}(P_1)$ and
lifts every $P_1 x$ modulo $\mathrm{range}(P_1 \circ P_2)$, then $j$ surjects onto
$X / \mathrm{range}(P_1 \circ P_2)$. -/
theorem surjective_mkQ_comp_of_factor_surjective {P₁ P₂ : X →L[𝕜] X} (j : Y →L[𝕜] X)
    (h1 : ∀ x : X, ∃ y : Y, x - j y ∈ LinearMap.range P₁.toLinearMap)
    (h2 : ∀ x : X, ∃ y : Y, P₁ x - j y ∈ LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)) :
    Surjective ((LinearMap.range (P₁.toLinearMap.comp P₂.toLinearMap)).mkQ.comp j.toLinearMap) := by
  intro q
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨y₁, u, hu⟩ := h1 x
  obtain ⟨y₂, v, hv⟩ := h2 u
  refine ⟨y₁ + y₂, ?_⟩
  change Submodule.Quotient.mk (j (y₁ + y₂)) = Submodule.Quotient.mk x
  rw [Submodule.Quotient.eq]
  refine ⟨-v, ?_⟩
  have h1' : P₁ u = x - j y₁ := hu
  have h2' : P₁ (P₂ v) = P₁ u - j y₂ := hv
  calc
    (P₁.toLinearMap.comp P₂.toLinearMap) (-v) = -P₁ (P₂ v) := by simp
    _ = -(P₁ u - j y₂) := by rw [h2']
    _ = -((x - j y₁) - j y₂) := by rw [h1']
    _ = j (y₁ + y₂) - x := by rw [map_add]; abel

end TwoStepSurjectivity

end PaperLib.LocallyConvex
