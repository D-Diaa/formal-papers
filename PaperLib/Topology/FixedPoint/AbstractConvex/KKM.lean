module

public import PaperLib.Topology.FixedPoint.AbstractConvex.Basic
public import PaperLib.Topology.FixedPoint.KyFanEquilibrium
public import Mathlib.Analysis.Convex.Quasiconvex
public import Mathlib.Data.EReal.Operations

import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# KKM Correspondences, KKM Spaces, and $\Gamma$-Quasiconcavity

This module develops KKM correspondences on abstract convex spaces, Sehie Park's partial and
open KKM principles and KKM spaces (with invariance under domain pullbacks, ambient domain
restrictions, closed $\Gamma$-convex subspaces, arbitrary products of convex sets, and real
topological vector space convex-hull spaces), $\Gamma$-quasiconcave and $\Gamma$-quasiconvex
extended real-valued functions, and concrete KKM witnesses on $[0, 1]$. All results are proved
under standard Lean axioms.

## Main definitions

- `PaperLib.Topology.AbstractConvexSpace.IsKKMMap`: KKM correspondences on abstract convex spaces.
- `PaperLib.Topology.AbstractConvexSpace.HasPartialKKM`,
  `PaperLib.Topology.AbstractConvexSpace.HasOpenKKM`,
  `PaperLib.Topology.AbstractConvexSpace.IsKKMSpace`: partial and open KKM principles and KKM
  spaces.
- `PaperLib.Topology.AbstractConvexSpace.IsGammaQuasiconcaveOn`,
  `PaperLib.Topology.AbstractConvexSpace.IsGammaQuasiconcave`,
  `PaperLib.Topology.AbstractConvexSpace.IsGammaQuasiconvexOn`,
  `PaperLib.Topology.AbstractConvexSpace.IsGammaQuasiconvex`: $\Gamma$-quasiconcave and
  $\Gamma$-quasiconvex extended real-valued functions.

## Main results

- `PaperLib.Topology.AbstractConvexSpace.isKKMMap_ofConvex_iff`: equivalence between `IsKKMMap`
  on `ofConvex E` and `IsKKMMapOn Set.univ`.
- `PaperLib.Topology.AbstractConvexSpace.HasPartialKKM.fip_closure`,
  `PaperLib.Topology.AbstractConvexSpace.HasPartialKKM.of_gamma_subset`,
  `PaperLib.Topology.AbstractConvexSpace.HasOpenKKM.of_gamma_subset`,
  `PaperLib.Topology.AbstractConvexSpace.IsKKMSpace.of_gamma_subset`: closure finite intersection
  property and monotonicity under hull enlargement.
- `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_comapDom`,
  `PaperLib.Topology.AbstractConvexSpace.hasOpenKKM_comapDom`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMSpace_comapDom`,
  `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_subspaceUniv`,
  `PaperLib.Topology.AbstractConvexSpace.hasOpenKKM_subspaceUniv`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMSpace_subspaceUniv`,
  `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_subspace_of_isClosed`: invariance of KKM
  principles under domain pullbacks, ambient domain restrictions, and closed $\Gamma$-convex
  subspaces.
- `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_ofConvex`,
  `PaperLib.Topology.AbstractConvexSpace.hasOpenKKM_ofConvex`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMSpace_ofConvex`,
  `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_ofConvexSubset`,
  `PaperLib.Topology.AbstractConvexSpace.hasOpenKKM_ofConvexSubset`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMSpace_ofConvexSubset`,
  `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_pi_ofConvexSubset`,
  `PaperLib.Topology.AbstractConvexSpace.hasOpenKKM_pi_ofConvexSubset`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMSpace_pi_ofConvexSubset`,
  `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_pi_ofConvex`,
  `PaperLib.Topology.AbstractConvexSpace.hasOpenKKM_pi_ofConvex`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMSpace_pi_ofConvex`: real TVS convex-hull and
  arbitrary product KKM space instantiations.
- `PaperLib.Topology.AbstractConvexSpace.isGammaQuasiconcaveOn_coe_iff`,
  `PaperLib.Topology.AbstractConvexSpace.isGammaQuasiconvexOn_coe_iff`,
  `PaperLib.Topology.AbstractConvexSpace.isGammaQuasiconcave_ofConvex_iff`,
  `PaperLib.Topology.AbstractConvexSpace.isGammaQuasiconvex_ofConvex_iff`: real-valued and
  vector-space characterizations of $\Gamma$-quasiconcavity and $\Gamma$-quasiconvexity.
- `PaperLib.Topology.AbstractConvexSpace.hasPartialKKM_Icc_zero_one`,
  `PaperLib.Topology.AbstractConvexSpace.hasOpenKKM_Icc_zero_one`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMSpace_Icc_zero_one`,
  `PaperLib.Topology.AbstractConvexSpace.isKKMMap_Icc_zero_one_Iic`,
  `PaperLib.Topology.AbstractConvexSpace.not_isKKMMap_Icc_zero_one_singleton`: concrete KKM
  witnesses on $[0, 1]$.

## References

- Sehie Park, *Elements of the KKM theory on abstract convex spaces*, J. Korean Math. Soc.
  45 (2008), no. 1, 1–27, doi:10.4134/jkms.2008.45.1.001.
- Sehie Park, *The KKM principle in abstract convex spaces: Equivalent formulations and
  applications*, Nonlinear Analysis (2010), doi:10.1016/j.na.2010.04.029.
- Andrzej Granas and James Dugundji, *Fixed Point Theory*, Springer Monographs in Mathematics,
  Springer-Verlag, New York, 2003, doi:10.1007/978-0-387-21593-8.
- Ivan Singer, *Abstract Convex Analysis*, Wiley, 1997.

## Tags

abstract convex space, KKM principle, KKM space, quasiconcave, quasiconvex, fixed point theory
-/

public section

namespace PaperLib.Topology

open Set

namespace AbstractConvexSpace

/-! ### KKM Correspondences -/

section KKMCorrespondences

variable {X D : Type*}

/-- A correspondence $F : D \to 2^X$ is a *KKM correspondence* (or *KKM map*) on an abstract
convex space $(X, D; \Gamma)$ if $\Gamma_A \subseteq \bigcup_{d \in A} F(d)$ for every nonempty
finite subset $A \subseteq D$. -/
def IsKKMMap (S : AbstractConvexSpace X D) (F : D → Set X) : Prop :=
  ∀ A : Finset D, A.Nonempty → S.gamma A ⊆ ⋃ d ∈ A, F d

/-- Definitional unfolding of `AbstractConvexSpace.IsKKMMap`. -/
lemma isKKMMap_def (S : AbstractConvexSpace X D) (F : D → Set X) :
    S.IsKKMMap F = (∀ A : Finset D, A.Nonempty → S.gamma A ⊆ ⋃ d ∈ A, F d) :=
  propext Iff.rfl

/-- Unfolding equivalence for `AbstractConvexSpace.IsKKMMap`. -/
@[grind =]
lemma isKKMMap_iff {S : AbstractConvexSpace X D} {F : D → Set X} :
    S.IsKKMMap F ↔ ∀ A : Finset D, A.Nonempty → S.gamma A ⊆ ⋃ d ∈ A, F d := Iff.rfl

/-- Pointwise enlargement of a KKM correspondence remains a KKM correspondence. -/
lemma IsKKMMap.mono {S : AbstractConvexSpace X D} {F G : D → Set X}
    (hF : S.IsKKMMap F) (hFG : ∀ d, F d ⊆ G d) : S.IsKKMMap G :=
  fun A hA ↦ (hF A hA).trans (Set.iUnion₂_mono fun d _ ↦ hFG d)

/-- Shrinking the hull operation preserves KKM correspondences. -/
lemma IsKKMMap.of_gamma_subset {S₁ S₂ : AbstractConvexSpace X D} {F : D → Set X}
    (hγ : ∀ A : Finset D, A.Nonempty → S₁.gamma A ⊆ S₂.gamma A)
    (hF : S₂.IsKKMMap F) : S₁.IsKKMMap F :=
  fun A hA ↦ (hγ A hA).trans (hF A hA)

/-- Taking pointwise closures of a KKM correspondence yields a KKM correspondence. -/
lemma IsKKMMap.closure [TopologicalSpace X] {S : AbstractConvexSpace X D} {F : D → Set X}
    (hF : S.IsKKMMap F) : S.IsKKMMap (fun d ↦ closure (F d)) :=
  hF.mono fun _ ↦ subset_closure

/-- On the canonical convex-hull space `ofConvex E` of a real module `E`, `IsKKMMap` coincides with
`IsKKMMapOn Set.univ`. -/
theorem isKKMMap_ofConvex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (F : E → Set E) :
    (ofConvex E).IsKKMMap F ↔ IsKKMMapOn Set.univ F := by
  rw [isKKMMap_iff, isKKMMapOn_iff_finset]
  refine ⟨fun h A _ hAne ↦ ?_, fun h A hAne ↦ ?_⟩
  · simpa [gamma_ofConvex] using h A hAne
  · simpa [gamma_ofConvex] using h A (Set.subset_univ _) hAne

end KKMCorrespondences

/-! ### Partial KKM Principle, Open KKM Principle, and Inheritance -/

section PartialKKMPrinciple

variable {X D : Type*}

/-- An abstract convex space $(X, D; \Gamma)$ satisfies the *partial KKM principle* when every
closed-valued KKM correspondence $F : D \to 2^X$ has the finite intersection property. -/
class HasPartialKKM [TopologicalSpace X] (S : AbstractConvexSpace X D) : Prop where
  /-- Every closed-valued KKM correspondence on `S` has nonempty finite intersections. -/
  fip_of_isClosed_isKKMMap :
    ∀ F : D → Set X, (∀ d, IsClosed (F d)) → S.IsKKMMap F →
      ∀ A : Finset D, A.Nonempty → (⋂ d ∈ A, F d).Nonempty

/-- An abstract convex space $(X, D; \Gamma)$ satisfies the *open KKM principle* when every
open-valued KKM correspondence $F : D \to 2^X$ has the finite intersection property. -/
class HasOpenKKM [TopologicalSpace X] (S : AbstractConvexSpace X D) : Prop where
  /-- Every open-valued KKM correspondence on `S` has nonempty finite intersections. -/
  fip_of_isOpen_isKKMMap :
    ∀ F : D → Set X, (∀ d, IsOpen (F d)) → S.IsKKMMap F →
      ∀ A : Finset D, A.Nonempty → (⋂ d ∈ A, F d).Nonempty

/-- An abstract convex space $(X, D; \Gamma)$ is a *KKM space* when it satisfies both the partial
KKM principle and the open KKM principle. -/
class IsKKMSpace [TopologicalSpace X] (S : AbstractConvexSpace X D) : Prop extends
    S.HasPartialKKM, S.HasOpenKKM

/-- Equivalence characterizing `AbstractConvexSpace.IsKKMSpace` in terms of `HasPartialKKM` and
`HasOpenKKM`. -/
lemma isKKMSpace_iff [TopologicalSpace X] {S : AbstractConvexSpace X D} :
    S.IsKKMSpace ↔ S.HasPartialKKM ∧ S.HasOpenKKM :=
  ⟨fun h ↦ ⟨h.toHasPartialKKM, h.toHasOpenKKM⟩, fun ⟨_, _⟩ ↦ ⟨⟩⟩

/-- Under the partial KKM principle, the pointwise closures of any (not necessarily closed-valued)
KKM correspondence have the finite intersection property. -/
theorem HasPartialKKM.fip_closure [TopologicalSpace X] {S : AbstractConvexSpace X D}
    (hS : S.HasPartialKKM) {F : D → Set X} (hF : S.IsKKMMap F) {A : Finset D}
    (hA : A.Nonempty) : (⋂ d ∈ A, closure (F d)).Nonempty :=
  hS.fip_of_isClosed_isKKMMap (fun d ↦ closure (F d)) (fun _ ↦ isClosed_closure) hF.closure A hA

/-- Enlarging the hull sets $\Gamma_A$ preserves the partial KKM principle. -/
theorem HasPartialKKM.of_gamma_subset [TopologicalSpace X] {S₁ S₂ : AbstractConvexSpace X D}
    (hS : S₁.HasPartialKKM) (hγ : ∀ A : Finset D, A.Nonempty → S₁.gamma A ⊆ S₂.gamma A) :
    S₂.HasPartialKKM where
  fip_of_isClosed_isKKMMap F hclosed hKKM A hA :=
    hS.fip_of_isClosed_isKKMMap F hclosed (IsKKMMap.of_gamma_subset hγ hKKM) A hA

/-- Enlarging the hull sets $\Gamma_A$ preserves the open KKM principle. -/
theorem HasOpenKKM.of_gamma_subset [TopologicalSpace X] {S₁ S₂ : AbstractConvexSpace X D}
    (hS : S₁.HasOpenKKM) (hγ : ∀ A : Finset D, A.Nonempty → S₁.gamma A ⊆ S₂.gamma A) :
    S₂.HasOpenKKM where
  fip_of_isOpen_isKKMMap F hopen hKKM A hA :=
    hS.fip_of_isOpen_isKKMMap F hopen (IsKKMMap.of_gamma_subset hγ hKKM) A hA

/-- Enlarging the hull sets $\Gamma_A$ preserves being a KKM space. -/
theorem IsKKMSpace.of_gamma_subset [TopologicalSpace X] {S₁ S₂ : AbstractConvexSpace X D}
    (hS : S₁.IsKKMSpace) (hγ : ∀ A : Finset D, A.Nonempty → S₁.gamma A ⊆ S₂.gamma A) :
    S₂.IsKKMSpace :=
  let _ := hS.toHasPartialKKM.of_gamma_subset hγ
  let _ := hS.toHasOpenKKM.of_gamma_subset hγ
  ⟨⟩

private lemma fip_comapDom_of_fip {D' : Type*} (S : AbstractConvexSpace X D) (φ : D' → D)
    (P : Set X → Prop) (hP_univ : P Set.univ)
    (hP_biInter : ∀ (s : Finset D') (g : D' → Set X), (∀ d, P (g d)) → P (⋂ d ∈ s, g d))
    (hfip : ∀ G : D → Set X, (∀ d, P (G d)) → S.IsKKMMap G →
      ∀ B : Finset D, B.Nonempty → (⋂ d ∈ B, G d).Nonempty)
    (F' : D' → Set X) (hF'P : ∀ d', P (F' d')) (hF'KKM : (S.comapDom φ).IsKKMMap F')
    (A' : Finset D') (hA' : A'.Nonempty) : (⋂ d' ∈ A', F' d').Nonempty := by
  classical
  let B₀ : Finset D := A'.image φ
  have hB₀ : B₀.Nonempty := hA'.image φ
  let F : D → Set X := fun z ↦
    if z ∈ B₀ then ⋂ w ∈ A'.filter (fun w ↦ φ w = z), F' w else Set.univ
  have hFP : ∀ z, P (F z) := by
    intro z
    by_cases hz : z ∈ B₀
    · simp only [F, hz, ↓reduceIte]
      exact hP_biInter (A'.filter fun w ↦ φ w = z) F' hF'P
    · simp only [F, hz, ↓reduceIte]
      exact hP_univ
  have hFKKM : S.IsKKMMap F := by
    intro B hB x hx
    by_cases hsub : ∀ z ∈ B, z ∈ B₀
    · by_contra hxnot
      have hpick : ∀ z : B, ∃ w ∈ A', φ w = z.1 ∧ x ∉ F' w := by
        intro z
        have hzB₀ : z.1 ∈ B₀ := hsub z.1 z.2
        have hxF : x ∉ F z.1 := fun hxz ↦ hxnot (Set.mem_biUnion z.2 hxz)
        simp only [F, hzB₀, ↓reduceIte, Set.mem_iInter, Finset.mem_filter, not_forall] at hxF
        rcases hxF with ⟨w, hw, hxw⟩
        exact ⟨w, hw.1, hw.2, hxw⟩
      choose w _ hwφ hxw using hpick
      let B' : Finset D' := B.attach.image fun z ↦ w z
      have hB' : B'.Nonempty := hB.attach.image _
      have hB'φ : B'.image φ = B := by
        ext z
        simp only [B', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        constructor
        · rintro ⟨d', ⟨a, ha, rfl⟩, rfl⟩
          rw [hwφ ⟨a, ha⟩]
          exact ha
        · intro hz
          exact ⟨w ⟨z, hz⟩, ⟨z, hz, rfl⟩, hwφ ⟨z, hz⟩⟩
      have hx' : x ∈ (S.comapDom φ).gamma B' := by
        rw [gamma_comapDom, hB'φ]
        exact hx
      rcases Set.mem_iUnion₂.mp (hF'KKM B' hB' hx') with ⟨d', hd'B', hxd'⟩
      simp only [B', Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hd'B'
      rcases hd'B' with ⟨z, hzB, rfl⟩
      exact hxw ⟨z, hzB⟩ hxd'
    · push Not at hsub
      rcases hsub with ⟨z₀, hz₀B, hz₀B₀⟩
      refine Set.mem_biUnion hz₀B ?_
      simp [F, hz₀B₀]
  obtain ⟨y, hy⟩ := hfip F hFP hFKKM B₀ hB₀
  refine ⟨y, Set.mem_iInter₂.mpr fun d' hd'A' ↦ ?_⟩
  have hφB₀ : φ d' ∈ B₀ := Finset.mem_image_of_mem φ hd'A'
  have hyφ := Set.mem_iInter₂.mp hy (φ d') hφB₀
  simp only [F, hφB₀, ↓reduceIte] at hyφ
  exact Set.mem_iInter₂.mp hyφ d' (Finset.mem_filter.mpr ⟨hd'A', rfl⟩)

/-- Domain pullback along any map $\varphi : D' \to D$ preserves the partial KKM principle. -/
theorem hasPartialKKM_comapDom [TopologicalSpace X] {S : AbstractConvexSpace X D}
    {D' : Type*} (φ : D' → D) (hS : S.HasPartialKKM) : (S.comapDom φ).HasPartialKKM where
  fip_of_isClosed_isKKMMap F' hclosed hKKM A' hA' :=
    fip_comapDom_of_fip S φ IsClosed isClosed_univ
      (fun _ _ hg ↦ isClosed_biInter fun d _ ↦ hg d)
      hS.fip_of_isClosed_isKKMMap F' hclosed hKKM A' hA'

/-- Domain pullback along any map $\varphi : D' \to D$ preserves the open KKM principle. -/
theorem hasOpenKKM_comapDom [TopologicalSpace X] {S : AbstractConvexSpace X D}
    {D' : Type*} (φ : D' → D) (hS : S.HasOpenKKM) : (S.comapDom φ).HasOpenKKM where
    fip_of_isOpen_isKKMMap F' hopen hKKM A' hA' :=
      fip_comapDom_of_fip S φ IsOpen isOpen_univ
        (fun _ _ hg ↦ isOpen_biInter_finset fun d _ ↦ hg d)
        hS.fip_of_isOpen_isKKMMap F' hopen hKKM A' hA'

/-- Domain pullback along any map $\varphi : D' \to D$ preserves being a KKM space. -/
theorem isKKMSpace_comapDom [TopologicalSpace X] {S : AbstractConvexSpace X D}
    {D' : Type*} (φ : D' → D) (hS : S.IsKKMSpace) : (S.comapDom φ).IsKKMSpace :=
  let _ := hasPartialKKM_comapDom φ hS.toHasPartialKKM
  let _ := hasOpenKKM_comapDom φ hS.toHasOpenKKM
  ⟨⟩

/-- Ambient domain restriction to any subset $D' \subseteq D$ preserves the partial KKM
principle. -/
theorem hasPartialKKM_subspaceUniv [TopologicalSpace X] {S : AbstractConvexSpace X D}
    (D' : Set D) (hS : S.HasPartialKKM) : (S.subspaceUniv D').HasPartialKKM := by
  classical
  refine (hasPartialKKM_comapDom (Subtype.val : D' → D) hS).of_gamma_subset fun A _ ↦ ?_
  rw [gamma_subspaceUniv, gamma_comapDom]
  have heq : A.map (Function.Embedding.subtype _) = A.image Subtype.val := by
    ext d
    simp
  rw [heq]

/-- Ambient domain restriction to any subset $D' \subseteq D$ preserves the open KKM principle. -/
theorem hasOpenKKM_subspaceUniv [TopologicalSpace X] {S : AbstractConvexSpace X D}
    (D' : Set D) (hS : S.HasOpenKKM) : (S.subspaceUniv D').HasOpenKKM := by
  classical
  refine (hasOpenKKM_comapDom (Subtype.val : D' → D) hS).of_gamma_subset fun A _ ↦ ?_
  rw [gamma_subspaceUniv, gamma_comapDom]
  have heq : A.map (Function.Embedding.subtype _) = A.image Subtype.val := by
    ext d
    simp
  rw [heq]

/-- Ambient domain restriction to any subset $D' \subseteq D$ preserves being a KKM space. -/
theorem isKKMSpace_subspaceUniv [TopologicalSpace X] {S : AbstractConvexSpace X D}
    (D' : Set D) (hS : S.IsKKMSpace) : (S.subspaceUniv D').IsKKMSpace :=
  let _ := hasPartialKKM_subspaceUniv D' hS.toHasPartialKKM
  let _ := hasOpenKKM_subspaceUniv D' hS.toHasOpenKKM
  ⟨⟩

/-- Restricting to a closed $\Gamma$-convex subspace relative to $D' \subseteq D$ preserves the
partial KKM principle. -/
theorem hasPartialKKM_subspace_of_isClosed [TopologicalSpace X] {S : AbstractConvexSpace X D}
    {Y : Set X} {D' : Set D} (hY : S.IsGammaConvexRel Y D') (hY_closed : IsClosed Y)
    (hS : S.HasPartialKKM) : (S.subspace hY).HasPartialKKM := by
  classical
  refine ⟨fun F' hF'closed hF'KKM A' hA' ↦ ?_⟩
  let F : D → Set X := fun d ↦ if hd : d ∈ D' then Subtype.val '' F' ⟨d, hd⟩ else Set.univ
  have hFclosed : ∀ d, IsClosed (F d) := fun d ↦ by
    by_cases hd : d ∈ D'
    · simp only [F, hd, ↓reduceDIte]
      exact hY_closed.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp
        (hF'closed ⟨d, hd⟩)
    · simp only [F, hd, ↓reduceDIte]
      exact isClosed_univ
  have hFKKM : S.IsKKMMap F := by
    intro A hA x hx
    by_cases hsub : ∀ d ∈ A, d ∈ D'
    · let A_sub : Finset D' := A.attach.map
        ⟨fun d ↦ ⟨d.1, hsub d.1 d.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
      have hA_sub_map : A_sub.map (Function.Embedding.subtype _) = A := by
        ext d
        simp only [A_sub, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
          Function.Embedding.coe_subtype, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, _, hd, rfl⟩ ↦ hd, fun hd ↦ ⟨hsub d hd, d, hd, rfl⟩⟩
      have hA_sub_ne : A_sub.Nonempty := hA.attach.map
      have hxY : x ∈ Y := hY.gamma_subset (fun d hd ↦ hsub d hd) hx
      have hx_sub : (⟨x, hxY⟩ : Y) ∈ (S.subspace hY).gamma A_sub := by
        rw [gamma_subspace, hA_sub_map]
        exact hx
      rcases Set.mem_iUnion₂.mp (hF'KKM A_sub hA_sub_ne hx_sub) with ⟨d', hd'A_sub, hxd'⟩
      have hd'A : d'.1 ∈ A := by
        simpa [← hA_sub_map] using Finset.mem_map_of_mem (Function.Embedding.subtype _) hd'A_sub
      refine Set.mem_biUnion hd'A ?_
      simp only [F, d'.2, ↓reduceDIte]
      exact ⟨⟨x, hxY⟩, hxd', rfl⟩
    · push Not at hsub
      rcases hsub with ⟨d₀, hd₀A, hd₀D'⟩
      refine Set.mem_biUnion hd₀A ?_
      simp [F, hd₀D']
  let A : Finset D := A'.map (Function.Embedding.subtype _)
  have hA : A.Nonempty := hA'.map
  obtain ⟨x, hx⟩ := hS.fip_of_isClosed_isKKMMap F hFclosed hFKKM A hA
  rcases hA' with ⟨d₀', hd₀'⟩
  have hd₀A : d₀'.1 ∈ A := Finset.mem_map_of_mem (Function.Embedding.subtype _) hd₀'
  have hxF₀ := Set.mem_iInter₂.mp hx d₀'.1 hd₀A
  simp only [F, d₀'.2, ↓reduceDIte] at hxF₀
  rcases hxF₀ with ⟨⟨x', hx'Y⟩, _, rfl⟩
  refine ⟨⟨x', hx'Y⟩, Set.mem_iInter₂.mpr fun d' hd' ↦ ?_⟩
  have hdA : d'.1 ∈ A := Finset.mem_map_of_mem (Function.Embedding.subtype _) hd'
  have hxF := Set.mem_iInter₂.mp hx d'.1 hdA
  simp only [F, d'.2, ↓reduceDIte] at hxF
  rcases hxF with ⟨y, hyF', hyx⟩
  have hy_eq : y = ⟨x', hx'Y⟩ := Subtype.ext hyx
  exact hy_eq ▸ hyF'

/-! ### Real TVS Convex-Hull and Product KKM Space Instances -/

/-- Every real topological vector space equipped with its canonical convex-hull abstract convex
structure `ofConvex E` satisfies the partial KKM principle. -/
theorem hasPartialKKM_ofConvex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] : (ofConvex E).HasPartialKKM where
  fip_of_isClosed_isKKMMap F hclosed hKKM A hA := by
    have hKKM' : IsKKMMapOn Set.univ F := (isKKMMap_ofConvex_iff F).mp hKKM
    obtain ⟨x, hx, -⟩ := hKKM'.nonempty_biInter_inter_convexHull (Set.subset_univ _)
      A.finite_toSet (Finset.coe_nonempty.mpr hA) fun d _ ↦ hclosed d
    exact ⟨x, hx⟩

/-- Every convex subset $K$ of a real topological vector space equipped with `ofConvexSubset hK`
satisfies the partial KKM principle. -/
theorem hasPartialKKM_ofConvexSubset {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} (hK : Convex ℝ K) :
    (ofConvexSubset hK).HasPartialKKM where
  fip_of_isClosed_isKKMMap F hclosed hKKM A hA := by
    classical
    let F' : E → Set E := fun y ↦ if hy : y ∈ K then Subtype.val '' F ⟨y, hy⟩ else ∅
    have hKKM' : IsKKMMapOn K F' := by
      intro B hBK hBfin hBne x hx
      let B_K : Finset K := (hBfin.preimage Subtype.val_injective.injOn).toFinset
      have hB_img : Subtype.val '' (B_K : Set K) = B := by
        ext z
        simp only [B_K, Set.mem_image, Finset.mem_coe, Set.Finite.mem_toFinset,
          Set.mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hBK hz, hz⟩⟩
      have hB_K_ne : B_K.Nonempty := by
        rcases hBne with ⟨b, hb⟩
        exact ⟨⟨b, hBK hb⟩, by simp [B_K, hb]⟩
      have hxK : x ∈ K := convexHull_min hBK hK hx
      have hx_sub : (⟨x, hxK⟩ : K) ∈ (ofConvexSubset hK).gamma B_K := by
        rw [gamma_ofConvexSubset, hB_img]
        exact hx
      rcases Set.mem_iUnion₂.mp (hKKM B_K hB_K_ne hx_sub) with ⟨y, hyB_K, hxy⟩
      have hyB : y.1 ∈ B := by simpa [B_K] using hyB_K
      refine Set.mem_biUnion hyB ?_
      simp only [F', y.2, ↓reduceDIte]
      exact ⟨⟨x, hxK⟩, hxy, rfl⟩
    let A' : Set E := Subtype.val '' (A : Set K)
    have hA'K : A' ⊆ K := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hA'fin : A'.Finite := A.finite_toSet.image Subtype.val
    have hA'ne : A'.Nonempty := (Finset.coe_nonempty.mpr hA).image Subtype.val
    have hsub : convexHull ℝ A' ⊆ K := convexHull_min hA'K hK
    have hclosed' : ∀ x ∈ A', IsClosed (((↑) : convexHull ℝ A' → E) ⁻¹' F' x) := by
      intro x hx
      rcases hx with ⟨y, _, rfl⟩
      have hpre : ((↑) : convexHull ℝ A' → E) ⁻¹' F' y.1 = Set.inclusion hsub ⁻¹' F y := by
        ext z
        simp only [F', y.2, ↓reduceDIte, Set.mem_preimage, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, hz⟩ ↦ hz, fun hz ↦ ⟨hsub z.2, hz⟩⟩
      rw [hpre]
      exact (hclosed y).preimage (continuous_inclusion hsub)
    obtain ⟨x, hx_inter, hx_hull⟩ :=
      hKKM'.nonempty_biInter_inter_convexHull_of_isClosed_preimage hA'K hA'fin hA'ne hclosed'
    have hxK : x ∈ K := hsub hx_hull
    refine ⟨⟨x, hxK⟩, Set.mem_iInter₂.mpr fun y hyA ↦ ?_⟩
    have hxF' := Set.mem_iInter₂.mp hx_inter y.1 ⟨y, hyA, rfl⟩
    simp only [F', y.2, ↓reduceDIte, Set.mem_image, Subtype.exists, exists_and_right,
      exists_eq_right] at hxF'
    exact hxF'.2

private lemma exists_mem_kkmSimplex_forall_mem_of_isOpen {ι : Type*} [Fintype ι] [Nonempty ι]
    {V : ι → Set (kkmSimplex ι)} (hV_open : ∀ i, IsOpen (V i))
    (hface : ∀ s : Finset ι, s.Nonempty →
      ∀ w : kkmSimplex ι, (∀ i, i ∉ s → w.1 i = 0) → w ∈ ⋃ i ∈ s, V i) :
    ∃ w : kkmSimplex ι, ∀ i, w ∈ V i := by
  classical
  have : CompactSpace (kkmSimplex ι) := isCompact_iff_compactSpace.mp (isCompact_kkmSimplex ι)
  let O : ι → ℕ → Set (kkmSimplex ι) := fun i n ↦
    if ((V i)ᶜ).Nonempty then {w | 1 / ((n : ℝ) + 1) < Metric.infDist w (V i)ᶜ} else Set.univ
  let C : ι → ℕ → Set (kkmSimplex ι) := fun i n ↦
    if ((V i)ᶜ).Nonempty then {w | 1 / ((n : ℝ) + 1) ≤ Metric.infDist w (V i)ᶜ} else Set.univ
  have hO_open : ∀ i n, IsOpen (O i n) := fun i n ↦ by
    dsimp only [O]
    split_ifs
    · exact isOpen_lt continuous_const (Metric.continuous_infDist_pt _)
    · exact isOpen_univ
  have hC_closed : ∀ i n, IsClosed (C i n) := fun i n ↦ by
    dsimp only [C]
    split_ifs
    · exact isClosed_le continuous_const (Metric.continuous_infDist_pt _)
    · exact isClosed_univ
  have hO_sub_C : ∀ i n, O i n ⊆ C i n := fun i n w hw ↦ by
    dsimp only [O, C] at hw ⊢
    split_ifs at hw ⊢
    · exact Set.mem_ofPred_eq.mpr (Set.mem_ofPred_eq.mp hw).le
    · trivial
  have hC_sub_V : ∀ i n, C i n ⊆ V i := fun i n w hw ↦ by
    dsimp only [C] at hw
    split_ifs at hw with hne
    · have hw' : 1 / ((n : ℝ) + 1) ≤ Metric.infDist w (V i)ᶜ := Set.mem_ofPred_eq.mp hw
      have hpos : 0 < Metric.infDist w (V i)ᶜ := lt_of_lt_of_le (by positivity) hw'
      by_contra hwV
      have hzero : Metric.infDist w (V i)ᶜ = 0 := Metric.infDist_zero_of_mem hwV
      linarith
    · by_contra hwV
      exact hne ⟨w, hwV⟩
  have hO_mono : ∀ i {m n}, m ≤ n → O i m ⊆ O i n := fun i {m n} hmn w hw ↦ by
    dsimp only [O] at hw ⊢
    split_ifs at hw ⊢
    · have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
      exact Set.mem_ofPred_eq.mpr (hle.trans_lt (Set.mem_ofPred_eq.mp hw))
    · trivial
  have hV_sub_iUnion_O : ∀ i, V i ⊆ ⋃ n : ℕ, O i n := fun i w hwV ↦ by
    by_cases hne : ((V i)ᶜ).Nonempty
    · have hpos : 0 < Metric.infDist w (V i)ᶜ :=
        ((hV_open i).isClosed_compl.notMem_iff_infDist_pos hne).mp (not_not.mpr hwV)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
      refine Set.mem_iUnion.mpr ⟨n, ?_⟩
      simp only [O, hne, ↓reduceIte, Set.mem_ofPred_eq]
      exact hn
    · refine Set.mem_iUnion.mpr ⟨0, ?_⟩
      simp only [O, hne, ↓reduceIte, Set.mem_univ]
  have hbound_s : ∀ s : Finset ι, s.Nonempty →
      ∃ n : ℕ, {w : kkmSimplex ι | ∀ i, i ∉ s → w.1 i = 0} ⊆ ⋃ i ∈ s, O i n := by
    intro s hs
    let F_s : Set (kkmSimplex ι) := {w | ∀ i, i ∉ s → w.1 i = 0}
    have hF_s_closed : IsClosed F_s := by
      have heq : F_s = ⋂ i : ι, ⋂ (_ : i ∉ s),
          ((fun w : kkmSimplex ι ↦ w.1 i) ⁻¹' {0}) := by
        ext w
        simp [F_s]
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
        isClosed_singleton.preimage ((continuous_apply i).comp continuous_subtype_val)
    have hcov : F_s ⊆ ⋃ n : ℕ, ⋃ i ∈ s, O i n := by
      intro w hw
      rcases Set.mem_iUnion₂.mp (hface s hs w hw) with ⟨i, his, hwi⟩
      rcases Set.mem_iUnion.mp (hV_sub_iUnion_O i hwi) with ⟨n, hwin⟩
      exact Set.mem_iUnion.mpr ⟨n, Set.mem_biUnion his hwin⟩
    obtain ⟨t, ht⟩ := hF_s_closed.isCompact.elim_finite_subcover (fun n : ℕ ↦ ⋃ i ∈ s, O i n)
      (fun n ↦ isOpen_biUnion fun i _ ↦ hO_open i n) hcov
    refine ⟨t.sup id, ht.trans (Set.iUnion₂_subset fun n hn ↦ Set.iUnion₂_mono fun i _ ↦ ?_)⟩
    exact hO_mono i (Finset.le_sup (f := id) hn)
  choose ns hns using hbound_s
  let S_ne : Finset (Finset ι) := Finset.univ.filter Finset.Nonempty
  let N : ℕ := S_ne.sup fun s ↦ if hs : s.Nonempty then ns s hs else 0
  have hface_C : ∀ s : Finset ι, s.Nonempty →
      ∀ w : kkmSimplex ι, (∀ i, i ∉ s → w.1 i = 0) → w ∈ ⋃ i ∈ s, C i N := by
    intro s hs w hw
    rcases Set.mem_iUnion₂.mp (hns s hs hw) with ⟨i, his, hwi⟩
    have hleN : ns s hs ≤ N := by
      have h := Finset.le_sup (f := fun t : Finset ι ↦ if ht : t.Nonempty then ns t ht else 0)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ s, hs⟩)
      simpa [hs] using h
    exact Set.mem_biUnion his (hO_sub_C i N (hO_mono i hleN hwi))
  let C' : ι → Set (ι → ℝ) := fun i ↦ Subtype.val '' C i N
  have hC'_closed : ∀ i, IsClosed (C' i) := fun i ↦
    ((hC_closed i N).isCompact.image continuous_subtype_val).isClosed
  have hC'_ne : ∀ i, (C' i).Nonempty := fun i ↦ by
    let e_i : ι → ℝ := fun j ↦ if j = i then 1 else 0
    have he_i : e_i ∈ kkmSimplex ι :=
      ⟨fun j ↦ by by_cases h : j = i <;> simp [e_i, h], by simp [e_i]⟩
    have hsupp : ∀ j, j ∉ ({i} : Finset ι) → e_i j = 0 := fun j hj ↦ by
      simp [e_i, Finset.mem_singleton.not.mp hj]
    have hmem := hface_C {i} (Finset.singleton_nonempty i) ⟨e_i, he_i⟩ hsupp
    simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left] at hmem
    exact ⟨e_i, ⟨e_i, he_i⟩, hmem, rfl⟩
  have hC'_cov : ∀ w ∈ kkmSimplex ι, ∃ i, 0 < w i ∧ w ∈ C' i := fun w hw ↦ by
    let s : Finset ι := Finset.univ.filter fun i ↦ 0 < w i
    have hs_sum : ∑ i ∈ s, w i = 1 := by
      rw [← hw.2, ← Finset.sum_subset (Finset.subset_univ s)]
      intro i _ hi
      exact le_antisymm (not_lt.mp (by simpa [s] using hi)) (hw.1 i)
    have hs_ne : s.Nonempty := Finset.nonempty_of_sum_ne_zero (hs_sum.trans_ne one_ne_zero)
    have hsupp : ∀ i, i ∉ s → w i = 0 := fun i hi ↦
      le_antisymm (not_lt.mp (by simpa [s] using hi)) (hw.1 i)
    rcases Set.mem_iUnion₂.mp (hface_C s hs_ne ⟨w, hw⟩ hsupp) with ⟨i, his, hwi⟩
    exact ⟨i, (Finset.mem_filter.mp his).2, ⟨w, hw⟩, hwi, rfl⟩
  obtain ⟨w, hw, hall⟩ := exists_mem_kkmSimplex_forall_mem_of_isClosed hC'_closed hC'_ne hC'_cov
  refine ⟨⟨w, hw⟩, fun i ↦ ?_⟩
  rcases hall i with ⟨w', hw'C, hw'eq⟩
  have hw'_eq : w' = ⟨w, hw⟩ := Subtype.ext hw'eq
  exact hC_sub_V i N (hw'_eq ▸ hw'C)

/-- Every convex subset $K$ of a real topological vector space equipped with `ofConvexSubset hK`
satisfies the open KKM principle. -/
theorem hasOpenKKM_ofConvexSubset {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} (hK : Convex ℝ K) :
    (ofConvexSubset hK).HasOpenKKM where
  fip_of_isOpen_isKKMMap F hopen hKKM A hA := by
    classical
    have : Nonempty ↥A := hA.to_subtype
    let bFun : (↥A → ℝ) → E := fun w ↦ ∑ i : ↥A, w i • (i.1 : K).1
    have hbFun_cont : Continuous bFun :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
    have hb_mem : ∀ w ∈ kkmSimplex ↥A, bFun w ∈ K := fun w hw ↦ by
      obtain ⟨s, -, -, hs_hull⟩ :=
        exists_finset_pos_mem_convexHull_image (fun i : ↥A ↦ (i.1 : K).1) hw
      exact convexHull_min (by rintro _ ⟨i, _, rfl⟩; exact i.1.2) hK hs_hull
    let b : kkmSimplex ↥A → K := fun w ↦ ⟨bFun w.1, hb_mem w.1 w.2⟩
    have hb_cont : Continuous b := (hbFun_cont.comp continuous_subtype_val).subtype_mk _
    have hface : ∀ s : Finset ↥A, s.Nonempty →
        ∀ w : kkmSimplex ↥A, (∀ i, i ∉ s → w.1 i = 0) → w ∈ ⋃ i ∈ s, b ⁻¹' F i.1 := by
      intro s hs w hw_supp
      let B : Finset K := s.image fun i : ↥A ↦ i.1
      have hB : B.Nonempty := hs.image _
      have hb_hull : bFun w.1 ∈ convexHull ℝ (Subtype.val '' (B : Set K)) := by
        have hsum_s : bFun w.1 = ∑ i ∈ s, w.1 i • (i.1 : K).1 := by
          dsimp only [bFun]
          rw [← Finset.sum_subset (Finset.subset_univ s)]
          intro i _ hi
          simp [hw_supp i hi]
        have hw_sum : ∑ i ∈ s, w.1 i = 1 := by
          rw [← w.2.2, ← Finset.sum_subset (Finset.subset_univ s)]
          intro i _ hi
          exact hw_supp i hi
        rw [hsum_s]
        refine (convex_convexHull ℝ _).sum_mem (fun i _ ↦ w.2.1 i) hw_sum fun i hi ↦ ?_
        exact subset_convexHull ℝ _ ⟨i.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hi), rfl⟩
      have hbg : b w ∈ (ofConvexSubset hK).gamma B := by
        rw [gamma_ofConvexSubset]
        exact hb_hull
      rcases Set.mem_iUnion₂.mp (hKKM B hB hbg) with ⟨y, hyB, hby⟩
      rcases Finset.mem_image.mp hyB with ⟨i, his, rfl⟩
      exact Set.mem_biUnion his hby
    obtain ⟨w, hw⟩ :=
      exists_mem_kkmSimplex_forall_mem_of_isOpen (fun i : ↥A ↦ (hopen i.1).preimage hb_cont) hface
    exact ⟨b w, Set.mem_iInter₂.mpr fun y hyA ↦ hw ⟨y, hyA⟩⟩

/-- Every convex subset $K$ of a real topological vector space equipped with `ofConvexSubset hK` is
a KKM space. -/
theorem isKKMSpace_ofConvexSubset {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] {K : Set E} (hK : Convex ℝ K) :
    (ofConvexSubset hK).IsKKMSpace :=
  let _ := hasPartialKKM_ofConvexSubset hK
  let _ := hasOpenKKM_ofConvexSubset hK
  ⟨⟩

private lemma fip_of_homeomorph_gamma_subset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (S_X : AbstractConvexSpace X X) (S_Y : AbstractConvexSpace Y Y) (e : X ≃ₜ Y)
    (hγ : ∀ B : Finset Y, B.Nonempty →
      e.symm '' S_Y.gamma B ⊆ S_X.gamma (B.map e.symm.toEquiv.toEmbedding))
    (P_Y : Set Y → Prop)
    (hfip : ∀ F : Y → Set Y, (∀ y, P_Y (F y)) → S_Y.IsKKMMap F →
      ∀ B : Finset Y, B.Nonempty → (⋂ y ∈ B, F y).Nonempty)
    (F : X → Set X) (hF : ∀ x, P_Y (e.symm ⁻¹' F x)) (hFKKM : S_X.IsKKMMap F)
    (A : Finset X) (hA : A.Nonempty) : (⋂ x ∈ A, F x).Nonempty := by
  let F₁ : Y → Set Y := fun y ↦ e.symm ⁻¹' F (e.symm y)
  have hF₁P : ∀ y, P_Y (F₁ y) := fun y ↦ hF (e.symm y)
  have hF₁KKM : S_Y.IsKKMMap F₁ := by
    intro B hB y hy
    let B' : Finset X := B.map e.symm.toEquiv.toEmbedding
    have hey : e.symm y ∈ S_X.gamma B' := hγ B hB ⟨y, hy, rfl⟩
    rcases Set.mem_iUnion₂.mp (hFKKM B' hB.map hey) with ⟨x, hxB', hfx⟩
    rcases Finset.mem_map.mp hxB' with ⟨z, hzB, rfl⟩
    exact Set.mem_biUnion hzB hfx
  obtain ⟨y, hy⟩ := hfip F₁ hF₁P hF₁KKM (A.map e.toEquiv.toEmbedding) hA.map
  refine ⟨e.symm y, Set.mem_iInter₂.mpr fun x hxA ↦ ?_⟩
  have hye := Set.mem_iInter₂.mp hy (e x) (Finset.mem_map.mpr ⟨x, hxA, rfl⟩)
  simpa [F₁] using hye

/-- Every real topological vector space equipped with its canonical convex-hull abstract convex
structure `ofConvex E` satisfies the open KKM principle. -/
theorem hasOpenKKM_ofConvex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] : (ofConvex E).HasOpenKKM where
  fip_of_isOpen_isKKMMap F hopen hKKM A hA := by
    let e : E ≃ₜ (Set.univ : Set E) := Homeomorph.Set.univ E |>.symm
    refine fip_of_homeomorph_gamma_subset (ofConvex E) (ofConvexSubset (convex_univ (𝕜 := ℝ))) e
      ?_ IsOpen (hasOpenKKM_ofConvexSubset (convex_univ (𝕜 := ℝ))).fip_of_isOpen_isKKMMap
      F (fun x ↦ (hopen x).preimage e.symm.continuous) hKKM A hA
    rintro B _ _ ⟨y, hy, rfl⟩
    rw [gamma_ofConvexSubset] at hy
    rw [gamma_ofConvex]
    have himg : Subtype.val '' (B : Set (Set.univ : Set E)) =
        (B.map e.symm.toEquiv.toEmbedding : Set E) := by
      ext z
      simp only [Set.mem_image, Finset.mem_coe, Finset.coe_map, Function.Embedding.coeFn_mk]
      exact ⟨fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, hyz⟩, fun ⟨y, hy, hyz⟩ ↦ ⟨y, hy, hyz⟩⟩
    rw [← himg]
    exact hy

/-- Every real topological vector space equipped with its canonical convex-hull abstract convex
structure `ofConvex E` is a KKM space. -/
theorem isKKMSpace_ofConvex {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [ContinuousAdd E] [ContinuousSMul ℝ E] : (ofConvex E).IsKKMSpace :=
  let _ := hasPartialKKM_ofConvex (E := E)
  let _ := hasOpenKKM_ofConvex (E := E)
  ⟨⟩

private def piSubsetHomeomorph {I : Type*} {E : I → Type*}
    [∀ i, TopologicalSpace (E i)] (C : ∀ i, Set (E i)) :
    (∀ i, C i) ≃ₜ Set.univ.pi C where
  toFun x := ⟨fun i ↦ (x i).1, fun i _ ↦ (x i).2⟩
  invFun y i := ⟨y.1 i, y.2 i trivial⟩
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun :=
    Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_subtype_val.comp (continuous_apply i)) _
  continuous_invFun :=
    continuous_pi fun i ↦
      Continuous.subtype_mk ((continuous_apply i).comp continuous_subtype_val) _

private lemma pi_ofConvexSubset_gamma_subset {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    {C : ∀ i, Set (E i)} (hC : ∀ i, Convex ℝ (C i)) :
    let e := piSubsetHomeomorph C
    ∀ B : Finset (Set.univ.pi C), B.Nonempty →
      e.symm '' (ofConvexSubset (convex_pi fun i _ ↦ hC i)).gamma B ⊆
        (pi (fun i ↦ C i) (fun i ↦ C i) (fun i ↦ ofConvexSubset (hC i))).gamma
          (B.map e.symm.toEquiv.toEmbedding) := by
  classical
  intro e B hB x hx
  rcases hx with ⟨y, hy, rfl⟩
  rw [gamma_ofConvexSubset] at hy
  rw [mem_gamma_pi_iff]
  refine ⟨hB.map, fun i ↦ ?_⟩
  rw [gamma_ofConvexSubset]
  let S_i : Set (E i) := convexHull ℝ (Subtype.val ''
    (((B.map e.symm.toEquiv.toEmbedding).image fun a ↦ a i : Finset (C i)) : Set (C i)))
  have hsub : Subtype.val '' (B : Set (Set.univ.pi C)) ⊆
      (LinearMap.proj i : (∀ j, E j) →ₗ[ℝ] E i) ⁻¹' S_i := by
    rintro _ ⟨z, hz, rfl⟩
    refine Set.mem_preimage.mpr (subset_convexHull ℝ _ ?_)
    exact ⟨e.symm z i, Finset.mem_coe.mpr (Finset.mem_image_of_mem _
      (Finset.mem_map.mpr ⟨z, hz, rfl⟩)), rfl⟩
  have hconv : Convex ℝ ((LinearMap.proj i : (∀ j, E j) →ₗ[ℝ] E i) ⁻¹' S_i) :=
    (convex_convexHull ℝ _).linear_preimage (LinearMap.proj i : (∀ j, E j) →ₗ[ℝ] E i)
  exact convexHull_min hsub hconv hy

/-- An arbitrary Cartesian product of convex subsets of real topological vector spaces equipped
with the product abstract convex structure satisfies the partial KKM principle. -/
theorem hasPartialKKM_pi_ofConvexSubset {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    {C : ∀ i, Set (E i)} (hC : ∀ i, Convex ℝ (C i)) :
    (pi (fun i ↦ C i) (fun i ↦ C i) (fun i ↦ ofConvexSubset (hC i))).HasPartialKKM where
  fip_of_isClosed_isKKMMap F hclosed hKKM A hA :=
    fip_of_homeomorph_gamma_subset
      (pi (fun i ↦ C i) (fun i ↦ C i) (fun i ↦ ofConvexSubset (hC i)))
      (ofConvexSubset (convex_pi fun i _ ↦ hC i)) (piSubsetHomeomorph C)
      (pi_ofConvexSubset_gamma_subset hC)
      IsClosed (hasPartialKKM_ofConvexSubset (convex_pi fun i _ ↦ hC i)).fip_of_isClosed_isKKMMap
      F (fun x ↦ (hclosed x).preimage (piSubsetHomeomorph C).symm.continuous) hKKM A hA

/-- An arbitrary Cartesian product of convex subsets of real topological vector spaces equipped
with the product abstract convex structure satisfies the open KKM principle. -/
theorem hasOpenKKM_pi_ofConvexSubset {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    {C : ∀ i, Set (E i)} (hC : ∀ i, Convex ℝ (C i)) :
    (pi (fun i ↦ C i) (fun i ↦ C i) (fun i ↦ ofConvexSubset (hC i))).HasOpenKKM where
  fip_of_isOpen_isKKMMap F hopen hKKM A hA :=
    fip_of_homeomorph_gamma_subset
      (pi (fun i ↦ C i) (fun i ↦ C i) (fun i ↦ ofConvexSubset (hC i)))
      (ofConvexSubset (convex_pi fun i _ ↦ hC i)) (piSubsetHomeomorph C)
      (pi_ofConvexSubset_gamma_subset hC)
      IsOpen (hasOpenKKM_ofConvexSubset (convex_pi fun i _ ↦ hC i)).fip_of_isOpen_isKKMMap
      F (fun x ↦ (hopen x).preimage (piSubsetHomeomorph C).symm.continuous) hKKM A hA

/-- An arbitrary Cartesian product of convex subsets of real topological vector spaces equipped
with the product abstract convex structure is a KKM space. -/
theorem isKKMSpace_pi_ofConvexSubset {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)]
    {C : ∀ i, Set (E i)} (hC : ∀ i, Convex ℝ (C i)) :
    (pi (fun i ↦ C i) (fun i ↦ C i) (fun i ↦ ofConvexSubset (hC i))).IsKKMSpace :=
  let _ := hasPartialKKM_pi_ofConvexSubset hC
  let _ := hasOpenKKM_pi_ofConvexSubset hC
  ⟨⟩

private lemma ofConvex_gamma_subset_pi {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]
    (A : Finset (∀ i, E i)) (hA : A.Nonempty) :
    (ofConvex (∀ i, E i)).gamma A ⊆ (pi E E (fun i ↦ ofConvex (E i))).gamma A := by
  classical
  intro x hx
  rw [gamma_ofConvex] at hx
  rw [mem_gamma_pi_iff]
  refine ⟨hA, fun i ↦ ?_⟩
  rw [gamma_ofConvex]
  let S_i : Set (E i) := convexHull ℝ ((A.image fun a ↦ a i : Finset (E i)) : Set (E i))
  have hsub : (A : Set (∀ j, E j)) ⊆ (LinearMap.proj i : (∀ j, E j) →ₗ[ℝ] E i) ⁻¹' S_i := by
    intro a ha
    exact Set.mem_preimage.mpr (subset_convexHull ℝ _
      (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ ha)))
  exact convexHull_min hsub ((convex_convexHull ℝ _).linear_preimage _) hx

/-- An arbitrary Cartesian product of real topological vector spaces equipped with the product
abstract convex structure satisfies the partial KKM principle. -/
theorem hasPartialKKM_pi_ofConvex {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)] :
    (pi E E (fun i ↦ ofConvex (E i))).HasPartialKKM :=
  (hasPartialKKM_ofConvex (E := ∀ i, E i)).of_gamma_subset ofConvex_gamma_subset_pi

/-- An arbitrary Cartesian product of real topological vector spaces equipped with the product
abstract convex structure satisfies the open KKM principle. -/
theorem hasOpenKKM_pi_ofConvex {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)] :
    (pi E E (fun i ↦ ofConvex (E i))).HasOpenKKM :=
  (hasOpenKKM_ofConvex (E := ∀ i, E i)).of_gamma_subset ofConvex_gamma_subset_pi

/-- An arbitrary Cartesian product of real topological vector spaces equipped with the product
abstract convex structure is a KKM space. -/
theorem isKKMSpace_pi_ofConvex {I : Type*} {E : I → Type*}
    [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)] [∀ i, TopologicalSpace (E i)]
    [∀ i, ContinuousAdd (E i)] [∀ i, ContinuousSMul ℝ (E i)] :
    (pi E E (fun i ↦ ofConvex (E i))).IsKKMSpace :=
  let _ := hasPartialKKM_pi_ofConvex (E := E)
  let _ := hasOpenKKM_pi_ofConvex (E := E)
  ⟨⟩

end PartialKKMPrinciple

/-! ### $\Gamma$-Quasiconcave and $\Gamma$-Quasiconvex Functions -/

section GammaQuasiconcavity

variable {X D : Type*}

/-- An extended real-valued function $f : X \to \overline{\mathbb{R}}$ is *$\Gamma$-quasiconcave*
along $\iota : D \to X$ on $(X, D; \Gamma)$ if every strict superlevel set
$\{x \in X \mid r < f(x)\}$ ($r \in \overline{\mathbb{R}}$) is $\Gamma$-convex along $\iota$. -/
def IsGammaQuasiconcaveOn (S : AbstractConvexSpace X D) (ι : D → X) (f : X → EReal) : Prop :=
  ∀ r : EReal, S.IsGammaConvexOn ι {x | r < f x}

/-- Definitional unfolding of `AbstractConvexSpace.IsGammaQuasiconcaveOn`. -/
lemma isGammaQuasiconcaveOn_def (S : AbstractConvexSpace X D) (ι : D → X) (f : X → EReal) :
    S.IsGammaQuasiconcaveOn ι f = (∀ r : EReal, S.IsGammaConvexOn ι {x | r < f x}) :=
  propext Iff.rfl

/-- Unfolding equivalence for `AbstractConvexSpace.IsGammaQuasiconcaveOn`. -/
@[grind =]
lemma isGammaQuasiconcaveOn_iff {S : AbstractConvexSpace X D} {ι : D → X} {f : X → EReal} :
    S.IsGammaQuasiconcaveOn ι f ↔ ∀ r : EReal, S.IsGammaConvexOn ι {x | r < f x} := Iff.rfl

/-- When $D = X$, $f : X \to \overline{\mathbb{R}}$ is *$\Gamma$-quasiconcave* on $(X; \Gamma)$
if every strict superlevel set $\{x \in X \mid r < f(x)\}$ is $\Gamma$-convex. -/
abbrev IsGammaQuasiconcave (S : AbstractConvexSpace X X) (f : X → EReal) : Prop :=
  S.IsGammaQuasiconcaveOn id f

/-- Definitional unfolding of `AbstractConvexSpace.IsGammaQuasiconcave`. -/
lemma isGammaQuasiconcave_def (S : AbstractConvexSpace X X) (f : X → EReal) :
    S.IsGammaQuasiconcave f = (∀ r : EReal, S.IsGammaConvex {x | r < f x}) :=
  propext Iff.rfl

/-- Unfolding equivalence for `AbstractConvexSpace.IsGammaQuasiconcave`. -/
@[grind =]
lemma isGammaQuasiconcave_iff {S : AbstractConvexSpace X X} {f : X → EReal} :
    S.IsGammaQuasiconcave f ↔ ∀ r : EReal, S.IsGammaConvex {x | r < f x} := Iff.rfl

/-- An extended real-valued function $f : X \to \overline{\mathbb{R}}$ is *$\Gamma$-quasiconvex*
along $\iota : D \to X$ on $(X, D; \Gamma)$ if every strict sublevel set $\{x \in X \mid f(x) < r\}$
($r \in \overline{\mathbb{R}}$) is $\Gamma$-convex along $\iota$. -/
def IsGammaQuasiconvexOn (S : AbstractConvexSpace X D) (ι : D → X) (f : X → EReal) : Prop :=
  ∀ r : EReal, S.IsGammaConvexOn ι {x | f x < r}

/-- Definitional unfolding of `AbstractConvexSpace.IsGammaQuasiconvexOn`. -/
lemma isGammaQuasiconvexOn_def (S : AbstractConvexSpace X D) (ι : D → X) (f : X → EReal) :
    S.IsGammaQuasiconvexOn ι f = (∀ r : EReal, S.IsGammaConvexOn ι {x | f x < r}) :=
  propext Iff.rfl

/-- Unfolding equivalence for `AbstractConvexSpace.IsGammaQuasiconvexOn`. -/
@[grind =]
lemma isGammaQuasiconvexOn_iff {S : AbstractConvexSpace X D} {ι : D → X} {f : X → EReal} :
    S.IsGammaQuasiconvexOn ι f ↔ ∀ r : EReal, S.IsGammaConvexOn ι {x | f x < r} := Iff.rfl

/-- When $D = X$, $f : X \to \overline{\mathbb{R}}$ is *$\Gamma$-quasiconvex* on $(X; \Gamma)$
if every strict sublevel set $\{x \in X \mid f(x) < r\}$ is $\Gamma$-convex. -/
abbrev IsGammaQuasiconvex (S : AbstractConvexSpace X X) (f : X → EReal) : Prop :=
  S.IsGammaQuasiconvexOn id f

/-- Definitional unfolding of `AbstractConvexSpace.IsGammaQuasiconvex`. -/
lemma isGammaQuasiconvex_def (S : AbstractConvexSpace X X) (f : X → EReal) :
    S.IsGammaQuasiconvex f = (∀ r : EReal, S.IsGammaConvex {x | f x < r}) :=
  propext Iff.rfl

/-- Unfolding equivalence for `AbstractConvexSpace.IsGammaQuasiconvex`. -/
@[grind =]
lemma isGammaQuasiconvex_iff {S : AbstractConvexSpace X X} {f : X → EReal} :
    S.IsGammaQuasiconvex f ↔ ∀ r : EReal, S.IsGammaConvex {x | f x < r} := Iff.rfl

/-- A function $f : X \to \overline{\mathbb{R}}$ is $\Gamma$-quasiconvex along $\iota$ if and
only if $-f$ is $\Gamma$-quasiconcave along $\iota$. -/
lemma isGammaQuasiconvexOn_iff_isGammaQuasiconcaveOn_neg {S : AbstractConvexSpace X D}
    {ι : D → X} {f : X → EReal} :
    S.IsGammaQuasiconvexOn ι f ↔ S.IsGammaQuasiconcaveOn ι (fun x ↦ -f x) := by
  simp only [isGammaQuasiconvexOn_iff, isGammaQuasiconcaveOn_iff]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have heq : {x | r < -f x} = {x | f x < -r} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      exact EReal.lt_neg_comm
    rw [heq]
    exact h (-r)
  · have heq : {x | f x < r} = {x | -r < -f x} := by
      ext x
      simp only [Set.mem_ofPred_eq]
      exact EReal.neg_lt_neg_iff.symm
    rw [heq]
    exact h (-r)

/-- A function $f : X \to \overline{\mathbb{R}}$ is $\Gamma$-quasiconvex on $(X; \Gamma)$ iff
$-f$ is $\Gamma$-quasiconcave on $(X; \Gamma)$. -/
lemma isGammaQuasiconvex_iff_isGammaQuasiconcave_neg {S : AbstractConvexSpace X X}
    {f : X → EReal} :
    S.IsGammaQuasiconvex f ↔ S.IsGammaQuasiconcave (fun x ↦ -f x) :=
  isGammaQuasiconvexOn_iff_isGammaQuasiconcaveOn_neg

/-- A function $f : X \to \overline{\mathbb{R}}$ is $\Gamma$-quasiconcave along $\iota$ iff all
real strict superlevel sets $\{x \in X \mid (r : \overline{\mathbb{R}}) < f(x)\}$
($r \in \mathbb{R}$) are $\Gamma$-convex along $\iota$. -/
lemma isGammaQuasiconcaveOn_iff_forall_real {S : AbstractConvexSpace X D} {ι : D → X}
    {f : X → EReal} :
    S.IsGammaQuasiconcaveOn ι f ↔ ∀ r : ℝ, S.IsGammaConvexOn ι {x | (r : EReal) < f x} := by
  refine ⟨fun h r ↦ h (r : EReal), fun h r ↦ ?_⟩
  induction r using EReal.rec with
  | bot =>
    rw [isGammaConvexOn_iff_forall_finset]
    intro A hA hAne
    have hlt : ∀ d ∈ A, (⊥ : EReal) < f (ι d) := fun d hd ↦ hA hd
    have hm_gt : (⊥ : EReal) < A.inf' hAne (fun d ↦ f (ι d)) := (Finset.lt_inf'_iff hAne).mpr hlt
    have hr : ∃ r : ℝ, (r : EReal) < A.inf' hAne (fun d ↦ f (ι d)) := by
      generalize hm : A.inf' hAne (fun d ↦ f (ι d)) = m at hm_gt ⊢
      induction m using EReal.rec with
      | bot => exact False.elim (lt_irrefl (⊥ : EReal) hm_gt)
      | coe m₀ => exact ⟨m₀ - 1, EReal.coe_lt_coe_iff.mpr (sub_one_lt m₀)⟩
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
    rcases hr with ⟨r, hr⟩
    have hAr : (A : Set D) ⊆ ι ⁻¹' {x | (r : EReal) < f x} := fun d hd ↦
      hr.trans_le (Finset.inf'_le (fun d ↦ f (ι d)) hd)
    have hsub : S.gamma A ⊆ {x | (r : EReal) < f x} :=
      (isGammaConvexOn_iff_forall_finset.mp (h r)) A hAr hAne
    exact hsub.trans fun x hx ↦ Set.mem_ofPred_eq.mpr (bot_le.trans_lt (Set.mem_ofPred_eq.mp hx))
  | coe r₀ => exact h r₀
  | top =>
    have heq : {x | (⊤ : EReal) < f x} = ∅ := by
      ext x
      simp [not_top_lt]
    rw [heq]
    simp

/-- A function $f : X \to \overline{\mathbb{R}}$ is $\Gamma$-quasiconvex along $\iota$ iff all
real strict sublevel sets $\{x \in X \mid f(x) < (r : \overline{\mathbb{R}})\}$ ($r \in \mathbb{R}$)
are $\Gamma$-convex along $\iota$. -/
lemma isGammaQuasiconvexOn_iff_forall_real {S : AbstractConvexSpace X D} {ι : D → X}
    {f : X → EReal} :
    S.IsGammaQuasiconvexOn ι f ↔ ∀ r : ℝ, S.IsGammaConvexOn ι {x | f x < (r : EReal)} := by
  rw [isGammaQuasiconvexOn_iff_isGammaQuasiconcaveOn_neg, isGammaQuasiconcaveOn_iff_forall_real]
  refine ⟨fun h r ↦ ?_, fun h r ↦ ?_⟩
  · have heq : {x | f x < (r : EReal)} = {x | ((-r : ℝ) : EReal) < -f x} := by
      ext x
      simp only [Set.mem_ofPred_eq, EReal.coe_neg]
      exact EReal.neg_lt_neg_iff.symm
    rw [heq]
    exact h (-r)
  · have heq : {x | (r : EReal) < -f x} = {x | f x < ((-r : ℝ) : EReal)} := by
      ext x
      simp only [Set.mem_ofPred_eq, EReal.coe_neg]
      exact EReal.lt_neg_comm
    rw [heq]
    exact h (-r)

/-- A real-valued function $f : X \to \mathbb{R}$ is $\Gamma$-quasiconcave along $\iota$ iff
every real strict superlevel set $\{x \in X \mid r < f(x)\}$ ($r \in \mathbb{R}$) is
$\Gamma$-convex along $\iota$. -/
lemma isGammaQuasiconcaveOn_coe_iff {S : AbstractConvexSpace X D} {ι : D → X} {f : X → ℝ} :
    S.IsGammaQuasiconcaveOn ι (fun x ↦ (f x : EReal)) ↔
      ∀ r : ℝ, S.IsGammaConvexOn ι {x | r < f x} := by
  rw [isGammaQuasiconcaveOn_iff_forall_real]
  simp [EReal.coe_lt_coe_iff]

/-- A real-valued function $f : X \to \mathbb{R}$ is $\Gamma$-quasiconcave on $(X; \Gamma)$ iff
every real strict superlevel set $\{x \in X \mid r < f(x)\}$ ($r \in \mathbb{R}$) is
$\Gamma$-convex. -/
lemma isGammaQuasiconcave_coe_iff {S : AbstractConvexSpace X X} {f : X → ℝ} :
    S.IsGammaQuasiconcave (fun x ↦ (f x : EReal)) ↔
      ∀ r : ℝ, S.IsGammaConvex {x | r < f x} :=
  isGammaQuasiconcaveOn_coe_iff

/-- A real-valued function $f : X \to \mathbb{R}$ is $\Gamma$-quasiconvex along $\iota$ iff
every real strict sublevel set $\{x \in X \mid f(x) < r\}$ ($r \in \mathbb{R}$) is $\Gamma$-convex
along $\iota$. -/
lemma isGammaQuasiconvexOn_coe_iff {S : AbstractConvexSpace X D} {ι : D → X} {f : X → ℝ} :
    S.IsGammaQuasiconvexOn ι (fun x ↦ (f x : EReal)) ↔
      ∀ r : ℝ, S.IsGammaConvexOn ι {x | f x < r} := by
  rw [isGammaQuasiconvexOn_iff_forall_real]
  simp [EReal.coe_lt_coe_iff]

/-- A real-valued function $f : X \to \mathbb{R}$ is $\Gamma$-quasiconvex on $(X; \Gamma)$ iff
every real strict sublevel set $\{x \in X \mid f(x) < r\}$ ($r \in \mathbb{R}$) is
$\Gamma$-convex. -/
lemma isGammaQuasiconvex_coe_iff {S : AbstractConvexSpace X X} {f : X → ℝ} :
    S.IsGammaQuasiconvex (fun x ↦ (f x : EReal)) ↔
      ∀ r : ℝ, S.IsGammaConvex {x | f x < r} :=
  isGammaQuasiconvexOn_coe_iff

/-- On `ofConvex E`, a real-valued function is $\Gamma$-quasiconcave iff it is `QuasiconcaveOn` on
`Set.univ`. -/
theorem isGammaQuasiconcave_ofConvex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) :
    (ofConvex E).IsGammaQuasiconcave (fun x ↦ (f x : EReal)) ↔ QuasiconcaveOn ℝ Set.univ f := by
  rw [isGammaQuasiconcave_coe_iff]
  simp only [isGammaConvex_ofConvex_iff]
  constructor
  · intro h
    rw [quasiconcaveOn_iff_min_le]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hxy := lt_min_iff.mp hlt
    have hcomb := h (f (a • x + b • y)) hxy.1 hxy.2 ha hb hab
    exact lt_irrefl _ (Set.mem_ofPred_eq.mp hcomb)
  · intro h r
    simpa using h.convex_gt r

/-- On `ofConvex E`, a real-valued function is $\Gamma$-quasiconvex iff it is `QuasiconvexOn` on
`Set.univ`. -/
theorem isGammaQuasiconvex_ofConvex_iff {E : Type*} [AddCommGroup E] [Module ℝ E] (f : E → ℝ) :
    (ofConvex E).IsGammaQuasiconvex (fun x ↦ (f x : EReal)) ↔ QuasiconvexOn ℝ Set.univ f := by
  rw [isGammaQuasiconvex_coe_iff]
  simp only [isGammaConvex_ofConvex_iff]
  constructor
  · intro h
    rw [quasiconvexOn_iff_le_max]
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    have hxy := max_lt_iff.mp hlt
    have hcomb := h (f (a • x + b • y)) hxy.1 hxy.2 ha hb hab
    exact lt_irrefl _ (Set.mem_ofPred_eq.mp hcomb)
  · intro h r
    simpa using h.convex_lt r

end GammaQuasiconcavity

/-! ### KKM and Non-KKM Witnesses on $[0, 1]$ -/

section KKMConvexWitnesses

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ equipped with `ofConvexSubset` satisfies the
partial KKM principle. -/
theorem hasPartialKKM_Icc_zero_one :
    (ofConvexSubset (convex_Icc (0 : ℝ) 1)).HasPartialKKM :=
  hasPartialKKM_ofConvexSubset (convex_Icc (0 : ℝ) 1)

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ equipped with `ofConvexSubset` satisfies the
open KKM principle. -/
theorem hasOpenKKM_Icc_zero_one :
    (ofConvexSubset (convex_Icc (0 : ℝ) 1)).HasOpenKKM :=
  hasOpenKKM_ofConvexSubset (convex_Icc (0 : ℝ) 1)

/-- The unit interval $[0, 1] \subseteq \mathbb{R}$ equipped with `ofConvexSubset` is a KKM
space. -/
theorem isKKMSpace_Icc_zero_one :
    (ofConvexSubset (convex_Icc (0 : ℝ) 1)).IsKKMSpace :=
  isKKMSpace_ofConvexSubset (convex_Icc (0 : ℝ) 1)

/-- On $[0, 1]$, the closed-valued correspondence $y \mapsto [0, y]$ is a KKM correspondence on
`ofConvexSubset (convex_Icc 0 1)`. -/
theorem isKKMMap_Icc_zero_one_Iic :
    (ofConvexSubset (convex_Icc (0 : ℝ) 1)).IsKKMMap
      (fun y : Set.Icc (0 : ℝ) 1 ↦ {x : Set.Icc (0 : ℝ) 1 | x.1 ≤ y.1}) := by
  classical
  intro A hA x hx
  rw [gamma_ofConvexSubset] at hx
  let A_R : Finset ℝ := A.image Subtype.val
  have hA_R : A_R.Nonempty := hA.image Subtype.val
  let m : ℝ := A_R.max' hA_R
  have hm_mem : m ∈ A_R := Finset.max'_mem A_R hA_R
  rcases Finset.mem_image.mp hm_mem with ⟨y₀, hy₀A, hy₀m⟩
  have hsub : Subtype.val '' (A : Set (Set.Icc (0 : ℝ) 1)) ⊆ Set.Iic m := by
    rintro z ⟨y, hyA, rfl⟩
    exact Finset.le_max' A_R y.1 (Finset.mem_image_of_mem Subtype.val hyA)
  have hxm : x.1 ≤ m := convexHull_min hsub (convex_Iic m) hx
  refine Set.mem_biUnion hy₀A ?_
  simpa [hy₀m] using hxm

/-- On $[0, 1]$, the singleton correspondence $y \mapsto \{1 - y / 2\}$ is not a KKM
correspondence on `ofConvexSubset (convex_Icc 0 1)`. -/
theorem not_isKKMMap_Icc_zero_one_singleton :
    ¬ (ofConvexSubset (convex_Icc (0 : ℝ) 1)).IsKKMMap
      (fun y : Set.Icc (0 : ℝ) 1 ↦ {x : Set.Icc (0 : ℝ) 1 | x.1 = 1 - y.1 / 2}) := by
  intro hKKM
  let zeroPt : Set.Icc (0 : ℝ) 1 := ⟨0, le_rfl, zero_le_one⟩
  have hmem : zeroPt ∈ (ofConvexSubset (convex_Icc (0 : ℝ) 1)).gamma {zeroPt} := by
    rw [gamma_ofConvexSubset]
    exact subset_convexHull ℝ _ ⟨zeroPt, by simp, rfl⟩
  have hcov := hKKM {zeroPt} (Finset.singleton_nonempty zeroPt) hmem
  simp only [Finset.mem_singleton, Set.iUnion_iUnion_eq_left, Set.mem_ofPred_eq, zeroPt] at hcov
  norm_num at hcov

end KKMConvexWitnesses

end AbstractConvexSpace

end PaperLib.Topology
