module

public import PaperLib.GroupTheory.Subgroup.FuzzyGroup.ChainEquivalence
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic

import PaperLib.GroupTheory.Subgroup.Interval
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Fundamental Recursion for Top-Ended Subgroup Chains

For a finite group $G$, let `PaperLib.TopChain (PaperLib.Subgroup.allSubgroups G)` denote the
finite set of top-ended chains of subgroups of $G$ terminating at $\top = G$, and let
$h(G) := |\mathrm{TopChain}(\mathrm{Subgroup.allSubgroups}\,G)|$
(`PaperLib.Subgroup.topChainCard G`). By Volf's correspondence
(`PaperLib.FuzzySubgroup.quotientChainEquivTopChain`), $h(G)$ enumerates the Tărnăuceanu--Bentea
level-order equivalence classes of fuzzy subgroups of $G$.

This module establishes group-isomorphism invariance of `PaperLib.TopChain`, the fundamental
recursion $h(G) = 1 + \sum_{H < \top} h(H)$, the sublattice sum identity
$\sum_{H \le K} h(H) = 2 h(K) - 1$, and the trivial/prime-order base cases.

## Main declarations

* `PaperLib.TopChain.orderIsoCongr`, `PaperLib.TopChain.mem_orderIsoCongr_iff`,
  `PaperLib.TopChain.equivSum`: order-transfer for `PaperLib.TopChain` and recursive decomposition
  separating $\{\top\}$ from chains with a unique greatest proper subgroup $K < \top$.
* `PaperLib.MulEquiv.subgroupOrderIso`, `PaperLib.MulEquiv.subgroupOrderIso_apply`,
  `PaperLib.MulEquiv.subgroupOrderIso_symm_apply`, `PaperLib.MulEquiv.topChainEquiv`,
  `PaperLib.MulEquiv.topChainCard_congr`: group-isomorphism transfer for subgroup lattices,
  `PaperLib.TopChain`, and `PaperLib.Subgroup.topChainCard`.
* `PaperLib.Subgroup.topChainCard`, `PaperLib.Subgroup.topChainCard_def`,
  `PaperLib.Subgroup.topChainCard_pos`, `PaperLib.Subgroup.topChainCard_of_subsingleton`,
  `PaperLib.Subgroup.topChainCard_eq_one_add_sum`, `PaperLib.Subgroup.sum_topChainCard_le`,
  `PaperLib.Subgroup.topChainCard_of_prime_card`: cardinality $h(G)$, positivity,
  trivial/prime-order base cases, recursive decomposition, and sublattice sum identity.
-/

public section

namespace PaperLib

namespace TopChain

/-- Transport a top-ended chain along an order isomorphism sending `S` onto `T`. -/
@[expose] noncomputable def orderIsoCongr {α β : Type*} [PartialOrder α] [OrderTop α]
    [PartialOrder β] [OrderTop β] {S : Finset α} {T : Finset β} (e : α ≃o β)
    (hST : ∀ x ∈ S, e x ∈ T) (hTS : ∀ y ∈ T, e.symm y ∈ S) : TopChain S ≃ TopChain T where
  toFun C :=
    { carrier := by classical exact C.carrier.image e
      subset' := by
        classical
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨x, hxC, rfl⟩
        exact hST x (C.subset hxC)
      top_mem' := by
        classical
        exact Finset.mem_image.mpr ⟨⊤, C.top_mem, e.map_top⟩
      isChain' := by
        classical
        intro y₁ hy₁ y₂ hy₂ _
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₁) with ⟨x₁, hx₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy₂) with ⟨x₂, hx₂, rfl⟩
        rcases C.le_or_le hx₁ hx₂ with h12 | h21
        · exact Or.inl (e.monotone h12)
        · exact Or.inr (e.monotone h21) }
  invFun D :=
    { carrier := by classical exact D.carrier.image e.symm
      subset' := by
        classical
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨y, hyD, rfl⟩
        exact hTS y (D.subset hyD)
      top_mem' := by
        classical
        exact Finset.mem_image.mpr ⟨⊤, D.top_mem, e.symm.map_top⟩
      isChain' := by
        classical
        intro x₁ hx₁ x₂ hx₂ _
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₁) with ⟨y₁, hy₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hx₂) with ⟨y₂, hy₂, rfl⟩
        rcases D.le_or_le hy₁ hy₂ with h12 | h21
        · exact Or.inl (e.symm.monotone h12)
        · exact Or.inr (e.symm.monotone h21) }
  left_inv C := by
    classical
    ext x
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨y, ⟨a, ha, rfl⟩, rfl⟩
      simpa using ha
    · intro hx
      exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  right_inv D := by
    classical
    ext y
    simp only [Finset.mem_image]
    constructor
    · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
      simpa using hb
    · intro hy
      exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

/-- Membership characterization for `TopChain.orderIsoCongr`. -/
@[simp] lemma mem_orderIsoCongr_iff {α β : Type*} [PartialOrder α] [OrderTop α]
    [PartialOrder β] [OrderTop β] {S : Finset α} {T : Finset β} (e : α ≃o β)
    (hST : ∀ x ∈ S, e x ∈ T) (hTS : ∀ y ∈ T, e.symm y ∈ S) (C : TopChain S) (y : β) :
    y ∈ (orderIsoCongr e hST hTS C).carrier ↔ e.symm y ∈ C.carrier := by
  classical
  change y ∈ C.carrier.image e ↔ _
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro hy
    exact ⟨e.symm y, hy, e.apply_symm_apply y⟩

end TopChain

namespace MulEquiv

/-- Order isomorphism between subgroup lattices induced by a group isomorphism $G \simeq* H$. -/
@[expose] def subgroupOrderIso {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    Subgroup G ≃o Subgroup H where
  toFun K := K.map e.toMonoidHom
  invFun L := L.comap e.toMonoidHom
  left_inv K := Subgroup.comap_map_eq_self_of_injective e.injective K
  right_inv L := Subgroup.map_comap_eq_self_of_surjective e.surjective L
  map_rel_iff' {K₁ K₂} := by
    constructor
    · intro h x hx
      have hx' : e x ∈ K₂.map e.toMonoidHom := h (Subgroup.mem_map_of_mem e.toMonoidHom hx)
      rcases Subgroup.mem_map.mp hx' with ⟨y, hy, hyx⟩
      exact e.injective hyx ▸ hy
    · intro h
      exact Subgroup.map_mono h

/-- Forward evaluation of `MulEquiv.subgroupOrderIso`. -/
@[simp] lemma subgroupOrderIso_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (K : Subgroup G) : subgroupOrderIso e K = K.map e.toMonoidHom := rfl

/-- Inverse evaluation of `MulEquiv.subgroupOrderIso`. -/
@[simp] lemma subgroupOrderIso_symm_apply {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (L : Subgroup H) : (subgroupOrderIso e).symm L = L.comap e.toMonoidHom := rfl

/-- A group isomorphism $G \simeq* H$ induces a bijection between top-ended subgroup chains. -/
@[expose] noncomputable def topChainEquiv {G H : Type*} [Group G] [Group H] [Finite G]
    [Finite H] (e : G ≃* H) :
    TopChain (Subgroup.allSubgroups G) ≃ TopChain (Subgroup.allSubgroups H) :=
  TopChain.orderIsoCongr (subgroupOrderIso e) (fun _ _ ↦ Subgroup.mem_allSubgroups _)
    (fun _ _ ↦ Subgroup.mem_allSubgroups _)

end MulEquiv

namespace Subgroup

/-- The number $h(G)$ of top-ended chains of subgroups of a finite group $G$. -/
@[expose] noncomputable def topChainCard (G : Type*) [Group G] [Finite G] : ℕ :=
  Nat.card (TopChain (allSubgroups G))

/-- Definitional unfolding of `Subgroup.topChainCard`. -/
theorem topChainCard_def (G : Type*) [Group G] [Finite G] :
    topChainCard G = Nat.card (TopChain (allSubgroups G)) := rfl

end Subgroup

namespace MulEquiv

/-- Isomorphic finite groups have equal numbers of top-ended subgroup chains. -/
theorem topChainCard_congr {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : Subgroup.topChainCard G = Subgroup.topChainCard H :=
  Nat.card_congr (topChainEquiv e)

end MulEquiv

namespace TopChain

/-- A finite group has finitely many subgroups. -/
scoped instance instFiniteSubgroup {G : Type*} [Group G] [Finite G] : Finite (Subgroup G) :=
  Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective

section Decomposition

private noncomputable def maxProperSubgroup {G : Type*} [Group G] [Finite G]
    (C : TopChain (Subgroup.allSubgroups G))
    (hC : C ≠ singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G))) :
    {K : Subgroup G // K < ⊤} :=
  have h := Classical.choose_spec (C.exists_max_lt_top (Subgroup.mem_allSubgroups ⊤) hC)
  ⟨Classical.choose (C.exists_max_lt_top (Subgroup.mem_allSubgroups ⊤) hC), h.2.1⟩

private lemma maxProperSubgroup_mem {G : Type*} [Group G] [Finite G]
    (C : TopChain (Subgroup.allSubgroups G))
    (hC : C ≠ singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G))) :
    (maxProperSubgroup C hC).1 ∈ C.carrier := by
  classical
  exact (Classical.choose_spec (C.exists_max_lt_top (Subgroup.mem_allSubgroups ⊤) hC)).1

private lemma maxProperSubgroup_max {G : Type*} [Group G] [Finite G]
    (C : TopChain (Subgroup.allSubgroups G))
    (hC : C ≠ singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)))
    {H : Subgroup G} (hHC : H ∈ C.carrier) (hH : H < ⊤) :
    H ≤ (maxProperSubgroup C hC).1 := by
  classical
  exact (Classical.choose_spec (C.exists_max_lt_top (Subgroup.mem_allSubgroups ⊤) hC)).2.2 H
    hHC hH

private lemma maxProperSubgroup_unique {G : Type*} [Group G] [Finite G]
    (C : TopChain (Subgroup.allSubgroups G))
    (hC : C ≠ singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)))
    (K : {K : Subgroup G // K < ⊤}) (hKC : K.1 ∈ C.carrier)
    (hKmax : ∀ H ∈ C.carrier, H < ⊤ → H ≤ K.1) :
    maxProperSubgroup C hC = K := by
  apply Subtype.ext
  exact le_antisymm
    (hKmax _ (maxProperSubgroup_mem C hC) (maxProperSubgroup C hC).2)
    (maxProperSubgroup_max C hC hKC K.2)

private noncomputable def restrictToSubgroup {G : Type*} [Group G] [Finite G]
    [DecidableEq (Subgroup G)]
    (C : TopChain (Subgroup.allSubgroups G))
    (hC : C ≠ singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G))) :
    TopChain (Subgroup.allSubgroups (maxProperSubgroup C hC).1) where
  carrier := by
    classical
    exact (Subgroup.allSubgroups (maxProperSubgroup C hC).1).filter fun L ↦
      (Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1 L : Subgroup G) ∈
        C.carrier.erase ⊤
  subset' _ hL := by
    classical
    exact Finset.filter_subset _ _ hL
  top_mem' := by
    classical
    refine Finset.mem_filter.mpr ⟨Subgroup.mem_allSubgroups ⊤, Finset.mem_erase.mpr ?_⟩
    have htop : (Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1 ⊤ : Subgroup G) =
        (maxProperSubgroup C hC).1 := by
      change Subgroup.map (maxProperSubgroup C hC).1.subtype ⊤ = (maxProperSubgroup C hC).1
      rw [Subgroup.map_top, Subgroup.range_subtype]
    rw [htop]
    exact ⟨ne_of_lt (maxProperSubgroup C hC).2, maxProperSubgroup_mem C hC⟩
  isChain' := by
    classical
    let K := (maxProperSubgroup C hC).1
    intro L₁ hL₁ L₂ hL₂ _
    have h1 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL₁)).2).2
    have h2 := (Finset.mem_erase.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hL₂)).2).2
    rcases C.le_or_le h1 h2 with hle | hle
    · exact Or.inl ((Subgroup.MapSubtype.orderIso K).le_iff_le.mp hle)
    · exact Or.inr ((Subgroup.MapSubtype.orderIso K).le_iff_le.mp hle)

private lemma mem_restrictToSubgroup_iff {G : Type*} [Group G] [Finite G]
    [DecidableEq (Subgroup G)] (C : TopChain (Subgroup.allSubgroups G))
    (hC : C ≠ singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)))
    (L : Subgroup (maxProperSubgroup C hC).1) :
    L ∈ (restrictToSubgroup C hC).carrier ↔
      (Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1 L : Subgroup G) ∈ C.carrier ∧
        (Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1 L : Subgroup G) ≠ ⊤ := by
  classical
  change L ∈ (Subgroup.allSubgroups _).filter _ ↔ _
  simp only [Finset.mem_filter, Subgroup.mem_allSubgroups, true_and, Finset.mem_erase, ne_eq,
    and_comm]

private noncomputable def adjoinTop {G : Type*} [Group G] [Finite G] [DecidableEq (Subgroup G)]
    (K : {K : Subgroup G // K < ⊤}) (C' : TopChain (Subgroup.allSubgroups K.1)) :
    TopChain (Subgroup.allSubgroups G) where
  carrier :=
    insert (⊤ : Subgroup G)
      (C'.carrier.image fun L : Subgroup K.1 ↦
        (Subgroup.MapSubtype.orderIso K.1 L : Subgroup G))
  subset' _ _ := Subgroup.mem_allSubgroups _
  top_mem' := Finset.mem_insert_self _ _
  isChain' := by
    intro H₁ hH₁ H₂ hH₂ _
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe,
      Finset.mem_image] at hH₁ hH₂
    rcases hH₁ with rfl | ⟨L₁, hL₁, rfl⟩ <;> rcases hH₂ with rfl | ⟨L₂, hL₂, rfl⟩
    · exact Or.inl le_rfl
    · exact Or.inr le_top
    · exact Or.inl le_top
    · rcases C'.le_or_le hL₁ hL₂ with h12 | h21
      · exact Or.inl ((Subgroup.MapSubtype.orderIso K.1).monotone h12)
      · exact Or.inr ((Subgroup.MapSubtype.orderIso K.1).monotone h21)

private lemma mem_adjoinTop_iff {G : Type*} [Group G] [Finite G] [DecidableEq (Subgroup G)]
    (K : {K : Subgroup G // K < ⊤}) (C' : TopChain (Subgroup.allSubgroups K.1)) (H : Subgroup G) :
    H ∈ (adjoinTop K C').carrier ↔
      H = ⊤ ∨ ∃ L ∈ C'.carrier, (Subgroup.MapSubtype.orderIso K.1 L : Subgroup G) = H := by
  change H ∈ insert ⊤ (C'.carrier.image _) ↔ _
  simp only [Finset.mem_insert, Finset.mem_image]

private lemma sigma_topChain_ext {G : Type*} [Group G] [Finite G]
    {K₁ K₂ : {K : Subgroup G // K < ⊤}}
    {C₁ : TopChain (Subgroup.allSubgroups K₁.1)}
    {C₂ : TopChain (Subgroup.allSubgroups K₂.1)}
    (hK : K₁ = K₂)
    (hcar : ∀ H : Subgroup G,
      (∃ L₁ ∈ C₁.carrier, (Subgroup.MapSubtype.orderIso K₁.1 L₁ : Subgroup G) = H) ↔
      (∃ L₂ ∈ C₂.carrier, (Subgroup.MapSubtype.orderIso K₂.1 L₂ : Subgroup G) = H)) :
    (⟨K₁, C₁⟩ : Σ K : {K : Subgroup G // K < ⊤}, TopChain (Subgroup.allSubgroups K.1)) =
      ⟨K₂, C₂⟩ := by
  subst hK
  congr 1
  ext L
  have h := hcar (Subgroup.MapSubtype.orderIso K₁.1 L : Subgroup G)
  constructor
  · intro hL
    rcases h.mp ⟨L, hL, rfl⟩ with ⟨L₂, hL₂, heq⟩
    have hinj := (Subgroup.MapSubtype.orderIso K₁.1).injective (Subtype.ext heq)
    exact hinj ▸ hL₂
  · intro hL
    rcases h.mpr ⟨L, hL, rfl⟩ with ⟨L₁, hL₁, heq⟩
    have hinj := (Subgroup.MapSubtype.orderIso K₁.1).injective (Subtype.ext heq)
    exact hinj ▸ hL₁

private noncomputable def equivSumDec {G : Type*} [Group G] [Finite G] [DecidableEq (Subgroup G)] :
    TopChain (Subgroup.allSubgroups G) ≃
      Unit ⊕ Σ K : {K : Subgroup G // K < ⊤}, TopChain (Subgroup.allSubgroups K.1) where
  toFun C :=
    @dite _ (C = singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)))
      (Classical.propDecidable _)
      (fun _ ↦ Sum.inl ())
      (fun hC ↦ Sum.inr ⟨maxProperSubgroup C hC, restrictToSubgroup C hC⟩)
  invFun
    | Sum.inl () => singletonTop (Subgroup.mem_allSubgroups ⊤)
    | Sum.inr ⟨K, C'⟩ => adjoinTop K C'
  left_inv C := by
    classical
    dsimp only
    by_cases hC : C = singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G))
    · rw [dite_eq_left hC]
      exact hC.symm
    · rw [dite_eq_right hC]
      ext H
      rw [mem_adjoinTop_iff]
      constructor
      · rintro (rfl | ⟨L, hL, rfl⟩)
        · exact C.top_mem
        · exact ((mem_restrictToSubgroup_iff C hC L).mp hL).1
      · intro hHC
        by_cases hH : H = ⊤
        · exact Or.inl hH
        · right
          have hHK : H ≤ (maxProperSubgroup C hC).1 :=
            maxProperSubgroup_max C hC hHC (lt_top_iff_ne_top.mpr hH)
          refine ⟨(Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1).symm ⟨H, hHK⟩, ?_, ?_⟩
          · rw [mem_restrictToSubgroup_iff]
            have heq : ((Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1)
                ((Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1).symm ⟨H, hHK⟩) :
                Subgroup G) = H :=
              congrArg Subtype.val
                ((Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1).apply_symm_apply
                  ⟨H, hHK⟩)
            rw [heq]
            exact ⟨hHC, hH⟩
          · exact congrArg Subtype.val
              ((Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1).apply_symm_apply ⟨H, hHK⟩)
  right_inv
    | Sum.inl () => by
      classical
      dsimp only
      rw [dite_eq_left rfl]
    | Sum.inr ⟨K, C'⟩ => by
      classical
      dsimp only
      set C := adjoinTop K C'
      have hKC : K.1 ∈ C.carrier := by
        rw [mem_adjoinTop_iff]
        right
        refine ⟨⊤, C'.top_mem, ?_⟩
        change Subgroup.map K.1.subtype ⊤ = K.1
        rw [Subgroup.map_top, Subgroup.range_subtype]
      have hC : C ≠ singletonTop (Subgroup.mem_allSubgroups (⊤ : Subgroup G)) := by
        intro heq
        have hmem := heq ▸ hKC
        rw [carrier_singletonTop, Finset.mem_singleton] at hmem
        exact (ne_of_lt K.2) hmem
      rw [dite_eq_right hC]
      congr 1
      have hKmax : ∀ H ∈ C.carrier, H < ⊤ → H ≤ K.1 := by
        intro H hHC hHlt
        rw [mem_adjoinTop_iff] at hHC
        rcases hHC with rfl | ⟨L, _, rfl⟩
        · exact absurd hHlt (lt_irrefl _)
        · exact (Subgroup.MapSubtype.orderIso K.1 L).2
      have hKeq : maxProperSubgroup C hC = K :=
        maxProperSubgroup_unique C hC K hKC hKmax
      refine sigma_topChain_ext hKeq fun H ↦ ?_
      constructor
      · rintro ⟨L₁, hL₁, rfl⟩
        rw [mem_restrictToSubgroup_iff] at hL₁
        rcases hL₁ with ⟨hHC, hHne⟩
        rw [mem_adjoinTop_iff] at hHC
        rcases hHC with heq_top | ⟨L₂, hL₂, heq⟩
        · exact absurd heq_top hHne
        · exact ⟨L₂, hL₂, heq⟩
      · rintro ⟨L₂, hL₂, rfl⟩
        have hHK : (Subgroup.MapSubtype.orderIso K.1 L₂ : Subgroup G) ≤
            (maxProperSubgroup C hC).1 := by
          rw [hKeq]
          exact (Subgroup.MapSubtype.orderIso K.1 L₂).2
        have hHne : (Subgroup.MapSubtype.orderIso K.1 L₂ : Subgroup G) ≠ ⊤ :=
          ne_of_lt (lt_of_le_of_lt (Subgroup.MapSubtype.orderIso K.1 L₂).2 K.2)
        have hHC : (Subgroup.MapSubtype.orderIso K.1 L₂ : Subgroup G) ∈ C.carrier := by
          rw [mem_adjoinTop_iff]
          exact Or.inr ⟨L₂, hL₂, rfl⟩
        let L₁ : Subgroup (maxProperSubgroup C hC).1 :=
          (Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1).symm
            ⟨(Subgroup.MapSubtype.orderIso K.1 L₂ : Subgroup G), hHK⟩
        have heq1 : (Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1 L₁ : Subgroup G) =
            (Subgroup.MapSubtype.orderIso K.1 L₂ : Subgroup G) :=
          congrArg Subtype.val
            ((Subgroup.MapSubtype.orderIso (maxProperSubgroup C hC).1).apply_symm_apply
              ⟨(Subgroup.MapSubtype.orderIso K.1 L₂ : Subgroup G), hHK⟩)
        refine ⟨L₁, ?_, heq1⟩
        rw [mem_restrictToSubgroup_iff, heq1]
        exact ⟨hHC, hHne⟩

/-- Decomposition of top-ended subgroup chains of a finite group $G$: every chain is either
the trivial chain $\{\top\}$ or obtained by adjoining $\top$ to a top-ended chain of a unique
greatest proper subgroup $K < \top$. -/
noncomputable def equivSum (G : Type*) [Group G] [Finite G] :
    TopChain (Subgroup.allSubgroups G) ≃
      Unit ⊕ Σ K : {K : Subgroup G // K < ⊤}, TopChain (Subgroup.allSubgroups K.1) :=
  @equivSumDec G _ _ (Classical.decEq (Subgroup G))

end Decomposition

end TopChain

namespace Subgroup

section FiniteRecursion

open scoped TopChain

variable {G : Type*} [Group G]

/-- Every finite group has at least one top-ended subgroup chain (namely $\{\top\}$). -/
theorem topChainCard_pos [Finite G] : 1 ≤ topChainCard G := by
  classical
  have hne : Nonempty (TopChain (allSubgroups G)) :=
    ⟨TopChain.singletonTop (mem_allSubgroups ⊤)⟩
  have hfin : Finite (TopChain (allSubgroups G)) := inferInstance
  exact @Nat.card_pos (TopChain (allSubgroups G)) hne hfin

/-- A trivial (subsingleton) finite group has a unique top-ended subgroup chain, so $h(G) = 1$. -/
theorem topChainCard_of_subsingleton [Finite G] [Subsingleton G] : topChainCard G = 1 := by
  have hne : Nonempty (TopChain (allSubgroups G)) :=
    ⟨TopChain.singletonTop (mem_allSubgroups ⊤)⟩
  have hsub : Subsingleton (TopChain (allSubgroups G)) := by
    refine ⟨fun C₁ C₂ ↦ ?_⟩
    ext H
    have htop : H = ⊤ := Subsingleton.elim H ⊤
    subst htop
    exact iff_of_true C₁.top_mem C₂.top_mem
  exact @Nat.card_unique _ hne hsub

/-- Fundamental recursive decomposition for a finite group $G$:
$h(G) = 1 + \sum_{H < \top} h(H)$. -/
theorem topChainCard_eq_one_add_sum [Finite G] :
    topChainCard G =
      1 + ∑ H ∈ (Set.toFinite (Set.univ : Set {H : Subgroup G // H < ⊤})).toFinset,
        topChainCard (H : Subgroup G) := by
  classical
  let S := (Set.toFinite (Set.univ : Set {H : Subgroup G // H < ⊤})).toFinset
  have hS : ∀ x : {H : Subgroup G // H < ⊤}, x ∈ S := fun x ↦
    (Set.Finite.mem_toFinset _).mpr (Set.mem_univ x)
  rw [topChainCard_def, Nat.card_congr (TopChain.equivSum G), Nat.card_sum,
    Nat.card_unique (α := Unit)]
  congr 1
  have hfin : Fintype {H : Subgroup G // H < ⊤} := ⟨S, hS⟩
  rw [Nat.card_sigma]
  refine Finset.sum_subset (fun _ _ ↦ hS _) (fun x _ hx ↦ absurd (Finset.mem_univ x) hx)

/-- Summing $h(H)$ over all subgroups $H \le K$ inside a finite group $G$ yields $2 h(K) - 1$. -/
theorem sum_topChainCard_le [Finite G] (K : Subgroup G) [DecidablePred (· ≤ K)] :
    ∑ H ∈ (Set.toFinite (Set.univ : Set (Subgroup G))).toFinset.filter (· ≤ K),
      topChainCard H = 2 * topChainCard K - 1 := by
  classical
  let UG := (Set.toFinite (Set.univ : Set (Subgroup G))).toFinset
  let UK := (Set.toFinite (Set.univ : Set (Subgroup K))).toFinset
  have hcongr : ∑ H ∈ UG.filter (· ≤ K), topChainCard H =
      ∑ L ∈ UK, topChainCard L := by
    refine Finset.sum_nbij'
      (fun H ↦ if hHK : H ≤ K then (Subgroup.MapSubtype.orderIso K).symm ⟨H, hHK⟩ else ⊥)
      (fun L : Subgroup K ↦ (Subgroup.MapSubtype.orderIso K L : Subgroup G))
      (fun _ _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _))
      (fun L _ ↦ Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), (Subgroup.MapSubtype.orderIso K L).2⟩)
      (fun H hH ↦ by
        have hHK : H ≤ K := (Finset.mem_filter.mp hH).2
        simp only [hHK, ↓reduceDIte]
        exact congrArg Subtype.val
          ((Subgroup.MapSubtype.orderIso K).apply_symm_apply ⟨H, hHK⟩))
      (fun L _ ↦ by
        have hle : (Subgroup.MapSubtype.orderIso K L : Subgroup G) ≤ K :=
          (Subgroup.MapSubtype.orderIso K L).2
        simp only [hle, ↓reduceDIte]
        exact (Subgroup.MapSubtype.orderIso K).symm_apply_apply L)
      (fun H hH ↦ by
        have hHK : H ≤ K := (Finset.mem_filter.mp hH).2
        have hdite : ∀ (p : Prop) [Decidable p] (a : p → Subgroup K) (b : ¬p → Subgroup K)
            (hp : p), dite p a b = a hp := fun _ _ _ _ _ ↦ by split_ifs; rfl
        rw [hdite (hp := hHK)]
        let L : Subgroup K := (Subgroup.MapSubtype.orderIso K).symm ⟨H, hHK⟩
        have hmap : L.map K.subtype = H := by
          change (Subgroup.MapSubtype.orderIso K L : Subgroup G) = H
          exact congrArg Subtype.val
            ((Subgroup.MapSubtype.orderIso K).apply_symm_apply ⟨H, hHK⟩)
        exact (MulEquiv.topChainCard_congr
          ((Subgroup.equivMapOfInjective L K.subtype K.subtype_injective).trans
            (_root_.MulEquiv.subgroupCongr hmap))).symm)
  have hsplit : ∑ L ∈ UK, topChainCard L =
      topChainCard K +
        ∑ H ∈ (Set.toFinite (Set.univ : Set {L : Subgroup K // L < ⊤})).toFinset,
          topChainCard (H : Subgroup K) := by
    have hUK_eq : UK = insert ⊤ (UK.filter (· < (⊤ : Subgroup K))) := by
      ext L
      simp only [UK, Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_insert, Finset.mem_filter,
        true_and, true_iff]
      exact eq_top_or_lt_top L
    conv_lhs => rw [hUK_eq]
    rw [Finset.sum_insert (by simp)]
    have htop : topChainCard (⊤ : Subgroup K) = topChainCard K :=
      MulEquiv.topChainCard_congr (Subgroup.topEquiv (G := K))
    rw [htop]
    congr 1
    refine Finset.sum_bij
      (fun L hL ↦ (⟨L, (Finset.mem_filter.mp hL).2⟩ : {L : Subgroup K // L < ⊤}))
      (fun _ _ ↦ (Set.Finite.mem_toFinset _).mpr (Set.mem_univ _))
      (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun L _ ↦ ⟨L.1, Finset.mem_filter.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr (Set.mem_univ _), L.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hcongr, hsplit, topChainCard_eq_one_add_sum (G := K)]
  have hpos := topChainCard_pos (G := K)
  omega

/-- Any group of prime order $p$ has exactly two top-ended subgroup chains: $\{\top\}$ and
$\{\bot, \top\}$, so $h(G) = 2$. -/
theorem topChainCard_of_prime_card [Finite G] (hp : (Nat.card G).Prime) :
    topChainCard G = 2 := by
  let _ : Fintype G := Fintype.ofFinite G
  classical
  have hbot_lt : (⊥ : Subgroup G) < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    have hsubG : Subsingleton G := by
      refine ⟨fun x y ↦ ?_⟩
      have hx : x ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top x
      have hy : y ∈ (⊥ : Subgroup G) := h ▸ Subgroup.mem_top y
      rw [Subgroup.mem_bot] at hx hy
      rw [hx, hy]
    have h1 : Nat.card G = 1 := Nat.card_eq_one_iff_unique.mpr ⟨hsubG, ⟨1⟩⟩
    have hgt1 : 1 < Nat.card G := hp.one_lt
    omega
  have hunique : ∀ H : Subgroup G, H < ⊤ → H = ⊥ := by
    intro H hH
    rw [eq_bot_iff]
    intro x hx
    by_contra hx1
    have hdvd : orderOf x ∣ Nat.card G := by
      rw [Nat.card_eq_fintype_card]
      exact orderOf_dvd_card
    have hord : orderOf x = Nat.card G :=
      (hp.eq_one_or_self_of_dvd (orderOf x) hdvd).resolve_left
        (fun h1 ↦ hx1 (orderOf_eq_one_iff.mp h1))
    have hztop : Subgroup.zpowers x = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord])
    exact hH.ne (top_le_iff.mp (hztop ▸ Subgroup.zpowers_le.mpr hx))
  rw [topChainCard_eq_one_add_sum]
  have hset_eq : (Set.toFinite (Set.univ : Set {H : Subgroup G // H < ⊤})).toFinset =
      {⟨⊥, hbot_lt⟩} := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (hunique x.1 x.2)
  rw [hset_eq, Finset.sum_singleton, topChainCard_of_subsingleton]

end FiniteRecursion

end Subgroup

end PaperLib
