/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Order.UpperLower.Antichain

import Mathlib.Tactic.FinCases

/-!
# Inclusion-Maximal Antichains and Behrendt's Maximal-Antichain Lattice

This module develops `PaperLib.Order.MaxAntichain P` (inclusion-maximal antichains of an ordered
type `P`), downward domination, transport along order isomorphisms, boundedness from
`OrderBot`/`OrderTop`, Behrendt's (1988) lattice theorem for finite posets, meet/join subset
criteria, and a non-distributivity witness on `Set (Fin 3)`. (Mathlib orders `UpperSet P` by
reverse inclusion, so `A ≤ B ↔ upperClosure A ≤ upperClosure B` and
`upperClosure (A ⊔ B) = upperClosure A ⊔ upperClosure B`.)

## Main definitions

- `PaperLib.Order.MaxAntichain`: bundled inclusion-maximal antichains of a type `P` equipped
  with `≤`, with `SetLike` coercion and `OrderBot`/`OrderTop`/`BoundedOrder` instances.
- `PaperLib.Order.MaxAntichain.ofIsMaxAntichain`: constructor from `IsMaxAntichain (· ≤ ·) s`.
- `PaperLib.Order.MaxAntichain.toAntichain`: forgetful embedding into `_root_.Order.Antichain P`.
- `PaperLib.Order.MaxAntichain.map`, `PaperLib.Order.MaxAntichain.mapOrderIso`: equivalence and
  order-isomorphism transport along `P ≃o Q`.
- `PaperLib.Order.MaxAntichain.instLattice`: Behrendt's lattice structure on
  `PaperLib.Order.MaxAntichain P` for finite posets `P`.
- `PaperLib.Order.setFinThreePair0`, `PaperLib.Order.setFinThreePair1`,
  `PaperLib.Order.setFinThreePair2`: two-element maximal antichains in `Set (Fin 3)`.

## Main results

- `PaperLib.OrderIso.isMaxAntichain_image`, `PaperLib.OrderIso.isMaxAntichain_preimage`:
  preservation and reflection of inclusion-maximal antichains along order isomorphisms.
- `PaperLib.Order.MaxAntichain.toAntichain_injective`,
  `PaperLib.Order.MaxAntichain.nonempty_carrier`,
  `PaperLib.Order.MaxAntichain.le_iff_forall_exists_le`,
  `PaperLib.Order.MaxAntichain.le_iff_lowerClosure_le`,
  `PaperLib.Order.MaxAntichain.le_iff_upperClosure_le`,
  `PaperLib.Order.MaxAntichain.le_iff_upperClosure_subset`: symmetry of downward/upward domination
  and lower/upper closure characterizations.
- `PaperLib.Order.MaxAntichain.lowerClosure_maximal_inter_lowerClosure`,
  `PaperLib.Order.MaxAntichain.isMaxAntichain_maximal_inter_lowerClosure`,
  `PaperLib.Order.MaxAntichain.upperClosure_minimal_inter_upperClosure`,
  `PaperLib.Order.MaxAntichain.isMaxAntichain_minimal_inter_upperClosure`,
  `PaperLib.Order.MaxAntichain.lowerClosure_inf`,
  `PaperLib.Order.MaxAntichain.upperClosure_sup`,
  `PaperLib.Order.MaxAntichain.coe_upperClosure_sup`,
  `PaperLib.Order.MaxAntichain.subset_inf_of_subset_lowerClosure`,
  `PaperLib.Order.MaxAntichain.subset_sup_of_subset_upperClosure`: Behrendt's lattice meet/join
  constructions and meet/join subset criteria on finite posets.
- `PaperLib.Order.not_distrib_maxAntichain_set_fin_three`: non-distributivity of
  `PaperLib.Order.MaxAntichain (Set (Fin 3))`.

## References

- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, 2002, `doi:10.1017/cbo9780511809088`, ISBN 0-521-78451-4.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, ISBN 978-3-0348-0018-1.
- P. A. Grillet, *Maximal chains and antichains*, Fundamenta Mathematicae **65** (1969), 157–167,
  `doi:10.4064/fm-65-2-157-167`.
- R. S. Freese, *An application of Dilworth's lattice of maximal antichains*, Discrete Mathematics
  **7** (1974), 107–109, `doi:10.1016/s0012-365x(74)80022-1`.
- G. Behrendt (1988), lattice structure on inclusion-maximal antichains of finite posets.
- K. Reuter, *The jump number and the lattice of maximal antichains*, Discrete Mathematics **88**
  (1991), 289–307, `doi:10.1016/0012-365x(91)90016-u`.
- D. Duffus, B. Sands, N. Sauer, and R. E. Woodrow, *Two-colouring all two-element maximal
  antichains*, Journal of Combinatorial Theory, Series A **57** (1991), 109–116,
  `doi:10.1016/0097-3165(91)90009-6`.

## Tags

maximal antichain, Behrendt lattice, downward domination, finite poset, non-distributive lattice
-/

public section

open Set

namespace PaperLib

namespace OrderIso

/-- An order isomorphism preserves and reflects inclusion-maximal antichains under image. -/
theorem isMaxAntichain_image {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) {s : Set P} :
    IsMaxAntichain (· ≤ ·) (e '' s) ↔ IsMaxAntichain (· ≤ ·) s :=
  ⟨fun h ↦ by simpa only [e.symm_image_image] using h.image e.symm, fun h ↦ h.image e⟩

/-- An order isomorphism preserves and reflects inclusion-maximal antichains under preimage. -/
theorem isMaxAntichain_preimage {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q) {u : Set Q} :
    IsMaxAntichain (· ≤ ·) (e ⁻¹' u) ↔ IsMaxAntichain (· ≤ ·) u := by
  rw [← isMaxAntichain_image e, e.image_preimage]

end OrderIso

namespace Order

open _root_.Order (Antichain)

/-- Bundled inclusion-maximal antichain of a type `P` equipped with `≤`. -/
structure MaxAntichain (P : Type*) [LE P] where
  /-- The underlying subset of elements belonging to the maximal antichain. -/
  carrier : Set P
  /-- Maximality as an antichain with respect to `(· ≤ ·)`. -/
  isMaxAntichain' : IsMaxAntichain (· ≤ ·) carrier

namespace MaxAntichain

section LE
variable {P Q R : Type*} [LE P] [LE Q] [LE R]

/-- Coercion from `PaperLib.Order.MaxAntichain P` to `Set P`. -/
instance instSetLike : SetLike (MaxAntichain P) P where
  coe := MaxAntichain.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Extensionality for `PaperLib.Order.MaxAntichain P` via membership. -/
@[ext] theorem ext {A B : MaxAntichain P} (h : ∀ a, a ∈ A ↔ a ∈ B) : A = B := SetLike.ext h

/-- The carrier field equals the set coercion. -/
@[simp] lemma carrier_eq_coe (A : MaxAntichain P) : A.carrier = (A : Set P) := rfl

/-- Coercion of `⟨s, hs⟩` recovers `s`. -/
@[simp, norm_cast] lemma coe_mk (s : Set P) (hs : IsMaxAntichain (· ≤ ·) s) :
    ((⟨s, hs⟩ : MaxAntichain P) : Set P) = s := rfl

/-- Membership in `⟨s, hs⟩` agrees with membership in `s`. -/
@[simp, grind =] lemma mem_mk {s : Set P} (hs : IsMaxAntichain (· ≤ ·) s) {a : P} :
    a ∈ (⟨s, hs⟩ : MaxAntichain P) ↔ a ∈ s := Iff.rfl

/-- Constructor for `PaperLib.Order.MaxAntichain P` from `IsMaxAntichain (· ≤ ·) s`. -/
@[expose] def ofIsMaxAntichain {s : Set P} (hs : IsMaxAntichain (· ≤ ·) s) : MaxAntichain P :=
  ⟨s, hs⟩

/-- Underlying set of `PaperLib.Order.MaxAntichain.ofIsMaxAntichain hs`. -/
@[simp, norm_cast] lemma coe_ofIsMaxAntichain {s : Set P} (hs : IsMaxAntichain (· ≤ ·) s) :
    (ofIsMaxAntichain hs : Set P) = s := rfl

/-- Membership criterion for `PaperLib.Order.MaxAntichain.ofIsMaxAntichain hs`. -/
@[simp, grind =] lemma mem_ofIsMaxAntichain {s : Set P} (hs : IsMaxAntichain (· ≤ ·) s) {a : P} :
    a ∈ ofIsMaxAntichain hs ↔ a ∈ s := Iff.rfl

/-- Every `A : PaperLib.Order.MaxAntichain P` is an antichain. -/
protected theorem isAntichain (A : MaxAntichain P) : IsAntichain (· ≤ ·) (A : Set P) :=
  A.isMaxAntichain'.isAntichain

/-- Every `A : PaperLib.Order.MaxAntichain P` satisfies `IsMaxAntichain (· ≤ ·) (A : Set P)`. -/
protected theorem isMaxAntichain (A : MaxAntichain P) : IsMaxAntichain (· ≤ ·) (A : Set P) :=
  A.isMaxAntichain'

/-- Comparable elements of a maximal antichain are equal. -/
protected theorem eq {A : MaxAntichain P} {a b : P} (ha : a ∈ A) (hb : b ∈ A) (h : a ≤ b) :
    a = b := A.isAntichain.eq ha hb h

/-- Forgetful projection sending `PaperLib.Order.MaxAntichain P` to `Order.Antichain P`. -/
@[expose] def toAntichain (A : MaxAntichain P) : Antichain P := ⟨A.carrier, A.isAntichain⟩

/-- Underlying set of `A.toAntichain`. -/
@[simp, grind =] lemma coe_toAntichain (A : MaxAntichain P) :
    (A.toAntichain : Set P) = (A : Set P) := rfl

/-- Membership criterion for `A.toAntichain`. -/
@[simp, grind =] lemma mem_toAntichain {A : MaxAntichain P} {a : P} :
    a ∈ A.toAntichain ↔ a ∈ A := Iff.rfl

/-- `PaperLib.Order.MaxAntichain.toAntichain` is injective. -/
theorem toAntichain_injective :
    Function.Injective (toAntichain : MaxAntichain P → Antichain P) := fun _ _ h ↦
  SetLike.coe_injective (by simpa [coe_toAntichain] using congrArg SetLike.coe h)

/-- On a finite type `P`, `PaperLib.Order.MaxAntichain P` is finite. -/
instance instFinite [Finite P] : Finite (MaxAntichain P) :=
  Finite.of_injective SetLike.coe SetLike.coe_injective

/-- Every type `P` equipped with `≤` admits at least one maximal antichain. -/
instance instNonempty : Nonempty (MaxAntichain P) :=
  ⟨ofIsMaxAntichain
    (IsAntichain.empty (r := fun x y : P ↦ x ≤ y)).exists_subset_isMaxAntichain.choose_spec.2⟩

/-- Downward domination on `PaperLib.Order.MaxAntichain P`:
`A ≤ B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b`. -/
instance instLE : LE (MaxAntichain P) where le A B := ∀ a ∈ A, ∃ b ∈ B, a ≤ b

/-- Definitional characterization of `≤` on `PaperLib.Order.MaxAntichain P`. -/
theorem le_def (A B : MaxAntichain P) : (A ≤ B) ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

/-- Characterization of downward domination `A ≤ B` on `PaperLib.Order.MaxAntichain P`. -/
lemma le_iff {A B : MaxAntichain P} : A ≤ B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

/-- Equivalence `PaperLib.Order.MaxAntichain P ≃ PaperLib.Order.MaxAntichain Q` induced by
`e : P ≃o Q`. -/
@[expose] def map (e : P ≃o Q) : MaxAntichain P ≃ MaxAntichain Q where
  toFun A := ofIsMaxAntichain ((PaperLib.OrderIso.isMaxAntichain_image e).mpr A.isMaxAntichain)
  invFun B := ofIsMaxAntichain ((PaperLib.OrderIso.isMaxAntichain_preimage e).mpr B.isMaxAntichain)
  left_inv A := SetLike.coe_injective (by
    rw [coe_ofIsMaxAntichain, coe_ofIsMaxAntichain, e.preimage_image])
  right_inv B := SetLike.coe_injective (by
    rw [coe_ofIsMaxAntichain, coe_ofIsMaxAntichain, e.image_preimage])

/-- Underlying set of `PaperLib.Order.MaxAntichain.map e A`. -/
@[simp, norm_cast, grind =] lemma coe_map (e : P ≃o Q) (A : MaxAntichain P) :
    (map e A : Set Q) = e '' (A : Set P) := rfl

/-- Underlying set of `(PaperLib.Order.MaxAntichain.map e).symm B`. -/
@[norm_cast, grind =] lemma coe_map_symm (e : P ≃o Q) (B : MaxAntichain Q) :
    ((map e).symm B : Set P) = e ⁻¹' (B : Set Q) := rfl

/-- Membership criterion for `PaperLib.Order.MaxAntichain.map e A`. -/
@[simp, grind =] lemma mem_map_iff {e : P ≃o Q} {A : MaxAntichain P} {b : Q} :
    b ∈ map e A ↔ e.symm b ∈ A := by
  rw [← SetLike.mem_coe, coe_map]
  exact ⟨fun ⟨a, ha, hab⟩ ↦ hab ▸ (e.symm_apply_apply a).symm ▸ ha,
    fun hb ↦ ⟨e.symm b, hb, e.apply_symm_apply b⟩⟩

/-- The inverse of `PaperLib.Order.MaxAntichain.map e` equals `map e.symm`. -/
@[simp] lemma map_symm (e : P ≃o Q) : (map e).symm = map e.symm := by
  ext B a; rw [← SetLike.mem_coe, coe_map_symm, mem_map_iff]; rfl

/-- Functoriality of `PaperLib.Order.MaxAntichain.map` on `OrderIso.refl`. -/
@[simp] lemma map_refl :
    map (_root_.OrderIso.refl P) = Equiv.refl (MaxAntichain P) := by ext A a; simp

/-- Functoriality of `PaperLib.Order.MaxAntichain.map` on compositions. -/
@[simp] lemma map_trans (e₁ : P ≃o Q) (e₂ : Q ≃o R) :
    map (e₁.trans e₂) = (map e₁).trans (map e₂) := by ext A c; simp
end LE

section Preorder
variable {P Q R : Type*} [Preorder P] [Preorder Q] [Preorder R]

/-- Every maximal antichain in a nonempty preorder has nonempty carrier. -/
theorem nonempty_carrier [Nonempty P] (A : MaxAntichain P) : (A : Set P).Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  exact (not_isEmpty_iff.mpr inferInstance) (A.isMaxAntichain.isEmpty_iff.mpr h)

/-- Downward domination on `PaperLib.Order.MaxAntichain P` is a preorder when `P` is a
preorder. -/
instance instPreorder : Preorder (MaxAntichain P) where
  le := (· ≤ ·)
  le_refl A := (le_def A A).mpr fun a ha ↦ ⟨a, ha, le_rfl⟩
  le_trans A B C hAB hBC := (le_def A C).mpr fun a ha ↦ by
    obtain ⟨b, hb, hab⟩ := (le_def A B).mp hAB a ha
    obtain ⟨c, hc, hbc⟩ := (le_def B C).mp hBC b hb
    exact ⟨c, hc, hab.trans hbc⟩

/-- `PaperLib.Order.MaxAntichain.toAntichain` preserves and reflects `≤`. -/
@[simp, grind =] lemma toAntichain_le_toAntichain_iff {A B : MaxAntichain P} :
    A.toAntichain ≤ B.toAntichain ↔ A ≤ B := Iff.rfl

/-- Order isomorphism `PaperLib.Order.MaxAntichain P ≃o PaperLib.Order.MaxAntichain Q` induced by
`e : P ≃o Q`. -/
@[expose] def mapOrderIso (e : P ≃o Q) : MaxAntichain P ≃o MaxAntichain Q where
  toEquiv := map e
  map_rel_iff' {A B} := by
    simp only [le_iff, mem_map_iff]
    refine ⟨fun h a ha ↦ ?_, fun h b hb ↦ ?_⟩
    · obtain ⟨b, hb, hab⟩ := h (e a) (by simpa using ha)
      exact ⟨e.symm b, hb, by simpa using e.symm.monotone hab⟩
    · obtain ⟨a, ha, hab⟩ := h (e.symm b) hb
      exact ⟨e a, by simpa using ha, by simpa using e.monotone hab⟩

/-- Evaluation of `PaperLib.Order.MaxAntichain.mapOrderIso e` at `A`. -/
@[simp, grind =] lemma mapOrderIso_apply (e : P ≃o Q) (A : MaxAntichain P) :
    mapOrderIso e A = map e A := rfl

/-- Evaluation of `(PaperLib.Order.MaxAntichain.mapOrderIso e).symm` at `B`. -/
@[grind =] lemma mapOrderIso_symm_apply (e : P ≃o Q) (B : MaxAntichain Q) :
    (mapOrderIso e).symm B = (map e).symm B := rfl

/-- The inverse of `PaperLib.Order.MaxAntichain.mapOrderIso e` equals `mapOrderIso e.symm`. -/
@[simp] lemma mapOrderIso_symm (e : P ≃o Q) : (mapOrderIso e).symm = mapOrderIso e.symm := by
  ext B a; simp [mapOrderIso_symm_apply]

/-- **Symmetric Domination Characterization**: on any preorder `P`, downward domination agrees
with upward domination (`A ≤ B ↔ ∀ b ∈ B, ∃ a ∈ A, a ≤ b`). -/
theorem le_iff_forall_exists_le {A B : MaxAntichain P} :
    A ≤ B ↔ ∀ b ∈ B, ∃ a ∈ A, a ≤ b := by
  refine ⟨fun hAB b hb ↦ ?_, fun hAB ↦ (le_def A B).mpr fun a ha ↦ ?_⟩
  · have hcov := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp A.isMaxAntichain).2
    rcases (hcov ▸ Set.mem_univ b :
        b ∈ (upperClosure (A : Set P) : Set P) ∪ lowerClosure (A : Set P)) with
      ⟨a, ha, hab⟩ | ⟨a, ha, hba⟩
    · exact ⟨a, ha, hab⟩
    · obtain ⟨b', hb', hab'⟩ := (le_def A B).mp hAB a ha
      exact (B.eq hb hb' (hba.trans hab')) ▸ ⟨a, ha, hab'⟩
  · have hcov := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp B.isMaxAntichain).2
    rcases (hcov ▸ Set.mem_univ a :
        a ∈ (upperClosure (B : Set P) : Set P) ∪ lowerClosure (B : Set P)) with
      ⟨b, hb, hba⟩ | ⟨b, hb, hab⟩
    · obtain ⟨a', ha', ha'b⟩ := hAB b hb
      exact (A.eq ha' ha (ha'b.trans hba)) ▸ ⟨b, hb, ha'b⟩
    · exact ⟨b, hb, hab⟩

/-- Lower closure preserves and reflects downward domination on
`PaperLib.Order.MaxAntichain P`. -/
theorem le_iff_lowerClosure_le {A B : MaxAntichain P} :
    A ≤ B ↔ lowerClosure (A : Set P) ≤ lowerClosure (B : Set P) := by
  rw [lowerClosure_le]; simp [le_iff, Set.subset_def]

/-- Upper closure preserves and reflects downward domination on `PaperLib.Order.MaxAntichain P`
(note that Mathlib orders `UpperSet P` by reverse inclusion, so `upperClosure A ≤ upperClosure B`
means `↑B ⊆ ↑A`). -/
theorem le_iff_upperClosure_le {A B : MaxAntichain P} :
    A ≤ B ↔ upperClosure (A : Set P) ≤ upperClosure (B : Set P) := by
  rw [le_upperClosure, le_iff_forall_exists_le]; simp [Set.subset_def]

/-- Upper closure reverses inclusion direction: `A ≤ B ↔ upperClosure B ≤ upperClosure A` would
mean `↑A ⊆ ↑B`; under Mathlib's reverse-inclusion order on `UpperSet P`,
`upperClosure B ≥ upperClosure A` means `(upperClosure B : Set P) ⊆ upperClosure A`. -/
theorem le_iff_upperClosure_ge {A B : MaxAntichain P} :
    A ≤ B ↔ upperClosure (B : Set P) ≥ upperClosure (A : Set P) :=
  le_iff_upperClosure_le

/-- Set-inclusion form of `PaperLib.Order.MaxAntichain.le_iff_upperClosure_le`:
`A ≤ B` iff `(upperClosure B : Set P) ⊆ upperClosure A`. -/
theorem le_iff_upperClosure_subset {A B : MaxAntichain P} :
    A ≤ B ↔ (upperClosure (B : Set P) : Set P) ⊆ upperClosure (A : Set P) :=
  ⟨fun h _ ⟨b, hb, hbx⟩ ↦ by
    obtain ⟨a, ha, hab⟩ := le_iff_forall_exists_le.mp h b hb
    exact ⟨a, ha, hab.trans hbx⟩,
   fun h ↦ le_iff_forall_exists_le.mpr fun b hb ↦ h ⟨b, hb, le_rfl⟩⟩
end Preorder

section PartialOrder
variable {P : Type*} [PartialOrder P]

/-- On any partially ordered set `P`, downward domination is a partial order. -/
instance instPartialOrder : PartialOrder (MaxAntichain P) where
  le_antisymm _ _ hAB hBA := toAntichain_injective (le_antisymm
    (toAntichain_le_toAntichain_iff.mpr hAB) (toAntichain_le_toAntichain_iff.mpr hBA))
end PartialOrder

section BoundedOrder
variable {P : Type*} [PartialOrder P]

/-- The singleton `{⊥}` is an inclusion-maximal antichain when `P` has a least element `⊥`. -/
theorem isMaxAntichain_singleton_bot [OrderBot P] :
    IsMaxAntichain (· ≤ ·) ({(⊥ : P)} : Set P) :=
  isMaxAntichain_iff_upperClosure_union_lowerClosure.mpr
    ⟨IsAntichain.singleton, Set.eq_univ_of_forall fun _ ↦ Or.inl ⟨⊥, rfl, bot_le⟩⟩

/-- The singleton `{⊤}` is an inclusion-maximal antichain when `P` has a greatest element `⊤`. -/
theorem isMaxAntichain_singleton_top [OrderTop P] :
    IsMaxAntichain (· ≤ ·) ({(⊤ : P)} : Set P) :=
  isMaxAntichain_iff_upperClosure_union_lowerClosure.mpr
    ⟨IsAntichain.singleton, Set.eq_univ_of_forall fun _ ↦ Or.inr ⟨⊤, rfl, le_top⟩⟩

/-- When `P` has a least element `⊥`, `{⊥}` is the least element of
`PaperLib.Order.MaxAntichain P`. -/
instance instOrderBot [OrderBot P] : OrderBot (MaxAntichain P) where
  bot := ⟨{⊥}, isMaxAntichain_singleton_bot⟩
  bot_le A := by
    rw [le_def]; intro a ha; obtain ⟨b, hb⟩ := nonempty_carrier A
    exact ⟨b, hb, (Set.mem_singleton_iff.mp ((mem_mk _).mp ha)) ▸ bot_le⟩

/-- Underlying set of `⊥ : PaperLib.Order.MaxAntichain P` is `{⊥}`. -/
@[simp, norm_cast, grind =] lemma coe_bot [OrderBot P] :
    ((⊥ : MaxAntichain P) : Set P) = {⊥} := rfl

/-- Membership criterion for `⊥ : PaperLib.Order.MaxAntichain P`. -/
@[simp, grind =] lemma mem_bot_iff [OrderBot P] {x : P} :
    x ∈ (⊥ : MaxAntichain P) ↔ x = ⊥ := Iff.rfl

/-- When `P` has a greatest element `⊤`, `{⊤}` is the greatest element of
`PaperLib.Order.MaxAntichain P`. -/
instance instOrderTop [OrderTop P] : OrderTop (MaxAntichain P) where
  top := ⟨{⊤}, isMaxAntichain_singleton_top⟩
  le_top A := by
    rw [le_def]; intro a _; exact ⟨⊤, (mem_mk _).mpr (Set.mem_singleton ⊤), le_top⟩

/-- Underlying set of `⊤ : PaperLib.Order.MaxAntichain P` is `{⊤}`. -/
@[simp, norm_cast, grind =] lemma coe_top [OrderTop P] :
    ((⊤ : MaxAntichain P) : Set P) = {⊤} := rfl

/-- Membership criterion for `⊤ : PaperLib.Order.MaxAntichain P`. -/
@[simp, grind =] lemma mem_top_iff [OrderTop P] {x : P} :
    x ∈ (⊤ : MaxAntichain P) ↔ x = ⊤ := Iff.rfl

/-- When `P` is a bounded partial order, `PaperLib.Order.MaxAntichain P` is a bounded partial
order. -/
instance instBoundedOrder [BoundedOrder P] : BoundedOrder (MaxAntichain P) where
end BoundedOrder

/-! ### Behrendt's Maximal-Antichain Lattice Theorem on Finite Posets -/

section BehrendtLattice
variable {P : Type*} [PartialOrder P]

private lemma maximal_inter_lowerClosure_of_mem_left {A B : MaxAntichain P} {a : P}
    (haA : a ∈ A) (haB : a ∈ lowerClosure (B : Set P)) :
    Maximal (· ∈ (lowerClosure (A : Set P) : Set P) ∩ lowerClosure (B : Set P)) a := by
  refine ⟨⟨subset_lowerClosure haA, haB⟩, fun y hy hay ↦ ?_⟩
  obtain ⟨a', ha', hya'⟩ := hy.1; exact (A.eq haA ha' (hay.trans hya')) ▸ hya'

private lemma minimal_inter_upperClosure_of_mem_left {A B : MaxAntichain P} {a : P}
    (haA : a ∈ A) (haB : a ∈ upperClosure (B : Set P)) :
    Minimal (· ∈ (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P)) a := by
  refine ⟨⟨subset_upperClosure haA, haB⟩, fun y hy hya ↦ ?_⟩
  obtain ⟨a', ha', ha'y⟩ := hy.1; exact (A.eq ha' haA (ha'y.trans hya)) ▸ ha'y

private lemma exists_maximal_inter_lowerClosure_le {A B : MaxAntichain P} {x : P}
    (hxA : x ∉ lowerClosure (A : Set P)) :
    ∃ m ∈ {y : P | Maximal (· ∈ (lowerClosure (A : Set P) : Set P) ∩ lowerClosure (B : Set P)) y},
      m ≤ x := by
  have hcovA := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp A.isMaxAntichain).2
  rcases (hcovA ▸ Set.mem_univ x :
      x ∈ (upperClosure (A : Set P) : Set P) ∪ lowerClosure (A : Set P)) with
    ⟨a, haA, hax⟩ | hxA'
  · by_cases haB : a ∈ lowerClosure (B : Set P)
    · exact ⟨a, maximal_inter_lowerClosure_of_mem_left haA haB, hax⟩
    · have hcovB := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp B.isMaxAntichain).2
      rcases (hcovB ▸ Set.mem_univ a :
          a ∈ (upperClosure (B : Set P) : Set P) ∪ lowerClosure (B : Set P)) with
        ⟨b, hbB, hba⟩ | haB'
      · exact ⟨b, by simpa only [Set.mem_ofPred_eq, Set.inter_comm] using
          maximal_inter_lowerClosure_of_mem_left hbB ⟨a, haA, hba⟩, hba.trans hax⟩
      · exact (haB haB').elim
  · exact (hxA hxA').elim

private lemma exists_le_minimal_inter_upperClosure {A B : MaxAntichain P} {x : P}
    (hxA : x ∉ upperClosure (A : Set P)) :
    ∃ m ∈ {y : P | Minimal (· ∈ (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P)) y},
      x ≤ m := by
  have hcovA := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp A.isMaxAntichain).2
  rcases (hcovA ▸ Set.mem_univ x :
      x ∈ (upperClosure (A : Set P) : Set P) ∪ lowerClosure (A : Set P)) with
    hxA' | ⟨a, haA, hxa⟩
  · exact (hxA hxA').elim
  · by_cases haB : a ∈ upperClosure (B : Set P)
    · exact ⟨a, minimal_inter_upperClosure_of_mem_left haA haB, hxa⟩
    · have hcovB := (isMaxAntichain_iff_upperClosure_union_lowerClosure.mp B.isMaxAntichain).2
      rcases (hcovB ▸ Set.mem_univ a :
          a ∈ (upperClosure (B : Set P) : Set P) ∪ lowerClosure (B : Set P)) with
        haB' | ⟨b, hbB, hab⟩
      · exact (haB haB').elim
      · exact ⟨b, by simpa only [Set.mem_ofPred_eq, Set.inter_comm] using
          minimal_inter_upperClosure_of_mem_left hbB ⟨a, haA, hab⟩, hxa.trans hab⟩

section FinitePoset
variable [Finite P]

/-- For maximal antichains `A, B` in a finite poset `P`, the lower closure of the maximal
elements of `lowerClosure A ∩ lowerClosure B` equals `lowerClosure A ⊓ lowerClosure B`. -/
theorem lowerClosure_maximal_inter_lowerClosure (A B : MaxAntichain P) :
    lowerClosure
        {x : P | Maximal (· ∈ (lowerClosure (A : Set P) : Set P) ∩ lowerClosure (B : Set P)) x} =
      lowerClosure (A : Set P) ⊓ lowerClosure (B : Set P) := by
  simpa [LowerSet.coe_maximalAntichain] using
    LowerSet.lowerClosure_maximalAntichain (lowerClosure (A : Set P) ⊓ lowerClosure (B : Set P))

/-- **Behrendt (1988), Meet Construction**:
`{x | Maximal (· ∈ lowerClosure A ∩ lowerClosure B) x}` is an inclusion-maximal antichain
in any finite poset `P`. -/
theorem isMaxAntichain_maximal_inter_lowerClosure (A B : MaxAntichain P) :
    IsMaxAntichain (· ≤ ·)
      {x : P | Maximal (· ∈ (lowerClosure (A : Set P) : Set P) ∩ lowerClosure (B : Set P)) x} := by
  let M : Set P :=
    {x : P | Maximal (· ∈ (lowerClosure (A : Set P) : Set P) ∩ lowerClosure (B : Set P)) x}
  rw [isMaxAntichain_iff_upperClosure_union_lowerClosure]
  refine ⟨setOfPred_maximal_antichain _, Set.eq_univ_of_forall fun x ↦ ?_⟩
  by_cases hxA : x ∈ lowerClosure (A : Set P)
  · by_cases hxB : x ∈ lowerClosure (B : Set P)
    · refine Or.inr ?_; change x ∈ lowerClosure M
      rw [lowerClosure_maximal_inter_lowerClosure A B]; exact ⟨hxA, hxB⟩
    · obtain ⟨m, hm, hmx⟩ := exists_maximal_inter_lowerClosure_le (B := A) hxB
      exact Or.inl ⟨m, by simpa only [M, Set.mem_ofPred_eq, Set.inter_comm] using hm, hmx⟩
  · obtain ⟨m, hm, hmx⟩ := exists_maximal_inter_lowerClosure_le (B := B) hxA
    exact Or.inl ⟨m, hm, hmx⟩

/-- For maximal antichains `A, B` in a finite poset `P`, the upper closure of the minimal
elements of `upperClosure A ∩ upperClosure B` equals `upperClosure A ⊔ upperClosure B`. -/
theorem upperClosure_minimal_inter_upperClosure (A B : MaxAntichain P) :
    upperClosure
        {x : P | Minimal (· ∈ (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P)) x} =
      upperClosure (A : Set P) ⊔ upperClosure (B : Set P) := by
  simpa [UpperSet.coe_minimalAntichain] using
    UpperSet.upperClosure_minimalAntichain (upperClosure (A : Set P) ⊔ upperClosure (B : Set P))

/-- **Behrendt (1988), Join Construction**:
`{x | Minimal (· ∈ upperClosure A ∩ upperClosure B) x}` is an inclusion-maximal antichain
in any finite poset `P`. -/
theorem isMaxAntichain_minimal_inter_upperClosure (A B : MaxAntichain P) :
    IsMaxAntichain (· ≤ ·)
      {x : P | Minimal (· ∈ (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P)) x} := by
  let N : Set P :=
    {x : P | Minimal (· ∈ (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P)) x}
  rw [isMaxAntichain_iff_upperClosure_union_lowerClosure]
  refine ⟨setOfPred_minimal_antichain _, Set.eq_univ_of_forall fun x ↦ ?_⟩
  by_cases hxA : x ∈ upperClosure (A : Set P)
  · by_cases hxB : x ∈ upperClosure (B : Set P)
    · refine Or.inl ?_; change x ∈ upperClosure N
      rw [upperClosure_minimal_inter_upperClosure A B]; exact ⟨hxA, hxB⟩
    · obtain ⟨m, hm, hxm⟩ := exists_le_minimal_inter_upperClosure (B := A) hxB
      exact Or.inr ⟨m, by simpa only [N, Set.mem_ofPred_eq, Set.inter_comm] using hm, hxm⟩
  · obtain ⟨m, hm, hxm⟩ := exists_le_minimal_inter_upperClosure (B := B) hxA
    exact Or.inr ⟨m, hm, hxm⟩

/-- **Behrendt's Maximal-Antichain Lattice Theorem** (Behrendt 1988): for any finite poset `P`,
`PaperLib.Order.MaxAntichain P` is a lattice under downward domination. -/
noncomputable instance instLattice : Lattice (MaxAntichain P) where
  sup A B := ofIsMaxAntichain (isMaxAntichain_minimal_inter_upperClosure A B)
  le_sup_left A B := le_iff_upperClosure_le.mpr <| by
    rw [coe_ofIsMaxAntichain, upperClosure_minimal_inter_upperClosure A B]; exact le_sup_left
  le_sup_right A B := le_iff_upperClosure_le.mpr <| by
    rw [coe_ofIsMaxAntichain, upperClosure_minimal_inter_upperClosure A B]; exact le_sup_right
  sup_le A B C hAC hBC := le_iff_upperClosure_le.mpr <| by
    rw [coe_ofIsMaxAntichain, upperClosure_minimal_inter_upperClosure A B]
    exact sup_le (le_iff_upperClosure_le.mp hAC) (le_iff_upperClosure_le.mp hBC)
  inf A B := ofIsMaxAntichain (isMaxAntichain_maximal_inter_lowerClosure A B)
  inf_le_left A B := le_iff_lowerClosure_le.mpr <| by
    rw [coe_ofIsMaxAntichain, lowerClosure_maximal_inter_lowerClosure A B]; exact inf_le_left
  inf_le_right A B := le_iff_lowerClosure_le.mpr <| by
    rw [coe_ofIsMaxAntichain, lowerClosure_maximal_inter_lowerClosure A B]; exact inf_le_right
  le_inf A B C hAB hAC := le_iff_lowerClosure_le.mpr <| by
    rw [coe_ofIsMaxAntichain, lowerClosure_maximal_inter_lowerClosure B C]
    exact le_inf (le_iff_lowerClosure_le.mp hAB) (le_iff_lowerClosure_le.mp hAC)

/-- Underlying set of the binary meet `A ⊓ B` on `PaperLib.Order.MaxAntichain P`. -/
@[norm_cast, grind =] theorem coe_inf (A B : MaxAntichain P) :
    ((A ⊓ B : MaxAntichain P) : Set P) =
      {x : P | Maximal (· ∈ (lowerClosure (A : Set P) : Set P) ∩ lowerClosure (B : Set P)) x} :=
  rfl

/-- Membership criterion for `A ⊓ B` on `PaperLib.Order.MaxAntichain P`. -/
@[simp, grind =] lemma mem_inf_iff {A B : MaxAntichain P} {x : P} :
    x ∈ A ⊓ B ↔
      Maximal (· ∈ (lowerClosure (A : Set P) : Set P) ∩ lowerClosure (B : Set P)) x := Iff.rfl

/-- Lower closure preserves binary meets on `PaperLib.Order.MaxAntichain P`. -/
@[simp] theorem lowerClosure_inf (A B : MaxAntichain P) :
    lowerClosure ((A ⊓ B : MaxAntichain P) : Set P) =
      lowerClosure (A : Set P) ⊓ lowerClosure (B : Set P) := by
  rw [coe_inf]; exact lowerClosure_maximal_inter_lowerClosure A B

/-- Underlying set of the binary join `A ⊔ B` on `PaperLib.Order.MaxAntichain P`. -/
@[norm_cast, grind =] theorem coe_sup (A B : MaxAntichain P) :
    ((A ⊔ B : MaxAntichain P) : Set P) =
      {x : P | Minimal (· ∈ (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P)) x} :=
  rfl

/-- Membership criterion for `A ⊔ B` on `PaperLib.Order.MaxAntichain P`. -/
@[simp, grind =] lemma mem_sup_iff {A B : MaxAntichain P} {x : P} :
    x ∈ A ⊔ B ↔
      Minimal (· ∈ (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P)) x := Iff.rfl

/-- Upper closure preserves binary joins on `PaperLib.Order.MaxAntichain P`. Note that in
`UpperSet P` (ordered by reverse inclusion), `s ⊔ t` has carrier `(s : Set P) ∩ (t : Set P)`. -/
@[simp] theorem upperClosure_sup (A B : MaxAntichain P) :
    upperClosure ((A ⊔ B : MaxAntichain P) : Set P) =
      upperClosure (A : Set P) ⊔ upperClosure (B : Set P) := by
  rw [coe_sup]; exact upperClosure_minimal_inter_upperClosure A B

/-- Set-carrier form of `PaperLib.Order.MaxAntichain.upperClosure_sup`: the upper closure of
`A ⊔ B` has underlying set `(upperClosure A : Set P) ∩ upperClosure B`. -/
theorem coe_upperClosure_sup (A B : MaxAntichain P) :
    (upperClosure ((A ⊔ B : MaxAntichain P) : Set P) : Set P) =
      (upperClosure (A : Set P) : Set P) ∩ upperClosure (B : Set P) := by
  rw [upperClosure_sup, UpperSet.coe_sup]

/-- Subset criterion for meets: if `M ⊆ η` and `M ⊆ lowerClosure A`, then `M ⊆ η ⊓ A`. -/
theorem subset_inf_of_subset_lowerClosure {A η : MaxAntichain P} {M : Set P}
    (hMη : M ⊆ (η : Set P)) (hMA : M ⊆ lowerClosure (A : Set P)) :
    M ⊆ ((η ⊓ A : MaxAntichain P) : Set P) := by
  rw [coe_inf]; exact fun _ hxM ↦ maximal_inter_lowerClosure_of_mem_left (hMη hxM) (hMA hxM)

/-- Subset criterion for joins: if `M ⊆ η` and `M ⊆ upperClosure A`, then `M ⊆ η ⊔ A`. -/
theorem subset_sup_of_subset_upperClosure {A η : MaxAntichain P} {M : Set P}
    (hMη : M ⊆ (η : Set P)) (hMA : M ⊆ upperClosure (A : Set P)) :
    M ⊆ ((η ⊔ A : MaxAntichain P) : Set P) := by
  rw [coe_sup]; exact fun _ hxM ↦ minimal_inter_upperClosure_of_mem_left (hMη hxM) (hMA hxM)
end FinitePoset
end BehrendtLattice
end MaxAntichain

/-! ### Non-Distributivity Witness on `Set (Fin 3)` -/

section NonDistributivityWitness

private lemma isMaxAntichain_singleton_pair_fin_three (i j k : Fin 3)
    (hij : i ≠ j) (hik : i ≠ k) (hcov : ∀ x : Fin 3, x = i ∨ x = j ∨ x = k) :
    IsMaxAntichain (· ≤ ·) ({({i} : Set (Fin 3)), {j, k}} : Set (Set (Fin 3))) := by
  rw [isMaxAntichain_iff_upperClosure_union_lowerClosure]
  refine ⟨?_, Set.eq_univ_of_forall fun X ↦ ?_⟩
  · rintro A (rfl | rfl) B (rfl | rfl) hne hle
    · exact hne rfl
    · rcases hle (Set.mem_singleton i) with h | h <;> [exact hij h; exact hik h]
    · exact hij (Set.mem_singleton_iff.mp (hle (Or.inl rfl))).symm
    · exact hne rfl
  · by_cases hi : i ∈ X
    · exact Or.inl ⟨{i}, Or.inl rfl, Set.singleton_subset_iff.mpr hi⟩
    · refine Or.inr ⟨{j, k}, Or.inr rfl, fun x hxX ↦ ?_⟩
      rcases hcov x with rfl | rfl | rfl
      · exact (hi hxX).elim
      · exact Or.inl rfl
      · exact Or.inr rfl

/-- First two-element maximal antichain `{{0}, {1, 2}}` in `Set (Fin 3)`. -/
@[expose] def setFinThreePair0 : MaxAntichain (Set (Fin 3)) :=
  MaxAntichain.ofIsMaxAntichain (s := {({0} : Set (Fin 3)), {1, 2}}) <| by
    exact isMaxAntichain_singleton_pair_fin_three 0 1 2
      (by decide) (by decide) fun x ↦ by fin_cases x <;> tauto

/-- Second two-element maximal antichain `{{1}, {0, 2}}` in `Set (Fin 3)`. -/
@[expose] def setFinThreePair1 : MaxAntichain (Set (Fin 3)) :=
  MaxAntichain.ofIsMaxAntichain (s := {({1} : Set (Fin 3)), {0, 2}}) <| by
    exact isMaxAntichain_singleton_pair_fin_three 1 0 2
      (by decide) (by decide) fun x ↦ by fin_cases x <;> tauto

/-- Third two-element maximal antichain `{{2}, {0, 1}}` in `Set (Fin 3)`. -/
@[expose] def setFinThreePair2 : MaxAntichain (Set (Fin 3)) :=
  MaxAntichain.ofIsMaxAntichain (s := {({2} : Set (Fin 3)), {0, 1}}) <| by
    exact isMaxAntichain_singleton_pair_fin_three 2 0 1
      (by decide) (by decide) fun x ↦ by fin_cases x <;> tauto

/-- Underlying set of `PaperLib.Order.setFinThreePair0`. -/
@[simp] lemma coe_setFinThreePair0 :
    (setFinThreePair0 : Set (Set (Fin 3))) = {({0} : Set (Fin 3)), {1, 2}} := rfl

/-- Underlying set of `PaperLib.Order.setFinThreePair1`. -/
@[simp] lemma coe_setFinThreePair1 :
    (setFinThreePair1 : Set (Set (Fin 3))) = {({1} : Set (Fin 3)), {0, 2}} := rfl

/-- Underlying set of `PaperLib.Order.setFinThreePair2`. -/
@[simp] lemma coe_setFinThreePair2 :
    (setFinThreePair2 : Set (Set (Fin 3))) = {({2} : Set (Fin 3)), {0, 1}} := rfl

private lemma mem_sup_setFinThreePair1_setFinThreePair2 :
    ({1, 2} : Set (Fin 3)) ∈ setFinThreePair1 ⊔ setFinThreePair2 := by
  rw [MaxAntichain.mem_sup_iff]
  refine ⟨⟨⟨{1}, by simp, fun _ h ↦ h ▸ Or.inl rfl⟩,
    ⟨{2}, by simp, fun _ h ↦ h ▸ Or.inr rfl⟩⟩, fun Y hY hYle ↦ ?_⟩
  obtain ⟨A, hA, hAY⟩ := hY.1
  obtain ⟨B, hB, hBY⟩ := hY.2
  simp only [coe_setFinThreePair1, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  simp only [coe_setFinThreePair2, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · rintro x (rfl | rfl) <;> [exact hAY rfl; exact hBY rfl]
  · exact absurd (hYle (hBY (Or.inl rfl))) (by simp)
  · exact absurd (hYle (hAY (Or.inl rfl))) (by simp)
  · exact absurd (hYle (hAY (Or.inl rfl))) (by simp)

private lemma mem_inf_setFinThreePair0_setFinThreePair1 :
    ({1} : Set (Fin 3)) ∈ setFinThreePair0 ⊓ setFinThreePair1 := by
  rw [inf_comm]
  refine MaxAntichain.subset_inf_of_subset_lowerClosure (A := setFinThreePair0)
    (η := setFinThreePair1) (M := {({1} : Set (Fin 3))}) (by simp) ?_ (Set.mem_singleton _)
  rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_lowerClosure]
  exact ⟨{1, 2}, by simp, fun _ h ↦ h ▸ Or.inl rfl⟩

private lemma mem_inf_setFinThreePair0_setFinThreePair2 :
    ({1} : Set (Fin 3)) ∈ setFinThreePair0 ⊓ setFinThreePair2 := by
  rw [MaxAntichain.mem_inf_iff]
  refine ⟨⟨⟨{1, 2}, by simp, fun _ h ↦ h ▸ Or.inl rfl⟩,
    ⟨{0, 1}, by simp, fun _ h ↦ h ▸ Or.inr rfl⟩⟩, fun Y hY h1Y x hxY ↦ ?_⟩
  obtain ⟨A, hA, hYA⟩ := hY.1
  obtain ⟨B, hB, hYB⟩ := hY.2
  simp only [coe_setFinThreePair0, Set.mem_insert_iff, Set.mem_singleton_iff] at hA
  simp only [coe_setFinThreePair2, Set.mem_insert_iff, Set.mem_singleton_iff] at hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact absurd (hYA (h1Y rfl)) (by simp)
  · exact absurd (hYA (h1Y rfl)) (by simp)
  · exact absurd (hYB (h1Y rfl)) (by simp)
  · have hx1 := hYA hxY; have hx2 := hYB hxY
    fin_cases x <;> simp_all

/-- **Non-Distributivity of `PaperLib.Order.MaxAntichain`**: on `Set (Fin 3)`,
`setFinThreePair0 ⊓ (setFinThreePair1 ⊔ setFinThreePair2) ≠
  (setFinThreePair0 ⊓ setFinThreePair1) ⊔ (setFinThreePair0 ⊓ setFinThreePair2)`. -/
theorem not_distrib_maxAntichain_set_fin_three :
    setFinThreePair0 ⊓ (setFinThreePair1 ⊔ setFinThreePair2) ≠
      (setFinThreePair0 ⊓ setFinThreePair1) ⊔ (setFinThreePair0 ⊓ setFinThreePair2) := by
  -- Step 1: Show `{1, 2}` belongs to the left-hand side via `{1, 2} ∈ setFinThreePair1 ⊔
  -- setFinThreePair2`.
  have h12_lhs : ({1, 2} : Set (Fin 3)) ∈
      setFinThreePair0 ⊓ (setFinThreePair1 ⊔ setFinThreePair2) := by
    refine MaxAntichain.subset_inf_of_subset_lowerClosure
      (A := setFinThreePair1 ⊔ setFinThreePair2) (η := setFinThreePair0)
      (M := {({1, 2} : Set (Fin 3))}) (by simp) ?_ (Set.mem_singleton _)
    rw [Set.singleton_subset_iff, SetLike.mem_coe, mem_lowerClosure]
    exact ⟨{1, 2}, mem_sup_setFinThreePair1_setFinThreePair2, le_rfl⟩
  -- Step 2: `{1}` lies in both `setFinThreePair0 ⊓ setFinThreePair1` and
  -- `setFinThreePair0 ⊓ setFinThreePair2`, contradicting minimality of `{1, 2}` in the join.
  intro heq
  have h12_rhs : ({1, 2} : Set (Fin 3)) ∈
      (setFinThreePair0 ⊓ setFinThreePair1) ⊔ (setFinThreePair0 ⊓ setFinThreePair2) :=
    heq ▸ h12_lhs
  rw [MaxAntichain.mem_sup_iff] at h12_rhs
  have hsub := h12_rhs.2
    ⟨⟨{1}, mem_inf_setFinThreePair0_setFinThreePair1, le_rfl⟩,
     ⟨{1}, mem_inf_setFinThreePair0_setFinThreePair2, le_rfl⟩⟩
    (fun _ h ↦ h ▸ Or.inl rfl)
  exact absurd (hsub (Or.inr rfl)) (by simp)

end NonDistributivityWitness

end Order

end PaperLib
