module

public import PaperLib.Order.Lattice.AntichainBirkhoff
public import PaperLib.Order.UpperLower.Antichain
public import PaperLib.Order.UpperLower.Dilworth
public import Mathlib.Data.Fintype.Powerset
public import TauCeti.Order.Chain

import PaperLib.Order.UpperLower.Covering
import Mathlib.Data.Fintype.Sigma

/-!
# Maximum-Sized Antichain Lattices, Koh Representation, and Irreducible Polarity

This module develops the Dilworth–Freese bounded distributive lattice of maximum-sized antichains
of a finite partially ordered set, Koh's (1983) chain-decomposition poset construction representing
every finite distributive lattice as the lattice of maximum-sized antichains of an explicit poset,
chain-height and irreducible-cardinality formulas for finite distributive lattices, Markowsky's
(1980) join/meet-irreducible polarity reconstruction for arbitrary finite bounded lattices, and
concrete separation witnesses between inclusion-maximal and maximum-sized antichains.

## Main declarations

- `Order.IsMaxSizeAntichain`, `Order.isMaxSizeAntichain_iff_ncard_eq_antichainWidth`,
  `OrderIso.isMaxSizeAntichain_image`, `Order.IsMaxSizeAntichain.isMaxAntichain`
- `Order.MaxSizeAntichain`, `Order.MaxSizeAntichain.toAntichain`,
  `Order.MaxSizeAntichain.mapOrderIso`,
  `Order.MaxSizeAntichain.existsUnique_mem_inter_of_isChainPartition`,
  `Order.MaxSizeAntichain.le_iff_forall_isChainPartition`
- `Order.MaxSizeAntichain.isMaxSizeAntichain_maximal_union`,
  `Order.MaxSizeAntichain.isMaxSizeAntichain_minimal_union`,
  `Order.MaxSizeAntichain.instLattice`, `Order.MaxSizeAntichain.instDistribLattice`,
  `Order.MaxSizeAntichain.instBoundedOrder`, `Order.MaxSizeAntichain.coe_sup`,
  `Order.MaxSizeAntichain.coe_inf`
- `Order.KohPoset`, `Order.antichainWidth_kohPoset`, `Order.kohLowerSetOrderIso`,
  `Order.kohOrderIso`, `Order.exists_poset_orderIso_maxSizeAntichain`,
  `Order.exists_maxSizeAntichain_orderIso_of_distribLattice`
- `Order.chainHeight_univ_eq_natCard_supIrred_add_one`,
  `Order.natCard_supIrred_eq_natCard_infIrred`, `Order.markowskyUpper`, `Order.markowskyPolar`,
  `Order.markowskyLowerPolar`, `Order.IsMarkowskyClosed`, `Order.markowskyOrderIso`,
  `Order.isMarkowskyClosed_iff_isUpperSet`
- `Order.isMaxAntichain_set_fin_three_pair`, `Order.antichainWidth_set_fin_three`,
  `Order.not_isMaxSizeAntichain_set_fin_three_pair`,
  `Order.isMaxSizeAntichain_set_fin_three_singletons`
-/

@[expose] public section

open OrderDual Set

universe u

namespace Order

/-! ### Maximum-Sized Antichains and Downward Domination -/

section IsMaxSizeAntichain

/-- A subset `s` of a type `P` equipped with `≤` is a *maximum-sized antichain* if `s` is an
antichain whose cardinality is at least the cardinality of every antichain in `P`. On a finite
partial order, this is equivalent to `IsAntichain (· ≤ ·) s ∧ s.ncard = Order.antichainWidth P`
(`Order.isMaxSizeAntichain_iff_ncard_eq_antichainWidth`). -/
def IsMaxSizeAntichain (P : Type*) [LE P] (s : Set P) : Prop :=
  IsAntichain (· ≤ ·) s ∧ ∀ t : Set P, IsAntichain (· ≤ ·) t → Cardinal.mk t ≤ Cardinal.mk s

/-- Definitional characterization of `Order.IsMaxSizeAntichain`. -/
theorem isMaxSizeAntichain_def (P : Type*) [LE P] (s : Set P) :
    IsMaxSizeAntichain P s ↔
      IsAntichain (· ≤ ·) s ∧
        ∀ t : Set P, IsAntichain (· ≤ ·) t → Cardinal.mk t ≤ Cardinal.mk s := Iff.rfl

@[simp, grind =] lemma isMaxSizeAntichain_iff {P : Type*} [LE P] {s : Set P} :
    IsMaxSizeAntichain P s ↔
      IsAntichain (· ≤ ·) s ∧
        ∀ t : Set P, IsAntichain (· ≤ ·) t → Cardinal.mk t ≤ Cardinal.mk s := Iff.rfl

/-- Every maximum-sized antichain is an antichain. -/
theorem IsMaxSizeAntichain.isAntichain {P : Type*} [LE P] {s : Set P}
    (hs : IsMaxSizeAntichain P s) : IsAntichain (· ≤ ·) s := hs.1

end IsMaxSizeAntichain

end Order

namespace OrderIso

/-- An order isomorphism `e : P ≃o Q` preserves and reflects maximum-sized antichains under image.
-/
theorem isMaxSizeAntichain_image {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q)
    {s : Set P} : Order.IsMaxSizeAntichain Q (e '' s) ↔ Order.IsMaxSizeAntichain P s := by
  simp only [Order.isMaxSizeAntichain_iff, Cardinal.le_def]
  refine ⟨fun ⟨hs, hmax⟩ ↦ ⟨by simpa [e.preimage_image] using hs.preimage_iso e, fun t ht ↦ ?_⟩,
    fun ⟨hs, hmax⟩ ↦ ⟨hs.image_iso e, fun u hu ↦ ?_⟩⟩
  · obtain ⟨f⟩ := hmax (e '' t) (ht.image_iso e)
    exact ⟨(Equiv.image e.toEquiv t).toEmbedding.trans
      (f.trans (Equiv.image e.toEquiv s).symm.toEmbedding)⟩
  · obtain ⟨f⟩ := hmax (e ⁻¹' u) (hu.preimage_iso e)
    rw [← e.image_preimage u]
    exact ⟨(Equiv.image e.toEquiv (e ⁻¹' u)).symm.toEmbedding.trans
      (f.trans (Equiv.image e.toEquiv s).toEmbedding)⟩

/-- An order isomorphism `e : P ≃o Q` preserves and reflects maximum-sized antichains under
preimage. -/
theorem isMaxSizeAntichain_preimage {P Q : Type*} [LE P] [LE Q] (e : P ≃o Q)
    {u : Set Q} : Order.IsMaxSizeAntichain P (e ⁻¹' u) ↔ Order.IsMaxSizeAntichain Q u := by
  rw [← e.isMaxSizeAntichain_image, e.image_preimage]

end OrderIso

namespace Order

section IsMaxSizeAntichain

/-- On a finite type `P` equipped with `≤`, `Order.IsMaxSizeAntichain P s` holds iff `s` is an
antichain with `t.ncard ≤ s.ncard` for every antichain `t : Set P`. -/
theorem isMaxSizeAntichain_iff_forall_ncard_le {P : Type*} [LE P] [Finite P] {s : Set P} :
    IsMaxSizeAntichain P s ↔
      IsAntichain (· ≤ ·) s ∧ ∀ t : Set P, IsAntichain (· ≤ ·) t → t.ncard ≤ s.ncard := by
  simp only [isMaxSizeAntichain_iff]
  refine and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ ?_
  rw [← Set.cast_ncard t.toFinite, ← Set.cast_ncard s.toFinite, Nat.cast_le]

/-- On a finite ordered type, every maximum-sized antichain is inclusion-maximal. -/
theorem IsMaxSizeAntichain.isMaxAntichain {P : Type*} [LE P] [Finite P] {s : Set P}
    (hs : IsMaxSizeAntichain P s) : IsMaxAntichain (· ≤ ·) s := by
  rw [isMaxSizeAntichain_iff_forall_ncard_le] at hs
  exact ⟨hs.1, fun t ht hst ↦ Set.eq_of_subset_of_ncard_le hst (hs.2 t ht)⟩

/-- On a finite partial order `P`, `Order.IsMaxSizeAntichain P s` holds iff `s` is an antichain
with `s.ncard = Order.antichainWidth P`. -/
@[grind =] theorem isMaxSizeAntichain_iff_ncard_eq_antichainWidth {P : Type*} [PartialOrder P]
    [Fintype P] {s : Set P} :
    IsMaxSizeAntichain P s ↔ IsAntichain (· ≤ ·) s ∧ s.ncard = antichainWidth P := by
  rw [isMaxSizeAntichain_iff_forall_ncard_le]
  refine and_congr_right fun hs ↦ ⟨fun hmax ↦ le_antisymm ?_ ?_, fun hcard t ht ↦ ?_⟩
  · rw [Set.ncard_eq_toFinset_card s s.toFinite]
    exact card_le_antichainWidth (by simpa using hs)
  · obtain ⟨B, hB, hBcard⟩ := exists_isAntichain_card_eq_antichainWidth P
    rw [← hBcard, ← Set.ncard_coe_finset]; exact hmax (B : Set P) hB
  · rw [hcard, Set.ncard_eq_toFinset_card t t.toFinite]
    exact card_le_antichainWidth (by simpa using ht)

end IsMaxSizeAntichain

/-- Bundled maximum-sized antichain of a type `P` equipped with `≤`: an antichain `carrier : Set P`
whose cardinality is maximum among all antichains of `P`. -/
structure MaxSizeAntichain (P : Type*) [LE P] where
  /-- The underlying subset of elements belonging to the maximum-sized antichain. -/
  carrier : Set P
  /-- Distinct elements of `carrier` are unrelated by `≤`. -/
  isAntichain' : IsAntichain (· ≤ ·) carrier
  /-- Every antichain in `P` has cardinality at most `Cardinal.mk carrier`. -/
  card_le' : ∀ t : Set P, IsAntichain (· ≤ ·) t → Cardinal.mk t ≤ Cardinal.mk carrier

namespace MaxSizeAntichain

section LE
variable {P Q : Type*} [LE P] [LE Q]

/-- Coercion from `Order.MaxSizeAntichain P` to subsets `Set P`. -/
instance instSetLike : SetLike (MaxSizeAntichain P) P where
  coe := MaxSizeAntichain.carrier
  coe_injective A B h := by cases A; cases B; congr

/-- Extensionality for bundled maximum-sized antichains via element membership. -/
@[ext] theorem ext {A B : MaxSizeAntichain P} (h : ∀ a, a ∈ A ↔ a ∈ B) : A = B := SetLike.ext h

@[simp] lemma carrier_eq_coe (A : MaxSizeAntichain P) : A.carrier = (A : Set P) := rfl

/-- Constructor for `Order.MaxSizeAntichain P` from `Order.IsMaxSizeAntichain P s`. -/
def ofIsMaxSizeAntichain {s : Set P} (hs : IsMaxSizeAntichain P s) : MaxSizeAntichain P :=
  ⟨s, hs.1, hs.2⟩

@[simp, norm_cast] lemma coe_ofIsMaxSizeAntichain {s : Set P} (hs : IsMaxSizeAntichain P s) :
    (ofIsMaxSizeAntichain hs : Set P) = s := rfl

@[simp, grind =] lemma mem_ofIsMaxSizeAntichain {s : Set P} (hs : IsMaxSizeAntichain P s) {a : P} :
    a ∈ ofIsMaxSizeAntichain hs ↔ a ∈ s := Iff.rfl

/-- Every `A : Order.MaxSizeAntichain P` is an antichain. -/
protected theorem isAntichain (A : MaxSizeAntichain P) : IsAntichain (· ≤ ·) (A : Set P) :=
  A.isAntichain'

/-- Every `A : Order.MaxSizeAntichain P` satisfies `Order.IsMaxSizeAntichain P (A : Set P)`. -/
protected theorem isMaxSizeAntichain (A : MaxSizeAntichain P) :
    IsMaxSizeAntichain P (A : Set P) := ⟨A.isAntichain', A.card_le'⟩

/-- Comparable elements of a bundled maximum-sized antichain are equal. -/
protected theorem eq {A : MaxSizeAntichain P} {a b : P} (ha : a ∈ A) (hb : b ∈ A) (h : a ≤ b) :
    a = b := A.isAntichain.eq ha hb h

/-- Forgetful projection sending `A : Order.MaxSizeAntichain P` to `Order.Antichain P`. -/
def toAntichain (A : MaxSizeAntichain P) : Antichain P := ⟨A.carrier, A.isAntichain'⟩

/-- Definitional unfolding of `Order.MaxSizeAntichain.toAntichain`. -/
lemma toAntichain_def (A : MaxSizeAntichain P) : A.toAntichain = ⟨A.carrier, A.isAntichain'⟩ := rfl

@[simp, grind =] lemma coe_toAntichain (A : MaxSizeAntichain P) :
    (A.toAntichain : Set P) = (A : Set P) := rfl

@[simp, grind =] lemma mem_toAntichain {A : MaxSizeAntichain P} {a : P} :
    a ∈ A.toAntichain ↔ a ∈ A := Iff.rfl

/-- `Order.MaxSizeAntichain.toAntichain` is injective. -/
theorem toAntichain_injective :
    Function.Injective (toAntichain : MaxSizeAntichain P → Antichain P) :=
  fun _ _ h ↦ SetLike.coe_injective (congrArg (fun X : Antichain P ↦ (X : Set P)) h)

/-- Downward domination relation on `Order.MaxSizeAntichain P`: `A ≤ B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b`.
-/
instance instLE : LE (MaxSizeAntichain P) where le A B := ∀ a ∈ A, ∃ b ∈ B, a ≤ b

/-- Definitional characterization of `≤` on `Order.MaxSizeAntichain P`. -/
theorem le_def (A B : MaxSizeAntichain P) : (A ≤ B) ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b := Iff.rfl

@[simp, grind =] lemma le_iff {A B : MaxSizeAntichain P} : A ≤ B ↔ ∀ a ∈ A, ∃ b ∈ B, a ≤ b :=
  Iff.rfl

/-- Equivalence `Order.MaxSizeAntichain P ≃ Order.MaxSizeAntichain Q` induced by `e : P ≃o Q`. -/
def map (e : P ≃o Q) : MaxSizeAntichain P ≃ MaxSizeAntichain Q where
  toFun A := ofIsMaxSizeAntichain (e.isMaxSizeAntichain_image.mpr A.isMaxSizeAntichain)
  invFun B := ofIsMaxSizeAntichain (e.isMaxSizeAntichain_preimage.mpr B.isMaxSizeAntichain)
  left_inv A := SetLike.coe_injective (e.preimage_image A)
  right_inv B := SetLike.coe_injective (e.image_preimage B)

@[simp, norm_cast, grind =] lemma coe_map (e : P ≃o Q) (A : MaxSizeAntichain P) :
    (map e A : Set Q) = e '' (A : Set P) := rfl

@[simp, norm_cast, grind =] lemma coe_map_symm (e : P ≃o Q) (B : MaxSizeAntichain Q) :
    ((map e).symm B : Set P) = e ⁻¹' (B : Set Q) := rfl

/-- On a finite type `P` equipped with `≤`, `Order.MaxSizeAntichain P` is finite. -/
instance instFinite [Finite P] : Finite (MaxSizeAntichain P) :=
  Finite.of_injective SetLike.coe SetLike.coe_injective

/-- Every finite type `P` equipped with `≤` possesses at least one maximum-sized antichain. -/
instance instNonempty [Finite P] : Nonempty (MaxSizeAntichain P) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let 𝒜 : Finset (Finset P) :=
    (Finset.univ : Finset P).powerset.filter (fun A ↦ IsAntichain (· ≤ ·) (A : Set P))
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := 𝒜.exists_max_image Finset.card ⟨∅, by simp [𝒜]⟩
  refine ⟨ofIsMaxSizeAntichain (isMaxSizeAntichain_iff_forall_ncard_le.mpr
    ⟨(Finset.mem_filter.mp hA₀_mem).2, fun t ht ↦ ?_⟩)⟩
  rw [Set.ncard_coe_finset, Set.ncard_eq_toFinset_card t t.toFinite]
  exact hA₀_max t.toFinite.toFinset (Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), by simpa using ht⟩)

end LE

section Preorder
variable {P Q : Type*} [Preorder P] [Preorder Q]

/-- Downward domination on `Order.MaxSizeAntichain P` is a preorder when `P` is a preorder. -/
instance instPreorder : Preorder (MaxSizeAntichain P) where
  le := (· ≤ ·)
  le_refl A a ha := ⟨a, ha, le_rfl⟩
  le_trans A B C hAB hBC a ha := by
    obtain ⟨b, hb, hab⟩ := hAB a ha; obtain ⟨c, hc, hbc⟩ := hBC b hb; exact ⟨c, hc, hab.trans hbc⟩

@[simp, grind =] lemma toAntichain_le_toAntichain_iff {A B : MaxSizeAntichain P} :
    A.toAntichain ≤ B.toAntichain ↔ A ≤ B := Iff.rfl

/-- Order isomorphism `Order.MaxSizeAntichain P ≃o Order.MaxSizeAntichain Q` induced by
`e : P ≃o Q`. -/
def mapOrderIso (e : P ≃o Q) : MaxSizeAntichain P ≃o MaxSizeAntichain Q where
  toEquiv := map e
  map_rel_iff' :=
    ⟨fun h a ha ↦ by
      obtain ⟨_, ⟨b, hb, rfl⟩, hab⟩ := h (e a) ⟨a, ha, rfl⟩; exact ⟨b, hb, e.map_rel_iff.mp hab⟩,
     by
      rintro h _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hab⟩ := h a ha; exact ⟨e b, ⟨b, hb, rfl⟩, e.map_rel_iff.mpr hab⟩⟩

@[simp] lemma mapOrderIso_apply (e : P ≃o Q) (A : MaxSizeAntichain P) : mapOrderIso e A = map e A :=
  rfl

@[simp] lemma mapOrderIso_symm_apply (e : P ≃o Q) (B : MaxSizeAntichain Q) :
    (mapOrderIso e).symm B = (map e).symm B := rfl

end Preorder

section PartialOrder
variable {P : Type*} [PartialOrder P]

/-- On any partially ordered set `P`, downward domination on `Order.MaxSizeAntichain P` is a
partial order. -/
instance instPartialOrder : PartialOrder (MaxSizeAntichain P) where
  le_antisymm _ _ hAB hBA := toAntichain_injective (le_antisymm hAB hBA)

/-- Order embedding of `Order.MaxSizeAntichain P` into `Order.Antichain P`. -/
def toAntichainOrderEmbedding : MaxSizeAntichain P ↪o Antichain P where
  toFun := toAntichain
  inj' := toAntichain_injective
  map_rel_iff' := Iff.rfl

end PartialOrder

section WidthAPI
variable {P : Type*} [PartialOrder P] [Fintype P]

/-- Every `A : Order.MaxSizeAntichain P` in a finite partial order has cardinality
`Order.antichainWidth P`. -/
@[simp, grind =] theorem ncard_eq (A : MaxSizeAntichain P) :
    (A : Set P).ncard = antichainWidth P :=
  (isMaxSizeAntichain_iff_ncard_eq_antichainWidth.mp A.isMaxSizeAntichain).2

/-- Constructor for `Order.MaxSizeAntichain P` from `s.ncard = Order.antichainWidth P`. -/
def ofNcardEq {s : Set P} (hs : IsAntichain (· ≤ ·) s) (hcard : s.ncard = antichainWidth P) :
    MaxSizeAntichain P :=
  ofIsMaxSizeAntichain (isMaxSizeAntichain_iff_ncard_eq_antichainWidth.mpr ⟨hs, hcard⟩)

@[simp, norm_cast] lemma coe_ofNcardEq {s : Set P} (hs : IsAntichain (· ≤ ·) s)
    (hcard : s.ncard = antichainWidth P) : (ofNcardEq hs hcard : Set P) = s := rfl

/-! ### Minimum Chain-Partition Transversal and Chainwise Domination Theorems -/

/-- **Chain-Partition Transversal Theorem**: given a chain partition `𝒞` of a finite partial order
`P` with `𝒞.card = Order.antichainWidth P`, every maximum-sized antichain `A` of `P` meets every
chain `C ∈ 𝒞` in a unique element. -/
theorem existsUnique_mem_inter_of_isChainPartition {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartition P 𝒞) (hcard : 𝒞.card = antichainWidth P) (A : MaxSizeAntichain P)
    {C : Finset P} (hC : C ∈ 𝒞) :
    ∃! x : P, x ∈ (A : Set P) ∩ (C : Set P) := by
  classical
  have hfin : (A : Set P).Finite := (A : Set P).toFinite
  let AF : Finset P := hfin.toFinset
  have hAF_card : AF.card = 𝒞.card := by
    rw [← Set.ncard_coe_finset, hfin.coe_toFinset, A.ncard_eq, hcard]
  let pick : {x : P // x ∈ AF} → {D : Finset P // D ∈ 𝒞} := fun x ↦
    ⟨(h𝒞.2.2 x.1).choose, (h𝒞.2.2 x.1).choose_spec.1⟩
  have hpick_mem : ∀ x : {x : P // x ∈ AF}, x.1 ∈ (pick x).1 :=
    fun x ↦ (h𝒞.2.2 x.1).choose_spec.2
  have hinj : Function.Injective pick := fun x y hxy ↦ by
    have hD : (pick x).1 = (pick y).1 := congrArg Subtype.val hxy
    have hxA : x.1 ∈ A := hfin.mem_toFinset.mp x.2
    have hyA : y.1 ∈ A := hfin.mem_toFinset.mp y.2
    rcases ((h𝒞.1 (pick x).1 (pick x).2).2).total (hpick_mem x) (hD.symm ▸ hpick_mem y) with
      hle | hle
    · exact Subtype.ext (A.eq hxA hyA hle)
    · exact Subtype.ext (A.eq hyA hxA hle).symm
  have hbij : Function.Bijective pick := (Fintype.bijective_iff_injective_and_card pick).mpr
    ⟨hinj, by rw [Fintype.card_coe, Fintype.card_coe, hAF_card]⟩
  obtain ⟨⟨a, haAF⟩, ha_eq⟩ := hbij.2 ⟨C, hC⟩
  have hD : (pick ⟨a, haAF⟩).1 = C := congrArg Subtype.val ha_eq
  have haC : a ∈ C := hD ▸ hpick_mem ⟨a, haAF⟩
  have haA : a ∈ A := hfin.mem_toFinset.mp haAF
  exact ⟨a, ⟨haA, haC⟩, fun y ⟨hyA, hyC⟩ ↦
    (((h𝒞.1 C hC).2).total hyC haC).elim (A.eq hyA haA) fun hle ↦ (A.eq haA hyA hle).symm⟩

/-- **Chainwise Domination Characterization**: given a minimum chain partition `𝒞` of a finite
partial order `P` (`𝒞.card = Order.antichainWidth P`), `A ≤ B` holds in `Order.MaxSizeAntichain P`
if and only if `a ≤ b` on every chain `C ∈ 𝒞` for `a ∈ A ∩ C` and `b ∈ B ∩ C`. -/
theorem le_iff_forall_isChainPartition {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartition P 𝒞) (hcard : 𝒞.card = antichainWidth P)
    {A B : MaxSizeAntichain P} :
    A ≤ B ↔ ∀ C ∈ 𝒞, ∀ a ∈ (A : Set P) ∩ (C : Set P), ∀ b ∈ (B : Set P) ∩ (C : Set P), a ≤ b := by
  refine ⟨fun hAB C hC a ⟨haA, haC⟩ b ⟨hbB, hbC⟩ ↦ ?_, fun h a haA ↦ ?_⟩
  · obtain ⟨y, hyB, hay⟩ := hAB a haA
    by_contra hnab
    have hba : b ≤ a := (((h𝒞.1 C hC).2).total haC hbC).resolve_left hnab
    exact B.isAntichain.not_lt hbB hyB ((lt_of_le_not_ge hba hnab).trans_le hay)
  · obtain ⟨C, hC, haC⟩ := h𝒞.2.2 a
    obtain ⟨b, ⟨hbB, hbC⟩, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
    exact ⟨b, hbB, h C hC a ⟨haA, haC⟩ b ⟨hbB, hbC⟩⟩

end WidthAPI

/-! ### Dilworth–Freese Bounded Distributive Lattice on Maximum-Sized Antichains -/

section DistribLattice
variable {P : Type*} [PartialOrder P]

private lemma eq_of_mem_antichain_chain {C : Set P} (hC : IsChain (· ≤ ·) C) {A : Set P}
    (hA : IsAntichain (· ≤ ·) A) {x y : P} (hx : x ∈ A ∩ C) (hy : y ∈ A ∩ C) : x = y :=
  (hC.total hx.2 hy.2).elim (hA.eq hx.1 hy.1) fun hle ↦ (hA.eq hy.1 hx.1 hle).symm

private lemma maximal_union_le_case {C : Set P} (hC : IsChain (· ≤ ·) C)
    {A B : MaxSizeAntichain P} {a b : P} (ha : a ∈ (A : Set P) ∩ C) (hb : b ∈ (B : Set P) ∩ C)
    (hab : a ≤ b) (x : P) :
    x ∈ {z : P | Maximal (· ∈ (A : Set P) ∪ B) z} ∩ C ↔ x = b := by
  refine ⟨fun ⟨hxmax, hxC⟩ ↦ ?_, fun hxb ↦ ?_⟩
  · rcases hxmax.prop with hxA | hxB
    · have hxa : x = a := eq_of_mem_antichain_chain hC A.isAntichain ⟨hxA, hxC⟩ ha
      subst hxa; exact le_antisymm hab (hxmax.le_of_ge (Or.inr hb.1) hab)
    · exact eq_of_mem_antichain_chain hC B.isAntichain ⟨hxB, hxC⟩ hb
  · subst hxb
    refine ⟨⟨Or.inr hb.1, fun z hz hbz ↦ ?_⟩, hb.2⟩
    by_contra hzb
    have hlt : x < z := lt_of_le_not_ge hbz hzb
    exact hz.elim (fun hzA ↦ A.isAntichain.not_lt ha.1 hzA (hab.trans_lt hlt))
      (fun hzB ↦ B.isAntichain.not_lt hb.1 hzB hlt)

private lemma maximal_union_unique_on_chain {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartition P 𝒞) {A B : MaxSizeAntichain P} {C : Finset P} (hC : C ∈ 𝒞)
    {a b : P} (ha : a ∈ (A : Set P) ∩ (C : Set P)) (hb : b ∈ (B : Set P) ∩ (C : Set P)) :
    ∃ u : P, (∀ z : P, u ≤ z ↔ a ≤ z ∧ b ≤ z) ∧
      ∀ x : P, x ∈ {z : P | Maximal (· ∈ (A : Set P) ∪ B) z} ∩ (C : Set P) ↔ x = u := by
  rcases ((h𝒞.1 C hC).2).total ha.2 hb.2 with hab | hba
  · exact ⟨b, fun z ↦ ⟨fun h ↦ ⟨hab.trans h, h⟩, fun h ↦ h.2⟩,
      maximal_union_le_case (h𝒞.1 C hC).2 ha hb hab⟩
  · refine ⟨a, fun z ↦ ⟨fun h ↦ ⟨h, hba.trans h⟩, fun h ↦ h.1⟩, fun x ↦ ?_⟩
    simpa only [Set.union_comm (A : Set P) (B : Set P)] using
      maximal_union_le_case (h𝒞.1 C hC).2 hb ha hba x

private lemma minimal_union_le_case {C : Set P} (hC : IsChain (· ≤ ·) C)
    {A B : MaxSizeAntichain P} {a b : P} (ha : a ∈ (A : Set P) ∩ C) (hb : b ∈ (B : Set P) ∩ C)
    (hab : a ≤ b) (x : P) :
    x ∈ {z : P | Minimal (· ∈ (A : Set P) ∪ B) z} ∩ C ↔ x = a := by
  refine ⟨fun ⟨hxmin, hxC⟩ ↦ ?_, fun hxa ↦ ?_⟩
  · rcases hxmin.prop with hxA | hxB
    · exact eq_of_mem_antichain_chain hC A.isAntichain ⟨hxA, hxC⟩ ha
    · have hxb : x = b := eq_of_mem_antichain_chain hC B.isAntichain ⟨hxB, hxC⟩ hb
      subst hxb; exact le_antisymm (hxmin.le_of_le (Or.inl ha.1) hab) hab
  · subst hxa
    refine ⟨⟨Or.inl ha.1, fun z hz hza ↦ ?_⟩, ha.2⟩
    by_contra haz
    have hlt : z < x := lt_of_le_not_ge hza haz
    exact hz.elim (fun hzA ↦ A.isAntichain.not_lt hzA ha.1 hlt)
      (fun hzB ↦ B.isAntichain.not_lt hzB hb.1 (hlt.trans_le hab))

private lemma minimal_union_unique_on_chain {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartition P 𝒞) {A B : MaxSizeAntichain P} {C : Finset P} (hC : C ∈ 𝒞)
    {a b : P} (ha : a ∈ (A : Set P) ∩ (C : Set P)) (hb : b ∈ (B : Set P) ∩ (C : Set P)) :
    ∃ l : P, (∀ z : P, z ≤ l ↔ z ≤ a ∧ z ≤ b) ∧
      ∀ x : P, x ∈ {z : P | Minimal (· ∈ (A : Set P) ∪ B) z} ∩ (C : Set P) ↔ x = l := by
  rcases ((h𝒞.1 C hC).2).total ha.2 hb.2 with hab | hba
  · exact ⟨a, fun z ↦ ⟨fun h ↦ ⟨h, h.trans hab⟩, fun h ↦ h.1⟩,
      minimal_union_le_case (h𝒞.1 C hC).2 ha hb hab⟩
  · refine ⟨b, fun z ↦ ⟨fun h ↦ ⟨h.trans hba, h⟩, fun h ↦ h.2⟩, fun x ↦ ?_⟩
    simpa only [Set.union_comm (A : Set P) (B : Set P)] using
      minimal_union_le_case (h𝒞.1 C hC).2 hb ha hba x

section FinitePoset
variable [Finite P]

private lemma ncard_eq_of_unique_transversal {𝒞 : Finset (Finset P)}
    (h𝒞 : IsChainPartition P 𝒞) {S : Set P}
    (huniq : ∀ C ∈ 𝒞, ∃! x : P, x ∈ S ∩ (C : Set P)) : S.ncard = 𝒞.card := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let pick : {C : Finset P // C ∈ 𝒞} → S := fun C ↦
    ⟨(huniq C.1 C.2).choose, (huniq C.1 C.2).choose_spec.1.1⟩
  have hbij : Function.Bijective pick :=
    ⟨fun C₁ C₂ heq ↦ by
      by_contra hne
      have hx₁ : (pick C₁).1 ∈ C₁.1 := (huniq C₁.1 C₁.2).choose_spec.1.2
      have hx₂ : (pick C₁).1 ∈ C₂.1 :=
        (congrArg Subtype.val heq) ▸ (huniq C₂.1 C₂.2).choose_spec.1.2
      exact Finset.disjoint_left.mp (h𝒞.2.1 C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr hne)) hx₁ hx₂,
     fun ⟨x, hxS⟩ ↦ by
      obtain ⟨C, hC, hxC⟩ := h𝒞.2.2 x
      exact ⟨⟨C, hC⟩, Subtype.ext ((huniq C hC).choose_spec.2 x ⟨hxS, hxC⟩).symm⟩⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr (Equiv.ofBijective pick hbij).symm,
    Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **Dilworth (1960)**: for any `A, B : Order.MaxSizeAntichain P` in a finite partial order `P`,
`{x : P | Maximal (· ∈ (A : Set P) ∪ B) x}` is a maximum-sized antichain. -/
theorem isMaxSizeAntichain_maximal_union (A B : MaxSizeAntichain P) :
    IsMaxSizeAntichain P {x : P | Maximal (· ∈ (A : Set P) ∪ B) x} := by
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_chain_partition_card_eq_antichainWidth P
  rw [isMaxSizeAntichain_iff_ncard_eq_antichainWidth, ← hcard]
  refine ⟨setOfPred_maximal_antichain _, ncard_eq_of_unique_transversal h𝒞 fun C hC ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hC
  obtain ⟨b, hb, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
  obtain ⟨u, -, hu⟩ := maximal_union_unique_on_chain h𝒞 hC ha hb
  exact ⟨u, (hu u).mpr rfl, fun x hx ↦ (hu x).mp hx⟩

/-- **Dilworth (1960)**: for any `A, B : Order.MaxSizeAntichain P` in a finite partial order `P`,
`{x : P | Minimal (· ∈ (A : Set P) ∪ B) x}` is a maximum-sized antichain. -/
theorem isMaxSizeAntichain_minimal_union (A B : MaxSizeAntichain P) :
    IsMaxSizeAntichain P {x : P | Minimal (· ∈ (A : Set P) ∪ B) x} := by
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_chain_partition_card_eq_antichainWidth P
  rw [isMaxSizeAntichain_iff_ncard_eq_antichainWidth, ← hcard]
  refine ⟨setOfPred_minimal_antichain _, ncard_eq_of_unique_transversal h𝒞 fun C hC ↦ ?_⟩
  obtain ⟨a, ha, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hC
  obtain ⟨b, hb, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
  obtain ⟨l, -, hl⟩ := minimal_union_unique_on_chain h𝒞 hC ha hb
  exact ⟨l, (hl l).mpr rfl, fun x hx ↦ (hl x).mp hx⟩

/-- Binary join `A ⊔ B` on `Order.MaxSizeAntichain P` given by `Maximal(A ∪ B)`. -/
instance instMax : Max (MaxSizeAntichain P) where
  max A B := ofIsMaxSizeAntichain (isMaxSizeAntichain_maximal_union A B)

/-- Binary meet `A ⊓ B` on `Order.MaxSizeAntichain P` given by `Minimal(A ∪ B)`. -/
instance instMin : Min (MaxSizeAntichain P) where
  min A B := ofIsMaxSizeAntichain (isMaxSizeAntichain_minimal_union A B)

@[simp, norm_cast, grind =] theorem coe_sup (A B : MaxSizeAntichain P) :
    ((A ⊔ B : MaxSizeAntichain P) : Set P) = {x : P | Maximal (· ∈ (A : Set P) ∪ B) x} := rfl

@[simp, norm_cast, grind =] theorem coe_inf (A B : MaxSizeAntichain P) :
    ((A ⊓ B : MaxSizeAntichain P) : Set P) = {x : P | Minimal (· ∈ (A : Set P) ∪ B) x} := rfl

@[simp, grind =] lemma mem_sup_iff {A B : MaxSizeAntichain P} {x : P} :
    x ∈ A ⊔ B ↔ Maximal (· ∈ (A : Set P) ∪ B) x := Iff.rfl

@[simp, grind =] lemma mem_inf_iff {A B : MaxSizeAntichain P} {x : P} :
    x ∈ A ⊓ B ↔ Minimal (· ∈ (A : Set P) ∪ B) x := Iff.rfl

/-- `Order.MaxSizeAntichain.toAntichain` commutes with binary joins `⊔`. -/
@[simp] theorem toAntichain_sup (A B : MaxSizeAntichain P) :
    (A ⊔ B).toAntichain = A.toAntichain ⊔ B.toAntichain := rfl

private lemma sup_le_iff_aux (A B D : MaxSizeAntichain P) : A ⊔ B ≤ D ↔ A ≤ D ∧ B ≤ D := by
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_chain_partition_card_eq_antichainWidth P
  simp only [le_iff_forall_isChainPartition h𝒞 hcard]
  refine ⟨fun h ↦ ⟨fun C hC a ha d hd ↦ ?_, fun C hC b hb d hd ↦ ?_⟩,
    fun ⟨hAD, hBD⟩ C hC u hu d hd ↦ ?_⟩
  · obtain ⟨b, hb, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
    obtain ⟨u, hu_le, hu⟩ := maximal_union_unique_on_chain h𝒞 hC ha hb
    exact ((hu_le d).mp (h C hC u ((hu u).mpr rfl) d hd)).1
  · obtain ⟨a, ha, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hC
    obtain ⟨u, hu_le, hu⟩ := maximal_union_unique_on_chain h𝒞 hC ha hb
    exact ((hu_le d).mp (h C hC u ((hu u).mpr rfl) d hd)).2
  · obtain ⟨a, ha, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hC
    obtain ⟨b, hb, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
    obtain ⟨u', hu'_le, hu'⟩ := maximal_union_unique_on_chain h𝒞 hC ha hb
    exact ((hu' u).mp hu) ▸ (hu'_le d).mpr ⟨hAD C hC a ha d hd, hBD C hC b hb d hd⟩

private lemma le_inf_iff_aux (D A B : MaxSizeAntichain P) : D ≤ A ⊓ B ↔ D ≤ A ∧ D ≤ B := by
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨𝒞, hcard, h𝒞⟩ := exists_chain_partition_card_eq_antichainWidth P
  simp only [le_iff_forall_isChainPartition h𝒞 hcard]
  refine ⟨fun h ↦ ⟨fun C hC d hd a ha ↦ ?_, fun C hC d hd b hb ↦ ?_⟩,
    fun ⟨hDA, hDB⟩ C hC d hd l hl ↦ ?_⟩
  · obtain ⟨b, hb, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
    obtain ⟨l, hl_le, hl⟩ := minimal_union_unique_on_chain h𝒞 hC ha hb
    exact ((hl_le d).mp (h C hC d hd l ((hl l).mpr rfl))).1
  · obtain ⟨a, ha, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hC
    obtain ⟨l, hl_le, hl⟩ := minimal_union_unique_on_chain h𝒞 hC ha hb
    exact ((hl_le d).mp (h C hC d hd l ((hl l).mpr rfl))).2
  · obtain ⟨a, ha, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hC
    obtain ⟨b, hb, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
    obtain ⟨l', hl'_le, hl'⟩ := minimal_union_unique_on_chain h𝒞 hC ha hb
    exact ((hl' l).mp hl) ▸ (hl'_le d).mpr ⟨hDA C hC d hd a ha, hDB C hC d hd b hb⟩

/-- **Dilworth (1960)**: on any finite partially ordered set `P`, `Order.MaxSizeAntichain P` forms a
lattice under downward domination, with `A ⊔ B = Maximal(A ∪ B)` and `A ⊓ B = Minimal(A ∪ B)`. -/
instance instLattice : Lattice (MaxSizeAntichain P) where
  sup := (· ⊔ ·)
  le_sup_left A B := by exact ((sup_le_iff_aux A B (A ⊔ B)).mp le_rfl).1
  le_sup_right A B := by exact ((sup_le_iff_aux A B (A ⊔ B)).mp le_rfl).2
  sup_le A B D hAD hBD := by exact (sup_le_iff_aux A B D).mpr ⟨hAD, hBD⟩
  inf := (· ⊓ ·)
  inf_le_left A B := by exact ((le_inf_iff_aux (A ⊓ B) A B).mp le_rfl).1
  inf_le_right A B := by exact ((le_inf_iff_aux (A ⊓ B) A B).mp le_rfl).2
  le_inf D A B hDA hDB := by exact (le_inf_iff_aux D A B).mpr ⟨hDA, hDB⟩

/-- **Dilworth–Freese Theorem** (Dilworth 1960; Freese 1974): for every finite partially ordered set
`P`, `Order.MaxSizeAntichain P` is a distributive lattice. -/
instance instDistribLattice : DistribLattice (MaxSizeAntichain P) where
  le_sup_inf A B D := by
    let _ : Fintype P := Fintype.ofFinite P
    obtain ⟨𝒞, hcard, h𝒞⟩ := exists_chain_partition_card_eq_antichainWidth P
    rw [le_iff_forall_isChainPartition h𝒞 hcard]
    intro C hC x hx y hy
    obtain ⟨a, ha, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hC
    obtain ⟨b, hb, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hC
    obtain ⟨d, hd, -⟩ := existsUnique_mem_inter_of_isChainPartition h𝒞 hcard D hC
    obtain ⟨uAB, huAB_le, huAB⟩ := maximal_union_unique_on_chain h𝒞 hC ha hb
    obtain ⟨uAD, huAD_le, huAD⟩ := maximal_union_unique_on_chain h𝒞 hC ha hd
    obtain ⟨lBD, hlBD_le, hlBD⟩ := minimal_union_unique_on_chain h𝒞 hC hb hd
    obtain ⟨x', hx'_le, hx'⟩ := minimal_union_unique_on_chain (A := A ⊔ B) (B := A ⊔ D) h𝒞 hC
      ((huAB uAB).mpr rfl) ((huAD uAD).mpr rfl)
    obtain ⟨y', hy'_le, hy'⟩ := maximal_union_unique_on_chain (A := A) (B := B ⊓ D) h𝒞 hC
      ha ((hlBD lBD).mpr rfl)
    rw [(hx' x).mp hx, (hy' y).mp hy]
    have hx'_and := (hx'_le x').mp le_rfl; have hy'_and := (hy'_le y').mp le_rfl
    rcases ((h𝒞.1 C hC).2).total hb.2 hd.2 with hbd | hdb
    · exact hx'_and.1.trans ((huAB_le y').mpr ⟨hy'_and.1,
        ((hlBD_le b).mpr ⟨le_rfl, hbd⟩).trans hy'_and.2⟩)
    · exact hx'_and.2.trans ((huAD_le y').mpr ⟨hy'_and.1,
        ((hlBD_le d).mpr ⟨hdb, le_rfl⟩).trans hy'_and.2⟩)

/-- Every finite partially ordered set `P` equips `Order.MaxSizeAntichain P` with a bounded order
structure. -/
noncomputable instance instBoundedOrder : BoundedOrder (MaxSizeAntichain P) where
  top :=
    let _ : Fintype (MaxSizeAntichain P) := Fintype.ofFinite (MaxSizeAntichain P)
    Finset.univ.sup' Finset.univ_nonempty id
  le_top A := by
    let _ : Fintype (MaxSizeAntichain P) := Fintype.ofFinite (MaxSizeAntichain P)
    exact Finset.le_sup' id (Finset.mem_univ A)
  bot :=
    let _ : Fintype (MaxSizeAntichain P) := Fintype.ofFinite (MaxSizeAntichain P)
    Finset.univ.inf' Finset.univ_nonempty id
  bot_le A := by
    let _ : Fintype (MaxSizeAntichain P) := Fintype.ofFinite (MaxSizeAntichain P)
    exact Finset.inf'_le id (Finset.mem_univ A)

end FinitePoset
end DistribLattice
end MaxSizeAntichain

/-! ### Koh's (1983) Chain-Decomposition Representation Theorem -/

/-- **Koh's (1983) Augmented Chain-Sum Carrier**: given a finite family `𝒞 : Finset (Finset P)` of
finite subsets of `P`, `Order.KohPoset 𝒞` is `Σ C : 𝒞, Option {x : P // x ∈ C.1}`, adjoining a
fresh bottom element `none` (`0_C`) below each block `C ∈ 𝒞`. -/
def KohPoset {P : Type*} (𝒞 : Finset (Finset P)) : Type _ :=
  Σ C : 𝒞, Option {x : P // x ∈ C.1}

namespace KohPoset

/-- Fiberwise constructor `Order.KohPoset.mk C u : Order.KohPoset 𝒞`. -/
def mk {P : Type*} {𝒞 : Finset (Finset P)} (C : 𝒞) (u : Option {x : P // x ∈ C.1}) :
    KohPoset 𝒞 := ⟨C, u⟩

@[simp] lemma mk_inj {P : Type*} {𝒞 : Finset (Finset P)} {C : 𝒞}
    {u v : Option {x : P // x ∈ C.1}} : mk C u = mk C v ↔ u = v :=
  Sigma.mk.inj_iff.trans ⟨fun h ↦ eq_of_heq h.2, fun h ↦ ⟨rfl, heq_of_eq h⟩⟩

/-- Canonical `Fintype` instance on `Order.KohPoset 𝒞`. -/
noncomputable instance instFintype {P : Type*} (𝒞 : Finset (Finset P)) :
    Fintype (KohPoset 𝒞) := by
  classical exact inferInstanceAs (Fintype (Σ C : 𝒞, Option {x : P // x ∈ C.1}))

/-- Canonical `Finite` instance on `Order.KohPoset 𝒞`. -/
instance instFinite {P : Type*} (𝒞 : Finset (Finset P)) : Finite (KohPoset 𝒞) := inferInstance

section PartialOrder
variable {P : Type*} [PartialOrder P] {𝒞 : Finset (Finset P)}

/-- Explicit order relation on `Order.KohPoset 𝒞` (Koh 1983): chain order within each fiber
`C₁ = C₂` (with `none` at the bottom) and intermediate-witness strict order across distinct fibers
`C₁ ≠ C₂`. -/
def le (a b : KohPoset 𝒞) : Prop :=
  (a.1 = b.1 ∧ match a.2, b.2 with
    | none, _ => True | some _, none => False | some x, some y => x.1 ≤ y.1) ∨
  (a.1 ≠ b.1 ∧ ∃ y, b.2 = some y ∧ ∃ p : {z : P // z ∈ a.1.1},
    (match a.2 with | none => True | some x => x.1 < p.1) ∧ p.1 < y.1)

/-- Definitional characterization of `Order.KohPoset.le`. -/
theorem le_def (a b : KohPoset 𝒞) : KohPoset.le a b ↔
    (a.1 = b.1 ∧ match a.2, b.2 with
      | none, _ => True | some _, none => False | some x, some y => x.1 ≤ y.1) ∨
    (a.1 ≠ b.1 ∧ ∃ y, b.2 = some y ∧ ∃ p : {z : P // z ∈ a.1.1},
      (match a.2 with | none => True | some x => x.1 < p.1) ∧ p.1 < y.1) := Iff.rfl

/-- Explicit `PartialOrder` structure on `Order.KohPoset 𝒞` (Koh 1983). -/
instance instPartialOrder : PartialOrder (KohPoset 𝒞) where
  le := KohPoset.le
  le_refl := fun ⟨_, u⟩ ↦ Or.inl ⟨rfl, by cases u <;> [trivial; exact le_rfl]⟩
  le_trans := fun ⟨C₁, u⟩ ⟨C₂, v⟩ ⟨C₃, w⟩ hab hbc ↦ by
    change KohPoset.le _ _ at hab hbc ⊢; dsimp only [KohPoset.le] at hab hbc ⊢
    rcases hab with ⟨h12, huv⟩ | ⟨hne12, y, rfl, p₁, hup₁, hp₁y⟩
    · subst h12
      rcases hbc with ⟨h23, hvw⟩ | ⟨hne23, z, rfl, p₂, hvp₂, hp₂z⟩
      · subst h23; refine Or.inl ⟨rfl, ?_⟩
        rcases u with _ | x; · trivial
        rcases v with _ | y; · exact huv.elim
        rcases w with _ | z; · exact hvw.elim
        exact le_trans huv hvw
      · refine Or.inr ⟨hne23, z, rfl, p₂, ?_, hp₂z⟩
        rcases u with _ | x; · trivial
        rcases v with _ | y; · exact huv.elim
        exact lt_of_le_of_lt huv hvp₂
    · rcases hbc with ⟨h23, hvw⟩ | ⟨_, z, rfl, p₂, hyp₂, hp₂z⟩
      · subst h23
        rcases w with _ | z; · exact hvw.elim
        exact Or.inr ⟨hne12, z, rfl, p₁, hup₁, lt_of_lt_of_le hp₁y hvw⟩
      · have hp₁z : p₁.1 < z.1 := lt_trans hp₁y (lt_trans hyp₂ hp₂z)
        by_cases h13 : C₁ = C₃
        · subst h13; refine Or.inl ⟨rfl, ?_⟩
          cases u <;> [trivial; exact le_of_lt (lt_trans hup₁ hp₁z)]
        · exact Or.inr ⟨h13, z, rfl, p₁, hup₁, hp₁z⟩
  le_antisymm := fun ⟨C₁, u⟩ ⟨C₂, v⟩ hab hba ↦ by
    change KohPoset.le _ _ at hab hba; dsimp only [KohPoset.le] at hab hba
    rcases hab with ⟨h12, huv⟩ | ⟨hne12, y, rfl, p₁, hup₁, hp₁y⟩
    · subst h12
      rcases hba with ⟨_, hvu⟩ | ⟨hne, -⟩
      · rcases u with _ | x <;> rcases v with _ | y
        · rfl
        · exact hvu.elim
        · exact huv.elim
        · exact congrArg (mk C₁) (congrArg some (Subtype.ext (le_antisymm huv hvu)))
      · exact (hne rfl).elim
    · rcases hba with ⟨h21, -⟩ | ⟨_, x, rfl, p₂, hyp₂, hp₂x⟩
      · exact (hne12 h21.symm).elim
      · exact (lt_irrefl x.1 (lt_trans (lt_trans hup₁ hp₁y) (lt_trans hyp₂ hp₂x))).elim

@[simp, grind =] lemma le_iff {a b : KohPoset 𝒞} : a ≤ b ↔
    (a.1 = b.1 ∧ match a.2, b.2 with
      | none, _ => True | some _, none => False | some x, some y => x.1 ≤ y.1) ∨
    (a.1 ≠ b.1 ∧ ∃ y, b.2 = some y ∧ ∃ p : {z : P // z ∈ a.1.1},
      (match a.2 with | none => True | some x => x.1 < p.1) ∧ p.1 < y.1) := Iff.rfl

/-- The adjoined bottom element `none` on chain `C` lies below every element of fiber `C`. -/
lemma mk_none_le (C : 𝒞) (v : Option {x : P // x ∈ C.1}) : mk C none ≤ mk C v :=
  Or.inl ⟨rfl, trivial⟩

/-- An element of `KohPoset 𝒞` lies below `mk C₂ none` iff it equals `mk C₂ none`. -/
lemma mk_le_none_iff {C₁ C₂ : 𝒞} {u : Option {x : P // x ∈ C₁.1}} :
    mk C₁ u ≤ mk C₂ none ↔ C₁ = C₂ ∧ u = none := by
  rw [le_iff]; dsimp only [mk]
  refine ⟨?_, fun ⟨hC, hu⟩ ↦ by subst hC hu; exact Or.inl ⟨rfl, trivial⟩⟩
  rintro (⟨rfl, huv⟩ | ⟨_, y, hy, _⟩)
  · cases u <;> [exact ⟨rfl, rfl⟩; exact huv.elim]
  · cases hy

/-- Comparison within a single chain fiber `C` of `KohPoset 𝒞` agrees with the order on `P`. -/
lemma mk_some_le_some_iff {C : 𝒞} {x y : {z : P // z ∈ C.1}} :
    mk C (some x) ≤ mk C (some y) ↔ x.1 ≤ y.1 := by
  rw [le_iff]; dsimp only [mk]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.2) (fun h2 ↦ (h2.1 rfl).elim), fun h ↦ Or.inl ⟨rfl, h⟩⟩

end PartialOrder
end KohPoset

section KohRepresentation
variable {P : Type*} [PartialOrder P] {𝒞 : Finset (Finset P)}

private noncomputable def kohFiber (C : 𝒞) : Finset (KohPoset 𝒞) := by
  classical exact Finset.univ.image (KohPoset.mk C)

omit [PartialOrder P] in
private lemma mem_kohFiber_iff {C : 𝒞} {w : KohPoset 𝒞} : w ∈ kohFiber C ↔ w.1 = C := by
  classical
  dsimp only [kohFiber]; rw [Finset.mem_image]
  refine ⟨by rintro ⟨_, -, rfl⟩; rfl, fun h ↦ ?_⟩
  rcases w with ⟨D, u⟩; dsimp only at h; subst h; exact ⟨u, Finset.mem_univ u, rfl⟩

private lemma isChainPartition_kohFibers (h𝒞 : IsChainPartition P 𝒞) :
    (let ℱ : Finset (Finset (KohPoset 𝒞)) := by classical exact Finset.univ.image kohFiber
     ℱ.card = 𝒞.card ∧ IsChainPartition (KohPoset 𝒞) ℱ) := by
  classical
  let ℱ : Finset (Finset (KohPoset 𝒞)) := Finset.univ.image kohFiber
  have hinj : Function.Injective (kohFiber : 𝒞 → Finset (KohPoset 𝒞)) := fun C₁ C₂ h ↦ by
    have hm : KohPoset.mk C₁ none ∈ kohFiber C₂ := h ▸ mem_kohFiber_iff.mpr rfl
    exact mem_kohFiber_iff.mp hm
  refine ⟨by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe],
    fun F hF ↦ ?_, fun F₁ hF₁ F₂ hF₂ hne ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨C, -, rfl⟩ := Finset.mem_image.mp hF
    refine ⟨⟨KohPoset.mk C none, mem_kohFiber_iff.mpr rfl⟩, fun a ha b hb hne ↦ ?_⟩
    have haC : a.1 = C := mem_kohFiber_iff.mp ha; have hbC : b.1 = C := mem_kohFiber_iff.mp hb
    rcases a with ⟨C₁, u⟩; rcases b with ⟨C₂, v⟩
    dsimp only at haC hbC; obtain rfl : C = C₁ := haC.symm; obtain rfl : C = C₂ := hbC.symm
    change KohPoset.mk C u ≤ KohPoset.mk C v ∨ KohPoset.mk C v ≤ KohPoset.mk C u
    rcases u with _ | x <;> rcases v with _ | y
    · exact (hne rfl).elim
    · exact Or.inl (KohPoset.mk_none_le C (some y))
    · exact Or.inr (KohPoset.mk_none_le C (some x))
    · have hxy : x.1 ≠ y.1 := fun h ↦ hne (congrArg (KohPoset.mk C ∘ some) (Subtype.ext h))
      exact ((h𝒞.1 C.1 C.2).2 x.2 y.2 hxy).imp
        KohPoset.mk_some_le_some_iff.mpr KohPoset.mk_some_le_some_iff.mpr
  · obtain ⟨C₁, -, rfl⟩ := Finset.mem_image.mp hF₁
    obtain ⟨C₂, -, rfl⟩ := Finset.mem_image.mp hF₂
    exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦
      hne (by rw [(mem_kohFiber_iff.mp hw₁).symm.trans (mem_kohFiber_iff.mp hw₂)])
  · exact ⟨kohFiber w.1, Finset.mem_image_of_mem _ (Finset.mem_univ w.1), mem_kohFiber_iff.mpr rfl⟩

/-- **Width of Koh's Poset**: for any chain partition `𝒞` of a partial order `P`,
`Order.antichainWidth (Order.KohPoset 𝒞) = 𝒞.card`. -/
theorem antichainWidth_kohPoset (h𝒞 : IsChainPartition P 𝒞) :
    antichainWidth (KohPoset 𝒞) = 𝒞.card := by
  classical
  obtain ⟨hℱ_card, hℱ_part⟩ := isChainPartition_kohFibers h𝒞
  refine le_antisymm (hℱ_card ▸ antichainWidth_le_card_of_isChainCover hℱ_part.isChainCover) ?_
  let f : 𝒞 → KohPoset 𝒞 := fun C ↦ KohPoset.mk C none
  have hinj : Function.Injective f := fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1
  let B : Finset (KohPoset 𝒞) := Finset.univ.image f
  have hB_anti : IsAntichain (· ≤ ·) (B : Set (KohPoset 𝒞)) := by
    intro a ha b hb hne hle
    obtain ⟨C₁, -, rfl⟩ := Finset.mem_image.mp ha; obtain ⟨C₂, -, rfl⟩ := Finset.mem_image.mp hb
    exact hne (congrArg f (KohPoset.mk_le_none_iff.mp hle).1)
  calc 𝒞.card = B.card := by
        rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
    _ ≤ antichainWidth (KohPoset 𝒞) := card_le_antichainWidth hB_anti

private lemma existsUnique_kohSection_of_maxSizeAntichain (h𝒞 : IsChainPartition P 𝒞)
    (A : MaxSizeAntichain (KohPoset 𝒞)) (C : 𝒞) :
    ∃! u : Option {x : P // x ∈ C.1}, KohPoset.mk C u ∈ A := by
  classical
  obtain ⟨hℱ_card, hℱ_part⟩ := isChainPartition_kohFibers h𝒞
  have hcard := hℱ_card.trans (antichainWidth_kohPoset h𝒞).symm
  obtain ⟨w, ⟨hwA, hwF⟩, huniq⟩ := MaxSizeAntichain.existsUnique_mem_inter_of_isChainPartition
    hℱ_part hcard A (Finset.mem_image_of_mem _ (Finset.mem_univ C))
  have hwC : w.1 = C := mem_kohFiber_iff.mp hwF
  rcases w with ⟨D, u₀⟩; dsimp only at hwC; subst hwC
  exact ⟨u₀, hwA, fun u huA ↦ KohPoset.mk_inj.mp (huniq (KohPoset.mk D u) ⟨huA,
    mem_kohFiber_iff.mpr rfl⟩)⟩

private lemma le_fiber_of_le_mem_maxSizeAntichain (h𝒞 : IsChainPartition P 𝒞)
    {A : MaxSizeAntichain (KohPoset 𝒞)} {C : 𝒞} {p : {x : P // x ∈ C.1}}
    {u : Option {x : P // x ∈ C.1}} (huA : KohPoset.mk C u ∈ A)
    {a : KohPoset 𝒞} (haA : a ∈ A) (hpa : KohPoset.mk C (some p) ≤ a) :
    KohPoset.mk C (some p) ≤ KohPoset.mk C u := by
  by_contra hnle
  have hne : KohPoset.mk C u ≠ KohPoset.mk C (some p) := fun h ↦ hnle h.ge
  have htot : KohPoset.mk C u ≤ KohPoset.mk C (some p) := by
    rcases u with _ | z
    · exact KohPoset.mk_none_le C _
    · have hz_ne : z.1 ≠ p.1 := fun h ↦ hne (congrArg (KohPoset.mk C ∘ some) (Subtype.ext h))
      exact KohPoset.mk_some_le_some_iff.mpr (((h𝒞.1 C.1 C.2).2 z.2 p.2 hz_ne).resolve_right
        fun hpz ↦ hnle (KohPoset.mk_some_le_some_iff.mpr hpz))
  exact A.isAntichain.not_lt huA haA ((lt_of_le_of_ne htot hne).trans_le hpa)

/-- Fiberwise section of `Order.KohPoset 𝒞` attached to a lower set `I : LowerSet P` under a chain
partition `h𝒞`, picking `some (max (I ∩ C))` when `(I ∩ C).Nonempty` and `none` otherwise. -/
noncomputable def KohPoset.sectionOfLowerSet (h𝒞 : IsChainPartition P 𝒞) (I : LowerSet P)
    (C : 𝒞) : Option {x : P // x ∈ C.1} := by
  classical
  by_cases hne : ((I : Set P) ∩ (C.1 : Set P)).Nonempty
  · let hmax := IsChain.exists_isGreatest ((h𝒞.1 C.1 C.2).2.mono Set.inter_subset_right)
      (C.1.finite_toSet.subset Set.inter_subset_right) hne
    exact some ⟨hmax.choose, hmax.choose_spec.1.2⟩
  · exact none

private lemma mem_iff_le_sectionOfLowerSet (h𝒞 : IsChainPartition P 𝒞) (I : LowerSet P) (C : 𝒞)
    (p : {x : P // x ∈ C.1}) :
    p.1 ∈ I ↔ KohPoset.mk C (some p) ≤ KohPoset.mk C (KohPoset.sectionOfLowerSet h𝒞 I C) := by
  classical
  dsimp only [KohPoset.sectionOfLowerSet]; split_ifs with hne
  · set hmax := IsChain.exists_isGreatest ((h𝒞.1 C.1 C.2).2.mono Set.inter_subset_right)
      (C.1.finite_toSet.subset Set.inter_subset_right) hne
    rw [KohPoset.mk_some_le_some_iff]
    exact ⟨fun hpI ↦ hmax.choose_spec.2 ⟨hpI, p.2⟩, fun hle ↦ I.lower hle hmax.choose_spec.1.1⟩
  · simp only [KohPoset.mk_le_none_iff, reduceCtorEq, and_false, iff_false]
    exact fun hpI ↦ hne ⟨p.1, hpI, p.2⟩

/-- Maximum-sized antichain of `Order.KohPoset 𝒞` attached to `I : LowerSet P`. -/
noncomputable def KohPoset.ofLowerSet (h𝒞 : IsChainPartition P 𝒞) (I : LowerSet P) :
    MaxSizeAntichain (KohPoset 𝒞) :=
  MaxSizeAntichain.ofIsMaxSizeAntichain
    (s := Set.range (fun C : 𝒞 ↦ KohPoset.mk C (KohPoset.sectionOfLowerSet h𝒞 I C))) <| by
    rw [isMaxSizeAntichain_iff_ncard_eq_antichainWidth, antichainWidth_kohPoset h𝒞]
    have hinj : Function.Injective
        (fun C : 𝒞 ↦ KohPoset.mk C (KohPoset.sectionOfLowerSet h𝒞 I C)) :=
      fun _ _ h ↦ (Sigma.mk.inj_iff.mp h).1
    refine ⟨?_, by
      rw [Set.ncard_range_of_injective hinj, Nat.card_eq_fintype_card, Fintype.card_coe]⟩
    rintro _ ⟨C₁, rfl⟩ _ ⟨C₂, rfl⟩ hne hle
    have hCne : C₁ ≠ C₂ := fun h ↦ hne (h ▸ rfl)
    have hle' := KohPoset.le_iff.mp hle; dsimp only [KohPoset.mk] at hle'
    rcases hle' with ⟨hCeq, -⟩ | ⟨_, y, hy, p, hup, hpy⟩
    · exact hCne hCeq
    · have hyI : y.1 ∈ I := by rw [mem_iff_le_sectionOfLowerSet h𝒞 I C₂ y, hy]
      have hple := (mem_iff_le_sectionOfLowerSet h𝒞 I C₁ p).mp (I.lower hpy.le hyI)
      rcases hsec : KohPoset.sectionOfLowerSet h𝒞 I C₁ with _ | x
      · rw [hsec] at hple; cases (KohPoset.mk_le_none_iff.mp hple).2
      · rw [hsec, KohPoset.mk_some_le_some_iff] at hple; rw [hsec] at hup
        exact not_lt_of_ge hple hup

/-- Lower set of `P` reconstructed from a maximum-sized antichain `A` of `Order.KohPoset 𝒞`,
consisting of all `x : P` whose fiber copy lies in `lowerClosure A`. -/
def KohPoset.toLowerSet (h𝒞 : IsChainPartition P 𝒞) (A : MaxSizeAntichain (KohPoset 𝒞)) :
    LowerSet P where
  carrier := {x : P | ∃ (C : 𝒞) (hx : x ∈ C.1),
    KohPoset.mk C (some ⟨x, hx⟩) ∈ lowerClosure (A : Set (KohPoset 𝒞))}
  lower' := by
    rintro x y hyx ⟨C₂, hx, a, haA, hxa⟩
    obtain ⟨C₁, hC₁, hy⟩ := h𝒞.2.2 y; let C₁' : 𝒞 := ⟨C₁, hC₁⟩
    by_cases hCeq : C₁' = C₂
    · subst hCeq; exact ⟨C₁', hy, a, haA, (KohPoset.mk_some_le_some_iff.mpr hyx).trans hxa⟩
    · obtain ⟨u₂, hu₂A, -⟩ := existsUnique_kohSection_of_maxSizeAntichain h𝒞 A C₂
      have hx_le_u₂ := le_fiber_of_le_mem_maxSizeAntichain h𝒞 hu₂A haA hxa
      rcases u₂ with _ | z; · cases (KohPoset.mk_le_none_iff.mp hx_le_u₂).2
      have hxz : x ≤ z.1 := KohPoset.mk_some_le_some_iff.mp hx_le_u₂
      have hyz_ne : y ≠ z.1 := fun h ↦
        Finset.disjoint_left.mp (h𝒞.2.1 hC₁ C₂.2 (Subtype.coe_ne_coe.mpr hCeq)) hy (h ▸ z.2)
      have hyz_lt : y < z.1 := lt_of_le_of_ne (hyx.trans hxz) hyz_ne
      obtain ⟨u₁, hu₁A, -⟩ := existsUnique_kohSection_of_maxSizeAntichain h𝒞 A C₁'
      have hnot_le : ¬ (KohPoset.mk C₁' u₁ ≤ KohPoset.mk C₂ (some z)) := fun hrel ↦
        hCeq (Sigma.mk.inj_iff.mp (A.eq hu₁A hu₂A hrel)).1
      rcases u₁ with _ | w
      · exact (hnot_le (Or.inr ⟨hCeq, z, rfl, ⟨y, hy⟩, trivial, hyz_lt⟩)).elim
      · have hyw : y ≤ w.1 := by
          by_contra hnyw
          have hwy_lt : w.1 < y := lt_of_le_not_ge
            (((h𝒞.1 C₁ hC₁).2.total hy w.2).resolve_left hnyw) hnyw
          exact hnot_le (Or.inr ⟨hCeq, z, rfl, ⟨y, hy⟩, hwy_lt, hyz_lt⟩)
        exact ⟨C₁', hy, KohPoset.mk C₁' (some w), hu₁A, KohPoset.mk_some_le_some_iff.mpr hyw⟩

private lemma mem_toLowerSet_iff (h𝒞 : IsChainPartition P 𝒞)
    (A : MaxSizeAntichain (KohPoset 𝒞)) {C : 𝒞} (p : {x : P // x ∈ C.1})
    {u : Option {x : P // x ∈ C.1}} (huA : KohPoset.mk C u ∈ A) :
    p.1 ∈ KohPoset.toLowerSet h𝒞 A ↔ KohPoset.mk C (some p) ≤ KohPoset.mk C u := by
  refine ⟨?_, fun hle ↦ ⟨C, p.2, KohPoset.mk C u, huA, hle⟩⟩
  rintro ⟨D, hpD, a, haA, hpa⟩
  have hDC : D = C := Subtype.ext ((h𝒞.exists_unique_mem p.1).unique ⟨D.2, hpD⟩ ⟨C.2, p.2⟩)
  subst hDC
  have hp_eq : (⟨p.1, hpD⟩ : {x : P // x ∈ D.1}) = p := Subtype.ext rfl
  exact le_fiber_of_le_mem_maxSizeAntichain h𝒞 huA haA (hp_eq ▸ hpa)

/-- **Koh's (1983) Poset-Ideal Representation**: for any partial order `P` and chain partition `𝒞`
of `P`, `LowerSet P` is canonically order-isomorphic to
`Order.MaxSizeAntichain (Order.KohPoset 𝒞)`. -/
noncomputable def kohLowerSetOrderIso (h𝒞 : IsChainPartition P 𝒞) :
    LowerSet P ≃o MaxSizeAntichain (KohPoset 𝒞) where
  toFun := KohPoset.ofLowerSet h𝒞
  invFun := KohPoset.toLowerSet h𝒞
  left_inv I := by
    ext x; obtain ⟨C, hC, hxC⟩ := h𝒞.2.2 x; let C' : 𝒞 := ⟨C, hC⟩
    have huA : KohPoset.mk C' (KohPoset.sectionOfLowerSet h𝒞 I C') ∈ KohPoset.ofLowerSet h𝒞 I :=
      ⟨C', rfl⟩
    exact (mem_toLowerSet_iff h𝒞 _ ⟨x, hxC⟩ huA).trans
      (mem_iff_le_sectionOfLowerSet h𝒞 I C' ⟨x, hxC⟩).symm
  right_inv A := by
    ext ⟨C, u⟩
    change KohPoset.mk C u ∈ KohPoset.ofLowerSet h𝒞 (KohPoset.toLowerSet h𝒞 A) ↔
      KohPoset.mk C u ∈ A
    obtain ⟨u₀, hu₀A, hu₀_uniq⟩ := existsUnique_kohSection_of_maxSizeAntichain h𝒞 A C
    have hsec_eq : KohPoset.sectionOfLowerSet h𝒞 (KohPoset.toLowerSet h𝒞 A) C = u₀ := by
      have hall : ∀ p : {x : P // x ∈ C.1},
          KohPoset.mk C (some p) ≤
              KohPoset.mk C (KohPoset.sectionOfLowerSet h𝒞 (KohPoset.toLowerSet h𝒞 A) C) ↔
            KohPoset.mk C (some p) ≤ KohPoset.mk C u₀ := fun p ↦
        (mem_iff_le_sectionOfLowerSet h𝒞 (KohPoset.toLowerSet h𝒞 A) C p).symm.trans
          (mem_toLowerSet_iff h𝒞 A p hu₀A)
      rcases hsec : KohPoset.sectionOfLowerSet h𝒞 (KohPoset.toLowerSet h𝒞 A) C with _ | x <;>
        rcases u₀ with _ | y
      · rfl
      · rw [hsec] at hall; cases (KohPoset.mk_le_none_iff.mp ((hall y).mpr le_rfl)).2
      · rw [hsec] at hall; cases (KohPoset.mk_le_none_iff.mp ((hall x).mp le_rfl)).2
      · rw [hsec] at hall
        exact congrArg some (Subtype.ext (le_antisymm
          (KohPoset.mk_some_le_some_iff.mp ((hall x).mp le_rfl))
          (KohPoset.mk_some_le_some_iff.mp ((hall y).mpr le_rfl))))
    simp only [KohPoset.ofLowerSet, MaxSizeAntichain.mem_ofIsMaxSizeAntichain, Set.mem_range]
    refine ⟨?_, fun hwA ↦ ⟨C, by rw [hsec_eq, hu₀_uniq u hwA]⟩⟩
    rintro ⟨D, hD⟩; rcases Sigma.mk.inj_iff.mp hD with ⟨rfl, hu_heq⟩
    obtain rfl : KohPoset.sectionOfLowerSet h𝒞 (KohPoset.toLowerSet h𝒞 A) D = u := eq_of_heq hu_heq
    exact hsec_eq ▸ hu₀A
  map_rel_iff' {I J} := by
    refine ⟨fun h x hxI ↦ ?_, fun hIJ w hw ↦ ?_⟩
    · obtain ⟨C, hC, hxC⟩ := h𝒞.2.2 x; let C' : 𝒞 := ⟨C, hC⟩
      have hx_le := (mem_iff_le_sectionOfLowerSet h𝒞 I C' ⟨x, hxC⟩).mp hxI
      obtain ⟨v, hvJ, hsec_le⟩ := h (KohPoset.mk C' (KohPoset.sectionOfLowerSet h𝒞 I C')) ⟨C', rfl⟩
      have hmemJ : x ∈ KohPoset.toLowerSet h𝒞 (KohPoset.ofLowerSet h𝒞 J) :=
        ⟨C', hxC, v, hvJ, hx_le.trans hsec_le⟩
      have huJ : KohPoset.mk C' (KohPoset.sectionOfLowerSet h𝒞 J C') ∈ KohPoset.ofLowerSet h𝒞 J :=
        ⟨C', rfl⟩
      exact (mem_iff_le_sectionOfLowerSet h𝒞 J C' ⟨x, hxC⟩).mpr
        ((mem_toLowerSet_iff h𝒞 _ ⟨x, hxC⟩ huJ).mp hmemJ)
    · obtain ⟨C, rfl⟩ := hw
      refine ⟨KohPoset.mk C (KohPoset.sectionOfLowerSet h𝒞 J C), ⟨C, rfl⟩, ?_⟩
      dsimp only
      rcases hsec : KohPoset.sectionOfLowerSet h𝒞 I C with _ | x
      · exact KohPoset.mk_none_le C _
      · exact (mem_iff_le_sectionOfLowerSet h𝒞 J C x).mp
          (hIJ ((mem_iff_le_sectionOfLowerSet h𝒞 I C x).mpr (hsec ▸ le_rfl)))

end KohRepresentation

section KohDistributiveLattice

/-- **Koh's (1983) Chain-Decomposition Representation Theorem**: given a finite distributive
lattice `L` with bottom element `⊥` and a chain partition `𝒞` of `{x : L // SupIrred x}`, `L` is
canonically order-isomorphic to `Order.MaxSizeAntichain (Order.KohPoset 𝒞)`. -/
noncomputable def kohOrderIso {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    {𝒞 : Finset (Finset {x : L // SupIrred x})}
    (h𝒞 : IsChainPartition {x : L // SupIrred x} 𝒞) :
    L ≃o MaxSizeAntichain (KohPoset 𝒞) :=
  (OrderIso.lowerSetSupIrredOfFinite L).trans (kohLowerSetOrderIso h𝒞)

/-- Definitional unfolding of `Order.kohOrderIso`. -/
lemma kohOrderIso_def {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    {𝒞 : Finset (Finset {x : L // SupIrred x})}
    (h𝒞 : IsChainPartition {x : L // SupIrred x} 𝒞) :
    kohOrderIso h𝒞 = (OrderIso.lowerSetSupIrredOfFinite L).trans (kohLowerSetOrderIso h𝒞) := rfl

@[simp, grind =] lemma kohOrderIso_apply {L : Type*} [DistribLattice L] [OrderBot L] [Finite L]
    {𝒞 : Finset (Finset {x : L // SupIrred x})}
    (h𝒞 : IsChainPartition {x : L // SupIrred x} 𝒞) (a : L) :
    kohOrderIso h𝒞 a = kohLowerSetOrderIso h𝒞 (OrderIso.lowerSetSupIrredOfFinite L a) := rfl

@[simp, grind =] lemma kohOrderIso_symm_apply {L : Type*} [DistribLattice L] [OrderBot L]
    [Finite L] {𝒞 : Finset (Finset {x : L // SupIrred x})}
    (h𝒞 : IsChainPartition {x : L // SupIrred x} 𝒞) (A : MaxSizeAntichain (KohPoset 𝒞)) :
    (kohOrderIso h𝒞).symm A =
      (OrderIso.lowerSetSupIrredOfFinite L).symm ((kohLowerSetOrderIso h𝒞).symm A) := rfl

/-- Existential corollary of Koh's (1983) representation theorem: for any finite nonempty
distributive lattice `L` and chain partition `𝒞` of `{x : L // SupIrred x}`, there exists a finite
poset `X` such that `L` is order-isomorphic to `Order.MaxSizeAntichain X`. -/
theorem exists_poset_orderIso_maxSizeAntichain {L : Type u} [DistribLattice L] [Finite L]
    [Nonempty L] {𝒞 : Finset (Finset {x : L // SupIrred x})}
    (h𝒞 : IsChainPartition {x : L // SupIrred x} 𝒞) :
    ∃ (X : Type u) (_ : PartialOrder X) (_ : Finite X), Nonempty (L ≃o MaxSizeAntichain X) := by
  let _ : Fintype L := Fintype.ofFinite L
  let botL : OrderBot L :=
    { bot := Finset.univ.inf' Finset.univ_nonempty id
      bot_le := fun x ↦ Finset.inf'_le id (Finset.mem_univ x) }
  exact ⟨KohPoset 𝒞, inferInstance, inferInstance,
    ⟨(@OrderIso.lowerSetSupIrredOfFinite L _ botL _).trans (kohLowerSetOrderIso h𝒞)⟩⟩

/-- **Dilworth's (1960) Distributive Lattice Representation Corollary** (via Dilworth + Koh 1983):
every finite nonempty distributive lattice `L` is order-isomorphic to `Order.MaxSizeAntichain X`
for a finite partially ordered set `X`. -/
theorem exists_maxSizeAntichain_orderIso_of_distribLattice (L : Type u) [DistribLattice L]
    [Finite L] [Nonempty L] :
    ∃ (X : Type u) (_ : PartialOrder X) (_ : Finite X), Nonempty (L ≃o MaxSizeAntichain X) := by
  let _ : Fintype {x : L // SupIrred x} := Fintype.ofFinite {x : L // SupIrred x}
  obtain ⟨𝒞, -, h𝒞⟩ := exists_chain_partition_card_eq_antichainWidth {x : L // SupIrred x}
  exact exists_poset_orderIso_maxSizeAntichain h𝒞

end KohDistributiveLattice

/-! ### Distributive Lattice Chain Height and Irreducible Equicardinality -/

section DistributiveLatticeLength

private lemma chainHeight_univ_lowerSet {P : Type*} [PartialOrder P] [Finite P] :
    (Set.univ : Set (LowerSet P)).chainHeight (· ≤ ·) = Nat.card P + 1 := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  have : Finite (LowerSet P) := Finite.of_injective SetLike.coe SetLike.coe_injective
  refine le_antisymm ?_ ?_
  · rw [Set.chainHeight_eq_iSup, iSup_le_iff]
    rintro ⟨t, -, ht_chain⟩
    have ht_fin : t.Finite := Set.toFinite t; let tf : Finset (LowerSet P) := ht_fin.toFinset
    have hinj : Set.InjOn (fun I : LowerSet P ↦ (I : Set P).ncard) (tf : Set (LowerSet P)) := by
      intro I hI J hJ hcard
      rcases ht_chain.total (ht_fin.mem_toFinset.mp hI) (ht_fin.mem_toFinset.mp hJ) with hle | hle
      · exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle hcard.ge)
      · exact SetLike.coe_injective (Set.eq_of_subset_of_ncard_le hle hcard.le).symm
    have hsub : tf.image (fun I : LowerSet P ↦ (I : Set P).ncard) ⊆
        Finset.range (Nat.card P + 1) := fun k hk ↦ by
      obtain ⟨I, -, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Set.ncard_le_card (I : Set P)))
    have hcard_le : tf.card ≤ Nat.card P + 1 := calc
      tf.card = (tf.image (fun I : LowerSet P ↦ (I : Set P).ncard)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range (Nat.card P + 1)).card := Finset.card_le_card hsub
      _ = Nat.card P + 1 := Finset.card_range _
    rw [ht_fin.encard_eq_coe_toFinset_card]; exact mod_cast hcard_le
  · obtain ⟨e, he⟩ := exists_linearExtension P
    have hstrict : StrictMono (LowerSet.prefixChain he) :=
      Fin.strictMono_iff_lt_succ.mpr fun k ↦ (LowerSet.prefixChain_covBy he k).lt
    have henc : (Set.range (LowerSet.prefixChain he)).encard = (Nat.card P + 1 : ℕ) := by
      rw [hstrict.injective.encard_range, ENat.card_eq_coe_fintype_card, Fintype.card_fin,
        Nat.card_eq_fintype_card]
    rw [show (Nat.card P : ℕ∞) + 1 = ((Nat.card P + 1 : ℕ) : ℕ∞) by norm_cast, ← henc]
    exact Set.encard_le_chainHeight_of_isChain _ _ (Set.subset_univ _)
      hstrict.monotone.isChain_range

/-- In any finite distributive lattice `L` with bottom element `⊥`, the chain height of `L` equals
`Nat.card {x : L // SupIrred x} + 1`. -/
theorem chainHeight_univ_eq_natCard_supIrred_add_one (L : Type*) [DistribLattice L] [OrderBot L]
    [Finite L] : (Set.univ : Set L).chainHeight (· ≤ ·) = Nat.card {x : L // SupIrred x} + 1 := by
  have heq : (Set.univ : Set (LowerSet {x : L // SupIrred x})).chainHeight (· ≤ ·) =
      (Set.univ : Set L).chainHeight (· ≤ ·) := by
    rw [← Set.image_univ_of_surjective (OrderIso.lowerSetSupIrredOfFinite L).surjective]
    exact Set.chainHeight_eq_of_relIso Set.univ (OrderIso.lowerSetSupIrredOfFinite L)
  rw [← heq, chainHeight_univ_lowerSet]

/-- Dual chain-height formula: in any finite distributive lattice `L` with top element `⊤`, the
chain height of `L` equals `Nat.card {x : L // InfIrred x} + 1`. -/
theorem chainHeight_univ_eq_natCard_infIrred_add_one (L : Type*) [DistribLattice L] [OrderTop L]
    [Finite L] : (Set.univ : Set L).chainHeight (· ≤ ·) = Nat.card {x : L // InfIrred x} + 1 := by
  have hdual : (Set.univ : Set Lᵒᵈ).chainHeight (· ≤ ·) = (Set.univ : Set L).chainHeight (· ≤ ·) :=
    Set.chainHeight_flip (Set.univ : Set L) (· ≤ ·)
  have hcard : Nat.card {x : Lᵒᵈ // SupIrred x} = Nat.card {x : L // InfIrred x} :=
    Nat.card_congr { toFun := fun x ↦ ⟨ofDual x.1, supIrred_toDual.mp x.2⟩
                     invFun := fun x ↦ ⟨toDual x.1, supIrred_toDual.mpr x.2⟩
                     left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [← hdual, chainHeight_univ_eq_natCard_supIrred_add_one Lᵒᵈ, hcard]

/-- In any finite bounded distributive lattice `L`, the number of join-irreducible elements equals
the number of meet-irreducible elements. -/
theorem natCard_supIrred_eq_natCard_infIrred (L : Type*) [DistribLattice L] [BoundedOrder L]
    [Finite L] : Nat.card {x : L // SupIrred x} = Nat.card {x : L // InfIrred x} := by
  have h := (chainHeight_univ_eq_natCard_supIrred_add_one L).symm.trans
    (chainHeight_univ_eq_natCard_infIrred_add_one L)
  have hnat : Nat.card {x : L // SupIrred x} + 1 = Nat.card {x : L // InfIrred x} + 1 := by
    exact_mod_cast h
  omega

end DistributiveLatticeLength

/-! ### Markowsky's (1980) Irreducible Polarity Reconstruction on Arbitrary Finite Lattices -/

section MarkowskyDefs
variable {L : Type*} [Lattice L]

/-- **Markowsky Upper Irreducible Cone**: `{m : {m : L // InfIrred m} | x ≤ m.1}`. -/
def markowskyUpper (x : L) : Set {m : L // InfIrred m} := {m | x ≤ m.1}

/-- Definitional unfolding of `Order.markowskyUpper`. -/
theorem markowskyUpper_def (x : L) : markowskyUpper x = {m | x ≤ m.1} := rfl

@[simp, grind =] lemma mem_markowskyUpper_iff {x : L} {m : {m : L // InfIrred m}} :
    m ∈ markowskyUpper x ↔ x ≤ m.1 := Iff.rfl

/-- **Markowsky Lower Irreducible Cone**: `{j : {j : L // SupIrred j} | j.1 ≤ x}`. -/
def markowskyLower (x : L) : Set {j : L // SupIrred j} := {j | j.1 ≤ x}

/-- Definitional unfolding of `Order.markowskyLower`. -/
theorem markowskyLower_def (x : L) : markowskyLower x = {j | j.1 ≤ x} := rfl

@[simp, grind =] lemma mem_markowskyLower_iff {x : L} {j : {j : L // SupIrred j}} :
    j ∈ markowskyLower x ↔ j.1 ≤ x := Iff.rfl

/-- **Markowsky Upper Polar**: `{m : {m : L // InfIrred m} | ∀ j ∈ A, j.1 ≤ m.1}`. -/
def markowskyPolar (A : Set {j : L // SupIrred j}) : Set {m : L // InfIrred m} :=
  {m | ∀ j ∈ A, j.1 ≤ m.1}

/-- Definitional unfolding of `Order.markowskyPolar`. -/
theorem markowskyPolar_def (A : Set {j : L // SupIrred j}) :
    markowskyPolar A = {m | ∀ j ∈ A, j.1 ≤ m.1} := rfl

@[simp, grind =] lemma mem_markowskyPolar_iff {A : Set {j : L // SupIrred j}}
    {m : {m : L // InfIrred m}} : m ∈ markowskyPolar A ↔ ∀ j ∈ A, j.1 ≤ m.1 := Iff.rfl

/-- **Markowsky Lower Polar**: `{j : {j : L // SupIrred j} | ∀ m ∈ B, j.1 ≤ m.1}`. -/
def markowskyLowerPolar (B : Set {m : L // InfIrred m}) : Set {j : L // SupIrred j} :=
  {j | ∀ m ∈ B, j.1 ≤ m.1}

/-- Definitional unfolding of `Order.markowskyLowerPolar`. -/
theorem markowskyLowerPolar_def (B : Set {m : L // InfIrred m}) :
    markowskyLowerPolar B = {j | ∀ m ∈ B, j.1 ≤ m.1} := rfl

@[simp, grind =] lemma mem_markowskyLowerPolar_iff {B : Set {m : L // InfIrred m}}
    {j : {j : L // SupIrred j}} : j ∈ markowskyLowerPolar B ↔ ∀ m ∈ B, j.1 ≤ m.1 := Iff.rfl

/-- Antitone Galois connection between `Order.markowskyPolar` and `Order.markowskyLowerPolar`. -/
theorem subset_markowskyPolar_iff {A : Set {j : L // SupIrred j}}
    {B : Set {m : L // InfIrred m}} : B ⊆ markowskyPolar A ↔ A ⊆ markowskyLowerPolar B :=
  ⟨fun h _ hjA _ hmB ↦ h hmB _ hjA, fun h _ hmB _ hjA ↦ h hjA _ hmB⟩

variable (L) in
/-- A subset `B : Set {m : L // InfIrred m}` of meet-irreducible elements is *Markowsky-closed* if
`markowskyPolar (markowskyLowerPolar B) = B`. -/
def IsMarkowskyClosed (B : Set {m : L // InfIrred m}) : Prop :=
  markowskyPolar (markowskyLowerPolar B) = B

variable (L) in
/-- Definitional unfolding of `Order.IsMarkowskyClosed`. -/
theorem isMarkowskyClosed_def (B : Set {m : L // InfIrred m}) :
    IsMarkowskyClosed L B ↔ markowskyPolar (markowskyLowerPolar B) = B := Iff.rfl

@[simp, grind =] lemma isMarkowskyClosed_iff {B : Set {m : L // InfIrred m}} :
    IsMarkowskyClosed L B ↔ markowskyPolar (markowskyLowerPolar B) = B := Iff.rfl

/-- For every `A : Set {j : L // SupIrred j}`, `Order.markowskyPolar A` is Markowsky-closed. -/
theorem isMarkowskyClosed_markowskyPolar (A : Set {j : L // SupIrred j}) :
    IsMarkowskyClosed L (markowskyPolar A) :=
  Set.Subset.antisymm (fun _ hm j hjA ↦ hm j (subset_markowskyPolar_iff.mp Set.Subset.rfl hjA))
    (subset_markowskyPolar_iff.mpr Set.Subset.rfl)

/-- Every Markowsky-closed subset of `{m : L // InfIrred m}` is an upper set. -/
theorem IsMarkowskyClosed.isUpperSet {B : Set {m : L // InfIrred m}} (hB : IsMarkowskyClosed L B) :
    IsUpperSet B := by
  rw [← hB]; exact fun _ _ hle hm₁ j hj ↦ (hm₁ j hj).trans hle

end MarkowskyDefs

section MarkowskyFinite
variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L]

private lemma le_iff_forall_supIrred_of_finite {x y : L} :
    x ≤ y ↔ ∀ j : {j : L // SupIrred j}, j.1 ≤ x → j.1 ≤ y := by
  refine ⟨fun hxy _ hjx ↦ hjx.trans hxy, fun h ↦ ?_⟩
  obtain ⟨s, rfl, hs⟩ := exists_supIrred_decomposition x
  exact Finset.sup_le fun j hjs ↦ h ⟨j, hs hjs⟩ (Finset.le_sup (f := id) hjs)

private lemma le_iff_forall_infIrred_of_finite {x y : L} :
    x ≤ y ↔ ∀ m : {m : L // InfIrred m}, y ≤ m.1 → x ≤ m.1 := by
  refine ⟨fun hxy _ hym ↦ hxy.trans hym, fun h ↦ ?_⟩
  obtain ⟨s, rfl, hs⟩ := exists_infIrred_decomposition y
  exact Finset.le_inf fun m hms ↦ h ⟨m, hs hms⟩ (Finset.inf_le (f := id) hms)

/-- In any finite bounded lattice `L`, `markowskyPolar (markowskyLower x) = markowskyUpper x`. -/
@[simp, grind =] theorem markowskyPolar_markowskyLower (x : L) :
    markowskyPolar (markowskyLower x) = markowskyUpper x := by
  ext m; exact le_iff_forall_supIrred_of_finite.symm

/-- In any finite bounded lattice `L`, `markowskyLowerPolar B` equals
`markowskyLower (B.toFinite.toFinset.inf Subtype.val)`. -/
theorem markowskyLowerPolar_eq_markowskyLower_inf (B : Set {m : L // InfIrred m}) :
    markowskyLowerPolar B = markowskyLower (B.toFinite.toFinset.inf Subtype.val) := by
  ext j; simp [Finset.le_inf_iff]

/-- **Markowsky Closure Formula**: in any finite bounded lattice `L`,
`markowskyPolar (markowskyLowerPolar B) = markowskyUpper (B.toFinite.toFinset.inf Subtype.val)`. -/
theorem markowskyPolar_markowskyLowerPolar_eq (B : Set {m : L // InfIrred m}) :
    markowskyPolar (markowskyLowerPolar B) =
      markowskyUpper (B.toFinite.toFinset.inf Subtype.val) := by
  rw [markowskyLowerPolar_eq_markowskyLower_inf, markowskyPolar_markowskyLower]

/-- In any finite bounded lattice `L`, `Order.markowskyUpper x` is Markowsky-closed. -/
theorem isMarkowskyClosed_markowskyUpper (x : L) : IsMarkowskyClosed L (markowskyUpper x) := by
  rw [← markowskyPolar_markowskyLower x]; exact isMarkowskyClosed_markowskyPolar _

/-- Every element `x` of a finite bounded lattice `L` equals `inf (markowskyUpper x)`. -/
@[simp] theorem inf_markowskyUpper (x : L) :
    (markowskyUpper x).toFinite.toFinset.inf Subtype.val = x := by
  refine le_antisymm ?_ (Finset.le_inf fun m hm ↦ (Set.Finite.mem_toFinset _).mp hm)
  obtain ⟨s, rfl, hs⟩ := exists_infIrred_decomposition x
  refine Finset.le_inf fun m hms ↦ Finset.inf_le (f := Subtype.val) (b := ⟨m, hs hms⟩) ?_
  rw [Set.Finite.mem_toFinset, mem_markowskyUpper_iff]; exact Finset.inf_le (f := id) hms

variable (L) in
/-- **Markowsky's (1980) Irreducible Polarity Reconstruction Theorem**: any finite bounded lattice
`L` (not assumed distributive) is canonically order-isomorphic to the order dual of
`{B : Set {m : L // InfIrred m} // Order.IsMarkowskyClosed L B}` ordered by subset inclusion. -/
noncomputable def markowskyOrderIso :
    L ≃o OrderDual {B : Set {m : L // InfIrred m} // IsMarkowskyClosed L B} where
  toFun x := toDual ⟨markowskyUpper x, isMarkowskyClosed_markowskyUpper x⟩
  invFun B := (ofDual B).1.toFinite.toFinset.inf Subtype.val
  left_inv := inf_markowskyUpper
  right_inv B := by
    apply ofDual.injective; apply Subtype.ext
    change markowskyUpper ((ofDual B).1.toFinite.toFinset.inf Subtype.val) = (ofDual B).1
    rw [← markowskyPolar_markowskyLowerPolar_eq]; exact (ofDual B).2
  map_rel_iff' {x y} := by
    change markowskyUpper y ⊆ markowskyUpper x ↔ x ≤ y
    exact ⟨fun h ↦ le_iff_forall_infIrred_of_finite.mpr fun m hym ↦ h hym,
      fun hxy _ hym ↦ hxy.trans hym⟩

variable (L) in
/-- Definitional unfolding of `Order.markowskyOrderIso`. -/
lemma markowskyOrderIso_def (x : L) :
    (ofDual (markowskyOrderIso L x)).1 = markowskyUpper x := rfl

variable (L) in
@[simp, grind =] lemma coe_ofDual_markowskyOrderIso_apply (x : L) :
    ((ofDual (markowskyOrderIso L x)).1 : Set {m : L // InfIrred m}) = markowskyUpper x := rfl

variable (L) in
@[simp, grind =] lemma markowskyOrderIso_symm_apply
    (B : OrderDual {B : Set {m : L // InfIrred m} // IsMarkowskyClosed L B}) :
    (markowskyOrderIso L).symm B = (ofDual B).1.toFinite.toFinset.inf Subtype.val := rfl

end MarkowskyFinite

section MarkowskyDistrib

/-- Distributive specialization: in a finite bounded *distributive* lattice `L`,
`Order.IsMarkowskyClosed L B ↔ IsUpperSet B`, recovering Birkhoff's filter representation. -/
theorem isMarkowskyClosed_iff_isUpperSet {L : Type*} [DistribLattice L] [BoundedOrder L] [Finite L]
    {B : Set {m : L // InfIrred m}} : IsMarkowskyClosed L B ↔ IsUpperSet B := by
  refine ⟨IsMarkowskyClosed.isUpperSet, fun hup ↦ ?_⟩
  rw [isMarkowskyClosed_iff, markowskyPolar_markowskyLowerPolar_eq]
  ext m; rw [mem_markowskyUpper_iff, m.2.infPrime.finset_inf_le]
  exact ⟨fun ⟨p, hp, hpm⟩ ↦ hup hpm ((Set.Finite.mem_toFinset _).mp hp),
    fun hmB ↦ ⟨m, (Set.Finite.mem_toFinset _).mpr hmB, le_rfl⟩⟩

end MarkowskyDistrib

/-! ### Concrete Benchmark Separation Witnesses on `Set (Fin 3)` -/

section BenchmarkWitnesses

private noncomputable def finsetOrderIsoSetFin3 : Finset (Fin 3) ≃o Set (Fin 3) where
  toFun s := (s : Set (Fin 3))
  invFun s := s.toFinite.toFinset
  left_inv s := by simp
  right_inv s := by simp
  map_rel_iff' := Finset.coe_subset

/-- On the Boolean poset `Set (Fin 3)`, the two-element subset `{{0}, {1, 2}}` is an
inclusion-maximal antichain (`IsMaxAntichain (· ≤ ·)`). -/
theorem isMaxAntichain_set_fin_three_pair :
    IsMaxAntichain (· ≤ ·) ({({0} : Set (Fin 3)), {1, 2}} : Set (Set (Fin 3))) := by
  rw [isMaxAntichain_iff_upperClosure_union_lowerClosure]
  refine ⟨?_, Set.eq_univ_of_forall fun X ↦ ?_⟩
  · rintro A (rfl | rfl) B (rfl | rfl) hne hle
    · exact hne rfl
    · have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := hle (Set.mem_singleton 0); simp at h0
    · have h1 : (1 : Fin 3) ∈ ({0} : Set (Fin 3)) := hle (Or.inl rfl); simp at h1
    · exact hne rfl
  · by_cases h0 : (0 : Fin 3) ∈ X
    · exact Or.inl ⟨{0}, Or.inl rfl, Set.singleton_subset_iff.mpr h0⟩
    · refine Or.inr ⟨{1, 2}, Or.inr rfl, fun i hiX ↦ ?_⟩
      match i with
      | ⟨0, _⟩ => exact (h0 hiX).elim
      | ⟨1, _⟩ => exact Or.inl rfl
      | ⟨2, _⟩ => exact Or.inr rfl

/-- The inclusion-maximal antichain `{{0}, {1, 2}}` in `Set (Fin 3)` has cardinality `2`. -/
theorem ncard_set_fin_three_pair :
    ({({0} : Set (Fin 3)), {1, 2}} : Set (Set (Fin 3))).ncard = 2 := by
  refine Set.ncard_pair fun h ↦ ?_
  have h0 : (0 : Fin 3) ∈ ({1, 2} : Set (Fin 3)) := h ▸ Set.mem_singleton 0; simp at h0

/-- The Boolean poset `Set (Fin 3)` has antichain width `3`. -/
theorem antichainWidth_set_fin_three : antichainWidth (Set (Fin 3)) = 3 := by
  rw [← finsetOrderIsoSetFin3.antichainWidth_eq]
  refine le_antisymm ?_ ?_
  · rw [← hasChainCover_iff_antichainWidth_le]
    let C₁ : Finset (Finset (Fin 3)) := {∅, {0}, {0, 1}, {0, 1, 2}}
    let C₂ : Finset (Finset (Fin 3)) := {{1}, {1, 2}}
    let C₃ : Finset (Finset (Fin 3)) := {{2}, {0, 2}}
    let 𝒞₀ : Finset (Finset (Finset (Fin 3))) := insert C₁ (insert C₂ {C₃})
    have hcard : 𝒞₀.card ≤ 3 := (Finset.card_insert_le _ _).trans
      (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))
    have hch₁ : ∀ x ∈ C₁, ∀ y ∈ C₁, x ⊆ y ∨ y ⊆ x := by decide
    have hch₂ : ∀ x ∈ C₂, ∀ y ∈ C₂, x ⊆ y ∨ y ⊆ x := by decide
    have hch₃ : ∀ x ∈ C₃, ∀ y ∈ C₃, x ⊆ y ∨ y ⊆ x := by decide
    have hcov : ∀ X : Finset (Fin 3), X ∈ C₁ ∨ X ∈ C₂ ∨ X ∈ C₃ := by decide
    refine ⟨𝒞₀, hcard, fun C hC x hx y hy _ ↦ ?_, fun X ↦ ?_⟩
    · simp only [𝒞₀, Finset.mem_insert, Finset.mem_singleton] at hC
      rcases hC with rfl | rfl | rfl
      · exact hch₁ x hx y hy
      · exact hch₂ x hx y hy
      · exact hch₃ x hx y hy
    · rcases hcov X with h | h | h
      · exact ⟨C₁, by simp [𝒞₀], h⟩
      · exact ⟨C₂, by simp [𝒞₀], h⟩
      · exact ⟨C₃, by simp [𝒞₀], h⟩
  · let S : Finset (Finset (Fin 3)) := insert {0} (insert {1} {{2}})
    have hd : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ¬(x ⊆ y) := by decide
    have hanti : IsAntichain (· ≤ ·) (S : Set (Finset (Fin 3))) :=
      fun x hx y hy hne hle ↦ hd x hx y hy hne hle
    calc 3 = S.card := by decide
      _ ≤ antichainWidth (Finset (Fin 3)) := card_le_antichainWidth hanti

/-- **Separation Witness**: on `Set (Fin 3)`, `{{0}, {1, 2}}` is an inclusion-maximal antichain
(`IsMaxAntichain (· ≤ ·)`) that is *not* a maximum-sized antichain (`¬ IsMaxSizeAntichain`). -/
theorem not_isMaxSizeAntichain_set_fin_three_pair :
    ¬ IsMaxSizeAntichain (Set (Fin 3)) ({({0} : Set (Fin 3)), {1, 2}} : Set (Set (Fin 3))) := by
  rw [isMaxSizeAntichain_iff_ncard_eq_antichainWidth, ncard_set_fin_three_pair,
    antichainWidth_set_fin_three]
  rintro ⟨_, h⟩; omega

/-- Positive witness on `Set (Fin 3)`: the three singletons `{{0}, {1}, {2}}` form a maximum-sized
antichain (`IsMaxSizeAntichain (Set (Fin 3))`). -/
theorem isMaxSizeAntichain_set_fin_three_singletons :
    IsMaxSizeAntichain (Set (Fin 3))
      ({({0} : Set (Fin 3)), {1}, {2}} : Set (Set (Fin 3))) := by
  rw [isMaxSizeAntichain_iff_ncard_eq_antichainWidth, antichainWidth_set_fin_three]
  refine ⟨?_, ?_⟩
  · rintro A (rfl | rfl | rfl) B (rfl | rfl | rfl) hne hle <;>
      first | exact hne rfl | (have hmem := Set.singleton_subset_iff.mp hle; simp at hmem)
  · rw [Set.ncard_insert_of_notMem, Set.ncard_pair]
    · intro h; have h1 : (1 : Fin 3) ∈ ({2} : Set (Fin 3)) := h ▸ Set.mem_singleton 1; simp at h1
    · rintro (h | h) <;>
        (have h0 : (0 : Fin 3) ∈ _ := h ▸ Set.mem_singleton 0; simp at h0)

end BenchmarkWitnesses

end Order
