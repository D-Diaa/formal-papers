module

public import PaperLib.Order.UpperLower.MaxSizeAntichain
public import PaperLib.Order.Antichain.DilworthMirskySperner
public import Mathlib.Basic.Real.Basic

import PaperLib.Order.Antichain.SpernerLYMKleitman.SpernerSymmetricChains
import PaperLib.Order.UpperLower.Antichain
import PaperLib.Order.UpperLower.CompactPoset
import PaperLib.Order.UpperLower.Dilworth
import TauCeti.Order.Chain
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Nodup
import Mathlib.Data.Set.Card
import Mathlib.Order.Antichain
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Minimal
import Mathlib.Order.Preorder.Chain
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.UpperLower.Closure
import Mathlib.Order.UpperLower.CompleteLattice
import Mathlib.Tactic.Linarith

/-!
# Dilworth's Maximum-Antichain Distributive Lattice, Greene--Kleitman Duality, Mirsky, and LYM

This module develops four central pillars of extremal order theory on finite posets and Boolean
lattices under standard Lean axioms:

1. **Submodularity and Dilworth's Distributive Lattice of Maximum-Sized Antichains**:
   Direct cardinality submodularity of `Maximal (· ∈ A ∪ B)` and `Minimal (· ∈ A ∪ B)`,
   ideal-dominance equivalence `A ≤ B ↔ lowerClosure (A : Set P) ≤ lowerClosure (B : Set P)` on
   `Order.MaxSizeAntichain P`, preservation of both `⊔` and `⊓` by `lowerClosure`, and the
   canonical `DistribLattice` / `BoundedOrder` characterization
   `maximumSizedAntichains_distributiveLattice`.
2. **Greene--Kleitman `k`-Family Antichain Duality**:
   Self-contained proof via Frank's (1980) residual shortest-path potential on
   `Unit ⊕ Unit ⊕ P ⊕ P` establishing `kFamilyMaxCard P k = sInf {chainPartitionKSum k 𝒞 | ...}`,
   specializing at `k = 1` to Dilworth's theorem.
3. **Mirsky's Dual Height = Minimum Antichain Partition Theorem**:
   Equality `maxChainCard P = minAntichainCover P` together with a maximum chain hitting every
   antichain in a minimum antichain partition (`mirskyHeight_minAntichainPartition_eq`).
4. **LYM Inequality and Sperner Sharp Middle-Layer Characterization**:
   `lubellYamamotoMeshalkin_chainWeight_leOne`, `lubellYamamotoMeshalkin_chainWeight_eq_one_iff`,
   `spernerMiddleLayer_card_le`, `spernerMiddleLayer_eq_iff`,
   `spernerMiddleLayer_eq_iff_of_even`, and `spernerMiddleLayer_eq_iff_of_odd`, plus witnesses.
-/

public section

namespace Order.AntichainConceptContinuous

section AntichainSubmodularityAndLattice

/-- For any two antichains `A` and `B` in a partial order, every element of `A ∪ B` is either
maximal or minimal in `A ∪ B`. -/
theorem antichainMaxMin_union_eq {P : Type*} [PartialOrder P] {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A) (hB : IsAntichain (· ≤ ·) B) :
    {x : P | Maximal (· ∈ A ∪ B) x} ∪ {x : P | Minimal (· ∈ A ∪ B) x} = A ∪ B := by
  refine Set.Subset.antisymm (fun _ hx ↦ hx.elim (fun h ↦ h.prop) (fun h ↦ h.prop)) fun x hx ↦ ?_
  by_cases hmax : Maximal (· ∈ A ∪ B) x
  · exact Or.inl hmax
  · refine Or.inr ⟨hx, fun y hy hyx ↦ ?_⟩
    by_contra hxy; have hlt₁ : y < x := lt_of_le_not_ge hyx hxy
    rw [Maximal] at hmax; push Not at hmax
    obtain ⟨z, hz, hxz, hzx'⟩ := hmax hx; have hzx : x < z := lt_of_le_not_ge hxz hzx'
    rcases hx with hxA | hxB
    · exact hB.not_lt (hy.resolve_left fun hyA ↦ hA.not_lt hyA hxA hlt₁)
        (hz.resolve_left fun hzA ↦ hA.not_lt hxA hzA hzx) (lt_trans hlt₁ hzx)
    · exact hA.not_lt (hy.resolve_right fun hyB ↦ hB.not_lt hyB hxB hlt₁)
        (hz.resolve_right fun hzB ↦ hB.not_lt hxB hzB hzx) (lt_trans hlt₁ hzx)

/-- Every element in the intersection `A ∩ B` of two antichains is both maximal and minimal in
`A ∪ B`. -/
theorem antichainInter_subset_maxMin {P : Type*} [Preorder P] {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A) (hB : IsAntichain (· ≤ ·) B) :
    A ∩ B ⊆ {x : P | Maximal (· ∈ A ∪ B) x} ∩ {x : P | Minimal (· ∈ A ∪ B) x} := by
  rintro x ⟨hxA, hxB⟩
  exact ⟨⟨Or.inl hxA, fun _ hy hxy ↦ hy.elim (fun h ↦ (hA.eq hxA h hxy).symm.le)
      (fun h ↦ (hB.eq hxB h hxy).symm.le)⟩,
    ⟨Or.inl hxA, fun _ hy hyx ↦ hy.elim (fun h ↦ (hA.eq h hxA hyx).symm.le)
      (fun h ↦ (hB.eq h hxB hyx).symm.le)⟩⟩

/-- Submodularity of finite antichain cardinalities under taking maximal and minimal elements of
the union: `|{Maximal (· ∈ A ∪ B)}| + |{Minimal (· ∈ A ∪ B)}| ≥ |A| + |B|`. -/
theorem antichain_submodular_ncard_add {P : Type*} [PartialOrder P] {A B : Set P}
    (hA : IsAntichain (· ≤ ·) A) (hB : IsAntichain (· ≤ ·) B)
    (hAfin : A.Finite) (hBfin : B.Finite) :
    A.ncard + B.ncard ≤
      {x : P | Maximal (· ∈ A ∪ B) x}.ncard + {x : P | Minimal (· ∈ A ∪ B) x}.ncard := by
  have hMfin : {x : P | Maximal (· ∈ A ∪ B) x}.Finite := (hAfin.union hBfin).subset fun _ h ↦ h.prop
  have hmfin : {x : P | Minimal (· ∈ A ∪ B) x}.Finite := (hAfin.union hBfin).subset fun _ h ↦ h.prop
  have h1 := Set.ncard_union_add_ncard_inter A B hAfin hBfin
  have h2 := Set.ncard_union_add_ncard_inter _ _ hMfin hmfin
  have h3 := Set.ncard_le_ncard (antichainInter_subset_maxMin hA hB) (hMfin.inter_of_left _)
  rw [antichainMaxMin_union_eq hA hB] at h2; omega

/-- Direct width-defect submodularity proof that maximal and minimal elements of `A ∪ B` for two
maximum-size antichains are again maximum-size antichains. -/
theorem isMaxSizeAntichain_maximal_minimal_union {P : Type*} [PartialOrder P] [Finite P]
    {A B : Set P} (hA : Order.IsMaxSizeAntichain P A) (hB : Order.IsMaxSizeAntichain P B) :
    Order.IsMaxSizeAntichain P {x : P | Maximal (· ∈ A ∪ B) x} ∧
      Order.IsMaxSizeAntichain P {x : P | Minimal (· ∈ A ∪ B) x} := by
  classical
  have : Fintype P := Fintype.ofFinite P
  simp only [Order.isMaxSizeAntichain_iff_ncard_eq_antichainWidth] at hA hB ⊢
  have hM : IsAntichain (· ≤ ·) {x : P | Maximal (· ∈ A ∪ B) x} := setOfPred_maximal_antichain _
  have hm : IsAntichain (· ≤ ·) {x : P | Minimal (· ∈ A ∪ B) x} := setOfPred_minimal_antichain _
  have hle : ∀ {S : Set P}, IsAntichain (· ≤ ·) S → S.ncard ≤ Order.antichainWidth P :=
    fun {S} hS ↦ by
      let F := (Set.toFinite S).toFinset
      have hF : (F : Set P) = S := by simp [F]
      rw [← hF, Set.ncard_coe_finset]; exact Order.card_le_antichainWidth (P := P) (by rwa [hF])
  have := hle hM; have := hle hm
  have hsub := antichain_submodular_ncard_add hA.1 hB.1 (Set.toFinite A) (Set.toFinite B)
  rw [hA.2, hB.2] at hsub; refine ⟨⟨hM, ?_⟩, ⟨hm, ?_⟩⟩ <;> omega

/-- Ideal-dominance characterization of the order on `Order.MaxSizeAntichain P`. -/
theorem maxSizeAntichain_le_iff_lowerClosure_le {P : Type*} [PartialOrder P]
    (A B : Order.MaxSizeAntichain P) :
    A ≤ B ↔ lowerClosure (A : Set P) ≤ lowerClosure (B : Set P) := by
  rw [← Order.MaxSizeAntichain.toAntichain_le_toAntichain_iff,
    ← Order.Antichain.lowerClosure_le_lowerClosure_iff]; rfl

/-- `lowerClosure` preserves `⊔` on `Order.MaxSizeAntichain P`. -/
theorem maxSizeAntichain_lowerClosure_sup {P : Type*} [PartialOrder P] [Finite P]
    (A B : Order.MaxSizeAntichain P) :
    lowerClosure ((A ⊔ B : Order.MaxSizeAntichain P) : Set P) =
      lowerClosure (A : Set P) ⊔ lowerClosure (B : Set P) := by
  have h : ((A ⊔ B : Order.MaxSizeAntichain P) : Set P) =
      ((A.toAntichain ⊔ B.toAntichain : Order.Antichain P) : Set P) := by
    rw [← Order.MaxSizeAntichain.coe_toAntichain, Order.MaxSizeAntichain.toAntichain_sup]
  rw [h, Order.Antichain.lowerClosure_sup]; rfl

/-- `lowerClosure` preserves `⊓` on `Order.MaxSizeAntichain P`. -/
theorem maxSizeAntichain_lowerClosure_inf {P : Type*} [PartialOrder P] [Finite P]
    (A B : Order.MaxSizeAntichain P) :
    lowerClosure ((A ⊓ B : Order.MaxSizeAntichain P) : Set P) =
      lowerClosure (A : Set P) ⊓ lowerClosure (B : Set P) := by
  classical
  have : Fintype P := Fintype.ofFinite P
  obtain ⟨𝒞, hcard, h𝒞⟩ := Order.exists_chain_partition_card_eq_antichainWidth (P := P)
  refine le_antisymm (lowerClosure_le.mpr fun x hx ↦ ?_) fun x ⟨hxA, hxB⟩ ↦ ?_
  · rw [Order.MaxSizeAntichain.coe_inf] at hx
    obtain ⟨C, hCmem, hxC⟩ := h𝒞.2.2 x
    obtain ⟨a, ha, -⟩ :=
      Order.MaxSizeAntichain.existsUnique_mem_inter_of_isChainPartition h𝒞 hcard A hCmem
    obtain ⟨b, hb, -⟩ :=
      Order.MaxSizeAntichain.existsUnique_mem_inter_of_isChainPartition h𝒞 hcard B hCmem
    have hch := (h𝒞.1 C hCmem).2
    exact ⟨mem_lowerClosure.mpr ⟨a, ha.1,
        (hch.total hxC ha.2).elim id fun h ↦ hx.le_of_le (Or.inl ha.1) h⟩,
      mem_lowerClosure.mpr ⟨b, hb.1,
        (hch.total hxC hb.2).elim id fun h ↦ hx.le_of_le (Or.inr hb.1) h⟩⟩
  · simp only [SetLike.mem_coe, mem_lowerClosure] at hxA hxB ⊢
    obtain ⟨a, ha, hxa⟩ := hxA; obtain ⟨b, hb, hxb⟩ := hxB; obtain ⟨C, hCmem, hxC⟩ := h𝒞.2.2 x
    obtain ⟨m, hm, -⟩ :=
      Order.MaxSizeAntichain.existsUnique_mem_inter_of_isChainPartition h𝒞 hcard (A ⊓ B) hCmem
    refine ⟨m, hm.1, ((h𝒞.1 C hCmem).2.total hxC hm.2).elim id fun hmx ↦ ?_⟩
    exact (Order.MaxSizeAntichain.mem_inf_iff.mp hm.1).prop.elim
      (fun hmA ↦ A.eq hmA ha (le_trans hmx hxa) ▸ hxa)
      (fun hmB ↦ B.eq hmB hb (le_trans hmx hxb) ▸ hxb)

/-- Order embedding of `Order.MaxSizeAntichain P` into `LowerSet P` via `lowerClosure`,
preserving both `⊔` and `⊓`. -/
def maxSizeAntichainLowerEmbedding (P : Type*) [PartialOrder P] :
    Order.MaxSizeAntichain P ↪o LowerSet P :=
  Order.MaxSizeAntichain.toAntichainOrderEmbedding.trans Order.Antichain.lowerClosureEmbedding

@[simp]
theorem maxSizeAntichainLowerEmbedding_apply {P : Type*} [PartialOrder P]
    (A : Order.MaxSizeAntichain P) :
    maxSizeAntichainLowerEmbedding P A = lowerClosure (A : Set P) := by
  unfold maxSizeAntichainLowerEmbedding; rfl

/-- Dilworth's distributive-lattice theorem on the family `Order.MaxSizeAntichain P` of all
maximum-sized antichains of a finite poset `P`: ideal dominance coincides with `≤`, `⊔` and `⊓`
are given by maximal and minimal elements of `A ∪ B` (closed via width-defect submodularity) and
agree with `⊔` and `⊓` in `LowerSet P`, and `Order.MaxSizeAntichain P` is a bounded distributive
lattice. -/
theorem maximumSizedAntichains_distributiveLattice (P : Type*) [PartialOrder P] [Finite P] :
    (∀ A B : Order.MaxSizeAntichain P,
      A ≤ B ↔ lowerClosure (A : Set P) ≤ lowerClosure (B : Set P)) ∧
    (∀ A B : Order.MaxSizeAntichain P,
      ((A ⊔ B : Order.MaxSizeAntichain P) : Set P) =
        {x : P | Maximal (· ∈ (A : Set P) ∪ B) x} ∧
      lowerClosure ((A ⊔ B : Order.MaxSizeAntichain P) : Set P) =
        lowerClosure (A : Set P) ⊔ lowerClosure (B : Set P)) ∧
    (∀ A B : Order.MaxSizeAntichain P,
      ((A ⊓ B : Order.MaxSizeAntichain P) : Set P) =
        {x : P | Minimal (· ∈ (A : Set P) ∪ B) x} ∧
      lowerClosure ((A ⊓ B : Order.MaxSizeAntichain P) : Set P) =
        lowerClosure (A : Set P) ⊓ lowerClosure (B : Set P)) ∧
    (∀ A B : Set P, Order.IsMaxSizeAntichain P A → Order.IsMaxSizeAntichain P B →
      Order.IsMaxSizeAntichain P {x : P | Maximal (· ∈ A ∪ B) x} ∧
      Order.IsMaxSizeAntichain P {x : P | Minimal (· ∈ A ∪ B) x}) ∧
    (∀ A B C : Order.MaxSizeAntichain P,
      A ⊓ (B ⊔ C) = (A ⊓ B) ⊔ (A ⊓ C) ∧
      A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)) ∧
    (∀ A : Order.MaxSizeAntichain P, (⊥ : Order.MaxSizeAntichain P) ≤ A ∧ A ≤ ⊤) :=
  ⟨maxSizeAntichain_le_iff_lowerClosure_le,
   fun A B ↦ ⟨Order.MaxSizeAntichain.coe_sup A B, maxSizeAntichain_lowerClosure_sup A B⟩,
   fun A B ↦ ⟨Order.MaxSizeAntichain.coe_inf A B, maxSizeAntichain_lowerClosure_inf A B⟩,
   fun _ _ hA hB ↦ isMaxSizeAntichain_maximal_minimal_union hA hB,
   fun A B C ↦ ⟨inf_sup_left A B C, sup_inf_left A B C⟩,
   fun _ ↦ ⟨bot_le, le_top⟩⟩

end AntichainSubmodularityAndLattice

section GreeneKleitman

/-- A subset `S : Finset P` is a `k`-family if it contains no chain of cardinality `k + 1`
(equivalently, every chain `C ⊆ S` has `C.card ≤ k`). -/
def IsKFamily (P : Type*) [LE P] (k : ℕ) (S : Finset P) : Prop :=
  ∀ C : Finset P, C ⊆ S → IsChain (· ≤ ·) (C : Set P) → C.card ≤ k

theorem isKFamily_def (P : Type*) [LE P] (k : ℕ) (S : Finset P) :
    IsKFamily P k S ↔ ∀ C : Finset P, C ⊆ S → IsChain (· ≤ ·) (C : Set P) → C.card ≤ k :=
  Iff.rfl

theorem isKFamily_iff {P : Type*} [LE P] {k : ℕ} {S : Finset P} :
    IsKFamily P k S ↔ ∀ C : Finset P, C ⊆ S → IsChain (· ≤ ·) (C : Set P) → C.card ≤ k :=
  Iff.rfl

/-- A `0`-family is necessarily empty. -/
@[simp]
theorem isKFamily_zero_iff {P : Type*} [LE P] {S : Finset P} :
    IsKFamily P 0 S ↔ S = ∅ := by
  refine ⟨fun hS ↦ by
      by_contra hne; obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      have := hS {x} (Finset.singleton_subset_iff.mpr hx) (by simp); simp at this,
    by rintro rfl C hC _; simp [Finset.subset_empty.mp hC]⟩

/-- A `1`-family in a partial order is precisely an antichain. -/
theorem isKFamily_one_iff {P : Type*} [PartialOrder P] {S : Finset P} :
    IsKFamily P 1 S ↔ IsAntichain (· ≤ ·) (S : Set P) := by
  classical
  refine ⟨fun hS x hx y hy hne hxy ↦ ?_,
    fun hA C hCS hC ↦ Finset.card_le_one.mpr fun x hx y hy ↦ ?_⟩
  · have hch : IsChain (· ≤ ·) (({x, y} : Finset P) : Set P) := fun a ha b hb _ ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact Or.inl le_rfl | exact Or.inl hxy | exact Or.inr hxy
    have := hS {x, y} (Finset.insert_subset_iff.mpr ⟨hx, Finset.singleton_subset_iff.mpr hy⟩) hch
    rw [Finset.card_pair hne] at this; omega
  · by_contra hne
    exact (hC hx hy hne).elim (hA (hCS hx) (hCS hy) hne) (hA (hCS hy) (hCS hx) (Ne.symm hne))

/-- By Mirsky's theorem applied to the induced subposet on `S`, a finite subset `S` is a
`k`-family if and only if it is a union of at most `k` antichains. -/
theorem isKFamily_iff_exists_antichain_cover {P : Type*} [PartialOrder P] [DecidableEq P]
    {k : ℕ} {S : Finset P} :
    IsKFamily P k S ↔
      ∃ 𝒜 : Finset (Finset P), 𝒜.card ≤ k ∧
        (∀ A ∈ 𝒜, IsAntichain (· ≤ ·) (A : Set P)) ∧ 𝒜.biUnion id = S := by
  constructor
  · intro hS
    let Q := {x : P // x ∈ S}
    have hmax : PaperLib.Order.HigmanBourbakiDilworth.maxChainCard Q ≤ k := by
      obtain ⟨C₀, hC₀_ch, hC₀_card⟩ :=
        PaperLib.Order.HigmanBourbakiDilworth.exists_isChain_card_eq_maxChainCard Q
      rw [← hC₀_card, ← Finset.card_image_of_injective C₀ Subtype.val_injective]
      refine hS (C₀.image Subtype.val)
        (fun _ hx ↦ by rcases Finset.mem_image.mp hx with ⟨⟨_, hy⟩, _, rfl⟩; exact hy)
        (fun _ ha _ hb hab ↦ ?_)
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨_, ha', rfl⟩; rcases hb with ⟨_, hb', rfl⟩
      exact hC₀_ch ha' hb' (fun h ↦ hab (congrArg Subtype.val h))
    obtain ⟨𝒜₀, h𝒜₀_card, h𝒜₀_part⟩ :=
      PaperLib.Order.HigmanBourbakiDilworth.exists_antichain_partition_card_eq_maxChainCard (P := Q)
    have h𝒜₀_part' :=
      (PaperLib.Order.HigmanBourbakiDilworth.isAntichainPartition_iff Q 𝒜₀).mp h𝒜₀_part
    refine ⟨𝒜₀.image (fun A ↦ A.image Subtype.val),
      Finset.card_image_le.trans (h𝒜₀_card ▸ hmax), fun A hA ↦ ?_, ?_⟩
    · rcases Finset.mem_image.mp hA with ⟨A₀, hA₀, rfl⟩
      intro _ ha _ hb hab hle
      simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
      rcases ha with ⟨_, ha', rfl⟩; rcases hb with ⟨_, hb', rfl⟩
      exact (h𝒜₀_part'.1 A₀ hA₀).2 ha' hb' (fun h ↦ hab (congrArg Subtype.val h)) hle
    · ext x; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      refine ⟨fun ⟨_, ⟨_, _, rfl⟩, hx⟩ ↦ by
          rcases Finset.mem_image.mp hx with ⟨⟨_, hy⟩, _, rfl⟩; exact hy,
        fun hx ↦ let ⟨A₀, hA₀, hxA₀⟩ := h𝒜₀_part'.2.2 ⟨x, hx⟩
          ⟨A₀.image Subtype.val, ⟨A₀, hA₀, rfl⟩, Finset.mem_image.mpr ⟨⟨x, hx⟩, hxA₀, rfl⟩⟩⟩
  · rintro ⟨𝒜, hcard, hanti, rfl⟩ C hCsub hCch
    have hcov : C ⊆ 𝒜.biUnion (fun A ↦ C ∩ A) := fun x hx ↦ by
      rcases Finset.mem_biUnion.mp (hCsub hx) with ⟨A, hA, hxA⟩
      exact Finset.mem_biUnion.mpr ⟨A, hA, Finset.mem_inter.mpr ⟨hx, hxA⟩⟩
    calc C.card ≤ (𝒜.biUnion (fun A ↦ C ∩ A)).card := Finset.card_le_card hcov
      _ ≤ ∑ A ∈ 𝒜, (C ∩ A).card := Finset.card_biUnion_le
      _ ≤ ∑ _A ∈ 𝒜, 1 := Finset.sum_le_sum fun A hA ↦ Finset.card_le_one.mpr fun _ hx _ hy ↦
          inter_subsingleton_of_isChain_of_isAntichain hCch (hanti A hA)
            (by simpa [Finset.coe_inter] using hx) (by simpa [Finset.coe_inter] using hy)
      _ = 𝒜.card := by simp
      _ ≤ k := hcard

/-- The maximum cardinality of a `k`-family in a poset `P`. -/
noncomputable def kFamilyMaxCard (P : Type*) [LE P] (k : ℕ) : ℕ :=
  sSup {m : ℕ | ∃ S : Finset P, IsKFamily P k S ∧ S.card = m}

theorem kFamilyMaxCard_def (P : Type*) [LE P] (k : ℕ) :
    kFamilyMaxCard P k = sSup {m : ℕ | ∃ S : Finset P, IsKFamily P k S ∧ S.card = m} := by
  unfold kFamilyMaxCard; rfl

private lemma bddAbove_kFamilyCardSet (P : Type*) [LE P] [Finite P] (k : ℕ) :
    BddAbove {m : ℕ | ∃ S : Finset P, IsKFamily P k S ∧ S.card = m} := by
  have : Fintype P := Fintype.ofFinite P
  exact ⟨Fintype.card P, fun _ ⟨S, _, h⟩ ↦ h ▸ Finset.card_le_univ S⟩

private lemma nonempty_kFamilyCardSet (P : Type*) [LE P] (k : ℕ) :
    {m : ℕ | ∃ S : Finset P, IsKFamily P k S ∧ S.card = m}.Nonempty :=
  ⟨0, ∅, fun C hC _ ↦ by simp [Finset.subset_empty.mp hC], rfl⟩

/-- Every `k`-family has cardinality at most `kFamilyMaxCard P k`. -/
theorem card_le_kFamilyMaxCard {P : Type*} [LE P] [Finite P] {k : ℕ} {S : Finset P}
    (hS : IsKFamily P k S) : S.card ≤ kFamilyMaxCard P k :=
  le_csSup (bddAbove_kFamilyCardSet P k) ⟨S, hS, rfl⟩

/-- There exists a `k`-family attaining `kFamilyMaxCard P k`. -/
theorem exists_isKFamily_card_eq_kFamilyMaxCard (P : Type*) [LE P] [Finite P] (k : ℕ) :
    ∃ S : Finset P, IsKFamily P k S ∧ S.card = kFamilyMaxCard P k :=
  Nat.sSup_mem (nonempty_kFamilyCardSet P k) (bddAbove_kFamilyCardSet P k)

/-- The Greene--Kleitman `k`-norm `∑ C ∈ 𝒞, min k C.card` of a chain family `𝒞`. -/
def chainPartitionKSum {P : Type*} (k : ℕ) (𝒞 : Finset (Finset P)) : ℕ :=
  ∑ C ∈ 𝒞, min k C.card

theorem chainPartitionKSum_def {P : Type*} (k : ℕ) (𝒞 : Finset (Finset P)) :
    chainPartitionKSum k 𝒞 = ∑ C ∈ 𝒞, min k C.card := by
  unfold chainPartitionKSum; rfl

@[simp]
theorem chainPartitionKSum_empty {P : Type*} (k : ℕ) :
    chainPartitionKSum k (∅ : Finset (Finset P)) = 0 := by simp [chainPartitionKSum_def]

@[simp]
theorem chainPartitionKSum_zero {P : Type*} (𝒞 : Finset (Finset P)) :
    chainPartitionKSum 0 𝒞 = 0 := by simp [chainPartitionKSum_def]

/-- For `k = 1`, the `k`-norm sum of a chain partition equals its cardinality. -/
theorem chainPartitionKSum_one_of_isChainPartition {P : Type*} [LE P]
    {𝒞 : Finset (Finset P)} (h𝒞 : Order.IsChainPartition P 𝒞) :
    chainPartitionKSum 1 𝒞 = 𝒞.card := by
  rw [chainPartitionKSum_def, Finset.sum_congr rfl fun C hC ↦
    min_eq_left (Finset.one_le_card.mpr (h𝒞.1 C hC).1)]; simp

/-- Weak Greene--Kleitman duality: every `k`-family `S` has cardinality at most
`chainPartitionKSum k 𝒞` for any chain partition `𝒞` of `P`. -/
theorem card_le_chainPartitionKSum_of_isKFamily {P : Type*} [LE P] {k : ℕ}
    {S : Finset P} {𝒞 : Finset (Finset P)}
    (hS : IsKFamily P k S) (h𝒞 : Order.IsChainPartition P 𝒞) :
    S.card ≤ chainPartitionKSum k 𝒞 := by
  classical
  have hpart : S = 𝒞.biUnion (fun C ↦ S ∩ C) := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_inter]
    exact ⟨fun hxS ↦ let ⟨C, hC, hxC⟩ := h𝒞.2.2 x; ⟨C, hC, hxS, hxC⟩, fun ⟨_, _, hxS, _⟩ ↦ hxS⟩
  have hdisj : (𝒞 : Set (Finset P)).PairwiseDisjoint (fun C ↦ S ∩ C) := fun _ h₁ _ h₂ hne ↦
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      Finset.disjoint_left.mp (h𝒞.2.1 h₁ h₂ hne) (Finset.mem_inter.mp hx₁).2
        (Finset.mem_inter.mp hx₂).2
  rw [hpart, Finset.card_biUnion hdisj, chainPartitionKSum_def]
  exact Finset.sum_le_sum fun C hC ↦ le_min
    (hS (S ∩ C) Finset.inter_subset_left ((h𝒞.1 C hC).2.mono (by simp [Finset.coe_inter])))
    (Finset.card_le_card Finset.inter_subset_right)

private def IsWalk {V : Type*} (adj : V → V → Prop) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: t => adj u v ∧ IsWalk adj (v :: t)

private def walkWeight {V : Type*} (w : V → V → ℤ) : List V → ℤ
  | [] => 0
  | [_] => 0
  | u :: v :: t => w u v + walkWeight w (v :: t)

private def walkEdges {V : Type*} : List V → List (V × V)
  | [] => []
  | [_] => []
  | u :: v :: t => (u, v) :: walkEdges (v :: t)

private lemma isWalk_append_cons {V : Type*} {adj : V → V → Prop} {p q : List V} {x : V} :
    IsWalk adj (p ++ x :: q) ↔ IsWalk adj (p ++ [x]) ∧ IsWalk adj (x :: q) := by
  induction p with
  | nil => simp [IsWalk]
  | cons a t ih => cases t with
    | nil => simp [IsWalk]
    | cons b t' => simp only [List.cons_append, IsWalk, and_assoc]; rw [← List.cons_append,
        ← List.cons_append, ih]

private lemma walkWeight_append_cons {V : Type*} {w : V → V → ℤ} {p q : List V} {x : V} :
    walkWeight w (p ++ x :: q) = walkWeight w (p ++ [x]) + walkWeight w (x :: q) := by
  induction p with
  | nil => simp [walkWeight]
  | cons a t ih => cases t with
    | nil => simp [walkWeight]
    | cons b t' => simp only [List.cons_append, walkWeight, add_assoc]; rw [← List.cons_append,
        ← List.cons_append, ih]

private lemma walkEdges_map_fst {V : Type*} (p : List V) (x : V) :
    (walkEdges (p ++ [x])).map Prod.fst = p := by
  induction p with
  | nil => simp [walkEdges]
  | cons a t ih => cases t with
    | nil => simp [walkEdges]
    | cons b t' => simp only [List.cons_append, walkEdges, List.map_cons]; exact congrArg _ ih

private lemma walkEdges_map_snd {V : Type*} (a : V) (t : List V) :
    (walkEdges (a :: t)).map Prod.snd = t := by
  induction t generalizing a with
  | nil => simp [walkEdges]
  | cons b t' ih => simp only [walkEdges, List.map_cons]; exact congrArg (b :: ·) (ih b)

private lemma walkEdges_mem_adj {V : Type*} {adj : V → V → Prop} {p : List V}
    (hp : IsWalk adj p) {e : V × V} (he : e ∈ walkEdges p) : adj e.1 e.2 := by
  induction p with
  | nil => exact False.elim hp
  | cons u t ih => cases t with
    | nil => simp [walkEdges] at he
    | cons v t' => exact (List.mem_cons.mp he).elim (fun h ↦ h ▸ hp.1) (ih hp.2)

private lemma walkWeight_eq_sum_walkEdges {V : Type*} (w : V → V → ℤ) (p : List V) :
    walkWeight w p = ((walkEdges p).map (fun e ↦ w e.1 e.2)).sum := by
  induction p with
  | nil => simp [walkWeight, walkEdges]
  | cons u t ih => cases t with
    | nil => simp [walkWeight, walkEdges]
    | cons v t' => simp only [walkWeight, walkEdges, List.map_cons, List.sum_cons, ih]

private lemma exists_dup_split {V : Type*} {l : List V} (h : ¬ l.Nodup) :
    ∃ a x b c, l = a ++ x :: b ++ x :: c := by
  induction l with
  | nil => exact False.elim (h List.nodup_nil)
  | cons u t ih =>
    rw [List.nodup_cons] at h; push Not at h
    by_cases hu : u ∈ t
    · obtain ⟨b, c, rfl⟩ := List.append_of_mem hu; exact ⟨[], u, b, c, by simp⟩
    · obtain ⟨a, x, b, c, rfl⟩ := ih (h hu); exact ⟨u :: a, x, b, c, by simp⟩

private lemma walk_split_dup {V : Type*} {adj : V → V → Prop} {w : V → V → ℤ}
    {a b c : List V} {x : V} (hw : IsWalk adj (a ++ x :: b ++ x :: c)) :
    IsWalk adj (a ++ x :: c) ∧ IsWalk adj (x :: b ++ [x]) ∧
      walkWeight w (a ++ x :: b ++ x :: c) =
        walkWeight w (a ++ x :: c) + walkWeight w (x :: b ++ [x]) := by
  have h1 := isWalk_append_cons.mp
    (show IsWalk adj (a ++ x :: (b ++ x :: c)) by simpa [List.append_assoc] using hw)
  have h2 := (isWalk_append_cons (p := x :: b) (x := x) (q := c)).mp
    (by simpa [List.cons_append] using h1.2)
  refine ⟨isWalk_append_cons.mpr ⟨h1.1, h2.2⟩, h2.1, ?_⟩
  have hs1 : walkWeight w (a ++ x :: b ++ x :: c) =
      walkWeight w (a ++ [x]) + walkWeight w (x :: (b ++ x :: c)) := by
    simpa [List.append_assoc] using
      walkWeight_append_cons (w := w) (p := a) (x := x) (q := b ++ x :: c)
  have hs2 := walkWeight_append_cons (w := w) (p := x :: b) (x := x) (q := c)
  rw [List.cons_append] at hs2
  have hs3 := walkWeight_append_cons (w := w) (p := a) (x := x) (q := c); omega

private lemma closed_walk_nonneg {V : Type*} {adj : V → V → Prop} {w : V → V → ℤ}
    (hsimple : ∀ v t, IsWalk adj (v :: t ++ [v]) → (v :: t).Nodup →
      0 ≤ walkWeight w (v :: t ++ [v])) :
    ∀ n v (t : List V), t.length = n → IsWalk adj (v :: t ++ [v]) →
      0 ≤ walkWeight w (v :: t ++ [v]) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v t hlen hwalk
    by_cases hnd : (v :: t).Nodup
    · exact hsimple v t hwalk hnd
    · obtain ⟨a, x, b, c, hsplit⟩ := exists_dup_split hnd
      have heq : v :: t ++ [v] = a ++ x :: b ++ x :: (c ++ [v]) := by
        simp [hsplit, List.append_assoc]
      obtain ⟨hw2, hw1, hwt⟩ := walk_split_dup (w := w) (heq ▸ hwalk)
      have hlen_s : a.length + b.length + c.length + 1 = t.length := by
        have := congrArg List.length hsplit; simp only [List.length_cons,
          List.length_append] at this; omega
      have hc1 := ih b.length (by omega) x b rfl hw1
      have hc2 : 0 ≤ walkWeight w (a ++ x :: (c ++ [v])) := by
        cases a with
        | nil =>
          have hxv : v = x := by simpa using congrArg List.head? hsplit
          subst hxv; exact ih c.length (by omega) v c rfl (by simpa using hw2)
        | cons u a' =>
          have huv : v = u := by simpa using congrArg List.head? hsplit
          subst huv
          have hlen2 : (a' ++ x :: c).length < n := by
            simp only [List.length_cons, List.length_append] at hlen_s ⊢; omega
          simpa [List.append_assoc] using
            ih _ hlen2 v (a' ++ x :: c) rfl (by simpa [List.append_assoc] using hw2)
      rw [heq, hwt]; omega

private lemma exists_nodup_walk_from {V : Type*} {adj : V → V → Prop} {w : V → V → ℤ}
    (hclosed : ∀ v t, IsWalk adj (v :: t ++ [v]) → 0 ≤ walkWeight w (v :: t ++ [v])) :
    ∀ n u (t : List V), t.length = n → IsWalk adj (u :: t) →
      ∃ t' : List V, IsWalk adj (u :: t') ∧ (u :: t').Nodup ∧
        walkWeight w (u :: t') ≤ walkWeight w (u :: t) := by
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u t hlen hw
    by_cases hnd : (u :: t).Nodup
    · exact ⟨t, hw, hnd, le_rfl⟩
    · obtain ⟨a, x, b, c, hsplit⟩ := exists_dup_split hnd
      obtain ⟨hw_s, hw_c, hwt⟩ := walk_split_dup (w := w) (hsplit ▸ hw)
      have hcyc := hclosed x b hw_c
      have hlen_s : a.length + b.length + c.length + 1 = t.length := by
        have := congrArg List.length hsplit; simp only [List.length_cons,
          List.length_append] at this; omega
      cases a with
      | nil =>
        have hxu : u = x := by simpa using congrArg List.head? hsplit
        subst hxu
        obtain ⟨t', ht', hnd', hle'⟩ := ih c.length (by omega) u c rfl (by simpa using hw_s)
        exact ⟨t', ht', hnd', by rw [hsplit, hwt]; simp only [List.nil_append]; omega⟩
      | cons v a' =>
        have hvu : u = v := by simpa using congrArg List.head? hsplit
        subst hvu
        have hl : (a' ++ x :: c).length < n := by
          simp only [List.length_cons, List.length_append] at hlen_s ⊢; omega
        obtain ⟨t', ht', hnd', hle'⟩ := ih _ hl u (a' ++ x :: c) rfl (by simpa using hw_s)
        exact ⟨t', ht', hnd', by
          rw [hsplit, hwt]; simp only [List.cons_append] at hcyc ⊢; omega⟩

private noncomputable def bfDist {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (w : V → V → ℤ) : ℕ → V → ℤ
  | 0, _ => 0
  | n + 1, u =>
    (insert (bfDist adj w n u)
      ((Finset.univ.filter (fun v ↦ adj u v)).image (fun v ↦ w u v + bfDist adj w n v))).min'
      (Finset.insert_nonempty _ _)

private lemma bfDist_succ_le_edge {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (w : V → V → ℤ) (n : ℕ) {u v : V}
    (huv : adj u v) : bfDist adj w (n + 1) u ≤ w u v + bfDist adj w n v :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩, rfl⟩))

private lemma exists_walk_eq_bfDist {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (w : V → V → ℤ) :
    ∀ n u, ∃ t : List V, IsWalk adj (u :: t) ∧ walkWeight w (u :: t) = bfDist adj w n u := by
  intro n; induction n with
  | zero => exact fun u ↦ ⟨[], trivial, rfl⟩
  | succ n ih =>
    intro u
    rcases Finset.mem_insert.mp (Finset.min'_mem _ (Finset.insert_nonempty (bfDist adj w n u)
      ((Finset.univ.filter (fun v ↦ adj u v)).image (fun v ↦ w u v + bfDist adj w n v))))
      with hsame | himg
    · obtain ⟨t, ht, hwt⟩ := ih u; exact ⟨t, ht, hwt.trans hsame.symm⟩
    · rcases Finset.mem_image.mp himg with ⟨v, hv, heq⟩
      obtain ⟨t, ht, hwt⟩ := ih v
      exact ⟨v :: t, ⟨(Finset.mem_filter.mp hv).2, ht⟩, by simp [bfDist, walkWeight, hwt, heq]⟩

private lemma bfDist_le_walkWeight {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] (w : V → V → ℤ) :
    ∀ n u (t : List V), IsWalk adj (u :: t) → t.length ≤ n →
      bfDist adj w n u ≤ walkWeight w (u :: t) := by
  intro n; induction n with
  | zero => intro u t _ hlen; cases t <;> simp_all [bfDist, walkWeight]
  | succ n ih =>
    intro u t hw hlen; cases t with
    | nil =>
      exact (Finset.min'_le _ _ (Finset.mem_insert_self _ _)).trans (ih u [] trivial (by simp))
    | cons v t' =>
      have hih := ih v t' hw.2 (by simp at hlen; omega)
      exact (bfDist_succ_le_edge adj w n hw.1).trans (by simp [walkWeight]; linarith)

private lemma exists_potential_of_no_neg_simple_cycle {V : Type*} [Finite V]
    (adj : V → V → Prop) (w : V → V → ℤ)
    (hsimple : ∀ v t, IsWalk adj (v :: t ++ [v]) → (v :: t).Nodup →
      0 ≤ walkWeight w (v :: t ++ [v])) :
    ∃ π : V → ℤ, ∀ u v, adj u v → π v ≤ π u + w u v := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have hclosed := fun v t hw ↦ closed_walk_nonneg hsimple t.length v t rfl hw
  let N := Fintype.card V
  refine ⟨fun u ↦ -bfDist adj w N u, fun u v huv ↦ ?_⟩
  have hstab : bfDist adj w N u ≤ bfDist adj w (N + 1) u := by
    obtain ⟨t, ht, hwt⟩ := exists_walk_eq_bfDist adj w (N + 1) u
    obtain ⟨t', ht', hnd', hle'⟩ := exists_nodup_walk_from hclosed t.length u t rfl ht
    have hlen : t'.length ≤ N := by have := hnd'.length_le_card; simp at this; omega
    have := bfDist_le_walkWeight adj w N u t' ht' hlen; omega
  have := bfDist_succ_le_edge adj w N huv; dsimp only; omega

private abbrev NetV (P : Type*) := Unit ⊕ Unit ⊕ P ⊕ P

private def vSrc {P : Type*} : NetV P := Sum.inl ()

private def vSnk {P : Type*} : NetV P := Sum.inr (Sum.inl ())

private def vIn {P : Type*} (x : P) : NetV P := Sum.inr (Sum.inr (Sum.inl x))

private def vOut {P : Type*} (x : P) : NetV P := Sum.inr (Sum.inr (Sum.inr x))

private def isBaseEdge {P : Type*} [PartialOrder P] : NetV P → NetV P → Prop
  | Sum.inl (), Sum.inr (Sum.inr (Sum.inl _)) => True
  | Sum.inr (Sum.inr (Sum.inl x)), Sum.inr (Sum.inr (Sum.inr y)) => x = y
  | Sum.inr (Sum.inr (Sum.inr x)), Sum.inr (Sum.inr (Sum.inl y)) => x < y
  | Sum.inr (Sum.inr (Sum.inr _)), Sum.inr (Sum.inl ()) => True
  | _, _ => False

private def baseCost {P : Type*} (k : ℕ) : NetV P → NetV P → ℤ
  | Sum.inl (), Sum.inr (Sum.inr (Sum.inl _)) => (k : ℤ)
  | Sum.inr (Sum.inr (Sum.inl _)), Sum.inr (Sum.inr (Sum.inr _)) => -1
  | _, _ => 0

private lemma isBaseEdge_asymm {P : Type*} [PartialOrder P] {u v : NetV P}
    (h : isBaseEdge u v) : ¬ isBaseEdge v u := by
  rcases u with ⟨⟩ | ⟨⟩ | x | x <;> rcases v with ⟨⟩ | ⟨⟩ | y | y <;>
    simp only [isBaseEdge] at h ⊢ <;> try exact not_false
  · rintro hyx; subst h; exact lt_irrefl _ hyx
  · rintro rfl; exact lt_irrefl _ h

private lemma isBaseEdge_ne_src_snk {P : Type*} [PartialOrder P] {u v : NetV P}
    (h : isBaseEdge u v) : ¬ ((u = vSrc ∧ v = vSnk) ∨ (u = vSnk ∧ v = vSrc)) := by
  rcases u with ⟨⟩ | ⟨⟩ | x | x <;> rcases v with ⟨⟩ | ⟨⟩ | y | y <;>
    simp [isBaseEdge, vSrc, vSnk] at h ⊢

private def IsFlow {P : Type*} [PartialOrder P] [Fintype P] (f : NetV P → NetV P → Bool) : Prop :=
  (∀ u v, f u v = true → isBaseEdge u v) ∧
  (∀ v : NetV P, v ≠ vSrc → v ≠ vSnk →
    (∑ u : NetV P, if f u v = true then (1 : ℤ) else 0) =
      ∑ w : NetV P, if f v w = true then (1 : ℤ) else 0)

private def flowObj {P : Type*} [Fintype P] (k : ℕ) (f : NetV P → NetV P → Bool) : ℤ :=
  ∑ u : NetV P, ∑ v : NetV P, if f u v = true then baseCost k u v else 0

private def resArc {P : Type*} [PartialOrder P] (f : NetV P → NetV P → Bool)
    (u v : NetV P) : Prop :=
  (isBaseEdge u v ∧ f u v = false) ∨ (isBaseEdge v u ∧ f v u = true) ∨
    (u = vSrc ∧ v = vSnk) ∨ (u = vSnk ∧ v = vSrc)

private noncomputable def resCost {P : Type*} [PartialOrder P] (k : ℕ) : NetV P → NetV P → ℤ :=
  fun u v ↦
    let := Classical.dec (isBaseEdge u v); let := Classical.dec (isBaseEdge v u)
    if isBaseEdge u v then baseCost k u v else if isBaseEdge v u then -baseCost k v u else 0

private lemma simpleCycle_deg_eq {V : Type*} [Fintype V] [DecidableEq V]
    {v : V} {t : List V} (hnd : (v :: t).Nodup) (z : V) :
    (∑ u : V, if (u, z) ∈ (walkEdges (v :: t ++ [v])).toFinset then (1 : ℤ) else 0) =
      ∑ u : V, if (z, u) ∈ (walkEdges (v :: t ++ [v])).toFinset then (1 : ℤ) else 0 := by
  let edges := walkEdges (v :: t ++ [v])
  have hfst := walkEdges_map_fst (v :: t) v
  have hsnd : edges.map Prod.snd = t ++ [v] := by
    simpa [edges, List.cons_append] using walkEdges_map_snd v (t ++ [v])
  have hedg_nd : edges.Nodup := List.Nodup.of_map Prod.fst (hfst ▸ hnd)
  have hL : (∑ u : V, if (u, z) ∈ edges.toFinset then (1 : ℤ) else 0) =
      ∑ e ∈ edges.toFinset, if e.2 = z then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter,
      show Finset.univ.filter (fun u : V ↦ (u, z) ∈ edges.toFinset) =
        (edges.toFinset.filter (fun e : V × V ↦ e.2 = z)).image Prod.fst by ext u; simp,
      Finset.sum_image fun _ ha _ hb hab ↦ Prod.ext hab
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)]
  have hR : (∑ u : V, if (z, u) ∈ edges.toFinset then (1 : ℤ) else 0) =
      ∑ e ∈ edges.toFinset, if e.1 = z then (1 : ℤ) else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_filter,
      show Finset.univ.filter (fun u : V ↦ (z, u) ∈ edges.toFinset) =
        (edges.toFinset.filter (fun e : V × V ↦ e.1 = z)).image Prod.snd by ext u; simp,
      Finset.sum_image fun _ ha _ hb hab ↦ Prod.ext
        ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm) hab]
  rw [hL, hR, List.sum_toFinset _ hedg_nd, List.sum_toFinset _ hedg_nd]
  change (edges.map ((fun x : V ↦ if x = z then (1 : ℤ) else 0) ∘ Prod.snd)).sum =
    (edges.map ((fun x : V ↦ if x = z then (1 : ℤ) else 0) ∘ Prod.fst)).sum
  rw [← List.map_map, ← List.map_map, hsnd, hfst]; simp [List.map_append, add_comm]

private lemma no_neg_simple_cycle_of_min_flow {P : Type*} [PartialOrder P] [Fintype P]
    {k : ℕ} {f : NetV P → NetV P → Bool} (hf : IsFlow f)
    (hmin : ∀ f' : NetV P → NetV P → Bool, IsFlow f' → flowObj k f ≤ flowObj k f')
    {v : NetV P} {t : List (NetV P)}
    (hw : IsWalk (resArc f) (v :: t ++ [v])) (hnd : (v :: t).Nodup) :
    0 ≤ walkWeight (resCost k) (v :: t ++ [v]) := by
  classical
  let edges := walkEdges (v :: t ++ [v]); let E := edges.toFinset
  have hedg_nd : edges.Nodup := List.Nodup.of_map Prod.fst (walkEdges_map_fst (v :: t) v ▸ hnd)
  have hE_arc : ∀ u w, (u, w) ∈ E → resArc f u w := fun _ _ h ↦
    walkEdges_mem_adj hw (List.mem_toFinset.mp h)
  have hfwd : ∀ u w, (u, w) ∈ E → isBaseEdge u w → f u w = false := fun u w hmem hbe ↦
    (hE_arc u w hmem).elim (fun h ↦ h.2) fun h ↦ h.elim (fun hr ↦ (isBaseEdge_asymm hbe hr.1).elim)
      fun hss ↦ (isBaseEdge_ne_src_snk hbe hss).elim
  have hbwd : ∀ u w, (w, u) ∈ E → isBaseEdge u w → f u w = true := fun u w hmem hbe ↦
    (hE_arc w u hmem).elim (fun hr ↦ (isBaseEdge_asymm hbe hr.1).elim) fun h ↦ h.elim (fun h ↦ h.2)
      fun hss ↦ (isBaseEdge_ne_src_snk hbe (hss.elim (fun h ↦ Or.inr ⟨h.2, h.1⟩)
        (fun h ↦ Or.inl ⟨h.2, h.1⟩))).elim
  have hrev0 : ∀ a b, isBaseEdge a b → f b a = false := fun a b hbe ↦
    Bool.eq_false_iff.mpr fun h ↦ isBaseEdge_asymm hbe (hf.1 b a h)
  let f' : NetV P → NetV P → Bool := fun u w ↦
    if (u, w) ∈ E ∧ isBaseEdge u w then true
    else if (w, u) ∈ E ∧ isBaseEdge u w then false else f u w
  have hf'_flow : IsFlow f' := by
    refine ⟨fun u w h ↦ ?_, fun z hzS hzT ↦ ?_⟩
    · simp only [f'] at h; split_ifs at h with h1 h2
      · exact h1.2
      · exact hf.1 _ _ h
    · have hpt : ∀ u : NetV P,
          ((if f' u z = true then (1 : ℤ) else 0) - (if f u z = true then (1 : ℤ) else 0)) -
          ((if f' z u = true then (1 : ℤ) else 0) - (if f z u = true then (1 : ℤ) else 0)) =
          (if (u, z) ∈ E then (1 : ℤ) else 0) - (if (z, u) ∈ E then (1 : ℤ) else 0) := fun u ↦ by
        by_cases huz : (u, z) ∈ E
        · rcases hE_arc u z huz with ⟨hbe, hf0⟩ | ⟨hbe, hf1⟩ | hss | hss
          · have hnot : (z, u) ∉ E := fun hzu ↦ by have := hbwd u z hzu hbe; simp [hf0] at this
            simp [f', huz, hbe, hf0, hnot, isBaseEdge_asymm hbe, hrev0 u z hbe]
          · have hnot : (z, u) ∉ E := fun hzu ↦ by have := hfwd z u hzu hbe; simp [hf1] at this
            simp [f', huz, hbe, hf1, hnot, isBaseEdge_asymm hbe, hrev0 z u hbe]
          · exact False.elim (hzT hss.2)
          · exact False.elim (hzS hss.2)
        · by_cases hzu : (z, u) ∈ E
          · rcases hE_arc z u hzu with ⟨hbe, hf0⟩ | ⟨hbe, hf1⟩ | hss | hss
            · simp [f', huz, hzu, hbe, hf0, isBaseEdge_asymm hbe, hrev0 z u hbe]
            · simp [f', huz, hzu, hbe, hf1, isBaseEdge_asymm hbe, hrev0 u z hbe]
            · exact False.elim (hzS hss.1)
            · exact False.elim (hzT hss.1)
          · simp [f', huz, hzu]
      have hsum := Finset.sum_congr (s₁ := (Finset.univ : Finset (NetV P))) rfl (fun u _ ↦ hpt u)
      simp only [Finset.sum_sub_distrib] at hsum
      have := simpleCycle_deg_eq hnd z; have := hf.2 z hzS hzT; linarith
  have hobj_diff : flowObj k f' - flowObj k f = walkWeight (resCost k) (v :: t ++ [v]) := by
    have hpt : ∀ u w : NetV P,
        (if f' u w = true then baseCost k u w else 0) -
          (if f u w = true then baseCost k u w else 0) =
        (if (u, w) ∈ E ∧ isBaseEdge u w then baseCost k u w else 0) +
          (if (w, u) ∈ E ∧ isBaseEdge u w then -baseCost k u w else 0) := fun u w ↦ by
      by_cases h1 : (u, w) ∈ E ∧ isBaseEdge u w
      · have hf0 := hfwd u w h1.1 h1.2
        have h2 : ¬ ((w, u) ∈ E ∧ isBaseEdge u w) := fun h ↦ by
          have := hbwd u w h.1 h.2; simp [hf0] at this
        simp only [f']; split_ifs <;> simp_all
      · by_cases h2 : (w, u) ∈ E ∧ isBaseEdge u w
        · have hf1 := hbwd u w h2.1 h2.2; simp only [f']; split_ifs <;> simp_all
        · simp only [f']; split_ifs <;> simp_all
    have hsum1 : flowObj k f' - flowObj k f =
        (∑ u, ∑ w, if (u, w) ∈ E ∧ isBaseEdge u w then baseCost k u w else 0) +
        (∑ u, ∑ w, if (w, u) ∈ E ∧ isBaseEdge u w then -baseCost k u w else 0) := by
      simp only [flowObj, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun w _ ↦ hpt u w
    rw [hsum1, Finset.sum_comm (f := fun u w ↦
      if (w, u) ∈ E ∧ isBaseEdge u w then -baseCost k u w else 0), ← Finset.sum_add_distrib]
    have hcomb : ∀ u w : NetV P,
        (if (u, w) ∈ E ∧ isBaseEdge u w then baseCost k u w else 0) +
          (if (u, w) ∈ E ∧ isBaseEdge w u then -baseCost k w u else 0) =
        if (u, w) ∈ E then resCost k u w else 0 := fun u w ↦ by
      by_cases hmem : (u, w) ∈ E
      · by_cases hbe : isBaseEdge u w
        · simp [hmem, hbe, isBaseEdge_asymm hbe, resCost]
        · by_cases hrev : isBaseEdge w u <;> simp [hmem, hbe, hrev, resCost]
      · simp [hmem]
    calc _ = ∑ u : NetV P, ∑ w : NetV P, if (u, w) ∈ E then resCost k u w else 0 :=
          Finset.sum_congr rfl fun u _ ↦ by
            rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun w _ ↦ hcomb u w
      _ = ∑ e : NetV P × NetV P, if e ∈ E then resCost k e.1 e.2 else 0 := by
          rw [Fintype.sum_prod_type]
      _ = walkWeight (resCost k) (v :: t ++ [v]) := by
          rw [Finset.sum_ite_mem, Finset.univ_inter, walkWeight_eq_sum_walkEdges,
            List.sum_toFinset _ hedg_nd]
  have := hmin f' hf'_flow; linarith

private lemma exists_opt_flow_and_potential {P : Type*} [PartialOrder P] [Fintype P] (k : ℕ) :
    ∃ (f : NetV P → NetV P → Bool) (π : NetV P → ℤ),
      IsFlow f ∧ π vSrc = 0 ∧ π vSnk = 0 ∧
      ∀ u v, resArc f u v → π v ≤ π u + resCost k u v := by
  classical
  let flows : Finset (NetV P → NetV P → Bool) := Finset.univ.filter IsFlow
  have hzero : (fun _ _ ↦ false) ∈ flows :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ h ↦ by simp at h, fun _ _ _ ↦ by simp⟩
  obtain ⟨f, hfmem, hfmin⟩ := Finset.exists_min_image flows (flowObj k) ⟨_, hzero⟩
  have hf : IsFlow f := (Finset.mem_filter.mp hfmem).2
  have hmin : ∀ f', IsFlow f' → flowObj k f ≤ flowObj k f' :=
    fun f' hf' ↦ hfmin f' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf'⟩)
  obtain ⟨π₀, hπ₀⟩ := exists_potential_of_no_neg_simple_cycle (resArc f) (resCost k)
    (fun _ _ hw hnd ↦ no_neg_simple_cycle_of_min_flow hf hmin hw hnd)
  have hst := hπ₀ vSrc vSnk (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hts := hπ₀ vSnk vSrc (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
  have : resCost k (vSrc (P := P)) vSnk = 0 := by simp [resCost, isBaseEdge, vSrc, vSnk]
  have : resCost k (vSnk (P := P)) vSrc = 0 := by simp [resCost, isBaseEdge, vSrc, vSnk]
  exact ⟨f, fun v ↦ π₀ v - π₀ vSrc, hf, sub_self _, by dsimp only; omega,
    fun u v huv ↦ by have := hπ₀ u v huv; linarith⟩

private lemma flow_in_deg_eq {P : Type*} [PartialOrder P] [Fintype P]
    {f : NetV P → NetV P → Bool} (hf : IsFlow f) (x : P) :
    (∑ u : NetV P, if f u (vIn x) = true then (1 : ℤ) else 0) =
      if f (vIn x) (vOut x) = true then 1 else 0 := by
  rw [hf.2 (vIn x) (by simp [vIn, vSrc]) (by simp [vIn, vSnk]), Finset.sum_eq_single (vOut x)]
  · exact fun w _ hw ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by
      have hbe := hf.1 _ _ h; rcases w with ⟨⟩ | ⟨⟩ | y | y <;> simp only [vIn, isBaseEdge] at hbe
      exact hw (congrArg vOut hbe.symm))
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma flow_out_deg_eq {P : Type*} [PartialOrder P] [Fintype P]
    {f : NetV P → NetV P → Bool} (hf : IsFlow f) (x : P) :
    (∑ w : NetV P, if f (vOut x) w = true then (1 : ℤ) else 0) =
      if f (vIn x) (vOut x) = true then 1 else 0 := by
  rw [← hf.2 (vOut x) (by simp [vOut, vSrc]) (by simp [vOut, vSnk]), Finset.sum_eq_single (vIn x)]
  · exact fun u _ hu ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (by
      have hbe := hf.1 _ _ h; rcases u with ⟨⟩ | ⟨⟩ | y | y <;> simp only [vOut, isBaseEdge] at hbe
      exact hu (congrArg vIn hbe))
  · exact fun h ↦ False.elim (h (Finset.mem_univ _))

private lemma sum_ite_helpers {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    ((∑ a : α, if p a then (1 : ℤ) else 0) ≤ 1 → ∀ {a b}, p a → p b → a = b) ∧
    ((∑ a : α, if p a then (1 : ℤ) else 0) = 1 → ∃ a, p a) ∧
    (∀ a, p a → (1 : ℤ) ≤ ∑ x : α, if p x then (1 : ℤ) else 0) := by
  classical
  refine ⟨fun hle a b ha hb ↦ by
      by_contra hne
      have hge : (2 : ℤ) ≤ ∑ x : α, if p x then (1 : ℤ) else 0 :=
        calc (2 : ℤ) = ∑ x ∈ ({a, b} : Finset α), if p x then (1 : ℤ) else 0 := by
              rw [Finset.sum_pair hne]; simp [ha, hb]
          _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by
              split_ifs <;> omega
      omega,
    fun h1 ↦ by
      by_contra hall; push Not at hall
      have := Finset.sum_eq_zero (s := (Finset.univ : Finset α))
        (f := fun a ↦ if p a then (1 : ℤ) else 0) (fun a _ ↦ by simp [hall a])
      omega,
    fun a ha ↦ by
      simpa [ha] using Finset.single_le_sum (f := fun x : α ↦ if p x then (1 : ℤ) else 0)
        (fun _ _ ↦ by split_ifs <;> omega) (Finset.mem_univ a)⟩

private lemma reflTransGen_comparable_of_fwd {α : Type*} {r : α → α → Prop}
    (hfwd : ∀ a b c, r a b → r a c → b = c) {s x y : α}
    (hx : Relation.ReflTransGen r s x) (hy : Relation.ReflTransGen r s y) :
    Relation.ReflTransGen r x y ∨ Relation.ReflTransGen r y x := by
  induction hx with
  | refl => exact Or.inl hy
  | @tail a b _ hab ih =>
    exact ih.elim (fun hay ↦ (Relation.ReflTransGen.cases_head hay).elim
      (fun h ↦ h ▸ Or.inr (.single hab)) fun ⟨_, had, hdy⟩ ↦ Or.inl ((hfwd a b _ hab had) ▸ hdy))
      fun hya ↦ Or.inr (hya.tail hab)

private lemma reflTransGen_comparable_of_bwd {α : Type*} {r : α → α → Prop}
    (hbwd : ∀ a b c, r a c → r b c → a = b) {x y t : α}
    (hx : Relation.ReflTransGen r x t) (hy : Relation.ReflTransGen r y t) :
    Relation.ReflTransGen r x y ∨ Relation.ReflTransGen r y x := by
  induction hx using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inr hy
  | @head a b hab _ ih =>
    exact ih.elim (fun hby ↦ Or.inl (hby.head hab)) fun hyb ↦
      (Relation.ReflTransGen.cases_tail hyb).elim (fun h ↦ h ▸ Or.inl (.single hab))
        fun ⟨_, hyc, hcb⟩ ↦ Or.inr ((hbwd a _ b hab hcb) ▸ hyc)

/-- **Greene--Kleitman `k`-Family Duality Theorem**: for every finite poset `P` and `k : ℕ`, there
exist a `k`-family `S` and a chain partition `𝒞` of `P` with
`S.card = ∑ C ∈ 𝒞, min k C.card`. -/
theorem greeneKleitman_kFamily_duality (P : Type*) [PartialOrder P] [Finite P] (k : ℕ) :
    ∃ (S : Finset P) (𝒞 : Finset (Finset P)),
      IsKFamily P k S ∧ Order.IsChainPartition P 𝒞 ∧ S.card = chainPartitionKSum k 𝒞 := by
  classical
  have : Fintype P := Fintype.ofFinite P
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨∅, Finset.univ.image (fun x : P ↦ ({x} : Finset P)), by simp,
      ⟨fun C hC ↦ by rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩; exact ⟨⟨x, by simp⟩, by simp⟩,
       fun C₁ h₁ C₂ h₂ hne ↦ by
         rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
         rcases Finset.mem_image.mp h₂ with ⟨_, _, rfl⟩
         exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h),
       fun x ↦ ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩, by simp⟩⟩, by simp⟩
  obtain ⟨f, π, hf, hπS, hπT, hπ⟩ := exists_opt_flow_and_potential (P := P) k
  have hπe : ∀ u v c, resArc f u v → resCost (P := P) k u v = c → π v ≤ π u + c :=
    fun u v _ h hc ↦ hc ▸ hπ u v h
  have hin_eq := flow_in_deg_eq hf; have hout_eq := flow_out_deg_eq hf
  have hin_uniq : ∀ x u₁ u₂, f u₁ (vIn x) = true → f u₂ (vIn x) = true → u₁ = u₂ := fun x _ _ ↦
    (sum_ite_helpers (fun u ↦ f u (vIn x) = true)).1 (by rw [hin_eq x]; split_ifs <;> omega)
  have hout_uniq : ∀ x w₁ w₂, f (vOut x) w₁ = true → f (vOut x) w₂ = true → w₁ = w₂ := fun x _ _ ↦
    (sum_ite_helpers (fun w ↦ f (vOut x) w = true)).1 (by rw [hout_eq x]; split_ifs <;> omega)
  have hact_in : ∀ u x, f u (vIn x) = true → f (vIn x) (vOut x) = true := fun u x h ↦ by
    by_contra h0; have hsum := hin_eq x
    have := (sum_ite_helpers (fun u' ↦ f u' (vIn x) = true)).2.2 u h
    simp only [h0, ↓reduceIte] at hsum; omega
  have hact_out : ∀ x w, f (vOut x) w = true → f (vIn x) (vOut x) = true := fun x w h ↦ by
    by_contra h0; have hsum := hout_eq x
    have := (sum_ite_helpers (fun w' ↦ f (vOut x) w' = true)).2.2 w h
    simp only [h0, ↓reduceIte] at hsum; omega
  let step : P → P → Prop := fun x y ↦ f (vOut x) (vIn y) = true
  have hstep_lt : ∀ {x y}, step x y → x < y := fun h ↦ hf.1 _ _ h
  have hrtg_le : ∀ {x y}, Relation.ReflTransGen step x y → x ≤ y := fun h ↦ by
    induction h with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (le_of_lt (hstep_lt hstep))
  have hfwd : ∀ a b c, step a b → step a c → b = c := fun a b c hb hc ↦ by
    simpa [vIn] using hout_uniq a (vIn b) (vIn c) hb hc
  have hbwd : ∀ a b c, step a c → step b c → a = b := fun a b c ha hb ↦ by
    simpa [vOut] using hin_uniq c (vOut a) (vOut b) ha hb
  let roots := Finset.univ.filter (fun r : P ↦ f vSrc (vIn r) = true)
  let inactive := Finset.univ.filter (fun x : P ↦ f (vIn x) (vOut x) = false)
  let chainFrom : P → Finset P :=
    fun r ↦ Finset.univ.filter (fun x ↦ Relation.ReflTransGen step r x)
  have hchain_act : ∀ r ∈ roots, ∀ x ∈ chainFrom r, f (vIn x) (vOut x) = true := fun r hr x hx ↦
    (Relation.ReflTransGen.cases_tail (Finset.mem_filter.mp hx).2).elim
      (fun h ↦ hact_in vSrc x (h ▸ (Finset.mem_filter.mp hr).2)) fun ⟨p, _, hpx⟩ ↦ hact_in _ x hpx
  have hnot_root_rtg : ∀ {a b}, b ∈ roots → a ≠ b → ¬ Relation.ReflTransGen step a b :=
    fun hb hne hab ↦ (Relation.ReflTransGen.cases_tail hab).elim (fun h ↦ hne h.symm)
      fun ⟨p, _, hp⟩ ↦ by
        have := hin_uniq _ vSrc (vOut p) (Finset.mem_filter.mp hb).2 hp; simp [vSrc, vOut] at this
  have hchain_disj : ∀ {r₁ r₂}, r₁ ∈ roots → r₂ ∈ roots → r₁ ≠ r₂ →
      Disjoint (chainFrom r₁) (chainFrom r₂) := fun hr₁ hr₂ hne ↦
    Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
      (reflTransGen_comparable_of_bwd hbwd (Finset.mem_filter.mp hx₁).2
        (Finset.mem_filter.mp hx₂).2).elim (hnot_root_rtg hr₂ hne) (hnot_root_rtg hr₁ hne.symm)
  have hact_cov : ∀ x : P, f (vIn x) (vOut x) = true → ∃ r ∈ roots, x ∈ chainFrom r := by
    intro x; induction x using WellFoundedLT.induction with
    | ind x ih =>
      intro hx
      obtain ⟨u, hu⟩ := (sum_ite_helpers (fun u ↦ f u (vIn x) = true)).2.1
        (by rw [hin_eq x, hx]; rfl)
      have hbe := hf.1 u (vIn x) hu
      rcases u with ⟨⟩ | ⟨⟩ | y | y
      · exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hu⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ x, .refl⟩⟩
      · simp [isBaseEdge] at hbe
      · simp [isBaseEdge, vIn] at hbe
      · obtain ⟨r, hr, hy⟩ := ih y hbe (hact_out y (vIn x) hu)
        exact ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ x,
          (Finset.mem_filter.mp hy).2.tail hu⟩⟩
  let 𝒞_act := roots.image chainFrom; let 𝒞_inact := inactive.image (fun x ↦ ({x} : Finset P))
  let 𝒞 := 𝒞_act ∪ 𝒞_inact
  have hdisj_ri : ∀ r ∈ roots, ∀ x ∈ inactive, Disjoint (chainFrom r) {x} := fun r hr x hx ↦
    Finset.disjoint_singleton_right.mpr fun hxr ↦ by
      have := hchain_act r hr x hxr; have hx0 := (Finset.mem_filter.mp hx).2; simp [hx0] at this
  have h𝒞_disj : Disjoint 𝒞_act 𝒞_inact := Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    rcases Finset.mem_image.mp h₁ with ⟨r, hr, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨x, hx, heq⟩
    exact Finset.disjoint_singleton_right.mp (hdisj_ri r hr x hx) (heq.symm ▸ by simp)
  have h𝒞_part : Order.IsChainPartition P 𝒞 := by
    refine ⟨fun C hC ↦ ?_, fun C₁ h₁ C₂ h₂ hne ↦ ?_, fun x ↦ ?_⟩
    · rcases Finset.mem_union.mp hC with hC | hC
      · rcases Finset.mem_image.mp hC with ⟨r, _, rfl⟩
        exact ⟨⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, .refl⟩⟩, fun _ ha _ hb _ ↦
          (reflTransGen_comparable_of_fwd hfwd
            (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2).imp hrtg_le hrtg_le⟩
      · rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩; exact ⟨⟨x, by simp⟩, by simp⟩
    · rcases Finset.mem_union.mp h₁ with h1 | h1 <;> rcases Finset.mem_union.mp h₂ with h2 | h2
      · rcases Finset.mem_image.mp h1 with ⟨r₁, hr₁, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r₂, hr₂, rfl⟩
        exact hchain_disj hr₁ hr₂ (fun h ↦ hne (congrArg chainFrom h))
      · rcases Finset.mem_image.mp h1 with ⟨r, hr, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨x, hx, rfl⟩; exact hdisj_ri r hr x hx
      · rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨r, hr, rfl⟩; exact (hdisj_ri r hr x hx).symm
      · rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨_, _, rfl⟩
        exact Finset.disjoint_singleton.mpr fun h ↦ hne (congrArg _ h)
    · by_cases hx : f (vIn x) (vOut x) = true
      · obtain ⟨r, hr, hxr⟩ := hact_cov x hx
        exact ⟨chainFrom r, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r, hr, rfl⟩), hxr⟩
      · exact ⟨{x}, Finset.mem_union_right _ (Finset.mem_image.mpr
          ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, Bool.eq_false_iff.mpr hx⟩, rfl⟩), by simp⟩
  have h𝒞_ksum : chainPartitionKSum k 𝒞 ≤ k * roots.card + inactive.card := by
    rw [chainPartitionKSum_def, Finset.sum_union h𝒞_disj]
    have h1 : ∑ C ∈ 𝒞_act, min k C.card ≤ k * roots.card := by
      calc ∑ C ∈ 𝒞_act, min k C.card ≤ ∑ _C ∈ 𝒞_act, k :=
        Finset.sum_le_sum fun _ _ ↦ min_le_left _ _
        _ ≤ roots.card * k := by simpa using Nat.mul_le_mul_right k Finset.card_image_le
        _ = k * roots.card := Nat.mul_comm _ _
    have h2 : ∑ C ∈ 𝒞_inact, min k C.card ≤ inactive.card := by
      rw [Finset.sum_congr rfl (g := fun _ ↦ 1) fun C hC ↦ by
        rcases Finset.mem_image.mp hC with ⟨x, _, rfl⟩; simp [min_eq_right (Nat.succ_le_of_lt hk)]]
      simpa using Finset.card_image_le (f := fun x : P ↦ ({x} : Finset P)) (s := inactive)
    omega
  have hpick_ex : ∀ r ∈ roots, ∀ j < k,
      ∃ x ∈ chainFrom r, π (vOut x) = (j : ℤ) ∧ (j : ℤ) + 1 ≤ π (vIn x) := by
    intro r hr j hj
    obtain ⟨last, hlast⟩ := Finset.exists_maximal
      (s := chainFrom r) ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, .refl⟩⟩
    have hlast_snk : f (vOut last) vSnk = true := by
      obtain ⟨w, hw⟩ := (sum_ite_helpers (fun w ↦ f (vOut last) w = true)).2.1
        (by rw [hout_eq last, hchain_act r hr last hlast.prop]; rfl)
      have hbe := hf.1 (vOut last) w hw
      rcases w with ⟨⟩ | ⟨⟩ | y | y
      · simp [isBaseEdge, vOut] at hbe
      · exact hw
      · have hyC : y ∈ chainFrom r :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hlast.prop).2.tail hw⟩
        exact False.elim ((lt_irrefl last) (lt_of_lt_of_le hbe (hlast.le_of_ge hyC (le_of_lt hbe))))
      · simp [isBaseEdge, vOut] at hbe
    have hlast_π : π (vOut last) ≤ (j : ℤ) := by
      have := hπe vSnk (vOut last) 0 (Or.inr (Or.inl ⟨trivial, hlast_snk⟩))
        (by simp [resCost, isBaseEdge, baseCost, vSnk, vOut]); omega
    let T := (chainFrom r).filter (fun x ↦ π (vOut x) ≤ (j : ℤ))
    obtain ⟨m, hm⟩ := Finset.exists_minimal (s := T)
      ⟨last, Finset.mem_filter.mpr ⟨hlast.prop, hlast_π⟩⟩
    have hmC := (Finset.mem_filter.mp hm.prop).1; have hm_le := (Finset.mem_filter.mp hm.prop).2
    have hm_in : (j : ℤ) + 1 ≤ π (vIn m) := by
      rcases Relation.ReflTransGen.cases_tail (Finset.mem_filter.mp hmC).2 with rfl | ⟨p, hp, hpm⟩
      · have := hπe (vIn m) vSrc (-(k : ℤ)) (Or.inr (Or.inl ⟨trivial, (Finset.mem_filter.mp hr).2⟩))
          (by simp [resCost, isBaseEdge, baseCost, vIn, vSrc]); omega
      · have hplt : p < m := hstep_lt hpm
        have hp_gt : (j : ℤ) + 1 ≤ π (vOut p) := by
          by_contra hle
          have hpT : p ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩, by omega⟩
          exact (lt_irrefl p) (lt_of_lt_of_le hplt (hm.le_of_le hpT (le_of_lt hplt)))
        have := hπe (vIn m) (vOut p) 0 (Or.inr (Or.inl ⟨hplt, hpm⟩))
          (by simp [resCost, isBaseEdge, baseCost, vIn, vOut, hplt, ne_of_gt hplt]); omega
    have hm_out : π (vIn m) ≤ π (vOut m) + 1 :=
      hπe (vOut m) (vIn m) 1 (Or.inr (Or.inl ⟨rfl, hchain_act r hr m hmC⟩))
        (by simp [resCost, isBaseEdge, baseCost, vOut, vIn])
    exact ⟨m, hmC, by omega, hm_in⟩
  let pick : P → ℕ → P := fun r j ↦
    if h : r ∈ roots ∧ j < k then Classical.choose (hpick_ex r h.1 j h.2) else r
  have hpick_spec : ∀ r ∈ roots, ∀ j < k,
      pick r j ∈ chainFrom r ∧ π (vOut (pick r j)) = (j : ℤ) ∧
        (j : ℤ) + 1 ≤ π (vIn (pick r j)) := fun r hr j hj ↦ by
    simp only [pick, hr, hj, and_self, ↓reduceDIte]
    exact Classical.choose_spec (hpick_ex r hr j hj)
  have hpick_inj : ∀ j < k, Set.InjOn (fun r ↦ pick r j) (roots : Set P) :=
    fun j hj r₁ hr₁ r₂ hr₂ heq ↦ by
      by_contra hne; have heq' : pick r₁ j = pick r₂ j := heq
      exact Finset.disjoint_left.mp (hchain_disj hr₁ hr₂ hne) (hpick_spec r₁ hr₁ j hj).1
        (heq' ▸ (hpick_spec r₂ hr₂ j hj).1)
  let A : ℕ → Finset P := fun j ↦
    inactive.filter (fun x ↦ π (vOut x) = (j : ℤ)) ∪ roots.image (fun r ↦ pick r j)
  have hA_πout : ∀ j < k, ∀ x ∈ A j, π (vOut x) = (j : ℤ) := fun j hj x hx ↦
    (Finset.mem_union.mp hx).elim (fun h ↦ (Finset.mem_filter.mp h).2) fun h ↦ by
      rcases Finset.mem_image.mp h with ⟨r, hr, rfl⟩; exact (hpick_spec r hr j hj).2.1
  have hA_πin : ∀ j < k, ∀ x ∈ A j, (j : ℤ) + 1 ≤ π (vIn x) := fun j hj x hx ↦ by
    rcases Finset.mem_union.mp hx with h | h
    · have := hπe (vIn x) (vOut x) (-1)
        (Or.inl ⟨rfl, (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2⟩)
        (by simp [resCost, isBaseEdge, baseCost, vIn, vOut])
      have := (Finset.mem_filter.mp h).2; omega
    · rcases Finset.mem_image.mp h with ⟨r, hr, rfl⟩; exact (hpick_spec r hr j hj).2.2
  have hA_anti : ∀ j < k, IsAntichain (· ≤ ·) (A j : Set P) := fun j hj x hx y hy hne hxy ↦ by
    have hlt : x < y := lt_of_le_of_ne hxy hne
    by_cases hstep : f (vOut x) (vIn y) = true
    · have hxact := hact_out x (vIn y) hstep; have hyact := hact_in (vOut x) y hstep
      have hmem_img : ∀ z ∈ A j, f (vIn z) (vOut z) = true →
          z ∈ roots.image (fun r ↦ pick r j) := fun z hz hact ↦ (Finset.mem_union.mp hz).elim
        (fun h ↦ by have h0 :=
          (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2; simp [h0] at hact)
        id
      rcases Finset.mem_image.mp (hmem_img x hx hxact) with ⟨r₁, hr₁, rfl⟩
      rcases Finset.mem_image.mp (hmem_img y hy hyact) with ⟨r₂, hr₂, rfl⟩
      have h1 := (Finset.mem_filter.mp (hpick_spec r₁ hr₁ j hj).1).2
      have hr_eq : r₁ = r₂ := by
        by_contra hrne
        exact Finset.disjoint_left.mp (hchain_disj hr₁ hr₂ hrne)
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1.tail hstep⟩) (hpick_spec r₂ hr₂ j hj).1
      subst hr_eq; exact hne rfl
    · have := hπe (vOut x) (vIn y) 0 (Or.inl ⟨hlt, Bool.eq_false_iff.mpr hstep⟩)
        (by simp [resCost, isBaseEdge, baseCost, vOut, vIn, hlt])
      have := hA_πout j hj x hx; have := hA_πin j hj y hy; omega
  let S : Finset P := (Finset.range k).biUnion A
  have hS_kf : IsKFamily P k S := by
    rw [isKFamily_iff_exists_antichain_cover]
    refine ⟨(Finset.range k).image A, Finset.card_image_le.trans (by simp), fun B hB ↦ ?_,
      by ext x; simp [S]⟩
    rcases Finset.mem_image.mp hB with ⟨j, hj, rfl⟩; exact hA_anti j (Finset.mem_range.mp hj)
  have hS_card : S.card = inactive.card + k * roots.card := by
    have hdisj : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint A := fun j₁ h₁ j₂ h₂ hne ↦
      Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
        hne (Int.ofNat.inj ((hA_πout j₁ (Finset.mem_range.mp h₁) x hx₁).symm.trans
          (hA_πout j₂ (Finset.mem_range.mp h₂) x hx₂)))
    rw [Finset.card_biUnion hdisj]
    have hterm : ∀ j ∈ Finset.range k,
        (A j).card = (inactive.filter (fun x ↦ π (vOut x) = (j : ℤ))).card + roots.card := by
      intro j hj; have hjlt := Finset.mem_range.mp hj
      have hd : Disjoint (inactive.filter (fun x ↦ π (vOut x) = (j : ℤ)))
          (roots.image (fun r ↦ pick r j)) := Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
        rcases Finset.mem_image.mp hx₂ with ⟨r, hr, rfl⟩
        exact Finset.disjoint_singleton_right.mp (hdisj_ri r hr _ (Finset.mem_filter.mp hx₁).1)
          (hpick_spec r hr j hjlt).1
      rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injOn (hpick_inj j hjlt)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
      smul_eq_mul]
    congr 1
    have hpart_inact : inactive =
        (Finset.range k).biUnion (fun j ↦ inactive.filter (fun x ↦ π (vOut x) = (j : ℤ))) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      refine ⟨fun hx ↦ ?_, fun ⟨_, _, hx, _⟩ ↦ hx⟩
      have hx0 := (Finset.mem_filter.mp hx).2
      have hf_src : f vSrc (vIn x) = false := Bool.eq_false_iff.mpr fun h ↦ by
        have := hact_in vSrc x h; simp [hx0] at this
      have hf_snk : f (vOut x) vSnk = false := Bool.eq_false_iff.mpr fun h ↦ by
        have := hact_out x vSnk h; simp [hx0] at this
      have := hπe vSrc (vIn x) (k : ℤ) (Or.inl ⟨trivial, hf_src⟩)
        (by simp [resCost, isBaseEdge, baseCost, vSrc, vIn])
      have := hπe (vIn x) (vOut x) (-1) (Or.inl ⟨rfl, hx0⟩)
        (by simp [resCost, isBaseEdge, baseCost, vIn, vOut])
      have := hπe (vOut x) vSnk 0 (Or.inl ⟨trivial, hf_snk⟩)
        (by simp [resCost, isBaseEdge, baseCost, vOut, vSnk])
      exact ⟨(π (vOut x)).toNat, by omega, hx, by omega⟩
    have hdisj_inact : ((Finset.range k : Finset ℕ) : Set ℕ).PairwiseDisjoint
        (fun j ↦ inactive.filter (fun x ↦ π (vOut x) = (j : ℤ))) := fun j₁ _ j₂ _ hne ↦
      Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        hne (Int.ofNat.inj ((Finset.mem_filter.mp hx₁).2.symm.trans (Finset.mem_filter.mp hx₂).2))
    rw [← Finset.card_biUnion hdisj_inact, ← hpart_inact]
  have hweak := card_le_chainPartitionKSum_of_isKFamily hS_kf h𝒞_part
  exact ⟨S, 𝒞, hS_kf, h𝒞_part, by omega⟩

/-- Minimax formulation of Greene--Kleitman duality:
`kFamilyMaxCard P k = sInf {m | ∃ 𝒞, Order.IsChainPartition P 𝒞 ∧ chainPartitionKSum k 𝒞 = m}`. -/
theorem kFamilyMaxCard_eq_sInf_chainPartitionKSum (P : Type*) [PartialOrder P] [Finite P]
    (k : ℕ) :
    kFamilyMaxCard P k =
      sInf {m : ℕ | ∃ 𝒞 : Finset (Finset P),
        Order.IsChainPartition P 𝒞 ∧ chainPartitionKSum k 𝒞 = m} := by
  obtain ⟨S, 𝒞, hS, h𝒞, heq⟩ := greeneKleitman_kFamily_duality P k
  have hmem : chainPartitionKSum k 𝒞 ∈ {m : ℕ | ∃ 𝒞' : Finset (Finset P),
      Order.IsChainPartition P 𝒞' ∧ chainPartitionKSum k 𝒞' = m} := ⟨𝒞, h𝒞, rfl⟩
  refine le_antisymm ?_ ((Nat.sInf_le hmem).trans (heq ▸ card_le_kFamilyMaxCard hS))
  obtain ⟨S', hS', hS'_card⟩ := exists_isKFamily_card_eq_kFamilyMaxCard P k
  exact hS'_card ▸ le_csInf ⟨_, hmem⟩ fun _ ⟨_, h𝒞', h⟩ ↦
    h ▸ card_le_chainPartitionKSum_of_isKFamily hS' h𝒞'

/-- Specialization at `k = 1`: `kFamilyMaxCard P 1 = Order.antichainWidth P`. -/
theorem kFamilyMaxCard_one_eq_antichainWidth (P : Type*) [PartialOrder P] [Fintype P] :
    kFamilyMaxCard P 1 = Order.antichainWidth P := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hSc⟩ := exists_isKFamily_card_eq_kFamilyMaxCard P 1
    exact hSc ▸ Order.card_le_antichainWidth (P := P) (isKFamily_one_iff.mp hS)
  · obtain ⟨A, hA, hAc⟩ := Order.exists_isAntichain_card_eq_antichainWidth (P := P)
    exact hAc ▸ card_le_kFamilyMaxCard (isKFamily_one_iff.mpr hA)

/-- Specialization of Greene--Kleitman duality at `k = 1` recovers Dilworth's theorem:
`kFamilyMaxCard P 1 = Order.antichainWidth P = Order.minChainCover P`. -/
theorem greeneKleitman_one_eq_dilworth (P : Type*) [PartialOrder P] [Fintype P] :
    kFamilyMaxCard P 1 = Order.antichainWidth P ∧
      kFamilyMaxCard P 1 = Order.minChainCover P ∧
      ∃ (A : Finset P) (𝒞 : Finset (Finset P)),
        IsAntichain (· ≤ ·) (A : Set P) ∧ Order.IsChainPartition P 𝒞 ∧ A.card = 𝒞.card := by
  have h1 := kFamilyMaxCard_one_eq_antichainWidth P
  obtain ⟨S, 𝒞, hS, h𝒞, heq⟩ := greeneKleitman_kFamily_duality P 1
  exact ⟨h1, h1.trans (Order.minChainCover_eq_antichainWidth P).symm, S, 𝒞,
    isKFamily_one_iff.mp hS, h𝒞, heq.trans (chainPartitionKSum_one_of_isChainPartition h𝒞)⟩

end GreeneKleitman

section MirskyDuality

/-- Mirsky's dual height = minimum antichain partition theorem together with the existence of a
maximum chain meeting every antichain in an optimal antichain partition in exactly one
element. -/
theorem mirskyHeight_minAntichainPartition_eq (P : Type*) [PartialOrder P] [Fintype P]
    [DecidableEq P] :
    PaperLib.Order.HigmanBourbakiDilworth.maxChainCard P =
      PaperLib.Order.HigmanBourbakiDilworth.minAntichainCover P ∧
    ∃ (C : Finset P) (𝒜 : Finset (Finset P)),
      IsChain (· ≤ ·) (C : Set P) ∧
      PaperLib.Order.HigmanBourbakiDilworth.IsAntichainPartition P 𝒜 ∧
      C.card = PaperLib.Order.HigmanBourbakiDilworth.maxChainCard P ∧
      𝒜.card = PaperLib.Order.HigmanBourbakiDilworth.minAntichainCover P ∧
      C.card = 𝒜.card ∧
      ∀ A ∈ 𝒜, (C ∩ A).card = 1 := by
  have hmirsky := PaperLib.Order.HigmanBourbakiDilworth.mirsky_height_eq_minAntichainCover P
  obtain ⟨C, hC_chain, hC_card⟩ :=
    PaperLib.Order.HigmanBourbakiDilworth.exists_isChain_card_eq_maxChainCard P
  obtain ⟨𝒜, h𝒜_card, h𝒜_part⟩ :=
    PaperLib.Order.HigmanBourbakiDilworth.exists_antichain_partition_card_eq_maxChainCard (P := P)
  have h𝒜_part' :=
    (PaperLib.Order.HigmanBourbakiDilworth.isAntichainPartition_iff P 𝒜).mp h𝒜_part
  refine ⟨hmirsky, C, 𝒜, hC_chain, h𝒜_part, hC_card, h𝒜_card.trans hmirsky,
    hC_card.trans h𝒜_card.symm, fun A hA ↦ ?_⟩
  have hle1 : ∀ B ∈ 𝒜, (C ∩ B).card ≤ 1 := fun B hB ↦ Finset.card_le_one.mpr fun _ hx _ hy ↦
    inter_subsingleton_of_isChain_of_isAntichain hC_chain (h𝒜_part'.1 B hB).2
      (by simpa [Finset.coe_inter] using hx) (by simpa [Finset.coe_inter] using hy)
  have hsum : ∑ B ∈ 𝒜, (C ∩ B).card = C.card := by
    have hdisj : (𝒜 : Set (Finset P)).PairwiseDisjoint (fun B ↦ C ∩ B) :=
      fun _ h₁ _ h₂ hne ↦ Finset.disjoint_left.mpr fun _ hx₁ hx₂ ↦
        Finset.disjoint_left.mp (h𝒜_part'.2.1 h₁ h₂ hne) (Finset.mem_inter.mp hx₁).2
          (Finset.mem_inter.mp hx₂).2
    rw [← Finset.card_biUnion hdisj]; congr 1; ext x; simp only [Finset.mem_biUnion,
      Finset.mem_inter]
    exact ⟨fun ⟨_, _, hxC, _⟩ ↦ hxC, fun hxC ↦
      let ⟨B, hB, hxB⟩ := h𝒜_part'.2.2 x; ⟨B, hB, hxC, hxB⟩⟩
  have hsum_eq : ∑ B ∈ 𝒜, (C ∩ B).card = ∑ _B ∈ 𝒜, 1 := by
    rw [hsum, Finset.sum_const, smul_eq_mul, mul_one, hC_card, h𝒜_card]
  by_contra hne
  have := Finset.sum_lt_sum hle1 ⟨A, hA, lt_of_le_of_ne (hle1 A hA) hne⟩; omega

end MirskyDuality

section LYMSperner

/-- The Lubell--Yamamoto--Meshalkin (LYM) inequality for antichains in the Boolean lattice
`Finset (Fin n)`: `∑ A ∈ ℱ, (n.choose A.card)⁻¹ ≤ 1`. -/
theorem lubellYamamotoMeshalkin_chainWeight_leOne {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ∑ A ∈ ℱ, ((n.choose A.card : ℝ))⁻¹ ≤ 1 :=
  Optimization.LovaszSpernerOrnstein.lym_antichain_sum_le_one hℱ

/-- Equality characterization in the LYM inequality: an antichain in `Finset (Fin n)` has unit
LYM weight iff it is a full uniform level `Finset.powersetCard r Finset.univ` for some `r ≤ n`. -/
theorem lubellYamamotoMeshalkin_chainWeight_eq_one_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ∑ A ∈ ℱ, ((n.choose A.card : ℝ))⁻¹ = 1 ↔
      ∃ r ≤ n, ℱ = Finset.powersetCard r Finset.univ :=
  Optimization.LovaszSpernerOrnstein.lym_antichain_sum_eq_one_iff hℱ

/-- Sperner's theorem: every antichain in `Finset (Fin n)` has cardinality at most
`n.choose (n / 2)`. -/
theorem spernerMiddleLayer_card_le {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ℱ.card ≤ n.choose (n / 2) :=
  Optimization.LovaszSpernerOrnstein.sperner_antichain_card_le_centralBinom hℱ

/-- Sharp middle-layer equality characterization for Sperner's theorem (covering both even and odd
`n`). -/
theorem spernerMiddleLayer_eq_iff {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) :
    ℱ.card = n.choose (n / 2) ↔
      ℱ = Finset.powersetCard (n / 2) Finset.univ ∨
        ℱ = Finset.powersetCard ((n + 1) / 2) Finset.univ :=
  Optimization.LovaszSpernerOrnstein.sperner_antichain_card_eq_iff hℱ

/-- For even `n`, the middle layer `Finset.powersetCard (n / 2) Finset.univ` is the unique
maximum-cardinality antichain. -/
theorem spernerMiddleLayer_eq_iff_of_even {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) (heven : Even n) :
    ℱ.card = n.choose (n / 2) ↔ ℱ = Finset.powersetCard (n / 2) Finset.univ :=
  Optimization.LovaszSpernerOrnstein.sperner_antichain_card_eq_iff_of_even hℱ heven

/-- For odd `n`, the two middle layers `n / 2` and `n / 2 + 1` are the exact maximum-cardinality
antichains. -/
theorem spernerMiddleLayer_eq_iff_of_odd {n : ℕ} {ℱ : Finset (Finset (Fin n))}
    (hℱ : IsAntichain (· ⊆ ·) (ℱ : Set (Finset (Fin n)))) (hodd : Odd n) :
    ℱ.card = n.choose (n / 2) ↔
      ℱ = Finset.powersetCard (n / 2) Finset.univ ∨
        ℱ = Finset.powersetCard (n / 2 + 1) Finset.univ :=
  Optimization.LovaszSpernerOrnstein.sperner_antichain_card_eq_iff_of_odd hℱ hodd

end LYMSperner

section Witnesses

private lemma isChainPartition_pair {P : Type*} [LE P] [DecidableEq P]
    {C₁ C₂ : Finset P} (h1ne : C₁.Nonempty) (h2ne : C₂.Nonempty)
    (h1ch : IsChain (· ≤ ·) (C₁ : Set P)) (h2ch : IsChain (· ≤ ·) (C₂ : Set P))
    (hdisj : Disjoint C₁ C₂) (hcov : ∀ x : P, x ∈ C₁ ∨ x ∈ C₂) :
    Order.IsChainPartition P {C₁, C₂} := by
  refine ⟨fun C hC ↦ (Finset.mem_insert.mp hC).elim (fun h ↦ h ▸ ⟨h1ne, h1ch⟩)
      fun h ↦ Finset.mem_singleton.mp h ▸ ⟨h2ne, h2ch⟩,
    fun A hA B hB hne ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at hA hB
      rcases hA with rfl | rfl <;> rcases hB with rfl | rfl <;>
        first | exact False.elim (hne rfl) | exact hdisj | exact hdisj.symm,
    fun x ↦ (hcov x).elim (fun hx ↦ ⟨C₁, by simp, hx⟩) (fun hx ↦ ⟨C₂, by simp, hx⟩)⟩

private lemma isChainPartition_sum_linear (α β : Type*) [LinearOrder α] [LinearOrder β]
    [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] :
    Order.IsChainPartition (α ⊕ β) {Finset.univ.image Sum.inl, Finset.univ.image Sum.inr} :=
  isChainPartition_pair (Finset.univ_nonempty.image _) (Finset.univ_nonempty.image _)
    (fun _ ha _ hb _ ↦ by
      rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩
      exact (le_total a b).imp Sum.inl_le_inl_iff.mpr Sum.inl_le_inl_iff.mpr)
    (fun _ ha _ hb _ ↦ by
      rcases Finset.mem_image.mp ha with ⟨a, _, rfl⟩; rcases Finset.mem_image.mp hb with ⟨b, _, rfl⟩
      exact (le_total a b).imp Sum.inr_le_inr_iff.mpr Sum.inr_le_inr_iff.mpr)
    (Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      rcases Finset.mem_image.mp h₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨_, _, h⟩; cases h)
    (fun x ↦ by cases x with
      | inl a => exact Or.inl (Finset.mem_image.mpr ⟨a, Finset.mem_univ a, rfl⟩)
      | inr b => exact Or.inr (Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩))

private lemma isAntichain_sum_pair {α β : Type*} [LE α] [LE β] [DecidableEq α] [DecidableEq β]
    (a : α) (b : β) :
    IsAntichain (· ≤ ·) (({Sum.inl a, Sum.inr b} : Finset (α ⊕ β)) : Set (α ⊕ β)) := by
  intro x hx y hy hne hle
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | exact hne rfl | simp [Sum.le_def] at hle

private lemma kFamilyMaxCard_eq_of_witness {P : Type*} [PartialOrder P] [Finite P]
    {k m : ℕ} {S : Finset P} {𝒞 : Finset (Finset P)}
    (hS : IsKFamily P k S) (hSc : S.card = m)
    (h𝒞 : Order.IsChainPartition P 𝒞) (h𝒞s : chainPartitionKSum k 𝒞 = m) :
    kFamilyMaxCard P k = m := by
  apply le_antisymm
  · obtain ⟨S', hS', hS'_card⟩ := exists_isKFamily_card_eq_kFamilyMaxCard P k
    have := card_le_chainPartitionKSum_of_isKFamily hS' h𝒞; omega
  · have := card_le_kFamilyMaxCard hS; omega

private lemma isKFamily_two_of_union_antichain {P : Type*} [PartialOrder P] [DecidableEq P]
    {A B : Finset P} (hA : IsAntichain (· ≤ ·) (A : Set P))
    (hB : IsAntichain (· ≤ ·) (B : Set P)) : IsKFamily P 2 (A ∪ B) := by
  rw [isKFamily_iff_exists_antichain_cover]
  exact ⟨{A, B}, Finset.card_le_two, fun _ hX ↦ (Finset.mem_insert.mp hX).elim
    (fun h ↦ h ▸ hA) fun h ↦ Finset.mem_singleton.mp h ▸ hB, by ext x; simp⟩

/-- Concrete sharpness witness on `Bool × Bool`: `kFamilyMaxCard (Bool × Bool) 2 = 3`, which is
strictly sharper than the naive bound `2 * Order.antichainWidth (Bool × Bool) = 4`. -/
theorem kFamilyMaxCard_bool_prod_two_sharp :
    kFamilyMaxCard (Bool × Bool) 2 = 3 ∧
      kFamilyMaxCard (Bool × Bool) 2 < 2 * Order.antichainWidth (Bool × Bool) := by
  have hS : IsKFamily (Bool × Bool) 2 ({(false, false)} ∪ {(false, true), (true, false)}) :=
    isKFamily_two_of_union_antichain (by simp) fun a ha b hb hne hle ↦ by
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact hne rfl | exact absurd hle (by decide)
  have h𝒞 : Order.IsChainPartition (Bool × Bool)
      {{(false, false), (false, true), (true, true)}, {(true, false)}} :=
    isChainPartition_pair (by decide) (by decide)
      (fun a ha b hb _ ↦ by
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide)
      (by simp) (by decide) (fun ⟨a, b⟩ ↦ by cases a <;> cases b <;> decide)
  have hk2 : kFamilyMaxCard (Bool × Bool) 2 = 3 :=
    kFamilyMaxCard_eq_of_witness hS (by decide) h𝒞 (by rw [chainPartitionKSum_def]; decide)
  have := Order.antichainWidth_bool_prod; omega

/-- Concrete `4`-element disconnected poset witness `Fin 3 ⊕ Unit` (`3`-chain plus an isolated
point): `Order.antichainWidth (Fin 3 ⊕ Unit) = 2`, while
`kFamilyMaxCard (Fin 3 ⊕ Unit) 2 = 3 < 4 = 2 * width`. -/
theorem kFamilyMaxCard_fin_three_sum_unit_sharp :
    Order.antichainWidth (Fin 3 ⊕ Unit) = 2 ∧
      kFamilyMaxCard (Fin 3 ⊕ Unit) 2 = 3 ∧
      kFamilyMaxCard (Fin 3 ⊕ Unit) 2 < 2 * Order.antichainWidth (Fin 3 ⊕ Unit) := by
  have h𝒞 := isChainPartition_sum_linear (Fin 3) Unit
  have hwidth : Order.antichainWidth (Fin 3 ⊕ Unit) = 2 := by
    rw [← kFamilyMaxCard_one_eq_antichainWidth]
    exact kFamilyMaxCard_eq_of_witness (isKFamily_one_iff.mpr (isAntichain_sum_pair (0 : Fin 3) ()))
      (by decide) h𝒞 (by rw [chainPartitionKSum_one_of_isChainPartition h𝒞]; decide)
  have hS : IsKFamily (Fin 3 ⊕ Unit) 2 ({Sum.inl 0, Sum.inr ()} ∪ {Sum.inl 1}) :=
    isKFamily_two_of_union_antichain (isAntichain_sum_pair (0 : Fin 3) ()) (by simp)
  have hk2 : kFamilyMaxCard (Fin 3 ⊕ Unit) 2 = 3 :=
    kFamilyMaxCard_eq_of_witness hS (by decide) h𝒞 (by rw [chainPartitionKSum_def]; decide)
  exact ⟨hwidth, hk2, by omega⟩

/-- Non-triviality witness for Dilworth's distributive lattice `Order.MaxSizeAntichain`:
on `Fin 2 ⊕ Fin 2`, there exist incomparable maximum-size antichains `A, B` with
`A ⊓ B < A < A ⊔ B` and `A ⊓ B < B < A ⊔ B`. -/
theorem maxSizeAntichain_fin_two_sum_fin_two_nontrivial :
    ∃ A B : Order.MaxSizeAntichain (Fin 2 ⊕ Fin 2),
      A ≠ B ∧ A ⊓ B < A ∧ A < A ⊔ B ∧ A ⊓ B < B ∧ B < A ⊔ B := by
  have hsA := isAntichain_sum_pair (0 : Fin 2) (1 : Fin 2)
  have hsB := isAntichain_sum_pair (1 : Fin 2) (0 : Fin 2)
  have h𝒞 := isChainPartition_sum_linear (Fin 2) (Fin 2)
  have hwidth : Order.antichainWidth (Fin 2 ⊕ Fin 2) = 2 := by
    rw [← kFamilyMaxCard_one_eq_antichainWidth]
    exact kFamilyMaxCard_eq_of_witness (isKFamily_one_iff.mpr hsA) (by decide) h𝒞
      (by rw [chainPartitionKSum_one_of_isChainPartition h𝒞]; decide)
  let A := Order.MaxSizeAntichain.ofNcardEq hsA (by rw [Set.ncard_coe_finset, hwidth]; decide)
  let B := Order.MaxSizeAntichain.ofNcardEq hsB (by rw [Set.ncard_coe_finset, hwidth]; decide)
  have hnotAB : ¬ A ≤ B := fun hle ↦ by
    obtain ⟨b, hb, hle'⟩ := (Order.MaxSizeAntichain.le_iff.mp hle) (Sum.inr 1) (by
      change Sum.inr 1 ∈ (A : Set (Fin 2 ⊕ Fin 2)); rw [Order.MaxSizeAntichain.coe_ofNcardEq]; simp)
    change b ∈ (B : Set (Fin 2 ⊕ Fin 2)) at hb; rw [Order.MaxSizeAntichain.coe_ofNcardEq] at hb
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hb
    rcases hb with rfl | rfl <;> simp [Sum.le_def] at hle'
  have hnotBA : ¬ B ≤ A := fun hle ↦ by
    obtain ⟨a, ha, hle'⟩ := (Order.MaxSizeAntichain.le_iff.mp hle) (Sum.inl 1) (by
      change Sum.inl 1 ∈ (B : Set (Fin 2 ⊕ Fin 2)); rw [Order.MaxSizeAntichain.coe_ofNcardEq]; simp)
    change a ∈ (A : Set (Fin 2 ⊕ Fin 2)) at ha; rw [Order.MaxSizeAntichain.coe_ofNcardEq] at ha
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at ha
    rcases ha with rfl | rfl <;> simp [Sum.le_def] at hle'
  refine ⟨A, B, fun h ↦ hnotAB (h ▸ le_rfl),
    lt_of_le_of_ne inf_le_left (fun h ↦ hnotAB (h ▸ inf_le_right)),
    lt_of_le_of_ne le_sup_left (fun h ↦ hnotBA (h ▸ le_sup_right)),
    lt_of_le_of_ne inf_le_right (fun h ↦ hnotBA (h ▸ inf_le_left)),
    lt_of_le_of_ne le_sup_right (fun h ↦ hnotAB (h ▸ le_sup_left))⟩

/-- Concrete even (`n = 2`) and odd (`n = 3`) LYM and Sperner middle-layer sharpness witnesses:
at `n = 2`, the unique maximum antichain is the middle layer of size `2` with LYM weight `1`;
at `n = 3`, the two distinct middle layers of sizes `1` and `2` both attain size `3` and LYM
weight `1`. -/
theorem spernerMiddleLayer_even_two_odd_three_witness :
    (let ℱ₂ := Finset.powersetCard 1 (Finset.univ : Finset (Fin 2))
     IsAntichain (· ⊆ ·) (ℱ₂ : Set (Finset (Fin 2))) ∧
       ℱ₂.card = Nat.choose 2 1 ∧
       ∑ A ∈ ℱ₂, ((Nat.choose 2 A.card : ℝ))⁻¹ = 1 ∧
       ∀ 𝒢 : Finset (Finset (Fin 2)),
         IsAntichain (· ⊆ ·) (𝒢 : Set (Finset (Fin 2))) → 𝒢.card = 2 → 𝒢 = ℱ₂) ∧
    (let ℱ₃₁ := Finset.powersetCard 1 (Finset.univ : Finset (Fin 3))
     let ℱ₃₂ := Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))
     IsAntichain (· ⊆ ·) (ℱ₃₁ : Set (Finset (Fin 3))) ∧
       IsAntichain (· ⊆ ·) (ℱ₃₂ : Set (Finset (Fin 3))) ∧
       ℱ₃₁ ≠ ℱ₃₂ ∧ ℱ₃₁.card = Nat.choose 3 1 ∧ ℱ₃₂.card = Nat.choose 3 1 ∧
       ∑ A ∈ ℱ₃₁, ((Nat.choose 3 A.card : ℝ))⁻¹ = 1 ∧
       ∑ A ∈ ℱ₃₂, ((Nat.choose 3 A.card : ℝ))⁻¹ = 1) := by
  have hanti : ∀ (n r : ℕ),
      IsAntichain (· ⊆ ·) ((Finset.powersetCard r (Finset.univ : Finset (Fin n)) :
        Finset (Finset (Fin n))) : Set (Finset (Fin n))) := fun _ _ _ hA _ hB hne hsub ↦
    hne (Finset.eq_of_subset_of_card_le hsub
      (by have := (Finset.mem_powersetCard.mp hA).2; have := (Finset.mem_powersetCard.mp hB).2
          omega))
  refine ⟨⟨hanti 2 1, by simp,
      (lubellYamamotoMeshalkin_chainWeight_eq_one_iff (hanti 2 1)).mpr ⟨1, by omega, rfl⟩,
      fun 𝒢 h𝒢 h𝒢c ↦ (spernerMiddleLayer_eq_iff_of_even h𝒢 ⟨1, rfl⟩).mp (by simpa using h𝒢c)⟩,
    ⟨hanti 3 1, hanti 3 2, fun h ↦ by
        have hmem : ({0} : Finset (Fin 3)) ∈ Finset.powersetCard 1 Finset.univ := by simp
        rw [h] at hmem; simp at hmem,
      by simp, by simp,
      (lubellYamamotoMeshalkin_chainWeight_eq_one_iff (hanti 3 1)).mpr ⟨1, by omega, rfl⟩,
      (lubellYamamotoMeshalkin_chainWeight_eq_one_iff (hanti 3 2)).mpr ⟨2, by omega, rfl⟩⟩⟩

end Witnesses

end Order.AntichainConceptContinuous
