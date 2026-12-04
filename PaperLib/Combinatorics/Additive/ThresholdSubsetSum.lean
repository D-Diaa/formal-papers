module

public import PaperLib.Combinatorics.Additive.SubproductStabilizer
public import PaperLib.Combinatorics.Additive.RestrictedSubsetSum.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.BigOperators
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Data.Int.Interval

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Threshold Subset and Subsequence Sums

This module extends the cardinality-threshold subset-sum and submultiset-sumset foundations in
`PaperLib.Combinatorics.Additive.RestrictedSubsetSum.Basic` and
`PaperLib.Combinatorics.Additive.SubproductStabilizer` with exact-cardinality (`subsetSumCard`)
and interval-threshold (`subsetSumIcc`, `subprodSetIcc`, `subsumSetIcc`) constructions,
multiplicative `subprodSetGe`/`subprodSetLe` theories, identity-element reduction, pointwise
sumset containments, complement duality in `AddCommGroup` and `CommGroup`, exact evaluations on
integer intervals `[1, k]`, and layer/sumset-union decompositions for bounded-multiplicity
multisets, proved under standard Lean axioms.

## Main definitions

- `PaperLib.Multiset.subprodSetGe`, `PaperLib.Multiset.subprodSetLe`,
  `PaperLib.Multiset.subprodSetIcc`, `PaperLib.Multiset.subsumSetIcc`: multiplicative threshold
  subproduct finsets and interval-threshold subproduct/subsum finsets of multisets.
- `PaperLib.Finset.subsetSumCard`, `PaperLib.Finset.subsetSumIcc`: exact-cardinality and
  interval-threshold subset-sum finsets (`PaperLib.Finset.subsetSumGe` and
  `PaperLib.Finset.subsetSumLe` come from
  `PaperLib.Combinatorics.Additive.RestrictedSubsetSum.Basic`).

## Main results

- `PaperLib.Multiset.val_subsumSet_eq_subsetSumCard`,
  `PaperLib.Multiset.val_subsumSetIcc_eq_subsetSumIcc`: bridges between multiset subsum sets of
  `A.val` and finset subset-sum sets of `A`.
- `PaperLib.Multiset.subprodSetGe_cons_one`, `PaperLib.Multiset.subsumSetGe_cons_zero`,
  `PaperLib.Multiset.subprodSetGe_replicate_one_add_of_le`,
  `PaperLib.Multiset.subsumSetGe_replicate_zero_add_of_le`,
  `PaperLib.Finset.subsetSumGe_insert_zero_zero`, `PaperLib.Finset.subsetSumGe_insert_zero`,
  `PaperLib.Finset.subsetSumGe_erase_zero`: identity-element multiplicity reduction and zero
  insertion/erasure identities shifting the lower cardinality threshold by `1` for `1 ≤ α`.
- `PaperLib.Finset.subsetSumCard_image_of_injOn`, `PaperLib.Finset.subsetSumIcc_image_of_injOn`,
  `PaperLib.Finset.card_subsetSumCard_image_of_injective`,
  `PaperLib.Finset.card_subsetSumLe_image_of_injective`,
  `PaperLib.Finset.card_subsetSumIcc_image_of_injective`: additive homomorphism image identities.
- `PaperLib.Multiset.subprodSetGe_eq_singleton_div_subprodSetLe`,
  `PaperLib.Multiset.subsumSetGe_eq_singleton_sub_subsumSetLe`,
  `PaperLib.Multiset.card_subprodSetGe_eq_card_subprodSetLe`,
  `PaperLib.Multiset.card_subsumSetGe_map_neg`,
  `PaperLib.Finset.subsetSumGe_eq_vadd_neg_subsetSumLe`,
  `PaperLib.Finset.subsetSumGe_eq_singleton_sub_subsetSumLe`,
  `PaperLib.Finset.subsetSumLe_eq_singleton_sub_subsetSumGe`,
  `PaperLib.Finset.card_subsetSumLe_eq_card_subsetSumGe`,
  `PaperLib.Finset.card_subsetSumGe_neg`, `PaperLib.Finset.card_subsetSumLe_neg`: complement
  duality and negation symmetry in commutative groups.
- `PaperLib.Finset.subsetSumCard_Icc_one`, `PaperLib.Finset.subsetSumIcc_Icc_one`,
  `PaperLib.Finset.subsetSumGe_Icc_one`, `PaperLib.Finset.subsetSumLe_Icc_one`,
  `PaperLib.Finset.card_subsetSumGe_Icc_one`: exact evaluations of threshold subset sums of
  `[1, k]` in `ℤ`.
- `PaperLib.Multiset.eq_sum_filter_count_of_count_le`: layer decomposition of a multiset of
  multiplicity at most `r` into `r` nodup finset layers.
- `PaperLib.Multiset.subsumSet_sum_val_eq_biUnion_subsetSumCard`,
  `PaperLib.Multiset.subsumSetGe_sum_val_eq_biUnion_subsetSumCard`,
  `PaperLib.Multiset.subsumSetGe_sum_val_eq_biUnion`: decompositions of threshold subsum sets of
  finite sums of finsets into unions of Minkowski sumsets of threshold subset sums.

## References

- D. J. Grynkiewicz, *Structural Additive Theory*, Springer, 2013.
  DOI: `10.1007/978-3-319-00416-7`.
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press, 2006.
  DOI: `10.1017/cbo9780511755149`.
- J. A. Dias da Silva and Y. O. Hamidoune, *Cyclic spaces for Grassmann derivatives and additive
  theory*, Bull. London Math. Soc. **26** (1994), 140–146. DOI: `10.1112/blms/26.2.140`.
- N. Alon, M. B. Nathanson, and I. Z. Ruzsa, *The polynomial method and restricted sums of
  congruence classes*, J. Number Theory **56** (1996), 404–417. DOI: `10.1006/jnth.1996.0029`.
- J. E. Olson, *A combinatorial problem on finite Abelian groups, I*, J. Number Theory **1**
  (1969), 8–10. DOI: `10.1016/0022-314x(69)90021-3`.
-/

public section

open scoped Finset Pointwise

namespace PaperLib

namespace Multiset

open _root_.Multiset

/-! ### Threshold subproduct and subsum sets of multisets -/

private lemma erase_le_of_le_cons {α : Type*} [DecidableEq α] {T S : Multiset α} {a : α}
    (h : T ≤ a ::ₘ S) : T.erase a ≤ S := by
  rw [le_iff_count] at h ⊢
  intro x
  have hx := h x
  by_cases hxa : x = a
  · subst hxa
    rw [count_cons_self] at hx
    rw [count_erase_self]
    omega
  · rw [count_cons_of_ne hxa] at hx
    rwa [count_erase_of_ne hxa]

section CommMonoid

variable {G : Type*} [DecidableEq G] [CommMonoid G]

/-- The finset of products of submultisets of `S` of cardinality at least `α`. -/
@[expose, to_additive existing subsumSetGe]
def subprodSetGe (α : ℕ) (S : Multiset G) : Finset G :=
  ((S.powerset.filter fun T ↦ α ≤ T.card).toFinset).image _root_.Multiset.prod

@[to_additive existing subsumSetGe_def]
lemma subprodSetGe_def (α : ℕ) (S : Multiset G) :
    subprodSetGe α S =
      ((S.powerset.filter fun T ↦ α ≤ T.card).toFinset).image _root_.Multiset.prod :=
  rfl

@[grind =, to_additive existing mem_subsumSetGe_iff]
lemma mem_subprodSetGe {α : ℕ} {S : Multiset G} {g : G} :
    g ∈ subprodSetGe α S ↔ ∃ T ≤ S, α ≤ T.card ∧ T.prod = g := by
  simp only [subprodSetGe_def, _root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset]
  exact ⟨fun ⟨T, ⟨hTS, hcard⟩, hprod⟩ ↦ ⟨T, hTS, hcard, hprod⟩,
    fun ⟨T, hTS, hcard, hprod⟩ ↦ ⟨T, ⟨hTS, hcard⟩, hprod⟩⟩

/-- The finset of products of submultisets of `S` of cardinality at most `α`. -/
@[expose, to_additive existing subsumSetLe]
def subprodSetLe (α : ℕ) (S : Multiset G) : Finset G :=
  ((S.powerset.filter fun T ↦ T.card ≤ α).toFinset).image _root_.Multiset.prod

@[to_additive existing subsumSetLe_def]
lemma subprodSetLe_def (α : ℕ) (S : Multiset G) :
    subprodSetLe α S =
      ((S.powerset.filter fun T ↦ T.card ≤ α).toFinset).image _root_.Multiset.prod :=
  rfl

@[grind =, to_additive existing mem_subsumSetLe_iff]
lemma mem_subprodSetLe {α : ℕ} {S : Multiset G} {g : G} :
    g ∈ subprodSetLe α S ↔ ∃ T ≤ S, T.card ≤ α ∧ T.prod = g := by
  simp only [subprodSetLe_def, _root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset]
  exact ⟨fun ⟨T, ⟨hTS, hcard⟩, hprod⟩ ↦ ⟨T, hTS, hcard, hprod⟩,
    fun ⟨T, hTS, hcard, hprod⟩ ↦ ⟨T, ⟨hTS, hcard⟩, hprod⟩⟩

/-- The finset of products of submultisets of `S` whose cardinality lies in `[α, β]`. -/
@[expose, to_additive subsumSetIcc
/-- The finset of sums of submultisets of `S` whose cardinality lies in `[α, β]`. -/]
def subprodSetIcc (α β : ℕ) (S : Multiset G) : Finset G :=
  ((S.powerset.filter fun T ↦ α ≤ T.card ∧ T.card ≤ β).toFinset).image _root_.Multiset.prod

@[to_additive subsumSetIcc_def]
lemma subprodSetIcc_def (α β : ℕ) (S : Multiset G) :
    subprodSetIcc α β S =
      ((S.powerset.filter fun T ↦ α ≤ T.card ∧ T.card ≤ β).toFinset).image
        _root_.Multiset.prod :=
  rfl

@[to_additive (attr := grind =) mem_subsumSetIcc]
lemma mem_subprodSetIcc {α β : ℕ} {S : Multiset G} {g : G} :
    g ∈ subprodSetIcc α β S ↔ ∃ T ≤ S, α ≤ T.card ∧ T.card ≤ β ∧ T.prod = g := by
  simp only [subprodSetIcc_def, _root_.Finset.mem_image, mem_toFinset, mem_filter, mem_powerset]
  exact ⟨fun ⟨T, ⟨hTS, hlo, hhi⟩, hprod⟩ ↦ ⟨T, hTS, hlo, hhi, hprod⟩,
    fun ⟨T, hTS, hlo, hhi, hprod⟩ ↦ ⟨T, ⟨hTS, hlo, hhi⟩, hprod⟩⟩

/-! #### Interval bridges and `biUnion` decompositions -/

@[to_additive (attr := simp) subsumSetIcc_self]
lemma subprodSetIcc_self (α : ℕ) (S : Multiset G) :
    subprodSetIcc α α S = S.subprodSet α := by
  ext g; simp only [mem_subprodSetIcc, mem_subprodSet]
  exact ⟨fun ⟨T, hTS, hlo, hhi, hprod⟩ ↦ ⟨T, hTS, le_antisymm hhi hlo, hprod⟩,
    fun ⟨T, hTS, hcard, hprod⟩ ↦ ⟨T, hTS, hcard.ge, hcard.le, hprod⟩⟩

@[to_additive subsumSetGe_eq_subsumSetIcc]
lemma subprodSetGe_eq_subprodSetIcc (α : ℕ) (S : Multiset G) :
    subprodSetGe α S = subprodSetIcc α S.card S := by
  ext g; simp only [mem_subprodSetGe, mem_subprodSetIcc]
  exact ⟨fun ⟨T, hTS, hlo, hprod⟩ ↦ ⟨T, hTS, hlo, card_le_card hTS, hprod⟩,
    fun ⟨T, hTS, hlo, _, hprod⟩ ↦ ⟨T, hTS, hlo, hprod⟩⟩

@[to_additive subsumSetLe_eq_subsumSetIcc]
lemma subprodSetLe_eq_subprodSetIcc (α : ℕ) (S : Multiset G) :
    subprodSetLe α S = subprodSetIcc 0 α S := by
  ext g; simp [mem_subprodSetLe, mem_subprodSetIcc]

@[to_additive subsumSetIcc_eq_empty_of_lt]
lemma subprodSetIcc_eq_empty_of_lt {α β : ℕ} {S : Multiset G} (h : β < α) :
    subprodSetIcc α β S = ∅ := by
  ext g
  simp only [mem_subprodSetIcc, _root_.Finset.notMem_empty, iff_false, not_exists, not_and]
  exact fun T _ hlo hhi ↦ absurd (hlo.trans hhi) (not_le_of_gt h)

/-- An interval-threshold subproduct set decomposes as the union of exact `k`-subproduct sets over
`[α, β]`. -/
@[to_additive subsumSetIcc_eq_biUnion_Icc
/-- An interval-threshold subsum set decomposes as the union of exact `k`-subsum sets over
`[α, β]`. -/]
lemma subprodSetIcc_eq_biUnion_Icc (α β : ℕ) (S : Multiset G) :
    subprodSetIcc α β S = (_root_.Finset.Icc α β).biUnion S.subprodSet := by
  ext g
  simp only [mem_subprodSetIcc, _root_.Finset.mem_biUnion, _root_.Finset.mem_Icc, mem_subprodSet]
  exact ⟨fun ⟨T, hTS, hlo, hhi, hprod⟩ ↦ ⟨T.card, ⟨hlo, hhi⟩, T, hTS, rfl, hprod⟩,
    fun ⟨_, ⟨hlo, hhi⟩, T, hTS, hcard, hprod⟩ ↦ ⟨T, hTS, hcard ▸ hlo, hcard ▸ hhi, hprod⟩⟩

/-- A lower-threshold subproduct set decomposes as the union of exact `k`-subproduct sets over
`[α, S.card]`. -/
@[to_additive subsumSetGe_eq_biUnion_Icc
/-- A lower-threshold subsum set decomposes as the union of exact `k`-subsum sets over
`[α, S.card]`. -/]
lemma subprodSetGe_eq_biUnion_Icc (α : ℕ) (S : Multiset G) :
    subprodSetGe α S = (_root_.Finset.Icc α S.card).biUnion S.subprodSet := by
  rw [subprodSetGe_eq_subprodSetIcc, subprodSetIcc_eq_biUnion_Icc]

/-- An upper-threshold subproduct set decomposes as the union of exact `k`-subproduct sets over
`Iic α`. -/
@[to_additive subsumSetLe_eq_biUnion_Iic
/-- An upper-threshold subsum set decomposes as the union of exact `k`-subsum sets over
`Iic α`. -/]
lemma subprodSetLe_eq_biUnion_Iic (α : ℕ) (S : Multiset G) :
    subprodSetLe α S = (_root_.Finset.Iic α).biUnion S.subprodSet := by
  ext g
  simp only [mem_subprodSetLe, _root_.Finset.mem_biUnion, _root_.Finset.mem_Iic, mem_subprodSet]
  exact ⟨fun ⟨T, hTS, hhi, hprod⟩ ↦ ⟨T.card, hhi, T, hTS, rfl, hprod⟩,
    fun ⟨_, hhi, T, hTS, hcard, hprod⟩ ↦ ⟨T, hTS, hcard ▸ hhi, hprod⟩⟩

/-! #### Boundary, monotonicity, and identity-element reduction -/

lemma subprodSetGe_zero (S : Multiset G) :
    subprodSetGe 0 S = S.powerset.toFinset.image _root_.Multiset.prod := by
  ext g; simp [mem_subprodSetGe]

@[to_additive zero_mem_subsumSetGe_zero]
lemma one_mem_subprodSetGe_zero (S : Multiset G) : (1 : G) ∈ subprodSetGe 0 S :=
  mem_subprodSetGe.mpr ⟨0, S.zero_le, le_rfl, prod_zero⟩

@[simp, to_additive existing subsumSetGe_card]
lemma subprodSetGe_card (S : Multiset G) : subprodSetGe S.card S = {S.prod} := by
  ext g; simp only [mem_subprodSetGe, _root_.Finset.mem_singleton]
  exact ⟨fun ⟨T, hTS, hcard, hprod⟩ ↦
      hprod.symm.trans (congrArg _root_.Multiset.prod (eq_of_le_of_card_le hTS hcard)),
    fun hg ↦ ⟨S, le_rfl, le_rfl, hg.symm⟩⟩

@[to_additive existing subsumSetGe_eq_empty_of_lt]
lemma subprodSetGe_eq_empty_of_card_lt {α : ℕ} {S : Multiset G} (h : S.card < α) :
    subprodSetGe α S = ∅ := by
  ext g
  simp only [mem_subprodSetGe, _root_.Finset.notMem_empty, iff_false, not_exists, not_and]
  exact fun T hTS hcard ↦ absurd (hcard.trans (card_le_card hTS)) (not_le_of_gt h)

@[to_additive (attr := simp) subsumSetGe_eq_empty]
lemma subprodSetGe_eq_empty {α : ℕ} {S : Multiset G} :
    subprodSetGe α S = ∅ ↔ S.card < α := by
  refine ⟨fun h ↦ ?_, subprodSetGe_eq_empty_of_card_lt⟩
  by_contra! hle
  obtain ⟨g, hg⟩ := (subprodSet_nonempty_iff (k := α) (S := S)).mpr hle
  obtain ⟨T, hTS, rfl, rfl⟩ := mem_subprodSet.mp hg
  exact _root_.Finset.notMem_empty T.prod (h ▸ mem_subprodSetGe.mpr ⟨T, hTS, le_rfl, rfl⟩)

@[simp, to_additive existing subsumSetGe_nonempty_iff]
lemma subprodSetGe_nonempty_iff {α : ℕ} {S : Multiset G} :
    (subprodSetGe α S).Nonempty ↔ α ≤ S.card := by
  rw [_root_.Finset.nonempty_iff_ne_empty, ne_eq, subprodSetGe_eq_empty, not_lt]

@[simp, to_additive existing subsumSetLe_zero]
lemma subprodSetLe_zero (S : Multiset G) : subprodSetLe 0 S = {1} := by
  ext g; simp only [mem_subprodSetLe, Nat.le_zero, card_eq_zero, _root_.Finset.mem_singleton]
  exact ⟨fun ⟨T, _, hT, hprod⟩ ↦ by subst hT; simpa using hprod.symm,
    fun hg ↦ ⟨0, S.zero_le, rfl, by simp [hg]⟩⟩

@[to_additive subsumSetLe_of_card_le]
lemma subprodSetLe_of_card_le {α : ℕ} {S : Multiset G} (h : S.card ≤ α) :
    subprodSetLe α S = subprodSetGe 0 S := by
  ext g; simp only [mem_subprodSetLe, mem_subprodSetGe, Nat.zero_le, true_and]
  exact ⟨fun ⟨T, hTS, _, hprod⟩ ↦ ⟨T, hTS, hprod⟩,
    fun ⟨T, hTS, hprod⟩ ↦ ⟨T, hTS, (card_le_card hTS).trans h, hprod⟩⟩

@[to_additive existing zero_mem_subsumSetLe]
lemma one_mem_subprodSetLe (α : ℕ) (S : Multiset G) : (1 : G) ∈ subprodSetLe α S :=
  mem_subprodSetLe.mpr ⟨0, S.zero_le, Nat.zero_le α, prod_zero⟩

@[simp, to_additive existing subsumSetLe_nonempty]
lemma subprodSetLe_nonempty (α : ℕ) (S : Multiset G) : (subprodSetLe α S).Nonempty :=
  ⟨1, one_mem_subprodSetLe α S⟩

@[to_additive existing subsumSetGe_mono]
lemma subprodSetGe_mono {α : ℕ} {S₁ S₂ : Multiset G} (h : S₁ ≤ S₂) :
    subprodSetGe α S₁ ⊆ subprodSetGe α S₂ :=
  fun _ hg ↦ let ⟨T, hT, hc, hp⟩ := mem_subprodSetGe.mp hg
    mem_subprodSetGe.mpr ⟨T, hT.trans h, hc, hp⟩

@[to_additive existing subsumSetLe_mono]
lemma subprodSetLe_mono {α : ℕ} {S₁ S₂ : Multiset G} (h : S₁ ≤ S₂) :
    subprodSetLe α S₁ ⊆ subprodSetLe α S₂ :=
  fun _ hg ↦ let ⟨T, hT, hc, hp⟩ := mem_subprodSetLe.mp hg
    mem_subprodSetLe.mpr ⟨T, hT.trans h, hc, hp⟩

@[to_additive subsumSetIcc_mono]
lemma subprodSetIcc_mono {α β : ℕ} {S₁ S₂ : Multiset G} (h : S₁ ≤ S₂) :
    subprodSetIcc α β S₁ ⊆ subprodSetIcc α β S₂ :=
  fun _ hg ↦ let ⟨T, hT, hlo, hhi, hp⟩ := mem_subprodSetIcc.mp hg
    mem_subprodSetIcc.mpr ⟨T, hT.trans h, hlo, hhi, hp⟩

@[to_additive existing subsumSetGe_anti]
lemma subprodSetGe_anti {α β : ℕ} {S : Multiset G} (h : α ≤ β) :
    subprodSetGe β S ⊆ subprodSetGe α S :=
  fun _ hg ↦ let ⟨T, hT, hc, hp⟩ := mem_subprodSetGe.mp hg
    mem_subprodSetGe.mpr ⟨T, hT, h.trans hc, hp⟩

@[to_additive existing subsumSetLe_mono_left]
lemma subprodSetLe_mono_left {α β : ℕ} {S : Multiset G} (h : α ≤ β) :
    subprodSetLe α S ⊆ subprodSetLe β S :=
  fun _ hg ↦ let ⟨T, hT, hc, hp⟩ := mem_subprodSetLe.mp hg
    mem_subprodSetLe.mpr ⟨T, hT, hc.trans h, hp⟩

/-- Applying a monoid homomorphism commutes with taking lower-threshold subproduct sets. -/
lemma subprodSetGe_map {H F : Type*} [DecidableEq H] [CommMonoid H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (α : ℕ) (S : Multiset G) :
    subprodSetGe α (S.map f) = (subprodSetGe α S).image f := by
  ext h
  simp [subprodSetGe_eq_biUnion_Icc, subprodSet_map, and_assoc]

/-- Applying a monoid homomorphism commutes with taking upper-threshold subproduct sets. -/
lemma subprodSetLe_map {H F : Type*} [DecidableEq H] [CommMonoid H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (α : ℕ) (S : Multiset G) :
    subprodSetLe α (S.map f) = (subprodSetLe α S).image f := by
  ext h
  simp [subprodSetLe_eq_biUnion_Iic, subprodSet_map, and_assoc]

/-- Applying a monoid homomorphism commutes with taking interval-threshold subproduct sets. -/
@[to_additive subsumSetIcc_map
/-- Applying an additive monoid homomorphism commutes with taking interval-threshold subsum sets.
-/]
lemma subprodSetIcc_map {H F : Type*} [DecidableEq H] [CommMonoid H] [FunLike F G H]
    [MonoidHomClass F G H] (f : F) (α β : ℕ) (S : Multiset G) :
    subprodSetIcc α β (S.map f) = (subprodSetIcc α β S).image f := by
  ext h
  simp [subprodSetIcc_eq_biUnion_Icc, subprodSet_map, and_assoc]

@[to_additive subsumSetGe_cons_zero_zero]
lemma subprodSetGe_cons_one_zero (S : Multiset G) :
    subprodSetGe 0 ((1 : G) ::ₘ S) = subprodSetGe 0 S := by
  refine _root_.Finset.Subset.antisymm (fun g hg ↦ ?_) (subprodSetGe_mono (le_cons_self S 1))
  obtain ⟨T, hT, -, rfl⟩ := mem_subprodSetGe.mp hg
  by_cases h1T : (1 : G) ∈ T
  · have hprod : (T.erase 1).prod = T.prod := by
      conv_rhs => rw [← cons_erase h1T, prod_cons, one_mul]
    exact mem_subprodSetGe.mpr ⟨T.erase 1, erase_le_of_le_cons hT, Nat.zero_le _, hprod⟩
  · refine mem_subprodSetGe.mpr ⟨T, ?_, Nat.zero_le _, rfl⟩
    rw [← erase_of_notMem h1T]
    exact erase_le_of_le_cons hT

/-- Adjoining `1` to a multiset `S` shifts the lower cardinality threshold of `subprodSetGe` down
by `1` whenever `1 ≤ α`. -/
@[to_additive subsumSetGe_cons_zero
/-- Adjoining `0` to a multiset `S` shifts the lower cardinality threshold of `subsumSetGe` down
by `1` whenever `1 ≤ α`. -/]
lemma subprodSetGe_cons_one {α : ℕ} (hα : 1 ≤ α) (S : Multiset G) :
    subprodSetGe α ((1 : G) ::ₘ S) = subprodSetGe (α - 1) S := by
  ext g; simp only [mem_subprodSetGe]
  constructor
  · rintro ⟨T, hT, hcard, rfl⟩
    by_cases h1T : (1 : G) ∈ T
    · have hpos : 0 < T.card := card_pos_iff_exists_mem.mpr ⟨1, h1T⟩
      have hc : α - 1 ≤ (T.erase 1).card := by
        rw [card_erase_of_mem h1T, Nat.pred_eq_sub_one]; omega
      have hp : (T.erase 1).prod = T.prod := by
        conv_rhs => rw [← cons_erase h1T, prod_cons, one_mul]
      exact ⟨T.erase 1, erase_le_of_le_cons hT, hc, hp⟩
    · refine ⟨T, ?_, by omega, rfl⟩
      rw [← erase_of_notMem h1T]; exact erase_le_of_le_cons hT
  · rintro ⟨U, hUS, hcard, rfl⟩
    exact ⟨(1 : G) ::ₘ U, cons_le_cons 1 hUS, by rw [card_cons]; omega, by rw [prod_cons, one_mul]⟩

/-- Adding `r` copies of `1` to `S` shifts the lower cardinality threshold of `subprodSetGe` down
by `r` whenever `r ≤ α`. -/
@[to_additive subsumSetGe_replicate_zero_add_of_le
/-- Adding `r` copies of `0` to `S` shifts the lower cardinality threshold of `subsumSetGe` down
by `r` whenever `r ≤ α`. -/]
lemma subprodSetGe_replicate_one_add_of_le {r α : ℕ} (hr : r ≤ α) (S : Multiset G) :
    subprodSetGe α (replicate r (1 : G) + S) = subprodSetGe (α - r) S := by
  induction r generalizing α with
  | zero => simp
  | succ r ih =>
    rw [replicate_succ, cons_add, subprodSetGe_cons_one (by omega), ih (by omega)]
    congr 1; omega

/-- Adding `r` copies of `1` to `S` collapses `subprodSetGe α` to `subprodSetGe 0 S` whenever
`α ≤ r`. -/
@[to_additive subsumSetGe_replicate_zero_add_of_le_right
/-- Adding `r` copies of `0` to `S` collapses `subsumSetGe α` to `subsumSetGe 0 S` whenever
`α ≤ r`. -/]
lemma subprodSetGe_replicate_one_add_of_le_right {r α : ℕ} (hα : α ≤ r) (S : Multiset G) :
    subprodSetGe α (replicate r (1 : G) + S) = subprodSetGe 0 S := by
  induction r generalizing α with
  | zero => obtain rfl : α = 0 := Nat.le_zero.mp hα; simp
  | succ r ih =>
    rw [replicate_succ, cons_add]
    cases α with
    | zero => rw [subprodSetGe_cons_one_zero, ih (Nat.zero_le r)]
    | succ m =>
      rw [subprodSetGe_cons_one (Nat.succ_pos m), Nat.succ_sub_one, ih (Nat.le_of_succ_le_succ hα)]

/-! #### Pointwise product and sumset containments -/

/-- Pointwise product of `S₁.subprodSet i` and `subprodSetGe j S₂` lies in
`subprodSetGe (i + j) (S₁ + S₂)`. -/
@[to_additive add_subset_subsumSetGe_add_left
/-- Pointwise sum of `S₁.subsumSet i` and `subsumSetGe j S₂` lies in
`subsumSetGe (i + j) (S₁ + S₂)`. -/]
lemma mul_subset_subprodSetGe_add_left (i j : ℕ) (S₁ S₂ : Multiset G) :
    S₁.subprodSet i * subprodSetGe j S₂ ⊆ subprodSetGe (i + j) (S₁ + S₂) := by
  intro g hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := _root_.Finset.mem_mul.mp hg
  obtain ⟨T₁, hT₁, hc₁, rfl⟩ := mem_subprodSet.mp hg₁
  obtain ⟨T₂, hT₂, hc₂, rfl⟩ := mem_subprodSetGe.mp hg₂
  exact mem_subprodSetGe.mpr ⟨T₁ + T₂, add_le_add hT₁ hT₂,
    by rw [card_add, hc₁]; exact Nat.add_le_add_left hc₂ i, prod_add T₁ T₂⟩

/-- Pointwise product of `subprodSetGe i S₁` and `S₂.subprodSet j` lies in
`subprodSetGe (i + j) (S₁ + S₂)`. -/
@[to_additive add_subset_subsumSetGe_add_right
/-- Pointwise sum of `subsumSetGe i S₁` and `S₂.subsumSet j` lies in
`subsumSetGe (i + j) (S₁ + S₂)`. -/]
lemma mul_subset_subprodSetGe_add_right (i j : ℕ) (S₁ S₂ : Multiset G) :
    subprodSetGe i S₁ * S₂.subprodSet j ⊆ subprodSetGe (i + j) (S₁ + S₂) := by
  intro g hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := _root_.Finset.mem_mul.mp hg
  obtain ⟨T₁, hT₁, hc₁, rfl⟩ := mem_subprodSetGe.mp hg₁
  obtain ⟨T₂, hT₂, hc₂, rfl⟩ := mem_subprodSet.mp hg₂
  exact mem_subprodSetGe.mpr ⟨T₁ + T₂, add_le_add hT₁ hT₂,
    by rw [card_add, hc₂]; exact Nat.add_le_add_right hc₁ j, prod_add T₁ T₂⟩

/-- Pointwise product of `subprodSetGe i S₁` and `subprodSetGe j S₂` lies in
`subprodSetGe (i + j) (S₁ + S₂)`. -/
@[to_additive add_subset_subsumSetGe_add
/-- Pointwise sum of `subsumSetGe i S₁` and `subsumSetGe j S₂` lies in
`subsumSetGe (i + j) (S₁ + S₂)`. -/]
lemma mul_subset_subprodSetGe_add (i j : ℕ) (S₁ S₂ : Multiset G) :
    subprodSetGe i S₁ * subprodSetGe j S₂ ⊆ subprodSetGe (i + j) (S₁ + S₂) := by
  intro g hg
  obtain ⟨g₁, hg₁, g₂, hg₂, rfl⟩ := _root_.Finset.mem_mul.mp hg
  obtain ⟨T₁, hT₁, hc₁, rfl⟩ := mem_subprodSetGe.mp hg₁
  obtain ⟨T₂, hT₂, hc₂, rfl⟩ := mem_subprodSetGe.mp hg₂
  exact mem_subprodSetGe.mpr ⟨T₁ + T₂, add_le_add hT₁ hT₂,
    by rw [card_add]; exact Nat.add_le_add hc₁ hc₂, prod_add T₁ T₂⟩

/-- The `r`-fold pointwise power of `subprodSetGe α S` lies in
`subprodSetGe (r * α) (r • S)`. -/
@[to_additive nsmul_subsumSetGe_subset_nsmul
/-- The `r`-fold Minkowski sum `r • (subsumSetGe α S)` lies in
`subsumSetGe (r * α) (r • S)`. -/]
lemma pow_subprodSetGe_subset_nsmul (r α : ℕ) (S : Multiset G) :
    subprodSetGe α S ^ r ⊆ subprodSetGe (r * α) (r • S) := by
  induction r with
  | zero => simp [one_mem_subprodSetGe_zero]
  | succ r ih =>
    rw [pow_succ, succ_nsmul, Nat.succ_mul]
    exact (_root_.Finset.mul_subset_mul_right ih).trans
      (mul_subset_subprodSetGe_add (r * α) α (r • S) S)

end CommMonoid

/-! ### Complement duality and inversion for multisets in commutative groups -/

section CommGroup

variable {G : Type*} [DecidableEq G] [CommGroup G]

/-- Complement duality for `subprodSetGe`: for `α ≤ S.card`,
`subprodSetGe α S = S.prod • (subprodSetLe (S.card - α) S)⁻¹`. -/
@[to_additive subsumSetGe_eq_vadd_neg_subsumSetLe
/-- Complement duality for `subsumSetGe`: for `α ≤ S.card`,
`subsumSetGe α S = S.sum +ᵥ (-subsumSetLe (S.card - α) S)`. -/]
lemma subprodSetGe_eq_smul_inv_subprodSetLe {α : ℕ} {S : Multiset G} (hα : α ≤ S.card) :
    subprodSetGe α S = S.prod • (subprodSetLe (S.card - α) S)⁻¹ := by
  ext g
  simp only [mem_subprodSetGe, _root_.Finset.mem_smul_finset, _root_.Finset.mem_inv',
    mem_subprodSetLe, smul_eq_mul]
  constructor
  · rintro ⟨T, hTS, hcard, rfl⟩
    have hadd : S - T + T = S := _root_.Multiset.sub_add_cancel hTS
    have hc : (S - T).card ≤ S.card - α := by
      have hcard_add : (S - T).card + T.card = S.card := by rw [← card_add, hadd]
      omega
    refine ⟨((S - T).prod)⁻¹, ⟨S - T, _root_.Multiset.sub_le_self S T, hc, (inv_inv _).symm⟩, ?_⟩
    have hprod : (S - T).prod * T.prod = S.prod := by rw [← prod_add, hadd]
    rw [← hprod, mul_comm (S - T).prod T.prod, mul_inv_cancel_right]
  · rintro ⟨y, ⟨U, hUS, hcard, hprod⟩, rfl⟩
    have hadd : S - U + U = S := _root_.Multiset.sub_add_cancel hUS
    have hc : α ≤ (S - U).card := by
      have hcard_add : (S - U).card + U.card = S.card := by rw [← card_add, hadd]
      omega
    refine ⟨S - U, _root_.Multiset.sub_le_self S U, hc, ?_⟩
    have hSprod : (S - U).prod * U.prod = S.prod := by rw [← prod_add, hadd]
    have hy : y = U.prod⁻¹ := inv_eq_iff_eq_inv.mp hprod.symm
    rw [hy, ← hSprod, mul_inv_cancel_right]

/-- Pointwise-division form of complement duality for `subprodSetGe`. -/
@[to_additive subsumSetGe_eq_singleton_sub_subsumSetLe
/-- Pointwise-subtraction form of complement duality for `subsumSetGe`. -/]
lemma subprodSetGe_eq_singleton_div_subprodSetLe {α : ℕ} {S : Multiset G} (hα : α ≤ S.card) :
    subprodSetGe α S = ({S.prod} : Finset G) / subprodSetLe (S.card - α) S := by
  rw [subprodSetGe_eq_smul_inv_subprodSetLe hα, div_eq_mul_inv, _root_.Finset.singleton_mul]

/-- Complement duality for `subprodSetLe`: for `α ≤ S.card`,
`subprodSetLe α S = S.prod • (subprodSetGe (S.card - α) S)⁻¹`. -/
@[to_additive subsumSetLe_eq_vadd_neg_subsumSetGe
/-- Complement duality for `subsumSetLe`: for `α ≤ S.card`,
`subsumSetLe α S = S.sum +ᵥ (-subsumSetGe (S.card - α) S)`. -/]
lemma subprodSetLe_eq_smul_inv_subprodSetGe {α : ℕ} {S : Multiset G} (hα : α ≤ S.card) :
    subprodSetLe α S = S.prod • (subprodSetGe (S.card - α) S)⁻¹ := by
  have hge := subprodSetGe_eq_smul_inv_subprodSetLe (S := S) (Nat.sub_le S.card α)
  rw [Nat.sub_sub_self hα] at hge
  ext g
  simp only [_root_.Finset.mem_smul_finset, _root_.Finset.mem_inv', hge, smul_eq_mul]
  constructor
  · intro hg
    exact ⟨S.prod⁻¹ * g, ⟨g⁻¹, by rwa [inv_inv], by rw [mul_inv_rev, inv_inv, mul_comm]⟩,
      mul_inv_cancel_left S.prod g⟩
  · rintro ⟨y, ⟨z, hz, hzy⟩, rfl⟩
    have hy : y = (S.prod * z)⁻¹ := inv_eq_iff_eq_inv.mp hzy.symm
    have hzg : z⁻¹ = S.prod * y := by
      rw [hy, mul_inv_rev, mul_comm (z⁻¹), ← mul_assoc, mul_inv_cancel, one_mul]
    rwa [← hzg]

/-- Pointwise-division form of complement duality for `subprodSetLe`. -/
@[to_additive subsumSetLe_eq_singleton_sub_subsumSetGe
/-- Pointwise-subtraction form of complement duality for `subsumSetLe`. -/]
lemma subprodSetLe_eq_singleton_div_subprodSetGe {α : ℕ} {S : Multiset G} (hα : α ≤ S.card) :
    subprodSetLe α S = ({S.prod} : Finset G) / subprodSetGe (S.card - α) S := by
  rw [subprodSetLe_eq_smul_inv_subprodSetGe hα, div_eq_mul_inv, _root_.Finset.singleton_mul]

/-- Complement cardinality duality for multisets: for `α ≤ S.card`,
`#(subprodSetGe α S) = #(subprodSetLe (S.card - α) S)`. -/
@[to_additive existing card_subsumSetGe_eq_card_subsumSetLe]
lemma card_subprodSetGe_eq_card_subprodSetLe {α : ℕ} {S : Multiset G} (hα : α ≤ S.card) :
    #(subprodSetGe α S) = #(subprodSetLe (S.card - α) S) := by
  rw [subprodSetGe_eq_smul_inv_subprodSetLe hα, _root_.Finset.card_smul_finset,
    _root_.Finset.card_inv]

@[to_additive (attr := simp) subsumSet_map_neg]
lemma subprodSet_map_inv (α : ℕ) (S : Multiset G) :
    (S.map Inv.inv).subprodSet α = (S.subprodSet α)⁻¹ := by
  change (S.map (invMonoidHom (α := G))).subprodSet α = (S.subprodSet α)⁻¹
  rw [subprodSet_map]; rfl

@[simp]
lemma subprodSetGe_map_inv (α : ℕ) (S : Multiset G) :
    subprodSetGe α (S.map Inv.inv) = (subprodSetGe α S)⁻¹ := by
  change subprodSetGe α (S.map (invMonoidHom (α := G))) = (subprodSetGe α S)⁻¹
  rw [subprodSetGe_map]; rfl

@[simp]
lemma subprodSetLe_map_inv (α : ℕ) (S : Multiset G) :
    subprodSetLe α (S.map Inv.inv) = (subprodSetLe α S)⁻¹ := by
  change subprodSetLe α (S.map (invMonoidHom (α := G))) = (subprodSetLe α S)⁻¹
  rw [subprodSetLe_map]; rfl

@[to_additive (attr := simp) subsumSetIcc_map_neg]
lemma subprodSetIcc_map_inv (α β : ℕ) (S : Multiset G) :
    subprodSetIcc α β (S.map Inv.inv) = (subprodSetIcc α β S)⁻¹ := by
  change subprodSetIcc α β (S.map (invMonoidHom (α := G))) = (subprodSetIcc α β S)⁻¹
  rw [subprodSetIcc_map]; rfl

lemma card_subprodSetGe_map_inv (α : ℕ) (S : Multiset G) :
    #(subprodSetGe α (S.map Inv.inv)) = #(subprodSetGe α S) := by
  simp

end CommGroup

section AddCommGroup

variable {G : Type*} [DecidableEq G] [AddCommGroup G]

@[simp]
lemma subsumSetGe_map_neg (α : ℕ) (S : Multiset G) :
    subsumSetGe α (S.map Neg.neg) = -(subsumSetGe α S) := by
  let f : G →+ G := ⟨⟨Neg.neg, neg_zero⟩, neg_add⟩
  change subsumSetGe α (S.map f) = -(subsumSetGe α S)
  rw [subsumSetGe_map]
  rfl

@[simp]
lemma subsumSetLe_map_neg (α : ℕ) (S : Multiset G) :
    subsumSetLe α (S.map Neg.neg) = -(subsumSetLe α S) := by
  let f : G →+ G := ⟨⟨Neg.neg, neg_zero⟩, neg_add⟩
  change subsumSetLe α (S.map f) = -(subsumSetLe α S)
  rw [subsumSetLe_map]
  rfl

lemma card_subsumSetGe_map_neg (α : ℕ) (S : Multiset G) :
    #(subsumSetGe α (S.map Neg.neg)) = #(subsumSetGe α S) := by
  simp

end AddCommGroup

end Multiset

namespace Finset

open _root_.Finset

/-! ### Exact and interval threshold subset sums in additive commutative monoids -/

section Definitions

variable {M : Type*} [AddCommMonoid M] [DecidableEq M]

/-- The finset of sums of subsets of `A` of exact cardinality `α`. -/
@[expose] def subsetSumCard (α : ℕ) (A : Finset M) : Finset M :=
  (A.powersetCard α).image fun B ↦ ∑ b ∈ B, b

lemma subsetSumCard_def (α : ℕ) (A : Finset M) :
    subsetSumCard α A = (A.powersetCard α).image fun B ↦ ∑ b ∈ B, b :=
  rfl

@[grind =]
lemma mem_subsetSumCard {α : ℕ} {A : Finset M} {x : M} :
    x ∈ subsetSumCard α A ↔ ∃ B ⊆ A, #B = α ∧ ∑ b ∈ B, b = x := by
  simp only [subsetSumCard_def, mem_image, mem_powersetCard]
  exact ⟨fun ⟨B, ⟨hBA, hcard⟩, hsum⟩ ↦ ⟨B, hBA, hcard, hsum⟩,
    fun ⟨B, hBA, hcard, hsum⟩ ↦ ⟨B, ⟨hBA, hcard⟩, hsum⟩⟩

/-- The finset of sums of subsets of `A` whose cardinality lies in `[α, β]`. -/
@[expose] def subsetSumIcc (α β : ℕ) (A : Finset M) : Finset M :=
  (A.powerset.filter fun B ↦ α ≤ #B ∧ #B ≤ β).image fun B ↦ ∑ b ∈ B, b

lemma subsetSumIcc_def (α β : ℕ) (A : Finset M) :
    subsetSumIcc α β A = (A.powerset.filter fun B ↦ α ≤ #B ∧ #B ≤ β).image fun B ↦ ∑ b ∈ B, b :=
  rfl

@[grind =]
lemma mem_subsetSumIcc {α β : ℕ} {A : Finset M} {x : M} :
    x ∈ subsetSumIcc α β A ↔ ∃ B ⊆ A, α ≤ #B ∧ #B ≤ β ∧ ∑ b ∈ B, b = x := by
  simp only [subsetSumIcc_def, mem_image, mem_filter, mem_powerset]
  exact ⟨fun ⟨B, ⟨hBA, hlo, hhi⟩, hsum⟩ ↦ ⟨B, hBA, hlo, hhi, hsum⟩,
    fun ⟨B, hBA, hlo, hhi, hsum⟩ ↦ ⟨B, ⟨hBA, hlo, hhi⟩, hsum⟩⟩

end Definitions

end Finset

namespace Multiset

open _root_.Multiset

section ValBridges

variable {M : Type*} [DecidableEq M] [AddCommMonoid M]

@[simp]
lemma val_subsumSet_eq_subsetSumCard (α : ℕ) (A : Finset M) :
    A.val.subsumSet α = Finset.subsetSumCard α A := by
  ext x; simp only [mem_subsumSet, Finset.mem_subsetSumCard]
  constructor
  · rintro ⟨T, hTA, hcard, rfl⟩
    let B : Finset M := ⟨T, nodup_of_le hTA A.nodup⟩
    exact ⟨B, _root_.Finset.val_le_iff.mp hTA, hcard, by simp [B]⟩
  · rintro ⟨B, hBA, hcard, rfl⟩
    exact ⟨B.val, _root_.Finset.val_le_iff.mpr hBA, hcard, by simp⟩

@[simp]
lemma val_subsumSetIcc_eq_subsetSumIcc (α β : ℕ) (A : Finset M) :
    subsumSetIcc α β A.val = Finset.subsetSumIcc α β A := by
  ext x; simp only [mem_subsumSetIcc, Finset.mem_subsetSumIcc]
  constructor
  · rintro ⟨T, hTA, hlo, hhi, rfl⟩
    let B : Finset M := ⟨T, nodup_of_le hTA A.nodup⟩
    exact ⟨B, _root_.Finset.val_le_iff.mp hTA, hlo, hhi, by simp [B]⟩
  · rintro ⟨B, hBA, hlo, hhi, rfl⟩
    exact ⟨B.val, _root_.Finset.val_le_iff.mpr hBA, hlo, hhi, by simp⟩

end ValBridges

end Multiset

namespace Finset

open _root_.Finset

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M] [DecidableEq M]

@[simp]
lemma subsetSumCard_zero (A : Finset M) : subsetSumCard 0 A = {0} := by
  rw [← Multiset.val_subsumSet_eq_subsetSumCard, _root_.Multiset.subsumSet_zero]

@[simp]
lemma subsetSumCard_one (A : Finset M) : subsetSumCard 1 A = A := by
  ext x; simp [← Multiset.val_subsumSet_eq_subsetSumCard, _root_.Multiset.subsumSet_one]

@[simp]
lemma subsetSumCard_card (A : Finset M) : subsetSumCard #A A = {∑ a ∈ A, a} := by
  simp [subsetSumCard_def]

lemma subsetSumCard_eq_empty_of_card_lt {α : ℕ} {A : Finset M} (h : #A < α) :
    subsetSumCard α A = ∅ := by
  simp [subsetSumCard_def, powersetCard_eq_empty.mpr h]

@[simp]
lemma subsetSumCard_eq_empty {α : ℕ} {A : Finset M} :
    subsetSumCard α A = ∅ ↔ #A < α := by
  simp [subsetSumCard_def]

@[simp]
lemma subsetSumCard_nonempty_iff {α : ℕ} {A : Finset M} :
    (subsetSumCard α A).Nonempty ↔ α ≤ #A := by
  simp [subsetSumCard_def]

/-- Recursive decomposition of `subsetSumCard (α + 1)` upon inserting a fresh element `a ∉ A`. -/
lemma subsetSumCard_insert (α : ℕ) {a : M} {A : Finset M} (ha : a ∉ A) :
    subsetSumCard (α + 1) (insert a A) = (a +ᵥ subsetSumCard α A) ∪ subsetSumCard (α + 1) A := by
  rw [← Multiset.val_subsumSet_eq_subsetSumCard, insert_val_of_notMem ha,
    _root_.Multiset.subsumSet_cons, Multiset.val_subsumSet_eq_subsetSumCard,
    Multiset.val_subsumSet_eq_subsetSumCard, singleton_add]

@[simp]
lemma subsetSumGe_eq_empty {α : ℕ} {A : Finset M} :
    subsetSumGe α A = ∅ ↔ #A < α := by
  rw [← subsumSetGe_val, Multiset.subsumSetGe_eq_empty, card_def]

lemma subsetSumGe_subset_subsetSum (α : ℕ) (A : Finset M) :
    subsetSumGe α A ⊆ A.subsetSum := by
  rw [← subsetSumGe_zero]
  exact subsetSumGe_anti (Nat.zero_le α)

lemma subsetSumLe_of_card_le {α : ℕ} {A : Finset M} (h : #A ≤ α) :
    subsetSumLe α A = A.subsetSum := by
  rw [← subsumSetLe_val, Multiset.subsumSetLe_of_card_le h,
    subsumSetGe_val, subsetSumGe_zero]

@[simp]
lemma subsetSumIcc_self (α : ℕ) (A : Finset M) : subsetSumIcc α α A = subsetSumCard α A := by
  rw [← Multiset.val_subsumSetIcc_eq_subsetSumIcc, Multiset.subsumSetIcc_self,
    Multiset.val_subsumSet_eq_subsetSumCard]

lemma subsetSumGe_eq_subsetSumIcc (α : ℕ) (A : Finset M) :
    subsetSumGe α A = subsetSumIcc α #A A := by
  rw [← subsumSetGe_val, Multiset.subsumSetGe_eq_subsumSetIcc,
    Multiset.val_subsumSetIcc_eq_subsetSumIcc, card_def]

lemma subsetSumLe_eq_subsetSumIcc (α : ℕ) (A : Finset M) :
    subsetSumLe α A = subsetSumIcc 0 α A := by
  rw [← subsumSetLe_val, Multiset.subsumSetLe_eq_subsumSetIcc,
    Multiset.val_subsumSetIcc_eq_subsetSumIcc]

lemma subsetSumIcc_eq_empty_of_lt {α β : ℕ} {A : Finset M} (h : β < α) :
    subsetSumIcc α β A = ∅ := by
  rw [← Multiset.val_subsumSetIcc_eq_subsetSumIcc]
  exact Multiset.subsumSetIcc_eq_empty_of_lt h

/-- An interval-threshold subset-sum set decomposes as the union of exact-cardinality subset sums
over `[α, β]`. -/
lemma subsetSumIcc_eq_biUnion_Icc (α β : ℕ) (A : Finset M) :
    subsetSumIcc α β A = (Icc α β).biUnion (subsetSumCard · A) := by
  rw [← Multiset.val_subsumSetIcc_eq_subsetSumIcc, Multiset.subsumSetIcc_eq_biUnion_Icc]
  exact biUnion_congr rfl fun k _ ↦ Multiset.val_subsumSet_eq_subsetSumCard k A

/-- A lower-threshold subset-sum set decomposes as the union of exact-cardinality subset sums over
`[α, #A]`. -/
lemma subsetSumGe_eq_biUnion_Icc (α : ℕ) (A : Finset M) :
    subsetSumGe α A = (Icc α #A).biUnion (subsetSumCard · A) := by
  rw [subsetSumGe_eq_subsetSumIcc, subsetSumIcc_eq_biUnion_Icc]

/-- An upper-threshold subset-sum set decomposes as the union of exact-cardinality subset sums over
`Iic α`. -/
lemma subsetSumLe_eq_biUnion_Iic (α : ℕ) (A : Finset M) :
    subsetSumLe α A = (Iic α).biUnion (subsetSumCard · A) := by
  rw [← subsumSetLe_val, Multiset.subsumSetLe_eq_biUnion_Iic]
  exact biUnion_congr rfl fun k _ ↦ Multiset.val_subsumSet_eq_subsetSumCard k A

@[gcongr]
lemma subsetSumCard_mono {α : ℕ} {A₁ A₂ : Finset M} (h : A₁ ⊆ A₂) :
    subsetSumCard α A₁ ⊆ subsetSumCard α A₂ := by
  rw [← Multiset.val_subsumSet_eq_subsetSumCard, ← Multiset.val_subsumSet_eq_subsetSumCard]
  exact _root_.Multiset.subsumSet_mono (val_le_iff.mpr h)

@[gcongr]
lemma subsetSumIcc_mono {α β : ℕ} {A₁ A₂ : Finset M} (h : A₁ ⊆ A₂) :
    subsetSumIcc α β A₁ ⊆ subsetSumIcc α β A₂ := by
  rw [← Multiset.val_subsumSetIcc_eq_subsetSumIcc, ← Multiset.val_subsumSetIcc_eq_subsetSumIcc]
  exact Multiset.subsumSetIcc_mono (val_le_iff.mpr h)

lemma subsetSum_insert_zero (A : Finset M) : (insert (0 : M) A).subsetSum = A.subsetSum := by
  by_cases h0 : (0 : M) ∈ A
  · rw [insert_eq_of_mem h0]
  · rw [← subsetSum_erase_zero (A := insert 0 A), erase_insert h0]

lemma subsetSumGe_insert_zero_zero (A : Finset M) :
    subsetSumGe 0 (insert (0 : M) A) = subsetSumGe 0 A := by
  simp [subsetSum_insert_zero]

/-- Inserting `0 ∉ A` shifts the lower cardinality threshold of `subsetSumGe` down by `1` whenever
`1 ≤ α`. -/
lemma subsetSumGe_insert_zero {A : Finset M} {α : ℕ} (h0 : (0 : M) ∉ A) (hα : 1 ≤ α) :
    subsetSumGe α (insert (0 : M) A) = subsetSumGe (α - 1) A := by
  rw [← subsumSetGe_val, insert_val_of_notMem h0,
    Multiset.subsumSetGe_cons_zero hα, subsumSetGe_val]

/-- When `0 ∈ A` and `1 ≤ α`, erasing `0` from `A` shifts the lower cardinality threshold of
`subsetSumGe` down by `1`. -/
lemma subsetSumGe_erase_zero {A : Finset M} {α : ℕ} (h0 : (0 : M) ∈ A) (hα : 1 ≤ α) :
    subsetSumGe α A = subsetSumGe (α - 1) (A.erase 0) := by
  conv_lhs => rw [← insert_erase h0]
  exact subsetSumGe_insert_zero (notMem_erase 0 A) hα

/-- Applying an additive monoid homomorphism injective on `A` commutes with `subsetSumCard`. -/
lemma subsetSumCard_image_of_injOn {N F : Type*} [AddCommMonoid N] [DecidableEq N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) {A : Finset M} (hf : Set.InjOn f A)
    (α : ℕ) :
    subsetSumCard α (A.image f) = (subsetSumCard α A).image f := by
  rw [← Multiset.val_subsumSet_eq_subsetSumCard, image_val_of_injOn hf,
    _root_.Multiset.subsumSet_map, Multiset.val_subsumSet_eq_subsetSumCard]

/-- Applying an additive monoid homomorphism injective on `A` commutes with `subsetSumIcc`. -/
lemma subsetSumIcc_image_of_injOn {N F : Type*} [AddCommMonoid N] [DecidableEq N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) {A : Finset M} (hf : Set.InjOn f A)
    (α β : ℕ) :
    subsetSumIcc α β (A.image f) = (subsetSumIcc α β A).image f := by
  rw [← Multiset.val_subsumSetIcc_eq_subsetSumIcc, image_val_of_injOn hf,
    Multiset.subsumSetIcc_map, Multiset.val_subsumSetIcc_eq_subsetSumIcc]

/-- Globally injective additive homomorphisms preserve the cardinality of `subsetSumCard`. -/
lemma card_subsetSumCard_image_of_injective {N F : Type*} [AddCommMonoid N] [DecidableEq N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Injective f)
    (α : ℕ) (A : Finset M) :
    #(subsetSumCard α (A.image f)) = #(subsetSumCard α A) := by
  rw [subsetSumCard_image_of_injOn f hf.injOn, card_image_of_injective _ hf]

/-- Globally injective additive homomorphisms preserve the cardinality of `subsetSumLe`. -/
lemma card_subsetSumLe_image_of_injective {N F : Type*} [AddCommMonoid N] [DecidableEq N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Injective f)
    (α : ℕ) (A : Finset M) :
    #(subsetSumLe α (A.image f)) = #(subsetSumLe α A) := by
  have h := subsetSumLe_image_of_injOn (f := AddMonoidHom.ofClass f) (A := A) hf.injOn α
  change subsetSumLe α (A.image f) = (subsetSumLe α A).image f at h
  rw [h, card_image_of_injective _ hf]

/-- Globally injective additive homomorphisms preserve the cardinality of `subsetSumIcc`. -/
lemma card_subsetSumIcc_image_of_injective {N F : Type*} [AddCommMonoid N] [DecidableEq N]
    [FunLike F M N] [AddMonoidHomClass F M N] (f : F) (hf : Function.Injective f)
    (α β : ℕ) (A : Finset M) :
    #(subsetSumIcc α β (A.image f)) = #(subsetSumIcc α β A) := by
  rw [subsetSumIcc_image_of_injOn f hf.injOn, card_image_of_injective _ hf]

/-- For disjoint finsets `A₁` and `A₂`, the Minkowski sum of their `i`- and `j`-subset sums lies in
the `(i + j)`-subset sums of `A₁ ∪ A₂`. -/
lemma add_subset_subsetSumCard_union {A₁ A₂ : Finset M} (hd : Disjoint A₁ A₂) (i j : ℕ) :
    subsetSumCard i A₁ + subsetSumCard j A₂ ⊆ subsetSumCard (i + j) (A₁ ∪ A₂) := by
  have hval : (A₁ ∪ A₂).val = A₁.val + A₂.val := by rw [← disjUnion_eq_union A₁ A₂ hd]; rfl
  rw [← Multiset.val_subsumSet_eq_subsetSumCard, ← Multiset.val_subsumSet_eq_subsetSumCard,
    ← Multiset.val_subsumSet_eq_subsetSumCard, hval]
  exact _root_.Multiset.add_subset_subsumSet_add i j A₁.val A₂.val

/-- For disjoint finsets `A₁` and `A₂`, `subsetSumCard i A₁ + subsetSumGe j A₂` lies in
`subsetSumGe (i + j) (A₁ ∪ A₂)`. -/
lemma add_subset_subsetSumGe_union_left {A₁ A₂ : Finset M} (hd : Disjoint A₁ A₂) (i j : ℕ) :
    subsetSumCard i A₁ + subsetSumGe j A₂ ⊆ subsetSumGe (i + j) (A₁ ∪ A₂) := by
  have hval : (A₁ ∪ A₂).val = A₁.val + A₂.val := by rw [← disjUnion_eq_union A₁ A₂ hd]; rfl
  rw [← Multiset.val_subsumSet_eq_subsetSumCard, ← subsumSetGe_val,
    ← subsumSetGe_val, hval]
  exact Multiset.add_subset_subsumSetGe_add_left i j A₁.val A₂.val

/-- For disjoint finsets `A₁` and `A₂`, `subsetSumGe i A₁ + subsetSumCard j A₂` lies in
`subsetSumGe (i + j) (A₁ ∪ A₂)`. -/
lemma add_subset_subsetSumGe_union_right {A₁ A₂ : Finset M} (hd : Disjoint A₁ A₂) (i j : ℕ) :
    subsetSumGe i A₁ + subsetSumCard j A₂ ⊆ subsetSumGe (i + j) (A₁ ∪ A₂) := by
  have hval : (A₁ ∪ A₂).val = A₁.val + A₂.val := by rw [← disjUnion_eq_union A₁ A₂ hd]; rfl
  rw [← subsumSetGe_val, ← Multiset.val_subsumSet_eq_subsetSumCard,
    ← subsumSetGe_val, hval]
  exact Multiset.add_subset_subsumSetGe_add_right i j A₁.val A₂.val

/-- For disjoint finsets `A₁` and `A₂`, `subsetSumGe i A₁ + subsetSumGe j A₂` lies in
`subsetSumGe (i + j) (A₁ ∪ A₂)`. -/
lemma add_subset_subsetSumGe_union {A₁ A₂ : Finset M} (hd : Disjoint A₁ A₂) (i j : ℕ) :
    subsetSumGe i A₁ + subsetSumGe j A₂ ⊆ subsetSumGe (i + j) (A₁ ∪ A₂) := by
  have hval : (A₁ ∪ A₂).val = A₁.val + A₂.val := by rw [← disjUnion_eq_union A₁ A₂ hd]; rfl
  rw [← subsumSetGe_val, ← subsumSetGe_val, ← subsumSetGe_val, hval]
  exact Multiset.add_subset_subsumSetGe_add i j A₁.val A₂.val

end AddCommMonoid

/-! ### Complement duality and negation in additive commutative groups -/

section AddCommGroup

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Complement duality for `subsetSumGe`: for `α ≤ #A`, sums of subsets of `A` of size at least `α`
coincide with `(∑ a ∈ A, a) +ᵥ (-subsetSumLe (#A - α) A)`. -/
lemma subsetSumGe_eq_vadd_neg_subsetSumLe {α : ℕ} {A : Finset G} (hα : α ≤ #A) :
    subsetSumGe α A = (∑ a ∈ A, a) +ᵥ (-subsetSumLe (#A - α) A) := by
  have hsum : A.val.sum = ∑ a ∈ A, a := by simp
  rw [← subsumSetGe_val, Multiset.subsumSetGe_eq_vadd_neg_subsumSetLe hα,
    subsumSetLe_val, hsum, card_def]

/-- Pointwise-subtraction form of complement duality for `subsetSumGe`. -/
lemma subsetSumGe_eq_singleton_sub_subsetSumLe {α : ℕ} {A : Finset G} (hα : α ≤ #A) :
    subsetSumGe α A = {∑ a ∈ A, a} - subsetSumLe (#A - α) A := by
  rw [subsetSumGe_eq_vadd_neg_subsetSumLe hα, sub_eq_add_neg, singleton_add]

/-- Complement duality for `subsetSumLe`: for `α ≤ #A`, `subsetSumLe α A` coincides with
`(∑ a ∈ A, a) +ᵥ (-subsetSumGe (#A - α) A)`. -/
lemma subsetSumLe_eq_vadd_neg_subsetSumGe {α : ℕ} {A : Finset G} (hα : α ≤ #A) :
    subsetSumLe α A = (∑ a ∈ A, a) +ᵥ (-subsetSumGe (#A - α) A) := by
  have hsum : A.val.sum = ∑ a ∈ A, a := by simp
  rw [← subsumSetLe_val, Multiset.subsumSetLe_eq_vadd_neg_subsumSetGe hα,
    subsumSetGe_val, hsum, card_def]

/-- Pointwise-subtraction form of complement duality for `subsetSumLe`. -/
lemma subsetSumLe_eq_singleton_sub_subsetSumGe {α : ℕ} {A : Finset G} (hα : α ≤ #A) :
    subsetSumLe α A = {∑ a ∈ A, a} - subsetSumGe (#A - α) A := by
  rw [subsetSumLe_eq_vadd_neg_subsetSumGe hα, sub_eq_add_neg, singleton_add]

/-- Dual cardinality identity `#(subsetSumLe α A) = #(subsetSumGe (#A - α) A)` for `α ≤ #A`. -/
lemma card_subsetSumLe_eq_card_subsetSumGe {α : ℕ} {A : Finset G} (hα : α ≤ #A) :
    #(subsetSumLe α A) = #(subsetSumGe (#A - α) A) := by
  rw [subsetSumLe_eq_vadd_neg_subsetSumGe hα, card_vadd_finset, card_neg]

@[simp]
lemma subsetSumCard_neg (α : ℕ) (A : Finset G) :
    subsetSumCard α (-A) = -(subsetSumCard α A) := by
  rw [← image_neg_eq_neg, ← Multiset.val_subsumSet_eq_subsetSumCard,
    image_val_of_injOn neg_injective.injOn, Multiset.subsumSet_map_neg,
    Multiset.val_subsumSet_eq_subsetSumCard]

@[simp]
lemma subsetSumGe_neg (α : ℕ) (A : Finset G) : subsetSumGe α (-A) = -(subsetSumGe α A) := by
  rw [← image_neg_eq_neg, ← subsumSetGe_val,
    image_val_of_injOn neg_injective.injOn, Multiset.subsumSetGe_map_neg,
    subsumSetGe_val]

@[simp]
lemma subsetSumLe_neg (α : ℕ) (A : Finset G) : subsetSumLe α (-A) = -(subsetSumLe α A) := by
  rw [← image_neg_eq_neg, ← subsumSetLe_val,
    image_val_of_injOn neg_injective.injOn, Multiset.subsumSetLe_map_neg,
    subsumSetLe_val]

@[simp]
lemma subsetSumIcc_neg (α β : ℕ) (A : Finset G) :
    subsetSumIcc α β (-A) = -(subsetSumIcc α β A) := by
  rw [← image_neg_eq_neg, ← Multiset.val_subsumSetIcc_eq_subsetSumIcc,
    image_val_of_injOn neg_injective.injOn, Multiset.subsumSetIcc_map_neg,
    Multiset.val_subsumSetIcc_eq_subsetSumIcc]

lemma card_subsetSumCard_neg (α : ℕ) (A : Finset G) :
    #(subsetSumCard α (-A)) = #(subsetSumCard α A) := by simp

lemma card_subsetSumGe_neg (α : ℕ) (A : Finset G) :
    #(subsetSumGe α (-A)) = #(subsetSumGe α A) := by simp

lemma card_subsetSumLe_neg (α : ℕ) (A : Finset G) :
    #(subsetSumLe α (-A)) = #(subsetSumLe α A) := by simp

lemma card_subsetSumIcc_neg (α β : ℕ) (A : Finset G) :
    #(subsetSumIcc α β (-A)) = #(subsetSumIcc α β A) := by simp

end AddCommGroup

/-! ### Exact threshold subset sums of integer intervals `[1, k]` and scaling in `ℤ` -/

section IntInterval

/-- Scaling `A : Finset ℤ` by a nonzero integer `r` commutes with `subsetSumGe`. -/
lemma subsetSumGe_image_mul_int {r : ℤ} (hr : r ≠ 0) (α : ℕ) (A : Finset ℤ) :
    subsetSumGe α (A.image (r * ·)) = (subsetSumGe α A).image (r * ·) :=
  subsetSumGe_image_of_injOn (f := AddMonoidHom.mulLeft r) (mul_right_injective₀ hr).injOn α

/-- Scaling `A : Finset ℤ` by a nonzero integer `r` preserves the cardinality of `subsetSumGe`. -/
lemma card_subsetSumGe_image_mul_int {r : ℤ} (hr : r ≠ 0) (α : ℕ) (A : Finset ℤ) :
    #(subsetSumGe α (A.image (r * ·))) = #(subsetSumGe α A) :=
  card_subsetSumGe_image_of_injective (f := AddMonoidHom.mulLeft r) (mul_right_injective₀ hr) α A

private lemma two_mul_ediv_two_add_one (a : ℤ) : 2 * (a * (a + 1) / 2) = a * (a + 1) := by
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (m + 1), by ring⟩

private lemma two_mul_ediv_two_sub_add_one (k a : ℤ) :
    2 * (a * (2 * k - a + 1) / 2) = a * (2 * k - a + 1) := by
  refine Int.mul_ediv_cancel' ?_
  rcases Int.even_or_odd a with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · exact ⟨m * (2 * k - 2 * m + 1), by ring⟩
  · exact ⟨(2 * m + 1) * (k - m), by ring⟩

private lemma vadd_Icc_int (c a b : ℤ) : c +ᵥ Icc a b = Icc (c + a) (c + b) := by
  ext x; simp only [mem_vadd_finset, mem_Icc, vadd_eq_add]
  exact ⟨fun ⟨y, ⟨_ha, _hb⟩, _hxy⟩ ↦ ⟨by omega, by omega⟩,
    fun ⟨_ha, _hb⟩ ↦ ⟨x - c, ⟨by omega, by omega⟩, by omega⟩⟩

private lemma Icc_union_Icc_eq_Icc {a₁ b₁ a₂ b₂ : ℤ} (ha : a₁ ≤ a₂) (hmid : a₂ ≤ b₁ + 1)
    (hb : b₁ ≤ b₂) :
    Icc a₁ b₁ ∪ Icc a₂ b₂ = Icc a₁ b₂ := by
  ext x; simp only [mem_union, mem_Icc]; omega

private lemma Icc_one_succ_int (k : ℕ) :
    Icc (1 : ℤ) ((k + 1 : ℕ) : ℤ) = insert ((k + 1 : ℕ) : ℤ) (Icc (1 : ℤ) (k : ℤ)) := by
  ext x; simp only [mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]; omega

private lemma sum_Icc_one_int (k : ℕ) :
    ∑ x ∈ Icc (1 : ℤ) k, x = (k : ℤ) * ((k : ℤ) + 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hnot : ((k + 1 : ℕ) : ℤ) ∉ Icc (1 : ℤ) (k : ℤ) := by
      simp only [mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [Icc_one_succ_int, sum_insert hnot, ih]
    have h1 := two_mul_ediv_two_add_one (k : ℤ)
    have h2 := two_mul_ediv_two_add_one ((k + 1 : ℕ) : ℤ)
    push_cast at h2 ⊢; linarith

/-- For `α ≤ k`, the `α`-element subset sums of `[1, k]` in `ℤ` form the contiguous integer interval
`[α(α + 1)/2, α(2k - α + 1)/2]`. -/
theorem subsetSumCard_Icc_one {k α : ℕ} (hα : α ≤ k) :
    subsetSumCard α (Icc (1 : ℤ) k) =
      Icc ((α : ℤ) * (α + 1) / 2) ((α : ℤ) * (2 * k - α + 1) / 2) := by
  induction k generalizing α with
  | zero => obtain rfl : α = 0 := Nat.le_zero.mp hα; simp
  | succ k ih =>
    cases α with
    | zero => simp
    | succ m =>
      rcases eq_or_lt_of_le hα with htop | hlt
      · obtain rfl : m = k := Nat.succ.inj htop
        have hcard : #(Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ)) = m + 1 := by simp [Int.card_Icc]
        have hsub := subsetSumCard_card (Icc (1 : ℤ) ((m + 1 : ℕ) : ℤ))
        rw [hcard] at hsub
        rw [hsub, sum_Icc_one_int]
        have heq :
            ((m + 1 : ℕ) : ℤ) * (2 * ((m + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ) + 1) / 2 =
              ((m + 1 : ℕ) : ℤ) * (((m + 1 : ℕ) : ℤ) + 1) / 2 := by congr 2; ring
        rw [heq, Icc_self]
      · have hmk : m + 1 ≤ k := Nat.lt_succ_iff.mp hlt
        have hnot : ((k + 1 : ℕ) : ℤ) ∉ Icc (1 : ℤ) (k : ℤ) := by
          simp only [mem_Icc, Nat.cast_add, Nat.cast_one]; omega
        rw [Icc_one_succ_int, subsetSumCard_insert m hnot, ih (Nat.le_of_succ_le hmk), ih hmk,
          vadd_Icc_int, union_comm]
        have hL1 := two_mul_ediv_two_add_one ((m + 1 : ℕ) : ℤ)
        have hL0 := two_mul_ediv_two_add_one (m : ℤ)
        have hU0 := two_mul_ediv_two_sub_add_one (k : ℤ) (m : ℤ)
        have hU1 := two_mul_ediv_two_sub_add_one (k : ℤ) ((m + 1 : ℕ) : ℤ)
        have hU2 := two_mul_ediv_two_sub_add_one ((k + 1 : ℕ) : ℤ) ((m + 1 : ℕ) : ℤ)
        have _hmkZ : (m : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hmk
        have _hm0 : (0 : ℤ) ≤ (m : ℤ) := Nat.cast_nonneg m
        push_cast at hL1 hU1 hU2 ⊢
        have h_top :
            (k : ℤ) + 1 + (m : ℤ) * (2 * (k : ℤ) - (m : ℤ) + 1) / 2 =
              ((m : ℤ) + 1) * (2 * ((k : ℤ) + 1) - ((m : ℤ) + 1) + 1) / 2 := by linarith
        rw [h_top]
        exact Icc_union_Icc_eq_Icc (by linarith) (by nlinarith) (by linarith)

/-- For `α ≤ β ≤ k`, the `[α, β]`-threshold subset sums of `[1, k]` in `ℤ` form the integer
interval `[α(α + 1)/2, β(2k - β + 1)/2]`. -/
theorem subsetSumIcc_Icc_one {k α β : ℕ} (hαβ : α ≤ β) (hβk : β ≤ k) :
    subsetSumIcc α β (Icc (1 : ℤ) k) =
      Icc ((α : ℤ) * (α + 1) / 2) ((β : ℤ) * (2 * k - β + 1) / 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hαβ
  clear hαβ
  induction d with
  | zero =>
    rw [Nat.add_zero] at hβk ⊢
    rw [subsetSumIcc_self, subsetSumCard_Icc_one hβk]
  | succ d ih =>
    have hdk : α + d ≤ k := Nat.le_of_succ_le hβk
    rw [subsetSumIcc_eq_biUnion_Icc]
    have hsplit : Icc α (α + (d + 1)) = insert (α + (d + 1)) (Icc α (α + d)) := by
      ext i; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, biUnion_insert, ← subsetSumIcc_eq_biUnion_Icc, ih hdk, subsetSumCard_Icc_one hβk,
      union_comm]
    set i : ℕ := α + d
    have hik : (i : ℤ) + 1 ≤ (k : ℤ) := by exact_mod_cast hβk
    have hαi : (α : ℤ) ≤ (i : ℤ) := by exact_mod_cast Nat.le_add_right α d
    have _hi0 : (0 : ℤ) ≤ (i : ℤ) := Nat.cast_nonneg i
    have _hα0 : (0 : ℤ) ≤ (α : ℤ) := Nat.cast_nonneg α
    have hLα := two_mul_ediv_two_add_one (α : ℤ)
    have hLi1 := two_mul_ediv_two_add_one ((i + 1 : ℕ) : ℤ)
    have hUi := two_mul_ediv_two_sub_add_one (k : ℤ) (i : ℤ)
    have hUi1 := two_mul_ediv_two_sub_add_one (k : ℤ) ((i + 1 : ℕ) : ℤ)
    change Icc ((α : ℤ) * (α + 1) / 2) ((i : ℤ) * (2 * (k : ℤ) - (i : ℤ) + 1) / 2) ∪
        Icc (((i + 1 : ℕ) : ℤ) * (((i + 1 : ℕ) : ℤ) + 1) / 2)
          (((i + 1 : ℕ) : ℤ) * (2 * (k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1) / 2) =
      Icc ((α : ℤ) * (α + 1) / 2)
        (((i + 1 : ℕ) : ℤ) * (2 * (k : ℤ) - ((i + 1 : ℕ) : ℤ) + 1) / 2)
    push_cast at hLi1 hUi1 ⊢
    exact Icc_union_Icc_eq_Icc (by nlinarith) (by nlinarith) (by nlinarith)

/-- For `α ≤ k`, the lower-threshold subset-sum set `subsetSumGe α (Icc 1 k)` in `ℤ` equals the
contiguous integer interval `[α(α + 1)/2, k(k + 1)/2]`. -/
theorem subsetSumGe_Icc_one {k α : ℕ} (hα : α ≤ k) :
    subsetSumGe α (Icc (1 : ℤ) k) =
      Icc ((α : ℤ) * (α + 1) / 2) ((k : ℤ) * (k + 1) / 2) := by
  have hcard : #(Icc (1 : ℤ) k) = k := by simp [Int.card_Icc]
  rw [subsetSumGe_eq_subsetSumIcc, hcard, subsetSumIcc_Icc_one hα le_rfl]
  congr 2; ring

/-- For `α ≤ k`, the upper-threshold subset-sum set `subsetSumLe α (Icc 1 k)` in `ℤ` equals
`[0, α(2k - α + 1)/2]`. -/
theorem subsetSumLe_Icc_one {k α : ℕ} (hα : α ≤ k) :
    subsetSumLe α (Icc (1 : ℤ) k) = Icc 0 ((α : ℤ) * (2 * k - α + 1) / 2) := by
  rw [subsetSumLe_eq_subsetSumIcc, subsetSumIcc_Icc_one (Nat.zero_le α) hα]; simp

/-- Exact cardinality of `subsetSumCard α (Icc 1 k)` in `ℤ` for `α ≤ k`. -/
theorem card_subsetSumCard_Icc_one {k α : ℕ} (hα : α ≤ k) :
    #(subsetSumCard α (Icc (1 : ℤ) k)) = α * (k - α) + 1 := by
  rw [subsetSumCard_Icc_one hα, Int.card_Icc]
  have hL := two_mul_ediv_two_add_one (α : ℤ)
  have hU := two_mul_ediv_two_sub_add_one (k : ℤ) (α : ℤ)
  have hdiff :
      (α : ℤ) * (2 * (k : ℤ) - (α : ℤ) + 1) / 2 + 1 - (α : ℤ) * ((α : ℤ) + 1) / 2 =
        ((α * (k - α) + 1 : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hα, Nat.cast_one]; linarith
  rw [hdiff, Int.toNat_natCast]

/-- Exact cardinality of `subsetSumGe α (Icc 1 k)` in `ℤ` for `α ≤ k`:
`#(subsetSumGe α (Icc 1 k)) = k(k + 1)/2 - α(α + 1)/2 + 1`. -/
theorem card_subsetSumGe_Icc_one {k α : ℕ} (hα : α ≤ k) :
    #(subsetSumGe α (Icc (1 : ℤ) k)) = k * (k + 1) / 2 - α * (α + 1) / 2 + 1 := by
  rw [subsetSumGe_Icc_one hα, Int.card_Icc]
  have hnat_cast : ∀ n : ℕ, ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) / 2 := by
    intro n
    have h1 := two_mul_ediv_two_add_one (n : ℤ)
    have hdvd : 2 ∣ n * (n + 1) := by
      rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (2 * m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have h2Z : (2 : ℤ) * ((n * (n + 1) / 2 : ℕ) : ℤ) = (n : ℤ) * ((n : ℤ) + 1) := by
      exact_mod_cast Nat.mul_div_cancel' hdvd
    linarith
  have hle : α * (α + 1) / 2 ≤ k * (k + 1) / 2 :=
    Nat.div_le_div_right (Nat.mul_le_mul hα (Nat.add_le_add_right hα 1))
  rw [← hnat_cast α, ← hnat_cast k]
  have hdiff :
      ((k * (k + 1) / 2 : ℕ) : ℤ) + 1 - ((α * (α + 1) / 2 : ℕ) : ℤ) =
        ((k * (k + 1) / 2 - α * (α + 1) / 2 + 1 : ℕ) : ℤ) := by omega
  rw [hdiff, Int.toNat_natCast]

end IntInterval

end Finset

namespace Multiset

open _root_.Multiset

/-! ### Layer decomposition and sumset-union decompositions -/

section LayerAndSumsetUnion

/-- **Layer decomposition of bounded-multiplicity multisets**: every multiset `S` whose elements
all have multiplicity at most `r` decomposes as the sum of the `r` nodup finset layers
`{x ∈ S.toFinset | j + 1 ≤ S.count x}` for `0 ≤ j < r`. -/
theorem eq_sum_filter_count_of_count_le {α : Type*} [DecidableEq α] {S : Multiset α} {r : ℕ}
    (hr : ∀ x, S.count x ≤ r) :
    S = ∑ j ∈ _root_.Finset.range r, (S.toFinset.filter fun x ↦ j + 1 ≤ S.count x).val := by
  ext x
  rw [count_sum']
  have hterm :
      ∀ j ∈ _root_.Finset.range r,
        count x (S.toFinset.filter fun y ↦ j + 1 ≤ S.count y).val =
          if j < S.count x then 1 else 0 := by
    intro j _
    by_cases hj : j < S.count x
    · have hmem : x ∈ S.toFinset.filter fun y ↦ j + 1 ≤ S.count y :=
        _root_.Finset.mem_filter.mpr ⟨mem_toFinset.mpr (count_pos.mp (by omega)), hj⟩
      simp only [hj, ↓reduceIte, count_eq_one_of_mem (_root_.Finset.nodup _) hmem]
    · have hnot : x ∉ S.toFinset.filter fun y ↦ j + 1 ≤ S.count y := by
        simp only [_root_.Finset.mem_filter, not_and]; exact fun _ ↦ hj
      simp only [hj, ↓reduceIte, count_eq_zero.mpr hnot]
  rw [_root_.Finset.sum_congr rfl hterm, ← _root_.Finset.sum_filter, _root_.Finset.sum_const,
    smul_eq_mul, mul_one]
  have hfilt : (_root_.Finset.range r).filter (· < S.count x) =
    _root_.Finset.range (S.count x) := by
    ext j; simp only [_root_.Finset.mem_filter, _root_.Finset.mem_range]; have := hr x; omega
  rw [hfilt, _root_.Finset.card_range]

private lemma exists_add_of_le_add {α : Type*} {T M₁ M₂ : Multiset α}
    (h : T ≤ M₁ + M₂) : ∃ T₁ ≤ M₁, ∃ T₂ ≤ M₂, T₁ + T₂ = T := by
  classical
  refine ⟨T ∩ M₁, inter_le_right, T - (T ∩ M₁), ?_,
    by rw [add_comm, _root_.Multiset.sub_add_cancel inter_le_left]⟩
  rw [le_iff_count] at h ⊢
  intro x
  have hx := h x
  rw [count_sub, count_inter]
  rw [count_add] at hx
  omega

private lemma le_sum_finset_iff {ι α : Type*} (s : Finset ι) (S : ι → Multiset α)
    (T : Multiset α) :
    T ≤ ∑ i ∈ s, S i ↔ ∃ U : ι → Multiset α, (∀ i ∈ s, U i ≤ S i) ∧ ∑ i ∈ s, U i = T := by
  classical
  constructor
  · induction s using _root_.Finset.induction_on generalizing T with
    | empty =>
      intro hT; rw [_root_.Finset.sum_empty, nonpos_iff_eq_zero] at hT
      exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (_root_.Finset.notMem_empty _), hT.symm⟩
    | insert a s ha ih =>
      intro hT; rw [_root_.Finset.sum_insert ha] at hT
      obtain ⟨T₁, hT₁, T₂, hT₂, rfl⟩ := exists_add_of_le_add hT
      obtain ⟨U, hU, hUsum⟩ := ih T₂ hT₂
      refine ⟨Function.update U a T₁, fun i hi ↦ ?_, ?_⟩
      · rcases _root_.Finset.mem_insert.mp hi with rfl | his
        · simpa using hT₁
        · rw [Function.update_of_ne (fun h : i = a ↦ ha (by rwa [← h]))]; exact hU i his
      · rw [_root_.Finset.sum_insert ha, Function.update_self]
        have hsum_eq : ∑ i ∈ s, Function.update U a T₁ i = ∑ i ∈ s, U i :=
          _root_.Finset.sum_congr rfl fun i hi ↦
            Function.update_of_ne (fun h : i = a ↦ ha (by rwa [← h])) _ _
        rw [hsum_eq, hUsum]
  · rintro ⟨U, hU, rfl⟩; exact _root_.Finset.sum_le_sum hU

private lemma mem_pointwise_sum_iff {ι M : Type*} [AddCommMonoid M] [DecidableEq M]
    (s : Finset ι) (F : ι → Finset M) (x : M) :
    x ∈ ∑ i ∈ s, F i ↔ ∃ g : ι → M, (∀ i ∈ s, g i ∈ F i) ∧ ∑ i ∈ s, g i = x := by
  classical
  induction s using _root_.Finset.induction_on generalizing x with
  | empty =>
    simp only [_root_.Finset.sum_empty, _root_.Finset.mem_zero, _root_.Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, true_and]
    exact ⟨fun hx ↦ ⟨fun _ ↦ 0, hx.symm⟩, fun ⟨_, hx⟩ ↦ hx.symm⟩
  | insert a s ha ih =>
    rw [_root_.Finset.sum_insert ha, _root_.Finset.mem_add]
    constructor
    · rintro ⟨y, hy, z, hz, rfl⟩
      obtain ⟨g, hg, rfl⟩ := (ih z).mp hz
      refine ⟨Function.update g a y, fun i hi ↦ ?_, ?_⟩
      · rcases _root_.Finset.mem_insert.mp hi with rfl | his
        · simpa using hy
        · rw [Function.update_of_ne (fun h : i = a ↦ ha (by rwa [← h]))]; exact hg i his
      · rw [_root_.Finset.sum_insert ha, Function.update_self]
        congr 1
        exact _root_.Finset.sum_congr rfl fun i hi ↦
          Function.update_of_ne (fun h : i = a ↦ ha (by rwa [← h])) _ _
    · rintro ⟨g, hg, rfl⟩
      rw [_root_.Finset.sum_insert ha]
      exact ⟨g a, hg a (_root_.Finset.mem_insert_self a s), ∑ i ∈ s, g i,
        (ih _).mpr ⟨g, fun i hi ↦ hg i (_root_.Finset.mem_insert_of_mem hi), rfl⟩, rfl⟩

private lemma exists_le_and_sum_eq_of_le_sum {ι : Type*} (s : Finset ι) (βs : ι → ℕ) {α : ℕ}
    (hα : α ≤ ∑ i ∈ s, βs i) :
    ∃ αs : ι → ℕ, (∀ i ∈ s, αs i ≤ βs i) ∧ ∑ i ∈ s, αs i = α := by
  classical
  induction s using _root_.Finset.induction_on generalizing α with
  | empty =>
    rw [_root_.Finset.sum_empty, Nat.le_zero] at hα
    exact ⟨fun _ ↦ 0, fun _ h ↦ absurd h (_root_.Finset.notMem_empty _), hα.symm⟩
  | insert a s ha ih =>
    rw [_root_.Finset.sum_insert ha] at hα
    let u := min α (βs a)
    have hu_le_a : u ≤ βs a := Nat.min_le_right α (βs a)
    have hrem : α - u ≤ ∑ i ∈ s, βs i := by omega
    obtain ⟨αs, hle, hsum⟩ := ih hrem
    refine ⟨Function.update αs a u, fun i hi ↦ ?_, ?_⟩
    · rcases _root_.Finset.mem_insert.mp hi with rfl | his
      · simpa using hu_le_a
      · rw [Function.update_of_ne (fun h : i = a ↦ ha (by rwa [← h]))]; exact hle i his
    · rw [_root_.Finset.sum_insert ha, Function.update_self]
      have hsum_eq : ∑ i ∈ s, Function.update αs a u i = ∑ i ∈ s, αs i :=
        _root_.Finset.sum_congr rfl fun i hi ↦
          Function.update_of_ne (fun h : i = a ↦ ha (by rwa [← h])) _ _
      rw [hsum_eq, hsum]; omega

private lemma exists_subset_of_le_sum_val_univ {ι M : Type*} [Fintype ι] [AddCommMonoid M]
    {A : ι → Finset M} {T : Multiset M} (hT : T ≤ ∑ i, (A i).val) :
    ∃ B : ι → Finset M, (∀ i, B i ⊆ A i) ∧ T.card = ∑ i, #(B i) ∧ T.sum = ∑ i, ∑ b ∈ B i, b := by
  obtain ⟨U, hU, rfl⟩ := (le_sum_finset_iff _root_.Finset.univ (fun i ↦ (A i).val) T).mp hT
  let B : ι → Finset M :=
    fun i ↦ ⟨U i, nodup_of_le (hU i (_root_.Finset.mem_univ i)) (A i).nodup⟩
  refine ⟨B, fun i ↦ _root_.Finset.val_le_iff.mp (hU i (_root_.Finset.mem_univ i)), ?_, ?_⟩
  · rw [card_sum]; rfl
  · rw [sum_sum]; exact _root_.Finset.sum_congr rfl fun i _ ↦ by simp [B]

/-- Exact `α`-subsum set of a finite sum of finsets `∑ i, (A i).val` decomposed as a union of
Minkowski sumsets `∑ i, Finset.subsetSumCard (αs i) (A i)` over tuples `αs` with `αs i ≤ #(A i)`
and `∑ i, αs i = α`. -/
theorem subsumSet_sum_val_eq_biUnion_subsetSumCard {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [DecidableEq M] (A : ι → Finset M) (α : ℕ) :
    (∑ i, (A i).val).subsumSet α =
      ((Fintype.piFinset fun i ↦ _root_.Finset.range (#(A i) + 1)).filter
        fun αs ↦ ∑ i, αs i = α).biUnion
        fun αs ↦ ∑ i, Finset.subsetSumCard (αs i) (A i) := by
  ext x
  simp only [mem_subsumSet, _root_.Finset.mem_biUnion, _root_.Finset.mem_filter,
    Fintype.mem_piFinset, _root_.Finset.mem_range]
  constructor
  · rintro ⟨T, hT, hcard, rfl⟩
    obtain ⟨B, hBA, hTcard, hTsum⟩ := exists_subset_of_le_sum_val_univ hT
    refine ⟨fun i ↦ #(B i), ⟨fun i ↦ Nat.lt_succ_of_le (_root_.Finset.card_le_card (hBA i)),
      hTcard.symm.trans hcard⟩, ?_⟩
    rw [mem_pointwise_sum_iff]
    exact ⟨fun i ↦ ∑ b ∈ B i, b,
      fun i _ ↦ Finset.mem_subsetSumCard.mpr ⟨B i, hBA i, rfl, rfl⟩, hTsum.symm⟩
  · rintro ⟨αs, ⟨_, rfl⟩, hx⟩
    obtain ⟨g, hg, rfl⟩ := (mem_pointwise_sum_iff _root_.Finset.univ _ x).mp hx
    choose B hBA hBcard hBsum using
      fun i ↦ Finset.mem_subsetSumCard.mp (hg i (_root_.Finset.mem_univ i))
    refine ⟨∑ i, (B i).val,
      _root_.Finset.sum_le_sum fun i _ ↦ _root_.Finset.val_le_iff.mpr (hBA i), ?_, ?_⟩
    · rw [card_sum]; exact _root_.Finset.sum_congr rfl fun i _ ↦ hBcard i
    · rw [sum_sum]; exact _root_.Finset.sum_congr rfl fun i _ ↦ by simpa using hBsum i

/-- Lower-threshold subsum set of `∑ i, (A i).val` decomposed as a union of Minkowski sumsets
`∑ i, Finset.subsetSumCard (αs i) (A i)` over tuples `αs` with `αs i ≤ #(A i)` and
`α ≤ ∑ i, αs i`. -/
theorem subsumSetGe_sum_val_eq_biUnion_subsetSumCard {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [DecidableEq M] (A : ι → Finset M) (α : ℕ) :
    subsumSetGe α (∑ i, (A i).val) =
      ((Fintype.piFinset fun i ↦ _root_.Finset.range (#(A i) + 1)).filter
        fun αs ↦ α ≤ ∑ i, αs i).biUnion
        fun αs ↦ ∑ i, Finset.subsetSumCard (αs i) (A i) := by
  ext x
  simp only [mem_subsumSetGe_iff, _root_.Finset.mem_biUnion, _root_.Finset.mem_filter,
    Fintype.mem_piFinset, _root_.Finset.mem_range]
  constructor
  · rintro ⟨T, hT, hcard, rfl⟩
    obtain ⟨B, hBA, hTcard, hTsum⟩ := exists_subset_of_le_sum_val_univ hT
    refine ⟨fun i ↦ #(B i), ⟨fun i ↦ Nat.lt_succ_of_le (_root_.Finset.card_le_card (hBA i)),
      hTcard ▸ hcard⟩, ?_⟩
    rw [mem_pointwise_sum_iff]
    exact ⟨fun i ↦ ∑ b ∈ B i, b,
      fun i _ ↦ Finset.mem_subsetSumCard.mpr ⟨B i, hBA i, rfl, rfl⟩, hTsum.symm⟩
  · rintro ⟨αs, ⟨_, hαs_ge⟩, hx⟩
    obtain ⟨g, hg, rfl⟩ := (mem_pointwise_sum_iff _root_.Finset.univ _ x).mp hx
    choose B hBA hBcard hBsum using
      fun i ↦ Finset.mem_subsetSumCard.mp (hg i (_root_.Finset.mem_univ i))
    refine ⟨∑ i, (B i).val,
      _root_.Finset.sum_le_sum fun i _ ↦ _root_.Finset.val_le_iff.mpr (hBA i), ?_, ?_⟩
    · rw [card_sum]
      exact hαs_ge.trans_eq (_root_.Finset.sum_congr rfl fun i _ ↦ (hBcard i).symm)
    · rw [sum_sum]; exact _root_.Finset.sum_congr rfl fun i _ ↦ by simpa using hBsum i

/-- **Sumset-union identity for threshold subsequence sums**: the lower-threshold subsum set of
`∑ i, (A i).val` equals the union over all tuples `αs` satisfying `αs i ≤ #(A i)` and
`∑ i, αs i = α` of the Minkowski sumsets `∑ i, Finset.subsetSumGe (αs i) (A i)`. -/
theorem subsumSetGe_sum_val_eq_biUnion {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommMonoid M] [DecidableEq M] (A : ι → Finset M) (α : ℕ) :
    subsumSetGe α (∑ i, (A i).val) =
      ((Fintype.piFinset fun i ↦ _root_.Finset.range (#(A i) + 1)).filter
        fun αs ↦ ∑ i, αs i = α).biUnion
        fun αs ↦ ∑ i, Finset.subsetSumGe (αs i) (A i) := by
  ext x
  simp only [mem_subsumSetGe_iff, _root_.Finset.mem_biUnion, _root_.Finset.mem_filter,
    Fintype.mem_piFinset, _root_.Finset.mem_range]
  constructor
  · rintro ⟨T, hT, hcard, rfl⟩
    obtain ⟨B, hBA, hTcard, hTsum⟩ := exists_subset_of_le_sum_val_univ hT
    obtain ⟨αs, hαs_le, hαs_sum⟩ :=
      exists_le_and_sum_eq_of_le_sum _root_.Finset.univ (fun i ↦ #(B i)) (hTcard ▸ hcard)
    refine ⟨αs, ⟨fun i ↦ Nat.lt_succ_of_le ((hαs_le i (_root_.Finset.mem_univ i)).trans
      (_root_.Finset.card_le_card (hBA i))), hαs_sum⟩, ?_⟩
    rw [mem_pointwise_sum_iff]
    exact ⟨fun i ↦ ∑ b ∈ B i, b,
      fun i _ ↦ Finset.mem_subsetSumGe_iff.mpr
        ⟨B i, hBA i, hαs_le i (_root_.Finset.mem_univ i), rfl⟩,
      hTsum.symm⟩
  · rintro ⟨αs, ⟨_, rfl⟩, hx⟩
    obtain ⟨g, hg, rfl⟩ := (mem_pointwise_sum_iff _root_.Finset.univ _ x).mp hx
    choose B hBA hBcard hBsum using
      fun i ↦ Finset.mem_subsetSumGe_iff.mp (hg i (_root_.Finset.mem_univ i))
    refine ⟨∑ i, (B i).val,
      _root_.Finset.sum_le_sum fun i _ ↦ _root_.Finset.val_le_iff.mpr (hBA i), ?_, ?_⟩
    · rw [card_sum]; exact _root_.Finset.sum_le_sum fun i _ ↦ hBcard i
    · rw [sum_sum]; exact _root_.Finset.sum_congr rfl fun i _ ↦ by simpa using hBsum i

end LayerAndSumsetUnion

end Multiset

end PaperLib
