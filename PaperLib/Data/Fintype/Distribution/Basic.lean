/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Indexed Set Distributions and Finite Partition Combinatorics

This module develops indexed set distributions—families `K : A → Set R` of pairwise disjoint
subsets of a ground set `R` whose union is `Set.univ` (equivalently, `A`-labeled partitions of `R`
allowing empty cells)—together with their canonical equivalence to assignment maps `R → A`, finite
cardinality formulas, and pairwise subset-swap operations.

Unlike `IndexedPartition`, cells `K a` are permitted to be empty, so the bundled type
`PaperLib.Fintype.Distribution A R` is in canonical bijection with the full function space `R → A`
via the unique-owner map `r ↦ K.owner r`. Consequently, when `A` and `R` are finite,
`Fintype.card (PaperLib.Fintype.Distribution A R) = Fintype.card A ^ Fintype.card R` and
`Nat.card (PaperLib.Fintype.Distribution A R) = Nat.card A ^ Nat.card R`.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.Fintype.IsDistribution`: predicate characterizing `A`-indexed families `K : A → Set R`
  of pairwise disjoint subsets covering `Set.univ`.
- `PaperLib.Fintype.Distribution`: bundled `A`-indexed distributions of `R`, equipped with
  `FunLike`, `Nonempty`, `Finite`, and `Fintype` instances, together with
  `PaperLib.Fintype.Distribution.ofIsDistribution`, `PaperLib.Fintype.Distribution.owner`,
  `PaperLib.Fintype.Distribution.equivFun`, `PaperLib.Fintype.Distribution.const`, and
  `PaperLib.Fintype.Distribution.swap`.
- `PaperLib.Fintype.swapBundles`: pairwise subset-swap operation on families `K : A → Set R`.

## Main results

- `PaperLib.Fintype.isDistribution_iff`, `PaperLib.Fintype.IsDistribution.disjoint`,
  `PaperLib.Fintype.IsDistribution.iUnion_eq_univ`, `PaperLib.Fintype.IsDistribution.eq_of_mem`,
  `PaperLib.Fintype.IsDistribution.existsUnique_owner`: characterization and elimination lemmas for
  indexed distributions.
- `PaperLib.Fintype.Distribution.toFun_eq_coe`, `PaperLib.Fintype.Distribution.coe_mk`,
  `PaperLib.Fintype.Distribution.disjoint`, `PaperLib.Fintype.Distribution.iUnion_eq_univ`,
  `PaperLib.Fintype.Distribution.isDistribution`,
  `PaperLib.Fintype.Distribution.coe_ofIsDistribution`,
  `PaperLib.Fintype.Distribution.existsUnique_owner`, `PaperLib.Fintype.Distribution.mem_owner_iff`,
  `PaperLib.Fintype.Distribution.mem_self_owner`, `PaperLib.Fintype.Distribution.equivFun_apply`,
  `PaperLib.Fintype.Distribution.equivFun_symm_apply`, `PaperLib.Fintype.Distribution.const_apply`,
  `PaperLib.Fintype.Distribution.owner_const`: owner and equivalence interface for
  `PaperLib.Fintype.Distribution`.
- `PaperLib.Fintype.Distribution.card_eq`, `PaperLib.Fintype.Distribution.nat_card_eq`: exact
  cardinality formulas `|Distribution A R| = |A| ^ |R|` via `Fintype.card` and `Nat.card`.
- `PaperLib.Fintype.swapBundles_apply_left`, `PaperLib.Fintype.swapBundles_apply_right`,
  `PaperLib.Fintype.swapBundles_apply_ne`, `PaperLib.Fintype.isDistribution_swapBundles`,
  `PaperLib.Fintype.Distribution.coe_swap`: closure of indexed distributions under pairwise subset
  swaps.

## References

* [H. B. Enderton, *Elements of Set Theory*][enderton_1977] (1977), Academic Press, Ch. 3
  (Functions, Equivalence Relations and Partitions) & Ch. 6 (Cardinal Numbers), ISBN
  978-0-12-238440-0.
* [R. P. Stanley, *Enumerative Combinatorics, Volume 1*][stanley2012] (2012), Cambridge Studies in
  Advanced Mathematics 49, Ch. 1 (§1.9, The Twelvefold Way), ISBN 978-1-107-60262-5.

## Tags

indexed distribution, set partition, cardinality, subset swap
-/

public section

namespace PaperLib.Fintype

/-! ### Indexed distribution predicate and bundled carrier -/

section Distributions

variable {A R : Type*}

/-- An `A`-indexed distribution of a ground set `R`: a family `K : A → Set R` of pairwise disjoint
subsets covering `Set.univ` (empty cells `K a = ∅` are permitted). -/
@[expose]
def IsDistribution (K : A → Set R) : Prop :=
  (∀ a b : A, a ≠ b → Disjoint (K a) (K b)) ∧ (⋃ a : A, K a) = Set.univ

/-- Logical characterization of `PaperLib.Fintype.IsDistribution`. -/
theorem isDistribution_iff {K : A → Set R} :
    IsDistribution K ↔
      (∀ a b : A, a ≠ b → Disjoint (K a) (K b)) ∧ (⋃ a : A, K a) = Set.univ := Iff.rfl

/-- Pairwise disjointness projection for `PaperLib.Fintype.IsDistribution`. -/
theorem IsDistribution.disjoint {K : A → Set R} (hK : IsDistribution K) {a b : A} (hab : a ≠ b) :
    Disjoint (K a) (K b) := hK.1 a b hab

/-- Covering projection for `PaperLib.Fintype.IsDistribution`. -/
theorem IsDistribution.iUnion_eq_univ {K : A → Set R} (hK : IsDistribution K) :
    (⋃ a : A, K a) = Set.univ := hK.2

/-- If `r` belongs to both `K a` and `K b` in an indexed distribution, then `a = b`. -/
theorem IsDistribution.eq_of_mem {K : A → Set R} (hK : IsDistribution K) {a b : A} {r : R}
    (ha : r ∈ K a) (hb : r ∈ K b) : a = b := by
  by_contra hab
  exact Set.disjoint_left.mp (hK.1 a b hab) ha hb

/-- Every element of `R` belongs to a unique cell `K a` under
`PaperLib.Fintype.IsDistribution K`. -/
theorem IsDistribution.existsUnique_owner {K : A → Set R} (hK : IsDistribution K) (r : R) :
    ∃! a : A, r ∈ K a := by
  obtain ⟨a, ha⟩ := Set.mem_iUnion.mp (hK.2 ▸ Set.mem_univ r)
  exact ⟨a, ha, fun _ hb ↦ hK.eq_of_mem hb ha⟩

/-- Bundled `A`-indexed distribution partitioning `R` into pairwise disjoint (possibly empty)
subsets whose union is `Set.univ`. -/
@[ext]
structure Distribution (A R : Type*) where
  /-- The subset of `R` assigned to each index `a : A`. -/
  toFun : A → Set R
  /-- Distinct indices receive pairwise disjoint subsets. -/
  disjoint' : ∀ a b : A, a ≠ b → Disjoint (toFun a) (toFun b)
  /-- The assigned subsets cover `Set.univ`. -/
  cover' : (⋃ a : A, toFun a) = Set.univ

/-- Function coercion instance for `PaperLib.Fintype.Distribution`. -/
instance : FunLike (Distribution A R) A (Set R) where
  coe := Distribution.toFun
  coe_injective K₁ K₂ h := by cases K₁; cases K₂; congr

/-- Underlying function of a `Distribution` equals its `FunLike` coercion. -/
@[simp, grind =]
theorem Distribution.toFun_eq_coe (K : Distribution A R) : K.toFun = K := rfl

/-- Beta reduction for `Distribution.mk`. -/
@[simp, grind =]
theorem Distribution.coe_mk (f : A → Set R)
    (hd : ∀ a b : A, a ≠ b → Disjoint (f a) (f b)) (hc : (⋃ a : A, f a) = Set.univ) :
    ((⟨f, hd, hc⟩ : Distribution A R) : A → Set R) = f := rfl

/-- Pairwise disjointness of cells in a `Distribution`. -/
theorem Distribution.disjoint (K : Distribution A R) {a b : A} (hab : a ≠ b) :
    Disjoint (K a) (K b) := K.disjoint' a b hab

/-- Covering union of cells in a `Distribution`. -/
theorem Distribution.iUnion_eq_univ (K : Distribution A R) :
    (⋃ a : A, K a) = Set.univ := K.cover'

/-- Coercion of a `Distribution` satisfies `IsDistribution`. -/
theorem Distribution.isDistribution (K : Distribution A R) : IsDistribution K :=
  ⟨K.disjoint', K.cover'⟩

/-- Constructs a bundled `Distribution` from a family satisfying `IsDistribution`. -/
@[expose]
def Distribution.ofIsDistribution (K : A → Set R) (hK : IsDistribution K) :
    Distribution A R := ⟨K, hK.1, hK.2⟩

/-- Coercion of `Distribution.ofIsDistribution` equals the underlying family. -/
@[simp, grind =]
theorem Distribution.coe_ofIsDistribution (K : A → Set R) (hK : IsDistribution K) :
    (Distribution.ofIsDistribution K hK : A → Set R) = K := rfl

/-- Every element of `R` belongs to a unique cell in a `Distribution`. -/
theorem Distribution.existsUnique_owner (K : Distribution A R) (r : R) :
    ∃! a : A, r ∈ K a :=
  K.isDistribution.existsUnique_owner r

/-- The unique index `a : A` whose cell contains `r : R` in distribution `K`. -/
noncomputable def Distribution.owner (K : Distribution A R) (r : R) : A :=
  (K.existsUnique_owner r).choose

/-- Characterization of cell membership via `Distribution.owner`. -/
@[simp, grind =]
theorem Distribution.mem_owner_iff (K : Distribution A R) {r : R} {a : A} :
    r ∈ K a ↔ K.owner r = a := by
  have hspec := (K.existsUnique_owner r).choose_spec
  exact ⟨fun hr ↦ (hspec.2 a hr).symm, fun ha ↦ ha ▸ hspec.1⟩

/-- Every element belongs to the cell of its own owner. -/
theorem Distribution.mem_self_owner (K : Distribution A R) (r : R) :
    r ∈ K (K.owner r) :=
  K.mem_owner_iff.mpr rfl

/-- Canonical equivalence between `Distribution A R` and assignment maps `R → A`. -/
noncomputable def Distribution.equivFun : Distribution A R ≃ (R → A) where
  toFun K r := K.owner r
  invFun f :=
    { toFun := fun a ↦ {r : R | f r = a}
      disjoint' := fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.symm.trans hb)
      cover' := Set.eq_univ_of_forall fun r ↦ Set.mem_iUnion.mpr ⟨f r, rfl⟩ }
  left_inv K := DFunLike.ext _ K fun _ ↦ Set.ext fun _ ↦ K.mem_owner_iff.symm
  right_inv _ := funext fun _ ↦ (Distribution.mem_owner_iff _).mp rfl

/-- Evaluation of `Distribution.equivFun`. -/
@[simp, grind =]
theorem Distribution.equivFun_apply (K : Distribution A R) (r : R) :
    Distribution.equivFun K r = K.owner r := by rfl

/-- Evaluation of the inverse of `Distribution.equivFun`. -/
@[simp, grind =]
theorem Distribution.equivFun_symm_apply (f : R → A) (a : A) :
    Distribution.equivFun.symm f a = {r : R | f r = a} := by rfl

/-- Constant distribution assigning every element of `R` to a single index `a₀ : A`. -/
def Distribution.const (a₀ : A) : Distribution A R where
  toFun := fun a ↦ Set.ofPred fun (_ : R) ↦ a = a₀
  disjoint' := fun _ _ hab ↦ Set.disjoint_left.mpr fun _ ha hb ↦ hab (ha.trans hb.symm)
  cover' := Set.eq_univ_of_forall fun _ ↦ Set.mem_iUnion.mpr ⟨a₀, rfl⟩

/-- Cell evaluation of the constant distribution `Distribution.const a₀`. -/
@[simp, grind =]
theorem Distribution.const_apply (a₀ a : A) :
    (Distribution.const (R := R) a₀) a = Set.ofPred fun (_ : R) ↦ a = a₀ := by rfl

/-- Every element has owner `a₀` under `Distribution.const a₀`. -/
@[simp, grind =]
theorem Distribution.owner_const (a₀ : A) (r : R) :
    (Distribution.const (R := R) a₀).owner r = a₀ :=
  (Distribution.const (R := R) a₀).mem_owner_iff.mp rfl

/-- Nonemptiness of `Distribution A R` whenever `A` is nonempty. -/
instance [Nonempty A] : Nonempty (Distribution A R) :=
  ⟨Distribution.const (Classical.arbitrary A)⟩

/-- Finiteness of `Distribution A R` when both `A` and `R` are finite. -/
instance [Finite A] [Finite R] : Finite (Distribution A R) :=
  Finite.of_equiv (R → A) Distribution.equivFun.symm

/-- `Fintype` instance for `Distribution A R` when both `A` and `R` are `Fintype`. -/
noncomputable instance [Fintype A] [Fintype R] : Fintype (Distribution A R) :=
  let _ := Classical.decEq R
  _root_.Fintype.ofEquiv (R → A) Distribution.equivFun.symm

/-- Cardinality formula `|Distribution A R| = |A| ^ |R|` for finite index and ground types. -/
theorem Distribution.card_eq [Fintype A] [Fintype R] :
    _root_.Fintype.card (Distribution A R) = _root_.Fintype.card A ^ _root_.Fintype.card R := by
  classical rw [_root_.Fintype.card_congr Distribution.equivFun, _root_.Fintype.card_fun]

/-- Decidability-free `Nat.card` formula `Nat.card (Distribution A R) = Nat.card A ^ Nat.card R`. -/
theorem Distribution.nat_card_eq [Finite A] [Finite R] :
    Nat.card (Distribution A R) = Nat.card A ^ Nat.card R := by
  cases nonempty_fintype A
  cases nonempty_fintype R
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Distribution.card_eq]

end Distributions

/-! ### Pairwise subset swaps on indexed distributions -/

section SwapBundles

variable {A R : Type*}

/-- Updated family obtained from `K : A → Set R` when distinct indices `a` and `b` exchange
subsets `R₁` and `R₂`. -/
noncomputable def swapBundles (K : A → Set R) (a b : A) (R₁ R₂ : Set R) (c : A) : Set R := by
  classical
  exact if c = a then (K a \ R₁) ∪ R₂ else if c = b then (K b \ R₂) ∪ R₁ else K c

/-- Value of `swapBundles` at the first index `a`. -/
@[simp, grind =]
theorem swapBundles_apply_left (K : A → Set R) (a b : A) (R₁ R₂ : Set R) :
    swapBundles K a b R₁ R₂ a = (K a \ R₁) ∪ R₂ := by
  classical simp [swapBundles]

/-- Value of `swapBundles` at the second index `b` when `a ≠ b`. -/
@[simp, grind =]
theorem swapBundles_apply_right (K : A → Set R) {a b : A} (hab : a ≠ b) (R₁ R₂ : Set R) :
    swapBundles K a b R₁ R₂ b = (K b \ R₂) ∪ R₁ := by
  classical simp [swapBundles, hab.symm]

/-- Value of `swapBundles` at any non-participating index `c`. -/
@[simp, grind =]
theorem swapBundles_apply_ne (K : A → Set R) {a b c : A}
    (hca : c ≠ a) (hcb : c ≠ b) (R₁ R₂ : Set R) :
    swapBundles K a b R₁ R₂ c = K c := by
  classical simp [swapBundles, hca, hcb]

private theorem swapBundles_subset_union (K : A → Set R) {a b : A}
    (hab : a ≠ b) {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) (c : A) :
    swapBundles K a b R₁ R₂ c ⊆ K a ∪ K b ∪ K c := by
  by_cases hca : c = a
  · rw [hca, swapBundles_apply_left]
    exact fun _ h ↦ h.elim (fun h' ↦ Or.inl (Or.inl h'.1)) (fun h' ↦ Or.inl (Or.inr (hR₂ h')))
  · by_cases hcb : c = b
    · rw [hcb, swapBundles_apply_right K hab]
      exact fun _ h ↦ h.elim (fun h' ↦ Or.inl (Or.inr h'.1)) (fun h' ↦ Or.inl (Or.inl (hR₁ h')))
    · rw [swapBundles_apply_ne K hca hcb]
      exact fun _ hr ↦ Or.inr hr

private theorem disjoint_swapBundles_pair {K : A → Set R} (hK : IsDistribution K)
    {a b : A} (hab : a ≠ b) {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) :
    Disjoint ((K a \ R₁) ∪ R₂) ((K b \ R₂) ∪ R₁) := by
  rw [Set.disjoint_left]
  intro r hra hrb
  rcases hra with ⟨ha, hnot₁⟩ | hr₂ <;> rcases hrb with ⟨hb, hnot₂⟩ | hr₁
  · exact Set.disjoint_left.mp (hK.1 a b hab) ha hb
  · exact hnot₁ hr₁
  · exact hnot₂ hr₂
  · exact Set.disjoint_left.mp (hK.1 a b hab) (hR₁ hr₁) (hR₂ hr₂)

private theorem disjoint_swapBundles_of_ne {K : A → Set R} (hK : IsDistribution K)
    {a b : A} (hab : a ≠ b) {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b)
    {c d : A} (hcd : c ≠ d) (hda : d ≠ a) (hdb : d ≠ b) :
    Disjoint (swapBundles K a b R₁ R₂ c) (swapBundles K a b R₁ R₂ d) := by
  rw [swapBundles_apply_ne K hda hdb, Set.disjoint_left]
  intro r hrc hrd
  rcases swapBundles_subset_union K hab hR₁ hR₂ c hrc with (hra | hrb) | hrc'
  · exact Set.disjoint_left.mp (hK.1 a d hda.symm) hra hrd
  · exact Set.disjoint_left.mp (hK.1 b d hdb.symm) hrb hrd
  · exact Set.disjoint_left.mp (hK.1 c d hcd) hrc' hrd

/-- Swapping subsets `R₁ ⊆ K a` and `R₂ ⊆ K b` between distinct indices preserves
`PaperLib.Fintype.IsDistribution`. -/
theorem isDistribution_swapBundles {K : A → Set R} (hK : IsDistribution K)
    {a b : A} (hab : a ≠ b) {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) :
    IsDistribution (swapBundles K a b R₁ R₂) := by
  refine ⟨fun c d hcd ↦ ?_, Set.eq_univ_of_forall fun r ↦ ?_⟩
  · by_cases hda : d = a
    · by_cases hcb : c = b
      · rw [hcb, hda, swapBundles_apply_right K hab, swapBundles_apply_left]
        exact disjoint_swapBundles_pair hK hab.symm hR₂ hR₁
      · exact (disjoint_swapBundles_of_ne hK hab hR₁ hR₂ hcd.symm (hda ▸ hcd) hcb).symm
    · by_cases hdb : d = b
      · by_cases hca : c = a
        · rw [hca, hdb, swapBundles_apply_left, swapBundles_apply_right K hab]
          exact disjoint_swapBundles_pair hK hab hR₁ hR₂
        · exact (disjoint_swapBundles_of_ne hK hab hR₁ hR₂ hcd.symm hca (hdb ▸ hcd)).symm
      · exact disjoint_swapBundles_of_ne hK hab hR₁ hR₂ hcd hda hdb
  · obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hK.2 ▸ Set.mem_univ r)
    by_cases hca : c = a
    · by_cases hr₁ : r ∈ R₁
      · exact Set.mem_iUnion.mpr ⟨b, by rw [swapBundles_apply_right K hab]; exact Or.inr hr₁⟩
      · exact Set.mem_iUnion.mpr ⟨a, by rw [swapBundles_apply_left]; exact Or.inl ⟨hca ▸ hc, hr₁⟩⟩
    · by_cases hcb : c = b
      · by_cases hr₂ : r ∈ R₂
        · exact Set.mem_iUnion.mpr ⟨a, by rw [swapBundles_apply_left]; exact Or.inr hr₂⟩
        · exact Set.mem_iUnion.mpr
            ⟨b, by rw [swapBundles_apply_right K hab]; exact Or.inl ⟨hcb ▸ hc, hr₂⟩⟩
      · exact Set.mem_iUnion.mpr ⟨c, by rw [swapBundles_apply_ne K hca hcb]; exact hc⟩

/-- Bundled subset swap on a `Distribution A R` exchanging `R₁ ⊆ K a` and `R₂ ⊆ K b` between
distinct indices `a ≠ b`. -/
noncomputable def Distribution.swap (K : Distribution A R) {a b : A} (hab : a ≠ b)
    {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) : Distribution A R :=
  Distribution.ofIsDistribution (swapBundles K a b R₁ R₂)
    (isDistribution_swapBundles K.isDistribution hab hR₁ hR₂)

/-- Coercion of `Distribution.swap` equals `swapBundles`. -/
@[simp, grind =]
theorem Distribution.coe_swap (K : Distribution A R) {a b : A} (hab : a ≠ b)
    {R₁ R₂ : Set R} (hR₁ : R₁ ⊆ K a) (hR₂ : R₂ ⊆ K b) :
    (K.swap hab hR₁ hR₂ : A → Set R) = swapBundles K a b R₁ R₂ := by rfl

end SwapBundles

/-! ### Non-vacuity and sharpness sanity check -/

section Witness

-- Non-vacuity and hypothesis-sharpness check on `Fin 2` and `Fin 3`.
example :
    _root_.Fintype.card (Distribution (Fin 2) (Fin 3)) = 8 ∧
    (∃ K K' : Distribution (Fin 2) (Fin 3),
      (K 0).Nonempty ∧ (K 1).Nonempty ∧ K ≠ K' ∧
      (K' : Fin 2 → Set (Fin 3)) = swapBundles K 0 1 {(0 : Fin 3)} {(2 : Fin 3)}) ∧
    ¬ IsDistribution (fun (_ : Fin 2) ↦ (Set.univ : Set (Fin 3))) ∧
    ¬ IsDistribution (fun (_ : Fin 2) ↦ (∅ : Set (Fin 3))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Distribution.card_eq]
    decide
  · let f : Fin 3 → Fin 2 := fun r ↦ if r = 2 then 1 else 0
    let K : Distribution (Fin 2) (Fin 3) := Distribution.equivFun.symm f
    have h0 : (0 : Fin 3) ∈ K 0 := by simp [K, f]
    have h2 : (2 : Fin 3) ∈ K 1 := by simp [K, f]
    have hR₁ : ({(0 : Fin 3)} : Set (Fin 3)) ⊆ K 0 := Set.singleton_subset_iff.mpr h0
    have hR₂ : ({(2 : Fin 3)} : Set (Fin 3)) ⊆ K 1 := Set.singleton_subset_iff.mpr h2
    let K' : Distribution (Fin 2) (Fin 3) := K.swap (by decide : (0 : Fin 2) ≠ 1) hR₁ hR₂
    refine ⟨K, K', ⟨0, h0⟩, ⟨2, h2⟩, ?_, rfl⟩
    intro heq
    have hmem : (2 : Fin 3) ∈ K' 0 := by
      change (2 : Fin 3) ∈ swapBundles K 0 1 {0} {2} 0
      rw [swapBundles_apply_left]
      exact Or.inr rfl
    rw [← heq] at hmem
    simp [K, f] at hmem
  · intro h
    exact Set.disjoint_left.mp (h.1 0 1 (by decide)) (Set.mem_univ (0 : Fin 3))
      (Set.mem_univ (0 : Fin 3))
  · intro h
    have hmem : (0 : Fin 3) ∈ ⋃ _ : Fin 2, (∅ : Set (Fin 3)) := h.2 ▸ Set.mem_univ (0 : Fin 3)
    obtain ⟨_, h0⟩ := Set.mem_iUnion.mp hmem
    exact h0

end Witness

end PaperLib.Fintype
