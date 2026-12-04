module

public import PaperLib.Algebra.MonoidFactorization.DirectSum
public import PaperLib.Algebra.MonoidFactorization.Witnesses

import PaperLib.Algebra.Group.Equiv.FinsuppAut
import Mathlib.Algebra.Group.Pi.Units

/-!
# Additive Primes and Strong Atoms of Commutative Monoids

This module develops additive primes (`AddCommMonoid.IsAddPrime`) and strong additive atoms
(`AddCommMonoid.IsAddStrongAtom`) over arbitrary additive commutative monoids `M`, extending
`PaperLib.Algebra.MonoidFactorization.Basic`,
`PaperLib.Algebra.MonoidFactorization.DirectSum`, and
`PaperLib.Algebra.MonoidFactorization.Witnesses`:

1. `AddCommMonoid.IsAddPrime`, `AddCommMonoid.IsAddStrongAtom`, `AddCommMonoid.addPrimeSet`, and
   `AddCommMonoid.addStrongAtomSet`, together with reduction invariance (`toReduced`), zero/unit
   behavior, singleton factorization characterization, and the pointed cancellative non-strong-atom
   witness (`AddCommMonoid.isAddStrongAtom_iff_not_exists_nsmul_eq_sum_atoms`).
2. The canonical inclusions `addPrimeSet M ⊆ addStrongAtomSet M ⊆ addAtomSet M` (requiring
   `[IsCancelAdd M]` for the first inclusion) and the UFM characterizations
   `AddCommMonoid.addStrongAtomSet_eq_addAtomSet_of_isUniqueFactorizationAddMonoid` and
   `AddCommMonoid.isUniqueFactorizationAddMonoid_iff_addPrimeSet_eq_addAtomSet`.
3. `AddEquiv` transport and `Set.encard` invariance for `addAtomSet`, `addStrongAtomSet`, and
   `addPrimeSet`.
4. Direct-sum (`Finsupp`) and direct-product (`Pi`) characterizations and `Set.encard` formulas
   for pointed monoids and unit-only monoids/groups.
5. Canonical concrete witnesses (`ℕ`, `ℤ`, `ℚ≥0`, `Fin d → ℕ`, `Fin d → ℤ`) and the strict
   separation `∅ = addPrimeSet hfNotUfSubmonoid ⊂ addStrongAtomSet hfNotUfSubmonoid ⊂
   addAtomSet hfNotUfSubmonoid` on `AddCommMonoid.hfNotUfSubmonoid`.

## Main declarations

- `AddCommMonoid`: `IsAddPrime`, `isAddPrime_def`, `isAddPrime_iff`, `IsAddStrongAtom`,
  `isAddStrongAtom_def`, `isAddStrongAtom_iff`, `IsAddStrongAtom.addIrreducible`,
  `isAddStrongAtom_iff_eq_singleton`, `isAddStrongAtom_of_addIrreducible_forall_pos`,
  `addStrongAtomSet`, `addStrongAtomSet_def`, `mem_addStrongAtomSet_iff`,
  `addStrongAtomSet_subset_addAtomSet`, `addPrimeSet`, `addPrimeSet_def`, `mem_addPrimeSet_iff`,
  `addPrimeSet_eq_empty_of_forall_isAddUnit`, `addStrongAtomSet_eq_empty_of_forall_isAddUnit`,
  `not_isAddPrime_zero`, `not_isAddStrongAtom_zero`, `IsAddPrime.not_isAddUnit`,
  `IsAddStrongAtom.not_isAddUnit`, `isAddPrime_toReduced_iff`, `isAddStrongAtom_toReduced_iff`,
  `exists_pos_nsmul_eq_sum_atoms_of_not_isAddStrongAtom`,
  `isAddStrongAtom_iff_not_exists_nsmul_eq_sum_atoms`, `IsAddPrime.addIrreducible`,
  `IsAddPrime.subsingleton_addFactorizationsOf`, `IsAddPrime.isAddStrongAtom`,
  `addPrimeSet_subset_addStrongAtomSet`,
  `addStrongAtomSet_eq_addAtomSet_of_isUniqueFactorizationAddMonoid`,
  `isUniqueFactorizationAddMonoid_iff_addPrimeSet_eq_addAtomSet`.
- `AddEquiv`: `isAddPrime_map_iff`, `isAddStrongAtom_map_iff`, `addAtomSet_image`,
  `addStrongAtomSet_image`, `addPrimeSet_image`, `addAtomSet_encard_eq`,
  `addStrongAtomSet_encard_eq`, `addPrimeSet_encard_eq`.
- `Finsupp` & `Pi`: `Finsupp.isAddStrongAtom_iff_of_subsingleton_addUnits`,
  `Finsupp.addAtomSetEquivSigma`, `Finsupp.addStrongAtomSetEquivSigma`,
  `Finsupp.addAtomSet_encard`, `Finsupp.addStrongAtomSet_encard`,
  `Pi.addIrreducible_iff_of_subsingleton_addUnits`,
  `Pi.isAddStrongAtom_iff_of_subsingleton_addUnits`, `Pi.addAtomSet_encard`,
  `Pi.addStrongAtomSet_encard`, `Pi.addAtomSet_eq_empty_of_forall_isAddUnit`,
  `Pi.addStrongAtomSet_eq_empty_of_forall_isAddUnit`, `Pi.addAtomSet_encard_of_forall_isAddUnit`,
  `Pi.addStrongAtomSet_encard_of_forall_isAddUnit`.
- Concrete witnesses: `Nat.{addAtomSet_eq,addStrongAtomSet_eq,addPrimeSet_eq}`,
  `Nat.{addAtomSet_encard,addStrongAtomSet_encard,addPrimeSet_encard}`,
  `Int.{addAtomSet_eq_empty,addStrongAtomSet_eq_empty,addPrimeSet_eq_empty}`,
  `Int.{addAtomSet_encard,addStrongAtomSet_encard,addPrimeSet_encard}`,
  `NNRat.{addPrimeSet_eq_empty,addStrongAtomSet_eq_empty,addAtomSet_eq_empty}`,
  `NNRat.{addPrimeSet_encard,addStrongAtomSet_encard,addAtomSet_encard}`,
  `Pi.{finNat_addAtomSet_encard,finNat_addStrongAtomSet_encard}`,
  `Pi.{finInt_addAtomSet_eq_empty,finInt_addStrongAtomSet_eq_empty,finInt_addPrimeSet_eq_empty}`,
  `Pi.{finInt_addAtomSet_encard,finInt_addStrongAtomSet_encard,finInt_addPrimeSet_encard}`,
  `AddCommMonoid.{addAtomSet_hfNotUfSubmonoid,addStrongAtomSet_hfNotUfSubmonoid}`,
  `AddCommMonoid.addPrimeSet_hfNotUfSubmonoid`,
  `AddCommMonoid.addPrimeSet_ssubset_addStrongAtomSet_hfNotUfSubmonoid`,
  `AddCommMonoid.addStrongAtomSet_ssubset_addAtomSet_hfNotUfSubmonoid`.
-/

@[expose] public section

open _root_.AddCommMonoid PaperLib
open _root_.PaperLib.AddCommMonoid
open scoped PaperLib.Finsupp

namespace AddCommMonoid

section Definitions

/-- An element `p : M` of an additive commutative monoid is *additively prime* if it is not an
additive unit and whenever `p` additively divides `b + c`, `p` additively divides `b` or `c`. -/
def IsAddPrime {M : Type*} [AddCommMonoid M] (p : M) : Prop :=
  ¬ IsAddUnit p ∧ ∀ b c : M, (∃ q : M, b + c = p + q) → (∃ q : M, b = p + q) ∨ (∃ q : M, c = p + q)

/-- Definitional equality for `AddCommMonoid.IsAddPrime`. -/
lemma isAddPrime_def {M : Type*} [AddCommMonoid M] (p : M) :
    IsAddPrime p =
      (¬ IsAddUnit p ∧
        ∀ b c : M, (∃ q : M, b + c = p + q) → (∃ q : M, b = p + q) ∨ (∃ q : M, c = p + q)) :=
  rfl

/-- Characterization of `AddCommMonoid.IsAddPrime`. -/
@[simp, grind =]
lemma isAddPrime_iff {M : Type*} [AddCommMonoid M] {p : M} :
    IsAddPrime p ↔
      ¬ IsAddUnit p ∧
        ∀ b c : M, (∃ q : M, b + c = p + q) → (∃ q : M, b = p + q) ∨ (∃ q : M, c = p + q) :=
  Iff.rfl

/-- An additive atom `a : M` is a *strong atom* if `n • a` has at most one formal additive
factorization for every `n : ℕ`. -/
def IsAddStrongAtom {M : Type*} [AddCommMonoid M] (a : M) : Prop :=
  AddIrreducible a ∧ ∀ n : ℕ, (addFactorizationsOf (n • a)).Subsingleton

/-- Definitional equality for `AddCommMonoid.IsAddStrongAtom`. -/
lemma isAddStrongAtom_def {M : Type*} [AddCommMonoid M] (a : M) :
    IsAddStrongAtom a = (AddIrreducible a ∧ ∀ n : ℕ, (addFactorizationsOf (n • a)).Subsingleton) :=
  rfl

/-- Characterization of `AddCommMonoid.IsAddStrongAtom`. -/
@[simp, grind =]
lemma isAddStrongAtom_iff {M : Type*} [AddCommMonoid M] {a : M} :
    IsAddStrongAtom a ↔ AddIrreducible a ∧ ∀ n : ℕ, (addFactorizationsOf (n • a)).Subsingleton :=
  Iff.rfl

/-- The set of all strong additive atoms of `M`. -/
def addStrongAtomSet (M : Type*) [AddCommMonoid M] : Set M := {a : M | IsAddStrongAtom a}

/-- Definitional unfolding of `AddCommMonoid.addStrongAtomSet`. -/
lemma addStrongAtomSet_def (M : Type*) [AddCommMonoid M] :
    addStrongAtomSet M = {a : M | IsAddStrongAtom a} := rfl

/-- The set of all additive prime elements of `M`. -/
def addPrimeSet (M : Type*) [AddCommMonoid M] : Set M := {p : M | IsAddPrime p}

/-- Definitional unfolding of `AddCommMonoid.addPrimeSet`. -/
lemma addPrimeSet_def (M : Type*) [AddCommMonoid M] :
    addPrimeSet M = {p : M | IsAddPrime p} := rfl

variable {M : Type*} [AddCommMonoid M]

/-- Every strong additive atom is additively irreducible. -/
theorem IsAddStrongAtom.addIrreducible {a : M} (ha : IsAddStrongAtom a) : AddIrreducible a := ha.1

private lemma single_nsmul_mem_addFactorizationsOf {a : M} (ha : AddIrreducible a) (n : ℕ) :
    Finsupp.single ⟨toReduced a, addIrreducible_toReduced_iff.mpr ha⟩ n ∈
      addFactorizationsOf (n • a) := by
  rw [mem_addFactorizationsOf_iff, addFactorizationMap_single, map_nsmul]

/-- An additive atom `a` is strong if and only if for every `n : ℕ`, the set of formal additive
factorizations of `n • a` equals the singleton of `n` copies of `toReduced a`. -/
theorem isAddStrongAtom_iff_eq_singleton {a : M} (ha : AddIrreducible a) :
    IsAddStrongAtom a ↔
      ∀ n : ℕ, addFactorizationsOf (n • a) =
        {Finsupp.single ⟨toReduced a, addIrreducible_toReduced_iff.mpr ha⟩ n} := by
  rw [isAddStrongAtom_iff]
  refine ⟨fun ⟨_, hsub⟩ n ↦
      (hsub n).eq_singleton_of_mem (single_nsmul_mem_addFactorizationsOf ha n),
    fun h ↦ ⟨ha, fun n ↦ by rw [h n]; exact Set.subsingleton_singleton⟩⟩

/-- To show an additive atom `a` is strong, it suffices to check uniqueness of factorizations of
`n • a` for positive `n : ℕ`. -/
theorem isAddStrongAtom_of_addIrreducible_forall_pos {a : M} (ha : AddIrreducible a)
    (h : ∀ n : ℕ, 0 < n → (addFactorizationsOf (n • a)).Subsingleton) :
    IsAddStrongAtom a := by
  refine ⟨ha, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [zero_nsmul, addFactorizationsOf_zero]; exact Set.subsingleton_singleton
  · exact h n hn

/-- Membership criterion for `AddCommMonoid.addStrongAtomSet M`. -/
@[simp, grind =]
lemma mem_addStrongAtomSet_iff {a : M} : a ∈ addStrongAtomSet M ↔ IsAddStrongAtom a := Iff.rfl

/-- Every strong additive atom belongs to `addAtomSet M`. -/
theorem addStrongAtomSet_subset_addAtomSet : addStrongAtomSet M ⊆ addAtomSet M :=
  fun _ ha ↦ mem_addAtomSet_iff.mpr ha.addIrreducible

/-- Membership criterion for `AddCommMonoid.addPrimeSet M`. -/
@[simp, grind =]
lemma mem_addPrimeSet_iff {p : M} : p ∈ addPrimeSet M ↔ IsAddPrime p := Iff.rfl

/-- If every element of `M` is an additive unit, `M` has no additive primes. -/
theorem addPrimeSet_eq_empty_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    addPrimeSet M = ∅ := by ext p; simp [h p]

/-- If every element of `M` is an additive unit, `M` has no strong additive atoms. -/
theorem addStrongAtomSet_eq_empty_of_forall_isAddUnit (h : ∀ x : M, IsAddUnit x) :
    addStrongAtomSet M = ∅ :=
  Set.eq_empty_of_subset_empty
    (addStrongAtomSet_subset_addAtomSet.trans (addAtomSet_eq_empty_of_forall_isAddUnit h).le)

/-- `0` is never additively prime. -/
theorem not_isAddPrime_zero : ¬ IsAddPrime (0 : M) := fun hp ↦ hp.1 isAddUnit_zero

/-- `0` is never a strong additive atom. -/
theorem not_isAddStrongAtom_zero : ¬ IsAddStrongAtom (0 : M) :=
  fun ha ↦ ha.addIrreducible.not_isAddUnit isAddUnit_zero

/-- An additive prime is not an additive unit. -/
theorem IsAddPrime.not_isAddUnit {p : M} (hp : IsAddPrime p) : ¬ IsAddUnit p := hp.1

/-- A strong additive atom is not an additive unit. -/
theorem IsAddStrongAtom.not_isAddUnit {a : M} (ha : IsAddStrongAtom a) : ¬ IsAddUnit a :=
  ha.addIrreducible.not_isAddUnit

private lemma exists_add_eq_toReduced_iff {x p : M} :
    (∃ r : ReducedAddMonoid M, toReduced x = toReduced p + r) ↔ ∃ q : M, x = p + q := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨q₀, rfl⟩ := toReduced_surjective r
    obtain ⟨u, hu⟩ := toReduced_eq_iff.mp ((map_add toReduced p q₀).symm ▸ hr).symm
    exact ⟨q₀ + (u : M), by rw [← hu, add_assoc]⟩
  · rintro ⟨q, rfl⟩; exact ⟨toReduced q, map_add toReduced p q⟩

/-- Additive primality is invariant under passage to `ReducedAddMonoid M`. -/
theorem isAddPrime_toReduced_iff {p : M} : IsAddPrime (toReduced p) ↔ IsAddPrime p := by
  simp only [isAddPrime_iff, toReduced_eq_zero_iff, isAddUnit_iff_eq_zero]
  refine and_congr Iff.rfl ⟨fun h b c ⟨q, hbc⟩ ↦ ?_, fun h y z ⟨r, hyz⟩ ↦ ?_⟩
  · rcases h (toReduced b) (toReduced c) ⟨toReduced q, by rw [← map_add, hbc, map_add]⟩ with
      hb | hc
    · exact Or.inl (exists_add_eq_toReduced_iff.mp hb)
    · exact Or.inr (exists_add_eq_toReduced_iff.mp hc)
  · obtain ⟨b, rfl⟩ := toReduced_surjective y
    obtain ⟨c, rfl⟩ := toReduced_surjective z
    rw [← map_add] at hyz
    rcases h b c (exists_add_eq_toReduced_iff.mp ⟨r, hyz⟩) with hb | hc
    · exact Or.inl (exists_add_eq_toReduced_iff.mpr hb)
    · exact Or.inr (exists_add_eq_toReduced_iff.mpr hc)

private noncomputable def reducedAtomEquiv :
    {a : ReducedAddMonoid M // AddIrreducible a} ≃
      {b : ReducedAddMonoid (ReducedAddMonoid M) // AddIrreducible b} where
  toFun a := ⟨toReducedEquiv (ReducedAddMonoid M) a.1,
    a.2.map (toReducedEquiv (ReducedAddMonoid M))⟩
  invFun b := ⟨(toReducedEquiv (ReducedAddMonoid M)).symm b.1,
    b.2.map (toReducedEquiv (ReducedAddMonoid M)).symm⟩
  left_inv a := Subtype.ext ((toReducedEquiv (ReducedAddMonoid M)).symm_apply_apply a.1)
  right_inv b := Subtype.ext ((toReducedEquiv (ReducedAddMonoid M)).apply_symm_apply b.1)

private lemma addFactorizationMap_domCongr_reducedAtomEquiv (z : AddFactorization M) :
    addFactorizationMap (ReducedAddMonoid M) (Finsupp.domCongr reducedAtomEquiv z) =
      toReducedEquiv (ReducedAddMonoid M) (addFactorizationMap M z) := by
  refine z.induction (by simp) fun a k f _ _ ih ↦ ?_
  rw [map_add, PaperLib.Finsupp.domCongr_single, map_add, addFactorizationMap_single, ih,
    map_add (addFactorizationMap M), addFactorizationMap_single, map_add, map_nsmul]; rfl

private lemma addFactorizationsOf_toReduced_eq (x : M) :
    addFactorizationsOf (toReduced x) =
      Finsupp.domCongr reducedAtomEquiv '' addFactorizationsOf x := by
  ext w
  constructor
  · intro hw
    let z := (Finsupp.domCongr (reducedAtomEquiv (M := M))).symm w
    refine ⟨z, ?_, (Finsupp.domCongr (reducedAtomEquiv (M := M))).apply_symm_apply w⟩
    rw [mem_addFactorizationsOf_iff] at hw ⊢
    apply (toReducedEquiv (ReducedAddMonoid M)).injective
    rw [← addFactorizationMap_domCongr_reducedAtomEquiv,
      (Finsupp.domCongr (reducedAtomEquiv (M := M))).apply_symm_apply, hw, toReducedEquiv_apply]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_addFactorizationsOf_iff] at hz ⊢
    rw [addFactorizationMap_domCongr_reducedAtomEquiv, hz, toReducedEquiv_apply]

/-- Strong additive atomicity is invariant under passage to `ReducedAddMonoid M`. -/
theorem isAddStrongAtom_toReduced_iff {a : M} :
    IsAddStrongAtom (toReduced a) ↔ IsAddStrongAtom a := by
  rw [isAddStrongAtom_iff, isAddStrongAtom_iff, addIrreducible_toReduced_iff]
  refine and_congr Iff.rfl (forall_congr' fun n ↦ ?_)
  rw [← map_nsmul toReduced, addFactorizationsOf_toReduced_eq]
  exact (Finsupp.domCongr (reducedAtomEquiv (M := M))).injective.subsingleton_image_iff

end Definitions

section PointedCancellative

variable {M : Type*} [AddCommMonoid M]

private noncomputable def pointedAtomEquivReduced [Subsingleton (AddUnits M)] :
    {b : M // AddIrreducible b} ≃ {r : ReducedAddMonoid M // AddIrreducible r} where
  toFun b := ⟨toReducedEquiv M b.1, b.2.map (toReducedEquiv M)⟩
  invFun r := ⟨(toReducedEquiv M).symm r.1, r.2.map (toReducedEquiv M).symm⟩
  left_inv b := Subtype.ext ((toReducedEquiv M).symm_apply_apply b.1)
  right_inv r := Subtype.ext ((toReducedEquiv M).apply_symm_apply r.1)

private lemma sum_atoms_single (b : {r : M // AddIrreducible r}) (k : ℕ) :
    ((Finsupp.single b k).sum fun c m ↦ m • (c : M)) = k • (b : M) :=
  Finsupp.sum_single_index (zero_nsmul _)

private lemma sum_atoms_add (f g : {r : M // AddIrreducible r} →₀ ℕ) :
    ((f + g).sum fun c m ↦ m • (c : M)) =
      (f.sum fun c m ↦ m • (c : M)) + (g.sum fun c m ↦ m • (c : M)) :=
  Finsupp.sum_add_index' (fun _ ↦ zero_nsmul _) (fun _ _ _ ↦ add_nsmul _ _ _)

private lemma addFactorizationMap_domCongr_pointedAtomEquivReduced [Subsingleton (AddUnits M)]
    (f : {b : M // AddIrreducible b} →₀ ℕ) :
    addFactorizationMap M (Finsupp.domCongr pointedAtomEquivReduced f) =
      toReducedEquiv M (f.sum fun b k ↦ k • (b : M)) := by
  refine f.induction ?_ ?_
  · simp
  · intro b k g hb _ ih
    rw [map_add, PaperLib.Finsupp.domCongr_single, map_add, addFactorizationMap_single, ih,
      sum_atoms_add, sum_atoms_single, map_add, map_nsmul]
    rfl

private lemma sum_atoms_eq_zero_iff (g : {b : M // AddIrreducible b} →₀ ℕ) :
    (g.sum fun b k ↦ k • (b : M)) = 0 ↔ g = 0 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hne
    have hgb : g b ≠ 0 := Finsupp.mem_support_iff.mp hb
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hgb
    have hsplit : (g.sum fun c k ↦ k • (c : M)) =
        g b • (b : M) + (g.erase b).sum fun c k ↦ k • (c : M) :=
      (Finsupp.add_sum_erase' g b (fun c k ↦ k • (c : M)) (fun _ ↦ zero_nsmul _)).symm
    rw [hm, succ_nsmul', add_assoc] at hsplit
    have hsum0 : (b : M) + (m • (b : M) + (g.erase b).sum fun c k ↦ k • (c : M)) = 0 :=
      hsplit.symm.trans h
    have hb_unit : IsAddUnit (b : M) := (_root_.IsAddUnit.add_iff.mp (hsum0 ▸ isAddUnit_zero)).1
    exact b.2.not_isAddUnit hb_unit
  · rintro rfl
    simp

/-- In a pointed cancellative additive commutative monoid, if an atom `a` is not strong, then some
positive multiple `n • a` equals a sum of atoms other than `a`. -/
theorem exists_pos_nsmul_eq_sum_atoms_of_not_isAddStrongAtom
    [IsCancelAdd M] [Subsingleton (AddUnits M)] {a : M} (ha : AddIrreducible a)
    (hna : ¬ IsAddStrongAtom a) :
    ∃ (n : ℕ) (f : {b : M // AddIrreducible b} →₀ ℕ),
      0 < n ∧ f ⟨a, ha⟩ = 0 ∧ (f.sum fun b k ↦ k • (b : M)) = n • a := by
  let Φ : ({b : M // AddIrreducible b} →₀ ℕ) ≃+ AddFactorization M :=
    Finsupp.domCongr pointedAtomEquivReduced
  rw [isAddStrongAtom_iff_eq_singleton ha] at hna
  push Not at hna
  obtain ⟨n, hne⟩ := hna
  let r₀ : {r : ReducedAddMonoid M // AddIrreducible r} :=
    ⟨toReduced a, addIrreducible_toReduced_iff.mpr ha⟩
  have hz₀ : Finsupp.single r₀ n ∈ addFactorizationsOf (n • a) :=
    single_nsmul_mem_addFactorizationsOf ha n
  have hex : ∃ z ∈ addFactorizationsOf (n • a), z ≠ Finsupp.single r₀ n := by
    by_contra hnot
    push Not at hnot
    apply hne
    ext z
    exact ⟨fun hz ↦ hnot z hz, fun hz ↦ hz ▸ hz₀⟩
  obtain ⟨z, hz_mem, hz_ne⟩ := hex
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    subst hn0
    rw [zero_nsmul, addFactorizationsOf_zero, Set.mem_singleton_iff] at hz_mem
    exact hz_ne (hz_mem.trans (Finsupp.single_zero r₀).symm)
  let g : {b : M // AddIrreducible b} →₀ ℕ := Φ.symm z
  have hΦ_single : Φ (Finsupp.single ⟨a, ha⟩ n) = Finsupp.single r₀ n := by
    simp [Φ, pointedAtomEquivReduced, r₀]
  have hg_ne : g ≠ Finsupp.single ⟨a, ha⟩ n := fun h ↦
    hz_ne (by rw [← hΦ_single, ← h]; exact (Φ.apply_symm_apply z).symm)
  have hg_sum : (g.sum fun b k ↦ k • (b : M)) = n • a := by
    apply (toReducedEquiv M).injective
    rw [← addFactorizationMap_domCongr_pointedAtomEquivReduced,
      show Φ g = z from Φ.apply_symm_apply z, mem_addFactorizationsOf_iff.mp hz_mem,
      toReducedEquiv_apply]
  let k : ℕ := g ⟨a, ha⟩
  let g' : {b : M // AddIrreducible b} →₀ ℕ := g.erase ⟨a, ha⟩
  have hg_eq : g = Finsupp.single ⟨a, ha⟩ k + g' := (Finsupp.single_add_erase ⟨a, ha⟩ g).symm
  have hg_split : (g.sum fun b m ↦ m • (b : M)) = k • a + (g'.sum fun b m ↦ m • (b : M)) := by
    conv_lhs => rw [hg_eq]
    rw [sum_atoms_add, sum_atoms_single]
  have hk_lt : k < n := by
    by_contra hle
    have hnk : n ≤ k := Nat.le_of_not_lt hle
    have hkn : (k - n) • a + (g'.sum fun b m ↦ m • (b : M)) = 0 := add_left_cancel (a := n • a) <|
      calc n • a + ((k - n) • a + (g'.sum fun b m ↦ m • (b : M)))
          = (n + (k - n)) • a + (g'.sum fun b m ↦ m • (b : M)) := by rw [← add_assoc, ← add_nsmul]
        _ = k • a + (g'.sum fun b m ↦ m • (b : M)) := by rw [Nat.add_sub_cancel' hnk]
        _ = n • a := hg_split.symm.trans hg_sum
        _ = n • a + 0 := (add_zero _).symm
    have hunit := _root_.IsAddUnit.add_iff.mp (hkn ▸ isAddUnit_zero)
    have hkn0 : (k - n) • a = 0 := isAddUnit_iff_eq_zero.mp hunit.1
    have hkn_eq : k = n := by
      by_contra hk_ne
      obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero
        (Nat.sub_pos_of_lt (lt_of_le_of_ne hnk (Ne.symm hk_ne))).ne'
      rw [hr, succ_nsmul'] at hkn0
      exact ha.not_isAddUnit (_root_.IsAddUnit.add_iff.mp (hkn0 ▸ isAddUnit_zero)).1
    exact hg_ne (by
      rw [hg_eq, hkn_eq, (sum_atoms_eq_zero_iff g').mp (isAddUnit_iff_eq_zero.mp hunit.2),
        add_zero])
  refine ⟨n - k, g', Nat.sub_pos_of_lt hk_lt, Finsupp.erase_same, add_left_cancel (a := k • a) ?_⟩
  calc
    k • a + (g'.sum fun b m ↦ m • (b : M)) = n • a := hg_split.symm.trans hg_sum
    _ = (k + (n - k)) • a := by rw [Nat.add_sub_cancel' hk_lt.le]
    _ = k • a + (n - k) • a := add_nsmul _ _ _

/-- In a pointed cancellative additive commutative monoid, an atom `a` is strong if and only if no
positive multiple `n • a` can be expressed as a sum of atoms distinct from `a`. -/
theorem isAddStrongAtom_iff_not_exists_nsmul_eq_sum_atoms
    [IsCancelAdd M] [Subsingleton (AddUnits M)] {a : M} (ha : AddIrreducible a) :
    IsAddStrongAtom a ↔
      ¬ ∃ (n : ℕ) (f : {b : M // AddIrreducible b} →₀ ℕ),
        0 < n ∧ f ⟨a, ha⟩ = 0 ∧ (f.sum fun b k ↦ k • (b : M)) = n • a := by
  constructor
  · rintro hsa ⟨n, f, hn, hfa, hsum⟩
    let Φ : ({b : M // AddIrreducible b} →₀ ℕ) ≃+ AddFactorization M :=
      Finsupp.domCongr pointedAtomEquivReduced
    have hf_mem : Φ f ∈ addFactorizationsOf (n • a) := by
      rw [mem_addFactorizationsOf_iff, addFactorizationMap_domCongr_pointedAtomEquivReduced, hsum,
        toReducedEquiv_apply]
    have hs_mem : Φ (Finsupp.single ⟨a, ha⟩ n) ∈ addFactorizationsOf (n • a) := by
      rw [mem_addFactorizationsOf_iff, addFactorizationMap_domCongr_pointedAtomEquivReduced,
        sum_atoms_single, toReducedEquiv_apply]
    have hcontra := DFunLike.congr_fun (Φ.injective ((hsa.2 n) hf_mem hs_mem)) ⟨a, ha⟩
    rw [hfa, Finsupp.single_eq_same] at hcontra
    exact hn.ne hcontra
  · intro hnot
    by_contra hna
    exact hnot (exists_pos_nsmul_eq_sum_atoms_of_not_isAddStrongAtom ha hna)

end PointedCancellative

section InclusionsAndUFM

variable {M : Type*} [AddCommMonoid M]

private lemma finsupp_split_single_one {α : Type*} (z : α →₀ ℕ) (a : α) {m : ℕ}
    (hm : z a = m.succ) :
    z = Finsupp.single a 1 + (Finsupp.single a m + z.erase a) := by
  ext r
  by_cases h : r = a
  · subst h; simp [hm]; omega
  · simp [h]

/-- In a cancellative additive commutative monoid, every additive prime is additively
irreducible. -/
theorem IsAddPrime.addIrreducible [IsCancelAdd M] {p : M} (hp : IsAddPrime p) :
    AddIrreducible p := by
  refine ⟨hp.1, fun a b hab ↦ ?_⟩
  rcases hp.2 a b ⟨0, by rw [← hab, add_zero]⟩ with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · have h0 : q + b = 0 := add_left_cancel (a := p) <|
      (add_assoc p q b).symm.trans (hab.symm.trans (add_zero p).symm)
    exact Or.inr (_root_.IsAddUnit.add_iff.mp (h0 ▸ isAddUnit_zero)).2
  · have h0 : a + q = 0 := add_left_cancel (a := p) <|
      (add_left_comm p a q).trans (hab.symm.trans (add_zero p).symm)
    exact Or.inl (_root_.IsAddUnit.add_iff.mp (h0 ▸ isAddUnit_zero)).1

private lemma IsAddPrime.one_le_of_addFactorizationMap_eq_add {p : M} (hp : IsAddPrime p)
    {z : AddFactorization M} {w : ReducedAddMonoid M}
    (hz : addFactorizationMap M z = toReduced p + w) :
    ∀ hpirr : AddIrreducible (toReduced p), 1 ≤ z ⟨toReduced p, hpirr⟩ := by
  intro hpirr
  have hpr : IsAddPrime (toReduced p) := isAddPrime_toReduced_iff.mpr hp
  suffices h : ∀ ℓ : ℕ, ∀ z : AddFactorization M, addFactorizationLength M z = ℓ →
      ∀ w : ReducedAddMonoid M, addFactorizationMap M z = toReduced p + w →
        1 ≤ z ⟨toReduced p, hpirr⟩ from h (addFactorizationLength M z) z rfl w hz
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro z hlen w hzw
    by_cases hz0 : z = 0
    · rw [hz0, map_zero] at hzw
      exact absurd (_root_.IsAddUnit.add_iff.mp (hzw ▸ isAddUnit_zero)).1 hpr.not_isAddUnit
    · obtain ⟨b, hb⟩ := Finsupp.support_nonempty_iff.mpr hz0
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hb)
      let z' : AddFactorization M := Finsupp.single b m + z.erase b
      have hz_eq : z = Finsupp.single b 1 + z' := finsupp_split_single_one z b hm
      have hlen' : addFactorizationLength M z' < ℓ := by
        rw [← hlen, hz_eq, map_add (addFactorizationLength M) (Finsupp.single b 1) z',
          addFactorizationLength_single]; omega
      have hsplit : b.1 + addFactorizationMap M z' = toReduced p + w := by
        rw [← hzw, hz_eq, map_add (addFactorizationMap M) (Finsupp.single b 1) z',
          addFactorizationMap_single, one_smul]
      rcases hpr.2 b.1 (addFactorizationMap M z') ⟨w, hsplit⟩ with ⟨q, hbq⟩ | ⟨q, hzq⟩
      · rcases b.2.isAddUnit_or_isAddUnit hbq with hpu | hqu
        · exact absurd hpu hpr.not_isAddUnit
        · rw [isAddUnit_iff_eq_zero.mp hqu, add_zero] at hbq
          have hbe : b = ⟨toReduced p, hpirr⟩ := Subtype.ext hbq
          rw [← hbe, hm]; omega
      · exact le_trans (ih (addFactorizationLength M z') hlen' z' rfl q hzq)
          (by rw [hz_eq, Finsupp.add_apply]; exact Nat.le_add_left _ _)

private lemma IsAddPrime.count_eq_of_addFactorizationMap_eq [IsCancelAdd M] {p : M}
    (hp : IsAddPrime p) {z₁ z₂ : AddFactorization M}
    (heq : addFactorizationMap M z₁ = addFactorizationMap M z₂) :
    z₁ ⟨toReduced p, addIrreducible_toReduced_iff.mpr hp.addIrreducible⟩ =
      z₂ ⟨toReduced p, addIrreducible_toReduced_iff.mpr hp.addIrreducible⟩ := by
  let rp : {r : ReducedAddMonoid M // AddIrreducible r} :=
    ⟨toReduced p, addIrreducible_toReduced_iff.mpr hp.addIrreducible⟩
  have hsplit_map : ∀ (z : AddFactorization M) {m : ℕ}, z rp = m.succ →
      addFactorizationMap M z = toReduced p +
        addFactorizationMap M (Finsupp.single rp m + z.erase rp) := fun z {m} hm ↦ by
    conv_lhs => rw [finsupp_split_single_one z rp hm]
    rw [map_add (addFactorizationMap M) (Finsupp.single rp 1), addFactorizationMap_single, one_smul]
  suffices h : ∀ ℓ : ℕ, ∀ z₁ z₂ : AddFactorization M, addFactorizationLength M z₁ = ℓ →
      addFactorizationMap M z₁ = addFactorizationMap M z₂ → z₁ rp = z₂ rp from
    h (addFactorizationLength M z₁) z₁ z₂ rfl heq
  intro ℓ
  induction ℓ using Nat.strong_induction_on with
  | ind ℓ ih =>
    intro z₁ z₂ hlen hmap
    by_cases hz₁ : z₁ rp = 0
    · by_contra hne
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (fun h ↦ hne (hz₁.trans h.symm))
      have hle : 1 ≤ z₁ rp := hp.one_le_of_addFactorizationMap_eq_add
        (hmap.trans (hsplit_map z₂ hm)) rp.2
      omega
    · obtain ⟨m₁, hm₁⟩ := Nat.exists_eq_succ_of_ne_zero hz₁
      let z₁' : AddFactorization M := Finsupp.single rp m₁ + z₁.erase rp
      have hz₂_pos : 1 ≤ z₂ rp := hp.one_le_of_addFactorizationMap_eq_add
        (hmap.symm.trans (hsplit_map z₁ hm₁)) rp.2
      obtain ⟨m₂, hm₂⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hz₂_pos)
      let z₂' : AddFactorization M := Finsupp.single rp m₂ + z₂.erase rp
      have hmap' : addFactorizationMap M z₁' = addFactorizationMap M z₂' :=
        add_left_cancel (a := toReduced p)
          ((hsplit_map z₁ hm₁).symm.trans (hmap.trans (hsplit_map z₂ hm₂)))
      have hlen' : addFactorizationLength M z₁' < ℓ := by
        rw [← hlen, finsupp_split_single_one z₁ rp hm₁,
          map_add (addFactorizationLength M) (Finsupp.single rp 1) z₁',
          addFactorizationLength_single]; omega
      have ih' := ih (addFactorizationLength M z₁') hlen' z₁' z₂' rfl hmap'
      have hstep₁ : z₁' rp = m₁ := by simp [z₁']
      have hstep₂ : z₂' rp = m₂ := by simp [z₂']
      omega

/-- In a cancellative additive commutative monoid, every multiple `n • p` of an additive prime
`p` has at most one formal additive factorization. -/
theorem IsAddPrime.subsingleton_addFactorizationsOf [IsCancelAdd M] {p : M}
    (hp : IsAddPrime p) (n : ℕ) : (addFactorizationsOf (n • p)).Subsingleton := by
  let rp : {r : ReducedAddMonoid M // AddIrreducible r} :=
    ⟨toReduced p, addIrreducible_toReduced_iff.mpr hp.addIrreducible⟩
  let z₀ : AddFactorization M := Finsupp.single rp n
  have hz₀_mem : z₀ ∈ addFactorizationsOf (n • p) :=
    single_nsmul_mem_addFactorizationsOf hp.addIrreducible n
  suffices h : ∀ z ∈ addFactorizationsOf (n • p), z = z₀ from
    fun z₁ hz₁ z₂ hz₂ ↦ (h z₁ hz₁).trans (h z₂ hz₂).symm
  intro z hz
  have hmap : addFactorizationMap M z = addFactorizationMap M z₀ :=
    (mem_addFactorizationsOf_iff.mp hz).trans (mem_addFactorizationsOf_iff.mp hz₀_mem).symm
  have hcount : z rp = n := by simpa [z₀, rp] using hp.count_eq_of_addFactorizationMap_eq hmap
  have hz_split : z = z₀ + z.erase rp := by
    change z = Finsupp.single rp n + z.erase rp
    rw [← hcount]; exact (Finsupp.single_add_erase rp z).symm
  have herase : z.erase rp ∈ addFactorizationsOf (0 : M) := by
    rw [mem_addFactorizationsOf_iff, map_zero]
    exact add_left_cancel (a := addFactorizationMap M z₀) <| by
      rw [← map_add, ← hz_split, add_zero]; exact hmap
  rw [addFactorizationsOf_zero, Set.mem_singleton_iff] at herase
  rw [hz_split, herase, add_zero]

/-- In a cancellative additive commutative monoid, every additive prime is a strong additive
atom. -/
theorem IsAddPrime.isAddStrongAtom [IsCancelAdd M] {p : M} (hp : IsAddPrime p) :
    IsAddStrongAtom p :=
  ⟨hp.addIrreducible, hp.subsingleton_addFactorizationsOf⟩

/-- In a cancellative additive commutative monoid, `addPrimeSet M ⊆ addStrongAtomSet M`. -/
theorem addPrimeSet_subset_addStrongAtomSet [IsCancelAdd M] :
    addPrimeSet M ⊆ addStrongAtomSet M :=
  fun _ hp ↦ hp.isAddStrongAtom

/-- In a unique factorization additive monoid, every additive atom is a strong additive atom. -/
theorem addStrongAtomSet_eq_addAtomSet_of_isUniqueFactorizationAddMonoid
    [IsUniqueFactorizationAddMonoid M] :
    addStrongAtomSet M = addAtomSet M :=
  le_antisymm addStrongAtomSet_subset_addAtomSet fun _ ha ↦
    ⟨mem_addAtomSet_iff.mp ha,
      fun _ ↦ IsUniqueFactorizationAddMonoid.subsingleton_factorizations _⟩

end InclusionsAndUFM

/-- A cancellative atomic additive commutative monoid is a unique factorization monoid if and only
if every additive atom is additively prime (`addPrimeSet M = addAtomSet M`). -/
theorem isUniqueFactorizationAddMonoid_iff_addPrimeSet_eq_addAtomSet (M : Type*)
    [AddCommMonoid M] [IsCancelAdd M] [IsAtomicAddMonoid M] :
    IsUniqueFactorizationAddMonoid M ↔ addPrimeSet M = addAtomSet M := by
  constructor
  · intro huf
    refine le_antisymm
      (addPrimeSet_subset_addStrongAtomSet.trans addStrongAtomSet_subset_addAtomSet) fun p hp ↦ ?_
    have hp_irr : AddIrreducible p := mem_addAtomSet_iff.mp hp
    refine ⟨hp_irr.not_isAddUnit, fun b c ⟨q, hbc⟩ ↦ ?_⟩
    obtain ⟨zb, hzb⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty b
    obtain ⟨zc, hzc⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty c
    obtain ⟨zq, hzq⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty q
    let rp : {r : ReducedAddMonoid M // AddIrreducible r} :=
      ⟨toReduced p, addIrreducible_toReduced_iff.mpr hp_irr⟩
    have hbc_mem : zb + zc ∈ addFactorizationsOf (b + c) :=
      add_mem_addFactorizationsOf_add hzb hzc
    have hp_mem : Finsupp.single rp 1 ∈ addFactorizationsOf p := by
      simpa only [one_smul] using single_nsmul_mem_addFactorizationsOf hp_irr 1
    have hpq_mem : Finsupp.single rp 1 + zq ∈ addFactorizationsOf (p + q) :=
      add_mem_addFactorizationsOf_add hp_mem hzq
    have hzeq : zb + zc = Finsupp.single rp 1 + zq :=
      huf.subsingleton_factorizations (b + c) hbc_mem (hbc ▸ hpq_mem)
    have hcnt : zb rp + zc rp = 1 + zq rp := by simpa using DFunLike.congr_fun hzeq rp
    have hdiv : ∀ {y : M} {zy : AddFactorization M}, zy ∈ addFactorizationsOf y →
        1 ≤ zy rp → ∃ q, y = p + q := fun {y zy} hzy hypos ↦ by
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hypos)
      let zy' : AddFactorization M := Finsupp.single rp k + zy.erase rp
      have hred : toReduced y = toReduced p + addFactorizationMap M zy' := by
        rw [← mem_addFactorizationsOf_iff.mp hzy, finsupp_split_single_one zy rp hk, map_add,
          addFactorizationMap_single, one_smul]
      exact exists_add_eq_toReduced_iff.mp ⟨addFactorizationMap M zy', hred⟩
    rcases (by omega : 1 ≤ zb rp ∨ 1 ≤ zc rp) with hzb_pos | hzc_pos
    · exact Or.inl (hdiv hzb hzb_pos)
    · exact Or.inr (hdiv hzc hzc_pos)
  · intro heq
    refine { subsingleton_factorizations := fun x z₁ hz₁ z₂ hz₂ ↦ ?_ }
    have hmap : addFactorizationMap M z₁ = addFactorizationMap M z₂ :=
      (mem_addFactorizationsOf_iff.mp hz₁).trans (mem_addFactorizationsOf_iff.mp hz₂).symm
    ext r
    obtain ⟨p, hp⟩ := toReduced_surjective r.1
    have hprime : IsAddPrime p := by
      have hmem : p ∈ addAtomSet M :=
        mem_addAtomSet_iff.mpr (addIrreducible_toReduced_iff.mp (hp ▸ r.2))
      rwa [← heq] at hmem
    rw [← show ⟨toReduced p, addIrreducible_toReduced_iff.mpr hprime.addIrreducible⟩ = r from
      Subtype.ext hp]
    exact hprime.count_eq_of_addFactorizationMap_eq hmap

end AddCommMonoid

namespace AddEquiv

variable {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]

private lemma addFactorizationsOf_map_addEquiv (e : M ≃+ N) (x : M) :
    addFactorizationsOf (e x) =
      PaperLib.AddEquiv.addFactorizationEquiv e '' addFactorizationsOf x := by
  ext w
  constructor
  · intro hw
    let z := (PaperLib.AddEquiv.addFactorizationEquiv e).symm w
    refine ⟨z, ?_, (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply w⟩
    rw [mem_addFactorizationsOf_iff] at hw ⊢
    apply (PaperLib.AddEquiv.toReducedAddEquiv e).injective
    rw [← PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e,
      (PaperLib.AddEquiv.addFactorizationEquiv e).apply_symm_apply, hw,
      PaperLib.AddEquiv.toReducedAddEquiv_toReduced e]
  · rintro ⟨z, hz, rfl⟩
    rw [mem_addFactorizationsOf_iff] at hz ⊢
    rw [PaperLib.AddEquiv.addFactorizationMap_addFactorizationEquiv e, hz,
      PaperLib.AddEquiv.toReducedAddEquiv_toReduced e]

/-- Additive equivalences preserve and reflect additive primality. -/
theorem isAddPrime_map_iff (e : M ≃+ N) {p : M} : IsAddPrime (e p) ↔ IsAddPrime p := by
  simp only [isAddPrime_iff, _root_.AddEquiv.isAddUnit_map]
  refine and_congr Iff.rfl ⟨fun h b c ⟨q, hbc⟩ ↦ ?_, fun h b' c' ⟨q', hbc'⟩ ↦ ?_⟩
  · have hmap := h (e b) (e c) ⟨e q, by rw [← map_add, hbc, map_add]⟩
    rcases hmap with ⟨q', hq'⟩ | ⟨q', hq'⟩
    · refine Or.inl ⟨e.symm q', e.injective ?_⟩
      rw [map_add, e.apply_symm_apply, hq']
    · refine Or.inr ⟨e.symm q', e.injective ?_⟩
      rw [map_add, e.apply_symm_apply, hq']
  · obtain ⟨b, rfl⟩ := e.surjective b'
    obtain ⟨c, rfl⟩ := e.surjective c'
    obtain ⟨q, rfl⟩ := e.surjective q'
    rw [← map_add, ← map_add] at hbc'
    rcases h b c ⟨q, e.injective hbc'⟩ with ⟨r, hr⟩ | ⟨r, hr⟩
    · exact Or.inl ⟨e r, by rw [← map_add, hr]⟩
    · exact Or.inr ⟨e r, by rw [← map_add, hr]⟩

/-- Additive equivalences preserve and reflect strong additive atomicity. -/
theorem isAddStrongAtom_map_iff (e : M ≃+ N) {a : M} :
    IsAddStrongAtom (e a) ↔ IsAddStrongAtom a := by
  rw [isAddStrongAtom_iff, isAddStrongAtom_iff, _root_.AddEquiv.addIrreducible_iff]
  refine and_congr Iff.rfl (forall_congr' fun n ↦ ?_)
  rw [← map_nsmul e, addFactorizationsOf_map_addEquiv]
  exact (PaperLib.AddEquiv.addFactorizationEquiv e).injective.subsingleton_image_iff

private lemma image_set_of_map_iff (SM : Set M) (SN : Set N) (e : M ≃+ N)
    (hmap : ∀ x : M, e x ∈ SN ↔ x ∈ SM) : e '' SM = SN := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; exact (hmap x).mpr hx
  · intro hy
    refine ⟨e.symm y, (hmap (e.symm y)).mp ?_, e.apply_symm_apply y⟩
    simpa only [apply_symm_apply] using hy

/-- An additive equivalence `e : M ≃+ N` maps `addAtomSet M` onto `addAtomSet N`. -/
theorem addAtomSet_image (e : M ≃+ N) : e '' addAtomSet M = addAtomSet N :=
  image_set_of_map_iff (addAtomSet M) (addAtomSet N) e fun _ ↦
    mem_addAtomSet_iff.trans ((_root_.AddEquiv.addIrreducible_iff e).trans mem_addAtomSet_iff.symm)

/-- An additive equivalence `e : M ≃+ N` maps `addStrongAtomSet M` onto `addStrongAtomSet N`. -/
theorem addStrongAtomSet_image (e : M ≃+ N) : e '' addStrongAtomSet M = addStrongAtomSet N :=
  image_set_of_map_iff (addStrongAtomSet M) (addStrongAtomSet N) e
    fun _ ↦ isAddStrongAtom_map_iff e

/-- An additive equivalence `e : M ≃+ N` maps `addPrimeSet M` onto `addPrimeSet N`. -/
theorem addPrimeSet_image (e : M ≃+ N) : e '' addPrimeSet M = addPrimeSet N :=
  image_set_of_map_iff (addPrimeSet M) (addPrimeSet N) e fun _ ↦ isAddPrime_map_iff e

/-- Additive equivalences preserve the extended cardinality `(addAtomSet _).encard`. -/
theorem addAtomSet_encard_eq (e : M ≃+ N) : (addAtomSet M).encard = (addAtomSet N).encard := by
  rw [← addAtomSet_image e, e.injective.encard_image]

/-- Additive equivalences preserve the extended cardinality `(addStrongAtomSet _).encard`. -/
theorem addStrongAtomSet_encard_eq (e : M ≃+ N) :
    (addStrongAtomSet M).encard = (addStrongAtomSet N).encard := by
  rw [← addStrongAtomSet_image e, e.injective.encard_image]

/-- Additive equivalences preserve the extended cardinality `(addPrimeSet _).encard`. -/
theorem addPrimeSet_encard_eq (e : M ≃+ N) :
    (addPrimeSet M).encard = (addPrimeSet N).encard := by
  rw [← addPrimeSet_image e, e.injective.encard_image]

end AddEquiv

section DirectSumAndPi

private lemma subsingleton_addFactorizationsOf_of_injective_hom
    {M P : Type*} [AddCommMonoid M] [Subsingleton (AddUnits M)]
    [AddCommMonoid P] [Subsingleton (AddUnits P)]
    (f : M →+ P) (hf_inj : Function.Injective f)
    (hf_irr : ∀ a : M, AddIrreducible a → AddIrreducible (f a))
    (x : M)
    (hf_supp : ∀ z ∈ addFactorizationsOf (f x), ∀ b ∈ z.support,
      ∃ a : M, AddIrreducible a ∧ b.1 = toReduced (f a)) :
    (addFactorizationsOf (f x)).Subsingleton ↔ (addFactorizationsOf x).Subsingleton := by
  let emb : {r : ReducedAddMonoid M // AddIrreducible r} →
      {b : ReducedAddMonoid P // AddIrreducible b} :=
    fun r ↦ ⟨toReduced (f ((toReducedEquiv M).symm r.1)),
      addIrreducible_toReduced_iff.mpr
        (hf_irr _ (addIrreducible_toReduced_iff.mp
          (by rw [toReduced_toReducedEquiv_symm]; exact r.2)))⟩
  have hemb_inj : Function.Injective emb := by
    intro r₁ r₂ hr
    have hval := congrArg Subtype.val hr
    dsimp only [emb] at hval
    rw [← toReducedEquiv_apply, ← toReducedEquiv_apply] at hval
    exact Subtype.ext ((toReducedEquiv M).symm.injective
      (hf_inj ((toReducedEquiv P).injective hval)))
  have hmap_domain : ∀ w : AddFactorization M,
      addFactorizationMap P (Finsupp.mapDomain emb w) =
        toReduced (f ((toReducedEquiv M).symm (addFactorizationMap M w))) := fun w ↦ by
    refine w.induction (by simp) fun r k g _ _ ih ↦ ?_
    rw [Finsupp.mapDomain_add, Finsupp.mapDomain_single, map_add, addFactorizationMap_single, ih,
      map_add (addFactorizationMap M), addFactorizationMap_single,
      map_add (toReducedEquiv M).symm, map_nsmul (toReducedEquiv M).symm,
      map_add f, map_nsmul f, map_add toReduced, map_nsmul toReduced]
  have himage : addFactorizationsOf (f x) = Finsupp.mapDomain emb '' addFactorizationsOf x := by
    ext z
    constructor
    · intro hz
      have hsupp : ↑z.support ⊆ Set.range emb := fun b hb ↦ by
        obtain ⟨a, ha, hba⟩ := hf_supp z hz b hb
        refine ⟨⟨toReduced a, addIrreducible_toReduced_iff.mpr ha⟩, Subtype.ext ?_⟩
        dsimp only [emb]
        rw [← toReducedEquiv_apply a, (toReducedEquiv M).symm_apply_apply, hba.symm]
      refine ⟨z.comapDomain emb hemb_inj.injOn, ?_,
        Finsupp.mapDomain_comapDomain emb hemb_inj z hsupp⟩
      rw [mem_addFactorizationsOf_iff] at hz ⊢
      have hmapz := hmap_domain (z.comapDomain emb hemb_inj.injOn)
      rw [Finsupp.mapDomain_comapDomain emb hemb_inj z hsupp, hz, ← toReducedEquiv_apply,
        ← toReducedEquiv_apply] at hmapz
      have hfx := hf_inj ((toReducedEquiv P).injective hmapz.symm)
      exact (toReducedEquiv M).symm.injective (by
        rw [← hfx, ← toReducedEquiv_apply, (toReducedEquiv M).symm_apply_apply])
    · rintro ⟨w, hw, rfl⟩
      rw [mem_addFactorizationsOf_iff] at hw ⊢
      rw [hmap_domain, hw, ← toReducedEquiv_apply x, (toReducedEquiv M).symm_apply_apply]
  rw [himage]
  exact (Finsupp.mapDomain_injective hemb_inj).subsingleton_image_iff

namespace Finsupp

private lemma single_support_of_mem_addFactorizationsOf {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (x : M) {z : AddFactorization (ι →₀ M)}
    (hz : z ∈ addFactorizationsOf ((Finsupp.singleAddHom i) x))
    {b : {r : ReducedAddMonoid (ι →₀ M) // AddIrreducible r}} (hb : b ∈ z.support) :
    ∃ c : M, AddIrreducible c ∧ b.1 = toReduced ((Finsupp.singleAddHom i) c) := by
  obtain ⟨j, c, hc, hbc⟩ :=
    (addIrreducible_iff_of_subsingleton_addUnits ((toReducedEquiv (ι →₀ M)).symm b.1)).mp
      (addIrreducible_toReduced_iff.mp (by rw [toReduced_toReducedEquiv_symm]; exact b.2))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hb)
  let z' : AddFactorization (ι →₀ M) := Finsupp.single b m + z.erase b
  have hsum : Finsupp.single j c +
      (toReducedEquiv (ι →₀ M)).symm (addFactorizationMap (ι →₀ M) z') = Finsupp.single i x := by
    have hmap : addFactorizationMap (ι →₀ M) z = toReduced (Finsupp.single i x) := by
      simpa [Finsupp.singleAddHom_apply] using mem_addFactorizationsOf_iff.mp hz
    rw [finsupp_split_single_one z b hm,
      map_add (addFactorizationMap (ι →₀ M)) (Finsupp.single b 1) z',
      addFactorizationMap_single, one_smul] at hmap
    have hsymm := congrArg (toReducedEquiv (ι →₀ M)).symm hmap
    rwa [map_add, hbc, ← toReducedEquiv_apply, (toReducedEquiv (ι →₀ M)).symm_apply_apply] at hsymm
  have hji : j = i := by
    by_contra hne
    have hj0 := DFunLike.congr_fun hsum j
    rw [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at hj0
    exact hc.ne_zero
      (isAddUnit_iff_eq_zero.mp (_root_.IsAddUnit.add_iff.mp (hj0 ▸ isAddUnit_zero)).1)
  subst hji
  exact ⟨c, hc, by rw [Finsupp.singleAddHom_apply, ← hbc, ← toReducedEquiv_apply,
    (toReducedEquiv (ι →₀ M)).apply_symm_apply]⟩

private lemma single_subsingleton_iff {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (x : M) :
    (addFactorizationsOf (Finsupp.single i x)).Subsingleton ↔
      (addFactorizationsOf x).Subsingleton :=
  subsingleton_addFactorizationsOf_of_injective_hom (Finsupp.singleAddHom i)
    (Finsupp.single_injective i)
    (fun c hc ↦ (addIrreducible_iff_of_subsingleton_addUnits _).mpr ⟨i, c, hc, rfl⟩)
    x (fun _ hz _ hb ↦ single_support_of_mem_addFactorizationsOf i x hz hb)

/-- In a pointed additive commutative monoid `M`, the strong additive atoms of `ι →₀ M` are
precisely the standard singletons `Finsupp.single i a` where `a` is a strong additive atom of
`M`. -/
theorem isAddStrongAtom_iff_of_subsingleton_addUnits {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (x : ι →₀ M) :
    IsAddStrongAtom x ↔ ∃ (i : ι) (a : M), IsAddStrongAtom a ∧ x = Finsupp.single i a := by
  constructor
  · intro hx
    obtain ⟨i, a, ha, rfl⟩ := (addIrreducible_iff_of_subsingleton_addUnits x).mp hx.addIrreducible
    refine ⟨i, a, ⟨ha, fun n ↦ ?_⟩, rfl⟩
    have hsub := hx.2 n
    rw [Finsupp.smul_single] at hsub
    exact (single_subsingleton_iff i (n • a)).mp hsub
  · rintro ⟨i, a, ha, rfl⟩
    refine ⟨(addIrreducible_iff_of_subsingleton_addUnits _).mpr ⟨i, a, ha.addIrreducible, rfl⟩,
      fun n ↦ ?_⟩
    rw [Finsupp.smul_single]
    exact (single_subsingleton_iff i (n • a)).mpr (ha.2 n)

private lemma finsupp_single_eq_single_aux {ι M : Type*} [AddZeroClass M] {i j : ι} {a b : M}
    (ha : a ≠ 0) (heq : Finsupp.single i a = Finsupp.single j b) : i = j ∧ a = b := by
  have hi : i = j := by
    by_contra hne
    have h := DFunLike.congr_fun heq i
    rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne] at h
    exact ha h
  subst hi
  have h := DFunLike.congr_fun heq i
  rw [Finsupp.single_eq_same, Finsupp.single_eq_same] at h
  exact ⟨rfl, h⟩

/-- For a pointed additive commutative monoid `M`, the additive atoms of `ι →₀ M` are in
canonical bijection with `ι × ↥(addAtomSet M)`. -/
noncomputable def addAtomSetEquivSigma (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    ↥(addAtomSet (ι →₀ M)) ≃ ι × ↥(addAtomSet M) :=
  let hspec : ∀ x : ↥(addAtomSet (ι →₀ M)),
      ∃ (i : ι) (a : M), AddIrreducible a ∧ x.1 = Finsupp.single i a := fun x ↦
    (addIrreducible_iff_of_subsingleton_addUnits x.1).mp (mem_addAtomSet_iff.mp x.2)
  { toFun := fun x ↦
      (Classical.choose (hspec x),
        ⟨Classical.choose (Classical.choose_spec (hspec x)),
          mem_addAtomSet_iff.mpr (Classical.choose_spec (Classical.choose_spec (hspec x))).1⟩)
    invFun := fun p ↦ ⟨Finsupp.single p.1 p.2.1,
      mem_addAtomSet_iff.mpr
        ((addIrreducible_iff_of_subsingleton_addUnits _).mpr
          ⟨p.1, p.2.1, mem_addAtomSet_iff.mp p.2.2, rfl⟩)⟩
    left_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Classical.choose_spec (hspec x))).2.symm
    right_inv := fun p ↦ by
      dsimp only
      let x : ↥(addAtomSet (ι →₀ M)) := ⟨Finsupp.single p.1 p.2.1,
        mem_addAtomSet_iff.mpr
          ((addIrreducible_iff_of_subsingleton_addUnits _).mpr
            ⟨p.1, p.2.1, mem_addAtomSet_iff.mp p.2.2, rfl⟩)⟩
      have hpair := finsupp_single_eq_single_aux (mem_addAtomSet_iff.mp p.2.2).ne_zero
        (Classical.choose_spec (Classical.choose_spec (hspec x))).2
      ext <;> [exact hpair.1.symm; exact hpair.2.symm] }

@[simp]
lemma addAtomSetEquivSigma_symm_apply (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (a : ↥(addAtomSet M)) :
    ((addAtomSetEquivSigma ι M).symm (i, a) : ι →₀ M) = Finsupp.single i a.1 :=
  rfl

@[simp]
lemma addAtomSetEquivSigma_apply_single (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (a : ↥(addAtomSet M))
    (h : Finsupp.single i a.1 ∈ addAtomSet (ι →₀ M)) :
    addAtomSetEquivSigma ι M ⟨Finsupp.single i a.1, h⟩ = (i, a) :=
  (addAtomSetEquivSigma ι M).apply_symm_apply (i, a)

/-- For a pointed additive commutative monoid `M`, the strong additive atoms of `ι →₀ M` are in
canonical bijection with `ι × ↥(addStrongAtomSet M)`. -/
noncomputable def addStrongAtomSetEquivSigma (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    ↥(addStrongAtomSet (ι →₀ M)) ≃ ι × ↥(addStrongAtomSet M) :=
  let hspec : ∀ x : ↥(addStrongAtomSet (ι →₀ M)),
      ∃ (i : ι) (a : M), IsAddStrongAtom a ∧ x.1 = Finsupp.single i a := fun x ↦
    (isAddStrongAtom_iff_of_subsingleton_addUnits x.1).mp x.2
  { toFun := fun x ↦
      (Classical.choose (hspec x),
        ⟨Classical.choose (Classical.choose_spec (hspec x)),
          (Classical.choose_spec (Classical.choose_spec (hspec x))).1⟩)
    invFun := fun p ↦ ⟨Finsupp.single p.1 p.2.1,
      (isAddStrongAtom_iff_of_subsingleton_addUnits _).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
    left_inv := fun x ↦ Subtype.ext (Classical.choose_spec (Classical.choose_spec (hspec x))).2.symm
    right_inv := fun p ↦ by
      dsimp only
      let x : ↥(addStrongAtomSet (ι →₀ M)) := ⟨Finsupp.single p.1 p.2.1,
        (isAddStrongAtom_iff_of_subsingleton_addUnits _).mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
      have hpair := finsupp_single_eq_single_aux p.2.2.addIrreducible.ne_zero
        (Classical.choose_spec (Classical.choose_spec (hspec x))).2
      ext <;> [exact hpair.1.symm; exact hpair.2.symm] }

@[simp]
lemma addStrongAtomSetEquivSigma_symm_apply (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (a : ↥(addStrongAtomSet M)) :
    ((addStrongAtomSetEquivSigma ι M).symm (i, a) : ι →₀ M) = Finsupp.single i a.1 :=
  rfl

@[simp]
lemma addStrongAtomSetEquivSigma_apply_single (ι M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (a : ↥(addStrongAtomSet M))
    (h : Finsupp.single i a.1 ∈ addStrongAtomSet (ι →₀ M)) :
    addStrongAtomSetEquivSigma ι M ⟨Finsupp.single i a.1, h⟩ = (i, a) :=
  (addStrongAtomSetEquivSigma ι M).apply_symm_apply (i, a)

/-- Cardinality of `addAtomSet (ι →₀ M)` for a finite index type `ι` and pointed `M`. -/
theorem addAtomSet_encard (ι M : Type*) [Finite ι] [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    (addAtomSet (ι →₀ M)).encard = (Nat.card ι : ℕ∞) * (addAtomSet M).encard := by
  have := Fintype.ofFinite ι
  rw [Set.encard, ENat.card_congr (addAtomSetEquivSigma ι M), ENat.card_prod,
    ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]

/-- Cardinality of `addStrongAtomSet (ι →₀ M)` for a finite index type `ι` and pointed `M`. -/
theorem addStrongAtomSet_encard (ι M : Type*) [Finite ι] [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    (addStrongAtomSet (ι →₀ M)).encard = (Nat.card ι : ℕ∞) * (addStrongAtomSet M).encard := by
  have := Fintype.ofFinite ι
  rw [Set.encard, ENat.card_congr (addStrongAtomSetEquivSigma ι M), ENat.card_prod,
    ENat.card_coe_set_eq, ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]

end Finsupp

namespace Pi

private noncomputable def singleCoordAddMonoidHom {ι M : Type*} [AddCommMonoid M] (i : ι) :
    M →+ (ι → M) where
  toFun a j := by classical exact if j = i then a else 0
  map_zero' := funext fun j ↦ by classical simp
  map_add' a b := funext fun j ↦ by
    classical
    change (if j = i then a + b else 0) =
      (if j = i then a else 0) + (if j = i then b else 0)
    split_ifs with hji
    · rfl
    · exact (add_zero 0).symm

private lemma singleCoordAddMonoidHom_injective {ι M : Type*} [AddCommMonoid M] (i : ι) :
    Function.Injective (singleCoordAddMonoidHom (M := M) i) := by
  intro a b hab
  have h := congr_fun hab i
  classical
  simpa [singleCoordAddMonoidHom] using h

/-- In a pointed additive commutative monoid `M`, the additive atoms of `ι → M` are precisely the
functions supported on a single coordinate `i` whose value `x i` is an additive atom of `M`. -/
theorem addIrreducible_iff_of_subsingleton_addUnits {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (x : ι → M) :
    AddIrreducible x ↔ ∃ i : ι, AddIrreducible (x i) ∧ ∀ j ≠ i, x j = 0 := by
  classical
  constructor
  · intro hx
    obtain ⟨i, hi⟩ : ∃ i : ι, x i ≠ 0 := by
      by_contra hnot; push Not at hnot; exact hx.ne_zero (funext hnot)
    let f : ι → M := singleCoordAddMonoidHom i (x i)
    let g : ι → M := fun j ↦ if j = i then 0 else x j
    have hdec : x = f + g := funext fun j ↦ by
      by_cases hji : j = i <;> simp [f, g, singleCoordAddMonoidHom, hji]
    rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp hx).2 f g
        hdec with hf | hg
    · exact absurd (by simpa [f, singleCoordAddMonoidHom] using congr_fun hf i : x i = 0) hi
    · have hj0 : ∀ j ≠ i, x j = 0 := fun j hji ↦ by simpa [g, hji] using congr_fun hg j
      refine ⟨i, (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits).mpr
          ⟨hi, fun a b hab ↦ ?_⟩, hj0⟩
      have hcoord : x = singleCoordAddMonoidHom i a + singleCoordAddMonoidHom i b := by
        rw [← map_add, ← hab]
        ext j; by_cases hji : j = i <;> simp [singleCoordAddMonoidHom, hji, hj0]
      rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp hx).2 _ _
          hcoord with ha | hb
      · exact Or.inl (by simpa [singleCoordAddMonoidHom] using congr_fun ha i)
      · exact Or.inr (by simpa [singleCoordAddMonoidHom] using congr_fun hb i)
  · rintro ⟨i, hi, hj0⟩
    rw [PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits]
    refine ⟨fun h0 ↦ hi.ne_zero (congr_fun h0 i), fun u v huv ↦ ?_⟩
    have hj : ∀ j ≠ i, u j = 0 ∧ v j = 0 := fun j hne ↦ by
      have hunit := _root_.IsAddUnit.add_iff.mp
        (((congr_fun huv j).symm.trans (hj0 j hne)).symm ▸ isAddUnit_zero)
      exact ⟨isAddUnit_iff_eq_zero.mp hunit.1, isAddUnit_iff_eq_zero.mp hunit.2⟩
    rcases (PaperLib.AddCommMonoid.addIrreducible_iff_of_subsingleton_addUnits.mp hi).2
        (u i) (v i) (congr_fun huv i) with hu | hv
    · exact Or.inl (funext fun j ↦ by by_cases hji : j = i <;> [exact hji ▸ hu; exact (hj j hji).1])
    · exact Or.inr (funext fun j ↦ by by_cases hji : j = i <;> [exact hji ▸ hv; exact (hj j hji).2])

private lemma singleCoord_support_of_mem_addFactorizationsOf {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (x : M) {z : AddFactorization (ι → M)}
    (hz : z ∈ addFactorizationsOf (singleCoordAddMonoidHom i x))
    {b : {r : ReducedAddMonoid (ι → M) // AddIrreducible r}} (hb : b ∈ z.support) :
    ∃ c : M, AddIrreducible c ∧ b.1 = toReduced (singleCoordAddMonoidHom i c) := by
  classical
  obtain ⟨j, hbj, hbz⟩ :=
    (addIrreducible_iff_of_subsingleton_addUnits ((toReducedEquiv (ι → M)).symm b.1)).mp
      (addIrreducible_toReduced_iff.mp (by rw [toReduced_toReducedEquiv_symm]; exact b.2))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.mp hb)
  let z' : AddFactorization (ι → M) := Finsupp.single b m + z.erase b
  have hz_eq : z = Finsupp.single b 1 + z' := finsupp_split_single_one z b hm
  let b' : ι → M := (toReducedEquiv (ι → M)).symm b.1
  have hsum : b' + (toReducedEquiv (ι → M)).symm (addFactorizationMap (ι → M) z') =
      singleCoordAddMonoidHom i x := by
    have hmap : addFactorizationMap (ι → M) z = toReduced (singleCoordAddMonoidHom i x) :=
      mem_addFactorizationsOf_iff.mp hz
    rw [hz_eq, map_add (addFactorizationMap (ι → M)) (Finsupp.single b 1) z',
      addFactorizationMap_single, one_smul] at hmap
    have hsymm := congrArg (toReducedEquiv (ι → M)).symm hmap
    rwa [map_add, ← toReducedEquiv_apply, (toReducedEquiv (ι → M)).symm_apply_apply] at hsymm
  have hji : j = i := by
    by_contra hne
    have hj0 := congr_fun hsum j
    simp only [Pi.add_apply, singleCoordAddMonoidHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hj0
    have hj0' : b' j + (toReducedEquiv (ι → M)).symm (addFactorizationMap (ι → M) z') j = 0 := by
      simpa [hne] using hj0
    exact hbj.ne_zero
      (isAddUnit_iff_eq_zero.mp (_root_.IsAddUnit.add_iff.mp (hj0' ▸ isAddUnit_zero)).1)
  subst hji
  refine ⟨b' j, hbj, ?_⟩
  have hb'_eq : b' = singleCoordAddMonoidHom j (b' j) := funext fun k ↦ by
    by_cases hkj : k = j
    · subst hkj; simp [singleCoordAddMonoidHom]
    · change b' k = if k = j then b' j else 0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkj]; exact hbz k hkj
  rw [← hb'_eq]
  exact ((toReducedEquiv (ι → M)).apply_symm_apply b.1).symm.trans (toReducedEquiv_apply b')

private lemma singleCoord_subsingleton_iff {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (i : ι) (x : M) :
    (addFactorizationsOf (singleCoordAddMonoidHom i x)).Subsingleton ↔
      (addFactorizationsOf x).Subsingleton := by
  classical
  exact subsingleton_addFactorizationsOf_of_injective_hom (singleCoordAddMonoidHom i)
    (singleCoordAddMonoidHom_injective i)
    (fun c hc ↦ (addIrreducible_iff_of_subsingleton_addUnits _).mpr ⟨i, by
      simpa [singleCoordAddMonoidHom] using hc,
      fun j hji ↦ by simp [singleCoordAddMonoidHom, hji]⟩)
    x (fun _ hz _ hb ↦ singleCoord_support_of_mem_addFactorizationsOf i x hz hb)

/-- In a pointed additive commutative monoid `M`, the strong additive atoms of `ι → M` are
precisely the functions supported on a single coordinate `i` whose value `x i` is a strong
additive atom of `M`. -/
theorem isAddStrongAtom_iff_of_subsingleton_addUnits {ι M : Type*} [AddCommMonoid M]
    [Subsingleton (AddUnits M)] (x : ι → M) :
    IsAddStrongAtom x ↔ ∃ i : ι, IsAddStrongAtom (x i) ∧ ∀ j ≠ i, x j = 0 := by
  classical
  constructor
  · intro hx
    obtain ⟨i, hxi, hj0⟩ := (addIrreducible_iff_of_subsingleton_addUnits x).mp hx.addIrreducible
    have hxeq : x = singleCoordAddMonoidHom i (x i) := funext fun j ↦ by
      by_cases hji : j = i <;> simp [singleCoordAddMonoidHom, hji, hj0]
    refine ⟨i, ⟨hxi, fun n ↦ ?_⟩, hj0⟩
    have hsub := hx.2 n
    rw [hxeq, ← map_nsmul] at hsub
    exact (singleCoord_subsingleton_iff i (n • x i)).mp hsub
  · rintro ⟨i, hxi, hj0⟩
    have hxeq : x = singleCoordAddMonoidHom i (x i) := funext fun j ↦ by
      by_cases hji : j = i <;> simp [singleCoordAddMonoidHom, hji, hj0]
    refine ⟨(addIrreducible_iff_of_subsingleton_addUnits x).mpr ⟨i, hxi.addIrreducible, hj0⟩,
      fun n ↦ ?_⟩
    rw [hxeq, ← map_nsmul]
    exact (singleCoord_subsingleton_iff i (n • x i)).mpr (hxi.2 n)

/-- Cardinality of `addAtomSet (ι → M)` for a finite index type `ι` and pointed `M`. -/
theorem addAtomSet_encard (ι M : Type*) [Finite ι] [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    (addAtomSet (ι → M)).encard = (Nat.card ι : ℕ∞) * (addAtomSet M).encard := by
  rw [← _root_.AddEquiv.addAtomSet_encard_eq (Finsupp.addEquivFunOnFinite (ι := ι) (M := M)),
    Finsupp.addAtomSet_encard]

/-- Cardinality of `addStrongAtomSet (ι → M)` for a finite index type `ι` and pointed `M`. -/
theorem addStrongAtomSet_encard (ι M : Type*) [Finite ι] [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    (addStrongAtomSet (ι → M)).encard = (Nat.card ι : ℕ∞) * (addStrongAtomSet M).encard := by
  rw [← _root_.AddEquiv.addStrongAtomSet_encard_eq
      (Finsupp.addEquivFunOnFinite (ι := ι) (M := M)),
    Finsupp.addStrongAtomSet_encard]

/-- If every element of `M` is an additive unit, then `addAtomSet (ι → M) = ∅`. -/
theorem addAtomSet_eq_empty_of_forall_isAddUnit {ι M : Type*} [AddCommMonoid M]
    (h : ∀ x : M, IsAddUnit x) : addAtomSet (ι → M) = ∅ :=
  PaperLib.AddCommMonoid.addAtomSet_eq_empty_of_forall_isAddUnit fun f ↦
    Pi.isAddUnit_iff.mpr fun i ↦ h (f i)

/-- If every element of `M` is an additive unit, then `addStrongAtomSet (ι → M) = ∅`. -/
theorem addStrongAtomSet_eq_empty_of_forall_isAddUnit {ι M : Type*} [AddCommMonoid M]
    (h : ∀ x : M, IsAddUnit x) : addStrongAtomSet (ι → M) = ∅ :=
  _root_.AddCommMonoid.addStrongAtomSet_eq_empty_of_forall_isAddUnit
    fun f ↦ Pi.isAddUnit_iff.mpr fun i ↦ h (f i)

/-- If every element of `M` is an additive unit, then `(addAtomSet (ι → M)).encard = 0`. -/
theorem addAtomSet_encard_of_forall_isAddUnit {ι M : Type*} [AddCommMonoid M]
    (h : ∀ x : M, IsAddUnit x) : (addAtomSet (ι → M)).encard = 0 :=
  (addAtomSet_eq_empty_of_forall_isAddUnit h).symm ▸ Set.encard_empty

/-- If every element of `M` is an additive unit, then `(addStrongAtomSet (ι → M)).encard = 0`. -/
theorem addStrongAtomSet_encard_of_forall_isAddUnit {ι M : Type*} [AddCommMonoid M]
    (h : ∀ x : M, IsAddUnit x) : (addStrongAtomSet (ι → M)).encard = 0 :=
  (addStrongAtomSet_eq_empty_of_forall_isAddUnit h).symm ▸ Set.encard_empty

end Pi

end DirectSumAndPi

section CanonicalWitnesses

namespace Nat

/-- The unique additive atom of `ℕ` is `1`. -/
theorem addAtomSet_eq : addAtomSet ℕ = {1} := by
  ext n
  simp only [mem_addAtomSet_iff, Set.mem_singleton_iff]
  refine ⟨fun hn ↦ ?_, ?_⟩
  · have hne : n ≠ 0 := hn.ne_zero
    by_contra h1
    rcases hn.isAddUnit_or_isAddUnit (show n = 1 + (n - 1) by omega) with h | h <;>
      · rw [isAddUnit_iff_eq_zero] at h; omega
  · rintro rfl
    rw [addIrreducible_iff_of_subsingleton_addUnits]
    exact ⟨one_ne_zero, fun a b hab ↦ by omega⟩

/-- The unique strong additive atom of `ℕ` is `1`. -/
theorem addStrongAtomSet_eq : addStrongAtomSet ℕ = {1} := by
  rw [_root_.AddCommMonoid.addStrongAtomSet_eq_addAtomSet_of_isUniqueFactorizationAddMonoid,
    addAtomSet_eq]

/-- The unique additive prime of `ℕ` is `1`. -/
theorem addPrimeSet_eq : addPrimeSet ℕ = {1} := by
  rw [(_root_.AddCommMonoid.isUniqueFactorizationAddMonoid_iff_addPrimeSet_eq_addAtomSet ℕ).mp
      inferInstance,
    addAtomSet_eq]

/-- `ℕ` has `1` additive atom. -/
theorem addAtomSet_encard : (addAtomSet ℕ).encard = 1 :=
  addAtomSet_eq.symm ▸ Set.encard_singleton 1

/-- `ℕ` has `1` strong additive atom. -/
theorem addStrongAtomSet_encard : (addStrongAtomSet ℕ).encard = 1 :=
  addStrongAtomSet_eq.symm ▸ Set.encard_singleton 1

/-- `ℕ` has `1` additive prime. -/
theorem addPrimeSet_encard : (addPrimeSet ℕ).encard = 1 :=
  addPrimeSet_eq.symm ▸ Set.encard_singleton 1

end Nat

namespace Int

/-- The additive group `ℤ` has no additive atoms. -/
theorem addAtomSet_eq_empty : addAtomSet ℤ = ∅ :=
  addAtomSet_eq_empty_of_forall_isAddUnit AddGroup.isAddUnit

/-- The additive group `ℤ` has no strong additive atoms. -/
theorem addStrongAtomSet_eq_empty : addStrongAtomSet ℤ = ∅ :=
  _root_.AddCommMonoid.addStrongAtomSet_eq_empty_of_forall_isAddUnit AddGroup.isAddUnit

/-- The additive group `ℤ` has no additive primes. -/
theorem addPrimeSet_eq_empty : addPrimeSet ℤ = ∅ :=
  _root_.AddCommMonoid.addPrimeSet_eq_empty_of_forall_isAddUnit AddGroup.isAddUnit

/-- `ℤ` has `0` additive atoms. -/
theorem addAtomSet_encard : (addAtomSet ℤ).encard = 0 :=
  addAtomSet_eq_empty.symm ▸ Set.encard_empty

/-- `ℤ` has `0` strong additive atoms. -/
theorem addStrongAtomSet_encard : (addStrongAtomSet ℤ).encard = 0 :=
  addStrongAtomSet_eq_empty.symm ▸ Set.encard_empty

/-- `ℤ` has `0` additive primes. -/
theorem addPrimeSet_encard : (addPrimeSet ℤ).encard = 0 :=
  addPrimeSet_eq_empty.symm ▸ Set.encard_empty

end Int

namespace NNRat

/-- The additive monoid `ℚ≥0` has no additive atoms. -/
theorem addAtomSet_eq_empty : addAtomSet ℚ≥0 = ∅ := (eq_empty_addAtomSet_iff ℚ≥0).mpr inferInstance

/-- The additive monoid `ℚ≥0` has no strong additive atoms. -/
theorem addStrongAtomSet_eq_empty : addStrongAtomSet ℚ≥0 = ∅ :=
  Set.eq_empty_of_subset_empty
    (_root_.AddCommMonoid.addStrongAtomSet_subset_addAtomSet.trans addAtomSet_eq_empty.le)

/-- The additive monoid `ℚ≥0` has no additive primes. -/
theorem addPrimeSet_eq_empty : addPrimeSet ℚ≥0 = ∅ :=
  Set.eq_empty_of_subset_empty
    (_root_.AddCommMonoid.addPrimeSet_subset_addStrongAtomSet.trans addStrongAtomSet_eq_empty.le)

/-- `ℚ≥0` has `0` additive atoms. -/
theorem addAtomSet_encard : (addAtomSet ℚ≥0).encard = 0 :=
  addAtomSet_eq_empty.symm ▸ Set.encard_empty

/-- `ℚ≥0` has `0` strong additive atoms. -/
theorem addStrongAtomSet_encard : (addStrongAtomSet ℚ≥0).encard = 0 :=
  addStrongAtomSet_eq_empty.symm ▸ Set.encard_empty

/-- `ℚ≥0` has `0` additive primes. -/
theorem addPrimeSet_encard : (addPrimeSet ℚ≥0).encard = 0 :=
  addPrimeSet_eq_empty.symm ▸ Set.encard_empty

end NNRat

namespace Pi

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℕ` has `d` additive atoms. -/
theorem finNat_addAtomSet_encard (d : ℕ) : (addAtomSet (Fin d → ℕ)).encard = (d : ℕ∞) := by
  rw [Pi.addAtomSet_encard, Nat.addAtomSet_encard, Nat.card_fin, mul_one]

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℕ` has `d` strong additive atoms. -/
theorem finNat_addStrongAtomSet_encard (d : ℕ) :
    (addStrongAtomSet (Fin d → ℕ)).encard = (d : ℕ∞) := by
  rw [Pi.addStrongAtomSet_encard, Nat.addStrongAtomSet_encard, Nat.card_fin, mul_one]

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℤ` has no additive atoms. -/
theorem finInt_addAtomSet_eq_empty (d : ℕ) : addAtomSet (Fin d → ℤ) = ∅ :=
  Pi.addAtomSet_eq_empty_of_forall_isAddUnit AddGroup.isAddUnit

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℤ` has no strong additive atoms. -/
theorem finInt_addStrongAtomSet_eq_empty (d : ℕ) : addStrongAtomSet (Fin d → ℤ) = ∅ :=
  Pi.addStrongAtomSet_eq_empty_of_forall_isAddUnit AddGroup.isAddUnit

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℤ` has no additive primes. -/
theorem finInt_addPrimeSet_eq_empty (d : ℕ) : addPrimeSet (Fin d → ℤ) = ∅ :=
  _root_.AddCommMonoid.addPrimeSet_eq_empty_of_forall_isAddUnit fun _ ↦
    Pi.isAddUnit_iff.mpr fun _ ↦ AddGroup.isAddUnit _

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℤ` has `0` additive atoms. -/
theorem finInt_addAtomSet_encard (d : ℕ) : (addAtomSet (Fin d → ℤ)).encard = 0 :=
  Pi.addAtomSet_encard_of_forall_isAddUnit AddGroup.isAddUnit

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℤ` has `0` strong additive atoms. -/
theorem finInt_addStrongAtomSet_encard (d : ℕ) : (addStrongAtomSet (Fin d → ℤ)).encard = 0 :=
  Pi.addStrongAtomSet_encard_of_forall_isAddUnit AddGroup.isAddUnit

/-- For every `d : ℕ` (including `d = 0`), `Fin d → ℤ` has `0` additive primes. -/
theorem finInt_addPrimeSet_encard (d : ℕ) : (addPrimeSet (Fin d → ℤ)).encard = 0 :=
  (finInt_addPrimeSet_eq_empty d).symm ▸ Set.encard_empty

end Pi

namespace AddCommMonoid

private lemma hfNotUfSubmonoid_mem_ineq {p : ℕ × ℕ} (hp : p ∈ hfNotUfSubmonoid) :
    p.2 ≤ 2 * p.1 := by
  induction hp using AddSubmonoid.closure_induction with
  | mem q hq => rcases hq with rfl | rfl | rfl <;> decide
  | zero => decide
  | add u v _ _ ihu ihv => change u.2 + v.2 ≤ 2 * (u.1 + v.1); omega

private lemma hfNotUfSubmonoid_fst_eq_zero_iff (x : hfNotUfSubmonoid) : x.1.1 = 0 ↔ x = 0 :=
  ⟨fun h0 ↦ Subtype.ext (Prod.ext h0 (by
      have := hfNotUfSubmonoid_mem_ineq x.2; change x.1.2 = 0; omega)), by rintro rfl; rfl⟩

private lemma hfNotUfSubmonoid_atom_iff (x : hfNotUfSubmonoid) :
    AddIrreducible x ↔ x.1 ∈ ({(1, 0), (1, 1), (1, 2)} : Set (ℕ × ℕ)) := by
  constructor
  · intro hx
    have hmem : ∀ (p : ℕ × ℕ) (hp : p ∈ hfNotUfSubmonoid),
        AddIrreducible (⟨p, hp⟩ : hfNotUfSubmonoid) →
          p ∈ ({(1, 0), (1, 1), (1, 2)} : Set (ℕ × ℕ)) := fun p hp ↦ by
      induction hp using AddSubmonoid.closure_induction with
      | mem _ hs => exact fun _ ↦ hs
      | zero => exact fun h0 ↦ absurd h0 not_addIrreducible_zero
      | add u v hu hv ihu ihv =>
        intro huv
        rcases (addIrreducible_iff_of_subsingleton_addUnits.mp huv).2 ⟨u, hu⟩ ⟨v, hv⟩ rfl with
          hu0 | hv0
        · obtain rfl : u = 0 := congrArg Subtype.val hu0; simpa using ihv (by simpa using huv)
        · obtain rfl : v = 0 := congrArg Subtype.val hv0; simpa using ihu (by simpa using huv)
    exact hmem x.1 x.2 hx
  · intro hx
    have hfst : x.1.1 = 1 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with h | h | h <;> simp [h]
    rw [addIrreducible_iff_of_subsingleton_addUnits]
    refine ⟨fun h0 ↦ by have : x.1.1 = 0 := congrArg (fun z : hfNotUfSubmonoid ↦ z.1.1) h0; omega,
      fun a b hab ↦ ?_⟩
    have hsum : 1 = a.1.1 + b.1.1 := hfst ▸ congrArg (fun z : hfNotUfSubmonoid ↦ z.1.1) hab
    rcases (by omega : a.1.1 = 0 ∨ b.1.1 = 0) with ha | hb
    · exact Or.inl ((hfNotUfSubmonoid_fst_eq_zero_iff a).mp ha)
    · exact Or.inr ((hfNotUfSubmonoid_fst_eq_zero_iff b).mp hb)

private lemma hfNotUf_atom_cases {b : hfNotUfSubmonoid} (hb : AddIrreducible b) :
    b.1 = (1, 0) ∨ b.1 = (1, 1) ∨ b.1 = (1, 2) := by
  simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using (hfNotUfSubmonoid_atom_iff b).mp hb

/-- The additive atoms of `hfNotUfSubmonoid` are precisely `(1, 0)`, `(1, 1)`, and `(1, 2)`. -/
theorem addAtomSet_hfNotUfSubmonoid :
    addAtomSet hfNotUfSubmonoid =
      {⟨(1, 0), AddSubmonoid.subset_closure (by simp)⟩,
       ⟨(1, 1), AddSubmonoid.subset_closure (by simp)⟩,
       ⟨(1, 2), AddSubmonoid.subset_closure (by simp)⟩} := by
  ext x; simp only [mem_addAtomSet_iff, hfNotUfSubmonoid_atom_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Subtype.ext_iff]

private noncomputable def hfNotUfFstHom : hfNotUfSubmonoid →+ ℕ :=
  { toFun := fun x ↦ x.1.1, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private noncomputable def hfNotUfSndHom : hfNotUfSubmonoid →+ ℕ :=
  { toFun := fun x ↦ x.1.2, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }

private noncomputable def hfNotUfGapHom : hfNotUfSubmonoid →+ ℕ :=
  { toFun := fun x ↦ 2 * x.1.1 - x.1.2, map_zero' := rfl
    map_add' := fun x y ↦ by
      have hx := hfNotUfSubmonoid_mem_ineq x.2; have hy := hfNotUfSubmonoid_mem_ineq y.2
      change 2 * (x.1.1 + y.1.1) - (x.1.2 + y.1.2) = (2 * x.1.1 - x.1.2) + (2 * y.1.1 - y.1.2)
      omega }

private lemma hfNotUf_hom_finsuppSum (φ : hfNotUfSubmonoid →+ ℕ)
    (f : {b : hfNotUfSubmonoid // AddIrreducible b} →₀ ℕ) :
    φ (f.sum fun b k ↦ k • (b : hfNotUfSubmonoid)) = f.sum fun b k ↦ k * φ b.1 := by
  rw [map_finsuppSum]; exact Finsupp.sum_congr fun _ _ ↦ by rw [map_nsmul, smul_eq_mul]

private lemma finsupp_eq_single_of_sum_eq_zero {α : Type*} (a₀ : α) (w : α → ℕ)
    (hw : ∀ a ≠ a₀, 0 < w a) (f : α →₀ ℕ) (hsum : (f.sum fun a k ↦ k * w a) = 0) :
    f = Finsupp.single a₀ (f.sum fun _ k ↦ k) := by
  have hsupp : ∀ a ≠ a₀, f a = 0 := fun a ha ↦ by
    by_cases hmem : a ∈ f.support
    · have hle : f a * w a ≤ ∑ b ∈ f.support, f b * w b :=
        Finset.single_le_sum (f := fun b ↦ f b * w b) (fun _ _ ↦ Nat.zero_le _) hmem
      change f a * w a ≤ f.sum fun b k ↦ k * w b at hle
      rw [hsum] at hle
      rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_le_zero hle) with h | h
      · exact h
      · exact absurd h (hw a ha).ne'
    · exact Finsupp.notMem_support_iff.mp hmem
  have heq : f = Finsupp.single a₀ (f a₀) := by ext a; by_cases ha : a = a₀ <;> simp [ha, hsupp]
  conv_lhs => rw [heq]
  conv_rhs => rw [heq, Finsupp.sum_single_index rfl]

private lemma hfNotUf_strong_of_hom {a₀ : hfNotUfSubmonoid} (ha₀ : AddIrreducible a₀)
    (φ : hfNotUfSubmonoid →+ ℕ) (hφa₀ : φ a₀ = 0)
    (hpos : ∀ b : hfNotUfSubmonoid, AddIrreducible b → b ≠ a₀ → 0 < φ b) :
    IsAddStrongAtom a₀ := by
  refine ⟨ha₀, fun n z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  let Φ : ({b : hfNotUfSubmonoid // AddIrreducible b} →₀ ℕ) ≃+
      AddFactorization hfNotUfSubmonoid := Finsupp.domCongr pointedAtomEquivReduced
  have huniq : ∀ z ∈ addFactorizationsOf (n • a₀),
      z = Φ (Finsupp.single ⟨a₀, ha₀⟩ n) := fun z hz ↦ by
    let f := Φ.symm z
    have hsum : (f.sum fun b k ↦ k • (b : hfNotUfSubmonoid)) = n • a₀ := by
      apply (toReducedEquiv hfNotUfSubmonoid).injective
      rw [← addFactorizationMap_domCongr_pointedAtomEquivReduced, Φ.apply_symm_apply,
        mem_addFactorizationsOf_iff.mp hz, toReducedEquiv_apply]
    have hzero : (f.sum fun b k ↦ k * φ b.1) = 0 := by
      rw [← hfNotUf_hom_finsuppSum φ f, hsum, map_nsmul, hφa₀, smul_zero]
    have hf := finsupp_eq_single_of_sum_eq_zero ⟨a₀, ha₀⟩ (fun b ↦ φ b.1)
      (fun b hb ↦ hpos b.1 b.2 fun h ↦ hb (Subtype.ext h)) f hzero
    have hval : ∀ b : hfNotUfSubmonoid, AddIrreducible b → hfNotUfFstHom b = 1 := fun b hb ↦ by
      rcases hfNotUf_atom_cases hb with h | h | h <;> simp [hfNotUfFstHom, h]
    have h1 := hfNotUf_hom_finsuppSum hfNotUfFstHom f
    rw [hsum, map_nsmul, smul_eq_mul, hval a₀ ha₀, mul_one,
      Finsupp.sum_congr (g2 := fun _ k ↦ k) fun b _ ↦ by rw [hval b.1 b.2, mul_one]] at h1
    rw [← h1] at hf
    change z = Φ _; rw [← Φ.apply_symm_apply z]; exact congrArg Φ hf
  exact (huniq z₁ hz₁).trans (huniq z₂ hz₂).symm

/-- The strong additive atoms of `hfNotUfSubmonoid` are precisely `(1, 0)` and `(1, 2)`,
strictly excluding the atom `(1, 1)`. -/
theorem addStrongAtomSet_hfNotUfSubmonoid :
    addStrongAtomSet hfNotUfSubmonoid =
      {⟨(1, 0), AddSubmonoid.subset_closure (by simp)⟩,
       ⟨(1, 2), AddSubmonoid.subset_closure (by simp)⟩} := by
  let a₁₀ : hfNotUfSubmonoid := ⟨(1, 0), AddSubmonoid.subset_closure (by simp)⟩
  let a₁₁ : hfNotUfSubmonoid := ⟨(1, 1), AddSubmonoid.subset_closure (by simp)⟩
  let a₁₂ : hfNotUfSubmonoid := ⟨(1, 2), AddSubmonoid.subset_closure (by simp)⟩
  have ha₁₀ : AddIrreducible a₁₀ := (hfNotUfSubmonoid_atom_iff a₁₀).mpr (by simp [a₁₀])
  have ha₁₁ : AddIrreducible a₁₁ := (hfNotUfSubmonoid_atom_iff a₁₁).mpr (by simp [a₁₁])
  have ha₁₂ : AddIrreducible a₁₂ := (hfNotUfSubmonoid_atom_iff a₁₂).mpr (by simp [a₁₂])
  have hs₁₀ : IsAddStrongAtom a₁₀ := hfNotUf_strong_of_hom ha₁₀ hfNotUfSndHom rfl fun b hb hne ↦ by
    rcases hfNotUf_atom_cases hb with h | h | h <;> [exact absurd (Subtype.ext h) hne;
      simp [hfNotUfSndHom, h]; simp [hfNotUfSndHom, h]]
  have hs₁₂ : IsAddStrongAtom a₁₂ := hfNotUf_strong_of_hom ha₁₂ hfNotUfGapHom rfl fun b hb hne ↦ by
    rcases hfNotUf_atom_cases hb with h | h | h <;> [simp [hfNotUfGapHom, h];
      simp [hfNotUfGapHom, h]; exact absurd (Subtype.ext h) hne]
  have hns₁₁ : ¬ IsAddStrongAtom a₁₁ := by
    rw [isAddStrongAtom_iff_not_exists_nsmul_eq_sum_atoms ha₁₁]; push Not
    refine ⟨2, Finsupp.single ⟨a₁₀, ha₁₀⟩ 1 + Finsupp.single ⟨a₁₂, ha₁₂⟩ 1, by omega, ?_, ?_⟩
    · have h1 : (⟨a₁₀, ha₁₀⟩ : {b : hfNotUfSubmonoid // AddIrreducible b}) ≠ ⟨a₁₁, ha₁₁⟩ :=
        fun h ↦ by have := congrArg (fun z ↦ z.1.1.2) h; simp [a₁₀, a₁₁] at this
      have h2 : (⟨a₁₂, ha₁₂⟩ : {b : hfNotUfSubmonoid // AddIrreducible b}) ≠ ⟨a₁₁, ha₁₁⟩ :=
        fun h ↦ by have := congrArg (fun z ↦ z.1.1.2) h; simp [a₁₂, a₁₁] at this
      simp [Finsupp.single_eq_of_ne h1.symm, Finsupp.single_eq_of_ne h2.symm]
    · rw [sum_atoms_add, sum_atoms_single, sum_atoms_single]; ext <;> simp [a₁₀, a₁₁, a₁₂]
  ext x; simp only [mem_addStrongAtomSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> [exact hs₁₀; exact hs₁₂]⟩
  rcases hfNotUf_atom_cases hx.addIrreducible with h | h | h
  · exact Or.inl (Subtype.ext h)
  · exact absurd (Subtype.ext (show x.1 = a₁₁.1 from h)) (fun heq ↦ hns₁₁ (heq ▸ hx))
  · exact Or.inr (Subtype.ext h)

/-- `hfNotUfSubmonoid` has no additive primes. -/
theorem addPrimeSet_hfNotUfSubmonoid : addPrimeSet hfNotUfSubmonoid = ∅ := by
  ext p; simp only [mem_addPrimeSet_iff, Set.mem_empty_iff_false, iff_false]; intro hp
  let a₁₀ : hfNotUfSubmonoid := ⟨(1, 0), AddSubmonoid.subset_closure (by simp)⟩
  let a₁₁ : hfNotUfSubmonoid := ⟨(1, 1), AddSubmonoid.subset_closure (by simp)⟩
  let a₁₂ : hfNotUfSubmonoid := ⟨(1, 2), AddSubmonoid.subset_closure (by simp)⟩
  have hmem : p ∈ addStrongAtomSet hfNotUfSubmonoid := addPrimeSet_subset_addStrongAtomSet hp
  rw [addStrongAtomSet_hfNotUfSubmonoid] at hmem
  rcases hmem with rfl | rfl
  · rcases hp.2 a₁₁ a₁₁ ⟨a₁₂, Subtype.ext rfl⟩ with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      · have h1 : q.1.1 = 0 := by
          have := congrArg (fun z : hfNotUfSubmonoid ↦ z.1.1) hq
          change 1 = 1 + q.1.1 at this; omega
        have h2 : q.1.2 = 1 := by
          have := congrArg (fun z : hfNotUfSubmonoid ↦ z.1.2) hq
          change 1 = 0 + q.1.2 at this; omega
        have := hfNotUfSubmonoid_mem_ineq q.2; omega
  · rcases hp.2 a₁₁ a₁₁ ⟨a₁₀, Subtype.ext rfl⟩ with ⟨q, hq⟩ | ⟨q, hq⟩ <;>
      · have := congrArg (fun z : hfNotUfSubmonoid ↦ z.1.2) hq
        change 1 = 2 + q.1.2 at this; omega

/-- Strict inclusion `addPrimeSet hfNotUfSubmonoid ⊂ addStrongAtomSet hfNotUfSubmonoid`. -/
theorem addPrimeSet_ssubset_addStrongAtomSet_hfNotUfSubmonoid :
    addPrimeSet hfNotUfSubmonoid ⊂ addStrongAtomSet hfNotUfSubmonoid := by
  refine ⟨addPrimeSet_subset_addStrongAtomSet, fun hsub ↦ ?_⟩
  have hp := hsub (by rw [addStrongAtomSet_hfNotUfSubmonoid]; simp :
    (⟨(1, 0), AddSubmonoid.subset_closure (by simp)⟩ : hfNotUfSubmonoid) ∈
      addStrongAtomSet hfNotUfSubmonoid)
  rw [addPrimeSet_hfNotUfSubmonoid] at hp; exact hp

/-- Strict inclusion `addStrongAtomSet hfNotUfSubmonoid ⊂ addAtomSet hfNotUfSubmonoid`. -/
theorem addStrongAtomSet_ssubset_addAtomSet_hfNotUfSubmonoid :
    addStrongAtomSet hfNotUfSubmonoid ⊂ addAtomSet hfNotUfSubmonoid := by
  refine ⟨addStrongAtomSet_subset_addAtomSet, fun hsub ↦ ?_⟩
  have hs := hsub (by rw [addAtomSet_hfNotUfSubmonoid]; simp :
    (⟨(1, 1), AddSubmonoid.subset_closure (by simp)⟩ : hfNotUfSubmonoid) ∈
      addAtomSet hfNotUfSubmonoid)
  rw [addStrongAtomSet_hfNotUfSubmonoid] at hs
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.ext_iff, Prod.ext_iff] at hs; omega

end AddCommMonoid

end CanonicalWitnesses
