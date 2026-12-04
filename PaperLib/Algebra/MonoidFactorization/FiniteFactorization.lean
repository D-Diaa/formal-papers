module

public import PaperLib.Algebra.AffineMonoid.HilbertBasis
public import PaperLib.Algebra.MonoidFactorization.Witnesses

import Mathlib.Algebra.Order.Group.Cone
import Mathlib.Data.Finsupp.Order

/-!
# Idf-Monoids, Divisor Characterizations of Finite Factorization, and Positive Total Orders

This module develops additive idf-monoids (`IsIdfAddMonoid`), the Anderson--Anderson--Zafrullah
equivalence characterizing cancellative finite factorization monoids, and Levi's positive total
order extension theorem for pointed cancellative torsion-free commutative monoids:

1. **Additive idf-monoids (`IsIdfAddMonoid`)**: an additive commutative monoid `M` is an
   *idf-monoid* (irreducible divisor finite) if every `x : M` has only finitely many reduced
   additive atom divisors `a : ReducedAddMonoid M` dividing `toReduced x`. Establishes
   isomorphism invariance (`AddEquiv.isIdfAddMonoid_iff`), reduction invariance
   (`AddCommMonoid.reducedAddMonoid_isIdfAddMonoid_iff`), simplification on pointed monoids
   (`isIdfAddMonoid_iff_of_subsingleton_addUnits`), and the bridge instances
   `IsFiniteFactorizationAddMonoid.toIsIdfAddMonoid` and `IsAntimatterAddMonoid.toIsIdfAddMonoid`.
2. **Anderson--Anderson--Zafrullah characterization**: for any cancellative additive commutative
   monoid `M`, proves via Dickson's lemma (`Pi.wellQuasiOrderedLE`) that finite factorization,
   atomicity plus idf, and finiteness of reduced principal divisor sets are pairwise equivalent
   (`isFiniteFactorizationAddMonoid_tfae`,
   `isFiniteFactorizationAddMonoid_iff_isAtomic_and_isIdf`,
   `isFiniteFactorizationAddMonoid_iff_finite_reducedDivisors`,
   `isFiniteFactorizationAddMonoid_iff_finite_divisors`), and deduces
   `AffineAddMonoid.instIsFiniteFactorizationAddMonoid` for every pointed affine additive monoid.
3. **Levi's positive total order extension**: proves via Zorn's lemma on pointed submonoids of the
   Grothendieck group that every pointed cancellative torsion-free additive commutative monoid `M`
   admits a translation-invariant total order on `Algebra.GrothendieckAddGroup M` making `of M`
   nonnegative (and strictly positive off `0`), inducing a compatible positive total order on `M`
   (`AddCommMonoid.exists_linearOrder_grothendieck_of_subsingleton_addUnits`,
   `AddCommMonoid.grothendieck_of_pos_of_ne_zero`,
   `AddCommMonoid.exists_linearOrder_of_subsingleton_addUnits`).
4. **Separating witnesses**: verifies that `ℚ≥0` is idf (being antimatter) without being FFM
   (`NNRat.instIsIdfAddMonoid`, `NNRat.not_isFiniteFactorizationAddMonoid`), while
   `AddCommMonoid.hfNotFfSubmonoid` is atomic (in fact half-factorial) without being idf
   (`AddCommMonoid.not_isIdfAddMonoid_hfNotFfSubmonoid`).

## Main declarations

- `AddCommMonoid.IsIdfAddMonoid`, `AddCommMonoid.isIdfAddMonoid_iff`, `AddEquiv.isIdfAddMonoid_iff`,
  `AddCommMonoid.reducedAddMonoid_isIdfAddMonoid_iff`,
  `AddCommMonoid.isIdfAddMonoid_iff_of_subsingleton_addUnits`,
  `IsFiniteFactorizationAddMonoid.toIsIdfAddMonoid`,
  `IsAntimatterAddMonoid.toIsIdfAddMonoid`.
- `AddCommMonoid.isFiniteFactorizationAddMonoid_iff_isAtomic_and_isIdf`,
  `AddCommMonoid.isFiniteFactorizationAddMonoid_iff_finite_reducedDivisors`,
  `AddCommMonoid.isFiniteFactorizationAddMonoid_tfae`,
  `AddCommMonoid.isFiniteFactorizationAddMonoid_iff_finite_divisors`,
  `IsFiniteFactorizationAddMonoid.finite_divisors`,
  `AddSubmonoid.isFiniteFactorizationAddMonoid_of_subsingleton_addUnits`,
  `AffineAddMonoid.instIsFiniteFactorizationAddMonoid`,
  `AffineAddMonoid.isFiniteFactorizationAddMonoid_cuspSubmonoid`.
- `AddCommMonoid.exists_linearOrder_grothendieck_of_subsingleton_addUnits`,
  `AddCommMonoid.grothendieck_of_pos_of_ne_zero`,
  `AddCommMonoid.exists_linearOrder_of_subsingleton_addUnits`,
  `AddCommMonoid.exists_linearOrder_hfNotFfSubmonoid`.
- `NNRat.instIsIdfAddMonoid`, `NNRat.not_isFiniteFactorizationAddMonoid`,
  `AddCommMonoid.not_isIdfAddMonoid_hfNotFfSubmonoid`.
-/

@[expose] public section

open Function PaperLib
open scoped NNRat

/-! ### Additive Idf-Monoids -/

section IdfMonoids

open _root_.PaperLib.AddCommMonoid

namespace AddCommMonoid

/-- An additive commutative monoid `M` is an *idf-monoid* (irreducible divisor finite) if every
element `x : M` has only finitely many reduced additive atom divisors in `ReducedAddMonoid M`. -/
class IsIdfAddMonoid (M : Type*) [AddCommMonoid M] : Prop where
  /-- Every element has finitely many reduced additive atom divisors in `ReducedAddMonoid M`. -/
  finite_irreducible_divisors : ∀ x : M,
    {a : ReducedAddMonoid M |
      AddIrreducible a ∧ ∃ z : ReducedAddMonoid M, a + z = toReduced x}.Finite

/-- Explicit characterization of `IsIdfAddMonoid M`. -/
theorem isIdfAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsIdfAddMonoid M ↔ ∀ x : M,
      {a : ReducedAddMonoid M |
        AddIrreducible a ∧ ∃ z : ReducedAddMonoid M, a + z = toReduced x}.Finite :=
  ⟨fun h ↦ h.finite_irreducible_divisors, fun h ↦ ⟨h⟩⟩

private theorem isIdfAddMonoid_of_addEquiv {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) (hM : IsIdfAddMonoid M) : IsIdfAddMonoid N := by
  refine ⟨fun y ↦ ?_⟩
  let x := e.symm y
  have himg :
      (PaperLib.AddEquiv.toReducedAddEquiv e '' {a : ReducedAddMonoid M |
        AddIrreducible a ∧ ∃ z : ReducedAddMonoid M, a + z = toReduced x}).Finite :=
    (hM.finite_irreducible_divisors x).image (PaperLib.AddEquiv.toReducedAddEquiv e)
  refine himg.subset fun b ⟨hb_irr, w, hbw⟩ ↦ ?_
  refine ⟨(PaperLib.AddEquiv.toReducedAddEquiv e).symm b,
    ⟨hb_irr.map (PaperLib.AddEquiv.toReducedAddEquiv e).symm,
      (PaperLib.AddEquiv.toReducedAddEquiv e).symm w, ?_⟩,
    (PaperLib.AddEquiv.toReducedAddEquiv e).apply_symm_apply b⟩
  rw [← map_add, hbw, PaperLib.AddEquiv.toReducedAddEquiv_symm_toReduced]

/-- An additive commutative monoid `M` is an idf-monoid if and only if its reduced unit quotient
`ReducedAddMonoid M` is an idf-monoid. -/
theorem reducedAddMonoid_isIdfAddMonoid_iff (M : Type*) [AddCommMonoid M] :
    IsIdfAddMonoid (ReducedAddMonoid M) ↔ IsIdfAddMonoid M := by
  let e : ReducedAddMonoid M ≃+ ReducedAddMonoid (ReducedAddMonoid M) :=
    toReducedEquiv (ReducedAddMonoid M)
  rw [isIdfAddMonoid_iff, isIdfAddMonoid_iff]
  constructor
  · intro h x
    have himg :
        (e.symm '' {b : ReducedAddMonoid (ReducedAddMonoid M) |
          AddIrreducible b ∧ ∃ w : ReducedAddMonoid (ReducedAddMonoid M),
            b + w = toReduced (toReduced x)}).Finite :=
      (h (toReduced x)).image e.symm
    refine himg.subset fun a ⟨ha_irr, z, haz⟩ ↦ ?_
    refine ⟨e a, ⟨ha_irr.map e, e z, ?_⟩, e.symm_apply_apply a⟩
    rw [← map_add, haz, toReducedEquiv_apply]
  · intro h y
    obtain ⟨x, rfl⟩ := toReduced_surjective y
    have himg :
        (e '' {a : ReducedAddMonoid M |
          AddIrreducible a ∧ ∃ z : ReducedAddMonoid M, a + z = toReduced x}).Finite :=
      (h x).image e
    refine himg.subset fun b ⟨hb_irr, w, hbw⟩ ↦ ?_
    refine ⟨e.symm b, ⟨hb_irr.map e.symm, e.symm w, ?_⟩, e.apply_symm_apply b⟩
    rw [← map_add, hbw, ← toReducedEquiv_apply, e.symm_apply_apply]

/-- In a pointed additive commutative monoid (`Subsingleton (AddUnits M)`), `IsIdfAddMonoid M`
holds if and only if every element `x : M` has finitely many additive atom divisors in `M`. -/
theorem isIdfAddMonoid_iff_of_subsingleton_addUnits (M : Type*) [AddCommMonoid M]
    [Subsingleton (AddUnits M)] :
    IsIdfAddMonoid M ↔ ∀ x : M, {a : M | AddIrreducible a ∧ ∃ z : M, a + z = x}.Finite := by
  rw [isIdfAddMonoid_iff]
  refine forall_congr' fun x ↦ ?_
  let e := toReducedEquiv M
  have hset :
      {a : ReducedAddMonoid M |
        AddIrreducible a ∧ ∃ z : ReducedAddMonoid M, a + z = toReduced x} =
        e '' {a : M | AddIrreducible a ∧ ∃ z : M, a + z = x} := by
    ext b
    constructor
    · rintro ⟨hb_irr, z, hbz⟩
      refine ⟨e.symm b, ⟨?_, e.symm z, ?_⟩, e.apply_symm_apply b⟩
      · exact addIrreducible_toReduced_iff.mp (by simpa [e] using hb_irr)
      · apply e.injective
        rw [map_add, e.apply_symm_apply, e.apply_symm_apply, toReducedEquiv_apply, hbz]
    · rintro ⟨a, ⟨ha_irr, z, haz⟩, rfl⟩
      exact ⟨addIrreducible_toReduced_iff.mpr ha_irr, e z, by
        rw [← map_add, haz, toReducedEquiv_apply]⟩
  rw [hset]
  exact Set.finite_image_iff e.injective.injOn

end AddCommMonoid

open _root_.AddCommMonoid

/-- Additive equivalences preserve `IsIdfAddMonoid`. -/
theorem AddEquiv.isIdfAddMonoid_iff {M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (e : M ≃+ N) : IsIdfAddMonoid M ↔ IsIdfAddMonoid N :=
  ⟨fun h ↦ isIdfAddMonoid_of_addEquiv e h, fun h ↦ isIdfAddMonoid_of_addEquiv e.symm h⟩

/-- Every finite factorization additive commutative monoid is an idf-monoid. -/
instance (priority := 100) IsFiniteFactorizationAddMonoid.toIsIdfAddMonoid
    (M : Type*) [AddCommMonoid M] [IsFiniteFactorizationAddMonoid M] : IsIdfAddMonoid M where
  finite_irreducible_divisors x := by
    let U : Set (ReducedAddMonoid M) :=
      ⋃ w ∈ addFactorizationsOf x,
        Subtype.val '' (w.support : Set {a : ReducedAddMonoid M // AddIrreducible a})
    have hU_fin : U.Finite :=
      (IsFiniteFactorizationAddMonoid.finite_factorizations x).biUnion fun w _ ↦
        w.support.finite_toSet.image _
    refine hU_fin.subset fun a ⟨ha_irr, z, haz⟩ ↦ ?_
    obtain ⟨z₀, hz₀⟩ := toReduced_surjective z
    obtain ⟨w₀, hw₀⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty z₀
    have hw₀_map : addFactorizationMap M w₀ = z := by
      rw [mem_addFactorizationsOf_iff.mp hw₀, hz₀]
    let a' : {b : ReducedAddMonoid M // AddIrreducible b} := ⟨a, ha_irr⟩
    let w : AddFactorization M := Finsupp.single a' 1 + w₀
    have hw_mem : w ∈ addFactorizationsOf x := by
      rw [mem_addFactorizationsOf_iff, map_add, addFactorizationMap_single, one_nsmul, hw₀_map]
      exact haz
    have ha_supp : a' ∈ w.support := by
      rw [Finsupp.mem_support_iff, Finsupp.add_apply, Finsupp.single_eq_same]
      omega
    exact Set.mem_biUnion hw_mem ⟨a', ha_supp, rfl⟩

/-- Every antimatter additive commutative monoid is vacuously an idf-monoid. -/
instance (priority := 100) IsAntimatterAddMonoid.toIsIdfAddMonoid
    (M : Type*) [AddCommMonoid M] [IsAntimatterAddMonoid M] : IsIdfAddMonoid M where
  finite_irreducible_divisors x := by
    have hempty :
        {a : ReducedAddMonoid M |
          AddIrreducible a ∧ ∃ z : ReducedAddMonoid M, a + z = toReduced x} = ∅ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
      intro ha
      obtain ⟨a₀, rfl⟩ := toReduced_surjective a
      exact absurd (addIrreducible_toReduced_iff.mp ha)
        (IsAntimatterAddMonoid.not_addIrreducible a₀)
    rw [hempty]
    exact Set.finite_empty

end IdfMonoids

/-! ### Anderson--Anderson--Zafrullah Characterization of Finite Factorization Monoids -/

section AAZCharacterization

open _root_.PaperLib.AddCommMonoid

namespace AddCommMonoid

private lemma mem_divisor_of_mem_support_addFactorizationsOf {M : Type*} [AddCommMonoid M]
    {x : M} {w : AddFactorization M} (hw : w ∈ addFactorizationsOf x)
    {a : {b : ReducedAddMonoid M // AddIrreducible b}} (ha : a ∈ w.support) :
    a.1 ∈ {b : ReducedAddMonoid M |
      AddIrreducible b ∧ ∃ z : ReducedAddMonoid M, b + z = toReduced x} := by
  have hwa : w a ≠ 0 := Finsupp.mem_support_iff.mp ha
  refine ⟨a.2, addFactorizationMap M (w - Finsupp.single a 1), ?_⟩
  rw [add_comm, ← one_nsmul a.1, ← addFactorizationMap_single a 1, ← map_add,
    Finsupp.sub_add_single_one_cancel hwa, mem_addFactorizationsOf_iff.mp hw]

private lemma finite_Iic_addFactorization {M : Type*} [AddCommMonoid M]
    (u : AddFactorization M) : {w : AddFactorization M | w ≤ u}.Finite := by
  classical
  let φ : {w : AddFactorization M | w ≤ u} → ∀ a : u.support, Fin (u a.1 + 1) :=
    fun w a ↦ ⟨w.1 a.1, Nat.lt_succ_of_le (w.2 a.1)⟩
  have hφ_inj : Injective φ := by
    rintro ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ heq
    apply Subtype.ext
    ext a
    by_cases ha : a ∈ u.support
    · exact congrArg Fin.val (congrFun heq ⟨a, ha⟩)
    · have hu0 : u a = 0 := Finsupp.notMem_support_iff.mp ha
      have h1 : w₁ a = 0 := Nat.eq_zero_of_le_zero (hu0 ▸ hw₁ a)
      have h2 : w₂ a = 0 := Nat.eq_zero_of_le_zero (hu0 ▸ hw₂ a)
      rw [h1, h2]
  have _ : Finite {w : AddFactorization M | w ≤ u} := Finite.of_injective φ hφ_inj
  exact Set.toFinite _

/-- **Anderson--Anderson--Zafrullah characterization (atomic + idf form)**: a cancellative additive
commutative monoid `M` is a finite factorization monoid if and only if it is atomic and an
idf-monoid. -/
theorem isFiniteFactorizationAddMonoid_iff_isAtomic_and_isIdf
    (M : Type*) [AddCommMonoid M] [IsCancelAdd M] :
    IsFiniteFactorizationAddMonoid M ↔ IsAtomicAddMonoid M ∧ IsIdfAddMonoid M := by
  refine ⟨fun h ↦ ⟨h.toIsAtomicAddMonoid, inferInstance⟩, fun ⟨hat, hidf⟩ ↦ ?_⟩
  refine { toIsAtomicAddMonoid := hat, finite_factorizations := fun x ↦ ?_ }
  classical
  let D : Set (ReducedAddMonoid M) :=
    {a : ReducedAddMonoid M | AddIrreducible a ∧ ∃ z : ReducedAddMonoid M, a + z = toReduced x}
  have _ : Finite D := (hidf.finite_irreducible_divisors x).to_subtype
  let φ : AddFactorization M → (D → ℕ) := fun z a ↦ z ⟨a.1, a.2.1⟩
  have hφ_injOn : Set.InjOn φ (addFactorizationsOf x) := by
    intro z₁ hz₁ z₂ hz₂ heq
    ext b
    by_cases hb : b.1 ∈ D
    · exact congrFun heq ⟨b.1, hb⟩
    · have hb₁ : b ∉ z₁.support :=
        fun h ↦ hb (mem_divisor_of_mem_support_addFactorizationsOf hz₁ h)
      have hb₂ : b ∉ z₂.support :=
        fun h ↦ hb (mem_divisor_of_mem_support_addFactorizationsOf hz₂ h)
      rw [Finsupp.notMem_support_iff.mp hb₁, Finsupp.notMem_support_iff.mp hb₂]
  have hanti : IsAntichain (· ≤ ·) (φ '' addFactorizationsOf x) := by
    rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩ hne hle
    have hz_le : z₁ ≤ z₂ := fun b ↦ by
      by_cases hb : b.1 ∈ D
      · exact hle ⟨b.1, hb⟩
      · have hb₁ : b ∉ z₁.support :=
          fun h ↦ hb (mem_divisor_of_mem_support_addFactorizationsOf hz₁ h)
        rw [Finsupp.notMem_support_iff.mp hb₁]
        exact Nat.zero_le _
    obtain ⟨w, hw⟩ := exists_add_of_le hz_le
    have hw_map : toReduced x + addFactorizationMap M w = toReduced x + 0 := by
      calc
        toReduced x + addFactorizationMap M w
            = addFactorizationMap M z₁ + addFactorizationMap M w := by
              rw [mem_addFactorizationsOf_iff.mp hz₁]
        _ = addFactorizationMap M z₂ := by rw [← map_add, ← hw]
        _ = toReduced x + 0 := by rw [mem_addFactorizationsOf_iff.mp hz₂, add_zero]
    have hw0 : w = 0 :=
      (PaperLib.AddCommMonoid.addFactorizationMap_eq_zero_iff w).mp (add_left_cancel hw_map)
    rw [hw0, add_zero] at hw
    exact hne (congrArg φ hw.symm)
  have himg_fin : (φ '' addFactorizationsOf x).Finite :=
    WellQuasiOrderedLE.finite_of_isAntichain hanti
  exact himg_fin.of_finite_image hφ_injOn

/-- **Anderson--Anderson--Zafrullah characterization (divisor-finiteness form)**: a cancellative
additive commutative monoid `M` is a finite factorization monoid if and only if every element has
finitely many reduced divisors in `ReducedAddMonoid M`. -/
theorem isFiniteFactorizationAddMonoid_iff_finite_reducedDivisors
    (M : Type*) [AddCommMonoid M] [IsCancelAdd M] :
    IsFiniteFactorizationAddMonoid M ↔ ∀ x : M,
      {y : ReducedAddMonoid M | ∃ z : ReducedAddMonoid M, y + z = toReduced x}.Finite := by
  constructor
  · intro hff x
    let U : Set (AddFactorization M) :=
      ⋃ u ∈ addFactorizationsOf x, {w : AddFactorization M | w ≤ u}
    have hU_fin : U.Finite :=
      (hff.finite_factorizations x).biUnion fun u _ ↦ finite_Iic_addFactorization u
    refine (hU_fin.image (addFactorizationMap M)).subset fun y ⟨z, hyz⟩ ↦ ?_
    obtain ⟨y₀, hy₀⟩ := toReduced_surjective y
    obtain ⟨z₀, hz₀⟩ := toReduced_surjective z
    obtain ⟨wy, hwy⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty y₀
    obtain ⟨wz, hwz⟩ := IsAtomicAddMonoid.addFactorizationsOf_nonempty z₀
    have hwy_map : addFactorizationMap M wy = y := by
      rw [mem_addFactorizationsOf_iff.mp hwy, hy₀]
    have hwz_map : addFactorizationMap M wz = z := by
      rw [mem_addFactorizationsOf_iff.mp hwz, hz₀]
    have hsum_mem : wy + wz ∈ addFactorizationsOf x := by
      rw [mem_addFactorizationsOf_iff, map_add, hwy_map, hwz_map, hyz]
    exact ⟨wy, Set.mem_biUnion hsum_mem (show wy ≤ wy + wz from le_self_add), hwy_map⟩
  · intro hdiv
    have hidf : IsIdfAddMonoid M :=
      ⟨fun x ↦ (hdiv x).subset fun _ ⟨_, z, haz⟩ ↦ ⟨z, haz⟩⟩
    have haccp : IsACCPAddMonoid M := by
      rw [isACCPAddMonoid_iff_not_exists_strict_dvd_chain]
      rintro ⟨f, hf⟩
      have hchain : ∀ n k : ℕ, ∃ s : ReducedAddMonoid M,
          toReduced (f n) = toReduced (f (n + k)) + s ∧ (0 < k → s ≠ 0) := by
        intro n k
        induction k with
        | zero => exact ⟨0, by simp, fun hk ↦ (Nat.not_lt_zero 0 hk).elim⟩
        | succ k ih =>
          obtain ⟨s, hs, _⟩ := ih
          obtain ⟨d, hd, hfd⟩ := hf (n + k)
          have hstep : toReduced (f (n + k)) = toReduced (f (n + k + 1)) + toReduced d := by
            rw [← map_add, ← hfd]
          have hd0 : toReduced d ≠ 0 := by rwa [ne_eq, toReduced_eq_zero_iff]
          refine ⟨toReduced d + s, ?_, fun _ hsum ↦ hd0 (eq_zero_of_add_right hsum)⟩
          rw [hs, hstep, add_assoc]
          rfl
      have hneq : ∀ {a b : ℕ}, a < b → toReduced (f a) ≠ toReduced (f b) := by
        intro a b hab heq
        obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hab
        obtain ⟨s, hs, hs0⟩ := hchain a (k + 1)
        have hbk : a + (k + 1) = b := by omega
        rw [hbk, heq] at hs
        have hcancel : toReduced (f b) + 0 = toReduced (f b) + s := by
          rw [add_zero]
          exact hs
        exact hs0 (Nat.succ_pos k) (add_left_cancel hcancel).symm
      let D₀ := {y : ReducedAddMonoid M | ∃ z : ReducedAddMonoid M, y + z = toReduced (f 0)}
      let g : ℕ → D₀ := fun k ↦
        ⟨toReduced (f k),
          let ⟨s, hs, _⟩ := hchain 0 k
          ⟨s, by simpa using hs.symm⟩⟩
      have hg_inj : Injective g := by
        intro i j hij
        have hij_val : toReduced (f i) = toReduced (f j) := congrArg Subtype.val hij
        rcases lt_trichotomy i j with hlt | rfl | hlt
        · exact (hneq hlt hij_val).elim
        · rfl
        · exact (hneq hlt hij_val.symm).elim
      have _ : Finite D₀ := (hdiv (f 0)).to_subtype
      have _ : Finite ℕ := Finite.of_injective g hg_inj
      exact not_finite ℕ
    have hat : IsAtomicAddMonoid M := IsACCPAddMonoid.toIsAtomicAddMonoid M
    exact (isFiniteFactorizationAddMonoid_iff_isAtomic_and_isIdf M).mpr ⟨hat, hidf⟩

/-- Three-way Anderson--Anderson--Zafrullah equivalence for cancellative additive commutative
monoids: FFM, atomic + idf, and finiteness of reduced principal divisor sets. -/
theorem isFiniteFactorizationAddMonoid_tfae (M : Type*) [AddCommMonoid M] [IsCancelAdd M] :
    [IsFiniteFactorizationAddMonoid M,
      IsAtomicAddMonoid M ∧ IsIdfAddMonoid M,
      ∀ x : M,
        {y : ReducedAddMonoid M | ∃ z : ReducedAddMonoid M, y + z = toReduced x}.Finite].TFAE := by
  refine List.tfae_of_forall (b := IsFiniteFactorizationAddMonoid M) ?_
  intro P hP
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
  rcases hP with rfl | rfl | rfl
  · exact Iff.rfl
  · exact (isFiniteFactorizationAddMonoid_iff_isAtomic_and_isIdf M).symm
  · exact (isFiniteFactorizationAddMonoid_iff_finite_reducedDivisors M).symm

/-- On a pointed cancellative additive commutative monoid, `IsFiniteFactorizationAddMonoid M`
holds if and only if every element has finitely many divisors in `M`. -/
theorem isFiniteFactorizationAddMonoid_iff_finite_divisors
    (M : Type*) [AddCommMonoid M] [IsCancelAdd M] [Subsingleton (AddUnits M)] :
    IsFiniteFactorizationAddMonoid M ↔ ∀ x : M, {y : M | ∃ z : M, y + z = x}.Finite := by
  rw [isFiniteFactorizationAddMonoid_iff_finite_reducedDivisors]
  refine forall_congr' fun x ↦ ?_
  let e := toReducedEquiv M
  have hset :
      {y : ReducedAddMonoid M | ∃ z : ReducedAddMonoid M, y + z = toReduced x} =
        e '' {y : M | ∃ z : M, y + z = x} := by
    ext r
    constructor
    · rintro ⟨z, hrz⟩
      refine ⟨e.symm r, ⟨e.symm z, ?_⟩, e.apply_symm_apply r⟩
      apply e.injective
      rw [map_add, e.apply_symm_apply, e.apply_symm_apply, toReducedEquiv_apply, hrz]
    · rintro ⟨y, ⟨z, hyz⟩, rfl⟩
      exact ⟨e z, by rw [← map_add, hyz, toReducedEquiv_apply]⟩
  rw [hset]
  exact Set.finite_image_iff e.injective.injOn

end AddCommMonoid

open _root_.AddCommMonoid

/-- In a pointed cancellative finite factorization additive monoid, every element has only finitely
many additive divisors `{y : M | ∃ z : M, y + z = x}`. -/
theorem IsFiniteFactorizationAddMonoid.finite_divisors {M : Type*} [AddCommMonoid M]
    [IsCancelAdd M] [Subsingleton (AddUnits M)] [IsFiniteFactorizationAddMonoid M] (x : M) :
    {y : M | ∃ z : M, y + z = x}.Finite :=
  (isFiniteFactorizationAddMonoid_iff_finite_divisors M).mp inferInstance x

/-- Any additive submonoid of a pointed cancellative finite factorization additive monoid is
itself a finite factorization monoid. -/
theorem AddSubmonoid.isFiniteFactorizationAddMonoid_of_subsingleton_addUnits
    {M : Type*} [AddCommMonoid M] [IsCancelAdd M] [Subsingleton (AddUnits M)]
    [IsFiniteFactorizationAddMonoid M] (P : AddSubmonoid M) :
    IsFiniteFactorizationAddMonoid P := by
  rw [isFiniteFactorizationAddMonoid_iff_finite_divisors]
  intro x
  have hfin : (Subtype.val '' {y : P | ∃ z : P, y + z = x}).Finite := by
    refine (IsFiniteFactorizationAddMonoid.finite_divisors x.1).subset ?_
    rintro _ ⟨y, ⟨z, hyz⟩, rfl⟩
    exact ⟨z.1, congrArg Subtype.val hyz⟩
  exact hfin.of_finite_image Subtype.coe_injective.injOn

/-- Every pointed affine additive monoid is a finite factorization monoid. -/
instance (priority := 100) AffineAddMonoid.instIsFiniteFactorizationAddMonoid
    (M : Type*) [AddCommMonoid M] [IsAffineAddMonoid M] [Subsingleton (AddUnits M)] :
    IsFiniteFactorizationAddMonoid M :=
  (isFiniteFactorizationAddMonoid_iff_finite_divisors M).mpr
    (AffineAddMonoid.finite_divisors_of_subsingleton_addUnits M)

/-- Intended-domain check: the pointed numerical cusp affine monoid `C_{2,3} = ⟨2, 3⟩_ℕ` is a
finite factorization monoid via `AffineAddMonoid.instIsFiniteFactorizationAddMonoid`. -/
theorem AffineAddMonoid.isFiniteFactorizationAddMonoid_cuspSubmonoid :
    IsFiniteFactorizationAddMonoid AffineAddMonoid.cuspSubmonoid := by
  let _ : IsAffineAddMonoid AffineAddMonoid.cuspSubmonoid :=
    AffineAddMonoid.isAffineAddMonoid_cuspSubmonoid
  infer_instance

end AAZCharacterization

/-! ### Levi's Positive Total Order Extension -/

section LeviPositiveOrder

namespace AddCommMonoid

private def adjoinSubmonoid {G : Type*} [AddCommGroup G] (C : AddSubmonoid G) (g : G) :
    AddSubmonoid G where
  carrier := {x : G | ∃ c ∈ C, ∃ n : ℕ, x = c + n • g}
  zero_mem' := ⟨0, C.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁, n₁, rfl⟩ ⟨c₂, hc₂, n₂, rfl⟩
    refine ⟨c₁ + c₂, C.add_mem hc₁ hc₂, n₁ + n₂, ?_⟩
    rw [add_nsmul]
    abel

private lemma le_adjoinSubmonoid {G : Type*} [AddCommGroup G] (C : AddSubmonoid G) (g : G) :
    C ≤ adjoinSubmonoid C g := fun c hc ↦ ⟨c, hc, 0, by simp⟩

private lemma mem_adjoinSubmonoid_self {G : Type*} [AddCommGroup G] (C : AddSubmonoid G) (g : G) :
    g ∈ adjoinSubmonoid C g := ⟨0, C.zero_mem, 1, by simp⟩

private lemma exists_pos_nsmul_neg_mem_of_not_isPointed {G : Type*} [AddCommGroup G]
    {C : AddSubmonoid G} (hCp : C.IsPointed) {g : G}
    (hnot : ¬ (adjoinSubmonoid C g).IsPointed) :
    ∃ m : ℕ, 0 < m ∧ m • (-g) ∈ C := by
  change ¬ (∀ x ∈ adjoinSubmonoid C g, -x ∈ adjoinSubmonoid C g → x = 0) at hnot
  push Not at hnot
  obtain ⟨x, ⟨c₁, hc₁, m₁, rfl⟩, hxneg, hx0⟩ := hnot
  obtain ⟨c₂, hc₂, m₂, hceq⟩ := hxneg
  have hsum : (m₁ + m₂) • (-g) = c₁ + c₂ := by
    have h0 : (c₁ + m₁ • g) + (c₂ + m₂ • g) = 0 := by
      rw [← hceq, add_neg_cancel]
    have hadd : (c₁ + c₂) + (m₁ + m₂) • g = 0 := by
      rw [add_nsmul]
      calc
        (c₁ + c₂) + (m₁ • g + m₂ • g) = (c₁ + m₁ • g) + (c₂ + m₂ • g) := by abel
        _ = 0 := h0
    rw [smul_neg]
    exact neg_eq_of_add_eq_zero_right (by rw [add_comm]; exact hadd)
  have hm_pos : 0 < m₁ + m₂ := by
    by_contra hm0
    have hm1 : m₁ = 0 := by omega
    have hm2 : m₂ = 0 := by omega
    have hx1 : c₁ + m₁ • g ∈ C := by simpa [hm1] using hc₁
    have hx2 : -(c₁ + m₁ • g) ∈ C := by simpa [hm2, hceq] using hc₂
    exact hx0 (hCp.eq_zero_of_mem_of_neg_mem hx1 hx2)
  exact ⟨m₁ + m₂, hm_pos, hsum ▸ C.add_mem hc₁ hc₂⟩

private lemma exists_isPointed_isSpanning_of_le {G : Type*} [AddCommGroup G] [HasUniqueDiv G]
    {P₀ : AddSubmonoid G} (hP₀ : P₀.IsPointed) :
    ∃ C : AddSubmonoid G, P₀ ≤ C ∧ C.IsPointed ∧ C.IsSpanning := by
  let S : Set (AddSubmonoid G) := {C : AddSubmonoid G | C.IsPointed}
  have hchain :
      ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ z ∈ c, z ≤ ub := by
    intro c hcS hc_chain y₀ hy₀
    let U : AddSubmonoid G :=
      { carrier := ⋃ C ∈ c, (C : Set G)
        zero_mem' := Set.mem_biUnion hy₀ y₀.zero_mem
        add_mem' := by
          rintro a b ha hb
          rw [Set.mem_iUnion₂] at ha hb ⊢
          obtain ⟨C₁, hC₁, haC₁⟩ := ha
          obtain ⟨C₂, hC₂, hbC₂⟩ := hb
          rcases hc_chain.total hC₁ hC₂ with hle | hle
          · exact ⟨C₂, hC₂, C₂.add_mem (hle haC₁) hbC₂⟩
          · exact ⟨C₁, hC₁, C₁.add_mem haC₁ (hle hbC₂)⟩ }
    have hUp : U.IsPointed := by
      intro x hx hnx
      change x ∈ ⋃ C ∈ c, (C : Set G) at hx
      change -x ∈ ⋃ C ∈ c, (C : Set G) at hnx
      rw [Set.mem_iUnion₂] at hx hnx
      obtain ⟨C₁, hC₁, hxC₁⟩ := hx
      obtain ⟨C₂, hC₂, hnxC₂⟩ := hnx
      rcases hc_chain.total hC₁ hC₂ with hle | hle
      · exact (hcS hC₂).eq_zero_of_mem_of_neg_mem (hle hxC₁) hnxC₂
      · exact (hcS hC₁).eq_zero_of_mem_of_neg_mem hxC₁ (hle hnxC₂)
    exact ⟨U, hUp, fun C hC x hx ↦ Set.mem_biUnion hC hx⟩
  obtain ⟨C, hP₀C, hC_max⟩ := zorn_le_nonempty₀ S hchain P₀ hP₀
  have hCp : C.IsPointed := hC_max.prop
  refine ⟨C, hP₀C, hCp, fun g ↦ ?_⟩
  by_contra hneither
  rw [not_or] at hneither
  have hnot_pos : ¬ (adjoinSubmonoid C g).IsPointed := by
    intro hp
    have hle := hC_max.le_of_ge hp (le_adjoinSubmonoid C g)
    exact hneither.1 (hle (mem_adjoinSubmonoid_self C g))
  have hnot_neg : ¬ (adjoinSubmonoid C (-g)).IsPointed := by
    intro hp
    have hle := hC_max.le_of_ge hp (le_adjoinSubmonoid C (-g))
    exact hneither.2 (hle (mem_adjoinSubmonoid_self C (-g)))
  obtain ⟨m, hm_pos, hm_mem⟩ := exists_pos_nsmul_neg_mem_of_not_isPointed hCp hnot_pos
  obtain ⟨n, hn_pos, hn_mem⟩ := exists_pos_nsmul_neg_mem_of_not_isPointed hCp hnot_neg
  have hmn_pos : m * n ≠ 0 := Nat.mul_ne_zero hm_pos.ne' hn_pos.ne'
  have hneg_mem : (m * n) • (-g) ∈ C := by
    rw [mul_nsmul]
    exact C.nsmul_mem hm_mem n
  have hpos_mem : (m * n) • g ∈ C := by
    have hn_mem' : n • g ∈ C := by simpa only [neg_neg] using hn_mem
    rw [mul_comm m n, mul_nsmul]
    exact C.nsmul_mem hn_mem' m
  have hneg_pos : -((m * n) • g) ∈ C := by
    simpa only [smul_neg] using hneg_mem
  have hzero : (m * n) • g = 0 := hCp.eq_zero_of_mem_of_neg_mem hpos_mem hneg_pos
  have hg0 : g = 0 := nsmul_right_injective hmn_pos (hzero.trans (nsmul_zero _).symm)
  exact hneither.1 (hg0 ▸ C.zero_mem)

@[instance_reducible]
private noncomputable def grothendieckLinearOrderOfCone {G : Type*} [AddCommGroup G]
    (C : AddSubmonoid G) (hCp : C.IsPointed) (hCs : C.IsSpanning) : LinearOrder G where
  le a b := b - a ∈ C
  le_refl a := by simp
  le_trans a b c hab hbc := by
    have hsum : (c - b) + (b - a) ∈ C := C.add_mem hbc hab
    simpa [sub_add_sub_cancel] using hsum
  le_antisymm a b hab hba := by
    have hneg : -(b - a) ∈ C := by simpa [neg_sub] using hba
    exact (sub_eq_zero.mp (hCp.eq_zero_of_mem_of_neg_mem hab hneg)).symm
  le_total a b := by
    rcases hCs.mem_or_neg_mem (b - a) with h | h
    · exact Or.inl h
    · exact Or.inr (by simpa [neg_sub] using h)
  toDecidableLE _ _ := Classical.propDecidable _
  toDecidableEq _ _ := Classical.propDecidable _
  toDecidableLT _ _ := Classical.propDecidable _

@[instance_reducible]
private noncomputable def monoidLinearOrderOfGrothendieck (M : Type*) [AddCommMonoid M]
    [IsCancelAdd M] [LinearOrder (Algebra.GrothendieckAddGroup M)] : LinearOrder M :=
  LinearOrder.lift' Algebra.GrothendieckAddGroup.of Algebra.GrothendieckAddGroup.of_injective

private lemma monoidLinearOrderOfGrothendieck_le_iff {M : Type*} [AddCommMonoid M]
    [IsCancelAdd M] [LinearOrder (Algebra.GrothendieckAddGroup M)] (a b : M) :
    @LE.le M (monoidLinearOrderOfGrothendieck M).toLE a b ↔
      Algebra.GrothendieckAddGroup.of a ≤ Algebra.GrothendieckAddGroup.of b :=
  Iff.rfl

/-- **Levi's positive total order extension (Grothendieck group form)**: if `M` is a pointed
cancellative torsion-free additive commutative monoid, then `Algebra.GrothendieckAddGroup M`
admits a translation-invariant total order making `Algebra.GrothendieckAddGroup.of x ≥ 0` for
every `x : M`. -/
theorem exists_linearOrder_grothendieck_of_subsingleton_addUnits (M : Type*) [AddCommMonoid M]
    [IsCancelAdd M] [HasUniqueDiv M] [Subsingleton (AddUnits M)] :
    ∃ (_ : LinearOrder (Algebra.GrothendieckAddGroup M)),
      IsOrderedCancelAddMonoid (Algebra.GrothendieckAddGroup M) ∧
        ∀ x : M, 0 ≤ Algebra.GrothendieckAddGroup.of x := by
  have _ : HasUniqueDiv (Algebra.GrothendieckAddGroup M) := by
    let _ : AddCancelCommMonoid M :=
      { ‹AddCommMonoid M› with add_left_cancel := fun _ _ _ ↦ add_left_cancel }
    exact (Algebra.GrothendieckAddGroup.hasUniqueDiv_iff (M := M)).mpr inferInstance
  let P₀ : AddSubmonoid (Algebra.GrothendieckAddGroup M) :=
    AddMonoidHom.mrange (Algebra.GrothendieckAddGroup.of (M := M))
  have hP₀ : P₀.IsPointed := by
    rintro _ ⟨a, rfl⟩ ⟨b, hb⟩
    have hsum : Algebra.GrothendieckAddGroup.of (a + b) = Algebra.GrothendieckAddGroup.of 0 := by
      rw [map_add, map_zero, hb, add_neg_cancel]
    have hab : a + b = 0 := Algebra.GrothendieckAddGroup.of_injective hsum
    have ha : a = 0 := eq_zero_of_add_right hab
    rw [ha, map_zero]
  obtain ⟨C, hP₀C, hCp, hCs⟩ := exists_isPointed_isSpanning_of_le hP₀
  let hlin : LinearOrder (Algebra.GrothendieckAddGroup M) :=
    grothendieckLinearOrderOfCone C hCp hCs
  let _ := hlin
  have hord : IsOrderedAddMonoid (Algebra.GrothendieckAddGroup M) :=
    { add_le_add_left := fun a b hab c ↦ by
        have hab' : b - a ∈ C := hab
        change (b + c) - (a + c) ∈ C
        simpa [add_sub_add_right_eq_sub] using hab' }
  refine ⟨hlin, IsOrderedAddMonoid.toIsOrderedCancelAddMonoid, fun x ↦ ?_⟩
  change Algebra.GrothendieckAddGroup.of x - 0 ∈ C
  rw [sub_zero]
  exact hP₀C ⟨x, rfl⟩

/-- In any linear order on `Algebra.GrothendieckAddGroup M` making all elements of a cancellative
monoid `M` nonnegative, every nonzero element of `M` maps to a strictly positive element. -/
theorem grothendieck_of_pos_of_ne_zero (M : Type*) [AddCommMonoid M] [IsCancelAdd M]
    [LinearOrder (Algebra.GrothendieckAddGroup M)]
    (hnonneg : ∀ y : M, 0 ≤ Algebra.GrothendieckAddGroup.of y) {x : M} (hx : x ≠ 0) :
    0 < Algebra.GrothendieckAddGroup.of x :=
  lt_of_le_of_ne (hnonneg x) fun h0 ↦
    hx (Algebra.GrothendieckAddGroup.of_injective (by simpa [map_zero] using h0.symm))

/-- **Levi's positive total order extension (monoid form)**: every pointed cancellative
torsion-free additive commutative monoid `M` admits a translation-invariant total order in which
`0` is the minimum element (`0 ≤ x` for all `x : M`). -/
theorem exists_linearOrder_of_subsingleton_addUnits (M : Type*) [AddCommMonoid M]
    [IsCancelAdd M] [HasUniqueDiv M] [Subsingleton (AddUnits M)] :
    ∃ (_ : LinearOrder M), IsOrderedCancelAddMonoid M ∧ ∀ x : M, 0 ≤ x := by
  obtain ⟨hlinG, hordG, hnonnegG⟩ :=
    exists_linearOrder_grothendieck_of_subsingleton_addUnits M
  let _ := hlinG
  let _ := hordG
  let hlinM : LinearOrder M := monoidLinearOrderOfGrothendieck M
  let _ := hlinM
  refine ⟨hlinM, Function.Injective.isOrderedCancelAddMonoid
    Algebra.GrothendieckAddGroup.of (fun _ _ ↦ map_add _ _ _)
    (fun {x y} ↦ (monoidLinearOrderOfGrothendieck_le_iff x y).symm), fun x ↦ ?_⟩
  rw [monoidLinearOrderOfGrothendieck_le_iff, map_zero]
  exact hnonnegG x

/-- Intended-domain check: the non-affine pointed cancellative torsion-free monoid
`hfNotFfSubmonoid` admits a positive compatible total order. -/
theorem exists_linearOrder_hfNotFfSubmonoid :
    ∃ (h : LinearOrder hfNotFfSubmonoid),
      @IsOrderedCancelAddMonoid hfNotFfSubmonoid _ h.toPreorder ∧
        ∀ x : hfNotFfSubmonoid, @LE.le hfNotFfSubmonoid h.toLE 0 x := by
  have _ : HasUniqueDiv hfNotFfSubmonoid :=
    Function.Injective.hasUniqueDiv hfNotFfSubmonoid.subtype hfNotFfSubmonoid.subtype_injective
  exact exists_linearOrder_of_subsingleton_addUnits hfNotFfSubmonoid

end AddCommMonoid

end LeviPositiveOrder

/-! ### Separating Witnesses Between Atomic, Idf, and Finite Factorization -/

section SeparatingWitnesses

open _root_.AddCommMonoid

/-- The cancellative pointed monoid `ℚ≥0` is an idf-monoid (vacuously, since it is
antimatter). -/
instance NNRat.instIsIdfAddMonoid : IsIdfAddMonoid ℚ≥0 :=
  inferInstance

/-- `ℚ≥0` is not a finite factorization monoid (since it is not atomic), showing that an idf
cancellative monoid need not be an FFM. -/
theorem NNRat.not_isFiniteFactorizationAddMonoid : ¬ IsFiniteFactorizationAddMonoid ℚ≥0 :=
  fun h ↦ PaperLib.NNRat.not_isAtomicAddMonoid h.toIsAtomicAddMonoid

namespace AddCommMonoid

/-- The half-factorial (hence atomic) cancellative pointed monoid `hfNotFfSubmonoid` is not an
idf-monoid (for instance, every `(1, k)` with `k : ℤ` is an atom dividing `(2, 0)`), showing that
an atomic cancellative monoid need not be idf. -/
theorem not_isIdfAddMonoid_hfNotFfSubmonoid : ¬ IsIdfAddMonoid hfNotFfSubmonoid := by
  intro hidf
  have hat : IsAtomicAddMonoid hfNotFfSubmonoid :=
    isHalfFactorialAddMonoid_hfNotFfSubmonoid.toIsAtomicAddMonoid
  exact not_isFiniteFactorizationAddMonoid_hfNotFfSubmonoid
    ((isFiniteFactorizationAddMonoid_iff_isAtomic_and_isIdf hfNotFfSubmonoid).mpr ⟨hat, hidf⟩)

end AddCommMonoid

end SeparatingWitnesses
