/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Semiring.CommWordUniversal

/-!
# Equational Completeness for Commutative Additively Idempotent Semirings

This module equips `PowerSemigroup S`, `Set S`, and `FinPowerSemigroup S` with explicit
union-and-pointwise-product `AddIdempSemiring` structures, constructs the free commutative
additively idempotent semiring `NonemptyFinCommLang α` of nonempty finite sets of commutative
words, and proves equational completeness for both commutative additively idempotent semirings and
power semigroups of commutative semigroups under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Subset additively idempotent semirings**: `powerSemigroupUnion`, `finPowerSemigroupUnion`,
   `powerSemigroupAddIdempSemiring`, `setAddIdempSemiring`, `finPowerSemigroupAddIdempSemiring`,
   natural order characterizations, and finite-sum union formulas.
2. **Free commutative additively idempotent semiring and term support**: `mulCommFinset`,
   `NonemptyFinCommLang α`, and `commWordSupport`.
3. **Multiset-identity completeness and separation**:
   `commWord_realize_eq_finsetSum_commWordSupport`,
   `satisfiesEquation_iff_commWordSupport_eq_of_comm`,
   `powerSemigroup_satisfiesEquation_iff_commWordSupport_eq`, and
   `not_powerSemigroup_freeSemigroup_satisfiesEquation_mul_comm`.

## Main definitions

* `PaperLib.Algebra.Semiring.powerSemigroupUnion`,
  `PaperLib.Algebra.Semiring.finPowerSemigroupUnion`,
  `PaperLib.Algebra.Semiring.powerSemigroupAddIdempSemiring`,
  `PaperLib.Algebra.Semiring.setAddIdempSemiring`,
  `PaperLib.Algebra.Semiring.finPowerSemigroupAddIdempSemiring`.
* `PaperLib.Algebra.Semiring.mulCommFinset`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.toFinset`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.mk`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.single`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.singleWord`,
  `PaperLib.Algebra.Semiring.commWordSupport`,
  `PaperLib.Algebra.Semiring.commSemigroupOfAddIdemp`.

## Main results

* `PaperLib.Algebra.Semiring.powerSemigroupUnion_def`,
  `PaperLib.Algebra.Semiring.coe_powerSemigroupUnion`,
  `PaperLib.Algebra.Semiring.mem_powerSemigroupUnion`,
  `PaperLib.Algebra.Semiring.powerSemigroupUnion_comm`,
  `PaperLib.Algebra.Semiring.powerSemigroupUnion_assoc`,
  `PaperLib.Algebra.Semiring.powerSemigroupUnion_self`,
  `PaperLib.Algebra.Semiring.powerSemigroupUnion_eq_right_iff`,
  `PaperLib.Algebra.Semiring.powerSemigroup_mul_union_left`,
  `PaperLib.Algebra.Semiring.powerSemigroup_mul_union_right`,
  `PaperLib.Algebra.Semiring.finPowerSemigroupUnion_def`,
  `PaperLib.Algebra.Semiring.coe_finPowerSemigroupUnion`,
  `PaperLib.Algebra.Semiring.mem_finPowerSemigroupUnion`,
  `PaperLib.Algebra.Semiring.powerSemigroup_natLE_iff`,
  `PaperLib.Algebra.Semiring.set_natLE_iff`,
  `PaperLib.Algebra.Semiring.finPowerSemigroup_natLE_iff`,
  `PaperLib.Algebra.Semiring.set_finsetSum_eq_sup'`,
  `PaperLib.Algebra.Semiring.set_finsetSum_biUnion`,
  `PaperLib.Algebra.Semiring.set_finsetSum_eq_biUnion`,
  `PaperLib.Algebra.Semiring.coe_powerSemigroup_finsetSum`,
  `PaperLib.Algebra.Semiring.mem_powerSemigroup_finsetSum`,
  `PaperLib.Algebra.Semiring.coe_finPowerSemigroup_finsetSum`,
  `PaperLib.Algebra.Semiring.mem_finPowerSemigroup_finsetSum`.
* `PaperLib.Algebra.Semiring.mulCommFinset_def`,
  `PaperLib.Algebra.Semiring.mem_mulCommFinset`,
  `PaperLib.Algebra.Semiring.mulCommFinset_nonempty`,
  `PaperLib.Algebra.Semiring.mulCommFinset_assoc`,
  `PaperLib.Algebra.Semiring.mulCommFinset_comm`,
  `PaperLib.Algebra.Semiring.mulCommFinset_union_left`,
  `PaperLib.Algebra.Semiring.mulCommFinset_union_right`,
  `PaperLib.Algebra.Semiring.image_commWordOfFreeSemigroup_mulFinset`.
* `PaperLib.Algebra.Semiring.NonemptyFinCommLang.def_eq`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.nonempty`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.toFinset_mk`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.ext`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.single_def`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.singleWord_def`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.toFinset_single`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.toFinset_singleWord`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.toFinset_add`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.toFinset_mul`,
  `PaperLib.Algebra.Semiring.NonemptyFinCommLang.commWordLift_single`.
* `PaperLib.Algebra.Semiring.commWordSupport_def`,
  `PaperLib.Algebra.Semiring.commWordSupport_var`,
  `PaperLib.Algebra.Semiring.commWordSupport_addTerm`,
  `PaperLib.Algebra.Semiring.commWordSupport_mulTerm`,
  `PaperLib.Algebra.Semiring.commWordSupport_nonempty`,
  `PaperLib.Algebra.Semiring.realize_nonemptyFinCommLang_single`,
  `PaperLib.Algebra.Semiring.commWord_realize_eq_finsetSum_commWordSupport`,
  `PaperLib.Algebra.Semiring.satisfiesEquation_of_commWordSupport_eq`,
  `PaperLib.Algebra.Semiring.powerSemigroup_satisfiesEquation_of_commWordSupport_eq`,
  `PaperLib.Algebra.Semiring.set_satisfiesEquation_of_commWordSupport_eq`,
  `PaperLib.Algebra.Semiring.finPowerSemigroup_satisfiesEquation_of_commWordSupport_eq`,
  `PaperLib.Algebra.Semiring.satisfiesEquation_iff_commWordSupport_eq_of_comm`,
  `PaperLib.Algebra.Semiring.powerSemigroup_satisfiesEquation_iff_commWordSupport_eq`,
  `PaperLib.Algebra.Semiring.not_powerSemigroup_freeSemigroup_satisfiesEquation_mul_comm`.

## References

* J. S. Golan, *Semirings and their Applications* (1999), Kluwer Academic Publishers, Chs. 1, 6,
  and 15, doi:10.1007/978-94-015-9333-5, ISBN 978-0-7923-5786-5.
* M. Kuřil and L. Polák, *On varieties of semilattice-ordered semigroups*, Semigroup Forum **71**
  (2005), 27–48, doi:10.1007/s00233-005-0501-5.

## Tags

additively idempotent semiring, commutative word, power semigroup, equational completeness,
multiset normal form
-/

public section

universe u

open FirstOrder FirstOrder.Language
open scoped Pointwise

namespace PaperLib.Algebra.Semiring

/-! ### 1. Subset Semirings (`AddIdempSemiring` with Union `+` and Pointwise `*`) -/

section SubsetSemirings

/-- Binary union on `PowerSemigroup S`, preserving nonemptiness. -/
@[expose] def powerSemigroupUnion {S : Type*} (X Y : PowerSemigroup S) : PowerSemigroup S :=
  ⟨(X : Set S) ∪ (Y : Set S), X.coe_nonempty.mono Set.subset_union_left⟩

/-- Definitional formula for `powerSemigroupUnion`. -/
theorem powerSemigroupUnion_def {S : Type*} (X Y : PowerSemigroup S) :
    powerSemigroupUnion X Y = ⟨(X : Set S) ∪ (Y : Set S),
      X.coe_nonempty.mono Set.subset_union_left⟩ := rfl

/-- Underlying set of `powerSemigroupUnion X Y`. -/
@[simp, grind =]
theorem coe_powerSemigroupUnion {S : Type*} (X Y : PowerSemigroup S) :
    (powerSemigroupUnion X Y : Set S) = (X : Set S) ∪ (Y : Set S) := rfl

/-- Membership characterization for `powerSemigroupUnion`. -/
@[simp, grind =]
theorem mem_powerSemigroupUnion {S : Type*} {X Y : PowerSemigroup S} {x : S} :
    x ∈ powerSemigroupUnion X Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl

/-- Commutativity of `powerSemigroupUnion`. -/
theorem powerSemigroupUnion_comm {S : Type*} (X Y : PowerSemigroup S) :
    powerSemigroupUnion X Y = powerSemigroupUnion Y X :=
  SetLike.coe_injective (Set.union_comm (X : Set S) (Y : Set S))

/-- Associativity of `powerSemigroupUnion`. -/
theorem powerSemigroupUnion_assoc {S : Type*} (X Y Z : PowerSemigroup S) :
    powerSemigroupUnion (powerSemigroupUnion X Y) Z =
      powerSemigroupUnion X (powerSemigroupUnion Y Z) :=
  SetLike.coe_injective (Set.union_assoc (X : Set S) (Y : Set S) (Z : Set S))

/-- Idempotence of `powerSemigroupUnion`. -/
@[simp]
theorem powerSemigroupUnion_self {S : Type*} (X : PowerSemigroup S) :
    powerSemigroupUnion X X = X :=
  SetLike.coe_injective (Set.union_self (X : Set S))

/-- `powerSemigroupUnion X Y = Y` if and only if `X ≤ Y`. -/
theorem powerSemigroupUnion_eq_right_iff {S : Type*} {X Y : PowerSemigroup S} :
    powerSemigroupUnion X Y = Y ↔ X ≤ Y := by
  rw [← SetLike.coe_set_eq, coe_powerSemigroupUnion, Set.union_eq_right]; rfl

/-- Left distributivity of pointwise multiplication over `powerSemigroupUnion`. -/
theorem powerSemigroup_mul_union_left {S : Type*} [Mul S] (X Y Z : PowerSemigroup S) :
    X * powerSemigroupUnion Y Z = powerSemigroupUnion (X * Y) (X * Z) :=
  SetLike.coe_injective Set.mul_union

/-- Right distributivity of pointwise multiplication over `powerSemigroupUnion`. -/
theorem powerSemigroup_mul_union_right {S : Type*} [Mul S] (X Y Z : PowerSemigroup S) :
    powerSemigroupUnion X Y * Z = powerSemigroupUnion (X * Z) (Y * Z) :=
  SetLike.coe_injective Set.union_mul

/-- Binary union on `FinPowerSemigroup S`, preserving finiteness and nonemptiness. -/
@[expose] def finPowerSemigroupUnion {S : Type*} (X Y : FinPowerSemigroup S) :
    FinPowerSemigroup S :=
  ⟨(X : Set S) ∪ (Y : Set S), X.coe_finite.union Y.coe_finite,
    X.coe_nonempty.mono Set.subset_union_left⟩

/-- Definitional formula for `finPowerSemigroupUnion`. -/
theorem finPowerSemigroupUnion_def {S : Type*} (X Y : FinPowerSemigroup S) :
    finPowerSemigroupUnion X Y = ⟨(X : Set S) ∪ (Y : Set S), X.coe_finite.union Y.coe_finite,
      X.coe_nonempty.mono Set.subset_union_left⟩ := rfl

/-- Underlying set of `finPowerSemigroupUnion X Y`. -/
@[simp, grind =]
theorem coe_finPowerSemigroupUnion {S : Type*} (X Y : FinPowerSemigroup S) :
    (finPowerSemigroupUnion X Y : Set S) = (X : Set S) ∪ (Y : Set S) := rfl

/-- Membership characterization for `finPowerSemigroupUnion`. -/
@[simp, grind =]
theorem mem_finPowerSemigroupUnion {S : Type*} {X Y : FinPowerSemigroup S} {x : S} :
    x ∈ finPowerSemigroupUnion X Y ↔ x ∈ X ∨ x ∈ Y := Iff.rfl

/-- Explicit `AddIdempSemiring` structure on `PowerSemigroup S` with union as `+` and pointwise
multiplication as `*`. -/
@[expose, instance_reducible]
def powerSemigroupAddIdempSemiring (S : Type*) [Semigroup S] :
    AddIdempSemiring (PowerSemigroup S) where
  add := powerSemigroupUnion
  add_assoc := powerSemigroupUnion_assoc
  add_comm := powerSemigroupUnion_comm
  add_self := powerSemigroupUnion_self
  mul := (· * ·)
  mul_assoc := mul_assoc
  left_distrib := powerSemigroup_mul_union_left
  right_distrib := powerSemigroup_mul_union_right

/-- Explicit `AddIdempSemiring` structure on `Set S` with union as `+` and pointwise multiplication
as `*` (kept as an explicit `@[instance_reducible] def` to avoid orphan instances on `Set`). -/
@[expose, instance_reducible]
def setAddIdempSemiring (S : Type*) [Semigroup S] : AddIdempSemiring (Set S) where
  add := (· ∪ ·)
  add_assoc := Set.union_assoc
  add_comm := Set.union_comm
  add_self := Set.union_self
  mul := (· * ·)
  mul_assoc := mul_assoc
  left_distrib _ _ _ := Set.mul_union
  right_distrib _ _ _ := Set.union_mul

/-- Explicit `AddIdempSemiring` structure on `FinPowerSemigroup S` with union as `+` and pointwise
multiplication as `*`. -/
@[expose, instance_reducible]
def finPowerSemigroupAddIdempSemiring (S : Type*) [Semigroup S] :
    AddIdempSemiring (FinPowerSemigroup S) where
  add := finPowerSemigroupUnion
  add_assoc X Y Z := SetLike.coe_injective (Set.union_assoc (X : Set S) Y Z)
  add_comm X Y := SetLike.coe_injective (Set.union_comm (X : Set S) Y)
  add_self X := SetLike.coe_injective (Set.union_self (X : Set S))
  mul := (· * ·)
  mul_assoc := mul_assoc
  left_distrib _ _ _ := SetLike.coe_injective Set.mul_union
  right_distrib _ _ _ := SetLike.coe_injective Set.union_mul

/-- The natural semiring order `natLE` on `powerSemigroupAddIdempSemiring S` coincides with `≤`. -/
theorem powerSemigroup_natLE_iff {S : Type*} [Semigroup S] {X Y : PowerSemigroup S} :
    @AddIdempSemiring.natLE (PowerSemigroup S) (powerSemigroupAddIdempSemiring S) X Y ↔ X ≤ Y :=
  powerSemigroupUnion_eq_right_iff

/-- The natural semiring order `natLE` on `setAddIdempSemiring S` coincides with `⊆`. -/
theorem set_natLE_iff {S : Type*} [Semigroup S] {A B : Set S} :
    @AddIdempSemiring.natLE (Set S) (setAddIdempSemiring S) A B ↔ A ⊆ B :=
  Set.union_eq_right

/-- The natural semiring order `natLE` on `finPowerSemigroupAddIdempSemiring S` coincides with
`≤`. -/
theorem finPowerSemigroup_natLE_iff {S : Type*} [Semigroup S] {X Y : FinPowerSemigroup S} :
    @AddIdempSemiring.natLE (FinPowerSemigroup S) (finPowerSemigroupAddIdempSemiring S) X Y ↔
      X ≤ Y := by
  change finPowerSemigroupUnion X Y = Y ↔ X ≤ Y
  rw [← SetLike.coe_set_eq, coe_finPowerSemigroupUnion, Set.union_eq_right]; rfl

/-- Finite sums in `setAddIdempSemiring S` equal `Finset.sup'` under the set lattice order. -/
theorem set_finsetSum_eq_sup' {ι S : Type*} [Semigroup S] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Set S) :
    @AddIdempSemiring.finsetSum (Set S) (setAddIdempSemiring S) ι s hs f = s.sup' hs f := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    let _ := setAddIdempSemiring S
    rw [AddIdempSemiring.finsetSum_singleton, Finset.sup'_singleton]
  | cons a t ha ht ih =>
    let _ := setAddIdempSemiring S
    have hcongr :
        AddIdempSemiring.finsetSum (Finset.cons a t ha) (Finset.cons_nonempty ha) f =
          AddIdempSemiring.finsetSum (insert a t) (Finset.insert_nonempty a t) f :=
      AddIdempSemiring.finsetSum_congr _ _ (Finset.cons_eq_insert a t ha) fun _ _ ↦ rfl
    rw [hcongr, AddIdempSemiring.finsetSum_insert ht, ih, Finset.sup'_cons]; rfl

/-- Finite sum over a `Finset.biUnion` in `setAddIdempSemiring S` factors as an iterated
`finsetSum`. -/
theorem set_finsetSum_biUnion {ι κ S : Type*} [Semigroup S] [DecidableEq κ]
    {s : Finset ι} (hs : s.Nonempty) {t : ι → Finset κ} (ht : ∀ i, (t i).Nonempty)
    (f : κ → Set S) :
    @AddIdempSemiring.finsetSum (Set S) (setAddIdempSemiring S) κ (s.biUnion t)
      (hs.biUnion fun i _ ↦ ht i) f =
      @AddIdempSemiring.finsetSum (Set S) (setAddIdempSemiring S) ι s hs
        (fun i ↦ @AddIdempSemiring.finsetSum (Set S) (setAddIdempSemiring S) κ (t i)
          (ht i) f) := by
  rw [set_finsetSum_eq_sup', set_finsetSum_eq_sup', Finset.sup'_biUnion (Ht := ht)]
  exact Finset.sup'_congr hs rfl fun i _ ↦ (set_finsetSum_eq_sup' (t i) (ht i) f).symm

private theorem toSet_finsetSum_eq_biUnion {ι R S : Type*} [AddIdempSemiring R]
    (toSet : R → Set S) (hadd : ∀ a b : R, toSet (a + b) = toSet a ∪ toSet b)
    (s : Finset ι) (hs : s.Nonempty) (f : ι → R) :
    toSet (AddIdempSemiring.finsetSum s hs f) = ⋃ i ∈ s, toSet (f i) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a =>
    rw [AddIdempSemiring.finsetSum_singleton]; simp
  | cons a t ha ht ih =>
    have hcongr :
        AddIdempSemiring.finsetSum (Finset.cons a t ha) (Finset.cons_nonempty ha) f =
          AddIdempSemiring.finsetSum (insert a t) (Finset.insert_nonempty a t) f :=
      AddIdempSemiring.finsetSum_congr _ _ (Finset.cons_eq_insert a t ha) fun _ _ ↦ rfl
    rw [hcongr, AddIdempSemiring.finsetSum_insert ht, hadd, ih]
    ext x; simp

/-- Finite sums in `setAddIdempSemiring S` equal the indexed union `⋃ i ∈ s, f i`. -/
theorem set_finsetSum_eq_biUnion {ι S : Type*} [Semigroup S] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Set S) :
    @AddIdempSemiring.finsetSum (Set S) (setAddIdempSemiring S) ι s hs f = ⋃ i ∈ s, f i :=
  @toSet_finsetSum_eq_biUnion ι (Set S) S (setAddIdempSemiring S) id (fun _ _ ↦ rfl) s hs f

/-- Underlying set of a finite sum in `powerSemigroupAddIdempSemiring S`. -/
theorem coe_powerSemigroup_finsetSum {ι S : Type*} [Semigroup S] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PowerSemigroup S) :
    (@AddIdempSemiring.finsetSum (PowerSemigroup S) (powerSemigroupAddIdempSemiring S) ι s hs f :
      Set S) = ⋃ i ∈ s, (f i : Set S) :=
  @toSet_finsetSum_eq_biUnion ι (PowerSemigroup S) S (powerSemigroupAddIdempSemiring S)
    (fun X ↦ (X : Set S)) (fun _ _ ↦ rfl) s hs f

/-- Membership characterization for a finite sum in `powerSemigroupAddIdempSemiring S`. -/
theorem mem_powerSemigroup_finsetSum {ι S : Type*} [Semigroup S] (s : Finset ι) (hs : s.Nonempty)
    (f : ι → PowerSemigroup S) {x : S} :
    x ∈ @AddIdempSemiring.finsetSum (PowerSemigroup S) (powerSemigroupAddIdempSemiring S) ι s hs
      f ↔ ∃ i ∈ s, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_powerSemigroup_finsetSum]
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

/-- Underlying set of a finite sum in `finPowerSemigroupAddIdempSemiring S`. -/
theorem coe_finPowerSemigroup_finsetSum {ι S : Type*} [Semigroup S] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → FinPowerSemigroup S) :
    (@AddIdempSemiring.finsetSum (FinPowerSemigroup S) (finPowerSemigroupAddIdempSemiring S)
      ι s hs f : Set S) = ⋃ i ∈ s, (f i : Set S) :=
  @toSet_finsetSum_eq_biUnion ι (FinPowerSemigroup S) S (finPowerSemigroupAddIdempSemiring S)
    (fun X ↦ (X : Set S)) (fun _ _ ↦ rfl) s hs f

/-- Membership characterization for a finite sum in `finPowerSemigroupAddIdempSemiring S`. -/
theorem mem_finPowerSemigroup_finsetSum {ι S : Type*} [Semigroup S] (s : Finset ι)
    (hs : s.Nonempty) (f : ι → FinPowerSemigroup S) {x : S} :
    x ∈ @AddIdempSemiring.finsetSum (FinPowerSemigroup S) (finPowerSemigroupAddIdempSemiring S)
      ι s hs f ↔ ∃ i ∈ s, x ∈ f i := by
  rw [← SetLike.mem_coe, coe_finPowerSemigroup_finsetSum]
  simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop]

end SubsetSemirings

/-! ### 2. Free Commutative Additively Idempotent Semiring and Multiset-Identity Completeness -/

section FreeCommLang

/-- Pointwise multiplication of two finite sets of commutative words. -/
@[expose] def mulCommFinset {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset (AddIdempSemiring.CommWord α)) :
    Finset (AddIdempSemiring.CommWord α) :=
  s₁.biUnion fun u ↦ s₂.image (u * ·)

/-- Definitional formula for `mulCommFinset`. -/
theorem mulCommFinset_def {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset (AddIdempSemiring.CommWord α)) :
    mulCommFinset s₁ s₂ = s₁.biUnion fun u ↦ s₂.image (u * ·) := rfl

/-- Membership characterization for `mulCommFinset`. -/
@[grind =]
theorem mem_mulCommFinset {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset (AddIdempSemiring.CommWord α)} {w : AddIdempSemiring.CommWord α} :
    w ∈ mulCommFinset s₁ s₂ ↔ ∃ u ∈ s₁, ∃ v ∈ s₂, u * v = w := by
  simp [mulCommFinset_def]

/-- `mulCommFinset` preserves nonemptiness. -/
theorem mulCommFinset_nonempty {α : Type*} [DecidableEq α]
    {s₁ s₂ : Finset (AddIdempSemiring.CommWord α)} (h₁ : s₁.Nonempty) (h₂ : s₂.Nonempty) :
    (mulCommFinset s₁ s₂).Nonempty :=
  let ⟨u, hu⟩ := h₁; let ⟨v, hv⟩ := h₂; ⟨u * v, mem_mulCommFinset.mpr ⟨u, hu, v, hv, rfl⟩⟩

/-- Associativity of `mulCommFinset`. -/
theorem mulCommFinset_assoc {α : Type*} [DecidableEq α]
    (s₁ s₂ s₃ : Finset (AddIdempSemiring.CommWord α)) :
    mulCommFinset (mulCommFinset s₁ s₂) s₃ = mulCommFinset s₁ (mulCommFinset s₂ s₃) := by
  ext w; simp only [mem_mulCommFinset]; constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, x, hx, rfl⟩
    exact ⟨u, hu, v * x, ⟨v, hv, x, hx, rfl⟩, (mul_assoc u v x).symm⟩
  · rintro ⟨u, hu, _, ⟨v, hv, x, hx, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, x, hx, mul_assoc u v x⟩

/-- Commutativity of `mulCommFinset`. -/
theorem mulCommFinset_comm {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset (AddIdempSemiring.CommWord α)) :
    mulCommFinset s₁ s₂ = mulCommFinset s₂ s₁ := by
  ext w; simp only [mem_mulCommFinset]; constructor
  · rintro ⟨u, hu, v, hv, rfl⟩; exact ⟨v, hv, u, hu, mul_comm v u⟩
  · rintro ⟨v, hv, u, hu, rfl⟩; exact ⟨u, hu, v, hv, mul_comm u v⟩

/-- Right distributivity of `mulCommFinset` over union. -/
theorem mulCommFinset_union_left {α : Type*} [DecidableEq α]
    (s₁ s₂ t : Finset (AddIdempSemiring.CommWord α)) :
    mulCommFinset (s₁ ∪ s₂) t = mulCommFinset s₁ t ∪ mulCommFinset s₂ t := by
  ext w; simp only [mem_mulCommFinset, Finset.mem_union]; constructor
  · rintro ⟨u, hu | hu, v, hv, rfl⟩
    · exact Or.inl ⟨u, hu, v, hv, rfl⟩
    · exact Or.inr ⟨u, hu, v, hv, rfl⟩
  · rintro (⟨u, hu, v, hv, rfl⟩ | ⟨u, hu, v, hv, rfl⟩)
    · exact ⟨u, Or.inl hu, v, hv, rfl⟩
    · exact ⟨u, Or.inr hu, v, hv, rfl⟩

/-- Left distributivity of `mulCommFinset` over union. -/
theorem mulCommFinset_union_right {α : Type*} [DecidableEq α]
    (s t₁ t₂ : Finset (AddIdempSemiring.CommWord α)) :
    mulCommFinset s (t₁ ∪ t₂) = mulCommFinset s t₁ ∪ mulCommFinset s t₂ := by
  rw [mulCommFinset_comm, mulCommFinset_union_left, mulCommFinset_comm t₁ s,
    mulCommFinset_comm t₂ s]

/-- Abelianization sends `AddIdempSemiring.mulFinset` to `mulCommFinset`. -/
theorem image_commWordOfFreeSemigroup_mulFinset {α : Type*} [DecidableEq α]
    (s₁ s₂ : Finset (FreeSemigroup α)) :
    (AddIdempSemiring.mulFinset s₁ s₂).image commWordOfFreeSemigroup =
      mulCommFinset (s₁.image commWordOfFreeSemigroup) (s₂.image commWordOfFreeSemigroup) := by
  ext w; simp only [Finset.mem_image, AddIdempSemiring.mem_mulFinset, mem_mulCommFinset]
  constructor
  · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
    exact ⟨commWordOfFreeSemigroup u, ⟨u, hu, rfl⟩, commWordOfFreeSemigroup v, ⟨v, hv, rfl⟩,
      (map_mul commWordOfFreeSemigroup u v).symm⟩
  · rintro ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨u * v, ⟨u, hu, v, hv, rfl⟩, map_mul commWordOfFreeSemigroup u v⟩

/-- The free commutative additively idempotent semiring of nonempty finite sets of commutative
words over an alphabet `α`. -/
@[expose] def NonemptyFinCommLang (α : Type u) : Type u :=
  {s : Finset (AddIdempSemiring.CommWord α) // s.Nonempty}

namespace NonemptyFinCommLang

/-- Definitional formula for `NonemptyFinCommLang`. -/
theorem def_eq (α : Type u) :
    NonemptyFinCommLang α = {s : Finset (AddIdempSemiring.CommWord α) // s.Nonempty} := rfl

/-- Underlying finite set of commutative words of a `NonemptyFinCommLang`. -/
@[expose] def toFinset {α : Type u} (P : NonemptyFinCommLang α) :
    Finset (AddIdempSemiring.CommWord α) := P.1

/-- Nonemptiness of the underlying finite set of a `NonemptyFinCommLang`. -/
theorem nonempty {α : Type u} (P : NonemptyFinCommLang α) : P.toFinset.Nonempty := P.2

/-- Constructor for `NonemptyFinCommLang`. -/
@[expose] def mk {α : Type u} (s : Finset (AddIdempSemiring.CommWord α)) (hs : s.Nonempty) :
    NonemptyFinCommLang α := ⟨s, hs⟩

/-- Underlying finite set of `NonemptyFinCommLang.mk s hs`. -/
@[simp, grind =]
theorem toFinset_mk {α : Type u} (s : Finset (AddIdempSemiring.CommWord α)) (hs : s.Nonempty) :
    (mk s hs).toFinset = s := rfl

/-- Extensionality for `NonemptyFinCommLang`. -/
@[ext]
theorem ext {α : Type u} {P Q : NonemptyFinCommLang α} (h : P.toFinset = Q.toFinset) : P = Q :=
  Subtype.ext h

/-- Singleton language `{CommWord.of a}` of a single letter `a : α`. -/
@[expose] def single {α : Type u} (a : α) : NonemptyFinCommLang α :=
  mk {AddIdempSemiring.CommWord.of a} (Finset.singleton_nonempty _)

/-- Definitional formula for `NonemptyFinCommLang.single`. -/
theorem single_def {α : Type u} (a : α) :
    single a = mk {AddIdempSemiring.CommWord.of a} (Finset.singleton_nonempty _) := rfl

/-- Singleton language `{u}` of a single commutative word `u`. -/
@[expose] def singleWord {α : Type u} (u : AddIdempSemiring.CommWord α) : NonemptyFinCommLang α :=
  mk {u} (Finset.singleton_nonempty u)

/-- Definitional formula for `NonemptyFinCommLang.singleWord`. -/
theorem singleWord_def {α : Type u} (u : AddIdempSemiring.CommWord α) :
    singleWord u = mk {u} (Finset.singleton_nonempty u) := rfl

/-- Underlying finite set of `NonemptyFinCommLang.single a`. -/
@[simp, grind =]
theorem toFinset_single {α : Type u} (a : α) :
    (single a).toFinset = {AddIdempSemiring.CommWord.of a} := rfl

/-- Underlying finite set of `NonemptyFinCommLang.singleWord u`. -/
@[simp, grind =]
theorem toFinset_singleWord {α : Type u} (u : AddIdempSemiring.CommWord α) :
    (singleWord u).toFinset = {u} := rfl

section Algebra

variable {α : Type u} [DecidableEq α]

/-- `AddIdempSemiring` instance on `NonemptyFinCommLang α` via union and `mulCommFinset`. -/
instance instAddIdempSemiring : AddIdempSemiring (NonemptyFinCommLang α) where
  add P Q := mk (P.toFinset ∪ Q.toFinset) (P.nonempty.mono Finset.subset_union_left)
  mul P Q := mk (mulCommFinset P.toFinset Q.toFinset)
    (mulCommFinset_nonempty P.nonempty Q.nonempty)
  add_assoc _ _ _ := ext (Finset.union_assoc _ _ _)
  add_comm _ _ := ext (Finset.union_comm _ _)
  add_self _ := ext (Finset.union_idempotent _)
  mul_assoc _ _ _ := ext (mulCommFinset_assoc _ _ _)
  left_distrib _ _ _ := ext (mulCommFinset_union_right _ _ _)
  right_distrib _ _ _ := ext (mulCommFinset_union_left _ _ _)

/-- `CommSemigroup` instance on `NonemptyFinCommLang α` sharing the multiplication of
`instAddIdempSemiring`. -/
instance instCommSemigroup : CommSemigroup (NonemptyFinCommLang α) :=
  { instAddIdempSemiring.toSemigroup with
    mul_comm := fun _ _ ↦ ext (mulCommFinset_comm _ _) }

/-- Underlying finite set of a sum in `NonemptyFinCommLang α`. -/
@[simp, grind =]
theorem toFinset_add (P Q : NonemptyFinCommLang α) :
    (P + Q).toFinset = P.toFinset ∪ Q.toFinset := rfl

/-- Underlying finite set of a product in `NonemptyFinCommLang α`. -/
@[simp, grind =]
theorem toFinset_mul (P Q : NonemptyFinCommLang α) :
    (P * Q).toFinset = mulCommFinset P.toFinset Q.toFinset := rfl

/-- `commWordLift single` sends every commutative word `u` to the singleton language `{u}`. -/
@[simp]
theorem commWordLift_single (u : AddIdempSemiring.CommWord α) :
    commWordLift (single (α := α)) u = singleWord u := by
  let h : AddIdempSemiring.CommWord α →ₙ* NonemptyFinCommLang α :=
    { toFun := singleWord
      map_mul' := fun x y ↦ by
        apply ext; ext z
        simp only [toFinset_singleWord, toFinset_mul, mem_mulCommFinset, Finset.mem_singleton,
          exists_eq_left]
        exact eq_comm }
  exact (DFunLike.congr_fun (commWordLift_unique (g := h) (single (α := α)) fun _ ↦ rfl) u).symm

end Algebra

end NonemptyFinCommLang

/-- Commutative word support of an `addIdempSemiring`-term, obtained as the abelianized image of
`FirstOrder.Language.Term.wordSupport`. -/
@[expose] def commWordSupport {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    Finset (AddIdempSemiring.CommWord α) :=
  t.wordSupport.image commWordOfFreeSemigroup

/-- Definitional formula for `commWordSupport`. -/
theorem commWordSupport_def {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    commWordSupport t = t.wordSupport.image commWordOfFreeSemigroup := rfl

/-- `commWordSupport` of a variable term is the singleton `{CommWord.of a}`. -/
@[simp, grind =]
theorem commWordSupport_var {α : Type*} [DecidableEq α] (a : α) :
    commWordSupport (Term.var a : addIdempSemiring.Term α) = {AddIdempSemiring.CommWord.of a} := by
  rw [commWordSupport_def, Term.wordSupport_var, Finset.image_singleton,
    commWordOfFreeSemigroup_of]

/-- `commWordSupport` distributes over term addition as finite set union. -/
@[simp, grind =]
theorem commWordSupport_addTerm {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    commWordSupport (AddIdempSemiring.addTerm t₁ t₂) =
      commWordSupport t₁ ∪ commWordSupport t₂ := by
  rw [commWordSupport_def, Term.wordSupport_addTerm, Finset.image_union,
    ← commWordSupport_def, ← commWordSupport_def]

/-- `commWordSupport` distributes over term multiplication as `mulCommFinset`. -/
@[simp, grind =]
theorem commWordSupport_mulTerm {α : Type*} [DecidableEq α] (t₁ t₂ : addIdempSemiring.Term α) :
    commWordSupport (AddIdempSemiring.mulTerm t₁ t₂) =
      mulCommFinset (commWordSupport t₁) (commWordSupport t₂) := by
  rw [commWordSupport_def, Term.wordSupport_mulTerm, image_commWordOfFreeSemigroup_mulFinset,
    ← commWordSupport_def, ← commWordSupport_def]

/-- The commutative word support of every `addIdempSemiring`-term is nonempty. -/
theorem commWordSupport_nonempty {α : Type*} [DecidableEq α] (t : addIdempSemiring.Term α) :
    (commWordSupport t).Nonempty :=
  t.wordSupport_nonempty.image commWordOfFreeSemigroup

/-- Realizing a term in `NonemptyFinCommLang α` under the canonical letter assignment recovers its
`commWordSupport`. -/
@[simp]
theorem realize_nonemptyFinCommLang_single {α : Type u} [DecidableEq α]
    (t : addIdempSemiring.Term α) :
    (t.realize NonemptyFinCommLang.single).toFinset = commWordSupport t := by
  induction t using AddIdempSemiring.term_ind with
  | var a =>
    simp [FirstOrder.Language.Term.realize, NonemptyFinCommLang.toFinset_single,
      commWordSupport_var]
  | add t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_addTerm, NonemptyFinCommLang.toFinset_add, ih₁, ih₂,
      commWordSupport_addTerm]
  | mul t₁ t₂ ih₁ ih₂ =>
    rw [AddIdempSemiring.realize_mulTerm, NonemptyFinCommLang.toFinset_mul, ih₁, ih₂,
      commWordSupport_mulTerm]

/-- Explicit `CommSemigroup` structure extracted from a multiplicatively commutative
`AddIdempSemiring`, sharing the exact underlying `Semigroup` without diamonds. -/
@[expose, instance_reducible]
def commSemigroupOfAddIdemp {S : Type*} [AddIdempSemiring S]
    (hmul : ∀ x y : S, x * y = y * x) : CommSemigroup S :=
  { ‹AddIdempSemiring S›.toSemigroup with mul_comm := hmul }

/-- In any multiplicatively commutative `AddIdempSemiring`, every term realization equals the
finite sum of `commWordLift v` over its `commWordSupport`. -/
theorem commWord_realize_eq_finsetSum_commWordSupport {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    [DecidableEq α] (hmul : ∀ x y : S, x * y = y * x)
    (t : addIdempSemiring.Term α) (v : α → S) :
    t.realize v =
      AddIdempSemiring.finsetSum (commWordSupport t) (commWordSupport_nonempty t)
        (@commWordLift α S (commSemigroupOfAddIdemp hmul) v) := by
  let _ : CommSemigroup S := commSemigroupOfAddIdemp hmul
  rw [AddIdempSemiring.realize_eq_finsetSum_wordSupport t v]
  let _ := AddIdempSemiring.toSemilatticeSup S
  rw [AddIdempSemiring.finsetSum_def, AddIdempSemiring.finsetSum_def]
  have himg :
      (commWordSupport t).sup' (commWordSupport_nonempty t) (commWordLift v) =
        t.wordSupport.sup' t.wordSupport_nonempty
          (fun w ↦ commWordLift v (commWordOfFreeSemigroup w)) := by
    trans (t.wordSupport.image commWordOfFreeSemigroup).sup'
      (t.wordSupport_nonempty.image commWordOfFreeSemigroup) (commWordLift v)
    · exact Finset.sup'_congr (commWordSupport_nonempty t) (commWordSupport_def t) fun _ _ ↦ rfl
    · exact Finset.sup'_image (t.wordSupport_nonempty.image commWordOfFreeSemigroup)
        (commWordLift v)
  rw [himg]
  exact Finset.sup'_congr t.wordSupport_nonempty rfl fun w _ ↦
    (commWordLift_commWordOfFreeSemigroup v w).symm

/-- Two terms with equal `commWordSupport` satisfy the corresponding equation in every
multiplicatively commutative `AddIdempSemiring`. -/
theorem satisfiesEquation_of_commWordSupport_eq {S α : Type*} [AddIdempSemiring S]
    [addIdempSemiring.Structure S] [AddIdempSemiring.CompatibleAddIdempSemiring S]
    [DecidableEq α] (hmul : ∀ x y : S, x * y = y * x)
    {t₁ t₂ : addIdempSemiring.Term α} (h : commWordSupport t₁ = commWordSupport t₂) :
    SatisfiesEquation S t₁ t₂ := by
  intro v
  rw [commWord_realize_eq_finsetSum_commWordSupport hmul t₁ v,
    commWord_realize_eq_finsetSum_commWordSupport hmul t₂ v]
  exact AddIdempSemiring.finsetSum_congr (commWordSupport_nonempty t₁)
    (commWordSupport_nonempty t₂) h fun _ _ ↦ rfl

/-- Any multiset-equivalent pair of terms holds identically in `PowerSemigroup S` (with union `+`
and pointwise `*`) whenever `S` is a commutative semigroup. -/
theorem powerSemigroup_satisfiesEquation_of_commWordSupport_eq {S α : Type*}
    [CommSemigroup S] [DecidableEq α]
    {t₁ t₂ : addIdempSemiring.Term α} (h : commWordSupport t₁ = commWordSupport t₂) :
    let _ := powerSemigroupAddIdempSemiring S
    SatisfiesEquation (PowerSemigroup S) t₁ t₂ := by
  let _ := powerSemigroupAddIdempSemiring S
  exact satisfiesEquation_of_commWordSupport_eq (fun X Y ↦ mul_comm X Y) h

/-- Any multiset-equivalent pair of terms holds identically in `Set S` (with union `+` and
pointwise `*`) whenever `S` is a commutative semigroup. -/
theorem set_satisfiesEquation_of_commWordSupport_eq {S α : Type*}
    [CommSemigroup S] [DecidableEq α]
    {t₁ t₂ : addIdempSemiring.Term α} (h : commWordSupport t₁ = commWordSupport t₂) :
    let _ := setAddIdempSemiring S
    SatisfiesEquation (Set S) t₁ t₂ := by
  let _ := setAddIdempSemiring S
  exact satisfiesEquation_of_commWordSupport_eq (fun A B ↦ mul_comm A B) h

/-- Any multiset-equivalent pair of terms holds identically in `FinPowerSemigroup S` (with union
`+` and pointwise `*`) whenever `S` is a commutative semigroup. -/
theorem finPowerSemigroup_satisfiesEquation_of_commWordSupport_eq {S α : Type*}
    [CommSemigroup S] [DecidableEq α]
    {t₁ t₂ : addIdempSemiring.Term α} (h : commWordSupport t₁ = commWordSupport t₂) :
    let _ := finPowerSemigroupAddIdempSemiring S
    SatisfiesEquation (FinPowerSemigroup S) t₁ t₂ := by
  let _ := finPowerSemigroupAddIdempSemiring S
  exact satisfiesEquation_of_commWordSupport_eq (fun X Y ↦ mul_comm X Y) h

/-- Completeness for commutative additively idempotent semirings: an equation `t₁ = t₂` holds in
all multiplicatively commutative `AddIdempSemiring`s if and only if
`commWordSupport t₁ = commWordSupport t₂`. -/
theorem satisfiesEquation_iff_commWordSupport_eq_of_comm {α : Type u} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (∀ (S : Type u) [AddIdempSemiring S], (∀ x y : S, x * y = y * x) →
      SatisfiesEquation S t₁ t₂) ↔ commWordSupport t₁ = commWordSupport t₂ := by
  constructor
  · intro hall
    have hfin := congrArg NonemptyFinCommLang.toFinset
      (hall (NonemptyFinCommLang α) (fun x y ↦ mul_comm x y) NonemptyFinCommLang.single)
    simpa only [realize_nonemptyFinCommLang_single] using hfin
  · intro h S _ hmul
    exact satisfiesEquation_of_commWordSupport_eq hmul h

/-- Completeness specialized to power semigroups of commutative semigroups: an equation `t₁ = t₂`
holds in `PowerSemigroup S` for all commutative semigroups `S : Type u` if and only if
`commWordSupport t₁ = commWordSupport t₂`. -/
theorem powerSemigroup_satisfiesEquation_iff_commWordSupport_eq {α : Type u} [DecidableEq α]
    (t₁ t₂ : addIdempSemiring.Term α) :
    (∀ (S : Type u) [CommSemigroup S],
      let _ := powerSemigroupAddIdempSemiring S
      SatisfiesEquation (PowerSemigroup S) t₁ t₂) ↔
      commWordSupport t₁ = commWordSupport t₂ := by
  constructor
  · intro hall
    have hsat := hall (AddIdempSemiring.CommWord α)
    let _ := powerSemigroupAddIdempSemiring (AddIdempSemiring.CommWord α)
    let v : α → PowerSemigroup (AddIdempSemiring.CommWord α) :=
      fun a ↦ PowerSemigroup.singleton (AddIdempSemiring.CommWord.of a)
    have hlift : ∀ w : AddIdempSemiring.CommWord α,
        @commWordLift α (PowerSemigroup (AddIdempSemiring.CommWord α))
          (commSemigroupOfAddIdemp (fun X Y ↦ mul_comm X Y)) v w =
            PowerSemigroup.singleton w := fun w ↦ by
      have h1 := commWordLift_singleton_powerSemigroup
        (AddIdempSemiring.CommWord.of (α := α)) w
      have h2 : commWordLift (AddIdempSemiring.CommWord.of (α := α)) w = w :=
        DFunLike.congr_fun commWordLift_of_eq_id w
      rw [h2] at h1; exact h1
    have hval : ∀ t : addIdempSemiring.Term α,
        ((t.realize v : PowerSemigroup (AddIdempSemiring.CommWord α)) :
          Set (AddIdempSemiring.CommWord α)) =
            (commWordSupport t : Set (AddIdempSemiring.CommWord α)) := by
      intro t
      rw [commWord_realize_eq_finsetSum_commWordSupport (fun X Y ↦ mul_comm X Y) t v,
        coe_powerSemigroup_finsetSum]
      ext u; simp only [Set.mem_iUnion, SetLike.mem_coe]
      constructor
      · rintro ⟨w, hw, hu⟩; rw [hlift w, PowerSemigroup.mem_singleton_iff] at hu; exact hu ▸ hw
      · intro hu; refine ⟨u, hu, ?_⟩; rw [hlift u, PowerSemigroup.mem_singleton_iff]
    have hset : (commWordSupport t₁ : Set (AddIdempSemiring.CommWord α)) =
        (commWordSupport t₂ : Set (AddIdempSemiring.CommWord α)) := by
      rw [← hval t₁, ← hval t₂, hsat v]
    exact Finset.coe_injective hset
  · intro h S _
    exact powerSemigroup_satisfiesEquation_of_commWordSupport_eq h

end FreeCommLang

/-! ### 3. Non-Vacuity and Equational Separation Witnesses -/

section Witnesses

-- Non-vacuity witness: `PowerSemigroup (AddIdempSemiring.CommWord (Fin 2))` is nontrivial and
-- satisfies the commutative idempotent binomial identity
-- `(x + y) * (x + y) = (x * x + x * y) + y * y`.
example :
    let S := AddIdempSemiring.CommWord (Fin 2)
    let _ := powerSemigroupAddIdempSemiring S
    let x : addIdempSemiring.Term (Fin 2) := .var 0
    let y : addIdempSemiring.Term (Fin 2) := .var 1
    let lhs := AddIdempSemiring.mulTerm (AddIdempSemiring.addTerm x y)
      (AddIdempSemiring.addTerm x y)
    let rhs := AddIdempSemiring.addTerm
      (AddIdempSemiring.addTerm (AddIdempSemiring.mulTerm x x) (AddIdempSemiring.mulTerm x y))
      (AddIdempSemiring.mulTerm y y)
    Nontrivial (PowerSemigroup S) ∧ SatisfiesEquation (PowerSemigroup S) lhs rhs := by
  let S := AddIdempSemiring.CommWord (Fin 2)
  have hnt : Nontrivial S :=
    ⟨⟨AddIdempSemiring.CommWord.of 0, AddIdempSemiring.CommWord.of 1,
      fun h ↦ by cases AddIdempSemiring.CommWord.of_inj.mp h⟩⟩
  refine ⟨inferInstance, ?_⟩
  apply powerSemigroup_satisfiesEquation_of_commWordSupport_eq
  ext u
  simp only [commWordSupport_mulTerm, commWordSupport_addTerm, commWordSupport_var,
    mem_mulCommFinset, Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨a, rfl | rfl, b, rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl ⟨_, rfl, _, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨_, rfl, _, rfl, rfl⟩)
    · exact Or.inl (Or.inr ⟨_, rfl, _, rfl, mul_comm _ _⟩)
    · exact Or.inr ⟨_, rfl, _, rfl, rfl⟩
  · rintro ((⟨_, rfl, _, rfl, rfl⟩ | ⟨_, rfl, _, rfl, rfl⟩) | ⟨_, rfl, _, rfl, rfl⟩)
    · exact ⟨_, Or.inl rfl, _, Or.inl rfl, rfl⟩
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, rfl⟩
    · exact ⟨_, Or.inr rfl, _, Or.inr rfl, rfl⟩

/-- Separation witness: the non-abelian power semigroup `PowerSemigroup (FreeSemigroup (Fin 2))`
does not satisfy multiplicative commutativity `x * y = y * x`. -/
theorem not_powerSemigroup_freeSemigroup_satisfiesEquation_mul_comm :
    let _ := powerSemigroupAddIdempSemiring (FreeSemigroup (Fin 2))
    ¬ SatisfiesEquation (PowerSemigroup (FreeSemigroup (Fin 2)))
        (AddIdempSemiring.mulTerm (.var (0 : Fin 2)) (.var 1))
        (AddIdempSemiring.mulTerm (.var (1 : Fin 2)) (.var 0)) := by
  dsimp only
  let _ := powerSemigroupAddIdempSemiring (FreeSemigroup (Fin 2))
  intro hsat
  let v : Fin 2 → PowerSemigroup (FreeSemigroup (Fin 2)) :=
    fun i ↦ PowerSemigroup.singleton (FreeSemigroup.of i)
  have hreal := hsat v
  rw [AddIdempSemiring.realize_mulTerm, AddIdempSemiring.realize_mulTerm] at hreal
  change PowerSemigroup.singleton (FreeSemigroup.of (0 : Fin 2)) *
      PowerSemigroup.singleton (FreeSemigroup.of (1 : Fin 2)) =
    PowerSemigroup.singleton (FreeSemigroup.of (1 : Fin 2)) *
      PowerSemigroup.singleton (FreeSemigroup.of (0 : Fin 2)) at hreal
  rw [PowerSemigroup.singleton_mul_singleton, PowerSemigroup.singleton_mul_singleton,
    PowerSemigroup.singleton_inj] at hreal
  have hhead := congrArg FreeSemigroup.head hreal
  simp at hhead

end Witnesses

end PaperLib.Algebra.Semiring
