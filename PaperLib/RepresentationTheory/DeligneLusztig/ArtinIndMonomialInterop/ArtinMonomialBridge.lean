module

public import PaperLib.RepresentationTheory.Induction.Monomial
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic
public import TauCeti.RepresentationTheory.Induction.Artin.Corollary
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Adjunction
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter

import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Simple
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RepresentationTheory.FDRep
import Mathlib.RepresentationTheory.Induced
import Mathlib.RepresentationTheory.Invariants
import Mathlib.RepresentationTheory.Rep.Basic
import Mathlib.RepresentationTheory.Rep.Res
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.NormNum
import TauCeti.GroupTheory.DoubleCoset.Finite
import TauCeti.GroupTheory.Index.Basic
import TauCeti.GroupTheory.Perm.FinThree.Basic
import TauCeti.RepresentationTheory.Dual
import TauCeti.RepresentationTheory.FDRep.Basic
import TauCeti.RepresentationTheory.FDRep.Invariants
import Mathlib.Algebra.Ring.Int.Units
import Mathlib.GroupTheory.Perm.Cycle.Type
import TauCeti.RepresentationTheory.Induction.Character
import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Induction.IndexTwo
import TauCeti.RepresentationTheory.Induction.LinearCharacter
import TauCeti.RepresentationTheory.Induction.Mackey.LinearCharacter
import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
import TauCeti.RepresentationTheory.Induction.Mackey.SymmetricThree.Basic
import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.LinearCharacter.Basic

/-!
# Artin Cyclic Character Sums, Frobenius–Mackey Adjunctions, and Monomial Induction

This module bridges Artin's cyclic character-sum invariant `FDRep.subgroupCharacterSum` and
Frobenius–Mackey adjunctions for finite-dimensional representations (`FDRep.resIndFDRepHomEquiv`,
`FDRep.indResFDRepHomEquiv`) with the theory of monomial representations, kernel normal cores,
and coinduced carriers (`FDRep.IsMonomial`, `FDRep.indFDRepEquivCoind`).

## Main declarations

* `subgroupCharacterSum_indFDRep_invariants`: for `[Field k] [Group G] [Finite G]` with
  `[Invertible (Nat.card G : k)]`, `(TauCeti.indFDRep A).subgroupCharacterSum ⊤` equals
  `(Nat.card G : k) * Module.finrank k (Representation.invariants A.ρ)`.
* `subgroupCharacterSum_indFDRep_mackey_invariants` and
  `subgroupCharacterSum_indFDRep_ofLinearCharacter_mackey`: Mackey double-coset decompositions of
  character sums over finite subgroups `C ≤ G` (division-free for linear characters).
* `coindIntertwiningEquivOfResHom`, `coindIntertwiningEquivOfIndHom`, and
  `indFDRepEquivCoind_frobeniusHom_compat`: Frobenius–coinduction compatibility in `FDRep` via
  `FDRep.resIndFDRepHomEquiv` and `FDRep.indFDRepEquivCoind`, accompanied by exact pointwise
  `Rep`-level evaluation laws (`rep_indCoindIso_resIndAdjunction_homEquiv_apply` and friends).
* `ker_ind_normalCore_linearChar_simp`, `isNormal_map_of_isCyclic_of_normal`, and
  `simple_and_injective_indFDRep_ofLinearCharacter_of_isCyclic_normal_iff`: normal-core kernel
  formulas and faithfulness-plus-irreducibility criteria for monomial induced representations.
* `nonempty_iso_indFDRep_of_mackey_invariants_eq_cyclic`,
  `nonempty_iso_indFDRep_ofLinearCharacter_iff_cyclic_count`, and
  `isMonomial_congr_of_subgroupCharacterSum_eq_cyclic`: rational cyclic-character determination
  and transfer of monomiality and kernels over `ℚ`.
* `s3_rational_monomial_artin_witness` and `frobenius_coind_compat_dihedral_witness`: concrete
  non-vacuity and sharpness witnesses on `Equiv.Perm (Fin 3)` and `DihedralGroup 4`.

## Formalization notes

 All results are verified under standard Lean axioms.
-/

public section

namespace RepresentationTheory.ArtinTopRepUqDualInterop

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v w

/-! ### Section 1: Frobenius–Mackey Adjunctions, Invariant Equivalences & Artin Character Sums -/

section SectionOne

/-- Restricting the one-dimensional trivial representation of `G` to any subgroup `S ≤ G` gives
the one-dimensional trivial representation of `S` on the nose. -/
theorem resFDRep_of_trivial {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G) :
    Subgroup.resFDRep S (FDRep.of (Representation.trivial k G k)) =
      FDRep.of (Representation.trivial k S k) :=
  rfl

/-- Over any commutative ring, the space of intertwiners from the one-dimensional trivial
representation into `W : FDRep k G` has the same dimension as `Representation.invariants W.ρ`. -/
theorem finrank_hom_trivial_eq_finrank_invariants
    {k : Type u} {G : Type v} [CommRing k] [Group G] (W : FDRep k G) :
    Module.finrank k (FDRep.of (Representation.trivial k G k) ⟶ W) =
      Module.finrank k (Representation.invariants W.ρ) :=
  ((FDRep.forget₂HomLinearEquiv (FDRep.of (Representation.trivial k G k)) W).symm.trans
    (Rep.trivialHomEquivInvariants ((forget₂ (FDRep k G) (Rep k G)).obj W))).finrank_eq

/-- Canonical intertwiner `FDRep.of (Representation.trivial k G k) ⟶ W` sending `1 : k` to an
invariant vector `v : Representation.invariants W.ρ`. -/
noncomputable def trivialHomOfInvariant
    {k : Type u} {G : Type v} [CommRing k] [Group G] (W : FDRep k G)
    (v : Representation.invariants W.ρ) :
    FDRep.of (Representation.trivial k G k) ⟶ W :=
  { hom := FGModuleCat.ofHom (LinearMap.toSpanSingleton k W (v : W))
    comm := fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun r ↦ by
      have hinv : W.ρ g (v : W) = (v : W) :=
        (Representation.mem_invariants W.ρ (v : W)).mp v.2 g
      change LinearMap.toSpanSingleton k W (v : W)
          ((Representation.trivial k G k) g r) =
        W.ρ g (LinearMap.toSpanSingleton k W (v : W) r)
      simp [hinv] }

/-- Evaluation of `trivialHomOfInvariant W v` at `1 : k` equals `(v : W)`. -/
@[simp]
theorem trivialHomOfInvariant_apply_one
    {k : Type u} {G : Type v} [CommRing k] [Group G] (W : FDRep k G)
    (v : Representation.invariants W.ρ) :
    (trivialHomOfInvariant W v).hom.hom.hom (1 : k) = (v : W) := by
  change LinearMap.toSpanSingleton k W (v : W) (1 : k) = (v : W)
  simp

/-- Explicit `k`-linear equivalence between the invariant subspaces of `A : FDRep k S` and
`TauCeti.indFDRep A`, assembled from `FDRep.resIndFDRepHomEquiv` and
`Rep.trivialHomEquivInvariants`. -/
noncomputable def invariantsIndFDRepEquiv
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) :
    Representation.invariants A.ρ ≃ₗ[k]
      Representation.invariants (TauCeti.indFDRep A).ρ :=
  let e1 : Representation.invariants A.ρ ≃ₗ[k]
      (Subgroup.resFDRep S (FDRep.of (Representation.trivial k G k)) ⟶ A) :=
    (Rep.trivialHomEquivInvariants ((forget₂ (FDRep k S) (Rep k S)).obj A)).symm.trans
      (FDRep.forget₂HomLinearEquiv (FDRep.of (Representation.trivial k S k)) A)
  let e2 : (Subgroup.resFDRep S (FDRep.of (Representation.trivial k G k)) ⟶ A) ≃ₗ[k]
      (FDRep.of (Representation.trivial k G k) ⟶ TauCeti.indFDRep A) :=
    FDRep.resIndFDRepHomEquiv A (FDRep.of (Representation.trivial k G k))
  let e3 : (FDRep.of (Representation.trivial k G k) ⟶ TauCeti.indFDRep A) ≃ₗ[k]
      Representation.invariants (TauCeti.indFDRep A).ρ :=
    (FDRep.forget₂HomLinearEquiv _ (TauCeti.indFDRep A)).symm.trans
      (Rep.trivialHomEquivInvariants ((forget₂ (FDRep k G) (Rep k G)).obj (TauCeti.indFDRep A)))
  (e1.trans e2).trans e3

/-- Evaluation of `invariantsIndFDRepEquiv A v` via Frobenius reciprocity applied to
`trivialHomOfInvariant A v`. -/
@[simp]
theorem coe_invariantsIndFDRepEquiv_apply
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (v : Representation.invariants A.ρ) :
    ((invariantsIndFDRepEquiv A v : TauCeti.indFDRep A)) =
      (FDRep.resIndFDRepHomEquiv A (FDRep.of (Representation.trivial k G k))
        (trivialHomOfInvariant A v)).hom.hom.hom (1 : k) := by
  have heq :
      FDRep.forget₂HomLinearEquiv (FDRep.of (Representation.trivial k S k)) A
        ((Rep.trivialHomEquivInvariants ((forget₂ (FDRep k S) (Rep k S)).obj A)).symm v) =
        trivialHomOfInvariant A v := by
    apply (FDRep.forget₂HomLinearEquiv (FDRep.of (Representation.trivial k S k)) A).symm.injective
    erw [LinearEquiv.symm_apply_apply]
    apply (Rep.trivialHomEquivInvariants ((forget₂ (FDRep k S) (Rep k S)).obj A)).injective
    erw [LinearEquiv.apply_symm_apply]
    ext
    erw [Rep.coe_trivialHomEquivInvariants_apply]
    change (v : A) = (trivialHomOfInvariant A v).hom.hom.hom (1 : k)
    rw [trivialHomOfInvariant_apply_one]
  refine (Rep.coe_trivialHomEquivInvariants_apply _ _).trans ?_
  exact congrArg (fun f ↦ (FDRep.resIndFDRepHomEquiv A
    (FDRep.of (Representation.trivial k G k)) f).hom.hom.hom (1 : k)) heq

/-- Evaluation of `(invariantsIndFDRepEquiv A).symm w` via the inverse reciprocity map applied to
`trivialHomOfInvariant (TauCeti.indFDRep A) w`. -/
@[simp]
theorem coe_invariantsIndFDRepEquiv_symm_apply
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (w : Representation.invariants (TauCeti.indFDRep A).ρ) :
    (((invariantsIndFDRepEquiv A).symm w : A)) =
      ((FDRep.resIndFDRepHomEquiv A (FDRep.of (Representation.trivial k G k))).symm
        (trivialHomOfInvariant (TauCeti.indFDRep A) w)).hom.hom.hom (1 : k) := by
  have heq :
      FDRep.forget₂HomLinearEquiv (FDRep.of (Representation.trivial k G k)) (TauCeti.indFDRep A)
        ((Rep.trivialHomEquivInvariants
          ((forget₂ (FDRep k G) (Rep k G)).obj (TauCeti.indFDRep A))).symm w) =
        trivialHomOfInvariant (TauCeti.indFDRep A) w := by
    apply (FDRep.forget₂HomLinearEquiv _ (TauCeti.indFDRep A)).symm.injective
    erw [LinearEquiv.symm_apply_apply]
    apply (Rep.trivialHomEquivInvariants _).injective
    erw [LinearEquiv.apply_symm_apply]
    ext
    erw [Rep.coe_trivialHomEquivInvariants_apply]
    change (w : TauCeti.indFDRep A) =
      (trivialHomOfInvariant (TauCeti.indFDRep A) w).hom.hom.hom (1 : k)
    rw [trivialHomOfInvariant_apply_one]
  refine (Rep.coe_trivialHomEquivInvariants_apply _ _).trans ?_
  exact congrArg (fun f ↦ ((FDRep.resIndFDRepHomEquiv A
    (FDRep.of (Representation.trivial k G k))).symm f).hom.hom.hom (1 : k)) heq

/-- Dimension invariance of `S`-invariants under finite-index induction, via
`invariantsIndFDRepEquiv`. -/
theorem finrank_invariants_indFDRep_eq
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) :
    Module.finrank k (Representation.invariants (TauCeti.indFDRep A).ρ) =
      Module.finrank k (Representation.invariants A.ρ) :=
  (invariantsIndFDRepEquiv A).symm.finrank_eq

/-- Character sum over a finite subgroup `C ≤ G` expressed as `|C|` times the dimension of the
intertwining space from the trivial `C`-representation into `Res_C X`. -/
theorem subgroupCharacterSum_eq_card_mul_finrank_hom_trivial
    {k : Type u} {G : Type v} [Field k] [Group G] (X : FDRep k G) (C : Subgroup G)
    [Finite C] [Invertible (Nat.card C : k)] :
    X.subgroupCharacterSum C =
      (Nat.card C : k) *
        Module.finrank k (FDRep.of (Representation.trivial k C k) ⟶ Subgroup.resFDRep C X) := by
  rw [FDRep.subgroupCharacterSum_eq_card_mul_finrank_invariants,
    finrank_hom_trivial_eq_finrank_invariants]

/-- Character sum of `TauCeti.indFDRep A` over the full group `⊤ : Subgroup G` in terms of the
invariant dimension of `A`. -/
theorem subgroupCharacterSum_indFDRep_invariants
    {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]
    [Invertible (Nat.card G : k)] {S : Subgroup G} (A : FDRep k S) :
    (TauCeti.indFDRep A).subgroupCharacterSum ⊤ =
      (Nat.card G : k) * Module.finrank k (Representation.invariants A.ρ) := by
  have hinv : Invertible (Nat.card (⊤ : Subgroup G) : k) := by
    rw [Subgroup.card_top]
    exact inferInstance
  have hsum := @FDRep.subgroupCharacterSum_eq_card_mul_finrank_invariants k G _ _
    (TauCeti.indFDRep A) ⊤ _ hinv
  have hsurj : Function.Surjective (⊤ : Subgroup G).subtype := fun g ↦ ⟨⟨g, trivial⟩, rfl⟩
  have hinv_eq :
      Representation.invariants (Subgroup.resFDRep (⊤ : Subgroup G) (TauCeti.indFDRep A)).ρ =
        Representation.invariants (TauCeti.indFDRep A).ρ :=
    Representation.invariants_comp_of_surjective (TauCeti.indFDRep A).ρ
      (⊤ : Subgroup G).subtype hsurj
  have hfin :
      Module.finrank k
          (Representation.invariants (Subgroup.resFDRep (⊤ : Subgroup G) (TauCeti.indFDRep A)).ρ) =
        Module.finrank k (Representation.invariants (TauCeti.indFDRep A).ρ) :=
    congrArg (fun M : Submodule k (TauCeti.indFDRep A) ↦ Module.finrank k M) hinv_eq
  rw [hsum, Subgroup.card_top, hfin, finrank_invariants_indFDRep_eq]

/-- Character sum of `TauCeti.indFDRep A` over an arbitrary finite subgroup `C ≤ G` expressed via
the intertwining space from the trivial `C`-representation into `Res_C (Ind_S^G A)`. -/
theorem subgroupCharacterSum_indFDRep_eq_card_mul_finrank_hom
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (C : Subgroup G) [Finite C] [Invertible (Nat.card C : k)] :
    (TauCeti.indFDRep A).subgroupCharacterSum C =
      (Nat.card C : k) *
        Module.finrank k (FDRep.of (Representation.trivial k C k) ⟶
          Subgroup.resFDRep C (TauCeti.indFDRep A)) :=
  subgroupCharacterSum_eq_card_mul_finrank_hom_trivial (TauCeti.indFDRep A) C

/-- Helper equating `Finset.univ` sums taken with respect to any two `Fintype` instances on `α`. -/
private theorem sum_fintype_congr {α M : Type*} [AddCommMonoid M]
    (inst₁ inst₂ : Fintype α) (f : α → M) :
    @Finset.sum α M _ (@Finset.univ α inst₁) f =
      @Finset.sum α M _ (@Finset.univ α inst₂) f := by
  cases Subsingleton.elim inst₁ inst₂
  rfl

/-- Character sum of `Res_C (Ind_S^G A)` decomposed over Mackey summands when `k` and `G` share a
universe, directly consuming `TauCeti.character_resFDRep_indFDRep_mackey`. -/
theorem subgroupCharacterSum_indFDRep_eq_sum_mackeySummand
    {k G : Type u} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (C : Subgroup G) [Finite C]
    [Fintype (DoubleCoset.Quotient (C : Set G) (S : Set G))] :
    (TauCeti.indFDRep A).subgroupCharacterSum C =
      ∑ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
        (TauCeti.mackeySummand (K := C) D.out A).subgroupCharacterSum ⊤ := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (⊤ : Subgroup C) := Fintype.ofFinite _
  rw [FDRep.subgroupCharacterSum_eq_sum]
  have hchar : ∀ c : C,
      (TauCeti.indFDRep A).character (c : G) =
        ∑ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
          (TauCeti.mackeySummand (K := C) D.out A).character c := by
    intro c
    have hm := TauCeti.character_resFDRep_indFDRep_mackey (H := S) (K := C) A c
    rw [FDRep.character_actionRes] at hm
    exact hm.trans (sum_fintype_congr _ _ _)
  simp_rw [hchar]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [FDRep.subgroupCharacterSum_eq_sum]
  exact (Fintype.sum_equiv (Subgroup.topEquiv : (⊤ : Subgroup C) ≃* C).toEquiv _ _
    fun _ ↦ rfl).symm

/-- Mackey double-coset invariant-dimension formula for
`(TauCeti.indFDRep A).subgroupCharacterSum C` over an arbitrary finite subgroup `C ≤ G`
(with `|C|` invertible in `k`), across independent universes `k : Type u` and `G : Type v`. -/
theorem subgroupCharacterSum_indFDRep_mackey_invariants
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (C : Subgroup G) [Finite C] [Invertible (Nat.card C : k)]
    [Fintype (DoubleCoset.Quotient (C : Set G) (S : Set G))] :
    (TauCeti.indFDRep A).subgroupCharacterSum C =
      (Nat.card C : k) *
        ∑ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
          (Module.finrank k (Representation.invariants
            (show FDRep k ((TauCeti.mackeySubgroup D.out S C).subgroupOf C) from
              (Action.res (FGModuleCat k) (TauCeti.mackeyToH D.out S C)).obj A).ρ) : k) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  have hchar : ∀ c : C,
      (TauCeti.indFDRep A).character (c : G) =
        ∑ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
          Subgroup.indClassFun ((TauCeti.mackeySubgroup D.out S C).subgroupOf C)
            (TauCeti.mackeyClassFun D.out S C A.character) c := by
    intro c
    rw [← Subgroup.indClassFun_ofFDRep_character S A]
    exact (S.indClassFun_mackey (K := C) (ClassFunction.mem_iff.mpr A.char_conj) c).trans
      (sum_fintype_congr _ _ _)
  rw [FDRep.subgroupCharacterSum_eq_sum]
  simp_rw [hchar]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  let AD : FDRep k ((TauCeti.mackeySubgroup D.out S C).subgroupOf C) :=
    (Action.res (FGModuleCat k) (TauCeti.mackeyToH D.out S C)).obj A
  have hMackeyFin : ((TauCeti.mackeySubgroup D.out S C).subgroupOf C).FiniteIndex :=
    inferInstance
  have hmack : ∀ c : C,
      Subgroup.indClassFun ((TauCeti.mackeySubgroup D.out S C).subgroupOf C)
        (TauCeti.mackeyClassFun D.out S C A.character) c =
        (TauCeti.indFDRep AD).character c := by
    intro c
    rw [← Subgroup.indClassFun_ofFDRep_character _ AD]
    congr 1
    funext y
    rw [TauCeti.mackeyClassFun_apply]
    dsimp only [AD]
    exact (FDRep.character_actionRes A (TauCeti.mackeyToH D.out S C) y).symm
  simp_rw [hmack]
  have htop : (∑ c : C, (TauCeti.indFDRep AD).character c) =
      (TauCeti.indFDRep AD).subgroupCharacterSum ⊤ := by
    let _ : Fintype (⊤ : Subgroup C) := Fintype.ofFinite _
    rw [FDRep.subgroupCharacterSum_eq_sum]
    exact (Fintype.sum_equiv (Subgroup.topEquiv : (⊤ : Subgroup C) ≃* C).toEquiv _ _
      fun _ ↦ rfl).symm
  rw [htop, subgroupCharacterSum_indFDRep_invariants AD]

/-- Helper identifying the `finsum` form of the Mackey invariant sum with the `Fintype` sum. -/
private theorem finsum_mackey_invariants_eq_sum
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G}
    (A : FDRep k S) (C : Subgroup G) [Fintype (DoubleCoset.Quotient (C : Set G) (S : Set G))] :
    (∑ᶠ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
      Module.finrank k (Representation.invariants
        (show FDRep k ((TauCeti.mackeySubgroup D.out S C).subgroupOf C) from
          (Action.res (FGModuleCat k) (TauCeti.mackeyToH D.out S C)).obj A).ρ)) =
      ∑ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
        Module.finrank k (Representation.invariants
          (show FDRep k ((TauCeti.mackeySubgroup D.out S C).subgroupOf C) from
            (Action.res (FGModuleCat k) (TauCeti.mackeyToH D.out S C)).obj A).ρ) :=
  finsum_eq_sum_of_fintype _

/-- Division-free evaluation of `(FDRep.ofLinearCharacter χ).subgroupCharacterSum C` over any
field `k` (no `Invertible (Nat.card C : k)` assumption). -/
theorem subgroupCharacterSum_ofLinearCharacter_eq
    {k : Type u} {G : Type v} [Field k] [Group G] (χ : G →* kˣ) (C : Subgroup G) [Finite C]
    [Decidable (C ≤ χ.ker)] :
    (FDRep.ofLinearCharacter (k := k) χ).subgroupCharacterSum C =
      if C ≤ χ.ker then (Nat.card C : k) else 0 := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [FDRep.subgroupCharacterSum_eq_sum]
  simp_rw [FDRep.char_ofLinearCharacter]
  split_ifs with hle
  · have h1 : ∀ c : C, (χ (c : G) : k) = 1 := fun c ↦ by
      have hc : (c : G) ∈ χ.ker := hle c.2
      rw [MonoidHom.mem_ker] at hc
      rw [hc, Units.val_one]
    simp [h1, Nat.card_eq_fintype_card]
  · have hne : ∃ c₀ : C, (χ (c₀ : G) : k) ≠ 1 := by
      by_contra hall
      push Not at hall
      refine hle fun x hx ↦ MonoidHom.mem_ker.mpr (Units.ext ?_)
      simpa using hall ⟨x, hx⟩
    obtain ⟨c₀, hc₀⟩ := hne
    have hshift :
        (χ (c₀ : G) : k) * ∑ c : C, (χ (c : G) : k) = ∑ c : C, (χ (c : G) : k) := by
      rw [Finset.mul_sum]
      calc ∑ c : C, (χ (c₀ : G) : k) * (χ (c : G) : k)
          = ∑ c : C, (χ ((c₀ * c : C) : G) : k) := by
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Subgroup.coe_mul, map_mul, Units.val_mul]
        _ = ∑ c : C, (χ (c : G) : k) :=
              Fintype.sum_equiv (Equiv.mulLeft c₀) _ _ fun _ ↦ rfl
    have hmul : ((χ (c₀ : G) : k) - 1) * ∑ c : C, (χ (c : G) : k) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hc₀)

/-- Division-free evaluation of
`(TauCeti.indFDRep (FDRep.ofLinearCharacter χ)).subgroupCharacterSum ⊤` over any field `k`
and finite group `G`. -/
theorem subgroupCharacterSum_indFDRep_ofLinearCharacter_top
    {k : Type u} {G : Type v} [Field k] [Group G] [Finite G] {S : Subgroup G} (χ : S →* kˣ)
    [Decidable (χ = 1)] :
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).subgroupCharacterSum ⊤ =
      if χ = 1 then (Nat.card G : k) else 0 := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (⊤ : Subgroup G) := Fintype.ofFinite _
  let _ : Fintype (G ⧸ S) := Fintype.ofFinite _
  rw [FDRep.subgroupCharacterSum_eq_sum]
  have htop : (∑ c : (⊤ : Subgroup G),
      (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).character (c : G)) =
      ∑ g : G, (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).character g :=
    Fintype.sum_equiv (Subgroup.topEquiv : (⊤ : Subgroup G) ≃* G).toEquiv _ _ fun _ ↦ rfl
  rw [htop]
  simp_rw [TauCeti.character_indFDRep_sum_quotient]
  rw [Finset.sum_comm]
  have hinner : ∀ t : G ⧸ S,
      (∑ g : G,
        if h : (Quotient.out t)⁻¹ * g * Quotient.out t ∈ S then
          (FDRep.ofLinearCharacter (k := k) χ).character
            ⟨(Quotient.out t)⁻¹ * g * Quotient.out t, h⟩
        else 0) =
        (FDRep.ofLinearCharacter (k := k) χ).subgroupCharacterSum ⊤ := by
    intro t
    let e : G ≃ G := (Equiv.mulRight (Quotient.out t)⁻¹).trans (Equiv.mulLeft (Quotient.out t))
    have hconj (x : G) : (Quotient.out t)⁻¹ * e x * Quotient.out t = x := by
      simp only [e, Equiv.trans_apply, Equiv.coe_mulRight, Equiv.coe_mulLeft]
      group
    let _ : Fintype S := Subtype.fintype (· ∈ (S : Set G))
    calc (∑ g : G,
        if h : (Quotient.out t)⁻¹ * g * Quotient.out t ∈ S then
          (FDRep.ofLinearCharacter (k := k) χ).character
            ⟨(Quotient.out t)⁻¹ * g * Quotient.out t, h⟩
        else 0)
        = ∑ x : G, if h : x ∈ S then (FDRep.ofLinearCharacter (k := k) χ).character ⟨x, h⟩ else 0 :=
            (Fintype.sum_equiv e _ _ fun x ↦ by simp only [hconj x]).symm
      _ = ∑ s : S, (FDRep.ofLinearCharacter (k := k) χ).character s :=
            Finset.sum_congr_set (S : Set G)
              (fun x ↦ if h : x ∈ S then
                (FDRep.ofLinearCharacter (k := k) χ).character ⟨x, h⟩ else 0)
              (fun s : S ↦ (FDRep.ofLinearCharacter (k := k) χ).character s)
              (fun x hx ↦ by simp only [SetLike.mem_coe] at hx; exact dite_eq_left hx)
              (fun x hx ↦ by simp only [SetLike.mem_coe] at hx; exact dite_eq_right hx)
      _ = (FDRep.ofLinearCharacter (k := k) χ).subgroupCharacterSum ⊤ := by
            let _ : Fintype (⊤ : Subgroup S) := Fintype.ofFinite _
            rw [FDRep.subgroupCharacterSum_eq_sum]
            exact (Fintype.sum_equiv (Subgroup.topEquiv : (⊤ : Subgroup S) ≃* S).toEquiv _ _
              fun _ ↦ rfl).symm
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [subgroupCharacterSum_ofLinearCharacter_eq]
  by_cases hχ : χ = 1
  · have htop_le : (⊤ : Subgroup S) ≤ χ.ker := by
      rw [top_le_iff, MonoidHom.ker_eq_top_iff]
      exact hχ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd htop_le h),
      ite_eq_left_iff.mpr (fun h ↦ absurd hχ h),
      Subgroup.card_top, Fintype.card_eq_nat_card,
      ← Subgroup.index_eq_card, ← Nat.cast_mul, Subgroup.index_mul_card]
  · have hnot : ¬ ((⊤ : Subgroup S) ≤ χ.ker) := by
      rwa [top_le_iff, MonoidHom.ker_eq_top_iff]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnot),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hχ), mul_zero]

/-- Division-free Mackey double-coset character-sum formula for a monomial induced representation
`(TauCeti.indFDRep (FDRep.ofLinearCharacter χ)).subgroupCharacterSum C` over an arbitrary finite
subgroup `C ≤ G`, counting double cosets `C \ G / S` on which the conjugated character
`χ.comp (TauCeti.mackeyToH D.out S C)` is trivial. -/
theorem subgroupCharacterSum_indFDRep_ofLinearCharacter_mackey
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (χ : S →* kˣ) (C : Subgroup G) [Finite C] :
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).subgroupCharacterSum C =
      (Nat.card C : k) *
        (Nat.card {D : DoubleCoset.Quotient (C : Set G) (S : Set G) //
          χ.comp (TauCeti.mackeyToH D.out S C) = 1} : k) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  let _ : Fintype (DoubleCoset.Quotient (C : Set G) (S : Set G)) := Fintype.ofFinite _
  have hchar : ∀ c : C,
      (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).character (c : G) =
        ∑ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
          Subgroup.indClassFun ((TauCeti.mackeySubgroup D.out S C).subgroupOf C)
            (TauCeti.mackeyClassFun D.out S C
              (FDRep.ofLinearCharacter (k := k) χ).character) c := by
    intro c
    rw [← Subgroup.indClassFun_ofFDRep_character S (FDRep.ofLinearCharacter χ)]
    exact S.indClassFun_mackey (K := C)
      (ClassFunction.mem_iff.mpr (FDRep.ofLinearCharacter (k := k) χ).char_conj) c
  rw [FDRep.subgroupCharacterSum_eq_sum]
  simp_rw [hchar]
  rw [Finset.sum_comm]
  have hterm : ∀ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
      (∑ c : C,
        Subgroup.indClassFun ((TauCeti.mackeySubgroup D.out S C).subgroupOf C)
          (TauCeti.mackeyClassFun D.out S C
            (FDRep.ofLinearCharacter (k := k) χ).character) c) =
        if χ.comp (TauCeti.mackeyToH D.out S C) = 1 then (Nat.card C : k) else 0 := by
    intro D
    let χD : ((TauCeti.mackeySubgroup D.out S C).subgroupOf C) →* kˣ :=
      χ.comp (TauCeti.mackeyToH D.out S C)
    have hmack : ∀ c : C,
        Subgroup.indClassFun ((TauCeti.mackeySubgroup D.out S C).subgroupOf C)
          (TauCeti.mackeyClassFun D.out S C
            (FDRep.ofLinearCharacter (k := k) χ).character) c =
          (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χD)).character c := by
      intro c
      rw [← Subgroup.indClassFun_ofFDRep_character _ (FDRep.ofLinearCharacter χD)]
      congr 1
      funext y
      rw [TauCeti.mackeyClassFun_apply, FDRep.char_ofLinearCharacter,
        FDRep.char_ofLinearCharacter, MonoidHom.comp_apply]
    simp_rw [hmack]
    have htop : (∑ c : C, (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χD)).character c) =
        (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χD)).subgroupCharacterSum ⊤ := by
      let _ : Fintype (⊤ : Subgroup C) := Fintype.ofFinite _
      rw [FDRep.subgroupCharacterSum_eq_sum]
      exact (Fintype.sum_equiv (Subgroup.topEquiv : (⊤ : Subgroup C) ≃* C).toEquiv _ _
        fun _ ↦ rfl).symm
    rw [htop, subgroupCharacterSum_indFDRep_ofLinearCharacter_top χD]
  simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm _ (Nat.card C : k)]
  congr 2
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- If `S ◁ G` has finite index and `C ⊓ S = ⊥`, the character sum of `TauCeti.indFDRep A` over
`C` collapses to the trace at the identity: `S.index * Module.finrank k A`. -/
theorem subgroupCharacterSum_indFDRep_of_disjoint_normal
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.Normal] [S.FiniteIndex]
    (A : FDRep k S) (C : Subgroup G) [Finite C] (hCS : C ⊓ S = ⊥) :
    (TauCeti.indFDRep A).subgroupCharacterSum C =
      (S.index : k) * (Module.finrank k A : k) := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  rw [FDRep.subgroupCharacterSum_eq_sum, Finset.sum_eq_single (1 : C)]
  · rw [Subgroup.coe_one, ← FDRep.character_ρ, Representation.character, map_one,
      LinearMap.trace_one, TauCeti.finrank_indFDRep, Nat.cast_mul]
  · intro c _ hc
    have hnot : (c : G) ∉ S := fun hcS ↦ hc <| Subtype.ext <| by
      have hmem : (c : G) ∈ C ⊓ S := ⟨c.2, hcS⟩
      rwa [hCS, Subgroup.mem_bot] at hmem
    exact TauCeti.character_indFDRep_eq_zero_of_notMem A hnot
  · intro hmem
    exact absurd (Finset.mem_univ (1 : C)) hmem

/-- Specialization of `subgroupCharacterSum_indFDRep_of_disjoint_normal` to a linear character:
when `S ◁ G` has finite index and `C ⊓ S = ⊥`, the character sum over `C` equals `(S.index : k)`. -/
theorem subgroupCharacterSum_indFDRep_ofLinearCharacter_of_disjoint_normal
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.Normal] [S.FiniteIndex]
    (χ : S →* kˣ) (C : Subgroup G) [Finite C] (hCS : C ⊓ S = ⊥) :
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).subgroupCharacterSum C =
      (S.index : k) := by
  rw [subgroupCharacterSum_indFDRep_of_disjoint_normal _ C hCS,
    FDRep.finrank_ofLinearCharacter, Nat.cast_one, mul_one]

/-- Isomorphic finite-dimensional representations have equal subgroup character sums. -/
theorem subgroupCharacterSum_of_iso
    {k : Type u} {G : Type v} [Field k] [Group G] {X Y : FDRep k G} (e : X ≅ Y)
    (C : Subgroup G) [Finite C] :
    X.subgroupCharacterSum C = Y.subgroupCharacterSum C := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  simp_rw [FDRep.subgroupCharacterSum_eq_sum, FDRep.char_iso e]

/-- Subgroup character sums are additive on finite biproducts in `FDRep k G`. -/
@[scoped simp]
theorem subgroupCharacterSum_biprod
    {k : Type u} {G : Type v} [Field k] [Group G] (X Y : FDRep k G)
    (C : Subgroup G) [Finite C] :
    (X ⊞ Y).subgroupCharacterSum C =
      X.subgroupCharacterSum C + Y.subgroupCharacterSum C := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  simp only [FDRep.subgroupCharacterSum_eq_sum, FDRep.char_biprod, Pi.add_apply,
    Finset.sum_add_distrib]

/-- Taking the contragredient dual preserves subgroup character sums over every finite subgroup. -/
@[scoped simp]
theorem subgroupCharacterSum_dual
    {k : Type u} {G : Type v} [Field k] [Group G] (X : FDRep k G)
    (C : Subgroup G) [Finite C] :
    (FDRep.of (Representation.dual X.ρ)).subgroupCharacterSum C =
      X.subgroupCharacterSum C := by
  classical
  let _ : Fintype C := Fintype.ofFinite C
  simp only [FDRep.subgroupCharacterSum_eq_sum, FDRep.char_dual]
  exact Fintype.sum_equiv (Equiv.inv C) _ _ fun c ↦ by simp

end SectionOne

/-! ### Section 2: Frobenius–Coinduction Compatibility (`indFDRepEquivCoind`, `Rep.indCoindIso`) -/

section SectionTwo

/-- Linear equivalence identifying `Hom_S(Res_S B, A)` with `G`-equivariant intertwining maps
`B.ρ → Coind_S^G(A.ρ)` via `FDRep.resIndFDRepHomEquiv` and `FDRep.indFDRepEquivCoind`. -/
noncomputable def coindIntertwiningEquivOfResHom
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (B : FDRep k G) :
    (Subgroup.resFDRep S B ⟶ A) ≃ₗ[k]
      Representation.IntertwiningMap B.ρ
        (Representation.coind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ) :=
  let e1 : (Subgroup.resFDRep S B ⟶ A) ≃ₗ[k] (B ⟶ TauCeti.indFDRep A) :=
    FDRep.resIndFDRepHomEquiv A B
  let e2 : (B ⟶ TauCeti.indFDRep A) ≃ₗ[k]
      Representation.IntertwiningMap B.ρ (TauCeti.indFDRep A).ρ :=
    { toFun ψ :=
        { toLinearMap := ψ.hom.hom.hom
          isIntertwining' := fun g ↦ FDRep.hom_hom_hom_comm ψ g }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun φ :=
        { hom := FGModuleCat.ofHom φ.toLinearMap
          comm := fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun b ↦ by
            change φ (B.ρ g b) = (TauCeti.indFDRep A).ρ g (φ b)
            exact Representation.IntertwiningMap.isIntertwining _ _ φ g b }
      left_inv ψ := by ext; rfl
      right_inv φ := by ext; rfl }
  let e3 : Representation.IntertwiningMap B.ρ (TauCeti.indFDRep A).ρ ≃ₗ[k]
      Representation.IntertwiningMap B.ρ
        (Representation.coind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ) :=
    { toFun φ := (FDRep.indFDRepEquivCoind A).toIntertwiningMap.comp φ
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp
      invFun ψ := (FDRep.indFDRepEquivCoind A).symm.toIntertwiningMap.comp ψ
      left_inv φ := by
        ext x
        exact (FDRep.indFDRepEquivCoind A).symm_apply_apply (φ x)
      right_inv ψ := by
        ext x
        change (FDRep.indFDRepEquivCoind A
          ((FDRep.indFDRepEquivCoind A).symm (ψ x))).1 _ = (ψ x).1 _
        rw [(FDRep.indFDRepEquivCoind A).apply_symm_apply] }
  (e1.trans e2).trans e3

/-- Pointwise evaluation of `coindIntertwiningEquivOfResHom A B f` in terms of
`FDRep.indFDRepEquivCoind` and `FDRep.resIndFDRepHomEquiv`. -/
@[simp]
theorem coindIntertwiningEquivOfResHom_apply
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (B : FDRep k G) (f : Subgroup.resFDRep S B ⟶ A) (b : B) :
    coindIntertwiningEquivOfResHom A B f b =
      FDRep.indFDRepEquivCoind A ((FDRep.resIndFDRepHomEquiv A B f).hom.hom.hom b) := by
  unfold coindIntertwiningEquivOfResHom
  rfl

/-- Linear equivalence identifying `Hom_S(A, Res_S B)` with `G`-equivariant intertwining maps
`Coind_S^G(A.ρ) → B.ρ` via `FDRep.indResFDRepHomEquiv` and `FDRep.indFDRepEquivCoind`. -/
noncomputable def coindIntertwiningEquivOfIndHom
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (B : FDRep k G) :
    (A ⟶ Subgroup.resFDRep S B) ≃ₗ[k]
      Representation.IntertwiningMap
        (Representation.coind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ) B.ρ :=
  let e1 : (A ⟶ Subgroup.resFDRep S B) ≃ₗ[k] (TauCeti.indFDRep A ⟶ B) :=
    (FDRep.indResFDRepHomEquiv A B).symm
  let e2 : (TauCeti.indFDRep A ⟶ B) ≃ₗ[k]
      Representation.IntertwiningMap (TauCeti.indFDRep A).ρ B.ρ :=
    { toFun ψ :=
        { toLinearMap := ψ.hom.hom.hom
          isIntertwining' := fun g ↦ FDRep.hom_hom_hom_comm ψ g }
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun φ :=
        { hom := FGModuleCat.ofHom φ.toLinearMap
          comm := fun g ↦ FGModuleCat.hom_ext <| LinearMap.ext fun x ↦ by
            change φ ((TauCeti.indFDRep A).ρ g x) = B.ρ g (φ x)
            exact Representation.IntertwiningMap.isIntertwining _ _ φ g x }
      left_inv ψ := by ext; rfl
      right_inv φ := by ext; rfl }
  let e3 : Representation.IntertwiningMap (TauCeti.indFDRep A).ρ B.ρ ≃ₗ[k]
      Representation.IntertwiningMap
        (Representation.coind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ) B.ρ :=
    { toFun φ := φ.comp (FDRep.indFDRepEquivCoind A).symm.toIntertwiningMap
      map_add' _ _ := by ext x; simp
      map_smul' _ _ := by ext x; simp
      invFun ψ := ψ.comp (FDRep.indFDRepEquivCoind A).toIntertwiningMap
      left_inv φ := by
        ext x
        change φ ((FDRep.indFDRepEquivCoind A).symm (FDRep.indFDRepEquivCoind A x)) = φ x
        rw [(FDRep.indFDRepEquivCoind A).symm_apply_apply]
      right_inv ψ := by
        ext x
        change ψ (FDRep.indFDRepEquivCoind A ((FDRep.indFDRepEquivCoind A).symm x)) = ψ x
        rw [(FDRep.indFDRepEquivCoind A).apply_symm_apply] }
  (e1.trans e2).trans e3

/-- Pointwise evaluation of `coindIntertwiningEquivOfIndHom A B f` in terms of
`FDRep.indFDRepEquivCoind` and `FDRep.indResFDRepHomEquiv`. -/
@[simp]
theorem coindIntertwiningEquivOfIndHom_apply
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (B : FDRep k G) (f : A ⟶ Subgroup.resFDRep S B)
    (h : Representation.coindV S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ) :
    coindIntertwiningEquivOfIndHom A B f h =
      ((FDRep.indResFDRepHomEquiv A B).symm f).hom.hom.hom
        ((FDRep.indFDRepEquivCoind A).symm h) := by
  unfold coindIntertwiningEquivOfIndHom
  rfl

/-- Naturality of `FDRep.indResFDRepHomEquiv` in the subgroup representation `A`. -/
theorem indResFDRepHomEquiv_naturality_left
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    {A' A : FDRep k S} (B : FDRep k G) (φ : A' ⟶ A) (f : TauCeti.indFDRep A ⟶ B) :
    FDRep.indResFDRepHomEquiv A' B (TauCeti.indFDRepMap φ ≫ f) =
      φ ≫ FDRep.indResFDRepHomEquiv A B f := by
  rw [FDRep.indResFDRepHomEquiv_apply, FDRep.indResFDRepHomEquiv_apply]
  have hcomp : eqToHom (TauCeti.indFDRepFunctor_obj A') ≫ TauCeti.indFDRepMap φ ≫ f =
      (TauCeti.indFDRepFunctor (k := k) (S := S)).map φ ≫
        (eqToHom (TauCeti.indFDRepFunctor_obj A) ≫ f) := by
    rw [TauCeti.indFDRepFunctor_map, Category.assoc, Category.assoc, eqToHom_trans_assoc,
      eqToHom_refl, Category.id_comp]
  rw [hcomp]
  exact TauCeti.indResFDRepAdjunction.homEquiv_naturality_left _ _

/-- Naturality of `FDRep.indResFDRepHomEquiv` in the ambient group representation `B`. -/
theorem indResFDRepHomEquiv_naturality_right
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) {B B' : FDRep k G} (f : TauCeti.indFDRep A ⟶ B) (ψ : B ⟶ B') :
    FDRep.indResFDRepHomEquiv A B' (f ≫ ψ) =
      FDRep.indResFDRepHomEquiv A B f ≫ (Action.res (FGModuleCat k) S.subtype).map ψ := by
  rw [FDRep.indResFDRepHomEquiv_apply, FDRep.indResFDRepHomEquiv_apply, ← Category.assoc]
  exact TauCeti.indResFDRepAdjunction.homEquiv_naturality_right _ _

/-- Naturality of `FDRep.resIndFDRepHomEquiv` in the ambient group representation `B`. -/
theorem resIndFDRepHomEquiv_naturality_left
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) {B' B : FDRep k G} (φ : B' ⟶ B) (f : Subgroup.resFDRep S B ⟶ A) :
    FDRep.resIndFDRepHomEquiv A B' ((Action.res (FGModuleCat k) S.subtype).map φ ≫ f) =
      φ ≫ FDRep.resIndFDRepHomEquiv A B f := by
  rw [FDRep.resIndFDRepHomEquiv_apply, FDRep.resIndFDRepHomEquiv_apply,
    TauCeti.resIndFDRepAdjunction.homEquiv_naturality_left, Category.assoc]

/-- Naturality of `FDRep.resIndFDRepHomEquiv` in the subgroup representation `A`. -/
theorem resIndFDRepHomEquiv_naturality_right
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    {A A' : FDRep k S} (B : FDRep k G) (f : Subgroup.resFDRep S B ⟶ A) (ψ : A ⟶ A') :
    FDRep.resIndFDRepHomEquiv A' B (f ≫ ψ) =
      FDRep.resIndFDRepHomEquiv A B f ≫ TauCeti.indFDRepMap ψ := by
  rw [FDRep.resIndFDRepHomEquiv_apply, FDRep.resIndFDRepHomEquiv_apply,
    TauCeti.resIndFDRepAdjunction.homEquiv_naturality_right]
  simp only [TauCeti.indFDRepFunctor_map, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id]

/-- Dimension equality between `G`-equivariant maps into the coinduced representation and
`S`-equivariant maps out of the restriction `Res_S B`. -/
theorem finrank_coind_intertwining_eq_finrank_resFDRep_hom
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) (B : FDRep k G) :
    Module.finrank k (Representation.IntertwiningMap B.ρ
        (Representation.coind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ)) =
      Module.finrank k (Subgroup.resFDRep S B ⟶ A) :=
  (coindIntertwiningEquivOfResHom A B).symm.finrank_eq

/-- Compatibility of `FDRep.indFDRepEquivCoind` with Frobenius reciprocity
`FDRep.resIndFDRepHomEquiv`:
1. Naturality of `coindIntertwiningEquivOfResHom` in `B : FDRep k G`.
2. Right-translation evaluation law of `Representation.coind`.
3. Dimension identity `dim Hom_G(B, Coind_S^G A) = dim Hom_S(Res_S B, A)`. -/
theorem indFDRepEquivCoind_frobeniusHom_compat
    {k : Type u} {G : Type v} [Field k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    (A : FDRep k S) {B' B : FDRep k G} (φ : B' ⟶ B)
    (f : Subgroup.resFDRep S B ⟶ A) :
    (∀ (b' : B') (x : G),
      (coindIntertwiningEquivOfResHom A B'
        ((Action.res (FGModuleCat k) S.subtype).map φ ≫ f) b').1 x =
      (coindIntertwiningEquivOfResHom A B f (φ.hom.hom.hom b')).1 x) ∧
    (∀ (b : B) (g x : G),
      (coindIntertwiningEquivOfResHom A B f (B.ρ g b)).1 x =
        (coindIntertwiningEquivOfResHom A B f b).1 (x * g)) ∧
    Module.finrank k (Representation.IntertwiningMap B.ρ
        (Representation.coind S.subtype ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ)) =
      Module.finrank k (Subgroup.resFDRep S B ⟶ A) := by
  refine ⟨fun b' x ↦ ?_, fun b g x ↦ ?_, finrank_coind_intertwining_eq_finrank_resFDRep_hom A B⟩
  · simp only [coindIntertwiningEquivOfResHom_apply, resIndFDRepHomEquiv_naturality_left,
      Action.comp_hom, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
  · have hi := Representation.IntertwiningMap.isIntertwining _ _
      (coindIntertwiningEquivOfResHom A B f) g b
    exact congrArg (fun z : Representation.coindV S.subtype
      ((forget₂ (FDRep k S) (Rep k S)).obj A).ρ ↦ z.1 x) hi

/-- Exact `Rep`-level pointwise compatibility between `Rep.indCoindIso` and
`Rep.resIndAdjunction.homEquiv`. -/
theorem rep_indCoindIso_resIndAdjunction_homEquiv_apply
    {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (A : Rep.{max w u v} k S) (B : Rep.{max w u v} k G)
    (f : Rep.res S.subtype B ⟶ A) (b : B) (g : G) :
    ((Rep.indCoindIso.{max w u v} A).hom.hom
      (((Rep.resIndAdjunction.{w, u, v} k S).homEquiv B A f).hom b)).1 g =
      f.hom (B.ρ g b) := by
  rw [Rep.resIndAdjunction_homEquiv_apply]
  have hid :
      ((Rep.indCoindIso.{max w u v} A).hom.hom
        ((Rep.resCoindHomEquiv.{max w u v} S.subtype B A f ≫
          (Rep.indCoindIso.{max w u v} A).inv).hom b)) =
        (Rep.resCoindHomEquiv.{max w u v} S.subtype B A f).hom b := by
    change (((Rep.resCoindHomEquiv.{max w u v} S.subtype B A f ≫
      (Rep.indCoindIso.{max w u v} A).inv) ≫
        (Rep.indCoindIso.{max w u v} A).hom).hom b) = _
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hid]
  rfl

/-- Exact `Rep`-level inverse pointwise formula for `(Rep.resIndAdjunction.homEquiv).symm` via
`Rep.indCoindIso`. -/
theorem rep_resIndAdjunction_homEquiv_symm_apply
    {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G} [S.FiniteIndex]
    [DecidableRel (QuotientGroup.rightRel S)]
    (A : Rep.{max w u v} k S) (B : Rep.{max w u v} k G)
    (f : B ⟶ Rep.ind S.subtype A) (b : B) :
    (((Rep.resIndAdjunction.{w, u, v} k S).homEquiv B A).symm f).hom b =
      ((Rep.indCoindIso.{max w u v} A).hom.hom (f.hom b)).1 1 := by
  rw [Rep.resIndAdjunction_homEquiv_symm_apply]
  rfl

/-- Exact `Rep`-level pointwise formula for `Rep.indResAdjunction.homEquiv` on the generator
`⟦1 ⊗ a⟧`. -/
theorem rep_indResAdjunction_homEquiv_apply
    {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G)
    (A : Rep.{max w v u} k S) (B : Rep.{max w v u} k G)
    (f : Rep.ind S.subtype A ⟶ B) (a : A) :
    ((Rep.indResAdjunction.{w, u, v, v} k S.subtype).homEquiv A B f).hom a =
      f.hom (Representation.IndV.mk S.subtype A.ρ 1 a) :=
  rfl

/-- Exact `Rep`-level inverse pointwise formula for `(Rep.indResAdjunction.homEquiv).symm` on an
arbitrary generator `⟦g ⊗ a⟧`. -/
theorem rep_indResAdjunction_homEquiv_symm_apply
    {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G)
    (A : Rep.{max w v u} k S) (B : Rep.{max w v u} k G)
    (f : A ⟶ Rep.res S.subtype B) (g : G) (a : A) :
    (((Rep.indResAdjunction.{w, u, v, v} k S.subtype).homEquiv A B).symm f).hom
        (Representation.IndV.mk S.subtype A.ρ g a) =
      B.ρ g⁻¹ (f.hom a) := by
  rw [Rep.indResAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  simp [Rep.indResHomEquiv]

end SectionTwo

/-! ### Section 3: Kernel Normal Cores & Faithfulness of Monomial Representations -/

section SectionThree

/-- Normal-core formula for the kernel of an unbundled induced linear character
`Representation.ofLinearCharacter χ`. (Intentionally untagged for `simpNF` because
`Representation.ker_ind_eq_normalCore_map_ker` and `Representation.ker_ofLinearCharacter` are
already `@[simp]`.) -/
theorem ker_ind_normalCore_linearChar_simp
    {k : Type u} {G : Type v} [CommRing k] [Nontrivial k] [Group G]
    {H : Subgroup G} (χ : H →* kˣ) :
    ((Representation.ofLinearCharacter (k := k) χ).ind H.subtype).ker =
      (χ.ker.map H.subtype).normalCore := by
  simp

/-- Elementwise membership characterization of `Subgroup.normalCore`. -/
private theorem mem_normalCore_iff {G : Type v} [Group G] (K : Subgroup G) (g : G) :
    g ∈ K.normalCore ↔ ∀ x : G, x⁻¹ * g * x ∈ K := by
  rw [Subgroup.normalCore_eq_iInf_comap_conj, Subgroup.mem_iInf]
  exact ⟨fun h x ↦ by simpa using h x⁻¹, fun h x ↦ by simpa using h x⁻¹⟩

/-- Elementwise characterization of the kernel of `(Representation.ofLinearCharacter χ).ind`. -/
theorem mem_ker_ind_ofLinearCharacter_iff
    {k : Type u} {G : Type v} [CommRing k] [Nontrivial k] [Group G]
    {H : Subgroup G} (χ : H →* kˣ) (g : G) :
    g ∈ ((Representation.ofLinearCharacter (k := k) χ).ind H.subtype).ker ↔
      ∀ x : G, ∃ hx : x⁻¹ * g * x ∈ H, χ ⟨x⁻¹ * g * x, hx⟩ = 1 := by
  rw [ker_ind_normalCore_linearChar_simp, mem_normalCore_iff]
  constructor
  · intro h x
    obtain ⟨s, hs, hsq⟩ := Subgroup.mem_map.mp (h x)
    have hmem : x⁻¹ * g * x ∈ H := hsq ▸ s.2
    refine ⟨hmem, MonoidHom.mem_ker.mp ?_⟩
    convert hs using 1
    exact Subtype.ext hsq.symm
  · intro h x
    obtain ⟨hx, hχ⟩ := h x
    exact Subgroup.mem_map.mpr ⟨⟨x⁻¹ * g * x, hx⟩, MonoidHom.mem_ker.mpr hχ, rfl⟩

/-- Elementwise characterization of the kernel of `TauCeti.indFDRep (FDRep.ofLinearCharacter χ)`. -/
theorem mem_ker_indFDRep_ofLinearCharacter_iff
    {k : Type u} {G : Type v} [Field k] [Group G] {H : Subgroup G} [H.FiniteIndex]
    (χ : H →* kˣ) (g : G) :
    g ∈ (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).ρ.ker ↔
      ∀ x : G, ∃ hx : x⁻¹ * g * x ∈ H, χ ⟨x⁻¹ * g * x, hx⟩ = 1 := by
  rw [FDRep.ker_indFDRep_ofLinearCharacter, mem_normalCore_iff]
  constructor
  · intro h x
    obtain ⟨s, hs, hsq⟩ := Subgroup.mem_map.mp (h x)
    have hmem : x⁻¹ * g * x ∈ H := hsq ▸ s.2
    refine ⟨hmem, MonoidHom.mem_ker.mp ?_⟩
    convert hs using 1
    exact Subtype.ext hsq.symm
  · intro h x
    obtain ⟨hx, hχ⟩ := h x
    exact Subgroup.mem_map.mpr ⟨⟨x⁻¹ * g * x, hx⟩, MonoidHom.mem_ker.mpr hχ, rfl⟩

/-- Every subgroup `K` of a normal cyclic subgroup `H ◁ G` is normal in `G`, with zero finiteness
assumptions. -/
theorem isNormal_map_of_isCyclic_of_normal
    {G : Type v} [Group G] {H : Subgroup G} [H.Normal] [IsCyclic H] (K : Subgroup H) :
    (K.map H.subtype).Normal := by
  obtain ⟨a, ha⟩ := IsCyclic.exists_generator (α := H)
  refine ⟨fun g hg x ↦ ?_⟩
  obtain ⟨k, hk, rfl⟩ := Subgroup.mem_map.mp hg
  have hxH : x * (k : G) * x⁻¹ ∈ H := ‹H.Normal›.conj_mem (k : G) k.2 x
  let xk : H := ⟨x * (k : G) * x⁻¹, hxH⟩
  have hmem : xk ∈ K := by
    obtain ⟨n, hn⟩ := ha k
    have hpow : (a ^ n : H) = k := hn
    obtain ⟨m, hm⟩ := ha ⟨x * (a : G) * x⁻¹, ‹H.Normal›.conj_mem (a : G) a.2 x⟩
    have hconj : xk = ⟨x * (a : G) * x⁻¹, ‹H.Normal›.conj_mem (a : G) a.2 x⟩ ^ n := by
      apply Subtype.ext
      simp only [xk, Subgroup.coe_zpow, ← hpow, Subgroup.coe_zpow]
      rw [conj_zpow]
    rw [hconj, ← hm, ← zpow_mul, mul_comm m n, zpow_mul, hpow]
    exact zpow_mem hk m
  exact Subgroup.mem_map.mpr ⟨xk, hmem, rfl⟩

/-- When `H ◁ G` is normal and cyclic, the kernel of `(Representation.ofLinearCharacter χ).ind`
equals `χ.ker.map H.subtype`. -/
theorem ker_ind_ofLinearCharacter_eq_map_of_isCyclic_normal
    {k : Type u} {G : Type v} [CommRing k] [Nontrivial k] [Group G]
    {H : Subgroup G} [H.Normal] [IsCyclic H] (χ : H →* kˣ) :
    ((Representation.ofLinearCharacter (k := k) χ).ind H.subtype).ker =
      χ.ker.map H.subtype := by
  have _ : (χ.ker.map H.subtype).Normal := isNormal_map_of_isCyclic_of_normal χ.ker
  rw [ker_ind_normalCore_linearChar_simp, Subgroup.normalCore_eq_self]

/-- When `H ◁ G` is normal and cyclic of finite index, the kernel of
`TauCeti.indFDRep (FDRep.ofLinearCharacter χ)` equals `χ.ker.map H.subtype`. -/
theorem ker_indFDRep_ofLinearCharacter_eq_map_of_isCyclic_normal
    {k : Type u} {G : Type v} [Field k] [Group G]
    {H : Subgroup G} [H.Normal] [IsCyclic H] [H.FiniteIndex] (χ : H →* kˣ) :
    (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).ρ.ker =
      χ.ker.map H.subtype := by
  have _ : (χ.ker.map H.subtype).Normal := isNormal_map_of_isCyclic_of_normal χ.ker
  rw [FDRep.ker_indFDRep_ofLinearCharacter, Subgroup.normalCore_eq_self]

/-- An unbundled induced linear character is faithful if and only if the normal core of `χ.ker`
in `G` is trivial. -/
theorem injective_ind_ofLinearCharacter_iff
    {k : Type u} {G : Type v} [CommRing k] [Nontrivial k] [Group G]
    {H : Subgroup G} (χ : H →* kˣ) :
    Function.Injective ((Representation.ofLinearCharacter (k := k) χ).ind H.subtype) ↔
      (χ.ker.map H.subtype).normalCore = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_ind_normalCore_linearChar_simp]

/-- A monomial representation `TauCeti.indFDRep (FDRep.ofLinearCharacter χ)` is faithful if and
only if the normal core of `χ.ker` in `G` is trivial. -/
theorem injective_indFDRep_ofLinearCharacter_iff
    {k : Type u} {G : Type v} [Field k] [Group G] {H : Subgroup G} [H.FiniteIndex]
    (χ : H →* kˣ) :
    Function.Injective (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).ρ ↔
      (χ.ker.map H.subtype).normalCore = ⊥ := by
  rw [← MonoidHom.ker_eq_bot_iff, FDRep.ker_indFDRep_ofLinearCharacter]

/-- For a normal cyclic subgroup `H ◁ G`, `(Representation.ofLinearCharacter χ).ind` is faithful if
and only if `χ` itself is injective. -/
theorem injective_ind_ofLinearCharacter_of_isCyclic_normal_iff
    {k : Type u} {G : Type v} [CommRing k] [Nontrivial k] [Group G]
    {H : Subgroup G} [H.Normal] [IsCyclic H] (χ : H →* kˣ) :
    Function.Injective ((Representation.ofLinearCharacter (k := k) χ).ind H.subtype) ↔
      Function.Injective χ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_ind_ofLinearCharacter_eq_map_of_isCyclic_normal,
    Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective, MonoidHom.ker_eq_bot_iff]

/-- For a finite-index normal cyclic subgroup `H ◁ G`,
`TauCeti.indFDRep (FDRep.ofLinearCharacter χ)` is faithful if and only if `χ` is injective. -/
theorem injective_indFDRep_ofLinearCharacter_of_isCyclic_normal_iff
    {k : Type u} {G : Type v} [Field k] [Group G]
    {H : Subgroup G} [H.Normal] [IsCyclic H] [H.FiniteIndex] (χ : H →* kˣ) :
    Function.Injective (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).ρ ↔
      Function.Injective χ := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_indFDRep_ofLinearCharacter_eq_map_of_isCyclic_normal,
    Subgroup.map_eq_bot_iff_of_injective _ H.subtype_injective, MonoidHom.ker_eq_bot_iff]

/-- Combined Mackey irreducibility and faithfulness criterion for a linear character of a normal
cyclic subgroup `H ◁ G` over an algebraically closed field of non-modular characteristic. -/
theorem simple_and_injective_indFDRep_ofLinearCharacter_of_isCyclic_normal_iff
    {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k] [NeZero (Nat.card G : k)]
    {H : Subgroup G} [H.Normal] [IsCyclic H] (χ : H →* kˣ) :
    (Simple (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)) ∧
      Function.Injective (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).ρ) ↔
      (Function.Injective χ ∧ Subgroup.centralizer (H : Set G) ≤ H) := by
  rw [injective_indFDRep_ofLinearCharacter_of_isCyclic_normal_iff]
  constructor
  · rintro ⟨hsim, hinj⟩
    exact ⟨hinj, (TauCeti.simple_indFDRep_ofLinearCharacter_iff_centralizer_le hinj).mp hsim⟩
  · rintro ⟨hinj, hcent⟩
    exact ⟨(TauCeti.simple_indFDRep_ofLinearCharacter_iff_centralizer_le hinj).mpr hcent, hinj⟩

/-- Combined Mackey irreducibility and faithfulness criterion for a linear character of an inverted
cyclic subgroup `H ≤ G` of index `2` over an algebraically closed field of non-modular
characteristic. -/
theorem simple_and_injective_indFDRep_ofLinearCharacter_of_index_two_iff
    {k G : Type u} [Field k] [Group G] [Finite G] [IsAlgClosed k] [NeZero (Nat.card G : k)]
    {H : Subgroup G} [IsCyclic H] (hindex : H.index = 2) {s : G} (hs : s ∉ H)
    (hinv : ∀ x ∈ H, s * x * s⁻¹ = x⁻¹) (χ : H →* kˣ) :
    (Simple (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)) ∧
      Function.Injective (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := k) χ)).ρ) ↔
      (Function.Injective χ ∧ ∃ x : H, χ x ^ 2 ≠ 1) := by
  let _ : H.Normal := Subgroup.normal_of_index_eq_two hindex
  rw [TauCeti.simple_indFDRep_ofLinearCharacter_iff_of_conj_eq_inv hindex hs hinv χ,
    injective_indFDRep_ofLinearCharacter_of_isCyclic_normal_iff]
  exact and_comm

end SectionThree

/-! ### Section 4: Cyclic-Character Determination & Monomiality Transfer over `ℚ` -/

section SectionFour

/-- Artin determination of an induced rational representation `TauCeti.indFDRep A` by equality of
character sums over all cyclic subgroups `C ≤ G`. -/
theorem nonempty_iso_indFDRep_of_subgroupCharacterSum_eq_cyclic
    {G : Type u} [Group G] [Finite G] {S : Subgroup G} (A : FDRep ℚ S) (W : FDRep ℚ G)
    (h : ∀ C : Subgroup G, IsCyclic C →
      W.subgroupCharacterSum C = (TauCeti.indFDRep A).subgroupCharacterSum C) :
    Nonempty (W ≅ TauCeti.indFDRep A) :=
  FDRep.nonempty_iso_of_subgroupCharacterSum_eq_cyclic W (TauCeti.indFDRep A) h

/-- Artin determination of `TauCeti.indFDRep A` over `ℚ` by comparing `C`-invariant dimensions of
`W` with the sum of Mackey double-coset invariant dimensions over every cyclic subgroup `C ≤ G`. -/
theorem nonempty_iso_indFDRep_of_mackey_invariants_eq_cyclic
    {G : Type u} [Group G] [Finite G] {S : Subgroup G} (A : FDRep ℚ S) (W : FDRep ℚ G)
    (h : ∀ C : Subgroup G, IsCyclic C →
      Module.finrank ℚ (Representation.invariants (Subgroup.resFDRep C W).ρ) =
        ∑ᶠ D : DoubleCoset.Quotient (C : Set G) (S : Set G),
          Module.finrank ℚ (Representation.invariants
            (show FDRep ℚ ((TauCeti.mackeySubgroup D.out S C).subgroupOf C) from
              (Action.res (FGModuleCat ℚ) (TauCeti.mackeyToH D.out S C)).obj A).ρ)) :
    Nonempty (W ≅ TauCeti.indFDRep A) := by
  classical
  apply nonempty_iso_indFDRep_of_subgroupCharacterSum_eq_cyclic
  intro C hC
  let _ : Fintype (DoubleCoset.Quotient (C : Set G) (S : Set G)) := Fintype.ofFinite _
  let _ : Invertible (Nat.card C : ℚ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [W.subgroupCharacterSum_eq_card_mul_finrank_invariants,
    subgroupCharacterSum_indFDRep_mackey_invariants A C, h C hC,
    finsum_mackey_invariants_eq_sum]
  push_cast
  rfl

/-- Exact Artin cyclic characterization over `ℚ`: `W` is isomorphic to the monomial induced
representation `TauCeti.indFDRep (FDRep.ofLinearCharacter χ)` if and only if for every cyclic
subgroup `C ≤ G`, `W.subgroupCharacterSum C` equals `|C|` times the count of double cosets in
`C \ G / S` on which the conjugated linear character is trivial. -/
theorem nonempty_iso_indFDRep_ofLinearCharacter_iff_cyclic_count
    {G : Type u} [Group G] [Finite G] {S : Subgroup G} (χ : S →* ℚˣ) (W : FDRep ℚ G) :
    Nonempty (W ≅ TauCeti.indFDRep (FDRep.ofLinearCharacter (k := ℚ) χ)) ↔
      ∀ C : Subgroup G, IsCyclic C →
        W.subgroupCharacterSum C =
          (Nat.card C : ℚ) *
            (Nat.card {D : DoubleCoset.Quotient (C : Set G) (S : Set G) //
              χ.comp (TauCeti.mackeyToH D.out S C) = 1} : ℚ) := by
  constructor
  · rintro ⟨e⟩ C _
    rw [subgroupCharacterSum_of_iso e C,
      subgroupCharacterSum_indFDRep_ofLinearCharacter_mackey χ C]
  · intro h
    apply nonempty_iso_indFDRep_of_subgroupCharacterSum_eq_cyclic
    intro C hC
    rw [h C hC, subgroupCharacterSum_indFDRep_ofLinearCharacter_mackey χ C]

/-- Monomiality transfers across rational representations sharing all cyclic character sums. -/
theorem isMonomial_congr_of_subgroupCharacterSum_eq_cyclic
    {G : Type u} [Group G] [Finite G] {V W : FDRep ℚ G}
    (h : ∀ C : Subgroup G, IsCyclic C →
      V.subgroupCharacterSum C = W.subgroupCharacterSum C) :
    V.IsMonomial ↔ W.IsMonomial := by
  obtain ⟨e⟩ := FDRep.nonempty_iso_of_subgroupCharacterSum_eq_cyclic V W h
  exact FDRep.isMonomial_congr e

/-- Induction-source transfer across rational representations sharing all cyclic character sums. -/
theorem isInducedFrom_congr_of_subgroupCharacterSum_eq_cyclic
    {G : Type u} [Group G] [Finite G] (H : Subgroup G) {V W : FDRep ℚ G}
    (h : ∀ C : Subgroup G, IsCyclic C →
      V.subgroupCharacterSum C = W.subgroupCharacterSum C) :
    V.IsInducedFrom H ↔ W.IsInducedFrom H := by
  obtain ⟨e⟩ := FDRep.nonempty_iso_of_subgroupCharacterSum_eq_cyclic V W h
  exact FDRep.isInducedFrom_congr e

/-- Kernel equality for rational representations sharing all cyclic character sums. -/
theorem ker_eq_of_subgroupCharacterSum_eq_cyclic
    {G : Type u} [Group G] [Finite G] {V W : FDRep ℚ G}
    (h : ∀ C : Subgroup G, IsCyclic C →
      V.subgroupCharacterSum C = W.subgroupCharacterSum C) :
    V.ρ.ker = W.ρ.ker := by
  obtain ⟨e⟩ := FDRep.nonempty_iso_of_subgroupCharacterSum_eq_cyclic V W h
  exact (FDRep.isoToEquiv e).ker_eq

/-- If a rational representation `W : FDRep ℚ G` agrees with
`TauCeti.indFDRep (FDRep.ofLinearCharacter χ)` in character sum on every cyclic subgroup `C ≤ G`,
then `W.ρ.ker` equals `(χ.ker.map S.subtype).normalCore`. -/
theorem ker_eq_normalCore_of_subgroupCharacterSum_eq_cyclic_monomial
    {G : Type u} [Group G] [Finite G] {S : Subgroup G} (χ : S →* ℚˣ) (W : FDRep ℚ G)
    (h : ∀ C : Subgroup G, IsCyclic C →
      W.subgroupCharacterSum C =
        (TauCeti.indFDRep (FDRep.ofLinearCharacter (k := ℚ) χ)).subgroupCharacterSum C) :
    W.ρ.ker = (χ.ker.map S.subtype).normalCore := by
  rw [ker_eq_of_subgroupCharacterSum_eq_cyclic h, FDRep.ker_indFDRep_ofLinearCharacter]

end SectionFour

/-! ### Section 5: Non-Vacuity & Sharpness Witnesses -/

section SectionFive

open CategoryTheory.MonoidalCategory

/-- Concrete non-vacuity and sharpness witness over `ℚ` on the non-abelian group
`Equiv.Perm (Fin 3)`: inducing the trivial linear character from `alternatingGroup (Fin 3)` yields
a 2-dimensional rational monomial representation that is non-faithful (`ker = A_3`), decomposes as
`1 ⊕ sgn`, and is separated from both `1` and `sgn` by Artin cyclic character sums. -/
theorem s3_rational_monomial_artin_witness :
    let G := Equiv.Perm (Fin 3)
    let A3 := alternatingGroup (Fin 3)
    let W := TauCeti.indFDRep (FDRep.ofLinearCharacter (k := ℚ) (1 : A3 →* ℚˣ))
    let triv := 𝟙_ (FDRep ℚ G)
    let sgn := FDRep.ofLinearCharacter (k := ℚ) (TauCeti.signLinearCharacter ℚ (Fin 3))
    let C2 := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
    (∃ x y : G, x * y ≠ y * x) ∧
    W.IsMonomial ∧
    Module.finrank ℚ W = 2 ∧
    W.ρ.ker = A3 ∧
    ¬ Function.Injective W.ρ ∧
    Nonempty (W ≅ triv ⊞ sgn) ∧
    W.subgroupCharacterSum C2 = 2 ∧
    sgn.subgroupCharacterSum C2 = 0 ∧
    triv.subgroupCharacterSum A3 = 3 ∧
    W.subgroupCharacterSum A3 = 6 := by
  classical
  dsimp only
  let G := Equiv.Perm (Fin 3)
  let A3 := alternatingGroup (Fin 3)
  let W := TauCeti.indFDRep (FDRep.ofLinearCharacter (k := ℚ) (1 : A3 →* ℚˣ))
  let triv := 𝟙_ (FDRep ℚ G)
  let sgn := FDRep.ofLinearCharacter (k := ℚ) (TauCeti.signLinearCharacter ℚ (Fin 3))
  let C2 := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  have hnoncomm : ∃ x y : G, x * y ≠ y * x :=
    ⟨Equiv.swap 0 1, Equiv.swap 1 2, by decide⟩
  have hmon : W.IsMonomial := ⟨A3, inferInstance, 1, ⟨Iso.refl _⟩⟩
  have hdim : Module.finrank ℚ W = 2 := by
    dsimp [W]
    rw [TauCeti.finrank_indFDRep_ofLinearCharacter, alternatingGroup.index_eq_two]
  have hker : W.ρ.ker = A3 := by
    dsimp [W]
    have _ : IsCyclic A3 := alternatingGroup.isCyclic_of_card_le_three (by simp)
    rw [ker_indFDRep_ofLinearCharacter_eq_map_of_isCyclic_normal]
    ext x
    simp
  have hnotinj : ¬ Function.Injective W.ρ := by
    intro hinj
    rw [← MonoidHom.ker_eq_bot_iff, hker] at hinj
    have hcard := congrArg (fun K : Subgroup G ↦ Nat.card K) hinj
    rw [TauCeti.card_alternatingGroup_fin_three, Subgroup.card_bot] at hcard
    norm_num at hcard
  have hchar : ∀ σ : G, W.character σ = (triv ⊞ sgn).character σ := by
    intro σ
    rw [FDRep.char_biprod, Pi.add_apply, FDRep.char_tensorUnit, Pi.one_apply,
      FDRep.char_ofLinearCharacter]
    by_cases hσ : σ ∈ A3
    · have hsign : (TauCeti.signLinearCharacter ℚ (Fin 3) σ : ℚ) = 1 := by
        rw [TauCeti.coe_signLinearCharacter_apply, Equiv.Perm.mem_alternatingGroup.mp hσ]
        norm_num
      have hind : W.character σ = 2 := by
        have h1 : W.character σ =
            (FDRep.ofLinearCharacter (k := ℚ) (1 : A3 →* ℚˣ)).character ⟨σ, hσ⟩ +
              (FDRep.ofLinearCharacter (k := ℚ) (1 : A3 →* ℚˣ)).character ⟨σ, hσ⟩ := by
          have hs := TauCeti.character_indFDRep_ofLinearCharacter_eq_add_inv_of_mem_of_conj_eq_inv
            (k := ℚ) (G := G) (N := A3) (alternatingGroup.index_eq_two)
            (s := Equiv.swap 0 1) (by
              intro hm
              rw [Equiv.Perm.mem_alternatingGroup, Equiv.Perm.sign_swap (by decide)] at hm
              exact absurd (congrArg Units.val hm) (by norm_num))
            (fun x hx ↦ by
              have hex : ∀ y : G, Equiv.Perm.sign y = 1 →
                  Equiv.swap (0 : Fin 3) 1 * y * (Equiv.swap (0 : Fin 3) 1)⁻¹ = y⁻¹ := by decide
              exact hex x (Equiv.Perm.mem_alternatingGroup.mp hx))
            (1 : A3 →* ℚˣ) hσ
          simpa [W, FDRep.char_ofLinearCharacter] using hs
        rw [FDRep.char_ofLinearCharacter] at h1
        norm_num at h1
        exact h1
      rw [hind, hsign]
      norm_num
    · have hsign : (TauCeti.signLinearCharacter ℚ (Fin 3) σ : ℚ) = -1 := by
        have hm : Equiv.Perm.sign σ = -1 :=
          (Int.units_eq_one_or (Equiv.Perm.sign σ)).resolve_left
            fun h1 ↦ hσ (Equiv.Perm.mem_alternatingGroup.mpr h1)
        rw [TauCeti.coe_signLinearCharacter_apply, hm]
        norm_num
      have hind : W.character σ = 0 :=
        TauCeti.character_indFDRep_eq_zero_of_notMem _ hσ
      rw [hind, hsign]
      norm_num
  have hiso : Nonempty (W ≅ triv ⊞ sgn) :=
    FDRep.nonempty_iso_of_character_eq W (triv ⊞ sgn) (funext hchar)
  have hc2_triv : triv.subgroupCharacterSum C2 = 2 := by
    have htr : triv = FDRep.ofLinearCharacter (k := ℚ) (1 : G →* ℚˣ) := by
      rw [FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one]
      rfl
    have hle : C2 ≤ (1 : G →* ℚˣ).ker := fun _ _ ↦ MonoidHom.mem_ker.mpr rfl
    rw [htr, subgroupCharacterSum_ofLinearCharacter_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Nat.card_zpowers,
      Equiv.Perm.IsSwap.orderOf ⟨0, 1, by decide, rfl⟩]
    norm_num
  have hc2_sgn : sgn.subgroupCharacterSum C2 = 0 := by
    have hnot : ¬ C2 ≤ (TauCeti.signLinearCharacter ℚ (Fin 3)).ker := by
      intro hle
      have hmem : Equiv.swap (0 : Fin 3) 1 ∈ (TauCeti.signLinearCharacter ℚ (Fin 3)).ker :=
        hle (Subgroup.mem_zpowers _)
      rw [MonoidHom.mem_ker, TauCeti.signLinearCharacter_swap (by decide)] at hmem
      have hval : (-1 : ℚ) = 1 := congrArg Units.val hmem
      norm_num at hval
    rw [subgroupCharacterSum_ofLinearCharacter_eq, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
  have hc2_w : W.subgroupCharacterSum C2 = 2 := by
    obtain ⟨e⟩ := hiso
    rw [subgroupCharacterSum_of_iso e C2, subgroupCharacterSum_biprod, hc2_triv, hc2_sgn, add_zero]
  have ha3_triv : triv.subgroupCharacterSum A3 = 3 := by
    have htr : triv = FDRep.ofLinearCharacter (k := ℚ) (1 : G →* ℚˣ) := by
      rw [FDRep.ofLinearCharacter_def, Representation.ofLinearCharacter_one]
      rfl
    have hle : A3 ≤ (1 : G →* ℚˣ).ker := fun _ _ ↦ MonoidHom.mem_ker.mpr rfl
    rw [htr, subgroupCharacterSum_ofLinearCharacter_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hle h), TauCeti.card_alternatingGroup_fin_three]
    norm_num
  have ha3_sgn : sgn.subgroupCharacterSum A3 = 3 := by
    have hle : A3 ≤ (TauCeti.signLinearCharacter ℚ (Fin 3)).ker := fun x hx ↦ by
      rw [MonoidHom.mem_ker]
      exact DFunLike.congr_fun
        (TauCeti.signLinearCharacter_comp_alternatingGroup_subtype (k := ℚ) (α := Fin 3))
        ⟨x, hx⟩
    rw [subgroupCharacterSum_ofLinearCharacter_eq,
      ite_eq_left_iff.mpr (fun h ↦ absurd hle h), TauCeti.card_alternatingGroup_fin_three]
    norm_num
  have ha3_w : W.subgroupCharacterSum A3 = 6 := by
    obtain ⟨e⟩ := hiso
    rw [subgroupCharacterSum_of_iso e A3, subgroupCharacterSum_biprod, ha3_triv, ha3_sgn]
    norm_num
  exact ⟨hnoncomm, hmon, hdim, hker, hnotinj, hiso, hc2_w, hc2_sgn, ha3_triv, ha3_w⟩

/-- Concrete non-vacuity witness on `DihedralGroup 4` with proper nontrivial normal rotation
subgroup `S = TauCeti.dihedralRotations 4`:
1. `S ≠ ⊤` and `S ≠ ⊥`.
2. Using `coindIntertwiningEquivOfResHom` and `indFDRepEquivCoind_frobeniusHom_compat`, the
   intertwining space `Hom_G(B, Coind_S^G A)` has `finrank = 1` for the trivial representation
   and satisfies the right-translation law on `sr 0 ∉ S`.
3. At the `Rep`-level via `rep_indCoindIso_resIndAdjunction_homEquiv_apply`, the canonical map
   at `1 : ℚ` evaluated at `sr 0 ∉ S` equals `1 ≠ 0`. -/
theorem frobenius_coind_compat_dihedral_witness :
    let _ : DecidableRel (QuotientGroup.rightRel (TauCeti.dihedralRotations 4)) :=
      Classical.decRel _
    let G := DihedralGroup 4
    let S := TauCeti.dihedralRotations 4
    let A := FDRep.of (Representation.trivial ℚ S ℚ)
    let B := FDRep.of (Representation.trivial ℚ G ℚ)
    let f : Subgroup.resFDRep S B ⟶ A := 𝟙 _
    let g0 : G := DihedralGroup.sr 0
    S ≠ ⊤ ∧
    S ≠ ⊥ ∧
    g0 ∉ S ∧
    Module.finrank ℚ (Representation.IntertwiningMap B.ρ
      (Representation.coind S.subtype ((forget₂ (FDRep ℚ S) (Rep ℚ S)).obj A).ρ)) = 1 ∧
    coindIntertwiningEquivOfResHom A B f ≠ 0 ∧
    (coindIntertwiningEquivOfResHom A B f (B.ρ g0 (1 : ℚ))).1 g0 =
      (coindIntertwiningEquivOfResHom A B f (1 : ℚ)).1 (g0 * g0) ∧
    ((Rep.indCoindIso ((forget₂ (FDRep ℚ S) (Rep ℚ S)).obj A)).hom.hom
      (((Rep.resIndAdjunction.{0, 0, 0} ℚ S).homEquiv
        ((forget₂ (FDRep ℚ G) (Rep ℚ G)).obj B)
        ((forget₂ (FDRep ℚ S) (Rep ℚ S)).obj A)
        ((forget₂ (FDRep ℚ S) (Rep ℚ S)).map f)).hom (1 : ℚ))).1 g0 = (1 : ℚ) := by
  let _ : DecidableRel (QuotientGroup.rightRel (TauCeti.dihedralRotations 4)) :=
    Classical.decRel _
  dsimp only
  let G := DihedralGroup 4
  let S := TauCeti.dihedralRotations 4
  let A := FDRep.of (Representation.trivial ℚ S ℚ)
  let B := FDRep.of (Representation.trivial ℚ G ℚ)
  let f : Subgroup.resFDRep S B ⟶ A := 𝟙 _
  let g0 : G := DihedralGroup.sr 0
  have hSneTop : S ≠ ⊤ := fun h ↦ by
    have hmem : g0 ∈ S := by rw [h]; trivial
    exact TauCeti.sr_notMem_dihedralRotations (n := 4) 0 hmem
  have hSneBot : S ≠ ⊥ := fun h ↦ by
    have hmem : DihedralGroup.r (1 : ZMod 4) ∈ (⊥ : Subgroup G) :=
      h ▸ TauCeti.r_mem_dihedralRotations (n := 4) 1
    rw [Subgroup.mem_bot] at hmem
    exact absurd hmem (by decide)
  have hg0 : g0 ∉ S := TauCeti.sr_notMem_dihedralRotations (n := 4) 0
  have hfin1 : Module.finrank ℚ (Subgroup.resFDRep S B ⟶ A) = 1 := by
    rw [resFDRep_of_trivial]
    have hinv : Module.finrank ℚ (Representation.invariants A.ρ) = 1 := by
      have htop : Representation.invariants A.ρ = ⊤ :=
        Submodule.eq_top_iff'.mpr fun x ↦ by
          rw [Representation.mem_invariants]
          intro g
          simp [A]
      rw [htop, finrank_top]
      exact Module.finrank_self ℚ
    rw [← hinv]
    exact finrank_hom_trivial_eq_finrank_invariants A
  have hdim : Module.finrank ℚ (Representation.IntertwiningMap B.ρ
      (Representation.coind S.subtype ((forget₂ (FDRep ℚ S) (Rep ℚ S)).obj A).ρ)) = 1 := by
    rw [finrank_coind_intertwining_eq_finrank_resFDRep_hom A B, hfin1]
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 : ((𝟙 (A : FDRep ℚ S) : A ⟶ A)).hom.hom.hom (1 : ℚ) = 0 := by
      change f.hom.hom.hom (1 : ℚ) = 0
      rw [h0]
      rfl
    simp at h1
  have hcoind_ne : coindIntertwiningEquivOfResHom A B f ≠ 0 :=
    (coindIntertwiningEquivOfResHom A B).map_ne_zero_iff.mpr hf_ne
  have hcompat := (indFDRepEquivCoind_frobeniusHom_compat A (𝟙 B) f).2.1 (1 : ℚ) g0 g0
  have hrep := rep_indCoindIso_resIndAdjunction_homEquiv_apply
    ((forget₂ (FDRep ℚ S) (Rep ℚ S)).obj A)
    ((forget₂ (FDRep ℚ G) (Rep ℚ G)).obj B)
    ((forget₂ (FDRep ℚ S) (Rep ℚ S)).map f) (1 : ℚ) g0
  have hrep_val :
      ((forget₂ (FDRep ℚ S) (Rep ℚ S)).map f).hom
        (((forget₂ (FDRep ℚ G) (Rep ℚ G)).obj B).ρ g0 (1 : ℚ)) = (1 : ℚ) := rfl
  exact ⟨hSneTop, hSneBot, hg0, hdim, hcoind_ne, hcompat, hrep.trans hrep_val⟩

end SectionFive

end RepresentationTheory.ArtinTopRepUqDualInterop
