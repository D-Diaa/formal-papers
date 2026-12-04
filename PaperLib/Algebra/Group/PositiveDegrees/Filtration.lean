/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Quotient.Basic
public import TauCeti.Algebra.PositiveDegrees.Grading
public import TauCeti.Algebra.PositiveDegrees.Scale

import TauCeti.Algebra.Module.GradedModule.Internal

/-!
# Nonnegative Gradings, Separated Degree Filtrations, and Finite-Cutoff Quotients

This module introduces nonnegative gradings over `TauCeti.PositiveDegrees`, establishes
unconditional separatedness and positive-integer rescaling of the descending filtration by degree
submodules, constructs the canonical linear equivalence between each finite-order quotient
`M ⧸ d.degreeSubmodule ℒ k` and the finite cutoff product `∀ n : d.cutoff k, ℒ n`, and proves
functoriality of degree truncations along morphisms of positive degree structures. All results are
proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.IsNonnegGrading`: nonnegative gradings supported on the allowed monoid of positive
  degree data, extending `TauCeti.IsPositiveGrading` by permitting a nontrivial degree-zero piece.
- `PaperLib.PositiveDegrees.polynomialIntGrade`: the `ℤ`-grading of `R[X]` by monomial degree.
- `PaperLib.PositiveDegrees.truncatedModuleEquivPi`: canonical linear equivalence between the
  order-`k` quotient `M ⧸ d.degreeSubmodule ℒ k` and the finite cutoff product
  `∀ n : d.cutoff k, ℒ n`.
- `PaperLib.PositiveDegreeMap.mapTruncation`: functorial quotient maps between degree truncations
  along morphisms of positive degree data.

## Main results

- `PaperLib.isNonnegGrading_iff`, `PaperLib.IsPositiveGrading.toIsNonnegGrading`,
  `PaperLib.PositiveDegrees.eq_bot_of_degree_neg`: characterization of nonnegative gradings,
  inclusion of positive gradings, and vanishing of strictly negative-degree pieces.
- `PaperLib.PositiveDegrees.iInf_degreeSubmodule_eq_bot`,
  `PaperLib.PositiveDegrees.eq_of_forall_sub_mem_degreeSubmodule`,
  `PaperLib.PositiveDegrees.scale_degreeSubmodule`: unconditional separatedness and
  positive-integer rescaling of the descending filtration by degree submodules.
- `PaperLib.PositiveDegrees.not_isPositiveGrading_polynomialIntGrade`,
  `PaperLib.PositiveDegrees.not_isPositiveGrading_polynomialIntGrade_int`,
  `PaperLib.PositiveDegrees.not_isNonnegGrading_grade_int`: separating witness on `ℤ[X]` between
  `PaperLib.IsNonnegGrading` and `TauCeti.IsPositiveGrading`, together with a Laurent-grading
  negative witness for `PaperLib.IsNonnegGrading`.
- `PaperLib.PositiveDegrees.truncatedModuleEquivPi_mkQ`,
  `PaperLib.PositiveDegrees.truncatedModuleEquivPi_symm_apply`,
  `PaperLib.PositiveDegrees.truncatedModuleEquivPi_factor`: evaluation and transition-compatibility
  laws for finite-cutoff quotient decompositions.
- `PaperLib.PositiveDegreeMap.map_degreeSubmodule_le`,
  `PaperLib.PositiveDegreeMap.mapTruncation_mkQ`,
  `PaperLib.PositiveDegreeMap.factor_mapTruncation`,
  `PaperLib.PositiveDegreeMap.mapTruncation_id`,
  `PaperLib.PositiveDegreeMap.mapTruncation_comp`: filtration preservation, transition
  compatibility, and identity and composition functoriality for
  `PaperLib.PositiveDegreeMap.mapTruncation`.

## References

* [C. Năstăsescu and F. Van Oystaeyen, *Methods of Graded Rings*][nastasescu_vanoystaeyen_2004]
  (2004), Lecture Notes in Mathematics 1836, Springer-Verlag, Berlin, doi:10.1007/b94904.
* [N. Bourbaki, *Algebra I. Chapters 1--3*][bourbaki1989] (1998), Elements of Mathematics,
  Springer-Verlag, Berlin, ISBN 3-540-64243-9.
* [D. Eisenbud, *Commutative Algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer-Verlag, New York, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.
* [M. F. Atiyah and I. G. Macdonald, *Introduction to Commutative Algebra*][atiyah-macdonald]
  (1969), Addison-Wesley Publishing Co., Reading, MA.

## Tags

positive degrees, nonnegative grading, degree filtration, separated filtration, truncated module
-/

public section

namespace PaperLib

open TauCeti (IsPositiveGrading PositiveDegreeMap PositiveDegrees)

/-! ### Filtration separatedness, scaling, and nonnegative gradings -/

section NonnegGrading

variable {N R M : Type*} [AddCommMonoid N] [Semiring R] [AddCommMonoid M] [Module R M]

/-- A family of submodules `ℒ` indexed by `N` is nonnegatively graded with respect to positive
degree data `d` when every piece indexed outside `d.monoid` is trivial (`⊥`), allowing a nontrivial
piece at `0 ∈ d.monoid`. -/
class IsNonnegGrading (d : PositiveDegrees N) (ℒ : N → Submodule R M) : Prop where
  /-- Every homogeneous piece indexed outside the allowed monoid vanishes. -/
  eq_bot_of_notMem : ∀ n, n ∉ d.monoid → ℒ n = ⊥

/-- Characterization of `IsNonnegGrading` by vanishing outside `d.monoid`. -/
@[grind =]
theorem isNonnegGrading_iff (d : PositiveDegrees N) (ℒ : N → Submodule R M) :
    IsNonnegGrading d ℒ ↔ ∀ n, n ∉ d.monoid → ℒ n = ⊥ :=
  ⟨fun h ↦ h.eq_bot_of_notMem, fun h ↦ ⟨h⟩⟩

/-- Every positively graded submodule family is nonnegatively graded. -/
instance IsPositiveGrading.toIsNonnegGrading {d : PositiveDegrees N} {ℒ : N → Submodule R M}
    [IsPositiveGrading d ℒ] : IsNonnegGrading d ℒ where
  eq_bot_of_notMem n hn := IsPositiveGrading.eq_bot (d := d) (ℒ := ℒ) n (Or.inl hn)

end NonnegGrading

namespace PositiveDegrees

section SemiringFiltration

variable {N R M : Type*} [AddCommMonoid N] [Semiring R] [AddCommMonoid M] [Module R M]
  (d : PositiveDegrees N) (ℒ : N → Submodule R M)

/-- In a nonnegatively graded family, any piece of strictly negative degree vanishes. -/
theorem eq_bot_of_degree_neg [IsNonnegGrading d ℒ] {n : N} (hn : d.degree n < 0) :
    ℒ n = ⊥ := by
  by_cases h : n ∈ d.monoid
  · exact absurd hn (not_lt.mpr (d.degree_nonneg h))
  · exact IsNonnegGrading.eq_bot_of_notMem n h

/-- Scaling the degree functional by a positive natural number `c` rescales the degree submodule
cutoff by `k / c`. -/
@[simp]
theorem scale_degreeSubmodule (c : ℕ) [NeZero c] (k : ℕ) :
    (d.scale c).degreeSubmodule ℒ k = d.degreeSubmodule ℒ (k / c) := by
  rw [TauCeti.PositiveDegrees.degreeSubmodule_def, TauCeti.PositiveDegrees.degreeSubmodule_def]
  exact le_antisymm
    (iSup_le fun n ↦ le_iSup_of_le ⟨n.1, (d.lt_scale_degree_iff c).mp n.2⟩ le_rfl)
    (iSup_le fun n ↦ le_iSup_of_le ⟨n.1, (d.lt_scale_degree_iff c).mpr n.2⟩ le_rfl)

/-- For any internal `N`-graded module (with no restriction on the support of `ℒ`), the
intersection of all degree submodules is trivial. -/
theorem iInf_degreeSubmodule_eq_bot [DecidableEq N] [DirectSum.Decomposition ℒ] :
    (⨅ k : ℕ, d.degreeSubmodule ℒ k) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  refine (DirectSum.decompose ℒ).injective (DirectSum.ext fun n ↦ Subtype.ext ?_)
  rw [DirectSum.decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  exact (d.mem_degreeSubmodule_iff ℒ).mp ((Submodule.mem_iInf _).mp hx (d.degree n).toNat) n
    (Int.self_le_toNat _)

end SemiringFiltration

section RingSeparated

variable {N R M : Type*} [AddCommMonoid N] [Ring R] [AddCommGroup M] [Module R M]
  [DecidableEq N] (d : PositiveDegrees N) (ℒ : N → Submodule R M) [DirectSum.Decomposition ℒ]

/-- Two elements of an internally `N`-graded module whose difference lies in every degree submodule
are equal. -/
theorem eq_of_forall_sub_mem_degreeSubmodule {x y : M}
    (h : ∀ k : ℕ, x - y ∈ d.degreeSubmodule ℒ k) : x = y := by
  rw [← sub_eq_zero, ← Submodule.mem_bot R, ← iInf_degreeSubmodule_eq_bot d ℒ,
    Submodule.mem_iInf]
  exact h

end RingSeparated

section PolynomialWitness

open Polynomial

/-- The `ℤ`-indexed monomial-degree grading on `R[X]`, given by the natural-degree grading
on `AddMonoidAlgebra R ℕ`. -/
noncomputable def polynomialIntGrade (R : Type*) [CommSemiring R] (n : ℤ) :
    Submodule R R[X] :=
  AddMonoidAlgebra.gradeBy R (Nat.castAddMonoidHom ℤ) n

/-- Unfolding equation for `polynomialIntGrade`. -/
theorem polynomialIntGrade_def (R : Type*) [CommSemiring R] (n : ℤ) :
    polynomialIntGrade R n =
      AddMonoidAlgebra.gradeBy R (Nat.castAddMonoidHom ℤ) n := by
  rfl

/-- Membership in `polynomialIntGrade R n` means every exponent in `p.support` casts to `n`. -/
@[grind =]
theorem mem_polynomialIntGrade_iff {R : Type*} [CommSemiring R] {n : ℤ} {p : R[X]} :
    p ∈ polynomialIntGrade R n ↔ ∀ m ∈ p.support, (m : ℤ) = n := by
  rw [polynomialIntGrade_def, AddMonoidAlgebra.mem_gradeBy_iff]
  exact ⟨fun h m hm ↦ h hm, fun h _ hm ↦ h _ hm⟩

/-- Multiplication of monomials respects integer degrees on `R[X]`. -/
noncomputable instance instGradedMonoidPolynomialIntGrade (R : Type*) [CommSemiring R] :
    SetLike.GradedMonoid (polynomialIntGrade R) where
  one_mem := by
    rw [polynomialIntGrade_def]
    exact SetLike.one_mem_graded _
  mul_mem _ _ _ _ ha hb := by
    rw [polynomialIntGrade_def] at ha hb ⊢
    exact SetLike.mul_mem_graded ha hb

/-- Internal direct-sum property of `polynomialIntGrade R` on `R[X]`. -/
theorem isInternal_polynomialIntGrade (R : Type*) [CommSemiring R] :
    DirectSum.IsInternal (polynomialIntGrade R) :=
  AddMonoidAlgebra.gradeBy.isInternal _

/-- `R[X]` is internally `ℤ`-graded by `polynomialIntGrade R`. -/
noncomputable instance instGradedAlgebraPolynomialIntGrade (R : Type*) [CommSemiring R] :
    GradedAlgebra (polynomialIntGrade R) :=
  DirectSum.IsInternal.gradedAlgebra (isInternal_polynomialIntGrade R)

/-- The monomial-degree `ℤ`-grading on `R[X]` is nonnegatively graded over
`TauCeti.PositiveDegrees.nonnegIntegers`. -/
instance instIsNonnegGradingPolynomialIntGrade (R : Type*) [CommSemiring R] :
    IsNonnegGrading TauCeti.PositiveDegrees.nonnegIntegers (polynomialIntGrade R) where
  eq_bot_of_notMem n hn := by
    rw [TauCeti.PositiveDegrees.mem_nonnegIntegers_monoid] at hn
    refine eq_bot_iff.mpr fun p hp ↦ (Submodule.mem_bot R).mpr ?_
    rw [← support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro m hm
    have hmn := mem_polynomialIntGrade_iff.mp hp m hm
    omega

/-- Over any nontrivial commutative semiring `R`, the monomial-degree `ℤ`-grading on `R[X]` is not
positively graded over `TauCeti.PositiveDegrees.nonnegIntegers` because `1` is nonzero in degree
`0`. -/
theorem not_isPositiveGrading_polynomialIntGrade (R : Type*) [CommSemiring R] [Nontrivial R] :
    ¬ IsPositiveGrading TauCeti.PositiveDegrees.nonnegIntegers
      (polynomialIntGrade R) := fun _ ↦ by
  have h1 : (1 : R[X]) ∈ polynomialIntGrade R 0 := SetLike.one_mem_graded _
  rw [IsPositiveGrading.eq_bot (d := TauCeti.PositiveDegrees.nonnegIntegers)
    (ℒ := polynomialIntGrade R) 0 (Or.inr rfl), Submodule.mem_bot] at h1
  exact one_ne_zero h1

/-- Separating witness on `ℤ[X]`: `polynomialIntGrade ℤ` is nonnegatively graded over
`TauCeti.PositiveDegrees.nonnegIntegers` while failing `TauCeti.IsPositiveGrading`. -/
theorem not_isPositiveGrading_polynomialIntGrade_int :
    IsNonnegGrading TauCeti.PositiveDegrees.nonnegIntegers (polynomialIntGrade ℤ) ∧
      ¬ IsPositiveGrading TauCeti.PositiveDegrees.nonnegIntegers (polynomialIntGrade ℤ) :=
  ⟨inferInstance, not_isPositiveGrading_polynomialIntGrade ℤ⟩

/-- Negative witness for `IsNonnegGrading`: the Laurent grading `AddMonoidAlgebra.grade ℤ` on
`AddMonoidAlgebra ℤ ℤ` is not nonnegatively graded over
`TauCeti.PositiveDegrees.nonnegIntegers`. -/
theorem not_isNonnegGrading_grade_int :
    ¬ IsNonnegGrading TauCeti.PositiveDegrees.nonnegIntegers
      (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ)) := fun _ ↦ by
  have hmem := AddMonoidAlgebra.single_mem_grade (-1 : ℤ) (1 : ℤ)
  have hbot : (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ)) (-1) = ⊥ :=
    IsNonnegGrading.eq_bot_of_notMem (d := TauCeti.PositiveDegrees.nonnegIntegers)
      (ℒ := (AddMonoidAlgebra.grade ℤ : ℤ → Submodule ℤ (AddMonoidAlgebra ℤ ℤ))) (-1) (by simp)
  rw [hbot, Submodule.mem_bot] at hmem
  simpa using congrArg (fun f : AddMonoidAlgebra ℤ ℤ ↦ f.coeff (-1)) hmem

end PolynomialWitness

/-! ### Finite-cutoff quotient decomposition and truncation functoriality -/

section TruncatedModule

variable {N R M : Type*} [AddCommMonoid N] [Ring R] [AddCommGroup M] [Module R M]
  [DecidableEq N] (d : PositiveDegrees N) (ℒ : N → Submodule R M)
  [DirectSum.Decomposition ℒ] [IsNonnegGrading d ℒ]

/-- Homogeneous projection induces an `R`-linear equivalence between the order-`k` quotient
`M ⧸ d.degreeSubmodule ℒ k` of a nonnegatively graded module and the finite product
`∀ n : d.cutoff k, ℒ n` over the degree cutoff. -/
noncomputable def truncatedModuleEquivPi (k : ℕ) :
    (M ⧸ d.degreeSubmodule ℒ k) ≃ₗ[R] ∀ n : d.cutoff k, ℒ n :=
  let _ := d.cutoffFintype k
  LinearEquiv.ofLinearMap
    ((d.degreeSubmodule ℒ k).liftQ
      (LinearMap.pi fun n : d.cutoff k ↦
        (DirectSum.component R N (fun m ↦ ℒ m) n.1).comp
          (DirectSum.decomposeLinearEquiv ℒ).toLinearMap)
      (fun x hx ↦ LinearMap.mem_ker.mpr <| funext fun n ↦ Subtype.ext <|
        (d.mem_degreeSubmodule_iff ℒ).mp hx n.1 (d.mem_cutoff.mp n.2).2))
    (∑ n : d.cutoff k,
      (d.degreeSubmodule ℒ k).mkQ.comp ((ℒ n.1).subtype.comp (LinearMap.proj n)))
    (LinearMap.ext fun y ↦ funext fun m ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.sum_apply,
        LinearMap.proj_apply, Submodule.coe_subtype, LinearMap.id_apply]
      rw [← map_sum (d.degreeSubmodule ℒ k).mkQ, Submodule.mkQ_apply, Submodule.liftQ_apply]
      apply Subtype.ext
      change (DirectSum.decompose ℒ (∑ n : d.cutoff k, (y n : M)) m.1 : M) = (y m : M)
      rw [DirectSum.decompose_sum, DirectSum.sum_apply, Submodule.coe_sum, Finset.sum_eq_single m]
      · exact DirectSum.decompose_of_mem_same ℒ (y m).2
      · exact fun n _ hnm ↦ DirectSum.decompose_of_mem_ne ℒ (y n).2 (Subtype.val_injective.ne hnm)
      · exact fun hm ↦ absurd (Finset.mem_univ m) hm)
    ((d.degreeSubmodule ℒ k).quot_hom_ext _ LinearMap.id fun x ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.liftQ_apply,
        LinearMap.sum_apply, LinearMap.proj_apply, Submodule.coe_subtype, LinearMap.id_apply]
      rw [← map_sum (d.degreeSubmodule ℒ k).mkQ, Submodule.mkQ_apply,
        eq_comm, Submodule.Quotient.eq, d.mem_degreeSubmodule_iff ℒ]
      intro m hm
      rw [DirectSum.decompose_sub, DirectSum.decompose_sum, DirectSum.sub_apply,
        DirectSum.sum_apply, Submodule.coe_sub, Submodule.coe_sum]
      by_cases hmP : m ∈ d.monoid
      · let m₀ : d.cutoff k := ⟨m, d.mem_cutoff.mpr ⟨hmP, hm⟩⟩
        rw [Finset.sum_eq_single m₀]
        · change (DirectSum.decompose ℒ x m : M) -
            (DirectSum.decompose ℒ (DirectSum.decompose ℒ x m : M) m : M) = 0
          rw [DirectSum.decompose_of_mem_same ℒ (DirectSum.decompose ℒ x m).2, sub_self]
        · intro n _ hnm
          change (DirectSum.decompose ℒ (DirectSum.decompose ℒ x n.1 : M) m : M) = 0
          exact DirectSum.decompose_of_mem_ne ℒ (DirectSum.decompose ℒ x n.1).2
            (Subtype.val_injective.ne hnm)
        · exact fun hm₀ ↦ absurd (Finset.mem_univ m₀) hm₀
      · have hbot : ℒ m = ⊥ := IsNonnegGrading.eq_bot_of_notMem m hmP
        have hz : ∀ y : ℒ m, (y : M) = 0 := fun y ↦ (Submodule.mem_bot R).mp (hbot ▸ y.2)
        rw [hz (DirectSum.decompose ℒ x m), Finset.sum_eq_zero (fun _ _ ↦ hz _), sub_zero])

/-- Evaluating `truncatedModuleEquivPi` on a quotient class `Submodule.Quotient.mk x` extracts its
homogeneous component `DirectSum.decompose ℒ x n.1` at each `n : d.cutoff k`. -/
@[simp, grind =]
theorem truncatedModuleEquivPi_mkQ (k : ℕ) (x : M) (n : d.cutoff k) :
    truncatedModuleEquivPi d ℒ k (Submodule.Quotient.mk x) n = DirectSum.decompose ℒ x n.1 := by
  rfl

/-- Evaluating `(truncatedModuleEquivPi d ℒ k).symm` on a cutoff tuple sums the quotient classes of
its components modulo `d.degreeSubmodule ℒ k`. -/
@[simp, grind =]
theorem truncatedModuleEquivPi_symm_apply (k : ℕ) (y : ∀ n : d.cutoff k, ℒ n) :
    (truncatedModuleEquivPi d ℒ k).symm y =
      ∑ n : d.cutoff k, Submodule.Quotient.mk (y n : M) := by
  simp [truncatedModuleEquivPi]

/-- Transition maps `Submodule.factor` between degree-submodule quotients act as restriction of
cutoff tuples under `truncatedModuleEquivPi`. -/
@[simp]
theorem truncatedModuleEquivPi_factor {k l : ℕ} (h : k ≤ l) (z : M ⧸ d.degreeSubmodule ℒ l)
    (n : d.cutoff k) :
    truncatedModuleEquivPi d ℒ k (Submodule.factor (d.degreeSubmodule_antitone ℒ h) z) n =
      truncatedModuleEquivPi d ℒ l z ⟨n.1, d.cutoff_mono h n.2⟩ := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

end TruncatedModule

end PositiveDegrees

namespace PositiveDegreeMap

section MapDegreeSubmodule

variable {N N' R M M' : Type*} [AddCommMonoid N] [AddCommMonoid N']
  [Semiring R] [AddCommMonoid M] [AddCommMonoid M'] [Module R M] [Module R M']
  {d : PositiveDegrees N} {e : PositiveDegrees N'}

/-- A linear map sending each homogeneous piece `ℒ n` into `ℳ (T n)` along a positive degree map
`T` maps the source degree submodule at `T.modulus k` into the target degree submodule at `k`. -/
theorem map_degreeSubmodule_le (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) (k : ℕ) :
    (d.degreeSubmodule ℒ (T.modulus k)).map f ≤ e.degreeSubmodule ℳ k := by
  rw [TauCeti.PositiveDegrees.degreeSubmodule_def, Submodule.map_iSup]
  refine iSup_le fun n ↦ ?_
  by_cases hn : n.1 ∈ d.monoid
  · exact Submodule.map_le_iff_le_comap.mpr fun x hx ↦
      e.le_degreeSubmodule ℳ (T.degree_gt k hn n.2) (hf n.1 x hx)
  · rw [IsNonnegGrading.eq_bot_of_notMem (d := d) (ℒ := ℒ) n.1 hn, Submodule.map_bot]
    exact bot_le

end MapDegreeSubmodule

section MapTruncation

variable {N N' N'' R M M' M'' : Type*}
  [AddCommMonoid N] [AddCommMonoid N'] [AddCommMonoid N'']
  [Ring R] [AddCommGroup M] [AddCommGroup M'] [AddCommGroup M'']
  [Module R M] [Module R M'] [Module R M'']
  {d : PositiveDegrees N} {e : PositiveDegrees N'} {g : PositiveDegrees N''}

/-- The quotient `R`-linear map `(M ⧸ d.degreeSubmodule ℒ (T.modulus k)) →ₗ[R]
(M' ⧸ e.degreeSubmodule ℳ k)` induced by a homogeneous linear map along `T`. -/
def mapTruncation (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) (k : ℕ) :
    (M ⧸ d.degreeSubmodule ℒ (T.modulus k)) →ₗ[R] (M' ⧸ e.degreeSubmodule ℳ k) :=
  Submodule.mapQ (d.degreeSubmodule ℒ (T.modulus k)) (e.degreeSubmodule ℳ k) f
    (Submodule.map_le_iff_le_comap.mp (map_degreeSubmodule_le T f hf k))

/-- Unfolding equation expressing `mapTruncation` via `Submodule.mapQ`. -/
theorem mapTruncation_def (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) (k : ℕ) :
    mapTruncation T f hf k =
      Submodule.mapQ (d.degreeSubmodule ℒ (T.modulus k)) (e.degreeSubmodule ℳ k) f
        (Submodule.map_le_iff_le_comap.mp (map_degreeSubmodule_le T f hf k)) := by
  rfl

/-- `mapTruncation T f hf k` sends the quotient class of `x : M` to the quotient class of `f x`. -/
@[simp, grind =]
theorem mapTruncation_mkQ (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) (k : ℕ) (x : M) :
    mapTruncation T f hf k (Submodule.Quotient.mk x) = Submodule.Quotient.mk (f x) := by
  rfl

/-- Truncation maps commute with `Submodule.factor` transitions across `k ≤ l`. -/
theorem factor_mapTruncation (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} [IsNonnegGrading d ℒ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n)) {k l : ℕ} (h : k ≤ l)
    (z : M ⧸ d.degreeSubmodule ℒ (T.modulus l)) :
    Submodule.factor (e.degreeSubmodule_antitone ℳ h) (mapTruncation T f hf l z) =
      mapTruncation T f hf k
        (Submodule.factor (d.degreeSubmodule_antitone ℒ (T.monotone_modulus h)) z) := by
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rfl

/-- The identity positive degree map and identity linear map induce the identity on each
truncation. -/
@[simp]
theorem mapTruncation_id (d : PositiveDegrees N) (ℒ : N → Submodule R M) [IsNonnegGrading d ℒ]
    (k : ℕ) :
    mapTruncation (TauCeti.PositiveDegreeMap.id d) (ℳ := ℒ) (LinearMap.id : M →ₗ[R] M)
      (fun _ _ hx ↦ by rwa [TauCeti.PositiveDegreeMap.id_apply]) k =
      (Submodule.quotEquivOfEq _ _ (by rw [TauCeti.PositiveDegreeMap.id_modulus])).toLinearMap :=
  LinearMap.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl

/-- Functoriality of `mapTruncation` under composition of positive degree maps and linear maps. -/
theorem mapTruncation_comp (U : PositiveDegreeMap e g) (T : PositiveDegreeMap d e)
    {ℒ : N → Submodule R M} {ℳ : N' → Submodule R M'} {𝒩 : N'' → Submodule R M''}
    [IsNonnegGrading d ℒ] [IsNonnegGrading e ℳ]
    (f : M →ₗ[R] M') (hf : ∀ n x, x ∈ ℒ n → f x ∈ ℳ (T n))
    (f' : M' →ₗ[R] M'') (hf' : ∀ m y, y ∈ ℳ m → f' y ∈ 𝒩 (U m)) (k : ℕ) :
    mapTruncation (U.comp T) (ℳ := 𝒩) (f'.comp f)
      (fun n x hx ↦ by
        rw [TauCeti.PositiveDegreeMap.comp_apply]
        exact hf' (T n) (f x) (hf n x hx)) k =
      (mapTruncation U f' hf' k).comp
        ((mapTruncation T f hf (U.modulus k)).comp
          (Submodule.quotEquivOfEq _ _
            (by rw [TauCeti.PositiveDegreeMap.comp_modulus])).toLinearMap) :=
  LinearMap.ext fun z ↦ by
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rfl

end MapTruncation

end PositiveDegreeMap

end PaperLib
