/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.CharacteristicClass.SteenrodSquare
public import PaperLib.RingTheory.GradedAlgebra.Noetherian
public import PaperLib.Algebra.Superalgebra.HomogeneousIdeal
public import TauCeti.Algebra.MonoidAlgebra.Grading
public import TauCeti.LinearAlgebra.Graded.ExtendByZero

/-!
# Strongly Group-Graded Rings and Dade's Submodule Correspondence

This module formalizes strongly group-graded rings and algebras together with Dade's 1980 lattice
correspondence between degree-zero submodules and homogeneous submodules, building on
`PaperLib.RingTheory.GradedAlgebra.Noetherian`, `TauCeti.homogeneousUnitDegrees`,
`TauCeti.ShiftClassGroup`, and `TauCeti.Graded.extendByZero`, all proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Complete lattice of homogeneous submodules and canonical `𝒜 0`-action**:
   `PaperLib.SetLike.GradeZero.instModuleGradedSMul` and
   `PaperLib.HomogeneousSubmodule.instCompleteLattice`.
2. **Strongly group-graded rings, algebras, and unit-partition criteria**:
   `PaperLib.GradedRing.IsStronglyGraded`, `PaperLib.GradedAlgebra.IsStronglyGraded`, their
   equivalence, four-way `List.TFAE` characterizations (`PaperLib.GradedRing.isStronglyGraded_tfae`,
   `PaperLib.GradedAlgebra.isStronglyGraded_tfae`), and bridges from
   `TauCeti.homogeneousUnitDegrees` and `TauCeti.ShiftClassGroup`.
3. **Dade's submodule and ideal lattice isomorphisms**:
   `PaperLib.HomogeneousSubmodule.gradeZeroSlice`, `PaperLib.HomogeneousSubmodule.induceGradeZero`,
   unconditional degree-`g` and unit identities, counit
   `PaperLib.HomogeneousSubmodule.induceGradeZero_gradeZeroSlice`, and
   `PaperLib.HomogeneousSubmodule.dadeOrderIso` / `PaperLib.HomogeneousIdeal.dadeOrderIso`,
   transferring graded chain, local, and simplicity properties between `A` and `𝒜 0`.
4. **Univariate polynomial grading obstruction**:
   `PaperLib.Polynomial.not_isStronglyGraded_extendByZero` showing that `R[X]` extended by zero
   to `ℤ` is not strongly graded for `[Nontrivial R]`.

## Main definitions

* `PaperLib.SetLike.GradeZero.instModuleGradedSMul`: canonical left `𝒜 0`-module structure on
  each homogeneous component `ℳ i` of a graded module.
* `PaperLib.HomogeneousSubmodule.instCompleteLattice`: complete lattice structure on
  `HomogeneousSubmodule 𝒜 ℳ`.
* `PaperLib.GradedRing.IsStronglyGraded`, `PaperLib.GradedAlgebra.IsStronglyGraded`: strong
  `G`-grading predicates for graded semirings and `R`-algebras.
* `PaperLib.HomogeneousSubmodule.gradeZeroSlice`,
  `PaperLib.HomogeneousSubmodule.induceGradeZero`: degree-zero slice and induced homogeneous
  submodule functors.
* `PaperLib.HomogeneousSubmodule.dadeOrderIso`, `PaperLib.HomogeneousIdeal.dadeOrderIso`: Dade's
  order isomorphisms `Submodule (𝒜 0) (ℳ 0) ≃o HomogeneousSubmodule 𝒜 ℳ` and
  `Ideal (𝒜 0) ≃o HomogeneousIdeal 𝒜`.

## Main results

* `PaperLib.Submodule.smul_homogeneous_element_mem_of_mem`,
  `PaperLib.Submodule.isHomogeneous_span_of_gradedSMul`,
  `PaperLib.Submodule.isHomogeneous_iff_exists`, `PaperLib.Submodule.IsHomogeneous.iSup`:
  spanning characterization and supremum closure of homogeneous submodules.
* `PaperLib.GradedRing.isStronglyGraded_tfae`, `PaperLib.GradedAlgebra.isStronglyGraded_tfae`,
  `PaperLib.GradedAlgebra.isStronglyGraded_iff_gradedRing`: four-way `List.TFAE` characterizations
  of strong grading.
* `PaperLib.GradedRing.isStronglyGraded_of_forall_exists_isUnit_mem`,
  `PaperLib.GradedRing.isStronglyGraded_of_homogeneousUnitDegrees_eq_top`,
  `PaperLib.GradedRing.isStronglyGraded_of_subsingleton_shiftClassGroup`,
  `PaperLib.AddMonoidAlgebra.isStronglyGraded_gradeBy_of_surjective`,
  `PaperLib.AddMonoidAlgebra.isStronglyGraded_grade`: unit-degree and group-algebra criteria.
* `PaperLib.HomogeneousSubmodule.mem_induceGradeZero_and_mem_iff`,
  `PaperLib.HomogeneousSubmodule.induceGradeZero_inf_grade_eq`,
  `PaperLib.HomogeneousSubmodule.gradeZeroSlice_induceGradeZero`,
  `PaperLib.HomogeneousSubmodule.induceGradeZero_gradeZeroSlice`: unit, counit, and degree-`g`
  identities for Dade's correspondence.
* `PaperLib.HomogeneousIdeal.isMaximal_iff_isMaximal_contractGradeZero`,
  `PaperLib.GradedRing.isGradedNoetherian_iff_isNoetherianRing_gradeZero`,
  `PaperLib.GradedRing.isGradedArtinian_iff_isArtinianRing_gradeZero`,
  `PaperLib.GradedRing.isLocal_iff_isLocalRing_gradeZero_of_isStronglyGraded`,
  `PaperLib.GradedRing.isLocal_iff_isLocalRing_gradeZero_of_ring`,
  `PaperLib.GradedRing.isSimpleOrder_homogeneousIdeal_tfae`: transfer of chain, local, and
  simplicity properties between `A` and `𝒜 0`.
* `PaperLib.Polynomial.not_isStronglyGraded_extendByZero`: non-strong grading of `R[X]` extended
  by zero to `ℤ`.

## References

* Everett C. Dade, *Group-graded rings and modules*, Math. Z. **174** (1980), 241–262,
  DOI: `10.1007/bf01161413`.
* Constantin Năstăsescu and Freddy M. J. van Oystaeyen, *Methods of Graded Rings*,
  Lecture Notes in Mathematics **1836**, Springer, Berlin, 2004,
  DOI: `10.1007/b94904`.

## Tags

strongly graded ring, graded module, Dade correspondence, homogeneous submodule, homogeneous ideal
-/

public section

open scoped Polynomial LaurentPolynomial

namespace PaperLib

/-! ### 1. Canonical `𝒜 0`-action on graded module pieces and `HomogeneousSubmodule` lattice -/

namespace SetLike.GradeZero

section GradedSMul
variable {ι σA σM A M : Type*} [AddMonoid ι] [Semiring A] [AddCommMonoid M] [Module A M]
  [SetLike σA A] [AddSubmonoidClass σA A] (𝒜 : ι → σA) [SetLike.GradedMonoid 𝒜]
  [SetLike σM M] [AddSubmonoidClass σM M] (ℳ : ι → σM) [SetLike.GradedSMul 𝒜 ℳ]

/-- Canonical left `𝒜 0`-module structure on each homogeneous piece `ℳ i` of a graded module. -/
scoped instance instModuleGradedSMul (i : ι) : Module (𝒜 0) (ℳ i) where
  smul r x := ⟨(r : A) • (x : M), by
    simpa only [vadd_eq_add, zero_add] using SetLike.GradedSMul.smul_mem (B := ℳ) r.2 x.2⟩
  one_smul x := Subtype.ext (one_smul A (x : M))
  mul_smul r s x := Subtype.ext (mul_smul (r : A) (s : A) (x : M))
  smul_zero r := Subtype.ext (smul_zero (r : A))
  smul_add r x y := Subtype.ext (smul_add (r : A) (x : M) (y : M))
  add_smul r s x := Subtype.ext (add_smul (r : A) (s : A) (x : M))
  zero_smul x := Subtype.ext (zero_smul A (x : M))

/-- Coercing the `𝒜 0`-scalar action on `ℳ i` to `M` is the `A`-scalar action on `M`. -/
@[scoped simp, scoped grind =] theorem coe_smul_gradedSMul {i : ι} (r : 𝒜 0) (x : ℳ i) :
    ((r • x : ℳ i) : M) = (r : A) • (x : M) := rfl

end GradedSMul

end SetLike.GradeZero

section HomogeneousSubmoduleLattice
variable {ιA ιM σA σM A M : Type*} [DecidableEq ιA] [AddMonoid ιA] [Semiring A]
  [SetLike σA A] [AddSubmonoidClass σA A]
  [DecidableEq ιM] [AddCommMonoid M] [Module A M]
  [SetLike σM M] [AddSubmonoidClass σM M] [VAdd ιA ιM]

/-- Every homogeneous component of `a • x` (`x ∈ N` homogeneous) remains in `N : Submodule A M`. -/
theorem Submodule.smul_homogeneous_element_mem_of_mem (𝒜 : ιA → σA) (ℳ : ιM → σM)
    [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {N : Submodule A M} (a : A) {x : M}
    (hx₁ : SetLike.IsHomogeneousElem ℳ x) (hx₂ : x ∈ N) (j : ιM) :
    (DirectSum.decompose ℳ (a • x) j : M) ∈ N := by
  classical
  rw [← DirectSum.sum_support_decompose 𝒜 a, Finset.sum_smul, DirectSum.decompose_sum,
    DirectSum.sum_apply, AddSubmonoidClass.coe_finsetSum]
  refine N.sum_mem fun k _ ↦ ?_
  obtain ⟨i, hi⟩ := hx₁
  have hmem : (DirectSum.decompose 𝒜 a k : A) • x ∈ ℳ (k +ᵥ i) :=
    SetLike.GradedSMul.smul_mem (SetLike.coe_mem _) hi
  rw [DirectSum.decompose_of_mem ℳ hmem, DirectSum.coe_of_apply]
  split_ifs
  · exact N.smul_mem _ hx₂
  · exact N.zero_mem

/-- The `A`-submodule of `M` spanned by a set of `ℳ`-homogeneous elements is `ℳ`-homogeneous. -/
theorem Submodule.isHomogeneous_span_of_gradedSMul (𝒜 : ιA → σA) (ℳ : ιM → σM)
    [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (s : Set M) (h : ∀ x ∈ s, SetLike.IsHomogeneousElem ℳ x) :
    (Submodule.span A s).IsHomogeneous ℳ := by
  intro j m hm
  rw [Finsupp.span_eq_range_linearCombination, LinearMap.mem_range] at hm
  obtain ⟨c, rfl⟩ := hm
  rw [Finsupp.linearCombination_apply, Finsupp.sum, DirectSum.decompose_sum,
    DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
  refine Submodule.sum_mem _ fun z _ ↦
    Submodule.smul_homogeneous_element_mem_of_mem 𝒜 ℳ (c z) (h z.1 z.2)
      (Submodule.subset_span z.2) j

/-- An `A`-submodule `N` is `ℳ`-homogeneous iff it is spanned over `A` by homogeneous elements. -/
theorem Submodule.isHomogeneous_iff_exists (𝒜 : ιA → σA) (ℳ : ιM → σM)
    [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (N : Submodule A M) :
    N.IsHomogeneous ℳ ↔
      ∃ S : Set {x : M // SetLike.IsHomogeneousElem ℳ x}, N = Submodule.span A ((↑) '' S) := by
  refine ⟨fun hN ↦ ⟨{x | (x : M) ∈ N}, le_antisymm (fun m hm ↦ ?_) ?_⟩, ?_⟩
  · classical
    rw [← DirectSum.sum_support_decompose ℳ m]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.subset_span
      ⟨⟨_, SetLike.isHomogeneousElem_coe _⟩, hN i hm, rfl⟩
  · exact Submodule.span_le.mpr fun _ ⟨_, hx, h⟩ ↦ h ▸ hx
  · rintro ⟨S, rfl⟩
    exact Submodule.isHomogeneous_span_of_gradedSMul 𝒜 ℳ _ (fun _ ⟨x, _, h⟩ ↦ h ▸ x.2)

/-- An indexed supremum of `ℳ`-homogeneous `A`-submodules is `ℳ`-homogeneous. -/
theorem Submodule.IsHomogeneous.iSup (𝒜 : ιA → σA) (ℳ : ιM → σM)
    [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    {κ : Sort*} {f : κ → Submodule A M} (hf : ∀ k, (f k).IsHomogeneous ℳ) :
    (⨆ k, f k).IsHomogeneous ℳ := by
  simp_rw [Submodule.isHomogeneous_iff_exists 𝒜 ℳ] at hf ⊢
  choose T hT using hf
  exact ⟨⋃ k, T k, by simp_rw [Set.image_iUnion, Submodule.span_iUnion, ← hT]⟩

namespace HomogeneousSubmodule

section Lattice
variable {𝒜 : ιA → σA} {ℳ : ιM → σM} [GradedRing 𝒜] [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul 𝒜 ℳ]

/-- The top `A`-submodule `⊤` as a homogeneous submodule. -/
scoped instance instTop : Top (HomogeneousSubmodule 𝒜 ℳ) :=
  ⟨⟨⊤, fun _ _ _ ↦ Submodule.mem_top⟩⟩

/-- The bottom `A`-submodule `⊥` as a homogeneous submodule. -/
scoped instance instBot : Bot (HomogeneousSubmodule 𝒜 ℳ) :=
  ⟨⟨⊥, fun _ _ hm ↦ by rw [Submodule.mem_bot] at hm; simp [hm]⟩⟩

/-- Binary supremum of homogeneous submodules. -/
scoped instance instMax : Max (HomogeneousSubmodule 𝒜 ℳ) :=
  ⟨fun N₁ N₂ ↦ ⟨N₁.toSubmodule ⊔ N₂.toSubmodule, by
    obtain ⟨S₁, h₁⟩ := (Submodule.isHomogeneous_iff_exists 𝒜 ℳ _).mp N₁.isHomogeneous
    obtain ⟨S₂, h₂⟩ := (Submodule.isHomogeneous_iff_exists 𝒜 ℳ _).mp N₂.isHomogeneous
    exact (Submodule.isHomogeneous_iff_exists 𝒜 ℳ _).mpr
      ⟨S₁ ∪ S₂, by rw [h₁, h₂, Set.image_union, Submodule.span_union]⟩⟩⟩

/-- Binary infimum of homogeneous submodules. -/
scoped instance instMin : Min (HomogeneousSubmodule 𝒜 ℳ) :=
  ⟨fun N₁ N₂ ↦ ⟨N₁.toSubmodule ⊓ N₂.toSubmodule,
    fun i _ hm ↦ ⟨N₁.isHomogeneous i hm.1, N₂.isHomogeneous i hm.2⟩⟩⟩

/-- Arbitrary supremum of homogeneous submodules. -/
scoped instance instSupSet : SupSet (HomogeneousSubmodule 𝒜 ℳ) :=
  ⟨fun s₀ ↦ ⟨⨆ s ∈ s₀, s.toSubmodule,
    Submodule.IsHomogeneous.iSup 𝒜 ℳ fun s ↦
      Submodule.IsHomogeneous.iSup 𝒜 ℳ fun _ ↦ s.isHomogeneous⟩⟩

/-- Arbitrary infimum of homogeneous submodules. -/
scoped instance instInfSet : InfSet (HomogeneousSubmodule 𝒜 ℳ) :=
  ⟨fun S ↦ ⟨⨅ s ∈ S, s.toSubmodule, fun i _ hx ↦ by
    simp only [Submodule.mem_iInf] at hx ⊢; exact fun s hs ↦ s.isHomogeneous i (hx s hs)⟩⟩

/-- Order on `HomogeneousSubmodule 𝒜 ℳ` is induced by inclusion of underlying submodules. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_le_toSubmodule_iff {N₁ N₂ : HomogeneousSubmodule 𝒜 ℳ} :
    N₁.toSubmodule ≤ N₂.toSubmodule ↔ N₁ ≤ N₂ := Iff.rfl

/-- Underlying submodule of `⊤ : HomogeneousSubmodule 𝒜 ℳ`. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_top : (⊤ : HomogeneousSubmodule 𝒜 ℳ).toSubmodule = ⊤ := rfl

/-- Underlying submodule of `⊥ : HomogeneousSubmodule 𝒜 ℳ`. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_bot : (⊥ : HomogeneousSubmodule 𝒜 ℳ).toSubmodule = ⊥ := rfl

/-- Underlying submodule of a binary supremum `N₁ ⊔ N₂` of homogeneous submodules. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_sup (N₁ N₂ : HomogeneousSubmodule 𝒜 ℳ) :
    (N₁ ⊔ N₂).toSubmodule = N₁.toSubmodule ⊔ N₂.toSubmodule := rfl

/-- Underlying submodule of a binary infimum `N₁ ⊓ N₂` of homogeneous submodules. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_inf (N₁ N₂ : HomogeneousSubmodule 𝒜 ℳ) :
    (N₁ ⊓ N₂).toSubmodule = N₁.toSubmodule ⊓ N₂.toSubmodule := rfl

/-- Underlying submodule of a set supremum `sSup S` of homogeneous submodules. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_sSup (S : Set (HomogeneousSubmodule 𝒜 ℳ)) :
    (sSup S).toSubmodule = ⨆ s ∈ S, s.toSubmodule := rfl

/-- Underlying submodule of a set infimum `sInf S` of homogeneous submodules. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_sInf (S : Set (HomogeneousSubmodule 𝒜 ℳ)) :
    (sInf S).toSubmodule = ⨅ s ∈ S, s.toSubmodule := rfl

/-- A homogeneous submodule equals `⊤` if and only if its underlying submodule equals `⊤`. -/
@[scoped simp] theorem eq_top_iff (N : HomogeneousSubmodule 𝒜 ℳ) : N = ⊤ ↔ N.toSubmodule = ⊤ :=
  (_root_.HomogeneousSubmodule.toSubmodule_injective 𝒜 ℳ).eq_iff.symm

/-- A homogeneous submodule equals `⊥` if and only if its underlying submodule equals `⊥`. -/
@[scoped simp] theorem eq_bot_iff (N : HomogeneousSubmodule 𝒜 ℳ) : N = ⊥ ↔ N.toSubmodule = ⊥ :=
  (_root_.HomogeneousSubmodule.toSubmodule_injective 𝒜 ℳ).eq_iff.symm

/-- Complete lattice structure on `HomogeneousSubmodule 𝒜 ℳ`, induced along `toSubmodule`. -/
scoped instance instCompleteLattice : CompleteLattice (HomogeneousSubmodule 𝒜 ℳ) :=
  (_root_.HomogeneousSubmodule.toSubmodule_injective 𝒜 ℳ).completeLattice _
    .rfl .rfl toSubmodule_sup toSubmodule_inf toSubmodule_sSup toSubmodule_sInf
    toSubmodule_top toSubmodule_bot

/-- Underlying submodule of an indexed supremum `⨆ i, s i` of homogeneous submodules. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_iSup {κ : Sort*} (s : κ → HomogeneousSubmodule 𝒜 ℳ) :
    (⨆ i, s i).toSubmodule = ⨆ i, (s i).toSubmodule := by rw [iSup, toSubmodule_sSup, iSup_range]

/-- Underlying submodule of an indexed infimum `⨅ i, s i` of homogeneous submodules. -/
@[scoped simp, scoped grind =]
theorem toSubmodule_iInf {κ : Sort*} (s : κ → HomogeneousSubmodule 𝒜 ℳ) :
    (⨅ i, s i).toSubmodule = ⨅ i, (s i).toSubmodule := by rw [iInf, toSubmodule_sInf, iInf_range]

end Lattice

end HomogeneousSubmodule

end HomogeneousSubmoduleLattice

/-! ### 2. Strongly group-graded rings, algebras, and unit-partition criteria -/

namespace GradedRing

section Defs
variable {G σ A : Type*} [Add G] [Semiring A] [SetLike σ A]

/-- `𝒜 : G → σ` is **strongly graded** if `𝒜 (g + h)` lies in the additive closure of `𝒜 g * 𝒜 h`
for all `g, h : G`. -/
@[expose] def IsStronglyGraded (𝒜 : G → σ) : Prop :=
  ∀ g h : G, ∀ x ∈ 𝒜 (g + h),
    x ∈ AddSubmonoid.closure {z : A | ∃ a ∈ 𝒜 g, ∃ b ∈ 𝒜 h, a * b = z}

/-- Characterization of `PaperLib.GradedRing.IsStronglyGraded` via additive closure of pairwise
products. -/
@[grind =] theorem isStronglyGraded_iff {𝒜 : G → σ} : IsStronglyGraded 𝒜 ↔
    ∀ g h : G, ∀ x ∈ 𝒜 (g + h),
      x ∈ AddSubmonoid.closure {z : A | ∃ a ∈ 𝒜 g, ∃ b ∈ 𝒜 h, a * b = z} := Iff.rfl

end Defs

/-- If `1 ∈ AddSubmonoid.closure {a * b | a ∈ 𝒜 g, b ∈ 𝒜 (-g)}`, then every `x ∈ ℳ (g + h)` lies
in `AddSubmonoid.closure {a • m | a ∈ 𝒜 g, m ∈ ℳ h}`. -/
theorem mem_closure_smul_of_one_mem_closure {G σ A : Type*} [AddGroup G] [Semiring A] [SetLike σ A]
    {𝒜 : G → σ} {g : G}
    (hone : (1 : A) ∈ AddSubmonoid.closure {z : A | ∃ a ∈ 𝒜 g, ∃ b ∈ 𝒜 (-g), a * b = z})
    {M σM : Type*} [AddCommMonoid M] [Module A M] [SetLike σM M]
    (ℳ : G → σM) [SetLike.GradedSMul 𝒜 ℳ] {h : G} {x : M} (hx : x ∈ ℳ (g + h)) :
    x ∈ AddSubmonoid.closure {z : M | ∃ a ∈ 𝒜 g, ∃ m ∈ ℳ h, a • m = z} := by
  rw [← one_smul A x]
  refine AddSubmonoid.closure_induction (fun _ ⟨a, ha, b, hb, hz⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ hu hv ↦ by rw [add_smul]; exact AddSubmonoid.add_mem _ hu hv) hone
  rw [← hz, mul_smul]
  exact AddSubmonoid.subset_closure ⟨a, ha, b • x,
    by simpa only [vadd_eq_add, neg_add_cancel_left] using SetLike.GradedSMul.smul_mem hb hx, rfl⟩

/-- **Four-way `List.TFAE` for strongly group-graded semirings**: (1) `IsStronglyGraded 𝒜`,
(2) `𝒜 0 ⊆ closure (𝒜 g * 𝒜 (-g))`, (3) `1 ∈ closure (𝒜 g * 𝒜 (-g))`, and (4) universal module
generation `ℳ (g + h) ⊆ closure (𝒜 g • ℳ h)`. -/
theorem isStronglyGraded_tfae.{u, v} {G : Type*} {σ : Type v} {A : Type u}
    [DecidableEq G] [AddGroup G] [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A]
    (𝒜 : G → σ) [GradedRing 𝒜] :
    List.TFAE
      [IsStronglyGraded 𝒜,
       ∀ g : G, ∀ x ∈ 𝒜 0,
         x ∈ AddSubmonoid.closure {z : A | ∃ a ∈ 𝒜 g, ∃ b ∈ 𝒜 (-g), a * b = z},
       ∀ g : G,
         (1 : A) ∈ AddSubmonoid.closure {z : A | ∃ a ∈ 𝒜 g, ∃ b ∈ 𝒜 (-g), a * b = z},
       ∀ (M : Type u) (σM : Type v) [AddCommMonoid M] [Module A M] [SetLike σM M]
         [AddSubmonoidClass σM M] (ℳ : G → σM) [DirectSum.Decomposition ℳ]
         [SetLike.GradedSMul 𝒜 ℳ] (g h : G), ∀ x ∈ ℳ (g + h),
         x ∈ AddSubmonoid.closure {z : M | ∃ a ∈ 𝒜 g, ∃ m ∈ ℳ h, a • m = z}] := by
  tfae_have 1 → 2 := fun hstrong g x hx ↦ by
    simpa only [add_neg_cancel] using hstrong g (-g) x (by rwa [add_neg_cancel])
  tfae_have 2 → 3 := fun h0 g ↦ h0 g 1 (SetLike.one_mem_graded 𝒜)
  tfae_have 3 → 4 := fun hone M σM _ _ _ _ ℳ _ _ g h x hx ↦
    mem_closure_smul_of_one_mem_closure (hone g) ℳ hx
  tfae_have 4 → 1 := fun hmod g h x hx ↦ hmod A σ 𝒜 g h x hx
  tfae_finish

section Consequences
variable {G σ A : Type*} [DecidableEq G] [AddGroup G] [Semiring A]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- `IsStronglyGraded 𝒜` iff `1 ∈ AddSubmonoid.closure (𝒜 g * 𝒜 (-g))` for every `g : G`. -/
theorem isStronglyGraded_iff_one_mem_closure (𝒜 : G → σ) [GradedRing 𝒜] :
    IsStronglyGraded 𝒜 ↔
      ∀ g : G, (1 : A) ∈ AddSubmonoid.closure {z : A | ∃ a ∈ 𝒜 g, ∃ b ∈ 𝒜 (-g), a * b = z} :=
  (isStronglyGraded_tfae 𝒜).out 1 3

/-- Under `IsStronglyGraded 𝒜`, every `x ∈ ℳ (g + h)` lies in the additive closure of `𝒜 g • ℳ h`
(universe-polymorphic in `M` and `σM`). -/
theorem IsStronglyGraded.mem_closure_smul {𝒜 : G → σ} [GradedRing 𝒜] (h𝒜 : IsStronglyGraded 𝒜)
    {M σM : Type*} [AddCommMonoid M] [Module A M] [SetLike σM M]
    (ℳ : G → σM) [SetLike.GradedSMul 𝒜 ℳ] {g h : G} {x : M} (hx : x ∈ ℳ (g + h)) :
    x ∈ AddSubmonoid.closure {z : M | ∃ a ∈ 𝒜 g, ∃ m ∈ ℳ h, a • m = z} :=
  mem_closure_smul_of_one_mem_closure ((isStronglyGraded_iff_one_mem_closure 𝒜).mp h𝒜 g) ℳ hx

/-- If every `𝒜 g` (`g : G`) contains a unit of `A`, then `(A, 𝒜)` is strongly graded. -/
theorem isStronglyGraded_of_forall_exists_isUnit_mem (𝒜 : G → σ) [GradedRing 𝒜]
    (hu : ∀ g : G, ∃ u : A, IsUnit u ∧ u ∈ 𝒜 g) : IsStronglyGraded 𝒜 :=
  (isStronglyGraded_iff_one_mem_closure 𝒜).mpr fun g ↦
    let ⟨_, ⟨u, hu'⟩, hug⟩ := hu g
    AddSubmonoid.subset_closure ⟨u, hu'.symm ▸ hug, ↑u⁻¹, u.val_inv_mem_graded (hu'.symm ▸ hug),
      u.mul_inv⟩

/-- If `TauCeti.homogeneousUnitDegrees 𝒜 = ⊤`, then `(A, 𝒜)` is strongly graded. -/
theorem isStronglyGraded_of_homogeneousUnitDegrees_eq_top (𝒜 : G → σ) [GradedRing 𝒜]
    (htop : TauCeti.homogeneousUnitDegrees 𝒜 = ⊤) : IsStronglyGraded 𝒜 :=
  isStronglyGraded_of_forall_exists_isUnit_mem 𝒜 fun g ↦
    let ⟨u, hu⟩ := TauCeti.mem_homogeneousUnitDegrees_iff.mp (htop ▸ AddSubgroup.mem_top g)
    ⟨u, u.isUnit, hu⟩

end Consequences

/-- If `TauCeti.ShiftClassGroup 𝒜` is subsingleton, then `(A, 𝒜)` is strongly graded. -/
theorem isStronglyGraded_of_subsingleton_shiftClassGroup {G σ A : Type*} [DecidableEq G]
    [AddCommGroup G] [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : G → σ)
    [GradedRing 𝒜] [hsub : Subsingleton (TauCeti.ShiftClassGroup 𝒜)] :
    IsStronglyGraded 𝒜 := by
  refine isStronglyGraded_of_homogeneousUnitDegrees_eq_top 𝒜 (eq_top_iff.mpr fun g _ ↦ ?_)
  have hmk : (QuotientAddGroup.mk g : TauCeti.ShiftClassGroup 𝒜) = 0 := hsub.elim _ _
  simpa using (QuotientAddGroup.eq_zero_iff g).mp hmk

end GradedRing

namespace GradedAlgebra

/-- Because `𝒜 g` is closed under `R`-scalar multiplication, membership in `𝒜 g * 𝒜 h` coincides
with membership in `AddSubmonoid.closure {a * b | a ∈ 𝒜 g, b ∈ 𝒜 h}`. -/
theorem mem_mul_grade_iff_mem_closure {ι R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : ι → Submodule R A) (g h : ι) (x : A) :
    x ∈ 𝒜 g * 𝒜 h ↔ x ∈ AddSubmonoid.closure {z : A | ∃ a ∈ 𝒜 g, ∃ b ∈ 𝒜 h, a * b = z} :=
  ⟨fun hx ↦ Submodule.mul_induction_on hx
    (fun a ha b hb ↦ AddSubmonoid.subset_closure ⟨a, ha, b, hb, rfl⟩)
    (fun _ _ ↦ AddSubmonoid.add_mem _),
   AddSubmonoid.closure_induction (fun _ ⟨_, ha, _, hb, hz⟩ ↦ hz ▸ Submodule.mul_mem_mul ha hb)
    (Submodule.zero_mem _) fun _ _ _ _ ↦ Submodule.add_mem _⟩

section AlgebraDefs
variable {G R A : Type*} [Add G] [CommSemiring R] [Semiring A] [Algebra R A]

/-- A `G`-indexed family of `R`-submodules `𝒜 : G → Submodule R A` is **strongly graded** if
`𝒜 g * 𝒜 h = 𝒜 (g + h)` for all `g, h : G`. -/
@[expose] def IsStronglyGraded (𝒜 : G → Submodule R A) : Prop :=
  ∀ g h : G, 𝒜 g * 𝒜 h = 𝒜 (g + h)

/-- Characterization of `PaperLib.GradedAlgebra.IsStronglyGraded` via pairwise submodule
products. -/
@[grind =] theorem isStronglyGraded_iff {𝒜 : G → Submodule R A} :
    IsStronglyGraded 𝒜 ↔ ∀ g h : G, 𝒜 g * 𝒜 h = 𝒜 (g + h) := Iff.rfl

/-- Equivalence between `PaperLib.GradedAlgebra.IsStronglyGraded 𝒜` (`𝒜 g * 𝒜 h = 𝒜 (g + h)`) and
`PaperLib.GradedRing.IsStronglyGraded 𝒜` (additive-closure generation). -/
@[simp, grind =] theorem isStronglyGraded_iff_gradedRing (𝒜 : G → Submodule R A)
    [SetLike.GradedMul 𝒜] : IsStronglyGraded 𝒜 ↔ GradedRing.IsStronglyGraded 𝒜 := by
  rw [isStronglyGraded_iff, GradedRing.isStronglyGraded_iff]
  refine forall₂_congr fun g h ↦ ⟨fun heq x hx ↦ (mem_mul_grade_iff_mem_closure 𝒜 g h x).mp
    (heq.symm ▸ hx), fun hcl ↦ le_antisymm (TauCeti.GradedAlgebra.mul_le_grade_add 𝒜 g h)
      fun x hx ↦ (mem_mul_grade_iff_mem_closure 𝒜 g h x).mpr (hcl x hx)⟩

end AlgebraDefs

/-- **Four-way `List.TFAE` for strongly group-graded `R`-algebras**: (1) `IsStronglyGraded 𝒜`,
(2) `∀ g, 𝒜 g * 𝒜 (-g) = 𝒜 0`, (3) `∀ g, 1 ∈ 𝒜 g * 𝒜 (-g)`, and (4) universal module span equality
`Submodule.span R (𝒜 g • ℳ h) = ℳ (g + h)`. -/
theorem isStronglyGraded_tfae.{u} {G R : Type*} {A : Type u}
    [DecidableEq G] [AddGroup G] [CommSemiring R] [Semiring A] [Algebra R A]
    (𝒜 : G → Submodule R A) [GradedAlgebra 𝒜] :
    List.TFAE
      [IsStronglyGraded 𝒜,
       ∀ g : G, 𝒜 g * 𝒜 (-g) = 𝒜 0,
       ∀ g : G, (1 : A) ∈ 𝒜 g * 𝒜 (-g),
       ∀ (M : Type u) [AddCommMonoid M] [Module R M] [Module A M] [IsScalarTower R A M]
         (ℳ : G → Submodule R M) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
         (g h : G),
         Submodule.span R {z : M | ∃ a ∈ 𝒜 g, ∃ m ∈ ℳ h, a • m = z} = ℳ (g + h)] := by
  tfae_have 1 → 2 := fun h g ↦ by simpa only [add_neg_cancel] using h g (-g)
  tfae_have 2 → 3 := fun h g ↦ by rw [h g]; exact SetLike.one_mem_graded 𝒜
  tfae_have 3 → 4 := fun hone M _ _ _ _ ℳ _ _ g h ↦
    le_antisymm (Submodule.span_le.mpr fun _ ⟨_, ha, _, hm, hz⟩ ↦
      hz ▸ SetLike.GradedSMul.smul_mem ha hm) fun _ hx ↦
      AddSubmonoid.closure_le.mpr Submodule.subset_span <|
        GradedRing.mem_closure_smul_of_one_mem_closure
          ((mem_mul_grade_iff_mem_closure 𝒜 g (-g) 1).mp (hone g)) ℳ hx
  tfae_have 4 → 1 := fun hmod g h ↦ le_antisymm (TauCeti.GradedAlgebra.mul_le_grade_add 𝒜 g h) <|
    hmod A 𝒜 g h ▸ Submodule.span_le.mpr fun _ ⟨_, ha, _, hb, hz⟩ ↦ hz ▸ Submodule.mul_mem_mul ha hb
  tfae_finish

section AlgebraConsequences
variable {G R A : Type*} [DecidableEq G] [AddGroup G] [CommSemiring R] [Semiring A] [Algebra R A]

/-- `IsStronglyGraded 𝒜` iff `𝒜 g * 𝒜 (-g) = 𝒜 0` for all `g : G`. -/
theorem isStronglyGraded_iff_mul_neg_eq_zero (𝒜 : G → Submodule R A) [GradedAlgebra 𝒜] :
    IsStronglyGraded 𝒜 ↔ ∀ g : G, 𝒜 g * 𝒜 (-g) = 𝒜 0 :=
  (isStronglyGraded_tfae 𝒜).out 1 2

/-- `IsStronglyGraded 𝒜` iff `(1 : A) ∈ 𝒜 g * 𝒜 (-g)` for all `g : G`. -/
theorem isStronglyGraded_iff_one_mem_mul_neg (𝒜 : G → Submodule R A) [GradedAlgebra 𝒜] :
    IsStronglyGraded 𝒜 ↔ ∀ g : G, (1 : A) ∈ 𝒜 g * 𝒜 (-g) :=
  (isStronglyGraded_tfae 𝒜).out 1 3

/-- Under `PaperLib.GradedAlgebra.IsStronglyGraded 𝒜`,
`Submodule.span R (𝒜 g • ℳ h) = ℳ (g + h)` for any graded `A`-module `ℳ : G → Submodule R M`
(universe-polymorphic in `M`). -/
theorem IsStronglyGraded.span_smul_eq {𝒜 : G → Submodule R A} [GradedAlgebra 𝒜]
    (h𝒜 : IsStronglyGraded 𝒜) {M : Type*} [AddCommMonoid M] [Module R M] [Module A M]
    (ℳ : G → Submodule R M) [SetLike.GradedSMul 𝒜 ℳ] (g h : G) :
    Submodule.span R {z : M | ∃ a ∈ 𝒜 g, ∃ m ∈ ℳ h, a • m = z} = ℳ (g + h) :=
  le_antisymm (Submodule.span_le.mpr fun _ ⟨_, ha, _, hm, hz⟩ ↦
    hz ▸ SetLike.GradedSMul.smul_mem ha hm) fun _ hx ↦
    AddSubmonoid.closure_le.mpr Submodule.subset_span
      (((isStronglyGraded_iff_gradedRing 𝒜).mp h𝒜).mem_closure_smul ℳ hx)

/-- If every `𝒜 g` (`g : G`) contains a unit of `A`, then `(A, 𝒜)` is strongly graded. -/
theorem isStronglyGraded_of_forall_exists_isUnit_mem (𝒜 : G → Submodule R A) [GradedAlgebra 𝒜]
    (hu : ∀ g : G, ∃ u : A, IsUnit u ∧ u ∈ 𝒜 g) : IsStronglyGraded 𝒜 :=
  (isStronglyGraded_iff_gradedRing 𝒜).mpr
    (GradedRing.isStronglyGraded_of_forall_exists_isUnit_mem 𝒜 hu)

/-- If `TauCeti.homogeneousUnitDegrees 𝒜 = ⊤`, then `(A, 𝒜)` is strongly graded. -/
theorem isStronglyGraded_of_homogeneousUnitDegrees_eq_top (𝒜 : G → Submodule R A)
    [GradedAlgebra 𝒜] (htop : TauCeti.homogeneousUnitDegrees 𝒜 = ⊤) : IsStronglyGraded 𝒜 :=
  (isStronglyGraded_iff_gradedRing 𝒜).mpr
    (GradedRing.isStronglyGraded_of_homogeneousUnitDegrees_eq_top 𝒜 htop)

end AlgebraConsequences

end GradedAlgebra

namespace AddMonoidAlgebra

/-- For any additive group `G`, commutative semiring `R`, and surjective homomorphism `f : G →+ H`,
the fiber-graded group algebra `AddMonoidAlgebra.gradeBy R f` is strongly `H`-graded. -/
theorem isStronglyGraded_gradeBy_of_surjective {G H : Type*} [AddGroup G] [AddGroup H]
    (R : Type*) [CommSemiring R] {f : G →+ H} (hf : Function.Surjective f) :
    GradedAlgebra.IsStronglyGraded (_root_.AddMonoidAlgebra.gradeBy R f) := by
  classical
  refine GradedAlgebra.isStronglyGraded_of_forall_exists_isUnit_mem
    (_root_.AddMonoidAlgebra.gradeBy R f) fun h ↦ ?_
  obtain ⟨g, rfl⟩ := hf h
  refine ⟨_root_.AddMonoidAlgebra.single g 1, ?_, _root_.AddMonoidAlgebra.single_mem_gradeBy f g 1⟩
  exact ⟨⟨_root_.AddMonoidAlgebra.single g 1, _root_.AddMonoidAlgebra.single (-g) 1,
    by simp [_root_.AddMonoidAlgebra.one_def], by simp [_root_.AddMonoidAlgebra.one_def]⟩, rfl⟩

/-- Every group algebra `AddMonoidAlgebra R G` (including `LaurentPolynomial R`) is strongly
`G`-graded under `AddMonoidAlgebra.grade R`. -/
theorem isStronglyGraded_grade (R G : Type*) [CommSemiring R] [AddGroup G] :
    GradedAlgebra.IsStronglyGraded
      (_root_.AddMonoidAlgebra.grade R : G → Submodule R (_root_.AddMonoidAlgebra R G)) := by
  classical
  exact GradedAlgebra.isStronglyGraded_of_forall_exists_isUnit_mem _ fun g ↦
    ⟨_root_.AddMonoidAlgebra.single g 1,
      ⟨⟨_root_.AddMonoidAlgebra.single g 1, _root_.AddMonoidAlgebra.single (-g) 1,
        by simp [_root_.AddMonoidAlgebra.one_def],
        by simp [_root_.AddMonoidAlgebra.one_def]⟩, rfl⟩,
      _root_.AddMonoidAlgebra.single_mem_grade g 1⟩

end AddMonoidAlgebra

/-! ### 3. Dade's submodule and ideal lattice correspondence -/

namespace HomogeneousSubmodule

open scoped PaperLib.SetLike.GradeZero

section Unconditional
variable {ι σA σM A M : Type*} [DecidableEq ι] [AddMonoid ι] [Semiring A]
  [SetLike σA A] [AddSubmonoidClass σA A]
  [AddCommMonoid M] [Module A M]
  [SetLike σM M] [AddSubmonoidClass σM M]

/-- The **degree-zero slice** `N₀ = {m ∈ ℳ 0 | m ∈ N}` of a homogeneous `A`-submodule
`N : HomogeneousSubmodule 𝒜 ℳ`, as a left `𝒜 0`-submodule of `ℳ 0`. -/
@[expose] def gradeZeroSlice (𝒜 : ι → σA) (ℳ : ι → σM)
    [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (N : HomogeneousSubmodule 𝒜 ℳ) : Submodule (𝒜 0) (ℳ 0) where
  carrier := {m : ℳ 0 | (m : M) ∈ N}
  zero_mem' := N.toSubmodule.zero_mem
  add_mem' ha hb := N.toSubmodule.add_mem ha hb
  smul_mem' r _ hm := N.toSubmodule.smul_mem (r : A) hm

/-- The **induced homogeneous `A`-submodule** `Ind_𝒜(W) = A • ι_{ℳ 0}(W)` of `M` generated over
`A` by a left `𝒜 0`-submodule `W : Submodule (𝒜 0) (ℳ 0)`. -/
@[expose] def induceGradeZero (𝒜 : ι → σA) (ℳ : ι → σM)
    [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (W : Submodule (𝒜 0) (ℳ 0)) : HomogeneousSubmodule 𝒜 ℳ :=
  ⟨Submodule.span A (Subtype.val '' (W : Set (ℳ 0))),
    Submodule.isHomogeneous_span_of_gradedSMul 𝒜 ℳ _ (fun _ ⟨w, _, h⟩ ↦ h ▸ ⟨0, w.2⟩)⟩

section ImplicitGrading
variable {𝒜 : ι → σA} {ℳ : ι → σM}
  [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]

/-- An element `m : ℳ 0` lies in `gradeZeroSlice 𝒜 ℳ N` if and only if `(m : M) ∈ N`. -/
@[simp, grind =] theorem mem_gradeZeroSlice_iff {N : HomogeneousSubmodule 𝒜 ℳ} {m : ℳ 0} :
    m ∈ gradeZeroSlice 𝒜 ℳ N ↔ (m : M) ∈ N := Iff.rfl

/-- Degree-zero slicing sends `⊥` to `⊥`. -/
@[simp, grind =] theorem gradeZeroSlice_bot : gradeZeroSlice 𝒜 ℳ ⊥ = ⊥ := by
  ext m
  rw [mem_gradeZeroSlice_iff, Submodule.mem_bot,
    ← _root_.HomogeneousSubmodule.mem_toSubmodule_iff, toSubmodule_bot,
    Submodule.mem_bot, ZeroMemClass.coe_eq_zero]

/-- Degree-zero slicing sends `⊤` to `⊤`. -/
@[simp, grind =] theorem gradeZeroSlice_top : gradeZeroSlice 𝒜 ℳ ⊤ = ⊤ := by
  ext; simp [mem_gradeZeroSlice_iff, ← _root_.HomogeneousSubmodule.mem_toSubmodule_iff]

/-- Degree-zero slicing is monotone. -/
theorem gradeZeroSlice_mono : Monotone (gradeZeroSlice 𝒜 ℳ) := fun _ _ h _ hm ↦ h hm

/-- Underlying submodule of `PaperLib.HomogeneousSubmodule.induceGradeZero 𝒜 ℳ W`. -/
@[simp, grind =] theorem toSubmodule_induceGradeZero (W : Submodule (𝒜 0) (ℳ 0)) :
    (induceGradeZero 𝒜 ℳ W).toSubmodule = Submodule.span A (Subtype.val '' (W : Set (ℳ 0))) := rfl

/-- Membership characterization for `PaperLib.HomogeneousSubmodule.induceGradeZero 𝒜 ℳ W`. -/
@[grind =] theorem mem_induceGradeZero_iff {W : Submodule (𝒜 0) (ℳ 0)} {y : M} :
    y ∈ induceGradeZero 𝒜 ℳ W ↔ y ∈ Submodule.span A (Subtype.val '' (W : Set (ℳ 0))) := Iff.rfl

/-- Inducing `⊥ : Submodule (𝒜 0) (ℳ 0)` yields `⊥`. -/
@[simp, grind =] theorem induceGradeZero_bot : induceGradeZero 𝒜 ℳ ⊥ = ⊥ := by ext; simp

/-- Inducing from degree zero is monotone. -/
theorem induceGradeZero_mono : Monotone (induceGradeZero 𝒜 ℳ) :=
  fun _ _ h ↦ Submodule.span_mono (Set.image_mono h)

/-- Galois connection `induceGradeZero 𝒜 ℳ ⊣ gradeZeroSlice 𝒜 ℳ` (unconditional, valid over any
grading monoid `ι`). -/
theorem gc_induceGradeZero_gradeZeroSlice :
    GaloisConnection (induceGradeZero 𝒜 ℳ) (gradeZeroSlice 𝒜 ℳ) := fun W N ↦ by
  rw [← toSubmodule_le_toSubmodule_iff, toSubmodule_induceGradeZero, Submodule.span_le,
    Set.image_subset_iff]
  exact ⟨fun h w hw ↦ h hw, fun h w hw ↦ h hw⟩

/-- Inducing from degree zero preserves binary suprema. -/
@[simp, grind =] theorem induceGradeZero_sup (W₁ W₂ : Submodule (𝒜 0) (ℳ 0)) :
    induceGradeZero 𝒜 ℳ (W₁ ⊔ W₂) = induceGradeZero 𝒜 ℳ W₁ ⊔ induceGradeZero 𝒜 ℳ W₂ :=
  gc_induceGradeZero_gradeZeroSlice.l_sup

/-- **Degree-`g` component identity for `induceGradeZero`** (unconditional over any `AddMonoid ι`):
`y ∈ induceGradeZero 𝒜 ℳ W ∧ y ∈ ℳ g` iff `y ∈ AddSubmonoid.closure {a • w | a ∈ 𝒜 g, w ∈ W}`. -/
theorem mem_induceGradeZero_and_mem_iff (W : Submodule (𝒜 0) (ℳ 0)) (g : ι) (y : M) :
    (y ∈ induceGradeZero 𝒜 ℳ W ∧ y ∈ ℳ g) ↔
      y ∈ AddSubmonoid.closure {z : M | ∃ a ∈ 𝒜 g, ∃ w ∈ W, a • (w : M) = z} := by
  let S : AddSubmonoid M :=
    { carrier := {x : M | ∀ h : ι, (DirectSum.decompose ℳ x h : M) ∈
        AddSubmonoid.closure {z : M | ∃ a ∈ 𝒜 h, ∃ w ∈ W, a • (w : M) = z}}
      zero_mem' := fun _ ↦ by simp
      add_mem' := fun hx₁ hx₂ h ↦ by simpa using AddSubmonoid.add_mem _ (hx₁ h) (hx₂ h) }
  have hle : (Submodule.span A (Subtype.val '' (W : Set (ℳ 0)))).toAddSubmonoid ≤ S := by
    intro x hx h
    change x ∈ Submodule.span A (Subtype.val '' (W : Set (ℳ 0))) at hx
    rw [Finsupp.span_eq_range_linearCombination, LinearMap.mem_range] at hx
    obtain ⟨c, rfl⟩ := hx
    rw [Finsupp.linearCombination_apply, Finsupp.sum, DirectSum.decompose_sum,
      DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine AddSubmonoid.sum_mem _ fun z _ ↦ ?_
    obtain ⟨w, hwW, hzw⟩ := z.2
    have hmem0 : (z : M) ∈ ℳ 0 := hzw ▸ w.2
    have hcomp (b : A) : (DirectSum.decompose ℳ (b • (z : M)) h : M) =
        (DirectSum.decompose 𝒜 b h : A) • (z : M) := by
      induction b using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | @homogeneous k a =>
        have ha : (a : A) • (z : M) ∈ ℳ k := by
          simpa only [vadd_eq_add, add_zero] using SetLike.GradedSMul.smul_mem a.2 hmem0
        rcases eq_or_ne k h with rfl | hkh
        · rw [DirectSum.decompose_of_mem_same ℳ ha, DirectSum.decompose_of_mem_same 𝒜 a.2]
        · rw [DirectSum.decompose_of_mem_ne ℳ ha hkh, DirectSum.decompose_of_mem_ne 𝒜 a.2 hkh,
            zero_smul]
      | add _ _ h₁ h₂ => simp [add_smul, h₁, h₂]
    rw [hcomp (c z), ← hzw]
    exact AddSubmonoid.subset_closure ⟨_, SetLike.coe_mem _, w, hwW, rfl⟩
  refine ⟨fun ⟨hy, hyg⟩ ↦ DirectSum.decompose_of_mem_same ℳ hyg ▸ hle hy g,
    AddSubmonoid.closure_induction (fun _ ⟨a, ha, w, hwW, hz⟩ ↦ hz ▸
      ⟨(induceGradeZero 𝒜 ℳ W).toSubmodule.smul_mem a (Submodule.subset_span ⟨w, hwW, rfl⟩),
        by simpa only [vadd_eq_add, add_zero] using SetLike.GradedSMul.smul_mem ha w.2⟩)
      ⟨(induceGradeZero 𝒜 ℳ W).toSubmodule.zero_mem, ZeroMemClass.zero_mem _⟩
      fun _ _ _ _ h₁ h₂ ↦ ⟨(induceGradeZero 𝒜 ℳ W).toSubmodule.add_mem h₁.1 h₂.1,
        AddMemClass.add_mem h₁.2 h₂.2⟩⟩

/-- **Unconditional unit identity `(Ind_𝒜(W))_0 = W`** (valid over any `AddMonoid ι`). -/
@[simp, grind =] theorem gradeZeroSlice_induceGradeZero (W : Submodule (𝒜 0) (ℳ 0)) :
    gradeZeroSlice 𝒜 ℳ (induceGradeZero 𝒜 ℳ W) = W := by
  refine le_antisymm (fun m hm ↦ ?_) (gc_induceGradeZero_gradeZeroSlice.le_u_l W)
  have hm' : (m : M) ∈ AddSubmonoid.closure {z : M | ∃ a ∈ 𝒜 0, ∃ w ∈ W, a • (w : M) = z} :=
    (mem_induceGradeZero_and_mem_iff W 0 (m : M)).mp ⟨hm, m.2⟩
  have hsub : AddSubmonoid.closure {z : M | ∃ a ∈ 𝒜 0, ∃ w ∈ W, a • (w : M) = z} ≤
      W.toAddSubmonoid.map (AddSubmonoidClass.subtype (ℳ 0)) := by
    rw [AddSubmonoid.closure_le]
    rintro _ ⟨a, ha, w, hw, rfl⟩
    exact ⟨(⟨a, ha⟩ : 𝒜 0) • w, W.smul_mem ⟨a, ha⟩ hw, rfl⟩
  obtain ⟨w, hwW, hwm⟩ := hsub hm'
  exact Subtype.ext hwm ▸ hwW

/-- `induceGradeZero 𝒜 ℳ` is order-reflecting (`Ind_𝒜(W₁) ≤ Ind_𝒜(W₂) ↔ W₁ ≤ W₂`). -/
@[simp, grind =] theorem induceGradeZero_le_induceGradeZero_iff {W₁ W₂ : Submodule (𝒜 0) (ℳ 0)} :
    induceGradeZero 𝒜 ℳ W₁ ≤ induceGradeZero 𝒜 ℳ W₂ ↔ W₁ ≤ W₂ :=
  ⟨fun h ↦ by simpa only [gradeZeroSlice_induceGradeZero] using gradeZeroSlice_mono h,
   fun h ↦ induceGradeZero_mono h⟩

/-- `induceGradeZero 𝒜 ℳ` is unconditionally injective. -/
theorem induceGradeZero_injective : Function.Injective (induceGradeZero 𝒜 ℳ) := fun _ _ h ↦
  le_antisymm (induceGradeZero_le_induceGradeZero_iff.mp h.le)
    (induceGradeZero_le_induceGradeZero_iff.mp h.ge)

end ImplicitGrading

/-- For an `R`-submodule grading `𝒜 : ι → Submodule R A` and `ℳ : ι → Submodule R M`, the
degree-`g` component `(induceGradeZero 𝒜 ℳ W).toSubmodule.restrictScalars R ⊓ ℳ g` equals the
`R`-submodule spanned by `{a • w | a ∈ 𝒜 g, w ∈ W}`. -/
theorem induceGradeZero_inf_grade_eq {R : Type*} [CommSemiring R] [Algebra R A]
    [Module R M] [IsScalarTower R A M] (𝒜 : ι → Submodule R A) (ℳ : ι → Submodule R M)
    [GradedAlgebra 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (W : Submodule (𝒜 0) (ℳ 0)) (g : ι) :
    (induceGradeZero 𝒜 ℳ W).toSubmodule.restrictScalars R ⊓ ℳ g =
      Submodule.span R {z : M | ∃ a ∈ 𝒜 g, ∃ w ∈ W, a • (w : M) = z} := by
  ext y
  rw [Submodule.mem_inf, Submodule.restrictScalars_mem,
    _root_.HomogeneousSubmodule.mem_toSubmodule_iff, mem_induceGradeZero_and_mem_iff]
  refine ⟨fun hy ↦ AddSubmonoid.closure_le.mpr Submodule.subset_span hy,
    Submodule.span_induction (fun _ hz ↦ AddSubmonoid.subset_closure hz) (AddSubmonoid.zero_mem _)
      (fun _ _ _ _ ↦ AddSubmonoid.add_mem _) fun r _ _ ↦ AddSubmonoid.closure_induction
        (fun _ ⟨a, ha, w, hw, hz⟩ ↦ hz ▸ smul_assoc r a (w : M) ▸
          AddSubmonoid.subset_closure ⟨r • a, (𝒜 g).smul_mem r ha, w, hw, rfl⟩)
        (by simp) (fun _ _ _ _ hu hv ↦ by rw [smul_add]; exact AddSubmonoid.add_mem _ hu hv)⟩

end Unconditional

section DadeCorrespondence
variable {G σA σM A M : Type*} [DecidableEq G] [AddGroup G] [Semiring A]
  [SetLike σA A] [AddSubmonoidClass σA A]
  [AddCommMonoid M] [Module A M]
  [SetLike σM M] [AddSubmonoidClass σM M]

/-- **Dade's counit identity `Ind_𝒜(N_0) = N`** for any strongly `G`-graded semiring `(A, 𝒜)`. -/
theorem induceGradeZero_gradeZeroSlice {𝒜 : G → σA} {ℳ : G → σM}
    [GradedRing 𝒜] [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (h𝒜 : GradedRing.IsStronglyGraded 𝒜) (N : HomogeneousSubmodule 𝒜 ℳ) :
    induceGradeZero 𝒜 ℳ (gradeZeroSlice 𝒜 ℳ N) = N := by
  refine le_antisymm (gc_induceGradeZero_gradeZeroSlice.l_u_le N) fun y hy ↦ ?_
  rw [← _root_.HomogeneousSubmodule.mem_toSubmodule_iff,
    (induceGradeZero 𝒜 ℳ _).isHomogeneous.mem_iff]
  intro g
  set yg : M := (DirectSum.decompose ℳ y g : M)
  have hmemg : yg ∈ ℳ (g + 0) := (add_zero g).symm ▸ (DirectSum.decompose ℳ y g).2
  rw [← one_smul A yg]
  refine AddSubmonoid.closure_induction (fun _ ⟨a, _, b, hb, hz⟩ ↦ ?_)
    (by simp) (fun _ _ _ _ hu hv ↦ by rw [add_smul]; exact Submodule.add_mem _ hu hv)
    ((GradedRing.isStronglyGraded_iff_one_mem_closure 𝒜).mp h𝒜 g)
  rw [← hz, mul_smul]
  refine (induceGradeZero 𝒜 ℳ _).toSubmodule.smul_mem a (Submodule.subset_span
    ⟨⟨b • yg, ?_⟩, N.toSubmodule.smul_mem b (N.isHomogeneous g hy), rfl⟩)
  simpa only [vadd_eq_add, neg_add_cancel_left] using SetLike.GradedSMul.smul_mem hb hmemg

/-- **Dade's Submodule Lattice Isomorphism**: `induceGradeZero 𝒜 ℳ` and `gradeZeroSlice 𝒜 ℳ` form
mutually inverse order isomorphisms `Submodule (𝒜 0) (ℳ 0) ≃o HomogeneousSubmodule 𝒜 ℳ`. -/
@[expose] def dadeOrderIso {𝒜 : G → σA} [GradedRing 𝒜] (h𝒜 : GradedRing.IsStronglyGraded 𝒜)
    (ℳ : G → σM) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ] :
    Submodule (𝒜 0) (ℳ 0) ≃o HomogeneousSubmodule 𝒜 ℳ where
  toFun := induceGradeZero 𝒜 ℳ
  invFun := gradeZeroSlice 𝒜 ℳ
  left_inv := gradeZeroSlice_induceGradeZero
  right_inv := induceGradeZero_gradeZeroSlice h𝒜
  map_rel_iff' := induceGradeZero_le_induceGradeZero_iff

/-- Applying `PaperLib.HomogeneousSubmodule.dadeOrderIso h𝒜 ℳ` evaluates
`induceGradeZero 𝒜 ℳ W`. -/
@[simp, grind =]
theorem dadeOrderIso_apply {𝒜 : G → σA} [GradedRing 𝒜] (h𝒜 : GradedRing.IsStronglyGraded 𝒜)
    (ℳ : G → σM) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (W : Submodule (𝒜 0) (ℳ 0)) :
    dadeOrderIso h𝒜 ℳ W = induceGradeZero 𝒜 ℳ W := rfl

/-- Applying `(PaperLib.HomogeneousSubmodule.dadeOrderIso h𝒜 ℳ).symm` evaluates
`gradeZeroSlice 𝒜 ℳ N`. -/
@[simp, grind =]
theorem dadeOrderIso_symm_apply {𝒜 : G → σA} [GradedRing 𝒜] (h𝒜 : GradedRing.IsStronglyGraded 𝒜)
    (ℳ : G → σM) [DirectSum.Decomposition ℳ] [SetLike.GradedSMul 𝒜 ℳ]
    (N : HomogeneousSubmodule 𝒜 ℳ) :
    (dadeOrderIso h𝒜 ℳ).symm N = gradeZeroSlice 𝒜 ℳ N := rfl

end DadeCorrespondence

end HomogeneousSubmodule

/-! ### 4. Dade's ideal correspondence, chain conditions, locality, and simplicity -/

namespace HomogeneousIdeal

open scoped PaperLib.HomogeneousSubmodule

section UnconditionalIdeal
variable {ι σ A : Type*} [DecidableEq ι] [AddMonoid ι] [Semiring A]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- On `M = A` (`ℳ = 𝒜`), `PaperLib.HomogeneousSubmodule.gradeZeroSlice 𝒜 𝒜` agrees
definitionally with `HomogeneousIdeal.contractGradeZero 𝒜`. -/
@[simp, grind =] theorem gradeZeroSlice_self_eq_contractGradeZero (𝒜 : ι → σ) [GradedRing 𝒜]
    (J : HomogeneousIdeal 𝒜) :
    HomogeneousSubmodule.gradeZeroSlice 𝒜 𝒜 J = _root_.HomogeneousIdeal.contractGradeZero 𝒜 J :=
  rfl

end UnconditionalIdeal

section IdealCorrespondence
variable {G σ A : Type*} [DecidableEq G] [AddGroup G] [Semiring A]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- **Dade's Ideal Lattice Isomorphism**: `Ideal (𝒜 0) ≃o HomogeneousIdeal 𝒜` for any strongly
`G`-graded semiring `(A, 𝒜)`. -/
@[expose] def dadeOrderIso {𝒜 : G → σ} [GradedRing 𝒜] (h𝒜 : GradedRing.IsStronglyGraded 𝒜) :
    Ideal (𝒜 0) ≃o HomogeneousIdeal 𝒜 :=
  HomogeneousSubmodule.dadeOrderIso h𝒜 𝒜

/-- Applying `PaperLib.HomogeneousIdeal.dadeOrderIso h𝒜` evaluates
`induceGradeZero 𝒜 𝒜 I₀`. -/
@[simp, grind =]
theorem dadeOrderIso_apply {𝒜 : G → σ} [GradedRing 𝒜] (h𝒜 : GradedRing.IsStronglyGraded 𝒜)
    (I₀ : Ideal (𝒜 0)) :
    dadeOrderIso h𝒜 I₀ = HomogeneousSubmodule.induceGradeZero 𝒜 𝒜 I₀ := rfl

/-- Applying `(PaperLib.HomogeneousIdeal.dadeOrderIso h𝒜).symm` evaluates
`HomogeneousIdeal.contractGradeZero 𝒜 J`. -/
@[simp, grind =]
theorem dadeOrderIso_symm_apply {𝒜 : G → σ} [GradedRing 𝒜] (h𝒜 : GradedRing.IsStronglyGraded 𝒜)
    (J : HomogeneousIdeal 𝒜) :
    (dadeOrderIso h𝒜).symm J = _root_.HomogeneousIdeal.contractGradeZero 𝒜 J := rfl

/-- Under `IsStronglyGraded 𝒜`, `M : HomogeneousIdeal 𝒜` is maximal iff
`HomogeneousIdeal.contractGradeZero 𝒜 M` is maximal in `Ideal (𝒜 0)`. -/
@[grind =] theorem isMaximal_iff_isMaximal_contractGradeZero {𝒜 : G → σ} [GradedRing 𝒜]
    (h𝒜 : GradedRing.IsStronglyGraded 𝒜) (M : HomogeneousIdeal 𝒜) :
    IsMaximal M ↔ (_root_.HomogeneousIdeal.contractGradeZero 𝒜 M).IsMaximal := by
  rw [isMaximal_def, Ideal.isMaximal_def]
  exact ((dadeOrderIso h𝒜).symm.isCoatom_iff M).symm

end IdealCorrespondence

end HomogeneousIdeal

namespace GradedRing

open scoped PaperLib.HomogeneousSubmodule

section ChainAndSimpleSemiring
variable {G σ A : Type*} [DecidableEq G] [AddGroup G] [Semiring A]
  [SetLike σ A] [AddSubmonoidClass σ A]

private lemma isSimpleOrder_ideal_iff_forall_isUnit {B : Type*} [Semiring B] :
    IsSimpleOrder (Ideal B) ↔ Nontrivial B ∧ ∀ b : B, b ≠ 0 → IsUnit b := by
  refine ⟨fun _ ↦ ?_, fun ⟨_, hu⟩ ↦ ?_⟩
  · have : Nontrivial B := ⟨⟨0, 1, fun h01 ↦ (bot_ne_top (α := Ideal B))
      ((Ideal.eq_top_iff_one _).mpr (h01 ▸ Ideal.zero_mem ⊥))⟩⟩
    refine ⟨inferInstance, fun b hb0 ↦ ?_⟩
    have hleft (x : B) (hx0 : x ≠ 0) : ∃ y : B, y * x = 1 :=
      (eq_bot_or_eq_top (Ideal.span ({x} : Set B))).elim
        (fun hb ↦ (hx0 ((Submodule.mem_bot B).mp (hb ▸ Ideal.subset_span rfl))).elim)
        fun ht ↦ Ideal.mem_span_singleton'.mp (ht.symm ▸ Submodule.mem_top)
    obtain ⟨c, hcb⟩ := hleft b hb0
    obtain ⟨d, hdc⟩ := hleft c (fun hc ↦ zero_ne_one (by rw [← hcb, hc, zero_mul]))
    exact ⟨⟨b, c, (by rw [← mul_one d, ← hcb, ← mul_assoc, hdc, one_mul] : d = b) ▸ hdc, hcb⟩, rfl⟩
  · have : Nontrivial (Ideal B) := ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one <| by
      have h1 : (1 : B) ∈ (⊥ : Ideal B) := h.symm ▸ Submodule.mem_top
      exact ((Submodule.mem_bot B).mp h1).symm⟩⟩
    refine ⟨fun I ↦ (eq_or_ne I ⊥).imp_right fun hI ↦ (Ideal.eq_top_iff_one I).mpr ?_⟩
    obtain ⟨b, hbI, hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    obtain ⟨u, rfl⟩ := hu b hb0
    simpa using I.mul_mem_left (u⁻¹ : Bˣ) hbI

/-- In a strongly `G`-graded semiring `(A, 𝒜)`, `(A, 𝒜)` is graded-Noetherian if and only if its
degree-zero subsemiring `𝒜 0` is left Noetherian (`IsNoetherianRing (𝒜 0)`). -/
theorem isGradedNoetherian_iff_isNoetherianRing_gradeZero {𝒜 : G → σ} [GradedRing 𝒜]
    (h𝒜 : IsStronglyGraded 𝒜) :
    _root_.GradedRing.IsGradedNoetherian 𝒜 ↔ IsNoetherianRing (𝒜 0) := by
  rw [_root_.GradedRing.isGradedNoetherian_iff, isNoetherianRing_iff, isNoetherian_iff]
  exact ⟨fun h ↦ let := h; (HomogeneousIdeal.dadeOrderIso h𝒜).toOrderEmbedding.dual.wellFoundedLT,
    fun h ↦ let := h; (HomogeneousIdeal.dadeOrderIso h𝒜).symm.toOrderEmbedding.dual.wellFoundedLT⟩

/-- In a strongly `G`-graded semiring `(A, 𝒜)`, `(A, 𝒜)` is graded-Artinian if and only if its
degree-zero subsemiring `𝒜 0` is left Artinian (`IsArtinianRing (𝒜 0)`). -/
theorem isGradedArtinian_iff_isArtinianRing_gradeZero {𝒜 : G → σ} [GradedRing 𝒜]
    (h𝒜 : IsStronglyGraded 𝒜) :
    _root_.GradedRing.IsGradedArtinian 𝒜 ↔ IsArtinianRing (𝒜 0) := by
  rw [_root_.GradedRing.isGradedArtinian_iff]
  exact ⟨fun h ↦ let := h; (HomogeneousIdeal.dadeOrderIso h𝒜).toOrderEmbedding.wellFoundedLT,
    fun h ↦ let := h; (HomogeneousIdeal.dadeOrderIso h𝒜).symm.toOrderEmbedding.wellFoundedLT⟩

/-- **Homogeneous-simplicity `List.TFAE` for strongly `G`-graded semirings**:
(1) `IsSimpleOrder (HomogeneousIdeal 𝒜)`, (2) `Nontrivial A` with `J = ⊥ ∨ J = ⊤` for all `J`,
(3) `IsSimpleOrder (Ideal (𝒜 0))`, and (4) `Nontrivial (𝒜 0)` with every `x ≠ 0` a unit. -/
theorem isSimpleOrder_homogeneousIdeal_tfae {𝒜 : G → σ} [GradedRing 𝒜]
    (h𝒜 : IsStronglyGraded 𝒜) :
    List.TFAE
      [IsSimpleOrder (HomogeneousIdeal 𝒜),
       Nontrivial A ∧ ∀ J : HomogeneousIdeal 𝒜, J = ⊥ ∨ J = ⊤,
       IsSimpleOrder (Ideal (𝒜 0)),
       Nontrivial (𝒜 0) ∧ ∀ x : 𝒜 0, x ≠ 0 → IsUnit x] := by
  tfae_have 1 ↔ 3 := (HomogeneousIdeal.dadeOrderIso h𝒜).symm.isSimpleOrder_iff
  tfae_have 3 ↔ 4 := isSimpleOrder_ideal_iff_forall_isUnit
  tfae_have 1 → 2 := fun _ ↦ ⟨⟨⟨0, 1, fun h01 ↦ (bot_ne_top (α := HomogeneousIdeal 𝒜))
    ((HomogeneousSubmodule.eq_top_iff ⊥).mpr
      ((Ideal.eq_top_iff_one _).mpr (h01 ▸ Ideal.zero_mem ⊥)))⟩⟩,
    eq_bot_or_eq_top⟩
  tfae_have 2 → 1 := fun ⟨_, hdich⟩ ↦ by
    have : Nontrivial (HomogeneousIdeal 𝒜) := ⟨⟨⊥, ⊤, fun h ↦ zero_ne_one <| by
      have htop_eq : (⊤ : Ideal A) = ⊥ := congr_arg HomogeneousIdeal.toIdeal h.symm
      have h1 : (1 : A) ∈ (⊥ : Ideal A) := htop_eq ▸ Submodule.mem_top
      exact ((Submodule.mem_bot A).mp h1).symm⟩⟩
    exact ⟨hdich⟩
  tfae_finish

/-- In a strongly `G`-graded semiring `(A, 𝒜)`, `HomogeneousIdeal 𝒜` is a simple order if and only
if `Ideal (𝒜 0)` is a simple order. -/
theorem isSimpleOrder_homogeneousIdeal_iff_isSimpleOrder_gradeZero {𝒜 : G → σ} [GradedRing 𝒜]
    (h𝒜 : IsStronglyGraded 𝒜) :
    IsSimpleOrder (HomogeneousIdeal 𝒜) ↔ IsSimpleOrder (Ideal (𝒜 0)) :=
  (HomogeneousIdeal.dadeOrderIso h𝒜).symm.isSimpleOrder_iff

end ChainAndSimpleSemiring

section RingSimpleAndLocal

private lemma isLocalRing_iff_existsUnique_isMaximal_of_ring {B : Type*} [Ring B] :
    IsLocalRing B ↔ ∃! I : Ideal B, I.IsMaximal := by
  constructor
  · intro _
    let M : Ideal B :=
      { carrier := {x : B | ¬ IsUnit x}
        zero_mem' := fun h ↦ zero_ne_one (α := B) (by simpa using h.ne_zero.symm)
        add_mem' := fun hx hy ↦ IsLocalRing.nonunits_add hx hy
        smul_mem' := fun r x hx ⟨u, hu⟩ ↦ by
          have hu' : (u : B) = r * x := hu
          have hleft : ((u⁻¹ : Bˣ) * r) * x = 1 := by rw [mul_assoc, ← hu', Units.inv_mul]
          set v : B := (u⁻¹ : Bˣ) * r
          set e : B := x * v
          have hee : e * e = e := by
            dsimp [e]; rw [mul_assoc x v (x * v), ← mul_assoc v x v, hleft, one_mul]
          rcases IsLocalRing.isUnit_or_isUnit_of_add_one (a := e) (b := 1 - e)
            (add_sub_cancel e 1) with ⟨w, hw⟩ | ⟨w, hw⟩
          · have he1 : e = 1 := by
              have h1 := congrArg (fun t : B ↦ t * (w⁻¹ : Bˣ)) hee
              simpa [mul_assoc, ← hw] using h1
            exact hx ⟨⟨x, v, he1, hleft⟩, rfl⟩
          · have h0e : (1 - e) * e = 0 := by rw [sub_mul, one_mul, hee, sub_self]
            have he0 : e = 0 := by
              have h1 := congrArg (fun t : B ↦ (w⁻¹ : Bˣ) * t) h0e
              simpa [← mul_assoc, ← hw] using h1
            have h10 : (1 : B) = 0 := by
              calc (1 : B) = (v * x) * (v * x) := by rw [hleft, one_mul]
                _ = v * (x * v) * x := by simp only [mul_assoc]
                _ = 0 := by rw [show x * v = e from rfl, he0, mul_zero, zero_mul]
            exact one_ne_zero h10 }
    have hM_max : M.IsMaximal := by
      refine Ideal.isMaximal_iff.mpr ⟨fun h1 ↦ h1 isUnit_one, fun J x _ hxM hxJ ↦ ?_⟩
      obtain ⟨u, hu⟩ := not_not.mp hxM
      simpa [← hu] using J.mul_mem_left (u⁻¹ : Bˣ) hxJ
    refine ⟨M, hM_max, fun J hJ ↦ hJ.eq_of_le hM_max.ne_top fun x hx hx_unit ↦ ?_⟩
    obtain ⟨u, rfl⟩ := hx_unit
    exact hJ.ne_top ((Ideal.eq_top_iff_one J).mpr (by simpa using J.mul_mem_left (u⁻¹ : Bˣ) hx))
  · rintro ⟨M, hM, huniq⟩
    have : Nontrivial B := ⟨⟨0, 1, fun h01 ↦ hM.ne_top ((Ideal.eq_top_iff_one M).mpr
      (h01 ▸ M.zero_mem))⟩⟩
    have hle_M (I : Ideal B) (hI : I ≠ ⊤) : I ≤ M := by
      obtain ⟨N, hN, hIN⟩ := Ideal.exists_le_maximal I hI
      exact (huniq N hN) ▸ hIN
    have hleft_inv (x : B) (hxM : x ∉ M) : ∃ y : B, y * x = 1 := by
      by_contra hno
      have hnt : Ideal.span ({x} : Set B) ≠ ⊤ := fun htop ↦
        hno (Ideal.mem_span_singleton'.mp (htop.symm ▸ Submodule.mem_top))
      exact hxM (hle_M (Ideal.span ({x} : Set B)) hnt (Ideal.subset_span rfl))
    have htwo_sided (x : B) (hxM : x ∉ M) : IsUnit x := by
      obtain ⟨y, hy⟩ := hleft_inv x hxM
      have hyM : y ∉ M := by
        intro hyM
        have hxyM : x * y ∈ M := M.smul_mem x hyM
        let K : Ideal B :=
          { carrier := {z : B | z * x = 0}
            zero_mem' := zero_mul x
            add_mem' := fun hz₁ hz₂ ↦ by
              simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢; rw [add_mul, hz₁, hz₂, add_zero]
            smul_mem' := fun r z hz ↦ by
              simp only [Set.mem_ofPred_eq, smul_eq_mul] at hz ⊢; rw [mul_assoc, hz, mul_zero] }
        have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
          have hx0 : x = 0 := by simpa [K] using (htop.symm ▸ Submodule.mem_top : (1 : B) ∈ K)
          exact hxM (hx0 ▸ M.zero_mem)
        have h1xy : (1 - x * y) ∈ K := by
          change (1 - x * y) * x = 0; rw [sub_mul, one_mul, mul_assoc, hy, mul_one, sub_self]
        exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr
          (by simpa [add_sub_cancel] using M.add_mem hxyM (hle_M K hK_ne_top h1xy)))
      obtain ⟨z, hz⟩ := hleft_inv y hyM
      have hzx : z = x := by
        calc z = z * 1 := (mul_one z).symm
          _ = z * (y * x) := by rw [hy]
          _ = (z * y) * x := (mul_assoc z y x).symm
          _ = x := by rw [hz, one_mul]
      exact ⟨⟨x, y, hzx ▸ hz, hy⟩, rfl⟩
    refine IsLocalRing.of_is_unit_or_is_unit_of_add_one fun {a b} hab ↦ ?_
    by_cases ha : a ∈ M
    · exact Or.inr (htwo_sided b fun hbM ↦ hM.ne_top ((Ideal.eq_top_iff_one M).mpr
        (hab ▸ M.add_mem ha hbM)))
    · exact Or.inl (htwo_sided a ha)

/-- In a strongly `G`-graded ring, `IsSimpleOrder (HomogeneousIdeal 𝒜)` iff `𝒜 0` is a simple
left `𝒜 0`-module (`IsSimpleModule (𝒜 0) (𝒜 0)`). -/
theorem isSimpleOrder_homogeneousIdeal_iff_isSimpleModule_gradeZero {G σ A : Type*} [DecidableEq G]
    [AddGroup G] [Ring A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : G → σ} [GradedRing 𝒜]
    (h𝒜 : IsStronglyGraded 𝒜) :
    IsSimpleOrder (HomogeneousIdeal 𝒜) ↔ IsSimpleModule (𝒜 0) (𝒜 0) :=
  (isSimpleOrder_homogeneousIdeal_iff_isSimpleOrder_gradeZero h𝒜).trans
    (isSimpleModule_iff (𝒜 0) (𝒜 0)).symm

/-- In a strongly `G`-graded commutative semiring `(A, 𝒜)`, `HomogeneousIdeal 𝒜` is a simple order
if and only if `𝒜 0` is a field (`IsField (𝒜 0)`). -/
theorem isSimpleOrder_homogeneousIdeal_iff_isField_gradeZero {G σ A : Type*} [DecidableEq G]
    [AddGroup G] [CommSemiring A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : G → σ}
    [GradedRing 𝒜] (h𝒜 : IsStronglyGraded 𝒜) :
    IsSimpleOrder (HomogeneousIdeal 𝒜) ↔ IsField (𝒜 0) :=
  (isSimpleOrder_homogeneousIdeal_iff_isSimpleOrder_gradeZero h𝒜).trans
    Ring.isField_iff_isSimpleOrder_ideal.symm

/-- In a strongly `G`-graded commutative semiring `(A, 𝒜)`, `(A, 𝒜)` is graded-local
(`PaperLib.GradedRing.IsLocal 𝒜`) if and only if its degree-zero subsemiring `𝒜 0` is a local
semiring. -/
theorem isLocal_iff_isLocalRing_gradeZero_of_isStronglyGraded {G σ A : Type*} [DecidableEq G]
    [AddGroup G] [CommSemiring A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : G → σ}
    [GradedRing 𝒜] (h𝒜 : IsStronglyGraded 𝒜) :
    IsLocal 𝒜 ↔ IsLocalRing (𝒜 0) := by
  rw [isLocal_iff_existsUnique_isMaximal]
  let e := HomogeneousIdeal.dadeOrderIso h𝒜
  have hmax_symm (m₀ : Ideal (𝒜 0)) (hm₀ : m₀.IsMaximal) : HomogeneousIdeal.IsMaximal (e m₀) := by
    rw [HomogeneousIdeal.isMaximal_iff_isMaximal_contractGradeZero h𝒜 (e m₀)]
    have he : _root_.HomogeneousIdeal.contractGradeZero 𝒜 (e m₀) = m₀ := e.symm_apply_apply m₀
    rwa [he]
  refine ⟨fun ⟨M, hM, huniq⟩ ↦ IsLocalRing.of_unique_max_ideal ⟨e.symm M,
    (HomogeneousIdeal.isMaximal_iff_isMaximal_contractGradeZero h𝒜 M).mp hM, fun m₀ hm₀ ↦
      (e.symm_apply_apply m₀).symm.trans (congr_arg e.symm (huniq (e m₀) (hmax_symm m₀ hm₀)))⟩,
    fun _ ↦ ⟨e (IsLocalRing.maximalIdeal (𝒜 0)),
      hmax_symm _ (IsLocalRing.maximalIdeal.isMaximal (𝒜 0)), fun M hM ↦
        (e.apply_symm_apply M).symm.trans (congr_arg e (IsLocalRing.eq_maximalIdeal
          ((HomogeneousIdeal.isMaximal_iff_isMaximal_contractGradeZero h𝒜 M).mp hM)))⟩⟩

/-- In a strongly `G`-graded (possibly non-commutative) ring `(A, 𝒜)`, `(A, 𝒜)` is graded-local
(`PaperLib.GradedRing.IsLocal 𝒜`) if and only if its degree-zero subring `𝒜 0` is a local ring. -/
theorem isLocal_iff_isLocalRing_gradeZero_of_ring {G σ A : Type*} [DecidableEq G]
    [AddGroup G] [Ring A] [SetLike σ A] [AddSubmonoidClass σ A] {𝒜 : G → σ}
    [GradedRing 𝒜] (h𝒜 : IsStronglyGraded 𝒜) :
    IsLocal 𝒜 ↔ IsLocalRing (𝒜 0) := by
  rw [isLocal_iff_existsUnique_isMaximal,
    isLocalRing_iff_existsUnique_isMaximal_of_ring]
  let e := HomogeneousIdeal.dadeOrderIso h𝒜
  have hmax (M : HomogeneousIdeal 𝒜) :
      HomogeneousIdeal.IsMaximal M ↔ (_root_.HomogeneousIdeal.contractGradeZero 𝒜 M).IsMaximal :=
    HomogeneousIdeal.isMaximal_iff_isMaximal_contractGradeZero h𝒜 M
  refine ⟨fun ⟨M, hM, huniq⟩ ↦ ⟨e.symm M, (hmax M).mp hM, fun m₀ hm₀ ↦ ?_⟩,
    fun ⟨m₀, hm₀, huniq⟩ ↦ ⟨e m₀, (hmax (e m₀)).mpr ?_, fun M hM ↦ ?_⟩⟩
  · have hm₀' : HomogeneousIdeal.IsMaximal (e m₀) := (hmax (e m₀)).mpr (by
      have he : _root_.HomogeneousIdeal.contractGradeZero 𝒜 (e m₀) = m₀ := e.symm_apply_apply m₀
      rwa [he])
    exact (e.symm_apply_apply m₀).symm.trans (congrArg e.symm (huniq (e m₀) hm₀'))
  · have he : _root_.HomogeneousIdeal.contractGradeZero 𝒜 (e m₀) = m₀ := e.symm_apply_apply m₀
    rwa [he]
  · exact (e.apply_symm_apply M).symm.trans (congrArg e (huniq (e.symm M) ((hmax M).mp hM)))

end RingSimpleAndLocal

end GradedRing

/-! ### 5. Univariate polynomial grading and `[Nontrivial]` strong-grading witnesses -/

namespace Polynomial

section Grading
variable (R : Type*) [CommSemiring R]

/-- Over any `[Nontrivial]` commutative semiring `R`, the polynomial algebra `R[X]` extended by
zero to `ℤ` (`TauCeti.Graded.extendByZero (Polynomial.monomialSubmodule R)`) is an internally
`ℤ`-graded `R`-algebra that is **not** strongly graded (`𝒜 1 * 𝒜 (-1) = ⊥ ≠ 𝒜 0`). -/
theorem not_isStronglyGraded_extendByZero [Nontrivial R] :
    ¬ GradedAlgebra.IsStronglyGraded
      (TauCeti.Graded.extendByZero (_root_.Polynomial.monomialSubmodule R)) := by
  let 𝒜 := TauCeti.Graded.extendByZero (_root_.Polynomial.monomialSubmodule R)
  let _ : GradedAlgebra 𝒜 :=
    TauCeti.Graded.gradedAlgebraExtendByZero (_root_.Polynomial.monomialSubmodule R)
  intro hstrong
  have h1 : (1 : R[X]) ∈ 𝒜 1 * 𝒜 (-1) :=
    (GradedAlgebra.isStronglyGraded_iff_one_mem_mul_neg 𝒜).mp hstrong 1
  have hneg : 𝒜 (-1) = ⊥ :=
    TauCeti.Graded.extendByZero_of_neg (_root_.Polynomial.monomialSubmodule R)
      (by omega : (-1 : ℤ) < 0)
  rw [hneg, Submodule.mul_bot, Submodule.mem_bot] at h1
  exact one_ne_zero h1

end Grading

end Polynomial

namespace GradedAlgebra

open scoped PaperLib.HomogeneousSubmodule

private theorem laurentPolynomial_rat_isStronglyGraded_witness :
    let 𝒜 : ℤ → Submodule ℚ (LaurentPolynomial ℚ) := _root_.AddMonoidAlgebra.grade ℚ
    Nontrivial (LaurentPolynomial ℚ) ∧ IsStronglyGraded 𝒜 ∧
      _root_.GradedRing.IsGradedNoetherian 𝒜 ∧
      IsSimpleOrder (HomogeneousIdeal 𝒜) ∧ ¬ IsField (LaurentPolynomial ℚ) := by
  dsimp only
  let 𝒜 : ℤ → Submodule ℚ (LaurentPolynomial ℚ) := _root_.AddMonoidAlgebra.grade ℚ
  have hstrong : IsStronglyGraded 𝒜 := AddMonoidAlgebra.isStronglyGraded_grade ℚ ℤ
  have hstrongR : GradedRing.IsStronglyGraded 𝒜 := (isStronglyGraded_iff_gradedRing 𝒜).mp hstrong
  have hfield₀ : IsField ↥(𝒜 0) := by
    have : Nontrivial ↥(𝒜 0) :=
      nontrivial_of_ne 0 1 fun h ↦ zero_ne_one (congr_arg Subtype.val h)
    let φ : ℚ →+* ↥(𝒜 0) :=
      (_root_.AddMonoidAlgebra.singleZeroRingHom (R := ℚ) (M := ℤ)).codRestrict
        (_root_.SetLike.GradeZero.subsemiring 𝒜) fun r ↦
          _root_.AddMonoidAlgebra.single_mem_grade 0 r
    have hbij : Function.Bijective φ := ⟨fun r s hrs ↦ by
        have hv : (_root_.AddMonoidAlgebra.single (0 : ℤ) r : LaurentPolynomial ℚ) =
            _root_.AddMonoidAlgebra.single 0 s := congr_arg Subtype.val hrs
        simpa using congr_arg (fun p : LaurentPolynomial ℚ ↦ p.coeff 0) hv,
      fun ⟨x, hx⟩ ↦ by
        obtain ⟨r, rfl⟩ := (_root_.AddMonoidAlgebra.mem_grade_iff' ℚ 0 x).mp hx
        exact ⟨r, Subtype.ext rfl⟩⟩
    exact (RingEquiv.ofBijective φ hbij).symm.toMulEquiv.isField (Field.toIsField ℚ)
  let : Field ↥(𝒜 0) := hfield₀.toField
  refine ⟨inferInstance, hstrong,
    (GradedRing.isGradedNoetherian_iff_isNoetherianRing_gradeZero hstrongR).mpr inferInstance,
    (GradedRing.isSimpleOrder_homogeneousIdeal_iff_isField_gradeZero hstrongR).mpr hfield₀,
    fun hf ↦ ?_⟩
  let φ : LaurentPolynomial ℚ →ₐ[ℚ] ℚ :=
    _root_.AddMonoidAlgebra.lift ℚ ℚ ℤ (1 : Multiplicative ℤ →* ℚ)
  have hne : (1 - _root_.AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) : LaurentPolynomial ℚ) ≠ 0 :=
    fun h0 ↦ zero_ne_one <| by
    have hc := congr_arg (fun p : LaurentPolynomial ℚ ↦ p.coeff 1) h0
    rw [_root_.AddMonoidAlgebra.coeff_sub, Finsupp.coe_sub, Pi.sub_apply,
      _root_.AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, sub_eq_zero,
      _root_.AddMonoidAlgebra.one_def, _root_.AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_of_ne (by decide), _root_.AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same] at hc
    exact hc
  obtain ⟨u, hu⟩ := hf.mul_inv_cancel hne
  have h10 : φ ((1 - _root_.AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) * u) = φ 1 := congr_arg φ hu
  have hφ1 : φ (_root_.AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ)) = 1 := by
    rw [_root_.AddMonoidAlgebra.lift_single, MonoidHom.one_apply, one_smul]
  rw [map_mul, map_sub, map_one, hφ1, sub_self, zero_mul] at h10
  exact zero_ne_one h10

private theorem polynomial_rat_extendByZero_not_isStronglyGraded_witness :
    let 𝒜 := TauCeti.Graded.extendByZero (_root_.Polynomial.monomialSubmodule ℚ)
    Nontrivial ℚ[X] ∧ Nonempty (GradedAlgebra 𝒜) ∧ ¬ IsStronglyGraded 𝒜 :=
  ⟨inferInstance,
    ⟨TauCeti.Graded.gradedAlgebraExtendByZero (_root_.Polynomial.monomialSubmodule ℚ)⟩,
    Polynomial.not_isStronglyGraded_extendByZero ℚ⟩

end GradedAlgebra

end PaperLib
