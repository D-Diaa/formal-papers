/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import TauCeti.CategoryTheory.GradedObject
public import TauCeti.CategoryTheory.GradedObject.FiniteSupport

import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Finite-Support Homomorphism Modules, Rank Additivity, and Infinite-Support Sharpness

For categories of graded objects `CategoryTheory.GradedObject J C` over a preadditive or `R`-linear
category `C`, this module establishes:

1. **Support of finite biproducts**:
   the categorical support `(⨁ f).support` of a finite biproduct in `GradedObject J C` is contained
   in `⋃ a, (f a).support` (`PaperLib.CategoryTheory.GradedObject.support_biproduct_subset`), so
   `HasFiniteSupport` is closed under finite biproducts
   (`PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.biproduct`).
2. **Degree-restricted Hom equivalences, module finiteness/freeness, and rank additivity**:
   when `X : GradedObject J C` vanishes outside `s : Finset J`, restricting morphism components to
   `s` defines an additive isomorphism
   `PaperLib.CategoryTheory.GradedObject.homRestrictAddEquiv : (X ⟶ Y) ≃+ (∀ i : s, X i ⟶ Y i)`
   and an `R`-linear isomorphism
   `PaperLib.CategoryTheory.GradedObject.homRestrictLinearEquiv :`
   `(X ⟶ Y) ≃ₗ[R] (∀ i : s, X i ⟶ Y i)`.
   Consequently, `X.HasFiniteSupport` transfers componentwise `Module.Finite` and `Module.Free` on
   `X j ⟶ Y j` (`j ∈ X.support`) to `X ⟶ Y`
   (`PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_finite_hom_of_mem_support`,
   `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_finite_hom`,
   `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_free_hom_of_mem_support`,
   `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_free_hom`), with additive rank
   `Module.finrank R (X ⟶ Y) = ∑ i ∈ s, Module.finrank R (X i ⟶ Y i)`
   (`PaperLib.CategoryTheory.GradedObject.finrank_hom_of_isZero_outside`) over any semiring
   satisfying `StrongRankCondition`.
3. **Sharpness of finite support (`constMod`)**:
   over any nontrivial Noetherian commutative ring `R` (and concretely over `ℤ`), the constant
   `ℤ`-graded `R`-module `PaperLib.CategoryTheory.GradedObject.constMod R` (`ModuleCat.of R R` in
   every degree) has finite free degreewise endomorphism modules of rank `1` in every degree
   `n : ℤ`, yet `constMod R ⟶ constMod R` is isomorphic to `ℤ → R` and is not a finitely generated
   `R`-module (`PaperLib.CategoryTheory.GradedObject.not_module_finite_constMod_end`,
   `PaperLib.CategoryTheory.GradedObject.not_module_finite_constMod_int_end`).

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.CategoryTheory.GradedObject.homRestrictAddEquiv`,
  `PaperLib.CategoryTheory.GradedObject.homRestrictLinearEquiv`: additive and `R`-linear
  isomorphisms restricting morphisms out of a graded object supported in `s : Finset J`.
* `PaperLib.CategoryTheory.GradedObject.constMod`,
  `PaperLib.CategoryTheory.GradedObject.constModSelfHomLinearEquiv`,
  `PaperLib.CategoryTheory.GradedObject.constModEndLinearEquiv`: constant `ℤ`-graded `R`-module
  and its degreewise and total endomorphism linear equivalences.

## Main results

* `PaperLib.CategoryTheory.GradedObject.support_biproduct_subset`,
  `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.biproduct`: support inclusion and
  closure of `HasFiniteSupport` under finite biproducts.
* `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_finite_hom_of_mem_support`,
  `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_finite_hom`,
  `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_free_hom_of_mem_support`,
  `PaperLib.CategoryTheory.GradedObject.HasFiniteSupport.module_free_hom`,
  `PaperLib.CategoryTheory.GradedObject.finrank_hom_of_isZero_outside`: finiteness, freeness, and
  rank additivity of graded Hom-modules.
* `PaperLib.CategoryTheory.GradedObject.finrank_constMod_hom`,
  `PaperLib.CategoryTheory.GradedObject.not_hasFiniteSupport_constMod`,
  `PaperLib.CategoryTheory.GradedObject.not_module_finite_constMod_end`,
  `PaperLib.CategoryTheory.GradedObject.not_module_finite_constMod_int_end`: sharpness of
  `HasFiniteSupport` for graded Hom-module finiteness.

## References

* C. Năstăsescu and F. Van Oystaeyen, *Graded Ring Theory*, North-Holland Mathematical Library 28,
  Elsevier, 1982, doi:10.1016/s0924-6509(08)x7017-5.
* C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge Studies in Advanced
  Mathematics 38, Cambridge University Press, 1994, doi:10.1017/cbo9781139644136.
-/

public section

open CategoryTheory CategoryTheory.Limits GradedObject

namespace PaperLib.CategoryTheory.GradedObject

universe u

/-! ### Section 1: Support of Finite Biproducts and Degree-Restricted Hom Modules -/

section SupportHom

variable {J : Type*} {C : Type*} [Category* C] [Preadditive C]

/-- The categorical support of a finite biproduct in `GradedObject J C` is contained in the union
of the supports of its summands. -/
theorem support_biproduct_subset {α : Type*} [Finite α] (f : α → GradedObject J C)
    [HasBiproduct f] : (⨁ f).support ⊆ ⋃ a : α, (f a).support := by
  cases nonempty_fintype α
  intro j hj
  rw [mem_support] at hj
  by_contra h
  simp only [Set.mem_iUnion, mem_support, not_exists, not_not] at h
  apply hj
  rw [IsZero.iff_id_eq_zero]
  have htot := congrArg (fun g : (⨁ f) ⟶ (⨁ f) ↦ g j) (biproduct.total (f := f))
  rw [categoryOfGradedObjects_id] at htot
  rw [← htot]
  have : (eval (C := C) j).Additive := { map_add := rfl }
  change (eval j).map (∑ a : α, biproduct.π f a ≫ biproduct.ι f a) = 0
  rw [Functor.map_sum]
  exact Finset.sum_eq_zero fun a _ ↦ by
    dsimp
    rw [(h a).eq_zero_of_tgt (biproduct.π f a j), zero_comp]

/-- Finite biproducts of finitely supported graded objects have finite support. -/
theorem HasFiniteSupport.biproduct {α : Type*} [Finite α] {f : α → GradedObject J C}
    [HasBiproduct f] (hf : ∀ a, (f a).HasFiniteSupport) : (⨁ f).HasFiniteSupport := by
  rw [hasFiniteSupport_iff_finite]
  exact (Set.finite_iUnion fun a ↦ (hasFiniteSupport_iff_finite (f a)).mp (hf a)).subset
    (support_biproduct_subset f)

/-- If `X : GradedObject J C` vanishes outside `s : Finset J`, restricting morphism components to
`s` defines an additive isomorphism `(X ⟶ Y) ≃+ (∀ i : s, X i ⟶ Y i)`. -/
@[expose]
noncomputable def homRestrictAddEquiv {X : GradedObject J C} (Y : GradedObject J C)
    (s : Finset J) (hs : ∀ j ∉ s, IsZero (X j)) :
    (X ⟶ Y) ≃+ (∀ i : s, X i ⟶ Y i) where
  toFun f i := f i
  invFun g j := by
    classical
    exact if hj : j ∈ s then g ⟨j, hj⟩ else 0
  left_inv f := by
    classical
    ext j
    by_cases hj : j ∈ s
    · simp [hj]
    · simpa [hj] using ((hs j hj).eq_zero_of_src (f j)).symm
  right_inv g := by
    classical
    ext ⟨i, hi⟩
    simp [hi]
  map_add' _ _ := rfl

theorem homRestrictAddEquiv_def {X : GradedObject J C} (Y : GradedObject J C)
    (s : Finset J) (hs : ∀ j ∉ s, IsZero (X j)) :
    homRestrictAddEquiv Y s hs =
      { toFun := fun f i ↦ f i
        invFun := (homRestrictAddEquiv Y s hs).invFun
        left_inv := (homRestrictAddEquiv Y s hs).left_inv
        right_inv := (homRestrictAddEquiv Y s hs).right_inv
        map_add' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem homRestrictAddEquiv_apply {X : GradedObject J C} (Y : GradedObject J C)
    (s : Finset J) (hs : ∀ j ∉ s, IsZero (X j)) (f : X ⟶ Y) (i : s) :
    homRestrictAddEquiv Y s hs f i = f i := rfl

@[simp, grind =]
theorem homRestrictAddEquiv_symm_apply_of_mem {X : GradedObject J C} (Y : GradedObject J C)
    (s : Finset J) (hs : ∀ j ∉ s, IsZero (X j)) (g : ∀ i : s, X i ⟶ Y i)
    {j : J} (hj : j ∈ s) :
    (homRestrictAddEquiv Y s hs).symm g j = g ⟨j, hj⟩ := by
  classical
  simp [homRestrictAddEquiv, hj]

@[simp, grind =]
theorem homRestrictAddEquiv_symm_apply_notMem {X : GradedObject J C} (Y : GradedObject J C)
    (s : Finset J) (hs : ∀ j ∉ s, IsZero (X j)) (g : ∀ i : s, X i ⟶ Y i)
    {j : J} (hj : j ∉ s) :
    (homRestrictAddEquiv Y s hs).symm g j = 0 :=
  (hs j hj).eq_zero_of_src _

/-- If `X : GradedObject J C` vanishes outside `s : Finset J` in an `R`-linear category,
restricting components to `s` defines an `R`-linear isomorphism
`(X ⟶ Y) ≃ₗ[R] (∀ i : s, X i ⟶ Y i)`. -/
@[expose]
noncomputable def homRestrictLinearEquiv (R : Type*) [Semiring R] [Linear R C]
    {X : GradedObject J C} (Y : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) :
    (X ⟶ Y) ≃ₗ[R] (∀ i : s, X i ⟶ Y i) where
  toAddEquiv := homRestrictAddEquiv Y s hs
  map_smul' _ _ := rfl

theorem homRestrictLinearEquiv_def (R : Type*) [Semiring R] [Linear R C]
    {X : GradedObject J C} (Y : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) :
    homRestrictLinearEquiv R Y s hs =
      { toAddEquiv := homRestrictAddEquiv Y s hs
        map_smul' := fun _ _ ↦ rfl } := rfl

@[simp, grind =]
theorem homRestrictLinearEquiv_apply (R : Type*) [Semiring R] [Linear R C]
    {X : GradedObject J C} (Y : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) (f : X ⟶ Y) (i : s) :
    homRestrictLinearEquiv R Y s hs f i = f i := rfl

@[simp, grind =]
theorem homRestrictLinearEquiv_symm_apply_of_mem (R : Type*) [Semiring R] [Linear R C]
    {X : GradedObject J C} (Y : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) (g : ∀ i : s, X i ⟶ Y i) {j : J} (hj : j ∈ s) :
    (homRestrictLinearEquiv R Y s hs).symm g j = g ⟨j, hj⟩ :=
  homRestrictAddEquiv_symm_apply_of_mem Y s hs g hj

@[simp, grind =]
theorem homRestrictLinearEquiv_symm_apply_notMem (R : Type*) [Semiring R] [Linear R C]
    {X : GradedObject J C} (Y : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j)) (g : ∀ i : s, X i ⟶ Y i) {j : J} (hj : j ∉ s) :
    (homRestrictLinearEquiv R Y s hs).symm g j = 0 :=
  homRestrictAddEquiv_symm_apply_notMem Y s hs g hj

/-- If `X` has finite support and `X j ⟶ Y j` is a finite `R`-module for every `j ∈ X.support`,
then `X ⟶ Y` is a finite `R`-module. -/
theorem HasFiniteSupport.module_finite_hom_of_mem_support
    (R : Type*) [Semiring R] [Linear R C] {X : GradedObject J C}
    (hX : X.HasFiniteSupport) (Y : GradedObject J C)
    (hfin : ∀ j ∈ X.support, Module.Finite R (X j ⟶ Y j)) :
    Module.Finite R (X ⟶ Y) := by
  obtain ⟨s, hs⟩ := (hasFiniteSupport_iff X).mp hX
  have : ∀ i : s, Module.Finite R (X i ⟶ Y i) := fun i ↦ by
    by_cases hi : IsZero (X i)
    · have : Subsingleton (X i ⟶ Y i) := ⟨fun f g ↦ hi.eq_of_src f g⟩
      infer_instance
    · exact hfin i ((mem_support X i).mpr hi)
  exact Module.Finite.equiv (homRestrictLinearEquiv R Y s hs).symm

/-- If `X` has finite support and each component `X j ⟶ Y j` is a finite `R`-module, then
`X ⟶ Y` is a finite `R`-module. -/
theorem HasFiniteSupport.module_finite_hom
    (R : Type*) [Semiring R] [Linear R C] {X : GradedObject J C}
    (hX : X.HasFiniteSupport) (Y : GradedObject J C)
    [∀ j, Module.Finite R (X j ⟶ Y j)] :
    Module.Finite R (X ⟶ Y) :=
  HasFiniteSupport.module_finite_hom_of_mem_support R hX Y fun _ _ ↦ inferInstance

/-- If `X` has finite support and `X j ⟶ Y j` is a free `R`-module for every `j ∈ X.support`,
then `X ⟶ Y` is a free `R`-module. -/
theorem HasFiniteSupport.module_free_hom_of_mem_support
    (R : Type*) [Semiring R] [Linear R C] {X : GradedObject J C}
    (hX : X.HasFiniteSupport) (Y : GradedObject J C)
    (hfree : ∀ j ∈ X.support, Module.Free R (X j ⟶ Y j)) :
    Module.Free R (X ⟶ Y) := by
  obtain ⟨s, hs⟩ := (hasFiniteSupport_iff X).mp hX
  have : ∀ i : s, Module.Free R (X i ⟶ Y i) := fun i ↦ by
    by_cases hi : IsZero (X i)
    · have : Subsingleton (X i ⟶ Y i) := ⟨fun f g ↦ hi.eq_of_src f g⟩
      infer_instance
    · exact hfree i ((mem_support X i).mpr hi)
  exact Module.Free.of_equiv (homRestrictLinearEquiv R Y s hs).symm

/-- If `X` has finite support and each component `X j ⟶ Y j` is a free `R`-module, then `X ⟶ Y`
is a free `R`-module. -/
theorem HasFiniteSupport.module_free_hom
    (R : Type*) [Semiring R] [Linear R C] {X : GradedObject J C}
    (hX : X.HasFiniteSupport) (Y : GradedObject J C)
    [∀ j, Module.Free R (X j ⟶ Y j)] :
    Module.Free R (X ⟶ Y) :=
  HasFiniteSupport.module_free_hom_of_mem_support R hX Y fun _ _ ↦ inferInstance

/-- Over a semiring `R` satisfying `StrongRankCondition`, if `X` vanishes outside `s : Finset J`
and each `X i ⟶ Y i` (`i ∈ s`) is finite and free over `R`, then `Module.finrank R (X ⟶ Y)` is
the sum of the component ranks over `s`. -/
theorem finrank_hom_of_isZero_outside
    (R : Type*) [Semiring R] [StrongRankCondition R] [Linear R C]
    {X : GradedObject J C} (Y : GradedObject J C) (s : Finset J)
    (hs : ∀ j ∉ s, IsZero (X j))
    [∀ i : s, Module.Finite R (X i ⟶ Y i)] [∀ i : s, Module.Free R (X i ⟶ Y i)] :
    Module.finrank R (X ⟶ Y) = ∑ i ∈ s, Module.finrank R (X i ⟶ Y i) := by
  rw [(homRestrictLinearEquiv R Y s hs).finrank_eq, Module.finrank_pi_fintype,
    ← Finset.attach_eq_univ]
  exact Finset.sum_attach s fun j ↦ Module.finrank R (X j ⟶ Y j)

end SupportHom

/-! ### Section 2: Sharpness of Finite Support for Graded Hom-Module Finiteness -/

section SupportSharpness

/-- The constant `ℤ`-graded `R`-module equal to `ModuleCat.of R R` in every degree. -/
@[expose]
def constMod (R : Type u) [CommRing R] : GradedObject ℤ (ModuleCat.{u} R) :=
  fun _ ↦ ModuleCat.of R R

theorem constMod_def (R : Type u) [CommRing R] :
    constMod R = fun _ : ℤ ↦ ModuleCat.of R R := rfl

@[simp, grind =]
theorem constMod_apply (R : Type u) [CommRing R] (n : ℤ) :
    constMod R n = ModuleCat.of R R := rfl

/-- In each degree `n : ℤ`, endomorphisms of `constMod R n` identify `R`-linearly with `R` via
evaluation at `1 : R`. -/
@[expose]
def constModSelfHomLinearEquiv (R : Type u) [CommRing R] (n : ℤ) :
    (constMod R n ⟶ constMod R n) ≃ₗ[R] R where
  toFun f := (f : ModuleCat.of R R ⟶ ModuleCat.of R R).hom (1 : R)
  invFun r := r • 𝟙 (constMod R n)
  left_inv f := by
    let f' : ModuleCat.of R R ⟶ ModuleCat.of R R := f
    change (f'.hom (1 : R) • 𝟙 (ModuleCat.of R R) : ModuleCat.of R R ⟶ ModuleCat.of R R) = f'
    apply ModuleCat.hom_ext
    ext1
    rw [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, mul_one]
  right_inv r := by
    change (r • 𝟙 (ModuleCat.of R R)).hom (1 : R) = r
    rw [ModuleCat.hom_smul, ModuleCat.hom_id, LinearMap.smul_apply, LinearMap.id_apply,
      smul_eq_mul, mul_one]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem constModSelfHomLinearEquiv_def (R : Type u) [CommRing R] (n : ℤ) :
    constModSelfHomLinearEquiv R n =
      { toFun := fun f ↦ (f : ModuleCat.of R R ⟶ ModuleCat.of R R).hom (1 : R)
        invFun := fun r ↦ r • 𝟙 (constMod R n)
        left_inv := (constModSelfHomLinearEquiv R n).left_inv
        right_inv := (constModSelfHomLinearEquiv R n).right_inv
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl } := rfl

@[grind =]
theorem constModSelfHomLinearEquiv_apply (R : Type u) [CommRing R] (n : ℤ)
    (f : constMod R n ⟶ constMod R n) :
    constModSelfHomLinearEquiv R n f = (f : ModuleCat.of R R ⟶ ModuleCat.of R R).hom (1 : R) := rfl

@[grind =]
theorem constModSelfHomLinearEquiv_symm_apply (R : Type u) [CommRing R] (n : ℤ) (r : R) :
    (constModSelfHomLinearEquiv R n).symm r = r • 𝟙 (constMod R n) := rfl

/-- Graded endomorphisms `constMod R ⟶ constMod R` identify `R`-linearly with the countable
product `ℤ → R`. -/
@[expose]
def constModEndLinearEquiv (R : Type u) [CommRing R] :
    (constMod R ⟶ constMod R) ≃ₗ[R] (ℤ → R) where
  toFun f n := constModSelfHomLinearEquiv R n (f n)
  invFun c n := (constModSelfHomLinearEquiv R n).symm (c n)
  left_inv f := hom_ext _ _ fun n ↦ (constModSelfHomLinearEquiv R n).left_inv (f n)
  right_inv c := funext fun n ↦ (constModSelfHomLinearEquiv R n).right_inv (c n)
  map_add' _ _ := funext fun n ↦ (constModSelfHomLinearEquiv R n).map_add _ _
  map_smul' _ _ := funext fun n ↦ (constModSelfHomLinearEquiv R n).map_smul _ _

theorem constModEndLinearEquiv_def (R : Type u) [CommRing R] :
    constModEndLinearEquiv R =
      { toFun := fun f n ↦ constModSelfHomLinearEquiv R n (f n)
        invFun := fun c n ↦ (constModSelfHomLinearEquiv R n).symm (c n)
        left_inv := (constModEndLinearEquiv R).left_inv
        right_inv := (constModEndLinearEquiv R).right_inv
        map_add' := (constModEndLinearEquiv R).map_add'
        map_smul' := (constModEndLinearEquiv R).map_smul' } := rfl

@[simp, grind =]
theorem constModEndLinearEquiv_apply (R : Type u) [CommRing R]
    (f : constMod R ⟶ constMod R) (n : ℤ) :
    constModEndLinearEquiv R f n =
      (f n : ModuleCat.of R R ⟶ ModuleCat.of R R).hom (1 : R) := rfl

@[simp, grind =]
theorem constModEndLinearEquiv_symm_apply (R : Type u) [CommRing R] (c : ℤ → R) (n : ℤ) :
    (constModEndLinearEquiv R).symm c n = c n • 𝟙 (constMod R n) := rfl

/-- Each degreewise Hom-module `constMod R n ⟶ constMod R n` is finitely generated over `R`. -/
instance constMod_hom_finite (R : Type u) [CommRing R] (n : ℤ) :
    Module.Finite R (constMod R n ⟶ constMod R n) :=
  Module.Finite.equiv (constModSelfHomLinearEquiv R n).symm

/-- Each degreewise Hom-module `constMod R n ⟶ constMod R n` is free over `R`. -/
instance constMod_hom_free (R : Type u) [CommRing R] (n : ℤ) :
    Module.Free R (constMod R n ⟶ constMod R n) :=
  Module.Free.of_equiv (constModSelfHomLinearEquiv R n).symm

/-- Each degreewise Hom-module `constMod R n ⟶ constMod R n` has `R`-rank `1`. -/
theorem finrank_constMod_hom (R : Type u) [CommRing R] (n : ℤ) :
    Module.finrank R (constMod R n ⟶ constMod R n) = 1 :=
  (constModSelfHomLinearEquiv R n).finrank_eq.trans (CommSemiring.finrank_self R)

/-- Over any nontrivial commutative ring `R`, `constMod R` does not have finite support. -/
theorem not_hasFiniteSupport_constMod (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ (constMod R).HasFiniteSupport := by
  intro h
  have hfin : (constMod R).support.Finite := (hasFiniteSupport_iff_finite _).mp h
  have huniv : (constMod R).support = Set.univ := by
    ext n
    simp [not_subsingleton R]
  rw [huniv] at hfin
  exact Set.infinite_univ hfin

/-- **Sharpness of finite support for Hom-module finiteness**: over any nontrivial Noetherian
commutative ring `R`, `constMod R` has finite free degreewise endomorphism modules of rank `1` in
every degree `n : ℤ`, yet `constMod R ⟶ constMod R` is not a finitely generated `R`-module. -/
theorem not_module_finite_constMod_end (R : Type u) [CommRing R] [Nontrivial R]
    [IsNoetherianRing R] :
    ¬ Module.Finite R (constMod R ⟶ constMod R) := by
  intro hfin
  have : Module.Finite R (ℤ → R) := Module.Finite.equiv (constModEndLinearEquiv R)
  have : IsNoetherian R (ℤ → R) := isNoetherian_of_isNoetherianRing_of_finite R (ℤ → R)
  let shift : R × (ℤ → R) →ₗ[R] (ℤ → R) :=
    { toFun := fun p n ↦ if n = 0 then p.1 else if 0 < n then p.2 (n - 1) else p.2 n
      map_add' := fun _ _ ↦ by ext n; dsimp; split_ifs <;> rfl
      map_smul' := fun _ _ ↦ by ext n; dsimp; split_ifs <;> rfl }
  have hinj : Function.Injective shift := by
    rintro ⟨a₁, g₁⟩ ⟨a₂, g₂⟩ h
    refine Prod.ext (by simpa [shift] using congr_fun h 0) (funext fun n ↦ ?_)
    rcases lt_or_ge n 0 with hn | hn
    · have hn0 : n ≠ 0 := hn.ne
      have hn' : ¬ 0 < n := not_lt.mpr hn.le
      simpa [shift, hn0, hn'] using congr_fun h n
    · have h1 : n + 1 ≠ 0 := by omega
      have h2 : 0 < n + 1 := by omega
      simpa [shift, h1, h2] using congr_fun h (n + 1)
  exact not_subsingleton R (IsNoetherian.subsingleton_of_injective hinj)

/-- Concrete specialization over `ℤ`: `constMod ℤ ⟶ constMod ℤ` in
`GradedObject ℤ (ModuleCat.{0} ℤ)` is not finitely generated over `ℤ`, despite every degreewise
endomorphism group being free of rank `1`. -/
theorem not_module_finite_constMod_int_end :
    ¬ Module.Finite ℤ (constMod ℤ ⟶ constMod ℤ) :=
  not_module_finite_constMod_end ℤ

end SupportSharpness

end PaperLib.CategoryTheory.GradedObject
