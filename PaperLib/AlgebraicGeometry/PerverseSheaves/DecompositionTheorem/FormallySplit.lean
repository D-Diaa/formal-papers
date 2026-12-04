module

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Basic
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Functoriality
public import TauCeti.CategoryTheory.Semisimple.Basic

import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Category.ModuleCat.Simple
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Data.Int.Interval

/-!
# Semisimple Objects, Formally Split Complexes, and Semisimple Complexes

This module develops the (under standard Lean axioms) categorical theory of semisimple objects in
abelian categories,
formally split complexes and semisimple complexes relative to a $t$-structure on a triangulated
category, their closure under isomorphisms, shifts, finite biproducts, and additive functors, and
concrete derived-category witnesses over fields and over $\mathbb{Z}$ (including the non-semisimple
witness $\mathbb{Z}/4\mathbb{Z}$).

## Main declarations

* `CategoryTheory.IsSemisimpleObject`, `CategoryTheory.isSemisimpleObject_def`,
  `CategoryTheory.isSemisimpleObject_iff`, `CategoryTheory.IsSemisimpleObject.of_iso`,
  `CategoryTheory.isSemisimpleObject_iff_of_iso`, `CategoryTheory.IsSemisimpleObject.of_isZero`,
  `CategoryTheory.isSemisimpleObject_zero`, `CategoryTheory.isSemisimpleObject_of_simple`,
  `CategoryTheory.IsSemisimpleObject.biprod`, `CategoryTheory.IsSemisimpleObject.of_equivalence`,
  `CategoryTheory.isSemisimpleObject_of_isFiniteSemisimpleCategory`,
  `CategoryTheory.not_isSemisimpleObject_zmod_four`
* `CategoryTheory.Triangulated.TStructure.IsFormallySplit`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_def`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_iff`,
  `CategoryTheory.Triangulated.TStructure.IsSemisimpleComplex`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_def`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_iff`,
  `CategoryTheory.Triangulated.TStructure.IsFormallySplit.of_iso`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_iff_of_iso`,
  `CategoryTheory.Triangulated.TStructure.IsFormallySplit.shift`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_zero`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_of_mem_heart`,
  `CategoryTheory.Triangulated.TStructure.isFormallySplit_shift_of_mem_heart`,
  `CategoryTheory.Triangulated.TStructure.IsSemisimpleComplex.of_iso`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_iff_of_iso`,
  `CategoryTheory.Triangulated.TStructure.IsSemisimpleComplex.shift`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_zero`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_of_mem_heart_of_isSemisimpleObject`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_shift_of_mem_heart`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_of_simple_heart`,
  `CategoryTheory.Triangulated.TStructure.isSemisimpleComplex_shift_of_simple_heart`,
  `CategoryTheory.Triangulated.TStructure.IsFormallySplit.map_additive`,
  `CategoryTheory.Triangulated.TStructure.derivedCategory_field_isFormallySplit_of_isGE_of_isLE`,
  `CategoryTheory.Triangulated.TStructure.derivedCategory_field_isSemisimpleComplex_of_bounded`,
  `CategoryTheory.Triangulated.TStructure.derivedCategory_field_single_isSemisimpleComplex`,
  `CategoryTheory.Triangulated.TStructure.not_isSemisimpleComplex_single_zmod_four`
-/

public section

universe w v u v₂ u₂

attribute [local instance] CategoryTheory.Abelian.hasFiniteBiproducts

/-! ### 1. Semisimple objects in abelian categories -/

namespace CategoryTheory

open Limits ZeroObject

section SemisimpleObject

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- An object `X` in an abelian category `A` is semisimple if it is isomorphic to a finite
biproduct `⨁ S` of simple objects indexed by `Fin m`. -/
@[expose] def IsSemisimpleObject (X : A) : Prop :=
  ∃ (m : ℕ) (S : Fin m → A), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)

/-- Definitional expansion of `CategoryTheory.IsSemisimpleObject`. -/
theorem isSemisimpleObject_def (X : A) :
    IsSemisimpleObject X =
      (∃ (m : ℕ) (S : Fin m → A), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S)) := rfl

/-- Characterization of `CategoryTheory.IsSemisimpleObject` as isomorphism with a finite
biproduct of simple objects. -/
@[grind =]
theorem isSemisimpleObject_iff (X : A) :
    IsSemisimpleObject X ↔
      ∃ (m : ℕ) (S : Fin m → A), (∀ i, Simple (S i)) ∧ Nonempty (X ≅ ⨁ S) := Iff.rfl

/-- Semisimplicity of objects is invariant under isomorphism. -/
theorem IsSemisimpleObject.of_iso {X Y : A} (e : X ≅ Y) (hX : IsSemisimpleObject X) :
    IsSemisimpleObject Y := by
  obtain ⟨m, S, hS, ⟨i⟩⟩ := hX
  exact ⟨m, S, hS, ⟨e.symm ≪≫ i⟩⟩

/-- Isomorphic objects are simultaneously semisimple. -/
theorem isSemisimpleObject_iff_of_iso {X Y : A} (e : X ≅ Y) :
    IsSemisimpleObject X ↔ IsSemisimpleObject Y :=
  ⟨IsSemisimpleObject.of_iso e, IsSemisimpleObject.of_iso e.symm⟩

/-- Every zero object in an abelian category is semisimple (the empty biproduct of simples). -/
theorem IsSemisimpleObject.of_isZero {X : A} (hX : IsZero X) : IsSemisimpleObject X := by
  refine ⟨0, Fin.elim0, fun i ↦ Fin.elim0 i, ⟨hX.iso ?_⟩⟩
  exact (IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ Fin.elim0 i)

/-- The zero object `0 : A` is semisimple. -/
@[simp]
theorem isSemisimpleObject_zero : IsSemisimpleObject (0 : A) :=
  IsSemisimpleObject.of_isZero (isZero_zero A)

/-- Every simple object in an abelian category is semisimple. -/
theorem isSemisimpleObject_of_simple (X : A) [Simple X] : IsSemisimpleObject X :=
  ⟨1, fun _ ↦ X, fun _ ↦ inferInstance, ⟨(biproductUniqueIso fun _ : Fin 1 ↦ X).symm⟩⟩

/-- Finite biproducts of semisimple objects are semisimple. -/
theorem IsSemisimpleObject.biprod {X Y : A} (hX : IsSemisimpleObject X)
    (hY : IsSemisimpleObject Y) : IsSemisimpleObject (X ⊞ Y) := by
  obtain ⟨m₁, S₁, hS₁, ⟨e₁⟩⟩ := hX
  obtain ⟨m₂, S₂, hS₂, ⟨e₂⟩⟩ := hY
  let S : Fin (m₁ + m₂) → A := fun k ↦ Sum.elim S₁ S₂ (finSumFinEquiv.symm k)
  have hS : ∀ k, Simple (S k) := fun k ↦ by
    dsimp only [S]
    cases hk : finSumFinEquiv.symm k with
    | inl i => exact hS₁ i
    | inr j => exact hS₂ j
  have : HasBiproduct (Sum.elim S₁ S₂) := TauCeti.hasBiproduct_sum_elim S₁ S₂
  refine ⟨m₁ + m₂, S, hS, ⟨Limits.biprod.mapIso e₁ e₂ ≪≫ (TauCeti.biproductSumIso S₁ S₂).symm ≪≫
    biproduct.whiskerEquiv finSumFinEquiv
      (fun x ↦ eqToIso (by dsimp only [S]; rw [Equiv.symm_apply_apply]))⟩⟩

/-- An equivalence of abelian categories preserves semisimple objects. -/
theorem IsSemisimpleObject.of_equivalence {B : Type u₂} [Category.{v₂} B] [Abelian B]
    (e : A ≌ B) {X : A} (hX : IsSemisimpleObject X) : IsSemisimpleObject (e.functor.obj X) := by
  obtain ⟨m, S, hS, ⟨i⟩⟩ := hX
  refine ⟨m, fun k ↦ e.functor.obj (S k), fun k ↦ ?_, ?_⟩
  · have := hS k
    exact CategoryTheory.simple_obj e.functor (S k)
  · have := preservesBiproduct_of_preservesProduct e.functor (f := S)
    exact ⟨e.functor.mapIso i ≪≫ e.functor.mapBiproduct S⟩

/-- Every object of a `TauCeti.IsFiniteSemisimpleCategory` satisfies `IsSemisimpleObject`. -/
theorem isSemisimpleObject_of_isFiniteSemisimpleCategory [TauCeti.IsFiniteSemisimpleCategory A]
    (X : A) : IsSemisimpleObject X := by
  classical
  obtain ⟨ι, hι, f, hf, hbf, ⟨e⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
  let _ := hι
  let _ := hbf
  let eqv : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  refine ⟨Fintype.card ι, fun k ↦ f (eqv.symm k), fun k ↦ hf (eqv.symm k), ?_⟩
  exact ⟨e ≪≫ biproduct.whiskerEquiv eqv (fun j ↦ eqToIso (by rw [Equiv.symm_apply_apply]))⟩

private lemma two_smul_id_eq_zero_of_four_smul_id_eq_zero {X : A}
    (hss : IsSemisimpleObject X) (h4 : (4 : ℤ) • 𝟙 X = 0) : (2 : ℤ) • 𝟙 X = 0 := by
  obtain ⟨m, S, hS, ⟨e⟩⟩ := hss
  have hS2 : ∀ i : Fin m, (2 : ℤ) • 𝟙 (S i) = 0 := by
    intro i
    have := hS i
    have h4i : (4 : ℤ) • 𝟙 (S i) = 0 := by
      calc (4 : ℤ) • 𝟙 (S i)
          = (4 : ℤ) • (biproduct.ι S i ≫ e.inv ≫ 𝟙 X ≫ e.hom ≫ biproduct.π S i) := by simp
        _ = biproduct.ι S i ≫ e.inv ≫ ((4 : ℤ) • 𝟙 X) ≫ e.hom ≫ biproduct.π S i := by simp
        _ = 0 := by rw [h4]; simp
    have hcomp : ((2 : ℤ) • 𝟙 (S i)) ≫ ((2 : ℤ) • 𝟙 (S i)) = 0 := by
      rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, Category.comp_id, ← mul_smul]
      simpa using h4i
    by_contra hne
    have : IsIso ((2 : ℤ) • 𝟙 (S i)) := isIso_of_hom_simple hne
    have hiso : IsIso (((2 : ℤ) • 𝟙 (S i)) ≫ ((2 : ℤ) • 𝟙 (S i))) := inferInstance
    rw [hcomp] at hiso
    exact Simple.not_isZero (S i) (IsZero.of_mono_eq_zero (0 : S i ⟶ S i) rfl)
  have hbp : (2 : ℤ) • 𝟙 (⨁ S) = 0 := by
    apply biproduct.hom_ext
    intro i
    rw [Preadditive.zsmul_comp, Category.id_comp, ← Category.comp_id (biproduct.π S i),
      ← Preadditive.comp_zsmul, hS2 i, Limits.comp_zero, Limits.zero_comp]
  calc (2 : ℤ) • 𝟙 X
      = (2 : ℤ) • (e.hom ≫ 𝟙 (⨁ S) ≫ e.inv) := by simp
    _ = e.hom ≫ ((2 : ℤ) • 𝟙 (⨁ S)) ≫ e.inv := by simp
    _ = 0 := by rw [hbp]; simp

/-- **Under standard Lean axioms, non-semisimple witness**: `ModuleCat.of ℤ (ZMod 4)` is not a
semisimple object in
`ModuleCat.{0} ℤ`, because `4 • id = 0` while `2 • id ≠ 0`. -/
theorem not_isSemisimpleObject_zmod_four :
    ¬ IsSemisimpleObject (ModuleCat.of ℤ (ZMod 4)) := by
  intro hss
  have h4 : (4 : ℤ) • 𝟙 (ModuleCat.of ℤ (ZMod 4)) = 0 := by
    ext x
    change (4 : ℤ) • x = 0
    have h4z : (4 : ZMod 4) = 0 := by decide
    rw [zsmul_eq_mul, show ((4 : ℤ) : ZMod 4) = 0 from h4z, zero_mul]
  have h2 := two_smul_id_eq_zero_of_four_smul_id_eq_zero hss h4
  have hval := congrArg (fun f : ModuleCat.of ℤ (ZMod 4) ⟶ ModuleCat.of ℤ (ZMod 4) ↦ f (1 : ZMod 4))
    h2
  change (2 : ℤ) • (1 : ZMod 4) = 0 at hval
  exact absurd hval (by decide)

end SemisimpleObject

end CategoryTheory

/-! ### 2. Formally split complexes and semisimple complexes -/

namespace CategoryTheory.Triangulated.TStructure

open CategoryTheory Category Limits Pretriangulated Triangulated ZeroObject

section FormallySplit

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  (t : TStructure C)

/-- An object `K : C` is formally split with respect to a `t`-structure `t` if it is isomorphic to
the finite direct sum of its shifted `t`-cohomology objects `⨁_{i ∈ S} (ι (H^i_t K))⟦-i⟧`. -/
@[expose] def IsFormallySplit (K : C) : Prop :=
  ∃ S : Finset ℤ,
    Nonempty (K ≅ ⨁ fun i : S ↦ (t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧)

/-- Definitional expansion of `CategoryTheory.Triangulated.TStructure.IsFormallySplit`. -/
theorem isFormallySplit_def (K : C) :
    t.IsFormallySplit K =
      (∃ S : Finset ℤ,
        Nonempty (K ≅ ⨁ fun i : S ↦ (t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧)) := rfl

/-- Characterization of `CategoryTheory.Triangulated.TStructure.IsFormallySplit` as isomorphism
with a finite biproduct of shifted `t`-cohomology objects. -/
@[grind =]
theorem isFormallySplit_iff (K : C) :
    t.IsFormallySplit K ↔
      ∃ S : Finset ℤ,
        Nonempty (K ≅ ⨁ fun i : S ↦ (t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧) :=
  Iff.rfl

/-- An object `K : C` is a semisimple complex with respect to a `t`-structure `t` if it is formally
split and every `t`-cohomology object `H^i_t(K)` is semisimple in the abelian heart `t.heart`. -/
@[expose] def IsSemisimpleComplex (K : C) : Prop :=
  t.IsFormallySplit K ∧ ∀ i : ℤ, IsSemisimpleObject ((t.heartCohomology i).obj K)

/-- Definitional expansion of `CategoryTheory.Triangulated.TStructure.IsSemisimpleComplex`. -/
theorem isSemisimpleComplex_def (K : C) :
    t.IsSemisimpleComplex K =
      (t.IsFormallySplit K ∧ ∀ i : ℤ, IsSemisimpleObject ((t.heartCohomology i).obj K)) := rfl

/-- Characterization of `CategoryTheory.Triangulated.TStructure.IsSemisimpleComplex` as formal
splitting together with semisimplicity of every `t`-cohomology object. -/
@[grind =]
theorem isSemisimpleComplex_iff (K : C) :
    t.IsSemisimpleComplex K ↔
      t.IsFormallySplit K ∧ ∀ i : ℤ, IsSemisimpleObject ((t.heartCohomology i).obj K) := Iff.rfl

/-- Formal splitting is invariant under isomorphism in `C`. -/
theorem IsFormallySplit.of_iso {K L : C} (e : K ≅ L) (hK : t.IsFormallySplit K) :
    t.IsFormallySplit L := by
  obtain ⟨S, ⟨i⟩⟩ := hK
  refine ⟨S, ⟨e.symm ≪≫ i ≪≫ biproduct.mapIso fun j ↦ ?_⟩⟩
  exact (shiftFunctor C (-j.1)).mapIso (t.heart.ι.mapIso ((t.heartCohomology j.1).mapIso e))

/-- Isomorphic objects are simultaneously formally split. -/
theorem isFormallySplit_iff_of_iso {K L : C} (e : K ≅ L) :
    t.IsFormallySplit K ↔ t.IsFormallySplit L :=
  ⟨IsFormallySplit.of_iso t e, IsFormallySplit.of_iso t e.symm⟩

/-- Formal splitting is preserved by arbitrary shifts `K⟦m⟧` (`m : ℤ`). -/
theorem IsFormallySplit.shift {K : C} (hK : t.IsFormallySplit K) (m : ℤ) :
    t.IsFormallySplit (K⟦m⟧) := by
  obtain ⟨S, ⟨e⟩⟩ := hK
  let emb : ℤ ↪ ℤ := (Equiv.subRight m).toEmbedding
  let S' : Finset ℤ := S.map emb
  let eqv : S ≃ S' :=
    { toFun := fun i ↦ ⟨i.1 - m, Finset.mem_map.mpr ⟨i.1, i.2, rfl⟩⟩
      invFun := fun j ↦ ⟨j.1 + m, by
        rcases Finset.mem_map.mp j.2 with ⟨i, hi, hij⟩
        have h : j.1 + m = i := by
          change i - m = j.1 at hij; lia
        rwa [h]⟩
      left_inv := fun i ↦ Subtype.ext (by dsimp; lia)
      right_inv := fun j ↦ Subtype.ext (by dsimp; lia) }
  have hterm : ∀ i : S,
      ((t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧)⟦m⟧ ≅
        (t.heart.ι.obj ((t.heartCohomology (eqv i).1).obj (K⟦m⟧)))⟦-(eqv i).1⟧ := fun i ↦ by
    have hcoh : (t.heartCohomology i.1).obj K ≅ (t.heartCohomology (eqv i).1).obj (K⟦m⟧) :=
      t.heartCohomology₀.mapIso ((shiftFunctorAdd' C m (i.1 - m) i.1 (by lia)).app K)
    exact ((shiftFunctorAdd' C (-i.1) m (-(i.1 - m)) (by lia)).app _).symm ≪≫
      (shiftFunctor C (-(eqv i).1)).mapIso (t.heart.ι.mapIso hcoh)
  let e1 : K⟦m⟧ ≅ ⨁ fun i : S ↦ ((t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧)⟦m⟧ :=
    (shiftFunctor C m).mapIso e ≪≫ (shiftFunctor C m).mapBiproduct _
  let e2 : (⨁ fun i : S ↦ ((t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧)⟦m⟧) ≅
      ⨁ fun i : S ↦ (t.heart.ι.obj ((t.heartCohomology (eqv i).1).obj (K⟦m⟧)))⟦-(eqv i).1⟧ :=
    biproduct.mapIso hterm
  let G : S' → C := fun j ↦ (t.heart.ι.obj ((t.heartCohomology j.1).obj (K⟦m⟧)))⟦-j.1⟧
  let e3 : (⨁ fun i : S ↦ G (eqv i)) ≅ ⨁ G :=
    { hom := biproduct.lift fun j ↦
        biproduct.π (fun i ↦ G (eqv i)) (eqv.symm j) ≫ eqToHom (congrArg G (eqv.apply_symm_apply j))
      inv := biproduct.lift fun i ↦ biproduct.π G (eqv i)
      hom_inv_id := by
        apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro i'
        by_cases h : i = i'
        · subst h; simp [eqv.symm_apply_apply]
        · simp [biproduct.ι_π_ne _ h]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext; intro j'
        by_cases h : j = j'
        · subst h; simp
        · simp [biproduct.ι_π_ne _ h] }
  exact ⟨S', ⟨e1 ≪≫ e2 ≪≫ e3⟩⟩

/-- The zero object `0 : C` is formally split (indexed by `∅ : Finset ℤ`). -/
@[simp]
theorem isFormallySplit_zero : t.IsFormallySplit (0 : C) := by
  refine ⟨∅, ⟨(isZero_zero C).iso ?_⟩⟩
  exact (IsZero.iff_id_eq_zero _).2
    (biproduct.hom_ext _ _ fun i ↦ (Finset.notMem_empty i.1 i.2).elim)

private noncomputable def heartCohomologyZeroObjIso {X : C} (hX : t.heart X) :
    (t.heartCohomology 0).obj X ≅ ⟨X, hX⟩ :=
  t.heartCohomology₀.mapIso ((shiftFunctorZero C ℤ).app X) ≪≫
    t.ιCompHeartCohomology₀Iso.app ⟨X, hX⟩

/-- Every object lying in the heart `t.heart` is formally split (with support `{0}`). -/
theorem isFormallySplit_of_mem_heart {X : C} (hX : t.heart X) : t.IsFormallySplit X := by
  refine ⟨{0}, ?_⟩
  let _ : Unique ({0} : Finset ℤ) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩
      uniq := fun ⟨a, ha⟩ ↦ Subtype.ext (Finset.mem_singleton.mp ha) }
  let e0 : (t.heart.ι.obj ((t.heartCohomology 0).obj X))⟦-(0 : ℤ)⟧ ≅ X :=
    (shiftFunctorZero C ℤ).app (t.heart.ι.obj ((t.heartCohomology 0).obj X)) ≪≫
      t.heart.ι.mapIso (t.heartCohomologyZeroObjIso hX)
  exact ⟨e0.symm ≪≫ (biproductUniqueIso
    (fun i : ({0} : Finset ℤ) ↦ (t.heart.ι.obj ((t.heartCohomology i.1).obj X))⟦-i.1⟧)).symm⟩

/-- Every shifted heart object `X⟦-m⟧` (`m : ℤ`) is formally split. -/
theorem isFormallySplit_shift_of_mem_heart {X : C} (hX : t.heart X) (m : ℤ) :
    t.IsFormallySplit (X⟦-m⟧) :=
  (t.isFormallySplit_of_mem_heart hX).shift t (-m)

/-- Being a semisimple complex is invariant under isomorphism in `C`. -/
theorem IsSemisimpleComplex.of_iso {K L : C} (e : K ≅ L) (hK : t.IsSemisimpleComplex K) :
    t.IsSemisimpleComplex L :=
  ⟨hK.1.of_iso t e, fun i ↦ (hK.2 i).of_iso ((t.heartCohomology i).mapIso e)⟩

/-- Isomorphic objects are simultaneously semisimple complexes. -/
theorem isSemisimpleComplex_iff_of_iso {K L : C} (e : K ≅ L) :
    t.IsSemisimpleComplex K ↔ t.IsSemisimpleComplex L :=
  ⟨IsSemisimpleComplex.of_iso t e, IsSemisimpleComplex.of_iso t e.symm⟩

/-- Being a semisimple complex is preserved by arbitrary shifts `K⟦m⟧` (`m : ℤ`). -/
theorem IsSemisimpleComplex.shift {K : C} (hK : t.IsSemisimpleComplex K) (m : ℤ) :
    t.IsSemisimpleComplex (K⟦m⟧) := by
  refine ⟨hK.1.shift t m, fun i ↦ ?_⟩
  have hcoh : (t.heartCohomology (m + i)).obj K ≅ (t.heartCohomology i).obj (K⟦m⟧) :=
    t.heartCohomology₀.mapIso ((shiftFunctorAdd' C m i (m + i) rfl).app K)
  exact (hK.2 (m + i)).of_iso hcoh

/-- The zero object `0 : C` is a semisimple complex. -/
@[simp]
theorem isSemisimpleComplex_zero : t.IsSemisimpleComplex (0 : C) :=
  ⟨t.isFormallySplit_zero, fun i ↦
    IsSemisimpleObject.of_isZero ((t.heartCohomology i).map_isZero (isZero_zero C))⟩

/-- Every object of the heart `t.heart` whose heart object is semisimple is a semisimple complex. -/
theorem isSemisimpleComplex_of_mem_heart_of_isSemisimpleObject {X : C} (hX : t.heart X)
    (hss : IsSemisimpleObject (⟨X, hX⟩ : t.heart.FullSubcategory)) : t.IsSemisimpleComplex X := by
  refine ⟨t.isFormallySplit_of_mem_heart hX, fun i ↦ ?_⟩
  by_cases hi : i = 0
  · subst hi
    exact hss.of_iso (t.heartCohomologyZeroObjIso hX).symm
  · have hmem := (t.mem_heart_iff X).1 hX
    have : t.IsLE X 0 := hmem.1
    have : t.IsGE X 0 := hmem.2
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · have : t.IsGE (X⟦i⟧) (-i) := t.isGE_shift X 0 i (-i) (by lia)
      have : t.IsGE (X⟦i⟧) 1 := t.isGE_of_ge (X⟦i⟧) 1 (-i) (by lia)
      exact IsSemisimpleObject.of_isZero (t.isZero_heartCohomology₀_obj_of_isGE (X⟦i⟧))
    · have : t.IsLE (X⟦i⟧) (-i) := t.isLE_shift X 0 i (-i) (by lia)
      have : t.IsLE (X⟦i⟧) (-1) := t.isLE_of_le (X⟦i⟧) (-i) (-1) (by lia)
      exact IsSemisimpleObject.of_isZero (t.isZero_heartCohomology₀_obj_of_isLE (X⟦i⟧))

/-- Every shifted semisimple heart object `X⟦-m⟧` (`m : ℤ`) is a semisimple complex. -/
theorem isSemisimpleComplex_shift_of_mem_heart {X : C} (hX : t.heart X)
    (hss : IsSemisimpleObject (⟨X, hX⟩ : t.heart.FullSubcategory)) (m : ℤ) :
    t.IsSemisimpleComplex (X⟦-m⟧) :=
  (t.isSemisimpleComplex_of_mem_heart_of_isSemisimpleObject hX hss).shift t (-m)

/-- Every simple object of the abelian heart `t.heart.FullSubcategory` defines a semisimple
complex in `C`. -/
theorem isSemisimpleComplex_of_simple_heart (X : t.heart.FullSubcategory) [Simple X] :
    t.IsSemisimpleComplex (t.heart.ι.obj X) :=
  t.isSemisimpleComplex_of_mem_heart_of_isSemisimpleObject X.2 (isSemisimpleObject_of_simple X)

/-- Every shifted simple object `(t.heart.ι.obj X)⟦-m⟧` (`m : ℤ`) of the abelian heart is a
semisimple complex in `C`. -/
theorem isSemisimpleComplex_shift_of_simple_heart (X : t.heart.FullSubcategory) [Simple X]
    (m : ℤ) : t.IsSemisimpleComplex ((t.heart.ι.obj X)⟦-m⟧) :=
  (t.isSemisimpleComplex_of_simple_heart X).shift t (-m)

/-- Any additive functor `F : C ⥤ D` into a preadditive category preserves the formal splitting
decomposition of any formally split object `K`. -/
theorem IsFormallySplit.map_additive {D : Type u₂} [Category.{v₂} D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {K : C} (hK : t.IsFormallySplit K) :
    ∃ S : Finset ℤ,
      Nonempty (F.obj K ≅
        ⨁ fun i : S ↦ F.obj ((t.heart.ι.obj ((t.heartCohomology i.1).obj K))⟦-i.1⟧)) := by
  obtain ⟨S, ⟨e⟩⟩ := hK
  exact ⟨S, ⟨F.mapIso e ≪≫ F.mapBiproduct _⟩⟩

end FormallySplit

/-! ### 3. Derived-category witnesses -/

section DerivedCategoryWitnesses

private noncomputable def derivedSingleHeartLift (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] :
    A ⥤ (DerivedCategory.TStructure.t : TStructure (DerivedCategory A)).heart.FullSubcategory :=
  DerivedCategory.TStructure.t.heart.lift (DerivedCategory.singleFunctor A 0)
    fun _ ↦ (DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩

private lemma isEquivalence_derivedSingleHeartLift (A : Type u) [Category.{v} A] [Abelian A]
    [HasDerivedCategory.{w} A] : (derivedSingleHeartLift A).IsEquivalence := by
  let t : TStructure (DerivedCategory A) := DerivedCategory.TStructure.t
  let F := derivedSingleHeartLift A
  have hcomp : F ⋙ t.heart.ι ≅ DerivedCategory.singleFunctor A 0 := t.heart.liftCompιIso _ _
  have : (F ⋙ t.heart.ι).Faithful := Functor.Faithful.of_iso hcomp.symm
  have : F.Faithful := Functor.Faithful.of_comp F t.heart.ι
  have : (F ⋙ t.heart.ι).Full := Functor.Full.of_iso hcomp.symm
  have : F.Full := Functor.Full.of_comp_faithful F t.heart.ι
  have : F.EssSurj :=
    { mem_essImage X := by
        have hmem := (t.mem_heart_iff X.obj).1 X.2
        have : X.obj.IsLE 0 := hmem.1
        have : X.obj.IsGE 0 := hmem.2
        obtain ⟨Y, ⟨e⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X.obj 0
        exact ⟨Y, ⟨t.heart.isoMk e.symm⟩⟩ }
  exact { }

private lemma isSemisimpleObject_moduleCat_of_finiteDimensional (K : Type u) [Field K]
    (V : ModuleCat.{u} K) [FiniteDimensional K V] : IsSemisimpleObject V := by
  let n := Module.finrank K V
  have hsimple : Simple (ModuleCat.of K K) := simple_of_finrank_eq_one (Module.finrank_self K)
  let eCat : V ≅ ModuleCat.of K (Fin n → K) := (Module.finBasis K V).equivFun.toModuleIso
  let eBip : ModuleCat.of K (Fin n → K) ≅ ⨁ (fun _ : Fin n ↦ ModuleCat.of K K) :=
    { hom := biproduct.lift fun i ↦ ModuleCat.ofHom (LinearMap.proj i)
      inv := biproduct.desc fun i ↦ ModuleCat.ofHom (LinearMap.single K (fun _ : Fin n ↦ K) i)
      hom_inv_id := by
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro v
        rw [biproduct.lift_desc]; ext j; simp [Finset.sum_apply, Pi.single_apply]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
        apply ModuleCat.hom_ext; apply LinearMap.ext; intro x
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij] }
  exact ⟨n, fun _ ↦ ModuleCat.of K K, fun _ ↦ hsimple, ⟨eCat ≪≫ eBip⟩⟩

private lemma derivedCategory_field_hom_eq_zero_of_lt {K : Type u} [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)]
    {X Y : DerivedCategory (ModuleCat.{u} K)} {a b : ℤ}
    [X.IsGE b] [X.IsLE b] [Y.IsGE a] [Y.IsLE a] (hab : a < b) (φ : X ⟶ Y) : φ = 0 := by
  obtain ⟨P, ⟨eP⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE X b
  obtain ⟨Q, ⟨eQ⟩⟩ := DerivedCategory.exists_iso_singleFunctor_obj_of_isGE_of_isLE Y a
  have : Module.Projective K P := Module.Projective.of_free
  have : Projective P := ModuleCat.projective_of_categoryTheory_projective P
  let iP := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} K) b).app P
  let iQ := (DerivedCategory.singleFunctorIsoCompQ (ModuleCat.{u} K) a).app Q
  let ψ : DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} K) b).obj P) ⟶
      DerivedCategory.Q.obj ((CochainComplex.singleFunctor (ModuleCat.{u} K) a).obj Q) :=
    iP.inv ≫ eP.inv ≫ φ ≫ eQ.hom ≫ iQ.hom
  have hψ : ψ = 0 := DerivedCategory.from_singleFunctor_obj_eq_zero_of_projective ψ a hab
  have h1 : eP.inv ≫ φ ≫ eQ.hom = 0 := by
    rw [← cancel_epi iP.inv, ← cancel_mono iQ.hom, Category.assoc, Category.assoc,
      comp_zero, zero_comp]
    simpa [ψ, Category.assoc] using hψ
  rw [← cancel_epi eP.inv, ← cancel_mono eQ.hom, Category.assoc, comp_zero, zero_comp]
  exact h1

private lemma derivedCategory_field_isFormallySplit_Icc {K : Type u} [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] :
    ∀ (n : ℕ) (a b : ℤ) (C : DerivedCategory (ModuleCat.{u} K))
      [C.IsGE a] [C.IsLE b],
      b - a ≤ n →
      Nonempty (C ≅ ⨁ fun i : Finset.Icc a b ↦
        (DerivedCategory.TStructure.t.heart.ι.obj
          ((DerivedCategory.TStructure.t.heartCohomology i.1).obj C))⟦-i.1⟧) := by
  let t : TStructure (DerivedCategory (ModuleCat.{u} K)) := DerivedCategory.TStructure.t
  intro n
  induction n with
  | zero =>
    intro a b C _ _ hle
    by_cases hba : b < a
    · have hzero : IsZero C := by
        have : t.IsLE C (a - 1) := t.isLE_of_le C b (a - 1) (by lia)
        exact t.isZero C (a - 1) a (by lia)
      refine ⟨hzero.iso ((IsZero.iff_id_eq_zero _).2 (biproduct.hom_ext _ _ fun i ↦ ?_))⟩
      exfalso
      rcases Finset.mem_Icc.mp i.2 with ⟨h1, h2⟩
      lia
    · have hab : a = b := by lia
      subst hab
      have hheart : t.heart (C⟦a⟧) := (t.mem_heart_iff _).2
        ⟨t.isLE_shift C a a 0 (by lia), t.isGE_shift C a a 0 (by lia)⟩
      let _ : Unique (Finset.Icc a a) :=
        { default := ⟨a, Finset.left_mem_Icc.mpr le_rfl⟩
          uniq := fun ⟨x, hx⟩ ↦ Subtype.ext (by
            rcases Finset.mem_Icc.mp hx with ⟨h1, h2⟩; lia) }
      have hcoh : (t.heartCohomology a).obj C ≅ ⟨C⟦a⟧, hheart⟩ :=
        t.ιCompHeartCohomology₀Iso.app ⟨C⟦a⟧, hheart⟩
      let e0 : C ≅ (t.heart.ι.obj ((t.heartCohomology a).obj C))⟦-a⟧ :=
        ((shiftFunctorZero _ ℤ).app C).symm ≪≫
          (shiftFunctorAdd' _ a (-a) 0 (by lia)).app C ≪≫
          (shiftFunctor _ (-a)).mapIso (t.heart.ι.mapIso hcoh.symm)
      exact ⟨e0 ≪≫ (biproductUniqueIso (fun i : Finset.Icc a a ↦
        (t.heart.ι.obj ((t.heartCohomology i.1).obj C))⟦-i.1⟧)).symm⟩
  | succ n ih =>
    intro a b C _ _ hle
    by_cases hba : b ≤ a
    · exact ih a b C (by lia)
    · have hab : a + 1 ≤ b := by lia
      let T := (t.triangleLTGE (a + 1)).obj C
      have hT := t.triangleLTGE_distinguished (a + 1) C
      have h1_le : T.obj₁.IsLE a :=
        t.isLE_truncLT_obj C (a + 1) a (by lia)
      have h1_ge : T.obj₁.IsGE a :=
        inferInstanceAs (t.IsGE ((t.truncLT (a + 1)).obj C) a)
      have h3_ge : T.obj₃.IsGE (a + 1) :=
        inferInstanceAs (t.IsGE ((t.truncGE (a + 1)).obj C) (a + 1))
      have h3_le : T.obj₃.IsLE b :=
        inferInstanceAs (t.IsLE ((t.truncGE (a + 1)).obj C) b)
      obtain ⟨e3⟩ := ih (a + 1) b T.obj₃ (by lia)
      have hmor3 : T.mor₃ = 0 := by
        rw [← cancel_epi e3.inv, comp_zero]
        apply biproduct.hom_ext'; intro i
        have hi : a + 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
        have : ((t.heart.ι.obj ((t.heartCohomology i.1).obj T.obj₃))⟦-i.1⟧).IsLE i.1 := by
          have : t.IsLE (t.heart.ι.obj ((t.heartCohomology i.1).obj T.obj₃)) 0 :=
            ((t.mem_heart_iff _).1 ((t.heartCohomology i.1).obj T.obj₃).2).1
          exact t.isLE_shift _ 0 (-i.1) i.1 (by lia)
        have : ((t.heart.ι.obj ((t.heartCohomology i.1).obj T.obj₃))⟦-i.1⟧).IsGE i.1 := by
          have : t.IsGE (t.heart.ι.obj ((t.heartCohomology i.1).obj T.obj₃)) 0 :=
            ((t.mem_heart_iff _).1 ((t.heartCohomology i.1).obj T.obj₃).2).2
          exact t.isGE_shift _ 0 (-i.1) i.1 (by lia)
        have : (T.obj₁⟦(1 : ℤ)⟧).IsLE (a - 1) := t.isLE_shift T.obj₁ a 1 (a - 1) (by lia)
        have : (T.obj₁⟦(1 : ℤ)⟧).IsGE (a - 1) := t.isGE_shift T.obj₁ a 1 (a - 1) (by lia)
        rw [comp_zero]
        exact derivedCategory_field_hom_eq_zero_of_lt
          (X := (t.heart.ι.obj ((t.heartCohomology i.1).obj T.obj₃))⟦-i.1⟧)
          (Y := T.obj₁⟦(1 : ℤ)⟧) (a := a - 1) (b := i.1) (by lia) _
      obtain ⟨eC, _, _⟩ := Pretriangulated.exists_iso_binaryBiproduct_of_distTriang T hT hmor3
      have h1heart : t.heart (T.obj₁⟦a⟧) := (t.mem_heart_iff _).2
        ⟨t.isLE_shift T.obj₁ a a 0 (by lia), t.isGE_shift T.obj₁ a a 0 (by lia)⟩
      have hadd : ∀ k : ℤ, (t.heartCohomology k).Additive := fun k ↦ by
        change (shiftFunctor _ k ⋙ t.heartCohomology₀).Additive
        infer_instance
      have hcoh1_a : (t.heartCohomology a).obj T.obj₁ ≅ (t.heartCohomology a).obj C := by
        have := hadd a
        have h3zero : IsZero ((t.heartCohomology a).obj T.obj₃) := by
          have : t.IsGE (T.obj₃⟦a⟧) 1 := t.isGE_shift T.obj₃ (a + 1) a 1 (by lia)
          exact t.isZero_heartCohomology₀_obj_of_isGE (T.obj₃⟦a⟧)
        let eInl : (t.heartCohomology a).obj T.obj₁ ≅
            (t.heartCohomology a).obj (T.obj₁ ⊞ T.obj₃) :=
          { hom := (t.heartCohomology a).map biprod.inl
            inv := (t.heartCohomology a).map biprod.fst
            hom_inv_id := by rw [← Functor.map_comp, biprod.inl_fst, Functor.map_id]
            inv_hom_id := by
              have htot : biprod.fst ≫ biprod.inl =
                  𝟙 (T.obj₁ ⊞ T.obj₃) - biprod.snd ≫ biprod.inr :=
                eq_sub_of_add_eq (biprod.total (X := T.obj₁) (Y := T.obj₃))
              rw [← Functor.map_comp, htot, Functor.map_sub, Functor.map_id, Functor.map_comp,
                h3zero.eq_of_src ((t.heartCohomology a).map biprod.inr) 0, comp_zero, sub_zero] }
        exact eInl ≪≫ (t.heartCohomology a).mapIso eC.symm
      have hcoh3_i : ∀ i : Finset.Icc (a + 1) b,
          (t.heartCohomology i.1).obj T.obj₃ ≅ (t.heartCohomology i.1).obj C := fun i ↦ by
        have := hadd i.1
        have hi : a + 1 ≤ i.1 := (Finset.mem_Icc.mp i.2).1
        have h1zero : IsZero ((t.heartCohomology i.1).obj T.obj₁) := by
          have : t.IsLE (T.obj₁⟦i.1⟧) (a - i.1) := t.isLE_shift T.obj₁ a i.1 (a - i.1) (by lia)
          have : t.IsLE (T.obj₁⟦i.1⟧) (-1) := t.isLE_of_le _ (a - i.1) (-1) (by lia)
          exact t.isZero_heartCohomology₀_obj_of_isLE (T.obj₁⟦i.1⟧)
        let eInr : (t.heartCohomology i.1).obj T.obj₃ ≅
            (t.heartCohomology i.1).obj (T.obj₁ ⊞ T.obj₃) :=
          { hom := (t.heartCohomology i.1).map biprod.inr
            inv := (t.heartCohomology i.1).map biprod.snd
            hom_inv_id := by rw [← Functor.map_comp, biprod.inr_snd, Functor.map_id]
            inv_hom_id := by
              have htot : biprod.snd ≫ biprod.inr =
                  𝟙 (T.obj₁ ⊞ T.obj₃) - biprod.fst ≫ biprod.inl :=
                eq_sub_of_add_eq' (biprod.total (X := T.obj₁) (Y := T.obj₃))
              rw [← Functor.map_comp, htot, Functor.map_sub, Functor.map_id, Functor.map_comp,
                h1zero.eq_of_src ((t.heartCohomology i.1).map biprod.inl) 0, comp_zero, sub_zero] }
        exact eInr ≪≫ (t.heartCohomology i.1).mapIso eC.symm
      let h1iso : (⟨T.obj₁⟦a⟧, h1heart⟩ : t.heart.FullSubcategory) ≅
          (t.heartCohomology a).obj T.obj₁ :=
        (t.ιCompHeartCohomology₀Iso.app ⟨T.obj₁⟦a⟧, h1heart⟩).symm
      let e1 : T.obj₁ ≅ (t.heart.ι.obj ((t.heartCohomology a).obj C))⟦-a⟧ :=
        ((shiftFunctorZero _ ℤ).app T.obj₁).symm ≪≫
          (shiftFunctorAdd' _ a (-a) 0 (by lia)).app T.obj₁ ≪≫
          (shiftFunctor _ (-a)).mapIso (t.heart.ι.mapIso (h1iso ≪≫ hcoh1_a))
      let e3' : T.obj₃ ≅ ⨁ fun i : Finset.Icc (a + 1) b ↦
          (t.heart.ι.obj ((t.heartCohomology i.1).obj C))⟦-i.1⟧ :=
        e3 ≪≫ biproduct.mapIso fun i ↦
          (shiftFunctor _ (-i.1)).mapIso (t.heart.ι.mapIso (hcoh3_i i))
      let F : Finset.Icc a b → DerivedCategory (ModuleCat.{u} K) :=
        fun i ↦ (t.heart.ι.obj ((t.heartCohomology i.1).obj C))⟦-i.1⟧
      have ha_mem : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, by lia⟩
      let inc : Finset.Icc (a + 1) b → Finset.Icc a b :=
        fun j ↦ ⟨j.1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp j.2).1; lia,
          (Finset.mem_Icc.mp j.2).2⟩⟩
      let eSplit : (F ⟨a, ha_mem⟩ ⊞ ⨁ fun j : Finset.Icc (a + 1) b ↦ F (inc j)) ≅ ⨁ F :=
        { hom := biproduct.lift fun i ↦
            if h : i.1 = a then
              biprod.fst ≫ eqToHom (congrArg F (Subtype.ext h.symm))
            else
              biprod.snd ≫ biproduct.π (fun j ↦ F (inc j))
                ⟨i.1, Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp i.2).1; lia,
                  (Finset.mem_Icc.mp i.2).2⟩⟩
          inv := biprod.lift
            (biproduct.π F ⟨a, ha_mem⟩)
            (biproduct.lift fun j ↦ biproduct.π F (inc j))
          hom_inv_id := by
            apply biprod.hom_ext
            · apply biprod.hom_ext'
              · simp
              · apply biproduct.hom_ext'; intro j
                simp
            · apply biprod.hom_ext'
              · apply biproduct.hom_ext; intro j
                have hj : j.1 ≠ a := by have := (Finset.mem_Icc.mp j.2).1; lia
                simp [inc, hj]
              · apply biproduct.hom_ext'; intro j; apply biproduct.hom_ext; intro j'
                have hj' : j'.1 ≠ a := by have := (Finset.mem_Icc.mp j'.2).1; lia
                by_cases hjj : j = j'
                · subst hjj; simp [inc, hj']
                · simp [inc, hj', biproduct.ι_π_ne _ hjj]
          inv_hom_id := by
            apply biproduct.hom_ext; intro i
            by_cases h : i.1 = a
            · have hi : i = ⟨a, ha_mem⟩ := Subtype.ext h
              subst hi; simp
            · simp [h, inc] }
      exact ⟨eC ≪≫ biprod.mapIso e1 e3' ≪≫ eSplit⟩

/-- **Under standard Lean axioms, derived-category formal splitting over fields**: every
cohomologically bounded
object `C` in `DerivedCategory (ModuleCat.{u} K)` (satisfying `[C.IsGE a]` and `[C.IsLE b]`) is
formally split with respect to the canonical `t`-structure. -/
theorem derivedCategory_field_isFormallySplit_of_isGE_of_isLE (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] (C : DerivedCategory (ModuleCat.{u} K))
    (a b : ℤ) [C.IsGE a] [C.IsLE b] :
    DerivedCategory.TStructure.t.IsFormallySplit C :=
  ⟨Finset.Icc a b, derivedCategory_field_isFormallySplit_Icc (b - a).toNat a b C (by lia)⟩

/-- **Under standard Lean axioms, derived-category semisimple complex criterion over fields**:
every cohomologically
bounded object `C` in `DerivedCategory (ModuleCat.{u} K)` whose cohomology spaces
`(DerivedCategory.homologyFunctor (ModuleCat.{u} K) i).obj C` are finite-dimensional over `K` for
all `i : ℤ` is a semisimple complex for the canonical `t`-structure. -/
theorem derivedCategory_field_isSemisimpleComplex_of_bounded (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] (C : DerivedCategory (ModuleCat.{u} K))
    (a b : ℤ) [C.IsGE a] [C.IsLE b]
    (hfin : ∀ i : ℤ, FiniteDimensional K
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} K) i).obj C)) :
    DerivedCategory.TStructure.t.IsSemisimpleComplex C := by
  let t : TStructure (DerivedCategory (ModuleCat.{u} K)) := DerivedCategory.TStructure.t
  obtain ⟨eSplit⟩ := derivedCategory_field_isFormallySplit_Icc (b - a).toNat a b C (by lia)
  refine ⟨⟨Finset.Icc a b, ⟨eSplit⟩⟩, fun i ↦ ?_⟩
  by_cases hi : i ∈ Finset.Icc a b
  · have := isEquivalence_derivedSingleHeartLift (ModuleCat.{u} K)
    let eqv := (derivedSingleHeartLift (ModuleCat.{u} K)).asEquivalence
    let Y := eqv.inverse.obj ((t.heartCohomology i).obj C)
    have h0 : eqv.functor.obj Y ≅ (t.heartCohomology i).obj C := eqv.counitIso.app _
    have h1 : (DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj Y ≅
        t.heart.ι.obj ((t.heartCohomology i).obj C) :=
      ((t.heart.liftCompιIso (DerivedCategory.singleFunctor (ModuleCat.{u} K) 0) _).app Y).symm ≪≫
        t.heart.ι.mapIso h0
    have hshift : (DerivedCategory.singleFunctor (ModuleCat.{u} K) i).obj Y ≅
        (t.heart.ι.obj ((t.heartCohomology i).obj C))⟦-i⟧ :=
      (((DerivedCategory.singleFunctors (ModuleCat.{u} K)).shiftIso (-i) i 0 (by lia)).app Y).symm
        ≪≫ (shiftFunctor _ (-i)).mapIso h1
    let H := DerivedCategory.homologyFunctor (ModuleCat.{u} K) i
    let F : Finset.Icc a b → DerivedCategory (ModuleCat.{u} K) :=
      fun j ↦ (t.heart.ι.obj ((t.heartCohomology j.1).obj C))⟦-j.1⟧
    have hzero_ne : ∀ j : Finset.Icc a b, j ≠ ⟨i, hi⟩ → IsZero (H.obj (F j)) := by
      intro j hj
      have hjne : j.1 ≠ i := fun h ↦ hj (Subtype.ext h)
      have hFj_le : (F j).IsLE j.1 := by
        have : t.IsLE (t.heart.ι.obj ((t.heartCohomology j.1).obj C)) 0 :=
          ((t.mem_heart_iff _).1 ((t.heartCohomology j.1).obj C).2).1
        exact t.isLE_shift _ 0 (-j.1) j.1 (by lia)
      have hFj_ge : (F j).IsGE j.1 := by
        have : t.IsGE (t.heart.ι.obj ((t.heartCohomology j.1).obj C)) 0 :=
          ((t.mem_heart_iff _).1 ((t.heartCohomology j.1).obj C).2).2
        exact t.isGE_shift _ 0 (-j.1) j.1 (by lia)
      rcases lt_or_gt_of_ne hjne with hlt | hgt
      · exact DerivedCategory.isZero_of_isLE (F j) j.1 i hlt
      · exact DerivedCategory.isZero_of_isGE (F j) j.1 i hgt
    let eProj : H.obj (F ⟨i, hi⟩) ≅ ⨁ fun j : Finset.Icc a b ↦ H.obj (F j) :=
      { hom := biproduct.ι (fun j ↦ H.obj (F j)) ⟨i, hi⟩
        inv := biproduct.π (fun j ↦ H.obj (F j)) ⟨i, hi⟩
        hom_inv_id := by simp
        inv_hom_id := by
          apply biproduct.hom_ext'; intro j
          by_cases hji : j = ⟨i, hi⟩
          · subst hji; simp
          · exact (hzero_ne j hji).eq_of_src _ _ }
    have hY_H : Y ≅ H.obj C :=
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} K) i).app Y).symm ≪≫
        H.mapIso hshift ≪≫ eProj ≪≫ (H.mapBiproduct F).symm ≪≫ H.mapIso eSplit.symm
    have hfinY : FiniteDimensional K Y := by
      have := hfin i
      exact Module.Finite.equiv hY_H.symm.toLinearEquiv
    exact ((isSemisimpleObject_moduleCat_of_finiteDimensional K Y).of_equivalence eqv).of_iso h0
  · have hlt : i < a ∨ b < i := by
      rw [Finset.mem_Icc] at hi
      lia
    rcases hlt with h1 | h2
    · have : t.IsGE (C⟦i⟧) (a - i) := t.isGE_shift C a i (a - i) (by lia)
      have : t.IsGE (C⟦i⟧) 1 := t.isGE_of_ge (C⟦i⟧) 1 (a - i) (by lia)
      exact IsSemisimpleObject.of_isZero (t.isZero_heartCohomology₀_obj_of_isGE (C⟦i⟧))
    · have : t.IsLE (C⟦i⟧) (b - i) := t.isLE_shift C b i (b - i) (by lia)
      have : t.IsLE (C⟦i⟧) (-1) := t.isLE_of_le (C⟦i⟧) (b - i) (-1) (by lia)
      exact IsSemisimpleObject.of_isZero (t.isZero_heartCohomology₀_obj_of_isLE (C⟦i⟧))

/-- **Under standard Lean axioms, derived-category base case**: for any field `K` and
finite-dimensional
`V : ModuleCat.{u} K`, the degree-`0` single complex `V[0]` in `DerivedCategory (ModuleCat.{u} K)`
is a semisimple complex for the canonical `t`-structure. -/
theorem derivedCategory_field_single_isSemisimpleComplex (K : Type u) [Field K]
    [HasDerivedCategory.{w} (ModuleCat.{u} K)] (V : ModuleCat.{u} K) [FiniteDimensional K V] :
    DerivedCategory.TStructure.t.IsSemisimpleComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} K) 0).obj V) := by
  have hV_ss : IsSemisimpleObject V := isSemisimpleObject_moduleCat_of_finiteDimensional K V
  have := isEquivalence_derivedSingleHeartLift (ModuleCat.{u} K)
  let eqv := (derivedSingleHeartLift (ModuleCat.{u} K)).asEquivalence
  exact DerivedCategory.TStructure.t.isSemisimpleComplex_of_mem_heart_of_isSemisimpleObject
    ((DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩)
    (hV_ss.of_equivalence eqv)

/-- **Under standard Lean axioms, non-semisimple complex witness**: the single complex `(ℤ/4ℤ)[0]`
in
`DerivedCategory (ModuleCat.{0} ℤ)` is not a semisimple complex for the canonical `t`-structure. -/
theorem not_isSemisimpleComplex_single_zmod_four
    [HasDerivedCategory.{w} (ModuleCat.{0} ℤ)] :
    ¬ DerivedCategory.TStructure.t.IsSemisimpleComplex
        ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) := by
  intro hss
  have := isEquivalence_derivedSingleHeartLift (ModuleCat.{0} ℤ)
  let eqv := (derivedSingleHeartLift (ModuleCat.{0} ℤ)).asEquivalence
  have hmem : DerivedCategory.TStructure.t.heart
      ((DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ZMod 4))) :=
    (DerivedCategory.TStructure.t.mem_heart_iff _).2 ⟨inferInstance, inferInstance⟩
  have hH0 : IsSemisimpleObject (eqv.functor.obj (ModuleCat.of ℤ (ZMod 4))) :=
    (hss.2 0).of_iso (DerivedCategory.TStructure.t.heartCohomologyZeroObjIso hmem)
  have hZ4 : IsSemisimpleObject (ModuleCat.of ℤ (ZMod 4)) :=
    (hH0.of_equivalence eqv.symm).of_iso (eqv.unitIso.app (ModuleCat.of ℤ (ZMod 4))).symm
  exact not_isSemisimpleObject_zmod_four hZ4

end DerivedCategoryWitnesses

end CategoryTheory.Triangulated.TStructure
