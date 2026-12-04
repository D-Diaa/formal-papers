/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Bicategory.Homotopy
public import Mathlib.CategoryTheory.Bicategory.Opposites
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Bicategorical Bizero Objects, Two-Monomorphisms, Two-Kernels, and Equivalence Duality

This module develops the general theory of bizero and strong bizero objects, essentially null
`1`-morphisms, trivial objects, faithful and `2`-monic/`2`-epic `1`-morphisms, `2`-kernels and
`2`-cokernels, 1-cell opposite duality via `Bᵒᵖ`, and discretisation bridges for
`LocallyDiscrete C`:

1. **Internal equivalences in `Bᵒᵖ`**: `isEquivalence_op_iff` and `isEquivalence_unop_iff`.
2. **Bizero and strong bizero objects (`IsBizero`, `HasBizero`, `FactorsThrough`, `IsStrongBizero`,
   `HasStrongBizero`)**: equivalence of all bizero objects, uniqueness of `2`-cells into
   morphisms factoring through a strong bizero object, and propagation of strongness across bizero
   objects.
3. **Essentially null morphisms and trivial objects (`bizeroObj`, `nullHom`, `IsEssNull`,
   `IsTrivialObj`, `ReflectsNull`, `CoreflectsNull`)**: choice-independence of `IsEssNull`,
   contractibility of parallel `2`-cells between essentially null `1`-morphisms, characterization
   of trivial objects as bizero objects, and `Bᵒᵖ` duality.
4. **Faithful `1`-cells, `2`-monomorphisms, and `2`-epimorphisms (`IsFaithful1Cell`,
   `IsCofaithful1Cell`, `IsTwoMono`, `IsTwoEpi`)**: representable characterizations via `postcomp`
   and `precomp`, `2`-isomorphism lifting, closure under composition and `2`-isomorphisms, and
   reflection/coreflection of null `1`-morphisms.
5. **`2`-kernels and `2`-cokernels (`IsTwoKernel`, `IsTwoCokernel`)**: `Bᵒᵖ` duality, uniqueness
   up to internal equivalence, invariance under `2`-isomorphisms, and triviality of `2`-kernels of
   `2`-monomorphisms (and dually `2`-cokernels of `2`-epimorphisms).
6. **Discretisation bridges (`LocallyDiscrete C`)**: exact equivalence between `1`-categorical zero
   objects, monomorphisms, epimorphisms, kernels, and cokernels in `C` and their bicategorical
   counterparts in `LocallyDiscrete C`, together with a concrete nontrivial existence theorem.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.CategoryTheory.Bicategory.IsBizero`, `PaperLib.CategoryTheory.Bicategory.HasBizero`,
  `PaperLib.CategoryTheory.Bicategory.FactorsThrough`,
  `PaperLib.CategoryTheory.Bicategory.IsStrongBizero`,
  `PaperLib.CategoryTheory.Bicategory.HasStrongBizero`: bizero objects, factorization, and strong
  bizero objects in a bicategory.
* `PaperLib.CategoryTheory.Bicategory.bizeroObj`, `PaperLib.CategoryTheory.Bicategory.toBizero`,
  `PaperLib.CategoryTheory.Bicategory.fromBizero`, `PaperLib.CategoryTheory.Bicategory.nullHom`,
  `PaperLib.CategoryTheory.Bicategory.IsEssNull`,
  `PaperLib.CategoryTheory.Bicategory.IsTrivialObj`: chosen bizero object, null `1`-morphisms,
  essentially null `1`-morphisms, and trivial objects.
* `PaperLib.CategoryTheory.Bicategory.ReflectsNull`,
  `PaperLib.CategoryTheory.Bicategory.CoreflectsNull`,
  `PaperLib.CategoryTheory.Bicategory.IsFaithful1Cell`,
  `PaperLib.CategoryTheory.Bicategory.IsCofaithful1Cell`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoMono`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoEpi`: faithful/cofaithful `1`-cells,
  `2`-monomorphisms, `2`-epimorphisms, and reflection/coreflection of null morphisms.
* `PaperLib.CategoryTheory.Bicategory.IsTwoKernel`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoCokernel`: `2`-kernels and `2`-cokernels in a
  bicategory admitting a strong bizero object.

## Main results

* `PaperLib.CategoryTheory.Bicategory.isEquivalence_op_iff`,
  `PaperLib.CategoryTheory.Bicategory.isEquivalence_unop_iff`,
  `PaperLib.CategoryTheory.Bicategory.isEquivalence_tfae_rep`: `1`-cell opposite duality and
  representable characterization of internal equivalences.
* `PaperLib.CategoryTheory.Bicategory.isBizero_iff_unique`,
  `PaperLib.CategoryTheory.Bicategory.IsBizero.isEquivalence_of_isBizero`,
  `PaperLib.CategoryTheory.Bicategory.IsStrongBizero.of_isBizero`,
  `PaperLib.CategoryTheory.Bicategory.unique_hom_of_isEssNull`,
  `PaperLib.CategoryTheory.Bicategory.isTrivialObj_iff_isBizero`: uniqueness of bizero objects,
  transfer of strongness, contractibility of `2`-cells between essentially null morphisms, and
  equivalence of triviality with being bizero.
* `PaperLib.CategoryTheory.Bicategory.isTwoMono_iff_forall_full_faithful`,
  `PaperLib.CategoryTheory.Bicategory.isTwoEpi_iff_forall_full_faithful`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoMono.reflectsNull`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoEpi.coreflectsNull`: representable characterizations,
  closure properties, and null-reflection for `2`-monomorphisms and `2`-epimorphisms.
* `PaperLib.CategoryTheory.Bicategory.IsTwoKernel.exists_equivalence`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoCokernel.exists_equivalence`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoMono.isTrivialObj_of_isTwoKernel`,
  `PaperLib.CategoryTheory.Bicategory.IsTwoEpi.isTrivialObj_of_isTwoCokernel`: uniqueness,
  invariance, `Bᵒᵖ` duality, and triviality of `2`-kernels and `2`-cokernels.
* `PaperLib.CategoryTheory.Bicategory.isZero_iff_isBizero_locallyDiscrete`,
  `PaperLib.CategoryTheory.Bicategory.hasZeroObject_iff_hasStrongBizero_locallyDiscrete`,
  `PaperLib.CategoryTheory.Bicategory.isTwoMono_toLoc_iff_mono`,
  `PaperLib.CategoryTheory.Bicategory.isTwoEpi_toLoc_iff_epi`,
  `PaperLib.CategoryTheory.Bicategory.isTwoKernel_toLoc_iff_nonempty_isLimit`,
  `PaperLib.CategoryTheory.Bicategory.isTwoCokernel_toLoc_iff_nonempty_isColimit`,
  `PaperLib.CategoryTheory.Bicategory.exists_nontrivial_hasStrongBizero`: locally discrete
  discretisation bridges and nontrivial existence witness.

## References

* J. Bénabou, *Introduction to bicategories*, Reports of the Midwest Category Seminar,
  Lecture Notes in Mathematics **47**, Springer-Verlag, Berlin, 1967, 1–77,
  doi:10.1007/bfb0074299.
* G. M. Kelly and R. Street, *Review of the elements of 2-categories*, Category Seminar,
  Lecture Notes in Mathematics **420**, Springer-Verlag, Berlin, 1974, 75–103,
  doi:10.1007/bfb0063101.
* F. Borceux, *Handbook of Categorical Algebra: Volume 1, Basic Category Theory*,
  Encyclopedia of Mathematics and its Applications **50**, Cambridge University Press, 1994,
  doi:10.1017/cbo9780511525858, ISBN 0-521-44178-1.
* M. Dupont and E. M. Vitale, *Proper factorization systems in 2-categories*,
  Journal of Pure and Applied Algebra **179** (2003), no. 1–2, 65–86,
  doi:10.1016/S0022-4049(02)00297-9.
* S. Lack, *A 2-categories companion*, in *Towards Higher Categories*,
  The IMA Volumes in Mathematics and its Applications **152**, Springer, New York, 2010, 105–191,
  doi:10.1007/978-1-4419-1524-5_4.
* M. Grandis, *Homological Algebra in Strongly Non-Abelian Settings*,
  World Scientific, Singapore, 2013, doi:10.1142/8691.
* N. Johnson and D. Yau, *2-Dimensional Categories*,
  Oxford University Press, 2021, doi:10.1093/oso/9780198871378.001.0001,
  ISBN 978-0-19-887137-8.

## Tags

bicategory, bizero object, strong bizero object, essentially null morphism, 2-monomorphism,
2-epimorphism, 2-kernel, 2-cokernel, opposite bicategory, locally discrete
-/

public section

namespace PaperLib.CategoryTheory.Bicategory

open _root_.CategoryTheory _root_.CategoryTheory.Bicategory _root_.CategoryTheory.Category
  _root_.CategoryTheory.Limits Opposite

universe w v u

/-! ### 1. Internal Equivalences in the 1-Cell Opposite `Bᵒᵖ` -/

section OppositeEquivalence

variable {B : Type u} [Bicategory.{w, v} B]

private lemma op2_eq_iff {a b : Bᵒᵖ} {f g : a ⟶ b} {η θ : f ⟶ g} :
    η = θ ↔ η.unop2 = θ.unop2 :=
  ⟨congrArg _root_.Bicategory.Opposite.Hom2.unop2,
   fun h ↦ congrArg _root_.Bicategory.Opposite.op2 h⟩

private lemma nonempty_unique_op2_iff {a b : B} {f g : a ⟶ b} :
    Nonempty (Unique (f.op ⟶ g.op)) ↔ Nonempty (Unique (f ⟶ g)) :=
  ⟨fun ⟨u⟩ ↦ ⟨⟨⟨u.default.unop2⟩, fun η ↦
      op2_eq_iff.1 (u.uniq (_root_.Bicategory.Opposite.op2 η))⟩⟩,
   fun ⟨u⟩ ↦ ⟨⟨⟨_root_.Bicategory.Opposite.op2 u.default⟩, fun η ↦
      op2_eq_iff.2 (u.uniq η.unop2)⟩⟩⟩

/-- A 1-morphism `f.op` in `Bᵒᵖ` is an internal equivalence iff `f` is in `B`. -/
@[scoped simp, scoped grind =]
theorem isEquivalence_op_iff {A C : B} (f : A ⟶ C) : IsEquivalence f.op ↔ IsEquivalence f := by
  rw [isEquivalence_iff_isBiInvertible, isEquivalence_iff_isBiInvertible,
    isBiInvertible_iff, isBiInvertible_iff, hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff,
    hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  exact ⟨fun ⟨⟨g, ⟨σ⟩⟩, ⟨h, ⟨τ⟩⟩⟩ ↦ ⟨⟨h.unop, ⟨τ.unop2⟩⟩, ⟨g.unop, ⟨σ.unop2⟩⟩⟩,
    fun ⟨⟨g, ⟨σ⟩⟩, ⟨h, ⟨τ⟩⟩⟩ ↦ ⟨⟨h.op, ⟨τ.op2⟩⟩, ⟨g.op, ⟨σ.op2⟩⟩⟩⟩

/-- A 1-morphism `f` in `Bᵒᵖ` is an internal equivalence iff `f.unop` is in `B`. -/
@[scoped simp, scoped grind =]
theorem isEquivalence_unop_iff {A C : Bᵒᵖ} (f : A ⟶ C) : IsEquivalence f.unop ↔ IsEquivalence f :=
  (isEquivalence_op_iff f.unop).symm

end OppositeEquivalence

/-! ### 2. Bizero Objects, Null Morphisms, and Strong Bizero Objects -/

section Bizero

variable {B : Type u} [Bicategory.{w, v} B]

/-- An object `Z` in `B` is a bizero object if for every `A : B`, both hom-categories `A ⟶ Z`
and `Z ⟶ A` are equivalent to the terminal category `Discrete PUnit`. -/
def IsBizero (Z : B) : Prop :=
  ∀ A : B, Nonempty ((A ⟶ Z) ≌ Discrete PUnit.{1}) ∧ Nonempty ((Z ⟶ A) ≌ Discrete PUnit.{1})

/-- Definitional unfolding of `IsBizero Z`. -/
theorem isBizero_def (Z : B) :
    IsBizero Z ↔
      ∀ A : B, Nonempty ((A ⟶ Z) ≌ Discrete PUnit.{1}) ∧
        Nonempty ((Z ⟶ A) ≌ Discrete PUnit.{1}) := Iff.rfl

/-- Characterization of bizero objects via existence of 1-morphisms and uniqueness of 2-morphisms
in all hom-categories to and from `Z`. -/
theorem isBizero_iff_unique (Z : B) :
    IsBizero Z ↔
      ∀ A : B, (Nonempty (A ⟶ Z) ∧ ∀ f g : A ⟶ Z, Nonempty (Unique (f ⟶ g))) ∧
        (Nonempty (Z ⟶ A) ∧ ∀ f g : Z ⟶ A, Nonempty (Unique (f ⟶ g))) := by
  simp only [IsBizero, equiv_punit_iff_unique]

namespace IsBizero

/-- A bizero object `Z` admits a 1-morphism from any object `A`. -/
theorem nonempty_to {Z : B} (hZ : IsBizero Z) (A : B) : Nonempty (A ⟶ Z) :=
  ((isBizero_iff_unique Z).1 hZ A).1.1

/-- A bizero object `Z` admits a 1-morphism to any object `A`. -/
theorem nonempty_from {Z : B} (hZ : IsBizero Z) (A : B) : Nonempty (Z ⟶ A) :=
  ((isBizero_iff_unique Z).1 hZ A).2.1

/-- Parallel 1-morphisms into a bizero object admit a unique 2-morphism between them. -/
theorem unique_hom_to {Z : B} (hZ : IsBizero Z) {A : B} (f g : A ⟶ Z) :
    Nonempty (Unique (f ⟶ g)) := ((isBizero_iff_unique Z).1 hZ A).1.2 f g

/-- Parallel 1-morphisms out of a bizero object admit a unique 2-morphism between them. -/
theorem unique_hom_from {Z : B} (hZ : IsBizero Z) {A : B} (f g : Z ⟶ A) :
    Nonempty (Unique (f ⟶ g)) := ((isBizero_iff_unique Z).1 hZ A).2.2 f g

private noncomputable def isoOfUniqueHom {C : Type*} [Category C] {x y : C}
    (hxy : Nonempty (Unique (x ⟶ y))) (hyx : Nonempty (Unique (y ⟶ x)))
    (hxx : Nonempty (Unique (x ⟶ x))) (hyy : Nonempty (Unique (y ⟶ y))) : x ≅ y where
  hom := hxy.some.default
  inv := hyx.some.default
  hom_inv_id := (hxx.some.uniq _).trans (hxx.some.uniq _).symm
  inv_hom_id := (hyy.some.uniq _).trans (hyy.some.uniq _).symm

/-- Any two parallel 1-morphisms into a bizero object are canonically 2-isomorphic. -/
noncomputable def isoTo {Z : B} (hZ : IsBizero Z) {A : B} (f g : A ⟶ Z) : f ≅ g :=
  isoOfUniqueHom (hZ.unique_hom_to f g) (hZ.unique_hom_to g f)
    (hZ.unique_hom_to f f) (hZ.unique_hom_to g g)

/-- Any two parallel 1-morphisms out of a bizero object are canonically 2-isomorphic. -/
noncomputable def isoFrom {Z : B} (hZ : IsBizero Z) {A : B} (f g : Z ⟶ A) : f ≅ g :=
  isoOfUniqueHom (hZ.unique_hom_from f g) (hZ.unique_hom_from g f)
    (hZ.unique_hom_from f f) (hZ.unique_hom_from g g)

/-- Any 1-morphism between two bizero objects is an internal equivalence. -/
theorem isEquivalence_of_isBizero {Z Z' : B} (hZ : IsBizero Z) (hZ' : IsBizero Z')
    (f : Z ⟶ Z') : IsEquivalence f := by
  rw [isEquivalence_iff_isBiInvertible, isBiInvertible_iff,
    hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  obtain ⟨g⟩ := hZ'.nonempty_from Z
  exact ⟨⟨g, ⟨hZ'.isoTo (g ≫ f) (𝟙 Z')⟩⟩, ⟨g, ⟨hZ.isoTo (f ≫ g) (𝟙 Z)⟩⟩⟩

/-- Any two bizero objects are internally equivalent. -/
theorem nonempty_equivalence {Z Z' : B} (hZ : IsBizero Z) (hZ' : IsBizero Z') :
    Nonempty (Z ≌ Z') := by
  obtain ⟨f⟩ := hZ.nonempty_from Z'
  have : IsEquivalence f := hZ.isEquivalence_of_isBizero hZ' f
  exact ⟨IsEquivalence.asEquivalence f⟩

end IsBizero

/-- An object `op Z` in `Bᵒᵖ` is bizero iff `Z` is bizero in `B`. -/
@[simp, grind =]
theorem isBizero_op_iff (Z : B) : IsBizero (op Z) ↔ IsBizero Z := by
  rw [isBizero_iff_unique, isBizero_iff_unique]
  exact ⟨fun h A ↦ let ⟨⟨⟨f⟩, hf⟩, ⟨⟨g⟩, hg⟩⟩ := h (op A)
      ⟨⟨⟨g.unop⟩, fun u v ↦ nonempty_unique_op2_iff.1 (hg u.op v.op)⟩,
       ⟨⟨f.unop⟩, fun u v ↦ nonempty_unique_op2_iff.1 (hf u.op v.op)⟩⟩,
    fun h A ↦ let ⟨⟨⟨f⟩, hf⟩, ⟨⟨g⟩, hg⟩⟩ := h A.unop
      ⟨⟨⟨g.op⟩, fun u v ↦ nonempty_unique_op2_iff.2 (hg u.unop v.unop)⟩,
       ⟨⟨f.op⟩, fun u v ↦ nonempty_unique_op2_iff.2 (hf u.unop v.unop)⟩⟩⟩

/-- A bicategory is bipointed (`HasBizero`) if it admits a bizero object. -/
class HasBizero (B : Type u) [Bicategory.{w, v} B] : Prop where
  /-- Existence of a bizero object in `B`. -/
  exists_bizero : ∃ Z : B, IsBizero Z

/-- `HasBizero B` is equivalent to the existence of an object `Z : B` with `IsBizero Z`. -/
theorem hasBizero_iff (B : Type u) [Bicategory.{w, v} B] : HasBizero B ↔ ∃ Z : B, IsBizero Z :=
  ⟨fun h ↦ h.exists_bizero, fun h ↦ ⟨h⟩⟩

/-- A 1-morphism `f : A ⟶ C` factors through `Z` if `f = t ≫ i` for some `t, i`. -/
def FactorsThrough (Z : B) {A C : B} (f : A ⟶ C) : Prop := ∃ (t : A ⟶ Z) (i : Z ⟶ C), f = t ≫ i

/-- Definitional characterization of `FactorsThrough Z f`. -/
@[grind =]
theorem factorsThrough_iff (Z : B) {A C : B} (f : A ⟶ C) :
    FactorsThrough Z f ↔ ∃ (t : A ⟶ Z) (i : Z ⟶ C), f = t ≫ i := Iff.rfl

/-- `f.op` factors through `op Z` in `Bᵒᵖ` iff `f` factors through `Z` in `B`. -/
@[simp, grind =]
theorem factorsThrough_op_iff (Z : B) {A C : B} (f : A ⟶ C) :
    FactorsThrough (op Z) f.op ↔ FactorsThrough Z f :=
  ⟨fun ⟨t, i, h⟩ ↦ ⟨i.unop, t.unop, congrArg Quiver.Hom.unop h⟩,
   fun ⟨t, i, h⟩ ↦ ⟨i.op, t.op, congrArg Quiver.Hom.op h⟩⟩

/-- In a strict bicategory, factoring through `Z` is closed under postcomposition. -/
theorem FactorsThrough.comp_right [Bicategory.Strict B] {Z A C D : B} {f : A ⟶ C}
    (hf : FactorsThrough Z f) (g : C ⟶ D) : FactorsThrough Z (f ≫ g) :=
  let ⟨t, i, h⟩ := hf; ⟨t, i ≫ g, h ▸ Bicategory.Strict.assoc t i g⟩

/-- In a strict bicategory, factoring through `Z` is closed under precomposition. -/
theorem FactorsThrough.comp_left [Bicategory.Strict B] {Z A C D : B} (h : D ⟶ A) {f : A ⟶ C}
    (hf : FactorsThrough Z f) : FactorsThrough Z (h ≫ f) :=
  let ⟨t, i, heq⟩ := hf; ⟨h ≫ t, i, heq ▸ (Bicategory.Strict.assoc h t i).symm⟩

/-- A bizero object `Z` is strong if parallel 1-morphisms factoring through `Z` have a unique
2-morphism between them. -/
def IsStrongBizero (Z : B) : Prop :=
  IsBizero Z ∧ ∀ ⦃A C : B⦄ {f g : A ⟶ C},
    FactorsThrough Z f → FactorsThrough Z g → Nonempty (Unique (f ⟶ g))

/-- Definitional characterization of `IsStrongBizero Z`. -/
theorem isStrongBizero_iff (Z : B) :
    IsStrongBizero Z ↔
      IsBizero Z ∧ ∀ ⦃A C : B⦄ {f g : A ⟶ C},
        FactorsThrough Z f → FactorsThrough Z g → Nonempty (Unique (f ⟶ g)) := Iff.rfl

/-- An object `op Z` in `Bᵒᵖ` is strong bizero iff `Z` is strong bizero in `B`. -/
@[simp, grind =]
theorem isStrongBizero_op_iff (Z : B) : IsStrongBizero (op Z) ↔ IsStrongBizero Z := by
  rw [isStrongBizero_iff, isStrongBizero_iff, isBizero_op_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h _ _ f g hf hg ↦ nonempty_unique_op2_iff.1
        (h ((factorsThrough_op_iff Z f).2 hf) ((factorsThrough_op_iff Z g).2 hg)),
     fun h _ _ f g hf hg ↦ nonempty_unique_op2_iff.2
        (h ((factorsThrough_op_iff Z f.unop).1 hf) ((factorsThrough_op_iff Z g.unop).1 hg))⟩

/-- If `Z` is a strong bizero object, `n` factors through `Z`, and `β : x ≅ n` is an invertible
2-cell from an arbitrary 1-morphism `x`, then `β.hom` is the unique 2-cell `x ⟶ n`. -/
theorem hom_to_null_eq_of_iso {Z A C : B} (hZ : IsStrongBizero Z) {x n : A ⟶ C}
    (hn : FactorsThrough Z n) (β : x ≅ n) (γ : x ⟶ n) : γ = β.hom := by
  have huniq := (hZ.2 hn hn).some
  have hcomp : β.inv ≫ γ = 𝟙 n := (huniq.uniq (β.inv ≫ γ)).trans (huniq.uniq (𝟙 n)).symm
  rw [← Category.id_comp γ, ← β.hom_inv_id, Category.assoc, hcomp, Category.comp_id]

/-- Existence of `Unique (x ⟶ n)` whenever `x ≅ n` and `n` factors through a strong bizero `Z`. -/
theorem unique_hom_to_null_of_iso {Z A C : B} (hZ : IsStrongBizero Z) {x n : A ⟶ C}
    (hn : FactorsThrough Z n) (β : x ≅ n) : Nonempty (Unique (x ⟶ n)) :=
  ⟨{ default := β.hom, uniq := hom_to_null_eq_of_iso hZ hn β }⟩

/-- Any two invertible 2-cells `x ≅ n` into a morphism factoring through a strong bizero object
coincide. -/
theorem iso_to_null_eq {Z A C : B} (hZ : IsStrongBizero Z) {x n : A ⟶ C}
    (hn : FactorsThrough Z n) (β₁ β₂ : x ≅ n) : β₁ = β₂ :=
  Iso.ext (hom_to_null_eq_of_iso hZ hn β₂ β₁.hom)

/-- Any morphism factoring through a bizero object `Z'` is 2-isomorphic to a morphism factoring
through any other bizero object `Z`. -/
theorem exists_iso_factorsThrough_of_isBizero {Z Z' A C : B} (hZ : IsBizero Z) (hZ' : IsBizero Z')
    {f : A ⟶ C} (hf : FactorsThrough Z' f) :
    ∃ n : A ⟶ C, FactorsThrough Z n ∧ Nonempty (f ≅ n) := by
  obtain ⟨t', i', rfl⟩ := hf
  obtain ⟨e⟩ := hZ'.nonempty_from Z
  obtain ⟨e'⟩ := hZ.nonempty_from Z'
  have he : 𝟙 Z' ≅ e ≫ e' := hZ'.isoTo (𝟙 Z') (e ≫ e')
  exact ⟨(t' ≫ e) ≫ (e' ≫ i'), ⟨t' ≫ e, e' ≫ i', rfl⟩,
    ⟨(ρ_ t').symm ▷ᵢ i' ≪≫ whiskerRightIso (whiskerLeftIso t' he) i' ≪≫
      whiskerRightIso (α_ t' e e').symm i' ≪≫ α_ (t' ≫ e) e' i'⟩⟩

/-- If `Z` is a strong bizero object and `Z'` is any bizero object, then `Z'` is also strong. -/
theorem IsStrongBizero.of_isBizero {Z Z' : B} (hZ : IsStrongBizero Z) (hZ' : IsBizero Z') :
    IsStrongBizero Z' := by
  refine ⟨hZ', fun _ _ _ _ hf hg ↦ ?_⟩
  obtain ⟨_, hn₁, ⟨e₁⟩⟩ := exists_iso_factorsThrough_of_isBizero hZ.1 hZ' hf
  obtain ⟨_, hn₂, ⟨e₂⟩⟩ := exists_iso_factorsThrough_of_isBizero hZ.1 hZ' hg
  obtain ⟨hu⟩ := hZ.2 hn₁ hn₂
  refine ⟨{ default := e₁.hom ≫ hu.default ≫ e₂.inv, uniq := fun γ ↦ ?_ }⟩
  have hmid : e₁.inv ≫ γ ≫ e₂.hom = hu.default := hu.uniq _
  rw [← hmid]; simp [Category.assoc]

/-- A bicategory has a strong bizero object if there exists `Z : B` with `IsStrongBizero Z`. -/
class HasStrongBizero (B : Type u) [Bicategory.{w, v} B] : Prop where
  /-- Existence of a strong bizero object in `B`. -/
  exists_strongBizero : ∃ Z : B, IsStrongBizero Z

/-- Every bicategory with a strong bizero object is bipointed. -/
instance (priority := 100) HasStrongBizero.toHasBizero [h : HasStrongBizero B] : HasBizero B :=
  let ⟨Z, hZ⟩ := h.exists_strongBizero; ⟨⟨Z, hZ.1⟩⟩

/-- The 1-cell opposite of a bicategory with a strong bizero object has a strong bizero object. -/
instance instHasStrongBizeroOpposite [h : HasStrongBizero B] : HasStrongBizero Bᵒᵖ :=
  let ⟨Z, hZ⟩ := h.exists_strongBizero; ⟨⟨op Z, (isStrongBizero_op_iff Z).2 hZ⟩⟩

end Bizero

/-! ### 3. Chosen Bizero Object, Essentially Null Morphisms, and Trivial Objects -/

section BizeroChoice

variable (B : Type u) [Bicategory.{w, v} B] [HasStrongBizero B]

/-- A chosen strong bizero object in `B`. -/
noncomputable def bizeroObj : B :=
  Classical.choose (HasStrongBizero.exists_strongBizero (B := B))

/-- The chosen object `bizeroObj B` is a strong bizero object. -/
theorem isStrongBizero_bizeroObj : IsStrongBizero (bizeroObj B) :=
  Classical.choose_spec (HasStrongBizero.exists_strongBizero (B := B))

/-- The chosen object `bizeroObj B` is a bizero object. -/
theorem isBizero_bizeroObj : IsBizero (bizeroObj B) := (isStrongBizero_bizeroObj B).1

end BizeroChoice

section EssNull

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

/-- A chosen 1-morphism from `A` to `bizeroObj B`. -/
noncomputable def toBizero (A : B) : A ⟶ bizeroObj B := ((isBizero_bizeroObj B).nonempty_to A).some

/-- A chosen 1-morphism from `bizeroObj B` to `C`. -/
noncomputable def fromBizero (C : B) : bizeroObj B ⟶ C :=
  ((isBizero_bizeroObj B).nonempty_from C).some

/-- The chosen null 1-morphism `A ⟶ C` factoring through `bizeroObj B`. -/
noncomputable def nullHom (A C : B) : A ⟶ C := toBizero A ≫ fromBizero C

/-- Definitional unfolding of `nullHom A C`. -/
theorem nullHom_def (A C : B) : nullHom A C = toBizero A ≫ fromBizero C := by
  unfold nullHom; rfl

/-- The chosen null 1-morphism `nullHom A C` factors through `bizeroObj B`. -/
theorem factorsThrough_nullHom (A C : B) : FactorsThrough (bizeroObj B) (nullHom A C) :=
  ⟨toBizero A, fromBizero C, rfl⟩

/-- A 1-morphism `f : A ⟶ C` is essentially null if it is 2-isomorphic to a morphism factoring
through `bizeroObj B`. -/
def IsEssNull {A C : B} (f : A ⟶ C) : Prop :=
  ∃ n : A ⟶ C, FactorsThrough (bizeroObj B) n ∧ Nonempty (f ≅ n)

/-- Definitional unfolding of `IsEssNull f`. -/
theorem isEssNull_def {A C : B} (f : A ⟶ C) :
    IsEssNull f ↔ ∃ n : A ⟶ C, FactorsThrough (bizeroObj B) n ∧ Nonempty (f ≅ n) := Iff.rfl

/-- Any two morphisms factoring through `bizeroObj B` are canonically 2-isomorphic. -/
noncomputable def isoOfFactorsThrough {A C : B} {n₁ n₂ : A ⟶ C}
    (h₁ : FactorsThrough (bizeroObj B) n₁) (h₂ : FactorsThrough (bizeroObj B) n₂) : n₁ ≅ n₂ :=
  let h := (isStrongBizero_bizeroObj B).2
  IsBizero.isoOfUniqueHom (h h₁ h₂) (h h₂ h₁) (h h₁ h₁) (h h₂ h₂)

/-- A 1-morphism `f : A ⟶ C` is essentially null iff it is 2-isomorphic to `nullHom A C`. -/
@[grind =]
theorem isEssNull_iff_iso_nullHom {A C : B} (f : A ⟶ C) :
    IsEssNull f ↔ Nonempty (f ≅ nullHom A C) :=
  ⟨fun ⟨_, hn, ⟨e⟩⟩ ↦ ⟨e ≪≫ isoOfFactorsThrough hn (factorsThrough_nullHom A C)⟩,
   fun ⟨e⟩ ↦ ⟨nullHom A C, factorsThrough_nullHom A C, ⟨e⟩⟩⟩

/-- Canonical 2-isomorphism `f ≅ nullHom A C` for an essentially null morphism `f`. -/
noncomputable def IsEssNull.isoNull {A C : B} {f : A ⟶ C} (hf : IsEssNull f) :
    f ≅ nullHom A C := ((isEssNull_iff_iso_nullHom f).1 hf).some

/-- `IsEssNull` is independent of the choice of bizero object `Z`. -/
theorem isEssNull_iff_exists_iso_factorsThrough {Z A C : B} (hZ : IsBizero Z) (f : A ⟶ C) :
    IsEssNull f ↔ ∃ n : A ⟶ C, FactorsThrough Z n ∧ Nonempty (f ≅ n) :=
  ⟨fun ⟨_, hn, ⟨e⟩⟩ ↦ let ⟨m, hm, ⟨e'⟩⟩ :=
      exists_iso_factorsThrough_of_isBizero hZ (isBizero_bizeroObj B) hn; ⟨m, hm, ⟨e ≪≫ e'⟩⟩,
   fun ⟨_, hn, ⟨e⟩⟩ ↦ let ⟨m, hm, ⟨e'⟩⟩ :=
      exists_iso_factorsThrough_of_isBizero (isBizero_bizeroObj B) hZ hn; ⟨m, hm, ⟨e ≪≫ e'⟩⟩⟩

/-- The chosen null 1-morphism `nullHom A C` is essentially null. -/
@[simp]
theorem isEssNull_nullHom (A C : B) : IsEssNull (nullHom A C) :=
  (isEssNull_iff_iso_nullHom _).2 ⟨Iso.refl _⟩

/-- Any morphism factoring through any bizero object is essentially null. -/
theorem IsEssNull.of_factorsThrough {Z A C : B} (hZ : IsBizero Z) {f : A ⟶ C}
    (hf : FactorsThrough Z f) : IsEssNull f :=
  (isEssNull_iff_exists_iso_factorsThrough hZ f).2 ⟨f, hf, ⟨Iso.refl f⟩⟩

/-- Essential nullity is invariant under 2-isomorphism. -/
theorem IsEssNull.of_iso {A C : B} {f g : A ⟶ C} (hf : IsEssNull f) (e : f ≅ g) :
    IsEssNull g := (isEssNull_iff_iso_nullHom g).2 ⟨e.symm ≪≫ hf.isoNull⟩

/-- Essential nullity is invariant under 2-isomorphism (`Iff` form). -/
theorem isEssNull_congr {A C : B} {f g : A ⟶ C} (e : f ≅ g) : IsEssNull f ↔ IsEssNull g :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Between any two parallel essentially null morphisms there is a unique 2-cell. -/
theorem unique_hom_of_isEssNull {A C : B} {x y : A ⟶ C}
    (hx : IsEssNull x) (hy : IsEssNull y) : Nonempty (Unique (x ⟶ y)) := by
  obtain ⟨hu⟩ := unique_hom_to_null_of_iso (isStrongBizero_bizeroObj B)
    (factorsThrough_nullHom A C) hx.isoNull
  refine ⟨{ default := hu.default ≫ hy.isoNull.inv, uniq := fun γ ↦ ?_ }⟩
  have h1 : γ ≫ hy.isoNull.hom = hu.default := hu.uniq _
  rw [← h1]; simp [Category.assoc]

/-- Any two 2-cells between parallel essentially null morphisms coincide. -/
theorem hom_eq_of_isEssNull {A C : B} {x y : A ⟶ C}
    (hx : IsEssNull x) (hy : IsEssNull y) (γ₁ γ₂ : x ⟶ y) : γ₁ = γ₂ :=
  ((unique_hom_of_isEssNull hx hy).some.uniq γ₁).trans
    ((unique_hom_of_isEssNull hx hy).some.uniq γ₂).symm

/-- Between any two parallel essentially null morphisms there is a unique 2-isomorphism. -/
theorem unique_iso_of_isEssNull {A C : B} {x y : A ⟶ C}
    (hx : IsEssNull x) (hy : IsEssNull y) : Nonempty (Unique (x ≅ y)) :=
  ⟨{ default := hx.isoNull ≪≫ hy.isoNull.symm
     uniq := fun _ ↦ Iso.ext (hom_eq_of_isEssNull hx hy _ _) }⟩

/-- Postcomposing an essentially null morphism yields an essentially null morphism. -/
theorem IsEssNull.comp_right {A C D : B} {f : A ⟶ C} (hf : IsEssNull f) (g : C ⟶ D) :
    IsEssNull (f ≫ g) := by
  obtain ⟨_, ⟨t, i, rfl⟩, ⟨e⟩⟩ := hf
  exact ⟨t ≫ (i ≫ g), ⟨t, i ≫ g, rfl⟩, ⟨whiskerRightIso e g ≪≫ α_ t i g⟩⟩

/-- Precomposing an essentially null morphism yields an essentially null morphism. -/
theorem IsEssNull.comp_left {A C D : B} (h : D ⟶ A) {f : A ⟶ C} (hf : IsEssNull f) :
    IsEssNull (h ≫ f) := by
  obtain ⟨_, ⟨t, i, rfl⟩, ⟨e⟩⟩ := hf
  exact ⟨(h ≫ t) ≫ i, ⟨h ≫ t, i, rfl⟩, ⟨whiskerLeftIso h e ≪≫ (α_ h t i).symm⟩⟩

/-- A 1-morphism `f.op` in `Bᵒᵖ` is essentially null iff `f` is essentially null in `B`. -/
@[simp, grind =]
theorem isEssNull_op_iff {A C : B} (f : A ⟶ C) : IsEssNull f.op ↔ IsEssNull f := by
  have hop : IsBizero (op (bizeroObj B)) := (isBizero_op_iff _).2 (isBizero_bizeroObj B)
  rw [isEssNull_iff_exists_iso_factorsThrough hop f.op, isEssNull_def]
  exact ⟨fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n.unop, (factorsThrough_op_iff _ n.unop).1 hn, ⟨e.unop2⟩⟩,
    fun ⟨n, hn, ⟨e⟩⟩ ↦ ⟨n.op, (factorsThrough_op_iff _ n).2 hn, ⟨e.op2⟩⟩⟩

/-- An object `N` is trivial if its identity 1-morphism `𝟙 N` is essentially null. -/
def IsTrivialObj (N : B) : Prop := IsEssNull (𝟙 N)

/-- Definitional characterization of `IsTrivialObj N`. -/
@[grind =]
theorem isTrivialObj_iff (N : B) : IsTrivialObj N ↔ IsEssNull (𝟙 N) := Iff.rfl

/-- Every morphism out of a trivial object is essentially null. -/
theorem IsTrivialObj.isEssNull_from {N C : B} (hN : IsTrivialObj N) (f : N ⟶ C) : IsEssNull f :=
  (hN.comp_right f).of_iso (λ_ f)

/-- Every morphism into a trivial object is essentially null. -/
theorem IsTrivialObj.isEssNull_to {A N : B} (hN : IsTrivialObj N) (f : A ⟶ N) : IsEssNull f :=
  (hN.comp_left f).of_iso (ρ_ f)

/-- Every bizero object is trivial. -/
theorem IsBizero.isTrivialObj {N : B} (hN : IsBizero N) : IsTrivialObj N := by
  rw [isTrivialObj_iff, isEssNull_iff_exists_iso_factorsThrough hN]
  exact ⟨𝟙 N ≫ 𝟙 N, ⟨𝟙 N, 𝟙 N, rfl⟩, ⟨(λ_ (𝟙 N)).symm⟩⟩

/-- An object `N` is trivial iff there exists an internal equivalence `N ⟶ bizeroObj B`. -/
theorem isTrivialObj_iff_exists_equivalence (N : B) :
    IsTrivialObj N ↔ ∃ e : N ⟶ bizeroObj B, IsEquivalence e := by
  refine ⟨fun ⟨_, ⟨t, i, h⟩, ⟨α⟩⟩ ↦ ?_, fun ⟨e, _⟩ ↦
    ⟨e ≫ IsEquivalence.inv e, ⟨e, IsEquivalence.inv e, rfl⟩,
      ⟨(IsEquivalence.asEquivalence e).unit⟩⟩⟩
  subst h
  refine ⟨t, (isEquivalence_iff_isBiInvertible t).2 ?_⟩
  rw [isBiInvertible_iff, hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  exact ⟨⟨i, ⟨(isBizero_bizeroObj B).isoTo (i ≫ t) (𝟙 (bizeroObj B))⟩⟩, ⟨i, ⟨α.symm⟩⟩⟩

/-- An object is trivial if and only if it is a bizero object. -/
theorem isTrivialObj_iff_isBizero (N : B) : IsTrivialObj N ↔ IsBizero N := by
  refine ⟨fun hN ↦ ?_, IsBizero.isTrivialObj⟩
  obtain ⟨e, _⟩ := (isTrivialObj_iff_exists_equivalence N).1 hN
  intro A
  have _ : (postcomp A e).IsEquivalence := postcomp_isEquivalence A e
  have _ : (precomp A e).IsEquivalence := precomp_isEquivalence A e
  obtain ⟨h1, h2⟩ := (isBizero_bizeroObj B) A
  exact ⟨⟨(postcomp A e).asEquivalence.trans h1.some⟩,
    ⟨(precomp A e).asEquivalence.symm.trans h2.some⟩⟩

/-- Any 1-morphism between trivial objects is an internal equivalence. -/
theorem IsTrivialObj.isEquivalence_of_isTrivialObj {N N' : B}
    (hN : IsTrivialObj N) (hN' : IsTrivialObj N') (f : N ⟶ N') : IsEquivalence f :=
  ((isTrivialObj_iff_isBizero N).1 hN).isEquivalence_of_isBizero
    ((isTrivialObj_iff_isBizero N').1 hN') f

/-- An object `op N` in `Bᵒᵖ` is trivial iff `N` is trivial in `B`. -/
@[simp, grind =]
theorem isTrivialObj_op_iff (N : B) : IsTrivialObj (op N) ↔ IsTrivialObj N := by
  rw [isTrivialObj_iff_isBizero, isTrivialObj_iff_isBizero, isBizero_op_iff]

/-- A 1-morphism `h : X ⟶ Y` reflects null morphisms if `IsEssNull (f ≫ h) → IsEssNull f`. -/
def ReflectsNull {X Y : B} (h : X ⟶ Y) : Prop :=
  ∀ ⦃A : B⦄ (f : A ⟶ X), IsEssNull (f ≫ h) → IsEssNull f

/-- Definitional characterization of `ReflectsNull h`. -/
theorem reflectsNull_iff {X Y : B} (h : X ⟶ Y) :
    ReflectsNull h ↔ ∀ ⦃A : B⦄ (f : A ⟶ X), IsEssNull (f ≫ h) → IsEssNull f := Iff.rfl

/-- A 1-morphism `h : X ⟶ Y` coreflects null morphisms if `IsEssNull (h ≫ g) → IsEssNull g`. -/
def CoreflectsNull {X Y : B} (h : X ⟶ Y) : Prop :=
  ∀ ⦃C : B⦄ (g : Y ⟶ C), IsEssNull (h ≫ g) → IsEssNull g

/-- Definitional characterization of `CoreflectsNull h`. -/
theorem coreflectsNull_iff {X Y : B} (h : X ⟶ Y) :
    CoreflectsNull h ↔ ∀ ⦃C : B⦄ (g : Y ⟶ C), IsEssNull (h ≫ g) → IsEssNull g := Iff.rfl

/-- `h.op` reflects null morphisms in `Bᵒᵖ` iff `h` coreflects null morphisms in `B`. -/
@[simp, grind =]
theorem reflectsNull_op_iff {X Y : B} (h : X ⟶ Y) : ReflectsNull h.op ↔ CoreflectsNull h :=
  ⟨fun hrop _ g hhg ↦ (isEssNull_op_iff g).1 (hrop g.op ((isEssNull_op_iff (h ≫ g)).2 hhg)),
   fun hc _ f hfh ↦ (isEssNull_op_iff f.unop).2 (hc f.unop ((isEssNull_op_iff (h ≫ f.unop)).1 hfh))⟩

/-- `h.op` coreflects null morphisms in `Bᵒᵖ` iff `h` reflects null morphisms in `B`. -/
@[simp, grind =]
theorem coreflectsNull_op_iff {X Y : B} (h : X ⟶ Y) : CoreflectsNull h.op ↔ ReflectsNull h :=
  ⟨fun hcop _ f hfh ↦ (isEssNull_op_iff f).1 (hcop f.op ((isEssNull_op_iff (f ≫ h)).2 hfh)),
   fun hr _ g hhg ↦ (isEssNull_op_iff g.unop).2 (hr g.unop ((isEssNull_op_iff (g.unop ≫ h)).1 hhg))⟩

end EssNull

/-! ### 4. Faithful 1-Cells, 2-Monomorphisms, 2-Epimorphisms, and Representable Equivalences -/

section MonosEpis

variable {B : Type u} [Bicategory.{w, v} B]

/-- A 1-morphism `f : A ⟶ C` is faithful if right whiskering `(- ▷ f)` is injective on 2-cells. -/
def IsFaithful1Cell {A C : B} (f : A ⟶ C) : Prop :=
  ∀ ⦃Z : B⦄ {u v : Z ⟶ A} {μ₁ μ₂ : u ⟶ v}, μ₁ ▷ f = μ₂ ▷ f → μ₁ = μ₂

/-- Definitional characterization of `IsFaithful1Cell f`. -/
theorem isFaithful1Cell_iff {A C : B} (f : A ⟶ C) :
    IsFaithful1Cell f ↔ ∀ ⦃Z : B⦄ {u v : Z ⟶ A} {μ₁ μ₂ : u ⟶ v}, μ₁ ▷ f = μ₂ ▷ f → μ₁ = μ₂ :=
  Iff.rfl

/-- A 1-morphism `f : A ⟶ C` is cofaithful if left whiskering `(f ◁ -)` is injective on 2-cells. -/
def IsCofaithful1Cell {A C : B} (f : A ⟶ C) : Prop :=
  ∀ ⦃Z : B⦄ {u v : C ⟶ Z} {μ₁ μ₂ : u ⟶ v}, f ◁ μ₁ = f ◁ μ₂ → μ₁ = μ₂

/-- Definitional characterization of `IsCofaithful1Cell f`. -/
theorem isCofaithful1Cell_iff {A C : B} (f : A ⟶ C) :
    IsCofaithful1Cell f ↔ ∀ ⦃Z : B⦄ {u v : C ⟶ Z} {μ₁ μ₂ : u ⟶ v}, f ◁ μ₁ = f ◁ μ₂ → μ₁ = μ₂ :=
  Iff.rfl

/-- A 1-morphism `f : A ⟶ C` is a 2-monomorphism (fully faithful arrow) if right whiskering
`(- ▷ f)` is bijective on 2-cells. -/
def IsTwoMono {A C : B} (f : A ⟶ C) : Prop :=
  ∀ ⦃Z : B⦄ {u v : Z ⟶ A} (lam : u ≫ f ⟶ v ≫ f), ∃! μ : u ⟶ v, μ ▷ f = lam

/-- Definitional characterization of `IsTwoMono f`. -/
theorem isTwoMono_iff {A C : B} (f : A ⟶ C) :
    IsTwoMono f ↔ ∀ ⦃Z : B⦄ {u v : Z ⟶ A} (lam : u ≫ f ⟶ v ≫ f), ∃! μ : u ⟶ v, μ ▷ f = lam :=
  Iff.rfl

/-- A 1-morphism `f : A ⟶ C` is a 2-epimorphism (cofully faithful arrow) if left whiskering
`(f ◁ -)` is bijective on 2-cells. -/
def IsTwoEpi {A C : B} (f : A ⟶ C) : Prop :=
  ∀ ⦃Z : B⦄ {u v : C ⟶ Z} (lam : f ≫ u ⟶ f ≫ v), ∃! μ : u ⟶ v, f ◁ μ = lam

/-- Definitional characterization of `IsTwoEpi f`. -/
theorem isTwoEpi_iff {A C : B} (f : A ⟶ C) :
    IsTwoEpi f ↔ ∀ ⦃Z : B⦄ {u v : C ⟶ Z} (lam : f ≫ u ⟶ f ≫ v), ∃! μ : u ⟶ v, f ◁ μ = lam :=
  Iff.rfl

/-- `IsFaithful1Cell` corresponds to `Functor.Faithful (postcomp Z f)` for every `Z`. -/
theorem isFaithful1Cell_iff_forall_faithful {A C : B} (f : A ⟶ C) :
    IsFaithful1Cell f ↔ ∀ Z : B, (postcomp Z f).Faithful :=
  ⟨fun hf _ ↦ ⟨fun h ↦ hf h⟩, fun h Z _ _ _ _ hμ ↦ (h Z).map_injective hμ⟩

/-- `IsCofaithful1Cell` corresponds to `Functor.Faithful (precomp Z f)` for every `Z`. -/
theorem isCofaithful1Cell_iff_forall_faithful {A C : B} (f : A ⟶ C) :
    IsCofaithful1Cell f ↔ ∀ Z : B, (precomp Z f).Faithful :=
  ⟨fun hf _ ↦ ⟨fun h ↦ hf h⟩, fun h Z _ _ _ _ hμ ↦ (h Z).map_injective hμ⟩

/-- `IsTwoMono f` is equivalent to `postcomp Z f` being both full and faithful for every `Z`. -/
theorem isTwoMono_iff_forall_full_faithful {A C : B} (f : A ⟶ C) :
    IsTwoMono f ↔ ∀ Z : B, (postcomp Z f).Full ∧ (postcomp Z f).Faithful := by
  refine ⟨fun hf Z ↦ ⟨⟨fun lam ↦ (hf lam).exists⟩, ⟨fun h ↦ (hf _).unique h rfl⟩⟩,
    fun h Z _ _ lam ↦ ?_⟩
  have _ := (h Z).1; have hfaith := (h Z).2
  exact ⟨(postcomp Z f).preimage lam, (postcomp Z f).map_preimage lam,
    fun μ hμ ↦ hfaith.map_injective (hμ.trans ((postcomp Z f).map_preimage lam).symm)⟩

/-- `IsTwoEpi f` is equivalent to `precomp Z f` being both full and faithful for every `Z`. -/
theorem isTwoEpi_iff_forall_full_faithful {A C : B} (f : A ⟶ C) :
    IsTwoEpi f ↔ ∀ Z : B, (precomp Z f).Full ∧ (precomp Z f).Faithful := by
  refine ⟨fun hf Z ↦ ⟨⟨fun lam ↦ (hf lam).exists⟩, ⟨fun h ↦ (hf _).unique h rfl⟩⟩,
    fun h Z _ _ lam ↦ ?_⟩
  have _ := (h Z).1; have hfaith := (h Z).2
  exact ⟨(precomp Z f).preimage lam, (precomp Z f).map_preimage lam,
    fun μ hμ ↦ hfaith.map_injective (hμ.trans ((precomp Z f).map_preimage lam).symm)⟩

/-- Every 2-monomorphism is faithful. -/
theorem IsTwoMono.isFaithful1Cell {A C : B} {f : A ⟶ C} (hf : IsTwoMono f) : IsFaithful1Cell f :=
  fun _ _ _ _ _ h ↦ (hf _).unique h rfl

/-- Every 2-epimorphism is cofaithful. -/
theorem IsTwoEpi.isCofaithful1Cell {A C : B} {f : A ⟶ C} (hf : IsTwoEpi f) : IsCofaithful1Cell f :=
  fun _ _ _ _ _ h ↦ (hf _).unique h rfl

/-- `f.op` is faithful in `Bᵒᵖ` iff `f` is cofaithful in `B`. -/
@[simp, grind =]
theorem isFaithful1Cell_op_iff {A C : B} (f : A ⟶ C) :
    IsFaithful1Cell f.op ↔ IsCofaithful1Cell f :=
  ⟨fun h _ _ _ _ _ hμ ↦ op2_eq_iff.1 (h (op2_eq_iff.2 hμ)),
   fun h _ _ _ _ _ hμ ↦ op2_eq_iff.2 (h (op2_eq_iff.1 hμ))⟩

/-- `f.op` is cofaithful in `Bᵒᵖ` iff `f` is faithful in `B`. -/
@[simp, grind =]
theorem isCofaithful1Cell_op_iff {A C : B} (f : A ⟶ C) :
    IsCofaithful1Cell f.op ↔ IsFaithful1Cell f :=
  ⟨fun h _ _ _ _ _ hμ ↦ op2_eq_iff.1 (h (op2_eq_iff.2 hμ)),
   fun h _ _ _ _ _ hμ ↦ op2_eq_iff.2 (h (op2_eq_iff.1 hμ))⟩

/-- `f.op` is a 2-monomorphism in `Bᵒᵖ` iff `f` is a 2-epimorphism in `B`. -/
@[simp, grind =]
theorem isTwoMono_op_iff {A C : B} (f : A ⟶ C) : IsTwoMono f.op ↔ IsTwoEpi f :=
  ⟨fun h _ _ _ lam ↦ let ⟨μ, hμ, hu⟩ := h (_root_.Bicategory.Opposite.op2 lam)
      ⟨μ.unop2, op2_eq_iff.1 hμ,
        fun ν hν ↦ op2_eq_iff.1 (hu (_root_.Bicategory.Opposite.op2 ν) (op2_eq_iff.2 hν))⟩,
   fun h _ _ _ lam ↦ let ⟨μ, hμ, hu⟩ := h lam.unop2
      ⟨_root_.Bicategory.Opposite.op2 μ, op2_eq_iff.2 hμ,
        fun ν hν ↦ op2_eq_iff.2 (hu ν.unop2 (op2_eq_iff.1 hν))⟩⟩

/-- `f.op` is a 2-epimorphism in `Bᵒᵖ` iff `f` is a 2-monomorphism in `B`. -/
@[simp, grind =]
theorem isTwoEpi_op_iff {A C : B} (f : A ⟶ C) : IsTwoEpi f.op ↔ IsTwoMono f :=
  ⟨fun h _ _ _ lam ↦ let ⟨μ, hμ, hu⟩ := h (_root_.Bicategory.Opposite.op2 lam)
      ⟨μ.unop2, op2_eq_iff.1 hμ,
        fun ν hν ↦ op2_eq_iff.1 (hu (_root_.Bicategory.Opposite.op2 ν) (op2_eq_iff.2 hν))⟩,
   fun h _ _ _ lam ↦ let ⟨μ, hμ, hu⟩ := h lam.unop2
      ⟨_root_.Bicategory.Opposite.op2 μ, op2_eq_iff.2 hμ,
        fun ν hν ↦ op2_eq_iff.2 (hu ν.unop2 (op2_eq_iff.1 hν))⟩⟩

/-- A 2-monomorphism lifts any 2-isomorphism `u ≫ m ≅ v ≫ m` to a 2-isomorphism `u ≅ v`. -/
noncomputable def IsTwoMono.isoOfCompIso {A C Z : B} {m : A ⟶ C} (hm : IsTwoMono m)
    {u v : Z ⟶ A} (e : u ≫ m ≅ v ≫ m) : u ≅ v where
  hom := (hm e.hom).choose
  inv := (hm e.inv).choose
  hom_inv_id := hm.isFaithful1Cell (by
    rw [comp_whiskerRight, (hm e.hom).choose_spec.1, (hm e.inv).choose_spec.1,
      e.hom_inv_id, id_whiskerRight])
  inv_hom_id := hm.isFaithful1Cell (by
    rw [comp_whiskerRight, (hm e.inv).choose_spec.1, (hm e.hom).choose_spec.1,
      e.inv_hom_id, id_whiskerRight])

/-- Right whiskering the lifted 2-isomorphism `hm.isoOfCompIso e` with `m` recovers `e.hom`. -/
@[simp, grind =]
theorem IsTwoMono.isoOfCompIso_hom_whiskerRight {A C Z : B} {m : A ⟶ C} (hm : IsTwoMono m)
    {u v : Z ⟶ A} (e : u ≫ m ≅ v ≫ m) : (hm.isoOfCompIso e).hom ▷ m = e.hom :=
  (hm e.hom).choose_spec.1

/-- A 2-epimorphism lifts any 2-isomorphism `q ≫ u ≅ q ≫ v` to a 2-isomorphism `u ≅ v`. -/
noncomputable def IsTwoEpi.isoOfCompIso {A C Z : B} {q : A ⟶ C} (hq : IsTwoEpi q)
    {u v : C ⟶ Z} (e : q ≫ u ≅ q ≫ v) : u ≅ v :=
  (((isTwoMono_op_iff q).2 hq).isoOfCompIso e.op2).unop2

/-- Left whiskering the lifted 2-isomorphism `hq.isoOfCompIso e` with `q` recovers `e.hom`. -/
@[simp, grind =]
theorem IsTwoEpi.isoOfCompIso_hom_whiskerLeft {A C Z : B} {q : A ⟶ C} (hq : IsTwoEpi q)
    {u v : C ⟶ Z} (e : q ≫ u ≅ q ≫ v) : q ◁ (hq.isoOfCompIso e).hom = e.hom :=
  congrArg _root_.Bicategory.Opposite.Hom2.unop2
    (((isTwoMono_op_iff q).2 hq).isoOfCompIso_hom_whiskerRight e.op2)

/-- Every internal equivalence is a 2-monomorphism. -/
theorem IsEquivalence.isTwoMono {A C : B} (f : A ⟶ C) [IsEquivalence f] : IsTwoMono f :=
  (isTwoMono_iff_forall_full_faithful f).2 fun Z ↦
    let _ : (postcomp Z f).IsEquivalence := postcomp_isEquivalence Z f
    ⟨inferInstance, inferInstance⟩

/-- Every internal equivalence is a 2-epimorphism. -/
theorem IsEquivalence.isTwoEpi {A C : B} (f : A ⟶ C) [IsEquivalence f] : IsTwoEpi f :=
  (isTwoEpi_iff_forall_full_faithful f).2 fun Z ↦
    let _ : (precomp Z f).IsEquivalence := precomp_isEquivalence Z f
    ⟨inferInstance, inferInstance⟩

/-- Identity 1-morphisms are 2-monomorphisms. -/
theorem isTwoMono_id (A : B) : IsTwoMono (𝟙 A) := IsEquivalence.isTwoMono (𝟙 A)

/-- Identity 1-morphisms are 2-epimorphisms. -/
theorem isTwoEpi_id (A : B) : IsTwoEpi (𝟙 A) := IsEquivalence.isTwoEpi (𝟙 A)

/-- Composites of 2-monomorphisms are 2-monomorphisms. -/
theorem IsTwoMono.comp {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (hf : IsTwoMono f) (hg : IsTwoMono g) : IsTwoMono (f ≫ g) := by
  intro Z u v lam
  let lam' : (u ≫ f) ≫ g ⟶ (v ≫ f) ≫ g := (α_ u f g).hom ≫ lam ≫ (α_ v f g).inv
  obtain ⟨ν, hν, hνu⟩ := hg lam'; obtain ⟨μ, hμ, hμu⟩ := hf ν
  refine ⟨μ, ?_, fun μ' hμ' ↦ hμu μ' (hνu (μ' ▷ f) ?_)⟩
  · change μ ▷ (f ≫ g) = lam; rw [whiskerRight_comp, hμ, hν]; simp [lam']
  · change μ' ▷ (f ≫ g) = lam at hμ'; dsimp only [lam']; rw [← hμ', whiskerRight_comp]; simp

/-- Composites of 2-epimorphisms are 2-epimorphisms. -/
theorem IsTwoEpi.comp {A C D : B} {f : A ⟶ C} {g : C ⟶ D}
    (hf : IsTwoEpi f) (hg : IsTwoEpi g) : IsTwoEpi (f ≫ g) := by
  rw [← isTwoMono_op_iff] at hf hg ⊢; exact hg.comp hf

/-- `IsTwoMono` is invariant under 2-isomorphism. -/
theorem IsTwoMono.of_iso {A C : B} {f g : A ⟶ C} (hf : IsTwoMono f) (e : f ≅ g) :
    IsTwoMono g := by
  intro Z u v lam
  obtain ⟨μ, hμ, huniq⟩ := hf (u ◁ e.hom ≫ lam ≫ v ◁ e.inv)
  refine ⟨μ, ?_, fun μ' hμ' ↦ huniq μ' ?_⟩
  · exact (cancel_epi (u ◁ e.hom)).1 (by rw [whisker_exchange, hμ]; simp [Category.assoc])
  · change μ' ▷ g = lam at hμ'; rw [← hμ', whisker_exchange_assoc]; simp

/-- `IsTwoMono` is invariant under 2-isomorphism (`Iff` form). -/
theorem isTwoMono_congr {A C : B} {f g : A ⟶ C} (e : f ≅ g) : IsTwoMono f ↔ IsTwoMono g :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- `IsTwoEpi` is invariant under 2-isomorphism. -/
theorem IsTwoEpi.of_iso {A C : B} {f g : A ⟶ C} (hf : IsTwoEpi f) (e : f ≅ g) : IsTwoEpi g :=
  (isTwoMono_op_iff g).1 (((isTwoMono_op_iff f).2 hf).of_iso e.op2)

/-- `IsTwoEpi` is invariant under 2-isomorphism (`Iff` form). -/
theorem isTwoEpi_congr {A C : B} {f g : A ⟶ C} (e : f ≅ g) : IsTwoEpi f ↔ IsTwoEpi g :=
  ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Representable characterization of internal equivalences: `q : A ⟶ Q` is an internal
equivalence iff precomposition `precomp Z q` is an equivalence for every `Z`, iff postcomposition
`postcomp Z q` is an equivalence for every `Z`. -/
theorem isEquivalence_tfae_rep {A Q : B} (q : A ⟶ Q) :
    List.TFAE
      [ IsEquivalence q,
        ∀ Z : B, (precomp Z q).IsEquivalence,
        ∀ Z : B, (postcomp Z q).IsEquivalence ] := by
  tfae_have 1 ↔ 2 := isEquivalence_iff_forall_precomp q
  tfae_have 1 ↔ 3 := isEquivalence_iff_forall_postcomp q
  tfae_finish

/-- In a bicategory with a strong bizero object, every 2-monomorphism reflects null morphisms. -/
theorem IsTwoMono.reflectsNull [HasStrongBizero B] {X Y : B} {m : X ⟶ Y} (hm : IsTwoMono m) :
    ReflectsNull m := by
  intro A f hfm
  obtain ⟨_, ⟨a, c, rfl⟩, ⟨δ⟩⟩ := hfm
  let i : bizeroObj B ⟶ X := fromBizero X
  have hc : c ≅ i ≫ m := (isBizero_bizeroObj B).isoFrom c (i ≫ m)
  exact ⟨a ≫ i, ⟨a, i, rfl⟩,
    ⟨hm.isoOfCompIso (δ ≪≫ whiskerLeftIso a hc ≪≫ (α_ a i m).symm)⟩⟩

/-- In a bicategory with a strong bizero object, every 2-epimorphism coreflects null morphisms. -/
theorem IsTwoEpi.coreflectsNull [HasStrongBizero B] {X Y : B} {e : X ⟶ Y} (he : IsTwoEpi e) :
    CoreflectsNull e :=
  (reflectsNull_op_iff e).1 ((isTwoMono_op_iff e).2 he).reflectsNull

end MonosEpis

/-! ### 5. 2-Kernels and 2-Cokernels -/

section TwoKernels

variable {B : Type u} [Bicategory.{w, v} B] [HasStrongBizero B]

/-- `k : K ⟶ A` is a 2-kernel of `f : A ⟶ C` if `k ≫ f` is essentially null, every `z : Z ⟶ A`
with `z ≫ f` essentially null factors through `k` up to 2-isomorphism, and `k` is a
2-monomorphism. -/
def IsTwoKernel {K A C : B} (k : K ⟶ A) (f : A ⟶ C) : Prop :=
  IsEssNull (k ≫ f) ∧
    (∀ ⦃Z : B⦄ (z : Z ⟶ A), IsEssNull (z ≫ f) → ∃ u : Z ⟶ K, Nonempty (z ≅ u ≫ k)) ∧
    IsTwoMono k

/-- Definitional characterization of `IsTwoKernel k f`. -/
theorem isTwoKernel_iff {K A C : B} (k : K ⟶ A) (f : A ⟶ C) :
    IsTwoKernel k f ↔
      IsEssNull (k ≫ f) ∧
        (∀ ⦃Z : B⦄ (z : Z ⟶ A), IsEssNull (z ≫ f) → ∃ u : Z ⟶ K, Nonempty (z ≅ u ≫ k)) ∧
        IsTwoMono k := Iff.rfl

/-- Explicit `FactorsThrough` formulation of `IsTwoKernel`. -/
theorem isTwoKernel_iff_factorsThrough {K A C : B} (k : K ⟶ A) (f : A ⟶ C) :
    IsTwoKernel k f ↔
      (∃ n : K ⟶ C, FactorsThrough (bizeroObj B) n ∧ Nonempty (k ≫ f ≅ n)) ∧
        (∀ ⦃Z : B⦄ (z : Z ⟶ A) (n : Z ⟶ C), FactorsThrough (bizeroObj B) n →
          Nonempty (z ≫ f ≅ n) → ∃ u : Z ⟶ K, Nonempty (z ≅ u ≫ k)) ∧
        (∀ ⦃Z : B⦄ {u v : Z ⟶ K} (lam : u ≫ k ⟶ v ≫ k), ∃! μ : u ⟶ v, μ ▷ k = lam) :=
  ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, fun _ z n hn he ↦ h1 z ⟨n, hn, he⟩, h2⟩,
   fun ⟨h0, h1, h2⟩ ↦ ⟨h0, fun _ z ⟨n, hn, he⟩ ↦ h1 z n hn he, h2⟩⟩

/-- `q : C ⟶ Q` is a 2-cokernel of `f : A ⟶ C` if `f ≫ q` is essentially null, every `z : C ⟶ Z`
with `f ≫ z` essentially null factors through `q` up to 2-isomorphism, and `q` is a
2-epimorphism. -/
def IsTwoCokernel {A C Q : B} (f : A ⟶ C) (q : C ⟶ Q) : Prop :=
  IsEssNull (f ≫ q) ∧
    (∀ ⦃Z : B⦄ (z : C ⟶ Z), IsEssNull (f ≫ z) → ∃ u : Q ⟶ Z, Nonempty (z ≅ q ≫ u)) ∧
    IsTwoEpi q

/-- Definitional characterization of `IsTwoCokernel f q`. -/
theorem isTwoCokernel_iff {A C Q : B} (f : A ⟶ C) (q : C ⟶ Q) :
    IsTwoCokernel f q ↔
      IsEssNull (f ≫ q) ∧
        (∀ ⦃Z : B⦄ (z : C ⟶ Z), IsEssNull (f ≫ z) → ∃ u : Q ⟶ Z, Nonempty (z ≅ q ≫ u)) ∧
        IsTwoEpi q := Iff.rfl

/-- Explicit `FactorsThrough` formulation of `IsTwoCokernel`. -/
theorem isTwoCokernel_iff_factorsThrough {A C Q : B} (f : A ⟶ C) (q : C ⟶ Q) :
    IsTwoCokernel f q ↔
      (∃ n : A ⟶ Q, FactorsThrough (bizeroObj B) n ∧ Nonempty (f ≫ q ≅ n)) ∧
        (∀ ⦃Z : B⦄ (z : C ⟶ Z) (n : A ⟶ Z), FactorsThrough (bizeroObj B) n →
          Nonempty (f ≫ z ≅ n) → ∃ u : Q ⟶ Z, Nonempty (z ≅ q ≫ u)) ∧
        (∀ ⦃Z : B⦄ {u v : Q ⟶ Z} (lam : q ≫ u ⟶ q ≫ v), ∃! μ : u ⟶ v, q ◁ μ = lam) :=
  ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨h0, fun _ z n hn he ↦ h1 z ⟨n, hn, he⟩, h2⟩,
   fun ⟨h0, h1, h2⟩ ↦ ⟨h0, fun _ z ⟨n, hn, he⟩ ↦ h1 z n hn he, h2⟩⟩

/-- Every 2-kernel is a 2-monomorphism. -/
theorem IsTwoKernel.isTwoMono {K A C : B} {k : K ⟶ A} {f : A ⟶ C} (hk : IsTwoKernel k f) :
    IsTwoMono k := hk.2.2

/-- Every 2-cokernel is a 2-epimorphism. -/
theorem IsTwoCokernel.isTwoEpi {A C Q : B} {f : A ⟶ C} {q : C ⟶ Q} (hq : IsTwoCokernel f q) :
    IsTwoEpi q := hq.2.2

/-- For a 2-kernel `k` of `f`, the composite `k ≫ f` is essentially null. -/
theorem IsTwoKernel.comp_isEssNull {K A C : B} {k : K ⟶ A} {f : A ⟶ C} (hk : IsTwoKernel k f) :
    IsEssNull (k ≫ f) := hk.1

/-- For a 2-cokernel `q` of `f`, the composite `f ≫ q` is essentially null. -/
theorem IsTwoCokernel.comp_isEssNull {A C Q : B} {f : A ⟶ C} {q : C ⟶ Q}
    (hq : IsTwoCokernel f q) : IsEssNull (f ≫ q) := hq.1

/-- Universal factorization through a 2-kernel up to 2-isomorphism. -/
theorem IsTwoKernel.exists_factor {K A C Z : B} {k : K ⟶ A} {f : A ⟶ C} (hk : IsTwoKernel k f)
    (z : Z ⟶ A) (hz : IsEssNull (z ≫ f)) : ∃ u : Z ⟶ K, Nonempty (z ≅ u ≫ k) := hk.2.1 z hz

/-- Universal factorization through a 2-cokernel up to 2-isomorphism. -/
theorem IsTwoCokernel.exists_factor {A C Q Z : B} {f : A ⟶ C} {q : C ⟶ Q}
    (hq : IsTwoCokernel f q) (z : C ⟶ Z) (hz : IsEssNull (f ≫ z)) :
    ∃ u : Q ⟶ Z, Nonempty (z ≅ q ≫ u) := hq.2.1 z hz

/-- `q.op` is a 2-kernel of `f.op` in `Bᵒᵖ` iff `q` is a 2-cokernel of `f` in `B`. -/
@[simp, grind =]
theorem isTwoKernel_op_iff {A C Q : B} (q : C ⟶ Q) (f : A ⟶ C) :
    IsTwoKernel q.op f.op ↔ IsTwoCokernel f q := by
  rw [isTwoKernel_iff, isTwoCokernel_iff, isTwoMono_op_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨(isEssNull_op_iff (f ≫ q)).1 h0, fun _ z hz ↦
      let ⟨u, ⟨e⟩⟩ := h1 z.op ((isEssNull_op_iff (f ≫ z)).2 hz); ⟨u.unop, ⟨e.unop2⟩⟩, h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨(isEssNull_op_iff (f ≫ q)).2 h0, fun _ z hz ↦
      let ⟨u, ⟨e⟩⟩ := h1 z.unop ((isEssNull_op_iff (f ≫ z.unop)).1 hz); ⟨u.op, ⟨e.op2⟩⟩, h2⟩⟩

/-- `k.op` is a 2-cokernel of `f.op` in `Bᵒᵖ` iff `k` is a 2-kernel of `f` in `B`. -/
@[simp, grind =]
theorem isTwoCokernel_op_iff {K A C : B} (f : A ⟶ C) (k : K ⟶ A) :
    IsTwoCokernel f.op k.op ↔ IsTwoKernel k f := by
  rw [isTwoCokernel_iff, isTwoKernel_iff, isTwoEpi_op_iff]
  exact ⟨fun ⟨h0, h1, h2⟩ ↦ ⟨(isEssNull_op_iff (k ≫ f)).1 h0, fun _ z hz ↦
      let ⟨u, ⟨e⟩⟩ := h1 z.op ((isEssNull_op_iff (z ≫ f)).2 hz); ⟨u.unop, ⟨e.unop2⟩⟩, h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨(isEssNull_op_iff (k ≫ f)).2 h0, fun _ z hz ↦
      let ⟨u, ⟨e⟩⟩ := h1 z.unop ((isEssNull_op_iff (z.unop ≫ f)).1 hz); ⟨u.op, ⟨e.op2⟩⟩, h2⟩⟩

/-- Any two 2-kernels of the same 1-morphism agree up to an internal equivalence. -/
theorem IsTwoKernel.exists_equivalence {K K' A C : B} {k : K ⟶ A} {k' : K' ⟶ A} {f : A ⟶ C}
    (hk : IsTwoKernel k f) (hk' : IsTwoKernel k' f) :
    ∃ u : K ⟶ K', IsEquivalence u ∧ Nonempty (k ≅ u ≫ k') := by
  obtain ⟨u, ⟨α⟩⟩ := hk'.exists_factor k hk.comp_isEssNull
  obtain ⟨v, ⟨β⟩⟩ := hk.exists_factor k' hk'.comp_isEssNull
  refine ⟨u, (isEquivalence_iff_isBiInvertible u).2 ?_, ⟨α⟩⟩
  rw [isBiInvertible_iff, hasLeftQuasiInverse_iff, hasRightQuasiInverse_iff]
  exact ⟨⟨v, ⟨hk'.isTwoMono.isoOfCompIso
      (α_ v u k' ≪≫ whiskerLeftIso v α.symm ≪≫ β.symm ≪≫ (λ_ k').symm)⟩⟩,
    ⟨v, ⟨hk.isTwoMono.isoOfCompIso
      (α_ u v k ≪≫ whiskerLeftIso u β.symm ≪≫ α.symm ≪≫ (λ_ k).symm)⟩⟩⟩

/-- Any two 2-cokernels of the same 1-morphism agree up to an internal equivalence. -/
theorem IsTwoCokernel.exists_equivalence {A C Q Q' : B} {f : A ⟶ C} {q : C ⟶ Q} {q' : C ⟶ Q'}
    (hq : IsTwoCokernel f q) (hq' : IsTwoCokernel f q') :
    ∃ u : Q ⟶ Q', IsEquivalence u ∧ Nonempty (q' ≅ q ≫ u) := by
  obtain ⟨u, hu, ⟨e⟩⟩ := ((isTwoKernel_op_iff q' f).2 hq').exists_equivalence
    ((isTwoKernel_op_iff q f).2 hq)
  exact ⟨u.unop, (isEquivalence_unop_iff u).2 hu, ⟨e.unop2⟩⟩

/-- Being a 2-kernel is invariant under 2-isomorphism of the ambient 1-morphism. -/
theorem IsTwoKernel.of_iso {K A C : B} {k : K ⟶ A} {f g : A ⟶ C}
    (hk : IsTwoKernel k f) (e : f ≅ g) : IsTwoKernel k g :=
  ⟨hk.comp_isEssNull.of_iso (whiskerLeftIso k e),
   fun _ z hz ↦ hk.exists_factor z (hz.of_iso (whiskerLeftIso z e.symm)), hk.isTwoMono⟩

/-- Being a 2-kernel is invariant under 2-isomorphism of the ambient 1-morphism (`Iff` form). -/
theorem isTwoKernel_congr {K A C : B} (k : K ⟶ A) {f g : A ⟶ C} (e : f ≅ g) :
    IsTwoKernel k f ↔ IsTwoKernel k g := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Being a 2-kernel is invariant under 2-isomorphism of the kernel 1-morphism. -/
theorem IsTwoKernel.of_iso_ker {K A C : B} {k k' : K ⟶ A} {f : A ⟶ C}
    (hk : IsTwoKernel k f) (e : k ≅ k') : IsTwoKernel k' f :=
  ⟨hk.comp_isEssNull.of_iso (whiskerRightIso e f),
   fun _ z hz ↦ let ⟨u, ⟨α⟩⟩ := hk.exists_factor z hz; ⟨u, ⟨α ≪≫ whiskerLeftIso u e⟩⟩,
   hk.isTwoMono.of_iso e⟩

/-- Being a 2-kernel is invariant under 2-isomorphism of the kernel 1-morphism (`Iff` form). -/
theorem isTwoKernel_congr_ker {K A C : B} {k k' : K ⟶ A} (e : k ≅ k') (f : A ⟶ C) :
    IsTwoKernel k f ↔ IsTwoKernel k' f := ⟨fun h ↦ h.of_iso_ker e, fun h ↦ h.of_iso_ker e.symm⟩

/-- Being a 2-cokernel is invariant under 2-isomorphism of the ambient 1-morphism. -/
theorem IsTwoCokernel.of_iso {A C Q : B} {f g : A ⟶ C} {q : C ⟶ Q}
    (hq : IsTwoCokernel f q) (e : f ≅ g) : IsTwoCokernel g q :=
  (isTwoKernel_op_iff q g).1 (((isTwoKernel_op_iff q f).2 hq).of_iso e.op2)

/-- Being a 2-cokernel is invariant under 2-isomorphism of the ambient 1-morphism (`Iff` form). -/
theorem isTwoCokernel_congr {A C Q : B} {f g : A ⟶ C} (e : f ≅ g) (q : C ⟶ Q) :
    IsTwoCokernel f q ↔ IsTwoCokernel g q := ⟨fun h ↦ h.of_iso e, fun h ↦ h.of_iso e.symm⟩

/-- Being a 2-cokernel is invariant under 2-isomorphism of the cokernel 1-morphism. -/
theorem IsTwoCokernel.of_iso_coker {A C Q : B} {f : A ⟶ C} {q q' : C ⟶ Q}
    (hq : IsTwoCokernel f q) (e : q ≅ q') : IsTwoCokernel f q' :=
  (isTwoKernel_op_iff q' f).1 (((isTwoKernel_op_iff q f).2 hq).of_iso_ker e.op2)

/-- Being a 2-cokernel is invariant under 2-isomorphism of the cokernel 1-morphism (`Iff`). -/
theorem isTwoCokernel_congr_coker {A C Q : B} (f : A ⟶ C) {q q' : C ⟶ Q} (e : q ≅ q') :
    IsTwoCokernel f q ↔ IsTwoCokernel f q' :=
  ⟨fun h ↦ h.of_iso_coker e, fun h ↦ h.of_iso_coker e.symm⟩

/-- Every 2-kernel reflects null morphisms. -/
theorem IsTwoKernel.reflectsNull {K A C : B} {k : K ⟶ A} {f : A ⟶ C} (hk : IsTwoKernel k f) :
    ReflectsNull k := hk.isTwoMono.reflectsNull

/-- Every 2-cokernel coreflects null morphisms. -/
theorem IsTwoCokernel.coreflectsNull {A C Q : B} {f : A ⟶ C} {q : C ⟶ Q}
    (hq : IsTwoCokernel f q) : CoreflectsNull q := hq.isTwoEpi.coreflectsNull

/-- Any 2-kernel of a 2-monomorphism has a trivial domain object. -/
theorem IsTwoMono.isTrivialObj_of_isTwoKernel {N A C : B} {n : N ⟶ A} {m : A ⟶ C}
    (hm : IsTwoMono m) (hn : IsTwoKernel n m) : IsTrivialObj N :=
  hn.reflectsNull (𝟙 N) ((hm.reflectsNull n hn.comp_isEssNull).of_iso (λ_ n).symm)

/-- Any 2-cokernel of a 2-epimorphism has a trivial codomain object. -/
theorem IsTwoEpi.isTrivialObj_of_isTwoCokernel {A C Q : B} {e : A ⟶ C} {q : C ⟶ Q}
    (he : IsTwoEpi e) (hq : IsTwoCokernel e q) : IsTrivialObj Q :=
  (isTrivialObj_op_iff Q).1
    (((isTwoMono_op_iff e).2 he).isTrivialObj_of_isTwoKernel ((isTwoKernel_op_iff q e).2 hq))

end TwoKernels

/-! ### 6. Discretisation Bridges for `LocallyDiscrete C` -/

section Discretisation

variable {C : Type u} [Category.{v} C]

/-- `Z` is a zero object in `C` iff `LocallyDiscrete.mk Z` is bizero in `LocallyDiscrete C`. -/
theorem isZero_iff_isBizero_locallyDiscrete (Z : C) :
    IsZero Z ↔ IsBizero (LocallyDiscrete.mk Z) := by
  rw [isBizero_iff_unique]
  refine ⟨fun hZ A ↦ ⟨⟨⟨(hZ.from_ A.as).toLoc⟩, fun f g ↦ ⟨⟨⟨eqToHom (Discrete.ext
      (hZ.eq_of_tgt f.as g.as))⟩, fun _ ↦ Subsingleton.elim _ _⟩⟩⟩, ⟨⟨(hZ.to_ A.as).toLoc⟩,
      fun f g ↦ ⟨⟨⟨eqToHom (Discrete.ext (hZ.eq_of_src f.as g.as))⟩,
        fun _ ↦ Subsingleton.elim _ _⟩⟩⟩⟩, fun hZ ↦ ⟨fun Y ↦ ?_, fun Y ↦ ?_⟩⟩
  · obtain ⟨⟨g⟩, hg⟩ := (hZ (LocallyDiscrete.mk Y)).2
    exact ⟨⟨⟨g.as⟩, fun f ↦
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom (hg f.toLoc g).some.default)⟩⟩
  · obtain ⟨⟨f⟩, hf⟩ := (hZ (LocallyDiscrete.mk Y)).1
    exact ⟨⟨⟨f.as⟩, fun g ↦
      congrArg Discrete.as (LocallyDiscrete.eq_of_hom (hf g.toLoc f).some.default)⟩⟩

/-- Every bizero object in `LocallyDiscrete C` is automatically strong. -/
theorem isStrongBizero_iff_isBizero_locallyDiscrete (Z : LocallyDiscrete C) :
    IsStrongBizero Z ↔ IsBizero Z := by
  refine ⟨fun h ↦ h.1, fun hZ ↦ ⟨hZ, fun _ _ _ _ hf hg ↦ ?_⟩⟩
  have hZ0 : IsZero Z.as := (isZero_iff_isBizero_locallyDiscrete Z.as).2 hZ
  obtain ⟨t₁, i₁, rfl⟩ := hf; obtain ⟨t₂, i₂, rfl⟩ := hg
  have heq : t₁ ≫ i₁ = t₂ ≫ i₂ := Discrete.ext <| by
    change t₁.as ≫ i₁.as = t₂.as ≫ i₂.as
    rw [hZ0.eq_of_tgt t₁.as t₂.as, hZ0.eq_of_src i₁.as i₂.as]
  exact ⟨{ default := eqToHom heq, uniq := fun _ ↦ Subsingleton.elim _ _ }⟩

/-- `C` has a zero object if and only if `LocallyDiscrete C` has a strong bizero object. -/
theorem hasZeroObject_iff_hasStrongBizero_locallyDiscrete :
    HasZeroObject C ↔ HasStrongBizero (LocallyDiscrete C) :=
  ⟨fun ⟨⟨Z, hZ⟩⟩ ↦ ⟨⟨LocallyDiscrete.mk Z,
      (isStrongBizero_iff_isBizero_locallyDiscrete _).2
        ((isZero_iff_isBizero_locallyDiscrete Z).1 hZ)⟩⟩,
   fun ⟨⟨Z, hZ⟩⟩ ↦ ⟨⟨Z.as, (isZero_iff_isBizero_locallyDiscrete Z.as).2 hZ.1⟩⟩⟩

/-- Discretisation of 2-monomorphisms: `f.toLoc` is a 2-monomorphism iff `f` is monic. -/
theorem isTwoMono_toLoc_iff_mono {A D : C} (f : A ⟶ D) : IsTwoMono f.toLoc ↔ Mono f := by
  refine ⟨fun hf ↦ ⟨fun g h hgh ↦ ?_⟩, fun _ _ u v lam ↦ ?_⟩
  · obtain ⟨μ, -, -⟩ := hf (eqToHom (Discrete.ext hgh : g.toLoc ≫ f.toLoc = h.toLoc ≫ f.toLoc))
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom μ)
  · have huv : u = v := Discrete.ext ((cancel_mono f).1
      (congrArg Discrete.as (LocallyDiscrete.eq_of_hom lam)))
    exact ⟨eqToHom huv, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Discretisation of 2-epimorphisms: `f.toLoc` is a 2-epimorphism iff `f` is epic. -/
theorem isTwoEpi_toLoc_iff_epi {A D : C} (f : A ⟶ D) : IsTwoEpi f.toLoc ↔ Epi f := by
  refine ⟨fun hf ↦ ⟨fun g h hgh ↦ ?_⟩, fun _ _ u v lam ↦ ?_⟩
  · obtain ⟨μ, -, -⟩ := hf (eqToHom (Discrete.ext hgh : f.toLoc ≫ g.toLoc = f.toLoc ≫ h.toLoc))
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom μ)
  · have huv : u = v := Discrete.ext ((cancel_epi f).1
      (congrArg Discrete.as (LocallyDiscrete.eq_of_hom lam)))
    exact ⟨eqToHom huv, Subsingleton.elim _ _, fun _ _ ↦ Subsingleton.elim _ _⟩

/-- Every category with a zero object yields a locally discrete 2-category with a strong bizero. -/
instance instHasStrongBizeroLocallyDiscrete [HasZeroObject C] :
    HasStrongBizero (LocallyDiscrete C) :=
  hasZeroObject_iff_hasStrongBizero_locallyDiscrete.1 inferInstance

section DiscretisationKernels

variable [HasZeroObject C] [HasZeroMorphisms C]

private lemma isEssNull_toLoc_iff_eq_zero {A D : C} (f : A ⟶ D) : IsEssNull f.toLoc ↔ f = 0 := by
  have hZ : IsZero (bizeroObj (LocallyDiscrete C)).as :=
    (isZero_iff_isBizero_locallyDiscrete _).2 (isBizero_bizeroObj (LocallyDiscrete C))
  refine ⟨fun ⟨_, ⟨t, i, rfl⟩, ⟨e⟩⟩ ↦ ?_, ?_⟩
  · have hfn : f = t.as ≫ i.as := congrArg Discrete.as (LocallyDiscrete.eq_of_hom e.hom)
    rw [hfn, hZ.eq_zero_of_tgt t.as, zero_comp]
  · rintro rfl
    refine ⟨(hZ.from_ A).toLoc ≫ (hZ.to_ D).toLoc,
      ⟨(hZ.from_ A).toLoc, (hZ.to_ D).toLoc, rfl⟩, ⟨eqToIso (Discrete.ext ?_)⟩⟩
    change (0 : A ⟶ D) = hZ.from_ A ≫ hZ.to_ D; rw [hZ.eq_zero_of_tgt (hZ.from_ A), zero_comp]

/-- Discretisation of 2-kernels: `k.toLoc` is a 2-kernel of `f.toLoc` iff `k ≫ f = 0` and
`KernelFork.ofι k _` is a limit cone. -/
theorem isTwoKernel_toLoc_iff_nonempty_isLimit {K A D : C} (k : K ⟶ A) (f : A ⟶ D) :
    IsTwoKernel k.toLoc f.toLoc ↔
      ∃ w : k ≫ f = 0, Nonempty (IsLimit (KernelFork.ofι k w)) := by
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun ⟨w, ⟨hl⟩⟩ ↦ ?_⟩
  · have w : k ≫ f = 0 := (isEssNull_toLoc_iff_eq_zero (k ≫ f)).1 h0
    have _ : Mono k := (isTwoMono_toLoc_iff_mono k).1 h2
    refine ⟨w, ⟨KernelFork.IsLimit.ofι' k w fun {Z} z hz ↦ ?_⟩⟩
    have hfac := h1 z.toLoc ((isEssNull_toLoc_iff_eq_zero (z ≫ f)).2 hz)
    exact ⟨hfac.choose.as,
      (congrArg Discrete.as (LocallyDiscrete.eq_of_hom hfac.choose_spec.some.hom)).symm⟩
  · refine ⟨(isEssNull_toLoc_iff_eq_zero (k ≫ f)).2 w, fun {Z} z hz ↦ ?_,
      (isTwoMono_toLoc_iff_mono k).2 (mono_of_isLimit_fork hl)⟩
    let l := KernelFork.IsLimit.lift' hl z.as ((isEssNull_toLoc_iff_eq_zero (z.as ≫ f)).1 hz)
    exact ⟨l.1.toLoc, ⟨eqToIso (Discrete.ext l.2.symm)⟩⟩

/-- Discretisation of 2-cokernels: `q.toLoc` is a 2-cokernel of `f.toLoc` iff `f ≫ q = 0` and
`CokernelCofork.ofπ q _` is a colimit cocone. -/
theorem isTwoCokernel_toLoc_iff_nonempty_isColimit {A D Q : C} (f : A ⟶ D) (q : D ⟶ Q) :
    IsTwoCokernel f.toLoc q.toLoc ↔
      ∃ w : f ≫ q = 0, Nonempty (IsColimit (CokernelCofork.ofπ q w)) := by
  refine ⟨fun ⟨h0, h1, h2⟩ ↦ ?_, fun ⟨w, ⟨hc⟩⟩ ↦ ?_⟩
  · have w : f ≫ q = 0 := (isEssNull_toLoc_iff_eq_zero (f ≫ q)).1 h0
    have _ : Epi q := (isTwoEpi_toLoc_iff_epi q).1 h2
    refine ⟨w, ⟨CokernelCofork.IsColimit.ofπ' q w fun {Z} z hz ↦ ?_⟩⟩
    have hfac := h1 z.toLoc ((isEssNull_toLoc_iff_eq_zero (f ≫ z)).2 hz)
    exact ⟨hfac.choose.as,
      (congrArg Discrete.as (LocallyDiscrete.eq_of_hom hfac.choose_spec.some.hom)).symm⟩
  · refine ⟨(isEssNull_toLoc_iff_eq_zero (f ≫ q)).2 w, fun {Z} z hz ↦ ?_,
      (isTwoEpi_toLoc_iff_epi q).2 (epi_of_isColimit_cofork hc)⟩
    let l := CokernelCofork.IsColimit.desc' hc z.as ((isEssNull_toLoc_iff_eq_zero (f ≫ z.as)).1 hz)
    exact ⟨l.1.toLoc, ⟨eqToIso (Discrete.ext l.2.symm)⟩⟩

end DiscretisationKernels

end Discretisation

/-! ### 7. Non-Vacuity Witness -/

section NonVacuityWitness

private def boolCatHom : Bool → Bool → Type
  | true, true => Bool
  | _, _ => Unit

private def boolCatId : (a : Bool) → boolCatHom a a
  | true => true
  | false => ()

private def boolCatComp : {a b c : Bool} → boolCatHom a b → boolCatHom b c → boolCatHom a c
  | true, true, true, x, y => x && y
  | true, false, true, _, _ => false
  | false, _, _, _, _ => ()
  | true, _, false, _, _ => ()

private def boolCatZero : (a b : Bool) → boolCatHom a b
  | true, true => false
  | false, _ => ()
  | true, false => ()

private lemma boolCatId_comp {a b : Bool} (f : boolCatHom a b) :
    boolCatComp (boolCatId a) f = f := by
  cases a <;> cases b <;> cases f <;> rfl

private lemma boolCatComp_id {a b : Bool} (f : boolCatHom a b) :
    boolCatComp f (boolCatId b) = f := by
  cases a <;> cases b <;> cases f <;> rfl

private lemma boolCatAssoc {a b c d : Bool}
    (f : boolCatHom a b) (g : boolCatHom b c) (h : boolCatHom c d) :
    boolCatComp (boolCatComp f g) h = boolCatComp f (boolCatComp g h) := by
  cases a <;> cases b <;> cases c <;> cases d <;> cases f <;> cases g <;> cases h <;> rfl

private lemma boolCatComp_zero {a b c : Bool} (f : boolCatHom a b) :
    boolCatComp f (boolCatZero b c) = boolCatZero a c := by
  cases a <;> cases b <;> cases c <;> cases f <;> rfl

private lemma boolCatZero_comp {a b c : Bool} (f : boolCatHom b c) :
    boolCatComp (boolCatZero a b) f = boolCatZero a c := by
  cases a <;> cases b <;> cases c <;> cases f <;> rfl

private local instance instCategoryBoolTwoObj : Category.{0} Bool where
  Hom := boolCatHom
  id := boolCatId
  comp := boolCatComp
  id_comp := boolCatId_comp
  comp_id := boolCatComp_id
  assoc := boolCatAssoc

private local instance instHasZeroMorphismsBoolTwoObj : HasZeroMorphisms Bool where
  zero a b := ⟨boolCatZero a b⟩
  comp_zero f _ := boolCatComp_zero f
  zero_comp := fun _ {_ _} f ↦ boolCatZero_comp f

private lemma isZero_false_boolTwoObj : IsZero (false : Bool) where
  unique_to Y := by cases Y <;> exact ⟨{ default := (), uniq := fun _ ↦ rfl }⟩
  unique_from Y := by cases Y <;> exact ⟨{ default := (), uniq := fun _ ↦ rfl }⟩

private local instance instHasZeroObjectBoolTwoObj : HasZeroObject Bool :=
  ⟨⟨false, isZero_false_boolTwoObj⟩⟩

/-- Non-vacuity witness: there exists a bicategory with a strong bizero object and a
non-bizero object whose identity 1-morphism is a non-essentially-null 2-monomorphism and
2-epimorphism admitting a 2-kernel and 2-cokernel. -/
theorem exists_nontrivial_hasStrongBizero :
    ∃ (B : Type) (_ : Bicategory.{0, 0} B) (_ : HasStrongBizero B) (Z X : B),
      IsStrongBizero Z ∧ ¬ IsBizero X ∧ IsTwoMono (𝟙 X) ∧ IsTwoEpi (𝟙 X) ∧
        ¬ IsEssNull (𝟙 X) ∧
        (∃ (k : Z ⟶ X), IsTwoKernel k (𝟙 X)) ∧
        (∃ (q : X ⟶ Z), IsTwoCokernel (𝟙 X) q) := by
  let Z : LocallyDiscrete Bool := LocallyDiscrete.mk false
  let X : LocallyDiscrete Bool := LocallyDiscrete.mk true
  have hZ : IsStrongBizero Z :=
    (isStrongBizero_iff_isBizero_locallyDiscrete Z).2
      ((isZero_iff_isBizero_locallyDiscrete false).1 isZero_false_boolTwoObj)
  have hX : ¬ IsBizero X := by
    intro hbiz
    have hzero : IsZero (true : Bool) := (isZero_iff_isBizero_locallyDiscrete true).2 hbiz
    exact Bool.noConfusion (hzero.eq_of_src (𝟙 (true : Bool)) (0 : (true : Bool) ⟶ true))
  have hnotNull : ¬ IsEssNull (𝟙 X) := fun h ↦ hX ((isTrivialObj_iff_isBizero X).1 h)
  have hk : IsTwoKernel (0 : (false : Bool) ⟶ true).toLoc (𝟙 X) := by
    have _ : Mono (0 : (false : Bool) ⟶ true) :=
      ⟨fun {W} g h _ ↦ by cases W <;> cases g <;> cases h <;> rfl⟩
    refine (isTwoKernel_toLoc_iff_nonempty_isLimit (0 : (false : Bool) ⟶ true) (𝟙 true)).2
      ⟨rfl, ⟨KernelFork.IsLimit.ofι' _ rfl fun {W} z hz ↦ ⟨(0 : W ⟶ false), ?_⟩⟩⟩
    rw [zero_comp]
    exact hz.symm.trans (Category.comp_id z)
  have hq : IsTwoCokernel (𝟙 X) (0 : (true : Bool) ⟶ false).toLoc := by
    have _ : Epi (0 : (true : Bool) ⟶ false) :=
      ⟨fun {W} g h _ ↦ by cases W <;> cases g <;> cases h <;> rfl⟩
    refine (isTwoCokernel_toLoc_iff_nonempty_isColimit (𝟙 true) (0 : (true : Bool) ⟶ false)).2
      ⟨rfl, ⟨CokernelCofork.IsColimit.ofπ' _ rfl fun {W} z hz ↦ ⟨(0 : false ⟶ W), ?_⟩⟩⟩
    rw [comp_zero]
    exact hz.symm.trans (Category.id_comp z)
  exact ⟨LocallyDiscrete Bool, inferInstance, inferInstance, Z, X,
    hZ, hX, isTwoMono_id X, isTwoEpi_id X, hnotNull,
    ⟨(0 : (false : Bool) ⟶ true).toLoc, hk⟩,
    ⟨(0 : (true : Bool) ⟶ false).toLoc, hq⟩⟩

end NonVacuityWitness

end PaperLib.CategoryTheory.Bicategory
