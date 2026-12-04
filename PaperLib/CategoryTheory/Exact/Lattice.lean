/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.CategoryTheory.Exact.QuillenExact.StructureLattice
public import TauCeti.CategoryTheory.Exact.Admissible
public import TauCeti.CategoryTheory.Exact.Product
public import TauCeti.CategoryTheory.Exact.YonedaExt.Basic
public import TauCeti.CategoryTheory.GrothendieckGroup.Exact

/-!
# The Lattice of Quillen Exact Structures and Auslander–Solberg Relative Exactness

This module develops the refinement partial order on conflation classes, principal-ideal complete
lattices and bounded family intersections of Quillen exact structures (building on the core order,
meet, abelian complete-lattice, and purity API in
`PaperLib.CategoryTheory.Exact.QuillenExact.StructureLattice`), extremal and Galois-connection laws
for Auslander–Solberg projectively and injectively pure exact structures, and a strict three-tier
chain of exact structures on `ModuleCat.{0} ℤ`. All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.CategoryTheory.Exact.ConflationClass.instLE`,
  `PaperLib.CategoryTheory.Exact.ConflationClass.instPartialOrder`: refinement partial order on
  conflation classes by inclusion of conflation predicates.
- `PaperLib.CategoryTheory.Exact.ExactStructure.unop`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.opOrderIso`: un-opposite Quillen exact structure
  and opposite order isomorphism `ExactStructure C ≃o ExactStructure Cᵒᵖ`.
- `PaperLib.CategoryTheory.Exact.ExactK0.ofExactLE`: canonical surjective comparison homomorphism
  `ExactK0 E₁ →+ ExactK0 E₂` induced by `E₁ ≤ E₂`.
- `PaperLib.CategoryTheory.Exact.ExactStructure.infFamily`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.instInfSetIic`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.instCompleteLatticeIic`: bounded family
  intersections of Quillen exact structures and principal-ideal complete lattices `Set.Iic E₀`.
- `PaperLib.CategoryTheory.Exact.ExactStructure.zmodTwoObjectProperty`: isomorphism-closed object
  property of `ℤ/2ℤ` in `ModuleCat.{0} ℤ`.

## Main results

- `PaperLib.CategoryTheory.Exact.ExactStructure.toConflationClass_le_iff`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.split_le`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.le_iff_inflations_le`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.le_iff_deflations_le`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.eq_split_tfae`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.eq_bot_tfae`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.prod_mono`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.transport_mono`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.fullSubcategory_mono`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.admissibles_mono`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isProjective_anti`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.isInjective_anti`: refinement characterizations,
  splitting criteria, and monotonicity/antitonicity laws.
- `PaperLib.CategoryTheory.Exact.ExactStructure.sInf_def`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.sInf_empty_eq_abelian`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.sInf_conflation_iff_of_nonempty`: abelian
  infimum complements.
- `PaperLib.CategoryTheory.Exact.ExactStructure.projectivePure_bot`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.projectivePure_top`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.injectivePure_bot`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.injectivePure_top`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.galoisConnection_projectivePure_iic`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.galoisConnection_injectivePure_iic`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.galoisConnection_abelian_projectivePure`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.galoisConnection_abelian_injectivePure`: extremal,
  monotonicity, and local/global antitone Galois-connection laws for `projectivePure` and
  `injectivePure`.
- `PaperLib.CategoryTheory.Exact.ExactStructure.split_lt_projectivePure_zmodTwo`,
  `PaperLib.CategoryTheory.Exact.ExactStructure.projectivePure_zmodTwo_lt_abelian`: strict
  three-tier chain on `ModuleCat.{0} ℤ`.

## Implementation notes

Instances on upstream types (`TauCeti.ConflationClass`, `Set.Iic (E₀ : TauCeti.ExactStructure C)`,
and `ModuleCat.{0} ℤ`) and `@[simp]` / `@[grind =]` / `@[gcongr]` attributes whose heads belong to
upstream libraries are scoped to `PaperLib.CategoryTheory.Exact` (activate with
`open scoped PaperLib.CategoryTheory.Exact` or `open PaperLib.CategoryTheory.Exact`).

## References

* Theo Bühler, *Exact categories*, Expositiones Mathematicae **28** (2010), 1–69, Sections 2–5
  and 10–13.
* Maurice Auslander and Øyvind Solberg, *Relative homology and representation theory. I. Relative
  homology and homologically finite subcategories*, Communications in Algebra **21** (1993),
  2995–3031.
* [B. A. Davey and H. A. Priestley, *Introduction to lattices and order*][davey_priestley] (2002),
  Cambridge University Press, New York, Chapters 2 and 7, doi:10.1017/CBO9780511809088, ISBN
  0-521-78451-4, MR1902334.
* [M. Kashiwara and P. Schapira, *Categories and Sheaves*][Kashiwara2006] (2006), Springer Berlin
  Heidelberg, Chapters 8 and 13, doi:10.1007/3-540-27950-4.
* [C. A. Weibel, *The K-book: an introduction to algebraic K-theory*][Weibel2013] (2013), Graduate
  Studies in Mathematics 145, Chapter II, Section 7, ISBN 978-0-8218-9132-2.

## Tags

exact category, Quillen exact structure, complete lattice, Auslander-Solberg, Galois connection
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite ZeroObject

universe w v v' u u'

namespace PaperLib.CategoryTheory.Exact

/-! ### Refinement order on conflation classes -/

namespace ConflationClass

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- Refinement order on conflation classes by inclusion of conflation predicates. -/
@[expose, instance_reducible]
def instLE : LE (TauCeti.ConflationClass C) where
  le E₁ E₂ := ∀ ⦃S : ShortComplex C⦄, E₁.Conflation S → E₂.Conflation S

scoped[PaperLib.CategoryTheory.Exact] attribute [instance]
  PaperLib.CategoryTheory.Exact.ConflationClass.instLE

section

open scoped PaperLib.CategoryTheory.Exact

/-- Refinement `E₁ ≤ E₂` of conflation classes holds iff every `E₁`-conflation is an
`E₂`-conflation. -/
theorem le_iff_conflation {E₁ E₂ : TauCeti.ConflationClass C} :
    E₁ ≤ E₂ ↔ ∀ S : ShortComplex C, E₁.Conflation S → E₂.Conflation S :=
  ⟨fun h S hS ↦ @h S hS, fun h S hS ↦ h S hS⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [grind =]
  PaperLib.CategoryTheory.Exact.ConflationClass.le_iff_conflation

/-- Conflation classes on a preadditive category form a partial order under conflation inclusion. -/
@[expose, instance_reducible]
def instPartialOrder : PartialOrder (TauCeti.ConflationClass C) where
  le_refl _ _ hS := hS
  le_trans _ _ _ h₁₂ h₂₃ _ hS := h₂₃ (h₁₂ hS)
  le_antisymm E₁ E₂ h₁₂ h₂₁ := TauCeti.ConflationClass.ext E₁ E₂ fun S ↦ ⟨@h₁₂ S, @h₂₁ S⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [instance]
  PaperLib.CategoryTheory.Exact.ConflationClass.instPartialOrder

/-- Monotonicity of inflation classes with respect to conflation-class refinement. -/
theorem inflations_mono {E₁ E₂ : TauCeti.ConflationClass C} (h : E₁ ≤ E₂) :
    E₁.inflations ≤ E₂.inflations :=
  fun _ _ i hi ↦ let ⟨Z, p, z, hS⟩ := (E₁.isInflation_iff i).mp hi
    (E₂.isInflation_iff i).mpr ⟨Z, p, z, h hS⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [gcongr]
  PaperLib.CategoryTheory.Exact.ConflationClass.inflations_mono

/-- Monotonicity of deflation classes with respect to conflation-class refinement. -/
theorem deflations_mono {E₁ E₂ : TauCeti.ConflationClass C} (h : E₁ ≤ E₂) :
    E₁.deflations ≤ E₂.deflations :=
  fun _ _ p hp ↦ let ⟨X, i, z, hS⟩ := (E₁.isDeflation_iff p).mp hp
    (E₂.isDeflation_iff p).mpr ⟨X, i, z, h hS⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [gcongr]
  PaperLib.CategoryTheory.Exact.ConflationClass.deflations_mono

end

end ConflationClass

/-! ### Refinement order, equivalences, and splitting characterizations on exact structures -/

namespace ExactStructure

open scoped PaperLib.CategoryTheory.Exact

section Additive

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Refinement on underlying conflation classes agrees with refinement on exact structures. -/
theorem toConflationClass_le_iff {E₁ E₂ : TauCeti.ExactStructure C} :
    E₁.toConflationClass ≤ E₂.toConflationClass ↔ E₁ ≤ E₂ :=
  ConflationClass.le_iff_conflation.trans le_iff_conflation.symm

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.toConflationClass_le_iff

/-- Every Quillen exact structure contains the split exact structure. -/
theorem split_le (E : TauCeti.ExactStructure C) : TauCeti.ExactStructure.split C ≤ E :=
  bot_eq_split (C := C) ▸ bot_le

private instance instAdditiveOpOpEquivalenceFunctor :
    (CategoryTheory.opOpEquivalence C).functor.Additive := ⟨rfl⟩

/-- Un-opposite of a Quillen exact structure on `Cᵒᵖ`, transported along `opOpEquivalence C`. -/
noncomputable def unop (E : TauCeti.ExactStructure Cᵒᵖ) : TauCeti.ExactStructure C :=
  E.op.transport (CategoryTheory.opOpEquivalence C)

/-- A short complex `S` is a conflation for `unop E` iff `S.op` is a conflation for `E`. -/
@[simp, grind =]
theorem unop_conflation (E : TauCeti.ExactStructure Cᵒᵖ) (S : ShortComplex C) :
    (unop E).Conflation S ↔ E.Conflation S.op := by
  rw [unop, TauCeti.ExactStructure.transport_conflation_iff, TauCeti.ExactStructure.op_conflation]
  have h : (S.map (CategoryTheory.opOpEquivalence C).inverse).unop = S.op := by cases S; rfl
  rw [h]

/-- Taking opposite and un-opposite of an exact structure recovers the original structure. -/
@[simp]
theorem unop_op (E : TauCeti.ExactStructure C) : unop E.op = E := by
  ext S
  rw [unop_conflation, TauCeti.ExactStructure.op_conflation_op_iff]

/-- Taking un-opposite and opposite of an exact structure on `Cᵒᵖ` recovers it. -/
@[simp]
theorem op_unop (E : TauCeti.ExactStructure Cᵒᵖ) : (unop E).op = E := by
  ext S
  rw [TauCeti.ExactStructure.op_conflation, unop_conflation]
  have h : S.unop.op = S := by cases S; rfl
  rw [h]

/-- Opposite duality as an order isomorphism `ExactStructure C ≃o ExactStructure Cᵒᵖ`. -/
@[expose]
noncomputable def opOrderIso : TauCeti.ExactStructure C ≃o TauCeti.ExactStructure Cᵒᵖ where
  toFun := TauCeti.ExactStructure.op
  invFun := unop
  left_inv := unop_op
  right_inv := op_unop
  map_rel_iff' := op_le_op_iff

/-- Forward application of `ExactStructure.opOrderIso` sends `E` to `E.op`. -/
@[simp]
theorem opOrderIso_apply (E : TauCeti.ExactStructure C) : opOrderIso E = E.op := rfl

/-- Inverse application of `ExactStructure.opOrderIso` sends `E` to `unop E`. -/
@[simp]
theorem opOrderIso_symm_apply (E : TauCeti.ExactStructure Cᵒᵖ) :
    opOrderIso.symm E = unop E := rfl

/-- The opposite of the split exact structure on `C` is the split exact structure on `Cᵒᵖ`. -/
theorem op_split :
    (TauCeti.ExactStructure.split C).op = TauCeti.ExactStructure.split Cᵒᵖ := by
  rw [← bot_eq_split, ← opOrderIso_apply, opOrderIso.map_bot, bot_eq_split]

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.op_split

/-- Product exact structures are monotone in both factors. -/
theorem prod_mono {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] {E₁ E₂ : TauCeti.ExactStructure C}
    {E₁' E₂' : TauCeti.ExactStructure D} (h : E₁ ≤ E₂) (h' : E₁' ≤ E₂') :
    E₁.prod E₁' ≤ E₂.prod E₂' := fun S hS ↦ by
  rw [TauCeti.ExactStructure.prod_conflation_iff] at hS ⊢
  exact ⟨h _ hS.1, h' _ hS.2⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [gcongr]
  PaperLib.CategoryTheory.Exact.ExactStructure.prod_mono

/-- Transport along an additive equivalence preserves refinement of exact structures. -/
theorem transport_mono {D : Type u'} [Category.{v'} D] [Preadditive D] [HasZeroObject D]
    [HasBinaryBiproducts D] {E₁ E₂ : TauCeti.ExactStructure C} (e : C ≌ D) [e.functor.Additive]
    (h : E₁ ≤ E₂) : E₁.transport e ≤ E₂.transport e := fun S hS ↦ by
  rw [TauCeti.ExactStructure.transport_conflation_iff] at hS ⊢
  exact h _ hS

scoped[PaperLib.CategoryTheory.Exact] attribute [gcongr]
  PaperLib.CategoryTheory.Exact.ExactStructure.transport_mono

/-- Transport along an additive equivalence preserves and reflects refinement of exact
structures. -/
theorem transport_le_transport_iff {D : Type u'} [Category.{v'} D] [Preadditive D]
    [HasZeroObject D] [HasBinaryBiproducts D] {E₁ E₂ : TauCeti.ExactStructure C} (e : C ≌ D)
    [e.functor.Additive] : E₁.transport e ≤ E₂.transport e ↔ E₁ ≤ E₂ := by
  refine ⟨fun h ↦ ?_, transport_mono e⟩
  have : e.symm.functor.Additive := inferInstanceAs e.inverse.Additive
  simpa only [TauCeti.ExactStructure.transport_symm] using transport_mono e.symm h

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.transport_le_transport_iff

/-- Extension closure is antitone in the exact structure. -/
theorem isExtensionClosed_anti {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂)
    {P : ObjectProperty C} (hP : E₂.IsExtensionClosed P) : E₁.IsExtensionClosed P :=
  ⟨fun hS h₁ h₃ ↦ hP.prop_X₂ (h _ hS) h₁ h₃⟩

/-- Restriction to an extension-closed full subcategory preserves refinement of exact structures. -/
theorem fullSubcategory_mono {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂)
    {P : ObjectProperty C} [P.ContainsZero] [P.IsClosedUnderBinaryProducts]
    (hP₁ : E₁.IsExtensionClosed P) (hP₂ : E₂.IsExtensionClosed P) :
    E₁.fullSubcategory P hP₁ ≤ E₂.fullSubcategory P hP₂ := fun S hS ↦ by
  rw [TauCeti.ExactStructure.fullSubcategory_conflation_iff] at hS ⊢
  exact h _ hS

/-- Refinement `E₁ ≤ E₂` is equivalent to inclusion of inflation classes. -/
theorem le_iff_inflations_le {E₁ E₂ : TauCeti.ExactStructure C} :
    E₁ ≤ E₂ ↔ E₁.inflations ≤ E₂.inflations :=
  le_iff_isInflation

/-- Refinement `E₁ ≤ E₂` is equivalent to inclusion of deflation classes. -/
theorem le_iff_deflations_le {E₁ E₂ : TauCeti.ExactStructure C} :
    E₁ ≤ E₂ ↔ E₁.deflations ≤ E₂.deflations :=
  le_iff_isDeflation

/-- Enlarging an exact structure enlarges its class of admissible morphisms. -/
theorem admissibles_mono {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂) :
    E₁.admissibles ≤ E₂.admissibles := fun _ _ f hf ↦ by
  obtain ⟨I, p, i, hp, hi, rfl⟩ := (E₁.isAdmissible_iff f).mp hf
  exact E₂.isAdmissible_comp (le_iff_isDeflation.mp h _ hp)
    (le_iff_isInflation.mp h _ hi)

scoped[PaperLib.CategoryTheory.Exact] attribute [gcongr]
  PaperLib.CategoryTheory.Exact.ExactStructure.admissibles_mono

/-- Enlarging an exact structure shrinks its class of relatively projective objects. -/
theorem isProjective_anti {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂) :
    E₂.isProjective ≤ E₁.isProjective := fun _ hQ ↦ by
  rw [TauCeti.ExactStructure.isProjective_iff] at hQ ⊢
  exact fun _ _ _ hp f ↦ hQ (le_iff_isDeflation.mp h _ hp) f

/-- Enlarging an exact structure shrinks its class of relatively injective objects. -/
theorem isInjective_anti {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂) :
    E₂.isInjective ≤ E₁.isInjective := fun _ hI ↦ by
  rw [TauCeti.ExactStructure.isInjective_iff] at hI ⊢
  exact fun _ _ _ hi f ↦ hI (le_iff_isInflation.mp h _ hi) f

/-- `E` equals `TauCeti.ExactStructure.split C` iff every `E`-conflation admits a splitting. -/
theorem eq_split_iff_forall_splitting (E : TauCeti.ExactStructure C) :
    E = TauCeti.ExactStructure.split C ↔
      ∀ ⦃S : ShortComplex C⦄, E.Conflation S → Nonempty S.Splitting :=
  ⟨fun h S hS ↦ (TauCeti.ExactStructure.split_conflation S).mp (h ▸ hS),
    fun h ↦ le_antisymm (fun S hS ↦ (TauCeti.ExactStructure.split_conflation S).mpr (h hS))
      (split_le E)⟩

/-- `E` equals `TauCeti.ExactStructure.split C` iff every object of `C` is `E`-projective. -/
theorem eq_split_iff_forall_isProjective (E : TauCeti.ExactStructure C) :
    E = TauCeti.ExactStructure.split C ↔ ∀ X : C, E.isProjective X := by
  rw [eq_split_iff_forall_splitting]
  refine ⟨fun h X ↦ ?_, fun h S hS ↦ ⟨E.splittingOfProjective hS (h S.X₃)⟩⟩
  rw [TauCeti.ExactStructure.isProjective_iff]
  intro Y Z p hp f
  obtain ⟨W, i, zero, hS⟩ := (TauCeti.ConflationClass.isDeflation_iff E.toConflationClass p).mp hp
  obtain ⟨s⟩ := h hS
  exact ⟨f ≫ s.s, by
    rw [Category.assoc]; simpa only [Category.comp_id] using congrArg (f ≫ ·) s.s_g⟩

/-- `E` equals `TauCeti.ExactStructure.split C` iff every object of `C` is `E`-injective. -/
theorem eq_split_iff_forall_isInjective (E : TauCeti.ExactStructure C) :
    E = TauCeti.ExactStructure.split C ↔ ∀ X : C, E.isInjective X := by
  rw [eq_split_iff_forall_splitting]
  refine ⟨fun h X ↦ ?_, fun h S hS ↦ ⟨E.splittingOfInjective hS (h S.X₁)⟩⟩
  rw [TauCeti.ExactStructure.isInjective_iff]
  intro Y Z i hi f
  obtain ⟨W, p, zero, hS⟩ := (TauCeti.ConflationClass.isInflation_iff E.toConflationClass i).mp hi
  obtain ⟨s⟩ := h hS
  exact ⟨s.r ≫ f, by
    rw [← Category.assoc]; simpa only [Category.id_comp] using congrArg (· ≫ f) s.f_r⟩

/-- `E` equals `TauCeti.ExactStructure.split C` iff `E.Ext1 Z X` is a subsingleton for all
`X, Z : C`. -/
theorem eq_split_iff_forall_subsingleton_ext1 (E : TauCeti.ExactStructure C) :
    E = TauCeti.ExactStructure.split C ↔ ∀ X Z : C, Subsingleton (E.Ext1 Z X) := by
  refine ⟨fun h X Z ↦ by subst h; infer_instance, fun h ↦ (eq_split_iff_forall_splitting E).mpr ?_⟩
  intro S hS
  let e : E.Extension S.X₃ S.X₁ := ⟨S.X₂, S.f, S.g, S.zero, hS⟩
  have hsplit : IsSplitEpi S.g :=
    (TauCeti.ExactStructure.Ext1.mk_eq_zero_iff_isSplitEpi e).mp
      (@Subsingleton.elim _ (h S.X₁ S.X₃) _ _)
  exact ⟨(E.isKernelCokernelPair S hS).splittingOfSection (section_ S.g) (IsSplitEpi.id S.g)⟩

/-- **Five-way characterization of the split exact structure**: equality with `split C`, splitting
of every conflation, projectivity of all objects, injectivity of all objects, and triviality of all
Yoneda `Ext¹` pointed sets. -/
theorem eq_split_tfae (E : TauCeti.ExactStructure C) :
    List.TFAE [E = TauCeti.ExactStructure.split C,
      ∀ ⦃S : ShortComplex C⦄, E.Conflation S → Nonempty S.Splitting, ∀ X : C, E.isProjective X,
      ∀ X : C, E.isInjective X, ∀ X Z : C, Subsingleton (E.Ext1 Z X)] := by
  tfae_have 1 ↔ 2 := eq_split_iff_forall_splitting E
  tfae_have 1 ↔ 3 := eq_split_iff_forall_isProjective E
  tfae_have 1 ↔ 4 := eq_split_iff_forall_isInjective E
  tfae_have 1 ↔ 5 := eq_split_iff_forall_subsingleton_ext1 E
  tfae_finish

/-- Five-way characterization of `E = ⊥` in the poset of Quillen exact structures. -/
theorem eq_bot_tfae (E : TauCeti.ExactStructure C) :
    List.TFAE [E = ⊥, ∀ ⦃S : ShortComplex C⦄, E.Conflation S → Nonempty S.Splitting,
      ∀ X : C, E.isProjective X, ∀ X : C, E.isInjective X,
      ∀ X Z : C, Subsingleton (E.Ext1 Z X)] :=
  bot_eq_split (C := C) ▸ eq_split_tfae E

end Additive

end ExactStructure

namespace ExactK0

open scoped PaperLib.CategoryTheory.Exact

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  [EssentiallySmall.{w} C]

/-- Canonical comparison homomorphism `ExactK0 E₁ →+ ExactK0 E₂` induced by `E₁ ≤ E₂`. -/
noncomputable def ofExactLE {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂) :
    TauCeti.ExactK0 E₁ →+ TauCeti.ExactK0 E₂ :=
  TauCeti.ExactK0.ofLE fun _ hS ↦ h _ hS

/-- Definitional unfolding of `ExactK0.ofExactLE`. -/
theorem ofExactLE_def {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂) :
    ofExactLE h = TauCeti.ExactK0.ofLE fun _ hS ↦ h _ hS := by rfl

/-- Action of `ExactK0.ofExactLE` on the class `[X]` of an object `X : C`. -/
@[simp, grind =]
theorem ofExactLE_of {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂) (X : C) :
    ofExactLE h (TauCeti.ExactK0.of X) = (TauCeti.ExactK0.of X : TauCeti.ExactK0 E₂) :=
  TauCeti.ExactK0.ofLE_of _ X

/-- The comparison homomorphism `ExactK0 E₁ →+ ExactK0 E₂` induced by `E₁ ≤ E₂` is surjective. -/
theorem ofExactLE_surjective {E₁ E₂ : TauCeti.ExactStructure C} (h : E₁ ≤ E₂) :
    Function.Surjective (ofExactLE h) :=
  TauCeti.ExactK0.ofLE_surjective _

/-- `ExactK0.ofExactLE` for reflexivity is the identity homomorphism. -/
@[simp]
theorem ofExactLE_refl (E : TauCeti.ExactStructure C) :
    ofExactLE (le_refl E) = AddMonoidHom.id (TauCeti.ExactK0 E) :=
  TauCeti.ExactK0.ofLE_refl

/-- Functorial composition law for `ExactK0.ofExactLE`. -/
theorem ofExactLE_comp {E₁ E₂ E₃ : TauCeti.ExactStructure C} (h₁₂ : E₁ ≤ E₂) (h₂₃ : E₂ ≤ E₃) :
    (ofExactLE h₂₃).comp (ofExactLE h₁₂) = ofExactLE (h₁₂.trans h₂₃) :=
  TauCeti.ExactK0.ofLE_comp _ _

end ExactK0

/-! ### Bounded arbitrary intersections, binary meets, and principal-ideal complete lattices -/

namespace ExactStructure

open scoped PaperLib.CategoryTheory.Exact

section InfFamily

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- **Bounded intersection of a family of Quillen exact structures.** Given a base exact structure
`E₀` and an arbitrary family `F : ι → ExactStructure C`, `infFamily E₀ F` consists of short
complexes that are conflations in `E₀` and in every `F i`. -/
noncomputable def infFamily (E₀ : TauCeti.ExactStructure C) {ι : Sort*}
    (F : ι → TauCeti.ExactStructure C) : TauCeti.ExactStructure C :=
  iInfOfNonempty (Option.elim' E₀ (fun i : PLift ι ↦ F i.down))

/-- Definitional unfolding of `ExactStructure.infFamily`. -/
theorem infFamily_def (E₀ : TauCeti.ExactStructure C) {ι : Sort*}
    (F : ι → TauCeti.ExactStructure C) :
    infFamily E₀ F = iInfOfNonempty (Option.elim' E₀ (fun i : PLift ι ↦ F i.down)) := by
  rfl

/-- Characterization of conflations in the bounded family intersection `infFamily E₀ F`. -/
@[grind =]
theorem infFamily_conflation_iff (E₀ : TauCeti.ExactStructure C) {ι : Sort*}
    (F : ι → TauCeti.ExactStructure C) (S : ShortComplex C) :
    (infFamily E₀ F).Conflation S ↔ E₀.Conflation S ∧ ∀ i, (F i).Conflation S := by
  rw [infFamily_def, iInfOfNonempty_conflation_iff, Option.forall]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ h ⟨i⟩, fun h ⟨i⟩ ↦ h i⟩

/-- Characterization of inflations in the bounded family intersection `infFamily E₀ F`. -/
@[grind =]
theorem infFamily_isInflation_iff (E₀ : TauCeti.ExactStructure C) {ι : Sort*}
    (F : ι → TauCeti.ExactStructure C) {X Y : C} (f : X ⟶ Y) :
    (infFamily E₀ F).IsInflation f ↔ E₀.IsInflation f ∧ ∀ i, (F i).IsInflation f := by
  rw [infFamily_def, iInfOfNonempty_isInflation_iff, Option.forall]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ h ⟨i⟩, fun h ⟨i⟩ ↦ h i⟩

/-- Characterization of deflations in the bounded family intersection `infFamily E₀ F`. -/
@[grind =]
theorem infFamily_isDeflation_iff (E₀ : TauCeti.ExactStructure C) {ι : Sort*}
    (F : ι → TauCeti.ExactStructure C) {Y Z : C} (p : Y ⟶ Z) :
    (infFamily E₀ F).IsDeflation p ↔ E₀.IsDeflation p ∧ ∀ i, (F i).IsDeflation p := by
  rw [infFamily_def, iInfOfNonempty_isDeflation_iff, Option.forall]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ h ⟨i⟩, fun h ⟨i⟩ ↦ h i⟩

/-- `infFamily E₀ F` refines the ambient exact structure `E₀`. -/
theorem infFamily_le_base (E₀ : TauCeti.ExactStructure C) {ι : Sort*}
    (F : ι → TauCeti.ExactStructure C) : infFamily E₀ F ≤ E₀ :=
  infFamily_def E₀ F ▸ iInfOfNonempty_le (Option.elim' E₀ (fun i : PLift ι ↦ F i.down)) none

/-- `infFamily E₀ F` refines every member `F i` of the family. -/
theorem infFamily_le (E₀ : TauCeti.ExactStructure C) {ι : Sort*}
    (F : ι → TauCeti.ExactStructure C) (i : ι) : infFamily E₀ F ≤ F i :=
  infFamily_def E₀ F ▸
    iInfOfNonempty_le (Option.elim' E₀ (fun j : PLift ι ↦ F j.down)) (some ⟨i⟩)

/-- Universal greatest-lower-bound property of `infFamily E₀ F`. -/
@[grind =]
theorem le_infFamily_iff {E E₀ : TauCeti.ExactStructure C} {ι : Sort*}
    {F : ι → TauCeti.ExactStructure C} : E ≤ infFamily E₀ F ↔ E ≤ E₀ ∧ ∀ i, E ≤ F i := by
  rw [infFamily_def, le_iInfOfNonempty_iff, Option.forall]
  exact and_congr_right fun _ ↦ ⟨fun h i ↦ h ⟨i⟩, fun h ⟨i⟩ ↦ h i⟩

/-- Inflations of the binary meet `E₁ ⊓ E₂` are the intersection of the inflation classes. -/
theorem inf_inflations (E₁ E₂ : TauCeti.ExactStructure C) :
    (E₁ ⊓ E₂).inflations = E₁.inflations ⊓ E₂.inflations := by
  ext X Y i
  exact inf_isInflation_iff E₁ E₂ i

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.inf_inflations

/-- Deflations of the binary meet `E₁ ⊓ E₂` are the intersection of the deflation classes. -/
theorem inf_deflations (E₁ E₂ : TauCeti.ExactStructure C) :
    (E₁ ⊓ E₂).deflations = E₁.deflations ⊓ E₂.deflations := by
  ext Y Z p
  exact inf_isDeflation_iff E₁ E₂ p

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.inf_deflations

/-- Infima on the principal ideal `Set.Iic E₀` of exact structures bounded above by `E₀`. -/
@[expose, instance_reducible]
noncomputable def instInfSetIic (E₀ : TauCeti.ExactStructure C) : InfSet (Set.Iic E₀) where
  sInf s := ⟨infFamily E₀ (fun E : s ↦ E.1.1), infFamily_le_base E₀ _⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [instance]
  PaperLib.CategoryTheory.Exact.ExactStructure.instInfSetIic

/-- Underlying exact structure of `sInf s` in `Set.Iic E₀`. -/
theorem iic_sInf_coe (E₀ : TauCeti.ExactStructure C) (s : Set (Set.Iic E₀)) :
    ((sInf s : Set.Iic E₀) : TauCeti.ExactStructure C) = infFamily E₀ (fun E : s ↦ E.1.1) := rfl

/-- Characterization of conflations for `sInf s` in the principal ideal `Set.Iic E₀`. -/
theorem iic_sInf_conflation_iff (E₀ : TauCeti.ExactStructure C) (s : Set (Set.Iic E₀))
    (S : ShortComplex C) :
    ((sInf s : Set.Iic E₀) : TauCeti.ExactStructure C).Conflation S ↔
      E₀.Conflation S ∧ ∀ E ∈ s, (E : TauCeti.ExactStructure C).Conflation S := by
  rw [iic_sInf_coe, infFamily_conflation_iff]
  exact ⟨fun ⟨h₀, hs⟩ ↦ ⟨h₀, fun E hE ↦ hs ⟨E, hE⟩⟩,
    fun ⟨h₀, hs⟩ ↦ ⟨h₀, fun ⟨E, hE⟩ ↦ hs E hE⟩⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [grind =]
  PaperLib.CategoryTheory.Exact.ExactStructure.iic_sInf_conflation_iff

/-- Every subset of `Set.Iic E₀` has greatest lower bound `sInf s`. -/
theorem isGLB_sInf_iic (E₀ : TauCeti.ExactStructure C) (s : Set (Set.Iic E₀)) :
    IsGLB s (sInf s) :=
  ⟨fun E hE ↦ Subtype.mk_le_mk.mpr (infFamily_le E₀ (fun F : s ↦ F.1.1) ⟨E, hE⟩),
    fun E hE ↦ Subtype.mk_le_mk.mpr (le_infFamily_iff.mpr ⟨E.2, fun F ↦ hE F.2⟩)⟩

/-- For every ambient Quillen exact structure `E₀`, the principal ideal `Set.Iic E₀` is a complete
lattice with bottom `ExactStructure.split C` and top `E₀`. -/
@[expose, instance_reducible]
noncomputable def instCompleteLatticeIic (E₀ : TauCeti.ExactStructure C) :
    CompleteLattice (Set.Iic E₀) where
  __ := (inferInstance : SemilatticeInf (Set.Iic E₀))
  __ := (inferInstance : BoundedOrder (Set.Iic E₀))
  __ := completeLatticeOfInf (Set.Iic E₀) (isGLB_sInf_iic E₀)

scoped[PaperLib.CategoryTheory.Exact] attribute [instance]
  PaperLib.CategoryTheory.Exact.ExactStructure.instCompleteLatticeIic

end InfFamily

/-! ### Complete lattice of exact structures on an abelian category -/

section AbelianLattice

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- The opposite of the canonical abelian exact structure on `C` is
`TauCeti.ExactStructure.abelian Cᵒᵖ`. -/
theorem op_abelian :
    (TauCeti.ExactStructure.abelian C).op = TauCeti.ExactStructure.abelian Cᵒᵖ := by
  ext S
  rw [TauCeti.ExactStructure.op_conflation, TauCeti.ExactStructure.abelian_conflation_unop_iff]

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.op_abelian

/-- On an abelian category, `sInf s` agrees with the bounded intersection below `abelian C`. -/
theorem sInf_def (s : Set (TauCeti.ExactStructure C)) :
    sInf s = infFamily (TauCeti.ExactStructure.abelian C) (fun E : s ↦ E.1) := by
  ext S
  simp [sInf_conflation_iff, infFamily_conflation_iff, Subtype.forall]

/-- On an abelian category, `sInf ∅ = TauCeti.ExactStructure.abelian C`. -/
theorem sInf_empty_eq_abelian :
    sInf (∅ : Set (TauCeti.ExactStructure C)) = TauCeti.ExactStructure.abelian C :=
  sInf_empty.trans top_eq_abelian

/-- On a nonempty family `s` of exact structures on an abelian category, `(sInf s).Conflation S`
holds if and only if `E.Conflation S` holds for every `E ∈ s`. -/
theorem sInf_conflation_iff_of_nonempty {s : Set (TauCeti.ExactStructure C)} (hs : s.Nonempty)
    (S : ShortComplex C) : (sInf s).Conflation S ↔ ∀ E ∈ s, E.Conflation S := by
  rw [sInf_conflation_iff]
  obtain ⟨E₀, hE₀⟩ := hs
  exact ⟨fun h ↦ h.2,
    fun h ↦ ⟨(TauCeti.ExactStructure.abelian_conflation S).mp
      (le_abelian E₀ S (h E₀ hE₀)), h⟩⟩

end AbelianLattice

/-! ### Auslander–Solberg relative exact structures and antitone Galois connections -/

section RelativeExact

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

/-- Taking the empty test class leaves the ambient exact structure unchanged. -/
theorem projectivePure_bot (E : TauCeti.ExactStructure C) : projectivePure E ⊥ = E := by
  ext S
  simp [projectivePure_conflation_iff]

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.projectivePure_bot

/-- Taking the empty test class leaves the ambient exact structure unchanged (injective dual). -/
theorem injectivePure_bot (E : TauCeti.ExactStructure C) : injectivePure E ⊥ = E := by
  ext S
  simp [injectivePure_conflation_iff]

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.injectivePure_bot

/-- Taking all objects as test class recovers `TauCeti.ExactStructure.split C`. -/
theorem projectivePure_top (E : TauCeti.ExactStructure C) :
    projectivePure E ⊤ = TauCeti.ExactStructure.split C :=
  (eq_split_iff_forall_splitting _).mpr fun S hS ↦ by
    obtain ⟨hE, hlift⟩ := (projectivePure_conflation_iff E ⊤ S).mp hS
    obtain ⟨s, hs⟩ := hlift (Q := S.X₃) trivial (𝟙 S.X₃)
    exact ⟨(E.isKernelCokernelPair S hE).splittingOfSection s hs⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.projectivePure_top

/-- Taking all objects as test class recovers `TauCeti.ExactStructure.split C`
(injective dual). -/
theorem injectivePure_top (E : TauCeti.ExactStructure C) :
    injectivePure E ⊤ = TauCeti.ExactStructure.split C := by
  apply opOrderIso.injective
  simp only [opOrderIso_apply, op_injectivePure, op_split]
  have htop : (⊤ : ObjectProperty C).op = ⊤ := rfl
  rw [htop, projectivePure_top]

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.injectivePure_top

/-- `projectivePure E P` is antitone in the test object property `P`. -/
theorem projectivePure_anti (E : TauCeti.ExactStructure C) {P₁ P₂ : ObjectProperty C}
    (hP : P₁ ≤ P₂) : projectivePure E P₂ ≤ projectivePure E P₁ := fun S hS ↦ by
  obtain ⟨hE, hlift⟩ := (projectivePure_conflation_iff E P₂ S).mp hS
  exact (projectivePure_conflation_iff E P₁ S).mpr ⟨hE, fun _ hQ f ↦ hlift (hP _ hQ) f⟩

/-- `injectivePure E I` is antitone in the test object property `I`. -/
theorem injectivePure_anti (E : TauCeti.ExactStructure C) {I₁ I₂ : ObjectProperty C}
    (hI : I₁ ≤ I₂) : injectivePure E I₂ ≤ injectivePure E I₁ := fun S hS ↦ by
  obtain ⟨hE, hext⟩ := (injectivePure_conflation_iff E I₂ S).mp hS
  exact (injectivePure_conflation_iff E I₁ S).mpr ⟨hE, fun _ hJ f ↦ hext (hI _ hJ) f⟩

/-- `projectivePure E P` is monotone in the ambient exact structure `E`. -/
theorem projectivePure_mono {E₁ E₂ : TauCeti.ExactStructure C} (hE : E₁ ≤ E₂)
    (P : ObjectProperty C) : projectivePure E₁ P ≤ projectivePure E₂ P := fun S hS ↦ by
  obtain ⟨h₁, hlift⟩ := (projectivePure_conflation_iff E₁ P S).mp hS
  exact (projectivePure_conflation_iff E₂ P S).mpr ⟨hE S h₁, hlift⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [gcongr]
  PaperLib.CategoryTheory.Exact.ExactStructure.projectivePure_mono

/-- `injectivePure E I` is monotone in the ambient exact structure `E`. -/
theorem injectivePure_mono {E₁ E₂ : TauCeti.ExactStructure C} (hE : E₁ ≤ E₂)
    (I : ObjectProperty C) : injectivePure E₁ I ≤ injectivePure E₂ I := fun S hS ↦ by
  obtain ⟨h₁, hext⟩ := (injectivePure_conflation_iff E₁ I S).mp hS
  exact (injectivePure_conflation_iff E₂ I S).mpr ⟨hE S h₁, hext⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [gcongr]
  PaperLib.CategoryTheory.Exact.ExactStructure.injectivePure_mono

/-- Every object satisfying `P` is relatively projective for `projectivePure E P`. -/
theorem le_isProjective_projectivePure (E : TauCeti.ExactStructure C) (P : ObjectProperty C) :
    P ≤ (projectivePure E P).isProjective :=
  fun _ hQ ↦ isProjective_projectivePure E P hQ

/-- Every object satisfying `I` is relatively injective for `injectivePure E I`. -/
theorem le_isInjective_injectivePure (E : TauCeti.ExactStructure C) (I : ObjectProperty C) :
    I ≤ (injectivePure E I).isInjective :=
  fun _ hJ ↦ isInjective_injectivePure E I hJ

/-- **Antitone Galois connection** between `ObjectProperty C` and `(Set.Iic E)ᵒᵈ` via
`P ↦ projectivePure E P` and `E' ↦ E'.isProjective`. -/
theorem galoisConnection_projectivePure_iic (E : TauCeti.ExactStructure C) :
    GaloisConnection
      (fun P : ObjectProperty C ↦ OrderDual.toDual
        (⟨projectivePure E P, projectivePure_le E P⟩ : Set.Iic E))
      (fun E' : (Set.Iic E)ᵒᵈ ↦ (OrderDual.ofDual E').1.isProjective) := fun _ E' ↦ by
  rw [OrderDual.toDual_le, ← Subtype.coe_le_coe]
  exact le_projectivePure_iff (OrderDual.ofDual E').2

/-- **Antitone Galois connection** between `ObjectProperty C` and `(Set.Iic E)ᵒᵈ` via
`I ↦ injectivePure E I` and `E' ↦ E'.isInjective`. -/
theorem galoisConnection_injectivePure_iic (E : TauCeti.ExactStructure C) :
    GaloisConnection
      (fun I : ObjectProperty C ↦ OrderDual.toDual
        (⟨injectivePure E I, injectivePure_le E I⟩ : Set.Iic E))
      (fun E' : (Set.Iic E)ᵒᵈ ↦ (OrderDual.ofDual E').1.isInjective) := fun _ E' ↦ by
  rw [OrderDual.toDual_le, ← Subtype.coe_le_coe]
  exact le_injectivePure_iff (OrderDual.ofDual E').2

end RelativeExact

section AbelianRelativeGalois

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Refinement below `projectivePure (TauCeti.ExactStructure.abelian C) P` holds iff
`P ≤ E'.isProjective`. -/
theorem le_abelian_projectivePure_iff (E' : TauCeti.ExactStructure C) (P : ObjectProperty C) :
    E' ≤ projectivePure (TauCeti.ExactStructure.abelian C) P ↔ P ≤ E'.isProjective :=
  le_projectivePure_iff (le_abelian E')

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.le_abelian_projectivePure_iff

/-- Refinement below `injectivePure (TauCeti.ExactStructure.abelian C) I` holds iff
`I ≤ E'.isInjective`. -/
theorem le_abelian_injectivePure_iff (E' : TauCeti.ExactStructure C) (I : ObjectProperty C) :
    E' ≤ injectivePure (TauCeti.ExactStructure.abelian C) I ↔ I ≤ E'.isInjective :=
  le_injectivePure_iff (le_abelian E')

scoped[PaperLib.CategoryTheory.Exact] attribute [simp]
  PaperLib.CategoryTheory.Exact.ExactStructure.le_abelian_injectivePure_iff

/-- **Global antitone Galois connection** on an abelian category `C` between `ObjectProperty C`
and `(ExactStructure C)ᵒᵈ` via `P ↦ projectivePure (ExactStructure.abelian C) P` and
`E' ↦ E'.isProjective`. -/
theorem galoisConnection_abelian_projectivePure :
    GaloisConnection
      (fun P : ObjectProperty C ↦
        OrderDual.toDual (projectivePure (TauCeti.ExactStructure.abelian C) P))
      (fun E' : (TauCeti.ExactStructure C)ᵒᵈ ↦ (OrderDual.ofDual E').isProjective) :=
  fun P E' ↦ by
    simpa only [OrderDual.toDual_le] using le_abelian_projectivePure_iff (OrderDual.ofDual E') P

/-- **Global antitone Galois connection** on an abelian category `C` between `ObjectProperty C`
and `(ExactStructure C)ᵒᵈ` via `I ↦ injectivePure (ExactStructure.abelian C) I` and
`E' ↦ E'.isInjective`. -/
theorem galoisConnection_abelian_injectivePure :
    GaloisConnection
      (fun I : ObjectProperty C ↦
        OrderDual.toDual (injectivePure (TauCeti.ExactStructure.abelian C) I))
      (fun E' : (TauCeti.ExactStructure C)ᵒᵈ ↦ (OrderDual.ofDual E').isInjective) :=
  fun I E' ↦ by
    simpa only [OrderDual.toDual_le] using le_abelian_injectivePure_iff (OrderDual.ofDual E') I

end AbelianRelativeGalois

end ExactStructure

/-! ### Strict three-tier chain of exact structures on `ModuleCat.{0} ℤ` -/

namespace ModuleCat

/-- `ModuleCat.{0} ℤ` is nontrivial: `PUnit` and `ℤ` are non-equal bundled `ℤ`-modules. -/
theorem instNontrivialInt : Nontrivial (_root_.ModuleCat.{0} ℤ) :=
  ⟨⟨_root_.ModuleCat.of ℤ PUnit, _root_.ModuleCat.of ℤ ℤ, fun h ↦ not_subsingleton ℤ
    ((Equiv.subsingleton_congr (Iso.toLinearEquiv (eqToIso h)).toEquiv).mp inferInstance)⟩⟩

scoped[PaperLib.CategoryTheory.Exact] attribute [instance]
  PaperLib.CategoryTheory.Exact.ModuleCat.instNontrivialInt

end ModuleCat

namespace ExactStructure

open scoped PaperLib.CategoryTheory.Exact

private def mulIntHom (n : ℕ) : _root_.ModuleCat.of ℤ ℤ ⟶ _root_.ModuleCat.of ℤ ℤ :=
  _root_.ModuleCat.ofHom (LinearMap.lsmul ℤ ℤ (n : ℤ))

private def modIntHom (n : ℕ) : _root_.ModuleCat.of ℤ ℤ ⟶ _root_.ModuleCat.of ℤ (ZMod n) :=
  _root_.ModuleCat.ofHom (Int.castAddHom (ZMod n)).toIntLinearMap

private abbrev mulIntShortComplex (n : ℕ) : ShortComplex (_root_.ModuleCat.{0} ℤ) :=
  ShortComplex.mk (mulIntHom n) (modIntHom n)
    (by ext; simp [mulIntHom, modIntHom, Int.cast_natCast])

private theorem mulIntShortComplex_isKernelCokernelPair (n : ℕ) [NeZero n] :
    TauCeti.IsKernelCokernelPair (mulIntShortComplex n) := by
  have hexact : Function.Exact (mulIntHom n).hom (modIntHom n).hom := fun x ↦ by
    change (Int.castAddHom (ZMod n)).toIntLinearMap x = 0 ↔
      ∃ y : ℤ, LinearMap.lsmul ℤ ℤ (n : ℤ) y = x
    simp only [AddMonoidHom.coe_toIntLinearMap, Int.coe_castAddHom,
      ZMod.intCast_zmod_eq_zero_iff_dvd, LinearMap.lsmul_apply, smul_eq_mul]
    exact ⟨fun ⟨d, hd⟩ ↦ ⟨d, hd.symm⟩, fun ⟨d, hd⟩ ↦ ⟨d, hd.symm⟩⟩
  have hinj : Function.Injective (mulIntHom n).hom :=
    fun _ _ (hab : (n : ℤ) * _ = (n : ℤ) * _) ↦
      mul_left_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne n)) hab
  have hsurj : Function.Surjective (modIntHom n).hom := fun (z : ZMod n) ↦
    ⟨(z.val : ℤ), by simp [modIntHom]⟩
  exact ⟨⟨_root_.ModuleCat.isLimitKernelFork (mulIntHom n) (modIntHom n) hexact hinj⟩,
    ⟨_root_.ModuleCat.isColimitCokernelCofork (mulIntHom n) (modIntHom n) hexact hsurj⟩⟩

private theorem abelian_conflation_mulIntShortComplex (n : ℕ) [NeZero n] :
    (TauCeti.ExactStructure.abelian (_root_.ModuleCat.{0} ℤ)).Conflation
      (mulIntShortComplex n) :=
  (TauCeti.ExactStructure.abelian_conflation_iff_isKernelCokernelPair _).mpr
    (mulIntShortComplex_isKernelCokernelPair n)

private theorem not_exists_lift_modIntHom (n : ℕ) (hn : 1 < n) :
    ¬ ∃ g : _root_.ModuleCat.of ℤ (ZMod n) ⟶ _root_.ModuleCat.of ℤ ℤ,
        g ≫ modIntHom n = 𝟙 (_root_.ModuleCat.of ℤ (ZMod n)) := by
  rintro ⟨g, hg⟩
  have hn1 : n • (1 : ZMod n) = 0 := by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have h0 : (n : ℤ) * (g.hom (1 : ZMod n) : ℤ) = 0 := by
    rw [← nsmul_eq_mul]
    exact (map_nsmul g.hom n (1 : ZMod n)).symm.trans (by rw [hn1, map_zero])
  have hg1 : g.hom (1 : ZMod n) = 0 := (mul_eq_zero.mp h0).resolve_left (by omega)
  have hgg : (modIntHom n).hom (g.hom (1 : ZMod n)) = (1 : ZMod n) :=
    LinearMap.congr_fun (congrArg _root_.ModuleCat.Hom.hom hg) (1 : ZMod n)
  rw [hg1, map_zero] at hgg
  have : Fact (1 < n) := ⟨hn⟩
  exact zero_ne_one hgg

private theorem not_splitting_mulIntShortComplex (n : ℕ) (hn : 1 < n) :
    ¬ Nonempty (mulIntShortComplex n).Splitting :=
  fun ⟨s⟩ ↦ not_exists_lift_modIntHom n hn ⟨s.s, s.s_g⟩

private theorem zmod2_hom_zmod3_eq_zero {Q : _root_.ModuleCat.{0} ℤ}
    (e : Q ≅ _root_.ModuleCat.of ℤ (ZMod 2)) (f : Q ⟶ _root_.ModuleCat.of ℤ (ZMod 3)) :
    f = 0 := by
  ext x
  have h2z : ∀ z : ZMod 2, z + z = 0 := by decide
  have h2x : x + x = 0 := e.toLinearEquiv.injective (by
    rw [map_add, map_zero]; exact h2z (e.toLinearEquiv x))
  have h2f : f.hom x + f.hom x = 0 := by rw [← map_add, h2x, map_zero]
  have h3z : ∀ y : ZMod 3, y + y + y = 0 := by decide
  have h3f : f.hom x + f.hom x + f.hom x = 0 := h3z (f.hom x)
  rw [h2f, zero_add] at h3f
  exact h3f

/-- The isomorphism-closed object property on `ModuleCat.{0} ℤ` consisting of `ℤ`-modules
isomorphic to `ℤ/2ℤ`. -/
def zmodTwoObjectProperty : ObjectProperty (_root_.ModuleCat.{0} ℤ) :=
  fun M ↦ Nonempty (M ≅ _root_.ModuleCat.of ℤ (ZMod 2))

/-- Characterization of membership in `ExactStructure.zmodTwoObjectProperty`. -/
@[simp, grind =]
theorem zmodTwoObjectProperty_iff (M : _root_.ModuleCat.{0} ℤ) :
    zmodTwoObjectProperty M ↔ Nonempty (M ≅ _root_.ModuleCat.of ℤ (ZMod 2)) := Iff.rfl

/-- **First strict inclusion on `ModuleCat.{0} ℤ`**: the split exact structure is strictly coarser
than the `ℤ/2ℤ`-projectively pure exact structure, witnessed by `0 → ℤ →[·3] ℤ → ℤ/3ℤ → 0`. -/
theorem split_lt_projectivePure_zmodTwo :
    TauCeti.ExactStructure.split (_root_.ModuleCat.{0} ℤ) <
      projectivePure (TauCeti.ExactStructure.abelian (_root_.ModuleCat.{0} ℤ))
        zmodTwoObjectProperty := by
  refine lt_of_le_of_ne (split_le _) fun heq ↦ ?_
  have hmem : (projectivePure (TauCeti.ExactStructure.abelian (_root_.ModuleCat.{0} ℤ))
      zmodTwoObjectProperty).Conflation (mulIntShortComplex 3) :=
    (projectivePure_conflation_iff _ _ _).mpr
      ⟨abelian_conflation_mulIntShortComplex 3,
        fun _ ⟨e⟩ f ↦ ⟨0, by rw [zero_comp, zmod2_hom_zmod3_eq_zero e f]⟩⟩
  rw [← heq, TauCeti.ExactStructure.split_conflation] at hmem
  exact not_splitting_mulIntShortComplex 3 (by decide) hmem

/-- **Second strict inclusion on `ModuleCat.{0} ℤ`**: the `ℤ/2ℤ`-projectively pure exact
structure is strictly coarser than the canonical abelian exact structure, witnessed by
`0 → ℤ →[·2] ℤ → ℤ/2ℤ → 0`. -/
theorem projectivePure_zmodTwo_lt_abelian :
    projectivePure (TauCeti.ExactStructure.abelian (_root_.ModuleCat.{0} ℤ))
        zmodTwoObjectProperty <
      TauCeti.ExactStructure.abelian (_root_.ModuleCat.{0} ℤ) := by
  refine lt_of_le_of_ne (projectivePure_le _ _) fun heq ↦ ?_
  have hmem : (projectivePure (TauCeti.ExactStructure.abelian (_root_.ModuleCat.{0} ℤ))
      zmodTwoObjectProperty).Conflation (mulIntShortComplex 2) := by
    rw [heq]; exact abelian_conflation_mulIntShortComplex 2
  obtain ⟨g, hg⟩ := ((projectivePure_conflation_iff _ _ _).mp hmem).2
    ⟨Iso.refl (_root_.ModuleCat.of ℤ (ZMod 2))⟩ (𝟙 (_root_.ModuleCat.of ℤ (ZMod 2)))
  exact not_exists_lift_modIntHom 2 (by decide) ⟨g, hg⟩

/-- Positive non-vacuity witness for strict refinement of Quillen exact structures on
`ModuleCat.{0} ℤ`. -/
theorem exists_lt_moduleInt :
    ∃ E₁ E₂ : TauCeti.ExactStructure (_root_.ModuleCat.{0} ℤ), E₁ < E₂ :=
  ⟨_, _, split_lt_projectivePure_zmodTwo⟩

/-- Negative witness showing refinement on `ExactStructure (ModuleCat.{0} ℤ)` is non-trivial. -/
theorem exists_not_le_moduleInt :
    ∃ E₁ E₂ : TauCeti.ExactStructure (_root_.ModuleCat.{0} ℤ), ¬ E₁ ≤ E₂ :=
  ⟨_, _, not_le_of_gt projectivePure_zmodTwo_lt_abelian⟩

end ExactStructure

end PaperLib.CategoryTheory.Exact
