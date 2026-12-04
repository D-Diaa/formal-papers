module

public import PaperLib.CategoryTheory.Triangulated.GradedLinearShift
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.ObjectProperty.Shift
public import Mathlib.CategoryTheory.Preadditive.SingleObj
public import Mathlib.CategoryTheory.Shift.Quotient
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.Algebra.Homology.HomotopyCategory.Bounded.Basic
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Additive
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.FactorThrough
public import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Mat

import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.LinearAlgebra.Basis.Basic

/-!
# Object-Adapted Cellular Categories and Mixed Derived Categories

Building on the poset order topology and graded linear shift hulls in
`PaperLib.CategoryTheory.Triangulated.GradedLinearShift`, this module develops the foundational
definitions and basic API for object-adapted cellular categories (OACCs) over a `ℤ`-graded
commutative ring and their associated locally closed quotient categories and mixed derived
categories:

1. **Object-adapted cellular categories**:
   `ObjectAdaptedCellularCategory` bundles the stratum poset `Λ`, reduced objects `reducedObj`,
   evaluation `eval`, contravariant `R`-linear involution `dual`, finite light-leaf index sets
   `E` and `EBar`, homogeneous light leaves `ll` and dual light leaves `llBar`, double leaves
   `doubleLeaf`, and the four cellular axioms (double-leaf basis, duality compatibility, singleton
   self-stratum with identity light leaf, and two-sided lower-set cellular ideals), together with
   reduced objects `IsReduced`.
2. **Cellular ideals, locally closed quotients, mixed derived categories, and standard objects**:
   Lower-set cellular ideals `cellularIdealOfClosed`, `shiftCellularIdeal`, and `cellularIdeal`,
   factoring ideals `factoringIdeal`, locally closed quotients `LocallyClosedQuotient`, bounded
   homotopy mixed derived categories `MixedDerivedCategory` and `TotalMixedDerivedCategory`,
   closed pushforward and open restriction functors, the generation assumption
   `HasGenerationAssumption`, and universal-property predicates `IsStandardObj` and
   `IsCostandardObj` together with uniqueness up to isomorphism.
3. **Nontrivial integral witness**:
   A complete `[Nontrivial]` instance `trivialIntOACC` on `SingleObj ℤ` over the trivially graded
   ring `ℤ` and singleton poset `Unit`, proved under standard Lean axioms with zero `sorry`.

## Main declarations

* `CategoryTheory.ObjectAdaptedCellularCategory`,
  `CategoryTheory.ObjectAdaptedCellularCategory.dualMap`,
  `CategoryTheory.ObjectAdaptedCellularCategory.doubleLeaf`,
  `CategoryTheory.ObjectAdaptedCellularCategory.IsReduced`,
  `CategoryTheory.ObjectAdaptedCellularCategory.isReduced_reducedObj`.
* `CategoryTheory.ObjectAdaptedCellularCategory.doubleLeafSpan`,
  `CategoryTheory.ObjectAdaptedCellularCategory.cellularIdealOfClosed`,
  `CategoryTheory.ObjectAdaptedCellularCategory.shiftCellularIdeal`,
  `CategoryTheory.ObjectAdaptedCellularCategory.cellularIdeal`,
  `CategoryTheory.ObjectAdaptedCellularCategory.factoringIdeal`,
  `CategoryTheory.ObjectAdaptedCellularCategory.LocallyClosedQuotient`.
* `CategoryTheory.ObjectAdaptedCellularCategory.MixedDerivedCategory`,
  `CategoryTheory.ObjectAdaptedCellularCategory.TotalMixedDerivedCategory`,
  `CategoryTheory.ObjectAdaptedCellularCategory.HasGenerationAssumption`,
  `CategoryTheory.ObjectAdaptedCellularCategory.closedPushforward`,
  `CategoryTheory.ObjectAdaptedCellularCategory.stratumRestriction`,
  `CategoryTheory.ObjectAdaptedCellularCategory.IsStandardObj`,
  `CategoryTheory.ObjectAdaptedCellularCategory.IsCostandardObj`,
  `CategoryTheory.ObjectAdaptedCellularCategory.IsStandardObj.nonempty_iso`,
  `CategoryTheory.ObjectAdaptedCellularCategory.IsCostandardObj.nonempty_iso`.
* `CategoryTheory.trivialIntGrading`, `CategoryTheory.trivialIntOACC`,
  `CategoryTheory.nontrivial_end_trivialIntOACC`, `CategoryTheory.isReduced_trivialIntOACC`.
-/

public section

universe uR uC vC uΛ uE u₁ v₁

namespace CategoryTheory

/-! ### 1. Object-adapted cellular categories -/

section OACC

/-- An object-adapted cellular category (OACC) with evaluation over a `ℤ`-graded commutative ring
`(R, 𝒜)` and stratum poset `(Λ, ≤)`. -/
structure ObjectAdaptedCellularCategory
    {R : Type uR} [CommRing R] (𝒜 : ℤ → AddSubgroup R) [GradedRing 𝒜]
    (C : Type uC) [Category.{vC} C] [Preadditive C] [Linear R C] [GradedLinearCategory 𝒜 C]
    (Λ : Type uΛ) [PartialOrder Λ] where
  /-- The distinguished reduced stratum object for each `lam : Λ`. -/
  reducedObj : Λ → C
  /-- The stratum evaluation map `Ob(C) → Λ`. -/
  eval : C → Λ
  /-- The evaluation of `reducedObj lam` is `lam`. -/
  eval_reducedObj (lam : Λ) : eval (reducedObj lam) = lam
  /-- Contravariant `R`-linear involution on `C`. -/
  dual : Cᵒᵖ ⥤ C
  /-- Additivity of the contravariant involution. -/
  dualAdditive : dual.Additive
  /-- `R`-linearity of the contravariant involution. -/
  dualLinear : dual.Linear R
  /-- The involution fixes objects. -/
  dual_obj (X : C) : dual.obj (Opposite.op X) = X
  /-- Involution law on morphisms. -/
  dual_invol {X Y : C} (f : X ⟶ Y) :
    eqToHom (dual_obj X).symm ≫
      dual.map (eqToHom (dual_obj Y).symm ≫ dual.map f.op ≫ eqToHom (dual_obj X)).op ≫
      eqToHom (dual_obj Y) = f
  /-- The involution preserves homogeneous degrees. -/
  dual_homPiece {X Y : C} {n : ℤ} {f : X ⟶ Y} :
    f ∈ GradedLinearCategory.homPiece 𝒜 X Y n →
      eqToHom (dual_obj Y).symm ≫ dual.map f.op ≫ eqToHom (dual_obj X) ∈
        GradedLinearCategory.homPiece 𝒜 Y X n
  /-- Finite light-leaf index set `E(X, lam)`. -/
  E (X : C) (lam : Λ) : Type uE
  /-- Finite dual light-leaf index set `Ē(lam, X)`. -/
  EBar (lam : Λ) (X : C) : Type uE
  /-- Finiteness of `E(X, lam)`. -/
  fintypeE (X : C) (lam : Λ) : Fintype (E X lam)
  /-- Finiteness of `Ē(lam, X)`. -/
  fintypeEBar (lam : Λ) (X : C) : Fintype (EBar lam X)
  /-- Pairwise inverse duality bijections between `E(X, lam)` and `Ē(lam, X)`. -/
  dualIndex (X : C) (lam : Λ) : E X lam ≃ EBar lam X
  /-- Evaluation bound: `E(X, lam)` is nonempty only when `lam ≤ eval X`. -/
  le_eval_of_nonempty {X : C} {lam : Λ} : Nonempty (E X lam) → lam ≤ eval X
  /-- Light leaves `LL_t : X ⟶ reducedObj lam`. -/
  ll (X : C) (lam : Λ) (t : E X lam) : X ⟶ reducedObj lam
  /-- Homogeneous degree of `ll X lam t`. -/
  llDeg (X : C) (lam : Λ) (t : E X lam) : ℤ
  /-- Homogeneity of light leaves. -/
  ll_mem (X : C) (lam : Λ) (t : E X lam) :
    ll X lam t ∈ GradedLinearCategory.homPiece 𝒜 X (reducedObj lam) (llDeg X lam t)
  /-- Dual light leaves `LL̄_s : reducedObj lam ⟶ X`. -/
  llBar (lam : Λ) (X : C) (s : EBar lam X) : reducedObj lam ⟶ X
  /-- Homogeneous degree of `llBar lam X s`. -/
  llBarDeg (lam : Λ) (X : C) (s : EBar lam X) : ℤ
  /-- Homogeneity of dual light leaves. -/
  llBar_mem (lam : Λ) (X : C) (s : EBar lam X) :
    llBar lam X s ∈ GradedLinearCategory.homPiece 𝒜 (reducedObj lam) X (llBarDeg lam X s)
  /-- Axiom (CC1): double leaves form a free `R`-basis of `X ⟶ Y`. -/
  doubleLeafBasis (X Y : C) :
    Module.Basis (Σ lam : Λ, EBar lam Y × E X lam) R (X ⟶ Y)
  /-- Evaluation of `doubleLeafBasis` at `(lam, s, t)` is the double leaf `ll ≫ llBar`. -/
  doubleLeafBasis_apply (X Y : C) (p : Σ lam : Λ, EBar lam Y × E X lam) :
    doubleLeafBasis X Y p = ll X p.1 p.2.2 ≫ llBar p.1 Y p.2.1
  /-- Axiom (CC2): duality sends `ll X lam t` to `llBar lam X (dualIndex X lam t)`. -/
  dual_ll (X : C) (lam : Λ) (t : E X lam) :
    eqToHom (dual_obj (reducedObj lam)).symm ≫ dual.map (ll X lam t).op ≫ eqToHom (dual_obj X) =
      llBar lam X (dualIndex X lam t)
  /-- Axiom (CC3a): `E(reducedObj lam, lam)` is a singleton. -/
  uniqueESelf (lam : Λ) : Unique (E (reducedObj lam) lam)
  /-- Axiom (CC3b): the unique self-stratum light leaf is the identity morphism. -/
  ll_self (lam : Λ) :
    let _ := uniqueESelf lam
    ll (reducedObj lam) lam default = 𝟙 (reducedObj lam)
  /-- The unique self-stratum light leaf has degree `0`. -/
  llDeg_self (lam : Λ) :
    let _ := uniqueESelf lam
    llDeg (reducedObj lam) lam default = 0
  /-- Axiom (CC4, left): the `R`-span of double leaves indexed by `mu ≤ lam` is stable under
  pre-composition. -/
  leIdeal_comp_left (lam : Λ) {X Y Z : C} (f : X ⟶ Y) {g : Y ⟶ Z} :
    g ∈ Submodule.span R
        {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s : EBar mu Z) (t : E Y mu),
          h = ll Y mu t ≫ llBar mu Z s} →
      f ≫ g ∈ Submodule.span R
        {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s : EBar mu Z) (t : E X mu),
          h = ll X mu t ≫ llBar mu Z s}
  /-- Axiom (CC4, right): the `R`-span of double leaves indexed by `mu ≤ lam` is stable under
  post-composition. -/
  leIdeal_comp_right (lam : Λ) {X Y Z : C} {f : X ⟶ Y} (g : Y ⟶ Z) :
    f ∈ Submodule.span R
        {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s : EBar mu Y) (t : E X mu),
          h = ll X mu t ≫ llBar mu Y s} →
      f ≫ g ∈ Submodule.span R
        {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s : EBar mu Z) (t : E X mu),
          h = ll X mu t ≫ llBar mu Z s}

namespace ObjectAdaptedCellularCategory

variable {R : Type uR} [CommRing R] {𝒜 : ℤ → AddSubgroup R} [GradedRing 𝒜]
variable {C : Type uC} [Category.{vC} C] [Preadditive C] [Linear R C] [GradedLinearCategory 𝒜 C]
variable {Λ : Type uΛ} [PartialOrder Λ]
variable (O : ObjectAdaptedCellularCategory 𝒜 C Λ)

attribute [instance] dualAdditive dualLinear fintypeE fintypeEBar uniqueESelf

/-- The action of the duality involution on morphisms `X ⟶ Y` as a map `Y ⟶ X`. -/
def dualMap {X Y : C} (f : X ⟶ Y) : Y ⟶ X :=
  eqToHom (O.dual_obj Y).symm ≫ O.dual.map f.op ≫ eqToHom (O.dual_obj X)

theorem dualMap_def {X Y : C} (f : X ⟶ Y) :
    O.dualMap f = eqToHom (O.dual_obj Y).symm ≫ O.dual.map f.op ≫ eqToHom (O.dual_obj X) := by
  rfl

@[simp]
theorem dualMap_id (X : C) : O.dualMap (𝟙 X) = 𝟙 X := by
  simp [dualMap_def]

@[simp]
theorem dualMap_dualMap {X Y : C} (f : X ⟶ Y) : O.dualMap (O.dualMap f) = f :=
  O.dual_invol f

@[simp]
theorem dualMap_comp {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    O.dualMap (f ≫ g) = O.dualMap g ≫ O.dualMap f := by
  simp [dualMap_def, op_comp, Functor.map_comp, Category.assoc]

/-- The double leaf morphism `LL̄_s ∘ LL_t : X ⟶ Y` factoring through `reducedObj lam`. -/
def doubleLeaf (X Y : C) (lam : Λ) (s : O.EBar lam Y) (t : O.E X lam) : X ⟶ Y :=
  O.ll X lam t ≫ O.llBar lam Y s

theorem doubleLeaf_def (X Y : C) (lam : Λ) (s : O.EBar lam Y) (t : O.E X lam) :
    O.doubleLeaf X Y lam s t = O.ll X lam t ≫ O.llBar lam Y s := by rfl

theorem doubleLeaf_mem (X Y : C) (lam : Λ) (s : O.EBar lam Y) (t : O.E X lam) :
    O.doubleLeaf X Y lam s t ∈
      GradedLinearCategory.homPiece 𝒜 X Y (O.llDeg X lam t + O.llBarDeg lam Y s) :=
  GradedLinearCategory.comp_mem (𝒜 := 𝒜) (O.ll_mem X lam t) (O.llBar_mem lam Y s)

@[simp]
theorem dualMap_ll (X : C) (lam : Λ) (t : O.E X lam) :
    O.dualMap (O.ll X lam t) = O.llBar lam X (O.dualIndex X lam t) :=
  O.dual_ll X lam t

@[simp]
theorem dualMap_llBar (lam : Λ) (X : C) (s : O.EBar lam X) :
    O.dualMap (O.llBar lam X s) = O.ll X lam ((O.dualIndex X lam).symm s) := by
  have h := congrArg O.dualMap (O.dualMap_ll X lam ((O.dualIndex X lam).symm s))
  rw [O.dualMap_dualMap, Equiv.apply_symm_apply] at h
  exact h.symm

theorem dualMap_doubleLeaf (X Y : C) (lam : Λ) (s : O.EBar lam Y) (t : O.E X lam) :
    O.dualMap (O.doubleLeaf X Y lam s t) =
      O.doubleLeaf Y X lam (O.dualIndex X lam t) ((O.dualIndex Y lam).symm s) := by
  simp [doubleLeaf_def]

/-- The dual self-stratum index set `Ē(lam, reducedObj lam)` is a singleton. -/
instance instUniqueEBarSelf (lam : Λ) : Unique (O.EBar lam (O.reducedObj lam)) :=
  (O.dualIndex (O.reducedObj lam) lam).symm.unique

@[simp]
theorem llBar_self (lam : Λ) :
    O.llBar lam (O.reducedObj lam) (O.dualIndex (O.reducedObj lam) lam default) =
      𝟙 (O.reducedObj lam) := by
  rw [← O.dualMap_ll, O.ll_self, O.dualMap_id]

theorem doubleLeaf_self (lam : Λ) :
    O.doubleLeaf (O.reducedObj lam) (O.reducedObj lam) lam
      (O.dualIndex (O.reducedObj lam) lam default) default = 𝟙 (O.reducedObj lam) := by
  simp [doubleLeaf_def, O.ll_self]

/-- Stratum localization: `E(reducedObj lam, mu)` is nonempty only when `mu ≤ lam`. -/
theorem le_of_nonempty_E_reducedObj {lam mu : Λ} (h : Nonempty (O.E (O.reducedObj lam) mu)) :
    mu ≤ lam := by
  simpa [O.eval_reducedObj lam] using O.le_eval_of_nonempty h

/-- An object `X : C` is reduced if `E(X, eval X)` is a singleton `{t}` and the coefficient of
`𝟙 (reducedObj (eval X))` in `llBar _ X (dualIndex _ _ t) ≫ ll X _ t` equals `1`. -/
def IsReduced (X : C) : Prop :=
  ∃ (t : O.E X (O.eval X)), (∀ t' : O.E X (O.eval X), t' = t) ∧
    (O.doubleLeafBasis (O.reducedObj (O.eval X)) (O.reducedObj (O.eval X))).repr
      (O.llBar (O.eval X) X (O.dualIndex X (O.eval X) t) ≫ O.ll X (O.eval X) t)
      ⟨O.eval X, O.dualIndex (O.reducedObj (O.eval X)) (O.eval X) default, default⟩ = 1

theorem isReduced_def (X : C) :
    O.IsReduced X =
      ∃ (t : O.E X (O.eval X)), (∀ t' : O.E X (O.eval X), t' = t) ∧
        (O.doubleLeafBasis (O.reducedObj (O.eval X)) (O.reducedObj (O.eval X))).repr
          (O.llBar (O.eval X) X (O.dualIndex X (O.eval X) t) ≫ O.ll X (O.eval X) t)
          ⟨O.eval X, O.dualIndex (O.reducedObj (O.eval X)) (O.eval X) default, default⟩ = 1 := by
  rfl

private theorem isReduced_of_eq {X : C} {lam : Λ} (hX : X = O.reducedObj lam)
    (hev : O.eval X = lam) : O.IsReduced X := by
  subst hX
  have h1 : ∀ (mu : Λ) (heq : mu = lam),
      ∃ (t : O.E (O.reducedObj lam) mu), (∀ t' : O.E (O.reducedObj lam) mu, t' = t) ∧
        (O.doubleLeafBasis (O.reducedObj mu) (O.reducedObj mu)).repr
          (O.llBar mu (O.reducedObj lam) (O.dualIndex (O.reducedObj lam) mu t) ≫
            O.ll (O.reducedObj lam) mu t)
          ⟨mu, O.dualIndex (O.reducedObj mu) mu default, default⟩ = 1 := by
    rintro mu rfl
    refine ⟨default, fun t' ↦ Unique.eq_default t', ?_⟩
    have hcomp :
        O.llBar mu (O.reducedObj mu) (O.dualIndex (O.reducedObj mu) mu default) ≫
          O.ll (O.reducedObj mu) mu default =
        O.doubleLeafBasis (O.reducedObj mu) (O.reducedObj mu)
          ⟨mu, O.dualIndex (O.reducedObj mu) mu default, default⟩ := by
      rw [O.doubleLeafBasis_apply, O.ll_self, O.llBar_self]
    rw [hcomp, Module.Basis.repr_self]
    simp
  exact h1 (O.eval (O.reducedObj lam)) hev

/-- Every distinguished stratum object `reducedObj lam` is reduced. -/
theorem isReduced_reducedObj (lam : Λ) : O.IsReduced (O.reducedObj lam) :=
  O.isReduced_of_eq rfl (O.eval_reducedObj lam)

/-! ### 4. Cellular ideals, locally closed quotients, and mixed derived categories -/

/-- The `R`-submodule of `X ⟶ Y` spanned by double leaves indexed by elements of `I ⊆ Λ`. -/
def doubleLeafSpan (I : Set Λ) (X Y : C) : Submodule R (X ⟶ Y) :=
  Submodule.span R
    {f | ∃ (lam : Λ) (_ : lam ∈ I) (s : O.EBar lam Y) (t : O.E X lam),
      f = O.doubleLeaf X Y lam s t}

theorem doubleLeafSpan_def (I : Set Λ) (X Y : C) :
    O.doubleLeafSpan I X Y =
      Submodule.span R
        {f | ∃ (lam : Λ) (_ : lam ∈ I) (s : O.EBar lam Y) (t : O.E X lam),
          f = O.doubleLeaf X Y lam s t} := by rfl

theorem doubleLeaf_mem_doubleLeafSpan {I : Set Λ} {lam : Λ} (hlam : lam ∈ I)
    (X Y : C) (s : O.EBar lam Y) (t : O.E X lam) :
    O.doubleLeaf X Y lam s t ∈ O.doubleLeafSpan I X Y :=
  Submodule.subset_span ⟨lam, hlam, s, t, rfl⟩

theorem doubleLeafSpan_mono {I J : Set Λ} (hIJ : I ⊆ J) (X Y : C) :
    O.doubleLeafSpan I X Y ≤ O.doubleLeafSpan J X Y :=
  Submodule.span_mono fun _ ⟨lam, hlam, s, t, hf⟩ ↦ ⟨lam, hIJ hlam, s, t, hf⟩

@[simp]
theorem doubleLeafSpan_empty (X Y : C) : O.doubleLeafSpan ∅ X Y = ⊥ := by
  rw [doubleLeafSpan_def]
  have h : {f : X ⟶ Y | ∃ (lam : Λ) (_ : lam ∈ (∅ : Set Λ))
      (s : O.EBar lam Y) (t : O.E X lam), f = O.doubleLeaf X Y lam s t} = ∅ := by
    ext f
    simp
  rw [h, Submodule.span_empty]

/-- For any order-closed subset `I ⊆ Λ`, `doubleLeafSpan I` forms a two-sided morphism ideal
in `C`. -/
def cellularIdealOfClosed {I : Set Λ} (hI : IsOrderClosed I) : TauCeti.MorphismIdeal C where
  hom X Y := (O.doubleLeafSpan I X Y).toAddSubgroup
  comp_mem_left {X Y Z} f {g} hg := by
    change g ∈ O.doubleLeafSpan I Y Z at hg
    change f ≫ g ∈ O.doubleLeafSpan I X Z
    refine Submodule.span_induction (p := fun g _ ↦ f ≫ g ∈ O.doubleLeafSpan I X Z)
      ?_ ?_ ?_ ?_ hg
    · rintro _ ⟨lam, hlam, s, t, rfl⟩
      have hmem : O.doubleLeaf Y Z lam s t ∈
          Submodule.span R {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s' : O.EBar mu Z)
            (t' : O.E Y mu), h = O.ll Y mu t' ≫ O.llBar mu Z s'} :=
        Submodule.subset_span ⟨lam, le_rfl, s, t, rfl⟩
      have hcomp := O.leIdeal_comp_left lam f hmem
      have hsub :
          {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s' : O.EBar mu Z) (t' : O.E X mu),
            h = O.ll X mu t' ≫ O.llBar mu Z s'} ⊆
          {h | ∃ (mu : Λ) (_ : mu ∈ I) (s' : O.EBar mu Z) (t' : O.E X mu),
            h = O.ll X mu t' ≫ O.llBar mu Z s'} :=
        fun _ ⟨mu, hmu, s', t', hh⟩ ↦ ⟨mu, hI.mem_of_le hmu hlam, s', t', hh⟩
      exact Submodule.span_mono hsub hcomp
    · simp
    · intro g₁ g₂ _ _ h₁ h₂
      rw [Preadditive.comp_add]
      exact (O.doubleLeafSpan I X Z).add_mem h₁ h₂
    · intro r g₁ _ h₁
      rw [Linear.comp_smul]
      exact (O.doubleLeafSpan I X Z).smul_mem r h₁
  comp_mem_right {X Y Z} {f} g hf := by
    change f ∈ O.doubleLeafSpan I X Y at hf
    change f ≫ g ∈ O.doubleLeafSpan I X Z
    refine Submodule.span_induction (p := fun f _ ↦ f ≫ g ∈ O.doubleLeafSpan I X Z)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨lam, hlam, s, t, rfl⟩
      have hmem : O.doubleLeaf X Y lam s t ∈
          Submodule.span R {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s' : O.EBar mu Y)
            (t' : O.E X mu), h = O.ll X mu t' ≫ O.llBar mu Y s'} :=
        Submodule.subset_span ⟨lam, le_rfl, s, t, rfl⟩
      have hcomp := O.leIdeal_comp_right lam g hmem
      have hsub :
          {h | ∃ (mu : Λ) (_ : mu ≤ lam) (s' : O.EBar mu Z) (t' : O.E X mu),
            h = O.ll X mu t' ≫ O.llBar mu Z s'} ⊆
          {h | ∃ (mu : Λ) (_ : mu ∈ I) (s' : O.EBar mu Z) (t' : O.E X mu),
            h = O.ll X mu t' ≫ O.llBar mu Z s'} :=
        fun _ ⟨mu, hmu, s', t', hh⟩ ↦ ⟨mu, hI.mem_of_le hmu hlam, s', t', hh⟩
      exact Submodule.span_mono hsub hcomp
    · simp
    · intro f₁ f₂ _ _ h₁ h₂
      rw [Preadditive.add_comp]
      exact (O.doubleLeafSpan I X Z).add_mem h₁ h₂
    · intro r f₁ _ h₁
      rw [Linear.smul_comp]
      exact (O.doubleLeafSpan I X Z).smul_mem r h₁

@[simp]
theorem mem_cellularIdealOfClosed_iff {I : Set Λ} (hI : IsOrderClosed I) {X Y : C} (f : X ⟶ Y) :
    f ∈ (O.cellularIdealOfClosed hI).hom X Y ↔ f ∈ O.doubleLeafSpan I X Y := by rfl

/-- Pullback of the cellular ideal of a closed subset `I ⊆ Λ` to the shift category
`ShiftObj 𝒜 C`. -/
def shiftCellularIdeal {I : Set Λ} (hI : IsOrderClosed I) :
    TauCeti.MorphismIdeal (ShiftObj 𝒜 C) where
  hom X Y :=
    { carrier := {f : X ⟶ Y | f.val ∈ O.doubleLeafSpan I X.obj Y.obj}
      add_mem' := fun ha hb ↦ (O.doubleLeafSpan I X.obj Y.obj).add_mem ha hb
      zero_mem' := (O.doubleLeafSpan I X.obj Y.obj).zero_mem
      neg_mem' := fun ha ↦ (O.doubleLeafSpan I X.obj Y.obj).neg_mem ha }
  comp_mem_left {_ _ _} f {_} hg := (O.cellularIdealOfClosed hI).comp_mem_left f.val hg
  comp_mem_right {_ _ _} {_} g hf := (O.cellularIdealOfClosed hI).comp_mem_right g.val hf

@[simp]
theorem mem_shiftCellularIdeal_iff {I : Set Λ} (hI : IsOrderClosed I)
    {X Y : ShiftObj 𝒜 C} (f : X ⟶ Y) :
    f ∈ (O.shiftCellularIdeal hI).hom X Y ↔ f.val ∈ O.doubleLeafSpan I X.obj Y.obj := by rfl

/-- The cellular ideal `𝔍_I` on the additive hull `C^{∘,⊕}` associated to an order-closed subset
`I ⊆ Λ`. -/
noncomputable def cellularIdeal {I : Set Λ} (hI : IsOrderClosed I) :
    TauCeti.MorphismIdeal (GradedAdditiveHull 𝒜 C) :=
  (O.shiftCellularIdeal hI).mat

theorem cellularIdeal_def {I : Set Λ} (hI : IsOrderClosed I) :
    O.cellularIdeal hI = (O.shiftCellularIdeal hI).mat := by rfl

/-- Entrywise membership characterization of the cellular ideal `cellularIdeal`. -/
theorem mem_cellularIdeal_iff {I : Set Λ} (hI : IsOrderClosed I)
    {M N : GradedAdditiveHull 𝒜 C} (f : M ⟶ N) :
    f ∈ (O.cellularIdeal hI).hom M N ↔
      ∀ i j, (f i j).val ∈ O.doubleLeafSpan I (M.X i).obj (N.X j).obj :=
  TauCeti.MorphismIdeal.mem_mat_hom (O.shiftCellularIdeal hI)

/-- Cellular ideals are monotone with respect to inclusion of order-closed subsets. -/
theorem cellularIdeal_mono {I J : Set Λ} (hI : IsOrderClosed I) (hJ : IsOrderClosed J)
    (hIJ : I ⊆ J) : O.cellularIdeal hI ≤ O.cellularIdeal hJ := by
  intro M N f hf
  rw [O.mem_cellularIdeal_iff hJ]
  rw [O.mem_cellularIdeal_iff hI] at hf
  exact fun i j ↦ O.doubleLeafSpan_mono hIJ _ _ (hf i j)

/-- The property of objects `X(n)` in `ShiftObj 𝒜 C` such that `X` is reduced with `eval X ∈ I`. -/
def reducedShiftProp (I : Set Λ) : ObjectProperty (ShiftObj 𝒜 C) :=
  fun X ↦ O.IsReduced X.obj ∧ O.eval X.obj ∈ I

theorem reducedShiftProp_def (I : Set Λ) :
    O.reducedShiftProp I = fun X ↦ O.IsReduced X.obj ∧ O.eval X.obj ∈ I := by rfl

@[simp]
theorem reducedShiftProp_iff (I : Set Λ) (X : ShiftObj 𝒜 C) :
    O.reducedShiftProp I X ↔ O.IsReduced X.obj ∧ O.eval X.obj ∈ I := by rfl

/-- The object property `reducedShiftProp I` is stable under the `ℤ`-shift on `ShiftObj 𝒜 C`. -/
instance instIsStableUnderShift_reducedShiftProp (I : Set Λ) :
    (O.reducedShiftProp I).IsStableUnderShift ℤ where
  isStableUnderShiftBy k :=
    { le_shift := fun X hX ↦
        show O.IsReduced (X⟦k⟧).obj ∧ O.eval (X⟦k⟧).obj ∈ I from
          ⟨by simpa using hX.1, by simpa using hX.2⟩ }

/-- The property of objects in `C^{∘,⊕}` whose direct summands are shifts of reduced objects
with evaluation in `I`. -/
def reducedHullProp (I : Set Λ) : ObjectProperty (GradedAdditiveHull 𝒜 C) :=
  fun M ↦ ∀ i : M.ι, O.IsReduced (M.X i).obj ∧ O.eval (M.X i).obj ∈ I

theorem reducedHullProp_def (I : Set Λ) :
    O.reducedHullProp I = fun M ↦ ∀ i : M.ι, O.IsReduced (M.X i).obj ∧ O.eval (M.X i).obj ∈ I := by
  rfl

/-- The ideal of morphisms in `C^{∘,⊕}` factoring through finite direct sums of shifts of reduced
objects with evaluation in `I`. -/
noncomputable def factoringIdeal (I : Set Λ) : TauCeti.MorphismIdeal (GradedAdditiveHull 𝒜 C) :=
  (O.reducedHullProp I).factorIdeal

theorem factoringIdeal_def (I : Set Λ) :
    O.factoringIdeal I = (O.reducedHullProp I).factorIdeal := by rfl

/-- The full subcategory `C_I^∘` of `ShiftObj 𝒜 C` on shifts of reduced objects with evaluation
in `I`. -/
abbrev ClosedShiftCat (I : Set Λ) := (O.reducedShiftProp I).FullSubcategory

/-- The additive hull `C_I^{∘,⊕}` of `ClosedShiftCat O I`. -/
abbrev ClosedAdditiveHull (I : Set Λ) := Mat_ (O.ClosedShiftCat I)

/-- Additivity of the shift functor on `ClosedShiftCat O I`. -/
instance instAdditiveShiftFunctor_closedShiftCat (I : Set Λ) (k : ℤ) :
    (CategoryTheory.shiftFunctor (O.ClosedShiftCat I) k).Additive where
  map_add := by
    intro X Y f g
    ext
    simp

/-- The lifted `ℤ`-shift structure on `ClosedAdditiveHull O I`. -/
noncomputable instance instHasShiftClosedAdditiveHull (I : Set Λ) :
    HasShift (O.ClosedAdditiveHull I) ℤ :=
  matHasShift

private theorem mapMat_additive {D₁ D₂ : Type*} [Category.{v₁} D₁] [Category.{v₁} D₂]
    [Preadditive D₁] [Preadditive D₂] (F : D₁ ⥤ D₂) [F.Additive] :
    F.mapMat_.Additive where
  map_add := by
    intro X Y f g
    ext i j
    exact F.map_add

/-- The canonical inclusion functor `C_{I₀}^{∘,⊕} ⥤ C^{∘,⊕}`. -/
noncomputable def closedHullInclusion (I₀ : Set Λ) :
    O.ClosedAdditiveHull I₀ ⥤ GradedAdditiveHull 𝒜 C :=
  (O.reducedShiftProp I₀).ι.mapMat_

theorem closedHullInclusion_def (I₀ : Set Λ) :
    O.closedHullInclusion I₀ = (O.reducedShiftProp I₀).ι.mapMat_ := by
  rfl

/-- Additivity of the canonical inclusion `C_{I₀}^{∘,⊕} ⥤ C^{∘,⊕}`. -/
instance instAdditive_closedHullInclusion (I₀ : Set Λ) :
    (O.closedHullInclusion I₀).Additive :=
  mapMat_additive (O.reducedShiftProp I₀).ι

/-- The cellular ideal of a closed subset `I₁` pulled back to `C_{I₀}^{∘,⊕}`. -/
noncomputable def closedCellularIdeal (I₀ : Set Λ) {I₁ : Set Λ} (hI₁ : IsOrderClosed I₁) :
    TauCeti.MorphismIdeal (O.ClosedAdditiveHull I₀) :=
  (O.cellularIdeal hI₁).comap (O.closedHullInclusion I₀)

theorem closedCellularIdeal_def (I₀ : Set Λ) {I₁ : Set Λ} (hI₁ : IsOrderClosed I₁) :
    O.closedCellularIdeal I₀ hI₁ = (O.cellularIdeal hI₁).comap (O.closedHullInclusion I₀) := by rfl

/-- Entrywise membership characterization of the pulled-back cellular ideal. -/
theorem mem_closedCellularIdeal_iff (I₀ : Set Λ) {I₁ : Set Λ} (hI₁ : IsOrderClosed I₁)
    {M N : O.ClosedAdditiveHull I₀} (f : M ⟶ N) :
    f ∈ (O.closedCellularIdeal I₀ hI₁).hom M N ↔
      ∀ i j, (f i j).hom.val ∈ O.doubleLeafSpan I₁ (M.X i).obj.obj (N.X j).obj.obj := by
  rw [closedCellularIdeal_def, TauCeti.MorphismIdeal.mem_comap_hom, O.mem_cellularIdeal_iff]
  rfl

/-- The congruence relation of `closedCellularIdeal` is compatible with the `ℤ`-shift. -/
instance instIsCompatibleWithShift_closedCellularIdeal (I₀ : Set Λ) {I₁ : Set Λ}
    (hI₁ : IsOrderClosed I₁) :
    (O.closedCellularIdeal I₀ hI₁).rel.IsCompatibleWithShift ℤ where
  condition k M N f g hfg := by
    rw [TauCeti.MorphismIdeal.rel_iff] at hfg ⊢
    rw [O.mem_closedCellularIdeal_iff] at hfg ⊢
    intro (i : M.ι) (j : N.ι)
    let P := O.reducedShiftProp I₀
    have hshift_entry : ((f⟦k⟧' - g⟦k⟧') i j : (M.X i)⟦k⟧ ⟶ (N.X j)⟦k⟧) =
        ((f - g) i j)⟦k⟧' := by
      change (f i j)⟦k⟧' - (g i j)⟦k⟧' = (f i j - g i j)⟦k⟧'
      exact ((CategoryTheory.shiftFunctor (O.ClosedShiftCat I₀) k).map_sub).symm
    have hnat : P.ι.map (((f - g) i j)⟦k⟧') =
        ((P.ι.commShiftIso k).hom.app (M.X i)) ≫
          (P.ι.map ((f - g) i j))⟦k⟧' ≫
          ((P.ι.commShiftIso k).inv.app (N.X j)) := by
      have h := (P.ι.commShiftIso k).hom.naturality ((f - g) i j)
      simpa [Category.assoc] using (Iso.eq_comp_inv ((P.ι.commShiftIso k).app (N.X j))).mpr h
    have hmem_shift : (P.ι.map ((f - g) i j))⟦k⟧' ∈
        (O.shiftCellularIdeal hI₁).hom ((M.X i).obj⟦k⟧) ((N.X j).obj⟦k⟧) := by
      rw [O.mem_shiftCellularIdeal_iff, ShiftObj.shiftFunctor_map_val]
      exact hfg i j
    have hmem : P.ι.map (((f - g) i j)⟦k⟧') ∈
        (O.shiftCellularIdeal hI₁).hom ((M.X i)⟦k⟧).obj ((N.X j)⟦k⟧).obj := by
      rw [hnat]
      exact (O.shiftCellularIdeal hI₁).comp_mem_left _
        ((O.shiftCellularIdeal hI₁).comp_mem_right _ hmem_shift)
    have hmem' : P.ι.map ((f⟦k⟧' - g⟦k⟧') i j) ∈
        (O.shiftCellularIdeal hI₁).hom ((M.X i)⟦k⟧).obj ((N.X j)⟦k⟧).obj := by
      rwa [hshift_entry]
    exact (O.mem_shiftCellularIdeal_iff hI₁ _).mp hmem'

/-- The naive quotient category `C_{I₀, I₁}^{∘,⊕} = C_{I₀}^{∘,⊕} / 𝔍_{I₁}` for a pair of subsets
with `I₁` order-closed. -/
abbrev ClosedPairQuotient (I₀ : Set Λ) {I₁ : Set Λ} (hI₁ : IsOrderClosed I₁) :=
  (O.closedCellularIdeal I₀ hI₁).Quotient

/-- The locally closed quotient category `C_I^{∘,⊕} := C_{\overline{I}, \overline{I} \ I}^{∘,⊕}`
for any order-locally closed subset `I ⊆ Λ`. -/
abbrev LocallyClosedQuotient (I : Set Λ) (hI : IsOrderLocallyClosed I) :=
  O.ClosedPairQuotient (orderClosure I) (isOrderClosed_orderClosure_sdiff hI)

/-- Additivity of the induced shift functor on `LocallyClosedQuotient O I hI`. -/
instance instAdditiveShiftFunctor_locallyClosedQuotient (I : Set Λ) (hI : IsOrderLocallyClosed I)
    (k : ℤ) : (CategoryTheory.shiftFunctor (O.LocallyClosedQuotient I hI) k).Additive where
  map_add {X Y} f g := by
    let J := O.closedCellularIdeal (orderClosure I) (isOrderClosed_orderClosure_sdiff hI)
    obtain ⟨f', rfl⟩ := J.quotientFunctor.map_surjective f
    obtain ⟨g', rfl⟩ := J.quotientFunctor.map_surjective g
    have hcomm := J.quotientFunctor.commShiftIso k
    have hnat : ∀ {A B : O.ClosedAdditiveHull (orderClosure I)} (u : A ⟶ B),
        J.quotientFunctor.map (u⟦k⟧') ≫ hcomm.hom.app B =
        hcomm.hom.app A ≫
          (CategoryTheory.shiftFunctor J.Quotient k).map (J.quotientFunctor.map u) :=
      fun u ↦ hcomm.hom.naturality u
    have h1 := hnat (f' + g')
    have h2 := hnat f'
    have h3 := hnat g'
    have hShiftAdd :
        (CategoryTheory.shiftFunctor (O.ClosedAdditiveHull (orderClosure I)) k).Additive :=
      mapMat_additive (CategoryTheory.shiftFunctor (O.ClosedShiftCat (orderClosure I)) k)
    have hadd : (f' + g')⟦k⟧' = f'⟦k⟧' + g'⟦k⟧' := hShiftAdd.map_add
    rw [hadd, Functor.map_add, Preadditive.add_comp] at h1
    apply (cancel_epi (hcomm.hom.app _)).mp
    rw [← J.quotientFunctor.map_add, ← h1, Preadditive.comp_add, h2, h3]

/-- Predicate characterizing bounded cochain complexes in `HomotopyCategory D (.up ℤ)`. -/
abbrev IsBoundedComplex {D : Type u₁} [Category.{v₁} D] [Preadditive D]
    (K : HomotopyCategory D (ComplexShape.up ℤ)) : Prop :=
  TauCeti.HomotopyCategory.bounded D K

/-- An additive functor preserves boundedness of cochain complexes in the homotopy category. -/
theorem bounded_mapHomotopyCategory_obj {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [Preadditive D₁] [Preadditive D₂] (F : D₁ ⥤ D₂) [F.Additive]
    (K : TauCeti.HomotopyCategory.Bounded D₁) :
    TauCeti.HomotopyCategory.bounded D₂ ((F.mapHomotopyCategory (.up ℤ)).obj K.obj) := by
  have hrep := TauCeti.HomotopyCategory.Bounded.bounded_rep K
  rw [← TauCeti.HomotopyCategory.Bounded.quotient_obj_rep K]
  change TauCeti.HomotopyCategory.bounded D₂
    ((HomotopyCategory.quotient D₂ (.up ℤ)).obj
      ((F.mapHomologicalComplex (.up ℤ)).obj
        (TauCeti.HomotopyCategory.Bounded.rep K)))
  rw [TauCeti.HomotopyCategory.bounded_quotient_obj_iff]
  rw [CochainComplex.bounded_iff] at hrep ⊢
  rcases hrep with ⟨a, b, ha, hb⟩
  refine ⟨a, b, ?_, ?_⟩
  · rw [CochainComplex.isStrictlyGE_iff] at ha ⊢
    intro i hi
    exact F.map_isZero (ha i hi)
  · rw [CochainComplex.isStrictlyLE_iff] at hb ⊢
    intro i hi
    exact F.map_isZero (hb i hi)

/-- Any additive functor `F : D₁ ⥤ D₂` induces an additive functor on bounded homotopy
categories `K^b(D₁) ⥤ K^b(D₂)`. -/
noncomputable def mapBoundedHomotopyCategory {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [Preadditive D₁] [Preadditive D₂] (F : D₁ ⥤ D₂) [F.Additive] :
    TauCeti.HomotopyCategory.Bounded D₁ ⥤ TauCeti.HomotopyCategory.Bounded D₂ :=
  ObjectProperty.lift _ (TauCeti.HomotopyCategory.Bounded.ι D₁ ⋙ F.mapHomotopyCategory (.up ℤ))
    (bounded_mapHomotopyCategory_obj F)

/-- Definitional unfolding of `mapBoundedHomotopyCategory`. -/
theorem mapBoundedHomotopyCategory_def {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [Preadditive D₁] [Preadditive D₂] (F : D₁ ⥤ D₂) [F.Additive] :
    mapBoundedHomotopyCategory F =
      ObjectProperty.lift _
        (TauCeti.HomotopyCategory.Bounded.ι D₁ ⋙ F.mapHomotopyCategory (.up ℤ))
        (bounded_mapHomotopyCategory_obj F) := by
  rfl

@[simp]
theorem mapBoundedHomotopyCategory_comp_ι {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [Preadditive D₁] [Preadditive D₂] (F : D₁ ⥤ D₂) [F.Additive] :
    mapBoundedHomotopyCategory F ⋙ TauCeti.HomotopyCategory.Bounded.ι D₂ =
      TauCeti.HomotopyCategory.Bounded.ι D₁ ⋙ F.mapHomotopyCategory (.up ℤ) := by
  rfl

@[simp]
theorem mapBoundedHomotopyCategory_obj {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [Preadditive D₁] [Preadditive D₂] (F : D₁ ⥤ D₂) [F.Additive]
    (K : TauCeti.HomotopyCategory.Bounded D₁) :
    ((mapBoundedHomotopyCategory F).obj K).obj =
      (F.mapHomotopyCategory (.up ℤ)).obj K.obj := by
  rfl

/-- Additivity of the functor on bounded homotopy categories induced by an additive functor. -/
instance instAdditive_mapBoundedHomotopyCategory {D₁ D₂ : Type*} [Category* D₁] [Category* D₂]
    [Preadditive D₁] [Preadditive D₂] (F : D₁ ⥤ D₂) [F.Additive] :
    (mapBoundedHomotopyCategory F).Additive where
  map_add := by
    intro X Y f g
    ext
    exact (F.mapHomotopyCategory (.up ℤ)).map_add

/-- The mixed derived category `D_I^m(C) := K^b(C_I^{∘,⊕})` supported on a locally closed subset
`I ⊆ Λ`. -/
abbrev MixedDerivedCategory (I : Set Λ) (hI : IsOrderLocallyClosed I) :=
  TauCeti.HomotopyCategory.Bounded (O.LocallyClosedQuotient I hI)

/-- The total mixed derived category `D^m(C) := K^b(C^{∘,⊕})` on all objects of `C`. -/
abbrev TotalMixedDerivedCategory :=
  let _ := O
  TauCeti.HomotopyCategory.Bounded (GradedAdditiveHull 𝒜 C)

/-- Embed an object `X : C` at internal shift `n : ℤ` and cohomological degree `0` into
`D^m(C)`. -/
noncomputable def objToTotalMixedDerived (X : C) (n : ℤ := 0) : O.TotalMixedDerivedCategory :=
  (TauCeti.HomotopyCategory.Bounded.singleFunctor (GradedAdditiveHull 𝒜 C) 0).obj
    (GradedAdditiveHull.ofObj (𝒜 := 𝒜) X n)

theorem objToTotalMixedDerived_def (X : C) (n : ℤ := 0) :
    O.objToTotalMixedDerived X n =
      (TauCeti.HomotopyCategory.Bounded.singleFunctor (GradedAdditiveHull 𝒜 C) 0).obj
        (GradedAdditiveHull.ofObj (𝒜 := 𝒜) X n) := by rfl

/-- Embed a stratum object `reducedObj lam` at internal shift `n : ℤ` and cohomological degree `0`
into `D_I^m(C)` whenever `lam ∈ I`. -/
noncomputable def stratumToMixedDerived (I : Set Λ) (hI : IsOrderLocallyClosed I)
    (lam : Λ) (hlam : lam ∈ I) (n : ℤ := 0) : O.MixedDerivedCategory I hI :=
  let objC : O.ClosedShiftCat (orderClosure I) :=
    ⟨⟨O.reducedObj lam, n⟩,
      ⟨O.isReduced_reducedObj lam, by
        rw [O.eval_reducedObj]
        exact subset_orderClosure I hlam⟩⟩
  let q := (O.closedCellularIdeal (orderClosure I)
    (isOrderClosed_orderClosure_sdiff hI)).quotientFunctor
  (TauCeti.HomotopyCategory.Bounded.singleFunctor (O.LocallyClosedQuotient I hI) 0).obj
    (q.obj ((Mat_.embedding _).obj objC))

theorem stratumToMixedDerived_def (I : Set Λ) (hI : IsOrderLocallyClosed I)
    (lam : Λ) (hlam : lam ∈ I) (n : ℤ := 0) :
    O.stratumToMixedDerived I hI lam hlam n =
      (TauCeti.HomotopyCategory.Bounded.singleFunctor (O.LocallyClosedQuotient I hI) 0).obj
        ((O.closedCellularIdeal (orderClosure I)
          (isOrderClosed_orderClosure_sdiff hI)).quotientFunctor.obj
            ((Mat_.embedding _).obj
              ⟨⟨O.reducedObj lam, n⟩, by
                rw [O.reducedShiftProp_iff]
                exact ⟨O.isReduced_reducedObj lam, by
                  rw [O.eval_reducedObj]
                  exact subset_orderClosure I hlam⟩⟩)) := by
  rfl

/-- The internal grading shift functor `(k)` on `D_I^m(C)`. -/
noncomputable def internalShiftFunctor (I : Set Λ) (hI : IsOrderLocallyClosed I) (k : ℤ) :
    O.MixedDerivedCategory I hI ⥤ O.MixedDerivedCategory I hI :=
  mapBoundedHomotopyCategory (CategoryTheory.shiftFunctor (O.LocallyClosedQuotient I hI) k)

theorem internalShiftFunctor_def (I : Set Λ) (hI : IsOrderLocallyClosed I) (k : ℤ) :
    O.internalShiftFunctor I hI k =
      mapBoundedHomotopyCategory
        (CategoryTheory.shiftFunctor (O.LocallyClosedQuotient I hI) k) := by
  rfl

/-- The Tate twist functor `⟨k⟩ := [k](-k)` on `D_I^m(C)`. -/
noncomputable def tateTwistFunctor (I : Set Λ) (hI : IsOrderLocallyClosed I) (k : ℤ) :
    O.MixedDerivedCategory I hI ⥤ O.MixedDerivedCategory I hI :=
  CategoryTheory.shiftFunctor (O.MixedDerivedCategory I hI) k ⋙ O.internalShiftFunctor I hI (-k)

theorem tateTwistFunctor_def (I : Set Λ) (hI : IsOrderLocallyClosed I) (k : ℤ) :
    O.tateTwistFunctor I hI k =
      CategoryTheory.shiftFunctor (O.MixedDerivedCategory I hI) k ⋙
        O.internalShiftFunctor I hI (-k) := by
  rfl

/-- For an order-closed subset `I ⊆ Λ`, the quotient `C_I^{∘,⊕}` has trivial ideal and maps
canonically into `C^{∘,⊕}`. -/
noncomputable def closedQuotientToTotalHull {I : Set Λ} (hI : IsOrderClosed I) :
    O.LocallyClosedQuotient I (isOrderLocallyClosed_of_closed hI) ⥤ GradedAdditiveHull 𝒜 C :=
  (O.closedCellularIdeal (orderClosure I)
    (isOrderClosed_orderClosure_sdiff (isOrderLocallyClosed_of_closed hI))).lift
      (O.closedHullInclusion (orderClosure I))
      (by
        intro M N f hf
        rw [O.mem_closedCellularIdeal_iff] at hf
        rw [Functor.mem_kerIdeal_hom]
        ext i j
        have hij := hf i j
        have hempty : orderClosure I \ I = ∅ := by
          rw [orderClosure_eq_self_of_closed hI, Set.sdiff_self]
        rw [hempty, O.doubleLeafSpan_empty, Submodule.mem_bot] at hij
        exact hij)

/-- Definitional unfolding of `closedQuotientToTotalHull`. -/
theorem closedQuotientToTotalHull_def {I : Set Λ} (hI : IsOrderClosed I) :
    O.closedQuotientToTotalHull hI =
      (O.closedCellularIdeal (orderClosure I)
        (isOrderClosed_orderClosure_sdiff (isOrderLocallyClosed_of_closed hI))).lift
          (O.closedHullInclusion (orderClosure I))
          (by
            intro M N f hf
            rw [O.mem_closedCellularIdeal_iff] at hf
            rw [Functor.mem_kerIdeal_hom]
            ext i j
            have hij := hf i j
            have hempty : orderClosure I \ I = ∅ := by
              rw [orderClosure_eq_self_of_closed hI, Set.sdiff_self]
            rw [hempty, O.doubleLeafSpan_empty, Submodule.mem_bot] at hij
            exact hij) := by
  rfl

@[simp]
theorem closedQuotientToTotalHull_comp {I : Set Λ} (hI : IsOrderClosed I) :
    (O.closedCellularIdeal (orderClosure I)
      (isOrderClosed_orderClosure_sdiff (isOrderLocallyClosed_of_closed hI))).quotientFunctor ⋙
        O.closedQuotientToTotalHull hI = O.closedHullInclusion (orderClosure I) := by
  rfl

instance instAdditive_closedQuotientToTotalHull {I : Set Λ} (hI : IsOrderClosed I) :
    (O.closedQuotientToTotalHull hI).Additive := by
  unfold closedQuotientToTotalHull
  infer_instance

/-- The canonical functor `D_I^m(C) ⥤ D^m(C)` for an order-closed subset `I ⊆ Λ`. -/
noncomputable def closedMixedToTotalMixed {I : Set Λ} (hI : IsOrderClosed I) :
    O.MixedDerivedCategory I (isOrderLocallyClosed_of_closed hI) ⥤ O.TotalMixedDerivedCategory :=
  mapBoundedHomotopyCategory (O.closedQuotientToTotalHull hI)

theorem closedMixedToTotalMixed_def {I : Set Λ} (hI : IsOrderClosed I) :
    O.closedMixedToTotalMixed hI =
      mapBoundedHomotopyCategory (O.closedQuotientToTotalHull hI) := by
  rfl

/-- The generation assumption: every object `X : C` viewed in `D^m(C)` is isomorphic to an object
in the image of `D_I^m(C) ⥤ D^m(C)` for some finite order-closed subset `I ⊆ Λ`. -/
def HasGenerationAssumption : Prop :=
  ∀ X : C, ∃ (I : Set Λ) (_ : I.Finite) (hI : IsOrderClosed I)
    (Y : O.MixedDerivedCategory I (isOrderLocallyClosed_of_closed hI)),
    Nonempty ((O.closedMixedToTotalMixed hI).obj Y ≅ O.objToTotalMixedDerived X 0)

theorem hasGenerationAssumption_def :
    O.HasGenerationAssumption =
      ∀ X : C, ∃ (I : Set Λ) (_ : I.Finite) (hI : IsOrderClosed I)
        (Y : O.MixedDerivedCategory I (isOrderLocallyClosed_of_closed hI)),
        Nonempty ((O.closedMixedToTotalMixed hI).obj Y ≅ O.objToTotalMixedDerived X 0) := by rfl

theorem hasGenerationAssumption_iff :
    O.HasGenerationAssumption ↔
      ∀ X : C, ∃ (I : Set Λ) (_ : I.Finite) (hI : IsOrderClosed I)
        (Y : O.MixedDerivedCategory I (isOrderLocallyClosed_of_closed hI)),
        Nonempty ((O.closedMixedToTotalMixed hI).obj Y ≅ O.objToTotalMixedDerived X 0) :=
  Iff.rfl

/-- Closed inclusion functor `C_J^{∘,⊕} ⥤ C_I^{∘,⊕}` when `J ⊆ I` satisfies
`orderClosure J \ J ⊆ orderClosure I \ I` (in particular, whenever `J` is closed in `I`). -/
noncomputable def closedInclusionQuotient {I J : Set Λ} (hI : IsOrderLocallyClosed I)
    (hJ : IsOrderLocallyClosed J) (hJI : J ⊆ I)
    (hdiff : orderClosure J \ J ⊆ orderClosure I \ I) :
    O.LocallyClosedQuotient J hJ ⥤ O.LocallyClosedQuotient I hI :=
  let inclShift : O.ClosedShiftCat (orderClosure J) ⥤ O.ClosedShiftCat (orderClosure I) :=
    ObjectProperty.lift _ (O.reducedShiftProp (orderClosure J)).ι fun X ↦
      ⟨X.property.1, orderClosure_mono hJI X.property.2⟩
  have : inclShift.Additive := { map_add := by intros; ext; rfl }
  have : inclShift.mapMat_.Additive := mapMat_additive inclShift
  (O.closedCellularIdeal (orderClosure J) (isOrderClosed_orderClosure_sdiff hJ)).map
    (O.closedCellularIdeal (orderClosure I) (isOrderClosed_orderClosure_sdiff hI))
    inclShift.mapMat_
    (by
      intro M N f hf
      rw [O.mem_closedCellularIdeal_iff] at hf
      rw [TauCeti.MorphismIdeal.mem_comap_hom, O.mem_closedCellularIdeal_iff]
      intro i j
      exact O.doubleLeafSpan_mono hdiff _ _ (hf i j))

/-- Definitional unfolding of `closedInclusionQuotient`. -/
theorem closedInclusionQuotient_def {I J : Set Λ} (hI : IsOrderLocallyClosed I)
    (hJ : IsOrderLocallyClosed J) (hJI : J ⊆ I)
    (hdiff : orderClosure J \ J ⊆ orderClosure I \ I) :
    O.closedInclusionQuotient hI hJ hJI hdiff =
      let inclShift : O.ClosedShiftCat (orderClosure J) ⥤ O.ClosedShiftCat (orderClosure I) :=
        ObjectProperty.lift _ (O.reducedShiftProp (orderClosure J)).ι fun X ↦ by
          rw [O.reducedShiftProp_iff]
          have hX := (O.reducedShiftProp_iff _ _).mp X.property
          exact ⟨hX.1, orderClosure_mono hJI hX.2⟩
      have : inclShift.mapMat_.Additive := ⟨by intros; ext i j; rfl⟩
      (O.closedCellularIdeal (orderClosure J) (isOrderClosed_orderClosure_sdiff hJ)).map
        (O.closedCellularIdeal (orderClosure I) (isOrderClosed_orderClosure_sdiff hI))
        inclShift.mapMat_
        (by
          intro M N f hf
          rw [O.mem_closedCellularIdeal_iff] at hf
          rw [TauCeti.MorphismIdeal.mem_comap_hom, O.mem_closedCellularIdeal_iff]
          intro i j
          exact O.doubleLeafSpan_mono hdiff _ _ (hf i j)) := by
  rfl

theorem closedInclusionQuotient_comp {I J : Set Λ} (hI : IsOrderLocallyClosed I)
    (hJ : IsOrderLocallyClosed J) (hJI : J ⊆ I)
    (hdiff : orderClosure J \ J ⊆ orderClosure I \ I) :
    (O.closedCellularIdeal (orderClosure J)
      (isOrderClosed_orderClosure_sdiff hJ)).quotientFunctor ⋙
      O.closedInclusionQuotient hI hJ hJI hdiff =
        (ObjectProperty.lift _ (O.reducedShiftProp (orderClosure J)).ι fun X ↦ by
          rw [O.reducedShiftProp_iff]
          have hX := (O.reducedShiftProp_iff _ _).mp X.property
          exact ⟨hX.1, orderClosure_mono hJI hX.2⟩).mapMat_ ⋙
          (O.closedCellularIdeal (orderClosure I)
            (isOrderClosed_orderClosure_sdiff hI)).quotientFunctor := by
  unfold closedInclusionQuotient
  let inclShift : O.ClosedShiftCat (orderClosure J) ⥤ O.ClosedShiftCat (orderClosure I) :=
    ObjectProperty.lift _ (O.reducedShiftProp (orderClosure J)).ι fun X ↦
      ⟨X.property.1, orderClosure_mono hJI X.property.2⟩
  have : inclShift.Additive := { map_add := by intros; ext; rfl }
  have : inclShift.mapMat_.Additive := mapMat_additive inclShift
  exact TauCeti.MorphismIdeal.quotientFunctor_comp_map _ _ inclShift.mapMat_ _

instance instAdditive_closedInclusionQuotient {I J : Set Λ} (hI : IsOrderLocallyClosed I)
    (hJ : IsOrderLocallyClosed J) (hJI : J ⊆ I)
    (hdiff : orderClosure J \ J ⊆ orderClosure I \ I) :
    (O.closedInclusionQuotient hI hJ hJI hdiff).Additive := by
  unfold closedInclusionQuotient
  infer_instance

/-- The closed pushforward functor `j_{J*}^I : D_J^m(C) ⥤ D_I^m(C)`. -/
noncomputable def closedPushforward {I J : Set Λ} (hI : IsOrderLocallyClosed I)
    (hJ : IsOrderLocallyClosed J) (hJI : J ⊆ I)
    (hdiff : orderClosure J \ J ⊆ orderClosure I \ I) :
    O.MixedDerivedCategory J hJ ⥤ O.MixedDerivedCategory I hI :=
  mapBoundedHomotopyCategory (O.closedInclusionQuotient hI hJ hJI hdiff)

theorem closedPushforward_def {I J : Set Λ} (hI : IsOrderLocallyClosed I)
    (hJ : IsOrderLocallyClosed J) (hJI : J ⊆ I)
    (hdiff : orderClosure J \ J ⊆ orderClosure I \ I) :
    O.closedPushforward hI hJ hJI hdiff =
      mapBoundedHomotopyCategory (O.closedInclusionQuotient hI hJ hJI hdiff) := by
  rfl

/-- For `lam ∈ I`, the open restriction functor `C_{I ∩ {≤ lam}}^{∘,⊕} ⥤ C_{{lam}}^{∘,⊕}` induced
by quotienting out the ideal of strata strictly below `lam`. -/
noncomputable def stratumRestrictionQuotient {I : Set Λ} (hI : IsOrderLocallyClosed I)
    {lam : Λ} (hlam : lam ∈ I) :
    O.LocallyClosedQuotient (I ∩ Set.Iic lam)
      (isOrderLocallyClosed_inter hI (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))) ⥤
      O.LocallyClosedQuotient {lam} (isOrderLocallyClosed_singleton lam) :=
  let J := I ∩ Set.Iic lam
  have hcl : orderClosure J ⊆ orderClosure ({lam} : Set Λ) := by
    rw [orderClosure_inter_Iic hlam, orderClosure_singleton]
  let inclShift : O.ClosedShiftCat (orderClosure J) ⥤ O.ClosedShiftCat (orderClosure {lam}) :=
    ObjectProperty.lift _ (O.reducedShiftProp (orderClosure J)).ι fun X ↦
      ⟨X.property.1, hcl X.property.2⟩
  have : inclShift.Additive := { map_add := by intros; ext; rfl }
  have : inclShift.mapMat_.Additive := mapMat_additive inclShift
  (O.closedCellularIdeal (orderClosure J)
    (isOrderClosed_orderClosure_sdiff
      (isOrderLocallyClosed_inter hI (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))))).map
    (O.closedCellularIdeal (orderClosure {lam})
      (isOrderClosed_orderClosure_sdiff (isOrderLocallyClosed_singleton lam)))
    inclShift.mapMat_
    (by
      intro M N f hf
      rw [O.mem_closedCellularIdeal_iff] at hf
      rw [TauCeti.MorphismIdeal.mem_comap_hom, O.mem_closedCellularIdeal_iff]
      intro i j
      refine O.doubleLeafSpan_mono ?_ _ _ (hf i j)
      intro x hx
      refine ⟨hcl hx.1, ?_⟩
      intro hxlam
      rw [Set.mem_singleton_iff] at hxlam
      subst hxlam
      exact hx.2 ⟨hlam, le_rfl⟩)

/-- Definitional unfolding of `stratumRestrictionQuotient`. -/
theorem stratumRestrictionQuotient_def {I : Set Λ} (hI : IsOrderLocallyClosed I)
    {lam : Λ} (hlam : lam ∈ I) :
    O.stratumRestrictionQuotient hI hlam =
      let J := I ∩ Set.Iic lam
      have hcl : orderClosure J ⊆ orderClosure ({lam} : Set Λ) := by
        rw [orderClosure_inter_Iic hlam, orderClosure_singleton]
      let inclShift : O.ClosedShiftCat (orderClosure J) ⥤ O.ClosedShiftCat (orderClosure {lam}) :=
        ObjectProperty.lift _ (O.reducedShiftProp (orderClosure J)).ι fun X ↦ by
          rw [O.reducedShiftProp_iff]
          have hX := (O.reducedShiftProp_iff _ _).mp X.property
          exact ⟨hX.1, hcl hX.2⟩
      have : inclShift.mapMat_.Additive := ⟨by intros; ext i j; rfl⟩
      (O.closedCellularIdeal (orderClosure J)
        (isOrderClosed_orderClosure_sdiff
          (isOrderLocallyClosed_inter hI
            (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))))).map
        (O.closedCellularIdeal (orderClosure {lam})
          (isOrderClosed_orderClosure_sdiff (isOrderLocallyClosed_singleton lam)))
        inclShift.mapMat_
        (by
          intro M N f hf
          rw [O.mem_closedCellularIdeal_iff] at hf
          rw [TauCeti.MorphismIdeal.mem_comap_hom, O.mem_closedCellularIdeal_iff]
          intro i j
          refine O.doubleLeafSpan_mono ?_ _ _ (hf i j)
          intro x hx
          refine ⟨hcl hx.1, ?_⟩
          intro hxlam
          rw [Set.mem_singleton_iff] at hxlam
          subst hxlam
          exact hx.2 ⟨hlam, le_rfl⟩) := by
  rfl

theorem stratumRestrictionQuotient_comp {I : Set Λ} (hI : IsOrderLocallyClosed I)
    {lam : Λ} (hlam : lam ∈ I) :
    (O.closedCellularIdeal (orderClosure (I ∩ Set.Iic lam))
      (isOrderClosed_orderClosure_sdiff
        (isOrderLocallyClosed_inter hI
          (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))))).quotientFunctor ⋙
      O.stratumRestrictionQuotient hI hlam =
        (ObjectProperty.lift _ (O.reducedShiftProp (orderClosure (I ∩ Set.Iic lam))).ι fun X ↦ by
          rw [O.reducedShiftProp_iff]
          have hX := (O.reducedShiftProp_iff _ _).mp X.property
          have hcl : orderClosure (I ∩ Set.Iic lam) ⊆ orderClosure ({lam} : Set Λ) := by
            rw [orderClosure_inter_Iic hlam, orderClosure_singleton]
          exact ⟨hX.1, hcl hX.2⟩).mapMat_ ⋙
          (O.closedCellularIdeal (orderClosure {lam})
            (isOrderClosed_orderClosure_sdiff
              (isOrderLocallyClosed_singleton lam))).quotientFunctor := by
  unfold stratumRestrictionQuotient
  have hcl : orderClosure (I ∩ Set.Iic lam) ⊆ orderClosure ({lam} : Set Λ) := by
    rw [orderClosure_inter_Iic hlam, orderClosure_singleton]
  let inclShift : O.ClosedShiftCat (orderClosure (I ∩ Set.Iic lam)) ⥤
      O.ClosedShiftCat (orderClosure {lam}) :=
    ObjectProperty.lift _ (O.reducedShiftProp (orderClosure (I ∩ Set.Iic lam))).ι fun X ↦
      ⟨X.property.1, hcl X.property.2⟩
  have : inclShift.Additive := { map_add := by intros; ext; rfl }
  have : inclShift.mapMat_.Additive := mapMat_additive inclShift
  exact TauCeti.MorphismIdeal.quotientFunctor_comp_map _ _ inclShift.mapMat_ _

instance instAdditive_stratumRestrictionQuotient {I : Set Λ} (hI : IsOrderLocallyClosed I)
    {lam : Λ} (hlam : lam ∈ I) :
    (O.stratumRestrictionQuotient hI hlam).Additive := by
  unfold stratumRestrictionQuotient
  infer_instance

/-- The open restriction functor `j_lam^{I ∩ {≤ lam} *} : D_{I ∩ {≤ lam}}^m(C) ⥤ D_{{lam}}^m(C)`. -/
noncomputable def stratumRestriction {I : Set Λ} (hI : IsOrderLocallyClosed I)
    {lam : Λ} (hlam : lam ∈ I) :
    O.MixedDerivedCategory (I ∩ Set.Iic lam)
      (isOrderLocallyClosed_inter hI (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))) ⥤
      O.MixedDerivedCategory {lam} (isOrderLocallyClosed_singleton lam) :=
  mapBoundedHomotopyCategory (O.stratumRestrictionQuotient hI hlam)

theorem stratumRestriction_def {I : Set Λ} (hI : IsOrderLocallyClosed I)
    {lam : Λ} (hlam : lam ∈ I) :
    O.stratumRestriction hI hlam =
      mapBoundedHomotopyCategory (O.stratumRestrictionQuotient hI hlam) := by
  rfl

/-- Boundary inclusion for a stratum slice `I ∩ {≤ lam}` when `lam ∈ I`. -/
theorem orderClosure_inter_Iic_sdiff_subset {I : Set Λ} {lam : Λ} (hlam : lam ∈ I) :
    orderClosure (I ∩ Set.Iic lam) \ (I ∩ Set.Iic lam) ⊆ orderClosure I \ I := by
  intro x ⟨hxcl, hxn⟩
  refine ⟨orderClosure_mono Set.inter_subset_left hxcl, fun hxI ↦ hxn ⟨hxI, ?_⟩⟩
  rw [orderClosure_inter_Iic hlam] at hxcl
  exact hxcl

/-- Universal-property predicate for a standard object `Δ_lam^I` in `D_I^m(C)`: an object
isomorphic to the closed pushforward from `I ∩ {≤ lam}` of a left-adjoint value of
`stratumRestriction` on `reducedObj lam`. -/
def IsStandardObj {I : Set Λ} (hI : IsOrderLocallyClosed I) (lam : Λ) (hlam : lam ∈ I)
    (X : O.MixedDerivedCategory I hI) : Prop :=
  let hJ := isOrderLocallyClosed_inter hI (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))
  let iLowerStar := O.closedPushforward hI hJ Set.inter_subset_left
    (orderClosure_inter_Iic_sdiff_subset hlam)
  let uUpperStar := O.stratumRestriction hI hlam
  let lamObj := O.stratumToMixedDerived {lam} (isOrderLocallyClosed_singleton lam) lam rfl 0
  ∃ (D : O.MixedDerivedCategory (I ∩ Set.Iic lam) hJ) (η : lamObj ⟶ uUpperStar.obj D),
    (∀ Y, Function.Bijective fun f : D ⟶ Y ↦ η ≫ uUpperStar.map f) ∧
      Nonempty (iLowerStar.obj D ≅ X)

/-- Universal-property predicate for a costandard object `∇_lam^I` in `D_I^m(C)`: an object
isomorphic to the closed pushforward from `I ∩ {≤ lam}` of a right-adjoint value of
`stratumRestriction` on `reducedObj lam`. -/
def IsCostandardObj {I : Set Λ} (hI : IsOrderLocallyClosed I) (lam : Λ) (hlam : lam ∈ I)
    (X : O.MixedDerivedCategory I hI) : Prop :=
  let hJ := isOrderLocallyClosed_inter hI (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))
  let iLowerStar := O.closedPushforward hI hJ Set.inter_subset_left
    (orderClosure_inter_Iic_sdiff_subset hlam)
  let uUpperStar := O.stratumRestriction hI hlam
  let lamObj := O.stratumToMixedDerived {lam} (isOrderLocallyClosed_singleton lam) lam rfl 0
  ∃ (N : O.MixedDerivedCategory (I ∩ Set.Iic lam) hJ) (ε : uUpperStar.obj N ⟶ lamObj),
    (∀ Y, Function.Bijective fun f : Y ⟶ N ↦ uUpperStar.map f ≫ ε) ∧
      Nonempty (iLowerStar.obj N ≅ X)

theorem isStandardObj_def {I : Set Λ} (hI : IsOrderLocallyClosed I) (lam : Λ) (hlam : lam ∈ I)
    (X : O.MixedDerivedCategory I hI) :
    O.IsStandardObj hI lam hlam X =
      let hJ := isOrderLocallyClosed_inter hI
        (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))
      let iLowerStar := O.closedPushforward hI hJ Set.inter_subset_left
        (orderClosure_inter_Iic_sdiff_subset hlam)
      let uUpperStar := O.stratumRestriction hI hlam
      let lamObj := O.stratumToMixedDerived {lam} (isOrderLocallyClosed_singleton lam) lam rfl 0
      ∃ (D : O.MixedDerivedCategory (I ∩ Set.Iic lam) hJ) (η : lamObj ⟶ uUpperStar.obj D),
        (∀ Y, Function.Bijective fun f : D ⟶ Y ↦ η ≫ uUpperStar.map f) ∧
          Nonempty (iLowerStar.obj D ≅ X) := by rfl

theorem isCostandardObj_def {I : Set Λ} (hI : IsOrderLocallyClosed I) (lam : Λ) (hlam : lam ∈ I)
    (X : O.MixedDerivedCategory I hI) :
    O.IsCostandardObj hI lam hlam X =
      let hJ := isOrderLocallyClosed_inter hI
        (isOrderLocallyClosed_of_closed (isOrderClosed_Iic lam))
      let iLowerStar := O.closedPushforward hI hJ Set.inter_subset_left
        (orderClosure_inter_Iic_sdiff_subset hlam)
      let uUpperStar := O.stratumRestriction hI hlam
      let lamObj := O.stratumToMixedDerived {lam} (isOrderLocallyClosed_singleton lam) lam rfl 0
      ∃ (N : O.MixedDerivedCategory (I ∩ Set.Iic lam) hJ) (ε : uUpperStar.obj N ⟶ lamObj),
        (∀ Y, Function.Bijective fun f : Y ⟶ N ↦ uUpperStar.map f ≫ ε) ∧
          Nonempty (iLowerStar.obj N ≅ X) := by rfl

/-- Any two standard objects for the same stratum `lam ∈ I` are isomorphic. -/
theorem IsStandardObj.nonempty_iso {I : Set Λ} {hI : IsOrderLocallyClosed I}
    {lam : Λ} {hlam : lam ∈ I} {X₁ X₂ : O.MixedDerivedCategory I hI}
    (h₁ : O.IsStandardObj hI lam hlam X₁) (h₂ : O.IsStandardObj hI lam hlam X₂) :
    Nonempty (X₁ ≅ X₂) := by
  rcases h₁ with ⟨D₁, η₁, hbij₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨D₂, η₂, hbij₂, ⟨e₂⟩⟩
  obtain ⟨f, hf⟩ := (hbij₁ D₂).2 η₂
  obtain ⟨g, hg⟩ := (hbij₂ D₁).2 η₁
  have hfg : f ≫ g = 𝟙 D₁ := (hbij₁ D₁).1 <| by
    simp [Functor.map_comp, ← Category.assoc, hf, hg]
  have hgf : g ≫ f = 𝟙 D₂ := (hbij₂ D₂).1 <| by
    simp [Functor.map_comp, ← Category.assoc, hg, hf]
  let isoD : D₁ ≅ D₂ := ⟨f, g, hfg, hgf⟩
  exact ⟨e₁.symm ≪≫ (O.closedPushforward hI _ Set.inter_subset_left
    (orderClosure_inter_Iic_sdiff_subset hlam)).mapIso isoD ≪≫ e₂⟩

/-- Any two costandard objects for the same stratum `lam ∈ I` are isomorphic. -/
theorem IsCostandardObj.nonempty_iso {I : Set Λ} {hI : IsOrderLocallyClosed I}
    {lam : Λ} {hlam : lam ∈ I} {X₁ X₂ : O.MixedDerivedCategory I hI}
    (h₁ : O.IsCostandardObj hI lam hlam X₁) (h₂ : O.IsCostandardObj hI lam hlam X₂) :
    Nonempty (X₁ ≅ X₂) := by
  rcases h₁ with ⟨N₁, ε₁, hbij₁, ⟨e₁⟩⟩
  rcases h₂ with ⟨N₂, ε₂, hbij₂, ⟨e₂⟩⟩
  obtain ⟨f, hf⟩ := (hbij₂ N₁).2 ε₁
  obtain ⟨g, hg⟩ := (hbij₁ N₂).2 ε₂
  have hfg : f ≫ g = 𝟙 N₁ := (hbij₁ N₁).1 <| by
    simp [Functor.map_comp, Category.assoc, hg, hf]
  have hgf : g ≫ f = 𝟙 N₂ := (hbij₂ N₂).1 <| by
    simp [Functor.map_comp, Category.assoc, hf, hg]
  let isoN : N₁ ≅ N₂ := ⟨f, g, hfg, hgf⟩
  exact ⟨e₁.symm ≪≫ (O.closedPushforward hI _ Set.inter_subset_left
    (orderClosure_inter_Iic_sdiff_subset hlam)).mapIso isoN ≪≫ e₂⟩

end ObjectAdaptedCellularCategory

end OACC

/-! ### 5. Concrete nontrivial witness on `SingleObj ℤ` over `Unit` -/

section TrivialIntExample

/-- The trivial `ℤ`-grading on `ℤ`, concentrated in degree `0`. -/
def trivialIntGrading : ℤ → AddSubgroup ℤ :=
  fun n ↦ if n = 0 then ⊤ else ⊥

theorem trivialIntGrading_def :
    trivialIntGrading = fun n : ℤ ↦ if n = 0 then ⊤ else ⊥ := by rfl

@[simp]
theorem trivialIntGrading_zero : trivialIntGrading 0 = ⊤ := by
  rw [trivialIntGrading_def]
  simp

@[simp]
theorem trivialIntGrading_of_ne_zero {n : ℤ} (hn : n ≠ 0) : trivialIntGrading n = ⊥ := by
  rw [trivialIntGrading_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hn

instance instGradedRingTrivialIntGrading : GradedRing trivialIntGrading where
  one_mem := by simp
  mul_mem {i j} a b ha hb := by
    by_cases hi : i = 0
    · by_cases hj : j = 0
      · subst hi; subst hj; simp
      · have hb0 : b = 0 :=
          AddSubgroup.mem_bot.mp (trivialIntGrading_of_ne_zero hj ▸ hb)
        subst hb0; simp
    · have ha0 : a = 0 :=
        AddSubgroup.mem_bot.mp (trivialIntGrading_of_ne_zero hi ▸ ha)
      subst ha0; simp
  decompose' z := DirectSum.of (fun n ↦ trivialIntGrading n) 0 ⟨z, by simp⟩
  left_inv z := by simp
  right_inv x := by
    let dec : ℤ →+ DirectSum ℤ (fun n ↦ trivialIntGrading n) :=
      { toFun := fun z ↦ DirectSum.of (fun n ↦ trivialIntGrading n) 0 ⟨z, by simp⟩
        map_zero' := (DirectSum.of (fun n ↦ trivialIntGrading n) 0).map_zero
        map_add' := fun a b ↦
          (DirectSum.of (fun n ↦ trivialIntGrading n) 0).map_add ⟨a, by simp⟩ ⟨b, by simp⟩ }
    change (dec.comp (DirectSum.coeAddMonoidHom trivialIntGrading)) x = (AddMonoidHom.id _) x
    refine DFunLike.congr_fun (DirectSum.addHom_ext fun i y ↦ ?_) x
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, DirectSum.coeAddMonoidHom_of,
      AddMonoidHom.id_apply]
    by_cases hi : i = 0
    · subst hi
      rfl
    · have hy : (y : ℤ) = 0 :=
        AddSubgroup.mem_bot.mp (trivialIntGrading_of_ne_zero hi ▸ y.2)
      have hy0 : y = 0 := Subtype.ext hy
      subst hy0
      simp only [ZeroMemClass.coe_zero, map_zero]

instance instGradedLinearCategorySingleObjInt :
    GradedLinearCategory trivialIntGrading (SingleObj ℤ) where
  homPiece _ _ := trivialIntGrading
  homDecomposition _ _ := instGradedRingTrivialIntGrading.toDecomposition
  gradedSMul _ _ :=
    { smul_mem := fun {i j} a b ha hb ↦
        instGradedRingTrivialIntGrading.toGradedMul.mul_mem ha hb }
  id_mem _ := by simp
  comp_mem {X Y Z m n f g} hf hg := by
    let f' : ℤ := f
    let g' : ℤ := g
    by_cases hm : m = 0
    · by_cases hn : n = 0
      · subst hm; subst hn; simp
      · have hg0 : g' = 0 :=
          AddSubgroup.mem_bot.mp (trivialIntGrading_of_ne_zero hn ▸ hg)
        change g' * f' ∈ trivialIntGrading (m + n)
        rw [hg0, zero_mul]
        exact (trivialIntGrading (m + n)).zero_mem
    · have hf0 : f' = 0 :=
        AddSubgroup.mem_bot.mp (trivialIntGrading_of_ne_zero hm ▸ hf)
      change g' * f' ∈ trivialIntGrading (m + n)
      rw [hf0, mul_zero]
      exact (trivialIntGrading (m + n)).zero_mem

private def singleObjIntDual : (SingleObj ℤ)ᵒᵖ ⥤ SingleObj ℤ where
  obj _ := SingleObj.star ℤ
  map f := f.unop
  map_id _ := rfl
  map_comp f g := by
    let a : ℤ := f.unop
    let b : ℤ := g.unop
    exact mul_comm a b

private instance : singleObjIntDual.Additive where
  map_add := rfl

private instance : singleObjIntDual.Linear ℤ where
  map_smul _ _ := rfl

private instance instUniqueSingleObjIntIdx : Unique (Σ _ : Unit, PUnit.{1} × PUnit.{1}) where
  default := ⟨(), PUnit.unit, PUnit.unit⟩
  uniq := fun ⟨(), PUnit.unit, PUnit.unit⟩ ↦ rfl

private noncomputable def singleObjIntBasis :
    Module.Basis (Σ _ : Unit, PUnit.{1} × PUnit.{1}) ℤ (SingleObj.star ℤ ⟶ SingleObj.star ℤ) :=
  Module.Basis.singleton (Σ _ : Unit, PUnit.{1} × PUnit.{1}) ℤ

/-- A concrete nontrivial object-adapted cellular category on `SingleObj ℤ` over the trivially
graded ring `ℤ` and singleton poset `Unit`. -/
noncomputable def trivialIntOACC :
    ObjectAdaptedCellularCategory.{0, 0, 0, 0, 0} trivialIntGrading (SingleObj ℤ) Unit where
  reducedObj _ := SingleObj.star ℤ
  eval _ := ()
  eval_reducedObj _ := rfl
  dual := singleObjIntDual
  dualAdditive := inferInstance
  dualLinear := inferInstance
  dual_obj _ := rfl
  dual_invol _ := by simp [singleObjIntDual]
  dual_homPiece {X Y n f} hf := by
    cases X
    cases Y
    simpa [singleObjIntDual, GradedLinearCategory.homPiece] using hf
  E _ _ := PUnit.{1}
  EBar _ _ := PUnit.{1}
  fintypeE _ _ := inferInstance
  fintypeEBar _ _ := inferInstance
  dualIndex _ _ := Equiv.refl PUnit.{1}
  le_eval_of_nonempty _ := le_rfl
  ll _ _ _ := 𝟙 (SingleObj.star ℤ)
  llDeg _ _ _ := 0
  ll_mem _ _ _ := by simp [GradedLinearCategory.homPiece]
  llBar _ _ _ := 𝟙 (SingleObj.star ℤ)
  llBarDeg _ _ _ := 0
  llBar_mem _ _ _ := by simp [GradedLinearCategory.homPiece]
  doubleLeafBasis _ _ := singleObjIntBasis
  doubleLeafBasis_apply _ _ p := by
    rw [singleObjIntBasis, Module.Basis.singleton_apply]
    change (1 : ℤ) = (1 : ℤ) * (1 : ℤ)
    simp
  dual_ll _ _ _ := by simp [singleObjIntDual]
  uniqueESelf _ := inferInstance
  ll_self _ := rfl
  llDeg_self _ := rfl
  leIdeal_comp_left _ {X Y Z} f {g} _ := by
    cases X
    cases Y
    cases Z
    have h1 : (1 : ℤ) ∈ Submodule.span ℤ
        {h : SingleObj.star ℤ ⟶ SingleObj.star ℤ |
          ∃ (mu : Unit) (_ : mu ≤ ()) (s : PUnit.{1}) (t : PUnit.{1}),
            h = 𝟙 (SingleObj.star ℤ) ≫ 𝟙 (SingleObj.star ℤ)} :=
      Submodule.subset_span ⟨(), le_rfl, PUnit.unit, PUnit.unit, by rfl⟩
    let c : ℤ := f ≫ g
    have h := Submodule.smul_mem _ c h1
    simpa [c] using h
  leIdeal_comp_right _ {X Y Z} {f} g _ := by
    cases X
    cases Y
    cases Z
    have h1 : (1 : ℤ) ∈ Submodule.span ℤ
        {h : SingleObj.star ℤ ⟶ SingleObj.star ℤ |
          ∃ (mu : Unit) (_ : mu ≤ ()) (s : PUnit.{1}) (t : PUnit.{1}),
            h = 𝟙 (SingleObj.star ℤ) ≫ 𝟙 (SingleObj.star ℤ)} :=
      Submodule.subset_span ⟨(), le_rfl, PUnit.unit, PUnit.unit, by rfl⟩
    let c : ℤ := f ≫ g
    have h := Submodule.smul_mem _ c h1
    simpa [c] using h

@[simp]
theorem trivialIntOACC_reducedObj (u : Unit) :
    trivialIntOACC.reducedObj u = SingleObj.star ℤ := by
  rfl

@[simp]
theorem trivialIntOACC_eval (X : SingleObj ℤ) :
    trivialIntOACC.eval X = () := by
  rfl

@[simp]
theorem trivialIntOACC_ll (X : SingleObj ℤ) (u : Unit) (e : trivialIntOACC.E X u) :
    trivialIntOACC.ll X u e = 𝟙 (SingleObj.star ℤ) := by
  rfl

@[simp]
theorem trivialIntOACC_llBar (u : Unit) (X : SingleObj ℤ) (e : trivialIntOACC.EBar u X) :
    trivialIntOACC.llBar u X e = 𝟙 (SingleObj.star ℤ) := by
  rfl

@[simp]
theorem trivialIntOACC_llDeg (X : SingleObj ℤ) (u : Unit) (e : trivialIntOACC.E X u) :
    trivialIntOACC.llDeg X u e = 0 := by
  rfl

@[simp]
theorem trivialIntOACC_llBarDeg (u : Unit) (X : SingleObj ℤ) (e : trivialIntOACC.EBar u X) :
    trivialIntOACC.llBarDeg u X e = 0 := by
  rfl

/-- Non-vacuity witness: the endomorphism ring of the unique object in `trivialIntOACC` is
nontrivial. -/
theorem nontrivial_end_trivialIntOACC :
    Nontrivial (trivialIntOACC.reducedObj () ⟶ trivialIntOACC.reducedObj ()) :=
  inferInstanceAs (Nontrivial ℤ)

/-- The unique object of `trivialIntOACC` is reduced. -/
theorem isReduced_trivialIntOACC (X : SingleObj ℤ) : trivialIntOACC.IsReduced X :=
  trivialIntOACC.isReduced_reducedObj ()

/-- Non-vacuity witness: `trivialIntOACC` satisfies `HasGenerationAssumption`. -/
theorem trivialIntOACC_hasGenerationAssumption :
    trivialIntOACC.HasGenerationAssumption := by
  rw [ObjectAdaptedCellularCategory.hasGenerationAssumption_iff]
  intro X
  let hI : IsOrderClosed (Set.univ : Set Unit) := by
    rw [isOrderClosed_def]
    intro _ _ _ _
    trivial
  let hIloc : IsOrderLocallyClosed (Set.univ : Set Unit) := isOrderLocallyClosed_of_closed hI
  refine ⟨Set.univ, Set.finite_univ, hI,
    trivialIntOACC.stratumToMixedDerived Set.univ hIloc () trivial 0, ⟨?_⟩⟩
  let F := trivialIntOACC.closedQuotientToTotalHull hI
  let q := (trivialIntOACC.closedCellularIdeal (orderClosure (Set.univ : Set Unit))
    (isOrderClosed_orderClosure_sdiff hIloc)).quotientFunctor
  let objC : trivialIntOACC.ClosedShiftCat (orderClosure (Set.univ : Set Unit)) :=
    ⟨⟨trivialIntOACC.reducedObj (), 0⟩,
      ⟨trivialIntOACC.isReduced_reducedObj (), by
        rw [trivialIntOACC.eval_reducedObj]
        exact subset_orderClosure Set.univ trivial⟩⟩
  have hobj : F.obj (q.obj ((Mat_.embedding _).obj objC)) =
      GradedAdditiveHull.ofObj (𝒜 := trivialIntGrading) X 0 := by
    cases X
    rw [GradedAdditiveHull.ofObj_def]
    rfl
  let x0 := q.obj ((Mat_.embedding _).obj objC)
  let eC := (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).app x0
  let e1 : ((trivialIntOACC.closedMixedToTotalMixed hI).obj
      (trivialIntOACC.stratumToMixedDerived Set.univ hIloc () trivial 0)).obj ≅
      (HomotopyCategory.quotient _ _).obj
        ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
          ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj x0)) :=
    ((F.mapHomotopyCategory (ComplexShape.up ℤ)).mapIso
      ((TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).app x0)).trans
      (eqToIso (by
        rw [← HomotopyCategory.quotient_obj_singleFunctors_obj _ 0 x0]
        rfl))
  let e2 : (HomotopyCategory.quotient _ _).obj
      ((HomologicalComplex.single _ (ComplexShape.up ℤ) 0).obj
        (GradedAdditiveHull.ofObj (𝒜 := trivialIntGrading) X 0)) ≅
      (trivialIntOACC.objToTotalMixedDerived X 0).obj :=
    (eqToIso (HomotopyCategory.quotient_obj_singleFunctors_obj _ 0
      (GradedAdditiveHull.ofObj (𝒜 := trivialIntGrading) X 0))).trans
      ((TauCeti.HomotopyCategory.Bounded.singleFunctorCompιIso _ 0).app
        (GradedAdditiveHull.ofObj (𝒜 := trivialIntGrading) X 0)).symm
  let eH := e1.trans (((HomotopyCategory.quotient _ _).mapIso eC).trans
    ((((HomologicalComplex.single _ (ComplexShape.up ℤ) 0) ⋙
      HomotopyCategory.quotient _ _).mapIso (eqToIso hobj)).trans e2))
  exact
    { hom := ObjectProperty.homMk eH.hom
      inv := ObjectProperty.homMk eH.inv
      hom_inv_id := by
        apply ObjectProperty.hom_ext
        exact eH.hom_inv_id
      inv_hom_id := by
        apply ObjectProperty.hom_ext
        exact eH.inv_hom_id }

end TrivialIntExample

end CategoryTheory
