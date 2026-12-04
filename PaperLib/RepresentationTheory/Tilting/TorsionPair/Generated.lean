module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Orthogonal
public import TauCeti.CategoryTheory.Preadditive.AdditiveClosure.Basic

import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences

/-!
# Object-Generated and Cogenerated Classes

This module develops object-generated and cogenerated classes of objects over `Mathlib` and
`TauCeti` at natural categorical generality:

1. **Object-generated and cogenerated classes (`isGeneratedByObj`, `isCogeneratedByObj`)**:
   opposite duality, reflexivity, double-orthogonal inclusions, and closure under quotients,
   subobjects, zero objects, and binary products.
2. **Coproduct evaluation characterization (`evalSigmaDesc`,
   `isGeneratedByObj_iff_epi_evalSigmaDesc`)**: characterization of `T`-generation in preadditive
   categories via epimorphism of the canonical evaluation morphism `∐_{f : T ⟶ M} T ⟶ M`.
3. **Finitely generated and cogenerated classes (`isFinitelyGeneratedByObj`,
   `isFinitelyCogeneratedByObj`)**: containment of `TauCeti.additiveClosure`, hierarchy below
   `isGeneratedByObj`/`isCogeneratedByObj`, closure under quotients/subobjects, zero objects,
   and binary products, and conditional extension closure (`isGeneratedByObj_X₂_of_shortExact`).

## Main declarations

* `CategoryTheory.ObjectProperty.isGeneratedByObj`,
  `CategoryTheory.ObjectProperty.isCogeneratedByObj`,
  `CategoryTheory.ObjectProperty.isFinitelyGeneratedByObj`,
  `CategoryTheory.ObjectProperty.isFinitelyCogeneratedByObj`,
  `CategoryTheory.ObjectProperty.evalSigmaDesc`: generated/cogenerated classes and evaluation map.
* `CategoryTheory.ObjectProperty.isGeneratedByObj_iff_epi_evalSigmaDesc`: preadditive coproduct
  evaluation criterion for `T`-generation.
* `CategoryTheory.ObjectProperty.additiveClosure_le_isFinitelyGeneratedByObj`,
  `CategoryTheory.ObjectProperty.isFinitelyGeneratedByObj_le_isGeneratedByObj`,
  `CategoryTheory.ObjectProperty.isGeneratedByObj_le_leftOrthogonal_rightOrthogonal`,
  `CategoryTheory.ObjectProperty.additiveClosure_le_isFinitelyCogeneratedByObj`,
  `CategoryTheory.ObjectProperty.isFinitelyCogeneratedByObj_le_isCogeneratedByObj`,
  `CategoryTheory.ObjectProperty.isCogeneratedByObj_le_rightOrthogonal_leftOrthogonal`:
  generation and cogeneration hierarchies.
* `CategoryTheory.ObjectProperty.isGeneratedByObj_X₂_of_shortExact`: conditional extension closure
  under vanishing `Ext¹(T, S.X₁)`.
-/

@[expose] public section

universe w v u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
open scoped ZeroObject

namespace CategoryTheory.ObjectProperty

section ZeroMorphisms

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- In a category with zero morphisms, `isGeneratedByObj T` holds for `M` when every nonzero
morphism out of `M` has nonzero precomposition with some morphism `T ⟶ M`. -/
def isGeneratedByObj (T : C) : ObjectProperty C :=
  fun M ↦ ∀ ⦃Y : C⦄ (g : M ⟶ Y), g ≠ 0 → ∃ f : T ⟶ M, f ≫ g ≠ 0

/-- Definitional equation for `isGeneratedByObj`. -/
lemma isGeneratedByObj_def (T : C) :
    isGeneratedByObj T =
      fun M ↦ ∀ ⦃Y : C⦄ (g : M ⟶ Y), g ≠ 0 → ∃ f : T ⟶ M, f ≫ g ≠ 0 := rfl

/-- Membership characterization for `isGeneratedByObj T`. -/
@[simp, grind =]
lemma isGeneratedByObj_iff (T M : C) :
    isGeneratedByObj T M ↔
      ∀ ⦃Y : C⦄ (g : M ⟶ Y), g ≠ 0 → ∃ f : T ⟶ M, f ≫ g ≠ 0 := Iff.rfl

/-- In a category with zero morphisms, `isCogeneratedByObj X` holds for `M` when every nonzero
morphism into `M` has nonzero postcomposition with some morphism `M ⟶ X`. -/
def isCogeneratedByObj (X : C) : ObjectProperty C :=
  fun M ↦ ∀ ⦃W : C⦄ (g : W ⟶ M), g ≠ 0 → ∃ f : M ⟶ X, g ≫ f ≠ 0

/-- Definitional equation for `isCogeneratedByObj`. -/
lemma isCogeneratedByObj_def (X : C) :
    isCogeneratedByObj X =
      fun M ↦ ∀ ⦃W : C⦄ (g : W ⟶ M), g ≠ 0 → ∃ f : M ⟶ X, g ≫ f ≠ 0 := rfl

/-- Membership characterization for `isCogeneratedByObj X`. -/
@[simp, grind =]
lemma isCogeneratedByObj_iff (X M : C) :
    isCogeneratedByObj X M ↔
      ∀ ⦃W : C⦄ (g : W ⟶ M), g ≠ 0 → ∃ f : M ⟶ X, g ≫ f ≠ 0 := Iff.rfl

/-- Cogeneration in `C` is equivalent to generation in `Cᵒᵖ`. -/
lemma isCogeneratedByObj_iff_op (X M : C) :
    isCogeneratedByObj X M ↔ isGeneratedByObj (op X) (op M) :=
  ⟨fun h _ g hg ↦ let ⟨f, hf⟩ := h g.unop (fun h0 ↦ hg (Quiver.Hom.unop_inj h0))
    ⟨f.op, fun h0 ↦ hf (Quiver.Hom.op_inj h0)⟩,
   fun h _ g hg ↦ let ⟨f, hf⟩ := h g.op (fun h0 ↦ hg (Quiver.Hom.op_inj h0))
    ⟨f.unop, fun h0 ↦ hf (Quiver.Hom.unop_inj h0)⟩⟩

/-- Generation in `C` is equivalent to cogeneration in `Cᵒᵖ`. -/
lemma isGeneratedByObj_iff_op (T M : C) :
    isGeneratedByObj T M ↔ isCogeneratedByObj (op T) (op M) :=
  ⟨fun h _ g hg ↦ let ⟨f, hf⟩ := h g.unop (fun h0 ↦ hg (Quiver.Hom.unop_inj h0))
    ⟨f.op, fun h0 ↦ hf (Quiver.Hom.op_inj h0)⟩,
   fun h _ g hg ↦ let ⟨f, hf⟩ := h g.op (fun h0 ↦ hg (Quiver.Hom.op_inj h0))
    ⟨f.unop, fun h0 ↦ hf (Quiver.Hom.unop_inj h0)⟩⟩

/-- Every object is generated by itself. -/
lemma isGeneratedByObj_self (T : C) : isGeneratedByObj T T :=
  fun _ g hg ↦ ⟨𝟙 T, by simpa using hg⟩

/-- Every object is cogenerated by itself. -/
lemma isCogeneratedByObj_self (X : C) : isCogeneratedByObj X X :=
  fun _ g hg ↦ ⟨𝟙 X, by simpa using hg⟩

/-- Every `T`-generated object lies in the left orthogonal of `(singleton T).rightOrthogonal`. -/
theorem isGeneratedByObj_le_leftOrthogonal_rightOrthogonal (T : C) :
    isGeneratedByObj T ≤ (singleton T).rightOrthogonal.leftOrthogonal :=
  fun _ hM _ g hY ↦ by_contra fun hg ↦
    let ⟨f, hf⟩ := hM g hg; hf (hY (f ≫ g) ((singleton_iff T T).mpr rfl))

/-- Every `X`-cogenerated object lies in the right orthogonal of `(singleton X).leftOrthogonal`. -/
theorem isCogeneratedByObj_le_rightOrthogonal_leftOrthogonal (X : C) :
    isCogeneratedByObj X ≤ (singleton X).leftOrthogonal.rightOrthogonal :=
  fun _ hM _ g hW ↦ by_contra fun hg ↦
    let ⟨f, hf⟩ := hM g hg; hf (hW (g ≫ f) ((singleton_iff X X).mpr rfl))

/-- `isGeneratedByObj T` is closed under quotients. -/
instance instIsClosedUnderQuotientsIsGeneratedByObj (T : C) :
    (isGeneratedByObj T).IsClosedUnderQuotients where
  prop_of_epi p _ hM _ g hg :=
    let ⟨f, hf⟩ := hM (p ≫ g) fun h0 ↦ hg ((cancel_epi p).mp (by simpa using h0))
    ⟨f ≫ p, by simpa [Category.assoc] using hf⟩

/-- `isCogeneratedByObj X` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsIsCogeneratedByObj (X : C) :
    (isCogeneratedByObj X).IsClosedUnderSubobjects where
  prop_of_mono i _ hM _ g hg :=
    let ⟨f, hf⟩ := hM (g ≫ i) fun h0 ↦ hg ((cancel_mono i).mp (by simpa using h0))
    ⟨i ≫ f, by simpa [Category.assoc] using hf⟩

/-- `isGeneratedByObj T` contains all zero objects when `C` has a zero object. -/
instance instContainsZeroIsGeneratedByObj [HasZeroObject C] (T : C) :
    (isGeneratedByObj T).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero C, fun _ g hg ↦ False.elim (hg ((isZero_zero C).eq_of_src g 0))⟩

/-- `isCogeneratedByObj X` contains all zero objects when `C` has a zero object. -/
instance instContainsZeroIsCogeneratedByObj [HasZeroObject C] (X : C) :
    (isCogeneratedByObj X).ContainsZero where
  exists_zero :=
    ⟨0, isZero_zero C, fun _ g hg ↦ False.elim (hg ((isZero_zero C).eq_of_tgt g 0))⟩

end ZeroMorphisms

section CoproductEval

variable {C : Type u} [Category.{v} C]

/-- The canonical coproduct evaluation morphism `∐_{f : T ⟶ M} T ⟶ M`. -/
noncomputable def evalSigmaDesc (T M : C) [HasCoproduct fun _ : (T ⟶ M) ↦ T] :
    (∐ fun _ : (T ⟶ M) ↦ T) ⟶ M := Sigma.desc id

/-- Definitional equation for `evalSigmaDesc`. -/
lemma evalSigmaDesc_def (T M : C) [HasCoproduct fun _ : (T ⟶ M) ↦ T] :
    evalSigmaDesc T M = Sigma.desc id := rfl

/-- Precomposing `evalSigmaDesc T M` with the `f`-th coproduct inclusion yields `f`. -/
@[simp, grind =]
lemma ι_evalSigmaDesc (T M : C) [HasCoproduct fun _ : (T ⟶ M) ↦ T] (f : T ⟶ M) :
    Sigma.ι (fun _ : (T ⟶ M) ↦ T) f ≫ evalSigmaDesc T M = f := Sigma.ι_comp_desc id f

end CoproductEval

section PreadditiveEval

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- In a preadditive category where `evalSigmaDesc T M` has a cokernel, `M` is `T`-generated if and
only if `evalSigmaDesc T M` is an epimorphism. -/
theorem isGeneratedByObj_iff_epi_evalSigmaDesc (T M : C)
    [HasCoproduct fun _ : (T ⟶ M) ↦ T] [HasCokernel (evalSigmaDesc T M)] :
    isGeneratedByObj T M ↔ Epi (evalSigmaDesc T M) := by
  refine ⟨fun hM ↦ Preadditive.epi_of_cokernel_zero (by_contra fun hπ ↦ ?_),
    fun _ _ g hg ↦ ?_⟩
  · obtain ⟨f, hf⟩ := hM (cokernel.π (evalSigmaDesc T M)) hπ
    exact hf (by rw [← ι_evalSigmaDesc T M f, Category.assoc, cokernel.condition, comp_zero])
  · by_contra! hzero
    apply hg
    refine (cancel_epi (evalSigmaDesc T M)).mp (Sigma.hom_ext _ _ fun f ↦ ?_)
    rw [← Category.assoc, ι_evalSigmaDesc, hzero f, comp_zero, comp_zero]

end PreadditiveEval

section FiniteBiproducts

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- `isFinitelyGeneratedByObj T` holds for `M` when `M` receives an epimorphism from `T^{\oplus m}`.
-/
def isFinitelyGeneratedByObj [HasFiniteBiproducts C] (T : C) : ObjectProperty C :=
  fun M ↦ ∃ (m : ℕ) (π : (⨁ fun _ : Fin m ↦ T) ⟶ M), Epi π

/-- Definitional equation for `isFinitelyGeneratedByObj`. -/
lemma isFinitelyGeneratedByObj_def [HasFiniteBiproducts C] (T : C) :
    isFinitelyGeneratedByObj T =
      fun M ↦ ∃ (m : ℕ) (π : (⨁ fun _ : Fin m ↦ T) ⟶ M), Epi π := rfl

/-- Membership characterization for `isFinitelyGeneratedByObj T`. -/
@[simp, grind =]
lemma isFinitelyGeneratedByObj_iff [HasFiniteBiproducts C] (T M : C) :
    isFinitelyGeneratedByObj T M ↔
      ∃ (m : ℕ) (π : (⨁ fun _ : Fin m ↦ T) ⟶ M), Epi π := Iff.rfl

/-- `isFinitelyCogeneratedByObj X` holds for `M` when `M` embeds into `X^{\oplus m}`. -/
def isFinitelyCogeneratedByObj [HasFiniteBiproducts C] (X : C) : ObjectProperty C :=
  fun M ↦ ∃ (m : ℕ) (ι : M ⟶ ⨁ fun _ : Fin m ↦ X), Mono ι

/-- Definitional equation for `isFinitelyCogeneratedByObj`. -/
lemma isFinitelyCogeneratedByObj_def [HasFiniteBiproducts C] (X : C) :
    isFinitelyCogeneratedByObj X =
      fun M ↦ ∃ (m : ℕ) (ι : M ⟶ ⨁ fun _ : Fin m ↦ X), Mono ι := rfl

/-- Membership characterization for `isFinitelyCogeneratedByObj X`. -/
@[simp, grind =]
lemma isFinitelyCogeneratedByObj_iff [HasFiniteBiproducts C] (X M : C) :
    isFinitelyCogeneratedByObj X M ↔
      ∃ (m : ℕ) (ι : M ⟶ ⨁ fun _ : Fin m ↦ X), Mono ι := Iff.rfl

/-- Every object in `TauCeti.additiveClosure T` is finitely `T`-generated. -/
theorem additiveClosure_le_isFinitelyGeneratedByObj [HasFiniteBiproducts C] (T : C) :
    TauCeti.additiveClosure T ≤ isFinitelyGeneratedByObj T := fun _ hM ↦
  let ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hM
  ⟨m, r.r, ⟨fun _ _ h ↦ by simpa [reassoc_of% r.retract] using r.i ≫= h⟩⟩

/-- Every object in `TauCeti.additiveClosure X` is finitely `X`-cogenerated. -/
theorem additiveClosure_le_isFinitelyCogeneratedByObj [HasFiniteBiproducts C] (X : C) :
    TauCeti.additiveClosure X ≤ isFinitelyCogeneratedByObj X := fun _ hM ↦
  let ⟨m, ⟨r⟩⟩ := TauCeti.additiveClosure_iff.mp hM
  ⟨m, r.i, ⟨fun _ _ h ↦ by simpa [r.retract] using h =≫ r.r⟩⟩

/-- Every object is finitely generated by itself. -/
lemma isFinitelyGeneratedByObj_self [HasFiniteBiproducts C] (T : C) :
    isFinitelyGeneratedByObj T T :=
  additiveClosure_le_isFinitelyGeneratedByObj T T (TauCeti.additiveClosure_self T)

/-- Every object is finitely cogenerated by itself. -/
lemma isFinitelyCogeneratedByObj_self [HasFiniteBiproducts C] (X : C) :
    isFinitelyCogeneratedByObj X X :=
  additiveClosure_le_isFinitelyCogeneratedByObj X X (TauCeti.additiveClosure_self X)

/-- Every finitely `T`-generated object is `T`-generated. -/
theorem isFinitelyGeneratedByObj_le_isGeneratedByObj [HasFiniteBiproducts C] (T : C) :
    isFinitelyGeneratedByObj T ≤ isGeneratedByObj T := by
  rintro M ⟨m, π, _⟩ Y g hg
  have hπg : π ≫ g ≠ 0 := fun h0 ↦ hg ((cancel_epi π).mp (by simpa using h0))
  by_contra! hall
  exact hπg (by
    ext j; simpa [Category.assoc] using hall (biproduct.ι (fun _ : Fin m ↦ T) j ≫ π))

/-- Every finitely `X`-cogenerated object is `X`-cogenerated. -/
theorem isFinitelyCogeneratedByObj_le_isCogeneratedByObj [HasFiniteBiproducts C] (X : C) :
    isFinitelyCogeneratedByObj X ≤ isCogeneratedByObj X := by
  rintro M ⟨m, ι, _⟩ W g hg
  have hgι : g ≫ ι ≠ 0 := fun h0 ↦ hg ((cancel_mono ι).mp (by simpa using h0))
  by_contra! hall
  exact hgι (by
    ext j; simpa [Category.assoc] using hall (ι ≫ biproduct.π (fun _ : Fin m ↦ X) j))

/-- `isFinitelyGeneratedByObj T` is closed under quotients. -/
instance instIsClosedUnderQuotientsIsFinitelyGeneratedByObj [HasFiniteBiproducts C] (T : C) :
    (isFinitelyGeneratedByObj T).IsClosedUnderQuotients where
  prop_of_epi p _ := fun ⟨m, π, _⟩ ↦ ⟨m, π ≫ p, epi_comp π p⟩

/-- `isFinitelyCogeneratedByObj X` is closed under subobjects. -/
instance instIsClosedUnderSubobjectsIsFinitelyCogeneratedByObj [HasFiniteBiproducts C] (X : C) :
    (isFinitelyCogeneratedByObj X).IsClosedUnderSubobjects where
  prop_of_mono i _ := fun ⟨m, ι, _⟩ ↦ ⟨m, i ≫ ι, mono_comp i ι⟩

/-- `isFinitelyGeneratedByObj T` contains all zero objects. -/
instance instContainsZeroIsFinitelyGeneratedByObj [HasFiniteBiproducts C] (T : C) :
    (isFinitelyGeneratedByObj T).ContainsZero where
  exists_zero := ⟨_, TauCeti.isZero_biproduct_of_isEmpty (fun _ : Fin 0 ↦ T), 0, 𝟙 _,
    inferInstance⟩

/-- `isFinitelyCogeneratedByObj X` contains all zero objects. -/
instance instContainsZeroIsFinitelyCogeneratedByObj [HasFiniteBiproducts C] (X : C) :
    (isFinitelyCogeneratedByObj X).ContainsZero where
  exists_zero := ⟨_, TauCeti.isZero_biproduct_of_isEmpty (fun _ : Fin 0 ↦ X), 0, 𝟙 _,
    inferInstance⟩

/-- `isGeneratedByObj T` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsIsGeneratedByObj [HasBinaryBiproducts C] (T : C) :
    (isGeneratedByObj T).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ hA hB _ g hg ↦ by
    by_cases h1 : biprod.inl ≫ g ≠ 0
    · obtain ⟨f, hf⟩ := hA (biprod.inl ≫ g) h1
      exact ⟨f ≫ biprod.inl, by simpa [Category.assoc] using hf⟩
    · push Not at h1
      obtain ⟨f, hf⟩ := hB (biprod.inr ≫ g) fun h2 ↦ hg (by
        apply biprod.hom_ext' <;> simp [h1, h2])
      exact ⟨f ≫ biprod.inr, by simpa [Category.assoc] using hf⟩

/-- `isCogeneratedByObj X` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsIsCogeneratedByObj [HasBinaryBiproducts C] (X : C) :
    (isCogeneratedByObj X).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ hA hB _ g hg ↦ by
    by_cases h1 : g ≫ biprod.fst ≠ 0
    · obtain ⟨f, hf⟩ := hA (g ≫ biprod.fst) h1
      exact ⟨biprod.fst ≫ f, by simpa [Category.assoc] using hf⟩
    · push Not at h1
      obtain ⟨f, hf⟩ := hB (g ≫ biprod.snd) fun h2 ↦ hg (by
        apply biprod.hom_ext <;> simp [h1, h2])
      exact ⟨biprod.snd ≫ f, by simpa [Category.assoc] using hf⟩

section FiniteBiproductProducts

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- `isFinitelyGeneratedByObj T` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsIsFinitelyGeneratedByObj [HasFiniteBiproducts C] (T : C) :
    (isFinitelyGeneratedByObj T).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ ⟨m, πA, _⟩ ⟨n, πB, _⟩ ↦ by
    let e : (⨁ fun _ : Fin (m + n) ↦ T) ≅
        (⨁ fun _ : Fin m ↦ T) ⊞ (⨁ fun _ : Fin n ↦ T) :=
      (biproduct.whiskerEquiv finSumFinEquiv fun
        | .inl _ => Iso.refl T
        | .inr _ => Iso.refl T).symm ≪≫
        TauCeti.biproductSumIso (fun _ : Fin m ↦ T) (fun _ : Fin n ↦ T)
    have : Epi (biprod.map πA πB) := ⟨fun _ _ h ↦ by
      apply biprod.hom_ext'
      · exact (cancel_epi πA).mp (by simpa using biprod.inl ≫= h)
      · exact (cancel_epi πB).mp (by simpa using biprod.inr ≫= h)⟩
    exact ⟨m + n, e.hom ≫ biprod.map πA πB, epi_comp _ _⟩

/-- `isFinitelyCogeneratedByObj X` is closed under binary products. -/
instance instIsClosedUnderBinaryProductsIsFinitelyCogeneratedByObj [HasFiniteBiproducts C] (X : C) :
    (isFinitelyCogeneratedByObj X).IsClosedUnderBinaryProducts :=
  isClosedUnderBinaryProducts_of_prop_biprod _ fun _ _ ⟨m, ιA, _⟩ ⟨n, ιB, _⟩ ↦ by
    let e : (⨁ fun _ : Fin m ↦ X) ⊞ (⨁ fun _ : Fin n ↦ X) ≅
        (⨁ fun _ : Fin (m + n) ↦ X) :=
      (TauCeti.biproductSumIso (fun _ : Fin m ↦ X) (fun _ : Fin n ↦ X)).symm ≪≫
        biproduct.whiskerEquiv finSumFinEquiv fun
          | .inl _ => Iso.refl X
          | .inr _ => Iso.refl X
    have : Mono (biprod.map ιA ιB) := ⟨fun _ _ h ↦ by
      apply biprod.hom_ext
      · exact (cancel_mono ιA).mp (by simpa [Category.assoc] using h =≫ biprod.fst)
      · exact (cancel_mono ιB).mp (by simpa [Category.assoc] using h =≫ biprod.snd)⟩
    exact ⟨m + n, biprod.map ιA ιB ≫ e.hom, mono_comp _ _⟩

end FiniteBiproductProducts

end FiniteBiproducts

section ExtensionClosureGen

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

/-- Conditional extension closure of `isGeneratedByObj T`: in a short exact sequence `S`, if
`S.X₁` and `S.X₃` are `T`-generated and `Ext¹(T, S.X₁) = 0`, then `S.X₂` is `T`-generated.
-/
theorem isGeneratedByObj_X₂_of_shortExact {T : C} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : isGeneratedByObj T S.X₁) (hext : ∀ e : Ext.{w} T S.X₁ 1, e = 0)
    (h₃ : isGeneratedByObj T S.X₃) : isGeneratedByObj T S.X₂ := by
  intro Y g hg
  by_cases hfg : S.f ≫ g ≠ 0
  · obtain ⟨f₁, hf₁⟩ := h₁ (S.f ≫ g) hfg
    exact ⟨f₁ ≫ S.f, by simpa [Category.assoc] using hf₁⟩
  · push Not at hfg
    have : Epi S.g := hS.epi_g
    have hgbar : S.g ≫ hS.exact.desc g hfg = g := hS.exact.g_desc g hfg
    obtain ⟨f₃, hf₃⟩ := h₃ (hS.exact.desc g hfg) fun h0 ↦
      hg (by rw [← hgbar, h0, comp_zero])
    obtain ⟨x₂, hx₂⟩ :=
      Ext.covariant_sequence_exact₃ T hS (Ext.mk₀ f₃) (zero_add 1) (hext _)
    have hlift : Ext.addEquiv₀ x₂ ≫ S.g = f₃ := Ext.homEquiv₀.symm.injective (by
      rw [Ext.homEquiv₀_symm_apply, Ext.homEquiv₀_symm_apply, ← Ext.mk₀_comp_mk₀,
        Ext.mk₀_addEquiv₀_apply]
      exact hx₂)
    exact ⟨Ext.addEquiv₀ x₂, by rwa [← hgbar, ← Category.assoc, hlift]⟩

end ExtensionClosureGen

end CategoryTheory.ObjectProperty
