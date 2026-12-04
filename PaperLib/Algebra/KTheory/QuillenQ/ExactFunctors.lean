module

public import Mathlib.Algebra.Homology.ShortComplex.Preadditive
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory
public import PaperLib.Algebra.KTheory.QuillenQ.Core
public import TauCeti.Algebra.Category.ModuleCat.CartanMap.Basic
public import TauCeti.CategoryTheory.Exact.Biproduct
public import TauCeti.CategoryTheory.Exact.Conflation

/-!
# Exact Sequences of Functors and Quillen's Additivity Theorem

Given exact categories `(C, E)` and `(D, E')`, this module develops the calculus of pointwise
binary biproducts of conflation-exact functors, short exact sequences of conflation-exact functors,
the universal conflation sequence on the conflation category, splitting criteria, Quillen's
Additivity Theorem on `ExactK0`, finite filtration additivity for conflation-exact functors, and a
concrete non-split extension of conflation-exact functors over projective `ℤ`-modules.

## Main declarations

* `Algebra.KTheory.ExactFunctors.zeroFunctor`, `Algebra.KTheory.ExactFunctors.biprodFunctor`,
  `biprodFunctorInl`, `biprodFunctorSnd`: constant zero functor and pointwise binary biproduct
  functor with canonical natural inclusions and projections.
* `Algebra.KTheory.ExactFunctors.isConflationExact_of_split`,
  `Algebra.KTheory.ExactFunctors.isConflationExact_zeroFunctor`,
  `Algebra.KTheory.ExactFunctors.isConflationExact_biprodFunctor`: conflation-exactness out of split
  exact structures, for the zero functor, and for pointwise binary biproducts.
* `Algebra.KTheory.ExactFunctors.ShortExactFunctorSeq`: short exact sequences `F₁ ⟶ F₂ ⟶ F₃` of
  conflation-exact functors, with producers `ofBiprod`, `whiskerLeft`, `whiskerRight`, `ofIso`,
  `universalConflation` on `ConflationCat E`, and universal assembly `toConflationCat`.
* `Algebra.KTheory.ExactFunctors.ShortExactFunctorSeq.isoBiprodFunctorOfSection`,
  `Algebra.KTheory.ExactFunctors.ShortExactFunctorSeq.exists_section_iff_exists_isoBiprodFunctor`:
  natural splitting equivalence `F₂ ≅ biprodFunctor F₁ F₃` from a natural section of `π`.
* `Algebra.KTheory.ExactFunctors.exactK0Map_middle_eq_add`,
  `Algebra.KTheory.ExactFunctors.exactK0Map_middle_eq_biprodFunctor`,
  `Algebra.KTheory.ExactFunctors.exactK0Map_natFiltration_eq_sum`,
  `Algebra.KTheory.ExactFunctors.exactK0Map_finFiltration_eq_sum`: Quillen's Additivity Theorem on
  `ExactK0` and finite filtration additivity.
* `Algebra.KTheory.ExactFunctors.projIntModTwo_shortExactFunctorSeq`,
  `Algebra.KTheory.ExactFunctors.not_exists_natSection_projIntModTwo`,
  `Algebra.KTheory.ExactFunctors.isEmpty_natIso_projIntModTwo_biprod`,
  `Algebra.KTheory.ExactFunctors.exactK0Map_projIntModTwoFunctor_eq_zero`: concrete non-split short
  exact sequence `J ⟶[×2] J ⟶ R₂` on projective `ℤ`-modules and its `ExactK0` consequences.

## References

* Daniel Quillen, *Higher algebraic K-theory: I*, Lecture Notes in Mathematics, Vol. 341,
  Springer, 1973, §3.
* V. Srinivas, *Algebraic K-Theory*, 2nd ed., Birkhäuser, 1996, Chapter 2.
* Charles A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, American Mathematical
  Society, 2013, Chapter II, §7 and Chapter IV, §6.
-/

public section

noncomputable section

namespace PaperLib.Algebra.KTheory.ExactFunctors

open CategoryTheory CategoryTheory.Limits ZeroObject Algebra.KTheory

universe w₁ w₂ v₀ v₁ v₂ v₃ u₀ u₁ u₂ u₃

/-! ### 1. Zero and Pointwise Binary Biproduct Functors -/

section ZeroAndBiprodFunctor

variable {C : Type u₁} [Category.{v₁} C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D]

variable (C) (D) in
/-- The constant zero functor `0 : C ⥤ D` sending every object to `0 : D` and every morphism to
`0`. -/
@[expose, simps]
def zeroFunctor [HasZeroObject D] : C ⥤ D where
  obj _ := (0 : D)
  map _ := 0
  map_id _ := (isZero_zero D).eq_of_src _ _

/-- Additivity of the constant zero functor `zeroFunctor C D`. -/
instance instAdditiveZeroFunctor [Preadditive C] [HasZeroObject D] :
    (zeroFunctor C D).Additive where
  map_add := (add_zero (0 : (0 : D) ⟶ (0 : D))).symm

/-- Every object in the image of `zeroFunctor C D` is a zero object. -/
theorem isZero_zeroFunctor_obj [HasZeroObject D] (X : C) :
    IsZero ((zeroFunctor C D).obj X) :=
  isZero_zero D

section BinaryBiproducts

variable [HasBinaryBiproducts D]

/-- Pointwise binary biproduct functor `F₁ ⊞ F₃ : C ⥤ D`, sending `X` to `F₁.obj X ⊞ F₃.obj X`
and `f` to `biprod.map (F₁.map f) (F₃.map f)`. -/
@[expose, simps]
def biprodFunctor (F₁ F₃ : C ⥤ D) : C ⥤ D where
  obj X := F₁.obj X ⊞ F₃.obj X
  map f := biprod.map (F₁.map f) (F₃.map f)
  map_id X := by
    apply biprod.hom_ext
    · simp
    · simp
  map_comp f g := by
    apply biprod.hom_ext
    · simp
    · simp

/-- Additivity of the pointwise binary biproduct functor `biprodFunctor F₁ F₃` when `F₁` and `F₃`
are additive. -/
instance instAdditiveBiprodFunctor [Preadditive C] (F₁ F₃ : C ⥤ D)
    [F₁.Additive] [F₃.Additive] : (biprodFunctor F₁ F₃).Additive where
  map_add {X Y} {f g} := by
    change biprod.map (F₁.map (f + g)) (F₃.map (f + g)) =
      biprod.map (F₁.map f) (F₃.map f) + biprod.map (F₁.map g) (F₃.map g)
    rw [F₁.map_add, F₃.map_add]
    apply biprod.hom_ext
    · simp [Preadditive.add_comp]
    · simp [Preadditive.add_comp]

/-- Canonical first-summand natural transformation `inl : F₁ ⟶ biprodFunctor F₁ F₃`. -/
@[expose, simps]
def biprodFunctorInl (F₁ F₃ : C ⥤ D) : F₁ ⟶ biprodFunctor F₁ F₃ where
  app _ := biprod.inl
  naturality _ _ f := (biprod.inl_map (F₁.map f) (F₃.map f)).symm

/-- Canonical second-summand natural transformation `inr : F₃ ⟶ biprodFunctor F₁ F₃`. -/
@[expose, simps]
def biprodFunctorInr (F₁ F₃ : C ⥤ D) : F₃ ⟶ biprodFunctor F₁ F₃ where
  app _ := biprod.inr
  naturality _ _ f := (biprod.inr_map (F₁.map f) (F₃.map f)).symm

/-- Canonical first-projection natural transformation `fst : biprodFunctor F₁ F₃ ⟶ F₁`. -/
@[expose, simps]
def biprodFunctorFst (F₁ F₃ : C ⥤ D) : biprodFunctor F₁ F₃ ⟶ F₁ where
  app _ := biprod.fst
  naturality _ _ f := biprod.map_fst (F₁.map f) (F₃.map f)

/-- Canonical second-projection natural transformation `snd : biprodFunctor F₁ F₃ ⟶ F₃`. -/
@[expose, simps]
def biprodFunctorSnd (F₁ F₃ : C ⥤ D) : biprodFunctor F₁ F₃ ⟶ F₃ where
  app _ := biprod.snd
  naturality _ _ f := biprod.map_snd (F₁.map f) (F₃.map f)

/-- `inl ≫ fst = 𝟙 F₁` for `biprodFunctor F₁ F₃`. -/
@[reassoc (attr := simp)]
theorem biprodFunctorInl_comp_fst (F₁ F₃ : C ⥤ D) :
    biprodFunctorInl F₁ F₃ ≫ biprodFunctorFst F₁ F₃ = 𝟙 F₁ := by
  ext X
  dsimp [biprodFunctor]
  exact biprod.inl_fst

/-- `inl ≫ snd = 0` for `biprodFunctor F₁ F₃`. -/
@[reassoc (attr := simp)]
theorem biprodFunctorInl_comp_snd (F₁ F₃ : C ⥤ D) :
    biprodFunctorInl F₁ F₃ ≫ biprodFunctorSnd F₁ F₃ = 0 := by
  ext X
  dsimp [biprodFunctor]
  exact biprod.inl_snd

/-- `inr ≫ fst = 0` for `biprodFunctor F₁ F₃`. -/
@[reassoc (attr := simp)]
theorem biprodFunctorInr_comp_fst (F₁ F₃ : C ⥤ D) :
    biprodFunctorInr F₁ F₃ ≫ biprodFunctorFst F₁ F₃ = 0 := by
  ext X
  dsimp [biprodFunctor]
  exact biprod.inr_fst

/-- `inr ≫ snd = 𝟙 F₃` for `biprodFunctor F₁ F₃`. -/
@[reassoc (attr := simp)]
theorem biprodFunctorInr_comp_snd (F₁ F₃ : C ⥤ D) :
    biprodFunctorInr F₁ F₃ ≫ biprodFunctorSnd F₁ F₃ = 𝟙 F₃ := by
  ext X
  dsimp [biprodFunctor]
  exact biprod.inr_snd

/-- Biproduct decomposition of the identity natural transformation on `biprodFunctor F₁ F₃`. -/
theorem biprodFunctor_total (F₁ F₃ : C ⥤ D) :
    biprodFunctorFst F₁ F₃ ≫ biprodFunctorInl F₁ F₃ +
      biprodFunctorSnd F₁ F₃ ≫ biprodFunctorInr F₁ F₃ = 𝟙 (biprodFunctor F₁ F₃) := by
  ext X
  dsimp [biprodFunctor]
  exact biprod.total

end BinaryBiproducts

end ZeroAndBiprodFunctor

/-! ### 2. Conflation-Exactness and Short Exact Sequences of Functors -/

section ExactFunctorCalculus

variable {C₀ : Type u₀} [Category.{v₀} C₀] [Preadditive C₀] [HasZeroObject C₀]
  [HasBinaryBiproducts C₀]
variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasZeroObject C]
  [HasBinaryBiproducts C]
variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D]
  [HasBinaryBiproducts D]
variable {D' : Type u₃} [Category.{v₃} D'] [Preadditive D'] [HasZeroObject D']
  [HasBinaryBiproducts D']

/-- Every additive functor `F : C ⥤ D` is conflation-exact from the split exact structure
`ExactStructure.split C` to any target exact structure `E' : ExactStructure D`. -/
theorem isConflationExact_of_split (E' : TauCeti.ExactStructure D) (F : C ⥤ D) [F.Additive] :
    (TauCeti.ExactStructure.split C).IsConflationExact E' F where
  map_conflation hS :=
    E'.conflation_of_split_conflation
      ((TauCeti.ExactStructure.isConflationExact_split F).map_conflation hS)

/-- The constant zero functor `zeroFunctor C D` is conflation-exact between any two exact
structures `E` and `E'`. -/
theorem isConflationExact_zeroFunctor (E : TauCeti.ExactStructure C)
    (E' : TauCeti.ExactStructure D) :
    E.IsConflationExact E' (zeroFunctor C D) where
  map_conflation {_} _ := by
    refine E'.conflation_of_splitting ?_
    exact ShortComplex.Splitting.ofIsZero _ (isZero_zero D) (isZero_zero D) (isZero_zero D)

/-- If `F₁, F₃ : C ⥤ D` are conflation-exact from `E` to `E'`, then their pointwise binary
biproduct `biprodFunctor F₁ F₃` is conflation-exact from `E` to `E'`. -/
theorem isConflationExact_biprodFunctor {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D} {F₁ F₃ : C ⥤ D} [F₁.Additive] [F₃.Additive]
    (h₁ : E.IsConflationExact E' F₁) (h₃ : E.IsConflationExact E' F₃) :
    E.IsConflationExact E' (biprodFunctor F₁ F₃) where
  map_conflation hS := E'.conflation_biprod (h₁.map_conflation hS) (h₃.map_conflation hS)

/-- A **short exact sequence of conflation-exact functors** `F₁ ⟶[ι] F₂ ⟶[π] F₃` from `(C, E)` to
`(D, E')`: `F₁`, `F₂`, and `F₃` are conflation-exact, `ι ≫ π = 0`, and for every object `X : C`
the component short complex `F₁.obj X ⟶ F₂.obj X ⟶ F₃.obj X` is an `E'`-conflation in `D`. -/
structure ShortExactFunctorSeq (E : TauCeti.ExactStructure C) (E' : TauCeti.ExactStructure D)
    (F₁ F₂ F₃ : C ⥤ D) [F₁.Additive] [F₂.Additive] [F₃.Additive]
    (ι : F₁ ⟶ F₂) (π : F₂ ⟶ F₃) : Prop where
  /-- Conflation-exactness of the subfunctor `F₁`. -/
  exact₁ : E.IsConflationExact E' F₁
  /-- Conflation-exactness of the extension functor `F₂`. -/
  exact₂ : E.IsConflationExact E' F₂
  /-- Conflation-exactness of the quotient functor `F₃`. -/
  exact₃ : E.IsConflationExact E' F₃
  /-- Vanishing of the composite natural transformation `ι ≫ π = 0`. -/
  zero_comp : ι ≫ π = 0
  /-- Objectwise `E'`-conflation witness for `F₁.obj X ⟶[ι.app X] F₂.obj X ⟶[π.app X] F₃.obj X`. -/
  conflation_app : ∀ X : C, E'.Conflation
    (ShortComplex.mk (ι.app X) (π.app X)
      (by rw [← NatTrans.comp_app, zero_comp, NatTrans.app_zero]))

namespace ShortExactFunctorSeq

/-- Componentwise vanishing `ι.app X ≫ π.app X = 0` for a `ShortExactFunctorSeq`. -/
theorem zero_app {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) (X : C) :
    ι.app X ≫ π.app X = 0 := by
  rw [← NatTrans.comp_app, hseq.zero_comp, NatTrans.app_zero]

/-- Component short complex `F₁.obj X ⟶ F₂.obj X ⟶ F₃.obj X` of a `ShortExactFunctorSeq` at `X`. -/
@[expose, simps]
def appShortComplex {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) (X : C) : ShortComplex D :=
  ShortComplex.mk (ι.app X) (π.app X) (hseq.zero_app X)

/-- Every component `hseq.appShortComplex X` is a kernel–cokernel pair in `D`. -/
theorem isKernelCokernelPair_app {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) (X : C) :
    TauCeti.IsKernelCokernelPair (hseq.appShortComplex X) :=
  E'.isKernelCokernelPair _ (hseq.conflation_app X)

/-- Split short exact sequence `F₁ ⟶ biprodFunctor F₁ F₃ ⟶ F₃` attached to any two
conflation-exact functors `F₁, F₃ : C ⥤ D`. -/
theorem ofBiprod {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₃ : C ⥤ D} [F₁.Additive] [F₃.Additive]
    (h₁ : E.IsConflationExact E' F₁) (h₃ : E.IsConflationExact E' F₃) :
    ShortExactFunctorSeq E E' F₁ (biprodFunctor F₁ F₃) F₃
      (biprodFunctorInl F₁ F₃) (biprodFunctorSnd F₁ F₃) where
  exact₁ := h₁
  exact₂ := isConflationExact_biprodFunctor h₁ h₃
  exact₃ := h₃
  zero_comp := biprodFunctorInl_comp_snd F₁ F₃
  conflation_app X := E'.conflation_biprodShortComplex (F₁.obj X) (F₃.obj X)

/-- Precomposing (left whiskering) a `ShortExactFunctorSeq` with any conflation-exact functor
`H : C₀ ⥤ C` yields a `ShortExactFunctorSeq` on `(C₀, E₀)`. -/
theorem whiskerLeft {E₀ : TauCeti.ExactStructure C₀} {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π)
    {H : C₀ ⥤ C} [H.Additive] (hH : E₀.IsConflationExact E H) :
    ShortExactFunctorSeq E₀ E' (H ⋙ F₁) (H ⋙ F₂) (H ⋙ F₃)
      (Functor.whiskerLeft H ι) (Functor.whiskerLeft H π) where
  exact₁ := hH.comp hseq.exact₁
  exact₂ := hH.comp hseq.exact₂
  exact₃ := hH.comp hseq.exact₃
  zero_comp := by
    ext X₀
    exact hseq.zero_app (H.obj X₀)
  conflation_app X₀ := hseq.conflation_app (H.obj X₀)

/-- Postcomposing (right whiskering) a `ShortExactFunctorSeq` with any conflation-exact functor
`K : D ⥤ D'` yields a `ShortExactFunctorSeq` into `(D', E'')`. -/
theorem whiskerRight {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {E'' : TauCeti.ExactStructure D'}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π)
    {K : D ⥤ D'} [K.Additive] (hK : E'.IsConflationExact E'' K) :
    ShortExactFunctorSeq E E'' (F₁ ⋙ K) (F₂ ⋙ K) (F₃ ⋙ K)
      (Functor.whiskerRight ι K) (Functor.whiskerRight π K) where
  exact₁ := hseq.exact₁.comp hK
  exact₂ := hseq.exact₂.comp hK
  exact₃ := hseq.exact₃.comp hK
  zero_comp := by
    ext X
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, ← K.map_comp, hseq.zero_app X,
      K.map_zero, NatTrans.app_zero]
  conflation_app X := hK.map_conflation (hseq.conflation_app X)

/-- Transporting a `ShortExactFunctorSeq` across compatible natural isomorphisms `e₁ : F₁ ≅ G₁`,
`e₂ : F₂ ≅ G₂`, and `e₃ : F₃ ≅ G₃`. -/
theorem ofIso {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ G₁ G₂ G₃ : C ⥤ D}
    [F₁.Additive] [F₂.Additive] [F₃.Additive] [G₁.Additive] [G₂.Additive] [G₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃} {ι' : G₁ ⟶ G₂} {π' : G₂ ⟶ G₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π)
    (e₁ : F₁ ≅ G₁) (e₂ : F₂ ≅ G₂) (e₃ : F₃ ≅ G₃)
    (hι : e₁.hom ≫ ι' = ι ≫ e₂.hom) (hπ : e₂.hom ≫ π' = π ≫ e₃.hom) :
    ShortExactFunctorSeq E E' G₁ G₂ G₃ ι' π' where
  exact₁ := hseq.exact₁.of_iso e₁
  exact₂ := hseq.exact₂.of_iso e₂
  exact₃ := hseq.exact₃.of_iso e₃
  zero_comp := by
    calc
      ι' ≫ π' = (e₁.inv ≫ e₁.hom) ≫ (ι' ≫ π') := by rw [Iso.inv_hom_id, Category.id_comp]
      _ = e₁.inv ≫ (e₁.hom ≫ ι') ≫ π' := by simp only [Category.assoc]
      _ = e₁.inv ≫ (ι ≫ e₂.hom) ≫ π' := by rw [hι]
      _ = e₁.inv ≫ ι ≫ (e₂.hom ≫ π') := by simp only [Category.assoc]
      _ = e₁.inv ≫ (ι ≫ π) ≫ e₃.hom := by rw [hπ, Category.assoc]
      _ = 0 := by simp [hseq.zero_comp]
  conflation_app X := by
    refine E'.conflation_of_iso ?_ (hseq.conflation_app X)
    refine ShortComplex.isoMk (e₁.app X) (e₂.app X) (e₃.app X) ?_ ?_
    · exact NatTrans.congr_app hι X
    · exact NatTrans.congr_app hπ X

end ShortExactFunctorSeq

/-! ### 3. The Conflation Category and the Universal Conflation Sequence -/

/-- Additive category of distinguished conflations wrapping `E.ConflationCategory`, equipped with
zero object, binary biproducts, and canonical evaluation functors `π₁, π₂, π₃`. -/
structure ConflationCat (E : TauCeti.ExactStructure C) : Type (max u₁ v₁) where
  /-- Underlying object of `E.ConflationCategory`. -/
  val : E.ConflationCategory

namespace ConflationCat

/-- Category structure on `ConflationCat E` inherited from commutative ladders of short
complexes. -/
@[simps]
instance instCategory (E : TauCeti.ExactStructure C) : Category.{v₁} (ConflationCat E) where
  Hom S₁ S₂ := S₁.val.obj ⟶ S₂.val.obj
  id S := 𝟙 S.val.obj
  comp f g := f ≫ g

/-- Preadditive structure on `ConflationCat E` via componentwise addition of short-complex
morphisms. -/
instance instPreadditive (E : TauCeti.ExactStructure C) : Preadditive (ConflationCat E) where
  homGroup S₁ S₂ := inferInstanceAs (AddCommGroup (S₁.val.obj ⟶ S₂.val.obj))
  add_comp S₁ S₂ S₃ f f' g := Preadditive.add_comp S₁.val.obj S₂.val.obj S₃.val.obj f f' g
  comp_add S₁ S₂ S₃ f g g' := Preadditive.comp_add S₁.val.obj S₂.val.obj S₃.val.obj f g g'

/-- Trivial zero conflation `0 ⟶[𝟙 0] 0 ⟶[0] 0` in `ConflationCat E`. -/
def zeroObj (E : TauCeti.ExactStructure C) : ConflationCat E :=
  ⟨⟨ShortComplex.mk (𝟙 (0 : C)) (0 : (0 : C) ⟶ (0 : C)) (by simp), E.conflation_id_zero (0 : C)⟩⟩

/-- `zeroObj E` is a categorical zero object in `ConflationCat E`. -/
theorem isZero_zeroObj (E : TauCeti.ExactStructure C) : IsZero (zeroObj E) where
  unique_to S :=
    ⟨⟨0⟩, fun f ↦ ShortComplex.hom_ext f (0 : zeroObj E ⟶ S)
      ((isZero_zero C).eq_of_src _ _)
      ((isZero_zero C).eq_of_src _ _)
      ((isZero_zero C).eq_of_src _ _)⟩
  unique_from S :=
    ⟨⟨0⟩, fun f ↦ ShortComplex.hom_ext f (0 : S ⟶ zeroObj E)
      ((isZero_zero C).eq_of_tgt _ _)
      ((isZero_zero C).eq_of_tgt _ _)
      ((isZero_zero C).eq_of_tgt _ _)⟩

/-- `HasZeroObject` instance on `ConflationCat E`. -/
instance instHasZeroObject (E : TauCeti.ExactStructure C) :
    HasZeroObject (ConflationCat E) :=
  ⟨zeroObj E, isZero_zeroObj E⟩

/-- Componentwise binary bicone for two conflations `S₁, S₂ : ConflationCat E`. -/
def biprodBicone {E : TauCeti.ExactStructure C} (S₁ S₂ : ConflationCat E) :
    BinaryBicone S₁ S₂ where
  pt := ⟨⟨S₁.val.obj.biprod S₂.val.obj, E.conflation_biprod S₁.val.property S₂.val.property⟩⟩
  fst := ShortComplex.Hom.mk biprod.fst biprod.fst biprod.fst
    (biprod.map_fst _ _).symm (biprod.map_fst _ _).symm
  snd := ShortComplex.Hom.mk biprod.snd biprod.snd biprod.snd
    (biprod.map_snd _ _).symm (biprod.map_snd _ _).symm
  inl := ShortComplex.Hom.mk biprod.inl biprod.inl biprod.inl
    (biprod.inl_map _ _) (biprod.inl_map _ _)
  inr := ShortComplex.Hom.mk biprod.inr biprod.inr biprod.inr
    (biprod.inr_map _ _) (biprod.inr_map _ _)
  inl_fst := ShortComplex.hom_ext _ _ biprod.inl_fst biprod.inl_fst biprod.inl_fst
  inl_snd := ShortComplex.hom_ext _ _ biprod.inl_snd biprod.inl_snd biprod.inl_snd
  inr_fst := ShortComplex.hom_ext _ _ biprod.inr_fst biprod.inr_fst biprod.inr_fst
  inr_snd := ShortComplex.hom_ext _ _ biprod.inr_snd biprod.inr_snd biprod.inr_snd

/-- Componentwise binary biproducts on `ConflationCat E` via `ExactStructure.conflation_biprod`. -/
instance instHasBinaryBiproducts (E : TauCeti.ExactStructure C) :
    HasBinaryBiproducts (ConflationCat E) :=
  HasBinaryBiproducts.mk fun {S₁ S₂} ↦
    ⟨⟨{ bicone := biprodBicone S₁ S₂
        isBilimit := isBinaryBilimitOfTotal (biprodBicone S₁ S₂)
          (ShortComplex.hom_ext _ _ biprod.total biprod.total biprod.total) }⟩⟩

/-- First-term evaluation functor `π₁ : ConflationCat E ⥤ C`, sending `S` to `S.X₁`. -/
@[expose, simps]
def π₁ (E : TauCeti.ExactStructure C) : ConflationCat E ⥤ C where
  obj S := S.val.obj.X₁
  map f := f.τ₁

/-- Middle-term evaluation functor `π₂ : ConflationCat E ⥤ C`, sending `S` to `S.X₂`. -/
@[expose, simps]
def π₂ (E : TauCeti.ExactStructure C) : ConflationCat E ⥤ C where
  obj S := S.val.obj.X₂
  map f := f.τ₂

/-- Third-term evaluation functor `π₃ : ConflationCat E ⥤ C`, sending `S` to `S.X₃`. -/
@[expose, simps]
def π₃ (E : TauCeti.ExactStructure C) : ConflationCat E ⥤ C where
  obj S := S.val.obj.X₃
  map f := f.τ₃

/-- Additivity of `ConflationCat.π₁ E`. -/
instance instAdditiveπ₁ (E : TauCeti.ExactStructure C) : (π₁ E).Additive where
  map_add := rfl

/-- Additivity of `ConflationCat.π₂ E`. -/
instance instAdditiveπ₂ (E : TauCeti.ExactStructure C) : (π₂ E).Additive where
  map_add := rfl

/-- Additivity of `ConflationCat.π₃ E`. -/
instance instAdditiveπ₃ (E : TauCeti.ExactStructure C) : (π₃ E).Additive where
  map_add := rfl

/-- Universal inflation natural transformation `ι : π₁ E ⟶ π₂ E` evaluating at `S.f`. -/
@[expose, simps]
def ι (E : TauCeti.ExactStructure C) : π₁ E ⟶ π₂ E where
  app S := S.val.obj.f
  naturality _ _ φ := φ.comm₁₂

/-- Universal deflation natural transformation `π : π₂ E ⟶ π₃ E` evaluating at `S.g`. -/
@[expose, simps]
def π (E : TauCeti.ExactStructure C) : π₂ E ⟶ π₃ E where
  app S := S.val.obj.g
  naturality _ _ φ := φ.comm₂₃

/-- `ι E ≫ π E = 0` on `ConflationCat E`. -/
@[reassoc (attr := simp)]
theorem ι_comp_π (E : TauCeti.ExactStructure C) : ι E ≫ π E = 0 := by
  ext S
  exact S.val.obj.zero

end ConflationCat

namespace ShortExactFunctorSeq

/-- **Universal conflation sequence** `π₁ E ⟶ π₂ E ⟶ π₃ E` on `ConflationCat E`: for every object
`S : ConflationCat E`, its component short complex is literally `S.val.obj` with witness
`S.val.property : E.Conflation S.val.obj`. -/
theorem universalConflation (E : TauCeti.ExactStructure C) :
    ShortExactFunctorSeq (TauCeti.ExactStructure.split (ConflationCat E)) E
      (ConflationCat.π₁ E) (ConflationCat.π₂ E) (ConflationCat.π₃ E)
      (ConflationCat.ι E) (ConflationCat.π E) where
  exact₁ := isConflationExact_of_split E (ConflationCat.π₁ E)
  exact₂ := isConflationExact_of_split E (ConflationCat.π₂ E)
  exact₃ := isConflationExact_of_split E (ConflationCat.π₃ E)
  zero_comp := ConflationCat.ι_comp_π E
  conflation_app S := S.val.property

/-- Canonical additive functor `C ⥤ ConflationCat E'` assembling a `ShortExactFunctorSeq`
`F₁ ⟶[ι] F₂ ⟶[π] F₃` into objectwise conflations `X ↦ (F₁(X) ⟶ F₂(X) ⟶ F₃(X))`. -/
@[expose, simps]
def toConflationCat {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) : C ⥤ ConflationCat E' where
  obj X := ⟨⟨hseq.appShortComplex X, hseq.conflation_app X⟩⟩
  map f := ShortComplex.Hom.mk (F₁.map f) (F₂.map f) (F₃.map f) (ι.naturality f) (π.naturality f)
  map_id X := ShortComplex.hom_ext _ _ (F₁.map_id X) (F₂.map_id X) (F₃.map_id X)
  map_comp f g := ShortComplex.hom_ext _ _ (F₁.map_comp f g) (F₂.map_comp f g) (F₃.map_comp f g)

/-- Additivity of `hseq.toConflationCat`. -/
instance instAdditiveToConflationCat {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) : hseq.toConflationCat.Additive where
  map_add := ShortComplex.hom_ext _ _ F₁.map_add F₂.map_add F₃.map_add

/-- Composing `hseq.toConflationCat` with `ConflationCat.π₁ E'` recovers `F₁` on the nose. -/
@[simp]
theorem toConflationCat_comp_π₁ {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    hseq.toConflationCat ⋙ ConflationCat.π₁ E' = F₁ := by rfl

/-- Composing `hseq.toConflationCat` with `ConflationCat.π₂ E'` recovers `F₂` on the nose. -/
@[simp]
theorem toConflationCat_comp_π₂ {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    hseq.toConflationCat ⋙ ConflationCat.π₂ E' = F₂ := by rfl

/-- Composing `hseq.toConflationCat` with `ConflationCat.π₃ E'` recovers `F₃` on the nose. -/
@[simp]
theorem toConflationCat_comp_π₃ {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    hseq.toConflationCat ⋙ ConflationCat.π₃ E' = F₃ := by rfl

/-- Left whiskering `ConflationCat.ι E'` along `hseq.toConflationCat` recovers `ι`. -/
@[simp]
theorem whiskerLeft_toConflationCat_ι {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    Functor.whiskerLeft hseq.toConflationCat (ConflationCat.ι E') = ι := by rfl

/-- Left whiskering `ConflationCat.π E'` along `hseq.toConflationCat` recovers `π`. -/
@[simp]
theorem whiskerLeft_toConflationCat_π {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    Functor.whiskerLeft hseq.toConflationCat (ConflationCat.π E') = π := by rfl

/-! ### 4. Split Functor Sequence Equivalence -/

/-- Natural transformation `biprodFunctor F₁ F₃ ⟶ F₂` induced by `ι : F₁ ⟶ F₂` and `σ : F₃ ⟶ F₂`
via objectwise biproduct descent `biprod.desc (ι.app X) (σ.app X)`. -/
@[expose, simps]
def fromBiprodNatOfSection {F₁ F₂ F₃ : C ⥤ D} (ι : F₁ ⟶ F₂) (σ : F₃ ⟶ F₂) :
    biprodFunctor F₁ F₃ ⟶ F₂ where
  app X := biprod.desc (ι.app X) (σ.app X)
  naturality _ _ f := by
    dsimp [biprodFunctor]
    apply biprod.hom_ext'
    · rw [biprod.inl_map_assoc, biprod.inl_desc, biprod.inl_desc_assoc, ι.naturality]
    · rw [biprod.inr_map_assoc, biprod.inr_desc, biprod.inr_desc_assoc, σ.naturality]

omit [HasZeroObject D] in
private theorem isIso_desc_of_section {X₁ X₂ X₃ : D} {i : X₁ ⟶ X₂} {p : X₂ ⟶ X₃}
    {zero : i ≫ p = 0}
    (hpair : TauCeti.IsKernelCokernelPair (ShortComplex.mk i p zero))
    {s : X₃ ⟶ X₂} (hs : s ≫ p = 𝟙 X₃) :
    IsIso (biprod.desc i s) := by
  let sp := hpair.splittingOfSection s hs
  have hs_eq : sp.s = s := TauCeti.IsKernelCokernelPair.splittingOfSection_s hpair s hs
  refine ⟨⟨biprod.lift sp.r p, ?_, ?_⟩⟩
  · apply biprod.hom_ext'
    · apply biprod.hom_ext
      · simp [sp.f_r]
      · simp [zero]
    · apply biprod.hom_ext
      · have hsr : s ≫ sp.r = 0 := by
          rw [← hs_eq]
          exact sp.s_r
        simp [hsr]
      · simp [hs]
  · simp [← hs_eq, sp.id]

/-- **Split Functor Sequence Equivalence**: if `π : F₂ ⟶ F₃` in a `ShortExactFunctorSeq` admits a
natural section `σ : F₃ ⟶ F₂` (`σ ≫ π = 𝟙 F₃`), then `F₂` is naturally isomorphic to
`biprodFunctor F₁ F₃`. -/
def isoBiprodFunctorOfSection {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    F₂ ≅ biprodFunctor F₁ F₃ := by
  have _ : ∀ X : C, IsIso ((fromBiprodNatOfSection ι σ).app X) := fun X ↦ by
    have hsX : σ.app X ≫ π.app X = 𝟙 (F₃.obj X) := by
      rw [← NatTrans.comp_app, hσ, NatTrans.id_app]
    exact isIso_desc_of_section (hseq.isKernelCokernelPair_app X) hsX
  let _ : IsIso (fromBiprodNatOfSection ι σ) :=
    NatIso.isIso_of_isIso_app (fromBiprodNatOfSection ι σ)
  exact (asIso (fromBiprodNatOfSection ι σ)).symm

/-- The inverse of `isoBiprodFunctorOfSection` is `fromBiprodNatOfSection ι σ`. -/
@[simp]
theorem isoBiprodFunctorOfSection_inv {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    (hseq.isoBiprodFunctorOfSection hσ).inv = fromBiprodNatOfSection ι σ := by rfl

/-- On the first summand, `biprodFunctorInl F₁ F₃` followed by the inverse of
`isoBiprodFunctorOfSection` recovers `ι`. -/
theorem biprodFunctorInl_comp_isoBiprodFunctorOfSection_inv
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    biprodFunctorInl F₁ F₃ ≫ (hseq.isoBiprodFunctorOfSection hσ).inv = ι := by
  ext X
  dsimp [biprodFunctor, biprodFunctorInl, fromBiprodNatOfSection]
  exact biprod.inl_desc (ι.app X) (σ.app X)

/-- On the second summand, `biprodFunctorInr F₁ F₃` followed by the inverse of
`isoBiprodFunctorOfSection` recovers the natural section `σ`. -/
theorem biprodFunctorInr_comp_isoBiprodFunctorOfSection_inv
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    biprodFunctorInr F₁ F₃ ≫ (hseq.isoBiprodFunctorOfSection hσ).inv = σ := by
  ext X
  dsimp [biprodFunctor, biprodFunctorInr, fromBiprodNatOfSection]
  exact biprod.inr_desc (ι.app X) (σ.app X)

/-- Compatibility of `isoBiprodFunctorOfSection` with the subfunctor inclusion `ι`. -/
@[reassoc (attr := simp)]
theorem comp_isoBiprodFunctorOfSection_hom
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    ι ≫ (hseq.isoBiprodFunctorOfSection hσ).hom = biprodFunctorInl F₁ F₃ :=
  ((Iso.comp_inv_eq (hseq.isoBiprodFunctorOfSection hσ)).mp
    (hseq.biprodFunctorInl_comp_isoBiprodFunctorOfSection_inv hσ)).symm

/-- Compatibility of `isoBiprodFunctorOfSection` with the quotient projection `π`. -/
@[reassoc (attr := simp)]
theorem isoBiprodFunctorOfSection_hom_comp_snd
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    (hseq.isoBiprodFunctorOfSection hσ).hom ≫ biprodFunctorSnd F₁ F₃ = π := by
  rw [← cancel_epi (hseq.isoBiprodFunctorOfSection hσ).inv, Iso.inv_hom_id_assoc,
    isoBiprodFunctorOfSection_inv]
  ext X
  dsimp [biprodFunctor, biprodFunctorSnd, fromBiprodNatOfSection]
  apply biprod.hom_ext'
  · rw [biprod.inl_snd, biprod.inl_desc_assoc, hseq.zero_app X]
  · have hsX : σ.app X ≫ π.app X = 𝟙 (F₃.obj X) := by
      rw [← NatTrans.comp_app, hσ, NatTrans.id_app]
    rw [biprod.inr_snd, biprod.inr_desc_assoc, hsX]

/-- Induced natural retraction `ρ : F₂ ⟶ F₁` associated to a natural section `σ : F₃ ⟶ F₂` of
`π`. -/
def retractionOfSection {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) : F₂ ⟶ F₁ :=
  (hseq.isoBiprodFunctorOfSection hσ).hom ≫ biprodFunctorFst F₁ F₃

/-- `ι ≫ retractionOfSection = 𝟙 F₁`. -/
@[reassoc (attr := simp)]
theorem comp_retractionOfSection {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    ι ≫ hseq.retractionOfSection hσ = 𝟙 F₁ := by
  rw [retractionOfSection, ← Category.assoc, hseq.comp_isoBiprodFunctorOfSection_hom hσ,
    biprodFunctorInl_comp_fst]

/-- Total idempotent identity `ρ ≫ ι + π ≫ σ = 𝟙 F₂` for a split `ShortExactFunctorSeq`. -/
theorem retractionOfSection_total {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive] {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) {σ : F₃ ⟶ F₂} (hσ : σ ≫ π = 𝟙 F₃) :
    hseq.retractionOfSection hσ ≫ ι + π ≫ σ = 𝟙 F₂ := by
  let e := hseq.isoBiprodFunctorOfSection hσ
  have hι : ι = biprodFunctorInl F₁ F₃ ≫ e.inv :=
    (hseq.biprodFunctorInl_comp_isoBiprodFunctorOfSection_inv hσ).symm
  have hσ' : σ = biprodFunctorInr F₁ F₃ ≫ e.inv :=
    (hseq.biprodFunctorInr_comp_isoBiprodFunctorOfSection_inv hσ).symm
  have hπ : π = e.hom ≫ biprodFunctorSnd F₁ F₃ :=
    (hseq.isoBiprodFunctorOfSection_hom_comp_snd hσ).symm
  change (e.hom ≫ biprodFunctorFst F₁ F₃) ≫ ι + π ≫ σ = 𝟙 F₂
  rw [hι, hσ', hπ]
  have htot := biprodFunctor_total F₁ F₃
  calc
    (e.hom ≫ biprodFunctorFst F₁ F₃) ≫ biprodFunctorInl F₁ F₃ ≫ e.inv +
        (e.hom ≫ biprodFunctorSnd F₁ F₃) ≫ biprodFunctorInr F₁ F₃ ≫ e.inv
      = e.hom ≫ (biprodFunctorFst F₁ F₃ ≫ biprodFunctorInl F₁ F₃ +
          biprodFunctorSnd F₁ F₃ ≫ biprodFunctorInr F₁ F₃) ≫ e.inv := by
        simp only [Preadditive.add_comp, Preadditive.comp_add, Category.assoc]
    _ = e.hom ≫ 𝟙 (biprodFunctor F₁ F₃) ≫ e.inv := by rw [htot]
    _ = 𝟙 F₂ := by rw [Category.id_comp, Iso.hom_inv_id]

/-- Converse splitting construction: any natural isomorphism `e : F₂ ≅ biprodFunctor F₁ F₃`
produces a candidate natural section `biprodFunctorInr F₁ F₃ ≫ e.inv : F₃ ⟶ F₂`. -/
def sectionOfIsoBiprodFunctor {F₁ F₂ F₃ : C ⥤ D}
    (e : F₂ ≅ biprodFunctor F₁ F₃) : F₃ ⟶ F₂ :=
  biprodFunctorInr F₁ F₃ ≫ e.inv

omit [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C] [HasZeroObject D] in
/-- `sectionOfIsoBiprodFunctor e ≫ π = 𝟙 F₃` whenever `e.hom ≫ biprodFunctorSnd F₁ F₃ = π`. -/
theorem sectionOfIsoBiprodFunctor_comp {F₁ F₂ F₃ : C ⥤ D} {π : F₂ ⟶ F₃}
    (e : F₂ ≅ biprodFunctor F₁ F₃) (hπ : e.hom ≫ biprodFunctorSnd F₁ F₃ = π) :
    sectionOfIsoBiprodFunctor e ≫ π = 𝟙 F₃ := by
  rw [sectionOfIsoBiprodFunctor, ← hπ, Category.assoc, Iso.inv_hom_id_assoc,
    biprodFunctorInr_comp_snd]

/-- Equivalence between existence of a natural section `σ : F₃ ⟶ F₂` (`σ ≫ π = 𝟙 F₃`) and
existence of a compatible natural isomorphism `e : F₂ ≅ biprodFunctor F₁ F₃`. -/
theorem exists_section_iff_exists_isoBiprodFunctor
    {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    (∃ σ : F₃ ⟶ F₂, σ ≫ π = 𝟙 F₃) ↔
      ∃ e : F₂ ≅ biprodFunctor F₁ F₃,
        ι ≫ e.hom = biprodFunctorInl F₁ F₃ ∧ e.hom ≫ biprodFunctorSnd F₁ F₃ = π := by
  constructor
  · rintro ⟨σ, hσ⟩
    exact ⟨hseq.isoBiprodFunctorOfSection hσ,
      hseq.comp_isoBiprodFunctorOfSection_hom hσ,
      hseq.isoBiprodFunctorOfSection_hom_comp_snd hσ⟩
  · rintro ⟨e, -, hπ⟩
    exact ⟨sectionOfIsoBiprodFunctor e, sectionOfIsoBiprodFunctor_comp e hπ⟩

end ShortExactFunctorSeq

/-! ### 5. Quillen's Additivity Theorem on `ExactK0` and Finite Functor Filtrations -/

section AdditivityOnExactK0

variable [EssentiallySmall.{w₁} C] [EssentiallySmall.{w₂} D]

/-- **Quillen's Additivity Theorem on `ExactK0`**: for every short exact sequence of
conflation-exact functors `F₁ ⟶[ι] F₂ ⟶[π] F₃`, the induced group homomorphisms on `ExactK0`
satisfy `(F₂)_* = (F₁)_* + (F₃)_*`. -/
theorem exactK0Map_middle_eq_add {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    TauCeti.ExactK0.map F₂ hseq.exact₂ =
      TauCeti.ExactK0.map F₁ hseq.exact₁ + TauCeti.ExactK0.map F₃ hseq.exact₃ := by
  refine TauCeti.ExactK0.hom_ext fun X ↦ ?_
  rw [AddMonoidHom.add_apply, TauCeti.ExactK0.map_of, TauCeti.ExactK0.map_of,
    TauCeti.ExactK0.map_of]
  exact TauCeti.ExactK0.of_conflation (hseq.conflation_app X)

/-- On `ExactK0`, the pointwise binary biproduct functor `biprodFunctor F₁ F₃` induces the sum of
the homomorphisms induced by `F₁` and `F₃`. -/
theorem exactK0Map_biprodFunctor {E : TauCeti.ExactStructure C} {E' : TauCeti.ExactStructure D}
    {F₁ F₃ : C ⥤ D} [F₁.Additive] [F₃.Additive]
    (h₁ : E.IsConflationExact E' F₁) (h₃ : E.IsConflationExact E' F₃) :
    TauCeti.ExactK0.map (biprodFunctor F₁ F₃) (isConflationExact_biprodFunctor h₁ h₃) =
      TauCeti.ExactK0.map F₁ h₁ + TauCeti.ExactK0.map F₃ h₃ :=
  exactK0Map_middle_eq_add (ShortExactFunctorSeq.ofBiprod h₁ h₃)

/-- **Quillen's Additivity Theorem (biproduct comparison form)**: for every short exact sequence
of conflation-exact functors `F₁ ⟶ F₂ ⟶ F₃`, `F₂` and `biprodFunctor F₁ F₃` induce the exact same
group homomorphism `ExactK0 E →+ ExactK0 E'`. -/
theorem exactK0Map_middle_eq_biprodFunctor {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D}
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]
    {ι : F₁ ⟶ F₂} {π : F₂ ⟶ F₃}
    (hseq : ShortExactFunctorSeq E E' F₁ F₂ F₃ ι π) :
    TauCeti.ExactK0.map F₂ hseq.exact₂ =
      TauCeti.ExactK0.map (biprodFunctor F₁ F₃)
        (isConflationExact_biprodFunctor hseq.exact₁ hseq.exact₃) := by
  rw [exactK0Map_middle_eq_add hseq, exactK0Map_biprodFunctor]

/-- Any conflation-exact functor `G : C ⥤ D` taking objectwise zero values induces the zero
homomorphism on `ExactK0`. -/
theorem exactK0Map_eq_zero_of_isZero {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D}
    {G : C ⥤ D} [G.Additive] (hG : E.IsConflationExact E' G)
    (hzero : ∀ X : C, IsZero (G.obj X)) :
    TauCeti.ExactK0.map G hG = 0 := by
  refine TauCeti.ExactK0.hom_ext fun X ↦ ?_
  rw [TauCeti.ExactK0.map_of, AddMonoidHom.zero_apply,
    TauCeti.ExactK0.of_eq_zero_of_isZero (hzero X)]

/-- **Finite Filtration Additivity (inhomogeneous `ℕ`-indexed form)**: given a chain of
conflation-exact functors `G 0, G 1, ..., G n` with short exact functor steps
`G k ⟶ G (k + 1) ⟶ Q k` for `k < n`, one has `(G n)_* = (G 0)_* + ∑ k ∈ range n, (Q k)_*` on
`ExactK0`. -/
theorem exactK0Map_natFiltration_eq_add_sum {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D}
    (n : ℕ) (G : ℕ → C ⥤ D) [∀ i, (G i).Additive] (hG : ∀ i, E.IsConflationExact E' (G i))
    (Q : ℕ → C ⥤ D) [∀ k, (Q k).Additive] (hQ : ∀ k, E.IsConflationExact E' (Q k))
    (ι : ∀ k, G k ⟶ G (k + 1)) (π : ∀ k, G (k + 1) ⟶ Q k)
    (hstep : ∀ k < n, ShortExactFunctorSeq E E' (G k) (G (k + 1)) (Q k) (ι k) (π k)) :
    TauCeti.ExactK0.map (G n) (hG n) =
      TauCeti.ExactK0.map (G 0) (hG 0) +
        ∑ k ∈ Finset.range n, TauCeti.ExactK0.map (Q k) (hQ k) := by
  induction n with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, add_zero]
  | succ m ih =>
    have hprev := ih fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)
    have htop := exactK0Map_middle_eq_add (hstep m (Nat.lt_succ_self m))
    have hGeq : (hstep m (Nat.lt_succ_self m)).exact₂ = hG (m + 1) := by rfl
    have hGmeq : (hstep m (Nat.lt_succ_self m)).exact₁ = hG m := by rfl
    have hQeq : (hstep m (Nat.lt_succ_self m)).exact₃ = hQ m := by rfl
    rw [hGeq, hGmeq, hQeq] at htop
    rw [Finset.sum_range_succ, ← add_assoc, ← hprev, htop]

/-- **Finite Filtration Additivity (`ℕ`-indexed zero-base form)**: if `G 0` is objectwise zero and
each step `G k ⟶ G (k + 1) ⟶ Q k` (`k < n`) is a `ShortExactFunctorSeq`, then
`(G n)_* = ∑ k ∈ range n, (Q k)_*` on `ExactK0`. -/
theorem exactK0Map_natFiltration_eq_sum {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D}
    (n : ℕ) (G : ℕ → C ⥤ D) [∀ i, (G i).Additive] (hG : ∀ i, E.IsConflationExact E' (G i))
    (Q : ℕ → C ⥤ D) [∀ k, (Q k).Additive] (hQ : ∀ k, E.IsConflationExact E' (Q k))
    (ι : ∀ k, G k ⟶ G (k + 1)) (π : ∀ k, G (k + 1) ⟶ Q k)
    (hzero : ∀ X : C, IsZero ((G 0).obj X))
    (hstep : ∀ k < n, ShortExactFunctorSeq E E' (G k) (G (k + 1)) (Q k) (ι k) (π k)) :
    TauCeti.ExactK0.map (G n) (hG n) =
      ∑ k ∈ Finset.range n, TauCeti.ExactK0.map (Q k) (hQ k) := by
  rw [exactK0Map_natFiltration_eq_add_sum n G hG Q hQ ι π hstep,
    exactK0Map_eq_zero_of_isZero (hG 0) hzero, zero_add]

/-- **Finite Filtration Additivity (`Fin`-indexed form)**: given a finite filtration
`G : Fin (n + 1) → C ⥤ D` starting at an objectwise zero functor `G 0` with graded quotient steps
`G k.castSucc ⟶ G k.succ ⟶ Q k` (`k : Fin n`), `(G (Fin.last n))_* = ∑ k : Fin n, (Q k)_*`. -/
theorem exactK0Map_finFiltration_eq_sum {E : TauCeti.ExactStructure C}
    {E' : TauCeti.ExactStructure D}
    (n : ℕ) (G : Fin (n + 1) → C ⥤ D) [∀ i, (G i).Additive]
    (hG : ∀ i, E.IsConflationExact E' (G i))
    (Q : Fin n → C ⥤ D) [∀ k, (Q k).Additive]
    (hQ : ∀ k, E.IsConflationExact E' (Q k))
    (ι : ∀ k : Fin n, G k.castSucc ⟶ G k.succ)
    (π : ∀ k : Fin n, G k.succ ⟶ Q k)
    (hzero : ∀ X : C, IsZero ((G 0).obj X))
    (hstep : ∀ k : Fin n,
      ShortExactFunctorSeq E E' (G k.castSucc) (G k.succ) (Q k) (ι k) (π k)) :
    TauCeti.ExactK0.map (G (Fin.last n)) (hG (Fin.last n)) =
      ∑ k : Fin n, TauCeti.ExactK0.map (Q k) (hQ k) := by
  induction n with
  | zero =>
    rw [Fintype.sum_empty]
    exact exactK0Map_eq_zero_of_isZero (hG (Fin.last 0)) hzero
  | succ m ih =>
    let G' : Fin (m + 1) → C ⥤ D := fun i ↦ G i.castSucc
    let hG' : ∀ i : Fin (m + 1), E.IsConflationExact E' (G' i) := fun i ↦ hG i.castSucc
    let Q' : Fin m → C ⥤ D := fun k ↦ Q k.castSucc
    let hQ' : ∀ k : Fin m, E.IsConflationExact E' (Q' k) := fun k ↦ hQ k.castSucc
    let ι' : ∀ k : Fin m, G' k.castSucc ⟶ G' k.succ := fun k ↦ ι k.castSucc
    let π' : ∀ k : Fin m, G' k.succ ⟶ Q' k := fun k ↦ π k.castSucc
    have hstep' : ∀ k : Fin m,
        ShortExactFunctorSeq E E' (G' k.castSucc) (G' k.succ) (Q' k) (ι' k) (π' k) :=
      fun k ↦ hstep k.castSucc
    have hprev := ih G' hG' Q' hQ' ι' π' hzero hstep'
    have htop := exactK0Map_middle_eq_add (hstep (Fin.last m))
    rw [Fin.sum_univ_castSucc, ← hprev]
    exact htop

end AdditivityOnExactK0

end ExactFunctorCalculus

/-! ### 6. Concrete Non-Split Functor Extension Over Projective `ℤ`-Modules -/

section NonSplitIntExtension

/-- Scalar multiplication by `2` as a `ℤ`-linear endomorphism of `M`. -/
def twoSMulLinear (M : Type) [AddCommGroup M] [Module ℤ M] : M →ₗ[ℤ] M :=
  (2 : ℤ) • LinearMap.id

/-- The submodule `2M` of even multiples in a `ℤ`-module `M`. -/
def twoSMulSubmodule (M : Type) [AddCommGroup M] [Module ℤ M] : Submodule ℤ M :=
  LinearMap.range (twoSMulLinear M)

/-- Every `ℤ`-linear map `f : M →ₗ[ℤ] N` maps `2M` into `2N`. -/
theorem twoSMulSubmodule_le_comap {M N : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f : M →ₗ[ℤ] N) :
    twoSMulSubmodule M ≤ Submodule.comap f (twoSMulSubmodule N) := by
  rintro _ ⟨x, rfl⟩
  refine ⟨f x, ?_⟩
  simp [twoSMulLinear]

/-- Mod-`2` quotient carrier `M / 2M` of a `ℤ`-module `M`. -/
@[expose] def ModTwoQuot (M : Type) [AddCommGroup M] [Module ℤ M] : Type :=
  M ⧸ twoSMulSubmodule M

/-- Additive group structure on `ModTwoQuot M`. -/
instance instAddCommGroupModTwoQuot (M : Type) [AddCommGroup M] [Module ℤ M] :
    AddCommGroup (ModTwoQuot M) :=
  Submodule.Quotient.addCommGroup (twoSMulSubmodule M)

/-- `ℤ`-module structure on `ModTwoQuot M`. -/
instance instModuleIntModTwoQuot (M : Type) [AddCommGroup M] [Module ℤ M] :
    Module ℤ (ModTwoQuot M) :=
  Submodule.Quotient.module (twoSMulSubmodule M)

/-- Canonical `ℤ`-linear quotient projection `M →ₗ[ℤ] ModTwoQuot M`. -/
def modTwoMkQ (M : Type) [AddCommGroup M] [Module ℤ M] : M →ₗ[ℤ] ModTwoQuot M :=
  (twoSMulSubmodule M).mkQ

/-- Surjectivity of `modTwoMkQ M`. -/
theorem modTwoMkQ_surjective (M : Type) [AddCommGroup M] [Module ℤ M] :
    Function.Surjective (modTwoMkQ M) :=
  (twoSMulSubmodule M).mkQ_surjective

/-- Finiteness of `ModTwoQuot M` over `ℤ` whenever `M` is finitely generated over `ℤ`. -/
instance instModuleFiniteModTwoQuot (M : Type) [AddCommGroup M] [Module ℤ M]
    [Module.Finite ℤ M] : Module.Finite ℤ (ModTwoQuot M) :=
  Module.Finite.of_surjective (modTwoMkQ M) (modTwoMkQ_surjective M)

/-- Functorial `ℤ`-linear map `ModTwoQuot M →ₗ[ℤ] ModTwoQuot N` induced by `f : M →ₗ[ℤ] N`. -/
def modTwoMapQ {M N : Type} [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N]
    (f : M →ₗ[ℤ] N) : ModTwoQuot M →ₗ[ℤ] ModTwoQuot N :=
  Submodule.mapQ (twoSMulSubmodule M) (twoSMulSubmodule N) f (twoSMulSubmodule_le_comap f)

private theorem ker_modTwoMkQ (M : Type) [AddCommGroup M] [Module ℤ M] :
    LinearMap.ker (modTwoMkQ M) = twoSMulSubmodule M :=
  Submodule.ker_mkQ (twoSMulSubmodule M)

@[simp]
private theorem modTwoMapQ_id (M : Type) [AddCommGroup M] [Module ℤ M] :
    modTwoMapQ (LinearMap.id : M →ₗ[ℤ] M) = LinearMap.id := by
  ext x
  exact Submodule.Quotient.induction_on (twoSMulSubmodule M) x fun _ ↦ rfl

@[simp]
private theorem modTwoMapQ_comp {M N K : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] [AddCommGroup K] [Module ℤ K]
    (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] K) :
    modTwoMapQ (g.comp f) = (modTwoMapQ g).comp (modTwoMapQ f) := by
  ext x
  exact Submodule.Quotient.induction_on (twoSMulSubmodule M) x fun _ ↦ rfl

@[simp]
private theorem modTwoMapQ_add {M N : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f g : M →ₗ[ℤ] N) :
    modTwoMapQ (f + g) = modTwoMapQ f + modTwoMapQ g := by
  ext x
  exact Submodule.Quotient.induction_on (twoSMulSubmodule M) x fun _ ↦ rfl

@[simp]
private theorem modTwoMapQ_comp_mkQ {M N : Type} [AddCommGroup M] [Module ℤ M]
    [AddCommGroup N] [Module ℤ N] (f : M →ₗ[ℤ] N) :
    (modTwoMapQ f).comp (modTwoMkQ M) = (modTwoMkQ N).comp f := by rfl

@[simp]
private theorem modTwoMkQ_comp_twoSMulLinear (M : Type) [AddCommGroup M] [Module ℤ M] :
    (modTwoMkQ M).comp (twoSMulLinear M) = 0 := by
  ext x
  change (twoSMulSubmodule M).mkQ (twoSMulLinear M x) = 0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact ⟨x, rfl⟩

private theorem twoSMulLinear_injective_of_projective
    (P : (TauCeti.finiteProjectiveModules ℤ).FullSubcategory) :
    Function.Injective (twoSMulLinear P.obj) := by
  intro x y hxy
  rw [← sub_eq_zero]
  have hdiff : (2 : ℤ) • (x - y) = 0 := by
    have hlin : twoSMulLinear P.obj (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    exact hlin
  obtain ⟨s, hs⟩ := Module.projective_lifting_property
    (Finsupp.linearCombination ℤ (_root_.id : P.obj → P.obj)) LinearMap.id
    (Finsupp.linearCombination_id_surjective ℤ P.obj)
  have hsx : (2 : ℤ) • s (x - y) = 0 := by
    rw [← map_zsmul, hdiff, map_zero]
  have hsz : s (x - y) = 0 := (smul_eq_zero.mp hsx).resolve_left (by omega)
  have hid : (Finsupp.linearCombination ℤ (_root_.id : P.obj → P.obj)) (s (x - y)) = x - y :=
    LinearMap.congr_fun hs (x - y)
  rw [hsz, map_zero] at hid
  exact hid.symm

/-- Forgetful inclusion functor `J : (finiteProjectiveModules ℤ).FullSubcategory ⥤ FGModuleCat ℤ`
sending a finitely generated projective `ℤ`-module `P` to `P`. -/
@[expose, simps]
def projIntInclusion :
    (TauCeti.finiteProjectiveModules ℤ).FullSubcategory ⥤ FGModuleCat.{0} ℤ where
  obj P := FGModuleCat.of ℤ P.obj
  map f := FGModuleCat.ofHom f.hom.hom

/-- Additivity of `projIntInclusion`. -/
instance instAdditiveProjIntInclusion : projIntInclusion.Additive where

/-- Covariant mod-`2` quotient functor
`R₂ : (finiteProjectiveModules ℤ).FullSubcategory ⥤ FGModuleCat ℤ` sending `P` to `P / 2P`. -/
@[expose, simps]
def projIntModTwoFunctor :
    (TauCeti.finiteProjectiveModules ℤ).FullSubcategory ⥤ FGModuleCat.{0} ℤ where
  obj P := FGModuleCat.of ℤ (ModTwoQuot P.obj)
  map f := FGModuleCat.ofHom (modTwoMapQ f.hom.hom)
  map_id _ := by
    apply FGModuleCat.hom_ext
    simp
  map_comp _ _ := by
    apply FGModuleCat.hom_ext
    simp

/-- Additivity of `projIntModTwoFunctor`. -/
instance instAdditiveProjIntModTwoFunctor : projIntModTwoFunctor.Additive where
  map_add {_ _} {f g} := by
    apply FGModuleCat.hom_ext
    exact modTwoMapQ_add f.hom.hom g.hom.hom

/-- Multiplication-by-`2` natural transformation `μ₂ : projIntInclusion ⟶ projIntInclusion`. -/
@[expose, simps]
def projIntMulTwoNat : projIntInclusion ⟶ projIntInclusion where
  app P := FGModuleCat.ofHom (twoSMulLinear P.obj)
  naturality _ _ f := by
    apply FGModuleCat.hom_ext
    ext x
    dsimp [projIntInclusion, twoSMulLinear]
    exact (map_zsmul f.hom.hom (2 : ℤ) x).symm

/-- Mod-`2` quotient natural transformation `q₂ : projIntInclusion ⟶ projIntModTwoFunctor`. -/
@[expose, simps]
def projIntModTwoQuotNat : projIntInclusion ⟶ projIntModTwoFunctor where
  app P := FGModuleCat.ofHom (modTwoMkQ P.obj)
  naturality _ _ f := by
    apply FGModuleCat.hom_ext
    exact (modTwoMapQ_comp_mkQ f.hom.hom).symm

/-- Conflation-exactness of `projIntInclusion` from `finiteProjectiveModulesExactStructure ℤ` to
`finiteModulesExactStructure ℤ`. -/
theorem isConflationExact_projIntInclusion :
    (TauCeti.finiteProjectiveModulesExactStructure ℤ).IsConflationExact
      (TauCeti.finiteModulesExactStructure ℤ) projIntInclusion := by
  rw [TauCeti.finiteProjectiveModulesExactStructure_eq_split ℤ]
  exact isConflationExact_of_split (TauCeti.finiteModulesExactStructure ℤ) projIntInclusion

/-- Conflation-exactness of `projIntModTwoFunctor` from `finiteProjectiveModulesExactStructure ℤ`
to `finiteModulesExactStructure ℤ`. -/
theorem isConflationExact_projIntModTwoFunctor :
    (TauCeti.finiteProjectiveModulesExactStructure ℤ).IsConflationExact
      (TauCeti.finiteModulesExactStructure ℤ) projIntModTwoFunctor := by
  rw [TauCeti.finiteProjectiveModulesExactStructure_eq_split ℤ]
  exact isConflationExact_of_split (TauCeti.finiteModulesExactStructure ℤ) projIntModTwoFunctor

/-- **Concrete short exact sequence of conflation-exact functors**
`projIntInclusion ⟶[×2] projIntInclusion ⟶ projIntModTwoFunctor` from finitely generated projective
`ℤ`-modules to finitely generated `ℤ`-modules. -/
theorem projIntModTwo_shortExactFunctorSeq :
    ShortExactFunctorSeq
      (TauCeti.finiteProjectiveModulesExactStructure ℤ)
      (TauCeti.finiteModulesExactStructure ℤ)
      projIntInclusion projIntInclusion projIntModTwoFunctor
      projIntMulTwoNat projIntModTwoQuotNat where
  exact₁ := isConflationExact_projIntInclusion
  exact₂ := isConflationExact_projIntInclusion
  exact₃ := isConflationExact_projIntModTwoFunctor
  zero_comp := by
    ext P : 2
    apply FGModuleCat.hom_ext
    exact modTwoMkQ_comp_twoSMulLinear P.obj
  conflation_app P := by
    rw [TauCeti.finiteModulesExactStructure_conflation_iff]
    refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
    · rw [LinearMap.exact_iff]
      exact ker_modTwoMkQ P.obj
    · exact twoSMulLinear_injective_of_projective P
    · exact modTwoMkQ_surjective P.obj

/-- The rank-one free `ℤ`-module `ℤ` as an object of
`(TauCeti.finiteProjectiveModules ℤ).FullSubcategory`. -/
def freeRankOneIntObj : (TauCeti.finiteProjectiveModules ℤ).FullSubcategory :=
  ⟨ModuleCat.of ℤ ℤ, TauCeti.finiteProjectiveModules_iff.mpr ⟨inferInstance, inferInstance⟩⟩

private theorem modTwoMkQ_one_ne_zero : modTwoMkQ ℤ (1 : ℤ) ≠ 0 := by
  intro h0
  change (twoSMulSubmodule ℤ).mkQ (1 : ℤ) = 0 at h0
  rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h0
  obtain ⟨k, hk⟩ := h0
  have hk' : (2 : ℤ) * k = 1 := by
    change (2 : ℤ) • k = 1 at hk
    simpa [smul_eq_mul] using hk
  omega

private theorem two_smul_modTwoMkQ_one : (2 : ℤ) • modTwoMkQ ℤ (1 : ℤ) = 0 := by
  rw [← map_zsmul]
  exact LinearMap.congr_fun (modTwoMkQ_comp_twoSMulLinear ℤ) (1 : ℤ)

private theorem not_exists_retract_projIntModTwoQuot_at_freeRankOne :
    ¬ ∃ (s : projIntModTwoFunctor.obj freeRankOneIntObj ⟶ projIntInclusion.obj freeRankOneIntObj)
        (h : projIntInclusion.obj freeRankOneIntObj ⟶ projIntModTwoFunctor.obj freeRankOneIntObj),
        s ≫ h = 𝟙 (projIntModTwoFunctor.obj freeRankOneIntObj) := by
  rintro ⟨s, h, hsh⟩
  let u : ModTwoQuot freeRankOneIntObj.obj := modTwoMkQ freeRankOneIntObj.obj (1 : ℤ)
  have hu_ne : u ≠ 0 := modTwoMkQ_one_ne_zero
  have h2u : (2 : ℤ) • u = 0 := two_smul_modTwoMkQ_one
  let φ : ModTwoQuot freeRankOneIntObj.obj →ₗ[ℤ] ℤ := s.hom.hom
  let ψ : ℤ →ₗ[ℤ] ModTwoQuot freeRankOneIntObj.obj := h.hom.hom
  have h2z : (2 : ℤ) * φ u = 0 := by
    have hsmul : (2 : ℤ) • φ u = 0 := by
      rw [← map_zsmul, h2u, map_zero]
    simpa [smul_eq_mul] using hsmul
  have hz : φ u = 0 := by omega
  have hu_eq : ψ (φ u) = u := by
    have hcomp := congrArg (fun t ↦ t.hom.hom) hsh
    exact LinearMap.congr_fun hcomp u
  rw [hz, map_zero] at hu_eq
  exact hu_ne hu_eq.symm

/-- At `P₀ = ℤ`, the quotient morphism `projIntModTwoQuotNat.app freeRankOneIntObj : ℤ ⟶ ℤ / 2ℤ`
admits no `ℤ`-linear section `s` with `s ≫ q₂(ℤ) = 𝟙 (ℤ / 2ℤ)`. -/
theorem not_exists_section_projIntModTwo_at_freeRankOne :
    ¬ ∃ s : projIntModTwoFunctor.obj freeRankOneIntObj ⟶ projIntInclusion.obj freeRankOneIntObj,
      s ≫ projIntModTwoQuotNat.app freeRankOneIntObj =
        𝟙 (projIntModTwoFunctor.obj freeRankOneIntObj) := by
  rintro ⟨s, hs⟩
  exact not_exists_retract_projIntModTwoQuot_at_freeRankOne
    ⟨s, projIntModTwoQuotNat.app freeRankOneIntObj, hs⟩

/-- Consequently, `projIntModTwoQuotNat : projIntInclusion ⟶ projIntModTwoFunctor` admits no
natural section `σ : projIntModTwoFunctor ⟶ projIntInclusion`. -/
theorem not_exists_natSection_projIntModTwo :
    ¬ ∃ σ : projIntModTwoFunctor ⟶ projIntInclusion,
      σ ≫ projIntModTwoQuotNat = 𝟙 projIntModTwoFunctor := by
  rintro ⟨σ, hσ⟩
  refine not_exists_section_projIntModTwo_at_freeRankOne ⟨σ.app freeRankOneIntObj, ?_⟩
  rw [← NatTrans.comp_app, hσ, NatTrans.id_app]

/-- Stronger non-splitting at `P₀ = ℤ`: `ℤ` is not isomorphic in `FGModuleCat ℤ` to the biproduct
`ℤ ⊞ (ℤ / 2ℤ)`, because `ℤ` is torsion-free while `ℤ ⊞ (ℤ / 2ℤ)` carries a nonzero `2`-torsion
summand. -/
theorem isEmpty_iso_projIntModTwo_biprod_at_freeRankOne :
    IsEmpty
      (projIntInclusion.obj freeRankOneIntObj ≅
        (biprodFunctor projIntInclusion projIntModTwoFunctor).obj freeRankOneIntObj) := by
  refine ⟨fun e ↦ ?_⟩
  let e' : projIntInclusion.obj freeRankOneIntObj ≅
      (projIntInclusion.obj freeRankOneIntObj ⊞ projIntModTwoFunctor.obj freeRankOneIntObj) := e
  refine not_exists_retract_projIntModTwoQuot_at_freeRankOne
    ⟨biprod.inr ≫ e'.inv, e'.hom ≫ biprod.snd, ?_⟩
  rw [Category.assoc, Iso.inv_hom_id_assoc, biprod.inr_snd]

/-- `projIntInclusion` and `biprodFunctor projIntInclusion projIntModTwoFunctor` are not naturally
isomorphic as functors `(finiteProjectiveModules ℤ).FullSubcategory ⥤ FGModuleCat ℤ`. -/
theorem isEmpty_natIso_projIntModTwo_biprod :
    IsEmpty (projIntInclusion ≅ biprodFunctor projIntInclusion projIntModTwoFunctor) :=
  ⟨fun e ↦ (isEmpty_iso_projIntModTwo_biprod_at_freeRankOne).false (e.app freeRankOneIntObj)⟩

/-- Despite non-splitting of `J ⟶[×2] J ⟶ R₂`, Quillen's Additivity Theorem forces the induced
homomorphism `(R₂)_* : K₀(proj ℤ) →+ G₀(mod ℤ)` of `projIntModTwoFunctor` to vanish identically. -/
theorem exactK0Map_projIntModTwoFunctor_eq_zero :
    TauCeti.ExactK0.map.{0, 0} projIntModTwoFunctor isConflationExact_projIntModTwoFunctor = 0 := by
  have hadd := exactK0Map_middle_eq_add.{0, 0} projIntModTwo_shortExactFunctorSeq
  have hself :
      projIntModTwo_shortExactFunctorSeq.exact₂ = projIntModTwo_shortExactFunctorSeq.exact₁ := by
    rfl
  have hmod :
      projIntModTwo_shortExactFunctorSeq.exact₃ = isConflationExact_projIntModTwoFunctor := by
    rfl
  rw [hself, hmod] at hadd
  exact add_eq_left.mp hadd.symm

end NonSplitIntExtension

end PaperLib.Algebra.KTheory.ExactFunctors
