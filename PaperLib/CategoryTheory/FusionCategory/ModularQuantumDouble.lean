module

public import PaperLib.CategoryTheory.FusionCategory.CenterAdjunction
public import PaperLib.CategoryTheory.FusionCategory.DeligneProduct
public import PaperLib.CategoryTheory.ModularTensorExtension.ModularCategory
public import PaperLib.CategoryTheory.Monoidal.Transparent

import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.CategoryTheory.Linear.Biproduct
import TauCeti.CategoryTheory.Monoidal.Pivotal.Tensor
import TauCeti.CategoryTheory.Semisimple.Finrank
import TauCeti.CategoryTheory.Semisimple.Rigid

/-!
# Modular Quantum Double Equivalence and Central Induction of the Unit

Let `C` be a modular fusion category over an algebraically closed field `k`, with braiding-reversed
partner `BraidedRev C` and Drinfeld center `Center C`. Following Müger and
Drinfeld–Gelaki–Nikshych–Ostrik, this module constructs the braided strong monoidal embeddings
`centerEmbedPos C : C ⥤ Center C` and `centerEmbedRev C : BraidedRev C ⥤ Center C`, proves that
their images Müger-centralize each other in `Center C`, assembles the braided bilinear lift
`quantumDoubleFunctor k C : DeligneProd k C (BraidedRev C) ⥤ Center C`, proves that it is an
equivalence of categories (`quantumDoubleEquiv k C`), and deduces the multiplicity-free
decomposition of `(Center.induction k C).obj (𝟙_ C)` into simple summands `Ψ(S ⊠ Sᘁ)` of
Frobenius–Perron dimension `FPdim(S)²`.

Along the way we prove over an arbitrary algebraically closed field `k` (arbitrary characteristic)
that every transparent simple object in a modular category is isomorphic to `𝟙_ C`
(`nonempty_iso_unit_of_braiding_comp_braiding_eq_id`) and that every modular category has nonzero
categorical global dimension (`IsModularCategory.globalDim_ne_zero`).

## Main declarations

* `CategoryTheory.BraidedRev.simpleClassesEquiv`,
  `CategoryTheory.BraidedRev.frobeniusPerronDim_eq_unrev`,
  `CategoryTheory.BraidedRev.frobeniusPerronDim_of`,
  `CategoryTheory.BraidedRev.frobeniusPerronGlobalDim_eq`.
* `CategoryTheory.centerEmbedPos`, `CategoryTheory.centerEmbedRev`,
  `CategoryTheory.centerEmbedPos_braidedCentralizes_centerEmbedRev`,
  `CategoryTheory.quantumDoubleFunctor`, `CategoryTheory.quantumDoubleFunctorObjBoxIso`.
* `CategoryTheory.nonempty_iso_unit_of_braiding_comp_braiding_eq_id`,
  `CategoryTheory.isTransparent_simple_iff_nonempty_iso_unit`,
  `CategoryTheory.IsModularCategory.globalDim_ne_zero`,
  `CategoryTheory.IsModularCategory.isFiniteSemisimpleCategory_center`.
* `CategoryTheory.finrank_hom_centerEmbedPos_centerEmbedRev`,
  `CategoryTheory.finrank_hom_quantumDoubleFunctor_simpleBox`,
  `CategoryTheory.quantumDoubleEquiv`, `CategoryTheory.quantumDoubleSimpleClassesEquiv`.
* `CategoryTheory.centerInductionUnitIso`, `CategoryTheory.centerInductionUnitSimpleEquiv`,
  `CategoryTheory.frobeniusPerronDim_centerInductionUnitSimpleEquiv`.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.BraidedCategory CategoryTheory.ExactPairing
open scoped Matrix

namespace CategoryTheory

universe w w' v u

/-! ### Braiding Reversal: Simple Classes and Frobenius–Perron Dimensions -/

namespace BraidedRev

section BasicInstances

variable {C : Type u} [Category.{v} C]

/-- Finite-dimensionality of morphism spaces in `BraidedRev C` inherited from `C`. -/
instance instFiniteDimensionalHom (R : Type*) [DivisionRing R] [Preadditive C] [Linear R C]
    [∀ X Y : C, FiniteDimensional R (X ⟶ Y)] (X Y : BraidedRev C) :
    FiniteDimensional R (X ⟶ Y) :=
  inferInstanceAs (FiniteDimensional R (X.unrev ⟶ Y.unrev))

/-- `BraidedRev.unrevFunctor C` is `R`-linear. -/
instance instLinearUnrevFunctor (R : Type*) [Semiring R] [Preadditive C] [Linear R C] :
    (unrevFunctor C).Linear R where

/-- `BraidedRev.ofFunctor C` is `R`-linear. -/
instance instLinearOfFunctor (R : Type*) [Semiring R] [Preadditive C] [Linear R C] :
    (ofFunctor C).Linear R where

/-- Essential smallness of `BraidedRev C` transferred along `BraidedRev.equiv C`. -/
instance instEssentiallySmall [EssentiallySmall.{w'} C] : EssentiallySmall.{w'} (BraidedRev C) :=
  (essentiallySmall_congr (equiv C)).2 inferInstance

/-- Strong monoidal structure on `BraidedRev.unrevFunctor C : BraidedRev C ⥤ C`. -/
instance instMonoidalUnrevFunctor [MonoidalCategory C] : (unrevFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ C)
      μIso X Y := Iso.refl (X.unrev ⊗ Y.unrev)
      μIso_hom_natural_left f X' := by
        change MonoidalCategory.whiskerRight (C := C) f X'.unrev ≫ 𝟙 _ =
          𝟙 _ ≫ MonoidalCategory.whiskerRight (C := C) f X'.unrev; simp
      μIso_hom_natural_right X' f := by
        change MonoidalCategory.whiskerLeft (C := C) X'.unrev f ≫ 𝟙 _ =
          𝟙 _ ≫ MonoidalCategory.whiskerLeft (C := C) X'.unrev f; simp
      associativity X Y Z := by
        change 𝟙 (X.unrev ⊗ Y.unrev) ▷ Z.unrev ≫ 𝟙 _ ≫ (α_ X.unrev Y.unrev Z.unrev).hom =
          (α_ X.unrev Y.unrev Z.unrev).hom ≫ X.unrev ◁ 𝟙 (Y.unrev ⊗ Z.unrev) ≫ 𝟙 _; simp
      left_unitality X := by
        change (λ_ X.unrev).hom = 𝟙 (𝟙_ C) ▷ X.unrev ≫ 𝟙 _ ≫ (λ_ X.unrev).hom; simp
      right_unitality X := by
        change (ρ_ X.unrev).hom = X.unrev ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X.unrev).hom; simp }

/-- Strong monoidal structure on `BraidedRev.ofFunctor C : C ⥤ BraidedRev C`. -/
instance instMonoidalOfFunctor [MonoidalCategory C] : (ofFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (of (𝟙_ C))
      μIso X Y := Iso.refl (of (X ⊗ Y))
      μIso_hom_natural_left {X Y} f X' := by
        change (f ▷ X' : X ⊗ X' ⟶ Y ⊗ X') ≫ 𝟙 _ = 𝟙 _ ≫ (f ▷ X' : X ⊗ X' ⟶ Y ⊗ X'); simp
      μIso_hom_natural_right {X Y} X' f := by
        change (X' ◁ f : X' ⊗ X ⟶ X' ⊗ Y) ≫ 𝟙 _ = 𝟙 _ ≫ (X' ◁ f : X' ⊗ X ⟶ X' ⊗ Y); simp
      associativity X Y Z := by
        change 𝟙 (X ⊗ Y) ▷ Z ≫ 𝟙 _ ≫ (α_ X Y Z).hom = (α_ X Y Z).hom ≫ X ◁ 𝟙 (Y ⊗ Z) ≫ 𝟙 _; simp
      left_unitality X := by change (λ_ X).hom = 𝟙 (𝟙_ C) ▷ X ≫ 𝟙 _ ≫ (λ_ X).hom; simp
      right_unitality X := by change (ρ_ X).hom = X ◁ 𝟙 (𝟙_ C) ≫ 𝟙 _ ≫ (ρ_ X).hom; simp }

variable (C) in
/-- Canonical bijection `SimpleClasses (BraidedRev C) ≃ SimpleClasses C` induced by `equiv C`. -/
def simpleClassesEquiv [Preadditive C] :
    TauCeti.SimpleClasses (BraidedRev C) ≃ TauCeti.SimpleClasses C :=
  TauCeti.SimpleClasses.equiv (equiv C)

@[simp] theorem simpleClassesEquiv_classOf_of [Preadditive C] (X : C) [Simple X] :
    simpleClassesEquiv C (TauCeti.SimpleClasses.classOf (of X)) =
      TauCeti.SimpleClasses.classOf X := by
  change TauCeti.SimpleClasses.equiv (equiv C) (TauCeti.SimpleClasses.classOf (of X)) = _
  rw [TauCeti.SimpleClasses.equiv_apply_classOf]; rfl

@[simp] theorem simpleClassesEquiv_symm_classOf [Preadditive C] (X : C) [Simple X] :
    (simpleClassesEquiv C).symm (TauCeti.SimpleClasses.classOf X) =
      TauCeti.SimpleClasses.classOf (of X) :=
  (simpleClassesEquiv C).injective (by rw [Equiv.apply_symm_apply, simpleClassesEquiv_classOf_of])

/-- Representative isomorphism `(simpleClassesEquiv C T).repr ≅ T.repr.unrev` in `C`. -/
def simpleClassesEquivReprIso [Preadditive C] (T : TauCeti.SimpleClasses (BraidedRev C)) :
    (simpleClassesEquiv C T).repr ≅ T.repr.unrev :=
  TauCeti.SimpleClasses.equivApplyReprIso (equiv C) T

/-- Representative isomorphism `((simpleClassesEquiv C).symm S).repr ≅ of S.repr`. -/
def simpleClassesEquivSymmReprIso [Preadditive C] (S : TauCeti.SimpleClasses C) :
    ((simpleClassesEquiv C).symm S).repr ≅ of S.repr :=
  have h : (simpleClassesEquiv C).symm S = TauCeti.SimpleClasses.classOf (of S.repr) := by
    conv_lhs => rw [← TauCeti.SimpleClasses.classOf_repr S]
    exact simpleClassesEquiv_symm_classOf S.repr
  eqToIso (congrArg TauCeti.SimpleClasses.repr h) ≪≫ TauCeti.SimpleClasses.classOfReprIso _

/-- Finiteness of `SimpleClasses (BraidedRev C)` inherited from `C`. -/
instance instFiniteSimpleClasses [Preadditive C] [Finite (TauCeti.SimpleClasses C)] :
    Finite (TauCeti.SimpleClasses (BraidedRev C)) :=
  Finite.of_equiv _ (simpleClassesEquiv C).symm

/-- `Fintype` structure on `SimpleClasses (BraidedRev C)` inherited from `C`. -/
instance instFintypeSimpleClasses [Preadditive C] [Fintype (TauCeti.SimpleClasses C)] :
    Fintype (TauCeti.SimpleClasses (BraidedRev C)) :=
  Fintype.ofEquiv _ (simpleClassesEquiv C).symm

end BasicInstances

section FrobeniusPerron

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [RigidCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [EssentiallySmall.{w'} C]

attribute [local instance] Abelian.hasFiniteBiproducts

/-- The Frobenius–Perron dimension of `X : BraidedRev C` equals that of `X.unrev` in `C`. -/
theorem frobeniusPerronDim_eq_unrev [Finite (TauCeti.SimpleClasses C)] (X : BraidedRev C) :
    TauCeti.frobeniusPerronDim.{w'} k X = TauCeti.frobeniusPerronDim.{w'} k X.unrev := by
  let _ : HasBinaryBiproducts C := hasBinaryBiproducts_of_finite_biproducts C
  let _ : HasBinaryBiproducts (BraidedRev C) :=
    hasBinaryBiproducts_of_finite_biproducts (BraidedRev C)
  let χ : TauCeti.SplitK0.{w'} (BraidedRev C) →+* ℝ :=
    (TauCeti.SplitK0.frobeniusPerronChar.{w'} k C).comp
      (TauCeti.SplitK0.mapRingHom (unrevFunctor C))
  have hχ : χ = TauCeti.SplitK0.frobeniusPerronChar.{w'} k (BraidedRev C) :=
    TauCeti.SplitK0.eq_frobeniusPerronChar.{w'} k fun S ↦ by
      change TauCeti.SplitK0.frobeniusPerronChar.{w'} k C
        (TauCeti.SplitK0.mapRingHom (unrevFunctor C)
          (TauCeti.SplitK0.simpleBasis (BraidedRev C) S)) ≥ 0
      rw [TauCeti.SplitK0.simpleBasis_apply, TauCeti.SplitK0.mapRingHom_of,
        TauCeti.SplitK0.frobeniusPerronChar_of]
      exact TauCeti.frobeniusPerronDim_nonneg.{w'} k S.repr.unrev
  have hX := DFunLike.congr_fun hχ (TauCeti.SplitK0.of X)
  change TauCeti.SplitK0.frobeniusPerronChar.{w'} k C
      (TauCeti.SplitK0.mapRingHom (unrevFunctor C) (TauCeti.SplitK0.of X)) =
    TauCeti.SplitK0.frobeniusPerronChar.{w'} k (BraidedRev C) (TauCeti.SplitK0.of X) at hX
  rw [TauCeti.SplitK0.mapRingHom_of, TauCeti.SplitK0.frobeniusPerronChar_of,
    TauCeti.SplitK0.frobeniusPerronChar_of] at hX
  exact hX.symm

/-- Wrapping an object in `BraidedRev.of` preserves its Frobenius–Perron dimension. -/
@[simp] theorem frobeniusPerronDim_of [Finite (TauCeti.SimpleClasses C)] (X : C) :
    TauCeti.frobeniusPerronDim.{w'} k (of X) = TauCeti.frobeniusPerronDim.{w'} k X :=
  frobeniusPerronDim_eq_unrev k (of X)

variable (C) in
/-- Global Frobenius–Perron dimension is invariant under braiding reversal. -/
@[simp] theorem frobeniusPerronGlobalDim_eq [Fintype (TauCeti.SimpleClasses C)] :
    TauCeti.frobeniusPerronGlobalDim.{w'} k (BraidedRev C) =
      TauCeti.frobeniusPerronGlobalDim.{w'} k C := by
  rw [TauCeti.frobeniusPerronGlobalDim_def, TauCeti.frobeniusPerronGlobalDim_def]
  refine Fintype.sum_equiv (simpleClassesEquiv C) _ _ fun T ↦ ?_
  rw [frobeniusPerronDim_eq_unrev,
    TauCeti.frobeniusPerronDim_eq_of_iso k (simpleClassesEquivReprIso T)]

end FrobeniusPerron

end BraidedRev

/-! ### Canonical Braided Embeddings into the Drinfeld Center -/

section Embeddings

variable (C : Type u) [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The **positive braided Drinfeld-center embedding** `ι_+ : C ⥤ Center C`, sending each object
`X : C` to `⟨X, β_{X, -}⟩` and each morphism `f : X ⟶ Y` to `f`. -/
@[expose] def centerEmbedPos : C ⥤ Center C where
  obj X := ⟨X, { β Z := β_ X Z }⟩
  map f := { f := f, comm U := braiding_naturality_left f U }

/-- Definitional agreement of `centerEmbedPos C` with `Center.ofBraided C`. -/
theorem centerEmbedPos_def : centerEmbedPos C = Center.ofBraided C := by rfl

variable {C} in @[simp] theorem centerEmbedPos_obj_fst (X : C) : ((centerEmbedPos C).obj X).1 = X :=
  by rfl

variable {C} in @[simp] theorem centerEmbedPos_obj_β_hom (X U : C) :
    (((centerEmbedPos C).obj X).2.β U).hom = (β_ X U).hom := by rfl

variable {C} in @[simp] theorem centerEmbedPos_obj_β_inv (X U : C) :
    (((centerEmbedPos C).obj X).2.β U).inv = (β_ X U).inv := by rfl

variable {C} in @[simp] theorem centerEmbedPos_map_f {X Y : C} (f : X ⟶ Y) :
    ((centerEmbedPos C).map f).f = f := by rfl

/-- `centerEmbedPos C` is faithful. -/
instance instFaithfulCenterEmbedPos : (centerEmbedPos C).Faithful := ⟨congrArg Center.Hom.f⟩

/-- `centerEmbedPos C` is additive when `C` is preadditive and monoidal preadditive. -/
instance instAdditiveCenterEmbedPos [Preadditive C] [MonoidalPreadditive C] :
    (centerEmbedPos C).Additive := ⟨by intros; ext; rfl⟩

/-- `centerEmbedPos C` is `k`-linear when `C` is `k`-linear monoidal. -/
instance instLinearCenterEmbedPos (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : (centerEmbedPos C).Linear k :=
  ⟨by intros; ext; rfl⟩

/-- Strong monoidal structure on `centerEmbedPos C`. -/
instance instMonoidalCenterEmbedPos : (centerEmbedPos C).Monoidal :=
  inferInstanceAs (Center.ofBraided C).Monoidal

@[simp] theorem centerEmbedPos_ε_f : (Functor.LaxMonoidal.ε (centerEmbedPos C)).f = 𝟙 (𝟙_ C) :=
  Center.ofBraided_ε_f C

@[simp] theorem centerEmbedPos_η_f : (Functor.OplaxMonoidal.η (centerEmbedPos C)).f = 𝟙 (𝟙_ C) :=
  Center.ofBraided_η_f C

variable {C} in @[simp] theorem centerEmbedPos_μ_f (X Y : C) :
    (Functor.LaxMonoidal.μ (centerEmbedPos C) X Y).f = 𝟙 (X ⊗ Y) := Center.ofBraided_μ_f X Y

variable {C} in @[simp] theorem centerEmbedPos_δ_f (X Y : C) :
    (Functor.OplaxMonoidal.δ (centerEmbedPos C) X Y).f = 𝟙 (X ⊗ Y) := Center.ofBraided_δ_f X Y

/-- `centerEmbedPos C` is a braided strong monoidal functor. -/
instance instBraidedCenterEmbedPos : (centerEmbedPos C).Braided where
  braided X Y := by
    apply Center.ext; simp only [Center.comp_f, centerEmbedPos_μ_f, centerEmbedPos_map_f,
      Center.braiding_hom_f', centerEmbedPos_obj_β_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The **reverse-braided Drinfeld-center embedding** `ι_- : BraidedRev C ⥤ Center C`, sending
`Y : BraidedRev C` to `⟨Y.unrev, fun Z ↦ (β_ Z Y.unrev).symm⟩` and `f` to `f`. -/
@[expose] def centerEmbedRev : BraidedRev C ⥤ Center C where
  obj Y := ⟨Y.unrev, { β Z := (β_ Z Y.unrev).symm }⟩
  map f := { f := f, comm U := braiding_inv_naturality_left (C := C) f U }

/-- Definitional factorization of `centerEmbedRev C` through `Center.ofReverseBraided C`. -/
theorem centerEmbedRev_def :
    centerEmbedRev C = BraidedRev.unrevFunctor C ⋙ Center.ofReverseBraided C := by rfl

variable {C} in @[simp] theorem centerEmbedRev_obj_fst (Y : BraidedRev C) :
    ((centerEmbedRev C).obj Y).1 = Y.unrev := by rfl

variable {C} in @[simp] theorem centerEmbedRev_obj_β_hom (Y : BraidedRev C) (U : C) :
    (((centerEmbedRev C).obj Y).2.β U).hom = (β_ U Y.unrev).inv := by rfl

variable {C} in @[simp] theorem centerEmbedRev_obj_β_inv (Y : BraidedRev C) (U : C) :
    (((centerEmbedRev C).obj Y).2.β U).inv = (β_ U Y.unrev).hom := by rfl

variable {C} in @[simp] theorem centerEmbedRev_map_f {Y₁ Y₂ : BraidedRev C} (f : Y₁ ⟶ Y₂) :
    ((centerEmbedRev C).map f).f = f := by rfl

/-- `centerEmbedRev C` is faithful. -/
instance instFaithfulCenterEmbedRev : (centerEmbedRev C).Faithful := ⟨congrArg Center.Hom.f⟩

/-- `centerEmbedRev C` is additive when `C` is preadditive and monoidal preadditive. -/
instance instAdditiveCenterEmbedRev [Preadditive C] [MonoidalPreadditive C] :
    (centerEmbedRev C).Additive := ⟨by intros; ext; rfl⟩

/-- `centerEmbedRev C` is `k`-linear when `C` is `k`-linear monoidal. -/
instance instLinearCenterEmbedRev (k : Type w) [Semiring k] [Preadditive C] [Linear k C]
    [MonoidalPreadditive C] [MonoidalLinear k C] : (centerEmbedRev C).Linear k :=
  ⟨by intros; ext; rfl⟩

/-- Strong monoidal structure on `centerEmbedRev C`. -/
instance instMonoidalCenterEmbedRev : (centerEmbedRev C).Monoidal :=
  inferInstanceAs (BraidedRev.unrevFunctor C ⋙ Center.ofReverseBraided C).Monoidal

@[simp] theorem centerEmbedRev_ε_f : (Functor.LaxMonoidal.ε (centerEmbedRev C)).f = 𝟙 (𝟙_ C) :=
  Category.id_comp (𝟙 (𝟙_ C))

@[simp] theorem centerEmbedRev_η_f : (Functor.OplaxMonoidal.η (centerEmbedRev C)).f = 𝟙 (𝟙_ C) :=
  Category.id_comp (𝟙 (𝟙_ C))

variable {C} in @[simp] theorem centerEmbedRev_μ_f (X Y : BraidedRev C) :
    (Functor.LaxMonoidal.μ (centerEmbedRev C) X Y).f = 𝟙 (X.unrev ⊗ Y.unrev) :=
  Category.id_comp (𝟙 (X.unrev ⊗ Y.unrev))

variable {C} in @[simp] theorem centerEmbedRev_δ_f (X Y : BraidedRev C) :
    (Functor.OplaxMonoidal.δ (centerEmbedRev C) X Y).f = 𝟙 (X.unrev ⊗ Y.unrev) :=
  Category.id_comp (𝟙 (X.unrev ⊗ Y.unrev))

/-- `centerEmbedRev C : BraidedRev C ⥤ Center C` is a braided strong monoidal functor. -/
instance instBraidedCenterEmbedRev : (centerEmbedRev C).Braided where
  braided X Y := by
    apply Center.ext; simp only [Center.comp_f, centerEmbedRev_μ_f, centerEmbedRev_map_f,
      Center.braiding_hom_f', centerEmbedRev_obj_β_hom]
    exact (Category.id_comp _).trans (Category.comp_id _).symm

variable {C} in
/-- The double braiding of `(centerEmbedPos C).obj X` and `(centerEmbedRev C).obj Y` is `𝟙`. -/
theorem centerEmbedPos_braiding_comp_centerEmbedRev (X : C) (Y : BraidedRev C) :
    (β_ ((centerEmbedPos C).obj X) ((centerEmbedRev C).obj Y)).hom ≫
      (β_ ((centerEmbedRev C).obj Y) ((centerEmbedPos C).obj X)).hom =
      𝟙 ((centerEmbedPos C).obj X ⊗ (centerEmbedRev C).obj Y) := by
  apply Center.ext; change (β_ X Y.unrev).hom ≫ (β_ X Y.unrev).inv = 𝟙 (X ⊗ Y.unrev); simp

variable {C} in
/-- Every image of `centerEmbedPos C` Müger-centralizes every image of `centerEmbedRev C`. -/
theorem centerEmbedPos_braidedCentralizes_centerEmbedRev (X : C) (Y : BraidedRev C) :
    BraidedCentralizes ((centerEmbedPos C).obj X) ((centerEmbedRev C).obj Y) :=
  (braidedCentralizes_iff_braiding_comp_braiding _ _).mpr
    (centerEmbedPos_braiding_comp_centerEmbedRev X Y)

end Embeddings

/-! ### The Quantum Double Functor `DeligneProd k C (BraidedRev C) ⥤ Center C` -/

section QuantumDoubleFunctor

private structure BoxULift (B : Type u) : Type (max u v) where down : B

private instance instCategoryBoxULift {B : Type u} [Category.{v} B] :
    Category.{v} (BoxULift.{v} B) where
  Hom X Y := X.down ⟶ Y.down
  id X := 𝟙 X.down
  comp f g := CategoryStruct.comp (obj := B) f g

private instance instPreadditiveBoxULift {B : Type u} [Category.{v} B] [Preadditive B] :
    Preadditive (BoxULift.{v} B) where
  homGroup X Y := inferInstanceAs (AddCommGroup (X.down ⟶ Y.down))
  add_comp _ _ _ f f' g := @Preadditive.add_comp B _ _ _ _ _ f f' g
  comp_add _ _ _ f g g' := @Preadditive.comp_add B _ _ _ _ _ f g g'

private instance instMonoidalBoxULift {B : Type u} [Category.{v} B] [MonoidalCategory B] :
    MonoidalCategory (BoxULift.{v} B) where
  tensorObj X Y := ⟨X.down ⊗ Y.down⟩
  whiskerLeft X _ _ f := MonoidalCategory.whiskerLeft (C := B) X.down f
  whiskerRight f Y := MonoidalCategory.whiskerRight (C := B) f Y.down
  tensorHom f g := MonoidalCategory.tensorHom (C := B) f g
  tensorUnit := ⟨𝟙_ B⟩
  associator X Y Z := ⟨(α_ X.down Y.down Z.down).hom, (α_ X.down Y.down Z.down).inv,
    (α_ X.down Y.down Z.down).hom_inv_id, (α_ X.down Y.down Z.down).inv_hom_id⟩
  leftUnitor X := ⟨(λ_ X.down).hom, (λ_ X.down).inv,
    (λ_ X.down).hom_inv_id, (λ_ X.down).inv_hom_id⟩
  rightUnitor X := ⟨(ρ_ X.down).hom, (ρ_ X.down).inv,
    (ρ_ X.down).hom_inv_id, (ρ_ X.down).inv_hom_id⟩
  tensorHom_def f g := @tensorHom_def B _ _ _ _ _ _ f g
  id_tensorHom_id X Y := @id_tensorHom_id B _ _ X.down Y.down
  tensorHom_comp_tensorHom f₁ f₂ g₁ g₂ := @tensorHom_comp_tensorHom B _ _ _ _ _ _ _ _ f₁ f₂ g₁ g₂
  whiskerLeft_id X Y := @whiskerLeft_id B _ _ X.down Y.down
  id_whiskerRight X Y := @id_whiskerRight B _ _ X.down Y.down
  associator_naturality f₁ f₂ f₃ := @associator_naturality B _ _ _ _ _ _ _ _ f₁ f₂ f₃
  leftUnitor_naturality f := @leftUnitor_naturality B _ _ _ _ f
  rightUnitor_naturality f := @rightUnitor_naturality B _ _ _ _ f
  pentagon W X Y Z := @pentagon B _ _ W.down X.down Y.down Z.down
  triangle X Y := @triangle B _ _ X.down Y.down

private instance instMonoidalPreadditiveBoxULift {B : Type u} [Category.{v} B] [Preadditive B]
    [MonoidalCategory B] [MonoidalPreadditive B] : MonoidalPreadditive (BoxULift.{v} B) where
  whiskerLeft_zero {_ _ _} := MonoidalPreadditive.whiskerLeft_zero (C := B)
  zero_whiskerRight {_ _ _} := MonoidalPreadditive.zero_whiskerRight (C := B)
  whiskerLeft_add {_ _ _} f g := MonoidalPreadditive.whiskerLeft_add (C := B) f g
  add_whiskerRight {_ _ _} f g := MonoidalPreadditive.add_whiskerRight (C := B) f g

private instance instBraidedBoxULift {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] : BraidedCategory (BoxULift.{v} B) where
  braiding X Y := ⟨(β_ X.down Y.down).hom, (β_ X.down Y.down).inv,
    (β_ X.down Y.down).hom_inv_id, (β_ X.down Y.down).inv_hom_id⟩
  braiding_naturality_right X {_ _} f := braiding_naturality_right (C := B) X.down f
  braiding_naturality_left {_ _} f Z := braiding_naturality_left (C := B) f Z.down
  hexagon_forward X Y Z := hexagon_forward (C := B) X.down Y.down Z.down
  hexagon_reverse X Y Z := hexagon_reverse (C := B) X.down Y.down Z.down

private def boxULiftDownFunctor (B : Type u) [Category.{v} B] : BoxULift.{v} B ⥤ B where
  obj X := X.down
  map f := f

private instance instAdditiveBoxULiftDown {B : Type u} [Category.{v} B] [Preadditive B] :
    (boxULiftDownFunctor.{v} B).Additive where

private instance instMonoidalBoxULiftDown {B : Type u} [Category.{v} B] [MonoidalCategory B] :
    (boxULiftDownFunctor.{v} B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ B)
      μIso X Y := Iso.refl (X.down ⊗ Y.down)
      μIso_hom_natural_left f X' := by
        change MonoidalCategory.whiskerRight (C := B) f X'.down ≫ 𝟙 _ =
          𝟙 _ ≫ MonoidalCategory.whiskerRight (C := B) f X'.down; simp
      μIso_hom_natural_right X' f := by
        change MonoidalCategory.whiskerLeft (C := B) X'.down f ≫ 𝟙 _ =
          𝟙 _ ≫ MonoidalCategory.whiskerLeft (C := B) X'.down f; simp
      associativity X Y Z := by
        change 𝟙 (X.down ⊗ Y.down) ▷ Z.down ≫ 𝟙 _ ≫ (α_ X.down Y.down Z.down).hom =
          (α_ X.down Y.down Z.down).hom ≫ X.down ◁ 𝟙 (Y.down ⊗ Z.down) ≫ 𝟙 _; simp
      left_unitality X := by
        change (λ_ X.down).hom = 𝟙 (𝟙_ B) ▷ X.down ≫ 𝟙 _ ≫ (λ_ X.down).hom; simp
      right_unitality X := by
        change (ρ_ X.down).hom = X.down ◁ 𝟙 (𝟙_ B) ≫ 𝟙 _ ≫ (ρ_ X.down).hom; simp }

private instance instBraidedBoxULiftDown {B : Type u} [Category.{v} B] [MonoidalCategory B]
    [BraidedCategory B] : (boxULiftDownFunctor.{v} B).Braided where
  braided X Y := by
    change 𝟙 (X.down ⊗ Y.down) ≫ (β_ X.down Y.down).hom =
      (β_ X.down Y.down).hom ≫ 𝟙 (Y.down ⊗ X.down); simp

private def matBoxULift (B : Type u) [Category.{v} B] [Preadditive B] :
    Mat_ B ⥤ Mat_ (BoxULift.{v} B) where
  obj M := ⟨M.ι, fun i ↦ ⟨M.X i⟩⟩
  map f i j := f i j
  map_id M := by
    classical
    let M' : Mat_ (BoxULift.{v} B) := ⟨M.ι, fun k ↦ ⟨M.X k⟩⟩
    exact funext fun i ↦ funext fun j ↦
      if h : i = j then h ▸ (Mat_.id_apply_self M i).trans (Mat_.id_apply_self M' i).symm
      else (Mat_.id_apply_of_ne M i j h).trans (Mat_.id_apply_of_ne M' i j h).symm
  map_comp _ _ := rfl

private lemma matBoxULift_id_apply {B : Type u} [Category.{v} B] [Preadditive B]
    (K : Mat_ B) (a b : K.ι) :
    (𝟙 K : K ⟶ K) a b = (𝟙 ((matBoxULift.{v} B).obj K) : (matBoxULift.{v} B).obj K ⟶ _) a b :=
  congrFun (congrFun ((matBoxULift.{v} B).map_id K) a) b

private instance instAdditiveMatBoxULift {B : Type u} [Category.{v} B] [Preadditive B] :
    (matBoxULift.{v} B).Additive where

private instance instMonoidalMatBoxULift {B : Type u} [Category.{v} B] [Preadditive B]
    [MonoidalCategory B] [MonoidalPreadditive B] : (matBoxULift.{v} B).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (Mat_ (BoxULift.{v} B)))
      μIso M N := Iso.refl ((matBoxULift.{v} B).obj M ⊗ (matBoxULift.{v} B).obj N)
      μIso_hom_natural_left f N := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm); ext p q
        exact (Mat_.whiskerRight_apply ((matBoxULift.{v} B).map f)
          ((matBoxULift.{v} B).obj N) p q).trans
          ((congrArg (MonoidalCategory.tensorHom (C := B) (f p.1 q.1))
            (matBoxULift_id_apply N p.2 q.2).symm).trans (Mat_.whiskerRight_apply f N p q).symm)
      μIso_hom_natural_right M g := by
        refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm); ext p q
        exact (Mat_.whiskerLeft_apply ((matBoxULift.{v} B).obj M)
          ((matBoxULift.{v} B).map g) p q).trans
          ((congrArg (fun x ↦ MonoidalCategory.tensorHom (C := B) x (g p.2 q.2))
            (matBoxULift_id_apply M p.1 q.1).symm).trans (Mat_.whiskerLeft_apply M g p q).symm)
      associativity M N P := by
        let M' := (matBoxULift.{v} B).obj M; let N' := (matBoxULift.{v} B).obj N
        let P' := (matBoxULift.{v} B).obj P
        have hL : (Iso.refl (M' ⊗ N')).hom ▷ P' ≫ (Iso.refl ((M' ⊗ N') ⊗ P')).hom ≫
            (matBoxULift.{v} B).map (α_ M N P).hom = (matBoxULift.{v} B).map (α_ M N P).hom :=
          (congrArg (· ≫ _) (id_whiskerRight (M' ⊗ N') P')).trans
            ((Category.id_comp _).trans (Category.id_comp _))
        have hR : (α_ M' N' P').hom ≫ M' ◁ (Iso.refl (N' ⊗ P')).hom ≫
            (Iso.refl (M' ⊗ (N' ⊗ P'))).hom = (α_ M' N' P').hom :=
          (congrArg ((α_ M' N' P').hom ≫ ·)
            ((Category.comp_id _).trans (whiskerLeft_id M' (N' ⊗ P')))).trans (Category.comp_id _)
        refine hL.trans (Eq.trans ?_ hR.symm); ext p q
        have h1 := (congrFun (congrFun (Category.comp_id (α_ M N P).hom) p) q).symm.trans
          (Mat_.associator_hom_comp_apply M N P (𝟙 (M ⊗ N ⊗ P)) p q)
        have h2 := (congrFun (congrFun (Category.comp_id (α_ M' N' P').hom) p) q).symm.trans
          (Mat_.associator_hom_comp_apply M' N' P' (𝟙 (M' ⊗ N' ⊗ P')) p q)
        exact h1.trans ((congrArg ((α_ (M.X p.1.1) (N.X p.1.2) (P.X p.2)).hom ≫ ·)
          (matBoxULift_id_apply (M ⊗ N ⊗ P) (p.1.1, p.1.2, p.2) q)).trans h2.symm)
      left_unitality M := by
        let M' := (matBoxULift.{v} B).obj M
        have hR : (Iso.refl (𝟙_ (Mat_ (BoxULift.{v} B)))).hom ▷ M' ≫
            (Iso.refl (𝟙_ _ ⊗ M')).hom ≫ (matBoxULift.{v} B).map (λ_ M).hom =
            (matBoxULift.{v} B).map (λ_ M).hom :=
          (congrArg (· ≫ _) (id_whiskerRight _ M')).trans
            ((Category.id_comp _).trans (Category.id_comp _))
        refine Eq.trans ?_ hR.symm; ext p q
        have h1 := (congrFun (congrFun (Category.comp_id (λ_ M).hom) p) q).symm.trans
          (Mat_.leftUnitor_hom_comp_apply M (𝟙 M) p q)
        have h2 := (congrFun (congrFun (Category.comp_id (λ_ M').hom) p) q).symm.trans
          (Mat_.leftUnitor_hom_comp_apply M' (𝟙 M') p q)
        exact h2.trans ((congrArg ((λ_ (M.X p.2)).hom ≫ ·)
          (matBoxULift_id_apply M p.2 q).symm).trans h1.symm)
      right_unitality M := by
        let M' := (matBoxULift.{v} B).obj M
        have hR : M' ◁ (Iso.refl (𝟙_ (Mat_ (BoxULift.{v} B)))).hom ≫
            (Iso.refl (M' ⊗ 𝟙_ _)).hom ≫ (matBoxULift.{v} B).map (ρ_ M).hom =
            (matBoxULift.{v} B).map (ρ_ M).hom :=
          (congrArg (· ≫ _) (whiskerLeft_id M' _)).trans
            ((Category.id_comp _).trans (Category.id_comp _))
        refine Eq.trans ?_ hR.symm; ext p q
        have h1 := (congrFun (congrFun (Category.comp_id (ρ_ M).hom) p) q).symm.trans
          (Mat_.rightUnitor_hom_comp_apply M (𝟙 M) p q)
        have h2 := (congrFun (congrFun (Category.comp_id (ρ_ M').hom) p) q).symm.trans
          (Mat_.rightUnitor_hom_comp_apply M' (𝟙 M') p q)
        exact h2.trans ((congrArg ((ρ_ (M.X p.1)).hom ≫ ·)
          (matBoxULift_id_apply M p.1 q).symm).trans h1.symm) }

private instance instBraidedMatBoxULift {B : Type u} [Category.{v} B] [Preadditive B]
    [MonoidalCategory B] [MonoidalPreadditive B] [BraidedCategory B] :
    (matBoxULift.{v} B).Braided where
  braided M N := by
    let M' := (matBoxULift.{v} B).obj M; let N' := (matBoxULift.{v} B).obj N
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm); ext p q
    have h1 := (congrFun (congrFun (Category.comp_id (β_ M N).hom) p) q).symm.trans
      (Mat_.braiding_hom_comp_apply M N (𝟙 (N ⊗ M)) p q)
    have h2 := (congrFun (congrFun (Category.comp_id (β_ M' N').hom) p) q).symm.trans
      (Mat_.braiding_hom_comp_apply M' N' (𝟙 (N' ⊗ M')) p q)
    exact h1.trans ((congrArg ((β_ (M.X p.1) (N.X p.2)).hom ≫ ·)
      (matBoxULift_id_apply (N ⊗ M) (p.2, p.1) q)).trans h2.symm)

variable (k : Type w) [CommRing k]
variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [HasFiniteBiproducts C]

private abbrev quantumDoubleBoxLiftFunctor :
    BoxULift.{v} (ExternalTensorBox k C (BraidedRev C)) ⥤ Center C :=
  boxULiftDownFunctor.{v} (ExternalTensorBox k C (BraidedRev C)) ⋙
    externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)

private instance instBraidedQuantumDoubleBoxLift : (quantumDoubleBoxLiftFunctor k C).Braided :=
  let _ := externalBoxTensorFunctorBraided (k := k) (centerEmbedPos C) (centerEmbedRev C)
    centerEmbedPos_braidedCentralizes_centerEmbedRev
  inferInstance

private abbrev quantumDoubleFunctorAux : DeligneProd k C (BraidedRev C) ⥤ Center C :=
  matBoxULift.{v} (ExternalTensorBox k C (BraidedRev C)) ⋙
    Mat_.lift (quantumDoubleBoxLiftFunctor k C)

private instance instMonoidalQuantumDoubleFunctorAux : (quantumDoubleFunctorAux k C).Monoidal :=
  let _ := Mat_.liftMonoidal (quantumDoubleBoxLiftFunctor k C); inferInstance

private instance instBraidedQuantumDoubleFunctorAux : (quantumDoubleFunctorAux k C).Braided :=
  let _ := Mat_.liftMonoidal (quantumDoubleBoxLiftFunctor k C)
  let _ := Mat_.liftBraided (quantumDoubleBoxLiftFunctor k C); inferInstance

/-- The **quantum double functor** `Ψ : DeligneProd k C (BraidedRev C) ⥤ Center C`, lifting the
bilinear external-box pairing `(X, Y) ↦ ι_+(X) ⊗ ι_-(Y)` to the additive matrix envelope. -/
@[expose] def quantumDoubleFunctor : DeligneProd k C (BraidedRev C) ⥤ Center C where
  obj M := ⨁ fun i : M.ι ↦
    (externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)).obj (M.X i)
  map f := biproduct.matrix fun i j ↦
    (externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)).map (f i j)
  map_id M := by exact (quantumDoubleFunctorAux k C).map_id M
  map_comp f g := by exact (quantumDoubleFunctorAux k C).map_comp f g

/-- `quantumDoubleFunctor k C` is additive. -/
instance instAdditiveQuantumDoubleFunctor : (quantumDoubleFunctor k C).Additive where
  map_add := by exact (quantumDoubleFunctorAux k C).map_add

/-- `quantumDoubleFunctor k C` is `k`-linear. -/
instance instLinearQuantumDoubleFunctor : (quantumDoubleFunctor k C).Linear k where
  map_smul f r := by
    let E := externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)
    change (biproduct.matrix fun i j ↦ E.map ((r • f) i j)) =
      r • biproduct.matrix fun i j ↦ E.map (f i j)
    apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
    rw [Linear.comp_smul, Linear.smul_comp, biproduct.ι_matrix, biproduct.lift_π,
      biproduct.ι_matrix, biproduct.lift_π]
    exact E.map_smul r (f i j)

private lemma quantumDoubleAux_ε_eq :
    (Functor.Monoidal.εIso
        (externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)) ≪≫
      (biproductUniqueIso fun _ : PUnit ↦
        (externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)).obj
          (𝟙_ (ExternalTensorBox k C (BraidedRev C)))).symm).hom =
      Functor.LaxMonoidal.ε (quantumDoubleFunctorAux k C) := by
  let E := externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)
  let G := Mat_.lift (quantumDoubleBoxLiftFunctor k C)
  let _ := Mat_.liftMonoidal (quantumDoubleBoxLiftFunctor k C)
  let f0 : PUnit → Center C := fun _ ↦ E.obj (𝟙_ (ExternalTensorBox k C (BraidedRev C)))
  have h1 : Functor.LaxMonoidal.ε (quantumDoubleFunctorAux k C) = Functor.LaxMonoidal.ε G :=
    (congrArg (Functor.LaxMonoidal.ε G ≫ ·) (G.map_id _)).trans (Category.comp_id _)
  have h2 : Functor.LaxMonoidal.ε G = Functor.LaxMonoidal.ε E ≫ (biproductUniqueIso f0).inv :=
    congrArg (fun x : 𝟙_ (Center C) ⟶ E.obj (𝟙_ _) ↦ x ≫ (biproductUniqueIso f0).inv)
      ((congrArg (Functor.LaxMonoidal.ε E ≫ ·) (E.map_id _)).trans (Category.comp_id _))
  exact (h1.trans h2).symm

private lemma quantumDoubleAux_μ_eq (M N : DeligneProd k C (BraidedRev C)) :
    (biproduct.lift fun p : M.ι × N.ι ↦
      (biproduct.π (fun a ↦ (externalBoxTensorFunctor (k := k) (centerEmbedPos C)
          (centerEmbedRev C)).obj (M.X a)) p.1 ⊗ₘ
        biproduct.π (fun b ↦ (externalBoxTensorFunctor (k := k) (centerEmbedPos C)
          (centerEmbedRev C)).obj (N.X b)) p.2) ≫
        Functor.LaxMonoidal.μ (externalBoxTensorFunctor (k := k) (centerEmbedPos C)
          (centerEmbedRev C)) (M.X p.1) (N.X p.2)) =
      Functor.LaxMonoidal.μ (quantumDoubleFunctorAux k C) M N := by
  let E := externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)
  let F := matBoxULift.{v} (ExternalTensorBox k C (BraidedRev C))
  let G := Mat_.lift (quantumDoubleBoxLiftFunctor k C)
  let _ := Mat_.liftMonoidal (quantumDoubleBoxLiftFunctor k C)
  have h1 : Functor.LaxMonoidal.μ (quantumDoubleFunctorAux k C) M N =
      Functor.LaxMonoidal.μ G (F.obj M) (F.obj N) :=
    (congrArg (Functor.LaxMonoidal.μ G (F.obj M) (F.obj N) ≫ ·) (G.map_id _)).trans
      (Category.comp_id _)
  have h2 : Functor.LaxMonoidal.μ G (F.obj M) (F.obj N) = _ :=
    congrArg biproduct.lift (funext fun p ↦ congrArg (_ ≫ ·)
      ((congrArg (Functor.LaxMonoidal.μ E (M.X p.1) (N.X p.2) ≫ ·) (E.map_id _)).trans
        (Category.comp_id _)))
  exact (h1.trans h2).symm

private lemma quantumDoubleAux_δ_eq (M N : DeligneProd k C (BraidedRev C)) :
    (biproduct.desc fun p : M.ι × N.ι ↦
      Functor.OplaxMonoidal.δ (externalBoxTensorFunctor (k := k) (centerEmbedPos C)
          (centerEmbedRev C)) (M.X p.1) (N.X p.2) ≫
        (biproduct.ι (fun a ↦ (externalBoxTensorFunctor (k := k) (centerEmbedPos C)
            (centerEmbedRev C)).obj (M.X a)) p.1 ⊗ₘ
          biproduct.ι (fun b ↦ (externalBoxTensorFunctor (k := k) (centerEmbedPos C)
            (centerEmbedRev C)).obj (N.X b)) p.2)) =
      Functor.OplaxMonoidal.δ (quantumDoubleFunctorAux k C) M N := by
  let E := externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)
  let F := matBoxULift.{v} (ExternalTensorBox k C (BraidedRev C))
  let G := Mat_.lift (quantumDoubleBoxLiftFunctor k C)
  let _ := Mat_.liftMonoidal (quantumDoubleBoxLiftFunctor k C)
  have h1 : Functor.OplaxMonoidal.δ (quantumDoubleFunctorAux k C) M N =
      Functor.OplaxMonoidal.δ G (F.obj M) (F.obj N) :=
    (congrArg (· ≫ Functor.OplaxMonoidal.δ G (F.obj M) (F.obj N)) (G.map_id _)).trans
      (Category.id_comp _)
  have h2 : Functor.OplaxMonoidal.δ G (F.obj M) (F.obj N) = _ :=
    congrArg biproduct.desc (funext fun p ↦ congrArg (· ≫ _)
      ((congrArg (· ≫ Functor.OplaxMonoidal.δ E (M.X p.1) (N.X p.2)) (E.map_id _)).trans
        (Category.id_comp _)))
  exact (h1.trans h2).symm

/-- Strong monoidal structure on `quantumDoubleFunctor k C`. -/
instance instMonoidalQuantumDoubleFunctor : (quantumDoubleFunctor k C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso :=
        let E := externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)
        Functor.Monoidal.εIso E ≪≫ (biproductUniqueIso fun _ : PUnit ↦ E.obj (𝟙_ _)).symm
      μIso M N :=
        let E := externalBoxTensorFunctor (k := k) (centerEmbedPos C) (centerEmbedRev C)
        { hom := biproduct.lift fun p : M.ι × N.ι ↦
            (biproduct.π (fun a ↦ E.obj (M.X a)) p.1 ⊗ₘ
              biproduct.π (fun b ↦ E.obj (N.X b)) p.2) ≫ Functor.LaxMonoidal.μ E (M.X p.1) (N.X p.2)
          inv := biproduct.desc fun p : M.ι × N.ι ↦
            Functor.OplaxMonoidal.δ E (M.X p.1) (N.X p.2) ≫
              (biproduct.ι (fun a ↦ E.obj (M.X a)) p.1 ⊗ₘ biproduct.ι (fun b ↦ E.obj (N.X b)) p.2)
          hom_inv_id := by
            exact (congrArg₂ CategoryStruct.comp
              (quantumDoubleAux_μ_eq k C M N) (quantumDoubleAux_δ_eq k C M N)).trans
              (Functor.Monoidal.μ_δ (quantumDoubleFunctorAux k C) M N)
          inv_hom_id := by
            exact (congrArg₂ CategoryStruct.comp
              (quantumDoubleAux_δ_eq k C M N) (quantumDoubleAux_μ_eq k C M N)).trans
              (Functor.Monoidal.δ_μ (quantumDoubleFunctorAux k C) M N) }
      μIso_hom_natural_left {M₁ M₂} f N := by
        exact (congrArg ((quantumDoubleFunctorAux k C).map f ▷ _ ≫ ·)
          (quantumDoubleAux_μ_eq k C M₂ N)).trans
          ((Functor.LaxMonoidal.μ_natural_left (F := quantumDoubleFunctorAux k C) f N).trans
            (congrArg (· ≫ (quantumDoubleFunctorAux k C).map (f ▷ N))
              (quantumDoubleAux_μ_eq k C M₁ N).symm))
      μIso_hom_natural_right {N₁ N₂} M g := by
        exact (congrArg (_ ◁ (quantumDoubleFunctorAux k C).map g ≫ ·)
          (quantumDoubleAux_μ_eq k C M N₂)).trans
          ((Functor.LaxMonoidal.μ_natural_right (F := quantumDoubleFunctorAux k C) M g).trans
            (congrArg (· ≫ (quantumDoubleFunctorAux k C).map (M ◁ g))
              (quantumDoubleAux_μ_eq k C M N₁).symm))
      associativity M N P := by
        let Ψ := quantumDoubleFunctorAux k C
        refine (congrArg₂ CategoryStruct.comp
          (congrArg (· ▷ Ψ.obj P) (quantumDoubleAux_μ_eq k C M N))
          (congrArg (· ≫ Ψ.map (α_ M N P).hom) (quantumDoubleAux_μ_eq k C (M ⊗ N) P))).trans
          ((Functor.LaxMonoidal.associativity (F := Ψ) M N P).trans ?_)
        exact congrArg ((α_ (Ψ.obj M) (Ψ.obj N) (Ψ.obj P)).hom ≫ ·) (congrArg₂ CategoryStruct.comp
          (congrArg (Ψ.obj M ◁ ·) (quantumDoubleAux_μ_eq k C N P).symm)
          (quantumDoubleAux_μ_eq k C M (N ⊗ P)).symm)
      left_unitality M := by
        let Ψ := quantumDoubleFunctorAux k C
        exact (Functor.LaxMonoidal.left_unitality (F := Ψ) M).trans
          (congrArg₂ CategoryStruct.comp (congrArg (· ▷ Ψ.obj M) (quantumDoubleAux_ε_eq k C).symm)
            (congrArg (· ≫ Ψ.map (λ_ M).hom) (quantumDoubleAux_μ_eq k C _ M).symm))
      right_unitality M := by
        let Ψ := quantumDoubleFunctorAux k C
        exact (Functor.LaxMonoidal.right_unitality (F := Ψ) M).trans
          (congrArg₂ CategoryStruct.comp (congrArg (Ψ.obj M ◁ ·) (quantumDoubleAux_ε_eq k C).symm)
            (congrArg (· ≫ Ψ.map (ρ_ M).hom) (quantumDoubleAux_μ_eq k C M _).symm)) }

/-- Braided strong monoidal structure on `quantumDoubleFunctor k C`. -/
instance instBraidedQuantumDoubleFunctor : (quantumDoubleFunctor k C).Braided where
  braided M N := by
    exact (congrArg (· ≫ (quantumDoubleFunctorAux k C).map (β_ M N).hom)
      (quantumDoubleAux_μ_eq k C M N)).trans
      ((Functor.LaxBraided.braided (F := quantumDoubleFunctorAux k C) M N).trans
        (congrArg (_ ≫ ·) (quantumDoubleAux_μ_eq k C N M).symm))

variable {C} in
/-- Canonical isomorphism `(quantumDoubleFunctor k C).obj (deligneBox k X Y) ≅
(centerEmbedPos C).obj X ⊗ (centerEmbedRev C).obj Y` in `Center C`. -/
def quantumDoubleFunctorObjBoxIso (X : C) (Y : BraidedRev C) :
    (quantumDoubleFunctor k C).obj (deligneBox k X Y) ≅
      (centerEmbedPos C).obj X ⊗ (centerEmbedRev C).obj Y :=
  biproductUniqueIso fun _ : PUnit ↦ (centerEmbedPos C).obj X ⊗ (centerEmbedRev C).obj Y

variable {C} in
/-- Underlying isomorphism in `C` identifying
`((quantumDoubleFunctor k C).obj (deligneBox k X Y)).1` with `X ⊗ Y.unrev`. -/
def quantumDoubleFunctorObjBoxForgetIso (X : C) (Y : BraidedRev C) :
    ((quantumDoubleFunctor k C).obj (deligneBox k X Y)).1 ≅ X ⊗ Y.unrev :=
  (Center.forget C).mapIso (quantumDoubleFunctorObjBoxIso k X Y)

end QuantumDoubleFunctor

/-! ### Transparent Simple Objects and Nonvanishing Global Dimension -/

section TransparentAndGlobalDim

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)] [Fintype (TauCeti.SimpleClasses C)]
  [IsModularCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts

include k in
/-- **Triviality of transparent simple objects in a modular category**: if `K : C` is simple and
satisfies `(β_ K Z).hom ≫ (β_ Z K).hom = 𝟙 (K ⊗ Z)` for every `Z : C`, then `K` is isomorphic to
the tensor unit `𝟙_ C`. -/
theorem nonempty_iso_unit_of_braiding_comp_braiding_eq_id {K : C} [Simple K]
    (hK : ∀ Z : C, (β_ K Z).hom ≫ (β_ Z K).hom = 𝟙 (K ⊗ Z)) :
    Nonempty (K ≅ 𝟙_ C) := by
  classical
  let S_K := TauCeti.SimpleClasses.classOf K
  let S₀ := TauCeti.SimpleClasses.classOf (𝟙_ C)
  let dK : k := TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.quantumDim K))
  have hdK : dK • 𝟙 (𝟙_ C) = TauCeti.quantumDim K :=
    TauCeti.endAlgEquivOfSimple_smul_id (k := k) (End.of (TauCeti.quantumDim K))
  have hrow (T : TauCeti.SimpleClasses C) :
      categoricalSMatrix k C S_K T = dK * categoricalSMatrix k C S₀ T := by
    rw [categoricalSMatrix_apply, categoricalSMatrix_apply,
      hopfLink_eq_of_iso (TauCeti.SimpleClasses.classOfReprIso K) (Iso.refl T.repr),
      hopfLink_eq_of_iso (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)) (Iso.refl T.repr),
      hopfLink_unit_left, hopfLink_def, hK T.repr, TauCeti.trace_id,
      TauCeti.quantumDim_tensor, ← hdK, Linear.smul_comp, Category.id_comp, End.of_smul,
      map_smul, smul_eq_mul]
  suffices hEq : S_K = S₀ from
    (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso K (𝟙_ C)).mp hEq
  by_contra hne
  let v : TauCeti.SimpleClasses C → k :=
    fun S ↦ (if S = S_K then (1 : k) else 0) - (if S = S₀ then dK else 0)
  have hv_ne : v ≠ 0 := fun hv0 ↦ by
    have h1 : v S_K = 0 := congrFun hv0 S_K
    simp only [v, eq_self, hne, ↓reduceIte, sub_zero] at h1
    exact one_ne_zero h1
  have hmul : categoricalSMatrix k C *ᵥ v = 0 := by
    ext T
    rw [Pi.zero_apply, ← Matrix.transpose_transpose (categoricalSMatrix k C),
      categoricalSMatrix_transpose, Matrix.mulVec, dotProduct]
    simp only [Matrix.transpose_apply, v, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [mul_comm (categoricalSMatrix k C S₀ T) dK, hrow T, sub_self]
  exact ((isModularCategory_iff k C).mp inferInstance)
    ((Matrix.exists_mulVec_eq_zero_iff (M := categoricalSMatrix k C)).mp ⟨v, hv_ne, hmul⟩)

include k in
/-- Every transparent simple object in a modular category is isomorphic to `𝟙_ C`. -/
theorem nonempty_iso_unit_of_isTransparent {K : C} [Simple K] [IsTransparent K] :
    Nonempty (K ≅ 𝟙_ C) :=
  nonempty_iso_unit_of_braiding_comp_braiding_eq_id k fun Z ↦
    IsTransparent.braiding_comp_braiding_left K Z

include k in
/-- A simple object in a modular category is transparent iff it is isomorphic to `𝟙_ C`. -/
theorem isTransparent_simple_iff_nonempty_iso_unit (K : C) [Simple K] :
    IsTransparent K ↔ Nonempty (K ≅ 𝟙_ C) :=
  ⟨fun _ ↦ nonempty_iso_unit_of_isTransparent k, fun ⟨e⟩ ↦ IsTransparent.of_iso e.symm⟩

variable [MonoidalPreadditive C]

include k in
private lemma hom_centerEmbedPos_centerEmbedRev_eq_zero_of_simple {K₁ K₂ : C} [Simple K₁]
    [Simple K₂] (h : ¬ (Nonempty (K₁ ≅ 𝟙_ C) ∧ Nonempty (K₂ ≅ 𝟙_ C)))
    (φ : (centerEmbedPos C).obj K₁ ⟶ (centerEmbedRev C).obj (BraidedRev.of K₂)) : φ = 0 := by
  by_contra hφ
  let f0 : K₁ ⟶ K₂ := φ.f
  have _ : IsIso f0 := isIso_of_hom_simple fun hf0 ↦ hφ (Center.ext _ _ hf0)
  let e : K₁ ≅ K₂ := asIso f0
  have htr : ∀ Z : C, (β_ K₁ Z).hom ≫ (β_ Z K₁).hom = 𝟙 (K₁ ⊗ Z) := fun Z ↦ by
    have hc : e.hom ▷ Z ≫ (β_ Z K₂).inv = (β_ K₁ Z).hom ≫ Z ◁ e.hom := φ.comm Z
    have hc' : e.hom ▷ Z ≫ ((β_ Z K₂).inv ≫ Z ◁ e.inv) = (β_ K₁ Z).hom ≫ Z ◁ (e.hom ≫ e.inv) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ Z ◁ e.inv) hc).trans
        ((Category.assoc _ _ _).trans (congrArg _ (whiskerLeft_comp Z e.hom e.inv).symm)))
    rw [← BraidedCategory.braiding_inv_naturality_left e.inv Z, ← comp_whiskerRight_assoc,
      e.hom_inv_id, id_whiskerRight, Category.id_comp, whiskerLeft_id, Category.comp_id] at hc'
    rw [← hc', Iso.inv_hom_id]
  obtain ⟨e₁⟩ := nonempty_iso_unit_of_braiding_comp_braiding_eq_id k htr
  exact h ⟨⟨e₁⟩, ⟨e.symm ≪≫ e₁⟩⟩

variable [MonoidalLinear k C] [TauCeti.IsFiniteSemisimpleCategory C]

private def posRevHomVal {X Y : C}
    (φ : (centerEmbedPos C).obj X ⟶ (centerEmbedRev C).obj (BraidedRev.of Y)) : X ⟶ Y := φ.f

private def posUnitHom (X : C) : X ⟶ Center.inductionObj X :=
  Center.inductionUnitHom ((centerEmbedPos C).obj X)

private def revMaschkeHom (X : C) : Center.inductionObj X ⟶ X :=
  Center.maschkeRetractionAuxHom k ((centerEmbedRev C).obj (BraidedRev.of X))

omit [MonoidalPreadditive C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] in
private lemma posUnitHom_comp_π (X : C) (S : TauCeti.SimpleClasses C) :
    posUnitHom X ≫ biproduct.π (Center.inductionSummand X) S =
      (ρ_ X).inv ≫ X ◁ η_ S.repr S.reprᘁ ≫ (α_ X S.repr S.reprᘁ).inv ≫
        (β_ X S.repr).hom ▷ S.reprᘁ ≫ (α_ S.repr X S.reprᘁ).hom :=
  (Center.inductionUnitHom_comp_π ((centerEmbedPos C).obj X) S).trans
    (Center.inductionUnitComponent_def ((centerEmbedPos C).obj X) S)

omit [MonoidalPreadditive C] [MonoidalLinear k C] [TauCeti.SphericalCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [IsModularCategory k C] in
private lemma ι_comp_revMaschkeHom (X : C) (S : TauCeti.SimpleClasses C) :
    biproduct.ι (Center.inductionSummand X) S ≫ revMaschkeHom k X =
      TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr)) •
        ((α_ S.repr X S.reprᘁ).inv ≫ (β_ S.repr X).hom ▷ S.reprᘁ ≫ (α_ X S.repr S.reprᘁ).hom ≫
          X ◁ @ExactPairing.evaluation C _ _ S.reprᘁ S.repr (TauCeti.pivotalExactPairing S.repr) ≫
          (ρ_ X).hom) :=
  (Center.ι_comp_maschkeRetractionAuxHom k ((centerEmbedRev C).obj (BraidedRev.of X)) S).trans
    (Center.maschkeRetractionComponent_def k ((centerEmbedRev C).obj (BraidedRev.of X)) S)

omit [TauCeti.SphericalCategory C] [IsModularCategory k C] in
private lemma posRevHomVal_unit_comp_maschke (X : C) :
    posRevHomVal (Center.inductionUnitApp k ((centerEmbedPos C).obj X) ≫
      Center.maschkeRetractionAux k ((centerEmbedRev C).obj (BraidedRev.of X))) =
      posUnitHom X ≫ revMaschkeHom k X :=
  (Center.comp_f _ _).trans (congrArg₂ (CategoryStruct.comp (obj := C))
    (Center.inductionUnitApp_f k ((centerEmbedPos C).obj X))
    (Center.maschkeRetractionAux_f k ((centerEmbedRev C).obj (BraidedRev.of X))))

variable (C) in
include k in
/-- **Nonvanishing of the categorical global dimension of a modular category** (over any
algebraically closed field `k`, arbitrary characteristic): if `IsModularCategory k C`, then
`TauCeti.globalDim C ≠ 0`. -/
theorem IsModularCategory.globalDim_ne_zero : TauCeti.globalDim C ≠ 0 := by
  classical
  let S₀ := TauCeti.SimpleClasses.classOf (𝟙_ C)
  let dL (S : TauCeti.SimpleClasses C) : k :=
    TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.leftDim S.repr))
  have hsum_row (T : TauCeti.SimpleClasses C) :
      ∑ S : TauCeti.SimpleClasses C, categoricalSMatrix k C T S * dL S =
        if T = S₀ then Center.globalDimScalar k C else 0 := by
    let φ : (centerEmbedPos C).obj T.repr ⟶ (centerEmbedRev C).obj (BraidedRev.of T.repr) :=
      Center.inductionUnitApp k ((centerEmbedPos C).obj T.repr) ≫
        Center.maschkeRetractionAux k ((centerEmbedRev C).obj (BraidedRev.of T.repr))
    have htr_φ : TauCeti.rightTrace (posRevHomVal φ) =
        ∑ S : TauCeti.SimpleClasses C, dL S • hopfLink T.repr S.repr := by
      rw [posRevHomVal_unit_comp_maschke k T.repr]
      have htot : posUnitHom T.repr ≫ revMaschkeHom k T.repr =
          ∑ S : TauCeti.SimpleClasses C,
            (posUnitHom T.repr ≫ biproduct.π (Center.inductionSummand T.repr) S) ≫
              (biproduct.ι (Center.inductionSummand T.repr) S ≫ revMaschkeHom k T.repr) := by
        calc posUnitHom T.repr ≫ revMaschkeHom k T.repr
            = posUnitHom T.repr ≫ (∑ S, biproduct.π (Center.inductionSummand T.repr) S ≫
                biproduct.ι (Center.inductionSummand T.repr) S) ≫ revMaschkeHom k T.repr := by
              simp only [biproduct.total, Category.id_comp]
          _ = _ := by simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc]
      rw [htot, TauCeti.rightTrace_sum]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [posUnitHom_comp_π, ι_comp_revMaschkeHom, Linear.comp_smul, TauCeti.rightTrace_smul]
      congr 1; simp only [Category.assoc, Iso.hom_inv_id_assoc, ← comp_whiskerRight_assoc]
      rw [← TauCeti.rightTrace_tensorObj, ← TauCeti.trace_eq_rightTrace, hopfLink_def]
    have hscalar_lhs :
        TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightTrace (posRevHomVal φ))) =
          ∑ S : TauCeti.SimpleClasses C, categoricalSMatrix k C T S * dL S := by
      rw [htr_φ]
      have hend : End.of (∑ S : TauCeti.SimpleClasses C, dL S • hopfLink T.repr S.repr) =
          ∑ S : TauCeti.SimpleClasses C, End.of (dL S • hopfLink T.repr S.repr) := by
        induction (Finset.univ : Finset (TauCeti.SimpleClasses C)) using Finset.induction with
        | empty => rfl
        | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl
      rw [hend, map_sum]; refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [End.of_smul, map_smul, smul_eq_mul, mul_comm, categoricalSMatrix_apply]
    split_ifs with hT
    · subst hT
      have hlhs : ∑ S : TauCeti.SimpleClasses C, categoricalSMatrix k C S₀ S * dL S =
          ∑ S : TauCeti.SimpleClasses C,
            dL S * TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr)) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [categoricalSMatrix_apply,
          hopfLink_eq_of_iso (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)) (Iso.refl S.repr),
          hopfLink_unit_left, ← TauCeti.trace_id, TauCeti.trace_eq_rightTrace,
          TauCeti.rightTrace_id, mul_comm]
      rw [hlhs, Center.globalDimScalar_def]
      have hgd : TauCeti.globalDim C = (∑ S : TauCeti.SimpleClasses C,
          dL S * TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr))) •
            𝟙 (𝟙_ C) := by
        rw [TauCeti.globalDim_eq_sum_leftDim_comp_rightDim, Finset.sum_smul]
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        have hL : dL S • 𝟙 (𝟙_ C) = TauCeti.leftDim S.repr :=
          TauCeti.endAlgEquivOfSimple_smul_id (End.of (TauCeti.leftDim S.repr))
        have hR : TauCeti.endAlgEquivOfSimple k (𝟙_ C) (End.of (TauCeti.rightDim S.repr)) •
            𝟙 (𝟙_ C) = TauCeti.rightDim S.repr :=
          TauCeti.endAlgEquivOfSimple_smul_id (End.of (TauCeti.rightDim S.repr))
        calc TauCeti.leftDim S.repr ≫ TauCeti.rightDim S.repr
            = (dL S • 𝟙 (𝟙_ C)) ≫ (TauCeti.endAlgEquivOfSimple k (𝟙_ C)
                (End.of (TauCeti.rightDim S.repr)) • 𝟙 (𝟙_ C)) := by rw [hL, hR]
          _ = _ := by rw [Linear.smul_comp, Linear.comp_smul, Category.id_comp, smul_smul]
      exact ((TauCeti.endAlgEquivOfSimple_apply_eq_iff _ _).2 hgd).symm
    · have hni : ¬ Nonempty (T.repr ≅ 𝟙_ C) := fun ⟨e⟩ ↦ hT (by
        rw [← TauCeti.SimpleClasses.classOf_repr T]
        exact (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).2 ⟨e⟩)
      have hφ0 : φ = 0 := hom_centerEmbedPos_centerEmbedRev_eq_zero_of_simple k
        (fun h : Nonempty (T.repr ≅ 𝟙_ C) ∧ Nonempty (T.repr ≅ 𝟙_ C) ↦ hni h.1) φ
      have hf0 : posRevHomVal φ = 0 := by rw [hφ0]; rfl
      rw [← hscalar_lhs, hf0, TauCeti.rightTrace_zero, End.of_zero, map_zero]
  intro hdim0
  have hsc0 : Center.globalDimScalar k C = 0 := by
    rw [Center.globalDimScalar_def, hdim0, End.of_zero, map_zero]
  have hdL_ne : dL ≠ 0 := fun hd0 ↦ by
    have h0 : dL S₀ = 0 := congrFun hd0 S₀
    have hsmul : dL S₀ • 𝟙 (𝟙_ C) = TauCeti.leftDim S₀.repr :=
      TauCeti.endAlgEquivOfSimple_smul_id (End.of (TauCeti.leftDim S₀.repr))
    rw [h0, zero_smul] at hsmul
    exact TauCeti.leftDim_ne_zero_of_simple k S₀.repr hsmul.symm
  have hmul : categoricalSMatrix k C *ᵥ dL = 0 := by
    ext T; rw [Pi.zero_apply, Matrix.mulVec, dotProduct, hsum_row T]; split_ifs <;> simp [hsc0]
  exact ((isModularCategory_iff k C).mp inferInstance)
    ((Matrix.exists_mulVec_eq_zero_iff (M := categoricalSMatrix k C)).mp ⟨dL, hdL_ne, hmul⟩)

variable (C) in include k in
/-- The Drinfeld center `Center C` of any modular category over `k` is finite semisimple. -/
theorem IsModularCategory.isFiniteSemisimpleCategory_center :
    TauCeti.IsFiniteSemisimpleCategory (Center C) :=
  Center.isFiniteSemisimpleCategory_of_globalDim_ne_zero k (IsModularCategory.globalDim_ne_zero k C)

variable (C) in include k in
/-- The Drinfeld center `Center C` of any modular category over `k` has finitely many simple
isomorphism classes. -/
theorem IsModularCategory.finite_simpleClasses_center :
    Finite (TauCeti.SimpleClasses (Center C)) :=
  Center.finite_simpleClasses_of_globalDim_ne_zero k (IsModularCategory.globalDim_ne_zero k C)

variable (C) in include k in
/-- The Drinfeld center `Center C` of a `w'`-locally small modular category over `k` is
`w'`-essentially small. -/
theorem IsModularCategory.essentiallySmall_center [LocallySmall.{w'} C] :
    EssentiallySmall.{w'} (Center C) :=
  Center.essentiallySmall_center_of_globalDim_ne_zero.{w, w', v, u} k
    (IsModularCategory.globalDim_ne_zero k C)

end TransparentAndGlobalDim

/-! ### Fullness, Faithfulness, Essential Surjectivity, and Braided Equivalence -/

section ModularEquivalence

variable (k : Type w) [Field k] [IsAlgClosed k]
variable {C : Type u} [Category.{v} C] [Abelian C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [BraidedCategory C] [RigidCategory C] [TauCeti.PivotalCategory C] [TauCeti.SphericalCategory C]
  [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
  [Simple (𝟙_ C)] [Fintype (TauCeti.SimpleClasses C)] [IsModularCategory k C]

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma finrank_hom_centerEmbedPos_centerEmbedRev_simple (X Y : C) [Simple X] [Simple Y] :
    Module.finrank k ((centerEmbedPos C).obj X ⟶ (centerEmbedRev C).obj (BraidedRev.of Y)) =
      Module.finrank k (X ⟶ 𝟙_ C) * Module.finrank k (𝟙_ C ⟶ Y) := by
  classical
  by_cases h : Nonempty (X ≅ 𝟙_ C) ∧ Nonempty (Y ≅ 𝟙_ C)
  · rcases h with ⟨⟨eX⟩, ⟨eY⟩⟩
    let eP : (centerEmbedPos C).obj X ≅ 𝟙_ (Center C) :=
      (centerEmbedPos C).mapIso eX ≪≫ (Functor.Monoidal.εIso (centerEmbedPos C)).symm
    let eR : (centerEmbedRev C).obj (BraidedRev.of Y) ≅ 𝟙_ (Center C) :=
      (centerEmbedRev C).mapIso ((BraidedRev.ofFunctor C).mapIso eY) ≪≫
        (Functor.Monoidal.εIso (centerEmbedRev C)).symm
    have hneX : Nonempty (X ≅ 𝟙_ C) := ⟨eX⟩
    have hneY : Nonempty (𝟙_ C ≅ Y) := ⟨eY.symm⟩
    rw [(Linear.homCongr k eP eR).finrank_eq, finrank_hom_simple_simple,
      finrank_hom_simple_simple, finrank_hom_simple_simple]; simp [hneX, hneY]
  · have _ : Subsingleton
        ((centerEmbedPos C).obj X ⟶ (centerEmbedRev C).obj (BraidedRev.of Y)) :=
      ⟨fun f g ↦ (hom_centerEmbedPos_centerEmbedRev_eq_zero_of_simple k h f).trans
        (hom_centerEmbedPos_centerEmbedRev_eq_zero_of_simple k h g).symm⟩
    rw [Module.finrank_zero_of_subsingleton]; symm
    by_cases hX : Nonempty (X ≅ 𝟙_ C)
    · have hY : ¬ Nonempty (𝟙_ C ≅ Y) := fun ⟨e⟩ ↦ h ⟨hX, ⟨e.symm⟩⟩
      rw [finrank_hom_simple_simple (𝕜 := k) (𝟙_ C) Y]; simp [hY]
    · rw [finrank_hom_simple_simple (𝕜 := k) X (𝟙_ C)]; simp [hX]

/-- Dimension of the `Center C` morphism space from `(centerEmbedPos C).obj A` to
`(centerEmbedRev C).obj B`: every central morphism factors through the `𝟙_ C`-isotypic
component. -/
theorem finrank_hom_centerEmbedPos_centerEmbedRev (A : C) (B : BraidedRev C) :
    Module.finrank k ((centerEmbedPos C).obj A ⟶ (centerEmbedRev C).obj B) =
      Module.finrank k (A ⟶ 𝟙_ C) * Module.finrank k (𝟙_ C ⟶ B.unrev) := by
  classical
  obtain ⟨ι, hι, fA, hfA, _, ⟨eA⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples A
  obtain ⟨κ, hκ, fB, hfB, _, ⟨eB⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples B.unrev
  let _ := hι; let _ := hκ; let _ := hfA; let _ := hfB
  let fB' : κ → BraidedRev C := fun j ↦ BraidedRev.of (fB j)
  let eB' : B ≅ ⨁ fB' := eqToIso (BraidedRev.of_unrev B).symm ≪≫
    (BraidedRev.ofFunctor C).mapIso eB ≪≫ (BraidedRev.ofFunctor C).mapBiproduct fB
  let ePA := (centerEmbedPos C).mapIso eA ≪≫ (centerEmbedPos C).mapBiproduct fA
  let eRB := (centerEmbedRev C).mapIso eB' ≪≫ (centerEmbedRev C).mapBiproduct fB'
  rw [(Linear.homCongr k ePA eRB).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr k eA (Iso.refl (𝟙_ C))).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr k (Iso.refl (𝟙_ C)) eB).finrank_eq, TauCeti.finrank_homTo_biproduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.finrank_homTo_biproduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ finrank_hom_centerEmbedPos_centerEmbedRev_simple k _ _

/-- Orthogonality and simplicity of images of simple-box objects under `quantumDoubleFunctor k C`:
`finrank k (Ψ(S₁ ⊠ T₁) ⟶ Ψ(S₂ ⊠ T₂))` equals `1` if `(S₁, T₁) = (S₂, T₂)` and `0` otherwise. -/
theorem finrank_hom_quantumDoubleFunctor_simpleBox [DecidableEq (TauCeti.SimpleClasses C)]
    [DecidableEq (TauCeti.SimpleClasses (BraidedRev C))]
    (S₁ S₂ : TauCeti.SimpleClasses C) (T₁ T₂ : TauCeti.SimpleClasses (BraidedRev C)) :
    Module.finrank k ((quantumDoubleFunctor k C).obj (deligneBox k S₁.repr T₁.repr) ⟶
        (quantumDoubleFunctor k C).obj (deligneBox k S₂.repr T₂.repr)) =
      if S₁ = S₂ ∧ T₁ = T₂ then 1 else 0 := by
  let P₁ := (centerEmbedPos C).obj S₁.repr; let Q₁ := (centerEmbedRev C).obj T₁.repr
  let P₂ := (centerEmbedPos C).obj S₂.repr; let Q₂ := (centerEmbedRev C).obj T₂.repr
  let _ : ExactPairing (P₂ᘁ) P₂ := TauCeti.pivotalExactPairing P₂
  let _ : ExactPairing (S₂.reprᘁ) S₂.repr := TauCeti.pivotalExactPairing S₂.repr
  let eAdj₁ := TauCeti.tensorRightHomLinearEquiv k P₁ Q₁ (Q₁ᘁ) (P₂ ⊗ Q₂)
  let eAdj₂ := TauCeti.tensorLeftHomLinearEquiv k P₁ P₂ (P₂ᘁ) (Q₂ ⊗ Q₁ᘁ)
  let eDom : P₂ᘁ ⊗ P₁ ≅ (centerEmbedPos C).obj (S₂.reprᘁ ⊗ S₁.repr) :=
    whiskerRightIso ((centerEmbedPos C).mapRightDualIso S₂.repr).symm P₁ ≪≫
      Functor.Monoidal.μIso (centerEmbedPos C) (S₂.reprᘁ) S₁.repr
  let eCod : Q₂ ⊗ Q₁ᘁ ≅ (centerEmbedRev C).obj (T₂.repr ⊗ T₁.reprᘁ) :=
    whiskerLeftIso Q₂ ((centerEmbedRev C).mapRightDualIso T₁.repr).symm ≪≫
      Functor.Monoidal.μIso (centerEmbedRev C) T₂.repr (T₁.reprᘁ)
  let hEquiv := (Linear.homCongr k (quantumDoubleFunctorObjBoxIso k S₁.repr T₁.repr)
      (quantumDoubleFunctorObjBoxIso k S₂.repr T₂.repr)).trans
    ((eAdj₁.trans (Linear.homCongr k (Iso.refl P₁) (α_ P₂ Q₂ (Q₁ᘁ)))).trans
      (eAdj₂.symm.trans (Linear.homCongr k eDom eCod)))
  rw [hEquiv.finrank_eq, finrank_hom_centerEmbedPos_centerEmbedRev]
  let eL := (TauCeti.tensorLeftHomLinearEquiv k S₁.repr S₂.repr (S₂.reprᘁ) (𝟙_ C)).trans
    (Linear.homCongr k (Iso.refl S₁.repr) (ρ_ S₂.repr))
  let R₁ : C := T₁.repr.unrev; let R₂ : C := T₂.repr.unrev
  have _ : Simple R₁ := CategoryTheory.simple_obj (BraidedRev.equiv C).functor T₁.repr
  have _ : Simple R₂ := CategoryTheory.simple_obj (BraidedRev.equiv C).functor T₂.repr
  let eR := TauCeti.tensorRightHomLinearEquiv k (𝟙_ C) R₁ (R₁ᘁ) R₂
  have hR_eq : Module.finrank k (𝟙_ C ⟶ (T₂.repr ⊗ T₁.reprᘁ).unrev) =
      Module.finrank k (R₁ ⟶ R₂) :=
    (eR.symm.trans (Linear.homCongr k (λ_ R₁) (Iso.refl R₂))).finrank_eq
  rw [eL.finrank_eq, hR_eq, finrank_hom_simple_simple, finrank_hom_simple_simple]
  have hS : Nonempty (S₁.repr ≅ S₂.repr) ↔ S₁ = S₂ :=
    (TauCeti.SimpleClasses.eq_iff_nonempty_iso S₁ S₂).symm
  have hT : Nonempty (R₁ ≅ R₂) ↔ T₁ = T₂ := by
    rw [TauCeti.SimpleClasses.eq_iff_nonempty_iso T₁ T₂]
    exact ⟨fun ⟨e⟩ ↦ ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩,
           fun ⟨e⟩ ↦ ⟨⟨e.hom, e.inv, e.hom_inv_id, e.inv_hom_id⟩⟩⟩
  simp only [hS, hT]; split_ifs with h1 h2 h3 <;> simp_all

private lemma quantumDoubleFunctor_map_injective_simpleBox
    (S₁ S₂ : TauCeti.SimpleClasses C) (T₁ T₂ : TauCeti.SimpleClasses (BraidedRev C)) :
    Function.Injective ((quantumDoubleFunctor k C).map
      (X := deligneBox k S₁.repr T₁.repr) (Y := deligneBox k S₂.repr T₂.repr)) := by
  classical
  let U₁ := deligneBox k S₁.repr T₁.repr; let U₂ := deligneBox k S₂.repr T₂.repr
  let L := (quantumDoubleFunctor k C).mapLinearMap k (X := U₁) (Y := U₂)
  change Function.Injective L
  by_cases h : S₁ = S₂ ∧ T₁ = T₂
  · rcases h with ⟨rfl, rfl⟩
    have hdom : Module.finrank k (U₁ ⟶ U₁) = 1 := by rw [finrank_hom_simpleBox]; simp
    have hcod : Module.finrank k
        ((quantumDoubleFunctor k C).obj U₁ ⟶ (quantumDoubleFunctor k C).obj U₁) = 1 := by
      rw [finrank_hom_quantumDoubleFunctor_simpleBox]; simp
    rw [← LinearMap.ker_eq_bot]; by_contra hbot
    have htop : LinearMap.ker L = ⊤ :=
      Submodule.eq_top_of_finrank_eq <| le_antisymm (Submodule.finrank_le _) <| by
        rw [hdom]; exact Nat.pos_of_ne_zero fun h0 ↦ hbot (Submodule.finrank_eq_zero.mp h0)
    have hid0 : (quantumDoubleFunctor k C).map (𝟙 U₁) = 0 :=
      LinearMap.mem_ker.mp (by rw [htop]; trivial)
    rw [Functor.map_id] at hid0
    have _ : Subsingleton
        ((quantumDoubleFunctor k C).obj U₁ ⟶ (quantumDoubleFunctor k C).obj U₁) :=
      ⟨fun f g ↦ by rw [← Category.id_comp f, ← Category.id_comp g, hid0, zero_comp, zero_comp]⟩
    have h0 : Module.finrank k
        ((quantumDoubleFunctor k C).obj U₁ ⟶ (quantumDoubleFunctor k C).obj U₁) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  · have hdom : Module.finrank k (U₁ ⟶ U₂) = 0 := by
      rw [finrank_hom_simpleBox]; split_ifs with h12
      · exact False.elim (h h12)
      · rfl
    have _ : Subsingleton (U₁ ⟶ U₂) := (Module.finrank_zero_iff (R := k)).mp hdom
    exact fun _ _ _ ↦ Subsingleton.elim _ _

private lemma finrank_hom_quantumDoubleFunctor_eq (M N : DeligneProd k C (BraidedRev C)) :
    Module.finrank k ((quantumDoubleFunctor k C).obj M ⟶ (quantumDoubleFunctor k C).obj N) =
      Module.finrank k (M ⟶ N) := by
  classical
  obtain ⟨ι, hι, p, ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox k M
  obtain ⟨κ, hκ, q, ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox k N
  let _ := hι; let _ := hκ; let Ψ := quantumDoubleFunctor k C
  let fM : ι → DeligneProd k C (BraidedRev C) := fun a ↦ deligneBox k (p a).1.repr (p a).2.repr
  let fN : κ → DeligneProd k C (BraidedRev C) := fun b ↦ deligneBox k (q b).1.repr (q b).2.repr
  let eΨM : Ψ.obj M ≅ ⨁ Ψ.obj ∘ fM := Ψ.mapIso eM ≪≫ Ψ.mapBiproduct fM
  let eΨN : Ψ.obj N ≅ ⨁ Ψ.obj ∘ fN := Ψ.mapIso eN ≪≫ Ψ.mapBiproduct fN
  rw [(Linear.homCongr k eΨM eΨN).finrank_eq, TauCeti.finrank_hom_biproduct,
    (Linear.homCongr k eM eN).finrank_eq, TauCeti.finrank_hom_biproduct]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [TauCeti.finrank_homTo_biproduct, TauCeti.finrank_homTo_biproduct]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  change Module.finrank k (Ψ.obj (fM a) ⟶ Ψ.obj (fN b)) = Module.finrank k (fM a ⟶ fN b)
  rw [finrank_hom_quantumDoubleFunctor_simpleBox, finrank_hom_simpleBox]

/-- `quantumDoubleFunctor k C` is faithful when `C` is a modular category. -/
instance instFaithfulQuantumDoubleFunctor : (quantumDoubleFunctor k C).Faithful where
  map_injective {M N} g₁ g₂ hg := by
    obtain ⟨ι, hι, p, ⟨eM⟩⟩ := exists_iso_biproduct_simpleBox k M
    obtain ⟨κ, hκ, q, ⟨eN⟩⟩ := exists_iso_biproduct_simpleBox k N
    let _ := hι; let _ := hκ
    rw [← cancel_epi eM.inv, ← cancel_mono eN.hom]
    apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext; intro b
    apply quantumDoubleFunctor_map_injective_simpleBox k (p a).1 (q b).1 (p a).2 (q b).2
    simp only [Functor.map_comp, hg]

/-- `quantumDoubleFunctor k C` is full when `C` is a modular category. -/
instance instFullQuantumDoubleFunctor : (quantumDoubleFunctor k C).Full where
  map_surjective {M N} :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (quantumDoubleFunctor k C).mapLinearMap k (X := M) (Y := N))
      (finrank_hom_quantumDoubleFunctor_eq k M N).symm).mp (quantumDoubleFunctor k C).map_injective

/-- In `Center C`, the image under `quantumDoubleFunctor k C` of every simple-box object
`deligneBox k S T` is simple. -/
instance instSimpleQuantumDoubleFunctorSimpleBox (S : C) (T : BraidedRev C)
    [Simple S] [Simple T] : Simple ((quantumDoubleFunctor k C).obj (deligneBox k S T)) := by
  classical
  have _ : TauCeti.IsFiniteSemisimpleCategory (Center C) :=
    IsModularCategory.isFiniteSemisimpleCategory_center k C
  let U := (quantumDoubleFunctor k C).obj (deligneBox k S T)
  have h1 : Module.finrank k (U ⟶ U) = 1 := by
    let eBox := (quantumDoubleFunctor k C).mapIso (deligneBoxIso k
      (TauCeti.SimpleClasses.classOfReprIso S).symm (TauCeti.SimpleClasses.classOfReprIso T).symm)
    rw [(Linear.homCongr k eBox eBox).finrank_eq, finrank_hom_quantumDoubleFunctor_simpleBox]; simp
  obtain ⟨ι, hι, f, hf, _, ⟨e⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples U
  let _ := hι; let _ := hf
  have hcard : Fintype.card ι = 1 := by
    have hsum : ∑ i : ι, ∑ j : ι, Module.finrank k (f i ⟶ f j) = 1 := by
      rw [← h1, (Linear.homCongr k e e).finrank_eq, TauCeti.finrank_hom_biproduct]
      refine Finset.sum_congr rfl fun i _ ↦ (TauCeti.finrank_homTo_biproduct k f (f i)).symm
    have hge : Fintype.card ι ≤ ∑ i : ι, ∑ j : ι, Module.finrank k (f i ⟶ f j) := by
      rw [show Fintype.card ι = ∑ _ : ι, 1 by simp]; refine Finset.sum_le_sum fun i _ ↦ ?_
      have hself : Module.finrank k (f i ⟶ f i) = 1 := by rw [finrank_hom_simple_simple]; simp
      rw [← hself]
      exact Finset.single_le_sum (f := fun j ↦ Module.finrank k (f i ⟶ f j))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    have hpos : 0 < Fintype.card ι := by
      by_contra h0; rw [Nat.not_lt, Nat.le_zero, Fintype.card_eq_zero_iff] at h0
      rw [Finset.univ_eq_empty, Finset.sum_empty] at hsum; omega
    omega
  let _ : Unique ι := Fintype.card_eq_one_iff_nonempty_unique.mp hcard |>.some
  exact Simple.of_iso (e ≪≫ biproductUniqueIso f)

private lemma quantumDoubleSimpleClasses_bijective :
    Function.Bijective (fun p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses C ↦
      TauCeti.SimpleClasses.classOf
        ((quantumDoubleFunctor k C).obj (deligneBox k p.1.repr (BraidedRev.of p.2.repr)))) := by
  classical
  let _ := IsModularCategory.isFiniteSemisimpleCategory_center k C
  have _ := IsModularCategory.finite_simpleClasses_center k C
  let _ : Fintype (TauCeti.SimpleClasses (Center C)) := Fintype.ofFinite _
  have _ : EssentiallySmall.{max u v} C := essentiallySmall_of_small_of_locallySmall C
  have _ : EssentiallySmall.{max u v} (Center C) :=
    essentiallySmall_of_small_of_locallySmall (Center C)
  let Ψ := quantumDoubleFunctor k C
  let emb : TauCeti.SimpleClasses C × TauCeti.SimpleClasses C →
      TauCeti.SimpleClasses (Center C) := fun p ↦
    TauCeti.SimpleClasses.classOf (Ψ.obj (deligneBox k p.1.repr (BraidedRev.of p.2.repr)))
  have hinj : Function.Injective emb := by
    rintro ⟨S₁, T₁⟩ ⟨S₂, T₂⟩ hEq
    obtain ⟨e⟩ := (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hEq
    let T₁' := (BraidedRev.simpleClassesEquiv C).symm T₁
    let T₂' := (BraidedRev.simpleClassesEquiv C).symm T₂
    let eTot : Ψ.obj (deligneBox k S₁.repr T₁'.repr) ≅ Ψ.obj (deligneBox k S₂.repr T₂'.repr) :=
      Ψ.mapIso (deligneBoxIso k (Iso.refl _) (BraidedRev.simpleClassesEquivSymmReprIso T₁)) ≪≫
        e ≪≫ Ψ.mapIso (deligneBoxIso k (Iso.refl _)
          (BraidedRev.simpleClassesEquivSymmReprIso T₂).symm)
    have h1 : Module.finrank k
        (Ψ.obj (deligneBox k S₁.repr T₁'.repr) ⟶ Ψ.obj (deligneBox k S₂.repr T₂'.repr)) = 1 := by
      rw [(Linear.homCongr k (Iso.refl _) eTot.symm).finrank_eq, finrank_hom_simple_simple]; simp
    rw [finrank_hom_quantumDoubleFunctor_simpleBox] at h1; split_ifs at h1 with h12
    exact Prod.ext h12.1 ((BraidedRev.simpleClassesEquiv C).symm.injective h12.2)
  refine ⟨hinj, fun Z ↦ ?_⟩
  by_contra hZ_not
  have hZ_mem : Z ∉ Finset.univ.image emb := by simpa [Finset.mem_image] using hZ_not
  have hZ_mult_zero (U : TauCeti.SimpleClasses C) :
      TauCeti.simpleMultiplicities ((Center.induction k C).obj U.repr) Z = 0 := by
    let RU := (Center.induction k C).obj U.repr
    have hFP_RU : TauCeti.frobeniusPerronDim.{max u v} k RU =
        TauCeti.frobeniusPerronGlobalDim.{max u v} k C *
          TauCeti.frobeniusPerronDim.{max u v} k U.repr := by
      rw [Center.frobeniusPerronDim_center_eq_forget]
      exact Center.frobeniusPerronDim_forget_induction k U.repr
    have hFP_emb (p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) :
        TauCeti.frobeniusPerronDim.{max u v} k (emb p).repr =
          TauCeti.frobeniusPerronDim.{max u v} k p.1.repr *
            TauCeti.frobeniusPerronDim.{max u v} k p.2.repr := by
      rw [TauCeti.frobeniusPerronDim_eq_of_iso k (TauCeti.SimpleClasses.classOfReprIso _),
        Center.frobeniusPerronDim_center_eq_forget,
        TauCeti.frobeniusPerronDim_eq_of_iso k
          (quantumDoubleFunctorObjBoxForgetIso k p.1.repr (BraidedRev.of p.2.repr)),
        BraidedRev.unrev_of, TauCeti.frobeniusPerronDim_tensorObj]
    have hmult_emb (p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) :
        TauCeti.simpleMultiplicities RU (emb p) = TauCeti.fusionCoeff k p.1 p.2 U := by
      let W := Ψ.obj (deligneBox k p.1.repr (BraidedRev.of p.2.repr))
      rw [← TauCeti.finrank_hom_simple_eq_simpleMultiplicities (k := k) W RU,
        (Center.forgetInductionHomLinearEquiv k W U.repr).finrank_eq,
        (Linear.homCongr k (quantumDoubleFunctorObjBoxForgetIso k p.1.repr
          (BraidedRev.of p.2.repr)) (Iso.refl U.repr)).finrank_eq,
        BraidedRev.unrev_of, ← TauCeti.fusionCoeff_def]
    have hsum_img : ∑ X ∈ Finset.univ.image emb, (TauCeti.simpleMultiplicities RU X : ℝ) *
          TauCeti.frobeniusPerronDim.{max u v} k X.repr =
        TauCeti.frobeniusPerronGlobalDim.{max u v} k C *
          TauCeti.frobeniusPerronDim.{max u v} k U.repr := by
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hinj h), Fintype.sum_prod_type]
      simp_rw [hmult_emb, hFP_emb]
      trans ∑ T : TauCeti.SimpleClasses C,
          (∑ S : TauCeti.SimpleClasses C, (TauCeti.fusionCoeff k U T.dual S : ℝ) *
            TauCeti.frobeniusPerronDim.{max u v} k S.repr) *
            TauCeti.frobeniusPerronDim.{max u v} k T.repr
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun T _ ↦ ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [TauCeti.fusionCoeff_dual_right k U T S]; ring
      · have hchar (T : TauCeti.SimpleClasses C) :
            ∑ S : TauCeti.SimpleClasses C, (TauCeti.fusionCoeff k U T.dual S : ℝ) *
                TauCeti.frobeniusPerronDim.{max u v} k S.repr =
              TauCeti.frobeniusPerronDim.{max u v} k U.repr *
                TauCeti.frobeniusPerronDim.{max u v} k T.repr := by
          have hC := congrArg (TauCeti.SplitK0.frobeniusPerronChar.{max u v} k C)
            (TauCeti.SplitK0.simpleBasis_mul_simpleBasis_eq_sum_fusionCoeff k U T.dual)
          simp only [map_mul, map_sum, zsmul_eq_mul, Int.cast_natCast, map_natCast,
            TauCeti.SplitK0.simpleBasis_apply, TauCeti.SplitK0.frobeniusPerronChar_of,
            TauCeti.SplitK0.of_dual_repr, TauCeti.frobeniusPerronDim_rightDual] at hC
          exact hC.symm
        simp_rw [hchar]
        have hpull : ∑ T : TauCeti.SimpleClasses C, TauCeti.frobeniusPerronDim.{max u v} k U.repr *
              TauCeti.frobeniusPerronDim.{max u v} k T.repr *
              TauCeti.frobeniusPerronDim.{max u v} k T.repr =
            (∑ T : TauCeti.SimpleClasses C, TauCeti.frobeniusPerronDim.{max u v} k T.repr ^ 2) *
              TauCeti.frobeniusPerronDim.{max u v} k U.repr := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun T _ ↦ by ring
        rw [hpull, ← TauCeti.frobeniusPerronGlobalDim_def]
    have htot := TauCeti.frobeniusPerronDim_eq_sum.{max u v} k RU
    rw [hFP_RU, ← hsum_img] at htot
    have hrest : ∑ X ∈ Finset.univ \ Finset.univ.image emb,
        (TauCeti.simpleMultiplicities RU X : ℝ) *
          TauCeti.frobeniusPerronDim.{max u v} k X.repr = 0 := by
      have hsplit := (Finset.sum_sdiff (Finset.subset_univ (Finset.univ.image emb))
        (f := fun X : TauCeti.SimpleClasses (Center C) ↦ (TauCeti.simpleMultiplicities RU X : ℝ) *
          TauCeti.frobeniusPerronDim.{max u v} k X.repr)).symm
      linarith
    have hZ_term := (Finset.sum_eq_zero_iff_of_nonneg fun X _ ↦
      mul_nonneg (Nat.cast_nonneg _) (TauCeti.frobeniusPerronDim_nonneg.{max u v} k X.repr)).1
      hrest Z (Finset.mem_sdiff.2 ⟨Finset.mem_univ Z, hZ_mem⟩)
    rcases mul_eq_zero.mp hZ_term with hm0 | hfp0
    · exact Nat.cast_eq_zero.mp hm0
    · exact False.elim ((TauCeti.frobeniusPerronDim_pos_of_simple.{max u v} k Z.repr).ne' hfp0)
  have hhom_zero (U : TauCeti.SimpleClasses C) : Module.finrank k (Z.repr.1 ⟶ U.repr) = 0 := by
    rw [← (Center.forgetInductionHomLinearEquiv k Z.repr U.repr).finrank_eq,
      TauCeti.finrank_hom_simple_eq_simpleMultiplicities]
    simpa [TauCeti.SimpleClasses.classOf_repr] using hZ_mult_zero U
  obtain ⟨ι, hι, g, hg, _, ⟨eZ⟩⟩ :=
    TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples Z.repr.1
  let _ := hι; let _ := hg
  have hZ1_zero : IsZero Z.repr.1 := by
    have _ : IsEmpty ι := ⟨fun i ↦ by
      have h0 := hhom_zero (TauCeti.SimpleClasses.classOf (g i))
      rw [(Linear.homCongr k eZ (TauCeti.SimpleClasses.classOfReprIso (g i))).finrank_eq,
        TauCeti.finrank_hom_biproduct] at h0
      have hi0 : Module.finrank k (g i ⟶ g i) = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun j ↦ Module.finrank k (g j ⟶ g i))
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans h0.le)
      rw [finrank_hom_simple_simple] at hi0; simp at hi0⟩
    exact IsZero.of_iso ((Limits.IsZero.iff_id_eq_zero (⨁ g)).mpr
      (by rw [← biproduct.total, Finset.univ_eq_empty, Finset.sum_empty])) eZ
  exact Simple.not_isZero Z.repr ((Limits.IsZero.iff_id_eq_zero Z.repr).mpr
    (Center.ext _ _ (hZ1_zero.eq_of_src _ _)))

/-- `quantumDoubleFunctor k C` is essentially surjective when `C` is a modular category. -/
instance instEssSurjQuantumDoubleFunctor : (quantumDoubleFunctor k C).EssSurj where
  mem_essImage X := by
    let _ := IsModularCategory.isFiniteSemisimpleCategory_center k C
    obtain ⟨ι, hι, g, hg, _, ⟨eX⟩⟩ := TauCeti.IsFiniteSemisimpleCategory.exists_biproduct_simples X
    let _ := hι; let _ := hg
    have hex (i : ι) : ∃ p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses C,
        Nonempty (((quantumDoubleFunctor k C).obj
          (deligneBox k p.1.repr (BraidedRev.of p.2.repr))) ≅ g i) := by
      obtain ⟨p, hp⟩ := (quantumDoubleSimpleClasses_bijective k (C := C)).2
        (TauCeti.SimpleClasses.classOf (g i))
      exact ⟨p, (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mp hp⟩
    choose p hp using hex
    let fM : ι → DeligneProd k C (BraidedRev C) :=
      fun i ↦ deligneBox k (p i).1.repr (BraidedRev.of (p i).2.repr)
    exact ⟨⨁ fM, ⟨(quantumDoubleFunctor k C).mapBiproduct fM ≪≫
      biproduct.mapIso (fun i ↦ (hp i).some) ≪≫ eX.symm⟩⟩

/-- `quantumDoubleFunctor k C` is an equivalence of categories when `C` is a modular category. -/
instance instIsEquivalenceQuantumDoubleFunctor : (quantumDoubleFunctor k C).IsEquivalence := { }

variable (C) in
/-- **Modular quantum double equivalence** (Müger; Drinfeld–Gelaki–Nikshych–Ostrik): for any
modular category `C` over an algebraically closed field `k`, `quantumDoubleFunctor k C` induces
a braided `k`-linear monoidal equivalence `DeligneProd k C (BraidedRev C) ≌ Center C`. -/
def quantumDoubleEquiv : DeligneProd k C (BraidedRev C) ≌ Center C :=
  (quantumDoubleFunctor k C).asEquivalence

@[simp] theorem quantumDoubleEquiv_functor :
    (quantumDoubleEquiv k C).functor = quantumDoubleFunctor k C := by rfl

variable (C) in
/-- Canonical parameterization of the simple isomorphism classes of `Center C` by pairs of simple
isomorphism classes of `C`, sending `(S, T)` to `[Ψ(S ⊠ T)]`. -/
def quantumDoubleSimpleClassesEquiv :
    TauCeti.SimpleClasses C × TauCeti.SimpleClasses C ≃ TauCeti.SimpleClasses (Center C) :=
  Equiv.ofBijective
    (fun p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses C ↦
      TauCeti.SimpleClasses.classOf
        ((quantumDoubleFunctor k C).obj (deligneBox k p.1.repr (BraidedRev.of p.2.repr))))
    (quantumDoubleSimpleClasses_bijective k (C := C))

@[simp] theorem quantumDoubleSimpleClassesEquiv_apply
    (p : TauCeti.SimpleClasses C × TauCeti.SimpleClasses C) :
    quantumDoubleSimpleClassesEquiv k C p =
      TauCeti.SimpleClasses.classOf
        ((quantumDoubleFunctor k C).obj (deligneBox k p.1.repr (BraidedRev.of p.2.repr))) := by rfl

/-! ### Central Induction of the Tensor Unit and Conjugacy-Class Dimensions -/

private lemma classOf_quantumDouble_rightDual_eq (S : TauCeti.SimpleClasses C) :
    TauCeti.SimpleClasses.classOf
        ((quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of S.reprᘁ))) =
      quantumDoubleSimpleClassesEquiv k C (S, S.dual) := by
  rw [quantumDoubleSimpleClassesEquiv_apply]
  refine (TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso _ _).mpr ⟨?_⟩
  exact (quantumDoubleFunctor k C).mapIso (deligneBoxIso k (Iso.refl S.repr)
    ((BraidedRev.ofFunctor C).mapIso (TauCeti.SimpleClasses.dualReprIso S).symm))

private lemma finrank_hom_quantumDoubleSimple_induction_unit [DecidableEq (TauCeti.SimpleClasses C)]
    (S T : TauCeti.SimpleClasses C) :
    Module.finrank k ((quantumDoubleSimpleClassesEquiv k C (S, T)).repr ⟶
        (Center.induction k C).obj (𝟙_ C)) = if T = S.dual then 1 else 0 := by
  let eZ : (quantumDoubleSimpleClassesEquiv k C (S, T)).repr ≅
      (quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of T.repr)) :=
    eqToIso (congrArg TauCeti.SimpleClasses.repr (quantumDoubleSimpleClassesEquiv_apply k (S, T)))
      ≪≫ TauCeti.SimpleClasses.classOfReprIso _
  rw [(Linear.homCongr k eZ (Iso.refl _)).finrank_eq,
    (Center.forgetInductionHomLinearEquiv k _ (𝟙_ C)).finrank_eq,
    (Linear.homCongr k (quantumDoubleFunctorObjBoxForgetIso k S.repr (BraidedRev.of T.repr))
      (TauCeti.SimpleClasses.classOfReprIso (𝟙_ C)).symm).finrank_eq,
    BraidedRev.unrev_of, ← TauCeti.fusionCoeff_def, TauCeti.fusionCoeff_classOf_unit]
  have hiff : S = T.dual ↔ T = S.dual :=
    ⟨fun h ↦ by rw [h, TauCeti.SimpleClasses.dual_dual],
     fun h ↦ by rw [h, TauCeti.SimpleClasses.dual_dual]⟩
  simp only [hiff]

variable (C) in
/-- **Decomposition of `(Center.induction k C).obj (𝟙_ C)` in a modular category**: the central
induction of `𝟙_ C` decomposes multiplicity-freely as the direct sum over `S : SimpleClasses C`
of `(quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of S.reprᘁ))`. -/
def centerInductionUnitIso :
    (Center.induction k C).obj (𝟙_ C) ≅
      ⨁ fun S : TauCeti.SimpleClasses C ↦
        (quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of S.reprᘁ)) := by
  classical
  let _ := IsModularCategory.isFiniteSemisimpleCategory_center k C
  let fam : TauCeti.SimpleClasses C → Center C := fun S ↦
    (quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of S.reprᘁ))
  suffices hmult : TauCeti.simpleMultiplicities ((Center.induction k C).obj (𝟙_ C)) =
      TauCeti.simpleMultiplicities (⨁ fam) from
    ((TauCeti.nonempty_iso_iff_simpleMultiplicities_eq _ _).mpr hmult).some
  ext Z
  obtain ⟨⟨S, T⟩, rfl⟩ := (quantumDoubleSimpleClassesEquiv k C).surjective Z
  let Z₀ := quantumDoubleSimpleClassesEquiv k C (S, T)
  have hL : TauCeti.simpleMultiplicities ((Center.induction k C).obj (𝟙_ C)) Z₀ =
      if T = S.dual then 1 else 0 := by
    have hm := TauCeti.finrank_hom_simple_eq_simpleMultiplicities (k := k)
      Z₀.repr ((Center.induction k C).obj (𝟙_ C))
    rw [TauCeti.SimpleClasses.classOf_repr] at hm
    rw [← hm, finrank_hom_quantumDoubleSimple_induction_unit]
  have hR : TauCeti.simpleMultiplicities (⨁ fam) Z₀ = if T = S.dual then 1 else 0 := by
    have hmR := TauCeti.finrank_hom_simple_eq_simpleMultiplicities (k := k) Z₀.repr (⨁ fam)
    rw [TauCeti.SimpleClasses.classOf_repr] at hmR
    rw [← hmR, TauCeti.finrank_homTo_biproduct]
    have hterm (S' : TauCeti.SimpleClasses C) :
        Module.finrank k (Z₀.repr ⟶ fam S') = if S' = S ∧ T = S'.dual then 1 else 0 := by
      rw [finrank_hom_simple_simple]
      have hiso : Nonempty (Z₀.repr ≅ fam S') ↔ S' = S ∧ T = S'.dual := by
        rw [← TauCeti.SimpleClasses.classOf_eq_iff_nonempty_iso,
          TauCeti.SimpleClasses.classOf_repr, classOf_quantumDouble_rightDual_eq k S',
          (quantumDoubleSimpleClassesEquiv k C).injective.eq_iff, Prod.mk.injEq,
          @eq_comm _ S S', and_congr_right_iff]
        intro rfl; rfl
      simp only [hiso]
    simp_rw [hterm]; rw [Finset.sum_eq_single S]
    · simp
    · intro S' _ hS'; simp [hS']
    · simp
  exact hL.trans hR.symm

variable (C) in
/-- Canonical bijection between `SimpleClasses C` and the simple isomorphism classes of `Center C`
appearing in `(Center.induction k C).obj (𝟙_ C)`, sending `S` to `[Ψ(S ⊠ Sᘁ)]`. -/
def centerInductionUnitSimpleEquiv :
    TauCeti.SimpleClasses C ≃ { Z : TauCeti.SimpleClasses (Center C) //
      ¬ Subsingleton (Z.repr ⟶ (Center.induction k C).obj (𝟙_ C)) } where
  toFun S :=
    ⟨TauCeti.SimpleClasses.classOf
        ((quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of S.reprᘁ))), by
      classical
      rw [classOf_quantumDouble_rightDual_eq k S]; intro hsub; have _ := hsub
      have h0 : Module.finrank k ((quantumDoubleSimpleClassesEquiv k C (S, S.dual)).repr ⟶
          (Center.induction k C).obj (𝟙_ C)) = 0 := Module.finrank_zero_of_subsingleton
      rw [finrank_hom_quantumDoubleSimple_induction_unit] at h0; simp at h0⟩
  invFun Z := ((quantumDoubleSimpleClassesEquiv k C).symm Z.1).1
  left_inv S := by
    change ((quantumDoubleSimpleClassesEquiv k C).symm (TauCeti.SimpleClasses.classOf
      ((quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of S.reprᘁ))))).1 = S
    rw [classOf_quantumDouble_rightDual_eq k S, Equiv.symm_apply_apply]
  right_inv Z := by
    classical
    rcases Z with ⟨Z, hZ⟩; apply Subtype.ext
    obtain ⟨⟨S, T⟩, rfl⟩ := (quantumDoubleSimpleClassesEquiv k C).surjective Z
    let e := quantumDoubleSimpleClassesEquiv k C
    change TauCeti.SimpleClasses.classOf ((quantumDoubleFunctor k C).obj
      (deligneBox k (e.symm (e (S, T))).1.repr (BraidedRev.of (e.symm (e (S, T))).1.reprᘁ))) =
      e (S, T)
    rw [Equiv.symm_apply_apply, classOf_quantumDouble_rightDual_eq k S]
    have hT : T = S.dual := by
      by_contra hne; apply hZ; apply (Module.finrank_zero_iff (R := k)).mp
      rw [finrank_hom_quantumDoubleSimple_induction_unit]; simp [hne]
    rw [hT]

theorem centerInductionUnitSimpleEquiv_coe_apply (S : TauCeti.SimpleClasses C) :
    (centerInductionUnitSimpleEquiv k C S).1 =
      TauCeti.SimpleClasses.classOf
        ((quantumDoubleFunctor k C).obj (deligneBox k S.repr (BraidedRev.of S.reprᘁ))) := by rfl

/-- Under `centerInductionUnitSimpleEquiv`, each simple summand `[Ψ(S ⊠ Sᘁ)]` of
`(Center.induction k C).obj (𝟙_ C)` has Frobenius–Perron dimension `FPdim(S)²`. -/
theorem frobeniusPerronDim_centerInductionUnitSimpleEquiv
    [EssentiallySmall.{w'} C] [TauCeti.IsFiniteSemisimpleCategory (Center C)]
    [Finite (TauCeti.SimpleClasses (Center C))] [EssentiallySmall.{w'} (Center C)]
    (S : TauCeti.SimpleClasses C) :
    TauCeti.frobeniusPerronDim.{w'} k (centerInductionUnitSimpleEquiv k C S).1.repr =
      TauCeti.frobeniusPerronDim.{w'} k S.repr ^ 2 := by
  rw [centerInductionUnitSimpleEquiv_coe_apply,
    TauCeti.frobeniusPerronDim_eq_of_iso k (TauCeti.SimpleClasses.classOfReprIso _),
    Center.frobeniusPerronDim_center_eq_forget,
    TauCeti.frobeniusPerronDim_eq_of_iso k
      (quantumDoubleFunctorObjBoxForgetIso k S.repr (BraidedRev.of S.reprᘁ)),
    BraidedRev.unrev_of, TauCeti.frobeniusPerronDim_tensorObj,
    TauCeti.frobeniusPerronDim_rightDual, sq]

end ModularEquivalence

end CategoryTheory
