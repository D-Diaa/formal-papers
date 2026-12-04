module

public import PaperLib.CategoryTheory.Monoidal.ModuleCategory
public import Mathlib.RepresentationTheory.FDRep
public import TauCeti.CategoryTheory.Semisimple.FrobeniusPerron

import TauCeti.Algebra.Category.FGModuleCat.Basic
import TauCeti.CategoryTheory.Preadditive.Schur
import TauCeti.CategoryTheory.Simple.Endomorphism
import TauCeti.Data.ZMod.Two
import TauCeti.RepresentationTheory.FDRep.Basic

/-!
# Connected Algebra Objects, Regular Endomorphisms, and Frobenius–Perron Rigidity

Let `C` be a monoidal category and `A` be an internal monoid (algebra) object in `C`, viewed as a
left `A`-module `Mod.regular A` via its regular multiplication action `γ[A, A] = μ[A]`. This module
develops the regular-module Yoneda isomorphism, the connectedness (haploidy) predicate on internal
monoid objects over a coefficient semiring `k`, its characterization via dimension one of the unit
morphism space and simplicity of the regular module, Frobenius–Perron dimension rigidity in fusion
categories, and `[Nontrivial]` separation witnesses over `ℚ`:

- The canonical left `A`-module isomorphism `PaperLib.CategoryTheory.Mod.freeModUnitIso A :
  (TauCeti.freeMod A).obj (𝟙_ C) ≅ Mod.regular A` given by the right unitor `ρ_ A`, the natural
  evaluation bijection `PaperLib.CategoryTheory.Mod.regularHomEquiv A M : (Mod.regular A ⟶ M) ≃
  (𝟙_ C ⟶ M.X)` sending `φ ↦ η[A] ≫ φ.hom` with explicit inverse
  `u ↦ (ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]`, its `k`-linear upgrade
  `PaperLib.CategoryTheory.Mod.regularHomLinearEquiv k A M`, and the convolution identity
  `PaperLib.CategoryTheory.Mod.regularHomEquiv_comp` on `Mod.regular A ⟶ Mod.regular A`.
- The connected (haploid) monoid object mixin `PaperLib.CategoryTheory.IsConnectedMonObj k A` over a
  semiring `k` requiring `η[A] ≠ 0` and bijectivity of `c ↦ c • η[A] : k → (𝟙_ C ⟶ A)`, its
  `k`-linear scalar equivalence `PaperLib.CategoryTheory.IsConnectedMonObj.scalarEquiv`,
  characterization of zero monoid objects via `η[A] = 0`, invariance under monoid isomorphisms,
  connectedness of simple monoidal units over algebraically closed fields, and the
  finite-dimensional field criterion
  `PaperLib.CategoryTheory.isConnectedMonObj_iff_finrank_eq_one`.
- In a Hom-finite `k`-linear finite semisimple abelian monoidal category over an algebraically
  closed field `k` with simple unit `𝟙_ C`: split monomorphicity of `η[A]`, unit multiplicity `1` in
  `A`, and — when `A` is separable and `actionLeft C A` preserves finite colimits (automatic when
  `C` is left-rigid or rigid) — the equivalence
  `PaperLib.CategoryTheory.isConnectedMonObj_iff_simple_regular` between connectedness of `A` and
  simplicity of `Mod.regular A` in `Mod C A`.
- In a fusion category over an algebraically closed field `k`: the Frobenius–Perron lower bound
  `1 ≤ TauCeti.frobeniusPerronDim k A` for connected algebras and the unit rigidity characterization
  `TauCeti.frobeniusPerronDim k A = 1 ↔ IsIso η[A]`, complemented by `[Nontrivial]` separation
  witnesses over `ℚ` contrasting `FGModuleCat.of ℚ (ℚ × ℚ)` (separable and Frobenius, not connected)
  with the coordinate-swap `ℤ/2ℤ`-representation algebra `PaperLib.FDRep.swapAlgFDRep` (nontrivial,
  connected, separable, and not isomorphic to the monoidal unit).

## Main definitions

- `PaperLib.CategoryTheory.Mod.freeModUnitIso`,
  `PaperLib.CategoryTheory.Mod.regularHomFromUnit`,
  `PaperLib.CategoryTheory.Mod.regularHomEquiv`,
  `PaperLib.CategoryTheory.Mod.regularHomLinearEquiv`: free-unit isomorphism, unit-evaluation
  bijection, and `k`-linear upgrade on `Mod.regular A`.
- `PaperLib.CategoryTheory.IsConnectedMonObj`,
  `PaperLib.CategoryTheory.IsConnectedMonObj.scalarEquiv`: connected (haploid) monoid objects over
  `k` and canonical scalar identification with `𝟙_ C ⟶ A`.
- `PaperLib.FGModuleCat.comonObjOfCoalgebra`, `PaperLib.FDRep.swapRep`,
  `PaperLib.FDRep.swapAlgFDRep`, `PaperLib.FDRep.swapAlgOne`, `PaperLib.FDRep.swapAlgMul`,
  `PaperLib.FDRep.instMonObjSwapAlgFDRep`: finite-coalgebra comonoid bridge and coordinate-swap
  `ℤ/2ℤ`-algebra in `FDRep ℚ (Multiplicative (ZMod 2))`.

## Main results

- `PaperLib.CategoryTheory.Mod.regularHomEquiv_comp`,
  `PaperLib.CategoryTheory.Mod.regularHomLinearEquiv_comp`: convolution law on endomorphisms of
  `Mod.regular A`.
- `PaperLib.CategoryTheory.MonObj.one_eq_zero_iff_isZero`,
  `PaperLib.CategoryTheory.instIsConnectedMonObjUnit`,
  `PaperLib.CategoryTheory.isConnectedMonObj_iff_finrank_eq_one`,
  `PaperLib.CategoryTheory.IsConnectedMonObj.isSplitMono_one`,
  `PaperLib.CategoryTheory.IsConnectedMonObj.simpleMultiplicities_tensorUnit`,
  `PaperLib.CategoryTheory.isConnectedMonObj_iff_simple_regular`,
  `PaperLib.CategoryTheory.isConnectedMonObj_iff_simple_regular_of_leftRigid`: zero-object
  characterization, isomorphism invariance, dimension-one criterion, split unit inclusion, unit
  multiplicity one, and simplicity of the regular module over separable algebras.
- `PaperLib.CategoryTheory.one_le_frobeniusPerronDim_of_isConnectedMonObj`,
  `PaperLib.CategoryTheory.frobeniusPerronDim_eq_one_iff_isIso_one`: Frobenius–Perron lower
  bound and unit rigidity in fusion categories.
- `PaperLib.FGModuleCat.isFrobeniusMonObj_ratProd`,
  `PaperLib.FGModuleCat.not_isConnectedMonObj_ratProd`,
  `PaperLib.FGModuleCat.exists_nontrivial_separable_frobenius_not_connected`,
  `PaperLib.FDRep.instIsConnectedMonObjSwapAlgFDRep`,
  `PaperLib.FDRep.isSeparableMonObj_swapAlgFDRep`,
  `PaperLib.FDRep.not_isIso_one_swapAlgFDRep`,
  `PaperLib.FDRep.isEmpty_iso_swapAlgFDRep_unit`,
  `PaperLib.FDRep.exists_nontrivial_connected_separable_not_iso_unit`: `[Nontrivial]` separation
  witnesses over `ℚ` in `FGModuleCat ℚ` and `FDRep ℚ (Multiplicative (ZMod 2))`.

## References

- P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and
  Monographs 205, American Mathematical Society, 2015, ISBN 978-1-4704-3441-0.
- A. Davydov, M. Müger, D. Nikshych, V. Ostrik, *The Witt group of non-degenerate braided fusion
  categories*, J. Reine Angew. Math. (2012), DOI 10.1515/crelle.2012.014.
- V. Ostrik, *Module categories, weak Hopf algebras and modular invariants*, Transformation Groups
  8 (2003), 177–206, DOI 10.1007/s00031-003-0515-6.
-/

public section

universe w w' v u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory
open MonoidalCategory Limits MonObj MonoidalLeftAction
open scoped MonObj ModObj MonoidalLeftAction ZeroObject
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

namespace Mod

open _root_.CategoryTheory.Mod

section RegularHom

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The right unitor `ρ_ A : A ⊗ 𝟙_ C ≅ A` lifts to a canonical isomorphism of left `A`-modules
from the free module `(TauCeti.freeMod A).obj (𝟙_ C)` on the monoidal unit to the regular module
`Mod.regular A`. -/
@[expose]
def freeModUnitIso (A : C) [MonObj A] :
    (TauCeti.freeMod A).obj (𝟙_ C) ≅ _root_.CategoryTheory.Mod.regular A where
  hom := Hom.mk' (M := (TauCeti.freeMod A).obj (𝟙_ C))
      (N := _root_.CategoryTheory.Mod.regular A) (ρ_ A).hom (by
    change ((TauCeti.freeMod A).obj (𝟙_ C)).mod.smul ≫ (ρ_ A).hom =
      A ◁ (ρ_ A).hom ≫ μ[A]
    rw [TauCeti.freeMod_smul, Category.assoc, rightUnitor_naturality]
    have hcoh : (α_ A A (𝟙_ C)).inv ≫ (ρ_ (A ⊗ A)).hom = A ◁ (ρ_ A).hom := by monoidal
    rw [reassoc_of% hcoh])
  inv := Hom.mk' (M := _root_.CategoryTheory.Mod.regular A)
      (N := (TauCeti.freeMod A).obj (𝟙_ C)) (ρ_ A).inv (by
    change μ[A] ≫ (ρ_ A).inv =
      A ◁ (ρ_ A).inv ≫ ((TauCeti.freeMod A).obj (𝟙_ C)).mod.smul
    rw [TauCeti.freeMod_smul, rightUnitor_inv_naturality]
    have hcoh : (ρ_ (A ⊗ A)).inv = A ◁ (ρ_ A).inv ≫ (α_ A A (𝟙_ C)).inv := by monoidal
    rw [reassoc_of% hcoh])
  hom_inv_id := hom_ext _ _ (ρ_ A).hom_inv_id
  inv_hom_id := hom_ext _ _ (ρ_ A).inv_hom_id

/-- The underlying morphism of `(freeModUnitIso A).hom` is `(ρ_ A).hom`. -/
@[simp, grind =]
theorem freeModUnitIso_hom_hom (A : C) [MonObj A] :
    (freeModUnitIso A).hom.hom = (ρ_ A).hom :=
  rfl

/-- The underlying morphism of `(freeModUnitIso A).inv` is `(ρ_ A).inv`. -/
@[simp, grind =]
theorem freeModUnitIso_inv_hom (A : C) [MonObj A] :
    (freeModUnitIso A).inv.hom = (ρ_ A).inv :=
  rfl

/-- Reconstruct a left `A`-module morphism `Mod.regular A ⟶ M` from a morphism `u : 𝟙_ C ⟶ M.X` in
`C` via `(ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]`. -/
@[expose]
def regularHomFromUnit (A : C) [MonObj A] (M : _root_.CategoryTheory.Mod C A) (u : 𝟙_ C ⟶ M.X) :
    _root_.CategoryTheory.Mod.regular A ⟶ M :=
  Hom.mk' (M := _root_.CategoryTheory.Mod.regular A) (N := M) ((ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]) (by
    change μ[A] ≫ ((ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]) =
      A ◁ ((ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]) ≫ γ[A, M.X]
    have h1 : μ[A] ≫ (ρ_ A).inv = A ◁ (ρ_ A).inv ≫ (α_ A A (𝟙_ C)).inv ≫ μ[A] ▷ 𝟙_ C := by
      rw [rightUnitor_inv_naturality]
      have hcoh : (ρ_ (A ⊗ A)).inv = A ◁ (ρ_ A).inv ≫ (α_ A A (𝟙_ C)).inv := by monoidal
      rw [reassoc_of% hcoh]
    rw [← Category.assoc μ[A], h1]
    simp only [Category.assoc, whiskerLeft_comp]
    rw [← whisker_exchange_assoc, ModObj.mul_smul_self]
    have hnat : (α_ A A (𝟙_ C)).inv ≫ ((A ⊗ A) ◁ u ≫ (α_ A A M.X).hom) = A ◁ A ◁ u := by
      rw [associator_naturality_right, Iso.inv_hom_id_assoc]
    rw [reassoc_of% hnat])

/-- The underlying morphism of `regularHomFromUnit A M u` is `(ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]`. -/
@[simp, grind =]
theorem regularHomFromUnit_hom {A : C} [MonObj A] {M : _root_.CategoryTheory.Mod C A}
    (u : 𝟙_ C ⟶ M.X) :
    (regularHomFromUnit A M u).hom = (ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X] :=
  rfl

/-- Extending the unit evaluation `η[A] ≫ φ.hom` recovers any left `A`-module morphism
`φ : Mod.regular A ⟶ M`. -/
theorem regularHomFromUnit_left_inv (A : C) [MonObj A] (M : _root_.CategoryTheory.Mod C A)
    (φ : _root_.CategoryTheory.Mod.regular A ⟶ M) :
    regularHomFromUnit A M (η[A] ≫ φ.hom) = φ := by
  apply hom_ext
  rw [regularHomFromUnit_hom]
  let g : A ⟶ M.X := φ.hom
  have hg : A ◁ g ≫ γ[A, M.X] = μ[A] ≫ g :=
    (IsModHom.smul_hom (A := A) (M := (_root_.CategoryTheory.Mod.regular A).X) (N := M.X)
      (f := φ.hom)).symm
  change (ρ_ A).inv ≫ A ◁ (η[A] ≫ g) ≫ γ[A, M.X] = g
  rw [whiskerLeft_comp, Category.assoc, hg, ← Category.assoc (A ◁ η[A]), MonObj.mul_one,
    Iso.inv_hom_id_assoc]

/-- Evaluating `Mod.regularHomFromUnit A M u` along `η[A]` recovers `u : 𝟙_ C ⟶ M.X`. -/
theorem regularHomFromUnit_right_inv (A : C) [MonObj A] (M : _root_.CategoryTheory.Mod C A)
    (u : 𝟙_ C ⟶ M.X) :
    η[A] ≫ (regularHomFromUnit A M u).hom = u := by
  rw [regularHomFromUnit_hom]
  rw [rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  have hcoh : (ρ_ (𝟙_ C)).inv ≫ 𝟙_ C ◁ u = u ≫ (λ_ M.X).inv := by
    rw [← unitors_inv_equal, leftUnitor_inv_naturality]
  rw [reassoc_of% hcoh, ModObj.one_smul_self, Iso.inv_hom_id, Category.comp_id]

/-- Evaluating a left `A`-module morphism `φ : Mod.regular A ⟶ M` along the unit `η[A] : 𝟙_ C ⟶ A`
defines a canonical bijection `(Mod.regular A ⟶ M) ≃ (𝟙_ C ⟶ M.X)` with explicit inverse
`PaperLib.CategoryTheory.Mod.regularHomFromUnit A M`. -/
@[expose]
def regularHomEquiv (A : C) [MonObj A] (M : _root_.CategoryTheory.Mod C A) :
    (_root_.CategoryTheory.Mod.regular A ⟶ M) ≃ (𝟙_ C ⟶ M.X) where
  toFun φ := η[A] ≫ φ.hom
  invFun := regularHomFromUnit A M
  left_inv := regularHomFromUnit_left_inv A M
  right_inv := regularHomFromUnit_right_inv A M

/-- Definitional unfolding of `PaperLib.CategoryTheory.Mod.regularHomEquiv`. -/
theorem regularHomEquiv_def (A : C) [MonObj A] (M : _root_.CategoryTheory.Mod C A) :
    regularHomEquiv A M =
      { toFun := fun φ : _root_.CategoryTheory.Mod.regular A ⟶ M ↦ η[A] ≫ φ.hom
        invFun := regularHomFromUnit A M
        left_inv := regularHomFromUnit_left_inv A M
        right_inv := regularHomFromUnit_right_inv A M } :=
  rfl

/-- Applying `PaperLib.CategoryTheory.Mod.regularHomEquiv A M` to `φ` evaluates `φ.hom` along the
monoid unit `η[A]`. -/
@[simp, grind =]
theorem regularHomEquiv_apply {A : C} [MonObj A] {M : _root_.CategoryTheory.Mod C A}
    (φ : _root_.CategoryTheory.Mod.regular A ⟶ M) :
    regularHomEquiv A M φ = η[A] ≫ φ.hom :=
  rfl

/-- The inverse of `PaperLib.CategoryTheory.Mod.regularHomEquiv A M` sends `u` to
`regularHomFromUnit A M u`. -/
theorem regularHomEquiv_symm_apply {A : C} [MonObj A] {M : _root_.CategoryTheory.Mod C A}
    (u : 𝟙_ C ⟶ M.X) :
    (regularHomEquiv A M).symm u = regularHomFromUnit A M u :=
  rfl

/-- The underlying morphism of `(PaperLib.CategoryTheory.Mod.regularHomEquiv A M).symm u` is
`(ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]`. -/
@[simp, grind =]
theorem regularHomEquiv_symm_apply_hom {A : C} [MonObj A] {M : _root_.CategoryTheory.Mod C A}
    (u : 𝟙_ C ⟶ M.X) :
    ((regularHomEquiv A M).symm u).hom = (ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X] :=
  rfl

/-- Naturality of `PaperLib.CategoryTheory.Mod.regularHomEquiv` in the target left `A`-module
`M`. -/
@[reassoc]
theorem regularHomEquiv_naturality {A : C} [MonObj A] {M N : _root_.CategoryTheory.Mod C A}
    (φ : _root_.CategoryTheory.Mod.regular A ⟶ M) (f : M ⟶ N) :
    regularHomEquiv A N (φ ≫ f) = regularHomEquiv A M φ ≫ f.hom := by
  let g : A ⟶ M.X := φ.hom
  exact (Category.assoc η[A] g f.hom).symm

/-- Evaluating the identity endomorphism of `Mod.regular A` recovers the monoid unit `η[A]`. -/
@[grind =]
theorem regularHomEquiv_id (A : C) [MonObj A] :
    regularHomEquiv A (_root_.CategoryTheory.Mod.regular A)
        (𝟙 (_root_.CategoryTheory.Mod.regular A)) = η[A] :=
  Category.comp_id η[A]

/-- Convolution law on endomorphisms of `Mod.regular A`: under
`PaperLib.CategoryTheory.Mod.regularHomEquiv`, composition `φ ≫ ψ` of left `A`-module
endomorphisms of `Mod.regular A` corresponds to the product of their evaluations at `η[A]` in
`A`. -/
theorem regularHomEquiv_comp {A : C} [MonObj A]
    (φ ψ : _root_.CategoryTheory.Mod.regular A ⟶ _root_.CategoryTheory.Mod.regular A) :
    regularHomEquiv A (_root_.CategoryTheory.Mod.regular A) (φ ≫ ψ) =
      (λ_ (𝟙_ C)).inv ≫
        (regularHomEquiv A (_root_.CategoryTheory.Mod.regular A) φ ⊗ₘ
          regularHomEquiv A (_root_.CategoryTheory.Mod.regular A) ψ) ≫ μ[A] := by
  have hψ : ψ = (regularHomEquiv A (_root_.CategoryTheory.Mod.regular A)).symm
      (regularHomEquiv A (_root_.CategoryTheory.Mod.regular A) ψ) :=
    ((regularHomEquiv A (_root_.CategoryTheory.Mod.regular A)).symm_apply_apply ψ).symm
  let u : 𝟙_ C ⟶ A := regularHomEquiv A (_root_.CategoryTheory.Mod.regular A) φ
  let v : 𝟙_ C ⟶ A := regularHomEquiv A (_root_.CategoryTheory.Mod.regular A) ψ
  have hlhs : regularHomEquiv A (_root_.CategoryTheory.Mod.regular A) (φ ≫ ψ) =
      u ≫ (ρ_ A).inv ≫ A ◁ v ≫ μ[A] := by
    conv_lhs => rw [hψ]
    rw [regularHomEquiv_naturality]
    rfl
  have hrhs : u ≫ (ρ_ A).inv ≫ A ◁ v ≫ μ[A] = (λ_ (𝟙_ C)).inv ≫ (u ⊗ₘ v) ≫ μ[A] := by
    rw [rightUnitor_inv_naturality_assoc, ← unitors_inv_equal, tensorHom_def_assoc]
  exact hlhs.trans hrhs

end RegularHom

section RegularHomLinear

variable (k : Type*) [Semiring k]
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C]

/-- In a `k`-linear monoidal category with biadditive `k`-bilinear tensor product,
`PaperLib.CategoryTheory.Mod.regularHomEquiv` upgrades to a `k`-linear equivalence
`(Mod.regular A ⟶ M) ≃ₗ[k] (𝟙_ C ⟶ M.X)`. -/
@[expose]
def regularHomLinearEquiv (A : C) [MonObj A] (M : _root_.CategoryTheory.Mod C A) :
    (_root_.CategoryTheory.Mod.regular A ⟶ M) ≃ₗ[k] (𝟙_ C ⟶ M.X) where
  __ := regularHomEquiv A M
  map_add' φ ψ := Preadditive.comp_add _ _ _ η[A] (φ.hom : A ⟶ M.X) (ψ.hom : A ⟶ M.X)
  map_smul' c φ := Linear.comp_smul (R := k) (X := 𝟙_ C) (Y := A) (Z := M.X) η[A] c φ.hom

/-- Definitional unfolding of `PaperLib.CategoryTheory.Mod.regularHomLinearEquiv`. -/
theorem regularHomLinearEquiv_def (A : C) [MonObj A] (M : _root_.CategoryTheory.Mod C A) :
    regularHomLinearEquiv k A M =
      { regularHomEquiv A M with
        map_add' := fun φ ψ ↦ Preadditive.comp_add _ _ _ η[A] (φ.hom : A ⟶ M.X) (ψ.hom : A ⟶ M.X)
        map_smul' := fun c φ ↦
          Linear.comp_smul (R := k) (X := 𝟙_ C) (Y := A) (Z := M.X) η[A] c φ.hom } :=
  rfl

/-- Applying `PaperLib.CategoryTheory.Mod.regularHomLinearEquiv k A M` to `φ` evaluates `φ.hom`
along `η[A]`. -/
@[simp, grind =]
theorem regularHomLinearEquiv_apply {A : C} [MonObj A] {M : _root_.CategoryTheory.Mod C A}
    (φ : _root_.CategoryTheory.Mod.regular A ⟶ M) :
    regularHomLinearEquiv k A M φ = η[A] ≫ φ.hom :=
  rfl

/-- The underlying morphism of `(PaperLib.CategoryTheory.Mod.regularHomLinearEquiv k A M).symm u`
is `(ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X]`. -/
@[simp, grind =]
theorem regularHomLinearEquiv_symm_apply_hom {A : C} [MonObj A]
    {M : _root_.CategoryTheory.Mod C A} (u : 𝟙_ C ⟶ M.X) :
    ((regularHomLinearEquiv k A M).symm u).hom = (ρ_ A).inv ≫ A ◁ u ≫ γ[A, M.X] :=
  rfl

/-- Evaluating `𝟙 (Mod.regular A)` under `PaperLib.CategoryTheory.Mod.regularHomLinearEquiv`
recovers `η[A]`. -/
@[grind =]
theorem regularHomLinearEquiv_id (A : C) [MonObj A] :
    regularHomLinearEquiv k A (_root_.CategoryTheory.Mod.regular A)
        (𝟙 (_root_.CategoryTheory.Mod.regular A)) = η[A] :=
  regularHomEquiv_id A

/-- Convolution law for `PaperLib.CategoryTheory.Mod.regularHomLinearEquiv` on endomorphisms of
`Mod.regular A`. -/
theorem regularHomLinearEquiv_comp {A : C} [MonObj A]
    (φ ψ : _root_.CategoryTheory.Mod.regular A ⟶ _root_.CategoryTheory.Mod.regular A) :
    regularHomLinearEquiv k A (_root_.CategoryTheory.Mod.regular A) (φ ≫ ψ) =
      (λ_ (𝟙_ C)).inv ≫
        (regularHomLinearEquiv k A (_root_.CategoryTheory.Mod.regular A) φ ⊗ₘ
          regularHomLinearEquiv k A (_root_.CategoryTheory.Mod.regular A) ψ) ≫ μ[A] :=
  regularHomEquiv_comp φ ψ

end RegularHomLinear

end Mod

section ConnectedMonObj

/-- An internal monoid (algebra) object `A` in a `k`-linear monoidal category `C` over a semiring
`k` is *connected* (or *haploid*) over `k` if its unit morphism `η[A] : 𝟙_ C ⟶ A` is nonzero and
scalar multiples of `η[A]` bijectively exhaust `𝟙_ C ⟶ A`. -/
class IsConnectedMonObj (k : Type*) [Semiring k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [Linear k C] (A : C) [MonObj A] : Prop where
  /-- The unit morphism `η[A] : 𝟙_ C ⟶ A` is nonzero. -/
  one_ne_zero : (η[A] : 𝟙_ C ⟶ A) ≠ 0
  /-- Scalar multiplication `c ↦ c • η[A]` is a bijection `k → (𝟙_ C ⟶ A)`. -/
  bijective_smul_one : Function.Bijective (fun c : k ↦ c • (η[A] : 𝟙_ C ⟶ A))

/-- Unfolding equivalence characterizing `IsConnectedMonObj k A`. -/
@[grind =]
theorem isConnectedMonObj_iff {k : Type*} [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] {A : C} [MonObj A] :
    IsConnectedMonObj k A ↔
      (η[A] : 𝟙_ C ⟶ A) ≠ 0 ∧ Function.Bijective (fun c : k ↦ c • (η[A] : 𝟙_ C ⟶ A)) :=
  ⟨fun h ↦ ⟨h.one_ne_zero, h.bijective_smul_one⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Propositional equality characterizing `IsConnectedMonObj k A`. -/
theorem isConnectedMonObj_def (k : Type*) [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (A : C) [MonObj A] :
    IsConnectedMonObj k A =
      ((η[A] : 𝟙_ C ⟶ A) ≠ 0 ∧ Function.Bijective (fun c : k ↦ c • (η[A] : 𝟙_ C ⟶ A))) :=
  propext isConnectedMonObj_iff

/-- For a connected monoid object `A` over `k`, scalar multiplication by `η[A]` defines a canonical
`k`-linear isomorphism `k ≃ₗ[k] (𝟙_ C ⟶ A)`. -/
@[expose]
noncomputable def IsConnectedMonObj.scalarEquiv (k : Type*) [Semiring k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C] (A : C) [MonObj A]
    [h : IsConnectedMonObj k A] :
    k ≃ₗ[k] (𝟙_ C ⟶ A) :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (𝟙_ C ⟶ A) η[A]) h.bijective_smul_one

/-- Evaluating `IsConnectedMonObj.scalarEquiv k A` at a scalar `c : k` returns `c • η[A]`. -/
@[simp, grind =]
theorem IsConnectedMonObj.scalarEquiv_apply {k : Type*} [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] {A : C} [MonObj A] [IsConnectedMonObj k A]
    (c : k) :
    IsConnectedMonObj.scalarEquiv k A c = c • (η[A] : 𝟙_ C ⟶ A) :=
  rfl

/-- The inverse of `IsConnectedMonObj.scalarEquiv k A` sends the monoid unit `η[A]` to `1 : k`. -/
@[simp, grind =]
theorem IsConnectedMonObj.scalarEquiv_symm_one {k : Type*} [Semiring k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C] (A : C) [MonObj A]
    [IsConnectedMonObj k A] :
    (IsConnectedMonObj.scalarEquiv k A).symm η[A] = 1 := by
  apply (IsConnectedMonObj.scalarEquiv k A).injective
  rw [LinearEquiv.apply_symm_apply, scalarEquiv_apply, one_smul]

/-- In a preadditive monoidal category with biadditive tensor product, the unit morphism
`η[A] : 𝟙_ C ⟶ A` of an internal monoid object `A` is zero if and only if `A` is a zero object. -/
theorem MonObj.one_eq_zero_iff_isZero {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] (A : C) [_root_.CategoryTheory.MonObj A] :
    (η[A] : 𝟙_ C ⟶ A) = 0 ↔ IsZero A := by
  refine ⟨fun h0 ↦ ?_, fun hZ ↦ hZ.eq_of_tgt _ _⟩
  rw [IsZero.iff_id_eq_zero]
  have hunit : (λ_ A).hom = 0 := by
    rw [← _root_.CategoryTheory.MonObj.one_mul A, h0, MonoidalPreadditive.zero_whiskerRight,
      Limits.zero_comp]
  rw [← (λ_ A).inv_hom_id, hunit, Limits.comp_zero]

/-- In a preadditive monoidal category with biadditive tensor product, `η[A] ≠ 0` if and only if
`A` is not a zero object. -/
theorem MonObj.one_ne_zero_iff_not_isZero {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [Preadditive C] [MonoidalPreadditive C] (A : C) [_root_.CategoryTheory.MonObj A] :
    (η[A] : 𝟙_ C ⟶ A) ≠ 0 ↔ ¬ IsZero A :=
  (MonObj.one_eq_zero_iff_isZero A).not

/-- Every connected monoid object `A` in a `k`-linear monoidal category (even without biadditive
tensor product) is nonzero. -/
theorem IsConnectedMonObj.not_isZero (k : Type*) [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (A : C) [_root_.CategoryTheory.MonObj A]
    [h : IsConnectedMonObj k A] :
    ¬ IsZero A :=
  fun hZ ↦ h.one_ne_zero (hZ.eq_of_tgt _ _)

/-- The existence of a connected monoid object `A` over `k` forces `k` to be nontrivial
(`0 ≠ 1`). -/
theorem IsConnectedMonObj.nontrivial_scalars (k : Type*) [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] (A : C) [_root_.CategoryTheory.MonObj A]
    [h : IsConnectedMonObj k A] :
    Nontrivial k := by
  refine ⟨0, 1, fun h01 ↦ h.one_ne_zero ?_⟩
  calc
    (η[A] : 𝟙_ C ⟶ A) = (1 : k) • η[A] := (one_smul k η[A]).symm
    _ = (0 : k) • η[A] := by rw [← h01]
    _ = 0 := zero_smul k η[A]

/-- Connectedness over `k` transfers along isomorphisms of internal monoid objects. -/
theorem IsConnectedMonObj.of_iso {k : Type*} [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] {A B : C}
    [_root_.CategoryTheory.MonObj A] [_root_.CategoryTheory.MonObj B]
    [h : IsConnectedMonObj k A] (e : A ≅ B) [IsMonHom e.hom] :
    IsConnectedMonObj k B where
  one_ne_zero h0 := h.one_ne_zero <| by
    calc
      (η[A] : 𝟙_ C ⟶ A) = η[A] ≫ 𝟙 A := (Category.comp_id _).symm
      _ = (η[A] ≫ e.hom) ≫ e.inv := by rw [Category.assoc, e.hom_inv_id]
      _ = η[B] ≫ e.inv := by rw [IsMonHom.one_hom]
      _ = 0 := by rw [h0, Limits.zero_comp]
  bijective_smul_one := by
    have hcomp : (fun c : k ↦ c • (η[B] : 𝟙_ C ⟶ B)) =
        (Linear.homCongr k (Iso.refl (𝟙_ C)) e) ∘ (fun c : k ↦ c • (η[A] : 𝟙_ C ⟶ A)) := by
      funext c
      simp [Linear.homCongr_apply]
    rw [hcomp]
    exact (Linear.homCongr k (Iso.refl (𝟙_ C)) e).bijective.comp h.bijective_smul_one

/-- Isomorphic internal monoid objects are simultaneously connected or disconnected over `k`. -/
theorem isConnectedMonObj_iff_of_iso {k : Type*} [Semiring k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [Linear k C] {A B : C}
    [_root_.CategoryTheory.MonObj A] [_root_.CategoryTheory.MonObj B]
    (e : A ≅ B) [IsMonHom e.hom] :
    IsConnectedMonObj k A ↔ IsConnectedMonObj k B :=
  have : IsMonHom e.symm.hom := inferInstanceAs (IsMonHom e.inv)
  ⟨fun _ ↦ IsConnectedMonObj.of_iso e, fun _ ↦ IsConnectedMonObj.of_iso e.symm⟩

/-- Over an algebraically closed field `k`, in any `k`-linear monoidal category with kernels whose
monoidal unit `𝟙_ C` is simple with finite-dimensional endomorphism algebra, `𝟙_ C` is connected
over `k` by Schur's lemma. -/
instance instIsConnectedMonObjUnit {k : Type*} [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C] [HasKernels C]
    [Simple (𝟙_ C)] [FiniteDimensional k (𝟙_ C ⟶ 𝟙_ C)] :
    IsConnectedMonObj k (𝟙_ C) where
  one_ne_zero := id_ne_zero (𝟙_ C)
  bijective_smul_one := by
    have hbij := TauCeti.bijective_algebraMap_end_of_simple k (𝟙_ C)
    have hfac : (fun c : k ↦ c • (η[𝟙_ C] : 𝟙_ C ⟶ 𝟙_ C)) =
        End.asHom ∘ algebraMap k (End (𝟙_ C)) := by
      funext c
      exact (End.algebraMap_asHom c).symm
    rw [hfac]
    exact End.homEquiv.bijective.comp hbij

/-- Over a field `k` in a `k`-linear monoidal category with biadditive tensor product, if
`𝟙_ C ⟶ A` is finite-dimensional over `k`, then `A` is connected over `k` if and only if
`Module.finrank k (𝟙_ C ⟶ A) = 1`. -/
theorem isConnectedMonObj_iff_finrank_eq_one (k : Type*) [Field k] {C : Type u} [Category.{v} C]
    [MonoidalCategory C] [Preadditive C] [MonoidalPreadditive C] [Linear k C] (A : C)
    [_root_.CategoryTheory.MonObj A] [FiniteDimensional k (𝟙_ C ⟶ A)] :
    IsConnectedMonObj k A ↔ Module.finrank k (𝟙_ C ⟶ A) = 1 := by
  constructor
  · intro h
    let _ := h
    simpa using (IsConnectedMonObj.scalarEquiv k A).finrank_eq.symm
  · intro hfin
    have hnotZ : ¬ IsZero A := by
      intro hZ
      have hsub : Subsingleton (𝟙_ C ⟶ A) :=
        ⟨fun f g ↦ (hZ.eq_of_tgt f 0).trans (hZ.eq_of_tgt g 0).symm⟩
      rw [Module.finrank_zero_of_subsingleton] at hfin
      exact zero_ne_one hfin
    have hone : (η[A] : 𝟙_ C ⟶ A) ≠ 0 := (MonObj.one_ne_zero_iff_not_isZero A).mpr hnotZ
    let φ : k →ₗ[k] (𝟙_ C ⟶ A) := LinearMap.toSpanSingleton k (𝟙_ C ⟶ A) η[A]
    have hinj : Function.Injective φ := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro c hc
      by_contra hc0
      apply hone
      have hsmul : c • (η[A] : 𝟙_ C ⟶ A) = 0 := hc
      simpa [hc0] using congrArg (c⁻¹ • ·) hsmul
    have hbij : Function.Bijective φ :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (by simp [hfin])).mp hinj |> fun hsurj ↦ ⟨hinj, hsurj⟩
    exact ⟨hone, hbij⟩

/-- For a connected monoid object `A` over a field `k`, `𝟙_ C ⟶ A` is finite-dimensional of
dimension `1`. -/
theorem IsConnectedMonObj.finrank_hom_unit_eq_one (k : Type*) [Field k] {C : Type u}
    [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear k C] (A : C)
    [_root_.CategoryTheory.MonObj A] [IsConnectedMonObj k A] :
    Module.finrank k (𝟙_ C ⟶ A) = 1 := by
  simpa using (IsConnectedMonObj.scalarEquiv k A).finrank_eq.symm

end ConnectedMonObj

section SemisimpleAndRegularSimple

section SplitAndMultiplicity

/-- In a finite semisimple abelian monoidal category with simple unit `𝟙_ C`, the unit morphism
`η[A] : 𝟙_ C ⟶ A` of any connected monoid object `A` over `k` is a split monomorphism in `C`. -/
theorem IsConnectedMonObj.isSplitMono_one (k : Type w') [Semiring k]
    {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [Simple (𝟙_ C)] (A : C)
    [_root_.CategoryTheory.MonObj A] [h : IsConnectedMonObj k A] :
    IsSplitMono (η[A] : 𝟙_ C ⟶ A) :=
  TauCeti.isSplitMono_of_nonzero_from_simple h.one_ne_zero

/-- Over an algebraically closed field `k`, in a Hom-finite `k`-linear finite semisimple abelian
monoidal category with simple unit `𝟙_ C`, the decomposition multiplicity of `𝟙_ C` in any
connected monoid object `A` equals `1`. -/
theorem IsConnectedMonObj.simpleMultiplicities_tensorUnit (k : Type w') [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [Linear k C]
    [TauCeti.IsFiniteSemisimpleCategory C] [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]
    [Simple (𝟙_ C)] (A : C) [_root_.CategoryTheory.MonObj A] [IsConnectedMonObj k A] :
    TauCeti.simpleMultiplicities A (TauCeti.SimpleClasses.classOf (𝟙_ C)) = 1 := by
  rw [← TauCeti.finrank_hom_simple_eq_simpleMultiplicities k (𝟙_ C) A]
  exact IsConnectedMonObj.finrank_hom_unit_eq_one k A

end SplitAndMultiplicity

section SimpleRegular

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [Linear k C] [MonoidalLinear k C] [TauCeti.IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)]

/-- Over an algebraically closed field `k`, in a Hom-finite `k`-linear finite semisimple abelian
monoidal category, a separable monoid object `A` whose left multiplication functor `actionLeft C A`
preserves finite colimits is connected over `k` if and only if its regular module `Mod.regular A` is
a simple object of `Mod C A`. -/
theorem isConnectedMonObj_iff_simple_regular (A : C) [_root_.CategoryTheory.MonObj A]
    [IsSeparableMonObj A] [PreservesFiniteColimits (actionLeft C A)] :
    IsConnectedMonObj k A ↔ Simple (_root_.CategoryTheory.Mod.regular A) := by
  have hdim : Module.finrank k
      (_root_.CategoryTheory.Mod.regular A ⟶ _root_.CategoryTheory.Mod.regular A) =
      Module.finrank k (𝟙_ C ⟶ A) :=
    (Mod.regularHomLinearEquiv k A (_root_.CategoryTheory.Mod.regular A)).finrank_eq
  rw [isConnectedMonObj_iff_finrank_eq_one k A, ← hdim]
  constructor
  · intro hfin
    exact simple_of_finrank_end_eq_one k (_root_.CategoryTheory.Mod.regular A) hfin
  · intro hS
    let _ := hS
    exact _root_.CategoryTheory.finrank_endomorphism_simple_eq_one k
      (_root_.CategoryTheory.Mod.regular A)

/-- Specialization of `PaperLib.CategoryTheory.isConnectedMonObj_iff_simple_regular` to left-rigid
(in particular, rigid) categories, where `actionLeft C A` automatically preserves finite
colimits. -/
theorem isConnectedMonObj_iff_simple_regular_of_leftRigid [LeftRigidCategory C] (A : C)
    [_root_.CategoryTheory.MonObj A] [IsSeparableMonObj A] :
    IsConnectedMonObj k A ↔ Simple (_root_.CategoryTheory.Mod.regular A) :=
  isConnectedMonObj_iff_simple_regular k A

end SimpleRegular

end SemisimpleAndRegularSimple

section FrobeniusPerronRigidity

variable (k : Type w') [Field k] [IsAlgClosed k]
  {C : Type u} [Category.{v} C] [Abelian C] [MonoidalCategory C] [MonoidalPreadditive C]
  [RigidCategory C] [Linear k C] [MonoidalLinear k C] [TauCeti.IsFiniteSemisimpleCategory C]
  [∀ X Y : C, FiniteDimensional k (X ⟶ Y)] [Simple (𝟙_ C)]
  [EssentiallySmall.{w} C] [Finite (TauCeti.SimpleClasses C)]

/-- In a fusion category over an algebraically closed field `k`, every connected monoid object `A`
has Frobenius–Perron dimension at least `1`. -/
theorem one_le_frobeniusPerronDim_of_isConnectedMonObj (A : C) [_root_.CategoryTheory.MonObj A]
    [IsConnectedMonObj k A] :
    1 ≤ TauCeti.frobeniusPerronDim k A :=
  TauCeti.one_le_frobeniusPerronDim k (IsConnectedMonObj.not_isZero k A)

/-- **Frobenius–Perron unit rigidity for connected algebras**: in a fusion category over an
algebraically closed field `k`, a connected monoid object `A` satisfies
`TauCeti.frobeniusPerronDim k A = 1` if and only if its unit morphism `η[A] : 𝟙_ C ⟶ A` is an
isomorphism. -/
theorem frobeniusPerronDim_eq_one_iff_isIso_one (A : C) [_root_.CategoryTheory.MonObj A]
    [IsConnectedMonObj k A] :
    TauCeti.frobeniusPerronDim k A = 1 ↔ IsIso (η[A] : 𝟙_ C ⟶ A) := by
  constructor
  · intro hdim
    let _ : HasFiniteBiproducts C := Abelian.hasFiniteBiproducts
    have : IsSplitMono (η[A] : 𝟙_ C ⟶ A) := IsConnectedMonObj.isSplitMono_one k A
    let e : A ≅ 𝟙_ C ⊞ cokernel (η[A] : 𝟙_ C ⟶ A) :=
      biprod.uniqueUpToIso _ _
        (isBilimitBinaryBiconeOfIsSplitMonoOfCokernel (cokernelIsCokernel η[A]))
    have hadd : TauCeti.frobeniusPerronDim k A =
        1 + TauCeti.frobeniusPerronDim k (cokernel (η[A] : 𝟙_ C ⟶ A)) := by
      rw [TauCeti.frobeniusPerronDim_eq_of_iso k e, TauCeti.frobeniusPerronDim_biprod,
        TauCeti.frobeniusPerronDim_tensorUnit]
    have hcoker0 : TauCeti.frobeniusPerronDim k (cokernel (η[A] : 𝟙_ C ⟶ A)) = 0 := by linarith
    have hZ : IsZero (cokernel (η[A] : 𝟙_ C ⟶ A)) :=
      (TauCeti.frobeniusPerronDim_eq_zero_iff k _).mp hcoker0
    have : Epi (η[A] : 𝟙_ C ⟶ A) := Preadditive.epi_of_isZero_cokernel η[A] hZ
    exact isIso_of_mono_of_epi η[A]
  · intro hIso
    rw [← TauCeti.frobeniusPerronDim_eq_of_iso k (asIso (η[A] : 𝟙_ C ⟶ A)),
      TauCeti.frobeniusPerronDim_tensorUnit]

end FrobeniusPerronRigidity

end PaperLib.CategoryTheory

section SeparationWitnesses

namespace PaperLib.FGModuleCat

open _root_.CategoryTheory MonoidalCategory Limits MonObj
open PaperLib.CategoryTheory (IsSeparableMonObj IsFrobeniusMonObj IsConnectedMonObj
  isFrobeniusMonObj_iff isSeparableMonObj_iff_nonempty_casimirElement prodCasimirElement
  isConnectedMonObj_iff_finrank_eq_one)
open scoped MonObj ModObj ZeroObject
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

/-- Any `R`-coalgebra `A` that is finitely generated as an `R`-module defines an internal comonoid
object `FGModuleCat.of R A` in `FGModuleCat R`, with counit `Coalgebra.counit` and comultiplication
`Coalgebra.comul`. -/
@[expose, instance_reducible]
noncomputable def comonObjOfCoalgebra {R : Type u} [CommRing R] (A : Type u) [AddCommGroup A]
    [Module R A] [Coalgebra R A] [Module.Finite R A] :
    ComonObj (_root_.FGModuleCat.of R A) where
  counit := _root_.FGModuleCat.ofHom Coalgebra.counit
  comul := ObjectProperty.homMk (PaperLib.ModuleCat.comonObjOfCoalgebra A).comul
  counit_comul :=
    ObjectProperty.hom_ext _ (PaperLib.ModuleCat.comonObjOfCoalgebra A).counit_comul
  comul_counit :=
    ObjectProperty.hom_ext _ (PaperLib.ModuleCat.comonObjOfCoalgebra A).comul_counit
  comul_assoc := ObjectProperty.hom_ext _ (PaperLib.ModuleCat.comonObjOfCoalgebra A).comul_assoc

attribute [local instance] PaperLib.FGModuleCat.monObjOfAlgebra
  PaperLib.FGModuleCat.comonObjOfCoalgebra PaperLib.ModuleCat.monObjOfAlgebra
  PaperLib.ModuleCat.comonObjOfCoalgebra

/-- A finite `R`-algebra and `R`-coalgebra `A` is a Frobenius internal monoid object in
`FGModuleCat R` if and only if it is Frobenius in `ModuleCat R`. -/
theorem isFrobeniusMonObj_iff_moduleCat {R : Type u} [CommRing R] (A : Type u) [Ring A]
    [Algebra R A] [Coalgebra R A] [Module.Finite R A] :
    IsFrobeniusMonObj (_root_.FGModuleCat.of R A) ↔
      IsFrobeniusMonObj (_root_.ModuleCat.of R A) := by
  rw [isFrobeniusMonObj_iff, isFrobeniusMonObj_iff]
  exact ⟨congrArg InducedCategory.Hom.hom, fun h ↦ ObjectProperty.hom_ext _ h⟩

/-- The product algebra-coalgebra `ℚ × ℚ` is a Frobenius internal monoid object in
`FGModuleCat ℚ`. -/
theorem isFrobeniusMonObj_ratProd : IsFrobeniusMonObj (_root_.FGModuleCat.of ℚ (ℚ × ℚ)) :=
  (isFrobeniusMonObj_iff_moduleCat (ℚ × ℚ)).mpr PaperLib.CategoryTheory.isFrobeniusMonObj_ratProd

/-- Over `ℚ`, the product algebra `FGModuleCat.of ℚ (ℚ × ℚ)` is not connected: its unit space
`𝟙_ (FGModuleCat ℚ) ⟶ FGModuleCat.of ℚ (ℚ × ℚ)` is `2`-dimensional over `ℚ`. -/
theorem not_isConnectedMonObj_ratProd :
    ¬ IsConnectedMonObj ℚ (_root_.FGModuleCat.of ℚ (ℚ × ℚ)) := by
  rw [isConnectedMonObj_iff_finrank_eq_one ℚ (_root_.FGModuleCat.of ℚ (ℚ × ℚ))]
  have hdim :
      Module.finrank ℚ (𝟙_ (_root_.FGModuleCat.{0} ℚ) ⟶ _root_.FGModuleCat.of ℚ (ℚ × ℚ)) =
        2 := by
    rw [(_root_.FGModuleCat.tensorUnitHomLinearEquiv
      (_root_.FGModuleCat.of ℚ (ℚ × ℚ))).finrank_eq]
    change Module.finrank ℚ (ℚ × ℚ) = 2
    simp
  omega

/-- Negative connectedness witness in `FGModuleCat ℚ`: there exists a nontrivial internal
algebra-coalgebra object (`ℚ × ℚ`) that is both separable and Frobenius, yet not connected over
`ℚ`. -/
theorem exists_nontrivial_separable_frobenius_not_connected :
    ∃ (X : _root_.FGModuleCat.{0} ℚ) (instMon : MonObj X) (instComon : ComonObj X),
      Nontrivial X ∧ @IsSeparableMonObj _ _ _ X instMon ∧
        @IsFrobeniusMonObj _ _ _ X instMon instComon ∧
        ¬ @IsConnectedMonObj ℚ _ _ _ _ _ _ X instMon :=
  ⟨_root_.FGModuleCat.of ℚ (ℚ × ℚ), inferInstance, inferInstance, inferInstance,
    isSeparableMonObj_prod ℚ, isFrobeniusMonObj_ratProd, not_isConnectedMonObj_ratProd⟩

end PaperLib.FGModuleCat

namespace PaperLib.FDRep

open _root_.CategoryTheory MonoidalCategory Limits MonObj
open PaperLib.CategoryTheory (IsSeparableMonObj IsConnectedMonObj
  isSeparableMonObj_iff_nonempty_casimirElement prodCasimirElement)
open scoped MonObj ModObj ZeroObject
open scoped PaperLib.CategoryTheory.MonoidalCategory.MonoidalLeftAction
open scoped PaperLib.CategoryTheory.Mod

/-- The `ℚ`-linear representation of `Multiplicative (ZMod 2)` on `ℚ × ℚ` in which the nontrivial
group element swaps coordinates `(a, b) ↦ (b, a)`. -/
@[expose]
noncomputable def swapRep : Representation ℚ (Multiplicative (ZMod 2)) (ℚ × ℚ) where
  toFun g := if Multiplicative.toAdd g = 0 then 1 else (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
  map_one' := by simp
  map_mul' g h := by
    apply LinearMap.ext
    rintro ⟨a, b⟩
    rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      rcases h.eq_one_or_eq_ofAdd_one with rfl | rfl <;>
      simp [toAdd_mul, show ((1 : ZMod 2) + 1) = 0 from rfl]

/-- The bundled finite-dimensional `ℤ/2ℤ`-representation `ℚ × ℚ` with coordinate-swap action in
`FDRep ℚ (Multiplicative (ZMod 2))`. -/
noncomputable abbrev swapAlgFDRep : _root_.FDRep ℚ (Multiplicative (ZMod 2)) :=
  _root_.FDRep.of swapRep

/-- `PaperLib.FDRep.swapAlgFDRep` has a nontrivial underlying `ℚ`-vector space (`ℚ × ℚ`). -/
instance instNontrivialSwapAlgFDRep : Nontrivial swapAlgFDRep :=
  inferInstanceAs (Nontrivial (ℚ × ℚ))

section SwapAlgStructure

attribute [local instance] PaperLib.FGModuleCat.monObjOfAlgebra
  PaperLib.ModuleCat.monObjOfAlgebra

/-- The diagonal unit morphism `1 ↦ (1, 1)` as a `ℤ/2ℤ`-equivariant morphism
`𝟙_ (FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep`. -/
@[expose]
noncomputable def swapAlgOne :
    𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep where
  hom := η[_root_.FGModuleCat.of ℚ (ℚ × ℚ)]
  comm g := by
    apply _root_.FGModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change Algebra.linearMap ℚ (ℚ × ℚ) q = swapRep g (Algebra.linearMap ℚ (ℚ × ℚ) q)
    dsimp [swapRep]
    split_ifs <;> simp

/-- Componentwise multiplication `(a, b) * (c, d) = (a * c, b * d)` as a `ℤ/2ℤ`-equivariant
morphism `swapAlgFDRep ⊗ swapAlgFDRep ⟶ swapAlgFDRep`. -/
@[expose]
noncomputable def swapAlgMul :
    swapAlgFDRep ⊗ swapAlgFDRep ⟶ swapAlgFDRep where
  hom := μ[_root_.FGModuleCat.of ℚ (ℚ × ℚ)]
  comm g := by
    apply _root_.FGModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    rintro ⟨a, b⟩
    apply LinearMap.ext
    rintro ⟨c, d⟩
    change LinearMap.mul' ℚ (ℚ × ℚ) (swapRep g (a, b) ⊗ₜ[ℚ] swapRep g (c, d)) =
      swapRep g (LinearMap.mul' ℚ (ℚ × ℚ) ((a, b) ⊗ₜ[ℚ] (c, d)))
    dsimp [swapRep]
    split_ifs <;> simp

/-- Componentwise multiplication and diagonal unit `(1, 1)` are `ℤ/2ℤ`-equivariant under coordinate
swap, equipping `PaperLib.FDRep.swapAlgFDRep` with an internal monoid object structure in
`FDRep ℚ (Multiplicative (ZMod 2))`. -/
noncomputable instance instMonObjSwapAlgFDRep : MonObj swapAlgFDRep where
  one := swapAlgOne
  mul := swapAlgMul
  one_mul := by
    apply Action.hom_ext
    apply _root_.FGModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro r
    apply LinearMap.ext
    intro x
    let r' : ℚ := r
    let x' : ℚ × ℚ := x
    change algebraMap ℚ (ℚ × ℚ) r' * x' = r' • x'
    exact (Algebra.smul_def r' x').symm
  mul_one := by
    apply Action.hom_ext
    apply _root_.FGModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro r
    let x' : ℚ × ℚ := x
    let r' : ℚ := r
    change x' * algebraMap ℚ (ℚ × ℚ) r' = r' • x'
    exact (Algebra.commutes r' x').symm.trans (Algebra.smul_def r' x').symm
  mul_assoc := by
    apply Action.hom_ext
    apply _root_.FGModuleCat.hom_ext
    apply TensorProduct.ext_threefold
    intro a b c
    exact _root_.mul_assoc a b c

/-- The underlying `FGModuleCat ℚ` morphism of `η[swapAlgFDRep]` is
`η[FGModuleCat.of ℚ (ℚ × ℚ)]`. -/
@[simp, grind =]
theorem swapAlgFDRep_one_hom :
    (η[swapAlgFDRep] :
        𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep).hom =
      η[_root_.FGModuleCat.of ℚ (ℚ × ℚ)] :=
  rfl

/-- The underlying `FGModuleCat ℚ` morphism of `μ[swapAlgFDRep]` is
`μ[FGModuleCat.of ℚ (ℚ × ℚ)]`. -/
@[simp, grind =]
theorem swapAlgFDRep_mul_hom :
    (μ[swapAlgFDRep] : swapAlgFDRep ⊗ swapAlgFDRep ⟶ swapAlgFDRep).hom =
      μ[_root_.FGModuleCat.of ℚ (ℚ × ℚ)] :=
  rfl

/-- Evaluating the unit morphism `η[swapAlgFDRep]` on `q : ℚ` gives the diagonal pair `(q, q)`. -/
@[grind =]
theorem swapAlgFDRep_one_apply (q : ℚ) :
    (η[swapAlgFDRep] :
        𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep).hom.hom.hom q =
      (q, q) := by
  rw [swapAlgFDRep_one_hom, PaperLib.FGModuleCat.monObjOfAlgebra_one_hom]
  rfl

/-- `PaperLib.FDRep.swapAlgFDRep` is connected over `ℚ`: every `ℤ/2ℤ`-equivariant map `ℚ ⟶ ℚ × ℚ`
sends `1` to a swap-invariant pair `(a, a) = a • (1, 1)`. -/
instance instIsConnectedMonObjSwapAlgFDRep : IsConnectedMonObj ℚ swapAlgFDRep where
  one_ne_zero h0 := by
    have h1 :
        ((η[swapAlgFDRep] :
            𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep).hom.hom.hom
          (1 : ℚ)).1 = 0 := by
      rw [h0]
      rfl
    rw [swapAlgFDRep_one_apply] at h1
    exact one_ne_zero h1
  bijective_smul_one := by
    let ηSwap : 𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep := η[swapAlgFDRep]
    refine ⟨fun c₁ c₂ hc ↦ ?_, fun u ↦ ?_⟩
    · have h1 := congrArg
          (fun f : 𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep ↦
            (f.hom.hom.hom (1 : ℚ)).1) hc
      have hsmul (c : ℚ) : ((c • ηSwap).hom.hom.hom (1 : ℚ)).1 = c := by
        change (c • (ηSwap.hom.hom.hom (1 : ℚ))).1 = c
        rw [swapAlgFDRep_one_apply]
        simp
      exact (hsmul c₁).symm.trans (h1.trans (hsmul c₂))
    · let p : ℚ × ℚ := u.hom.hom.hom (1 : ℚ)
      refine ⟨p.1, ?_⟩
      let τ : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
      have hcomm := LinearMap.congr_fun (_root_.FDRep.hom_hom_hom_comm u τ) (1 : ℚ)
      have htriv :
          (𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2)))).ρ τ (1 : ℚ) = (1 : ℚ) := by
        rw [_root_.FDRep.tensorUnit_ρ, LinearMap.id_apply]
      simp only [LinearMap.comp_apply, htriv] at hcomm
      change p = swapRep τ p at hcomm
      have hp : p.1 = p.2 := by
        have hτ : swapRep τ p = (p.2, p.1) := rfl
        rw [hτ] at hcomm
        exact congrArg Prod.fst hcomm
      apply Action.hom_ext
      apply _root_.FGModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      let q' : ℚ := q
      have hq : q = q' • (1 : ℚ) := (mul_one q').symm
      rw [hq, map_smul, map_smul]
      have hL : (p.1 • ηSwap).hom.hom.hom (1 : ℚ) = p := by
        change p.1 • (ηSwap.hom.hom.hom (1 : ℚ)) = p
        rw [swapAlgFDRep_one_apply]
        ext
        · simp
        · simp [← hp]
      rw [hL]

private noncomputable def swapAlgCasimirHom :
    𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2))) ⟶ swapAlgFDRep ⊗ swapAlgFDRep where
  hom := ObjectProperty.homMk (prodCasimirElement ℚ).casimir
  comm g := by
    apply _root_.FGModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change (prodCasimirElement ℚ).casimir.hom q =
      TensorProduct.map (swapRep g) (swapRep g) ((prodCasimirElement ℚ).casimir.hom q)
    dsimp [swapRep]
    split_ifs
    · simp
    · let q' : ℚ := q
      have hq : q' = q' • (1 : ℚ) := (mul_one q').symm
      change (prodCasimirElement ℚ).casimir.hom q' =
        TensorProduct.map (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
          (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap ((prodCasimirElement ℚ).casimir.hom q')
      rw [hq, map_smul, map_smul]
      congr 1
      change (1 : ℚ) • ((1, 0) ⊗ₜ[ℚ] (1, 0) + (0, 1) ⊗ₜ[ℚ] (0, 1)) =
        TensorProduct.map (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
          (LinearEquiv.prodComm ℚ ℚ ℚ).toLinearMap
          ((1 : ℚ) • ((1, 0) ⊗ₜ[ℚ] (1, 0) + (0, 1) ⊗ₜ[ℚ] (0, 1)))
      simp [add_comm]

/-- `PaperLib.FDRep.swapAlgFDRep` is separable in `FDRep ℚ (Multiplicative (ZMod 2))`, witnessed by
the swap-invariant Casimir element `(1, 0) ⊗ (1, 0) + (0, 1) ⊗ (0, 1)`. -/
theorem isSeparableMonObj_swapAlgFDRep : IsSeparableMonObj swapAlgFDRep := by
  rw [isSeparableMonObj_iff_nonempty_casimirElement]
  refine ⟨{
    casimir := swapAlgCasimirHom
    casimir_mul := Action.hom_ext _ _ (ObjectProperty.hom_ext _ (prodCasimirElement ℚ).casimir_mul)
    comm := Action.hom_ext _ _ (ObjectProperty.hom_ext _ (prodCasimirElement ℚ).comm) }⟩

/-- The unit morphism `η[swapAlgFDRep]` is not an isomorphism in
`FDRep ℚ (Multiplicative (ZMod 2))`. -/
theorem not_isIso_one_swapAlgFDRep : ¬ IsIso η[swapAlgFDRep] := by
  intro hIso
  have hIsoV : IsIso (η[swapAlgFDRep].hom) :=
    inferInstanceAs (IsIso ((Action.forget _ _).map η[swapAlgFDRep]))
  have hIsoFG : IsIso (η[_root_.FGModuleCat.of ℚ (ℚ × ℚ)]) := by
    rwa [swapAlgFDRep_one_hom] at hIsoV
  have hIsoMod : IsIso (η[_root_.ModuleCat.of ℚ (ℚ × ℚ)]) :=
    inferInstanceAs
      (IsIso ((forget₂ (_root_.FGModuleCat ℚ) (_root_.ModuleCat ℚ)).map
        (η[_root_.FGModuleCat.of ℚ (ℚ × ℚ)])))
  exact PaperLib.CategoryTheory.not_isIso_one_ratProd hIsoMod

/-- `PaperLib.FDRep.swapAlgFDRep` is not isomorphic to the monoidal unit in
`FDRep ℚ (Multiplicative (ZMod 2))`, since their underlying `ℚ`-dimensions are `2` and `1`. -/
theorem isEmpty_iso_swapAlgFDRep_unit :
    IsEmpty (swapAlgFDRep ≅ 𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2)))) := by
  refine ⟨fun e ↦ ?_⟩
  have hdim := (_root_.FDRep.isoToLinearEquiv e).finrank_eq
  have hL : Module.finrank ℚ swapAlgFDRep = 2 := by
    change Module.finrank ℚ (ℚ × ℚ) = 2
    simp
  have hR : Module.finrank ℚ (𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2)))) = 1 := by
    change Module.finrank ℚ ℚ = 1
    simp
  omega

/-- Positive separation witness in `FDRep ℚ (Multiplicative (ZMod 2))`: there exists a nontrivial
connected separable monoid object (`swapAlgFDRep`) whose unit morphism is not an isomorphism and
which is not isomorphic to the monoidal unit. -/
theorem exists_nontrivial_connected_separable_not_iso_unit :
    ∃ A : Mon (_root_.FDRep ℚ (Multiplicative (ZMod 2))),
      Nontrivial A.X ∧
      IsConnectedMonObj ℚ A.X ∧
      IsSeparableMonObj A.X ∧
      ¬ IsIso η[A.X] ∧
      IsEmpty (A.X ≅ 𝟙_ (_root_.FDRep ℚ (Multiplicative (ZMod 2)))) :=
  ⟨Mon.mk swapAlgFDRep, inferInstance, inferInstance, isSeparableMonObj_swapAlgFDRep,
    not_isIso_one_swapAlgFDRep, isEmpty_iso_swapAlgFDRep_unit⟩

end SwapAlgStructure

end PaperLib.FDRep

end SeparationWitnesses
