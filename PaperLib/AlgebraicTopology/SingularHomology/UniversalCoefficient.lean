module

public import PaperLib.AlgebraicTopology.SingularHomology.ChainUniversalCoefficient
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Basic

import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import TauCeti.AlgebraicTopology.SimplicialSet.Homology.Pairing

/-!
# The Universal Coefficient Theorem for Singular Homology

Composing the algebraic chain universal coefficient comparison and `Tor_1` maps
(`PaperLib.AlgebraicTopology.SingularHomology.ChainUniversalCoefficient`) with the canonical
coefficient-tensoring chain isomorphism `C_•(X; R) ⊗_k M ≅ C_•(X; R ⊗_k M)` yields the
**Universal Coefficient Theorem** for singular homology of topological spaces over a commutative
ring `k` (see `PaperLib.AlgebraicTopology.SingularHomology.RelativeUniversalCoefficient` for the
relative theorem on pairs `(Y, B)` and
`PaperLib.AlgebraicTopology.SingularHomology.UniversalCoefficientTorsion` for the scalar
extension sequence, field dimension formula, and `S^2` / `ℝP^2` witnesses):

1. **Degree zero** (`TopCat.isIso_singularUniversalCoefficientMap_zero`,
   `TopCat.isIso_singularUniversalCoefficientUnitMap_zero`): for every topological space `X` and all
   `k`-modules `R` and `M`, `κ_0(X; R, M) : H_0(X; R) ⊗_k M ⟶ H_0(X; R ⊗_k M)` is a `k`-linear
   isomorphism, natural in `X`, `R`, and `M`.
2. **Hereditary coefficient rings** (`TopCat.singularUniversalCoefficientShortComplex_shortExact`,
   `TopCat.singularUniversalCoefficientUnitShortComplex_shortExact`,
   `TopCat.singularUniversalCoefficientSplitting`,
   `TopCat.singularUniversalCoefficientUnitSplitting`): when every `k`-module has projective
   dimension at most `1` (in particular over any principal ideal domain such as `ℤ` or a field), for
   every projective `k`-module `R` (and specialized at `R = k` via the left unitor `k ⊗_k M ≅ M`)
   there is a split short exact sequence
   `0 ⟶ H_{m+1}(X; k) ⊗_k M ⟶ H_{m+1}(X; M) ⟶ Tor_1^k(M, H_m(X; k)) ⟶ 0`, natural in continuous
   maps of spaces and `k`-linear maps of coefficients.
3. **Vanishing of `Tor_1`** (`TopCat.isIso_singularUniversalCoefficientUnitMap_one`,
   `TopCat.isIso_singularUniversalCoefficientUnitMap_succ_of_projective`,
   `TopCat.isIso_singularUniversalCoefficientUnitMap_succ_of_flat`): `H_0(X; k)` is free so
   `Tor_1^k(M, H_0(X; k)) = 0` and `κ_1 : H_1(X; k) ⊗_k M ⟶ H_1(X; M)` is an isomorphism; more
   generally `κ_{m+1}` is an isomorphism whenever `H_m(X; k)` is projective or `M` is flat.

## Main declarations

* `SSet.chainComplexTensorRightIso_hom_coeff_naturality`: coefficient naturality of
  `SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R` in `φ : R ⟶ R'` and `ψ : M ⟶ M'`.
* `TopCat.singularUniversalCoefficientMap`, `TopCat.singularUniversalCoefficientUnitMap`:
  singular universal coefficient comparison maps and their unit specializations at `R = k`.
* `TopCat.isIso_singularUniversalCoefficientMap_zero`,
  `TopCat.singularUniversalCoefficientZeroIso`,
  `TopCat.isIso_singularUniversalCoefficientUnitMap_zero`: unconditional degree-zero isomorphisms.
* `TopCat.singularUniversalCoefficientToTor`, `TopCat.singularUniversalCoefficientUnitToTor`,
  `TopCat.singularUniversalCoefficientShortComplex`,
  `TopCat.singularUniversalCoefficientUnitShortComplex`,
  `TopCat.singularUniversalCoefficientSplitting`,
  `TopCat.singularUniversalCoefficientUnitSplitting`,
  `TopCat.singularUniversalCoefficientUnitBiprodIso`: short exact universal coefficient sequences,
  their naturality morphisms, and splittings over hereditary rings.
* `TopCat.isIso_singularUniversalCoefficientUnitMap_one`,
  `TopCat.isIso_singularUniversalCoefficientUnitMap_succ_of_projective`,
  `TopCat.isIso_singularUniversalCoefficientUnitMap_succ_of_flat`: `Tor_1` vanishing and universal
  coefficient isomorphisms.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory AlgebraicTopology HomologicalComplex

universe u

namespace SSet

variable {k : Type u} [CommRing k]

/-- Coefficient naturality of `SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R` in both
`φ : R ⟶ R'` and `ψ : M ⟶ M'`. -/
@[reassoc]
lemma chainComplexTensorRightIso_hom_coeff_naturality {R R' M M' : ModuleCat.{u} k}
    (φ : R ⟶ R') (ψ : M ⟶ M') (Y : SSet.{u}) :
    (((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (((SSet.chainComplexFunctor _).map φ).app Y) ≫
      (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
        (Y.chainComplex R')) ≫
      (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R').hom.app Y =
    (SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app Y ≫
      ((SSet.chainComplexFunctor _).map (φ ⊗ₘ ψ)).app Y := by
  ext q : 1
  rw [← cancel_epi (((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app Y).f q)]
  refine SSet.chainComplex_hom_ext fun σ ↦ ?_
  simp only [comp_f, Category.assoc]
  change (Y.ιChainComplex σ ≫
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app Y).f q) ≫
    ((tensorRight M).map ((((SSet.chainComplexFunctor _).map φ).app Y).f q) ≫
      (((tensoringRight _).map ψ).app ((Y.chainComplex R').X q))) ≫
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R').hom.app Y).f q =
    (Y.ιChainComplex σ ≫
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app Y).f q) ≫
    ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app Y).f q ≫
      (((SSet.chainComplexFunctor _).map (φ ⊗ₘ ψ)).app Y).f q
  rw [SSet.ιChainComplex_chainComplexFunctorObjCompMapIso_inv_app_f Y (tensorRight M)]
  simp only [SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f_assoc,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f]
  change ((Y.ιChainComplex σ ▷ M) ≫ ((((SSet.chainComplexFunctor _).map φ).app Y).f q ▷ M) ≫
      ((Y.chainComplex R').X q ◁ ψ)) ≫
    ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R').hom.app Y).f q =
    (φ ⊗ₘ ψ) ≫ Y.ιChainComplex σ
  rw [← comp_whiskerRight_assoc, SSet.ιChainComplex_chainComplexFunctor_map_app_f,
    comp_whiskerRight_assoc, ← whisker_exchange, ← Category.assoc, ← tensorHom_def,
    Category.assoc]
  exact congrArg ((φ ⊗ₘ ψ) ≫ ·)
    (SSet.map_ιChainComplex_chainComplexFunctorObjCompMapIso_hom_app_f Y (tensorRight M') σ)

end SSet

/-! ### Universal Coefficient Theorem for Singular Homology (`TopCat`) -/

namespace TopCat

variable {k : Type u} [CommRing k]

section MapsAndDegreeZero

variable (X : TopCat.{u}) (R M : ModuleCat.{u} k)

/-- **Singular universal coefficient comparison map**
`κ_n(X; R, M) : H_n(X; R) ⊗_k M ⟶ H_n(X; R ⊗_k M)` for a topological space `X` and `k`-modules `R`
and `M`, obtained by composing `HomologicalComplex.chainUniversalCoefficientMap` with the chain
isomorphism `C_•(X; R) ⊗_k M ≅ C_•(X; R ⊗_k M)`. -/
def singularUniversalCoefficientMap (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).obj X ⊗ M ⟶
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (R ⊗ M)).obj X :=
  chainUniversalCoefficientMap ((toSSet.obj X).chainComplex R) M n ≫
    homologyMap ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app (toSSet.obj X)) n

/-- Definitional expansion of `TopCat.singularUniversalCoefficientMap`. -/
lemma singularUniversalCoefficientMap_def (n : ℕ) :
    singularUniversalCoefficientMap X R M n =
      chainUniversalCoefficientMap ((toSSet.obj X).chainComplex R) M n ≫
        homologyMap
          ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app (toSSet.obj X)) n :=
  (rfl)

/-- **Unit-specialized singular universal coefficient comparison map**
`κ_n(X; M) : H_n(X; k) ⊗_k M ⟶ H_n(X; M)`, obtained from `TopCat.singularUniversalCoefficientMap`
at `R = k` (`𝟙_ (ModuleCat.{u} k)`) via the left unitor `k ⊗_k M ≅ M`. -/
def singularUniversalCoefficientUnitMap (n : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).obj X ⊗ M ⟶
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).obj X :=
  singularUniversalCoefficientMap X (𝟙_ (ModuleCat.{u} k)) M n ≫
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).hom).app X

/-- Definitional expansion of `TopCat.singularUniversalCoefficientUnitMap`. -/
lemma singularUniversalCoefficientUnitMap_def (n : ℕ) :
    singularUniversalCoefficientUnitMap X M n =
      singularUniversalCoefficientMap X (𝟙_ (ModuleCat.{u} k)) M n ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).hom).app X :=
  (rfl)

/-- Naturality of `TopCat.singularUniversalCoefficientMap` in continuous maps `f : X ⟶ X'`. -/
@[reassoc]
theorem singularUniversalCoefficientMap_naturality {X X' : TopCat.{u}} (f : X ⟶ X')
    (R M : ModuleCat.{u} k) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map f ▷ M) ≫
        singularUniversalCoefficientMap X' R M n =
      singularUniversalCoefficientMap X R M n ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (R ⊗ M)).map f := by
  rw [singularUniversalCoefficientMap_def, singularUniversalCoefficientMap_def]
  have hchain : (((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (SSet.chainComplexMap (toSSet.map f) R)) ≫
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app (toSSet.obj X')) =
    ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app (toSSet.obj X)) ≫
      SSet.chainComplexMap (toSSet.map f) (R ⊗ M) :=
    (SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.naturality (toSSet.map f)
  have hhom : homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (SSet.chainComplexMap (toSSet.map f) R)) n ≫
      homologyMap ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app
        (toSSet.obj X')) n =
    homologyMap ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app
      (toSSet.obj X)) n ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (R ⊗ M)).map f := by
    rw [← homologyMap_comp, hchain]
    exact homologyMap_comp _ _ n
  have h1 := chainUniversalCoefficientMap_naturality_left
    (SSet.chainComplexMap (toSSet.map f) R) M n
  exact (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= hhom).trans (Category.assoc _ _ _).symm)))

/-- Naturality of `TopCat.singularUniversalCoefficientMap` in `k`-linear maps `φ : R ⟶ R'` and
`ψ : M ⟶ M'`. -/
@[reassoc]
theorem singularUniversalCoefficientMap_coeff_naturality (X : TopCat.{u})
    {R R' M M' : ModuleCat.{u} k} (φ : R ⟶ R') (ψ : M ⟶ M') (n : ℕ) :
    ((((singularHomologyFunctor (ModuleCat.{u} k) n).map φ).app X) ⊗ₘ ψ) ≫
        singularUniversalCoefficientMap X R' M' n =
      singularUniversalCoefficientMap X R M n ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map (φ ⊗ₘ ψ)).app X := by
  rw [singularUniversalCoefficientMap_def, singularUniversalCoefficientMap_def]
  have h1 := chainUniversalCoefficientMap_naturality
    (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map φ).app (toSSet.obj X)) ψ n
  have h2 := SSet.chainComplexTensorRightIso_hom_coeff_naturality φ ψ (toSSet.obj X)
  have hhom : homologyMap ((((tensorRight M).mapHomologicalComplex (.down ℕ)).map
        (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map φ).app (toSSet.obj X))) ≫
      (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
        ((toSSet.obj X).chainComplex R')) n ≫
      homologyMap ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R').hom.app
        (toSSet.obj X)) n =
    homologyMap ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app
      (toSSet.obj X)) n ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map (φ ⊗ₘ ψ)).app X := by
    change homologyMap _ n ≫ homologyMap _ n = _
    rw [← homologyMap_comp, h2]
    exact homologyMap_comp _ _ n
  exact (Category.assoc _ _ _).symm.trans ((h1 =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= hhom).trans (Category.assoc _ _ _).symm)))

/-- Naturality of `TopCat.singularUniversalCoefficientUnitMap` in both `f : X ⟶ X'` and
`ψ : M ⟶ M'`. -/
@[reassoc]
theorem singularUniversalCoefficientUnitMap_naturality {X X' : TopCat.{u}} (f : X ⟶ X')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (n : ℕ) :
    ((((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k))).map f) ⊗ₘ ψ) ≫
        singularUniversalCoefficientUnitMap X' M' n =
      singularUniversalCoefficientUnitMap X M n ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) n).map ψ).app X ≫
          ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M').map f := by
  rw [tensorHom_def, Category.assoc, singularUniversalCoefficientUnitMap_def,
    singularUniversalCoefficientUnitMap_def]
  have h1 := singularUniversalCoefficientMap_coeff_naturality X' (𝟙 (𝟙_ (ModuleCat.{u} k))) ψ n
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, id_tensorHom] at h1
  have hlu : (𝟙_ (ModuleCat.{u} k) ◁ ψ) ≫ (λ_ M').hom = (λ_ M).hom ≫ ψ :=
    MonoidalCategory.leftUnitor_naturality ψ
  have hmap :
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map (𝟙_ (ModuleCat.{u} k) ◁ ψ)).app X' ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M').hom).app X' =
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).hom).app X' ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map ψ).app X' := by
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hlu,
      CategoryTheory.Functor.map_comp, NatTrans.comp_app]
  have hnat_f :
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj (𝟙_ (ModuleCat.{u} k) ⊗ M)).map f ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).hom).app X' =
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).hom).app X ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).map f :=
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).hom).naturality f
  have hnat_ψ : ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M).map f ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map ψ).app X' =
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map ψ).app X ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).obj M').map f :=
    ((singularHomologyFunctor (ModuleCat.{u} k) n).map ψ).naturality f
  rw [reassoc_of% h1, hmap, singularUniversalCoefficientMap_naturality_assoc,
    reassoc_of% hnat_f, hnat_ψ, Category.assoc]

/-- **Universal Coefficient Theorem for singular homology in degree zero**: `κ_0(X; R, M)` is an
isomorphism for every space `X` and all `k`-modules `R` and `M`. -/
instance isIso_singularUniversalCoefficientMap_zero :
    IsIso (singularUniversalCoefficientMap X R M 0) := by
  rw [singularUniversalCoefficientMap_def]
  exact @IsIso.comp_isIso _ _ _ _ _
    (chainUniversalCoefficientMap ((toSSet.obj X).chainComplex R) M 0)
    (homologyMap
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app (toSSet.obj X)) 0)
    (isIso_chainUniversalCoefficientMap_zero ((toSSet.obj X).chainComplex R) M)
    ((homologyMapIso
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).app (toSSet.obj X)) 0).isIso_hom)

/-- Bundled degree-zero isomorphism `H_0(X; R) ⊗_k M ≅ H_0(X; R ⊗_k M)`. -/
def singularUniversalCoefficientZeroIso :
    ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj R).obj X ⊗ M ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (R ⊗ M)).obj X :=
  asIso (singularUniversalCoefficientMap X R M 0)

/-- **Unit-specialized degree-zero singular UCT isomorphism** `H_0(X; k) ⊗_k M ≅ H_0(X; M)`. -/
instance isIso_singularUniversalCoefficientUnitMap_zero :
    IsIso (singularUniversalCoefficientUnitMap X M 0) := by
  rw [singularUniversalCoefficientUnitMap_def]
  exact @IsIso.comp_isIso _ _ _ _ _
    (singularUniversalCoefficientMap X (𝟙_ (ModuleCat.{u} k)) M 0)
    (((singularHomologyFunctor (ModuleCat.{u} k) 0).map (λ_ M).hom).app X)
    (isIso_singularUniversalCoefficientMap_zero X (𝟙_ (ModuleCat.{u} k)) M)
    ((((singularHomologyFunctor (ModuleCat.{u} k) 0).mapIso (λ_ M)).app X).isIso_hom)

end MapsAndDegreeZero

section Hereditary

variable [∀ N : ModuleCat.{u} k, HasProjectiveDimensionLE N 1]

section ProjectiveR

variable (X : TopCat.{u}) (R M : ModuleCat.{u} k) [Module.Projective k R]

/-- Singular universal coefficient `Tor_1` morphism
`H_{m+1}(X; R ⊗_k M) ⟶ Tor_1^k(M, H_m(X; R))` over a hereditary commutative ring `k`. -/
def singularUniversalCoefficientToTor (m : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (R ⊗ M)).obj X ⟶
      ((Tor (ModuleCat.{u} k) 1).obj M).obj
        (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj X) :=
  homologyMap
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app (toSSet.obj X)) (m + 1) ≫
    chainUniversalCoefficientToTor ((toSSet.obj X).chainComplex R) M m

/-- Definitional expansion of `TopCat.singularUniversalCoefficientToTor`. -/
lemma singularUniversalCoefficientToTor_def (m : ℕ) :
    singularUniversalCoefficientToTor X R M m =
      homologyMap
          ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app (toSSet.obj X))
          (m + 1) ≫
        chainUniversalCoefficientToTor ((toSSet.obj X).chainComplex R) M m :=
  (rfl)

/-- The singular universal coefficient comparison map followed by the `Tor_1` projection
vanishes. -/
@[reassoc (attr := simp), grind =]
lemma singularUniversalCoefficientMap_comp_toTor (m : ℕ) :
    singularUniversalCoefficientMap X R M (m + 1) ≫
      singularUniversalCoefficientToTor X R M m = 0 := by
  rw [singularUniversalCoefficientMap_def, singularUniversalCoefficientToTor_def]
  have hiso : homologyMap
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app (toSSet.obj X)) (m + 1) ≫
      homologyMap
        ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app (toSSet.obj X)) (m + 1) =
      𝟙 _ := by
    rw [← homologyMap_comp, Iso.hom_inv_id_app, homologyMap_id]
  exact (Category.assoc _ _ _).trans
    ((_ ≫= (Category.assoc _ _ _).symm.trans ((hiso =≫ _).trans (Category.id_comp _))).trans
      (chainUniversalCoefficientMap_comp_toTor _ M m))

/-- Naturality of `TopCat.singularUniversalCoefficientToTor` in continuous maps `f : X ⟶ X'` and
`k`-linear maps `ψ : M ⟶ M'`. -/
@[reassoc]
theorem singularUniversalCoefficientToTor_naturality {X X' : TopCat.{u}} (f : X ⟶ X')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (R ◁ ψ)).app X ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (R ⊗ M')).map f) ≫
      singularUniversalCoefficientToTor X' R M' m =
    singularUniversalCoefficientToTor X R M m ≫
      ((Tor (ModuleCat.{u} k) 1).map ψ).app
        (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj X) ≫
      ((Tor (ModuleCat.{u} k) 1).obj M').map
        (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map f) := by
  rw [singularUniversalCoefficientToTor_def, singularUniversalCoefficientToTor_def]
  let Y := toSSet.obj X
  let Y' := toSSet.obj X'
  let α := SSet.chainComplexMap (toSSet.map f) R
  have h1 := chainUniversalCoefficientToTor_naturality (Y.chainComplex R) M α ψ m
  have hcomm_hom :
      (SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app Y ≫
        (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app Y ≫
          SSet.chainComplexMap (toSSet.map f) (R ⊗ M')) =
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
          (Y'.chainComplex R)) ≫
        (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R).hom.app Y' := by
    have hc := SSet.chainComplexTensorRightIso_hom_coeff_naturality (𝟙 R) ψ Y
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
      id_tensorHom] at hc
    have hsp : (((tensorRight M').mapHomologicalComplex (.down ℕ)).map α) ≫
        (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R).hom.app Y' =
      (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R).hom.app Y ≫
        SSet.chainComplexMap (toSSet.map f) (R ⊗ M') :=
      (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R).hom.naturality (toSSet.map f)
    have hnatψ : (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α) ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
          (Y'.chainComplex R) =
      (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ) (.down ℕ)).app
          (Y.chainComplex R) ≫
        (((tensorRight M').mapHomologicalComplex (.down ℕ)).map α) :=
      (NatTrans.mapHomologicalComplex ((tensoringRight (ModuleCat.{u} k)).map ψ)
        (.down ℕ)).naturality α
    rw [hnatψ, Category.assoc, hsp, reassoc_of% hc]
  have hcomm : (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app Y ≫
        SSet.chainComplexMap (toSSet.map f) (R ⊗ M')) ≫
      (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R).inv.app Y' =
    (SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app Y ≫
      (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
          (Y'.chainComplex R)) := by
    let eM := (SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).app Y
    let eM' := (SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R).app Y'
    exact (eM'.comp_inv_eq).mpr (((eM.eq_inv_comp).mpr hcomm_hom).trans (Category.assoc _ _ _).symm)
  have hhom : (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (R ◁ ψ)).app X ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (R ⊗ M')).map f) ≫
      homologyMap ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M') R).inv.app Y') (m + 1) =
    homologyMap ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app Y) (m + 1) ≫
      homologyMap (((tensorRight M).mapHomologicalComplex (.down ℕ)).map α ≫
        (NatTrans.mapHomologicalComplex ((tensoringRight _).map ψ) (.down ℕ)).app
          (Y'.chainComplex R)) (m + 1) := by
    have hlhs : ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (R ◁ ψ)).app X ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (R ⊗ M')).map f =
      homologyMap (((SSet.chainComplexFunctor (ModuleCat.{u} k)).map (R ◁ ψ)).app Y ≫
        SSet.chainComplexMap (toSSet.map f) (R ⊗ M')) (m + 1) :=
      (homologyMap_comp _ _ (m + 1)).symm
    rw [hlhs]
    exact (homologyMap_comp _ _ (m + 1)).symm.trans
      ((congrArg (homologyMap · (m + 1)) hcomm).trans (homologyMap_comp _ _ (m + 1)))
  exact (Category.assoc _ _ _).symm.trans ((hhom =≫ _).trans
    ((Category.assoc _ _ _).trans ((_ ≫= h1).trans (Category.assoc _ _ _).symm)))

/-- The **singular universal coefficient short complex**
`H_{m+1}(X; R) ⊗_k M ⟶ H_{m+1}(X; R ⊗_k M) ⟶ Tor_1^k(M, H_m(X; R))`. -/
abbrev singularUniversalCoefficientShortComplex (m : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (singularUniversalCoefficientMap X R M (m + 1))
    (singularUniversalCoefficientToTor X R M m)
    (singularUniversalCoefficientMap_comp_toTor X R M m)

/-- Isomorphism between the algebraic universal coefficient short complex of `C_•(X; R)` and
`TopCat.singularUniversalCoefficientShortComplex`. -/
private def chainIsoSingularUniversalCoefficientShortComplex (m : ℕ) :
    chainUniversalCoefficientShortComplex ((toSSet.obj X).chainComplex R) M m ≅
      singularUniversalCoefficientShortComplex X R M m :=
  let e : (((tensorRight M).mapHomologicalComplex (.down ℕ)).obj
      ((toSSet.obj X).chainComplex R)).homology (m + 1) ≅
    ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (R ⊗ M)).obj X :=
    homologyMapIso
      ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).app (toSSet.obj X)) (m + 1)
  ShortComplex.isoMk (Iso.refl _) e (Iso.refl _)
    (Category.id_comp _).symm
    ((Category.assoc _ _ _).symm.trans
      ((e.hom_inv_id =≫ _).trans ((Category.id_comp _).trans (Category.comp_id _).symm)))

/-- **Universal Coefficient Theorem for singular homology** (projective `R` over a hereditary
commutative ring `k`): `0 ⟶ H_{m+1}(X; R) ⊗_k M ⟶ H_{m+1}(X; R ⊗_k M) ⟶ Tor_1^k(M, H_m(X; R)) ⟶ 0`
is short exact. -/
theorem singularUniversalCoefficientShortComplex_shortExact (m : ℕ) :
    (singularUniversalCoefficientShortComplex X R M m).ShortExact :=
  ShortComplex.shortExact_of_iso
    (chainIsoSingularUniversalCoefficientShortComplex X R M m)
    (chainUniversalCoefficientShortComplex_shortExact ((toSSet.obj X).chainComplex R) M m)

/-- `TopCat.singularUniversalCoefficientMap` is a split monomorphism when `R` is projective over a
hereditary commutative ring `k`. -/
theorem isSplitMono_singularUniversalCoefficientMap (n : ℕ) :
    IsSplitMono (singularUniversalCoefficientMap X R M n) := by
  obtain ⟨⟨r, hr⟩⟩ :=
    (isSplitMono_chainUniversalCoefficientMap ((toSSet.obj X).chainComplex R) M n).exists_splitMono
  refine .mk' ⟨homologyMap
    ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app (toSSet.obj X)) n ≫ r, ?_⟩
  rw [singularUniversalCoefficientMap_def]
  have hiso : homologyMap
        ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).hom.app (toSSet.obj X)) n ≫
      homologyMap
        ((SSet.chainComplexFunctorObjCompMapIso (tensorRight M) R).inv.app (toSSet.obj X)) n =
      𝟙 _ := by
    rw [← homologyMap_comp, Iso.hom_inv_id_app, homologyMap_id]
  exact (Category.assoc _ _ _).trans
    ((_ ≫= (Category.assoc _ _ _).symm.trans ((hiso =≫ _).trans (Category.id_comp _))).trans hr)

/-- **Splitting of the singular universal coefficient sequence** for projective `R` over a
hereditary commutative ring `k`. -/
def singularUniversalCoefficientSplitting (m : ℕ) :
    (singularUniversalCoefficientShortComplex X R M m).Splitting :=
  have := isSplitMono_singularUniversalCoefficientMap X R M (m + 1)
  .ofExactOfRetraction _ (singularUniversalCoefficientShortComplex_shortExact X R M m).exact
    (retraction (singularUniversalCoefficientMap X R M (m + 1))) (IsSplitMono.id _)
    (singularUniversalCoefficientShortComplex_shortExact X R M m).epi_g

/-- Morphism of singular universal coefficient short complexes induced by `f : X ⟶ X'` and
`ψ : M ⟶ M'`. -/
def singularUniversalCoefficientShortComplexMap {X X' : TopCat.{u}} (f : X ⟶ X')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    singularUniversalCoefficientShortComplex X R M m ⟶
      singularUniversalCoefficientShortComplex X' R M' m where
  τ₁ := (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj R).map f) ⊗ₘ ψ
  τ₂ := ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (R ◁ ψ)).app X ≫
    ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (R ⊗ M')).map f
  τ₃ := ((Tor (ModuleCat.{u} k) 1).map ψ).app
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).obj X) ≫
    ((Tor (ModuleCat.{u} k) 1).obj M').map
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj R).map f)
  comm₁₂ := by
    rw [tensorHom_def, Category.assoc]
    have h1 := singularUniversalCoefficientMap_coeff_naturality X' (𝟙 R) ψ (m + 1)
    simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, id_tensorHom] at h1
    rw [h1, singularUniversalCoefficientMap_naturality_assoc]
    congr 1
    exact ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (R ◁ ψ)).naturality f
  comm₂₃ := singularUniversalCoefficientToTor_naturality R f ψ m

end ProjectiveR

section UnitR

variable (X : TopCat.{u}) (M : ModuleCat.{u} k)

/-- Unit-specialized singular universal coefficient `Tor_1` morphism
`H_{m+1}(X; M) ⟶ Tor_1^k(M, H_m(X; k))` via `(λ_ M).inv : M ⟶ k ⊗_k M`. -/
def singularUniversalCoefficientUnitToTor (m : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj M).obj X ⟶
      ((Tor (ModuleCat.{u} k) 1).obj M).obj
        (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X) :=
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
  ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (λ_ M).inv).app X ≫
    singularUniversalCoefficientToTor X (𝟙_ (ModuleCat.{u} k)) M m

/-- Definitional expansion of `TopCat.singularUniversalCoefficientUnitToTor`. -/
lemma singularUniversalCoefficientUnitToTor_def (m : ℕ) :
    singularUniversalCoefficientUnitToTor X M m =
      have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
      ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (λ_ M).inv).app X ≫
        singularUniversalCoefficientToTor X (𝟙_ (ModuleCat.{u} k)) M m :=
  (rfl)

/-- The unit-specialized singular universal coefficient comparison map followed by the `Tor_1`
projection vanishes. -/
@[reassoc (attr := simp), grind =]
lemma singularUniversalCoefficientUnitMap_comp_toTor (m : ℕ) :
    singularUniversalCoefficientUnitMap X M (m + 1) ≫
      singularUniversalCoefficientUnitToTor X M m = 0 := by
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
  rw [singularUniversalCoefficientUnitMap_def, singularUniversalCoefficientUnitToTor_def,
    Category.assoc, ← Category.assoc (((singularHomologyFunctor _ _).map (λ_ M).hom).app X),
    ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp,
    singularUniversalCoefficientMap_comp_toTor]

/-- Naturality of `TopCat.singularUniversalCoefficientUnitToTor` in `f : X ⟶ X'` and
`ψ : M ⟶ M'`. -/
@[reassoc]
theorem singularUniversalCoefficientUnitToTor_naturality {X X' : TopCat.{u}} (f : X ⟶ X')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map ψ).app X ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj M').map f) ≫
      singularUniversalCoefficientUnitToTor X' M' m =
    singularUniversalCoefficientUnitToTor X M m ≫
      ((Tor (ModuleCat.{u} k) 1).map ψ).app
        (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X) ≫
      ((Tor (ModuleCat.{u} k) 1).obj M').map
        (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).map f) := by
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
  rw [singularUniversalCoefficientUnitToTor_def, singularUniversalCoefficientUnitToTor_def]
  have hlu : ψ ≫ (λ_ M').inv = (λ_ M).inv ≫ (𝟙_ (ModuleCat.{u} k) ◁ ψ) :=
    MonoidalCategory.leftUnitor_inv_naturality ψ
  have hstep : (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map ψ).app X ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj M').map f) ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (λ_ M').inv).app X' =
    ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (λ_ M).inv).app X ≫
      (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map
          (𝟙_ (ModuleCat.{u} k) ◁ ψ)).app X ≫
        ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj
          (𝟙_ (ModuleCat.{u} k) ⊗ M')).map f) := by
    rw [Category.assoc,
      ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (λ_ M').inv).naturality f,
      ← Category.assoc, ← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, hlu,
      CategoryTheory.Functor.map_comp, NatTrans.comp_app, Category.assoc]
  exact (Category.assoc _ _ _).symm.trans ((hstep =≫ _).trans
    ((Category.assoc _ _ _).trans
      ((_ ≫= singularUniversalCoefficientToTor_naturality (𝟙_ (ModuleCat.{u} k)) f ψ m).trans
        (Category.assoc _ _ _).symm)))

/-- The **unit-specialized singular universal coefficient short complex**
`H_{m+1}(X; k) ⊗_k M ⟶ H_{m+1}(X; M) ⟶ Tor_1^k(M, H_m(X; k))`. -/
abbrev singularUniversalCoefficientUnitShortComplex (m : ℕ) : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (singularUniversalCoefficientUnitMap X M (m + 1))
    (singularUniversalCoefficientUnitToTor X M m)
    (singularUniversalCoefficientUnitMap_comp_toTor X M m)

/-- Isomorphism between `TopCat.singularUniversalCoefficientShortComplex X (𝟙_ (ModuleCat k)) M m`
and `TopCat.singularUniversalCoefficientUnitShortComplex X M m` via `λ_ M`. -/
private def singularUniversalCoefficientIsoUnitShortComplex (m : ℕ) :
    have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
    singularUniversalCoefficientShortComplex X (𝟙_ (ModuleCat.{u} k)) M m ≅
      singularUniversalCoefficientUnitShortComplex X M m :=
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
  ShortComplex.isoMk (Iso.refl _)
    (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).mapIso (λ_ M)).app X)
    (Iso.refl _)
    (Category.id_comp _).symm
    (by
      dsimp only [singularUniversalCoefficientUnitShortComplex]
      rw [singularUniversalCoefficientUnitToTor_def, Iso.refl_hom, Category.comp_id]
      have hiso :
          (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).mapIso (λ_ M)).app X).hom ≫
            ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (λ_ M).inv).app X = 𝟙 _ := by
        change ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map (λ_ M).hom).app X ≫ _ = 𝟙 _
        rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app]
      exact (Category.assoc _ _ _).symm.trans ((hiso =≫ _).trans (Category.id_comp _)))

/-- **Universal Coefficient Theorem for singular homology** (`R = k` over a hereditary commutative
ring `k`): `0 ⟶ H_{m+1}(X; k) ⊗_k M ⟶ H_{m+1}(X; M) ⟶ Tor_1^k(M, H_m(X; k)) ⟶ 0` is short exact. -/
theorem singularUniversalCoefficientUnitShortComplex_shortExact (m : ℕ) :
    (singularUniversalCoefficientUnitShortComplex X M m).ShortExact :=
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
  ShortComplex.shortExact_of_iso
    (singularUniversalCoefficientIsoUnitShortComplex X M m)
    (singularUniversalCoefficientShortComplex_shortExact X (𝟙_ (ModuleCat.{u} k)) M m)

/-- Morphism of unit-specialized singular universal coefficient short complexes induced by
`f : X ⟶ X'` and `ψ : M ⟶ M'`, expressing joint naturality in spaces and coefficients. -/
def singularUniversalCoefficientUnitShortComplexMap {X X' : TopCat.{u}} (f : X ⟶ X')
    {M M' : ModuleCat.{u} k} (ψ : M ⟶ M') (m : ℕ) :
    singularUniversalCoefficientUnitShortComplex X M m ⟶
      singularUniversalCoefficientUnitShortComplex X' M' m where
  τ₁ := (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj
    (𝟙_ (ModuleCat.{u} k))).map f) ⊗ₘ ψ
  τ₂ := ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).map ψ).app X ≫
    ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj M').map f
  τ₃ := ((Tor (ModuleCat.{u} k) 1).map ψ).app
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X) ≫
    ((Tor (ModuleCat.{u} k) 1).obj M').map
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).map f)
  comm₁₂ := singularUniversalCoefficientUnitMap_naturality f ψ (m + 1)
  comm₂₃ := singularUniversalCoefficientUnitToTor_naturality f ψ m

/-- `TopCat.singularUniversalCoefficientUnitMap` is a split monomorphism in every degree over a
hereditary commutative ring `k`. -/
theorem isSplitMono_singularUniversalCoefficientUnitMap (n : ℕ) :
    IsSplitMono (singularUniversalCoefficientUnitMap X M n) := by
  have : Module.Projective k (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Module.Projective k k)
  obtain ⟨⟨r, hr⟩⟩ :=
    (isSplitMono_singularUniversalCoefficientMap X (𝟙_ (ModuleCat.{u} k)) M n).exists_splitMono
  refine .mk' ⟨((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).inv).app X ≫ r, ?_⟩
  rw [singularUniversalCoefficientUnitMap_def]
  have hiso : ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).hom).app X ≫
      ((singularHomologyFunctor (ModuleCat.{u} k) n).map (λ_ M).inv).app X = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, NatTrans.id_app]
  exact (Category.assoc _ _ _).trans
    ((_ ≫= (Category.assoc _ _ _).symm.trans ((hiso =≫ _).trans (Category.id_comp _))).trans hr)

/-- **Splitting of the unit-specialized singular universal coefficient sequence** over a hereditary
commutative ring `k`. -/
def singularUniversalCoefficientUnitSplitting (m : ℕ) :
    (singularUniversalCoefficientUnitShortComplex X M m).Splitting :=
  have := isSplitMono_singularUniversalCoefficientUnitMap X M (m + 1)
  .ofExactOfRetraction _ (singularUniversalCoefficientUnitShortComplex_shortExact X M m).exact
    (retraction (singularUniversalCoefficientUnitMap X M (m + 1))) (IsSplitMono.id _)
    (singularUniversalCoefficientUnitShortComplex_shortExact X M m).epi_g

/-- Direct-sum decomposition `H_{m+1}(X; M) ≅ (H_{m+1}(X; k) ⊗_k M) ⊞ Tor_1^k(M, H_m(X; k))`. -/
def singularUniversalCoefficientUnitBiprodIso (m : ℕ) :
    ((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj M).obj X ≅
      (((singularHomologyFunctor (ModuleCat.{u} k) (m + 1)).obj (𝟙_ (ModuleCat.{u} k))).obj X ⊗ M) ⊞
        ((Tor (ModuleCat.{u} k) 1).obj M).obj
          (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X) :=
  (singularUniversalCoefficientUnitSplitting X M m).isoBinaryBiproduct

end UnitR

end Hereditary

/-! ### Vanishing of `Tor_1` and Degree-One / Projective / Flat Isomorphisms -/

section TorVanishing

variable (X : TopCat.{u}) (M : ModuleCat.{u} k)

/-- Whenever `M` is a flat `k`-module, `Tor_1^k(M, H_m(X; k)) = 0`. -/
theorem isZero_tor_one_singularHomology_of_flat [Module.Flat k M] (m : ℕ) :
    IsZero (((Tor (ModuleCat.{u} k) 1).obj M).obj
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X)) := by
  have : ((tensoringLeft (ModuleCat.{u} k)).obj M).PreservesHomology :=
    Functor.preservesHomology_of_map_exact _ fun S hS ↦
      Module.Flat.lTensor_shortComplex_exact M S hS
  exact Functor.isZero_leftDerived_succ _ _ 0

/-- Because `H_0(X; k) ≅ ⨁_{π_0(X)} k` is a free `k`-module, `Tor_1^k(M, H_0(X; k)) = 0` for every
topological space `X` and every `k`-module `M`. -/
theorem isZero_tor_one_singularHomology_zero :
    IsZero (((Tor (ModuleCat.{u} k) 1).obj M).obj
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ (ModuleCat.{u} k))).obj X)) := by
  have : Projective (𝟙_ (ModuleCat.{u} k)) := inferInstanceAs (Projective (ModuleCat.of k k))
  have : Projective
      (((singularHomologyFunctor (ModuleCat.{u} k) 0).obj (𝟙_ (ModuleCat.{u} k))).obj X) :=
    Projective.of_iso (X.singularHomology₀Iso (𝟙_ (ModuleCat.{u} k))).symm inferInstance
  exact CategoryTheory.isZero_Tor_succ_of_projective (ModuleCat.{u} k) M _ 0

end TorVanishing

section HereditaryTorVanishing

variable [∀ N : ModuleCat.{u} k, HasProjectiveDimensionLE N 1]
  (X : TopCat.{u}) (M : ModuleCat.{u} k)

/-- If the `Tor_1` term `Tor_1^k(M, H_m(X; k))` vanishes over a hereditary commutative ring `k`,
then `κ_{m+1}(X; M) : H_{m+1}(X; k) ⊗_k M ⟶ H_{m+1}(X; M)` is an isomorphism. -/
theorem isIso_singularUniversalCoefficientUnitMap_succ_of_isZero_tor (m : ℕ)
    (hTor : IsZero (((Tor (ModuleCat.{u} k) 1).obj M).obj
      (((singularHomologyFunctor (ModuleCat.{u} k) m).obj (𝟙_ (ModuleCat.{u} k))).obj X))) :
    IsIso (singularUniversalCoefficientUnitMap X M (m + 1)) := by
  have hSE := singularUniversalCoefficientUnitShortComplex_shortExact X M m
  have hmono : Mono (singularUniversalCoefficientUnitMap X M (m + 1)) := hSE.mono_f
  have hepi : Epi (singularUniversalCoefficientUnitMap X M (m + 1)) :=
    hSE.exact.epi_f (hTor.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- **Universal Coefficient Theorem with projective `H_m(X; k)`**: over a hereditary commutative
ring `k`, whenever `H_m(X; k)` is projective, `Tor_1^k(M, H_m(X; k)) = 0`
(`CategoryTheory.isZero_Tor_succ_of_projective`) and
`κ_{m+1}(X; M) : H_{m+1}(X; k) ⊗_k M ⟶ H_{m+1}(X; M)` is an isomorphism for every `k`-module `M`. -/
theorem isIso_singularUniversalCoefficientUnitMap_succ_of_projective (m : ℕ)
    [Projective (((singularHomologyFunctor (ModuleCat.{u} k) m).obj
      (𝟙_ (ModuleCat.{u} k))).obj X)] :
    IsIso (singularUniversalCoefficientUnitMap X M (m + 1)) :=
  isIso_singularUniversalCoefficientUnitMap_succ_of_isZero_tor X M m
    (CategoryTheory.isZero_Tor_succ_of_projective (ModuleCat.{u} k) M _ 0)

/-- **Universal Coefficient Theorem for flat coefficients**: over a hereditary commutative ring `k`,
whenever `M` is flat over `k`, `κ_{m+1}(X; M) : H_{m+1}(X; k) ⊗_k M ⟶ H_{m+1}(X; M)` is an
isomorphism in every positive degree. -/
theorem isIso_singularUniversalCoefficientUnitMap_succ_of_flat [Module.Flat k M] (m : ℕ) :
    IsIso (singularUniversalCoefficientUnitMap X M (m + 1)) :=
  isIso_singularUniversalCoefficientUnitMap_succ_of_isZero_tor X M m
    (isZero_tor_one_singularHomology_of_flat X M m)

/-- **Universal degree-one isomorphism**: over a hereditary commutative ring `k`,
`κ_1(X; M) : H_1(X; k) ⊗_k M ⟶ H_1(X; M)` is a natural isomorphism for every topological space `X`
and every `k`-module `M`. -/
instance isIso_singularUniversalCoefficientUnitMap_one :
    IsIso (singularUniversalCoefficientUnitMap X M 1) :=
  isIso_singularUniversalCoefficientUnitMap_succ_of_isZero_tor X M 0
    (isZero_tor_one_singularHomology_zero X M)

/-- Bundled degree-one singular UCT isomorphism `H_1(X; k) ⊗_k M ≅ H_1(X; M)`. -/
def singularUniversalCoefficientUnitOneIso :
    ((singularHomologyFunctor (ModuleCat.{u} k) 1).obj (𝟙_ (ModuleCat.{u} k))).obj X ⊗ M ≅
      ((singularHomologyFunctor (ModuleCat.{u} k) 1).obj M).obj X :=
  asIso (singularUniversalCoefficientUnitMap X M 1)

end HereditaryTorVanishing

end TopCat
