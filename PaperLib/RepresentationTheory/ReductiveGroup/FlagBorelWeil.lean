module

public import Mathlib.Algebra.DirectSum.Internal
public import Mathlib.RingTheory.Bialgebra.GroupLike
public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.StandardComodule
public import TauCeti.Algebra.Coalgebra.Comodule.Induced
public import TauCeti.LinearAlgebra.RootSystem.Coxeter.Presentation
public import TauCeti.LinearAlgebra.RootSystem.FundamentalDomain
public import TauCeti.LinearAlgebra.RootSystem.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Positive
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.A
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.Braid
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Demazure.LongestElement
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Integral
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Sign
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Vector

import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.HopfAlgebra.GroupLike
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Yoneda
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Basic
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Borel.Geometry
import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.RootSubgroup.Invariants
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Algebra.MvPolynomial.Fin.Two
import TauCeti.LinearAlgebra.RootSystem.Coxeter.Length
import TauCeti.LinearAlgebra.RootSystem.Flip
import TauCeti.LinearAlgebra.RootSystem.Reduced
import TauCeti.LinearAlgebra.RootSystem.Weyl.Chamber

/-!
# Weight Line Comodules, Cox--Plücker Algebras, and Borel--Weil--Bott Theory

This module develops rank-one group-like character comodules, semi-invariant coordinate submodules,
induced costandard global-section modules, Frobenius reciprocity, Cox--Plücker graded
multiplication, the characteristic-free rank-one Borel--Weil theorem on `SL₂`, integral Demazure
operators `D_w` on arbitrary finite reduced integral root data, the Weyl character and dimension
formulas, Bott's shifted-Weyl reflection laws, the exact singular-wall vanishing criterion, and
the Borel--Weil--Bott chamber dichotomy under standard Lean axioms.

## Main declarations

* `Bialgebra.CharacterComodule`, `Bialgebra.CharacterComodule.equivR`,
  `Bialgebra.CharacterComodule.instComodule`, `Bialgebra.semiInvariantSubmodule`,
  `Bialgebra.mul_mem_semiInvariantSubmodule`, `Bialgebra.instGradedMonoidSemiInvariantSubmodule`,
  `Bialgebra.costandardModule`, `Bialgebra.costandardSemiInvariantEquiv`,
  `Bialgebra.costandardFrobeniusEquiv`.
* `Matrix.SpecialLinearGroup.sl2Entry`, `Matrix.SpecialLinearGroup.sl2BorelFundWeight`,
  `Matrix.SpecialLinearGroup.sl2BorelWeight`,
  `Matrix.SpecialLinearGroup.semiInvariantSubmodule_sl2BorelWeight_eq_bot_of_neg`,
  `Matrix.SpecialLinearGroup.costandardModule_sl2BorelWeight_eq_bot_of_neg`,
  `Matrix.SpecialLinearGroup.sl2SemiInvariantHomogeneousEquiv`,
  `Matrix.SpecialLinearGroup.sl2CostandardHomogeneousEquiv`,
  `Matrix.SpecialLinearGroup.finrank_costandardModule_sl2BorelWeight`.
* `RootPairing.weightAugmentation`, `RootPairing.augmentation_demazureOperator_single`,
  `RootPairing.demazureOperator_idempotent`.
* `RootPairing.intDotAction`, `RootPairing.demazureWordOperator`,
  `RootPairing.demazureWordOperator_eq_prod_map_of_isReduced`,
  `RootPairing.demazureWordOperator_braid`, `RootPairing.weylCharacter`,
  `RootPairing.weylDenominator_mul_weylCharacter`, `RootPairing.isWeylInvariant_weylCharacter`,
  `RootPairing.prod_height_flip_mul_weightAugmentation_weylCharacter`,
  `RootPairing.weylDimensionFormula`, `RootPairing.weylDimensionFormula_of_weylVector`,
  `RootPairing.weightAugmentation_weylCharacter_pos_of_mem_dominantChamber`,
  `RootPairing.weylCharacter_intDotAction`,
  `RootPairing.weightAugmentation_weylCharacter_intDotAction`,
  `RootPairing.weylCharacter_eq_zero_iff`,
  `RootPairing.weightAugmentation_weylCharacter_eq_zero_iff`,
  `RootPairing.borelWeilBott_dichotomy`.
* `Matrix.SpecialLinearGroup.typeAOne_demazure_eulerChar`,
  `Matrix.SpecialLinearGroup.typeAOne_demazure_eulerChar_eq_finrank_costandard`,
  `Matrix.SpecialLinearGroup.typeAOne_demazure_eulerChar_neg_of_lt_neg_one`.
-/

public section

open scoped TensorProduct DirectSum

/-! ### 1. Weight Line Comodules, Costandard Modules `∇_B^G(χ)`, and Cox--Plücker Algebra -/

namespace Bialgebra

section CostandardAndCoxPlucker

open TauCeti TauCeti.Comodule

universe u v w y

variable {R : Type u} {H : Type v} {D : Type w}
variable [CommRing R] [CommRing H] [Bialgebra R H] [CommRing D] [Bialgebra R D]

/-- The rank-one character `D`-comodule `𝓞_χ` attached to `χ : GroupLike R D`, realized as a type
copy of `R` with right coaction `r ↦ r ⊗ₜ[R] (χ : D)`. -/
@[expose] def CharacterComodule (_χ : GroupLike R D) : Type u := R

namespace CharacterComodule

variable (χ : GroupLike R D)

/-- Commutative ring structure inherited from `R` on `CharacterComodule χ`. -/
instance instCommRing : CommRing (CharacterComodule χ) := inferInstanceAs (CommRing R)

/-- Canonical `R`-algebra structure on `CharacterComodule χ`. -/
instance instAlgebra : Algebra R (CharacterComodule χ) := inferInstanceAs (Algebra R R)

/-- Canonical `R`-linear equivalence `CharacterComodule χ ≃ₗ[R] R`. -/
def equivR : CharacterComodule χ ≃ₗ[R] R := LinearEquiv.refl R R

/-- Evaluates `CharacterComodule.equivR χ` as the identity on underlying scalars. -/
theorem equivR_apply (x : CharacterComodule χ) : equivR χ x = x := by rfl

/-- Evaluates `(CharacterComodule.equivR χ).symm` as the identity from `R`. -/
theorem equivR_symm_apply (r : R) : (equivR χ).symm r = r := by rfl

/-- Right `D`-comodule structure on `CharacterComodule χ` acting via `r ↦ r ⊗ₜ[R] (χ : D)`. -/
instance instComodule : Comodule R D (CharacterComodule χ) where
  coact := (_root_.TensorProduct.mk R (CharacterComodule χ) D).flip (χ : D)
  coassoc := LinearMap.ext fun r ↦ by simp [χ.2.comul_eq_tmul_self]
  lTensor_counit_comp_coact := LinearMap.ext fun r ↦ by simp [χ.2.counit_eq_one]

/-- Right coaction formula `ρ_χ(r) = r ⊗ₜ[R] (χ : D)` on `CharacterComodule χ`. -/
@[simp, grind =]
theorem coact_apply (r : CharacterComodule χ) :
    coact (R := R) (C := D) (M := CharacterComodule χ) r = r ⊗ₜ[R] (χ : D) := by rfl

end CharacterComodule

/-- The semi-invariant `R`-submodule `H^(χ) = {f ∈ H | (π_B ⊗ id_H)(Δ f) = χ ⊗ f}` of functions
transforming by `χ : GroupLike R D` along a bialgebra morphism `π_B : H →ₐc[R] D`. -/
noncomputable def semiInvariantSubmodule (π_B : H →ₐc[R] D) (χ : GroupLike R D) :
    Submodule R H where
  carrier := {f : H |
    _root_.TensorProduct.map (π_B : H →ₗ[R] D) LinearMap.id (Coalgebra.comul (R := R) f) =
      (χ : D) ⊗ₜ[R] f}
  zero_mem' := by simp
  add_mem' {f g} hf hg := by
    simp only [Set.mem_ofPred_eq, map_add, _root_.TensorProduct.tmul_add] at hf hg ⊢
    rw [hf, hg]
  smul_mem' r {f} hf := by
    simp only [Set.mem_ofPred_eq, map_smul, _root_.TensorProduct.tmul_smul] at hf ⊢
    rw [hf]

/-- Unfolds `Bialgebra.semiInvariantSubmodule` as the kernel of `(π_B ⊗ id) ∘ Δ - (χ ⊗ ·)`. -/
theorem semiInvariantSubmodule_def (π_B : H →ₐc[R] D) (χ : GroupLike R D) :
    semiInvariantSubmodule π_B χ =
      LinearMap.ker
        (_root_.TensorProduct.map (π_B : H →ₗ[R] D) LinearMap.id ∘ₗ
            Coalgebra.comul (R := R) (A := H) -
          _root_.TensorProduct.mk R D H (χ : D)) := by
  ext f; simp [semiInvariantSubmodule, sub_eq_zero]

/-- Membership characterization `f ∈ H^(χ) ↔ (π_B ⊗ id_H)(Δ f) = χ ⊗ f`. -/
@[simp, grind =]
theorem mem_semiInvariantSubmodule_iff {π_B : H →ₐc[R] D} {χ : GroupLike R D} {f : H} :
    f ∈ semiInvariantSubmodule π_B χ ↔
      _root_.TensorProduct.map (π_B : H →ₗ[R] D) LinearMap.id (Coalgebra.comul (R := R) f) =
        (χ : D) ⊗ₜ[R] f := by rfl

private theorem algebraTensorMap_comul_eq (π_B : H →ₐc[R] D) (f : H) :
    ((Algebra.TensorProduct.map π_B.toAlgHom (AlgHom.id R H)).comp
      (Bialgebra.comulAlgHom R H)) f =
      _root_.TensorProduct.map (π_B : H →ₗ[R] D) LinearMap.id (Coalgebra.comul (R := R) f) := by
  have hmap : ((Algebra.TensorProduct.map π_B.toAlgHom (AlgHom.id R H)).toLinearMap :
      H ⊗[R] H →ₗ[R] D ⊗[R] H) = _root_.TensorProduct.map (π_B : H →ₗ[R] D) LinearMap.id := by
    ext a b; rfl
  exact LinearMap.congr_fun hmap (Coalgebra.comul (R := R) f)

/-- The unit `1 : H` is semi-invariant of trivial weight `1 : GroupLike R D`. -/
theorem one_mem_semiInvariantSubmodule_one (π_B : H →ₐc[R] D) :
    (1 : H) ∈ semiInvariantSubmodule π_B 1 := by
  rw [mem_semiInvariantSubmodule_iff, ← algebraTensorMap_comul_eq, map_one,
    Algebra.TensorProduct.one_def, GroupLike.val_one]

/-- Base scalars `algebraMap R H r` lie in `semiInvariantSubmodule π_B 1`. -/
theorem algebraMap_mem_semiInvariantSubmodule_one (π_B : H →ₐc[R] D) (r : R) :
    algebraMap R H r ∈ semiInvariantSubmodule π_B 1 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (semiInvariantSubmodule π_B 1).smul_mem r (one_mem_semiInvariantSubmodule_one π_B)

/-- **Cox--Plücker graded multiplication**: `f₁ ∈ H^(χ₁)` and `f₂ ∈ H^(χ₂)` imply
`f₁ * f₂ ∈ H^(χ₁ * χ₂)`. -/
theorem mul_mem_semiInvariantSubmodule {π_B : H →ₐc[R] D} {χ₁ χ₂ : GroupLike R D}
    {f₁ f₂ : H} (hf₁ : f₁ ∈ semiInvariantSubmodule π_B χ₁)
    (hf₂ : f₂ ∈ semiInvariantSubmodule π_B χ₂) :
    f₁ * f₂ ∈ semiInvariantSubmodule π_B (χ₁ * χ₂) := by
  rw [mem_semiInvariantSubmodule_iff, ← algebraTensorMap_comul_eq] at hf₁ hf₂ ⊢
  rw [map_mul, hf₁, hf₂, Algebra.TensorProduct.tmul_mul_tmul, GroupLike.val_mul]

/-- Powers of a weight-`χ` semi-invariant have weight `χ ^ n`. -/
theorem pow_mem_semiInvariantSubmodule {π_B : H →ₐc[R] D} {χ : GroupLike R D} {f : H}
    (hf : f ∈ semiInvariantSubmodule π_B χ) (n : ℕ) :
    f ^ n ∈ semiInvariantSubmodule π_B (χ ^ n) := by
  induction n with
  | zero => simpa using one_mem_semiInvariantSubmodule_one π_B
  | succ k ih => rw [pow_succ, pow_succ]; exact mul_mem_semiInvariantSubmodule ih hf

/-- Graded multiplicative structure making `⨁ (a : Additive (GroupLike R D)), H^(a.toMul)` a graded
commutative `R`-algebra. -/
instance instGradedMonoidSemiInvariantSubmodule (π_B : H →ₐc[R] D) :
    SetLike.GradedMonoid (fun a : Additive (GroupLike R D) ↦
      semiInvariantSubmodule π_B (Additive.toMul a)) where
  one_mem := one_mem_semiInvariantSubmodule_one π_B
  mul_mem i j _ _ hf₁ hf₂ := toMul_add i j ▸ mul_mem_semiInvariantSubmodule hf₁ hf₂

private noncomputable def charTensorEquiv (M : Type v) [AddCommGroup M] [Module R M]
    (χ : GroupLike R D) : CharacterComodule χ ⊗[R] M ≃ₗ[R] M :=
  (_root_.TensorProduct.congr (CharacterComodule.equivR χ) (LinearEquiv.refl R M)).trans
    (_root_.TensorProduct.lid R M)

@[simp]
private theorem charTensorEquiv_tmul (χ : GroupLike R D) (r : CharacterComodule χ) (f : H) :
    charTensorEquiv H χ (r ⊗ₜ[R] f) = (CharacterComodule.equivR χ r) • f := by rfl

@[simp]
private theorem charTensorEquiv_symm_apply (χ : GroupLike R D) (f : H) :
    (charTensorEquiv H χ).symm f = ((CharacterComodule.equivR χ).symm 1) ⊗ₜ[R] f := by rfl

section Flat

attribute [local instance] cofree

variable [Module.Flat R H]

/-- The **induced costandard (global-section) `H`-comodule**
`∇_B^G(χ) = Ind_{π_B}(𝓞_χ) = 𝓞_χ □_D H` attached to `π_B : H →ₐc[R] D` and `χ : GroupLike R D`. -/
noncomputable abbrev costandardModule (π_B : H →ₐc[R] D) (χ : GroupLike R D) :
    Subcomodule R H (CharacterComodule χ ⊗[R] H) :=
  induced π_B.toCoalgHom (CharacterComodule χ)

private theorem mem_costandardModule_iff_charTensorEquiv (π_B : H →ₐc[R] D) (χ : GroupLike R D)
    (t : CharacterComodule χ ⊗[R] H) :
    t ∈ costandardModule π_B χ ↔
      charTensorEquiv H χ t ∈ semiInvariantSubmodule π_B χ := by
  let e3 : CharacterComodule χ ⊗[R] (D ⊗[R] H) ≃ₗ[R] D ⊗[R] H :=
    (_root_.TensorProduct.congr (CharacterComodule.equivR χ)
      (LinearEquiv.refl R (D ⊗[R] H))).trans (_root_.TensorProduct.lid R (D ⊗[R] H))
  have ht : t = ((CharacterComodule.equivR χ).symm 1) ⊗ₜ[R] charTensorEquiv H χ t :=
    ((charTensorEquiv H χ).symm_apply_apply t).symm
  rw [costandardModule, mem_induced_iff]
  conv_lhs => rw [ht]
  rw [LinearEquiv.eq_symm_apply]
  have hlhs : _root_.TensorProduct.assoc R (CharacterComodule χ) D H
      ((coact (R := R) (C := D) (M := CharacterComodule χ)).rTensor H
        (((CharacterComodule.equivR χ).symm 1) ⊗ₜ[R] charTensorEquiv H χ t)) =
      e3.symm ((χ : D) ⊗ₜ[R] charTensorEquiv H χ t) := by simp [e3]
  have hrhs : (((π_B.toCoalgHom : H →ₗ[R] D).rTensor H ∘ₗ Coalgebra.comul).lTensor
        (CharacterComodule χ)
        (((CharacterComodule.equivR χ).symm 1) ⊗ₜ[R] charTensorEquiv H χ t)) =
      e3.symm (_root_.TensorProduct.map (π_B : H →ₗ[R] D) LinearMap.id
        (Coalgebra.comul (R := R) (charTensorEquiv H χ t))) := by
    simp [e3, LinearMap.rTensor_def]; rfl
  rw [hlhs, hrhs, e3.symm.injective.eq_iff, eq_comm, mem_semiInvariantSubmodule_iff]

/-- **Canonical `R`-linear isomorphism `∇_B^G(χ) ≃ₗ[R] H^(χ)`** identifying `costandardModule π_B χ`
with `semiInvariantSubmodule π_B χ`. -/
noncomputable def costandardSemiInvariantEquiv (π_B : H →ₐc[R] D) (χ : GroupLike R D) :
    costandardModule π_B χ ≃ₗ[R] semiInvariantSubmodule π_B χ where
  toFun x := ⟨charTensorEquiv H χ x.1,
    (mem_costandardModule_iff_charTensorEquiv π_B χ x.1).mp x.2⟩
  map_add' x y := Subtype.ext (map_add (charTensorEquiv H χ) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (charTensorEquiv H χ) r x.1)
  invFun f := ⟨(charTensorEquiv H χ).symm f.1,
    (mem_costandardModule_iff_charTensorEquiv π_B χ _).mpr (by simp [f.2])⟩
  left_inv x := Subtype.ext ((charTensorEquiv H χ).symm_apply_apply x.1)
  right_inv f := Subtype.ext ((charTensorEquiv H χ).apply_symm_apply f.1)

/-- Explicit scalar-contraction formula for `costandardSemiInvariantEquiv π_B χ`. -/
@[simp, grind =]
theorem coe_costandardSemiInvariantEquiv_apply (π_B : H →ₐc[R] D) (χ : GroupLike R D)
    (x : costandardModule π_B χ) :
    (costandardSemiInvariantEquiv π_B χ x : H) =
      _root_.TensorProduct.lid R H
        (_root_.TensorProduct.congr (CharacterComodule.equivR χ) (LinearEquiv.refl R H) x.1) := by
  simp [costandardSemiInvariantEquiv, charTensorEquiv]

/-- Explicit formula `f ↦ 1 ⊗ₜ[R] f` for `(costandardSemiInvariantEquiv π_B χ).symm`. -/
@[simp, grind =]
theorem coe_costandardSemiInvariantEquiv_symm_apply (π_B : H →ₐc[R] D) (χ : GroupLike R D)
    (f : semiInvariantSubmodule π_B χ) :
    ((costandardSemiInvariantEquiv π_B χ).symm f : CharacterComodule χ ⊗[R] H) =
      ((CharacterComodule.equivR χ).symm 1) ⊗ₜ[R] (f : H) := by
  simp [costandardSemiInvariantEquiv]

/-- **Frobenius reciprocity for costandard modules**:
`Hom_H(V, ∇_B^G(χ)) ≃ₗ[R] Hom_D(V|_B, 𝓞_χ)`. -/
noncomputable def costandardFrobeniusEquiv (π_B : H →ₐc[R] D) (χ : GroupLike R D)
    (V : Type y) [AddCommMonoid V] [Module R V] [Comodule R H V] :
    Hom R H V (costandardModule π_B χ) ≃ₗ[R]
      (let _ := Corestrict (M := V) π_B.toCoalgHom
       Hom R D V (CharacterComodule χ)) :=
  inducedEquiv π_B.toCoalgHom

/-- Unfolds `Bialgebra.costandardFrobeniusEquiv` as `TauCeti.Comodule.inducedEquiv`. -/
theorem costandardFrobeniusEquiv_def (π_B : H →ₐc[R] D) (χ : GroupLike R D)
    (V : Type y) [AddCommMonoid V] [Module R V] [Comodule R H V] :
    costandardFrobeniusEquiv π_B χ V = inducedEquiv π_B.toCoalgHom := by rfl

end Flat

end CostandardAndCoxPlucker

end Bialgebra

/-! ### 2. Rank-One Borel--Weil--Bott on `SL₂` and Demazure Euler Characteristic -/

namespace Matrix.SpecialLinearGroup

section SL2BorelWeil

open TauCeti TauCeti.SpecialLinear CategoryTheory WithConv

universe u

attribute [local instance] Comodule.cofree GeneralLinear.standardComodule
  SpecialLinear.standardComodule

/-- Generic `(i, j)` matrix entry in `O(SL₂)` over a commutative ring `R`. -/
noncomputable def sl2Entry (R : Type u) [CommRing R] (i j : Fin 2) :
    coordinateHopfAlgebra R 2 :=
  Comodule.coefficientMatrix (C := coordinateHopfAlgebra R 2) (Pi.basisFun R (Fin 2)) i j

private theorem sl2Entry_eq_map_genericMatrix (R : Type u) [CommRing R] (i j : Fin 2) :
    sl2Entry R i j = (GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom i j := by
  rw [sl2Entry, coefficientMatrix_basisFun, Matrix.map_apply]

private theorem borelCoordinateMap_sl2Entry_one_zero (R : Type u) [CommRing R] :
    (Borel.coordinateMap R).hom (sl2Entry R 1 0) = 0 := by
  rw [sl2Entry_eq_map_genericMatrix]
  exact UpperTriangular.coordinateMap_coordinateMap_genericMatrix_eq_zero_of_lt Fin.zero_lt_one

private theorem comul_sl2Entry (R : Type u) [CommRing R] (i j : Fin 2) :
    Coalgebra.comul (R := R) (sl2Entry R i j) =
      sl2Entry R i 0 ⊗ₜ[R] sl2Entry R 0 j + sl2Entry R i 1 ⊗ₜ[R] sl2Entry R 1 j := by
  rw [sl2Entry, Comodule.comul_coefficientMatrix_eq_sum (Pi.basisFun R (Fin 2)) i j,
    Fin.sum_univ_two]
  rfl

private theorem isGroupLikeElem_borelCoordinateMap_sl2Entry_one_one (R : Type u) [CommRing R] :
    IsGroupLikeElem R ((Borel.coordinateMap R).hom (sl2Entry R 1 1)) where
  counit_eq_one := by
    have hc := LinearMap.congr_fun (Borel.coordinateMap R).hom.toCoalgHom.counit_comp
      (sl2Entry R 1 1)
    change Coalgebra.counit ((Borel.coordinateMap R).hom (sl2Entry R 1 1)) =
      Coalgebra.counit (sl2Entry R 1 1) at hc
    rw [hc, sl2Entry, Comodule.counit_coefficientMatrix]
    simp
  comul_eq_tmul_self := by
    have hcomul := (LinearMap.congr_fun
      (Borel.coordinateMap R).hom.toCoalgHom.map_comp_comul (sl2Entry R 1 1)).symm
    change Coalgebra.comul ((Borel.coordinateMap R).hom (sl2Entry R 1 1)) =
      TensorProduct.map ((Borel.coordinateMap R).hom : coordinateHopfAlgebra R 2 →ₗ[R] _)
        ((Borel.coordinateMap R).hom : coordinateHopfAlgebra R 2 →ₗ[R] _)
        (Coalgebra.comul (sl2Entry R 1 1)) at hcomul
    rw [hcomul, comul_sl2Entry, map_add, TensorProduct.map_tmul, TensorProduct.map_tmul]
    change (Borel.coordinateMap R).hom (sl2Entry R 1 0) ⊗ₜ[R]
        (Borel.coordinateMap R).hom (sl2Entry R 0 1) +
      (Borel.coordinateMap R).hom (sl2Entry R 1 1) ⊗ₜ[R]
        (Borel.coordinateMap R).hom (sl2Entry R 1 1) = _
    rw [borelCoordinateMap_sl2Entry_one_zero, TensorProduct.zero_tmul, zero_add]

/-- The fundamental Borel character `χ₁ : GroupLike R O(B)` of `SL₂`, sending `[[t, u], [0, t⁻¹]]`
to `t⁻¹`. -/
noncomputable def sl2BorelFundWeight (R : Type u) [CommRing R] :
    GroupLike R (Borel.coordinateHopfAlgebra R) :=
  ⟨(Borel.coordinateMap R).hom (sl2Entry R 1 1),
    isGroupLikeElem_borelCoordinateMap_sl2Entry_one_one R⟩

/-- The integer-indexed Jantzen Borel weight character `χ_m = χ₁^m : GroupLike R O(B)` of `SL₂`,
sending `[[t, u], [0, t⁻¹]]` to `t^(-m)`. -/
noncomputable def sl2BorelWeight (R : Type u) [CommRing R] (m : ℤ) :
    GroupLike R (Borel.coordinateHopfAlgebra R) :=
  sl2BorelFundWeight R ^ m

/-- Unfolds `Matrix.SpecialLinearGroup.sl2BorelWeight` as `sl2BorelFundWeight R ^ m`. -/
theorem sl2BorelWeight_def (R : Type u) [CommRing R] (m : ℤ) :
    sl2BorelWeight R m = sl2BorelFundWeight R ^ m := by rfl

/-- At weight `0`, `sl2BorelWeight R 0` is the trivial character `1`. -/
@[simp, grind =]
theorem sl2BorelWeight_zero (R : Type u) [CommRing R] : sl2BorelWeight R 0 = 1 := by
  exact _root_.zpow_zero _

/-- Weight characters multiply additively: `χ_{m + n} = χ_m * χ_n`. -/
@[simp, grind =]
theorem sl2BorelWeight_add (R : Type u) [CommRing R] (m n : ℤ) :
    sl2BorelWeight R (m + n) = sl2BorelWeight R m * sl2BorelWeight R n := by
  exact _root_.zpow_add (sl2BorelFundWeight R) m n

/-- Negating the integer weight inverts the Borel character: `χ_{-m} = χ_m⁻¹`. -/
@[simp, grind =]
theorem sl2BorelWeight_neg (R : Type u) [CommRing R] (m : ℤ) :
    sl2BorelWeight R (-m) = (sl2BorelWeight R m)⁻¹ := by
  exact _root_.zpow_neg (sl2BorelFundWeight R) m

/-- For `m : ℕ`, `sl2BorelWeight R (m : ℤ)` is `sl2BorelFundWeight R ^ m`. -/
@[simp, grind =]
theorem sl2BorelWeight_natCast (R : Type u) [CommRing R] (m : ℕ) :
    sl2BorelWeight R (m : ℤ) = sl2BorelFundWeight R ^ m := by
  exact _root_.zpow_natCast (sl2BorelFundWeight R) m

/-- Evaluating `sl2BorelWeight R m` at `SL2Borel.mk t u` returns `((t⁻¹ ^ m : Aˣ) : A)`. -/
theorem ofConv_borelPointsMulEquiv_symm_sl2BorelWeight {R : Type u} [CommRing R]
    {A : Type u} [CommRing A] [Algebra R A] (t : Aˣ) (u : A) (m : ℤ) :
    (((Borel.pointsMulEquiv (R := R) (A := A)).symm (SL2Borel.mk t u)).ofConv :
        Borel.coordinateHopfAlgebra R →ₐ[R] A)
      (sl2BorelWeight R m : Borel.coordinateHopfAlgebra R) = (((t⁻¹ ^ m : Aˣ) : A)) := by
  let φ := ((Borel.pointsMulEquiv (R := R) (A := A)).symm (SL2Borel.mk t u)).ofConv
  have hbase : φ (sl2BorelFundWeight R : Borel.coordinateHopfAlgebra R) = ((t⁻¹ : Aˣ) : A) := by
    have hq := (CommHopfAlgCat.quotientPointsHom_apply_apply (coordinateHopfAlgebra R 2)
      (Borel.definingHopfIdeal R) (CommAlgCat.of R A)
      ((Borel.pointsMulEquiv (R := R) (A := A)).symm (SL2Borel.mk t u)) (sl2Entry R 1 1)).symm
    change φ (sl2BorelFundWeight R : Borel.coordinateHopfAlgebra R) = _ at hq
    rw [hq, Borel.quotientPointsHom_pointsMulEquiv_symm, sl2Entry, ofConv_coefficientMatrix,
      MulEquiv.apply_symm_apply]
    simp
  have hunit : Units.map φ.toRingHom.toMonoidHom (GroupLike.toUnits R (sl2BorelFundWeight R)) =
      t⁻¹ := Units.ext hbase
  have hzpow := congrArg (fun x : Aˣ ↦ (x : A)) (congrArg (fun x : Aˣ ↦ x ^ m) hunit)
  have hlhs : ((Units.map φ.toRingHom.toMonoidHom
      (GroupLike.toUnits R (sl2BorelFundWeight R)) ^ m : Aˣ) : A) =
      φ (sl2BorelWeight R m : Borel.coordinateHopfAlgebra R) := by
    rw [← map_zpow (Units.map φ.toRingHom.toMonoidHom),
      ← map_zpow (GroupLike.toUnits R (A := Borel.coordinateHopfAlgebra R))]
    rfl
  exact hlhs.symm.trans hzpow

private theorem sl2Entry_one_mem_semiInvariant (R : Type u) [CommRing R] (j : Fin 2) :
    sl2Entry R 1 j ∈ Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom
      (sl2BorelFundWeight R) := by
  rw [Bialgebra.mem_semiInvariantSubmodule_iff, comul_sl2Entry, map_add,
    TensorProduct.map_tmul, TensorProduct.map_tmul]
  change (Borel.coordinateMap R).hom (sl2Entry R 1 0) ⊗ₜ[R] sl2Entry R 0 j +
      (Borel.coordinateMap R).hom (sl2Entry R 1 1) ⊗ₜ[R] sl2Entry R 1 j =
    (sl2BorelFundWeight R : Borel.coordinateHopfAlgebra R) ⊗ₜ[R] sl2Entry R 1 j
  rw [borelCoordinateMap_sl2Entry_one_zero, TensorProduct.zero_tmul, zero_add]
  rfl

/-- Every degree-`m` homogeneous polynomial in the bottom-row coordinates `(c, d)` of `O(SL₂)` lies
in `Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom (sl2BorelWeight R m)`. -/
theorem aeval_bottomRow_mem_semiInvariantSubmodule {R : Type u} [CommRing R] {m : ℕ}
    {P : MvPolynomial (Fin 2) R} (hP : P ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R m) :
    MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] P ∈
      Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom (sl2BorelWeight R (m : ℤ)) := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hP
  rw [MvPolynomial.aeval_fin_two_eq_sum]
  refine Submodule.sum_mem _ fun s hs ↦ ?_
  have hprod := Bialgebra.mul_mem_semiInvariantSubmodule
    (Bialgebra.pow_mem_semiInvariantSubmodule (sl2Entry_one_mem_semiInvariant R 0) (s 0))
    (Bialgebra.pow_mem_semiInvariantSubmodule (sl2Entry_one_mem_semiInvariant R 1) (s 1))
  rw [← pow_add, hP.add_eq_of_mem_support hs, ← sl2BorelWeight_natCast] at hprod
  rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  exact Submodule.smul_mem _ _ hprod

private theorem bottomRow_term_mem_semiInvariant (R : Type u) [CommRing R] (s : Fin 2 →₀ ℕ)
    (r : R) :
    algebraMap R (coordinateHopfAlgebra R 2) r * (sl2Entry R 1 0 ^ s 0 * sl2Entry R 1 1 ^ s 1) ∈
      Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom
        (sl2BorelWeight R ((s 0 + s 1 : ℕ) : ℤ)) := by
  have hmon : MvPolynomial.monomial s r ∈
      MvPolynomial.homogeneousSubmodule (Fin 2) R (s 0 + s 1) := by
    rw [MvPolynomial.mem_homogeneousSubmodule]
    exact MvPolynomial.isHomogeneous_monomial r (by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two])
  simpa [MvPolynomial.aeval_monomial_fin_two] using aeval_bottomRow_mem_semiInvariantSubmodule hmon

private theorem aeval_bottomRow_injective (R : Type u) [CommRing R] :
    Function.Injective (MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] :
      MvPolynomial (Fin 2) R →ₐ[R] coordinateHopfAlgebra R 2) := by
  intro p q hpq
  let S : coordinateHopfAlgebra R 2 ≃ₐ[R] coordinateHopfAlgebra R 2 :=
    TauCeti.HopfAlgebra.antipodeAlgEquiv (R := R) (A := coordinateHopfAlgebra R 2)
  have hSa : S (sl2Entry R 1 1) = sl2Entry R 0 0 := by
    simpa [S, sl2Entry] using antipode_coefficientMatrix_one_one R
  have hSc : S (sl2Entry R 1 0) = -sl2Entry R 1 0 := by
    simpa [S, sl2Entry] using antipode_coefficientMatrix_one_zero R
  let τ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval ![-MvPolynomial.X 1, MvPolynomial.X 0]
  let ψ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval ![MvPolynomial.X 1, -MvPolynomial.X 0]
  have hτ_inv : ψ.comp τ = AlgHom.id R (MvPolynomial (Fin 2) R) := by
    ext i; fin_cases i <;> simp [ψ, τ]
  let evCol : MvPolynomial (Fin 2) R →ₐ[R] coordinateHopfAlgebra R 2 :=
    MvPolynomial.aeval ![(GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 0 0,
      (GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 1 0]
  have hcomm : S.toAlgHom.comp (MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1]) =
      evCol.comp τ := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        AlgEquiv.coe_toAlgHom, hSc, τ, evCol, map_neg, Matrix.cons_val_one]
      rw [← sl2Entry_eq_map_genericMatrix]
    · simp only [Fin.mk_one, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_one,
        Matrix.cons_val_zero, AlgEquiv.coe_toAlgHom, hSa, τ, evCol]
      rw [← sl2Entry_eq_map_genericMatrix]
  have hinj : Function.Injective evCol := algebraicIndependent_iff_injective_aeval.mp
    (algebraicIndependent_genericMatrix_col_zero_two (R := R))
  have hτeq : τ p = τ q := hinj <| by
    simpa [AlgHom.comp_apply] using (AlgHom.congr_fun hcomm p).symm.trans
      ((congrArg S hpq).trans (AlgHom.congr_fun hcomm q))
  simpa [AlgHom.comp_apply] using (AlgHom.congr_fun hτ_inv p).symm.trans
    ((congrArg ψ hτeq).trans (AlgHom.congr_fun hτ_inv q))

private theorem exists_aeval_bottomRow_of_mem_semiInvariantSubmodule {R : Type u} [CommRing R]
    {m : ℤ} {f : coordinateHopfAlgebra R 2}
    (hf : f ∈ Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom (sl2BorelWeight R m)) :
    ∃ Q : MvPolynomial (Fin 2) R,
      MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] Q = f := by
  let H := coordinateHopfAlgebra R 2
  have hSf : HopfAlgebra.antipode R f ∈
      (rootSubgroupHopfIdeal (R := R) (zero_ne_one : (0 : Fin 2) ≠ 1)).coinvariants := by
    rw [HopfIdeal.mem_coinvariants_iff_forall_mul]
    intro A g n hn
    obtain ⟨t, ht⟩ := (mem_quotientPointsSubgroup_rootSubgroupHopfIdeal_iff (A := A) _ n⁻¹).mp
      (Subgroup.inv_mem _ hn)
    let bPt : Borel.coordinateHopfAlgebra R →ₐ[R] A :=
      ((Borel.pointsMulEquiv (R := R) (A := A)).symm (SL2Borel.mk 1 t)).ofConv
    have hn_eq : n⁻¹ = CommHopfAlgCat.quotientPointsHom H (Borel.definingHopfIdeal R) A
        ((Borel.pointsMulEquiv (R := R) (A := A)).symm (SL2Borel.mk 1 t)) := by
      apply (pointsMulEquiv (R := R) (A := A) 2).injective
      rw [Borel.quotientPointsHom_pointsMulEquiv_symm, MulEquiv.apply_symm_apply, ht]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.SpecialLinearGroup.transvection, Matrix.transvection]
    have hn_comp : (n⁻¹).ofConv = bPt.comp (Borel.coordinateMap R).hom.toAlgHom := by
      ext x; rw [hn_eq]
      exact CommHopfAlgCat.quotientPointsHom_apply_apply H (Borel.definingHopfIdeal R) A _ x
    have hmul : (n⁻¹ * g⁻¹).ofConv f = (g⁻¹).ofConv f := by
      rw [AlgHom.convMul_apply]
      have hlift : Algebra.TensorProduct.lift (n⁻¹).ofConv (g⁻¹).ofConv (fun _ _ ↦ .all _ _) =
          (Algebra.TensorProduct.lift bPt (g⁻¹).ofConv (fun _ _ ↦ .all _ _)).comp
            (Algebra.TensorProduct.map (Borel.coordinateMap R).hom.toAlgHom (AlgHom.id R H)) := by
        rw [hn_comp]; ext <;> simp
      have hmap : Algebra.TensorProduct.map (Borel.coordinateMap R).hom.toAlgHom (AlgHom.id R H)
          (Coalgebra.comul (R := R) f) =
          (sl2BorelWeight R m : Borel.coordinateHopfAlgebra R) ⊗ₜ[R] f := by
        have hlin : (Algebra.TensorProduct.map (Borel.coordinateMap R).hom.toAlgHom
            (AlgHom.id R H)).toLinearMap =
            TensorProduct.map ((Borel.coordinateMap R).hom : H →ₗ[R] _) LinearMap.id := by
          ext a b; rfl
        exact (LinearMap.congr_fun hlin (Coalgebra.comul (R := R) f)).trans
          (Bialgebra.mem_semiInvariantSubmodule_iff.mp hf)
      rw [hlift, AlgHom.comp_apply, hmap, Algebra.TensorProduct.lift_tmul]
      have hb1 : bPt (sl2BorelWeight R m : Borel.coordinateHopfAlgebra R) = 1 := by
        simpa [bPt] using
          ofConv_borelPointsMulEquiv_symm_sl2BorelWeight (R := R) (A := A) (1 : Aˣ) t m
      rw [hb1, one_mul]
    calc (g * n).ofConv (HopfAlgebra.antipode R f)
        = ((g * n)⁻¹).ofConv f := (WithConv.algHom_inv_apply _ f).symm
      _ = (n⁻¹ * g⁻¹).ofConv f := by rw [_root_.mul_inv_rev]
      _ = (g⁻¹).ofConv f := hmul
      _ = g.ofConv (HopfAlgebra.antipode R f) := WithConv.algHom_inv_apply _ f
  let P : MvPolynomial (Fin 2) R :=
    (coinvariantsRootSubgroupHopfIdealTwoAlgEquiv (R := R)).symm ⟨HopfAlgebra.antipode R f, hSf⟩
  let evCol : MvPolynomial (Fin 2) R →ₐ[R] H :=
    MvPolynomial.aeval ![(GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 0 0,
      (GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 1 0]
  have hP : evCol P = HopfAlgebra.antipode R f := by
    change MvPolynomial.aeval ![(GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 0 0,
      (GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 1 0] P = _
    rw [← coe_coinvariantsRootSubgroupHopfIdealTwoAlgEquiv_apply, AlgEquiv.apply_symm_apply]
  let ψ : MvPolynomial (Fin 2) R →ₐ[R] MvPolynomial (Fin 2) R :=
    MvPolynomial.aeval ![MvPolynomial.X 1, -MvPolynomial.X 0]
  refine ⟨ψ P, ?_⟩
  let S : H ≃ₐ[R] H := TauCeti.HopfAlgebra.antipodeAlgEquiv (R := R) (A := H)
  have hSa : S ((GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 0 0) =
      sl2Entry R 1 1 := by
    rw [← sl2Entry_eq_map_genericMatrix]
    simpa [S, sl2Entry] using antipode_coefficientMatrix_zero_zero R
  have hSc : S ((GeneralLinear.genericMatrix R 2).map (coordinateMap R 2).hom 1 0) =
      -sl2Entry R 1 0 := by
    rw [← sl2Entry_eq_map_genericMatrix]
    simpa [S, sl2Entry] using antipode_coefficientMatrix_one_zero R
  have hSP : S (HopfAlgebra.antipode R f) = f := by
    rw [TauCeti.HopfAlgebra.antipodeAlgEquiv_apply]
    exact TauCeti.HopfAlgebra.antipode_antipode (R := R) f
  have hcomm : (MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1]).comp ψ =
      S.toAlgHom.comp evCol := by
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, AlgEquiv.coe_toAlgHom, ψ, evCol, hSa]
    · simp only [Fin.mk_one, AlgHom.comp_apply, MvPolynomial.aeval_X, Matrix.cons_val_zero,
        Matrix.cons_val_one, AlgEquiv.coe_toAlgHom, ψ, evCol, map_neg, hSc]
  calc MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] (ψ P)
      = S (evCol P) := AlgHom.congr_fun hcomm P
    _ = S (HopfAlgebra.antipode R f) := by rw [hP]
    _ = f := hSP

private noncomputable def borelWeightExtract (R : Type u) [CommRing R] (m : ℤ) :
    Borel.coordinateHopfAlgebra R ⊗[R] coordinateHopfAlgebra R 2 →ₗ[R]
      coordinateHopfAlgebra R 2 :=
  let δ : Borel.coordinateHopfAlgebra R →ₐ[R] LaurentPolynomial R :=
    ((Borel.pointsMulEquiv (R := R) (A := LaurentPolynomial R)).symm
      (SL2Borel.mk (LaurentPolynomial.genericUnit R)⁻¹ 0)).ofConv
  let coeffMap : LaurentPolynomial R →ₗ[R] R :=
    { toFun := fun p ↦ p.coeff m, map_add' := by simp, map_smul' := by simp }
  (TensorProduct.lid R (coordinateHopfAlgebra R 2)).toLinearMap ∘ₗ
    (coeffMap ∘ₗ δ.toLinearMap).rTensor (coordinateHopfAlgebra R 2)

private theorem borelWeightExtract_sl2BorelWeight_tmul (R : Type u) [CommRing R] (r m : ℤ)
    (h : coordinateHopfAlgebra R 2) :
    borelWeightExtract R m ((sl2BorelWeight R r : Borel.coordinateHopfAlgebra R) ⊗ₜ[R] h) =
      if r = m then h else 0 := by
  have hval : (((Borel.pointsMulEquiv (R := R) (A := LaurentPolynomial R)).symm
      (SL2Borel.mk (LaurentPolynomial.genericUnit R)⁻¹ 0)).ofConv :
        Borel.coordinateHopfAlgebra R →ₐ[R] LaurentPolynomial R)
      (sl2BorelWeight R r : Borel.coordinateHopfAlgebra R) = LaurentPolynomial.T r := by
    rw [ofConv_borelPointsMulEquiv_symm_sl2BorelWeight, inv_inv]
    exact LaurentPolynomial.genericUnit_zpow_val R r
  simp only [borelWeightExtract, LinearMap.comp_apply, LinearMap.rTensor_tmul,
    AlgHom.toLinearMap_apply, hval, LinearEquiv.coe_coe, TensorProduct.lid_tmul]
  change (LaurentPolynomial.T r : LaurentPolynomial R).coeff m • h = if r = m then h else 0
  rw [LaurentPolynomial.T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs
  · rw [one_smul]
  · rw [zero_smul]

/-- **Negative-weight Borel--Weil vanishing for `SL₂` (semi-invariant form)**: for every
commutative ring `R` and every integer `m < 0`, `O(SL₂)^(χ_m) = ⊥`. -/
theorem semiInvariantSubmodule_sl2BorelWeight_eq_bot_of_neg (R : Type u) [CommRing R]
    {m : ℤ} (hm : m < 0) :
    Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom (sl2BorelWeight R m) = ⊥ := by
  rw [eq_bot_iff]
  intro f hf
  obtain ⟨Q, rfl⟩ := exists_aeval_bottomRow_of_mem_semiInvariantSubmodule hf
  have heq := congrArg (borelWeightExtract R m) (Bialgebra.mem_semiInvariantSubmodule_iff.mp hf)
  rw [borelWeightExtract_sl2BorelWeight_tmul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at heq
  rw [MvPolynomial.aeval_fin_two_eq_sum] at heq ⊢
  have hzero : borelWeightExtract R m
      (TensorProduct.map ((Borel.coordinateMap R).hom : coordinateHopfAlgebra R 2 →ₗ[R] _)
        LinearMap.id (Coalgebra.comul (R := R)
          (∑ s ∈ Q.support, algebraMap R (coordinateHopfAlgebra R 2) (Q.coeff s) *
            (sl2Entry R 1 0 ^ s 0 * sl2Entry R 1 1 ^ s 1)))) = 0 := by
    rw [map_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    rw [Bialgebra.mem_semiInvariantSubmodule_iff.mp
        (bottomRow_term_mem_semiInvariant R s (Q.coeff s)),
      borelWeightExtract_sl2BorelWeight_tmul, ite_eq_right_iff.mpr fun h ↦ by omega]
  exact (Submodule.mem_bot R).mpr (heq.symm.trans hzero)

/-- **Negative-weight Borel--Weil vanishing for `SL₂` (costandard module form)**: over any field
`k` and any integer `m < 0`, `∇_{SL₂}(χ_m) = ⊥`. -/
theorem costandardModule_sl2BorelWeight_eq_bot_of_neg (k : Type u) [Field k]
    {m : ℤ} (hm : m < 0) :
    Bialgebra.costandardModule (Borel.coordinateMap k).hom (sl2BorelWeight k m) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  let e := Bialgebra.costandardSemiInvariantEquiv (Borel.coordinateMap k).hom (sl2BorelWeight k m)
  have hmem : (e ⟨x, hx⟩ : coordinateHopfAlgebra k 2) ∈
      (⊥ : Submodule k (coordinateHopfAlgebra k 2)) :=
    IsConcreteLE.le_iff.mp (semiInvariantSubmodule_sl2BorelWeight_eq_bot_of_neg k hm).le
      (e ⟨x, hx⟩).2
  have hsemi : e ⟨x, hx⟩ = 0 := Subtype.ext ((Submodule.mem_bot k).mp hmem)
  exact Subcomodule.mem_bot.mpr (congrArg Subtype.val (e.injective (hsemi.trans (map_zero e).symm)))

private noncomputable def sl2BottomRowHomogeneousMap (R : Type u) [CommRing R] (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) R m →ₗ[R]
      Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom (sl2BorelWeight R (m : ℤ)) where
  toFun P := ⟨MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] P.1,
    aeval_bottomRow_mem_semiInvariantSubmodule P.2⟩
  map_add' P Q := Subtype.ext (map_add _ P.1 Q.1)
  map_smul' r P := Subtype.ext (map_smul _ r P.1)

/-- **Explicit polynomial presentation of `O(SL₂)^(χ_m)` for `m ≥ 0`**: evaluation at `(c, d)`
defines an `R`-linear isomorphism from `MvPolynomial.homogeneousSubmodule (Fin 2) R m` onto
`Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom (sl2BorelWeight R m)`. -/
noncomputable def sl2SemiInvariantHomogeneousEquiv (R : Type u) [CommRing R] (m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) R m ≃ₗ[R]
      Bialgebra.semiInvariantSubmodule (Borel.coordinateMap R).hom (sl2BorelWeight R (m : ℤ)) :=
  LinearEquiv.ofBijective (sl2BottomRowHomogeneousMap R m)
    ⟨fun _ _ hPQ ↦ Subtype.ext (aeval_bottomRow_injective R (congrArg Subtype.val hPQ)),
     fun ⟨f, hf⟩ ↦ by
      classical
      obtain ⟨Q, rfl⟩ := exists_aeval_bottomRow_of_mem_semiInvariantSubmodule hf
      let Qm : MvPolynomial (Fin 2) R :=
        ∑ s ∈ Q.support with s 0 + s 1 = m, MvPolynomial.monomial s (Q.coeff s)
      have hQm : Qm ∈ MvPolynomial.homogeneousSubmodule (Fin 2) R m := by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs ↦
          MvPolynomial.isHomogeneous_monomial _ ?_
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]
        exact (Finset.mem_filter.mp hs).2
      refine ⟨⟨Qm, hQm⟩, Subtype.ext ?_⟩
      have heq := congrArg (borelWeightExtract R (m : ℤ))
        (Bialgebra.mem_semiInvariantSubmodule_iff.mp hf)
      rw [borelWeightExtract_sl2BorelWeight_tmul, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim] at heq
      calc MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] Qm
          = ∑ s ∈ Q.support with s 0 + s 1 = m,
              algebraMap R (coordinateHopfAlgebra R 2) (Q.coeff s) *
                (sl2Entry R 1 0 ^ s 0 * sl2Entry R 1 1 ^ s 1) := by
            simp [Qm, map_sum, MvPolynomial.aeval_monomial_fin_two]
        _ = borelWeightExtract R (m : ℤ)
              (TensorProduct.map
                ((Borel.coordinateMap R).hom : coordinateHopfAlgebra R 2 →ₗ[R] _) LinearMap.id
                (Coalgebra.comul (R := R)
                  (MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] Q))) := by
            rw [MvPolynomial.aeval_fin_two_eq_sum, map_sum, map_sum, map_sum, Finset.sum_filter]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            rw [Bialgebra.mem_semiInvariantSubmodule_iff.mp
                (bottomRow_term_mem_semiInvariant R s (Q.coeff s)),
              borelWeightExtract_sl2BorelWeight_tmul]
            norm_cast
        _ = MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] Q := heq⟩

/-- Evaluates `sl2SemiInvariantHomogeneousEquiv R m P` as `aeval ![c, d] P.1` in `O(SL₂)`. -/
@[grind =]
theorem coe_sl2SemiInvariantHomogeneousEquiv_apply (R : Type u) [CommRing R] (m : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) R m) :
    (sl2SemiInvariantHomogeneousEquiv R m P : coordinateHopfAlgebra R 2) =
      MvPolynomial.aeval ![sl2Entry R 1 0, sl2Entry R 1 1] P.1 := by
  simp [sl2SemiInvariantHomogeneousEquiv, sl2BottomRowHomogeneousMap]

/-- **Explicit Borel--Weil isomorphism for `SL₂`**: over any field `k` and `m : ℕ`,
`∇_{SL₂}(χ_m)` is `k`-linearly isomorphic to `MvPolynomial.homogeneousSubmodule (Fin 2) k m`. -/
noncomputable def sl2CostandardHomogeneousEquiv (k : Type u) [Field k] (m : ℕ) :
    Bialgebra.costandardModule (Borel.coordinateMap k).hom (sl2BorelWeight k (m : ℤ)) ≃ₗ[k]
      MvPolynomial.homogeneousSubmodule (Fin 2) k m :=
  (Bialgebra.costandardSemiInvariantEquiv (Borel.coordinateMap k).hom
    (sl2BorelWeight k (m : ℤ))).trans (sl2SemiInvariantHomogeneousEquiv k m).symm

/-- Explicit formula `P ↦ 1 ⊗ₜ[k] aeval ![c, d] P.1` for the inverse of
`sl2CostandardHomogeneousEquiv k m`. -/
@[grind =]
theorem coe_sl2CostandardHomogeneousEquiv_symm_apply (k : Type u) [Field k] (m : ℕ)
    (P : MvPolynomial.homogeneousSubmodule (Fin 2) k m) :
    ((sl2CostandardHomogeneousEquiv k m).symm P :
        Bialgebra.CharacterComodule (sl2BorelWeight k (m : ℤ)) ⊗[k] coordinateHopfAlgebra k 2) =
      ((Bialgebra.CharacterComodule.equivR (sl2BorelWeight k (m : ℤ))).symm 1) ⊗ₜ[k]
        MvPolynomial.aeval ![sl2Entry k 1 0, sl2Entry k 1 1] P.1 := by
  rw [sl2CostandardHomogeneousEquiv, LinearEquiv.trans_symm, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply, Bialgebra.coe_costandardSemiInvariantEquiv_symm_apply,
    coe_sl2SemiInvariantHomogeneousEquiv_apply]

private noncomputable def binaryDegreeEquiv (m : ℕ) :
    {s : Fin 2 →₀ ℕ | (Finsupp.weight 1) s = m} ≃ Fin (m + 1) where
  toFun s := ⟨s.1 0, by
    have hs : s.1 0 + s.1 1 = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using s.2
    omega⟩
  invFun i := ⟨Finsupp.single 0 i.1 + Finsupp.single 1 (m - i.1), by
    change (Finsupp.weight 1) _ = m
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]
    simp; omega⟩
  left_inv s := by
    have hs : s.1 0 + s.1 1 = m := by
      simpa [Finsupp.weight_apply, Finsupp.sum_fintype, Fin.sum_univ_two] using s.2
    ext k; fin_cases k <;> simp; omega
  right_inv i := by ext; simp

/-- Dimension of the binary homogeneous polynomial space of degree `m` over any field `k`. -/
theorem finrank_homogeneousSubmodule_finTwo (k : Type u) [Field k] (m : ℕ) :
    Module.finrank k (MvPolynomial.homogeneousSubmodule (Fin 2) k m) = m + 1 := by
  have heq : MvPolynomial.homogeneousSubmodule (Fin 2) k m =
      MvPolynomial.restrictSupport k {s : Fin 2 →₀ ℕ | (Finsupp.weight 1) s = m} := by
    ext p
    rw [MvPolynomial.mem_homogeneousSubmodule, MvPolynomial.mem_restrictSupport_iff]
    exact ⟨fun hp s hs ↦ hp (MvPolynomial.mem_support_iff.mp hs),
      fun hp s hs ↦ hp (MvPolynomial.mem_support_iff.mpr hs)⟩
  rw [heq, Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport k _),
    Nat.card_congr (binaryDegreeEquiv m), Nat.card_fin]

/-- **Characteristic-free Borel--Weil dimension formula for `SL₂`**: over any field `k` and
`m : ℕ`, `Module.finrank k (Bialgebra.costandardModule (Borel.coordinateMap k).hom
(sl2BorelWeight k m)) = m + 1`. -/
theorem finrank_costandardModule_sl2BorelWeight (k : Type u) [Field k] (m : ℕ) :
    Module.finrank k
      (Bialgebra.costandardModule (Borel.coordinateMap k).hom (sl2BorelWeight k (m : ℤ))) =
      m + 1 := by
  rw [LinearEquiv.finrank_eq (sl2CostandardHomogeneousEquiv k m),
    finrank_homogeneousSubmodule_finTwo]

end SL2BorelWeil

end Matrix.SpecialLinearGroup

namespace RootPairing

section DemazureAugmentation

/-- The integral augmentation algebra homomorphism `ℤ[M] →ₐ[ℤ] ℤ` sending `single x 1 ↦ 1`. -/
noncomputable def weightAugmentation (M : Type*) [AddCommGroup M] :
    AddMonoidAlgebra ℤ M →ₐ[ℤ] ℤ :=
  AddMonoidAlgebra.liftNCAlgHom (AlgHom.id ℤ ℤ) (1 : Multiplicative M →* ℤ) fun _ _ ↦ .all _ _

/-- Unfolds `RootPairing.weightAugmentation`. -/
theorem weightAugmentation_def (M : Type*) [AddCommGroup M] :
    weightAugmentation M =
      AddMonoidAlgebra.liftNCAlgHom (AlgHom.id ℤ ℤ) (1 : Multiplicative M →* ℤ)
        fun _ _ ↦ .all _ _ := by rfl

/-- Evaluating `RootPairing.weightAugmentation M` on `single x c` returns `c`. -/
@[simp, grind =]
theorem weightAugmentation_single {M : Type*} [AddCommGroup M] (x : M) (c : ℤ) :
    weightAugmentation M (AddMonoidAlgebra.single x c) = c := by simp [weightAugmentation]

/-- **Universal Demazure Euler-characteristic identity**: specializing
`P.demazureOperator i (single x 1)` under `weightAugmentation M` yields `P.coroot' i x + 1` across
positive, singular (`-1`), and negative regular (`≤ -2`) chambers. -/
theorem augmentation_demazureOperator_single {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (i : ι) (x : M) :
    weightAugmentation M (P.demazureOperator i (AddMonoidAlgebra.single x 1)) =
      P.coroot' i x + 1 := by
  rw [P.demazureOperator_single i x 1, one_smul, map_sub, map_sum, map_sum]
  simp only [weightAugmentation_single, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  omega

/-- **Quadratic (idempotency) relation** for integral Demazure operators: `Dᵢ ∘ Dᵢ = Dᵢ`. -/
theorem demazureOperator_idempotent {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) (i : ι) :
    P.demazureOperator i ∘ₗ P.demazureOperator i = P.demazureOperator i :=
  LinearMap.ext (P.demazureOperator_demazureOperator i)

end DemazureAugmentation

section BorelWeilBott

open AddMonoidAlgebra CoxeterSystem TauCeti

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootPairing ι ℤ M N) [Finite ι]
  (b : P.Base)

/-- **Integral shifted-Weyl dot action** `w ⬝ x = w • x - ∑_{α > 0, w⁻¹ α < 0} α`, defined
integrally on any root datum without requiring a half-sum `ρ ∈ M`. -/
noncomputable def intDotAction (w : P.weylGroup) (x : M) : M :=
  w • x - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i

/-- Unfolds `RootPairing.intDotAction`. -/
theorem intDotAction_def (w : P.weylGroup) (x : M) :
    intDotAction P b w x = w • x - ∑ i ∈ inversionsFinset P b w⁻¹, P.root i := by rfl

/-- The identity Weyl-group element acts trivially under `intDotAction`. -/
@[simp, grind =]
theorem intDotAction_one (x : M) : intDotAction P b 1 x = x := by
  simp [intDotAction, inversionsFinset_one]

/-- Doubling identity `2 • (w ⬝ x) + 2ρ = w • (2 • x + 2ρ)` for `intDotAction`. -/
theorem two_smul_intDotAction_add_twoWeylVector (w : P.weylGroup) (x : M) :
    (2 : ℤ) • intDotAction P b w x + twoWeylVector P b =
      w • ((2 : ℤ) • x + twoWeylVector P b) := by
  have h2ρ := sub_eq_iff_eq_add.mp (smul_twoWeylVector_sub_twoWeylVector P b w)
  rw [intDotAction, smul_add, smul_comm w (2 : ℤ) x, h2ρ, neg_smul]
  generalize w • x = a; generalize ∑ i ∈ inversionsFinset P b w⁻¹, P.root i = s; module

omit [Finite ι] in
include P in
private lemma eq_of_two_smul_eq {x y : M} (h : (2 : ℤ) • x = (2 : ℤ) • y) : x = y :=
  let _ : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  smul_right_injective M two_ne_zero h

/-- Associativity (group-action law) of `intDotAction`: `(v * w) ⬝ x = v ⬝ (w ⬝ x)`. -/
@[simp, grind =]
theorem intDotAction_mul (v w : P.weylGroup) (x : M) :
    intDotAction P b (v * w) x = intDotAction P b v (intDotAction P b w x) := by
  refine eq_of_two_smul_eq P (add_right_cancel (b := twoWeylVector P b) ?_)
  rw [two_smul_intDotAction_add_twoWeylVector, two_smul_intDotAction_add_twoWeylVector,
    two_smul_intDotAction_add_twoWeylVector, mul_smul]

/-- Whenever `ρ ∈ M` satisfies `⟨αᵢ^∨, ρ⟩ = 1` for all simple roots `αᵢ`,
`w ⬝ x = w • (x + ρ) - ρ`. -/
theorem intDotAction_eq_smul_add_sub [P.IsReduced] {ρ : M}
    (hρ : ∀ i ∈ b.support, P.coroot' i ρ = 1) (w : P.weylGroup) (x : M) :
    intDotAction P b w x = w • (x + ρ) - ρ := by
  have h2 : IsSMulRegular M (2 : ℤ) := fun _ _ h ↦ eq_of_two_smul_eq P h
  rw [intDotAction, smul_add, sub_eq_add_neg,
    ← smul_sub_eq_neg_sum_inversionsFinset_of_forall_coroot'_eq_one P b hρ h2 w]
  abel

variable [P.IsReduced]

/-- **Demazure operator `D_w` indexed by any `w : P.weylGroup`**, defined as the product of simple
Demazure operators along a reduced expression of `w` in `weylCoxeterSystem P b`. -/
noncomputable def demazureWordOperator (w : P.weylGroup) :
    AddMonoidAlgebra ℤ M →ₗ[ℤ] AddMonoidAlgebra ℤ M :=
  (((weylCoxeterSystem P b).exists_isReduced w).choose.map
    fun m : b.support ↦ P.demazureOperator m).prod

/-- **Well-definedness of `D_w`**: `demazureWordOperator P b w` equals the product along *any*
reduced expression `ω` of `w`. -/
theorem demazureWordOperator_eq_prod_map_of_isReduced {w : P.weylGroup} {ω : List b.support}
    (hω : (weylCoxeterSystem P b).IsReduced ω)
    (hw : (weylCoxeterSystem P b).wordProd ω = w) :
    demazureWordOperator P b w = (ω.map fun m : b.support ↦ P.demazureOperator m).prod :=
  let hspec := ((weylCoxeterSystem P b).exists_isReduced w).choose_spec
  P.prod_map_demazureOperator_eq_of_wordProd_eq b hspec.1 hω (hspec.2.symm.trans hw.symm)

/-- The Demazure operator of the identity element is `LinearMap.id`. -/
@[simp, grind =]
theorem demazureWordOperator_one : demazureWordOperator P b 1 = LinearMap.id := by
  have hred : (weylCoxeterSystem P b).IsReduced ([] : List b.support) := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_nil, length_one, List.length_nil]
  rw [demazureWordOperator_eq_prod_map_of_isReduced P b hred (CoxeterSystem.wordProd_nil _)]
  rfl

/-- On a simple reflection `sᵢ`, `demazureWordOperator` recovers `P.demazureOperator i`. -/
@[simp, grind =]
theorem demazureWordOperator_ofIdx {i : ι} (hi : i ∈ b.support) :
    demazureWordOperator P b (weylGroup.ofIdx P i) = P.demazureOperator i := by
  have hred : (weylCoxeterSystem P b).IsReduced [⟨i, hi⟩] := by
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_singleton, length_simple,
      List.length_singleton]
  have hw : (weylCoxeterSystem P b).wordProd [⟨i, hi⟩] = weylGroup.ofIdx P i := by
    rw [CoxeterSystem.wordProd_singleton, weylCoxeterSystem_simple]
  rw [demazureWordOperator_eq_prod_map_of_isReduced P b hred hw]; simp

/-- **Braid relations for `demazureWordOperator`** on simple reflections of a base `b`. -/
theorem demazureWordOperator_braid (k l : b.support) :
    ((braidWord (coxeterMatrixOfBase P b) k l).map
        fun m : b.support ↦ demazureWordOperator P b (weylGroup.ofIdx P m)).prod =
      ((braidWord (coxeterMatrixOfBase P b) l k).map
        fun m : b.support ↦ demazureWordOperator P b (weylGroup.ofIdx P m)).prod := by
  simp_rw [demazureWordOperator_ofIdx P b (Subtype.coe_prop _)]
  exact P.prod_map_demazureOperator_braidWord b k l

private lemma demazureWordOperator_one_apply (w : P.weylGroup) :
    demazureWordOperator P b w 1 = 1 := by
  obtain ⟨ω, hω, rfl⟩ := (weylCoxeterSystem P b).exists_isReduced w
  rw [demazureWordOperator_eq_prod_map_of_isReduced P b hω rfl]
  induction ω with
  | nil => simp
  | cons m ω ih =>
    have hred : (weylCoxeterSystem P b).IsReduced ω := by
      have hlen := hω
      rw [CoxeterSystem.IsReduced, List.length_cons, CoxeterSystem.wordProd_cons] at hlen
      have hle := (weylCoxeterSystem P b).length_mul_le
        ((weylCoxeterSystem P b).simple m) ((weylCoxeterSystem P b).wordProd ω)
      rw [length_simple] at hle
      have hmin := (weylCoxeterSystem P b).length_wordProd_le ω
      rw [CoxeterSystem.IsReduced]; omega
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, ih hred, P.demazureOperator_one]

/-- **Formal Weyl character** `χ_λ = D_{w₀}(e^λ)` associated to any weight `λ : M` of a finite
reduced integral root datum. -/
noncomputable def weylCharacter (lam : M) : AddMonoidAlgebra ℤ M :=
  let _ := P.finite_weylGroup_of_base b
  demazureWordOperator P b
    (exists_inversions_eq_posRoots_of_finite_weylGroup P b).choose
    (AddMonoidAlgebra.single lam 1)

private lemma exists_reduced_longest_spec :
    let _ := P.finite_weylGroup_of_base b
    ∃ ω : List b.support, (weylCoxeterSystem P b).IsReduced ω ∧
      (weylCoxeterSystem P b).wordProd ω =
        (exists_inversions_eq_posRoots_of_finite_weylGroup P b).choose ∧
      ∀ i, (weylCoxeterSystem P b).IsLeftDescent ((weylCoxeterSystem P b).wordProd ω) i := by
  let _ := P.finite_weylGroup_of_base b
  obtain ⟨ω, hω, hdesc⟩ := P.exists_isReduced_forall_isLeftDescent b
  refine ⟨ω, hω, ?_, hdesc⟩
  set w' := (weylCoxeterSystem P b).wordProd ω
  have hinv_inv : inversions P b w'⁻¹ = posRoots P b :=
    inversions_eq_posRoots_of_support_subset fun i hi ↦
      (mem_inversions P b w'⁻¹ i).mpr ⟨b.isPos_of_mem_support hi,
        (isRightDescent_weylCoxeterSystem_iff P b w'⁻¹ ⟨i, hi⟩).mp
          ((weylCoxeterSystem P b).isRightDescent_inv_iff.mpr (hdesc ⟨i, hi⟩))⟩
  exact eq_of_inversions_eq_posRoots (by simpa using inversions_inv_eq_posRoots hinv_inv)
    (exists_inversions_eq_posRoots_of_finite_weylGroup P b).choose_spec

/-- On any root system, `weylCharacter P b lam` equals
`demazureWordOperator P b (longestElement P b) (single lam 1)`. -/
theorem weylCharacter_eq_demazureWordOperator_longestElement [P.IsRootSystem] (lam : M) :
    weylCharacter P b lam =
      demazureWordOperator P b (longestElement P b) (AddMonoidAlgebra.single lam 1) := by
  let _ := P.finite_weylGroup_of_base b
  rw [weylCharacter]; congr 2
  exact eq_longestElement_of_inversions_eq_posRoots
    (exists_inversions_eq_posRoots_of_finite_weylGroup P b).choose_spec

/-- **Weyl character formula**: `Δ · χ_λ = J(e^λ)` in `ℤ[M]`. -/
theorem weylDenominator_mul_weylCharacter [Fintype P.weylGroup] (lam : M) :
    weylDenominator P b * weylCharacter P b lam =
      dotAlternatization P b (AddMonoidAlgebra.single lam 1) := by
  obtain ⟨ω, hω, hw, hdesc⟩ := exists_reduced_longest_spec P b
  rw [weylCharacter, demazureWordOperator_eq_prod_map_of_isReduced P b hω hw]
  exact weylDenominator_mul_prod_map_demazureOperator P b hω hdesc (AddMonoidAlgebra.single lam 1)

/-- **Weyl-invariance of `weylCharacter P b lam`**: `w • χ_λ = χ_λ` for every `w ∈ W`. -/
theorem isWeylInvariant_weylCharacter (lam : M) : IsWeylInvariant P (weylCharacter P b lam) := by
  let _ := P.finite_weylGroup_of_base b
  obtain ⟨ω, hω, hw, hdesc⟩ := exists_reduced_longest_spec P b
  rw [weylCharacter, demazureWordOperator_eq_prod_map_of_isReduced P b hω hw]
  exact isWeylInvariant_prod_map_demazureOperator P b hω hdesc (AddMonoidAlgebra.single lam 1)

omit [P.IsReduced] in
private theorem isLeftRegular_weylDenominator : IsLeftRegular (weylDenominator P b) := by
  rw [weylDenominator_def]
  exact Finset.prod_induction _ IsLeftRegular (fun _ _ ha hb ↦ ha.mul hb) isRegular_one.left
    fun i _ ↦ P.isLeftRegular_one_sub_single_neg_root i

private noncomputable def weylGroupFlipEquiv : P.weylGroup ≃* P.flip.weylGroup where
  toFun := fun ⟨g, hg⟩ ↦ ⟨Equiv.autFlip P g, by
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact Subgroup.subset_closure ⟨i, (Equiv.autFlip_reflection i).symm⟩
    | one => simp [one_mem]
    | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv _ _ hx => simp [inv_mem hx]⟩
  invFun := fun ⟨g, hg⟩ ↦ ⟨(Equiv.autFlip P).symm g, by
    induction hg using Subgroup.closure_induction with
    | mem _ h =>
      obtain ⟨i, rfl⟩ := h
      exact Subgroup.subset_closure ⟨i, ((Equiv.autFlip P).symm_apply_eq.mpr
        (Equiv.autFlip_reflection i).symm).symm⟩
    | one => simp [one_mem]
    | mul _ _ _ _ hx hy => rw [map_mul]; exact mul_mem hx hy
    | inv _ _ hx => simp [inv_mem hx]⟩
  left_inv w := Subtype.ext ((Equiv.autFlip P).symm_apply_apply w.1)
  right_inv w := Subtype.ext ((Equiv.autFlip P).apply_symm_apply w.1)
  map_mul' v w := Subtype.ext (map_mul (Equiv.autFlip P) v.1 w.1)

private lemma weylSign_weylGroupFlipEquiv (w : P.weylGroup) :
    let _ := P.flip_isReduced
    weylSign P.flip b.flip (weylGroupFlipEquiv P w) = weylSign P b w := by
  have _ : P.flip.IsReduced := P.flip_isReduced
  have hinv : inversions P.flip b.flip (weylGroupFlipEquiv P w) = inversions P b w := by
    ext i
    have hp : ∀ j, b.flip.IsPos j ↔ b.IsPos j := fun j ↦ by
      rw [← mem_posRoots, posRoots_flip, mem_posRoots]
    have hsmul : (P.flip.weylGroupToPerm (weylGroupFlipEquiv P w)) i =
        (P.weylGroupToPerm w) i := Equiv.autFlip_smul_index w.1 i
    rw [mem_inversions, mem_inversions, hsmul, hp, hp]
  change (weylSign P.flip b.flip) (weylGroupFlipEquiv P w) = (weylSign P b) w
  rw [weylSign_apply, weylSign_apply, hinv]

private lemma one_sub_T_neg_factor (m : ℤ) :
    ∃ q : LaurentPolynomial ℤ,
      (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (-m) =
        (1 - LaurentPolynomial.T (-1)) * q ∧
      weightAugmentation ℤ q = m := by
  have hT (n : ℤ) : weightAugmentation ℤ (LaurentPolynomial.T n) = 1 := by
    rw [LaurentPolynomial.T, weightAugmentation_single]
  have hnat (k : ℕ) :
      (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (-(k : ℤ)) =
        (1 - LaurentPolynomial.T (-1)) * ∑ j ∈ Finset.range k, LaurentPolynomial.T (-(j : ℤ)) ∧
      weightAugmentation ℤ (∑ j ∈ Finset.range k, LaurentPolynomial.T (-(j : ℤ))) = k := by
    refine ⟨?_, by rw [map_sum]; simp [hT]⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ← ih, sub_mul, one_mul, ← LaurentPolynomial.T_add]
      push_cast; ring_nf
  rcases Int.eq_nat_or_neg m with ⟨k, rfl | rfl⟩
  · exact ⟨_, hnat k⟩
  · refine ⟨-LaurentPolynomial.T (k : ℤ) * ∑ j ∈ Finset.range k, LaurentPolynomial.T (-(j : ℤ)),
      ?_, by rw [map_mul, map_neg, hT, (hnat k).2]; ring⟩
    calc (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (-(-(k : ℤ)))
        = -LaurentPolynomial.T (k : ℤ) +
            LaurentPolynomial.T (k : ℤ) * LaurentPolynomial.T (-(k : ℤ)) := by
          rw [neg_neg, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]; abel
      _ = -LaurentPolynomial.T (k : ℤ) *
            ((1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (-(k : ℤ))) := by ring
      _ = _ := by rw [(hnat k).1]; ring

private lemma prod_height_mul_weightAugmentation_weylCharacter (lam : M) :
    (∏ α ∈ posRootsFinset P b, b.height α) * weightAugmentation M (weylCharacter P b lam) =
      ∏ α ∈ posRootsFinset P b, (P.coroot' α lam + b.flip.height α) := by
  have _ : P.flip.IsReduced := P.flip_isReduced
  have _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  have _ : Finite P.flip.weylGroup := P.flip.finite_weylGroup_of_base b.flip
  have _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  have _ : Fintype P.flip.weylGroup := Fintype.ofFinite P.flip.weylGroup
  set r2 := twoWeylVector P.flip b.flip
  set v := (2 : ℤ) • lam + twoWeylVector P b
  let φ : M →+ ℤ := (P.toLinearMap.flip r2).toAddMonoidHom
  let evM : AddMonoidAlgebra ℤ M →ₐ[ℤ] LaurentPolynomial ℤ :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℤ (LaurentPolynomial ℤ))
      { toFun := fun x ↦ LaurentPolynomial.T (2 * φ x.toAdd)
        map_one' := by simp
        map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, mul_add, LaurentPolynomial.T_add] }
      fun _ _ ↦ .all _ _
  let evN : AddMonoidAlgebra ℤ N →ₐ[ℤ] LaurentPolynomial ℤ :=
    AddMonoidAlgebra.liftNCAlgHom (Algebra.ofId ℤ (LaurentPolynomial ℤ))
      { toFun := fun y ↦ LaurentPolynomial.T (2 * P.toLinearMap v y.toAdd)
        map_one' := by simp
        map_mul' := fun x y ↦ by rw [toAdd_mul, map_add, mul_add, LaurentPolynomial.T_add] }
      fun _ _ ↦ .all _ _
  have hT (n : ℤ) : weightAugmentation ℤ (LaurentPolynomial.T n) = 1 := by
    rw [LaurentPolynomial.T, weightAugmentation_single]
  have hevM_s (x : M) : evM (single x 1) = LaurentPolynomial.T (2 * φ x) := by simp [evM]
  have hevN_s (y : N) : evN (single y 1) = LaurentPolynomial.T (2 * P.toLinearMap v y) := by
    simp [evN]
  have haug_evM (f : AddMonoidAlgebra ℤ M) :
      weightAugmentation ℤ (evM f) = weightAugmentation M f := by
    rw [← f.sum_coeff_single]; simp only [Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hab : single a (f.coeff a) =
        Algebra.algebraMap ℤ (AddMonoidAlgebra ℤ M) (f.coeff a) * single a 1 := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, smul_single, smul_eq_mul,
        mul_one]
    simp [hab, hevM_s, hT]
  have hpos_flip : posRootsFinset P.flip b.flip = posRootsFinset P b := by
    ext i; simp [mem_posRootsFinset, posRoots_flip]
  have hmain : LaurentPolynomial.T (φ (twoWeylVector P b)) * evM (weylDenominator P b) *
      evM (weylCharacter P b lam) =
      LaurentPolynomial.T (P.toLinearMap v r2) * evN (weylDenominator P.flip b.flip) := by
    rw [mul_assoc, ← map_mul, weylDenominator_mul_weylCharacter P b lam,
      ← dotAlternatization_one P.flip b.flip, dotAlternatization_single,
      AddMonoidAlgebra.one_def, dotAlternatization_single, map_sum, map_sum,
      Finset.mul_sum, Finset.mul_sum]
    refine Fintype.sum_equiv ((weylGroupFlipEquiv P).toEquiv.trans (Equiv.inv P.flip.weylGroup))
      _ _ fun w ↦ ?_
    simp only [Equiv.trans_apply, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, Equiv.inv_apply,
      map_zsmul, hevM_s, hevN_s, smul_zero, zero_sub, map_neg, mul_smul_comm,
      map_inv, Int.units_inv_eq_self]
    rw [← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add, weylSign_weylGroupFlipEquiv P b w]
    congr 2
    have h1 := congrArg φ (two_smul_intDotAction_add_twoWeylVector P b w lam)
    have h2 := congrArg (P.toLinearMap v)
      (smul_twoWeylVector_sub_twoWeylVector P.flip b.flip (weylGroupFlipEquiv P w)⁻¹)
    have h3 : P.toLinearMap (w • v) r2 = P.toLinearMap v ((weylGroupFlipEquiv P w)⁻¹ • r2) := by
      have heq := Equiv.toLinearMap_weightEquiv_autFlip w.1 v ((weylGroupFlipEquiv P w)⁻¹ • r2)
      have hL : (Equiv.weightEquiv w.1) v = w • v := rfl
      have hR : (Equiv.weightEquiv (Equiv.autFlip P w.1)) ((weylGroupFlipEquiv P w)⁻¹ • r2) =
          r2 := smul_inv_smul (weylGroupFlipEquiv P w) r2
      rwa [hL, hR] at heq
    rw [map_add, map_zsmul, zsmul_eq_mul, add_comm] at h1
    rw [map_sub, map_zsmul, zsmul_eq_mul, sub_eq_iff_eq_add] at h2
    calc φ (twoWeylVector P b) + 2 * φ (intDotAction P b w lam)
        = (P.toLinearMap v) ((weylGroupFlipEquiv P w)⁻¹ • r2) := h1.trans h3
      _ = _ := by rw [h2]; ring
  have hevM_den : evM (weylDenominator P b) =
      ∏ α ∈ posRootsFinset P b, (1 - LaurentPolynomial.T (-(4 * b.height α))) := by
    rw [weylDenominator_def, map_prod]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have hh : φ (P.root α) = 2 * b.height α := by
      simpa [φ, r2, RootPairing.coroot'] using
        coroot'_twoWeylVector_eq_two_mul_height_flip P.flip b.flip α
    rw [map_sub, map_one, hevM_s, map_neg, hh]; congr 2; ring
  have hevN_den : evN (weylDenominator P.flip b.flip) =
      ∏ α ∈ posRootsFinset P b,
        (1 - LaurentPolynomial.T (-(4 * (P.coroot' α lam + b.flip.height α)))) := by
    rw [weylDenominator_def, hpos_flip, map_prod]
    refine Finset.prod_congr rfl fun α _ ↦ ?_
    have hh : P.toLinearMap v (P.flip.root α) = 2 * (P.coroot' α lam + b.flip.height α) := by
      have hc := coroot'_twoWeylVector_eq_two_mul_height_flip P b α
      change P.coroot' α v = _
      rw [map_add, map_zsmul, zsmul_eq_mul, hc]; simp only [Int.cast_id]; ring
    rw [map_sub, map_one, hevN_s, map_neg, hh]; congr 2; ring
  choose qL hqL_eq hqL_aug using fun α ↦ one_sub_T_neg_factor (4 * b.height α)
  choose qR hqR_eq hqR_aug using
    fun α ↦ one_sub_T_neg_factor (4 * (P.coroot' α lam + b.flip.height α))
  have hfac (f : ι → ℤ) (q : ι → LaurentPolynomial ℤ)
      (hq : ∀ α, (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (-(f α)) =
        (1 - LaurentPolynomial.T (-1)) * q α) :
      ∏ α ∈ posRootsFinset P b, (1 - LaurentPolynomial.T (-(f α))) =
        (1 - LaurentPolynomial.T (-1)) ^ (posRootsFinset P b).card *
          ∏ α ∈ posRootsFinset P b, q α := by
    rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun α _ ↦ hq α
  rw [hevM_den, hevN_den, hfac _ qL hqL_eq, hfac _ qR hqR_eq] at hmain
  have hne : (1 : LaurentPolynomial ℤ) - LaurentPolynomial.T (-1) ≠ 0 := fun h0 ↦ by
    have hmul := congrArg (fun p ↦ (p * LaurentPolynomial.T (1 : ℤ)).coeff 1) h0
    rw [sub_mul, one_mul, ← LaurentPolynomial.T_add, neg_add_cancel, zero_mul,
      AddMonoidAlgebra.coeff_sub, LaurentPolynomial.T, AddMonoidAlgebra.coeff_single,
      LaurentPolynomial.T, AddMonoidAlgebra.coeff_single] at hmul
    simp at hmul
  have hcancel : LaurentPolynomial.T (φ (twoWeylVector P b)) *
      (∏ α ∈ posRootsFinset P b, qL α) * evM (weylCharacter P b lam) =
      LaurentPolynomial.T (P.toLinearMap v r2) * ∏ α ∈ posRootsFinset P b, qR α :=
    mul_left_cancel₀ (pow_ne_zero (posRootsFinset P b).card hne) (by linear_combination hmain)
  have haug := congrArg (weightAugmentation ℤ) hcancel
  simp only [map_mul, map_prod, hqL_aug, hqR_aug, haug_evM, hT, one_mul] at haug
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, mul_assoc] at haug
  exact mul_left_cancel₀ (pow_ne_zero (posRootsFinset P b).card (by norm_num : (4 : ℤ) ≠ 0)) haug

/-- **Integral Weyl dimension formula**: for every `λ : M`,
`(∏_{α > 0} ht(α^∨)) · ε(χ_λ) = ∏_{α > 0} (⟨α^∨, λ⟩ + ht(α^∨))`. -/
theorem prod_height_flip_mul_weightAugmentation_weylCharacter (lam : M) :
    (∏ α ∈ posRootsFinset P b, b.flip.height α) * weightAugmentation M (weylCharacter P b lam) =
      ∏ α ∈ posRootsFinset P b, (P.coroot' α lam + b.flip.height α) := by
  have h0 := prod_height_mul_weightAugmentation_weylCharacter P b 0
  have hchi0 : weylCharacter P b 0 = 1 := by
    rw [weylCharacter, ← AddMonoidAlgebra.one_def]; exact demazureWordOperator_one_apply P b _
  rw [hchi0, map_one, mul_one] at h0
  simp only [map_zero, zero_add] at h0
  rw [← h0]; exact prod_height_mul_weightAugmentation_weylCharacter P b lam

/-- **Weyl dimension formula** (rational quotient form):
`ε(χ_λ) = ∏_{α > 0} (⟨α^∨, λ⟩ + ht(α^∨)) / ht(α^∨)` in `ℚ`. -/
theorem weylDimensionFormula (lam : M) :
    (weightAugmentation M (weylCharacter P b lam) : ℚ) =
      ∏ α ∈ posRootsFinset P b,
        ((P.coroot' α lam + b.flip.height α : ℤ) : ℚ) / (b.flip.height α : ℚ) := by
  have hne : ∀ α ∈ posRootsFinset P b, (b.flip.height α : ℚ) ≠ 0 := fun α _ ↦
    Int.cast_ne_zero.mpr (b.flip.height_ne_zero α)
  rw [Finset.prod_div_distrib, eq_div_iff (Finset.prod_ne_zero_iff.mpr hne), mul_comm]
  exact_mod_cast prod_height_flip_mul_weightAugmentation_weylCharacter P b lam

/-- **Explicit-`ρ` Weyl dimension formula**: whenever `ρ ∈ M` satisfies `⟨αᵢ^∨, ρ⟩ = 1` for all
simple roots `αᵢ`, `ε(χ_λ) = ∏_{α > 0} ⟨α^∨, λ + ρ⟩ / ⟨α^∨, ρ⟩`. -/
theorem weylDimensionFormula_of_weylVector {ρ : M}
    (hρ : ∀ i ∈ b.support, P.coroot' i ρ = 1) (lam : M) :
    (weightAugmentation M (weylCharacter P b lam) : ℚ) =
      ∏ α ∈ posRootsFinset P b, (P.coroot' α (lam + ρ) : ℚ) / (P.coroot' α ρ : ℚ) := by
  have hρ_ht (α : ι) : P.coroot' α ρ = b.flip.height α := by
    simpa [RootPairing.coroot'] using apply_root_eq_height_zsmul P.flip b.flip
      (P.toLinearMap ρ).toAddMonoidHom (fun j hj ↦ hρ j (b.flip_support ▸ hj)) α
  rw [weylDimensionFormula P b lam]
  exact Finset.prod_congr rfl fun α _ ↦ by rw [map_add, hρ_ht α]

/-- **Strict positivity on the dominant chamber**: `0 < ε(χ_λ)` for every `λ ∈ dominantChamber`. -/
theorem weightAugmentation_weylCharacter_pos_of_mem_dominantChamber {lam : M}
    (hlam : lam ∈ dominantChamber P b) :
    0 < weightAugmentation M (weylCharacter P b lam) := by
  have _ : P.flip.IsReduced := P.flip_isReduced
  have hht {α : ι} (hα : α ∈ posRootsFinset P b) : 1 ≤ b.flip.height α :=
    one_le_height_of_mem_posRoots P.flip b.flip
      (posRoots_flip P b ▸ (mem_posRootsFinset P b α).mp hα)
  have hden : 0 < ∏ α ∈ posRootsFinset P b, b.flip.height α :=
    Finset.prod_pos fun α hα ↦ by have := hht hα; omega
  have hnum : 0 < ∏ α ∈ posRootsFinset P b, (P.coroot' α lam + b.flip.height α) :=
    Finset.prod_pos fun α hα ↦ by
      have h1 := coroot'_nonneg_of_mem_posRoots P b hlam ((mem_posRootsFinset P b α).mp hα)
      have h2 := hht hα; omega
  exact pos_of_mul_pos_right
    (prod_height_flip_mul_weightAugmentation_weylCharacter P b lam ▸ hnum) hden.le

/-- **Bott's character-level shifted-Weyl reflection law**: `χ_{w ⬝ λ} = sgn(w) • χ_λ`. -/
theorem weylCharacter_intDotAction (w : P.weylGroup) (lam : M) :
    weylCharacter P b (intDotAction P b w lam) = (weylSign P b w : ℤ) • weylCharacter P b lam := by
  have _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  have _ : Fintype P.weylGroup := Fintype.ofFinite P.weylGroup
  refine isLeftRegular_weylDenominator P b ?_; dsimp only
  rw [mul_smul_comm, weylDenominator_mul_weylCharacter, weylDenominator_mul_weylCharacter,
    dotAlternatization_single, dotAlternatization_single, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight w) _ _ fun v ↦ ?_
  simp only [Equiv.coe_mulRight, smul_smul, map_mul, Units.val_mul]
  rw [mul_comm (weylSign P b w : ℤ), mul_assoc, Int.units_coe_mul_self, mul_one]
  exact congrArg (fun x ↦ (weylSign P b v : ℤ) • single x 1) (intDotAction_mul P b v w lam).symm

/-- **Bott's Euler-characteristic shifted-Weyl reflection law**:
`ε(χ_{w ⬝ λ}) = sgn(w) · ε(χ_λ)`. -/
theorem weightAugmentation_weylCharacter_intDotAction (w : P.weylGroup) (lam : M) :
    weightAugmentation M (weylCharacter P b (intDotAction P b w lam)) =
      (weylSign P b w : ℤ) * weightAugmentation M (weylCharacter P b lam) := by
  rw [weylCharacter_intDotAction, map_zsmul, zsmul_eq_mul, Int.cast_id]

/-- **Exact vanishing criterion for `weylCharacter`**:
`χ_λ = 0` iff `∃ α ∈ Φ⁺, ⟨α^∨, λ⟩ + ht(α^∨) = 0`. -/
theorem weylCharacter_eq_zero_iff (lam : M) :
    weylCharacter P b lam = 0 ↔
      ∃ α ∈ posRoots P b, P.coroot' α lam + b.flip.height α = 0 := by
  constructor
  · intro h0
    have hmul := prod_height_flip_mul_weightAugmentation_weylCharacter P b lam
    rw [h0, map_zero, mul_zero, eq_comm, Finset.prod_eq_zero_iff] at hmul
    obtain ⟨α, hα, hval⟩ := hmul
    exact ⟨α, (mem_posRootsFinset P b α).mp hα, hval⟩
  · rintro ⟨α, -, hα⟩
    have h2 : P.coroot' α ((2 : ℤ) • lam + twoWeylVector P b) = 0 := by
      rw [map_add, map_zsmul, zsmul_eq_mul, coroot'_twoWeylVector_eq_two_mul_height_flip]
      simp only [Int.cast_id, Int.cast_ofNat]; omega
    have hfix : intDotAction P b (weylGroup.ofIdx P α) lam = lam := by
      refine eq_of_two_smul_eq P (add_right_cancel (b := twoWeylVector P b) ?_)
      rw [two_smul_intDotAction_add_twoWeylVector, ofIdx_smul_eq_self_of_coroot'_eq_zero h2]
    have hneg := weylCharacter_intDotAction P b (weylGroup.ofIdx P α) lam
    rw [hfix, weylSign_ofIdx, Units.val_neg, Units.val_one] at hneg
    have h2chi : (2 : ℤ) • weylCharacter P b lam = 0 := by
      calc (2 : ℤ) • weylCharacter P b lam
          = (1 : ℤ) • weylCharacter P b lam + (-1 : ℤ) • weylCharacter P b lam := by
            rw [← hneg, one_zsmul, two_smul]
        _ = 0 := by rw [← add_zsmul, add_neg_cancel, zero_zsmul]
    exact smul_right_injective _ two_ne_zero (h2chi.trans (smul_zero _).symm)

/-- **Exact vanishing criterion for `weightAugmentation M (weylCharacter P b lam)`**:
`ε(χ_λ) = 0` iff `∃ α ∈ Φ⁺, ⟨α^∨, λ⟩ + ht(α^∨) = 0`. -/
theorem weightAugmentation_weylCharacter_eq_zero_iff (lam : M) :
    weightAugmentation M (weylCharacter P b lam) = 0 ↔
      ∃ α ∈ posRoots P b, P.coroot' α lam + b.flip.height α = 0 :=
  ⟨fun h0 ↦ by
    obtain ⟨α, hα, hv⟩ := Finset.prod_eq_zero_iff.mp
      ((prod_height_flip_mul_weightAugmentation_weylCharacter P b lam).symm.trans
        (by rw [h0, mul_zero]))
    exact ⟨α, (mem_posRootsFinset P b α).mp hα, hv⟩,
   fun h ↦ by rw [(weylCharacter_eq_zero_iff P b lam).mpr h, map_zero]⟩

/-- **Borel--Weil--Bott classification dichotomy** on an arbitrary finite reduced integral root
datum: either `2λ + 2ρ` is singular and `χ_λ = 0`, or there is a unique `w ∈ W` with
`w ⬝ λ ∈ dominantChamber`, `χ_λ = (-1)^{ℓ(w)} • χ_{w ⬝ λ}`, and `0 < ε(χ_{w ⬝ λ})`. -/
theorem borelWeilBott_dichotomy (lam : M) :
    ((∃ α ∈ posRoots P b, P.coroot' α ((2 : ℤ) • lam + twoWeylVector P b) = 0) ∧
      weylCharacter P b lam = 0) ∨
    (∃ w : P.weylGroup,
      (intDotAction P b w lam ∈ dominantChamber P b ∧
        ∀ w' : P.weylGroup, intDotAction P b w' lam ∈ dominantChamber P b → w' = w) ∧
      weylCharacter P b lam =
        ((-1 : ℤ) ^ (weylCoxeterSystem P b).length w) •
          weylCharacter P b (intDotAction P b w lam) ∧
      0 < weightAugmentation M (weylCharacter P b (intDotAction P b w lam))) := by
  have _ : P.flip.IsReduced := P.flip_isReduced
  have _ : Finite P.weylGroup := P.finite_weylGroup_of_base b
  by_cases hsing : ∃ α ∈ posRoots P b, P.coroot' α ((2 : ℤ) • lam + twoWeylVector P b) = 0
  · refine Or.inl ⟨hsing, (weylCharacter_eq_zero_iff P b lam).mpr ?_⟩
    obtain ⟨α, hα, h0⟩ := hsing
    rw [map_add, map_zsmul, zsmul_eq_mul, coroot'_twoWeylVector_eq_two_mul_height_flip] at h0
    simp only [Int.cast_id, Int.cast_ofNat] at h0
    exact ⟨α, hα, by omega⟩
  · refine Or.inr ?_
    have hreg : IsRegularWeight P ((2 : ℤ) • lam + twoWeylVector P b) := by
      rw [isRegularWeight_iff]; intro i hi
      rcases (Set.mem_union i _ _).mp ((posRoots_union_negRoots P b).symm ▸ Set.mem_univ i) with
        hp | hn
      · exact hsing ⟨i, hp, hi⟩
      · let _ := P.indexNeg
        have hp : -i ∈ posRoots P b := by
          rwa [mem_posRoots, Base.IsPos.neg_iff_not, ← mem_negRoots]
        have hcor : P.coroot' (-i) ((2 : ℤ) • lam + twoWeylVector P b) = 0 := by
          change P.toLinearMap ((2 : ℤ) • lam + twoWeylVector P b) (P.coroot (-i)) = 0
          have hcn : P.coroot (-i) = -P.coroot i := by simp
          rw [hcn, map_neg, neg_eq_zero]; exact hi
        exact hsing ⟨-i, hp, hcor⟩
    obtain ⟨u, hu, huniq⟩ := existsUnique_mem_openWeylChamber_of_finite_weylGroup P b hreg
    have hdom_iff (w : P.weylGroup) :
        intDotAction P b w lam ∈ dominantChamber P b ↔
          (2 : ℤ) • lam + twoWeylVector P b ∈ openWeylChamber P b w⁻¹ := by
      rw [mem_openWeylChamber, inv_inv, ← two_smul_intDotAction_add_twoWeylVector,
        mem_dominantChamber, mem_openDominantChamber]
      refine forall₂_congr fun i hi ↦ ?_
      rw [map_add, map_zsmul, zsmul_eq_mul, coroot'_twoWeylVector P b hi]
      simp only [Int.cast_ofNat]; omega
    have hw_dom : intDotAction P b u⁻¹ lam ∈ dominantChamber P b := by
      rw [hdom_iff, inv_inv]; exact hu
    refine ⟨u⁻¹, ⟨hw_dom, fun w' hw' ↦ inv_injective (by
      have h := huniq w'⁻¹ ((hdom_iff w').mp hw'); rw [h, inv_inv])⟩, ?_,
      weightAugmentation_weylCharacter_pos_of_mem_dominantChamber P b hw_dom⟩
    have hmul := congrArg ((weylSign P b u⁻¹ : ℤ) • ·) (weylCharacter_intDotAction P b u⁻¹ lam)
    have hsign : (weylSign P b u⁻¹ : ℤ) = (-1 : ℤ) ^ (weylCoxeterSystem P b).length u⁻¹ := by
      rw [weylSign_apply, length_weylCoxeterSystem_eq]; simp
    rw [smul_smul, Int.units_coe_mul_self, one_smul, hsign] at hmul
    exact hmul.symm

end BorelWeilBott

end RootPairing

namespace Matrix.SpecialLinearGroup

open TauCeti TauCeti.SpecialLinear

attribute [local instance] Comodule.cofree

/-- **Type-`A₁` Demazure Euler characteristic across all chambers**: on the simply connected root
datum of type `A₁`, specializing `D_{s_α}(e^{m ϖ₁})` at `e^μ ↦ 1` yields `m + 1` for every
`m : ℤ`. -/
theorem typeAOne_demazure_eulerChar (m : ℤ) :
    RootPairing.weightAugmentation (Fin 1 → ℤ)
      ((DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator
        (DynkinType.typeASimpleIndex 1 (0 : Fin 1))
        (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m) 1)) = m + 1 := by
  rw [RootPairing.augmentation_demazureOperator_single, RootPairing.coroot', LinearMap.flip_apply,
    DynkinType.toLinearMap_typeASimplyConnectedRootDatum, DynkinType.coroot_typeASimpleIndex]
  simp

/-- **Agreement of the type-`A₁` Demazure Euler characteristic with `dim_k ∇_{SL₂}(χ_m)`** for
`m ≥ 0` over every field `k`, together with singular wall vanishing at `m = -1`. -/
theorem typeAOne_demazure_eulerChar_eq_finrank_costandard (k : Type*) [Field k] (m : ℕ) :
    RootPairing.weightAugmentation (Fin 1 → ℤ)
      ((DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator
        (DynkinType.typeASimpleIndex 1 (0 : Fin 1))
        (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (m : ℤ)) 1)) =
      (Module.finrank k
        (Bialgebra.costandardModule (Borel.coordinateMap k).hom (sl2BorelWeight k (m : ℤ))) : ℤ) ∧
    (DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator
        (DynkinType.typeASimpleIndex 1 (0 : Fin 1))
        (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ (-1 : ℤ)) 1) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [typeAOne_demazure_eulerChar, finrank_costandardModule_sl2BorelWeight]
    push_cast; ring
  · refine
      (DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator_single_of_coroot'_eq_neg_one
        _ ?_
    rw [RootPairing.coroot', LinearMap.flip_apply,
      DynkinType.toLinearMap_typeASimplyConnectedRootDatum, DynkinType.coroot_typeASimpleIndex]
    simp

/-- **Negative regular chamber Euler characteristic for type `A₁`**: for every integer `m < -1`,
the specialized Demazure Euler characteristic `ε(D_{s_α}(e^{m ϖ₁})) = m + 1` is strictly negative,
while `∇_{SL₂}(χ_m) = ⊥` over any field `k` (reflecting `dim_k H¹(ℙ¹_k, 𝓞(m)) = -m - 1 > 0`). -/
theorem typeAOne_demazure_eulerChar_neg_of_lt_neg_one (k : Type*) [Field k] {m : ℤ}
    (hm : m < -1) :
    RootPairing.weightAugmentation (Fin 1 → ℤ)
      ((DynkinType.typeASimplyConnectedRootDatum 1).demazureOperator
        (DynkinType.typeASimpleIndex 1 (0 : Fin 1))
        (AddMonoidAlgebra.single (fun _ : Fin 1 ↦ m) 1)) < 0 ∧
    Bialgebra.costandardModule (Borel.coordinateMap k).hom (sl2BorelWeight k m) = ⊥ :=
  ⟨by rw [typeAOne_demazure_eulerChar]; omega,
    costandardModule_sl2BorelWeight_eq_bot_of_neg k (by omega)⟩

end Matrix.SpecialLinearGroup
