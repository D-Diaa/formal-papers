module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Nilpotent.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Katz–Mazur Drinfeld Level Bases, $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ Torsors, and Strata

This module formalizes Drinfeld level-$N$ and $\pi^m$-basis structures on finite locally free
torsion schemes $\mathrm{Spec}(R[X]/(D(X)))$ following Katz–Mazur (*Arithmetic Moduli of Elliptic
Curves*, Annals of Math. Studies 108, Ch. 1, §§1.9–1.11, Theorem 1.10.1) and Harris–Taylor (*The
Geometry and Cohomology of Some Simple Shimura Varieties*, Annals of Math. Studies 151, §II.2).

## Main declarations

* Cartier divisors & Drinfeld level maps: `drinfeldDivisor`, `drinfeldDivisor_def`,
  `eval_drinfeldDivisor`, `eval_drinfeldDivisor_self`, `isRoot_drinfeldDivisor_self`,
  `X_sub_C_dvd_drinfeldDivisor`, `monic_drinfeldDivisor`, `natDegree_drinfeldDivisor`,
  `degree_drinfeldDivisor`, `coeff_zero_drinfeldDivisor`, `map_drinfeldDivisor`,
  `drinfeldDivisor_comp_equiv`, `IsDrinfeldLevelMap`, `isDrinfeldLevelMap_iff`,
  `IsDrinfeldLevelMap.map_zero`, `IsDrinfeldLevelMap.drinfeldDivisor_eq`,
  `IsDrinfeldLevelMap.monic`, `IsDrinfeldLevelMap.natDegree_eq`, `IsDrinfeldLevelMap.degree_eq`,
  `IsDrinfeldLevelMap.eval_eq_zero`, `IsDrinfeldLevelMap.eval_zero`,
  `IsDrinfeldLevelMap.coeff_zero`, `IsDrinfeldLevelMap.X_dvd`, `IsDrinfeldLevelMap.baseChange`,
  `isDrinfeldLevelMap_map_iff_of_injective`, `IsHomDrinfeldBasis`, `isHomDrinfeldBasis_iff`,
  `IsHomDrinfeldBasis.map_addLaw`, `IsHomDrinfeldBasis.isDrinfeldLevelMap`,
  `IsHomDrinfeldBasis.toAddMonoidHom`, `IsHomDrinfeldBasis.toAddMonoidHom_apply`,
  `IsHomDrinfeldBasis.baseChange`, `IsHomDrinfeldBasis.baseChange_add`.
* Concrete level grids & $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ right actions: `actAut`,
  `actAut_apply`, `actAut_refl`, `actAut_trans`, `actAut_actAut`, `drinfeldDivisor_actAut`,
  `isDrinfeldLevelMap_actAut_iff`, `isHomDrinfeldBasis_actAut_iff`, `LevelGrid`, `levelGrid_def`,
  `card_levelGrid`, `card_levelGrid_prime_pow`, `levelMulVecEquiv`, `levelMulVecEquiv_apply`,
  `levelMulVecEquiv_symm_apply`, `levelMulVecEquiv_one`, `levelMulVecEquiv_mul`, `actGL`,
  `actGL_apply`, `actGL_eq_actAut`, `actGL_one`, `actGL_mul`, `actGL_actGL`, `actGL_inv_self`,
  `actGL_self_inv`, `comp_actGL`, `drinfeldDivisor_actGL`, `isDrinfeldLevelMap_actGL_iff`,
  `isHomDrinfeldBasis_actGL_iff`.
* Étale separability, freeness & $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$-torsor structure:
  `eval_derivative_drinfeldDivisor`, `isUnit_eval_derivative_drinfeldDivisor_iff`,
  `separable_drinfeldDivisor_iff`, `IsDrinfeldLevelMap.separable_iff_forall_isUnit_derivative`,
  `IsDrinfeldLevelMap.isUnit_eval_derivative_of_separable`, `injective_of_pairwise_isUnit_sub`,
  `IsDrinfeldLevelMap.injective_of_forall_isUnit_derivative`,
  `IsDrinfeldLevelMap.injective_of_separable`, `actAut_eq_self_iff_of_injective`,
  `actGL_eq_self_iff_of_injective`, `actGL_injective_of_injective`,
  `IsDrinfeldLevelMap.actGL_eq_self_iff_of_separable`,
  `IsDrinfeldLevelMap.actGL_injective_of_separable`,
  `existsUnique_actAut_of_isHomDrinfeldBasis_of_separable`, `exists_gl_levelMulVecEquiv_eq`,
  `existsUnique_actGL_of_isHomDrinfeldBasis_of_separable`.
* Connected supersingular fiber (`D = X ^ |A|`): `drinfeldDivisor_zero`,
  `isDrinfeldLevelMap_zero`, `isHomDrinfeldBasis_zero_of_addLaw_zero`,
  `isHomDrinfeldBasis_add_zero`, `isDrinfeldLevelMap_X_pow_card_iff`,
  `isHomDrinfeldBasis_add_X_pow_card_iff`, `actGL_zero`, `not_separable_X_pow_of_two_le`.
* Coset factorization, subgroup restriction & level lowering: `cosetDrinfeldFactor`,
  `cosetDrinfeldFactor_def`, `eval_cosetDrinfeldFactor`, `map_cosetDrinfeldFactor`,
  `monic_cosetDrinfeldFactor`, `prod_cosetDrinfeldFactor_eq_drinfeldDivisor`,
  `natDegree_cosetDrinfeldFactor_eq_card_ker`, `drinfeldDivisor_comp_surjective`,
  `restrictSubgroup`, `restrictSubgroup_apply`, `cosetDrinfeldFactor_zero_eq_restrictSubgroup`,
  `drinfeldDivisor_restrictSubgroup_dvd`, `IsDrinfeldLevelMap.restrictSubgroup`,
  `IsHomDrinfeldBasis.restrictSubgroup`, `embedTorsionZMod`, `embedTorsionZMod_apply`,
  `embedTorsionLevel`, `embedTorsionLevel_apply`, `embedTorsionLevel_injective`, `reduceGL`,
  `reduceGL_apply`, `mulVec_embedTorsionLevel`, `actGL_comp_embedTorsionLevel`.
* Finite-field étale bases, supersingular witness & sharpness on `ZMod 4`:
  `drinfeldDivisor_id_finiteField`, `separable_X_pow_card_sub_X`,
  `isHomDrinfeldBasis_id_finiteField`, `etaleModFiveBasis`, `etaleModFiveBasis_apply`,
  `separable_X_pow_five_sub_X_modFive`, `isHomDrinfeldBasis_etaleModFiveBasis`,
  `isDrinfeldLevelMap_etaleModFiveBasis`, `actGL_etaleModFiveBasis_eq_self_iff`,
  `supersingularModThreeBasis`, `supersingularModThreeBasis_apply`, `card_levelGrid_two_three`,
  `isHomDrinfeldBasis_supersingularModThreeBasis`, `isDrinfeldLevelMap_supersingularModThree_iff`,
  `not_isReduced_zmod_four`, `nonReducedModFourBasis`, `nonReducedModFourBasis_apply`,
  `nonReducedModFourBasis_ne_zero`, `drinfeldDivisor_nonReducedModFourBasis`,
  `isHomDrinfeldBasis_nonReducedModFourBasis`, `exists_ne_zero_isHomDrinfeldBasis_zmod_four`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, Annals of Mathematics Studies,
  Vol. 108, Princeton University Press, 1985, Ch. 1, §§1.9–1.11, Theorem 1.10.1.
* M. Harris and R. Taylor, *The Geometry and Cohomology of Some Simple Shimura Varieties*, Annals
  of Mathematics Studies, Vol. 151, Princeton University Press, 2001, Ch. II, §II.2.
-/

@[expose] public section

open Polynomial

namespace ShimuraVarieties.KatzMazurBasis

/-! ### 1. Universal Drinfeld Cartier Divisors and Level Maps -/
section CartierDivisors
/-- The universal Cartier divisor polynomial $\prod_{a \in A} (X - \varphi(a)) \in R[X]$. -/
noncomputable def drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R]
    (φ : A → R) : Polynomial R := ∏ a : A, (X - C (φ a))

/-- Explicit product expansion of `drinfeldDivisor`. -/
theorem drinfeldDivisor_def {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) :
    drinfeldDivisor φ = ∏ a : A, (X - C (φ a)) := rfl

/-- Evaluating `drinfeldDivisor φ` at `x : R` yields $\prod_{a \in A} (x - \varphi(a))$. -/
@[simp] theorem eval_drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) (x : R) :
    (drinfeldDivisor φ).eval x = ∏ a : A, (x - φ a) := by
  rw [drinfeldDivisor_def, eval_prod]
  refine Finset.prod_congr rfl ?_
  intro a _
  simp

/-- Every section value `φ a` is an algebraic zero of `drinfeldDivisor φ`. -/
theorem eval_drinfeldDivisor_self {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) (a : A) :
    (drinfeldDivisor φ).eval (φ a) = 0 := by
  rw [eval_drinfeldDivisor]
  exact Finset.prod_eq_zero (Finset.mem_univ a) (sub_self (φ a))

/-- Every section value `φ a` is a polynomial root of `drinfeldDivisor φ`. -/
theorem isRoot_drinfeldDivisor_self {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) (a : A) :
    (drinfeldDivisor φ).IsRoot (φ a) := eval_drinfeldDivisor_self φ a

/-- Each linear factor `X - C (φ a)` divides `drinfeldDivisor φ` in `R[X]`. -/
theorem X_sub_C_dvd_drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) (a : A) :
    (X - C (φ a)) ∣ drinfeldDivisor φ := dvd_iff_isRoot.mpr (isRoot_drinfeldDivisor_self φ a)

/-- The universal Cartier divisor polynomial `drinfeldDivisor φ` is always monic. -/
theorem monic_drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) :
    (drinfeldDivisor φ).Monic := by
  rw [drinfeldDivisor_def]
  exact monic_prod_of_monic Finset.univ (fun a => X - C (φ a)) (fun a _ => monic_X_sub_C (φ a))

/-- Over any nontrivial commutative ring, `drinfeldDivisor φ` has `natDegree` equal to `|A|`. -/
@[simp] theorem natDegree_drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R] [Nontrivial R]
    (φ : A → R) : (drinfeldDivisor φ).natDegree = Fintype.card A := by
  rw [drinfeldDivisor_def]
  rw [natDegree_prod_of_monic Finset.univ (fun a => X - C (φ a)) (fun a _ => monic_X_sub_C (φ a))]
  have hsum : (∑ a : A, (X - C (φ a)).natDegree) = ∑ _a : A, 1 :=
    Finset.sum_congr rfl (fun a _ => natDegree_X_sub_C (φ a))
  rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Over any nontrivial commutative ring, `drinfeldDivisor φ` has polynomial `degree` `|A|`. -/
theorem degree_drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R] [Nontrivial R]
    (φ : A → R) : (drinfeldDivisor φ).degree = Fintype.card A := by
  rw [Polynomial.degree_eq_natDegree (monic_drinfeldDivisor φ).ne_zero, natDegree_drinfeldDivisor]

/-- Constant-term formula `(drinfeldDivisor φ).coeff 0 = (-1) ^ |A| * ∏ a, φ a`. -/
theorem coeff_zero_drinfeldDivisor {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) :
    (drinfeldDivisor φ).coeff 0 = (-1 : R) ^ Fintype.card A * ∏ a : A, φ a := by
  rw [coeff_zero_eq_eval_zero, eval_drinfeldDivisor]
  have hneg : (∏ a : A, (0 - φ a)) = ∏ a : A, ((-1 : R) * φ a) :=
    Finset.prod_congr rfl (fun a _ => by ring)
  rw [hneg, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]

/-- Functoriality of `drinfeldDivisor` under ring homomorphisms $\psi : R \to+* S$. -/
@[simp] theorem map_drinfeldDivisor {A R S : Type*} [Fintype A] [CommRing R] [CommRing S]
    (ψ : R →+* S) (φ : A → R) : (drinfeldDivisor φ).map ψ = drinfeldDivisor (ψ ∘ φ) := by
  rw [drinfeldDivisor_def, drinfeldDivisor_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl ?_
  intro a _
  simp

/-- Reindexing invariance of `drinfeldDivisor` along any bijection $e : B \simeq A$. -/
@[simp] theorem drinfeldDivisor_comp_equiv {A B R : Type*} [Fintype A] [Fintype B] [CommRing R]
    (e : B ≃ A) (φ : A → R) : drinfeldDivisor (φ ∘ e) = drinfeldDivisor φ := by
  rw [drinfeldDivisor_def, drinfeldDivisor_def]
  exact Fintype.prod_equiv e (fun b => X - C (φ (e b))) (fun a => X - C (φ a)) (fun _ => rfl)

/-- Katz–Mazur Cartier-divisor Drinfeld level predicate (Theorem 1.10.1): $\varphi(0) = 0$ and
`drinfeldDivisor φ = D`. -/
def IsDrinfeldLevelMap {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    (D : Polynomial R) (φ : A → R) : Prop := φ 0 = 0 ∧ drinfeldDivisor φ = D

/-- Unfolding characterization of `IsDrinfeldLevelMap`. -/
@[simp] theorem isDrinfeldLevelMap_iff {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} :
    IsDrinfeldLevelMap D φ ↔ φ 0 = 0 ∧ drinfeldDivisor φ = D := Iff.rfl

/-- Zero-section preservation for a Drinfeld level map. -/
theorem IsDrinfeldLevelMap.map_zero {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) : φ 0 = 0 := hφ.1

/-- Universal Cartier divisor identity `drinfeldDivisor φ = D` for a Drinfeld level map. -/
theorem IsDrinfeldLevelMap.drinfeldDivisor_eq {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) : drinfeldDivisor φ = D := hφ.2

/-- Any polynomial admitting a Drinfeld level map is automatically monic. -/
theorem IsDrinfeldLevelMap.monic {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) : D.Monic := by
  rw [← hφ.drinfeldDivisor_eq]
  exact monic_drinfeldDivisor φ

/-- Over a nontrivial ring, any polynomial admitting an $A$-level Drinfeld map has `natDegree`
equal to `Fintype.card A`. -/
theorem IsDrinfeldLevelMap.natDegree_eq {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    [Nontrivial R] {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) :
    D.natDegree = Fintype.card A := by rw [← hφ.drinfeldDivisor_eq, natDegree_drinfeldDivisor]

/-- Over a nontrivial ring, any polynomial admitting an $A$-level Drinfeld map has `degree` equal
to `Fintype.card A`. -/
theorem IsDrinfeldLevelMap.degree_eq {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    [Nontrivial R] {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) :
    D.degree = Fintype.card A := by rw [← hφ.drinfeldDivisor_eq, degree_drinfeldDivisor]

/-- Torsion vanishing: every section $\varphi(a)$ satisfies $D(\varphi(a)) = 0$ in $R$. -/
theorem IsDrinfeldLevelMap.eval_eq_zero {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) (a : A) : D.eval (φ a) = 0 := by
  rw [← hφ.drinfeldDivisor_eq]
  exact eval_drinfeldDivisor_self φ a

/-- Zero-section vanishing $D(0) = 0$ for any polynomial admitting a Drinfeld level map. -/
theorem IsDrinfeldLevelMap.eval_zero {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) : D.eval 0 = 0 := by
  simpa [hφ.map_zero] using hφ.eval_eq_zero 0

/-- Vanishing of the constant coefficient `D.coeff 0 = 0` for any Drinfeld torsion polynomial. -/
theorem IsDrinfeldLevelMap.coeff_zero {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) : D.coeff 0 = 0 := by
  rw [coeff_zero_eq_eval_zero]
  exact hφ.eval_zero

/-- Divisibility `X ∣ D` encoding schematic inclusion of the zero section. -/
theorem IsDrinfeldLevelMap.X_dvd {A R : Type*} [Fintype A] [Zero A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) : X ∣ D := by
  have hdvd : (X - C (φ 0)) ∣ D := by
    rw [← hφ.drinfeldDivisor_eq]
    exact X_sub_C_dvd_drinfeldDivisor φ 0
  simpa [hφ.map_zero] using hdvd

/-- Functorial base change of a Drinfeld level map along $\psi : R \to+* S$. -/
theorem IsDrinfeldLevelMap.baseChange {A R S : Type*} [Fintype A] [Zero A]
    [CommRing R] [CommRing S] (ψ : R →+* S) {D : Polynomial R} {φ : A → R}
    (hφ : IsDrinfeldLevelMap D φ) : IsDrinfeldLevelMap (D.map ψ) (ψ ∘ φ) := by
  refine ⟨?_, ?_⟩
  · simp [Function.comp_apply, hφ.map_zero]
  · rw [← map_drinfeldDivisor, hφ.drinfeldDivisor_eq]

/-- Faithful descent of `IsDrinfeldLevelMap` along an injective ring homomorphism. -/
theorem isDrinfeldLevelMap_map_iff_of_injective {A R S : Type*} [Fintype A] [Zero A]
    [CommRing R] [CommRing S] {ψ : R →+* S} (hψ : Function.Injective ψ)
    {D : Polynomial R} {φ : A → R} :
    IsDrinfeldLevelMap (D.map ψ) (ψ ∘ φ) ↔ IsDrinfeldLevelMap D φ := by
  refine ⟨fun h => ?_, fun h => h.baseChange ψ⟩
  rcases h with ⟨h0, hdiv⟩
  refine ⟨hψ (by simpa [Function.comp_apply] using h0), ?_⟩
  apply Polynomial.map_injective ψ hψ
  rwa [map_drinfeldDivisor]

/-- Group-law-compatible Drinfeld basis: `IsDrinfeldLevelMap D φ` combined with
`∀ a b, addLaw (φ a) (φ b) = φ (a + b)`. -/
def IsHomDrinfeldBasis {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R]
    (addLaw : R → R → R) (D : Polynomial R) (φ : A → R) : Prop :=
  (∀ a b : A, addLaw (φ a) (φ b) = φ (a + b)) ∧ IsDrinfeldLevelMap D φ

/-- Unfolding characterization of `IsHomDrinfeldBasis`. -/
@[simp] theorem isHomDrinfeldBasis_iff {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R]
    {addLaw : R → R → R} {D : Polynomial R} {φ : A → R} : IsHomDrinfeldBasis addLaw D φ ↔
      (∀ a b : A, addLaw (φ a) (φ b) = φ (a + b)) ∧ IsDrinfeldLevelMap D φ := Iff.rfl

/-- Addition-law compatibility extracted from `IsHomDrinfeldBasis`. -/
theorem IsHomDrinfeldBasis.map_addLaw {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R]
    {addLaw : R → R → R} {D : Polynomial R} {φ : A → R}
    (hφ : IsHomDrinfeldBasis addLaw D φ) (a b : A) : addLaw (φ a) (φ b) = φ (a + b) := hφ.1 a b

/-- Underlying Cartier-divisor level map extracted from `IsHomDrinfeldBasis`. -/
theorem IsHomDrinfeldBasis.isDrinfeldLevelMap {A R : Type*} [Fintype A] [AddCommGroup A]
    [CommRing R] {addLaw : R → R → R} {D : Polynomial R} {φ : A → R}
    (hφ : IsHomDrinfeldBasis addLaw D φ) : IsDrinfeldLevelMap D φ := hφ.2

/-- An additive homomorphism Drinfeld basis (`addLaw = (· + ·)`) packaged as $A \to+ R$. -/
def IsHomDrinfeldBasis.toAddMonoidHom {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R]
    {D : Polynomial R} {φ : A → R} (hφ : IsHomDrinfeldBasis (· + ·) D φ) : A →+ R where
  toFun := φ
  map_zero' := hφ.isDrinfeldLevelMap.map_zero
  map_add' a b := (hφ.map_addLaw a b).symm

/-- Applying `IsHomDrinfeldBasis.toAddMonoidHom` recovers $\varphi$. -/
@[simp] theorem IsHomDrinfeldBasis.toAddMonoidHom_apply {A R : Type*} [Fintype A] [AddCommGroup A]
    [CommRing R] {D : Polynomial R} {φ : A → R} (hφ : IsHomDrinfeldBasis (· + ·) D φ) (a : A) :
    hφ.toAddMonoidHom a = φ a := rfl

/-- Base change of `IsHomDrinfeldBasis` along $\psi : R \to+* S$ intertwining addition laws. -/
theorem IsHomDrinfeldBasis.baseChange {A R S : Type*} [Fintype A] [AddCommGroup A]
    [CommRing R] [CommRing S] {addLaw₁ : R → R → R} {addLaw₂ : S → S → S}
    (ψ : R →+* S) (hψ : ∀ x y : R, ψ (addLaw₁ x y) = addLaw₂ (ψ x) (ψ y))
    {D : Polynomial R} {φ : A → R} (hφ : IsHomDrinfeldBasis addLaw₁ D φ) :
    IsHomDrinfeldBasis addLaw₂ (D.map ψ) (ψ ∘ φ) := by
  refine ⟨fun a b => ?_, hφ.isDrinfeldLevelMap.baseChange ψ⟩
  simp only [Function.comp_apply, ← hψ, hφ.map_addLaw]

/-- Functorial base change of an additive homomorphism Drinfeld basis under $\psi : R \to+* S$. -/
theorem IsHomDrinfeldBasis.baseChange_add {A R S : Type*} [Fintype A] [AddCommGroup A]
    [CommRing R] [CommRing S] (ψ : R →+* S) {D : Polynomial R} {φ : A → R}
    (hφ : IsHomDrinfeldBasis (· + ·) D φ) :
    IsHomDrinfeldBasis (· + ·) (D.map ψ) (ψ ∘ φ) := hφ.baseChange ψ (map_add ψ)
end CartierDivisors

/-! ### 2. Automorphism Action and $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ Action on `LevelGrid` -/
section GLAction
/-- Contravariant right action of `A ≃+ A` on maps $\varphi : A \to R$ via
`(actAut e φ) a = φ (e a)`. -/
def actAut {A R : Type*} [AddCommGroup A] (e : A ≃+ A) (φ : A → R) : A → R := fun a => φ (e a)

/-- Pointwise evaluation of `actAut`. -/
@[simp] theorem actAut_apply {A R : Type*} [AddCommGroup A] (e : A ≃+ A) (φ : A → R) (a : A) :
    actAut e φ a = φ (e a) := rfl

/-- Identity law `actAut (AddEquiv.refl A) φ = φ` for the additive automorphism action. -/
@[simp] theorem actAut_refl {A R : Type*} [AddCommGroup A] (φ : A → R) :
    actAut (AddEquiv.refl A) φ = φ := rfl

/-- Right-action composition law `actAut (e₂.trans e₁) φ = actAut e₂ (actAut e₁ φ)`. -/
theorem actAut_trans {A R : Type*} [AddCommGroup A] (e₁ e₂ : A ≃+ A) (φ : A → R) :
    actAut (e₂.trans e₁) φ = actAut e₂ (actAut e₁ φ) := rfl

/-- Simp normal form collapsing nested `actAut` applications. -/
@[simp] theorem actAut_actAut {A R : Type*} [AddCommGroup A] (e₁ e₂ : A ≃+ A) (φ : A → R) :
    actAut e₂ (actAut e₁ φ) = actAut (e₂.trans e₁) φ := rfl

/-- Invariance of `drinfeldDivisor` under the additive automorphism action `actAut`. -/
@[simp] theorem drinfeldDivisor_actAut {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R]
    (e : A ≃+ A) (φ : A → R) : drinfeldDivisor (actAut e φ) = drinfeldDivisor φ :=
  drinfeldDivisor_comp_equiv e.toEquiv φ

private lemma isDrinfeldLevelMap_actAut_of {A R : Type*} [Fintype A] [AddCommGroup A]
    [CommRing R] {D : Polynomial R} (e : A ≃+ A) {φ : A → R} (h : IsDrinfeldLevelMap D φ) :
    IsDrinfeldLevelMap D (actAut e φ) := by
  refine ⟨by simp [h.map_zero], ?_⟩
  rw [drinfeldDivisor_actAut, h.drinfeldDivisor_eq]

/-- Exact invariance of `IsDrinfeldLevelMap` under `actAut`. -/
theorem isDrinfeldLevelMap_actAut_iff {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R]
    (D : Polynomial R) (e : A ≃+ A) (φ : A → R) :
    IsDrinfeldLevelMap D (actAut e φ) ↔ IsDrinfeldLevelMap D φ := by
  refine ⟨fun h => ?_, isDrinfeldLevelMap_actAut_of e⟩
  simpa [actAut_actAut] using isDrinfeldLevelMap_actAut_of e.symm h

/-- Exact invariance of `IsHomDrinfeldBasis` under `actAut`. -/
theorem isHomDrinfeldBasis_actAut_iff {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R]
    (addLaw : R → R → R) (D : Polynomial R) (e : A ≃+ A) (φ : A → R) :
    IsHomDrinfeldBasis addLaw D (actAut e φ) ↔ IsHomDrinfeldBasis addLaw D φ := by
  have step : ∀ (u : A ≃+ A) (ψ : A → R),
      IsHomDrinfeldBasis addLaw D ψ → IsHomDrinfeldBasis addLaw D (actAut u ψ) := fun u ψ hψ =>
    ⟨fun a b => by simp only [actAut_apply, map_add, hψ.map_addLaw],
      isDrinfeldLevelMap_actAut_of u hψ.isDrinfeldLevelMap⟩
  refine ⟨fun h => ?_, step e φ⟩
  simpa [actAut_actAut] using step e.symm (actAut e φ) h

/-- The concrete finite free $(\mathbb{Z}/N\mathbb{Z})^n$ torsion level module `Fin n → ZMod N`. -/
abbrev LevelGrid (n N : ℕ) : Type := Fin n → ZMod N

/-- Definitional unfolding of `LevelGrid n N`. -/
theorem levelGrid_def (n N : ℕ) : LevelGrid n N = (Fin n → ZMod N) := rfl

/-- For every nonzero modulus $N \ge 1$, `LevelGrid n N` has cardinality $N^n$. -/
theorem card_levelGrid (n N : ℕ) [NeZero N] : Fintype.card (LevelGrid n N) = N ^ n := by simp

/-- For every base $q \ge 1$ and exponent $m \ge 0$, `LevelGrid n (q ^ m)` has size $q^{m n}$. -/
theorem card_levelGrid_prime_pow (n q m : ℕ) [NeZero q] :
    Fintype.card (LevelGrid n (q ^ m)) = q ^ (m * n) := by rw [card_levelGrid, ← pow_mul]

/-- Matrix-vector multiplication by $g \in \mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ as an additive
equivalence `LevelGrid n N ≃+ LevelGrid n N`. -/
def levelMulVecEquiv {n N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) : LevelGrid n N ≃+ LevelGrid n N where
  toFun v := Matrix.mulVec g.val v
  invFun v := Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod N)) v
  left_inv v := by
    change Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod N)) (Matrix.mulVec g.val v) = v
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec]
  right_inv v := by
    change Matrix.mulVec g.val (Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod N)) v) = v
    rw [Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]
  map_add' u v := Matrix.mulVec_add g.val u v

/-- Forward evaluation of `levelMulVecEquiv`. -/
@[simp] theorem levelMulVecEquiv_apply {n N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (v : LevelGrid n N) :
    levelMulVecEquiv g v = Matrix.mulVec g.val v := rfl

/-- Inverse evaluation of `levelMulVecEquiv`. -/
@[simp] theorem levelMulVecEquiv_symm_apply {n N : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (v : LevelGrid n N) :
    (levelMulVecEquiv g).symm v = Matrix.mulVec (↑g⁻¹ : Matrix (Fin n) (Fin n) (ZMod N)) v := rfl

/-- `levelMulVecEquiv` sends `1` to `AddEquiv.refl (LevelGrid n N)`. -/
@[simp] theorem levelMulVecEquiv_one (n N : ℕ) :
    levelMulVecEquiv (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) =
      AddEquiv.refl (LevelGrid n N) := by
  ext v i
  change Matrix.mulVec (1 : Matrix (Fin n) (Fin n) (ZMod N)) v i = v i
  rw [Matrix.one_mulVec]

/-- `levelMulVecEquiv` converts matrix products to `(levelMulVecEquiv g₂).trans` composition. -/
theorem levelMulVecEquiv_mul {n N : ℕ} (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) :
    levelMulVecEquiv (g₁ * g₂) = (levelMulVecEquiv g₂).trans (levelMulVecEquiv g₁) := by
  ext v i
  change Matrix.mulVec (g₁.val * g₂.val) v i = Matrix.mulVec g₁.val (Matrix.mulVec g₂.val v) i
  rw [Matrix.mulVec_mulVec]

/-- Contravariant right action of $g \in \mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ on level-$N$ maps
`φ : LevelGrid n N → R`, defined by `actGL g φ v = φ (Matrix.mulVec g.val v)`. -/
def actGL {n N : ℕ} {R : Type*} (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N))
    (φ : LevelGrid n N → R) : LevelGrid n N → R := fun v => φ (Matrix.mulVec g.val v)

/-- Pointwise evaluation of `actGL`. -/
@[simp] theorem actGL_apply {n N : ℕ} {R : Type*}
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) (v : LevelGrid n N) :
    actGL g φ v = φ (Matrix.mulVec g.val v) := rfl

/-- Compatibility between `actGL` and `actAut` via `levelMulVecEquiv`. -/
theorem actGL_eq_actAut {n N : ℕ} {R : Type*}
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    actGL g φ = actAut (levelMulVecEquiv g) φ := rfl

/-- Identity law `actGL 1 φ = φ` for the right $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ action. -/
@[simp] theorem actGL_one {n N : ℕ} {R : Type*} (φ : LevelGrid n N → R) :
    actGL (1 : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) φ = φ := by
  rw [actGL_eq_actAut, levelMulVecEquiv_one, actAut_refl]

/-- Contravariant right-action multiplication law `actGL (g₁ * g₂) φ = actGL g₂ (actGL g₁ φ)`. -/
theorem actGL_mul {n N : ℕ} {R : Type*}
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    actGL (g₁ * g₂) φ = actGL g₂ (actGL g₁ φ) := by
  rw [actGL_eq_actAut, levelMulVecEquiv_mul, actAut_trans, ← actGL_eq_actAut, ← actGL_eq_actAut]

/-- Simp normal form combining nested `actGL` operations into a single matrix product. -/
@[simp] theorem actGL_actGL {n N : ℕ} {R : Type*}
    (g₁ g₂ : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    actGL g₂ (actGL g₁ φ) = actGL (g₁ * g₂) φ := (actGL_mul g₁ g₂ φ).symm

/-- Right-inverse cancellation `actGL g⁻¹ (actGL g φ) = φ`. -/
theorem actGL_inv_self {n N : ℕ} {R : Type*}
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    actGL g⁻¹ (actGL g φ) = φ := by simp

/-- Left-inverse cancellation `actGL g (actGL g⁻¹ φ) = φ`. -/
theorem actGL_self_inv {n N : ℕ} {R : Type*}
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    actGL g (actGL g⁻¹ φ) = φ := by simp

/-- Postcomposition commutes with the right $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ action. -/
theorem comp_actGL {n N : ℕ} {R S : Type*} (f : R → S)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    f ∘ actGL g φ = actGL g (f ∘ φ) := rfl

/-- Invariance of `drinfeldDivisor` under the right $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$
action. -/
@[simp] theorem drinfeldDivisor_actGL {n N : ℕ} {R : Type*} [NeZero N] [CommRing R]
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    drinfeldDivisor (actGL g φ) = drinfeldDivisor φ := by
  rw [actGL_eq_actAut, drinfeldDivisor_actAut]

/-- Exact invariance of `IsDrinfeldLevelMap` under $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$. -/
theorem isDrinfeldLevelMap_actGL_iff {n N : ℕ} {R : Type*} [NeZero N] [CommRing R]
    (D : Polynomial R) (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    IsDrinfeldLevelMap D (actGL g φ) ↔ IsDrinfeldLevelMap D φ := by
  rw [actGL_eq_actAut]
  exact isDrinfeldLevelMap_actAut_iff D (levelMulVecEquiv g) φ

/-- Exact invariance of `IsHomDrinfeldBasis` under $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$. -/
theorem isHomDrinfeldBasis_actGL_iff {n N : ℕ} {R : Type*} [NeZero N] [CommRing R]
    (addLaw : R → R → R) (D : Polynomial R)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) (φ : LevelGrid n N → R) :
    IsHomDrinfeldBasis addLaw D (actGL g φ) ↔ IsHomDrinfeldBasis addLaw D φ := by
  rw [actGL_eq_actAut]
  exact isHomDrinfeldBasis_actAut_iff addLaw D (levelMulVecEquiv g) φ
end GLAction

/-! ### 3. Étale Separability, Injectivity, Freeness, and $\mathrm{GL}_n$-Torsor Structure -/
section EtaleSeparability
private lemma isUnit_prod_finset {R ι : Type*} [CommRing R] (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, IsUnit (f i)) : IsUnit (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat]
    exact (h a (Finset.mem_insert_self a t)).mul
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

private lemma isUnit_of_isUnit_prod_finset {R ι : Type*} [CommRing R] {s : Finset ι}
    {f : ι → R} (hprod : IsUnit (∏ i ∈ s, f i)) {a : ι} (ha : a ∈ s) : IsUnit (f a) := by
  classical
  rw [← Finset.mul_prod_erase s f ha] at hprod
  exact isUnit_of_mul_isUnit_left hprod

private lemma dvd_of_eval_eq_zero_of_pairwise_isUnit_sub {R ι : Type*} [CommRing R]
    (s : Finset ι) (r : ι → R) (P : Polynomial R) (hroot : ∀ i ∈ s, P.eval (r i) = 0)
    (hunit : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (r i - r j)) : (∏ i ∈ s, (X - C (r i))) ∣ P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    have iht : (∏ i ∈ t, (X - C (r i))) ∣ P :=
      ih (fun i hi => hroot i (Finset.mem_insert_of_mem hi)) (fun i hi j hj hij =>
          hunit i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
    rcases iht with ⟨Q, hQ⟩
    have ha : P.eval (r a) = 0 := hroot a (Finset.mem_insert_self a t)
    rw [hQ, eval_mul, eval_prod] at ha
    have hprod_unit : IsUnit (∏ i ∈ t, (X - C (r i)).eval (r a)) := by
      refine isUnit_prod_finset t _ ?_
      intro i hi
      simp only [eval_sub, eval_X, eval_C]
      exact hunit a (Finset.mem_insert_self a t) i (Finset.mem_insert_of_mem hi)
        (fun h => hat (h ▸ hi))
    rcases hprod_unit with ⟨u, hu⟩
    rw [← hu] at ha
    have hQ0 : Q.eval (r a) = 0 := by
      have h1 : (↑u⁻¹ : R) * ((↑u : R) * Q.eval (r a)) = 0 := by rw [ha, mul_zero]
      rwa [← mul_assoc, Units.inv_mul, one_mul] at h1
    rcases dvd_iff_isRoot.mpr hQ0 with ⟨Q', hQ'⟩
    refine ⟨Q', ?_⟩
    rw [Finset.prod_insert hat, hQ, hQ']
    ring

/-- Explicit product formula for `(drinfeldDivisor φ).derivative` evaluated at `φ a`. -/
theorem eval_derivative_drinfeldDivisor {A R : Type*} [Fintype A] [DecidableEq A] [CommRing R]
    (φ : A → R) (a : A) : (drinfeldDivisor φ).derivative.eval (φ a) =
      ∏ b ∈ Finset.univ.erase a, (φ a - φ b) := by
  have hsplit : drinfeldDivisor φ = (X - C (φ a)) * ∏ b ∈ Finset.univ.erase a, (X - C (φ b)) := by
    rw [drinfeldDivisor_def]
    exact (Finset.mul_prod_erase Finset.univ (fun b => X - C (φ b)) (Finset.mem_univ a)).symm
  rw [hsplit, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  rw [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
  refine Finset.prod_congr rfl ?_
  intro b _
  simp

/-- Pointwise invertibility of `(drinfeldDivisor φ).derivative.eval (φ a)` is equivalent to
pairwise invertibility of $\varphi(a) - \varphi(b)$ for all distinct $a \neq b$. -/
theorem isUnit_eval_derivative_drinfeldDivisor_iff {A R : Type*} [Fintype A] [CommRing R]
    (φ : A → R) : (∀ a : A, IsUnit ((drinfeldDivisor φ).derivative.eval (φ a))) ↔
      ∀ a b : A, a ≠ b → IsUnit (φ a - φ b) := by
  classical
  refine ⟨fun h a b hab => ?_, fun h a => ?_⟩
  · have ha : IsUnit ((drinfeldDivisor φ).derivative.eval (φ a)) := h a
    rw [eval_derivative_drinfeldDivisor] at ha
    exact isUnit_of_isUnit_prod_finset ha (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)
  · rw [eval_derivative_drinfeldDivisor]
    exact isUnit_prod_finset (Finset.univ.erase a) _
      (fun b hb => h a b (Finset.mem_erase.mp hb).1.symm)

/-- Over any commutative ring $R$, global separability `(drinfeldDivisor φ).Separable` is
equivalent to pairwise unit separation `∀ a b, a ≠ b → IsUnit (φ a - φ b)`. -/
theorem separable_drinfeldDivisor_iff {A R : Type*} [Fintype A] [CommRing R] (φ : A → R) :
    (drinfeldDivisor φ).Separable ↔ ∀ a b : A, a ≠ b → IsUnit (φ a - φ b) := by
  classical
  refine ⟨fun hsep => ?_, fun hunit => ?_⟩
  · rw [← isUnit_eval_derivative_drinfeldDivisor_iff]
    intro a
    rcases hsep with ⟨u, v, huv⟩
    have hev := congrArg (Polynomial.eval (φ a)) huv
    rw [eval_add, eval_mul, eval_mul, eval_drinfeldDivisor_self, mul_zero, zero_add,
      eval_one] at hev
    have hcomm : (drinfeldDivisor φ).derivative.eval (φ a) * v.eval (φ a) = 1 := by
      rw [mul_comm, hev]
    exact ⟨⟨(drinfeldDivisor φ).derivative.eval (φ a), v.eval (φ a), hcomm, hev⟩, rfl⟩
  · have hderiv_unit : ∀ a : A, IsUnit ((drinfeldDivisor φ).derivative.eval (φ a)) :=
      (isUnit_eval_derivative_drinfeldDivisor_iff φ).mpr hunit
    choose u hu using fun a => (hderiv_unit a).exists_left_inv
    let E : A → Polynomial R := fun a => ∏ b ∈ Finset.univ.erase a, (X - C (φ b))
    let L : A → Polynomial R := fun a => C (u a) * E a
    let V : Polynomial R := ∑ a : A, C (u a ^ 2) * E a
    have hD_split : ∀ a : A, (X - C (φ a)) * E a = drinfeldDivisor φ := by
      intro a
      dsimp only [E]
      rw [drinfeldDivisor_def]
      exact Finset.mul_prod_erase Finset.univ (fun b => X - C (φ b)) (Finset.mem_univ a)
    have hL_congr : ∀ a : A, drinfeldDivisor φ ∣ (C (u a ^ 2) * E a *
        (drinfeldDivisor φ).derivative - L a) := by
      intro a
      have hroot_diff : ((drinfeldDivisor φ).derivative -
          C ((drinfeldDivisor φ).derivative.eval (φ a))).IsRoot (φ a) := by
        simp [IsRoot]
      rcases dvd_iff_isRoot.mpr hroot_diff with ⟨H, hH⟩
      refine ⟨C (u a ^ 2) * H, ?_⟩
      have h1 : C (u a) * C ((drinfeldDivisor φ).derivative.eval (φ a)) = 1 := by
        rw [← map_mul, hu a, map_one]
      have hu2 : (C (u a ^ 2) : Polynomial R) = C (u a) * C (u a) := by
        rw [sq, map_mul]
      calc C (u a ^ 2) * E a * (drinfeldDivisor φ).derivative - L a
            = C (u a ^ 2) * E a * ((drinfeldDivisor φ).derivative -
                C ((drinfeldDivisor φ).derivative.eval (φ a))) +
              (C (u a) * (C (u a) * C ((drinfeldDivisor φ).derivative.eval (φ a))) * E a -
                L a) := by
                dsimp only [L]
                rw [hu2]
                ring
        _ = C (u a ^ 2) * E a * ((X - C (φ a)) * H) + (C (u a) * 1 * E a - C (u a) * E a) := by
                rw [hH, h1]
        _ = ((X - C (φ a)) * E a) * (C (u a ^ 2) * H) := by ring
        _ = drinfeldDivisor φ * (C (u a ^ 2) * H) := by rw [hD_split a]
    have hsum_dvd : drinfeldDivisor φ ∣ (V * (drinfeldDivisor φ).derivative - ∑ a : A, L a) := by
      have hV : V * (drinfeldDivisor φ).derivative - ∑ a : A, L a =
          ∑ a : A, (C (u a ^ 2) * E a * (drinfeldDivisor φ).derivative - L a) := by
        dsimp only [V]
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
      rw [hV]
      exact Finset.dvd_sum (fun a _ => hL_congr a)
    have hlagrange : drinfeldDivisor φ ∣ (1 - ∑ a : A, L a) := by
      rw [drinfeldDivisor_def]
      refine dvd_of_eval_eq_zero_of_pairwise_isUnit_sub Finset.univ φ
        (1 - ∑ a : A, L a) ?_ (fun a _ b _ hab => hunit a b hab)
      intro a₀ _
      change (evalRingHom (φ a₀)) (1 - ∑ a : A, L a) = 0
      rw [map_sub, map_one, map_sum]
      simp only [coe_evalRingHom]
      have hsum_eval : (∑ a : A, (L a).eval (φ a₀)) = (L a₀).eval (φ a₀) := by
        refine Finset.sum_eq_single a₀ ?_ (fun hmem => False.elim (hmem (Finset.mem_univ a₀)))
        intro a _ ha
        dsimp only [L, E]
        rw [eval_mul, eval_C, eval_prod]
        have hzero : (∏ b ∈ Finset.univ.erase a, (X - C (φ b)).eval (φ a₀)) = 0 := by
          refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨ha.symm, Finset.mem_univ a₀⟩) ?_
          simp
        rw [hzero, mul_zero]
      rw [hsum_eval]
      dsimp only [L, E]
      have hE : (∏ b ∈ Finset.univ.erase a₀, (X - C (φ b))).eval (φ a₀) =
          (drinfeldDivisor φ).derivative.eval (φ a₀) := by
        rw [eval_derivative_drinfeldDivisor, eval_prod]
        refine Finset.prod_congr rfl ?_
        intro b _
        simp
      rw [eval_mul, eval_C, hE, hu a₀, sub_self]
    have hdvd_one : drinfeldDivisor φ ∣ (1 - V * (drinfeldDivisor φ).derivative) := by
      have hsub := dvd_sub hlagrange hsum_dvd
      have heq : (1 - ∑ a : A, L a) - (V * (drinfeldDivisor φ).derivative - ∑ a : A, L a) =
          1 - V * (drinfeldDivisor φ).derivative := by ring
      rwa [heq] at hsub
    rcases hdvd_one with ⟨U, hU⟩
    refine ⟨U, V, ?_⟩
    calc U * drinfeldDivisor φ + V * (drinfeldDivisor φ).derivative
          = drinfeldDivisor φ * U + V * (drinfeldDivisor φ).derivative := by ring
      _ = (1 - V * (drinfeldDivisor φ).derivative) + V * (drinfeldDivisor φ).derivative := by
          rw [← hU]
      _ = 1 := by ring

/-- For any Drinfeld level map `IsDrinfeldLevelMap D φ`, `D.Separable` is equivalent to
pointwise unit differential `∀ a : A, IsUnit (D.derivative.eval (φ a))`. -/
theorem IsDrinfeldLevelMap.separable_iff_forall_isUnit_derivative {A R : Type*}
    [Fintype A] [Zero A] [CommRing R] {D : Polynomial R} {φ : A → R} (hφ : IsDrinfeldLevelMap D φ) :
    D.Separable ↔ ∀ a : A, IsUnit (D.derivative.eval (φ a)) := by
  rw [← hφ.drinfeldDivisor_eq, separable_drinfeldDivisor_iff,
    isUnit_eval_derivative_drinfeldDivisor_iff]

/-- If $D$ is separable, then `D.derivative.eval (φ a)` is a unit in $R$ for every $a \in A$. -/
theorem IsDrinfeldLevelMap.isUnit_eval_derivative_of_separable {A R : Type*}
    [Fintype A] [Zero A] [CommRing R] {D : Polynomial R} {φ : A → R}
    (hφ : IsDrinfeldLevelMap D φ) (hsep : D.Separable) (a : A) :
    IsUnit (D.derivative.eval (φ a)) := (hφ.separable_iff_forall_isUnit_derivative.mp hsep) a

/-- Over a nontrivial commutative ring, pairwise unit differences force $\varphi$ to be
injective. -/
theorem injective_of_pairwise_isUnit_sub {A R : Type*} [CommRing R] [Nontrivial R]
    {φ : A → R} (hunit : ∀ a b : A, a ≠ b → IsUnit (φ a - φ b)) : Function.Injective φ := by
  intro a b hab
  by_contra hne
  have hu : IsUnit (φ a - φ b) := hunit a b hne
  rw [hab, sub_self] at hu
  exact not_isUnit_zero hu

/-- Étale differential injectivity: over a nontrivial ring, unit derivatives at all `φ a` force
any `IsDrinfeldLevelMap D φ` to be injective. -/
theorem IsDrinfeldLevelMap.injective_of_forall_isUnit_derivative {A R : Type*}
    [Fintype A] [Zero A] [CommRing R] [Nontrivial R] {D : Polynomial R} {φ : A → R}
    (hφ : IsDrinfeldLevelMap D φ) (hderiv : ∀ a : A, IsUnit (D.derivative.eval (φ a))) :
    Function.Injective φ := by
  have hderiv' : ∀ a : A, IsUnit ((drinfeldDivisor φ).derivative.eval (φ a)) := by
    simpa [hφ.drinfeldDivisor_eq] using hderiv
  exact injective_of_pairwise_isUnit_sub
    ((isUnit_eval_derivative_drinfeldDivisor_iff φ).mp hderiv')

/-- Étale separability injectivity: over a nontrivial commutative ring, if $D \in R[X]$ is
separable, then every Drinfeld level map `IsDrinfeldLevelMap D φ` is injective. -/
theorem IsDrinfeldLevelMap.injective_of_separable {A R : Type*}
    [Fintype A] [Zero A] [CommRing R] [Nontrivial R] {D : Polynomial R} {φ : A → R}
    (hφ : IsDrinfeldLevelMap D φ) (hsep : D.Separable) : Function.Injective φ :=
  hφ.injective_of_forall_isUnit_derivative (hφ.isUnit_eval_derivative_of_separable hsep)

/-- Freeness of the `A ≃+ A` action on injective maps $\varphi : A \to R$. -/
theorem actAut_eq_self_iff_of_injective {A R : Type*} [AddCommGroup A]
    {φ : A → R} (hφ : Function.Injective φ) (e : A ≃+ A) :
    actAut e φ = φ ↔ e = AddEquiv.refl A := by
  refine ⟨fun h => ?_, fun h => by rw [h, actAut_refl]⟩
  ext a
  exact hφ (congrFun h a)

/-- Freeness of the $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ action on injective level maps
`φ : LevelGrid n N → R`: `actGL g φ = φ ↔ g = 1`. -/
theorem actGL_eq_self_iff_of_injective {n N : ℕ} {R : Type*}
    {φ : LevelGrid n N → R} (hφ : Function.Injective φ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) : actGL g φ = φ ↔ g = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [h, actGL_one]⟩
  ext i j
  have hv : Matrix.mulVec g.val (Pi.single j (1 : ZMod N)) = Pi.single j (1 : ZMod N) :=
    hφ (congrFun h (Pi.single j 1))
  have hcol := congrFun hv i
  rw [Matrix.mulVec_single_one] at hcol
  simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hcol

/-- Orbit injectivity of `actGL` on any injective map `φ : LevelGrid n N → R`. -/
theorem actGL_injective_of_injective {n N : ℕ} {R : Type*}
    {φ : LevelGrid n N → R} (hφ : Function.Injective φ) :
    Function.Injective (fun g : Matrix.GeneralLinearGroup (Fin n) (ZMod N) => actGL g φ) := by
  intro g₁ g₂ h
  have hinv : actGL g₂⁻¹ (actGL g₁ φ) = actGL g₂⁻¹ (actGL g₂ φ) := congrArg (actGL g₂⁻¹) h
  rw [actGL_actGL, actGL_inv_self] at hinv
  exact mul_inv_eq_one.mp ((actGL_eq_self_iff_of_injective hφ (g₁ * g₂⁻¹)).mp hinv)

/-- Étale stabilizer freeness: over a nontrivial ring, if `D.Separable` and
`IsDrinfeldLevelMap D φ`, then `actGL g φ = φ ↔ g = 1`. -/
theorem IsDrinfeldLevelMap.actGL_eq_self_iff_of_separable {n N : ℕ} {R : Type*}
    [NeZero N] [CommRing R] [Nontrivial R] {D : Polynomial R} {φ : LevelGrid n N → R}
    (hφ : IsDrinfeldLevelMap D φ) (hsep : D.Separable)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) :
    actGL g φ = φ ↔ g = 1 := actGL_eq_self_iff_of_injective (hφ.injective_of_separable hsep) g

/-- Étale orbit injectivity: over a nontrivial ring, if `D.Separable` and
`IsDrinfeldLevelMap D φ`, then `g ↦ actGL g φ` is injective on
$\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$. -/
theorem IsDrinfeldLevelMap.actGL_injective_of_separable {n N : ℕ} {R : Type*}
    [NeZero N] [CommRing R] [Nontrivial R] {D : Polynomial R} {φ : LevelGrid n N → R}
    (hφ : IsDrinfeldLevelMap D φ) (hsep : D.Separable) :
    Function.Injective (fun g : Matrix.GeneralLinearGroup (Fin n) (ZMod N) => actGL g φ) :=
  actGL_injective_of_injective (hφ.injective_of_separable hsep)

/-- Simply transitive `(A ≃+ A)`-torsor property over an integral domain: any two separable
homomorphism Drinfeld bases $\varphi_1, \varphi_2 : A \to R$ for $(D, \mathrm{addLaw})$ differ by
a unique $e : A \simeq+ A$. -/
theorem existsUnique_actAut_of_isHomDrinfeldBasis_of_separable {A R : Type*}
    [Fintype A] [AddCommGroup A] [CommRing R] [IsDomain R]
    {addLaw : R → R → R} {D : Polynomial R} {φ₁ φ₂ : A → R}
    (h₁ : IsHomDrinfeldBasis addLaw D φ₁) (h₂ : IsHomDrinfeldBasis addLaw D φ₂)
    (hsep : D.Separable) : ∃! e : A ≃+ A, actAut e φ₂ = φ₁ := by
  have hinj₁ : Function.Injective φ₁ := h₁.isDrinfeldLevelMap.injective_of_separable hsep
  have hinj₂ : Function.Injective φ₂ := h₂.isDrinfeldLevelMap.injective_of_separable hsep
  have hmem : ∀ a : A, ∃ b : A, φ₂ b = φ₁ a := fun a => by
    have hroot : (drinfeldDivisor φ₂).eval (φ₁ a) = 0 := by
      rw [h₂.isDrinfeldLevelMap.drinfeldDivisor_eq]
      exact h₁.isDrinfeldLevelMap.eval_eq_zero a
    rw [eval_drinfeldDivisor, Finset.prod_eq_zero_iff] at hroot
    rcases hroot with ⟨b, _, hb⟩
    exact ⟨b, (sub_eq_zero.mp hb).symm⟩
  choose f hf using hmem
  have hfinj : Function.Injective f := fun a₁ a₂ hfa => hinj₁ (by rw [← hf a₁, ← hf a₂, hfa])
  have hf_bij : Function.Bijective f := Finite.injective_iff_bijective.mp hfinj
  have hf_add : ∀ a b : A, f (a + b) = f a + f b := fun a b =>
    hinj₂ (by rw [hf (a + b), ← h₁.map_addLaw a b, ← hf a, ← hf b, h₂.map_addLaw])
  let e₀ : A ≃+ A := { Equiv.ofBijective f hf_bij with map_add' := hf_add }
  refine ⟨e₀, funext hf, ?_⟩
  intro e he
  ext a
  apply hinj₂
  have hea : φ₂ (e a) = φ₁ a := congrFun he a
  rw [hea, ← hf a]
  rfl

private lemma addMonoidHom_map_smul_zmod {n N : ℕ} (f : LevelGrid n N →+ LevelGrid n N)
    (c : ZMod N) (v : LevelGrid n N) : f (c • v) = c • f v := by
  rcases ZMod.intCast_surjective c with ⟨z, rfl⟩
  have hsmul : ∀ w : LevelGrid n N, (z : ZMod N) • w = z • w := by
    intro w
    ext i
    simp [zsmul_eq_mul]
  rw [hsmul, hsmul, map_zsmul]

/-- Every additive group automorphism of `LevelGrid n N` is induced via `levelMulVecEquiv` by a
matrix in $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$. -/
theorem exists_gl_levelMulVecEquiv_eq {n N : ℕ} (e : LevelGrid n N ≃+ LevelGrid n N) :
    ∃ g : Matrix.GeneralLinearGroup (Fin n) (ZMod N), levelMulVecEquiv g = e := by
  let M : Matrix (Fin n) (Fin n) (ZMod N) := fun i j => e (Pi.single j 1) i
  let Minv : Matrix (Fin n) (Fin n) (ZMod N) := fun i j => e.symm (Pi.single j 1) i
  have hmulVec : ∀ (f : LevelGrid n N →+ LevelGrid n N) (v : LevelGrid n N),
      Matrix.mulVec (fun i j => f (Pi.single j 1) i) v = f v := by
    intro f v
    have hv_sum : v = ∑ j : Fin n, v j • Pi.single j (1 : ZMod N) := by
      ext i
      simp [Finset.sum_apply, Pi.single_apply]
    have hf_sum : f v = ∑ j : Fin n, v j • f (Pi.single j (1 : ZMod N)) := by
      conv_lhs => rw [hv_sum]
      rw [map_sum]
      exact Finset.sum_congr rfl
        (fun j _ => addMonoidHom_map_smul_zmod f (v j) (Pi.single j 1))
    ext i
    rw [hf_sum, Finset.sum_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hM : ∀ v : LevelGrid n N, Matrix.mulVec M v = e v := hmulVec e.toAddMonoidHom
  have hMinv : ∀ v : LevelGrid n N, Matrix.mulVec Minv v = e.symm v := hmulVec e.symm.toAddMonoidHom
  have h1 : M * Minv = 1 := by
    ext i j
    have hv := congrFun (hM (Matrix.mulVec Minv (Pi.single j 1))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hMinv, e.apply_symm_apply] at hv
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hv
  have h2 : Minv * M = 1 := by
    ext i j
    have hv := congrFun (hMinv (Matrix.mulVec M (Pi.single j 1))) i
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, hM, e.symm_apply_apply] at hv
    simpa [Matrix.one_apply, Pi.single_apply, eq_comm] using hv
  let g : Matrix.GeneralLinearGroup (Fin n) (ZMod N) := ⟨M, Minv, h1, h2⟩
  refine ⟨g, ?_⟩
  ext v i
  rw [levelMulVecEquiv_apply]
  exact congrFun (hM v) i

/-- Full Katz–Mazur Étale $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$-Torsor Theorem: over any integral
domain $R$, if $D \in R[X]$ is separable, then $\mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ acts simply
transitively via `actGL` on `IsHomDrinfeldBasis addLaw D φ` on `LevelGrid n N`. -/
theorem existsUnique_actGL_of_isHomDrinfeldBasis_of_separable {n N : ℕ} {R : Type*}
    [NeZero N] [CommRing R] [IsDomain R] {addLaw : R → R → R} {D : Polynomial R}
    {φ₁ φ₂ : LevelGrid n N → R}
    (h₁ : IsHomDrinfeldBasis addLaw D φ₁) (h₂ : IsHomDrinfeldBasis addLaw D φ₂)
    (hsep : D.Separable) : ∃! g : Matrix.GeneralLinearGroup (Fin n) (ZMod N), actGL g φ₂ = φ₁ := by
  rcases existsUnique_actAut_of_isHomDrinfeldBasis_of_separable h₁ h₂ hsep with ⟨e, he, _⟩
  rcases exists_gl_levelMulVecEquiv_eq e with ⟨g, hg⟩
  refine ⟨g, ?_, ?_⟩
  · dsimp only
    rw [actGL_eq_actAut, hg, he]
  · intro g' hg'
    apply h₂.isDrinfeldLevelMap.actGL_injective_of_separable hsep
    dsimp only
    rw [hg', actGL_eq_actAut, hg, he]
end EtaleSeparability

/-! ### 4. Connected Supersingular Fiber (`D = X ^ Fintype.card A`) in Characteristic $p$ -/
section SupersingularFiber
/-- For `0 : A → R`, the universal Cartier divisor equals $X^{|A|}$. -/
@[simp] theorem drinfeldDivisor_zero {A R : Type*} [Fintype A] [CommRing R] :
    drinfeldDivisor (0 : A → R) = (X ^ Fintype.card A : Polynomial R) := by
  rw [drinfeldDivisor_def]
  have hcongr : (∏ a : A, (X - C ((0 : A → R) a))) = ∏ _a : A, (X : Polynomial R) := by
    refine Finset.prod_congr rfl ?_
    intro _ _
    simp
  rw [hcongr, Finset.prod_const, Finset.card_univ]

/-- Over every commutative ring $R$, `0 : A → R` is a Drinfeld level map for $X^{|A|}$. -/
theorem isDrinfeldLevelMap_zero {A R : Type*} [Fintype A] [Zero A] [CommRing R] :
    IsDrinfeldLevelMap (X ^ Fintype.card A : Polynomial R) (0 : A → R) :=
  ⟨rfl, drinfeldDivisor_zero⟩

/-- For any formal group law with `addLaw 0 0 = 0`, `0 : A → R` is a homomorphism Drinfeld basis
for $X^{|A|}$. -/
theorem isHomDrinfeldBasis_zero_of_addLaw_zero {A R : Type*} [Fintype A] [AddCommGroup A]
    [CommRing R] {addLaw : R → R → R} (h0 : addLaw 0 0 = 0) :
    IsHomDrinfeldBasis addLaw (X ^ Fintype.card A : Polynomial R) (0 : A → R) :=
  ⟨fun _ _ => h0, isDrinfeldLevelMap_zero⟩

/-- Over every commutative ring $R$, `0 : A → R` satisfies
`IsHomDrinfeldBasis (· + ·) (X ^ Fintype.card A) 0`. -/
theorem isHomDrinfeldBasis_add_zero {A R : Type*} [Fintype A] [AddCommGroup A] [CommRing R] :
    IsHomDrinfeldBasis (· + ·) (X ^ Fintype.card A : Polynomial R) (0 : A → R) :=
  isHomDrinfeldBasis_zero_of_addLaw_zero (add_zero 0)

/-- Connected supersingular fiber collapse (Katz–Mazur §1.10): over any reduced commutative ring
`[IsReduced R]`, $\varphi = 0$ is the unique Drinfeld level map for $D = X^{|A|}$. -/
theorem isDrinfeldLevelMap_X_pow_card_iff {A R : Type*} [Fintype A] [Zero A]
    [CommRing R] [IsReduced R] {φ : A → R} :
    IsDrinfeldLevelMap (X ^ Fintype.card A : Polynomial R) φ ↔ φ = 0 := by
  refine ⟨fun h => ?_, fun h => h ▸ isDrinfeldLevelMap_zero⟩
  ext a
  have hev : (X ^ Fintype.card A : Polynomial R).eval (φ a) = 0 := h.eval_eq_zero a
  rw [eval_pow, eval_X] at hev
  exact isNilpotent_iff_eq_zero.mp ⟨Fintype.card A, hev⟩

/-- Over `[IsReduced R]`, `IsHomDrinfeldBasis (· + ·) (X ^ |A|) φ` holds iff $\varphi = 0$. -/
theorem isHomDrinfeldBasis_add_X_pow_card_iff {A R : Type*} [Fintype A] [AddCommGroup A]
    [CommRing R] [IsReduced R] {φ : A → R} :
    IsHomDrinfeldBasis (· + ·) (X ^ Fintype.card A : Polynomial R) φ ↔ φ = 0 := by
  refine ⟨fun h => isDrinfeldLevelMap_X_pow_card_iff.mp h.isDrinfeldLevelMap, ?_⟩
  intro h
  rw [h]
  exact isHomDrinfeldBasis_add_zero

/-- Every $g \in \mathrm{GL}_n(\mathbb{Z}/N\mathbb{Z})$ fixes `0 : LevelGrid n N → R`. -/
@[simp] theorem actGL_zero {n N : ℕ} {R : Type*} [Zero R]
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod N)) : actGL g (0 : LevelGrid n N → R) = 0 := rfl

/-- Over any nontrivial commutative ring $R$, $X^k$ is never separable for $k \ge 2$. -/
theorem not_separable_X_pow_of_two_le {R : Type*} [CommRing R] [Nontrivial R] {k : ℕ} (hk : 2 ≤ k) :
    ¬ (X ^ k : Polynomial R).Separable := by
  intro hsep
  rcases hsep with ⟨u, v, huv⟩
  rcases Nat.exists_eq_add_of_le hk with ⟨m, rfl⟩
  have hev := congrArg (Polynomial.eval (0 : R)) huv
  have hpow0 : (X ^ (2 + m) : Polynomial R).eval 0 = 0 := by
    rw [eval_pow, eval_X, zero_pow (by omega)]
  have hderiv0 : (X ^ (2 + m) : Polynomial R).derivative.eval 0 = 0 := by
    rw [derivative_X_pow, eval_mul, eval_C, eval_pow, eval_X]
    have hpos : 2 + m - 1 ≠ 0 := by omega
    rw [zero_pow hpos, mul_zero]
  rw [eval_add, eval_mul, eval_mul, hpow0, hderiv0, mul_zero, mul_zero, add_zero, eval_one] at hev
  exact zero_ne_one hev
end SupersingularFiber

/-! ### 5. Coset Divisor Factorization, Subgroup Restriction, and Level Lowering -/
section LevelLowering
/-- The coset Cartier factor $\prod_{\pi(a) = b} (X - \varphi(a)) \in R[X]$ above $b \in B$. -/
noncomputable def cosetDrinfeldFactor {A B R : Type*} [Fintype A] [DecidableEq B] [CommRing R]
    (π_map : A → B) (φ : A → R) (b : B) : Polynomial R :=
  ∏ a ∈ Finset.univ.filter (fun a => π_map a = b), (X - C (φ a))

/-- Explicit product formula for `cosetDrinfeldFactor`. -/
theorem cosetDrinfeldFactor_def {A B R : Type*} [Fintype A] [DecidableEq B] [CommRing R]
    (π_map : A → B) (φ : A → R) (b : B) : cosetDrinfeldFactor π_map φ b =
      ∏ a ∈ Finset.univ.filter (fun a => π_map a = b), (X - C (φ a)) := rfl

/-- Pointwise evaluation of `cosetDrinfeldFactor π_map φ b` at $x \in R$. -/
@[simp] theorem eval_cosetDrinfeldFactor {A B R : Type*} [Fintype A] [DecidableEq B] [CommRing R]
    (π_map : A → B) (φ : A → R) (b : B) (x : R) : (cosetDrinfeldFactor π_map φ b).eval x =
      ∏ a ∈ Finset.univ.filter (fun a => π_map a = b), (x - φ a) := by
  rw [cosetDrinfeldFactor_def, eval_prod]
  refine Finset.prod_congr rfl ?_
  intro a _
  simp

/-- Base-change functoriality of `cosetDrinfeldFactor` under $\psi : R \to+* S$. -/
@[simp] theorem map_cosetDrinfeldFactor {A B R S : Type*} [Fintype A] [DecidableEq B]
    [CommRing R] [CommRing S] (ψ : R →+* S) (π_map : A → B) (φ : A → R) (b : B) :
    (cosetDrinfeldFactor π_map φ b).map ψ = cosetDrinfeldFactor π_map (ψ ∘ φ) b := by
  rw [cosetDrinfeldFactor_def, cosetDrinfeldFactor_def, Polynomial.map_prod]
  refine Finset.prod_congr rfl ?_
  intro a _
  simp

/-- Every coset factor `cosetDrinfeldFactor π_map φ b` is monic. -/
theorem monic_cosetDrinfeldFactor {A B R : Type*} [Fintype A] [DecidableEq B] [CommRing R]
    (π_map : A → B) (φ : A → R) (b : B) : (cosetDrinfeldFactor π_map φ b).Monic := by
  rw [cosetDrinfeldFactor_def]
  exact monic_prod_of_monic _ _ (fun a _ => monic_X_sub_C (φ a))

/-- Fiberwise coset factorization over $B$ recovers `drinfeldDivisor φ`. -/
theorem prod_cosetDrinfeldFactor_eq_drinfeldDivisor {A B R : Type*}
    [Fintype A] [Fintype B] [DecidableEq B] [CommRing R] (π_map : A → B) (φ : A → R) :
    (∏ b : B, cosetDrinfeldFactor π_map φ b) = drinfeldDivisor φ := by
  rw [drinfeldDivisor_def]
  exact Finset.prod_fiberwise_of_maps_to (fun a _ => Finset.mem_univ (π_map a))
    (fun a => X - C (φ a))

private lemma card_fiber_surjective_addMonoidHom {A B : Type*}
    [Fintype A] [AddCommGroup A] [DecidableEq B] [AddCommGroup B]
    (π_map : A →+ B) (hπ : Function.Surjective π_map) [Fintype π_map.ker] (b : B) :
    (Finset.univ.filter (fun a : A => π_map a = b)).card = Fintype.card π_map.ker := by
  rcases hπ b with ⟨a₀, rfl⟩
  rw [← Fintype.card_coe]
  refine Fintype.card_congr ?_
  refine
    { toFun := fun x => ⟨x.val - a₀, ?_⟩
      invFun := fun k => ⟨a₀ + k.val, ?_⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel a₀ x.val)
      right_inv := fun k => Subtype.ext (add_sub_cancel_left a₀ k.val) }
  · have hx : π_map x.val = π_map a₀ := (Finset.mem_filter.mp x.prop).2
    rw [AddMonoidHom.mem_ker, map_sub, hx, sub_self]
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [map_add, AddMonoidHom.mem_ker.mp k.prop, add_zero]

/-- Uniform coset degree: along any surjective group homomorphism $\pi : A \twoheadrightarrow B$
over a nontrivial ring, every coset factor has `natDegree` equal to `Fintype.card π_map.ker`. -/
theorem natDegree_cosetDrinfeldFactor_eq_card_ker {A B R : Type*}
    [Fintype A] [AddCommGroup A] [DecidableEq B] [AddCommGroup B] [CommRing R] [Nontrivial R]
    (π_map : A →+ B) (hπ : Function.Surjective π_map) [Fintype π_map.ker] (φ : A → R) (b : B) :
    (cosetDrinfeldFactor π_map φ b).natDegree = Fintype.card π_map.ker := by
  rw [cosetDrinfeldFactor_def]
  rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C (φ a))]
  have hsum : (∑ a ∈ Finset.univ.filter (fun a => π_map a = b), (X - C (φ a)).natDegree) =
      ∑ _a ∈ Finset.univ.filter (fun a => π_map a = b), 1 :=
    Finset.sum_congr rfl (fun a _ => natDegree_X_sub_C (φ a))
  rw [hsum, Finset.sum_const, smul_eq_mul, mul_one]
  exact card_fiber_surjective_addMonoidHom π_map hπ b

/-- Pullback power law along a surjective group homomorphism $\pi : A \twoheadrightarrow B$. -/
theorem drinfeldDivisor_comp_surjective {A B R : Type*}
    [Fintype A] [AddCommGroup A] [Fintype B] [AddCommGroup B] [CommRing R]
    (π_map : A →+ B) (hπ : Function.Surjective π_map) [Fintype π_map.ker] (ψ : B → R) :
    drinfeldDivisor (ψ ∘ π_map) = drinfeldDivisor ψ ^ Fintype.card π_map.ker := by
  classical
  rw [← prod_cosetDrinfeldFactor_eq_drinfeldDivisor π_map (ψ ∘ π_map)]
  have hfac : ∀ b : B, cosetDrinfeldFactor π_map (ψ ∘ π_map) b =
      (X - C (ψ b)) ^ Fintype.card π_map.ker := by
    intro b
    rw [cosetDrinfeldFactor_def]
    have hconst : (∏ a ∈ Finset.univ.filter (fun a => π_map a = b), (X - C ((ψ ∘ π_map) a))) =
        ∏ _a ∈ Finset.univ.filter (fun a => π_map a = b), (X - C (ψ b)) :=
      Finset.prod_congr rfl (fun a ha => by rw [Function.comp_apply, (Finset.mem_filter.mp ha).2])
    rw [hconst, Finset.prod_const, card_fiber_surjective_addMonoidHom π_map hπ b]
  rw [Finset.prod_congr rfl (fun b _ => hfac b), Finset.prod_pow, drinfeldDivisor_def]

/-- Restriction of a level map $\varphi : A \to R$ to an additive subgroup $H \le A$. -/
def restrictSubgroup {A R : Type*} [AddCommGroup A] (H : AddSubgroup A) (φ : A → R) : H → R :=
  fun h => φ h.val

/-- Pointwise evaluation of `restrictSubgroup`. -/
@[simp] theorem restrictSubgroup_apply {A R : Type*} [AddCommGroup A]
    (H : AddSubgroup A) (φ : A → R) (h : H) : restrictSubgroup H φ h = φ h.val := rfl

/-- The zero-coset factor coincides with `drinfeldDivisor (restrictSubgroup π_map.ker φ)`. -/
theorem cosetDrinfeldFactor_zero_eq_restrictSubgroup {A B R : Type*}
    [Fintype A] [AddCommGroup A] [DecidableEq B] [AddCommGroup B] [CommRing R]
    (π_map : A →+ B) [Fintype π_map.ker] (φ : A → R) :
    cosetDrinfeldFactor π_map φ 0 = drinfeldDivisor (restrictSubgroup π_map.ker φ) := by
  rw [cosetDrinfeldFactor_def, drinfeldDivisor_def]
  refine Finset.prod_bij (fun a ha => ⟨a, AddMonoidHom.mem_ker.mpr (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h) ?_ (fun _ _ => rfl)
  intro h _
  exact ⟨h.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _, AddMonoidHom.mem_ker.mp h.prop⟩, rfl⟩

/-- Subgroup Cartier divisor divisibility
`drinfeldDivisor (restrictSubgroup H φ) ∣ drinfeldDivisor φ`. -/
theorem drinfeldDivisor_restrictSubgroup_dvd {A R : Type*}
    [Fintype A] [AddCommGroup A] [CommRing R] (H : AddSubgroup A) [Fintype H] (φ : A → R) :
    drinfeldDivisor (restrictSubgroup H φ) ∣ drinfeldDivisor φ := by
  classical
  have hsub : drinfeldDivisor (restrictSubgroup H φ) =
      ∏ a ∈ Finset.univ.filter (fun a : A => a ∈ H), (X - C (φ a)) := by
    rw [drinfeldDivisor_def]
    refine Finset.prod_bij (fun (h : H) _ => h.val)
      (fun h _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.prop⟩)
      (fun _ _ _ _ hval => Subtype.ext hval) ?_ (fun _ _ => rfl)
    intro a ha
    exact ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩
  rw [hsub, drinfeldDivisor_def]
  exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ Finset.univ)

/-- Restricting an $A$-Drinfeld level map $\varphi$ to $H \le A$ gives an $H$-Drinfeld map. -/
theorem IsDrinfeldLevelMap.restrictSubgroup {A R : Type*}
    [Fintype A] [AddCommGroup A] [CommRing R] {D : Polynomial R} {φ : A → R}
    (hφ : IsDrinfeldLevelMap D φ) (H : AddSubgroup A) [Fintype H] :
    IsDrinfeldLevelMap (drinfeldDivisor (KatzMazurBasis.restrictSubgroup H φ))
      (KatzMazurBasis.restrictSubgroup H φ) := ⟨hφ.map_zero, rfl⟩

/-- Restricting a homomorphism Drinfeld basis to $H \le A$ yields a homomorphism Drinfeld basis. -/
theorem IsHomDrinfeldBasis.restrictSubgroup {A R : Type*}
    [Fintype A] [AddCommGroup A] [CommRing R] {addLaw : R → R → R} {D : Polynomial R} {φ : A → R}
    (hφ : IsHomDrinfeldBasis addLaw D φ) (H : AddSubgroup A) [Fintype H] :
    IsHomDrinfeldBasis addLaw (drinfeldDivisor (KatzMazurBasis.restrictSubgroup H φ))
      (KatzMazurBasis.restrictSubgroup H φ) :=
  ⟨fun a b => hφ.map_addLaw a.val b.val, hφ.isDrinfeldLevelMap.restrictSubgroup H⟩

/-- Scalar-lift $d$-torsion embedding $\mathbb{Z}/d\mathbb{Z} \to+ \mathbb{Z}/(md)\mathbb{Z}$
sending $b \mapsto m \cdot \widetilde{b} \bmod (md)$. -/
def embedTorsionZMod (m d : ℕ) [NeZero d] : ZMod d →+ ZMod (m * d) where
  toFun b := ((m * b.val : ℕ) : ZMod (m * d))
  map_zero' := by simp [ZMod.val_zero]
  map_add' x y := by
    have hadd : (x + y).val = (x.val + y.val) % d := ZMod.val_add x y
    have hdiv := Nat.div_add_mod (x.val + y.val) d
    have hmul : m * ((x.val + y.val) % d) + (m * d) * ((x.val + y.val) / d) =
        m * x.val + m * y.val := by
      calc m * ((x.val + y.val) % d) + (m * d) * ((x.val + y.val) / d)
            = m * (d * ((x.val + y.val) / d) + (x.val + y.val) % d) := by ring
        _ = m * (x.val + y.val) := by rw [hdiv]
        _ = m * x.val + m * y.val := by ring
    have hcast := congrArg (Nat.cast : ℕ → ZMod (m * d)) hmul
    rw [Nat.cast_add, Nat.cast_mul (m * d), ZMod.natCast_self, zero_mul, add_zero,
      Nat.cast_add] at hcast
    rw [hadd]
    exact hcast

/-- Evaluation formula for `embedTorsionZMod`. -/
@[simp] theorem embedTorsionZMod_apply (m d : ℕ) [NeZero d] (b : ZMod d) :
    embedTorsionZMod m d b = ((m * b.val : ℕ) : ZMod (m * d)) := rfl

/-- Canonical $d$-torsion embedding `LevelGrid n d →+ LevelGrid n (m * d)` sending $v$ entrywise
to $m \cdot \widetilde{v}_i \bmod (m d)$. -/
def embedTorsionLevel (n m d : ℕ) [NeZero d] : LevelGrid n d →+ LevelGrid n (m * d) where
  toFun v i := embedTorsionZMod m d (v i)
  map_zero' := by
    ext i
    exact map_zero (embedTorsionZMod m d)
  map_add' u v := by
    ext i
    exact map_add (embedTorsionZMod m d) (u i) (v i)

/-- Entrywise formula for `embedTorsionLevel`. -/
@[simp] theorem embedTorsionLevel_apply (n m d : ℕ) [NeZero d] (v : LevelGrid n d) (i : Fin n) :
    embedTorsionLevel n m d v i = ((m * (v i).val : ℕ) : ZMod (m * d)) := rfl

/-- Injectivity of `embedTorsionLevel n m d` whenever $m \neq 0$ and $d \neq 0$. -/
theorem embedTorsionLevel_injective (n m d : ℕ) [NeZero m] [NeZero d] :
    Function.Injective (embedTorsionLevel n m d) := by
  intro u v huv
  ext i
  have hi : ((m * (u i).val : ℕ) : ZMod (m * d)) = ((m * (v i).val : ℕ) : ZMod (m * d)) :=
    congrFun huv i
  have hm_pos : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hu_lt : m * (u i).val < m * d := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (u i)) hm_pos
  have hv_lt : m * (v i).val < m * d := Nat.mul_lt_mul_of_pos_left (ZMod.val_lt (v i)) hm_pos
  have hval := congrArg ZMod.val hi
  rw [ZMod.val_natCast_of_lt hu_lt, ZMod.val_natCast_of_lt hv_lt] at hval
  exact ZMod.val_injective d (Nat.eq_of_mul_eq_mul_left hm_pos hval)

/-- Reduction homomorphism $\mathrm{GL}_n(\mathbb{Z}/(md)\mathbb{Z}) \to*
\mathrm{GL}_n(\mathbb{Z}/d\mathbb{Z})$ modulo $d$. -/
def reduceGL (n m d : ℕ) : Matrix.GeneralLinearGroup (Fin n) (ZMod (m * d)) →*
      Matrix.GeneralLinearGroup (Fin n) (ZMod d) :=
  Matrix.GeneralLinearGroup.map (ZMod.castHom (dvd_mul_left d m) (ZMod d))

/-- Matrix entry formula for `reduceGL`. -/
@[simp] theorem reduceGL_apply (n m d : ℕ)
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (m * d))) (i j : Fin n) :
    (reduceGL n m d g).val i j = ZMod.castHom (dvd_mul_left d m) (ZMod d) (g.val i j) := rfl

private lemma mul_embedTorsionZMod_eq (m d : ℕ) [NeZero m] [NeZero d]
    (a : ZMod (m * d)) (b : ZMod d) : a * embedTorsionZMod m d b =
      embedTorsionZMod m d (ZMod.castHom (dvd_mul_left d m) (ZMod d) a * b) := by
  have : NeZero (m * d) := NeZero.mul
  let x : ZMod d := ZMod.castHom (dvd_mul_left d m) (ZMod d) a * b
  have ha_cast : (a.val : ZMod (m * d)) = a := ZMod.natCast_zmod_val a
  have hx_eq : ((a.val * b.val : ℕ) : ZMod d) = x := by
    dsimp only [x]
    rw [Nat.cast_mul, ZMod.natCast_zmod_val b]
    have hch : ZMod.castHom (dvd_mul_left d m) (ZMod d) a = (a.val : ZMod d) := by
      conv_lhs => rw [← ha_cast]
      rw [map_natCast]
    rw [hch]
  have hmod : (a.val * b.val) % d = x.val := by rw [← hx_eq, ZMod.val_natCast]
  have hdiv := Nat.div_add_mod (a.val * b.val) d
  have hmul : m * x.val + (m * d) * ((a.val * b.val) / d) = a.val * (m * b.val) := by
    calc m * x.val + (m * d) * ((a.val * b.val) / d)
          = m * (d * ((a.val * b.val) / d) + (a.val * b.val) % d) := by
              rw [hmod]
              ring
      _ = m * (a.val * b.val) := by rw [hdiv]
      _ = a.val * (m * b.val) := by ring
  have hcast := congrArg (Nat.cast : ℕ → ZMod (m * d)) hmul
  rw [Nat.cast_add, Nat.cast_mul (m * d), ZMod.natCast_self, zero_mul, add_zero,
    Nat.cast_mul, Nat.cast_mul, Nat.cast_mul] at hcast
  change a * ((m * b.val : ℕ) : ZMod (m * d)) = ((m * x.val : ℕ) : ZMod (m * d))
  rw [← ha_cast, Nat.cast_mul m b.val, Nat.cast_mul m x.val, hcast.symm]

/-- Linear equivariance of `embedTorsionLevel` under `Matrix.mulVec` and `reduceGL`. -/
theorem mulVec_embedTorsionLevel (n m d : ℕ) [NeZero m] [NeZero d]
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (m * d))) (v : LevelGrid n d) :
    Matrix.mulVec g.val (embedTorsionLevel n m d v) =
      embedTorsionLevel n m d (Matrix.mulVec (reduceGL n m d g).val v) := by
  ext i
  change (∑ j : Fin n, g.val i j * embedTorsionZMod m d (v j)) =
    embedTorsionZMod m d (∑ j : Fin n, (reduceGL n m d g).val i j * v j)
  rw [map_sum]
  exact Finset.sum_congr rfl (fun j _ => mul_embedTorsionZMod_eq m d (g.val i j) (v j))

/-- Harris–Taylor / Katz–Mazur level-lowering $\mathrm{GL}_n$-equivariance along `embedTorsionLevel`
and `reduceGL`. -/
theorem actGL_comp_embedTorsionLevel {n m d : ℕ} {R : Type*} [NeZero m] [NeZero d]
    (g : Matrix.GeneralLinearGroup (Fin n) (ZMod (m * d))) (φ : LevelGrid n (m * d) → R) :
    actGL g φ ∘ embedTorsionLevel n m d =
      actGL (reduceGL n m d g) (φ ∘ embedTorsionLevel n m d) := by
  ext v
  simp only [Function.comp_apply, actGL_apply, mulVec_embedTorsionLevel]
end LevelLowering

/-! ### 6. Finite-Field Étale Bases, Supersingular Witness, and Sharpness on `ZMod 4` -/
section ConcreteWitnesses
/-- Over any finite field $F$, `drinfeldDivisor (id : F → F)` equals $X^{|F|} - X$. -/
theorem drinfeldDivisor_id_finiteField {F : Type*} [Field F] [Fintype F] :
    drinfeldDivisor (id : F → F) = (X ^ Fintype.card F - X : Polynomial F) := by
  have hdvd : drinfeldDivisor (id : F → F) ∣ (X ^ Fintype.card F - X : Polynomial F) := by
    rw [drinfeldDivisor_def]
    refine dvd_of_eval_eq_zero_of_pairwise_isUnit_sub Finset.univ id
      (X ^ Fintype.card F - X) ?_ ?_
    · intro a _
      simp [FiniteField.pow_card]
    · intro a _ b _ hab
      exact (sub_ne_zero.mpr hab).isUnit
  have hmonic_rhs : (X ^ Fintype.card F - X : Polynomial F).Monic :=
    monic_X_pow_sub (degree_X_le.trans_lt (Nat.cast_lt.mpr Fintype.one_lt_card))
  have hdeg : (X ^ Fintype.card F - X : Polynomial F).natDegree ≤
      (drinfeldDivisor (id : F → F)).natDegree := by
    rw [natDegree_drinfeldDivisor]
    exact (natDegree_sub_le (X ^ Fintype.card F) X).trans
      (max_le (natDegree_X_pow_le (Fintype.card F)) (natDegree_X_le.trans Fintype.one_lt_card.le))
  exact (eq_of_monic_of_dvd_of_natDegree_le (monic_drinfeldDivisor id) hmonic_rhs hdvd hdeg).symm

/-- Over any finite field $F$, $X^{|F|} - X$ is separable. -/
theorem separable_X_pow_card_sub_X {F : Type*} [Field F] [Fintype F] :
    (X ^ Fintype.card F - X : Polynomial F).Separable := by
  rw [← drinfeldDivisor_id_finiteField, separable_drinfeldDivisor_iff]
  exact fun a b hab => (sub_ne_zero.mpr hab).isUnit

/-- Over any finite field $F$, `id : F → F` is an additive Drinfeld basis for $X^{|F|} - X$. -/
theorem isHomDrinfeldBasis_id_finiteField {F : Type*} [Field F] [Fintype F] :
    IsHomDrinfeldBasis (· + ·) (X ^ Fintype.card F - X : Polynomial F) (id : F → F) :=
  ⟨fun _ _ => rfl, ⟨rfl, drinfeldDivisor_id_finiteField⟩⟩

/-- Concrete rank-1 étale Drinfeld level-5 basis `v ↦ v 0` on `LevelGrid 1 5` over `ZMod 5`. -/
def etaleModFiveBasis : LevelGrid 1 5 → ZMod 5 := fun v => v 0

/-- Pointwise evaluation of `etaleModFiveBasis`. -/
@[simp] theorem etaleModFiveBasis_apply (v : LevelGrid 1 5) : etaleModFiveBasis v = v 0 := rfl

/-- Separability of $X^5 - X$ in `(ZMod 5)[X]`. -/
theorem separable_X_pow_five_sub_X_modFive : (X ^ 5 - X : Polynomial (ZMod 5)).Separable := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hcard : Fintype.card (ZMod 5) = 5 := ZMod.card 5
  simpa [hcard] using (separable_X_pow_card_sub_X (F := ZMod 5))

/-- Concrete étale witness: `IsHomDrinfeldBasis (· + ·) (X ^ 5 - X) etaleModFiveBasis`. -/
theorem isHomDrinfeldBasis_etaleModFiveBasis :
    IsHomDrinfeldBasis (· + ·) (X ^ 5 - X : Polynomial (ZMod 5)) etaleModFiveBasis := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  refine ⟨fun _ _ => rfl, ⟨rfl, ?_⟩⟩
  let e : LevelGrid 1 5 ≃ ZMod 5 :=
    { toFun := fun v => v 0
      invFun := fun a _ => a
      left_inv := fun v => by
        ext i
        fin_cases i
        rfl
      right_inv := fun _ => rfl }
  have hdiv : drinfeldDivisor etaleModFiveBasis = drinfeldDivisor (id : ZMod 5 → ZMod 5) :=
    drinfeldDivisor_comp_equiv e id
  rw [hdiv, drinfeldDivisor_id_finiteField, ZMod.card 5]

/-- `etaleModFiveBasis` is a Cartier-divisor Drinfeld level map for $X^5 - X$ over `ZMod 5`. -/
theorem isDrinfeldLevelMap_etaleModFiveBasis :
    IsDrinfeldLevelMap (X ^ 5 - X : Polynomial (ZMod 5)) etaleModFiveBasis :=
  isHomDrinfeldBasis_etaleModFiveBasis.isDrinfeldLevelMap

/-- Freeness of the $\mathrm{GL}_1(\mathbb{Z}/5\mathbb{Z})$ action on `etaleModFiveBasis`. -/
theorem actGL_etaleModFiveBasis_eq_self_iff (g : Matrix.GeneralLinearGroup (Fin 1) (ZMod 5)) :
    actGL g etaleModFiveBasis = etaleModFiveBasis ↔ g = 1 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact isDrinfeldLevelMap_etaleModFiveBasis.actGL_eq_self_iff_of_separable
    separable_X_pow_five_sub_X_modFive g

/-- Concrete height-2 supersingular 3-torsion basis `0` on `LevelGrid 2 3` over `ZMod 3`. -/
def supersingularModThreeBasis : LevelGrid 2 3 → ZMod 3 := 0

/-- Pointwise evaluation of `supersingularModThreeBasis`. -/
@[simp] theorem supersingularModThreeBasis_apply (v : LevelGrid 2 3) :
    supersingularModThreeBasis v = 0 := rfl

/-- Exact cardinality $|(\mathbb{Z}/3\mathbb{Z})^2| = 9$ of `LevelGrid 2 3`. -/
theorem card_levelGrid_two_three : Fintype.card (LevelGrid 2 3) = 9 := by
  rw [card_levelGrid]
  decide

/-- Concrete supersingular witness: `supersingularModThreeBasis` is an additive homomorphism
Drinfeld basis for $X^9$ over `ZMod 3`. -/
theorem isHomDrinfeldBasis_supersingularModThreeBasis :
    IsHomDrinfeldBasis (· + ·) (X ^ 9 : Polynomial (ZMod 3)) supersingularModThreeBasis := by
  rw [← card_levelGrid_two_three]
  exact isHomDrinfeldBasis_add_zero

/-- Ground `IsDrinfeldLevelMap` witness for `supersingularModThreeBasis` on $X^9$ over `ZMod 3`. -/
theorem isDrinfeldLevelMap_supersingularModThreeBasis :
    IsDrinfeldLevelMap (X ^ 9 : Polynomial (ZMod 3)) supersingularModThreeBasis :=
  isHomDrinfeldBasis_supersingularModThreeBasis.isDrinfeldLevelMap

/-- Uniqueness on the connected supersingular fiber over `ZMod 3` for $X^9$. -/
theorem isDrinfeldLevelMap_supersingularModThree_iff (φ : LevelGrid 2 3 → ZMod 3) :
    IsDrinfeldLevelMap (X ^ 9 : Polynomial (ZMod 3)) φ ↔ φ = 0 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [← card_levelGrid_two_three]
  exact isDrinfeldLevelMap_X_pow_card_iff

/-- The ring `ZMod 4` is not reduced (`2 ≠ 0` whereas `2 ^ 2 = 0`). -/
theorem not_isReduced_zmod_four : ¬ IsReduced (ZMod 4) := by
  intro hred
  have hnil : IsNilpotent (2 : ZMod 4) := ⟨2, by decide⟩
  exact (by decide : (2 : ZMod 4) ≠ 0) (isNilpotent_iff_eq_zero.mp hnil)

/-- Nonzero nilpotent-valued additive endomorphism `a ↦ 2 * a` on `ZMod 4`. -/
def nonReducedModFourBasis : ZMod 4 → ZMod 4 := fun a => 2 * a

/-- Pointwise evaluation of `nonReducedModFourBasis`. -/
@[simp] theorem nonReducedModFourBasis_apply (a : ZMod 4) : nonReducedModFourBasis a = 2 * a := rfl

/-- `nonReducedModFourBasis` is strictly nonzero (`nonReducedModFourBasis 1 = 2 ≠ 0`). -/
theorem nonReducedModFourBasis_ne_zero : nonReducedModFourBasis ≠ 0 := by
  intro h
  have h1 : nonReducedModFourBasis 1 = 0 := congrFun h 1
  rw [nonReducedModFourBasis_apply] at h1
  exact (by decide : (2 * 1 : ZMod 4) ≠ 0) h1

/-- Over `ZMod 4`, $\prod_{a \in \mathbb{Z}/4\mathbb{Z}} (X - 2a) = (X^2 - 2X)^2 = X^4$. -/
theorem drinfeldDivisor_nonReducedModFourBasis :
    drinfeldDivisor nonReducedModFourBasis = (X ^ 4 : Polynomial (ZMod 4)) := by
  rw [drinfeldDivisor_def]
  change (∏ a : Fin 4, (X - C (nonReducedModFourBasis a) : Polynomial (ZMod 4))) = X ^ 4
  rw [Fin.prod_univ_four]
  rw [(by decide : nonReducedModFourBasis (0 : Fin 4) = 0),
    (by decide : nonReducedModFourBasis (1 : Fin 4) = 2),
    (by decide : nonReducedModFourBasis (2 : Fin 4) = 0),
    (by decide : nonReducedModFourBasis (3 : Fin 4) = 2)]
  simp only [map_zero, sub_zero]
  have hadd : (C (2 : ZMod 4) + C (2 : ZMod 4) : Polynomial (ZMod 4)) = 0 := by
    rw [← map_add, (by decide : (2 + 2 : ZMod 4) = 0), map_zero]
  have hmul : (C (2 : ZMod 4) * C (2 : ZMod 4) : Polynomial (ZMod 4)) = 0 := by
    rw [← map_mul, (by decide : (2 * 2 : ZMod 4) = 0), map_zero]
  calc X * (X - C (2 : ZMod 4)) * X * (X - C (2 : ZMod 4))
      = X ^ 4 - (C (2 : ZMod 4) + C (2 : ZMod 4)) * X ^ 3 +
          (C (2 : ZMod 4) * C (2 : ZMod 4)) * X ^ 2 := by ring
    _ = X ^ 4 := by
      rw [hadd, hmul]
      ring

/-- Over `ZMod 4`, `nonReducedModFourBasis` is an additive homomorphism Drinfeld basis for $X^4$. -/
theorem isHomDrinfeldBasis_nonReducedModFourBasis :
    IsHomDrinfeldBasis (· + ·) (X ^ 4 : Polynomial (ZMod 4)) nonReducedModFourBasis := by
  refine ⟨fun a b => ?_, ⟨by decide, drinfeldDivisor_nonReducedModFourBasis⟩⟩
  simp only [nonReducedModFourBasis_apply]
  ring

/-- Ground `IsDrinfeldLevelMap` witness for `nonReducedModFourBasis` on $X^4$ over `ZMod 4`. -/
theorem isDrinfeldLevelMap_nonReducedModFourBasis :
    IsDrinfeldLevelMap (X ^ 4 : Polynomial (ZMod 4)) nonReducedModFourBasis :=
  isHomDrinfeldBasis_nonReducedModFourBasis.isDrinfeldLevelMap

/-- Strict sharpness of `[IsReduced R]` in `isDrinfeldLevelMap_X_pow_card_iff`: `ZMod 4` is not
reduced and admits a nonzero additive Drinfeld basis for $X^{|\mathbb{Z}/4\mathbb{Z}|}$. -/
theorem exists_ne_zero_isHomDrinfeldBasis_zmod_four : ¬ IsReduced (ZMod 4) ∧ ∃ φ : ZMod 4 → ZMod 4,
        φ ≠ 0 ∧
          IsHomDrinfeldBasis (· + ·) (X ^ Fintype.card (ZMod 4) : Polynomial (ZMod 4)) φ := by
  refine ⟨not_isReduced_zmod_four, ⟨nonReducedModFourBasis, nonReducedModFourBasis_ne_zero, ?_⟩⟩
  rw [ZMod.card 4]
  exact isHomDrinfeldBasis_nonReducedModFourBasis
end ConcreteWitnesses

end ShimuraVarieties.KatzMazurBasis
