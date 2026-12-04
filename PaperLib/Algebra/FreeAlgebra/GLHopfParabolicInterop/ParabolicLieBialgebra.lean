module

public import PaperLib.Algebra.Lie.Bialgebra
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Tangent
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Basic
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Cotangent
public import TauCeti.Algebra.Lie.GeneralLinear.Borel

import Mathlib.Algebra.DualNumber
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Transvection

/-!
# Infinitesimal Lie Coalgebras, Parabolic Coideals, and `GL_2`/`B_2` Lie Bialgebras

This module connects the localized general linear coordinate Hopf algebra
(`TauCeti.GeneralLinear.CoordinateRing`, `TauCeti.GeneralLinear.comul`), weight-parabolic and
Borel quotients (`TauCeti.GeneralLinear.weightParabolicCoordinateMap`,
`TauCeti.GeneralLinear.UpperTriangular.coordinateMap`), cotangent spaces
(`TauCeti.Bialgebra.CotangentSpace`, `TauCeti.GeneralLinear.cotangentDualMatrixEquiv`), and
exterior-tensor Lie bialgebra carriers (`TensorProduct.LieModule.skewSubmodule`,
`TensorProduct.LieModule.altIncl`, `TensorProduct.LieModule.altToSkew`, `LieBialgebra` from
`PaperLib.Algebra.Lie.Bialgebra`), proved entirely under standard Lean axioms.

## Main declarations
- Section 1 (`hopfCocommutator`, `comulCocommutator`, `comulCocommutatorSkew`,
  `altToSkew_comulCocommutator_simp`, `infinitesimalCobraket`,
  `infinitesimalCobraket_skewSubmodule_factor`, `glCotangentLieCoalgebra`,
  `weightParabolic_cotangent_ker_isLieCoideal`, `borel_cotangent_ker_isLieCoideal`,
  `cotangentDualMatrixEquiv_dualBracket_eq`): Hopf cocommutators, `altToSkew` factorization on
  matrix entries, cotangent-space infinitesimal cobrackets factoring through `skewSubmodule`,
  Lie coalgebra structure on `T_e^* GL_n`, and parabolic/Borel Lie coideals.
- Section 2 (`gl2_comulCocommutator_ne_zero`, `borel2_hopfCocommutator_ne_zero`,
  `borel2_infinitesimalCobraket_ne_zero`, `gl2_standard_lieBialgebra`,
  `borel2_standard_lieBialgebra`): explicit `GL_2` and `B_2` non-vacuity and Drinfeld coboundary
  Lie bialgebra witnesses over any `[Nontrivial R]`.
-/

public section

open WithConv
open scoped TensorProduct

namespace Algebra.GLHopfParabolicInterop

/-! ### 1. Hopf Cocommutators, `altToSkew` Factorization, and Infinitesimal Lie Coalgebra -/

section HopfCocommutatorLieBialgebra

section CocommutatorBasics

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [AddCommGroup A] [Module R A]
  [CoalgebraStruct R A]

/-- Linear map computing the coalgebra cocommutator `Δ - τ ∘ Δ : A →ₗ[R] A ⊗[R] A`. -/
@[expose] noncomputable def hopfCocommutatorMap : A →ₗ[R] A ⊗[R] A :=
  Coalgebra.comul - (_root_.TensorProduct.comm R A A).toLinearMap ∘ₗ Coalgebra.comul

/-- The Hopf/coalgebra cocommutator `Δ(a) - τ(Δ(a))` of an element `a : A`. -/
@[expose] noncomputable def hopfCocommutator (a : A) : A ⊗[R] A :=
  hopfCocommutatorMap R A a

variable {R A}

theorem hopfCocommutator_def (a : A) :
    hopfCocommutator R A a =
      Coalgebra.comul (R := R) a -
        _root_.TensorProduct.comm R A A (Coalgebra.comul (R := R) a) :=
  rfl

@[simp, grind =]
theorem hopfCocommutatorMap_apply (a : A) :
    hopfCocommutatorMap R A a = hopfCocommutator R A a :=
  rfl

/-- Coalgebra cocommutators are skew-symmetric under tensor swap `τ`. -/
theorem comm_hopfCocommutator (a : A) :
    _root_.TensorProduct.comm R A A (hopfCocommutator R A a) = -hopfCocommutator R A a := by
  have hinv (t : A ⊗[R] A) :
      _root_.TensorProduct.comm R A A (_root_.TensorProduct.comm R A A t) = t := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hopfCocommutator_def, map_sub, hinv, neg_sub]

/-- Coalgebra homomorphisms commute with the coalgebra cocommutator map. -/
theorem hopfCocommutator_natural {B : Type*} [AddCommGroup B] [Module R B]
    [CoalgebraStruct R B] (φ : A →ₗc[R] B) (a : A) :
    _root_.TensorProduct.map (φ : A →ₗ[R] B) (φ : A →ₗ[R] B) (hopfCocommutator R A a) =
      hopfCocommutator R B (φ a) := by
  have hcomul (x : A) :
      _root_.TensorProduct.map (φ : A →ₗ[R] B) (φ : A →ₗ[R] B) (Coalgebra.comul (R := R) x) =
        Coalgebra.comul (R := R) (φ x) :=
    CoalgHomClass.map_comp_comul_apply φ x
  have hcomm (t : A ⊗[R] A) :
      _root_.TensorProduct.map (φ : A →ₗ[R] B) (φ : A →ₗ[R] B)
          (_root_.TensorProduct.comm R A A t) =
        _root_.TensorProduct.comm R B B
          (_root_.TensorProduct.map (φ : A →ₗ[R] B) (φ : A →ₗ[R] B) t) := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp [map_add, hx, hy]
  rw [hopfCocommutator_def, map_sub, hcomul, hcomm, hcomul, hopfCocommutator_def]

end CocommutatorBasics

section CocommutatorAlgebraMap

universe u v

/-- Scalar elements `algebraMap R A r` in a bialgebra have vanishing cocommutator. -/
theorem hopfCocommutator_algebraMap {R : Type u} {A : Type v} [CommRing R] [Ring A]
    [Bialgebra R A] (r : R) :
    hopfCocommutator R A (algebraMap R A r) = 0 := by
  rw [hopfCocommutator_def, Bialgebra.comul_algebraMap, Algebra.algebraMap_eq_smul_one]
  change (r • (1 ⊗ₜ[R] 1 : A ⊗[R] A)) - _root_.TensorProduct.comm R A A (r • (1 ⊗ₜ[R] 1)) = 0
  rw [map_smul, _root_.TensorProduct.comm_tmul, sub_self]

end CocommutatorAlgebraMap

section CoordinateRingCocommutator

universe u v

variable (R : Type u) [CommRing R]

/-- The localized `GL_n` coordinate cocommutator `comul(X_{ij}) - τ(comul(X_{ij}))` in
`CoordinateRing R n ⊗[R] CoordinateRing R n`. -/
@[expose] noncomputable def comulCocommutator (n : ℕ) (i j : Fin n) :
    TauCeti.GeneralLinear.CoordinateRing R n ⊗[R] TauCeti.GeneralLinear.CoordinateRing R n :=
  TauCeti.GeneralLinear.comul R n
      (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, j))) -
    _root_.TensorProduct.comm R _ _
      (TauCeti.GeneralLinear.comul R n
        (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, j))))

theorem comulCocommutator_eq_sum (n : ℕ) (i j : Fin n) :
    comulCocommutator R n i j =
      ∑ k : Fin n,
        (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, k)) ⊗ₜ[R]
            TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (k, j)) -
          TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (k, j)) ⊗ₜ[R]
            TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, k))) := by
  rw [comulCocommutator, TauCeti.GeneralLinear.comul_X, map_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [_root_.TensorProduct.comm_tmul]

theorem comulCocommutator_mem_skewSubmodule (L : Type v) (n : ℕ) [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.GeneralLinear.CoordinateRing R n)]
    [LieModule R L (TauCeti.GeneralLinear.CoordinateRing R n)] (i j : Fin n) :
    comulCocommutator R n i j ∈
      TensorProduct.LieModule.skewSubmodule R L (TauCeti.GeneralLinear.CoordinateRing R n) := by
  have hinv (t : TauCeti.GeneralLinear.CoordinateRing R n ⊗[R]
      TauCeti.GeneralLinear.CoordinateRing R n) :
      _root_.TensorProduct.comm R _ _ (_root_.TensorProduct.comm R _ _ t) = t := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul x y => simp
    | add x y hx hy => simp [map_add, hx, hy]
  rw [TensorProduct.LieModule.mem_skewSubmodule, comulCocommutator, map_sub, hinv, neg_sub]

/-- The localized `GL_n` coordinate cocommutator packaged inside `skewSubmodule R L`. -/
@[expose] noncomputable def comulCocommutatorSkew (L : Type v) (n : ℕ) [LieRing L]
    [LieAlgebra R L] [LieRingModule L (TauCeti.GeneralLinear.CoordinateRing R n)]
    [LieModule R L (TauCeti.GeneralLinear.CoordinateRing R n)] (i j : Fin n) :
    TensorProduct.LieModule.skewSubmodule R L (TauCeti.GeneralLinear.CoordinateRing R n) :=
  ⟨comulCocommutator R n i j, comulCocommutator_mem_skewSubmodule R L n i j⟩

@[simp, grind =]
theorem coe_comulCocommutatorSkew (L : Type v) (n : ℕ) [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.GeneralLinear.CoordinateRing R n)]
    [LieModule R L (TauCeti.GeneralLinear.CoordinateRing R n)] (i j : Fin n) :
    (comulCocommutatorSkew R L n i j :
        TauCeti.GeneralLinear.CoordinateRing R n ⊗[R]
          TauCeti.GeneralLinear.CoordinateRing R n) =
      comulCocommutator R n i j :=
  rfl

/-- Exterior-square generator `∑ k, X_{ik} ∧ X_{kj} ∈ ⋀[R]^2 (CoordinateRing R n)` lifting
`comulCocommutator R n i j` independently of invertibility of `2`. -/
@[expose] noncomputable def comulExteriorGen (n : ℕ) (i j : Fin n) :
    ⋀[R]^2 (TauCeti.GeneralLinear.CoordinateRing R n) :=
  ∑ k : Fin n,
    exteriorPower.ιMulti R 2
      ![TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, k)),
        TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (k, j))]

/-- Definitional unfolding of `comulExteriorGen`. -/
theorem comulExteriorGen_def (n : ℕ) (i j : Fin n) :
    comulExteriorGen R n i j =
      ∑ k : Fin n,
        exteriorPower.ιMulti R 2
          ![TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, k)),
            TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (k, j))] :=
  rfl

/-- **Exterior-square `altToSkew` simplification on `GL_n` comultiplication cocommutators**:
antisymmetrization sends `comulExteriorGen R n i j` identically to `comulCocommutatorSkew`. -/
@[simp]
theorem altToSkew_comulCocommutator_simp (L : Type v) (n : ℕ) [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.GeneralLinear.CoordinateRing R n)]
    [LieModule R L (TauCeti.GeneralLinear.CoordinateRing R n)] (i j : Fin n) :
    TensorProduct.LieModule.altToSkew R L (TauCeti.GeneralLinear.CoordinateRing R n)
        (comulExteriorGen R n i j) =
      comulCocommutatorSkew R L n i j := by
  ext
  rw [TensorProduct.LieModule.coe_altToSkew, coe_comulCocommutatorSkew,
    comulCocommutator_eq_sum, comulExteriorGen, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TensorProduct.LieModule.altIncl_ιMulti_two]

/-- When `2` is invertible in `R`, `altProj` maps `comul R n (X_{ij})` to
`⅟2 • comulExteriorGen R n i j`. -/
theorem altProj_comul_X_eq_half_comulExteriorGen [Invertible (2 : R)]
    (L : Type v) (n : ℕ) [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.GeneralLinear.CoordinateRing R n)]
    [LieModule R L (TauCeti.GeneralLinear.CoordinateRing R n)] (i j : Fin n) :
    TensorProduct.LieModule.altProj R L (TauCeti.GeneralLinear.CoordinateRing R n)
        (TauCeti.GeneralLinear.comul R n
          (TauCeti.GeneralLinear.coordinateRingMap R n (MvPolynomial.X (i, j)))) =
      ⅟(2 : R) • comulExteriorGen R n i j := by
  rw [TauCeti.GeneralLinear.comul_X, map_sum, comulExteriorGen, Finset.smul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [TensorProduct.LieModule.altProj_tmul]

end CoordinateRingCocommutator

section InfinitesimalCobraket

universe u v

variable (R : Type u) (A : Type v) [CommRing R] [CommRing A] [Bialgebra R A]

private noncomputable def cotangentLCou :
    A ⊗[R] A →ₗ[R] TauCeti.Bialgebra.CotangentSpace R A :=
  (_root_.TensorProduct.lid R (TauCeti.Bialgebra.CotangentSpace R A)).toLinearMap ∘ₗ
    _root_.TensorProduct.map (Bialgebra.counitAlgHom R A).toLinearMap
      (TauCeti.Bialgebra.cotangentMap R A)

private noncomputable def cotangentRCou :
    A ⊗[R] A →ₗ[R] TauCeti.Bialgebra.CotangentSpace R A :=
  (_root_.TensorProduct.rid R (TauCeti.Bialgebra.CotangentSpace R A)).toLinearMap ∘ₗ
    _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
      (Bialgebra.counitAlgHom R A).toLinearMap

private noncomputable def counitProdMap : A ⊗[R] A →ₗ[R] R :=
  (_root_.TensorProduct.lid R R).toLinearMap ∘ₗ
    _root_.TensorProduct.map (Bialgebra.counitAlgHom R A).toLinearMap
      (Bialgebra.counitAlgHom R A).toLinearMap

private lemma cotangentLCou_comul (a : A) :
    cotangentLCou R A (Coalgebra.comul (R := R) a) = TauCeti.Bialgebra.cotangentMap R A a := by
  have hcomm :
      (_root_.TensorProduct.lid R (TauCeti.Bialgebra.CotangentSpace R A)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (Bialgebra.counitAlgHom R A).toLinearMap
            (TauCeti.Bialgebra.cotangentMap R A) =
        TauCeti.Bialgebra.cotangentMap R A ∘ₗ
          (_root_.TensorProduct.lid R A).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).rTensor A := by
    ext x y; simp [Bialgebra.toLinearMap_counitAlgHom]
  change ((_root_.TensorProduct.lid R (TauCeti.Bialgebra.CotangentSpace R A)).toLinearMap ∘ₗ
      _root_.TensorProduct.map (Bialgebra.counitAlgHom R A).toLinearMap
        (TauCeti.Bialgebra.cotangentMap R A)) (Coalgebra.comul (R := R) a) = _
  rw [hcomm]
  simp [Coalgebra.rTensor_counit_comul]

private lemma cotangentRCou_comul (a : A) :
    cotangentRCou R A (Coalgebra.comul (R := R) a) = TauCeti.Bialgebra.cotangentMap R A a := by
  have hcomm :
      (_root_.TensorProduct.rid R (TauCeti.Bialgebra.CotangentSpace R A)).toLinearMap ∘ₗ
          _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
            (Bialgebra.counitAlgHom R A).toLinearMap =
        TauCeti.Bialgebra.cotangentMap R A ∘ₗ
          (_root_.TensorProduct.rid R A).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).lTensor A := by
    ext x y; simp [Bialgebra.toLinearMap_counitAlgHom]
  change ((_root_.TensorProduct.rid R (TauCeti.Bialgebra.CotangentSpace R A)).toLinearMap ∘ₗ
      _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
        (Bialgebra.counitAlgHom R A).toLinearMap) (Coalgebra.comul (R := R) a) = _
  rw [hcomm]
  simp [Coalgebra.lTensor_counit_comul]

private lemma counitProdMap_comul (a : A) :
    counitProdMap R A (Coalgebra.comul (R := R) a) = Coalgebra.counit (R := R) a := by
  have hcomm :
      counitProdMap R A =
        (Bialgebra.counitAlgHom R A).toLinearMap ∘ₗ
          (_root_.TensorProduct.lid R A).toLinearMap ∘ₗ
          (Coalgebra.counit (R := R) (A := A)).rTensor A := by
    ext x y; simp [counitProdMap, Bialgebra.toLinearMap_counitAlgHom]
  rw [LinearMap.congr_fun hcomm (Coalgebra.comul (R := R) a)]
  simp [Coalgebra.rTensor_counit_comul]

private lemma tensorMap_cotangent_mul_expansion (t₁ t₂ : A ⊗[R] A) :
    _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
        (TauCeti.Bialgebra.cotangentMap R A) (t₁ * t₂) =
      counitProdMap R A t₁ •
          _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
            (TauCeti.Bialgebra.cotangentMap R A) t₂ +
        _root_.TensorProduct.comm R _ _ (cotangentLCou R A t₁ ⊗ₜ[R] cotangentRCou R A t₂) +
        (cotangentRCou R A t₁ ⊗ₜ[R] cotangentLCou R A t₂) +
        counitProdMap R A t₂ •
          _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
            (TauCeti.Bialgebra.cotangentMap R A) t₁ := by
  induction t₁ using _root_.TensorProduct.inductionOn with
  | tmul a₁ b₁ =>
    induction t₂ using _root_.TensorProduct.inductionOn with
    | tmul a₂ b₂ =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, _root_.TensorProduct.map_tmul,
        TauCeti.Bialgebra.cotangentMap_mul, cotangentLCou, cotangentRCou, counitProdMap,
        LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.lid_tmul,
        _root_.TensorProduct.rid_tmul, smul_eq_mul, _root_.TensorProduct.add_tmul,
        _root_.TensorProduct.tmul_add, _root_.TensorProduct.smul_tmul,
        _root_.TensorProduct.tmul_smul, smul_add, Bialgebra.toLinearMap_counitAlgHom,
        map_smul, _root_.TensorProduct.comm_tmul]
      simp only [← mul_smul]
      rw [mul_comm (Coalgebra.counit (R := R) a₁) (Coalgebra.counit (R := R) b₁),
        mul_comm (Coalgebra.counit (R := R) a₂) (Coalgebra.counit (R := R) b₁),
        mul_comm (Coalgebra.counit (R := R) a₂) (Coalgebra.counit (R := R) b₂)]
      abel
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [mul_add, map_add, hy₁, hy₂, add_smul, smul_add,
        _root_.TensorProduct.tmul_add]
      abel
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [add_mul, map_add, hx₁, hx₂, add_smul, smul_add,
      _root_.TensorProduct.add_tmul]
    abel

private noncomputable def rawCobraket :
    TauCeti.Bialgebra.AugmentationIdeal R A →ₗ[R]
      TauCeti.Bialgebra.CotangentSpace R A ⊗[R] TauCeti.Bialgebra.CotangentSpace R A :=
  _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
      (TauCeti.Bialgebra.cotangentMap R A) ∘ₗ
    hopfCocommutatorMap R A ∘ₗ
    ((TauCeti.Bialgebra.AugmentationIdeal R A).restrictScalars R).subtype

private lemma rawCobraket_mul_eq_zero (x y : TauCeti.Bialgebra.AugmentationIdeal R A) :
    rawCobraket R A (x * y) = 0 := by
  have hx0 : Coalgebra.counit (R := R) (x : A) = 0 := by
    simpa [Bialgebra.counitAlgHom_apply] using
      (RingHom.mem_ker.mp x.2 : Bialgebra.counitAlgHom R A x.1 = 0)
  have hy0 : Coalgebra.counit (R := R) (y : A) = 0 := by
    simpa [Bialgebra.counitAlgHom_apply] using
      (RingHom.mem_ker.mp y.2 : Bialgebra.counitAlgHom R A y.1 = 0)
  have hprod :
      _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
          (TauCeti.Bialgebra.cotangentMap R A) (Coalgebra.comul (R := R) ((x : A) * (y : A))) =
        TauCeti.Bialgebra.cotangentMap R A (y : A) ⊗ₜ[R]
            TauCeti.Bialgebra.cotangentMap R A (x : A) +
          TauCeti.Bialgebra.cotangentMap R A (x : A) ⊗ₜ[R]
            TauCeti.Bialgebra.cotangentMap R A (y : A) := by
    rw [Bialgebra.comul_mul, tensorMap_cotangent_mul_expansion,
      counitProdMap_comul, counitProdMap_comul, hx0, hy0, zero_smul, zero_smul, zero_add,
      add_zero, cotangentLCou_comul, cotangentRCou_comul, cotangentLCou_comul,
      cotangentRCou_comul, _root_.TensorProduct.comm_tmul]
  have hmap (t : A ⊗[R] A) :
      _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
          (TauCeti.Bialgebra.cotangentMap R A) (_root_.TensorProduct.comm R A A t) =
        _root_.TensorProduct.comm R _ _
          (_root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
            (TauCeti.Bialgebra.cotangentMap R A) t) := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v => simp
    | add u v hu hv => simp [map_add, hu, hv]
  change _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
      (TauCeti.Bialgebra.cotangentMap R A) (hopfCocommutator R A ((x : A) * (y : A))) = 0
  rw [hopfCocommutator_def, map_sub, hmap, hprod, map_add, _root_.TensorProduct.comm_tmul,
    _root_.TensorProduct.comm_tmul]
  abel

/-- Canonical infinitesimal Lie cobracket on `CotangentSpace R A = I/I^2` of a commutative
`R`-bialgebra `A`, descending `a ↦ (π ⊗ π)(Δ(a) - τ(Δ(a)))` across `I^2`. -/
noncomputable def infinitesimalCobraket :
    TauCeti.Bialgebra.CotangentSpace R A →ₗ[R]
      TauCeti.Bialgebra.CotangentSpace R A ⊗[R] TauCeti.Bialgebra.CotangentSpace R A :=
  Ideal.Cotangent.lift (rawCobraket R A) (rawCobraket_mul_eq_zero R A)

variable {R A}

@[simp, grind =]
theorem infinitesimalCobraket_cotangentMap (a : A) :
    infinitesimalCobraket R A (TauCeti.Bialgebra.cotangentMap R A a) =
      _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
        (TauCeti.Bialgebra.cotangentMap R A) (hopfCocommutator R A a) := by
  rw [TauCeti.Bialgebra.cotangentMap_apply, infinitesimalCobraket,
    Ideal.Cotangent.lift_toCotangent]
  change _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
      (TauCeti.Bialgebra.cotangentMap R A)
      (hopfCocommutatorMap R A (a - algebraMap R A (Coalgebra.counit (R := R) a))) = _
  rw [map_sub, hopfCocommutatorMap_apply, hopfCocommutatorMap_apply,
    hopfCocommutator_algebraMap, sub_zero]

theorem infinitesimalCobraket_mem_skewSubmodule {L : Type*} [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.Bialgebra.CotangentSpace R A)]
    [LieModule R L (TauCeti.Bialgebra.CotangentSpace R A)]
    (x : TauCeti.Bialgebra.CotangentSpace R A) :
    infinitesimalCobraket R A x ∈
      TensorProduct.LieModule.skewSubmodule R L (TauCeti.Bialgebra.CotangentSpace R A) := by
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective (R := R) (A := A) x
  rw [infinitesimalCobraket_cotangentMap, TensorProduct.LieModule.mem_skewSubmodule]
  have hcomm (t : A ⊗[R] A) :
      _root_.TensorProduct.comm R (TauCeti.Bialgebra.CotangentSpace R A)
          (TauCeti.Bialgebra.CotangentSpace R A)
          (_root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
            (TauCeti.Bialgebra.cotangentMap R A) t) =
        _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
          (TauCeti.Bialgebra.cotangentMap R A) (_root_.TensorProduct.comm R A A t) := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v => simp
    | add u v hu hv => simp [map_add, hu, hv]
  rw [hcomm, comm_hopfCocommutator, map_neg]

variable (R A)

/-- The infinitesimal Lie cobracket factored into `skewSubmodule R L (CotangentSpace R A)`. -/
@[expose] noncomputable def infinitesimalCobraketSkew (L : Type*) [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.Bialgebra.CotangentSpace R A)]
    [LieModule R L (TauCeti.Bialgebra.CotangentSpace R A)] :
    TauCeti.Bialgebra.CotangentSpace R A →ₗ[R]
      TensorProduct.LieModule.skewSubmodule R L (TauCeti.Bialgebra.CotangentSpace R A) :=
  (infinitesimalCobraket R A).codRestrict
    (TensorProduct.LieModule.skewSubmodule R L (TauCeti.Bialgebra.CotangentSpace R A)).toSubmodule
    (infinitesimalCobraket_mem_skewSubmodule (R := R) (A := A))

/-- **Factorization of the infinitesimal cobracket through `skewSubmodule`**: composing
`infinitesimalCobraketSkew` with the submodule inclusion recovers `infinitesimalCobraket`. -/
theorem infinitesimalCobraket_skewSubmodule_factor (L : Type*) [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.Bialgebra.CotangentSpace R A)]
    [LieModule R L (TauCeti.Bialgebra.CotangentSpace R A)] :
    (TensorProduct.LieModule.skewSubmodule R L
        (TauCeti.Bialgebra.CotangentSpace R A)).incl.toLinearMap ∘ₗ
      infinitesimalCobraketSkew R A L =
    infinitesimalCobraket R A := by
  ext x; rfl

@[simp, grind =]
theorem coe_infinitesimalCobraketSkew (L : Type*) [LieRing L] [LieAlgebra R L]
    [LieRingModule L (TauCeti.Bialgebra.CotangentSpace R A)]
    [LieModule R L (TauCeti.Bialgebra.CotangentSpace R A)]
    (x : TauCeti.Bialgebra.CotangentSpace R A) :
    (infinitesimalCobraketSkew R A L x :
        TauCeti.Bialgebra.CotangentSpace R A ⊗[R] TauCeti.Bialgebra.CotangentSpace R A) =
      infinitesimalCobraket R A x :=
  rfl

private lemma cyclicSum_cojacobi_kernel (M : Type*) [AddCommGroup M] [Module R M]
    (t : M ⊗[R] M ⊗[R] M) :
    _root_.TensorProduct.cyclicSum R M
      (((LinearMap.id - (_root_.TensorProduct.comm R M M).toLinearMap.rTensor M) ∘ₗ
        (LinearMap.id - (_root_.TensorProduct.cyclicPerm R M).symm.toLinearMap)) t) = 0 := by
  have heq :
      _root_.TensorProduct.cyclicSum R M ∘ₗ
        ((LinearMap.id - (_root_.TensorProduct.comm R M M).toLinearMap.rTensor M) ∘ₗ
          (LinearMap.id - (_root_.TensorProduct.cyclicPerm R M).symm.toLinearMap)) = 0 := by
    refine _root_.TensorProduct.ext_threefold fun x y z ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
      LinearMap.rTensor_tmul, LinearEquiv.coe_toLinearMap, _root_.TensorProduct.comm_tmul,
      _root_.TensorProduct.cyclicPerm_symm_tmul, _root_.TensorProduct.cyclicSum_def,
      LinearMap.add_apply, _root_.TensorProduct.cyclicPerm_tmul, LinearMap.zero_apply, map_sub]
    abel
  exact LinearMap.congr_fun heq t

private lemma hopfCocommutator_cojacobi (a : A) :
    _root_.TensorProduct.cyclicSum R A
      ((hopfCocommutatorMap R A).rTensor A (hopfCocommutator R A a)) = 0 := by
  have hswap :
      (Coalgebra.comul (R := R) (A := A)).rTensor A ∘ₗ
          (_root_.TensorProduct.comm R A A).toLinearMap =
        (_root_.TensorProduct.cyclicPerm R A).symm.toLinearMap ∘ₗ
          (_root_.TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
          (Coalgebra.comul (R := R) (A := A)).lTensor A := by
    refine LinearMap.ext fun w ↦ ?_
    have hw := congrArg (_root_.TensorProduct.cyclicPerm R A).symm
      (_root_.TensorProduct.cyclicPerm_rTensor_comm (Coalgebra.comul (R := R) (A := A)) w)
    rw [LinearEquiv.symm_apply_apply] at hw
    exact hw
  have hsplit :
      hopfCocommutatorMap R A =
        (LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap) ∘ₗ Coalgebra.comul := rfl
  have hident :
      (hopfCocommutatorMap R A).rTensor A ∘ₗ hopfCocommutatorMap R A =
        ((LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap.rTensor A) ∘ₗ
          (LinearMap.id - (_root_.TensorProduct.cyclicPerm R A).symm.toLinearMap)) ∘ₗ
          (Coalgebra.comul (R := R) (A := A)).rTensor A ∘ₗ Coalgebra.comul := by
    rw [hsplit]
    calc
      (((LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap) ∘ₗ
            Coalgebra.comul).rTensor A) ∘ₗ
            ((LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap) ∘ₗ Coalgebra.comul) =
          ((LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap).rTensor A ∘ₗ
            (Coalgebra.comul (R := R) (A := A)).rTensor A) ∘ₗ
            ((LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap) ∘ₗ
              Coalgebra.comul) := by
          rw [LinearMap.rTensor_comp]
      _ = (LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap.rTensor A) ∘ₗ
            ((Coalgebra.comul (R := R) (A := A)).rTensor A ∘ₗ Coalgebra.comul -
              ((Coalgebra.comul (R := R) (A := A)).rTensor A ∘ₗ
                (_root_.TensorProduct.comm R A A).toLinearMap) ∘ₗ Coalgebra.comul) := by
          rw [LinearMap.rTensor_sub, LinearMap.rTensor_id]
          simp [LinearMap.comp_sub, LinearMap.sub_comp, LinearMap.comp_assoc]
      _ = (LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap.rTensor A) ∘ₗ
            ((Coalgebra.comul (R := R) (A := A)).rTensor A ∘ₗ Coalgebra.comul -
              (_root_.TensorProduct.cyclicPerm R A).symm.toLinearMap ∘ₗ
                ((_root_.TensorProduct.assoc R A A A).symm.toLinearMap ∘ₗ
                  (Coalgebra.comul (R := R) (A := A)).lTensor A ∘ₗ Coalgebra.comul)) := by
          rw [hswap]; simp [LinearMap.comp_assoc]
      _ = ((LinearMap.id - (_root_.TensorProduct.comm R A A).toLinearMap.rTensor A) ∘ₗ
            (LinearMap.id - (_root_.TensorProduct.cyclicPerm R A).symm.toLinearMap)) ∘ₗ
            (Coalgebra.comul (R := R) (A := A)).rTensor A ∘ₗ Coalgebra.comul := by
          rw [Coalgebra.coassoc_symm]
          simp [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.comp_assoc]
  change _root_.TensorProduct.cyclicSum R A
      (((hopfCocommutatorMap R A).rTensor A ∘ₗ hopfCocommutatorMap R A) a) = 0
  rw [hident]
  exact cyclicSum_cojacobi_kernel R A _

/-- Coskewness of the infinitesimal cobracket `infinitesimalCobraket`. -/
theorem infinitesimalCobraket_coskew (x : TauCeti.Bialgebra.CotangentSpace R A) :
    _root_.TensorProduct.comm R _ _ (infinitesimalCobraket R A x) =
      -infinitesimalCobraket R A x := by
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective (R := R) (A := A) x
  rw [infinitesimalCobraket_cotangentMap]
  have hcomm (t : A ⊗[R] A) :
      _root_.TensorProduct.comm R (TauCeti.Bialgebra.CotangentSpace R A)
          (TauCeti.Bialgebra.CotangentSpace R A)
          (_root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
            (TauCeti.Bialgebra.cotangentMap R A) t) =
        _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
          (TauCeti.Bialgebra.cotangentMap R A) (_root_.TensorProduct.comm R A A t) := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v => simp
    | add u v hu hv => simp [map_add, hu, hv]
  rw [hcomm, comm_hopfCocommutator, map_neg]

/-- Co-Jacobi identity for the infinitesimal cobracket `infinitesimalCobraket`. -/
theorem infinitesimalCobraket_cojacobi (x : TauCeti.Bialgebra.CotangentSpace R A) :
    _root_.TensorProduct.cyclicSum R (TauCeti.Bialgebra.CotangentSpace R A)
      ((infinitesimalCobraket R A).rTensor _ (infinitesimalCobraket R A x)) = 0 := by
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective (R := R) (A := A) x
  let π := TauCeti.Bialgebra.cotangentMap R A
  have hm (t : A ⊗[R] A) :
      (infinitesimalCobraket R A).rTensor _ (_root_.TensorProduct.map π π t) =
        _root_.TensorProduct.map (_root_.TensorProduct.map π π) π
          ((hopfCocommutatorMap R A).rTensor A t) := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v => simp [π]
    | add u v hu hv => simp [map_add, hu, hv]
  have h1 :
      (infinitesimalCobraket R A).rTensor _ (infinitesimalCobraket R A (π a)) =
        _root_.TensorProduct.map (_root_.TensorProduct.map π π) π
          ((hopfCocommutatorMap R A).rTensor A (hopfCocommutator R A a)) := by
    rw [infinitesimalCobraket_cotangentMap, hm]
  have hc (t : A ⊗[R] A ⊗[R] A) :
      _root_.TensorProduct.cyclicSum R (TauCeti.Bialgebra.CotangentSpace R A)
          (_root_.TensorProduct.map (_root_.TensorProduct.map π π) π t) =
        _root_.TensorProduct.map (_root_.TensorProduct.map π π) π
          (_root_.TensorProduct.cyclicSum R A t) := by
    have hcomp :
        _root_.TensorProduct.cyclicSum R (TauCeti.Bialgebra.CotangentSpace R A) ∘ₗ
            _root_.TensorProduct.map (_root_.TensorProduct.map π π) π =
          _root_.TensorProduct.map (_root_.TensorProduct.map π π) π ∘ₗ
            _root_.TensorProduct.cyclicSum R A := by
      refine _root_.TensorProduct.ext_threefold fun x y z ↦ ?_
      simp [_root_.TensorProduct.cyclicSum_def]
    exact LinearMap.congr_fun hcomp t
  rw [h1, hc, hopfCocommutator_cojacobi, map_zero]

/-- Canonical `LieCoalgebra` structure on `CotangentSpace R A` induced by `infinitesimalCobraket`.
-/
@[expose, instance_reducible] noncomputable def cotangentLieCoalgebra :
    LieCoalgebra R (TauCeti.Bialgebra.CotangentSpace R A) where
  cobracket := infinitesimalCobraket R A
  coskew := infinitesimalCobraket_coskew R A
  cojacobi := infinitesimalCobraket_cojacobi R A

/-- Over any commutative ring `R`, `cotangentLieCoalgebra R A` is alternating. -/
theorem cotangentLieCoalgebra_isAlternating :
    @LieCoalgebra.IsAlternating R (TauCeti.Bialgebra.CotangentSpace R A) _ _ _
      (cotangentLieCoalgebra R A).toLieCoalgebraStruct := by
  refine @LieCoalgebra.IsAlternating.mk R (TauCeti.Bialgebra.CotangentSpace R A) _ _ _
    (cotangentLieCoalgebra R A).toLieCoalgebraStruct fun f x ↦ ?_
  obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective (R := R) (A := A) x
  change LinearMap.mul' R R (_root_.TensorProduct.map f f (infinitesimalCobraket R A
    (TauCeti.Bialgebra.cotangentMap R A a))) = 0
  rw [infinitesimalCobraket_cotangentMap, hopfCocommutator_def, map_sub]
  let g := f ∘ₗ TauCeti.Bialgebra.cotangentMap R A
  have hmul (t : A ⊗[R] A) :
      LinearMap.mul' R R (_root_.TensorProduct.map f f
          (_root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
            (TauCeti.Bialgebra.cotangentMap R A) t)) =
        LinearMap.mul' R R (_root_.TensorProduct.map g g t) := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v => simp [g]
    | add u v hu hv => simp [map_add, hu, hv]
  have hcomm (t : A ⊗[R] A) :
      _root_.TensorProduct.map g g (_root_.TensorProduct.comm R A A t) =
        _root_.TensorProduct.comm R R R (_root_.TensorProduct.map g g t) := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul u v => simp
    | add u v hu hv => simp [map_add, hu, hv]
  have hsym (t : R ⊗[R] R) :
      LinearMap.mul' R R (_root_.TensorProduct.comm R R R t) = LinearMap.mul' R R t := by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul r s => simp [mul_comm]
    | add u v hu hv => simp [map_add, hu, hv]
  rw [map_sub, map_sub, hmul, hmul, hcomm, hsym]
  exact sub_self _

/-- Definitional identification of the cobracket of `cotangentLieCoalgebra R A`. -/
theorem cotangentLieCoalgebra_cobracket :
    @LieCoalgebraStruct.cobracket R (TauCeti.Bialgebra.CotangentSpace R A) _ _ _
        (cotangentLieCoalgebra R A).toLieCoalgebraStruct =
      infinitesimalCobraket R A :=
  rfl

/-- Canonical `LieCoalgebra` structure on the cotangent space `T_e^* GL_n` of `GL_n`. -/
@[expose, instance_reducible] noncomputable def glCotangentLieCoalgebra (n : ℕ) :
    LieCoalgebra R (TauCeti.Bialgebra.CotangentSpace R
      (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)) :=
  cotangentLieCoalgebra R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)

/-- Definitional identification of the cobracket of `glCotangentLieCoalgebra R n`. -/
theorem glCotangentLieCoalgebra_cobracket (n : ℕ) :
    @LieCoalgebraStruct.cobracket R
        (TauCeti.Bialgebra.CotangentSpace R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n))
        _ _ _ (glCotangentLieCoalgebra R n).toLieCoalgebraStruct =
      infinitesimalCobraket R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n) :=
  rfl

/-- Every bialgebra homomorphism `φ : A →ₐc[R] B` induces a `LieCoalgHom` between cotangent
Lie coalgebras. -/
@[expose] noncomputable def cotangentSpaceLieCoalgHom {B : Type*} [CommRing B] [Bialgebra R B]
    (φ : A →ₐc[R] B) :
    @LieCoalgHom R (TauCeti.Bialgebra.CotangentSpace R A)
      (TauCeti.Bialgebra.CotangentSpace R B) _ _ _ _ _
      (cotangentLieCoalgebra R A).toLieCoalgebraStruct
      (cotangentLieCoalgebra R B).toLieCoalgebraStruct :=
  let _ := (cotangentLieCoalgebra R A).toLieCoalgebraStruct
  let _ := (cotangentLieCoalgebra R B).toLieCoalgebraStruct
  { toLinearMap := TauCeti.Bialgebra.cotangentSpaceMap φ
    map_cobracket' := fun x ↦ by
      obtain ⟨a, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective (R := R) (A := A) x
      change infinitesimalCobraket R B
          (TauCeti.Bialgebra.cotangentSpaceMap φ (TauCeti.Bialgebra.cotangentMap R A a)) =
        _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentSpaceMap φ)
          (TauCeti.Bialgebra.cotangentSpaceMap φ)
          (infinitesimalCobraket R A (TauCeti.Bialgebra.cotangentMap R A a))
      rw [TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap, infinitesimalCobraket_cotangentMap,
        infinitesimalCobraket_cotangentMap]
      have hc (t : A ⊗[R] A) :
          _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentSpaceMap φ)
              (TauCeti.Bialgebra.cotangentSpaceMap φ)
              (_root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R A)
                (TauCeti.Bialgebra.cotangentMap R A) t) =
            _root_.TensorProduct.map (TauCeti.Bialgebra.cotangentMap R B)
              (TauCeti.Bialgebra.cotangentMap R B)
              (_root_.TensorProduct.map (φ.toCoalgHom : A →ₗ[R] B)
                (φ.toCoalgHom : A →ₗ[R] B) t) := by
        induction t using _root_.TensorProduct.inductionOn with
        | tmul u v =>
          simp [TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap, BialgHom.toCoalgHom_apply]
        | add u v hu hv => simp [map_add, hu, hv]
      rw [hc, hopfCocommutator_natural (φ := φ.toCoalgHom), BialgHom.toCoalgHom_apply] }

/-- Evaluation of `cotangentSpaceLieCoalgHom` agrees with `TauCeti.Bialgebra.cotangentSpaceMap`. -/
@[simp, grind =]
theorem cotangentSpaceLieCoalgHom_apply {B : Type*} [CommRing B] [Bialgebra R B]
    (φ : A →ₐc[R] B) (x : TauCeti.Bialgebra.CotangentSpace R A) :
    cotangentSpaceLieCoalgHom R A φ x = TauCeti.Bialgebra.cotangentSpaceMap φ x :=
  rfl

/-- Underlying linear map of `cotangentSpaceLieCoalgHom`. -/
theorem cotangentSpaceLieCoalgHom_toLinearMap {B : Type*} [CommRing B] [Bialgebra R B]
    (φ : A →ₐc[R] B) :
    ((cotangentSpaceLieCoalgHom R A φ :
        @LieCoalgHom R (TauCeti.Bialgebra.CotangentSpace R A)
          (TauCeti.Bialgebra.CotangentSpace R B) _ _ _ _ _
          (cotangentLieCoalgebra R A).toLieCoalgebraStruct
          (cotangentLieCoalgebra R B).toLieCoalgebraStruct) :
        TauCeti.Bialgebra.CotangentSpace R A →ₗ[R]
          TauCeti.Bialgebra.CotangentSpace R B) =
      TauCeti.Bialgebra.cotangentSpaceMap φ :=
  rfl

/-- Surjectivity of the induced Lie coalgebra homomorphism `cotangentSpaceLieCoalgHom R A φ`
for a surjective bialgebra homomorphism `φ : A →ₐc[R] B`. -/
theorem cotangentSpaceLieCoalgHom_surjective {B : Type*} [CommRing B] [Bialgebra R B]
    (φ : A →ₐc[R] B) (hφ : Function.Surjective φ) :
    Function.Surjective (cotangentSpaceLieCoalgHom R A φ) := by
  intro y
  obtain ⟨b, rfl⟩ := TauCeti.Bialgebra.cotangentMap_surjective (R := R) (A := B) y
  obtain ⟨a, rfl⟩ := hφ b
  exact ⟨TauCeti.Bialgebra.cotangentMap R A a,
    by rw [cotangentSpaceLieCoalgHom_apply, TauCeti.Bialgebra.cotangentSpaceMap_cotangentMap]⟩

/-- Surjectivity of `TauCeti.Bialgebra.cotangentSpaceMap φ` when `φ : A →ₐc[R] B` is
surjective. -/
theorem cotangentSpaceMap_surjective {B : Type*} [CommRing B] [Bialgebra R B]
    (φ : A →ₐc[R] B) (hφ : Function.Surjective φ) :
    Function.Surjective (TauCeti.Bialgebra.cotangentSpaceMap φ) :=
  cotangentSpaceLieCoalgHom_surjective R A φ hφ

/-- The kernel of `cotangentSpaceMap φ` for a surjective bialgebra homomorphism `φ` is a Lie
coideal in `(CotangentSpace R A, infinitesimalCobraket R A)`. -/
theorem ker_cotangentSpace_isLieCoideal_of_surjective {B : Type*} [CommRing B] [Bialgebra R B]
    (φ : A →ₐc[R] B) (hφ : Function.Surjective φ) :
    @Submodule.IsLieCoideal R (TauCeti.Bialgebra.CotangentSpace R A) _ _ _
      (cotangentLieCoalgebra R A).toLieCoalgebraStruct
      (LinearMap.ker (TauCeti.Bialgebra.cotangentSpaceMap φ)) := by
  let _ := (cotangentLieCoalgebra R A).toLieCoalgebraStruct
  let _ := (cotangentLieCoalgebra R B).toLieCoalgebraStruct
  have hsurj : Function.Surjective (cotangentSpaceLieCoalgHom R A φ) :=
    cotangentSpaceLieCoalgHom_surjective R A φ hφ
  have hker := @LieCoalgHom.isLieCoideal_ker_of_surjective R
    (TauCeti.Bialgebra.CotangentSpace R A) (TauCeti.Bialgebra.CotangentSpace R B)
    _ _ _ _ _
    (cotangentLieCoalgebra R A).toLieCoalgebraStruct
    (cotangentLieCoalgebra R B).toLieCoalgebraStruct
    (cotangentSpaceLieCoalgHom R A φ) hsurj
  rwa [LieCoalgHom.ker_def, cotangentSpaceLieCoalgHom_toLinearMap] at hker

/-- The kernel of the parabolic cotangent surjection `O(GL_N) → O(P(w))` is a Lie coideal of
`glCotangentLieCoalgebra R N`. -/
theorem weightParabolic_cotangent_ker_isLieCoideal {N : ℕ} (w : Fin N → ℤ) :
    @Submodule.IsLieCoideal R
      (TauCeti.Bialgebra.CotangentSpace R (TauCeti.GeneralLinear.coordinateHopfAlgebra R N))
      _ _ _ (glCotangentLieCoalgebra R N).toLieCoalgebraStruct
      (LinearMap.ker (TauCeti.Bialgebra.cotangentSpaceMap
        (TauCeti.GeneralLinear.weightParabolicCoordinateMap R w).hom)) :=
  ker_cotangentSpace_isLieCoideal_of_surjective R
    (TauCeti.GeneralLinear.coordinateHopfAlgebra R N)
    (TauCeti.GeneralLinear.weightParabolicCoordinateMap R w).hom
    (TauCeti.GeneralLinear.weightParabolicCoordinateMap_surjective R w)

/-- The kernel of the Borel cotangent surjection `O(GL_n) → O(B_n)` is a Lie coideal of
`glCotangentLieCoalgebra R n`. -/
theorem borel_cotangent_ker_isLieCoideal (n : ℕ) :
    @Submodule.IsLieCoideal R
      (TauCeti.Bialgebra.CotangentSpace R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n))
      _ _ _ (glCotangentLieCoalgebra R n).toLieCoalgebraStruct
      (LinearMap.ker (TauCeti.Bialgebra.cotangentSpaceMap
        (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n).hom)) := by
  have hEq :
      TauCeti.GeneralLinear.UpperTriangular.coordinateMap R n =
        TauCeti.GeneralLinear.weightParabolicCoordinateMap R
          (TauCeti.GeneralLinear.UpperTriangular.weights n) := by
    rw [TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def,
      TauCeti.GeneralLinear.weightParabolicCoordinateMap_def]
  rw [hEq]
  exact weightParabolic_cotangent_ker_isLieCoideal R
    (TauCeti.GeneralLinear.UpperTriangular.weights n)

/-- Explicit formula for `infinitesimalCobraket` on `GL_n` matrix entry differentials
`dX_{ij} = cotangentMap (genericMatrix R n i j)`. -/
theorem infinitesimalCobraket_genericMatrix (n : ℕ) (i j : Fin n) :
    infinitesimalCobraket R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)
        (TauCeti.Bialgebra.cotangentMap R _
          (TauCeti.GeneralLinear.genericMatrix R n i j)) =
      ∑ k : Fin n,
        (TauCeti.Bialgebra.cotangentMap R _ (TauCeti.GeneralLinear.genericMatrix R n i k) ⊗ₜ[R]
            TauCeti.Bialgebra.cotangentMap R _ (TauCeti.GeneralLinear.genericMatrix R n k j) -
          TauCeti.Bialgebra.cotangentMap R _ (TauCeti.GeneralLinear.genericMatrix R n k j) ⊗ₜ[R]
            TauCeti.Bialgebra.cotangentMap R _ (TauCeti.GeneralLinear.genericMatrix R n i k)) := by
  rw [infinitesimalCobraket_cotangentMap, hopfCocommutator_def,
    TauCeti.GeneralLinear.genericMatrix_apply,
    TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X]
  simp only [map_sub, map_sum]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [TauCeti.GeneralLinear.genericMatrix_apply, _root_.TensorProduct.comm_tmul,
    _root_.TensorProduct.map_tmul]

/-- **Duality with matrix Lie bracket**: the `LieCoalgebra.dualBracket` induced by
`glCotangentLieCoalgebra R n` agrees on matrix entry differentials with the `gl_n` Lie bracket
via `TauCeti.GeneralLinear.cotangentDualMatrixEquiv`. -/
theorem cotangentDualMatrixEquiv_dualBracket_eq (n : ℕ)
    (x y : Module.Dual R
      (TauCeti.Bialgebra.CotangentSpace R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n)))
    (i j : Fin n) :
    @LieCoalgebra.dualBracket R
        (TauCeti.Bialgebra.CotangentSpace R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n))
        _ _ _ (glCotangentLieCoalgebra R n).toLieCoalgebraStruct x y
        (TauCeti.Bialgebra.cotangentMap R _ (TauCeti.GeneralLinear.genericMatrix R n i j)) =
      ⁅x, y⁆
        (TauCeti.Bialgebra.cotangentMap R _ (TauCeti.GeneralLinear.genericMatrix R n i j)) := by
  have h1 :
      TauCeti.GeneralLinear.cotangentDualMatrixEquiv ⁅x, y⁆ i j =
        ⁅x, y⁆ (TauCeti.Bialgebra.cotangentMap R _
          (TauCeti.GeneralLinear.genericMatrix R n i j)) := by
    rw [TauCeti.GeneralLinear.cotangentDualMatrixEquiv_apply,
      TauCeti.GeneralLinear.tangentMatrix_apply, ← TauCeti.GeneralLinear.genericMatrix_apply,
      Derivation.algEquivSelf_cotangentLinearEquiv_apply]
  rw [← h1, TauCeti.GeneralLinear.cotangentDualMatrixEquiv_lie]
  simp only [Matrix.sub_apply, Matrix.mul_apply,
    TauCeti.GeneralLinear.cotangentDualMatrixEquiv_apply,
    TauCeti.GeneralLinear.tangentMatrix_apply, ← TauCeti.GeneralLinear.genericMatrix_apply,
    Derivation.algEquivSelf_cotangentLinearEquiv_apply]
  rw [← Finset.sum_sub_distrib,
    @LieCoalgebra.dualBracket_apply R
      (TauCeti.Bialgebra.CotangentSpace R (TauCeti.GeneralLinear.coordinateHopfAlgebra R n))
      _ _ _ (glCotangentLieCoalgebra R n).toLieCoalgebraStruct x y,
    glCotangentLieCoalgebra_cobracket, infinitesimalCobraket_genericMatrix, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [map_sub, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply]
  ring

end InfinitesimalCobraket

end HopfCocommutatorLieBialgebra

/-! ### 2. Characteristic-Free `GL_2` and `B_2` Non-Vacuity and Coboundary Witnesses -/

section NonVacuityWitnesses

universe u

variable (R : Type u) [CommRing R]

private noncomputable def dualNumberCounitDot {A : Type*} [CommRing A] [Bialgebra R A]
    (φ : A →ₐ[R] DualNumber R)
    (hfst : ∀ a : A, (φ a).fst = Coalgebra.counit (R := R) a) :
    Module.Dual R (TauCeti.Bialgebra.CotangentSpace R A) :=
  Ideal.Cotangent.lift
    { toFun := fun x ↦ (φ x.1).snd
      map_add' := fun x y ↦ by simp [map_add]
      map_smul' := fun r x ↦ by
        change (φ (r • x.1)).snd = r * (φ x.1).snd
        rw [Algebra.smul_def, map_mul, AlgHom.commutes, TrivSqZeroExt.algebraMap_eq_inl,
          DualNumber.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl, zero_mul, add_zero] }
    fun x y ↦ by
      have hx0' : Coalgebra.counit (R := R) x.1 = 0 := by
        simpa [Bialgebra.counitAlgHom_apply] using
          (RingHom.mem_ker.mp x.2 : Bialgebra.counitAlgHom R A x.1 = 0)
      have hy0' : Coalgebra.counit (R := R) y.1 = 0 := by
        simpa [Bialgebra.counitAlgHom_apply] using
          (RingHom.mem_ker.mp y.2 : Bialgebra.counitAlgHom R A y.1 = 0)
      have hx0 : (φ x.1).fst = 0 := by rw [hfst, hx0']
      have hy0 : (φ y.1).fst = 0 := by rw [hfst, hy0']
      simp [map_mul, hx0, hy0]

private lemma dualNumberCounitDot_cotangentMap {A : Type*} [CommRing A] [Bialgebra R A]
    (φ : A →ₐ[R] DualNumber R)
    (hfst : ∀ a : A, (φ a).fst = Coalgebra.counit (R := R) a) (a : A) :
    dualNumberCounitDot R φ hfst (TauCeti.Bialgebra.cotangentMap R A a) = (φ a).snd := by
  rw [TauCeti.Bialgebra.cotangentMap_apply, dualNumberCounitDot,
    Ideal.Cotangent.lift_toCotangent]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, map_sub, AlgHom.commutes,
    TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_sub, TrivSqZeroExt.snd_inl, sub_zero]

/-- Over any `[Nontrivial R]`, the `GL_2` diagonal coordinate cocommutator
`comulCocommutator R 2 0 0` is nonzero. -/
theorem gl2_comulCocommutator_ne_zero [Nontrivial R] :
    comulCocommutator R 2 0 0 ≠ 0 := by
  intro hzero
  let gA : Matrix.GeneralLinearGroup (Fin 2) R :=
    TauCeti.transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (1 : R)
  let gB : Matrix.GeneralLinearGroup (Fin 2) R :=
    TauCeti.transvectionUnit (show (1 : Fin 2) ≠ 0 by decide) (1 : R)
  let fA : TauCeti.GeneralLinear.CoordinateRing R 2 →ₐ[R] R :=
    (TauCeti.GeneralLinear.generalLinearToPoint (R := R) 2 gA).ofConv.comp
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2).toAlgHom
  let fB : TauCeti.GeneralLinear.CoordinateRing R 2 →ₐ[R] R :=
    (TauCeti.GeneralLinear.generalLinearToPoint (R := R) 2 gB).ofConv.comp
      (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2).toAlgHom
  have heval := congrArg
    (fun t ↦ LinearMap.mul' R R (_root_.TensorProduct.map fA.toLinearMap fB.toLinearMap t)) hzero
  rw [comulCocommutator_eq_sum, map_zero, map_zero, map_sum] at heval
  have hval :
      ∀ (g : Matrix.GeneralLinearGroup (Fin 2) R) (i j : Fin 2),
        ((TauCeti.GeneralLinear.generalLinearToPoint (R := R) 2 g).ofConv.comp
          (TauCeti.GeneralLinear.coordinateHopfAlgebraAlgEquiv R 2).toAlgHom)
          (TauCeti.GeneralLinear.coordinateRingMap R 2 (MvPolynomial.X (i, j))) =
        (g : Matrix (Fin 2) (Fin 2) R) i j := fun g i j ↦ by
    simp
  simp only [Fin.sum_univ_two, map_sub, _root_.TensorProduct.map_tmul,
    AlgHom.toLinearMap_apply, fA, fB, hval, gA, gB,
    TauCeti.coe_transvectionUnit_eq_one_add_single] at heval
  norm_num at heval

private noncomputable def dualDiagUnit : (DualNumber R)ˣ where
  val := 1 + DualNumber.eps
  inv := 1 - DualNumber.eps
  val_inv := by ext <;> simp
  inv_val := by ext <;> simp

private noncomputable def borel2PointOfGroup
    (g : TauCeti.upperTriangularGroup (Fin 2) (DualNumber R)) :
    TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2 →ₐ[R] DualNumber R :=
  ((TauCeti.GeneralLinear.UpperTriangular.pointsMulEquiv
      (R := R) (n := 2) (A := DualNumber R)).symm g).ofConv

private lemma borel2PointOfGroup_X
    (g : TauCeti.upperTriangularGroup (Fin 2) (DualNumber R)) (i j : Fin 2) :
    borel2PointOfGroup R g ((TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2).hom
      (TauCeti.GeneralLinear.genericMatrix R 2 i j)) =
      ((g : Matrix.GeneralLinearGroup (Fin 2) (DualNumber R)) :
        Matrix (Fin 2) (Fin 2) (DualNumber R)) i j := by
  rw [borel2PointOfGroup]
  have hq := TauCeti.GeneralLinear.UpperTriangular.quotientPointsHom_pointsMulEquiv_symm
    (R := R) (n := 2) (A := DualNumber R) g
  have hev := DFunLike.congr_fun (congrArg WithConv.ofConv hq)
    (TauCeti.GeneralLinear.genericMatrix R 2 i j)
  rw [TauCeti.CommHopfAlgCat.quotientPointsHom_apply, WithConv.ofConv_toConv,
    AlgHom.comp_apply] at hev
  rw [TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]
  change ((TauCeti.GeneralLinear.UpperTriangular.pointsMulEquiv
      (R := R) (n := 2) (A := DualNumber R)).symm g).ofConv
      (((CommHopfAlgCat.mkQuotient (TauCeti.GeneralLinear.coordinateHopfAlgebra R 2)
        (TauCeti.GeneralLinear.UpperTriangular.definingHopfIdeal R 2)).hom :
          _ →ₐ[R] _) (TauCeti.GeneralLinear.genericMatrix R 2 i j)) = _
  rw [hev, TauCeti.GeneralLinear.pointsMulEquiv_symm_apply,
    TauCeti.GeneralLinear.genericMatrix_apply, TauCeti.GeneralLinear.generalLinearToPoint_apply]

private lemma borel2PointOfGroup_fst_eq_counit
    (g : TauCeti.upperTriangularGroup (Fin 2) (DualNumber R))
    (hg1 : ∀ i j : Fin 2,
      (((g : Matrix.GeneralLinearGroup (Fin 2) (DualNumber R)) :
        Matrix (Fin 2) (Fin 2) (DualNumber R)) i j).fst = if i = j then 1 else 0)
    (a : TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2) :
    (borel2PointOfGroup R g a).fst = Coalgebra.counit (R := R) a := by
  let B := TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2
  let q := (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2).hom
  have hq_surj : Function.Surjective q := by
    dsimp only [q]
    rw [TauCeti.GeneralLinear.UpperTriangular.coordinateMap_def]
    exact CommHopfAlgCat.mkQuotient_surjective _ _
  have hcomp :
      (TrivSqZeroExt.fstHom R R R).comp (borel2PointOfGroup R g) ∘ₗ q.toLinearMap =
        (Bialgebra.counitAlgHom R B).toLinearMap ∘ₗ q.toLinearMap := by
    change ((TrivSqZeroExt.fstHom R R R).comp
        ((borel2PointOfGroup R g).comp q.toAlgHom)).toLinearMap =
      ((Bialgebra.counitAlgHom R B).comp q.toAlgHom).toLinearMap
    congr 1
    apply TauCeti.GeneralLinear.coordinateHopfAlgebra_algHom_ext
    intro i j
    simp only [AlgHom.comp_apply, BialgHom.coe_toAlgHom]
    dsimp only [q, B]
    rw [← TauCeti.GeneralLinear.genericMatrix_apply, borel2PointOfGroup_X,
      TrivSqZeroExt.fstHom_apply, Bialgebra.counitAlgHom_apply,
      CoalgHomClass.counit_comp_apply, TauCeti.GeneralLinear.genericMatrix_apply,
      TauCeti.GeneralLinear.coordinateHopfAlgebra_counit_X]
    exact hg1 i j
  obtain ⟨x, rfl⟩ := hq_surj a
  exact congrArg (fun l : _ →ₗ[R] R ↦ l x) hcomp

private noncomputable def borel2DiagGrp :
    TauCeti.upperTriangularGroup (Fin 2) (DualNumber R) :=
  ⟨TauCeti.diagGL ![dualDiagUnit R, 1], by
    rw [TauCeti.UpperTriangularGroup.mem_iff]
    intro i j hji; fin_cases i <;> fin_cases j <;> simp_all [TauCeti.diagGL_apply]⟩

private noncomputable def borel2RootGrp :
    TauCeti.upperTriangularGroup (Fin 2) (DualNumber R) :=
  ⟨TauCeti.transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) DualNumber.eps,
    TauCeti.transvectionUnit_mem_upperTriangularGroup (show (0 : Fin 2) < 1 by decide)
      DualNumber.eps⟩

/-- Over any `[Nontrivial R]`, the Borel coordinate algebra `O(B_2)` has a nonzero Hopf
cocommutator on the off-diagonal generator `X_{01}`. -/
theorem borel2_hopfCocommutator_ne_zero [Nontrivial R] :
    hopfCocommutator R (TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2)
        ((TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2).hom
          (TauCeti.GeneralLinear.genericMatrix R 2 0 1)) ≠ 0 := by
  intro hzero
  let q := (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2).hom
  have hcomul :
      Coalgebra.comul (R := R) (q (TauCeti.GeneralLinear.genericMatrix R 2 0 1)) =
        ∑ k : Fin 2,
          q (TauCeti.GeneralLinear.genericMatrix R 2 0 k) ⊗ₜ[R]
            q (TauCeti.GeneralLinear.genericMatrix R 2 k 1) := by
    rw [← CoalgHomClass.map_comp_comul_apply, TauCeti.GeneralLinear.genericMatrix_apply,
      TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul, ← TauCeti.GeneralLinear.genericMatrix_apply,
      ← TauCeti.GeneralLinear.genericMatrix_apply]
    rfl
  let gRoot1 : TauCeti.upperTriangularGroup (Fin 2) (DualNumber R) :=
    ⟨TauCeti.transvectionUnit (show (0 : Fin 2) ≠ 1 by decide) (1 : DualNumber R),
      TauCeti.transvectionUnit_mem_upperTriangularGroup (show (0 : Fin 2) < 1 by decide) 1⟩
  have hb_diag (i j : Fin 2) :
      borel2PointOfGroup R (borel2DiagGrp R) (q (TauCeti.GeneralLinear.genericMatrix R 2 i j)) =
        Matrix.diagonal ![1 + DualNumber.eps, (1 : DualNumber R)] i j := by
    dsimp only [q]
    rw [borel2PointOfGroup_X]
    fin_cases i <;> fin_cases j <;> simp [borel2DiagGrp, TauCeti.diagGL_apply, dualDiagUnit]
  have hb_root (i j : Fin 2) :
      borel2PointOfGroup R gRoot1 (q (TauCeti.GeneralLinear.genericMatrix R 2 i j)) =
        (1 + Matrix.single (0 : Fin 2) 1 (1 : DualNumber R)) i j := by
    dsimp only [q]
    rw [borel2PointOfGroup_X]
    simp [gRoot1, TauCeti.coe_transvectionUnit_eq_one_add_single]
  have heval := congrArg
    (fun t ↦ TrivSqZeroExt.snd (LinearMap.mul' R (DualNumber R)
      (_root_.TensorProduct.map (borel2PointOfGroup R (borel2DiagGrp R)).toLinearMap
        (borel2PointOfGroup R gRoot1).toLinearMap t)))
    hzero
  rw [hopfCocommutator_def, hcomul] at heval
  rw [map_zero, map_zero, map_sub, map_sum, map_sum, map_sum, map_sub, map_sum, map_sum] at heval
  simp only [Fin.sum_univ_two, _root_.TensorProduct.comm_tmul,
    _root_.TensorProduct.map_tmul, LinearMap.mul'_apply, AlgHom.toLinearMap_apply,
    hb_diag, hb_root] at heval
  simp at heval

/-- Over any `[Nontrivial R]`, the infinitesimal cobracket on `CotangentSpace R (O(B_2))` is
nonzero in every characteristic. -/
theorem borel2_infinitesimalCobraket_ne_zero [Nontrivial R] :
    infinitesimalCobraket R
        (TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2) ≠ 0 := by
  let B := TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2
  let q := (TauCeti.GeneralLinear.UpperTriangular.coordinateMap R 2).hom
  have hg_diag : ∀ i j : Fin 2,
      (((borel2DiagGrp R : Matrix.GeneralLinearGroup (Fin 2) (DualNumber R)) :
        Matrix (Fin 2) (Fin 2) (DualNumber R)) i j).fst = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp [borel2DiagGrp, TauCeti.diagGL_apply, dualDiagUnit]
  have hg_root : ∀ i j : Fin 2,
      (((borel2RootGrp R : Matrix.GeneralLinearGroup (Fin 2) (DualNumber R)) :
        Matrix (Fin 2) (Fin 2) (DualNumber R)) i j).fst = if i = j then 1 else 0 := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [borel2RootGrp, TauCeti.coe_transvectionUnit_eq_one_add_single]
  let f₁ := dualNumberCounitDot R (borel2PointOfGroup R (borel2DiagGrp R))
    (borel2PointOfGroup_fst_eq_counit R (borel2DiagGrp R) hg_diag)
  let f₂ := dualNumberCounitDot R (borel2PointOfGroup R (borel2RootGrp R))
    (borel2PointOfGroup_fst_eq_counit R (borel2RootGrp R) hg_root)
  intro hzero
  have heval := congrArg
    (fun l : TauCeti.Bialgebra.CotangentSpace R B →ₗ[R]
        TauCeti.Bialgebra.CotangentSpace R B ⊗[R] TauCeti.Bialgebra.CotangentSpace R B ↦
      LinearMap.mul' R R (_root_.TensorProduct.map f₁ f₂
        (l (TauCeti.Bialgebra.cotangentMap R B
          (q (TauCeti.GeneralLinear.genericMatrix R 2 0 1))))))
    hzero
  have hcomul_q :
      Coalgebra.comul (R := R) (q (TauCeti.GeneralLinear.genericMatrix R 2 0 1)) =
        ∑ k : Fin 2,
          q (TauCeti.GeneralLinear.genericMatrix R 2 0 k) ⊗ₜ[R]
            q (TauCeti.GeneralLinear.genericMatrix R 2 k 1) := by
    rw [← CoalgHomClass.map_comp_comul_apply, TauCeti.GeneralLinear.genericMatrix_apply,
      TauCeti.GeneralLinear.coordinateHopfAlgebra_comul_X, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.TensorProduct.map_tmul, ← TauCeti.GeneralLinear.genericMatrix_apply,
      ← TauCeti.GeneralLinear.genericMatrix_apply]
    rfl
  have hcomul :
      hopfCocommutator R (TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2)
          (q (TauCeti.GeneralLinear.genericMatrix R 2 0 1)) =
        ∑ k : Fin 2,
          (q (TauCeti.GeneralLinear.genericMatrix R 2 0 k) ⊗ₜ[R]
              q (TauCeti.GeneralLinear.genericMatrix R 2 k 1) -
            q (TauCeti.GeneralLinear.genericMatrix R 2 k 1) ⊗ₜ[R]
              q (TauCeti.GeneralLinear.genericMatrix R 2 0 k)) := by
    rw [hopfCocommutator_def, hcomul_q, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [_root_.TensorProduct.comm_tmul]
  have hf1 (i j : Fin 2) :
      f₁ (TauCeti.Bialgebra.cotangentMap R
          (TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2)
          (q (TauCeti.GeneralLinear.genericMatrix R 2 i j))) =
        if i = 0 ∧ j = 0 then (1 : R) else 0 := by
    dsimp only [f₁, q]
    rw [dualNumberCounitDot_cotangentMap, borel2PointOfGroup_X]
    fin_cases i <;> fin_cases j <;> simp [borel2DiagGrp, TauCeti.diagGL_apply, dualDiagUnit]
  have hf2 (i j : Fin 2) :
      f₂ (TauCeti.Bialgebra.cotangentMap R
          (TauCeti.GeneralLinear.UpperTriangular.coordinateHopfAlgebra R 2)
          (q (TauCeti.GeneralLinear.genericMatrix R 2 i j))) =
        if i = 0 ∧ j = 1 then (1 : R) else 0 := by
    dsimp only [f₂, q]
    rw [dualNumberCounitDot_cotangentMap, borel2PointOfGroup_X]
    fin_cases i <;> fin_cases j <;>
      simp [borel2RootGrp, TauCeti.coe_transvectionUnit_eq_one_add_single]
  dsimp only [B] at heval
  rw [infinitesimalCobraket_cotangentMap, hcomul] at heval
  rw [LinearMap.zero_apply, map_zero, map_zero, map_sum, map_sum, map_sum] at heval
  simp only [Fin.sum_univ_two, map_sub, _root_.TensorProduct.map_tmul, LinearMap.mul'_apply,
    hf1, hf2] at heval
  simp at heval

section MatrixBialgebras

attribute [local instance 100] LieRing.ofAssociativeRing

private noncomputable def gl2RM :
    TensorProduct.LieModule.skewSubmodule R (Matrix (Fin 2) (Fin 2) R) (Matrix (Fin 2) (Fin 2) R) :=
  ⟨Matrix.single (0 : Fin 2) 1 (1 : R) ⊗ₜ[R] Matrix.single (1 : Fin 2) 0 (1 : R) -
      Matrix.single (1 : Fin 2) 0 (1 : R) ⊗ₜ[R] Matrix.single (0 : Fin 2) 1 (1 : R),
    TensorProduct.LieModule.tmul_sub_tmul_mem_skewSubmodule _ _⟩

private noncomputable def gl2StdOneCocycle :
    TauCeti.LieModule.Cohomology.oneCocycle R (Matrix (Fin 2) (Fin 2) R)
      (TensorProduct.LieModule.skewSubmodule R (Matrix (Fin 2) (Fin 2) R)
        (Matrix (Fin 2) (Fin 2) R)) :=
  TauCeti.LieModule.Cohomology.d₀₁Cocycle R (Matrix (Fin 2) (Fin 2) R)
    (TensorProduct.LieModule.skewSubmodule R (Matrix (Fin 2) (Fin 2) R)
      (Matrix (Fin 2) (Fin 2) R)) (gl2RM R)

private lemma gl2Std_cojacobi :
    ∀ X : Matrix (Fin 2) (Fin 2) R,
      _root_.TensorProduct.cyclicSum R (Matrix (Fin 2) (Fin 2) R)
        ((LinearMap.rTensor (Matrix (Fin 2) (Fin 2) R)
          ((TensorProduct.LieModule.skewSubmodule R (Matrix (Fin 2) (Fin 2) R)
            (Matrix (Fin 2) (Fin 2) R)).incl.toLinearMap ∘ₗ
              (gl2StdOneCocycle R).1)) ((gl2StdOneCocycle R).1 X : _)) = 0 := by
  let e00 : Matrix (Fin 2) (Fin 2) R := Matrix.single (0 : Fin 2) 0 1
  let e11 : Matrix (Fin 2) (Fin 2) R := Matrix.single (1 : Fin 2) 1 1
  let e01 : Matrix (Fin 2) (Fin 2) R := Matrix.single (0 : Fin 2) 1 1
  let e10 : Matrix (Fin 2) (Fin 2) R := Matrix.single (1 : Fin 2) 0 1
  let h : Matrix (Fin 2) (Fin 2) R := e00 - e11
  let d : Matrix (Fin 2) (Fin 2) R →ₗ[R]
      Matrix (Fin 2) (Fin 2) R ⊗[R] Matrix (Fin 2) (Fin 2) R :=
    (TensorProduct.LieModule.skewSubmodule R (Matrix (Fin 2) (Fin 2) R)
      (Matrix (Fin 2) (Fin 2) R)).incl.toLinearMap ∘ₗ (gl2StdOneCocycle R).1
  have hd_apply : ∀ X : Matrix (Fin 2) (Fin 2) R,
      d X = (⁅X, e01⁆ ⊗ₜ[R] e10 + e01 ⊗ₜ[R] ⁅X, e10⁆) -
        (⁅X, e10⁆ ⊗ₜ[R] e01 + e10 ⊗ₜ[R] ⁅X, e01⁆) := fun X ↦ by
    have hx : d X = ((gl2StdOneCocycle R).1 X :
        Matrix (Fin 2) (Fin 2) R ⊗[R] Matrix (Fin 2) (Fin 2) R) := rfl
    rw [hx, gl2StdOneCocycle, TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe,
      TauCeti.LieModule.Cohomology.d₀₁_apply, LieSubmodule.coe_bracket]
    dsimp [gl2RM]
    simp [TensorProduct.LieModule.lie_tmul_right, e01, e10]
  have hX_basis : ∀ X : Matrix (Fin 2) (Fin 2) R,
      X = X 0 0 • e00 + X 0 1 • e01 + X 1 0 • e10 + X 1 1 • e11 := fun X ↦ by
    ext i j; fin_cases i <;> fin_cases j <;> simp [e00, e11, e01, e10]
  have he00_01 : ⁅e00, e01⁆ = e01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, e00, e01]
  have he00_10 : ⁅e00, e10⁆ = -e10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, e00, e10]
  have he11_01 : ⁅e11, e01⁆ = -e01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, e11, e01]
  have he11_10 : ⁅e11, e10⁆ = e10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, e11, e10]
  have he01_10 : ⁅e01, e10⁆ = h := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, e01, e10, h, e00, e11]
  have he10_01 : ⁅e10, e01⁆ = -h := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def, e01, e10, h, e00, e11]
  have hd_00 : d e00 = 0 := by
    rw [hd_apply, he00_01, he00_10]
    simp [_root_.TensorProduct.tmul_neg, _root_.TensorProduct.neg_tmul]
  have hd_11 : d e11 = 0 := by
    rw [hd_apply, he11_01, he11_10]
    simp [_root_.TensorProduct.tmul_neg, _root_.TensorProduct.neg_tmul]
  have hd_h : d h = 0 := by simp [h, hd_00, hd_11]
  have hd_01 : d e01 = e01 ⊗ₜ[R] h - h ⊗ₜ[R] e01 := by
    rw [hd_apply, lie_self e01, he01_10]; simp
  have hd_10 : d e10 = e10 ⊗ₜ[R] h - h ⊗ₜ[R] e10 := by
    rw [hd_apply, lie_self e10, he10_01]
    simp [_root_.TensorProduct.tmul_neg, _root_.TensorProduct.neg_tmul]; abel
  have hc01 : _root_.TensorProduct.cyclicSum R (Matrix (Fin 2) (Fin 2) R)
      (d.rTensor _ (e01 ⊗ₜ[R] h - h ⊗ₜ[R] e01)) = 0 := by
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hd_h, hd_01,
      _root_.TensorProduct.zero_tmul, sub_zero, _root_.TensorProduct.sub_tmul]
    simp only [_root_.TensorProduct.cyclicSum_def, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub,
      _root_.TensorProduct.cyclicPerm_tmul]
    abel
  have hc10 : _root_.TensorProduct.cyclicSum R (Matrix (Fin 2) (Fin 2) R)
      (d.rTensor _ (e10 ⊗ₜ[R] h - h ⊗ₜ[R] e10)) = 0 := by
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hd_h, hd_10,
      _root_.TensorProduct.zero_tmul, sub_zero, _root_.TensorProduct.sub_tmul]
    simp only [_root_.TensorProduct.cyclicSum_def, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub,
      _root_.TensorProduct.cyclicPerm_tmul]
    abel
  intro X
  change _root_.TensorProduct.cyclicSum R (Matrix (Fin 2) (Fin 2) R) (d.rTensor _ (d X)) = 0
  rw [hX_basis X]
  simp only [map_add, map_smul, hd_00, hd_11, smul_zero, zero_add, add_zero, hd_01, hd_10,
    hc01, hc10]

/-- **Standard Drinfeld coboundary Lie bialgebra on `gl_2 = Matrix (Fin 2) (Fin 2) R`** over
arbitrary commutative rings `R`, built from `r = E_{01} ∧ E_{10}` via `LieBialgebra`. -/
@[instance_reducible] noncomputable def gl2StdLieCoalgebra :=
  LieBialgebra.lieCoalgebraOfSkewOneCocycle (gl2StdOneCocycle R) (gl2Std_cojacobi R)

/-- Explicit coboundary formula `X ↦ ⁅X, E_{01} ⊗ E_{10} - E_{10} ⊗ E_{01}⁆` for the cobracket
of `gl2StdLieCoalgebra R`. -/
theorem gl2StdLieCoalgebra_cobracket (X : Matrix (Fin 2) (Fin 2) R) :
    @LieCoalgebraStruct.cobracket R (Matrix (Fin 2) (Fin 2) R) _ _ _
        (gl2StdLieCoalgebra R).toLieCoalgebraStruct X =
      ⁅X, Matrix.single (0 : Fin 2) 1 (1 : R) ⊗ₜ[R] Matrix.single (1 : Fin 2) 0 (1 : R) -
        Matrix.single (1 : Fin 2) 0 (1 : R) ⊗ₜ[R] Matrix.single (0 : Fin 2) 1 (1 : R)⁆ := by
  rw [gl2StdLieCoalgebra, LieBialgebra.cobracket_lieCoalgebraOfSkewOneCocycle,
    gl2StdOneCocycle, TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe,
    TauCeti.LieModule.Cohomology.d₀₁_apply, LieSubmodule.coe_bracket]
  dsimp [gl2RM]

/-- Over any `[Nontrivial R]`, `gl2StdLieCoalgebra R` defines a nontrivial coboundary Lie bialgebra
structure on `gl_2(R)`. -/
theorem gl2_standard_lieBialgebra [Nontrivial R] :
    @LieBialgebra R (Matrix (Fin 2) (Fin 2) R) _ _ _ (gl2StdLieCoalgebra R) ∧
      @LieBialgebra.IsCoboundary R (Matrix (Fin 2) (Fin 2) R) _ _ _ (gl2StdLieCoalgebra R) ∧
      @LieCoalgebraStruct.cobracket R (Matrix (Fin 2) (Fin 2) R) _ _ _
        (gl2StdLieCoalgebra R).toLieCoalgebraStruct ≠ 0 := by
  refine ⟨LieBialgebra.ofSkewOneCocycle (gl2StdOneCocycle R) (gl2Std_cojacobi R),
    (LieBialgebra.isCoboundary_ofSkewOneCocycle_iff (gl2StdOneCocycle R) (gl2Std_cojacobi R)).mpr
      (TauCeti.LieModule.Cohomology.firstCohomologyMk_d₀₁Cocycle R _ _ (gl2RM R)), ?_⟩
  intro h0
  let p01 : Matrix (Fin 2) (Fin 2) R →ₗ[R] R := Matrix.entryLinearMap R R (0 : Fin 2) 1
  let p00 : Matrix (Fin 2) (Fin 2) R →ₗ[R] R := Matrix.entryLinearMap R R (0 : Fin 2) 0
  have hev := congrArg (fun f : Matrix (Fin 2) (Fin 2) R →ₗ[R]
      Matrix (Fin 2) (Fin 2) R ⊗[R] Matrix (Fin 2) (Fin 2) R ↦
    LinearMap.mul' R R (_root_.TensorProduct.map p01 p00 (f (Matrix.single (0 : Fin 2) 1 (1 : R)))))
    h0
  have hcoeff :
      @LieCoalgebraStruct.cobracket R (Matrix (Fin 2) (Fin 2) R) _ _ _
        (gl2StdLieCoalgebra R).toLieCoalgebraStruct (Matrix.single (0 : Fin 2) 1 (1 : R)) =
      Matrix.single (0 : Fin 2) 1 (1 : R) ⊗ₜ[R]
          (Matrix.single (0 : Fin 2) 0 (1 : R) - Matrix.single (1 : Fin 2) 1 (1 : R)) -
        (Matrix.single (0 : Fin 2) 0 (1 : R) - Matrix.single (1 : Fin 2) 1 (1 : R)) ⊗ₜ[R]
          Matrix.single (0 : Fin 2) 1 (1 : R) := by
    rw [gl2StdLieCoalgebra, LieBialgebra.cobracket_lieCoalgebraOfSkewOneCocycle,
      gl2StdOneCocycle, TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe,
      TauCeti.LieModule.Cohomology.d₀₁_apply, LieSubmodule.coe_bracket]
    have h2 : ⁅Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : R),
        Matrix.single (1 : Fin 2) (0 : Fin 2) (1 : R)⁆ =
        Matrix.single (0 : Fin 2) 0 (1 : R) - Matrix.single (1 : Fin 2) 1 (1 : R) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Ring.lie_def]
    dsimp [gl2RM]
    simp [TensorProduct.LieModule.lie_tmul_right, h2]
  rw [hcoeff, LinearMap.zero_apply, map_zero, map_zero] at hev
  simp [p01, p00] at hev

private def borel2H0 : TauCeti.upperTriangular R (Fin 2) :=
  ⟨Matrix.single (0 : Fin 2) 0 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩

private def borel2H1 : TauCeti.upperTriangular R (Fin 2) :=
  ⟨Matrix.single (1 : Fin 2) 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩

private def borel2E01 : TauCeti.upperTriangular R (Fin 2) :=
  ⟨Matrix.single (0 : Fin 2) 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩

private noncomputable def borel2RM :
    TensorProduct.LieModule.skewSubmodule R (TauCeti.upperTriangular R (Fin 2))
      (TauCeti.upperTriangular R (Fin 2)) :=
  ⟨borel2H0 R ⊗ₜ[R] borel2E01 R - borel2E01 R ⊗ₜ[R] borel2H0 R,
    TensorProduct.LieModule.tmul_sub_tmul_mem_skewSubmodule _ _⟩

private noncomputable def borel2StdOneCocycle :
    TauCeti.LieModule.Cohomology.oneCocycle R (TauCeti.upperTriangular R (Fin 2))
      (TensorProduct.LieModule.skewSubmodule R (TauCeti.upperTriangular R (Fin 2))
        (TauCeti.upperTriangular R (Fin 2))) :=
  TauCeti.LieModule.Cohomology.d₀₁Cocycle R (TauCeti.upperTriangular R (Fin 2))
    (TensorProduct.LieModule.skewSubmodule R (TauCeti.upperTriangular R (Fin 2))
      (TauCeti.upperTriangular R (Fin 2))) (borel2RM R)

private lemma borel2Std_cojacobi :
    ∀ X : TauCeti.upperTriangular R (Fin 2),
      _root_.TensorProduct.cyclicSum R (TauCeti.upperTriangular R (Fin 2))
        ((LinearMap.rTensor (TauCeti.upperTriangular R (Fin 2))
          ((TensorProduct.LieModule.skewSubmodule R (TauCeti.upperTriangular R (Fin 2))
            (TauCeti.upperTriangular R (Fin 2))).incl.toLinearMap ∘ₗ
              (borel2StdOneCocycle R).1)) ((borel2StdOneCocycle R).1 X : _)) = 0 := by
  let d : TauCeti.upperTriangular R (Fin 2) →ₗ[R]
      TauCeti.upperTriangular R (Fin 2) ⊗[R] TauCeti.upperTriangular R (Fin 2) :=
    (TensorProduct.LieModule.skewSubmodule R (TauCeti.upperTriangular R (Fin 2))
      (TauCeti.upperTriangular R (Fin 2))).incl.toLinearMap ∘ₗ (borel2StdOneCocycle R).1
  have hh0_e01 : ⁅borel2H0 R, borel2E01 R⁆ = borel2E01 R := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, borel2H0, borel2E01]
  have hh1_e01 : ⁅borel2H1 R, borel2E01 R⁆ = -borel2E01 R := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, borel2H1, borel2E01]
  have hh0_h1 : ⁅borel2H0 R, borel2H1 R⁆ = 0 := by
    apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
      simp [LieSubalgebra.coe_bracket, Ring.lie_def, borel2H0, borel2H1]
  have hd_apply : ∀ X : TauCeti.upperTriangular R (Fin 2),
      d X = (⁅X, borel2H0 R⁆ ⊗ₜ[R] borel2E01 R + borel2H0 R ⊗ₜ[R] ⁅X, borel2E01 R⁆) -
        (⁅X, borel2E01 R⁆ ⊗ₜ[R] borel2H0 R + borel2E01 R ⊗ₜ[R] ⁅X, borel2H0 R⁆) := fun X ↦ by
    have hx : d X = ((borel2StdOneCocycle R).1 X :
        TauCeti.upperTriangular R (Fin 2) ⊗[R] TauCeti.upperTriangular R (Fin 2)) := rfl
    rw [hx, borel2StdOneCocycle, TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe,
      TauCeti.LieModule.Cohomology.d₀₁_apply, LieSubmodule.coe_bracket]
    dsimp [borel2RM]
    simp [TensorProduct.LieModule.lie_tmul_right]
  have hd_h0 : d (borel2H0 R) = borel2H0 R ⊗ₜ[R] borel2E01 R - borel2E01 R ⊗ₜ[R] borel2H0 R := by
    rw [hd_apply, lie_self (borel2H0 R), hh0_e01]; simp
  have hd_h1 : d (borel2H1 R) = -(borel2H0 R ⊗ₜ[R] borel2E01 R - borel2E01 R ⊗ₜ[R] borel2H0 R) := by
    rw [hd_apply, ← lie_skew (borel2H1 R) (borel2H0 R), hh0_h1, hh1_e01]
    simp [_root_.TensorProduct.tmul_neg, _root_.TensorProduct.neg_tmul]; abel
  have hd_e01 : d (borel2E01 R) = 0 := by
    rw [hd_apply, lie_self (borel2E01 R), ← lie_skew (borel2E01 R) (borel2H0 R), hh0_e01]
    simp [_root_.TensorProduct.tmul_neg, _root_.TensorProduct.neg_tmul]
  have hX_basis : ∀ X : TauCeti.upperTriangular R (Fin 2),
      X = (X : Matrix (Fin 2) (Fin 2) R) 0 0 • borel2H0 R +
        (X : Matrix (Fin 2) (Fin 2) R) 0 1 • borel2E01 R +
        (X : Matrix (Fin 2) (Fin 2) R) 1 1 • borel2H1 R := fun X ↦ by
    have h10 : (X : Matrix (Fin 2) (Fin 2) R) 1 0 = 0 :=
      TauCeti.mem_upperTriangular_iff.mp X.2 1 0 (by decide)
    apply Subtype.ext; ext i j
    fin_cases i <;> fin_cases j <;> simp [borel2H0, borel2H1, borel2E01, h10]
  have hc : _root_.TensorProduct.cyclicSum R (TauCeti.upperTriangular R (Fin 2))
      (d.rTensor _ (borel2H0 R ⊗ₜ[R] borel2E01 R - borel2E01 R ⊗ₜ[R] borel2H0 R)) = 0 := by
    rw [map_sub, LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hd_h0, hd_e01,
      _root_.TensorProduct.zero_tmul, sub_zero, _root_.TensorProduct.sub_tmul]
    simp only [_root_.TensorProduct.cyclicSum_def, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, map_sub,
      _root_.TensorProduct.cyclicPerm_tmul]
    abel
  intro X
  change _root_.TensorProduct.cyclicSum R (TauCeti.upperTriangular R (Fin 2))
    (d.rTensor _ (d X)) = 0
  rw [hX_basis X]
  simp only [map_add, map_smul, map_neg, hd_h0, hd_h1, hd_e01, smul_zero, add_zero, hc, neg_zero]

/-- **Standard coboundary Lie bialgebra on the Borel `b_2 = TauCeti.upperTriangular R (Fin 2)`**
over arbitrary commutative rings `R`, built from `r = E_{00} ∧ E_{01}`. -/
@[instance_reducible] noncomputable def borel2StdLieCoalgebra :=
  LieBialgebra.lieCoalgebraOfSkewOneCocycle (borel2StdOneCocycle R) (borel2Std_cojacobi R)

/-- Explicit coboundary formula `X ↦ ⁅X, E_{00} ⊗ E_{01} - E_{01} ⊗ E_{00}⁆` for the cobracket
of `borel2StdLieCoalgebra R`. -/
theorem borel2StdLieCoalgebra_cobracket (X : TauCeti.upperTriangular R (Fin 2)) :
    @LieCoalgebraStruct.cobracket R (TauCeti.upperTriangular R (Fin 2)) _ _ _
        (borel2StdLieCoalgebra R).toLieCoalgebraStruct X =
      ⁅X, (⟨Matrix.single (0 : Fin 2) 0 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩ :
            TauCeti.upperTriangular R (Fin 2)) ⊗ₜ[R]
          (⟨Matrix.single (0 : Fin 2) 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩ :
            TauCeti.upperTriangular R (Fin 2)) -
        (⟨Matrix.single (0 : Fin 2) 1 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩ :
            TauCeti.upperTriangular R (Fin 2)) ⊗ₜ[R]
          (⟨Matrix.single (0 : Fin 2) 0 1, TauCeti.single_mem_upperTriangular (by decide) 1⟩ :
            TauCeti.upperTriangular R (Fin 2))⁆ := by
  rw [borel2StdLieCoalgebra, LieBialgebra.cobracket_lieCoalgebraOfSkewOneCocycle,
    borel2StdOneCocycle, TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe,
    TauCeti.LieModule.Cohomology.d₀₁_apply, LieSubmodule.coe_bracket]
  dsimp [borel2RM, borel2H0, borel2E01]

/-- Over any `[Nontrivial R]`, `borel2StdLieCoalgebra R` defines a nontrivial coboundary Lie
bialgebra structure on `b_2(R)`. -/
theorem borel2_standard_lieBialgebra [Nontrivial R] :
    @LieBialgebra R (TauCeti.upperTriangular R (Fin 2)) _ _ _ (borel2StdLieCoalgebra R) ∧
      @LieBialgebra.IsCoboundary R (TauCeti.upperTriangular R (Fin 2)) _ _ _
        (borel2StdLieCoalgebra R) ∧
      @LieCoalgebraStruct.cobracket R (TauCeti.upperTriangular R (Fin 2)) _ _ _
        (borel2StdLieCoalgebra R).toLieCoalgebraStruct ≠ 0 := by
  refine ⟨LieBialgebra.ofSkewOneCocycle (borel2StdOneCocycle R) (borel2Std_cojacobi R),
    (LieBialgebra.isCoboundary_ofSkewOneCocycle_iff (borel2StdOneCocycle R)
      (borel2Std_cojacobi R)).mpr
      (TauCeti.LieModule.Cohomology.firstCohomologyMk_d₀₁Cocycle R _ _ (borel2RM R)), ?_⟩
  intro h0
  let p00 : TauCeti.upperTriangular R (Fin 2) →ₗ[R] R :=
    Matrix.entryLinearMap R R (0 : Fin 2) 0 ∘ₗ
      (TauCeti.upperTriangular R (Fin 2)).incl.toLinearMap
  let p01 : TauCeti.upperTriangular R (Fin 2) →ₗ[R] R :=
    Matrix.entryLinearMap R R (0 : Fin 2) 1 ∘ₗ
      (TauCeti.upperTriangular R (Fin 2)).incl.toLinearMap
  have hev := congrArg (fun f : TauCeti.upperTriangular R (Fin 2) →ₗ[R]
      TauCeti.upperTriangular R (Fin 2) ⊗[R] TauCeti.upperTriangular R (Fin 2) ↦
    LinearMap.mul' R R (_root_.TensorProduct.map p00 p01 (f (borel2H0 R)))) h0
  have hcoeff :
      @LieCoalgebraStruct.cobracket R (TauCeti.upperTriangular R (Fin 2)) _ _ _
        (borel2StdLieCoalgebra R).toLieCoalgebraStruct (borel2H0 R) =
      borel2H0 R ⊗ₜ[R] borel2E01 R - borel2E01 R ⊗ₜ[R] borel2H0 R := by
    rw [borel2StdLieCoalgebra, LieBialgebra.cobracket_lieCoalgebraOfSkewOneCocycle,
      borel2StdOneCocycle, TauCeti.LieModule.Cohomology.d₀₁Cocycle_coe,
      TauCeti.LieModule.Cohomology.d₀₁_apply, LieSubmodule.coe_bracket]
    have hh0_e01 : ⁅borel2H0 R, borel2E01 R⁆ = borel2E01 R := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;>
        simp [LieSubalgebra.coe_bracket, Ring.lie_def, borel2H0, borel2E01]
    dsimp [borel2RM]
    simp [TensorProduct.LieModule.lie_tmul_right, hh0_e01]
  rw [hcoeff, LinearMap.zero_apply, map_zero, map_zero] at hev
  simp [p00, p01, borel2H0, borel2E01] at hev

end MatrixBialgebras

end NonVacuityWitnesses

end Algebra.GLHopfParabolicInterop

end
