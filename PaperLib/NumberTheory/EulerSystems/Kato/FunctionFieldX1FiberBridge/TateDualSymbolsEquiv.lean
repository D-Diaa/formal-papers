/-
Copyright (c) 2026 Formal Papers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import
  PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.KummerPicardTorsion
public import
  PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.PoincareTateDuality
public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.FunctionFieldPicardEquiv
public import
  PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.ConstExtConorm
public import
  PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
public import
  PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveKummer

import all PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison.KummerPicardTorsion
import all PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge.FunctionFieldPicardEquiv
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveHecke
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveKummer
import all PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularCurveModel

import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Flat.Basic
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence

/-!
# Tate-Module Comparison from `xOneFiber` to Dual Cuspidal Modular Symbols

For every level `L ≥ 5` and prime `p`, this module bridges the degree-zero Picard group of
`xOneFiber L h4 PaperLib.Ω` to the dual of cuspidal weight-`2` modular symbols
`LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L))` via `Ω ↪ ℂ` torsion descent and the analytic
Kummer–Picard isomorphism, under standard Lean axioms:

1. **Polymorphic constant-extension base change & conorm equivariance**
   (`constExtBaseChangeEquiv`, `placeConorm_equivOfAlgEquiv`, `conormPicZero_algEquiv`).
2. **Torsion descent across `Ω ↪ ℂ` to `ℳ(X₁(L))`** (`omegaToComplex`, `constExtOmegaToX1Equiv`,
   `picZeroOmegaToX1TorsionEquiv`, `xOneFiberPicZeroTorsionEquivX1`) with diamond equivariance.
3. **Transition compatibility of `analyticKummerPicardEquiv`** across multiplication by `p`
   (`analyticKummerPicardEquiv_tateModuleTransition`).
4. **Integral and rational Tate-module identifications** (`xOneFiberPicTateEquivDualSymbolsInt`,
   `xOneFiberPicRationalTateEquivDualSymbols`,
   `xOneFiberPicRationalTateEquivDualSymbols_diamond`).
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory CongruenceSubgroup Filter Function Limits Module
open TauCeti TauCeti.AlgebraicGeometry TensorProduct
open PaperLib
open PaperLib.NumberTheory.EulerSystems.Kato.EtaleJacobianComparison
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveComparisonBridge
open PaperLib.NumberTheory.EulerSystems.Kato.ModularCurveEtaleRealization
open PaperLib.GaloisRepresentation.ModularNewform.AlgebraicPicardDescent
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveComparison
  hiding Y1CoordRing isDomain_y1CoordRing
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveHecke
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveKummer
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveModel
open PaperLib.GaloisRepresentation.ModularNewform.ModularCurveTorsion
open PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel
open scoped TensorProduct Topology

namespace PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge

attribute [local instance high]
  PaperLib.GaloisRepresentation.ModularNewform.RationalBaseModel.instAlgebraY1RatCoordRing
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-! ### Section 2: `Ω ↪ ℂ` Constant-Field Torsion Descent to `ℳ(X₁(L))` -/

section OmegaToComplexDescent


private lemma isDomain_y1Rat_tensor_complex {L : ℕ} (hL : 5 ≤ L) [NeZero L] :
    have _ : IsDomain (Y1RatCoordRing L) := isDomain_y1RatCoordRing hL
    IsDomain (Y1RatFunctionField L ⊗[ℚ] ℂ) := by
  intro _
  have _ := isDomain_complex_tensorProduct_y1Rat hL
  exact (Algebra.TensorProduct.comm ℚ ℂ (Y1RatFunctionField L)).toRingEquiv.isDomain_iff.mp
    inferInstance

private def constExtCommComplexEquiv {F : Type*} [Field F] [Algebra ℚ F] :
    FractionRing (F ⊗[ℚ] ℂ) ≃ₐ[ℂ] FractionRing (ℂ ⊗[ℚ] F) :=
  let cRing : (F ⊗[ℚ] ℂ) ≃+* (ℂ ⊗[ℚ] F) := (Algebra.TensorProduct.comm ℚ F ℂ).toRingEquiv
  let eRing : FractionRing (F ⊗[ℚ] ℂ) ≃+* FractionRing (ℂ ⊗[ℚ] F) :=
    IsFractionRing.ringEquivOfRingEquiv cRing
  AlgEquiv.ofRingEquiv (f := eRing) fun z ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ (F ⊗[ℚ] ℂ) (FractionRing (F ⊗[ℚ] ℂ)),
      IsScalarTower.algebraMap_apply ℂ (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F))]
    change IsFractionRing.ringEquivOfRingEquiv cRing
        (algebraMap (F ⊗[ℚ] ℂ) (FractionRing (F ⊗[ℚ] ℂ)) ((1 : F) ⊗ₜ[ℚ] z)) =
      algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) (z ⊗ₜ[ℚ] (1 : F))
    rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
    rfl

private lemma constExtCommComplexEquiv_algebraMap {F : Type*} [Field F] [Algebra ℚ F]
    (f : F) (z : ℂ) :
    constExtCommComplexEquiv (F := F) (algebraMap (F ⊗[ℚ] ℂ) (FractionRing (F ⊗[ℚ] ℂ))
        (f ⊗ₜ[ℚ] z)) =
      algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) (z ⊗ₜ[ℚ] f) := by
  dsimp only [constExtCommComplexEquiv]
  change IsFractionRing.ringEquivOfRingEquiv (Algebra.TensorProduct.comm ℚ F ℂ).toRingEquiv
      (algebraMap (F ⊗[ℚ] ℂ) (FractionRing (F ⊗[ℚ] ℂ)) (f ⊗ₜ[ℚ] z)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  rfl


private lemma constExtCommComplexEquiv_diamond {F E : Type*} [Field F] [Field E]
    [Algebra ℚ F] [Algebra ℂ E] [IsDomain (F ⊗[ℚ] ℂ)]
    (eC : FractionRing (ℂ ⊗[ℚ] F) ≃ₐ[ℂ] E) (d : F ≃ₐ[ℚ] F) (dE : E ≃ₐ[ℂ] E)
    (ht : ∀ (c : ℂ) (f : F),
      eC (algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) (c ⊗ₜ[ℚ] d f)) =
        dE (eC (algebraMap (ℂ ⊗[ℚ] F) (FractionRing (ℂ ⊗[ℚ] F)) (c ⊗ₜ[ℚ] f))))
    (w : FractionRing (F ⊗[ℚ] ℂ)) :
    eC (constExtCommComplexEquiv (F := F) (constExtAlgEquiv (K := ℂ) d w)) =
      dE (eC (constExtCommComplexEquiv (F := F) w)) := by
  let eF : FractionRing (F ⊗[ℚ] ℂ) ≃ₐ[ℂ] E := (constExtCommComplexEquiv (F := F)).trans eC
  have hring : eF.toRingHom.comp (constExtAlgEquiv (K := ℂ) d).toRingHom =
      dE.toRingHom.comp eF.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (F ⊗[ℚ] ℂ))
    apply RingHom.ext
    intro t
    induction t using TensorProduct.inductionOn with
    | tmul f c =>
      change eF (constExtAlgEquiv (K := ℂ) d (algebraMap (F ⊗[ℚ] ℂ) _ (f ⊗ₜ[ℚ] c))) =
        dE (eF (algebraMap (F ⊗[ℚ] ℂ) _ (f ⊗ₜ[ℚ] c)))
      rw [constExtAlgEquiv_apply, constExtAlgHom_algebraMap_tensor, AlgEquiv.coe_toAlgHom]
      dsimp only [eF, AlgEquiv.trans_apply]
      rw [constExtCommComplexEquiv_algebraMap, constExtCommComplexEquiv_algebraMap]
      exact ht c f
    | add t₁ t₂ h₁ h₂ =>
      let lhs := (eF.toRingHom.comp (constExtAlgEquiv (K := ℂ) d).toRingHom).comp
        (algebraMap (F ⊗[ℚ] ℂ) (FractionRing (F ⊗[ℚ] ℂ)))
      let rhs := (dE.toRingHom.comp eF.toRingHom).comp
        (algebraMap (F ⊗[ℚ] ℂ) (FractionRing (F ⊗[ℚ] ℂ)))
      exact ((lhs.map_add t₁ t₂).trans (congrArg₂ (· + ·) h₁ h₂)).trans (rhs.map_add t₁ t₂).symm
  exact RingHom.congr_fun hring w


private def picZeroTorsionDescentOfAlgEquiv {k K F F' : Type*} [Field k] [IsAlgClosed k]
    [Field K] [IsAlgClosed K] [Algebra k K] [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
    [Field F'] [Algebra K F'] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hF' : IsFunctionField K F') (e : FractionRing (F ⊗[k] K) ≃ₐ[K] F') {n : ℕ} (hn : 1 ≤ n)
    [Finite (AddSubgroup.torsionBy (Divisor.degreeClass hF').ker (n : ℤ))] :
    AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ) ≃+
      AddSubgroup.torsionBy (Divisor.degreeClass hF').ker (n : ℤ) := by
  let hFK := isFunctionFieldConstExt (K := K) hF
  let ePic : (Divisor.degreeClass hFK).ker ≃+ (Divisor.degreeClass hF').ker :=
    degreeZeroClassGroupEquivOfAlgEquiv hFK hF' e
  let eTor : AddSubgroup.torsionBy (Divisor.degreeClass hFK).ker (n : ℤ) ≃+
      AddSubgroup.torsionBy (Divisor.degreeClass hF').ker (n : ℤ) :=
    { toFun := fun x ↦ ⟨ePic x.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
      invFun := fun y ↦ ⟨ePic.symm y.1, by
        rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
          AddSubgroup.torsionBy.nsmul_iff.mp y.2, map_zero]⟩
      left_inv := fun x ↦ Subtype.ext (ePic.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (ePic.apply_symm_apply y.1)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ePic _ _) }
  have _ : Finite (AddSubgroup.torsionBy (Divisor.degreeClass hFK).ker (n : ℤ)) :=
    Finite.of_equiv _ eTor.symm.toEquiv
  let P₀ : Place k F := Classical.choice (Place.nonempty hF)
  have hP₀ : P₀.degree = 1 := P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
  exact (picZeroTorsionConormEquiv (K := K) hF hex P₀ hP₀ hn).trans eTor

private lemma picZeroTorsionDescentOfAlgEquiv_coe {k K F F' : Type*} [Field k] [IsAlgClosed k]
    [Field K] [IsAlgClosed K] [Algebra k K] [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
    [Field F'] [Algebra K F'] (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hF' : IsFunctionField K F') (e : FractionRing (F ⊗[k] K) ≃ₐ[K] F') {n : ℕ} (hn : 1 ≤ n)
    [Finite (AddSubgroup.torsionBy (Divisor.degreeClass hF').ker (n : ℤ))]
    (c : AddSubgroup.torsionBy (Divisor.degreeClass hF).ker (n : ℤ)) :
    (picZeroTorsionDescentOfAlgEquiv hF hex hF' e hn c).1 =
      degreeZeroClassGroupEquivOfAlgEquiv (isFunctionFieldConstExt (K := K) hF) hF' e
        (conormPicZero (K := K) hF c.1) := rfl

private lemma conormPicZero_algEquiv_conj {k K F F' : Type*} [Field k] [IsAlgClosed k]
    [Field K] [IsAlgClosed K] [Algebra k K] [Field F] [Algebra k F] [IsDomain (F ⊗[k] K)]
    [Field F'] [Algebra K F'] (hF : IsFunctionField k F)
    (hF' : IsFunctionField K F') (e : FractionRing (F ⊗[k] K) ≃ₐ[K] F')
    (d : F ≃ₐ[k] F) (d' : F' ≃ₐ[K] F')
    (hcomm : ∀ z : FractionRing (F ⊗[k] K), e (constExtAlgEquiv (K := K) d z) = d' (e z))
    (c : (Divisor.degreeClass hF).ker) :
    ((degreeZeroClassGroupEquivOfAlgEquiv (isFunctionFieldConstExt (K := K) hF) hF' e
        (conormPicZero (K := K) hF (degreeZeroClassGroupEquivOfAlgEquiv hF hF d c))).1 :
        (Place.orderSystem hF').ClassGroup) =
      d' • (degreeZeroClassGroupEquivOfAlgEquiv (isFunctionFieldConstExt (K := K) hF) hF' e
        (conormPicZero (K := K) hF c)).1 := by
  let hFK := isFunctionFieldConstExt (K := K) hF
  rw [conormPicZero_algEquiv hF d]
  have hconj := congrArg Subtype.val
    (degreeZeroClassGroupEquivOfRingEquiv_conj hFK hF' e (RingEquiv.refl K)
      (constExtAlgEquiv (K := K) d).toRingEquiv d'.toRingEquiv
      (fun r ↦ (constExtAlgEquiv (K := K) d).commutes r) (fun r ↦ d'.commutes r) hcomm
      (conormPicZero (K := K) hF c))
  exact hconj.trans (coe_degreeZeroClassGroupEquivOfAlgEquiv_eq_smul hF' d' _)


/-- Restriction of an additive equivalence to `n`-torsion subgroups. -/
def torsionEquivOfAddEquiv {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (n : ℕ) :
    AddSubgroup.torsionBy A (n : ℤ) ≃+ AddSubgroup.torsionBy B (n : ℤ) where
  toFun x := ⟨e x.1, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
      AddSubgroup.torsionBy.nsmul_iff.mp x.2, map_zero]⟩
  invFun y := ⟨e.symm y.1, by
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul,
      AddSubgroup.torsionBy.nsmul_iff.mp y.2, map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.1)
  right_inv y := Subtype.ext (e.apply_symm_apply y.1)
  map_add' _ _ := Subtype.ext (map_add e _ _)

private lemma addEquiv_nsmul {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) (k : ℕ) (a : A) : e (k • a) = k • e a :=
  map_nsmul e k a

private lemma addEquiv_symm_eq_of_eq {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (e : A ≃+ B) {a : A} {b : B} (h : e a = b) : e.symm b = a := by
  rw [← h, e.symm_apply_apply]

private lemma baseChange_trans_equiv_comm {R S A B C : Type*}
    [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]
    [AddCommGroup C] [Module S C]
    (e₁ : A ≃ₗ[R] B) (e₂ : (S ⊗[R] B) ≃ₗ[S] C)
    (fA : A →ₗ[R] A) (fB : B →ₗ[R] B) (fC : C →ₗ[S] C)
    (h₁ : ∀ a, e₁ (fA a) = fB (e₁ a)) (h₂ : ∀ v, e₂ (fB.baseChange S v) = fC (e₂ v))
    (v : S ⊗[R] A) :
    ((e₁.baseChange R S _ _).trans e₂) (fA.baseChange S v) =
      fC (((e₁.baseChange R S _ _).trans e₂) v) := by
  induction v using TensorProduct.inductionOn with
  | tmul s a =>
    dsimp only [LinearEquiv.trans_apply]
    rw [LinearMap.baseChange_tmul, LinearEquiv.baseChange_tmul, h₁ a,
      ← LinearMap.baseChange_tmul fB s (e₁ a), h₂, LinearEquiv.baseChange_tmul]
  | add v₁ v₂ hv₁ hv₂ => rw [map_add, map_add, map_add, map_add, hv₁, hv₂]


private lemma picTorsionEquivPicZeroTorsion_val_val {L : Type} [Field L] (X : Scheme.{0})
    [X.Over (Spec (.of L))] [IsProper (X ↘ Spec (.of L))]
    [SmoothOfRelativeDimension 1 (X ↘ Spec (.of L))] [GeometricallyConnected (X ↘ Spec (.of L))]
    {p : ℕ} (hp : 0 < p) (n : ℕ) (x : TateModuleLevel p (Additive (LineBundleClass X)) n) :
    (picTorsionEquivPicZeroTorsion (L := L) X hp n x).1.1 = x.1 := rfl

private lemma torsionEquiv_diamond_chase {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    {m : ℕ} (e₁ : A ≃+ B) (e₂ : AddSubgroup.torsionBy B (m : ℤ) ≃+ C)
    (fB : B ≃+ B) (fC : C →+ C)
    (h₂ : ∀ c : AddSubgroup.torsionBy B (m : ℤ),
      e₂ (torsionEquivOfAddEquiv fB m c) = fC (e₂ c))
    (y y' : AddSubgroup.torsionBy A (m : ℤ))
    (h₁ : e₁ y'.1 = fB (e₁ y.1)) :
    e₂ (torsionEquivOfAddEquiv e₁ m y') = fC (e₂ (torsionEquivOfAddEquiv e₁ m y)) := by
  have hc : torsionEquivOfAddEquiv e₁ m y' =
      torsionEquivOfAddEquiv fB m (torsionEquivOfAddEquiv e₁ m y) :=
    Subtype.ext h₁
  exact (congrArg e₂ hc).trans (h₂ (torsionEquivOfAddEquiv e₁ m y))

private lemma addSubgroup_eq_of_val_eq {G : Type*} [AddCommGroup G] {S : AddSubgroup G}
    {a b : S} (h : a.1 = b.1) : a = b :=
  Subtype.ext h


end OmegaToComplexDescent

/-! ### Section 3: Transition Compatibility of `analyticKummerPicardEquiv` -/

section AnalyticKummerTransition

private def stdPrimitiveRoot (n : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / n)) (Complex.exp_ne_zero _)

private lemma isPrimitiveRoot_stdPrimitiveRoot {n : ℕ} (hn : 1 ≤ n) :
    IsPrimitiveRoot (stdPrimitiveRoot n) n :=
  ⟨Units.ext (by
      simpa [stdPrimitiveRoot] using (Complex.isPrimitiveRoot_exp n (by omega)).pow_eq_one),
    fun l hl ↦ (Complex.isPrimitiveRoot_exp n (by omega)).dvd_of_pow_eq_one l
      (by simpa [stdPrimitiveRoot] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hl)⟩

private lemma stdPrimitiveRoot_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    stdPrimitiveRoot (p ^ (n + 1)) ^ p = stdPrimitiveRoot (p ^ n) := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  dsimp only [stdPrimitiveRoot, Units.val_mk0]
  rw [← Complex.exp_nat_mul]
  congr 1
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpn0 : ((p ^ n : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero n hp.ne_zero)
  push_cast
  rw [pow_succ]
  field_simp [hp0, hpn0]

private lemma zmodEquivRootsOfUnity_symm_pow {p : ℕ} (hp : p.Prime) (n : ℕ)
    (ζ : rootsOfUnity (p ^ (n + 1)) ℂ) :
    let _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
    let _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.ne_zero⟩
    let ζ' : rootsOfUnity (p ^ n) ℂ := ⟨(ζ : ℂˣ) ^ p, by
      rw [mem_rootsOfUnity, ← pow_mul, mul_comm, ← pow_succ]
      exact (mem_rootsOfUnity (p ^ (n + 1)) _).mp ζ.2⟩
    ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))
        ((isPrimitiveRoot_stdPrimitiveRoot
          (Nat.one_le_pow (n + 1) p hp.pos)).zmodEquivRootsOfUnity.symm (Additive.ofMul ζ)) =
      (isPrimitiveRoot_stdPrimitiveRoot
        (Nat.one_le_pow n p hp.pos)).zmodEquivRootsOfUnity.symm (Additive.ofMul ζ') := by
  intro _ _ ζ'
  have h1 := isPrimitiveRoot_stdPrimitiveRoot (Nat.one_le_pow (n + 1) p hp.pos)
  have h0 := isPrimitiveRoot_stdPrimitiveRoot (Nat.one_le_pow n p hp.pos)
  set a : ZMod (p ^ (n + 1)) := h1.zmodEquivRootsOfUnity.symm (Additive.ofMul ζ)
  have hζ_val : (ζ : ℂˣ) = stdPrimitiveRoot (p ^ (n + 1)) ^ a.val := by
    have hEq := congrArg (fun x : Additive (rootsOfUnity (p ^ (n + 1)) ℂ) ↦ (x.toMul : ℂˣ))
      (h1.zmodEquivRootsOfUnity.apply_symm_apply (Additive.ofMul ζ))
    have hnat : ((h1.zmodEquivRootsOfUnity a).toMul : ℂˣ) =
        stdPrimitiveRoot (p ^ (n + 1)) ^ a.val := by
      conv_lhs => rw [← ZMod.natCast_zmod_val a]
      exact h1.coe_zmodEquivRootsOfUnity_apply_natCast a.val
    exact hEq.symm.trans hnat
  apply h0.zmodEquivRootsOfUnity.injective
  rw [h0.zmodEquivRootsOfUnity.apply_symm_apply]
  apply Additive.toMul.injective
  apply Subtype.ext
  have hcast : ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) a =
      (a.val : ZMod (p ^ n)) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [map_natCast]
  change ((h0.zmodEquivRootsOfUnity
      (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) a)).toMul : ℂˣ) = (ζ : ℂˣ) ^ p
  rw [hcast, h0.coe_zmodEquivRootsOfUnity_apply_natCast a.val, hζ_val, ← pow_mul, mul_comm a.val p,
    pow_mul, stdPrimitiveRoot_pow hp n]

private lemma kerCuspOrbitBoundaryHomEquiv_apply_manin (Γ : Subgroup (Matrix.SpecialLinearGroup
    (Fin 2) ℤ)) {A : Type*} [AddCommGroup A]
    (φ : LinearMap.ker (cuspOrbitBoundary ℤ Γ) →+ A) (g : Additive ↥Γ) :
    (kerCuspOrbitBoundaryHomEquiv Γ A φ).1 g = φ (maninKerHom Γ g) := rfl

private lemma analyticKummerPicardEquiv_eval_manin {L : ℕ} (hL : 5 ≤ L) {n : ℕ} (hn : 1 ≤ n)
    [NeZero n]
    (c : AddSubgroup.torsionBy (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n : ℤ))
    (g : Additive ↥(Gamma1 L)) :
    (kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n)
        (analyticKummerPicardEquiv hL hn c)).1 g =
      (isPrimitiveRoot_stdPrimitiveRoot hn).zmodEquivRootsOfUnity.symm
        ((kummerMultiplierX1 hL hn c).1 g) := by
  let e := (isPrimitiveRoot_stdPrimitiveRoot hn).zmodEquivRootsOfUnity.symm
  let χ : parabolicAddHomSubgroup (Gamma1 L) (ZMod n) :=
    ⟨e.toAddMonoidHom.comp (kummerMultiplierX1 hL hn c).1,
      fun γ α hα ↦ by simp [(kummerMultiplierX1 hL hn c).2 γ α hα]⟩
  have hdef : analyticKummerPicardEquiv hL hn c =
      (kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n)).symm χ := rfl
  have h2 := congrArg (fun ψ : parabolicAddHomSubgroup (Gamma1 L) (ZMod n) ↦ ψ.1 g)
    ((kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n)).apply_symm_apply χ)
  exact (congrArg (fun φ : LinearMap.ker (cuspOrbitBoundary ℤ (Gamma1 L)) →+ ZMod n ↦
    (kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod n) φ).1 g) hdef).trans h2

private lemma kummerMultiplierX1_tateModuleTransition {p L : ℕ} [hp : Fact p.Prime]
    (hL : 5 ≤ L) (n : ℕ)
    (c : TateModuleLevel p (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n + 1))
    (γ : ↥(Gamma1 L)) :
    ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))
        ((isPrimitiveRoot_stdPrimitiveRoot (Nat.one_le_pow (n + 1) p hp.out.pos)
            ).zmodEquivRootsOfUnity.symm
          ((kummerMultiplierX1 hL (Nat.one_le_pow (n + 1) p hp.out.pos) c).1 (Additive.ofMul γ))) =
      (isPrimitiveRoot_stdPrimitiveRoot (Nat.one_le_pow n p hp.out.pos)
          ).zmodEquivRootsOfUnity.symm
        ((kummerMultiplierX1 hL (Nat.one_le_pow n p hp.out.pos)
          (tateModuleTransition p _ n c)).1 (Additive.ofMul γ)) := by
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.out.ne_zero⟩
  have hn0 : p ^ n ≠ 0 := pow_ne_zero n hp.out.ne_zero
  have hn10 : p ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hp.out.ne_zero
  let hn := Nat.one_le_pow n p hp.out.pos
  let hn1 := Nat.one_le_pow (n + 1) p hp.out.pos
  refine (exists_unit_principal_eq_nsmul hL c).elim fun D hD ↦
    hD.elim fun H ⟨_, hcls, hH⟩ ↦ ?_
  have hcls' : (Place.orderSystem (isFunctionField_X1 hL)).divisorClass (p • D) =
      (tateModuleTransition p _ n c).1.1 :=
    (map_nsmul (Place.orderSystem (isFunctionField_X1 hL)).divisorClass p D).trans
      ((congrArg (p • ·) hcls).trans
        (congrArg Subtype.val (tateModuleTransition_apply p _ n c)).symm)
  have hH' : Divisor.principal (isFunctionField_X1 hL) H = p ^ n • (p • D) := by
    rw [← mul_nsmul, ← pow_succ']; exact hH
  have hrh := root_hypotheses_of_unit hL hH
  refine (exists_meromorphicNFOn_uhp_pow_eq hrh.1 hrh.2.1 hn10 hrh.2.2).elim
    fun G ⟨hG_nf, hG_nt, hG_pow⟩ ↦ ?_
  let G' : ℂ → ℂ := G ^ p
  have hG'_m : MeromorphicOn G' uhpOpen := hG_nf.meromorphicOn.pow p
  have hG'_nt : ∀ z ∈ uhpOpen, meromorphicOrderAt G' z ≠ ⊤ := fun z hz ↦ by
    rw [meromorphicOrderAt_pow (hG_nf.meromorphicOn z hz)]
    intro htop
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp (hG_nt z hz)
    rw [← hk, ← WithTop.coe_natCast, ← WithTop.coe_mul] at htop
    exact WithTop.coe_ne_top htop
  have hG'_pow : ∀ z ∈ uhpOpen, G' ^ (p ^ n) =ᶠ[𝓝[≠] z] pullbackUhp H.1 := fun z hz ↦ by
    filter_upwards [hG_pow z hz] with w hw
    change (G w ^ p) ^ p ^ n = pullbackUhp H.1 w
    rw [← pow_mul, ← pow_succ']
    exact hw
  let ζ := unitMultiplierOfRoot hn10 hG_nf.meromorphicOn hG_nt hG_pow
    (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz) γ
  let ζ' : rootsOfUnity (p ^ n) ℂ := ⟨(ζ : ℂˣ) ^ p, by
    rw [mem_rootsOfUnity, ← pow_mul, mul_comm, ← pow_succ]
    exact (mem_rootsOfUnity (p ^ (n + 1)) _).mp ζ.2⟩
  have hζ'_eq : unitMultiplierOfRoot hn0 hG'_m hG'_nt hG'_pow
      (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz) γ = ζ' := by
    refine unitMultiplierOfRoot_eq_of_eventuallyEq hn0 hG'_m hG'_nt hG'_pow
      (fun δ hδ _ hz ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz) γ fun z hz ↦ ?_
    have hsp := unitMultiplierOfRoot_spec hn10 hG_nf.meromorphicOn hG_nt hG_pow
      (fun δ hδ _ hz' ↦ pullbackUhp_comp_gamma1 H.1 ⟨δ, hδ⟩ hz') γ z hz
    filter_upwards [hsp] with w hw
    have hw' : G (sl2MobiusComplex γ.1 w) = ((ζ : ℂˣ) : ℂ) * G w := hw
    change G (sl2MobiusComplex γ.1 w) ^ p = (((ζ : ℂˣ) ^ p : ℂˣ) : ℂ) * G w ^ p
    rw [hw', mul_pow, Units.val_pow_eq_pow_val]
  have h1 := congrArg (fun χ : parabolicAddHomSubgroup (Gamma1 L) _ ↦ χ.1 (Additive.ofMul γ))
    (kummerMultiplierX1_apply_eq_of_unit hL hn1 c hcls hH)
  have h2 := congrArg (fun χ : parabolicAddHomSubgroup (Gamma1 L) _ ↦ χ.1 (Additive.ofMul γ))
    (kummerMultiplierX1_apply_eq_of_unit hL hn (tateModuleTransition p _ n c) hcls' hH')
  have h1' : (homToAddParabolic (kummerMultiplierOfUnit hL hn1 hH)).1 (Additive.ofMul γ) =
      (kummerMultiplierOfUnit hL hn1 hH).1 γ :=
    (homToAddParabolic_apply _ (Additive.ofMul γ)).trans
      (congrArg (kummerMultiplierOfUnit hL hn1 hH).1 (toMul_ofMul γ))
  have h2' : (homToAddParabolic (kummerMultiplierOfUnit hL hn hH')).1 (Additive.ofMul γ) =
      (kummerMultiplierOfUnit hL hn hH').1 γ :=
    (homToAddParabolic_apply _ (Additive.ofMul γ)).trans
      (congrArg (kummerMultiplierOfUnit hL hn hH').1 (toMul_ofMul γ))
  have hk1 := congrArg (fun φ : ↥(Gamma1 L) →* rootsOfUnity (p ^ (n + 1)) ℂ ↦ φ γ)
    (kummerMultiplierOfUnit_eq_of_root hL hn1 hH hG_nf.meromorphicOn hG_nt hG_pow)
  have hk2 := congrArg (fun φ : ↥(Gamma1 L) →* rootsOfUnity (p ^ n) ℂ ↦ φ γ)
    (kummerMultiplierOfUnit_eq_of_root hL hn hH' hG'_m hG'_nt hG'_pow)
  have hL_eq : (kummerMultiplierX1 hL hn1 c).1 (Additive.ofMul γ) = ζ :=
    h1.trans (h1'.trans hk1)
  have hR_eq : (kummerMultiplierX1 hL hn (tateModuleTransition p _ n c)).1
      (Additive.ofMul γ) = ζ' :=
    h2.trans (h2'.trans (hk2.trans hζ'_eq))
  exact (congrArg (fun ξ ↦ ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))
      ((isPrimitiveRoot_stdPrimitiveRoot hn1).zmodEquivRootsOfUnity.symm ξ)) hL_eq).trans
    ((zmodEquivRootsOfUnity_symm_pow hp.out n ζ).trans
      (congrArg (isPrimitiveRoot_stdPrimitiveRoot hn).zmodEquivRootsOfUnity.symm hR_eq.symm))

/-- **Transition Compatibility of `analyticKummerPicardEquiv`**:
intertwines `tateModuleTransition p _ n` (`p • ·`) with reduction
`ZMod (p ^ (n + 1)) →+ ZMod (p ^ n)`. -/
theorem analyticKummerPicardEquiv_tateModuleTransition {p L : ℕ} [hp : Fact p.Prime]
    (hL : 5 ≤ L) (n : ℕ)
    (c : TateModuleLevel p (Divisor.degreeClass (isFunctionField_X1 hL)).ker (n + 1)) :
    ((ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom).comp
        (analyticKummerPicardEquiv hL (Nat.one_le_pow (n + 1) p hp.out.pos) c) =
      analyticKummerPicardEquiv hL (Nat.one_le_pow n p hp.out.pos)
        (tateModuleTransition p _ n c) := by
  have _ : NeZero (p ^ n) := ⟨pow_ne_zero n hp.out.ne_zero⟩
  have _ : NeZero (p ^ (n + 1)) := ⟨pow_ne_zero (n + 1) hp.out.ne_zero⟩
  let hn := Nat.one_le_pow n p hp.out.pos
  let hn1 := Nat.one_le_pow (n + 1) p hp.out.pos
  apply (kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod (p ^ n))).injective
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro g
  let γ : ↥(Gamma1 L) := Additive.toMul g
  have hlhs : (kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod (p ^ n))
      (((ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom).comp
        (analyticKummerPicardEquiv hL hn1 c))).1 g =
      ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))
        ((kerCuspOrbitBoundaryHomEquiv (Gamma1 L) (ZMod (p ^ (n + 1)))
          (analyticKummerPicardEquiv hL hn1 c)).1 g) :=
    (kerCuspOrbitBoundaryHomEquiv_apply_manin (Gamma1 L)
      (((ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom).comp
        (analyticKummerPicardEquiv hL hn1 c)) g).trans
      (congrArg (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)))
        (kerCuspOrbitBoundaryHomEquiv_apply_manin (Gamma1 L)
          (analyticKummerPicardEquiv hL hn1 c) g).symm)
  exact hlhs.trans ((congrArg (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)))
    (analyticKummerPicardEquiv_eval_manin hL hn1 c g)).trans
    ((kummerMultiplierX1_tateModuleTransition hL n c γ).trans
      (analyticKummerPicardEquiv_eval_manin hL hn (tateModuleTransition p _ n c) g).symm))

end AnalyticKummerTransition

/-! ### Section 4: Polymorphic `ℤ_[p]`- and `ℚ_[p]`-Dual Inverse-Limit Equivalences -/

section PadicDualModules

/-- Transition map `(M →+ ZMod (p^(n+1))) →+ (M →+ ZMod (p^n))` by reduction mod `p^n`. -/
def dualZModTransition (p : ℕ) (M : Type*) [AddCommGroup M] (n : ℕ) :
    (M →+ ZMod (p ^ (n + 1))) →+ (M →+ ZMod (p ^ n)) where
  toFun φ := (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom.comp φ
  map_zero' := by ext x; simp
  map_add' _ _ := by
    ext x
    exact map_add (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))) _ _

/-- `p ^ n` kills `M →+ ZMod (p ^ n)`. -/
theorem dualZMod_nsmul_eq_zero (p : ℕ) (M : Type*) [AddCommGroup M] (n : ℕ)
    (φ : M →+ ZMod (p ^ n)) : (p ^ n) • φ = 0 := by
  ext x
  simp only [AddMonoidHom.smul_apply, AddMonoidHom.zero_apply, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul]

/-- **Polymorphic Inverse-Limit Dual Equivalence**:
`varprojlim_n (M →+ ZMod (p^n)) ≃ₗ[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p])`. -/
def zpInvLimitHomZModEquivHomPadicInt (p : ℕ) [hp : Fact p.Prime] (M : Type*)
    [AddCommGroup M] :
    let _ := zpInvLimitSMul (p := p) (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M)
      (dualZMod_nsmul_eq_zero p M)
    let _ := zpInvLimitModule (p := p) (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M)
      (dualZMod_nsmul_eq_zero p M)
    zpInvLimitSubgroup (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M) ≃ₗ[ℤ_[p]]
      (M →ₗ[ℤ] ℤ_[p]) := by
  let _ := zpInvLimitSMul (p := p) (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M)
    (dualZMod_nsmul_eq_zero p M)
  let _ := zpInvLimitModule (p := p) (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M)
    (dualZMod_nsmul_eq_zero p M)
  have hdvd : ∀ (y : zpInvLimitSubgroup (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M))
      (x : M) (i : ℕ),
      (p : ℤ) ^ i ∣ ((y.1 (i + 1) x).val : ℤ) - ((y.1 i x).val : ℤ) := fun y x i ↦ by
    rw [← Int.natCast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_natCast,
      Int.cast_natCast, ZMod.natCast_zmod_val]
    have hci : ZMod.castHom (pow_dvd_pow p i.le_succ) (ZMod (p ^ i)) (y.1 (i + 1) x) = y.1 i x :=
      DFunLike.congr_fun (y.2 i) x
    have hval : ((y.1 (i + 1) x).val : ZMod (p ^ i)) =
        ZMod.castHom (pow_dvd_pow p i.le_succ) (ZMod (p ^ i)) (y.1 (i + 1) x) := by
      have h := congrArg (ZMod.castHom (pow_dvd_pow p i.le_succ) (ZMod (p ^ i)))
        (ZMod.natCast_zmod_val (y.1 (i + 1) x))
      simpa only [map_natCast] using h
    rw [hval, hci, sub_self]
  let valOf : zpInvLimitSubgroup (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M) → M → ℤ_[p] :=
    fun y x ↦ PadicInt.ofIntSeq (fun n ↦ ((y.1 n x).val : ℤ))
      (PadicInt.isCauSeq_padicNorm_of_pow_dvd_sub _ p (hdvd y x))
  have hvalOf_spec : ∀ y x n, PadicInt.toZModPow n (valOf y x) = y.1 n x := fun y x n ↦ by
    dsimp only [valOf]
    rw [PadicInt.toZModPow_ofIntSeq_of_pow_dvd_sub _ p (hdvd y x) n, Int.cast_natCast,
      ZMod.natCast_zmod_val]
  let toFun : zpInvLimitSubgroup (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M) →
      (M →ₗ[ℤ] ℤ_[p]) := fun y ↦
    { toFun := valOf y
      map_add' := fun x₁ x₂ ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        rw [map_add, hvalOf_spec, hvalOf_spec, hvalOf_spec, map_add]
      map_smul' := fun k x ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        rw [RingHom.id_apply, zsmul_eq_mul, map_mul, map_intCast, hvalOf_spec, hvalOf_spec,
          map_zsmul, zsmul_eq_mul] }
  let invFun : (M →ₗ[ℤ] ℤ_[p]) →
      zpInvLimitSubgroup (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M) := fun ψ ↦
    ⟨fun n ↦ (PadicInt.toZModPow n).toAddMonoidHom.comp ψ.toAddMonoidHom, fun n ↦ by
      ext x
      change ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))
        (PadicInt.toZModPow (n + 1) (ψ x)) = PadicInt.toZModPow n (ψ x)
      exact PadicInt.cast_toZModPow n (n + 1) n.le_succ (ψ x)⟩
  refine
    { toFun := toFun
      invFun := invFun
      map_add' := fun y₁ y₂ ↦ LinearMap.ext fun x ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        change PadicInt.toZModPow n (valOf (y₁ + y₂) x) =
          PadicInt.toZModPow n (valOf y₁ x + valOf y₂ x)
        rw [map_add, hvalOf_spec, hvalOf_spec, hvalOf_spec]; rfl
      map_smul' := fun r y ↦ LinearMap.ext fun x ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        change PadicInt.toZModPow n (valOf (r • y) x) =
          PadicInt.toZModPow n (r * valOf y x)
        rw [map_mul, hvalOf_spec, hvalOf_spec]
        change ((PadicInt.toZModPow n r).val • y.1 n) x = PadicInt.toZModPow n r * y.1 n x
        rw [AddMonoidHom.smul_apply, nsmul_eq_mul, ZMod.natCast_zmod_val]
      left_inv := fun y ↦ Subtype.ext <| funext fun n ↦ AddMonoidHom.ext fun x ↦ by
        change PadicInt.toZModPow n (valOf y x) = y.1 n x
        exact hvalOf_spec y x n
      right_inv := fun ψ ↦ LinearMap.ext fun x ↦ PadicInt.ext_of_toZModPow.mp fun n ↦ by
        change PadicInt.toZModPow n (valOf (invFun ψ) x) = PadicInt.toZModPow n (ψ x)
        rw [hvalOf_spec]; rfl }

theorem zpInvLimitHomZModEquivHomPadicInt_toZModPow (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M]
    (y : zpInvLimitSubgroup (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M))
    (n : ℕ) (x : M) :
    PadicInt.toZModPow n (zpInvLimitHomZModEquivHomPadicInt p M y x) = y.1 n x := by
  have h := congrArg (fun z : zpInvLimitSubgroup (fun n ↦ M →+ ZMod (p ^ n))
    (dualZModTransition p M) ↦ z.1 n x) ((zpInvLimitHomZModEquivHomPadicInt p M).symm_apply_apply y)
  exact h

/-- Precomposition endomorphism `φ ↦ φ ∘ₗ T` on `M →ₗ[ℤ] R` as an `R`-linear endomorphism. -/
@[expose]
def dualPrecompLinearMap {M R : Type*} [AddCommGroup M] [CommRing R]
    (T : Module.End ℤ M) : Module.End R (M →ₗ[ℤ] R) where
  toFun φ := φ ∘ₗ T
  map_add' _ _ := LinearMap.ext fun _ ↦ rfl
  map_smul' _ _ := LinearMap.ext fun _ ↦ rfl

private def padicTensorHomIntToHomPadic (p : ℕ) [Fact p.Prime] (M : Type*) [AddCommGroup M] :
    ℚ_[p] ⊗[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p]) →ₗ[ℚ_[p]] (M →ₗ[ℤ] ℚ_[p]) :=
  TensorProduct.AlgebraTensorModule.lift <|
    { toFun := fun q ↦
        { toFun := fun φ ↦
            { toFun := fun x ↦ q * (φ x : ℚ_[p])
              map_add' := fun x₁ x₂ ↦ by rw [map_add, PadicInt.coe_add, mul_add]
              map_smul' := fun k x ↦ by
                rw [RingHom.id_apply, map_zsmul, zsmul_eq_mul, zsmul_eq_mul,
                  PadicInt.coe_mul, PadicInt.coe_intCast]; ring }
          map_add' := fun φ₁ φ₂ ↦ LinearMap.ext fun x ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
              PadicInt.coe_add, mul_add]
          map_smul' := fun r φ ↦ LinearMap.ext fun x ↦ by
            simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
              smul_eq_mul, PadicInt.coe_mul, Algebra.smul_def]
            change q * ((r : ℚ_[p]) * (φ x : ℚ_[p])) = (r : ℚ_[p]) * (q * (φ x : ℚ_[p]))
            ring }
      map_add' := fun q₁ q₂ ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, add_mul]
      map_smul' := fun c q ↦ LinearMap.ext fun φ ↦ LinearMap.ext fun x ↦ by
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_assoc] }

/-- **Polymorphic Scalar Extension of Duals for Finitely Generated `ℤ`-Modules**:
for any finitely generated `ℤ`-module `M`,
`ℚ_[p] ⊗[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p]) ≃ₗ[ℚ_[p]] (M →ₗ[ℤ] ℚ_[p])`. -/
def padicTensorHomIntEquivHomPadic (p : ℕ) [Fact p.Prime] (M : Type*)
    [AddCommGroup M] [Module.Finite ℤ M] :
    ℚ_[p] ⊗[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p]) ≃ₗ[ℚ_[p]] (M →ₗ[ℤ] ℚ_[p]) := by
  classical
  let toLin := padicTensorHomIntToHomPadic p M
  let Q := M ⧸ Submodule.torsion ℤ M
  have _ : Module.Finite ℤ Q := Module.Finite.quotient ℤ (Submodule.torsion ℤ M)
  have _ : Module.Free ℤ Q := Module.free_of_finite_type_torsion_free'
  let ι := Module.Free.ChooseBasisIndex ℤ Q
  let _ : Fintype ι := Module.Free.ChooseBasisIndex.fintype ℤ Q
  let b : Module.Basis ι ℤ Q := Module.Free.chooseBasis ℤ Q
  let mkQ : M →ₗ[ℤ] Q := Submodule.mkQ (Submodule.torsion ℤ M)
  let eInt : ι → (M →ₗ[ℤ] ℤ_[p]) := fun i ↦
    ((Int.castRingHom ℤ_[p]).toIntAlgHom.toLinearMap).comp ((b.coord i).comp mkQ)
  have hkill_tor : ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] (ψ : M →ₗ[ℤ] R),
      Submodule.torsion ℤ M ≤ LinearMap.ker ψ := fun ψ x hx ↦ by
    obtain ⟨⟨k, hk⟩, hkx⟩ := hx
    have hkx' : k • x = 0 := hkx
    have h0 : (k : ℤ) * ψ x = 0 := by
      rw [← zsmul_eq_mul, ← map_zsmul, hkx', map_zero]
    exact (mul_eq_zero.mp h0).resolve_left (Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero hk))
  let invFun : (M →ₗ[ℤ] ℚ_[p]) → ℚ_[p] ⊗[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p]) := fun ψ ↦
    let ψQ : Q →ₗ[ℤ] ℚ_[p] := Submodule.liftQ (Submodule.torsion ℤ M) ψ (hkill_tor ψ)
    ∑ i : ι, ψQ (b i) ⊗ₜ[ℤ_[p]] eInt i
  let invLin : (M →ₗ[ℤ] ℚ_[p]) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p])) :=
    { toFun := invFun
      map_add' := fun ψ₁ ψ₂ ↦ by
        dsimp only [invFun]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← TensorProduct.add_tmul]
        congr 1
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (Submodule.torsion ℤ M) (b i)
        rw [← hx, Submodule.mkQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
          Submodule.liftQ_apply, LinearMap.add_apply]
      map_smul' := fun c ψ ↦ by
        dsimp only [invFun]
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul]
        congr 1
        obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (Submodule.torsion ℤ M) (b i)
        rw [← hx, Submodule.mkQ_apply, Submodule.liftQ_apply, Submodule.liftQ_apply,
          LinearMap.smul_apply, smul_eq_mul] }
  refine LinearEquiv.ofLinearMap toLin invLin ?_ ?_
  · refine LinearMap.ext fun ψ ↦ LinearMap.ext fun x ↦ ?_
    let ψQ : Q →ₗ[ℤ] ℚ_[p] := Submodule.liftQ (Submodule.torsion ℤ M) ψ (hkill_tor ψ)
    change toLin (∑ i : ι, ψQ (b i) ⊗ₜ[ℤ_[p]] eInt i) x = ψ x
    rw [map_sum, LinearMap.sum_apply]
    have hterm (i : ι) :
        toLin (ψQ (b i) ⊗ₜ[ℤ_[p]] eInt i) x = ψQ (b i) * ((b.repr (mkQ x) i : ℤ) : ℚ_[p]) := by
      change ψQ (b i) * ((eInt i x : ℤ_[p]) : ℚ_[p]) = _
      simp only [eInt, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        RingHom.toIntAlgHom_apply, Int.coe_castRingHom, PadicInt.coe_intCast,
        Module.Basis.coord_apply]
    simp_rw [hterm]
    have hψx : ψ x = ψQ (mkQ x) := (Submodule.liftQ_apply _ _ _).symm
    rw [hψx]
    conv_rhs => rw [← b.sum_repr (mkQ x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_zsmul, zsmul_eq_mul, mul_comm]
  · refine TensorProduct.AlgebraTensorModule.ext fun q φ ↦ ?_
    let φQ : Q →ₗ[ℤ] ℤ_[p] := Submodule.liftQ (Submodule.torsion ℤ M) φ (hkill_tor φ)
    let ψ := toLin (q ⊗ₜ[ℤ_[p]] φ)
    let ψQ : Q →ₗ[ℤ] ℚ_[p] := Submodule.liftQ (Submodule.torsion ℤ M) ψ (hkill_tor ψ)
    have hψQ_eq : ∀ i : ι, ψQ (b i) = q * (φQ (b i) : ℚ_[p]) := fun i ↦ by
      obtain ⟨x, hx⟩ := Submodule.mkQ_surjective (Submodule.torsion ℤ M) (b i)
      have hψx : ψQ (Submodule.Quotient.mk x) = ψ x := Submodule.liftQ_apply _ _ _
      have hφx : φQ (Submodule.Quotient.mk x) = φ x := Submodule.liftQ_apply _ _ _
      rw [← hx, Submodule.mkQ_apply, hψx, hφx]
      rfl
    change ∑ i : ι, ψQ (b i) ⊗ₜ[ℤ_[p]] eInt i = q ⊗ₜ[ℤ_[p]] φ
    have hterm (i : ι) : ψQ (b i) ⊗ₜ[ℤ_[p]] eInt i = q ⊗ₜ[ℤ_[p]] (φQ (b i) • eInt i) := by
      rw [hψQ_eq i, show q * (φQ (b i) : ℚ_[p]) = φQ (b i) • q by
        rw [Algebra.smul_def, mul_comm]; rfl, TensorProduct.smul_tmul]
    simp_rw [hterm, ← TensorProduct.tmul_sum]
    congr 1
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.sum_apply]
    have hφx : φ x = φQ (mkQ x) := (Submodule.liftQ_apply _ _ _).symm
    rw [hφx]
    conv_rhs => rw [← b.sum_repr (mkQ x), map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change φQ (b i) * ((b.coord i (mkQ x) : ℤ) : ℤ_[p]) = φQ (b.repr (mkQ x) i • b i)
    rw [map_zsmul, zsmul_eq_mul, Module.Basis.coord_apply, mul_comm]

@[simp]
theorem padicTensorHomIntEquivHomPadic_tmul (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module.Finite ℤ M] (q : ℚ_[p]) (φ : M →ₗ[ℤ] ℤ_[p]) (x : M) :
    padicTensorHomIntEquivHomPadic p M (q ⊗ₜ[ℤ_[p]] φ) x = q * (φ x : ℚ_[p]) := by
  dsimp only [padicTensorHomIntEquivHomPadic]
  rfl

theorem padicTensorHomIntEquivHomPadic_precomp (p : ℕ) [Fact p.Prime] {M : Type*}
    [AddCommGroup M] [Module.Finite ℤ M] (T : Module.End ℤ M)
    (v : ℚ_[p] ⊗[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p])) :
    padicTensorHomIntEquivHomPadic p M
        ((dualPrecompLinearMap (R := ℤ_[p]) T).baseChange ℚ_[p] v) =
      dualPrecompLinearMap (R := ℚ_[p]) T (padicTensorHomIntEquivHomPadic p M v) := by
  induction v using TensorProduct.inductionOn with
  | tmul q φ =>
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearMap.baseChange_tmul, padicTensorHomIntEquivHomPadic_tmul]
    change q * (φ (T x) : ℚ_[p]) = padicTensorHomIntEquivHomPadic p M (q ⊗ₜ[ℤ_[p]] φ) (T x)
    rw [padicTensorHomIntEquivHomPadic_tmul]
  | add v₁ v₂ h₁ h₂ => rw [map_add, map_add, map_add, map_add, h₁, h₂]

end PadicDualModules

/-! ### Section 5: Assembled `T_p` and `V_p` Identifications on `xOneFiber` -/

section XOneFiberTateDualSymbols

private def tateEquivHomPadicIntOfLevelEquivs (p : ℕ) [Fact p.Prime]
    (A M : Type*) [AddCommGroup A] [AddCommGroup M]
    (eLevel : ∀ n : ℕ, (M →+ ZMod (p ^ n)) ≃+ TateModuleLevel p A n)
    (htrans : ∀ (n : ℕ) (φ : M →+ ZMod (p ^ (n + 1))),
      eLevel n (dualZModTransition p M n φ) = tateModuleTransition p A n (eLevel (n + 1) φ)) :
    TateModule p A ≃ₗ[ℤ_[p]] (M →ₗ[ℤ] ℤ_[p]) :=
  let _ := zpInvLimitSMul (p := p) (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M)
    (dualZMod_nsmul_eq_zero p M)
  let _ := zpInvLimitModule (p := p) (fun n ↦ M →+ ZMod (p ^ n)) (dualZModTransition p M)
    (dualZMod_nsmul_eq_zero p M)
  (zpInvLimitEquivTateModule (p := p) (fun n ↦ M →+ ZMod (p ^ n))
    (dualZModTransition p M) (dualZMod_nsmul_eq_zero p M) eLevel htrans).symm.trans
    (zpInvLimitHomZModEquivHomPadicInt p M)

private lemma tateEquivHomPadicIntOfLevelEquivs_toZModPow (p : ℕ) [Fact p.Prime]
    {A M : Type*} [AddCommGroup A] [AddCommGroup M]
    (eLevel : ∀ n : ℕ, (M →+ ZMod (p ^ n)) ≃+ TateModuleLevel p A n)
    (htrans : ∀ (n : ℕ) (φ : M →+ ZMod (p ^ (n + 1))),
      eLevel n (dualZModTransition p M n φ) = tateModuleTransition p A n (eLevel (n + 1) φ))
    (t : TateModule p A) (n : ℕ) (x : M) :
    PadicInt.toZModPow n (tateEquivHomPadicIntOfLevelEquivs p A M eLevel htrans t x) =
      (eLevel n).symm (TateModule.proj n t) x := by
  let _ := zpInvLimitSMul (p := p) (fun k ↦ M →+ ZMod (p ^ k)) (dualZModTransition p M)
    (dualZMod_nsmul_eq_zero p M)
  let _ := zpInvLimitModule (p := p) (fun k ↦ M →+ ZMod (p ^ k)) (dualZModTransition p M)
    (dualZMod_nsmul_eq_zero p M)
  dsimp only [tateEquivHomPadicIntOfLevelEquivs, LinearEquiv.trans_apply]
  rw [zpInvLimitHomZModEquivHomPadicInt_toZModPow]
  let eInv := zpInvLimitEquivTateModule (p := p) (fun k ↦ M →+ ZMod (p ^ k))
    (dualZModTransition p M) (dualZMod_nsmul_eq_zero p M) eLevel htrans
  have hpj := proj_zpInvLimitEquivTateModule (p := p) (fun k ↦ M →+ ZMod (p ^ k))
    (dualZModTransition p M) (dualZMod_nsmul_eq_zero p M) eLevel htrans (eInv.symm t) n
  rw [eInv.apply_symm_apply] at hpj
  have h1 : (eLevel n).symm (TateModule.proj n t) = (eInv.symm t).1 n := by
    rw [hpj]; exact (eLevel n).symm_apply_apply _
  exact (DFunLike.congr_fun h1 x).symm


end XOneFiberTateDualSymbols

end PaperLib.NumberTheory.EulerSystems.Kato.FunctionFieldX1FiberBridge
