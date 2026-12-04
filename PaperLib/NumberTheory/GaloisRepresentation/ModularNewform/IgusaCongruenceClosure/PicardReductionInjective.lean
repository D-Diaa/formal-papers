/-
Copyright (c) 2026 Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Frobenius
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.EichlerShimuraCongruence
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularInertiaTriviality
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.ModularJLine
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.RationalBaseModel
public import TauCeti.NumberTheory.LocalField.Padic

import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.Cohomology.BaseChange
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.Finite
import TauCeti.AlgebraicGeometry.Scheme.Place.Proper
import TauCeti.AlgebraicGeometry.WeilDivisor.Basic
import TauCeti.AlgebraicGeometry.WeilDivisor.Scheme.SerreDuality
import TauCeti.FieldTheory.FunctionField.ConstantField
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import TauCeti.FieldTheory.FunctionField.Place.Extension.PurelyInseparable
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv
/-!
# Good-Reduction Picard Torsion Injectivity, Relative Frobenius, and Moving Lemma on `X₁(L)`
Base-change fraction-field isomorphisms, arithmetic Frobenius specialization, direct residue-fiber
relative Frobenius (`y1RelFrobAlgHom`, `y1VerPicEnd`, `y1FrobPicEnd`), prime-to-`ℓ` torsion
injectivity and inertia triviality, universal diamond automorphisms, and Riemann–Roch moving lemma
on `X₁(L)` for `ℓ ∤ L`, under standard Lean axioms. Refs: Shimura (1971, MR314766), Katz–Mazur
(1985, MR772569), Stichtenoth (2009, MR2464941).
-/
public section
open scoped IntermediateField NumberField TensorProduct AlgebraicGeometry Polynomial
open scoped CategoryTheory.MonoidalCategory ValuativeRel
open scoped PaperLib.GaloisRepresentation.ModularNewform.ModularDivisorReduction
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme IsLocalRing NumberField
open TauCeti TauCeti.AlgebraicGeometry
open PaperLib.GaloisRepresentation.ModularNewform
open AlgebraicPicardDescent CastelnuovoCorrespondence CorrSpanFunctoriality EichlerShimuraCongruence
  HeckeCorrRepresentation ModularCurveAffine ModularCurveModel ModularCurvePicard
  ModularCurveReduction ModularDivisorDescent ModularDivisorReduction ModularFiberIntegrality
  ModularInertiaTriviality ModularInfinitySmooth ModularPicardReduction ModularProperModel
  RationalBaseModel SpanDivisorAction
namespace PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
/-! ### 1. Base-Change Fraction-Field Isomorphisms -/
section BaseChangeEquivs
attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower
private lemma tensor_eq_list_sum {R M N : Type*} [CommSemiring R] [AddCommMonoid M]
    [AddCommMonoid N] [Module R M] [Module R N] (t : M ⊗[R] N) :
    ∃ l : List (M × N), t = (l.map fun x ↦ x.1 ⊗ₜ[R] x.2).sum := by
  induction t using TensorProduct.inductionOn with
  | tmul m n => exact ⟨[(m, n)], by simp⟩
  | add _ _ hx hy => rcases hx with ⟨lx, rfl⟩; rcases hy with ⟨ly, rfl⟩; exact ⟨lx ++ ly, by simp⟩
private noncomputable def tensorRightFractionRingEquivAux {k K A B FA FB : Type*} [Field k]
    [Field K] [Algebra k K] [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B]
    [Algebra K B] [Field FA] [Algebra A FA] [IsFractionRing A FA] [Algebra k FA]
    [IsScalarTower k A FA] [Field FB] [Algebra B FB] [IsFractionRing B FB] [Algebra K FB]
    [IsScalarTower K B FB] [IsDomain (FA ⊗[k] K)] (e : K ⊗[k] A ≃ₐ[K] B) :
    { eqv : FractionRing (FA ⊗[k] K) ≃ₐ[K] FB //
      ∀ (a : A) (c : K),
        eqv (algebraMap (FA ⊗[k] K) (FractionRing (FA ⊗[k] K)) (algebraMap A FA a ⊗ₜ[k] c)) =
          algebraMap B FB (e (c ⊗ₜ[k] a)) } := by
  let _ : Algebra k B := ((algebraMap K B).comp (algebraMap k K)).toAlgebra
  have _ : IsScalarTower k K B := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra k FB := ((algebraMap K FB).comp (algebraMap k K)).toAlgebra
  have _ : IsScalarTower k K FB := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have _ : IsScalarTower k B FB := IsScalarTower.of_algebraMap_eq fun r ↦
    (IsScalarTower.algebraMap_apply K B FB (algebraMap k K r))
  have hπex := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap k K)
    (LinearMap.ker_eq_bot.mpr (algebraMap k K).injective)
  let π := hπex.choose; have hπ := hπex.choose_spec
  have hπ1 : π 1 = 1 := by simpa [Algebra.linearMap_apply] using LinearMap.congr_fun hπ 1
  let incA : A →ₐ[k] B :=
    (e.restrictScalars k).toAlgHom.comp (Algebra.TensorProduct.includeRight (R := k) (A := K))
  have hincAB_inj : Function.Injective ((algebraMap B FB).comp incA.toRingHom) :=
    (IsFractionRing.injective B FB).comp <| e.injective.comp fun _ _ h ↦ by
      simpa [LinearMap.rTensor_tmul, TensorProduct.lid_tmul, hπ1] using
        congrArg (fun z ↦ TensorProduct.lid k A (LinearMap.rTensor A π z)) h
  let ιA : FA →ₐ[k] FB :=
    { IsFractionRing.lift hincAB_inj with
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply k A FA]; change IsFractionRing.lift hincAB_inj _ = _
        rw [IsFractionRing.lift_algebraMap]; change algebraMap B FB (incA (algebraMap k A c)) = _
        rw [incA.commutes, ← IsScalarTower.algebraMap_apply k B FB] }
  let ψT : FA ⊗[k] K →ₐ[k] FB :=
    Algebra.TensorProduct.lift ιA (IsScalarTower.toAlgHom k K FB) (fun _ _ ↦ mul_comm _ _)
  have hψT_tmul (a : A) (c : K) : ψT (algebraMap A FA a ⊗ₜ[k] c) =
      algebraMap B FB (e (c ⊗ₜ[k] a)) := by
    change IsFractionRing.lift hincAB_inj (algebraMap A FA a) * algebraMap K FB c = _
    rw [IsFractionRing.lift_algebraMap]; change algebraMap B FB (e ((1 : K) ⊗ₜ[k] a)) * _ = _
    rw [IsScalarTower.algebraMap_apply K B FB, ← map_mul, ← e.commutes c, ← map_mul]
    change algebraMap B FB (e ((1 ⊗ₜ[k] a) * (c ⊗ₜ[k] 1))) = _; simp
  have hψT_inj : Function.Injective ψT := (injective_iff_map_eq_zero ψT).mpr fun t ht ↦ by
    obtain ⟨l, ht_eq⟩ := tensor_eq_list_sum t
    have hden (x : FA × K) : ∃ (a : A) (s : nonZeroDivisors A), x.1 * algebraMap A FA s.1 =
        algebraMap A FA a :=
      let ⟨⟨a, s⟩, h⟩ := IsLocalization.surj (nonZeroDivisors A) x.1; ⟨a, s, h⟩
    choose a s hs using hden; let S : nonZeroDivisors A := (l.map s).prod
    have hfS : ∀ x ∈ l, ∃ b : A, x.1 * algebraMap A FA S.1 = algebraMap A FA b := fun x hx ↦ by
      obtain ⟨(r : nonZeroDivisors A), hr⟩ := List.dvd_prod (l := l.map s) (List.mem_map_of_mem hx)
      exact ⟨a x * r.1, by
        rw [show (S : A) = (s x).1 * r.1 from congrArg Subtype.val hr, map_mul, ← mul_assoc, hs x,
          ← map_mul]⟩
    have hlist : ∀ m : List (FA × K),
        (∀ x ∈ m, ∃ b : A, x.1 * algebraMap A FA S.1 = algebraMap A FA b) →
        ∃ u : K ⊗[k] A,
          (m.map fun x ↦ x.1 ⊗ₜ[k] x.2).sum * (algebraMap A FA S.1 ⊗ₜ[k] (1 : K)) =
            Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A FA)
              (AlgHom.id k K) (Algebra.TensorProduct.comm k K A u) ∧
          ψT ((m.map fun x ↦ x.1 ⊗ₜ[k] x.2).sum * (algebraMap A FA S.1 ⊗ₜ[k] (1 : K))) =
            algebraMap B FB (e u) := fun m hm ↦ by
      induction m with
      | nil => exact ⟨0, by simp, by simp⟩
      | cons x m' ih =>
        obtain ⟨b, hb⟩ := hm x List.mem_cons_self
        obtain ⟨u', hu1, hu2⟩ := ih fun y hy ↦ hm y (List.mem_cons_of_mem x hy)
        exact ⟨x.2 ⊗ₜ[k] b + u',
          by simp only [List.map_cons, List.sum_cons, add_mul, map_add, hu1]; congr 1
             rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hb]; rfl,
          by simp only [List.map_cons, List.sum_cons, add_mul, map_add, hu2]; congr 1
             rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, hb, hψT_tmul]⟩
    obtain ⟨u, hu1, hu2⟩ := ht_eq ▸ hlist l hfS
    have heu : e u = 0 :=
      IsFractionRing.injective B FB (by rw [map_zero, ← hu2, map_mul, ht, zero_mul])
    have htS0 : t * (algebraMap A FA S.1 ⊗ₜ[k] (1 : K)) = 0 := by
      rw [hu1, e.injective (heu.trans (map_zero e).symm), map_zero, map_zero]
    exact (mul_eq_zero.mp htS0).resolve_right fun hS0 ↦
      nonZeroDivisors.ne_zero S.2 <| IsFractionRing.injective A FA <| by
        have h1 := congrArg (fun z ↦ TensorProduct.rid k FA (LinearMap.lTensor FA π z)) hS0
        simp [LinearMap.lTensor_tmul, TensorProduct.rid_tmul, hπ1] at h1
  let ψ : FractionRing (FA ⊗[k] K) →ₐ[K] FB :=
    { IsFractionRing.lift hψT_inj with
      commutes' := fun c ↦ by
        rw [IsScalarTower.algebraMap_apply K (FA ⊗[k] K)]
        change IsFractionRing.lift hψT_inj (algebraMap _ _ ((1 : FA) ⊗ₜ[k] c)) = _
        rw [IsFractionRing.lift_algebraMap]; change ιA 1 * algebraMap K FB c = _
        rw [map_one, one_mul] }
  have hψ_tmul (a : A) (c : K) : ψ (algebraMap _ _ (algebraMap A FA a ⊗ₜ[k] c)) =
      algebraMap B FB (e (c ⊗ₜ[k] a)) := by
    change IsFractionRing.lift hψT_inj (algebraMap _ _ _) = _
    rw [IsFractionRing.lift_algebraMap]; exact hψT_tmul a c
  have hψ_surj : Function.Surjective ψ := fun y ↦ by
    obtain ⟨⟨b₁, s₁⟩, hb₁⟩ := IsLocalization.surj (nonZeroDivisors B) y
    have hmem (x : B) : algebraMap B FB x ∈ Set.range ψ := by
      obtain ⟨t, rfl⟩ := e.surjective x
      induction t using TensorProduct.inductionOn with
      | tmul c a => exact ⟨algebraMap (FA ⊗[k] K) _ (algebraMap A FA a ⊗ₜ[k] c), hψ_tmul a c⟩
      | add _ _ h₁ h₂ => rcases h₁ with ⟨z₁, hz₁⟩; rcases h₂ with ⟨z₂, hz₂⟩; exact ⟨z₁ + z₂, by
          rw [map_add, hz₁, hz₂, map_add, map_add]⟩
    obtain ⟨z₁, hz₁⟩ := hmem b₁; obtain ⟨w₁, hw₁⟩ := hmem s₁.1
    have hw0 : algebraMap B FB s₁.1 ≠ 0 := fun h0 ↦
      nonZeroDivisors.ne_zero s₁.2 (IsFractionRing.injective B FB (h0.trans (map_zero _).symm))
    exact ⟨z₁ / w₁, by rw [map_div₀, hz₁, hw₁, div_eq_iff hw0, hb₁]⟩
  exact ⟨AlgEquiv.ofBijective ψ ⟨ψ.injective, hψ_surj⟩, hψ_tmul⟩
/-- Canonical `K`-algebra isomorphism `FractionRing (FA ⊗[k] K) ≃ₐ[K] FB` induced by a base-change
isomorphism `e : K ⊗[k] A ≃ₐ[K] B` between integral domains with fraction fields `FA` and `FB`. -/
noncomputable def tensorRightFractionRingEquiv {k K A B FA FB : Type*} [Field k] [Field K]
    [Algebra k K] [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra K B]
    [Field FA] [Algebra A FA] [IsFractionRing A FA] [Algebra k FA] [IsScalarTower k A FA]
    [Field FB] [Algebra B FB] [IsFractionRing B FB] [Algebra K FB] [IsScalarTower K B FB]
    [IsDomain (FA ⊗[k] K)] (e : K ⊗[k] A ≃ₐ[K] B) : FractionRing (FA ⊗[k] K) ≃ₐ[K] FB :=
  (tensorRightFractionRingEquivAux (FA := FA) (FB := FB) e).1
/-- Evaluation of `tensorRightFractionRingEquiv` on pure tensors `a ⊗ₜ c`. -/
@[simp]
theorem tensorRightFractionRingEquiv_algebraMap_tmul {k K A B FA FB : Type*} [Field k] [Field K]
    [Algebra k K] [CommRing A] [IsDomain A] [Algebra k A] [CommRing B] [IsDomain B] [Algebra K B]
    [Field FA] [Algebra A FA] [IsFractionRing A FA] [Algebra k FA] [IsScalarTower k A FA]
    [Field FB] [Algebra B FB] [IsFractionRing B FB] [Algebra K FB] [IsScalarTower K B FB]
    [IsDomain (FA ⊗[k] K)] (e : K ⊗[k] A ≃ₐ[K] B) (a : A) (c : K) :
    tensorRightFractionRingEquiv (FA := FA) (FB := FB) e
        (algebraMap (FA ⊗[k] K) (FractionRing (FA ⊗[k] K)) (algebraMap A FA a ⊗ₜ[k] c)) =
      algebraMap B FB (e (c ⊗ₜ[k] a)) :=
  (tensorRightFractionRingEquivAux (FA := FA) (FB := FB) e).2 a c
/-- Integrality of `Y1CoordRing (AlgebraicClosure ℚ) L` for every level `L ≥ 4`. -/
theorem isDomain_y1CoordRing_algClosure (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) :=
  let _ := isDomain_y1CoordRing_rat L h4
  isDomain_y1CoordRing_of_charZero L h4 (AlgebraicClosure ℚ)
/-- Canonical `AlgebraicClosure ℚ`-algebra isomorphism identifying
`FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ)` with
`ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L` for every level `L ≥ 5`. -/
noncomputable def y1RatTensorAlgClosureEquiv (L : ℕ) [NeZero L] (hL : 5 ≤ L) :
    let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L (by omega)
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    FractionRing (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) ≃ₐ[AlgebraicClosure ℚ]
      ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L :=
  let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L (by omega)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  tensorRightFractionRingEquiv (y1CoordRingBaseChangeEquiv ℚ (AlgebraicClosure ℚ) L (by omega)
    (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))))
/-- Evaluation of `y1RatTensorAlgClosureEquiv` on pure tensors `a ⊗ₜ c`. -/
@[simp]
theorem y1RatTensorAlgClosureEquiv_algebraMap_tmul (L : ℕ) [NeZero L] (hL : 5 ≤ L)
    (a : Y1RatCoordRing L) (c : AlgebraicClosure ℚ) :
    let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L (by omega)
    let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
      (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
    y1RatTensorAlgClosureEquiv L hL
        (algebraMap (Y1RatFunctionField L ⊗[ℚ] AlgebraicClosure ℚ) _
          (algebraMap (Y1RatCoordRing L) (Y1RatFunctionField L) a ⊗ₜ[ℚ] c)) =
      algebraMap (Y1CoordRing (AlgebraicClosure ℚ) L)
        (ModularCurveReduction.Y1FunctionField (AlgebraicClosure ℚ) L)
        (y1CoordRingBaseChangeEquiv ℚ (AlgebraicClosure ℚ) L (by omega)
          (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L))) (c ⊗ₜ[ℚ] a)) :=
  let _ := isDomain_y1RatCoordRing hL; let _ := isDomain_y1CoordRing_algClosure L (by omega)
  let _ := isDomain_tensorProduct_of_isIntegrallyClosedIn
    (isIntegrallyClosedIn_y1RatFunctionField hL) (AlgebraicClosure ℚ)
  tensorRightFractionRingEquiv_algebraMap_tmul
    (y1CoordRingBaseChangeEquiv ℚ (AlgebraicClosure ℚ) L (by omega)
      (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (NeZero.ne L)))) a c
end BaseChangeEquivs
/-! ### 2. Arithmetic Frobenius Action on `LocalRingAt Q` and `redPlace` -/
section ArithmeticFrobeniusReduction
variable (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime] (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L)
/-- Transparent Galois place permutation on `Y1FunctionField (AlgebraicClosure ℚ) L`. -/
noncomputable def y1AlgClosureGaloisPlace (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    let _ : IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L) := isDomain_y1CoordRing_algClosure L h4
    Place (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L) ≃
      Place (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L) :=
  let _ := isDomain_y1CoordRing_algClosure L h4
  Place.equivOfRingEquiv σ.toRingEquiv (galoisActionY1FunctionField L h4 σ)
    (galoisActionY1FunctionField_const L h4 σ)
@[simp]
theorem y1AlgClosureGaloisPlace_valuation (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)
    (v : let _ := isDomain_y1CoordRing_algClosure L h4
      Place (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L))
    (z : Y1FunctionField (AlgebraicClosure ℚ) L) :
    let _ := isDomain_y1CoordRing_algClosure L h4
    (y1AlgClosureGaloisPlace L h4 σ v).valuation z =
      v.valuation ((galoisActionY1FunctionField L h4 σ).symm z) :=
by intro _; exact Place.valuation_equivOfRingEquiv _ _ _ v z
private noncomputable def y1CoordRingEquivOfRingEquiv {K₁ K₂ : Type} [CommRing K₁] [CommRing K₂]
    (e : K₁ ≃+* K₂) : Y1CoordRing K₁ L ≃+* Y1CoordRing K₂ L :=
  RingEquiv.ofRingHom (y1CoordRingMap e.toRingHom L h4) (y1CoordRingMap e.symm.toRingHom L h4)
    (by rw [← y1CoordRingMap_comp, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
        RingHom.ext e.apply_symm_apply, y1CoordRingMap_id])
    (by rw [← y1CoordRingMap_comp, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
        RingHom.ext e.symm_apply_apply, y1CoordRingMap_id])
/-- Induced ring isomorphism `Y1FunctionField K₁ L ≃+* Y1FunctionField K₂ L` from a base-field
isomorphism `e : K₁ ≃+* K₂`. -/
noncomputable def y1FuncEquivOfRingEquiv {K₁ K₂ : Type} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) :
    Y1FunctionField K₁ L ≃+* Y1FunctionField K₂ L :=
  IsFractionRing.ringEquivOfRingEquiv (y1CoordRingEquivOfRingEquiv L h4 e)
/-- Action of `y1FuncEquivOfRingEquiv` on elements of the affine coordinate ring. -/
@[simp]
theorem y1FuncEquivOfRingEquiv_algebraMap {K₁ K₂ : Type} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂)
    (a : Y1CoordRing K₁ L) :
    y1FuncEquivOfRingEquiv L h4 e (algebraMap (Y1CoordRing K₁ L) (Y1FunctionField K₁ L) a) =
      algebraMap (Y1CoordRing K₂ L) (Y1FunctionField K₂ L) (y1CoordRingMap e.toRingHom L h4 a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap _ a
/-- Action of `y1FuncEquivOfRingEquiv` on constant-field scalars. -/
@[simp]
theorem y1FuncEquivOfRingEquiv_const {K₁ K₂ : Type} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) (c : K₁) :
    y1FuncEquivOfRingEquiv L h4 e (algebraMap K₁ (Y1FunctionField K₁ L) c) =
      algebraMap K₂ (Y1FunctionField K₂ L) (e c) := by
  rw [IsScalarTower.algebraMap_apply K₁ (Y1CoordRing K₁ L), y1FuncEquivOfRingEquiv_algebraMap,
    y1CoordRingMap_algebraMap, ← IsScalarTower.algebraMap_apply]; rfl
private theorem y1FuncEquivOfRingEquiv_symm {K₁ K₂ : Type} [Field K₁] [Field K₂] (e : K₁ ≃+* K₂) :
    (y1FuncEquivOfRingEquiv L h4 e).symm = y1FuncEquivOfRingEquiv L h4 e.symm := by
  refine RingEquiv.ext fun x ↦ (y1FuncEquivOfRingEquiv L h4 e).injective ?_
  rw [RingEquiv.apply_symm_apply]
  suffices h : (y1FuncEquivOfRingEquiv L h4 e).toRingHom.comp
      (y1FuncEquivOfRingEquiv L h4 e.symm).toRingHom = RingHom.id _ from
    (RingHom.congr_fun h x).symm
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Y1CoordRing K₂ L)) (RingHom.ext fun a ↦ ?_)
  change y1FuncEquivOfRingEquiv L h4 e (y1FuncEquivOfRingEquiv L h4 e.symm (algebraMap _ _ a)) = _
  rw [y1FuncEquivOfRingEquiv, y1FuncEquivOfRingEquiv,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  congr 1; change y1CoordRingMap e.toRingHom L h4 (y1CoordRingMap e.symm.toRingHom L h4 a) = a
  rw [← RingHom.comp_apply, ← y1CoordRingMap_comp, show e.toRingHom.comp e.symm.toRingHom =
    RingHom.id _ from RingHom.ext e.apply_symm_apply, y1CoordRingMap_id, RingHom.id_apply]
private theorem y1FuncEquivOfRingEquiv_eq_galoisAction
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) :
    let _ := isDomain_y1CoordRing_algClosure L h4
    y1FuncEquivOfRingEquiv L h4 σ.toRingEquiv = galoisActionY1FunctionField L h4 σ := by
  intro _
  suffices h : (y1FuncEquivOfRingEquiv L h4 σ.toRingEquiv).toRingHom =
      (galoisActionY1FunctionField L h4 σ).toRingHom from RingEquiv.ext (RingHom.congr_fun h)
  refine IsLocalization.ringHom_ext (nonZeroDivisors (Y1CoordRing (AlgebraicClosure ℚ) L))
    (RingHom.ext fun a ↦ ?_)
  change y1FuncEquivOfRingEquiv L h4 σ.toRingEquiv (algebraMap _ _ a) =
    galoisActionY1FunctionField L h4 σ (algebraMap _ _ a)
  rw [y1FuncEquivOfRingEquiv, IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    galoisActionY1FunctionField_algebraMap, galoisActionY1CoordRing_apply]; rfl
private noncomputable def x1FiberAutoOfRingEquivGen [IsDomain (Y1CoordRing ℚ L)]
    (A : Type) [CommRing A] [Algebra (ZLocAt ℓ) A] (e : A ≃+* A)
    (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) A r) = algebraMap (ZLocAt ℓ) A r) :
    X1Fiber L ℓ h4 hℓL A ≅ X1Fiber L ℓ h4 hℓL A :=
  let pb := isPullback_x1Fiber L ℓ h4 hℓL A
  have hw (e' : A ≃+* A)
      (he' : ∀ r : ZLocAt ℓ, e' (algebraMap (ZLocAt ℓ) A r) = algebraMap (ZLocAt ℓ) A r) :
      x1FiberFst L ℓ h4 hℓL A ≫ (X1Model L ℓ h4 hℓL ↘ Spec (.of (ZLocAt ℓ))) =
        ((X1Fiber L ℓ h4 hℓL A ↘ Spec (.of A)) ≫ Spec.map (CommRingCat.ofHom e'.toRingHom)) ≫
          Spec.map (CommRingCat.ofHom (algebraMap (ZLocAt ℓ) A)) := by
    rw [pb.w, Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext; ext r; exact (he' r).symm
  have he_symm (r : ZLocAt ℓ) : e.symm (algebraMap (ZLocAt ℓ) A r) = algebraMap (ZLocAt ℓ) A r :=
    e.injective (by rw [e.apply_symm_apply, he r])
  let fwd := pb.lift (x1FiberFst L ℓ h4 hℓL A)
    ((X1Fiber L ℓ h4 hℓL A ↘ Spec (.of A)) ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom))
    (hw e.symm he_symm)
  let bwd := pb.lift (x1FiberFst L ℓ h4 hℓL A)
    ((X1Fiber L ℓ h4 hℓL A ↘ Spec (.of A)) ≫ Spec.map (CommRingCat.ofHom e.toRingHom)) (hw e he)
  { hom := fwd, inv := bwd
    hom_inv_id := pb.hom_ext (by simp [fwd, bwd, Category.assoc, IsPullback.lift_fst])
      (by simp only [fwd, bwd, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc,
            Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          rw [show e.symm.toRingHom.comp e.toRingHom = RingHom.id A from
            RingHom.ext e.symm_apply_apply, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id])
    inv_hom_id := pb.hom_ext (by simp [fwd, bwd, Category.assoc, IsPullback.lift_fst])
      (by simp only [fwd, bwd, Category.assoc, IsPullback.lift_snd, IsPullback.lift_snd_assoc,
            Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
          rw [show e.toRingHom.comp e.symm.toRingHom = RingHom.id A from
            RingHom.ext e.apply_symm_apply, CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]) }
private theorem x1FiberAffineChart_comp_autoGen [IsDomain (Y1CoordRing ℚ L)]
    (A : Type) [CommRing A] [Algebra (ZLocAt ℓ) A] (e : A ≃+* A)
    (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) A r) = algebraMap (ZLocAt ℓ) A r) :
    x1FiberAffineChart L ℓ h4 hℓL A ≫ (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL A e he).hom =
      Spec.map (CommRingCat.ofHom (y1CoordRingMap e.symm.toRingHom L h4)) ≫
        x1FiberAffineChart L ℓ h4 hℓL A := by
  refine (isPullback_x1Fiber L ℓ h4 hℓL A).hom_ext ?_ ?_
  · rw [Category.assoc, show (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL A e he).hom ≫
        x1FiberFst L ℓ h4 hℓL A = x1FiberFst L ℓ h4 hℓL A from IsPullback.lift_fst _ _ _ _,
      Category.assoc, ← (isPullback_x1FiberAffineChart L ℓ h4 hℓL A).w, ← Spec.map_comp_assoc,
      ← CommRingCat.ofHom_comp, ← y1CoordRingMap_comp,
      show e.symm.toRingHom.comp (algebraMap (ZLocAt ℓ) A) = algebraMap (ZLocAt ℓ) A from
        RingHom.ext fun r ↦ e.injective (by rw [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
          RingHom.coe_coe, e.apply_symm_apply, he r])]
  · rw [Category.assoc, show (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL A e he).hom ≫
        (X1Fiber L ℓ h4 hℓL A ↘ Spec (.of A)) = (X1Fiber L ℓ h4 hℓL A ↘ Spec (.of A)) ≫
        Spec.map (CommRingCat.ofHom e.symm.toRingHom) from IsPullback.lift_snd _ _ _ _,
      ← Category.assoc, x1FiberAffineChart_over, Category.assoc, x1FiberAffineChart_over,
      ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply CommRingCat.hom_ext; ext c
    exact (y1CoordRingMap_algebraMap e.symm.toRingHom L h4 c).symm
private theorem x1FiberAutoGen_functionFieldMap_eq [IsDomain (Y1CoordRing ℚ L)]
    (K : Type) [Field K] [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)]
    [IsDomain (Y1CoordRing K L)] (e : K ≃+* K)
    (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) K r) = algebraMap (ZLocAt ℓ) K r)
    (f : (X1Fiber L ℓ h4 hℓL K).functionField) :
    let g := (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL K e he).hom
    x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K (g.functionFieldMap f) =
      (y1FuncEquivOfRingEquiv L h4 e).symm (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K f) := by
  intro g; let XK := X1Fiber L ℓ h4 hℓL K; let ι := x1FiberAffineChart L ℓ h4 hℓL K
  let UK := ι ''ᵁ ⊤
  have _ := functionField_isFractionRing_of_isAffineOpen XK UK
    ((isAffineOpen_top _).image_of_isOpenImmersion ι)
  have hw := x1FiberAffineChart_comp_autoGen L ℓ h4 hℓL K e he
  have hle : UK ≤ g ⁻¹ᵁ UK := fun _ ⟨_, _, hy⟩ ↦ hy ▸ by
    change g (ι _) ∈ UK; rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply]
    exact ⟨_, trivial, rfl⟩
  have haff (s : Γ(XK, UK)) :
      x1FiberAffineSectionsEquiv L ℓ h4 hℓL K (g.appLE UK UK hle s) =
        y1CoordRingMap e.symm.toRingHom L h4 (x1FiberAffineSectionsEquiv L ℓ h4 hℓL K s) := by
    have hθ : g.appLE UK UK hle ≫ (ι.appIso ⊤).hom ≫
          (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom =
        (ι.appIso ⊤).hom ≫ (Scheme.ΓSpecIso (.of (Y1CoordRing K L))).hom ≫
          CommRingCat.ofHom (y1CoordRingMap e.symm.toRingHom L h4) := by
      rw [Scheme.Hom.appIso_hom',
        reassoc_of% Scheme.Hom.appLE_comp_appLE ι g UK UK ⊤ hle
          (Scheme.Hom.preimage_image_eq _ _).ge]
      refine (show ∀ pf : ⊤ ≤ (ι ≫ g) ⁻¹ᵁ UK,
          (ι ≫ g).appLE UK ⊤ pf ≫ (Scheme.ΓSpecIso _).hom =
            ι.appLE UK ⊤ (Scheme.Hom.preimage_image_eq _ _).ge ≫ (Scheme.ΓSpecIso _).hom ≫
              CommRingCat.ofHom (y1CoordRingMap e.symm.toRingHom L h4) by
        rw [hw]; intro pf
        rw [← Scheme.Hom.appLE_comp_appLE
          (Spec.map (CommRingCat.ofHom (y1CoordRingMap e.symm.toRingHom L h4)))
          ι UK ⊤ ⊤ (Scheme.Hom.preimage_image_eq _ _).ge le_top, Category.assoc]
        congr 1; rw [show Scheme.Hom.appLE _ ⊤ ⊤ le_top = Scheme.Hom.appTop _ from
          Scheme.Hom.appLE_eq_app _, Scheme.ΓSpecIso_naturality]) _
    rw [x1FiberAffineSectionsEquiv_apply, x1FiberAffineSectionsEquiv_apply]
    exact congrArg (fun k : Γ(XK, UK) ⟶ _ ↦ k.hom s) hθ
  suffices h : (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K).toRingHom.comp
      g.functionFieldMap.hom = (y1FuncEquivOfRingEquiv L h4 e).symm.toRingHom.comp
        (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K).toRingHom from RingHom.congr_fun h f
  refine IsLocalization.ringHom_ext (nonZeroDivisors Γ(XK, UK)) (RingHom.ext fun s ↦ ?_)
  change x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K
      (g.functionFieldMap (XK.germToFunctionField UK s)) = (y1FuncEquivOfRingEquiv L h4 e).symm
        (x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K (XK.germToFunctionField UK s))
  have hmor : XK.germToFunctionField UK ≫ g.functionFieldMap =
      g.appLE UK UK hle ≫ XK.germToFunctionField UK := by
    rw [g.germToFunctionField_functionFieldMap UK, Scheme.Hom.appLE, Category.assoc]; congr 1
    have hgenUK : genericPoint XK ∈ UK :=
      ((genericPoint_spec _).mem_open_set_iff UK.2).mpr ⟨_, trivial, (Classical.arbitrary UK).2⟩
    exact (TopCat.Presheaf.germ_res XK.presheaf (homOfLE hle) (genericPoint _) hgenUK).symm
  have hgerm : g.functionFieldMap (XK.germToFunctionField UK s) =
      XK.germToFunctionField UK (g.appLE UK UK hle s) :=
    congrArg (fun k : Γ(XK, UK) ⟶ XK.functionField ↦ k.hom s) hmor
  rw [hgerm, x1FiberFunctionFieldEquivExplicit_germ, x1FiberFunctionFieldEquivExplicit_germ,
    y1FuncEquivOfRingEquiv_symm, y1FuncEquivOfRingEquiv,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap, haff s]; rfl
private theorem sectionEquivY1Place_conj_auto_gen [IsDomain (Y1CoordRing ℚ L)]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K] [IsIntegral (X1Fiber L ℓ h4 hℓL K)]
    [IsDomain (Y1CoordRing K L)] (e : K ≃+* K)
    (he : ∀ r : ZLocAt ℓ, e (algebraMap (ZLocAt ℓ) K r) = algebraMap (ZLocAt ℓ) K r)
    (s s' : Spec (.of K) ⟶ X1Fiber L ℓ h4 hℓL K)
    (hs : s ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 _)
    (hs' : s' ≫ (X1Fiber L ℓ h4 hℓL K ↘ Spec (.of K)) = 𝟙 _)
    (hconj : s' = Spec.map (CommRingCat.ofHom e.toRingHom) ≫ s ≫
      (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL K e he).hom) :
    sectionEquivY1Place L ℓ h4 hℓL K ⟨s', hs'⟩ =
      Place.equivOfRingEquiv e (y1FuncEquivOfRingEquiv L h4 e)
        (y1FuncEquivOfRingEquiv_const L h4 e) (sectionEquivY1Place L ℓ h4 hℓL K ⟨s, hs⟩) := by
  let g := (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL K e he).hom
  let XK := X1Fiber L ℓ h4 hℓL K; let eK := x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K
  have _ : XK.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (XK ↘ Spec (.of K))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (XK ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (XK ↘ Spec (.of K)))).1
  have _ := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  let y := sectionEquivCodimOne L ℓ h4 hℓL K ⟨s, hs⟩
  let x := sectionEquivCodimOne L ℓ h4 hℓL K ⟨s', hs'⟩
  have hxy : (x : XK) = g (y : XK) := by
    simp only [x, y, coe_sectionEquivCodimOne_apply, hconj]
    exact congrArg (fun p ↦ g (s p)) (Subsingleton.elim _ _)
  rw [sectionEquivY1Place_apply, sectionEquivY1Place_apply,
    codimOneEquivY1Place_apply L ℓ h4 hℓL K hex x, codimOneEquivY1Place_apply L ℓ h4 hℓL K hex y,
    CodimensionOnePoint.equivPlace_apply, CodimensionOnePoint.equivPlace_apply]
  refine Place.eq_of_integers_le fun z hz ↦ ?_
  have hz' : eK.symm z ∈ (XK.toPlace (k := K) (x : XK)).integers := by
    rw [Place.mem_integers_iff] at hz ⊢; simpa [Place.mapEquiv_apply, Place.valuation_map] using hz
  obtain ⟨a, ha⟩ := (XK.mem_toPlace_integers_iff_exists_stalk (k := K) (x : XK) (eK.symm z)).mp hz'
  obtain ⟨a', ha'⟩ : ∃ a' : XK.presheaf.stalk (g (y : XK)),
      algebraMap (XK.presheaf.stalk (g (y : XK))) XK.functionField a' = eK.symm z :=
    hxy ▸ ⟨a, ha⟩
  have hval_le : (XK.toPlace (k := K) (y : XK)).valuation (g.functionFieldMap (eK.symm z)) ≤ 1 := by
    rw [← Place.mem_integers_iff, XK.mem_toPlace_integers_iff_exists_stalk (k := K) (y : XK)]
    exact ⟨g.stalkMap (y : XK) a', by rw [← g.functionFieldMap_algebraMap_stalk (y : XK) a', ha']⟩
  have hfun : eK (g.functionFieldMap (eK.symm z)) = (y1FuncEquivOfRingEquiv L h4 e).symm z := by
    rw [x1FiberAutoGen_functionFieldMap_eq L ℓ h4 hℓL K e he (eK.symm z), AlgEquiv.apply_symm_apply]
  rw [Place.mem_integers_iff, Place.valuation_equivOfRingEquiv, ← hfun, Place.mapEquiv_apply,
    Place.valuation_map, AlgEquiv.symm_apply_apply]; exact hval_le
private theorem sectionBaseChange_conj_auto [IsDomain (Y1CoordRing ℚ L)]
    (A B : Type) [CommRing A] [Algebra (ZLocAt ℓ) A] [CommRing B] [Algebra (ZLocAt ℓ) B]
    [Algebra A B] [IsScalarTower (ZLocAt ℓ) A B] (eA : A ≃+* A) (eB : B ≃+* B)
    (heA : ∀ r : ZLocAt ℓ, eA (algebraMap (ZLocAt ℓ) A r) = algebraMap (ZLocAt ℓ) A r)
    (heB : ∀ r : ZLocAt ℓ, eB (algebraMap (ZLocAt ℓ) B r) = algebraMap (ZLocAt ℓ) B r)
    (hcomm : ∀ w : A, algebraMap A B (eA w) = eB (algebraMap A B w))
    (t : Spec (.of A) ⟶ X1Fiber L ℓ h4 hℓL A)
    (ht : t ≫ (X1Fiber L ℓ h4 hℓL A ↘ Spec (.of A)) = 𝟙 _)
    (ht' : (Spec.map (CommRingCat.ofHom eA.toRingHom) ≫ t ≫
        (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL A eA heA).hom) ≫
        (X1Fiber L ℓ h4 hℓL A ↘ Spec (.of A)) = 𝟙 _) :
    sectionBaseChange L ℓ h4 hℓL A B (Spec.map (CommRingCat.ofHom eA.toRingHom) ≫ t ≫
        (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL A eA heA).hom) ht' =
      Spec.map (CommRingCat.ofHom eB.toRingHom) ≫ sectionBaseChange L ℓ h4 hℓL A B t ht ≫
        (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL B eB heB).hom := by
  let fA := (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL A eA heA).hom
  let fB := (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL B eB heB).hom
  let sB := sectionBaseChange L ℓ h4 hℓL A B t ht
  refine (isPullback_x1Fiber L ℓ h4 hℓL B).hom_ext ?_ ?_
  · conv_lhs =>
      rw [← x1FiberBaseChange_comp_fst L ℓ h4 hℓL A B, ← Category.assoc,
        sectionBaseChange_comp_baseChange, Category.assoc, Category.assoc, Category.assoc,
        show fA ≫ x1FiberFst L ℓ h4 hℓL A = x1FiberFst L ℓ h4 hℓL A from
          IsPullback.lift_fst _ _ _ _, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    conv_rhs =>
      rw [Category.assoc, Category.assoc,
        show fB ≫ x1FiberFst L ℓ h4 hℓL B = x1FiberFst L ℓ h4 hℓL B from
          IsPullback.lift_fst _ _ _ _, ← x1FiberBaseChange_comp_fst L ℓ h4 hℓL A B,
        ← Category.assoc sB, sectionBaseChange_comp_baseChange, Category.assoc, ← Category.assoc,
        ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1; apply congrArg Spec.map; apply CommRingCat.hom_ext; ext w; exact hcomm w
  · rw [sectionBaseChange_over, Category.assoc, Category.assoc,
      show fB ≫ (X1Fiber L ℓ h4 hℓL B ↘ Spec (.of B)) = (X1Fiber L ℓ h4 hℓL B ↘ Spec (.of B)) ≫
        Spec.map (CommRingCat.ofHom eB.symm.toRingHom) from IsPullback.lift_snd _ _ _ _,
      ← Category.assoc sB, sectionBaseChange_over, Category.id_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, show eB.toRingHom.comp eB.symm.toRingHom = RingHom.id _ from
        RingHom.ext eB.apply_symm_apply, CommRingCat.ofHom_id, Spec.map_id]
private theorem zLocAt_fixed_of_ringEquiv {A : Type} [CommRing A] [Algebra (ZLocAt ℓ) A]
    (e : A ≃+* A) (r : ZLocAt ℓ) : e (algebraMap (ZLocAt ℓ) A r) = algebraMap (ZLocAt ℓ) A r :=
  RingHom.congr_fun (IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl
    (RingHom.ext fun n ↦ by simp only [eq_intCast]) :
    e.toRingHom.comp (algebraMap (ZLocAt ℓ) A) = algebraMap (ZLocAt ℓ) A) r
/-- The `ℓ`-power Frobenius ring automorphism of the algebraically closed residue field
`ResidueFieldAt Q`. -/
noncomputable def frobResidueFieldAtEquiv (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal] : ResidueFieldAt Q ≃+* ResidueFieldAt Q := by
  let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ : ExpChar (ResidueFieldAt Q) ℓ := ExpChar.prime Fact.out
  exact RingEquiv.ofBijective (frobenius (ResidueFieldAt Q) ℓ)
    ⟨frobenius_inj (ResidueFieldAt Q) ℓ, surjective_frobenius (ResidueFieldAt Q) ℓ⟩
@[simp]
theorem frobResidueFieldAtEquiv_apply (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal] (c : ResidueFieldAt Q) :
    frobResidueFieldAtEquiv ℓ Q c = c ^ ℓ := by rfl
private noncomputable def localRingAtEquivOfComapEq (Q : Ideal (𝓞 (AlgebraicClosure ℚ)))
    [Q.IsPrime] {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ}
    (hcomap : Q.comap (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom = Q) :
    LocalRingAt Q ≃+* LocalRingAt Q := by
  let σO := NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hcomap_symm : Q.comap σO.symm.toRingHom = Q := by
    ext x; have h := Ideal.ext_iff.mp hcomap (σO.symm x)
    rw [Ideal.mem_comap, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, σO.apply_symm_apply] at h
    exact h.symm
  exact RingEquiv.ofRingHom (Localization.localRingHom Q Q σO.toRingHom hcomap.symm)
    (Localization.localRingHom Q Q σO.symm.toRingHom hcomap_symm.symm)
    (IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun _ ↦ by simp))
    (IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun _ ↦ by simp))
/-- **Arithmetic Frobenius specialization on `redPlace`**: for every `σ ∈ Gal(ℚ̄/ℚ)` satisfying
`IsArithFrobAt ℤ σ Q`, `redPlace Q` intertwines the Galois action of `σ` with the `ℓ`-power
residue-field Frobenius automorphism. -/
theorem redPlace_y1AlgClosureGaloisPlace_of_isArithFrob [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [Q.IsMaximal] {σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ} (hσ : IsArithFrobAt ℤ σ Q)
    (v : let _ := isDomain_y1CoordRing_algClosure L h4
      Place (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L)) :
    let _ := isDomain_y1CoordRing_algClosure L h4
    let _ := isDomain_y1CoordRing_residueFieldAt h4 hℓL Q
    redPlace L ℓ h4 hℓL Q (y1AlgClosureGaloisPlace L h4 σ v) =
      Place.equivOfRingEquiv (frobResidueFieldAtEquiv ℓ Q)
        (y1FuncEquivOfRingEquiv L h4 (frobResidueFieldAtEquiv ℓ Q))
        (y1FuncEquivOfRingEquiv_const L h4 (frobResidueFieldAtEquiv ℓ Q))
        (redPlace L ℓ h4 hℓL Q v) := by
  intro _ _
  let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let φk := frobResidueFieldAtEquiv ℓ Q
  have hcomap : Q.comap (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv).toRingHom = Q :=
    Ideal.ext fun x ↦ Ideal.ext_iff.mp hσ.comap_eq x
  let σW := localRingAtEquivOfComapEq Q hcomap
  have hσZ := zLocAt_fixed_of_ringEquiv ℓ σ.toRingEquiv
  have hφk_Z := zLocAt_fixed_of_ringEquiv ℓ φk; have hσW_Z := zLocAt_fixed_of_ringEquiv ℓ σW
  have hσW_map (x : 𝓞 (AlgebraicClosure ℚ)) : σW (algebraMap _ (LocalRingAt Q) x) =
      algebraMap _ (LocalRingAt Q) (NumberField.RingOfIntegers.mapRingEquiv σ.toRingEquiv x) := by
    dsimp only [σW]; unfold localRingAtEquivOfComapEq; simp [Localization.localRingHom_to_map]
  have htoΩ (w : LocalRingAt Q) : localRingAtToAlgClosure Q (σW w) =
      σ (localRingAtToAlgClosure Q w) :=
    RingHom.congr_fun (IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun x ↦ by
      change localRingAtToAlgClosure Q (σW (algebraMap _ _ x)) =
        σ (localRingAtToAlgClosure Q (algebraMap _ _ x))
      rw [hσW_map]; have h1 (y : 𝓞 (AlgebraicClosure ℚ)) : localRingAtToAlgClosure Q
        (algebraMap _ (LocalRingAt Q) y) = y := IsLocalization.lift_eq (M := Q.primeCompl) _ y
      rw [h1, h1]; rfl) :
      (localRingAtToAlgClosure Q).comp σW.toRingHom =
      σ.toRingHom.comp (localRingAtToAlgClosure Q)) w
  have hres (w : LocalRingAt Q) : localRingAtToResidueFieldAt Q (σW w) =
      φk (localRingAtToResidueFieldAt Q w) :=
    RingHom.congr_fun (IsLocalization.ringHom_ext Q.primeCompl (RingHom.ext fun x ↦ by
      change localRingAtToResidueFieldAt Q (σW (algebraMap _ _ x)) =
        φk (localRingAtToResidueFieldAt Q (algebraMap _ _ x))
      rw [hσW_map, localRingAtToResidueFieldAt_algebraMap, localRingAtToResidueFieldAt_algebraMap]
      have hcard : Nat.card (ℤ ⧸ Ideal.under ℤ Q) = ℓ := by
        rw [show Ideal.under ℤ Q = Ideal.span {(ℓ : ℤ)} from Ideal.LiesOver.over.symm]
        exact (Nat.card_congr (Int.quotientSpanNatEquivZMod ℓ).toEquiv).trans (Nat.card_zmod ℓ)
      have hmk := hσ.mk_apply x; rwa [hcard] at hmk) :
      (localRingAtToResidueFieldAt Q).comp σW.toRingHom =
      φk.toRingHom.comp (localRingAtToResidueFieldAt Q)) w
  let fW := (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL (LocalRingAt Q) σW hσW_Z).hom
  let t := placeToLocalSection L ℓ h4 hℓL Q v
  let t' := Spec.map (CommRingCat.ofHom σW.toRingHom) ≫ t.1 ≫ fW
  have ht' : t' ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) = 𝟙 _ := by
    dsimp only [t', fW]
    rw [Category.assoc, Category.assoc,
      show fW ≫ (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) =
        (X1Fiber L ℓ h4 hℓL (LocalRingAt Q) ↘ Spec (.of (LocalRingAt Q))) ≫
        Spec.map (CommRingCat.ofHom σW.symm.toRingHom) from IsPullback.lift_snd _ _ _ _,
      ← Category.assoc t.1, t.2, Category.id_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      show σW.toRingHom.comp σW.symm.toRingHom = RingHom.id _ from RingHom.ext σW.apply_symm_apply,
      CommRingCat.ofHom_id, Spec.map_id]
  let sΩ := (sectionEquivY1Place L ℓ h4 hℓL (AlgebraicClosure ℚ)).symm v
  have ht'_gen : sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ) t' ht' =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ sΩ.1 ≫
        (x1FiberAutoOfRingEquivGen L ℓ h4 hℓL (AlgebraicClosure ℚ) σ.toRingEquiv hσZ).hom := by
    rw [sectionBaseChange_conj_auto L ℓ h4 hℓL (LocalRingAt Q) (AlgebraicClosure ℚ)
      σW σ.toRingEquiv hσW_Z hσZ htoΩ t.1 t.2 ht', placeToLocalSection_generic L ℓ h4 hℓL Q v]
  let sk := sectionBaseChange L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t.1 t.2
  have hsk := sectionBaseChange_over L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q) t.1 t.2
  have ht'_spec := sectionBaseChange_conj_auto L ℓ h4 hℓL (LocalRingAt Q) (ResidueFieldAt Q)
    σW φk hσW_Z hφk_Z hres t.1 t.2 ht'
  have hspec := redPlace_of_localSection L ℓ h4 hℓL Q t' ht'
  rw [sectionEquivY1Place_conj_auto_gen L ℓ h4 hℓL (AlgebraicClosure ℚ) σ.toRingEquiv hσZ sΩ.1 _
      sΩ.2 _ ht'_gen, Subtype.eta sΩ sΩ.2, Equiv.apply_symm_apply,
      sectionEquivY1Place_conj_auto_gen L ℓ h4 hℓL (ResidueFieldAt Q) φk hφk_Z sk _ hsk _
        ht'_spec] at hspec
  have hred_t : redPlace L ℓ h4 hℓL Q v = sectionEquivY1Place L ℓ h4 hℓL (ResidueFieldAt Q)
      ⟨sk, hsk⟩ := by
    have h0 := redPlace_of_localSection L ℓ h4 hℓL Q t.1 t.2
    rwa [show (⟨_, _⟩ : _) = sΩ from Subtype.ext (placeToLocalSection_generic L ℓ h4 hℓL Q v),
      Equiv.apply_symm_apply] at h0
  have heq_p : Place.equivOfRingEquiv σ.toRingEquiv (y1FuncEquivOfRingEquiv L h4 σ.toRingEquiv)
      (y1FuncEquivOfRingEquiv_const L h4 σ.toRingEquiv) v = y1AlgClosureGaloisPlace L h4 σ v :=
    Place.ext (Valuation.ext fun z ↦ by
      rw [y1AlgClosureGaloisPlace, Place.valuation_equivOfRingEquiv,
        Place.valuation_equivOfRingEquiv, y1FuncEquivOfRingEquiv_eq_galoisAction])
  rw [← hred_t, heq_p] at hspec; exact hspec
end ArithmeticFrobeniusReduction
/-! ### 3. Direct Residue-Fiber Relative Frobenius, Torsion Injectivity, and Inertia Triviality -/
section DirectFkFrobeniusAndInjectivity
variable (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L)
  (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
  [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]
  [CharP (ResidueFieldAt Q) ℓ] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
/-- Relative `ℓ`-power Frobenius `k_Q`-algebra endomorphism `x ↦ frobFunc⁻¹ (x ^ ℓ)` directly on
`Y1FunctionField (ResidueFieldAt Q) L`, fixing the residue field `k_Q = ResidueFieldAt Q`. -/
noncomputable def y1RelFrobAlgHom :
    Y1FunctionField (ResidueFieldAt Q) L →ₐ[ResidueFieldAt Q]
      Y1FunctionField (ResidueFieldAt Q) L := by
  let kQ := ResidueFieldAt Q; let Fk := Y1FunctionField kQ L
  let _ : CharP Fk ℓ := charP_of_injective_algebraMap (algebraMap kQ Fk).injective ℓ
  let _ : ExpChar Fk ℓ := ExpChar.prime hℓ.out
  let frob := frobResidueFieldAtEquiv ℓ Q
  let frobFunc := y1FuncEquivOfRingEquiv L h4 frob
  refine { frobFunc.symm.toRingHom.comp (frobenius Fk ℓ) with commutes' := fun c ↦ ?_ }
  change frobFunc.symm ((algebraMap kQ Fk c) ^ ℓ) = algebraMap kQ Fk c
  rw [← map_pow, ← frobResidueFieldAtEquiv_apply ℓ Q c,
    ← y1FuncEquivOfRingEquiv_const L h4 frob c, RingEquiv.symm_apply_apply]
@[simp]
theorem y1RelFrobAlgHom_apply (x : Y1FunctionField (ResidueFieldAt Q) L) :
    y1RelFrobAlgHom L ℓ h4 Q x =
      (y1FuncEquivOfRingEquiv L h4 (frobResidueFieldAtEquiv ℓ Q)).symm (x ^ ℓ) := by
  unfold y1RelFrobAlgHom; rfl
/-- `y1RelFrobAlgHom` is purely inseparable of degree `ℓ` on `Y1FunctionField (ResidueFieldAt Q) L`.
-/
theorem y1RelFrobAlgHom_finrank_and_purelyInseparable
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    let φ := y1RelFrobAlgHom L ℓ h4 Q
    FiniteDimensional φ.fieldRange (Y1FunctionField (ResidueFieldAt Q) L) ∧
      IsPurelyInseparable φ.fieldRange (Y1FunctionField (ResidueFieldAt Q) L) ∧
      Module.finrank φ.fieldRange (Y1FunctionField (ResidueFieldAt Q) L) = ℓ := by
  intro φ
  let kQ := ResidueFieldAt Q; let Fk := Y1FunctionField kQ L
  let _ : CharP Fk ℓ := charP_of_injective_algebraMap (algebraMap kQ Fk).injective ℓ
  let _ : ExpChar Fk ℓ := ExpChar.prime hℓ.out
  let frobFunc := y1FuncEquivOfRingEquiv L h4 (frobResidueFieldAtEquiv ℓ Q)
  have hpow_mem (z : Fk) : z ^ ℓ ∈ φ.fieldRange :=
    ⟨frobFunc z, by
      change y1RelFrobAlgHom L ℓ h4 Q (frobFunc z) = z ^ ℓ
      rw [y1RelFrobAlgHom_apply, ← map_pow, RingEquiv.symm_apply_apply]⟩
  have hrange : φ.fieldRange.toSubfield = (frobenius Fk ℓ).fieldRange := by
    ext y; refine ⟨fun ⟨z, hz⟩ ↦ ⟨frobFunc.symm z, ?_⟩, fun ⟨z, hz⟩ ↦ hz ▸ hpow_mem z⟩
    change (frobFunc.symm z) ^ ℓ = y; rw [← hz]
    change (frobFunc.symm z) ^ ℓ = y1RelFrobAlgHom L ℓ h4 Q z; rw [y1RelFrobAlgHom_apply, map_pow]
  have hfin : Module.finrank φ.fieldRange Fk = ℓ := by
    change Module.finrank φ.fieldRange.toSubfield Fk = ℓ; rw [hrange]
    exact hFk.finrank_fieldRange_frobenius ℓ
  exact ⟨FiniteDimensional.of_finrank_pos (by rw [hfin]; exact hℓ.out.pos),
    (isPurelyInseparable_iff_pow_mem φ.fieldRange ℓ).mpr fun z ↦ ⟨1, ⟨z ^ ℓ, hpow_mem z⟩, by simp⟩,
    hfin⟩
/-- The `ℓ`-power Frobenius place bijection on `Y1FunctionField (ResidueFieldAt Q) L`. -/
noncomputable def y1FrobPlace :
    Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L) ≃
      Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L) :=
  Place.equivOfRingEquiv (frobResidueFieldAtEquiv ℓ Q)
    (y1FuncEquivOfRingEquiv L h4 (frobResidueFieldAtEquiv ℓ Q))
    (y1FuncEquivOfRingEquiv_const L h4 (frobResidueFieldAtEquiv ℓ Q))
omit [CharP (ResidueFieldAt Q) ℓ] in
theorem y1FrobPlace_valuation
    (P : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (z : Y1FunctionField (ResidueFieldAt Q) L) :
    (y1FrobPlace L ℓ h4 Q P).valuation z =
      P.valuation ((y1FuncEquivOfRingEquiv L h4 (frobResidueFieldAtEquiv ℓ Q)).symm z) :=
  Place.valuation_equivOfRingEquiv _ _ _ P z
omit [CharP (ResidueFieldAt Q) ℓ] in
theorem y1FrobPlace_valuation_symm
    (P : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (z : Y1FunctionField (ResidueFieldAt Q) L) :
    ((y1FrobPlace L ℓ h4 Q).symm P).valuation z =
      P.valuation (y1FuncEquivOfRingEquiv L h4 (frobResidueFieldAtEquiv ℓ Q) z) :=
  Place.valuation_equivOfRingEquiv_symm _ _ _ P z
/-- Restriction of a place `P` to `(y1RelFrobAlgHom).fieldRange` matches `y1FrobPlace P`. -/
theorem y1RelFrobAlgHom_restrict_eq
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (P : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    let φ := y1RelFrobAlgHom L ℓ h4 Q
    let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
    let _ : Algebra.IsIntegral φ.fieldRange (Y1FunctionField (ResidueFieldAt Q) L) :=
      Algebra.IsIntegral.of_finite _ _
    let eφ : Y1FunctionField (ResidueFieldAt Q) L ≃ₐ[ResidueFieldAt Q] φ.fieldRange :=
      AlgEquiv.ofInjectiveField φ
    P.restrict (ResidueFieldAt Q) φ.fieldRange =
      placeEquivOfAlgEquiv eφ (y1FrobPlace L ℓ h4 Q P) := by
  intro φ _ _ eφ
  refine (Equiv.symm_apply_eq (placeEquivOfAlgEquiv eφ)).mp ?_
  refine Place.eq_of_integers_le fun z hz ↦ ?_
  rw [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
    Place.mem_integers_restrict_iff, Place.mem_integers_iff] at hz
  change P.valuation (y1RelFrobAlgHom L ℓ h4 Q z) ≤ 1 at hz
  rw [y1RelFrobAlgHom_apply, ← y1FrobPlace_valuation L ℓ h4 Q P, map_pow] at hz
  rw [Place.mem_integers_iff]
  by_contra hgt; exact (one_lt_pow₀ (not_le.mp hgt) hℓ.out.ne_zero).not_ge hz
/-- Geometric Verschiebung endomorphism `(id, y1RelFrobAlgHom)` on `Pic⁰(Y₁(L)_{k_Q})`, sending
`[P - P₀]` to `[y1FrobPlace P - y1FrobPlace P₀]` (matching arithmetic Frobenius reduction). -/
noncomputable def y1VerPicEnd
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    AddMonoid.End (Divisor.degreeClass hFk).ker :=
  let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)
  let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
  spanPicZeroEnd hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)
/-- Geometric Frobenius endomorphism `(y1RelFrobAlgHom, id)` on `Pic⁰(Y₁(L)_{k_Q})`, sending
`[P - P₀]` to `ℓ • [y1FrobPlace⁻¹ P - y1FrobPlace⁻¹ P₀]`. -/
noncomputable def y1FrobPicEnd
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    AddMonoid.End (Divisor.degreeClass hFk).ker :=
  let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)
  let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
  spanPicZeroEnd hFk hFk (y1RelFrobAlgHom L ℓ h4 Q) (AlgHom.id _ _)
private theorem placeEquivOfAlgEquiv_id_restrict {k F : Type*} [Field k] [Field F] [Algebra k F]
    (R : Place k F) :
    let _ := finiteDimensional_id_fieldRange k F
    let eId : F ≃ₐ[k] (AlgHom.id k F).fieldRange := AlgEquiv.ofInjectiveField (AlgHom.id k F)
    (placeEquivOfAlgEquiv eId).symm (R.restrict k (AlgHom.id k F).fieldRange) = R := by
  intro _ _; exact Place.eq_of_integers_le fun _ hx ↦ by
    rwa [Place.mem_integers_iff, placeEquivOfAlgEquiv_valuation_symm, ← Place.mem_integers_iff,
      Place.mem_integers_restrict_iff] at hx
/-- Explicit point-divisor action of `y1VerPicEnd`: `Ver([P]) = [y1FrobPlace P]`. -/
theorem y1VerDivEnd_ofPoint
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (P : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q)
      (Y1FunctionField (ResidueFieldAt Q) L)
    let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
    spanDivEnd (AlgHom.id (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
        (y1RelFrobAlgHom L ℓ h4 Q) (WeilDivisor.ofPoint P) =
      WeilDivisor.ofPoint (y1FrobPlace L ℓ h4 Q P) := by
  intro _ _; classical
  let kQ := ResidueFieldAt Q; let Fk := Y1FunctionField kQ L; let φ := y1RelFrobAlgHom L ℓ h4 Q
  let eId : Fk ≃ₐ[kQ] (AlgHom.id kQ Fk).fieldRange := AlgEquiv.ofInjectiveField (AlgHom.id kQ Fk)
  rw [spanDivEnd_ofPoint_of_isAlgClosed hFk (AlgHom.id kQ Fk) φ P]
  have hfib : (Place.finite_setOf_restrict_eq (k' := kQ) (F' := Fk) kQ
      (AlgHom.id kQ Fk).fieldRange (placeEquivOfAlgEquiv eId P)).toFinset = {P} := by
    ext R; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    rw [← Equiv.symm_apply_eq (placeEquivOfAlgEquiv eId), placeEquivOfAlgEquiv_id_restrict]
  have _ : Algebra.IsAlgebraic (AlgHom.id kQ Fk).fieldRange Fk := Algebra.IsAlgebraic.of_finite _ _
  have _ : IsPurelyInseparable (AlgHom.id kQ Fk).fieldRange Fk :=
    isPurelyInseparable_algEquiv_fieldRange (AlgEquiv.refl : Fk ≃ₐ[kQ] Fk)
  have hfin1 : Module.finrank (AlgHom.id kQ Fk).fieldRange Fk = 1 :=
    (LinearEquiv.finrank_eq (⟨⟨⟨fun x ↦ ⟨x, x, rfl⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
      Subtype.val, fun _ ↦ rfl, fun _ ↦ rfl⟩ :
      Fk ≃ₗ[(AlgHom.id kQ Fk).fieldRange] (AlgHom.id kQ Fk).fieldRange)).trans
      (Module.finrank_self _)
  have hram : Place.ramificationIdx (AlgHom.id kQ Fk).fieldRange P = 1 := by
    have hmul := Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
      kQ (AlgHom.id kQ Fk).fieldRange hFk.of_isAlgebraic_top P
    rwa [CorrSpanFunctoriality.relativeDegree_eq_one_of_isAlgClosed hFk.of_isAlgebraic_top hFk P,
      mul_one, hfin1] at hmul
  rw [hfib, Finset.sum_singleton, hram, Nat.cast_one, one_zsmul,
    y1RelFrobAlgHom_restrict_eq L ℓ h4 Q hFk P, Equiv.symm_apply_apply]
/-- Explicit point-divisor action of `y1FrobPicEnd`: `Frob([P]) = ℓ • [y1FrobPlace⁻¹ P]`. -/
theorem y1FrobDivEnd_ofPoint
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (P : Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)) :
    let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q)
      (Y1FunctionField (ResidueFieldAt Q) L)
    let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
    spanDivEnd (y1RelFrobAlgHom L ℓ h4 Q)
        (AlgHom.id (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
        (WeilDivisor.ofPoint P) =
      (ℓ : ℤ) • WeilDivisor.ofPoint ((y1FrobPlace L ℓ h4 Q).symm P) := by
  intro _ _; classical
  let kQ := ResidueFieldAt Q; let Fk := Y1FunctionField kQ L; let φ := y1RelFrobAlgHom L ℓ h4 Q
  obtain ⟨_, hpi, hfin⟩ := y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk
  let eφ : Fk ≃ₐ[kQ] φ.fieldRange := AlgEquiv.ofInjectiveField φ
  rw [spanDivEnd_ofPoint_of_isAlgClosed hFk φ (AlgHom.id kQ Fk) P]
  have hfib : (Place.finite_setOf_restrict_eq (k' := kQ) (F' := Fk) kQ φ.fieldRange
      (placeEquivOfAlgEquiv eφ P)).toFinset = {(y1FrobPlace L ℓ h4 Q).symm P} := by
    ext R; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton]
    rw [y1RelFrobAlgHom_restrict_eq L ℓ h4 Q hFk R, (placeEquivOfAlgEquiv eφ).apply_eq_iff_eq,
      Equiv.eq_symm_apply]
  have hram : Place.ramificationIdx φ.fieldRange ((y1FrobPlace L ℓ h4 Q).symm P) = ℓ := by
    have _ : Algebra.IsAlgebraic φ.fieldRange Fk := Algebra.IsAlgebraic.of_finite _ _
    have _ : IsPurelyInseparable φ.fieldRange Fk := hpi
    have hmul := Place.ramificationIdx_mul_relativeDegree_eq_finrank_of_isPurelyInseparable
      kQ φ.fieldRange hFk.of_isAlgebraic_top ((y1FrobPlace L ℓ h4 Q).symm P)
    rwa [CorrSpanFunctoriality.relativeDegree_eq_one_of_isAlgClosed hFk.of_isAlgebraic_top hFk _,
      mul_one, hfin] at hmul
  rw [hfib, Finset.sum_singleton, hram, placeEquivOfAlgEquiv_id_restrict]
private lemma end_comp_eq_nsmul_of_mul_eq {G : Type*} [AddCommGroup G]
    (f g : AddMonoid.End G) {n m : ℕ} (h : f * g = n • (1 : AddMonoid.End G)) (hnm : n = m)
    (y : G) : f (g y) = m • y := by
  subst hnm; refine (congrArg (fun φ : AddMonoid.End G ↦ φ y) h).trans ?_
  clear h f g; induction n with
  | zero => rfl | succ _ ih => rw [succ_nsmul, succ_nsmul]; exact congrArg (· + y) ih
private lemma addMonoidHom_eq_of_ofPoint {α β : Type*} (f g : WeilDivisor α →+ WeilDivisor β)
    (h : ∀ v, f (WeilDivisor.ofPoint v) = g (WeilDivisor.ofPoint v)) (D : WeilDivisor α) :
    f D = g D := by
  induction D using Finsupp.induction_linear with
  | zero => simp | add _ _ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | single v _ => rw [WeilDivisor.single_eq_zsmul_ofPoint, map_zsmul, map_zsmul, h v]
/-- `Frob ∘ Ver = ℓ` and `Ver ∘ Frob = ℓ` directly on `Pic⁰(Y₁(L)_{k_Q})`. -/
theorem y1FrobPicEnd_comp_y1VerPicEnd
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (y : (Divisor.degreeClass hFk).ker) :
    y1FrobPicEnd L ℓ h4 Q hFk (y1VerPicEnd L ℓ h4 Q hFk y) = ℓ • y ∧
      y1VerPicEnd L ℓ h4 Q hFk (y1FrobPicEnd L ℓ h4 Q hFk y) = ℓ • y := by
  let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)
  obtain ⟨_, _, hfin⟩ := y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk
  exact ⟨end_comp_eq_nsmul_of_mul_eq _ _
      (spanPicZeroEnd_self_mul_transpose_of_isPurelyInseparable hFk (y1RelFrobAlgHom L ℓ h4 Q))
      hfin y,
    end_comp_eq_nsmul_of_mul_eq _ _
      (spanPicZeroEnd_transpose_mul_self hFk (y1RelFrobAlgHom L ℓ h4 Q)) hfin y⟩
/-- **Good-reduction Frobenius specialization on `Pic⁰(Y₁(L)_{ℚ̄})`**: for arithmetic Frobenius `σ`
at `Q`, `redPicZero Q` intertwines `galoisActionPicZero σ` with `y1VerPicEnd Q`. -/
theorem redPicZero_galoisAction_of_isArithFrob (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (hFΩ : IsFunctionField (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (σ : AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) (hσ : IsArithFrobAt ℤ σ Q)
    (x : (Divisor.degreeClass hFΩ).ker) :
    redPicZero L ℓ h4 hℓL Q hFΩ hFk (Multiplicative.toAdd (galoisActionPicZero L h4 hFΩ σ) x) =
      y1VerPicEnd L ℓ h4 Q hFk (redPicZero L ℓ h4 hℓL Q hFΩ hFk x) := by
  let _ := finiteDimensional_id_fieldRange (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)
  let _ := (y1RelFrobAlgHom_finrank_and_purelyInseparable L ℓ h4 Q hFk).1
  refine ((Place.orderSystem hFΩ).divisorClass_surjective x.1).elim fun D hD ↦ ?_
  have hredx : (redPicZero L ℓ h4 hℓL Q hFΩ hFk x).1 =
      (Place.orderSystem hFk).divisorClass (redDivisor L ℓ h4 hℓL Q D) :=
    (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk x).trans <|
      (congrArg (redClassGroup L ℓ h4 hℓL Q hFΩ hFk) hD.symm).trans
        (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk D)
  have hredD_deg : Divisor.degree (redDivisor L ℓ h4 hℓL Q D) = 0 :=
    (Divisor.degreeClass_divisorClass hFk _).symm.trans
      ((congrArg _ hredx.symm).trans (redPicZero L ℓ h4 hℓL Q hFΩ hFk x).2)
  have hdiv : redDivisor L ℓ h4 hℓL Q (Finsupp.domCongr (y1AlgClosureGaloisPlace L h4 σ) D) =
      spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q) (redDivisor L ℓ h4 hℓL Q D) :=
    addMonoidHom_eq_of_ofPoint
      ((redDivisor L ℓ h4 hℓL Q).comp
        (Finsupp.domCongr (y1AlgClosureGaloisPlace L h4 σ)).toAddMonoidHom)
      ((spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)).comp (redDivisor L ℓ h4 hℓL Q))
      (fun v ↦ (congrArg (redDivisor L ℓ h4 hℓL Q) (WeilDivisor.domCongr_ofPoint _ v)).trans <|
        (redDivisor_ofPoint L ℓ h4 hℓL Q _).trans <|
          (congrArg WeilDivisor.ofPoint
            (redPlace_y1AlgClosureGaloisPlace_of_isArithFrob L ℓ h4 hℓL Q hσ v)).trans <|
            (y1VerDivEnd_ofPoint L ℓ h4 Q hFk (redPlace L ℓ h4 hℓL Q v)).symm.trans <|
              congrArg (spanDivEnd (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q))
                (redDivisor_ofPoint L ℓ h4 hℓL Q v).symm) D
  apply Subtype.ext
  have h1 : (redPicZero L ℓ h4 hℓL Q hFΩ hFk
        (Multiplicative.toAdd (galoisActionPicZero L h4 hFΩ σ) x)).1 =
      (Place.orderSystem hFk).divisorClass
        (redDivisor L ℓ h4 hℓL Q (Finsupp.domCongr (y1AlgClosureGaloisPlace L h4 σ) D)) :=
    (coe_redPicZero_apply L ℓ h4 hℓL Q hFΩ hFk _).trans <|
      (congrArg (redClassGroup L ℓ h4 hℓL Q hFΩ hFk) <|
        (coe_galoisActionPicZero_apply L h4 hFΩ σ x).trans <|
          (congrArg _ hD.symm).trans
            (Divisor.classGroupEquivOfRingEquiv_divisorClass _ _ _ _ _ D)).trans
        (redClassGroup_divisorClass L ℓ h4 hℓL Q hFΩ hFk _)
  exact h1.trans ((congrArg (Place.orderSystem hFk).divisorClass hdiv).trans <|
    (spanPicZeroEnd_divisorClass hFk hFk (AlgHom.id _ _) (y1RelFrobAlgHom L ℓ h4 Q)
      (redDivisor L ℓ h4 hℓL Q D) hredD_deg).symm.trans
      (congrArg (fun z ↦ (y1VerPicEnd L ℓ h4 Q hFk z).1) (Subtype.ext hredx).symm))
omit [CharP (ResidueFieldAt Q) ℓ] in
/-- **Prime-to-`ℓ` `p^s`-torsion injectivity of `redPicZero Q`**: for every `ℓ ∤ L * p`,
`redPicZero Q` is injective on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`. -/
theorem redPicZero_primePow_torsion_injective_good (hℓL : ¬ ℓ ∣ L)
    [IsDomain (Y1CoordRing ℚ L)] [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)]
    (hFΩ : IsFunctionField (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L))
    (hFk : IsFunctionField (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L))
    (p s : ℕ) (hℓLp : ¬ ℓ ∣ L * p) :
    Function.Injective fun t : AddSubgroup.torsionBy (Divisor.degreeClass hFΩ).ker
        ((p ^ s : ℕ) : ℤ) ↦ redPicZero L ℓ h4 hℓL Q hFΩ hFk t.1 := fun x y hxy ↦
  Subtype.ext <| sub_eq_zero.mp <| redPicZero_torsion_injective L ℓ h4 hℓL Q hFΩ hFk
    (fun (hd : ℓ ∣ p ^ s) ↦ hℓLp (dvd_mul_of_dvd_right (hℓ.out.dvd_of_dvd_pow hd) L)) (x.1 - y.1)
    (by have h1 : ((p ^ s : ℕ) : ℤ) • x.1 = 0 := x.2; have h2 : ((p ^ s : ℕ) : ℤ) • y.1 = 0 := y.2
        rw [← natCast_zsmul, zsmul_sub, h1, h2, sub_self])
    ((map_sub (redPicZero L ℓ h4 hℓL Q hFΩ hFk) x.1 y.1).trans (sub_eq_zero.mpr hxy))
omit [Q.IsMaximal] [CharP (ResidueFieldAt Q) ℓ] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)] in
/-- **Good-reduction inertia triviality on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`**: for every `4 ≤ L` and prime
`ℓ ∤ L * p`, `Q.inertia Gal(ℚ̄/ℚ)` acts trivially on `Pic⁰(Y₁(L)_{ℚ̄})[p^s]`. -/
theorem inertia_le_ker_galoisActionPicZeroTorsion_good (p s : ℕ) (hℓLp : ¬ ℓ ∣ L * p) :
    let _ := isDomain_y1CoordRing_algClosure L h4
    Q.inertia (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) ≤
      (galoisActionPicZeroTorsion L h4
        (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4) (p ^ s : ℤ)).ker := by
  have hℓL : ¬ ℓ ∣ L := fun hd ↦ hℓLp (dvd_mul_of_dvd_left hd p)
  let _ := isDomain_y1CoordRing_rat L h4; let _ := isDomain_y1CoordRing_algClosure L h4
  let _ : Q.IsMaximal := isMaximal_of_liesOver_prime (ℓ := ℓ) Q hℓ.out
  let _ : CharP (ResidueFieldAt Q) ℓ := charP_residueFieldAt Q
  let _ := isDomain_y1CoordRing_residueFieldAt h4 hℓL Q
  exact ModularInertiaTriviality.inertia_le_ker_galoisActionPicZeroTorsion L ℓ h4 Q
    (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4)
    (isFunctionField_y1FunctionField_of_charP (ResidueFieldAt Q) h4 hℓL) p s hℓLp
end DirectFkFrobeniusAndInjectivity
/-! ### 4. Universal Diamond Automorphisms on `Y1CoordRing` and `Y1FunctionField` -/
section LocalDiamond
/-- Explicit `R`-algebra diamond automorphism of `Y1CoordRing R L` induced directly by
`yOneDiamondEllHom (Spec (.of R)) L h4 u`. -/
noncomputable def localDiamondCoordAut (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) : Y1CoordRing R L ≃ₐ[R] Y1CoordRing R L :=
  let d (v : (ZMod L)ˣ) := (yOneDiamondEllHom (Spec (.of R)) L h4 v).base
  have hcomp (u₁ u₂ : (ZMod L)ˣ) (h1 : u₁ * u₂ = 1) (x : Y1CoordRing R L) :
      (d u₁).appTop.hom ((d u₂).appTop.hom x) = x := by
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, ← EllObj.comp_base,
      yOneDiamondEllHom_comp, h1, yOneDiamondEllHom_one, EllObj.id_base, Scheme.Hom.id_appTop]; rfl
  AlgEquiv.ofRingEquiv (f :=
    { toFun := (d u).appTop.hom, invFun := (d u⁻¹).appTop.hom
      left_inv := hcomp u⁻¹ u (inv_mul_cancel u), right_inv := hcomp u u⁻¹ (mul_inv_cancel u)
      map_mul' := map_mul _, map_add' := map_add _ }) fun r ↦ by
    change (d u).appTop.hom ((EllObj.yOne (Spec (.of R)) L).structureMap.appTop.hom
      ((Scheme.ΓSpecIso (.of R)).inv.hom r)) = _
    rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop,
      (yOneDiamondEllHom (Spec (.of R)) L h4 u).base_structureMap]; rfl
@[simp]
theorem localDiamondCoordAut_apply (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) (x : Y1CoordRing R L) :
    localDiamondCoordAut R L h4 u x = (yOneDiamondEllHom (Spec (.of R)) L h4 u).base.appTop.hom x :=
  by rfl
@[simp]
theorem localDiamondCoordAut_one (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    localDiamondCoordAut R L h4 1 = 1 := by
  ext x; rw [localDiamondCoordAut_apply, yOneDiamondEllHom_one, EllObj.id_base,
    Scheme.Hom.id_appTop]; rfl
theorem localDiamondCoordAut_mul (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u v : (ZMod L)ˣ) :
    localDiamondCoordAut R L h4 (u * v) =
      localDiamondCoordAut R L h4 u * localDiamondCoordAut R L h4 v := by
  ext x; change localDiamondCoordAut R L h4 (u * v) x =
    localDiamondCoordAut R L h4 u (localDiamondCoordAut R L h4 v x)
  rw [localDiamondCoordAut_apply, localDiamondCoordAut_apply, localDiamondCoordAut_apply,
    ← RingHom.comp_apply, ← CommRingCat.hom_comp, ← Scheme.Hom.comp_appTop, ← EllObj.comp_base,
    yOneDiamondEllHom_comp]
@[simp]
theorem localDiamondCoordAut_inv (R : Type) [CommRing R] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) :
    localDiamondCoordAut R L h4 u⁻¹ = (localDiamondCoordAut R L h4 u)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← localDiamondCoordAut_mul, inv_mul_cancel, localDiamondCoordAut_one]
private theorem pointsPullback_comp_ellObj_gen {B : Scheme.{0}} {X Y Z : EllObj B}
    (f : X ⟶ Y) (g : Y ⟶ Z) (P : 𝟙_ (Over Z.base) ⟶ Over.mk Z.curve.structureMap) :
    EllipticCurveGeom.pointsPullback (f ≫ g).isPullback (f ≫ g).zero_total P =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P) := by
  refine ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr ?_).symm
  have h1 := EllipticCurveGeom.pointsPullback_left_comp f.isPullback f.zero_total
    (EllipticCurveGeom.pointsPullback g.isPullback g.zero_total P)
  have h2 := EllipticCurveGeom.pointsPullback_left_comp g.isPullback g.zero_total P
  rw [EllObj.comp_total, EllObj.comp_base, ← Category.assoc, h1, Category.assoc, h2, Category.assoc]
private theorem pointsPullback_yOneι_eq_yOnePoint {B : Scheme.{0}} (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) {X : EllObj B} (f : X ⟶ EllObj.yOne B L) :
    EllipticCurveGeom.pointsPullback (f ≫ EllObj.yOneι B L).isPullback
        (f ≫ EllObj.yOneι B L).zero_total (EllObj.universalTatePoint B) =
      EllipticCurveGeom.pointsPullback f.isPullback f.zero_total
        (EllObj.yOnePoint (B := B) (N := L)) := by
  rw [pointsPullback_comp_ellObj_gen]; congr 1
  rw [← ((ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv h4 (𝟙 _)).symm.trans
    (ModuliProblem.naiveLevelEquiv_gammaOneNaiveRepresentableBy_homEquiv_id h4))]
  refine ((EllipticCurveGeom.eq_pointsPullback_iff _ _).mpr ?_).symm
  simpa [EllObj.comp_total, EllObj.comp_base, EllObj.id_total, EllObj.id_base] using
    EllipticCurveGeom.pointsPullback_left_comp (𝟙 (EllObj.yOne B L) ≫ EllObj.yOneι B L).isPullback
      (𝟙 (EllObj.yOne B L) ≫ EllObj.yOneι B L).zero_total (EllObj.universalTatePoint B)
open MonObj in
/-- Base-change functoriality of `localDiamondCoordAut` along any ring homomorphism `f : R →+* S`.
-/
theorem localDiamondCoordAut_y1CoordRingMap {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (L : ℕ) [NeZero L] (h4 : 4 ≤ L) (u : (ZMod L)ˣ) (x : Y1CoordRing R L) :
    y1CoordRingMap f L h4 (localDiamondCoordAut R L h4 u x) =
      localDiamondCoordAut S L h4 u (y1CoordRingMap f L h4 x) := by
  let b : Spec (.of S) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom f)
  let p := yOnePushHom b L h4; let dS := yOneDiamondEllHom (Spec (.of S)) L h4 u
  let dR := yOneDiamondEllHom (Spec (.of R)) L h4 u
  let dSp : pushBaseObj b (EllObj.yOne (Spec (.of S)) L) ⟶
      pushBaseObj b (EllObj.yOne (Spec (.of S)) L) :=
    EllObj.Hom.mk dS.base (by rw [← Category.assoc, dS.base_structureMap]) dS.total
      dS.isPullback dS.zero_total
  have hcomp : dSp ≫ p = p ≫ dR := by
    refine hom_yOne_Unique h4 ?_
    rw [pointsPullback_comp_ellObj_gen, pointsPullback_comp_ellObj_gen, pointsPullback_yOnePushHom,
      (pointsPullback_yOneι_eq_yOnePoint L h4 dS).symm.trans
        (yOneDiamondEllHom_pointsPullback (Spec (.of S)) L h4 u),
      (pointsPullback_yOneι_eq_yOnePoint L h4 dR).symm.trans
        (yOneDiamondEllHom_pointsPullback (Spec (.of R)) L h4 u),
      map_pow, pointsPullback_yOnePushHom]
  have hbase : dS.base ≫ yOneBaseMap b L h4 = yOneBaseMap b L h4 ≫ dR.base := by
    simpa [p, dSp, yOnePushHom_base] using congrArg EllObj.Hom.base hcomp
  rw [y1CoordRingMap_apply, y1CoordRingMap_apply, localDiamondCoordAut_apply,
    localDiamondCoordAut_apply, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
    ← Scheme.Hom.comp_appTop, ← RingHom.comp_apply, ← CommRingCat.hom_comp,
    ← Scheme.Hom.comp_appTop, hbase]
/-- Explicit `K`-algebra diamond automorphism of `ModularCurveReduction.Y1FunctionField K L`
induced by `localDiamondCoordAut K L h4 u`. -/
noncomputable def localDiamondFuncAut (K : Type) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) :
    ModularCurveReduction.Y1FunctionField K L ≃ₐ[K] ModularCurveReduction.Y1FunctionField K L :=
  AlgEquiv.ofRingEquiv
    (f := IsFractionRing.ringEquivOfRingEquiv (localDiamondCoordAut K L h4 u).toRingEquiv)
    fun c ↦ by
      rw [IsScalarTower.algebraMap_apply K (Y1CoordRing K L)
        (ModularCurveReduction.Y1FunctionField K L), IsFractionRing.ringEquivOfRingEquiv_algebraMap]
      exact congrArg (algebraMap (Y1CoordRing K L) _) ((localDiamondCoordAut K L h4 u).commutes c)
@[simp]
theorem localDiamondFuncAut_algebraMap (K : Type) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) (a : Y1CoordRing K L) :
    localDiamondFuncAut K L h4 u
        (algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L) a) =
      algebraMap (Y1CoordRing K L) (ModularCurveReduction.Y1FunctionField K L)
        (localDiamondCoordAut K L h4 u a) :=
  IsFractionRing.ringEquivOfRingEquiv_algebraMap (localDiamondCoordAut K L h4 u).toRingEquiv a
@[simp]
theorem localDiamondFuncAut_one (K : Type) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L) :
    localDiamondFuncAut K L h4 1 = 1 :=
  AlgEquiv.toRingEquiv_injective <| RingEquiv.toRingHom_injective <|
    IsLocalization.ringHom_ext (nonZeroDivisors (Y1CoordRing K L)) (RingHom.ext fun a ↦ by
      change localDiamondFuncAut K L h4 1 (algebraMap _ _ a) = algebraMap _ _ a
      rw [localDiamondFuncAut_algebraMap, localDiamondCoordAut_one]; rfl)
theorem localDiamondFuncAut_mul (K : Type) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u v : (ZMod L)ˣ) :
    localDiamondFuncAut K L h4 (u * v) =
      localDiamondFuncAut K L h4 u * localDiamondFuncAut K L h4 v :=
  AlgEquiv.toRingEquiv_injective <| RingEquiv.toRingHom_injective <|
    IsLocalization.ringHom_ext (nonZeroDivisors (Y1CoordRing K L)) (RingHom.ext fun a ↦ by
      change localDiamondFuncAut K L h4 (u * v) (algebraMap _ _ a) =
        localDiamondFuncAut K L h4 u (localDiamondFuncAut K L h4 v (algebraMap _ _ a))
      rw [localDiamondFuncAut_algebraMap, localDiamondFuncAut_algebraMap,
        localDiamondFuncAut_algebraMap, localDiamondCoordAut_mul]; rfl)
@[simp]
theorem localDiamondFuncAut_inv (K : Type) [Field K] (L : ℕ) [NeZero L] (h4 : 4 ≤ L)
    (u : (ZMod L)ˣ) :
    localDiamondFuncAut K L h4 u⁻¹ = (localDiamondFuncAut K L h4 u)⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← localDiamondFuncAut_mul, inv_mul_cancel, localDiamondFuncAut_one]
open MonObj in
/-- `localDiamondCoordAut` distributes over `ℤ`-linear combinations. -/
theorem localDiamondCoordAut_zsmul_add (R : Type) [CommRing R] (L : ℕ) [NeZero L]
    (h4 : 4 ≤ L) (u : (ZMod L)ˣ) (c₁ c₂ : ℤ) (x y : Y1CoordRing R L) :
    localDiamondCoordAut R L h4 u (c₁ • x + c₂ • y) =
      c₁ • localDiamondCoordAut R L h4 u x + c₂ • localDiamondCoordAut R L h4 u y := by
  rw [map_add, map_zsmul, map_zsmul]
/-- On `Y1FunctionField (ResidueFieldAt Q) L`, `localDiamondFuncAut u` commutes with
`y1RelFrobAlgHom`. -/
theorem localDiamondFuncAut_comm_y1RelFrobAlgHom (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(ℓ : ℤ)})] [Q.IsMaximal]
    [CharP (ResidueFieldAt Q) ℓ] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (u : (ZMod L)ˣ) (x : Y1FunctionField (ResidueFieldAt Q) L) :
    localDiamondFuncAut (ResidueFieldAt Q) L h4 u (y1RelFrobAlgHom L ℓ h4 Q x) =
      y1RelFrobAlgHom L ℓ h4 Q (localDiamondFuncAut (ResidueFieldAt Q) L h4 u x) := by
  let kQ := ResidueFieldAt Q; let frob := frobResidueFieldAtEquiv ℓ Q
  let frobFunc := y1FuncEquivOfRingEquiv L h4 frob; let dk := localDiamondFuncAut kQ L h4 u
  have hcomm_frob (z : Y1FunctionField kQ L) : frobFunc (dk z) = dk (frobFunc z) :=
    RingHom.congr_fun (IsFractionRing.ringHom_ext (A := Y1CoordRing kQ L)
      (f1 := frobFunc.toRingHom.comp dk.toRingHom) (f2 := dk.toRingHom.comp frobFunc.toRingHom)
      fun a ↦ by
        change frobFunc (dk (algebraMap _ _ a)) = dk (frobFunc (algebraMap _ _ a))
        rw [localDiamondFuncAut_algebraMap, y1FuncEquivOfRingEquiv_algebraMap,
          y1FuncEquivOfRingEquiv_algebraMap, localDiamondFuncAut_algebraMap,
          localDiamondCoordAut_y1CoordRingMap]) z
  apply frobFunc.injective
  rw [y1RelFrobAlgHom_apply, y1RelFrobAlgHom_apply, hcomm_frob, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply, map_pow]
end LocalDiamond
/-! ### 5. Local `ℤ_{(ℓ)}` Ring-Homomorphism Helpers -/
section ZLocAtHelpers
/-- Canonical ring homomorphism `ZLocAt ℓ →+* 𝒪[K_loc]` into a local field over `ℚ_[ℓ]`. -/
noncomputable def zLocAtToLocalInt (ℓ : ℕ) [hℓ : Fact ℓ.Prime]
    (K_loc : Type) [Field K_loc] [ValuativeRel K_loc] [Algebra ℚ_[ℓ] K_loc]
    [ValuativeExtension ℚ_[ℓ] K_loc] : ZLocAt ℓ →+* 𝒪[K_loc] :=
  IsLocalization.lift (M := (intPrimeIdeal ℓ).primeCompl) (g := Int.castRingHom 𝒪[K_loc]) fun s ↦ by
    have hu := Padic.isUnit_intCast_integerRing
      (fun hd ↦ s.2 ((mem_intPrimeIdeal_iff ℓ s.1).mpr hd))
    simpa only [eq_intCast, map_intCast] using hu.map (algebraMap 𝒪[ℚ_[ℓ]] 𝒪[K_loc])
/-- Uniqueness of ring homomorphisms out of `ZLocAt ℓ`. -/
theorem zLocAt_ringHom_eq {ℓ : ℕ} [Fact ℓ.Prime] {S : Type*} [CommRing S]
    (f g : ZLocAt ℓ →+* S) : f = g :=
  IsLocalization.ringHom_ext (intPrimeIdeal ℓ).primeCompl (RingHom.ext_int _ _)
/-- Every integer `L` not divisible by `ℓ` is a unit in `ZLocAt ℓ`. -/
theorem isUnit_natCast_zLocAt (L ℓ : ℕ) [Fact ℓ.Prime] (hℓL : ¬ ℓ ∣ L) : IsUnit (L : ZLocAt ℓ) := by
  have hmem : (L : ℤ) ∈ (intPrimeIdeal ℓ).primeCompl := fun hd ↦
    hℓL (Int.natCast_dvd_natCast.mp ((mem_intPrimeIdeal_iff ℓ L).mp hd))
  simpa only [map_natCast] using
    IsLocalization.map_units (M := (intPrimeIdeal ℓ).primeCompl) (ZLocAt ℓ) ⟨(L : ℤ), hmem⟩
end ZLocAtHelpers
/-! ### 6. Good-Reduction Genus Semicontinuity and Riemann–Roch Moving Lemma -/
section GoodReductionMovingLemma
private lemma finrank_tensor_le_of_localRing {R K₁ K₂ M : Type*} [CommRing R] [IsLocalRing R]
    [Field K₁] [Field K₂] [Algebra R K₁] [Algebra R K₂] [AddCommGroup M] [Module R M]
    [Module.Finite R M] (hkill : ∀ x ∈ maximalIdeal R, algebraMap R K₂ x = 0) :
    Module.finrank K₁ (K₁ ⊗[R] M) ≤ Module.finrank K₂ (K₂ ⊗[R] M) := by
  let kR := R ⧸ maximalIdeal R; let _ : Field kR := Ideal.Quotient.field (maximalIdeal R)
  let _ : Algebra kR K₂ := (Ideal.Quotient.lift (maximalIdeal R) (algebraMap R K₂) hkill).toAlgebra
  have _ : IsScalarTower R kR K₂ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let Q := M ⧸ (maximalIdeal R • (⊤ : Submodule R M))
  have _ : Module.Finite kR Q := Module.Finite.of_restrictScalars_finite R kR Q
  let eQ_R := TensorProduct.quotTensorEquivQuotSMul M (maximalIdeal R)
  have eQ : kR ⊗[R] M ≃ₗ[kR] Q :=
    { eQ_R.toAddEquiv with
      map_smul' := fun c x ↦ by
        obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c; exact eQ_R.map_smul r x }
  have hfin₂ : Module.finrank K₂ (K₂ ⊗[R] M) = Module.finrank kR Q := by
    rw [(TensorProduct.AlgebraTensorModule.cancelBaseChange R kR K₂ K₂ M).symm.finrank_eq,
      Module.finrank_eq_card_basis ((Module.finBasis kR (kR ⊗[R] M)).baseChange K₂),
      Fintype.card_fin, eQ.finrank_eq]
  set n := Module.finrank kR Q; let b := Module.finBasis kR Q
  choose m hm using fun i : Fin n ↦ Submodule.Quotient.mk_surjective _ (b i)
  have hspan_R : Submodule.span R (Set.range m) = ⊤ := eq_top_iff.mpr <|
    Submodule.le_of_le_smul_of_le_jacobson (I := maximalIdeal R)
      (N := Submodule.span R (Set.range m)) (N' := ⊤) Module.Finite.fg_top (by
        rw [Ring.jacobson, Module.jacobson, le_sInf_iff]
        exact fun J hJ ↦ le_of_eq (IsLocalRing.eq_maximalIdeal (Ideal.isMaximal_def.mpr hJ)).symm)
      fun x _ ↦ by
        have hbx := (b.sum_repr (Submodule.Quotient.mk x)).symm
        choose r hr using fun i : Fin n ↦
          Ideal.Quotient.mk_surjective (b.repr (Submodule.Quotient.mk x) i)
        let y : M := ∑ i : Fin n, r i • m i
        have hy : y ∈ Submodule.span R (Set.range m) :=
          Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
        have hdiff : x - y ∈ maximalIdeal R • (⊤ : Submodule R M) := by
          rw [← Submodule.Quotient.mk_eq_zero, Submodule.Quotient.mk_sub, sub_eq_zero, hbx]
          change _ = Submodule.mkQ _ y; rw [map_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            rw [LinearMap.map_smul, Submodule.mkQ_apply, hm, ← hr i]; rfl
        rw [← add_sub_cancel y x]; exact Submodule.add_mem_sup hy hdiff
  have hf_surj : Function.Surjective
      (Fintype.linearCombination K₁ fun i : Fin n ↦ (1 : K₁) ⊗ₜ[R] m i) := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, eq_top_iff]
    refine fun t _ ↦ TensorProduct.inductionOn (motive := fun t ↦ t ∈ Submodule.span K₁
      (Set.range fun i : Fin n ↦ (1 : K₁) ⊗ₜ[R] m i)) t (fun c x ↦ ?_) (fun _ _ ↦ add_mem)
    rw [show c ⊗ₜ[R] x = c • ((1 : K₁) ⊗ₜ[R] x) by
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
    have hx : x ∈ Submodule.span R (Set.range m) := hspan_R ▸ Submodule.mem_top
    refine Submodule.smul_mem _ c ?_; refine Submodule.span_induction
      (fun _ ⟨i, hi⟩ ↦ hi ▸ Submodule.subset_span ⟨i, rfl⟩)
      (by rw [TensorProduct.tmul_zero]; exact zero_mem _)
      (fun _ _ _ _ ha hb ↦ by rw [TensorProduct.tmul_add]; exact add_mem ha hb)
      (fun a _ _ ha ↦ by
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          show algebraMap R K₁ a ⊗ₜ[R] _ = algebraMap R K₁ a • ((1 : K₁) ⊗ₜ[R] _) by
            rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]]
        exact Submodule.smul_mem _ (algebraMap R K₁ a) ha) hx
  rw [hfin₂]; exact (LinearMap.finrank_le_finrank_of_surjective hf_surj).trans (by simp)
private lemma genus_y1FunctionField_eq_finrank_tensor (L ℓ : ℕ) [NeZero L] [Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (K : Type) [Field K] [IsAlgClosed K] [Algebra (ZLocAt ℓ) K]
    [IsIntegral (X1Fiber L ℓ h4 hℓL K)] [IsDomain (Y1CoordRing K L)]
    (hFK : IsFunctionField K (Y1FunctionField K L)) :
    genus K (Y1FunctionField K L) = Module.finrank K (K ⊗[ZLocAt ℓ]
      Scheme.Modules.Cohomology (InvertibleSheaf.trivial (X1Model L ℓ h4 hℓL)).obj 1) := by
  let R := ZLocAt ℓ; let X := X1Model L ℓ h4 hℓL; let f := x1ToProjLine L ℓ h4 hℓL
  let XK := X1Fiber L ℓ h4 hℓL K; let g := x1FiberFst L ℓ h4 hℓL K
  let L0 := (InvertibleSheaf.trivial X).obj
  let 𝒜 := TauCeti.SymmetricAlgebra.homogeneousSubmodule R (Fin 2 → R)
  have hInter : IsAffineOpen (f ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R 0) ⊓
      f ⁻¹ᵁ Proj.basicOpen 𝒜 (projectiveLine.coord R 1)) := by
    rw [← Scheme.Hom.preimage_inf, ← Proj.basicOpen_mul]
    exact (Proj.isAffineOpen_basicOpen 𝒜 _
      (SetLike.mul_mem_graded (projectiveLine.coord_mem R 0) (projectiveLine.coord_mem R 1))
      (by omega)).preimage f
  obtain ⟨eBC⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback
    (isPullback_x1Fiber L ℓ h4 hℓL K) L0
    ((projectiveLine.isAffineOpen_basicOpen_coord R 0).preimage f)
    ((projectiveLine.isAffineOpen_basicOpen_coord R 1).preimage f) hInter (by
      rw [← Scheme.Hom.preimage_sup, projectiveLine.basicOpen_coord_sup_eq_top R,
        Scheme.Hom.preimage_top])
  let eTriv : (Scheme.Modules.pullback g).obj L0 ≅ (InvertibleSheaf.trivial XK).obj :=
    (Scheme.Modules.pullback g).mapIso (InvertibleSheaf.trivialObjIsoUnit X) ≪≫
      Scheme.Modules.pullbackObjUnitIso g ≪≫ (InvertibleSheaf.trivialObjIsoUnit XK).symm
  have _ : XK.IsSeparated :=
    ⟨by rw [← Limits.terminal.comp_from (XK ↘ Spec (.of K))]; infer_instance⟩
  have hex : ValuativeCriterion.Existence (XK ↘ Spec (.of K)) :=
    (UniversallyClosed.eq_valuativeCriterion ▸
      (inferInstance : UniversallyClosed (XK ↘ Spec (.of K)))).1
  have _ := isDiscreteValuationRing_stalk_x1Fiber L ℓ h4 hℓL K
  let eF := x1FiberFunctionFieldEquivExplicit L ℓ h4 hℓL K
  let _ : Algebra XK.functionField (Y1FunctionField K L) := eF.toRingHom.toAlgebra
  have _ : IsScalarTower K XK.functionField (Y1FunctionField K L) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (eF.commutes c).symm
  have _ : Algebra.IsAlgebraic XK.functionField (Y1FunctionField K L) :=
    ⟨fun z ↦ isAlgebraic_iff_isIntegral.mpr ⟨Polynomial.X - Polynomial.C (eF.symm z),
      Polynomial.monic_X_sub_C _, by
        rw [Polynomial.eval₂_sub, Polynomial.eval₂_X, Polynomial.eval₂_C]
        exact sub_eq_zero.mpr (eF.apply_symm_apply z).symm⟩⟩
  rw [genus_eq_of_ringEquiv (RingEquiv.refl K) eF.toRingEquiv (fun c ↦ eF.commutes c),
    ← SchemeWeilDivisor.genus_eq_genus_functionField (k := K) (X := XK) hex
      (coheight_le_one_x1Fiber L ℓ h4 hℓL K) hFK.of_isAlgebraic_top
      isIntegrallyClosedIn_of_isAlgClosed,
    Scheme.genus_def, ← Scheme.Modules.finrank_cohomology_congr K eTriv 1, eBC.finrank_eq]
/-- **Good-reduction genus semicontinuity on `X₁(L)`**: for every `4 ≤ L`, prime `ℓ ∤ L`, and
prime `Q ∣ (ℓ)` in `𝓞 ℚ̄`, `g(X₁(L)_{ℚ̄}) ≤ g(X₁(L)_{k_Q})`. -/
theorem genus_y1FunctionField_algClosure_le_residueFieldAt (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime]
    (h4 : 4 ≤ L) (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)] :
    genus (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L) ≤
      genus (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L) := by
  let _ := isIntegral_x1Fiber_of_charP (ResidueFieldAt Q) h4 hℓL rfl
  let L0 := (InvertibleSheaf.trivial (X1Model L ℓ h4 hℓL)).obj
  have _ : TauCeti.SheafOfModules.IsInvertible (R := (X1Model L ℓ h4 hℓL).ringCatSheaf) L0 :=
    (InvertibleSheaf.trivial _).property
  let F0 : _root_.SheafOfModules (X1Model L ℓ h4 hℓL).ringCatSheaf := L0
  have _ : L0.IsLocallyFree := inferInstanceAs F0.IsLocallyFree
  have _ : L0.IsFiniteType := inferInstanceAs F0.IsFiniteType
  have _ : Module.Finite (ZLocAt ℓ) (Scheme.Modules.Cohomology L0 1) :=
    Scheme.Modules.finite_cohomology_of_isFinite_to_projectiveLine (ZLocAt ℓ)
      (x1ToProjLine L ℓ h4 hℓL) L0 1
  rw [genus_y1FunctionField_eq_finrank_tensor L ℓ h4 hℓL (AlgebraicClosure ℚ)
        (ModularJLine.isFunctionField_y1FunctionField_algClosure L h4),
      genus_y1FunctionField_eq_finrank_tensor L ℓ h4 hℓL (ResidueFieldAt Q)
        (isFunctionField_y1FunctionField_of_charP (ResidueFieldAt Q) h4 hℓL)]
  refine finrank_tensor_le_of_localRing fun x hx ↦ ?_
  have hmax : maximalIdeal (ZLocAt ℓ) = Ideal.span {(ℓ : ZLocAt ℓ)} := by
    have hpi : intPrimeIdeal ℓ = Ideal.span {(ℓ : ℤ)} :=
      Ideal.ext fun _ ↦ by rw [mem_intPrimeIdeal_iff, Ideal.mem_span_singleton]
    have hmap := IsLocalization.AtPrime.map_eq_maximalIdeal (intPrimeIdeal ℓ) (ZLocAt ℓ)
    rw [← hmap, congrArg (Ideal.map (algebraMap ℤ (ZLocAt ℓ))) hpi, Ideal.map_span,
      Set.image_singleton]; simp
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp (hmax ▸ hx)
  rw [map_mul, map_natCast, CharP.cast_eq_zero (ResidueFieldAt Q) ℓ, zero_mul]
/-- **Good-reduction moving lemma on `X₁(L)_{ℚ̄}`**: any degree-zero divisor `D` on
`Y1FunctionField ℚ̄ L` is linearly equivalent to a divisor avoiding `(redPlace Q)⁻¹(B)` for any
finite set `B` of special-fiber places. -/
theorem exists_divisor_avoiding_redPlace (L ℓ : ℕ) [NeZero L] [hℓ : Fact ℓ.Prime] (h4 : 4 ≤ L)
    (hℓL : ¬ ℓ ∣ L) [IsDomain (Y1CoordRing ℚ L)]
    (Q : Ideal (𝓞 (AlgebraicClosure ℚ))) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(ℓ : ℤ)})]
    [CharP (ResidueFieldAt Q) ℓ]
    [IsDomain (Y1CoordRing (AlgebraicClosure ℚ) L)] [IsDomain (Y1CoordRing (ResidueFieldAt Q) L)]
    (hFΩ : IsFunctionField (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L))
    (B : Finset (Place (ResidueFieldAt Q) (Y1FunctionField (ResidueFieldAt Q) L)))
    (D : Divisor (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L))
    (hD : Divisor.degree D = 0) :
    ∃ D' : Divisor (AlgebraicClosure ℚ) (Y1FunctionField (AlgebraicClosure ℚ) L),
      (Place.orderSystem hFΩ).divisorClass D' = (Place.orderSystem hFΩ).divisorClass D ∧
      ∀ v ∈ D'.support, redPlace L ℓ h4 hℓL Q v ∉ B := by
  classical
  let kQ := ResidueFieldAt Q; let Ω := AlgebraicClosure ℚ
  let hFk := isFunctionField_y1FunctionField_of_charP kQ h4 hℓL
  have _ : Infinite (Place kQ (Y1FunctionField kQ L)) := Place.infinite hFk
  let redD : Divisor kQ (Y1FunctionField kQ L) := redDivisor L ℓ h4 hℓL Q D
  have hdeg_redD : Divisor.degree redD = 0 := (degree_redDivisor L ℓ h4 hℓL Q D).trans hD
  obtain ⟨W, hW⟩ := exists_isRiemannRochDivisor hFk isIntegrallyClosedIn_of_isAlgClosed
  set gk := genus kQ (Y1FunctionField kQ L)
  have hstep : ∀ j ≤ gk, ∃ S : Divisor kQ (Y1FunctionField kQ L), 0 ≤ S ∧
      (∀ w ∈ S.support, w ∉ B) ∧ Divisor.degree S = j ∧
      ∀ w ∈ B, Divisor.dim (W - (redD - WeilDivisor.ofPoint w) - S) ≤ gk - j := fun j ↦ by
    induction j with
    | zero =>
      intro _; refine ⟨0, le_rfl, by simp, by simp, fun w _ ↦ ?_⟩
      rw [sub_zero, Nat.sub_zero]
      have hdeg_neg : Divisor.degree (redD - WeilDivisor.ofPoint w) = -1 := by
        rw [Divisor.degree_sub, hdeg_redD, Divisor.degree_ofPoint,
          w.degree_eq_one_of_isAlgClosed_of_isFunctionField hFk, Nat.cast_one, zero_sub]
      have hdim0 : Divisor.dim (redD - WeilDivisor.ofPoint w) = 0 := by
        rw [Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hFk, Submodule.eq_bot_iff]
        intro f hf; by_contra hf0
        have hpos := Divisor.degree_nonneg
          ((mem_riemannRochSpace_units_iff hFk (z := Units.mk0 f hf0)).mp hf)
        rw [Divisor.degree_add, Divisor.degree_principal hFk, zero_add, hdeg_neg] at hpos; omega
      have hRR := Divisor.isRiemannRochDivisor_iff.mp hW (redD - WeilDivisor.ofPoint w); omega
    | succ j ih =>
      intro hj; obtain ⟨S, hS0, hSB, hSdeg, hSdim⟩ := ih (by omega)
      let badOf (w : Place kQ (Y1FunctionField kQ L)) :
          Finset (Place kQ (Y1FunctionField kQ L)) :=
        if hpos : 0 < Divisor.dim (W - (redD - WeilDivisor.ofPoint w) - S) then
          have hne := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hFk _).mp hpos
          (Divisor.principal hFk (Units.mk0 (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose
            (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose_spec.2) +
            (W - (redD - WeilDivisor.ofPoint w) - S)).support
        else ∅
      obtain ⟨P, hP⟩ := (B ∪ B.biUnion badOf).finite_toSet.exists_notMem
      have hPB : P ∉ B := fun h ↦ hP (Finset.mem_union_left _ h)
      refine ⟨S + WeilDivisor.ofPoint P, add_nonneg hS0 (WeilDivisor.ofPoint_nonneg P),
        fun u hu ↦ (Finset.mem_union.mp (Finsupp.support_add hu)).elim (hSB u) fun huP ↦
          (Finset.mem_singleton.mp (by rwa [WeilDivisor.support_ofPoint] at huP)) ▸ hPB,
        by rw [Divisor.degree_add, hSdeg, Divisor.degree_ofPoint,
          P.degree_eq_one_of_isAlgClosed_of_isFunctionField hFk, Nat.cast_one]; push_cast; ring,
        fun w hw ↦ ?_⟩
      by_cases hpos : 0 < Divisor.dim (W - (redD - WeilDivisor.ofPoint w) - S)
      · have hne := (Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hFk _).mp hpos
        let f := (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose
        have hf_mem := (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose_spec.1
        have hf0 := (Submodule.exists_mem_ne_zero_of_ne_bot hne).choose_spec.2
        have hPnot : P ∉ (Divisor.principal hFk (Units.mk0 f hf0) +
            (W - (redD - WeilDivisor.ofPoint w) - S)).support := fun hm ↦
          hP (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨w, hw, by
            dsimp only [badOf]; split_ifs with h; · exact hm
            · exact absurd hpos h⟩))
        have hlt : riemannRochSpace (W - (redD - WeilDivisor.ofPoint w) -
            (S + WeilDivisor.ofPoint P)) <
            riemannRochSpace (W - (redD - WeilDivisor.ofPoint w) - S) :=
          lt_of_le_of_ne (riemannRochSpace_mono (by
            rw [sub_add_eq_sub_sub]; exact sub_le_self _ (WeilDivisor.ofPoint_nonneg P)))
            fun heq ↦ by
              have hmem' : f ∈ riemannRochSpace
                  (W - (redD - WeilDivisor.ofPoint w) - (S + WeilDivisor.ofPoint P)) :=
                heq.symm ▸ hf_mem
              have hge := (mem_riemannRochSpace_units_iff hFk (z := Units.mk0 f hf0)).mp hmem' P
              rw [sub_add_eq_sub_sub, ← add_sub_assoc] at hge
              have h0 := Finsupp.notMem_support_iff.mp hPnot
              have hP1 : WeilDivisor.ofPoint P P = 1 := WeilDivisor.coeff_ofPoint_self P
              simp only [Finsupp.coe_sub, Pi.sub_apply, Finsupp.coe_zero, Pi.zero_apply,
                h0, hP1] at hge; omega
        have _ := finiteDimensional_riemannRochSpace hFk (W - (redD - WeilDivisor.ofPoint w) - S)
        have hfl := Submodule.finrank_lt_finrank_of_lt hlt
        have hw_dim := hSdim w hw; simp only [Divisor.dim_def] at hw_dim ⊢; omega
      · have hle := Divisor.dim_mono hFk (D := W - (redD - WeilDivisor.ofPoint w) -
          (S + WeilDivisor.ofPoint P)) (E := W - (redD - WeilDivisor.ofPoint w) - S) (by
            rw [sub_add_eq_sub_sub]; exact sub_le_self _ (WeilDivisor.ofPoint_nonneg P))
        omega
  obtain ⟨S, -, hSB, hSdeg, hSdim⟩ := hstep gk le_rfl
  let liftPt (w : Place kQ (Y1FunctionField kQ L)) := (redPlace_surjective L ℓ h4 hℓL Q w).choose
  let D_lift : Divisor Ω (Y1FunctionField Ω L) :=
    ∑ w ∈ S.support, S w • WeilDivisor.ofPoint (liftPt w)
  have hred_lift : redDivisor L ℓ h4 hℓL Q D_lift = S := by
    rw [map_sum (redDivisor L ℓ h4 hℓL Q)]; conv_rhs => rw [← Finsupp.sum_single S, Finsupp.sum]
    refine Finset.sum_congr rfl fun w _ ↦ by rw [map_zsmul, redDivisor_ofPoint,
      (redPlace_surjective L ℓ h4 hℓL Q w).choose_spec, WeilDivisor.single_eq_zsmul_ofPoint]
  have hlift_avoid : ∀ u ∈ D_lift.support, redPlace L ℓ h4 hℓL Q u ∉ B := fun u hu ↦ by
    have hsub : ∀ T : Finset (Place kQ (Y1FunctionField kQ L)), (∀ w ∈ T, w ∉ B) →
        ∀ z ∈ (∑ w ∈ T, S w • WeilDivisor.ofPoint (liftPt w)).support,
          redPlace L ℓ h4 hℓL Q z ∉ B :=
      fun T ↦ T.induction_on (by simp) fun a T ha ih hT z hz ↦ by
        rcases Finset.mem_union.mp (Finsupp.support_add (by rwa [Finset.sum_insert ha] at hz)) with
          h1 | h2
        · have hz_eq : z = liftPt a := Finset.mem_singleton.mp <| by
            rw [← WeilDivisor.support_ofPoint (liftPt a)]; exact Finsupp.support_smul h1
          rw [hz_eq, (redPlace_surjective L ℓ h4 hℓL Q a).choose_spec]
          exact hT a (Finset.mem_insert_self a T)
        · exact ih (fun w hw ↦ hT w (Finset.mem_insert_of_mem hw)) z h2
    exact hsub S.support hSB u hu
  have hdim_pos : 1 ≤ Divisor.dim (D + D_lift) := by
    have hrr := Divisor.degree_add_one_sub_genus_le_dim hFΩ (D + D_lift)
    have hgle : (genus Ω (Y1FunctionField Ω L) : ℤ) ≤ (gk : ℤ) :=
      Int.ofNat_le.mpr (genus_y1FunctionField_algClosure_le_residueFieldAt L ℓ h4 hℓL Q)
    rw [Divisor.degree_add, hD, zero_add, ← degree_redDivisor L ℓ h4 hℓL Q D_lift,
      hred_lift, hSdeg] at hrr
    exact Int.ofNat_le.mp (show ((1 : ℕ) : ℤ) ≤ (Divisor.dim (D + D_lift) : ℤ) by
      change (1 : ℤ) ≤ _; linarith)
  obtain ⟨f, hf_mem, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hFΩ _).mp hdim_pos)
  let uF : (Y1FunctionField Ω L)ˣ := Units.mk0 f hf0
  let E := Divisor.principal hFΩ uF + (D + D_lift)
  have hE0 : 0 ≤ E := (mem_riemannRochSpace_units_iff hFΩ (z := uF)).mp hf_mem
  have hE_avoid : ∀ u ∈ E.support, redPlace L ℓ h4 hℓL Q u ∉ B := fun u hu hmemB ↦ by
    set w := redPlace L ℓ h4 hℓL Q u
    have hu_pos : 0 < E u := lt_of_le_of_ne (hE0 u) (Ne.symm (Finsupp.mem_support_iff.mp hu))
    have hE_ge : WeilDivisor.ofPoint u ≤ E := fun x ↦ by
      change WeilDivisor.coeff (WeilDivisor.ofPoint u) x ≤ WeilDivisor.coeff E x
      by_cases hx : x = u
      · subst hx; rw [WeilDivisor.coeff_ofPoint_self]; change 1 ≤ E x; omega
      · rw [WeilDivisor.coeff_ofPoint_of_ne hx]; exact hE0 x
    have hred_ge := redDivisor_nonneg L ℓ h4 hℓL Q (sub_nonneg.mpr hE_ge)
    obtain ⟨g_add, hg_add⟩ := (WeilDivisor.OrderSystem.mem_principalSubgroup _).mp
      (redDivisor_principal L ℓ h4 hℓL Q hFΩ hFk uF)
    let u_bar : (Y1FunctionField kQ L)ˣ := Additive.toMul g_add
    have hmem_rr : (u_bar : Y1FunctionField kQ L) ∈
        riemannRochSpace (redD + S - WeilDivisor.ofPoint w) :=
      (mem_riemannRochSpace_units_iff hFk (z := u_bar)).mpr <| by
        rw [(redDivisor L ℓ h4 hℓL Q).map_sub, redDivisor_ofPoint] at hred_ge
        have haddE : redDivisor L ℓ h4 hℓL Q E = Divisor.principal hFk u_bar + (redD + S) := by
          dsimp only [E]; rw [(redDivisor L ℓ h4 hℓL Q).map_add, (redDivisor L ℓ h4 hℓL Q).map_add,
            ← (Divisor.principalDivisor_eq hFk g_add).symm.trans hg_add, hred_lift]
        rwa [haddE, add_sub_assoc] at hred_ge
    have hdim_w : Divisor.dim (redD + S - WeilDivisor.ofPoint w) = 0 := by
      have hRR := Divisor.isRiemannRochDivisor_iff.mp hW (redD + S - WeilDivisor.ofPoint w)
      have hdeg_w : Divisor.degree (redD + S - WeilDivisor.ofPoint w) = gk - 1 := by
        simp [Divisor.degree_sub, Divisor.degree_add, hdeg_redD, hSdeg, Divisor.degree_ofPoint,
          w.degree_eq_one_of_isAlgClosed_of_isFunctionField hFk]
      have h0 : Divisor.dim (W - (redD - WeilDivisor.ofPoint w) - S) = 0 := by
        have := hSdim w hmemB; omega
      rw [show W - (redD + S - WeilDivisor.ofPoint w) = W - (redD - WeilDivisor.ofPoint w) - S
        by abel, h0, hdeg_w] at hRR; omega
    exact u_bar.ne_zero (by rwa [(Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hFk _).mp
      hdim_w] at hmem_rr)
  refine ⟨E - D_lift, ?_, fun u hu ↦
    (Finset.mem_union.mp (Finsupp.support_sub hu)).elim (hE_avoid u) (hlift_avoid u)⟩
  rw [show E - D_lift = D + Divisor.principal hFΩ uF by dsimp only [E]; abel, map_add,
    show Divisor.principal hFΩ uF = (Place.orderSystem hFΩ).principalDivisor (Additive.ofMul uF)
      from (Divisor.principalDivisor_eq hFΩ (Additive.ofMul uF)).symm,
    WeilDivisor.OrderSystem.divisorClass_principalDivisor, add_zero]
end GoodReductionMovingLemma
end PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.IgusaCongruenceClosure
