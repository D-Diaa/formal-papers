/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.NumberTheory.ModularForms.DiamondOperators
public import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Eigenvector
public import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
public import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Weight
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GaussSum
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.Algebra.Module.ZLattice.Basic
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation
import TauCeti.Algebra.Module.ZLattice.Scaling
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.FractionalIdeal.Basic
import Mathlib.RingTheory.FractionalIdeal.Norm
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.RamificationInertia.Inertia
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.LinearAlgebra.FreeModule.IdealQuotient
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.Analysis.Complex.UpperHalfPlane.FunctionsBoundedAtInfty
import Mathlib.NumberTheory.ModularForms.BoundedAtCusp
import Mathlib.NumberTheory.Divisors
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.Span
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.NumberTheory.NumberField.Quadratic.Splitting
import TauCeti.NumberTheory.NumberField.Units.Dirichlet
import TauCeti.NumberTheory.NumberField.Units.Torsion
import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Values
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Character
import TauCeti.Algebra.Module.ZLattice.Level
import TauCeti.Algebra.Module.ZLattice.SignedDiscriminant
import TauCeti.Algebra.Module.ZLattice.GaussSum
import TauCeti.Algebra.Module.ZLattice.Shell
import TauCeti.Algebra.Module.ZLattice.Summable
import TauCeti.Algebra.Module.ZLattice.Quotient
import TauCeti.RingTheory.Ideal.Norm.AbsNorm
import TauCeti.RingTheory.DedekindDomain.Ideal.Basic
import TauCeti.RingTheory.DedekindDomain.Ideal.Away
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Basic
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.NumberTheory.ModularForms.Cusps.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Basic
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Translation
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Cusp
import TauCeti.NumberTheory.ModularForms.ThetaSeries.CosetSplitting
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GaussSum
import TauCeti.NumberTheory.ModularForms.ThetaSeries.QExpansion
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.NumberTheory.ArithmeticFunction.PrimeRecurrence
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Basic
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassMellin
import PaperLib.NumberTheory.ModularForms.IdealRayLattice

/-!
# Binary Ray-Class Theta Series for Imaginary Quadratic Fields

This module constructs weight-one cuspidal Hecke eigenforms attached to non-quadratic primitive
ray-class characters of imaginary quadratic number fields whose finite-part character is trivial
on rational integers coprime to the norm of the finite conductor, via scaled ideal-ray lattices
and their theta series.

## Main results

- `PaperLib.ModularForm.exists_cuspForm_of_primitiveRayClassCharacter`: existence of a nonzero
  weight-one cuspidal Hecke eigenform whose `q`-expansion matches the norm coefficients of a
  non-quadratic primitive ray-class character of an imaginary quadratic field whose finite-part
  character is trivial on rational integers coprime to the norm of the finite conductor.
- `PaperLib.ModularForm.exists_complexLattice_decomp_of_primitiveRayClassCharacter`: finite
  complex-lattice coset decomposition for the norm coefficients of any primitive ray-class
  character of an imaginary quadratic field.

## References

- E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. 97, 210–242.
- T. Miyake (1989), *Modular Forms*, Springer, §4.8.
-/

public section

open scoped ModularForm

namespace PaperLib.ModularForm

open Complex Filter NumberField NumberField.mixedEmbedding NumberField.InfinitePlace
open TauCeti.NumberField.mixedEmbedding TauCeti.GlobalNumberFields TauCeti.LFunctions
open Matrix.SpecialLinearGroup CongruenceSubgroup
open scoped ComplexConjugate Manifold MatrixGroups nonZeroDivisors Pointwise Real
open scoped RealInnerProductSpace Topology UpperHalfPlane

attribute [local instance 10] Classical.propDecidable

section Helpers

@[instance_reducible]
private noncomputable def classGroupFintype (F : Type*) [Field F] [NumberField F] :
    Fintype (ClassGroup (𝓞 F)) := by
  classical
  exact Fintype.ofFinite _

variable {F : Type*} [Field F] [NumberField F]

/-! ### Section C: Binary ray-class theta series and Nebentypus modularity -/

private noncomputable abbrev rayThetaLevel (ψ : PrimitiveRayClassCharacter F) : ℕ :=
  (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart

private lemma neZero_rayThetaLevel (hFdisc : NumberField.discr F < 0)
    (ψ : PrimitiveRayClassCharacter F) : NeZero (rayThetaLevel ψ) :=
  ⟨mul_ne_zero (Int.natAbs_ne_zero.mpr hFdisc.ne)
    (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)⟩

private noncomputable def rayThetaDirChar (hFdeg : Module.finrank ℚ F = 2)
    (ψ : PrimitiveRayClassCharacter F) : DirichletCharacter ℤ (rayThetaLevel ψ) :=
  DirichletCharacter.changeLevel (dvd_mul_right _ _)
    (TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr F)
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg))

private noncomputable def rayThetaDirCharC (hFdeg : Module.finrank ℚ F = 2)
    (ψ : PrimitiveRayClassCharacter F) : DirichletCharacter ℂ (rayThetaLevel ψ) :=
  (rayThetaDirChar hFdeg ψ).ringHomComp (Int.castRingHom ℂ)

private noncomputable def rayThetaUnitChar (hFdeg : Module.finrank ℚ F = 2)
    (ψ : PrimitiveRayClassCharacter F) : (ZMod (rayThetaLevel ψ))ˣ →* ℂˣ :=
  (rayThetaDirCharC hFdeg ψ).toUnitHom

@[instance_reducible]
private noncomputable def quotFiniteFintype (ψ : PrimitiveRayClassCharacter F) :
    Fintype (𝓞 F ⧸ ψ.conductor.finitePart) := by
  classical
  let _ : Finite (𝓞 F ⧸ ψ.conductor.finitePart) :=
    Ideal.finiteQuotientOfFreeOfNeBot ψ.conductor.finitePart ψ.conductor.finitePart_ne_bot
  exact Fintype.ofFinite _

private noncomputable def rayThetaFun (ψ : PrimitiveRayClassCharacter F) (τ : ℍ) : ℂ :=
  let _ := classGroupFintype F
  let _ := quotFiniteFintype ψ
  (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
    ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
      ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
        ZLattice.thetaCoset (rayLattC ψ C) (cosetLiftVec (rayRep_sup_eq_top ψ C) q) τ

private lemma rayThetaFun_slash_eq (ψ : PrimitiveRayClassCharacter F) (A : SL(2, ℤ)) (τ : ℍ) :
    let _ := classGroupFintype F
    let _ := quotFiniteFintype ψ
    (rayThetaFun ψ ∣[(1 : ℤ)] A) τ = (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
      ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
        ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
          (ZLattice.thetaCoset (rayLattC ψ C) (cosetLiftVec (rayRep_sup_eq_top ψ C) q)
            ∣[(1 : ℤ)] A) τ := by
  intro _ _; simp only [ModularForm.SL_slash_apply, rayThetaFun, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]

private lemma rayThetaFun_slash_T (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) :
    rayThetaFun ψ ∣[(1 : ℤ)] ModularGroup.T = rayThetaFun ψ := by
  classical
  ext τ; rw [rayThetaFun_slash_eq]; dsimp only [rayThetaFun]; congr 1
  refine Finset.sum_congr rfl fun C _ => ?_; congr 1
  refine Finset.sum_congr rfl fun q _ => ?_
  have hEven := isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  have hdual := cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    (rayRep_sup_eq_top ψ C) q
  rw [hEven.thetaCoset_slash_T hdual (1 : ℤ)]
  obtain ⟨m, hm⟩ := cosetLiftVec_norm_sq_even hFdeg hFdisc (rayRep_ne_bot ψ C)
    (rayRep_sup_eq_top ψ C) q
  have hexp : cexp (π * I * ((‖cosetLiftVec (rayRep_sup_eq_top ψ C) q‖ ^ 2 : ℝ) : ℂ)) = 1 := by
    rw [hm]; push_cast; rw [show π * I * (2 * (m : ℂ)) = (m : ℂ) * (2 * π * I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [Pi.smul_apply, smul_eq_mul, hexp, one_mul]

private lemma rayThetaDirCharC_neg_one (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) :
    rayThetaDirCharC hFdeg ψ (-1) = (-1 : ℂ) ^ (1 : ℤ) := by
  change ((rayThetaDirChar hFdeg ψ (-1) : ℤ) : ℂ) = (-1 : ℂ) ^ (1 : ℤ)
  rw [← Int.cast_one, ← Int.cast_neg, rayThetaDirChar,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right _ _)
      isCoprime_one_left.neg_left, Int.cast_neg, Int.cast_one,
    TauCeti.Multiquadratic.fundamentalDiscriminantChar_neg_one,
    Int.sign_eq_neg_one_iff_neg.mpr hFdisc]; simp

private lemma isCoprime_entries_of_mem_Gamma0 {N : ℕ} {B : SL(2, ℤ)} (hB : B ∈ Gamma0 N) :
    IsCoprime (B 0 0) (N : ℤ) ∧ IsCoprime (B 1 1) (N : ℤ) ∧ IsCoprime (B 0 0) (B 1 0) := by
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have := B.prop; rwa [Matrix.det_fin_two] at this
  obtain ⟨k, hk⟩ := mem_Gamma0_iff_dvd.mp hB
  refine ⟨⟨B 1 1, -B 0 1 * k, ?_⟩, ⟨B 0 0, -B 0 1 * k, ?_⟩, ⟨B 1 1, -B 0 1, ?_⟩⟩
  · linear_combination hdet + B 0 1 * hk
  · linear_combination hdet + B 0 1 * hk
  · linear_combination hdet

private lemma rayThetaDirCharC_intCast_eq_jacobiSym (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F))
    {B : SL(2, ℤ)} (hB : B ∈ Gamma0 (rayThetaLevel ψ)) (hB00 : 0 < B 0 0) (hBodd : Odd (B 0 0)) :
    rayThetaDirCharC hFdeg ψ (B 1 1 : ℤ) =
      (jacobiSym (ZLattice.signedDiscr (rayLattC ψ C)) (B 0 0).natAbs : ℂ) := by
  classical
  let a : ℕ := (B 0 0).natAbs
  have ha : (a : ℤ) = B 0 0 := Int.natAbs_of_nonneg hB00.le
  have haodd : Odd a := Nat.odd_iff.mpr <| by have h1 := Int.odd_iff.mp hBodd; omega
  obtain ⟨hcop0, hcop1, _⟩ := isCoprime_entries_of_mem_Gamma0 hB
  have hNcast : (rayThetaLevel ψ : ℤ) =
      ((NumberField.discr F).natAbs : ℤ) * (Ideal.absNorm ψ.conductor.finitePart : ℤ) :=
    Nat.cast_mul _ _
  have hcop_fa : IsCoprime (Ideal.absNorm ψ.conductor.finitePart : ℤ) a := by
    rw [ha]; rw [hNcast] at hcop0; exact (hcop0.of_mul_right_right).symm
  have hdet : B 0 0 * B 1 1 - B 0 1 * B 1 0 = 1 := by
    have := B.prop; rwa [Matrix.det_fin_two] at this
  obtain ⟨k, hk⟩ := mem_Gamma0_iff_dvd.mp hB
  have hmod1 : ((a : ZMod (NumberField.discr F).natAbs) *
      (B 1 1 : ZMod (NumberField.discr F).natAbs)) = 1 := by
    have hdiff : (a : ℤ) * B 1 1 - 1 = B 0 1 * (Ideal.absNorm ψ.conductor.finitePart : ℤ) * k *
        ((NumberField.discr F).natAbs : ℤ) := by
      rw [ha]; rw [hNcast] at hk; linear_combination hdet + B 0 1 * hk
    have hz : (((a : ℤ) * B 1 1 - 1 : ℤ) : ZMod (NumberField.discr F).natAbs) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
        ⟨B 0 1 * (Ideal.absNorm ψ.conductor.finitePart : ℤ) * k, by linear_combination hdiff⟩
    push_cast at hz; exact sub_eq_zero.mp hz
  let χD := TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr F)
    (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg)
  have hχmul : χD (a : ℤ) * χD (B 1 1 : ℤ) = 1 := by
    rw [← map_mul, ← Int.cast_mul]; convert (map_one χD : χD 1 = 1) using 2; push_cast; exact hmod1
  have hχeq : χD (a : ℤ) = χD (B 1 1 : ℤ) := by
    rcases TauCeti.Multiquadratic.fundamentalDiscriminantChar_isQuadratic
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg) (a : ZMod _) with h | h | h
    · exfalso
      have ha0 : χD (a : ℤ) = 0 := by rw [← Int.cast_natCast a] at h; exact h
      rw [ha0, zero_mul] at hχmul; exact zero_ne_one hχmul
    · have ha1 : χD (a : ℤ) = 1 := by rw [← Int.cast_natCast a] at h; exact h
      rw [ha1] at hχmul ⊢; linear_combination -hχmul
    · have ha1 : χD (a : ℤ) = -1 := by rw [← Int.cast_natCast a] at h; exact h
      rw [ha1] at hχmul ⊢; linear_combination hχmul
  change ((rayThetaDirChar hFdeg ψ (B 1 1 : ℤ) : ℤ) : ℂ) = _
  rw [rayThetaDirChar, DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right _ _) hcop1,
    signedDiscr_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot,
    mul_comm, jacobiSym.mul_left,
    jacobiSym.sq_one' (show ((Ideal.absNorm ψ.conductor.finitePart : ℕ) : ℤ).gcd ↑a = 1 from by
      rw [Int.gcd_natCast_natCast]
      exact Nat.Coprime.gcd_eq_one (by
        simpa only [Int.natAbs_natCast] using Int.isCoprime_iff_nat_coprime.mp hcop_fa)),
    one_mul,
    ← TauCeti.Multiquadratic.fundamentalDiscriminantChar_natCast_eq_jacobiSym
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg) haodd]
  change ((χD (B 1 1 : ℤ) : ℤ) : ℂ) = ((χD (a : ℤ) : ℤ) : ℂ); rw [hχeq]

private lemma rayThetaFun_slash_Gamma0 (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1)
    {A : SL(2, ℤ)} (hA : A ∈ Gamma0 (rayThetaLevel ψ)) :
    rayThetaFun ψ ∣[(1 : ℤ)] A = rayThetaDirCharC hFdeg ψ (A 1 1 : ℤ) • rayThetaFun ψ := by
  classical
  refine TauCeti.ModularForm.slash_eq_smul_of_mem_Gamma0_of_pos_odd
    (rayThetaDirCharC_neg_one hFdeg hFdisc ψ) (rayThetaFun_slash_T hFdeg hFdisc ψ) ?_ hA
  intro B hB hB10 hB00 hBodd
  let a : ℕ := (B 0 0).natAbs; let c : ℕ := (B 1 0).natAbs
  have ha : (a : ℤ) = B 0 0 := Int.natAbs_of_nonneg hB00.le
  have hc : B 1 0 = (c : ℤ) := (Int.natAbs_of_nonneg hB10.le).symm
  have _ : NeZero c := ⟨by omega⟩
  have haodd : Odd a := Nat.odd_iff.mpr <| by have h1 := Int.odd_iff.mp hBodd; omega
  obtain ⟨hcop0, _, hcop01⟩ := isCoprime_entries_of_mem_Gamma0 hB
  have hac : a.Coprime c := Int.isCoprime_iff_nat_coprime.mp (ha.symm ▸ hcop01)
  have hcN : rayThetaLevel ψ ∣ c := Int.ofNat_dvd.mp (hc ▸ mem_Gamma0_iff_dvd.mp hB)
  have hNcast : (rayThetaLevel ψ : ℤ) =
      ((NumberField.discr F).natAbs : ℤ) * (Ideal.absNorm ψ.conductor.finitePart : ℤ) :=
    Nat.cast_mul _ _
  have hcop_af : IsCoprime (B 0 0) (Ideal.absNorm ψ.conductor.finitePart : ℤ) := by
    rw [hNcast] at hcop0; exact hcop0.of_mul_right_right
  let u : (𝓞 F ⧸ ψ.conductor.finitePart)ˣ := (isUnit_intCast_of_isCoprime_absNorm hcop_af).unit
  have hψu : finiteMulChar ψ.character (u : 𝓞 F ⧸ ψ.conductor.finitePart) = 1 :=
    hψ_int (B 0 0) hcop_af
  have hdim : Module.finrank ℝ (euclidean.mixedSpace F) = 2 * 1 := by rw [euclidean.finrank, hFdeg]
  let _ := classGroupFintype F
  let _ := quotFiniteFintype ψ
  ext τ; rw [rayThetaFun_slash_eq]; simp only [Pi.smul_apply, smul_eq_mul]; dsimp only [rayThetaFun]
  rw [mul_left_comm]; congr 1; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_
  rw [mul_left_comm]; congr 1
  let _ := discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  let _ := isZLattice_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  have hEven := isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  have hNc : ZLattice.level (rayLattC ψ C) ∣ c :=
    (level_rayLatt_dvd hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot).trans hcN
  have hga := hEven.normalized_gaussSum_eq_jacobiSym hdim haodd hNc hac
  rw [← ZLattice.signedDiscr_of_finrank_eq _ hdim,
    ← rayThetaDirCharC_intCast_eq_jacobiSym hFdeg hFdisc ψ C hB hB00 hBodd] at hga
  rw [Finset.mul_sum]
  calc ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
        (ZLattice.thetaCoset (rayLattC ψ C) (cosetLiftVec (rayRep_sup_eq_top ψ C) q) ∣[(1 : ℤ)] B)
          τ
      = ∑ q, rayThetaDirCharC hFdeg ψ (B 1 1 : ℤ) * (finiteMulChar ψ.character
          ((u : 𝓞 F ⧸ ψ.conductor.finitePart) * q) * ZLattice.thetaCoset (rayLattC ψ C)
          (cosetLiftVec (rayRep_sup_eq_top ψ C) ((u : 𝓞 F ⧸ ψ.conductor.finitePart) * q)) τ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        have hdual := cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C)
          ψ.conductor.finitePart_ne_bot (rayRep_sup_eq_top ψ C) q
        have hslash := hEven.thetaCoset_slash_eq_gaussSum_smul hdim B hc hNc ⟨_, hdual⟩
        obtain ⟨m, hm⟩ := cosetLiftVec_norm_sq_even hFdeg hFdisc (rayRep_ne_bot ψ C)
          (rayRep_sup_eq_top ψ C) q
        have hexp : cexp (2 * π * I * ((B 0 0 * B 0 1 *
            ‖cosetLiftVec (rayRep_sup_eq_top ψ C) q‖ ^ 2 / 2 : ℝ) : ℂ)) = 1 := by
          rw [hm]; push_cast
          rw [show 2 * π * I * ((B 0 0 : ℂ) * B 0 1 * (2 * m) / 2) =
            ((B 0 0 * B 0 1 * m : ℤ) : ℂ) * (2 * π * I) by push_cast; ring]
          exact Complex.exp_int_mul_two_pi_mul_I _
        have hth := congrFun (ZLattice.thetaCoset_eq_of_sub_mem (rayLattC ψ C)
          (intCast_smul_cosetLiftVec_sub_mem (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
            (rayRep_sup_eq_top ψ C) (B 0 0) q)) τ
        have hψq : finiteMulChar ψ.character ((u : 𝓞 F ⧸ ψ.conductor.finitePart) * q) =
            finiteMulChar ψ.character q := by rw [map_mul, hψu, one_mul]
        have hslash_τ : (ZLattice.thetaCoset (rayLattC ψ C)
              (cosetLiftVec (rayRep_sup_eq_top ψ C) q) ∣[(1 : ℤ)] B) τ =
            ((-I) ^ 1 * ((c : ℂ) ^ 1)⁻¹ *
                (ZLattice.covolume (rayLattC ψ C) MeasureTheory.volume : ℂ)⁻¹ *
                ZLattice.gaussSum (rayLattC ψ C) hEven (B 0 0) c *
                cexp (2 * π * I * ((B 0 0 * B 0 1 *
                  ‖cosetLiftVec (rayRep_sup_eq_top ψ C) q‖ ^ 2 / 2 : ℝ) : ℂ))) *
              ZLattice.thetaCoset (rayLattC ψ C)
                (B 0 0 • cosetLiftVec (rayRep_sup_eq_top ψ C) q) τ :=
          congrFun hslash τ
        have hu_eq : ((B 0 0 : ℤ) : 𝓞 F ⧸ ψ.conductor.finitePart) = u :=
          (IsUnit.unit_spec (isUnit_intCast_of_isCoprime_absNorm hcop_af)).symm
        rw [hslash_τ]; simp only [pow_one] at hga ⊢
        rw [hth, hu_eq, hψq, hexp, mul_one, ← ha, hga]; ring
    _ = _ := Fintype.sum_equiv (MulAction.toPerm u) _ _ fun q => by
          simp [MulAction.toPerm_apply, Units.smul_def]

private lemma rayThetaFun_slash_Gamma1 (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1)
    {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma1 (rayThetaLevel ψ)) :
    rayThetaFun ψ ∣[(1 : ℤ)] γ = rayThetaFun ψ := by
  have h0 := rayThetaFun_slash_Gamma0 hFdeg hFdisc ψ hψ_int (mem_Gamma1_iff.mp hγ).1
  rwa [(mem_Gamma1_iff.mp hγ).2, map_one, one_smul] at h0

/-! ### Section D: Cuspidality at all cusps -/

private lemma isZeroAtImInfty_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, UpperHalfPlane.IsZeroAtImInfty (g i)) :
    UpperHalfPlane.IsZeroAtImInfty (fun τ => ∑ i ∈ s, g i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter]
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private lemma isZeroAtImInfty_const_smul (c : ℂ) {f : ℍ → ℂ}
    (hf : UpperHalfPlane.IsZeroAtImInfty f) : UpperHalfPlane.IsZeroAtImInfty (fun τ => c * f τ)
      := by
  simpa [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter] using hf.const_mul c

private lemma isZeroAtImInfty_rayThetaFun (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (hψ1 : ψ.character ≠ 1) :
    UpperHalfPlane.IsZeroAtImInfty (rayThetaFun ψ) := by
  classical
  let _ := classGroupFintype F
  let _ := quotFiniteFintype ψ
  let _ (C : ClassGroup (𝓞 F)) :=
    discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  by_cases hftop : ψ.conductor.finitePart = ⊤
  · have hsub : Subsingleton (𝓞 F ⧸ ψ.conductor.finitePart) := by
      rw [← not_nontrivial_iff_subsingleton, Ideal.Quotient.nontrivial_iff]; exact not_not.mpr hftop
    obtain ⟨η₀, hη₀⟩ := (exists_induced_eq_iff_of_infinitePart_eq (Modulus.one_dvd ψ.conductor)
      ((infPart_empty hFdeg hFdisc (Modulus.one F)).trans
        (infPart_empty hFdeg hFdisc ψ.conductor).symm) ψ.character).mpr fun u _ => by
      rw [Subsingleton.elim u 1, map_one]
    have hη₀_ne : η₀ ≠ 1 := fun h => hψ1 (by rw [← hη₀, h, map_one])
    have hψsum : ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ = 0 := by
      have hval (C : ClassGroup (𝓞 F)) :
          ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ =
            ((η₀ (oneEquivClassGroup.symm C) : ℂˣ) : ℂ) := by
        rw [← hη₀, RayClassCharacter.onIdeals_induced, RayClassCharacter.onIdeals_apply,
          rayRep_def, rayClassIdealRep_spec]
        simp only [map_inv, Units.val_inv_eq_inv_val, inv_inv]
      simp_rw [hval]
      obtain ⟨c₀, hc₀⟩ : ∃ c₀ : RayClassGroup (Modulus.one F), η₀ c₀ ≠ 1 := by
        by_contra hc; push Not at hc; exact hη₀_ne (MonoidHom.ext hc)
      let C₀ : ClassGroup (𝓞 F) := oneEquivClassGroup c₀
      have hmul : ((η₀ c₀ : ℂˣ) : ℂ) * ∑ C : ClassGroup (𝓞 F),
          ((η₀ (oneEquivClassGroup.symm C) : ℂˣ) : ℂ) =
          ∑ C : ClassGroup (𝓞 F), ((η₀ (oneEquivClassGroup.symm C) : ℂˣ) : ℂ) := by
        rw [Finset.mul_sum]
        calc ∑ C, ((η₀ c₀ : ℂˣ) : ℂ) * ((η₀ (oneEquivClassGroup.symm C) : ℂˣ) : ℂ)
            = ∑ C, ((η₀ (oneEquivClassGroup.symm (C₀ * C)) : ℂˣ) : ℂ) := by
              refine Finset.sum_congr rfl fun C _ => ?_
              rw [map_mul, MulEquiv.symm_apply_apply, map_mul, Units.val_mul]
          _ = _ := Fintype.sum_equiv (Equiv.mulLeft C₀) _ _ fun _ => rfl
      have hne0 : ((η₀ c₀ : ℂˣ) : ℂ) - 1 ≠ 0 :=
        sub_ne_zero.mpr (by simpa [Units.val_one] using Units.val_injective.ne hc₀)
      exact mul_left_cancel₀ hne0 (by linear_combination hmul)
    have hmk0 : finiteMulChar ψ.character (0 : 𝓞 F ⧸ ψ.conductor.finitePart) = 1 := by
      rw [Subsingleton.elim (0 : 𝓞 F ⧸ ψ.conductor.finitePart) 1, map_one]
    have heq : rayThetaFun ψ = fun τ => (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
        ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
          (ZLattice.thetaSeries (rayLattC ψ C) τ - 1) := by
      ext τ; dsimp only [rayThetaFun]; congr 1
      calc ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
            ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
              ZLattice.thetaCoset (rayLattC ψ C) (cosetLiftVec (rayRep_sup_eq_top ψ C) q) τ
          = ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
              ZLattice.thetaSeries (rayLattC ψ C) τ := by
            refine Finset.sum_congr rfl fun C _ => ?_; congr 1
            rw [Fintype.sum_subsingleton _ (0 : 𝓞 F ⧸ ψ.conductor.finitePart), hmk0, one_mul,
              ZLattice.thetaCoset_of_mem (rayLattC ψ C)
                ((cosetLiftVec_mem_rayLatt_iff (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
                  (rayRep_sup_eq_top ψ C) 0).mpr rfl)]
        _ = _ := by simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hψsum, sub_zero]
    rw [heq]; refine isZeroAtImInfty_const_smul _ (isZeroAtImInfty_sum _ _ fun C _ =>
      isZeroAtImInfty_const_smul _ ?_)
    simpa [UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter, sub_self] using
      (ZLattice.tendsto_thetaSeries_atImInfty (rayLattC ψ C)).sub_const 1
  · refine isZeroAtImInfty_const_smul _ (isZeroAtImInfty_sum _ _ fun C _ =>
      isZeroAtImInfty_const_smul _ (isZeroAtImInfty_sum _ _ fun q _ => ?_))
    by_cases hq : q = 0
    · subst hq
      have _ : Nontrivial (𝓞 F ⧸ ψ.conductor.finitePart) := Ideal.Quotient.nontrivial_iff.mpr hftop
      simp [MulChar.map_zero, UpperHalfPlane.IsZeroAtImInfty, ZeroAtFilter]
    · exact isZeroAtImInfty_const_smul _ (ZLattice.isZeroAtImInfty_thetaCoset (rayLattC ψ C)
        (mt (cosetLiftVec_mem_rayLatt_iff (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
          (rayRep_sup_eq_top ψ C) q).mp hq))

private lemma isZeroAtImInfty_rayThetaTail (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (C : ClassGroup (𝓞 F))
    (q : 𝓞 F ⧸ ψ.conductor.finitePart) (A : SL(2, ℤ)) {c : ℕ} (_hc0 : c ≠ 0)
    [DiscreteTopology (rayLattC ψ C)] [IsZLattice ℝ (rayLattC ψ C)] [NeZero c]
    [DecidableEq (ZLattice.dual (rayLattC ψ C))] :
    let hEven := isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    let γ : ZLattice.dual (rayLattC ψ C) := ⟨cosetLiftVec (rayRep_sup_eq_top ψ C) q,
      cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
        (rayRep_sup_eq_top ψ C) q⟩
    UpperHalfPlane.IsZeroAtImInfty fun τ => ∑' m : ZLattice.dual (rayLattC ψ C),
      if m = 0 then 0 else
        cexp (2 * π * I * (((A 0 0 * ‖(γ : euclidean.mixedSpace F)‖ ^ 2 / 2 +
            ⟪(γ : euclidean.mixedSpace F), (m : euclidean.mixedSpace F)⟫) / c : ℝ) : ℂ)) *
          ZLattice.gaussSumTwisted (rayLattC ψ C) hEven (A 0 0) c (A 0 0 • γ + m) *
          cexp (2 * π * I * ((A 1 1 * ‖(m : euclidean.mixedSpace F)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          cexp (π * I * (‖(m : euclidean.mixedSpace F)‖ ^ 2 : ℝ) * τ) := by
  classical
  intro hEven γ
  let M : ℝ := Fintype.card (rayLattC ψ C ⧸ ((c : ℝ) • rayLattC ψ C).submoduleOf (rayLattC ψ C))
  have hMpos : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  let w (m : ZLattice.dual (rayLattC ψ C)) : ℂ :=
    (M : ℂ)⁻¹ * if m = 0 then 0 else
      cexp (2 * π * I * (((A 0 0 * ‖(γ : euclidean.mixedSpace F)‖ ^ 2 / 2 +
          ⟪(γ : euclidean.mixedSpace F), (m : euclidean.mixedSpace F)⟫) / c : ℝ) : ℂ)) *
        ZLattice.gaussSumTwisted (rayLattC ψ C) hEven (A 0 0) c (A 0 0 • γ + m) *
        cexp (2 * π * I * ((A 1 1 * ‖(m : euclidean.mixedSpace F)‖ ^ 2 / (2 * c) : ℝ) : ℂ))
  have hexp1 (r : ℝ) : ‖cexp (2 * π * I * (r : ℂ))‖ = 1 := by
    rw [show 2 * (π : ℂ) * I * (r : ℂ) = ((2 * π * r : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hw : ∀ m, ‖w m‖ ≤ 1 := fun m => by
    dsimp [w]; split_ifs with hm
    · simp
    · rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMpos.le,
        norm_mul, norm_mul, hexp1, hexp1, one_mul, mul_one]
      exact (inv_mul_le_iff₀ hMpos).mpr (by
        simpa only [mul_one] using ZLattice.norm_gaussSumTwisted_le hEven (A 0 0) c
          (A 0 0 • γ + m))
  have hs := ZLattice.summable_exp_neg_mul_norm_add_sq (ZLattice.dual (rayLattC ψ C))
    (c := π * 1) (by positivity) 0
  have ht := ZLattice.tendsto_tsum_mul_thetaTerm_atImInfty (ZLattice.dual (rayLattC ψ C)) 0 w hw hs
  have ht0 : Tendsto (fun τ : ℍ => ∑' v : ZLattice.dual (rayLattC ψ C),
      w v * cexp (π * I * (‖(0 : euclidean.mixedSpace F) + v‖ ^ 2 : ℝ) * τ))
      UpperHalfPlane.atImInfty (𝓝 0) := by
    convert ht using 2
    symm
    exact (tsum_congr fun v => by
      split_ifs with hv
      · have hv0 : v = 0 := Subtype.ext (by simpa using hv)
        dsimp only [w]; simp [hv0]
      · rfl).trans tsum_zero
  have ht1 : Tendsto (fun τ : ℍ => (M : ℂ) * ∑' v : ZLattice.dual (rayLattC ψ C),
      w v * cexp (π * I * (‖(0 : euclidean.mixedSpace F) + v‖ ^ 2 : ℝ) * τ))
      UpperHalfPlane.atImInfty (𝓝 0) := by
    simpa only [mul_zero] using ht0.const_mul (M : ℂ)
  refine ht1.congr fun τ => ?_
  rw [← tsum_mul_left]; refine tsum_congr fun m => ?_
  dsimp only [w]; split_ifs with hm <;> simp [M, mul_assoc]

private lemma isZeroAtImInfty_rayThetaFun_slash (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F) (hψ2 : ψ.character ^ 2 ≠
      1)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1)
    (A : SL(2, ℤ)) : UpperHalfPlane.IsZeroAtImInfty (rayThetaFun ψ ∣[(1 : ℤ)] A) := by
  classical
  have hψ1 : ψ.character ≠ 1 :=
    fun h => hψ2 (by apply MonoidHom.ext; intro c; simp [h])
  wlog hA10 : 0 ≤ A 1 0 generalizing A
  · rw [show rayThetaFun ψ ∣[(1 : ℤ)] A = (-1 : ℂ) • (rayThetaFun ψ ∣[(1 : ℤ)] (-A)) by
      rw [TauCeti.ModularForm.SL_slash_neg, smul_smul]; simp]
    exact isZeroAtImInfty_const_smul _ (this (-A) (by change 0 ≤ -A 1 0; omega))
  rcases eq_or_lt_of_le hA10 with h0 | hpos
  · exact (isZeroAtImInfty_rayThetaFun hFdeg hFdisc ψ hψ1).slash _ (by simpa using h0.symm)
  · let c : ℕ := (A 1 0).natAbs
    have hc : A 1 0 = (c : ℤ) := (Int.natAbs_of_nonneg hpos.le).symm
    have hc0 : c ≠ 0 := by omega
    have _ : NeZero c := ⟨hc0⟩
    have hdim : Module.finrank ℝ (euclidean.mixedSpace F) = 2 * 1 := by
      rw [euclidean.finrank, hFdeg]
    let _ := classGroupFintype F
    let _ := quotFiniteFintype ψ
    let _ (C : ClassGroup (𝓞 F)) :=
      discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    let _ (C : ClassGroup (𝓞 F)) :=
      isZLattice_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    let cov : ℝ := (Ideal.absNorm ψ.conductor.finitePart : ℝ) * √((NumberField.discr F).natAbs : ℝ)
    let K : ℂ := (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ * ((cov : ℂ)⁻¹ * (-I / c))
    let main (C : ClassGroup (𝓞 F)) (q : 𝓞 F ⧸ ψ.conductor.finitePart) : ℂ :=
      cexp (2 * π * I * (((A 0 0 * ‖cosetLiftVec (rayRep_sup_eq_top ψ C) q‖ ^ 2 / 2) /
          c : ℝ) : ℂ)) *
        ZLattice.gaussSumTwisted (rayLattC ψ C)
          (isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot) (A 0 0) c
          (A 0 0 • ⟨cosetLiftVec (rayRep_sup_eq_top ψ C) q,
            cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
              (rayRep_sup_eq_top ψ C) q⟩)
    let rem (C : ClassGroup (𝓞 F)) (q : 𝓞 F ⧸ ψ.conductor.finitePart) (τ : ℍ) : ℂ :=
      have hEven := isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
      let γ : ZLattice.dual (rayLattC ψ C) := ⟨cosetLiftVec (rayRep_sup_eq_top ψ C) q,
        cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
          (rayRep_sup_eq_top ψ C) q⟩
      ∑' m : ZLattice.dual (rayLattC ψ C), if m = 0 then 0 else
        cexp (2 * π * I * (((A 0 0 * ‖(γ : euclidean.mixedSpace F)‖ ^ 2 / 2 +
            ⟪(γ : euclidean.mixedSpace F), (m : euclidean.mixedSpace F)⟫) / c : ℝ) : ℂ)) *
          ZLattice.gaussSumTwisted (rayLattC ψ C) hEven (A 0 0) c (A 0 0 • γ + m) *
          cexp (2 * π * I * ((A 1 1 * ‖(m : euclidean.mixedSpace F)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          cexp (π * I * (‖(m : euclidean.mixedSpace F)‖ ^ 2 : ℝ) * τ)
    have hsplit : ∀ τ : ℍ, (rayThetaFun ψ ∣[(1 : ℤ)] A) τ =
        K * ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
          ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q * (main C q +
            rem C q τ) := by
      intro τ
      calc (rayThetaFun ψ ∣[(1 : ℤ)] A) τ
          = (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
              ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
                ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
                  (ZLattice.thetaCoset (rayLattC ψ C)
                    (cosetLiftVec (rayRep_sup_eq_top ψ C) q) ∣[(1 : ℤ)] A) τ :=
            rayThetaFun_slash_eq ψ A τ
        _ = (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
              ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
                ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
                  (((cov : ℂ)⁻¹ * (-I / c)) * (main C q + rem C q τ)) := by
            congr 1; refine Finset.sum_congr rfl fun C _ => ?_
            congr 1; refine Finset.sum_congr rfl fun q _ => ?_; congr 1
            have hEven :=
              isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
            let γ : ZLattice.dual (rayLattC ψ C) := ⟨cosetLiftVec (rayRep_sup_eq_top ψ C) q,
              cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
                (rayRep_sup_eq_top ψ C) q⟩
            have hsmul := hEven.thetaCoset_smul_eq_tsum_gaussSumTwisted hdim A hc γ τ
            rw [ModularForm.SL_slash_apply, hsmul,
              covolume_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot,
              ModularGroup.denom_apply, hc, pow_one]
            have hden : (c : ℂ) * τ + A 1 1 ≠ 0 := by
              simpa [ModularGroup.denom_apply, hc] using UpperHalfPlane.denom_ne_zero A τ
            have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
            have htsum : (∑' m : ZLattice.dual (rayLattC ψ C),
                cexp (2 * π * I * (((A 0 0 * ‖(γ : euclidean.mixedSpace F)‖ ^ 2 / 2 +
                    ⟪(γ : euclidean.mixedSpace F), (m : euclidean.mixedSpace F)⟫) / c : ℝ) : ℂ)) *
                  ZLattice.gaussSumTwisted (rayLattC ψ C) hEven (A 0 0) c (A 0 0 • γ + m) *
                  cexp (2 * π * I * ((A 1 1 * ‖(m : euclidean.mixedSpace F)‖ ^ 2 /
                    (2 * c) : ℝ) : ℂ)) *
                  cexp (π * I * (‖(m : euclidean.mixedSpace F)‖ ^ 2 : ℝ) * τ)) =
                main C q + rem C q τ := by
              have hsum_m : Summable (fun m : ZLattice.dual (rayLattC ψ C) =>
                  cexp (2 * π * I * (((A 0 0 * ‖(γ : euclidean.mixedSpace F)‖ ^ 2 / 2 +
                      ⟪(γ : euclidean.mixedSpace F), (m : euclidean.mixedSpace F)⟫) / c : ℝ) : ℂ)) *
                    ZLattice.gaussSumTwisted (rayLattC ψ C) hEven (A 0 0) c (A 0 0 • γ + m) *
                    cexp (2 * π * I * ((A 1 1 * ‖(m : euclidean.mixedSpace F)‖ ^ 2 /
                      (2 * c) : ℝ) : ℂ)) *
                    cexp (π * I * (‖(m : euclidean.mixedSpace F)‖ ^ 2 : ℝ) * τ)) := by
                let M₀ : ℝ := Fintype.card
                  (rayLattC ψ C ⧸ ((c : ℝ) • rayLattC ψ C).submoduleOf (rayLattC ψ C))
                refine Summable.of_norm_bounded
                  ((ZLattice.summable_exp_neg_mul_norm_add_sq (ZLattice.dual (rayLattC ψ C))
                    (c := π * τ.im) (mul_pos Real.pi_pos τ.im_pos) 0).mul_left M₀) fun m => ?_
                have h1 (r : ℝ) : ‖cexp (2 * π * I * (r : ℂ))‖ = 1 := by
                  rw [show 2 * (π : ℂ) * I * (r : ℂ) = ((2 * π * r : ℝ) : ℂ) * I by push_cast; ring]
                  exact Complex.norm_exp_ofReal_mul_I _
                have h2 : ‖cexp (π * I * (‖(m : euclidean.mixedSpace F)‖ ^ 2 : ℝ) * τ)‖ =
                    Real.exp (-(π * τ.im) * ‖(0 : euclidean.mixedSpace F) +
                      (m : euclidean.mixedSpace F)‖ ^ 2) := by
                  rw [Complex.norm_exp]; congr 1
                  rw [show π * I * (‖(m : euclidean.mixedSpace F)‖ ^ 2 : ℝ) * (τ : ℂ) =
                      ((π * ‖(m : euclidean.mixedSpace F)‖ ^ 2 : ℝ) : ℂ) * (I * (τ : ℂ)) by
                        push_cast; ring,
                    Complex.re_ofReal_mul, Complex.mul_re, Complex.I_re, Complex.I_im,
                    UpperHalfPlane.coe_im]
                  simp; ring
                rw [norm_mul, norm_mul, norm_mul, h1, h1, h2, one_mul, mul_one]
                exact mul_le_mul_of_nonneg_right
                  (ZLattice.norm_gaussSumTwisted_le hEven (A 0 0) c _)
                  (Real.exp_pos _).le
              rw [hsum_m.tsum_eq_add_tsum_ite (0 : ZLattice.dual (rayLattC ψ C))]
              congr 1
              simp [main, γ]
            rw [htsum]; push_cast
            have hfac : (((c : ℂ) * τ + A 1 1) / (I * c)) * ((c : ℂ) * τ + A 1 1) ^ (-1 : ℤ) =
                -I / c := by rw [zpow_neg_one]; field_simp [hden, hcC]; rw [Complex.I_sq]; ring
            have hcov : (Ideal.absNorm ψ.conductor.finitePart : ℂ) *
                ((√((NumberField.discr F).natAbs : ℝ)) : ℂ) = (cov : ℂ) := by
              dsimp [cov]; push_cast; rfl
            rw [hcov]
            calc ((cov : ℂ)⁻¹ * (((c : ℂ) * τ + A 1 1) / (I * c)) * (main C q + rem C q τ)) *
                  ((c : ℂ) * τ + A 1 1) ^ (-1 : ℤ)
                = (cov : ℂ)⁻¹ * ((((c : ℂ) * τ + A 1 1) / (I * c)) * ((c : ℂ) * τ +
                  A 1 1) ^ (-1 : ℤ)) *
                    (main C q + rem C q τ) := by ring
              _ = ((cov : ℂ)⁻¹ * (-I / c)) * (main C q + rem C q τ) := by rw [hfac, mul_assoc]
        _ = _ := by
          dsimp only [K]
          have hq (C : ClassGroup (𝓞 F)) :
              (∑ q : 𝓞 F ⧸ ψ.conductor.finitePart,
                  finiteMulChar ψ.character q *
                    (((cov : ℂ)⁻¹ * (-I / c)) * (main C q + rem C q τ))) =
                ((cov : ℂ)⁻¹ * (-I / c)) *
                  ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart,
                    finiteMulChar ψ.character q * (main C q + rem C q τ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_; ring
          simp_rw [hq]
          have hC : (∑ C : ClassGroup (𝓞 F),
                ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
                  (((cov : ℂ)⁻¹ * (-I / c)) *
                    ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart,
                      finiteMulChar ψ.character q * (main C q + rem C q τ))) =
              ((cov : ℂ)⁻¹ * (-I / c)) *
                ∑ C : ClassGroup (𝓞 F),
                  ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
                    ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart,
                      finiteMulChar ψ.character q * (main C q + rem C q τ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_; ring
          rw [hC]; ring
    have hsum0 : ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
        ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q * main C q = 0 := by
      calc
        _ = ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
              cosetIdealSum hFdeg hFdisc ψ (A 0 0) hc0 (rayRep_ne_bot ψ C) := by
            refine Finset.sum_congr rfl fun C _ => ?_; congr 1
            exact sum_q_theta_limit_eq_cosetIdealSum hFdeg hFdisc ψ C (A 0 0) hc0 _
        _ = 0 := by convert sum_cosetIdealSum_eq_zero hFdeg hFdisc ψ hψ2 hψ_int (A 0 0) hc0
    have heq_rem : (rayThetaFun ψ ∣[(1 : ℤ)] A) = fun τ => K * ∑ C : ClassGroup (𝓞 F),
        ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
          ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q * rem C q τ := by
      ext τ; rw [hsplit τ]
      have hdist : (∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
          ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q * (main C q +
            rem C q τ)) =
          (∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
            ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q * main C q) +
          (∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
            ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q * rem C q τ) := by
        simp only [mul_add, Finset.sum_add_distrib]
      rw [hdist, hsum0, zero_add]
    rw [heq_rem]
    exact isZeroAtImInfty_const_smul _ (isZeroAtImInfty_sum _ _ fun C _ =>
      isZeroAtImInfty_const_smul _ (isZeroAtImInfty_sum _ _ fun q _ =>
        isZeroAtImInfty_const_smul _ (isZeroAtImInfty_rayThetaTail hFdeg hFdisc ψ C q A hc0)))

/-! ### Section E: Cusp form, `q`-expansion, and Hecke eigen-relations -/

private lemma mapGL_eq_coe_GL (γ : SL(2, ℤ)) :
    Matrix.SpecialLinearGroup.mapGL ℝ γ = (γ : GL (Fin 2) ℝ) := by
  ext i j; simp [Matrix.SpecialLinearGroup.mapGL_coe_matrix]

private lemma mdifferentiable_sum {ι : Type*} (s : Finset ι) (g : ι → ℍ → ℂ)
    (hg : ∀ i ∈ s, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (g i)) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ => ∑ i ∈ s, g i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mdifferentiable_const
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hg a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hg i (Finset.mem_insert_of_mem hi))

private noncomputable def rayThetaCuspForm (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ2 : ψ.character ^ 2 ≠ 1)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1) :
    CuspForm ((Gamma1 (rayThetaLevel ψ)).map (mapGL ℝ)) 1 where
  toFun := rayThetaFun ψ
  slash_action_eq' := by
    rintro _ ⟨γ, hγ, rfl⟩; rw [mapGL_eq_coe_GL, ← ModularForm.SL_slash]
    exact rayThetaFun_slash_Gamma1 hFdeg hFdisc ψ hψ_int hγ
  holo' := by
    classical
    let _ := classGroupFintype F
    let _ := quotFiniteFintype ψ
    exact (mdifferentiable_sum _ _ fun C _ => (mdifferentiable_sum _ _ fun q _ =>
      (ZLattice.mdifferentiable_thetaCoset _ _).const_smul _).const_smul _).const_smul _
  zero_at_cusps' := by
    have _ : NeZero (rayThetaLevel ψ) := neZero_rayThetaLevel hFdisc ψ
    intro c hc; rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    exact fun A _ => isZeroAtImInfty_rayThetaFun_slash hFdeg hFdisc ψ hψ2 hψ_int A

private lemma rayThetaCuspForm_mem_charSpace (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ2 : ψ.character ^ 2 ≠ 1)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1) :
    have _ : NeZero (rayThetaLevel ψ) := neZero_rayThetaLevel hFdisc ψ
    rayThetaCuspForm hFdeg hFdisc ψ hψ2 hψ_int ∈
      TauCeti.cuspFormCharSpace 1 (rayThetaUnitChar hFdeg ψ) := by
  have _ : NeZero (rayThetaLevel ψ) := neZero_rayThetaLevel hFdisc ψ
  rw [TauCeti.mem_cuspFormCharSpace_iff_nebentypus]; intro g
  change rayThetaFun ψ ∣[(1 : ℤ)] mapGL ℝ (g : SL(2, ℤ)) = _
  rw [mapGL_eq_coe_GL, ← ModularForm.SL_slash, rayThetaFun_slash_Gamma0 hFdeg hFdisc ψ hψ_int g.2]
  congr 1

private noncomputable def rayThetaCoeff (ψ : PrimitiveRayClassCharacter F) (m : ℕ) : ℂ :=
  let _ := classGroupFintype F
  let _ := quotFiniteFintype ψ
  let _ (C : ClassGroup (𝓞 F)) :=
    discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
    ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
      ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
        (ZLattice.cosetRepresentationNumber (rayLattC ψ C)
          (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * m / 1) : ℂ)

private lemma rayThetaCoeff_eq_normCoeff (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    {n : ℕ} (hn0 : n ≠ 0) :
    rayThetaCoeff ψ n =
      TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n := by
  classical
  let _ := classGroupFintype F
  let _ := quotFiniteFintype ψ
  let _ (C : ClassGroup (𝓞 F)) :=
    discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  let 𝔣 := ψ.conductor.finitePart
  let ShellT (C : ClassGroup (𝓞 F)) := Σ q : 𝓞 F ⧸ 𝔣,
    ↥(ZLattice.cosetShell (rayLattC ψ C) (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * n / 1))
  let _ (C : ClassGroup (𝓞 F)) (q : 𝓞 F ⧸ 𝔣) : Finite ↥(ZLattice.cosetShell (rayLattC ψ C)
      (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * n / 1)) :=
    (ZLattice.finite_cosetShell _ _ _).to_subtype
  let _ (C : ClassGroup (𝓞 F)) (q : 𝓞 F ⧸ 𝔣) : Fintype ↥(ZLattice.cosetShell (rayLattC ψ C)
      (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * n / 1)) := Fintype.ofFinite _
  have hShell_eq (C : ClassGroup (𝓞 F)) :
      ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
        (ZLattice.cosetRepresentationNumber (rayLattC ψ C)
          (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * n / 1) : ℂ) =
        ∑ x : ShellT C, finiteMulChar ψ.character x.1 := by
    symm; rw [Fintype.sum_sigma]; refine Finset.sum_congr rfl fun q _ => ?_; dsimp only
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
      ZLattice.cosetRepresentationNumber_def, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  dsimp only [rayThetaCoeff]
  have hsum_shell :
      (∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
          ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, finiteMulChar ψ.character q *
            (ZLattice.cosetRepresentationNumber (rayLattC ψ C)
              (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * n / 1) : ℂ)) =
        ∑ C : ClassGroup (𝓞 F), ∑ x : ShellT C,
          ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ * finiteMulChar ψ.character x.1 := by
    refine Finset.sum_congr rfl fun C _ => ?_
    rw [hShell_eq C, Finset.mul_sum]
  rw [hsum_shell, ← Fintype.sum_sigma (f := fun p : Σ C : ClassGroup (𝓞 F), ShellT C =>
    ((ψ.character.onIdeals (rayRep ψ p.1) : ℂˣ) : ℂ)⁻¹ * finiteMulChar ψ.character p.2.1)]
  have hmk1 (𝔟 : TauCeti.normFiber F n) :
      ((rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) * (𝔟.1 : Ideal (𝓞 F))).IsPrincipal := by
    have h0 : (rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) * (𝔟.1 : Ideal (𝓞 F)) ≠ ⊥ :=
      mul_ne_zero (rayRep_ne_bot ψ _) (nonZeroDivisors.coe_ne_zero 𝔟.1)
    have hmk : ClassGroup.mk0 ⟨_, mem_nonZeroDivisors_of_ne_zero h0⟩ = 1 := by
      rw [show (⟨_, mem_nonZeroDivisors_of_ne_zero h0⟩ : (Ideal (𝓞 F))⁰) =
        ⟨(rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)),
          mem_nonZeroDivisors_of_ne_zero (rayRep_ne_bot ψ _)⟩ * 𝔟.1 from rfl,
        map_mul, classGroup_mk0_rayRep, inv_mul_cancel]
    exact (ClassGroup.mk0_eq_one_iff _).mp hmk
  let gen (𝔟 : TauCeti.normFiber F n) : 𝓞 F := (hmk1 𝔟).principal.choose
  have hgen_span (𝔟 : TauCeti.normFiber F n) :
      (rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) * (𝔟.1 : Ideal (𝓞 F)) =
        Ideal.span {gen 𝔟} := (hmk1 𝔟).principal.choose_spec
  have hgen_ne (𝔟 : TauCeti.normFiber F n) : gen 𝔟 ≠ 0 := fun h =>
    mul_ne_zero (rayRep_ne_bot ψ _) (nonZeroDivisors.coe_ne_zero 𝔟.1)
      (by rw [hgen_span 𝔟, h, Ideal.span_singleton_zero]; rfl)
  have hgen_norm (𝔟 : TauCeti.normFiber F n) :
      Algebra.norm ℤ (gen 𝔟) =
        (n : ℤ) * Ideal.absNorm (rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) := by
    have hab : Ideal.absNorm (Ideal.span {gen 𝔟}) =
        Ideal.absNorm (rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) * n := by
      rw [← hgen_span 𝔟, map_mul Ideal.absNorm, (TauCeti.mem_normFiber F).mp 𝔟.2]
    rw [Ideal.absNorm_span_singleton] at hab
    have hnat : (Algebra.norm ℤ (gen 𝔟)).natAbs =
        n * Ideal.absNorm (rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) := by
      linarith
    rw [← Int.natAbs_of_nonneg (algebraNorm_nonneg_int hFdeg hFdisc (gen 𝔟)), hnat, Nat.cast_mul]
  let elem (C : ClassGroup (𝓞 F)) (x : ShellT C) : 𝓞 F :=
    cosetLiftElem (rayRep_sup_eq_top ψ C) x.1 +
      ((rayLattEquiv (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot).symm
        ⟨x.2.1, ZLattice.cosetShell_subset _ _ _ x.2.2⟩).1
  have helem_mem (C : ClassGroup (𝓞 F)) (x : ShellT C) : elem C x ∈ (rayRep ψ C : Ideal (𝓞 F)) :=
    Submodule.add_mem _ (cosetLiftElem_mem _ _)
      (Ideal.mul_le_left
        ((rayLattEquiv (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot).symm _).2)
  have helem_mk (C : ClassGroup (𝓞 F)) (x : ShellT C) : Ideal.Quotient.mk 𝔣 (elem C x) = x.1 := by
    rw [map_add, cosetLiftElem_mk, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mul_le_right
      ((rayLattEquiv (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot).symm _).2), add_zero]
  have helem_norm (C : ClassGroup (𝓞 F)) (x : ShellT C) :
      Algebra.norm ℤ (elem C x) = (n : ℤ) * Ideal.absNorm (rayRep ψ C : Ideal (𝓞 F)) := by
    have hsh := ZLattice.mem_cosetShell.mp x.2.2
    have hvec : rayVec (rayRep ψ C) (elem C x) =
        cosetLiftVec (rayRep_sup_eq_top ψ C) x.1 + x.2.1 := by
      dsimp only [elem]
      rw [rayVec_add, rayVec_symm_rayLattEquiv]
    rw [← hvec, rayVec_norm_sq hFdeg hFdisc] at hsh
    have ha0 : (Ideal.absNorm (rayRep ψ C : Ideal (𝓞 F)) : ℝ) ≠ 0 := by
      exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr (rayRep_ne_bot ψ C))
    apply Int.cast_injective (α := ℝ); push_cast
    have hsh' : 2 * (Algebra.norm ℤ (elem C x) : ℝ) /
        Ideal.absNorm (rayRep ψ C : Ideal (𝓞 F)) = 2 * (n : ℝ) / 1 :=
      hsh.2
    field_simp [ha0] at hsh'; linarith
  have helem_ne (C : ClassGroup (𝓞 F)) (x : ShellT C) : elem C x ≠ 0 := fun h => by
    have hn := helem_norm C x; rw [h, Algebra.norm_zero] at hn
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hn0)
      (Int.natCast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr (rayRep_ne_bot ψ C))) hn.symm
  have hexists_pair (p : Σ C : ClassGroup (𝓞 F), ShellT C) :
      ∃ (𝔟 : TauCeti.normFiber F n) (u : (𝓞 F)ˣ),
        ClassGroup.mk0 𝔟.1 = p.1 ∧ (u : 𝓞 F) * gen 𝔟 = elem p.1 p.2 := by
    obtain ⟨𝔟₀, h𝔟₀⟩ := Ideal.dvd_span_singleton.mpr (helem_mem p.1 p.2)
    have h𝔟₀_ne : 𝔟₀ ≠ ⊥ := fun h => helem_ne p.1 p.2 (by simpa [h] using h𝔟₀)
    let 𝔟' : (Ideal (𝓞 F))⁰ := ⟨𝔟₀, mem_nonZeroDivisors_of_ne_zero h𝔟₀_ne⟩
    have hab_b : Ideal.absNorm 𝔟₀ = n := by
      have h1 := congrArg Ideal.absNorm h𝔟₀
      rw [Ideal.absNorm_span_singleton, map_mul Ideal.absNorm] at h1
      have hnn : (Algebra.norm ℤ (elem p.1 p.2)).natAbs =
          n * Ideal.absNorm (rayRep ψ p.1 : Ideal (𝓞 F)) := by
        have := helem_norm p.1 p.2
        have h0 : 0 ≤ Algebra.norm ℤ (elem p.1 p.2) := by rw [this]; positivity
        exact_mod_cast (by rw [← Int.natAbs_of_nonneg h0] at this; exact_mod_cast this :
          (Algebra.norm ℤ (elem p.1 p.2)).natAbs =
            n * Ideal.absNorm (rayRep ψ p.1 : Ideal (𝓞 F)))
      rw [hnn, mul_comm n] at h1
      exact mul_left_cancel₀ (Ideal.absNorm_eq_zero_iff.not.mpr (rayRep_ne_bot ψ p.1)) h1.symm
    let 𝔟 : TauCeti.normFiber F n := ⟨𝔟', (TauCeti.mem_normFiber F).mpr hab_b⟩
    have hC : ClassGroup.mk0 𝔟.1 = p.1 := by
      have hsp : (⟨(rayRep ψ p.1 : Ideal (𝓞 F)),
          mem_nonZeroDivisors_of_ne_zero (rayRep_ne_bot ψ p.1)⟩ * 𝔟.1 : (Ideal (𝓞 F))⁰) =
          ⟨Ideal.span {elem p.1 p.2}, mem_nonZeroDivisors_of_ne_zero
            (Ideal.span_singleton_eq_bot.not.mpr (helem_ne p.1 p.2))⟩ := Subtype.ext h𝔟₀.symm
      have h1 := congrArg ClassGroup.mk0 hsp
      rw [map_mul, classGroup_mk0_rayRep, (ClassGroup.mk0_eq_one_iff _).mpr ⟨elem p.1 p.2,
        rfl⟩] at h1
      exact (eq_of_inv_mul_eq_one h1).symm
    obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp
      (show Ideal.span {elem p.1 p.2} = Ideal.span {gen 𝔟} by rw [h𝔟₀, ← hgen_span 𝔟, hC])
    refine ⟨𝔟, u⁻¹, hC, ?_⟩
    have hu' : elem p.1 p.2 * (u : 𝓞 F) = gen 𝔟 := hu
    calc ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * gen 𝔟
        = ((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (elem p.1 p.2 * (u : 𝓞 F)) := by rw [hu']
      _ = elem p.1 p.2 * (((u⁻¹ : (𝓞 F)ˣ) : 𝓞 F) * (u : 𝓞 F)) := by ring
      _ = elem p.1 p.2 := by simp
  have hsub_elem (C : ClassGroup (𝓞 F)) (z : 𝓞 F) (hz : z ∈ (rayRep ψ C : Ideal (𝓞 F))) :
      z - cosetLiftElem (rayRep_sup_eq_top ψ C) (Ideal.Quotient.mk 𝔣 z) ∈
        (rayRep ψ C : Ideal (𝓞 F)) * 𝔣 := by
    rw [Ideal.mul_eq_inf_of_isCoprime (Ideal.isCoprime_iff_sup_eq.mpr (rayRep_sup_eq_top ψ C))]
    refine ⟨Submodule.sub_mem _ hz (cosetLiftElem_mem _ _), ?_⟩
    change z - cosetLiftElem _ (Ideal.Quotient.mk 𝔣 z) ∈ 𝔣
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, cosetLiftElem_mk, sub_self]
  let mkShell (𝔟 : TauCeti.normFiber F n) (u : (𝓞 F)ˣ) :
      Σ C : ClassGroup (𝓞 F), ShellT C :=
    let C := ClassGroup.mk0 𝔟.1; let z := (u : 𝓞 F) * gen 𝔟
    have hz : z ∈ (rayRep ψ C : Ideal (𝓞 F)) := by
      have h1 : z ∈ Ideal.span {gen 𝔟} := Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
      rw [← hgen_span 𝔟] at h1; exact Ideal.mul_le_left h1
    let q := Ideal.Quotient.mk 𝔣 z
    let v := rayLattEquiv (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
      ⟨z - cosetLiftElem (rayRep_sup_eq_top ψ C) q, hsub_elem C z hz⟩
    have hv : (v : euclidean.mixedSpace F) ∈ ZLattice.cosetShell (rayLattC ψ C)
        (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * n / 1) := by
      refine ZLattice.mem_cosetShell.mpr ⟨v.2, ?_⟩
      have hvec : cosetLiftVec (rayRep_sup_eq_top ψ C) q + (v : euclidean.mixedSpace F) =
          rayVec (rayRep ψ C) z := by
        change rayVec (rayRep ψ C) (cosetLiftElem (rayRep_sup_eq_top ψ C) q) +
            ((rayLattEquiv (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
              ⟨z - cosetLiftElem (rayRep_sup_eq_top ψ C) q, hsub_elem C z hz⟩ :
                rayLatt (rayRep ψ C : Ideal (𝓞 F)) ψ.conductor.finitePart
                  (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot) :
              euclidean.mixedSpace F) =
            rayVec (rayRep ψ C) z
        rw [coe_rayLattEquiv, ← rayVec_add, add_sub_cancel]
      rw [hvec, rayVec_norm_sq hFdeg hFdisc, map_mul (Algebra.norm ℤ),
        algebraNorm_unit_eq_one hFdeg hFdisc u, one_mul, hgen_norm 𝔟]
      have ha0 : (Ideal.absNorm (rayRep ψ C : Ideal (𝓞 F)) : ℝ) ≠ 0 := by
        exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr (rayRep_ne_bot ψ C))
      dsimp only [C] at ha0 ⊢; push_cast; field_simp [ha0]
    ⟨C, ⟨q, ⟨v.1, hv⟩⟩⟩
  have hleft (C : ClassGroup (𝓞 F)) (x : ShellT C) (𝔟 : TauCeti.normFiber F n) (u : (𝓞 F)ˣ)
      (hC : ClassGroup.mk0 𝔟.1 = C) (hu : (u : 𝓞 F) * gen 𝔟 = elem C x) :
      mkShell 𝔟 u = ⟨C, x⟩ := by
    subst hC
    rcases x with ⟨q, ⟨v, hv⟩⟩
    let C₀ := ClassGroup.mk0 𝔟.1
    let q' := Ideal.Quotient.mk 𝔣 ((u : 𝓞 F) * gen 𝔟)
    have hq : q' = q := by
      dsimp only [q']; rw [hu]; exact helem_mk C₀ ⟨q, ⟨v, hv⟩⟩
    have hv_eq : (mkShell 𝔟 u).2.2.1 = v := by
      change ((rayLattEquiv (rayRep_ne_bot ψ C₀) ψ.conductor.finitePart_ne_bot
          ⟨(u : 𝓞 F) * gen 𝔟 - cosetLiftElem (rayRep_sup_eq_top ψ C₀) q', _⟩ :
            rayLatt (rayRep ψ C₀ : Ideal (𝓞 F)) 𝔣
              (rayRep_ne_bot ψ C₀) ψ.conductor.finitePart_ne_bot) :
          euclidean.mixedSpace F) = v
      rw [coe_rayLattEquiv]
      change rayVec (rayRep ψ C₀)
          ((u : 𝓞 F) * gen 𝔟 - cosetLiftElem (rayRep_sup_eq_top ψ C₀) q') = v
      rw [hu, hq]; dsimp only [elem]
      rw [add_sub_cancel_left, rayVec_symm_rayLattEquiv]
    refine Sigma.ext rfl (heq_of_eq (Sigma.ext hq ?_))
    exact (Subtype.heq_iff_coe_eq fun _ => by
      dsimp only [mkShell]
      rw [show Ideal.Quotient.mk 𝔣 ((u : 𝓞 F) * gen 𝔟) = q from hq]).mpr hv_eq
  obtain ⟨eShell, heShell_to⟩ :
      ∃ e : (Σ C : ClassGroup (𝓞 F), ShellT C) ≃ TauCeti.normFiber F n × (𝓞 F)ˣ,
        ∀ p, e p = ((hexists_pair p).choose, (hexists_pair p).choose_spec.choose) := by
    refine ⟨
      { toFun := fun p => ((hexists_pair p).choose, (hexists_pair p).choose_spec.choose)
        invFun := fun ⟨𝔟, u⟩ => mkShell 𝔟 u
        left_inv := fun ⟨C, x⟩ =>
          hleft C x _ _ (hexists_pair ⟨C, x⟩).choose_spec.choose_spec.1
            (hexists_pair ⟨C, x⟩).choose_spec.choose_spec.2
        right_inv := fun ⟨𝔟, u⟩ => by
          dsimp only
          let p := mkShell 𝔟 u
          obtain ⟨hC, hu⟩ := (hexists_pair p).choose_spec.choose_spec
          have helem_inv : elem (ClassGroup.mk0 𝔟.1) p.2 = (u : 𝓞 F) * gen 𝔟 := by
            let C₀ := ClassGroup.mk0 𝔟.1
            let q₀ := Ideal.Quotient.mk 𝔣 ((u : 𝓞 F) * gen 𝔟)
            have hmem₀ : (u : 𝓞 F) * gen 𝔟 ∈ (rayRep ψ C₀ : Ideal (𝓞 F)) := by
              have h1 : (u : 𝓞 F) * gen 𝔟 ∈ Ideal.span {gen 𝔟} :=
                Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)
              rw [← hgen_span 𝔟] at h1; exact Ideal.mul_le_left h1
            let x₀ : ((rayRep ψ C₀ : Ideal (𝓞 F)) * 𝔣 : Ideal (𝓞 F)) :=
              ⟨(u : 𝓞 F) * gen 𝔟 - cosetLiftElem (rayRep_sup_eq_top ψ C₀) q₀,
                hsub_elem C₀ _ hmem₀⟩
            have heq_sub : (⟨(p.2.2.1 : euclidean.mixedSpace F),
                ZLattice.cosetShell_subset _ _ _ p.2.2.2⟩ :
                  rayLatt (rayRep ψ C₀ : Ideal (𝓞 F)) 𝔣
                    (rayRep_ne_bot ψ C₀) ψ.conductor.finitePart_ne_bot) =
                rayLattEquiv (rayRep_ne_bot ψ C₀) ψ.conductor.finitePart_ne_bot x₀ :=
              Subtype.ext rfl
            dsimp only [elem]; rw [heq_sub, (rayLattEquiv _ _).symm_apply_apply]
            exact add_sub_cancel _ _
          have hsp : (rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) *
              ((hexists_pair p).choose.1 : Ideal (𝓞 F)) =
              (rayRep ψ (ClassGroup.mk0 𝔟.1) : Ideal (𝓞 F)) * (𝔟.1 : Ideal (𝓞 F)) := by
            rw [show ClassGroup.mk0 𝔟.1 = p.1 from rfl]; nth_rw 1 [← hC]
            rw [hgen_span _, hgen_span 𝔟,
              ← Ideal.span_singleton_mul_left_unit
                ((hexists_pair p).choose_spec.choose.isUnit) (gen _),
              hu, helem_inv, Ideal.span_singleton_mul_left_unit u.isUnit (gen 𝔟)]
          have h𝔟_eq : (hexists_pair p).choose = 𝔟 :=
            Subtype.ext (Subtype.ext (ideal_mul_cancel (rayRep_ne_bot ψ _) hsp))
          ext1
          · exact h𝔟_eq
          · dsimp only; apply Units.ext; refine mul_right_cancel₀ (hgen_ne 𝔟) ?_
            exact (congrArg (fun t =>
              ((hexists_pair p).choose_spec.choose : 𝓞 F) * gen t) h𝔟_eq.symm).trans
              (hu.trans helem_inv) },
      fun _ => rfl⟩
  let _ : Finite (𝓞 F)ˣ := finite_units_of_imagQuad hFdeg hFdisc
  let _ : Fintype (𝓞 F)ˣ := Fintype.ofFinite _
  have hunit_char (u : (𝓞 F)ˣ) : finiteMulChar ψ.character (Ideal.Quotient.mk 𝔣 (u : 𝓞 F)) =
      1 := by
    have hval := toUnitaryIdealWeight_span_singleton ψ.character u.ne_zero
    rw [Ideal.span_singleton_eq_top.mpr u.isUnit, ← Ideal.one_eq_top,
      _root_.map_one ψ.character.toUnitaryIdealWeight.1,
      infiniteSignChar_eq_one hFdeg hFdisc ψ.character _, Units.val_one, mul_one] at hval
    exact hval.symm
  have hterm (p : Σ C : ClassGroup (𝓞 F), ShellT C) :
      ((ψ.character.onIdeals (rayRep ψ p.1) : ℂˣ) : ℂ)⁻¹ * finiteMulChar ψ.character p.2.1 =
        ψ.character.toUnitaryIdealWeight.1 ((eShell p).1.1 : Ideal (𝓞 F)) := by
    rw [heShell_to p]
    let 𝔟 := (hexists_pair p).choose; let u := (hexists_pair p).choose_spec.choose
    have hC : ClassGroup.mk0 𝔟.1 = p.1 := (hexists_pair p).choose_spec.choose_spec.1
    have hu : (u : 𝓞 F) * gen 𝔟 = elem p.1 p.2 := (hexists_pair p).choose_spec.choose_spec.2
    rw [show p.2.1 = Ideal.Quotient.mk 𝔣 ((u : 𝓞 F) * gen 𝔟) by rw [hu, helem_mk],
      map_mul (Ideal.Quotient.mk 𝔣), map_mul (finiteMulChar ψ.character), hunit_char u, one_mul]
    by_cases hcop_b : ψ.conductor.IsCoprimeTo (𝔟.1 : Ideal (𝓞 F))
    · have h𝔟_mem : (𝔟.1 : Ideal (𝓞 F)) ∈ integralIdealsPrimeTo ψ.conductor :=
        Modulus.mem_integralIdealsPrimeTo.mpr hcop_b
      have hg_mem : Ideal.span {gen 𝔟} ∈ integralIdealsPrimeTo ψ.conductor := by
        rw [← hgen_span 𝔟, hC]
        exact (integralIdealsPrimeTo ψ.conductor).mul_mem (rayRep ψ p.1).2 h𝔟_mem
      have hon := onIdeals_span_singleton hFdeg hFdisc ψ.character (hgen_ne 𝔟) hg_mem
      have hmul_id : ⟨Ideal.span {gen 𝔟}, hg_mem⟩ =
          rayRep ψ p.1 * ⟨(𝔟.1 : Ideal (𝓞 F)), h𝔟_mem⟩ :=
        Subtype.ext (by change Ideal.span {gen 𝔟} = _; rw [← hgen_span 𝔟, hC]; rfl)
      rw [← hon, hmul_id, map_mul ψ.character.onIdeals, Units.val_mul,
        ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul,
        RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _
          (isPrimeTo_support_of_isCoprimeTo hcop_b)]
    · have hnot : ¬ Ideal.IsPrimeTo (𝔟.1 : Ideal (𝓞 F)) ψ.conductor.support := fun h =>
        hcop_b (Modulus.mem_integralIdealsPrimeTo.mp
          (TauCeti.NumberFieldArithmetic.mem_integralIdealsAway_iff_isPrimeTo.mpr h))
      rw [RayClassCharacter.val_toUnitaryIdealWeight,
        RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo _ hnot]
      have hnot_u : ¬ IsUnit (Ideal.Quotient.mk 𝔣 (gen 𝔟)) := by
        rw [TauCeti.LFunctions.isUnit_mk_iff_isCoprimeTo ψ.conductor (hgen_ne 𝔟)]
        intro hc; apply hcop_b; rw [Modulus.isCoprimeTo_iff_sup_eq_top]
        refine ⟨nonZeroDivisors.coe_ne_zero 𝔟.1, ?_⟩
        rw [← hgen_span 𝔟] at hc
        exact top_le_iff.mp ((Modulus.isCoprimeTo_iff_sup_eq_top.mp hc).2 ▸
          sup_le_sup_right Ideal.mul_le_right _)
      rw [MulChar.map_nonunit _ hnot_u, mul_zero]
  rw [Fintype.sum_equiv eShell _
    (fun q : TauCeti.normFiber F n × (𝓞 F)ˣ =>
      (ψ.character.toUnitaryIdealWeight.1 (q.1.1 : Ideal (𝓞 F)) : ℂ))
    fun p => hterm p, Fintype.sum_prod_type]
  have hcard_u : (Nat.card (𝓞 F)ˣ : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.card_pos (α := (𝓞 F)ˣ)).ne'
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, ← Finset.mul_sum]
  rw [← mul_assoc, inv_mul_cancel₀ hcard_u, one_mul, TauCeti.normCoeff_eq_sum_normFiber,
    Finset.sum_coe_sort (TauCeti.normFiber F n) fun I : (Ideal (𝓞 F))⁰ =>
      (ψ.character.toUnitaryIdealWeight.1 (I : Ideal (𝓞 F)) : ℂ)]
  refine Finset.sum_congr rfl fun b _ =>
    (TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply _ _).symm

private lemma rayThetaCuspForm_qExpansion_coeff (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ2 : ψ.character ^ 2 ≠ 1)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1) (n : ℕ) :
    (UpperHalfPlane.qExpansion 1 (rayThetaCuspForm hFdeg hFdisc ψ hψ2 hψ_int)).coeff n =
      TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n := by
  classical
  let f := rayThetaCuspForm hFdeg hFdisc ψ hψ2 hψ_int
  have _ : NeZero (rayThetaLevel ψ) := neZero_rayThetaLevel hFdisc ψ
  let _ := classGroupFintype F
  let _ := quotFiniteFintype ψ
  let _ (C : ClassGroup (𝓞 F)) :=
    discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
  have hhasSum (τ : ℍ) : HasSum
      (fun m : ℕ => rayThetaCoeff ψ m • Function.Periodic.qParam 1 τ ^ m)
      (rayThetaFun ψ τ) := by
    let termQ (C : ClassGroup (𝓞 F)) (q : 𝓞 F ⧸ ψ.conductor.finitePart) (m : ℕ) : ℂ :=
      finiteMulChar ψ.character q *
        ((ZLattice.cosetRepresentationNumber (rayLattC ψ C)
          (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * m / 1) : ℂ) *
          Function.Periodic.qParam 1 τ ^ m)
    let limQ (C : ClassGroup (𝓞 F)) (q : 𝓞 F ⧸ ψ.conductor.finitePart) : ℂ :=
      finiteMulChar ψ.character q *
        ZLattice.thetaCoset (rayLattC ψ C) (cosetLiftVec (rayRep_sup_eq_top ψ C) q) τ
    have hq_hs (C : ClassGroup (𝓞 F)) (q : 𝓞 F ⧸ ψ.conductor.finitePart) :
        HasSum (termQ C q) (limQ C q) := by
      have hEven := isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
      have hdual := cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C)
        ψ.conductor.finitePart_ne_bot (rayRep_sup_eq_top ψ C) q
      have hnorm : ∀ v ∈ rayLattC ψ C, ∃ m : ℤ,
          (1 : ℝ) * ‖cosetLiftVec (rayRep_sup_eq_top ψ C) q + v‖ ^ 2 = 2 * m := by
        intro v hv
        obtain ⟨m₀, hm₀⟩ := cosetLiftVec_norm_sq_even hFdeg hFdisc (rayRep_ne_bot ψ C)
          (rayRep_sup_eq_top ψ C) q
        obtain ⟨m₁, hm₁⟩ := ZLattice.isEven_iff.mp hEven v hv
        obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp hdual v hv
        exact ⟨m₀ + k + m₁,
          by rw [one_mul, norm_add_sq_real, hm₀, hm₁, hk]; push_cast; ring⟩
      exact (ZLattice.hasSum_thetaCoset_qParam one_pos hnorm τ).mul_left _
    have hC_hs (C : ClassGroup (𝓞 F)) :
        HasSum (fun m : ℕ => ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
            ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, termQ C q m)
          (((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
            ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, limQ C q) :=
      (hasSum_sum (s := Finset.univ) fun q _ => hq_hs C q).mul_left _
    have h_all := (hasSum_sum (s :=
      Finset.univ) fun C _ => hC_hs C).mul_left (Nat.card (𝓞 F)ˣ : ℂ)⁻¹
    have hlim_eq : (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
        ∑ C : ClassGroup (𝓞 F), ((ψ.character.onIdeals (rayRep ψ C) : ℂˣ) : ℂ)⁻¹ *
          ∑ q : 𝓞 F ⧸ ψ.conductor.finitePart, limQ C q =
        rayThetaFun ψ τ := by
      simp only [rayThetaFun, limQ]
    rw [← hlim_eq]
    refine h_all.congr_fun fun m => ?_
    simp only [rayThetaCoeff, termQ, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero f one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map _)
  have hcoeff_eq : (UpperHalfPlane.qExpansion 1 (rayThetaFun ψ)).coeff n = rayThetaCoeff ψ n :=
    (TauCeti.UpperHalfPlane.qExpansion_coeff_unique one_pos hanal hhasSum n).symm
  change (UpperHalfPlane.qExpansion 1 (rayThetaFun ψ)).coeff n = _
  rw [hcoeff_eq]
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [TauCeti.normCoeff_eq_sum_normFiber, TauCeti.normFiber_zero, Finset.sum_empty]
    have h0 := (CuspFormClass.zero_at_infty f).valueAtInfty_eq_zero
    have hT := f.slash_action_eq' _ ⟨ModularGroup.T ^ (1 : ℤ),
      CongruenceSubgroup.T_zpow_mem_Gamma1 _ 1, rfl⟩
    rw [mapGL_eq_coe_GL, ← ModularForm.SL_slash] at hT
    have hper : Function.Periodic ((f : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) 1 :=
      UpperHalfPlane.periodic_comp_ofComplex fun τ => by
        have h1 := congrFun hT τ; rw [TauCeti.ModularForm.slash_T_zpow_apply] at h1
        simpa using h1
    rw [← hcoeff_eq]
    change (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff 0 = 0
    rw [UpperHalfPlane.qExpansion_coeff_zero one_pos hanal hper, h0]
  · exact rayThetaCoeff_eq_normCoeff hFdeg hFdisc ψ hn0

private lemma normCoeff_unitary_prime_pow_recurrence (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : PrimitiveRayClassCharacter F)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      finiteMulChar ψ.character (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1)
    {p : ℕ} (hp : p.Prime)
    (hpN : Nat.Coprime p ((NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart))
    (m : ℕ) :
    let a := TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
    let χD := TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr F)
      (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg)
    a (p * m) = a p * a m - if p ∣ m then (χD p : ℂ) * a (m / p) else 0 := by
  classical
  intro a χD
  rcases eq_or_ne m 0 with rfl | hm0
  · simp
  have hp_disc : p.Coprime (NumberField.discr F).natAbs := hpN.coprime_dvd_right (dvd_mul_right _ _)
  have hp_cond : p.Coprime (Ideal.absNorm ψ.conductor.finitePart) :=
    hpN.coprime_dvd_right (dvd_mul_left _ _)
  have hmul : ∀ u v : ℕ, Nat.Coprime u v → Nat.Coprime u 1 → Nat.Coprime v 1 →
      a (u * v) = a u * a v := fun u v huv _ _ =>
    ψ.character.toUnitaryIdealWeight.isMultiplicative_toIdealArithmeticFunction
      |>.normCoeff.map_mul_of_coprime
      huv
  refine TauCeti.prime_mul_eq_of_prime_pow_recurrence_of_coprime_mul_eq (L := 1) hp
    (Nat.coprime_one_right p) hmul (fun r => ?_) m hm0 (Nat.coprime_one_right m)
  have _ : Fact p.Prime := ⟨hp⟩
  have hun : Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span {(p : ℤ)}) :=
    (NumberField.coprime_natAbs_discr_iff_isUnramifiedIn hp).mp hp_disc.symm
  have hram : p ∉ NumberField.ramifiedPrimes F := fun h =>
    (NumberField.mem_ramifiedPrimes_iff.mp h).2 hun
  have hp0 : (Ideal.span {(p : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hp.ne_zero
  let w := ψ.character.toUnitaryIdealWeight; let f := w.toIdealArithmeticFunction
  have hmult : f.IsMultiplicative := w.isMultiplicative_toIdealArithmeticFunction
  have hw_span : w.1 (Ideal.span {(p : 𝓞 F)}) = 1 := by
    have hpF : (algebraMap (𝓞 F) F (p : 𝓞 F)) ≠ 0 := fun h =>
      hp.ne_zero (Nat.cast_eq_zero.mp (IsFractionRing.injective (𝓞 F) F (by simpa using h)))
    rw [toUnitaryIdealWeight_span_singleton ψ.character (Nat.cast_ne_zero.mpr hp.ne_zero),
      infiniteSignChar_eq_one hFdeg hFdisc ψ.character (Units.mk0 _ hpF),
      Units.val_one, mul_one]
    rw [← Int.cast_natCast p]
    exact hψ_int p (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hp_cond))
  have hw_pow (I : Ideal (𝓞 F)) (j : ℕ) : w.1 (I ^ j) = w.1 I ^ j := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, _root_.map_mul w.1, ih, pow_succ]
  have hcard_fin : (IsDedekindDomain.primesOverFinset (Ideal.span {(p : ℤ)}) (𝓞 F)).card =
      (Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F)).ncard := by
    rw [← Set.ncard_coe_finset, IsDedekindDomain.coe_primesOverFinset hp0]
  rcases NumberField.ncard_primesOver_eq_one_or_eq_two hFdeg p with hnc1 | hnc2
  · have hχ_neg : (χD p : ℂ) = -1 := by
      have h1 :=
        (TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_neg_one_iff hFdeg p).mpr
        ⟨hram, hnc1⟩
      change ((χD p : ℤ) : ℂ) = -1; rw [h1]; simp
    obtain ⟨P, hPset⟩ := Finset.card_eq_one.mp (hcard_fin.trans hnc1)
    have hP_coe : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F) = {P} := by
      rw [← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 F), hPset, Finset.coe_singleton]
    have hfinP : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).toFinset = {P} := by ext Q; simp [hP_coe]
    have hPmem : P ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F) := hP_coe ▸ Set.mem_singleton P
    have _ : P.IsPrime := hPmem.1; have _ : P.LiesOver (Ideal.span {(p : ℤ)}) := hPmem.2
    have hP_unr : Algebra.IsUnramifiedAt ℤ P :=
      TauCeti.RamificationInertia.isUnramifiedAt_of_isUnramifiedIn hun P
    have he : P.ramificationIdx ℤ = 1 := Ideal.ramificationIdx_eq_one_of_isUnramifiedAt
    have hNP : Ideal.absNorm P = p ^ 2 := by
      simpa [hFdeg] using
        TauCeti.NumberField.absNorm_eq_pow_finrank_of_primesOver_eq_singleton P hP_coe he
    have hspanP : Ideal.span {(p : 𝓞 F)} = P := by
      have hmap : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : 𝓞 F)} := by rw [Ideal.map_span]; simp
      rw [← hmap, Ideal.map_algebraMap_eq_finsetProd_pow hp0, hfinP, Finset.prod_singleton, he,
        pow_one]
    have hwP : w.1 P = 1 := hspanP ▸ hw_span
    let Q := TauCeti.NumberField.heightOneSpectrumOfLiesOver p P
    have ha_pow (k : ℕ) : a (p ^ k) = f.localArithmeticFactor Q (p ^ k) :=
      TauCeti.IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_localArithmeticFactor
        hmult hp Q (TauCeti.NumberField.eq_heightOneSpectrumOfLiesOver_of_primesOver_eq_singleton P
          hP_coe) k
    have ha_odd (j : ℕ) : a (p ^ (2 * j + 1)) = 0 := by
      rw [ha_pow]
      refine
        TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_eq_zero_of_not_exists_pow_eq
        f Q fun ⟨n, hn⟩ => ?_
      rw [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal, hNP, ← pow_mul] at hn
      have := Nat.pow_right_injective hp.two_le hn; omega
    have ha_even (j : ℕ) : a (p ^ (2 * j)) = 1 := by
      rw [ha_pow, show p ^ (2 * j) = (p ^ 2) ^ j by ring, ← hNP,
        ← TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal p P,
        TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_pow]; dsimp only [f]
      rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        IsDedekindDomain.HeightOneSpectrum.coe_primeIdealPow,
        TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal, hw_pow P j, hwP, one_pow]
    have ha1 : a p = 0 := by simpa using ha_odd 0
    rw [hχ_neg, ha1]; ring_nf
    rcases Nat.even_or_odd r with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [← pow_add, show 2 + (j + j) = 2 * (j + 1) by omega, show j + j = 2 * j by omega,
        ha_even, ha_even]
    · rw [← pow_add, show 2 + (2 * j + 1) = 2 * (j + 1) + 1 by omega, ha_odd, ha_odd]
  · have hχ_one : (χD p : ℂ) = 1 := by
      have h1 :=
        (TauCeti.Multiquadratic.fundamentalDiscriminantChar_discr_eq_one_iff hFdeg p).mpr hnc2
      change ((χD p : ℤ) : ℂ) = 1; rw [h1]; simp
    obtain ⟨P₁, P₂, hPne, hPset⟩ := Finset.card_eq_two.mp (hcard_fin.trans hnc2)
    have hP_coe : Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F) = {P₁, P₂} := by
      rw [← IsDedekindDomain.coe_primesOverFinset hp0 (𝓞 F), hPset, Finset.coe_insert,
        Finset.coe_singleton]
    have hfin : ((Ideal.span {(p : ℤ)}).primesOver (𝓞 F)).toFinset = {P₁, P₂} := by
      ext Q; simp [hP_coe]
    have hP₁mem : P₁ ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F) := by simp [hP_coe]
    have hP₂mem : P₂ ∈ Ideal.primesOver (Ideal.span {(p : ℤ)}) (𝓞 F) := by simp [hP_coe]
    have _ : P₁.IsPrime := hP₁mem.1; have _ : P₁.LiesOver (Ideal.span {(p : ℤ)}) := hP₁mem.2
    have _ : P₂.IsPrime := hP₂mem.1; have _ : P₂.LiesOver (Ideal.span {(p : ℤ)}) := hP₂mem.2
    have hsum_ef : P₁.ramificationIdx ℤ * P₁.inertiaDeg ℤ +
        P₂.ramificationIdx ℤ * P₂.inertiaDeg ℤ = 2 := by
      have h := Ideal.sum_ramification_inertia_eq_finrank (Ideal.span {(p : ℤ)}) (𝓞 F)
      rw [NumberField.RingOfIntegers.rank F, hFdeg] at h
      have hsub : (∑ q : (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
            q.1.ramificationIdx ℤ * q.1.inertiaDeg ℤ) =
          P₁.ramificationIdx ℤ * P₁.inertiaDeg ℤ + P₂.ramificationIdx ℤ * P₂.inertiaDeg ℤ := by
        rw [← Finset.sum_pair hPne (f := fun Q : Ideal (𝓞 F) =>
          Q.ramificationIdx ℤ * Q.inertiaDeg ℤ), ← hfin]
        exact Finset.sum_bij (fun q _ => q.1) (fun q _ => Set.mem_toFinset.mpr q.2)
          (fun _ _ _ _ h => Subtype.ext h)
          (fun Q hQ => ⟨⟨Q, Set.mem_toFinset.mp hQ⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
      rw [← hsub]; exact h
    have he1_pos : 0 < P₁.ramificationIdx ℤ * P₁.inertiaDeg ℤ :=
      Nat.mul_pos (Ideal.ramificationIdx_pos ℤ P₁) (Ideal.inertiaDeg_pos P₁ ℤ)
    have he2_pos : 0 < P₂.ramificationIdx ℤ * P₂.inertiaDeg ℤ :=
      Nat.mul_pos (Ideal.ramificationIdx_pos ℤ P₂) (Ideal.inertiaDeg_pos P₂ ℤ)
    have : P₁.ramificationIdx ℤ * P₁.inertiaDeg ℤ = 1 := by omega
    have : P₂.ramificationIdx ℤ * P₂.inertiaDeg ℤ = 1 := by omega
    have he1 : P₁.ramificationIdx ℤ = 1 := by
      have := Nat.le_mul_of_pos_right (P₁.ramificationIdx ℤ) (Ideal.inertiaDeg_pos P₁ ℤ)
      have := Ideal.ramificationIdx_pos ℤ P₁; omega
    have hf1 : P₁.inertiaDeg ℤ = 1 := by
      have := Nat.le_mul_of_pos_left (P₁.inertiaDeg ℤ) (Ideal.ramificationIdx_pos ℤ P₁)
      have := Ideal.inertiaDeg_pos P₁ ℤ; omega
    have he2 : P₂.ramificationIdx ℤ = 1 := by
      have := Nat.le_mul_of_pos_right (P₂.ramificationIdx ℤ) (Ideal.inertiaDeg_pos P₂ ℤ)
      have := Ideal.ramificationIdx_pos ℤ P₂; omega
    have hf2 : P₂.inertiaDeg ℤ = 1 := by
      have := Nat.le_mul_of_pos_left (P₂.inertiaDeg ℤ) (Ideal.ramificationIdx_pos ℤ P₂)
      have := Ideal.inertiaDeg_pos P₂ ℤ; omega
    have hN1 : Ideal.absNorm P₁ = p := by
      simpa [hf1] using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P₁).symm
    have hN2 : Ideal.absNorm P₂ = p := by
      simpa [hf2] using (Ideal.natAbs_pow_inertiaDeg (p : ℤ) P₂).symm
    have hspan12 : Ideal.span {(p : 𝓞 F)} = P₁ * P₂ := by
      have hmap : Ideal.map (algebraMap ℤ (𝓞 F)) (Ideal.span {(p : ℤ)}) =
        Ideal.span {(p : 𝓞 F)} := by rw [Ideal.map_span]; simp
      rw [← hmap, Ideal.map_algebraMap_eq_finsetProd_pow hp0, hfin, Finset.prod_pair hPne,
        he1, he2, pow_one, pow_one]
    let Q₁ := TauCeti.NumberField.heightOneSpectrumOfLiesOver p P₁
    let Q₂ := TauCeti.NumberField.heightOneSpectrumOfLiesOver p P₂
    have hQne : Q₁ ≠ Q₂ := fun h => hPne (by
      have := congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal h; simpa [Q₁, Q₂] using this)
    have ha_pow (k : ℕ) : a (p ^ k) =
        ∑ i ∈ Finset.range (k + 1), w.1 P₁ ^ i * w.1 P₂ ^ (k - i) := by
      have ha_prod : a (p ^ k) =
          (f.localArithmeticFactor Q₁ * f.localArithmeticFactor Q₂) (p ^ k) := by
        rw [show a (p ^ k) = TauCeti.normCoeff F f (p ^ k) from rfl, ← Finset.prod_pair hQne]
        refine
          TauCeti.IdealArithmeticFunction.normCoeff_apply_prime_pow_eq_prod_localArithmeticFactor
          hmult hp {Q₁, Q₂} (TauCeti.NumberField.mem_of_natCast_mem_asIdeal fun Q hQ => ?_) k
        rw [hP_coe] at hQ
        rcases hQ with h | h
        · exact (IsDedekindDomain.HeightOneSpectrum.ext (by simp [Q₁, h]) : Q = Q₁) ▸
            Finset.mem_insert_self _ _
        · rw [Set.mem_singleton_iff] at h
          exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr
            (IsDedekindDomain.HeightOneSpectrum.ext (by simp [Q₂, h])))
      rw [ha_prod, ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
        (fun x y => f.localArithmeticFactor Q₁ x * f.localArithmeticFactor Q₂ y),
        Nat.sum_divisors_prime_pow hp]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hp1 : p ^ i = Ideal.absNorm Q₁.asIdeal ^ i := by
        rw [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal, hN1]
      have hp2 : p ^ (k - i) = Ideal.absNorm Q₂.asIdeal ^ (k - i) := by
        rw [TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal, hN2]
      rw [Nat.pow_div (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hp.pos, hp1, hp2,
        TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_pow,
        TauCeti.IdealArithmeticFunction.localArithmeticFactor_apply_pow]; dsimp only [f]
      rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
        IsDedekindDomain.HeightOneSpectrum.coe_primeIdealPow,
        IsDedekindDomain.HeightOneSpectrum.coe_primeIdealPow,
        TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal,
        TauCeti.NumberField.heightOneSpectrumOfLiesOver_asIdeal, hw_pow P₁ i, hw_pow P₂ (k - i)]
    have hu12 : w.1 P₁ * w.1 P₂ = 1 := by rw [← _root_.map_mul w.1, ← hspan12, hw_span]
    let u₁ := w.1 P₁; let u₂ := w.1 P₂
    have hs_rec' (n : ℕ) : (∑ i ∈ Finset.range (n + 2), u₁ ^ i * u₂ ^ (n + 1 - i)) =
        u₁ * (∑ i ∈ Finset.range (n + 1), u₁ ^ i * u₂ ^ (n - i)) + u₂ ^ (n + 1) := by
      rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show n + 1 - (i + 1) = n - i by omega, pow_succ]; ring
    rw [hχ_one, one_mul, ha_pow (r + 2), show a p = a (p ^ 1) by simp, ha_pow 1,
      ha_pow (r + 1), ha_pow r]
    have h1 : (∑ i ∈ Finset.range (1 + 1), u₁ ^ i * u₂ ^ (1 - i)) = u₁ + u₂ := by
      simp [Finset.sum_range_succ]; ring
    rw [h1]
    have hL1 := hs_rec' (r + 1); have hL2 := hs_rec' r
    have hzero : (u₁ * u₂ - 1) * (∑ i ∈ Finset.range (r + 1), u₁ ^ i * u₂ ^ (r - i)) = 0 := by
      rw [hu12, sub_self, zero_mul]
    linear_combination hL1 - u₂ * hL2 - hzero

end Helpers

/-- Existence of a nonzero weight-one cuspidal Hecke eigenform attached to a non-quadratic
primitive ray-class character of an imaginary quadratic field whose finite-part character is
trivial on rational integers coprime to the norm of the finite conductor, with `q`-expansion
and Hecke eigenvalues matching the norm coefficients of the character. -/
theorem exists_cuspForm_of_primitiveRayClassCharacter
    (F : Type*) [Field F] [NumberField F]
    (hFdeg : Module.finrank ℚ F = 2) (hFdisc : NumberField.discr F < 0)
    (ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F)
    (hψ2 : ψ.character ^ 2 ≠ 1)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F)) = 1) :
    let N : ℕ := (NumberField.discr F).natAbs * Ideal.absNorm ψ.conductor.finitePart
    have : NeZero N := ⟨mul_ne_zero (Int.natAbs_ne_zero.mpr hFdisc.ne)
      (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)⟩
    ∃ (f : CuspForm ((CongruenceSubgroup.Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 1)
      (χ : (ZMod N)ˣ →* ℂˣ),
      f ∈ TauCeti.cuspFormCharSpace 1 χ ∧
      f ≠ 0 ∧
      (∀ (p : ℕ), p.Prime → ∀ (hpN : Nat.Coprime p N),
        χ (ZMod.unitOfCoprime p hpN) =
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr F)
            (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg)) p : ℂ)) ∧
      (∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f).coeff n =
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) ∧
      (∀ (p : ℕ) (hp : p.Prime), Nat.Coprime p N →
        HeckeRing.GL2.heckeTCuspNat 1 p (_hn := ⟨hp.ne_zero⟩) f =
          TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction p • f) :=
  by
  intro N hN; let f := rayThetaCuspForm hFdeg hFdisc ψ hψ2 hψ_int; let χ := rayThetaUnitChar hFdeg ψ
  refine ⟨f, χ, rayThetaCuspForm_mem_charSpace hFdeg hFdisc ψ hψ2 hψ_int, ?_, ?_, ?_, ?_⟩
  · intro hf0; have hc1 := rayThetaCuspForm_qExpansion_coeff hFdeg hFdisc ψ hψ2 hψ_int 1
    rw [show rayThetaCuspForm hFdeg hFdisc ψ hψ2 hψ_int = f from rfl, hf0,
      show ((0 : CuspForm _ 1) : ℍ → ℂ) = 0 from rfl, UpperHalfPlane.qExpansion_zero, map_zero,
      TauCeti.normCoeff_apply_one, TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply]
      at hc1
    simp at hc1
  · intro p _hp hpN
    change ((rayThetaDirChar hFdeg ψ (ZMod.unitOfCoprime p hpN : ZMod N) : ℤ) : ℂ) = _
    rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast p, rayThetaDirChar,
      DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right _ _)
        (Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hpN))]; simp
  · exact rayThetaCuspForm_qExpansion_coeff hFdeg hFdisc ψ hψ2 hψ_int
  · intro p hp hpN
    rw [HeckeRing.GL2.heckeTCuspNat_eq_smul_iff_forall_qExpansion_coeff_prime_mul hp hpN
      (rayThetaCuspForm_mem_charSpace hFdeg hFdisc ψ hψ2 hψ_int)]
    intro m; simp only [sub_self, zpow_zero, mul_one,
      rayThetaCuspForm_qExpansion_coeff hFdeg hFdisc ψ hψ2 hψ_int]
    have hχp : ((χ (ZMod.unitOfCoprime p hpN) : ℂˣ) : ℂ) =
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar (NumberField.discr F)
          (TauCeti.Multiquadratic.isFundamentalDiscr_discr hFdeg)) p : ℂ) := by
      change ((rayThetaDirChar hFdeg ψ (ZMod.unitOfCoprime p hpN : ZMod N) : ℤ) : ℂ) = _
      rw [ZMod.coe_unitOfCoprime, ← Int.cast_natCast p, rayThetaDirChar,
        DirichletCharacter.changeLevel_eq_cast_of_dvd' _ (dvd_mul_right _ _)
          (Int.isCoprime_iff_nat_coprime.mpr (by simpa only [Int.natAbs_natCast] using hpN))]; simp
    rw [hχp]; exact normCoeff_unitary_prime_pow_recurrence hFdeg hFdisc ψ hψ_int hp hpN m

/-- Every primitive ray-class character norm-coefficient sequence of an imaginary quadratic field
admits a finite complex-lattice coset decomposition `a_n = ∑_i c_i * #{(m, r) ∈ ℤ² | ‖m ω₁_i +
r ω₂_i + z₀_i‖² = n}` for all `n ≥ 1`. -/
theorem exists_complexLattice_decomp_of_primitiveRayClassCharacter
    (F : Type*) [Field F] [NumberField F] (hFdeg : Module.finrank ℚ F = 2)
    (hFdisc : NumberField.discr F < 0) (ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F) :
    ∃ (m : ℕ) (c ω₁ ω₂ z₀ : Fin m → ℂ),
      (∀ i, (ω₁ i).re * (ω₂ i).im - (ω₁ i).im * (ω₂ i).re ≠ 0) ∧
      (∀ i (p : ℤ × ℤ), ∃ k : ℕ, ‖(p.1 : ℂ) * ω₁ i + (p.2 : ℂ) * ω₂ i + z₀ i‖ ^ 2 = (k : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n →
        TauCeti.normCoeff F ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
          ∑ i : Fin m, c i * ((Set.ncard {p : ℤ × ℤ |
            ‖(p.1 : ℂ) * ω₁ i + (p.2 : ℂ) * ω₂ i + z₀ i‖ ^ 2 = (n : ℝ)} : ℕ) : ℂ) := by
  classical
  let _ := classGroupFintype F; let _ := quotFiniteFintype ψ
  let e := (stdOrthonormalBasis ℝ (euclidean.mixedSpace F)).reindex
    (finCongr (by rw [euclidean.finrank, hFdeg]))
  let Φ : euclidean.mixedSpace F →ₗ[ℝ] ℂ := ⟨⟨fun x => ⟨e.repr x 0, e.repr x 1⟩,
    fun _ _ => Complex.ext (by simp) (by simp)⟩, fun _ _ => Complex.ext (by simp) (by simp)⟩
  have hΦ_norm (x : euclidean.mixedSpace F) : ‖Φ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [← e.repr.norm_map x, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Complex.sq_norm,
      Complex.normSq_apply]; simp [Φ, sq]
  have hΦ_inj : Function.Injective Φ := fun x y hxy => sub_eq_zero.mp <| norm_eq_zero.mp <|
    sq_eq_zero_iff.mp <| by rw [← hΦ_norm, map_sub, hxy, sub_self, norm_zero, sq, mul_zero]
  let s : ℝ := 1 / √2; have hs2 : s ^ 2 = 1 / 2 := by simp [s]
  have hbasis C : Nonempty (Module.Basis (Fin 2) ℤ (rayLattC ψ C)) := by
    let _ := discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    let _ := isZLattice_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    let _ := ZLattice.module_free ℝ (rayLattC ψ C); let _ := ZLattice.module_finite ℝ (rayLattC ψ C)
    exact ⟨(Module.Free.chooseBasis ℤ (rayLattC ψ C)).reindex <| Fintype.equivFinOfCardEq <| by
      rw [← Module.finrank_eq_card_chooseBasisIndex, ZLattice.rank ℝ, euclidean.finrank, hFdeg]⟩
  let bC C := (hbasis C).some
  let idx := ClassGroup (𝓞 F) × (𝓞 F ⧸ ψ.conductor.finitePart); let eqv := Fintype.equivFin idx
  let ω₁F C : ℂ := (s : ℂ) * Φ ((bC C 0 : rayLattC ψ C) : _)
  let ω₂F C : ℂ := (s : ℂ) * Φ ((bC C 1 : rayLattC ψ C) : _)
  let cF : idx → ℂ := fun p => (Nat.card (𝓞 F)ˣ : ℂ)⁻¹ *
    (((ψ.character.onIdeals (rayRep ψ p.1) : ℂˣ) : ℂ)⁻¹ * finiteMulChar ψ.character p.2)
  let z₀F : idx → ℂ := fun p => (s : ℂ) * Φ (cosetLiftVec (rayRep_sup_eq_top ψ p.1) p.2)
  let gF C (p : ℤ × ℤ) : euclidean.mixedSpace F :=
    p.1 • ((bC C 0 : rayLattC ψ C) : _) + p.2 • ((bC C 1 : rayLattC ψ C) : _)
  have hgF C p : gF C p ∈ rayLattC ψ C := Submodule.add_mem _
    (Submodule.smul_mem _ _ (bC C 0).2) (Submodule.smul_mem _ _ (bC C 1).2)
  have hnormF C q p : ‖(p.1 : ℂ) * ω₁F C + (p.2 : ℂ) * ω₂F C + z₀F (C, q)‖ ^ 2 =
      (1 / 2 : ℝ) * ‖cosetLiftVec (rayRep_sup_eq_top ψ C) q + gF C p‖ ^ 2 := by
    rw [show (p.1 : ℂ) * ω₁F C + (p.2 : ℂ) * ω₂F C + z₀F (C, q) =
      s • Φ (cosetLiftVec (rayRep_sup_eq_top ψ C) q + gF C p) by
        dsimp only [ω₁F, ω₂F, z₀F, gF]; rw [map_add, map_add, map_zsmul, map_zsmul]
        simp only [zsmul_eq_mul, Complex.real_smul]; ring,
      _root_.norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, hs2, hΦ_norm]
  refine ⟨Fintype.card idx, fun i => cF (eqv.symm i), fun i => ω₁F (eqv.symm i).1,
    fun i => ω₂F (eqv.symm i).1, fun i => z₀F (eqv.symm i), fun i hdet => ?_, fun i p => ?_,
    fun n hn => ?_⟩
  · let C := (eqv.symm i).1
    let _ := discreteTopology_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    let _ := isZLattice_rayLatt (rayRep_ne_bot ψ C) ψ.conductor.finitePart_ne_bot
    let bR := Module.Basis.ofZLatticeBasis ℝ (rayLattC ψ C) (bC C)
    let v₀ := Φ (bR 0); let v₁ := Φ (bR 1)
    have hlin (a b : ℝ) (hab : a • v₀ + b • v₁ = 0) : a = 0 ∧ b = 0 :=
      let h := linearIndependent_iff'.mp bR.linearIndependent Finset.univ ![a, b]
        (by simpa [Fin.sum_univ_two] using hΦ_inj (by simpa [v₀, v₁] using hab))
      ⟨h 0 (Finset.mem_univ _), h 1 (Finset.mem_univ _)⟩
    have hdet' : v₀.re * v₁.im - v₀.im * v₁.re = 0 := by
      simp only [ω₁F, ω₂F, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at hdet
      exact (mul_eq_zero.mp (show s ^ 2 * (v₀.re * v₁.im - v₀.im * v₁.re) = 0 by
        simp only [v₀, v₁, bR, Module.Basis.ofZLatticeBasis_apply]; linarith)).resolve_left
        (by rw [hs2]; norm_num)
    have hv₀ : v₀ = 0 := Complex.ext
      (neg_eq_zero.mp (hlin v₁.re (-v₀.re) (Complex.ext (by simp; ring) (by simp; linarith))).2)
      (neg_eq_zero.mp (hlin v₁.im (-v₀.im) (Complex.ext (by simp; linarith) (by simp; ring))).2)
    exact one_ne_zero (hlin 1 0 (by simp [hv₀])).1
  · let C := (eqv.symm i).1; let q := (eqv.symm i).2; have hF := ψ.conductor.finitePart_ne_bot
    obtain ⟨m₀, hm₀⟩ :=
      cosetLiftVec_norm_sq_even hFdeg hFdisc (rayRep_ne_bot ψ C) (rayRep_sup_eq_top ψ C) q
    obtain ⟨m₁, hm₁⟩ :=
      ZLattice.isEven_iff.mp (isEven_rayLatt hFdeg hFdisc (rayRep_ne_bot ψ C) hF) (gF C p) (hgF C p)
    obtain ⟨k, hk⟩ := ZLattice.mem_dual.mp (cosetLiftVec_mem_dual hFdeg hFdisc (rayRep_ne_bot ψ C)
      hF (rayRep_sup_eq_top ψ C) q) (gF C p) (hgF C p)
    have heq : ‖(p.1 : ℂ) * ω₁F C + (p.2 : ℂ) * ω₂F C + z₀F (C, q)‖ ^ 2 =
        ((m₀ + k + m₁ : ℤ) : ℝ) := by
      rw [hnormF C q p, norm_add_sq_real, hm₀, hm₁, hk]; push_cast; ring
    have hnn : (0 : ℤ) ≤ m₀ + k + m₁ := by exact_mod_cast (heq ▸ sq_nonneg _)
    exact ⟨(m₀ + k + m₁).toNat, by rw [heq]; exact_mod_cast (Int.toNat_of_nonneg hnn).symm⟩
  · have hncard C q : Set.ncard {p : ℤ × ℤ | ‖(p.1 : ℂ) * ω₁F C + (p.2 : ℂ) * ω₂F C +
        z₀F (C, q)‖ ^ 2 = (n : ℝ)} = ZLattice.cosetRepresentationNumber (rayLattC ψ C)
        (cosetLiftVec (rayRep_sup_eq_top ψ C) q) (2 * n / 1) := by
      rw [ZLattice.cosetRepresentationNumber_def]
      refine Set.ncard_congr (fun p _ => gF C p) (fun p hp => ZLattice.mem_cosetShell.mpr
        ⟨hgF C p, by linarith [hnormF C q p, show _ = (n : ℝ) from hp]⟩) (fun p q' _ _ hpq => by
          have hr (k : Fin 2) := congrArg (fun x => (bC C).repr x k)
            (Subtype.ext hpq : p.1 • bC C 0 + p.2 • bC C 1 = q'.1 • bC C 0 + q'.2 • bC C 1)
          have h0 := hr 0; have h1 := hr 1
          simp only [map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply,
            Finsupp.smul_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add] at h0 h1; exact Prod.ext h0 h1)
        (fun w hw => by
          obtain ⟨hwL, hwn⟩ := ZLattice.mem_cosetShell.mp hw; let r := (bC C).repr ⟨w, hwL⟩
          have hsum : gF C (r 0, r 1) = w := by
            have h := (bC C).sum_repr ⟨w, hwL⟩; rw [Fin.sum_univ_two] at h; exact congrArg (·.1) h
          exact ⟨(r 0, r 1), by change _ = (n : ℝ); rw [hnormF C q, hsum, hwn]; ring, hsum⟩)
    rw [← rayThetaCoeff_eq_normCoeff hFdeg hFdisc ψ (by omega), Fintype.sum_equiv eqv.symm _
      (fun x : idx => cF x * ((Set.ncard {p : ℤ × ℤ | ‖(p.1 : ℂ) * ω₁F x.1 +
        (p.2 : ℂ) * ω₂F x.1 + z₀F x‖ ^ 2 = (n : ℝ)} : ℕ) : ℂ)) fun _ => rfl,
      Fintype.sum_prod_type]
    dsimp only [rayThetaCoeff]; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun C _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ => by
      rw [hncard C q]; dsimp only [cF]; ring
end PaperLib.ModularForm
