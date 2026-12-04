/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character

import Mathlib.FieldTheory.Galois.Basic
import TauCeti.NumberTheory.NumberField.Discriminant.Basic
import PaperLib.NumberTheory.ClassFieldHecke.ArtinLFunction
import PaperLib.NumberTheory.ClassFieldTheory.CubicArtinClosure
import PaperLib.NumberTheory.ClassFieldTheory.CubicDiscriminantConductor
import PaperLib.NumberTheory.ClassFieldTheory.CubicDivisorBridge
import PaperLib.NumberTheory.ModularForms.BinaryRayTheta
import PaperLib.NumberTheory.ModularForms.HeckeLevelRigidity
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.ModularForms.QExpansion
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PowerBasis
import TauCeti.FieldTheory.Galois.Abelian.Basic
import TauCeti.FieldTheory.GaloisGroups.Discriminant.Field
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.Conductor
import TauCeti.NumberTheory.ModularForms.Newforms.EigenFromPrimes
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Index.Basic
import TauCeti.NumberTheory.NumberField.Index.Discriminant
import TauCeti.NumberTheory.NumberField.Index.PowerBasis

/-!
# Existence of Weight-One Dihedral Newforms for Negative-Discriminant Cubic Fields

This module combines the `S₃` Galois closure discriminant–conductor factorization, the
Artin-to-ray-class Euler factor and divisor-sum bridge, binary ray-class theta series on imaginary
quadratic fields, and level rigidity for weight-one newforms to prove
`PaperLib.ModularForm.exists_weightOne_dihedral_newform_of_cubic` unconditionally under standard
Lean axioms for every negative-discriminant cubic number field `K` in any universe.

## Main results

* `PaperLib.ModularForm.exists_weightOne_dihedral_newform_of_cubic`: for every cubic number field
  `K : Type*` with `NumberField.discr K < 0`, there exist a weight-`1` newform `f` of level
  `|discr K|`, a negative fundamental discriminant `D₀ < 0`, and `m ≥ 1` with
  `discr K = D₀ * m ^ 2`, `dedekindZetaCoeff K n = ∑ d ∣ n, a_d(f)`, and matching nebentypus
  away from `|discr K|`.
* `PaperLib.ModularForm.exists_complexLattice_decomp_of_cubic_dihedral_newform`: any weight-`1`
  cuspidal newform of level `|discr K|` whose divisor sums reproduce `dedekindZetaCoeff K` admits
  a finite complex-lattice coset decomposition of its Fourier coefficients.

## References

* E. Hecke (1927), *Zur Theorie der elliptischen Modulfunktionen*, Math. Ann. 97, 210–242.
* T. Miyake (1989), *Modular Forms*, Springer, Theorem 4.8.2.
* J.-P. Serre (1977), *Modular forms of weight one and Galois representations*, in *Algebraic
  Number Fields* (ed. A. Fröhlich), Academic Press, pp. 193–268, §5.2.
-/

public section

noncomputable section

open CongruenceSubgroup IsDedekindDomain Matrix.SpecialLinearGroup Polynomial UpperHalfPlane
open scoped IntermediateField NumberField nonZeroDivisors

namespace PaperLib.ModularForm

private lemma exists_integralPrimitiveElement (K : Type*) [Field K] [NumberField K] :
    Nonempty (TauCeti.NumberField.IntegralPrimitiveElement K) := by
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ K
  obtain ⟨⟨m, hm⟩, hmint⟩ :=
    IsIntegral.exists_multiple_integral_of_isLocalization (M := (ℤ)⁰) (Rₘ := ℚ) α
      (Algebra.IsIntegral.isIntegral α)
  have hm0 : m ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hm
  have hsmul : (⟨m, hm⟩ : (ℤ)⁰) • α = (m : K) * α := by
    change (m : ℤ) • α = (m : K) * α
    rw [zsmul_eq_mul]
  let θ_int : 𝓞 K := ⟨(m : K) * α, hsmul ▸ hmint⟩
  have hmK : (m : K) ≠ 0 := Int.cast_ne_zero.mpr hm0
  have hgen_field : ℚ⟮(θ_int : K)⟯ = ⊤ := by
    rw [eq_top_iff, ← hα, IntermediateField.adjoin_le_iff]
    intro x hx
    rw [Set.mem_singleton_iff] at hx
    rw [hx]
    have hx_eq : α = algebraMap ℚ K ((m : ℚ)⁻¹) * (θ_int : K) := by
      change α = algebraMap ℚ K ((m : ℚ)⁻¹) * ((m : K) * α)
      have hmK' : algebraMap ℚ K (m : ℚ) = (m : K) := map_intCast (algebraMap ℚ K) m
      rw [map_inv₀, hmK', ← mul_assoc, inv_mul_cancel₀ hmK, one_mul]
    rw [hx_eq]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.mem_adjoin_simple_self ℚ (θ_int : K))
  have hgen : Algebra.adjoin ℚ {(θ_int : K)} = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mp hgen_field
  exact ⟨⟨θ_int, hgen⟩⟩

private lemma newform_cast {M N : ℕ} [NeZero M] [NeZero N] (h : M = N)
    (g : HeckeRing.GL2.Newform M 1) :
    ∃ f : HeckeRing.GL2.Newform N 1,
      (∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n = (qExpansion 1 g.toCuspForm).coeff n) ∧
      (∀ p : ℕ, f.dirichletLift p = g.dirichletLift p) := by
  subst h
  exact ⟨g, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma qExpansion_coeff_eq_of_coe_eq {Γ₁ Γ₂ : Subgroup (GL (Fin 2) ℝ)} {k : ℤ}
    (g : CuspForm Γ₁ k) (f : CuspForm Γ₂ k) (h : (g : ℍ → ℂ) = (f : ℍ → ℂ)) (n : ℕ) :
    (qExpansion 1 g).coeff n = (qExpansion 1 f).coeff n := by
  rw [UpperHalfPlane.qExpansion_coeff, UpperHalfPlane.qExpansion_coeff, h]

private lemma newform_of_eigenformAwayFromLevel
    (F' : Type) [Field F'] [NumberField F']
    (hF_deg : Module.finrank ℚ F' = 2)
    (hF_disc : NumberField.discr F' < 0)
    (ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F')
    (hψ_inf : ψ.conductor.infinitePart = ∅)
    (hψ_conj_cond : ∀ (p : ℕ), p.Prime → p ∣ Ideal.absNorm ψ.conductor.finitePart →
      ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F'),
        TauCeti.rationalPrimeBelow P = p → P.asIdeal ∣ ψ.conductor.finitePart)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F')) = 1)
    (hψ_dual : ∀ n : ℕ,
      TauCeti.normCoeff F' ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n)
    {N : ℕ} [NeZero N]
    (hN_def : N = (NumberField.discr F').natAbs * Ideal.absNorm ψ.conductor.finitePart)
    (f₀ : CuspForm ((Gamma1 N).map (mapGL ℝ)) 1)
    (χ : (ZMod N)ˣ →* ℂˣ)
    (f_eig : HeckeRing.GL2.EigenformAwayFromLevel N 1)
    (hf_toCusp : f_eig.toCuspForm = f₀)
    (hf_chi : f_eig.χ = χ)
    (hf_one : (qExpansion 1 f_eig.toCuspForm).coeff 1 = 1)
    (hχ_primes : ∀ (p : ℕ), p.Prime → ∀ (hpN : Nat.Coprime p N),
      (χ (ZMod.unitOfCoprime p hpN) : ℂ) =
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar
          (NumberField.discr F')
          (TauCeti.Multiquadratic.isFundamentalDiscr_discr hF_deg)) p : ℂ))
    (hq_coeff : ∀ n : ℕ, (qExpansion 1 f₀).coeff n =
      TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) :
    ∃ (f : HeckeRing.GL2.Newform N 1),
      (∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n =
        TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        f.dirichletLift p =
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar
            (NumberField.discr F')
            (TauCeti.Multiquadratic.isFundamentalDiscr_discr hF_deg)) p : ℂ)) := by
  let g : HeckeRing.GL2.Newform f_eig.conductor 1 := f_eig.primitiveAssociate
  have hcond_ray : f_eig.conductor =
      (NumberField.discr F').natAbs * Ideal.absNorm ψ.conductor.finitePart := by
    refine level_eq_of_newform_away_from_level_eq_rayClass F' hF_deg hF_disc ψ hψ_inf
      hψ_conj_cond hψ_int hψ_dual (hN_def ▸ f_eig.conductor_dvd) g ?_ ?_
    · intro p hp hp_ndvd
      have hpN_ndvd : ¬ p ∣ N := hN_def ▸ hp_ndvd
      have hpN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN_ndvd
      have hpM : Nat.Coprime p f_eig.conductor := hpN.coprime_dvd_right f_eig.conductor_dvd
      rw [HeckeRing.GL2.Newform.dirichletLift_apply_of_coprime g hpM]
      have hunit : ZMod.unitsMap f_eig.conductor_dvd (ZMod.unitOfCoprime p hpN) =
          ZMod.unitOfCoprime p hpM := Units.ext (by simp)
      rw [← hunit]
      have hcomp := congrFun (congrArg DFunLike.coe
        (HeckeRing.GL2.EigenformAwayFromLevel.primitiveAssociate_χ_comp_unitsMap
          f_eig f_eig.conductor_dvd)) (ZMod.unitOfCoprime p hpN)
      have hcomp' : g.χ (ZMod.unitsMap f_eig.conductor_dvd (ZMod.unitOfCoprime p hpN)) =
          f_eig.χ (ZMod.unitOfCoprime p hpN) := hcomp
      rw [hcomp', hf_chi]
      exact hχ_primes p hp hpN
    · intro p hp hp_ndvd
      have hpN_ndvd : ¬ p ∣ N := hN_def ▸ hp_ndvd
      have hpN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN_ndvd
      have hqp : (qExpansion 1 f_eig.toCuspForm).coeff p =
          (qExpansion 1 g.toCuspForm).coeff p :=
        f_eig.qExpansion_coeff_eq_primitiveAssociate hf_one ⟨p, hp.pos⟩ hpN
      rw [← hqp, hf_toCusp, hq_coeff p]
  have hcond_eq : f_eig.conductor = N := hcond_ray.trans hN_def.symm
  have hcoe : (g.toCuspForm : ℍ → ℂ) = (f₀ : ℍ → ℂ) := by
    have hsmul :=
      f_eig.coe_toCuspForm_eq_coeff_one_smul_primitiveAssociate_of_conductor_eq hcond_eq
    rw [hf_one, one_smul, hf_toCusp] at hsmul
    exact hsmul.symm
  obtain ⟨f, hf_q, hf_lift⟩ := newform_cast hcond_eq g
  refine ⟨f, ?_, ?_⟩
  · intro n
    rw [hf_q n, qExpansion_coeff_eq_of_coe_eq g.toCuspForm f₀ hcoe n, hq_coeff n]
  · intro p hp hpN_ndvd
    have hpN : Nat.Coprime p N := hp.coprime_iff_not_dvd.mpr hpN_ndvd
    have hpM : Nat.Coprime p f_eig.conductor := hpN.coprime_dvd_right f_eig.conductor_dvd
    rw [hf_lift p, HeckeRing.GL2.Newform.dirichletLift_apply_of_coprime g hpM]
    have hunit : ZMod.unitsMap f_eig.conductor_dvd (ZMod.unitOfCoprime p hpN) =
        ZMod.unitOfCoprime p hpM := Units.ext (by simp)
    rw [← hunit]
    have hcomp := congrFun (congrArg DFunLike.coe
      (HeckeRing.GL2.EigenformAwayFromLevel.primitiveAssociate_χ_comp_unitsMap
        f_eig f_eig.conductor_dvd)) (ZMod.unitOfCoprime p hpN)
    have hcomp' : g.χ (ZMod.unitsMap f_eig.conductor_dvd (ZMod.unitOfCoprime p hpN)) =
        f_eig.χ (ZMod.unitOfCoprime p hpN) := hcomp
    rw [hcomp', hf_chi]
    exact hχ_primes p hp hpN

private lemma newform_of_rayClassChar
    (F' : Type) [Field F'] [NumberField F']
    (hF_deg : Module.finrank ℚ F' = 2)
    (hF_disc : NumberField.discr F' < 0)
    (ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F')
    (hψ_inf : ψ.conductor.infinitePart = ∅)
    (hψ2 : ψ.character ^ 2 ≠ 1)
    (hψ_conj_cond : ∀ (p : ℕ), p.Prime → p ∣ Ideal.absNorm ψ.conductor.finitePart →
      ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F'),
        TauCeti.rationalPrimeBelow P = p → P.asIdeal ∣ ψ.conductor.finitePart)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F')) = 1)
    (hψ_dual : ∀ n : ℕ,
      TauCeti.normCoeff F' ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) :
    let N : ℕ := (NumberField.discr F').natAbs * Ideal.absNorm ψ.conductor.finitePart
    have : NeZero N := ⟨mul_ne_zero (Int.natAbs_ne_zero.mpr hF_disc.ne)
      (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)⟩
    ∃ (f : HeckeRing.GL2.Newform N 1),
      (∀ n : ℕ, (qExpansion 1 f.toCuspForm).coeff n =
        TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ N →
        f.dirichletLift p =
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar
            (NumberField.discr F')
            (TauCeti.Multiquadratic.isFundamentalDiscr_discr hF_deg)) p : ℂ)) := by
  intro N _
  obtain ⟨f₀, χ, hf_mem, hf_ne0, hχ_primes, hq_coeff, hhecke_primes⟩ :=
    exists_cuspForm_of_primitiveRayClassCharacter F' hF_deg hF_disc ψ hψ2 hψ_int
  let f_eig : HeckeRing.GL2.EigenformAwayFromLevel N 1 :=
    HeckeRing.GL2.EigenformAwayFromLevel.ofForallPrime hf_mem hf_ne0 fun p hp hpN ↦
      ⟨TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction p,
        Subtype.ext <|
          (HeckeRing.GL2.coe_heckeRingHomCuspCharSpace_heckeTGeneratorGamma0 1 χ hp
            ⟨f₀, hf_mem⟩).trans (hhecke_primes p hp hpN)⟩
  have hf_toCusp : f_eig.toCuspForm = f₀ :=
    HeckeRing.GL2.EigenformAwayFromLevel.ofForallPrime_toCuspForm hf_mem hf_ne0 _
  have hf_chi : f_eig.χ = χ :=
    HeckeRing.GL2.EigenformAwayFromLevel.ofForallPrime_χ hf_mem hf_ne0 _
  have hf_one : (qExpansion 1 f_eig.toCuspForm).coeff 1 = 1 := by
    rw [hf_toCusp, hq_coeff 1, TauCeti.normCoeff_apply_one]
    simp [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
      TauCeti.GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
  exact newform_of_eigenformAwayFromLevel F' hF_deg hF_disc ψ hψ_inf hψ_conj_cond hψ_int
    hψ_dual rfl f₀ χ f_eig hf_toCusp hf_chi hf_one hχ_primes hq_coeff

private abbrev DihedralNewformSpec (F' K₁ : Type) [Field F'] [NumberField F']
    [Field K₁] [NumberField K₁] (hF_deg : Module.finrank ℚ F' = 2)
    (hK₁_disc : NumberField.discr K₁ < 0) : Prop :=
  have : NeZero (NumberField.discr K₁).natAbs := ⟨Int.natAbs_ne_zero.mpr hK₁_disc.ne⟩
  ∃ (f : HeckeRing.GL2.Newform (NumberField.discr K₁).natAbs 1),
    (∀ n : ℕ, 1 ≤ n →
      (TauCeti.dedekindZetaCoeff K₁ n : ℂ) =
        ∑ d ∈ n.divisors, (qExpansion 1 f.toCuspForm).coeff d) ∧
    (∀ p : ℕ, p.Prime → ¬ p ∣ (NumberField.discr K₁).natAbs →
      f.dirichletLift p =
        ((TauCeti.Multiquadratic.fundamentalDiscriminantChar
          (NumberField.discr F')
          (TauCeti.Multiquadratic.isFundamentalDiscr_discr hF_deg)) p : ℂ))

private lemma dihedral_newform_of_artin_bridge
    (F' K₁ : Type) [Field F'] [NumberField F'] [Field K₁] [NumberField K₁]
    (hF_deg : Module.finrank ℚ F' = 2) (hF_disc : NumberField.discr F' < 0)
    (hK₁_disc : NumberField.discr K₁ < 0)
    (ψ : TauCeti.LFunctions.PrimitiveRayClassCharacter F')
    (hψ_inf : ψ.conductor.infinitePart = ∅)
    (hψ2 : ψ.character ^ 2 ≠ 1)
    (hψ_conj_cond : ∀ (p : ℕ), p.Prime → p ∣ Ideal.absNorm ψ.conductor.finitePart →
      ∀ P : IsDedekindDomain.HeightOneSpectrum (𝓞 F'),
        TauCeti.rationalPrimeBelow P = p → P.asIdeal ∣ ψ.conductor.finitePart)
    (hψ_int : ∀ d : ℤ, IsCoprime d (Ideal.absNorm ψ.conductor.finitePart : ℤ) →
      TauCeti.LFunctions.finiteMulChar ψ.character
        (Ideal.Quotient.mk ψ.conductor.finitePart (d : 𝓞 F')) = 1)
    (hψ_dual : ∀ n : ℕ,
      TauCeti.normCoeff F' ψ⁻¹.character.toUnitaryIdealWeight.toIdealArithmeticFunction n =
        TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n)
    (hN_eq : (NumberField.discr F').natAbs * Ideal.absNorm ψ.conductor.finitePart =
      (NumberField.discr K₁).natAbs)
    (hzeta : ∀ n : ℕ, 1 ≤ n →
      (TauCeti.dedekindZetaCoeff K₁ n : ℂ) =
        ∑ d ∈ n.divisors,
          TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction d) :
    DihedralNewformSpec F' K₁ hF_deg hK₁_disc := by
  let _ : NeZero (NumberField.discr K₁).natAbs := ⟨Int.natAbs_ne_zero.mpr hK₁_disc.ne⟩
  let N : ℕ := (NumberField.discr F').natAbs * Ideal.absNorm ψ.conductor.finitePart
  have _ : NeZero N := ⟨mul_ne_zero (Int.natAbs_ne_zero.mpr hF_disc.ne)
    (Ideal.absNorm_eq_zero_iff.not.mpr ψ.conductor.finitePart_ne_bot)⟩
  obtain ⟨g, hg_q, hg_lift⟩ := newform_of_rayClassChar F' hF_deg hF_disc ψ
    hψ_inf hψ2 hψ_conj_cond hψ_int hψ_dual
  obtain ⟨f, hf_q, hf_lift⟩ := newform_cast hN_eq g
  refine ⟨f, ?_, ?_⟩
  · intro n hn
    rw [hzeta n hn]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [hf_q d, hg_q d]
  · intro p hp hpK_ndvd
    have hpN_ndvd : ¬ p ∣ N := fun h ↦ hpK_ndvd (hN_eq ▸ h)
    rw [hf_lift p, hg_lift p hp hpN_ndvd]

private lemma exists_cubic_galoisChar_fixedField
    {L : Type} [Field L] [NumberField L]
    (A₃ : Subgroup (L ≃ₐ[ℚ] L))
    (hcard : Nat.card (L ≃ₐ[IntermediateField.fixedField A₃] L) = 3) :
    ∃ ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ,
      Function.Injective ψ₀ ∧ ψ₀ ≠ 1 ∧ ψ₀ ^ 3 = 1 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : IsCyclic (L ≃ₐ[IntermediateField.fixedField A₃] L) := isCyclic_of_prime_card hcard
  let _ : CommGroup (L ≃ₐ[IntermediateField.fixedField A₃] L) := IsCyclic.commGroup
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := L ≃ₐ[IntermediateField.fixedField A₃] L)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
  have hζ : IsPrimitiveRoot ζ 3 := Complex.isPrimitiveRoot_exp 3 (by norm_num)
  let uζ : ℂˣ := Units.mk0 ζ (hζ.ne_zero (by norm_num))
  have huζ3 : uζ ^ 3 = 1 := Units.ext (by simpa [uζ] using hζ.pow_eq_one)
  let ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ :=
    monoidHomOfForallMemZpowers hg (g' := uζ)
      (by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
        exact orderOf_dvd_of_pow_eq_one huζ3)
  have hψ₀g : ψ₀ g = uζ := monoidHomOfForallMemZpowers_apply_gen hg _
  refine ⟨ψ₀, ?_, fun h1 ↦ by
      have hζ1 : ζ = 1 := by
        have hu : uζ = 1 := hψ₀g.symm.trans (by rw [h1, MonoidHom.one_apply])
        simpa [uζ] using congrArg (fun u : ℂˣ ↦ (u : ℂ)) hu
      exact hζ.ne_one (by norm_num) hζ1, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro x hx
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    rw [MonoidHom.mem_ker, map_zpow, hψ₀g] at hx
    obtain ⟨m, hm⟩ := (hζ.zpow_eq_one_iff_dvd k).mp (by simpa [uζ] using congrArg Units.val hx)
    rw [hm, zpow_mul, zpow_natCast,
      show g ^ 3 = 1 from hcard ▸ pow_card_eq_one', one_zpow]
  · refine MonoidHom.ext fun x ↦ ?_
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
    have hpow : (uζ ^ k) ^ (3 : ℕ) = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, huζ3, one_zpow]
    rw [MonoidHom.pow_apply, map_zpow, hψ₀g, hpow, MonoidHom.one_apply]

private lemma dihedral_newform_from_s3_with_char
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3))
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3)
    (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    (hA₃_norm : A₃.Normal)
    (hF_deg : Module.finrank ℚ (IntermediateField.fixedField A₃) = 2)
    (hF_disc : NumberField.discr (IntermediateField.fixedField A₃) < 0)
    (hK₁_disc : NumberField.discr (IntermediateField.fixedField H) < 0)
    [IsAbelianGalois (IntermediateField.fixedField A₃) L]
    (hnR' : NumberField.InfinitePlace.nrRealPlaces (IntermediateField.fixedField A₃) = 0)
    (ψ₀ : (L ≃ₐ[IntermediateField.fixedField A₃] L) →* ℂˣ)
    (hψ₀_inj : Function.Injective ψ₀) (hψ₀_ne1 : ψ₀ ≠ 1) (hψ₀_cube : ψ₀ ^ 3 = 1) :
    DihedralNewformSpec (IntermediateField.fixedField A₃) (IntermediateField.fixedField H)
      hF_deg hK₁_disc := by
  classical
  let K₁ := IntermediateField.fixedField H
  let F' := IntermediateField.fixedField A₃
  let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F' L ψ₀
  have hN_eq : (NumberField.discr F').natAbs * Ideal.absNorm ψ.conductor.finitePart =
      (NumberField.discr K₁).natAbs :=
    (PaperLib.NumberField.absNorm_discr_cubic_eq_discrField_mul_absNorm_conductor
      eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube).symm
  obtain ⟨hψ2, hψ_int, hψ_conj_cond, hψ_dual⟩ :=
    PaperLib.NumberField.cubic_artin_character_rayClass_props
      eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm hnR' ψ₀ hψ₀_inj hψ₀_cube
  have hψ_inf : ψ.conductor.infinitePart = ∅ :=
    (PaperLib.NumberField.primitiveArtinCharacter_cubic_props F' L hnR' hψ₀_inj hψ₀_ne1
      hψ₀_cube).2.2.1
  exact dihedral_newform_of_artin_bridge F' K₁ hF_deg hF_disc hK₁_disc ψ
    hψ_inf hψ2 hψ_conj_cond hψ_int hψ_dual hN_eq fun n hn ↦
      PaperLib.NumberField.dedekindZetaCoeff_eq_sum_divisors_normCoeff_cubic
        eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube hn

private lemma dihedral_newform_from_s3_closure
    {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3))
    (A₃ H : Subgroup (L ≃ₐ[ℚ] L))
    (hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6)
    (hcardA₃ : Nat.card A₃ = 3)
    (hcardH : Nat.card H = 2)
    (hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1)
    (hA₃_norm : A₃.Normal)
    (hF_deg : Module.finrank ℚ (IntermediateField.fixedField A₃) = 2)
    (hF_disc : NumberField.discr (IntermediateField.fixedField A₃) < 0)
    (hK₁_disc : NumberField.discr (IntermediateField.fixedField H) < 0) :
    DihedralNewformSpec (IntermediateField.fixedField A₃) (IntermediateField.fixedField H)
      hF_deg hK₁_disc := by
  let F' := IntermediateField.fixedField A₃
  have hcard_GF' : Nat.card (L ≃ₐ[IntermediateField.fixedField A₃] L) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_fixedField_eq_card, hcardA₃]
  have _ : IsAbelianGalois (IntermediateField.fixedField A₃) L :=
    PaperLib.NumberField.isAbelianGalois_of_card_three
      (IntermediateField.fixedField A₃) L hcard_GF'
  have hnC' : NumberField.InfinitePlace.nrComplexPlaces F' = 1 :=
    NumberField.InfinitePlace.nrComplexPlaces_eq_one_of_discr_lt_zero hF_disc
      (by rw [hF_deg]; norm_num)
  have hnR' : NumberField.InfinitePlace.nrRealPlaces F' = 0 := by
    have hsum := NumberField.InfinitePlace.card_add_two_mul_card_eq_rank F'
    rw [hnC', hF_deg] at hsum
    omega
  obtain ⟨ψ₀, hψ₀_inj, hψ₀_ne1, hψ₀_cube⟩ :=
    exists_cubic_galoisChar_fixedField A₃ hcard_GF'
  exact dihedral_newform_from_s3_with_char eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm
    hF_deg hF_disc hK₁_disc hnR' ψ₀ hψ₀_inj hψ₀_ne1 hψ₀_cube

private lemma cubic_s3_closure_rec (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0)
    {P_goal : Prop}
    (hcont : ∀ {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
      (eG : (L ≃ₐ[ℚ] L) ≃* Equiv.Perm (Fin 3)) (A₃ H : Subgroup (L ≃ₐ[ℚ] L)),
      Nat.card (L ≃ₐ[ℚ] L) = 6 → Nat.card A₃ = 3 → Nat.card H = 2 →
      (∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1) → A₃.Normal →
      (K ≃ₐ[ℚ] IntermediateField.fixedField H) →
      Module.finrank ℚ (IntermediateField.fixedField A₃) = 2 →
      NumberField.discr (IntermediateField.fixedField A₃) < 0 →
      NumberField.discr (IntermediateField.fixedField H) < 0 →
      (∃ m : ℕ, 1 ≤ m ∧ NumberField.discr K =
        NumberField.discr (IntermediateField.fixedField A₃) * (m : ℤ) ^ 2) →
      P_goal) :
    P_goal := by
  classical
  obtain ⟨θ⟩ := exists_integralPrimitiveElement K
  let αK : K := (θ.1 : K)
  let P : ℚ[X] := minpoly ℚ αK
  have hθ_int : IsIntegral ℚ αK := Algebra.IsIntegral.isIntegral _
  have hPm : P.Monic := minpoly.monic hθ_int
  have hPi : Irreducible P := minpoly.irreducible hθ_int
  have hgen_K : ℚ⟮αK⟯ = ⊤ :=
    (IntermediateField.adjoin_eq_top_iff_of_isAlgebraic
      (fun x _ ↦ IsAlgebraic.of_finite ℚ x)).mpr θ.2
  let pbK := PowerBasis.ofAdjoinSimpleEqTop hθ_int hgen_K
  have hPdeg : P.natDegree = 3 := by
    have hdim : pbK.dim = 3 := pbK.finrank.symm.trans hdeg
    rwa [← PowerBasis.ofAdjoinSimpleEqTop_dim hθ_int hgen_K]
  have hP_map : P = (minpoly ℤ θ.1).map (Int.castRingHom ℚ) := by
    simpa [P, αK] using minpoly.isIntegrallyClosed_eq_field_fractions (R := ℤ) (K := ℚ) (L := K)
      (Algebra.IsIntegral.isIntegral θ.1)
  have hPdisc : P.discr < 0 := by
    have hP_discr_eq : P.discr = ((θ.index : ℚ) ^ 2) * (NumberField.discr K : ℚ) := by
      rw [hP_map, Polynomial.Monic.discr_map (minpoly.monic (Algebra.IsIntegral.isIntegral θ.1))
        (Int.castRingHom ℚ),
        TauCeti.NumberField.IntegralPrimitiveElement.discr_minpoly_eq_index_sq_mul_discr]
      simp
    rw [hP_discr_eq]
    have hpos : (0 : ℚ) < (θ.index : ℚ) ^ 2 := by
      have : (0 : ℚ) < (θ.index : ℚ) := Nat.cast_pos.mpr θ.index_pos
      positivity
    exact mul_neg_of_pos_of_neg hpos (Int.cast_lt.mpr hdisc)
  let L : Type := P.SplittingField
  have : NumberField L := ⟨⟩
  have hL_splits : (P.map (algebraMap ℚ L)).Splits := Polynomial.SplittingField.splits P
  have _ : Fact ((P.map (algebraMap ℚ L)).Splits) := ⟨hL_splits⟩
  have _ : IsGalois ℚ L := IsGalois.of_separable_splitting_field hPi.separable
  have hcard_roots : Fintype.card (P.rootSet L) = 3 := by
    rw [Polynomial.card_rootSet_eq_natDegree hPi.separable hL_splits, hPdeg]
  obtain ⟨⟨β, hβ_mem⟩⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card (P.rootSet L))
  have haeval_β : Polynomial.aeval β P = 0 := (Polynomial.mem_rootSet.mp hβ_mem).2
  let K₀ : IntermediateField ℚ L := ℚ⟮β⟯
  let β₀ : K₀ := ⟨β, IntermediateField.mem_adjoin_simple_self ℚ β⟩
  have hβ₀_int : IsIntegral ℚ β₀ := Algebra.IsIntegral.isIntegral _
  have hgen_K₀ : ℚ⟮β₀⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro ⟨x, hx⟩ _
    have hle : K₀ ≤ IntermediateField.map K₀.val ℚ⟮β₀⟯ := by
      rw [IntermediateField.adjoin_le_iff, Set.singleton_subset_iff]
      exact (IntermediateField.mem_map _).mpr
        ⟨β₀, IntermediateField.mem_adjoin_simple_self ℚ β₀, rfl⟩
    obtain ⟨z, hz, hzx⟩ := (IntermediateField.mem_map _).mp (hle hx)
    have hzy : z = ⟨x, hx⟩ := K₀.val.injective hzx
    exact hzy ▸ hz
  let pbK₀ := PowerBasis.ofAdjoinSimpleEqTop hβ₀_int hgen_K₀
  have hmin_β₀ : P = minpoly ℚ β₀ := by
    rw [← minpoly.algHom_eq K₀.val K₀.val.injective β₀]
    exact minpoly.eq_of_irreducible_of_monic hPi haeval_β hPm
  have hmin_eq : minpoly ℚ pbK.gen = minpoly ℚ pbK₀.gen := by
    rw [PowerBasis.ofAdjoinSimpleEqTop_gen, PowerBasis.ofAdjoinSimpleEqTop_gen]
    exact hmin_β₀
  have heK₀ : K ≃ₐ[ℚ] K₀ := pbK.equivOfMinpoly pbK₀ hmin_eq
  have hK₀_deg : Module.finrank ℚ K₀ = 3 := by
    rw [← heK₀.toLinearEquiv.finrank_eq, hdeg]
  have hK₀_disc : NumberField.discr K₀ < 0 := by
    rwa [← NumberField.discr_eq_discr_of_algEquiv K heK₀]
  have hcardG : Nat.card (L ≃ₐ[ℚ] L) = 6 :=
    PaperLib.NumberField.card_gal_splittingField_cubic P hPi hPdeg K₀ hK₀_deg hK₀_disc
  let eG := PaperLib.NumberField.galEquivPerm3 P hPi hPdeg hcardG
  let F := TauCeti.discrField P L
  let A₃ := F.fixingSubgroup
  let H := K₀.fixingSubgroup
  let F' := IntermediateField.fixedField A₃
  let K₁ := IntermediateField.fixedField H
  have hF_prop := PaperLib.NumberField.cubic_discrField_properties P hPm hPi hPdisc
  have hcardA₃ : Nat.card A₃ = 3 := by
    have hmul := Module.finrank_mul_finrank ℚ F L
    have hfinL : Module.finrank ℚ L = 6 := by rw [← IsGalois.card_aut_eq_finrank ℚ L, hcardG]
    rw [hF_prop.1, hfinL] at hmul
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    omega
  have hcardH : Nat.card H = 2 := by
    have hmul := Module.finrank_mul_finrank ℚ K₀ L
    have hfinL : Module.finrank ℚ L = 6 := by rw [← IsGalois.card_aut_eq_finrank ℚ L, hcardG]
    rw [hK₀_deg, hfinL] at hmul
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    omega
  have hA₃_mem : ∀ g : L ≃ₐ[ℚ] L, g ∈ A₃ ↔ Equiv.Perm.sign (eG g) = 1 :=
    PaperLib.NumberField.mem_fixingSubgroup_discrField_iff P hPm hPi hPdeg hPdisc hcardG
  have hA₃_norm : A₃.Normal := ⟨fun g hg τ ↦ by
    rw [hA₃_mem, map_mul, map_mul, map_inv, map_mul, map_mul, map_inv,
      (hA₃_mem g).mp hg, mul_one, mul_inv_cancel]⟩
  have heF : F' ≃ₐ[ℚ] F := IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup F)
  have heK₀₁ : K₀ ≃ₐ[ℚ] K₁ :=
    IntermediateField.equivOfEq (IsGalois.fixedField_fixingSubgroup K₀).symm
  have heK₁ : K ≃ₐ[ℚ] K₁ := heK₀.trans heK₀₁
  have hF'_deg : Module.finrank ℚ F' = 2 :=
    (heF.toLinearEquiv.finrank_eq).trans hF_prop.1
  have hF'_disc : NumberField.discr F' < 0 :=
    (NumberField.discr_eq_discr_of_algEquiv F' heF).symm ▸ hF_prop.2.2.2.2
  have hK₁_disc_eq : NumberField.discr K₁ = NumberField.discr K :=
    (NumberField.discr_eq_discr_of_algEquiv K heK₁).symm
  have hK₁_disc : NumberField.discr K₁ < 0 := hK₁_disc_eq ▸ hdisc
  obtain ⟨m, hm1, hm_eq⟩ :=
    PaperLib.NumberField.cubic_discr_eq_discrField_mul_sq K θ P rfl hPm hPi hPdisc
  have hm_eq' : NumberField.discr K = NumberField.discr F' * (m : ℤ) ^ 2 := by
    rw [hm_eq, NumberField.discr_eq_discr_of_algEquiv F' heF]
  exact hcont eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm heK₁ hF'_deg hF'_disc hK₁_disc
    ⟨m, hm1, hm_eq'⟩

private lemma eq_of_sum_divisors_eq (a b : ℕ → ℂ)
    (h : ∀ n : ℕ, 1 ≤ n → ∑ d ∈ n.divisors, a d = ∑ d ∈ n.divisors, b d) :
    ∀ n : ℕ, 1 ≤ n → a n = b n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hsum := h n hn
    rw [← Finset.add_sum_erase n.divisors a (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩),
      ← Finset.add_sum_erase n.divisors b (Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩)] at hsum
    have herase : ∑ d ∈ n.divisors.erase n, a d = ∑ d ∈ n.divisors.erase n, b d := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp (Finset.mem_of_mem_erase hd)).1
      exact ih d (lt_of_le_of_ne (Nat.le_of_dvd (by omega) hdn) (Finset.ne_of_mem_erase hd))
        (Nat.pos_of_dvd_of_pos hdn (by omega))
    rw [herase] at hsum
    exact add_right_cancel hsum

/-- **Existence of weight-one dihedral newforms for negative-discriminant cubic fields**
(Hecke 1927; Miyake 1989; Serre 1977): proved unconditionally under standard Lean axioms by
combining `S₃` Galois closure arithmetic, binary ray-class theta series, and level rigidity. -/
theorem exists_weightOne_dihedral_newform_of_cubic (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    have : NeZero (NumberField.discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hdisc.ne⟩
    ∃ (f : HeckeRing.GL2.Newform (NumberField.discr K).natAbs 1)
      (D₀ : ℤ) (hD₀ : Int.IsFundamentalDiscr D₀) (m : ℕ),
      D₀ < 0 ∧ 1 ≤ m ∧ NumberField.discr K = D₀ * (m : ℤ) ^ 2 ∧
      (∀ n : ℕ, 1 ≤ n →
        (TauCeti.dedekindZetaCoeff K n : ℂ) =
          ∑ d ∈ n.divisors, (qExpansion 1 f.toCuspForm).coeff d) ∧
      (∀ p : ℕ, p.Prime → ¬ p ∣ (NumberField.discr K).natAbs →
        f.dirichletLift p =
          ((TauCeti.Multiquadratic.fundamentalDiscriminantChar D₀ hD₀) p : ℂ)) := by
  classical
  have : NeZero (NumberField.discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hdisc.ne⟩
  refine cubic_s3_closure_rec K hdeg hdisc fun {L} _ _ _ eG A₃ H hcardG hcardA₃ hcardH hA₃_mem
      hA₃_norm heK₁ hF'_deg hF'_disc hK₁_disc ⟨m, hm1, hm_eq'⟩ ↦ ?_
  have hK₁_disc_eq : NumberField.discr (IntermediateField.fixedField H) = NumberField.discr K :=
    (NumberField.discr_eq_discr_of_algEquiv K heK₁).symm
  obtain ⟨f₁, hf₁_sum, hf₁_lift⟩ :=
    dihedral_newform_from_s3_closure eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm hF'_deg
      hF'_disc hK₁_disc
  obtain ⟨f, hf_q, hf_lift⟩ := newform_cast (congrArg Int.natAbs hK₁_disc_eq) f₁
  let D₀ : ℤ := NumberField.discr (IntermediateField.fixedField A₃)
  have hD₀ : Int.IsFundamentalDiscr D₀ := TauCeti.Multiquadratic.isFundamentalDiscr_discr hF'_deg
  refine ⟨f, D₀, hD₀, m, hF'_disc, hm1, hm_eq', ?_, ?_⟩
  · intro n hn
    rw [PaperLib.NumberField.dedekindZetaCoeff_eq_of_algEquiv heK₁ n, hf₁_sum n hn]
    exact Finset.sum_congr rfl fun d _ ↦ (hf_q d).symm
  · intro p hp hpK_ndvd
    have hpK₁_ndvd : ¬ p ∣ (NumberField.discr (IntermediateField.fixedField H)).natAbs := by
      simpa [hK₁_disc_eq] using hpK_ndvd
    rw [hf_lift p, hf₁_lift p hp hpK₁_ndvd]

/-- Every weight-one cuspidal newform of level `|discr K|` whose divisor sums reproduce the
Dedekind zeta coefficients of a negative-discriminant cubic field `K` admits a finite
complex-lattice coset decomposition of its Fourier coefficients. -/
theorem exists_complexLattice_decomp_of_cubic_dihedral_newform
    (K : Type*) [Field K] [NumberField K]
    (hdeg : Module.finrank ℚ K = 3) (hdisc : NumberField.discr K < 0) :
    have : NeZero (NumberField.discr K).natAbs := ⟨Int.natAbs_ne_zero.mpr hdisc.ne⟩
    ∀ f : HeckeRing.GL2.Newform (NumberField.discr K).natAbs 1,
      (∀ n : ℕ, 1 ≤ n →
        (TauCeti.dedekindZetaCoeff K n : ℂ) =
          ∑ d ∈ n.divisors, (qExpansion 1 f.toCuspForm).coeff d) →
      ∃ (m : ℕ) (c ω₁ ω₂ z₀ : Fin m → ℂ),
        (∀ i, (ω₁ i).re * (ω₂ i).im - (ω₁ i).im * (ω₂ i).re ≠ 0) ∧
        (∀ i (p : ℤ × ℤ), ∃ k : ℕ,
          ‖(p.1 : ℂ) * ω₁ i + (p.2 : ℂ) * ω₂ i + z₀ i‖ ^ 2 = (k : ℝ)) ∧
        ∀ n : ℕ, 1 ≤ n →
          (qExpansion 1 f.toCuspForm).coeff n =
            ∑ i : Fin m, c i *
              ((Set.ncard {p : ℤ × ℤ |
                ‖(p.1 : ℂ) * ω₁ i + (p.2 : ℂ) * ω₂ i + z₀ i‖ ^ 2 = (n : ℝ)} : ℕ) : ℂ) := by
  classical
  intro _ f hf_zeta
  refine cubic_s3_closure_rec K hdeg hdisc fun {L} _ _ _ eG A₃ H hcardG hcardA₃ hcardH hA₃_mem
      hA₃_norm heK₁ hF'_deg hF'_disc _ _ ↦ ?_
  let F' := IntermediateField.fixedField A₃
  have hcard_GF' : Nat.card (L ≃ₐ[F'] L) = 3 := by
    rw [IsGalois.card_aut_eq_finrank, IntermediateField.finrank_fixedField_eq_card, hcardA₃]
  have _ : IsAbelianGalois F' L :=
    PaperLib.NumberField.isAbelianGalois_of_card_three F' L hcard_GF'
  obtain ⟨ψ₀, hψ₀_inj, _, hψ₀_cube⟩ := exists_cubic_galoisChar_fixedField A₃ hcard_GF'
  let ψ := TauCeti.ClassFieldTheory.primitiveArtinCharacter F' L ψ₀
  have hcoeff_eq : ∀ n : ℕ, 1 ≤ n →
      (qExpansion 1 f.toCuspForm).coeff n =
        TauCeti.normCoeff F' ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction n :=
    eq_of_sum_divisors_eq _ _ fun n hn ↦ by
      rw [← hf_zeta n hn, PaperLib.NumberField.dedekindZetaCoeff_eq_of_algEquiv heK₁ n]
      exact PaperLib.NumberField.dedekindZetaCoeff_eq_sum_divisors_normCoeff_cubic
        eG A₃ H hcardG hcardA₃ hcardH hA₃_mem hA₃_norm ψ₀ hψ₀_inj hψ₀_cube hn
  obtain ⟨m, c, ω₁, ω₂, z₀, hdet, hint, hdecomp⟩ :=
    exists_complexLattice_decomp_of_primitiveRayClassCharacter F' hF'_deg hF'_disc ψ
  exact ⟨m, c, ω₁, ω₂, z₀, hdet, hint, fun n hn ↦ (hcoeff_eq n hn).trans (hdecomp n hn)⟩

end PaperLib.ModularForm
