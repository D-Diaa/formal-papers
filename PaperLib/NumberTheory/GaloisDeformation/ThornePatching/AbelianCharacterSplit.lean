/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.NumberTheory.DirichletCharacter.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Basic
public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.NumberTheory.NumberField.Discriminant.Different
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruence
public import PaperLib.NumberTheory.Automorphic.CongruenceIdeal.EisensteinCongruenceRank
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.ThorneAdequacyGroup
public import PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryFontaineWeight

import Mathlib.FieldTheory.AbsoluteGaloisGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Galois.Abelian
import Mathlib.FieldTheory.Galois.Profinite
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.NumberField.Cyclotomic.Ideal
import Mathlib.NumberTheory.NumberField.Discriminant.Defs
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Cyclotomic.Surjectivity
import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
import TauCeti.FieldTheory.Galois.Restriction
import TauCeti.NumberTheory.RamificationInertia.Unramified
import TauCeti.RingTheory.DedekindDomain.AdicValuation.IntegersExtension
import TauCeti.RingTheory.DedekindDomain.AdicValuation.Transport

/-!
# Abelian CM Galois Character Decomposition and Unramified Regularity

Abelian CM Galois character-eigenspace decomposition, unramified regularity for residual
$U(3)$ Eisenstein characters $(1, \omega^e, \omega^{2e})$, canonical Galois actions on
`tateShafarevichPadicMod`, and unramified DVR `Module.length` splitting (`\label{acs:sec-main}`).
-/
public noncomputable section
open IsDedekindDomain NumberField Polynomial Matrix TauCeti
open PaperLib.GaloisDeformation.ThornePatching PaperLib.NumberTheory.Iwasawa.CongruenceIdeal
open PaperLib.NumberTheory.Automorphic.CongruenceIdeal
open PaperLib.NumberTheory.GaloisDeformation.ThornePatching.UnitaryFontaineWeight
open scoped BigOperators NumberField TensorProduct
namespace PaperLib.NumberTheory.GaloisDeformation.ThornePatching.AbelianCharacterSplit
private theorem isUnit_natCast_of_irreducible_not_dvd {R : Type*} [CommRing R] [IsLocalRing R]
    {ℓ n : ℕ} (hℓ : ℓ.Prime) (hirr : Irreducible (ℓ : R))
    (hmax : Ideal.span {(ℓ : R)} = IsLocalRing.maximalIdeal R) (hnd : ¬ (ℓ ∣ n)) :
    IsUnit (n : R) := by
  rw [← IsLocalRing.notMem_maximalIdeal, ← hmax, Ideal.mem_span_singleton]; rintro ⟨q, hq⟩
  have h1 := congrArg (Int.cast : ℤ → R) (Nat.gcd_eq_gcd_ab ℓ n)
  rw [(hℓ.coprime_iff_not_dvd.mpr hnd).gcd_eq_one] at h1
  simp only [Nat.cast_one, Int.cast_one, Int.cast_add, Int.cast_mul, Int.cast_natCast] at h1
  exact hirr.not_isUnit (isUnit_of_dvd_one (by
    rw [h1, hq]; exact dvd_add (dvd_mul_right _ _) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)))
private theorem padicInt_isUnit_natCast_of_not_dvd {ℓ n : ℕ} [hℓ : Fact ℓ.Prime]
    (hnd : ¬ (ℓ ∣ n)) : IsUnit (n : ℤ_[ℓ]) :=
  isUnit_natCast_of_irreducible_not_dvd hℓ.out PadicInt.irreducible_p
    (PadicInt.irreducible_p (p := ℓ)).maximalIdeal_eq.symm hnd
private theorem inv_unit_mul_self {R : Type*} [CommRing R] {a : R} (h : IsUnit a) :
    (h.unit⁻¹ : Rˣ).val * a = 1 := by
  have h1 : (h.unit⁻¹ : Rˣ).val * (h.unit : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rwa [h.unit_spec] at h1
@[instance_reducible] private def commGroupOfIsAbelianGalois (E : Type*) [Field E] [Algebra ℚ E]
    [IsAbelianGalois ℚ E] : CommGroup (E ≃ₐ[ℚ] E) :=
  { (inferInstance : Group (E ≃ₐ[ℚ] E)) with mul_comm := IsMulCommutative.is_comm.comm }
private def galAut {K : Type*} [Field K] (g : Field.absoluteGaloisGroup K) :
    Gal(AlgebraicClosure K/K) := g

/-! ### Section 1: Unramified Regularity, `ℓ`-Unramifiedness, and Vandermonde -/
/-- **Unramified regularity** for `(E, N, e, ℓ)` ensuring FL/Thorne adequacy and `ℓ ∤ 2N`. -/
@[expose] def IsUnramifiedRegularPrime (E : Type*) [Field E] [NumberField E] (N e ℓ : ℕ) : Prop :=
  ℓ.Prime ∧
    (2 * e + 1 < ℓ ∨ (11 ≤ ℓ ∧ ¬ (ℓ.totient ∣ 2 * e) ∧ ¬ (ℓ ∣ Module.finrank ℚ E))) ∧
    ¬ (ℓ ∣ 2 * N)
/-- The canonical mod-`ℓ` cyclotomic character `ω_E : G_E →* (ZMod ℓ)ˣ`. -/
@[expose] def modEllCyclotomicChar (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] :
    Field.absoluteGaloisGroup E →* (ZMod ℓ)ˣ :=
  (Units.map (PadicInt.toZMod (p := ℓ)).toMonoidHom).comp (localCyclotomicCharacter ℓ E)
/-- The `k`-th residual Eisenstein character `ω_E^{k e} : G_E →* (ZMod ℓ)ˣ` for `k : Fin 3`. -/
@[expose] def eisensteinResidualChar (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] (e : ℕ)
    (k : Fin 3) : Field.absoluteGaloisGroup E →* (ZMod ℓ)ˣ :=
  (powMonoidHom (k.val * e)).comp (modEllCyclotomicChar ℓ E)
/-- The triple `(1, u^e, u^{2e})` of Eisenstein character values in a commutative ring `R`. -/
@[expose] def eisensteinCharTuple {R : Type*} [CommRing R] (u : R) (e : ℕ) : Fin 3 → R :=
  ![1, u ^ e, u ^ (2 * e)]
/-- The `3 × 3` Vandermonde matrix attached to `(1, u^e, u^{2e})`. -/
@[expose] def eisensteinVandermonde {R : Type*} [CommRing R] (u : R) (e : ℕ) :
    Matrix (Fin 3) (Fin 3) R := Matrix.vandermonde (eisensteinCharTuple u e)
/-- The Eisenstein cubic discriminant `det(V(1, u^e, u^{2e}))^2`. -/
@[expose] def eisensteinDiscriminant {R : Type*} [CommRing R] (u : R) (e : ℕ) : R :=
  (eisensteinVandermonde u e).det ^ 2
/-- **Exact Vandermonde Determinant and Eisenstein Discriminant Factorization**. -/
theorem det_eisensteinVandermonde_and_discr {R : Type*} [CommRing R] (u : R) (e : ℕ) :
    (eisensteinVandermonde u e).det = u ^ e * (u ^ e - 1) ^ 3 * (u ^ e + 1) ∧
      eisensteinDiscriminant u e = u ^ (2 * e) * (u ^ e - 1) ^ 6 * (u ^ e + 1) ^ 2 := by
  have h2 : u ^ (2 * e) = (u ^ e) ^ 2 := by rw [mul_comm, pow_mul]
  have hdet : (eisensteinVandermonde u e).det = u ^ e * (u ^ e - 1) ^ 3 * (u ^ e + 1) := by
    rw [eisensteinVandermonde, Matrix.det_vandermonde, Fin.prod_univ_three,
      show Finset.Ioi (0 : Fin 3) = {1, 2} by decide, show Finset.Ioi (1 : Fin 3) = {2} by decide,
      show Finset.Ioi (2 : Fin 3) = ∅ by decide, Finset.prod_pair (by decide : (1 : Fin 3) ≠ 2),
      Finset.prod_singleton, Finset.prod_empty, mul_one]
    change (u ^ e - 1) * (u ^ (2 * e) - 1) * (u ^ (2 * e) - u ^ e) = _; rw [h2]; ring
  exact ⟨hdet, by rw [eisensteinDiscriminant, hdet, h2]; ring⟩
/-- **Vandermonde Non-Vanishing vs. Pairwise Distinctness** over any field `k`. -/
theorem det_eisensteinVandermonde_ne_zero_iff {k : Type*} [Field k] (u : kˣ) (e : ℕ) :
    ((eisensteinVandermonde (u : k) e).det ≠ 0 ↔ u ^ e ≠ 1 ∧ u ^ (2 * e) ≠ 1) ∧
      (eisensteinDiscriminant (u : k) e ≠ 0 ↔ u ^ e ≠ 1 ∧ u ^ (2 * e) ≠ 1) ∧
      (Function.Injective (eisensteinCharTuple (u : k) e) ↔ u ^ e ≠ 1 ∧ u ^ (2 * e) ≠ 1) := by
  have hu2 : (u : k) ^ (2 * e) = ((u : k) ^ e) ^ 2 := by rw [mul_comm, pow_mul]
  have hp : ∀ n, (u : k) ^ n ≠ 1 ↔ u ^ n ≠ 1 := fun n ↦ by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_one, ne_eq, Units.val_inj]
  have hdiff : (u : k) ^ (2 * e) - 1 = ((u : k) ^ e - 1) * ((u : k) ^ e + 1) := by rw [hu2]; ring
  have hdet : (eisensteinVandermonde (u : k) e).det ≠ 0 ↔ u ^ e ≠ 1 ∧ u ^ (2 * e) ≠ 1 := by
    rw [(det_eisensteinVandermonde_and_discr (u : k) e).1, mul_ne_zero_iff, mul_ne_zero_iff,
      pow_ne_zero_iff (by norm_num : 3 ≠ 0)]
    exact ⟨fun ⟨⟨_, hs⟩, ha⟩ ↦ ⟨(hp e).mp (sub_ne_zero.mp hs),
        (hp (2 * e)).mp (sub_ne_zero.mp (hdiff.symm ▸ mul_ne_zero hs ha))⟩,
      fun ⟨h1, h2⟩ ↦ ⟨⟨pow_ne_zero e u.ne_zero, sub_ne_zero.mpr ((hp e).mpr h1)⟩,
        (mul_ne_zero_iff.mp (hdiff ▸ sub_ne_zero.mpr ((hp (2 * e)).mpr h2))).2⟩⟩
  refine ⟨hdet, by rw [eisensteinDiscriminant, pow_ne_zero_iff two_ne_zero]; exact hdet,
    ⟨fun hi ↦ ⟨(hp e).mp fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (hi h.symm),
      (hp (2 * e)).mp fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (hi h.symm)⟩,
    fun ⟨h1, h2⟩ i j hij ↦ ?_⟩⟩
  have h1k := (hp e).mpr h1; have h2k := (hp (2 * e)).mpr h2
  have h12k : (u : k) ^ e ≠ (u : k) ^ (2 * e) := fun h ↦ h1k <| sub_eq_zero.mp <|
    (mul_eq_zero.mp (show (u : k) ^ e * ((u : k) ^ e - 1) = 0 by
      rw [mul_sub, mul_one, ← sq, ← hu2, ← h, sub_self])).resolve_left (pow_ne_zero e u.ne_zero)
  fin_cases i <;> fin_cases j <;> simp only [eisensteinCharTuple, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at hij
  all_goals
    first
    | rfl | exact absurd hij h1k | exact absurd hij.symm h1k
    | exact absurd hij h2k | exact absurd hij.symm h2k
    | exact absurd hij h12k | exact absurd hij.symm h12k
/-- **Exact `ℓ`-Unramifiedness of `E / ℚ`** from `¬ (ℓ ∣ |disc(E)|)`. -/
theorem isUnramifiedIn_of_not_dvd_discr {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} (hℓ : ℓ.Prime) (hnd : ¬ (ℓ ∣ (NumberField.discr E).natAbs)) :
    ¬ ((ℓ : ℤ) ∣ NumberField.discr E) ∧
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(ℓ : ℤ)}) ∧
      ∀ (P : Ideal (𝓞 E)) [P.IsPrime], (ℓ : 𝓞 E) ∈ P → Algebra.IsUnramifiedAt ℤ P :=
  have hZ : ¬ ((ℓ : ℤ) ∣ NumberField.discr E) := fun h ↦ hnd (Int.natCast_dvd.mp h)
  have hpZ := Nat.prime_iff_prime_int.mp hℓ
  ⟨hZ, (NumberField.not_dvd_discr_iff_isUnramifiedIn E (𝓞 E) hpZ).mp hZ, fun P hP hm ↦
    (NumberField.not_dvd_discr_iff_forall_mem E (𝓞 E) hpZ).mp hZ P hP (by simpa using hm)⟩
/-- **Exact Arithmetic and Unramifiedness Consequences of `IsUnramifiedRegularPrime`**. -/
theorem unramifiedRegular_basic_properties {E : Type*} [Field E] [NumberField E]
    {N e ℓ : ℕ} [Fact ℓ.Prime] (he : 1 ≤ e) (hdiscr : (NumberField.discr E).natAbs ∣ N)
    (hreg : IsUnramifiedRegularPrime E N e ℓ) :
    5 ≤ ℓ ∧ ¬ (ℓ ∣ 2) ∧ ¬ (ℓ ∣ N) ∧ ¬ (ℓ ∣ (NumberField.discr E).natAbs) ∧
      ¬ (ℓ.totient ∣ 2 * e) ∧ ¬ (ℓ.totient ∣ e) ∧ IsUnit (2 : ZMod ℓ) ∧ IsUnit (2 : ℤ_[ℓ]) ∧
      Algebra.IsUnramifiedIn (𝓞 E) (Ideal.span {(ℓ : ℤ)}) := by
  obtain ⟨hℓ, hdisj, hℓ2N⟩ := hreg
  have hℓ5 : 5 ≤ ℓ := hdisj.elim (fun h ↦ by
    by_contra hlt; have h4 : ℓ = 4 := by omega
    exact absurd (h4 ▸ hℓ) (by decide)) (fun h ↦ by omega)
  have hℓ2 : ¬ (ℓ ∣ 2) := fun h ↦ hℓ2N (dvd_mul_of_dvd_left h N)
  have hℓN : ¬ (ℓ ∣ N) := fun h ↦ hℓ2N (dvd_mul_of_dvd_right h 2)
  have hℓd : ¬ (ℓ ∣ (NumberField.discr E).natAbs) := fun h ↦ hℓN (dvd_trans h hdiscr)
  have htot2e : ¬ (ℓ.totient ∣ 2 * e) := hdisj.elim (fun hfl hdvd ↦ by
    rw [Nat.totient_prime hℓ] at hdvd; have := Nat.le_of_dvd (by omega) hdvd; omega) (·.2.1)
  exact ⟨hℓ5, hℓ2, hℓN, hℓd, htot2e, fun h ↦ htot2e (dvd_mul_of_dvd_right h 2),
    (ZMod.isUnit_iff_coprime 2 ℓ).mpr (hℓ.coprime_iff_not_dvd.mpr hℓ2).symm,
    padicInt_isUnit_natCast_of_not_dvd hℓ2, (isUnramifiedIn_of_not_dvd_discr hℓ hℓd).2.1⟩
/-- **Fontaine–Laffaille / Thorne Adequacy Dichotomy** from `IsUnramifiedRegularPrime`. -/
theorem unramifiedRegular_fl_or_thorne_adequacy {E : Type*} [Field E] [NumberField E]
    {N e ℓ : ℕ} [Fact ℓ.Prime] (he : 1 ≤ e) (hreg : IsUnramifiedRegularPrime E N e ℓ) :
    IsRegularFLWindow3 ℓ ![2 * (e : ℤ), (e : ℤ), 0] ∨
      (2 * (3 + 1) ≤ ringChar (ZMod ℓ) ∧
        NumberTheory.ModularityLifting.ThorneAdequacy.IsThorneAdequate (ZMod ℓ)
          (monomialSubgroup 3 (ZMod ℓ)) ∧
        Submodule.span (ZMod ℓ)
          (regularSemisimpleCarrier (⊤ : Subgroup (GeneralLinearGroup (Fin 3) (ZMod ℓ)))) = ⊤ ∧
        IsUnit ((Module.finrank ℚ E : ℕ) : ZMod ℓ) ∧
        IsUnit ((Module.finrank ℚ E : ℕ) : ℤ_[ℓ])) := by
  obtain ⟨hℓ, hfl | ⟨h11, -, hdeg⟩, -⟩ := hreg
  · left; have hℓ5 : 5 ≤ ℓ := by
      by_contra hlt; have h4 : ℓ = 4 := by omega
      exact absurd (h4 ▸ hℓ) (by decide)
    exact ⟨⟨hℓ5, ⟨by change (0 : ℤ) < e; omega, by change (e : ℤ) < 2 * e; omega⟩,
      by change 2 * (e : ℤ) - 0 ≤ (ℓ : ℤ) - 2; omega⟩, by change (0 : ℤ) ≤ 0; rfl,
      by change 2 * (e : ℤ) ≤ (ℓ : ℤ) - 2; omega⟩
  · right
    have hchar : 2 * (3 + 1) ≤ ringChar (ZMod ℓ) := by rw [ZMod.ringChar_zmod_n]; omega
    exact ⟨hchar, isThorneAdequate_monomialSubgroup (by decide) hchar,
      span_regularSemisimple_top_eq_top hchar,
      (ZMod.isUnit_iff_coprime _ ℓ).mpr (hℓ.coprime_iff_not_dvd.mpr hdeg).symm,
      padicInt_isUnit_natCast_of_not_dvd hdeg⟩
/-- **Irreducibility of Prime-Power Cyclotomic Polynomials Over `ℓ`-Unramified Number Fields**. -/
theorem irreducible_cyclotomic_prime_pow_of_not_dvd_discr {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hnd : ¬ (ℓ ∣ (NumberField.discr E).natAbs)) (n : ℕ) :
    Irreducible (Polynomial.cyclotomic (ℓ ^ n) E) := by
  cases n with
  | zero => rw [pow_zero, Polynomial.cyclotomic_one]; exact Polynomial.irreducible_X_sub_C 1
  | succ k =>
    set m := ℓ ^ (k + 1)
    have hm : 0 < m := pow_pos hℓ.out.pos (k + 1); have _ : NeZero m := ⟨hm.ne'⟩
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (AlgebraicClosure E) m
    have hζi : IsIntegral ℚ ζ := (hζ.isIntegral hm).tower_top
    let Kn : IntermediateField ℚ (AlgebraicClosure E) := IntermediateField.adjoin ℚ {ζ}
    let Esub := (IsScalarTower.toAlgHom ℚ E (AlgebraicClosure E)).fieldRange
    have eE : E ≃ₐ[ℚ] Esub := AlgEquiv.ofInjectiveField _
    have _ := IntermediateField.adjoin.finiteDimensional hζi
    have _ := eE.toLinearEquiv.finiteDimensional
    have _ := NumberField.of_module_finite ℚ Kn; have _ := NumberField.of_module_finite ℚ Esub
    have _ : FiniteDimensional ℚ ↥(Kn ⊓ Esub) := FiniteDimensional.of_injective
      (IntermediateField.inclusion inf_le_left).toLinearMap
      fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : ↥Kn → _) h)
    have _ := NumberField.of_module_finite ℚ ↥(Kn ⊓ Esub)
    let ζK : Kn := ⟨ζ, IntermediateField.mem_adjoin_simple_self ℚ ζ⟩
    have hζK : IsPrimitiveRoot ζK m := (IsPrimitiveRoot.map_iff_of_injective Kn.val.injective).mp hζ
    have _ : IsCyclotomicExtension {m} ℚ Kn :=
      ⟨fun {a} ha _ ↦ by rw [Set.mem_singleton_iff] at ha; subst ha; exact ⟨ζK, hζK⟩,
        fun _ ↦ Algebra.adjoin_mono (fun y hy ↦ by
          rw [Set.mem_singleton_iff] at hy; subst hy; exact ⟨m, rfl, hm.ne', hζK.pow_eq_one⟩)
          ((adjoin_coe_eq_top_of_adjoin_simple (K := ℚ) ζ) ▸ Algebra.mem_top)⟩
    have _ := IsCyclotomicExtension.isGalois {m} ℚ Kn
    have hinf : Kn ⊓ Esub = ⊥ := by
      have hcop : IsCoprime (NumberField.discr Kn) (NumberField.discr Esub) := by
        rw [Int.isCoprime_iff_nat_coprime, ← NumberField.discr_eq_discr_of_algEquiv E eE,
          IsCyclotomicExtension.Rat.natAbs_discr m Kn]
        exact (Nat.Coprime.pow_left _ (Nat.Coprime.pow_left _
          (hℓ.out.coprime_iff_not_dvd.mpr hnd))).coprime_dvd_left
          (Nat.div_dvd_of_dvd (Nat.prod_primeFactors_pow_totient_ediv_dvd m))
      have hu : IsUnit (NumberField.discr ↥(Kn ⊓ Esub)) := hcop.isUnit_of_dvd'
        (let _ : Algebra ↥(Kn ⊓ Esub) Kn := (IntermediateField.inclusion inf_le_left).toAlgebra
         NumberField.discr_dvd_discr _ _)
        (let _ : Algebra ↥(Kn ⊓ Esub) Esub := (IntermediateField.inclusion inf_le_right).toAlgebra
         NumberField.discr_dvd_discr _ _)
      by_contra hne
      have h1 : 1 < Module.finrank ℚ ↥(Kn ⊓ Esub) := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
        ⟨Module.finrank_pos.ne', by rwa [ne_eq, IntermediateField.finrank_eq_one_iff]⟩
      exact (Int.isUnit_iff_abs_eq.not.mpr (by linarith [NumberField.abs_discr_gt_two h1])) hu
    let Eζ : IntermediateField E (AlgebraicClosure E) := IntermediateField.adjoin E {ζ}
    have hEζ : Eζ.restrictScalars ℚ = Kn ⊔ Esub := le_antisymm
      (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        ((le_sup_left : Kn ≤ Kn ⊔ Esub) (IntermediateField.mem_adjoin_simple_self ℚ ζ))) :
          Eζ ≤ { (Kn ⊔ Esub).toSubfield with
            algebraMap_mem' := fun a ↦ (le_sup_right : Esub ≤ Kn ⊔ Esub) ⟨a, rfl⟩ })
      (sup_le (IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr
        (IntermediateField.mem_adjoin_simple_self E ζ)))
        (by rintro _ ⟨a, rfl⟩; exact Eζ.algebraMap_mem a))
    have hfin : Module.finrank E Eζ = m.totient := by
      have ht := Module.finrank_mul_finrank ℚ E Eζ
      let eR : Eζ ≃ₗ[ℚ] ↥(Kn ⊔ Esub) :=
        ⟨⟨⟨fun x ↦ ⟨x.1, (SetLike.ext_iff.mp hEζ x.1).mp x.2⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩,
          fun x ↦ ⟨x.1, (SetLike.ext_iff.mp hEζ x.1).mpr x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      rw [eR.finrank_eq, (IntermediateField.LinearDisjoint.of_inf_eq_bot hinf).finrank_sup,
        IsCyclotomicExtension.Rat.finrank m Kn, ← eE.toLinearEquiv.finrank_eq, mul_comm] at ht
      exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos ht
    have hζE : IsIntegral E ζ := hζi.tower_top
    rw [Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hζE)
      (Polynomial.cyclotomic.monic m E) (minpoly.dvd E ζ <| by
        rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_cyclotomic]
        exact hζ.isRoot_cyclotomic hm) (by
        rw [Polynomial.natDegree_cyclotomic, ← IntermediateField.adjoin.finrank hζE, hfin])]
    exact minpoly.irreducible hζE
/-- **Surjectivity of `localCyclotomicCharacter ℓ E` and `modEllCyclotomicChar ℓ E`**. -/
theorem surjective_cyclotomicChars_of_not_dvd_discr {E : Type*} [Field E] [NumberField E]
    {ℓ : ℕ} [hℓ : Fact ℓ.Prime] (hnd : ¬ (ℓ ∣ (NumberField.discr E).natAbs)) :
    Function.Surjective (localCyclotomicCharacter ℓ E) ∧
      Function.Surjective (modEllCyclotomicChar ℓ E) := by
  have hp := localCyclotomicCharacter_surjective_of_irreducible
    (irreducible_cyclotomic_prime_pow_of_not_dvd_discr hnd)
  refine ⟨hp, fun u ↦ ?_⟩
  have hu := padicInt_isUnit_natCast_of_not_dvd
    (hℓ.out.coprime_iff_not_dvd.mp ((ZMod.isUnit_iff_coprime (u : ZMod ℓ).val ℓ).mp (by simp)).symm)
  obtain ⟨g, hg⟩ := hp hu.unit
  exact ⟨g, Units.ext <| by simp [modEllCyclotomicChar, hg]⟩
/-- **Exact Criterion for Residual Eisenstein Regularity on `(ZMod ℓ)ˣ`**. -/
theorem eisenstein_regularity_iff_not_totient_dvd {ℓ : ℕ} [Fact ℓ.Prime] (e : ℕ) :
    (¬ (ℓ.totient ∣ 2 * e) ↔
        ∃ u : (ZMod ℓ)ˣ, (eisensteinVandermonde (u : ZMod ℓ) e).det ≠ 0) ∧
      (¬ (ℓ.totient ∣ 2 * e) ↔
        ∃ u : (ZMod ℓ)ˣ, eisensteinDiscriminant (u : ZMod ℓ) e ≠ 0) := by
  have hcard : Fintype.card (ZMod ℓ)ˣ = ℓ.totient := ZMod.card_units_eq_totient ℓ
  have hiff : ¬ (ℓ.totient ∣ 2 * e) ↔ ∃ u : (ZMod ℓ)ˣ, u ^ e ≠ 1 ∧ u ^ (2 * e) ≠ 1 := by
    refine ⟨fun hnd ↦ ?_, fun ⟨u, _, h2⟩ hdvd ↦
      h2 (orderOf_dvd_iff_pow_eq_one.mp (dvd_trans (hcard ▸ orderOf_dvd_card (x := u)) hdvd))⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod ℓ)ˣ)
    have hord : orderOf g = ℓ.totient := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    exact ⟨g, fun h1 ↦ hnd (dvd_mul_of_dvd_right (hord ▸ orderOf_dvd_of_pow_eq_one h1) 2),
      fun h2 ↦ hnd (hord ▸ orderOf_dvd_of_pow_eq_one h2)⟩
  exact ⟨hiff.trans (exists_congr fun u ↦ (det_eisensteinVandermonde_ne_zero_iff u e).1.symm),
    hiff.trans (exists_congr fun u ↦ (det_eisensteinVandermonde_ne_zero_iff u e).2.1.symm)⟩
/-- **Residual Eisenstein Regularity, Regular Semisimplicity, and `ℤ_[ℓ]`-Unit Vandermonde**. -/
theorem eisensteinResidualChar_regularity_and_vandermonde_unit
    {E : Type*} [Field E] [NumberField E] {N e ℓ : ℕ} [Fact ℓ.Prime]
    (he : 1 ≤ e) (hdiscr : (NumberField.discr E).natAbs ∣ N)
    (hreg : IsUnramifiedRegularPrime E N e ℓ) :
    Pairwise (fun i j : Fin 3 ↦ eisensteinResidualChar ℓ E e i ≠ eisensteinResidualChar ℓ E e j) ∧
      (∃ g₀ : Field.absoluteGaloisGroup E,
        let u := modEllCyclotomicChar ℓ E g₀; let z := localCyclotomicCharacter ℓ E g₀
        Function.Injective (eisensteinCharTuple (u : ZMod ℓ) e) ∧
          (eisensteinVandermonde (u : ZMod ℓ) e).det ≠ 0 ∧
          eisensteinDiscriminant (u : ZMod ℓ) e ≠ 0 ∧
          HasDistinctEigenvalues (Matrix.diagonal (eisensteinCharTuple (u : ZMod ℓ) e)) ∧
          IsUnit (eisensteinVandermonde (z : ℤ_[ℓ]) e).det ∧
          IsUnit (eisensteinDiscriminant (z : ℤ_[ℓ]) e)) ∧
      (Odd e → eisensteinCharTuple (-1 : ZMod ℓ) e = ![1, -1, 1]) := by
  have hbp := unramifiedRegular_basic_properties he hdiscr hreg
  obtain ⟨u, hu_det⟩ := (eisenstein_regularity_iff_not_totient_dvd (ℓ := ℓ) e).1.mp hbp.2.2.2.2.1
  obtain ⟨g₀, hg₀⟩ := (surjective_cyclotomicChars_of_not_dvd_discr hbp.2.2.2.1).2 u
  have hu_ne := (det_eisensteinVandermonde_ne_zero_iff u e).1.mp hu_det
  have hu_inj := (det_eisensteinVandermonde_ne_zero_iff u e).2.2.mpr hu_ne
  have hu_padic :
      IsUnit (eisensteinVandermonde (localCyclotomicCharacter ℓ E g₀ : ℤ_[ℓ]) e).det := by
    rw [← IsLocalRing.notMem_maximalIdeal, (PadicInt.irreducible_p (p := ℓ)).maximalIdeal_eq,
      Ideal.mem_span_singleton]; rintro ⟨q, hq⟩
    have hto : PadicInt.toZMod (localCyclotomicCharacter ℓ E g₀ : ℤ_[ℓ]) = (u : ZMod ℓ) := by
      simpa [modEllCyclotomicChar] using congrArg Units.val hg₀
    have hdm : PadicInt.toZMod (eisensteinVandermonde (localCyclotomicCharacter ℓ E g₀ : ℤ_[ℓ])
        e).det = (eisensteinVandermonde (u : ZMod ℓ) e).det := by
      rw [(det_eisensteinVandermonde_and_discr _ e).1, (det_eisensteinVandermonde_and_discr _ e).1]
      simp only [map_mul, map_pow, map_sub, map_add, map_one, hto]
    exact hu_det (hdm.symm.trans (by rw [hq, map_mul, map_natCast, ZMod.natCast_self, zero_mul]))
  refine ⟨fun i j hij hEq ↦ hij (hu_inj <| by
      have hv := congrArg (fun f : Field.absoluteGaloisGroup E →* (ZMod ℓ)ˣ ↦ (f g₀ : ZMod ℓ)) hEq
      have hm : ∀ k : Fin 3, ((eisensteinResidualChar ℓ E e k g₀ : (ZMod ℓ)ˣ) : ZMod ℓ) =
          eisensteinCharTuple (u : ZMod ℓ) e k := fun k ↦ by
        fin_cases k <;> simp [eisensteinResidualChar, eisensteinCharTuple, hg₀]
      rwa [hm i, hm j] at hv),
    ⟨g₀, by simpa [hg₀] using hu_inj, by simpa [hg₀] using hu_det,
      by simpa [hg₀] using (det_eisensteinVandermonde_ne_zero_iff u e).2.1.mpr hu_ne,
      ⟨1, eisensteinCharTuple (modEllCyclotomicChar ℓ E g₀ : ZMod ℓ) e,
        by simpa [hg₀] using hu_inj, by simp⟩, hu_padic, hu_padic.pow 2⟩,
    fun hodd ↦ by
      ext k; fin_cases k
      · rfl
      · exact hodd.neg_one_pow
      · change (-1 : ZMod ℓ) ^ (2 * e) = 1; rw [pow_mul, neg_one_sq, one_pow]⟩

/-! ### Section 2: Finite Abelian Character Projectors and Exact `Module.length` Splitting -/
section BasicCharDefs
variable {R G M : Type*} [CommRing R] [Group G] [AddCommGroup M] [Module R M]
  [DistribMulAction G M] [SMulCommClass G R M]
/-- The `χ`-isotypic character eigenspace `{x ∈ M | ∀ g, g • x = χ(g) • x}`. -/
@[expose] def charEigenspace (χ : G →* Rˣ) : Submodule R M where
  carrier := {x : M | ∀ g : G, g • x = (χ g : R) • x}
  zero_mem' _ := by simp
  add_mem' hx hy g := by rw [smul_add, hx g, hy g, smul_add]
  smul_mem' r _ hx g := by rw [smul_comm, hx g, smul_comm]
/-- Membership characterization for `charEigenspace`. -/
theorem mem_charEigenspace_iff {χ : G →* Rˣ} {x : M} :
    x ∈ charEigenspace (R := R) χ ↔ ∀ g : G, g • x = (χ g : R) • x := Iff.rfl
/-- The canonical character projector `e_χ(x) = |G|⁻¹ ∑_{g ∈ G} χ(g)⁻¹ • (g • x)`. -/
@[expose] def charProjector [Fintype G] (hG : IsUnit ((Fintype.card G : ℕ) : R)) (χ : G →* Rˣ) :
    M →ₗ[R] M :=
  (hG.unit⁻¹ : Rˣ).val • ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) •
    { toFun := fun x ↦ g • x, map_add' := smul_add g, map_smul' := fun r x ↦ smul_comm g r x }
/-- Pointwise evaluation of `charProjector`. -/
theorem charProjector_apply [Fintype G] (hG : IsUnit ((Fintype.card G : ℕ) : R)) (χ : G →* Rˣ)
    (x : M) : charProjector hG χ x = (hG.unit⁻¹ : Rˣ).val •
      ∑ g : G, (((χ g)⁻¹ : Rˣ) : R) • (g • x) := by simp [charProjector, LinearMap.sum_apply]
/-- The `ε`-eigenspace `{x ∈ M | c • x = ε • x}` of a distinguished element `c ∈ G`. -/
@[expose] def involutionSignSubmodule (c : G) (ε : Rˣ) : Submodule R M where
  carrier := {x : M | c • x = (ε : R) • x}
  zero_mem' := by simp
  add_mem' hx hy := by change c • _ = _; rw [smul_add, hx, hy, smul_add]
  smul_mem' r _ hx := by change c • _ = _; rw [smul_comm, hx, smul_comm]
/-- Membership characterization for `involutionSignSubmodule`. -/
@[simp] theorem mem_involutionSignSubmodule_iff {c : G} {ε : Rˣ} {x : M} :
    x ∈ involutionSignSubmodule (R := R) c ε ↔ c • x = (ε : R) • x := Iff.rfl
/-- Every element of `charEigenspace χ` is fixed by `charProjector hG χ`. -/
theorem charProjector_eq_self_of_mem [Fintype G] (hG : IsUnit ((Fintype.card G : ℕ) : R))
    {χ : G →* Rˣ} {x : M} (hx : x ∈ charEigenspace (R := R) χ) : charProjector hG χ x = x := by
  rw [charProjector_apply]
  simp_rw [show ∀ g : G, (((χ g)⁻¹ : Rˣ) : R) • (g • x) = x from fun g ↦ by
    rw [mem_charEigenspace_iff.mp hx g, smul_smul, ← Units.val_mul, inv_mul_cancel,
      Units.val_one, one_smul]]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul R, smul_smul,
    inv_unit_mul_self hG, one_smul]
end BasicCharDefs
/-- **Galois Root-of-Unity Bound Over Number Fields**: `(χ σ) ^ Module.finrank ℚ E = 1`. -/
theorem galoisChar_pow_finrank_eq_one {E R : Type*} [Field E] [NumberField E] [IsGalois ℚ E]
    [CommRing R] (χ : (E ≃ₐ[ℚ] E) →* Rˣ) (σ : E ≃ₐ[ℚ] E) : χ σ ^ Module.finrank ℚ E = 1 := by
  rw [← show Fintype.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E by
    rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E],
    ← map_pow, pow_card_eq_one, map_one]
/-- **First Orthogonality Relation** over any integral domain `R`. -/
theorem sum_char_eq_zero_of_ne_one {R G : Type*} [CommRing R] [IsDomain R] [Group G] [Fintype G]
    {χ : G →* Rˣ} (hχ : χ ≠ 1) : ∑ g : G, (χ g : R) = 0 := by
  obtain ⟨g₀, hg₀⟩ : ∃ g₀ : G, χ g₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact hχ (MonoidHom.ext hall)
  have hs : (χ g₀ : R) * ∑ g : G, (χ g : R) = ∑ g : G, (χ g : R) := by
    rw [Finset.mul_sum]; exact Fintype.sum_equiv (Equiv.mulLeft g₀) _ _ fun g ↦ by simp [map_mul]
  exact (mul_eq_zero.mp (show ((χ g₀ : R) - 1) * ∑ g : G, (χ g : R) = 0 by
    rw [sub_mul, one_mul, hs, sub_self])).resolve_left (sub_ne_zero.mpr fun h ↦ hg₀ (Units.ext h))
/-- **Row and Column Character Orthogonality** over any integral domain `R` with enough roots. -/
theorem char_orthogonality_row_and_col {R G : Type*} [CommRing R] [IsDomain R] [CommGroup G]
    [Fintype G] [DecidableEq G] [DecidableEq (G →* Rˣ)]
    [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)] :
    (∀ χ₁ χ₂ : G →* Rˣ, ∑ g : G, (χ₁ g : R) * (((χ₂ g)⁻¹ : Rˣ) : R) =
        if χ₁ = χ₂ then (Fintype.card G : R) else 0) ∧
      (∀ g : G, ∑ χ : G →* Rˣ, (χ g : R) = if g = 1 then (Fintype.card G : R) else 0) := by
  refine ⟨fun χ₁ χ₂ ↦ ?_, fun g ↦ ?_⟩
  · by_cases h : χ₁ = χ₂
    · subst h; simp [← Units.val_mul]
    · simp only [h, ↓reduceIte]
      let ψ : G →* Rˣ :=
        ⟨⟨fun g ↦ χ₁ g * (χ₂ g)⁻¹, by simp⟩, fun _ _ ↦ by simp [map_mul]; ac_rfl⟩
      simpa [ψ] using sum_char_eq_zero_of_ne_one (χ := ψ) fun h1 ↦
        h (MonoidHom.ext fun g ↦ eq_of_mul_inv_eq_one (DFunLike.congr_fun h1 g))
  · by_cases hg : g = 1
    · subst hg; simp only [↓reduceIte, map_one, Units.val_one, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      rw [← Nat.card_eq_fintype_card, CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity G R,
        Nat.card_eq_fintype_card]
    · simp only [hg, ↓reduceIte]
      obtain ⟨χ₀, hχ₀⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity G R hg
      have hs : (χ₀ g : R) * ∑ χ : G →* Rˣ, (χ g : R) = ∑ χ : G →* Rˣ, (χ g : R) := by
        rw [Finset.mul_sum]
        exact Fintype.sum_equiv (Equiv.mulLeft χ₀) _ _ fun χ ↦ by simp [MonoidHom.mul_apply]
      exact (mul_eq_zero.mp (show ((χ₀ g : R) - 1) * ∑ χ : G →* Rˣ, (χ g : R) = 0 by
        rw [sub_mul, one_mul, hs, sub_self])).resolve_left
        (sub_ne_zero.mpr fun h ↦ hχ₀ (Units.ext h))
/-- `charProjector hG χ x` always lies in `charEigenspace χ`. -/
theorem charProjector_apply_mem {R G M : Type*} [CommRing R] [CommGroup G] [Fintype G]
    [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
    (hG : IsUnit ((Fintype.card G : ℕ) : R)) (χ : G →* Rˣ) (x : M) :
    charProjector hG χ x ∈ charEigenspace (R := R) χ := by
  have _ : SMulCommClass R G M := SMulCommClass.symm G R M
  intro h
  rw [charProjector_apply, smul_comm h (hG.unit⁻¹ : Rˣ).val,
    smul_comm (χ h : R) (hG.unit⁻¹ : Rˣ).val]
  refine congrArg ((hG.unit⁻¹ : Rˣ).val • ·) ?_; rw [Finset.smul_sum, Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g ↦ ?_
  change h • (((χ g)⁻¹ : Rˣ) : R) • (g • x) = (χ h : R) • (((χ (h * g))⁻¹ : Rˣ) : R) • ((h * g) • x)
  rw [smul_comm h (((χ g)⁻¹ : Rˣ) : R), ← mul_smul, map_mul, mul_inv, Units.val_mul, smul_smul,
    ← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
/-- **Involution Sign Dichotomy**: for `c * c = 1` and domain `R`, `χ c = 1 ∨ χ c = -1`. -/
theorem char_involution_eq_one_or_neg_one {R G : Type*} [CommRing R] [IsDomain R] [Group G]
    {c : G} (hc : c * c = 1) (χ : G →* Rˣ) : χ c = 1 ∨ χ c = -1 :=
  (sq_eq_one_iff.mp (by rw [sq, ← Units.val_mul, ← map_mul, hc, map_one, Units.val_one])).imp
    Units.ext Units.ext
section AbelianCharDecomp
variable {R G M : Type*} [CommRing R] [IsDomain R] [CommGroup G] [Fintype G]
  [HasEnoughRootsOfUnity R (Monoid.exponent G)] [Fintype (G →* Rˣ)]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
/-- **Idempotence, Orthogonality, Completeness, and Exact Range of Character Projectors**. -/
theorem charProjector_idempotent_orthogonal_complete (hG : IsUnit ((Fintype.card G : ℕ) : R)) :
    (∀ χ : G →* Rˣ, (charProjector (M := M) hG χ).comp (charProjector hG χ) = charProjector hG χ) ∧
      (∀ χ₁ χ₂ : G →* Rˣ, χ₁ ≠ χ₂ → (charProjector (M := M) hG χ₁).comp (charProjector hG χ₂) = 0) ∧
      (∑ χ : G →* Rˣ, charProjector (M := M) hG χ = LinearMap.id) ∧
      (∀ χ : G →* Rˣ, LinearMap.range (charProjector (M := M) hG χ) = charEigenspace χ) := by
  classical
  refine ⟨fun χ ↦ LinearMap.ext fun x ↦
      charProjector_eq_self_of_mem hG (charProjector_apply_mem hG χ x),
    fun χ₁ χ₂ hne ↦ LinearMap.ext fun x ↦ ?_, LinearMap.ext fun x ↦ ?_, fun χ ↦ le_antisymm
      (by rintro _ ⟨x, rfl⟩; exact charProjector_apply_mem hG χ x)
      (fun x hx ↦ ⟨x, charProjector_eq_self_of_mem hG hx⟩)⟩
  · have hm := mem_charEigenspace_iff.mp (charProjector_apply_mem hG χ₂ x)
    rw [LinearMap.comp_apply, charProjector_apply, LinearMap.zero_apply,
      show ∑ g : G, (((χ₁ g)⁻¹ : Rˣ) : R) • (g • charProjector hG χ₂ x) =
        (∑ g : G, (χ₂ g : R) * (((χ₁ g)⁻¹ : Rˣ) : R)) • charProjector hG χ₂ x by
        rw [Finset.sum_smul]
        exact Finset.sum_congr rfl fun g _ ↦ by rw [hm g, smul_smul, mul_comm],
      (char_orthogonality_row_and_col (R := R) (G := G)).1 χ₂ χ₁,
      ite_eq_right_iff.mpr fun h ↦ absurd h hne.symm, zero_smul, smul_zero]
  · rw [LinearMap.sum_apply, LinearMap.id_apply]
    simp_rw [charProjector_apply]; rw [← Finset.smul_sum, Finset.sum_comm]
    simp_rw [show ∀ g : G, ∑ χ : G →* Rˣ, (((χ g)⁻¹ : Rˣ) : R) • (g • x) =
        if g = 1 then ((Fintype.card G : ℕ) : R) • (g • x) else 0 from fun g ↦ by
      rw [← Finset.sum_smul]
      have hcol := (char_orthogonality_row_and_col (R := R) (G := G)).2 g⁻¹
      simp only [map_inv, inv_eq_one] at hcol; rw [hcol, ite_smul, zero_smul]]
    rw [Finset.sum_ite_eq' Finset.univ (1 : G) (fun g ↦ ((Fintype.card G : ℕ) : R) • (g • x))]
    simp only [Finset.mem_univ, ↓reduceIte, one_smul]
    rw [smul_smul, inv_unit_mul_self hG, one_smul]
/-- **Canonical Direct-Sum Character-Eigenspace Decomposition**. -/
@[expose] def charEigenspaceEquivPi (hG : IsUnit ((Fintype.card G : ℕ) : R)) :
    M ≃ₗ[R] (∀ χ : G →* Rˣ, charEigenspace (R := R) (M := M) χ) :=
  let hprop := charProjector_idempotent_orthogonal_complete (M := M) hG
  { toFun := fun x χ ↦ ⟨charProjector hG χ x, charProjector_apply_mem hG χ x⟩
    invFun := fun f ↦ ∑ χ : G →* Rˣ, (f χ).1
    map_add' := fun x y ↦ funext fun χ ↦ Subtype.ext (map_add _ x y)
    map_smul' := fun r x ↦ funext fun χ ↦ Subtype.ext (map_smul _ r x)
    left_inv := fun x ↦ by simpa [LinearMap.sum_apply] using LinearMap.congr_fun hprop.2.2.1 x
    right_inv := fun f ↦ funext fun χ ↦ Subtype.ext <| by
      classical
      dsimp only; rw [map_sum, Finset.sum_eq_single χ]
      · exact charProjector_eq_self_of_mem hG (f χ).2
      · intro ψ _ hψ; have := LinearMap.congr_fun (hprop.2.1 χ ψ hψ.symm) (f ψ).1
        rwa [LinearMap.comp_apply, charProjector_eq_self_of_mem hG (f ψ).2] at this
      · exact fun h ↦ absurd (Finset.mem_univ χ) h }
/-- **Exact `Module.length` Decomposition Over Character Eigenspaces**. -/
theorem length_eq_sum_charEigenspace (hG : IsUnit ((Fintype.card G : ℕ) : R)) :
    Module.length R M = ∑ χ : G →* Rˣ, Module.length R (charEigenspace (R := R) (M := M) χ) := by
  rw [(charEigenspaceEquivPi (M := M) hG).length_eq, Module.length_pi_of_fintype]
/-- **Parity-Filtered Direct-Sum Decomposition and Exact `Module.length` Sum**. -/
theorem involutionSignSubmodule_equiv_and_length [DecidableEq Rˣ]
    (hG : IsUnit ((Fintype.card G : ℕ) : R)) {c : G} (hc : c * c = 1)
    {ε : Rˣ} (hε : ε * ε = 1) (h2 : IsUnit (2 : R)) :
    let P := {χ : G →* Rˣ // χ c = ε}
    Nonempty (involutionSignSubmodule (R := R) (M := M) c ε ≃ₗ[R]
        (∀ χ : P, charEigenspace (R := R) (M := M) χ.1)) ∧
      Module.length R (involutionSignSubmodule (R := R) (M := M) c ε) =
        ∑ χ : P, Module.length R (charEigenspace (R := R) (M := M) χ.1) := by
  classical
  intro P; let e0 := charEigenspaceEquivPi (M := M) hG
  have hεc : ε = 1 ∨ ε = -1 := char_involution_eq_one_or_neg_one (G := Rˣ) hε (MonoidHom.id Rˣ)
  have hc_e0 : ∀ (x : M) (χ : G →* Rˣ), (e0 (c • x) χ).1 = (χ c : R) • (e0 x χ).1 := fun x χ ↦ by
    have hcx : c • x = e0.symm (fun ψ ↦ (ψ c : R) • e0 x ψ) := by
      conv_lhs => rw [← e0.symm_apply_apply x]
      change c • ∑ ψ : G →* Rˣ, (e0 x ψ).1 = ∑ ψ : G →* Rˣ, (ψ c : R) • (e0 x ψ).1
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun ψ _ ↦ mem_charEigenspace_iff.mp (e0 x ψ).2 c
    rw [hcx, e0.apply_symm_apply]; rfl
  have hzero : ∀ (χ : G →* Rˣ), χ c ≠ ε →
      ∀ x ∈ involutionSignSubmodule (R := R) (M := M) c ε, (e0 x χ).1 = 0 := fun χ hne x hx ↦ by
    have hdu : IsUnit ((χ c : R) - (ε : R)) := by
      rcases char_involution_eq_one_or_neg_one hc χ with h1 | hm1 <;> rcases hεc with he1 | hem1
      · exact absurd (h1.trans he1.symm) hne
      · simpa [h1, hem1, one_add_one_eq_two] using h2
      · rw [hm1, he1]; simpa [show (-1 : R) - 1 = -(2 : R) by ring] using h2.neg
      · exact absurd (hm1.trans hem1.symm) hne
    have hact : (χ c : R) • (e0 x χ).1 = (ε : R) • (e0 x χ).1 := by
      rw [← hc_e0 x χ, mem_involutionSignSubmodule_iff.mp hx, map_smul]; rfl
    have hk := congrArg ((hdu.unit⁻¹ : Rˣ).val • ·) (show ((χ c : R) - (ε : R)) • (e0 x χ).1 = 0 by
      rw [sub_smul, hact, sub_self])
    rwa [smul_smul, inv_unit_mul_self hdu, one_smul, smul_zero] at hk
  let e : involutionSignSubmodule (R := R) (M := M) c ε ≃ₗ[R]
      (∀ χ : P, charEigenspace (R := R) (M := M) χ.1) :=
    { toFun := fun x χ ↦ e0 x.1 χ.1
      invFun := fun f ↦ ⟨∑ χ : P, (f χ).1, Submodule.sum_mem _ fun χ _ ↦ by
        rw [mem_involutionSignSubmodule_iff, mem_charEigenspace_iff.mp (f χ).2 c, χ.2]⟩
      map_add' := fun x y ↦ funext fun χ ↦ Subtype.ext (map_add _ x.1 y.1)
      map_smul' := fun r x ↦ funext fun χ ↦ Subtype.ext (map_smul _ r x.1)
      left_inv := fun x ↦ Subtype.ext <| by
        rw [← e0.left_inv x.1]; symm; change ∑ χ : G →* Rˣ, (e0 x.1 χ).1 = ∑ χ : P, (e0 x.1 χ.1).1
        rw [← Finset.sum_subset (Finset.filter_subset (fun χ : G →* Rˣ ↦ χ c = ε) Finset.univ)
          fun χ _ hn ↦ hzero χ (fun h ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)) x.1 x.2]
        exact Finset.sum_subtype _ (fun _ ↦ by simp) (fun χ ↦ (e0 x.1 χ).1)
      right_inv := fun f ↦ funext fun χ ↦ by
        let g : ∀ ψ : G →* Rˣ, charEigenspace (R := R) (M := M) ψ :=
          fun ψ ↦ if h : ψ c = ε then f ⟨ψ, h⟩ else 0
        have hs : (∑ ψ : P, (f ψ).1) = e0.symm g := by
          change _ = ∑ ψ : G →* Rˣ, (g ψ).1; symm
          rw [← Finset.sum_subset (Finset.filter_subset (fun ψ : G →* Rˣ ↦ ψ c = ε) Finset.univ)
            fun ψ _ hn ↦ by
              have hne : ψ c ≠ ε := fun h ↦ hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
              simp [g, hne]]
          exact (Finset.sum_subtype _ (fun _ ↦ by simp) (fun ψ ↦ (g ψ).1)).trans
            (Finset.sum_congr rfl fun ψ _ ↦ by simp [g, ψ.2])
        change e0 (∑ ψ : P, (f ψ).1) χ.1 = f χ
        rw [hs, e0.apply_symm_apply]; change (if h : χ.1 c = ε then f ⟨χ.1, h⟩ else 0) = f χ
        split_ifs with h
        · rfl
        · exact absurd χ.2 h }
  exact ⟨⟨e⟩, by rw [e.length_eq, Module.length_pi_of_fintype]⟩
end AbelianCharDecomp

/-! ### Section 3: Abelian CM Fields Inside `CyclotomicField M ℚ` and Unramified DVRs -/
section ArtinCyclotomic
variable {E : Type*} [Field E] [NumberField E] [IsGalois ℚ E] {M : ℕ} [NeZero M]
/-- **Surjective Artin Quotient from a Cyclotomic Embedding**: `(ZMod M)ˣ →* (E ≃ₐ[ℚ] E)`. -/
@[expose] def artinQuotOfCycloEmbed (ι : E →ₐ[ℚ] CyclotomicField M ℚ) : (ZMod M)ˣ →* (E ≃ₐ[ℚ] E) :=
  have _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let eImg : E ≃ₐ[ℚ] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have _ : IsGalois ℚ ι.fieldRange := IsGalois.of_algEquiv eImg
  let conjAut : (ι.fieldRange ≃ₐ[ℚ] ι.fieldRange) →* (E ≃ₐ[ℚ] E) :=
    ⟨⟨fun σ ↦ (eImg.trans σ).trans eImg.symm, AlgEquiv.ext fun _ ↦ by simp⟩,
      fun _ _ ↦ AlgEquiv.ext fun _ ↦ by simp⟩
  conjAut.comp ((AlgEquiv.restrictNormalHom ι.fieldRange).comp
    (IsCyclotomicExtension.Rat.galEquivZMod M (CyclotomicField M ℚ)).symm.toMonoidHom)
/-- Compatibility of `artinQuotOfCycloEmbed ι` with the cyclotomic Galois action on `ι x`. -/
theorem artinQuotOfCycloEmbed_spec (ι : E →ₐ[ℚ] CyclotomicField M ℚ) (u : (ZMod M)ˣ) (x : E) :
    have _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
      CyclotomicField.isCyclotomicExtension M ℚ
    ι (artinQuotOfCycloEmbed ι u x) =
      (IsCyclotomicExtension.Rat.galEquivZMod M (CyclotomicField M ℚ)).symm u (ι x) :=
  have _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  let eImg : E ≃ₐ[ℚ] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have _ : IsGalois ℚ ι.fieldRange := IsGalois.of_algEquiv eImg
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod M (CyclotomicField M ℚ)).symm u
  (congrArg Subtype.val (eImg.apply_symm_apply
    ((AlgEquiv.restrictNormalHom ι.fieldRange σ) (eImg x)))).trans
    (AlgEquiv.restrictNormal_commutes σ ι.fieldRange (eImg x))
/-- **Surjectivity of `artinQuotOfCycloEmbed` and Degree Divisibility `[E : ℚ] ∣ φ(M)`**. -/
theorem artinQuotOfCycloEmbed_surjective_and_dvd (ι : E →ₐ[ℚ] CyclotomicField M ℚ) :
    Function.Surjective (artinQuotOfCycloEmbed ι) ∧ Module.finrank ℚ E ∣ M.totient := by
  have _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have _ : IsGalois ℚ (CyclotomicField M ℚ) :=
    IsCyclotomicExtension.isGalois {M} ℚ (CyclotomicField M ℚ)
  let eImg : E ≃ₐ[ℚ] ι.fieldRange := AlgEquiv.ofInjectiveField ι
  have _ : IsGalois ℚ ι.fieldRange := IsGalois.of_algEquiv eImg
  have hsurj : Function.Surjective (artinQuotOfCycloEmbed ι) := fun τ ↦ by
    obtain ⟨σ, hσ⟩ := AlgEquiv.restrictNormalHom_surjective (CyclotomicField M ℚ)
      ((eImg.symm.trans τ).trans eImg)
    refine ⟨IsCyclotomicExtension.Rat.galEquivZMod M (CyclotomicField M ℚ) σ,
      AlgEquiv.ext fun x ↦ ι.injective ?_⟩
    change ι _ = ι _; rw [artinQuotOfCycloEmbed_spec, MulEquiv.symm_apply_apply]
    have hc := AlgEquiv.restrictNormal_commutes σ ι.fieldRange (eImg x)
    rw [show σ.restrictNormal ι.fieldRange = (eImg.symm.trans τ).trans eImg from hσ,
      AlgEquiv.trans_apply, AlgEquiv.trans_apply, eImg.symm_apply_apply] at hc; exact hc.symm
  refine ⟨hsurj, ?_⟩
  rw [← IsGalois.card_aut_eq_finrank ℚ E, ← ZMod.card_units_eq_totient M,
    ← Nat.card_eq_fintype_card,
    ← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective _ hsurj).toEquiv]
  exact ⟨Nat.card (artinQuotOfCycloEmbed ι).ker, by
    rw [mul_comm, ← Subgroup.index_eq_card, Subgroup.card_mul_index]⟩
/-- **CM Complex Conjugation Matches `-1 ∈ (ZMod M)ˣ`**. -/
theorem artinQuotOfCycloEmbed_neg_one [IsCMField E] (ι : E →ₐ[ℚ] CyclotomicField M ℚ) :
    2 < M ∧ artinQuotOfCycloEmbed ι (-1) = (IsCMField.complexConj E).restrictScalars ℚ := by
  have _ : IsCyclotomicExtension {M} ℚ (CyclotomicField M ℚ) :=
    CyclotomicField.isCyclotomicExtension M ℚ
  have hdvd : 2 ∣ M.totient :=
    dvd_trans (by rw [IsTotallyComplex.finrank E]; exact dvd_mul_right 2 _)
      (artinQuotOfCycloEmbed_surjective_and_dvd ι).2
  refine ⟨by by_contra hle; have := NeZero.pos M
             interval_cases M <;> exact absurd hdvd (by decide), ?_⟩
  let φ : CyclotomicField M ℚ →+* ℂ := Classical.arbitrary _
  let σ := (IsCyclotomicExtension.Rat.galEquivZMod M (CyclotomicField M ℚ)).symm (-1)
  have hσ_conj : ∀ y : CyclotomicField M ℚ, φ (σ y) = star (φ y) := by
    let ζ := IsCyclotomicExtension.zeta M ℚ (CyclotomicField M ℚ)
    have hζ := IsCyclotomicExtension.zeta_spec M ℚ (CyclotomicField M ℚ)
    have hσζ : σ ζ = ζ⁻¹ := by
      have hp := IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq M
        (CyclotomicField M ℚ) σ hζ.pow_eq_one
      rw [MulEquiv.apply_symm_apply, show ((-1 : (ZMod M)ˣ) : ZMod M).val = M - 1 by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne M)
        rw [Units.val_neg, Units.val_one, ZMod.val_neg_one]; rfl] at hp
      exact hp.trans (eq_inv_of_mul_eq_one_left (by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.succ_le_of_lt (NeZero.pos M)), hζ.pow_eq_one]))
    have hstarζ : φ (σ ζ) = star (φ ζ) := by
      rw [hσζ, map_inv₀]
      have hn : ‖φ ζ‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne M)).mp
        (by rw [← norm_pow, ← map_pow, hζ.pow_eq_one, map_one, norm_one])
      exact (eq_inv_of_mul_eq_one_right (by
        rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_eq_one, Complex.normSq_eq_norm_sq,
          hn, one_pow])).symm
    exact fun y ↦ (Algebra.adjoin_le (Set.singleton_subset_iff.mpr hstarζ) :
      _ ≤ AlgHom.equalizer (φ.comp σ.toRingHom).toRatAlgHom ((starRingEnd ℂ).comp φ).toRatAlgHom)
      ((IsCyclotomicExtension.adjoin_primitive_root_eq_top (A := ℚ) hζ) ▸ Algebra.mem_top)
  refine AlgEquiv.ext fun x ↦ (φ.comp ι.toRingHom).injective ?_
  change φ (ι (artinQuotOfCycloEmbed ι (-1) x)) = φ (ι (IsCMField.complexConj E x))
  rw [artinQuotOfCycloEmbed_spec, hσ_conj (ι x), RCLike.star_def]
  exact (IsCMField.complexEmbedding_complexConj E (φ.comp ι.toRingHom) x).symm
/-- Pullback of a Galois character `χ : Gal(E/ℚ) →* Rˣ` to a Dirichlet character of level `M`. -/
@[expose] def dirichletCharOfGaloisChar {R : Type*} [CommRing R] (ι : E →ₐ[ℚ] CyclotomicField M ℚ)
    (χ : (E ≃ₐ[ℚ] E) →* Rˣ) : DirichletCharacter R M :=
  MulChar.ofUnitHom (χ.comp (artinQuotOfCycloEmbed ι))
/-- **Galois-to-Dirichlet Character Dictionary**. -/
theorem dirichletCharOfGaloisChar_properties {R : Type*} [IsCMField E] [CommRing R]
    (ι : E →ₐ[ℚ] CyclotomicField M ℚ) :
    Function.Injective (dirichletCharOfGaloisChar (R := R) ι) ∧
      (∀ (χ : (E ≃ₐ[ℚ] E) →* Rˣ) (u : (ZMod M)ˣ),
        ∃ ζ : Rˣ, (ζ : R) = dirichletCharOfGaloisChar ι χ u ∧ ζ ^ Module.finrank ℚ E = 1) ∧
      (∀ χ : (E ≃ₐ[ℚ] E) →* Rˣ, dirichletCharOfGaloisChar ι χ (-1) = -1 ↔
        ((χ ((IsCMField.complexConj E).restrictScalars ℚ) : Rˣ) : R) = -1) := by
  have hsurj := (artinQuotOfCycloEmbed_surjective_and_dvd ι).1
  refine ⟨fun χ₁ χ₂ h ↦ MonoidHom.ext fun σ ↦ by
      obtain ⟨u, rfl⟩ := hsurj σ
      simpa [dirichletCharOfGaloisChar, Units.ext_iff] using DFunLike.congr_fun h (u : ZMod M),
    fun χ u ↦ ⟨χ (artinQuotOfCycloEmbed ι u), by simp [dirichletCharOfGaloisChar],
      galoisChar_pow_finrank_eq_one χ (artinQuotOfCycloEmbed ι u)⟩, fun χ ↦ ?_⟩
  have hv : dirichletCharOfGaloisChar ι χ ((-1 : (ZMod M)ˣ) : ZMod M) =
      (χ ((IsCMField.complexConj E).restrictScalars ℚ) : R) := by
    rw [dirichletCharOfGaloisChar, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe]
    simp [(artinQuotOfCycloEmbed_neg_one ι).2]
  simpa only [Units.val_neg, Units.val_one] using ⟨fun h ↦ hv.symm.trans h, fun h ↦ hv.trans h⟩
end ArtinCyclotomic
/-- **Canonical Root-of-Unity Supply in `𝓞 (CyclotomicField d ℚ)`**. -/
theorem hasEnoughRootsOfUnity_ringOfIntegers_cyclotomic (d : ℕ) [NeZero d] :
    HasEnoughRootsOfUnity (𝓞 (CyclotomicField d ℚ)) d :=
  have _ : IsCyclotomicExtension {d} ℚ (CyclotomicField d ℚ) :=
    CyclotomicField.isCyclotomicExtension d ℚ
  let hζ := IsCyclotomicExtension.zeta_spec d ℚ (CyclotomicField d ℚ)
  ⟨⟨hζ.toInteger, hζ.toInteger_isPrimitiveRoot⟩, rootsOfUnity.isCyclic _ _⟩
/-- **Canonical Unramified `ℓ`-Adic DVR Extension Containing `μ_d`** whenever `ℓ ∤ d`. -/
theorem exists_unramified_padic_dvr_with_rootsOfUnity {d ℓ : ℕ} [NeZero d] [hℓ : Fact ℓ.Prime]
    (hnd : ¬ (ℓ ∣ d)) :
    ∃ (𝔭 : HeightOneSpectrum (𝓞 (CyclotomicField d ℚ)))
      (_ : Algebra ℤ_[ℓ] (𝔭.adicCompletionIntegers (CyclotomicField d ℚ))),
      (ℓ : 𝓞 (CyclotomicField d ℚ)) ∈ 𝔭.asIdeal ∧
        Irreducible (ℓ : 𝔭.adicCompletionIntegers (CyclotomicField d ℚ)) ∧
        IsUnit (d : 𝔭.adicCompletionIntegers (CyclotomicField d ℚ)) ∧
        HasEnoughRootsOfUnity (𝔭.adicCompletionIntegers (CyclotomicField d ℚ)) d := by
  let K := CyclotomicField d ℚ
  have _ : IsCyclotomicExtension {d} ℚ K := CyclotomicField.isCyclotomicExtension d ℚ
  have _ : NumberField K := IsCyclotomicExtension.numberField {d} ℚ K
  let vℓ : HeightOneSpectrum ℤ := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨ℓ, hℓ.out⟩
  have hvℓ : vℓ.asIdeal = Ideal.span {(ℓ : ℤ)} := by
    have hsp := Rat.HeightOneSpectrum.span_natGenerator vℓ
    rw [show Rat.HeightOneSpectrum.natGenerator vℓ = ℓ from congrArg Subtype.val
      ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply ⟨ℓ, hℓ.out⟩)] at hsp
    have hid : (Rat.IsIntegralClosure.intEquiv ℤ : ℤ →+* ℤ) = RingHom.id ℤ := Subsingleton.elim _ _
    exact ((Ideal.map_id vℓ.asIdeal).symm.trans
      (congrArg (Ideal.map · vℓ.asIdeal) hid).symm).trans hsp.symm
  obtain ⟨Q, hQp, hQu⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain (R := ℤ)
    (S := 𝓞 K) vℓ.asIdeal fun x hx ↦ by
      rw [FaithfulSMul.algebraMap_injective ℤ (𝓞 K) ((RingHom.mem_ker.mp hx).trans
        (map_zero _).symm)]; exact vℓ.asIdeal.zero_mem
  let 𝔭 : HeightOneSpectrum (𝓞 K) := ⟨Q, hQp, fun hb ↦ vℓ.ne_bot <| by
    rw [← hQu, Ideal.under_def, hb]
    exact Ideal.comap_bot_of_injective _ (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))⟩
  have _ : 𝔭.asIdeal.LiesOver vℓ.asIdeal := ⟨hQu.symm⟩
  have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(ℓ : ℤ)}) := ⟨(hvℓ ▸ hQu).symm⟩
  let ePadic : ℤ_[ℓ] ≃+* vℓ.adicCompletionIntegers ℚ :=
    let _ : Algebra ℤ (vℓ.adicCompletionIntegers ℚ) := Ring.toIntAlgebra _
    (PadicInt.adicCompletionIntegersEquiv ℤ ⟨ℓ, hℓ.out⟩).toRingEquiv
  let _ : Algebra (vℓ.adicCompletionIntegers ℚ) (𝔭.adicCompletionIntegers K) :=
    HeightOneSpectrum.adicCompletionIntegersExtensionAlgebra (R := ℤ) (K := ℚ) (B := 𝓞 K) (L := K)
      vℓ 𝔭
  let alg : Algebra ℤ_[ℓ] (𝔭.adicCompletionIntegers K) :=
    ((HeightOneSpectrum.adicCompletionIntegersExtension ℚ K vℓ 𝔭).comp ePadic.toRingHom).toAlgebra
  have hirr_vℓ : Irreducible (ℓ : vℓ.adicCompletionIntegers ℚ) :=
    (map_natCast ePadic ℓ) ▸ (PadicInt.irreducible_p (p := ℓ)).map ePadic.toMulEquiv
  have hmax : Ideal.span {(ℓ : 𝔭.adicCompletionIntegers K)} =
      IsLocalRing.maximalIdeal (𝔭.adicCompletionIntegers K) := by
    have h1 := HeightOneSpectrum.map_maximalIdeal_adicCompletionIntegers_eq_pow (R := ℤ) (K := ℚ)
      (B := 𝓞 K) (L := K) vℓ 𝔭
    rwa [IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd ℓ K 𝔭.asIdeal hnd, pow_one,
      hirr_vℓ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton,
      HeightOneSpectrum.algebraMap_adicCompletionIntegersExtensionAlgebra, map_natCast] at h1
  have hirr_ℓ := (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax.symm
  have hroots : HasEnoughRootsOfUnity (𝔭.adicCompletionIntegers K) d := by
    have _ := hasEnoughRootsOfUnity_ringOfIntegers_cyclotomic d
    obtain ⟨ζ, hζ⟩ := HasEnoughRootsOfUnity.exists_isPrimitiveRoot (𝓞 K) d
    exact ⟨⟨algebraMap (𝓞 K) _ ζ, hζ.map_of_injective fun x y h ↦
      RingOfIntegers.ext ((algebraMap K (𝔭.adicCompletion K)).injective (congrArg Subtype.val h))⟩,
      rootsOfUnity.isCyclic _ _⟩
  exact ⟨𝔭, alg, by
      have h1 : (ℓ : ℤ) ∈ Ideal.span {(ℓ : ℤ)} := Ideal.mem_span_singleton_self _
      rw [← hvℓ, ← hQu, Ideal.under_def, Ideal.mem_comap] at h1; simpa using h1,
    hirr_ℓ, isUnit_natCast_of_irreducible_not_dvd hℓ.out hirr_ℓ hmax hnd, hroots⟩

/-! ### Section 4: Canonical `Gal(E/ℚ)`-Action on `Sha`, Base Change, and Length Sums -/
/-- **Galois Invariance of `primesAboveSet E M`**. -/
theorem equivOfRingEquiv_mem_primesAboveSet_iff {E : Type*} [Field E] [NumberField E]
    (τ : E ≃ₐ[ℚ] E) (M : ℕ) (v : HeightOneSpectrum (𝓞 E)) :
    HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv τ).toRingEquiv v ∈
        primesAboveSet E M ↔ v ∈ primesAboveSet E M := by
  rw [mem_primesAboveSet_iff, mem_primesAboveSet_iff]
  change ((RingOfIntegers.mapAlgEquiv τ).toRingEquiv.symm (M : 𝓞 E)) ∈ v.asIdeal ↔ _
  rw [map_natCast]
private abbrev GalInvSet (E : Type*) [Field E] [NumberField E]
    (S : Set (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ (τ : E ≃ₐ[ℚ] E) (v : HeightOneSpectrum (𝓞 E)),
    HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv τ).toRingEquiv v ∈ S ↔ v ∈ S
private abbrev LiftsAut (E : Type*) [Field E] [NumberField E] (τ : E ≃ₐ[ℚ] E)
    (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) : Prop :=
  ∀ a : E, τL (algebraMap E (AlgebraicClosure E) a) = algebraMap E (AlgebraicClosure E) (τ a)
section PrivateGaloisActionOnSha
variable {E : Type*} [Field E] [NumberField E]
private theorem liftsAut_symm {τ : E ≃ₐ[ℚ] E} {τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E}
    (h : LiftsAut E τ τL) : LiftsAut E τ.symm τL.symm := fun a ↦
  τL.injective (by rw [AlgEquiv.apply_symm_apply, h, AlgEquiv.apply_symm_apply])
omit [NumberField E] in
private theorem equivOfRingEquiv_symm_cancel (e : 𝓞 E ≃+* 𝓞 E) (v : HeightOneSpectrum (𝓞 E)) :
    HeightOneSpectrum.equivOfRingEquiv e (HeightOneSpectrum.equivOfRingEquiv e.symm v) = v :=
  HeightOneSpectrum.ext <| Ideal.ext fun a ↦ by
    change e (e.symm a) ∈ v.asIdeal ↔ a ∈ v.asIdeal; rw [e.apply_symm_apply]
private theorem normal_rat_algClosure : Normal ℚ (AlgebraicClosure E) :=
  have _ : Algebra.IsAlgebraic ℚ E := Algebra.IsAlgebraic.of_finite ℚ E
  have _ : Algebra.IsAlgebraic ℚ (AlgebraicClosure E) := Algebra.IsAlgebraic.trans ℚ E _
  { splits' := fun _ ↦ IsAlgClosed.splits _ }
private def galLiftOfAut (τ : E ≃ₐ[ℚ] E) : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E :=
  let _ := normal_rat_algClosure (E := E); τ.liftNormal (AlgebraicClosure E)
private theorem galLiftOfAut_commutes (τ : E ≃ₐ[ℚ] E) : LiftsAut E τ (galLiftOfAut τ) := fun a ↦
  let _ := normal_rat_algClosure (E := E); AlgEquiv.liftNormal_commutes τ (AlgebraicClosure E) a
private def conjGalContHom {K : Type*} [Field K] [Algebra ℚ K] [Algebra E K]
    [Algebra.IsAlgebraic E K] (τ : E ≃ₐ[ℚ] E) (τK : K ≃ₐ[ℚ] K)
    (hτK : ∀ a : E, τK (algebraMap E K a) = algebraMap E K (τ a)) : Gal(K/E) →ₜ* Gal(K/E) :=
  have hτKs : ∀ a : E, τK.symm (algebraMap E K a) = algebraMap E K (τ.symm a) := fun a ↦
    τK.injective (by rw [AlgEquiv.apply_symm_apply, hτK, AlgEquiv.apply_symm_apply])
  let hom : Gal(K/E) →* Gal(K/E) :=
    ⟨⟨fun g ↦ { τK.toRingEquiv.trans (g.toRingEquiv.trans τK.symm.toRingEquiv) with
        commutes' := fun a ↦ by
          change τK.symm (g (τK (algebraMap E K a))) = _
          rw [hτK, g.commutes, hτKs, AlgEquiv.symm_apply_apply] },
      AlgEquiv.ext fun x ↦ τK.symm_apply_apply x⟩, fun g₁ g₂ ↦ AlgEquiv.ext fun x ↦
        congrArg (fun t ↦ τK.symm (g₁ t)) (τK.apply_symm_apply _).symm⟩
  ⟨hom, by
    apply continuous_of_continuousAt_one hom; rw [ContinuousAt, map_one]
    refine ((galGroupBasis E K).nhds_one_hasBasis.tendsto_iff
      (galGroupBasis E K).nhds_one_hasBasis).mpr ?_
    rintro _ ⟨_, ⟨F, hF : FiniteDimensional E F, rfl⟩, rfl⟩
    obtain ⟨β, hβ⟩ := Field.exists_primitive_element E F
    let F' : IntermediateField E K := IntermediateField.adjoin E {τK (β : K)}
    have hF' : FiniteDimensional E F' :=
      IntermediateField.adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)
    let M : IntermediateField E F :=
      { (F'.toSubfield.comap (τK.toRingHom.comp F.val.toRingHom)) with
        algebraMap_mem' := fun a ↦ by
          change τK (algebraMap E K a) ∈ F'; rw [hτK]; exact F'.algebraMap_mem (τ a) }
    have hM : M = ⊤ := eq_top_iff.mpr <| hβ ▸ IntermediateField.adjoin_le_iff.mpr
      (Set.singleton_subset_iff.mpr (IntermediateField.mem_adjoin_simple_self E _))
    exact ⟨_, ⟨_, ⟨F', hF', rfl⟩, rfl⟩, fun g hg ⟨y, hy⟩ ↦ by
      have hgy : g (τK y) = τK y :=
        hg ⟨τK y, (hM ▸ IntermediateField.mem_top : (⟨y, hy⟩ : F) ∈ M)⟩
      change τK.symm (g (τK y)) = y; rw [hgy, AlgEquiv.symm_apply_apply]⟩⟩
private abbrev galConjContHomOfLift (τ : E ≃ₐ[ℚ] E)
    (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) (hτL : LiftsAut E τ τL) :
    Field.absoluteGaloisGroup E →ₜ* Field.absoluteGaloisGroup E := conjGalContHom τ τL hτL
private theorem localCyclotomicCharacter_galConjOfLift {ℓ : ℕ} [Fact ℓ.Prime] (τ : E ≃ₐ[ℚ] E)
    (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) (hτL : LiftsAut E τ τL)
    (g : Field.absoluteGaloisGroup E) :
    localCyclotomicCharacter ℓ E (galConjContHomOfLift τ τL hτL g) =
      localCyclotomicCharacter ℓ E g := by
  rw [localCyclotomicCharacter_apply, localCyclotomicCharacter_apply]
  have hre : (galAut (galConjContHomOfLift τ τL hτL g)).toRingEquiv =
      τL.toRingEquiv⁻¹ * (galAut g).toRingEquiv * τL.toRingEquiv := RingEquiv.ext fun _ ↦ rfl
  change cyclotomicCharacter (AlgebraicClosure E) ℓ (galAut _).toRingEquiv = _
  rw [hre, map_mul, map_mul, map_inv, mul_comm (cyclotomicCharacter _ ℓ τL.toRingEquiv)⁻¹,
    mul_assoc, inv_mul_cancel, mul_one]; rfl
private theorem galConjContHom_map_completion (τ : E ≃ₐ[ℚ] E)
    (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) (hτL : LiftsAut E τ τL)
    (v : HeightOneSpectrum (𝓞 E)) :
    let eOE := (RingOfIntegers.mapAlgEquiv τ).toRingEquiv
    let w := HeightOneSpectrum.equivOfRingEquiv eOE.symm v
    ∃ (σw : w.adicCompletion E ≃+* v.adicCompletion E) (k0 : Field.absoluteGaloisGroup E),
      ∀ g : Field.absoluteGaloisGroup (v.adicCompletion E),
        galConjContHomOfLift τ τL hτL
            (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) g) =
          k0 * Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E))
            (Field.absoluteGaloisGroup.map σw.toRingHom g) * k0⁻¹ := by
  intro eOE w
  have hval : ∀ a : E, v.valuation E (τ a) = w.valuation E a := fun a ↦ by
    have hvw : v.asIdeal = w.asIdeal.map eOE.toRingHom := by
      ext z; rw [Ideal.mem_map_iff_of_surjective eOE.toRingHom eOE.surjective]
      exact ⟨fun h ↦ ⟨eOE.symm z,
          by change eOE (eOE.symm z) ∈ v.asIdeal; rwa [eOE.apply_symm_apply],
          eOE.apply_symm_apply z⟩,
        fun ⟨b, hb, hbz⟩ ↦ hbz ▸ (show eOE b ∈ v.asIdeal from hb)⟩
    have hfr : IsFractionRing.ringEquivOfRingEquiv eOE a = τ a := by
      obtain ⟨r, s, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) a; simp; rfl
    exact hfr ▸ HeightOneSpectrum.valuation_ringEquivOfRingEquiv eOE hvw a
  let σw := HeightOneSpectrum.adicCompletionCongr w v τ.toRingEquiv hval
  have hσa : ∀ a, σw (algebraMap E (w.adicCompletion E) a) =
      algebraMap E (v.adicCompletion E) (τ a) := HeightOneSpectrum.adicCompletionCongr_algebraMap _
  let _ : Algebra E (v.adicCompletion E) := (algebraMap E _).toAlgebra
  let _ : Algebra E (w.adicCompletion E) := (algebraMap E _).toAlgebra
  let _ : Algebra (w.adicCompletion E) (v.adicCompletion E) := σw.toRingHom.toAlgebra
  let φv : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E) := IsAlgClosed.lift
  let φw : AlgebraicClosure E →ₐ[E] AlgebraicClosure (w.adicCompletion E) := IsAlgClosed.lift
  let φσ : AlgebraicClosure (w.adicCompletion E) →ₐ[w.adicCompletion E]
      AlgebraicClosure (v.adicCompletion E) := IsAlgClosed.lift
  let ψ₂ : AlgebraicClosure E →ₐ[E] AlgebraicClosure (v.adicCompletion E) :=
    { (φσ.toRingHom.comp (φw.toRingHom.comp τL.symm.toRingHom)) with
      commutes' := fun a ↦ by
        change φσ (φw (τL.symm (algebraMap E _ a))) = _; rw [liftsAut_symm hτL, φw.commutes]
        change φσ (algebraMap (w.adicCompletion E) _ (algebraMap E (w.adicCompletion E) _)) = _
        rw [φσ.commutes]; exact congrArg (algebraMap (v.adicCompletion E) _) ((hσa (τ.symm a)).trans
          (congrArg (algebraMap E (v.adicCompletion E)) (τ.apply_symm_apply a))) }
  obtain ⟨h0, hh0⟩ := φv.exists_comp_eq_of_normal ψ₂
  refine ⟨σw, galConjContHomOfLift τ τL hτL h0,
    fun g ↦ eq_mul_inv_of_mul_eq (AlgEquiv.ext fun z ↦ ?_)⟩
  let gw := Field.absoluteGaloisGroup.map σw.toRingHom g
  have hψ : ∀ u, φσ (φw u) = φv (h0 (τL u)) := fun u ↦ by
    simpa [ψ₂] using (DFunLike.congr_fun hh0 (τL u)).symm
  have h1 : φv (galAut (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) g)
      (h0 (τL z))) = galAut g (φv (h0 (τL z))) := by
    let _ : Algebra (AlgebraicClosure E) (AlgebraicClosure (v.adicCompletion E)) := φv.toAlgebra
    exact TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes E (v.adicCompletion E) g (h0 (τL z))
  have h2 : φσ (galAut gw (φw z)) = galAut g (φσ (φw z)) := by
    let _ : Algebra (AlgebraicClosure (w.adicCompletion E))
        (AlgebraicClosure (v.adicCompletion E)) := φσ.toAlgebra
    exact TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes (w.adicCompletion E)
      (v.adicCompletion E) g (φw z)
  have h3 : φw (galAut (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) gw) z) =
      galAut gw (φw z) := by
    let _ : Algebra (AlgebraicClosure E) (AlgebraicClosure (w.adicCompletion E)) := φw.toAlgebra
    exact TauCeti.absoluteGaloisGroup_mapOfAlgebra_commutes E (w.adicCompletion E) gw z
  have hEq := congrArg τL.symm (φv.injective (h1.trans ((congrArg (galAut g) (hψ z).symm).trans
    (h2.symm.trans ((congrArg φσ h3.symm).trans (hψ _))))))
  change τL.symm ((galAut (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) g))
      (τL (τL.symm (h0 (τL z))))) = _; rwa [AlgEquiv.apply_symm_apply]
private theorem galLift_mem_unramifiedOutsideMaximalField {S : Set (HeightOneSpectrum (𝓞 E))}
    (hS : GalInvSet E S) (τ : E ≃ₐ[ℚ] E) (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (hτL : LiftsAut E τ τL) {x : AlgebraicClosure E}
    (hx : x ∈ unramifiedOutsideMaximalField E S) : τL x ∈ unramifiedOutsideMaximalField E S := by
  let M : IntermediateField E (AlgebraicClosure E) :=
    { ((unramifiedOutsideMaximalField E S).toSubfield.comap τL.toRingHom) with
      algebraMap_mem' := fun a ↦ by
        change τL (algebraMap E _ a) ∈ unramifiedOutsideMaximalField E S; rw [hτL]
        exact (unramifiedOutsideMaximalField E S).algebraMap_mem (τ a) }
  suffices hle : unramifiedOutsideMaximalField E S ≤ M from hle hx
  rw [unramifiedOutsideMaximalField_def]; refine sSup_le ?_; rintro L ⟨hfinL, hgalL, hurL⟩
  let L' : IntermediateField E (AlgebraicClosure E) :=
    { (L.toSubfield.comap τL.symm.toRingHom) with
      algebraMap_mem' := fun a ↦ by
        change τL.symm (algebraMap E _ a) ∈ L; rw [liftsAut_symm hτL]; exact L.algebraMap_mem _ }
  let eL : L ≃ₐ[ℚ] L' :=
    ⟨⟨fun y ↦ ⟨τL y.1, by change τL.symm (τL y.1) ∈ L; rw [AlgEquiv.symm_apply_apply]; exact y.2⟩,
      fun y ↦ ⟨τL.symm y.1, y.2⟩, fun y ↦ Subtype.ext (τL.symm_apply_apply y.1),
      fun y ↦ Subtype.ext (τL.apply_symm_apply y.1)⟩, fun _ _ ↦ Subtype.ext (map_mul τL _ _),
      fun _ _ ↦ Subtype.ext (map_add τL _ _), fun q ↦ Subtype.ext (τL.commutes q)⟩
  have _ := hfinL; have _ := NumberField.of_module_finite E L
  have _ := eL.toLinearEquiv.finiteDimensional; have _ := NumberField.of_module_finite ℚ L'
  have hfinL' : FiniteDimensional E L' := Module.Finite.of_restrictScalars_finite ℚ E L'
  have hgalL' : IsGalois E L' :=
    { to_isSeparable := Algebra.IsSeparable.of_integral E L'
      to_normal := ⟨fun y ↦ by
        have hcomp : eL.toRingHom.comp (algebraMap E L) = (algebraMap E L').comp τ.toRingHom :=
          RingHom.ext fun a ↦ Subtype.ext (hτL a)
        have hroot : Polynomial.aeval y ((minpoly E (eL.symm y)).map τ.toRingHom) = 0 := by
          have h0 := congrArg eL (minpoly.aeval E (eL.symm y)); rw [map_zero] at h0
          rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← hcomp]
          conv_lhs => arg 2; rw [← eL.apply_symm_apply y]
          exact (Polynomial.hom_eval₂ (minpoly E (eL.symm y)) (algebraMap E L)
            eL.toRingHom (eL.symm y)).symm.trans h0
        have hirr : Irreducible ((minpoly E (eL.symm y)).map τ.toRingHom) :=
          (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := E) (eL.symm y))).map
            (Polynomial.mapEquiv τ.toRingEquiv).toMulEquiv
        rw [← minpoly.eq_of_irreducible_of_monic hirr hroot
            ((minpoly.monic (Algebra.IsIntegral.isIntegral _)).map _),
          Polynomial.Splits, Polynomial.map_map, ← hcomp, ← Polynomial.map_map]
        exact (hgalL.to_normal.splits (eL.symm y)).map eL.toRingHom⟩ }
  have hurL' : ∀ v ∉ S, Algebra.IsUnramifiedIn (𝓞 L') v.asIdeal := fun v hvS ↦ by
    let eOE := (RingOfIntegers.mapAlgEquiv τ).toRingEquiv
    let eOL := (RingOfIntegers.mapAlgEquiv eL).toRingEquiv
    let v0 := HeightOneSpectrum.equivOfRingEquiv eOE.symm v
    have hv0S : v0 ∉ S := fun h ↦ hvS ((equivOfRingEquiv_symm_cancel eOE v) ▸ (hS τ v0).mpr h)
    have _ := hgalL; have _ := hgalL'
    rw [Ideal.isUnramifiedIn_iff_forall_inertia_eq_bot (G := Gal(L'/E))]; intro P ⟨_, hPl⟩
    let P0 : Ideal (𝓞 L) := P.comap eOL.toRingHom
    have hP0l : P0.LiesOver v0.asIdeal := ⟨by
      ext a; simp only [P0, Ideal.under_def, Ideal.mem_comap]
      change eOE a ∈ v.asIdeal ↔ eOL (algebraMap (𝓞 E) (𝓞 L) a) ∈ P
      rw [show eOL (algebraMap (𝓞 E) (𝓞 L) a) = algebraMap (𝓞 E) (𝓞 L') (eOE a) from
        RingOfIntegers.ext (Subtype.ext (hτL a)), hPl.over, Ideal.mem_comap]⟩
    have hin0 : P0.inertia Gal(L/E) = ⊥ :=
      (Ideal.isUnramifiedIn_iff_forall_inertia_eq_bot (G := Gal(L/E)) v0.asIdeal).mp
        (hurL v0 hv0S) P0 ⟨Ideal.comap_isPrime _ P, hP0l⟩
    rw [Subgroup.eq_bot_iff_forall]; intro σ hσ
    let σ0 : Gal(L/E) := { eL.toRingEquiv.trans (σ.toRingEquiv.trans eL.symm.toRingEquiv) with
      commutes' := fun a ↦ Subtype.ext <| by
        change τL.symm (σ (eL (algebraMap E L a))).1 = _
        rw [show eL (algebraMap E L a) = algebraMap E L' (τ a) from Subtype.ext (hτL a), σ.commutes]
        exact liftsAut_symm hτL (τ a) ▸ congrArg (algebraMap E _) (τ.symm_apply_apply a) }
    have hσ0 : σ0 ∈ P0.inertia Gal(L/E) := fun x ↦ by
      change eOL (σ0 • x - x) ∈ P; rw [map_sub, show eOL (σ0 • x) = σ • (eOL x) from
        RingOfIntegers.ext (Subtype.ext (τL.apply_symm_apply _))]; exact hσ (eOL x)
    rw [hin0, Subgroup.mem_bot] at hσ0
    exact AlgEquiv.ext fun y ↦ by
      simpa [σ0] using congrArg (fun f : Gal(L/E) ↦ eL (f (eL.symm y))) hσ0
  have hL' : L' ≤ unramifiedOutsideMaximalField E S :=
    unramifiedOutsideMaximalField_def E S ▸ le_sSup ⟨hfinL', hgalL', hurL'⟩
  exact fun y hy ↦ hL' (by change τL.symm (τL y) ∈ L; rw [AlgEquiv.symm_apply_apply]; exact hy)
private def galConjUnramOfLift {S : Set (HeightOneSpectrum (𝓞 E))} (hS : GalInvSet E S)
    (τ : E ≃ₐ[ℚ] E) (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) (hτL : LiftsAut E τ τL) :
    unramifiedOutsideGaloisGroup E S →ₜ* unramifiedOutsideGaloisGroup E S :=
  let τLM : unramifiedOutsideMaximalField E S ≃ₐ[ℚ] unramifiedOutsideMaximalField E S :=
    ⟨⟨fun z ↦ ⟨τL z.1, galLift_mem_unramifiedOutsideMaximalField hS τ τL hτL z.2⟩,
      fun z ↦ ⟨τL.symm z.1,
        galLift_mem_unramifiedOutsideMaximalField hS τ.symm τL.symm (liftsAut_symm hτL) z.2⟩,
      fun z ↦ Subtype.ext (τL.symm_apply_apply z.1), fun z ↦ Subtype.ext (τL.apply_symm_apply z.1)⟩,
      fun _ _ ↦ Subtype.ext (map_mul τL _ _), fun _ _ ↦ Subtype.ext (map_add τL _ _),
      fun q ↦ Subtype.ext (τL.commutes q)⟩
  conjGalContHom τ τLM fun a ↦ Subtype.ext (hτL a)
private theorem galConjUnramOfLift_mk {S : Set (HeightOneSpectrum (𝓞 E))} (hS : GalInvSet E S)
    (τ : E ≃ₐ[ℚ] E) (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) (hτL : LiftsAut E τ τL)
    (g : Field.absoluteGaloisGroup E) :
    galConjUnramOfLift hS τ τL hτL (unramifiedOutsideMk E S g) =
      unramifiedOutsideMk E S (galConjContHomOfLift τ τL hτL g) :=
  AlgEquiv.ext fun z ↦ Subtype.ext <| by
    rw [unramifiedOutsideMk_apply, unramifiedOutsideMk_apply]
    exact (congrArg τL.symm (AlgEquiv.restrictNormal_commutes (galAut g)
        (unramifiedOutsideMaximalField E S)
        ⟨τL z.1, galLift_mem_unramifiedOutsideMaximalField hS τ τL hτL z.2⟩)).trans
      (AlgEquiv.restrictNormal_commutes (galAut (galConjContHomOfLift τ τL hτL g))
        (unramifiedOutsideMaximalField E S) z).symm
private theorem cocycle_conj_eq {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (c : ContCohomology.Z1 G M) (k h : G) :
    c.1 (k * h * k⁻¹) = c.1 k + k • c.1 h - (k * h * k⁻¹) • c.1 k := by
  have hcoc := (ContCohomology.mem_Z1_iff.mp c.2).2
  have h1 := hcoc (k * h * k⁻¹) k; rw [inv_mul_cancel_right, hcoc k h] at h1
  exact eq_sub_of_add_eq ((add_comm _ _).trans (h1.symm.trans (add_comm _ _)))
section GalActSha
variable {ℓ : ℕ} [Fact ℓ.Prime] {S : Set (HeightOneSpectrum (𝓞 E))}
  (hSℓ : primesAboveSet E ℓ ⊆ S) (j : ℤ)
private def galActShaOfLift (hS : GalInvSet E S) (τ : E ≃ₐ[ℚ] E)
    (τL : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E) (hτL : LiftsAut E τ τL) :
    tateShafarevichPadicMod ℓ E S hSℓ j →ₗ[ℤ_[ℓ]] tateShafarevichPadicMod ℓ E S hSℓ j :=
  let GS := unramifiedOutsideGaloisGroup E S
  let MS := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j
  let conjS := galConjUnramOfLift hS τ τL hτL
  let u : ℤ_[ℓ] := ((cyclotomicCharacter (AlgebraicClosure E) ℓ τL.toRingEquiv ^ j : ℤ_[ℓ]ˣ) :
    ℤ_[ℓ])
  let cHomS : MS →+ MS := ⟨⟨fun m ↦ ⟨u • m.val⟩, DivisiblePadicTateTwist.ext (smul_zero u)⟩,
    fun a b ↦ DivisiblePadicTateTwist.ext (smul_add u a.val b.val)⟩
  have hequivS : ∀ (gBar : GS) (m : MS), cHomS (conjS gBar • m) = gBar • cHomS m :=
    fun gBar m ↦ DivisiblePadicTateTwist.ext <| by
      have hcyc : unramifiedOutsideCyclotomicChar ℓ E S hSℓ (conjS gBar) =
          unramifiedOutsideCyclotomicChar ℓ E S hSℓ gBar := by
        obtain ⟨g, rfl⟩ := surjective_unramifiedOutsideMk E S gBar
        rw [galConjUnramOfLift_mk, unramifiedOutsideCyclotomicChar_mk,
          unramifiedOutsideCyclotomicChar_mk, localCyclotomicCharacter_galConjOfLift]
      change u • (conjS gBar • m).val = (gBar • cHomS m).val
      rw [DivisiblePadicTateTwist.val_smul, DivisiblePadicTateTwist.val_smul, hcyc]
      change u • (_ • m.val) = _ • (u • m.val); rw [smul_smul, smul_smul, mul_comm]
  let actH1 := ContCohomology.explicitMap1 GS MS GS MS conjS cHomS
    continuous_of_discreteTopology hequivS
  have hmem : ∀ x : tateShafarevichPadicMod ℓ E S hSℓ j,
      actH1 x.1 ∈ unramifiedOutsideTateShafarevich ℓ E S hSℓ j := fun x ↦ by
    rw [mem_unramifiedOutsideTateShafarevich_iff]; intro ⟨v, hvS⟩
    let eOE := (RingOfIntegers.mapAlgEquiv τ).toRingEquiv
    let w := HeightOneSpectrum.equivOfRingEquiv eOE.symm v
    have hwS : w ∈ S := (hS τ w).mp ((equivOfRingEquiv_symm_cancel eOE v).symm ▸ hvS)
    obtain ⟨σw, k0, hk0⟩ := galConjContHom_map_completion τ τL hτL v
    have hloc := (mem_unramifiedOutsideTateShafarevich_iff ℓ E S hSℓ j x.1).mp x.2 ⟨w, hwS⟩
    obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1; rw [← hc] at hloc ⊢
    rw [ContCohomology.explicitMap1_mk, ContCohomology.H1pi_eq_zero_iff,
      ContCohomology.mem_B1_iff] at hloc; obtain ⟨m_w, hm_w⟩ := hloc
    rw [ContCohomology.explicitMap1_mk, ContCohomology.explicitMap1_mk,
      ContCohomology.H1pi_eq_zero_iff, ContCohomology.mem_B1_iff]
    let kBar : GS := unramifiedOutsideMk E S k0
    let β : ℤ_[ℓ] := ((unramifiedOutsideCyclotomicChar ℓ E S hSℓ kBar ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    refine ⟨⟨u • (β • m_w.val - (c.1 kBar).val)⟩, fun g ↦ ?_⟩
    let gw := Field.absoluteGaloisGroup.map σw.toRingHom g
    let hBar : GS := unramifiedOutsideMk E S
      (Field.absoluteGaloisGroup.map (algebraMap E (w.adicCompletion E)) gw)
    have hconj : conjS (unramifiedOutsideMk E S
        (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) g)) =
        kBar * hBar * kBar⁻¹ := by rw [galConjUnramOfLift_mk, hk0 g, map_mul, map_mul, map_inv]
    have hα_eq : localCyclotomicCharacter ℓ (v.adicCompletion E) g =
        localCyclotomicCharacter ℓ (w.adicCompletion E) gw := by
      rw [← localCyclotomicCharacter_map ℓ (algebraMap E (v.adicCompletion E)),
        ← localCyclotomicCharacter_galConjOfLift τ τL hτL, hk0 g, map_mul, map_mul, map_inv,
        mul_comm (localCyclotomicCharacter ℓ E k0), mul_assoc, mul_inv_cancel, mul_one,
        localCyclotomicCharacter_map ℓ (algebraMap E (w.adicCompletion E))]
    have hα_conj : unramifiedOutsideCyclotomicChar ℓ E S hSℓ (kBar * hBar * kBar⁻¹) =
        localCyclotomicCharacter ℓ (v.adicCompletion E) g := by
      rw [map_mul, map_mul, map_inv, mul_comm (unramifiedOutsideCyclotomicChar ℓ E S hSℓ kBar),
        mul_assoc, mul_inv_cancel, mul_one, unramifiedOutsideCyclotomicChar_mk,
        localCyclotomicCharacter_map ℓ (algebraMap E (w.adicCompletion E)), hα_eq]
    set α : ℤ_[ℓ] := ((localCyclotomicCharacter ℓ (v.adicCompletion E) g ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ])
    have hmw : (c.1 hBar).val = α • m_w.val - m_w.val := by
      have hg := congrArg DivisiblePadicTateTwist.val (hm_w gw)
      rw [ContCohomology.cocyclesMap1_apply] at hg; exact hg.symm.trans (by
        change (gw • m_w).val - m_w.val = _
        rw [DivisiblePadicTateTwist.val_smul, continuousLocalCyclotomicCharacter_apply, ← hα_eq])
    apply DivisiblePadicTateTwist.ext
    rw [ContCohomology.cocyclesMap1_apply, ContCohomology.cocyclesMap1_apply]
    let z0 := u • (β • m_w.val - (c.1 kBar).val)
    change (g • ({ val := z0 } : DivisiblePadicTateTwist (continuousLocalCyclotomicCharacter ℓ
        (v.adicCompletion E)) j)).val - z0 = u • (c.1 (conjS (unramifiedOutsideMk E S
        (Field.absoluteGaloisGroup.map (algebraMap E (v.adicCompletion E)) g)))).val
    rw [DivisiblePadicTateTwist.val_smul, continuousLocalCyclotomicCharacter_apply, hconj,
      cocycle_conj_eq c kBar hBar]
    change α • z0 - z0 = u • ((c.1 kBar).val + (kBar • c.1 hBar).val -
      ((kBar * hBar * kBar⁻¹) • c.1 kBar).val)
    rw [DivisiblePadicTateTwist.val_smul, DivisiblePadicTateTwist.val_smul, hmw, hα_conj]
    simp only [z0, smul_sub, smul_add, smul_smul]
    rw [show α * (u * β) = u * (β * α) by ring, show α * u = u * α by ring]; abel
  { toFun := fun x ↦ ⟨actH1 x.1, hmem x⟩
    map_add' := fun x y ↦ Subtype.ext (map_add actH1 x.1 y.1)
    map_smul' := fun z x ↦ Subtype.ext <| by
      obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
      change actH1 (ContCohomology.explicitMap1 GS MS GS MS _ _ _ _ x.1) =
        ContCohomology.explicitMap1 GS MS GS MS _ _ _ _ (actH1 x.1)
      rw [← hc]; simp only [actH1, ContCohomology.explicitMap1_mk]
      exact congrArg QuotientAddGroup.mk (Subtype.ext (funext fun gBar ↦
        DivisiblePadicTateTwist.ext <| by
          simp only [ContCohomology.cocyclesMap1_apply]
          change u • (z • (c.1 (conjS gBar)).val) = z • (u • (c.1 (conjS gBar)).val)
          rw [smul_smul, smul_smul, mul_comm])) }
private theorem galActShaOfLift_inner_eq_id (hS : GalInvSet E S) (h : Field.absoluteGaloisGroup E) :
    galActShaOfLift hSℓ j hS (1 : E ≃ₐ[ℚ] E) ((galAut h).restrictScalars ℚ)
      (fun a ↦ (galAut h).commutes a) = LinearMap.id := by
  ext x; apply Subtype.ext; obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
  let GS := unramifiedOutsideGaloisGroup E S
  let MS := DivisiblePadicTateTwist (unramifiedOutsideCyclotomicChar ℓ E S hSℓ) j
  change ContCohomology.explicitMap1 GS MS GS MS _ _ _ _ x.1 = x.1
  rw [← hc, ContCohomology.explicitMap1_mk, ContCohomology.H1pi_eq_iff, ContCohomology.mem_B1_iff]
  let hBar : GS := unramifiedOutsideMk E S h
  refine ⟨c.1 hBar, fun gBar ↦ ?_⟩
  rw [Pi.sub_apply, ContCohomology.cocyclesMap1_apply,
    show galConjUnramOfLift hS (1 : E ≃ₐ[ℚ] E) ((galAut h).restrictScalars ℚ)
        (fun a ↦ (galAut h).commutes a) gBar = hBar⁻¹ * gBar * hBar by
      obtain ⟨g, rfl⟩ := surjective_unramifiedOutsideMk E S gBar
      refine (galConjUnramOfLift_mk hS (1 : E ≃ₐ[ℚ] E) _ _ g).trans ?_
      rw [← map_inv, ← map_mul, ← map_mul]
      exact congrArg (unramifiedOutsideMk E S) (AlgEquiv.ext fun _ ↦ rfl)]
  have hsm : (⟨((cyclotomicCharacter (AlgebraicClosure E) ℓ
        ((galAut h).restrictScalars ℚ).toRingEquiv ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
      (c.1 (hBar⁻¹ * gBar * hBar)).val⟩ : MS) = hBar • c.1 (hBar⁻¹ * gBar * hBar) :=
    DivisiblePadicTateTwist.ext <| by
      rw [DivisiblePadicTateTwist.val_smul, unramifiedOutsideCyclotomicChar_mk,
        localCyclotomicCharacter_apply]; rfl
  symm; change (⟨_⟩ : MS) - c.1 gBar = gBar • c.1 hBar - c.1 hBar; rw [hsm]
  have hc1 := (ContCohomology.mem_Z1_iff.mp c.2).2 gBar hBar
  have hc2 := (ContCohomology.mem_Z1_iff.mp c.2).2 hBar (hBar⁻¹ * gBar * hBar)
  rw [show hBar * (hBar⁻¹ * gBar * hBar) = gBar * hBar by group] at hc2
  exact sub_eq_iff_eq_add.mpr (add_right_cancel (b := c.1 hBar) <|
    (hc2.symm.trans hc1).trans (by abel))
private theorem galActShaOfLift_comp (hS : GalInvSet E S) (τ₁ τ₂ : E ≃ₐ[ℚ] E)
    (τL₁ τL₂ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (h₁ : LiftsAut E τ₁ τL₁) (h₂ : LiftsAut E τ₂ τL₂) :
    (galActShaOfLift hSℓ j hS τ₁ τL₁ h₁).comp (galActShaOfLift hSℓ j hS τ₂ τL₂ h₂) =
      galActShaOfLift hSℓ j hS (τ₁ * τ₂) (τL₁ * τL₂)
        (fun a ↦ by change τL₁ (τL₂ _) = _; rw [h₂, h₁]; rfl) := by
  ext x; apply Subtype.ext; obtain ⟨c, hc⟩ := QuotientAddGroup.mk_surjective x.1
  change ContCohomology.explicitMap1 _ _ _ _ _ _ _ _
      (ContCohomology.explicitMap1 _ _ _ _ _ _ _ _ x.1) =
    ContCohomology.explicitMap1 _ _ _ _ _ _ _ _ x.1
  rw [← hc]; simp only [ContCohomology.explicitMap1_mk]
  refine congrArg QuotientAddGroup.mk (Subtype.ext (funext fun gBar ↦ ?_))
  simp only [ContCohomology.cocyclesMap1_apply]
  rw [show galConjUnramOfLift hS τ₂ τL₂ h₂ (galConjUnramOfLift hS τ₁ τL₁ h₁ gBar) =
      galConjUnramOfLift hS (τ₁ * τ₂) (τL₁ * τL₂)
        (fun a ↦ by change τL₁ (τL₂ _) = _; rw [h₂, h₁]; rfl) gBar by
    obtain ⟨g, rfl⟩ := surjective_unramifiedOutsideMk E S gBar
    rw [galConjUnramOfLift_mk, galConjUnramOfLift_mk, galConjUnramOfLift_mk]
    exact congrArg (unramifiedOutsideMk E S) (AlgEquiv.ext fun _ ↦ rfl)]
  apply DivisiblePadicTateTwist.ext
  change ((cyclotomicCharacter _ ℓ τL₁.toRingEquiv ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) •
      (((cyclotomicCharacter _ ℓ τL₂.toRingEquiv ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • _) =
    ((cyclotomicCharacter _ ℓ (τL₁ * τL₂).toRingEquiv ^ j : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • _
  rw [smul_smul, ← Units.val_mul, ← mul_zpow]
  congr 3; exact (map_mul (cyclotomicCharacter (AlgebraicClosure E) ℓ) _ _).symm
private theorem galActShaOfLift_eq_of_lifts (hS : GalInvSet E S) (τ : E ≃ₐ[ℚ] E)
    (τL₁ τL₂ : AlgebraicClosure E ≃ₐ[ℚ] AlgebraicClosure E)
    (h₁ : LiftsAut E τ τL₁) (h₂ : LiftsAut E τ τL₂) :
    galActShaOfLift hSℓ j hS τ τL₁ h₁ = galActShaOfLift hSℓ j hS τ τL₂ h₂ := by
  let h : Field.absoluteGaloisGroup E := { (τL₁⁻¹ * τL₂).toRingEquiv with
    commutes' := fun a ↦ by
      change τL₁.symm (τL₂ (algebraMap E _ a)) = _; rw [h₂, ← h₁, AlgEquiv.symm_apply_apply] }
  have hc := galActShaOfLift_comp hSℓ j hS τ 1 τL₁ ((galAut h).restrictScalars ℚ) h₁
    (fun a ↦ (galAut h).commutes a)
  rw [galActShaOfLift_inner_eq_id, LinearMap.comp_id] at hc
  have hcongr : ∀ {τ' τL'} (h' : LiftsAut E τ' τL'), τ' = τ → τL' = τL₂ →
      galActShaOfLift hSℓ j hS τ' τL' h' = galActShaOfLift hSℓ j hS τ τL₂ h₂ :=
    fun _ h1 h2 ↦ by subst h1 h2; rfl
  exact hc.trans (hcongr _ (mul_one τ) (AlgEquiv.ext fun _ ↦ τL₁.apply_symm_apply _))
end GalActSha
end PrivateGaloisActionOnSha
section PublicGalActSha
variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type*) [Field E] [NumberField E]
section GeneralPlaceSet
variable (S : Set (HeightOneSpectrum (𝓞 E))) (hSℓ : primesAboveSet E ℓ ⊆ S)
  (hS : ∀ (τ : E ≃ₐ[ℚ] E) (v : HeightOneSpectrum (𝓞 E)),
    HeightOneSpectrum.equivOfRingEquiv (RingOfIntegers.mapAlgEquiv τ).toRingEquiv v ∈ S ↔ v ∈ S)
include hS
/-- **Canonical Lift-Independent `Gal(E/ℚ)`-Action on `tateShafarevichPadicMod`**. -/
def galActTateShafarevich (j : ℤ) (τ : E ≃ₐ[ℚ] E) :
    tateShafarevichPadicMod ℓ E S hSℓ j →ₗ[ℤ_[ℓ]] tateShafarevichPadicMod ℓ E S hSℓ j :=
  galActShaOfLift hSℓ j hS τ (galLiftOfAut τ) (galLiftOfAut_commutes τ)
/-- `galActTateShafarevich` satisfies identity and multiplicativity laws. -/
theorem galActTateShafarevich_one_and_mul (j : ℤ) (τ₁ τ₂ : E ≃ₐ[ℚ] E) :
    galActTateShafarevich ℓ E S hSℓ hS j 1 = LinearMap.id ∧
      (galActTateShafarevich ℓ E S hSℓ hS j τ₁).comp (galActTateShafarevich ℓ E S hSℓ hS j τ₂) =
        galActTateShafarevich ℓ E S hSℓ hS j (τ₁ * τ₂) :=
  ⟨(galActShaOfLift_eq_of_lifts hSℓ j hS 1 (galLiftOfAut 1)
      ((galAut (1 : Field.absoluteGaloisGroup E)).restrictScalars ℚ) (galLiftOfAut_commutes 1)
      (fun a ↦ (galAut (1 : Field.absoluteGaloisGroup E)).commutes a)).trans
      (galActShaOfLift_inner_eq_id hSℓ j hS 1),
    (galActShaOfLift_comp hSℓ j hS τ₁ τ₂ (galLiftOfAut τ₁) (galLiftOfAut τ₂)
      (galLiftOfAut_commutes τ₁) (galLiftOfAut_commutes τ₂)).trans
      (galActShaOfLift_eq_of_lifts hSℓ j hS (τ₁ * τ₂) _ (galLiftOfAut (τ₁ * τ₂)) _
        (galLiftOfAut_commutes (τ₁ * τ₂)))⟩
end GeneralPlaceSet
section PrimesAboveInstances
variable (M : ℕ) (hSℓ : primesAboveSet E ℓ ⊆ primesAboveSet E M)
/-- Canonical `DistribMulAction` of `Gal(E/ℚ)` on `tateShafarevichPadicMod` at `primesAboveSet`. -/
instance instDistribMulActionTateShafarevichPrimesAbove (j : ℤ) :
    DistribMulAction (E ≃ₐ[ℚ] E) (tateShafarevichPadicMod ℓ E (primesAboveSet E M) hSℓ j) where
  smul τ x := galActTateShafarevich ℓ E (primesAboveSet E M) hSℓ
    (fun σ v ↦ equivOfRingEquiv_mem_primesAboveSet_iff σ M v) j τ x
  one_smul x := LinearMap.congr_fun (galActTateShafarevich_one_and_mul ℓ E (primesAboveSet E M)
    hSℓ (fun σ v ↦ equivOfRingEquiv_mem_primesAboveSet_iff σ M v) j 1 1).1 x
  mul_smul τ₁ τ₂ x := (LinearMap.congr_fun (galActTateShafarevich_one_and_mul ℓ E _ hSℓ
    (fun σ v ↦ equivOfRingEquiv_mem_primesAboveSet_iff σ M v) j τ₁ τ₂).2 x).symm
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _
/-- The `Gal(E/ℚ)`-action on `tateShafarevichPadicMod` commutes with `ℤ_[ℓ]`-scalars. -/
instance instSMulCommClassTateShafarevichPrimesAbove (j : ℤ) :
    SMulCommClass (E ≃ₐ[ℚ] E) ℤ_[ℓ] (tateShafarevichPadicMod ℓ E (primesAboveSet E M) hSℓ j) where
  smul_comm τ z x := map_smul (galActTateShafarevich ℓ E (primesAboveSet E M) hSℓ
    (fun σ v ↦ equivOfRingEquiv_mem_primesAboveSet_iff σ M v) j τ) z x
/-- Galois-theoretic `(-1)^e`-eigenspace of complex conjugation on `tateShafarevichPadicMod`. -/
@[expose] def galoisPlusTateShafarevich [IsCMField E] (e : ℕ) :
    Submodule ℤ_[ℓ] (tateShafarevichPadicMod ℓ E (primesAboveSet E M) hSℓ (-(e : ℤ))) :=
  involutionSignSubmodule (R := ℤ_[ℓ]) ((IsCMField.complexConj E).restrictScalars ℚ)
    ((-1 : ℤ_[ℓ]ˣ) ^ e)
/-- For abelian CM `E / ℚ`, `Gal(E/ℚ)` preserves `galoisPlusTateShafarevich`. -/
instance instDistribMulActionGaloisPlus [IsCMField E] [IsAbelianGalois ℚ E] (e : ℕ) :
    DistribMulAction (E ≃ₐ[ℚ] E) (galoisPlusTateShafarevich ℓ E M hSℓ e) where
  smul τ x := ⟨τ • x.1, by
    change ((IsCMField.complexConj E).restrictScalars ℚ) • (τ • x.1) = _
    rw [← mul_smul, IsMulCommutative.is_comm.comm _ τ, mul_smul,
      mem_involutionSignSubmodule_iff.mp x.2, smul_comm]⟩
  one_smul x := Subtype.ext (one_smul _ x.1)
  mul_smul τ₁ τ₂ x := Subtype.ext (mul_smul τ₁ τ₂ x.1)
  smul_zero τ := Subtype.ext (smul_zero τ)
  smul_add τ x y := Subtype.ext (smul_add τ x.1 y.1)
/-- The `Gal(E/ℚ)`-action on `galoisPlusTateShafarevich` commutes with `ℤ_[ℓ]`-scalars. -/
instance instSMulCommClassGaloisPlus [IsCMField E] [IsAbelianGalois ℚ E] (e : ℕ) :
    SMulCommClass (E ≃ₐ[ℚ] E) ℤ_[ℓ] (galoisPlusTateShafarevich ℓ E M hSℓ e) where
  smul_comm τ z x := Subtype.ext (smul_comm τ z x.1)
end PrimesAboveInstances
end PublicGalActSha
/-- **Unramified DVR Base-Change `Module.length` Preservation** whenever `Irreducible (ℓ : 𝒪)`. -/
theorem length_tensorProduct_padicInt_eq {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 M : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunram : Irreducible (ℓ : 𝒪)) [AddCommGroup M] [Module ℤ_[ℓ] M]
    (hfin : Module.length ℤ_[ℓ] M ≠ ⊤) :
    Module.length 𝒪 (𝒪 ⊗[ℤ_[ℓ]] M) = Module.length ℤ_[ℓ] M := by
  classical
  have _ : IsNoetherian ℤ_[ℓ] M :=
    (isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hfin)).1
  have _ : Module.Finite ℤ_[ℓ] M := ⟨IsNoetherian.noetherian ⊤⟩
  have htor : Module.IsTorsion ℤ_[ℓ] M := fun x ↦ by
    by_contra hntor
    have hinj : Function.Injective (LinearMap.toSpanSingleton ℤ_[ℓ] M x) := fun a b hab ↦ by
      by_contra hne
      refine hntor ⟨⟨a - b, mem_nonZeroDivisors_of_ne_zero (sub_ne_zero.mpr hne)⟩, ?_⟩
      change (a - b) • x = 0; rw [sub_smul, show a • x = b • x from hab, sub_self]
    have htop : Module.length ℤ_[ℓ] ℤ_[ℓ] = ⊤ := by
      by_contra hne; let k := ENat.toNat (Module.length ℤ_[ℓ] ℤ_[ℓ]) + 1
      have hq := Module.length_le_of_surjective (IsLocalRing.maximalIdeal ℤ_[ℓ] ^ k).mkQ
        (Submodule.mkQ_surjective _)
      rw [IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ← ENat.natCast_toNat hne,
        ENat.natCast_le_natCast] at hq; omega
    exact hfin (top_unique (htop ▸ Module.length_le_of_injective _ hinj))
  obtain ⟨ι, _, q, hq, k, ⟨e⟩⟩ := Module.equiv_directSum_of_isTorsion htor
  let J : ι → Ideal ℤ_[ℓ] := fun i ↦ Ideal.span {((ℓ : ℤ_[ℓ]) ^ k i)}
  have hI : ∀ i : ι, (ℤ_[ℓ] ∙ q i ^ k i) = J i := fun i ↦ by
    rw [Ideal.submodule_span_eq, ← Ideal.span_singleton_pow, ← (hq i).maximalIdeal_eq,
      (PadicInt.irreducible_p (p := ℓ)).maximalIdeal_eq, Ideal.span_singleton_pow]
  let eM : M ≃ₗ[ℤ_[ℓ]] ∀ i : ι, ℤ_[ℓ] ⧸ J i :=
    (e.trans (DirectSum.linearEquivFunOnFintype ℤ_[ℓ] ι _)).trans
      (LinearEquiv.piCongrRight fun i ↦ Submodule.quotEquivOfEq _ _ (hI i))
  have hlenM : Module.length ℤ_[ℓ] M = ((∑ i : ι, k i : ℕ) : ℕ∞) := by
    rw [eM.length_eq, Module.length_pi_of_fintype, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [(Submodule.quotEquivOfEq _ _ (show J i = IsLocalRing.maximalIdeal ℤ_[ℓ] ^ k i by
      rw [(PadicInt.irreducible_p (p := ℓ)).maximalIdeal_eq, Ideal.span_singleton_pow])).length_eq,
      IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
  rw [hlenM, ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl 𝒪 𝒪) eM).trans
    ((TensorProduct.piRight ℤ_[ℓ] 𝒪 𝒪 _).trans (LinearEquiv.piCongrRight fun i ↦
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot 𝒪 (J i)).toLinearEquiv.symm))).length_eq,
    Module.length_pi_of_fintype, Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [(Submodule.quotEquivOfEq _ _ (show (J i).map (algebraMap ℤ_[ℓ] 𝒪) =
      IsLocalRing.maximalIdeal 𝒪 ^ k i by
    rw [Ideal.map_span, Set.image_singleton, map_pow, map_natCast, hunram.maximalIdeal_eq,
      Ideal.span_singleton_pow])).length_eq,
    IsDiscreteValuationRing.length_quotient_pow_maximalIdeal]
section TensorGaloisAction
variable {R 𝒪 G M : Type*} [CommRing R] [CommRing 𝒪] [Algebra R 𝒪] [Group G]
  [AddCommGroup M] [Module R M] [DistribMulAction G M] [SMulCommClass G R M]
/-- The induced `𝒪`-linear endomorphism `id ⊗ (g • ·)` on `𝒪 ⊗[R] M`. -/
@[expose] def tensorActMap (g : G) : (𝒪 ⊗[R] M) →ₗ[𝒪] (𝒪 ⊗[R] M) :=
  TensorProduct.AlgebraTensorModule.map (R := R) (A := 𝒪) LinearMap.id
    ({ toFun := fun m ↦ g • m, map_add' := smul_add g,
       map_smul' := fun r m ↦ smul_comm g r m } : M →ₗ[R] M)
/-- Induced `𝒪`-linear `G`-action on `𝒪 ⊗[R] M`. -/
scoped instance instDistribMulActionTensor : DistribMulAction G (𝒪 ⊗[R] M) where
  smul g x := tensorActMap g x
  one_smul x := TensorProduct.inductionOn x
    (fun a m ↦ by
      change tensorActMap (1 : G) (a ⊗ₜ[R] m) = a ⊗ₜ[R] m
      simp [tensorActMap, TensorProduct.AlgebraTensorModule.map_tmul])
    (fun _ _ hx hy ↦ (map_add (tensorActMap (1 : G)) _ _).trans (congrArg₂ (· + ·) hx hy))
  mul_smul g₁ g₂ x := TensorProduct.inductionOn x
    (fun a m ↦ by
      change tensorActMap (g₁ * g₂) (a ⊗ₜ[R] m) = tensorActMap g₁ (tensorActMap g₂ (a ⊗ₜ[R] m))
      simp [tensorActMap, TensorProduct.AlgebraTensorModule.map_tmul, mul_smul])
    (fun _ _ hx hy ↦ (map_add (tensorActMap (g₁ * g₂)) _ _).trans ((congrArg₂ (· + ·) hx hy).trans
      ((map_add (tensorActMap g₁) _ _).symm.trans
        (congrArg (tensorActMap g₁) (map_add (tensorActMap g₂) _ _).symm))))
  smul_zero g := map_zero (tensorActMap g)
  smul_add g x y := map_add (tensorActMap g) x y
/-- The induced `G`-action on `𝒪 ⊗[R] M` commutes with `𝒪`-scalars. -/
scoped instance instSMulCommClassTensor : SMulCommClass G 𝒪 (𝒪 ⊗[R] M) where
  smul_comm g a x := (tensorActMap g).map_smul a x
end TensorGaloisAction
/-- **Exact `ℤ_[ℓ]`-Length vs. Character-Component Sum** over an unramified DVR with `μ_{exp G}`. -/
theorem padicInt_length_eq_sum_charEigenspace {ℓ : ℕ} [Fact ℓ.Prime] {𝒪 G M : Type*}
    [CommRing 𝒪] [IsDomain 𝒪] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunram : Irreducible (ℓ : 𝒪)) [CommGroup G] [Fintype G]
    [HasEnoughRootsOfUnity 𝒪 (Monoid.exponent G)] [Fintype (G →* 𝒪ˣ)]
    (hGnd : ¬ (ℓ ∣ Fintype.card G))
    [AddCommGroup M] [Module ℤ_[ℓ] M] [DistribMulAction G M] [SMulCommClass G ℤ_[ℓ] M]
    (hfin : Module.length ℤ_[ℓ] M ≠ ⊤) :
    Module.length ℤ_[ℓ] M =
      ∑ χ : G →* 𝒪ˣ, Module.length 𝒪 (charEigenspace (R := 𝒪) (M := 𝒪 ⊗[ℤ_[ℓ]] M) χ) := by
  rw [← length_tensorProduct_padicInt_eq hunram hfin]
  exact length_eq_sum_charEigenspace (R := 𝒪) (G := G) (M := 𝒪 ⊗[ℤ_[ℓ]] M) (by
    simpa [map_natCast] using (padicInt_isUnit_natCast_of_not_dvd hGnd).map (algebraMap ℤ_[ℓ] 𝒪))
/-- **Parity-Filtered `ℤ_[ℓ]`-Length Formula for Odd-Weight Character Decomposition**. -/
theorem padicInt_length_oddWeight_eq_sum_oddChars {ℓ : ℕ} [Fact ℓ.Prime]
    {E 𝒪 M : Type*} [Field E] [NumberField E] [IsCMField E] [IsAbelianGalois ℚ E]
    [CommRing 𝒪] [IsDomain 𝒪] [DecidableEq 𝒪ˣ] [IsDiscreteValuationRing 𝒪] [Algebra ℤ_[ℓ] 𝒪]
    (hunram : Irreducible (ℓ : 𝒪)) [HasEnoughRootsOfUnity 𝒪 (Monoid.exponent (E ≃ₐ[ℚ] E))]
    [Fintype ((E ≃ₐ[ℚ] E) →* 𝒪ˣ)] (hℓ2 : ¬ (ℓ ∣ 2)) (hℓd : ¬ (ℓ ∣ Module.finrank ℚ E))
    {e : ℕ} (he_odd : Odd e) [AddCommGroup M] [Module ℤ_[ℓ] M]
    [DistribMulAction (E ≃ₐ[ℚ] E) M] [SMulCommClass (E ≃ₐ[ℚ] E) ℤ_[ℓ] M]
    (hsign : ∀ x : M, ((IsCMField.complexConj E).restrictScalars ℚ) • x = ((-1 : ℤ_[ℓ]) ^ e) • x)
    (hfin : Module.length ℤ_[ℓ] M ≠ ⊤) :
    Module.length ℤ_[ℓ] M =
      ∑ χ : {χ : (E ≃ₐ[ℚ] E) →* 𝒪ˣ // χ ((IsCMField.complexConj E).restrictScalars ℚ) = -1},
        Module.length 𝒪 (charEigenspace (R := 𝒪) (M := 𝒪 ⊗[ℤ_[ℓ]] M) χ.1) := by
  let _ : CommGroup (E ≃ₐ[ℚ] E) := commGroupOfIsAbelianGalois E
  let c : E ≃ₐ[ℚ] E := (IsCMField.complexConj E).restrictScalars ℚ
  have hc_sq : c * c = 1 := AlgEquiv.ext fun x ↦ IsCMField.complexConj_apply_apply E x
  have hGu : IsUnit ((Fintype.card (E ≃ₐ[ℚ] E) : ℕ) : 𝒪) := by
    rw [show Fintype.card (E ≃ₐ[ℚ] E) = Module.finrank ℚ E by
      rw [← Nat.card_eq_fintype_card, IsGalois.card_aut_eq_finrank ℚ E]]
    simpa [map_natCast] using (padicInt_isUnit_natCast_of_not_dvd hℓd).map (algebraMap ℤ_[ℓ] 𝒪)
  have h2u : IsUnit (2 : 𝒪) := by
    simpa [map_ofNat] using (padicInt_isUnit_natCast_of_not_dvd hℓ2).map (algebraMap ℤ_[ℓ] 𝒪)
  have htop : involutionSignSubmodule (R := 𝒪) (M := 𝒪 ⊗[ℤ_[ℓ]] M) c (-1 : 𝒪ˣ) = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ TensorProduct.inductionOn x (fun a m ↦ by
      change tensorActMap c (a ⊗ₜ[ℤ_[ℓ]] m) = ((-1 : 𝒪ˣ) : 𝒪) • (a ⊗ₜ[ℤ_[ℓ]] m)
      simp only [tensorActMap, TensorProduct.AlgebraTensorModule.map_tmul, LinearMap.id_coe, id_eq,
        LinearMap.coe_mk, AddHom.coe_mk, Units.val_neg, Units.val_one]
      rw [hsign m, he_odd.neg_one_pow, neg_one_smul, TensorProduct.tmul_neg, neg_smul, one_smul])
    (fun _ _ hx hy ↦ Submodule.add_mem _ hx hy)
  have hres := (involutionSignSubmodule_equiv_and_length (R := 𝒪) (G := E ≃ₐ[ℚ] E)
    (M := 𝒪 ⊗[ℤ_[ℓ]] M) hGu hc_sq (by simp : (-1 : 𝒪ˣ) * (-1 : 𝒪ˣ) = 1) h2u).2
  rw [htop, Module.length_top] at hres
  exact (length_tensorProduct_padicInt_eq hunram hfin).symm.trans hres
end PaperLib.NumberTheory.GaloisDeformation.ThornePatching.AbelianCharacterSplit
