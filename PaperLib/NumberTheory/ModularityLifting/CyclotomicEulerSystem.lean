module

public import PaperLib.NumberTheory.ModularityLifting.EulerFieldTower

import Mathlib.FieldTheory.KummerExtension
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.NumberTheory.NumberField.Cyclotomic.Frobenius
import TauCeti.NumberTheory.NumberField.Cyclotomic.Splitting
import TauCeti.NumberTheory.RamificationInertia.NumberField
import TauCeti.NumberTheory.RamificationInertia.Tower
import TauCeti.RingTheory.RootsOfUnity.CyclotomicUnits

/-!
# Cyclotomic Euler System Units, Norm/Congruence Relations, and Ramification

This module constructs the cyclotomic Euler system units `eulerAlphaUnit` inside
`eulerRealField p S`, proves their norm and congruence relations at primes `q`, and
establishes the ramification indices, inertia, and uniformizer `ζ_q - 1` needed for
Kolyvagin derivative classes.
-/

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum NumberField Polynomial
open IsCyclotomicExtension.Rat TauCeti TauCeti.NumberField
open scoped NumberField

public section

namespace Iwasawa

/-! ### 6. Euler System Units `eulerAlphaUnit`, Norm Relation, and Congruence -/

/-- The complex denominator `(1 - ζ_p ζ_S)(1 - ζ_p⁻¹ ζ_S)`. -/
noncomputable def eulerBetaComplex (p : ℕ) (S : Finset ℕ) : ℂ :=
  (1 - zetaComplex p * zetaProd S) * (1 - (zetaComplex p)⁻¹ * zetaProd S)

/-- The complex cyclotomic Euler system element
`((1 - ζ_p^a ζ_S)(1 - ζ_p^{-a} ζ_S)) / ((1 - ζ_p ζ_S)(1 - ζ_p⁻¹ ζ_S))`. -/
noncomputable def eulerAlphaComplex (p : ℕ) (a : (ZMod p)ˣ) (S : Finset ℕ) : ℂ :=
  ((1 - (zetaComplex p) ^ (a : ZMod p).val * zetaProd S) *
    (1 - (zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S)) /
    eulerBetaComplex p S

private lemma eulerBetaComplex_ne_zero {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) : eulerBetaComplex p S ≠ 0 := by
  have hprim := isPrimitiveRoot_zeta_mul_zetaProd hS
  have hn1 : 1 < p * eulerCond S := by
    have := hp.out.one_lt; have := eulerCond_pos hS; nlinarith
  have h1 : 1 - zetaComplex p * zetaProd S ≠ 0 :=
    sub_ne_zero.mpr (hprim.ne_one hn1).symm
  have hprim_inv : IsPrimitiveRoot ((zetaComplex p)⁻¹ * zetaProd S) (p * eulerCond S) :=
    isPrimitiveRoot_mul_of_coprime
      (isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv (isPrimitiveRoot_zetaProd hS)
      (coprime_p_eulerCond hS)
  have h2 : 1 - (zetaComplex p)⁻¹ * zetaProd S ≠ 0 :=
    sub_ne_zero.mpr (hprim_inv.ne_one hn1).symm
  exact mul_ne_zero h1 h2

lemma eulerAlphaComplex_empty_eq_cyclotomicUnit_sq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) :
    eulerAlphaComplex p a ∅ =
      (cyclotomicComplexEmbedding p
        (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
          CyclotomicField p ℚ)) ^ 2 := by
  have : IsCyclotomicExtension {p} ℚ (CyclotomicField p ℚ) :=
    CyclotomicField.isCyclotomicExtension p ℚ
  let z : ℂ := zetaComplex p
  have hz : IsPrimitiveRoot z p := isPrimitiveRoot_zetaComplex hp.out.ne_zero
  have hz0 : z ≠ 0 := hz.ne_zero hp.out.ne_zero
  have hβ0 : eulerBetaComplex p ∅ ≠ 0 := eulerBetaComplex_ne_zero (IsDistinctPrimeSet.empty p)
  have hmul : (cyclotomicComplexEmbedding p
      (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
        CyclotomicField p ℚ)) * (1 - z) =
      z ^ cyclotomicUnitExp p a * (1 - z ^ (a : ZMod p).val) := by
    have h1 := congrArg (cyclotomicComplexEmbedding p) (cyclotomicUnit_coe_mul_one_sub_zeta hp3 a)
    simp only [map_mul, map_sub, map_one, map_pow, cyclotomicComplexEmbedding_zeta] at h1
    simpa only [z, zetaComplex_eq_exp] using h1
  have hpow : z ^ (2 * cyclotomicUnitExp p a) = z * (z ^ (a : ZMod p).val)⁻¹ := by
    have hcast := two_mul_cyclotomicUnitExp_cast hp3 a
    have hadd : ((2 * cyclotomicUnitExp p a + (a : ZMod p).val : ℕ) : ZMod p) = (1 : ZMod p) := by
      rw [Nat.cast_add, hcast, ZMod.natCast_zmod_val, sub_add_cancel]
    have hmod : 2 * cyclotomicUnitExp p a + (a : ZMod p).val ≡ 1 [MOD p] :=
      (ZMod.natCast_eq_natCast_iff _ 1 p).mp (by simpa using hadd)
    have hprod : z ^ (2 * cyclotomicUnitExp p a) * z ^ (a : ZMod p).val = z := by
      rw [← pow_add, ← Nat.mod_add_div (2 * cyclotomicUnitExp p a + (a : ZMod p).val) p,
        pow_add, pow_mul, hz.pow_eq_one, one_pow, mul_one,
        show (2 * cyclotomicUnitExp p a + (a : ZMod p).val) % p = 1 % p from hmod,
        Nat.mod_eq_of_lt hp.out.one_lt, pow_one]
    exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero _ hz0)).mpr hprod
  rw [eulerAlphaComplex, eulerBetaComplex, zetaProd_empty, mul_one, mul_one, mul_one, mul_one,
    div_eq_iff (by simpa [eulerBetaComplex, zetaProd_empty] using hβ0)]
  have h_id1 : (1 - z) * (1 - z⁻¹) = -z⁻¹ * (1 - z) ^ 2 := by field_simp [hz0]; ring
  have h_id2 : (1 - z ^ (a : ZMod p).val) * (1 - z⁻¹ ^ (a : ZMod p).val) =
      -(z ^ (a : ZMod p).val)⁻¹ * (1 - z ^ (a : ZMod p).val) ^ 2 := by
    rw [inv_pow]; field_simp [pow_ne_zero _ hz0]; ring
  rw [h_id1, h_id2]
  calc -(z ^ (a : ZMod p).val)⁻¹ * (1 - z ^ (a : ZMod p).val) ^ 2
      = -z⁻¹ * (z ^ (2 * cyclotomicUnitExp p a) * (1 - z ^ (a : ZMod p).val) ^ 2) := by
          rw [hpow]; field_simp [hz0, pow_ne_zero _ hz0]
    _ = -z⁻¹ * (z ^ cyclotomicUnitExp p a * (1 - z ^ (a : ZMod p).val)) ^ 2 := by
          rw [mul_pow, ← pow_mul, mul_comm (cyclotomicUnitExp p a) 2]
    _ = -z⁻¹ * (cyclotomicComplexEmbedding p
          (((cyclotomicUnit p hp3 a : 𝓞 (realCyclotomicField p)) : realCyclotomicField p) :
            CyclotomicField p ℚ) * (1 - z)) ^ 2 := by rw [← hmul]
    _ = _ := by ring

private lemma isPrimitiveRoot_ringOfIntegers_of_complex {L : IntermediateField ℚ ℂ}
    {η : 𝓞 L} {n : ℕ} (h : IsPrimitiveRoot ((η : L) : ℂ) n) :
    IsPrimitiveRoot η n :=
  h.of_map_of_injective (f := L.val.toRingHom.comp (algebraMap (𝓞 L) L))
    (L.val.injective.comp RingOfIntegers.coe_injective)

private lemma one_sub_prim_isUnit_of_not_prime_pow {L : Type*} [Field L] [NumberField L]
    {n : ℕ} (hn0 : 0 < n) (hn : ∀ {r : ℕ}, r.Prime → ∀ k : ℕ, r ^ k ≠ n) {η : 𝓞 L}
    (hη : IsPrimitiveRoot η n) : IsUnit (1 - η) := by
  have : NeZero n := ⟨hn0.ne'⟩
  have hroot : Polynomial.IsRoot (Polynomial.cyclotomic n (𝓞 L)) η :=
    Polynomial.isRoot_cyclotomic_iff.mpr hη
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have heval := congrArg (Polynomial.eval 1) hq
  rw [Polynomial.eval_one_cyclotomic_not_prime_pow hn, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C] at heval
  exact isUnit_iff_exists_inv.mpr ⟨Polynomial.eval 1 q, heval.symm⟩

private lemma mul_eulerCond_not_prime_pow {p : ℕ} [hp : Fact p.Prime] {S : Finset ℕ}
    (hS : IsDistinctPrimeSet p S) (hne : S.Nonempty) :
    ∀ {r : ℕ}, r.Prime → ∀ k : ℕ, r ^ k ≠ p * eulerCond S := by
  intro r hr k h
  obtain ⟨ℓ, hℓ⟩ := hne
  have hp_dvd : p ∣ r ^ k := h.symm ▸ dvd_mul_right p (eulerCond S)
  have hℓ_dvd : ℓ ∣ r ^ k := h.symm ▸ dvd_mul_of_dvd_right (dvd_eulerCond_of_mem hℓ) p
  have hpr : p = r := (Nat.prime_dvd_prime_iff_eq hp.out hr).mp (hp.out.dvd_of_dvd_pow hp_dvd)
  have hℓr : ℓ = r :=
    (Nat.prime_dvd_prime_iff_eq (hS.prime_of_mem hℓ) hr).mp
      ((hS.prime_of_mem hℓ).dvd_of_dvd_pow hℓ_dvd)
  exact hS.ne_p_of_mem hℓ (hℓr.trans hpr.symm)

private lemma eulerAlphaComplex_mem_eulerRealField {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    eulerAlphaComplex p a S ∈ eulerRealField p S := by
  have hzL : zetaComplex p ∈ eulerFullField p S := zetaComplex_p_mem_eulerFullField hS
  have hSL : zetaProd S ∈ eulerFullField p S :=
    eulerRealField_le_eulerFullField hS (zetaProd_mem_eulerRealField p S)
  have hmemL : eulerAlphaComplex p a S ∈ eulerFullField p S := by
    rw [eulerAlphaComplex, eulerBetaComplex]
    exact div_mem
      (mul_mem (sub_mem (one_mem _) (mul_mem (pow_mem hzL _) hSL))
        (sub_mem (one_mem _) (mul_mem (pow_mem (inv_mem hzL) _) hSL)))
      (mul_mem (sub_mem (one_mem _) (mul_mem hzL hSL))
        (sub_mem (one_mem _) (mul_mem (inv_mem hzL) hSL)))
  let yL : eulerFullField p S := ⟨eulerAlphaComplex p a S, hmemL⟩
  suffices hy : yL ∈ eulerRealInFull hS from (mem_eulerRealInFull_iff hS yL).mp hy
  rw [eulerRealInFull_eq_fixedField hp3 hS, IntermediateField.mem_fixedField_iff]
  have hfix1 : eulerFullConj hS yL = yL := by
    apply Subtype.ext
    have hzp := eulerFullConj_zeta_p hS
    have hzp_inv : (eulerFullConj hS ⟨(zetaComplex p)⁻¹, inv_mem hzL⟩ : ℂ) = zetaComplex p := by
      have : (⟨(zetaComplex p)⁻¹, inv_mem hzL⟩ : eulerFullField p S) =
          (⟨zetaComplex p, hzL⟩ : eulerFullField p S)⁻¹ := rfl
      rw [this, map_inv₀]
      change ((eulerFullConj hS ⟨zetaComplex p, hzL⟩ : ℂ))⁻¹ = _; rw [hzp, inv_inv]
    have hzS : (eulerFullConj hS ⟨zetaProd S, hSL⟩ : ℂ) = zetaProd S := by
      have hzS_in : (⟨zetaProd S, hSL⟩ : eulerFullField p S) ∈ eulerRealInFull hS :=
        (mem_eulerRealInFull_iff hS _).mpr (zetaProd_mem_eulerRealField p S)
      rw [eulerRealInFull_eq_fixedField hp3 hS, IntermediateField.mem_fixedField_iff] at hzS_in
      exact congrArg Subtype.val (hzS_in (eulerFullConj hS) (Subgroup.mem_zpowers _))
    let zpL : eulerFullField p S := ⟨zetaComplex p, hzL⟩
    let zpiL : eulerFullField p S := ⟨(zetaComplex p)⁻¹, inv_mem hzL⟩
    let zSL : eulerFullField p S := ⟨zetaProd S, hSL⟩
    have hy_eq : yL = ((1 - zpL ^ (a : ZMod p).val * zSL) *
        (1 - zpiL ^ (a : ZMod p).val * zSL)) / ((1 - zpL * zSL) * (1 - zpiL * zSL)) :=
      Subtype.ext rfl
    rw [hy_eq]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow]
    change ((1 - (eulerFullConj hS zpL : ℂ) ^ (a : ZMod p).val * (eulerFullConj hS zSL : ℂ)) *
        (1 - (eulerFullConj hS zpiL : ℂ) ^ (a : ZMod p).val * (eulerFullConj hS zSL : ℂ))) /
      ((1 - (eulerFullConj hS zpL : ℂ) * (eulerFullConj hS zSL : ℂ)) *
        (1 - (eulerFullConj hS zpiL : ℂ) * (eulerFullConj hS zSL : ℂ))) = _
    rw [hzp, hzp_inv, hzS]
    change _ = eulerAlphaComplex p a S
    rw [eulerAlphaComplex, eulerBetaComplex]
    ring
  intro g hg
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  clear hg
  induction n using Int.induction_on with
  | zero => simp
  | succ m ih => rw [zpow_add_one, AlgEquiv.mul_apply, hfix1, ih]
  | pred m ih =>
    rw [zpow_sub_one, AlgEquiv.mul_apply]
    have hinv : (eulerFullConj hS)⁻¹ yL = yL :=
      (eulerFullConj hS).injective
        (by rw [← AlgEquiv.mul_apply, mul_inv_cancel, AlgEquiv.one_apply, hfix1])
    rw [hinv, ih]

private lemma isUnit_of_coe_isUnit_ringOfIntegers {K L : Type*} [Field K] [Field L]
    [NumberField K] [NumberField L] (ι : K →ₐ[ℚ] L) {x : K}
    (hx : ∃ u : (𝓞 L)ˣ, ((u : 𝓞 L) : L) = ι x) :
    ∃ u : (𝓞 K)ˣ, ((u : 𝓞 K) : K) = x := by
  obtain ⟨u, hu⟩ := hx
  have hx_int : IsIntegral ℤ x := by
    have h1 : IsIntegral ℤ (ι x) := hu ▸ (u : 𝓞 L).2
    exact (isIntegral_algHom_iff (ι.restrictScalars ℤ) ι.injective).mp h1
  have hne : x ≠ 0 := by
    rintro rfl; rw [map_zero] at hu
    exact u.ne_zero (RingOfIntegers.coe_injective (by simp [hu]))
  have hxi_int : IsIntegral ℤ x⁻¹ := by
    have hu_inv : ((u⁻¹ : (𝓞 L)ˣ) : L) = ι x⁻¹ := by
      apply mul_left_cancel₀ (show ι x ≠ 0 from (map_ne_zero ι).mpr hne)
      rw [← map_mul, mul_inv_cancel₀ hne, map_one, ← hu]
      exact_mod_cast congrArg (algebraMap (𝓞 L) L) (Units.mul_inv u)
    have h1 : IsIntegral ℤ (ι x⁻¹) := hu_inv ▸ ((u⁻¹ : (𝓞 L)ˣ) : 𝓞 L).2
    exact (isIntegral_algHom_iff (ι.restrictScalars ℤ) ι.injective).mp h1
  let xO : 𝓞 K := ⟨x, hx_int⟩
  let yO : 𝓞 K := ⟨x⁻¹, hxi_int⟩
  have hxy : xO * yO = 1 := RingOfIntegers.ext (mul_inv_cancel₀ hne)
  exact ⟨⟨xO, yO, hxy, mul_comm xO yO ▸ hxy⟩, rfl⟩

private lemma eulerAlphaComplex_isUnit_aux {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    ∃ u : (𝓞 (eulerRealField p S))ˣ,
      (((u : 𝓞 (eulerRealField p S)) : eulerRealField p S) : ℂ) = eulerAlphaComplex p a S := by
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  by_cases hne : S.Nonempty
  · let L := eulerFullField p S
    have hnotpp : ∀ {r : ℕ}, r.Prime → ∀ k : ℕ, r ^ k ≠ p * eulerCond S :=
      mul_eulerCond_not_prime_pow hS hne
    have hposS : 0 < p * eulerCond S := mul_pos hp.out.pos (eulerCond_pos hS)
    have hunit_of_prim : ∀ (w : ℂ), IsPrimitiveRoot w (p * eulerCond S) →
        ∃ u : (𝓞 L)ˣ, (((u : 𝓞 L) : L) : ℂ) = 1 - w := by
      intro w hw
      have hwL : w ∈ L := mem_eulerFullField_of_pow_eq_one hS hw.pow_eq_one
      have hw_int : IsIntegral ℤ (⟨w, hwL⟩ : L) :=
        IsIntegral.of_pow hposS
          (by rw [show (⟨w, hwL⟩ : L) ^ (p * eulerCond S) = 1 from Subtype.ext hw.pow_eq_one]
              exact isIntegral_one)
      let η : 𝓞 L := ⟨⟨w, hwL⟩, hw_int⟩
      have hη : IsPrimitiveRoot η (p * eulerCond S) :=
        isPrimitiveRoot_ringOfIntegers_of_complex (η := η) hw
      have hu : IsUnit (1 - η) := one_sub_prim_isUnit_of_not_prime_pow hposS hnotpp hη
      exact ⟨hu.unit, rfl⟩
    have hcop_a : (a : ZMod p).val.Coprime p := by
      have : NeZero p := ⟨hp.out.ne_zero⟩
      rw [Nat.coprime_comm]
      exact hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
        have h0 : ((a : ZMod p).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
        rw [ZMod.natCast_zmod_val] at h0
        exact a.ne_zero h0
    have hprim_zpa : IsPrimitiveRoot ((zetaComplex p) ^ (a : ZMod p).val) p :=
      (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_of_coprime _ hcop_a
    have hprim_zpai : IsPrimitiveRoot ((zetaComplex p)⁻¹ ^ (a : ZMod p).val) p :=
      (isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv.pow_of_coprime _ hcop_a
    obtain ⟨u1, hu1⟩ := hunit_of_prim ((zetaComplex p) ^ (a : ZMod p).val * zetaProd S)
      (isPrimitiveRoot_mul_of_coprime hprim_zpa
        (isPrimitiveRoot_zetaProd hS) (coprime_p_eulerCond hS))
    obtain ⟨u2, hu2⟩ := hunit_of_prim ((zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S)
      (isPrimitiveRoot_mul_of_coprime hprim_zpai
        (isPrimitiveRoot_zetaProd hS) (coprime_p_eulerCond hS))
    obtain ⟨u3, hu3⟩ := hunit_of_prim (zetaComplex p * zetaProd S)
      (isPrimitiveRoot_zeta_mul_zetaProd hS)
    obtain ⟨u4, hu4⟩ := hunit_of_prim ((zetaComplex p)⁻¹ * zetaProd S)
      (isPrimitiveRoot_mul_of_coprime
        (isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv (isPrimitiveRoot_zetaProd hS)
        (coprime_p_eulerCond hS))
    let uL : (𝓞 L)ˣ := (u1 * u2) * (u3 * u4)⁻¹
    let xK : eulerRealField p S := ⟨eulerAlphaComplex p a S,
      eulerAlphaComplex_mem_eulerRealField hp3 a hS⟩
    have huL_eq : ((uL : 𝓞 L) : L) =
        IntermediateField.inclusion (eulerRealField_le_eulerFullField hS) xK := by
      apply Subtype.ext
      have hmul : (((uL : 𝓞 L) : L) : ℂ) * eulerBetaComplex p S =
          (1 - (zetaComplex p) ^ (a : ZMod p).val * zetaProd S) *
            (1 - (zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S) := by
        have h34 : ((((u3 * u4 : (𝓞 L)ˣ) : 𝓞 L) : L) : ℂ) = eulerBetaComplex p S := by
          push_cast; rw [hu3, hu4, eulerBetaComplex]
        rw [← h34]
        have h12 : ((((u1 * u2 : (𝓞 L)ˣ) : 𝓞 L) : L) : ℂ) =
            (1 - (zetaComplex p) ^ (a : ZMod p).val * zetaProd S) *
              (1 - (zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S) := by
          push_cast; rw [hu1, hu2]
        rw [← h12]
        have hcancel : uL * (u3 * u4) = u1 * u2 := inv_mul_cancel_right (u1 * u2) (u3 * u4)
        simpa [Units.val_mul] using congrArg (fun v : (𝓞 L)ˣ ↦ (((v : 𝓞 L) : L) : ℂ)) hcancel
      change (((uL : 𝓞 L) : L) : ℂ) = eulerAlphaComplex p a S
      rw [eulerAlphaComplex, eq_div_iff (eulerBetaComplex_ne_zero hS)]
      exact hmul
    obtain ⟨uK, huK⟩ := isUnit_of_coe_isUnit_ringOfIntegers
      (IntermediateField.inclusion (eulerRealField_le_eulerFullField hS)) ⟨uL, huL_eq⟩
    exact ⟨uK, congrArg Subtype.val huK⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    let e := eulerRealEquivEmpty p hp3
    let eO : 𝓞 (realCyclotomicField p) ≃+* 𝓞 (eulerRealField p ∅) :=
      RingOfIntegers.mapRingEquiv e.toRingEquiv
    let u : (𝓞 (eulerRealField p ∅))ˣ := (Units.map eO.toMonoidHom (cyclotomicUnit p hp3 a)) ^ 2
    refine ⟨u, ?_⟩
    rw [eulerAlphaComplex_empty_eq_cyclotomicUnit_sq hp3 a]
    simp only [u, Units.val_pow_eq_pow_val, map_pow, SubmonoidClass.coe_pow]
    congr 1
    exact eulerRealEquivEmpty_coe p hp3 _

/-- The cyclotomic Euler system unit `α_a(S) ∈ (𝓞 (eulerRealField p S))ˣ`. -/
noncomputable def eulerAlphaUnit {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) : (𝓞 (eulerRealField p S))ˣ :=
  (eulerAlphaComplex_isUnit_aux hp3 a hS).choose

@[simp]
lemma eulerAlphaUnit_coe {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S) :
    (((eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) : eulerRealField p S) : ℂ) =
      eulerAlphaComplex p a S :=
  (eulerAlphaComplex_isUnit_aux hp3 a hS).choose_spec

lemma eulerAlphaUnit_empty_eq_cyclotomicUnit_sq {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (a : (ZMod p)ˣ) :
    eulerAlphaUnit hp3 a (IsDistinctPrimeSet.empty p) =
      (Units.map (RingOfIntegers.mapRingEquiv (eulerRealEquivEmpty p hp3).toRingEquiv).toMonoidHom
        (cyclotomicUnit p hp3 a)) ^ 2 := by
  apply Units.ext
  apply RingOfIntegers.coe_injective
  apply Subtype.ext
  rw [eulerAlphaUnit_coe, eulerAlphaComplex_empty_eq_cyclotomicUnit_sq hp3 a]
  simp only [Units.val_pow_eq_pow_val, map_pow, SubmonoidClass.coe_pow]
  congr 1
  exact (eulerRealEquivEmpty_coe p hp3 _).symm

private lemma prod_one_sub_mul_zeta_pow {q : ℕ} (hq : q.Prime) (w : ℂ) (hw : 1 - w ≠ 0) :
    let : NeZero q := ⟨hq.ne_zero⟩
    ∏ c : (ZMod q)ˣ, (1 - w * (zetaComplex q) ^ (c : ZMod q).val) =
      (1 - w ^ q) / (1 - w) := by
  intro
  have hζ : IsPrimitiveRoot (zetaComplex q) q := isPrimitiveRoot_zetaComplex hq.ne_zero
  have hpoly : (Polynomial.X ^ q - Polynomial.C (w ^ q) : ℂ[X]) =
      ∏ k ∈ Finset.range q, (Polynomial.X - Polynomial.C ((zetaComplex q) ^ k * w)) :=
    X_pow_sub_C_eq_prod hζ hq.pos rfl
  have heval := congrArg (Polynomial.eval 1) hpoly
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Polynomial.eval_C, Polynomial.eval_prod] at heval
  have hsplit : ∏ k ∈ Finset.range q, (1 - (zetaComplex q) ^ k * w) =
      (1 - w) * ∏ k ∈ Finset.range (q - 1), (1 - w * (zetaComplex q) ^ (k + 1)) := by
    have hq1 : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.pos).symm
    conv_lhs => arg 1; rw [hq1]
    rw [Finset.prod_range_succ']
    simp only [pow_zero, one_mul, mul_comm (1 - w)]
    congr 1
    exact Finset.prod_congr rfl fun k _ ↦ by ring
  have hbij : ∏ c : (ZMod q)ˣ, (1 - w * (zetaComplex q) ^ (c : ZMod q).val) =
      ∏ k ∈ Finset.range (q - 1), (1 - w * (zetaComplex q) ^ (k + 1)) := by
    have : Fact q.Prime := ⟨hq⟩
    refine Finset.prod_bij (fun c _ ↦ (c : ZMod q).val - 1) ?_ ?_ ?_ ?_
    · intro c _
      rw [Finset.mem_range]
      have hpos : 0 < (c : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦
        c.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have hlt : (c : ZMod q).val < q := ZMod.val_lt _
      omega
    · intro c₁ _ c₂ _ h
      have h1 : 0 < (c₁ : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦
        c₁.ne_zero ((ZMod.val_eq_zero _).mp h0)
      have h2 : 0 < (c₂ : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦
        c₂.ne_zero ((ZMod.val_eq_zero _).mp h0)
      exact Units.ext (ZMod.val_injective q (by omega))
    · intro k hk
      rw [Finset.mem_range] at hk
      have hne0 : ((k + 1 : ℕ) : ZMod q) ≠ 0 := by
        intro h0
        have hdvd : q ∣ k + 1 := (ZMod.natCast_eq_zero_iff (k + 1) q).mp h0
        have := Nat.le_of_dvd (Nat.succ_pos k) hdvd
        omega
      refine ⟨Units.mk0 ((k + 1 : ℕ) : ZMod q) hne0, Finset.mem_univ _, ?_⟩
      change (((k + 1 : ℕ) : ZMod q).val) - 1 = k
      rw [ZMod.val_natCast_of_lt (by omega)]; omega
    · intro c _
      have hpos : 0 < (c : ZMod q).val := Nat.pos_of_ne_zero fun h0 ↦
        c.ne_zero ((ZMod.val_eq_zero _).mp h0)
      rw [Nat.sub_add_cancel hpos]
  rw [hbij, eq_div_iff hw, mul_comm, ← hsplit, ← heval]

lemma eulerAlphaUnit_norm_insert {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S) :
    let hT := hS.insert hq hqp
    let : NeZero q := ⟨hq.ne_zero⟩
    let ι : 𝓞 (eulerRealField p S) →+* 𝓞 (eulerRealField p (insert q S)) :=
      RingOfIntegers.mapRingHom (IntermediateField.inclusion
        (eulerRealField_mono p (Finset.subset_insert q S))).toRingHom
    ∏ c : (ZMod q)ˣ, (eulerGalInsert hq hqp hqS hS c • eulerAlphaUnit hp3 a hT) =
      Units.map ι.toMonoidHom
        ((eulerFrob hS hq hqp hqS • eulerAlphaUnit hp3 a hS) *
          (eulerAlphaUnit hp3 a hS)⁻¹) := by
  intro hT _ ι
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : NumberField (eulerRealField p (insert q S)) := numberField_eulerRealField hT
  apply Units.ext; apply RingOfIntegers.coe_injective; apply Subtype.ext
  have hlhs : ((((∏ c : (ZMod q)ˣ,
      (eulerGalInsert hq hqp hqS hS c • eulerAlphaUnit hp3 a hT) :
        (𝓞 (eulerRealField p (insert q S)))ˣ) : 𝓞 (eulerRealField p (insert q S))) :
          eulerRealField p (insert q S)) : ℂ) =
      ∏ c : (ZMod q)ˣ,
        (((1 - (zetaComplex p) ^ (a : ZMod p).val * zetaProd S *
            (zetaComplex q) ^ (c : ZMod q).val) *
          (1 - (zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S *
            (zetaComplex q) ^ (c : ZMod q).val)) /
        ((1 - zetaComplex p * zetaProd S * (zetaComplex q) ^ (c : ZMod q).val) *
          (1 - (zetaComplex p)⁻¹ * zetaProd S * (zetaComplex q) ^ (c : ZMod q).val))) := by
    let φ : (𝓞 (eulerRealField p (insert q S)))ˣ →* ℂ :=
      (eulerRealField p (insert q S)).val.toMonoidHom.comp
        ((algebraMap (𝓞 (eulerRealField p (insert q S)))
          (eulerRealField p (insert q S))).toMonoidHom.comp (Units.coeHom _))
    change φ (∏ c : (ZMod q)ˣ, eulerGalInsert hq hqp hqS hS c • eulerAlphaUnit hp3 a hT) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    let σ := eulerGalInsert hq hqp hqS hS c
    let T := insert q S
    have : NeZero (p * eulerCond T) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hT)⟩
    have : IsCyclotomicExtension {p * eulerCond T} ℚ (eulerFullField p T) :=
      isCyclotomicExtension_eulerFullField hT
    have : NumberField (eulerFullField p T) := numberField_eulerFullField hT
    let bT : (ZMod (eulerCond T))ˣ :=
      (Units.mapEquiv (ZMod.ringEquivCongr (eulerCond_insert hqS)).toMulEquiv).symm
        ((zmodUnitsProdEquiv (coprime_of_prime_not_mem_eulerCond hq hS hqS)).symm (c, 1))
    let σL : Gal(eulerFullField p T/ℚ) :=
      (galEquivZMod (p * eulerCond T) (eulerFullField p T)).symm
        ((zmodUnitsProdEquiv (coprime_p_eulerCond hT)).symm (1, bT))
    have hσ_eq : σ = eulerFullToRealGal hT σL :=
      eulerGalInsert_eq_eulerFullToRealGal hq hqp hqS hS c
    have hσ_coe : φ (eulerGalInsert hq hqp hqS hS c • eulerAlphaUnit hp3 a hT) =
        (σL ⟨eulerAlphaComplex p a T,
          eulerRealField_le_eulerFullField hT (eulerAlphaComplex_mem_eulerRealField hp3 a hT)⟩ :
            ℂ) := by
      change ((σ ((eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p T)) :
        eulerRealField p T) : eulerRealField p T) : ℂ) = _
      rw [hσ_eq, eulerFullToRealGal_coe]
      exact congrArg (fun z : eulerFullField p T ↦ (σL z : ℂ))
        (Subtype.ext (eulerAlphaUnit_coe hp3 a hT))
    rw [hσ_coe]
    have hzpL : (σL ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hT⟩ : ℂ) = zetaComplex p := by
      have hzpow : (⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hT⟩ :
          eulerFullField p T) ^ p = 1 :=
        Subtype.ext (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one
      have h1 := eulerFull_gal_apply_root (dvd_mul_right p (eulerCond T)) σL hzpow
      have h2 : ZMod.unitsMap (dvd_mul_right p (eulerCond T))
          (galEquivZMod (p * eulerCond T) (eulerFullField p T) σL) = 1 := by
        simp [σL, ← zmodUnitsProdEquiv_fst (coprime_p_eulerCond hT)]
      rw [h2] at h1
      have : Fact (1 < p) := ⟨hp.out.one_lt⟩
      simpa [ZMod.val_one] using congrArg Subtype.val h1
    have hzpiL : (σL ⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hT)⟩ : ℂ) =
        (zetaComplex p)⁻¹ := by
      have : (⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hT)⟩ :
          eulerFullField p T) =
          (⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hT⟩ : eulerFullField p T)⁻¹ := rfl
      rw [this, map_inv₀]; change ((σL ⟨zetaComplex p, _⟩ : ℂ))⁻¹ = _; rw [hzpL]
    have hzSL : (σL ⟨zetaProd S, eulerRealField_le_eulerFullField hT
        (eulerRealField_mono p (Finset.subset_insert q S) (zetaProd_mem_eulerRealField p S))⟩ :
          ℂ) = zetaProd S := by
      have h1 := eulerGalInsert_fixes_sub hq hqp hqS hS c
        ⟨zetaProd S, zetaProd_mem_eulerRealField p S⟩
      rw [show eulerGalInsert hq hqp hqS hS c = eulerFullToRealGal hT σL from hσ_eq] at h1
      rw [eulerFullToRealGal_coe hT σL] at h1
      exact h1
    have hzqL : (σL ⟨zetaComplex q,
        zetaComplex_mem_eulerFullField hT (Finset.mem_insert_self q S)⟩ : ℂ) =
        (zetaComplex q) ^ (c : ZMod q).val := by
      have h1 := eulerGalInsert_apply_zeta_q hq hqp hqS hS c
      rw [show eulerGalInsert hq hqp hqS hS c = eulerFullToRealGal hT σL from hσ_eq] at h1
      rw [eulerFullToRealGal_coe hT σL] at h1
      exact h1
    let zpT : eulerFullField p T := ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hT⟩
    let zpiT : eulerFullField p T :=
      ⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hT)⟩
    let zST : eulerFullField p T := ⟨zetaProd S, eulerRealField_le_eulerFullField hT
      (eulerRealField_mono p (Finset.subset_insert q S) (zetaProd_mem_eulerRealField p S))⟩
    let zqT : eulerFullField p T := ⟨zetaComplex q,
      zetaComplex_mem_eulerFullField hT (Finset.mem_insert_self q S)⟩
    have heq : (⟨eulerAlphaComplex p a T,
        eulerRealField_le_eulerFullField hT (eulerAlphaComplex_mem_eulerRealField hp3 a hT)⟩ :
          eulerFullField p T) =
        ((1 - zpT ^ (a : ZMod p).val * (zqT * zST)) *
          (1 - zpiT ^ (a : ZMod p).val * (zqT * zST))) /
        ((1 - zpT * (zqT * zST)) * (1 - zpiT * (zqT * zST))) := by
      apply Subtype.ext
      change eulerAlphaComplex p a (insert q S) = _
      rw [eulerAlphaComplex, eulerBetaComplex, zetaProd_insert hqS]
      rfl
    rw [heq]
    simp only [map_div₀, map_mul, map_sub, map_one, map_pow]
    change ((1 - (σL zpT : ℂ) ^ (a : ZMod p).val * ((σL zqT : ℂ) * (σL zST : ℂ))) *
        (1 - (σL zpiT : ℂ) ^ (a : ZMod p).val * ((σL zqT : ℂ) * (σL zST : ℂ)))) /
      ((1 - (σL zpT : ℂ) * ((σL zqT : ℂ) * (σL zST : ℂ))) *
        (1 - (σL zpiT : ℂ) * ((σL zqT : ℂ) * (σL zST : ℂ)))) = _
    rw [hzpL, hzpiL, hzSL, hzqL]; ring
  rw [hlhs]
  have hrhs : (((Units.map ι.toMonoidHom
      ((eulerFrob hS hq hqp hqS • eulerAlphaUnit hp3 a hS) *
        (eulerAlphaUnit hp3 a hS)⁻¹) : 𝓞 (eulerRealField p (insert q S))) :
          eulerRealField p (insert q S)) : ℂ) =
      (((1 - ((zetaComplex p) ^ (a : ZMod p).val * zetaProd S) ^ q) *
        (1 - ((zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S) ^ q)) /
      ((1 - (zetaComplex p * zetaProd S) ^ q) *
        (1 - ((zetaComplex p)⁻¹ * zetaProd S) ^ q))) /
      eulerAlphaComplex p a S := by
    let hcop : q.Coprime (p * eulerCond S) :=
      ((Nat.coprime_primes hq hp.out).mpr hqp).mul_right
        (coprime_of_prime_not_mem_eulerCond hq hS hqS)
    let fL : Gal(eulerFullField p S/ℚ) :=
      (galEquivZMod (p * eulerCond S) (eulerFullField p S)).symm (ZMod.unitOfCoprime q hcop)
    have hfL_pow : ∀ (w : eulerFullField p S), w ^ (p * eulerCond S) = 1 → fL w = w ^ q := by
      intro w hw
      rw [galEquivZMod_apply_of_pow_eq (p * eulerCond S) (eulerFullField p S) fL hw]
      simp only [fL, MulEquiv.apply_symm_apply, ZMod.coe_unitOfCoprime]
      rw [ZMod.val_natCast]
      conv_rhs => rw [← Nat.mod_add_div q (p * eulerCond S)]
      rw [pow_add, pow_mul, hw, one_pow, mul_one]
    have hval_inv : ((((eulerAlphaUnit hp3 a hS)⁻¹ : (𝓞 (eulerRealField p S))ˣ) :
        eulerRealField p S) : ℂ) = (eulerAlphaComplex p a S)⁻¹ := by
      let φS : 𝓞 (eulerRealField p S) →+* ℂ :=
        (eulerRealField p S).val.toRingHom.comp
          (algebraMap (𝓞 (eulerRealField p S)) (eulerRealField p S))
      have h1 := congrArg φS (Units.mul_inv (eulerAlphaUnit hp3 a hS))
      rw [map_mul, map_one,
        show φS (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) = eulerAlphaComplex p a S from
          eulerAlphaUnit_coe hp3 a hS] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hval_frob : (((eulerFrob hS hq hqp hqS • eulerAlphaUnit hp3 a hS :
        𝓞 (eulerRealField p S)) : eulerRealField p S) : ℂ) =
        ((1 - ((zetaComplex p) ^ (a : ZMod p).val * zetaProd S) ^ q) *
          (1 - ((zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S) ^ q)) /
        ((1 - (zetaComplex p * zetaProd S) ^ q) *
          (1 - ((zetaComplex p)⁻¹ * zetaProd S) ^ q)) := by
      have hfrob_eq : eulerFrob hS hq hqp hqS = eulerFullToRealGal hS fL :=
        eulerFrob_eq_eulerFullToRealGal hS hq hqp hqS
      change ((eulerFrob hS hq hqp hqS
        ((eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) : eulerRealField p S) :
          eulerRealField p S) : ℂ) = _
      rw [hfrob_eq, eulerFullToRealGal_coe]
      let zpS : eulerFullField p S := ⟨zetaComplex p, zetaComplex_p_mem_eulerFullField hS⟩
      let zpiS : eulerFullField p S :=
        ⟨(zetaComplex p)⁻¹, inv_mem (zetaComplex_p_mem_eulerFullField hS)⟩
      let zSS : eulerFullField p S := ⟨zetaProd S,
        eulerRealField_le_eulerFullField hS (zetaProd_mem_eulerRealField p S)⟩
      have hzp_pow : zpS ^ (p * eulerCond S) = 1 := Subtype.ext (by
        change (zetaComplex p) ^ (p * eulerCond S) = 1
        rw [pow_mul, (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one, one_pow])
      have hzpi_pow : zpiS ^ (p * eulerCond S) = 1 := Subtype.ext (by
        change ((zetaComplex p)⁻¹) ^ (p * eulerCond S) = 1
        rw [inv_pow, pow_mul, (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one,
          one_pow, inv_one])
      have hzS_pow : zSS ^ (p * eulerCond S) = 1 := Subtype.ext (by
        change (zetaProd S) ^ (p * eulerCond S) = 1
        rw [mul_comm, pow_mul, (isPrimitiveRoot_zetaProd hS).pow_eq_one, one_pow])
      have heq : (⟨(((eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) :
          eulerRealField p S) : ℂ),
          eulerRealField_le_eulerFullField hS
            ((eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) : eulerRealField p S).2⟩ :
            eulerFullField p S) =
          ((1 - (zpS ^ (a : ZMod p).val * zSS)) * (1 - (zpiS ^ (a : ZMod p).val * zSS))) /
          ((1 - (zpS * zSS)) * (1 - (zpiS * zSS))) :=
        Subtype.ext (eulerAlphaUnit_coe hp3 a hS)
      rw [heq]
      simp only [map_div₀, map_mul, map_sub, map_one, map_pow]
      have h_all : ∀ (w : eulerFullField p S), w ^ (p * eulerCond S) = 1 →
          (fL w : ℂ) = (w : ℂ) ^ q := fun w hw ↦ congrArg Subtype.val (hfL_pow w hw)
      change ((1 - (fL zpS : ℂ) ^ (a : ZMod p).val * (fL zSS : ℂ)) *
          (1 - (fL zpiS : ℂ) ^ (a : ZMod p).val * (fL zSS : ℂ))) /
        ((1 - (fL zpS : ℂ) * (fL zSS : ℂ)) * (1 - (fL zpiS : ℂ) * (fL zSS : ℂ))) = _
      rw [h_all _ hzp_pow, h_all _ hzpi_pow, h_all _ hzS_pow]
      change ((1 - ((zetaComplex p) ^ q) ^ (a : ZMod p).val * (zetaProd S) ^ q) *
          (1 - (((zetaComplex p)⁻¹) ^ q) ^ (a : ZMod p).val * (zetaProd S) ^ q)) /
        ((1 - (zetaComplex p) ^ q * (zetaProd S) ^ q) *
          (1 - ((zetaComplex p)⁻¹) ^ q * (zetaProd S) ^ q)) = _
      simp only [mul_pow, ← pow_mul]
      rw [mul_comm q (a : ZMod p).val]
    change (((eulerFrob hS hq hqp hqS • eulerAlphaUnit hp3 a hS :
        𝓞 (eulerRealField p S)) : eulerRealField p S) : ℂ) *
      ((((eulerAlphaUnit hp3 a hS)⁻¹ : (𝓞 (eulerRealField p S))ˣ) : eulerRealField p S) : ℂ) = _
    rw [hval_frob, hval_inv]; ring
  rw [hrhs]
  -- Apply `prod_one_sub_mul_zeta_pow` to all four factors.
  have hne_all : ∀ (w : ℂ), IsPrimitiveRoot w (p * eulerCond S) → 1 - w ≠ 0 := by
    intro w hw
    have hn1 : 1 < p * eulerCond S := by have := hp.out.one_lt; have := eulerCond_pos hS; nlinarith
    exact sub_ne_zero.mpr (hw.ne_one hn1).symm
  have hcop_a : (a : ZMod p).val.Coprime p := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    rw [Nat.coprime_comm]
    exact hp.out.coprime_iff_not_dvd.mpr fun hdvd ↦ by
      have h0 : ((a : ZMod p).val : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
      rw [ZMod.natCast_zmod_val] at h0; exact a.ne_zero h0
  have h1 := prod_one_sub_mul_zeta_pow hq ((zetaComplex p) ^ (a : ZMod p).val * zetaProd S)
    (hne_all _ (isPrimitiveRoot_mul_of_coprime
      ((isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_of_coprime _ hcop_a)
      (isPrimitiveRoot_zetaProd hS) (coprime_p_eulerCond hS)))
  have h2 := prod_one_sub_mul_zeta_pow hq ((zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S)
    (hne_all _ (isPrimitiveRoot_mul_of_coprime
      ((isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv.pow_of_coprime _ hcop_a)
      (isPrimitiveRoot_zetaProd hS) (coprime_p_eulerCond hS)))
  have h3 := prod_one_sub_mul_zeta_pow hq (zetaComplex p * zetaProd S)
    (hne_all _ (isPrimitiveRoot_zeta_mul_zetaProd hS))
  have h4 := prod_one_sub_mul_zeta_pow hq ((zetaComplex p)⁻¹ * zetaProd S)
    (hne_all _ (isPrimitiveRoot_mul_of_coprime
      (isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv
      (isPrimitiveRoot_zetaProd hS) (coprime_p_eulerCond hS)))
  rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, h1, h2, h3, h4,
    eulerAlphaComplex, eulerBetaComplex]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ring

private lemma comap_bot_le_of_inj {K L : Type*} [Field K] [Field L] [Algebra K L]
    (P : Ideal (𝓞 K)) :
    (⊥ : Ideal (𝓞 L)).comap (algebraMap (𝓞 K) (𝓞 L)) ≤ P := by
  intro a ha
  rw [Ideal.mem_comap, Ideal.mem_bot] at ha
  have ha0 : a = 0 := Subtype.ext ((algebraMap K L).injective
    ((congrArg Subtype.val ha).trans (map_zero _).symm))
  rw [ha0]
  exact zero_mem _

private lemma liesOver_map_ringEquiv {A B : Type*} [CommRing A] [CommRing B]
    (e : A ≃+* B) (P : Ideal A) (q : ℕ) [P.LiesOver (Ideal.span {(q : ℤ)})] :
    (P.map e.toRingHom).LiesOver (Ideal.span {(q : ℤ)}) := by
  constructor
  rw [Ideal.under_def]
  have h1 : P.under ℤ = Ideal.span {(q : ℤ)} := (P.over_def (Ideal.span {(q : ℤ)})).symm
  ext z
  simp only [Ideal.mem_comap, ← h1, Ideal.under_def]
  rw [show algebraMap ℤ B z = e (algebraMap ℤ A z) from (map_intCast e z).symm,
    Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
  exact ⟨fun ha ↦ ⟨_, ha, rfl⟩, fun ⟨a, ha, hab⟩ ↦ e.injective hab ▸ ha⟩

private lemma ramificationIdx_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Module.IsTorsionFree ℤ R] [Module.IsTorsionFree ℤ S]
    (e : R ≃+* S) (P : Ideal R) [P.IsPrime] {q : ℕ} (hq : q ≠ 0)
    [P.LiesOver (Ideal.span {(q : ℤ)})] :
    (P.map e.toRingHom).ramificationIdx ℤ = P.ramificationIdx ℤ := by
  have : (P.map e.toRingHom).IsPrime := Ideal.map_isPrime_of_equiv e
  have : (P.map e.toRingHom).LiesOver (Ideal.span {(q : ℤ)}) := liesOver_map_ringEquiv e P q
  have hq_bot : (Ideal.span {(q : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hq
  let eA : R ≃ₐ[ℤ] S := { e with commutes' := fun z ↦ map_intCast e z }
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {(q : ℤ)})
      (q := P.map e.toRingHom) hq_bot,
    ← Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {(q : ℤ)}) (q := P) hq_bot]
  exact Ideal.ramificationIdx'_map_eq (Ideal.span {(q : ℤ)}) P eA

private lemma ramificationIdx_comap_ringEquiv {R S : Type*} [CommRing R] [CommRing S]
    [IsDedekindDomain R] [IsDedekindDomain S] [Module.IsTorsionFree ℤ R] [Module.IsTorsionFree ℤ S]
    (e : R ≃+* S) (P : Ideal S) [P.IsPrime] {q : ℕ} (hq : q ≠ 0)
    [P.LiesOver (Ideal.span {(q : ℤ)})] :
    (P.comap e.toRingHom).ramificationIdx ℤ = P.ramificationIdx ℤ := by
  have : (P.comap e.toRingHom).IsPrime := Ideal.comap_isPrime e.toRingHom P
  have : (P.comap e.toRingHom).LiesOver (Ideal.span {(q : ℤ)}) := by
    constructor; rw [Ideal.under_def]
    have h1 : P.under ℤ = Ideal.span {(q : ℤ)} := (P.over_def (Ideal.span {(q : ℤ)})).symm
    ext z; simp only [Ideal.mem_comap, ← h1, Ideal.under_def]
    rw [show e.toRingHom (algebraMap ℤ R z) = algebraMap ℤ S z from map_intCast e z]
  have hq_bot : (Ideal.span {(q : ℤ)} : Ideal ℤ) ≠ ⊥ := by
    simpa [Ideal.span_singleton_eq_bot] using hq
  let eA : R ≃ₐ[ℤ] S := { e with commutes' := fun z ↦ map_intCast e z }
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {(q : ℤ)})
      (q := P.comap e.toRingHom) hq_bot,
    ← Ideal.ramificationIdx'_eq_ramificationIdx (p := Ideal.span {(q : ℤ)}) (q := P) hq_bot]
  exact Ideal.ramificationIdx'_comap_eq (Ideal.span {(q : ℤ)}) eA P

lemma eulerAlphaUnit_congr_insert {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) (a : (ZMod p)ˣ)
    {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (Q : Ideal (𝓞 (eulerRealField p (insert q S)))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(q : ℤ)})] :
    let hT := hS.insert hq hqp
    let ι : 𝓞 (eulerRealField p S) →+* 𝓞 (eulerRealField p (insert q S)) :=
      RingOfIntegers.mapRingHom (IntermediateField.inclusion
        (eulerRealField_mono p (Finset.subset_insert q S))).toRingHom
    (eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p (insert q S))) -
      ι (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) ∈ Q := by
  intro hT ι
  have : Fact q.Prime := ⟨hq⟩
  let T := insert q S
  have : NumberField (eulerFullField p T) := numberField_eulerFullField hT
  have : NumberField (eulerRealField p T) := numberField_eulerRealField hT
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  let e := eulerRealInFullEquiv hT
  let eO : 𝓞 (eulerRealField p T) ≃+* 𝓞 (eulerRealInFull hT) :=
    RingOfIntegers.mapRingEquiv e.toRingEquiv
  let Q' : Ideal (𝓞 (eulerRealInFull hT)) := Q.map eO.toRingHom
  have hQ'_prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv eO
  obtain ⟨QL, -, hQL_prime, hQL_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal (𝓞 (eulerFullField p T)))
      (comap_bot_le_of_inj Q')
  have : QL.LiesOver Q' := ⟨hQL_over.symm⟩
  have hq_mem_QL : (q : 𝓞 (eulerFullField p T)) ∈ QL := by
    have hqQ : (q : 𝓞 (eulerRealField p T)) ∈ Q := by
      have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
      rw [Q.over_def (Ideal.span {(q : ℤ)}), Ideal.under_def, Ideal.mem_comap] at h1
      simpa using h1
    have hqQ' : (q : 𝓞 (eulerRealInFull hT)) ∈ Q' := by
      have : (q : 𝓞 (eulerRealInFull hT)) = eO (q : 𝓞 (eulerRealField p T)) :=
        (map_natCast eO q).symm
      rw [this]; exact Ideal.mem_map_of_mem _ hqQ
    rw [← hQL_over, Ideal.mem_comap] at hqQ'
    simpa using hqQ'
  -- Build integral roots of unity in `𝓞 (eulerFullField p T)`.
  let mkInt : ∀ (w : ℂ) (n : ℕ), 0 < n → w ^ n = 1 → w ∈ eulerFullField p T →
      𝓞 (eulerFullField p T) :=
    fun w n hn hpow hw ↦
      ⟨⟨w, hw⟩, IsIntegral.of_pow hn (by
        rw [show (⟨w, hw⟩ : eulerFullField p T) ^ n = 1 from Subtype.ext hpow]
        exact isIntegral_one)⟩
  let zpO : 𝓞 (eulerFullField p T) :=
    mkInt (zetaComplex p) p hp.out.pos (isPrimitiveRoot_zetaComplex hp.out.ne_zero).pow_eq_one
      (zetaComplex_p_mem_eulerFullField hT)
  let zpiO : 𝓞 (eulerFullField p T) :=
    mkInt (zetaComplex p)⁻¹ p hp.out.pos
      (isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv.pow_eq_one
      (inv_mem (zetaComplex_p_mem_eulerFullField hT))
  let zSO : 𝓞 (eulerFullField p T) :=
    mkInt (zetaProd S) (eulerCond S) (eulerCond_pos hS) (isPrimitiveRoot_zetaProd hS).pow_eq_one
      (eulerRealField_le_eulerFullField hT
        (eulerRealField_mono p (Finset.subset_insert q S) (zetaProd_mem_eulerRealField p S)))
  let zqO : 𝓞 (eulerFullField p T) :=
    mkInt (zetaComplex q) q hq.pos (isPrimitiveRoot_zetaComplex hq.ne_zero).pow_eq_one
      (zetaComplex_mem_eulerFullField hT (Finset.mem_insert_self q S))
  have hzq_prim : IsPrimitiveRoot zqO q :=
    isPrimitiveRoot_ringOfIntegers_of_complex (η := zqO) (isPrimitiveRoot_zetaComplex hq.ne_zero)
  have hzq_sub_mem : zqO - 1 ∈ QL := by
    obtain ⟨u, hu⟩ := hzq_prim.associated_sub_one_pow_prime
    have hpow_mem : (zqO - 1) ^ (q - 1) ∈ QL := by
      have h1 : (zqO - 1) ^ (q - 1) =
          (q : 𝓞 (eulerFullField p T)) * (u⁻¹ : (𝓞 (eulerFullField p T))ˣ) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h1]
      exact QL.mul_mem_right _ hq_mem_QL
    exact hQL_prime.mem_of_pow_mem (q - 1) hpow_mem
  let numT : 𝓞 (eulerFullField p T) :=
    (1 - zpO ^ (a : ZMod p).val * (zqO * zSO)) * (1 - zpiO ^ (a : ZMod p).val * (zqO * zSO))
  let numS : 𝓞 (eulerFullField p T) :=
    (1 - zpO ^ (a : ZMod p).val * zSO) * (1 - zpiO ^ (a : ZMod p).val * zSO)
  let denT : 𝓞 (eulerFullField p T) := (1 - zpO * (zqO * zSO)) * (1 - zpiO * (zqO * zSO))
  let denS : 𝓞 (eulerFullField p T) := (1 - zpO * zSO) * (1 - zpiO * zSO)
  have hfactor_congr : ∀ w : 𝓞 (eulerFullField p T),
      (1 - w * (zqO * zSO)) - (1 - w * zSO) ∈ QL := by
    intro w
    have h1 : (1 - w * (zqO * zSO)) - (1 - w * zSO) = -(w * zSO) * (zqO - 1) := by ring
    rw [h1]; exact QL.mul_mem_left _ hzq_sub_mem
  have hnum_congr : numT - numS ∈ QL := by
    have h1 : numT - numS =
        ((1 - zpO ^ (a : ZMod p).val * (zqO * zSO)) - (1 - zpO ^ (a : ZMod p).val * zSO)) *
          (1 - zpiO ^ (a : ZMod p).val * (zqO * zSO)) +
        (1 - zpO ^ (a : ZMod p).val * zSO) *
          ((1 - zpiO ^ (a : ZMod p).val * (zqO * zSO)) - (1 - zpiO ^ (a : ZMod p).val * zSO)) := by
      ring
    rw [h1]
    exact QL.add_mem (QL.mul_mem_right _ (hfactor_congr _)) (QL.mul_mem_left _ (hfactor_congr _))
  have hden_congr : denT - denS ∈ QL := by
    have h1 : denT - denS =
        ((1 - zpO * (zqO * zSO)) - (1 - zpO * zSO)) * (1 - zpiO * (zqO * zSO)) +
        (1 - zpO * zSO) * ((1 - zpiO * (zqO * zSO)) - (1 - zpiO * zSO)) := by ring
    rw [h1]
    exact QL.add_mem (QL.mul_mem_right _ (hfactor_congr _)) (QL.mul_mem_left _ (hfactor_congr _))
  have hdenT_not_mem : denT ∉ QL := by
    have hnotpp : ∀ {r : ℕ}, r.Prime → ∀ k : ℕ, r ^ k ≠ p * eulerCond T :=
      mul_eulerCond_not_prime_pow hT ⟨q, Finset.mem_insert_self q S⟩
    have hposT : 0 < p * eulerCond T := mul_pos hp.out.pos (eulerCond_pos hT)
    have hprim1 : IsPrimitiveRoot (zpO * (zqO * zSO)) (p * eulerCond T) := by
      have hC := isPrimitiveRoot_zeta_mul_zetaProd hT
      rw [zetaProd_insert hqS] at hC
      exact isPrimitiveRoot_ringOfIntegers_of_complex (η := zpO * (zqO * zSO)) hC
    have hprim2 : IsPrimitiveRoot (zpiO * (zqO * zSO)) (p * eulerCond T) := by
      have hC := isPrimitiveRoot_mul_of_coprime
        (isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv (isPrimitiveRoot_zetaProd hT)
        (coprime_p_eulerCond hT)
      rw [zetaProd_insert hqS] at hC
      exact isPrimitiveRoot_ringOfIntegers_of_complex (η := zpiO * (zqO * zSO)) hC
    have hu : IsUnit denT := (one_sub_prim_isUnit_of_not_prime_pow hposT hnotpp hprim1).mul
      (one_sub_prim_isUnit_of_not_prime_pow hposT hnotpp hprim2)
    intro hmem
    exact hQL_prime.ne_top (Ideal.eq_top_of_isUnit_mem QL hmem hu)
  have hdenS_not_mem : denS ∉ QL := by
    by_cases hSne : S.Nonempty
    · have hnotpp : ∀ {r : ℕ}, r.Prime → ∀ k : ℕ, r ^ k ≠ p * eulerCond S :=
        mul_eulerCond_not_prime_pow hS hSne
      have hposS : 0 < p * eulerCond S := mul_pos hp.out.pos (eulerCond_pos hS)
      have hprim1 : IsPrimitiveRoot (zpO * zSO) (p * eulerCond S) :=
        isPrimitiveRoot_ringOfIntegers_of_complex (η := zpO * zSO)
          (isPrimitiveRoot_zeta_mul_zetaProd hS)
      have hprim2 : IsPrimitiveRoot (zpiO * zSO) (p * eulerCond S) :=
        isPrimitiveRoot_ringOfIntegers_of_complex (η := zpiO * zSO)
          (isPrimitiveRoot_mul_of_coprime
            (isPrimitiveRoot_zetaComplex hp.out.ne_zero).inv (isPrimitiveRoot_zetaProd hS)
            (coprime_p_eulerCond hS))
      have hu : IsUnit denS := (one_sub_prim_isUnit_of_not_prime_pow hposS hnotpp hprim1).mul
        (one_sub_prim_isUnit_of_not_prime_pow hposS hnotpp hprim2)
      intro hmem
      exact hQL_prime.ne_top (Ideal.eq_top_of_isUnit_mem QL hmem hu)
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne
      intro hmem
      have hzSO1 : zSO = 1 := RingOfIntegers.coe_injective (Subtype.ext (by
        change zetaProd S = 1; rw [hSne, zetaProd_empty]))
      have hzp_sub : zpO - 1 ∈ QL := by
        dsimp only [denS] at hmem
        rw [hzSO1, mul_one, mul_one] at hmem
        rcases hQL_prime.mem_or_mem hmem with h1 | h2
        · have : zpO - 1 = -(1 - zpO) := by ring
          rw [this]; exact QL.neg_mem h1
        · have hmul : zpO * (1 - zpiO) = zpO - 1 := by
            have hinv : zpO * zpiO = 1 := RingOfIntegers.coe_injective (Subtype.ext (by
              change zetaComplex p * (zetaComplex p)⁻¹ = 1
              exact mul_inv_cancel₀
                ((isPrimitiveRoot_zetaComplex hp.out.ne_zero).ne_zero hp.out.ne_zero)))
            calc zpO * (1 - zpiO) = zpO - zpO * zpiO := by ring
              _ = zpO - 1 := by rw [hinv]
          rw [← hmul]; exact QL.mul_mem_left zpO h2
      have hzp_prim : IsPrimitiveRoot zpO p :=
        isPrimitiveRoot_ringOfIntegers_of_complex (η := zpO)
          (isPrimitiveRoot_zetaComplex hp.out.ne_zero)
      obtain ⟨u, hu⟩ := hzp_prim.associated_sub_one_pow_prime
      have hp_mem_QL : (p : 𝓞 (eulerFullField p T)) ∈ QL := by
        rw [← hu]
        exact QL.mul_mem_right _
          (QL.pow_mem_of_mem hzp_sub (p - 1) (Nat.sub_pos_of_lt hp.out.one_lt))
      have hp_mem_Q : (p : 𝓞 (eulerRealField p T)) ∈ Q := by
        have hp_mem_Q' : (p : 𝓞 (eulerRealInFull hT)) ∈ Q' := by
          rw [← hQL_over, Ideal.mem_comap]; simpa using hp_mem_QL
        rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hp_mem_Q'
        obtain ⟨y, hy, hy_eq⟩ := hp_mem_Q'
        have hy_p : y = p := eO.injective (by rw [map_natCast]; exact hy_eq)
        exact hy_p ▸ hy
      have hp_mem_span : (p : ℤ) ∈ Ideal.span {(q : ℤ)} := by
        rw [Q.over_def (Ideal.span {(q : ℤ)}), Ideal.under_def, Ideal.mem_comap]
        simpa using hp_mem_Q
      have hqdvd : q ∣ p := Int.natCast_dvd_natCast.mp (Ideal.mem_span_singleton.mp hp_mem_span)
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hqdvd)
  let aTL : 𝓞 (eulerFullField p T) :=
    algebraMap (𝓞 (eulerRealInFull hT)) (𝓞 (eulerFullField p T))
      (eO (eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p T)))
  let aSL : 𝓞 (eulerFullField p T) :=
    algebraMap (𝓞 (eulerRealInFull hT)) (𝓞 (eulerFullField p T))
      (eO (ι (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S))))
  have haTL_coe : ((aTL : eulerFullField p T) : ℂ) = eulerAlphaComplex p a T := by
    change ((eulerRealInFullEquiv hT
      ((eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p T)) : eulerRealField p T) :
        eulerFullField p T) : ℂ) = _
    rw [eulerRealInFullEquiv_coe, eulerAlphaUnit_coe]
  have haSL_coe : ((aSL : eulerFullField p T) : ℂ) = eulerAlphaComplex p a S := by
    change ((eulerRealInFullEquiv hT
      (IntermediateField.inclusion (eulerRealField_mono p (Finset.subset_insert q S))
        ((eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S)) : eulerRealField p S)) :
        eulerFullField p T) : ℂ) = _
    rw [eulerRealInFullEquiv_coe]
    exact eulerAlphaUnit_coe hp3 a hS
  let ψ : 𝓞 (eulerFullField p T) →+* ℂ :=
    (eulerFullField p T).val.toRingHom.comp
      (algebraMap (𝓞 (eulerFullField p T)) (eulerFullField p T))
  have hdenT_coe : ψ denT = eulerBetaComplex p T := by
    simp only [denT, eulerBetaComplex, map_mul, map_sub, map_one]
    rw [show zetaProd T = zetaComplex q * zetaProd S from zetaProd_insert hqS]; rfl
  have hdenS_coe : ψ denS = eulerBetaComplex p S := by
    simp only [denS, eulerBetaComplex, map_mul, map_sub, map_one]; rfl
  have hnumT_coe : ψ numT =
      (1 - (zetaComplex p) ^ (a : ZMod p).val * zetaProd T) *
        (1 - (zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd T) := by
    simp only [numT, map_mul, map_sub, map_one, map_pow]
    rw [show zetaProd T = zetaComplex q * zetaProd S from zetaProd_insert hqS]; rfl
  have hnumS_coe : ψ numS =
      (1 - (zetaComplex p) ^ (a : ZMod p).val * zetaProd S) *
        (1 - (zetaComplex p)⁻¹ ^ (a : ZMod p).val * zetaProd S) := by
    simp only [numS, map_mul, map_sub, map_one, map_pow]; rfl
  have hmulT : denT * aTL = numT := by
    apply RingOfIntegers.coe_injective; apply Subtype.ext
    change ψ (denT * aTL) = ψ numT
    rw [map_mul, hdenT_coe, hnumT_coe]
    change eulerBetaComplex p T * ((aTL : eulerFullField p T) : ℂ) = _
    rw [haTL_coe, eulerAlphaComplex, mul_div_cancel₀ _ (eulerBetaComplex_ne_zero hT)]
  have hmulS : denS * aSL = numS := by
    apply RingOfIntegers.coe_injective; apply Subtype.ext
    change ψ (denS * aSL) = ψ numS
    rw [map_mul, hdenS_coe, hnumS_coe]
    change eulerBetaComplex p S * ((aSL : eulerFullField p T) : ℂ) = _
    rw [haSL_coe, eulerAlphaComplex, mul_div_cancel₀ _ (eulerBetaComplex_ne_zero hS)]
  have hprod_mem : denT * denS * (aTL - aSL) ∈ QL := by
    have hident : denT * denS * (aTL - aSL) =
        denS * (numT - numS) - (denT - denS) * numS := by
      calc denT * denS * (aTL - aSL) = denS * (denT * aTL) - denT * (denS * aSL) := by ring
        _ = denS * numT - denT * numS := by rw [hmulT, hmulS]
        _ = denS * (numT - numS) - (denT - denS) * numS := by ring
    rw [hident]
    exact QL.sub_mem (QL.mul_mem_left _ hnum_congr) (QL.mul_mem_right _ hden_congr)
  have hdiff_mem : aTL - aSL ∈ QL := by
    rcases hQL_prime.mem_or_mem hprod_mem with hden | hdiff
    · rcases hQL_prime.mem_or_mem hden with h1 | h2
      · exact absurd h1 hdenT_not_mem
      · exact absurd h2 hdenS_not_mem
    · exact hdiff
  have hmemQ' : eO ((eulerAlphaUnit hp3 a hT : 𝓞 (eulerRealField p T)) -
      ι (eulerAlphaUnit hp3 a hS : 𝓞 (eulerRealField p S))) ∈ Q' := by
    rw [← hQL_over, Ideal.mem_comap, map_sub, map_sub]
    exact hdiff_mem
  rw [Ideal.mem_map_iff_of_surjective eO.toRingHom eO.surjective] at hmemQ'
  obtain ⟨y, hyQ, hy_eq⟩ := hmemQ'
  exact eO.injective hy_eq ▸ hyQ

/-! ### 7. Ramification Indices, Inertia, and Uniformizer `ζ_q - 1` -/

lemma ramificationIdx_eulerRealField_empty_of_ne {p q : ℕ} [hp : Fact p.Prime]
    (hq : q.Prime) (hqp : q ≠ p) (P : Ideal (𝓞 (eulerRealField p ∅))) [P.IsPrime]
    [P.LiesOver (Ideal.span {(q : ℤ)})] :
    P.ramificationIdx ℤ = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hS := IsDistinctPrimeSet.empty p
  have : NeZero (p * eulerCond ∅) := ⟨by rw [eulerCond_empty, mul_one]; exact hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p * eulerCond ∅} ℚ (eulerFullField p ∅) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p ∅) := numberField_eulerFullField hS
  have : NumberField (eulerRealField p ∅) := numberField_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerFullField p ∅) := isAbelianGalois_eulerFullField hS
  let e := eulerRealInFullEquiv hS
  let eO : 𝓞 (eulerRealField p ∅) ≃+* 𝓞 (eulerRealInFull hS) :=
    RingOfIntegers.mapRingEquiv e.toRingEquiv
  let P' : Ideal (𝓞 (eulerRealInFull hS)) := P.map eO.toRingHom
  have hP'_prime : P'.IsPrime := Ideal.map_isPrime_of_equiv eO
  obtain ⟨PL, -, hPL_prime, hPL_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P' (⊥ : Ideal (𝓞 (eulerFullField p ∅)))
      (comap_bot_le_of_inj P')
  have : PL.LiesOver P' := ⟨hPL_over.symm⟩
  have hP'_over_q : P'.LiesOver (Ideal.span {(q : ℤ)}) := liesOver_map_ringEquiv eO P q
  have : PL.LiesOver (Ideal.span {(q : ℤ)}) := Ideal.LiesOver.trans PL P' (Ideal.span {(q : ℤ)})
  have hPL_ram : PL.ramificationIdx ℤ = 1 := by
    have h1 := Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(q : ℤ)}) PL
      Gal(eulerFullField p ∅/ℚ)
    rw [← h1]
    have hnotdvd : ¬ q ∣ p * eulerCond ∅ := by
      rw [eulerCond_empty, mul_one]
      exact fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hdvd)
    have h2 := TauCeti.NumberField.ramificationIdxIn_eq_totient
      (K := eulerFullField p ∅) (n := p * eulerCond ∅) (p := q) (k := 0) (m := p * eulerCond ∅)
      (by simp) hnotdvd
    simpa using h2
  have htower := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (eulerRealInFull hS))
    (T := 𝓞 (eulerFullField p ∅)) (q := P') (r := PL)
  rw [hPL_ram] at htower
  have hP'_ram : P'.ramificationIdx ℤ = 1 := (mul_eq_one.mp htower.symm).1
  have hP_eq : P'.ramificationIdx ℤ = P.ramificationIdx ℤ :=
    ramificationIdx_map_ringEquiv eO P hq.ne_zero
  exact hP_eq.symm.trans hP'_ram

lemma card_quotient_eulerRealField_empty_of_dvd {p q : ℕ} [hp : Fact p.Prime]
    (hq : q.Prime) (hpq : p ∣ q - 1) (P : Ideal (𝓞 (eulerRealField p ∅))) [P.IsPrime]
    [P.LiesOver (Ideal.span {(q : ℤ)})] :
    Nat.card (𝓞 (eulerRealField p ∅) ⧸ P) = q := by
  have : Fact q.Prime := ⟨hq⟩
  have hqp : q ≠ p := by
    intro h
    rw [h] at hpq
    have h1 : p ∣ 1 := by
      have hsub : p - (p - 1) = 1 := by have := hp.out.two_le; omega
      rw [← hsub]; exact Nat.dvd_sub (dvd_refl p) hpq
    exact hp.out.not_dvd_one h1
  have hS := IsDistinctPrimeSet.empty p
  have : NeZero (p * eulerCond ∅) := ⟨by rw [eulerCond_empty, mul_one]; exact hp.out.ne_zero⟩
  have : IsCyclotomicExtension {p * eulerCond ∅} ℚ (eulerFullField p ∅) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p ∅) := numberField_eulerFullField hS
  have : NumberField (eulerRealField p ∅) := numberField_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerFullField p ∅) := isAbelianGalois_eulerFullField hS
  let e := eulerRealInFullEquiv hS
  let eO : 𝓞 (eulerRealField p ∅) ≃+* 𝓞 (eulerRealInFull hS) :=
    RingOfIntegers.mapRingEquiv e.toRingEquiv
  let P' : Ideal (𝓞 (eulerRealInFull hS)) := P.map eO.toRingHom
  have hP'_prime : P'.IsPrime := Ideal.map_isPrime_of_equiv eO
  obtain ⟨PL, -, hPL_prime, hPL_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral P' (⊥ : Ideal (𝓞 (eulerFullField p ∅)))
      (comap_bot_le_of_inj P')
  have : PL.LiesOver P' := ⟨hPL_over.symm⟩
  have hP'_over_q : P'.LiesOver (Ideal.span {(q : ℤ)}) := liesOver_map_ringEquiv eO P q
  have : PL.LiesOver (Ideal.span {(q : ℤ)}) := Ideal.LiesOver.trans PL P' (Ideal.span {(q : ℤ)})
  have hPL_in : PL.inertiaDeg ℤ = 1 := by
    have h1 := Ideal.inertiaDegIn_eq_inertiaDeg (Ideal.span {(q : ℤ)}) PL
      Gal(eulerFullField p ∅/ℚ)
    rw [← h1]
    have hnotdvd : ¬ q ∣ p * eulerCond ∅ := by
      rw [eulerCond_empty, mul_one]
      exact fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hdvd)
    have h2 := TauCeti.NumberField.inertiaDegIn_eq_orderOf
      (K := eulerFullField p ∅) (n := p * eulerCond ∅) (p := q) (k := 0) (m := p * eulerCond ∅)
      (by simp) hnotdvd
    rw [h2, eulerCond_empty, mul_one]
    have hq1 : (q : ZMod p) = 1 := by
      obtain ⟨k, hk⟩ := hpq
      have : q = 1 + p * k := by have := hq.one_lt; omega
      rw [this, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, Nat.cast_one]
    rw [hq1, orderOf_one]
  have hq_max : (Ideal.span {(q : ℤ)} : Ideal ℤ).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hq).irreducible
  have hcard_base : Nat.card (ℤ ⧸ Ideal.span {(q : ℤ)}) = q := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
      Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast]
  have hP_ne_bot : P ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(q : ℤ)})
      (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) P
  have hP'_ne_bot : P' ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(q : ℤ)})
      (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) P'
  have hPL_ne_bot : PL ≠ ⊥ :=
    Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(q : ℤ)})
      (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) PL
  have : P.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hP_ne_bot
  have : P'.IsMaximal := Ideal.IsPrime.isMaximal hP'_prime hP'_ne_bot
  have : PL.IsMaximal := Ideal.IsPrime.isMaximal hPL_prime hPL_ne_bot
  let _ : Field (ℤ ⧸ Ideal.span {(q : ℤ)}) := Ideal.Quotient.field (Ideal.span {(q : ℤ)})
  let _ : Field (𝓞 (eulerRealInFull hS) ⧸ P') := Ideal.Quotient.field P'
  let _ : Field (𝓞 (eulerFullField p ∅) ⧸ PL) := Ideal.Quotient.field PL
  have : Finite (𝓞 (eulerRealInFull hS) ⧸ P') := Ring.HasFiniteQuotients.finiteQuotient hP'_ne_bot
  have : Finite (𝓞 (eulerFullField p ∅) ⧸ PL) := Ring.HasFiniteQuotients.finiteQuotient hPL_ne_bot
  have : Finite (ℤ ⧸ Ideal.span {(q : ℤ)}) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_base]; exact hq.ne_zero)
  have hPL_card : Nat.card (𝓞 (eulerFullField p ∅) ⧸ PL) = q := by
    have hfin : Module.finrank (ℤ ⧸ Ideal.span {(q : ℤ)}) (𝓞 (eulerFullField p ∅) ⧸ PL) = 1 := by
      rw [← Ideal.inertiaDeg_eq_of_isMaximal (Ideal.span {(q : ℤ)}) PL, hPL_in]
    have hcard_pow := Module.natCard_eq_pow_finrank (K := ℤ ⧸ Ideal.span {(q : ℤ)})
      (V := 𝓞 (eulerFullField p ∅) ⧸ PL)
    rw [hcard_base, hfin, pow_one] at hcard_pow
    exact hcard_pow
  let f1 : 𝓞 (eulerRealInFull hS) ⧸ P' →+* 𝓞 (eulerFullField p ∅) ⧸ PL :=
    Ideal.Quotient.lift P' ((Ideal.Quotient.mk PL).comp (algebraMap _ _)) fun x hx ↦ by
      rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact (Ideal.mem_of_liesOver PL P' x).mp hx
  let f2 : ℤ ⧸ Ideal.span {(q : ℤ)} →+* 𝓞 (eulerRealInFull hS) ⧸ P' :=
    Ideal.Quotient.lift (Ideal.span {(q : ℤ)}) ((Ideal.Quotient.mk P').comp (algebraMap ℤ _))
      fun z hz ↦ by
        rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
        exact (Ideal.mem_of_liesOver P' (Ideal.span {(q : ℤ)}) z).mp hz
  have hle : Nat.card (𝓞 (eulerRealInFull hS) ⧸ P') ≤ Nat.card (𝓞 (eulerFullField p ∅) ⧸ PL) :=
    Nat.card_le_card_of_injective f1 f1.injective
  have hge : q ≤ Nat.card (𝓞 (eulerRealInFull hS) ⧸ P') := by
    rw [← hcard_base]
    exact Nat.card_le_card_of_injective f2 f2.injective
  have hP'_card : Nat.card (𝓞 (eulerRealInFull hS) ⧸ P') = q :=
    le_antisymm (hle.trans_eq hPL_card) hge
  have heq : 𝓞 (eulerRealField p ∅) ⧸ P ≃+* 𝓞 (eulerRealInFull hS) ⧸ P' :=
    Ideal.quotientEquiv P P' eO rfl
  rw [Nat.card_congr heq.toEquiv, hP'_card]

lemma ramificationIdx_eulerRealField_dvd_two_of_not_mem {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Finset ℕ} (hS : IsDistinctPrimeSet p S)
    (Q : Ideal (𝓞 (eulerRealField p S))) [Q.IsPrime] (hQ_bot : Q ≠ ⊥)
    (hQ_not_mem : ∀ ℓ ∈ S, (ℓ : 𝓞 (eulerRealField p S)) ∉ Q) :
    Q.ramificationIdx (𝓞 (eulerRealSub p (Finset.empty_subset S))) ∣ 2 := by
  have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
  have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
    isCyclotomicExtension_eulerFullField hS
  have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : NumberField (eulerRealField p ∅) := numberField_eulerRealField (IsDistinctPrimeSet.empty p)
  have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
  -- Find the unique rational prime `r` under `Q`.
  let qZ : Ideal ℤ := Q.under ℤ
  have hqZ_prime : qZ.IsPrime := inferInstance
  have hqZ_ne_bot : qZ ≠ ⊥ := Ideal.IsIntegral.under_ne_bot ℤ hQ_bot
  obtain ⟨r, hr_span, hr_prime⟩ : ∃ r : ℕ, qZ = Ideal.span {(r : ℤ)} ∧ r.Prime := by
    obtain ⟨g, hg⟩ := IsPrincipalIdealRing.principal qZ
    have hspan : qZ = Ideal.span {(g.natAbs : ℤ)} := by
      change qZ = Ideal.span {g} at hg
      rw [hg]
      exact Ideal.span_singleton_eq_span_singleton.mpr
        (by rw [Int.associated_iff_natAbs, Int.natAbs_natCast])
    refine ⟨g.natAbs, hspan, ?_⟩
    have hpi : Prime (g.natAbs : ℤ) := by
      rw [← Ideal.span_singleton_prime]
      · exact hspan ▸ hqZ_prime
      · intro hr0
        rw [hr0, Ideal.span_singleton_zero] at hspan
        exact hqZ_ne_bot hspan
    exact Nat.prime_iff_prime_int.mpr hpi
  have : Fact r.Prime := ⟨hr_prime⟩
  have : Q.LiesOver (Ideal.span {(r : ℤ)}) := ⟨hr_span.symm⟩
  have hrS : r ∉ S := fun hr_in ↦ hQ_not_mem r hr_in (by
    have h1 : (r : ℤ) ∈ Ideal.span {(r : ℤ)} := Ideal.subset_span rfl
    rw [Q.over_def (Ideal.span {(r : ℤ)}), Ideal.under_def, Ideal.mem_comap] at h1
    simpa using h1)
  let e := eulerRealInFullEquiv hS
  let eO : 𝓞 (eulerRealField p S) ≃+* 𝓞 (eulerRealInFull hS) :=
    RingOfIntegers.mapRingEquiv e.toRingEquiv
  let Q' : Ideal (𝓞 (eulerRealInFull hS)) := Q.map eO.toRingHom
  have hQ'_prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv eO
  obtain ⟨QL, -, hQL_prime, hQL_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal (𝓞 (eulerFullField p S)))
      (comap_bot_le_of_inj Q')
  have : QL.LiesOver Q' := ⟨hQL_over.symm⟩
  have hQ'_over_r : Q'.LiesOver (Ideal.span {(r : ℤ)}) := liesOver_map_ringEquiv eO Q r
  have : QL.LiesOver (Ideal.span {(r : ℤ)}) := Ideal.LiesOver.trans QL Q' (Ideal.span {(r : ℤ)})
  let K0 := eulerRealSub p (Finset.empty_subset S)
  let P0 : Ideal (𝓞 K0) := Q.under (𝓞 K0)
  have : Q.LiesOver P0 := Ideal.over_under Q
  have htower_Q : Q.ramificationIdx ℤ = P0.ramificationIdx ℤ * Q.ramificationIdx (𝓞 K0) :=
    Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K0) (T := 𝓞 (eulerRealField p S))
      (q := P0) (r := Q)
  have htower_L : QL.ramificationIdx ℤ =
      Q'.ramificationIdx ℤ * QL.ramificationIdx (𝓞 (eulerRealInFull hS)) :=
    Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (eulerRealInFull hS))
      (T := 𝓞 (eulerFullField p S)) (q := Q') (r := QL)
  have hQ_eq_Q' : Q'.ramificationIdx ℤ = Q.ramificationIdx ℤ :=
    ramificationIdx_map_ringEquiv eO Q hr_prime.ne_zero
  by_cases hrp : r = p
  · subst r
    have hQL_ram : QL.ramificationIdx ℤ = p - 1 := by
      have h1 := Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) QL
        Gal(eulerFullField p S/ℚ)
      rw [← h1]
      have h2 := TauCeti.NumberField.ramificationIdxIn_eq_totient
        (K := eulerFullField p S) (n := p * eulerCond S) (p := p) (k := 1) (m := eulerCond S)
        (by rw [pow_one]) (hp.out.coprime_iff_not_dvd.mp (coprime_p_eulerCond hS))
      simpa [Nat.totient_prime hp.out] using h2
    -- In `K_∅`, `p` has ramification index `(p - 1) / 2`.
    have hP0_ram : P0.ramificationIdx ℤ = (p - 1) / 2 := by
      have h0 := IsDistinctPrimeSet.empty p
      let e0 := (eulerRealSubEquiv p (Finset.empty_subset S)).symm.trans (eulerRealInFullEquiv h0)
      let e0O : 𝓞 K0 ≃+* 𝓞 (eulerRealInFull h0) := RingOfIntegers.mapRingEquiv e0.toRingEquiv
      let P0' : Ideal (𝓞 (eulerRealInFull h0)) := P0.map e0O.toRingHom
      have hP0'_prime : P0'.IsPrime := Ideal.map_isPrime_of_equiv e0O
      have : NumberField (eulerFullField p ∅) := numberField_eulerFullField h0
      have : IsAbelianGalois ℚ (eulerFullField p ∅) := isAbelianGalois_eulerFullField h0
      have : IsAbelianGalois ℚ (eulerRealField p ∅) := isAbelianGalois_eulerRealField h0
      have : IsGalois ℚ (eulerRealInFull h0) := IsGalois.of_algEquiv (eulerRealInFullEquiv h0)
      have : IsGalois (eulerRealInFull h0) (eulerFullField p ∅) :=
        IsGalois.tower_top_of_isGalois ℚ (eulerRealInFull h0) (eulerFullField p ∅)
      obtain ⟨PL0, -, hPL0_prime, hPL0_over⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral P0' (⊥ : Ideal (𝓞 (eulerFullField p ∅)))
          (comap_bot_le_of_inj P0')
      have : PL0.LiesOver P0' := ⟨hPL0_over.symm⟩
      have hP0_over_p : P0.LiesOver (Ideal.span {(p : ℤ)}) :=
        Ideal.LiesOver.tower_bot Q P0 (Ideal.span {(p : ℤ)})
      have hP0'_over_p : P0'.LiesOver (Ideal.span {(p : ℤ)}) := liesOver_map_ringEquiv e0O P0 p
      have : PL0.LiesOver (Ideal.span {(p : ℤ)}) :=
        Ideal.LiesOver.trans PL0 P0' (Ideal.span {(p : ℤ)})
      have hPL0_ram : PL0.ramificationIdx ℤ = p - 1 := by
        have : NeZero (p * eulerCond ∅) := ⟨by rw [eulerCond_empty, mul_one]; exact hp.out.ne_zero⟩
        have : IsCyclotomicExtension {p * eulerCond ∅} ℚ (eulerFullField p ∅) :=
          isCyclotomicExtension_eulerFullField h0
        have h1 := Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) PL0
          Gal(eulerFullField p ∅/ℚ)
        rw [← h1]
        have h2 := TauCeti.NumberField.ramificationIdxIn_eq_totient
          (K := eulerFullField p ∅) (n := p * eulerCond ∅) (p := p) (k := 1) (m := eulerCond ∅)
          (by rw [pow_one]) (by rw [eulerCond_empty]; exact hp.out.not_dvd_one)
        simpa [Nat.totient_prime hp.out] using h2
      have htow0 := Ideal.ramificationIdx_tower (R := ℤ)
        (S := 𝓞 (eulerRealInFull h0)) (T := 𝓞 (eulerFullField p ∅)) (q := P0') (r := PL0)
      have hP0'_ne_bot : P0' ≠ ⊥ :=
        Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(p : ℤ)})
          (by simpa [Ideal.span_singleton_eq_bot] using hp.out.ne_zero) P0'
      have hp_max : (Ideal.span {(p : ℤ)} : Ideal ℤ).IsMaximal :=
        PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp.out).irreducible
      have hP0'_max : P0'.IsMaximal := Ideal.IsPrime.isMaximal hP0'_prime hP0'_ne_bot
      have hcard_p : Nat.card (ℤ ⧸ Ideal.span {(p : ℤ)}) = p := by
        rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply, Ideal.absNorm_span_singleton,
          Algebra.norm_self, MonoidHom.id_apply, Int.natAbs_natCast]
      have : Finite (ℤ ⧸ Ideal.span {(p : ℤ)}) :=
        Nat.finite_of_card_ne_zero (by rw [hcard_p]; exact hp.out.ne_zero)
      have : Finite (𝓞 (eulerRealInFull h0) ⧸ P0') :=
        Ring.HasFiniteQuotients.finiteQuotient hP0'_ne_bot
      have hle1 : P0'.ramificationIdx ℤ ≤ (p - 1) / 2 := by
        rw [← Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(p : ℤ)}) P0'
            Gal(eulerRealInFull h0/ℚ),
          ← Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(eulerRealInFull h0/ℚ))
            (Ideal.span {(p : ℤ)}) P0']
        refine (Subgroup.card_le_card_group _).trans_eq ?_
        rw [IsGalois.card_aut_eq_finrank,
          ← (eulerRealInFullEquiv h0).toLinearEquiv.finrank_eq,
          finrank_eulerRealField hp3 h0, eulerCond_empty, Nat.totient_one, mul_one]
      have hle2 : PL0.ramificationIdx (𝓞 (eulerRealInFull h0)) ≤ 2 := by
        rw [← Ideal.ramificationIdxIn_eq_ramificationIdx P0' PL0
            Gal(eulerFullField p ∅/eulerRealInFull h0),
          ← Ideal.card_inertia_eq_ramificationIdxIn
            (G := Gal(eulerFullField p ∅/eulerRealInFull h0)) P0' PL0]
        refine (Subgroup.card_le_card_group _).trans_eq ?_
        rw [IsGalois.card_aut_eq_finrank, finrank_eulerFullField_over_eulerRealInFull hp3 h0]
      have heven : ((p - 1) / 2) * 2 = p - 1 := by
        rcases hp.out.odd_of_ne_two (by omega) with ⟨m, hm⟩; omega
      have hP0'_ram : P0'.ramificationIdx ℤ = (p - 1) / 2 := by
        rw [hPL0_ram] at htow0
        nlinarith [hle1, hle2, heven]
      exact (ramificationIdx_map_ringEquiv e0O P0 hp.out.ne_zero).symm.trans hP0'_ram
    rw [hQL_ram, hQ_eq_Q', htower_Q, hP0_ram] at htower_L
    have heven : (p - 1) / 2 * 2 = p - 1 := by
      rcases hp.out.odd_of_ne_two (by omega) with ⟨m, hm⟩; omega
    have hpos : 0 < (p - 1) / 2 := by omega
    have hmul2 : Q.ramificationIdx (𝓞 K0) * QL.ramificationIdx (𝓞 (eulerRealInFull hS)) = 2 := by
      apply Nat.eq_of_mul_eq_mul_left hpos
      rw [heven, ← mul_assoc, ← htower_L]
    exact ⟨QL.ramificationIdx (𝓞 (eulerRealInFull hS)), hmul2.symm⟩
  · have hQL_ram : QL.ramificationIdx ℤ = 1 := by
      have h1 := Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(r : ℤ)}) QL
        Gal(eulerFullField p S/ℚ)
      rw [← h1]
      have hnotdvd : ¬ r ∣ p * eulerCond S := by
        intro hdvd
        rcases hr_prime.dvd_mul.mp hdvd with hp' | hS'
        · exact hrp ((Nat.prime_dvd_prime_iff_eq hr_prime hp.out).mp hp')
        · exact not_dvd_eulerCond_of_not_mem hr_prime hS hrS hS'
      have h2 := TauCeti.NumberField.ramificationIdxIn_eq_totient
        (K := eulerFullField p S) (n := p * eulerCond S) (p := r) (k := 0) (m := p * eulerCond S)
        (by simp) hnotdvd
      simpa using h2
    rw [hQL_ram, hQ_eq_Q', htower_Q] at htower_L
    have h1 : Q.ramificationIdx (𝓞 K0) = 1 :=
      (mul_eq_one.mp (mul_eq_one.mp htower_L.symm).1).2
    rw [h1]; exact one_dvd 2

lemma ramification_and_uniformizer_at_q {p q : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {S : Finset ℕ} (hq : q.Prime) (hqp : q ≠ p) (hqS : q ∉ S) (hS : IsDistinctPrimeSet p S)
    (Q : Ideal (𝓞 (eulerRealField p (insert q S)))) [Q.IsPrime]
    [Q.LiesOver (Ideal.span {(q : ℤ)})] :
    let hT := hS.insert hq hqp
    let : NumberField (eulerRealField p (insert q S)) := numberField_eulerRealField hT
    let KS := eulerRealSub p (Finset.subset_insert q S)
    let K0 := eulerRealSub p (Finset.empty_subset (insert q S))
    Q.ramificationIdx ℤ = q - 1 ∧
    Q.ramificationIdx (𝓞 KS) = q - 1 ∧
    Q.ramificationIdx (𝓞 K0) = q - 1 ∧
    (∀ (c : (ZMod q)ˣ) (x : 𝓞 (eulerRealField p (insert q S))),
      eulerGalInsert hq hqp hqS hS c • x - x ∈ Q) ∧
    (∃ zqO : 𝓞 (eulerRealField p (insert q S)),
      ((zqO : eulerRealField p (insert q S)) : ℂ) = zetaComplex q ∧
      ∀ (hQ_bot : Q ≠ ⊥),
        (⟨Q, inferInstance, hQ_bot⟩ :
          HeightOneSpectrum (𝓞 (eulerRealField p (insert q S)))).intValuation
          (zqO - 1) = Multiplicative.ofAdd (-1 : ℤ)) := by
  intro hT _ KS K0
  have : Fact q.Prime := ⟨hq⟩
  let T := insert q S
  have : NeZero (p * eulerCond T) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hT)⟩
  have : IsCyclotomicExtension {p * eulerCond T} ℚ (eulerFullField p T) :=
    isCyclotomicExtension_eulerFullField hT
  have : NumberField (eulerFullField p T) := numberField_eulerFullField hT
  have : NumberField (eulerRealField p S) := numberField_eulerRealField hS
  have : IsAbelianGalois ℚ (eulerFullField p T) := isAbelianGalois_eulerFullField hT
  have : IsAbelianGalois ℚ (eulerRealField p T) := isAbelianGalois_eulerRealField hT
  have hQ_bot : Q ≠ ⊥ := Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(q : ℤ)})
    (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) Q
  -- Step 1: `zqO ∈ 𝓞 (eulerRealField p T)` with `v_Q(q) = v_Q(zqO - 1)^(q - 1)`.
  let zqO : 𝓞 (eulerRealField p T) :=
    ⟨⟨zetaComplex q, zetaComplex_mem_eulerRealField p (Finset.mem_insert_self q S)⟩,
      IsIntegral.of_pow hq.pos (by
        rw [show (⟨zetaComplex q, _⟩ : eulerRealField p T) ^ q = 1 from
          Subtype.ext (isPrimitiveRoot_zetaComplex hq.ne_zero).pow_eq_one]
        exact isIntegral_one)⟩
  have hzq_prim : IsPrimitiveRoot zqO q :=
    isPrimitiveRoot_ringOfIntegers_of_complex (η := zqO) (isPrimitiveRoot_zetaComplex hq.ne_zero)
  let w : HeightOneSpectrum (𝓞 (eulerRealField p T)) := ⟨Q, inferInstance, hQ_bot⟩
  have hv_eq :=
    hzq_prim.valuation_natCast_eq_valuation_sub_one_pow w.intValuation w.intValuation_le_one
  -- Step 2: `QL.ramificationIdx ℤ = q - 1` upstairs in `eulerFullField p T`.
  let e := eulerRealInFullEquiv hT
  let eO : 𝓞 (eulerRealField p T) ≃+* 𝓞 (eulerRealInFull hT) :=
    RingOfIntegers.mapRingEquiv e.toRingEquiv
  let Q' : Ideal (𝓞 (eulerRealInFull hT)) := Q.map eO.toRingHom
  have hQ'_prime : Q'.IsPrime := Ideal.map_isPrime_of_equiv eO
  obtain ⟨QL, -, hQL_prime, hQL_over⟩ :=
    Ideal.exists_ideal_over_prime_of_isIntegral Q' (⊥ : Ideal (𝓞 (eulerFullField p T)))
      (comap_bot_le_of_inj Q')
  have : QL.LiesOver Q' := ⟨hQL_over.symm⟩
  have hQ'_over_q : Q'.LiesOver (Ideal.span {(q : ℤ)}) := liesOver_map_ringEquiv eO Q q
  have : QL.LiesOver (Ideal.span {(q : ℤ)}) := Ideal.LiesOver.trans QL Q' (Ideal.span {(q : ℤ)})
  have hQL_ram : QL.ramificationIdx ℤ = q - 1 := by
    have h1 := Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(q : ℤ)}) QL
      Gal(eulerFullField p T/ℚ)
    rw [← h1]
    have hsplit : p * eulerCond T = q ^ 1 * (p * eulerCond S) := by
      rw [pow_one, eulerCond_insert hqS]; ring
    have hnotdvd : ¬ q ∣ p * eulerCond S := by
      intro hdvd
      rcases hq.dvd_mul.mp hdvd with hp' | hS'
      · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hp')
      · exact not_dvd_eulerCond_of_not_mem hq hS hqS hS'
    have h2 := TauCeti.NumberField.ramificationIdxIn_eq_totient
      (K := eulerFullField p T) (n := p * eulerCond T) (p := q) (k := 1) (m := p * eulerCond S)
      hsplit hnotdvd
    simpa [Nat.totient_prime hq] using h2
  have hQ_le : Q.ramificationIdx ℤ ≤ q - 1 := by
    have htow := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (eulerRealInFull hT))
      (T := 𝓞 (eulerFullField p T)) (q := Q') (r := QL)
    have hQ_eq : Q'.ramificationIdx ℤ = Q.ramificationIdx ℤ :=
      ramificationIdx_map_ringEquiv eO Q hq.ne_zero
    rw [hQL_ram, hQ_eq] at htow
    exact Nat.le_of_dvd (Nat.sub_pos_of_lt hq.one_lt) ⟨_, htow⟩
  -- Step 3: From `v_Q(q) = v_Q(zqO - 1)^(q - 1)` and `v_Q(q) = exp(-e(Q/q))`,
  -- deduce `e = q - 1` and `v_Q(zqO - 1) = exp(-1)`.
  have hzq_sub_ne0 : zqO - 1 ≠ 0 := sub_ne_zero.mpr (hzq_prim.ne_one hq.one_lt)
  have hq_ne0 : (q : 𝓞 (eulerRealField p T)) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hzq_sub_mem : zqO - 1 ∈ Q := by
    obtain ⟨u, hu⟩ := hzq_prim.associated_sub_one_pow_prime
    have hq_mem : (q : 𝓞 (eulerRealField p T)) ∈ Q := by
      have h1 : (q : ℤ) ∈ Ideal.span {(q : ℤ)} := Ideal.subset_span rfl
      rw [Q.over_def (Ideal.span {(q : ℤ)}), Ideal.under_def, Ideal.mem_comap] at h1
      simpa using h1
    have hpow : (zqO - 1) ^ (q - 1) ∈ Q := by
      have h1 : (zqO - 1) ^ (q - 1) =
          (q : 𝓞 (eulerRealField p T)) * (u⁻¹ : (𝓞 (eulerRealField p T))ˣ) := by
        rw [← hu, mul_assoc, Units.mul_inv, mul_one]
      rw [h1]; exact Q.mul_mem_right _ hq_mem
    exact (inferInstance : Q.IsPrime).mem_of_pow_mem (q - 1) hpow
  have hv_q : w.intValuation (q : 𝓞 (eulerRealField p T)) =
      WithZero.exp (-(Q.ramificationIdx ℤ : ℤ)) := by
    rw [w.intValuation_eq_exp_neg_multiplicity hq_ne0]
    have hmap : Ideal.map (algebraMap ℤ (𝓞 (eulerRealField p T))) (Ideal.span {(q : ℤ)}) =
        Ideal.span {(q : 𝓞 (eulerRealField p T))} := by simp [Ideal.map_span]
    rw [← hmap, Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(q : ℤ)}) Q
      (by rw [hmap]; simpa [Ideal.span_singleton_eq_bot] using hq_ne0)]
  let k : ℕ := multiplicity Q (Ideal.span {zqO - 1})
  have hv_z : w.intValuation (zqO - 1) = WithZero.exp (-(k : ℤ)) :=
    w.intValuation_eq_exp_neg_multiplicity hzq_sub_ne0
  have hk_pos : 1 ≤ k := by
    by_contra h0
    have hk0 : k = 0 := by omega
    have hv1 : w.intValuation (zqO - 1) = 1 := by rw [hv_z, hk0]; simp
    exact absurd ((w.intValuation_lt_one_iff_mem (zqO - 1)).mpr hzq_sub_mem)
      (by rw [hv1]; exact lt_irrefl 1)
  have hmul_eq : Q.ramificationIdx ℤ = (q - 1) * k := by
    rw [hv_q, hv_z] at hv_eq
    have hpow : (WithZero.exp (-(k : ℤ)) : WithZero (Multiplicative ℤ)) ^ (q - 1) =
        WithZero.exp (((q - 1 : ℕ) : ℤ) * (-(k : ℤ))) := by
      rw [← WithZero.exp_nsmul, Int.nsmul_eq_mul]
    rw [hpow, WithZero.exp_inj] at hv_eq
    have hZ : (Q.ramificationIdx ℤ : ℤ) = ((q - 1 : ℕ) : ℤ) * (k : ℤ) := by linarith
    exact_mod_cast hZ
  have hQ_ram : Q.ramificationIdx ℤ = q - 1 := by nlinarith [hQ_le, hk_pos, hmul_eq]
  have hk1 : k = 1 := by
    have hpos : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
    nlinarith [hQ_ram, hmul_eq]
  -- Step 4: Relative ramification over `KS` and `K0`.
  let PS : Ideal (𝓞 KS) := Q.under (𝓞 KS)
  have : Q.LiesOver PS := Ideal.over_under Q
  have : PS.LiesOver (Ideal.span {(q : ℤ)}) :=
    Ideal.LiesOver.tower_bot Q PS (Ideal.span {(q : ℤ)})
  have hKS_ram : Q.ramificationIdx (𝓞 KS) = q - 1 := by
    have htow := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 KS)
      (T := 𝓞 (eulerRealField p T)) (q := PS) (r := Q)
    have hPS_ram : PS.ramificationIdx ℤ = 1 := by
      let eS :=
        (eulerRealSubEquiv p (Finset.subset_insert q S)).symm.trans (eulerRealInFullEquiv hS)
      let eSO : 𝓞 KS ≃+* 𝓞 (eulerRealInFull hS) :=
        RingOfIntegers.mapRingEquiv eS.toRingEquiv
      let PS' : Ideal (𝓞 (eulerRealInFull hS)) := PS.map eSO.toRingHom
      have hPS'_prime : PS'.IsPrime := Ideal.map_isPrime_of_equiv eSO
      have : NumberField (eulerFullField p S) := numberField_eulerFullField hS
      have : IsAbelianGalois ℚ (eulerFullField p S) := isAbelianGalois_eulerFullField hS
      obtain ⟨PLS, -, hPLS_prime, hPLS_over⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral PS' (⊥ : Ideal (𝓞 (eulerFullField p S)))
          (comap_bot_le_of_inj PS')
      have : PLS.LiesOver PS' := ⟨hPLS_over.symm⟩
      have hPS'_over_q : PS'.LiesOver (Ideal.span {(q : ℤ)}) := liesOver_map_ringEquiv eSO PS q
      have : PLS.LiesOver (Ideal.span {(q : ℤ)}) :=
        Ideal.LiesOver.trans PLS PS' (Ideal.span {(q : ℤ)})
      have hPLS_ram : PLS.ramificationIdx ℤ = 1 := by
        have : NeZero (p * eulerCond S) := ⟨mul_ne_zero hp.out.ne_zero (eulerCond_ne_zero hS)⟩
        have : IsCyclotomicExtension {p * eulerCond S} ℚ (eulerFullField p S) :=
          isCyclotomicExtension_eulerFullField hS
        have h1 := Ideal.ramificationIdxIn_eq_ramificationIdx (Ideal.span {(q : ℤ)}) PLS
          Gal(eulerFullField p S/ℚ)
        rw [← h1]
        have hnotdvd : ¬ q ∣ p * eulerCond S := by
          intro hdvd
          rcases hq.dvd_mul.mp hdvd with hp' | hS'
          · exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp.out).mp hp')
          · exact not_dvd_eulerCond_of_not_mem hq hS hqS hS'
        have h2 := TauCeti.NumberField.ramificationIdxIn_eq_totient
          (K := eulerFullField p S) (n := p * eulerCond S) (p := q) (k := 0) (m := p * eulerCond S)
          (by simp) hnotdvd
        simpa using h2
      have htowS := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 (eulerRealInFull hS))
        (T := 𝓞 (eulerFullField p S)) (q := PS') (r := PLS)
      rw [hPLS_ram] at htowS
      have hPS'_ram : PS'.ramificationIdx ℤ = 1 := (mul_eq_one.mp htowS.symm).1
      exact (ramificationIdx_map_ringEquiv eSO PS hq.ne_zero).symm.trans hPS'_ram
    rw [hQ_ram, hPS_ram, one_mul] at htow
    exact htow.symm
  have hK0_ram : Q.ramificationIdx (𝓞 K0) = q - 1 := by
    let P0 : Ideal (𝓞 K0) := Q.under (𝓞 K0)
    have : Q.LiesOver P0 := Ideal.over_under Q
    have : P0.LiesOver (Ideal.span {(q : ℤ)}) :=
      Ideal.LiesOver.tower_bot Q P0 (Ideal.span {(q : ℤ)})
    have htow := Ideal.ramificationIdx_tower (R := ℤ) (S := 𝓞 K0)
      (T := 𝓞 (eulerRealField p T)) (q := P0) (r := Q)
    have hP0_ram : P0.ramificationIdx ℤ = 1 := by
      let e0 := eulerRealSubEquiv p (Finset.empty_subset T)
      let e0O : 𝓞 (eulerRealField p ∅) ≃+* 𝓞 K0 :=
        RingOfIntegers.mapRingEquiv e0.toRingEquiv
      let P0' : Ideal (𝓞 (eulerRealField p ∅)) := P0.comap e0O.toRingHom
      have : P0'.IsPrime := Ideal.comap_isPrime e0O.toRingHom P0
      have : P0'.LiesOver (Ideal.span {(q : ℤ)}) := by
        constructor; rw [Ideal.under_def]
        have h1 : P0.under ℤ = Ideal.span {(q : ℤ)} :=
          (P0.over_def (Ideal.span {(q : ℤ)})).symm
        ext z; simp only [Ideal.mem_comap, ← h1, Ideal.under_def, P0']
        rw [show e0O.toRingHom (algebraMap ℤ _ z) = algebraMap ℤ _ z from map_intCast e0O z]
      have : NumberField (eulerRealField p ∅) :=
        numberField_eulerRealField (IsDistinctPrimeSet.empty p)
      have h1 := ramificationIdx_eulerRealField_empty_of_ne hq hqp P0'
      exact (ramificationIdx_comap_ringEquiv e0O P0 hq.ne_zero).symm.trans h1
    rw [hQ_ram, hP0_ram, one_mul] at htow
    exact htow.symm
  -- Step 5: Total ramification over `KS` implies `inertia = ⊤`.
  have hinertia : ∀ (c : (ZMod q)ˣ) (x : 𝓞 (eulerRealField p T)),
      eulerGalInsert hq hqp hqS hS c • x - x ∈ Q := by
    have : IsGalois KS (eulerRealField p T) := IsGalois.tower_top_of_isGalois ℚ KS _
    have hPS_ne_bot : PS ≠ ⊥ :=
      Ideal.ne_bot_of_liesOver_of_ne_bot (p := Ideal.span {(q : ℤ)})
        (by simpa [Ideal.span_singleton_eq_bot] using hq.ne_zero) PS
    have : PS.IsMaximal := Ideal.IsPrime.isMaximal inferInstance hPS_ne_bot
    have : Finite (𝓞 KS ⧸ PS) := Ring.HasFiniteQuotients.finiteQuotient hPS_ne_bot
    have hcard_in : Nat.card (Q.inertia Gal(eulerRealField p T/KS)) = q - 1 := by
      rw [Ideal.card_inertia_eq_ramificationIdxIn (G := Gal(eulerRealField p T/KS)) PS Q,
        Ideal.ramificationIdxIn_eq_ramificationIdx PS Q Gal(eulerRealField p T/KS), hKS_ram]
    have hcard_gal : Nat.card Gal(eulerRealField p T/KS) = q - 1 := by
      have : NeZero q := ⟨hq.ne_zero⟩
      rw [← Nat.card_congr (eulerGalInsertEquiv hp3 hq hqp hqS hS).toEquiv,
        Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hq]
    have htop : Q.inertia Gal(eulerRealField p T/KS) = ⊤ :=
      Subgroup.eq_top_of_card_eq _ (hcard_in.trans hcard_gal.symm)
    intro c x
    let g : Gal(eulerRealField p T/KS) := eulerGalInsertEquiv hp3 hq hqp hqS hS c
    have hg : g ∈ Q.inertia Gal(eulerRealField p T/KS) := htop ▸ Subgroup.mem_top g
    have hgx : g • x = eulerGalInsert hq hqp hqS hS c • x :=
      RingOfIntegers.coe_injective (eulerGalInsertEquiv_apply hp3 hq hqp hqS hS c x)
    rw [← hgx]
    exact (Ideal.mem_inertia.mp hg) x
  refine ⟨hQ_ram, hKS_ram, hK0_ram, hinertia, zqO, rfl, fun hQ_bot' ↦ ?_⟩
  change w.intValuation (zqO - 1) = WithZero.exp (-1 : ℤ)
  rw [hv_z, hk1]; rfl

end Iwasawa
