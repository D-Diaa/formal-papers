module

public import Mathlib.Algebra.Module.Torsion.Free
public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.RingTheory.TensorProduct.Basic
public import PaperLib.NumberTheory.GaloisRepresentation.ModularNewform.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Coleman–Edixhoven Core: Degenerate Hecke Recurrence & Divided-Power Primitives

Arithmetic and formal-power-series core of Coleman–Edixhoven's (1998) weight-two Frobenius
semisimplicity obstruction:
1. Degenerate prime-power Hecke recurrence (`a_{ℓ^n}(f) = (n + 1) α^n`, `[K_f : ℚ] ≥ 2` even) and
   unbounded `ℓ`-denominators `(K₀ s) / ℓ^{s(m-1)/2}` of formal `q`-integrals along `s = 4 φ(M)`.
2. Divided-power formal primitive integrality (`1 + v_ℓ(k) ≤ k` for all primes `ℓ ≥ 2` including
   `ℓ = 2`, implying `I_g(U + ℓ V) - I_g(U) ∈ ℓ R⟦X⟧`).

## References
* R. F. Coleman and B. Edixhoven, Math. Ann. **310** (1998), 119–127.
* F. Diamond and J. Shurman, *A First Course in Modular Forms*, GTM **228**, Springer (2005).
-/

public section

open TauCeti CongruenceSubgroup HeckeRing.GL2 IsDedekindDomain
open Matrix.SpecialLinearGroup PowerSeries UpperHalfPlane
open scoped BigOperators IntermediateField MatrixGroups ModularForm NumberField TensorProduct

namespace PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity

/-! ### 1. Degenerate Prime-Power Hecke Recurrence & Unbounded Formal-Integral `ℓ`-Valuation -/

section DegenerateHeckeRecurrence

/-- Half of `a_ℓ(f)` in `TauCeti.CoefficientField f` for a weight-`2` cuspidal newform `f`. -/
@[expose]
noncomputable def halfHeckeEigenvalue {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) :
    TauCeti.CoefficientField f :=
  (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) ℓ : TauCeti.CoefficientField f) / 2

@[simp]
theorem coe_halfHeckeEigenvalue {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) (ℓ : ℕ) :
    ((halfHeckeEigenvalue f ℓ : TauCeti.CoefficientField f) : ℂ) =
      (qExpansion 1 f.toCuspForm).coeff ℓ / 2 := by
  simp [halfHeckeEigenvalue, IntermediateField.coe_div]; rfl

/-- Formal `q`-integral coefficient `c_I(n) = a_n(f) / n` in `TauCeti.CoefficientField f`. -/
@[expose]
noncomputable def newformFormalIntegralCoeff {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    (n : ℕ) : TauCeti.CoefficientField f :=
  if n = 0 then 0
  else (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) n : TauCeti.CoefficientField f) /
    (n : TauCeti.CoefficientField f)

@[simp]
theorem coe_newformFormalIntegralCoeff {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) (n : ℕ) :
    ((newformFormalIntegralCoeff f n : TauCeti.CoefficientField f) : ℂ) =
      (qExpansion 1 f.toCuspForm).coeff n / (n : ℂ) := by
  by_cases hn : n = 0 <;> simp [newformFormalIntegralCoeff, hn, IntermediateField.coe_div]

theorem newformFormalIntegralCoeff_of_pos {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2)
    {n : ℕ} (hn : 1 ≤ n) :
    newformFormalIntegralCoeff f n =
      (Matrix.GeneralLinearGroup.newformCoeffInt f (le_refl 2) n : TauCeti.CoefficientField f) /
        (n : TauCeti.CoefficientField f) := by
  have hn0 : n ≠ 0 := by omega
  simp [newformFormalIntegralCoeff, hn0]

section DegenerateAtPrime

variable {N : ℕ} [NeZero N] (f : HeckeRing.GL2.Newform N 2) {ℓ : ℕ} (hℓ : ℓ.Prime) (hℓN : ¬ ℓ ∣ N)
  (hdeg : (qExpansion 1 f.toCuspForm).coeff ℓ ^ 2 =
    4 * (f.χ (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : ℂ) * (ℓ : ℂ))
include hdeg

/-- Under `a_ℓ(f)² = 4 χ_f(ℓ) ℓ`, `α = halfHeckeEigenvalue f ℓ` satisfies `α² = χ_f(ℓ) * ℓ`. -/
theorem halfHeckeEigenvalue_sq :
    halfHeckeEigenvalue f ℓ ^ 2 =
      (Matrix.GeneralLinearGroup.newformCharInt f
        (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : TauCeti.CoefficientField f) *
        (ℓ : TauCeti.CoefficientField f) := by
  apply Subtype.ext
  rw [IntermediateField.coe_pow, coe_halfHeckeEigenvalue, div_pow, hdeg, IntermediateField.coe_mul,
    Matrix.GeneralLinearGroup.coe_newformCharInt]
  push_cast; ring

/-- Under `a_ℓ(f)² = 4 χ_f(ℓ) ℓ`, `halfHeckeEigenvalue f ℓ` is integral over `ℤ` (all `ℓ ≥ 2`). -/
theorem isIntegral_halfHeckeEigenvalue : IsIntegral ℤ (halfHeckeEigenvalue f ℓ) := by
  let c : integralClosure ℤ (TauCeti.CoefficientField f) :=
    ⟨halfHeckeEigenvalue f ℓ ^ 2, by
      rw [mem_integralClosure_iff, halfHeckeEigenvalue_sq f hℓ hℓN hdeg]
      exact ((Matrix.GeneralLinearGroup.newformCharInt f _).2).mul (isIntegral_natCast ℓ)⟩
  exact isIntegral_trans (A := integralClosure ℤ (TauCeti.CoefficientField f))
    (halfHeckeEigenvalue f ℓ)
    ⟨Polynomial.X ^ 2 - Polynomial.C c, Polynomial.monic_X_pow_sub_C c two_ne_zero, by simp [c]⟩

/-- Integer lift of `halfHeckeEigenvalue f ℓ` in `𝓞 (TauCeti.CoefficientField f)`. -/
@[expose]
noncomputable def halfHeckeEigenvalueInt : 𝓞 (TauCeti.CoefficientField f) :=
  ⟨halfHeckeEigenvalue f ℓ, isIntegral_halfHeckeEigenvalue f hℓ hℓN hdeg⟩

/-- Under `a_ℓ(f)² = 4 χ_f(ℓ) ℓ`, `(Algebra.norm ℚ α)² = ℓ^{[K_f : ℚ]}`, `Even [K_f : ℚ]`, and
`2 ≤ [K_f : ℚ]`. -/
theorem norm_sq_and_even_finrank_of_degenerate :
    (Algebra.norm ℚ (halfHeckeEigenvalue f ℓ)) ^ 2 =
        (ℓ : ℚ) ^ Module.finrank ℚ (TauCeti.CoefficientField f) ∧
      Even (Module.finrank ℚ (TauCeti.CoefficientField f)) ∧
      2 ≤ Module.finrank ℚ (TauCeti.CoefficientField f) := by
  let _ : NumberField (TauCeti.CoefficientField f) :=
    TauCeti.numberField_CoefficientField f (by norm_num)
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  set K := TauCeti.CoefficientField f; set d := Module.finrank ℚ K; set α := halfHeckeEigenvalue f ℓ
  set χu : K := (Matrix.GeneralLinearGroup.newformCharInt f
    (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : K)
  have hχ_pow : χu ^ Fintype.card (ZMod N)ˣ = 1 := Subtype.ext <| by
    rw [IntermediateField.coe_pow, Matrix.GeneralLinearGroup.coe_newformCharInt,
      ← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one,
      IntermediateField.coe_one]
  have habs_χ : |Algebra.norm ℚ χu| = 1 :=
    pow_eq_one_iff_of_nonneg (abs_nonneg _) (Fintype.card_pos (α := (ZMod N)ˣ)).ne' |>.mp
      (by rw [← abs_pow, ← map_pow, hχ_pow, map_one, abs_one])
  have hnorm_raw : (Algebra.norm ℚ α) ^ 2 = Algebra.norm ℚ χu * (ℓ : ℚ) ^ d := by
    rw [← map_pow, halfHeckeEigenvalue_sq f hℓ hℓN hdeg,
      show (ℓ : K) = algebraMap ℚ K (ℓ : ℚ) by simp, map_mul, Algebra.norm_algebraMap]
  have hχ1 : Algebra.norm ℚ χu = 1 :=
    (abs_eq (by norm_num : (0 : ℚ) ≤ 1) |>.mp habs_χ).resolve_right fun hm1 ↦
      not_lt_of_ge (sq_nonneg (Algebra.norm ℚ α)) (by
        rw [hnorm_raw, hm1, neg_one_mul, neg_lt_zero]
        exact pow_pos (Nat.cast_pos.mpr hℓ.pos) d)
  have hnorm_sq : (Algebra.norm ℚ α) ^ 2 = (ℓ : ℚ) ^ d := by rw [hnorm_raw, hχ1, one_mul]
  have hv := congrArg (padicValRat ℓ) hnorm_sq
  rw [padicValRat.pow, padicValRat.pow, padicValRat.self hℓ.one_lt, mul_one, Nat.cast_ofNat] at hv
  have ⟨k, hk⟩ : Even d := by
    rw [← Int.even_natCast]; exact ⟨padicValRat ℓ (Algebra.norm ℚ α), by linarith⟩
  have hd_pos : 0 < d := Module.finrank_pos
  exact ⟨hnorm_sq, ⟨k, hk⟩, by omega⟩

/-- **Degenerate Prime-Power Hecke Formula**: `a_{ℓ^n}(f) = (n + 1) α ^ n`. -/
theorem qExpansion_coeff_prime_pow_of_degenerate (n : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff (ℓ ^ n) =
      (n + 1 : ℂ) * (halfHeckeEigenvalue f ℓ : ℂ) ^ n := by
  have hcop : Nat.Coprime ℓ N := hℓ.coprime_iff_not_dvd.mpr hℓN
  have hα2 : (halfHeckeEigenvalue f ℓ : ℂ) ^ 2 =
      (f.χ (ZMod.unitOfCoprime ℓ hcop) : ℂ) * (ℓ : ℂ) := by
    simpa using congrArg (Subtype.val : TauCeti.CoefficientField f → ℂ)
      (halfHeckeEigenvalue_sq f hℓ hℓN hdeg)
  have ha1 : (qExpansion 1 f.toCuspForm).coeff ℓ = 2 * (halfHeckeEigenvalue f ℓ : ℂ) := by
    rw [coe_halfHeckeEigenvalue]; ring
  induction n using Nat.strong_induction_on with
  | ind n ih => match n with
    | 0 => simp [f.isNorm]
    | 1 => rw [pow_one, ha1, pow_one]; norm_num
    | r + 2 =>
      have hrec := f.toEigenformAwayFromLevel.qExpansion_coeff_prime_pow_add_two f.isNorm
        (p := ⟨ℓ, hℓ.pos⟩) hℓ hcop r
      simp only [PNat.mk_coe, show (2 : ℤ) - 1 = 1 by rfl, zpow_one] at hrec
      rw [hrec, ha1, ← hα2, ih (r + 1) (by omega), ih r (by omega)]; push_cast; ring

/-- For `M` (`[NeZero M]`, `N ∣ M`) and `s = 4 * Nat.totient M`, `4 ≤ s` and `α ^ s = ℓ ^ (s/2)`. -/
theorem halfHeckeEigenvalue_pow_four_mul_totient (M : ℕ) [NeZero M] (hNM : N ∣ M) :
    4 ≤ 4 * Nat.totient M ∧
      halfHeckeEigenvalue f ℓ ^ (4 * Nat.totient M) =
        (ℓ : TauCeti.CoefficientField f) ^ (4 * Nat.totient M / 2) := by
  have htot_pos : 0 < Nat.totient M := Nat.totient_pos.mpr (NeZero.pos M)
  refine ⟨by omega, ?_⟩; rcases Nat.totient_dvd_of_dvd hNM with ⟨q, hq⟩
  set χu : TauCeti.CoefficientField f := (Matrix.GeneralLinearGroup.newformCharInt f
    (ZMod.unitOfCoprime ℓ (hℓ.coprime_iff_not_dvd.mpr hℓN)) : TauCeti.CoefficientField f)
  have hχ_totN : χu ^ Nat.totient N = 1 := Subtype.ext <| by
    rw [IntermediateField.coe_pow, Matrix.GeneralLinearGroup.coe_newformCharInt,
      ← Units.val_pow_eq_pow_val, ← map_pow, ← ZMod.card_units_eq_totient N, pow_card_eq_one,
      map_one, Units.val_one, IntermediateField.coe_one]
  rw [show 4 * Nat.totient M / 2 = 2 * Nat.totient M by omega,
    show 4 * Nat.totient M = 2 * (2 * Nat.totient M) by ring, pow_mul,
    halfHeckeEigenvalue_sq f hℓ hℓN hdeg, mul_pow,
    show χu ^ (2 * Nat.totient M) = 1 by
      rw [hq, show 2 * (Nat.totient N * q) = Nat.totient N * (2 * q) by ring, pow_mul, hχ_totN,
        one_pow], one_mul]

/-- Along `s * m` (`s = 4 * Nat.totient M`, `N ∣ M`), `a_{ℓ^{sm}}(f) = (sm + 1) ℓ^{sm/2}`. -/
theorem qExpansion_coeff_prime_pow_four_mul_totient_mul (M : ℕ) [NeZero M] (hNM : N ∣ M) (m : ℕ) :
    (qExpansion 1 f.toCuspForm).coeff (ℓ ^ (4 * Nat.totient M * m)) =
      ((4 * Nat.totient M * m + 1 : ℕ) : ℂ) * (ℓ : ℂ) ^ (4 * Nat.totient M * m / 2) := by
  set s := 4 * Nat.totient M
  have hαs_C : (halfHeckeEigenvalue f ℓ : ℂ) ^ s = (ℓ : ℂ) ^ (s / 2) := by
    simpa using congrArg (Subtype.val : TauCeti.CoefficientField f → ℂ)
      (halfHeckeEigenvalue_pow_four_mul_totient f hℓ hℓN hdeg M hNM).2
  have hsm_div : (s / 2) * m = s * m / 2 := by
    rw [show s * m = 2 * (2 * Nat.totient M * m) by dsimp only [s]; ring,
      show s = 2 * (2 * Nat.totient M) by dsimp only [s]; ring,
      Nat.mul_div_right _ two_pos, Nat.mul_div_right _ two_pos]
  rw [qExpansion_coeff_prime_pow_of_degenerate f hℓ hℓN hdeg (s * m), pow_mul, hαs_C, ← pow_mul,
    hsm_div]; push_cast; rfl

/-- **Telescopic Formal-Integral Identity**: `K₀ * (ℓ^{s/2} c_I(ℓ^{sm}) - c_I(ℓ^{s(m-1)})) =
(K₀ * s : ℚ) / ℓ ^ (s * (m - 1) / 2)` for `s = 4 * Nat.totient M` (`N ∣ M`) and `m ≥ 1`. -/
theorem telescopic_formalIntegralCoeff_eq (M : ℕ) [NeZero M] (hNM : N ∣ M) (K₀ : ℕ) {m : ℕ}
    (hm : 1 ≤ m) :
    (K₀ : TauCeti.CoefficientField f) *
        ((ℓ : TauCeti.CoefficientField f) ^ (4 * Nat.totient M / 2) *
            newformFormalIntegralCoeff f (ℓ ^ (4 * Nat.totient M * m)) -
          newformFormalIntegralCoeff f (ℓ ^ (4 * Nat.totient M * (m - 1)))) =
      algebraMap ℚ (TauCeti.CoefficientField f)
        (((K₀ * (4 * Nat.totient M) : ℕ) : ℚ) / (ℓ : ℚ) ^ (4 * Nat.totient M * (m - 1) / 2)) := by
  set s := 4 * Nat.totient M
  have hdiv2 (r : ℕ) : s * r / 2 = 2 * Nat.totient M * r := by
    rw [show s * r = 2 * (2 * Nat.totient M * r) by dsimp only [s]; ring,
      Nat.mul_div_right _ two_pos]
  have hrat (r : ℕ) : newformFormalIntegralCoeff f (ℓ ^ (s * r)) =
      algebraMap ℚ (TauCeti.CoefficientField f)
        (((s * r + 1 : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * r / 2)) := Subtype.ext <| by
    rw [coe_newformFormalIntegralCoeff,
      qExpansion_coeff_prime_pow_four_mul_totient_mul f hℓ hℓN hdeg M hNM r]
    have hpow0 : (ℓ : ℂ) ^ (s * r / 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)
    conv_lhs => rw [show ℓ ^ (s * r) = (ℓ ^ (s * r / 2)) ^ 2 by
      rw [← pow_mul', show 2 * (s * r / 2) = s * r by rw [hdiv2]; dsimp only [s]; ring]]
    change _ = algebraMap (TauCeti.CoefficientField f) ℂ
      (algebraMap ℚ (TauCeti.CoefficientField f) _)
    rw [← IsScalarTower.algebraMap_apply ℚ (TauCeti.CoefficientField f) ℂ,
      Algebra.algebraMap_eq_smul_one, Rat.smul_one_eq_cast]
    push_cast; field_simp; dsimp only [s]; push_cast; ring
  rw [hrat m, hrat (m - 1), show (K₀ : TauCeti.CoefficientField f) *
      ((ℓ : TauCeti.CoefficientField f) ^ (s / 2) * algebraMap ℚ _ _ - algebraMap ℚ _ _) =
    algebraMap ℚ (TauCeti.CoefficientField f) ((K₀ : ℚ) * ((ℓ : ℚ) ^ (s / 2) *
      (((s * m + 1 : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * m / 2)) -
      (((s * (m - 1) + 1 : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * (m - 1) / 2)))) by simp]
  congr 1
  have hℓ0 : (ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  have hp1 : (ℓ : ℚ) ^ (s / 2) ≠ 0 := pow_ne_zero _ hℓ0
  have hp2 : (ℓ : ℚ) ^ (s * (m - 1) / 2) ≠ 0 := pow_ne_zero _ hℓ0
  rw [show s * m / 2 = s / 2 + s * (m - 1) / 2 by
      rw [hdiv2, hdiv2, show s / 2 = 2 * Nat.totient M by dsimp only [s]; omega]
      cases m with | zero => omega | succ k => simp only [Nat.add_sub_cancel, Nat.mul_succ]; ring,
    pow_add]
  have hsub_nat : ((s * m + 1 : ℕ) : ℚ) - ((s * (m - 1) + 1 : ℕ) : ℚ) = (s : ℚ) := by
    cases m with
    | zero => omega
    | succ k => simp only [Nat.add_sub_cancel, Nat.mul_succ]; push_cast; ring
  field_simp; rw [Nat.cast_mul]; dsimp only [s] at hsub_nat ⊢
  linear_combination (K₀ : ℚ) * hsub_nat

end DegenerateAtPrime

/-- Exact `ℓ`-adic valuation `padicValInt ℓ (K₀ * s) - (s * (m - 1) / 2)` of the telescopic term. -/
theorem padicValRat_telescopic_term {ℓ s K₀ m : ℕ} (hℓ : ℓ.Prime) (hs : 4 ≤ s) (hK₀ : 0 < K₀) :
    let _ : Fact ℓ.Prime := ⟨hℓ⟩
    padicValRat ℓ (((K₀ * s : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * (m - 1) / 2)) =
      (padicValInt ℓ ((K₀ * s : ℕ) : ℤ) : ℤ) - ((s * (m - 1) / 2 : ℕ) : ℤ) := by
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  rw [padicValRat.div (Nat.cast_ne_zero.mpr (mul_ne_zero hK₀.ne' (by omega)))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero)),
    padicValRat.pow, padicValRat.self hℓ.one_lt, mul_one,
    show (((K₀ * s : ℕ) : ℚ)) = (((K₀ * s : ℕ) : ℤ) : ℚ) by simp, padicValRat.of_int]

/-- **Unbounded `ℓ`-Denominator Obstruction**: for `s ≥ 4` and `K₀ > 0`, the sequence
`(K₀ * s : ℚ) / ℓ ^ (s * (m - 1) / 2)` (`m ≥ 1`) cannot have bounded `ℓ`-denominators in `ℤ_(ℓ)`. -/
theorem not_exists_bounded_prime_denom_telescopic {ℓ s K₀ : ℕ} (hℓ : ℓ.Prime) (hs : 4 ≤ s)
    (hK₀ : 0 < K₀) :
    ¬ ∃ B : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ (z : ℤ) (u : ℕ), ¬ ℓ ∣ u ∧
      (u : ℚ) * (ℓ : ℚ) ^ B * (((K₀ * s : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * (m - 1) / 2)) = (z : ℚ) := by
  rintro ⟨B, hB⟩; set C : ℕ := ℓ ^ B * (K₀ * s); set E : ℕ := s * (C + 1) / 2
  have hC_pos : 0 < C := mul_pos (pow_pos hℓ.pos B) (mul_pos hK₀ (by omega))
  obtain ⟨z, u, hu_ndvd, heq⟩ := hB (C + 2) (by omega)
  have hclear_int : ((u * C : ℕ) : ℤ) = z * (ℓ : ℤ) ^ E := by
    have hmul := congrArg (· * (ℓ : ℚ) ^ E) heq
    rw [show C + 2 - 1 = C + 1 from rfl, mul_assoc,
      div_mul_cancel₀ _ (pow_ne_zero E (Nat.cast_ne_zero.mpr hℓ.ne_zero))] at hmul
    exact_mod_cast (by simpa [C, mul_assoc] using hmul : ((u * C : ℕ) : ℚ) = (z : ℚ) * (ℓ : ℚ) ^ E)
  have hle : ℓ ^ E ≤ C := Nat.le_of_dvd hC_pos
    (((hℓ.coprime_iff_not_dvd.mpr hu_ndvd).pow_left E).dvd_of_dvd_mul_left
      (Int.ofNat_dvd.mp ⟨z, by rw [hclear_int, Nat.cast_pow]; ring⟩))
  have h4 : 4 * (C + 1) ≤ s * (C + 1) := Nat.mul_le_mul_right (C + 1) hs
  have hpow_gt : E < ℓ ^ E := Nat.lt_pow_self hℓ.one_lt
  omega

/-- Pure `ℓ`-power denominator corollary of `not_exists_bounded_prime_denom_telescopic`. -/
theorem not_exists_pow_mul_eq_int_telescopic {ℓ s K₀ : ℕ} (hℓ : ℓ.Prime) (hs : 4 ≤ s)
    (hK₀ : 0 < K₀) :
    ¬ ∃ B : ℕ, ∀ m : ℕ, 1 ≤ m →
      ∃ z : ℤ, (((K₀ * s : ℕ) : ℚ) / (ℓ : ℚ) ^ (s * (m - 1) / 2)) * (ℓ : ℚ) ^ B = (z : ℚ) := by
  rintro ⟨B, hB⟩; refine not_exists_bounded_prime_denom_telescopic hℓ hs hK₀ ⟨B, fun m hm ↦ ?_⟩
  obtain ⟨z, hz⟩ := hB m hm; exact ⟨z, 1, hℓ.not_dvd_one, by linear_combination hz⟩

end DegenerateHeckeRecurrence

/-! ### 2. Divided-Power Formal Primitive Lemma (All Primes `ℓ ≥ 2`, Including `ℓ = 2`) -/

section DividedPowerFormalPrimitive

/-- **Universal `ℓ`-Adic Valuation Bound**: `1 + padicValNat ℓ k ≤ k` for every prime `ℓ ≥ 2`
(including `ℓ = 2`) and every `1 ≤ k`. -/
theorem one_add_padicValNat_le {ℓ k : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) :
    1 + padicValNat ℓ k ≤ k := by
  have hdvd : ℓ ^ padicValNat ℓ k ∣ k :=
    ⟨k.divMaxPow ℓ, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
  have hlt := Nat.lt_two_pow_self (n := padicValNat ℓ k)
  exact (by omega : 1 + padicValNat ℓ k ≤ 2 ^ padicValNat ℓ k).trans
    ((Nat.pow_le_pow_left hℓ.two_le _).trans (Nat.le_of_dvd hk hdvd))

/-- Multiplier `(n - 1).choose (k - 1) * ℓ ^ (k - 1 - padicValNat ℓ k)` clearing `ℓ^{v_ℓ(k)}`. -/
def dividedPowerBinomFactor (ℓ n k : ℕ) : ℕ :=
  (n - 1).choose (k - 1) * ℓ ^ (k - 1 - padicValNat ℓ k)

/-- Identity `(k / ℓ^{v_ℓ(k)}) * (n.choose k * ℓ^k) = n * (ℓ * dividedPowerBinomFactor ℓ n k)`. -/
theorem prime_part_div_mul_choose_mul_pow {ℓ n k : ℕ} (hℓ : ℓ.Prime) (hk : 1 ≤ k) :
    (k / ℓ ^ padicValNat ℓ k) * (n.choose k * ℓ ^ k) =
      n * (ℓ * dividedPowerBinomFactor ℓ n k) := by
  set v := padicValNat ℓ k; have hv_le := one_add_padicValNat_le hℓ hk
  apply Nat.eq_of_mul_eq_mul_left (pow_pos hℓ.pos v)
  have hdvd : ℓ ^ v ∣ k := ⟨k.divMaxPow ℓ, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
  have hchoose : k * n.choose k = n * (n - 1).choose (k - 1) := by
    cases n with
    | zero => simp [Nat.choose_eq_zero_of_lt (by omega : 0 < k)]
    | succ n' => cases k with | zero => omega | succ k' =>
      simpa [Nat.mul_comm] using (Nat.add_one_mul_choose_eq n' k').symm
  have hpow : ℓ ^ k = ℓ ^ v * (ℓ * ℓ ^ (k - 1 - v)) := by
    rw [← pow_succ', ← pow_add]; congr 1; omega
  calc ℓ ^ v * ((k / ℓ ^ v) * (n.choose k * ℓ ^ k))
      = (k * n.choose k) * ℓ ^ k := by rw [← mul_assoc (ℓ ^ v), Nat.mul_div_cancel' hdvd, mul_assoc]
    _ = n * (n - 1).choose (k - 1) * (ℓ ^ v * (ℓ * ℓ ^ (k - 1 - v))) := by rw [hchoose, hpow]
    _ = ℓ ^ v * (n * (ℓ * dividedPowerBinomFactor ℓ n k)) := by rw [dividedPowerBinomFactor]; ring

private theorem isUnit_natCast_of_not_dvd {R : Type*} [CommRing R] {ℓ u : ℕ}
    (hinv : ∀ q : ℕ, q.Prime → q ≠ ℓ → IsUnit (q : R)) (hu_pos : 1 ≤ u) (hu : ¬ ℓ ∣ u) :
    IsUnit (u : R) := by
  revert hu_pos hu
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    intro hu_pos hu; rcases eq_or_lt_of_le hu_pos with rfl | hgt1
    · simp
    · have hq : u.minFac.Prime := Nat.minFac_prime (by omega)
      rcases Nat.minFac_dvd u with ⟨m, hm_eq⟩
      have hm_pos : 1 ≤ m := by by_contra h0; rw [show m = 0 by omega, mul_zero] at hm_eq; omega
      rw [hm_eq, Nat.cast_mul]
      exact (hinv u.minFac hq (fun heq ↦ hu (heq ▸ Nat.minFac_dvd u))).mul
        (ih m (hm_eq ▸ lt_mul_of_one_lt_left hm_pos hq.one_lt) hm_pos
          fun hd ↦ hu (hm_eq ▸ dvd_mul_of_dvd_right hd _))

/-- **Divided-Power Binomial Shift in `R⟦X⟧`**: `(U + ℓ • V)^n - U^n = n • (ℓ • W)` with
`coeff m W = 0` for `m < n`. -/
theorem exists_pow_add_prime_smul_sub_pow_eq {R : Type*} [CommRing R] {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hinv : ∀ q : ℕ, q.Prime → q ≠ ℓ → IsUnit (q : R)) {U V : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 0) (hV : PowerSeries.constantCoeff V = 0) (n : ℕ) :
    ∃ W : R⟦X⟧, (U + (ℓ : R) • V) ^ n - U ^ n = (n : R) • ((ℓ : R) • W) ∧
      ∀ m : ℕ, m < n → PowerSeries.coeff m W = 0 := by
  by_cases hn0 : n = 0
  · subst hn0; exact ⟨0, by simp, fun _ hm ↦ by omega⟩
  have hu_unit (k : ℕ) (hk : 1 ≤ k) : IsUnit ((k / ℓ ^ padicValNat ℓ k : ℕ) : R) := by
    have hdvd : ℓ ^ padicValNat ℓ k ∣ k :=
      ⟨k.divMaxPow ℓ, by rw [mul_comm, Nat.divMaxPow_mul_pow_padicValNat]⟩
    have hdiv_eq : k / ℓ ^ padicValNat ℓ k = k.divMaxPow ℓ :=
      Nat.eq_of_mul_eq_mul_right (pow_pos hℓ.pos _)
        (by rw [Nat.div_mul_cancel hdvd, Nat.divMaxPow_mul_pow_padicValNat])
    exact isUnit_natCast_of_not_dvd hinv (Nat.div_pos (Nat.le_of_dvd hk hdvd) (pow_pos hℓ.pos _))
      (hdiv_eq ▸ Nat.not_dvd_divMaxPow hℓ.one_lt (by omega))
  let tc : ℕ → R := fun k ↦
    if hk : 1 ≤ k then (dividedPowerBinomFactor ℓ n k : R) * ↑(hu_unit k hk).unit⁻¹ else 0
  let W : R⟦X⟧ := ∑ k ∈ Finset.Icc 1 n, tc k • (U ^ (n - k) * V ^ k)
  refine ⟨W, ?_, ?_⟩
  · rw [add_comm U ((ℓ : R) • V), add_pow,
      show Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
    simp only [pow_zero, Nat.sub_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      add_sub_cancel_left]; dsimp only [W]; rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hident := congrArg (Nat.cast (R := R)) (prime_part_div_mul_choose_mul_pow (n := n) hℓ hk1)
    push_cast at hident
    have hinv_u : ((k / ℓ ^ padicValNat ℓ k : ℕ) : R) * ↑(hu_unit k hk1).unit⁻¹ = 1 := by simp
    have hscalar : (n.choose k : R) * (ℓ : R) ^ k = (n : R) * ((ℓ : R) * tc k) := by
      dsimp only [tc]; simp only [hk1, ↓reduceDIte]
      linear_combination -(n.choose k * (ℓ : R) ^ k) * hinv_u + ↑(hu_unit k hk1).unit⁻¹ * hident
    rw [smul_pow, mul_comm (((ℓ : R) ^ k) • (V ^ k)), mul_smul_comm,
      mul_comm _ (n.choose k : R⟦X⟧), ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul R]
    ext j; simp only [PowerSeries.coeff_smul, smul_eq_mul]
    linear_combination PowerSeries.coeff j (U ^ (n - k) * V ^ k) * hscalar
  · intro m hm; obtain ⟨U₁, rfl⟩ := PowerSeries.X_dvd_iff.mpr hU
    obtain ⟨V₁, rfl⟩ := PowerSeries.X_dvd_iff.mpr hV
    dsimp only [W]; rw [map_sum]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [show (X * U₁) ^ (n - k) * (X * V₁) ^ k = X ^ n * (U₁ ^ (n - k) * V₁ ^ k) by
        rw [mul_pow, mul_pow, show X ^ (n - k) * U₁ ^ (n - k) * (X ^ k * V₁ ^ k) =
          (X ^ (n - k) * X ^ k) * (U₁ ^ (n - k) * V₁ ^ k) by ring, ← pow_add,
          Nat.sub_add_cancel (Finset.mem_Icc.mp hk).2],
      PowerSeries.coeff_smul, PowerSeries.coeff_X_pow_mul']
    simp [show ¬ n ≤ m by omega]

/-- Formal primitive `I_g(u) = ∑_{n ≥ 1} (b_n / n) u^n ∈ (R ⊗[ℤ] ℚ)⟦u⟧` of `g ∈ R⟦u⟧`. -/
@[expose]
noncomputable def formalPrimitiveTensorRat {R : Type*} [CommRing R] (g : R⟦X⟧) : (R ⊗[ℤ] ℚ)⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else (PowerSeries.coeff (n - 1) g) ⊗ₜ[ℤ] ((n : ℚ)⁻¹)

@[simp]
theorem constantCoeff_formalPrimitiveTensorRat {R : Type*} [CommRing R] (g : R⟦X⟧) :
    PowerSeries.constantCoeff (formalPrimitiveTensorRat g) = 0 := by simp [formalPrimitiveTensorRat]

/-- Formal primitive `I_g(u) = ∑_{n ≥ 1} (φ(b_n) / n) u^n ∈ A⟦u⟧` along `φ : R →+* A`. -/
@[expose]
noncomputable def formalPrimitiveOfHom {R A : Type*} [CommRing R] [CommRing A] [Algebra ℚ A]
    (φ : R →+* A) (g : R⟦X⟧) : A⟦X⟧ :=
  PowerSeries.mk fun n ↦ if n = 0 then 0 else ((n : ℚ)⁻¹ • φ (PowerSeries.coeff (n - 1) g))

@[simp]
theorem constantCoeff_formalPrimitiveOfHom {R A : Type*} [CommRing R] [CommRing A] [Algebra ℚ A]
    (φ : R →+* A) (g : R⟦X⟧) : PowerSeries.constantCoeff (formalPrimitiveOfHom φ g) = 0 := by
  simp [formalPrimitiveOfHom]

@[simp]
theorem coeff_formalPrimitiveOfHom {R A : Type*} [CommRing R] [CommRing A] [Algebra ℚ A]
    (φ : R →+* A) (g : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (formalPrimitiveOfHom φ g) =
      if n = 0 then 0 else ((n : ℚ)⁻¹ • φ (PowerSeries.coeff (n - 1) g)) := by
  simp [formalPrimitiveOfHom]

@[simp]
theorem derivative_formalPrimitiveOfHom {R A : Type*} [CommRing R] [CommRing A] [Algebra ℚ A]
    (φ : R →+* A) (g : R⟦X⟧) : d⁄dX (formalPrimitiveOfHom φ g) = PowerSeries.map φ g := by
  ext n; rw [PowerSeries.coeff_derivative, formalPrimitiveOfHom, PowerSeries.coeff_mk]
  simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_map]
  rw [mul_comm, show ((n : A) + 1) = algebraMap ℚ A ((n + 1 : ℕ) : ℚ) by simp, ← Algebra.smul_def,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)), one_smul]

/-- For a `ℤ`-torsion-free commutative ring `R`, `includeLeft : R →ₐ[ℤ] R ⊗[ℤ] ℚ` is injective. -/
theorem includeLeft_injective_of_isTorsionFree (R : Type*) [CommRing R] [Module.IsTorsionFree ℤ R] :
    Function.Injective (Algebra.TensorProduct.includeLeft : R →ₐ[ℤ] R ⊗[ℤ] ℚ) := by
  intro x y hxy
  have hzero : TensorProduct.mk ℤ ℚ R 1 (x - y) = 0 := by
    rw [map_sub, sub_eq_zero]; simpa using congrArg (TensorProduct.comm ℤ R ℚ) hxy
  obtain ⟨c, hc⟩ :=
    (IsLocalizedModule.eq_zero_iff (nonZeroDivisors ℤ) (TensorProduct.mk ℤ ℚ R 1)).mp hzero
  exact sub_eq_zero.mp (smul_right_injective R (mem_nonZeroDivisors_iff_ne_zero.mp c.2)
    (by simpa [Submonoid.smul_def] using hc))

/-- **`ℚ`-Algebra Divided-Power Formal Primitive Lemma (All Primes `ℓ ≥ 2`)**: if primes `≠ ℓ` are
units in `R` and `constantCoeff U = constantCoeff V = 0`, then `I_g(U + ℓ V) - I_g(U)` lies in
`PowerSeries.map φ ((ℓ : R) • R⟦X⟧)`. -/
theorem exists_formalPrimitiveOfHom_subst_sub_eq_prime_smul {R A : Type*} [CommRing R] [CommRing A]
    [Algebra ℚ A] (φ : R →+* A) {ℓ : ℕ} (hℓ : ℓ.Prime)
    (hinv : ∀ q : ℕ, q.Prime → q ≠ ℓ → IsUnit (q : R)) (g : R⟦X⟧) {U V : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 0) (hV : PowerSeries.constantCoeff V = 0) :
    ∃ D : R⟦X⟧, (formalPrimitiveOfHom φ g).subst (PowerSeries.map φ (U + (ℓ : R) • V)) -
      (formalPrimitiveOfHom φ g).subst (PowerSeries.map φ U) = PowerSeries.map φ ((ℓ : R) • D) := by
  have hW := fun n : ℕ ↦ exists_pow_add_prime_smul_sub_pow_eq hℓ hinv hU hV n
  let W : ℕ → R⟦X⟧ := fun n ↦ (hW n).choose
  let D : R⟦X⟧ := PowerSeries.mk fun m ↦
    ∑ n ∈ Finset.Icc 1 m, PowerSeries.coeff (n - 1) g * PowerSeries.coeff m (W n)
  have hUV0 : PowerSeries.constantCoeff (PowerSeries.map φ (U + (ℓ : R) • V)) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]; simp [hU, hV]
  have hU0 : PowerSeries.constantCoeff (PowerSeries.map φ U) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, PowerSeries.coeff_map]; simp [hU]
  refine ⟨D, ?_⟩; ext m
  rw [map_sub, PowerSeries.coeff_subst_eq_sum_range _ hUV0,
    PowerSeries.coeff_subst_eq_sum_range _ hU0, ← Finset.sum_sub_distrib,
    PowerSeries.coeff_map, PowerSeries.coeff_smul,
    show Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
    Finset.sum_insert (by simp),
    show PowerSeries.coeff 0 (formalPrimitiveOfHom φ g) = 0 by simp [formalPrimitiveOfHom],
    zero_smul, zero_smul, sub_self, zero_add]
  dsimp only [D]; rw [PowerSeries.coeff_mk, smul_eq_mul, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hn_ne : n ≠ 0 := by have := (Finset.mem_Icc.mp hn).1; omega
  rw [formalPrimitiveOfHom, PowerSeries.coeff_mk]; simp only [hn_ne, ↓reduceIte]
  have hcoeff_diff : PowerSeries.coeff m ((PowerSeries.map φ (U + (ℓ : R) • V)) ^ n) -
      PowerSeries.coeff m ((PowerSeries.map φ U) ^ n) =
      φ ((n : R) * ((ℓ : R) * PowerSeries.coeff m (W n))) := by
    rw [← map_sub, ← map_pow, ← map_pow, ← RingHom.map_sub, PowerSeries.coeff_map,
      (hW n).choose_spec.1, PowerSeries.coeff_smul, PowerSeries.coeff_smul, smul_eq_mul,
      smul_eq_mul]
  have hcancel : algebraMap ℚ A (n : ℚ)⁻¹ * (n : A) = 1 := by
    rw [← map_natCast (algebraMap ℚ A), ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn_ne),
      map_one]
  rw [smul_eq_mul, smul_eq_mul, ← mul_sub, hcoeff_diff, Algebra.smul_def, map_mul, map_mul,
    map_natCast, map_mul, map_mul]
  linear_combination (φ ℓ * (φ (PowerSeries.coeff (n - 1) g) *
    φ (PowerSeries.coeff m (W n)))) * hcancel

/-- **Divided-Power Formal Primitive Lemma in `(R ⊗[ℤ] ℚ)⟦u⟧` (All Primes `ℓ ≥ 2`)**: every
power-series coefficient of `I_g(U + ℓ • V) - I_g(U)` in `(R ⊗[ℤ] ℚ)⟦X⟧` has the form
`((ℓ : R) • d) ⊗ₜ[ℤ] 1` for some `d : R`. -/
theorem exists_formalPrimitiveTensorRat_subst_sub_eq_prime_smul {R : Type*} [CommRing R] {ℓ : ℕ}
    (hℓ : ℓ.Prime) (hinv : ∀ q : ℕ, q.Prime → q ≠ ℓ → IsUnit (q : R)) (g : R⟦X⟧) {U V : R⟦X⟧}
    (hU : PowerSeries.constantCoeff U = 0) (hV : PowerSeries.constantCoeff V = 0) :
    let ι : R →+* R ⊗[ℤ] ℚ := (Algebra.TensorProduct.includeLeft : R →ₐ[ℤ] R ⊗[ℤ] ℚ).toRingHom
    ∃ D : R⟦X⟧,
      (formalPrimitiveTensorRat g).subst (PowerSeries.map ι (U + (ℓ : R) • V)) -
          (formalPrimitiveTensorRat g).subst (PowerSeries.map ι U) =
        PowerSeries.map ι ((ℓ : R) • D) ∧
      ∀ m : ℕ, ∃ d : R,
        PowerSeries.coeff m
          ((formalPrimitiveTensorRat g).subst (PowerSeries.map ι (U + (ℓ : R) • V)) -
            (formalPrimitiveTensorRat g).subst (PowerSeries.map ι U)) =
          ((ℓ : R) • d) ⊗ₜ[ℤ] (1 : ℚ) := by
  intro ι; let _ : Algebra ℚ (R ⊗[ℤ] ℚ) := Algebra.TensorProduct.rightAlgebra
  have hprim : formalPrimitiveTensorRat g = formalPrimitiveOfHom ι g := by
    ext n; rw [formalPrimitiveTensorRat, formalPrimitiveOfHom, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]
    split_ifs with hn
    · rfl
    · change _ = (1 ⊗ₜ[ℤ] (n : ℚ)⁻¹) * (PowerSeries.coeff (n - 1) g ⊗ₜ[ℤ] (1 : ℚ))
      rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
  obtain ⟨D, hD⟩ := exists_formalPrimitiveOfHom_subst_sub_eq_prime_smul ι hℓ hinv g hU hV
  rw [← hprim] at hD; refine ⟨D, hD, fun m ↦ ⟨PowerSeries.coeff m D, ?_⟩⟩
  rw [hD, PowerSeries.coeff_map, PowerSeries.coeff_smul]; rfl

end DividedPowerFormalPrimitive

end PaperLib.GaloisRepresentation.ModularNewform.ColemanEdixhovenSemisimplicity
