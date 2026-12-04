module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.SmoothExplicit

import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.NumberTheory.EffectiveBounds.WorkedExamples
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Smoothed Explicit Formula and Exceptional-Zero Isolation for Dedekind Zeta Functions

This module establishes the unconditional Lagarias–Odlyzko smoothed explicit formula for the
logarithmic derivative `-ζ_L'(s) / ζ_L(s)` of the Dedekind zeta function of an arbitrary algebraic
number field `L` under standard Lean axioms, with explicit quantitative dependence on `|d_L|` and
`[L : ℚ]` (J. C. Lagarias and A. M. Odlyzko, *Algebraic Number Fields*, Durham Symposium, Academic
Press, 1977, §§5–6, Theorem 5.1; H. M. Stark, Invent. Math. 23, 1974, 135–152):

1. **Dedekind zeta von Mangoldt weights and uniform conductor-height pinch**:
   `log |d_L| + [L : ℚ] ≤ logConductorHeight 1 0 ≤ log |d_L| + 2 * [L : ℚ]` for all number fields.
2. **Contour-shift explicit formula and compact-support prime-power decomposition**:
   Finite-support reduction to `normBox L ⌊exp(2X)⌋`, non-degree-1 bound `30 [L:ℚ] (X/ω₁) e^{-X/4}`,
   and explicit contour-shift bound against `pairKernel ω₁ ω₂ m₁ m₂ 1 - ∑' ρ, m_1(ρ) pairKernel ρ`.
3. **Exceptional-zero isolation and unconditional Siegel positivity**:
   `(loZetaExceptionalZeros L).card ≤ 1`, simplicity, exponential decay in
   `m₂ / ([L : ℚ] + log |d_L|)`, and `1 / 4 ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re`.
4. **Concrete witnesses and vertical smoothing-order sharpness**:
   `loZetaExceptionalZeros ℚ = ∅` via the alternating Dirichlet eta series, explicit `(4, 1)` and
   `CyclotomicField 4 ℚ` witnesses, and harmonic divergence at smoothing order `m₁ = 1`.
-/

@[expose] public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric NumberField Set Topology
open TauCeti TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped ComplexConjugate FourierTransform nonZeroDivisors NumberField

namespace NumberField.StarkLagarias

/-! ### 1. Dedekind zeta von Mangoldt weights, smoothed sums, and conductor-height bounds -/

section DefinitionsAndConductorBounds

/-- The canonical Dedekind zeta ideal von Mangoldt function `Λ_L(A)` on nonzero integral ideals
of `𝓞 L` (`\label{def:cfh-lo-zeta-sums}`). -/
def loZetaVonMangoldt (L : Type*) [Field L] [NumberField L] (A : (Ideal (𝓞 L))⁰) : ℂ :=
  heckeVonMangoldt (1 : PrimitiveRayClassCharacter L) A

/-- The full Lagarias–Odlyzko two-scale smoothed prime-power sum for `-ζ_L' / ζ_L`
(`\label{def:cfh-lo-zeta-sums}`). -/
def loZetaSmoothedSum (L : Type*) [Field L] [NumberField L] (ω₁ ω₂ : ℝ) (m₁ m₂ : ℕ) : ℂ :=
  ∑' A : (Ideal (𝓞 L))⁰, loZetaVonMangoldt L A *
    (pairWeight ω₁ ω₂ m₁ m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) : ℂ)

/-- The finite smoothed prime sum over degree-1 prime ideals of `𝓞 L` up to
`⌊exp(2 * (4 * ω₁ + 4 * m₂))⌋` (`\label{def:cfh-lo-zeta-sums}`). -/
def loZetaDegOneSmoothedSum (L : Type*) [Field L] [NumberField L] (ω₁ : ℝ) (m₂ : ℕ) : ℂ :=
  ∑ A ∈ degOneBox L (Nat.floor (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))),
    loZetaVonMangoldt L A *
      (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) : ℂ)

/-- The finite smoothed prime-power sum over non-degree-1 ideals of `𝓞 L` up to
`⌊exp(2 * (4 * ω₁ + 4 * m₂))⌋` (`\label{def:cfh-lo-zeta-sums}`). -/
def loZetaNonDegOneSmoothedSum (L : Type*) [Field L] [NumberField L] (ω₁ : ℝ) (m₂ : ℕ) : ℂ :=
  ∑ A ∈ nonDegOneBox L (Nat.floor (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))),
    loZetaVonMangoldt L A *
      (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) : ℂ)

/-- The finite exceptional zero set `S_exc(L)` of `ζ_L(s)` consisting of real nontrivial zeros `ρ`
of `entireHeckeL 1` in `1 - ρ.re ≤ 1 / (20000 * logConductorHeight 1 0)`
(`\label{def:cfh-lo-zeta-sums}`). -/
def loZetaExceptionalZeros (L : Type*) [Field L] [NumberField L] : Finset ℂ := by
  classical
  exact (heckeZeroFinset (1 : PrimitiveRayClassCharacter L) 0 1).filter fun ρ ↦
    1 - ρ.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0) ∧ ρ.im = 0

private theorem trivial_idealWeight_apply_eq_one {L : Type*} [Field L] [NumberField L]
    (B : (Ideal (𝓞 L))⁰) :
    (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.toIdealArithmeticFunction B =
      1 := by
  rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    RayClassCharacter.val_toUnitaryIdealWeight]
  have hp :
      Ideal.IsPrimeTo (B : Ideal (𝓞 L)) (1 : PrimitiveRayClassCharacter L).conductor.support := by
    rw [PrimitiveRayClassCharacter.conductor_one, Modulus.support_one]
    exact Ideal.isPrimeTo_iff.mpr
      (by simpa [Ideal.isPrimeTo_iff] using nonZeroDivisors.coe_ne_zero B)
  rw [RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo _ hp]
  have hchar1 : (1 : PrimitiveRayClassCharacter L).character =
      (1 : RayClassCharacter (1 : PrimitiveRayClassCharacter L).conductor) := rfl
  rw [hchar1, RayClassCharacter.onIdeals_apply, MonoidHom.one_apply, Units.val_one]

private theorem exists_nonneg_real_eq_loZeta_vonMangoldt {L : Type*} [Field L] [NumberField L]
    (A : (Ideal (𝓞 L))⁰) : ∃ r : ℝ, 0 ≤ r ∧ loZetaVonMangoldt L A = (r : ℂ) := by
  rw [loZetaVonMangoldt, heckeVonMangoldt_def]
  set fn :=
    (1 : PrimitiveRayClassCharacter L).character.toUnitaryIdealWeight.toIdealArithmeticFunction
  by_cases h0 : fn.vonMangoldtTransform A = 0
  · exact ⟨0, le_rfl, by simp [h0]⟩
  · obtain ⟨I, k, hI_prime, hk_pos, hIk⟩ :=
      ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff fn).mp h0).1
    set P0 : (Ideal (𝓞 L))⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI_prime.ne_zero⟩
    have hA_eq : A = P0 ^ k := Subtype.ext (by simp [P0, hIk])
    refine ⟨Real.log (Ideal.absNorm I),
      Real.log_nonneg (Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors P0)), ?_⟩
    rw [hA_eq, IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow fn hI_prime hk_pos]
    dsimp only [fn]
    rw [trivial_idealWeight_apply_eq_one (P0 ^ k), one_mul]

/-- The Dedekind zeta von Mangoldt function vanishes at `1`
(`\label{lem:cfh-lo-zeta-vonmangoldt-conductor}`). -/
@[simp]
theorem loZeta_vonMangoldt_one (L : Type*) [Field L] [NumberField L] :
    loZetaVonMangoldt L 1 = 0 := by
  rw [loZetaVonMangoldt, heckeVonMangoldt_def]
  by_contra hne
  exact not_isPrimePow_one (((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hne).1)

/-- On any positive power `𝔓^k` (`1 ≤ k`) of a height-one prime ideal `𝔓` of `𝓞 L`,
`loZetaVonMangoldt` evaluates to `log N(𝔓)` (`\label{lem:cfh-lo-zeta-vonmangoldt-conductor}`). -/
theorem loZeta_vonMangoldt_primePow (L : Type*) [Field L] [NumberField L]
    (𝔓 : HeightOneSpectrum (𝓞 L)) {k : ℕ} (hk : 1 ≤ k) :
    loZetaVonMangoldt L
        ((⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩ : (Ideal (𝓞 L))⁰) ^ k) =
      (Real.log (Ideal.absNorm 𝔓.asIdeal) : ℂ) := by
  set P0 : (Ideal (𝓞 L))⁰ := ⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩
  have hP_prime : Prime (P0 : Ideal (𝓞 L)) := Ideal.prime_of_isPrime 𝔓.ne_bot 𝔓.isPrime
  rw [loZetaVonMangoldt, heckeVonMangoldt_def,
    IdealArithmeticFunction.vonMangoldtTransform_apply_prime_pow _ hP_prime hk,
    trivial_idealWeight_apply_eq_one, one_mul]

/-- Every value `loZetaVonMangoldt L A` has zero imaginary part
(`\label{lem:cfh-lo-zeta-vonmangoldt-conductor}`). -/
@[scoped simp]
theorem loZeta_vonMangoldt_im_eq_zero (L : Type*) [Field L] [NumberField L]
    (A : (Ideal (𝓞 L))⁰) : (loZetaVonMangoldt L A).im = 0 := by
  obtain ⟨r, _, hr⟩ := exists_nonneg_real_eq_loZeta_vonMangoldt A
  rw [hr, Complex.ofReal_im]

/-- Every value `loZetaVonMangoldt L A` has nonnegative real part bounded above by `log N(A)`
(`\label{lem:cfh-lo-zeta-vonmangoldt-conductor}`). -/
theorem loZeta_vonMangoldt_re_nonneg (L : Type*) [Field L] [NumberField L]
    (A : (Ideal (𝓞 L))⁰) :
    0 ≤ (loZetaVonMangoldt L A).re ∧
      (loZetaVonMangoldt L A).re ≤ Real.log (Ideal.absNorm (A : Ideal (𝓞 L))) := by
  obtain ⟨r, hr_nn, hr⟩ := exists_nonneg_real_eq_loZeta_vonMangoldt A
  exact ⟨by rwa [hr, Complex.ofReal_re], (Complex.re_le_norm (loZetaVonMangoldt L A)).trans
    (norm_heckeVonMangoldt_le (1 : PrimitiveRayClassCharacter L) A)⟩

private theorem log_four_le_two : Real.log 4 ≤ 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

/-- Universal lower bound on `logConductorHeight 1 0` valid for **every** number field `L`:
`log |d_L| + [L : ℚ] ≤ logConductorHeight 1 0` (`\label{lem:cfh-lo-zeta-vonmangoldt-conductor}`). -/
theorem loZeta_logConductorHeight_zero_ge (L : Type*) [Field L] [NumberField L] :
    Real.log ((NumberField.discr L).natAbs : ℝ) + (Module.finrank ℚ L : ℝ) ≤
      logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 := by
  rw [logConductorHeight_def, analyticConductor_one, abs_zero, zero_add]
  nlinarith [one_lt_log_four, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)]

/-- Universal upper bound on `logConductorHeight 1 0` valid for **every** number field `L`
(both `[L : ℚ] = 1` where `|d_ℚ| = 1` and `[L : ℚ] ≥ 2`):
`logConductorHeight 1 0 ≤ log |d_L| + 2 * [L : ℚ]`
(`\label{lem:cfh-lo-zeta-vonmangoldt-conductor}`). -/
theorem loZeta_logConductorHeight_zero_le (L : Type*) [Field L] [NumberField L] :
    logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤
      Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ) := by
  rw [logConductorHeight_def, analyticConductor_one, abs_zero, zero_add]
  nlinarith [log_four_le_two, Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ L)]

/-- Uniform `(d_L, [L : ℚ], T)` upper bound on `logConductorHeight 1 T` valid for **every** number
field `L` and all `T : ℝ` (`\label{lem:cfh-lo-zeta-vonmangoldt-conductor}`). -/
theorem loZeta_logConductorHeight_le (L : Type*) [Field L] [NumberField L] (T : ℝ) :
    logConductorHeight (1 : PrimitiveRayClassCharacter L) T ≤
      (1 + |T|) * (Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ)) := by
  rw [logConductorHeight_def, analyticConductor_one]
  have hlog4_gt : (1 : ℝ) < Real.log 4 := one_lt_log_four
  have hlog4_le : Real.log 4 ≤ 2 := log_four_le_two
  have hlog_T : Real.log (|T| + 4) ≤ (1 + |T|) * Real.log 4 := by
    have h1 : Real.log (|T| + 4) = Real.log 4 + Real.log (1 + |T| / 4) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1
      ring
    have h2 : Real.log (1 + |T| / 4) ≤ |T| / 4 := by
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |T| / 4 by positivity)]
    rw [h1]
    nlinarith [abs_nonneg T]
  have hd_nn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ L : ℝ) := Nat.cast_nonneg _
  have hmul1 : (Module.finrank ℚ L : ℝ) * Real.log (|T| + 4) ≤
      (Module.finrank ℚ L : ℝ) * ((1 + |T|) * 2) :=
    (mul_le_mul_of_nonneg_left hlog_T hn_nn).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog4_le (by positivity)) hn_nn)
  nlinarith [abs_nonneg T]

end DefinitionsAndConductorBounds

/-! ### 2. Lagarias–Odlyzko unconditional smoothed explicit formula for `-ζ_L' / ζ_L` -/

section ContourExplicitFormula

/-- Compact-support reduction of `loZetaSmoothedSum L ω₁ 4 4 m₂` to the finite sum over
`normBox L ⌊exp(2X)⌋` (`\label{thm:cfh-lo-zeta-explicit-formula}`). -/
theorem loZeta_smoothedSum_eq_sum_normBox (L : Type*) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    loZetaSmoothedSum L ω₁ 4 4 m₂ =
      ∑ A ∈ normBox L (Nat.floor (Real.exp (2 * X))),
        loZetaVonMangoldt L A *
          (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) : ℂ) :=
  tsum_heckeVonMangoldt_mul_pairWeight_eq_sum_normBox (1 : PrimitiveRayClassCharacter L) hω₁ m₂

/-- Exact splitting of `loZetaSmoothedSum L ω₁ 4 4 m₂` into degree-1 split primes and non-degree-1
prime powers (`\label{thm:cfh-lo-zeta-explicit-formula}`). -/
theorem loZeta_smoothedSum_eq_degOne_add_nonDegOne (L : Type*) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    loZetaSmoothedSum L ω₁ 4 4 m₂ =
      loZetaDegOneSmoothedSum L ω₁ m₂ + loZetaNonDegOneSmoothedSum L ω₁ m₂ := by
  rw [loZeta_smoothedSum_eq_sum_normBox L hω₁ m₂]
  exact sum_normBox_eq_degOne_add_nonDegOne _

/-- On `degOneBox L M`, `loZetaDegOneSmoothedSum` evaluates purely over real prime-norm logarithms
`log N(𝔓)` and is real and nonnegative (`\label{thm:cfh-lo-zeta-explicit-formula}`). -/
theorem loZeta_degOneSmoothedSum_eq_sum_log_absNorm (L : Type*) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    let M : ℕ := Nat.floor (Real.exp (2 * (4 * ω₁ + 4 * (m₂ : ℝ))))
    loZetaDegOneSmoothedSum L ω₁ m₂ =
      ((∑ A ∈ degOneBox L M, Real.log (Ideal.absNorm (A : Ideal (𝓞 L))) *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) : ℝ) : ℂ) ∧
      (loZetaDegOneSmoothedSum L ω₁ m₂).im = 0 ∧
      0 ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re := by
  intro M
  have hval : loZetaDegOneSmoothedSum L ω₁ m₂ =
      ((∑ A ∈ degOneBox L M, Real.log (Ideal.absNorm (A : Ideal (𝓞 L))) *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) : ℝ) : ℂ) := by
    dsimp only [loZetaDegOneSmoothedSum, M]
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    obtain ⟨_, hA_prime, _⟩ := mem_degOneBox.mp hA
    let 𝔓 : HeightOneSpectrum (𝓞 L) :=
      ⟨(A : Ideal (𝓞 L)), hA_prime, nonZeroDivisors.coe_ne_zero A⟩
    have hA_pow :
        A = (⟨𝔓.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔓.ne_bot⟩ : (Ideal (𝓞 L))⁰) ^ 1 :=
      Subtype.ext (pow_one (A : Ideal (𝓞 L))).symm
    have hvM : loZetaVonMangoldt L A = (Real.log (Ideal.absNorm (A : Ideal (𝓞 L))) : ℂ) := by
      conv_lhs => rw [hA_pow]
      exact loZeta_vonMangoldt_primePow L 𝔓 le_rfl
    rw [hvM, ← Complex.ofReal_mul]
  refine ⟨hval, by rw [hval, Complex.ofReal_im], ?_⟩
  rw [hval, Complex.ofReal_re]
  exact Finset.sum_nonneg fun A _ ↦ mul_nonneg
    (Real.log_nonneg (Nat.one_le_cast.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)))
    (pairWeight_nonneg hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ _)

/-- Explicit bound on the non-degree-1 prime-power smoothed sum: for `0 < ω₁` and `1 ≤ m₂`, with
`X = 4 * ω₁ + 4 * m₂`, `‖loZetaNonDegOneSmoothedSum L ω₁ m₂‖ ≤ 30 * [L : ℚ] * (X / ω₁) * exp(-X/4)`
(`\label{thm:cfh-lo-zeta-explicit-formula}`). -/
theorem loZeta_norm_nonDegOneSmoothedSum_le (L : Type*) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ‖loZetaNonDegOneSmoothedSum L ω₁ m₂‖ ≤
      30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) := by
  intro X
  dsimp only [loZetaNonDegOneSmoothedSum]
  have htri :
      ‖∑ A ∈ nonDegOneBox L (Nat.floor (Real.exp (2 * X))),
        loZetaVonMangoldt L A *
          (pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) : ℂ)‖ ≤
      ∑ A ∈ nonDegOneBox L (Nat.floor (Real.exp (2 * X))),
        ‖heckeVonMangoldt (1 : PrimitiveRayClassCharacter L) A‖ *
          pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun A _ ↦ ?_)
    have hpw_nn := pairWeight_nonneg hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂
      (Real.log (Ideal.absNorm (A : Ideal (𝓞 L))))
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpw_nn]
    exact le_rfl
  exact htri.trans
    (sum_nonDegOne_norm_heckeVonMangoldt_mul_pairWeight_le (1 : PrimitiveRayClassCharacter L)
      hω₁ hm₂)

/-- Explicit bound on `‖loZetaSmoothedSum L ω₁ 4 4 m₂ - loZetaDegOneSmoothedSum L ω₁ m₂‖`
(`\label{thm:cfh-lo-zeta-explicit-formula}`). -/
theorem loZeta_norm_smoothedSum_sub_degOne_le (L : Type*) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) {m₂ : ℕ} (hm₂ : 1 ≤ m₂) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ‖loZetaSmoothedSum L ω₁ 4 4 m₂ - loZetaDegOneSmoothedSum L ω₁ m₂‖ ≤
      30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) := by
  intro X
  rw [loZeta_smoothedSum_eq_degOne_add_nonDegOne L hω₁ m₂, add_sub_cancel_left]
  exact loZeta_norm_nonDegOneSmoothedSum_le L hω₁ hm₂

/-- **Lagarias–Odlyzko contour-shift explicit formula for `-ζ_L' / ζ_L`** (with explicit pole kernel
`pairKernel ω₁ ω₂ m₁ m₂ 1` and universal `(log |d_L|, [L : ℚ])` dependence valid for all number
fields `L`, `\label{thm:cfh-lo-zeta-explicit-formula}`). -/
theorem loZeta_contourExplicitFormula (L : Type*) [Field L] [NumberField L]
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ} (hm₁ : 4 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ‖loZetaSmoothedSum L ω₁ ω₂ m₁ m₂ - (pairKernel ω₁ ω₂ m₁ m₂ 1 -
      ∑' ρ : ℂ,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℂ) * pairKernel ω₁ ω₂ m₁ m₂ ρ)‖ ≤
      4402 * (Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ)) *
        (1 + (2 / ω₁) ^ m₁) * Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
  have hsm := smoothedExplicitFormula (1 : PrimitiveRayClassCharacter L) hω₁ hω₂ hm₁ hm₂
  have hite : (@ite ℂ ((1 : PrimitiveRayClassCharacter L) = 1) (Classical.propDecidable _) 1 0) =
      pairKernel ω₁ ω₂ m₁ m₂ 1 := by simp only [↓reduceIte, pairKernel_one]
  rw [hite] at hsm
  have h3 : 4402 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤
      4402 * (Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ)) := by
    linarith [loZeta_logConductorHeight_zero_le L]
  exact hsm.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h3 (by positivity)) (Real.exp_pos _).le)

/-- Normalized `1 - ∑' ρ` form of `loZeta_contourExplicitFormula` using `pairKernel_one`
(`\label{thm:cfh-lo-zeta-explicit-formula}`). -/
theorem loZeta_contourExplicitFormula_one (L : Type*) [Field L] [NumberField L]
    {ω₁ ω₂ : ℝ} (hω₁ : 0 < ω₁) (hω₂ : 0 < ω₂) {m₁ m₂ : ℕ} (hm₁ : 4 ≤ m₁) (hm₂ : 1 ≤ m₂) :
    ‖loZetaSmoothedSum L ω₁ ω₂ m₁ m₂ - (1 -
      ∑' ρ : ℂ,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℂ) * pairKernel ω₁ ω₂ m₁ m₂ ρ)‖ ≤
      4402 * (Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ)) *
        (1 + (2 / ω₁) ^ m₁) * Real.exp (-((m₁ : ℝ) * ω₁ + (m₂ : ℝ) * ω₂)) := by
  have h := loZeta_contourExplicitFormula L hω₁ hω₂ hm₁ hm₂
  rwa [pairKernel_one] at h

end ContourExplicitFormula

/-! ### 3. Exceptional-zero isolation and zero-free remainder bounds -/

section ExceptionalZeroIsolation

/-- Exact membership characterization of `loZetaExceptionalZeros L`
(`\label{prop:cfh-lo-zeta-exceptional-set}`). -/
@[scoped simp]
theorem loZeta_mem_exceptionalZeros_iff {L : Type*} [Field L] [NumberField L] {ρ : ℂ} :
    ρ ∈ loZetaExceptionalZeros L ↔
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ ≠ 0 ∧
        1 - ρ.re ≤ 1 / (20000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0) ∧
        ρ.im = 0 := by
  classical
  rw [loZetaExceptionalZeros, Finset.mem_filter, mem_heckeZeroFinset]
  refine ⟨fun ⟨⟨hm, _⟩, hre, him⟩ ↦ ⟨hm, hre, him⟩, fun ⟨hm, hre, him⟩ ↦ ⟨⟨hm, ?_⟩, hre, him⟩⟩
  rw [him, sub_zero, abs_zero]
  norm_num

/-- Every element `ρ ∈ loZetaExceptionalZeros L` is real, lies strictly in `(0, 1)`, and has
simple zero multiplicity `heckeZeroMult 1 ρ = 1`
(`\label{prop:cfh-lo-zeta-exceptional-set}`). -/
theorem loZeta_exceptionalZeros_properties (L : Type*) [Field L] [NumberField L]
    {ρ : ℂ} (hρ : ρ ∈ loZetaExceptionalZeros L) :
    ρ.im = 0 ∧ 0 < ρ.re ∧ ρ.re < 1 ∧
      heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 1 := by
  obtain ⟨hm, hre, him⟩ := loZeta_mem_exceptionalZeros_iff.mp hρ
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_heckeZeroMult_ne_zero (1 : PrimitiveRayClassCharacter L) hm
  exact ⟨him, h0, h1, (heckeZeroMult_one_eq_one_of_zeroFree hm (by rwa [him])).2⟩

/-- At most one exceptional zero exists for any number field `L`:
`(loZetaExceptionalZeros L).card ≤ 1` (`\label{prop:cfh-lo-zeta-exceptional-set}`). -/
theorem loZeta_exceptionalZeros_card_le_one (L : Type*) [Field L] [NumberField L] :
    (loZetaExceptionalZeros L).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun ρ₁ h₁ ρ₂ h₂ ↦ ?_
  obtain ⟨hm₁, hre₁, him₁⟩ := loZeta_mem_exceptionalZeros_iff.mp h₁
  obtain ⟨hm₂, hre₂, him₂⟩ := loZeta_mem_exceptionalZeros_iff.mp h₂
  exact unique_zero_in_zeroFree_heckeL_one hm₁ (by rwa [him₁]) hm₂ (by rwa [him₂])

private theorem fieldHeight_ge_one (L : Type*) [Field L] [NumberField L] :
    (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ) := by
  have hn : (1 : ℝ) ≤ (Module.finrank ℚ L : ℝ) :=
    Nat.one_le_cast.mpr (Module.finrank_pos (R := ℚ) (M := L))
  have hd : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  linarith

private theorem logConductorHeight_zero_le_two_mul_fieldHeight (L : Type*) [Field L]
    [NumberField L] :
    logConductorHeight (1 : PrimitiveRayClassCharacter L) 0 ≤
      2 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) := by
  have hd : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
    Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
  linarith [loZeta_logConductorHeight_zero_le L]

/-- Uniform horizontal zero-free gap for every nontrivial zero `ρ ∉ loZetaExceptionalZeros L`
inside `‖1 - ρ‖ ≤ 2` (`\label{prop:cfh-lo-zeta-exceptional-set}`). -/
theorem loZeta_zeroFree_gap_of_notMem_exceptionalZeros (L : Type*) [Field L] [NumberField L]
    {ρ : ℂ} (hm : heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ ≠ 0)
    (hnot : ρ ∉ loZetaExceptionalZeros L) (hd : ‖(1 : ℂ) - ρ‖ ≤ 2) :
    1 / (40000 * logConductorHeight (1 : PrimitiveRayClassCharacter L) 0) ≤ 1 - ρ.re ∧
      1 / (80000 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ))) ≤
        1 - ρ.re := by
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
  have hL₀_pos : 0 < L₀ := lt_trans zero_lt_one (one_lt_logConductorHeight _ 0)
  have hgap_L₀ : 1 / (40000 * L₀) ≤ 1 - ρ.re := by
    by_cases him : ρ.im = 0
    · have hgt : 1 / (20000 * L₀) < 1 - ρ.re := by
        by_contra hle
        push Not at hle
        exact hnot (loZeta_mem_exceptionalZeros_iff.mpr ⟨hm, hle, him⟩)
      exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hgt.le
    · have hzf := zeroFree_heckeL_one_of_im_ne_zero hm him
      have him_le : |ρ.im| ≤ 2 := by
        have h1 := Complex.abs_im_le_norm ((1 : ℂ) - ρ)
        rw [show ((1 : ℂ) - ρ).im = -ρ.im by simp, abs_neg] at h1
        exact h1.trans hd
      have hL_le : logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im ≤ 2 * L₀ :=
        logConductorHeight_le_two_mul_zero _ him_le
      have hL_pos : 0 < logConductorHeight (1 : PrimitiveRayClassCharacter L) ρ.im :=
        lt_trans zero_lt_one (one_lt_logConductorHeight _ ρ.im)
      exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hzf.le
  refine ⟨hgap_L₀, ?_⟩
  have h2H := logConductorHeight_zero_le_two_mul_fieldHeight L
  exact (one_div_le_one_div_of_le (by positivity) (by linarith)).trans hgap_L₀

/-- **Isolated exceptional-zero explicit formula for `-ζ_L' / ζ_L`** (two-parameter `(ω₁, m₂)`
form, `\label{thm:cfh-lo-zeta-isolated-explicit}`). -/
theorem loZeta_isolatedExplicitFormula (L : Type*) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ)
    (hω₁ : 2232 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) ≤ ω₁)
    (hm₂ : 1 ≤ m₂) :
    let H : ℝ := (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ‖loZetaDegOneSmoothedSum L ω₁ m₂ -
      (1 - ∑ β ∈ loZetaExceptionalZeros L, pairKernel ω₁ 4 4 m₂ β)‖ ≤
      8804 * H * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) +
        30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) +
        12 * Real.exp (-ω₁ / (20000 * H)) +
        (2400 * H / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
  classical
  intro H X
  set L₀ : ℝ := logConductorHeight (1 : PrimitiveRayClassCharacter L) 0
  have hH1 : 1 ≤ H := fieldHeight_ge_one L
  have hL₀_le_2H : L₀ ≤ 2 * H := logConductorHeight_zero_le_two_mul_fieldHeight L
  have hω₁_pos : 0 < ω₁ := by linarith
  have hω₁_L₀ : 1116 * L₀ ≤ ω₁ := by linarith
  have hsum_norm := summable_norm_heckeZeroMult_mul_pairKernel
    (1 : PrimitiveRayClassCharacter L) hω₁_pos (by norm_num : (0 : ℝ) < 4) (by decide : 4 ≤ 4) m₂
  set S_exc : Finset ℂ := loZetaExceptionalZeros L
  have hsplit_z :
      (∑' ρ : ℂ,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ) =
      (∑ β ∈ S_exc, pairKernel ω₁ 4 4 m₂ β) +
        ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
          (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℂ) *
            pairKernel ω₁ 4 4 m₂ ρ.1 := by
    rw [← hsum_norm.of_norm.sum_add_tsum_compl (s := S_exc)]
    congr 1
    exact Finset.sum_congr rfl fun β hβ ↦ by
      rw [(loZeta_exceptionalZeros_properties L hβ).2.2.2, Nat.cast_one, one_mul]
  set δ : ℝ := 1 / (80000 * H)
  have htail_norm :
      ‖∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
        (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℂ) * pairKernel ω₁ 4 4 m₂ ρ.1‖ ≤
      12 * Real.exp (-ω₁ / (20000 * H)) + (2400 * H / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ := by
    have hsum_sub : Summable (fun ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ) ↦
        ‖(heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℂ) * pairKernel ω₁ 4 4 m₂ ρ.1‖) :=
      hsum_norm.comp_injective Subtype.val_injective
    have h1 := (norm_tsum_le_tsum_norm hsum_sub).trans_eq
      (tsum_congr fun ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ) ↦ by rw [norm_mul, Complex.norm_natCast])
    have h2 := tsum_heckeZeroMult_mul_norm_pairKernel_le (K := L) (ω₁ := ω₁) m₂ (δ := δ)
      hω₁_L₀ S_exc (fun ρ hm hnot hd ↦
        (loZeta_zeroFree_gap_of_notMem_exceptionalZeros L hm hnot hd).2)
    have harg : -4 * ω₁ * δ = -ω₁ / (20000 * H) := by
      dsimp only [δ]
      field_simp [show H ≠ 0 by positivity]
      ring
    rw [harg] at h2
    have hfar_le :
        (1200 * L₀ / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤ (2400 * H / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (by linarith) (by positivity)) (by positivity)
    exact h1.trans (h2.trans (by linarith))
  have hcont := loZeta_contourExplicitFormula_one L hω₁_pos (by norm_num : (0 : ℝ) < 4)
    (by decide : 4 ≤ 4) hm₂
  have hX_rew : -(((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4) = -X := by
    dsimp only [X]
    push_cast
    ring
  rw [hX_rew] at hcont
  have hcont_H :
      ‖loZetaSmoothedSum L ω₁ 4 4 m₂ - (1 - ∑' ρ : ℂ,
        (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ)‖ ≤
      8804 * H * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) := by
    have hd_nn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
    have hmul :
        4402 * (Real.log ((NumberField.discr L).natAbs : ℝ) + 2 * (Module.finrank ℚ L : ℝ)) ≤
          8804 * H := by
      dsimp only [H]
      linarith
    exact hcont.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hmul (by positivity)) (Real.exp_pos _).le)
  have hdeg := loZeta_norm_smoothedSum_sub_degOne_le L hω₁_pos hm₂
  set C_err : ℂ := loZetaSmoothedSum L ω₁ 4 4 m₂ - (1 - ∑' ρ : ℂ,
    (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ : ℂ) * pairKernel ω₁ 4 4 m₂ ρ)
  set D_err : ℂ := loZetaSmoothedSum L ω₁ 4 4 m₂ - loZetaDegOneSmoothedSum L ω₁ m₂
  set Z_err : ℂ := ∑' ρ : ((S_exc : Set ℂ)ᶜ : Set ℂ),
    (heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ.1 : ℂ) * pairKernel ω₁ 4 4 m₂ ρ.1
  have hdecomp : loZetaDegOneSmoothedSum L ω₁ m₂ - (1 - ∑ β ∈ S_exc, pairKernel ω₁ 4 4 m₂ β) =
      C_err - D_err - Z_err := by
    dsimp only [C_err, D_err, Z_err]
    rw [hsplit_z]
    ring
  rw [hdecomp]
  linarith [norm_sub_le (C_err - D_err) Z_err, norm_sub_le C_err D_err]

private theorem mul_exp_neg_two_mul_le_one {C A H : ℝ} (hC : 0 ≤ C) (hA : 0 ≤ A) (hH : 1 ≤ H)
    (hCA : C ≤ A ^ 2) : C * H * Real.exp (-(2 * A * H)) ≤ 1 := by
  have hlin : 1 + A * H ≤ Real.exp (A * H) := by linarith [Real.add_one_le_exp (A * H)]
  have hsq : (1 + A * H) ^ 2 ≤ (Real.exp (A * H)) ^ 2 := pow_le_pow_left₀ (by positivity) hlin 2
  have hexp2 : (Real.exp (A * H)) ^ 2 = Real.exp (2 * A * H) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp2] at hsq
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  have hH2 : H ≤ H ^ 2 := by nlinarith
  have h1 : C * H ≤ A ^ 2 * H ^ 2 := by nlinarith
  nlinarith

/-- **Coupled-scale exponential-decay explicit formula for `-ζ_L' / ζ_L`**: whenever `1 ≤ m₂` and
`ω₁ ≥ 2232 * ([L : ℚ] + log |d_L|) + m₂`, the total error between `loZetaDegOneSmoothedSum L ω₁ m₂`
and `1 - ∑_{β ∈ S_exc(L)} pairKernel ω₁ 4 4 m₂ β` is at most
`15 * exp (-m₂ / (20000 * ([L : ℚ] + log |d_L|)))`
(`\label{thm:cfh-lo-zeta-isolated-explicit}`). -/
theorem loZeta_isolatedExplicitFormula_expDecay (L : Type*) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ)
    (hω₁ :
      2232 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) +
        (m₂ : ℝ) ≤ ω₁)
    (hm₂ : 1 ≤ m₂) :
    let H : ℝ := (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)
    ‖loZetaDegOneSmoothedSum L ω₁ m₂ -
      (1 - ∑ β ∈ loZetaExceptionalZeros L, pairKernel ω₁ 4 4 m₂ β)‖ ≤
      15 * Real.exp (-(m₂ : ℝ) / (20000 * H)) := by
  intro H
  have hH1 : 1 ≤ H := fieldHeight_ge_one L
  have hm₂_nn : (0 : ℝ) ≤ (m₂ : ℝ) := Nat.cast_nonneg _
  have hω₁_H : 2232 * H ≤ ω₁ := by linarith
  have hω₁_m : (m₂ : ℝ) ≤ ω₁ := by linarith
  have hω₁_pos : 0 < ω₁ := by linarith
  set X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
  set E : ℝ := Real.exp (-(m₂ : ℝ) / (20000 * H))
  have hE_pos : 0 < E := Real.exp_pos _
  have hexp_m_le_E : Real.exp (-(m₂ : ℝ)) ≤ E := by
    refine Real.exp_le_exp.mpr ?_
    have hdiv := div_le_div_of_nonneg_left hm₂_nn zero_lt_one (by linarith : (1 : ℝ) ≤ 20000 * H)
    rw [neg_div]
    linarith
  have hbase := loZeta_isolatedExplicitFormula L ω₁ m₂ hω₁_H hm₂
  have hT3 : 12 * Real.exp (-ω₁ / (20000 * H)) ≤ 12 * E := by
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num)
    have hdiv : (m₂ : ℝ) / (20000 * H) ≤ ω₁ / (20000 * H) :=
      div_le_div_of_nonneg_right hω₁_m (by positivity)
    rw [neg_div, neg_div]
    linarith
  have hT4 : (2400 * H / ω₁ ^ 4) * (1 / 4 : ℝ) ^ m₂ ≤ E := by
    have hp3 : (2232 : ℝ) ^ 3 ≤ ω₁ ^ 3 := pow_le_pow_left₀ (by norm_num) (by linarith) 3
    have hω4 : 2400 * H ≤ ω₁ ^ 4 := by
      calc 2400 * H ≤ (2232 * H) * (2232 : ℝ) ^ 3 := by nlinarith
        _ ≤ ω₁ * ω₁ ^ 3 := mul_le_mul hω₁_H hp3 (by norm_num) hω₁_pos.le
        _ = ω₁ ^ 4 := by ring
    have hrat : 2400 * H / ω₁ ^ 4 ≤ 1 := (div_le_one (by positivity)).mpr hω4
    have h14_exp : (1 / 4 : ℝ) ≤ Real.exp (-1 : ℝ) := by
      rw [Real.exp_neg]
      have he1 : Real.exp 1 ≤ 4 := (lt_trans Real.exp_one_lt_d9 (by norm_num)).le
      linarith [inv_anti₀ (Real.exp_pos 1) he1]
    have h14_le : (1 / 4 : ℝ) ^ m₂ ≤ E := by
      calc (1 / 4 : ℝ) ^ m₂ ≤ (Real.exp (-1 : ℝ)) ^ m₂ := pow_le_pow_left₀ (by norm_num) h14_exp m₂
        _ = Real.exp (-(m₂ : ℝ)) := by
            rw [← Real.exp_nat_mul]
            congr 1
            ring
        _ ≤ E := hexp_m_le_E
    exact (mul_le_mul hrat h14_le (by positivity) zero_le_one).trans_eq (one_mul E)
  have hT1 : 8804 * H * (1 + (2 / ω₁) ^ 4) * Real.exp (-X) ≤ E := by
    have h2ω : 2 / ω₁ ≤ 1 := (div_le_one hω₁_pos).mpr (by linarith)
    have h1pow : 1 + (2 / ω₁) ^ 4 ≤ 2 := by linarith [pow_le_pow_left₀ (by positivity) h2ω 4]
    have hexp_H := mul_exp_neg_two_mul_le_one (C := 17608) (A := 4464)
      (by norm_num) (by norm_num) hH1 (by norm_num)
    have hexp_split : Real.exp (-X) ≤ Real.exp (-(2 * 4464 * H)) * E := by
      have hX_ge : 8928 * H + (m₂ : ℝ) ≤ X := by
        dsimp only [X]
        linarith
      have hle : Real.exp (-X) ≤ Real.exp (-(2 * 4464 * H)) * Real.exp (-(m₂ : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact hle.trans (mul_le_mul_of_nonneg_left hexp_m_le_E (Real.exp_pos _).le)
    calc 8804 * H * (1 + (2 / ω₁) ^ 4) * Real.exp (-X)
        ≤ (8804 * H * 2) * (Real.exp (-(2 * 4464 * H)) * E) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1pow (by positivity)) hexp_split
            (Real.exp_pos _).le (by positivity)
      _ = (17608 * H * Real.exp (-(2 * 4464 * H))) * E := by ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right hexp_H hE_pos.le
      _ = E := one_mul E
  have hT2 : 30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4) ≤ E := by
    have hXω : X / ω₁ ≤ 8 := by
      rw [div_le_iff₀ hω₁_pos]
      dsimp only [X]
      linarith
    have hd_nn : 0 ≤ Real.log ((NumberField.discr L).natAbs : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero L)))
    have hn_le_H : (Module.finrank ℚ L : ℝ) ≤ H := by
      dsimp only [H]
      linarith
    have hcoef : 30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) ≤ 240 * H := by
      have hX_nn : 0 ≤ X / ω₁ := by
        dsimp only [X]
        positivity
      nlinarith
    have hexp_H2 := mul_exp_neg_two_mul_le_one (C := 240) (A := 1116)
      (by norm_num) (by norm_num) hH1 (by norm_num)
    have hexp_X4 : Real.exp (-X / 4) ≤ Real.exp (-(2 * 1116 * H)) * E := by
      have hX4 : 2232 * H + (m₂ : ℝ) ≤ X / 4 := by
        dsimp only [X]
        linarith
      have hle : Real.exp (-X / 4) ≤ Real.exp (-(2 * 1116 * H)) * Real.exp (-(m₂ : ℝ)) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by linarith)
      exact hle.trans (mul_le_mul_of_nonneg_left hexp_m_le_E (Real.exp_pos _).le)
    calc 30 * (Module.finrank ℚ L : ℝ) * (X / ω₁) * Real.exp (-X / 4)
        ≤ (240 * H) * (Real.exp (-(2 * 1116 * H)) * E) :=
          mul_le_mul hcoef hexp_X4 (Real.exp_pos _).le (by positivity)
      _ = (240 * H * Real.exp (-(2 * 1116 * H))) * E := by ring
      _ ≤ 1 * E := mul_le_mul_of_nonneg_right hexp_H2 hE_pos.le
      _ = E := one_mul E
  exact hbase.trans (by linarith)

end ExceptionalZeroIsolation

/-! ### 4. Unconditional Siegel-inserted smoothed Chebyshev positivity -/

section SiegelSmoothedPositivity

/-- Siegel-inserted lower bound on `1 - ∑_{β ∈ S_exc(L)} pairKernel ω₁ 4 4 m₂ β`
(`\label{thm:cfh-lo-zeta-siegel-positivity}`). -/
theorem loZeta_one_sub_exceptionalSum_re_ge (L : Type*) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁ : 0 < ω₁) (m₂ : ℕ) :
    let H : ℝ := (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)
    (1 - ∑ β ∈ loZetaExceptionalZeros L, pairKernel ω₁ 4 4 m₂ β).im = 0 ∧
      min (1 / 2 : ℝ) (2 * (ω₁ + (m₂ : ℝ)) * Real.exp (-120000050 * H)) ≤
        (1 - ∑ β ∈ loZetaExceptionalZeros L, pairKernel ω₁ 4 4 m₂ β).re := by
  classical
  intro H
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (loZeta_exceptionalZeros_card_le_one L) with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, sub_zero]
    refine ⟨Complex.one_im, ?_⟩
    rw [Complex.one_re]
    exact (min_le_left _ _).trans (by norm_num)
  · obtain ⟨β, hβ_eq⟩ := Finset.card_eq_one.mp h1
    have hβ_mem : β ∈ loZetaExceptionalZeros L := hβ_eq ▸ Finset.mem_singleton_self β
    obtain ⟨him, _, hlt1, hmult1⟩ := loZeta_exceptionalZeros_properties L hβ_mem
    set β₀ : ℝ := β.re
    have hβ_real : β = (β₀ : ℂ) := Complex.ext rfl him
    rw [hβ_eq, Finset.sum_singleton, hβ_real]
    have him_pk := pairKernel_ofReal_im_eq_zero hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ β₀
    refine ⟨by simp [him_pk], ?_⟩
    have hm_nz : heckeZeroMult (1 : PrimitiveRayClassCharacter L) (β₀ : ℂ) ≠ 0 := by
      rw [← hβ_real, hmult1]
      exact one_ne_zero
    have hsiegel := one_sub_siegelZero_ge (K := L) hm_nz
    have hL₀_le_2H := logConductorHeight_zero_le_two_mul_fieldHeight L
    have hgap_H : Real.exp (-120000050 * H) ≤ 1 - β₀ :=
      (Real.exp_le_exp.mpr (by linarith)).trans hsiegel
    have hpk_ge := one_sub_re_pairKernel_ge hω₁ (by norm_num : (0 : ℝ) < 4) 4 m₂ hlt1
    rw [Complex.sub_re, Complex.one_re]
    refine (min_le_min_left (1 / 2 : ℝ) ?_).trans hpk_ge
    have hrew : (((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4) * (1 - β₀) / 2 =
        2 * (ω₁ + (m₂ : ℝ)) * (1 - β₀) := by
      push_cast
      ring
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hgap_H (by positivity)

/-- **Unconditional Siegel-inserted smoothed Chebyshev positivity theorem**: for every number field
`L`, `m₂ ≥ 120000 * ([L : ℚ] + log |d_L|)`, and `ω₁ ≥ max (2232 * H + m₂) (exp (120000050 * H))`,
one has `1 / 4 ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re`
(`\label{thm:cfh-lo-zeta-siegel-positivity}`). -/
theorem loZeta_siegelSmoothedPositivity (L : Type*) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ)
    (hm₂ : 120000 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) ≤
      (m₂ : ℝ))
    (hω₁ : max (2232 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) +
        (m₂ : ℝ))
      (Real.exp (120000050 * ((Module.finrank ℚ L : ℝ) +
        Real.log ((NumberField.discr L).natAbs : ℝ)))) ≤ ω₁) :
    (1 / 4 : ℝ) ≤ (loZetaDegOneSmoothedSum L ω₁ m₂).re := by
  set H : ℝ := (Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)
  have hH1 : 1 ≤ H := fieldHeight_ge_one L
  have hm₂_ge1 : 1 ≤ m₂ := by exact_mod_cast (show (1 : ℝ) ≤ (m₂ : ℝ) by linarith)
  have hω₁_lin : 2232 * H + (m₂ : ℝ) ≤ ω₁ := (le_max_left _ _).trans hω₁
  have hω₁_exp : Real.exp (120000050 * H) ≤ ω₁ := (le_max_right _ _).trans hω₁
  have hω₁_pos : 0 < ω₁ := lt_of_lt_of_le (Real.exp_pos _) hω₁_exp
  have hmain := (loZeta_one_sub_exceptionalSum_re_ge L hω₁_pos m₂).2
  have hmain_half :
      (1 / 2 : ℝ) ≤ (1 - ∑ β ∈ loZetaExceptionalZeros L, pairKernel ω₁ 4 4 m₂ β).re := by
    refine le_trans (le_min le_rfl ?_) hmain
    have hprod : (1 : ℝ) ≤ ω₁ * Real.exp (-120000050 * H) := by
      rw [show -120000050 * H = -(120000050 * H) by ring, Real.exp_neg, ← div_eq_mul_inv,
        one_le_div (Real.exp_pos _)]
      exact hω₁_exp
    linarith [show (0 : ℝ) ≤ (m₂ : ℝ) * Real.exp (-120000050 * H) by positivity]
  have herr := loZeta_isolatedExplicitFormula_expDecay L ω₁ m₂ hω₁_lin hm₂_ge1
  have herr_quarter : 15 * Real.exp (-(m₂ : ℝ) / (20000 * H)) ≤ 1 / 4 := by
    have hdiv : (6 : ℝ) ≤ (m₂ : ℝ) / (20000 * H) := (le_div_iff₀ (by positivity)).mpr (by linarith)
    have h6 : Real.exp (-(m₂ : ℝ) / (20000 * H)) ≤ Real.exp (-6 : ℝ) := by
      rw [neg_div]
      exact Real.exp_le_exp.mpr (by linarith)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hp : (2 : ℝ) ^ (6 : ℕ) ≤ (Real.exp 1) ^ (6 : ℕ) := pow_le_pow_left₀ (by norm_num) he1 6
    rw [← Real.exp_nat_mul] at hp
    norm_num at hp
    have hexp6 : Real.exp (-6 : ℝ) ≤ 1 / 64 := by
      rw [Real.exp_neg]
      linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 64) hp]
    linarith
  have hre_diff :
      |(loZetaDegOneSmoothedSum L ω₁ m₂).re -
        (1 - ∑ β ∈ loZetaExceptionalZeros L, pairKernel ω₁ 4 4 m₂ β).re| ≤ 1 / 4 := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (herr.trans herr_quarter)
  linarith [abs_le.mp hre_diff]

/-- Strict positivity of `(loZetaDegOneSmoothedSum L ω₁ m₂).re` yields a degree-1 split prime ideal
of `𝓞 L` in `[exp X, exp(2X)]` (`\label{thm:cfh-lo-zeta-siegel-positivity}`). -/
theorem loZeta_exists_degOne_prime_of_re_pos (L : Type*) [Field L] [NumberField L]
    {ω₁ : ℝ} (hω₁_pos : 0 < ω₁) (m₂ : ℕ)
    (hpos : 0 < (loZetaDegOneSmoothedSum L ω₁ m₂).re) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ∃ 𝔓 : HeightOneSpectrum (𝓞 L),
      (Ideal.absNorm 𝔓.asIdeal).Prime ∧
        Real.exp X ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧
        (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ Real.exp (2 * X) := by
  intro X
  rw [(loZeta_degOneSmoothedSum_eq_sum_log_absNorm L hω₁_pos m₂).1, Complex.ofReal_re] at hpos
  have hex_A : ∃ A ∈ degOneBox L (Nat.floor (Real.exp (2 * X))),
      Real.log (Ideal.absNorm (A : Ideal (𝓞 L))) *
        pairWeight ω₁ 4 4 m₂ (Real.log (Ideal.absNorm (A : Ideal (𝓞 L)))) ≠ 0 := by
    by_contra hall
    push Not at hall
    rw [Finset.sum_eq_zero hall] at hpos
    linarith
  obtain ⟨A, hA_mem, hA_ne⟩ := hex_A
  obtain ⟨_, hA_prime, hNp⟩ := mem_degOneBox.mp hA_mem
  have hpw_ne := right_ne_zero_of_mul hA_ne
  have hlog_mem : Real.log (Ideal.absNorm (A : Ideal (𝓞 L))) ∈
      Icc (((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4)
        (2 * ((4 : ℕ) : ℝ) * ω₁ + 2 * (m₂ : ℝ) * 4) := by
    by_contra hnot
    exact hpw_ne (pairWeight_eq_zero_of_notMem hω₁_pos (by norm_num : (0 : ℝ) < 4) 4 m₂ hnot)
  have hNA_pos : (0 : ℝ) < (Ideal.absNorm (A : Ideal (𝓞 L)) : ℝ) := Nat.cast_pos.mpr hNp.pos
  have hX1 : ((4 : ℕ) : ℝ) * ω₁ + (m₂ : ℝ) * 4 = X := by
    dsimp only [X]
    push_cast
    ring
  have hX2 : 2 * ((4 : ℕ) : ℝ) * ω₁ + 2 * (m₂ : ℝ) * 4 = 2 * X := by
    dsimp only [X]
    push_cast
    ring
  refine ⟨⟨(A : Ideal (𝓞 L)), hA_prime, nonZeroDivisors.coe_ne_zero A⟩, hNp, ?_, ?_⟩
  · rw [← Real.exp_log hNA_pos]
    exact Real.exp_le_exp.mpr (by linarith [hlog_mem.1])
  · rw [← Real.exp_log hNA_pos]
    exact Real.exp_le_exp.mpr (by linarith [hlog_mem.2])

/-- Unconditional existence of a degree-1 split prime ideal of `𝓞 L` in `[exp X, exp(2X)]` above
the Siegel smoothing threshold (`\label{thm:cfh-lo-zeta-siegel-positivity}`). -/
theorem loZeta_exists_degOne_prime_in_window (L : Type*) [Field L] [NumberField L]
    (ω₁ : ℝ) (m₂ : ℕ)
    (hm₂ : 120000 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) ≤
      (m₂ : ℝ))
    (hω₁ : max (2232 * ((Module.finrank ℚ L : ℝ) + Real.log ((NumberField.discr L).natAbs : ℝ)) +
        (m₂ : ℝ))
      (Real.exp (120000050 * ((Module.finrank ℚ L : ℝ) +
        Real.log ((NumberField.discr L).natAbs : ℝ)))) ≤ ω₁) :
    let X : ℝ := 4 * ω₁ + 4 * (m₂ : ℝ)
    ∃ 𝔓 : HeightOneSpectrum (𝓞 L),
      (Ideal.absNorm 𝔓.asIdeal).Prime ∧
        Real.exp X ≤ (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧
        (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ Real.exp (2 * X) :=
  loZeta_exists_degOne_prime_of_re_pos L
    (lt_of_lt_of_le (Real.exp_pos _) ((le_max_right _ _).trans hω₁)) m₂
    (lt_of_lt_of_le (by norm_num) (loZeta_siegelSmoothedPositivity L ω₁ m₂ hm₂ hω₁))

end SiegelSmoothedPositivity

/-! ### 5. Concrete witnesses: vacuity of `S_exc(ℚ)` and explicit `(4, 1)` & quadratic witnesses -/

section ConcreteWitnesses

private def dirichletEtaTerm (n : ℕ) (s : ℂ) : ℂ :=
  ((2 * (n : ℂ) + 1) ^ (-s)) - ((2 * (n : ℂ) + 2) ^ (-s))

private theorem dirichletEtaTerm_eq_mul_integral (n : ℕ) (s : ℂ) :
    dirichletEtaTerm n s =
      s * ∫ t in (2 * (n : ℝ) + 1)..(2 * (n : ℝ) + 2), (t : ℂ) ^ (-s - 1) := by
  by_cases hs : s = 0
  · subst hs
    simp [dirichletEtaTerm]
  · have hderiv : ∀ t ∈ uIcc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2),
        HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have ht_pos : 0 < t := by linarith [Nat.cast_nonneg (α := ℝ) n, ht.1]
      exact hasDerivAt_ofReal_cpow_const ht_pos.ne' (neg_ne_zero.mpr hs)
    have hcont : ContinuousOn (fun y : ℝ ↦ -s * (y : ℂ) ^ (-s - 1))
        (uIcc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2)) := by
      intro t ht
      rw [uIcc_of_le (by linarith)] at ht
      have ht_pos : 0 < t := by linarith [Nat.cast_nonneg (α := ℝ) n, ht.1]
      have hc : ContinuousAt (fun y : ℝ ↦ (y : ℂ) ^ (-s - 1)) t :=
        ContinuousAt.cpow Complex.continuous_ofReal.continuousAt continuousAt_const
          (Or.inl (by simpa using ht_pos))
      exact (continuousAt_const.mul hc).continuousWithinAt
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
    have hcast1 : (((2 * (n : ℝ) + 1 : ℝ) : ℂ)) = 2 * (n : ℂ) + 1 := by
      push_cast
      ring
    have hcast2 : (((2 * (n : ℝ) + 2 : ℝ) : ℂ)) = 2 * (n : ℂ) + 2 := by
      push_cast
      ring
    have hint' : -s * ∫ y in (2 * (n : ℝ) + 1)..(2 * (n : ℝ) + 2), (y : ℂ) ^ (-s - 1) =
        (2 * (n : ℂ) + 2) ^ (-s) - (2 * (n : ℂ) + 1) ^ (-s) := by
      rw [← intervalIntegral.integral_const_mul, hint, hcast1, hcast2]
    rw [dirichletEtaTerm]
    linear_combination hint'

private theorem norm_dirichletEtaTerm_le {δ M : ℝ} (hδ : 0 < δ) (hM : 0 ≤ M)
    (n : ℕ) {s : ℂ} (hs_re : δ ≤ s.re) (hs_norm : ‖s‖ ≤ M) :
    ‖dirichletEtaTerm n s‖ ≤ M * (((n : ℝ) + 1) ^ (-(1 + δ))) := by
  rw [dirichletEtaTerm_eq_mul_integral n s, norm_mul]
  have hn_pos : (0 : ℝ) < 2 * (n : ℝ) + 1 := by positivity
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hpt : ∀ t ∈ uIoc (2 * (n : ℝ) + 1) (2 * (n : ℝ) + 2),
      ‖(t : ℂ) ^ (-s - 1)‖ ≤ ((n : ℝ) + 1) ^ (-(1 + δ)) := by
    intro t ht
    rw [uIoc_of_le (by linarith)] at ht
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (lt_trans hn_pos ht.1),
      show (-s - 1).re = -s.re - 1 by simp]
    have ht_ge1 : 1 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) n, ht.1]
    exact (Real.rpow_le_rpow_of_exponent_le ht_ge1 (by linarith)).trans
      (Real.rpow_le_rpow_of_nonpos hn1_pos
        (by linarith [Nat.cast_nonneg (α := ℝ) n, ht.1]) (by linarith))
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [show (2 * (n : ℝ) + 2) - (2 * (n : ℝ) + 1) = 1 by ring, abs_one, mul_one] at hint_le
  exact mul_le_mul hs_norm hint_le (norm_nonneg _) hM

private theorem summable_shifted_rpow_neg {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-(1 + α))) := by
  have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-(1 + α))) :=
    Real.summable_nat_rpow.mpr (by linarith)
  refine ((summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-(1 + α))) 1).mpr h1).congr fun n ↦ ?_
  push_cast
  rfl

private theorem differentiableOn_dirichletEta :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' n : ℕ, dirichletEtaTerm n s) {s : ℂ | 0 < s.re} := by
  intro z₀ hz₀
  change 0 < z₀.re at hz₀
  set r : ℝ := z₀.re / 2
  have hr_pos : 0 < r := half_pos hz₀
  have hsum_u : Summable (fun n : ℕ ↦ (‖z₀‖ + r) * (((n : ℝ) + 1) ^ (-(1 + r)))) :=
    (summable_shifted_rpow_neg hr_pos).mul_left (‖z₀‖ + r)
  have hterm_diff : ∀ n : ℕ,
      DifferentiableOn ℂ (fun s : ℂ ↦ dirichletEtaTerm n s) (Metric.ball z₀ r) := by
    intro n s _
    have hc1 : (2 * (n : ℂ) + 1) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 1 ≠ 0)
    have hc2 : (2 * (n : ℂ) + 2) ≠ 0 := by exact_mod_cast (by omega : 2 * n + 2 ≠ 0)
    exact ((differentiableAt_id.neg.const_cpow (Or.inl hc1)).sub
      (differentiableAt_id.neg.const_cpow (Or.inl hc2))).differentiableWithinAt
  have hB_le : ∀ (n : ℕ) (w : ℂ), w ∈ Metric.ball z₀ r →
      ‖dirichletEtaTerm n w‖ ≤ (‖z₀‖ + r) * (((n : ℝ) + 1) ^ (-(1 + r))) := by
    intro n w hw
    rw [Metric.mem_ball, Complex.dist_eq] at hw
    have h := Complex.abs_re_le_norm (w - z₀)
    rw [show (w - z₀).re = w.re - z₀.re by simp] at h
    have hw_re : r ≤ w.re := by linarith [abs_le.mp (h.trans hw.le), show r = z₀.re / 2 from rfl]
    exact norm_dirichletEtaTerm_le hr_pos (by positivity) n hw_re
      (by linarith [norm_sub_norm_le w z₀])
  have hdiff_B := differentiableOn_tsum_of_summable_norm hsum_u hterm_diff Metric.isOpen_ball hB_le
  exact ((hdiff_B z₀ (Metric.mem_ball_self hr_pos)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr_pos))).differentiableWithinAt

private theorem dirichletEta_eq_dedekindZeta_rat_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    (1 - (2 : ℂ) ^ (1 - s)) * dedekindZeta ℚ s = ∑' n : ℕ, dirichletEtaTerm n s := by
  have hconv : Summable (fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ s) :=
    Complex.summable_one_div_nat_cpow.mpr hs
  let f : ℕ → ℂ := fun m ↦ (((m + 1 : ℕ) : ℂ) ^ (-s))
  have hded : dedekindZeta ℚ s = ∑' m : ℕ, f m := by
    rw [dedekindZeta_eq_LSeries_dedekindZetaCoeff, LSeries]
    have hsum0 : Summable (LSeries.term (fun n : ℕ ↦ (dedekindZetaCoeff ℚ n : ℂ)) s) := by
      refine hconv.congr fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn
        simp only [LSeries.term_zero, Nat.cast_zero,
          Complex.zero_cpow (Complex.ne_zero_of_one_lt_re hs), div_zero]
      · simp only [LSeries.term_of_ne_zero hn, dedekindZetaCoeff_rat, Nat.cast_one]
    rw [hsum0.tsum_eq_zero_add, LSeries.term_zero, zero_add]
    exact tsum_congr fun m ↦ by
      dsimp only [f]
      rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m), dedekindZetaCoeff_rat, Nat.cast_one,
        one_div, ← Complex.cpow_neg]
  rw [hded]
  have hf_sum : Summable f :=
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℂ) / (n : ℂ) ^ s) 1).mpr hconv).congr fun m ↦ by
      dsimp only [f]
      rw [one_div, ← Complex.cpow_neg]
  have hi_even : Function.Injective (fun n : ℕ ↦ 2 * n) := fun a b (h : 2 * a = 2 * b) ↦ by omega
  have hi_odd : Function.Injective (fun n : ℕ ↦ 2 * n + 1) :=
    fun a b (h : 2 * a + 1 = 2 * b + 1) ↦ by omega
  have heven : Summable (fun n : ℕ ↦ f (2 * n)) := hf_sum.comp_injective hi_even
  have hodd : Summable (fun n : ℕ ↦ f (2 * n + 1)) := hf_sum.comp_injective hi_odd
  have hsplit := (tsum_even_add_odd (f := f) heven hodd).symm
  have h2pow : (2 : ℂ) ^ (1 - s) * (∑' m : ℕ, f m) = 2 * ∑' n : ℕ, f (2 * n + 1) := by
    rw [← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    dsimp only [f]
    have h1s : (2 : ℂ) ^ (1 - s) = 2 * (2 : ℂ) ^ (-s) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ two_ne_zero, Complex.cpow_one]
    have hmul : (2 : ℂ) ^ (-s) * (((n + 1 : ℕ) : ℂ) ^ (-s)) = (((2 * (n + 1) : ℕ) : ℂ) ^ (-s)) := by
      have hcast : ((2 * (n + 1) : ℕ) : ℂ) = ((2 : ℝ) : ℂ) * (((n + 1 : ℕ) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast, Complex.mul_cpow_ofReal_nonneg (by norm_num) (Nat.cast_nonneg _) (-s)]
      push_cast
      rfl
    have hidx : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    rw [h1s, mul_assoc, hmul, hidx]
  have hsub_eq : (1 - (2 : ℂ) ^ (1 - s)) * (∑' m : ℕ, f m) =
      (∑' n : ℕ, f (2 * n)) - (∑' n : ℕ, f (2 * n + 1)) := by
    calc (1 - (2 : ℂ) ^ (1 - s)) * (∑' m : ℕ, f m)
        = (∑' m : ℕ, f m) - (2 : ℂ) ^ (1 - s) * (∑' m : ℕ, f m) := by ring
      _ = ((∑' n : ℕ, f (2 * n)) + (∑' n : ℕ, f (2 * n + 1))) -
            2 * (∑' n : ℕ, f (2 * n + 1)) := by rw [h2pow, hsplit]
      _ = (∑' n : ℕ, f (2 * n)) - (∑' n : ℕ, f (2 * n + 1)) := by ring
  rw [hsub_eq, ← heven.tsum_sub hodd]
  refine tsum_congr fun n ↦ ?_
  dsimp only [f, dirichletEtaTerm]
  have hc1 : ((2 * n + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + 1 := by
    push_cast
    ring
  have hc2 : ((2 * n + 1 + 1 : ℕ) : ℂ) = 2 * (n : ℂ) + 2 := by
    push_cast
    ring
  rw [hc1, hc2]

/-- The completed Dedekind zeta function of `ℚ` (`entireHeckeL 1`) has **no real zeros**:
`heckeZeroMult (1 : PrimitiveRayClassCharacter ℚ) (σ : ℂ) = 0` for all `σ : ℝ`
(`\label{prop:cfh-lo-zeta-witnesses}`). -/
theorem loZeta_heckeZeroMult_rat_ofReal_eq_zero (σ : ℝ) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter ℚ) (σ : ℂ) = 0 := by
  by_contra hm
  obtain ⟨h0, h1⟩ := re_mem_Ioo_of_heckeZeroMult_ne_zero (1 : PrimitiveRayClassCharacter ℚ) hm
  simp only [Complex.ofReal_re] at h0 h1
  set U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  let F : ℂ → ℂ := fun s ↦ (1 - (2 : ℂ) ^ (1 - s)) * heckeLReg1 ℚ s
  let G : ℂ → ℂ := fun s ↦ (s - 1) * ∑' n : ℕ, dirichletEtaTerm n s
  have hF_diff : DifferentiableOn ℂ F U := by
    intro s hs
    have hs_pos : 0 < s.re := hs
    have hs_ne0 : s ≠ 0 := fun h ↦ by simp [h] at hs_pos
    have h1f : DifferentiableAt ℂ (fun z : ℂ ↦ 1 - (2 : ℂ) ^ (1 - z)) s :=
      (differentiableAt_const 1).sub
        (((differentiableAt_const 1).sub differentiableAt_id).const_cpow (Or.inl two_ne_zero))
    have h2f : DifferentiableAt ℂ (heckeLReg1 ℚ) s := by
      rw [show heckeLReg1 ℚ = fun z : ℂ ↦
          entireHeckeL (1 : PrimitiveRayClassCharacter ℚ) z / z *
            (analyticConductor (1 : PrimitiveRayClassCharacter ℚ) : ℂ) ^ (-(z / 2)) *
            (heckeGammaFactor (1 : PrimitiveRayClassCharacter ℚ) z)⁻¹ from funext heckeLReg1_def]
      have hD_ne : (analyticConductor (1 : PrimitiveRayClassCharacter ℚ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (analyticConductor_pos _).ne'
      exact (((differentiable_entireHeckeL _ s).div differentiableAt_id hs_ne0).mul
        ((differentiableAt_id.div_const 2).neg.const_cpow (Or.inl hD_ne))).mul
        (differentiable_inv_heckeGammaFactor _ s)
    exact (h1f.mul h2f).differentiableWithinAt
  have hG_diff : DifferentiableOn ℂ G U :=
    (differentiableOn_id.sub (differentiableOn_const 1)).mul differentiableOn_dirichletEta
  have h2U : (2 : ℂ) ∈ U := by
    change (0 : ℝ) < (2 : ℂ).re
    norm_num
  have hev : F =ᶠ[𝓝 (2 : ℂ)] G := by
    have hopen1 : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
    change 1 < z.re at hz
    have hz0 : z ≠ 0 := fun h ↦ by
      rw [h, Complex.zero_re] at hz
      linarith
    have hz1 : z ≠ 1 := fun h ↦ by
      rw [h, Complex.one_re] at hz
      linarith
    dsimp only [F, G]
    have hreg_eq : heckeLReg1 ℚ z = (z - 1) * dedekindZeta ℚ z := by
      rw [heckeLReg1_def, entireHeckeL_one_eq_mul_completedHeckeL hz0 hz1]
      have hcancel :
          z * (z - 1) * completedHeckeL (1 : PrimitiveRayClassCharacter ℚ) z / z *
            (analyticConductor (1 : PrimitiveRayClassCharacter ℚ) : ℂ) ^ (-(z / 2)) *
            (heckeGammaFactor (1 : PrimitiveRayClassCharacter ℚ) z)⁻¹ =
          (z - 1) * heckeL (1 : PrimitiveRayClassCharacter ℚ) z := by
        rw [heckeL_def]
        field_simp [hz0]
      rw [hcancel, heckeL_eq_heckeLSeries _ hz, heckeLSeries_one]
    rw [hreg_eq, ← dirichletEta_eq_dedekindZeta_rat_of_one_lt_re hz]
    ring
  have hFG_σ : F (σ : ℂ) = G (σ : ℂ) :=
    (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hG_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt 0).isPreconnected h2U hev h0
  have hF0 : F (σ : ℂ) = 0 := by
    dsimp only [F]
    rw [heckeLReg1_def, (heckeZeroMult_ne_zero_iff _ _).mp hm, zero_div, zero_mul, zero_mul,
      mul_zero]
  have hsum_σ : Summable (fun n : ℕ ↦ dirichletEtaTerm n (σ : ℂ)) := by
    refine Summable.of_norm_bounded
      ((summable_shifted_rpow_neg (half_pos h0)).mul_left |σ|) fun n ↦ ?_
    have hre_half : σ / 2 ≤ ((σ : ℂ)).re := by
      rw [Complex.ofReal_re]
      linarith
    exact norm_dirichletEtaTerm_le (half_pos h0) (abs_nonneg σ) n hre_half
      (by simp [Complex.norm_real])
  have hterm_re : ∀ n : ℕ,
      (dirichletEtaTerm n (σ : ℂ)).re = (2 * (n : ℝ) + 1) ^ (-σ) - (2 * (n : ℝ) + 2) ^ (-σ) :=
    fun n ↦ by
      dsimp only [dirichletEtaTerm]
      have hcast1 : (2 * (n : ℂ) + 1) = ((2 * (n : ℝ) + 1 : ℝ) : ℂ) := by
        push_cast
        ring
      have hcast2 : (2 * (n : ℂ) + 2) = ((2 * (n : ℝ) + 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [hcast1, hcast2, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity),
        ← Complex.ofReal_cpow (by positivity), ← Complex.ofReal_sub, Complex.ofReal_re]
  have hterm_nn : ∀ n : ℕ, 0 ≤ (dirichletEtaTerm n (σ : ℂ)).re := fun n ↦ by
    rw [hterm_re n]
    have hle : (2 * (n : ℝ) + 2) ^ (-σ) ≤ (2 * (n : ℝ) + 1) ^ (-σ) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    linarith
  have hterm0_pos : 0 < (dirichletEtaTerm 0 (σ : ℂ)).re := by
    rw [hterm_re 0]
    simp only [Nat.cast_zero, mul_zero, zero_add, Real.one_rpow]
    have hlt := Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith : -σ < (0 : ℝ))
    rw [Real.rpow_zero] at hlt
    linarith
  have hhas := Complex.reCLM.hasSum hsum_σ.hasSum
  simp only [Complex.reCLM_apply] at hhas
  have hre_sum : 0 < (∑' n : ℕ, dirichletEtaTerm n (σ : ℂ)).re := by
    rw [← hhas.tsum_eq]
    exact lt_of_lt_of_le hterm0_pos (hhas.summable.le_tsum 0 fun k _ ↦ hterm_nn k)
  have heta_ne : (∑' n : ℕ, dirichletEtaTerm n (σ : ℂ)) ≠ 0 := fun h ↦
    lt_irrefl (0 : ℝ) (by rwa [h, Complex.zero_re] at hre_sum)
  exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h1.ne)) heta_ne (hFG_σ.symm.trans hF0)

/-- The exceptional zero set `loZetaExceptionalZeros ℚ` is unconditionally empty
(`\label{prop:cfh-lo-zeta-witnesses}`). -/
@[simp]
theorem loZeta_exceptionalZeros_rat : loZetaExceptionalZeros ℚ = ∅ := by
  ext ρ
  simp only [loZeta_mem_exceptionalZeros_iff, Finset.notMem_empty, iff_false, not_and]
  intro hm _ him
  have hreal : ρ = (ρ.re : ℂ) := Complex.ext rfl him
  rw [hreal] at hm
  exact hm (loZeta_heckeZeroMult_rat_ofReal_eq_zero ρ.re)

/-- Exceptional-zero-free explicit formula on `ℚ`: since `loZetaExceptionalZeros ℚ = ∅`, for all
`1 ≤ m₂` and `ω₁ ≥ 2232 + m₂`, `‖loZetaDegOneSmoothedSum ℚ ω₁ m₂ - 1‖ ≤ 15 * exp(-m₂ / 20000)`
(`\label{prop:cfh-lo-zeta-witnesses}`). -/
theorem loZeta_isolatedExplicitFormula_rat (ω₁ : ℝ) (m₂ : ℕ)
    (hω₁ : 2232 + (m₂ : ℝ) ≤ ω₁) (hm₂ : 1 ≤ m₂) :
    ‖loZetaDegOneSmoothedSum ℚ ω₁ m₂ - 1‖ ≤ 15 * Real.exp (-(m₂ : ℝ) / 20000) := by
  have hH_rat : (Module.finrank ℚ ℚ : ℝ) + Real.log ((NumberField.discr ℚ).natAbs : ℝ) = 1 := by
    rw [Module.finrank_self, NumberField.discr_rat]
    norm_num
  have hω₁' :
      2232 * ((Module.finrank ℚ ℚ : ℝ) + Real.log ((NumberField.discr ℚ).natAbs : ℝ)) +
        (m₂ : ℝ) ≤ ω₁ := by
    rwa [hH_rat, mul_one]
  simpa only [loZeta_exceptionalZeros_rat, Finset.sum_empty, sub_zero, hH_rat, mul_one] using
    loZeta_isolatedExplicitFormula_expDecay ℚ ω₁ m₂ hω₁' hm₂

/-- Explicit positivity witness for `pairKernel` and the Dedekind zeta smoothed sums at
`(ω₁, m₂) = (4, 1)` on every number field `L` (`\label{prop:cfh-lo-zeta-witnesses}`). -/
theorem loZeta_pairKernel_four_one_pos (L : Type*) [Field L] [NumberField L] (β : ℝ) :
    pairKernel 4 4 4 1 1 = 1 ∧
      (pairKernel 4 4 4 1 (β : ℂ)).im = 0 ∧
      0 < (pairKernel 4 4 4 1 (β : ℂ)).re ∧
      0 ≤ (loZetaSmoothedSum L 4 4 4 1).re ∧
      0 ≤ (loZetaDegOneSmoothedSum L 4 1).re ∧
      0 ≤ (loZetaNonDegOneSmoothedSum L 4 1).re := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hdeg_nn := (loZeta_degOneSmoothedSum_eq_sum_log_absNorm L h4 1).2.2
  have hnon_nn : 0 ≤ (loZetaNonDegOneSmoothedSum L 4 1).re := by
    dsimp only [loZetaNonDegOneSmoothedSum]
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun A _ ↦ ?_
    rw [Complex.mul_re, loZeta_vonMangoldt_im_eq_zero, Complex.ofReal_re, Complex.ofReal_im,
      mul_zero, sub_zero]
    exact mul_nonneg (loZeta_vonMangoldt_re_nonneg L A).1 (pairWeight_nonneg h4 h4 4 1 _)
  have hsm_nn : 0 ≤ (loZetaSmoothedSum L 4 4 4 1).re := by
    rw [loZeta_smoothedSum_eq_degOne_add_nonDegOne L h4 1, Complex.add_re]
    linarith
  exact ⟨pairKernel_one 4 4 4 1, pairKernel_ofReal_im_eq_zero h4 h4 4 1 β,
    pairKernel_ofReal_re_pos h4 h4 4 1 β, hsm_nn, hdeg_nn, hnon_nn⟩

/-- Support, envelope, and strict nonvanishing witness for `pairWeight 4 4 4 1` on `[20, 40]`
(`\label{prop:cfh-lo-zeta-witnesses}`). -/
theorem loZeta_pairWeight_four_one_exists_pos :
    (∀ u : ℝ, u ∉ Icc (20 : ℝ) 40 → pairWeight 4 4 4 1 u = 0) ∧
      (∀ u : ℝ, pairWeight 4 4 4 1 u ≤ (1 / 4 : ℝ) * Real.exp (-u)) ∧
      ∃ u ∈ Icc (20 : ℝ) 40, 0 < pairWeight 4 4 4 1 u := by
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hsupp : ∀ u : ℝ, u ∉ Icc (20 : ℝ) 40 → pairWeight 4 4 4 1 u = 0 := by
    intro u hu
    have hIcc : Icc (((4 : ℕ) : ℝ) * 4 + ((1 : ℕ) : ℝ) * 4)
        (2 * ((4 : ℕ) : ℝ) * 4 + 2 * ((1 : ℕ) : ℝ) * 4) = Icc (20 : ℝ) 40 := by
      congr 1
      · norm_num
      · norm_num
    exact pairWeight_eq_zero_of_notMem h4 h4 4 1 (by rwa [hIcc])
  have henv : ∀ u : ℝ, pairWeight 4 4 4 1 u ≤ (1 / 4 : ℝ) * Real.exp (-u) := fun u ↦ by
    simpa [one_div] using pairWeight_le h4 h4 (m₁ := 4) (m₂ := 1) (by decide) le_rfl u
  refine ⟨hsupp, henv, ?_⟩
  by_contra hnone
  push Not at hnone
  have hall0 : ∀ u : ℝ, pairWeight 4 4 4 1 u = 0 := fun u ↦ by
    by_cases hu : u ∈ Icc (20 : ℝ) 40
    · exact le_antisymm (hnone u hu) (pairWeight_nonneg h4 h4 4 1 u)
    · exact hsupp u hu
  let G : ℝ → ℂ := fun w ↦ pairKernel 4 4 4 1 (1 + ((2 * Real.pi * w : ℝ) : ℂ) * I)
  have hG_cont : Continuous G :=
    (differentiable_pairKernel h4 h4 4 1).continuous.comp (continuous_const.add
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const))
  have hG_int : Integrable G :=
    ((integrable_pairKernel_vertical h4 h4 (m₁ := 4) (m₂ := 1) (by decide) 1).comp_mul_left'
      (show (2 * Real.pi : ℝ) ≠ 0 by positivity)).congr
      (Filter.Eventually.of_forall fun w ↦ by simp [G])
  have hFG_zero : 𝓕 G = 0 := by
    funext u
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hmellin := pairWeight_eq_mellin_integral h4 h4 (m₁ := 4) (m₂ := 1) (by decide) le_rfl 1 u
    rw [hall0 u, Complex.ofReal_zero] at hmellin
    let H_t : ℝ → ℂ := fun t ↦
      pairKernel 4 4 4 1 (((1 : ℝ) : ℂ) + (t : ℂ) * I) * Complex.exp (-((t : ℂ) * I) * (u : ℂ))
    have hchange : ∫ w : ℝ, Complex.exp (((-2 * Real.pi * w * u : ℝ) : ℂ) * I) • G w =
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H_t t := by
      have hrew : (fun w : ℝ ↦ Complex.exp (((-2 * Real.pi * w * u : ℝ) : ℂ) * I) • G w) =
          fun w : ℝ ↦ H_t ((2 * Real.pi) * w) := by
        funext w
        simp only [G, H_t, smul_eq_mul, Complex.ofReal_one]
        rw [mul_comm]
        congr 2
        push_cast
        ring
      rw [hrew, Measure.integral_comp_mul_left H_t (2 * Real.pi), abs_inv,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), Complex.real_smul]
      push_cast
      rfl
    have hint0 : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H_t t = 0 := by
      have hmul := congrArg (Complex.exp (u : ℂ) * ·) hmellin.symm
      rw [mul_zero, mul_left_comm, ← integral_const_mul] at hmul
      have hcongr : ∫ t : ℝ, H_t t = ∫ t : ℝ, Complex.exp (u : ℂ) *
          (pairKernel 4 4 4 1 (((1 : ℝ) : ℂ) + (t : ℂ) * I) *
            Complex.exp (-(((1 : ℝ) : ℂ) + (t : ℂ) * I) * (u : ℂ))) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only [H_t]
        have hexp :
            Complex.exp (u : ℂ) * Complex.exp (-(((1 : ℝ) : ℂ) + (t : ℂ) * I) * (u : ℂ)) =
              Complex.exp (-((t : ℂ) * I) * (u : ℂ)) := by
          rw [← Complex.exp_add]
          congr 1
          push_cast
          ring
        rw [← hexp]
        ring
      rw [hcongr]
      exact hmul
    rw [hchange, hint0, Pi.zero_apply]
  have hFG_int : Integrable (𝓕 G) := by
    rw [hFG_zero]
    exact integrable_zero _ _ _
  have hinv := congrFun (hG_cont.fourierInv_fourier_eq hG_int hFG_int) 0
  rw [hFG_zero, Real.fourierInv_eq'] at hinv
  simp only [Pi.zero_apply, smul_zero, integral_zero] at hinv
  have hG0 : G 0 = 1 := by simp [G, pairKernel_one]
  exact one_ne_zero (hG0.symm.trans hinv.symm)

/-- Concrete quadratic number field witness on `CyclotomicField 4 ℚ` (`ℚ(i)`, degree `2`,
discriminant magnitude `4`) inhabiting the conductor pinch, exceptional-set bound, and Siegel
smoothed positivity simultaneously (`\label{prop:cfh-lo-zeta-witnesses}`). -/
theorem loZeta_cyclotomicFour_conductor_and_positivity (ω₁ : ℝ) (m₂ : ℕ)
    (hm₂ : 120000 * (2 + Real.log 4) ≤ (m₂ : ℝ))
    (hω₁ : max (2232 * (2 + Real.log 4) + (m₂ : ℝ))
      (Real.exp (120000050 * (2 + Real.log 4))) ≤ ω₁) :
    logConductorHeight (1 : PrimitiveRayClassCharacter (CyclotomicField 4 ℚ)) 0 =
        3 * Real.log 4 ∧
      Real.log 4 + 2 ≤
        logConductorHeight (1 : PrimitiveRayClassCharacter (CyclotomicField 4 ℚ)) 0 ∧
      logConductorHeight (1 : PrimitiveRayClassCharacter (CyclotomicField 4 ℚ)) 0 ≤
        Real.log 4 + 4 ∧
      (loZetaExceptionalZeros (CyclotomicField 4 ℚ)).card ≤ 1 ∧
      (1 / 4 : ℝ) ≤ (loZetaDegOneSmoothedSum (CyclotomicField 4 ℚ) ω₁ m₂).re := by
  have _ : IsCyclotomicExtension {4} ℚ (CyclotomicField 4 ℚ) :=
    CyclotomicField.isCyclotomicExtension 4 ℚ
  have hdeg : Module.finrank ℚ (CyclotomicField 4 ℚ) = 2 := by
    rw [IsCyclotomicExtension.finrank (CyclotomicField 4 ℚ)
      (Polynomial.cyclotomic.irreducible_rat (by decide : 0 < 4))]
    decide
  have hdiscr : (NumberField.discr (CyclotomicField 4 ℚ)).natAbs = 4 :=
    NumberField.WorkedExamples.natAbs_discr_cyclotomicField_four
  have hcond :
      logConductorHeight (1 : PrimitiveRayClassCharacter (CyclotomicField 4 ℚ)) 0 =
        3 * Real.log 4 := by
    rw [logConductorHeight_def, analyticConductor_one, hdiscr, hdeg, abs_zero, zero_add]
    push_cast
    ring
  have hge := loZeta_logConductorHeight_zero_ge (CyclotomicField 4 ℚ)
  have hle := loZeta_logConductorHeight_zero_le (CyclotomicField 4 ℚ)
  rw [hdiscr, hdeg] at hge hle
  push_cast at hge hle
  have hH_eq :
      (Module.finrank ℚ (CyclotomicField 4 ℚ) : ℝ) +
        Real.log ((NumberField.discr (CyclotomicField 4 ℚ)).natAbs : ℝ) = 2 + Real.log 4 := by
    rw [hdeg, hdiscr]
    push_cast
    rfl
  exact ⟨hcond, hge, by linarith, loZeta_exceptionalZeros_card_le_one (CyclotomicField 4 ℚ),
    loZeta_siegelSmoothedPositivity (CyclotomicField 4 ℚ) ω₁ m₂ (by rwa [hH_eq]) (by rwa [hH_eq])⟩

end ConcreteWitnesses

/-! ### 6. Sharpness of smoothing order `m₁ ≥ 2` -/

section SmoothingOrderSharpness

/-- Divergence of the shifted harmonic series `∑_{n ≥ 0} 1 / (n + 1)`
(`\label{thm:cfh-lo-zeta-smoothing-sharpness}`). -/
theorem loZeta_not_summable_harmonic_shift :
    ¬ Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) := by
  intro hsum
  have hsum' : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ)) :=
    hsum.congr fun n ↦ by
      push_cast
      rfl
  exact Real.not_summable_one_div_natCast
    ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) 1).mp hsum')

/-- Exact modulus of the single-box (`m₁ = 1`) Laplace–Mellin factor `mellinBox ω` at the vertical
resonant sample heights `t_n = π * (2n + 1) / ω`:
`‖mellinBox ω (i t_n)‖ = 2 / (π * (2n + 1))`
(`\label{thm:cfh-lo-zeta-smoothing-sharpness}`). -/
theorem loZeta_norm_mellinBox_sample {ω : ℝ} (hω : 0 < ω) (n : ℕ) :
    ‖mellinBox ω (((Real.pi * (2 * (n : ℝ) + 1) / ω : ℝ) : ℂ) * I)‖ =
      2 / (Real.pi * (2 * (n : ℝ) + 1)) := by
  set t : ℝ := Real.pi * (2 * (n : ℝ) + 1) / ω
  set s : ℂ := (t : ℂ) * I
  have ht_pos : 0 < t := by
    dsimp only [t]
    positivity
  have hs_ne : s ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr ht_pos.ne') I_ne_zero
  rw [mellinBox_eq_intervalIntegral hω s]
  have hderiv : ∀ x ∈ uIcc ω (2 * ω),
      HasDerivAt (fun y : ℝ ↦ Complex.exp (s * (y : ℂ)) / s) (Complex.exp (s * (x : ℂ))) x := by
    intro x _
    have h1 : HasDerivAt (fun y : ℝ ↦ s * (y : ℂ)) s x := by
      simpa using ((hasDerivAt_id x).ofReal_comp).const_mul s
    simpa [mul_div_cancel_right₀ _ hs_ne] using h1.cexp.div_const s
  have hcont : Continuous (fun y : ℝ ↦ Complex.exp (s * (y : ℂ))) :=
    Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable ω (2 * ω))]
  have hexp1 : Complex.exp (s * (ω : ℂ)) = -1 := by
    have harg : s * (ω : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ) * I) + (Real.pi : ℂ) * I := by
      dsimp only [s, t]
      have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω.ne'
      push_cast
      field_simp [hωc]
    rw [harg, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]
  have hexp2 : Complex.exp (s * ((2 * ω : ℝ) : ℂ)) = 1 := by
    have h2 : s * ((2 * ω : ℝ) : ℂ) = (s * (ω : ℂ)) + (s * (ω : ℂ)) := by
      push_cast
      ring
    rw [h2, Complex.exp_add, hexp1]
    norm_num
  rw [hexp2, hexp1, show (1 : ℂ) / s - (-1 : ℂ) / s = (2 : ℂ) / s by ring,
    norm_mul, norm_inv, norm_div, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hω]
  have hnorm_s : ‖s‖ = t := by
    dsimp only [s]
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos ht_pos]
  rw [hnorm_s]
  dsimp only [t]
  field_simp [hω.ne', Real.pi_pos.ne']

/-- **Sharpness of `m₁ ≥ 2` (`m₁ = 1` divergence)**: for every `0 < ω`, the single-box vertical
sample sequence `n ↦ ‖mellinBox ω (i t_n)‖` fails to be summable
(`\label{thm:cfh-lo-zeta-smoothing-sharpness}`). -/
theorem loZeta_not_summable_mellinBox_order_one {ω : ℝ} (hω : 0 < ω) :
    ¬ Summable
      (fun n : ℕ ↦ ‖mellinBox ω (((Real.pi * (2 * (n : ℝ) + 1) / ω : ℝ) : ℂ) * I)‖) := by
  intro hsum
  have hcomp : Summable (fun n : ℕ ↦ (1 / Real.pi) * ((1 : ℝ) / ((n : ℝ) + 1))) := by
    refine hsum.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [loZeta_norm_mellinBox_sample hω n]
    have hden : Real.pi * (2 * (n : ℝ) + 1) ≤ Real.pi * (2 * ((n : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
    calc (1 / Real.pi) * ((1 : ℝ) / ((n : ℝ) + 1))
        = 2 / (Real.pi * (2 * ((n : ℝ) + 1))) := by
            field_simp [Real.pi_pos.ne', show (n : ℝ) + 1 ≠ 0 by positivity]
      _ ≤ 2 / (Real.pi * (2 * (n : ℝ) + 1)) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) :=
    (hcomp.mul_left Real.pi).congr fun n ↦ by field_simp [Real.pi_pos.ne']
  exact loZeta_not_summable_harmonic_shift hharm

/-- Vertical convergence dichotomy: `∑_{n ≥ 0} 1 / (n + 1)^{m₁}` converges if and only if
`2 ≤ m₁`, and whenever `2 ≤ m₁`, `t ↦ pairKernel ω₁ ω₂ m₁ m₂ (σ + i t)` is Lebesgue integrable on
`ℝ` (`\label{thm:cfh-lo-zeta-smoothing-sharpness}`). -/
theorem loZeta_summable_vertical_iff_two_le (m₁ : ℕ) :
    (Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ m₁) ↔ 2 ≤ m₁) ∧
      (2 ≤ m₁ →
        ∀ {ω₁ ω₂ : ℝ}, 0 < ω₁ → 0 < ω₂ → ∀ (m₂ : ℕ) (σ : ℝ),
          Integrable (fun t : ℝ ↦ pairKernel ω₁ ω₂ m₁ m₂ ((σ : ℂ) + (t : ℂ) * I))) := by
  refine ⟨?_, fun hm₁ ω₁ ω₂ hω₁ hω₂ m₂ σ ↦ integrable_pairKernel_vertical hω₁ hω₂ hm₁ σ⟩
  constructor
  · intro hsum
    by_contra hlt
    interval_cases m₁
    · simp only [pow_zero, div_one] at hsum
      exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hsum.tendsto_atTop_zero)
    · simp only [pow_one] at hsum
      exact loZeta_not_summable_harmonic_shift hsum
  · intro hm₁
    have hp := Real.summable_one_div_nat_pow.mpr (by omega : 1 < m₁)
    refine ((summable_nat_add_iff (f := fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ m₁) 1).mpr hp).congr
      fun n ↦ ?_
    push_cast
    rfl

end SmoothingOrderSharpness

end NumberField.StarkLagarias

end
