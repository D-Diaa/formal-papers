/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.Chebotarev.ArtinBridge
public import PaperLib.NumberTheory.RiemannHypothesis.Dedekind
public import TauCeti.NumberTheory.LFunctions.DedekindZeta.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.NumberTheory.Chebyshev
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Meromorphic.Continuation
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Trivial
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat
import TauCeti.NumberTheory.NumberField.RamifiedPrimes
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-!
# Shifted Mellin Explicit Formula and GRH Zero Confinement

This module establishes, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
the analytic ingredients for the conditional Lagarias–Odlyzko effective Chebotarev bound:

1. **Analytic identification and GRH zero confinement**:
   `heckeL_one_eq_dedekindZetaC` identifies `heckeL (1 : PrimitiveRayClassCharacter K)` with
   `dedekindZetaC K` on `ℂ \ {0, 1}`, and `heckeZeroMult_eq_zero_of_ne_half_of_riemannHypothesis`
   confines all nontrivial zeros of `primitiveArtinCharacter E L χ` to `Re ρ = 1 / 2` under
   `NumberField.RiemannHypothesis L`.
2. **Shifted Mellin kernel and explicit formula**:
   translating `pairWeight 1 1 4 1` to `[t₀ + 5, t₀ + 10]` gives `shiftedWeight`,
   `chebShiftedKernel`, and `smoothedShiftedExplicitFormula` with contour error
   `74802 * logConductorHeight ψ 0 * exp (-(t₀ + 5))`.
3. **Non-degree-1 prime-power bound**:
   `sum_nonDegOne_norm_heckeVonMangoldt_mul_shiftedWeight_le` bounds the non-degree-1
   prime-power contribution in `nonDegOneBox` by `691 * [E : ℚ] * exp (-t₀ / 2)`.

## Main declarations

- `NumberField.Chebotarev.heckeL_one_eq_dedekindZetaC`
- `NumberField.Chebotarev.heckeZeroMult_one_eq_zero_of_ne_half_of_riemannHypothesis`
- `NumberField.Chebotarev.heckeZeroMult_eq_zero_of_ne_half_of_riemannHypothesis`
- `NumberField.Chebotarev.shiftedWeight`
- `NumberField.Chebotarev.shiftedWeight_def`
- `NumberField.Chebotarev.shiftedWeight_nonneg`
- `NumberField.Chebotarev.shiftedWeight_eq_zero_of_notMem`
- `NumberField.Chebotarev.shiftedWeight_le_exp_shift`
- `NumberField.Chebotarev.chebShiftedKernel`
- `NumberField.Chebotarev.chebShiftedKernel_def`
- `NumberField.Chebotarev.chebShiftedKernel_one`
- `NumberField.Chebotarev.norm_chebShiftedKernel_le_near`
- `NumberField.Chebotarev.summable_norm_heckeZeroMult_mul_chebShiftedKernel`
- `NumberField.Chebotarev.smoothedShiftedExplicitFormula`
- `NumberField.Chebotarev.tsum_heckeVonMangoldt_mul_shiftedWeight_eq_sum_normBox`
- `NumberField.Chebotarev.sum_nonDegOne_norm_heckeVonMangoldt_mul_shiftedWeight_le`
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Metric NumberField
open NumberField.InfinitePlace Set Topology TauCeti TauCeti.ClassFieldTheory
open TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped ComplexConjugate nonZeroDivisors NumberField

namespace NumberField.Chebotarev

/-! ### 1. Identification of `heckeL 1` with `dedekindZetaC` and GRH zero confinement -/

/-- Analytic continuation identifies `heckeL (1 : PrimitiveRayClassCharacter K)` with
`dedekindZetaC K` on `ℂ \ {0, 1}`. -/
theorem heckeL_one_eq_dedekindZetaC {K : Type*} [Field K] [NumberField K] {s : ℂ}
    (hs0 : s ≠ 0) (hs1 : s ≠ 1) :
    heckeL (1 : PrimitiveRayClassCharacter K) s = dedekindZetaC K s := by
  let g : ℂ → ℂ := fun z ↦
    entireHeckeL (1 : PrimitiveRayClassCharacter K) z * (z * (z - 1))⁻¹ *
      (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ^ (-(z / 2)) *
      (heckeGammaFactor (1 : PrimitiveRayClassCharacter K) z)⁻¹
  have hD_ne : (analyticConductor (1 : PrimitiveRayClassCharacter K) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (analyticConductor_pos _).ne'
  have hg_eq : ∀ {z : ℂ}, z ≠ 0 → z ≠ 1 →
      g z = heckeL (1 : PrimitiveRayClassCharacter K) z := fun {z} hz0 hz1 ↦ by
    dsimp only [g]; rw [heckeL_def, entireHeckeL_one_eq_mul_completedHeckeL hz0 hz1]
    field_simp [hz0, sub_ne_zero.mpr hz1]
  have meroOfDiff : ∀ {f : ℂ → ℂ}, Differentiable ℂ f → Meromorphic f := fun hf ↦
    meromorphicOn_univ.mp (hf.differentiableOn.analyticOnNhd isOpen_univ).meromorphicOn
  have hg_mero : Meromorphic g :=
    (((meroOfDiff (differentiable_entireHeckeL _)).mul
      (meroOfDiff (differentiable_id.mul (differentiable_id.sub_const (1 : ℂ)))).inv).mul
      (meroOfDiff ((differentiable_id.div_const 2).neg.const_cpow (Or.inl hD_ne)))).mul
      (meroOfDiff (differentiable_inv_heckeGammaFactor _))
  have hg_an : AnalyticOnNhd ℂ g ({z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1}) :=
    DifferentiableOn.analyticOnNhd (fun z ⟨hz0, hz1⟩ ↦
      ((((differentiable_entireHeckeL _ z).mul
        ((differentiableAt_id.mul (differentiableAt_id.sub_const (1 : ℂ))).inv
          (mul_ne_zero hz0 (sub_ne_zero.mpr hz1)))).mul
        (((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl hD_ne) (x := z))).mul
        (differentiable_inv_heckeGammaFactor _ z)).differentiableWithinAt)
      (isOpen_ne.inter isOpen_ne)
  have hga : AnalyticOnNhd ℂ g {z : ℂ | 1 < z.re} := hg_an.mono fun z hz ↦
    ⟨fun h ↦ by simp [h] at hz; norm_num at hz, fun h ↦ by simp [h] at hz⟩
  have hgf : EqOn g (NumberField.dedekindZeta K) {z : ℂ | 1 < z.re} := fun z hz ↦ by
    rw [hg_eq (fun h ↦ by simp [h] at hz; norm_num at hz) (fun h ↦ by simp [h] at hz),
      heckeL_eq_heckeLSeries _ hz, heckeLSeries_one]
  rw [← hg_eq hs0 hs1, dedekindZetaC_def]
  exact (TauCeti.meromorphicContinuation_apply hg_mero hga hgf (hg_an s ⟨hs0, hs1⟩)).symm

/-- Under `NumberField.RiemannHypothesis L`, the trivial Hecke L-function
`heckeL (1 : PrimitiveRayClassCharacter L)` has no nontrivial zeros off `Re ρ = 1 / 2`. -/
theorem heckeZeroMult_one_eq_zero_of_ne_half_of_riemannHypothesis {L : Type*}
    [Field L] [NumberField L] (hGRH : NumberField.RiemannHypothesis L) {ρ : ℂ}
    (hre : ρ.re ≠ 1 / 2) :
    heckeZeroMult (1 : PrimitiveRayClassCharacter L) ρ = 0 := by
  by_cases hstrip : 0 < ρ.re ∧ ρ.re < 1
  · have hρ0 : ρ ≠ 0 := fun h ↦ by simp [h] at hstrip
    have hρ1 : ρ ≠ 1 := fun h ↦ by simp [h] at hstrip
    have hL_an : AnalyticAt ℂ (heckeL (1 : PrimitiveRayClassCharacter L)) ρ :=
      (DifferentiableOn.analyticOnNhd (s := {z : ℂ | z ≠ 0} ∩ {z : ℂ | z ≠ 1})
        (fun z hz ↦ (differentiableAt_heckeL_one hz.1 hz.2).differentiableWithinAt)
        (isOpen_ne.inter isOpen_ne)) ρ ⟨hρ0, hρ1⟩
    have hord0 := hL_an.analyticOrderAt_eq_zero.mpr (by
      rw [heckeL_one_eq_dedekindZetaC hρ0 hρ1]
      exact fun hz ↦ hre (hGRH ρ hstrip.1 hstrip.2 hz))
    rw [analyticOrderAt_heckeL_eq_heckeZeroMult _ hstrip.1 hstrip.2] at hord0
    exact Nat.cast_injective hord0
  · by_contra hne; exact hstrip (re_mem_Ioo_of_heckeZeroMult_ne_zero _ hne)

/-- Under `NumberField.RiemannHypothesis L` for a finite abelian extension `L / E`, every
character factor `primitiveArtinCharacter E L χ` has no zeros off `Re ρ = 1 / 2`. -/
theorem heckeZeroMult_eq_zero_of_ne_half_of_riemannHypothesis {E L : Type}
    [Field E] [NumberField E] [Field L] [NumberField L] [Algebra E L] [IsAbelianGalois E L]
    (hGRH : NumberField.RiemannHypothesis L) (χ : (L ≃ₐ[E] L) →* ℂˣ)
    {ρ : ℂ} (hre : ρ.re ≠ 1 / 2) :
    heckeZeroMult (primitiveArtinCharacter E L χ) ρ = 0 := by
  have hL0 := heckeZeroMult_one_eq_zero_of_ne_half_of_riemannHypothesis hGRH hre
  rw [heckeZeroMult_one_eq_sum_primitiveArtinCharacter (E := E) (L := L) ρ] at hL0
  exact Finset.sum_eq_zero_iff.mp hL0 χ (Finset.mem_univ χ)

/-! ### 2. Shifted Mellin kernel and explicit formula -/

/-- Shifted smooth Mellin weight `exp (-t₀) * pairWeight 1 1 4 1 (u - t₀)` supported on
`[t₀ + 5, t₀ + 10]`. -/
def shiftedWeight (t₀ u : ℝ) : ℝ := Real.exp (-t₀) * pairWeight 1 1 4 1 (u - t₀)

/-- Defining formula for `shiftedWeight`. -/
theorem shiftedWeight_def (t₀ u : ℝ) :
    shiftedWeight t₀ u = Real.exp (-t₀) * pairWeight 1 1 4 1 (u - t₀) := by
  unfold shiftedWeight; rfl

/-- Shifted Mellin transform kernel `exp (t₀ (s - 1)) * pairKernel 1 1 4 1 s`. -/
def chebShiftedKernel (t₀ : ℝ) (s : ℂ) : ℂ :=
  Complex.exp ((t₀ : ℂ) * (s - 1)) * pairKernel 1 1 4 1 s

/-- Defining formula for `chebShiftedKernel`. -/
theorem chebShiftedKernel_def (t₀ : ℝ) (s : ℂ) :
    chebShiftedKernel t₀ s = Complex.exp ((t₀ : ℂ) * (s - 1)) * pairKernel 1 1 4 1 s := by
  unfold chebShiftedKernel; rfl

/-- Nonnegativity of `shiftedWeight`. -/
theorem shiftedWeight_nonneg (t₀ u : ℝ) : 0 ≤ shiftedWeight t₀ u :=
  mul_nonneg (Real.exp_pos _).le (pairWeight_nonneg (by norm_num) (by norm_num) 4 1 (u - t₀))

/-- Vanishing of `shiftedWeight t₀ u` outside `[t₀ + 5, t₀ + 10]`. -/
theorem shiftedWeight_eq_zero_of_notMem {t₀ u : ℝ} (hu : u ∉ Icc (t₀ + 5) (t₀ + 10)) :
    shiftedWeight t₀ u = 0 := by
  rw [shiftedWeight_def, pairWeight_eq_zero_of_notMem (by norm_num) (by norm_num) 4 1 (fun hm ↦ by
    norm_num at hm; exact hu ⟨by linarith [hm.1], by linarith [hm.2]⟩), mul_zero]

/-- Upper bound `shiftedWeight t₀ u ≤ exp (-(t₀ + 5))`. -/
theorem shiftedWeight_le_exp_shift (t₀ u : ℝ) :
    shiftedWeight t₀ u ≤ Real.exp (-(t₀ + 5)) := by
  by_cases hu : u ∈ Icc (t₀ + 5) (t₀ + 10)
  · have h1 := pairWeight_le (ω₁ := 1) (ω₂ := 1) (m₁ := 4) (m₂ := 1)
      (by norm_num) (by norm_num) (by decide) (by decide) (u - t₀)
    calc shiftedWeight t₀ u
        = Real.exp (-t₀) * pairWeight 1 1 4 1 (u - t₀) := shiftedWeight_def t₀ u
      _ ≤ Real.exp (-t₀) * (1⁻¹ * Real.exp (-(u - t₀))) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = Real.exp (-u) := by rw [inv_one, one_mul, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(t₀ + 5)) := Real.exp_le_exp.mpr (by linarith [hu.1])
  · rw [shiftedWeight_eq_zero_of_notMem hu]; exact (Real.exp_pos _).le

/-- Value of `chebShiftedKernel` at `s = 1`. -/
theorem chebShiftedKernel_one (t₀ : ℝ) : chebShiftedKernel t₀ 1 = 1 := by
  simp [chebShiftedKernel_def, pairKernel_one]

private theorem differentiable_chebShiftedKernel (t₀ : ℝ) :
    Differentiable ℂ (chebShiftedKernel t₀) :=
  (Complex.differentiable_exp.comp
    ((differentiable_const _).mul (differentiable_id.sub (differentiable_const 1)))).mul
    (differentiable_pairKernel (by norm_num) (by norm_num) 4 1)

private theorem norm_exp_shift_mul_sub_one (t₀ : ℝ) (s : ℂ) :
    ‖Complex.exp ((t₀ : ℂ) * (s - 1))‖ = Real.exp (t₀ * (s.re - 1)) := by
  rw [Complex.norm_exp]; congr 1; simp

private theorem norm_chebShiftedKernel_zero_le (t₀ : ℝ) :
    ‖chebShiftedKernel t₀ 0‖ ≤ Real.exp (-(t₀ + 5)) := by
  have hpk := norm_pairKernel_le_exp (ω₁ := 1) (ω₂ := 1) (by norm_num) (by norm_num) 4 1
    (s := 0) (by simp); norm_num at hpk
  rw [chebShiftedKernel_def, norm_mul, norm_exp_shift_mul_sub_one]
  refine (mul_le_mul_of_nonneg_left hpk (Real.exp_pos _).le).trans_eq ?_
  rw [show t₀ * ((0 : ℂ).re - 1) = -t₀ by simp, ← Real.exp_add]; congr 1; ring

/-- Critical-strip kernel estimate `‖chebShiftedKernel t₀ s‖ ≤ exp (-((t₀ + 4)(1 - Re s))) *
(2 / ‖1 - s‖)^4` for `Re s ≤ 1` and `s ≠ 1`. -/
theorem norm_chebShiftedKernel_le_near (t₀ : ℝ) {s : ℂ} (hs : s.re ≤ 1) (hne : s ≠ 1) :
    ‖chebShiftedKernel t₀ s‖ ≤
      Real.exp (-((t₀ + 4) * (1 - s.re))) * (2 / ‖1 - s‖) ^ 4 := by
  have hpk := norm_pairKernel_le_near (ω₁ := 1) (ω₂ := 1) (by norm_num) (by norm_num) 4 1 hs hne
  norm_num at hpk; rw [chebShiftedKernel_def, norm_mul, norm_exp_shift_mul_sub_one]
  refine (mul_le_mul_of_nonneg_left hpk (Real.exp_pos _).le).trans_eq ?_
  rw [← mul_assoc, ← Real.exp_add]; congr 2; ring

private theorem norm_chebShiftedKernel_le_horiz {t₀ : ℝ} (ht₀ : 0 ≤ t₀) {s : ℂ}
    (hs : s.re ≤ 2) (him : s.im ≠ 0) :
    ‖chebShiftedKernel t₀ s‖ ≤ Real.exp t₀ * (2 * Real.exp 2) ^ 4 * Real.exp 2 / |s.im| ^ 4 := by
  rw [chebShiftedKernel_def, norm_mul, norm_exp_shift_mul_sub_one]
  have hpk := norm_pairKernel_le_horiz (ω₁ := 1) (ω₂ := 1) (by norm_num) (by norm_num) 4 1 hs him
  exact (mul_le_mul (Real.exp_le_exp.mpr (mul_le_of_le_one_right ht₀ (by linarith))) hpk
    (norm_nonneg _) (Real.exp_pos _).le).trans_eq (by norm_num; ring)

private theorem norm_chebShiftedKernel_neg_half_le (t₀ t : ℝ) :
    ‖chebShiftedKernel t₀ ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤
      Real.exp (-(3 / 2 : ℝ) * (t₀ + 5)) * 68 * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
  have hpk := norm_pairKernel_neg_half_le (ω₁ := 1) (ω₂ := 1)
    (by norm_num) (by norm_num) (by decide : 3 ≤ 4) 1 t
  norm_num at hpk
  rw [chebShiftedKernel_def, norm_mul, norm_exp_shift_mul_sub_one,
    show ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I) = -(1 / 2 : ℂ) + (t : ℂ) * I by norm_num]
  have hre : (-(1 / 2 : ℂ) + (t : ℂ) * I).re - 1 = -(3 / 2 : ℝ) := by simp; norm_num
  have hexp_eq : Real.exp (t₀ * ((-(1 / 2 : ℂ) + (t : ℂ) * I).re - 1)) * Real.exp (-(15 / 2)) =
      Real.exp (-(3 / 2 : ℝ) * (t₀ + 5)) := by
    rw [hre, ← Real.exp_add]; congr 1; ring
  calc Real.exp (t₀ * ((-(1 / 2 : ℂ) + (t : ℂ) * I).re - 1)) *
        ‖pairKernel 1 1 4 1 (-(1 / 2 : ℂ) + (t : ℂ) * I)‖
      ≤ Real.exp (t₀ * ((-(1 / 2 : ℂ) + (t : ℂ) * I).re - 1)) *
          (Real.exp (-(15 / 2)) * 68 * ((1 + |t|)⁻¹ * (1 + t ^ 2)⁻¹)) :=
        mul_le_mul_of_nonneg_left hpk (Real.exp_pos _).le
    _ = (Real.exp (t₀ * ((-(1 / 2 : ℂ) + (t : ℂ) * I).re - 1)) * Real.exp (-(15 / 2))) *
          68 * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
        rw [mul_inv]; ring
    _ = Real.exp (-(3 / 2 : ℝ) * (t₀ + 5)) * 68 * ((1 + t ^ 2) * (1 + |t|))⁻¹ := by
        rw [hexp_eq]

private theorem integrable_chebShiftedKernel_vertical (t₀ σ : ℝ) :
    Integrable (fun t : ℝ ↦ chebShiftedKernel t₀ ((σ : ℂ) + (t : ℂ) * I)) := by
  refine ((integrable_pairKernel_vertical (ω₁ := 1) (ω₂ := 1) (by norm_num) (by norm_num)
      (m₂ := 1) (by decide : 2 ≤ 4) σ).norm.const_mul (Real.exp (t₀ * (σ - 1)))).mono'
    ((differentiable_chebShiftedKernel t₀).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun t ↦ by
      rw [chebShiftedKernel_def, norm_mul, norm_exp_shift_mul_sub_one]; simp)

private theorem shiftedWeight_log_eq_mellin_integral (t₀ σ : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (shiftedWeight t₀ (Real.log n) : ℂ) = ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, chebShiftedKernel t₀ ((σ : ℂ) + (t : ℂ) * I) *
        ((n : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I))⁻¹ := by
  have hmul := congrArg (fun z : ℂ ↦ (Real.exp (-t₀) : ℂ) * z) (pairWeight_eq_mellin_integral
    (ω₁ := 1) (ω₂ := 1) (by norm_num) (by norm_num) (by decide : 2 ≤ 4) (by decide : 1 ≤ 1)
    σ (Real.log n - t₀))
  rw [show (Real.exp (-t₀) : ℂ) * (pairWeight 1 1 4 1 (Real.log n - t₀) : ℂ) =
      (shiftedWeight t₀ (Real.log n) : ℂ) from by rw [shiftedWeight_def, Complex.ofReal_mul],
    mul_left_comm, ← integral_const_mul] at hmul
  rw [hmul]; refine congrArg _ (integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_))
  set s : ℂ := (σ : ℂ) + (t : ℂ) * I
  have hexp : (Real.exp (-t₀) : ℂ) * Complex.exp (-s * ((Real.log n - t₀ : ℝ) : ℂ)) =
      Complex.exp ((t₀ : ℂ) * (s - 1)) * Complex.exp (-s * (Real.log n : ℂ)) := by
    rw [Complex.ofReal_exp, Complex.ofReal_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcpow : ((n : ℂ) ^ s)⁻¹ = Complex.exp (-s * (Real.log n : ℂ)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)), ← Complex.exp_neg,
      ← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_pos.mpr (by omega)).le]
    congr 1; ring
  dsimp only
  rw [hcpow, ← mul_assoc, mul_comm _ (pairKernel _ _ _ _ _), mul_assoc, hexp,
    chebShiftedKernel_def]
  ring

/-- Absolute summability of the zero sum `ρ ↦ m_ψ(ρ) * chebShiftedKernel t₀ ρ` for `0 ≤ t₀`. -/
theorem summable_norm_heckeZeroMult_mul_chebShiftedKernel {K : Type*}
    [Field K] [NumberField K] (ψ : PrimitiveRayClassCharacter K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    Summable (fun ρ : ℂ ↦ ‖(heckeZeroMult ψ ρ : ℂ) * chebShiftedKernel t₀ ρ‖) := by
  refine Summable.of_norm_bounded (summable_norm_heckeZeroMult_mul_pairKernel ψ
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1) (by decide : 4 ≤ 4) 1) fun ρ ↦ ?_
  rw [norm_norm]
  by_cases hzm : heckeZeroMult ψ ρ = 0
  · rw [hzm]; simp
  · have hexp : Real.exp (t₀ * (ρ.re - 1)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonneg_of_nonpos ht₀
        (by linarith [(re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hzm).2]))
    rw [chebShiftedKernel_def, ← mul_assoc, norm_mul, norm_mul, norm_exp_shift_mul_sub_one,
      Complex.norm_natCast]
    simpa [norm_mul, Complex.norm_natCast] using mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) (norm_nonneg _)

private theorem norm_idealTerm_two_add_mul_I {K : Type*} [Field K] [NumberField K]
    (g : IdealArithmeticFunction K) (A : (Ideal (𝓞 K))⁰) (t : ℝ) :
    ‖idealTerm K g ((2 : ℂ) + (t : ℂ) * I) A‖ = ‖idealTerm K g (2 : ℂ) A‖ := by
  have hpos : (0 : ℝ) < Ideal.absNorm (A : Ideal (𝓞 K)) :=
    Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A)
  rw [idealTerm_def, idealTerm_def, norm_div, norm_div, ← Complex.ofReal_natCast,
    Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.norm_cpow_eq_rpow_re_of_pos hpos]; simp

private theorem summable_idealTerm_vonMangoldt_two {K : Type*} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) :
    Summable (idealTerm K
      ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform (2 : ℂ)) :=
  IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform (by
    simpa using idealAbscissaOfAbsConv_lt_re_of_bounded
      (f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) (s := (2 : ℂ))
      (fun A ↦ by
        rw [UnitaryIdealWeight.toIdealArithmeticFunction_apply]
        exact ψ.character.toUnitaryIdealWeight.norm_le_one A) (by simp))

private theorem tsum_heckeVonMangoldt_mul_shiftedWeight_eq_integral {K : Type*}
    [Field K] [NumberField K] (ψ : PrimitiveRayClassCharacter K) (t₀ : ℝ) :
    (∑' A : (Ideal (𝓞 K))⁰,
      heckeVonMangoldt ψ A *
        (shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) : ℂ)) =
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (-logDeriv (heckeL ψ) ((2 : ℂ) + (t : ℂ) * I)) *
        chebShiftedKernel t₀ ((2 : ℂ) + (t : ℂ) * I) := by
  set f := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
  have _ : Countable (Ideal (𝓞 K))⁰ := Function.Injective.countable
    (β := Σ n : ℕ, ↥(normFiber K n))
    (f := fun A ↦ ⟨Ideal.absNorm (A : Ideal (𝓞 K)), ⟨A, (mem_normFiber K).mpr rfl⟩⟩)
    fun _ _ hAB ↦ congrArg (fun p : Σ n : ℕ, ↥(normFiber K n) ↦ (p.2 : (Ideal (𝓞 K))⁰)) hAB
  let F : (Ideal (𝓞 K))⁰ → ℝ → ℂ := fun A t ↦
    idealTerm K f.vonMangoldtTransform ((2 : ℂ) + (t : ℂ) * I) A *
      chebShiftedKernel t₀ ((2 : ℂ) + (t : ℂ) * I)
  have hF_norm : ∀ A t, ‖F A t‖ = ‖idealTerm K f.vonMangoldtTransform (2 : ℂ) A‖ *
      ‖chebShiftedKernel t₀ ((2 : ℂ) + (t : ℂ) * I)‖ := fun A t ↦ by
    dsimp only [F]; rw [norm_mul, norm_idealTerm_two_add_mul_I]
  have hF_int : ∀ A, Integrable (F A) := fun A ↦ by
    have hne : ((Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ)) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A).ne'
    have hcont : Continuous (F A) := by
      dsimp only [F]; simp_rw [idealTerm_def]
      exact (continuous_const.div (Continuous.const_cpow
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)) (Or.inl hne))
        fun _ ↦ by rw [Ne, Complex.cpow_eq_zero_iff]; exact fun h ↦ hne h.1).mul
        ((differentiable_chebShiftedKernel t₀).continuous.comp
          (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    exact ((integrable_chebShiftedKernel_vertical t₀ 2).norm.const_mul
      ‖idealTerm K f.vonMangoldtTransform (2 : ℂ) A‖).mono'
      hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun t ↦ (hF_norm A t).le)
  have hswap := (integral_tsum_of_summable_integral_norm hF_int (by
    simp_rw [hF_norm, integral_const_mul]
    exact (summable_idealTerm_vonMangoldt_two ψ).norm.mul_right _)).symm
  simp_rw [show ∀ t : ℝ, ∑' A : (Ideal (𝓞 K))⁰, F A t =
      (-logDeriv (heckeL ψ) ((2 : ℂ) + (t : ℂ) * I)) *
        chebShiftedKernel t₀ ((2 : ℂ) + (t : ℂ) * I) from fun t ↦ by
      dsimp only [F]; rw [tsum_mul_right, logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ (by simp),
        neg_neg]] at hswap
  rw [hswap, ← tsum_mul_left]; refine tsum_congr fun A ↦ ?_
  rw [shiftedWeight_log_eq_mellin_integral t₀ 2 (Ideal.absNorm_pos_of_nonZeroDivisors A),
    show (fun t : ℝ ↦ F A t) = fun t : ℝ ↦ heckeVonMangoldt ψ A *
      (chebShiftedKernel t₀ (((2 : ℝ) : ℂ) + (t : ℂ) * I) *
        (((Ideal.absNorm (A : Ideal (𝓞 K)) : ℂ) ^ (((2 : ℝ) : ℂ) + (t : ℂ) * I))⁻¹)) from
      funext fun t ↦ by
        dsimp only [F, f]; rw [heckeVonMangoldt_def, idealTerm_def, div_eq_mul_inv]
        push_cast; ring,
    integral_const_mul]; ring

private theorem logConductorHeight_le_one_add_abs_mul_zero {K : Type*} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) (t : ℝ) :
    logConductorHeight ψ t ≤ (1 + |t|) * logConductorHeight ψ 0 := by
  have hlog_le : Real.log (|t| + 4) ≤ (1 + |t|) * Real.log 4 := by
    rw [show |t| + 4 = 4 * (1 + |t| / 4) by ring, Real.log_mul (by norm_num) (by positivity)]
    have h2 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + |t| / 4 by positivity)
    nlinarith [one_lt_log_four, abs_nonneg t]
  have hD_nn := Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
  have hn_nn : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
  rw [logConductorHeight_def, logConductorHeight_def, abs_zero, zero_add]
  nlinarith [abs_nonneg t]

private theorem tendsto_horiz_shifted_integral_zero {K : Type*} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (tseq : ℕ → ℝ) (k : ℝ)
    (ht_pos : ∀ n : ℕ, (n : ℝ) + 1 ≤ |tseq n|)
    (hbd : ∀ n : ℕ, ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 →
      ‖logDeriv (heckeL ψ) ((σ : ℂ) + (tseq n : ℂ) * I)‖ ≤
        2000000 * (k * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2) :
    Tendsto (fun n ↦ (2 * (Real.pi : ℂ) * I)⁻¹ * ∫ x in (-(1 / 2 : ℝ))..2,
        (-logDeriv (heckeL ψ) ((x : ℂ) + (tseq n : ℂ) * I)) *
          chebShiftedKernel t₀ ((x : ℂ) + (tseq n : ℂ) * I)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  set C_K : ℝ := Real.exp t₀ * (2 * Real.exp 2) ^ 4 * Real.exp 2
  set C_top : ℝ := 5000000 * (logConductorHeight ψ 0) ^ 2 * C_K * k ^ 2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
    simpa [one_div, inv_pow] using
      (tendsto_one_div_add_atTop_nhds_zero_nat.pow 2).const_mul C_top)
  have hseg : ‖∫ x in (-(1 / 2 : ℝ))..2,
        (-logDeriv (heckeL ψ) ((x : ℂ) + (tseq n : ℂ) * I)) *
          chebShiftedKernel t₀ ((x : ℂ) + (tseq n : ℂ) * I)‖ ≤
      2000000 * (k * ((n : ℝ) + 1) * logConductorHeight ψ 0) ^ 2 *
        (C_K / ((n : ℝ) + 1) ^ 4) * |2 - (-(1 / 2 : ℝ))| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ ?_
    rw [uIoc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2)] at hx; rw [norm_mul, norm_neg]
    have h0 := norm_chebShiftedKernel_le_horiz ht₀ (s := (x : ℂ) + (tseq n : ℂ) * I)
      (by simpa using hx.2)
      (by simpa using abs_pos.mp (lt_of_lt_of_le (by positivity) (ht_pos n)))
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, mul_zero, mul_one, add_zero, zero_add] at h0
    exact mul_le_mul (hbd n x hx.1.le (by linarith [hx.2])) (h0.trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ (by positivity) (ht_pos n) 4))) (norm_nonneg _) (by positivity)
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_two, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
  refine (mul_le_mul (by simpa using inv_anti₀ zero_lt_one (show (1 : ℝ) ≤ 2 * Real.pi by
    linarith [Real.pi_gt_three])) hseg (norm_nonneg _) zero_le_one).trans_eq ?_
  rw [show |2 - (-(1 / 2 : ℝ))| = (5 / 2 : ℝ) by norm_num]
  dsimp only [C_top]; field_simp [show ((n : ℝ) + 1) ≠ 0 by positivity]; ring

private theorem rect_integral_shifted_eq {K : Type*} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) (t₀ a b R : ℝ) (ha : a ≤ -1) (hb : 1 ≤ b)
    (haR : -R ≤ a - 1 / 2) (hbR : b + 1 / 2 ≤ R)
    (ha_bd : ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 → entireHeckeL ψ ((σ : ℂ) + (a : ℂ) * I) ≠ 0)
    (hb_bd : ∀ σ : ℝ, -(1 / 2 : ℝ) ≤ σ → σ ≤ 3 → entireHeckeL ψ ((σ : ℂ) + (b : ℂ) * I) ≠ 0) :
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y in a..b, (-logDeriv (heckeL ψ) ((2 : ℂ) + (y : ℂ) * I)) *
        chebShiftedKernel t₀ ((2 : ℂ) + (y : ℂ) * I)) -
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      (∫ y in a..b, (-logDeriv (heckeL ψ) ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) *
        chebShiftedKernel t₀ ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∫ x in (-(1 / 2 : ℝ))..2, (-logDeriv (heckeL ψ) ((x : ℂ) + (a : ℂ) * I)) *
        chebShiftedKernel t₀ ((x : ℂ) + (a : ℂ) * I)) -
    (2 * (Real.pi : ℂ) * I)⁻¹ *
      (∫ x in (-(1 / 2 : ℝ))..2, (-logDeriv (heckeL ψ) ((x : ℂ) + (b : ℂ) * I)) *
        chebShiftedKernel t₀ ((x : ℂ) + (b : ℂ) * I)) =
    (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) +
      heckeZeroOrderAtZero ψ * chebShiftedKernel t₀ 0 -
      ∑ ρ ∈ (heckeZeroFinset ψ 0 R).filter (fun ρ ↦ a < ρ.im ∧ ρ.im < b),
        (heckeZeroMult ψ ρ : ℂ) * chebShiftedKernel t₀ ρ := by
  classical
  set g := chebShiftedKernel t₀; have hg := differentiable_chebShiftedKernel t₀
  set f : ℂ → ℂ := fun s ↦ -logDeriv (heckeL ψ) s * g s
  set z : ℂ := (-(1 / 2 : ℝ) : ℂ) + (a : ℂ) * I; set w : ℂ := (2 : ℂ) + (b : ℂ) * I
  have hzw : z.re = -(1 / 2 : ℝ) ∧ z.im = a ∧ w.re = 2 ∧ w.im = b := by simp [z, w]
  set U : Set ℂ := Ioo (-1 : ℝ) 3 ×ℂ Ioo (a - 1 / 2) (b + 1 / 2)
  have hrect_sub : Complex.Rectangle z w ⊆ U := fun s hs ↦ by
    rw [Complex.Rectangle, Complex.mem_reProdIm, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2,
      uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2), uIcc_of_le (by linarith)] at hs
    exact ⟨⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩,
      ⟨by linarith [hs.2.1], by linarith [hs.2.2]⟩⟩
  set Z_all := heckeZeroFinset ψ 0 R
  set S_in := Z_all.filter (fun ρ ↦ a < ρ.im ∧ ρ.im < b)
  set S : Finset ℂ := insert (0 : ℂ) (insert (1 : ℂ) Z_all)
  have hU_diff : DifferentiableOn ℂ f (U \ (↑S : Set ℂ)) := fun s ⟨hsU, hsS⟩ ↦ by
    have hξ : entireHeckeL ψ s ≠ 0 := fun h0 ↦ hsS (Finset.mem_coe.mpr (Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem ((mem_heckeZeroFinset ψ 0 _).mpr
        ⟨(heckeZeroMult_ne_zero_iff ψ s).mpr h0, by
          rw [sub_zero, abs_le]; exact ⟨by linarith [hsU.2.1, haR], by linarith [hsU.2.2, hbR]⟩⟩))))
    exact ((differentiableAt_logDeriv_heckeL ψ hsU.1.1 (fun h ↦ hsS (by simp [S, h]))
      (fun h ↦ hsS (by simp [S, h])) hξ).neg.mul (hg s)).differentiableWithinAt
  have hmero : ∀ s ∈ S, s ∈ U → MeromorphicAt f s := fun s hs _ ↦ by
    simp only [S, Finset.mem_insert] at hs
    rcases hs with rfl | rfl | hsZ
    · exact (meromorphicAt_and_residue_at_zero ψ hg).1
    · exact (meromorphicAt_and_residue_at_one ψ hg).1
    · exact (meromorphicAt_and_residue_at_nontrivial_zero ψ hg
        ((mem_heckeZeroFinset ψ 0 _).mp hsZ).1).1
  have hfr_avoid : ∀ s ∈ frontier (Complex.Rectangle z w), s ∉ (↑S : Set ℂ) := fun s hs hsS ↦ by
    rw [Complex.frontier_rectangle, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2,
      uIcc_of_le (by norm_num : -(1 / 2 : ℝ) ≤ 2), uIcc_of_le (by linarith)] at hs
    simp only [Complex.mem_reProdIm, Set.mem_union, Set.mem_insert_iff,
      Set.mem_singleton_iff, Finset.mem_coe, S, Finset.mem_insert] at hs hsS
    rcases hsS with rfl | rfl | hsZ
    · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith
    · rcases hs with ⟨_, him | him⟩ | ⟨hre | hre, _⟩ <;> simp at * <;> linarith
    · have hm := ((mem_heckeZeroFinset ψ 0 _).mp hsZ).1
      have hre_s := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
      have hξ0 : entireHeckeL ψ s = 0 := (heckeZeroMult_ne_zero_iff ψ s).mp hm
      rcases hs with ⟨hre, him | him⟩ | ⟨hre | hre, _⟩
      · have hcs : (s.re : ℂ) + (a : ℂ) * I = s := Complex.ext (by simp) (by simp [him])
        exact ha_bd s.re hre.1 (by linarith [hre.2]) (hcs.symm ▸ hξ0)
      · have hcs : (s.re : ℂ) + (b : ℂ) * I = s := Complex.ext (by simp) (by simp [him])
        exact hb_bd s.re hre.1 (by linarith [hre.2]) (hcs.symm ▸ hξ0)
      · linarith [hre_s.1]
      · linarith [hre_s.2]
  have hcont_fr : ContinuousOn f (frontier (Complex.Rectangle z w)) := (hU_diff.mono fun s hs ↦
    ⟨hrect_sub ((Complex.isClosed_rectangle z w).frontier_subset hs), hfr_avoid s hs⟩).continuousOn
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (isOpen_Ioo.reProdIm isOpen_Ioo) hU_diff hmero (Complex.isPiecewiseC1On_rectBoundary z w)
    (fun t _ ↦ hrect_sub (Complex.rectBoundary_mem_rectangle t))
    (by simp) (fun t _ ↦ hfr_avoid _ (Complex.rectBoundary_mem_frontier t))
    (TauCeti.Contour.isNullHomologous_rectBoundary hrect_sub)
  rw [Complex.integral_rectBoundary hcont_fr, hzw.1, hzw.2.2.1, hzw.2.1, hzw.2.2.2] at hres
  let term : ℂ → ℂ := fun ρ ↦
    TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 ρ * TauCeti.Contour.residue f ρ
  have hwin : ∀ ρ : ℂ, -(1 / 2 : ℝ) < ρ.re → ρ.re < 2 → a < ρ.im → ρ.im < b →
      TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 ρ = 1 := fun ρ _ _ _ _ ↦
    TauCeti.Contour.windingNumber_rectBoundary_eq_one
      ⟨⟨by linarith [hzw.1], by linarith [hzw.2.2.1]⟩,
        ⟨by linarith [hzw.2.1], by linarith [hzw.2.2.2]⟩⟩
  have hsum_Z : ∑ ρ ∈ Z_all, term ρ = -∑ ρ ∈ S_in, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
    rw [← Finset.sum_neg_distrib,
      ← Finset.sum_subset (Finset.filter_subset (fun ρ : ℂ ↦ a < ρ.im ∧ ρ.im < b) Z_all)
        fun ρ hρZ hρnot ↦ by
          have hnot_rect : ρ ∉ Complex.Rectangle z w := fun hmem ↦ by
            have hint : ρ ∈ interior (Complex.Rectangle z w) := by
              rw [← closure_sdiff_frontier, (Complex.isClosed_rectangle z w).closure_eq]
              exact ⟨hmem, fun hfr ↦ hfr_avoid ρ hfr (by simp [S, hρZ])⟩
            rw [Complex.interior_rectangle (by linarith) (by linarith),
              hzw.2.1, hzw.2.2.2] at hint
            exact hρnot (Finset.mem_filter.mpr ⟨hρZ, hint.2⟩)
          simp [term, TauCeti.Contour.windingNumber_rectBoundary_eq_zero hnot_rect]]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    obtain ⟨hρZ, hlo, hhi⟩ := Finset.mem_filter.mp hρ
    have hm := ((mem_heckeZeroFinset ψ 0 _).mp hρZ).1
    have hre := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ hm
    dsimp only [term]
    rw [hwin ρ (by linarith) (by linarith) hlo hhi, one_mul,
      (meromorphicAt_and_residue_at_nontrivial_zero ψ hg hm).2, neg_mul]
  have hsum_S : ∑ s ∈ S, term s = (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) +
      heckeZeroOrderAtZero ψ * g 0 - ∑ ρ ∈ S_in, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
    change ∑ s ∈ insert (0 : ℂ) (insert (1 : ℂ) Z_all), term s = _
    rw [Finset.sum_insert (fun h ↦ (Finset.mem_insert.mp h).elim zero_ne_one fun h0 ↦
        heckeZeroMult_ne_zero_imp_ne_zero ψ ((mem_heckeZeroFinset ψ 0 _).mp h0).1 rfl),
      Finset.sum_insert (fun h ↦ by
        have := re_mem_Ioo_of_heckeZeroMult_ne_zero ψ ((mem_heckeZeroFinset ψ 0 _).mp h).1
        simp at this), hsum_Z]
    dsimp only [term]
    rw [hwin 0 (by simp) (by simp) (by simpa using ha.trans_lt (by norm_num))
        (by simpa using (by norm_num : (0 : ℝ) < 1).trans_le hb),
      hwin 1 (by simp; norm_num) (by simp) (by simpa using ha.trans_lt (by norm_num))
        (by simpa using (by norm_num : (0 : ℝ) < 1).trans_le hb),
      one_mul, one_mul, (meromorphicAt_and_residue_at_zero ψ hg).2,
      (meromorphicAt_and_residue_at_one ψ hg).2, chebShiftedKernel_one]; ring
  rw [show ∑ s ∈ S, TauCeti.Contour.windingNumber (Complex.rectBoundary z w) 0 4 s *
    TauCeti.Contour.residue f s = ∑ s ∈ S, term s from rfl, hsum_S] at hres
  have hdiv := congrArg ((2 * (Real.pi : ℂ) * I)⁻¹ * ·) hres
  rw [← mul_assoc, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_mul] at hdiv
  rw [← hdiv, ← show (2 * (Real.pi : ℂ) * I)⁻¹ * I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ by
    push_cast; field_simp [Real.pi_ne_zero, I_ne_zero]]
  simp only [show ((2 : ℝ) : ℂ) = 2 by norm_cast,
    show ((-(1 / 2 : ℝ) : ℝ) : ℂ) = (-(1 / 2 : ℝ) : ℂ) by norm_cast,
    show ∀ c : ℂ, I • c = I * c from fun _ ↦ rfl]; ring

/-- Shifted smoothed explicit formula for primitive ray class characters with `0 ≤ t₀`. -/
theorem smoothedShiftedExplicitFormula {K : Type*} [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ‖(∑' A : (Ideal (𝓞 K))⁰,
        heckeVonMangoldt ψ A *
          (shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 K)))) : ℂ)) -
      ((@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) -
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * chebShiftedKernel t₀ ρ)‖ ≤
      74802 * logConductorHeight ψ 0 * Real.exp (-(t₀ + 5)) := by
  classical
  set g := chebShiftedKernel t₀; have hg := differentiable_chebShiftedKernel t₀
  set f : ℂ → ℂ := fun s ↦ -logDeriv (heckeL ψ) s * g s
  have hf_cont : ∀ z : ℂ, -1 < z.re → (∀ t : ℝ, z + (t : ℂ) * I ≠ 0 ∧ z + (t : ℂ) * I ≠ 1 ∧
        entireHeckeL ψ (z + (t : ℂ) * I) ≠ 0) →
      Continuous fun t : ℝ ↦ f (z + (t : ℂ) * I) := fun z hz_re hok ↦
    (continuous_iff_continuousAt.mpr fun t ↦ (ContinuousAt.comp (f := fun y : ℝ ↦ z + (y : ℂ) * I)
      (differentiableAt_logDeriv_heckeL ψ (by simpa using hz_re) (hok t).1 (hok t).2.1
        (hok t).2.2).neg.continuousAt
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousAt)).mul
      (hg.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
  have hf2_int : Integrable (fun t : ℝ ↦ f ((2 : ℂ) + (t : ℂ) * I)) := by
    set fn := ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction
    refine ((integrable_chebShiftedKernel_vertical t₀ 2).norm.const_mul
      (∑' A : (Ideal (𝓞 K))⁰, ‖idealTerm K fn.vonMangoldtTransform (2 : ℂ) A‖)).mono'
      (hf_cont (2 : ℂ) (by norm_num) fun t ↦ ⟨fun h ↦ by simpa using congrArg Complex.re h,
        fun h ↦ by simpa using congrArg Complex.re h,
        entireHeckeL_ne_zero_of_one_le_re ψ (by simp)⟩).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t ↦ ?_)
    dsimp only [f]
    rw [norm_mul, norm_neg, logDeriv_heckeL_eq_neg_tsum_vonMangoldt ψ (by simp), norm_neg,
      show ((2 : ℝ) : ℂ) + (t : ℂ) * I = (2 : ℂ) + (t : ℂ) * I by norm_cast]
    exact mul_le_mul_of_nonneg_right ((norm_tsum_le_tsum_norm
      ((summable_idealTerm_vonMangoldt_two ψ).norm.congr fun A ↦
        (norm_idealTerm_two_add_mul_I fn.vonMangoldtTransform A t).symm)).trans_eq
      (tsum_congr fun A ↦ norm_idealTerm_two_add_mul_I fn.vonMangoldtTransform A t))
      (norm_nonneg _)
  set E_left : ℝ := 2200 * logConductorHeight ψ 0 * Real.exp (-(3 / 2 : ℝ) * (t₀ + 5)) * 68
  have hL0 := one_lt_logConductorHeight ψ 0
  have hf_neg_bound : ∀ t : ℝ,
      ‖f ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)‖ ≤ E_left * (1 + t ^ 2)⁻¹ := fun t ↦ by
    dsimp only [f, g]; rw [norm_mul, norm_neg]
    have h1 := (norm_logDeriv_heckeL_neg_half ψ t).trans
      (mul_le_mul_of_nonneg_left (logConductorHeight_le_one_add_abs_mul_zero ψ t) (by norm_num))
    refine (mul_le_mul h1 (norm_chebShiftedKernel_neg_half_le t₀ t) (norm_nonneg _)
      (by positivity)).trans_eq ?_
    dsimp only [E_left]; field_simp [(by positivity : (0 : ℝ) < 1 + |t|).ne']
  have hf_neg_int : Integrable (fun t : ℝ ↦ f ((-(1 / 2 : ℝ) : ℂ) + (t : ℂ) * I)) :=
    (integrable_inv_one_add_sq.const_mul E_left).mono'
      (hf_cont (-(1 / 2 : ℝ) : ℂ) (by simp; norm_num) fun t ↦
        ⟨fun h ↦ by have := congrArg Complex.re h; simp at this,
         fun h ↦ by have := congrArg Complex.re h; simp at this; norm_num at this,
         entireHeckeL_ne_zero_of_re_nonpos ψ (by simp)⟩).aestronglyMeasurable
      (Filter.Eventually.of_forall hf_neg_bound)
  choose t_hi hhi_lo hhi_hi hhi_bd using fun n : ℕ ↦
    exists_im_mem_Icc_norm_logDeriv_heckeL_le ψ (T := (n : ℝ) + 1)
      (Or.inl (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  choose t_lo hlo_lo hlo_hi hlo_bd using fun n : ℕ ↦
    exists_im_mem_Icc_norm_logDeriv_heckeL_le ψ (T := -((n : ℝ) + 2))
      (Or.inr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
  let S_in : ℕ → Finset ℂ := fun n ↦
    (heckeZeroFinset ψ 0 ((n : ℝ) + 3)).filter (fun ρ ↦ t_lo n < ρ.im ∧ ρ.im < t_hi n)
  have hrect_id : ∀ n : ℕ,
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y in (t_lo n)..(t_hi n), f ((2 : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ y in (t_lo n)..(t_hi n), f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) +
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_lo n : ℂ) * I)) -
      (2 * (Real.pi : ℂ) * I)⁻¹ * (∫ x in (-(1 / 2 : ℝ))..2, f ((x : ℂ) + (t_hi n : ℂ) * I)) =
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) + heckeZeroOrderAtZero ψ * g 0 -
        ∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ := fun n ↦
    rect_integral_shifted_eq ψ t₀ (t_lo n) (t_hi n) ((n : ℝ) + 3)
      (by linarith [hlo_hi n, Nat.cast_nonneg (α := ℝ) n])
      (by linarith [hhi_lo n, Nat.cast_nonneg (α := ℝ) n])
      (by linarith [hlo_lo n]) (by linarith [hhi_hi n])
      (fun σ h1 h2 ↦ (hlo_bd n σ h1 h2).1) (fun σ h1 h2 ↦ (hhi_bd n σ h1 h2).1)
  have hlo_bot : Tendsto t_lo atTop atBot := tendsto_atBot_mono hlo_hi <|
    (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).atBot_add tendsto_const_nhds
  have hhi_top : Tendsto t_hi atTop atTop :=
    tendsto_atTop_mono hhi_lo (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hlim_horiz_hi := tendsto_horiz_shifted_integral_zero ψ ht₀ t_hi 2
    (fun n ↦ by
      rw [abs_of_pos (by linarith [hhi_lo n, Nat.cast_nonneg (α := ℝ) n])]; exact hhi_lo n)
    fun n σ h1 h2 ↦ (hhi_bd n σ h1 h2).2.trans <| by
      have h := logConductorHeight_le_one_add_abs_mul_zero ψ ((n : ℝ) + 1)
      rw [abs_of_pos (by positivity)] at h
      have := (one_lt_logConductorHeight ψ ((n : ℝ) + 1)).le.trans' zero_le_one
      gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim_horiz_lo := tendsto_horiz_shifted_integral_zero ψ ht₀ t_lo 3
    (fun n ↦ by
      rw [abs_of_neg (by linarith [hlo_hi n, Nat.cast_nonneg (α := ℝ) n])]; linarith [hlo_hi n])
    fun n σ h1 h2 ↦ (hlo_bd n σ h1 h2).2.trans <| by
      have h := logConductorHeight_le_one_add_abs_mul_zero ψ ((n : ℝ) + 2)
      rw [abs_of_pos (by positivity)] at h; rw [logConductorHeight_neg]
      have := (one_lt_logConductorHeight ψ ((n : ℝ) + 2)).le.trans' zero_le_one
      gcongr; nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hlim_zeros : Tendsto (fun n ↦ ∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ) atTop
      (𝓝 (∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * g ρ)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨F, hF⟩ := (Metric.tendsto_atTop.mp
      (summable_norm_heckeZeroMult_mul_chebShiftedKernel ψ ht₀).of_norm.hasSum) ε hε
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ ρ ∈ F, |ρ.im| < (N : ℝ) + 1 := F.eq_empty_or_nonempty.elim
      (fun h ↦ ⟨0, by simp [h]⟩) fun h ↦
        let ⟨ρm, _, hmax⟩ := Finset.exists_max_image F (fun ρ ↦ |ρ.im|) h
        ⟨Nat.ceil |ρm.im|, fun ρ hρ ↦ by linarith [hmax ρ hρ, Nat.le_ceil |ρm.im|]⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsub : F.filter (fun ρ ↦ heckeZeroMult ψ ρ ≠ 0) ⊆ S_in n := fun ρ hρ ↦ by
      obtain ⟨hρF, hρnz⟩ := Finset.mem_filter.mp hρ
      have him := abs_lt.mp (hN ρ hρF); have hNn : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      exact Finset.mem_filter.mpr ⟨(mem_heckeZeroFinset ψ 0 _).mpr ⟨hρnz, by
          rw [sub_zero, abs_le]; exact ⟨by linarith, by linarith⟩⟩,
        by linarith [hlo_hi n], by linarith [hhi_lo n]⟩
    rw [show ∑ ρ ∈ S_in n, (heckeZeroMult ψ ρ : ℂ) * g ρ =
        ∑ ρ ∈ S_in n ∪ F, (heckeZeroMult ψ ρ : ℂ) * g ρ from
      Finset.sum_subset Finset.subset_union_left fun ρ hρU hρnot ↦ by
        have hm0 : heckeZeroMult ψ ρ = 0 := by_contra fun hne ↦ hρnot <|
          hsub (Finset.mem_filter.mpr ⟨(Finset.mem_union.mp hρU).resolve_left hρnot, hne⟩)
        rw [hm0]; simp]
    exact hF (S_in n ∪ F) Finset.subset_union_right
  have hlim_eq : ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, f ((2 : ℂ) + (y : ℂ) * I)) -
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) =
      (@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) + heckeZeroOrderAtZero ψ * g 0 -
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * g ρ := by
    have hlim_lhs := ((((intervalIntegral_tendsto_integral hf2_int hlo_bot hhi_top).const_mul
        ((2 * Real.pi : ℝ) : ℂ)⁻¹).sub
      ((intervalIntegral_tendsto_integral hf_neg_int hlo_bot hhi_top).const_mul
        ((2 * Real.pi : ℝ) : ℂ)⁻¹)).add hlim_horiz_lo).sub hlim_horiz_hi
    simpa using tendsto_nhds_unique (hlim_lhs.congr hrect_id) (tendsto_const_nhds.sub hlim_zeros)
  rw [tsum_heckeVonMangoldt_mul_shiftedWeight_eq_integral ψ t₀,
    show ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ t : ℝ, (-logDeriv (heckeL ψ) ((2 : ℂ) + (t : ℂ) * I)) *
        g ((2 : ℂ) + (t : ℂ) * I)) - ((@ite ℂ (ψ = 1) (Classical.propDecidable _) 1 0) -
        ∑' ρ : ℂ, (heckeZeroMult ψ ρ : ℂ) * g ρ) = heckeZeroOrderAtZero ψ * g 0 +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * (∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)) by
      dsimp only [f]; linear_combination hlim_eq]
  have h0_bd : ‖heckeZeroOrderAtZero ψ * g 0‖ ≤
      2 * logConductorHeight ψ 0 * Real.exp (-(t₀ + 5)) := by
    have hD := Real.log_nonneg (Nat.one_le_cast.mpr (analyticConductor_pos ψ))
    have hn_le : (Module.finrank ℚ K : ℝ) ≤ logConductorHeight ψ 0 := by
      have : (0 : ℝ) ≤ (Module.finrank ℚ K : ℝ) := Nat.cast_nonneg _
      rw [logConductorHeight_def, abs_zero, zero_add]; nlinarith [one_lt_log_four]
    rw [norm_mul]; exact mul_le_mul ((norm_heckeZeroOrderAtZero_le ψ).trans (by linarith))
      (norm_chebShiftedKernel_zero_le t₀) (norm_nonneg _) (by linarith)
  have hleft_bd : ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      74800 * logConductorHeight ψ 0 * Real.exp (-(t₀ + 5)) := by
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hint_le : ‖∫ y : ℝ, f ((-(1 / 2 : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ E_left * Real.pi :=
      (norm_integral_le_integral_norm _).trans ((integral_mono hf_neg_int.norm
        (integrable_inv_one_add_sq.const_mul E_left) hf_neg_bound).trans_eq
        (by rw [integral_const_mul, integral_univ_inv_one_add_sq]))
    refine (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans ?_
    rw [show (2 * Real.pi)⁻¹ * (E_left * Real.pi) =
        74800 * logConductorHeight ψ 0 * Real.exp (-(3 / 2 : ℝ) * (t₀ + 5)) by
      dsimp only [E_left]; field_simp [Real.pi_ne_zero]; norm_num]; gcongr; linarith
  exact (norm_add_le _ _).trans (by linarith)

/-- Reduction of the shifted prime-power `tsum` to the finite box `normBox E ⌊exp (t₀ + 10)⌋`. -/
theorem tsum_heckeVonMangoldt_mul_shiftedWeight_eq_sum_normBox {E : Type*}
    [Field E] [NumberField E] (ψ : PrimitiveRayClassCharacter E) (t₀ : ℝ) :
    (∑' A : (Ideal (𝓞 E))⁰,
      heckeVonMangoldt ψ A *
        (shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ)) =
    ∑ A ∈ normBox E (Nat.floor (Real.exp (t₀ + 10))),
      heckeVonMangoldt ψ A *
        (shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) : ℂ) := by
  refine tsum_eq_sum fun A hA ↦ ?_
  have hgt : Real.exp (t₀ + 10) < (Ideal.absNorm (A : Ideal (𝓞 E)) : ℝ) :=
    (Nat.lt_floor_add_one _).trans_le (by exact_mod_cast not_le.mp (mt mem_normBox.mpr hA))
  have hlog_gt : t₀ + 10 < Real.log (Ideal.absNorm (A : Ideal (𝓞 E))) :=
    (Real.log_exp (t₀ + 10)).symm ▸ Real.log_lt_log (Real.exp_pos _) hgt
  rw [shiftedWeight_eq_zero_of_notMem fun hm ↦ by linarith [hm.2], Complex.ofReal_zero, mul_zero]

/-! ### 3. Non-degree-1 prime-power bound (`f * k = 2` vs `f * k ≥ 3`) -/

private theorem nonDegOne_primePow_decomp {E : Type*} [Field E] [NumberField E] {M : ℕ}
    {A : (Ideal (𝓞 E))⁰} (hA : A ∈ nonDegOneBox E M) (hpp : IsPrimePow (A : Ideal (𝓞 E))) :
    ∃ (𝔭 : HeightOneSpectrum (𝓞 E)) (k : ℕ),
      1 ≤ k ∧ (A : Ideal (𝓞 E)) = 𝔭.asIdeal ^ k ∧ 2 ≤ Ideal.inertiaDeg 𝔭.asIdeal ℤ * k := by
  obtain ⟨I, k, hIp, hk_pos, hIk⟩ := hpp
  let 𝔭 : HeightOneSpectrum (𝓞 E) := ⟨I, Ideal.isPrime_of_prime hIp, hIp.ne_zero⟩
  have : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
  have hne1 : Ideal.inertiaDeg 𝔭.asIdeal ℤ * k ≠ 1 := fun hmul1 ↦ by
    have hf1 : Ideal.inertiaDeg 𝔭.asIdeal ℤ = 1 := Nat.dvd_one.mp ⟨k, hmul1.symm⟩
    have hk1 : k = 1 := Nat.dvd_one.mp ⟨_, mul_comm _ k ▸ hmul1.symm⟩
    have hA_eq : (A : Ideal (𝓞 E)) = 𝔭.asIdeal := by rw [← hIk, hk1, pow_one]
    exact (mem_nonDegOneBox.mp hA).2 ⟨hA_eq ▸ 𝔭.isPrime, by
      rw [hA_eq, TauCeti.absNorm_eq_rationalPrimeBelow_pow, hf1, pow_one]
      exact TauCeti.prime_rationalPrimeBelow 𝔭⟩
  have hpos := Nat.mul_pos (Ideal.inertiaDeg_pos 𝔭.asIdeal ℤ) hk_pos
  exact ⟨𝔭, k, hk_pos, hIk.symm, by omega⟩

private theorem sum_nonDegOne_eq2_le {E : Type*} [Field E] [NumberField E]
    (ψ : PrimitiveRayClassCharacter E) (t₀ : ℝ) (I_eq2 : Finset (Ideal (𝓞 E))⁰)
    (hmem : ∀ A ∈ I_eq2, A ∈ nonDegOneBox E (Nat.floor (Real.exp (t₀ + 10))) ∧
      IsPrimePow (A : Ideal (𝓞 E)) ∧
      ∃ p : ℕ, p.Prime ∧ Ideal.absNorm (A : Ideal (𝓞 E)) = p ^ 2) :
    ∑ A ∈ I_eq2, ‖heckeVonMangoldt ψ A‖ *
        shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
      3 * (Module.finrank ℚ E : ℝ) * Real.exp (-t₀ / 2) := by
  classical
  have hM_le := Nat.floor_le (Real.exp_pos (t₀ + 10)).le
  have hP_ex : ∀ A ∈ I_eq2, ∃ 𝔭 : HeightOneSpectrum (𝓞 E),
      (∃ k : ℕ, 1 ≤ k ∧ (A : Ideal (𝓞 E)) = 𝔭.asIdeal ^ k ∧
        Ideal.inertiaDeg 𝔭.asIdeal ℤ * k = 2) ∧ (TauCeti.rationalPrimeBelow 𝔭).Prime ∧
      Ideal.absNorm (A : Ideal (𝓞 E)) = (TauCeti.rationalPrimeBelow 𝔭) ^ 2 := fun A hA ↦ by
    obtain ⟨hA_box, hpp, p, hp_prime, hNp2⟩ := hmem A hA
    obtain ⟨𝔭, k, hk_pos, hAk, _⟩ := nonDegOne_primePow_decomp hA_box hpp
    have hq_prime := TauCeti.prime_rationalPrimeBelow 𝔭
    have hNA_eq : Ideal.absNorm (A : Ideal (𝓞 E)) =
        (TauCeti.rationalPrimeBelow 𝔭) ^ (Ideal.inertiaDeg 𝔭.asIdeal ℤ * k) := by
      rw [hAk, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow, ← pow_mul]
    have hqp : TauCeti.rationalPrimeBelow 𝔭 = p :=
      ((Nat.dvd_prime hp_prime).mp (hq_prime.dvd_of_dvd_pow (n := 2)
        ((hNA_eq.symm.trans hNp2) ▸ dvd_pow_self _ (by omega)))).resolve_left hq_prime.ne_one
    exact ⟨𝔭, ⟨k, hk_pos, hAk, Nat.pow_right_injective hq_prime.two_le
      (show (TauCeti.rationalPrimeBelow 𝔭) ^ _ = _ ^ 2 by rw [← hNA_eq, hNp2, hqp])⟩,
      hq_prime, by rw [hqp, hNp2]⟩
  choose φ hφ_k hφ_prime hφ_N using hP_ex
  set P_eq2 := I_eq2.attach.image fun A ↦ φ A.1 A.2
  have hsum_A : ∑ A ∈ I_eq2, ‖heckeVonMangoldt ψ A‖ *
        shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
      (2 * Real.exp (-(t₀ + 5))) * ∑ 𝔭 ∈ P_eq2, Real.log (TauCeti.rationalPrimeBelow 𝔭) := by
    rw [← Finset.sum_attach I_eq2]
    refine (Finset.sum_le_sum (g := fun A ↦ (2 * Real.exp (-(t₀ + 5))) *
        Real.log (TauCeti.rationalPrimeBelow (φ A.1 A.2))) fun A _ ↦ ?_).trans_eq ?_
    · have hvM : ‖heckeVonMangoldt ψ A.1‖ ≤
          2 * Real.log (TauCeti.rationalPrimeBelow (φ A.1 A.2)) :=
        (norm_heckeVonMangoldt_le ψ A.1).trans_eq (by
          rw [hφ_N A.1 A.2, Nat.cast_pow, Real.log_pow]; norm_num)
      exact (mul_le_mul hvM (shiftedWeight_le_exp_shift t₀ _) (shiftedWeight_nonneg t₀ _)
        (by positivity)).trans_eq (by ring)
    · rw [← Finset.mul_sum]; congr 1
      refine (Finset.sum_image (f := fun 𝔭 ↦ Real.log (TauCeti.rationalPrimeBelow 𝔭))
        fun ⟨A₁, h₁⟩ _ ⟨A₂, h₂⟩ _ hpeq ↦ Subtype.ext (Subtype.ext ?_)).symm
      obtain ⟨k₁, _, hAk₁, hfk₁⟩ := hφ_k A₁ h₁; obtain ⟨k₂, _, hAk₂, hfk₂⟩ := hφ_k A₂ h₂
      have hk_eq := mul_left_cancel₀ (Ideal.inertiaDeg_pos _ ℤ).ne'
        (hfk₁.trans (hpeq ▸ hfk₂).symm)
      rw [hAk₁, hAk₂, hpeq, hk_eq]
  have hmaps₂ : ∀ 𝔭 ∈ P_eq2,
      TauCeti.rationalPrimeBelow 𝔭 ∈ Nat.primesLE (Nat.floor (Real.exp ((t₀ + 10) / 2))) :=
    fun 𝔭 h𝔭 ↦ by
      obtain ⟨⟨A, hA⟩, _, rfl⟩ := Finset.mem_image.mp h𝔭
      have hsq : (TauCeti.rationalPrimeBelow (φ A hA) : ℝ) ^ 2 ≤
          (Real.exp ((t₀ + 10) / 2)) ^ 2 := by
        rw [← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * ((t₀ + 10) / 2) = t₀ + 10 by push_cast; ring]
        simpa [hφ_N A hA, Nat.cast_pow] using
          (Nat.cast_le.mpr (mem_nonDegOneBox.mp (hmem A hA).1).1).trans hM_le
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor
        (le_of_pow_le_pow_left₀ (by norm_num) (Real.exp_pos _).le hsq), hφ_prime A hA⟩
  have hsum_P₂ : ∑ 𝔭 ∈ P_eq2, Real.log (TauCeti.rationalPrimeBelow 𝔭) ≤
      (Module.finrank ℚ E : ℝ) * Chebyshev.theta (Real.exp ((t₀ + 10) / 2)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps₂, Chebyshev.theta_eq_sum_primesLE, Finset.mul_sum]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rw [Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ by rw [(Finset.mem_filter.mp h𝔭).2],
      Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
      (TauCeti.card_filter_rationalPrimeBelow_le_finrank P_eq2 p))
      (Real.log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primesLE hp).pos))
  have htheta := Chebyshev.theta_le_log4_mul_x (Real.exp_pos ((t₀ + 10) / 2)).le
  have hlog4 : 2 * Real.log 4 ≤ 3 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hexp_mul : Real.exp (-(t₀ + 5)) * Real.exp ((t₀ + 10) / 2) = Real.exp (-t₀ / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc _ ≤ (2 * Real.exp (-(t₀ + 5))) * ((Module.finrank ℚ E : ℝ) *
          (Real.log 4 * Real.exp ((t₀ + 10) / 2))) :=
        hsum_A.trans (by gcongr; exact hsum_P₂.trans (by gcongr))
    _ = (2 * Real.log 4) * (Module.finrank ℚ E : ℝ) * Real.exp (-t₀ / 2) := by
        rw [← hexp_mul]; ring
    _ ≤ 3 * (Module.finrank ℚ E : ℝ) * Real.exp (-t₀ / 2) := by gcongr

private theorem sum_nonDegOne_ge3_le {E : Type*} [Field E] [NumberField E]
    (ψ : PrimitiveRayClassCharacter E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (I_ge3 : Finset (Ideal (𝓞 E))⁰)
    (hmem : ∀ A ∈ I_ge3, A ∈ nonDegOneBox E (Nat.floor (Real.exp (t₀ + 10))) ∧
      IsPrimePow (A : Ideal (𝓞 E)) ∧
      ¬ ∃ p : ℕ, p.Prime ∧ Ideal.absNorm (A : Ideal (𝓞 E)) = p ^ 2) :
    ∑ A ∈ I_ge3, ‖heckeVonMangoldt ψ A‖ *
        shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
      688 * (Module.finrank ℚ E : ℝ) * Real.exp (-t₀ / 2) := by
  classical
  have hM_le := Nat.floor_le (Real.exp_pos (t₀ + 10)).le
  have hP_ex : ∀ A ∈ I_ge3, ∃ (𝔭 : HeightOneSpectrum (𝓞 E)) (k : ℕ),
      1 ≤ k ∧ (A : Ideal (𝓞 E)) = 𝔭.asIdeal ^ k ∧
      3 ≤ Ideal.inertiaDeg 𝔭.asIdeal ℤ * k := fun A hA ↦ by
    obtain ⟨hA_box, hpp, hnot_eq2⟩ := hmem A hA
    obtain ⟨𝔭, k, hk_pos, hAk, _⟩ := nonDegOne_primePow_decomp hA_box hpp
    have hne2 : Ideal.inertiaDeg 𝔭.asIdeal ℤ * k ≠ 2 := fun heq2 ↦
      hnot_eq2 ⟨TauCeti.rationalPrimeBelow 𝔭, TauCeti.prime_rationalPrimeBelow 𝔭, by
        rw [hAk, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow, ← pow_mul, heq2]⟩
    exact ⟨𝔭, k, hk_pos, hAk, by omega⟩
  choose φ₃ k₃ hk₃_pos hA₃ hfk₃ using hP_ex
  set P_ge3 := I_ge3.attach.image fun A ↦ φ₃ A.1 A.2
  set Q₃ := Nat.floor (Real.exp ((t₀ + 10) / 3)); set K₃ := Nat.floor (2 * (t₀ + 10))
  have hP₃_maps : ∀ 𝔭 ∈ P_ge3, TauCeti.rationalPrimeBelow 𝔭 ∈ Finset.Icc 1 Q₃ := fun 𝔭 h𝔭 ↦ by
    obtain ⟨⟨A, hA⟩, _, rfl⟩ := Finset.mem_image.mp h𝔭
    have hp_pos := (TauCeti.prime_rationalPrimeBelow (φ₃ A hA)).pos
    refine Finset.mem_Icc.mpr ⟨hp_pos, Nat.le_floor (le_of_pow_le_pow_left₀ (n := 3) (by norm_num)
      (Real.exp_pos _).le ?_)⟩
    rw [← Real.exp_nat_mul, show ((3 : ℕ) : ℝ) * ((t₀ + 10) / 3) = t₀ + 10 by push_cast; ring]
    have hcub : TauCeti.rationalPrimeBelow (φ₃ A hA) ^ 3 ≤ Ideal.absNorm (A : Ideal (𝓞 E)) := by
      rw [hA₃ A hA, map_pow, TauCeti.absNorm_eq_rationalPrimeBelow_pow, ← pow_mul]
      exact Nat.pow_le_pow_right hp_pos (hfk₃ A hA)
    simpa [Nat.cast_pow] using
      (Nat.cast_le.mpr (hcub.trans (mem_nonDegOneBox.mp (hmem A hA).1).1)).trans hM_le
  have hP₃_card : (P_ge3.card : ℝ) ≤ (Module.finrank ℚ E : ℝ) * Real.exp ((t₀ + 10) / 3) := by
    have h1 : (P_ge3.card : ℝ) ≤ ∑ _ ∈ Finset.Icc 1 Q₃, (Module.finrank ℚ E : ℝ) := by
      rw [show (P_ge3.card : ℝ) = ∑ m ∈ Finset.Icc 1 Q₃,
          ((P_ge3.filter (fun 𝔭 ↦ TauCeti.rationalPrimeBelow 𝔭 = m)).card : ℝ) from by
        norm_cast; rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hP₃_maps]
        simp_rw [Finset.card_eq_sum_ones]]
      exact Finset.sum_le_sum fun m _ ↦
        by exact_mod_cast TauCeti.card_filter_rationalPrimeBelow_le_finrank P_ge3 m
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, add_tsub_cancel_right] at h1
    exact h1.trans ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left
      (Nat.floor_le (Real.exp_pos _).le) (Nat.cast_nonneg _)))
  set img := I_ge3.attach.image fun A ↦ (φ₃ A.1 A.2, k₃ A.1 A.2)
  have hI₃_card : (I_ge3.card : ℝ) ≤
      2 * (Module.finrank ℚ E : ℝ) * (t₀ + 10) * Real.exp ((t₀ + 10) / 3) := by
    have himage : img ⊆ P_ge3 ×ˢ Finset.Icc 1 K₃ := fun pk hpk ↦ by
      obtain ⟨⟨A, hA⟩, _, rfl⟩ := Finset.mem_image.mp hpk
      refine Finset.mem_product.mpr ⟨Finset.mem_image.mpr ⟨⟨A, hA⟩, by simp, rfl⟩,
        Finset.mem_Icc.mpr ⟨hk₃_pos A hA, ?_⟩⟩
      have h2_le_N : 2 ≤ Ideal.absNorm (φ₃ A hA).asIdeal :=
        (TauCeti.prime_rationalPrimeBelow _).two_le.trans (by
          simpa using TauCeti.rationalPrimeBelow_pow_le_absNorm (𝔭 := φ₃ A hA) (n := 1)
            (Ideal.inertiaDeg_pos _ _))
      have hlog_2k := Real.log_le_log (by positivity) (show ((2 : ℝ) ^ k₃ A hA) ≤
        Real.exp (t₀ + 10) by
          simpa [Nat.cast_pow] using (Nat.cast_le.mpr ((Nat.pow_le_pow_left h2_le_N _).trans
            (by rw [← map_pow, ← hA₃ A hA]; exact (mem_nonDegOneBox.mp (hmem A hA).1).1))).trans
              hM_le)
      rw [Real.log_pow, Real.log_exp] at hlog_2k
      exact Nat.le_floor (by nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (k₃ A hA)])
    have hcard_att : I_ge3.card ≤ img.card := by
      rw [← Finset.card_attach (s := I_ge3)]
      exact (Finset.card_image_of_injOn fun A₁ _ A₂ _ hpair ↦ Subtype.ext (Subtype.ext (by
        rcases Prod.ext_iff.mp hpair with ⟨hφ, hk⟩; dsimp only at hφ hk
        rw [hA₃ A₁.1 A₁.2, hA₃ A₂.1 A₂.2, hφ, hk]))).symm.le
    have h1 := (Nat.cast_le (α := ℝ)).mpr (hcard_att.trans (Finset.card_le_card himage))
    rw [Finset.card_product, Nat.card_Icc, add_tsub_cancel_right, Nat.cast_mul] at h1
    exact h1.trans ((mul_le_mul hP₃_card (Nat.floor_le (by linarith))
      (Nat.cast_nonneg _) (by positivity)).trans_eq (by ring))
  have hterm_le : ∀ A ∈ I_ge3, ‖heckeVonMangoldt ψ A‖ *
        shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
      (t₀ + 10) * Real.exp (-(t₀ + 5)) := fun A hA ↦
    mul_le_mul ((norm_heckeVonMangoldt_le ψ A).trans <|
        (Real.log_exp (t₀ + 10)).symm ▸ Real.log_le_log
          (Nat.cast_pos.mpr (Ideal.absNorm_pos_of_nonZeroDivisors A))
          ((Nat.cast_le.mpr (mem_nonDegOneBox.mp (hmem A hA).1).1).trans hM_le))
      (shiftedWeight_le_exp_shift t₀ _) (shiftedWeight_nonneg t₀ _) (by linarith)
  have hsq_exp : (t₀ + 10) ^ 2 ≤ 344 * Real.exp (t₀ / 6) := by
    have hsum3 := Real.sum_le_exp_of_nonneg (show 0 ≤ t₀ / 6 by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hsum3; norm_num at hsum3
    have := Real.one_le_exp (show 0 ≤ t₀ / 6 by linarith)
    nlinarith [show t₀ ^ 2 ≤ 72 * Real.exp (t₀ / 6) by nlinarith]
  have hexp_comb : Real.exp ((t₀ + 10) / 3) * Real.exp (-(t₀ + 5)) ≤
      Real.exp (-(2 / 3 : ℝ) * t₀) := (Real.exp_add _ _).symm ▸ Real.exp_le_exp.mpr (by linarith)
  calc _ ≤ (I_ge3.card : ℝ) * ((t₀ + 10) * Real.exp (-(t₀ + 5))) :=
        (Finset.sum_le_sum hterm_le).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
    _ ≤ 2 * (Module.finrank ℚ E : ℝ) * (t₀ + 10) ^ 2 *
          (Real.exp ((t₀ + 10) / 3) * Real.exp (-(t₀ + 5))) :=
        (mul_le_mul_of_nonneg_right hI₃_card (by positivity)).trans_eq (by ring)
    _ ≤ 2 * (Module.finrank ℚ E : ℝ) * (344 * Real.exp (t₀ / 6)) *
          Real.exp (-(2 / 3 : ℝ) * t₀) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hsq_exp (by positivity)) hexp_comb
          (by positivity) (by positivity)
    _ = 688 * (Module.finrank ℚ E : ℝ) * Real.exp (-t₀ / 2) := by
        rw [show Real.exp (-t₀ / 2) = Real.exp (t₀ / 6) * Real.exp (-(2 / 3 : ℝ) * t₀) by
          rw [← Real.exp_add]; congr 1; ring]; ring

/-- Total shifted non-degree-1 prime-power bound over `nonDegOneBox E ⌊exp (t₀ + 10)⌋`. -/
theorem sum_nonDegOne_norm_heckeVonMangoldt_mul_shiftedWeight_le {E : Type*}
    [Field E] [NumberField E] (ψ : PrimitiveRayClassCharacter E) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) :
    ∑ A ∈ nonDegOneBox E (Nat.floor (Real.exp (t₀ + 10))),
      ‖heckeVonMangoldt ψ A‖ *
        shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) ≤
      691 * (Module.finrank ℚ E : ℝ) * Real.exp (-t₀ / 2) := by
  classical
  set I_nz := (nonDegOneBox E (Nat.floor (Real.exp (t₀ + 10)))).filter fun A : (Ideal (𝓞 E))⁰ ↦
    IsPrimePow (A : Ideal (𝓞 E)) ∧ t₀ + 5 ≤ Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))
  have hdrop : ∑ A ∈ nonDegOneBox E (Nat.floor (Real.exp (t₀ + 10))),
        ‖heckeVonMangoldt ψ A‖ * shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) =
      ∑ A ∈ I_nz, ‖heckeVonMangoldt ψ A‖ *
        shiftedWeight t₀ (Real.log (Ideal.absNorm (A : Ideal (𝓞 E)))) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun A hA hnot ↦ ?_).symm
    by_cases hpp : IsPrimePow (A : Ideal (𝓞 E))
    · rw [shiftedWeight_eq_zero_of_notMem fun hm ↦ hnot (Finset.mem_filter.mpr ⟨hA, hpp, hm.1⟩),
        mul_zero]
    · have h0 : heckeVonMangoldt ψ A = 0 := by
        rw [heckeVonMangoldt_def]; by_contra hne
        exact hpp ((IdealArithmeticFunction.vonMangoldtTransform_ne_zero_iff _).mp hne).1
      rw [h0, norm_zero, zero_mul]
  let P := fun A : (Ideal (𝓞 E))⁰ ↦ ∃ p : ℕ, p.Prime ∧ Ideal.absNorm (A : Ideal (𝓞 E)) = p ^ 2
  rw [hdrop, ← Finset.sum_filter_add_sum_filter_not I_nz P]
  linarith [sum_nonDegOne_eq2_le ψ t₀ (I_nz.filter P) fun A hA ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1, (Finset.mem_filter.mp hA).2⟩,
    sum_nonDegOne_ge3_le ψ ht₀ (I_nz.filter fun A ↦ ¬P A) fun A hA ↦
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).1,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hA).1).2.1, (Finset.mem_filter.mp hA).2⟩]

end NumberField.Chebotarev

end
