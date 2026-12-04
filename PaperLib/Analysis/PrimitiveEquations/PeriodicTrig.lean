module

public import PaperLib.Analysis.PrimitiveEquations.PeriodicAlgebra
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Periodic Fourier Evaluation and Trigonometric Partial Sums

Pointwise continuous Fourier evaluation (`perFourierEval`) for Sobolev order $m \ge 2$,
smooth trigonometric partial sums (`trigSum`), iterated Fréchet derivative Hilbert–Schmidt bounds,
and the 27-copy periodic tiling estimates on `extPeriodicBox L₁ L₂ h`.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ContDiff ENNReal RealInnerProductSpace
open PaperLib.Analysis.PDE.PrimitiveEquations

/-! ### 1. Pointwise Fourier evaluation for $m \ge 2$ -/

section FourierEval

/-- Pointwise Fourier series evaluation
`perFourierEval L₁ L₂ h m u x = Re ∑' k, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x`. -/
def perFourierEval (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑' k : Fin 3 → ℤ, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x).re

theorem perFourierEval_def (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (x : EuclideanSpace ℝ (Fin 3)) :
    perFourierEval L₁ L₂ h m u x =
      (∑' k : Fin 3 → ℤ, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x).re := rfl

/-- For every order $m \ge 2$, the unweighted Fourier modes of $u \in H^m$ are $\ell^1$-summable
with $\sum_k |\hat u(k)| \le C_{\mathrm{sob}} \|u\|_{H^m}$. -/
theorem summable_and_tsum_norm_modeCoeff_of_two_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m : ℕ} (hm : 2 ≤ m) (u : PerH) :
    Summable (fun k ↦ ‖modeCoeff L₁ L₂ h m u k‖) ∧
      ∑' k, ‖modeCoeff L₁ L₂ h m u k‖ ≤ perSobolevConst L₁ L₂ h * ‖u‖ := by
  obtain ⟨hsum, hle⟩ :=
    summable_and_tsum_norm_modeCoeff_two_le hL₁ hL₂ hh (embedPerH L₁ L₂ h hm u)
  have heq : (fun k ↦ ‖modeCoeff L₁ L₂ h 2 (embedPerH L₁ L₂ h hm u) k‖) =
      fun k ↦ ‖modeCoeff L₁ L₂ h m u k‖ := by
    ext k; rw [modeCoeff_embedPerH]
  rw [heq] at hsum hle
  refine ⟨hsum, hle.trans (mul_le_mul_of_nonneg_left (norm_embedPerH_le L₁ L₂ h hm u)
    (perSobolevConst_pos hL₁ hL₂ hh).le)⟩

theorem summable_modeCoeff_mul_boxChar {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m : ℕ} (hm : 2 ≤ m) (u : PerH)
    (x : EuclideanSpace ℝ (Fin 3)) :
    Summable fun k : Fin 3 → ℤ ↦ modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x := by
  refine Summable.of_norm ?_
  have hnm : (fun k ↦ ‖modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x‖) =
      fun k ↦ ‖modeCoeff L₁ L₂ h m u k‖ := by
    ext k; rw [norm_mul, norm_boxChar, mul_one]
  rw [hnm]
  exact (summable_and_tsum_norm_modeCoeff_of_two_le hL₁ hL₂ hh hm u).1

/-- Hermitian symmetry forces the pointwise Fourier sum to be purely real. -/
theorem fourierEval_ofReal_eq_tsum {L₁ L₂ h : ℝ} (m : ℕ) (u : PerH)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (perFourierEval L₁ L₂ h m u x : ℂ) =
      ∑' k : Fin 3 → ℤ, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x := by
  let S : ℂ := ∑' k : Fin 3 → ℤ, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x
  have hconj : starRingEnd ℂ S = S := by
    dsimp only [S]
    rw [Complex.conj_tsum, ← Equiv.tsum_eq (Equiv.neg (Fin 3 → ℤ))]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.neg_apply, map_mul, ← modeCoeff_neg, ← boxChar_neg, neg_neg]
  have him : S.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · exact him.symm

theorem abs_fourierEval_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m : ℕ} (hm : 2 ≤ m) (u : PerH)
    (x : EuclideanSpace ℝ (Fin 3)) :
    |perFourierEval L₁ L₂ h m u x| ≤ perSobolevConst L₁ L₂ h * ‖u‖ := by
  obtain ⟨hsum, hle⟩ := summable_and_tsum_norm_modeCoeff_of_two_le hL₁ hL₂ hh hm u
  calc |perFourierEval L₁ L₂ h m u x|
    _ ≤ ‖∑' k, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' k, ‖modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x‖ := by
        refine norm_tsum_le_tsum_norm ?_
        simpa only [norm_mul, norm_boxChar, mul_one] using hsum
    _ = ∑' k, ‖modeCoeff L₁ L₂ h m u k‖ := by
        refine tsum_congr fun k ↦ by rw [norm_mul, norm_boxChar, mul_one]
    _ ≤ perSobolevConst L₁ L₂ h * ‖u‖ := hle

theorem continuous_perFourierEval {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m : ℕ} (hm : 2 ≤ m) (u : PerH) :
    Continuous (perFourierEval L₁ L₂ h m u) := by
  have hc : Continuous fun x : EuclideanSpace ℝ (Fin 3) ↦
      ∑' k : Fin 3 → ℤ, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x := by
    refine continuous_tsum
      (fun k ↦ continuous_const.mul (contDiff_boxChar L₁ L₂ h k).continuous)
      (summable_and_tsum_norm_modeCoeff_of_two_le hL₁ hL₂ hh hm u).1
      (fun k x ↦ by rw [norm_mul, norm_boxChar, mul_one])
  exact Complex.continuous_re.comp hc

theorem isBoxPeriodic_perFourierEval {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) (m : ℕ) (u : PerH) :
    IsBoxPeriodic L₁ L₂ h (perFourierEval L₁ L₂ h m u) := by
  rw [isBoxPeriodic_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp only [perFourierEval] <;>
    congr 1 <;>
    refine tsum_congr fun k ↦ ?_
  · rw [(isBoxPeriodic_boxChar hL₁ hL₂ hh k).1 x]
  · rw [(isBoxPeriodic_boxChar hL₁ hL₂ hh k).2.1 x]
  · rw [(isBoxPeriodic_boxChar hL₁ hL₂ hh k).2.2 x]

private def flipZEquivTrig : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) where
  toFun := flipZ
  invFun := flipZ
  left_inv := fun k ↦ by ext j; fin_cases j <;> simp [flipZ_def]
  right_inv := fun k ↦ by ext j; fin_cases j <;> simp [flipZ_def]

theorem isOddInZ_perFourierEval {L₁ L₂ h : ℝ} (m : ℕ) (u : PerOddH) :
    IsOddInZ (perFourierEval L₁ L₂ h m (perOddToPerH u)) := by
  intro x
  simp only [perFourierEval]
  have heq : (∑' k, modeCoeff L₁ L₂ h m (perOddToPerH u) k *
        boxChar L₁ L₂ h k (vertReflect x)) =
      -(∑' k, modeCoeff L₁ L₂ h m (perOddToPerH u) k * boxChar L₁ L₂ h k x) := by
    rw [← Equiv.tsum_eq flipZEquivTrig, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    change modeCoeff L₁ L₂ h m (perOddToPerH u) (flipZ k) *
        boxChar L₁ L₂ h (flipZ k) (vertReflect x) =
      -(modeCoeff L₁ L₂ h m (perOddToPerH u) k * boxChar L₁ L₂ h k x)
    rw [modeCoeff_flipZ_of_odd, boxChar_vertReflect,
      show flipZ (flipZ k) = k from flipZEquivTrig.left_inv k, neg_mul]
  rw [heq, Complex.neg_re]

theorem isEvenInZ_perFourierEval {L₁ L₂ h : ℝ} (m : ℕ) (u : PerEvenH) :
    IsEvenInZ (perFourierEval L₁ L₂ h m (perEvenToPerH u)) := by
  intro x
  simp only [perFourierEval]
  congr 1
  rw [← Equiv.tsum_eq flipZEquivTrig]
  refine tsum_congr fun k ↦ ?_
  change modeCoeff L₁ L₂ h m (perEvenToPerH u) (flipZ k) *
      boxChar L₁ L₂ h (flipZ k) (vertReflect x) =
    modeCoeff L₁ L₂ h m (perEvenToPerH u) k * boxChar L₁ L₂ h k x
  rw [modeCoeff_flipZ_of_even, boxChar_vertReflect,
    show flipZ (flipZ k) = k from flipZEquivTrig.left_inv k]

@[simp] theorem fourierEval_zero (L₁ L₂ h : ℝ) (m : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    perFourierEval L₁ L₂ h m 0 x = 0 := by
  simp [perFourierEval, modeCoeff_def]

@[simp] theorem fourierEval_embedPerH {L₁ L₂ h : ℝ} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH)
    (x : EuclideanSpace ℝ (Fin 3)) :
    perFourierEval L₁ L₂ h m₁ (embedPerH L₁ L₂ h hm u) x = perFourierEval L₁ L₂ h m₂ u x := by
  simp only [perFourierEval, modeCoeff_embedPerH]

theorem perFourierEval_add {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (u v : PerH) (x : EuclideanSpace ℝ (Fin 3)) :
    perFourierEval L₁ L₂ h m (u + v) x =
      perFourierEval L₁ L₂ h m u x + perFourierEval L₁ L₂ h m v x := by
  simp only [perFourierEval]
  have heq : (fun k ↦ modeCoeff L₁ L₂ h m (u + v) k * boxChar L₁ L₂ h k x) =
      fun k ↦ modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x +
        modeCoeff L₁ L₂ h m v k * boxChar L₁ L₂ h k x := by
    ext k; rw [modeCoeff_add, add_mul]
  rw [heq, (summable_modeCoeff_mul_boxChar hL₁ hL₂ hh hm u x).tsum_add
    (summable_modeCoeff_mul_boxChar hL₁ hL₂ hh hm v x), Complex.add_re]

theorem fourierEval_smul {L₁ L₂ h : ℝ} (m : ℕ) (c : ℝ) (u : PerH)
    (x : EuclideanSpace ℝ (Fin 3)) :
    perFourierEval L₁ L₂ h m (c • u) x = c * perFourierEval L₁ L₂ h m u x := by
  simp only [perFourierEval]
  have heq : (fun k ↦ modeCoeff L₁ L₂ h m (c • u) k * boxChar L₁ L₂ h k x) =
      fun k ↦ (c : ℂ) * (modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x) := by
    ext k; rw [modeCoeff_smul, mul_assoc]
  rw [heq, tsum_mul_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

theorem perFourierEval_sub {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    {m : ℕ} (hm : 2 ≤ m) (u v : PerH) (x : EuclideanSpace ℝ (Fin 3)) :
    perFourierEval L₁ L₂ h m (u - v) x =
      perFourierEval L₁ L₂ h m u x - perFourierEval L₁ L₂ h m v x := by
  rw [sub_eq_add_neg, show -v = (-1 : ℝ) • v by simp, perFourierEval_add hL₁ hL₂ hh hm,
    fourierEval_smul]
  ring

/-- The Fourier coefficients of `perFourierEval L₁ L₂ h m u` recover `modeCoeff L₁ L₂ h m u`. -/
@[simp] theorem boxFourierCoeff_fourierEval {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m : ℕ} (hm : 2 ≤ m) (u : PerH)
    (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h (perFourierEval L₁ L₂ h m u) k = modeCoeff L₁ L₂ h m u k := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  rw [boxFourierCoeff_def, boxFourierCoeffC_def]
  have hfun : (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) * (perFourierEval L₁ L₂ h m u x : ℂ)) =
      fun x ↦ ∑' l, modeCoeff L₁ L₂ h m u l *
        (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x) := by
    ext x
    rw [fourierEval_ofReal_eq_tsum m u x, ← tsum_mul_left]
    refine tsum_congr fun l ↦ by ring
  rw [hfun]
  have hmeas (l : Fin 3 → ℤ) :
      AEStronglyMeasurable (fun x ↦ modeCoeff L₁ L₂ h m u l *
        (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x))
        (volume.restrict (periodicBox L₁ L₂ h)) := by
    have hc : Continuous fun x ↦ modeCoeff L₁ L₂ h m u l *
        (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x) :=
      continuous_const.mul
        ((Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous).mul
          (contDiff_boxChar L₁ L₂ h l).continuous)
    exact hc.aestronglyMeasurable
  have hsum_lint :
      (∑' l : Fin 3 → ℤ, ∫⁻ x in periodicBox L₁ L₂ h,
        ‖modeCoeff L₁ L₂ h m u l *
          (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x)‖ₑ) ≠ ⊤ := by
    have hterm (l : Fin 3 → ℤ) :
        (∫⁻ x in periodicBox L₁ L₂ h,
          ‖modeCoeff L₁ L₂ h m u l *
            (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x)‖ₑ) =
        ENNReal.ofReal ‖modeCoeff L₁ L₂ h m u l‖ * volume (periodicBox L₁ L₂ h) := by
      have hcon : (fun x ↦ ‖modeCoeff L₁ L₂ h m u l *
            (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x)‖ₑ) =
          fun _ ↦ ENNReal.ofReal ‖modeCoeff L₁ L₂ h m u l‖ := by
        ext x
        rw [← ofReal_norm, norm_mul, norm_mul, starRingEnd_apply, norm_star,
          norm_boxChar, norm_boxChar, mul_one, mul_one]
      rw [hcon, lintegral_const, Measure.restrict_apply_univ]
    simp_rw [hterm, ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ (volume_periodicBox_lt_top L₁ L₂ h).ne
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
      (summable_and_tsum_norm_modeCoeff_of_two_le hL₁ hL₂ hh hm u).1]
    exact ENNReal.ofReal_ne_top
  rw [integral_tsum hmeas hsum_lint, ← tsum_mul_left]
  have hsingle (l : Fin 3 → ℤ) :
      (boxVol L₁ L₂ h : ℂ)⁻¹ *
          ∫ x in periodicBox L₁ L₂ h,
            modeCoeff L₁ L₂ h m u l *
              (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x) =
        if l = k then modeCoeff L₁ L₂ h m u k else 0 := by
    rw [integral_const_mul, ← mul_assoc, mul_comm ((boxVol L₁ L₂ h : ℂ)⁻¹), mul_assoc]
    have hbc := boxFourierCoeffC_boxChar hL₁ hL₂ hh l k
    rw [boxFourierCoeffC_def] at hbc
    rw [hbc]
    split_ifs with hlk
    · subst hlk; ring
    · ring
  simp_rw [hsingle, tsum_ite_eq]

end FourierEval

/-! ### 2. Trigonometric partial sums, iterated derivatives, and 27-copy tiling -/

section TrigPartialSums

/-- Finite trigonometric partial sum over the symmetric cube `symBox N`. -/
def trigSum (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x).re

theorem trigSum_def (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (N : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    trigSum L₁ L₂ h m u N x =
      (∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x).re := rfl

theorem trigSum_ofReal_eq_sum (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (N : ℕ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    (trigSum L₁ L₂ h m u N x : ℂ) =
      ∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x := by
  let S : ℂ := ∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x
  have hconj : starRingEnd ℂ S = S := by
    dsimp only [S]
    rw [map_sum]
    refine Finset.sum_bij (fun k _ ↦ -k) (fun _ hk ↦ neg_mem_symBox_iff.mpr hk)
      (fun _ _ _ _ h ↦ neg_inj.mp h)
      (fun k hk ↦ ⟨-k, neg_mem_symBox_iff.mpr hk, neg_neg k⟩) fun k _ ↦ ?_
    rw [map_mul, ← modeCoeff_neg, ← boxChar_neg]
  have him : S.im = 0 := by
    have h := congrArg Complex.im hconj
    simp only [Complex.conj_im] at h
    linarith
  apply Complex.ext
  · rfl
  · exact him.symm

theorem contDiff_trigSum (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (N : ℕ) :
    ContDiff ℝ ∞ (trigSum L₁ L₂ h m u N) := by
  have hfun : trigSum L₁ L₂ h m u N =
      fun x ↦ Complex.reCLM (∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k x) := rfl
  rw [hfun]
  refine Complex.reCLM.contDiff.comp ?_
  refine ContDiff.sum fun k _ ↦ ?_
  exact contDiff_const.mul (contDiff_boxChar L₁ L₂ h k)

theorem isBoxPeriodic_trigSum {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) (N : ℕ) :
    IsBoxPeriodic L₁ L₂ h (trigSum L₁ L₂ h m u N) := by
  rw [isBoxPeriodic_iff]
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩ <;>
    simp only [trigSum] <;>
    congr 1 <;>
    refine Finset.sum_congr rfl fun k _ ↦ ?_
  · rw [(isBoxPeriodic_boxChar hL₁ hL₂ hh k).1 x]
  · rw [(isBoxPeriodic_boxChar hL₁ hL₂ hh k).2.1 x]
  · rw [(isBoxPeriodic_boxChar hL₁ hL₂ hh k).2.2 x]

@[simp] theorem trigSum_add (L₁ L₂ h : ℝ) (m : ℕ) (u v : PerH) (N : ℕ) :
    trigSum L₁ L₂ h m (u + v) N = trigSum L₁ L₂ h m u N + trigSum L₁ L₂ h m v N := by
  ext x
  simp only [trigSum, Pi.add_apply, modeCoeff_add, add_mul, Finset.sum_add_distrib, Complex.add_re]

@[simp] theorem trigSum_sub (L₁ L₂ h : ℝ) (m : ℕ) (u v : PerH) (N : ℕ) :
    trigSum L₁ L₂ h m (u - v) N = trigSum L₁ L₂ h m u N - trigSum L₁ L₂ h m v N := by
  ext x
  simp only [trigSum, Pi.sub_apply, modeCoeff_sub, sub_mul, Finset.sum_sub_distrib, Complex.sub_re]

@[simp] theorem trigSum_smul (L₁ L₂ h : ℝ) (m : ℕ) (c : ℝ) (u : PerH) (N : ℕ) :
    trigSum L₁ L₂ h m (c • u) N = c • trigSum L₁ L₂ h m u N := by
  ext x
  simp only [trigSum, Pi.smul_apply, smul_eq_mul, modeCoeff_smul, mul_assoc, ← Finset.mul_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

@[simp] theorem trigSum_embedPerH (L₁ L₂ h : ℝ) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (u : PerH) (N : ℕ) :
    trigSum L₁ L₂ h m₁ (embedPerH L₁ L₂ h hm u) N = trigSum L₁ L₂ h m₂ u N := by
  ext x
  simp only [trigSum, modeCoeff_embedPerH]

theorem boxFourierCoeff_trigSum {L₁ L₂ h : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h)
    (m : ℕ) (u : PerH) (N : ℕ) (k : Fin 3 → ℤ) :
    boxFourierCoeff L₁ L₂ h (trigSum L₁ L₂ h m u N) k =
      if k ∈ symBox N then modeCoeff L₁ L₂ h m u k else 0 := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  rw [boxFourierCoeff_def, boxFourierCoeffC_def]
  simp_rw [trigSum_ofReal_eq_sum, Finset.mul_sum]
  have hint (l : Fin 3 → ℤ) :
      IntegrableOn (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) *
        (modeCoeff L₁ L₂ h m u l * boxChar L₁ L₂ h l x)) (periodicBox L₁ L₂ h) volume := by
    have hc : Continuous fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) *
        (modeCoeff L₁ L₂ h m u l * boxChar L₁ L₂ h l x) :=
      (Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous).mul
        (continuous_const.mul (contDiff_boxChar L₁ L₂ h l).continuous)
    exact (hc.continuousOn.integrableOn_compact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure
  rw [integral_finsetSum _ fun l _ ↦ hint l, Finset.mul_sum]
  have hterm (l : Fin 3 → ℤ) :
      (boxVol L₁ L₂ h : ℂ)⁻¹ *
          ∫ x in periodicBox L₁ L₂ h,
            starRingEnd ℂ (boxChar L₁ L₂ h k x) *
              (modeCoeff L₁ L₂ h m u l * boxChar L₁ L₂ h l x) =
        if l = k then modeCoeff L₁ L₂ h m u k else 0 := by
    have hrw : (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) *
          (modeCoeff L₁ L₂ h m u l * boxChar L₁ L₂ h l x)) =
        fun x ↦ modeCoeff L₁ L₂ h m u l *
          (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x) :=
      funext fun _ ↦ by ring
    rw [hrw, integral_const_mul, ← mul_assoc, mul_comm ((boxVol L₁ L₂ h : ℂ)⁻¹), mul_assoc]
    have hbc := boxFourierCoeffC_boxChar hL₁ hL₂ hh l k
    rw [boxFourierCoeffC_def] at hbc
    rw [hbc]
    split_ifs with hlk
    · subst hlk; ring
    · ring
  simp_rw [hterm, Finset.sum_ite_eq']

private lemma hilbertSchmidt_norm_sq_le {i : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin 3)) ℝ) :
    ‖T‖ ^ 2 ≤ ∑ α : Fin i → Fin 3, (T fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) ^ 2 := by
  set S : ℝ := ∑ α : Fin i → Fin 3, (T fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hbound : ‖T‖ ≤ Real.sqrt S := by
    refine T.opNorm_le_bound (Real.sqrt_nonneg S) fun v ↦ ?_
    have hexpand : T v =
        ∑ α : Fin i → Fin 3, (∏ r : Fin i, v r (α r)) *
          T (fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) := by
      have hv_eq (r : Fin i) :
          v r = ∑ j : Fin 3, v r j • EuclideanSpace.single j (1 : ℝ) := by
        refine PiLp.ext fun j ↦ ?_
        simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
          EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      have hT1 : T v = T (fun r ↦ ∑ j : Fin 3, v r j • EuclideanSpace.single j (1 : ℝ)) := by
        congr 1; funext r; exact hv_eq r
      rw [hT1, T.map_sum_finset]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [T.map_smul_univ]
      rfl
    have hcs : (T v) ^ 2 ≤
        (∑ α : Fin i → Fin 3, (∏ r : Fin i, v r (α r)) ^ 2) * S := by
      rw [hexpand]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun α : Fin i → Fin 3 ↦ ∏ r : Fin i, v r (α r))
        (fun α : Fin i → Fin 3 ↦ T fun r ↦ EuclideanSpace.single (α r) (1 : ℝ))
    have hnorm_prod : (∑ α : Fin i → Fin 3, (∏ r : Fin i, v r (α r)) ^ 2) =
        (∏ r : Fin i, ‖v r‖) ^ 2 := by
      simp_rw [← Finset.prod_pow]
      rw [← Fintype.prod_sum fun (r : Fin i) (j : Fin 3) ↦ v r j ^ 2]
      refine Finset.prod_congr rfl fun r _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm_prod] at hcs
    have hsq : ‖T v‖ ^ 2 ≤ (Real.sqrt S * ∏ r : Fin i, ‖v r‖) ^ 2 := by
      rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hS_nn, mul_comm]
      exact hcs
    exact le_of_sq_le_sq hsq
      (mul_nonneg (Real.sqrt_nonneg S) (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  calc ‖T‖ ^ 2 ≤ (Real.sqrt S) ^ 2 := pow_le_pow_left₀ (norm_nonneg T) hbound 2
    _ = S := Real.sq_sqrt hS_nn

private def phaseCLM (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (Complex.I • Complex.ofRealCLM).comp
    (∑ j : Fin 3, freqVec L₁ L₂ h k j • EuclideanSpace.proj (𝕜 := ℝ) j)

private lemma boxChar_eq_exp_phaseCLM (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    boxChar L₁ L₂ h k x = Complex.exp (phaseCLM L₁ L₂ h k x) := by
  rw [boxChar_def]
  simp only [phaseCLM, ContinuousLinearMap.comp_apply, smul_apply,
    sum_apply, Complex.ofRealCLM_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul, Complex.ofReal_sum, Complex.ofReal_mul]

private lemma phaseCLM_single (L₁ L₂ h : ℝ) (k : Fin 3 → ℤ) (j : Fin 3) :
    phaseCLM L₁ L₂ h k (EuclideanSpace.single j (1 : ℝ)) =
      Complex.I * (freqVec L₁ L₂ h k j : ℂ) := by
  simp only [phaseCLM, ContinuousLinearMap.comp_apply, smul_apply,
    sum_apply, Complex.ofRealCLM_apply, EuclideanSpace.proj, PiLp.proj_apply,
    smul_eq_mul, EuclideanSpace.single, PiLp.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private def prodPhaseMLM (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (i : ℕ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin 3)) ℂ :=
  (ContinuousMultilinearMap.mkPiAlgebraFin ℝ i ℂ).compContinuousLinearMap fun _ ↦ L

private lemma prodPhaseMLM_apply (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) (i : ℕ)
    (v : Fin i → EuclideanSpace ℝ (Fin 3)) :
    prodPhaseMLM L i v = ∏ r : Fin i, L (v r) := by
  simp only [prodPhaseMLM, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn]

private lemma iteratedFDeriv_exp_phase (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ) :
    ∀ (i : ℕ) (x : EuclideanSpace ℝ (Fin 3)),
      iteratedFDeriv ℝ i (fun y ↦ Complex.exp (L y)) x =
        Complex.exp (L x) • prodPhaseMLM L i
  | 0, x => by
      ext v
      simp only [iteratedFDeriv_zero_apply, smul_apply,
        prodPhaseMLM_apply, Finset.univ_eq_empty, Finset.prod_empty, smul_eq_mul, mul_one]
  | i + 1, x => by
      ext v
      rw [iteratedFDeriv_succ_apply_left]
      have hfun : iteratedFDeriv ℝ i (fun y ↦ Complex.exp (L y)) =
          fun y ↦ Complex.exp (L y) • prodPhaseMLM L i :=
        funext (iteratedFDeriv_exp_phase L i)
      rw [hfun]
      have hexp : HasFDerivAt (fun y ↦ Complex.exp (L y))
          (((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L x))).restrictScalars ℝ).comp L)
          x := by
        have h1 := (Complex.hasDerivAt_exp (L x)).hasFDerivAt.restrictScalars ℝ
        exact h1.comp x L.hasFDerivAt
      have hsmul : HasFDerivAt (fun y ↦ Complex.exp (L y) • prodPhaseMLM L i)
          ((((ContinuousLinearMap.toSpanSingleton ℂ (Complex.exp (L x))).restrictScalars ℝ).comp
            L).smulRight (prodPhaseMLM L i)) x :=
        hexp.smul_const (prodPhaseMLM L i)
      rw [hsmul.fderiv]
      simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
        smul_apply, smul_eq_mul, prodPhaseMLM_apply, Fin.prod_univ_succ]
      change (L (v 0) * Complex.exp (L x)) * ∏ r : Fin i, L (v r.succ) =
        Complex.exp (L x) * (L (v 0) * ∏ r : Fin i, L (v r.succ))
      ring

private def mulCLeftCLM (c : ℂ) : ℂ →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ c * z
      map_add' := mul_add c
      map_smul' := fun r z ↦ by
        simp only [Complex.real_smul, RingHom.id_apply]; ring }
    ‖c‖ fun z ↦ by simp

private lemma iteratedFDeriv_trigSum_apply_basis (L₁ L₂ h : ℝ) (m : ℕ) (u : PerH) (N : ℕ)
    (i : ℕ) (x : EuclideanSpace ℝ (Fin 3)) (α : Fin i → Fin 3) :
    iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x
        (fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) =
      (∑ k ∈ symBox N,
        (modeCoeff L₁ L₂ h m u k *
          ∏ r : Fin i, (Complex.I * (freqVec L₁ L₂ h k (α r) : ℂ))) *
          boxChar L₁ L₂ h k x).re := by
  let g : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun y ↦ ∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k y
  have hg_cd : ContDiff ℝ ∞ g :=
    ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_boxChar L₁ L₂ h k)
  have htrig : trigSum L₁ L₂ h m u N = Complex.reCLM ∘ g := rfl
  rw [htrig, Complex.reCLM.iteratedFDeriv_comp_left hg_cd.contDiffAt (by simp)]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
    Complex.reCLM_apply]
  congr 1
  have hsum := iteratedFDeriv_sum_apply (u := symBox N)
    (f := fun k y ↦ modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k y) (n := i) (x := x)
    fun k _ ↦ (contDiff_const.mul (contDiff_boxChar L₁ L₂ h k)).contDiffAt.of_le (by simp)
  have hfun_eq : (fun y ↦ ∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k y) =
      ∑ k ∈ symBox N, fun y ↦ modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k y := by
    ext y; simp
  change iteratedFDeriv ℝ i
      (fun y ↦ ∑ k ∈ symBox N, modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k y) x _ = _
  rw [hfun_eq, hsum, sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hterm : (fun y ↦ modeCoeff L₁ L₂ h m u k * boxChar L₁ L₂ h k y) =
      mulCLeftCLM (modeCoeff L₁ L₂ h m u k) ∘ boxChar L₁ L₂ h k := rfl
  rw [hterm, (mulCLeftCLM (modeCoeff L₁ L₂ h m u k)).iteratedFDeriv_comp_left
    (contDiff_boxChar L₁ L₂ h k).contDiffAt (by simp)]
  have hbc : boxChar L₁ L₂ h k = fun y ↦ Complex.exp (phaseCLM L₁ L₂ h k y) :=
    funext (boxChar_eq_exp_phaseCLM L₁ L₂ h k)
  rw [hbc, iteratedFDeriv_exp_phase]
  simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, mulCLeftCLM,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    smul_apply, prodPhaseMLM_apply, phaseCLM_single, ← boxChar_eq_exp_phaseCLM, smul_eq_mul]
  ring

/-- The $L^2$ `lpNorm` equals the square root of the Bochner integral of `‖f x‖ ^ 2`. -/
theorem lpNorm_two_eq_sqrt_integral {α F : Type*} [MeasurableSpace α] [NormedAddCommGroup F]
    {μ : Measure α} {f : α → F} (hf : MemLp f 2 μ) :
    lpNorm f 2 μ = Real.sqrt (∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← toReal_eLpNorm,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, one_div]
  have hcon : (fun x ↦ ‖f x‖ₑ ^ (2 : ℝ)) = fun x ↦ ENNReal.ofReal (‖f x‖ ^ 2) := by
    ext x
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by positivity),
      Real.rpow_two]
  rw [hcon, ← ofReal_integral_eq_lintegral_ofReal (hf.norm.integrable_sq)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (by positivity),
    ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) _),
    Real.sqrt_eq_rpow, one_div]

private lemma setIntegral_periodicBox_norm_sq_iteratedFDeriv_trigSum_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m i : ℕ} (hi : i ≤ m) (u : PerH) (N : ℕ) :
    ∫ x in periodicBox L₁ L₂ h, ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2 ≤
      boxVol L₁ L₂ h * ‖u‖ ^ 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (periodicBox L₁ L₂ h)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact volume_periodicBox_lt_top L₁ L₂ h⟩
  have hcont_d : Continuous (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) :=
    (contDiff_trigSum L₁ L₂ h m u N).continuous_iteratedFDeriv (by simp)
  have hint_lhs : IntegrableOn (fun x ↦ ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2)
      (periodicBox L₁ L₂ h) volume :=
    ((hcont_d.norm.pow 2).continuousOn.integrableOn_compact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure
  have hint_term (α : Fin i → Fin 3) :
      IntegrableOn (fun x ↦ (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x
          fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) ^ 2)
        (periodicBox L₁ L₂ h) volume := by
    have hc : Continuous fun x ↦ (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x
        fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) ^ 2 :=
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin i ↦ EuclideanSpace ℝ (Fin 3)) ℝ
        (fun r ↦ EuclideanSpace.single (α r) (1 : ℝ))).continuous.comp hcont_d).pow 2
    exact (hc.continuousOn.integrableOn_compact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure
  have hhs : ∫ x in periodicBox L₁ L₂ h, ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2 ≤
      ∑ α : Fin i → Fin 3, ∫ x in periodicBox L₁ L₂ h,
        (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x
          fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) ^ 2 := by
    rw [← integral_finsetSum _ fun α _ ↦ hint_term α]
    exact setIntegral_mono_on hint_lhs (integrable_finsetSum _ fun α _ ↦ hint_term α)
      (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ hilbertSchmidt_norm_sq_le _
  have halpha (α : Fin i → Fin 3) :
      ∫ x in periodicBox L₁ L₂ h,
          (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x
            fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) ^ 2 ≤
        boxVol L₁ L₂ h * ∑ k ∈ symBox N,
          ‖modeCoeff L₁ L₂ h m u k‖ ^ 2 * ∏ r : Fin i, freqVec L₁ L₂ h k (α r) ^ 2 := by
    let c : (Fin 3 → ℤ) → ℂ := fun k ↦
      modeCoeff L₁ L₂ h m u k * ∏ r : Fin i, (Complex.I * (freqVec L₁ L₂ h k (α r) : ℂ))
    let F : EuclideanSpace ℝ (Fin 3) → ℂ := fun x ↦ ∑ k ∈ symBox N, c k * boxChar L₁ L₂ h k x
    have hF_cont : Continuous F :=
      (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_boxChar L₁ L₂ h k)).continuous
    have hF_mem : MemLp F 2 (volume.restrict (periodicBox L₁ L₂ h)) :=
      hF_cont.continuousOn.memLp_restrict_of_subset_isCompact
        (isBounded_periodicBox L₁ L₂ h).isCompact_closure
        (isOpen_periodicBox L₁ L₂ h).measurableSet subset_closure 2
    have hF_coeff (k : Fin 3 → ℤ) :
        boxFourierCoeffC L₁ L₂ h F k = if k ∈ symBox N then c k else 0 := by
      rw [boxFourierCoeffC_def]
      simp_rw [F, Finset.mul_sum]
      have hint (l : Fin 3 → ℤ) :
          IntegrableOn (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) *
            (c l * boxChar L₁ L₂ h l x)) (periodicBox L₁ L₂ h) volume := by
        have hc : Continuous fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) *
            (c l * boxChar L₁ L₂ h l x) :=
          (Complex.continuous_conj.comp (contDiff_boxChar L₁ L₂ h k).continuous).mul
            (continuous_const.mul (contDiff_boxChar L₁ L₂ h l).continuous)
        exact (hc.continuousOn.integrableOn_compact
          (isBounded_periodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure
      rw [integral_finsetSum _ fun l _ ↦ hint l, Finset.mul_sum]
      have hterm (l : Fin 3 → ℤ) :
          (boxVol L₁ L₂ h : ℂ)⁻¹ *
              ∫ x in periodicBox L₁ L₂ h,
                starRingEnd ℂ (boxChar L₁ L₂ h k x) * (c l * boxChar L₁ L₂ h l x) =
            if l = k then c k else 0 := by
        have hrw : (fun x ↦ starRingEnd ℂ (boxChar L₁ L₂ h k x) * (c l * boxChar L₁ L₂ h l x)) =
            fun x ↦ c l * (starRingEnd ℂ (boxChar L₁ L₂ h k x) * boxChar L₁ L₂ h l x) :=
          funext fun _ ↦ by ring
        rw [hrw, integral_const_mul, ← mul_assoc, mul_comm ((boxVol L₁ L₂ h : ℂ)⁻¹), mul_assoc]
        have hbc := boxFourierCoeffC_boxChar hL₁ hL₂ hh l k
        rw [boxFourierCoeffC_def] at hbc
        rw [hbc]
        split_ifs with hlk
        · subst hlk; ring
        · ring
      simp_rw [hterm, Finset.sum_ite_eq']
    have hparseval := hasSum_sq_boxFourierCoeffC hL₁ hL₂ hh hF_mem
    have hsum_eq : ∑' k, ‖boxFourierCoeffC L₁ L₂ h F k‖ ^ 2 = ∑ k ∈ symBox N, ‖c k‖ ^ 2 := by
      simp_rw [hF_coeff]
      rw [tsum_eq_sum (s := symBox N) (fun k hk ↦ by simp [hk])]
      refine Finset.sum_congr rfl fun k hk ↦ by simp [hk]
    have hvol_eq : ∫ x in periodicBox L₁ L₂ h, ‖F x‖ ^ 2 =
        boxVol L₁ L₂ h * ∑ k ∈ symBox N, ‖c k‖ ^ 2 := by
      have h1 := hparseval.tsum_eq
      rw [hsum_eq] at h1
      have hpos := boxVol_pos hL₁ hL₂ hh
      calc ∫ x in periodicBox L₁ L₂ h, ‖F x‖ ^ 2
        _ = boxVol L₁ L₂ h * ((boxVol L₁ L₂ h)⁻¹ * ∫ x in periodicBox L₁ L₂ h, ‖F x‖ ^ 2) := by
            field_simp [hpos.ne']
        _ = boxVol L₁ L₂ h * ∑ k ∈ symBox N, ‖c k‖ ^ 2 := by rw [← h1]
    have hre_le : ∫ x in periodicBox L₁ L₂ h,
          (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x
            fun r ↦ EuclideanSpace.single (α r) (1 : ℝ)) ^ 2 ≤
        ∫ x in periodicBox L₁ L₂ h, ‖F x‖ ^ 2 := by
      refine setIntegral_mono_on (hint_term α) (hF_mem.norm.integrable_sq)
        (isOpen_periodicBox L₁ L₂ h).measurableSet fun x _ ↦ ?_
      rw [iteratedFDeriv_trigSum_apply_basis]
      have h1 := Complex.abs_re_le_norm (F x)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine hre_le.trans (hvol_eq.trans ?_).le
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, norm_mul, norm_prod, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow]
    rw [← Finset.prod_pow]
    simp only [sq_abs]
  have htot := hhs.trans (Finset.sum_le_sum fun α _ ↦ halpha α)
  rw [← Finset.mul_sum, Finset.sum_comm] at htot
  refine htot.trans (mul_le_mul_of_nonneg_left ?_ (boxVol_pos hL₁ hL₂ hh).le)
  have hfreq_pow (k : Fin 3 → ℤ) :
      (∑ α : Fin i → Fin 3, ‖modeCoeff L₁ L₂ h m u k‖ ^ 2 *
          ∏ r : Fin i, freqVec L₁ L₂ h k (α r) ^ 2) ≤
        ‖u.1 k‖ ^ 2 := by
    rw [← Finset.mul_sum, ← Fintype.prod_sum fun (_ : Fin i) (j : Fin 3) ↦ freqVec L₁ L₂ h k j ^ 2]
    have hprod_eq : (∏ _ : Fin i, ∑ j : Fin 3, freqVec L₁ L₂ h k j ^ 2) =
        freqSq L₁ L₂ h k ^ i := by
      rw [← freqSq_def, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hprod_eq]
    have hle_w : freqSq L₁ L₂ h k ^ i ≤ sobolevWeight L₁ L₂ h m k := by
      have h1 : freqSq L₁ L₂ h k ^ i ≤ (1 + freqSq L₁ L₂ h k) ^ i :=
        pow_le_pow_left₀ (freqSq_nonneg L₁ L₂ h k) (by linarith) i
      exact h1.trans (sobolevWeight_mono hi k)
    have hmc_sq : ‖modeCoeff L₁ L₂ h m u k‖ ^ 2 * sobolevWeight L₁ L₂ h m k = ‖u.1 k‖ ^ 2 := by
      rw [modeCoeff_def, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (Real.sqrt_pos.mpr (sobolevWeight_pos L₁ L₂ h m k)), mul_pow, inv_pow,
        Real.sq_sqrt (sobolevWeight_pos L₁ L₂ h m k).le]
      field_simp [(sobolevWeight_pos L₁ L₂ h m k).ne']
    calc ‖modeCoeff L₁ L₂ h m u k‖ ^ 2 * freqSq L₁ L₂ h k ^ i
      _ ≤ ‖modeCoeff L₁ L₂ h m u k‖ ^ 2 * sobolevWeight L₁ L₂ h m k :=
          mul_le_mul_of_nonneg_left hle_w (sq_nonneg _)
      _ = ‖u.1 k‖ ^ 2 := hmc_sq
  calc ∑ k ∈ symBox N, ∑ α : Fin i → Fin 3,
          ‖modeCoeff L₁ L₂ h m u k‖ ^ 2 * ∏ r : Fin i, freqVec L₁ L₂ h k (α r) ^ 2
    _ ≤ ∑ k ∈ symBox N, ‖u.1 k‖ ^ 2 := Finset.sum_le_sum fun k _ ↦ hfreq_pow k
    _ ≤ ∑' k, ‖u.1 k‖ ^ 2 :=
        (hasSum_norm_sq_L2Freq u.1).summable.sum_le_tsum _ fun _ _ ↦ sq_nonneg _
    _ = ‖u‖ ^ 2 := (norm_sq_PerH u).symm

/-- Every coordinate hyperplane `{x : EuclideanSpace ℝ (Fin 3) | x j = c}` has measure 0. -/
theorem volume_coord_hyperplane_eq_zero (j : Fin 3) (c : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 3) | x j = c} = 0 := by
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) :=
    LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) j).toLinearMap
  have hS_ne : S ≠ ⊤ := by
    intro htop
    have hmem : EuclideanSpace.single j (1 : ℝ) ∈ S := by rw [htop]; trivial
    have h1 : (EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) j = 0 := hmem
    simp [EuclideanSpace.single] at h1
  have hS_vol : volume (S : Set (EuclideanSpace ℝ (Fin 3))) = 0 :=
    Measure.addHaar_submodule volume S hS_ne
  let a : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single j c
  have heq : {x : EuclideanSpace ℝ (Fin 3) | x j = c} = (· - a) ⁻¹' (S : Set _) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, SetLike.mem_coe, S, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, EuclideanSpace.proj, PiLp.proj_apply, PiLp.sub_apply, a,
      EuclideanSpace.single, PiLp.single_apply, ↓reduceIte, sub_eq_zero]
  rw [heq, show (· - a) = (· + (-a)) from funext fun _ ↦ sub_eq_add_neg _ _,
    measure_preimage_add_right volume (-a) (S : Set _), hS_vol]

/-- The complement in `extPeriodicBox L₁ L₂ h` of the 27 translated copies `extSubBox n` has
Lebesgue measure zero. -/
theorem volume_extPeriodicBox_diff_iUnion_extSubBox {L₁ L₂ h : ℝ} (hh : 0 < h) :
    volume (extPeriodicBox L₁ L₂ h \ ⋃ n : Fin 3 → Fin 3, extSubBox L₁ L₂ h n) = 0 := by
  let H : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 0 = 0} ∪ {x | x 0 = L₁} ∪ {x | x 1 = 0} ∪ {x | x 1 = L₂} ∪
      {x | x 2 = -h} ∪ {x | x 2 = h}
  have hsub : extPeriodicBox L₁ L₂ h \ ⋃ n : Fin 3 → Fin 3, extSubBox L₁ L₂ h n ⊆ H := by
    intro x ⟨hx, hnot⟩
    by_contra hxH
    have hx' := (mem_extPeriodicBox).mp hx
    have h0_ne0 : x 0 ≠ 0 := fun h0 ↦ hxH (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0)))))
    have h0_neL : x 0 ≠ L₁ := fun h0 ↦ hxH (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr h0)))))
    have h1_ne0 : x 1 ≠ 0 := fun h1 ↦ hxH (Or.inl (Or.inl (Or.inl (Or.inr h1))))
    have h1_neL : x 1 ≠ L₂ := fun h1 ↦ hxH (Or.inl (Or.inl (Or.inr h1)))
    have h2_nemh : x 2 ≠ -h := fun h2 ↦ hxH (Or.inl (Or.inr h2))
    have h2_neh : x 2 ≠ h := fun h2 ↦ hxH (Or.inr h2)
    let n0 : Fin 3 := if x 0 < 0 then 0 else if x 0 < L₁ then 1 else 2
    let n1 : Fin 3 := if x 1 < 0 then 0 else if x 1 < L₂ then 1 else 2
    let n2 : Fin 3 := if x 2 < -h then 0 else if x 2 < h then 1 else 2
    let n : Fin 3 → Fin 3 := ![n0, n1, n2]
    refine hnot (mem_iUnion.mpr ⟨n, hx, ?_⟩)
    change x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h
    rw [mem_periodicBox]
    have h0_in : 0 < x 0 - boxShiftVec L₁ L₂ h n 0 ∧ x 0 - boxShiftVec L₁ L₂ h n 0 < L₁ := by
      simp only [boxShiftVec_apply, perBoxPeriod_zero, n, Matrix.cons_val_zero, n0]
      split_ifs with hlt0 hlt1
      · norm_num; exact ⟨by linarith [hx'.1.1.1], by linarith⟩
      · norm_num; exact ⟨lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h0_ne0), hlt1⟩
      · norm_num; exact ⟨lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm h0_neL),
          by linarith [hx'.1.1.2]⟩
    have h1_in : 0 < x 1 - boxShiftVec L₁ L₂ h n 1 ∧ x 1 - boxShiftVec L₁ L₂ h n 1 < L₂ := by
      simp only [boxShiftVec_apply, perBoxPeriod_one, n, Matrix.cons_val_one, n1]
      split_ifs with hlt0 hlt1
      · norm_num; exact ⟨by linarith [hx'.1.2.1], by linarith⟩
      · norm_num; exact ⟨lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h1_ne0), hlt1⟩
      · norm_num; exact ⟨lt_of_le_of_ne (not_lt.mp hlt1) (Ne.symm h1_neL),
          by linarith [hx'.1.2.2]⟩
    have h2_in : -h < x 2 - boxShiftVec L₁ L₂ h n 2 ∧ x 2 - boxShiftVec L₁ L₂ h n 2 < h := by
      simp only [boxShiftVec_apply, perBoxPeriod_two, n, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, n2]
      split_ifs with hlt0 hlt1
      · norm_num; exact ⟨by linarith [hx'.2.1], by linarith⟩
      · norm_num; exact ⟨lt_of_le_of_ne (not_lt.mp hlt0) (Ne.symm h2_nemh), hlt1⟩
      · norm_num; exact ⟨lt_of_le_of_ne (by linarith [not_lt.mp hlt1])
          (by intro heq; exact h2_neh (by linarith)), by linarith [hx'.2.2]⟩
    exact ⟨⟨h0_in, h1_in⟩, h2_in⟩
  have hH_zero : volume H = 0 :=
    measure_union_null (measure_union_null (measure_union_null (measure_union_null
      (measure_union_null (volume_coord_hyperplane_eq_zero 0 0)
        (volume_coord_hyperplane_eq_zero 0 L₁))
      (volume_coord_hyperplane_eq_zero 1 0))
      (volume_coord_hyperplane_eq_zero 1 L₂))
      (volume_coord_hyperplane_eq_zero 2 (-h)))
      (volume_coord_hyperplane_eq_zero 2 h)
  exact measure_mono_null hsub hH_zero

/-- Two `IsAeBoxPeriodicOnExt` functions that agree a.e. on `periodicBox` agree a.e. on
`extPeriodicBox`. -/
theorem ae_eq_extPeriodicBox_of_periodicBox_of_isAeBoxPeriodicOnExt {L₁ L₂ h : ℝ} (hh : 0 < h)
    {f g : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hf : IsAeBoxPeriodicOnExt L₁ L₂ h f) (hg : IsAeBoxPeriodicOnExt L₁ L₂ h g)
    (heq : f =ᵐ[volume.restrict (periodicBox L₁ L₂ h)] g) :
    f =ᵐ[volume.restrict (extPeriodicBox L₁ L₂ h)] g := by
  have hsub_ae (n : Fin 3 → Fin 3) : f =ᵐ[volume.restrict (extSubBox L₁ L₂ h n)] g := by
    have hshift : (fun x ↦ f (x - boxShiftVec L₁ L₂ h n))
        =ᵐ[volume.restrict (extSubBox L₁ L₂ h n)] fun x ↦ g (x - boxShiftVec L₁ L₂ h n) := by
      have hmp : MeasurePreserving (fun x ↦ x + (-boxShiftVec L₁ L₂ h n)) volume volume :=
        measurePreserving_add_right volume (-boxShiftVec L₁ L₂ h n)
      have hbad : volume {x ∈ extSubBox L₁ L₂ h n |
          f (x - boxShiftVec L₁ L₂ h n) ≠ g (x - boxShiftVec L₁ L₂ h n)} = 0 := by
        have hinc : {x ∈ extSubBox L₁ L₂ h n |
            f (x - boxShiftVec L₁ L₂ h n) ≠ g (x - boxShiftVec L₁ L₂ h n)} ⊆
            (fun x ↦ x + (-boxShiftVec L₁ L₂ h n)) ⁻¹'
              {y ∈ periodicBox L₁ L₂ h | f y ≠ g y} := by
          intro x ⟨hx, hne⟩
          have hx2 : x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h := hx.2
          exact ⟨by simpa only [sub_eq_add_neg] using hx2,
            by simpa only [sub_eq_add_neg] using hne⟩
        refine measure_mono_null hinc ?_
        rw [hmp.measure_preimage_emb (measurableEmbedding_addRight (-boxShiftVec L₁ L₂ h n))]
        have hnull : volume.restrict (periodicBox L₁ L₂ h) {y | f y ≠ g y} = 0 :=
          ae_iff.mp heq
        rwa [Measure.restrict_apply' (isOpen_periodicBox L₁ L₂ h).measurableSet,
          inter_comm] at hnull
      have hopen : IsOpen (extSubBox L₁ L₂ h n) :=
        (isOpen_extPeriodicBox L₁ L₂ h).inter
          ((isOpen_periodicBox L₁ L₂ h).preimage (continuous_id.sub continuous_const))
      rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' hopen.measurableSet, inter_comm]
      exact hbad
    exact Filter.EventuallyEq.trans (hf n) (hshift.trans (Filter.EventuallyEq.symm (hg n)))
  rw [Filter.EventuallyEq, ae_iff,
    Measure.restrict_apply' (isOpen_extPeriodicBox L₁ L₂ h).measurableSet]
  set bad : Set (EuclideanSpace ℝ (Fin 3)) := {x | f x ≠ g x} ∩ extPeriodicBox L₁ L₂ h
  have hcov : bad ⊆ (extPeriodicBox L₁ L₂ h \ ⋃ n, extSubBox L₁ L₂ h n) ∪
      ⋃ n : Fin 3 → Fin 3, ({x | f x ≠ g x} ∩ extSubBox L₁ L₂ h n) := by
    intro x ⟨hne, hx⟩
    by_cases hu : x ∈ ⋃ n, extSubBox L₁ L₂ h n
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hu
      exact Or.inr (mem_iUnion.mpr ⟨n, hne, hn⟩)
    · exact Or.inl ⟨hx, hu⟩
  refine measure_mono_null hcov ?_
  refine measure_union_null (volume_extPeriodicBox_diff_iUnion_extSubBox hh) ?_
  refine measure_iUnion_null fun n ↦ ?_
  have hopen : IsOpen (extSubBox L₁ L₂ h n) :=
    (isOpen_extPeriodicBox L₁ L₂ h).inter
      ((isOpen_periodicBox L₁ L₂ h).preimage (continuous_id.sub continuous_const))
  have h1 := ae_iff.mp (hsub_ae n)
  rwa [Measure.restrict_apply' hopen.measurableSet] at h1

/-- 27-copy periodic integral bound on `extPeriodicBox L₁ L₂ h`. -/
theorem setIntegral_extPeriodicBox_le_of_isBoxPeriodic {L₁ L₂ h : ℝ} (hh : 0 < h)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ_cont : Continuous φ)
    (hφ_nn : ∀ x, 0 ≤ φ x) (hφ_per : IsBoxPeriodic L₁ L₂ h φ) :
    ∫ x in extPeriodicBox L₁ L₂ h, φ x ≤ 27 * ∫ x in periodicBox L₁ L₂ h, φ x := by
  have hint_ext : IntegrableOn φ (extPeriodicBox L₁ L₂ h) volume :=
    (hφ_cont.continuousOn.integrableOn_compact
      (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure
  have hint_box : IntegrableOn φ (periodicBox L₁ L₂ h) volume :=
    (hφ_cont.continuousOn.integrableOn_compact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure).mono_set subset_closure
  have hsub_le (n : Fin 3 → Fin 3) :
      ∫ x in extSubBox L₁ L₂ h n, φ x ≤ ∫ x in periodicBox L₁ L₂ h, φ x := by
    have hshift : ∀ x, φ (x - boxShiftVec L₁ L₂ h n) = φ x := fun x ↦ by
      have hstep (j : Fin 3) (c : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) :
          φ (y + EuclideanSpace.single j ((((c : ℤ) - 1 : ℤ) : ℝ) * perBoxPeriod L₁ L₂ h j)) =
            φ y := by
        have hpos (z : EuclideanSpace ℝ (Fin 3)) :
            φ (z + EuclideanSpace.single j (perBoxPeriod L₁ L₂ h j)) = φ z := by
          fin_cases j
          · exact hφ_per.1 z
          · exact hφ_per.2.1 z
          · exact hφ_per.2.2 z
        have hneg (z : EuclideanSpace ℝ (Fin 3)) :
            φ (z + EuclideanSpace.single j (-perBoxPeriod L₁ L₂ h j)) = φ z := by
          have h1 := hpos (z + EuclideanSpace.single j (-perBoxPeriod L₁ L₂ h j))
          have heq : z + EuclideanSpace.single j (-perBoxPeriod L₁ L₂ h j) +
              EuclideanSpace.single j (perBoxPeriod L₁ L₂ h j) = z := by
            ext i; fin_cases j <;> fin_cases i <;> simp [EuclideanSpace.single]
          rw [heq] at h1; exact h1.symm
        fin_cases c
        · simpa using hneg y
        · have h0 : EuclideanSpace.single j (0 : ℝ) = 0 := by ext i; simp [EuclideanSpace.single]
          simp [h0]
        · simpa using hpos y
      have hdecomp : x =
          (((x - boxShiftVec L₁ L₂ h n) +
            EuclideanSpace.single 0 ((((n 0 : ℤ) - 1 : ℤ) : ℝ) * perBoxPeriod L₁ L₂ h 0)) +
            EuclideanSpace.single 1 ((((n 1 : ℤ) - 1 : ℤ) : ℝ) * perBoxPeriod L₁ L₂ h 1)) +
            EuclideanSpace.single 2 ((((n 2 : ℤ) - 1 : ℤ) : ℝ) * perBoxPeriod L₁ L₂ h 2) := by
        ext j; fin_cases j <;> simp [boxShiftVec_apply, EuclideanSpace.single]
      conv_rhs => rw [hdecomp, hstep 2, hstep 1, hstep 0]
    have hmp : MeasurePreserving (fun x ↦ x + (-boxShiftVec L₁ L₂ h n)) volume volume :=
      measurePreserving_add_right volume (-boxShiftVec L₁ L₂ h n)
    have himg : (fun x ↦ x + (-boxShiftVec L₁ L₂ h n)) '' extSubBox L₁ L₂ h n ⊆
        periodicBox L₁ L₂ h := by
      rintro y ⟨x, hx, rfl⟩
      have hx2 : x - boxShiftVec L₁ L₂ h n ∈ periodicBox L₁ L₂ h := hx.2
      simpa only [sub_eq_add_neg] using hx2
    have hchg := hmp.setIntegral_image_emb
      (measurableEmbedding_addRight (-boxShiftVec L₁ L₂ h n)) φ (extSubBox L₁ L₂ h n)
    have hcongr : ∫ x in extSubBox L₁ L₂ h n, φ x =
        ∫ x in extSubBox L₁ L₂ h n, φ (x + (-boxShiftVec L₁ L₂ h n)) := by
      have hopen_sub : IsOpen (extSubBox L₁ L₂ h n) :=
        (isOpen_extPeriodicBox L₁ L₂ h).inter
          ((isOpen_periodicBox L₁ L₂ h).preimage (continuous_id.sub continuous_const))
      refine setIntegral_congr_fun hopen_sub.measurableSet fun x _ ↦ (hshift x).symm
    rw [hcongr, ← hchg]
    exact setIntegral_mono_set hint_box (Filter.Eventually.of_forall hφ_nn)
      (Filter.Eventually.of_forall himg)
  have hlint : ∫⁻ x in extPeriodicBox L₁ L₂ h, ENNReal.ofReal (φ x) ≤
      ∑ n : Fin 3 → Fin 3, ∫⁻ x in extSubBox L₁ L₂ h n, ENNReal.ofReal (φ x) := by
    have hcov : extPeriodicBox L₁ L₂ h =ᵐ[volume] ⋃ n : Fin 3 → Fin 3, extSubBox L₁ L₂ h n := by
      have hinc : ⋃ n : Fin 3 → Fin 3, extSubBox L₁ L₂ h n ⊆ extPeriodicBox L₁ L₂ h :=
        iUnion_subset fun _ ↦ inter_subset_left
      exact ae_eq_set.mpr
        ⟨volume_extPeriodicBox_diff_iUnion_extSubBox hh,
          measure_mono_null (sdiff_eq_empty.mpr hinc).subset measure_empty⟩
    rw [Measure.restrict_congr_set hcov]
    calc ∫⁻ x in ⋃ n : Fin 3 → Fin 3, extSubBox L₁ L₂ h n, ENNReal.ofReal (φ x)
      _ ≤ ∑' n : Fin 3 → Fin 3, ∫⁻ x in extSubBox L₁ L₂ h n, ENNReal.ofReal (φ x) :=
          lintegral_iUnion_le _ _
      _ = ∑ n : Fin 3 → Fin 3, ∫⁻ x in extSubBox L₁ L₂ h n, ENNReal.ofReal (φ x) :=
          tsum_fintype _
  have hreal : ∫ x in extPeriodicBox L₁ L₂ h, φ x ≤
      ∑ n : Fin 3 → Fin 3, ∫ x in extSubBox L₁ L₂ h n, φ x := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hint_ext (Filter.Eventually.of_forall hφ_nn)
    have h2 (n : Fin 3 → Fin 3) :
        ENNReal.ofReal (∫ x in extSubBox L₁ L₂ h n, φ x) =
          ∫⁻ x in extSubBox L₁ L₂ h n, ENNReal.ofReal (φ x) :=
      ofReal_integral_eq_lintegral_ofReal (hint_ext.mono_set inter_subset_left)
        (Filter.Eventually.of_forall hφ_nn)
    have hmeas_sub (n : Fin 3 → Fin 3) : MeasurableSet (extSubBox L₁ L₂ h n) :=
      ((isOpen_extPeriodicBox L₁ L₂ h).inter
        ((isOpen_periodicBox L₁ L₂ h).preimage (continuous_id.sub continuous_const))).measurableSet
    rw [← h1] at hlint
    simp_rw [← h2] at hlint
    rw [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦
      setIntegral_nonneg (hmeas_sub n) fun x _ ↦ hφ_nn x] at hlint
    exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg fun n _ ↦
      setIntegral_nonneg (hmeas_sub n) fun x _ ↦ hφ_nn x)).mp hlint
  calc ∫ x in extPeriodicBox L₁ L₂ h, φ x
    _ ≤ ∑ n : Fin 3 → Fin 3, ∫ x in extSubBox L₁ L₂ h n, φ x := hreal
    _ ≤ ∑ _ : Fin 3 → Fin 3, ∫ x in periodicBox L₁ L₂ h, φ x :=
        Finset.sum_le_sum fun n _ ↦ hsub_le n
    _ = 27 * ∫ x in periodicBox L₁ L₂ h, φ x := by
        simp [Finset.sum_const, Fintype.card_fin]

theorem lpNorm_iteratedFDeriv_trigSum_box_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m i : ℕ} (hi : i ≤ m) (u : PerH) (N : ℕ) :
    lpNorm (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) 2
        (volume.restrict (periodicBox L₁ L₂ h)) ≤
      Real.sqrt (boxVol L₁ L₂ h) * ‖u‖ := by
  have hcont : Continuous (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) :=
    (contDiff_trigSum L₁ L₂ h m u N).continuous_iteratedFDeriv (by simp)
  have hmem : MemLp (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) 2
      (volume.restrict (periodicBox L₁ L₂ h)) :=
    hcont.continuousOn.memLp_restrict_of_subset_isCompact
      (isBounded_periodicBox L₁ L₂ h).isCompact_closure
      (isOpen_periodicBox L₁ L₂ h).measurableSet subset_closure 2
  rw [lpNorm_two_eq_sqrt_integral hmem]
  calc Real.sqrt (∫ x in periodicBox L₁ L₂ h, ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2)
    _ ≤ Real.sqrt (boxVol L₁ L₂ h * ‖u‖ ^ 2) :=
        Real.sqrt_le_sqrt (setIntegral_periodicBox_norm_sq_iteratedFDeriv_trigSum_le
          hL₁ hL₂ hh hi u N)
    _ = Real.sqrt (boxVol L₁ L₂ h) * ‖u‖ := by
        rw [Real.sqrt_mul (boxVol_pos hL₁ hL₂ hh).le, Real.sqrt_sq (norm_nonneg u)]

theorem lpNorm_iteratedFDeriv_trigSum_ext_le {L₁ L₂ h : ℝ}
    (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hh : 0 < h) {m i : ℕ} (hi : i ≤ m) (u : PerH) (N : ℕ) :
    lpNorm (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) 2
        (volume.restrict (extPeriodicBox L₁ L₂ h)) ≤
      Real.sqrt (27 * boxVol L₁ L₂ h) * ‖u‖ := by
  have hcont : Continuous (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) :=
    (contDiff_trigSum L₁ L₂ h m u N).continuous_iteratedFDeriv (by simp)
  have hmem : MemLp (iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N)) 2
      (volume.restrict (extPeriodicBox L₁ L₂ h)) :=
    hcont.continuousOn.memLp_restrict_of_subset_isCompact
      (isBounded_extPeriodicBox L₁ L₂ h).isCompact_closure
      (isOpen_extPeriodicBox L₁ L₂ h).measurableSet subset_closure 2
  have hper : IsBoxPeriodic L₁ L₂ h
      (fun x ↦ ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2) := by
    have hshift_eq (a : EuclideanSpace ℝ (Fin 3))
        (hsh : ∀ x, trigSum L₁ L₂ h m u N (x + a) = trigSum L₁ L₂ h m u N x)
        (x : EuclideanSpace ℝ (Fin 3)) :
        ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) (x + a)‖ ^ 2 =
          ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2 := by
      have hcomp : iteratedFDeriv ℝ i (fun y ↦ trigSum L₁ L₂ h m u N (y + a)) x =
          iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) (x + a) :=
        iteratedFDeriv_comp_add_right i a x
      have hfun : (fun y ↦ trigSum L₁ L₂ h m u N (y + a)) = trigSum L₁ L₂ h m u N :=
        funext hsh
      rw [hfun] at hcomp
      rw [← hcomp]
    have htp := isBoxPeriodic_trigSum hL₁ hL₂ hh m u N
    rw [isBoxPeriodic_iff] at htp ⊢
    exact ⟨hshift_eq _ htp.1, hshift_eq _ htp.2.1, hshift_eq _ htp.2.2⟩
  rw [lpNorm_two_eq_sqrt_integral hmem]
  have hint : ∫ x in extPeriodicBox L₁ L₂ h, ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2 ≤
      27 * ∫ x in periodicBox L₁ L₂ h, ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2 :=
    setIntegral_extPeriodicBox_le_of_isBoxPeriodic hh
      (hcont.norm.pow 2) (fun _ ↦ sq_nonneg _) hper
  have hbox := setIntegral_periodicBox_norm_sq_iteratedFDeriv_trigSum_le hL₁ hL₂ hh hi u N
  calc Real.sqrt (∫ x in extPeriodicBox L₁ L₂ h, ‖iteratedFDeriv ℝ i (trigSum L₁ L₂ h m u N) x‖ ^ 2)
    _ ≤ Real.sqrt (27 * boxVol L₁ L₂ h * ‖u‖ ^ 2) := by
        refine Real.sqrt_le_sqrt (hint.trans ?_)
        nlinarith
    _ = Real.sqrt (27 * boxVol L₁ L₂ h) * ‖u‖ := by
        rw [Real.sqrt_mul (by have := boxVol_pos hL₁ hL₂ hh; positivity),
          Real.sqrt_sq (norm_nonneg u)]

end TrigPartialSums

end TauCeti.PDE
