module

public import PaperLib.Analysis.Holder.Periodic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Equicontinuity
import TauCeti.Analysis.Normed.Operator.Compact.Basic
import TauCeti.Topology.MetricSpace.Holder

/-!
# Second-Order Periodic Hölder Spaces, Real Fourier Coefficients, and Compact Embeddings

Extends `PaperLib.Analysis.Holder.Periodic` with reflection isometries `reflectL`, real Fourier
coefficients (`realMeanL`, `cosFourierCoeffL`, `sinFourierCoeffL`) and real Fejér uniqueness,
zero-mean periodic antiderivatives (`zeroMeanAntiderivL`, `zeroMeanAntiderivC2L`), the Banach space
`TauCeti.PeriodicC2HolderSpace` ($C_T^{2,\beta}$), and the compact embeddings
$C_T^{1,\beta} \hookrightarrow C_T^{0,\beta}$ and $C_T^{2,\beta} \hookrightarrow C_T^{1,\beta}$.
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace TauCeti

/-! ### 1. Reflection Isometries, Real Fourier Coefficients, and Zero-Mean Antiderivatives -/

namespace PeriodicHolderSpace
section Reflect
variable {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem lipschitzWith_neg_real : LipschitzWith 1 (fun t : ℝ ↦ -t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [dist_eq_norm, Real.norm_eq_abs, NNReal.coe_one, one_mul,
      show -x - -y = -(x - y) by ring, abs_neg, le_refl]

private def reflectHolder (u : PeriodicHolderSpace T β E) : HolderSpace β ℝ E :=
  HolderSpace.compLipschitzL (fun t : ℝ ↦ -t) lipschitzWith_neg_real u.toHolderSpace

private theorem reflectHolder_periodic (u : PeriodicHolderSpace T β E) :
    Function.Periodic (reflectHolder u) T := fun t ↦ by
  simp only [reflectHolder, HolderSpace.compLipschitzL_apply, toHolderSpace_apply]
  rw [neg_add, ← sub_eq_add_neg, u.apply_sub_period]

private theorem norm_reflect_le (u : PeriodicHolderSpace T β E) :
    ‖ofHolderSpace (reflectHolder u) (reflectHolder_periodic u)‖ ≤ ‖u‖ := by
  rw [norm_eq_toHolderSpace, norm_eq_toHolderSpace, toHolderSpace_ofHolderSpace]
  exact ((HolderSpace.compLipschitzL (α := β) (Y := E) (fun t : ℝ ↦ -t)
    lipschitzWith_neg_real).le_opNorm u.toHolderSpace).trans
    (mul_le_of_le_one_left (norm_nonneg _) (HolderSpace.norm_compLipschitzL_le_one _))

/-- Isometric reflection operator `(reflectL u) t = u (-t)` on `PeriodicHolderSpace T β E`. -/
def reflectL : PeriodicHolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E :=
  have hap (u : PeriodicHolderSpace T β E) (t : ℝ) :
      ofHolderSpace (reflectHolder u) (reflectHolder_periodic u) t = u (-t) :=
    (ofHolderSpace_apply _ _ t).trans (HolderSpace.compLipschitzL_apply lipschitzWith_neg_real _ t)
  LinearMap.mkContinuous
    { toFun := fun u ↦ ofHolderSpace (reflectHolder u) (reflectHolder_periodic u)
      map_add' := fun _ _ ↦ ext fun _ ↦ by simp [hap]
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp [hap] } 1 fun u ↦ by
    rw [one_mul]; exact norm_reflect_le u

@[simp, grind =] theorem reflectL_apply (u : PeriodicHolderSpace T β E) (t : ℝ) :
    reflectL u t = u (-t) :=
  (ofHolderSpace_apply _ _ t).trans (HolderSpace.compLipschitzL_apply lipschitzWith_neg_real _ t)

@[simp] theorem reflectL_reflectL (u : PeriodicHolderSpace T β E) :
    reflectL (reflectL u) = u := by ext t; simp

/-- `reflectL` is a linear isometry: `‖reflectL u‖ = ‖u‖`. -/
@[simp] theorem norm_reflectL (u : PeriodicHolderSpace T β E) : ‖reflectL u‖ = ‖u‖ := by
  have hle (v : PeriodicHolderSpace T β E) : ‖reflectL v‖ ≤ ‖v‖ := norm_reflect_le v
  exact le_antisymm (hle u) (by simpa only [reflectL_reflectL] using hle (reflectL u))
end Reflect

section RealFourier
variable {β : ℝ≥0}

private def mkWeightCLM (c : ℝ) (hc : 0 ≤ c) (φ : ℝ → ℝ) (hφc : Continuous φ)
    (hφb : ∀ t, |φ t| ≤ 1) : PeriodicHolderSpace (2 * Real.pi) β ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ c * ∫ t in (0 : ℝ)..(2 * Real.pi), u t * φ t
      map_add' := fun u v ↦ by
        simp only [add_apply, add_mul]
        have hu : Continuous (fun t : ℝ ↦ u t * φ t) := u.continuous.mul hφc
        have hv : Continuous (fun t : ℝ ↦ v t * φ t) := v.continuous.mul hφc
        rw [intervalIntegral.integral_add (hu.intervalIntegrable _ _) (hv.intervalIntegrable _ _),
          mul_add]
      map_smul' := fun r u ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc,
          intervalIntegral.integral_const_mul]; ring }
    (c * (2 * Real.pi)) fun u ↦ by
      change |c * ∫ t in (0 : ℝ)..(2 * Real.pi), u t * φ t| ≤ c * (2 * Real.pi) * ‖u‖
      rw [abs_mul, abs_of_nonneg hc]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
        (f := fun t ↦ u t * φ t) (C := ‖u‖) fun t _ ↦ by
          rw [norm_mul, Real.norm_eq_abs (φ t)]
          exact (mul_le_of_le_one_right (norm_nonneg _) (hφb t)).trans (u.norm_apply_le t)
      rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at hint
      nlinarith [mul_le_mul_of_nonneg_left hint hc]

private theorem norm_mkWeightCLM_le (c : ℝ) (hc : 0 ≤ c) (φ : ℝ → ℝ) (hφc : Continuous φ)
    (hφb : ∀ t, |φ t| ≤ 1) : ‖mkWeightCLM (β := β) c hc φ hφc hφb‖ ≤ c * (2 * Real.pi) :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Mean-value functional `u ↦ (2π)⁻¹ * ∫ t in 0..2π, u t` on `C_{2π}^{0,β}(ℝ, ℝ)`. -/
def realMeanL : PeriodicHolderSpace (2 * Real.pi) β ℝ →L[ℝ] ℝ :=
  mkWeightCLM (2 * Real.pi)⁻¹ (by positivity) (fun _ ↦ 1) continuous_const (fun _ ↦ by norm_num)

theorem realMeanL_def (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    realMeanL u = (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t := by
  change (2 * Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t * 1 = _; simp only [mul_one]

theorem norm_realMeanL_le_one : ‖realMeanL (β := β)‖ ≤ 1 :=
  (norm_mkWeightCLM_le (β := β) (2 * Real.pi)⁻¹ (by positivity) (fun _ ↦ 1) continuous_const
    (fun _ ↦ by norm_num)).trans_eq (inv_mul_cancel₀ Real.two_pi_pos.ne')

@[simp] theorem realMeanL_const (c : ℝ) :
    realMeanL (const (T := 2 * Real.pi) (β := β) c) = c := by
  rw [realMeanL_def]
  simp only [const_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [Real.two_pi_pos.ne']

@[simp] theorem realMeanL_phaseShiftL (θ : ℝ) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    realMeanL (phaseShiftL θ u) = realMeanL u := by
  rw [realMeanL_def, realMeanL_def]; congr 1
  have hsub := intervalIntegral.integral_comp_sub_right (u : ℝ → ℝ) θ (a := 0) (b := 2 * Real.pi)
  rw [zero_sub, sub_eq_add_neg, add_comm (2 * Real.pi)] at hsub
  simpa only [phaseShiftL_apply] using hsub.trans (by
    simpa only [zero_add] using u.periodic.intervalIntegral_add_eq (-θ) 0)

@[simp] theorem realMeanL_reflectL (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    realMeanL (reflectL u) = realMeanL u := by
  rw [realMeanL_def, realMeanL_def]; congr 1
  have hneg := intervalIntegral.integral_comp_neg (u : ℝ → ℝ) (a := 0) (b := 2 * Real.pi)
  have hper := u.periodic.intervalIntegral_add_eq (-(2 * Real.pi)) 0
  rw [neg_zero] at hneg; rw [neg_add_cancel, zero_add] at hper
  simpa only [reflectL_apply] using hneg.trans hper

/-- `n`-th real cosine Fourier coefficient CLM `u ↦ π⁻¹ * ∫ t in 0..2π, u t * cos (n * t)`. -/
def cosFourierCoeffL (n : ℕ) : PeriodicHolderSpace (2 * Real.pi) β ℝ →L[ℝ] ℝ :=
  mkWeightCLM Real.pi⁻¹ (by positivity) (fun t ↦ Real.cos ((n : ℝ) * t)) (by fun_prop)
    (fun t ↦ Real.abs_cos_le_one _)

theorem cosFourierCoeffL_def (n : ℕ) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    cosFourierCoeffL n u =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t * Real.cos ((n : ℝ) * t) := by rfl

theorem norm_cosFourierCoeffL_le (n : ℕ) : ‖cosFourierCoeffL (β := β) n‖ ≤ 2 :=
  (norm_mkWeightCLM_le (β := β) Real.pi⁻¹ (by positivity) (fun t ↦ Real.cos ((n : ℝ) * t))
    (by fun_prop) (fun t ↦ Real.abs_cos_le_one _)).trans_eq (by field_simp [Real.pi_pos.ne'])

/-- `n`-th real sine Fourier coefficient CLM `u ↦ π⁻¹ * ∫ t in 0..2π, u t * sin (n * t)`. -/
def sinFourierCoeffL (n : ℕ) : PeriodicHolderSpace (2 * Real.pi) β ℝ →L[ℝ] ℝ :=
  mkWeightCLM Real.pi⁻¹ (by positivity) (fun t ↦ Real.sin ((n : ℝ) * t)) (by fun_prop)
    (fun t ↦ Real.abs_sin_le_one _)

theorem sinFourierCoeffL_def (n : ℕ) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    sinFourierCoeffL n u =
      Real.pi⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi), u t * Real.sin ((n : ℝ) * t) := by rfl

theorem norm_sinFourierCoeffL_le (n : ℕ) : ‖sinFourierCoeffL (β := β) n‖ ≤ 2 :=
  (norm_mkWeightCLM_le (β := β) Real.pi⁻¹ (by positivity) (fun t ↦ Real.sin ((n : ℝ) * t))
    (by fun_prop) (fun t ↦ Real.abs_sin_le_one _)).trans_eq (by field_simp [Real.pi_pos.ne'])

theorem cosFourierCoeffL_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    cosFourierCoeffL n (const (T := 2 * Real.pi) (β := β) c) = 0 := by
  rw [cosFourierCoeffL_def]; simp only [const_apply, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left Real.cos (Nat.cast_ne_zero.mpr (by omega)),
    integral_cos, mul_zero, Real.sin_zero,
    show (n : ℝ) * (2 * Real.pi) = 0 + (n : ℕ) * (2 * Real.pi) by ring,
    Real.sin_add_nat_mul_two_pi, Real.sin_zero]; ring

theorem sinFourierCoeffL_const {n : ℕ} (hn : 1 ≤ n) (c : ℝ) :
    sinFourierCoeffL n (const (T := 2 * Real.pi) (β := β) c) = 0 := by
  rw [sinFourierCoeffL_def]; simp only [const_apply, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_comp_mul_left Real.sin (Nat.cast_ne_zero.mpr (by omega)),
    integral_sin, mul_zero, Real.cos_zero,
    show (n : ℝ) * (2 * Real.pi) = 0 + (n : ℕ) * (2 * Real.pi) by ring,
    Real.cos_add_nat_mul_two_pi, Real.cos_zero]; ring

/-- **Real Fejér uniqueness theorem** on `PeriodicHolderSpace (2 * π) β ℝ`. -/
theorem eq_zero_of_forall_realFourierCoeff_eq_zero {u : PeriodicHolderSpace (2 * Real.pi) β ℝ}
    (h0 : realMeanL u = 0)
    (hn : ∀ n : ℕ, 1 ≤ n → cosFourierCoeffL n u = 0 ∧ sinFourierCoeffL n u = 0) : u = 0 := by
  let w : PeriodicHolderSpace (2 * Real.pi) β ℂ := compLeftL Complex.ofRealCLM u
  have hcs (n : ℕ) (hn1 : 1 ≤ n) :
      (∫ t in (0 : ℝ)..(2 * Real.pi), u t * Real.cos ((n : ℝ) * t)) = 0 ∧
      (∫ t in (0 : ℝ)..(2 * Real.pi), u t * Real.sin ((n : ℝ) * t)) = 0 := by
    have ⟨hc, hs⟩ := hn n hn1; rw [cosFourierCoeffL_def] at hc; rw [sinFourierCoeffL_def] at hs
    exact ⟨(mul_eq_zero.mp hc).resolve_left (inv_ne_zero Real.pi_pos.ne'),
      (mul_eq_zero.mp hs).resolve_left (inv_ne_zero Real.pi_pos.ne')⟩
  have hw0 : ∀ k : ℤ, fourierCoeffL k w = 0 := fun k ↦ by
    have hcexp (t : ℝ) : Complex.exp (-((k : ℂ) * (t : ℂ) * Complex.I)) * (u t : ℂ) =
        ((u t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ) -
          ((u t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I := by
      rw [show -((k : ℂ) * (t : ℂ) * Complex.I) = (((-((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) by
        push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_neg, Real.sin_neg]; push_cast; ring
    have hc1 : Continuous (fun t : ℝ ↦ ((u t * Real.cos ((k : ℝ) * t) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (u.continuous.mul (by fun_prop))
    have hc2 : Continuous (fun t : ℝ ↦ ((u t * Real.sin ((k : ℝ) * t) : ℝ) : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp (u.continuous.mul (by fun_prop))).mul continuous_const
    rw [fourierCoeffL_def]; simp only [w, compLeftL_apply, Complex.ofRealCLM_apply, smul_eq_mul,
      hcexp]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable _ _) (hc2.intervalIntegrable _ _),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal]
    cases k with
    | ofNat m =>
      rcases m with _ | m
      · rw [realMeanL_def] at h0
        simp [(mul_eq_zero.mp h0).resolve_left (inv_ne_zero Real.two_pi_pos.ne')]
      · have ⟨hc, hs⟩ := hcs (m + 1) (Nat.succ_pos m)
        have hcast : ((Int.ofNat (m + 1) : ℤ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by simp
        rw [hcast, hc, hs]; simp
    | negSucc m =>
      have ⟨hc, hs⟩ := hcs (m + 1) (Nat.succ_pos m)
      have hcast : ((Int.negSucc m : ℤ) : ℝ) = -((m + 1 : ℕ) : ℝ) := by rw [Int.cast_negSucc]
      rw [hcast]; simp only [neg_mul, Real.cos_neg, Real.sin_neg, mul_neg,
        intervalIntegral.integral_neg, hc, hs]; simp
  ext t; exact Complex.ofReal_eq_zero.mp
    (by simpa [w] using DFunLike.congr_fun (eq_zero_of_forall_fourierCoeffL_eq_zero hw0) t)
end RealFourier

section ZeroMeanAntideriv
variable {β : ℝ≥0}

private def zeroMeanPart (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    PeriodicHolderSpace (2 * Real.pi) β ℝ := u - const (realMeanL u)

private theorem norm_zeroMeanPart_le (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    ‖zeroMeanPart u‖ ≤ 2 * ‖u‖ := by
  have hm : |realMeanL u| ≤ ‖u‖ := by
    simpa [Real.norm_eq_abs] using
      (realMeanL.le_opNorm u).trans (mul_le_of_le_one_left (norm_nonneg u) norm_realMeanL_le_one)
  have h1 := norm_sub_le u (const (realMeanL u))
  rw [norm_const, Real.norm_eq_abs] at h1; unfold zeroMeanPart; linarith

private def rawAntideriv (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, zeroMeanPart u s

private theorem hasDerivAt_rawAntideriv (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (t : ℝ) :
    HasDerivAt (rawAntideriv u) (zeroMeanPart u t) t :=
  intervalIntegral.integral_hasDerivAt_right ((zeroMeanPart u).continuous.intervalIntegrable _ _)
    ((zeroMeanPart u).continuous.stronglyMeasurableAtFilter _ _)
    (zeroMeanPart u).continuous.continuousAt

private theorem periodic_rawAntideriv (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    Function.Periodic (rawAntideriv u) (2 * Real.pi) := fun t ↦ by
  have hz : ∫ s in (0 : ℝ)..(2 * Real.pi), zeroMeanPart u s = 0 := by
    have h : realMeanL (zeroMeanPart u) = 0 := by simp [zeroMeanPart, map_sub, realMeanL_const]
    rw [realMeanL_def] at h; exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero Real.two_pi_pos.ne')
  unfold rawAntideriv
  rw [← intervalIntegral.integral_add_adjacent_intervals
    ((zeroMeanPart u).continuous.intervalIntegrable 0 t)
    ((zeroMeanPart u).continuous.intervalIntegrable t (t + 2 * Real.pi)),
    (zeroMeanPart u).periodic.intervalIntegral_add_eq t 0, zero_add, hz, add_zero]

private def zeroMeanAntiderivFun (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (t : ℝ) : ℝ :=
  rawAntideriv u t - (2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), rawAntideriv u s

private theorem hasDerivAt_zeroMeanAntiderivFun (u : PeriodicHolderSpace (2 * Real.pi) β ℝ)
    (t : ℝ) : HasDerivAt (zeroMeanAntiderivFun u) (zeroMeanPart u t) t :=
  (hasDerivAt_rawAntideriv u t).sub_const _

private theorem abs_zeroMeanAntiderivFun_le (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) (t : ℝ) :
    |zeroMeanAntiderivFun u t| ≤ 8 * Real.pi * ‖u‖ := by
  have hraw (r : ℝ) : |rawAntideriv u r| ≤ 4 * Real.pi * ‖u‖ := by
    set k : ℤ := ⌊r / (2 * Real.pi)⌋; set s : ℝ := r - (k : ℝ) * (2 * Real.pi)
    have hs0 : 0 ≤ s := by
      linarith [(le_div_iff₀ Real.two_pi_pos).mp (Int.floor_le (r / (2 * Real.pi)))]
    have hs1 : s ≤ 2 * Real.pi := by
      linarith [(div_lt_iff₀ Real.two_pi_pos).mp (Int.lt_floor_add_one (r / (2 * Real.pi)))]
    rw [show rawAntideriv u r = rawAntideriv u s from by
      have h := (periodic_rawAntideriv u).int_mul k s
      rwa [show s + (k : ℝ) * (2 * Real.pi) = r by ring] at h, rawAntideriv]
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := s)
      (f := fun q ↦ zeroMeanPart u q) (C := 2 * ‖u‖)
      fun q _ ↦ ((zeroMeanPart u).norm_apply_le q).trans (norm_zeroMeanPart_le u)
    rw [sub_zero, abs_of_nonneg hs0, Real.norm_eq_abs] at hint
    exact hint.trans (by nlinarith [norm_nonneg u])
  have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 2 * Real.pi)
    (f := rawAntideriv u) (C := 4 * Real.pi * ‖u‖) fun s _ ↦ by
      simpa [Real.norm_eq_abs] using hraw s
  rw [sub_zero, abs_of_pos Real.two_pi_pos, Real.norm_eq_abs] at hint
  have havg : |(2 * Real.pi)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi), rawAntideriv u s| ≤
      4 * Real.pi * ‖u‖ := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
    exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq
      (by field_simp [Real.two_pi_pos.ne'])
  exact (abs_sub _ _).trans (by linarith [hraw t])

private theorem lipschitzWith_zeroMeanAntiderivFun (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    LipschitzWith (2 * ‖u‖₊) (zeroMeanAntiderivFun u) := by
  refine lipschitzWith_of_nnNorm_deriv_le
    (fun t ↦ (hasDerivAt_zeroMeanAntiderivFun u t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_zeroMeanAntiderivFun u t).deriv, ← NNReal.coe_le_coe, coe_nnNorm,
    NNReal.coe_mul, NNReal.coe_ofNat, coe_nnNorm]
  exact ((zeroMeanPart u).norm_apply_le t).trans (norm_zeroMeanPart_le u)

private def zeroMeanAntiderivC1 (hβ : β ≤ 1) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    PeriodicC1HolderSpace (2 * Real.pi) β ℝ :=
  let hlip := lipschitzWith_zeroMeanAntiderivFun u
  let hM : ∀ t, ‖zeroMeanAntiderivFun u t‖ ≤ 8 * Real.pi * ‖u‖ := fun t ↦ by
    simpa [Real.norm_eq_abs] using abs_zeroMeanAntiderivFun_le u t
  ⟨ofBoundedContinuousFunction
      (BoundedContinuousFunction.ofNormedAddCommGroup (zeroMeanAntiderivFun u) hlip.continuous
        (8 * Real.pi * ‖u‖) hM)
      (by change MemHolder β (zeroMeanAntiderivFun u)
          exact (holderWith_of_lipschitzWith hβ (by positivity) hM hlip).memHolder)
      (fun t ↦ by change zeroMeanAntiderivFun u (t + 2 * Real.pi) = zeroMeanAntiderivFun u t
                  simp only [zeroMeanAntiderivFun, periodic_rawAntideriv u t]),
    zeroMeanPart u, fun t ↦ by
      convert hasDerivAt_zeroMeanAntiderivFun u t using 1
      exact funext fun s ↦ ofBoundedContinuousFunction_apply _ _ _ s⟩

private theorem zeroMeanAntiderivC1_apply (hβ : β ≤ 1) (u : PeriodicHolderSpace (2 * Real.pi) β ℝ)
    (t : ℝ) : zeroMeanAntiderivC1 hβ u t = zeroMeanAntiderivFun u t :=
  ofBoundedContinuousFunction_apply _ _ _ t

/-- Zero-mean periodic antiderivative CLM `C_{2π}^{0,β}(ℝ, ℝ) →L[ℝ] C_{2π}^{1,β}(ℝ, ℝ)` for
`β ≤ 1`, sending `u` to the zero-mean `2π`-periodic primitive of `u - const (realMeanL u)`. -/
def zeroMeanAntiderivL (hβ : β ≤ 1) :
    PeriodicHolderSpace (2 * Real.pi) β ℝ →L[ℝ] PeriodicC1HolderSpace (2 * Real.pi) β ℝ :=
  LinearMap.mkContinuous
    { toFun := zeroMeanAntiderivC1 hβ
      map_add' := fun u v ↦ PeriodicC1HolderSpace.ext fun t ↦ by
        simp only [zeroMeanAntiderivC1_apply, PeriodicC1HolderSpace.add_apply, zeroMeanAntiderivFun]
        have hraw (r : ℝ) : rawAntideriv (u + v) r = rawAntideriv u r + rawAntideriv v r := by
          unfold rawAntideriv
          simp_rw [show ∀ s, zeroMeanPart (u + v) s = zeroMeanPart u s + zeroMeanPart v s from
            fun s ↦ by simp only [zeroMeanPart, sub_apply, add_apply, const_apply, map_add]; ring]
          exact intervalIntegral.integral_add ((zeroMeanPart u).continuous.intervalIntegrable _ _)
            ((zeroMeanPart v).continuous.intervalIntegrable _ _)
        have hc (w : PeriodicHolderSpace (2 * Real.pi) β ℝ) : Continuous (rawAntideriv w) :=
          continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rawAntideriv w x).continuousAt
        simp_rw [hraw]; rw [intervalIntegral.integral_add ((hc u).intervalIntegrable _ _)
          ((hc v).intervalIntegrable _ _)]; ring
      map_smul' := fun c u ↦ PeriodicC1HolderSpace.ext fun t ↦ by
        simp only [zeroMeanAntiderivC1_apply, PeriodicC1HolderSpace.smul_apply, smul_eq_mul,
          RingHom.id_apply, zeroMeanAntiderivFun]
        have hraw (r : ℝ) : rawAntideriv (c • u) r = c * rawAntideriv u r := by
          unfold rawAntideriv
          simp_rw [show ∀ s, zeroMeanPart (c • u) s = c * zeroMeanPart u s from fun s ↦ by
            simp only [zeroMeanPart, sub_apply, smul_apply, const_apply, smul_eq_mul, map_smul]
            ring]; exact intervalIntegral.integral_const_mul c _
        simp_rw [hraw, intervalIntegral.integral_const_mul]; ring }
    (8 * Real.pi + (16 * Real.pi) ^ (1 - (β : ℝ)) * (2 : ℝ) ^ (β : ℝ) + 2) fun u ↦ by
      have hM : ∀ t, ‖zeroMeanAntiderivFun u t‖ ≤ 8 * Real.pi * ‖u‖ := fun t ↦ by
        simpa [Real.norm_eq_abs] using abs_zeroMeanAntiderivFun_le u t
      have hcoe : ((zeroMeanAntiderivC1 hβ u).toHolder : ℝ → ℝ) = zeroMeanAntiderivFun u :=
        funext (zeroMeanAntiderivC1_apply hβ u)
      have hle := norm_le_of_norm_le_of_holderWith (u := (zeroMeanAntiderivC1 hβ u).toHolder)
        (M := 8 * Real.pi * ‖u‖) (by positivity)
        (fun t ↦ by simpa [zeroMeanAntiderivC1_apply] using hM t)
        (hcoe ▸ holderWith_of_lipschitzWith hβ (by positivity) hM
          (lipschitzWith_zeroMeanAntiderivFun u))
      have h0 : ‖(zeroMeanAntiderivC1 hβ u).toHolder‖ ≤
          8 * Real.pi * ‖u‖ + (16 * Real.pi) ^ (1 - (β : ℝ)) * (2 : ℝ) ^ (β : ℝ) * ‖u‖ := by
        refine hle.trans_eq ?_
        change 8 * Real.pi * ‖u‖ +
            (2 * (8 * Real.pi * ‖u‖)) ^ (1 - (β : ℝ)) * (2 * ‖u‖) ^ (β : ℝ) = _
        rw [show 2 * (8 * Real.pi * ‖u‖) = (16 * Real.pi) * ‖u‖ by ring,
          Real.mul_rpow (by positivity) (norm_nonneg u),
          Real.mul_rpow (by positivity) (norm_nonneg u)]
        rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
        · rw [← hu0]; by_cases hβz : (β : ℝ) = 0 <;> simp [hβz, Real.zero_rpow]
        · calc _ = 8 * Real.pi * ‖u‖ + (16 * Real.pi) ^ (1 - (β : ℝ)) * (2 : ℝ) ^ (β : ℝ) *
                (‖u‖ ^ (1 - (β : ℝ)) * ‖u‖ ^ (β : ℝ)) := by ring
            _ = _ := by rw [← Real.rpow_add hupos, sub_add_cancel, Real.rpow_one]
      change ‖(zeroMeanAntiderivC1 hβ u).toHolder‖ + ‖zeroMeanPart u‖ ≤ _
      linarith [norm_zeroMeanPart_le u]

theorem derivL_zeroMeanAntiderivL (hβ : β ≤ 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    PeriodicC1HolderSpace.derivL (zeroMeanAntiderivL hβ u) = u - const (realMeanL u) := by
  rw [PeriodicC1HolderSpace.derivL_apply]; rfl

theorem derivL_zeroMeanAntiderivL_of_realMeanL_eq_zero (hβ : β ≤ 1)
    {u : PeriodicHolderSpace (2 * Real.pi) β ℝ} (hu : realMeanL u = 0) :
    PeriodicC1HolderSpace.derivL (zeroMeanAntiderivL hβ u) = u := by
  rw [derivL_zeroMeanAntiderivL, hu, const_zero, sub_zero]

@[simp] theorem realMeanL_zeroMeanAntiderivL (hβ : β ≤ 1)
    (u : PeriodicHolderSpace (2 * Real.pi) β ℝ) :
    realMeanL (zeroMeanAntiderivL hβ u).toHolder = 0 := by
  rw [realMeanL_def]
  have heq : ∀ t, (zeroMeanAntiderivL hβ u).toHolder t = zeroMeanAntiderivFun u t :=
    zeroMeanAntiderivC1_apply hβ u
  simp_rw [heq, zeroMeanAntiderivFun]
  have hc : Continuous (rawAntideriv u) :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_rawAntideriv u x).continuousAt
  rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]; field_simp [Real.two_pi_pos.ne']; ring
end ZeroMeanAntideriv
end PeriodicHolderSpace

namespace PeriodicC1HolderSpace
section ReflectAndMean
variable {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Isometric reflection operator `(reflectL u) t = u (-t)` on `PeriodicC1HolderSpace T β E`. -/
def reflectL : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨PeriodicHolderSpace.reflectL u.toHolder,
        -(PeriodicHolderSpace.reflectL u.derivHolder), fun t ↦ by
          have h := (u.hasDerivAt (-t)).scomp t (hasDerivAt_neg t)
          rw [neg_one_smul] at h; convert h using 1
          · exact funext fun s ↦ PeriodicHolderSpace.reflectL_apply u.toHolder s
          · rw [PeriodicHolderSpace.neg_apply, PeriodicHolderSpace.reflectL_apply]⟩
      map_add' := fun _ _ ↦ toHolder_injective (by simp [map_add])
      map_smul' := fun _ _ ↦ toHolder_injective (by simp [map_smul]) } 1 fun u ↦ by
    change ‖PeriodicHolderSpace.reflectL u.toHolder‖ +
      ‖-(PeriodicHolderSpace.reflectL u.derivHolder)‖ ≤ 1 * ‖u‖
    rw [one_mul, norm_neg, PeriodicHolderSpace.norm_reflectL, PeriodicHolderSpace.norm_reflectL,
      norm_def]

@[simp, grind =] theorem reflectL_apply (u : PeriodicC1HolderSpace T β E) (t : ℝ) :
    reflectL u t = u (-t) := PeriodicHolderSpace.reflectL_apply u.toHolder t

@[simp] theorem toHolder_reflectL (u : PeriodicC1HolderSpace T β E) :
    (reflectL u).toHolder = PeriodicHolderSpace.reflectL u.toHolder := by rfl

@[simp] theorem derivHolder_reflectL (u : PeriodicC1HolderSpace T β E) :
    (reflectL u).derivHolder = -(PeriodicHolderSpace.reflectL u.derivHolder) := by rfl

theorem derivL_reflectL (u : PeriodicC1HolderSpace T β E) :
    derivL (reflectL u) = -(PeriodicHolderSpace.reflectL (derivL u)) := by
  rw [derivL_apply, derivL_apply]; rfl

@[simp] theorem reflectL_reflectL (u : PeriodicC1HolderSpace T β E) :
    reflectL (reflectL u) = u := by ext t; simp

@[simp] theorem norm_reflectL (u : PeriodicC1HolderSpace T β E) : ‖reflectL u‖ = ‖u‖ := by
  rw [norm_def, toHolder_reflectL, derivHolder_reflectL, norm_neg,
    PeriodicHolderSpace.norm_reflectL, PeriodicHolderSpace.norm_reflectL, ← norm_def]

/-- Every derivative of a `2π`-periodic `C^{1,β}` function has zero mean. -/
@[simp] theorem realMeanL_derivHolder (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) :
    PeriodicHolderSpace.realMeanL u.derivHolder = 0 := by
  rw [PeriodicHolderSpace.realMeanL_def, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ ↦ u.hasDerivAt t) (u.derivHolder.continuous.intervalIntegrable _ _),
    show u (2 * Real.pi) = u 0 by simpa using u.periodic 0, sub_self, mul_zero]

/-- Uniqueness of the zero-mean periodic primitive in `PeriodicC1HolderSpace`. -/
theorem eq_zeroMeanAntiderivL_of_derivL_eq (hβ : β ≤ 1)
    {u : PeriodicHolderSpace (2 * Real.pi) β ℝ} {v : PeriodicC1HolderSpace (2 * Real.pi) β ℝ}
    (hd : derivL v = u) (hm : PeriodicHolderSpace.realMeanL v.toHolder = 0) :
    v = PeriodicHolderSpace.zeroMeanAntiderivL hβ u := by
  have hu0 : PeriodicHolderSpace.realMeanL u = 0 := by
    rw [← hd, derivL_apply]; exact realMeanL_derivHolder v
  set w := v - PeriodicHolderSpace.zeroMeanAntiderivL hβ u
  have hw0 : w.derivHolder = 0 := by
    rw [derivHolder_sub, ← derivL_apply, ← derivL_apply, hd,
      PeriodicHolderSpace.derivL_zeroMeanAntiderivL_of_realMeanL_eq_zero hβ hu0, sub_self]
  have hw_deriv : ∀ t, HasDerivAt (w : ℝ → ℝ) 0 t := fun t ↦ by simpa [hw0] using w.hasDerivAt t
  have hw_const : ∀ t, w t = w 0 := fun t ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hw_deriv x).differentiableAt)
      (fun x ↦ (hw_deriv x).deriv) t 0
  have hw_mean : PeriodicHolderSpace.realMeanL w.toHolder = 0 := by
    rw [toHolder_sub, map_sub, hm, PeriodicHolderSpace.realMeanL_zeroMeanAntiderivL, sub_self]
  rw [show w.toHolder = PeriodicHolderSpace.const (w 0) from
    PeriodicHolderSpace.ext fun t ↦ by simp [hw_const t], PeriodicHolderSpace.realMeanL_const]
    at hw_mean
  exact sub_eq_zero.mp (ext fun t ↦ by rw [hw_const t, hw_mean, zero_apply])
end ReflectAndMean
end PeriodicC1HolderSpace

/-! ### 2. The Second-Order Periodic Hölder Space `PeriodicC2HolderSpace` -/

/-- The Banach space `C_T^{2,β}(ℝ, E)` built atop `PeriodicC1HolderSpace` with exact sum norm
`‖u‖ = ‖u.toC1‖ + ‖u.secondDerivHolder‖`. -/
structure PeriodicC2HolderSpace (T : ℝ) (β : ℝ≥0) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- The underlying `T`-periodic `C^{1,β}` function. -/
  toC1 : PeriodicC1HolderSpace T β E
  /-- The first derivative as a `T`-periodic `C^{1,β}` function. -/
  derivC1 : PeriodicC1HolderSpace T β E
  toC1_derivHolder_eq : toC1.derivHolder = derivC1.toHolder

namespace PeriodicC2HolderSpace
section Basic
variable {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The underlying `T`-periodic `C^{0,β}` function. -/
def toHolder (u : PeriodicC2HolderSpace T β E) : PeriodicHolderSpace T β E := u.toC1.toHolder

/-- The first derivative as a `T`-periodic `C^{0,β}` function. -/
def derivHolder (u : PeriodicC2HolderSpace T β E) : PeriodicHolderSpace T β E := u.derivC1.toHolder

/-- The second derivative as a `T`-periodic `C^{0,β}` function. -/
def secondDerivHolder (u : PeriodicC2HolderSpace T β E) : PeriodicHolderSpace T β E :=
  u.derivC1.derivHolder

instance : FunLike (PeriodicC2HolderSpace T β E) ℝ E where
  coe u := u.toC1
  coe_injective u v h := by
    cases u with | mk u₁ u₂ hu =>
    cases v with | mk v₁ v₂ hv =>
    have h1 : u₁ = v₁ := PeriodicC1HolderSpace.ext fun t ↦ congrFun h t
    subst h1; cases PeriodicC1HolderSpace.toHolder_injective (hu.symm.trans hv); rfl

@[ext] theorem ext {u v : PeriodicC2HolderSpace T β E} (h : ∀ t : ℝ, u t = v t) : u = v :=
  DFunLike.ext u v h

@[simp, grind =] theorem toC1_apply (u : PeriodicC2HolderSpace T β E) (t : ℝ) : u.toC1 t = u t :=
  rfl

@[simp, grind =] theorem toHolder_apply (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    u.toHolder t = u t := by rfl

@[simp, grind =] theorem derivC1_apply (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    u.derivC1 t = u.derivHolder t := by rfl

theorem toC1_injective : Function.Injective (toC1 : PeriodicC2HolderSpace T β E → _) :=
  fun _ _ h ↦ ext fun t ↦ by rw [← toC1_apply, ← toC1_apply, h]

theorem toHolder_injective : Function.Injective (toHolder : PeriodicC2HolderSpace T β E → _) :=
  fun _ _ h ↦ toC1_injective (PeriodicC1HolderSpace.toHolder_injective h)

theorem hasDerivAt (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    HasDerivAt (u : ℝ → E) (u.derivHolder t) t := by
  convert u.toC1.hasDerivAt t using 1; rw [derivHolder, u.toC1_derivHolder_eq]

theorem hasDerivAt_deriv (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    HasDerivAt (u.derivHolder : ℝ → E) (u.secondDerivHolder t) t := u.derivC1.hasDerivAt t

@[simp, grind =] theorem deriv_eq (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    deriv (u : ℝ → E) t = u.derivHolder t := (u.hasDerivAt t).deriv

@[simp, grind =] theorem deriv_deriv_eq (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    deriv (u.derivHolder : ℝ → E) t = u.secondDerivHolder t := (u.hasDerivAt_deriv t).deriv

theorem periodic (u : PeriodicC2HolderSpace T β E) : Function.Periodic u T := u.toC1.periodic

instance : Zero (PeriodicC2HolderSpace T β E) := ⟨⟨0, 0, rfl⟩⟩

instance : Add (PeriodicC2HolderSpace T β E) :=
  ⟨fun u v ↦ ⟨u.toC1 + v.toC1, u.derivC1 + v.derivC1,
    by simp [u.toC1_derivHolder_eq, v.toC1_derivHolder_eq]⟩⟩

instance : Neg (PeriodicC2HolderSpace T β E) :=
  ⟨fun u ↦ ⟨-u.toC1, -u.derivC1, by simp [u.toC1_derivHolder_eq]⟩⟩

instance : Sub (PeriodicC2HolderSpace T β E) :=
  ⟨fun u v ↦ ⟨u.toC1 - v.toC1, u.derivC1 - v.derivC1,
    by simp [u.toC1_derivHolder_eq, v.toC1_derivHolder_eq]⟩⟩

instance : SMul ℝ (PeriodicC2HolderSpace T β E) :=
  ⟨fun c u ↦ ⟨c • u.toC1, c • u.derivC1, by simp [u.toC1_derivHolder_eq]⟩⟩

instance : SMul ℕ (PeriodicC2HolderSpace T β E) :=
  ⟨fun n u ↦ ⟨n • u.toC1, n • u.derivC1, by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ]; simp [u.toC1_derivHolder_eq]⟩⟩

instance : SMul ℤ (PeriodicC2HolderSpace T β E) :=
  ⟨fun m u ↦ ⟨m • u.toC1, m • u.derivC1, by
    rw [← Int.cast_smul_eq_zsmul ℝ, ← Int.cast_smul_eq_zsmul ℝ]; simp [u.toC1_derivHolder_eq]⟩⟩

section AlgSimp
variable (u v : PeriodicC2HolderSpace T β E) (c t : ℝ) (n : ℕ) (m : ℤ)
@[simp] theorem toC1_zero : (0 : PeriodicC2HolderSpace T β E).toC1 = 0 := rfl

@[simp] theorem toC1_add : (u + v).toC1 = u.toC1 + v.toC1 := rfl

@[simp] theorem toC1_neg : (-u).toC1 = -u.toC1 := rfl

@[simp] theorem toC1_sub : (u - v).toC1 = u.toC1 - v.toC1 := rfl

@[simp] theorem toC1_smul : (c • u).toC1 = c • u.toC1 := rfl

@[simp] theorem toC1_nsmul : (n • u).toC1 = n • u.toC1 := rfl

@[simp] theorem toC1_zsmul : (m • u).toC1 = m • u.toC1 := rfl

@[simp] theorem derivC1_add : (u + v).derivC1 = u.derivC1 + v.derivC1 := rfl

@[simp] theorem derivC1_sub : (u - v).derivC1 = u.derivC1 - v.derivC1 := rfl

@[simp] theorem derivC1_smul : (c • u).derivC1 = c • u.derivC1 := rfl

@[simp] theorem secondDerivHolder_add :
    (u + v).secondDerivHolder = u.secondDerivHolder + v.secondDerivHolder := by rfl

@[simp] theorem secondDerivHolder_smul :
    (c • u).secondDerivHolder = c • u.secondDerivHolder := by rfl

@[simp, grind =] theorem zero_apply : (0 : PeriodicC2HolderSpace T β E) t = 0 :=
  PeriodicC1HolderSpace.zero_apply t

@[simp, grind =] theorem add_apply : (u + v) t = u t + v t := by rw [← toC1_apply]; simp

@[simp, grind =] theorem neg_apply : (-u) t = -u t := PeriodicC1HolderSpace.neg_apply u.toC1 t

@[simp, grind =] theorem sub_apply : (u - v) t = u t - v t := by rw [← toC1_apply]; simp

@[simp, grind =] theorem smul_apply : (c • u) t = c • u t := by rw [← toC1_apply]; simp
end AlgSimp

instance : AddCommGroup (PeriodicC2HolderSpace T β E) :=
  Function.Injective.addCommGroup toC1 toC1_injective toC1_zero toC1_add toC1_neg toC1_sub
    (fun u n ↦ toC1_nsmul u n) (fun u m ↦ toC1_zsmul u m)

instance : Module ℝ (PeriodicC2HolderSpace T β E) :=
  Function.Injective.module ℝ
    ({ toFun := toC1, map_zero' := toC1_zero, map_add' := toC1_add } :
      PeriodicC2HolderSpace T β E →+ PeriodicC1HolderSpace T β E)
    toC1_injective fun c u ↦ toC1_smul u c

/-- Exact `ℓ¹`-sum norm `‖u‖ = ‖u.toC1‖ + ‖u.secondDerivHolder‖`. -/
instance instNorm : Norm (PeriodicC2HolderSpace T β E) := ⟨fun u ↦ ‖u.toC1‖ + ‖u.secondDerivHolder‖⟩

theorem norm_eq_toC1_add (u : PeriodicC2HolderSpace T β E) :
    ‖u‖ = ‖u.toC1‖ + ‖u.secondDerivHolder‖ := rfl

theorem norm_def (u : PeriodicC2HolderSpace T β E) :
    ‖u‖ = ‖u.toHolder‖ + ‖u.derivHolder‖ + ‖u.secondDerivHolder‖ := by
  rw [norm_eq_toC1_add, PeriodicC1HolderSpace.norm_def, u.toC1_derivHolder_eq]; rfl

instance instNormedAddCommGroup : NormedAddCommGroup (PeriodicC2HolderSpace T β E) :=
  NormedAddCommGroup.ofCore
    { norm_nonneg := fun u ↦ add_nonneg (norm_nonneg u.toC1) (norm_nonneg u.secondDerivHolder)
      norm_smul := fun (c : ℝ) u ↦ by
        rw [norm_eq_toC1_add, norm_eq_toC1_add, toC1_smul, secondDerivHolder_smul,
          norm_smul, norm_smul, mul_add]
      norm_triangle := fun u v ↦ by
        rw [norm_eq_toC1_add, norm_eq_toC1_add, norm_eq_toC1_add, toC1_add, secondDerivHolder_add]
        linarith [norm_add_le u.toC1 v.toC1, norm_add_le u.secondDerivHolder v.secondDerivHolder]
      norm_eq_zero_iff := fun u ↦ by
        rw [norm_eq_toC1_add]
        refine ⟨fun h ↦ toC1_injective (norm_eq_zero.mp (le_antisymm
          (by linarith [norm_nonneg u.secondDerivHolder]) (norm_nonneg _))), ?_⟩
        rintro rfl; change ‖(0 : PeriodicC1HolderSpace T β E)‖ +
          ‖(0 : PeriodicHolderSpace T β E)‖ = 0; simp }

instance instNormedSpace : NormedSpace ℝ (PeriodicC2HolderSpace T β E) where
  norm_smul_le c u := by
    rw [norm_eq_toC1_add, toC1_smul, secondDerivHolder_smul, norm_smul, norm_smul, ← mul_add,
      norm_eq_toC1_add]

/-- `PeriodicC2HolderSpace T β E` is a Banach space whenever `E` is complete. -/
instance instCompleteSpace [CompleteSpace E] : CompleteSpace (PeriodicC2HolderSpace T β E) :=
  Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
    have hlip₁ : LipschitzWith 1 (toC1 : PeriodicC2HolderSpace T β E → _) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, norm_eq_toC1_add, toC1_sub]
        exact le_add_of_nonneg_right (norm_nonneg _)
    have hlip₂ : LipschitzWith 1 (derivC1 : PeriodicC2HolderSpace T β E → _) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul, ← derivC1_sub,
          PeriodicC1HolderSpace.norm_def, norm_def]
        change ‖(x - y).derivHolder‖ + ‖(x - y).secondDerivHolder‖ ≤ _
        linarith [norm_nonneg (x - y).toHolder]
    obtain ⟨f, hf⟩ := cauchySeq_tendsto_of_complete (hlip₁.uniformContinuous.comp_cauchySeq hu)
    obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hlip₂.uniformContinuous.comp_cauchySeq hu)
    have hfg : f.derivHolder = g.toHolder := tendsto_nhds_unique
      (by simpa [Function.comp_def, fun n ↦ (u n).toC1_derivHolder_eq] using
        (PeriodicC1HolderSpace.derivL.continuous.tendsto f).comp hf)
      (by simpa [Function.comp_def] using
        (PeriodicC1HolderSpace.toHolderL.continuous.tendsto g).comp hg)
    refine ⟨⟨f, g, hfg⟩, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    have hg2 : Tendsto (fun n ↦ (u n).secondDerivHolder) atTop (𝓝 g.derivHolder) := by
      simpa [Function.comp_def, secondDerivHolder] using
        (PeriodicC1HolderSpace.derivL.continuous.tendsto g).comp hg
    simpa [norm_eq_toC1_add, secondDerivHolder] using
      (tendsto_iff_norm_sub_tendsto_zero.mp hf).add (tendsto_iff_norm_sub_tendsto_zero.mp hg2)

/-- Inclusion `PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β E`. -/
def toC1L : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := toC1, map_add' := toC1_add, map_smul' := fun c u ↦ toC1_smul u c }
    1 fun u ↦ by rw [one_mul, norm_eq_toC1_add]; exact le_add_of_nonneg_right (norm_nonneg _)

@[simp] theorem toC1L_apply (u : PeriodicC2HolderSpace T β E) : toC1L u = u.toC1 := by rfl

theorem norm_toC1L_le_one : ‖toC1L (T := T) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Inclusion `PeriodicC2HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E`. -/
def toHolderL : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E :=
  PeriodicC1HolderSpace.toHolderL.comp toC1L

@[simp] theorem toHolderL_apply (u : PeriodicC2HolderSpace T β E) : toHolderL u = u.toHolder := by
  simp [toHolderL, toHolder]

theorem norm_toHolderL_le_one : ‖toHolderL (T := T) (β := β) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, toHolderL_apply, norm_def]
    linarith [norm_nonneg u.derivHolder, norm_nonneg u.secondDerivHolder]

/-- Differentiation operator `PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β E`. -/
def derivL : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := derivC1, map_add' := derivC1_add, map_smul' := fun c u ↦ derivC1_smul u c }
    1 fun u ↦ by
      change ‖u.derivC1‖ ≤ 1 * ‖u‖; rw [one_mul, PeriodicC1HolderSpace.norm_def, norm_def]
      change ‖u.derivHolder‖ + ‖u.secondDerivHolder‖ ≤ _; linarith [norm_nonneg u.toHolder]

@[simp] theorem derivL_apply (u : PeriodicC2HolderSpace T β E) : derivL u = u.derivC1 := by rfl

theorem norm_derivL_le_one : ‖derivL (T := T) (β := β) (E := E)‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- Second-derivative operator `PeriodicC2HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E`. -/
def secondDerivL : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicHolderSpace T β E :=
  PeriodicC1HolderSpace.derivL.comp derivL

@[simp] theorem secondDerivL_apply (u : PeriodicC2HolderSpace T β E) :
    secondDerivL u = u.secondDerivHolder := by simp [secondDerivL, secondDerivHolder]

theorem norm_secondDerivL_le_one : ‖secondDerivL (T := T) (β := β) (E := E)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, secondDerivL_apply, norm_eq_toC1_add]; exact le_add_of_nonneg_left (norm_nonneg _)

/-- Evaluation at `t : ℝ` as a continuous `ℝ`-linear map. -/
def evalCLM (t : ℝ) : PeriodicC2HolderSpace T β E →L[ℝ] E :=
  (PeriodicHolderSpace.evalCLM t).comp toHolderL

@[simp, grind =] theorem evalCLM_apply (t : ℝ) (u : PeriodicC2HolderSpace T β E) :
    evalCLM t u = u t := by simp [evalCLM]

theorem norm_evalCLM_le_one (t : ℝ) : ‖evalCLM (T := T) (β := β) (E := E) t‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
    rw [one_mul, evalCLM_apply, ← toHolder_apply, norm_def]
    linarith [u.toHolder.norm_apply_le t, norm_nonneg u.derivHolder,
      norm_nonneg u.secondDerivHolder]

/-- Constant function as an element of `PeriodicC2HolderSpace T β E`. -/
def const (a : E) : PeriodicC2HolderSpace T β E :=
  ⟨PeriodicC1HolderSpace.const a, 0, PeriodicC1HolderSpace.derivHolder_const a⟩

@[simp, grind =] theorem const_apply (a : E) (t : ℝ) : const (T := T) (β := β) a t = a :=
  PeriodicC1HolderSpace.const_apply a t

@[simp] theorem norm_const (a : E) : ‖const (T := T) (β := β) a‖ = ‖a‖ := by
  rw [norm_eq_toC1_add]; change ‖PeriodicC1HolderSpace.const (T := T) (β := β) a‖ +
    ‖(0 : PeriodicHolderSpace T β E)‖ = ‖a‖; simp

/-- Constant-function embedding `E →L[ℝ] PeriodicC2HolderSpace T β E`. -/
def constL : E →L[ℝ] PeriodicC2HolderSpace T β E :=
  LinearMap.mkContinuous
    { toFun := const, map_add' := fun _ _ ↦ ext fun _ ↦ by simp,
      map_smul' := fun _ _ ↦ ext fun _ ↦ by simp } 1 fun a ↦ by simp

@[simp] theorem constL_apply (a : E) : constL (T := T) (β := β) a = const a := by rfl

theorem isClosed_range_constL : IsClosed (Set.range (constL (T := T) (β := β) (E := E))) := by
  have h : Set.range (constL (T := T) (β := β) (E := E)) =
      ⋂ t : ℝ, (evalCLM (T := T) (β := β) (E := E) t -
        evalCLM (T := T) (β := β) (E := E) 0) ⁻¹' {0} := by
    ext u; simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff, _root_.sub_apply,
      evalCLM_apply, sub_eq_zero]
    exact ⟨fun ⟨a, ha⟩ t ↦ by rw [← ha]; simp, fun hu ↦ ⟨u 0, ext fun t ↦ by simp [hu t]⟩⟩
  rw [h]
  exact isClosed_iInter fun _ ↦ isClosed_singleton.preimage (ContinuousLinearMap.continuous _)

private def liftC2L {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β F)
    (hAB : ∀ u : PeriodicC2HolderSpace T β E, (A u.toC1).derivHolder = (B u.derivC1).toHolder)
    (C : ℝ) (hnorm : ∀ u : PeriodicC2HolderSpace T β E,
      ‖A u.toC1‖ + ‖(B u.derivC1).derivHolder‖ ≤ C * ‖u‖) :
    PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC2HolderSpace T β F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨A u.toC1, B u.derivC1, hAB u⟩
      map_add' := fun _ _ ↦ toC1_injective (by simp [map_add])
      map_smul' := fun _ _ ↦ toC1_injective (by simp [map_smul]) } C hnorm

private theorem norm_liftC2L_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A B : PeriodicC1HolderSpace T β E →L[ℝ] PeriodicC1HolderSpace T β F)
    (hAB : ∀ u : PeriodicC2HolderSpace T β E, (A u.toC1).derivHolder = (B u.derivC1).toHolder)
    {C : ℝ} (hC : 0 ≤ C) (hnorm : ∀ u : PeriodicC2HolderSpace T β E,
      ‖A u.toC1‖ + ‖(B u.derivC1).derivHolder‖ ≤ C * ‖u‖) :
    ‖liftC2L A B hAB C hnorm‖ ≤ C :=
  LinearMap.mkContinuous_norm_le _ hC _

section CompLeft
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
/-- Postcomposition with a continuous `ℝ`-linear map `L : E →L[ℝ] F`. -/
def compLeftL (L : E →L[ℝ] F) : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC2HolderSpace T β F :=
  liftC2L (PeriodicC1HolderSpace.compLeftL L) (PeriodicC1HolderSpace.compLeftL L)
    (fun u ↦ by simp [u.toC1_derivHolder_eq]) ‖L‖ fun u ↦ by
      rw [PeriodicC1HolderSpace.derivHolder_compLeftL, norm_eq_toC1_add u, mul_add]
      exact add_le_add
        (((PeriodicC1HolderSpace.compLeftL (T := T) (β := β) L).le_opNorm u.toC1).trans
          (mul_le_mul_of_nonneg_right (PeriodicC1HolderSpace.norm_compLeftL_le L) (norm_nonneg _)))
        (((PeriodicHolderSpace.compLeftL (T := T) (β := β) L).le_opNorm u.secondDerivHolder).trans
          (mul_le_mul_of_nonneg_right (PeriodicHolderSpace.norm_compLeftL_le L) (norm_nonneg _)))

@[simp, grind =] theorem compLeftL_apply (L : E →L[ℝ] F) (u : PeriodicC2HolderSpace T β E)
    (t : ℝ) : compLeftL L u t = L (u t) := PeriodicC1HolderSpace.compLeftL_apply L u.toC1 t

theorem norm_compLeftL_le (L : E →L[ℝ] F) : ‖compLeftL (T := T) (β := β) L‖ ≤ ‖L‖ :=
  norm_liftC2L_le _ _ _ (norm_nonneg L) _
end CompLeft

/-- Isometric phase shift operator `(phaseShiftL θ u)(t) = u (t - θ)` on `C_T^{2,β}`. -/
def phaseShiftL (θ : ℝ) : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC2HolderSpace T β E :=
  liftC2L (PeriodicC1HolderSpace.phaseShiftL θ) (PeriodicC1HolderSpace.phaseShiftL θ)
    (fun u ↦ by simp [u.toC1_derivHolder_eq]) 1 fun u ↦ by
      rw [one_mul, PeriodicC1HolderSpace.derivHolder_phaseShiftL,
        PeriodicC1HolderSpace.norm_phaseShiftL, PeriodicHolderSpace.norm_phaseShiftL,
        norm_eq_toC1_add]; exact le_rfl

@[simp, grind =] theorem phaseShiftL_apply (θ : ℝ) (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    phaseShiftL θ u t = u (t - θ) := PeriodicC1HolderSpace.phaseShiftL_apply θ u.toC1 t

@[simp] theorem norm_phaseShiftL (θ : ℝ) (u : PeriodicC2HolderSpace T β E) :
    ‖phaseShiftL θ u‖ = ‖u‖ := by
  change ‖PeriodicC1HolderSpace.phaseShiftL θ u.toC1‖ +
    ‖(PeriodicC1HolderSpace.phaseShiftL θ u.derivC1).derivHolder‖ = ‖u.toC1‖ + ‖u.secondDerivHolder‖
  rw [PeriodicC1HolderSpace.derivHolder_phaseShiftL, PeriodicC1HolderSpace.norm_phaseShiftL,
    PeriodicHolderSpace.norm_phaseShiftL]; rfl

@[simp] theorem phaseShiftL_phaseShiftL (θ₁ θ₂ : ℝ) (u : PeriodicC2HolderSpace T β E) :
    phaseShiftL θ₁ (phaseShiftL θ₂ u) = phaseShiftL (θ₁ + θ₂) u := by ext t; simp [sub_sub]

@[simp] theorem phaseShiftL_zero :
    phaseShiftL (T := T) (β := β) (E := E) 0 = ContinuousLinearMap.id ℝ _ := by ext u t; simp

@[simp] theorem phaseShiftL_period :
    phaseShiftL (T := T) (β := β) (E := E) T = ContinuousLinearMap.id ℝ _ := by
  ext u t; rw [phaseShiftL_apply]; exact u.toC1.toHolder.apply_sub_period t

/-- Isometric reflection operator `(reflectL u) t = u (-t)` on `PeriodicC2HolderSpace T β E`. -/
def reflectL : PeriodicC2HolderSpace T β E →L[ℝ] PeriodicC2HolderSpace T β E :=
  liftC2L PeriodicC1HolderSpace.reflectL (-PeriodicC1HolderSpace.reflectL)
    (fun u ↦ by simp [u.toC1_derivHolder_eq]) 1 fun u ↦ by
      rw [one_mul, _root_.neg_apply, PeriodicC1HolderSpace.derivHolder_neg,
        PeriodicC1HolderSpace.derivHolder_reflectL, neg_neg,
        PeriodicC1HolderSpace.norm_reflectL, PeriodicHolderSpace.norm_reflectL,
        norm_eq_toC1_add]; exact le_rfl

@[simp, grind =] theorem reflectL_apply (u : PeriodicC2HolderSpace T β E) (t : ℝ) :
    reflectL u t = u (-t) := PeriodicC1HolderSpace.reflectL_apply u.toC1 t

@[simp] theorem reflectL_reflectL (u : PeriodicC2HolderSpace T β E) :
    reflectL (reflectL u) = u := by ext t; simp

@[simp] theorem norm_reflectL (u : PeriodicC2HolderSpace T β E) : ‖reflectL u‖ = ‖u‖ := by
  change ‖PeriodicC1HolderSpace.reflectL u.toC1‖ +
    ‖(-(PeriodicC1HolderSpace.reflectL u.derivC1)).derivHolder‖ = ‖u.toC1‖ + ‖u.secondDerivHolder‖
  rw [PeriodicC1HolderSpace.derivHolder_neg, PeriodicC1HolderSpace.derivHolder_reflectL, neg_neg,
    PeriodicC1HolderSpace.norm_reflectL, PeriodicHolderSpace.norm_reflectL]; rfl

theorem derivL_reflectL (u : PeriodicC2HolderSpace T β E) :
    derivL (reflectL u) = -(PeriodicC1HolderSpace.reflectL (derivL u)) := by
  rw [derivL_apply, derivL_apply]; rfl

theorem secondDerivL_reflectL (u : PeriodicC2HolderSpace T β E) :
    secondDerivL (reflectL u) = PeriodicHolderSpace.reflectL (secondDerivL u) := by
  rw [secondDerivL_apply, secondDerivL_apply]
  change (-(PeriodicC1HolderSpace.reflectL u.derivC1)).derivHolder = _
  rw [PeriodicC1HolderSpace.derivHolder_neg, PeriodicC1HolderSpace.derivHolder_reflectL, neg_neg]
  rfl

instance instNontrivial [Nontrivial E] : Nontrivial (PeriodicC2HolderSpace T β E) := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne E
  exact ⟨const a, const b, fun h ↦ hab (by simpa using DFunLike.congr_fun h 0)⟩
end Basic

section TrigModes
variable {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private def mkModeC2L (F G : E →L[ℝ] PeriodicC1HolderSpace (2 * Real.pi) β E) (c : ℝ)
    (hFG : ∀ a, (F a).derivHolder = (c • G a).toHolder) :
    E →L[ℝ] PeriodicC2HolderSpace (2 * Real.pi) β E :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨F a, c • G a, hFG a⟩
      map_add' := fun a b ↦ ext fun t ↦ by change F (a + b) t = F a t + F b t; simp
      map_smul' := fun r a ↦ ext fun t ↦ by change F (r • a) t = r • F a t; simp }
    (‖F‖ + |c| * ‖G‖) fun a ↦ by
      change ‖F a‖ + ‖(c • G a).derivHolder‖ ≤ (‖F‖ + |c| * ‖G‖) * ‖a‖
      have hG : ‖(c • G a).derivHolder‖ ≤ |c| * ‖G‖ * ‖a‖ := by
        rw [PeriodicC1HolderSpace.derivHolder_smul, norm_smul, Real.norm_eq_abs, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_left (norm_nonneg (G a).toHolder)).trans (G.le_opNorm a))
          (abs_nonneg c)
      linarith [F.le_opNorm a]

/-- Bundled cosine mode operator `a ↦ (t ↦ Real.cos (n * t) • a)` into `C_{2π}^{2,β}`. -/
def cosModeC2L (hβ : β ≤ 1) (n : ℕ) : E →L[ℝ] PeriodicC2HolderSpace (2 * Real.pi) β E :=
  mkModeC2L (PeriodicC1HolderSpace.cosModeC1L hβ n) (PeriodicC1HolderSpace.sinModeC1L hβ n)
    (-(n : ℝ)) fun a ↦ by
      rw [← PeriodicC1HolderSpace.derivL_apply, PeriodicC1HolderSpace.derivL_cosModeC1L,
        PeriodicC1HolderSpace.toHolder_smul, neg_smul]; ext t; simp

/-- Bundled sine mode operator `a ↦ (t ↦ Real.sin (n * t) • a)` into `C_{2π}^{2,β}`. -/
def sinModeC2L (hβ : β ≤ 1) (n : ℕ) : E →L[ℝ] PeriodicC2HolderSpace (2 * Real.pi) β E :=
  mkModeC2L (PeriodicC1HolderSpace.sinModeC1L hβ n) (PeriodicC1HolderSpace.cosModeC1L hβ n)
    (n : ℝ) fun a ↦ by
      rw [← PeriodicC1HolderSpace.derivL_apply, PeriodicC1HolderSpace.derivL_sinModeC1L,
        PeriodicC1HolderSpace.toHolder_smul]; ext t; simp

@[simp, grind =] theorem cosModeC2L_apply (hβ : β ≤ 1) (n : ℕ) (a : E) (t : ℝ) :
    cosModeC2L hβ n a t = Real.cos ((n : ℝ) * t) • a :=
  PeriodicC1HolderSpace.cosModeC1L_apply hβ n a t

@[simp, grind =] theorem sinModeC2L_apply (hβ : β ≤ 1) (n : ℕ) (a : E) (t : ℝ) :
    sinModeC2L hβ n a t = Real.sin ((n : ℝ) * t) • a :=
  PeriodicC1HolderSpace.sinModeC1L_apply hβ n a t

theorem derivL_cosModeC2L (hβ : β ≤ 1) (n : ℕ) (a : E) :
    derivL (cosModeC2L hβ n a) = -(n : ℝ) • PeriodicC1HolderSpace.sinModeC1L hβ n a := by
  rw [derivL_apply]; change (-(n : ℝ)) • _ = _; rw [neg_smul]

theorem secondDerivL_cosModeC2L (hβ : β ≤ 1) (n : ℕ) (a : E) :
    secondDerivL (cosModeC2L hβ n a) = -((n : ℝ) ^ 2) • PeriodicHolderSpace.cosModeL hβ n a := by
  change PeriodicC1HolderSpace.derivL (derivL (cosModeC2L hβ n a)) = _
  rw [derivL_cosModeC2L, map_smul, PeriodicC1HolderSpace.derivL_sinModeC1L]
  ext t; simp [sq, smul_smul]

theorem derivL_sinModeC2L (hβ : β ≤ 1) (n : ℕ) (a : E) :
    derivL (sinModeC2L hβ n a) = (n : ℝ) • PeriodicC1HolderSpace.cosModeC1L hβ n a := by
  rw [derivL_apply]; rfl

theorem secondDerivL_sinModeC2L (hβ : β ≤ 1) (n : ℕ) (a : E) :
    secondDerivL (sinModeC2L hβ n a) = -((n : ℝ) ^ 2) • PeriodicHolderSpace.sinModeL hβ n a := by
  change PeriodicC1HolderSpace.derivL (derivL (sinModeC2L hβ n a)) = _
  rw [derivL_sinModeC2L, map_smul, PeriodicC1HolderSpace.derivL_cosModeC1L]
  ext t; simp [sq, smul_smul]
end TrigModes
end PeriodicC2HolderSpace

namespace PeriodicC1HolderSpace
section ZeroMeanAntiderivC2
variable {β : ℝ≥0}

/-- Zero-mean periodic antiderivative CLM `C_{2π}^{1,β}(ℝ, ℝ) →L[ℝ] C_{2π}^{2,β}(ℝ, ℝ)`
for `β ≤ 1`. -/
def zeroMeanAntiderivC2L (hβ : β ≤ 1) :
    PeriodicC1HolderSpace (2 * Real.pi) β ℝ →L[ℝ] PeriodicC2HolderSpace (2 * Real.pi) β ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨PeriodicHolderSpace.zeroMeanAntiderivL hβ u.toHolder,
        u - const (PeriodicHolderSpace.realMeanL u.toHolder), by
          rw [← derivL_apply, PeriodicHolderSpace.derivL_zeroMeanAntiderivL]; simp⟩
      map_add' := fun _ _ ↦ PeriodicC2HolderSpace.toC1_injective (by simp [map_add])
      map_smul' := fun _ _ ↦ PeriodicC2HolderSpace.toC1_injective (by simp [map_smul]) }
    (‖PeriodicHolderSpace.zeroMeanAntiderivL (β := β) hβ‖ + 1) fun u ↦ by
      have hA := (PeriodicHolderSpace.zeroMeanAntiderivL (β := β) hβ).le_opNorm u.toHolder
      change ‖PeriodicHolderSpace.zeroMeanAntiderivL hβ u.toHolder‖ +
        ‖(u - const (PeriodicHolderSpace.realMeanL u.toHolder)).derivHolder‖ ≤ _
      rw [derivHolder_sub, derivHolder_const, sub_zero, norm_def u]
      nlinarith [norm_nonneg (PeriodicHolderSpace.zeroMeanAntiderivL (β := β) hβ),
        norm_nonneg u.toHolder, norm_nonneg u.derivHolder]

@[simp] theorem realMeanL_zeroMeanAntiderivC2L (hβ : β ≤ 1)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) :
    PeriodicHolderSpace.realMeanL (zeroMeanAntiderivC2L hβ u).toHolder = 0 :=
  PeriodicHolderSpace.realMeanL_zeroMeanAntiderivL hβ u.toHolder

theorem derivL_zeroMeanAntiderivC2L_of_realMeanL_eq_zero (hβ : β ≤ 1)
    {u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ}
    (hu : PeriodicHolderSpace.realMeanL u.toHolder = 0) :
    PeriodicC2HolderSpace.derivL (zeroMeanAntiderivC2L hβ u) = u := by
  ext t
  change (u - const (T := 2 * Real.pi) (β := β) (PeriodicHolderSpace.realMeanL u.toHolder)) t = u t
  simp [hu]

theorem secondDerivL_zeroMeanAntiderivC2L (hβ : β ≤ 1)
    (u : PeriodicC1HolderSpace (2 * Real.pi) β ℝ) :
    PeriodicC2HolderSpace.secondDerivL (zeroMeanAntiderivC2L hβ u) = u.derivHolder := by
  rw [PeriodicC2HolderSpace.secondDerivL_apply]
  change (u - const (PeriodicHolderSpace.realMeanL u.toHolder)).derivHolder = u.derivHolder; simp
end ZeroMeanAntiderivC2
end PeriodicC1HolderSpace

/-! ### 3. Compact Embeddings for Periodic Hölder Spaces -/

section CompactEmbeddings
private def restrictIcc {T : ℝ} {β : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : PeriodicHolderSpace T β E) : (Set.Icc (0 : ℝ) T) →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x : Set.Icc (0 : ℝ) T ↦ u x.1)
    (u.continuous.comp continuous_subtype_val) ‖u.toBoundedContinuousFunction‖ fun x ↦ by
      simpa only [PeriodicHolderSpace.toBoundedContinuousFunction_apply] using
        u.toBoundedContinuousFunction.norm_coe_le_norm x.1

private theorem norm_restrictIcc_eq {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (hT : 0 < T) (u : PeriodicHolderSpace T β E) :
    ‖restrictIcc u‖ = ‖u.toBoundedContinuousFunction‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ by
    change ‖u x.1‖ ≤ _; simpa only [PeriodicHolderSpace.toBoundedContinuousFunction_apply] using
      u.toBoundedContinuousFunction.norm_coe_le_norm x.1)
    ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun t ↦ ?_)
  set k : ℤ := ⌊t / T⌋; set s : ℝ := t - (k : ℝ) * T
  have hs0 : 0 ≤ s := by linarith [(le_div_iff₀ hT).mp (Int.floor_le (t / T))]
  have hs1 : s ≤ T := by linarith [(div_lt_iff₀ hT).mp (Int.lt_floor_add_one (t / T))]
  rw [PeriodicHolderSpace.toBoundedContinuousFunction_apply, show u t = u s from by
    have h := u.periodic.int_mul k s; rwa [show s + (k : ℝ) * T = t by ring] at h]
  exact (restrictIcc u).norm_coe_le_norm ⟨s, hs0, hs1⟩

/-- **Compact embedding `C_T^{1,β}(ℝ, E) ↪ C_T^{0,β}(ℝ, E)`** (`T > 0`, `β < 1`, proper `E`). -/
theorem PeriodicC1HolderSpace.isCompactOperator_toHolderL {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) (hβ : β < 1) :
    IsCompactOperator (PeriodicC1HolderSpace.toHolderL (T := T) (β := β) (E := E)) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC1HolderSpace.toHolderL (T := T) (β := β) (E := E) :
      PeriodicC1HolderSpace T β E →ₗ[ℝ] PeriodicHolderSpace T β E) one_pos).2 ?_
  set B : Set (PeriodicC1HolderSpace T β E) := closedBall 0 1
  set R : PeriodicC1HolderSpace T β E → (Set.Icc (0 : ℝ) T →ᵇ E) := fun u ↦ restrictIcc u.toHolder
  have hlipB : ∀ u ∈ B, LipschitzWith 1 (u : ℝ → E) := fun u hu ↦ by
    refine lipschitzWith_of_nnNorm_deriv_le (fun t ↦ (u.hasDerivAt t).differentiableAt) fun t ↦ ?_
    rw [u.deriv_eq, ← NNReal.coe_le_coe, coe_nnNorm, NNReal.coe_one]
    have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
    exact (u.derivHolder.norm_apply_le t).trans
      (by rw [PeriodicC1HolderSpace.norm_def] at hu1; linarith [norm_nonneg u.toHolder])
  have hA : TotallyBounded (R '' B) := by
    have : CompactSpace (Set.Icc (0 : ℝ) T) := isCompact_iff_compactSpace.mp isCompact_Icc
    refine (BoundedContinuousFunction.arzela_ascoli (closedBall (0 : E) 1)
      (isCompact_closedBall _ _) (R '' B) ?_ ?_).totallyBounded.subset subset_closure
    · rintro _ x ⟨u, hu, rfl⟩
      have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
      rw [mem_closedBall_zero_iff]; change ‖u x.1‖ ≤ 1
      exact (u.toHolder.norm_apply_le x.1).trans
        (by rw [PeriodicC1HolderSpace.norm_def] at hu1; linarith [norm_nonneg u.derivHolder])
    · refine Metric.equicontinuous_of_continuity_modulus (fun t : ℝ ↦ t)
        continuousAt_id.tendsto _ fun x y ↦ ?_
      rintro ⟨_, u, hu, rfl⟩; change dist (u x.1) (u y.1) ≤ dist x.1 y.1
      simpa only [NNReal.coe_one, one_mul] using (hlipB u hu).dist_le_mul x.1 y.1
  have h1β : (0 : ℝ) < 1 - (β : ℝ) := sub_pos.mpr (by exact_mod_cast hβ)
  set Φ : ℝ → ℝ := fun s ↦ s + (2 * s) ^ (1 - (β : ℝ)) * (2 : ℝ) ^ (β : ℝ)
  have hΦ : ContinuousAt Φ 0 :=
    continuousAt_id.add (((Real.continuousAt_rpow_const _ _ (Or.inr h1β.le)).comp
      (continuousAt_const.mul continuousAt_id)).mul continuousAt_const)
  rw [Metric.totallyBounded_iff]; intro ε hε
  obtain ⟨δ, hδ, hΦδ⟩ := Metric.continuousAt_iff.1 hΦ ε hε
  obtain ⟨t, htA, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hA δ hδ
  classical
  let pick (y : Set.Icc (0 : ℝ) T →ᵇ E) : PeriodicC1HolderSpace T β E :=
    if h : ∃ v ∈ B, R v = y then h.choose else 0
  refine ⟨(PeriodicC1HolderSpace.toHolderL ∘ pick) '' t, htfin.image _, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (hcover (mem_image_of_mem _ hu))
  have hex : ∃ v ∈ B, R v = y := htA hyt; set v := pick y
  have hv : v ∈ B := by simpa [v, pick, hex] using hex.choose_spec.1
  have hRv : R v = y := by simpa [v, pick, hex] using hex.choose_spec.2
  refine mem_iUnion₂.2 ⟨PeriodicC1HolderSpace.toHolderL v, mem_image_of_mem _ hyt, ?_⟩
  have hsup : ‖(u.toHolder - v.toHolder).toBoundedContinuousFunction‖ < δ := by
    rw [← norm_restrictIcc_eq hT,
      show restrictIcc (u.toHolder - v.toHolder) = R u - R v by ext x; rfl, ← dist_eq_norm]
    simpa [hRv] using hy
  have hlip_uv : LipschitzWith 2 ((u.toHolder - v.toHolder : PeriodicHolderSpace T β E) : ℝ → E) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h1 := (hlipB u hu).dist_le_mul x y; have h2 := (hlipB v hv).dist_le_mul x y
      simp only [dist_eq_norm, NNReal.coe_one, one_mul, NNReal.coe_ofNat,
        PeriodicHolderSpace.sub_apply] at h1 h2 ⊢
      calc ‖(u x - v x) - (u y - v y)‖ = ‖(u x - u y) - (v x - v y)‖ := by congr 1; abel
        _ ≤ ‖u x - u y‖ + ‖v x - v y‖ := norm_sub_le _ _
        _ ≤ 2 * ‖x - y‖ := by linarith
  have hnorm : ‖u.toHolder - v.toHolder‖ ≤
      Φ ‖(u.toHolder - v.toHolder).toBoundedContinuousFunction‖ := by
    rw [PeriodicHolderSpace.norm_def]
    exact add_le_add le_rfl (by
      simpa only [NNReal.coe_ofNat] using nnHolderNorm_le_of_lipschitzWith hβ.le (norm_nonneg _)
        (fun x ↦ by
          rw [← PeriodicHolderSpace.toBoundedContinuousFunction_apply]
          exact (u.toHolder - v.toHolder).toBoundedContinuousFunction.norm_coe_le_norm x) hlip_uv)
  have hlt := hΦδ (x := ‖(u.toHolder - v.toHolder).toBoundedContinuousFunction‖)
    (by rwa [Real.dist_eq, sub_zero, abs_norm])
  rw [show Φ 0 = 0 by simp [Φ, Real.zero_rpow h1β.ne'], Real.dist_eq, sub_zero] at hlt
  rw [mem_ball, dist_eq_norm, ContinuousLinearMap.coe_coe, ← map_sub,
    PeriodicC1HolderSpace.toHolderL_apply, PeriodicC1HolderSpace.toHolder_sub]
  exact hnorm.trans_lt ((le_abs_self _).trans_lt hlt)

/-- **Compact embedding `C_T^{2,β}(ℝ, E) ↪ C_T^{1,β}(ℝ, E)`** (`T > 0`, `β < 1`, proper `E`). -/
theorem PeriodicC2HolderSpace.isCompactOperator_toC1L {T : ℝ} {β : ℝ≥0} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] (hT : 0 < T) (hβ : β < 1) :
    IsCompactOperator (PeriodicC2HolderSpace.toC1L (T := T) (β := β) (E := E)) := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC2HolderSpace.toC1L (T := T) (β := β) (E := E) :
      PeriodicC2HolderSpace T β E →ₗ[ℝ] PeriodicC1HolderSpace T β E) one_pos).2 ?_
  have hC1 := (isCompactOperator_iff_totallyBounded_image_closedBall
    (PeriodicC1HolderSpace.toHolderL (T := T) (β := β) (E := E) :
      PeriodicC1HolderSpace T β E →ₗ[ℝ] PeriodicHolderSpace T β E) one_pos).1
    (PeriodicC1HolderSpace.isCompactOperator_toHolderL (T := T) (β := β) (E := E) hT hβ)
  set B : Set (PeriodicC2HolderSpace T β E) := closedBall 0 1
  set S : Set (PeriodicHolderSpace T β E) :=
    PeriodicC1HolderSpace.toHolderL '' closedBall (0 : PeriodicC1HolderSpace T β E) 1
  rw [Metric.totallyBounded_iff] at hC1 ⊢; intro ε hε
  obtain ⟨t, htfin, hcover⟩ := hC1 (ε / 4) (by linarith)
  classical
  let P (p : PeriodicHolderSpace T β E × PeriodicHolderSpace T β E) : Prop :=
    ∃ w ∈ PeriodicC2HolderSpace.toC1L '' B,
      w.toHolder ∈ ball p.1 (ε / 4) ∧ w.derivHolder ∈ ball p.2 (ε / 4)
  let pick (p : PeriodicHolderSpace T β E × PeriodicHolderSpace T β E) :
      PeriodicC1HolderSpace T β E := if h : P p then h.choose else 0
  refine ⟨pick '' (t ×ˢ t), (htfin.prod htfin).image pick, ?_⟩
  rintro w ⟨u, hu, rfl⟩
  have hu1 : ‖u‖ ≤ 1 := mem_closedBall_zero_iff.1 hu
  have hw0 : (PeriodicC2HolderSpace.toC1L u).toHolder ∈ S :=
    ⟨u.toC1, mem_closedBall_zero_iff.2 (by
      rw [PeriodicC2HolderSpace.norm_eq_toC1_add] at hu1
      linarith [norm_nonneg u.secondDerivHolder]), by simp⟩
  have hw1 : (PeriodicC2HolderSpace.toC1L u).derivHolder ∈ S :=
    ⟨u.derivC1, mem_closedBall_zero_iff.2 (by
      rw [PeriodicC2HolderSpace.norm_def] at hu1; rw [PeriodicC1HolderSpace.norm_def]
      change ‖u.derivHolder‖ + ‖u.secondDerivHolder‖ ≤ 1; linarith [norm_nonneg u.toHolder]),
      by simp [u.toC1_derivHolder_eq]⟩
  obtain ⟨y₀, hy₀t, hy₀⟩ := mem_iUnion₂.1 (hcover hw0)
  obtain ⟨y₁, hy₁t, hy₁⟩ := mem_iUnion₂.1 (hcover hw1)
  have hex : P (y₀, y₁) := ⟨PeriodicC2HolderSpace.toC1L u, ⟨u, hu, rfl⟩, hy₀, hy₁⟩
  refine mem_iUnion₂.2 ⟨pick (y₀, y₁), mem_image_of_mem pick ⟨hy₀t, hy₁t⟩, ?_⟩
  rw [show pick (y₀, y₁) = hex.choose by simp [pick, hex]]
  have ⟨_, hc0, hc1⟩ := hex.choose_spec
  rw [mem_ball, dist_eq_norm, PeriodicC1HolderSpace.norm_def,
    PeriodicC1HolderSpace.toHolder_sub, PeriodicC1HolderSpace.derivHolder_sub,
    ContinuousLinearMap.coe_coe]
  have d0 : dist (PeriodicC2HolderSpace.toC1L u).toHolder hex.choose.toHolder < ε / 2 :=
    (dist_triangle_right _ _ y₀).trans_lt (by linarith [mem_ball.1 hy₀, mem_ball.1 hc0])
  have d1 : dist (PeriodicC2HolderSpace.toC1L u).derivHolder hex.choose.derivHolder < ε / 2 :=
    (dist_triangle_right _ _ y₁).trans_lt (by linarith [mem_ball.1 hy₁, mem_ball.1 hc1])
  rw [dist_eq_norm] at d0 d1; linarith
end CompactEmbeddings

/-! ### 4. Positive and Negative Witnesses -/

section Witnesses

/-- Positive witness: `cosModeC2L hβ 1 (1 : ℝ)` is a nontrivial `C_{2π}^{2,β}` eigenfunction of
`secondDerivL`, with `derivL` equal to `-sinModeC1L hβ 1 1` and `realMeanL` equal to `0`. -/
theorem periodicC2_positive_witness {β : ℝ≥0} (hβ : β ≤ 1) :
    let u := PeriodicC2HolderSpace.cosModeC2L hβ 1 (1 : ℝ)
    u ≠ 0 ∧
      PeriodicC2HolderSpace.derivL u = -(PeriodicC1HolderSpace.sinModeC1L hβ 1 1) ∧
      PeriodicC2HolderSpace.secondDerivL u = -(PeriodicHolderSpace.cosModeL hβ 1 1) ∧
      PeriodicHolderSpace.realMeanL u.toHolder = 0 := by
  refine ⟨fun h ↦ ?_, ?_, ?_, ?_⟩
  · have h0 := DFunLike.congr_fun h 0; simp at h0
  · rw [PeriodicC2HolderSpace.derivL_cosModeC2L]; simp
  · rw [PeriodicC2HolderSpace.secondDerivL_cosModeC2L]; simp
  · have h : (PeriodicC2HolderSpace.cosModeC2L hβ 1 (1 : ℝ)).toHolder =
        (PeriodicC1HolderSpace.sinModeC1L hβ 1 (1 : ℝ)).derivHolder := by
      rw [← PeriodicC1HolderSpace.derivL_apply, PeriodicC1HolderSpace.derivL_sinModeC1L]
      ext t; simp
    rw [h]; exact PeriodicC1HolderSpace.realMeanL_derivHolder _

/-- Negative / sharpness witness: `const 1` is nonzero and does not lie in
`Set.range PeriodicC1HolderSpace.derivL`, showing the zero-mean condition for periodic primitives
cannot be dropped. -/
theorem periodicC1_derivL_not_surjective_witness {β : ℝ≥0} :
    let c := PeriodicHolderSpace.const (T := 2 * Real.pi) (β := β) (1 : ℝ)
    c ≠ 0 ∧
      c ∉ Set.range (PeriodicC1HolderSpace.derivL (T := 2 * Real.pi) (β := β) (E := ℝ)) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h0 := DFunLike.congr_fun h 0; simp at h0
  · rintro ⟨v, hv⟩
    have hm := congrArg PeriodicHolderSpace.realMeanL hv
    rw [PeriodicC1HolderSpace.derivL_apply, PeriodicC1HolderSpace.realMeanL_derivHolder,
      PeriodicHolderSpace.realMeanL_const] at hm
    norm_num at hm

end Witnesses
end TauCeti
