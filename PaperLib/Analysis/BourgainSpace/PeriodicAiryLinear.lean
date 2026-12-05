/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.BourgainSpace.PeriodicXsb

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Periodic Airy Group, Smooth Temporal Cutoff, and Linear Bourgain Estimate

This module develops the unitary group, smooth temporal cutoff, and linear Bourgain space estimate
for the periodic Airy equation on $H^s(\mathbb{T}_L)$ and $Y^s_{\alpha, L}$:

1. **Reusable Bourgain-space norm and CLM helpers**: slice-wise `ENNReal` bounds for
   `periodicXsbENorm` and `periodicL2L1ENorm`, together with the constructor `mkPeriodicYCLM` for
   continuous linear maps into `PeriodicY α L s`.
2. **Periodic Airy group**: the unitary $C_0$-group
   `airyGroup (α L s t : ℝ) : PeriodicSobolev L s →L[ℂ] PeriodicSobolev L s` together with mean-zero
   and real-valuedness preservation and strong continuity.
3. **Smooth cutoff and temporal Fourier transform**: `etaCutoff : ℝ → ℝ` ($\eta \in C^\infty_c$,
   $\eta \equiv 1$ on $[-1, 1]$, $\mathrm{supp}\,\eta \subseteq [-2, 2]$) and `fourierTime` with
   quadratic decay $|\widehat{\eta}(\tau)| \le C \langle \tau \rangle^{-2}$ and Fourier inversion.
4. **Linear Airy estimate**: `cutoffAiryCLM (α L s : ℝ) : PeriodicSobolev L s →L[ℂ] PeriodicY α L s`
   with universal bound `exists_linear_airy_bound` and exact time-slice identification
   `evalTimeAt_cutoffAiryCLM`.

## Main declarations

* `MeasureTheory.periodicXsbENorm_le_of_slice`, `MeasureTheory.periodicXsbENorm_le_of_sobSlice`,
  `MeasureTheory.periodicL2L1ENorm_le_of_sobSlice`, `MeasureTheory.periodicL2L1ENorm_le_of_slice`,
  `MeasureTheory.mkPeriodicYCLM`, `MeasureTheory.fourier_mkPeriodicYCLM`,
  `MeasureTheory.norm_mkPeriodicYCLM_le`.
* `MeasureTheory.airyGroup`, `MeasureTheory.airyGroup_coeff`, `MeasureTheory.norm_airyGroup`,
  `MeasureTheory.airyGroup_zero`, `MeasureTheory.airyGroup_add`,
  `MeasureTheory.airyGroup_hasZeroMean`, `MeasureTheory.airyGroup_isRealValued`,
  `MeasureTheory.continuous_airyGroup_apply`.
* `MeasureTheory.etaCutoff`, `MeasureTheory.contDiff_etaCutoff`,
  `MeasureTheory.etaCutoff_eq_one_of_mem_Icc`, `MeasureTheory.etaCutoff_eq_zero_of_two_le_abs`,
  `MeasureTheory.hasCompactSupport_etaCutoff`, `MeasureTheory.fourierTime`,
  `MeasureTheory.exists_norm_fourierTime_etaCutoff_le`, `MeasureTheory.fourierTime_inv_eq`,
  `MeasureTheory.fourierTime_inv_shift_eq`,
  `MeasureTheory.exists_norm_fourierTime_pow_mul_etaCutoff_le`.
* `MeasureTheory.cutoffAiryCLM`, `MeasureTheory.evalTimeAt_cutoffAiryCLM`,
  `MeasureTheory.hasZeroMean_cutoffAiryCLM`, `MeasureTheory.isRealValued_cutoffAiryCLM`,
  `MeasureTheory.exists_linear_airy_bound`.
-/

public section

noncomputable section

namespace MeasureTheory

open Complex Filter Real Set Topology
open scoped ENNReal FourierTransform

/-! ### Reusable CLM & Norm Helpers -/

private def sobWeight (L s : ℝ) (k : ℤ) : ℝ :=
  (2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k

private theorem sobWeight_pos (L s : ℝ) (k : ℤ) : 0 < sobWeight L s k :=
  mul_pos (Real.rpow_pos_of_pos (by positivity [posScale_pos L]) _) (scaledFreqWeight_pos L s k)

private theorem sobWeight_nonneg (L s : ℝ) (k : ℤ) : 0 ≤ sobWeight L s k :=
  (sobWeight_pos L s k).le

private theorem norm_cexp_I_ofReal (x : ℝ) : ‖Complex.exp (Complex.I * (x : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I x

private theorem norm_cexp_neg_I_ofReal (x : ℝ) : ‖Complex.exp (-Complex.I * (x : ℂ))‖ = 1 := by
  rw [show -Complex.I * (x : ℂ) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (-x)

private theorem ofReal_two_pi_rpow_sq (L : ℝ) :
    ENNReal.ofReal ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) =
      ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ := by
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg h2pi.le _) (by norm_num),
    ← Real.rpow_mul h2pi.le, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]

private theorem ennorm_rpow_two_sq_half {c : ℝ} (hc : 0 ≤ c) (a : ℝ≥0∞) :
    (ENNReal.ofReal (c ^ 2) * a) ^ (1 / 2 : ℝ) = ENNReal.ofReal c * a ^ (1 / 2 : ℝ) := by
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (sq_nonneg c) (by norm_num), ← Real.rpow_natCast c 2,
    ← Real.rpow_mul hc]; norm_num

private theorem ennorm_mul_ofReal_sq {c x : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) :
    (ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (x ^ 2)) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (c * x) := by
  rw [ennorm_rpow_two_sq_half hc, ENNReal.ofReal_rpow_of_nonneg (sq_nonneg x) (by norm_num),
    ← Real.rpow_natCast x 2, ← Real.rpow_mul hx, ← ENNReal.ofReal_mul hc]; norm_num

/-- Bound `periodicXsbENorm` by a uniform constant times a slice-wise `PeriodicXsb` norm. -/
theorem periodicXsbENorm_le_of_slice {α L s b b' C : ℝ} (hC : 0 ≤ C) (F : ℤ → ℝ → ℂ)
    (u : PeriodicXsb α L s b')
    (hslice : ∀ k : ℤ,
      ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k τ) * ‖F k τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C ^ 2) *
          ∫⁻ ξ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b' k ξ) * ‖u.fourier k ξ‖ₑ) ^
            (2 : ℝ)) :
    periodicXsbENorm α L s b F ≤ ENNReal.ofReal (C * ‖u‖) := by
  rw [periodicXsbENorm_def]
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (tsum_le_tsum hslice) _) (by norm_num)).trans_eq
    ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm, ennorm_rpow_two_sq_half hC,
    ← periodicXsbENorm_def, PeriodicXsb.periodicXsbENorm_fourier u, ← ENNReal.ofReal_mul hC]

/-- Bound `periodicXsbENorm` by a uniform constant times a Sobolev-type frequency sequence norm. -/
theorem periodicXsbENorm_le_of_sobSlice {α L s b C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (F : ℤ → ℝ → ℂ) (g : ℤ → ℝ)
    (hg : ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k : ℤ, (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (g k)) ^ (2 : ℝ) =
      ENNReal.ofReal (M ^ 2))
    (hslice : ∀ k : ℤ,
      ∫⁻ τ : ℝ, (ENNReal.ofReal (periodicXsbWeight α L s b k τ) * ‖F k τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C ^ 2) *
          (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (g k)) ^ (2 : ℝ)) :
    periodicXsbENorm α L s b F ≤ ENNReal.ofReal (C * M) := by
  rw [periodicXsbENorm_def]
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (tsum_le_tsum hslice) _) (by norm_num)).trans_eq
    ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm, hg, ennorm_mul_ofReal_sq hC hM]

/-- Bound `periodicL2L1ENorm` by a uniform constant times a Sobolev-type frequency sequence norm. -/
theorem periodicL2L1ENorm_le_of_sobSlice {L s C M : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M)
    (w : ℤ → ℝ → ℝ) (F : ℤ → ℝ → ℂ) (g : ℤ → ℝ)
    (hg : ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k : ℤ, (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (g k)) ^ (2 : ℝ) =
      ENNReal.ofReal (M ^ 2))
    (hslice : ∀ k : ℤ,
      ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * w k τ) * ‖F k τ‖ₑ ≤
        ENNReal.ofReal C * (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (g k))) :
    periodicL2L1ENorm L s w F ≤ ENNReal.ofReal (C * M) := by
  rw [periodicL2L1ENorm_def]
  have hsq (k : ℤ) :
      (∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * w k τ) * ‖F k τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C ^ 2) *
          (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal (g k)) ^ (2 : ℝ) :=
    (ENNReal.rpow_le_rpow (hslice k) (by norm_num)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.rpow_two])
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (tsum_le_tsum hsq) _) (by norm_num)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm, hg, ennorm_mul_ofReal_sq hC hM]

/-- Bound `periodicL2L1ENorm` by a uniform constant times a slice-wise `PeriodicBourgainL1`
`L2L1` norm. -/
theorem periodicL2L1ENorm_le_of_slice {α L s b' C : ℝ} (hC : 0 ≤ C) {w₁ w₂ : ℤ → ℝ → ℝ}
    (hw₂ : ∀ k ξ, 0 ≤ w₂ k ξ) (F : ℤ → ℝ → ℂ) (u : PeriodicBourgainL1 α L s b' w₂)
    (hslice : ∀ k : ℤ,
      ∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * w₁ k τ) * ‖F k τ‖ₑ ≤
        ENNReal.ofReal C *
          ∫⁻ ξ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * w₂ k ξ) * ‖u.fourier k ξ‖ₑ) :
    periodicL2L1ENorm L s w₁ F ≤ ENNReal.ofReal (C * ‖u.toL2L1‖) := by
  rw [periodicL2L1ENorm_def]
  have hsq (k : ℤ) :
      (∫⁻ τ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * w₁ k τ) * ‖F k τ‖ₑ) ^ (2 : ℝ) ≤
        ENNReal.ofReal (C ^ 2) *
          (∫⁻ ξ : ℝ, ENNReal.ofReal (scaledFreqWeight L s k * w₂ k ξ) * ‖u.fourier k ξ‖ₑ) ^
            (2 : ℝ) :=
    (ENNReal.rpow_le_rpow (hslice k) (by norm_num)).trans_eq (by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
        ENNReal.ofReal_rpow_of_nonneg hC (by norm_num), Real.rpow_two])
  refine (ENNReal.rpow_le_rpow (mul_le_mul_right (tsum_le_tsum hsq) _) (by norm_num)).trans_eq ?_
  rw [ENNReal.tsum_mul_left, mul_left_comm, ennorm_rpow_two_sq_half hC,
    ← periodicL2L1ENorm_def, PeriodicBourgainL1.periodicL2L1ENorm_fourier hw₂ u,
    ← ENNReal.ofReal_mul hC]

/-- Construct a continuous linear map into `PeriodicY α L s` from its spacetime Fourier
representation and `periodicYENorm` bound. -/
def mkPeriodicYCLM {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (α L s C : ℝ) (hC : 0 ≤ C) (F : E → ℤ → ℝ → ℂ)
    (hmeas : ∀ x k, AEStronglyMeasurable (F x k) volume)
    (hbound : ∀ x, periodicYENorm α L s (F x) ≤ ENNReal.ofReal (C * ‖x‖))
    (hadd : ∀ x y k, F (x + y) k =ᵐ[volume] fun τ ↦ F x k τ + F y k τ)
    (hsmul : ∀ c x k, F (c • x) k =ᵐ[volume] fun τ ↦ c * F x k τ) :
    E →L[ℂ] PeriodicY α L s :=
  have hfin (x : E) : periodicYENorm α L s (F x) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound x)
  LinearMap.mkContinuous
    { toFun := fun x ↦ PeriodicY.ofFun (F x) (hmeas x) (hfin x)
      map_add' := fun x y ↦ PeriodicBourgainL1.ext (PeriodicXsb.ext_fourier fun k ↦ by
        filter_upwards [PeriodicY.fourier_ofFun _ (hmeas (x + y)) (hfin (x + y)) k,
          PeriodicY.fourier_ofFun _ (hmeas x) (hfin x) k,
          PeriodicY.fourier_ofFun _ (hmeas y) (hfin y) k,
          PeriodicXsb.fourier_add (PeriodicY.ofFun _ (hmeas x) (hfin x)).toXsb
            (PeriodicY.ofFun _ (hmeas y) (hfin y)).toXsb k, hadd x y k] with τ h1 h2 h3 h4 h5
        change (PeriodicY.ofFun _ _ _).toXsb.fourier k τ = _ at h1 h2 h3
        rw [PeriodicBourgainL1.toXsb_add, h1, h4, h2, h3, h5])
      map_smul' := fun c x ↦ PeriodicBourgainL1.ext (PeriodicXsb.ext_fourier fun k ↦ by
        filter_upwards [PeriodicY.fourier_ofFun _ (hmeas (c • x)) (hfin (c • x)) k,
          PeriodicY.fourier_ofFun _ (hmeas x) (hfin x) k,
          PeriodicXsb.fourier_smul c (PeriodicY.ofFun _ (hmeas x) (hfin x)).toXsb k,
          hsmul c x k] with τ h1 h2 h3 h4
        change (PeriodicY.ofFun _ _ _).toXsb.fourier k τ = _ at h1 h2
        rw [RingHom.id_apply, PeriodicBourgainL1.toXsb_smul, h1, h3, h2, h4]) }
    C fun x ↦ by
      change ‖PeriodicY.ofFun _ _ _‖ ≤ _; rw [PeriodicY.norm_ofFun]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x)).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg x)))

/-- Almost-everywhere Fourier representation of `mkPeriodicYCLM`. -/
theorem fourier_mkPeriodicYCLM {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (α L s C : ℝ) (hC : 0 ≤ C) (F : E → ℤ → ℝ → ℂ)
    (hmeas : ∀ x k, AEStronglyMeasurable (F x k) volume)
    (hbound : ∀ x, periodicYENorm α L s (F x) ≤ ENNReal.ofReal (C * ‖x‖))
    (hadd : ∀ x y k, F (x + y) k =ᵐ[volume] fun τ ↦ F x k τ + F y k τ)
    (hsmul : ∀ c x k, F (c • x) k =ᵐ[volume] fun τ ↦ c * F x k τ) (x : E) (k : ℤ) :
    (mkPeriodicYCLM α L s C hC F hmeas hbound hadd hsmul x).fourier k =ᵐ[volume] F x k :=
  PeriodicY.fourier_ofFun (F x) (hmeas x) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound x)) k

/-- Operator norm bound for `mkPeriodicYCLM`. -/
theorem norm_mkPeriodicYCLM_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℂ E]
    (α L s C : ℝ) (hC : 0 ≤ C) (F : E → ℤ → ℝ → ℂ)
    (hmeas : ∀ x k, AEStronglyMeasurable (F x k) volume)
    (hbound : ∀ x, periodicYENorm α L s (F x) ≤ ENNReal.ofReal (C * ‖x‖))
    (hadd : ∀ x y k, F (x + y) k =ᵐ[volume] fun τ ↦ F x k τ + F y k τ)
    (hsmul : ∀ c x k, F (c • x) k =ᵐ[volume] fun τ ↦ c * F x k τ) (x : E) :
    ‖mkPeriodicYCLM α L s C hC F hmeas hbound hadd hsmul x‖ ≤ C * ‖x‖ := by
  change ‖PeriodicY.ofFun _ _ _‖ ≤ _; rw [PeriodicY.norm_ofFun]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hbound x)).trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg x)))

/-! ### Section 1: Periodic Airy group `airyGroup` -/

section AiryGroup

private def airyPhase (α L : ℝ) (k : ℤ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((α * scaledFreq L k ^ 3 * t : ℝ) : ℂ))

private theorem norm_airyPhase (α L : ℝ) (k : ℤ) (t : ℝ) : ‖airyPhase α L k t‖ = 1 :=
  norm_cexp_I_ofReal _

private theorem memℓ2_airyGroup (α L s t : ℝ) (f : PeriodicSobolev L s) :
    Memℓp (fun k : ℤ ↦ ((2 * Real.pi * posScale L) ^ (-(1 / 2 : ℝ)) * scaledFreqWeight L s k : ℝ) •
      (airyPhase α L k t * f.coeff k)) 2 :=
  f.memℓ2.mono' fun k ↦ by
    rw [norm_smul, norm_smul, norm_mul (airyPhase α L k t), norm_airyPhase, one_mul]

private theorem norm_airyGroup_raw (α L s t : ℝ) (f : PeriodicSobolev L s) :
    ‖(⟨fun k ↦ airyPhase α L k t * f.coeff k, memℓ2_airyGroup α L s t f⟩ :
      PeriodicSobolev L s)‖ = ‖f‖ := by
  let g : PeriodicSobolev L s := ⟨fun k ↦ airyPhase α L k t * f.coeff k, memℓ2_airyGroup α L s t f⟩
  have h1 := lp.hasSum_norm (p := 2) (by norm_num) (PeriodicSobolev.toℓ2 g)
  have h2 := lp.hasSum_norm (p := 2) (by norm_num) (PeriodicSobolev.toℓ2 f)
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h1 h2
  have heq : (fun k : ℤ ↦ ‖PeriodicSobolev.toℓ2 g k‖ ^ 2) =
      fun k : ℤ ↦ ‖PeriodicSobolev.toℓ2 f k‖ ^ 2 := funext fun k ↦ by
    simp only [PeriodicSobolev.toℓ2_apply, g, norm_smul, norm_mul (airyPhase α L k t),
      norm_airyPhase, one_mul]
  exact (pow_left_inj₀ (norm_nonneg g) (norm_nonneg f) two_ne_zero).1 ((heq ▸ h1).unique h2)

/-- The periodic Airy unitary group $S_{\alpha, L}(t) : H^s(\mathbb{T}_L) \to H^s(\mathbb{T}_L)$
acting on Fourier coefficients by multiplication by $e^{i \alpha (k / L)^3 t}$. -/
def airyGroup (α L s t : ℝ) : PeriodicSobolev L s →L[ℂ] PeriodicSobolev L s :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ⟨fun k ↦ airyPhase α L k t * f.coeff k, memℓ2_airyGroup α L s t f⟩
      map_add' := fun _ _ ↦ PeriodicSobolev.ext (funext fun _ ↦ by
        simp only [PeriodicSobolev.coeff_add, Pi.add_apply, mul_add])
      map_smul' := fun _ _ ↦ PeriodicSobolev.ext (funext fun _ ↦ by
        simp only [PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring) }
    1 fun f ↦ by rw [one_mul]; exact (norm_airyGroup_raw α L s t f).le

/-- Fourier coefficient formula for the periodic Airy unitary group. -/
@[simp, grind =]
theorem airyGroup_coeff (α L s t : ℝ) (f : PeriodicSobolev L s) (k : ℤ) :
    (airyGroup α L s t f).coeff k =
      Complex.exp (Complex.I * ((α * scaledFreq L k ^ 3 * t : ℝ) : ℂ)) * f.coeff k := by rfl

/-- The periodic Airy group is an isometry on $H^s(\mathbb{T}_L)$. -/
@[simp]
theorem norm_airyGroup (α L s t : ℝ) (f : PeriodicSobolev L s) :
    ‖airyGroup α L s t f‖ = ‖f‖ := norm_airyGroup_raw α L s t f

/-- At time $t = 0$, the periodic Airy group acts as the identity. -/
@[simp]
theorem airyGroup_zero (α L s : ℝ) (f : PeriodicSobolev L s) : airyGroup α L s 0 f = f := by
  ext k; simp [airyGroup_coeff]

/-- Group law for the periodic Airy unitary group:
$S_{\alpha, L}(t_1 + t_2) f = S_{\alpha, L}(t_1) (S_{\alpha, L}(t_2) f)$. -/
theorem airyGroup_add (α L s t₁ t₂ : ℝ) (f : PeriodicSobolev L s) :
    airyGroup α L s (t₁ + t₂) f = airyGroup α L s t₁ (airyGroup α L s t₂ f) := by
  ext k; simp only [airyGroup_coeff, ← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring

/-- The periodic Airy group preserves the zero-mean condition on $H^s(\mathbb{T}_L)$. -/
theorem airyGroup_hasZeroMean (α L s t : ℝ) {f : PeriodicSobolev L s} (hf : f.HasZeroMean) :
    (airyGroup α L s t f).HasZeroMean := by
  rw [PeriodicSobolev.hasZeroMean_iff, airyGroup_coeff,
    (PeriodicSobolev.hasZeroMean_iff f).1 hf, mul_zero]

/-- The periodic Airy group preserves real-valuedness on $H^s(\mathbb{T}_L)$. -/
theorem airyGroup_isRealValued (α L s t : ℝ) {f : PeriodicSobolev L s} (hf : f.IsRealValued) :
    (airyGroup α L s t f).IsRealValued := by
  rw [PeriodicSobolev.isRealValued_iff]; intro k
  rw [airyGroup_coeff, airyGroup_coeff, (PeriodicSobolev.isRealValued_iff f).1 hf k, star_mul',
    Complex.star_def, ← Complex.exp_conj]
  congr 2; simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, scaledFreq_neg]; push_cast; ring

/-- Strong continuity of the periodic Airy group: $t \mapsto S_{\alpha, L}(t) f$ is continuous. -/
theorem continuous_airyGroup_apply (α L s : ℝ) (f : PeriodicSobolev L s) :
    Continuous (fun t : ℝ ↦ airyGroup α L s t f) := by
  rw [continuous_iff_continuousAt]; intro t₀; rw [Metric.continuousAt_iff']
  have hdiff_sq (t : ℝ) : ‖airyGroup α L s t f - airyGroup α L s t₀ f‖ ^ 2 =
      ∑' k : ℤ, (sobWeight L s k *
        ‖(airyPhase α L k t - airyPhase α L k t₀) * f.coeff k‖) ^ 2 := by
    have h := lp.hasSum_norm (p := 2) (by norm_num)
      (PeriodicSobolev.toℓ2 (airyGroup α L s t f - airyGroup α L s t₀ f))
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    rw [show ‖airyGroup α L s t f - airyGroup α L s t₀ f‖ =
      ‖PeriodicSobolev.toℓ2 (airyGroup α L s t f - airyGroup α L s t₀ f)‖ from rfl, ← h.tsum_eq]
    refine tsum_congr fun k ↦ ?_
    simp only [PeriodicSobolev.toℓ2_apply, PeriodicSobolev.coeff_sub, Pi.sub_apply, airyGroup_coeff,
      norm_smul]
    change (‖sobWeight L s k‖ * ‖airyPhase α L k t * f.coeff k - airyPhase α L k t₀ * f.coeff k‖)
      ^ 2 = _
    rw [Real.norm_of_nonneg (sobWeight_nonneg L s k), ← sub_mul]
  have hbound : Summable (fun k : ℤ ↦ (2 * (sobWeight L s k * ‖f.coeff k‖)) ^ 2) := by
    have hf2 := (lp.hasSum_norm (p := 2) (by norm_num) (PeriodicSobolev.toℓ2 f)).summable
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hf2
    have hf2' : Summable (fun k : ℤ ↦ (sobWeight L s k * ‖f.coeff k‖) ^ 2) :=
      hf2.congr fun k ↦ by
        simp only [PeriodicSobolev.toℓ2_apply, norm_smul]
        change (‖sobWeight L s k‖ * ‖f.coeff k‖) ^ 2 = _
        rw [Real.norm_of_nonneg (sobWeight_nonneg L s k)]
    simpa only [mul_pow] using hf2'.mul_left (2 ^ 2)
  have hmode (k : ℤ) : Tendsto (fun t : ℝ ↦
      (sobWeight L s k * ‖(airyPhase α L k t - airyPhase α L k t₀) * f.coeff k‖) ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have hcont : Continuous (fun t : ℝ ↦ airyPhase α L k t) := by unfold airyPhase; fun_prop
    have h1 := ((hcont.continuousAt (x := t₀)).tendsto.sub
      (tendsto_const_nhds (x := airyPhase α L k t₀))).mul (tendsto_const_nhds (x := f.coeff k))
    simpa only [sub_self, zero_mul, norm_zero, mul_zero, zero_pow two_ne_zero] using
      (tendsto_const_nhds.mul h1.norm).pow 2
  have hdom (k : ℤ) (t : ℝ) :
      ‖(sobWeight L s k * ‖(airyPhase α L k t - airyPhase α L k t₀) * f.coeff k‖) ^ 2‖ ≤
        (2 * (sobWeight L s k * ‖f.coeff k‖)) ^ 2 := by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    refine pow_le_pow_left₀ (mul_nonneg (sobWeight_nonneg L s k) (norm_nonneg _)) ?_ 2
    rw [norm_mul]
    have h2 : ‖airyPhase α L k t - airyPhase α L k t₀‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by rw [norm_airyPhase, norm_airyPhase]; norm_num)
    have hmul : sobWeight L s k * (‖airyPhase α L k t - airyPhase α L k t₀‖ * ‖f.coeff k‖) ≤
        sobWeight L s k * (2 * ‖f.coeff k‖) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
        (sobWeight_nonneg L s k)
    linarith
  have htsum : Tendsto (fun t : ℝ ↦ ‖airyGroup α L s t f - airyGroup α L s t₀ f‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    simp_rw [hdiff_sq]
    simpa only [tsum_zero] using
      tendsto_tsum_of_dominated_convergence hbound hmode (.of_forall fun t k ↦ hdom k t)
  intro ε hε
  filter_upwards [htsum.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with t ht
  rw [dist_eq_norm]; exact lt_of_pow_lt_pow_left₀ 2 hε.le ht

end AiryGroup

/-! ### Section 2: Smooth cutoff `etaCutoff` and temporal Fourier transform `fourierTime` -/

section CutoffAndFourierTime

private def etaBump : ContDiffBump (0 : ℝ) where
  rIn := 1; rOut := 2; rIn_pos := zero_lt_one; rIn_lt_rOut := one_lt_two

/-- Smooth compactly supported temporal cutoff $\eta \in C^\infty_c(\mathbb{R})$ with
$\eta \equiv 1$ on $[-1, 1]$ and $\mathrm{supp}\,\eta \subseteq [-2, 2]$. -/
def etaCutoff (t : ℝ) : ℝ := etaBump t

/-- `etaCutoff` is smooth ($C^\infty$) on $\mathbb{R}$. -/
theorem contDiff_etaCutoff : ContDiff ℝ (⊤ : ℕ∞) etaCutoff := etaBump.contDiff

/-- `etaCutoff` is continuous on $\mathbb{R}$. -/
theorem continuous_etaCutoff : Continuous etaCutoff := etaBump.continuous

/-- `etaCutoff` is everywhere nonnegative. -/
theorem etaCutoff_nonneg (t : ℝ) : 0 ≤ etaCutoff t := etaBump.nonneg

/-- `etaCutoff` is bounded above by $1$. -/
theorem etaCutoff_le_one (t : ℝ) : etaCutoff t ≤ 1 := etaBump.le_one

/-- `etaCutoff` is an even function. -/
theorem etaCutoff_even (t : ℝ) : etaCutoff (-t) = etaCutoff t := etaBump.neg t

/-- `etaCutoff` equals $1$ identically on $[-1, 1]$. -/
theorem etaCutoff_eq_one_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : etaCutoff t = 1 :=
  etaBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]; exact abs_le.2 ht)

/-- `etaCutoff` vanishes outside $(-2, 2)$. -/
theorem etaCutoff_eq_zero_of_two_le_abs {t : ℝ} (ht : 2 ≤ |t|) : etaCutoff t = 0 :=
  etaBump.zero_of_le_dist (by rwa [dist_zero_right, Real.norm_eq_abs])

/-- `etaCutoff` has compact support. -/
theorem hasCompactSupport_etaCutoff : HasCompactSupport etaCutoff := etaBump.hasCompactSupport

/-- The topological support of `etaCutoff` is contained in $[-2, 2]$. -/
theorem tsupport_etaCutoff_subset : tsupport etaCutoff ⊆ Set.Icc (-2 : ℝ) 2 := by
  change tsupport (etaBump : ℝ → ℝ) ⊆ Set.Icc (-2 : ℝ) 2
  rw [etaBump.tsupport_eq]; intro t ht
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at ht; exact abs_le.1 ht

/-- Unnormalized temporal Fourier transform
$\widehat{\varphi}(\tau) = \int_{\mathbb{R}} e^{-i t \tau} \varphi(t)\,dt$. -/
def fourierTime (φ : ℝ → ℂ) (τ : ℝ) : ℂ :=
  ∫ t : ℝ, Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)) * φ t

/-- Function-level definitional unfolding of `fourierTime` (see also `fourierTime_apply`). -/
theorem fourierTime_def (φ : ℝ → ℂ) :
    fourierTime φ = fun τ : ℝ ↦ ∫ t : ℝ, Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)) * φ t :=
  by rfl

/-- Pointwise evaluation formula for `fourierTime`. -/
@[grind =]
theorem fourierTime_apply (φ : ℝ → ℂ) (τ : ℝ) :
    fourierTime φ τ = ∫ t : ℝ, Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)) * φ t := by rfl

private theorem fourierTime_eq_mathlib_fourier (φ : ℝ → ℂ) (τ : ℝ) :
    fourierTime φ τ = 𝓕 φ (τ / (2 * Real.pi)) := by
  rw [fourierTime_apply, Real.fourier_eq]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  dsimp only; rw [Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]; congr 2
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero; field_simp [hpi]

private theorem fourierTime_eq_mul_of_hasDerivAt {φ φ' : ℝ → ℂ}
    (hderiv : ∀ t : ℝ, HasDerivAt φ (φ' t) t) (hφ_int : Integrable φ volume)
    (hφ'_int : Integrable φ' volume) (τ : ℝ) :
    Complex.I * (τ : ℂ) * fourierTime φ τ = fourierTime φ' τ := by
  have hexp_int {g : ℝ → ℂ} (hg : Integrable g volume) :
      Integrable (fun t : ℝ ↦ Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)) * g t) volume :=
    hg.norm.mono' ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ))).aestronglyMeasurable.mul
      hg.aestronglyMeasurable)
      (.of_forall fun t ↦ by rw [norm_mul, norm_cexp_neg_I_ofReal, one_mul])
  have hde (t : ℝ) : HasDerivAt (fun x : ℝ ↦ Complex.exp (-Complex.I * ((x * τ : ℝ) : ℂ)))
      ((-Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ))) t := by
    have h1 : HasDerivAt (fun x : ℝ ↦ -Complex.I * ((x * τ : ℝ) : ℂ)) (-Complex.I * (τ : ℂ)) t := by
      simpa [mul_assoc] using ((hasDerivAt_id t).mul_const τ).ofReal_comp.const_mul (-Complex.I)
    simpa [mul_comm] using h1.cexp
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (u := fun t : ℝ ↦ Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)))
    (u' := fun t : ℝ ↦ (-Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ)))
    (v := φ) (v' := φ') (fun t _ ↦ hde t) (fun t _ ↦ hderiv t) (hexp_int hφ'_int)
    (((hexp_int hφ_int).const_mul (-Complex.I * (τ : ℂ))).congr
      (.of_forall fun _ ↦ by simp only [Pi.mul_apply]; ring)) (hexp_int hφ_int)
  rw [fourierTime_apply, fourierTime_apply, hibp]
  have hmul : ∫ x : ℝ, ((-Complex.I * (τ : ℂ)) * Complex.exp (-Complex.I * ((x * τ : ℝ) : ℂ))) *
        φ x = (-Complex.I * (τ : ℂ)) *
        ∫ x : ℝ, Complex.exp (-Complex.I * ((x * τ : ℝ) : ℂ)) * φ x := by
    rw [← integral_const_mul]; exact integral_congr_ae (.of_forall fun _ ↦ mul_assoc _ _ _)
  rw [hmul]; ring

private theorem contDiff_deriv_of_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ) :
    ContDiff ℝ 1 (deriv φ) := by
  have h2 : ContDiff ℝ ((1 : ℕ) + 1) φ := hφ
  exact (contDiff_succ_iff_deriv (n := (1 : ℕ))).1 h2 |>.2.2

/-- Integration-by-parts quadratic decay bound for `fourierTime` on compactly supported $C^2$
functions: $|\widehat{\varphi}(\tau)| \le (\|\varphi\|_{L^1} + \|\varphi''\|_{L^1})
\langle \tau \rangle^{-2}$. -/
theorem norm_fourierTime_le_of_contDiff_two {φ : ℝ → ℂ} (hφ : ContDiff ℝ 2 φ)
    (hsupp : HasCompactSupport φ) (τ : ℝ) :
    ‖fourierTime φ τ‖ ≤
      ((∫ t : ℝ, ‖φ t‖) + ∫ t : ℝ, ‖deriv (deriv φ) t‖) * japBracket τ ^ (-2 : ℝ) := by
  have hφ1 := contDiff_deriv_of_two hφ
  have hint0 : Integrable φ volume := hφ.continuous.integrable_of_hasCompactSupport hsupp
  have hint1 : Integrable (deriv φ) volume :=
    hφ1.continuous.integrable_of_hasCompactSupport hsupp.deriv
  have hint2 : Integrable (deriv (deriv φ)) volume :=
    (hφ1.continuous_deriv le_rfl).integrable_of_hasCompactSupport hsupp.deriv.deriv
  have h0 : ‖fourierTime φ τ‖ ≤ ∫ t : ℝ, ‖φ t‖ :=
    (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ by
      dsimp only; rw [norm_mul, norm_cexp_neg_I_ofReal, one_mul]))
  have h2eq : (Complex.I * (τ : ℂ)) * (Complex.I * (τ : ℂ)) * fourierTime φ τ =
      fourierTime (deriv (deriv φ)) τ := by
    rw [mul_assoc, fourierTime_eq_mul_of_hasDerivAt
        (fun t ↦ (hφ.differentiable (by norm_num) t).hasDerivAt) hint0 hint1 τ,
      fourierTime_eq_mul_of_hasDerivAt
        (fun t ↦ (hφ1.differentiable (by norm_num) t).hasDerivAt) hint1 hint2 τ]
  have h2 : τ ^ 2 * ‖fourierTime φ τ‖ ≤ ∫ t : ℝ, ‖deriv (deriv φ) t‖ := by
    have hnorm := congrArg norm h2eq
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, ← sq, sq_abs] at hnorm
    rw [hnorm]
    exact (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (.of_forall fun t ↦ by
      dsimp only; rw [norm_mul, norm_cexp_neg_I_ofReal, one_mul]))
  have hsum : japBracket τ ^ 2 * ‖fourierTime φ τ‖ ≤
      (∫ t : ℝ, ‖φ t‖) + ∫ t : ℝ, ‖deriv (deriv φ) t‖ := by
    rw [japBracket_sq, add_mul, one_mul]; linarith
  rw [Real.rpow_neg (japBracket_nonneg τ), Real.rpow_two, ← div_eq_mul_inv,
    le_div_iff₀ (sq_pos_of_pos (japBracket_pos τ))]; linarith

/-- Quadratic decay of the temporal Fourier transform of `etaCutoff`:
$|\widehat{\eta}(\tau)| \le C_\eta \langle \tau \rangle^{-2}$. -/
theorem exists_norm_fourierTime_etaCutoff_le :
    ∃ C > 0, ∀ τ : ℝ,
      ‖fourierTime (fun t ↦ (etaCutoff t : ℂ)) τ‖ ≤ C * japBracket τ ^ (-2 : ℝ) := by
  let φ : ℝ → ℂ := fun t ↦ (etaCutoff t : ℂ)
  have hφ : ContDiff ℝ 2 φ := Complex.ofRealCLM.contDiff.comp (contDiff_etaCutoff.of_le (by simp))
  have hsupp : HasCompactSupport φ := hasCompactSupport_etaCutoff.comp_left Complex.ofReal_zero
  let C : ℝ := (∫ t : ℝ, ‖φ t‖) + (∫ t : ℝ, ‖deriv (deriv φ) t‖) + 1
  have h1 : 0 ≤ ∫ t : ℝ, ‖φ t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ t : ℝ, ‖deriv (deriv φ) t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  refine ⟨C, by dsimp only [C]; linarith, fun τ ↦
    (norm_fourierTime_le_of_contDiff_two hφ hsupp τ).trans
      (mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (japBracket_rpow_nonneg τ (-2)))⟩

/-- Inverse powers $\langle \tau \rangle^{-p}$ of the Japanese bracket are integrable on
$\mathbb{R}$ whenever $p > 1$. -/
theorem integrable_japBracket_rpow_neg {p : ℝ} (hp : 1 < p) :
    Integrable (fun τ : ℝ ↦ japBracket τ ^ (-p)) volume := by
  have hdom : Integrable (fun τ : ℝ ↦ (Real.sqrt 2) ^ p * absBracket τ ^ (-p)) volume := by
    simpa only [sub_zero] using (integrable_absBracket_rpow_neg hp 0).const_mul ((Real.sqrt 2) ^ p)
  refine hdom.mono' (continuous_japBracket.rpow_const fun _ ↦
    Or.inl (japBracket_pos _).ne').aestronglyMeasurable (.of_forall fun τ ↦ ?_)
  rw [Real.norm_of_nonneg (japBracket_rpow_nonneg τ (-p))]
  have h1 := Real.rpow_le_rpow_of_nonpos (absBracket_pos τ)
    (absBracket_le_sqrt_two_mul_japBracket τ) (by linarith : -p ≤ 0)
  rw [Real.mul_rpow (Real.sqrt_nonneg 2) (japBracket_nonneg τ),
    Real.rpow_neg (Real.sqrt_nonneg 2)] at h1
  have hpos : 0 < (Real.sqrt 2) ^ p := Real.rpow_pos_of_pos (Real.sqrt_pos.2 zero_lt_two) p
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2

/-- Continuity of `fourierTime φ` for an integrable function $\varphi \in L^1(\mathbb{R})$. -/
theorem continuous_fourierTime_of_integrable {φ : ℝ → ℂ} (hφ : Integrable φ volume) :
    Continuous (fourierTime φ) :=
  continuous_of_dominated (bound := fun t ↦ ‖φ t‖)
    (fun τ ↦ (by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (-Complex.I * ((t * τ : ℝ) : ℂ))).aestronglyMeasurable.mul
      hφ.aestronglyMeasurable)
    (fun _ ↦ .of_forall fun t ↦ by rw [norm_mul, norm_cexp_neg_I_ofReal, one_mul])
    hφ.norm (.of_forall fun t ↦ by fun_prop)

/-- Fourier inversion formula for the unnormalized temporal Fourier transform `fourierTime`:
$\frac{1}{2\pi} \int_{\mathbb{R}} e^{i t \tau} \widehat{\varphi}(\tau)\,d\tau = \varphi(t)$. -/
theorem fourierTime_inv_eq {φ : ℝ → ℂ} (hcont : Continuous φ) (hφ : Integrable φ volume)
    (hFφ : Integrable (fourierTime φ) volume) (t : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
      fourierTime φ τ = φ t := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hF_mathlib : Integrable (𝓕 φ) volume :=
    (hFφ.comp_mul_left' h2pi.ne').congr (.of_forall fun ξ ↦ by
      dsimp only [Function.comp_apply]
      rw [fourierTime_eq_mathlib_fourier, mul_div_cancel_left₀ ξ h2pi.ne'])
  have ht := congrFun (hcont.fourierInv_fourier_eq hφ hF_mathlib) t
  rw [Real.fourierInv_eq] at ht; rw [← ht]
  have hsub := Measure.integral_comp_mul_left
    (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * fourierTime φ τ) (2 * Real.pi)
  rw [abs_inv, abs_of_pos h2pi, Complex.real_smul] at hsub; rw [← hsub]
  refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
  dsimp only; rw [fourierTime_eq_mathlib_fourier, mul_div_cancel_left₀ ξ h2pi.ne',
    Circle.smul_def, Real.fourierChar_apply, smul_eq_mul]
  congr 2; simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- Frequency-shifted Fourier inversion formula for `fourierTime`:
$\frac{1}{2\pi} \int_{\mathbb{R}} e^{i t \tau} \widehat{\varphi}(\tau - \omega)\,d\tau =
e^{i \omega t} \varphi(t)$. -/
theorem fourierTime_inv_shift_eq {φ : ℝ → ℂ} (hcont : Continuous φ)
    (hφ : Integrable φ volume) (hFφ : Integrable (fourierTime φ) volume) (ω t : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) * ∫ τ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
      fourierTime φ (τ - ω) = Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) * φ t := by
  have h1 : (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) * fourierTime φ (τ - ω)) =
      fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((τ - ω + ω : ℝ) : ℂ)) *
        fourierTime φ (τ - ω) := funext fun τ ↦ by rw [sub_add_cancel]
  rw [h1, integral_sub_right_eq_self
    (fun σ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((σ + ω : ℝ) : ℂ)) * fourierTime φ σ) ω]
  have hpull : ∫ σ : ℝ, Complex.exp (Complex.I * (t : ℂ) * ((σ + ω : ℝ) : ℂ)) * fourierTime φ σ =
      Complex.exp (Complex.I * ((ω * t : ℝ) : ℂ)) *
        ∫ σ : ℝ, Complex.exp (Complex.I * (t : ℂ) * (σ : ℂ)) * fourierTime φ σ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ ↦ by
      dsimp only; rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
  rw [hpull, ← mul_assoc, mul_comm (((2 * Real.pi)⁻¹ : ℝ) : ℂ), mul_assoc,
    fourierTime_inv_eq hcont hφ hFφ t]

private abbrev etaC : ℝ → ℂ := fun t ↦ (etaCutoff t : ℂ)

/-- The complexified smooth cutoff $t \mapsto (\eta(t) : \mathbb{C})$ is $C^2$. -/
theorem contDiff_ofReal_etaCutoff : ContDiff ℝ 2 (fun t : ℝ ↦ (etaCutoff t : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_etaCutoff.of_le (by simp))

/-- The complexified smooth cutoff has compact support. -/
theorem hasCompactSupport_ofReal_etaCutoff :
    HasCompactSupport (fun t : ℝ ↦ (etaCutoff t : ℂ)) :=
  hasCompactSupport_etaCutoff.comp_left Complex.ofReal_zero

/-- The complexified smooth cutoff is integrable on $\mathbb{R}$. -/
theorem integrable_ofReal_etaCutoff :
    Integrable (fun t : ℝ ↦ (etaCutoff t : ℂ)) volume :=
  contDiff_ofReal_etaCutoff.continuous.integrable_of_hasCompactSupport
    hasCompactSupport_ofReal_etaCutoff

/-- Continuity of the temporal Fourier transform of `etaCutoff`. -/
theorem continuous_fourierTime_etaCutoff :
    Continuous (fourierTime (fun t : ℝ ↦ (etaCutoff t : ℂ))) :=
  continuous_fourierTime_of_integrable integrable_ofReal_etaCutoff

private def etaDecayConst : ℝ := (∫ t : ℝ, ‖etaC t‖) + (∫ t : ℝ, ‖deriv (deriv etaC) t‖) + 1

private theorem etaDecayConst_pos : 0 < etaDecayConst := by
  have h1 : 0 ≤ ∫ t : ℝ, ‖etaC t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ t : ℝ, ‖deriv (deriv etaC) t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  unfold etaDecayConst; linarith

private theorem norm_fourierTime_etaC_le (τ : ℝ) :
    ‖fourierTime etaC τ‖ ≤ etaDecayConst * japBracket τ ^ (-2 : ℝ) :=
  (norm_fourierTime_le_of_contDiff_two contDiff_ofReal_etaCutoff
    hasCompactSupport_ofReal_etaCutoff τ).trans
    (mul_le_mul_of_nonneg_right (by unfold etaDecayConst; linarith) (japBracket_rpow_nonneg τ (-2)))

/-- Integrability of the temporal Fourier transform of `etaCutoff`. -/
theorem integrable_fourierTime_etaCutoff :
    Integrable (fourierTime (fun t : ℝ ↦ (etaCutoff t : ℂ))) volume :=
  ((integrable_japBracket_rpow_neg (p := 2) one_lt_two).const_mul etaDecayConst).mono'
    continuous_fourierTime_etaCutoff.aestronglyMeasurable (.of_forall norm_fourierTime_etaC_le)

private theorem integrable_japBracket_fourierTime_etaC_sq :
    Integrable (fun σ : ℝ ↦ (japBracket σ ^ (1 / 2 : ℝ) * ‖fourierTime etaC σ‖) ^ 2) volume := by
  refine ((integrable_japBracket_rpow_neg (p := 3) (by norm_num)).const_mul
    (etaDecayConst ^ 2)).mono'
    (((continuous_japBracket.rpow_const fun _ ↦ Or.inl (japBracket_pos _).ne').mul
      continuous_fourierTime_etaCutoff.norm).pow 2).aestronglyMeasurable (.of_forall fun σ ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : japBracket σ ^ (1 / 2 : ℝ) * ‖fourierTime etaC σ‖ ≤
      etaDecayConst * japBracket σ ^ (-(3 / 2 : ℝ)) :=
    (mul_le_mul_of_nonneg_left (norm_fourierTime_etaC_le σ)
      (japBracket_rpow_nonneg σ (1 / 2))).trans_eq
      (by rw [mul_left_comm, ← Real.rpow_add (japBracket_pos σ)]; norm_num)
  refine (pow_le_pow_left₀ (mul_nonneg (japBracket_rpow_nonneg _ _) (norm_nonneg _)) hle 2).trans_eq
    ?_
  rw [mul_pow, ← Real.rpow_natCast (japBracket σ ^ (-(3 / 2 : ℝ))) 2,
    ← Real.rpow_mul (japBracket_nonneg σ)]; norm_num

private def etaYConst : ℝ :=
  Real.sqrt (∫ σ : ℝ, (japBracket σ ^ (1 / 2 : ℝ) * ‖fourierTime etaC σ‖) ^ 2) +
    ∫ σ : ℝ, ‖fourierTime etaC σ‖

private theorem etaYConst_nonneg : 0 ≤ etaYConst :=
  add_nonneg (Real.sqrt_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)

/-- Smoothness ($C^2$) of the polynomial-weighted cutoff $t \mapsto t^n \eta(t)$. -/
theorem contDiff_pow_mul_etaCutoff (n : ℕ) :
    ContDiff ℝ 2 (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ)) :=
  (Complex.ofRealCLM.contDiff.pow n).mul contDiff_ofReal_etaCutoff

/-- Compact support of $t \mapsto t^n \eta(t)$. -/
theorem hasCompactSupport_pow_mul_etaCutoff (n : ℕ) :
    HasCompactSupport (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ)) :=
  hasCompactSupport_ofReal_etaCutoff.mul_left

/-- Integrability of $t \mapsto t^n \eta(t)$. -/
theorem integrable_pow_mul_etaCutoff (n : ℕ) :
    Integrable (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ)) volume :=
  (contDiff_pow_mul_etaCutoff n).continuous.integrable_of_hasCompactSupport
    (hasCompactSupport_pow_mul_etaCutoff n)

/-- Continuity of the temporal Fourier transform of $t \mapsto t^n \eta(t)$. -/
theorem continuous_fourierTime_pow_mul_etaCutoff (n : ℕ) :
    Continuous (fourierTime (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ))) :=
  continuous_fourierTime_of_integrable (integrable_pow_mul_etaCutoff n)

private def etaPowBaseConst : ℝ :=
  2 * (∫ t : ℝ, ‖etaC t‖) + 2 * (∫ t : ℝ, ‖deriv etaC t‖) + (∫ t : ℝ, ‖deriv (deriv etaC) t‖) + 1

private theorem etaPowBaseConst_pos : 0 < etaPowBaseConst := by
  have h0 : 0 ≤ ∫ t : ℝ, ‖etaC t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h1 : 0 ≤ ∫ t : ℝ, ‖deriv etaC t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h2 : 0 ≤ ∫ t : ℝ, ‖deriv (deriv etaC) t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  unfold etaPowBaseConst; linarith

private theorem norm_fourierTime_pow_mul_etaC_le (n : ℕ) (σ : ℝ) :
    ‖fourierTime (fun t : ℝ ↦ (t : ℂ) ^ n * etaC t) σ‖ ≤
      etaPowBaseConst * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n * japBracket σ ^ (-2 : ℝ) := by
  let f : ℝ → ℂ := fun t ↦ (t : ℂ) ^ n * etaC t
  have hφ1 := contDiff_deriv_of_two contDiff_ofReal_etaCutoff
  have hint0 : Integrable (fun t : ℝ ↦ ‖etaC t‖) volume := integrable_ofReal_etaCutoff.norm
  have hint1 : Integrable (fun t : ℝ ↦ ‖deriv etaC t‖) volume :=
    (hφ1.continuous.integrable_of_hasCompactSupport hasCompactSupport_ofReal_etaCutoff.deriv).norm
  have hint2 : Integrable (fun t : ℝ ↦ ‖deriv (deriv etaC) t‖) volume :=
    ((hφ1.continuous_deriv le_rfl).integrable_of_hasCompactSupport
      hasCompactSupport_ofReal_etaCutoff.deriv.deriv).norm
  have hd_pow (m : ℕ) (t : ℝ) : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ m)
      ((m : ℂ) * (t : ℂ) ^ (m - 1)) t := by simpa using (hasDerivAt_pow m (t : ℂ)).comp_ofReal
  have hd_eta (t : ℝ) : HasDerivAt etaC (deriv etaC t) t :=
    (contDiff_ofReal_etaCutoff.differentiable (by norm_num) t).hasDerivAt
  have hd2_eta (t : ℝ) : HasDerivAt (deriv etaC) (deriv (deriv etaC) t) t :=
    (hφ1.differentiable (by norm_num) t).hasDerivAt
  have hd1 (t : ℝ) : deriv f t =
      (n : ℂ) * (t : ℂ) ^ (n - 1) * etaC t + (t : ℂ) ^ n * deriv etaC t :=
    ((hd_pow n t).mul (hd_eta t)).deriv
  have hd2 (t : ℝ) : deriv (deriv f) t =
      ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 1 - 1) * etaC t +
        (n : ℂ) * (t : ℂ) ^ (n - 1) * deriv etaC t) +
      ((n : ℂ) * (t : ℂ) ^ (n - 1) * deriv etaC t + (t : ℂ) ^ n * deriv (deriv etaC) t) := by
    rw [show deriv f = fun x : ℝ ↦
        (n : ℂ) * (x : ℂ) ^ (n - 1) * etaC x + (x : ℂ) ^ n * deriv etaC x from funext hd1]
    have ha : HasDerivAt (fun x : ℝ ↦ (n : ℂ) * (x : ℂ) ^ (n - 1) * etaC x)
        ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 1 - 1) * etaC t +
          (n : ℂ) * (t : ℂ) ^ (n - 1) * deriv etaC t) t := by
      convert ((hd_pow (n - 1) t).const_mul (n : ℂ)).mul (hd_eta t) using 1; ring
    exact (ha.add ((hd_pow n t).mul (hd2_eta t))).deriv
  have htsupp : tsupport etaC ⊆ Set.Icc (-2 : ℝ) 2 := fun t ht ↦ tsupport_etaCutoff_subset
    (closure_mono (fun x hx ↦ by
      simp only [Function.mem_support, etaC, ne_eq, Complex.ofReal_eq_zero] at hx ⊢; exact hx) ht)
  have hpow_le (m : ℕ) (hm : m ≤ n) {t : ℝ} (ht : t ∈ tsupport etaC) : |t| ^ m ≤ (2 : ℝ) ^ n :=
    (pow_le_pow_left₀ (abs_nonneg t) (abs_le.2 (htsupp ht)) m).trans
      (pow_le_pow_right₀ one_le_two hm)
  have h0_le : ∫ t : ℝ, ‖f t‖ ≤ (2 : ℝ) ^ n * ∫ t : ℝ, ‖etaC t‖ := by
    rw [← integral_const_mul]
    refine integral_mono (integrable_pow_mul_etaCutoff n).norm (hint0.const_mul _) fun t ↦ ?_
    by_cases ht : t ∈ tsupport etaC
    · rw [show f t = (t : ℂ) ^ n * etaC t from rfl, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right (hpow_le n le_rfl ht) (norm_nonneg _)
    · simp [f, image_eq_zero_of_notMem_tsupport ht]
  have h2_le : ∫ t : ℝ, ‖deriv (deriv f) t‖ ≤
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n *
        ((∫ t : ℝ, ‖etaC t‖) + 2 * (∫ t : ℝ, ‖deriv etaC t‖) +
          ∫ t : ℝ, ‖deriv (deriv etaC) t‖) := by
    have hdom_int : Integrable (fun t : ℝ ↦ ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n *
        (‖etaC t‖ + 2 * ‖deriv etaC t‖ + ‖deriv (deriv etaC) t‖)) volume :=
      ((hint0.add (hint1.const_mul 2)).add hint2).const_mul (((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n)
    have hdom_eq : ∫ t : ℝ, ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n *
          (‖etaC t‖ + 2 * ‖deriv etaC t‖ + ‖deriv (deriv etaC) t‖) =
        ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n *
          ((∫ t : ℝ, ‖etaC t‖) + 2 * (∫ t : ℝ, ‖deriv etaC t‖) +
            ∫ t : ℝ, ‖deriv (deriv etaC) t‖) := by
      rw [integral_const_mul]; congr 1
      have h01 : Integrable (fun t : ℝ ↦ ‖etaC t‖ + 2 * ‖deriv etaC t‖) volume :=
        hint0.add (hint1.const_mul 2)
      rw [integral_add h01 hint2, integral_add hint0 (hint1.const_mul 2), integral_const_mul]
    rw [← hdom_eq]
    have hη_n2 : Integrable (fun t : ℝ ↦ ‖deriv (deriv f) t‖) volume :=
      (((contDiff_deriv_of_two (contDiff_pow_mul_etaCutoff n)).continuous_deriv
        le_rfl).integrable_of_hasCompactSupport
        (hasCompactSupport_pow_mul_etaCutoff n).deriv.deriv).norm
    refine integral_mono hη_n2 hdom_int fun t ↦ ?_
    by_cases ht : t ∈ tsupport etaC
    · rw [hd2 t]
      have hA := norm_add_le
        ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 1 - 1) * etaC t +
          (n : ℂ) * (t : ℂ) ^ (n - 1) * deriv etaC t)
        ((n : ℂ) * (t : ℂ) ^ (n - 1) * deriv etaC t + (t : ℂ) ^ n * deriv (deriv etaC) t)
      have hB := norm_add_le ((n : ℂ) * ((n - 1 : ℕ) : ℂ) * (t : ℂ) ^ (n - 1 - 1) * etaC t)
        ((n : ℂ) * (t : ℂ) ^ (n - 1) * deriv etaC t)
      have hC := norm_add_le ((n : ℂ) * (t : ℂ) ^ (n - 1) * deriv etaC t)
        ((t : ℂ) ^ n * deriv (deriv etaC) t)
      simp only [norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_real,
        Real.norm_eq_abs] at hB hC
      have hnn : (n : ℝ) * ((n - 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        have hsub : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hn0 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have h1le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
      have hp0 := hpow_le (n - 1 - 1) (by omega) ht
      have hp1 := hpow_le (n - 1) (by omega) ht
      have hp2 := hpow_le n le_rfl ht
      have ht1 : (n : ℝ) * ((n - 1 : ℕ) : ℝ) * |t| ^ (n - 1 - 1) * |etaCutoff t| ≤
          ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n * |etaCutoff t| := by gcongr
      have ht2 : (n : ℝ) * |t| ^ (n - 1) * ‖deriv etaC t‖ ≤
          ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n * ‖deriv etaC t‖ := by gcongr
      have ht3 : |t| ^ n * ‖deriv (deriv etaC) t‖ ≤
          ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n * ‖deriv (deriv etaC) t‖ :=
        (by rw [one_mul]; gcongr : |t| ^ n * ‖deriv (deriv etaC) t‖ ≤
          1 * (2 : ℝ) ^ n * ‖deriv (deriv etaC) t‖).trans (by gcongr)
      have hnorm_eta : ‖etaC t‖ = |etaCutoff t| := by
        rw [Complex.norm_real, Real.norm_eq_abs]
      rw [hnorm_eta]; linarith
    · have hz : f =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) :=
        (notMem_tsupport_iff_eventuallyEq.1 ht).mono fun x hx ↦ by simp [f, hx]
      have hz1 : deriv f =ᶠ[𝓝 t] fun _ ↦ (0 : ℂ) :=
        hz.deriv.mono fun x hx ↦ by simpa only [deriv_const] using hx
      have hz2 : deriv (deriv f) t = 0 := by
        simpa only [deriv_const] using hz1.deriv_eq
      rw [hz2, norm_zero]
      have hnn : 0 ≤ ‖etaC t‖ + 2 * ‖deriv etaC t‖ + ‖deriv (deriv etaC) t‖ := by positivity
      positivity
  refine (norm_fourierTime_le_of_contDiff_two (contDiff_pow_mul_etaCutoff n)
    (hasCompactSupport_pow_mul_etaCutoff n) σ).trans
    (mul_le_mul_of_nonneg_right ?_ (japBracket_rpow_nonneg σ (-2)))
  have h1le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hI0 : 0 ≤ ∫ t : ℝ, ‖etaC t‖ := integral_nonneg fun _ ↦ norm_nonneg _
  have h0' : (2 : ℝ) ^ n * ∫ t : ℝ, ‖etaC t‖ ≤
      ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n * ∫ t : ℝ, ‖etaC t‖ := by
    calc (2 : ℝ) ^ n * ∫ t : ℝ, ‖etaC t‖ = 1 * (2 : ℝ) ^ n * ∫ t : ℝ, ‖etaC t‖ := by rw [one_mul]
      _ ≤ _ := by gcongr
  unfold etaPowBaseConst; nlinarith [show (0 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n by positivity]

/-- Uniform quadratic decay bound for `fourierTime` applied to $t \mapsto t^n \eta(t)$:
there exists $C > 0$ such that for all $n \in \mathbb{N}$ and $\sigma \in \mathbb{R}$,
$|\widehat{t^n \eta}(\sigma)| \le C (n + 1)^2 2^n \langle \sigma \rangle^{-2}$. -/
theorem exists_norm_fourierTime_pow_mul_etaCutoff_le :
    ∃ C > 0, ∀ (n : ℕ) (σ : ℝ),
      ‖fourierTime (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ)) σ‖ ≤
        C * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ n * japBracket σ ^ (-2 : ℝ) :=
  ⟨etaPowBaseConst, etaPowBaseConst_pos, norm_fourierTime_pow_mul_etaC_le⟩

/-- Integrability of the temporal Fourier transform of $t \mapsto t^n \eta(t)$. -/
theorem integrable_fourierTime_pow_mul_etaCutoff (n : ℕ) :
    Integrable (fourierTime (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ))) volume :=
  ((integrable_japBracket_rpow_neg (p := 2) one_lt_two).const_mul _).mono'
    (continuous_fourierTime_pow_mul_etaCutoff n).aestronglyMeasurable
    (.of_forall (norm_fourierTime_pow_mul_etaC_le n))

/-- Conjugate symmetry of `fourierTime` on real-valued polynomial-weighted cutoffs $t^n \eta(t)$. -/
theorem fourierTime_pow_mul_etaCutoff_neg (n : ℕ) (σ : ℝ) :
    fourierTime (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ)) (-σ) =
      star (fourierTime (fun t : ℝ ↦ (t : ℂ) ^ n * (etaCutoff t : ℂ)) σ) := by
  rw [fourierTime_apply, fourierTime_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [map_mul, map_pow, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_neg]; congr 2; ring

end CutoffAndFourierTime

/-! ### Section 3: Linear Airy estimate `cutoffAiryCLM` -/

section LinearAiryEstimate

private theorem lintegral_rpow_two_sobWeight (L s : ℝ) (f : PeriodicSobolev L s) :
    ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k : ℤ, (ENNReal.ofReal (scaledFreqWeight L s k) * ‖f.coeff k‖ₑ) ^ (2 : ℝ) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  have h2pi : 0 < 2 * Real.pi * posScale L := by positivity [posScale_pos L]
  have hsum : HasSum (fun k : ℤ ↦ (sobWeight L s k * ‖f.coeff k‖) ^ 2) (‖f‖ ^ 2) := by
    have h := lp.hasSum_norm (p := 2) (by norm_num) (PeriodicSobolev.toℓ2 f)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at h
    convert h using 2 with k
    simp only [PeriodicSobolev.toℓ2_apply, norm_smul]
    change (sobWeight L s k * ‖f.coeff k‖) ^ 2 = (‖sobWeight L s k‖ * ‖f.coeff k‖) ^ 2
    rw [Real.norm_of_nonneg (sobWeight_nonneg L s k)]
  rw [← hsum.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsum.summable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  rw [ENNReal.ofReal_pow (mul_nonneg (sobWeight_nonneg L s k) (norm_nonneg _)),
    ← ENNReal.rpow_natCast, Nat.cast_ofNat]
  unfold sobWeight
  rw [ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg h2pi.le _) (scaledFreqWeight_nonneg L s k)),
    ENNReal.ofReal_mul (Real.rpow_nonneg h2pi.le _), ofReal_norm, mul_assoc (ENNReal.ofReal _),
    ← ofReal_two_pi_rpow_sq L, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

private theorem lintegral_rpow_two_sobWeight_norm (L s : ℝ) (f : PeriodicSobolev L s) :
    ENNReal.ofReal (2 * Real.pi * posScale L)⁻¹ *
        ∑' k : ℤ, (ENNReal.ofReal (scaledFreqWeight L s k) *
          ENNReal.ofReal ‖f.coeff k‖) ^ (2 : ℝ) =
      ENNReal.ofReal (‖f‖ ^ 2) := by
  simpa only [ofReal_norm] using lintegral_rpow_two_sobWeight L s f

private theorem periodicYENorm_cutoffAiry_le (α L s : ℝ) (f : PeriodicSobolev L s) :
    periodicYENorm α L s (fun k τ ↦ fourierTime etaC (airyMod α L k τ) * f.coeff k) ≤
      ENNReal.ofReal (etaYConst * ‖f‖) := by
  set I₂ : ℝ := ∫ σ : ℝ, (japBracket σ ^ (1 / 2 : ℝ) * ‖fourierTime etaC σ‖) ^ 2
  set I₁ : ℝ := ∫ σ : ℝ, ‖fourierTime etaC σ‖
  have hI₂_nn : 0 ≤ I₂ := integral_nonneg fun _ ↦ sq_nonneg _
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  have hxsb : periodicXsbENorm α L s (1 / 2)
        (fun k τ ↦ fourierTime etaC (airyMod α L k τ) * f.coeff k) ≤
      ENNReal.ofReal (Real.sqrt I₂ * ‖f‖) := by
    refine periodicXsbENorm_le_of_sobSlice (Real.sqrt_nonneg I₂) (norm_nonneg f) _
      (fun k ↦ ‖f.coeff k‖) (lintegral_rpow_two_sobWeight_norm L s f) fun k ↦ ?_
    have hpt (τ : ℝ) : (ENNReal.ofReal (periodicXsbWeight α L s (1 / 2) k τ) *
          ‖fourierTime etaC (airyMod α L k τ) * f.coeff k‖ₑ) ^ (2 : ℝ) =
        ENNReal.ofReal ((japBracket (airyMod α L k τ) ^ (1 / 2 : ℝ) *
            ‖fourierTime etaC (airyMod α L k τ)‖) ^ 2) *
          (ENNReal.ofReal (scaledFreqWeight L s k) * ENNReal.ofReal ‖f.coeff k‖) ^ (2 : ℝ) := by
      rw [periodicXsbWeight_apply, ENNReal.ofReal_mul (scaledFreqWeight_nonneg L s k), eNorm_mul,
        ENNReal.ofReal_pow (mul_nonneg (japBracket_rpow_nonneg _ _) (norm_nonneg _)),
        ← ENNReal.rpow_natCast, Nat.cast_ofNat, ENNReal.ofReal_mul (japBracket_rpow_nonneg _ _),
        ofReal_norm, ofReal_norm, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      congr 1; ring
    simp_rw [hpt]
    have hm : Measurable (fun τ : ℝ ↦ ENNReal.ofReal ((japBracket (airyMod α L k τ) ^ (1 / 2 : ℝ) *
        ‖fourierTime etaC (airyMod α L k τ)‖) ^ 2)) :=
      ENNReal.measurable_ofReal.comp
        ((((continuous_japBracket.comp (continuous_airyMod α L k)).rpow_const fun _ ↦
          Or.inl (japBracket_pos _).ne').mul
          (continuous_fourierTime_etaCutoff.comp (continuous_airyMod α L k)).norm).pow 2).measurable
    rw [lintegral_mul_const _ hm, Real.sq_sqrt hI₂_nn]; simp_rw [airyMod_apply]
    rw [lintegral_sub_right_eq_self
      (fun σ ↦ ENNReal.ofReal ((japBracket σ ^ (1 / 2 : ℝ) * ‖fourierTime etaC σ‖) ^ 2)) _,
      ← ofReal_integral_eq_lintegral_ofReal integrable_japBracket_fourierTime_etaC_sq
        (.of_forall fun _ ↦ sq_nonneg _)]
  have hl2l1 : periodicL2L1ENorm L s (fun _ _ ↦ 1)
        (fun k τ ↦ fourierTime etaC (airyMod α L k τ) * f.coeff k) ≤
      ENNReal.ofReal (I₁ * ‖f‖) := by
    refine periodicL2L1ENorm_le_of_sobSlice hI₁_nn (norm_nonneg f) _ _ (fun k ↦ ‖f.coeff k‖)
      (lintegral_rpow_two_sobWeight_norm L s f) fun k ↦ ?_
    simp_rw [mul_one, eNorm_mul, mul_left_comm (ENNReal.ofReal (scaledFreqWeight L s k)),
      ofReal_norm]
    have hm : Measurable (fun τ : ℝ ↦ ‖fourierTime etaC (airyMod α L k τ)‖ₑ) :=
      (continuous_fourierTime_etaCutoff.comp (continuous_airyMod α L k)).eNorm.measurable
    rw [lintegral_mul_const _ hm]; simp_rw [airyMod_apply]
    rw [lintegral_sub_right_eq_self (fun σ ↦ ‖fourierTime etaC σ‖ₑ) _,
      show (∫⁻ σ : ℝ, ‖fourierTime etaC σ‖ₑ) = ENNReal.ofReal I₁ by
        rw [ofReal_integral_eq_lintegral_ofReal integrable_fourierTime_etaCutoff.norm
          (.of_forall fun _ ↦ norm_nonneg _)]
        exact lintegral_congr fun _ ↦ (ofReal_norm _).symm,
      mul_comm (ENNReal.ofReal (scaledFreqWeight L s k)), ← mul_assoc]
  rw [periodicYENorm_def]
  refine (add_le_add hxsb hl2l1).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← add_mul]; rfl

/-- Linear Airy operator with smooth temporal cutoff:
$f \mapsto \eta(t) S_{\alpha, L}(t) f \in Y^s_{\alpha, L}$, represented in spacetime Fourier space
by $(k, \tau) \mapsto \widehat{\eta}(\tau - \alpha (k / L)^3) \hat f(k)$. -/
def cutoffAiryCLM (α L s : ℝ) : PeriodicSobolev L s →L[ℂ] PeriodicY α L s :=
  mkPeriodicYCLM α L s etaYConst etaYConst_nonneg
    (fun f k τ ↦ fourierTime etaC (airyMod α L k τ) * f.coeff k)
    (fun _ k ↦ ((continuous_fourierTime_etaCutoff.comp (continuous_airyMod α L k)).mul
      continuous_const).aestronglyMeasurable)
    (periodicYENorm_cutoffAiry_le α L s)
    (fun _ _ _ ↦ .of_forall fun _ ↦ by simp [PeriodicSobolev.coeff_add, mul_add])
    (fun _ _ _ ↦ .of_forall fun _ ↦ by simp [PeriodicSobolev.coeff_smul]; ring)

/-- Spacetime Fourier representation of `cutoffAiryCLM`. -/
theorem fourier_cutoffAiryCLM (α L s : ℝ) (f : PeriodicSobolev L s) (k : ℤ) :
    (cutoffAiryCLM α L s f).fourier k =ᵐ[volume]
      fun τ : ℝ ↦ fourierTime (fun t ↦ (etaCutoff t : ℂ)) (airyMod α L k τ) * f.coeff k :=
  fourier_mkPeriodicYCLM ..

/-- Time-slice identification for the linear Airy map:
$(\eta S_{\alpha, L} f)(t) = \eta(t) S_{\alpha, L}(t) f$ for all $t \in \mathbb{R}$. -/
theorem evalTimeAt_cutoffAiryCLM (α L s : ℝ) (f : PeriodicSobolev L s) (t : ℝ) :
    (cutoffAiryCLM α L s f).evalTimeAt t = (etaCutoff t : ℂ) • airyGroup α L s t f := by
  ext k
  rw [PeriodicY.coeff_evalTimeAt, PeriodicSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
    airyGroup_coeff]
  have hcongr : (fun τ : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        (cutoffAiryCLM α L s f).fourier k τ) =ᵐ[volume]
      fun τ : ℝ ↦ (Complex.exp (Complex.I * (t : ℂ) * (τ : ℂ)) *
        fourierTime etaC (τ - α * scaledFreq L k ^ 3)) * f.coeff k :=
    (fourier_cutoffAiryCLM α L s f k).mono fun τ hτ ↦ by
      dsimp only at hτ ⊢; rw [hτ, airyMod_apply, ← mul_assoc]
  rw [integral_congr_ae hcongr, integral_mul_const, ← mul_assoc,
    fourierTime_inv_shift_eq contDiff_ofReal_etaCutoff.continuous integrable_ofReal_etaCutoff
      integrable_fourierTime_etaCutoff (α * scaledFreq L k ^ 3) t]
  ring

/-- On $[-1, 1]$, `cutoffAiryCLM` agrees identically with the periodic Airy group. -/
theorem evalTimeAt_cutoffAiryCLM_of_mem_Icc (α L s : ℝ) (f : PeriodicSobolev L s) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    (cutoffAiryCLM α L s f).evalTimeAt t = airyGroup α L s t f := by
  rw [evalTimeAt_cutoffAiryCLM, etaCutoff_eq_one_of_mem_Icc ht, Complex.ofReal_one, one_smul]

/-- `cutoffAiryCLM` preserves the zero-mean property. -/
theorem hasZeroMean_cutoffAiryCLM (α L s : ℝ) {f : PeriodicSobolev L s} (hf : f.HasZeroMean) :
    (cutoffAiryCLM α L s f).HasZeroMean := by
  rw [PeriodicBourgainL1.hasZeroMean_iff]
  exact (fourier_cutoffAiryCLM α L s f 0).trans (.of_forall fun _ ↦ by
    simp [(PeriodicSobolev.hasZeroMean_iff f).1 hf])

/-- `cutoffAiryCLM` preserves real-valuedness. -/
theorem isRealValued_cutoffAiryCLM (α L s : ℝ) {f : PeriodicSobolev L s} (hf : f.IsRealValued) :
    (cutoffAiryCLM α L s f).IsRealValued := by
  rw [PeriodicBourgainL1.isRealValued_iff]; intro k
  have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae
    (fourier_cutoffAiryCLM α L s f (-k))
  filter_upwards [hneg, fourier_cutoffAiryCLM α L s f k] with τ h1 h2
  rw [h1, h2, airyMod_neg, (PeriodicSobolev.isRealValued_iff f).1 hf k, star_mul']
  congr 1; rw [fourierTime_apply, fourierTime_apply, Complex.star_def, ← integral_conj]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [map_mul, ← Complex.exp_conj, map_neg, Complex.conj_I, Complex.conj_ofReal,
    Complex.ofReal_mul, Complex.ofReal_neg]; congr 2; ring

/-- Universal linear Airy estimate: there exists $C_1 > 0$, independent of $\alpha, L, s$, such
that $\|\eta(t) S_{\alpha, L}(t) f\|_{Y^s_{\alpha, L}} \le C_1 \|f\|_{H^s(\mathbb{T}_L)}$. -/
theorem exists_linear_airy_bound :
    ∃ C₁ > 0, ∀ (α L s : ℝ) (f : PeriodicSobolev L s), ‖cutoffAiryCLM α L s f‖ ≤ C₁ * ‖f‖ :=
  ⟨etaYConst + 1, by linarith [etaYConst_nonneg], fun α L s f ↦
    (norm_mkPeriodicYCLM_le ..).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg f))⟩

end LinearAiryEstimate

end MeasureTheory
