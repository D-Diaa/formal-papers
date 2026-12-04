/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.ExpSchwartz
public import PaperLib.Analysis.LocallyConvex.PeriodicSchauder.Sec4_2_2.SmoothPeriodic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Multiplicative Periodization $\Phi_\gamma$ on $\mathbb{R}_{>0}$

This module constructs multiplicative periodization on the Schwartz space `𝓢(ℝ, ℂ)`
(`periodizeSchwartzCLM`) and on the exponentially decaying Schwartz space `ExpSchwartzPosReal`
(`periodizeCLM`), proves compatibility under `toSchwartzLogCLM`, dilation invariance
(`periodizeCLM_dilateCLM_gamma`), vanishing on `diffOpCLM` (`periodizeCLM_diffOpCLM`),
Mellin–Fourier intertwining (`fourierCoeffCLM_periodizeCLM`), and the exact kernel characterization
`ker_periodizeCLM_eq_range_diffOpCLM`.

## Main declarations

- `PeriodicSchauder.Sec4_2_2.periodizeSchwartzCLM`,
  `PeriodicSchauder.Sec4_2_2.periodizeCLM`,
  `PeriodicSchauder.Sec4_2_2.periodizeSchwartzCLM_toSchwartzLogCLM`,
  `PeriodicSchauder.Sec4_2_2.periodizeCLM_dilateCLM_gamma`,
  `PeriodicSchauder.Sec4_2_2.periodizeCLM_diffOpCLM`,
  `PeriodicSchauder.Sec4_2_2.fourierCoeffCLM_periodizeCLM`,
  `PeriodicSchauder.Sec4_2_2.ker_periodizeCLM_eq_range_diffOpCLM`
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff NNReal SchwartzMap

namespace PeriodicSchauder.Sec4_2_2

section Periodization

lemma schwartz_shift_bound (γ : ℝ) (hγ : 1 < γ) (j : ℕ) (f : 𝓢(ℝ, ℂ)) {R : ℝ}
    (_hR : 0 ≤ R) (k : ℤ) {u : ℝ} (hu : |u| ≤ R) :
    ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖ ≤
      ((2 + 2 * R ^ 2) / min 1 ((Real.log γ) ^ 2)) *
        (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f) *
        ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hmin : 0 < min 1 ((Real.log γ) ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hT)
  have hpoly : (1 + (u + (k : ℝ) * Real.log γ) ^ 2) *
      ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖ ≤
      SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ), add_mul, one_mul]
    have h0 := SchwartzMap.le_seminorm ℂ 0 j f (u + (k : ℝ) * Real.log γ)
    have h2 := SchwartzMap.le_seminorm ℂ 2 j f (u + (k : ℝ) * Real.log γ)
    simp only [pow_zero, one_mul, Real.norm_eq_abs, sq_abs] at h0 h2
    exact add_le_add h0 h2
  have hu2 : u ^ 2 ≤ R ^ 2 := by rw [← sq_abs u]; exact pow_le_pow_left₀ (abs_nonneg u) hu 2
  have hquad : 1 + ((k : ℝ) * Real.log γ) ^ 2 ≤
      (2 + 2 * R ^ 2) * (1 + (u + (k : ℝ) * Real.log γ) ^ 2) := by
    have h1 : ((k : ℝ) * Real.log γ) ^ 2 ≤ 2 * (u + (k : ℝ) * Real.log γ) ^ 2 + 2 * u ^ 2 := by
      nlinarith [sq_nonneg ((k : ℝ) * Real.log γ + 2 * u)]
    nlinarith [sq_nonneg (u + (k : ℝ) * Real.log γ)]
  have hmin_le : min 1 ((Real.log γ) ^ 2) * (1 + (k : ℝ) ^ 2) ≤
      1 + ((k : ℝ) * Real.log γ) ^ 2 := by
    rw [mul_pow, mul_add, mul_one, mul_comm ((k : ℝ) ^ 2)]
    exact add_le_add (min_le_left _ _) (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  rw [← div_eq_mul_inv, le_div_iff₀ (by positivity : (0 : ℝ) < 1 + (k : ℝ) ^ 2)]
  have hcomb : min 1 ((Real.log γ) ^ 2) * (1 + (k : ℝ) ^ 2) *
      ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖ ≤
      (2 + 2 * R ^ 2) * (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f) := by
    calc min 1 ((Real.log γ) ^ 2) * (1 + (k : ℝ) ^ 2) *
            ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖
        ≤ ((2 + 2 * R ^ 2) * (1 + (u + (k : ℝ) * Real.log γ) ^ 2)) *
            ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖ :=
          mul_le_mul_of_nonneg_right (hmin_le.trans hquad) (norm_nonneg _)
      _ = (2 + 2 * R ^ 2) * ((1 + (u + (k : ℝ) * Real.log γ) ^ 2) *
            ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖) := by ring
      _ ≤ (2 + 2 * R ^ 2) * (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
  calc ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖ * (1 + (k : ℝ) ^ 2)
      = (min 1 ((Real.log γ) ^ 2) * (1 + (k : ℝ) ^ 2) *
          ‖iteratedDeriv j f (u + (k : ℝ) * Real.log γ)‖) / min 1 ((Real.log γ) ^ 2) := by
        field_simp [hmin.ne']
    _ ≤ ((2 + 2 * R ^ 2) * (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f)) /
          min 1 ((Real.log γ) ^ 2) := div_le_div_of_nonneg_right hcomb hmin.le
    _ = (2 + 2 * R ^ 2) / min 1 ((Real.log γ) ^ 2) *
          (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f) := by ring

lemma periodizeSchwartz_smooth_and_deriv (γ : ℝ) (hγ : 1 < γ) (f : 𝓢(ℝ, ℂ)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun u ↦ ∑' k : ℤ, f (u + (k : ℝ) * Real.log γ)) ∧
      ∀ j u, iteratedDeriv j (fun v ↦ ∑' k : ℤ, f (v + (k : ℝ) * Real.log γ)) u =
        ∑' k : ℤ, iteratedDeriv j f (u + (k : ℝ) * Real.log γ) :=
  contDiff_tsum_shift f.smooth' (fun k : ℤ ↦ (k : ℝ) * Real.log γ) fun j _ hR ↦
    ⟨_, summable_inv_one_add_sq_int.mul_left _, fun k _ hu ↦
      schwartz_shift_bound γ hγ j f hR k hu⟩

/-- Monogenic periodization on `𝓢(ℝ, ℂ)`:
`(periodizeSchwartzCLM γ hγ f).logFun u = ∑' k : ℤ, f (u + k * Real.log γ)`. -/
@[nolint defsWithUnderscore]
noncomputable def periodizeSchwartzCLM (γ : ℝ) (hγ : 1 < γ) :
    𝓢(ℝ, ℂ) →L[ℂ] SmoothPosRealQuot γ hγ :=
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hmin : 0 < min 1 ((Real.log γ) ^ 2) := lt_min zero_lt_one (sq_pos_of_pos hT)
  let L : 𝓢(ℝ, ℂ) →ₗ[ℂ] SmoothPosRealQuot γ hγ :=
    { toFun := fun f ↦
        ⟨fun u ↦ ∑' k : ℤ, f (u + (k : ℝ) * Real.log γ),
          (periodizeSchwartz_smooth_and_deriv γ hγ f).1,
          fun u ↦ by
            change (∑' k : ℤ, f (u + Real.log γ + (k : ℝ) * Real.log γ)) =
              ∑' k : ℤ, f (u + (k : ℝ) * Real.log γ)
            rw [show (fun k : ℤ ↦ f (u + Real.log γ + (k : ℝ) * Real.log γ)) =
                fun k : ℤ ↦ f (u + ((k + 1 : ℤ) : ℝ) * Real.log γ) by
              ext k; push_cast; ring_nf]
            exact (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ f (u + (k : ℝ) * Real.log γ)⟩
      map_add' := fun f g ↦ by
        ext u
        have hf := Summable.of_norm_bounded (summable_inv_one_add_sq_int.mul_left _) fun k ↦ by
          simpa using schwartz_shift_bound γ hγ 0 f (abs_nonneg u) k le_rfl
        have hg := Summable.of_norm_bounded (summable_inv_one_add_sq_int.mul_left _) fun k ↦ by
          simpa using schwartz_shift_bound γ hγ 0 g (abs_nonneg u) k le_rfl
        change (∑' k : ℤ, (f (u + (k : ℝ) * Real.log γ) + g (u + (k : ℝ) * Real.log γ))) = _
        exact hf.tsum_add hg
      map_smul' := fun c f ↦ by
        ext u; change (∑' k : ℤ, c * f (u + (k : ℝ) * Real.log γ)) = _; exact tsum_mul_left }
  { toLinearMap := L
    cont := WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ ℝ ℂ)
      SmoothPosRealQuot.withSeminorms L fun j ↦ by
      set S : ℝ := ∑' k : ℤ, ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹
      have hS0 : 0 ≤ S := tsum_nonneg fun _ ↦ by positivity
      let C : ℝ := 2 * ((2 + 2 * (Real.log γ) ^ 2) / min 1 ((Real.log γ) ^ 2)) * S
      refine ⟨{(0, j), (2, j)}, ⟨C, by positivity⟩, fun f ↦ ?_⟩
      change SmoothPosRealQuot.seminorm j (L f) ≤
        C * ({(0, j), (2, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f
      refine SmoothPosRealQuot.seminorm_le_bound j (L f) (by positivity) fun u ↦ ?_
      let m : ℤ := ⌊u / Real.log γ⌋
      let u₀ : ℝ := u - (m : ℝ) * Real.log γ
      have hu₀ : |u₀| ≤ Real.log γ := by
        rw [abs_of_nonneg (by linarith [(le_div_iff₀ hT).1 (Int.floor_le (u / Real.log γ))])]
        linarith [(div_lt_iff₀ hT).1 (Int.lt_floor_add_one (u / Real.log γ))]
      have hper : iteratedDeriv j (L f).logFun u = iteratedDeriv j (L f).logFun u₀ := by
        have hp := ((L f).periodic_iteratedDeriv j).zsmul m u₀
        rw [zsmul_eq_mul, sub_add_cancel] at hp
        exact hp
      rw [hper]
      change ‖iteratedDeriv j (fun v ↦ ∑' k : ℤ, f (v + (k : ℝ) * Real.log γ)) u₀‖ ≤ _
      rw [(periodizeSchwartz_smooth_and_deriv γ hγ f).2 j u₀]
      have hbd := fun k : ℤ ↦ schwartz_shift_bound γ hγ j f hT.le k hu₀
      have hsn := (summable_inv_one_add_sq_int.mul_left _).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) hbd
      have h0 : SchwartzMap.seminorm ℂ 0 j f ≤
          ({(0, j), (2, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
        change schwartzSeminormFamily ℂ ℝ ℂ (0, j) f ≤ _
        exact Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) (by simp)) f
      have h2 : SchwartzMap.seminorm ℂ 2 j f ≤
          ({(0, j), (2, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
        change schwartzSeminormFamily ℂ ℝ ℂ (2, j) f ≤ _
        exact Seminorm.le_def.1 (Finset.le_sup (f := schwartzSeminormFamily ℂ ℝ ℂ) (by simp)) f
      calc ‖∑' k : ℤ, iteratedDeriv j f (u₀ + (k : ℝ) * Real.log γ)‖
          ≤ ∑' k : ℤ, ‖iteratedDeriv j f (u₀ + (k : ℝ) * Real.log γ)‖ :=
            norm_tsum_le_tsum_norm hsn
        _ ≤ ∑' k : ℤ, ((2 + 2 * (Real.log γ) ^ 2) / min 1 ((Real.log γ) ^ 2)) *
              (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f) *
              ((1 : ℝ) + (k : ℝ) ^ 2)⁻¹ :=
            hsn.tsum_le_tsum hbd (summable_inv_one_add_sq_int.mul_left _)
        _ = ((2 + 2 * (Real.log γ) ^ 2) / min 1 ((Real.log γ) ^ 2)) *
              (SchwartzMap.seminorm ℂ 0 j f + SchwartzMap.seminorm ℂ 2 j f) * S := tsum_mul_left
        _ ≤ C * ({(0, j), (2, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f := by
            have hconst_nn : 0 ≤ (2 + 2 * (Real.log γ) ^ 2) / min 1 ((Real.log γ) ^ 2) := by
              positivity
            dsimp only [C]
            calc _ ≤ ((2 + 2 * (Real.log γ) ^ 2) / min 1 ((Real.log γ) ^ 2)) *
                    (2 * ({(0, j), (2, j)} : Finset (ℕ × ℕ)).sup (schwartzSeminormFamily ℂ ℝ ℂ) f) *
                    S := by gcongr; linarith
              _ = _ := by ring }

@[simp]
lemma logFun_periodizeSchwartzCLM (γ : ℝ) (hγ : 1 < γ) (f : 𝓢(ℝ, ℂ)) (u : ℝ) :
    (periodizeSchwartzCLM γ hγ f).logFun u = ∑' k : ℤ, f (u + (k : ℝ) * Real.log γ) := rfl

/-- Monogenic periodization $\Phi_\gamma : \mathcal{S}_E(\mathbb{R}_{>0}) \to
\mathcal{S}(\mathbb{R}_{>0}/\gamma^{\mathbb{Z}})$. -/
@[nolint defsWithUnderscore]
noncomputable def periodizeCLM (γ : ℝ) (hγ : 1 < γ) :
    ExpSchwartzPosReal →L[ℂ] SmoothPosRealQuot γ hγ :=
  (periodizeSchwartzCLM γ hγ).comp ExpSchwartzPosReal.toSchwartzLogCLM

@[simp]
lemma logFun_periodizeCLM (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) (u : ℝ) :
    (periodizeCLM γ hγ f).logFun u = ∑' k : ℤ, f.logFun (u + (k : ℝ) * Real.log γ) := rfl

/-- Compatibility between Schwartz periodization and `ExpSchwartzPosReal` periodization. -/
theorem periodizeSchwartzCLM_toSchwartzLogCLM (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) :
    periodizeSchwartzCLM γ hγ (ExpSchwartzPosReal.toSchwartzLogCLM f) = periodizeCLM γ hγ f := rfl

/-- Dilation invariance of `periodizeCLM` under multiplication by `γ`. -/
theorem periodizeCLM_dilateCLM_gamma (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) :
    periodizeCLM γ hγ (ExpSchwartzPosReal.dilateCLM γ (zero_lt_one.trans hγ) f) =
      periodizeCLM γ hγ f := by
  ext u; simp only [logFun_periodizeCLM, ExpSchwartzPosReal.logFun_dilateCLM]
  rw [show (fun k : ℤ ↦ f.logFun (u + (k : ℝ) * Real.log γ + Real.log γ)) =
      fun k : ℤ ↦ f.logFun (u + ((k + 1 : ℤ) : ℝ) * Real.log γ) by ext k; push_cast; ring_nf]
  exact (Equiv.addRight (1 : ℤ)).tsum_eq fun k : ℤ ↦ f.logFun (u + (k : ℝ) * Real.log γ)

/-- `periodizeCLM γ hγ` vanishes on the range of `diffOpCLM γ hγ`. -/
theorem periodizeCLM_diffOpCLM (γ : ℝ) (hγ : 1 < γ) (f : ExpSchwartzPosReal) :
    periodizeCLM γ hγ (ExpSchwartzPosReal.diffOpCLM γ hγ f) = 0 := by
  rw [ExpSchwartzPosReal.diffOpCLM_apply, map_sub, periodizeCLM_dilateCLM_gamma, sub_self]

private lemma integral_Ioc_shift_log {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ) (F : ℝ → E) (j : ℤ) :
    ∫ u in Ioc (0 : ℝ) (Real.log γ), F (u + (j : ℝ) * Real.log γ) =
      ∫ v in Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ), F v := by
  have hind : (fun u ↦ Set.indicator
      (Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) F (u + (j : ℝ) * Real.log γ)) =
      Set.indicator (Ioc 0 (Real.log γ)) (fun u ↦ F (u + (j : ℝ) * Real.log γ)) := by
    ext u
    by_cases hu : u ∈ Ioc (0 : ℝ) (Real.log γ)
    · have hu' : u + (j : ℝ) * Real.log γ ∈
          Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ) := by
        simp only [mem_Ioc] at hu ⊢; constructor <;> linarith
      simp [hu, hu']
    · have hu' : u + (j : ℝ) * Real.log γ ∉
          Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ) := by
        simp only [mem_Ioc, not_and, not_le] at hu ⊢; intro hlt; linarith [hu (by linarith)]
      simp [hu, hu']
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc, ← hind]
  exact integral_add_right_eq_self (μ := (volume : Measure ℝ)) _ ((j : ℝ) * Real.log γ)

/-- **Mellin–Fourier intertwining**:
`fourierCoeffCLM γ hγ m (periodizeCLM γ hγ f) = (log γ)⁻¹ * mellin f (-2π i m / log γ)`. -/
theorem fourierCoeffCLM_periodizeCLM (γ : ℝ) (hγ : 1 < γ) (m : ℤ) (f : ExpSchwartzPosReal) :
    SmoothPosRealQuot.fourierCoeffCLM γ hγ m (periodizeCLM γ hγ f) =
      ((Real.log γ : ℂ)⁻¹) *
        f.mellin (-2 * Real.pi * Complex.I * (m : ℂ) / (Real.log γ : ℂ)) := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  have hTC : (Real.log γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hT.ne'
  rw [SmoothPosRealQuot.fourierCoeffCLM_apply, fourierCoeffOn_eq_integral, sub_zero,
    Complex.real_smul, one_div, Complex.ofReal_inv, ExpSchwartzPosReal.mellin_def]
  congr 1
  set s : ℂ := -2 * Real.pi * Complex.I * (m : ℂ) / (Real.log γ : ℂ)
  let h : ℝ → ℂ := fun v ↦ f.logFun v * Complex.exp (s * (v : ℂ))
  let G : ℤ → ℝ → ℂ := fun j u ↦ h (u + (j : ℝ) * Real.log γ)
  have hcongr : ∫ u in (0 : ℝ)..Real.log γ,
      fourier (T := Real.log γ) (-m) (u : AddCircle (Real.log γ)) •
        (periodizeCLM γ hγ f).logFun u =
      ∫ u in Ioc (0 : ℝ) (Real.log γ), ∑' j : ℤ, G j u := by
    rw [intervalIntegral.integral_of_le hT.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    rw [logFun_periodizeCLM, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun j ↦ ?_
    dsimp only [G, h]; rw [fourier_coe_apply, mul_comm]; congr 1
    have hper : Complex.exp (s * (((j : ℝ) * Real.log γ : ℝ) : ℂ)) = 1 := by
      rw [show s * (((j : ℝ) * Real.log γ : ℝ) : ℂ) =
        ((-m * j : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
        dsimp only [s]; push_cast; field_simp [hTC]]
      exact Complex.exp_int_mul_two_pi_mul_I (-m * j)
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, hper, mul_one]
    congr 1; dsimp only [s]; push_cast; ring
  rw [hcongr]
  have hcont_h : Continuous h :=
    (f.smooth 0).continuous.mul
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal))
  have hG_int : ∀ j : ℤ, IntegrableOn (G j) (Ioc 0 (Real.log γ)) volume := fun j ↦
    (hcont_h.comp (continuous_id.add continuous_const)).integrableOn_Icc.mono_set
      Ioc_subset_Icc_self
  have hdisj : Pairwise fun i j : ℤ ↦
      Disjoint (Ioc ((i : ℝ) * Real.log γ) (((i : ℝ) + 1) * Real.log γ))
        (Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) := fun i j hij ↦ by
    dsimp only
    rw [Set.disjoint_left]; intro v hvi hvj; simp only [mem_Ioc] at hvi hvj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · have : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hlt
      nlinarith
    · have : (j : ℝ) + 1 ≤ (i : ℝ) := by exact_mod_cast Int.add_one_le_iff.2 hgt
      nlinarith
  have hunion : (⋃ j : ℤ, Ioc ((j : ℝ) * Real.log γ) (((j : ℝ) + 1) * Real.log γ)) = Set.univ := by
    ext v; simp only [mem_iUnion, mem_Ioc, mem_univ, iff_true]
    let j : ℤ := ⌈v / Real.log γ⌉ - 1
    refine ⟨j, (lt_div_iff₀ hT).1 ?_, (div_le_iff₀ hT).1 ?_⟩
    · dsimp only [j]; push_cast; linarith [Int.ceil_lt_add_one (v / Real.log γ)]
    · dsimp only [j]; push_cast; linarith [Int.le_ceil (v / Real.log γ)]
  have hsum_norm : Summable fun j : ℤ ↦ ∫ u in Ioc (0 : ℝ) (Real.log γ), ‖G j u‖ :=
    (hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
      (ExpSchwartzPosReal.integrable_logFun_mul_exp f s).norm.integrableOn).summable.congr
      fun j ↦ (integral_Ioc_shift_log γ (fun v ↦ ‖h v‖) j).symm
  rw [(integral_tsum_of_summable_integral_norm hG_int hsum_norm).symm,
    tsum_congr fun j ↦ integral_Ioc_shift_log γ h j]
  have hhas := hasSum_integral_iUnion (fun _ ↦ measurableSet_Ioc) hdisj
    (ExpSchwartzPosReal.integrable_logFun_mul_exp f s).integrableOn
  rw [hunion, setIntegral_univ] at hhas; exact hhas.tsum_eq

private lemma summable_exp_neg_nat {L : ℝ} (hL : 0 < L) :
    Summable fun n : ℕ ↦ Real.exp (-(n : ℝ) * L) := by
  have hr : ‖Real.exp (-L)‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_lt_one_iff]; linarith
  exact (summable_geometric_of_norm_lt_one hr).congr fun n ↦ by
    rw [← Real.exp_nat_mul]; congr 1; ring

private lemma tsum_int_split_nat {f : ℤ → ℂ} (hf : Summable f) :
    (∑' k : ℤ, f k) = (∑' n : ℕ, f (n : ℤ)) + ∑' n : ℕ, f (-((n + 1 : ℕ) : ℤ)) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim (fun n : ℕ ↦ (n : ℤ)) (fun n : ℕ ↦ -((n + 1 : ℕ) : ℤ))
      invFun := fun k ↦ if 0 ≤ k then Sum.inl k.toNat else Sum.inr (-k - 1).toNat
      left_inv := fun s ↦ by rcases s with n | n <;> simp; omega
      right_inv := fun k ↦ by by_cases hk : 0 ≤ k <;> simp [hk]; omega }
  rw [(e.tsum_eq f).symm]
  have hfe : Summable (f ∘ e) := e.summable_iff.2 hf
  simpa [e] using (hfe.comp_injective Sum.inl_injective).tsum_sum
    (hfe.comp_injective Sum.inr_injective)

private lemma exp_tail_sum_bound (f : ExpSchwartzPosReal) {T : ℝ} (hT : 0 < T) (j N : ℕ) (u : ℝ)
    (a : ℕ → ℝ) (ha : ∀ n : ℕ, |u| + (n : ℝ) * T ≤ |a n|) :
    Real.exp ((N : ℝ) * |u|) * ‖∑' n : ℕ, iteratedDeriv j f.logFun (a n)‖ ≤
      ExpSchwartzPosReal.seminorm j (N + 1) f * ∑' n : ℕ, Real.exp (-(n : ℝ) * T) := by
  have hbd : ∀ n : ℕ, ‖iteratedDeriv j f.logFun (a n)‖ ≤
      (ExpSchwartzPosReal.seminorm j (N + 1) f * Real.exp (-((N : ℝ) * |u|))) *
        Real.exp (-(n : ℝ) * T) := fun n ↦ by
    have h1 := ExpSchwartzPosReal.le_seminorm j (N + 1) f (a n)
    have hexp : Real.exp (-(((N + 1 : ℕ) : ℝ) * |a n|)) ≤
        Real.exp (-((N : ℝ) * |u|)) * Real.exp (-(n : ℝ) * T) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have hna := ha n; push_cast
      nlinarith [abs_nonneg u, mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hT.le,
        Nat.cast_nonneg (α := ℝ) N]
    calc ‖iteratedDeriv j f.logFun (a n)‖
        = (Real.exp (((N + 1 : ℕ) : ℝ) * |a n|) * ‖iteratedDeriv j f.logFun (a n)‖) *
            Real.exp (-(((N + 1 : ℕ) : ℝ) * |a n|)) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ ExpSchwartzPosReal.seminorm j (N + 1) f *
            (Real.exp (-((N : ℝ) * |u|)) * Real.exp (-(n : ℝ) * T)) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (apply_nonneg _ _)
      _ = _ := by ring
  have hsn := ((summable_exp_neg_nat hT).mul_left _).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbd
  have hle := (norm_tsum_le_tsum_norm hsn).trans
    (hsn.tsum_le_tsum hbd ((summable_exp_neg_nat hT).mul_left _))
  rw [tsum_mul_left] at hle
  calc Real.exp ((N : ℝ) * |u|) * ‖∑' n : ℕ, iteratedDeriv j f.logFun (a n)‖
      ≤ Real.exp ((N : ℝ) * |u|) *
          ((ExpSchwartzPosReal.seminorm j (N + 1) f * Real.exp (-((N : ℝ) * |u|))) *
            ∑' n : ℕ, Real.exp (-(n : ℝ) * T)) := by gcongr
    _ = ExpSchwartzPosReal.seminorm j (N + 1) f * ∑' n : ℕ, Real.exp (-(n : ℝ) * T) := by
        rw [show Real.exp ((N : ℝ) * |u|) *
            ((ExpSchwartzPosReal.seminorm j (N + 1) f * Real.exp (-((N : ℝ) * |u|))) *
              ∑' n : ℕ, Real.exp (-(n : ℝ) * T)) =
            (Real.exp ((N : ℝ) * |u|) * Real.exp (-((N : ℝ) * |u|))) *
              (ExpSchwartzPosReal.seminorm j (N + 1) f * ∑' n : ℕ, Real.exp (-(n : ℝ) * T)) by
            ring, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]

/-- Exact kernel characterization for monogenic periodization:
`ker (periodizeCLM γ hγ) = range (diffOpCLM γ hγ)`. -/
theorem ker_periodizeCLM_eq_range_diffOpCLM (γ : ℝ) (hγ : 1 < γ) :
    LinearMap.ker (periodizeCLM γ hγ).toLinearMap =
      LinearMap.range (ExpSchwartzPosReal.diffOpCLM γ hγ).toLinearMap := by
  have hT : 0 < Real.log γ := Real.log_pos hγ
  ext f; simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, LinearMap.mem_range]
  refine ⟨fun hf ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ periodizeCLM_diffOpCLM γ hγ g⟩
  have hsum_pos : ∀ (j : ℕ) (R : ℝ), 0 ≤ R →
      ∃ b : ℕ → ℝ, Summable b ∧ ∀ (n : ℕ) (u : ℝ), |u| ≤ R →
        ‖iteratedDeriv j f.logFun (u + (n : ℝ) * Real.log γ)‖ ≤ b n := fun j R hR ↦ by
    refine ⟨fun n ↦ (ExpSchwartzPosReal.seminorm j 1 f * Real.exp R) *
        Real.exp (-(n : ℝ) * Real.log γ), (summable_exp_neg_nat hT).mul_left _, fun n u hu ↦ ?_⟩
    have h1 : Real.exp |u + (n : ℝ) * Real.log γ| *
        ‖iteratedDeriv j f.logFun (u + (n : ℝ) * Real.log γ)‖ ≤
        ExpSchwartzPosReal.seminorm j 1 f := by
      simpa using ExpSchwartzPosReal.le_seminorm j 1 f (u + (n : ℝ) * Real.log γ)
    have htri : (n : ℝ) * Real.log γ - R ≤ |u + (n : ℝ) * Real.log γ| := by
      have h2 := abs_sub_abs_le_abs_sub ((n : ℝ) * Real.log γ) (-u)
      rw [abs_of_nonneg (by positivity : 0 ≤ (n : ℝ) * Real.log γ), abs_neg, sub_neg_eq_add,
        add_comm] at h2; linarith
    have hexp : Real.exp (-|u + (n : ℝ) * Real.log γ|) ≤
        Real.exp R * Real.exp (-(n : ℝ) * Real.log γ) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    calc ‖iteratedDeriv j f.logFun (u + (n : ℝ) * Real.log γ)‖
        = (Real.exp |u + (n : ℝ) * Real.log γ| *
            ‖iteratedDeriv j f.logFun (u + (n : ℝ) * Real.log γ)‖) *
            Real.exp (-|u + (n : ℝ) * Real.log γ|) := by
          rw [mul_right_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ ExpSchwartzPosReal.seminorm j 1 f * (Real.exp R * Real.exp (-(n : ℝ) * Real.log γ)) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le (apply_nonneg _ _)
      _ = _ := by ring
  obtain ⟨hgsmooth, hgiter⟩ := contDiff_tsum_shift f.smooth'
    (fun n : ℕ ↦ (n : ℝ) * Real.log γ) hsum_pos
  have hper_deriv_zero : ∀ j u, ∑' k : ℤ, iteratedDeriv j f.logFun (u + (k : ℝ) * Real.log γ) = 0 :=
    fun j u ↦ by
      have h1 := (periodizeSchwartz_smooth_and_deriv γ hγ
        (ExpSchwartzPosReal.toSchwartzLogCLM f)).2 j u
      have h0 : (periodizeCLM γ hγ f).logFun = 0 := congrArg SmoothPosRealQuot.logFun hf
      have h2 : (fun v ↦ ∑' k : ℤ, (ExpSchwartzPosReal.toSchwartzLogCLM f)
          (v + (k : ℝ) * Real.log γ)) = (periodizeCLM γ hγ f).logFun := by
        ext v; simp [logFun_periodizeCLM]
      rw [h2, h0] at h1
      have hz : iteratedDeriv j (0 : ℝ → ℂ) u = 0 := by cases j <;> simp
      rw [hz] at h1
      rw [show (⇑(ExpSchwartzPosReal.toSchwartzLogCLM f) : ℝ → ℂ) = f.logFun from
        funext (ExpSchwartzPosReal.toSchwartzLogCLM_apply f)] at h1
      exact h1.symm
  let g : ExpSchwartzPosReal :=
    { logFun := fun u ↦ ∑' n : ℕ, f.logFun (u + (n : ℝ) * Real.log γ)
      smooth' := hgsmooth
      decay' := fun j N ↦ ⟨ExpSchwartzPosReal.seminorm j (N + 1) f *
          ∑' n : ℕ, Real.exp (-(n : ℝ) * Real.log γ), fun u ↦ by
        rw [hgiter j u]
        by_cases hu : 0 ≤ u
        · exact exp_tail_sum_bound f hT j N u (fun n ↦ u + (n : ℝ) * Real.log γ) fun n ↦ by
            rw [abs_of_nonneg (by positivity : 0 ≤ u + (n : ℝ) * Real.log γ), abs_of_nonneg hu]
        · push Not at hu
          have hsumZ : Summable fun k : ℤ ↦ iteratedDeriv j f.logFun (u + (k : ℝ) * Real.log γ) :=
            Summable.of_norm_bounded (summable_inv_one_add_sq_int.mul_left _) fun k ↦
              schwartz_shift_bound γ hγ j (ExpSchwartzPosReal.toSchwartzLogCLM f)
                (abs_nonneg u) k le_rfl
          have hsp := tsum_int_split_nat hsumZ
          rw [hper_deriv_zero j u] at hsp
          have hneg : (∑' n : ℕ, iteratedDeriv j f.logFun (u + (n : ℝ) * Real.log γ)) =
              -(∑' n : ℕ, iteratedDeriv j f.logFun (u - ((n + 1 : ℕ) : ℝ) * Real.log γ)) := by
            simp only [Int.cast_natCast, Int.cast_neg, neg_mul, ← sub_eq_add_neg] at hsp
            exact eq_neg_of_add_eq_zero_left hsp.symm
          rw [hneg, norm_neg]
          exact exp_tail_sum_bound f hT j N u
            (fun n ↦ u - ((n + 1 : ℕ) : ℝ) * Real.log γ) fun n ↦ by
            have hlt : u - ((n + 1 : ℕ) : ℝ) * Real.log γ < 0 := by
              have : 0 ≤ ((n + 1 : ℕ) : ℝ) * Real.log γ := by positivity
              linarith
            rw [abs_of_neg hlt, abs_of_neg hu]
            have : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
            nlinarith [hT]⟩ }
  refine ⟨g, ?_⟩
  ext u; rw [ExpSchwartzPosReal.logFun_diffOpCLM]
  obtain ⟨b, hb, hle⟩ := hsum_pos 0 |u| (abs_nonneg u)
  have hsu : Summable fun n : ℕ ↦ f.logFun (u + (n : ℝ) * Real.log γ) :=
    Summable.of_norm_bounded hb fun n ↦ by simpa using hle n u le_rfl
  have hshift_eq : (∑' n : ℕ, f.logFun (u + Real.log γ + (n : ℝ) * Real.log γ)) =
      ∑' n : ℕ, f.logFun (u + ((n + 1 : ℕ) : ℝ) * Real.log γ) :=
    tsum_congr fun n ↦ by congr 1; push_cast; ring
  change (∑' n : ℕ, f.logFun (u + (n : ℝ) * Real.log γ)) -
      (∑' n : ℕ, f.logFun (u + Real.log γ + (n : ℝ) * Real.log γ)) = f.logFun u
  rw [hshift_eq, hsu.tsum_eq_zero_add]; simp

end Periodization

end PeriodicSchauder.Sec4_2_2
