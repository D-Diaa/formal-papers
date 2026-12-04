/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Matrix.TransientGrowth.Basic
public import PaperLib.Analysis.Matrix.TransientGrowth.Pseudospectrum

import PaperLib.Analysis.Matrix.TransientGrowth.SpijkerBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# The General Continuous-Time Kreiss Matrix Theorem

For finite-dimensional square complex matrices `A : Matrix ι ι ℂ`, this module proves the full
$N \times N$ continuous-time **Kreiss Matrix Theorem**:

- `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz`: for every Hurwitz-stable
  matrix `A` and `t ≥ 0`, `‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`.
- `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`: extension to arbitrary matrices `A`
  with bounded Kreiss ratio (`BddAbove`).
- `Matrix.sSup_l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`: global supremum upper bound
  `sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) ≤ Real.exp 1 * |ι| * A.kreissConst`.
- `Matrix.exists_one_lt_l2_opNorm_exp_of_one_lt_kreissConst`: strict transient amplification
  criterion `1 < A.kreissConst → ∃ t > 0, 1 < ‖exp ((t : ℂ) • A)‖`.

## Main declarations

- `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz`,
  `Matrix.l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`,
  `Matrix.sSup_l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst`,
  `Matrix.exists_one_lt_l2_opNorm_exp_of_one_lt_kreissConst`.
-/

public section

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped FourierTransform InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma l2_opNorm_le_of_forall_norm_inner_le (M : Matrix ι ι ℂ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ u v : EuclideanSpace ℂ ι, ‖u‖ = 1 → ‖v‖ = 1 → ‖⟪u, M.toEuclideanLin v⟫_ℂ‖ ≤ C) :
    ‖M‖ ≤ C := by
  rw [← l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun v ↦ ?_
  change ‖M.toEuclideanLin v‖ ≤ C * ‖v‖
  set w := M.toEuclideanLin v
  rcases eq_or_ne v 0 with rfl | hv0
  · simp [w]
  rcases eq_or_ne w 0 with hw0 | hw0
  · rw [hw0, norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  let v₁ : EuclideanSpace ℂ ι := (‖v‖ : ℂ)⁻¹ • v
  let u₁ : EuclideanSpace ℂ ι := (‖w‖ : ℂ)⁻¹ • w
  have hv₁ : ‖v₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hu₁ : ‖u₁‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
      inv_mul_cancel₀ hw_pos.ne']
  have hin : ⟪u₁, M.toEuclideanLin v₁⟫_ℂ = ((‖w‖ / ‖v‖ : ℝ) : ℂ) := by
    change ⟪(‖w‖ : ℂ)⁻¹ • w, M.toEuclideanLin ((‖v‖ : ℂ)⁻¹ • v)⟫_ℂ = _
    rw [map_smul, inner_smul_left, inner_smul_right, map_inv₀, Complex.conj_ofReal,
      show M.toEuclideanLin v = w from rfl, inner_self_eq_norm_sq_to_K]
    apply Complex.ext <;> simp [sq]; field_simp [hw_pos.ne', hv_pos.ne']
  have hbd := h u₁ v₁ hu₁ hv₁
  rw [hin, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hw_pos.le hv_pos.le)] at hbd
  exact (div_le_iff₀ hv_pos).mp hbd

private lemma exp_neg_mul_quadratic_bound {σ s : ℝ} (hσ : 0 < σ) (hs : 0 ≤ s) :
    (σ * s / 2) ^ 2 * Real.exp (-σ * s) ≤ 1 := by
  have h1 : σ * s / 2 ≤ Real.exp (σ * s / 2) := by
    linarith [Real.add_one_le_exp (σ * s / 2)]
  have hsq : (σ * s / 2) ^ 2 ≤ Real.exp (σ * s) := by
    have h2 : (σ * s / 2) ^ 2 ≤ (Real.exp (σ * s / 2)) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rwa [← Real.exp_nat_mul, show (2 : ℕ) * (σ * s / 2) = σ * s by push_cast; ring] at h2
  rw [show -σ * s = -(σ * s) by ring, Real.exp_neg, ← div_eq_mul_inv]
  exact (div_le_one (Real.exp_pos _)).mpr hsq

private lemma tendsto_linear_mul_exp_neg_atTop {σ a b : ℝ} (hσ : 0 < σ) :
    Tendsto (fun s : ℝ ↦ (s * a + b) * Real.exp (-σ * s)) atTop (𝓝 0) := by
  have hbound : ∀ᶠ s : ℝ in atTop,
      ‖(s * a + b) * Real.exp (-σ * s)‖ ≤
        (4 * |a| / σ ^ 2) * s⁻¹ + (4 * |b| / σ ^ 2) * s⁻¹ ^ 2 := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs
    have hq := exp_neg_mul_quadratic_bound hσ hs_pos.le
    have hexp_le : Real.exp (-σ * s) ≤ 4 / (σ ^ 2 * s ^ 2) := by
      have hpos : 0 < (σ * s / 2) ^ 2 := by positivity
      have h1 := (le_div_iff₀' hpos).mpr hq
      refine h1.trans_eq ?_
      field_simp [hσ.ne', hs_pos.ne']
      norm_num
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc |s * a + b| * Real.exp (-σ * s)
      _ ≤ (s * |a| + |b|) * Real.exp (-σ * s) := by
          gcongr
          calc |s * a + b| ≤ |s * a| + |b| := abs_add_le _ _
            _ = s * |a| + |b| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ (s * |a| + |b|) * (4 / (σ ^ 2 * s ^ 2)) := by gcongr
      _ = (4 * |a| / σ ^ 2) * s⁻¹ + (4 * |b| / σ ^ 2) * s⁻¹ ^ 2 := by
          field_simp [hσ.ne', hs_pos.ne']
  have hlim : Tendsto (fun s : ℝ ↦ (4 * |a| / σ ^ 2) * s⁻¹ + (4 * |b| / σ ^ 2) * s⁻¹ ^ 2)
      atTop (𝓝 0) := by
    have hinv : Tendsto (fun s : ℝ ↦ s⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
    simpa only [mul_zero, zero_pow two_ne_zero, add_zero] using
      (tendsto_const_nhds.mul hinv).add (tendsto_const_nhds.mul (hinv.pow 2))
  exact tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ norm_nonneg _) hbound)

private lemma integrableOn_Ioi_mul_exp_neg {σ : ℝ} (hσ : 0 < σ) :
    IntegrableOn (fun s : ℝ ↦ s * Real.exp (-σ * s)) (Set.Ioi 0) volume := by
  let H : ℝ → ℝ := fun s ↦ -(s / σ + 1 / σ ^ 2) * Real.exp (-σ * s)
  have hH_deriv : ∀ s : ℝ, HasDerivAt H (s * Real.exp (-σ * s)) s := fun s ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ -(x / σ + 1 / σ ^ 2)) (-(1 / σ)) s := by
      have hlin := ((hasDerivAt_id s).div_const σ).add_const (1 / σ ^ 2)
      exact hlin.neg.congr_deriv (by simp)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-σ * x)) (-σ * Real.exp (-σ * s)) s := by
      have hd := (hasDerivAt_id s).const_mul (-σ)
      simpa [mul_comm (-σ)] using hd.exp
    refine (h1.mul h2).congr_deriv ?_
    field_simp [hσ.ne']
    ring
  have hfi : ∀ b : ℝ, IntegrableOn (fun s : ℝ ↦ s * Real.exp (-σ * s)) (Set.Ioc 0 b) volume :=
    fun b ↦ ((continuous_id.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
      (isCompact_Icc (a := 0) (b := b))).mono_set Set.Ioc_subset_Icc_self
  refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (1 / σ ^ 2) 0 hfi tendsto_id ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with b hb
  have hcongr : ∫ s in (0 : ℝ)..b, ‖s * Real.exp (-σ * s)‖ =
      ∫ s in (0 : ℝ)..b, s * Real.exp (-σ * s) := by
    rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg hs.1.le (Real.exp_pos _).le)]
  have hftc : ∫ s in (0 : ℝ)..b, s * Real.exp (-σ * s) = H b - H 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hH_deriv s)
      ((continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).intervalIntegrable 0 b)
  rw [hcongr, hftc]
  have hHb : H b ≤ 0 := by
    dsimp only [H]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (Real.exp_pos _).le
  have hH0 : H 0 = -(1 / σ ^ 2) := by
    simp [H]
  linarith [hHb, hH0]

private lemma continuous_resolvent_sq_vertical (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι) {σ : ℝ} (hσ : 0 < σ) :
    Continuous fun w : ℝ ↦
      ⟪u, (((((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) •
        (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2)).toEuclideanLin v⟫_ℂ := by
  let path : ℝ → ℂ := fun w ↦ (σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
  have hpath_cont : Continuous path :=
    continuous_const.add ((Complex.continuous_ofReal.comp
      (continuous_const.mul continuous_id)).mul continuous_const)
  have hpath_nz : ∀ w : ℝ, (path w • (1 : Matrix ι ι ℂ) - A).det ≠ 0 := fun w h0 ↦ by
    have hmem : path w ∈ spectrum ℂ A := by
      rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero, not_not]
      exact h0
    have hlt := hspec (path w) hmem
    have hre : (path w).re = σ := by simp [path]
    linarith
  have hR_cont : Continuous fun w : ℝ ↦ (path w • (1 : Matrix ι ι ℂ) - A)⁻¹ := by
    have heq : (fun w : ℝ ↦ (path w • (1 : Matrix ι ι ℂ) - A)⁻¹) =
        fun w : ℝ ↦ ((path w • (1 : Matrix ι ι ℂ) - A).det)⁻¹ •
          (path w • (1 : Matrix ι ι ℂ) - A).adjugate := by
      ext w i j
      simp [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [heq]
    have hmat_cont : Continuous fun w : ℝ ↦ path w • (1 : Matrix ι ι ℂ) - A :=
      (hpath_cont.smul continuous_const).sub continuous_const
    exact (hmat_cont.matrix_det.inv₀ hpath_nz).smul hmat_cont.matrix_adjugate
  have hRsq_cont : Continuous fun w : ℝ ↦ ((path w • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2 :=
    hR_cont.pow 2
  have hclm : Continuous fun w : ℝ ↦
      (toEuclideanCLM (𝕜 := ℂ) (((path w • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2)) v :=
    ((Matrix.continuous_toEuclideanCLM (ι := ι) (𝕜 := ℂ)).comp hRsq_cont).clm_apply
      continuous_const
  exact continuous_const.inner hclm

private lemma hasDerivAt_toEuclideanCLM_exp (A : Matrix ι ι ℂ) (s : ℝ) :
    HasDerivAt (fun x : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))
      (toEuclideanCLM (𝕜 := ℂ) A * toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))) s := by
  let +nondep : NormedAlgebra ℚ (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    .restrictScalars ℚ ℂ _
  have hfn : (fun x : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A))) =
      fun x : ℝ ↦ exp ((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) A) := by
    funext x
    rw [toEuclideanCLM_exp_rclike, map_smul]
  rw [hfn]
  have hdf := ((hasDerivAt_exp_smul_const' (𝕂 := ℂ) (toEuclideanCLM (𝕜 := ℂ) A)
    (s : ℂ)).hasFDerivAt).restrictScalars ℝ
  have hreal : HasDerivAt (fun x : ℝ ↦ (x : ℂ)) (1 : ℂ) s :=
    Complex.ofRealCLM.hasDerivAt (x := s)
  have hc := hdf.comp_hasDerivAt s hreal
  refine hc.congr_deriv ?_
  change ContinuousLinearMap.toSpanSingleton ℂ _ 1 = _
  rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul, toEuclideanCLM_exp_rclike, map_smul]

private lemma hasDerivAt_resolvent_antideriv (A : Matrix ι ι ℂ)
    {z : ℂ} (hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A)) (s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        -((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
          (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
          (Complex.exp (-((x : ℂ) * z)) • toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A))))
      ((s : ℂ) • (Complex.exp (-((s : ℂ) * z)) •
        toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)))) s := by
  let T : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := toEuclideanCLM (𝕜 := ℂ) A
  let R : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹
  let B : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι := z • 1 - T
  have hRB : R * B = 1 := by
    have hB_eq : B = toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A) := by
      simp [B, T, map_sub, map_smul, map_one]
    rw [hB_eq, ← map_mul, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit),
      map_one]
  let E : ℝ → (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
    fun x ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A))
  have hE_deriv : HasDerivAt E (T * E s) s := hasDerivAt_toEuclideanCLM_exp A s
  have hP_deriv : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((x : ℂ) * z)) • E x)
      (Complex.exp (-((s : ℂ) * z)) • (-B * E s)) s := by
    have hc : HasDerivAt (fun x : ℝ ↦ Complex.exp (-((x : ℂ) * z)))
        (-z * Complex.exp (-((s : ℂ) * z))) s := by
      have hd1 : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) * z)) (-z) s := by
        have hf_eq : (fun x : ℝ ↦ -((x : ℂ) * z)) = fun x : ℝ ↦ (-z) * (x : ℂ) :=
          funext fun x ↦ by ring
        rw [hf_eq]
        exact ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (-z)).congr_deriv (mul_one _)
      exact ((Complex.hasDerivAt_exp _).comp s hd1).congr_deriv (by ring)
    refine (hc.smul hE_deriv).congr_deriv ?_
    refine ContinuousLinearMap.ext fun x ↦ ?_
    simp only [B, add_apply, smul_apply, mul_apply_eq_comp, neg_apply, sub_apply,
      one_apply_eq_self]
    rw [neg_sub, smul_sub, smul_smul, sub_eq_add_neg, ← neg_smul,
      show -z * Complex.exp (-((s : ℂ) * z)) = -(Complex.exp (-((s : ℂ) * z)) * z) by ring]
  have hlin : HasDerivAt (fun x : ℝ ↦ -((x : ℂ) • R + R ^ 2)) (-R) s := by
    have hf_eq : (fun x : ℝ ↦ -((x : ℂ) • R + R ^ 2)) = fun x : ℝ ↦ (x : ℂ) • (-R) - R ^ 2 :=
      funext fun x ↦ by rw [smul_neg, sub_eq_add_neg, neg_add]
    rw [hf_eq]
    have hs := ((Complex.ofRealCLM.hasDerivAt (x := s)).smul_const (-R)).sub_const (R ^ 2)
    exact hs.congr_deriv (one_smul ℂ (-R))
  refine (hlin.mul hP_deriv).congr_deriv ?_
  have hRB_sq : R ^ 2 * B = R := by rw [pow_two, mul_assoc, hRB, mul_one]
  refine ContinuousLinearMap.ext fun x ↦ ?_
  have hRBy : R (B (E s x)) = E s x := by
    change (R * B) (E s x) = E s x
    rw [hRB, one_apply_eq_self]
  have hR2By : (R ^ 2) (B (E s x)) = R (E s x) := by
    change (R ^ 2 * B) (E s x) = R (E s x)
    rw [hRB_sq]
  simp only [add_apply, mul_apply_eq_comp, neg_apply, smul_apply, map_neg, map_smul,
    neg_neg, hRBy, hR2By, smul_add, smul_neg]
  rw [smul_comm (Complex.exp _) (s : ℂ) (E s x)]
  abel

private lemma hasDerivAt_resolvent_antideriv_inner (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι)
    {z : ℂ} (hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A)) (s : ℝ) :
    HasDerivAt
      (fun x : ℝ ↦
        ⟪u, ((-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
          (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
          (Complex.exp (-((x : ℂ) * z)) •
            toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))) v)⟫_ℂ)
      (Complex.exp (-((s : ℂ) * z)) *
        ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)) s := by
  let Φ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] ℂ :=
    ((innerSL ℂ u).restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v).restrictScalars ℝ)
  have hΦ (M : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) : Φ M = ⟪u, M v⟫_ℂ := rfl
  have h1 := Φ.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_resolvent_antideriv A hunit s)
  have h1' : HasDerivAt (fun x : ℝ ↦ Φ
      (-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
        (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
        (Complex.exp (-((x : ℂ) * z)) •
          toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))))
      (Φ ((s : ℂ) • (Complex.exp (-((s : ℂ) * z)) •
        toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))))) s := h1
  simp_rw [hΦ] at h1'
  refine h1'.congr_deriv ?_
  rw [smul_apply, smul_apply, inner_smul_right, inner_smul_right, toEuclideanCLM_apply]
  ring

private lemma tendsto_resolvent_antideriv (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι)
    {M₀ : ℝ} (hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀)
    {z : ℂ} (hzre : 0 < z.re) :
    Tendsto (fun s : ℝ ↦
        ⟪u, ((-((s : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
          (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
          (Complex.exp (-((s : ℂ) * z)) •
            toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)))) v)⟫_ℂ)
      atTop (𝓝 0) := by
  let R : EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι :=
    toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹
  let Φ : (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) →L[ℝ] ℂ :=
    ((innerSL ℂ u).restrictScalars ℝ).comp
      ((ContinuousLinearMap.apply ℂ (EuclideanSpace ℂ ι) v).restrictScalars ℝ)
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 le_rfl)
  have hlim : Tendsto (fun s : ℝ ↦
      (s * (‖Φ‖ * ‖R‖ * M₀) + ‖Φ‖ * ‖R ^ 2‖ * M₀) * Real.exp (-z.re * s)) atTop (𝓝 0) :=
    tendsto_linear_mul_exp_neg_atTop hzre
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (.of_forall fun _ ↦ norm_nonneg _) ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
  let G := -((s : ℂ) • R + R ^ 2) *
    (Complex.exp (-((s : ℂ) * z)) • toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)))
  calc ‖⟪u, G v⟫_ℂ‖
    _ = ‖Φ G‖ := rfl
    _ ≤ ‖Φ‖ * ‖G‖ := Φ.le_opNorm _
    _ ≤ ‖Φ‖ * (‖-((s : ℂ) • R + R ^ 2)‖ *
        ‖Complex.exp (-((s : ℂ) * z)) • toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))‖) := by
        gcongr
        exact ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖Φ‖ * ((s * ‖R‖ + ‖R ^ 2‖) * (Real.exp (-z.re * s) * M₀)) := by
        gcongr
        · rw [norm_neg]
          refine (norm_add_le _ _).trans ?_
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs]
        · rw [norm_smul, Complex.norm_exp,
            show (-((s : ℂ) * z)).re = -z.re * s by simp [mul_comm]]
          gcongr
          rw [l2_opNorm_toEuclideanCLM]
          exact hM₀ s hs
    _ = (s * (‖Φ‖ * ‖R‖ * M₀) + ‖Φ‖ * ‖R ^ 2‖ * M₀) * Real.exp (-z.re * s) := by ring

private lemma integrableOn_resolvent_laplace (A : Matrix ι ι ℂ) (u v : EuclideanSpace ℂ ι)
    {M₀ : ℝ} (hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀)
    {z : ℂ} (hzre : 0 < z.re) :
    IntegrableOn
      (fun s : ℝ ↦ Complex.exp (-((s : ℂ) * z)) *
        ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)) (Set.Ioi 0) volume := by
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 le_rfl)
  let C : ℝ := ‖u‖ * M₀ * ‖v‖
  have hdom : IntegrableOn (fun s : ℝ ↦ C * (s * Real.exp (-z.re * s))) (Set.Ioi 0) volume :=
    (integrableOn_Ioi_mul_exp_neg hzre).const_mul C
  have hE_cont : Continuous fun s : ℝ ↦ toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A)) :=
    continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_toEuclideanCLM_exp A s).continuousAt
  refine hdom.mono' ?_ ?_
  · refine Continuous.aestronglyMeasurable ?_
    have h1 : Continuous fun s : ℝ ↦ Complex.exp (-((s : ℂ) * z)) :=
      Complex.continuous_exp.comp (continuous_neg.comp
        (Complex.continuous_ofReal.mul continuous_const))
    have h2 : Continuous fun s : ℝ ↦ (exp ((s : ℂ) • A)).toEuclideanLin v := by
      simpa only [toEuclideanCLM_apply] using hE_cont.clm_apply continuous_const
    exact h1.mul (Complex.continuous_ofReal.mul (continuous_const.inner h2))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (-((s : ℂ) * z)).re = -z.re * s by simp [mul_comm], Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    have hin_le : ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ ≤ C := by
      calc ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
        _ ≤ ‖u‖ * ‖(exp ((s : ℂ) • A)).toEuclideanLin v‖ := norm_inner_le_norm _ _
        _ ≤ ‖u‖ * (‖exp ((s : ℂ) • A)‖ * ‖v‖) := by
            gcongr
            simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
              (toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))).le_opNorm v
        _ ≤ ‖u‖ * (M₀ * ‖v‖) := by gcongr; exact hM₀ s hs.le
        _ = C := by ring
    calc Real.exp (-z.re * s) * (s * ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖)
      _ ≤ Real.exp (-z.re * s) * (s * C) := by gcongr
      _ = C * (s * Real.exp (-z.re * s)) := by ring

private lemma laplace_resolvent_sq_eq (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) (u v : EuclideanSpace ℂ ι)
    {M₀ : ℝ} (hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀)
    {z : ℂ} (hzre : 0 < z.re) :
    ∫ s in Set.Ioi (0 : ℝ),
        Complex.exp (-((s : ℂ) * z)) *
          ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) =
      ⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := by
  have hz_not : z ∉ spectrum ℂ A := fun hmem ↦ by linarith [hspec z hmem]
  have hunit : IsUnit (z • (1 : Matrix ι ι ℂ) - A) := by
    simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hz_not
  have hderiv : ∀ s ∈ Set.Ioi (0 : ℝ),
      HasDerivAt (fun x : ℝ ↦
          ⟪u, ((-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
            (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
            (Complex.exp (-((x : ℂ) * z)) •
              toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))) v)⟫_ℂ)
        (Complex.exp (-((s : ℂ) * z)) *
          ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)) s :=
    fun s _ ↦ hasDerivAt_resolvent_antideriv_inner A u v hunit s
  have hcont : ContinuousWithinAt (fun x : ℝ ↦
      ⟪u, ((-((x : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
        (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
        (Complex.exp (-((x : ℂ) * z)) •
          toEuclideanCLM (𝕜 := ℂ) (exp ((x : ℂ) • A)))) v)⟫_ℂ) (Set.Ici 0) 0 :=
    (hasDerivAt_resolvent_antideriv_inner A u v hunit 0).continuousAt.continuousWithinAt
  have htend := tendsto_resolvent_antideriv A u v hM₀ hzre
  have hint := integrableOn_resolvent_laplace A u v hM₀ hzre
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv hint htend
  have hg0 :
      ⟪u, ((-(((0 : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹ +
        (toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) ^ 2) *
        (Complex.exp (-(((0 : ℝ) : ℂ) * z)) •
          toEuclideanCLM (𝕜 := ℂ) (exp (((0 : ℝ) : ℂ) • A)))) v)⟫_ℂ =
      -⟪u, (((z • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := by
    have h0a : (((0 : ℝ) : ℂ) • toEuclideanCLM (𝕜 := ℂ) (z • (1 : Matrix ι ι ℂ) - A)⁻¹) = 0 := by
      rw [Complex.ofReal_zero, zero_smul]
    have h0b : (((0 : ℝ) : ℂ) • A) = 0 := by
      rw [Complex.ofReal_zero, zero_smul]
    rw [h0a, h0b, zero_add, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, exp_zero,
      map_one, one_smul, mul_one, neg_apply, inner_neg_right, ← map_pow, toEuclideanCLM_apply]
  rw [hftc, hg0, zero_sub, neg_neg]

/-- **General continuous-time Kreiss Matrix Theorem (Hurwitz-stable case)**: for any Hurwitz-stable
square complex matrix `A : Matrix ι ι ℂ` (`∀ μ ∈ spectrum ℂ A, μ.re < 0`) and every `t ≥ 0`,
`‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`. -/
theorem l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz (A : Matrix ι ι ℂ)
    (hspec : ∀ μ ∈ spectrum ℂ A, μ.re < 0) {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · rw [Subsingleton.elim (exp ((t : ℂ) • A)) 0, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) A.kreissConst_nonneg
  rcases eq_or_lt_of_le ht with rfl | htpos
  · simp only [Complex.ofReal_zero, zero_smul, exp_zero]
    have h1 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := Matrix.l2_opNorm_one_le
    have hcard : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    have hK : 1 ≤ A.kreissConst := one_le_kreissConst_of_hurwitz A hspec
    nlinarith [mul_le_mul he1 hcard zero_le_one (Real.exp_pos 1).le]
  have hC_nonneg : 0 ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst :=
    mul_nonneg (mul_nonneg (Real.exp_pos 1).le (Nat.cast_nonneg _)) A.kreissConst_nonneg
  refine l2_opNorm_le_of_forall_norm_inner_le _ hC_nonneg fun u v hu hv ↦ ?_
  obtain ⟨hbdd_exp, _⟩ := kreissConst_le_sSup_l2_opNorm_exp_of_hurwitz A hspec
  let M₀ : ℝ := sSup ((fun s : ℝ ↦ ‖exp ((s : ℂ) • A)‖) '' Set.Ici 0)
  have hM₀ : ∀ s : ℝ, 0 ≤ s → ‖exp ((s : ℂ) • A)‖ ≤ M₀ :=
    fun s hs ↦ le_csSup hbdd_exp ⟨s, hs, rfl⟩
  have hM₀_nonneg : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 le_rfl)
  let σ : ℝ := t⁻¹
  have hσ : 0 < σ := inv_pos.mpr htpos
  let f : ℝ → ℂ := fun s ↦
    ((max s 0 : ℝ) : ℂ) * ((Real.exp (-σ * max s 0) : ℝ) : ℂ) *
      ⟪u, (exp (((max s 0 : ℝ) : ℂ) • A)).toEuclideanLin v⟫_ℂ
  have hf_cont : Continuous f := by
    let T := toEuclideanCLM (𝕜 := ℂ) A
    have hm : Continuous fun s : ℝ ↦ max s 0 := continuous_id.max continuous_const
    have hE_cont : Continuous fun s : ℝ ↦ exp (((max s 0 : ℝ) : ℂ) • T) :=
      ((differentiable_exp_smul_const ℂ T).continuous.comp Complex.continuous_ofReal).comp hm
    have hclm : Continuous fun s : ℝ ↦
        (exp (((max s 0 : ℝ) : ℂ) • A)).toEuclideanLin v := by
      have heq : (fun s : ℝ ↦ (exp (((max s 0 : ℝ) : ℂ) • A)).toEuclideanLin v) =
          fun s : ℝ ↦ (exp (((max s 0 : ℝ) : ℂ) • T)) v := funext fun s ↦ by
        rw [← toEuclideanCLM_apply, toEuclideanCLM_exp_rclike, map_smul]
      rw [heq]
      exact hE_cont.clm_apply continuous_const
    exact ((Complex.continuous_ofReal.comp hm).mul
      (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (continuous_const.mul hm)))).mul
      (continuous_const.inner hclm)
  have hf_int : Integrable f volume := by
    have hdom : IntegrableOn (fun s : ℝ ↦ (‖u‖ * M₀ * ‖v‖) * (s * Real.exp (-σ * s)))
        (Set.Ioi 0) volume :=
      (integrableOn_Ioi_mul_exp_neg hσ).const_mul _
    have hf_Ioi : IntegrableOn f (Set.Ioi 0) volume := by
      refine hdom.mono' hf_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
      have hms : max s 0 = s := max_eq_left hs.le
      simp only [f, hms, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.le,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      have hin_le : ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ ≤ ‖u‖ * M₀ * ‖v‖ := by
        calc ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
          _ ≤ ‖u‖ * ‖(exp ((s : ℂ) • A)).toEuclideanLin v‖ := norm_inner_le_norm _ _
          _ ≤ ‖u‖ * (‖exp ((s : ℂ) • A)‖ * ‖v‖) := by
              gcongr
              simpa only [toEuclideanCLM_apply, l2_opNorm_toEuclideanCLM] using
                (toEuclideanCLM (𝕜 := ℂ) (exp ((s : ℂ) • A))).le_opNorm v
          _ ≤ ‖u‖ * (M₀ * ‖v‖) := by gcongr; exact hM₀ s hs.le
          _ = ‖u‖ * M₀ * ‖v‖ := by ring
      calc s * Real.exp (-σ * s) * ‖⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
        _ ≤ s * Real.exp (-σ * s) * (‖u‖ * M₀ * ‖v‖) := by gcongr
        _ = (‖u‖ * M₀ * ‖v‖) * (s * Real.exp (-σ * s)) := by ring
    have hf_Iic : IntegrableOn f (Set.Iic 0) volume := by
      refine (integrableOn_zero (μ := volume) (s := Set.Iic 0)).congr_fun ?_ measurableSet_Iic
      intro s hs
      have hms : max s 0 = 0 := max_eq_right hs
      simp [f, hms]
    have huni : IntegrableOn f (Set.Iic 0 ∪ Set.Ioi 0) volume := hf_Iic.union hf_Ioi
    rw [Set.Iic_union_Ioi] at huni
    exact integrableOn_univ.mp huni
  have hf_fourier : ∀ w : ℝ, 𝓕 f w =
      ⟪u, (((((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ) -
        A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := fun w ↦ by
    let z : ℂ := (σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I
    have hzre : 0 < z.re := by simp [z, hσ]
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hsplit : (∫ s : ℝ, Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s) =
        ∫ s in Set.Ioi (0 : ℝ), Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s := by
      have hint_all : Integrable (fun s : ℝ ↦
          Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s) volume := by
        refine hf_int.norm.mono' ?_ ?_
        · refine ((Complex.continuous_exp.comp ?_).smul hf_cont).aestronglyMeasurable
          exact (Complex.continuous_ofReal.comp
            ((continuous_const.mul continuous_id).mul continuous_const)).mul continuous_const
        · refine .of_forall fun s ↦ ?_
          rw [norm_smul, Complex.norm_exp,
            show (↑(-2 * Real.pi * s * w) * Complex.I).re = 0 by simp, Real.exp_zero, one_mul]
      have hadd := MeasureTheory.integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hint_all
      have hcompl : ∫ s in (Set.Ioi (0 : ℝ))ᶜ,
          Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s = 0 := by
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have hs0 : s ≤ 0 := not_lt.mp hs
        simp [f, max_eq_right hs0]
      rw [hcompl, add_zero] at hadd
      exact hadd.symm
    rw [hsplit]
    have hcongr : ∫ s in Set.Ioi (0 : ℝ),
          Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) • f s =
        ∫ s in Set.Ioi (0 : ℝ), Complex.exp (-((s : ℂ) * z)) *
          ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hms : max s 0 = s := max_eq_left hs.le
      simp only [f, hms, smul_eq_mul]
      have hexp_eq : Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) *
          ((Real.exp (-σ * s) : ℝ) : ℂ) = Complex.exp (-((s : ℂ) * z)) := by
        rw [Complex.ofReal_exp, ← Complex.exp_add]
        congr 1
        push_cast [z]
        ring
      calc Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) *
            ((s : ℂ) * ((Real.exp (-σ * s) : ℝ) : ℂ) *
              ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ)
        _ = (Complex.exp (↑(-2 * Real.pi * s * w) * Complex.I) *
              ((Real.exp (-σ * s) : ℝ) : ℂ)) *
              ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) := by ring
        _ = Complex.exp (-((s : ℂ) * z)) *
              ((s : ℂ) * ⟪u, (exp ((s : ℂ) • A)).toEuclideanLin v⟫_ℂ) := by rw [hexp_eq]
    rw [hcongr]
    exact laplace_resolvent_sq_eq A hspec u v hM₀ hzre
  have hf_fourier_bound : ∀ L : ℝ, 0 ≤ L →
      ∫ w in (-L)..L, ‖𝓕 f w‖ ≤ (Fintype.card ι : ℝ) * (A.kreissConst / σ) := fun L hL ↦ by
    have heq_int : ∫ w in (-L)..L, ‖𝓕 f w‖ =
        ∫ w in (-L)..L,
          ‖⟪u, (((((σ : ℂ) + Complex.I * ((2 * Real.pi * w : ℝ) : ℂ)) •
            (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ‖ := by
      refine intervalIntegral.integral_congr fun w _ ↦ ?_
      rw [hf_fourier w, mul_comm Complex.I _]
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ ↦
        ‖⟪u, (((((σ : ℂ) + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin
          v)⟫_ℂ‖)
      (a := -L) (b := L) (c := 2 * Real.pi) (by positivity)
    have hsp := spijker_resolvent_integral_le A hspec u v hu hv hσ
      (by positivity : 0 ≤ 2 * Real.pi * L)
    rw [heq_int, hcomp, smul_eq_mul, show 2 * Real.pi * (-L) = -(2 * Real.pi * L) by ring]
    calc (2 * Real.pi)⁻¹ *
          ∫ y in (-(2 * Real.pi * L))..(2 * Real.pi * L),
            ‖⟪u, ((((σ + Complex.I * (y : ℂ)) • (1 : Matrix ι ι ℂ) - A)⁻¹ ^ 2).toEuclideanLin
              v)⟫_ℂ‖
      _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * (Fintype.card ι : ℝ) * (A.kreissConst / σ)) := by
          gcongr
      _ = (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
          field_simp [Real.pi_ne_zero]
  have hFf_int : Integrable (𝓕 f) volume := by
    have hcont : Continuous (𝓕 f) := by
      have heq : 𝓕 f = fun w : ℝ ↦
          ⟪u, (((((σ : ℂ) + ((2 * Real.pi * w : ℝ) : ℂ) * Complex.I) • (1 : Matrix ι ι ℂ) -
            A)⁻¹ ^ 2).toEuclideanLin v)⟫_ℂ := funext hf_fourier
      rw [heq]
      exact continuous_resolvent_sq_vertical A hspec u v hσ
    refine integrable_of_intervalIntegral_norm_bounded ((Fintype.card ι : ℝ) * (A.kreissConst / σ))
      (a := fun L : ℝ ↦ -L) (b := fun L : ℝ ↦ L) (l := atTop)
      (fun L ↦ (hcont.continuousOn.integrableOn_compact
        (isCompact_Icc (a := -L) (b := L))).mono_set Set.Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact hf_fourier_bound L hL
  have hFf_L1 : ∫ w : ℝ, ‖𝓕 f w‖ ≤ (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
    have htend := intervalIntegral_tendsto_integral hFf_int.norm tendsto_neg_atTop_atBot tendsto_id
    refine le_of_tendsto htend ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with L hL
    exact hf_fourier_bound L hL
  have hinv := congrFun (hf_cont.fourierInv_fourier_eq hf_int hFf_int) t
  have hft_norm : ‖f t‖ = t * Real.exp (-1) * ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ := by
    have hmt : max t 0 = t := max_eq_left htpos.le
    have hst : -σ * t = -1 := by
      dsimp only [σ]
      field_simp [htpos.ne']
    simp only [f, hmt, hst, norm_mul, Complex.norm_real, Real.norm_of_nonneg htpos.le,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  have hnorm_inv : ‖𝓕⁻ (𝓕 f) t‖ ≤ (Fintype.card ι : ℝ) * (A.kreissConst / σ) := by
    rw [Real.fourierInv_eq_fourier_neg]
    exact (Real.norm_fourier_le_integral_norm (𝓕 f) (-t)).trans hFf_L1
  rw [hinv, hft_norm, show A.kreissConst / σ = t * A.kreissConst by
    dsimp only [σ]; rw [div_inv_eq_mul, mul_comm]] at hnorm_inv
  have hcancel : Real.exp (-1) * ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖ ≤
      (Fintype.card ι : ℝ) * A.kreissConst := by
    nlinarith [htpos]
  have he1 : (Real.exp (-1))⁻¹ = Real.exp 1 := by
    rw [Real.exp_neg, inv_inv]
  calc ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖
    _ = Real.exp 1 * (Real.exp (-1) * ‖⟪u, (exp ((t : ℂ) • A)).toEuclideanLin v⟫_ℂ‖) := by
        rw [← he1, ← mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', one_mul]
    _ ≤ Real.exp 1 * ((Fintype.card ι : ℝ) * A.kreissConst) :=
        mul_le_mul_of_nonneg_left hcancel (Real.exp_pos 1).le
    _ = Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by ring

private lemma exp_complex_smul_one_local (z : ℂ) :
    exp (z • (1 : Matrix ι ι ℂ)) = Complex.exp z • (1 : Matrix ι ι ℂ) := by
  rcases isEmpty_or_nonempty ι with _ | hne
  · exact Subsingleton.elim _ _
  · obtain ⟨i₀⟩ := hne
    have : Nontrivial (EuclideanSpace ℂ ι →L[ℂ] EuclideanSpace ℂ ι) :=
      ⟨⟨0, 1, fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) <| by
        simpa using congrArg (fun T ↦ (T (EuclideanSpace.single i₀ 1)).ofLp i₀) h.symm⟩⟩
    exact (toEuclideanCLM (n := ι) (𝕜 := ℂ)).injective <|
      show toEuclideanCLM (n := ι) (𝕜 := ℂ) _ = toEuclideanCLM (n := ι) (𝕜 := ℂ) _ by
        rw [toEuclideanCLM_exp_rclike, map_smul, map_one,
          ← Algebra.algebraMap_eq_smul_one (R := ℂ),
          ← NormedSpace.algebraMap_exp_comm (𝕂 := ℂ), Complex.exp_eq_exp_ℂ,
          Algebra.algebraMap_eq_smul_one, map_smul, map_one]

/-- **General continuous-time Kreiss Matrix Theorem**: for every square complex matrix
`A : Matrix ι ι ℂ` with bounded Kreiss ratio (`BddAbove`) and every `t ≥ 0`,
`‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`. -/
theorem l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) :
    ‖exp ((t : ℂ) • A)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by
  have hδ_bound : ∀ δ : ℝ, 0 < δ →
      ‖exp ((t : ℂ) • A)‖ ≤
        Real.exp (t * δ) * (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst) := fun δ hδ ↦ by
    let Aδ : Matrix ι ι ℂ := A - (δ : ℂ) • (1 : Matrix ι ι ℂ)
    obtain ⟨hspec_δ, hK_δ⟩ := kreissConst_sub_ofReal_smul_one_le A hbdd hδ
    have hexp_δ : ‖exp ((t : ℂ) • Aδ)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * Aδ.kreissConst :=
      l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst_of_hurwitz Aδ hspec_δ ht
    have hsplit : (t : ℂ) • A = ((t * δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ) +
        (t : ℂ) • Aδ := by
      simp only [Aδ, smul_sub, smul_smul, ← Complex.ofReal_mul, add_sub_cancel]
    have hcomm : Commute (((t * δ : ℝ) : ℂ) • (1 : Matrix ι ι ℂ)) ((t : ℂ) • Aδ) :=
      ((Commute.one_left _).smul_left _).smul_right _
    have hfactor : ‖exp ((t : ℂ) • A)‖ = Real.exp (t * δ) * ‖exp ((t : ℂ) • Aδ)‖ := by
      rw [hsplit, Matrix.exp_add_of_commute _ _ hcomm, exp_complex_smul_one_local,
        show Complex.exp ((t * δ : ℝ) : ℂ) = ((Real.exp (t * δ) : ℝ) : ℂ) from
          (Complex.ofReal_exp (t * δ)).symm,
        smul_mul_assoc, Matrix.one_mul, ← l2_opNorm_toEuclideanCLM, map_smul, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, l2_opNorm_toEuclideanCLM]
    rw [hfactor]
    have hexp_le : ‖exp ((t : ℂ) • Aδ)‖ ≤ Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst :=
      hexp_δ.trans (mul_le_mul_of_nonneg_left hK_δ (by positivity))
    exact mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
  have htend : Tendsto
      (fun δ : ℝ ↦ Real.exp (t * δ) * (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst))
      (𝓝[>] 0) (𝓝 (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst)) := by
    have hc : Continuous fun δ : ℝ ↦
        Real.exp (t * δ) * (Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    simpa [mul_zero, Real.exp_zero, one_mul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun δ hδ ↦ hδ_bound δ hδ)

/-- Global semigroup supremum bound in the continuous-time Kreiss Matrix Theorem:
`sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) ≤`
`Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst`. -/
theorem sSup_l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst (A : Matrix ι ι ℂ)
    (hbdd : BddAbove ((fun ε : ℝ ↦ A.pseudospectralAbscissa ε / ε) '' Set.Ioi 0)) :
    sSup ((fun t : ℝ ↦ ‖exp ((t : ℂ) • A)‖) '' Set.Ici 0) ≤
      Real.exp 1 * (Fintype.card ι : ℝ) * A.kreissConst := by
  refine csSup_le ⟨‖exp ((0 : ℂ) • A)‖, 0, le_rfl, by simp⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact l2_opNorm_exp_le_exp_one_mul_card_mul_kreissConst A hbdd ht

/-- **Kreiss amplification criterion**: if `A : Matrix ι ι ℂ` satisfies `1 < A.kreissConst`,
then there exists `t > 0` such that `1 < ‖exp ((t : ℂ) • A)‖`. -/
theorem exists_one_lt_l2_opNorm_exp_of_one_lt_kreissConst (A : Matrix ι ι ℂ)
    (hK : 1 < A.kreissConst) :
    ∃ t : ℝ, 0 < t ∧ 1 < ‖exp ((t : ℂ) • A)‖ := by
  by_contra! hle
  have h0 : ∀ t : ℝ, 0 ≤ t → ‖exp ((t : ℂ) • A)‖ ≤ 1 := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | htpos
    · simp only [Complex.ofReal_zero, zero_smul, exp_zero]
      exact Matrix.l2_opNorm_one_le
    · exact hle t htpos
  have hK_le := kreissConst_le_of_forall_norm_exp_le A h0
  linarith

end Matrix
