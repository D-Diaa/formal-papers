/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.SingularBriotBouquet.Contraction
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.ODE.Gronwall

/-!
# Sharp $C^{1,\alpha}$ Briot–Bouquet System Theorem

Local existence and unconditional uniqueness for singular first-order differential systems
`x y'(x) = A y(x) + f(y(x))` with `x^(-γ) y(x) → y₀` as `x → 0⁺`, assuming only `C^{1,α}`
regularity of `f` near `0` and the one-sided spectral bound `Re μ ≤ γ` on the complex roots
of the characteristic polynomial of `A`.

## Main declarations

- `ODE.existsUnique_briotBouquetSystem_of_rpow_fderiv`: existence and uniqueness on `(0, T)` and
  `(0, min T T')` for `C^{1,α}` Briot–Bouquet systems.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal Topology

namespace ODE

section BriotBouquetSystem

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma clampIcc_val_of_mem {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (clampIcc hT t : ℝ) = t := by simp [clampIcc, min_eq_left ht.2, max_eq_right ht.1]

private def extIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E := u (clampIcc hT t)

private lemma continuous_extIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E)) : Continuous (extIcc hT u) :=
  u.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)

private lemma extIcc_eq_of_mem {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E)) {t : ℝ} (ht : t ∈ Icc 0 T) : extIcc hT u t = u ⟨t, ht⟩ := by
  simp only [extIcc]; congr 1; exact Subtype.ext (clampIcc_val_of_mem hT ht)

private def anchoredClosedBall {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (hT : 0 ≤ T) (w₀ : E) (r : ℝ) : Set C(Icc (0 : ℝ) T, E) :=
  {u | u ⟨0, ⟨le_rfl, hT⟩⟩ = w₀ ∧ u ∈ Metric.closedBall (ContinuousMap.const _ w₀) r}

private lemma anchoredClosedBall_nonempty {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (hT : 0 ≤ T) (w₀ : E) {r : ℝ} (hr : 0 ≤ r) :
    Nonempty (anchoredClosedBall T hT w₀ r) :=
  ⟨⟨ContinuousMap.const _ w₀, rfl, Metric.mem_closedBall_self hr⟩⟩

private lemma anchoredClosedBall_isClosed {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (hT : 0 ≤ T) (w₀ : E) (r : ℝ) : IsClosed (anchoredClosedBall T hT w₀ r) :=
  (isClosed_eq (continuous_eval_const (⟨0, ⟨le_rfl, hT⟩⟩ : Icc (0 : ℝ) T))
    continuous_const).inter Metric.isClosed_closedBall

private lemma mem_anchoredClosedBall_iff {E : Type*} [NormedAddCommGroup E]
    {T : ℝ} {hT : 0 ≤ T} {w₀ : E} {r : ℝ} (hr : 0 ≤ r) {u : C(Icc (0 : ℝ) T, E)} :
    u ∈ anchoredClosedBall T hT w₀ r ↔
      u ⟨0, ⟨le_rfl, hT⟩⟩ = w₀ ∧ ∀ x : Icc (0 : ℝ) T, u x ∈ closedBall w₀ r := by
  simp only [anchoredClosedBall, Set.mem_ofPred_eq, Metric.mem_closedBall,
    ContinuousMap.dist_le hr, ContinuousMap.const_apply]

private lemma eqOn_Icc_of_eqOn_Ico {E : Type*} [TopologicalSpace E] [T2Space E]
    {a b : ℝ} (hab : a < b) {f g : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (hg : ContinuousOn g (Icc a b)) (hfg : EqOn f g (Ico a b)) : EqOn f g (Icc a b) := by
  intro x hx
  rcases eq_or_lt_of_le hx.2 with hx_eq | hx_lt
  · subst x
    have hmem : Ico a b ∈ 𝓝[<] b := Ico_mem_nhdsLT hab
    have hle : 𝓝[<] b ≤ 𝓝[Icc a b] b :=
      nhdsWithin_le_iff.mpr (Filter.mem_of_superset hmem fun _ hs ↦ ⟨hs.1, hs.2.le⟩)
    exact tendsto_nhds_unique (((hf b ⟨hab.le, le_rfl⟩).tendsto.mono_left hle).congr'
      (Filter.eventually_of_mem hmem fun _ hs ↦ hfg hs))
      ((hg b ⟨hab.le, le_rfl⟩).tendsto.mono_left hle)
  · exact hfg ⟨hx.1, hx_lt⟩

private lemma intervalIntegrable_of_continuousOn_Ioc_le_rpow {E : Type*}
    [NormedAddCommGroup E] {φ : ℝ → E} {x C r : ℝ} (hx : 0 < x)
    (hr : -1 < r) (hcont : ContinuousOn φ (Ioc 0 x))
    (hbd : ∀ s ∈ Ioc 0 x, ‖φ s‖ ≤ C * s ^ r) : IntervalIntegrable φ volume 0 x := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
  refine ((intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := x)).1.const_mul C).mono'
    (hcont.aestronglyMeasurable measurableSet_Ioc) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hbd s hs

private lemma rpow_fderiv_lip_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → E} {r₀ C α : ℝ} (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hα : 0 < α)
    (hf_cd : ContDiffOn ℝ 1 f (ball 0 r₀)) (hf0 : f 0 = 0)
    (hf_bd : ∀ y ∈ ball 0 r₀, ‖fderiv ℝ f y‖ ≤ C * ‖y‖ ^ α) :
    (∀ y ∈ ball 0 r₀, ‖f y‖ ≤ C * ‖y‖ ^ (α + 1)) ∧
    (∀ {R : ℝ}, 0 ≤ R → R < r₀ → ∀ y₁ ∈ closedBall 0 R, ∀ y₂ ∈ closedBall 0 R,
      ‖f y₁ - f y₂‖ ≤ (C * R ^ α) * ‖y₁ - y₂‖) := by
  have hf_diff : ∀ z ∈ ball (0 : E) r₀, HasFDerivAt f (fderiv ℝ f z) z := fun z hz ↦
    ((hf_cd.differentiableOn one_ne_zero z hz).differentiableAt
      (isOpen_ball.mem_nhds hz)).hasFDerivAt
  refine ⟨fun y hy ↦ ?_, fun {R} _ hRr₀ y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  · have hseg := (convex_ball (0 : E) r₀).segment_subset (mem_ball_self hr₀) hy
    have hbd := (convex_segment (0 : E) y).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hf_diff z (hseg hz)).hasFDerivWithinAt)
      (fun z hz ↦ by
        have hz_ball := hseg hz
        rw [segment_eq_image] at hz; obtain ⟨t, ht, rfl⟩ := hz
        have hnz : ‖(1 - t) • (0 : E) + t • y‖ ≤ ‖y‖ := by
          simpa [norm_smul, Real.norm_of_nonneg ht.1] using
            mul_le_of_le_one_left (norm_nonneg y) ht.2
        exact (hf_bd _ hz_ball).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (norm_nonneg _) hnz hα.le) hC))
      (left_mem_segment ℝ 0 y) (right_mem_segment ℝ 0 y)
    rw [hf0, sub_zero, sub_zero] at hbd
    rcases eq_or_ne y 0 with rfl | hy0
    · simp [hf0, Real.zero_rpow (by linarith : α + 1 ≠ 0)]
    · calc ‖f y‖ ≤ (C * ‖y‖ ^ α) * ‖y‖ := hbd
        _ = C * ‖y‖ ^ (α + 1) := by rw [mul_assoc, ← Real.rpow_add_one (norm_ne_zero_iff.mpr hy0)]
  · exact (convex_closedBall (0 : E) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hf_diff z (closedBall_subset_ball hRr₀ hz)).hasFDerivWithinAt)
      (fun z hz ↦ (hf_bd z (closedBall_subset_ball hRr₀ hz)).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg z) (by simpa [dist_eq_norm] using hz) hα.le) hC)) hy₂ hy₁

private lemma exists_one_add_pow_le_exp_mul (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ M > 0, ∀ t : ℝ, 0 ≤ t → (1 + t) ^ m ≤ M * Real.exp (ε * t) := by
  let φ : ℝ → ℝ := fun u ↦ u ^ m * Real.exp (-ε * u)
  have hlim : Tendsto φ atTop (𝓝 0) := by
    have hsc := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero m).comp
      (tendsto_id.const_mul_atTop hε)).const_mul (ε ^ m)⁻¹
    rw [mul_zero] at hsc
    exact hsc.congr fun u ↦ by
      simp only [Function.comp_apply, id_eq, mul_pow, ← mul_assoc, φ]
      rw [inv_mul_cancel₀ (pow_ne_zero m hε.ne'), one_mul, neg_mul]
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp hlim) 1 zero_lt_one
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := max R₀ 0)).exists_bound_of_continuousOn
    (by fun_prop : Continuous φ).continuousOn
  let M : ℝ := max 1 (Real.exp ε * max M₀ 1)
  refine ⟨M, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun t ht ↦ ?_⟩
  have hφ_bd : φ (1 + t) ≤ max M₀ 1 := by
    rcases le_or_gt (1 + t) (max R₀ 0) with hu | hu
    · exact (le_trans (le_abs_self _) (hM₀ (1 + t) ⟨by linarith, hu⟩)).trans (le_max_left _ _)
    · have h1 := hR₀ (1 + t) ((le_max_left R₀ 0).trans hu.le)
      rw [Real.dist_eq, sub_zero] at h1
      exact (le_trans (le_abs_self _) h1.le).trans (le_max_right _ _)
  have hexp_eq : Real.exp (-ε * (1 + t)) * Real.exp ε * Real.exp (ε * t) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add, show -ε * (1 + t) + ε + ε * t = 0 by ring, Real.exp_zero]
  calc (1 + t) ^ m = (1 + t) ^ m * (Real.exp (-ε * (1 + t)) * Real.exp ε * Real.exp (ε * t)) := by
        rw [hexp_eq, mul_one]
    _ = (Real.exp ε * φ (1 + t)) * Real.exp (ε * t) := by simp only [φ]; ring
    _ ≤ (Real.exp ε * max M₀ 1) * Real.exp (ε * t) := by gcongr
    _ ≤ M * Real.exp (ε * t) := by gcongr; exact le_max_right _ _

private lemma norm_exp_log_sub_le {m : ℕ} {B_clm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ)}
    {K_B M ε : ℝ} (hB_bd : ∀ t ≥ 0, ‖NormedSpace.exp (t • B_clm)‖ ≤ K_B * (1 + t) ^ m)
    (hM_bd : ∀ t ≥ 0, (1 + t) ^ m ≤ M * Real.exp (ε * t)) :
    (∀ {s x : ℝ}, 0 < s → s ≤ x →
      ‖NormedSpace.exp ((Real.log x - Real.log s) • B_clm)‖ ≤ K_B * M * x ^ ε * s ^ (-ε)) ∧
    (∀ {s : ℝ}, 0 < s → s ≤ 1 →
      ‖NormedSpace.exp ((-Real.log s) • B_clm)‖ ≤ K_B * M * s ^ (-ε)) := by
  have hexp_mul : ∀ a : ℝ, Real.exp (ε * a) = Real.exp a ^ ε := fun a ↦ by
    rw [Real.rpow_def_of_pos (Real.exp_pos a), Real.log_exp]; ring_nf
  have hK_nn : 0 ≤ K_B := le_trans (norm_nonneg _) (by simpa using hB_bd 0 le_rfl)
  refine ⟨fun {s x} hs hsx ↦ ?_, fun {s} hs hs1 ↦ ?_⟩
  · have hlog : 0 ≤ Real.log x - Real.log s := sub_nonneg.mpr (Real.log_le_log hs hsx)
    refine (hB_bd _ hlog).trans ?_
    calc K_B * (1 + (Real.log x - Real.log s)) ^ m
        ≤ K_B * (M * Real.exp (ε * (Real.log x - Real.log s))) :=
          mul_le_mul_of_nonneg_left (hM_bd _ hlog) hK_nn
      _ = K_B * M * x ^ ε * s ^ (-ε) := by
          rw [mul_sub, Real.exp_sub, Real.rpow_neg hs.le, hexp_mul, hexp_mul,
            Real.exp_log (hs.trans_le hsx), Real.exp_log hs]; ring
  · have hlog : 0 ≤ -Real.log s := neg_nonneg.mpr (Real.log_nonpos hs.le hs1)
    refine (hB_bd _ hlog).trans ?_
    calc K_B * (1 + (-Real.log s)) ^ m
        ≤ K_B * (M * Real.exp (ε * (-Real.log s))) :=
          mul_le_mul_of_nonneg_left (hM_bd _ hlog) hK_nn
      _ = K_B * M * s ^ (-ε) := by
          rw [mul_neg, Real.exp_neg, Real.rpow_neg hs.le, hexp_mul, Real.exp_log hs]; ring

private lemma duhamelSingular_int {m : ℕ} (B_clm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {T K_B M ε K : ℝ} (hT1 : T < 1) (hK_B : 0 < K_B) (hM : 0 < M) (hε : 0 < ε)
    (hB_bd : ∀ t ≥ 0, ‖NormedSpace.exp (t • B_clm)‖ ≤ K_B * (1 + t) ^ m)
    (hM_bd : ∀ t ≥ 0, (1 + t) ^ m ≤ M * Real.exp (ε * t))
    {g : ℝ → (Fin m → ℝ)} (hg_cont : ContinuousOn g (Ioc 0 T))
    (hg_bd : ∀ s ∈ Ioc 0 T, ‖g s‖ ≤ K * s ^ (2 * ε - 1)) {x : ℝ} (hx : x ∈ Ioc 0 T) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((-Real.log s) • B_clm) (g s)) volume 0 x ∧
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s))
      volume 0 x ∧
    NormedSpace.exp ((Real.log x) • B_clm)
      (∫ s in (0 : ℝ)..x, NormedSpace.exp ((-Real.log s) • B_clm) (g s)) =
      ∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s) ∧
    ‖∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s)‖ ≤
      (K_B * M * K / ε) * x ^ (2 * ε) := by
  obtain ⟨hlog_sub, hlog_neg⟩ := norm_exp_log_sub_le hB_bd hM_bd
  have h1 : IntervalIntegrable (fun s ↦ NormedSpace.exp ((-Real.log s) • B_clm) (g s))
      volume 0 x := by
    refine intervalIntegrable_of_continuousOn_Ioc_le_rpow (C := K_B * M * K) (r := ε - 1)
      hx.1 (by linarith)
      (((differentiable_exp_smul_const ℝ B_clm).continuous.comp_continuousOn
        ((Real.continuousOn_log.mono fun (s : ℝ) (hs : s ∈ Ioc 0 x) ↦ hs.1.ne').neg)).clm_apply
        (hg_cont.mono (Ioc_subset_Ioc_right hx.2))) fun s hs ↦ ?_
    calc ‖NormedSpace.exp ((-Real.log s) • B_clm) (g s)‖
        ≤ ‖NormedSpace.exp ((-Real.log s) • B_clm)‖ * ‖g s‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K_B * M * s ^ (-ε)) * (K * s ^ (2 * ε - 1)) :=
          mul_le_mul (hlog_neg hs.1 ((hs.2.trans hx.2).trans hT1.le))
            (hg_bd s ⟨hs.1, hs.2.trans hx.2⟩) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hK_B.le hM.le) (Real.rpow_nonneg hs.1.le _))
      _ = (K_B * M * K) * s ^ (ε - 1) := by
          calc (K_B * M * s ^ (-ε)) * (K * s ^ (2 * ε - 1))
              = (K_B * M * K) * (s ^ (-ε) * s ^ (2 * ε - 1)) := by ring
            _ = (K_B * M * K) * s ^ (ε - 1) := by rw [← Real.rpow_add hs.1]; ring_nf
  have h2_bd : ∀ s ∈ Ioc 0 x, ‖NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s)‖ ≤
      (K_B * M * x ^ ε * K) * s ^ (ε - 1) := fun s hs ↦ by
    calc ‖NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s)‖
        ≤ ‖NormedSpace.exp ((Real.log x - Real.log s) • B_clm)‖ * ‖g s‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (K_B * M * x ^ ε * s ^ (-ε)) * (K * s ^ (2 * ε - 1)) :=
          mul_le_mul (hlog_sub hs.1 hs.2) (hg_bd s ⟨hs.1, hs.2.trans hx.2⟩) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (mul_nonneg hK_B.le hM.le) (Real.rpow_nonneg hx.1.le _))
              (Real.rpow_nonneg hs.1.le _))
      _ = (K_B * M * x ^ ε * K) * s ^ (ε - 1) := by
          calc (K_B * M * x ^ ε * s ^ (-ε)) * (K * s ^ (2 * ε - 1))
              = (K_B * M * x ^ ε * K) * (s ^ (-ε) * s ^ (2 * ε - 1)) := by ring
            _ = (K_B * M * x ^ ε * K) * s ^ (ε - 1) := by rw [← Real.rpow_add hs.1]; ring_nf
  have h2 := intervalIntegrable_of_continuousOn_Ioc_le_rpow (C := K_B * M * x ^ ε * K) (r := ε - 1)
    hx.1 (by linarith)
    (((differentiable_exp_smul_const ℝ B_clm).continuous.comp_continuousOn
      (continuousOn_const.sub (Real.continuousOn_log.mono
        fun (s : ℝ) (hs : s ∈ Ioc 0 x) ↦ hs.1.ne'))).clm_apply
      (hg_cont.mono (Ioc_subset_Ioc_right hx.2))) h2_bd
  have hcomm : ∀ s : ℝ, NormedSpace.exp ((Real.log x) • B_clm)
      (NormedSpace.exp ((-Real.log s) • B_clm) (g s)) =
      NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s) := fun s ↦ by
    rw [← ContinuousLinearMap.exp_add_smul_apply, ← sub_eq_add_neg]
  have hpull : NormedSpace.exp ((Real.log x) • B_clm)
      (∫ s in (0 : ℝ)..x, NormedSpace.exp ((-Real.log s) • B_clm) (g s)) =
      ∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s) := by
    simpa only [hcomm] using (ContinuousLinearMap.intervalIntegral_comp_comm
      (NormedSpace.exp ((Real.log x) • B_clm)) h1).symm
  have hrp := intervalIntegral.intervalIntegrable_rpow' (by linarith : (-1 : ℝ) < ε - 1)
    (a := 0) (b := x)
  have hbd : ‖∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s)‖ ≤
      (K_B * M * K / ε) * x ^ (2 * ε) := by
    calc ‖∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s)‖
        ≤ ∫ s in (0 : ℝ)..x, ‖NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hx.1.le
      _ ≤ ∫ s in (0 : ℝ)..x, (K_B * M * x ^ ε * K) * s ^ (ε - 1) := by
          rw [intervalIntegral.integral_of_le hx.1.le, intervalIntegral.integral_of_le hx.1.le]
          exact setIntegral_mono_on h2.1.norm (hrp.1.const_mul _) measurableSet_Ioc h2_bd
      _ = (K_B * M * K / ε) * x ^ (2 * ε) := by
          rw [intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith : (-1 : ℝ) < ε - 1)),
            show ε - 1 + 1 = ε by ring, Real.zero_rpow hε.ne', sub_zero,
            show 2 * ε = ε + ε by ring, Real.rpow_add hx.1]; ring
  exact ⟨h1, h2, hpull, hbd⟩

private lemma duhamelSingular_cont_deriv {m : ℕ} (B_clm : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ))
    {T K_B M ε K : ℝ} (hT : 0 < T) (hT1 : T < 1) (hK_B : 0 < K_B) (hM : 0 < M)
    (hε : 0 < ε) (hK : 0 ≤ K)
    (hB_bd : ∀ t ≥ 0, ‖NormedSpace.exp (t • B_clm)‖ ≤ K_B * (1 + t) ^ m)
    (hM_bd : ∀ t ≥ 0, (1 + t) ^ m ≤ M * Real.exp (ε * t))
    {g : ℝ → (Fin m → ℝ)} (hg_cont : ContinuousOn g (Ioc 0 T))
    (hg_bd : ∀ s ∈ Ioc 0 T, ‖g s‖ ≤ K * s ^ (2 * ε - 1)) :
    let G : ℝ → (Fin m → ℝ) := fun x ↦ if x = 0 then 0 else
      ∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g s)
    ContinuousOn G (Icc 0 T) ∧ ∀ x ∈ Ioo 0 T, HasDerivAt G (x⁻¹ • B_clm (G x) + g x) x := by
  intro G
  have h_all (x : ℝ) (hx : x ∈ Ioc 0 T) :=
    duhamelSingular_int B_clm hT1 hK_B hM hε hB_bd hM_bd hg_cont hg_bd hx
  let H : ℝ → (Fin m → ℝ) := fun y ↦
    ∫ s in (0 : ℝ)..y, NormedSpace.exp ((-Real.log s) • B_clm) (g s)
  have hH_cont : ContinuousOn H (Icc 0 T) := by
    have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (b₁ := 0) (b₂ := T)
      (a := 0) (h_all T ⟨hT, le_rfl⟩).1 (by rw [uIcc_of_le hT.le]; exact ⟨le_rfl, hT.le⟩)
    rwa [uIcc_of_le hT.le] at hp
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Metric.continuousWithinAt_iff]; intro δ hδ
      have hlim0 : Tendsto (fun y : ℝ ↦ (K_B * M * K / ε) * y ^ (2 * ε)) (𝓝[Icc 0 T] 0)
          (𝓝 0) := by
        have hc : Continuous (fun y : ℝ ↦ (K_B * M * K / ε) * y ^ (2 * ε)) :=
          continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))
        simpa [Real.zero_rpow (by positivity : 2 * ε ≠ 0)] using
          (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim0 δ hδ
      refine ⟨η, hη_pos, fun y hy hyd ↦ ?_⟩
      simp only [G, ↓reduceIte, dist_zero_right]
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simpa using hδ
      · simp only [hy_pos.ne', ↓reduceIte]
        have hlt : (K_B * M * K / ε) * y ^ (2 * ε) < δ := by
          have := hη hy hyd; rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at this
        exact (h_all y ⟨hy_pos, hy.2⟩).2.2.2.trans_lt hlt
    · have hexp_c : ContinuousWithinAt (fun y : ℝ ↦ NormedSpace.exp ((Real.log y) • B_clm))
          (Icc 0 T) x :=
        ((differentiable_exp_smul_const ℝ B_clm).continuous.continuousAt.comp_continuousWithinAt
          (s := Icc 0 T) (Real.continuousAt_log hx_pos.ne').continuousWithinAt)
      have hev : (fun y ↦ NormedSpace.exp ((Real.log y) • B_clm) (H y)) =ᶠ[𝓝[Icc 0 T] x] G := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos), self_mem_nhdsWithin]
          with y hy_pos hy_icc
        simp only [G, hy_pos.ne', ↓reduceIte]; exact (h_all y ⟨hy_pos, hy_icc.2⟩).2.2.1
      exact (hexp_c.clm_apply (hH_cont x hx)).congr_of_eventuallyEq hev.symm (by
        simp only [G, hx_pos.ne', ↓reduceIte]; exact (h_all x ⟨hx_pos, hx.2⟩).2.2.1.symm)
  refine ⟨hG_cont, fun x hx ↦ ?_⟩
  have hcont_neg : ContinuousOn (fun s : ℝ ↦ NormedSpace.exp ((-Real.log s) • B_clm) (g s))
      (Ioo 0 T) :=
    ((differentiable_exp_smul_const ℝ B_clm).continuous.comp_continuousOn
      ((Real.continuousOn_log.mono fun (s : ℝ) (hs : s ∈ Ioo 0 T) ↦ hs.1.ne').neg)).clm_apply
      (hg_cont.mono Ioo_subset_Ioc_self)
  have hsm : StronglyMeasurableAtFilter
      (fun s ↦ NormedSpace.exp ((-Real.log s) • B_clm) (g s)) (𝓝 x) volume := by
    have hm := hcont_neg.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Ioo x
    rwa [nhdsWithin_eq_nhds.mpr (isOpen_Ioo.mem_nhds hx)] at hm
  have hH_d : HasDerivAt H (NormedSpace.exp ((-Real.log x) • B_clm) (g x)) x :=
    intervalIntegral.integral_hasDerivAt_right (h_all x (Ioo_subset_Ioc_self hx)).1 hsm
      (hcont_neg.continuousAt (isOpen_Ioo.mem_nhds hx))
  have hexp_d : HasDerivAt (fun y : ℝ ↦ NormedSpace.exp ((Real.log y) • B_clm))
      (x⁻¹ • (B_clm * NormedSpace.exp ((Real.log x) • B_clm))) x :=
    (hasDerivAt_exp_smul_const' B_clm (Real.log x)).scomp x (Real.hasDerivAt_log hx.1.ne')
  have hev : (fun y ↦ NormedSpace.exp ((Real.log y) • B_clm) (H y)) =ᶠ[𝓝 x] G :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
      simp only [G, hy.1.ne', ↓reduceIte]; exact (h_all y (Ioo_subset_Ioc_self hy)).2.2.1
  refine ((hexp_d.clm_apply hH_d).congr_of_eventuallyEq hev.symm).congr_deriv ?_
  have hGx : NormedSpace.exp ((Real.log x) • B_clm) (H x) = G x := by
    simp only [G, hx.1.ne', ↓reduceIte]; exact (h_all x (Ioo_subset_Ioc_self hx)).2.2.1
  simp only [smul_apply, mul_apply_eq_comp, hGx,
    ← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul, NormedSpace.exp_zero,
    one_apply_eq_self]

private lemma charpoly_sub_smul_re_nonpos {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ}
    (hspec : ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ γ) :
    ∀ μ : ℂ, ((A - γ • (1 : Matrix (Fin m) (Fin m) ℝ)).map
      (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ 0 := by
  intro μ hμ
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff] at hμ
  obtain ⟨v, hv, hmv⟩ := hμ
  have hAeig : (A.map (algebraMap ℝ ℂ)).mulVec v = (μ + (γ : ℂ)) • v := by
    ext i; have hi := congrFun hmv i
    simp only [Matrix.sub_mulVec, Matrix.scalar_apply, Matrix.mulVec_diagonal,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢
    have hentry : ((A - γ • (1 : Matrix (Fin m) (Fin m) ℝ)).map (algebraMap ℝ ℂ)).mulVec v i =
        (A.map (algebraMap ℝ ℂ)).mulVec v i - (γ : ℂ) * v i := by
      have hM : (A - γ • (1 : Matrix (Fin m) (Fin m) ℝ)).map (algebraMap ℝ ℂ) =
          A.map (algebraMap ℝ ℂ) - (γ : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
        ext a b; simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.smul_apply,
          Matrix.one_apply, smul_eq_mul, map_sub, map_mul]
        split_ifs <;> simp
      rw [hM, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]
    rw [hentry] at hi; linear_combination -hi
  have hroot : (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot (μ + (γ : ℂ)) := by
    rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨v, hv, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.scalar_apply]
    ext i; have hi := congrFun hAeig i
    simp only [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      at hi ⊢
    rw [hi, sub_self]
  simpa using hspec (μ + (γ : ℂ)) hroot

private lemma briotBouquet_extend_eqOn {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {r₀ C α T₁ T₂ M : ℝ} (hT₁_pos : 0 < T₁) (hT₁_T₂ : T₁ < T₂) (hT₂_M : T₂ < M)
    (hC : 0 ≤ C) {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf_lip : ∀ {R : ℝ}, 0 ≤ R → R < r₀ → ∀ y₁ ∈ closedBall 0 R, ∀ y₂ ∈ closedBall 0 R,
      ‖f y₁ - f y₂‖ ≤ (C * R ^ α) * ‖y₁ - y₂‖)
    {y y' : ℝ → (Fin m → ℝ)} (hy_cd : ContDiffOn ℝ 1 y (Ioo 0 M))
    (hy'_cd : ContDiffOn ℝ 1 y' (Ioo 0 M))
    (hy_ode : ∀ s ∈ Ioo 0 M, s • deriv y s = A.mulVec (y s) + f (y s))
    (hy'_ode : ∀ s ∈ Ioo 0 M, s • deriv y' s = A.mulVec (y' s) + f (y' s))
    (hy_bd : ∀ s ∈ Icc T₁ T₂, ‖y s‖ ≤ r₀ / 2) (hr₀ : 0 < r₀) (hy_eq : y' T₁ = y T₁) :
    EqOn y' y (Icc T₁ T₂) := by
  let A_clm := LinearMap.toContinuousLinearMap A.mulVecLin
  let E_set : Set ℝ := {b ∈ Icc T₁ T₂ | EqOn y' y (Icc T₁ b)}
  have hE_ne : E_set.Nonempty := ⟨T₁, ⟨le_rfl, hT₁_T₂.le⟩, fun s hs ↦ by
    obtain rfl : s = T₁ := le_antisymm hs.2 hs.1; exact hy_eq⟩
  have hE_bdd : BddAbove E_set := bddAbove_Icc.mono fun _ hb ↦ hb.1
  have hb_mem : sSup E_set ∈ Icc T₁ T₂ :=
    ⟨le_csSup hE_bdd ⟨⟨le_rfl, hT₁_T₂.le⟩, fun s hs ↦ by
      obtain rfl : s = T₁ := le_antisymm hs.2 hs.1; exact hy_eq⟩,
      csSup_le hE_ne fun _ hb ↦ hb.1.2⟩
  have hIcc_Ioo : Icc T₁ T₂ ⊆ Ioo 0 M := fun _ hs ↦ ⟨hT₁_pos.trans_le hs.1, hs.2.trans_lt hT₂_M⟩
  have hb_eq : EqOn y' y (Icc T₁ (sSup E_set)) := by
    rcases eq_or_lt_of_le hb_mem.1 with h_eq | hb_gt
    · intro s hs; rw [← h_eq] at hs; obtain rfl : s = T₁ := le_antisymm hs.2 hs.1; exact hy_eq
    · refine eqOn_Icc_of_eqOn_Ico hb_gt
        (hy'_cd.continuousOn.mono ((Icc_subset_Icc_right hb_mem.2).trans hIcc_Ioo))
        (hy_cd.continuousOn.mono ((Icc_subset_Icc_right hb_mem.2).trans hIcc_Ioo)) fun s hs ↦ ?_
      obtain ⟨c, hc, hsc⟩ := exists_lt_of_lt_csSup hE_ne hs.2; exact hc.2 ⟨hs.1, hsc.le⟩
  have hb_eq_T₂ : sSup E_set = T₂ := by
    by_contra hne
    have hb_lt : sSup E_set < T₂ := lt_of_le_of_ne hb_mem.2 hne
    have hy'_cont : ContinuousWithinAt y' (Icc (sSup E_set) T₂) (sSup E_set) :=
      (hy'_cd.continuousOn _ (hIcc_Ioo hb_mem)).mono ((Icc_subset_Icc_left hb_mem.1).trans hIcc_Ioo)
    obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hy'_cont.tendsto (r₀ / 4)
      (by linarith)
    let b' : ℝ := min T₂ (sSup E_set + η / 2)
    have hb_lt_b' : sSup E_set < b' := lt_min hb_lt (by linarith)
    have hb'_le : b' ≤ T₂ := min_le_left _ _
    let R := 3 / 4 * r₀
    have hR_lt : R < r₀ := by dsimp only [R]; linarith
    have hR_nn : 0 ≤ R := by dsimp only [R]; linarith
    have hball_b' : ∀ s ∈ Icc (sSup E_set) b', y' s ∈ closedBall (0 : Fin m → ℝ) R ∧
        y s ∈ closedBall (0 : Fin m → ℝ) R := by
      intro s hs
      refine ⟨mem_closedBall_zero_iff.mpr ?_, mem_closedBall_zero_iff.mpr
        ((hy_bd s ⟨hb_mem.1.trans hs.1, hs.2.trans hb'_le⟩).trans (by dsimp only [R]; linarith))⟩
      have hd : dist (y' s) (y' (sSup E_set)) < r₀ / 4 := hη ⟨hs.1, hs.2.trans hb'_le⟩ (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1)]
        exact lt_of_le_of_lt (sub_le_sub_right (hs.2.trans (min_le_right _ _)) _) (by linarith))
      rw [hb_eq ⟨hb_mem.1, le_rfl⟩] at hd
      calc ‖y' s‖ = ‖(y' s - y (sSup E_set)) + y (sSup E_set)‖ := by abel_nf
        _ ≤ ‖y' s - y (sSup E_set)‖ + ‖y (sSup E_set)‖ := norm_add_le _ _
        _ ≤ r₀ / 4 + r₀ / 2 := add_le_add (by rw [← dist_eq_norm]; exact hd.le) (hy_bd _ hb_mem)
        _ = R := by dsimp only [R]; ring
    let K_gr := T₁⁻¹ * (‖A_clm‖ + C * R ^ α)
    have hdiff_gr : ∀ s ∈ Icc (sSup E_set) b', ‖deriv y' s - deriv y s‖ ≤ K_gr * ‖y' s - y s‖ := by
      intro s hs
      have hs_Ioo := hIcc_Ioo ⟨hb_mem.1.trans hs.1, hs.2.trans hb'_le⟩
      have hdeq : deriv y' s - deriv y s = s⁻¹ • (A_clm (y' s - y s) + (f (y' s) - f (y s))) := by
        have h1 := congrArg (s⁻¹ • ·) (hy'_ode s hs_Ioo)
        have h2 := congrArg (s⁻¹ • ·) (hy_ode s hs_Ioo)
        rw [smul_smul, inv_mul_cancel₀ hs_Ioo.1.ne', one_smul] at h1 h2
        change deriv y' s = s⁻¹ • (A_clm (y' s) + f (y' s)) at h1
        change deriv y s = s⁻¹ • (A_clm (y s) + f (y s)) at h2
        rw [h1, h2, ← smul_sub, map_sub]; abel_nf
      rw [hdeq, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hs_Ioo.1).le]
      have hnorm : ‖A_clm (y' s - y s) + (f (y' s) - f (y s))‖ ≤
          (‖A_clm‖ + C * R ^ α) * ‖y' s - y s‖ := (norm_add_le _ _).trans (by
        calc ‖A_clm (y' s - y s)‖ + ‖f (y' s) - f (y s)‖
            ≤ ‖A_clm‖ * ‖y' s - y s‖ + (C * R ^ α) * ‖y' s - y s‖ := add_le_add
                (A_clm.le_opNorm _) (hf_lip hR_nn hR_lt _ (hball_b' s hs).1 _ (hball_b' s hs).2)
          _ = _ := by ring)
      calc s⁻¹ * ‖A_clm (y' s - y s) + (f (y' s) - f (y s))‖
          ≤ s⁻¹ * ((‖A_clm‖ + C * R ^ α) * ‖y' s - y s‖) :=
            mul_le_mul_of_nonneg_left hnorm (inv_pos.mpr hs_Ioo.1).le
        _ ≤ T₁⁻¹ * ((‖A_clm‖ + C * R ^ α) * ‖y' s - y s‖) := by gcongr; exact hb_mem.1.trans hs.1
        _ = K_gr * ‖y' s - y s‖ := by dsimp only [K_gr]; ring
    have hzero := TauCeti.eq_zero_of_norm_deriv_le_mul_norm_self_of_mem_Icc (a := sSup E_set)
      (b := b') (f := fun s ↦ y' s - y s) (f' := fun s ↦ deriv y' s - deriv y s) (K := K_gr)
      (c := sSup E_set) (fun s hs ↦ by
        have hs_Ioo := hIcc_Ioo ⟨hb_mem.1.trans hs.1, hs.2.trans hb'_le⟩
        exact (((hy'_cd.differentiableOn one_ne_zero s hs_Ioo).differentiableAt
          (isOpen_Ioo.mem_nhds hs_Ioo)).hasDerivAt.sub
          ((hy_cd.differentiableOn one_ne_zero s hs_Ioo).differentiableAt
            (isOpen_Ioo.mem_nhds hs_Ioo)).hasDerivAt).hasDerivWithinAt)
      hdiff_gr ⟨le_rfl, hb_lt_b'.le⟩ (sub_eq_zero.mpr (hb_eq ⟨hb_mem.1, le_rfl⟩))
    exact absurd (le_csSup hE_bdd ⟨⟨hb_mem.1.trans hb_lt_b'.le, hb'_le⟩, fun s hs ↦ by
      rcases le_or_gt s (sSup E_set) with hsb | hsb
      · exact hb_eq ⟨hs.1, hsb⟩
      · exact sub_eq_zero.mp (hzero s ⟨hsb.le, hs.2⟩)⟩) hb_lt_b'.not_ge
  exact fun s hs ↦ hb_eq ⟨hs.1, hb_eq_T₂ ▸ hs.2⟩

private lemma briotBouquet_exists {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) {γ r₀ C α : ℝ}
    (hγ : 0 < γ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hα : 0 < α) {y₀ : Fin m → ℝ}
    (hy₀ : A.mulVec y₀ = γ • y₀)
    (hspec : ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ γ)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} (hf_cd : ContDiffOn ℝ 1 f (ball 0 r₀)) (hf0 : f 0 = 0)
    (hf_bd : ∀ y ∈ ball 0 r₀, ‖fderiv ℝ f y‖ ≤ C * ‖y‖ ^ α) :
    ∃ (T K_B M ε : ℝ) (ψ : ℝ → Fin m → ℝ),
      0 < T ∧ T < 1 ∧ 0 < K_B ∧ 0 < M ∧ ε = α * γ / 2 ∧
      (∀ t ≥ 0, ‖NormedSpace.exp (t • LinearMap.toContinuousLinearMap
        (A - γ • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVecLin)‖ ≤ K_B * (1 + t) ^ m) ∧
      (∀ t ≥ 0, (1 + t) ^ m ≤ M * Real.exp (ε * t)) ∧
      T ^ γ * (‖y₀‖ + 1) ≤ r₀ / 2 ∧
      (K_B * M * (C * (‖y₀‖ + 1) ^ α) / ε) * T ^ (2 * ε) ≤ 1 / 2 ∧
      ContinuousOn ψ (Icc 0 T) ∧ ψ 0 = 0 ∧ (∀ s ∈ Icc 0 T, ‖ψ s‖ ≤ 1) ∧
      let y : ℝ → (Fin m → ℝ) := fun x ↦ x ^ γ • (y₀ + ψ x)
      ContDiffOn ℝ 1 y (Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 T, HasDerivAt y (x⁻¹ • (A.mulVec (y x) + f (y x))) x) ∧
      (∀ x ∈ Ioo 0 T, x • deriv y x = A.mulVec (y x) + f (y x)) ∧
      Tendsto (fun x : ℝ ↦ x ^ (-γ) • y x) (𝓝[>] 0) (𝓝 y₀) := by
  classical
  obtain ⟨hf_norm, hf_lip⟩ := rpow_fderiv_lip_bounds hr₀ hC hα hf_cd hf0 hf_bd
  let B := A - γ • (1 : Matrix (Fin m) (Fin m) ℝ)
  let B_clm := LinearMap.toContinuousLinearMap B.mulVecLin
  obtain ⟨K_B, hK_B, hB_bd⟩ := exists_norm_exp_smul_le_pow B (charpoly_sub_smul_re_nonpos A hspec)
  let ε : ℝ := α * γ / 2; have hε : 0 < ε := by positivity
  obtain ⟨M, hM, hM_bd⟩ := exists_one_add_pow_le_exp_mul m hε
  let R₀ : ℝ := ‖y₀‖ + 1; have hR₀_ge : 1 ≤ R₀ := by dsimp only [R₀]; linarith [norm_nonneg y₀]
  let K_self : ℝ := C * R₀ ^ (α + 1); let K_lip : ℝ := C * R₀ ^ α
  have hK_self_nn : 0 ≤ K_self := by positivity
  have hK_lip_le : K_lip ≤ K_self :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR₀_ge (by linarith)) hC
  have hT_ex : ∃ T ∈ Ioo (0 : ℝ) 1, T ^ γ * R₀ ≤ r₀ / 2 ∧
      (K_B * M * K_self / ε) * T ^ (2 * ε) ≤ 1 / 2 := by
    have hlim_rpow : Tendsto (fun t : ℝ ↦ t ^ γ) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ t ^ γ) := continuous_id.rpow_const fun _ ↦ Or.inr hγ.le
      simpa [Real.zero_rpow hγ.ne'] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have hlim_c : Tendsto (fun t : ℝ ↦ (K_B * M * K_self / ε) * t ^ (2 * ε)) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ (K_B * M * K_self / ε) * t ^ (2 * ε)) :=
        continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))
      simpa [Real.zero_rpow (by positivity : 2 * ε ≠ 0)] using
        (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (Filter.Eventually.and (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      (Iio_mem_nhds one_pos))) (Filter.Eventually.and ((hlim_rpow.mul_const R₀).eventually
      (by rw [zero_mul]; exact Iic_mem_nhds (half_pos hr₀)))
      (hlim_c.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))))).exists
  obtain ⟨T, ⟨hT_pos, hT_lt_1⟩, hT_ball, hT_con⟩ := hT_ex
  have hT_lip : (K_B * M * K_lip / ε) * T ^ (2 * ε) ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (by gcongr) (Real.rpow_nonneg hT_pos.le _)).trans hT_con
  let Y := anchoredClosedBall T hT_pos.le (0 : Fin m → ℝ) 1
  have hY_ne : Nonempty Y := anchoredClosedBall_nonempty T hT_pos.le 0 zero_le_one
  have hY_cs : CompleteSpace Y := (anchoredClosedBall_isClosed T hT_pos.le 0 1).completeSpace_coe
  have hψ_ball : ∀ (ψ : Y) {s : ℝ}, s ∈ Ioc 0 T →
      s ^ γ • (y₀ + extIcc hT_pos.le ψ.1 s) ∈ closedBall (0 : Fin m → ℝ) (s ^ γ * R₀) := by
    intro ψ s hs; rw [mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    refine mul_le_mul_of_nonneg_left ((norm_add_le y₀ _).trans ?_) (Real.rpow_nonneg hs.1.le _)
    have h1 : ‖extIcc hT_pos.le ψ.1 s‖ ≤ 1 := by
      rw [extIcc_eq_of_mem hT_pos.le ψ.1 (Ioc_subset_Icc_self hs)]
      simpa [dist_zero_right] using ((mem_anchoredClosedBall_iff zero_le_one).mp ψ.2).2
        ⟨s, Ioc_subset_Icc_self hs⟩
    linarith
  have hR_lt : ∀ {s : ℝ}, s ∈ Ioc 0 T → s ^ γ * R₀ < r₀ := fun {s} hs ↦
    calc s ^ γ * R₀ ≤ T ^ γ * R₀ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.1.le hs.2 hγ.le) (by positivity)
      _ ≤ r₀ / 2 := hT_ball
      _ < r₀ := half_lt_self hr₀
  let g_ψ : Y → ℝ → (Fin m → ℝ) := fun ψ s ↦
    s ^ (-γ - 1) • f (s ^ γ • (y₀ + extIcc hT_pos.le ψ.1 s))
  have hg_props : ∀ ψ : Y, ContinuousOn (g_ψ ψ) (Ioc 0 T) ∧
      ∀ s ∈ Ioc 0 T, ‖g_ψ ψ s‖ ≤ K_self * s ^ (2 * ε - 1) := fun ψ ↦
    ⟨(continuousOn_id.rpow_const fun (s : ℝ) (hs : s ∈ Ioc 0 T) ↦ Or.inl hs.1.ne').smul
      (hf_cd.continuousOn.comp ((continuousOn_id.rpow_const
        fun (s : ℝ) (hs : s ∈ Ioc 0 T) ↦ Or.inl hs.1.ne').smul
        (continuousOn_const.add (continuous_extIcc hT_pos.le ψ.1).continuousOn))
        fun s hs ↦ closedBall_subset_ball (hR_lt hs) (hψ_ball ψ hs)), fun s hs ↦ by
      have hu := hψ_ball ψ hs; rw [mem_closedBall_zero_iff] at hu
      have hnorm := hf_norm _ (closedBall_subset_ball (hR_lt hs) (hψ_ball ψ hs))
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      calc s ^ (-γ - 1) * ‖f (s ^ γ • (y₀ + extIcc hT_pos.le ψ.1 s))‖
          ≤ s ^ (-γ - 1) * (C * (s ^ γ * R₀) ^ (α + 1)) :=
            mul_le_mul_of_nonneg_left (hnorm.trans (mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow (norm_nonneg _) hu (by linarith)) hC))
              (Real.rpow_nonneg hs.1.le _)
        _ = K_self * s ^ (2 * ε - 1) := by
            rw [Real.mul_rpow (Real.rpow_nonneg hs.1.le _) (by positivity), ← Real.rpow_mul hs.1.le]
            calc s ^ (-γ - 1) * (C * (s ^ (γ * (α + 1)) * R₀ ^ (α + 1)))
                = (C * R₀ ^ (α + 1)) * (s ^ (-γ - 1) * s ^ (γ * (α + 1))) := by ring
              _ = K_self * s ^ (2 * ε - 1) := by
                  rw [← Real.rpow_add hs.1]; dsimp only [K_self, ε]; congr 2; ring⟩
  let 𝒯_fun : Y → ℝ → (Fin m → ℝ) := fun ψ x ↦ if x = 0 then 0 else
    ∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (g_ψ ψ s)
  have h𝒯_int (ψ : Y) (x : ℝ) (hx : x ∈ Ioc 0 T) :=
    duhamelSingular_int B_clm hT_lt_1 hK_B hM hε hB_bd hM_bd
      (hg_props ψ).1 (hg_props ψ).2 hx
  have h𝒯_cd (ψ : Y) := duhamelSingular_cont_deriv B_clm hT_pos hT_lt_1 hK_B hM hε hK_self_nn
    hB_bd hM_bd (hg_props ψ).1 (hg_props ψ).2
  let 𝒯 : Y → Y := fun ψ ↦
    ⟨⟨(Icc 0 T).domRestrict (𝒯_fun ψ), continuousOn_iff_continuous_domRestrict.mp (h𝒯_cd ψ).1⟩,
      (mem_anchoredClosedBall_iff zero_le_one).mpr ⟨by simp [𝒯_fun], fun x ↦ by
        rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
        · simp [𝒯_fun, hx0.symm]
        · simp only [ContinuousMap.coe_mk, domRestrict_apply, 𝒯_fun, hx_pos.ne', ↓reduceIte,
            mem_closedBall_zero_iff]
          calc ‖∫ s in (0 : ℝ)..x.1,
                NormedSpace.exp ((Real.log x.1 - Real.log s) • B_clm) (g_ψ ψ s)‖
              ≤ (K_B * M * K_self / ε) * x.1 ^ (2 * ε) := (h𝒯_int ψ x.1 ⟨hx_pos, x.2.2⟩).2.2.2
            _ ≤ (K_B * M * K_self / ε) * T ^ (2 * ε) := by gcongr; exact x.2.2
            _ ≤ 1 := hT_con.trans (by norm_num)⟩⟩
  have h𝒯_con : ContractingWith (1 / 2 : ℝ≥0) 𝒯 := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ψ₁ ψ₂ ↦ ?_⟩
    rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro x; rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
    · have hx0' : (x : ℝ) = 0 := hx0.symm
      simp only [𝒯, ContinuousMap.coe_mk, domRestrict_apply, 𝒯_fun, hx0', ↓reduceIte, dist_self]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (dist_nonneg (x := ψ₁) (y := ψ₂))
    · simp only [𝒯, ContinuousMap.coe_mk, domRestrict_apply, 𝒯_fun, hx_pos.ne', ↓reduceIte,
        dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      let gd : ℝ → (Fin m → ℝ) := fun s ↦ g_ψ ψ₁ s - g_ψ ψ₂ s
      have hgd_bd : ∀ s ∈ Ioc 0 T, ‖gd s‖ ≤ (K_lip * dist ψ₁ ψ₂) * s ^ (2 * ε - 1) := fun s hs ↦ by
        have hlip := hf_lip (mul_nonneg (Real.rpow_nonneg hs.1.le _) (by positivity))
          (hR_lt hs) _ (hψ_ball ψ₁ hs) _ (hψ_ball ψ₂ hs)
        have hdiff_s : ‖extIcc hT_pos.le ψ₁.1 s - extIcc hT_pos.le ψ₂.1 s‖ ≤ dist ψ₁ ψ₂ := by
          rw [extIcc_eq_of_mem hT_pos.le ψ₁.1 (Ioc_subset_Icc_self hs),
            extIcc_eq_of_mem hT_pos.le ψ₂.1 (Ioc_subset_Icc_self hs), ← dist_eq_norm]
          exact ContinuousMap.dist_apply_le_dist (f := ψ₁.1) (g := ψ₂.1)
            ⟨s, Ioc_subset_Icc_self hs⟩
        rw [← smul_sub, add_sub_add_left_eq_sub, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)] at hlip
        dsimp only [gd, g_ψ]; rw [← smul_sub, norm_smul,
          Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
        have h1 := mul_le_mul_of_nonneg_left hlip (Real.rpow_nonneg hs.1.le (-γ - 1))
        have h2 : s ^ (-γ - 1) * (C * (s ^ γ * R₀) ^ α *
              (s ^ γ * ‖extIcc hT_pos.le ψ₁.1 s - extIcc hT_pos.le ψ₂.1 s‖)) ≤
            s ^ (-γ - 1) * (C * (s ^ γ * R₀) ^ α * (s ^ γ * dist ψ₁ ψ₂)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdiff_s
            (Real.rpow_nonneg hs.1.le _)) (mul_nonneg hC (Real.rpow_nonneg
            (mul_nonneg (Real.rpow_nonneg hs.1.le _) (by positivity)) _)))
            (Real.rpow_nonneg hs.1.le _)
        refine (h1.trans h2).trans_eq ?_
        rw [Real.mul_rpow (Real.rpow_nonneg hs.1.le _) (by positivity), ← Real.rpow_mul hs.1.le]
        calc s ^ (-γ - 1) * (C * (s ^ (γ * α) * R₀ ^ α) * (s ^ γ * dist ψ₁ ψ₂))
            = (K_lip * dist ψ₁ ψ₂) * (s ^ (-γ - 1) * s ^ (γ * α) * s ^ γ) := by
                dsimp only [K_lip]; ring
          _ = (K_lip * dist ψ₁ ψ₂) * s ^ (2 * ε - 1) := by
                rw [← Real.rpow_add hs.1, ← Real.rpow_add hs.1]; dsimp only [ε]; congr 2; ring
      have hgd_int := duhamelSingular_int B_clm hT_lt_1 hK_B hM hε hB_bd hM_bd
        ((hg_props ψ₁).1.sub (hg_props ψ₂).1) hgd_bd ⟨hx_pos, x.2.2⟩
      have hsub_eq :
          (∫ s in (0 : ℝ)..x.1, NormedSpace.exp ((Real.log x.1 - Real.log s) • B_clm) (g_ψ ψ₁ s)) -
            (∫ s in (0 : ℝ)..x.1,
              NormedSpace.exp ((Real.log x.1 - Real.log s) • B_clm) (g_ψ ψ₂ s)) =
            ∫ s in (0 : ℝ)..x.1,
              NormedSpace.exp ((Real.log x.1 - Real.log s) • B_clm) (gd s) := by
        rw [← intervalIntegral.integral_sub (h𝒯_int ψ₁ x.1 ⟨hx_pos, x.2.2⟩).2.1
          (h𝒯_int ψ₂ x.1 ⟨hx_pos, x.2.2⟩).2.1]
        exact intervalIntegral.integral_congr fun s _ ↦ (map_sub _ _ _).symm
      rw [hsub_eq]
      calc ‖∫ s in (0 : ℝ)..x.1, NormedSpace.exp ((Real.log x.1 - Real.log s) • B_clm) (gd s)‖
          ≤ (K_B * M * (K_lip * dist ψ₁ ψ₂) / ε) * x.1 ^ (2 * ε) := hgd_int.2.2.2
        _ ≤ ((K_B * M * K_lip / ε) * T ^ (2 * ε)) * dist ψ₁ ψ₂ := by
            have := Real.rpow_le_rpow hx_pos.le x.2.2 (by positivity : 0 ≤ 2 * ε)
            calc (K_B * M * (K_lip * dist ψ₁ ψ₂) / ε) * x.1 ^ (2 * ε)
                = ((K_B * M * K_lip / ε) * x.1 ^ (2 * ε)) * dist ψ₁ ψ₂ := by ring
              _ ≤ ((K_B * M * K_lip / ε) * T ^ (2 * ε)) * dist ψ₁ ψ₂ := by gcongr
        _ ≤ (1 / 2 : ℝ) * dist ψ₁ ψ₂ := by gcongr
  let ψ₀ : Y := h𝒯_con.fixedPoint 𝒯
  let ψ : ℝ → (Fin m → ℝ) := extIcc hT_pos.le ψ₀.1
  have hψ_cont : ContinuousOn ψ (Icc 0 T) := (continuous_extIcc hT_pos.le ψ₀.1).continuousOn
  have hψ0 : ψ 0 = 0 := by
    dsimp only [ψ]; rw [extIcc_eq_of_mem hT_pos.le ψ₀.1 ⟨le_rfl, hT_pos.le⟩]
    exact ((mem_anchoredClosedBall_iff zero_le_one).mp ψ₀.2).1
  have hψ_eq : EqOn ψ (𝒯_fun ψ₀) (Icc 0 T) := fun x hx ↦ by
    have hpt := congrArg (fun v : Y ↦ v.1 ⟨x, hx⟩) h𝒯_con.fixedPoint_isFixedPt
    simp only [𝒯, ContinuousMap.coe_mk, domRestrict_apply] at hpt
    dsimp only [ψ]; rw [extIcc_eq_of_mem hT_pos.le ψ₀.1 hx, ← hpt]
  have hψ_deriv : ∀ x ∈ Ioo 0 T, HasDerivAt ψ (x⁻¹ • B_clm (ψ x) + g_ψ ψ₀ x) x := by
    intro x hx
    have hd := ((h𝒯_cd ψ₀).2 x hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun s hs ↦ hψ_eq (Ioo_subset_Icc_self hs))
    change HasDerivAt ψ (x⁻¹ • B_clm (𝒯_fun ψ₀ x) + g_ψ ψ₀ x) x at hd
    rwa [← hψ_eq (Ioo_subset_Icc_self hx)] at hd
  let y : ℝ → (Fin m → ℝ) := fun x ↦ x ^ γ • (y₀ + ψ x)
  have hy_ode : ∀ x ∈ Ioo 0 T, HasDerivAt y (x⁻¹ • (A.mulVec (y x) + f (y x))) x := by
    intro x hx
    refine ((Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).smul
      ((hasDerivAt_const x y₀).add (hψ_deriv x hx))).congr_deriv ?_
    have h1 : x * x ^ (γ - 1) = x ^ γ := by
      calc x * x ^ (γ - 1) = x ^ (1 : ℝ) * x ^ (γ - 1) := by rw [Real.rpow_one]
        _ = x ^ (1 + (γ - 1)) := (Real.rpow_add hx.1 1 (γ - 1)).symm
        _ = x ^ γ := by ring_nf
    have h2 : x ^ γ * x ^ (-γ - 1) = x⁻¹ := by
      calc x ^ γ * x ^ (-γ - 1) = x ^ (γ + (-γ - 1)) := (Real.rpow_add hx.1 γ (-γ - 1)).symm
        _ = x ^ (-1 : ℝ) := by ring_nf
        _ = x⁻¹ := Real.rpow_neg_one x
    have hB_psi : B_clm (ψ x) = A.mulVec (ψ x) - γ • ψ x := by
      change (A - γ • 1).mulVec (ψ x) = _; rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec]
    have hg_eq : g_ψ ψ₀ x = x ^ (-γ - 1) • f (y x) := rfl
    have hpow_g : γ * x ^ (γ - 1) = x⁻¹ * (γ * x ^ γ) := by
      rw [← h1]; field_simp [hx.1.ne']
    simp only [zero_add, Pi.add_apply, hg_eq, smul_add, smul_smul, h2, hB_psi, hpow_g]
    ext i; simp only [y, Matrix.mulVec_smul, Matrix.mulVec_add, hy₀, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]; ring
  have hy_cd : ContDiffOn ℝ 1 y (Ioo 0 T) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hy_ode x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    have hy_c : ContinuousOn y (Ioo 0 T) :=
      (continuousOn_id.rpow_const fun (x : ℝ) (hx : x ∈ Ioo 0 T) ↦ Or.inl hx.1.ne').smul
        (continuousOn_const.add (hψ_cont.mono Ioo_subset_Icc_self))
    have hf_c := hf_cd.continuousOn.comp hy_c fun x hx ↦
      closedBall_subset_ball (hR_lt (Ioo_subset_Ioc_self hx)) (hψ_ball ψ₀ (Ioo_subset_Ioc_self hx))
    have hA_c := (LinearMap.toContinuousLinearMap A.mulVecLin).continuous.continuousOn.comp hy_c
      (mapsTo_univ _ _)
    exact (((continuousOn_id (α := ℝ)).inv₀ fun (x : ℝ) (hx : x ∈ Ioo 0 T) ↦ hx.1.ne').smul
      (hA_c.add hf_c)).congr fun x hx ↦ (hy_ode x hx).deriv
  refine ⟨T, K_B, M, ε, ψ, hT_pos, hT_lt_1, hK_B, hM, rfl, hB_bd, hM_bd, hT_ball, hT_lip,
    hψ_cont, hψ0, fun s hs ↦ ?_, hy_cd, hy_ode, fun x hx ↦ ?_, ?_⟩
  · dsimp only [ψ]; rw [extIcc_eq_of_mem hT_pos.le ψ₀.1 hs]
    simpa [dist_zero_right] using ((mem_anchoredClosedBall_iff zero_le_one).mp ψ₀.2).2 ⟨s, hs⟩
  · rw [(hy_ode x hx).deriv, smul_smul, mul_inv_cancel₀ hx.1.ne', one_smul]
  · have hlim_ψ : Tendsto ψ (𝓝[>] 0) (𝓝 0) := by
      rw [← hψ0]
      exact (hψ_cont 0 ⟨le_rfl, hT_pos.le⟩).tendsto.mono_left (nhdsWithin_le_iff.mpr
        (Filter.Eventually.mono (inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds hT_pos))) fun _ hs ↦ ⟨hs.1.le, hs.2.le⟩))
    have hev : (fun x : ℝ ↦ y₀ + ψ x) =ᶠ[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-γ) • y x) :=
      Filter.eventually_of_mem self_mem_nhdsWithin fun x hx ↦ by
        dsimp only [y]; rw [smul_smul, ← Real.rpow_add hx, neg_add_cancel, Real.rpow_zero, one_smul]
    have hlim_sum : Tendsto (fun x : ℝ ↦ y₀ + ψ x) (𝓝[>] 0) (𝓝 y₀) := by
      simpa only [add_zero] using tendsto_const_nhds.add hlim_ψ
    exact hlim_sum.congr' hev

private lemma briotBouquet_unique_small {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {γ r₀ C α T K_B M ε T' T₁ : ℝ} (hγ : 0 < γ) (hr₀ : 0 < r₀) (hC : 0 ≤ C) (hα : 0 < α)
    (hK_B : 0 < K_B) (hM : 0 < M) (hε_eq : ε = α * γ / 2)
    (hT₁_pos : 0 < T₁) (hT₁_lt_M : T₁ < min T T') (hT₁_lt_T : T₁ < T) (hT₁_lt_1 : T₁ < 1)
    {y₀ : Fin m → ℝ}
    (hspec : ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ γ)
    (hB_bd : ∀ t ≥ 0, ‖NormedSpace.exp (t • LinearMap.toContinuousLinearMap
      (A - γ • (1 : Matrix (Fin m) (Fin m) ℝ)).mulVecLin)‖ ≤ K_B * (1 + t) ^ m)
    (hM_bd : ∀ t ≥ 0, (1 + t) ^ m ≤ M * Real.exp (ε * t))
    (hT_ball : T ^ γ * (‖y₀‖ + 1) ≤ r₀ / 2)
    (hT_lip : (K_B * M * (C * (‖y₀‖ + 1) ^ α) / ε) * T ^ (2 * ε) ≤ 1 / 2)
    {f : (Fin m → ℝ) → (Fin m → ℝ)} (hf_cd : ContDiffOn ℝ 1 f (ball 0 r₀))
    (hf_lip : ∀ {R : ℝ}, 0 ≤ R → R < r₀ → ∀ y₁ ∈ closedBall 0 R, ∀ y₂ ∈ closedBall 0 R,
      ‖f y₁ - f y₂‖ ≤ (C * R ^ α) * ‖y₁ - y₂‖)
    {ψ y y' : ℝ → (Fin m → ℝ)} (hy_def : y = fun x ↦ x ^ γ • (y₀ + ψ x))
    (hψ_bd : ∀ s ∈ Icc 0 T, ‖ψ s‖ ≤ 1) (hy_cd : ContDiffOn ℝ 1 y (Ioo 0 T))
    (hy_ode : ∀ x ∈ Ioo 0 T, HasDerivAt y (x⁻¹ • (A.mulVec (y x) + f (y x))) x)
    (hy_lim : Tendsto (fun x : ℝ ↦ x ^ (-γ) • y x) (𝓝[>] 0) (𝓝 y₀))
    (hy'_cd : ContDiffOn ℝ 1 y' (Ioo 0 T'))
    (hy'_eq : ∀ x ∈ Ioo 0 T', x • deriv y' x = A.mulVec (y' x) + f (y' x))
    (hy'_lim : Tendsto (fun x : ℝ ↦ x ^ (-γ) • y' x) (𝓝[>] 0) (𝓝 y₀))
    (hy'_near : ∀ s ∈ Ioc 0 T₁, ‖s ^ (-γ) • y' s - y₀‖ ≤ 1) :
    EqOn y' y (Ioc 0 T₁) := by
  let B := A - γ • (1 : Matrix (Fin m) (Fin m) ℝ)
  let B_clm := LinearMap.toContinuousLinearMap B.mulVecLin
  let R₀ : ℝ := ‖y₀‖ + 1; let K_lip : ℝ := C * R₀ ^ α
  have hε : 0 < ε := by rw [hε_eq]; positivity
  have hB_spec := charpoly_sub_smul_re_nonpos A hspec
  have hR_lt : ∀ {s : ℝ}, s ∈ Ioc 0 T → s ^ γ * R₀ < r₀ := fun {s} hs ↦
    calc s ^ γ * R₀ ≤ T ^ γ * R₀ :=
          mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hs.1.le hs.2 hγ.le) (by positivity)
      _ ≤ r₀ / 2 := hT_ball
      _ < r₀ := half_lt_self hr₀
  have hy_ball : ∀ {s : ℝ}, s ∈ Ioc 0 T → y s ∈ closedBall (0 : Fin m → ℝ) (s ^ γ * R₀) := by
    intro s hs; rw [hy_def, mem_closedBall_zero_iff, norm_smul,
      Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    exact mul_le_mul_of_nonneg_left ((norm_add_le y₀ _).trans
      (by linarith [hψ_bd s (Ioc_subset_Icc_self hs)])) (Real.rpow_nonneg hs.1.le _)
  have hy'_ball_T₁ : ∀ s ∈ Ioc 0 T₁, y' s ∈ closedBall (0 : Fin m → ℝ) (s ^ γ * R₀) := by
    intro s hs; rw [mem_closedBall_zero_iff]
    have h2 : ‖s ^ (-γ) • y' s‖ ≤ R₀ := by
      calc ‖s ^ (-γ) • y' s‖ = ‖y₀ + (s ^ (-γ) • y' s - y₀)‖ := by abel_nf
        _ ≤ ‖y₀‖ + ‖s ^ (-γ) • y' s - y₀‖ := norm_add_le _ _
        _ ≤ R₀ := by dsimp only [R₀]; linarith [hy'_near s hs]
    calc ‖y' s‖ = ‖s ^ γ • (s ^ (-γ) • y' s)‖ := by
          rw [smul_smul, ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, one_smul]
      _ = s ^ γ * ‖s ^ (-γ) • y' s‖ := by
          rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
      _ ≤ s ^ γ * R₀ := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hs.1.le _)
  let d : ℝ → (Fin m → ℝ) := fun s ↦ s ^ (-γ) • (y' s - y s)
  let gd : ℝ → (Fin m → ℝ) := fun s ↦ s ^ (-γ - 1) • (f (y' s) - f (y s))
  have hd_lim : Tendsto d (𝓝[>] 0) (𝓝 0) := by
    simpa [d, smul_sub, sub_self] using hy'_lim.sub hy_lim
  have hd_bd : ∀ s ∈ Ioc 0 T₁, ‖d s‖ ≤ 2 := fun s hs ↦ by
    have hys : s ^ (-γ) • y s = y₀ + ψ s := by
      rw [hy_def]; dsimp only
      rw [smul_smul, ← Real.rpow_add hs.1, neg_add_cancel, Real.rpow_zero, one_smul]
    have h2 : ‖s ^ (-γ) • y s - y₀‖ ≤ 1 := by
      rw [hys, add_sub_cancel_left]; exact hψ_bd s ⟨hs.1.le, hs.2.trans hT₁_lt_T.le⟩
    dsimp only [d]; rw [smul_sub]
    calc ‖s ^ (-γ) • y' s - s ^ (-γ) • y s‖
        = ‖(s ^ (-γ) • y' s - y₀) - (s ^ (-γ) • y s - y₀)‖ := by abel_nf
      _ ≤ ‖s ^ (-γ) • y' s - y₀‖ + ‖s ^ (-γ) • y s - y₀‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := add_le_add (hy'_near s hs) h2
      _ = 2 := by norm_num
  have hd_cont : ContinuousOn d (Ioc 0 T₁) :=
    (continuousOn_id.rpow_const fun (s : ℝ) (hs : s ∈ Ioc 0 T₁) ↦ Or.inl hs.1.ne').smul
      ((hy'_cd.continuousOn.mono fun (s : ℝ) (hs : s ∈ Ioc 0 T₁) ↦
        ⟨hs.1, hs.2.trans_lt (lt_of_lt_of_le hT₁_lt_M (min_le_right _ _))⟩).sub
        (hy_cd.continuousOn.mono fun (s : ℝ) (hs : s ∈ Ioc 0 T₁) ↦
          ⟨hs.1, hs.2.trans_lt hT₁_lt_T⟩))
  have hgd_cont : ContinuousOn gd (Ioc 0 T₁) :=
    (continuousOn_id.rpow_const fun (s : ℝ) (hs : s ∈ Ioc 0 T₁) ↦ Or.inl hs.1.ne').smul
      ((hf_cd.continuousOn.comp (hy'_cd.continuousOn.mono fun (s : ℝ) (hs : s ∈ Ioc 0 T₁) ↦
          ⟨hs.1, hs.2.trans_lt (lt_of_lt_of_le hT₁_lt_M (min_le_right _ _))⟩) fun s hs ↦
        closedBall_subset_ball (hR_lt ⟨hs.1, hs.2.trans hT₁_lt_T.le⟩) (hy'_ball_T₁ s hs)).sub
        (hf_cd.continuousOn.comp (hy_cd.continuousOn.mono fun (s : ℝ) (hs : s ∈ Ioc 0 T₁) ↦
          ⟨hs.1, hs.2.trans_lt hT₁_lt_T⟩) fun s hs ↦ closedBall_subset_ball
          (hR_lt ⟨hs.1, hs.2.trans hT₁_lt_T.le⟩) (hy_ball ⟨hs.1, hs.2.trans hT₁_lt_T.le⟩)))
  have hgd_lip : ∀ {D : ℝ}, 0 ≤ D → (∀ s ∈ Ioc 0 T₁, ‖d s‖ ≤ D) →
      ∀ s ∈ Ioc 0 T₁, ‖gd s‖ ≤ (K_lip * D) * s ^ (2 * ε - 1) := by
    intro D _ hDs s hs
    have hlip := hf_lip (mul_nonneg (Real.rpow_nonneg hs.1.le _) (by positivity))
      (hR_lt ⟨hs.1, hs.2.trans hT₁_lt_T.le⟩) _ (hy'_ball_T₁ s hs) _
      (hy_ball ⟨hs.1, hs.2.trans hT₁_lt_T.le⟩)
    have hdiff_eq : y' s - y s = s ^ γ • d s := by
      dsimp only [d]; rw [smul_smul, ← Real.rpow_add hs.1, add_neg_cancel, Real.rpow_zero, one_smul]
    rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)] at hlip
    dsimp only [gd]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.1.le _)]
    have h1 := mul_le_mul_of_nonneg_left hlip (Real.rpow_nonneg hs.1.le (-γ - 1))
    have h2 : s ^ (-γ - 1) * (C * (s ^ γ * R₀) ^ α * (s ^ γ * ‖d s‖)) ≤
        s ^ (-γ - 1) * (C * (s ^ γ * R₀) ^ α * (s ^ γ * D)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hDs s hs)
        (Real.rpow_nonneg hs.1.le _)) (mul_nonneg hC (Real.rpow_nonneg
          (mul_nonneg (Real.rpow_nonneg hs.1.le _) (by positivity)) _)))
        (Real.rpow_nonneg hs.1.le _)
    refine (h1.trans h2).trans_eq ?_
    rw [Real.mul_rpow (Real.rpow_nonneg hs.1.le _) (by positivity), ← Real.rpow_mul hs.1.le]
    calc s ^ (-γ - 1) * (C * (s ^ (γ * α) * R₀ ^ α) * (s ^ γ * D))
        = (C * R₀ ^ α * D) * (s ^ (-γ - 1) * s ^ (γ * α) * s ^ γ) := by ring
      _ = (K_lip * D) * s ^ (2 * ε - 1) := by
          rw [← Real.rpow_add hs.1, ← Real.rpow_add hs.1, hε_eq]; dsimp only [K_lip]; congr 2; ring
  let Φ : ℝ → (Fin m → ℝ) := fun s ↦ NormedSpace.exp ((-Real.log s) • B_clm) (d s)
  let Φ' : ℝ → (Fin m → ℝ) := fun s ↦ NormedSpace.exp ((-Real.log s) • B_clm) (gd s)
  have hΦ_deriv : ∀ s ∈ Ioc 0 T₁, HasDerivAt Φ (Φ' s) s := by
    intro s hs
    have hs_M : s ∈ Ioo 0 (min T T') := ⟨hs.1, hs.2.trans_lt hT₁_lt_M⟩
    have hy'_d : HasDerivAt y' (s⁻¹ • (A.mulVec (y' s) + f (y' s))) s := by
      have hd := ((hy'_cd.differentiableOn one_ne_zero s ⟨hs_M.1, lt_of_lt_of_le hs_M.2
        (min_le_right _ _)⟩).differentiableAt (isOpen_Ioo.mem_nhds
        ⟨hs_M.1, lt_of_lt_of_le hs_M.2 (min_le_right _ _)⟩)).hasDerivAt
      have hode := hy'_eq s ⟨hs_M.1, lt_of_lt_of_le hs_M.2 (min_le_right _ _)⟩
      rw [← hd.deriv] at hode
      refine hd.congr_deriv ?_; rw [← hode, smul_smul, inv_mul_cancel₀ hs.1.ne', one_smul]
    have hd_d : HasDerivAt d (s⁻¹ • B_clm (d s) + gd s) s := by
      refine ((Real.hasDerivAt_rpow_const (Or.inl hs.1.ne') (p := -γ)).smul
        (hy'_d.sub (hy_ode s ⟨hs_M.1, lt_of_lt_of_le hs_M.2 (min_le_left _ _)⟩))).congr_deriv ?_
      have hs1 : s ^ (-γ) * s⁻¹ = s ^ (-γ - 1) := by
        rw [← Real.rpow_neg_one s, ← Real.rpow_add hs.1, sub_eq_add_neg]
      have hs2 : s⁻¹ * s ^ (-γ) = s ^ (-γ - 1) := by rw [mul_comm, hs1]
      have hBd : B_clm (d s) = A.mulVec (d s) - γ • d s := by
        change (A - γ • 1).mulVec (d s) = _; rw [Matrix.sub_mulVec, Matrix.smul_mulVec,
          Matrix.one_mulVec]
      rw [hBd]; dsimp only [d, gd]; rw [Matrix.mulVec_smul, Matrix.mulVec_sub]
      ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      calc s ^ (-γ) * (s⁻¹ * (A.mulVec (y' s) i + f (y' s) i) -
            s⁻¹ * (A.mulVec (y s) i + f (y s) i)) + -γ * s ^ (-γ - 1) * (y' s i - y s i)
          = (s ^ (-γ) * s⁻¹) * (A.mulVec (y' s) i - A.mulVec (y s) i + (f (y' s) i - f (y s) i)) -
            γ * s ^ (-γ - 1) * (y' s i - y s i) := by ring
        _ = s⁻¹ * (s ^ (-γ) * (A.mulVec (y' s) i - A.mulVec (y s) i) -
            γ * (s ^ (-γ) * (y' s i - y s i))) + s ^ (-γ - 1) * (f (y' s) i - f (y s) i) := by
            rw [hs1, ← hs2]; ring
    have hneg_log : HasDerivAt (fun τ : ℝ ↦ -Real.log τ) (-s⁻¹) s :=
      (Real.hasDerivAt_log hs.1.ne').neg
    have hexp_d : HasDerivAt ((fun u : ℝ ↦ NormedSpace.exp (u • B_clm)) ∘ fun τ : ℝ ↦ -Real.log τ)
        ((-s⁻¹) • (B_clm * NormedSpace.exp ((-Real.log s) • B_clm))) s :=
      (hasDerivAt_exp_smul_const' B_clm (-Real.log s)).scomp s hneg_log
    refine (hexp_d.clm_apply hd_d).congr_deriv ?_
    have hcomm : NormedSpace.exp ((-Real.log s) • B_clm) (B_clm (d s)) =
        B_clm (NormedSpace.exp ((-Real.log s) • B_clm) (d s)) :=
      congrArg (fun L : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) ↦ L (d s))
        ((Commute.refl B_clm).smul_left (-Real.log s)).exp_left.eq
    have hsm : NormedSpace.exp ((-Real.log s) • B_clm) (s⁻¹ • B_clm (d s)) =
        s⁻¹ • NormedSpace.exp ((-Real.log s) • B_clm) (B_clm (d s)) := map_smul _ _ _
    dsimp only [Φ, Φ']
    rw [Function.comp_apply, smul_apply, mul_apply_eq_comp, map_add, hsm, hcomm, neg_smul,
      neg_add_cancel_left]
  have hgd_duh (x : ℝ) (hx : x ∈ Ioc 0 T₁) := duhamelSingular_int B_clm hT₁_lt_1 hK_B hM hε
    hB_bd hM_bd hgd_cont (hgd_lip (by norm_num) hd_bd) hx
  let L : Fin m → ℝ := Φ T₁ - ∫ s in (0 : ℝ)..T₁, Φ' s
  have hL_eq : ∀ x ∈ Ioc 0 T₁, Φ x - L = ∫ s in (0 : ℝ)..x, Φ' s := by
    intro x hx
    have hi_xT₁ : IntervalIntegrable Φ' volume x T₁ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.2]
      exact (hgd_duh T₁ ⟨hT₁_pos, le_rfl⟩).1.1.mono_set (Ioc_subset_Ioc_left hx.1.le)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ hΦ_deriv s
      ⟨hx.1.trans_le (uIcc_of_le hx.2 ▸ hs).1, (uIcc_of_le hx.2 ▸ hs).2⟩) hi_xT₁
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      (hgd_duh x hx).1 hi_xT₁).symm
    dsimp only [L]; rw [hsplit, hftc]; abel
  have hL_zero : L = 0 := by
    refine eq_zero_of_tendsto_exp_smul_atBot B hB_spec ?_
    have hlim_x : Tendsto (fun x : ℝ ↦ NormedSpace.exp ((Real.log x) • B_clm) L)
        (𝓝[>] 0) (𝓝 0) := by
      refine squeeze_zero_norm'
        (a := fun x : ℝ ↦ ‖d x‖ + (K_B * M * (K_lip * 2) / ε) * x ^ (2 * ε)) ?_ ?_
      · filter_upwards [inter_mem self_mem_nhdsWithin
          (nhdsWithin_le_nhds (Iio_mem_nhds hT₁_pos))] with x hx
        have hx_ioc : x ∈ Ioc 0 T₁ := ⟨hx.1, hx.2.le⟩
        have hLx : NormedSpace.exp ((Real.log x) • B_clm) L = d x -
            ∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (gd s) := by
          have := congrArg (fun v : Fin m → ℝ ↦ NormedSpace.exp ((Real.log x) • B_clm) v)
            (hL_eq x hx_ioc)
          dsimp only [Φ'] at this
          rw [map_sub, (hgd_duh x hx_ioc).2.2.1] at this
          have hΦx : NormedSpace.exp ((Real.log x) • B_clm) (Φ x) = d x := by
            dsimp only [Φ]; rw [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel,
              zero_smul, NormedSpace.exp_zero, one_apply_eq_self]
          rw [hΦx] at this
          calc NormedSpace.exp ((Real.log x) • B_clm) L
              = d x - (d x - NormedSpace.exp ((Real.log x) • B_clm) L) := by abel
            _ = _ := by rw [this]
        rw [hLx]; exact (norm_sub_le _ _).trans (add_le_add le_rfl (hgd_duh x hx_ioc).2.2.2)
      · have hc : Continuous (fun x : ℝ ↦ (K_B * M * (K_lip * 2) / ε) * x ^ (2 * ε)) :=
          continuous_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity))
        simpa [Real.zero_rpow (by positivity : 2 * ε ≠ 0)] using hd_lim.norm.add
          ((hc.tendsto 0).mono_left nhdsWithin_le_nhds)
    exact (hlim_x.comp (tendsto_nhdsWithin_iff.mpr ⟨Real.tendsto_exp_atBot,
      Eventually.of_forall Real.exp_pos⟩)).congr fun t ↦ by
        dsimp only [Function.comp_apply]; rw [Real.log_exp]
  have hd_int_eq : ∀ x ∈ Ioc 0 T₁,
      d x = ∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (gd s) := by
    intro x hx
    have h1 := hL_eq x hx; rw [hL_zero, sub_zero] at h1
    have h2 := congrArg (fun v : Fin m → ℝ ↦ NormedSpace.exp ((Real.log x) • B_clm) v) h1
    dsimp only [Φ'] at h2
    rw [(hgd_duh x hx).2.2.1] at h2; dsimp only [Φ] at h2
    rwa [← ContinuousLinearMap.exp_add_smul_apply, add_neg_cancel, zero_smul,
      NormedSpace.exp_zero, one_apply_eq_self] at h2
  let d₀ : ℝ → ℝ := fun s ↦ if s = 0 then 0 else ‖d s‖
  have hd₀_cont : ContinuousOn d₀ (Icc 0 T₁) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
    · rw [Metric.continuousWithinAt_iff]; intro δ hδ
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hd_lim.norm δ hδ
      refine ⟨η, hη_pos, fun y hy hyd ↦ ?_⟩
      simp only [d₀, ↓reduceIte, dist_zero_right]
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simpa using hδ
      · simp only [hy_pos.ne', ↓reduceIte, norm_norm]
        simpa [Real.dist_eq, norm_zero] using hη hy_pos hyd
    · have hev : (fun s ↦ ‖d s‖) =ᶠ[𝓝[Icc 0 T₁] s] d₀ :=
        Filter.eventually_of_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs_pos)) fun y hy ↦ by
          simp only [d₀, ne_of_gt hy, ↓reduceIte]
      have hle : 𝓝[Icc 0 T₁] s ≤ 𝓝[Ioc 0 T₁] s := nhdsWithin_le_iff.mpr
        (Filter.Eventually.mono (inter_mem (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hs_pos))
          self_mem_nhdsWithin) fun _ hy ↦ ⟨hy.1, hy.2.2⟩)
      rw [ContinuousWithinAt, show d₀ s = ‖d s‖ by simp [d₀, hs_pos.ne']]
      exact ((hd_cont.norm s ⟨hs_pos, hs.2⟩).tendsto.mono_left hle).congr' hev
  let S₁ := d₀ '' Icc 0 T₁
  have hS₁_ne : S₁.Nonempty := ⟨d₀ 0, 0, ⟨le_rfl, hT₁_pos.le⟩, rfl⟩
  have hS₁_bdd : BddAbove S₁ := (isCompact_Icc.image_of_continuousOn hd₀_cont).bddAbove
  have hS₁_nn : 0 ≤ sSup S₁ :=
    le_csSup_of_le hS₁_bdd ⟨0, ⟨le_rfl, hT₁_pos.le⟩, rfl⟩ (by simp [d₀])
  have hS₁_le : sSup S₁ ≤ (1 / 2) * sSup S₁ := by
    refine csSup_le hS₁_ne ?_; rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · simp only [d₀, ↓reduceIte]; positivity
    · have hgd_duh_s := duhamelSingular_int B_clm hT₁_lt_1 hK_B hM hε hB_bd hM_bd hgd_cont
        (hgd_lip hS₁_nn fun s hs ↦ by
          have := le_csSup hS₁_bdd ⟨s, Ioc_subset_Icc_self hs, rfl⟩
          simpa [d₀, hs.1.ne'] using this) ⟨hx_pos, hx.2⟩
      simp only [d₀, hx_pos.ne', ↓reduceIte]; rw [hd_int_eq x ⟨hx_pos, hx.2⟩]
      calc ‖∫ s in (0 : ℝ)..x, NormedSpace.exp ((Real.log x - Real.log s) • B_clm) (gd s)‖
          ≤ (K_B * M * (K_lip * sSup S₁) / ε) * x ^ (2 * ε) := hgd_duh_s.2.2.2
        _ ≤ ((K_B * M * K_lip / ε) * T ^ (2 * ε)) * sSup S₁ := by
            have hxp : x ^ (2 * ε) ≤ T ^ (2 * ε) :=
              Real.rpow_le_rpow hx_pos.le (hx.2.trans hT₁_lt_T.le) (by positivity)
            calc (K_B * M * (K_lip * sSup S₁) / ε) * x ^ (2 * ε)
                = ((K_B * M * K_lip / ε) * x ^ (2 * ε)) * sSup S₁ := by ring
              _ ≤ ((K_B * M * K_lip / ε) * T ^ (2 * ε)) * sSup S₁ := by gcongr
        _ ≤ (1 / 2) * sSup S₁ := by gcongr
  have hS₁_zero : sSup S₁ = 0 := by linarith
  intro x hx
  have hdx : d x = 0 := norm_le_zero_iff.mp (by
    have := le_csSup hS₁_bdd ⟨x, Ioc_subset_Icc_self hx, rfl⟩
    simpa [d₀, hx.1.ne', hS₁_zero] using this)
  have := congrArg (fun v ↦ x ^ γ • v) hdx
  simpa [d, smul_smul, ← Real.rpow_add hx.1, sub_eq_zero] using this

/-- **Sharp $C^{1,\alpha}$ Briot–Bouquet system theorem.**
For `A : Matrix (Fin m) (Fin m) ℝ`, `γ > 0`, eigenvector `A *ᵥ y₀ = γ • y₀`, spectral bound
`μ.re ≤ γ` on all complex roots of `A.charpoly`, and `C^{1,α}` nonlinearity `f` near `0` with
`f 0 = 0` and `‖fderiv ℝ f y‖ ≤ C * ‖y‖ ^ α`, there exist `T > 0` and a unique `C¹` solution
`y` on `(0, T)` of `x • deriv y x = A.mulVec (y x) + f (y x)` with
`x ^ (-γ) • y x → y₀` as `x → 0⁺`. -/
theorem existsUnique_briotBouquetSystem_of_rpow_fderiv {m : ℕ}
    (A : Matrix (Fin m) (Fin m) ℝ) {γ : ℝ} (hγ : 0 < γ) {y₀ : Fin m → ℝ}
    (hy₀ : A.mulVec y₀ = γ • y₀)
    (hspec : ∀ μ : ℂ, (A.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ γ)
    {f : (Fin m → ℝ) → (Fin m → ℝ)}
    (hf : ∃ r₀ > 0, ContDiffOn ℝ 1 f (ball 0 r₀) ∧ f 0 = 0 ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ α : ℝ, 0 < α ∧ ∀ y ∈ ball 0 r₀, ‖fderiv ℝ f y‖ ≤ C * ‖y‖ ^ α) :
    ∃ T > 0, ∃ y : ℝ → (Fin m → ℝ),
      ContDiffOn ℝ 1 y (Ioo 0 T) ∧
      (∀ x ∈ Ioo 0 T, x • deriv y x = A.mulVec (y x) + f (y x)) ∧
      Tendsto (fun x : ℝ ↦ x ^ (-γ) • y x) (𝓝[>] 0) (𝓝 y₀) ∧
      ∀ T' : ℝ, ∀ y' : ℝ → (Fin m → ℝ),
        ContDiffOn ℝ 1 y' (Ioo 0 T') →
        (∀ x ∈ Ioo 0 T', x • deriv y' x = A.mulVec (y' x) + f (y' x)) →
        Tendsto (fun x : ℝ ↦ x ^ (-γ) • y' x) (𝓝[>] 0) (𝓝 y₀) →
        EqOn y' y (Ioo 0 (min T T')) := by
  classical
  obtain ⟨r₀, hr₀, hf_cd, hf0, C, hC, α, hα, hf_bd⟩ := hf
  obtain ⟨_, hf_lip⟩ := rpow_fderiv_lip_bounds hr₀ hC hα hf_cd hf0 hf_bd
  obtain ⟨T, K_B, M, ε, ψ, hT_pos, hT_lt_1, hK_B, hM, hε_eq, hB_bd, hM_bd, hT_ball, hT_lip,
    _, _, hψ_bd, hy_cd, hy_ode, hy_eq, hy_lim⟩ :=
    briotBouquet_exists A hγ hr₀ hC hα hy₀ hspec hf_cd hf0 hf_bd
  let y : ℝ → (Fin m → ℝ) := fun x ↦ x ^ γ • (y₀ + ψ x)
  change ContDiffOn ℝ 1 y (Ioo 0 T) at hy_cd
  change ∀ x ∈ Ioo 0 T, HasDerivAt y (x⁻¹ • (A.mulVec (y x) + f (y x))) x at hy_ode
  change ∀ x ∈ Ioo 0 T, x • deriv y x = A.mulVec (y x) + f (y x) at hy_eq
  change Tendsto (fun x : ℝ ↦ x ^ (-γ) • y x) (𝓝[>] 0) (𝓝 y₀) at hy_lim
  refine ⟨T, hT_pos, y, hy_cd, hy_eq, hy_lim, ?_⟩
  intro T' y' hy'_cd hy'_eq hy'_lim
  rcases le_or_gt T' 0 with _ | hT'_pos
  · intro x hx; exfalso; linarith [hx.1, hx.2.trans_le (min_le_right _ _)]
  · obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.mem_nhdsWithin_iff.mp (Filter.Eventually.mono
      (hy'_lim (Metric.closedBall_mem_nhds y₀ zero_lt_one)) fun s hs ↦ by
        simpa [dist_eq_norm] using hs)
    let T₁ : ℝ := min (min T T' / 2) (η₁ / 2)
    have hM_pos : 0 < min T T' := lt_min hT_pos hT'_pos
    have hT₁_pos : 0 < T₁ := lt_min (half_pos hM_pos) (half_pos hη₁_pos)
    have hT₁_lt_M : T₁ < min T T' := (min_le_left _ _).trans_lt (half_lt_self hM_pos)
    have hT₁_lt_T : T₁ < T := hT₁_lt_M.trans_le (min_le_left _ _)
    have hEq_T₁ := briotBouquet_unique_small A hγ hr₀ hC hα hK_B hM hε_eq hT₁_pos
      hT₁_lt_M hT₁_lt_T (hT₁_lt_T.trans hT_lt_1) hspec hB_bd hM_bd hT_ball hT_lip hf_cd hf_lip
      rfl hψ_bd hy_cd hy_ode hy_lim hy'_cd hy'_eq hy'_lim fun s hs ↦ hη₁ ⟨by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
        exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₁_pos)), hs.1⟩
    intro x hx
    rcases le_or_gt x T₁ with hx_le | hx_gt
    · exact hEq_T₁ ⟨hx.1, hx_le⟩
    · let T₂ : ℝ := (x + min T T') / 2
      have hT₁_T₂ : T₁ < T₂ := by dsimp only [T₂]; linarith [hx_gt, hx.2]
      have hx_T₂ : x ≤ T₂ := by dsimp only [T₂]; linarith [hx.2]
      have hT₂_M : T₂ < min T T' := by dsimp only [T₂]; linarith [hx.2]
      refine briotBouquet_extend_eqOn A hT₁_pos hT₁_T₂ hT₂_M hC hf_lip
        (hy_cd.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
        (hy'_cd.mono fun _ hs ↦ ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
        (fun s hs ↦ hy_eq s ⟨hs.1, hs.2.trans_le (min_le_left _ _)⟩)
        (fun s hs ↦ hy'_eq s ⟨hs.1, hs.2.trans_le (min_le_right _ _)⟩)
        (fun s hs ↦ by
          have hsT : s ∈ Ioc 0 T := ⟨hT₁_pos.trans_le hs.1,
            (hs.2.trans_lt hT₂_M).le.trans (min_le_left _ _)⟩
          have hyb : ‖y s‖ ≤ s ^ γ * (‖y₀‖ + 1) := by
            dsimp only [y]; rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hsT.1.le _)]
            exact mul_le_mul_of_nonneg_left ((norm_add_le y₀ _).trans
              (by linarith [hψ_bd s (Ioc_subset_Icc_self hsT)])) (Real.rpow_nonneg hsT.1.le _)
          calc ‖y s‖ ≤ s ^ γ * (‖y₀‖ + 1) := hyb
            _ ≤ T ^ γ * (‖y₀‖ + 1) := mul_le_mul_of_nonneg_right
                (Real.rpow_le_rpow hsT.1.le hsT.2 hγ.le) (by positivity)
            _ ≤ r₀ / 2 := hT_ball)
        hr₀ (hEq_T₁ ⟨hT₁_pos, le_rfl⟩) ⟨hx_gt.le, hx_T₂⟩

end BriotBouquetSystem

end ODE

end
