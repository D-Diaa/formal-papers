/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.LinearAsymptotics
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Giga–Giga Contraction Integral Lemma and Matrix Exponential Rigidity

Banach-space contraction theory for the averaged singular Volterra equation
`w(x) = x⁻¹ ∫₀ˣ F(s, w(s)) ds`, together with polynomial growth bounds on `[0, ∞)` and backward
decay rigidity on `(-∞, 0]` for real matrices whose complex eigenvalues satisfy `Re μ ≤ 0`.

## Main declarations

- `ODE.existsUnique_singularIntegralEq_of_contDiffOn`: Giga–Giga contraction integral lemma on any
  real Banach space.
- `ODE.exists_norm_exp_smul_le_pow`: polynomial growth bound `‖exp (t • B)‖ ≤ C * (1 + t) ^ m`
  for `t ≥ 0` when all complex eigenvalues of `B` satisfy `Re μ ≤ 0`.
- `ODE.eq_zero_of_tendsto_exp_smul_atBot`: backward decay rigidity forcing `v = 0` whenever
  `exp (t • B) v → 0` as `t → -∞` under `Re μ ≤ 0`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric NormedSpace Set Topology
open scoped NNReal Topology

namespace ODE

/-! ### Shared Clamping, Integral, and Continuity Helpers -/

section SharedHelpers

private def clampIcc {T : ℝ} (hT : 0 ≤ T) (t : ℝ) : Icc (0 : ℝ) T :=
  ⟨max 0 (min t T), le_max_left _ _, max_le hT (min_le_right _ _)⟩

private lemma continuous_clampIcc {T : ℝ} (hT : 0 ≤ T) : Continuous (clampIcc hT) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma clampIcc_val_of_mem {T : ℝ} (hT : 0 ≤ T) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (clampIcc hT t : ℝ) = t := by simp [clampIcc, min_eq_left ht.2, max_eq_right ht.1]

private def extIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E)) (t : ℝ) : E := u (clampIcc hT t)

private lemma continuous_extIcc {E : Type*} [TopologicalSpace E] {T : ℝ} (hT : 0 ≤ T)
    (u : C(Icc (0 : ℝ) T, E)) : Continuous (extIcc hT u) :=
  u.continuous.comp (continuous_clampIcc hT)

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

private lemma norm_inv_smul_integral_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {x C : ℝ} (hx : 0 < x)
    (hf : IntervalIntegrable f volume 0 x) (hbd : ∀ s ∈ Ioc 0 x, ‖f s‖ ≤ C) :
    ‖x⁻¹ • ∫ s in (0 : ℝ)..x, f s‖ ≤ C := by
  have hle : ‖∫ s in (0 : ℝ)..x, f s‖ ≤ C * x := by
    refine (intervalIntegral.norm_integral_le_integral_norm hx.le).trans ?_
    rw [intervalIntegral.integral_of_le hx.le]
    have hi : IntegrableOn (fun _ : ℝ ↦ C) (Ioc 0 x) volume :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    exact (setIntegral_mono_on hf.1.norm hi measurableSet_Ioc hbd).trans_eq
      (by simp [hx.le, mul_comm])
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx).le]
  calc x⁻¹ * ‖∫ s in (0 : ℝ)..x, f s‖ ≤ x⁻¹ * (C * x) := by gcongr
    _ = C := by field_simp [hx.ne']

end SharedHelpers

/-! ### 1. Giga–Giga Singular Integral Contraction Lemma -/

section SingularIntegral

private lemma partialFDeriv_of_contDiffOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} {w₀ : E} {F : ℝ × E → E} (hF : ContDiffOn ℝ 1 F (Ico 0 δ ×ˢ ball w₀ δ)) :
    let D := fderivWithin ℝ F (Ico 0 δ ×ˢ ball w₀ δ)
    ContinuousOn (fun p ↦ (D p).comp (ContinuousLinearMap.inr ℝ ℝ E)) (Ico 0 δ ×ˢ ball w₀ δ) ∧
    ∀ s ∈ Ico 0 δ, ∀ w ∈ ball w₀ δ,
      HasFDerivAt (fun v ↦ F (s, v)) ((D (s, w)).comp (ContinuousLinearMap.inr ℝ ℝ E)) w := by
  intro D
  have hU := UniqueDiffOn.prod (uniqueDiffOn_Ico (0 : ℝ) δ)
    (isOpen_ball (x := w₀) (ε := δ)).uniqueDiffOn
  have hcomp : Continuous (fun L : (ℝ × E) →L[ℝ] E ↦ L.comp (ContinuousLinearMap.inr ℝ ℝ E)) :=
    (LipschitzWith.of_dist_le_mul (K := ‖ContinuousLinearMap.inr ℝ ℝ E‖₊) fun L₁ L₂ ↦ by
      simpa [dist_eq_norm, ← ContinuousLinearMap.sub_comp] using
        ((L₁ - L₂).opNorm_comp_le (ContinuousLinearMap.inr ℝ ℝ E)).trans_eq
          (mul_comm _ _)).continuous
  refine ⟨hcomp.comp_continuousOn (hF.continuousOn_fderivWithin hU le_rfl), fun s hs w hw ↦ ?_⟩
  have hL : ((0 : E →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ E)) =
      ContinuousLinearMap.inr ℝ ℝ E := by ext v <;> simp
  have hpair : HasFDerivWithinAt (fun v : E ↦ (s, v))
      (ContinuousLinearMap.inr ℝ ℝ E) (ball w₀ δ) w := by
    simpa [hL] using
      ((hasFDerivAt_const (𝕜 := ℝ) s w).prodMk (hasFDerivAt_id w)).hasFDerivWithinAt
  exact ((hF.differentiableOn one_ne_zero (s, w) ⟨hs, hw⟩).hasFDerivWithinAt.comp w hpair
    fun _ hv ↦ ⟨hs, hv⟩).hasFDerivAt (isOpen_ball.mem_nhds hw)

private lemma exists_singularIntegral_params {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {δ : ℝ} (hδ : 0 < δ) {w₀ : E} {F : ℝ × E → E}
    (hF_cd : ContDiffOn ℝ 1 F (Ico 0 δ ×ˢ ball w₀ δ)) (hF0 : F (0, w₀) = w₀)
    (hFd : fderiv ℝ (fun w ↦ F (0, w)) w₀ = 0) :
    ∃ r ∈ Ioo 0 δ, ∃ T ∈ Ioo 0 r,
      (∀ s ∈ Icc 0 r, ∀ u ∈ closedBall w₀ r, ∀ v ∈ closedBall w₀ r,
        ‖F (s, u) - F (s, v)‖ ≤ (1 / 2) * ‖u - v‖) ∧
      (∀ s ∈ Icc 0 T, ∀ u ∈ closedBall w₀ r, ‖F (s, u) - w₀‖ ≤ r) := by
  let D := fderivWithin ℝ F (Ico 0 δ ×ˢ ball w₀ δ)
  let Dw : ℝ × E → (E →L[ℝ] E) := fun p ↦ (D p).comp (ContinuousLinearMap.inr ℝ ℝ E)
  obtain ⟨hDw_cont, hF_has⟩ := partialFDeriv_of_contDiffOn hF_cd
  have hDw0 : Dw (0, w₀) = 0 := by
    dsimp only [Dw]; rw [← (hF_has 0 (left_mem_Ico.mpr hδ) w₀ (mem_ball_self hδ)).fderiv]; exact hFd
  have hnhds : {p : ℝ × E | ‖Dw p‖ ≤ 1 / 2} ∈ 𝓝[Ico 0 δ ×ˢ ball w₀ δ] ((0 : ℝ), w₀) := by
    have ht := (hDw_cont ((0 : ℝ), w₀) ⟨left_mem_Ico.mpr hδ, mem_ball_self hδ⟩).tendsto
    change Tendsto Dw (𝓝[Ico 0 δ ×ˢ ball w₀ δ] ((0 : ℝ), w₀)) (𝓝 (Dw ((0 : ℝ), w₀))) at ht
    rw [hDw0] at ht
    exact Filter.Eventually.mono (ht (Metric.closedBall_mem_nhds (0 : E →L[ℝ] E)
      (by norm_num : (0 : ℝ) < 1 / 2))) fun _ h ↦ by simpa using h
  obtain ⟨ρ, hρ_pos, hρ_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds
  let r : ℝ := min (δ / 2) (ρ / 2)
  have hr_pos : 0 < r := lt_min (half_pos hδ) (half_pos hρ_pos)
  have hr_lt_δ : r < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr_lt_ρ : r < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ_pos)
  have hF_lip : ∀ s ∈ Icc 0 r, ∀ u ∈ closedBall w₀ r, ∀ v ∈ closedBall w₀ r,
      ‖F (s, u) - F (s, v)‖ ≤ (1 / 2) * ‖u - v‖ := fun s hs u hu v hv ↦
    (convex_closedBall w₀ r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz ↦ (hF_has s ⟨hs.1, hs.2.trans_lt hr_lt_δ⟩ z
        (closedBall_subset_ball hr_lt_δ hz)).hasFDerivWithinAt)
      (fun z hz ↦ hρ_ball ⟨by
        rw [Metric.mem_ball, Prod.dist_eq]
        exact max_lt (by simpa [Real.dist_eq, abs_of_nonneg hs.1] using hs.2.trans_lt hr_lt_ρ)
          (hz.trans_lt hr_lt_ρ),
        ⟨⟨hs.1, hs.2.trans_lt hr_lt_δ⟩, closedBall_subset_ball hr_lt_δ hz⟩⟩) hv hu
  have hnhds_T : {s : ℝ | ‖F (s, w₀) - w₀‖ ≤ r / 2} ∈ 𝓝[Icc 0 r] (0 : ℝ) := by
    have ht := ((hF_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun (s : ℝ) (hs : s ∈ Icc 0 r) ↦ ⟨⟨hs.1, hs.2.trans_lt hr_lt_δ⟩, mem_ball_self hδ⟩)
      0 ⟨le_rfl, hr_pos.le⟩).tendsto
    change Tendsto (fun s : ℝ ↦ F (s, w₀)) (𝓝[Icc 0 r] 0) (𝓝 (F (0, w₀))) at ht
    rw [hF0] at ht
    exact Filter.Eventually.mono (ht (Metric.closedBall_mem_nhds w₀ (half_pos hr_pos)))
      fun _ h ↦ by simpa [dist_eq_norm] using h
  obtain ⟨η₀, hη₀_pos, hη₀_ball⟩ := Metric.mem_nhdsWithin_iff.mp hnhds_T
  let T : ℝ := min (r / 2) (η₀ / 2)
  have hT_pos : 0 < T := lt_min (half_pos hr_pos) (half_pos hη₀_pos)
  have hT_lt_r : T < r := (min_le_left _ _).trans_lt (half_lt_self hr_pos)
  refine ⟨r, ⟨hr_pos, hr_lt_δ⟩, T, ⟨hT_pos, hT_lt_r⟩, hF_lip, fun s hs u hu ↦ ?_⟩
  have hbase : ‖F (s, w₀) - w₀‖ ≤ r / 2 := hη₀_ball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₀_pos)),
    ⟨hs.1, hs.2.trans hT_lt_r.le⟩⟩
  calc ‖F (s, u) - w₀‖ = ‖(F (s, u) - F (s, w₀)) + (F (s, w₀) - w₀)‖ := by abel_nf
    _ ≤ ‖F (s, u) - F (s, w₀)‖ + ‖F (s, w₀) - w₀‖ := norm_add_le _ _
    _ ≤ (1 / 2) * ‖u - w₀‖ + r / 2 := add_le_add
        (hF_lip s ⟨hs.1, hs.2.trans hT_lt_r.le⟩ u hu w₀ (mem_closedBall_self hr_pos.le)) hbase
    _ ≤ (1 / 2) * r + r / 2 := by gcongr; simpa [dist_eq_norm] using hu
    _ = r := by ring

private lemma singularIntegral_uniqueness_sub {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {δ r T T₁ : ℝ} (hr_pos : 0 < r)
    (hT_lt_δ : T < δ) (hT_lt_r : T < r) (hT₁_pos : 0 < T₁) (hT₁_T : T₁ < T)
    {w₀ : E} {F : ℝ × E → E} (hF_cd : ContDiffOn ℝ 1 F (Ico 0 δ ×ˢ ball w₀ δ))
    (hF_lip_r : ∀ s ∈ Icc 0 r, ∀ u ∈ closedBall w₀ r, ∀ v ∈ closedBall w₀ r,
      ‖F (s, u) - F (s, v)‖ ≤ (1 / 2) * ‖u - v‖)
    {w w' : ℝ → E} (hw_cont : ContinuousOn w (Icc 0 T)) (hw0 : w 0 = w₀)
    (hw_r : ∀ x ∈ Icc 0 T, w x ∈ closedBall w₀ r) (hw_ball : ∀ x ∈ Icc 0 T, w x ∈ ball w₀ δ)
    (hw_eq : ∀ x ∈ Ioc 0 T, w x = x⁻¹ • ∫ s in (0 : ℝ)..x, F (s, w s))
    (hw'_cont : ContinuousOn w' (Icc 0 T₁)) (hw'0 : w' 0 = w₀)
    (hw'_ball : ∀ s ∈ Icc 0 T₁, w' s ∈ ball w₀ δ)
    (hw'_eq : ∀ x ∈ Ioc 0 T₁, w' x = x⁻¹ • ∫ s in (0 : ℝ)..x, F (s, w' s)) :
    EqOn w' w (Icc 0 T₁) := by
  obtain ⟨hDw_cont, hF_has⟩ := partialFDeriv_of_contDiffOn hF_cd
  obtain ⟨η₀', hη₀'_pos, hη₀'_ball⟩ := Metric.mem_nhdsWithin_iff.mp (by
    have ht := (hw'_cont 0 ⟨le_rfl, hT₁_pos.le⟩).tendsto; rw [hw'0] at ht
    exact ht (Metric.closedBall_mem_nhds w₀ hr_pos))
  let η : ℝ := min (T₁ / 2) (η₀' / 2)
  have hη_pos : 0 < η := lt_min (half_pos hT₁_pos) (half_pos hη₀'_pos)
  have hη_lt_T₁ : η < T₁ := (min_le_left _ _).trans_lt (half_lt_self hT₁_pos)
  have hw'_r : ∀ s ∈ Icc 0 η, w' s ∈ closedBall w₀ r := fun s hs ↦ hη₀'_ball ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
    exact hs.2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hη₀'_pos)),
    ⟨hs.1, hs.2.trans hη_lt_T₁.le⟩⟩
  let S := (fun x ↦ ‖w' x - w x‖) '' Icc 0 η
  have hS_ne : S.Nonempty := ⟨‖w' 0 - w 0‖, 0, ⟨le_rfl, hη_pos.le⟩, rfl⟩
  have hS_bdd : BddAbove S := (isCompact_Icc.image_of_continuousOn
    ((hw'_cont.mono (Icc_subset_Icc_right hη_lt_T₁.le)).sub
      (hw_cont.mono (Icc_subset_Icc_right (hη_lt_T₁.trans hT₁_T).le))).norm).bddAbove
  have hS_nn : 0 ≤ sSup S :=
    le_csSup_of_le hS_bdd ⟨0, ⟨le_rfl, hη_pos.le⟩, rfl⟩ (norm_nonneg _)
  have hF_int : ∀ {u : ℝ → E} {b : ℝ}, 0 ≤ b → b < δ → ContinuousOn u (Icc 0 b) →
      (∀ s ∈ Icc 0 b, u s ∈ ball w₀ δ) →
      ∀ (x : ℝ), 0 ≤ x → x ≤ b → IntervalIntegrable (fun s ↦ F (s, u s)) volume 0 x :=
    fun {u b} _ hbδ hu_c hu_b x hx0 hxb ↦
      (hF_cd.continuousOn.comp (continuousOn_id.prodMk (hu_c.mono (Icc_subset_Icc_right hxb)))
        fun s hs ↦ ⟨⟨hs.1, (hs.2.trans hxb).trans_lt hbδ⟩,
          hu_b s ⟨hs.1, hs.2.trans hxb⟩⟩).intervalIntegrable_of_Icc hx0
  have hF_int_w' := fun (x : ℝ) ↦ hF_int hT₁_pos.le (hT₁_T.trans hT_lt_δ) hw'_cont hw'_ball x
  have hF_int_w := fun (x : ℝ) ↦ hF_int (hT₁_pos.trans hT₁_T).le hT_lt_δ hw_cont hw_ball x
  have hD0_le : sSup S ≤ (1 / 2) * sSup S := by
    refine csSup_le hS_ne ?_; rintro _ ⟨x, hx, rfl⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · dsimp only; rw [hw'0, hw0, sub_self, norm_zero]; positivity
    · have hx_T : x ∈ Ioc 0 T := ⟨hx_pos, (hx.2.trans hη_lt_T₁.le).trans hT₁_T.le⟩
      have hx_T₁ : x ∈ Ioc 0 T₁ := ⟨hx_pos, hx.2.trans hη_lt_T₁.le⟩
      dsimp only
      rw [hw'_eq x hx_T₁, hw_eq x hx_T, ← smul_sub, ← intervalIntegral.integral_sub
        (hF_int_w' x hx_pos.le hx_T₁.2) (hF_int_w x hx_pos.le hx_T.2)]
      refine norm_inv_smul_integral_le hx_pos
        ((hF_int_w' x hx_pos.le hx_T₁.2).sub (hF_int_w x hx_pos.le hx_T.2)) fun s hs ↦ ?_
      have hs_η : s ∈ Icc 0 η := ⟨hs.1.le, hs.2.trans hx.2⟩
      refine (hF_lip_r s ⟨hs_η.1, (hs_η.2.trans hη_lt_T₁.le).trans (hT₁_T.le.trans hT_lt_r.le)⟩
        (w' s) (hw'_r s hs_η) (w s)
        (hw_r s ⟨hs_η.1, (hs_η.2.trans hη_lt_T₁.le).trans hT₁_T.le⟩)).trans ?_
      gcongr; exact le_csSup hS_bdd ⟨s, hs_η, rfl⟩
  have hEq_η : EqOn w' w (Icc 0 η) := fun x hx ↦
    sub_eq_zero.mp (norm_le_zero_iff.mp ((by linarith : sSup S = 0) ▸
      le_csSup hS_bdd ⟨x, hx, rfl⟩))
  let K_set : Set (ℝ × E) := (fun p : ℝ × ℝ ↦ (p.1, (1 - p.2) • w p.1 + p.2 • w' p.1)) ''
    (Icc 0 T₁ ×ˢ Icc (0 : ℝ) 1)
  have hK_compact : IsCompact K_set :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (continuousOn_fst.prodMk
      (((continuousOn_const.sub continuousOn_snd).smul
        ((hw_cont.mono (Icc_subset_Icc_right hT₁_T.le)).comp continuousOn_fst
          fun p hp ↦ (hp : p ∈ Icc 0 T₁ ×ˢ Icc (0 : ℝ) 1).1)).add
        (continuousOn_snd.smul (hw'_cont.comp continuousOn_fst
          fun p hp ↦ (hp : p ∈ Icc 0 T₁ ×ˢ Icc (0 : ℝ) 1).1))))
  have hK_sub : K_set ⊆ Ico 0 δ ×ˢ ball w₀ δ := by
    rintro _ ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    exact ⟨⟨hs.1, (hs.2.trans hT₁_T.le).trans_lt hT_lt_δ⟩,
      (convex_ball w₀ δ) (hw_ball s ⟨hs.1, hs.2.trans hT₁_T.le⟩)
        (hw'_ball s hs) (sub_nonneg.mpr ht.2) ht.1 (by ring)⟩
  obtain ⟨L, hL_bd⟩ := hK_compact.exists_bound_of_continuousOn ((hDw_cont.mono hK_sub).norm)
  let L' : ℝ := max L 0
  have hL'_nn : 0 ≤ L' := le_max_right _ _
  have hF_lip_T₁ : ∀ s ∈ Icc 0 T₁, ‖F (s, w' s) - F (s, w s)‖ ≤ L' * ‖w' s - w s‖ := by
    intro s hs
    have hseg := (convex_ball w₀ δ).segment_subset
      (hw_ball s ⟨hs.1, hs.2.trans hT₁_T.le⟩) (hw'_ball s hs)
    have hbd := (convex_segment (w s) (w' s)).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (C := L') (fun z hz ↦ (hF_has s ⟨hs.1, (hs.2.trans hT₁_T.le).trans_lt hT_lt_δ⟩ z
        (hseg hz)).hasFDerivWithinAt)
      (fun z hz ↦ by
        rw [segment_eq_image] at hz; obtain ⟨t, ht, rfl⟩ := hz
        have hlt := hL_bd (s, (1 - t) • w s + t • w' s) ⟨(s, t), ⟨hs, ht⟩, by simp⟩
        rw [norm_norm] at hlt; exact hlt.trans (le_max_left _ _))
      (left_mem_segment ℝ (w s) (w' s)) (right_mem_segment ℝ (w s) (w' s))
    simpa only [norm_sub_rev] using hbd
  let φ : ℝ → ℝ := fun x ↦ ‖w' x - w x‖
  have hφ_cont : ContinuousOn φ (Icc η T₁) :=
    ((hw'_cont.mono (Icc_subset_Icc_left hη_pos.le)).sub
      (hw_cont.mono (Icc_subset_Icc hη_pos.le hT₁_T.le))).norm
  have hφ_int : ∀ x ∈ Icc η T₁, φ x ≤ 0 + (η⁻¹ * L') * ∫ s in η..x, φ s := by
    intro x hx; have hx_pos : 0 < x := hη_pos.trans_le hx.1
    have hint0η : ∫ s in (0 : ℝ)..η, (F (s, w' s) - F (s, w s)) = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ ↦ (0 : E)) fun s hs ↦ by
        rw [uIcc_of_le hη_pos.le] at hs; rw [hEq_η hs, sub_self], intervalIntegral.integral_zero]
    have hi_diff := (hF_int_w' x hx_pos.le hx.2).sub (hF_int_w x hx_pos.le (hx.2.trans hT₁_T.le))
    have hi_ηx : IntervalIntegrable (fun s ↦ F (s, w' s) - F (s, w s)) volume η x :=
      ⟨hi_diff.1.mono_set (Ioc_subset_Ioc_left hη_pos.le),
        by rw [Ioc_eq_empty (not_lt.mpr hx.1)]; exact integrableOn_empty⟩
    have hsub_int : ∫ s in (0 : ℝ)..x, (F (s, w' s) - F (s, w s)) =
        ∫ s in η..x, (F (s, w' s) - F (s, w s)) := by
      have hi0η := (hF_int_w' η hη_pos.le hη_lt_T₁.le).sub
        (hF_int_w η hη_pos.le (hη_lt_T₁.le.trans hT₁_T.le))
      rw [← intervalIntegral.integral_add_adjacent_intervals hi0η hi_ηx, hint0η, zero_add]
    have hint_le : ‖∫ s in η..x, (F (s, w' s) - F (s, w s))‖ ≤ L' * ∫ s in η..x, φ s := by
      have hi_φ := ((hφ_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc
        (μ := volume) hx.1)
      calc ‖∫ s in η..x, (F (s, w' s) - F (s, w s))‖
          ≤ ∫ s in η..x, ‖F (s, w' s) - F (s, w s)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.1
        _ ≤ ∫ s in η..x, L' * φ s := intervalIntegral.integral_mono_on hx.1 hi_ηx.norm
            (hi_φ.const_mul L') fun s hs ↦ hF_lip_T₁ s ⟨hη_pos.le.trans hs.1, hs.2.trans hx.2⟩
        _ = L' * ∫ s in η..x, φ s := intervalIntegral.integral_const_mul _ _
    have hnn : 0 ≤ L' * ∫ s in η..x, φ s :=
      mul_nonneg hL'_nn (intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ norm_nonneg _)
    dsimp only [φ]
    rw [hw'_eq x ⟨hx_pos, hx.2⟩, hw_eq x ⟨hx_pos, hx.2.trans hT₁_T.le⟩, ← smul_sub,
      ← intervalIntegral.integral_sub (hF_int_w' x hx_pos.le hx.2)
        (hF_int_w x hx_pos.le (hx.2.trans hT₁_T.le)), hsub_int,
      norm_smul, Real.norm_of_nonneg (inv_pos.mpr hx_pos).le, zero_add]
    calc x⁻¹ * ‖∫ s in η..x, (F (s, w' s) - F (s, w s))‖ ≤ x⁻¹ * (L' * ∫ s in η..x, φ s) := by
          gcongr
      _ ≤ η⁻¹ * (L' * ∫ s in η..x, φ s) := by gcongr; exact hx.1
      _ = (η⁻¹ * L') * ∫ s in η..x, φ s := by ring
  have hgr := TauCeti.le_mul_exp_of_le_add_mul_integral hφ_cont
    (mul_nonneg (inv_nonneg.mpr hη_pos.le) hL'_nn) hφ_int
  intro x hx
  rcases le_or_gt x η with hxη | hxη
  · exact hEq_η ⟨hx.1, hxη⟩
  · exact sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [φ] using hgr x ⟨hxη.le, hx.2⟩))

/-- **Giga–Giga singular integral contraction lemma** on any real Banach space `E`.
If `F : ℝ × E → E` is `C¹` on `[0, δ) × ball w₀ δ` with `F (0, w₀) = w₀` and
`D_w F (0, w₀) = 0`, then there exist `T ∈ (0, δ]` and a unique continuous curve `w` on `[0, T]`
(in fact `C¹` on `(0, T)`) with `w 0 = w₀` solving `w x = x⁻¹ • ∫₀ˣ F (s, w s) ds` and the
associated singular ODE `w'(x) = x⁻¹ • (F (x, w x) - w x)` on `(0, T)`. -/
theorem existsUnique_singularIntegralEq_of_contDiffOn {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {δ : ℝ} (hδ : 0 < δ) {w₀ : E} {F : ℝ × E → E}
    (hF_cd : ContDiffOn ℝ 1 F (Ico 0 δ ×ˢ ball w₀ δ))
    (hF0 : F (0, w₀) = w₀) (hFd : fderiv ℝ (fun w ↦ F (0, w)) w₀ = 0) :
    ∃ T ∈ Ioc 0 δ, ∃ w : ℝ → E,
      ContinuousOn w (Icc 0 T) ∧ ContDiffOn ℝ 1 w (Ioo 0 T) ∧ w 0 = w₀ ∧
      (∀ x ∈ Ico 0 T, w x ∈ ball w₀ δ) ∧
      (∀ x ∈ Ioo 0 T, w x = x⁻¹ • ∫ s in (0 : ℝ)..x, F (s, w s)) ∧
      (∀ x ∈ Ioo 0 T, HasDerivAt w (x⁻¹ • (F (x, w x) - w x)) x) ∧
      ∀ T' : ℝ, ∀ w' : ℝ → E,
        ContinuousOn w' (Icc 0 T') → w' 0 = w₀ →
        (∀ x ∈ Ioo 0 T', w' x ∈ ball w₀ δ) →
        (∀ x ∈ Ioo 0 T', w' x = x⁻¹ • ∫ s in (0 : ℝ)..x, F (s, w' s)) →
        EqOn w' w (Icc 0 (min T T')) := by
  classical
  obtain ⟨r, ⟨hr_pos, hr_lt_δ⟩, T, ⟨hT_pos, hT_lt_r⟩, hF_lip_r, hF_self⟩ :=
    exists_singularIntegral_params hδ hF_cd hF0 hFd
  have hT_lt_δ : T < δ := hT_lt_r.trans hr_lt_δ
  let B := anchoredClosedBall T hT_pos.le w₀ r
  have hB_ne : Nonempty B := anchoredClosedBall_nonempty T hT_pos.le w₀ hr_pos.le
  have hB_cs : CompleteSpace B := (anchoredClosedBall_isClosed T hT_pos.le w₀ r).completeSpace_coe
  have hu_cont_F : ∀ u : B, ContinuousOn (fun s ↦ F (s, extIcc hT_pos.le u.1 s)) (Icc 0 T) :=
    fun u ↦ hF_cd.continuousOn.comp (continuous_id.prodMk (continuous_extIcc hT_pos.le
      u.1)).continuousOn fun s hs ↦ ⟨⟨hs.1, hs.2.trans_lt hT_lt_δ⟩, closedBall_subset_ball
        hr_lt_δ (by rw [extIcc_eq_of_mem hT_pos.le u.1 hs]
                    exact ((mem_anchoredClosedBall_iff hr_pos.le).mp u.2).2 ⟨s, hs⟩)⟩
  let Φ_fun : B → ℝ → E := fun u x ↦
    if x = 0 then w₀ else x⁻¹ • ∫ s in (0 : ℝ)..x, F (s, extIcc hT_pos.le u.1 s)
  have hΦ_cont : ∀ u : B, ContinuousOn (Φ_fun u) (Icc 0 T) := by
    intro u x hx
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · rw [Metric.continuousWithinAt_iff]; intro ε hε
      have h0 := (hu_cont_F u 0 ⟨le_rfl, hT_pos.le⟩).tendsto
      rw [extIcc_eq_of_mem hT_pos.le u.1 ⟨le_rfl, hT_pos.le⟩,
        ((mem_anchoredClosedBall_iff hr_pos.le).mp u.2).1, hF0] at h0
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp h0 (ε / 2) (half_pos hε)
      refine ⟨δ₁, hδ₁_pos, fun y hy hy_dist ↦ ?_⟩
      simp only [Φ_fun, ↓reduceIte]
      rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
      · simpa using hε
      · simp only [hy_pos.ne', ↓reduceIte]
        have hint := ((hu_cont_F u).mono
          (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc (μ := volume) hy.1
        rw [dist_eq_norm, show (y⁻¹ • ∫ s in (0 : ℝ)..y, F (s, extIcc hT_pos.le u.1 s)) - w₀ =
            y⁻¹ • ∫ s in (0 : ℝ)..y, (F (s, extIcc hT_pos.le u.1 s) - w₀) by
          rw [intervalIntegral.integral_sub hint (intervalIntegrable_const (μ := volume)),
            intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
            inv_mul_cancel₀ hy_pos.ne', one_smul]]
        refine (norm_inv_smul_integral_le hy_pos
          (hint.sub (intervalIntegrable_const (μ := volume))) fun s hs ↦ ?_).trans_lt
          (half_lt_self hε)
        simpa [dist_eq_norm] using (hδ₁ ⟨hs.1.le, hs.2.trans hy.2⟩ (by
          rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
          exact hs.2.trans_lt (by simpa [Real.dist_eq, abs_of_pos hy_pos] using hy_dist))).le
    · have hp := intervalIntegral.continuousOn_primitive_interval' (μ := volume) (b₁ := 0)
        (b₂ := T) (a := 0) ((hu_cont_F u).intervalIntegrable_of_Icc hT_pos.le)
        (by rw [uIcc_of_le hT_pos.le]; exact ⟨le_rfl, hT_pos.le⟩)
      rw [uIcc_of_le hT_pos.le] at hp
      have hev : (fun y ↦ y⁻¹ • ∫ s in (0 : ℝ)..y, F (s, extIcc hT_pos.le u.1 s))
          =ᶠ[𝓝[Icc 0 T] x] Φ_fun u := Filter.eventually_of_mem
        (nhdsWithin_le_nhds (isOpen_Ioi.mem_nhds hx_pos)) fun y hy ↦ by
          simp only [Φ_fun, ne_of_gt hy, ↓reduceIte]
      exact ((continuousAt_inv₀ hx_pos.ne').continuousWithinAt.smul (hp x hx)).congr_of_eventuallyEq
        hev.symm (by simp [Φ_fun, hx_pos.ne'])
  let Φ : B → B := fun u ↦
    ⟨⟨(Icc 0 T).domRestrict (Φ_fun u), continuousOn_iff_continuous_domRestrict.mp (hΦ_cont u)⟩,
      (mem_anchoredClosedBall_iff hr_pos.le).mpr ⟨by simp [Φ_fun], fun x ↦ by
        rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
        · simp [Φ_fun, hx0, mem_closedBall_self hr_pos.le]
        · simp only [ContinuousMap.coe_mk, domRestrict_apply, Φ_fun, hx_pos.ne', ↓reduceIte,
            mem_closedBall_iff_norm]
          have hint := ((hu_cont_F u).mono
            (Icc_subset_Icc_right x.2.2)).intervalIntegrable_of_Icc (μ := volume) x.2.1
          rw [show (x.1⁻¹ • ∫ s in (0 : ℝ)..x.1, F (s, extIcc hT_pos.le u.1 s)) - w₀ =
              x.1⁻¹ • ∫ s in (0 : ℝ)..x.1, (F (s, extIcc hT_pos.le u.1 s) - w₀) by
            rw [intervalIntegral.integral_sub hint (intervalIntegrable_const (μ := volume)),
              intervalIntegral.integral_const, sub_zero, smul_sub, smul_smul,
              inv_mul_cancel₀ hx_pos.ne', one_smul]]
          refine norm_inv_smul_integral_le hx_pos
            (hint.sub (intervalIntegrable_const (μ := volume))) fun s hs ↦ ?_
          have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans x.2.2⟩
          refine hF_self s hs_mem _ ?_
          rw [extIcc_eq_of_mem hT_pos.le u.1 hs_mem]
          exact ((mem_anchoredClosedBall_iff hr_pos.le).mp u.2).2 ⟨s, hs_mem⟩⟩⟩
  have hΦ_con : ContractingWith (1 / 2 : ℝ≥0) Φ := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
    rw [Subtype.dist_eq, ContinuousMap.dist_le (mul_nonneg (by norm_num) dist_nonneg)]
    intro x; rcases eq_or_lt_of_le x.2.1 with hx0 | hx_pos
    · have hx0' : (x : ℝ) = 0 := hx0.symm
      simp only [Φ, ContinuousMap.coe_mk, domRestrict_apply, Φ_fun, hx0', ↓reduceIte, dist_self]
      exact mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (dist_nonneg (x := u) (y := v))
    · simp only [Φ, ContinuousMap.coe_mk, domRestrict_apply, Φ_fun, hx_pos.ne', ↓reduceIte,
        dist_eq_norm, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      have hint_u := ((hu_cont_F u).mono
        (Icc_subset_Icc_right x.2.2)).intervalIntegrable_of_Icc (μ := volume) x.2.1
      have hint_v := ((hu_cont_F v).mono
        (Icc_subset_Icc_right x.2.2)).intervalIntegrable_of_Icc (μ := volume) x.2.1
      rw [← smul_sub, ← intervalIntegral.integral_sub hint_u hint_v]
      refine norm_inv_smul_integral_le hx_pos (hint_u.sub hint_v) fun s hs ↦ ?_
      have hs_mem : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.trans x.2.2⟩
      refine (hF_lip_r s ⟨hs_mem.1, hs_mem.2.trans hT_lt_r.le⟩ _ (by
        rw [extIcc_eq_of_mem hT_pos.le u.1 hs_mem]
        exact ((mem_anchoredClosedBall_iff hr_pos.le).mp u.2).2 ⟨s, hs_mem⟩) _ (by
        rw [extIcc_eq_of_mem hT_pos.le v.1 hs_mem]
        exact ((mem_anchoredClosedBall_iff hr_pos.le).mp v.2).2 ⟨s, hs_mem⟩)).trans ?_
      gcongr; rw [extIcc_eq_of_mem hT_pos.le u.1 hs_mem, extIcc_eq_of_mem hT_pos.le v.1 hs_mem,
        ← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist (f := u.1) (g := v.1) ⟨s, hs_mem⟩
  let u₀ : B := hΦ_con.fixedPoint Φ
  let w : ℝ → E := extIcc hT_pos.le u₀.1
  have hw_cont : ContinuousOn w (Icc 0 T) := (continuous_extIcc hT_pos.le u₀.1).continuousOn
  have hw0 : w 0 = w₀ := by
    dsimp only [w]; rw [extIcc_eq_of_mem hT_pos.le u₀.1 ⟨le_rfl, hT_pos.le⟩]
    exact ((mem_anchoredClosedBall_iff hr_pos.le).mp u₀.2).1
  have hw_r : ∀ x ∈ Icc 0 T, w x ∈ closedBall w₀ r := fun x hx ↦ by
    dsimp only [w]; rw [extIcc_eq_of_mem hT_pos.le u₀.1 hx]
    exact ((mem_anchoredClosedBall_iff hr_pos.le).mp u₀.2).2 ⟨x, hx⟩
  have hw_ball : ∀ x ∈ Icc 0 T, w x ∈ ball w₀ δ :=
    fun x hx ↦ closedBall_subset_ball hr_lt_δ (hw_r x hx)
  have hw_eq : ∀ x ∈ Ioc 0 T, w x = x⁻¹ • ∫ s in (0 : ℝ)..x, F (s, w s) := fun x hx ↦ by
    have hpt := congrArg (fun v : B ↦ v.1 ⟨x, ⟨hx.1.le, hx.2⟩⟩) hΦ_con.fixedPoint_isFixedPt
    simp only [Φ, ContinuousMap.coe_mk, domRestrict_apply, Φ_fun, hx.1.ne', ↓reduceIte] at hpt
    dsimp only [w]; rw [extIcc_eq_of_mem hT_pos.le u₀.1 ⟨hx.1.le, hx.2⟩, ← hpt]
  have hw_deriv : ∀ x ∈ Ioo 0 T, HasDerivAt w (x⁻¹ • (F (x, w x) - w x)) x := by
    intro x hx
    let g : ℝ → E := fun s ↦ F (clampIcc hT_pos.le s, extIcc hT_pos.le u₀.1 s)
    have hg_cont : Continuous g := by
      have hc := (hu_cont_F u₀).comp_continuous
        (continuous_subtype_val.comp (continuous_clampIcc hT_pos.le))
        fun s ↦ (clampIcc hT_pos.le s).2
      refine hc.congr fun s ↦ ?_
      simp only [Function.comp_apply, g, extIcc]
      exact congrArg (fun z ↦ F (↑(clampIcc hT_pos.le s), u₀.1 z))
        (Subtype.ext (clampIcc_val_of_mem hT_pos.le (clampIcc hT_pos.le s).2))
    have hg_eq : ∀ s ∈ Icc 0 T, g s = F (s, w s) := fun s hs ↦ by
      simp [g, w, clampIcc_val_of_mem hT_pos.le hs]
    have hG_deriv : HasDerivAt (fun y ↦ ∫ s in (0 : ℝ)..y, g s) (F (x, w x)) x := by
      rw [← hg_eq x (Ioo_subset_Icc_self hx)]
      exact intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 x)
        hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt
    have hev_w : (fun y ↦ y⁻¹ • ∫ s in (0 : ℝ)..y, g s) =ᶠ[𝓝 x] w :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy ↦ by
        rw [hw_eq y ⟨hy.1, hy.2.le⟩]
        exact congrArg (y⁻¹ • ·) (intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le hy.1.le] at hs; exact hg_eq s ⟨hs.1, hs.2.trans hy.2.le⟩)
    have hGx : ∫ s in (0 : ℝ)..x, g s = x • w x := by
      rw [hw_eq x ⟨hx.1, hx.2.le⟩, smul_smul, mul_inv_cancel₀ hx.1.ne', one_smul]
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hx.1.le] at hs; exact hg_eq s ⟨hs.1, hs.2.trans hx.2.le⟩
    refine (((hasDerivAt_id' x).inv hx.1.ne').smul hG_deriv |>.congr_of_eventuallyEq
      hev_w.symm).congr_deriv ?_
    have hinv_eq : (-1 / x ^ 2) * x = -x⁻¹ := by field_simp [hx.1.ne']
    rw [Pi.inv_apply, hGx, smul_smul, hinv_eq, neg_smul, ← sub_eq_add_neg, smul_sub]
  have hw_cd : ContDiffOn ℝ 1 w (Ioo 0 T) := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun x hx ↦ (hw_deriv x hx).differentiableAt.differentiableWithinAt,
      fun h ↦ absurd h (by simp), ?_⟩
    rw [contDiffOn_zero]
    exact (((continuousOn_id (α := ℝ)).inv₀ fun (x : ℝ) (hx : x ∈ Ioo 0 T) ↦ hx.1.ne').smul
      (((hu_cont_F u₀).mono Ioo_subset_Icc_self).sub (hw_cont.mono Ioo_subset_Icc_self))).congr
      fun x hx ↦ (hw_deriv x hx).deriv
  refine ⟨T, ⟨hT_pos, hT_lt_δ.le⟩, w, hw_cont, hw_cd, hw0,
    fun x hx ↦ hw_ball x (Ico_subset_Icc_self hx),
    fun x hx ↦ hw_eq x (Ioo_subset_Ioc_self hx), hw_deriv, ?_⟩
  intro T' w' hw'_cont hw'0 hw'_ball hw'_eq
  rcases le_or_gt (min T T') 0 with hmin | hmin_pos
  · intro x hx; have hx0 : x = 0 := le_antisymm (hx.2.trans hmin) hx.1; subst hx0
    exact hw'0.trans hw0.symm
  · have hEq_Ico : EqOn w' w (Ico 0 (min T T')) := fun x hx ↦ by
      let T₁ : ℝ := (x + min T T') / 2
      have hT₁_pos : 0 < T₁ := by dsimp only [T₁]; linarith [hx.1, hx.2]
      have hT₁_lt : T₁ < min T T' := by dsimp only [T₁]; linarith [hx.2]
      have hT₁_T : T₁ < T := hT₁_lt.trans_le (min_le_left _ _)
      have hT₁_T' : T₁ < T' := hT₁_lt.trans_le (min_le_right _ _)
      have hx_le : x ≤ T₁ := by dsimp only [T₁]; linarith [hx.2]
      refine singularIntegral_uniqueness_sub hr_pos hT_lt_δ hT_lt_r hT₁_pos hT₁_T hF_cd
        hF_lip_r hw_cont hw0 hw_r hw_ball hw_eq (hw'_cont.mono (Icc_subset_Icc_right hT₁_T'.le))
        hw'0 (fun s hs ↦ ?_) (fun z hz ↦ hw'_eq z ⟨hz.1, hz.2.trans_lt hT₁_T'⟩) ⟨hx.1, hx_le⟩
      rcases eq_or_lt_of_le hs.1 with rfl | hs_pos
      · simpa [hw'0] using mem_ball_self (x := w₀) hδ
      · exact hw'_ball s ⟨hs_pos, hs.2.trans_lt hT₁_T'⟩
    exact eqOn_Icc_of_eqOn_Ico hmin_pos (hw'_cont.mono (Icc_subset_Icc_right (min_le_right _ _)))
      (hw_cont.mono (Icc_subset_Icc_right (min_le_left _ _))) hEq_Ico

end SingularIntegral

/-! ### 2. Matrix Exponential Polynomial Bound and Backward Decay Rigidity -/

section MatrixExp

private def ofRealVec {m : ℕ} (v : Fin m → ℝ) : Fin m → ℂ := fun i ↦ (v i : ℂ)

private def ofRealVecCLM (m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin m → ℂ) where
  toFun := ofRealVec
  map_add' _ _ := by ext i; simp [ofRealVec]
  map_smul' _ _ := by ext i; simp [ofRealVec]
  cont := continuous_pi fun i ↦ Complex.continuous_ofReal.comp (continuous_apply i)

private lemma norm_ofRealVec {m : ℕ} (v : Fin m → ℝ) : ‖ofRealVec v‖ = ‖v‖ := by
  apply le_antisymm
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ by
      simpa [ofRealVec] using norm_le_pi_norm v i
  · exact (pi_norm_le_iff_of_nonneg (norm_nonneg (ofRealVec v))).mpr fun i ↦ by
      simpa [ofRealVec] using norm_le_pi_norm (ofRealVec v) i

private lemma exp_smul_ofRealVec {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ) (t : ℝ)
    (v : Fin m → ℝ) :
    ofRealVec (NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin) v) =
      NormedSpace.exp
        ((t : ℂ) • LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin)
        (ofRealVec v) := by
  let B_ℝ := LinearMap.toContinuousLinearMap B.mulVecLin
  let B_ℂ := LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin
  have hB_eq : ∀ u : Fin m → ℝ, B_ℂ (ofRealVec u) = ofRealVec (B_ℝ u) := fun u ↦ by
    ext i; simp [B_ℂ, B_ℝ, ofRealVec, Matrix.mulVec, dotProduct]
  have hpow : ∀ n : ℕ, (B_ℂ ^ n) (ofRealVec v) = ofRealVec ((B_ℝ ^ n) v) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hB_eq]
  have h1 := ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (t • B_ℝ)).mapL
    (ContinuousLinearMap.apply ℝ (Fin m → ℝ) v)).mapL (ofRealVecCLM m)
  have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) ((t : ℂ) • B_ℂ)).mapL
    (ContinuousLinearMap.apply ℂ (Fin m → ℂ) (ofRealVec v))
  refine h1.unique (h2.congr_fun fun n ↦ ?_)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, smul_pow, smul_smul, hpow,
    ofRealVecCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
  ext i; simp [ofRealVec]

private lemma isRoot_charpoly_of_mulVec_eq_smul {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    {μ : ℂ} {u : Fin m → ℂ} (hu : u ≠ 0)
    (hBu : (B.map (algebraMap ℝ ℂ)).mulVec u = μ • u) :
    (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨u, hu, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.scalar_apply]
  ext i; have hi := congrFun hBu i
  simp only [Pi.sub_apply, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    at hi ⊢
  rw [hi, sub_self]

private lemma re_nonpos_of_mem_maxGenEigenspace {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ 0)
    {μ : ℂ} {u : Fin m → ℂ} (hu : u ≠ 0)
    (hmem : u ∈ Module.End.maxGenEigenspace
      (LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin).toLinearMap μ) :
    μ.re ≤ 0 := by
  classical
  let B_ℂ := LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin
  have hnil : ∃ n : ℕ, ((B_ℂ.toLinearMap - μ • (1 : Module.End ℂ (Fin m → ℂ))) ^ (n + 1)) u =
      0 := by
    obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace B_ℂ.toLinearMap μ u).mp hmem
    cases k with | zero => exact absurd hk hu | succ n => exact ⟨n, hk⟩
  let n : ℕ := Nat.find hnil
  have hn_ne : ((B_ℂ.toLinearMap - μ • (1 : Module.End ℂ (Fin m → ℂ))) ^ n) u ≠ 0 := by
    cases hn : n with | zero => simpa using hu | succ k => exact Nat.find_min hnil (by omega)
  let w : Fin m → ℂ := ((B_ℂ.toLinearMap - μ • (1 : Module.End ℂ (Fin m → ℂ))) ^ n) u
  have hw_eig : (B.map (algebraMap ℝ ℂ)).mulVec w = μ • w := by
    have hkill : (B_ℂ.toLinearMap - μ • (1 : Module.End ℂ (Fin m → ℂ))) w = 0 := by
      dsimp only [w]; rw [← mul_apply_eq_comp, ← pow_succ']; exact Nat.find_spec hnil
    simp only [LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self] at hkill
    exact sub_eq_zero.mp hkill
  exact hB μ (isRoot_charpoly_of_mulVec_eq_smul B hn_ne hw_eig)

private lemma norm_exp_smul_single_le {m' : ℕ} (B : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ)
    (hB : ∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ 0)
    (k : Fin (m' + 1)) :
    ∃ Ck ≥ 0, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp
          ((t : ℂ) • LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin)
          (Pi.single k (1 : ℂ))‖ ≤ Ck * (1 + t) ^ (m' + 1) := by
  classical
  let B_ℂ := LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin
  have htop : (Pi.single k (1 : ℂ) : Fin (m' + 1) → ℂ) ∈
      ⨆ μ : ℂ, Module.End.maxGenEigenspace B_ℂ.toLinearMap μ := by
    rw [Module.End.iSup_maxGenEigenspace_eq_top B_ℂ.toLinearMap]; trivial
  obtain ⟨f, hf_mem, hf_sum⟩ := (Submodule.mem_iSup_iff_exists_finsupp
    (fun μ : ℂ ↦ Module.End.maxGenEigenspace B_ℂ.toLinearMap μ) (Pi.single k (1 : ℂ))).mp htop
  let s : Finset ℂ := f.support
  have hs_sum : ∑ μ ∈ s, f μ = Pi.single k (1 : ℂ) := by simpa [s, Finsupp.sum] using hf_sum
  let Ck : ℝ := ∑ μ ∈ s, ∑ j ∈ Finset.range (m' + 1),
    ‖((B_ℂ - μ • (1 : (Fin (m' + 1) → ℂ) →L[ℂ] (Fin (m' + 1) → ℂ))) ^ j) (f μ)‖ /
      (j.factorial : ℝ)
  refine ⟨Ck, Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity,
    fun t ht ↦ ?_⟩
  have hterm : ∀ μ ∈ s, ‖NormedSpace.exp ((t : ℂ) • B_ℂ) (f μ)‖ ≤
      (∑ j ∈ Finset.range (m' + 1),
        ‖((B_ℂ - μ • (1 : (Fin (m' + 1) → ℂ) →L[ℂ] (Fin (m' + 1) → ℂ))) ^ j) (f μ)‖ /
          (j.factorial : ℝ)) * (1 + t) ^ (m' + 1) := by
    intro μ hμ
    have hre : μ.re ≤ 0 :=
      re_nonpos_of_mem_maxGenEigenspace B hB (Finsupp.mem_support_iff.mp hμ) (hf_mem μ)
    have hgen : f μ ∈ Module.End.genEigenspace B_ℂ.toLinearMap μ (m' + 1) := by
      have hmem' : f μ ∈ Module.End.genEigenspace B_ℂ.toLinearMap μ
          (Module.finrank ℂ (Fin (m' + 1) → ℂ)) := by
        rw [← Module.End.maxGenEigenspace_eq_genEigenspace_finrank]; exact hf_mem μ
      rwa [Module.finrank_fin_fun ℂ] at hmem'
    rw [ContinuousLinearMap.exp_smul_apply_of_mem_genEigenspace B_ℂ hgen t, norm_smul,
      Complex.norm_exp]
    have hexp_le : Real.exp ((μ * (t : ℂ)).re) ≤ 1 := by
      have hmul_re : (μ * (t : ℂ)).re = μ.re * t := by simp
      rw [hmul_re, Real.exp_le_one_iff]; exact mul_nonpos_of_nonpos_of_nonneg hre ht
    have hsum_le : ‖∑ j ∈ Finset.range (m' + 1), ((t : ℂ) ^ j / (j.factorial : ℂ)) •
          (((B_ℂ - μ • (1 : (Fin (m' + 1) → ℂ) →L[ℂ] (Fin (m' + 1) → ℂ))) ^ j) (f μ))‖ ≤
        (∑ j ∈ Finset.range (m' + 1),
          ‖((B_ℂ - μ • (1 : (Fin (m' + 1) → ℂ) →L[ℂ] (Fin (m' + 1) → ℂ))) ^ j) (f μ)‖ /
            (j.factorial : ℝ)) * (1 + t) ^ (m' + 1) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      rw [norm_smul, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht,
        Complex.norm_natCast]
      have ht_pow : t ^ j ≤ (1 + t) ^ (m' + 1) :=
        (pow_le_pow_left₀ ht (by linarith) j).trans
          (pow_le_pow_right₀ (by linarith) (Finset.mem_range.mp hj).le)
      calc (t ^ j / (j.factorial : ℝ)) *
            ‖((B_ℂ - μ • (1 : (Fin (m' + 1) → ℂ) →L[ℂ] (Fin (m' + 1) → ℂ))) ^ j) (f μ)‖
          ≤ ((1 + t) ^ (m' + 1) / (j.factorial : ℝ)) *
              ‖((B_ℂ - μ • (1 : (Fin (m' + 1) → ℂ) →L[ℂ] (Fin (m' + 1) → ℂ))) ^ j) (f μ)‖ := by
            gcongr
        _ = _ := by ring
    exact (mul_le_mul hexp_le hsum_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  calc ‖NormedSpace.exp ((t : ℂ) • B_ℂ) (Pi.single k (1 : ℂ))‖
      = ‖∑ μ ∈ s, NormedSpace.exp ((t : ℂ) • B_ℂ) (f μ)‖ := by rw [← map_sum, hs_sum]
    _ ≤ ∑ μ ∈ s, ‖NormedSpace.exp ((t : ℂ) • B_ℂ) (f μ)‖ := norm_sum_le _ _
    _ ≤ _ := Finset.sum_le_sum hterm
    _ = Ck * (1 + t) ^ (m' + 1) := by rw [← Finset.sum_mul]

private lemma ofRealVec_eq_sum_single {m : ℕ} (v : Fin m → ℝ) :
    ofRealVec v = ∑ k : Fin m, (v k : ℂ) • Pi.single k (1 : ℂ) := by
  ext i
  simp only [ofRealVec, Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  simp

private lemma norm_exp_smul_le_of_basis {m' : ℕ} (B : Matrix (Fin (m' + 1)) (Fin (m' + 1)) ℝ)
    (Ck : Fin (m' + 1) → ℝ)
    (hCk : ∀ k (t : ℝ), 0 ≤ t → ‖NormedSpace.exp ((t : ℂ) •
      LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin) (Pi.single k 1)‖ ≤
      Ck k * (1 + t) ^ (m' + 1))
    {t : ℝ} (ht : 0 ≤ t) (v : Fin (m' + 1) → ℝ) :
    ‖NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin) v‖ ≤
      max 1 (∑ k : Fin (m' + 1), Ck k) * (1 + t) ^ (m' + 1) * ‖v‖ := by
  let B_ℂ := LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin
  rw [← norm_ofRealVec (NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin) v),
    exp_smul_ofRealVec, ofRealVec_eq_sum_single, map_sum]
  have h1 : ‖∑ k : Fin (m' + 1), NormedSpace.exp ((t : ℂ) • B_ℂ)
      ((v k : ℂ) • Pi.single k (1 : ℂ))‖ ≤
      ∑ k : Fin (m' + 1), ‖NormedSpace.exp ((t : ℂ) • B_ℂ)
        ((v k : ℂ) • Pi.single k (1 : ℂ))‖ := norm_sum_le Finset.univ _
  have h2 : ∑ k : Fin (m' + 1), ‖NormedSpace.exp ((t : ℂ) • B_ℂ)
      ((v k : ℂ) • Pi.single k (1 : ℂ))‖ ≤
      ∑ k : Fin (m' + 1), ‖v‖ * (Ck k * (1 + t) ^ (m' + 1)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (by simpa [Real.norm_eq_abs] using norm_le_pi_norm v k) (hCk k t ht)
      (norm_nonneg _) (norm_nonneg _)
  have h3 : ∑ k : Fin (m' + 1), ‖v‖ * (Ck k * (1 + t) ^ (m' + 1)) =
      (∑ k : Fin (m' + 1), Ck k) * (1 + t) ^ (m' + 1) * ‖v‖ := by
    rw [← Finset.mul_sum, ← Finset.sum_mul]; ring
  have h4 : (∑ k : Fin (m' + 1), Ck k) * (1 + t) ^ (m' + 1) * ‖v‖ ≤
      max 1 (∑ k : Fin (m' + 1), Ck k) * (1 + t) ^ (m' + 1) * ‖v‖ := by
    gcongr; exact le_max_right _ _
  exact (h1.trans h2).trans (by rw [h3]; exact h4)

/-- **Polynomial growth bound for matrix exponentials in the closed left half-plane.**
If every complex root `μ` of `(B.map (algebraMap ℝ ℂ)).charpoly` satisfies `μ.re ≤ 0`, then
there exists `C > 0` such that `‖NormedSpace.exp (t • B_clm)‖ ≤ C * (1 + t) ^ m` for all
`t ≥ 0`. -/
theorem exists_norm_exp_smul_le_pow {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ 0) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t →
      ‖NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin)‖ ≤ C * (1 + t) ^ m := by
  cases m with
  | zero =>
    refine ⟨1, one_pos, fun t _ ↦ ?_⟩
    rw [Subsingleton.elim (NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin)) 0,
      norm_zero]; norm_num
  | succ m' =>
    choose Ck _ hCk_bd using norm_exp_smul_single_le B hB
    refine ⟨max 1 (∑ k : Fin (m' + 1), Ck k), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
      fun t ht ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (lt_of_lt_of_le zero_lt_one
        (le_max_left _ _)).le (pow_nonneg (by positivity) _))
        (norm_exp_smul_le_of_basis B Ck hCk_bd ht)⟩

/-- **Backward decay rigidity for matrix exponentials in the closed left half-plane.**
If every complex root `μ` of `(B.map (algebraMap ℝ ℂ)).charpoly` satisfies `μ.re ≤ 0` and
`NormedSpace.exp (t • B_clm) v → 0` as `t → -∞`, then `v = 0`. -/
theorem eq_zero_of_tendsto_exp_smul_atBot {m : ℕ} (B : Matrix (Fin m) (Fin m) ℝ)
    (hB : ∀ μ : ℂ, (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot μ → μ.re ≤ 0)
    {v : Fin m → ℝ}
    (hv : Tendsto
      (fun t : ℝ ↦ NormedSpace.exp (t • LinearMap.toContinuousLinearMap B.mulVecLin) v)
      atBot (𝓝 0)) : v = 0 := by
  by_contra hv0
  let B_ℝ := LinearMap.toContinuousLinearMap B.mulVecLin
  let B_ℂ := LinearMap.toContinuousLinearMap (B.map (algebraMap ℝ ℂ)).mulVecLin
  let u : Fin m → ℂ := ofRealVec v
  have hu0 : u ≠ 0 := fun hu ↦ hv0 (by
    rw [← norm_le_zero_iff, ← norm_ofRealVec v]; change ‖u‖ ≤ 0; rw [hu, norm_zero])
  have hlim_neg : Tendsto (fun t : ℝ ↦ NormedSpace.exp ((t : ℂ) • (-B_ℂ)) u) atTop (𝓝 0) := by
    have hcomp := hv.comp tendsto_neg_atTop_atBot
    have h0 : ofRealVec (0 : Fin m → ℝ) = 0 := by ext i; simp [ofRealVec]
    have hofReal : Tendsto (fun t : ℝ ↦ ofRealVec (NormedSpace.exp ((-t) • B_ℝ) v))
        atTop (𝓝 0) := h0 ▸ (ofRealVecCLM m).continuous.continuousAt.tendsto.comp hcomp
    refine hofReal.congr fun t ↦ ?_
    rw [exp_smul_ofRealVec]
    change NormedSpace.exp (((-t : ℝ) : ℂ) • B_ℂ) u = NormedSpace.exp ((t : ℂ) • (-B_ℂ)) u
    rw [Complex.ofReal_neg, neg_smul, smul_neg]
  obtain ⟨α, ν, k, β, w, hk, _, hw_ne, hw_eig, hw_lin, hasymp⟩ :=
    (-B_ℂ).exists_dominant_oscillatory_asymptotic hu0
  have hα_nn : 0 ≤ α := by
    let i₀ : Fin k := ⟨0, hk⟩
    have hroot : (B.map (algebraMap ℝ ℂ)).charpoly.IsRoot
        (-((α : ℂ) + (β i₀ : ℂ) * Complex.I)) := by
      refine isRoot_charpoly_of_mulVec_eq_smul B (hw_ne i₀) ?_
      have hi := hw_eig i₀; rw [neg_apply] at hi
      change -(B.map (algebraMap ℝ ℂ)).mulVec (w i₀) = ((α : ℂ) + (β i₀ : ℂ) * Complex.I) • w i₀
        at hi
      rw [neg_eq_iff_eq_neg, ← neg_smul] at hi; exact hi
    have hre := hB _ hroot
    simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, Complex.ofReal_im] at hre
    linarith
  have hy_lim : Tendsto
      (fun t : ℝ ↦ (Real.exp (-α * t) * (t ^ ν)⁻¹) • NormedSpace.exp ((t : ℂ) • (-B_ℂ)) u)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t : ℝ ↦ ‖NormedSpace.exp ((t : ℂ) • (-B_ℂ)) u‖) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : Real.exp (-α * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have h2 : (t ^ ν)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ ht)
      calc Real.exp (-α * t) * (t ^ ν)⁻¹ * ‖NormedSpace.exp ((t : ℂ) • (-B_ℂ)) u‖
          ≤ (1 * 1) * ‖NormedSpace.exp ((t : ℂ) • (-B_ℂ)) u‖ := by gcongr
        _ = ‖NormedSpace.exp ((t : ℂ) • (-B_ℂ)) u‖ := by ring
    · simpa using hlim_neg.norm
  have hprof_lim : Tendsto
      (fun t : ℝ ↦ (0 : Fin m → ℂ) -
        ∑ i : Fin k, Complex.exp (Complex.I * (β i : ℂ) * (t : ℂ)) • w i)
      atTop (𝓝 0) := by
    have hsub := (hy_lim.sub hasymp).neg
    rw [sub_self, neg_zero] at hsub
    exact hsub.congr fun t ↦ by rw [sub_sub_cancel, zero_sub]
  obtain ⟨T, _, hT_lim⟩ := ODE.exists_tendsto_profile_of_asymptotic β w hprof_lim
  exact ODE.sum_exp_I_smul_ne_zero hk β hw_lin 0
    (tendsto_nhds_unique tendsto_const_nhds (hT_lim 0)).symm

end MatrixExp

end ODE

end
