/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.HarnackEnergy

import PaperLib.Analysis.PDE.MongeAmpere.LinearizedBarrier
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.Sobolev.Poincare.Wirtinger.Basic

/-!
# Quantitative Harnack Inequality and Oscillation Decay for Linearized Monge–Ampère

This module establishes the measure-to-pointwise Harnack inequality and homogeneous oscillation
decay for classical driftless linearized Monge–Ampère supersolutions (`L_{u, 0} w ≤ 0`) on
normalized sections `S ⊆ ℝⁿ` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `n ≥ 1`):

* `mongeAmpere_const_smul_identities`: scaling identities under positive scalar multiplication of
  the potential `u`.
* `linearizedMongeAmpere_measure_harnack`: combining the `L¹` gradient bound for `log(w + ε)`
  (`setLIntegral_enorm_fderiv_log_le` from `HarnackEnergy`) with the convex Poincaré–Wirtinger
  inequality (`TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex`, `p = 1`), Markov's
  inequality on `S_{s₀} \ {w > e^{-M}}`, and `linearizedMongeAmpere_small_complement_lower_bound`.
* `linearizedMongeAmpere_hom_osc_decay`: oscillation contraction on `{u ≤ s}` for homogeneous
  solutions `L_{u, 0} w = 0`.
-/

public section

noncomputable section

open PaperLib.PDE (det_mongeAmpereHessian mongeAmpereCofactor mongeAmpereCofactor_def mongeAmpereDet
  mongeAmpereHessian mongeAmpereHessian_apply)
namespace TauCeti.PDE

open Filter InnerProductSpace Matrix _root_.MeasureTheory Metric Module Set
open TopologicalSpace Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### Section 3: Measure-to-pointwise Harnack inequality -/

/-- Scaling identities for `mongeAmpereHessian`, `mongeAmpereDet`, `mongeAmpereCofactor`, and
`linearizedMongeAmpereDriftOp` under positive scalar multiplication of the potential `u`. -/
theorem mongeAmpere_const_smul_identities {n : ℕ}
    {u v : EuclideanSpace ℝ (Fin n) → ℝ} {c : ℝ}
    (x : EuclideanSpace ℝ (Fin n)) :
    mongeAmpereHessian (c • u) x = c • mongeAmpereHessian u x ∧
    mongeAmpereDet (c • u) x = c ^ n * mongeAmpereDet u x ∧
    mongeAmpereCofactor (c • u) x = c ^ (n - 1) • mongeAmpereCofactor u x ∧
    linearizedMongeAmpereDriftOp (c • u) 0 v x =
      c ^ (n - 1) * linearizedMongeAmpereDriftOp u 0 v x := by
  have hH : mongeAmpereHessian (c • u) x = c • mongeAmpereHessian u x := by
    ext i j
    simp only [mongeAmpereHessian_apply, Matrix.smul_apply, smul_eq_mul]
    have h1 : fderiv ℝ (c • u) = c • fderiv ℝ u :=
      fderiv_const_smul_field (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n)) (F := ℝ) (f := u) c
    have h2 : fderiv ℝ (c • fderiv ℝ u) = c • fderiv ℝ (fderiv ℝ u) :=
      fderiv_const_smul_field (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))
        (F := EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (f := fderiv ℝ u) c
    rw [h1, h2]
    rfl
  have hdet : mongeAmpereDet (c • u) x = c ^ n * mongeAmpereDet u x := by
    rw [← det_mongeAmpereHessian, hH, Matrix.det_smul, Fintype.card_fin, det_mongeAmpereHessian]
  have hcof : mongeAmpereCofactor (c • u) x = c ^ (n - 1) • mongeAmpereCofactor u x := by
    rw [mongeAmpereCofactor_def, hH, Matrix.adjugate_smul, Fintype.card_fin,
      mongeAmpereCofactor_def]
  have hop : linearizedMongeAmpereDriftOp (c • u) 0 v x =
      c ^ (n - 1) * linearizedMongeAmpereDriftOp u 0 v x := by
    rw [linearizedMongeAmpereDriftOp_eq_sum_add_inner,
      linearizedMongeAmpereDriftOp_eq_sum_add_inner, Pi.zero_apply,
      inner_zero_left, add_zero, add_zero, hcof, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  exact ⟨hH, hdet, hcof, hop⟩

/-- **Measure-to-pointwise weak Harnack inequality for driftless linearized Monge–Ampère
supersolutions** on normalized sections `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `n ≥ 1`):
if `u ∈ C(closure S) ∩ C³(S)` is convex with `0 ≤ u` on `S`, `u = 1` on `frontier S`,
`lam ≤ det D²u ≤ Lam`, and `w ∈ C²(S)` satisfies `0 ≤ w` and `L_{u, 0} w ≤ 0` on `S`,
and the superlevel set `{x ∈ S | u x < s₀ ∧ 1 ≤ w x}` has measure at least `c_vol > 0`,
then for any `s_in < s₀`, `w` is bounded below on `{x ∈ S | u x ≤ s_in}` by a positive universal
constant `c_H(n, r₁, r₂, lam, Lam, s₀, s_in, c_vol) ∈ (0, 1)`. -/
theorem linearizedMongeAmpere_measure_harnack {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ lam Lam s₀ s_in c_vol : ℝ}
    (hr₁ : 0 < r₁) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) (hsin : s_in < s₀) (hcvol : 0 < c_vol) :
    ∃ c_H : ℝ, 0 < c_H ∧ c_H < 1 ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u w : EuclideanSpace ℝ (Fin n) → ℝ}
        (_hu_cd : ContDiffOn ℝ 3 u S) (_hu_conv : ConvexOn ℝ S u)
        (_hu_cont : ContinuousOn u (closure S))
        (_hu_nn : ∀ x ∈ S, 0 ≤ u x) (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
        (_hw_cd : ContDiffOn ℝ 2 w S) (_hw_nn : ∀ x ∈ S, 0 ≤ w x)
        (_hw_super : ∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 w x ≤ 0),
        c_vol ≤ volume.real {x ∈ S | u x < s₀ ∧ 1 ≤ w x} →
        ∀ x ∈ S, u x ≤ s_in → c_H ≤ w x := by
  have hLam_pos : 0 < Lam := lt_of_lt_of_le hlam hlamLam
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨C_grad, hCg_pos, hCg⟩ :=
    setLIntegral_enorm_fderiv_log_le hn hr₁ (r₂ := r₂) hlam hlamLam hs₀1
  obtain ⟨C_bar, hCb_pos, hCb⟩ := linearizedMongeAmpere_small_complement_lower_bound (n := n) hn
  set ω₁ : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1)
  have hω₁_nn : 0 ≤ ω₁ := ENNReal.toReal_nonneg
  set r₂' : ℝ := max r₂ 1
  have hr₂'_pos : 0 < r₂' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set V_B : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r₂')
  have hVB_nn : 0 ≤ V_B := ENNReal.toReal_nonneg
  set C_P : ℝ := ω₁ * (2 * r₂') ^ (n + 1) / c_vol
  have hCP_nn : 0 ≤ C_P := by positivity
  set δ_gap : ℝ := (s₀ - s_in) / (2 * s₀)
  have hδ_pos : 0 < δ_gap := div_pos (sub_pos.mpr hsin) (by linarith)
  set Lam_s : ℝ := (s₀⁻¹) ^ n * Lam
  have hLams_pos : 0 < Lam_s := by positivity
  set M : ℝ := 2 + (C_bar / δ_gap) ^ n * Lam_s * V_B * (C_P * C_grad) + 1
  have hM_gt2 : 2 < M := by
    have hnn : 0 ≤ (C_bar / δ_gap) ^ n * Lam_s * V_B * (C_P * C_grad) := by positivity
    linarith
  set c_H : ℝ := min (δ_gap * Real.exp (-M)) (1 / 2)
  have hcH_pos : 0 < c_H := lt_min (mul_pos hδ_pos (Real.exp_pos _)) (by norm_num)
  have hcH_lt1 : c_H < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨c_H, hcH_pos, hcH_lt1, ?_⟩
  intro S instS hSo hSc hball₁ hball₂ u w hu_cd hu_conv hu_cont hu_nn hu_fr hdet
    hw_cd hw_nn hw_super hvolA x hxS hux_le
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  have hr₂_le : r₂ ≤ r₂' := le_max_left _ _
  have hball₂' : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂' :=
    hball₂.trans (ball_subset_ball hr₂_le)
  have hu_cd2 : ContDiffOn ℝ 2 u S := hu_cd.of_le (by norm_num)
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ S | u y < s₀}
  have hS₀_open : IsOpen S₀ := by
    have heq : S₀ = S ∩ u ⁻¹' Set.Iio s₀ := rfl
    rw [heq]
    exact hu_cd2.continuousOn.isOpen_inter_preimage hSo isOpen_Iio
  have hS₀_sub : S₀ ⊆ S := fun _ hy ↦ hy.1
  have hS₀_conv : Convex ℝ S₀ := by
    intro a ha b hb s t hs ht hst
    refine ⟨hSc ha.1 hb.1 hs ht hst, ?_⟩
    have hcv := hu_conv.2 ha.1 hb.1 hs ht hst
    simp only [smul_eq_mul] at hcv
    have hlt : s * u a + t * u b < s * s₀ + t * s₀ := by
      rcases eq_or_lt_of_le hs with rfl | hs_pos
      · have ht1 : t = 1 := by linarith
        subst ht1; linarith [hb.2]
      · nlinarith [ha.2, hb.2]
    have heq : s * s₀ + t * s₀ = s₀ := by rw [← add_mul, hst, one_mul]
    linarith
  have hS₀_bdd : Bornology.IsBounded S₀ := hSb.subset hS₀_sub
  obtain ⟨hK₀_comp, hK₀_sub⟩ := sublevel_compact_subset_open hSo hSb hu_cont hu_fr hs₀1
  have hcl_S₀_sub : closure S₀ ⊆ {y ∈ closure S | u y ≤ s₀} :=
    closure_minimal (fun y hy ↦ ⟨subset_closure hy.1, hy.2.le⟩) hK₀_comp.isClosed
  have hcl_S₀_S : closure S₀ ⊆ S := hcl_S₀_sub.trans hK₀_sub
  -- Measure estimate on `S₀ \ V_M` via Poincaré–Wirtinger (`p = 1`) and Markov.
  set ε : ℝ := Real.exp (-M)
  have hε_pos : 0 < ε := Real.exp_pos _
  let g : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦ Real.log (w y + ε)
  have hg_cd1 : ContDiffOn ℝ 1 g S₀ := by
    intro y hy
    have hwy : 0 < w y + ε := by linarith [hw_nn y hy.1]
    exact ((Real.contDiffAt_log.mpr hwy.ne').comp y
      (((hw_cd.of_le one_le_two).contDiffAt (hSo.mem_nhds hy.1)).add
        contDiffAt_const)).contDiffWithinAt
  let A : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ S | u y < s₀ ∧ 1 ≤ w y}
  have hA_sub : A ⊆ S₀ := fun _ hy ↦ ⟨hy.1, hy.2.1⟩
  have hA_lt_top : volume A ≠ ⊤ :=
    ((measure_mono (hA_sub.trans hS₀_sub)).trans_lt hSb.measure_lt_top).ne
  have hA_ne0 : volume A ≠ 0 := by
    intro h0
    have : volume.real A = 0 := by simp [Measure.real, h0]
    linarith
  have hvolA_pos : 0 < volume.real A := lt_of_lt_of_le hcvol hvolA
  have hgrad_g := hCg hSo hSc hball₁ hball₂ hε_pos hu_cd hu_conv hu_cont hu_nn hu_fr hdet
    hw_cd hw_nn hw_super
  have hpw := TauCeti.lintegral_enorm_sub_setAverage_rpow_le_of_convex (μ := volume)
    hS₀_conv hS₀_bdd hg_cd1 hA_sub hA_ne0 (p := 1) le_rfl
  simp only [ENNReal.rpow_one, Real.rpow_one, finrank_euclideanSpace_fin] at hpw
  have hdiam_le : diam S₀ ≤ 2 * r₂' := by
    have h1 := diam_mono (hS₀_sub.trans hball₂') isBounded_ball
    exact h1.trans (diam_ball hr₂'_pos.le)
  have hCP_bound :
      ω₁ * diam S₀ ^ (n + 1) / volume.real A ≤ C_P := by
    have hnum : ω₁ * diam S₀ ^ (n + 1) ≤ ω₁ * (2 * r₂') ^ (n + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ diam_nonneg hdiam_le (n + 1)) hω₁_nn
    calc ω₁ * diam S₀ ^ (n + 1) / volume.real A
        ≤ ω₁ * (2 * r₂') ^ (n + 1) / volume.real A := div_le_div_of_nonneg_right hnum hvolA_pos.le
      _ ≤ ω₁ * (2 * r₂') ^ (n + 1) / c_vol :=
          div_le_div_of_nonneg_left (by positivity) hcvol hvolA
  have hlint_bd : ∫⁻ y in S₀, ‖g y - ⨍ z in A, g z ∂volume‖ₑ ∂volume ≤
      ENNReal.ofReal (C_P * C_grad) := by
    calc ∫⁻ y in S₀, ‖g y - ⨍ z in A, g z ∂volume‖ₑ ∂volume
        ≤ ENNReal.ofReal (ω₁ * diam S₀ ^ (n + 1) / volume.real A) *
            ∫⁻ y in S₀, ‖fderiv ℝ g y‖ₑ ∂volume := hpw
      _ ≤ ENNReal.ofReal C_P * ENNReal.ofReal C_grad :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hCP_bound) hgrad_g
      _ = ENNReal.ofReal (C_P * C_grad) := (ENNReal.ofReal_mul hCP_nn).symm
  -- Nonnegativity of `g_A = ⨍ z in A, g z`.
  set g_A : ℝ := ⨍ z in A, g z ∂volume
  have hgA_nn : 0 ≤ g_A := by
    have hopen_lt : IsOpen {y ∈ S₀ | w y < 1} := by
      have heq : {y ∈ S₀ | w y < 1} = S₀ ∩ w ⁻¹' Set.Iio 1 := rfl
      rw [heq]
      exact (hw_cd.continuousOn.mono hS₀_sub).isOpen_inter_preimage hS₀_open isOpen_Iio
    have hA_eq : A = S₀ \ {y ∈ S₀ | w y < 1} := by
      ext y
      constructor
      · rintro ⟨hyS, hyu, hyw⟩
        exact ⟨⟨hyS, hyu⟩, fun h ↦ by linarith [h.2]⟩
      · rintro ⟨⟨hyS, hyu⟩, hnot⟩
        refine ⟨hyS, hyu, ?_⟩
        by_contra hlt
        exact hnot ⟨⟨hyS, hyu⟩, not_le.mp hlt⟩
    have hA_meas : MeasurableSet A :=
      hA_eq ▸ hS₀_open.measurableSet.diff hopen_lt.measurableSet
    refine average_nonneg_of_ae (ae_restrict_of_forall_mem hA_meas fun y hy ↦ ?_)
    have hge1 : (1 : ℝ) ≤ w y + ε := by linarith [hy.2.2]
    exact Real.log_nonneg hge1
  -- Define open set `V_M = {y ∈ S₀ | exp (-M) < w y}`.
  let V_M : Set (EuclideanSpace ℝ (Fin n)) := {y ∈ S₀ | ε < w y}
  have hVM_open : IsOpen V_M := by
    have heq : V_M = S₀ ∩ w ⁻¹' Set.Ioi ε := rfl
    rw [heq]
    exact (hw_cd.continuousOn.mono hS₀_sub).isOpen_inter_preimage hS₀_open isOpen_Ioi
  have hVM_sub : V_M ⊆ S₀ := fun _ hy ↦ hy.1
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    exact (Real.log_lt_iff_lt_exp zero_lt_two).mpr h2
  have hcomp_bound : ∀ y ∈ S₀ \ V_M, M - 1 ≤ ‖g y - g_A‖ := fun y hy ↦ by
    have hwy_le : w y ≤ ε := by
      by_contra hlt; exact hy.2 ⟨hy.1, not_le.mp hlt⟩
    have hwy_pos : 0 < w y + ε := by linarith [hw_nn y hy.1.1]
    have hlog_le : g y ≤ Real.log 2 - M := by
      have h1 : w y + ε ≤ 2 * ε := by linarith
      have h2 : Real.log (w y + ε) ≤ Real.log (2 * ε) :=
        Real.log_le_log hwy_pos h1
      rw [Real.log_mul two_ne_zero hε_pos.ne', Real.log_exp] at h2
      linarith
    have hgap : M - 1 ≤ g_A - g y := by linarith
    calc M - 1 ≤ g_A - g y := hgap
      _ ≤ |g y - g_A| := by rw [abs_sub_comm]; exact le_abs_self _
      _ = ‖g y - g_A‖ := (Real.norm_eq_abs _).symm
  have hmarkov : ENNReal.ofReal (M - 1) * volume (S₀ \ V_M) ≤
      ENNReal.ofReal (C_P * C_grad) := by
    have h1 : ENNReal.ofReal (M - 1) * volume (S₀ \ V_M) =
        ∫⁻ _ in S₀ \ V_M, ENNReal.ofReal (M - 1) ∂volume := by
      rw [setLIntegral_const]
    rw [h1]
    calc ∫⁻ _ in S₀ \ V_M, ENNReal.ofReal (M - 1) ∂volume
        ≤ ∫⁻ y in S₀ \ V_M, ‖g y - g_A‖ₑ ∂volume := by
          refine setLIntegral_mono' (hS₀_open.measurableSet.diff hVM_open.measurableSet) ?_
          intro y hy
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hcomp_bound y hy)
      _ ≤ ∫⁻ y in S₀, ‖g y - g_A‖ₑ ∂volume :=
          lintegral_mono_set sdiff_subset
      _ ≤ ENNReal.ofReal (C_P * C_grad) := hlint_bd
  have hcompl_real : (volume (S₀ \ V_M)).toReal ≤ C_P * C_grad / (M - 1) := by
    have hM1_pos : 0 < M - 1 := by linarith
    have hlt_top : volume (S₀ \ V_M) ≠ ⊤ :=
      ((measure_mono (sdiff_subset.trans hS₀_sub)).trans_lt hSb.measure_lt_top).ne
    have hmul : (M - 1) * (volume (S₀ \ V_M)).toReal ≤ C_P * C_grad := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmarkov
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM1_pos.le,
        ENNReal.toReal_ofReal (by positivity)] at this
    exact (le_div_iff₀' hM1_pos).mpr hmul
  -- Apply `linearizedMongeAmpere_small_complement_lower_bound` on `Ω = S`, `S₁ = S₀`, `V = V_M`.
  let u_s : EuclideanSpace ℝ (Fin n) → ℝ := s₀⁻¹ • u
  let v_s : EuclideanSpace ℝ (Fin n) → ℝ := Real.exp M • w
  have hu_s_cd : ContDiffOn ℝ 2 u_s S := hu_cd2.const_smul s₀⁻¹
  have hu_s_conv : ConvexOn ℝ S u_s := hu_conv.smul (inv_nonneg.mpr hs₀0.le)
  have hu_s_nn : ∀ y ∈ V_M, 0 ≤ u_s y := fun y hy ↦
    mul_nonneg (inv_nonneg.mpr hs₀0.le) (hu_nn y hy.1.1)
  have hu_s_fr : ∀ z ∈ frontier S₀, u_s z = 1 := fun z hz ↦ by
    have hz_cl : z ∈ closure S₀ := hz.1
    have hzS : z ∈ S := hcl_S₀_S hz_cl
    have huz_le : u z ≤ s₀ := (hcl_S₀_sub hz_cl).2
    have huz_ge : s₀ ≤ u z := by
      by_contra hlt
      have : z ∈ S₀ := ⟨hzS, not_le.mp hlt⟩
      exact hz.2 (hS₀_open.interior_eq.symm ▸ this)
    have huz : u z = s₀ := le_antisymm huz_le huz_ge
    simp [u_s, huz, inv_mul_cancel₀ hs₀0.ne']
  have hdet_u_s_lo : ∀ y ∈ S, (s₀⁻¹) ^ n * lam ≤ mongeAmpereDet u_s y := fun y hy ↦ by
    rw [(mongeAmpere_const_smul_identities (v := u) y).2.1]
    exact mul_le_mul_of_nonneg_left (hdet y hy).1 (by positivity)
  have hdet_u_s_hi : ∀ y ∈ S₀, mongeAmpereDet u_s y ≤ Lam_s := fun y hy ↦ by
    rw [(mongeAmpere_const_smul_identities (v := u) y).2.1]
    exact mul_le_mul_of_nonneg_left (hdet y hy.1).2 (by positivity)
  have hv_s_cont : ContinuousOn v_s (closure S₀) :=
    (hw_cd.continuousOn.mono hcl_S₀_S).const_smul (Real.exp M)
  have hv_s_cd : ContDiffOn ℝ 2 v_s S₀ := (hw_cd.mono hS₀_sub).const_smul (Real.exp M)
  have hv_s_nn : ∀ z ∈ frontier S₀, 0 ≤ v_s z := fun z hz ↦
    mul_nonneg (Real.exp_pos M).le (hw_nn z (hcl_S₀_S hz.1))
  have hv_s_super : ∀ y ∈ S₀, linearizedMongeAmpereDriftOp u_s 0 v_s y ≤ 0 := fun y hy ↦ by
    rw [(mongeAmpere_const_smul_identities y).2.2.2,
      linearizedMongeAmpereDriftOp_smul u 0 (Real.exp M) w y]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos M).le (hw_super y hy.1))
  have hv_s_V : ∀ y ∈ V_M, 1 ≤ v_s y := fun y hy ↦ by
    have h1 : Real.exp M * Real.exp (-M) ≤ Real.exp M * w y :=
      mul_le_mul_of_nonneg_left hy.2.le (Real.exp_pos M).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h1
    exact h1
  have hx_S₀ : x ∈ S₀ := ⟨hxS, lt_of_le_of_lt hux_le hsin⟩
  have hlow := hCb hSo hS₀_open hS₀_conv hS₀_bdd hcl_S₀_S hVM_open hVM_sub hu_s_cd hu_s_conv
    hu_s_nn hu_s_fr (by positivity : 0 < (s₀⁻¹) ^ n * lam) hLams_pos.le
    hdet_u_s_lo hdet_u_s_hi hv_s_cont hv_s_cd hv_s_nn hv_s_super hv_s_V x hx_S₀
  have hvol_S₀_le : (volume S₀).toReal ≤ V_B :=
    ENNReal.toReal_mono measure_ball_lt_top.ne (measure_mono (hS₀_sub.trans hball₂'))
  have herr_le : C_bar * (Lam_s * (volume S₀).toReal * (volume (S₀ \ V_M)).toReal) ^ ((n : ℝ)⁻¹) ≤
      δ_gap := by
    have hprod_le : Lam_s * (volume S₀).toReal * (volume (S₀ \ V_M)).toReal ≤
        (δ_gap / C_bar) ^ n := by
      have hM1_pos : 0 < M - 1 := by linarith
      have hM1_ge : (C_bar / δ_gap) ^ n * Lam_s * V_B * (C_P * C_grad) ≤ M - 1 := by
        simp only [M]; linarith
      have h1 : Lam_s * (volume S₀).toReal * (volume (S₀ \ V_M)).toReal ≤
          Lam_s * V_B * (C_P * C_grad / (M - 1)) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hvol_S₀_le hLams_pos.le)
          hcompl_real ENNReal.toReal_nonneg (by positivity)
      have h2 : Lam_s * V_B * (C_P * C_grad / (M - 1)) ≤ (δ_gap / C_bar) ^ n := by
        rw [show Lam_s * V_B * (C_P * C_grad / (M - 1)) =
            (Lam_s * V_B * (C_P * C_grad)) / (M - 1) by ring,
          div_le_iff₀ hM1_pos]
        have hinv : (δ_gap / C_bar) ^ n * (C_bar / δ_gap) ^ n = 1 := by
          rw [← mul_pow, show (δ_gap / C_bar) * (C_bar / δ_gap) = 1 by
            field_simp [hδ_pos.ne', hCb_pos.ne'], one_pow]
        calc Lam_s * V_B * (C_P * C_grad)
            = (δ_gap / C_bar) ^ n * ((C_bar / δ_gap) ^ n * Lam_s * V_B * (C_P * C_grad)) := by
              calc Lam_s * V_B * (C_P * C_grad)
                  = 1 * (Lam_s * V_B * (C_P * C_grad)) := (one_mul _).symm
                _ = ((δ_gap / C_bar) ^ n * (C_bar / δ_gap) ^ n) *
                      (Lam_s * V_B * (C_P * C_grad)) := by rw [hinv]
                _ = (δ_gap / C_bar) ^ n *
                      ((C_bar / δ_gap) ^ n * Lam_s * V_B * (C_P * C_grad)) := by ring
          _ ≤ (δ_gap / C_bar) ^ n * (M - 1) :=
              mul_le_mul_of_nonneg_left hM1_ge (by positivity)
      exact h1.trans h2
    have hrp := Real.rpow_le_rpow (by positivity) hprod_le (inv_nonneg.mpr hn_pos.le)
    rw [← Real.rpow_natCast (δ_gap / C_bar) n, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hn_pos.ne', Real.rpow_one] at hrp
    calc C_bar * (Lam_s * (volume S₀).toReal * (volume (S₀ \ V_M)).toReal) ^ ((n : ℝ)⁻¹)
        ≤ C_bar * (δ_gap / C_bar) := mul_le_mul_of_nonneg_left hrp hCb_pos.le
      _ = δ_gap := by field_simp [hCb_pos.ne']
  have h1_sub_u : 2 * δ_gap ≤ 1 - u_s x := by
    have hmul : s₀⁻¹ * u x ≤ s₀⁻¹ * s_in := mul_le_mul_of_nonneg_left hux_le (by positivity)
    have heq : 1 - s₀⁻¹ * s_in = 2 * δ_gap := by
      simp only [δ_gap]; field_simp [hs₀0.ne']
    simp only [u_s, Pi.smul_apply, smul_eq_mul]
    linarith
  have hvs_ge : δ_gap ≤ Real.exp M * w x := by
    simp only [v_s, Pi.smul_apply, smul_eq_mul] at hlow
    linarith
  have hw_ge : δ_gap * Real.exp (-M) ≤ w x := by
    have hmul := mul_le_mul_of_nonneg_right hvs_ge (Real.exp_pos (-M)).le
    calc δ_gap * Real.exp (-M)
        ≤ Real.exp M * w x * Real.exp (-M) := hmul
      _ = (Real.exp M * Real.exp (-M)) * w x := by ring
      _ = w x := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
  exact (min_le_left _ _).trans hw_ge

/-! ### Section 4: Homogeneous oscillation decay -/

/-- **Uniform oscillation decay for homogeneous linearized Monge–Ampère solutions** on normalized
sections `S` (`ball 0 r₁ ⊆ S ⊆ ball 0 r₂`, `n ≥ 1`):
if `u ∈ C(closure S) ∩ C³(S)` is convex with `u 0 = 0`, `0 ≤ u` on `S`, `u = 1` on `frontier S`,
`lam ≤ det D²u ≤ Lam`, and `w ∈ C²(S)` satisfies `L_{u, 0} w = 0` and `m ≤ w ≤ M` on `S`, then
on `{x ∈ S | u x ≤ s}` (`0 < s < 1`), the oscillation of `w` contracts by a universal factor
`θ ∈ (0, 1)`. -/
theorem linearizedMongeAmpere_hom_osc_decay {n : ℕ} (hn : 1 ≤ n)
    {r₁ r₂ lam Lam s : ℝ} (hr₁ : 0 < r₁) (hlam : 0 < lam) (hlamLam : lam ≤ Lam)
    (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ θ : ℝ, 0 < θ ∧ θ < 1 ∧
      ∀ {S : Set (EuclideanSpace ℝ (Fin n))} [DecidablePred (· ∈ S)]
        (_hSo : IsOpen S) (_hSc : Convex ℝ S)
        (_hball₁ : ball (0 : EuclideanSpace ℝ (Fin n)) r₁ ⊆ S)
        (_hball₂ : S ⊆ ball (0 : EuclideanSpace ℝ (Fin n)) r₂)
        {u w : EuclideanSpace ℝ (Fin n) → ℝ} {m M : ℝ}
        (_hu_cd : ContDiffOn ℝ 3 u S) (_hu_conv : ConvexOn ℝ S u)
        (_hu_cont : ContinuousOn u (closure S))
        (_hu_zero : u 0 = 0) (_hu_nn : ∀ x ∈ S, 0 ≤ u x)
        (_hu_fr : ∀ z ∈ frontier S, u z = 1)
        (_hu_le1 : ∀ x ∈ S, u x ≤ 1)
        (_hdet : ∀ x ∈ S, lam ≤ mongeAmpereDet u x ∧ mongeAmpereDet u x ≤ Lam)
        (_hw_cd : ContDiffOn ℝ 2 w S)
        (_hw_pde : ∀ x ∈ S, linearizedMongeAmpereDriftOp u 0 w x = 0)
        (_hw_lo : ∀ x ∈ S, m ≤ w x) (_hw_hi : ∀ x ∈ S, w x ≤ M),
        ∀ x ∈ S, u x ≤ s → ∀ y ∈ S, u y ≤ s → |w x - w y| ≤ θ * (M - m) := by
  set s₀ : ℝ := (1 + s) / 2
  have hs₀0 : 0 < s₀ := by simp only [s₀]; linarith
  have hs₀1 : s₀ < 1 := by simp only [s₀]; linarith
  have hs_lt : s < s₀ := by simp only [s₀]; linarith
  set r_in : ℝ := (s₀ / 2) * r₁
  have hrin_pos : 0 < r_in := by positivity
  set c_vol : ℝ := volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) / 2
  have hcvol_pos : 0 < c_vol := by
    have hbp : 0 < volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) :=
      ENNReal.toReal_pos (measure_ball_pos volume 0 hrin_pos).ne' measure_ball_lt_top.ne
    exact half_pos hbp
  obtain ⟨c_H, hcH_pos, hcH_lt1, hHarn⟩ :=
    linearizedMongeAmpere_measure_harnack hn hr₁ (r₂ := r₂) hlam hlamLam hs₀0 hs₀1 hs_lt hcvol_pos
  set θ : ℝ := 1 - c_H / 2
  refine ⟨θ, by simp only [θ]; linarith, by simp only [θ]; linarith, ?_⟩
  intro S instS hSo hSc hball₁ hball₂ u w m M hu_cd hu_conv hu_cont hu_zero hu_nn hu_fr hu_le1
    hdet hw_cd hw_pde hw_lo hw_hi x hxS hux y hyS huy
  have hSb : Bornology.IsBounded S := isBounded_ball.subset hball₂
  rcases eq_or_lt_of_le ((hw_lo x hxS).trans (hw_hi x hxS)) with hmM | hmM
  · have hwx : w x = m := le_antisymm (hmM ▸ hw_hi x hxS) (hw_lo x hxS)
    have hwy : w y = m := le_antisymm (hmM ▸ hw_hi y hyS) (hw_lo y hyS)
    rw [hwx, hwy, sub_self, abs_zero, hmM, sub_self, mul_zero]
  -- Show `ball 0 r_in ⊆ {z ∈ S | u z < s₀}`.
  let S₀ : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ S | u z < s₀}
  have hball_S₀ : ball (0 : EuclideanSpace ℝ (Fin n)) r_in ⊆ S₀ := fun z hz ↦ by
    have ht_pos : 0 < s₀ / 2 := half_pos hs₀0
    have ht_le1 : s₀ / 2 ≤ 1 := by linarith
    have hz_ball : ‖z‖ < (s₀ / 2) * r₁ := by simpa [r_in] using hz
    set p : EuclideanSpace ℝ (Fin n) := (s₀ / 2)⁻¹ • z
    have hp_ball : p ∈ ball (0 : EuclideanSpace ℝ (Fin n)) r₁ := by
      rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity),
        ← div_eq_inv_mul, div_lt_iff₀ ht_pos]
      simpa [mul_comm] using hz_ball
    have hpS : p ∈ S := hball₁ hp_ball
    have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hball₁ (mem_ball_self hr₁)
    have hz_eq : z = (s₀ / 2) • p + (1 - s₀ / 2) • (0 : EuclideanSpace ℝ (Fin n)) := by
      simp only [p]
      rw [smul_zero, add_zero, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    have hzS : z ∈ S := by
      rw [hz_eq]
      exact hSc hpS h0S ht_pos.le (by linarith) (by ring)
    have huz_le : u z ≤ s₀ / 2 := by
      have hcv := hu_conv.2 hpS h0S ht_pos.le (by linarith : 0 ≤ 1 - s₀ / 2) (by ring)
      rw [← hz_eq, hu_zero, smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at hcv
      calc u z ≤ (s₀ / 2) * u p := hcv
        _ ≤ (s₀ / 2) * 1 := mul_le_mul_of_nonneg_left (hu_le1 p hpS) ht_pos.le
        _ = s₀ / 2 := mul_one _
    exact ⟨hzS, by linarith⟩
  -- Split `S₀` at `mid = (m + M) / 2`.
  set mid : ℝ := (m + M) / 2
  let A_hi : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ S | u z < s₀ ∧ mid ≤ w z}
  let A_lo : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ S | u z < s₀ ∧ w z ≤ mid}
  have hcov : ball (0 : EuclideanSpace ℝ (Fin n)) r_in ⊆ A_hi ∪ A_lo := fun z hz ↦ by
    have hz0 := hball_S₀ hz
    rcases le_total mid (w z) with hle | hle
    · exact Or.inl ⟨hz0.1, hz0.2, hle⟩
    · exact Or.inr ⟨hz0.1, hz0.2, hle⟩
  have hsum_vol : volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) ≤
      volume.real A_hi + volume.real A_lo := by
    have h1 : volume (ball (0 : EuclideanSpace ℝ (Fin n)) r_in) ≤ volume (A_hi ∪ A_lo) :=
      measure_mono hcov
    have h2 := h1.trans (measure_union_le A_hi A_lo)
    have hhi_fin : volume A_hi ≠ ⊤ :=
      ((measure_mono (fun _ (hz : _ ∈ A_hi) ↦ hz.1)).trans_lt hSb.measure_lt_top).ne
    have hlo_fin : volume A_lo ≠ ⊤ :=
      ((measure_mono (fun _ (hz : _ ∈ A_lo) ↦ hz.1)).trans_lt hSb.measure_lt_top).ne
    have h3 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hhi_fin, hlo_fin⟩) h2
    rwa [ENNReal.toReal_add hhi_fin hlo_fin] at h3
  have hMm_pos : 0 < M - m := sub_pos.mpr hmM
  rcases le_or_gt c_vol (volume.real A_hi) with hhi | hhi
  · -- Case 1: `A_hi` captures at least half the ball volume ⇒ raise the lower bound on `{u ≤ s}`.
    let w₁ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (2 / (M - m)) * (w z - m)
    have hw₁_eq : w₁ = (2 / (M - m)) • (w - fun _ ↦ m) := by ext z; simp [w₁]
    have hw₁_cd : ContDiffOn ℝ 2 w₁ S := contDiffOn_const.mul (hw_cd.sub contDiffOn_const)
    have hw₁_nn : ∀ z ∈ S, 0 ≤ w₁ z := fun z hz ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (hw_lo z hz))
    have hw₁_super : ∀ z ∈ S, linearizedMongeAmpereDriftOp u 0 w₁ z ≤ 0 := fun z hz ↦ by
      rw [hw₁_eq, linearizedMongeAmpereDriftOp_smul,
        linearizedMongeAmpereDriftOp_sub u 0 (hw_cd.contDiffAt (hSo.mem_nhds hz)) contDiffAt_const,
        (linearizedMongeAmpereDriftOp_const u 0 m S 0).1 z, hw_pde z hz, sub_zero, mul_zero]
    have hsub_A : A_hi ⊆ {z ∈ S | u z < s₀ ∧ 1 ≤ w₁ z} := fun z hz ↦
      ⟨hz.1, hz.2.1, by
        simp only [w₁]
        have hmid : mid ≤ w z := hz.2.2
        have : (M - m) / 2 ≤ w z - m := by simp only [mid] at hmid; linarith
        have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 / (M - m) by positivity)
        have : (2 / (M - m)) * ((M - m) / 2) = 1 := by field_simp [hMm_pos.ne']
        linarith⟩
    have hvol₁ : c_vol ≤ volume.real {z ∈ S | u z < s₀ ∧ 1 ≤ w₁ z} :=
      hhi.trans (ENNReal.toReal_mono
        ((measure_mono (fun _ (hz : _ ∈ {z ∈ S | u z < s₀ ∧ 1 ≤ w₁ z}) ↦ hz.1)).trans_lt
          hSb.measure_lt_top).ne
        (measure_mono hsub_A))
    have hx_lo : m + (c_H / 2) * (M - m) ≤ w x := by
      have h1 := hHarn hSo hSc hball₁ hball₂ hu_cd hu_conv hu_cont hu_nn hu_fr hdet
        hw₁_cd hw₁_nn hw₁_super hvol₁ x hxS hux
      simp only [w₁] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (M - m) / 2 by positivity)
      have heq : ((M - m) / 2) * ((2 / (M - m)) * (w x - m)) = w x - m := by
        field_simp [hMm_pos.ne']
      linarith
    have hy_lo : m + (c_H / 2) * (M - m) ≤ w y := by
      have h1 := hHarn hSo hSc hball₁ hball₂ hu_cd hu_conv hu_cont hu_nn hu_fr hdet
        hw₁_cd hw₁_nn hw₁_super hvol₁ y hyS huy
      simp only [w₁] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (M - m) / 2 by positivity)
      have heq : ((M - m) / 2) * ((2 / (M - m)) * (w y - m)) = w y - m := by
        field_simp [hMm_pos.ne']
      linarith
    simp only [θ]
    exact abs_le.mpr ⟨by linarith [hw_hi y hyS], by linarith [hw_hi x hxS]⟩
  · -- Case 2: `A_lo` captures at least half the ball volume ⇒ lower the upper bound on `{u ≤ s}`.
    have hlo : c_vol ≤ volume.real A_lo := by simp only [c_vol] at hhi ⊢; linarith
    let w₂ : EuclideanSpace ℝ (Fin n) → ℝ := fun z ↦ (2 / (M - m)) * (M - w z)
    have hw₂_eq : w₂ = (2 / (M - m)) • ((fun _ ↦ M) - w) := by ext z; simp [w₂]
    have hw₂_cd : ContDiffOn ℝ 2 w₂ S := contDiffOn_const.mul (contDiffOn_const.sub hw_cd)
    have hw₂_nn : ∀ z ∈ S, 0 ≤ w₂ z := fun z hz ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (hw_hi z hz))
    have hw₂_super : ∀ z ∈ S, linearizedMongeAmpereDriftOp u 0 w₂ z ≤ 0 := fun z hz ↦ by
      rw [hw₂_eq, linearizedMongeAmpereDriftOp_smul,
        linearizedMongeAmpereDriftOp_sub u 0 contDiffAt_const (hw_cd.contDiffAt (hSo.mem_nhds hz)),
        (linearizedMongeAmpereDriftOp_const u 0 M S 0).1 z, hw_pde z hz, sub_zero, mul_zero]
    have hsub_A : A_lo ⊆ {z ∈ S | u z < s₀ ∧ 1 ≤ w₂ z} := fun z hz ↦
      ⟨hz.1, hz.2.1, by
        simp only [w₂]
        have hmid : w z ≤ mid := hz.2.2
        have : (M - m) / 2 ≤ M - w z := by simp only [mid] at hmid; linarith
        have hmul := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 2 / (M - m) by positivity)
        have : (2 / (M - m)) * ((M - m) / 2) = 1 := by field_simp [hMm_pos.ne']
        linarith⟩
    have hvol₂ : c_vol ≤ volume.real {z ∈ S | u z < s₀ ∧ 1 ≤ w₂ z} :=
      hlo.trans (ENNReal.toReal_mono
        ((measure_mono (fun _ (hz : _ ∈ {z ∈ S | u z < s₀ ∧ 1 ≤ w₂ z}) ↦ hz.1)).trans_lt
          hSb.measure_lt_top).ne
        (measure_mono hsub_A))
    have hx_hi : w x ≤ M - (c_H / 2) * (M - m) := by
      have h1 := hHarn hSo hSc hball₁ hball₂ hu_cd hu_conv hu_cont hu_nn hu_fr hdet
        hw₂_cd hw₂_nn hw₂_super hvol₂ x hxS hux
      simp only [w₂] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (M - m) / 2 by positivity)
      have heq : ((M - m) / 2) * ((2 / (M - m)) * (M - w x)) = M - w x := by
        field_simp [hMm_pos.ne']
      linarith
    have hy_hi : w y ≤ M - (c_H / 2) * (M - m) := by
      have h1 := hHarn hSo hSc hball₁ hball₂ hu_cd hu_conv hu_cont hu_nn hu_fr hdet
        hw₂_cd hw₂_nn hw₂_super hvol₂ y hyS huy
      simp only [w₂] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (M - m) / 2 by positivity)
      have heq : ((M - m) / 2) * ((2 / (M - m)) * (M - w y)) = M - w y := by
        field_simp [hMm_pos.ne']
      linarith
    simp only [θ]
    exact abs_le.mpr ⟨by linarith [hw_lo x hxS], by linarith [hw_lo y hyS]⟩

end TauCeti.PDE
