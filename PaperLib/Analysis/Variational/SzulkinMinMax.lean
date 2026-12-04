/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.SzulkinDeformation

import PaperLib.Analysis.Variational.Ekeland
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Szulkin–Ghoussoub–Preiss Homotopy-Stable Min-Max Principle

standard Lean axioms Ghoussoub–Preiss / Szulkin homotopy-stable min-max Palais–Smale principle
(`thm:vecchio`) for `TauCeti.SzulkinFunctional`:

* `TauCeti.exists_szulkin_approx_critical_of_homotopyStable`: single-step `ekeland_on_isClosed`
  localization on bounded continuous homotopies `unitInterval × X →ᵇ X` using
  `TauCeti.exists_clarke_descent_deformation`.
* `TauCeti.exists_szulkinPSSeq_of_homotopyStable`,
  `TauCeti.exists_szulkinPSSeq_of_homotopyStable_empty`: proves `thm:vecchio` in full localization
  and in the unlocalized `B = ∅`, `E = Set.univ` case.

## Main declarations

* `TauCeti.exists_szulkin_approx_critical_of_homotopyStable`,
  `TauCeti.exists_szulkinPSSeq_of_homotopyStable`,
  `TauCeti.exists_szulkinPSSeq_of_homotopyStable_empty`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology Metric
open scoped unitInterval ENNReal NNReal BoundedContinuousFunction

namespace TauCeti

/-! ### Homotopy-stable min-max Palais–Smale principle (`thm:vecchio`) -/

section HomotopyStableMinMax

private lemma abs_infDist_sub_le {X : Type*} [PseudoMetricSpace X] (s : Set X) (x y : X) :
    |Metric.infDist x s - Metric.infDist y s| ≤ dist x y :=
  abs_sub_le_iff.mpr ⟨by linarith [Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := s)],
    by linarith [Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := s), dist_comm x y]⟩

/-- Single-step Ekeland localization lemma for homotopy-stable families (`thm:vecchio`): given
`A ∈ ℱ` with `sup_A F.action ≤ c + ε^2 / 16` and `ε` below the domain and boundary
separation thresholds, produces a point `y ∈ F.domAction` within `ε / 2` of `A` satisfying the
`ε`-slope Szulkin variational inequality, `|F.action y - c| ≤ ε^2 / 2`, and `infDist y E < ε`
whenever `c ≤ inf_E F.action`. -/
theorem exists_szulkin_approx_critical_of_homotopyStable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (F : SzulkinFunctional X)
    {B E : Set X} (hB_cl : IsClosed B)
    {ℱ : Set (Set X)}
    (hℱ_stab : ∀ A ∈ ℱ, ∀ η : unitInterval × X → X, Continuous η →
      (∀ x : X, η (0, x) = x) → (∀ t : unitInterval, ∀ b ∈ B, η (t, b) = b) →
      (∀ t : unitInterval, ∀ x ∈ A, η (t, x) ∈ F.domPhi) →
      (fun x ↦ η (1, x)) '' A ∈ ℱ)
    {c δ₀ ε : ℝ}
    (hdom_ball :
      ∀ y : X, F.action y ≤ ((c + 1 : ℝ) : EReal) → Metric.closedBall y δ₀ ⊆ F.domPhi)
    (hε_pos : 0 < ε) (hε_le1 : ε ≤ 1) (hε_le_dom : ε ≤ δ₀)
    (hc_le : ∀ A ∈ ℱ, (c : EReal) ≤ sSup (F.action '' A))
    (hdual : ∀ A ∈ ℱ, ((A ∩ E) \ B).Nonempty)
    (hB_le : ∀ b ∈ B, F.action b ≤ (c : EReal))
    (hsep_eps :
      ((∀ e ∈ E, (c : EReal) ≤ F.action e) ∧ (∀ b ∈ B, ∀ e ∈ E, ε < dist b e)) ∨
      (∃ M : ℝ, M + ε ^ 2 < c ∧ ∀ b ∈ B, F.action b ≤ (M : EReal)))
    {A : Set X} (hA_mem : A ∈ ℱ) (hA_comp : IsCompact A)
    (hA_sub : ∀ x ∈ A, F.action x ≤ ((c + ε ^ 2 / 16 : ℝ) : EReal)) :
    ∃ y : X, y ∈ F.domAction ∧
      ((c - ε ^ 2 / 2 : ℝ) : EReal) ≤ F.action y ∧
      F.action y ≤ ((c + ε ^ 2 / 8 : ℝ) : EReal) ∧
      (∃ a ∈ A, dist y a ≤ ε / 2) ∧
      ((∀ e ∈ E, (c : EReal) ≤ F.action e) → Metric.infDist y E < ε) ∧
      ∀ z : X, F.psi y ≤ (clarkeDirDeriv F.phiFun y (z - y) : EReal) + F.psi z +
        ((ε * ‖z - y‖ : ℝ) : EReal) := by
  classical
  have hA_ne : A.Nonempty := by
    obtain ⟨e, he⟩ := hdual A hA_mem
    exact ⟨e, he.1.1⟩
  let domBox : Set (unitInterval × X →ᵇ X) :=
    {θ | θ ∈ Metric.closedBall (0 : unitInterval × X →ᵇ X) ε ∧
      (∀ x : X, θ (0, x) = 0) ∧
      (∀ (t : unitInterval) (b : X), b ∈ B → θ (t, b) = 0) ∧
      (∀ x ∈ A, F.action (x + θ (1, x)) ≤ ((c + ε ^ 2 / 8 : ℝ) : EReal))}
  have hdomBox_cl : IsClosed domBox := by
    have h1 : IsClosed (Metric.closedBall (0 : unitInterval × X →ᵇ X) ε) :=
      Metric.isClosed_closedBall
    have h2 : IsClosed {θ : unitInterval × X →ᵇ X | ∀ x : X, θ (0, x) = 0} := by
      have heq : {θ : unitInterval × X →ᵇ X | ∀ x : X, θ (0, x) = 0} =
          ⋂ x : X, {θ | θ (0, x) = 0} := by ext; simp
      rw [heq]
      refine isClosed_iInter fun x ↦ isClosed_eq ?_ continuous_const
      exact continuous_iff_continuousAt.mpr fun θ ↦
        Metric.continuousAt_iff.mpr fun ρ hρ ↦ ⟨ρ, hρ, fun {_} hlt ↦
          (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hlt⟩
    have h3 : IsClosed {θ : unitInterval × X →ᵇ X | ∀ (t : unitInterval) (b : X),
        b ∈ B → θ (t, b) = 0} := by
      have heq :
          {θ : unitInterval × X →ᵇ X |
            ∀ (t : unitInterval) (b : X), b ∈ B → θ (t, b) = 0} =
          ⋂ t : unitInterval, ⋂ b ∈ B, {θ | θ (t, b) = 0} := by ext; simp
      rw [heq]
      refine isClosed_iInter fun t ↦ isClosed_biInter fun b _ ↦ isClosed_eq ?_ continuous_const
      exact continuous_iff_continuousAt.mpr fun θ ↦
        Metric.continuousAt_iff.mpr fun ρ hρ ↦ ⟨ρ, hρ, fun {_} hlt ↦
          (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hlt⟩
    have h4 : IsClosed {θ : unitInterval × X →ᵇ X |
        ∀ x ∈ A, F.action (x + θ (1, x)) ≤ ((c + ε ^ 2 / 8 : ℝ) : EReal)} := by
      have heq : {θ : unitInterval × X →ᵇ X |
          ∀ x ∈ A, F.action (x + θ (1, x)) ≤ ((c + ε ^ 2 / 8 : ℝ) : EReal)} =
          ⋂ x ∈ A, {θ | F.action (x + θ (1, x)) ≤ ((c + ε ^ 2 / 8 : ℝ) : EReal)} := by
        ext; simp
      rw [heq]
      refine isClosed_biInter fun x _ ↦ (F.isClosed_sublevel_action _).preimage ?_
      refine continuous_const.add (continuous_iff_continuousAt.mpr fun θ ↦
        Metric.continuousAt_iff.mpr fun ρ hρ ↦ ⟨ρ, hρ, fun {_} hlt ↦
          (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt hlt⟩)
    exact h1.inter (h2.inter (h3.inter h4))
  have h0_mem : (0 : unitInterval × X →ᵇ X) ∈ domBox := by
    refine ⟨Metric.mem_closedBall_self hε_pos.le, fun _ ↦ rfl, fun _ _ _ ↦ rfl,
      fun x hx ↦ ?_⟩
    simp only [FunLike.coe_zero, Pi.zero_apply, add_zero]
    exact (hA_sub x hx).trans (EReal.coe_le_coe_iff.mpr (by nlinarith [sq_nonneg ε]))
  have hθ_img_mem : ∀ θ ∈ domBox, (fun x ↦ x + θ (1, x)) '' A ∈ ℱ := fun θ hθ ↦ by
    refine hℱ_stab A hA_mem (fun p ↦ p.2 + θ p)
      (continuous_snd.add θ.continuous)
      (fun x ↦ by simp [hθ.2.1 x])
      (fun t b hb ↦ by simp [hθ.2.2.1 t b hb])
      (fun t x hx ↦ ?_)
    have hx_le1 : F.action x ≤ ((c + 1 : ℝ) : EReal) :=
      (hA_sub x hx).trans (EReal.coe_le_coe_iff.mpr
        (by nlinarith [(sq_le_one_iff₀ hε_pos.le).mpr hε_le1]))
    refine hdom_ball x hx_le1 (Metric.mem_closedBall.mpr ?_)
    have hdist0 : dist (θ (t, x)) 0 ≤ dist θ (0 : unitInterval × X →ᵇ X) := by
      simpa using BoundedContinuousFunction.dist_coe_le_dist (f := θ) (g := 0) (t, x)
    rw [dist_eq_norm]; dsimp; rw [add_sub_cancel_left, ← dist_zero_right]
    exact hdist0.trans ((Metric.mem_closedBall.mp hθ.1).trans hε_le_dom)
  let psiE : X → ℝ := fun y ↦
    if ∀ e ∈ E, (c : EReal) ≤ F.action e then
      (ε ^ 2 / 4) * max 0 (1 - Metric.infDist y E / ε)
    else 0
  have hpsiE_nonneg : ∀ y, 0 ≤ psiE y := fun y ↦ by
    dsimp [psiE]; split_ifs
    · exact mul_nonneg (by positivity) (le_max_left _ _)
    · exact le_rfl
  have hpsiE_le : ∀ y, psiE y ≤ ε ^ 2 / 4 := fun y ↦ by
    dsimp [psiE]; split_ifs
    · have hmax_le : max 0 (1 - Metric.infDist y E / ε) ≤ 1 :=
        max_le zero_le_one (sub_le_self _ (div_nonneg Metric.infDist_nonneg hε_pos.le))
      calc (ε ^ 2 / 4) * max 0 (1 - Metric.infDist y E / ε) ≤ (ε ^ 2 / 4) * 1 :=
            mul_le_mul_of_nonneg_left hmax_le (by positivity)
        _ = ε ^ 2 / 4 := mul_one _
    · positivity
  have hpsiE_lip : ∀ y₁ y₂ : X, |psiE y₁ - psiE y₂| ≤ (ε / 4) * dist y₁ y₂ :=
    fun y₁ y₂ ↦ by
    dsimp [psiE]; split_ifs
    · rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ ε ^ 2 / 4)]
      have hmax :
          |max 0 (1 - Metric.infDist y₁ E / ε) - max 0 (1 - Metric.infDist y₂ E / ε)| ≤
          |(1 - Metric.infDist y₁ E / ε) - (1 - Metric.infDist y₂ E / ε)| := by
        rw [max_comm 0, max_comm 0]
        exact abs_max_sub_max_le_abs _ _ _
      have heq : |(1 - Metric.infDist y₁ E / ε) - (1 - Metric.infDist y₂ E / ε)| =
          |Metric.infDist y₂ E - Metric.infDist y₁ E| / ε := by
        have hsub_eq : (1 - Metric.infDist y₁ E / ε) - (1 - Metric.infDist y₂ E / ε) =
            (Metric.infDist y₂ E - Metric.infDist y₁ E) / ε := by ring
        rw [hsub_eq, abs_div, abs_of_pos hε_pos]
      calc (ε ^ 2 / 4) * |max 0 (1 - Metric.infDist y₁ E / ε) -
            max 0 (1 - Metric.infDist y₂ E / ε)|
          ≤ (ε ^ 2 / 4) * (|Metric.infDist y₂ E - Metric.infDist y₁ E| / ε) := by
            gcongr; exact hmax.trans_eq heq
        _ ≤ (ε ^ 2 / 4) * (dist y₁ y₂ / ε) := by
            gcongr; rw [dist_comm]; exact abs_infDist_sub_le E y₂ y₁
        _ = (ε / 4) * dist y₁ y₂ := by field_simp [hε_pos.ne']
    · simpa using mul_nonneg (by linarith : 0 ≤ ε / 4) dist_nonneg
  have hpsiE_cont : Continuous psiE := continuous_iff_continuousAt.mpr fun y ↦
    Metric.continuousAt_iff.mpr fun ρ hρ ↦ ⟨ρ / (ε / 4), div_pos hρ (by positivity),
      fun {y'} hy' ↦ by
        rw [Real.dist_eq]
        exact (hpsiE_lip y' y).trans_lt (by
          calc (ε / 4) * dist y' y < (ε / 4) * (ρ / (ε / 4)) := by gcongr
            _ = ρ := mul_div_cancel₀ _ (by positivity))⟩
  let Γ : (unitInterval × X →ᵇ X) → ℝ := fun θ ↦
    sSup ((fun x ↦ (F.action (x + θ (1, x))).toReal + psiE (x + θ (1, x))) '' A)
  have hΓ_bddAbove : ∀ θ ∈ domBox, BddAbove
      ((fun x ↦ (F.action (x + θ (1, x))).toReal + psiE (x + θ (1, x))) '' A) := by
    intro θ hθ
    refine ⟨c + ε ^ 2 / 8 + ε ^ 2 / 4, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hx_le := hθ.2.2.2 x hx
    have hx_dom := F.mem_domAction_of_action_le hx_le
    rw [← F.coe_action_toReal hx_dom, EReal.coe_le_coe_iff] at hx_le
    linarith [hpsiE_le (x + θ (1, x))]
  have hΓ_ge_c : ∀ θ ∈ domBox, c ≤ Γ θ := fun θ hθ ↦ by
    have hsup_ge := hc_le _ (hθ_img_mem θ hθ)
    have hsup_le : sSup (F.action '' ((fun x ↦ x + θ (1, x)) '' A)) ≤ (Γ θ : EReal) := by
      refine sSup_le ?_
      rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      have hx_dom := F.mem_domAction_of_action_le (hθ.2.2.2 x hx)
      rw [← F.coe_action_toReal hx_dom, EReal.coe_le_coe_iff]
      have hle_Γ : (F.action (x + θ (1, x))).toReal + psiE (x + θ (1, x)) ≤ Γ θ :=
        le_csSup (hΓ_bddAbove θ hθ) (mem_image_of_mem _ hx)
      linarith [hpsiE_nonneg (x + θ (1, x))]
    exact EReal.coe_le_coe_iff.mp (hsup_ge.trans hsup_le)
  have hΓ_ge_E : ∀ θ ∈ domBox, (∀ e ∈ E, (c : EReal) ≤ F.action e) →
      c + ε ^ 2 / 4 ≤ Γ θ := by
    intro θ hθ hE_ge
    obtain ⟨y, ⟨⟨x, hx, rfl⟩, hyE⟩, -⟩ := hdual _ (hθ_img_mem θ hθ)
    have hx_dom := F.mem_domAction_of_action_le (hθ.2.2.2 x hx)
    have hact_ge : c ≤ (F.action (x + θ (1, x))).toReal := by
      have h1 := hE_ge _ hyE
      rwa [← F.coe_action_toReal hx_dom, EReal.coe_le_coe_iff] at h1
    have hpsi_val : psiE (x + θ (1, x)) = ε ^ 2 / 4 := by
      dsimp [psiE]
      split_ifs
      simp [Metric.infDist_zero_of_mem hyE]
    have hle_Γ : (F.action (x + θ (1, x))).toReal + psiE (x + θ (1, x)) ≤ Γ θ :=
      le_csSup (hΓ_bddAbove θ hθ) (mem_image_of_mem _ hx)
    linarith
  have hΓ_bddBelow : BddBelow (Γ '' domBox) :=
    ⟨c, by rintro _ ⟨θ, hθ, rfl⟩; exact hΓ_ge_c θ hθ⟩
  have hΓ_0_le : Γ 0 ≤ sInf (Γ '' domBox) + ε ^ 2 / 16 := by
    have h0_pt : ∀ x : X, x + (0 : unitInterval × X →ᵇ X) (1, x) = x := fun x ↦ by simp
    by_cases hE_ge : ∀ e ∈ E, (c : EReal) ≤ F.action e
    · have h0_le : Γ 0 ≤ c + ε ^ 2 / 16 + ε ^ 2 / 4 := by
        refine csSup_le (hA_ne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [h0_pt x]
        have hx_le := hA_sub x hx
        have hx_dom := F.mem_domAction_of_action_le hx_le
        rw [← F.coe_action_toReal hx_dom, EReal.coe_le_coe_iff] at hx_le
        linarith [hpsiE_le x]
      have hinf_ge : c + ε ^ 2 / 4 ≤ sInf (Γ '' domBox) := by
        refine le_csInf ⟨Γ 0, mem_image_of_mem Γ h0_mem⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        exact hΓ_ge_E θ hθ hE_ge
      linarith
    · have h0_le : Γ 0 ≤ c + ε ^ 2 / 16 := by
        refine csSup_le (hA_ne.image _) ?_
        rintro _ ⟨x, hx, rfl⟩
        dsimp only
        rw [h0_pt x]
        have hx_le := hA_sub x hx
        have hx_dom := F.mem_domAction_of_action_le hx_le
        rw [← F.coe_action_toReal hx_dom, EReal.coe_le_coe_iff] at hx_le
        have hpsi0 : psiE x = 0 := by simp [psiE, hE_ge]
        linarith
      have hinf_ge : c ≤ sInf (Γ '' domBox) := by
        refine le_csInf ⟨Γ 0, mem_image_of_mem Γ h0_mem⟩ ?_
        rintro _ ⟨θ, hθ, rfl⟩
        exact hΓ_ge_c θ hθ
      linarith
  have hΓ_lsc : LowerSemicontinuousOn Γ domBox := by
    intro θ hθ r hr
    obtain ⟨_, ⟨x, hx, rfl⟩, hrx⟩ :=
      (lt_csSup_iff (hΓ_bddAbove θ hθ) (hA_ne.image _)).mp hr
    let y₀ := x + θ (1, x)
    have hy₀_dom : y₀ ∈ F.domAction := F.mem_domAction_of_action_le (hθ.2.2.2 x hx)
    let d : ℝ := (F.action y₀).toReal + psiE y₀ - r
    have hd : 0 < d := by dsimp [d]; linarith
    have hpsi_nhds : ∀ᶠ y in 𝓝 y₀, psiE y₀ - d / 3 < psiE y :=
      hpsiE_cont.continuousAt.tendsto.eventually (lt_mem_nhds (by linarith))
    have hlt_act : (((F.action y₀).toReal - d / 3 : ℝ) : EReal) < F.action y₀ := by
      obtain ⟨r₀, hr₀⟩ : ∃ r₀ : ℝ, F.action y₀ = (r₀ : EReal) :=
        ⟨(F.action y₀).toReal, (F.coe_action_toReal hy₀_dom).symm⟩
      rw [hr₀, EReal.toReal_coe, EReal.coe_lt_coe_iff]; linarith
    have hact_nhds :
        ∀ᶠ y in 𝓝 y₀, (((F.action y₀).toReal - d / 3 : ℝ) : EReal) < F.action y :=
      F.lowerSemicontinuous_action y₀ _ hlt_act
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp (hpsi_nhds.and hact_nhds)
    have hnhds_box : domBox ∩ Metric.ball θ ρ ∈ 𝓝[domBox] θ :=
      inter_mem_nhdsWithin domBox (Metric.ball_mem_nhds θ hρ)
    filter_upwards [hnhds_box] with θ' ⟨hθ', hdist⟩
    let y' := x + θ' (1, x)
    have hy'_dom : y' ∈ F.domAction := F.mem_domAction_of_action_le (hθ'.2.2.2 x hx)
    have hy'_ball : y' ∈ Metric.ball y₀ ρ := by
      have hdist_eq : dist y' y₀ = dist (θ' (1, x)) (θ (1, x)) := by
        simp [y', y₀, dist_eq_norm]
      rw [Metric.mem_ball, hdist_eq]
      exact (BoundedContinuousFunction.dist_coe_le_dist _).trans_lt (Metric.mem_ball.mp hdist)
    obtain ⟨hy'_psi, hy'_act⟩ := hball hy'_ball
    rw [← F.coe_action_toReal hy'_dom, EReal.coe_lt_coe_iff] at hy'_act
    have hr_lt_y' : r < (F.action y').toReal + psiE y' := by
      dsimp [d] at hy'_psi hy'_act ⊢; linarith
    exact hr_lt_y'.trans_le (le_csSup (hΓ_bddAbove θ' hθ') (mem_image_of_mem _ hx))
  obtain ⟨θstar, hθstar_mem, -, hθstar_dist, hθstar_ek⟩ :=
    ekeland_on_isClosed hdomBox_cl hΓ_lsc hΓ_bddBelow
      (div_pos (sq_pos_of_pos hε_pos) (by positivity : (0 : ℝ) < 16))
      (half_pos hε_pos) h0_mem hΓ_0_le
  let C : Set X := (fun x ↦ x + θstar (1, x)) '' A
  have hC_ne : C.Nonempty := hA_ne.image _
  have hC_cont_map : Continuous (fun x : X ↦ x + θstar (1, x)) :=
    continuous_id.add (θstar.continuous.comp (continuous_const.prodMk continuous_id))
  have hC_comp : IsCompact C := hA_comp.image hC_cont_map
  have hC_bdd : ∃ M : ℝ, ∀ y ∈ C, F.action y ≤ (M : EReal) :=
    ⟨c + ε ^ 2 / 8, by rintro _ ⟨x, hx, rfl⟩; exact hθstar_mem.2.2.2 x hx⟩
  have hC_dom : C ⊆ F.domAction := by
    rintro _ ⟨x, hx, rfl⟩; exact F.mem_domAction_of_action_le (hθstar_mem.2.2.2 x hx)
  have hC_act_cont : ContinuousOn F.action C :=
    F.continuousOn_action_of_isCompact hC_ne hC_comp hC_bdd
  let obj : X → ℝ := fun y ↦ (F.action y).toReal + psiE y
  have hobj_cont : ContinuousOn obj C :=
    (EReal.continuousOn_toReal.comp hC_act_cont fun y hy ↦ by
      simp [F.action_ne_bot y, F.action_ne_top_iff.mpr (hC_dom hy)]).add hpsiE_cont.continuousOn
  let S : Set X := {y ∈ C | Γ θstar - ε ^ 2 / 64 ≤ obj y}
  have hS_closed : IsClosed S :=
    hobj_cont.preimage_isClosed_of_isClosed hC_comp.isClosed isClosed_Ici
  have hS_comp : IsCompact S := hC_comp.of_isClosed_subset hS_closed fun _ hy ↦ hy.1
  have hS_ne : S.Nonempty := by
    obtain ⟨y_max, hy_max_C, hy_max⟩ := hC_comp.exists_isMaxOn hC_ne hobj_cont
    refine ⟨y_max, hy_max_C, ?_⟩
    have hle_max : Γ θstar ≤ obj y_max := by
      refine csSup_le (hA_ne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact hy_max (mem_image_of_mem _ hx)
    linarith [sq_pos_of_pos hε_pos]
  by_contra hno_crit
  push Not at hno_crit
  have hdesc : ∀ y ∈ S, ∃ ξ : X, ξ ≠ y ∧ ξ ∈ F.domPsi ∧
      (clarkeDirDeriv F.phiFun y (ξ - y) : EReal) + F.psi ξ <
        F.psi y + ((-ε * ‖ξ - y‖ : ℝ) : EReal) := by
    intro y hyS
    have hy_dom : y ∈ F.domAction := hC_dom hyS.1
    have hy_obj_ge : Γ θstar - ε ^ 2 / 64 ≤ obj y := hyS.2
    have hy_act_ge : ((c - ε ^ 2 / 2 : ℝ) : EReal) ≤ F.action y := by
      have h1 : c ≤ Γ θstar := hΓ_ge_c θstar hθstar_mem
      have h2 : psiE y ≤ ε ^ 2 / 4 := hpsiE_le y
      rw [← F.coe_action_toReal hy_dom, EReal.coe_le_coe_iff]
      dsimp [obj] at hy_obj_ge; linarith [sq_pos_of_pos hε_pos]
    obtain ⟨x, hxA, hyx⟩ := hyS.1
    have hy_act_le : F.action y ≤ ((c + ε ^ 2 / 8 : ℝ) : EReal) := by
      rw [← hyx]; exact hθstar_mem.2.2.2 x hxA
    have hy_dist_A : ∃ a ∈ A, dist y a ≤ ε / 2 := ⟨x, hxA, by
      dsimp only at hyx
      rw [← hyx, dist_eq_norm, add_sub_cancel_left, ← dist_zero_right]
      have hdist0 : dist (θstar (1, x)) 0 ≤ dist θstar (0 : unitInterval × X →ᵇ X) := by
        simpa using BoundedContinuousFunction.dist_coe_le_dist (f := θstar) (g := 0) (1, x)
      exact hdist0.trans hθstar_dist⟩
    have hy_infE :
        (∀ e ∈ E, (c : EReal) ≤ F.action e) → Metric.infDist y E < ε := fun hE_ge ↦ by
      have hΓ_E := hΓ_ge_E θstar hθstar_mem hE_ge
      have hy_act_real : (F.action y).toReal ≤ c + ε ^ 2 / 8 := by
        rwa [← F.coe_action_toReal hy_dom, EReal.coe_le_coe_iff] at hy_act_le
      have hpsi_pos : 0 < psiE y := by dsimp [obj] at hy_obj_ge; linarith [sq_pos_of_pos hε_pos]
      dsimp [psiE] at hpsi_pos
      split_ifs at hpsi_pos
      have hmax_pos : 0 < max 0 (1 - Metric.infDist y E / ε) :=
        pos_of_mul_pos_right hpsi_pos (by positivity)
      simp only [lt_max_iff, lt_self_iff_false, false_or, sub_pos, div_lt_one hε_pos] at hmax_pos
      exact hmax_pos
    obtain ⟨z, hz⟩ := hno_crit y hy_dom hy_act_ge hy_act_le hy_dist_A hy_infE
    have hz_psi : z ∈ F.domPsi := by
      by_contra htop
      rw [SzulkinFunctional.domPsi_def, mem_ofPred_eq, not_lt_top_iff] at htop
      rw [htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hz
      exact not_top_lt hz
    have hne : z ≠ y := by
      intro heq
      subst heq
      simp only [sub_self, clarkeDirDeriv_zero_right, EReal.coe_zero, zero_add, norm_zero,
        mul_zero, add_zero] at hz
      exact lt_irrefl _ hz
    refine ⟨z, hne, hz_psi, ?_⟩
    rw [F.psi_eq_coe_toReal hy_dom.1, F.psi_eq_coe_toReal hz_psi, ← EReal.coe_add,
      ← EReal.coe_add, EReal.coe_lt_coe_iff] at hz ⊢
    linarith
  let C_low : Set X := {y ∈ C | obj y ≤ Γ θstar - ε ^ 2 / 32}
  have hLow_cl : IsClosed C_low :=
    hobj_cont.preimage_isClosed_of_isClosed hC_comp.isClosed isClosed_Iic
  have hLow_disj : Disjoint S C_low := disjoint_left.mpr fun y hyS hyLow ↦ by
    have : (0 : ℝ) < ε ^ 2 := sq_pos_of_pos hε_pos
    linarith [hyS.2, hyLow.2]
  let B' : Set X := A ∩ B
  have hB'_cl : IsClosed B' := hA_comp.isClosed.inter hB_cl
  have hB'_disj : Disjoint S B' := disjoint_left.mpr fun y hyS ⟨hyA, hyB⟩ ↦ by
    have hy_dom := hC_dom hyS.1
    have hobj_ge := hyS.2
    rcases hsep_eps with ⟨hE_ge, hdist_BE⟩ | ⟨M, hMc, hBM⟩
    · have hB_real : (F.action y).toReal ≤ c := by
        have := hB_le y hyB
        rwa [← F.coe_action_toReal hy_dom, EReal.coe_le_coe_iff] at this
      have hpsi_0 : psiE y = 0 := by
        dsimp [psiE]
        split_ifs
        obtain ⟨e, he⟩ := hdual A hA_mem
        have hE_ne : E.Nonempty := ⟨e, he.1.2⟩
        have hε_le : ε ≤ Metric.infDist y E :=
          (Metric.le_infDist hE_ne).mpr fun e' he' ↦ (hdist_BE y hyB e' he').le
        have hsub0 : 1 - Metric.infDist y E / ε ≤ 0 :=
          sub_nonpos.mpr ((one_le_div hε_pos).mpr hε_le)
        simp [max_eq_left hsub0]
      have hΓ_ge := hΓ_ge_E θstar hθstar_mem hE_ge
      dsimp [obj] at hobj_ge
      linarith [sq_pos_of_pos hε_pos]
    · have hB_real : (F.action y).toReal ≤ M := by
        have := hBM y hyB
        rwa [← F.coe_action_toReal hy_dom, EReal.coe_le_coe_iff] at this
      have hΓ_ge := hΓ_ge_c θstar hθstar_mem
      dsimp [obj] at hobj_ge
      linarith [hpsiE_le y, sq_pos_of_pos hε_pos]
  obtain ⟨δ, hδ, w, hw_cont, hw_norm, hw_vanish, hw_desc⟩ :=
    exists_clarke_descent_deformation F hC_dom hS_ne hS_comp (fun _ hy ↦ hy.1)
      hLow_cl hLow_disj hB'_cl hB'_disj hε_pos hdesc
  let A_S : Set X := A ∩ (fun x ↦ x + θstar (1, x)) ⁻¹' S
  have hAS_cl : IsClosed A_S :=
    hA_comp.isClosed.inter (hS_closed.preimage hC_cont_map)
  have hAS_ne : A_S.Nonempty := by
    obtain ⟨y, hyS⟩ := hS_ne
    obtain ⟨x, hxA, rfl⟩ := hyS.1
    exact ⟨x, hxA, hyS⟩
  have hAS_disj_B : Disjoint A_S B := disjoint_left.mpr fun x ⟨hxA, hxS⟩ hyB ↦ by
    have hθ0 : θstar (1, x) = 0 := hθstar_mem.2.2.1 1 x hyB
    have hmemS : x ∈ S := by simpa [hθ0] using hxS
    exact disjoint_left.mp hB'_disj hmemS ⟨hxA, hyB⟩
  let χ : X → ℝ := fun x ↦
    if B.Nonempty then Metric.infDist x B / (Metric.infDist x A_S + Metric.infDist x B) else 1
  have hχ_cont : Continuous χ := by
    dsimp [χ]; split_ifs with hBne
    · refine (Metric.continuous_infDist_pt B).div
        ((Metric.continuous_infDist_pt A_S).add (Metric.continuous_infDist_pt B)) fun x h0 ↦ ?_
      have h1 : Metric.infDist x A_S = 0 := by
        linarith [Metric.infDist_nonneg (x := x) (s := A_S),
          Metric.infDist_nonneg (x := x) (s := B)]
      have h2 : Metric.infDist x B = 0 := by
        linarith [Metric.infDist_nonneg (x := x) (s := A_S),
          Metric.infDist_nonneg (x := x) (s := B)]
      exact disjoint_left.mp hAS_disj_B
        ((hAS_cl.mem_iff_infDist_zero hAS_ne).mpr h1)
        ((hB_cl.mem_iff_infDist_zero hBne).mpr h2)
    · exact continuous_const
  have hχ_nonneg : ∀ x, 0 ≤ χ x := fun x ↦ by
    dsimp [χ]; split_ifs
    · exact div_nonneg Metric.infDist_nonneg
        (add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg)
    · exact zero_le_one
  have hχ_le_one : ∀ x, χ x ≤ 1 := fun x ↦ by
    dsimp [χ]; split_ifs with hBne
    · have hden : 0 ≤ Metric.infDist x A_S + Metric.infDist x B :=
        add_nonneg Metric.infDist_nonneg Metric.infDist_nonneg
      rcases eq_or_lt_of_le hden with h0 | hpos
      · have hB0 : Metric.infDist x B = 0 := by
          linarith [Metric.infDist_nonneg (x := x) (s := A_S),
            Metric.infDist_nonneg (x := x) (s := B)]
        simp [hB0]
      · exact (div_le_one hpos).mpr (le_add_of_nonneg_left Metric.infDist_nonneg)
    · exact le_rfl
  have hχ_B : ∀ b ∈ B, χ b = 0 := fun b hb ↦ by
    have hBne : B.Nonempty := ⟨b, hb⟩
    simp [χ, hBne, Metric.infDist_zero_of_mem hb]
  have hχ_AS : ∀ x ∈ A_S, χ x = 1 := fun x hx ↦ by
    dsimp [χ]; split_ifs with hBne
    · have h0 : Metric.infDist x A_S = 0 := Metric.infDist_zero_of_mem hx
      have hpos : 0 < Metric.infDist x B := by
        rw [lt_iff_le_and_ne]
        refine ⟨Metric.infDist_nonneg, fun heq ↦ ?_⟩
        exact disjoint_left.mp hAS_disj_B hx ((hB_cl.mem_iff_infDist_zero hBne).mpr heq.symm)
      rw [h0, zero_add, div_self hpos.ne']
    · rfl
  let s : ℝ := min δ (ε / 32)
  have hs_pos : 0 < s := lt_min hδ (by positivity)
  have hs_le_δ : s ≤ δ := min_le_left _ _
  have hs_le_ε : s ≤ ε / 32 := min_le_right _ _
  let δθ_fun : unitInterval × X → X :=
    fun p ↦ (s * (p.1 : ℝ) * χ p.2) • w (p.2 + θstar (1, p.2))
  have hδθ_cont : Continuous δθ_fun :=
    ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).mul
      (hχ_cont.comp continuous_snd)).smul
      (hw_cont.comp (continuous_snd.add (θstar.continuous.comp
        (continuous_const.prodMk continuous_snd))))
  have hδθ_norm : ∀ p : unitInterval × X, ‖δθ_fun p‖ ≤ s := fun p ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hs_pos.le p.1.2.1)
      (hχ_nonneg p.2))]
    calc s * (p.1 : ℝ) * χ p.2 * ‖w (p.2 + θstar (1, p.2))‖
        ≤ s * 1 * 1 * 1 := by
          refine mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left p.1.2.2 hs_pos.le)
            (hχ_le_one p.2) (hχ_nonneg p.2) (mul_nonneg hs_pos.le zero_le_one))
            (hw_norm _) (norm_nonneg _) (mul_nonneg (mul_nonneg hs_pos.le zero_le_one) zero_le_one)
      _ = s := by ring
  let δθ : unitInterval × X →ᵇ X :=
    BoundedContinuousFunction.ofNormedAddCommGroup δθ_fun hδθ_cont s hδθ_norm
  let θ_s : unitInterval × X →ᵇ X := θstar + δθ
  have hθ_s_dist : dist θ_s θstar ≤ s := by
    rw [dist_eq_norm, add_sub_cancel_left]
    exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hδθ_cont hs_pos.le hδθ_norm
  have hθ_s_mem : θ_s ∈ domBox := by
    refine ⟨Metric.mem_closedBall.mpr ?_, fun x ↦ ?_, fun t b hb ↦ ?_, fun x hxA ↦ ?_⟩
    · calc dist θ_s 0 ≤ dist θ_s θstar + dist θstar 0 := dist_triangle _ _ _
        _ ≤ s + ε / 2 := add_le_add hθ_s_dist hθstar_dist
        _ ≤ ε / 32 + ε / 2 := by gcongr
        _ ≤ ε := by linarith
    · simp [θ_s, δθ, δθ_fun, hθstar_mem.2.1 x]
    · simp [θ_s, δθ, δθ_fun, hθstar_mem.2.2.1 t b hb, hχ_B b hb]
    · let y := x + θstar (1, x)
      have hyC : y ∈ C := mem_image_of_mem _ hxA
      have hy_act_le : F.action y ≤ ((c + ε ^ 2 / 8 : ℝ) : EReal) := hθstar_mem.2.2.2 x hxA
      have hstep : x + θ_s (1, x) = y + (s * χ x) • w y := by
        simp [θ_s, δθ, δθ_fun, y, add_assoc]
      rw [hstep]
      by_cases hχ0 : χ x = 0
      · simpa [hχ0] using hy_act_le
      · have hsχ_mem : s * χ x ∈ Ioc (0 : ℝ) δ :=
          ⟨mul_pos hs_pos (lt_of_le_of_ne (hχ_nonneg x) (Ne.symm hχ0)),
            (mul_le_of_le_one_right hs_pos.le (hχ_le_one x)).trans hs_le_δ⟩
        exact ((hw_desc (s * χ x) hsχ_mem y hyC).2.1).trans hy_act_le
  have hθ_s_ne : θ_s ≠ θstar := by
    obtain ⟨x₀, hx₀A, hx₀S⟩ := hAS_ne
    intro heq
    have hval := congrArg (fun f : unitInterval × X →ᵇ X ↦ f (1, x₀)) heq
    simp only [θ_s, FunLike.coe_add, Pi.add_apply, δθ,
      BoundedContinuousFunction.coe_ofNormedAddCommGroup, δθ_fun, Set.Icc.coe_one, mul_one,
      hχ_AS x₀ ⟨hx₀A, hx₀S⟩, add_eq_left] at hval
    have hw_ne0 : w (x₀ + θstar (1, x₀)) ≠ 0 := fun hw0 ↦ by
      have hdrop := (hw_desc s ⟨hs_pos, hs_le_δ⟩ _ (mem_image_of_mem _ hx₀A)).2.2 hx₀S
      rw [hw0, smul_zero, add_zero] at hdrop
      have hy_dom := hC_dom (mem_image_of_mem _ hx₀A)
      rw [← F.coe_action_toReal hy_dom, ← EReal.coe_add, EReal.coe_le_coe_iff] at hdrop
      linarith [mul_pos hs_pos hε_pos]
    exact hw_ne0 ((smul_eq_zero.mp hval).resolve_left hs_pos.ne')
  have hEk := hθstar_ek θ_s hθ_s_mem hθ_s_ne
  have hΓ_s_le :
      Γ θ_s ≤ max (Γ θstar - 3 * ε / 4 * s) (Γ θstar - ε ^ 2 / 64 + ε / 4 * s) := by
    refine csSup_le (hA_ne.image _) ?_
    rintro _ ⟨x, hxA, rfl⟩
    let y := x + θstar (1, x)
    let y' := x + θ_s (1, x)
    have hyC : y ∈ C := mem_image_of_mem _ hxA
    have hy_dom : y ∈ F.domAction := hC_dom hyC
    have hy'_eq : y' = y + (s * χ x) • w y := by simp [y', y, θ_s, δθ, δθ_fun, add_assoc]
    have hy'_dom : y' ∈ F.domAction := F.mem_domAction_of_action_le (hθ_s_mem.2.2.2 x hxA)
    have hdist_yy' : dist y' y ≤ s := by
      rw [hy'_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hs_pos.le (hχ_nonneg x))]
      calc (s * χ x) * ‖w y‖ ≤ (s * 1) * 1 := by
            gcongr
            · exact hχ_le_one x
            · exact hw_norm y
        _ = s := by ring
    have hpsi_diff : psiE y' ≤ psiE y + (ε / 4) * s := by
      have hlip := (le_abs_self (psiE y' - psiE y)).trans (hpsiE_lip y' y)
      linarith [mul_le_mul_of_nonneg_left hdist_yy' (by positivity : 0 ≤ ε / 4)]
    by_cases hyS : y ∈ S
    · have hxAS : x ∈ A_S := ⟨hxA, hyS⟩
      have hdesc_S := (hw_desc s ⟨hs_pos, hs_le_δ⟩ y hyC).2.2 hyS
      have hact_S : (F.action y').toReal ≤ (F.action y).toReal - s * ε := by
        have hy'_eq_s : y' = y + s • w y := by rw [hy'_eq, hχ_AS x hxAS, mul_one]
        rw [hy'_eq_s]
        rw [← F.coe_action_toReal hy_dom, ← EReal.coe_add] at hdesc_S
        have hy'_dom_s : y + s • w y ∈ F.domAction := hy'_eq_s ▸ hy'_dom
        rw [← F.coe_action_toReal hy'_dom_s, EReal.coe_le_coe_iff] at hdesc_S
        linarith
      have hobj_y_le : obj y ≤ Γ θstar := le_csSup (hΓ_bddAbove θstar hθstar_mem)
        (mem_image_of_mem _ hxA)
      refine le_max_of_le_left ?_
      dsimp [obj] at hobj_y_le ⊢
      linarith
    · have hact_C : (F.action y').toReal ≤ (F.action y).toReal := by
        by_cases hχ0 : χ x = 0
        · simp [hy'_eq, hχ0]
        · have hsχ_mem : s * χ x ∈ Ioc (0 : ℝ) δ :=
            ⟨mul_pos hs_pos (lt_of_le_of_ne (hχ_nonneg x) (Ne.symm hχ0)),
              (mul_le_of_le_one_right hs_pos.le (hχ_le_one x)).trans hs_le_δ⟩
          have hle := (hw_desc (s * χ x) hsχ_mem y hyC).2.1
          rw [← hy'_eq, ← F.coe_action_toReal hy'_dom, ← F.coe_action_toReal hy_dom,
            EReal.coe_le_coe_iff] at hle
          exact hle
      have hobj_lt : obj y < Γ θstar - ε ^ 2 / 64 := by
        by_contra hge
        push Not at hge
        exact hyS ⟨hyC, hge⟩
      refine le_max_of_le_right ?_
      dsimp [obj] at hobj_lt ⊢
      linarith
  have hpen : (ε ^ 2 / 16 / (ε / 2)) * dist θ_s θstar ≤ (ε / 8) * s := by
    have heq : ε ^ 2 / 16 / (ε / 2) = ε / 8 := by field_simp [hε_pos.ne']; ring
    rw [heq]
    exact mul_le_mul_of_nonneg_left hθ_s_dist (by positivity)
  rcases le_max_iff.mp hΓ_s_le with h1 | h2
  · linarith [mul_pos hε_pos hs_pos]
  · have : (ε / 4) * s + (ε / 8) * s < ε ^ 2 / 64 := by nlinarith
    linarith

/-- **Ghoussoub–Preiss / Szulkin homotopy-stable min-max Palais–Smale principle
(`thm:vecchio`)**: if `ℱ` is a homotopy-stable family of compact subsets of `F.domPhi` with
closed extended boundary `B` and closed dual set `E` satisfying `(A ∩ E) \ B ≠ ∅` for all
`A ∈ ℱ`, `sup_B I ≤ inf_E I`, and separation `hsep`, then any minimizing sequence `A_seq` with
`sup_{A_seq n} I → c` yields a Szulkin Palais–Smale sequence `x` at level `c` with
`infDist (x n) (A_seq n) → 0`, and `infDist (x n) E → 0` whenever `c ≤ inf_E I`. -/
theorem exists_szulkinPSSeq_of_homotopyStable {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (F : SzulkinFunctional X)
    {B E : Set X} (hB_cl : IsClosed B)
    {ℱ : Set (Set X)}
    (hℱ_sub : ∀ A ∈ ℱ, IsCompact A ∧ A ⊆ F.domPhi)
    (hℱ_stab : ∀ A ∈ ℱ, ∀ η : unitInterval × X → X, Continuous η →
      (∀ x : X, η (0, x) = x) → (∀ t : unitInterval, ∀ b ∈ B, η (t, b) = b) →
      (∀ t : unitInterval, ∀ x ∈ A, η (t, x) ∈ F.domPhi) →
      (fun x ↦ η (1, x)) '' A ∈ ℱ)
    {c : ℝ}
    (hc_le : ∀ A ∈ ℱ, (c : EReal) ≤ sSup (F.action '' A))
    (hdual : ∀ A ∈ ℱ, ((A ∩ E) \ B).Nonempty)
    (hBE : ∀ b ∈ B, ∀ e ∈ E, F.action b ≤ F.action e)
    (hsep : (∃ δ > (0 : ℝ), ∀ b ∈ B, ∀ e ∈ E, δ ≤ dist b e) ∨
      (∃ M : ℝ, M < c ∧ ∀ b ∈ B, F.action b ≤ (M : EReal)))
    {A_seq : ℕ → Set X} (hA_mem : ∀ n, A_seq n ∈ ℱ)
    (hA_bdd : ∀ n, ∃ M : ℝ, ∀ x ∈ A_seq n, F.action x ≤ (M : EReal))
    (hA_sup : Tendsto (fun n ↦ sSup (F.action '' A_seq n)) atTop (𝓝 (c : EReal))) :
    ∃ x : ℕ → X, IsSzulkinPSSeq F c x ∧
      Tendsto (fun n ↦ Metric.infDist (x n) (A_seq n)) atTop (𝓝 0) ∧
      ((∀ e ∈ E, (c : EReal) ≤ F.action e) →
        Tendsto (fun n ↦ Metric.infDist (x n) E) atTop (𝓝 0)) := by
  classical
  obtain ⟨δ₀, hδ₀, hdom_ball⟩ := F.exists_pos_closedBall_subset_domPhi (c + 1)
  have hB_le : ∀ b ∈ B, F.action b ≤ (c : EReal) := fun b hb ↦ by
    by_contra hlt
    push Not at hlt
    have hr_ex : ∃ r : ℝ, 0 < r ∧ ((c + r : ℝ) : EReal) ≤ F.action b := by
      cases hval : F.action b with
      | bot => exact absurd hval (F.action_ne_bot b)
      | top => exact ⟨1, one_pos, le_top⟩
      | coe m =>
        rw [hval, EReal.coe_lt_coe_iff] at hlt
        exact ⟨(m - c) / 2, by linarith, EReal.coe_le_coe_iff.mpr (by linarith)⟩
    obtain ⟨r, hr, hcr_le⟩ := hr_ex
    have hcr_lt : (c : EReal) < ((c + r : ℝ) : EReal) := EReal.coe_lt_coe_iff.mpr (by linarith)
    obtain ⟨n, hn⟩ := (hA_sup.eventually (gt_mem_nhds hcr_lt)).exists
    obtain ⟨e, he⟩ := hdual (A_seq n) (hA_mem n)
    have hbe := hBE b hb e he.1.2
    have he_le : F.action e ≤ sSup (F.action '' A_seq n) :=
      le_sSup (mem_image_of_mem _ he.1.1)
    exact absurd (hcr_le.trans (hbe.trans he_le)) (not_le_of_gt hn)
  have hex_eps : ∃ ε_max > (0 : ℝ), ε_max ≤ 1 ∧ ε_max ≤ δ₀ ∧
      (((∀ e ∈ E, (c : EReal) ≤ F.action e) ∧
        (∀ b ∈ B, ∀ e ∈ E, ε_max < dist b e)) ∨
        (∃ M : ℝ, M + ε_max ^ 2 < c ∧ ∀ b ∈ B, F.action b ≤ (M : EReal))) := by
    by_cases hE_ge : ∀ e ∈ E, (c : EReal) ≤ F.action e
    · rcases hsep with ⟨δ_BE, hδ_BE, hdist⟩ | ⟨M, hMc, hBM⟩
      · refine ⟨min (min 1 δ₀) (δ_BE / 2), lt_min (lt_min one_pos hδ₀) (half_pos hδ_BE),
          (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
          Or.inl ⟨hE_ge, fun b hb e he ↦ lt_of_lt_of_le ?_ (hdist b hb e he)⟩⟩
        exact (min_le_right _ _).trans_lt (half_lt_self hδ_BE)
      · let r := min (min 1 δ₀) (Real.sqrt ((c - M) / 2))
        have hr : 0 < r := lt_min (lt_min one_pos hδ₀) (Real.sqrt_pos.mpr (by linarith))
        refine ⟨r, hr, (min_le_left _ _).trans (min_le_left _ _),
          (min_le_left _ _).trans (min_le_right _ _), Or.inr ⟨M, ?_, hBM⟩⟩
        have hr_sq : r ^ 2 ≤ (c - M) / 2 := by
          calc r ^ 2 ≤ (Real.sqrt ((c - M) / 2)) ^ 2 := by
                gcongr; exact min_le_right _ _
            _ = (c - M) / 2 := Real.sq_sqrt (by linarith)
        linarith
    · push Not at hE_ge
      obtain ⟨e₀, he₀E, he₀_lt⟩ := hE_ge
      have he₀_ne_top : F.action e₀ ≠ ⊤ := (he₀_lt.trans_le le_top).ne
      have he₀_ne_bot : F.action e₀ ≠ ⊥ := F.action_ne_bot e₀
      let M : ℝ := (F.action e₀).toReal
      have hM_lt : M < c := by
        have h1 : (M : EReal) = F.action e₀ := EReal.coe_toReal he₀_ne_top he₀_ne_bot
        rwa [← h1, EReal.coe_lt_coe_iff] at he₀_lt
      let r := min (min 1 δ₀) (Real.sqrt ((c - M) / 2))
      have hr : 0 < r := lt_min (lt_min one_pos hδ₀) (Real.sqrt_pos.mpr (by linarith))
      refine ⟨r, hr, (min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _), Or.inr ⟨M, ?_, fun b hb ↦ ?_⟩⟩
      · have hr_sq : r ^ 2 ≤ (c - M) / 2 := by
          calc r ^ 2 ≤ (Real.sqrt ((c - M) / 2)) ^ 2 := by
                gcongr; exact min_le_right _ _
            _ = (c - M) / 2 := Real.sq_sqrt (by linarith)
        linarith [hM_lt]
      · exact (hBE b hb e₀ he₀E).trans_eq (EReal.coe_toReal he₀_ne_top he₀_ne_bot).symm
  obtain ⟨ε_max, hε_max_pos, hε_max_le1, hε_max_dom, hsep_max⟩ := hex_eps
  have hsep_of_le : ∀ ε : ℝ, 0 < ε → ε ≤ ε_max →
      ((∀ e ∈ E, (c : EReal) ≤ F.action e) ∧ (∀ b ∈ B, ∀ e ∈ E, ε < dist b e)) ∨
        (∃ M : ℝ, M + ε ^ 2 < c ∧ ∀ b ∈ B, F.action b ≤ (M : EReal)) := by
    intro ε hε hε_le
    rcases hsep_max with ⟨hE_ge, hdist⟩ | ⟨M, hMc, hBM⟩
    · exact Or.inl ⟨hE_ge, fun b hb e he ↦ hε_le.trans_lt (hdist b hb e he)⟩
    · exact Or.inr ⟨M, by nlinarith, hBM⟩
  have hsup_ge : ∀ n, (c : EReal) ≤ sSup (F.action '' A_seq n) := fun n ↦
    hc_le (A_seq n) (hA_mem n)
  have hsup_lt_top : ∀ n, sSup (F.action '' A_seq n) < ⊤ := fun n ↦ by
    obtain ⟨M, hM⟩ := hA_bdd n
    refine (sSup_le ?_).trans_lt (EReal.coe_lt_top M)
    rintro _ ⟨x, hx, rfl⟩
    exact hM x hx
  have hsup_ne_bot : ∀ n, sSup (F.action '' A_seq n) ≠ ⊥ := fun n ↦
    (lt_of_lt_of_le (bot_lt_iff_ne_bot.mpr (EReal.coe_ne_bot c)) (hsup_ge n)).ne'
  have hsup_real : ∀ n, c ≤ (sSup (F.action '' A_seq n)).toReal ∧
      sSup (F.action '' A_seq n) = (((sSup (F.action '' A_seq n)).toReal : ℝ) : EReal) := by
    intro n
    have heq := (EReal.coe_toReal (hsup_lt_top n).ne (hsup_ne_bot n)).symm
    have hge := hsup_ge n
    rw [heq, EReal.coe_le_coe_iff] at hge
    exact ⟨hge, heq⟩
  have ht2 : Tendsto (fun n : ℕ ↦ (sSup (F.action '' A_seq n)).toReal) atTop (𝓝 c) := by
    have hcont : ContinuousAt EReal.toReal (c : EReal) :=
      EReal.continuousOn_toReal.continuousAt
        (((Set.finite_singleton (⊤ : EReal)).insert ⊥).isClosed.isOpen_compl.mem_nhds (by simp))
    simpa [Function.comp_def] using hcont.tendsto.comp hA_sup
  have hN₀ : ∃ N₀ : ℕ, ∀ n ≥ N₀,
      1 / ((n : ℝ) + 1) ≤ ε_max ∧
      Real.sqrt (16 * ((sSup (F.action '' A_seq n)).toReal - c)) ≤ ε_max := by
    have ht1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht3 : Tendsto (fun n ↦ Real.sqrt (16 * ((sSup (F.action '' A_seq n)).toReal - c)))
        atTop (𝓝 0) := by
      have h0_eq : (0 : ℝ) = Real.sqrt (16 * (c - c)) := by simp
      rw [h0_eq]
      exact (Real.continuous_sqrt.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousAt.tendsto.comp ht2
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (ht1.eventually (Iic_mem_nhds hε_max_pos))
    obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (ht3.eventually (Iic_mem_nhds hε_max_pos))
    exact ⟨max N₁ N₂, fun n hn ↦ ⟨hN₁ n ((le_max_left _ _).trans hn),
      hN₂ n ((le_max_right _ _).trans hn)⟩⟩
  obtain ⟨N₀, hN₀⟩ := hN₀
  let eps_tail : ℕ → ℝ := fun n ↦
    max (1 / ((n : ℝ) + 1)) (Real.sqrt (16 * ((sSup (F.action '' A_seq n)).toReal - c)))
  have heps_tail_pos : ∀ n, 0 < eps_tail n := fun n ↦
    lt_of_lt_of_le (one_div_pos.mpr (by positivity)) (le_max_left _ _)
  have heps_tail_le : ∀ n ≥ N₀, eps_tail n ≤ ε_max := fun n hn ↦
    max_le (hN₀ n hn).1 (hN₀ n hn).2
  have htail_crit : ∀ n ≥ N₀, ∃ y : X, y ∈ F.domAction ∧
      ((c - eps_tail n ^ 2 / 2 : ℝ) : EReal) ≤ F.action y ∧
      F.action y ≤ ((c + eps_tail n ^ 2 / 8 : ℝ) : EReal) ∧
      (∃ a ∈ A_seq n, dist y a ≤ eps_tail n / 2) ∧
      ((∀ e ∈ E, (c : EReal) ≤ F.action e) → Metric.infDist y E < eps_tail n) ∧
      ∀ z : X, F.psi y ≤ (clarkeDirDeriv F.phiFun y (z - y) : EReal) + F.psi z +
        ((eps_tail n * ‖z - y‖ : ℝ) : EReal) := by
    intro n hn
    have hεn := heps_tail_pos n
    have hεn_max := heps_tail_le n hn
    refine exists_szulkin_approx_critical_of_homotopyStable F hB_cl hℱ_stab hdom_ball
      hεn (hεn_max.trans hε_max_le1) (hεn_max.trans hε_max_dom) hc_le hdual hB_le
      (hsep_of_le (eps_tail n) hεn hεn_max) (hA_mem n) (hℱ_sub _ (hA_mem n)).1 fun x hx ↦ ?_
    have hx_le : F.action x ≤ sSup (F.action '' A_seq n) := le_sSup (mem_image_of_mem _ hx)
    rw [(hsup_real n).2] at hx_le
    have hsq : 16 * ((sSup (F.action '' A_seq n)).toReal - c) ≤ eps_tail n ^ 2 := by
      have hsqrt_le : Real.sqrt (16 * ((sSup (F.action '' A_seq n)).toReal - c)) ≤ eps_tail n :=
        le_max_right _ _
      calc 16 * ((sSup (F.action '' A_seq n)).toReal - c)
          = (Real.sqrt (16 * ((sSup (F.action '' A_seq n)).toReal - c))) ^ 2 :=
            (Real.sq_sqrt (by linarith [(hsup_real n).1])).symm
        _ ≤ eps_tail n ^ 2 := by gcongr
    exact hx_le.trans (EReal.coe_le_coe_iff.mpr (by linarith))
  choose y_tail hy_tail using htail_crit
  let y₀ := y_tail N₀ le_rfl
  obtain ⟨hy₀_dom, _, _, _, _, hy₀_ineq⟩ := hy_tail N₀ le_rfl
  let x : ℕ → X := fun n ↦ if hn : n ≥ N₀ then y_tail n hn else y₀
  let eps : ℕ → ℝ := fun n ↦ if n ≥ N₀ then eps_tail n else eps_tail N₀
  have heps_tend : Tendsto eps atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have ht3 : Tendsto (fun n ↦ Real.sqrt (16 * ((sSup (F.action '' A_seq n)).toReal - c)))
        atTop (𝓝 0) := by
      have h0_eq : (0 : ℝ) = Real.sqrt (16 * (c - c)) := by simp
      rw [h0_eq]
      exact (Real.continuous_sqrt.comp (continuous_const.mul (continuous_id.sub continuous_const)))
        |>.continuousAt.tendsto.comp ht2
    have htail_tend : Tendsto eps_tail atTop (𝓝 0) := by
      simpa [eps_tail] using ht1.max ht3
    refine htail_tend.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp [eps, hn]
  have hact_tend : Tendsto (fun n ↦ F.action (x n)) atTop (𝓝 (c : EReal)) := by
    have hreal_tend : Tendsto (fun n ↦ (F.action (x n)).toReal) atTop (𝓝 c) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub ((heps_tend.pow 2).div_const 2))
        (by simpa using tendsto_const_nhds.add ((heps_tend.pow 2).div_const 8)) ?_ ?_
      · filter_upwards [eventually_ge_atTop N₀] with n hn
        obtain ⟨hdom, hge, -, -, -, -⟩ := hy_tail n hn
        simp only [x, eps, hn, ↓reduceDIte, ↓reduceIte]
        rwa [← F.coe_action_toReal hdom, EReal.coe_le_coe_iff] at hge
      · filter_upwards [eventually_ge_atTop N₀] with n hn
        obtain ⟨hdom, -, hle, -, -, -⟩ := hy_tail n hn
        simp only [x, eps, hn, ↓reduceDIte, ↓reduceIte]
        rwa [← F.coe_action_toReal hdom, EReal.coe_le_coe_iff] at hle
    have hcoe := (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hreal_tend
    refine hcoe.congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    have hdom : x n ∈ F.domAction := by simp [x, hn, (hy_tail n hn).1]
    exact F.coe_action_toReal hdom
  refine ⟨x, ⟨hact_tend, eps, fun n ↦ ?_, heps_tend, fun n ↦ ?_⟩, ?_, fun hE_ge ↦ ?_⟩
  · dsimp [eps]; split_ifs <;> exact (heps_tail_pos _).le
  · by_cases hn : n ≥ N₀
    · simp only [x, eps, hn, ↓reduceDIte, ↓reduceIte]
      exact ⟨(hy_tail n hn).1, (hy_tail n hn).2.2.2.2.2⟩
    · simp only [x, eps, hn, ↓reduceDIte, ↓reduceIte]
      exact ⟨hy₀_dom, hy₀_ineq⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using heps_tend.div_const 2)
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    obtain ⟨-, -, -, ⟨a, ha, hdist⟩, -, -⟩ := hy_tail n hn
    simp only [x, eps, hn, ↓reduceDIte, ↓reduceIte]
    exact (Metric.infDist_le_dist_of_mem ha).trans hdist
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds heps_tend
      (Eventually.of_forall fun _ ↦ Metric.infDist_nonneg) ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    simp only [x, eps, hn, ↓reduceDIte, ↓reduceIte]
    exact ((hy_tail n hn).2.2.2.2.1 hE_ge).le

/-- Specialization of `TauCeti.exists_szulkinPSSeq_of_homotopyStable` to the unlocalized case
`B = ∅` and `E = Set.univ`, requiring no boundary or separation hypotheses. -/
theorem exists_szulkinPSSeq_of_homotopyStable_empty {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (F : SzulkinFunctional X)
    {ℱ : Set (Set X)}
    (hℱ_sub : ∀ A ∈ ℱ, IsCompact A ∧ A ⊆ F.domPhi)
    (hℱ_ne : ∀ A ∈ ℱ, A.Nonempty)
    (hℱ_stab : ∀ A ∈ ℱ, ∀ η : unitInterval × X → X, Continuous η →
      (∀ x : X, η (0, x) = x) → (∀ t : unitInterval, ∀ x ∈ A, η (t, x) ∈ F.domPhi) →
      (fun x ↦ η (1, x)) '' A ∈ ℱ)
    {c : ℝ}
    (hc_le : ∀ A ∈ ℱ, (c : EReal) ≤ sSup (F.action '' A))
    {A_seq : ℕ → Set X} (hA_mem : ∀ n, A_seq n ∈ ℱ)
    (hA_bdd : ∀ n, ∃ M : ℝ, ∀ x ∈ A_seq n, F.action x ≤ (M : EReal))
    (hA_sup : Tendsto (fun n ↦ sSup (F.action '' A_seq n)) atTop (𝓝 (c : EReal))) :
    ∃ x : ℕ → X, IsSzulkinPSSeq F c x ∧
      Tendsto (fun n ↦ Metric.infDist (x n) (A_seq n)) atTop (𝓝 0) := by
  have hex := exists_szulkinPSSeq_of_homotopyStable F (B := (∅ : Set X)) (E := (univ : Set X))
    isClosed_empty hℱ_sub
    (fun A hA η hη h0 _ hdom ↦ hℱ_stab A hA η hη h0 hdom)
    hc_le (fun A hA ↦ by simpa using hℱ_ne A hA)
    (fun _ hb ↦ hb.elim) (Or.inl ⟨1, one_pos, fun _ hb ↦ hb.elim⟩)
    hA_mem hA_bdd hA_sup
  exact ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2.1⟩

end HomotopyStableMinMax

end TauCeti

