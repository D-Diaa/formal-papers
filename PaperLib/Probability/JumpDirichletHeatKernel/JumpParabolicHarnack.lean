module

public import PaperLib.Probability.JumpDirichletHeatKernel.BombieriGiusti
public import PaperLib.Probability.JumpDirichletHeatKernel.MoserIteration
public import PaperLib.Probability.JumpDirichletHeatKernel.LogWeakTail
public import PaperLib.Probability.JumpDirichletHeatKernel.SubMarkovKernel

/-!
# Scale-Adapted Ball Parabolic Harnack Inequality for Jump Dirichlet Forms

Assembles the Bombieri–Giusti lemma (`BombieriGiusti`), the backward and forward Moser
$L^q \to L^\infty$ iteration bounds (`MoserIteration`), and the Moser logarithmic weak-$L^1$ tail
estimates (`LogWeakTail`) to prove the scale-adapted ball parabolic Harnack inequality for killed
pure-jump Hunt heat kernels (`ProbabilityTheory.chenKumagai_ball_parabolicHarnack_aux`).
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section JumpParabolicHarnack

private lemma scale_rev_holder {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Q : Set Ω} {f v : Ω → ℝ} {c C₀ δ κ q : ℝ}
    (hQ_meas : MeasurableSet Q) (hc : 0 < c) (hq : 0 < q)
    (hf_nn : ∀ ω ∈ Q, 0 ≤ f ω) (hv_eq : ∀ ω ∈ Q, v ω = c * f ω)
    {ω : Ω} (hω_eq : v ω = c * f ω)
    (hbase : f ω ≤ (C₀ / δ ^ κ) ^ (1 / q) * ((μ.real Q)⁻¹ * ∫ y in Q, f y ^ q ∂μ) ^ (1 / q)) :
    v ω ≤ (C₀ / δ ^ κ) ^ (1 / q) * ((μ.real Q)⁻¹ * ∫ y in Q, v y ^ q ∂μ) ^ (1 / q) := by
  have hint_eq : ∫ y in Q, v y ^ q ∂μ = c ^ q * ∫ y in Q, f y ^ q ∂μ := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun hQ_meas fun y hy ↦ by
      rw [hv_eq y hy, Real.mul_rpow hc.le (hf_nn y hy)]
  have havg_nn : 0 ≤ (μ.real Q)⁻¹ * ∫ y in Q, f y ^ q ∂μ :=
    mul_nonneg (inv_nonneg.mpr measureReal_nonneg)
      (setIntegral_nonneg hQ_meas fun y hy ↦ Real.rpow_nonneg (hf_nn y hy) q)
  have hrhs_eq : ((μ.real Q)⁻¹ * ∫ y in Q, v y ^ q ∂μ) ^ (1 / q) =
      c * ((μ.real Q)⁻¹ * ∫ y in Q, f y ^ q ∂μ) ^ (1 / q) := by
    rw [hint_eq, show (μ.real Q)⁻¹ * (c ^ q * ∫ y in Q, f y ^ q ∂μ) =
        c ^ q * ((μ.real Q)⁻¹ * ∫ y in Q, f y ^ q ∂μ) by ring,
      Real.mul_rpow (Real.rpow_nonneg hc.le q) havg_nn, ← Real.rpow_mul hc.le,
      mul_one_div_cancel hq.ne', Real.rpow_one]
  rw [hω_eq, hrhs_eq]
  have h1 := mul_le_mul_of_nonneg_left hbase hc.le
  linarith [show c * ((C₀ / δ ^ κ) ^ (1 / q) *
      ((μ.real Q)⁻¹ * ∫ y in Q, f y ^ q ∂μ) ^ (1 / q)) =
    (C₀ / δ ^ κ) ^ (1 / q) * (c * ((μ.real Q)⁻¹ * ∫ y in Q, f y ^ q ∂μ) ^ (1 / q)) by ring]

/-- Uniform $\varepsilon$-regularized Steklov ball parabolic Harnack inequality across the nested
cylinders $Q_-(1/2)$ and $Q_+(1/2)$ via two applications of the Bombieri–Giusti lemma. -/
private theorem steklov_ball_parabolicHarnack_eps {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) (gp : HarnackParams) :
    ∃ C_H ≥ (1 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D →
        ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {R s₀ h ε : ℝ},
          0 < R → Metric.ball x₀ R ⊆ D → 0 ≤ s₀ → 0 < h → 0 < ε →
          ∀ {x_star : EuclideanSpace ℝ (Fin d)}, x_star ∈ D →
          let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
            steklovHeatKernel pD D s₀ x_star h t x + ε
          ∀ z₁ ∈ harnackCylinderMinus gp β α x₀ R (1 / 2),
          ∀ z₂ ∈ harnackCylinderPlus gp β α x₀ R (1 / 2),
            w z₁.1 z₁.2 ≤ C_H * w z₂.1 z₂.2 := by
  obtain ⟨C_B, hC_B, κ_B, hκ_B, hBack⟩ := steklov_sup_le_lq_backward hsys gp
  obtain ⟨C_F, hC_F, κ_F, hκ_F, hFwd⟩ := steklov_inv_sup_le_lq_forward hsys gp
  obtain ⟨S₀, hS₀, A_tail, hA_tail, hTails⟩ := steklov_log_weak_l1_tails hsys gp
  obtain ⟨C_BG1, hC_BG1, hBG1⟩ := exists_bombieri_giusti hC_B hκ_B
    (by norm_num : (0 : ℝ) < 1 / 2) (gp.one_le_volDoubling d) hA_tail
  obtain ⟨C_BG2, hC_BG2, hBG2⟩ := exists_bombieri_giusti hC_F hκ_F
    zero_lt_one (gp.one_le_volDoubling d) hA_tail
  let C_H : ℝ := Real.exp (2 * S₀) * C_BG1 * C_BG2
  have hC_H_ge1 : 1 ≤ C_H := by
    have h1 : 1 ≤ Real.exp (2 * S₀) := Real.one_le_exp (by linarith)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le h1 hC_BG1) hC_BG2
  refine ⟨C_H, hC_H_ge1, fun {D} hD {x₀} {R s₀ h ε} hR hball hs₀ hh hε {x_star} hx_star ↦ ?_⟩
  dsimp only
  let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    steklovHeatKernel pD D s₀ x_star h t x + ε
  let τ : ℝ := stableLikeScale β α R
  have hτ_pos : 0 < τ := stableLikeScale_pos β α hR
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hw_ge_ε : ∀ t x, 0 < t → ε ≤ w t x := fun t x ht ↦ by
    have hnn := steklovHeatKernel_nonneg hpD hs₀ hh ht x_star x
    dsimp only [w]; linarith
  have hw_pos : ∀ t x, 0 < t → 0 < w t x := fun t x ht ↦ hε.trans_le (hw_ge_ε t x ht)
  let U : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioi (0 : ℝ) ×ˢ D
  have hU_open : IsOpen U := isOpen_Ioi.prod hD
  have hw_cont_U : ContinuousOn (fun ω : ℝ × EuclideanSpace ℝ (Fin d) ↦ w ω.1 ω.2) U :=
    (continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).add continuousOn_const
  let Qm := harnackCylinderMinus gp β α x₀ R
  let Qp := harnackCylinderPlus gp β α x₀ R
  have hQm1_sub_U : Qm 1 ⊆ U := fun ω hω ↦
    ⟨(mul_pos gp.aMinus_one_pos hτ_pos).trans_le hω.1.1,
      hball (Metric.ball_subset_ball
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right gp.rHi_lt_one.le hR.le)
        (by simpa only [Qm, harnackCylinderMinus_def, gp.rad_one] using hω.2))⟩
  have hQp1_sub_U : Qp 1 ⊆ U := fun ω hω ↦
    ⟨(mul_pos (gp.aPlus_pos le_rfl) hτ_pos).trans_le hω.1.1,
      hball (Metric.ball_subset_ball
        (by simpa only [one_mul] using mul_le_mul_of_nonneg_right gp.rHi_lt_one.le hR.le)
        (by simpa only [Qp, harnackCylinderPlus_def, gp.rad_one] using hω.2))⟩
  obtain ⟨c_star, htail_m, htail_p⟩ := hTails hD hR hball hs₀ hh hε hx_star
  let c₁ : ℝ := Real.exp (c_star - S₀)
  let c₂ : ℝ := Real.exp (-(c_star + S₀))
  have hc₁_pos : 0 < c₁ := Real.exp_pos _
  have hc₂_pos : 0 < c₂ := Real.exp_pos _
  let v_m : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := U.indicator fun ω ↦ c₁ * w ω.1 ω.2
  let v_p : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := U.indicator fun ω ↦ c₂ * (w ω.1 ω.2)⁻¹
  have hvm_meas : Measurable v_m :=
    measurable_indicator_of_continuousOn_isOpen hU_open (continuousOn_const.mul hw_cont_U)
  have hvp_meas : Measurable v_p :=
    measurable_indicator_of_continuousOn_isOpen hU_open
      (continuousOn_const.mul (hw_cont_U.inv₀ fun ω hω ↦ (hw_pos ω.1 ω.2 hω.1).ne'))
  have hvm_eq : ∀ ω ∈ Qm 1, v_m ω = c₁ * w ω.1 ω.2 := fun ω hω ↦
    Set.indicator_of_mem (hQm1_sub_U hω) _
  have hvp_eq : ∀ ω ∈ Qp 1, v_p ω = c₂ * (w ω.1 ω.2)⁻¹ := fun ω hω ↦
    Set.indicator_of_mem (hQp1_sub_U hω) _
  have hKm_sub_U : Icc (gp.aMinus 1 * τ) (gp.bMinus 1 * τ) ×ˢ
      Metric.closedBall x₀ (gp.rHi * R) ⊆ U := fun ω hω ↦
    ⟨(mul_pos gp.aMinus_one_pos hτ_pos).trans_le hω.1.1,
      hball (Metric.closedBall_subset_ball
        (by simpa only [one_mul] using mul_lt_mul_of_pos_right gp.rHi_lt_one hR) hω.2)⟩
  obtain ⟨M_w, hMw_bd⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall x₀ (gp.rHi * R))).exists_bound_of_continuousOn
      (hw_cont_U.mono hKm_sub_U)
  let M₁ : ℝ := c₁ * max 1 M_w
  have hM₁_pos : 0 < M₁ := mul_pos hc₁_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  have hvm_bd : ∀ ω ∈ Qm 1, 0 < v_m ω ∧ v_m ω ≤ M₁ := fun ω hω ↦ by
    rw [hvm_eq ω hω]
    have hpos := hw_pos ω.1 ω.2 (hQm1_sub_U hω).1
    have hle : w ω.1 ω.2 ≤ M_w := by
      have hmem : ω ∈ Icc (gp.aMinus 1 * τ) (gp.bMinus 1 * τ) ×ˢ
          Metric.closedBall x₀ (gp.rHi * R) :=
        ⟨hω.1, Metric.ball_subset_closedBall
          (by simpa only [Qm, harnackCylinderMinus_def, gp.rad_one] using hω.2)⟩
      have := hMw_bd ω hmem
      rwa [Real.norm_of_nonneg hpos.le] at this
    exact ⟨mul_pos hc₁_pos hpos,
      mul_le_mul_of_nonneg_left (hle.trans (le_max_right _ _)) hc₁_pos.le⟩
  let M₂ : ℝ := c₂ * ε⁻¹
  have hM₂_pos : 0 < M₂ := mul_pos hc₂_pos (inv_pos.mpr hε)
  have hvp_bd : ∀ ω ∈ Qp 1, 0 < v_p ω ∧ v_p ω ≤ M₂ := fun ω hω ↦ by
    rw [hvp_eq ω hω]
    have ht := (hQp1_sub_U hω).1
    exact ⟨mul_pos hc₂_pos (inv_pos.mpr (hw_pos ω.1 ω.2 ht)),
      mul_le_mul_of_nonneg_left (inv_anti₀ hε (hw_ge_ε ω.1 ω.2 ht)) hc₂_pos.le⟩
  have hsup_m : ∀ z₁ ∈ Qm (1 / 2), v_m z₁ ≤ C_BG1 :=
    hBG1 (fun s _ ↦ harnackCylinderMinus_measurableSet gp β α x₀ R s)
      (fun s s' _ hss' _ ↦ harnackCylinderMinus_mono gp β α x₀ hR hss')
      (harnackCylinderMinus_measureReal_pos gp β α x₀ hR le_rfl)
      (harnackCylinderMinus_measure_lt_top gp β α x₀ R 1)
      (harnackCylinderMinus_doubling gp β α x₀ hR)
      hvm_meas hM₁_pos hvm_bd
      (fun s s' hs hss' hs' q hq ω hω ↦ by
        have hsub : Qm s' ⊆ Qm 1 := harnackCylinderMinus_mono gp β α x₀ hR hs'
        have hω1 : ω ∈ Qm 1 := hsub (harnackCylinderMinus_mono gp β α x₀ hR hss'.le hω)
        exact scale_rev_holder (harnackCylinderMinus_measurableSet gp β α x₀ R s') hc₁_pos hq.1
          (fun y hy ↦ (hw_pos y.1 y.2 (hQm1_sub_U (hsub hy)).1).le)
          (fun y hy ↦ hvm_eq y (hsub hy)) (hvm_eq ω hω1)
          (hBack hD hR hball hs₀ hh hε hx_star hs hss' hs' hq.1 hq.2 ω hω))
      (fun lam hlam ↦ by
        have heq : Qm 1 ∩ {ω | lam < Real.log (v_m ω)} =
            Qm 1 ∩ {ω | lam < Real.log (c₁ * w ω.1 ω.2)} := by
          ext ω; simp only [mem_inter_iff]
          exact and_congr_right fun hω ↦ by
            change lam < Real.log (v_m ω) ↔ lam < Real.log (c₁ * w ω.1 ω.2)
            rw [hvm_eq ω hω]
        rw [heq]; exact htail_m lam hlam)
  have hsup_p : ∀ z₂ ∈ Qp (1 / 2), v_p z₂ ≤ C_BG2 :=
    hBG2 (fun s _ ↦ harnackCylinderPlus_measurableSet gp β α x₀ R s)
      (fun s s' _ hss' _ ↦ harnackCylinderPlus_mono gp β α x₀ hR hss')
      (harnackCylinderPlus_measureReal_pos gp β α x₀ hR le_rfl)
      (harnackCylinderPlus_measure_lt_top gp β α x₀ R 1)
      (harnackCylinderPlus_doubling gp β α x₀ hR)
      hvp_meas hM₂_pos hvp_bd
      (fun s s' hs hss' hs' q hq ω hω ↦ by
        have hsub : Qp s' ⊆ Qp 1 := harnackCylinderPlus_mono gp β α x₀ hR hs'
        have hω1 : ω ∈ Qp 1 := hsub (harnackCylinderPlus_mono gp β α x₀ hR hss'.le hω)
        exact scale_rev_holder (harnackCylinderPlus_measurableSet gp β α x₀ R s') hc₂_pos hq.1
          (fun y hy ↦ inv_nonneg.mpr (hw_pos y.1 y.2 (hQp1_sub_U (hsub hy)).1).le)
          (fun y hy ↦ hvp_eq y (hsub hy)) (hvp_eq ω hω1)
          (hFwd hD hR hball hs₀ hh hε hx_star hs hss' hs' hq.1 hq.2 ω hω))
      (fun lam hlam ↦ by
        have heq : Qp 1 ∩ {ω | lam < Real.log (v_p ω)} =
            Qp 1 ∩ {ω | lam < Real.log (c₂ * (w ω.1 ω.2)⁻¹)} := by
          ext ω; simp only [mem_inter_iff]
          exact and_congr_right fun hω ↦ by
            change lam < Real.log (v_p ω) ↔ lam < Real.log (c₂ * (w ω.1 ω.2)⁻¹)
            rw [hvp_eq ω hω]
        rw [heq]; exact htail_p lam hlam)
  intro z₁ hz₁ z₂ hz₂
  have hz₁_1 : z₁ ∈ Qm 1 := harnackCylinderMinus_mono gp β α x₀ hR (by norm_num) hz₁
  have hz₂_1 : z₂ ∈ Qp 1 := harnackCylinderPlus_mono gp β α x₀ hR (by norm_num) hz₂
  have h1 : c₁ * w z₁.1 z₁.2 ≤ C_BG1 := by rw [← hvm_eq z₁ hz₁_1]; exact hsup_m z₁ hz₁
  have h2 : c₂ * (w z₂.1 z₂.2)⁻¹ ≤ C_BG2 := by rw [← hvp_eq z₂ hz₂_1]; exact hsup_p z₂ hz₂
  have hw₁_pos : 0 < w z₁.1 z₁.2 := hw_pos z₁.1 z₁.2 (hQm1_sub_U hz₁_1).1
  have hw₂_pos : 0 < w z₂.1 z₂.2 := hw_pos z₂.1 z₂.2 (hQp1_sub_U hz₂_1).1
  have hprod : (c₁ * w z₁.1 z₁.2) * (c₂ * (w z₂.1 z₂.2)⁻¹) ≤ C_BG1 * C_BG2 :=
    mul_le_mul h1 h2 (mul_nonneg hc₂_pos.le (inv_nonneg.mpr hw₂_pos.le))
      (le_trans zero_le_one hC_BG1)
  have hc_prod : c₁ * c₂ * Real.exp (2 * S₀) = 1 := by
    dsimp only [c₁, c₂]
    rw [← Real.exp_add, ← Real.exp_add,
      show c_star - S₀ + -(c_star + S₀) + 2 * S₀ = 0 by ring, Real.exp_zero]
  have hmul := mul_le_mul_of_nonneg_left hprod
    (mul_pos (Real.exp_pos (2 * S₀)) hw₂_pos).le
  have hlhs : Real.exp (2 * S₀) * w z₂.1 z₂.2 *
      (c₁ * w z₁.1 z₁.2 * (c₂ * (w z₂.1 z₂.2)⁻¹)) = w z₁.1 z₁.2 := by
    calc Real.exp (2 * S₀) * w z₂.1 z₂.2 * (c₁ * w z₁.1 z₁.2 * (c₂ * (w z₂.1 z₂.2)⁻¹))
        = (c₁ * c₂ * Real.exp (2 * S₀)) * (w z₂.1 z₂.2 * (w z₂.1 z₂.2)⁻¹) * w z₁.1 z₁.2 := by ring
      _ = 1 * 1 * w z₁.1 z₁.2 := by rw [hc_prod, mul_inv_cancel₀ hw₂_pos.ne']
      _ = w z₁.1 z₁.2 := by ring
  have hrhs : Real.exp (2 * S₀) * w z₂.1 z₂.2 * (C_BG1 * C_BG2) = C_H * w z₂.1 z₂.2 := by
    dsimp only [C_H]; ring
  linarith

/-- **Scale-adapted ball parabolic Harnack inequality** (core theorem under standard Lean axioms
proving
`ProbabilityTheory.chenKumagai_ball_parabolicHarnack`). -/
theorem chenKumagai_ball_parabolicHarnack_aux {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψ κ p pD) :
    ∀ {δ θ₁ θ₂ θ₃ θ₄ : ℝ}, 0 < δ → δ < 1 → 0 < θ₁ → θ₁ ≤ θ₂ → θ₂ < θ₃ → θ₃ ≤ θ₄ →
      ∃ C_H ≥ 1, ∀ (x₀ : EuclideanSpace ℝ (Fin d)) {R : ℝ}, 0 < R →
        ∀ {D : Set (EuclideanSpace ℝ (Fin d))}, IsOpen D → Metric.ball x₀ R ⊆ D →
          ∀ {s₀ : ℝ}, 0 ≤ s₀ → ∀ x_star ∈ D,
            SatisfiesParabolicHarnack
              (Icc (θ₁ * stableLikeScale β α R) (θ₂ * stableLikeScale β α R) ×ˢ
                Metric.ball x₀ (δ * R))
              (Icc (θ₃ * stableLikeScale β α R) (θ₄ * stableLikeScale β α R) ×ˢ
                Metric.ball x₀ (δ * R))
              C_H (fun t y ↦ pD D (s₀ + t) x_star y) := by
  intro δ θ₁ θ₂ θ₃ θ₄ hδ₀ hδ₁ hθ₁ hθ₁₂ hθ₂₃ hθ₃₄
  let gp : HarnackParams := ⟨δ, θ₁, θ₂, θ₃, θ₄, hδ₀, hδ₁, hθ₁, hθ₁₂, hθ₂₃, hθ₃₄⟩
  obtain ⟨C_H, hC_H, hH_eps⟩ := steklov_ball_parabolicHarnack_eps hsys gp
  refine ⟨C_H, hC_H, fun x₀ {R} hR {D} hD hball {s₀} hs₀ x_star hx_star z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hC_H_pos : 0 < C_H := zero_lt_one.trans_le hC_H
  have hτ_pos : 0 < stableLikeScale β α R := stableLikeScale_pos β α hR
  have hz₁_m : z₁ ∈ harnackCylinderMinus gp β α x₀ R (1 / 2) :=
    targetMinus_subset_harnackCylinderMinus_half gp β α x₀ hR hz₁
  have hz₂_p : z₂ ∈ harnackCylinderPlus gp β α x₀ R (1 / 2) :=
    targetPlus_subset_harnackCylinderPlus_half gp β α x₀ hR hz₂
  have hH_h : ∀ h : ℝ, 0 < h →
      steklovHeatKernel pD D s₀ x_star h z₁.1 z₁.2 ≤
        C_H * steklovHeatKernel pD D s₀ x_star h z₂.1 z₂.2 := fun h hh ↦ by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    have hε_pos : 0 < η / C_H := div_pos hη hC_H_pos
    have h1 := hH_eps hD hR hball hs₀ hh hε_pos hx_star z₁ hz₁_m z₂ hz₂_p
    dsimp only at h1
    have hcancel : C_H * (η / C_H) = η := mul_div_cancel₀ η hC_H_pos.ne'
    linarith
  have hz₁_t : 0 < z₁.1 := (mul_pos hθ₁ hτ_pos).trans_le hz₁.1.1
  have hz₂_t : 0 < z₂.1 := (mul_pos (by linarith : 0 < θ₃) hτ_pos).trans_le hz₂.1.1
  have hδR_le : δ * R ≤ R := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hδ₁.le hR.le
  have hz₁_D : z₁.2 ∈ D := hball (Metric.ball_subset_ball hδR_le hz₁.2)
  have hz₂_D : z₂.2 ∈ D := hball (Metric.ball_subset_ball hδR_le hz₂.2)
  have ht₁ := tendsto_steklovHeatKernel hsys hD hs₀ hz₁_t hx_star hz₁_D
  have ht₂ := (tendsto_steklovHeatKernel hsys hD hs₀ hz₂_t hx_star hz₂_D).const_mul C_H
  exact le_of_tendsto_of_tendsto ht₁ ht₂ (eventually_nhdsWithin_of_forall hH_h)

end JumpParabolicHarnack

end ProbabilityTheory
