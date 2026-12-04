module

public import PaperLib.Probability.JumpDirichletHeatKernel.EllipticDeGiorgi
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elliptic Logarithmic Density Lemma

Establishes the (under standard Lean axioms) scale-invariant elliptic logarithmic Poincaré estimate
(`elliptic_log_poincare_bound`), logarithmic density drop (`elliptic_log_density_drop`), and
dyadic nested-ball tail decomposition (`tail_integral_nested_decomp`) for bounded elliptic weak
solutions `IsEllipticWeakSol hadm D u_fn g_fn M_u M_g`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace ProbabilityTheory

section EllipticLogDensity

variable {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψ : ℝ → ℝ}
variable {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}

private lemma abs_min_sub_min_le_abs (a b c : ℝ) : |min a c - min b c| ≤ |a - b| := by
  rcases le_total a c with hac | hca <;> rcases le_total b c with hbc | hcb
  · simp [min_eq_left hac, min_eq_left hbc]
  · rw [min_eq_left hac, min_eq_right hcb]
    rw [abs_of_nonpos (sub_nonpos.mpr hac), abs_of_nonpos (by linarith)]
    linarith
  · rw [min_eq_right hca, min_eq_left hbc]
    rw [abs_of_nonneg (sub_nonneg.mpr hbc), abs_of_nonneg (by linarith)]
    linarith
  · simp [min_eq_right hca, min_eq_right hcb]

/-- Scale-invariant weighted logarithmic Poincaré estimate on $B(x_0, 4 r_0)$ for nonnegative
weak supersolutions shifted by $\varepsilon_0$. -/
theorem elliptic_log_poincare_bound (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail C_cut C_P : ℝ} (hC_tail : 0 < C_tail) (hC_cut : 0 < C_cut) (hC_P : 0 < C_P)
    (htail : ∀ x {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
      ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
        C_tail / stableLikeScale β α r)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    (hP : ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, Measurable v →
      (∃ M_v, ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) →
        let B := Metric.ball y₀ r
        let φ := tentCutoff y₀ r
        let M_φ := ∫ x in B, φ x ^ 2
        let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
        let vbar : ℝ := ∫ x in B, ρ x * v x
        ENNReal.ofReal (∫ x in B, ρ x * (v x - vbar) ^ 2) ≤
          ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
            ∫⁻ z in B ×ˢ B,
              ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
                stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume))
    {D : Set (EuclideanSpace ℝ (Fin d))} {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
    {M_u M_g : ℝ} (hsol : IsEllipticWeakSol hadm D u_fn g_fn M_u M_g)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ R_k s c H ε₀ T_neg : ℝ}
    (hs : s = 1 ∨ s = -1) (hr₀ : 0 < r₀) (hRk : 8 * r₀ ≤ R_k)
    (hball_D : Metric.ball x₀ (4 * r₀) ⊆ D) (hH : 0 < H) (hε₀ : 0 < ε₀)
    (hT_neg : 0 ≤ T_neg)
    (hTMg : stableLikeScale β α (4 * r₀) * (T_neg + M_g) ≤ ε₀)
    (hw_nn : ∀ᵐ x ∂volume, x ∈ Metric.ball x₀ R_k → 0 ≤ s * u_fn x + c)
    (hTail_neg : ∀ x ∈ Metric.ball x₀ (4 * r₀),
      ∫ y in (Metric.ball x₀ R_k)ᶜ,
        max (-(s * u_fn y + c)) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_neg) :
    let B_cut := Metric.ball x₀ (4 * r₀)
    let φ := tentCutoff x₀ (4 * r₀)
    let M_φ := ∫ x in B_cut, φ x ^ 2
    let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
    let w_bar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (s * u_fn x + c + ε₀) ε₀
    let v : EuclideanSpace ℝ (Fin d) → ℝ :=
      fun x ↦ min (Real.log (w_bar x)) (Real.log (H + ε₀))
    let vbar : ℝ := ∫ x in B_cut, ρ x * v x
    ∫ x in B_cut, ρ x * (v x - vbar) ^ 2 ≤
      C_P * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
        tentCutoffMass d) * 16 * (32 * C_cut + 2 * C_tail + 2) := by
  intro B_cut φ M_φ ρ w_bar v vbar
  have hr4 : 0 < 4 * r₀ := by positivity
  have hr2 : 0 < 2 * r₀ := by positivity
  have hcRk : 4 * r₀ < R_k := by linarith
  have hlog := elliptic_log_caccioppoli hadm hC_tail hC_cut htail hcut_e hsol hs hr2
    (by linarith : 2 * r₀ < 4 * r₀) hcRk hball_D hε₀ hT_neg hw_nn hTail_neg
  have hlog_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2)
      (Metric.ball x₀ (2 * r₀) ×ˢ Metric.ball x₀ (2 * r₀)) (volume.prod volume) := hlog.1
  have hw_m : Measurable w_bar :=
    (((measurable_const.mul hsol.u_dom.1).add measurable_const).add
      measurable_const).max measurable_const
  have hv_m : Measurable v := hw_m.log.min measurable_const
  have hM_v_bd : ∃ M_v, ∀ x ∈ B_cut, |v x| ≤ M_v := by
    let M_top : ℝ := max (M_u + |c| + 2 * ε₀) (H + ε₀)
    have hε_le_top : ε₀ ≤ M_top := by
      have : 0 ≤ M_u + |c| := add_nonneg hsol.M_u_nonneg (abs_nonneg _)
      exact le_trans (by linarith) (le_max_left _ _)
    refine ⟨max |Real.log ε₀| |Real.log M_top|, fun x _ ↦ ?_⟩
    have hw_lo : ε₀ ≤ w_bar x := le_max_right _ _
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hw_hi : w_bar x ≤ M_top := by
      refine le_trans (max_le ?_ (by linarith [hsol.M_u_nonneg, abs_nonneg c]))
        (le_max_left _ _)
      calc s * u_fn x + c + ε₀ ≤ |s * u_fn x| + |c| + ε₀ := by
            linarith [le_abs_self (s * u_fn x), le_abs_self c]
        _ = |u_fn x| + |c| + ε₀ := by rw [abs_mul, hs_abs, one_mul]
        _ ≤ M_u + |c| + 2 * ε₀ := by linarith [hsol.u_bound x]
    have hv_lo : Real.log ε₀ ≤ v x :=
      le_min (Real.log_le_log hε₀ hw_lo) (Real.log_le_log hε₀ (by linarith))
    have hv_hi : v x ≤ Real.log M_top :=
      (min_le_right _ _).trans (Real.log_le_log (add_pos hH hε₀) (le_max_right _ _))
    have hle1 : -max |Real.log ε₀| |Real.log M_top| ≤ v x := by
      have h1 : -Real.log ε₀ ≤ |Real.log ε₀| := neg_le_abs _
      have h2 : |Real.log ε₀| ≤ max |Real.log ε₀| |Real.log M_top| := le_max_left _ _
      linarith
    have hle2 : v x ≤ max |Real.log ε₀| |Real.log M_top| :=
      hv_hi.trans ((le_abs_self _).trans (le_max_right _ _))
    exact abs_le.mpr ⟨hle1, hle2⟩
  have hpoin := hP (4 * r₀) hr4 x₀ v hv_m hM_v_bd
  have hMφ_eq : M_φ = tentCutoffMass d * (4 * r₀) ^ d :=
    integral_tentCutoff_sq_ball x₀ hr4
  have hMφ_pos : 0 < M_φ := by
    rw [hMφ_eq]; exact mul_pos (tentCutoffMass_pos d) (pow_pos hr4 d)
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hsupp_min : ∀ z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      z ∉ Metric.ball x₀ (2 * r₀) ×ˢ Metric.ball x₀ (2 * r₀) →
      min (φ z.1) (φ z.2) = 0 := fun z hz ↦ by
    rw [Set.mem_prod, not_and_or] at hz
    rcases hz with hz1 | hz2
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz1
      have h0 : φ z.1 = 0 := tentCutoff_eq_zero_of_ge x₀ hr4 (by linarith)
      rw [h0, min_eq_left (tentCutoff_nonneg x₀ (4 * r₀) z.2)]
    · rw [Metric.mem_ball, dist_eq_norm, not_lt] at hz2
      have h0 : φ z.2 = 0 := tentCutoff_eq_zero_of_ge x₀ hr4 (by linarith)
      rw [h0, min_eq_right (tentCutoff_nonneg x₀ (4 * r₀) z.1)]
  have hmin_le1 : ∀ x y, min (φ x) (φ y) ^ 2 ≤ 1 := fun x y ↦ by
    have h0 : 0 ≤ min (φ x) (φ y) :=
      le_min (tentCutoff_nonneg x₀ (4 * r₀) x) (tentCutoff_nonneg x₀ (4 * r₀) y)
    have h1 : min (φ x) (φ y) ≤ 1 := (min_le_left _ _).trans (tentCutoff_le_one x₀ hr4 x)
    nlinarith
  have hv_diff_sq : ∀ x y, (v x - v y) ^ 2 ≤ (Real.log (w_bar x) - Real.log (w_bar y)) ^ 2 :=
    fun x y ↦ by
      rw [← sq_abs (v x - v y), ← sq_abs (Real.log (w_bar x) - Real.log (w_bar y))]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_min_sub_min_le_abs _ _ _) 2
  have hlint_le :
      ∫⁻ z in B_cut ×ˢ B_cut,
          ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) ≤
        ENNReal.ofReal (∫ q in Metric.ball x₀ (2 * r₀) ×ˢ Metric.ball x₀ (2 * r₀),
          (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) := by
    let Bin : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (2 * r₀)
    have hBin_meas : MeasurableSet (Bin ×ˢ Bin) :=
      Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
    have hBcut_meas : MeasurableSet (B_cut ×ˢ B_cut) :=
      Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
    have hsub : Bin ×ˢ Bin ⊆ B_cut ×ˢ B_cut :=
      Set.prod_mono (Metric.ball_subset_ball (by linarith)) (Metric.ball_subset_ball (by linarith))
    calc ∫⁻ z in B_cut ×ˢ B_cut,
          ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume)
        = ∫⁻ z in Bin ×ˢ Bin,
          ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
            stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume) := by
          rw [← lintegral_indicator hBcut_meas, ← lintegral_indicator hBin_meas]
          refine lintegral_congr fun z ↦ ?_
          by_cases hzm : z ∈ Bin ×ˢ Bin
          · rw [Set.indicator_of_mem hzm, Set.indicator_of_mem (hsub hzm)]
          · rw [Set.indicator_of_notMem hzm]
            by_cases hzB : z ∈ B_cut ×ˢ B_cut
            · rw [Set.indicator_of_mem hzB, hsupp_min z hzm, zero_pow two_ne_zero, zero_mul,
                zero_mul, ENNReal.ofReal_zero]
            · rw [Set.indicator_of_notMem hzB]
      _ ≤ ∫⁻ q in Bin ×ˢ Bin,
          ENNReal.ofReal ((Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2) ∂(volume.prod volume) := by
          refine lintegral_mono fun q ↦ ENNReal.ofReal_le_ofReal ?_
          refine mul_le_mul_of_nonneg_right ?_ (hJ_nn q.1 q.2)
          calc min (φ q.1) (φ q.2) ^ 2 * (v q.1 - v q.2) ^ 2
              ≤ 1 * (v q.1 - v q.2) ^ 2 := mul_le_mul_of_nonneg_right (hmin_le1 q.1 q.2)
                (sq_nonneg _)
            _ = (v q.1 - v q.2) ^ 2 := one_mul _
            _ ≤ (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 := hv_diff_sq q.1 q.2
      _ = ENNReal.ofReal (∫ q in Bin ×ˢ Bin,
          (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) :=
          (ofReal_integral_eq_lintegral_ofReal hlog_int
            (ae_of_all _ fun q ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2))).symm
  have hI_nonneg : 0 ≤ ∫ q in Metric.ball x₀ (2 * r₀) ×ˢ Metric.ball x₀ (2 * r₀),
      (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
    setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
      fun q _ ↦ mul_nonneg (sq_nonneg _) (hJ_nn q.1 q.2)
  have hΦ4 : 0 < stableLikeScale β α (4 * r₀) := stableLikeScale_pos β α hr4
  have hcoef_nn : 0 ≤ C_P * stableLikeScale β α (4 * r₀) / M_φ := by positivity
  have hofReal_le : ENNReal.ofReal (∫ x in B_cut, ρ x * (v x - vbar) ^ 2) ≤
      ENNReal.ofReal ((C_P * stableLikeScale β α (4 * r₀) / M_φ) *
        ∫ q in Metric.ball x₀ (2 * r₀) ×ˢ Metric.ball x₀ (2 * r₀),
          (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume)) := by
    rw [ENNReal.ofReal_mul hcoef_nn]
    exact hpoin.trans (mul_le_mul_of_nonneg_left hlint_le zero_le)
  have hpoin_real : ∫ x in B_cut, ρ x * (v x - vbar) ^ 2 ≤
      (C_P * stableLikeScale β α (4 * r₀) / M_φ) *
        ∫ q in Metric.ball x₀ (2 * r₀) ×ˢ Metric.ball x₀ (2 * r₀),
          (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
            stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hcoef_nn hI_nonneg)).mp hofReal_le
  have hlog_bd : ∫ q in Metric.ball x₀ (2 * r₀) ×ˢ Metric.ball x₀ (2 * r₀),
      (Real.log (w_bar q.1) - Real.log (w_bar q.2)) ^ 2 *
        stableLikeJumpKernel β α ψ κ q.1 q.2 ∂(volume.prod volume) ≤
      16 * (8 * C_cut / stableLikeScale β α (4 * r₀ - 2 * r₀) +
        2 * C_tail / stableLikeScale β α (R_k - 4 * r₀) +
        2 * (T_neg + M_g) / ε₀) * volume.real B_cut := by
    linarith [hlog.2]
  have hΦ2_pos : 0 < stableLikeScale β α (2 * r₀) := stableLikeScale_pos β α hr2
  have hΦ_double : stableLikeScale β α (4 * r₀) ≤ 4 * stableLikeScale β α (2 * r₀) := by
    have hmul := jphScale_mul_le β hadm.alpha_pos hadm.alpha_lt_two (c := 2) (r := 2 * r₀)
      (by norm_num) hr2
    have h4 : (2 : ℝ) * (2 * r₀) = 4 * r₀ := by ring
    have hmax : max ((2 : ℝ) ^ α) ((2 : ℝ) ^ (2 : ℝ)) ≤ 4 := max_le
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hadm.alpha_lt_two.le).trans_eq
        (by norm_num))
      (by norm_num)
    rw [h4] at hmul
    exact hmul.trans (mul_le_mul_of_nonneg_right hmax hΦ2_pos.le)
  have hΦRk_le : stableLikeScale β α (4 * r₀) ≤ stableLikeScale β α (R_k - 4 * r₀) :=
    stableLikeScale_le_of_le β hadm.alpha_pos hadm.alpha_lt_two hr4 (by linarith)
  have hΦRk_pos : 0 < stableLikeScale β α (R_k - 4 * r₀) :=
    stableLikeScale_pos β α (by linarith)
  have h1 :
      stableLikeScale β α (4 * r₀) / stableLikeScale β α (4 * r₀ - 2 * r₀) ≤ 4 := by
    have heq : 4 * r₀ - 2 * r₀ = 2 * r₀ := by ring
    rw [heq, div_le_iff₀ hΦ2_pos]
    exact hΦ_double
  have h2 : stableLikeScale β α (4 * r₀) / stableLikeScale β α (R_k - 4 * r₀) ≤ 1 :=
    (div_le_one hΦRk_pos).mpr hΦRk_le
  have h3 : stableLikeScale β α (4 * r₀) * ((T_neg + M_g) / ε₀) ≤ 1 := by
    calc stableLikeScale β α (4 * r₀) * ((T_neg + M_g) / ε₀)
        = (stableLikeScale β α (4 * r₀) * (T_neg + M_g)) / ε₀ := by ring
      _ ≤ ε₀ / ε₀ := div_le_div_of_nonneg_right hTMg hε₀.le
      _ = 1 := div_self hε₀.ne'
  have hBcut_vol : volume.real B_cut = (4 * r₀) ^ d *
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    volume_real_ball_eq d x₀ hr4
  have hvol_ratio : volume.real B_cut / M_φ =
      volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) / tentCutoffMass d := by
    rw [hBcut_vol, hMφ_eq]
    have hpow_ne : (4 * r₀) ^ d ≠ 0 := (pow_pos hr4 d).ne'
    have hmass_ne : tentCutoffMass d ≠ 0 := (tentCutoffMass_pos d).ne'
    field_simp [hpow_ne, hmass_ne]
  have h_rearrange :
      (C_P * stableLikeScale β α (4 * r₀) / M_φ) *
        (16 * (8 * C_cut / stableLikeScale β α (4 * r₀ - 2 * r₀) +
          2 * C_tail / stableLikeScale β α (R_k - 4 * r₀) +
          2 * (T_neg + M_g) / ε₀) * volume.real B_cut) =
      C_P * (volume.real B_cut / M_φ) * 16 *
        (8 * C_cut *
            (stableLikeScale β α (4 * r₀) / stableLikeScale β α (4 * r₀ - 2 * r₀)) +
          2 * C_tail *
            (stableLikeScale β α (4 * r₀) / stableLikeScale β α (R_k - 4 * r₀)) +
          2 * (stableLikeScale β α (4 * r₀) * ((T_neg + M_g) / ε₀))) := by ring
  calc ∫ x in B_cut, ρ x * (v x - vbar) ^ 2
      ≤ (C_P * stableLikeScale β α (4 * r₀) / M_φ) *
          (16 * (8 * C_cut / stableLikeScale β α (4 * r₀ - 2 * r₀) +
            2 * C_tail / stableLikeScale β α (R_k - 4 * r₀) +
            2 * (T_neg + M_g) / ε₀) * volume.real B_cut) :=
        hpoin_real.trans (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
    _ = C_P * (volume.real B_cut / M_φ) * 16 *
          (8 * C_cut *
              (stableLikeScale β α (4 * r₀) / stableLikeScale β α (4 * r₀ - 2 * r₀)) +
            2 * C_tail *
              (stableLikeScale β α (4 * r₀) / stableLikeScale β α (R_k - 4 * r₀)) +
            2 * (stableLikeScale β α (4 * r₀) * ((T_neg + M_g) / ε₀))) := h_rearrange
    _ ≤ C_P * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
            tentCutoffMass d) * 16 * (8 * C_cut * 4 + 2 * C_tail * 1 + 2 * 1) := by
        rw [hvol_ratio]
        refine mul_le_mul_of_nonneg_left (add_le_add (add_le_add
          (mul_le_mul_of_nonneg_left h1 (by positivity))
          (mul_le_mul_of_nonneg_left h2 (by positivity)))
          (mul_le_mul_of_nonneg_left h3 (by positivity))) ?_
        have := volume_real_unitBall_pos d
        have := tentCutoffMass_pos d
        positivity
    _ = C_P * (volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
            tentCutoffMass d) * 16 * (32 * C_cut + 2 * C_tail + 2) := by ring

/-- **Scale-invariant elliptic logarithmic density drop**: if $s u + c \ge H$ on at least half
of $B(x_0, r_0)$ and $s u + c \ge 0$ a.e. on $B(x_0, R_k)$ ($R_k \ge 8 r_0$), then the sublevel
set $\{x \in B(x_0, r_0) : s u(x) + c \le \theta_\varepsilon H\}$ has measure at most
$\delta_{\mathrm{bad}} |B(x_0, r_0)|$. -/
theorem elliptic_log_density_drop (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail C_cut C_P δ_bad : ℝ} (hC_tail : 0 < C_tail) (hC_cut : 0 < C_cut) (hC_P : 0 < C_P)
    (hδ_bad : 0 < δ_bad)
    (htail : ∀ x {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
      ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
        C_tail / stableLikeScale β α r)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ x {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y) volume ∧
        ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψ κ x y ≤
          C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    (hP : ∀ r > 0, ∀ y₀ : EuclideanSpace ℝ (Fin d),
      ∀ v : EuclideanSpace ℝ (Fin d) → ℝ, Measurable v →
      (∃ M_v, ∀ x ∈ Metric.ball y₀ r, |v x| ≤ M_v) →
        let B := Metric.ball y₀ r
        let φ := tentCutoff y₀ r
        let M_φ := ∫ x in B, φ x ^ 2
        let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
        let vbar : ℝ := ∫ x in B, ρ x * v x
        ENNReal.ofReal (∫ x in B, ρ x * (v x - vbar) ^ 2) ≤
          ENNReal.ofReal (C_P * stableLikeScale β α r / M_φ) *
            ∫⁻ z in B ×ˢ B,
              ENNReal.ofReal (min (φ z.1) (φ z.2) ^ 2 * (v z.1 - v z.2) ^ 2 *
                stableLikeJumpKernel β α ψ κ z.1 z.2) ∂(volume.prod volume)) :
    let ωd : ℝ := volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1)
    let C_log : ℝ := C_P * (ωd / tentCutoffMass d) * 16 * (32 * C_cut + 2 * C_tail + 2)
    let c_ρ : ℝ := ωd / (16 * (4 : ℝ) ^ d * tentCutoffMass d)
    let M_log : ℝ := Real.sqrt (2 * C_log / c_ρ) + Real.sqrt (C_log / (c_ρ * δ_bad))
    let θ_ε : ℝ := min (1 / 4) ((1 / 2) * Real.exp (-M_log))
    ∀ {D : Set (EuclideanSpace ℝ (Fin d))} {u_fn g_fn : EuclideanSpace ℝ (Fin d) → ℝ}
      {M_u M_g : ℝ}, IsEllipticWeakSol hadm D u_fn g_fn M_u M_g →
      ∀ {x₀ : EuclideanSpace ℝ (Fin d)} {r₀ R_k s c H T_neg : ℝ},
        (s = 1 ∨ s = -1) → 0 < r₀ → 8 * r₀ ≤ R_k →
        Metric.ball x₀ (4 * r₀) ⊆ D → 0 < H → 0 ≤ T_neg →
        stableLikeScale β α (4 * r₀) * (T_neg + M_g) ≤ θ_ε * H →
        (∀ᵐ x ∂volume, x ∈ Metric.ball x₀ R_k → 0 ≤ s * u_fn x + c) →
        (∀ x ∈ Metric.ball x₀ (4 * r₀),
          ∫ y in (Metric.ball x₀ R_k)ᶜ,
            max (-(s * u_fn y + c)) 0 * stableLikeJumpKernel β α ψ κ x y ≤ T_neg) →
        volume.real (Metric.ball x₀ r₀) / 2 ≤
          volume.real {x ∈ Metric.ball x₀ r₀ | H ≤ s * u_fn x + c} →
        volume.real {x ∈ Metric.ball x₀ r₀ | s * u_fn x + c ≤ θ_ε * H} ≤
          δ_bad * volume.real (Metric.ball x₀ r₀) := by
  intro ωd C_log c_ρ M_log θ_ε D u_fn g_fn M_u M_g hsol x₀ r₀ R_k s c H T_neg hs hr₀ hRk
    hball_D hH hT_neg hTMg hw_nn hTail_neg hE_half
  have hωd : 0 < ωd := volume_real_unitBall_pos d
  have hCφ : 0 < tentCutoffMass d := tentCutoffMass_pos d
  have hC_log : 0 < C_log := by dsimp only [C_log]; positivity
  have hc_ρ : 0 < c_ρ := by dsimp only [c_ρ]; positivity
  have hθε_pos : 0 < θ_ε := lt_min (by norm_num) (by positivity)
  let ε₀ : ℝ := θ_ε * H
  have hε₀ : 0 < ε₀ := mul_pos hθε_pos hH
  have hpoin := elliptic_log_poincare_bound hadm hC_tail hC_cut hC_P htail hcut_e hP hsol hs hr₀
    hRk hball_D hH hε₀ hT_neg hTMg hw_nn hTail_neg
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ r₀
  let B_cut : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball x₀ (4 * r₀)
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := tentCutoff x₀ (4 * r₀)
  let M_φ : ℝ := ∫ x in B_cut, φ x ^ 2
  let ρ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ φ x ^ 2 / M_φ
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ s * u_fn x + c
  let w_bar : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ max (w x + ε₀) ε₀
  let v : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x ↦ min (Real.log (w_bar x)) (Real.log (H + ε₀))
  let vbar : ℝ := ∫ x in B_cut, ρ x * v x
  have hr4 : 0 < 4 * r₀ := by positivity
  have hMφ_eq : M_φ = tentCutoffMass d * (4 * r₀) ^ d :=
    integral_tentCutoff_sq_ball x₀ hr4
  have hMφ_pos : 0 < M_φ := by
    rw [hMφ_eq]; exact mul_pos hCφ (pow_pos hr4 d)
  have hB0_vol : volume.real B₀ = r₀ ^ d * ωd := volume_real_ball_eq d x₀ hr₀
  have hB0_pos : 0 < volume.real B₀ := by rw [hB0_vol]; positivity
  have hB0_sub : B₀ ⊆ B_cut := Metric.ball_subset_ball (by linarith)
  have hBcut_fin : volume B_cut ≠ ⊤ := Metric.isBounded_ball.measure_lt_top.ne
  have hρ_nn : ∀ x, 0 ≤ ρ x := fun x ↦ div_nonneg (sq_nonneg _) hMφ_pos.le
  have hρ_lower : ∀ x ∈ B₀, c_ρ / volume.real B₀ ≤ ρ x := fun x hx ↦ by
    have hx38 : x ∈ Metric.ball x₀ (3 * (4 * r₀) / 8) :=
      Metric.ball_subset_ball (by linarith) hx
    have hq := tentCutoff_ge_quarter x₀ hr4 hx38
    have hsq : (1 / 16 : ℝ) ≤ φ x ^ 2 := by nlinarith
    have hden_eq : (16 * M_φ) = 16 * (4 : ℝ) ^ d * tentCutoffMass d * r₀ ^ d := by
      rw [hMφ_eq, mul_pow]; ring
    have hprod_eq : c_ρ / volume.real B₀ = 1 / (16 * M_φ) := by
      dsimp only [c_ρ]
      rw [hB0_vol, hden_eq]
      have hω_ne : ωd ≠ 0 := hωd.ne'
      have hr_ne : r₀ ^ d ≠ 0 := (pow_pos hr₀ d).ne'
      have hm_ne : tentCutoffMass d ≠ 0 := hCφ.ne'
      field_simp [hω_ne, hr_ne, hm_ne]
    rw [hprod_eq, div_eq_mul_inv]
    calc 1 * (16 * M_φ)⁻¹ = (1 / 16 : ℝ) / M_φ := by ring
      _ ≤ φ x ^ 2 / M_φ := div_le_div_of_nonneg_right hsq hMφ_pos.le
  have hw_m : Measurable w := (measurable_const.mul hsol.u_dom.1).add measurable_const
  have hwbar_m : Measurable w_bar := ((hw_m.add measurable_const).max measurable_const)
  have hv_m : Measurable v := hwbar_m.log.min measurable_const
  have hφ_meas : Measurable φ := (lipschitzWith_tentCutoff x₀ hr4).continuous.measurable
  have hρ_meas : Measurable ρ := (hφ_meas.pow_const 2).div_const M_φ
  have hρ_bd : ∀ x, ρ x ≤ 1 / M_φ := fun x ↦ by
    dsimp only [ρ]
    refine div_le_div_of_nonneg_right ?_ hMφ_pos.le
    have h0 := tentCutoff_nonneg x₀ (4 * r₀) x
    have h1 := tentCutoff_le_one x₀ hr4 x
    nlinarith
  have hρ_int : IntegrableOn ρ B_cut volume := by
    refine (integrableOn_const hBcut_fin (C := 1 / M_φ)).mono'
      hρ_meas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hρ_nn x)]
    exact hρ_bd x
  have hM_v : ∃ M_v, ∀ x, |v x| ≤ M_v := by
    let M_top : ℝ := max (M_u + |c| + 2 * ε₀) (H + ε₀)
    refine ⟨max |Real.log ε₀| |Real.log M_top|, fun x ↦ ?_⟩
    have hw_lo : ε₀ ≤ w_bar x := le_max_right _ _
    have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
    have hw_hi : w_bar x ≤ M_top := by
      refine le_trans (max_le ?_ (by linarith [hsol.M_u_nonneg, abs_nonneg c]))
        (le_max_left _ _)
      calc w x + ε₀ ≤ |s * u_fn x| + |c| + ε₀ := by
            dsimp only [w]; linarith [le_abs_self (s * u_fn x), le_abs_self c]
        _ = |u_fn x| + |c| + ε₀ := by rw [abs_mul, hs_abs, one_mul]
        _ ≤ M_u + |c| + 2 * ε₀ := by linarith [hsol.u_bound x]
    have hv_lo : Real.log ε₀ ≤ v x :=
      le_min (Real.log_le_log hε₀ hw_lo) (Real.log_le_log hε₀ (by linarith))
    have hv_hi : v x ≤ Real.log M_top :=
      (min_le_right _ _).trans (Real.log_le_log (add_pos hH hε₀) (le_max_right _ _))
    have hle1 : -max |Real.log ε₀| |Real.log M_top| ≤ v x := by
      have h1 : -Real.log ε₀ ≤ |Real.log ε₀| := neg_le_abs _
      have h2 : |Real.log ε₀| ≤ max |Real.log ε₀| |Real.log M_top| := le_max_left _ _
      linarith
    have hle2 : v x ≤ max |Real.log ε₀| |Real.log M_top| :=
      hv_hi.trans ((le_abs_self _).trans (le_max_right _ _))
    exact abs_le.mpr ⟨hle1, hle2⟩
  obtain ⟨M_v, hMv⟩ := hM_v
  have hint_sq_Bcut : IntegrableOn (fun x ↦ ρ x * (v x - vbar) ^ 2) B_cut volume := by
    refine (integrableOn_const hBcut_fin (C := (1 / M_φ) * (M_v + |vbar|) ^ 2)).mono'
      ((hρ_meas.mul ((hv_m.sub measurable_const).pow_const 2)).aestronglyMeasurable)
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (hρ_nn x) (sq_nonneg _))]
    have hdv : |v x - vbar| ≤ M_v + |vbar| :=
      (abs_sub _ _).trans (add_le_add (hMv x) le_rfl)
    have hdv2 : (v x - vbar) ^ 2 ≤ (M_v + |vbar|) ^ 2 := by
      rw [← sq_abs (v x - vbar)]; exact pow_le_pow_left₀ (abs_nonneg _) hdv 2
    exact mul_le_mul (hρ_bd x) hdv2 (sq_nonneg _) (by positivity)
  have hρ_int_one : ∫ x in B_cut, ρ x = 1 := by
    dsimp only [ρ]
    rw [integral_div, div_self hMφ_pos.ne']
  have hvbar_le : vbar ≤ Real.log (H + ε₀) := by
    have hint_ρv : IntegrableOn (fun x ↦ ρ x * v x) B_cut volume := by
      refine (integrableOn_const hBcut_fin (C := (1 / M_φ) * M_v)).mono'
        ((hρ_meas.mul hv_m).aestronglyMeasurable) (ae_of_all _ fun x ↦ ?_)
      rw [norm_mul, Real.norm_of_nonneg (hρ_nn x)]
      exact mul_le_mul (hρ_bd x) (hMv x) (abs_nonneg _) (by positivity)
    calc vbar = ∫ x in B_cut, ρ x * v x := rfl
      _ ≤ ∫ x in B_cut, ρ x * Real.log (H + ε₀) := by
          refine setIntegral_mono_on hint_ρv (hρ_int.mul_const _)
            Metric.isOpen_ball.measurableSet fun x _ ↦
            mul_le_mul_of_nonneg_left (min_le_right _ _) (hρ_nn x)
      _ = (∫ x in B_cut, ρ x) * Real.log (H + ε₀) := integral_mul_const _ _
      _ = Real.log (H + ε₀) := by rw [hρ_int_one, one_mul]
  let E_pos : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ B₀ | H ≤ w x}
  let E_bad : Set (EuclideanSpace ℝ (Fin d)) := {x ∈ B₀ | w x ≤ ε₀}
  have hEpos_meas : MeasurableSet E_pos :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le measurable_const hw_m)
  have hEbad_meas : MeasurableSet E_bad :=
    Metric.isOpen_ball.measurableSet.inter (measurableSet_le hw_m measurable_const)
  have hEpos_fin : volume E_pos ≠ ⊤ :=
    ((measure_mono (sep_subset B₀ _)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  have hEbad_fin : volume E_bad ≠ ⊤ :=
    ((measure_mono (sep_subset B₀ _)).trans_lt Metric.isBounded_ball.measure_lt_top).ne
  let L_gap : ℝ := Real.log (H + ε₀) - vbar
  have hLgap_nn : 0 ≤ L_gap := sub_nonneg.mpr hvbar_le
  have hLgap_sq : L_gap ^ 2 ≤ 2 * C_log / c_ρ := by
    have hEpos_sub : E_pos ⊆ B_cut := (sep_subset B₀ _).trans hB0_sub
    have hv_eq_log : ∀ x ∈ E_pos, v x = Real.log (H + ε₀) := fun x hx ↦ by
      have hwx : H + ε₀ ≤ w_bar x := by
        have h1 : H + ε₀ ≤ w x + ε₀ := by linarith [hx.2]
        exact h1.trans (le_max_left _ _)
      exact min_eq_right (Real.log_le_log (add_pos hH hε₀) hwx)
    have hlow : (c_ρ / volume.real B₀) * L_gap ^ 2 * volume.real E_pos ≤
        ∫ x in E_pos, ρ x * (v x - vbar) ^ 2 := by
      have hc : ∫ _ in E_pos, (c_ρ / volume.real B₀) * L_gap ^ 2 ≤
          ∫ x in E_pos, ρ x * (v x - vbar) ^ 2 := by
        refine setIntegral_mono_on (integrableOn_const hEpos_fin)
          (hint_sq_Bcut.mono_set hEpos_sub) hEpos_meas fun x hx ↦ ?_
        rw [hv_eq_log x hx]
        exact mul_le_mul_of_nonneg_right (hρ_lower x hx.1) (sq_nonneg _)
      rwa [setIntegral_const, smul_eq_mul, mul_comm (volume.real E_pos)] at hc
    have hup : ∫ x in E_pos, ρ x * (v x - vbar) ^ 2 ≤ C_log :=
      (setIntegral_mono_set hint_sq_Bcut (ae_of_all _ fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _))
        hEpos_sub.eventuallySubset).trans hpoin
    have hcomb : (c_ρ / 2) * L_gap ^ 2 ≤ C_log := by
      have hhalf_le : (c_ρ / 2) * L_gap ^ 2 ≤
          (c_ρ / volume.real B₀) * L_gap ^ 2 * volume.real E_pos := by
        calc (c_ρ / 2) * L_gap ^ 2
            = (c_ρ / volume.real B₀) * L_gap ^ 2 * (volume.real B₀ / 2) := by
              field_simp [hB0_pos.ne']
          _ ≤ (c_ρ / volume.real B₀) * L_gap ^ 2 * volume.real E_pos :=
              mul_le_mul_of_nonneg_left hE_half (by positivity)
      exact hhalf_le.trans (hlow.trans hup)
    rw [le_div_iff₀ hc_ρ]
    linarith
  have hLgap_bd : L_gap ≤ Real.sqrt (2 * C_log / c_ρ) := by
    rw [← Real.sqrt_sq hLgap_nn]
    exact Real.sqrt_le_sqrt hLgap_sq
  have hbad_gap : Real.sqrt (C_log / (c_ρ * δ_bad)) ≤ vbar - Real.log (2 * ε₀) := by
    have hexp_le : Real.exp M_log ≤ H / (2 * ε₀) := by
      have hle1 : θ_ε ≤ (1 / 2) * Real.exp (-M_log) := min_le_right _ _
      have h1 : 2 * ε₀ ≤ H * Real.exp (-M_log) := by
        dsimp only [ε₀]
        have := mul_le_mul_of_nonneg_right hle1 hH.le
        linarith
      have h2 : H * (Real.exp M_log)⁻¹ = H * Real.exp (-M_log) := by rw [Real.exp_neg]
      rw [← h2] at h1
      rw [le_div_iff₀ (by positivity)]
      calc Real.exp M_log * (2 * ε₀) ≤ Real.exp M_log * (H * (Real.exp M_log)⁻¹) :=
            mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
        _ = H := by field_simp [(Real.exp_pos M_log).ne']
    have hlog_ge : M_log ≤ Real.log (H / (2 * ε₀)) := by
      rw [← Real.log_exp M_log]
      exact Real.log_le_log (Real.exp_pos _) hexp_le
    have hlog_div : Real.log (H / (2 * ε₀)) ≤ Real.log (H + ε₀) - Real.log (2 * ε₀) := by
      rw [Real.log_div hH.ne' (by positivity)]
      linarith [Real.log_le_log hH (by linarith : H ≤ H + ε₀)]
    have hsqrt_le : Real.sqrt (C_log / (c_ρ * δ_bad)) =
        M_log - Real.sqrt (2 * C_log / c_ρ) := by
      dsimp only [M_log]; ring
    linarith
  have hbad_sq : C_log / (c_ρ * δ_bad) ≤ (vbar - Real.log (2 * ε₀)) ^ 2 := by
    have h1 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hbad_gap 2
    rwa [Real.sq_sqrt (by positivity)] at h1
  have hEbad_sub : E_bad ⊆ B_cut := (sep_subset B₀ _).trans hB0_sub
  have hv_le_bad : ∀ x ∈ E_bad, v x ≤ Real.log (2 * ε₀) := fun x hx ↦ by
    have hw_le : w_bar x ≤ 2 * ε₀ := max_le (by linarith [hx.2]) (by linarith)
    have hw_pos : 0 < w_bar x := lt_of_lt_of_le hε₀ (le_max_right _ _)
    exact (min_le_left _ _).trans (Real.log_le_log hw_pos hw_le)
  have hbad_int_lo :
      (c_ρ / volume.real B₀) * (C_log / (c_ρ * δ_bad)) * volume.real E_bad ≤
        ∫ x in E_bad, ρ x * (v x - vbar) ^ 2 := by
    have hc : ∫ _ in E_bad, (c_ρ / volume.real B₀) * (C_log / (c_ρ * δ_bad)) ≤
        ∫ x in E_bad, ρ x * (v x - vbar) ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const hEbad_fin)
        (hint_sq_Bcut.mono_set hEbad_sub) hEbad_meas fun x hx ↦ ?_
      have hgap_x : vbar - Real.log (2 * ε₀) ≤ vbar - v x := by linarith [hv_le_bad x hx]
      have hnn : 0 ≤ vbar - Real.log (2 * ε₀) := le_trans (Real.sqrt_nonneg _) hbad_gap
      have hsq_x : C_log / (c_ρ * δ_bad) ≤ (v x - vbar) ^ 2 := by
        have h1 := hbad_sq.trans (pow_le_pow_left₀ hnn hgap_x 2)
        rwa [show (vbar - v x) ^ 2 = (v x - vbar) ^ 2 by ring] at h1
      exact mul_le_mul (hρ_lower x hx.1) hsq_x (by positivity) (hρ_nn x)
    rwa [setIntegral_const, smul_eq_mul, mul_comm (volume.real E_bad)] at hc
  have hbad_int_up : ∫ x in E_bad, ρ x * (v x - vbar) ^ 2 ≤ C_log :=
    (setIntegral_mono_set hint_sq_Bcut (ae_of_all _ fun x ↦ mul_nonneg (hρ_nn x) (sq_nonneg _))
      hEbad_sub.eventuallySubset).trans hpoin
  have hcomb_bad : (C_log / (volume.real B₀ * δ_bad)) * volume.real E_bad ≤ C_log := by
    have heq : (c_ρ / volume.real B₀) * (C_log / (c_ρ * δ_bad)) =
        C_log / (volume.real B₀ * δ_bad) := by
      field_simp [hc_ρ.ne', hB0_pos.ne', hδ_bad.ne']
    rw [← heq]
    exact hbad_int_lo.trans hbad_int_up
  have hdiv_C : volume.real E_bad / (volume.real B₀ * δ_bad) ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hcomb_bad (inv_nonneg.mpr hC_log.le)
    have hL : (C_log / (volume.real B₀ * δ_bad)) * volume.real E_bad * C_log⁻¹ =
        volume.real E_bad / (volume.real B₀ * δ_bad) := by
      field_simp [hC_log.ne', hB0_pos.ne', hδ_bad.ne']
    have hR : C_log * C_log⁻¹ = 1 := mul_inv_cancel₀ hC_log.ne'
    linarith
  have hfin := (div_le_one (mul_pos hB0_pos hδ_bad)).mp hdiv_C
  linarith

/-- Nested-ball dyadic tail decomposition for `max (-(s * u + c)) 0` outside $B(x_0, R_n)$. -/
theorem tail_integral_nested_decomp (hadm : IsAdmissibleJumpKernel β α ψ κ)
    {C_tail : ℝ} (_hC_tail : 0 < C_tail)
    (htail : ∀ x {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψ κ x y) (Metric.ball x r)ᶜ volume ∧
      ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψ κ x y ≤
        C_tail / stableLikeScale β α r)
    {u_fn : EuclideanSpace ℝ (Fin d) → ℝ} {M_u : ℝ} (hu_m : Measurable u_fn)
    (hu_bd : ∀ x, |u_fn x| ≤ M_u)
    {x₀ : EuclideanSpace ℝ (Fin d)} {R₀ σ : ℝ} (hR₀ : 0 < R₀) (hσ : 32 ≤ σ)
    (m_seq M_seq : ℕ → ℝ) (hmM_univ : ∀ y, m_seq 0 ≤ u_fn y ∧ u_fn y ≤ M_seq 0)
    (hmono : ∀ j k, j ≤ k → m_seq j ≤ m_seq k ∧ M_seq k ≤ M_seq j)
    (hmM : ∀ j, ∀ᵐ y ∂volume,
      y ∈ Metric.ball x₀ (R₀ / σ ^ j) → m_seq j ≤ u_fn y ∧ u_fn y ≤ M_seq j)
    (n : ℕ) (s c : ℝ) (hc : (s = 1 ∧ c = -m_seq n) ∨ (s = -1 ∧ c = M_seq n))
    (hm_le_M : ∀ j, m_seq j ≤ M_seq j) :
    let R_rad : ℕ → ℝ := fun j ↦ R₀ / σ ^ j
    let ω_seq : ℕ → ℝ := fun j ↦ M_seq j - m_seq j
    let r₀ : ℝ := 2 * R_rad (n + 1)
    ∀ x ∈ Metric.ball x₀ (4 * r₀),
      ∫ y in (Metric.ball x₀ (R_rad n))ᶜ,
        max (-(s * u_fn y + c)) 0 * stableLikeJumpKernel β α ψ κ x y ≤
          ω_seq 0 * (C_tail / stableLikeScale β α (R_rad 0 / 2)) +
          ∑ j ∈ Finset.range n,
            ω_seq j * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2)) := by
  intro R_rad ω_seq r₀ x hx
  have hσ_pos : 0 < σ := by linarith
  have hσ_ge1 : 1 ≤ σ := by linarith
  have hR_pos : ∀ j, 0 < R_rad j := fun j ↦ div_pos hR₀ (pow_pos hσ_pos j)
  have hR_anti : ∀ j k, j ≤ k → R_rad k ≤ R_rad j := fun j k hjk ↦ by
    dsimp only [R_rad]
    exact div_le_div_of_nonneg_left hR₀.le (pow_pos hσ_pos j) (pow_le_pow_right₀ hσ_ge1 hjk)
  have h4r0_le : ∀ j ≤ n, 4 * r₀ ≤ R_rad j / 2 := fun j hj ↦ by
    have hRn : 4 * r₀ ≤ R_rad n / 2 := by
      have h1 : 4 * r₀ = (8 / σ) * R_rad n := by
        dsimp only [r₀, R_rad]
        rw [pow_succ]
        field_simp [hσ_pos.ne', (pow_pos hσ_pos n).ne']
        ring
      rw [h1]
      have h8σ : 8 / σ ≤ 1 / 2 := by rw [div_le_div_iff₀ hσ_pos (by norm_num)]; linarith
      nlinarith [hR_pos n]
    exact hRn.trans (by linarith [hR_anti j n hj])
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_meas := measurable_uncurry_stableLikeJumpKernel hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  let F : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun y ↦ max (-(s * u_fn y + c)) 0 * stableLikeJumpKernel β α ψ κ x y
  have hF_m : Measurable F :=
    (((((measurable_const.mul hu_m).add measurable_const).neg).max measurable_const).mul
      (hJ_meas.comp (measurable_const.prodMk measurable_id)))
  have hF_nn : ∀ y, 0 ≤ F y := fun y ↦ mul_nonneg (le_max_right _ _) (hJ_nn x y)
  have hs_1 : s = 1 ∨ s = -1 := by rcases hc with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
  have hF_bd : ∀ y, max (-(s * u_fn y + c)) 0 ≤ M_u + |c| := fun y ↦ by
    have hs_abs : |s| = 1 := by rcases hs_1 with rfl | rfl <;> simp
    have h1 : -(s * u_fn y + c) ≤ |u_fn y| + |c| := by
      calc -(s * u_fn y + c) ≤ |-(s * u_fn y + c)| := le_abs_self _
        _ = |s * u_fn y + c| := abs_neg _
        _ ≤ |s * u_fn y| + |c| := abs_add_le _ _
        _ = |u_fn y| + |c| := by rw [abs_mul, hs_abs, one_mul]
    have hMu_nn : 0 ≤ M_u := le_trans (abs_nonneg (u_fn x)) (hu_bd x)
    exact max_le (by linarith [hu_bd y]) (by positivity)
  have hcompl_sub : ∀ k ≤ n,
      (Metric.ball x₀ (R_rad k))ᶜ ⊆ (Metric.ball x (R_rad k / 2))ᶜ := fun k hk y hy ↦ by
    rw [mem_compl_iff, Metric.mem_ball, dist_eq_norm, not_lt] at hy ⊢
    have hx_dist : ‖x - x₀‖ < R_rad k / 2 := by
      have hx' : ‖x - x₀‖ < 4 * r₀ := by rwa [← dist_eq_norm, ← Metric.mem_ball]
      exact hx'.trans_le (h4r0_le k hk)
    have htri : ‖y - x₀‖ ≤ ‖y - x‖ + ‖x - x₀‖ := by
      have : y - x₀ = (y - x) + (x - x₀) := by abel
      rw [this]; exact norm_add_le _ _
    linarith
  have hF_int : ∀ k ≤ n,
      IntegrableOn F (Metric.ball x₀ (R_rad k))ᶜ volume := fun k hk ↦ by
    have hJk := (htail x (half_pos (hR_pos k))).1.mono_set (hcompl_sub k hk)
    refine (hJk.const_mul (M_u + |c|)).mono' hF_m.aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hF_nn y)]
    exact mul_le_mul_of_nonneg_right (hF_bd y) (hJ_nn x y)
  have hpt_bd : ∀ j ≤ n, ∀ y, m_seq j ≤ u_fn y → u_fn y ≤ M_seq j →
      max (-(s * u_fn y + c)) 0 ≤ ω_seq j := fun j hj y hlo hhi ↦ by
    have hmon := hmono j n hj
    have hmn := hm_le_M n
    have hω_nn : 0 ≤ ω_seq j := sub_nonneg.mpr (hm_le_M j)
    refine max_le ?_ hω_nn
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · dsimp only [ω_seq]; linarith [hmon.2]
    · dsimp only [ω_seq]; linarith [hmon.1]
  have hpiece0 : ∫ y in (Metric.ball x₀ (R_rad 0))ᶜ, F y ≤
      ω_seq 0 * (C_tail / stableLikeScale β α (R_rad 0 / 2)) := by
    have hsub0 := hcompl_sub 0 (Nat.zero_le n)
    have hJ0 := (htail x (half_pos (hR_pos 0))).1
    have hJ0_ub := (htail x (half_pos (hR_pos 0))).2
    calc ∫ y in (Metric.ball x₀ (R_rad 0))ᶜ, F y
        ≤ ∫ y in (Metric.ball x₀ (R_rad 0))ᶜ,
            ω_seq 0 * stableLikeJumpKernel β α ψ κ x y := by
          refine setIntegral_mono_on (hF_int 0 (Nat.zero_le n))
            ((hJ0.mono_set hsub0).const_mul (ω_seq 0))
            Metric.isOpen_ball.measurableSet.compl fun y _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (hpt_bd 0 (Nat.zero_le n) y (hmM_univ y).1 (hmM_univ y).2) (hJ_nn x y)
      _ = ω_seq 0 * ∫ y in (Metric.ball x₀ (R_rad 0))ᶜ,
            stableLikeJumpKernel β α ψ κ x y := integral_const_mul _ _
      _ ≤ ω_seq 0 * ∫ y in (Metric.ball x (R_rad 0 / 2))ᶜ,
            stableLikeJumpKernel β α ψ κ x y :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hJ0
            (ae_of_all _ fun y ↦ hJ_nn x y) hsub0.eventuallySubset) (sub_nonneg.mpr (hm_le_M 0))
      _ ≤ ω_seq 0 * (C_tail / stableLikeScale β α (R_rad 0 / 2)) :=
          mul_le_mul_of_nonneg_left hJ0_ub (sub_nonneg.mpr (hm_le_M 0))
  have hind : ∀ k ≤ n,
      ∫ y in (Metric.ball x₀ (R_rad k))ᶜ, F y ≤
        ω_seq 0 * (C_tail / stableLikeScale β α (R_rad 0 / 2)) +
        ∑ j ∈ Finset.range k,
          ω_seq j * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2)) := by
    intro k
    induction k with
    | zero => intro _; simpa only [Finset.range_zero, Finset.sum_empty, add_zero] using hpiece0
    | succ k ih =>
      intro hk
      have hk_le : k ≤ n := Nat.le_of_succ_le hk
      let Tk : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball x₀ (R_rad k))ᶜ
      let Tsucc : Set (EuclideanSpace ℝ (Fin d)) := (Metric.ball x₀ (R_rad (k + 1)))ᶜ
      let Sk : Set (EuclideanSpace ℝ (Fin d)) :=
        Metric.ball x₀ (R_rad k) \ Metric.ball x₀ (R_rad (k + 1))
      have hTsucc_eq : Tsucc = Tk ∪ Sk := by
        ext y
        simp only [Tsucc, Tk, Sk, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff, Metric.mem_ball]
        by_cases h1 : dist y x₀ < R_rad k <;> by_cases h2 : dist y x₀ < R_rad (k + 1)
        · simp [h1, h2]
        · simp [h1, h2]
        · exact absurd (lt_of_lt_of_le h2 (hR_anti k (k + 1) (Nat.le_succ k))) h1
        · simp [h1, h2]
      have hSk_meas : MeasurableSet Sk :=
        Metric.isOpen_ball.measurableSet.diff Metric.isOpen_ball.measurableSet
      have hSk_sub : Sk ⊆ Tsucc := fun y hy ↦ by
        simp only [Sk, Tsucc, Set.mem_sdiff, Set.mem_compl_iff] at hy ⊢; exact hy.2
      have hSk_sub_x : Sk ⊆ (Metric.ball x (R_rad (k + 1) / 2))ᶜ :=
        hSk_sub.trans (hcompl_sub (k + 1) hk)
      have hF_int_succ : IntegrableOn F Tsucc volume := hF_int (k + 1) hk
      have hsplit : ∫ y in Tsucc, F y ≤ (∫ y in Tk, F y) + ∫ y in Sk, F y := by
        have hdisj : Disjoint Tk (Sk \ Tk) := disjoint_sdiff_self_right
        have hun : Tsucc = Tk ∪ (Sk \ Tk) := by
          rw [hTsucc_eq, union_sdiff_self]
        rw [hun, setIntegral_union hdisj (hSk_meas.diff Metric.isOpen_ball.measurableSet.compl)
          (hF_int k hk_le) (hF_int_succ.mono_set (sdiff_subset.trans hSk_sub))]
        have hSk_le : ∫ y in Sk \ Tk, F y ≤ ∫ y in Sk, F y :=
          setIntegral_mono_set (hF_int_succ.mono_set hSk_sub) (ae_of_all _ hF_nn)
            sdiff_subset.eventuallySubset
        exact add_le_add le_rfl hSk_le
      have hSk_ae : ∀ᵐ y ∂(volume.restrict Sk),
          F y ≤ ω_seq k * stableLikeJumpKernel β α ψ κ x y := by
        have hae := hmM k
        rw [← ae_restrict_iff' Metric.isOpen_ball.measurableSet] at hae
        have hae_Sk : ∀ᵐ y ∂(volume.restrict Sk), m_seq k ≤ u_fn y ∧ u_fn y ≤ M_seq k :=
          ae_restrict_of_ae_restrict_of_subset sdiff_subset hae
        filter_upwards [hae_Sk] with y ⟨hlo, hhi⟩
        exact mul_le_mul_of_nonneg_right (hpt_bd k hk_le y hlo hhi) (hJ_nn x y)
      have hJk := (htail x (half_pos (hR_pos (k + 1)))).1
      have hJk_ub := (htail x (half_pos (hR_pos (k + 1)))).2
      have hSk_bd : ∫ y in Sk, F y ≤
          ω_seq k * (C_tail / stableLikeScale β α (R_rad (k + 1) / 2)) := by
        calc ∫ y in Sk, F y
            ≤ ∫ y in Sk, ω_seq k * stableLikeJumpKernel β α ψ κ x y :=
              setIntegral_mono_ae_restrict (hF_int_succ.mono_set hSk_sub)
                ((hJk.mono_set hSk_sub_x).const_mul (ω_seq k)) hSk_ae
          _ = ω_seq k * ∫ y in Sk, stableLikeJumpKernel β α ψ κ x y := integral_const_mul _ _
          _ ≤ ω_seq k * ∫ y in (Metric.ball x (R_rad (k + 1) / 2))ᶜ,
                stableLikeJumpKernel β α ψ κ x y :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hJk
                (ae_of_all _ fun y ↦ hJ_nn x y) hSk_sub_x.eventuallySubset)
                (sub_nonneg.mpr (hm_le_M k))
          _ ≤ ω_seq k * (C_tail / stableLikeScale β α (R_rad (k + 1) / 2)) :=
              mul_le_mul_of_nonneg_left hJk_ub (sub_nonneg.mpr (hm_le_M k))
      dsimp only [Tsucc, Tk] at hsplit
      rw [Finset.sum_range_succ]
      calc ∫ y in (Metric.ball x₀ (R_rad (k + 1)))ᶜ, F y
          ≤ (∫ y in (Metric.ball x₀ (R_rad k))ᶜ, F y) + ∫ y in Sk, F y := hsplit
        _ ≤ (ω_seq 0 * (C_tail / stableLikeScale β α (R_rad 0 / 2)) +
              ∑ j ∈ Finset.range k,
                ω_seq j * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2))) +
              ω_seq k * (C_tail / stableLikeScale β α (R_rad (k + 1) / 2)) :=
            add_le_add (ih hk_le) hSk_bd
        _ = ω_seq 0 * (C_tail / stableLikeScale β α (R_rad 0 / 2)) +
              (∑ j ∈ Finset.range k,
                ω_seq j * (C_tail / stableLikeScale β α (R_rad (j + 1) / 2)) +
                ω_seq k * (C_tail / stableLikeScale β α (R_rad (k + 1) / 2))) :=
            add_assoc _ _ _
  exact hind n le_rfl

end EllipticLogDensity

end ProbabilityTheory
