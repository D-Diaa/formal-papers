module

public import PaperLib.Probability.JumpDirichletHeatKernel.CaccioppoliTools

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Power Parabolic Caccioppoli Inequalities (Sub-Linear Backward & Negative-Power Forward)

Proves the two tail-free power Caccioppoli inequalities for the Steklov heat kernel $u_h(t, x)$:
* `ProbabilityTheory.caccioppoli_sublinear_backward`: backward Caccioppoli energy estimate for
  sub-linear powers $q \in (0, 1/2]$, lifting $(u_h + \varepsilon)^q$ across shrinking cylinders.
* `ProbabilityTheory.caccioppoli_neg_power_forward`: forward Caccioppoli energy estimate for
  negative powers $(u_h + \varepsilon)^{-2p}$ ($p > 0$), feeding forward Moser iteration for
  $(u_h + \varepsilon)^{-1}$.
-/

@[expose] public section

open Filter MeasureTheory Set Topology PaperLib.ProbabilityTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

section PowerCaccioppoliHelpers

private lemma rpow_shifted_lipschitz_and_bound {c r ε M : ℝ} (hε : 0 < ε) (_hM : 0 ≤ M) :
    ∃ Lf ≥ (0 : ℝ), ∃ Mf ≥ (0 : ℝ),
      (∀ a ∈ Icc 0 M, ∀ b ∈ Icc 0 M,
        |c * (a + ε) ^ r - c * (b + ε) ^ r| ≤ Lf * |a - b|) ∧
      (∀ a ∈ Icc 0 M, |c * (a + ε) ^ r| ≤ Mf) := by
  let B1 : ℝ := max (ε ^ (r - 1)) ((M + ε) ^ (r - 1))
  let B0 : ℝ := max (ε ^ r) ((M + ε) ^ r)
  have hB1_nn : 0 ≤ B1 := le_trans (Real.rpow_nonneg hε.le _) (le_max_left _ _)
  have hB0_nn : 0 ≤ B0 := le_trans (Real.rpow_nonneg hε.le _) (le_max_left _ _)
  let Lf : ℝ := |c * r| * B1
  let Mf : ℝ := |c| * B0
  refine ⟨Lf, mul_nonneg (abs_nonneg _) hB1_nn, Mf, mul_nonneg (abs_nonneg _) hB0_nn, ?_, ?_⟩
  · intro a ha b hb
    let f : ℝ → ℝ := fun x ↦ c * (x + ε) ^ r
    have hderiv : ∀ x ∈ Icc 0 M, HasDerivWithinAt f (c * r * (x + ε) ^ (r - 1)) (Icc 0 M) x :=
      fun x hx ↦ by
        have hpos : x + ε ≠ 0 := by linarith [hx.1]
        have h1 : HasDerivAt (fun s : ℝ ↦ (s + ε) ^ r) (r * (x + ε) ^ (r - 1) * 1) x := by
          simpa only [Function.comp_def, id_eq] using
            (Real.hasDerivAt_rpow_const (Or.inl hpos)).comp x ((hasDerivAt_id x).add_const ε)
        have h2 := h1.const_mul c
        convert h2.hasDerivWithinAt using 1; ring
    have hbd : ∀ x ∈ Icc 0 M, ‖c * r * (x + ε) ^ (r - 1)‖ ≤ Lf := fun x hx ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]) _)]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases le_or_gt (r - 1) 0 with hr | hr
      · exact (Real.rpow_le_rpow_of_nonpos hε (by linarith [hx.1]) hr).trans (le_max_left _ _)
      · exact (Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) hr.le).trans
          (le_max_right _ _)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (f' := fun x ↦ c * r * (x + ε) ^ (r - 1)) hderiv hbd (convex_Icc 0 M) hb ha
    simpa only [Real.norm_eq_abs, f] using hmvt
  · intro a ha
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [ha.1]) _)]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rcases le_or_gt r 0 with hr | hr
    · exact (Real.rpow_le_rpow_of_nonpos hε (by linarith [ha.1]) hr).trans (le_max_left _ _)
    · exact (Real.rpow_le_rpow (by linarith [ha.1]) (by linarith [ha.2]) hr.le).trans
        (le_max_right _ _)

private lemma radialCutoff_sq_props {d : ℕ} (x₀ : EuclideanSpace ℝ (Fin d)) {r r' : ℝ}
    (hr : r < r') :
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    LipschitzWith ⟨(r' - r)⁻¹, inv_nonneg.mpr (sub_pos.mpr hr).le⟩ η ∧
    (∀ x, 0 ≤ η x ∧ η x ≤ 1) ∧
    (∀ x, x ∉ Metric.ball x₀ r' → η x = 0) ∧
    LipschitzWith ⟨2 * (r' - r)⁻¹, mul_nonneg zero_le_two (inv_nonneg.mpr (sub_pos.mpr hr).le)⟩
      (fun x ↦ η x ^ 2) ∧
    (∀ x, 0 ≤ η x ^ 2 ∧ η x ^ 2 ≤ 1) ∧
    (∀ x, x ∉ Metric.ball x₀ r' → η x ^ 2 = 0) := by
  intro η
  have hbd := radialCutoff_bounds x₀ r r'
  have hzero : ∀ x, x ∉ Metric.ball x₀ r' → η x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact radialCutoff_eq_zero hr hx
  exact ⟨lipschitzWith_radialCutoff x₀ hr, hbd, hzero, lipschitzWith_radialCutoff_sq x₀ hr,
    fun x ↦ ⟨sq_nonneg _, by nlinarith [(hbd x).1, (hbd x).2]⟩,
    fun x hx ↦ by rw [hzero x hx, zero_pow two_ne_zero]⟩

/-- Unified pointwise-in-time spatial Caccioppoli bound for power test functions
$\varphi(x) = -c\,\eta(x)^2\,w(t, x)^{s - 1}$ with $c > 0$ and algebraic pair constant $A \ge c/2$.
Because $c\,\eta(x)^2 w(t, y)\,w(t, x)^{s - 1} \ge 0$ on $B_\rho \times B_\rho^c$, the exterior
jump tail drops with a favorable sign. -/
private lemma pointwise_power_space_bound {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {C_tail C_cut : ℝ} (hC_tail : 0 ≤ C_tail)
    (htail : ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
      IntegrableOn (fun y ↦ stableLikeJumpKernel β α ψp κ x y) (Metric.ball x r)ᶜ volume ∧
        ∫ y in (Metric.ball x r)ᶜ, stableLikeJumpKernel β α ψp κ x y ≤
          C_tail / stableLikeScale β α r)
    (hcut_e : ∀ {L : ℝ≥0} {η : EuclideanSpace ℝ (Fin d) → ℝ},
      LipschitzWith L η → (∀ y, 0 ≤ η y ∧ η y ≤ 1) →
      ∀ (x : EuclideanSpace ℝ (Fin d)) {r : ℝ}, 0 < r →
        Integrable (fun y ↦ (η x - η y) ^ 2 * stableLikeJumpKernel β α ψp κ x y) volume ∧
          ∫ y, (η x - η y) ^ 2 * stableLikeJumpKernel β α ψp κ x y ≤
            C_cut * (1 + ((L : ℝ) * r) ^ 2) / stableLikeScale β α r)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R : ℝ}
    (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h t ε M_glob c A s : ℝ}
    (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ht : 0 < t) (hε : 0 < ε) (hM : 0 ≤ M_glob)
    (hc : 0 < c) (hA : 0 ≤ A) (hcA : c ≤ A)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    (hu_le : ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob)
    (hpair : ∀ {a b u v : ℝ}, 0 < a → 0 < b →
      (1 / 2 : ℝ) * (u * a ^ (s / 2) - v * b ^ (s / 2)) ^ 2 -
        A * (a ^ s + b ^ s) * (u - v) ^ 2 ≤
      c * ((a - b) * (v ^ 2 * b ^ (s - 1) - u ^ 2 * a ^ (s - 1)))) :
    let r' : ℝ := (r + ρ) / 2
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    let w : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ steklovHeatKernel pD D s₀ x_star h t x + ε
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x * w x ^ (s / 2)
    g ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ ∧
    (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * (-c * w x ^ (s - 1)) * steklovTimeDeriv pD D s₀ x_star h t x) +
      (1 / 4 : ℝ) * nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) g g ≤
      ((2 * A * C_cut + C_tail / 2) / stableLikeScale β α ((ρ - r) / 2)) *
        ∫ x in Metric.ball x₀ ρ, w x ^ s := by
  intro r' η w g
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hadm := hsys.admissible
  have hJ_nn := stableLikeJumpKernel_nonneg hadm.hasTemperingProfile
    hadm.hasEllipticHolderJumpCoeff
  have hJ_symm : ∀ x y, stableLikeJumpKernel β α ψp κ x y = stableLikeJumpKernel β α ψp κ y x :=
    fun x y ↦ stableLikeJumpKernel_symm hadm.hasEllipticHolderJumpCoeff.symm x y
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ρ : r' < ρ := by dsimp only [r']; linarith
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  have hr'_sub : r' - r = (ρ - r) / 2 := by dsimp only [r']; ring
  have hρ_sub : ρ - r' = (ρ - r) / 2 := by dsimp only [r']; ring
  obtain ⟨hη_lip, hη_bd, hη_zero, hη2_lip, hη2_bd, hη2_zero⟩ := radialCutoff_sq_props x₀ hr_r'
  have hw_pos : ∀ x, 0 < w x := fun x ↦ by
    dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh ht x_star x]
  have hw_mem : ∀ x, steklovHeatKernel pD D s₀ x_star h t x ∈ Icc 0 M_glob := fun x ↦
    ⟨steklovHeatKernel_nonneg hpD hs₀ hh ht x_star x, hu_le x⟩
  obtain ⟨Lg, hLg, Mg, hMg, hg_lip, hg_bd⟩ :=
    rpow_shifted_lipschitz_and_bound (c := 1) (r := s / 2) hε hM
  have hregg := cutoff_comp_regularity hsys hD (hr.trans hr_r') (hr'_ρ.trans hρR) hball
    hs₀ hh ht hLg hMg hx_star hu_le hη_lip hη_bd hη_zero
    (f := fun a ↦ (a + ε) ^ (s / 2))
    (fun a ha b hb ↦ by simpa only [one_mul] using hg_lip a ha b hb)
    (fun a ha ↦ by simpa only [one_mul] using hg_bd a ha)
  refine ⟨hregg.2.1, ?_⟩
  obtain ⟨Lφ, hLφ, Mφ, hMφ, hφ_lip, hφ_bd⟩ :=
    rpow_shifted_lipschitz_and_bound (c := -c) (r := s - 1) hε hM
  let φ : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ η x ^ 2 * (-c * w x ^ (s - 1))
  have hregφ := cutoff_comp_regularity hsys hD (hr.trans hr_r') (hr'_ρ.trans hρR) hball
    hs₀ hh ht hLφ hMφ hx_star hu_le hη2_lip hη2_bd hη2_zero
    (f := fun a ↦ -c * (a + ε) ^ (s - 1)) hφ_lip hφ_bd
  obtain ⟨hpair_int, hweak⟩ := steklovHeatKernel_weak_caloric_eq hsys hD
    (by linarith : 0 < (r' + R) / 2) (by linarith : (r' + R) / 2 < R) hball
    hs₀ hh ht hx_star hregφ.1 hregφ.2.1 hregφ.2.2
  have htime_eq : ∫ x in D, steklovTimeDeriv pD D s₀ x_star h t x * φ x =
      ∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * (-c * w x ^ (s - 1)) * steklovTimeDeriv pD D s₀ x_star h t x := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hD.measurableSet
      ((Metric.ball_subset_ball hρR.le).trans hball) fun x hx ↦ by
        have hx' : x ∉ Metric.ball x₀ r' := fun hm ↦ hx.2 (Metric.ball_subset_ball hr'_ρ.le hm)
        dsimp only [φ]; rw [hη2_zero x hx', zero_mul, mul_zero]]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by dsimp only [φ]; ring
  let F : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    (steklovHeatKernel pD D s₀ x_star h t q.1 - steklovHeatKernel pD D s₀ x_star h t q.2) *
      (φ q.1 - φ q.2) * stableLikeJumpKernel β α ψp κ q.1 q.2
  have hF_split : ∫ q, F q ∂(volume.prod volume) =
      (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume)) +
      2 * ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) :=
    integral_ball_split_symm Metric.isOpen_ball.measurableSet hpair_int
      (fun x y ↦ by dsimp only [F]; rw [hJ_symm y x]; ring)
      (fun x hx y hy ↦ by
        have hx' : x ∉ Metric.ball x₀ r' := fun hm ↦ hx (Metric.ball_subset_ball hr'_ρ.le hm)
        have hy' : y ∉ Metric.ball x₀ r' := fun hm ↦ hy (Metric.ball_subset_ball hr'_ρ.le hm)
        dsimp only [F, φ]; rw [hη2_zero x hx', hη2_zero y hy', zero_mul, zero_mul, sub_self,
          mul_zero, zero_mul])
  obtain ⟨_, _, Mws, _, _, hws_bd⟩ := rpow_shifted_lipschitz_and_bound (c := 1) (r := s) hε hM
  have hws_m : Measurable (fun x ↦ w x ^ s) :=
    ((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).pow_const s
  have hws_le : ∀ x, w x ^ s ≤ Mws := fun x ↦ by
    have := hws_bd _ (hw_mem x)
    rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (hw_pos x).le s)] at this
    exact this
  obtain ⟨hcut_int, hcut_le⟩ := integral_ball_cutoff_sq_bound hadm hcut_e hη_lip hη_bd
    (x₀ := x₀) (ρ := ρ) hstep_pos (f := fun x ↦ w x ^ s) hws_m
    (fun x _ ↦ Real.rpow_nonneg (hw_pos x).le s) (fun x _ ↦ hws_le x)
  have h1_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
      (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
    hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))
  obtain ⟨h2_int, h2_eq⟩ := integral_ball_cutoff_sq_swap hadm
    (f := fun x ↦ w x ^ s) (η := η) h1_int
  have hdiag_lb : (1 / 4 : ℝ) * (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 ∂(volume.prod volume)) -
      A * (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) ≤
      (1 / 2 : ℝ) * ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume) := by
    have hg_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2)
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      hregg.2.1.2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))
    have hsum_raw : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A * (w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2 +
          w q.2 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      (h1_int.add h2_int).const_mul A
    have hsum_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        A * ((w q.1 ^ s + w q.2 ^ s) * (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      hsum_raw.congr_fun (fun q _ ↦ by ring)
        (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
    have hsub_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ((g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) -
        A * ((w q.1 ^ s + w q.2 ^ s) * (η q.1 - η q.2) ^ 2 *
          stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ) (volume.prod volume) :=
      (hg_int.const_mul (1 / 2 : ℝ)).sub hsum_int
    have hmono := setIntegral_mono_on hsub_int hpair_int.integrableOn
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet)
      fun q _ ↦ by
        have hp := hpair (u := η q.1) (v := η q.2) (hw_pos q.1) (hw_pos q.2)
        have hF_eq : F q = c * ((w q.1 - w q.2) *
            (η q.2 ^ 2 * w q.2 ^ (s - 1) - η q.1 ^ 2 * w q.1 ^ (s - 1))) *
            stableLikeJumpKernel β α ψp κ q.1 q.2 := by
          dsimp only [F, φ, w]; ring
        change _ ≤ F q
        rw [hF_eq]
        have hmul := mul_le_mul_of_nonneg_right hp (hJ_nn q.1 q.2)
        dsimp only [g] at hmul ⊢
        linarith
    have hsum_val : ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
          A * ((w q.1 ^ s + w q.2 ^ s) * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2) ∂(volume.prod volume) =
        2 * A * ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
          w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume) := by
      have hrew : ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
            A * ((w q.1 ^ s + w q.2 ^ s) * (η q.1 - η q.2) ^ 2 *
              stableLikeJumpKernel β α ψp κ q.1 q.2) ∂(volume.prod volume) =
          A * ((∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
              w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
              ∂(volume.prod volume)) +
            (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
              w q.2 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
              ∂(volume.prod volume))) := by
        rw [← integral_add h1_int h2_int, ← integral_const_mul]
        exact setIntegral_congr_fun (Metric.isOpen_ball.measurableSet.prod
          Metric.isOpen_ball.measurableSet) fun q _ ↦ by ring
      rw [hrew, h2_eq]; ring
    change ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        ((1 / 2 : ℝ) * ((g q.1 - g q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) -
          A * ((w q.1 ^ s + w q.2 ^ s) * (η q.1 - η q.2) ^ 2 *
            stableLikeJumpKernel β α ψp κ q.1 q.2)) ∂(volume.prod volume) ≤
      ∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ, F q ∂(volume.prod volume) at hmono
    rw [integral_sub (hg_int.const_mul (1 / 2 : ℝ)) hsum_int, integral_const_mul, hsum_val] at hmono
    linarith
  have hext_lb : -A * (∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) ≤
      ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ, F q ∂(volume.prod volume) := by
    have hneg_int : IntegrableOn (fun q : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        (-c) * (w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2))
        (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ) (volume.prod volume) :=
      (hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))).const_mul (-c)
    have hmono := setIntegral_mono_on hneg_int hpair_int.integrableOn
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl) fun q hq ↦ by
      have hy' : q.2 ∉ Metric.ball x₀ r' := fun hm ↦ hq.2 (Metric.ball_subset_ball hr'_ρ.le hm)
      have hηy : η q.2 = 0 := hη_zero q.2 hy'
      have hws_eq : w q.1 * w q.1 ^ (s - 1) = w q.1 ^ s := by
        conv_rhs => rw [show s = 1 + (s - 1) by ring]
        rw [Real.rpow_add (hw_pos q.1), Real.rpow_one]
      have hF_eq : F q = (c * η q.1 ^ 2 * w q.2 * w q.1 ^ (s - 1) - c * w q.1 ^ s * η q.1 ^ 2) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 := by
        dsimp only [F, φ, w]
        rw [hηy, zero_pow two_ne_zero, zero_mul, sub_zero]
        have : (steklovHeatKernel pD D s₀ x_star h t q.1 -
              steklovHeatKernel pD D s₀ x_star h t q.2) *
            (η q.1 ^ 2 * (-c * (steklovHeatKernel pD D s₀ x_star h t q.1 + ε) ^ (s - 1))) =
            c * η q.1 ^ 2 * (steklovHeatKernel pD D s₀ x_star h t q.2 + ε) *
              (steklovHeatKernel pD D s₀ x_star h t q.1 + ε) ^ (s - 1) -
            c * ((steklovHeatKernel pD D s₀ x_star h t q.1 + ε) *
              (steklovHeatKernel pD D s₀ x_star h t q.1 + ε) ^ (s - 1)) * η q.1 ^ 2 := by ring
        rw [this, hws_eq]
      change -c * (w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2) ≤ F q
      rw [hF_eq, hηy, sub_zero]
      have hpos_term : 0 ≤ c * η q.1 ^ 2 * w q.2 * w q.1 ^ (s - 1) *
          stableLikeJumpKernel β α ψp κ q.1 q.2 :=
        mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hc.le (sq_nonneg _)) (hw_pos q.2).le)
          (Real.rpow_nonneg (hw_pos q.1).le _)) (hJ_nn q.1 q.2)
      linarith
    rw [integral_const_mul] at hmono
    have hnn_c : 0 ≤ ∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) :=
      setIntegral_nonneg (Metric.isOpen_ball.measurableSet.prod
        Metric.isOpen_ball.measurableSet.compl) fun q _ ↦
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (hw_pos q.1).le s) (sq_nonneg _)) (hJ_nn q.1 q.2)
    have : -A * (∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
          w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) ≤
        -c * (∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
          w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
          ∂(volume.prod volume)) := by nlinarith
    linarith
  have hunion_cut : (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) +
      (∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) =
      ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) := by
    have hdisj : Disjoint (Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ)
        (Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [← setIntegral_union hdisj
      (Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet.compl)
      (hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _)))
      (hcut_int.mono_set (Set.prod_mono Subset.rfl (subset_univ _))),
      ← Set.prod_union, Set.union_compl_self]
  have hLr : ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2 = 1 := by
    rw [hr'_sub, inv_mul_cancel₀ hstep_pos.ne', one_pow]
  have hK_eq : C_cut * (1 + ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2) /
      stableLikeScale β α ((ρ - r) / 2) = 2 * C_cut / stableLikeScale β α ((ρ - r) / 2) := by
    rw [hLr]; ring
  change ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
      w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
      ∂(volume.prod volume) ≤
      C_cut * (1 + ((r' - r)⁻¹ * ((ρ - r) / 2)) ^ 2) /
      stableLikeScale β α ((ρ - r) / 2) * ∫ x in Metric.ball x₀ ρ, w x ^ s at hcut_le
  rw [hK_eq] at hcut_le
  have hdb := dirichletForm_doubleBall_le_split hadm htail hr'_ρ (g := g) hregg.2.1
    (fun x hx ↦ by dsimp only [g, η]; rw [hη_zero x hx, zero_mul])
    (fun x ↦ by
      dsimp only [g]
      rw [abs_mul, abs_of_nonneg (hη_bd x).1]
      have h1 : |w x ^ (s / 2)| ≤ Mg := by simpa only [one_mul] using hg_bd _ (hw_mem x)
      exact (mul_le_of_le_one_left (abs_nonneg _) (hη_bd x).2).trans h1)
  rw [hρ_sub] at hdb
  have hg2_le : ∫ x in Metric.ball x₀ r', g x ^ 2 ≤ ∫ x in Metric.ball x₀ ρ, w x ^ s := by
    have hws_int : IntegrableOn (fun x ↦ w x ^ s) (Metric.ball x₀ ρ) volume :=
      (integrableOn_const (C := Mws) measure_ball_lt_top.ne).mono' hws_m.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (hw_pos x).le s)]; exact hws_le x)
    have hgsq : ∀ x, g x ^ 2 ≤ w x ^ s := fun x ↦ by
      dsimp only [g]
      have hws_sq : (w x ^ (s / 2)) ^ 2 = w x ^ s := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (hw_pos x).le,
          show s / 2 * (2 : ℕ) = s by push_cast; ring]
      rw [mul_pow, hws_sq]
      exact mul_le_of_le_one_left (Real.rpow_nonneg (hw_pos x).le s) (hη2_bd x).2
    calc ∫ x in Metric.ball x₀ r', g x ^ 2
        ≤ ∫ x in Metric.ball x₀ r', w x ^ s :=
          setIntegral_mono_on ((hws_int.mono_set (Metric.ball_subset_ball hr'_ρ.le)).mono'
            (hregg.1.measurable.pow_const 2).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hgsq x))
            (hws_int.mono_set (Metric.ball_subset_ball hr'_ρ.le))
            Metric.isOpen_ball.measurableSet fun x _ ↦ hgsq x
      _ ≤ ∫ x in Metric.ball x₀ ρ, w x ^ s :=
          setIntegral_mono_set hws_int (ae_of_all _ fun x ↦ Real.rpow_nonneg (hw_pos x).le s)
            (Metric.ball_subset_ball hr'_ρ.le).eventuallySubset
  have hweak' : (∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * (-c * w x ^ (s - 1)) * steklovTimeDeriv pD D s₀ x_star h t x) +
      (1 / 2 : ℝ) * ∫ q, F q ∂(volume.prod volume) = 0 := by
    rwa [htime_eq] at hweak
  have hsc_pos := stableLikeScale_pos β α hstep_pos
  have hcut_mul := mul_le_mul_of_nonneg_left hcut_le hA
  have hA_union : A * (∫ q in Metric.ball x₀ ρ ×ˢ Metric.ball x₀ ρ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) +
      A * (∫ q in Metric.ball x₀ ρ ×ˢ (Metric.ball x₀ ρ)ᶜ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume)) =
      A * ∫ q in Metric.ball x₀ ρ ×ˢ Set.univ,
        w q.1 ^ s * (η q.1 - η q.2) ^ 2 * stableLikeJumpKernel β α ψp κ q.1 q.2
        ∂(volume.prod volume) := by
    rw [← mul_add, hunion_cut]
  rw [neg_mul] at hext_lb
  have htail_mul := mul_le_mul_of_nonneg_left hg2_le
    (div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) hC_tail) hsc_pos.le)
  have h2Ct : 2 * C_tail / stableLikeScale β α ((ρ - r) / 2) =
      4 * (1 / 2 * C_tail / stableLikeScale β α ((ρ - r) / 2)) := by ring
  rw [h2Ct] at hdb
  have hdiv_eq : A * (2 * C_cut / stableLikeScale β α ((ρ - r) / 2) *
        ∫ x in Metric.ball x₀ ρ, w x ^ s) +
      1 / 2 * C_tail / stableLikeScale β α ((ρ - r) / 2) *
        ∫ x in Metric.ball x₀ ρ, w x ^ s =
      (2 * A * C_cut + C_tail / 2) / stableLikeScale β α ((ρ - r) / 2) *
        ∫ x in Metric.ball x₀ ρ, w x ^ s := by ring
  linarith [hweak', hF_split, hdiag_lb, hext_lb, hA_union, hcut_mul, hdb, htail_mul, hdiv_eq]

private lemma power_spacetime_regularity {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD)
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : IsOpen D)
    {x₀ : EuclideanSpace ℝ (Fin d)} {r r' ρ R : ℝ}
    (hr_r' : r < r') (hr'_ρ : r' < ρ) (hρR : ρ < R) (hball : Metric.ball x₀ R ⊆ D)
    {s₀ h a b ε c s K_R M_glob : ℝ}
    (hs₀ : 0 ≤ s₀) (hh : 0 < h) (ha : 0 < a) (_hab : a ≤ b) (hε : 0 < ε) (hK_R : 0 ≤ K_R)
    (hM : 0 ≤ M_glob)
    {x_star : EuclideanSpace ℝ (Fin d)} (hx_star : x_star ∈ D)
    (hu_le : ∀ t ∈ Icc a b, ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob)
    (hpt : ∀ t ∈ Icc a b,
      (fun x ↦ jphRadialCut x₀ r r' x *
          (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (s / 2)) ∈
        nonlocalEuclideanDirichletDomain β α ψp κ Set.univ ∧
      (∫ x in Metric.ball x₀ ρ,
          jphRadialCut x₀ r r' x ^ 2 *
            (-c * (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (s - 1)) *
            steklovTimeDeriv pD D s₀ x_star h t x) +
        (1 / 4 : ℝ) * nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
          (fun x ↦ jphRadialCut x₀ r r' x *
            (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (s / 2))
          (fun x ↦ jphRadialCut x₀ r r' x *
            (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (s / 2)) ≤
        K_R * ∫ x in Metric.ball x₀ ρ,
          (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ s) :
    let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
    let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
      steklovHeatKernel pD D s₀ x_star h t x + ε
    let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * w t x ^ (s / 2)
    (∀ t ∈ Icc a b, g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r'))) ∧
    IntegrableOn (fun t ↦
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
      (Icc a b) volume ∧
    IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ ρ,
      η x ^ 2 * (-c * w t x ^ (s - 1)) * steklovTimeDeriv pD D s₀ x_star h t x)
      (Icc a b) volume ∧
    IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ ρ, w t x ^ s) (Icc a b) volume ∧
    IntegrableOn (fun t ↦ ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ s) (Icc a b) volume := by
  intro η w g
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hadm := hsys.admissible
  have hη_lip := lipschitzWith_radialCutoff x₀ hr_r'
  have hη_zero : ∀ x, x ∉ Metric.ball x₀ r' → η x = 0 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_eq_norm, not_lt] at hx
    exact radialCutoff_eq_zero hr_r' hx
  have hg_dom : ∀ t ∈ Icc a b,
      g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r')) := fun t ht ↦
    ⟨(hpt t ht).1.1, (hpt t ht).1.2.mono_set (Set.prod_mono (subset_univ _) (subset_univ _))⟩
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc a b ×ˢ Metric.closedBall x₀ ρ
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall x₀ ρ)
  have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ D := fun q hq ↦
    ⟨lt_of_lt_of_le ha hq.1.1, hball (Metric.closedBall_subset_ball hρR hq.2)⟩
  have hB_sub : Icc a b ×ˢ Metric.ball x₀ ρ ⊆ K :=
    Set.prod_mono Subset.rfl Metric.ball_subset_closedBall
  have hw_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2) K :=
    ((continuousOn_steklovHeatKernel hsys hD hs₀ hh hx_star).mono hK_sub).add continuousOn_const
  have hw_pos_K : ∀ q ∈ K, 0 < w q.1 q.2 := fun q hq ↦ by
    dsimp only [w]
    linarith [steklovHeatKernel_nonneg hpD hs₀ hh (lt_of_lt_of_le ha hq.1.1) x_star q.2]
  have hdu_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovTimeDeriv pD D s₀ x_star h q.1 q.2) K :=
    (continuousOn_steklovTimeDeriv hsys hD hs₀ hh hx_star).mono hK_sub
  let FL : ℝ × EuclideanSpace ℝ (Fin d) → ℝ := fun q ↦
    η q.2 ^ 2 * (-c * w q.1 q.2 ^ (s - 1)) * steklovTimeDeriv pD D s₀ x_star h q.1 q.2
  have hFL_cont : ContinuousOn FL K :=
    (((hη_lip.continuous.pow 2).comp continuous_snd).continuousOn.mul
      (continuousOn_const.mul (hw_cont.rpow_const fun q hq ↦ Or.inl (hw_pos_K q hq).ne'))).mul
      hdu_cont
  have hFL_int : Integrable FL
      ((volume.restrict (Icc a b)).prod (volume.restrict (Metric.ball x₀ ρ))) := by
    rw [Measure.prod_restrict]
    exact (hFL_cont.integrableOn_compact hK_comp).mono_set hB_sub
  have hws_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 ^ s) K :=
    hw_cont.rpow_const fun q hq ↦ Or.inl (hw_pos_K q hq).ne'
  have hws_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ w q.1 q.2 ^ s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Metric.ball x₀ ρ))) := by
    rw [Measure.prod_restrict]
    exact (hws_cont.integrableOn_compact hK_comp).mono_set hB_sub
  have hηws_cont : ContinuousOn (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      η q.2 ^ 2 * w q.1 q.2 ^ s) K :=
    ((hη_lip.continuous.pow 2).comp continuous_snd).continuousOn.mul hws_cont
  have hηws_int : Integrable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      η q.2 ^ 2 * w q.1 q.2 ^ s)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Metric.ball x₀ ρ))) := by
    rw [Measure.prod_restrict]
    exact (hηws_cont.integrableOn_compact hK_comp).mono_set hB_sub
  obtain ⟨M_FL, hM_FL⟩ := hK_comp.exists_bound_of_continuousOn hFL_cont
  obtain ⟨_, _, Mws, hMws_nn, _, hws_bd⟩ := rpow_shifted_lipschitz_and_bound (c := 1) (r := s) hε hM
  let K_E : ℝ := 4 * ((max M_FL 0 + K_R * Mws) * volume.real (Metric.ball x₀ ρ))
  have hE_bd : ∀ t ∈ Icc a b,
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤ K_E := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha ht.1
    have hL_lb : -(max M_FL 0 * volume.real (Metric.ball x₀ ρ)) ≤
        ∫ x in Metric.ball x₀ ρ, FL (t, x) := by
      have hFL_x : IntegrableOn (fun x ↦ FL (t, x)) (Metric.ball x₀ ρ) volume :=
        (hFL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩).integrableOn_compact (isCompact_closedBall x₀ ρ) |>.mono_set
          Metric.ball_subset_closedBall
      have h1 := setIntegral_mono_on (integrableOn_const (C := -max M_FL 0) measure_ball_lt_top.ne)
        hFL_x Metric.isOpen_ball.measurableSet fun x hx ↦ by
        have hb := hM_FL (t, x) ⟨ht, Metric.ball_subset_closedBall hx⟩
        rw [Real.norm_eq_abs] at hb
        linarith [(abs_le.mp hb).1, le_max_left M_FL 0]
      rw [setIntegral_const, smul_eq_mul] at h1
      linarith
    have hR_ub : ∫ x in Metric.ball x₀ ρ, w t x ^ s ≤ Mws * volume.real (Metric.ball x₀ ρ) := by
      have hws_x : IntegrableOn (fun x ↦ w t x ^ s) (Metric.ball x₀ ρ) volume :=
        (hws_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun x hx ↦ ⟨ht, hx⟩).integrableOn_compact (isCompact_closedBall x₀ ρ) |>.mono_set
          Metric.ball_subset_closedBall
      have h1 := setIntegral_mono_on hws_x (integrableOn_const (C := Mws) measure_ball_lt_top.ne)
        Metric.isOpen_ball.measurableSet fun x _ ↦ by
        have hmem : steklovHeatKernel pD D s₀ x_star h t x ∈ Icc 0 M_glob :=
          ⟨steklovHeatKernel_nonneg hpD hs₀ hh ht_pos x_star x, hu_le t ht x⟩
        have hb := hws_bd _ hmem
        rw [one_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith [hmem.1]) s)] at hb
        exact hb
      rw [setIntegral_const, smul_eq_mul] at h1
      linarith
    have hpt_t := (hpt t ht).2
    have hmul_R := mul_le_mul_of_nonneg_left hR_ub hK_R
    dsimp only [K_E]
    linarith
  let g_m : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    η x * ((Ioi (0 : ℝ) ×ˢ D).indicator (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦
      steklovHeatKernel pD D s₀ x_star h q.1 q.2) (t, x) + ε) ^ (s / 2)
  have hg_m_meas : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ g_m q.1 q.2) :=
    (hη_lip.continuous.measurable.comp measurable_snd).mul
      (((measurable_joint_steklovHeatKernel hsys hD hs₀ hh hx_star).add measurable_const).pow_const
        (s / 2))
  have hg_m_eq : ∀ t ∈ Icc a b, g_m t = g t := fun t ht ↦ by
    ext x
    by_cases hx : x ∈ Metric.ball x₀ r'
    · have hmem : (t, x) ∈ Ioi (0 : ℝ) ×ˢ D :=
        ⟨lt_of_lt_of_le ha ht.1, hball (Metric.ball_subset_ball (hr'_ρ.trans hρR).le hx)⟩
      dsimp only [g_m, g, w]
      rw [Set.indicator_of_mem hmem]
    · dsimp only [g_m, g]
      rw [hη_zero x hx, zero_mul, zero_mul]
  have hE_int_m := integrableOn_dirichletForm_of_meas_bound hadm (x₀ := x₀) (r := 2 * r')
    (a := a) (b := b) (K := K_E) hg_m_meas
    (fun t ht ↦ by rw [hg_m_eq t ht]; exact hg_dom t ht)
    (fun t ht ↦ by rw [hg_m_eq t ht]; exact hE_bd t ht)
  have hE_int : IntegrableOn (fun t ↦
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
      (Icc a b) volume :=
    hE_int_m.congr_fun (fun t ht ↦ by dsimp only; rw [hg_m_eq t ht]) measurableSet_Icc
  exact ⟨hg_dom, hE_int, hFL_int.integral_prod_left, hws_int.integral_prod_left,
    hηws_int.integral_prod_left⟩

end PowerCaccioppoliHelpers

/-- **Backward sub-linear power Caccioppoli inequality**: for $q \in (0, 1/2]$, nested radii
$0 < r < \rho < R$ with $B(x_0, R) \subseteq D$, and time window $0 < t_1 \le t_2 < t_2'$, the
cutoff power $g(t, x) = \eta(x)(u_h(t, x) + \varepsilon)^{q/2}$ satisfies a tail-free backward
energy inequality with constant $C_{\mathrm{sub}}$ independent of $q \in (0, 1/2]$. -/
theorem caccioppoli_sublinear_backward {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) :
    ∃ C_sub > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
        {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R : ℝ}
        (_hr : 0 < r) (_hrρ : r < ρ) (_hρR : ρ < R) (_hball : Metric.ball x₀ R ⊆ D)
        {s₀ h t₁ t₂ t₂' ε q : ℝ}
        (_hs₀ : 0 ≤ s₀) (_hh : 0 < h) (_ht₁ : 0 < t₁) (_ht₁₂ : t₁ ≤ t₂) (_ht₂₂' : t₂ < t₂')
        (_hε : 0 < ε) (_hq0 : 0 < q) (_hq1 : q ≤ 1 / 2)
        {x_star : EuclideanSpace ℝ (Fin d)} (_hx_star : x_star ∈ D),
        let r' : ℝ := (r + ρ) / 2
        let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
        let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
          steklovHeatKernel pD D s₀ x_star h t x + ε
        let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * w t x ^ (q / 2)
        (∀ t ∈ Icc t₁ t₂,
          g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r'))) ∧
        IntegrableOn (fun t ↦
          nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
          (Icc t₁ t₂) volume ∧
        ∀ s ∈ Icc t₁ t₂,
          (∫ x in Metric.ball x₀ r', g s x ^ 2) +
            ∫ t in Icc s t₂,
              nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
            C_sub * ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
              ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q := by
  have hadm := hsys.admissible
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_jump_tail_integral_bound hadm
  obtain ⟨C_cut, hC_cut, hcut_e⟩ := exists_cutoff_energy_bound hadm
  refine ⟨max 4 (32 * C_cut + 2 * C_tail), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun {D} hD {x₀} {r ρ R} hr hrρ hρR hball {s₀ h t₁ t₂ t₂' ε q}
      hs₀ hh ht₁ ht₁₂ ht₂₂' hε hq0 hq1 {x_star} hx_star ↦ ?_⟩
  intro r' η w g
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ρ : r' < ρ := by dsimp only [r']; linarith
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  obtain ⟨hη_lip, hη_bd, hη_zero, _, hη2_bd, _⟩ := radialCutoff_sq_props x₀ hr_r'
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M_glob : ℝ := C_diag * (min (s₀ + t₁) 1) ^ (-(d : ℝ) / α)
  have hM_glob_pos : 0 < M_glob :=
    mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
  have hu_le_glob : ∀ t ∈ Icc t₁ t₂', ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob :=
    fun t ht x ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₁ ht.1
      refine (steklovHeatKernel_le_global hsys hD hC_diag (fun hu y z ↦ (hglob hu y z).2 hD)
        hs₀ hh ht_pos x_star x).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
          (min_le_min_right 1 (by linarith [ht.1]))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
            hadm.alpha_pos.le))
        hC_diag.le
  let K_R : ℝ := (8 * C_cut + C_tail / 2) / stableLikeScale β α ((ρ - r) / 2)
  have hK_R_nn : 0 ≤ K_R :=
    div_nonneg (by positivity) (stableLikeScale_pos β α hstep_pos).le
  have hpt : ∀ t ∈ Icc t₁ t₂',
      g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ ∧
      (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * (-q * w t x ^ (q - 1)) * steklovTimeDeriv pD D s₀ x_star h t x) +
        (1 / 4 : ℝ) * nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
          (g t) (g t) ≤
        K_R * ∫ x in Metric.ball x₀ ρ, w t x ^ q := fun t ht ↦ by
    have h := pointwise_power_space_bound hsys hC_tail.le htail hcut_e hD hr hrρ hρR hball
      hs₀ hh (lt_of_lt_of_le ht₁ ht.1) hε hM_glob_pos.le hq0 (by norm_num : (0 : ℝ) ≤ 4)
      (by linarith : q ≤ 4) hx_star (hu_le_glob t ht)
      (fun {a b u v} ha hb ↦ sublinear_power_pair_lower hq0 hq1 ha hb)
    simpa only [show 2 * (4 : ℝ) * C_cut + C_tail / 2 = 8 * C_cut + C_tail / 2 by ring] using h
  obtain ⟨hg_dom, hE_int, hL_int, hws_int, hηws_int⟩ :=
    power_spacetime_regularity hsys hD hr_r' hr'_ρ hρR hball hs₀ hh ht₁ (ht₁₂.trans ht₂₂'.le)
      hε hK_R_nn hM_glob_pos.le hx_star hu_le_glob hpt
  refine ⟨fun t ht ↦ hg_dom t ⟨ht.1, ht.2.trans ht₂₂'.le⟩,
    hE_int.mono_set (Icc_subset_Icc_right ht₂₂'.le), fun s hs ↦ ?_⟩
  have hcomb := backward_ramp_combine hs.2 ht₂₂'
    (L := fun t ↦ ∫ x in Metric.ball x₀ ρ,
      η x ^ 2 * (-q * w t x ^ (q - 1)) * steklovTimeDeriv pD D s₀ x_star h t x)
    (E := fun t ↦ (1 / 4 : ℝ) *
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
    (R := fun t ↦ K_R * ∫ x in Metric.ball x₀ ρ, w t x ^ q)
    (fun t ht ↦ (hpt t ⟨hs.1.trans ht.1, ht.2⟩).2)
    (fun _ _ ↦ mul_nonneg (by norm_num) (nonlocalEuclideanDirichletForm_self_nonneg
      hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff _ _))
    (fun t ht ↦ mul_nonneg hK_R_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet
      fun x _ ↦ Real.rpow_nonneg (by
        dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
          (lt_of_lt_of_le ht₁ (hs.1.trans ht.1)) x_star x]) q))
    (hL_int.mono_set (Icc_subset_Icc_left hs.1))
    ((hE_int.mono_set (Icc_subset_Icc_left hs.1)).const_mul (1 / 4 : ℝ))
    ((hws_int.mono_set (Icc_subset_Icc_left hs.1)).const_mul K_R)
  have hG_deriv : ∀ y > (0 : ℝ), HasDerivAt (fun z : ℝ ↦ -(z ^ q)) (-q * y ^ (q - 1)) y :=
    fun y hy ↦ by
      convert (Real.hasDerivAt_rpow_const (Or.inl hy.ne')).neg using 1; ring
  have hG'_cont : ContinuousOn (fun y : ℝ ↦ -q * y ^ (q - 1)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy))
  have hibp1 := steklov_spacetime_ibp hsys hD hρR hball hs₀ hh (lt_of_lt_of_le ht₁ hs.1) hs.2 hε
    hx_star hη_lip.continuous (χ := fun _ ↦ 1) (χ' := fun _ ↦ 0)
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) continuousOn_const hG_deriv hG'_cont
  have hibp2 := steklov_spacetime_ibp hsys hD hρR hball hs₀ hh (lt_of_lt_of_le ht₁ ht₁₂) ht₂₂'.le hε
    hx_star hη_lip.continuous (χ := fun t ↦ (t₂' - t) / (t₂' - t₂)) (χ' := fun _ ↦ -(t₂' - t₂)⁻¹)
    (fun t _ ↦ by
      convert ((hasDerivAt_id' t).const_sub t₂').div_const (t₂' - t₂) using 1
      ring)
    continuousOn_const hG_deriv hG'_cont
  simp only [sub_self, zero_div, zero_mul, div_self (sub_pos.mpr ht₂₂').ne', one_mul,
    zero_sub, integral_zero, sub_zero] at hibp1 hibp2
  have hneg_pull : ∀ t,
      ∫ x in Metric.ball x₀ ρ,
        jphRadialCut x₀ r r' x ^ 2 * -((steklovHeatKernel pD D s₀ x_star h t x + ε) ^ q) =
      -(∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ q) := fun t ↦ by
    rw [← integral_neg]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      dsimp only [η, w]; ring
  simp_rw [hneg_pull] at hibp1 hibp2
  have hgs_eq : ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w s x ^ q =
      ∫ x in Metric.ball x₀ r', g s x ^ 2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet
      (Metric.ball_subset_ball hr'_ρ.le) fun x hx ↦ by
        dsimp only [η]; rw [hη_zero x hx.2, zero_pow two_ne_zero, zero_mul]]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      dsimp only [g]
      rw [mul_pow, ← Real.rpow_natCast (w s x ^ (q / 2)) 2, ← Real.rpow_mul (by
        dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
          (lt_of_lt_of_le ht₁ hs.1) x_star x])]
      congr 2; push_cast; ring
  have hramp_le : ∫ t in Icc t₂ t₂', (-(t₂' - t₂)⁻¹) * -(∫ x in Metric.ball x₀ ρ,
        η x ^ 2 * w t x ^ q) ≤
      (t₂' - t₂)⁻¹ * ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q := by
    have hrew : ∫ t in Icc t₂ t₂', (-(t₂' - t₂)⁻¹) * -(∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * w t x ^ q) =
        (t₂' - t₂)⁻¹ * ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ q := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Icc fun t _ ↦ by ring
    rw [hrew]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr ht₂₂').le)
    calc ∫ t in Icc t₂ t₂', ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ q
        ≤ ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ q :=
          setIntegral_mono_set hηws_int
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
                mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by
                  dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
                    (lt_of_lt_of_le ht₁ ht.1) x_star x]) q))
            (Icc_subset_Icc_left ht₁₂).eventuallySubset
      _ ≤ ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q := by
          refine setIntegral_mono_on hηws_int hws_int measurableSet_Icc fun t ht ↦ ?_
          have hw_nn : ∀ x, 0 ≤ w t x ^ q := fun x ↦ Real.rpow_nonneg (by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
              (lt_of_lt_of_le ht₁ ht.1) x_star x]) q
          have hws_x : IntegrableOn (fun x ↦ w t x ^ q) (Metric.ball x₀ ρ) volume := by
            obtain ⟨_, _, Mwq, _, _, hbd⟩ :=
              rpow_shifted_lipschitz_and_bound (c := 1) (r := q) hε hM_glob_pos.le
            refine (integrableOn_const (C := Mwq) measure_ball_lt_top.ne).mono'
              (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).pow_const
                q).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
            have hmem : steklovHeatKernel pD D s₀ x_star h t x ∈ Icc 0 M_glob :=
              ⟨steklovHeatKernel_nonneg hpD hs₀ hh (lt_of_lt_of_le ht₁ ht.1) x_star x,
                hu_le_glob t ht x⟩
            have hb := hbd _ hmem
            rw [one_mul, abs_of_nonneg (hw_nn x)] at hb
            rw [Real.norm_of_nonneg (hw_nn x)]; exact hb
          refine setIntegral_mono_on (hws_x.mono'
            ((hη_lip.continuous.measurable.pow_const 2).mul
              (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).pow_const
                q)).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
              exact mul_le_of_le_one_left (hw_nn x) (hη2_bd x).2))
            hws_x Metric.isOpen_ball.measurableSet fun x _ ↦
            mul_le_of_le_one_left (hw_nn x) (hη2_bd x).2
  have hR_le : ∫ t in Icc s t₂', K_R * ∫ x in Metric.ball x₀ ρ, w t x ^ q ≤
      K_R * ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK_R_nn
    exact setIntegral_mono_set hws_int
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
          Real.rpow_nonneg (by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
              (lt_of_lt_of_le ht₁ ht.1) x_star x]) q)
      (Icc_subset_Icc_left hs.1).eventuallySubset
  rw [integral_const_mul] at hcomb
  have hsum : (∫ x in Metric.ball x₀ r', g s x ^ 2) +
      ∫ t in Icc s t₂,
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
      (4 * (t₂' - t₂)⁻¹ + 4 * K_R) *
        ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q := by
    have hg_nn : 0 ≤ ∫ x in Metric.ball x₀ r', g s x ^ 2 :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    linarith [hcomb, hibp1, hibp2, hgs_eq, hramp_le, hR_le]
  have hsc_pos := stableLikeScale_pos β α hstep_pos
  have hcoeff : 4 * (t₂' - t₂)⁻¹ + 4 * K_R ≤
      max 4 (32 * C_cut + 2 * C_tail) *
        ((t₂' - t₂)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) := by
    have h1 : (4 : ℝ) ≤ max 4 (32 * C_cut + 2 * C_tail) := le_max_left _ _
    have h2 : 32 * C_cut + 2 * C_tail ≤ max 4 (32 * C_cut + 2 * C_tail) := le_max_right _ _
    have h4K : 4 * K_R = (32 * C_cut + 2 * C_tail) * (stableLikeScale β α ((ρ - r) / 2))⁻¹ := by
      dsimp only [K_R]; ring
    rw [h4K]
    nlinarith [inv_nonneg.mpr (sub_pos.mpr ht₂₂').le, inv_nonneg.mpr hsc_pos.le]
  have hI_nn : 0 ≤ ∫ t in Icc t₁ t₂', ∫ x in Metric.ball x₀ ρ, w t x ^ q :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
        Real.rpow_nonneg (by
          dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
            (lt_of_lt_of_le ht₁ ht.1) x_star x]) q
  exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff hI_nn)

/-- **Forward negative-power Caccioppoli inequality**: for $p > 0$, nested radii
$0 < r < \rho < R$ with $B(x_0, R) \subseteq D$, and time window $0 < t_0 < t_1 \le t_2$, the
cutoff negative power $g(t, x) = \eta(x)(u_h(t, x) + \varepsilon)^{-p}$ satisfies a tail-free
forward energy inequality with linear prefactor $C_{\mathrm{neg}}(1 + p)$. -/
theorem caccioppoli_neg_power_forward {d : ℕ} {β : ℝ≥0∞} {α : ℝ} {ψp : ℝ → ℝ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {pD : Set (EuclideanSpace ℝ (Fin d)) → ℝ →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hsys : IsJumpHuntHeatKernel β α ψp κ p pD) :
    ∃ C_neg > (0 : ℝ),
      ∀ {D : Set (EuclideanSpace ℝ (Fin d))} (_hD : IsOpen D)
        {x₀ : EuclideanSpace ℝ (Fin d)} {r ρ R : ℝ}
        (_hr : 0 < r) (_hrρ : r < ρ) (_hρR : ρ < R) (_hball : Metric.ball x₀ R ⊆ D)
        {s₀ h t₀ t₁ t₂ ε q : ℝ}
        (_hs₀ : 0 ≤ s₀) (_hh : 0 < h) (_ht₀ : 0 < t₀) (_ht₀₁ : t₀ < t₁) (_ht₁₂ : t₁ ≤ t₂)
        (_hε : 0 < ε) (_hq : 0 < q)
        {x_star : EuclideanSpace ℝ (Fin d)} (_hx_star : x_star ∈ D),
        let r' : ℝ := (r + ρ) / 2
        let η : EuclideanSpace ℝ (Fin d) → ℝ := jphRadialCut x₀ r r'
        let w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
          steklovHeatKernel pD D s₀ x_star h t x + ε
        let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ η x * w t x ^ (-q)
        (∀ t ∈ Icc t₁ t₂,
          g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r'))) ∧
        IntegrableOn (fun t ↦
          nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
          (Icc t₁ t₂) volume ∧
        ∀ s ∈ Icc t₁ t₂,
          (∫ x in Metric.ball x₀ r', g s x ^ 2) +
            ∫ t in Icc t₁ s,
              nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
            C_neg * (1 + q) * ((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) *
              ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) := by
  have hadm := hsys.admissible
  obtain ⟨C_tail, hC_tail, htail⟩ := exists_jump_tail_integral_bound hadm
  obtain ⟨C_cut, hC_cut, hcut_e⟩ := exists_cutoff_energy_bound hadm
  refine ⟨max 4 (48 * C_cut + 2 * C_tail), lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun {D} hD {x₀} {r ρ R} hr hrρ hρR hball {s₀ h t₀ t₁ t₂ ε q}
      hs₀ hh ht₀ ht₀₁ ht₁₂ hε hq {x_star} hx_star ↦ ?_⟩
  intro r' η w g
  have hpD := hsys.killedFamily.isSymmetricSubMarkovDensity hD
  have hr_r' : r < r' := by dsimp only [r']; linarith
  have hr'_ρ : r' < ρ := by dsimp only [r']; linarith
  have hstep_pos : 0 < (ρ - r) / 2 := by linarith
  obtain ⟨hη_lip, hη_bd, hη_zero, _, hη2_bd, _⟩ := radialCutoff_sq_props x₀ hr_r'
  obtain ⟨C_diag, hC_diag, hglob⟩ := exists_global_heatKernel_upper_bound hsys
  let M_glob : ℝ := C_diag * (min (s₀ + t₀) 1) ^ (-(d : ℝ) / α)
  have hM_glob_pos : 0 < M_glob :=
    mul_pos hC_diag (Real.rpow_pos_of_pos (lt_min (by linarith) zero_lt_one) _)
  have hu_le_glob : ∀ t ∈ Icc t₀ t₂, ∀ x, steklovHeatKernel pD D s₀ x_star h t x ≤ M_glob :=
    fun t ht x ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht.1
      refine (steklovHeatKernel_le_global hsys hD hC_diag (fun hu y z ↦ (hglob hu y z).2 hD)
        hs₀ hh ht_pos x_star x).trans ?_
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_nonpos (lt_min (by linarith) zero_lt_one)
          (min_le_min_right 1 (by linarith [ht.1]))
          (div_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
            hadm.alpha_pos.le))
        hC_diag.le
  let K_R : ℝ := (2 * (1 + 6 * q) * C_cut + C_tail / 2) / stableLikeScale β α ((ρ - r) / 2)
  have hK_R_nn : 0 ≤ K_R :=
    div_nonneg (by positivity) (stableLikeScale_pos β α hstep_pos).le
  have hpt : ∀ t ∈ Icc t₀ t₂,
      g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ Set.univ ∧
      (∫ x in Metric.ball x₀ ρ,
          η x ^ 2 * (-(2 * q) * w t x ^ (-2 * q - 1)) * steklovTimeDeriv pD D s₀ x_star h t x) +
        (1 / 4 : ℝ) * nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
          (g t) (g t) ≤
        K_R * ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) := fun t ht ↦ by
    have h := pointwise_power_space_bound hsys hC_tail.le htail hcut_e hD hr hrρ hρR hball
      hs₀ hh (lt_of_lt_of_le ht₀ ht.1) hε hM_glob_pos.le (mul_pos zero_lt_two hq)
      (by positivity : 0 ≤ 1 + 6 * q) (by linarith : 2 * q ≤ 1 + 6 * q) (s := -2 * q)
      hx_star (hu_le_glob t ht)
      (fun {a b u v} ha hb ↦ by
        simpa only [show (-2 * q) / 2 = -q by ring] using neg_power_pair_lower hq ha hb)
    simpa only [show (-2 * q) / 2 = -q by ring] using h
  have hpt_reg : ∀ t ∈ Icc t₀ t₂,
      (fun x ↦ jphRadialCut x₀ r r' x *
          (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (-2 * q / 2)) ∈
        nonlocalEuclideanDirichletDomain β α ψp κ Set.univ ∧
      (∫ x in Metric.ball x₀ ρ,
          jphRadialCut x₀ r r' x ^ 2 *
            (-(2 * q) * (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (-2 * q - 1)) *
            steklovTimeDeriv pD D s₀ x_star h t x) +
        (1 / 4 : ℝ) * nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r'))
          (fun x ↦ jphRadialCut x₀ r r' x *
            (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (-2 * q / 2))
          (fun x ↦ jphRadialCut x₀ r r' x *
            (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (-2 * q / 2)) ≤
        K_R * ∫ x in Metric.ball x₀ ρ,
          (steklovHeatKernel pD D s₀ x_star h t x + ε) ^ (-2 * q) := fun t ht ↦ by
    simpa only [show (-2 * q) / 2 = -q by ring] using hpt t ht
  obtain ⟨hg_dom0, hE_int0, hL_int, hws_int, hηws_int⟩ :=
    power_spacetime_regularity hsys hD hr_r' hr'_ρ hρR hball hs₀ hh ht₀ (ht₀₁.le.trans ht₁₂)
      hε hK_R_nn hM_glob_pos.le hx_star hu_le_glob hpt_reg
  have hg_dom : ∀ t ∈ Icc t₀ t₂,
      g t ∈ nonlocalEuclideanDirichletDomain β α ψp κ (Metric.ball x₀ (2 * r')) := fun t ht ↦ by
    simpa only [show (-2 * q) / 2 = -q by ring] using hg_dom0 t ht
  have hE_int : IntegrableOn (fun t ↦
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
      (Icc t₀ t₂) volume := by
    simpa only [show (-2 * q) / 2 = -q by ring] using hE_int0
  refine ⟨fun t ht ↦ hg_dom t ⟨ht₀₁.le.trans ht.1, ht.2⟩,
    hE_int.mono_set (Icc_subset_Icc_left ht₀₁.le), fun s hs ↦ ?_⟩
  have hcomb := forward_ramp_combine ht₀₁ hs.1
    (L := fun t ↦ ∫ x in Metric.ball x₀ ρ,
      η x ^ 2 * (-(2 * q) * w t x ^ (-2 * q - 1)) * steklovTimeDeriv pD D s₀ x_star h t x)
    (E := fun t ↦ (1 / 4 : ℝ) *
      nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t))
    (R := fun t ↦ K_R * ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q))
    (fun t ht ↦ (hpt t ⟨ht.1, ht.2.trans hs.2⟩).2)
    (fun _ _ ↦ mul_nonneg (by norm_num) (nonlocalEuclideanDirichletForm_self_nonneg
      hadm.hasTemperingProfile hadm.hasEllipticHolderJumpCoeff _ _))
    (fun t ht ↦ mul_nonneg hK_R_nn (setIntegral_nonneg Metric.isOpen_ball.measurableSet
      fun x _ ↦ Real.rpow_nonneg (by
        dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
          (lt_of_lt_of_le ht₀ ht.1) x_star x]) _))
    (hL_int.mono_set (Icc_subset_Icc_right hs.2))
    ((hE_int.mono_set (Icc_subset_Icc_right hs.2)).const_mul (1 / 4 : ℝ))
    ((hws_int.mono_set (Icc_subset_Icc_right hs.2)).const_mul K_R)
  have hG_deriv : ∀ y > (0 : ℝ),
      HasDerivAt (fun z : ℝ ↦ z ^ (-2 * q)) (-(2 * q) * y ^ (-2 * q - 1)) y := fun y hy ↦ by
    convert Real.hasDerivAt_rpow_const (Or.inl hy.ne') using 1; ring
  have hG'_cont : ContinuousOn (fun y : ℝ ↦ -(2 * q) * y ^ (-2 * q - 1)) (Ioi 0) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun y hy ↦ Or.inl (ne_of_gt hy))
  have hibp1 := steklov_spacetime_ibp hsys hD hρR hball hs₀ hh ht₀ ht₀₁.le hε hx_star
    hη_lip.continuous (χ := fun t ↦ (t - t₀) / (t₁ - t₀)) (χ' := fun _ ↦ (t₁ - t₀)⁻¹)
    (fun t _ ↦ by
      convert ((hasDerivAt_id' t).sub_const t₀).div_const (t₁ - t₀) using 1
      ring)
    continuousOn_const hG_deriv hG'_cont
  have hibp2 := steklov_spacetime_ibp hsys hD hρR hball hs₀ hh (ht₀.trans ht₀₁) hs.1 hε hx_star
    hη_lip.continuous (χ := fun _ ↦ 1) (χ' := fun _ ↦ 0)
    (fun t _ ↦ hasDerivAt_const t (1 : ℝ)) continuousOn_const hG_deriv hG'_cont
  simp only [sub_self, zero_div, zero_mul, div_self (sub_pos.mpr ht₀₁).ne', one_mul,
    sub_zero, integral_zero] at hibp1 hibp2
  have hgs_eq : ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w s x ^ (-2 * q) =
      ∫ x in Metric.ball x₀ r', g s x ^ 2 := by
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero Metric.isOpen_ball.measurableSet
      (Metric.ball_subset_ball hr'_ρ.le) fun x hx ↦ by
        dsimp only [η]; rw [hη_zero x hx.2, zero_pow two_ne_zero, zero_mul]]
    exact setIntegral_congr_fun Metric.isOpen_ball.measurableSet fun x _ ↦ by
      dsimp only [g]
      rw [mul_pow, ← Real.rpow_natCast (w s x ^ (-q)) 2, ← Real.rpow_mul (by
        dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
          (lt_of_lt_of_le ht₀ (ht₀₁.le.trans hs.1)) x_star x])]
      congr 2; push_cast; ring
  have hramp_le : ∫ t in Icc t₀ t₁, (t₁ - t₀)⁻¹ *
        (∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ (-2 * q)) ≤
      (t₁ - t₀)⁻¹ * ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sub_pos.mpr ht₀₁).le)
    calc ∫ t in Icc t₀ t₁, ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ (-2 * q)
        ≤ ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, η x ^ 2 * w t x ^ (-2 * q) :=
          setIntegral_mono_set hηws_int
            (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
              setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
                mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by
                  dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
                    (lt_of_lt_of_le ht₀ ht.1) x_star x]) _))
            (Icc_subset_Icc_right ht₁₂).eventuallySubset
      _ ≤ ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) := by
          refine setIntegral_mono_on hηws_int hws_int measurableSet_Icc fun t ht ↦ ?_
          have hw_nn : ∀ x, 0 ≤ w t x ^ (-2 * q) := fun x ↦ Real.rpow_nonneg (by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
              (lt_of_lt_of_le ht₀ ht.1) x_star x]) _
          have hws_x : IntegrableOn (fun x ↦ w t x ^ (-2 * q)) (Metric.ball x₀ ρ) volume := by
            obtain ⟨_, _, Mwq, _, _, hbd⟩ :=
              rpow_shifted_lipschitz_and_bound (c := 1) (r := -2 * q) hε hM_glob_pos.le
            refine (integrableOn_const (C := Mwq) measure_ball_lt_top.ne).mono'
              (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).pow_const
                (-2 * q)).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
            have hmem : steklovHeatKernel pD D s₀ x_star h t x ∈ Icc 0 M_glob :=
              ⟨steklovHeatKernel_nonneg hpD hs₀ hh (lt_of_lt_of_le ht₀ ht.1) x_star x,
                hu_le_glob t ht x⟩
            have hb := hbd _ hmem
            rw [one_mul, abs_of_nonneg (hw_nn x)] at hb
            rw [Real.norm_of_nonneg (hw_nn x)]; exact hb
          refine setIntegral_mono_on (hws_x.mono'
            ((hη_lip.continuous.measurable.pow_const 2).mul
              (((measurable_steklovHeatKernel hpD hh x_star).add measurable_const).pow_const
                (-2 * q))).aestronglyMeasurable
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hw_nn x))]
              exact mul_le_of_le_one_left (hw_nn x) (hη2_bd x).2))
            hws_x Metric.isOpen_ball.measurableSet fun x _ ↦
            mul_le_of_le_one_left (hw_nn x) (hη2_bd x).2
  have hR_le : ∫ t in Icc t₀ s, K_R * ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) ≤
      K_R * ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) := by
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ hK_R_nn
    exact setIntegral_mono_set hws_int
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
          Real.rpow_nonneg (by
            dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
              (lt_of_lt_of_le ht₀ ht.1) x_star x]) _)
      (Icc_subset_Icc_right hs.2).eventuallySubset
  rw [integral_const_mul] at hcomb
  have hsum : (∫ x in Metric.ball x₀ r', g s x ^ 2) +
      ∫ t in Icc t₁ s,
        nonlocalEuclideanDirichletForm β α ψp κ (Metric.ball x₀ (2 * r')) (g t) (g t) ≤
      (4 * (t₁ - t₀)⁻¹ + 4 * K_R) *
        ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) := by
    have hg_nn : 0 ≤ ∫ x in Metric.ball x₀ r', g s x ^ 2 :=
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _
    linarith [hcomb, hibp1, hibp2, hgs_eq, hramp_le, hR_le]
  have hsc_pos := stableLikeScale_pos β α hstep_pos
  have hcoeff : 4 * (t₁ - t₀)⁻¹ + 4 * K_R ≤
      max 4 (48 * C_cut + 2 * C_tail) * (1 + q) *
        ((t₁ - t₀)⁻¹ + (stableLikeScale β α ((ρ - r) / 2))⁻¹) := by
    have h1 : (4 : ℝ) ≤ max 4 (48 * C_cut + 2 * C_tail) := le_max_left _ _
    have h2 : 48 * C_cut + 2 * C_tail ≤ max 4 (48 * C_cut + 2 * C_tail) := le_max_right _ _
    have h4K : 4 * K_R =
        (8 * C_cut + 48 * q * C_cut + 2 * C_tail) * (stableLikeScale β α ((ρ - r) / 2))⁻¹ := by
      dsimp only [K_R]; ring
    have hlin : 8 * C_cut + 48 * q * C_cut + 2 * C_tail ≤
        (48 * C_cut + 2 * C_tail) * (1 + q) := by nlinarith
    have h1q : 4 ≤ max 4 (48 * C_cut + 2 * C_tail) * (1 + q) := by nlinarith
    have h2q : 8 * C_cut + 48 * q * C_cut + 2 * C_tail ≤
        max 4 (48 * C_cut + 2 * C_tail) * (1 + q) :=
      hlin.trans (mul_le_mul_of_nonneg_right h2 (by linarith))
    rw [h4K]
    nlinarith [inv_nonneg.mpr (sub_pos.mpr ht₀₁).le, inv_nonneg.mpr hsc_pos.le]
  have hI_nn : 0 ≤ ∫ t in Icc t₀ t₂, ∫ x in Metric.ball x₀ ρ, w t x ^ (-2 * q) :=
    setIntegral_nonneg measurableSet_Icc fun t ht ↦
      setIntegral_nonneg Metric.isOpen_ball.measurableSet fun x _ ↦
        Real.rpow_nonneg (by
          dsimp only [w]; linarith [steklovHeatKernel_nonneg hpD hs₀ hh
            (lt_of_lt_of_le ht₀ ht.1) x_star x]) _
  exact hsum.trans (mul_le_mul_of_nonneg_right hcoeff hI_nn)

end ProbabilityTheory
