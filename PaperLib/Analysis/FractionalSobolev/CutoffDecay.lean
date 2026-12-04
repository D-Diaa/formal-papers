module

public import PaperLib.Analysis.FractionalSobolev.SmoothCutoff

import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Refined Polynomial-Decay Tail Cutoff Estimates in `H^s(E)`

This module proves the refined `O(τ^{-4s})` fractional Gagliardo localization bound for
polynomially decaying profiles in `PaperLib.RealFracSobolev E s` (`2 * s < Module.finrank ℝ E`).

## Main declarations

* `TauCeti.RealFracSobolev.exists_fracSeminormSq_mulRescaledCutoff_le_add_rpow`:
  for a bounded `Q ∈ H^s(E)` with `|Q x| ≤ C₁ ‖x‖^{-(N + 2s)}` outside the unit ball, and
  a smooth/Lipschitz radial cutoff `φ`, `[φ_τ Q]_{H^s}² ≤ [Q]_{H^s}² + C * τ^{-(4s)}` for
  all `τ ≥ 2`.
-/

public section

noncomputable section

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev
open PaperLib.FractionalSobolev
namespace TauCeti.RealFracSobolev

open Filter MeasureTheory Metric Set
open scoped ENNReal NNReal Real Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

section PolynomialDecayLocalization

/-- Exterior kernel integral over `(closedBall 0 R) ×ˢ (E \ ball x r)` for `α > N`. -/
private theorem integral_ball_compl_kernel_le [Nontrivial E] {α R r : ℝ}
    (hα : (Module.finrank ℝ E : ℝ) < α) (hR : 0 < R) (hr : 0 < r) :
    let N : ℝ := (Module.finrank ℝ E : ℝ)
    let f : E × E → ℝ := fun p ↦ if ‖p.1‖ ≤ R ∧ r < ‖p.1 - p.2‖ then ‖p.1 - p.2‖ ^ (-α) else 0
    Integrable f (volume.prod volume) ∧
      (∫ p : E × E, f p ∂(volume.prod volume)) ≤
        (R ^ N * (volume : Measure E).real (ball (0 : E) 1)) *
          (N * (volume : Measure E).real (ball (0 : E) 1) *
            (r ^ (N - α) / (α - N))) := by
  intro N f
  set ω₁ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hf_nn : ∀ p : E × E, 0 ≤ f p := fun p ↦ by dsimp only [f]; split_ifs <;> positivity
  have hf_meas : AEStronglyMeasurable f (volume.prod volume) := by
    have hm : MeasurableSet {p : E × E | ‖p.1‖ ≤ R ∧ r < ‖p.1 - p.2‖} :=
      (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
        (measurableSet_lt measurable_const (continuous_fst.sub continuous_snd).norm.measurable)
    have hind : Measurable
        ({p : E × E | ‖p.1‖ ≤ R ∧ r < ‖p.1 - p.2‖}.indicator
          fun p : E × E ↦ ‖p.1 - p.2‖ ^ (-α)) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const (-α)).indicator hm
    refine hind.aestronglyMeasurable.congr (.of_forall fun p ↦ ?_)
    simp [f, Set.indicator]
  have hint_compl := fun x : E ↦
    integral_norm_sub_rpow_compl_ball (E := E) (α := -α) (R := r) (by linarith) hr x
  have hslice_val : ∀ x : E, (∫⁻ y : E, ENNReal.ofReal (f (x, y))) =
      if ‖x‖ ≤ R then ENNReal.ofReal (N * ω₁ * (r ^ (N - α) / (α - N))) else 0 := fun x ↦ by
    by_cases hx : ‖x‖ ≤ R
    · simp only [hx, ↓reduceIte]
      obtain ⟨hint_x, hval_x⟩ := hint_compl x
      have hae_cb : ((closedBall x r)ᶜ : Set E) =ᵐ[volume] (ball x r)ᶜ :=
        ((volume : Measure E).addHaar_closedBall_ae_eq_ball x r).compl
      have heq_x : (fun y : E ↦ ENNReal.ofReal (f (x, y))) =
          (closedBall x r)ᶜ.indicator fun y : E ↦ ENNReal.ofReal (‖y - x‖ ^ (-α)) := by
        funext y
        by_cases hy : r < ‖x - y‖
        · have hy' : r < ‖y - x‖ := by rwa [norm_sub_rev]
          rw [Set.indicator_of_mem (by simp [mem_compl_iff, mem_closedBall, dist_eq_norm, hy']),
            norm_sub_rev y x]
          simp [f, hx, hy]
        · have hy' : ¬ r < ‖y - x‖ := by rwa [norm_sub_rev]
          rw [Set.indicator_of_notMem (by simp [mem_compl_iff, mem_closedBall, dist_eq_norm, hy'])]
          simp [f, hx, hy]
      rw [heq_x, lintegral_indicator measurableSet_closedBall.compl,
        Measure.restrict_congr_set hae_cb,
        ← ofReal_integral_eq_lintegral_ofReal hint_x
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), hval_x]
      change ENNReal.ofReal ((N * ω₁) * (r ^ (N + -α) / -(N + -α))) =
        ENNReal.ofReal (N * ω₁ * (r ^ (N - α) / (α - N)))
      congr 2; ring_nf
    · simp only [hx, ↓reduceIte]
      have h0 : (fun y : E ↦ ENNReal.ofReal (f (x, y))) = fun _ ↦ 0 := by funext y; simp [f, hx]
      rw [h0, lintegral_zero]
  have hl_int : ∫⁻ p : E × E, ENNReal.ofReal (f p) ∂(volume.prod volume) =
      ENNReal.ofReal ((R ^ N * ω₁) * (N * ω₁ * (r ^ (N - α) / (α - N)))) := by
    rw [lintegral_prod _ hf_meas.aemeasurable.ennreal_ofReal]
    simp_rw [hslice_val]
    set V_slice : ℝ := N * ω₁ * (r ^ (N - α) / (α - N))
    have hV_nn : 0 ≤ V_slice := by
      have hN_nn : 0 ≤ N := Nat.cast_nonneg _
      have hsub : 0 < α - N := sub_pos.mpr hα
      positivity
    have heq_ind : (fun x : E ↦ if ‖x‖ ≤ R then ENNReal.ofReal V_slice else 0) =
        (closedBall (0 : E) R).indicator (fun _ ↦ ENNReal.ofReal V_slice) := by
      funext x; simp [Set.indicator, mem_closedBall, dist_zero_right]
    have hball_fin : volume (ball (0 : E) 1) ≠ ∞ :=
      (measure_ball_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := 1)).ne
    have hvol_eq : (volume : Measure E) (closedBall (0 : E) R) = ENNReal.ofReal (R ^ N * ω₁) := by
      rw [(volume : Measure E).addHaar_closedBall_eq_addHaar_ball (0 : E) R,
        (volume : Measure E).addHaar_ball_of_pos (0 : E) hR,
        ← ENNReal.ofReal_toReal hball_fin, ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
      simp only [N, ω₁, measureReal_def, Real.rpow_natCast]
    rw [heq_ind, lintegral_indicator measurableSet_closedBall, setLIntegral_const, hvol_eq,
      mul_comm (ENNReal.ofReal V_slice), ← ENNReal.ofReal_mul (by positivity)]
  have hf_int : Integrable f (volume.prod volume) :=
    ⟨hf_meas, (hasFiniteIntegral_iff_ofReal (.of_forall hf_nn)).mpr
      (hl_int.symm ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hf_int, ?_⟩
  have hval := ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)
  rw [hl_int] at hval
  have hrhs_nn : 0 ≤ (R ^ N * ω₁) * (N * ω₁ * (r ^ (N - α) / (α - N))) := by
    have hsub : 0 < α - N := sub_pos.mpr hα
    positivity
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn) hrhs_nn).mp hval).le

/-- Near-diagonal kernel integral over `(closedBall 0 R) ×ˢ closedBall x r` for `2 - α > -N`. -/
private theorem integral_ball_near_kernel_le [Nontrivial E] {α R r : ℝ}
    (hα : α < (Module.finrank ℝ E : ℝ) + 2) (hR : 0 < R) (hr : 0 < r) :
    let N : ℝ := (Module.finrank ℝ E : ℝ)
    let f : E × E → ℝ := fun p ↦ if ‖p.1‖ ≤ R ∧ ‖p.1 - p.2‖ ≤ r then ‖p.1 - p.2‖ ^ (2 - α) else 0
    Integrable f (volume.prod volume) ∧
      (∫ p : E × E, f p ∂(volume.prod volume)) ≤
        (R ^ N * (volume : Measure E).real (ball (0 : E) 1)) *
          (N * (volume : Measure E).real (ball (0 : E) 1) *
            (r ^ (N + 2 - α) / (N + 2 - α))) := by
  intro N f
  set ω₁ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  have hf_nn : ∀ p : E × E, 0 ≤ f p := fun p ↦ by dsimp only [f]; split_ifs <;> positivity
  have hf_meas : AEStronglyMeasurable f (volume.prod volume) := by
    have hm : MeasurableSet {p : E × E | ‖p.1‖ ≤ R ∧ ‖p.1 - p.2‖ ≤ r} :=
      (measurableSet_le continuous_fst.norm.measurable measurable_const).inter
        (measurableSet_le (continuous_fst.sub continuous_snd).norm.measurable measurable_const)
    have hind : Measurable
        ({p : E × E | ‖p.1‖ ≤ R ∧ ‖p.1 - p.2‖ ≤ r}.indicator
          fun p : E × E ↦ ‖p.1 - p.2‖ ^ (2 - α)) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const (2 - α)).indicator hm
    refine hind.aestronglyMeasurable.congr (.of_forall fun p ↦ ?_)
    simp [f, Set.indicator]
  have hslice_val : ∀ x : E, (∫⁻ y : E, ENNReal.ofReal (f (x, y))) =
      if ‖x‖ ≤ R then ENNReal.ofReal (N * ω₁ * (r ^ (N + 2 - α) / (N + 2 - α))) else 0 := fun x ↦ by
    by_cases hx : ‖x‖ ≤ R
    · simp only [hx, ↓reduceIte]
      have hint_x : IntegrableOn (fun y : E ↦ ‖x - y‖ ^ (2 - α)) (ball x r) volume :=
        TauCeti.integrableOn_norm_sub_rpow_ball (mu := volume) (by linarith) x
      have hval_x := TauCeti.integral_norm_sub_rpow_ball (mu := volume)
        (s := 2 - α) (R := r) (by linarith) hr.le x
      have hae_cb : (closedBall x r : Set E) =ᵐ[volume] ball x r :=
        (volume : Measure E).addHaar_closedBall_ae_eq_ball x r
      have heq_x : (fun y : E ↦ ENNReal.ofReal (f (x, y))) =
          (closedBall x r).indicator fun y : E ↦ ENNReal.ofReal (‖x - y‖ ^ (2 - α)) := by
        funext y
        by_cases hy : ‖x - y‖ ≤ r
        · simp [f, hx, hy, Set.indicator, mem_closedBall, dist_eq_norm, norm_sub_rev y x]
        · simp [f, hx, hy, Set.indicator, mem_closedBall, dist_eq_norm, norm_sub_rev y x]
      rw [heq_x, lintegral_indicator measurableSet_closedBall, Measure.restrict_congr_set hae_cb,
        ← ofReal_integral_eq_lintegral_ofReal hint_x
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _), hval_x]
      congr 1
      have hexp : N + (2 - α) = N + 2 - α := by ring
      rw [hexp]
    · simp only [hx, ↓reduceIte]
      have h0 : (fun y : E ↦ ENNReal.ofReal (f (x, y))) = fun _ ↦ 0 := by funext y; simp [f, hx]
      rw [h0, lintegral_zero]
  have hl_int : ∫⁻ p : E × E, ENNReal.ofReal (f p) ∂(volume.prod volume) =
      ENNReal.ofReal ((R ^ N * ω₁) * (N * ω₁ * (r ^ (N + 2 - α) / (N + 2 - α)))) := by
    rw [lintegral_prod _ hf_meas.aemeasurable.ennreal_ofReal]
    simp_rw [hslice_val]
    set V_slice : ℝ := N * ω₁ * (r ^ (N + 2 - α) / (N + 2 - α))
    have hV_nn : 0 ≤ V_slice := by
      have hsub : 0 < N + 2 - α := by linarith
      positivity
    have heq_ind : (fun x : E ↦ if ‖x‖ ≤ R then ENNReal.ofReal V_slice else 0) =
        (closedBall (0 : E) R).indicator (fun _ ↦ ENNReal.ofReal V_slice) := by
      funext x; simp [Set.indicator, mem_closedBall, dist_zero_right]
    have hball_fin : volume (ball (0 : E) 1) ≠ ∞ :=
      (measure_ball_lt_top (μ := (volume : Measure E)) (x := (0 : E)) (r := 1)).ne
    have hvol_eq : (volume : Measure E) (closedBall (0 : E) R) = ENNReal.ofReal (R ^ N * ω₁) := by
      rw [(volume : Measure E).addHaar_closedBall_eq_addHaar_ball (0 : E) R,
        (volume : Measure E).addHaar_ball_of_pos (0 : E) hR,
        ← ENNReal.ofReal_toReal hball_fin, ← ENNReal.ofReal_mul (pow_nonneg hR.le _)]
      simp only [N, ω₁, measureReal_def, Real.rpow_natCast]
    rw [heq_ind, lintegral_indicator measurableSet_closedBall, setLIntegral_const, hvol_eq,
      mul_comm (ENNReal.ofReal V_slice), ← ENNReal.ofReal_mul (by positivity)]
  have hf_int : Integrable f (volume.prod volume) :=
    ⟨hf_meas, (hasFiniteIntegral_iff_ofReal (.of_forall hf_nn)).mpr
      (hl_int.symm ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨hf_int, ?_⟩
  have hval := ofReal_integral_eq_lintegral_ofReal hf_int (.of_forall hf_nn)
  rw [hl_int] at hval
  have hrhs_nn : 0 ≤ (R ^ N * ω₁) * (N * ω₁ * (r ^ (N + 2 - α) / (N + 2 - α))) := by
    have hsub : 0 < N + 2 - α := by linarith
    positivity
  exact ((ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hf_nn) hrhs_nn).mp hval).le

/-- Algebraic simplification of `(τ / 2) ^ (-(2 * s)) / (2 * s)`. -/
private lemma half_rpow_neg_div_eq {τ s : ℝ} (hτ : 0 < τ) :
    (τ / 2) ^ (-(2 * s)) / (2 * s) = 2 ^ (2 * s) / (2 * s) * τ ^ (-(2 * s)) := by
  rw [div_eq_mul_inv τ 2, Real.mul_rpow hτ.le (by positivity),
    Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv]
  ring

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Far-region pointwise estimate: `‖x‖ < τ`, `τ ≤ ‖y‖`, `τ / 2 < ‖x - y‖`. -/
private lemma cutoff_far_piece_le {α M C₁ τ : ℝ} (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ)
    (hα_pos : 0 < α) (hC₁_nn : 0 ≤ C₁) {φ_τ : E → ℝ}
    (hφ_τ_nn : ∀ z : E, 0 ≤ φ_τ z) (hφ_τ_le : ∀ z : E, φ_τ z ≤ 1)
    (hφ_τ_one : ∀ z : E, ‖z‖ ≤ τ → φ_τ z = 1)
    {x y : E} {Qx Qy : ℝ} (hx_lt : ‖x‖ < τ) (hy_ge : τ ≤ ‖y‖) (hxy_gt : τ / 2 < ‖x - y‖)
    (hMx : |Qx| ≤ M) (hMy : |Qy| ≤ M) (hCy : 1 ≤ ‖y‖ → |Qy| ≤ C₁ * ‖y‖ ^ (-α)) :
    (φ_τ x * Qx - φ_τ y * Qy) ^ 2 / ‖x - y‖ ^ α ≤
      (Qx - Qy) ^ 2 / ‖x - y‖ ^ α +
        (4 * M * C₁ * τ ^ (-α) + C₁ ^ 2 * τ ^ (-2 * α)) *
          (if ‖x‖ ≤ τ ∧ τ / 2 < ‖x - y‖ then ‖x - y‖ ^ (-α) else 0) := by
  have hM_nn : 0 ≤ M := (abs_nonneg Qx).trans hMx
  simp only [hx_lt.le, hxy_gt, and_self, ↓reduceIte]
  have hQy_bd : |Qy| ≤ C₁ * τ ^ (-α) := (hCy (hτ_ge1.trans hy_ge)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hτ_pos hy_ge (neg_nonpos.mpr hα_pos.le)) hC₁_nn)
  have hxy_pos : 0 < ‖x - y‖ := lt_trans (by positivity) hxy_gt
  have hden : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos hxy_pos _
  have hid : φ_τ x * Qx - φ_τ y * Qy = (Qx - Qy) + (1 - φ_τ y) * Qy := by
    rw [hφ_τ_one x hx_lt.le]; ring
  have h1sub : |1 - φ_τ y| ≤ 1 := by
    rw [abs_le]; constructor <;> linarith [hφ_τ_nn y, hφ_τ_le y]
  have hqdiff : |Qx - Qy| ≤ 2 * M := by linarith [abs_sub Qx Qy]
  have hc1 : 2 * (Qx - Qy) * ((1 - φ_τ y) * Qy) ≤ 4 * M * C₁ * τ ^ (-α) := by
    calc 2 * (Qx - Qy) * ((1 - φ_τ y) * Qy)
        ≤ |2 * (Qx - Qy) * ((1 - φ_τ y) * Qy)| := le_abs_self _
      _ = 2 * |Qx - Qy| * (|1 - φ_τ y| * |Qy|) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, mul_assoc]
      _ ≤ 2 * (2 * M) * (1 * (C₁ * τ ^ (-α))) := by gcongr
      _ = 4 * M * C₁ * τ ^ (-α) := by ring
  have hc2 : ((1 - φ_τ y) * Qy) ^ 2 ≤ C₁ ^ 2 * τ ^ (-2 * α) := by
    rw [mul_pow, ← sq_abs (1 - φ_τ y), ← sq_abs Qy]
    have h1 : |1 - φ_τ y| ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h1sub 2
    have h2 : |Qy| ^ 2 ≤ C₁ ^ 2 * τ ^ (-2 * α) := by
      calc |Qy| ^ 2 ≤ (C₁ * τ ^ (-α)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hQy_bd 2
        _ = C₁ ^ 2 * τ ^ (-2 * α) := by
            rw [mul_pow, ← Real.rpow_natCast (τ ^ (-α)) 2, ← Real.rpow_mul hτ_pos.le,
              Nat.cast_ofNat]; ring_nf
    calc |1 - φ_τ y| ^ 2 * |Qy| ^ 2
        ≤ 1 * (C₁ ^ 2 * τ ^ (-2 * α)) := mul_le_mul h1 h2 (sq_nonneg _) zero_le_one
      _ = C₁ ^ 2 * τ ^ (-2 * α) := one_mul _
  have hnum : (φ_τ x * Qx - φ_τ y * Qy) ^ 2 ≤
      (Qx - Qy) ^ 2 + (4 * M * C₁ * τ ^ (-α) + C₁ ^ 2 * τ ^ (-2 * α)) := by
    rw [hid, add_sq]; linarith
  calc (φ_τ x * Qx - φ_τ y * Qy) ^ 2 / ‖x - y‖ ^ α
      ≤ ((Qx - Qy) ^ 2 + (4 * M * C₁ * τ ^ (-α) + C₁ ^ 2 * τ ^ (-2 * α))) / ‖x - y‖ ^ α :=
        div_le_div_of_nonneg_right hnum hden.le
    _ = (Qx - Qy) ^ 2 / ‖x - y‖ ^ α +
          (4 * M * C₁ * τ ^ (-α) + C₁ ^ 2 * τ ^ (-2 * α)) * ‖x - y‖ ^ (-α) := by
        rw [add_div, div_eq_mul_inv (4 * M * C₁ * τ ^ (-α) + C₁ ^ 2 * τ ^ (-2 * α)),
          Real.rpow_neg hxy_pos.le]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Mid-region pointwise estimate: `τ ≤ ‖x‖ ≤ 2τ`, `τ ≤ ‖y‖`, `τ / 2 < ‖x - y‖`. -/
private lemma cutoff_mid_piece_le {α C₁ τ : ℝ} (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ)
    (hα_pos : 0 < α) (hC₁_nn : 0 ≤ C₁) {φ_τ : E → ℝ} (hφ_τ_bdd : ∀ z : E, |φ_τ z| ≤ 1)
    {x y : E} {Qx Qy : ℝ} (hx_ge : τ ≤ ‖x‖) (hy_ge : τ ≤ ‖y‖) (hx_le : ‖x‖ ≤ 2 * τ)
    (hxy_gt : τ / 2 < ‖x - y‖) (hCx : 1 ≤ ‖x‖ → |Qx| ≤ C₁ * ‖x‖ ^ (-α))
    (hCy : 1 ≤ ‖y‖ → |Qy| ≤ C₁ * ‖y‖ ^ (-α)) :
    (φ_τ x * Qx - φ_τ y * Qy) ^ 2 / ‖x - y‖ ^ α ≤
      (4 * C₁ ^ 2 * τ ^ (-2 * α)) *
        (if ‖x‖ ≤ 2 * τ ∧ τ / 2 < ‖x - y‖ then ‖x - y‖ ^ (-α) else 0) := by
  simp only [hx_le, hxy_gt, and_self, ↓reduceIte]
  have hx_bd : |Qx| ≤ C₁ * τ ^ (-α) := (hCx (hτ_ge1.trans hx_ge)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hτ_pos hx_ge (neg_nonpos.mpr hα_pos.le)) hC₁_nn)
  have hy_bd : |Qy| ≤ C₁ * τ ^ (-α) := (hCy (hτ_ge1.trans hy_ge)).trans
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hτ_pos hy_ge (neg_nonpos.mpr hα_pos.le)) hC₁_nn)
  have hxy_pos : 0 < ‖x - y‖ := lt_trans (by positivity) hxy_gt
  have hden : 0 < ‖x - y‖ ^ α := Real.rpow_pos_of_pos hxy_pos _
  have hsum_bd : |φ_τ x * Qx - φ_τ y * Qy| ≤ 2 * (C₁ * τ ^ (-α)) := by
    have h1 : |φ_τ x * Qx| ≤ C₁ * τ ^ (-α) := by
      rw [abs_mul]
      exact (mul_le_mul (hφ_τ_bdd x) hx_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have h2 : |φ_τ y * Qy| ≤ C₁ * τ ^ (-α) := by
      rw [abs_mul]
      exact (mul_le_mul (hφ_τ_bdd y) hy_bd (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [abs_sub (φ_τ x * Qx) (φ_τ y * Qy)]
  have hnum : (φ_τ x * Qx - φ_τ y * Qy) ^ 2 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α) := by
    rw [← sq_abs (φ_τ x * Qx - φ_τ y * Qy)]
    calc |φ_τ x * Qx - φ_τ y * Qy| ^ 2 ≤ (2 * (C₁ * τ ^ (-α))) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hsum_bd 2
      _ = 4 * C₁ ^ 2 * τ ^ (-2 * α) := by
          rw [mul_pow, mul_pow, ← Real.rpow_natCast (τ ^ (-α)) 2, ← Real.rpow_mul hτ_pos.le,
            Nat.cast_ofNat]; ring_nf
  calc (φ_τ x * Qx - φ_τ y * Qy) ^ 2 / ‖x - y‖ ^ α
      ≤ (4 * C₁ ^ 2 * τ ^ (-2 * α)) / ‖x - y‖ ^ α :=
        div_le_div_of_nonneg_right hnum hden.le
    _ = (4 * C₁ ^ 2 * τ ^ (-2 * α)) * ‖x - y‖ ^ (-α) := by
        rw [div_eq_mul_inv, Real.rpow_neg hxy_pos.le]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Pointwise bound in the near-diagonal annulus `S_near` for the `τ^(-4s)` decomposition. -/
private lemma cutoff_near_annulus_bound {α τ : ℝ} (hτ_pos : 0 < τ) {φ_τ : E → ℝ} {p1 p2 : E}
    (hφ_τ_bdd : ∀ z : E, |φ_τ z| ≤ 1)
    (h12_small : ¬(‖p1‖ ≤ τ ∧ ‖p2‖ ≤ τ))
    (h12_large : ¬(2 * τ < ‖p1‖ ∧ 2 * τ < ‖p2‖))
    (hdiff_le : ‖p1 - p2‖ ≤ τ / 2) (hne : p1 ≠ p2) (Qx Qy : ℝ) :
    (τ / 2 ≤ ‖p1‖ ∧ τ / 2 ≤ ‖p2‖ ∧ ‖p1‖ ≤ 5 * τ / 2 ∧ ‖p1 - p2‖ ≤ τ / 2) ∧
      (φ_τ p1 * Qx - φ_τ p2 * Qy) ^ 2 / ‖p1 - p2‖ ^ α ≤
        (Qx - Qy) ^ 2 / ‖p1 - p2‖ ^ α +
          2 * ((|Qx - Qy| / ‖p1 - p2‖ ^ (α / 2)) *
            (|(φ_τ p1 - φ_τ p2) * Qy| / ‖p1 - p2‖ ^ (α / 2))) +
          (|(φ_τ p1 - φ_τ p2) * Qy| / ‖p1 - p2‖ ^ (α / 2)) ^ 2 := by
  have h12_or : τ < ‖p1‖ ∨ τ < ‖p2‖ := by
    by_contra hnot; push Not at hnot; exact h12_small hnot
  have h12_le_or : ‖p1‖ ≤ 2 * τ ∨ ‖p2‖ ≤ 2 * τ := by
    by_contra hnot; push Not at hnot; exact h12_large hnot
  have hx_ge_half : τ / 2 ≤ ‖p1‖ := by
    rcases h12_or with h1 | h2
    · linarith
    · have htri : ‖p2‖ ≤ ‖p1‖ + ‖p1 - p2‖ := by
        calc ‖p2‖ = ‖p1 - (p1 - p2)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖p1‖ + ‖p1 - p2‖ := norm_sub_le _ _
      linarith
  have hy_ge_half : τ / 2 ≤ ‖p2‖ := by
    rcases h12_or with h1 | h2
    · have htri : ‖p1‖ ≤ ‖p2‖ + ‖p1 - p2‖ := by
        calc ‖p1‖ = ‖p2 + (p1 - p2)‖ := by rw [add_sub_cancel]
          _ ≤ ‖p2‖ + ‖p1 - p2‖ := norm_add_le _ _
      linarith
    · linarith
  have hx_le_5half : ‖p1‖ ≤ 5 * τ / 2 := by
    rcases h12_le_or with h1 | h2
    · linarith
    · have htri : ‖p1‖ ≤ ‖p2‖ + ‖p1 - p2‖ := by
        calc ‖p1‖ = ‖p2 + (p1 - p2)‖ := by rw [add_sub_cancel]
          _ ≤ ‖p2‖ + ‖p1 - p2‖ := norm_add_le _ _
      linarith
  refine ⟨⟨hx_ge_half, hy_ge_half, hx_le_5half, hdiff_le⟩, ?_⟩
  have hnp : 0 < ‖p1 - p2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hden_pos : 0 < ‖p1 - p2‖ ^ α := Real.rpow_pos_of_pos hnp _
  have hid : φ_τ p1 * Qx - φ_τ p2 * Qy =
      φ_τ p1 * (Qx - Qy) + (φ_τ p1 - φ_τ p2) * Qy := by ring
  have hsq_bound : (φ_τ p1 * Qx - φ_τ p2 * Qy) ^ 2 ≤
      (Qx - Qy) ^ 2 + 2 * |Qx - Qy| * |(φ_τ p1 - φ_τ p2) * Qy| +
        |(φ_τ p1 - φ_τ p2) * Qy| ^ 2 := by
    rw [hid, add_sq]
    have h1 : (φ_τ p1 * (Qx - Qy)) ^ 2 ≤ (Qx - Qy) ^ 2 := by
      rw [mul_pow, ← sq_abs (φ_τ p1)]
      have hφ1 : |φ_τ p1| ^ 2 ≤ 1 := by
        simpa using pow_le_pow_left₀ (abs_nonneg _) (hφ_τ_bdd p1) 2
      exact mul_le_of_le_one_left (sq_nonneg _) hφ1
    have h2 : 2 * (φ_τ p1 * (Qx - Qy)) * ((φ_τ p1 - φ_τ p2) * Qy) ≤
        2 * |Qx - Qy| * |(φ_τ p1 - φ_τ p2) * Qy| := by
      calc 2 * (φ_τ p1 * (Qx - Qy)) * ((φ_τ p1 - φ_τ p2) * Qy)
          ≤ |2 * (φ_τ p1 * (Qx - Qy)) * ((φ_τ p1 - φ_τ p2) * Qy)| := le_abs_self _
        _ = 2 * (|φ_τ p1| * |Qx - Qy|) * |(φ_τ p1 - φ_τ p2) * Qy| := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two]
        _ ≤ 2 * (1 * |Qx - Qy|) * |(φ_τ p1 - φ_τ p2) * Qy| := by
            gcongr; exact hφ_τ_bdd p1
        _ = 2 * |Qx - Qy| * |(φ_τ p1 - φ_τ p2) * Qy| := by ring
    rw [sq_abs]; linarith
  have hpow_half : ‖p1 - p2‖ ^ (α / 2) * ‖p1 - p2‖ ^ (α / 2) = ‖p1 - p2‖ ^ α := by
    rw [← Real.rpow_add hnp]; congr 1; ring
  have hcross_eq : 2 * ((|Qx - Qy| / ‖p1 - p2‖ ^ (α / 2)) *
      (|(φ_τ p1 - φ_τ p2) * Qy| / ‖p1 - p2‖ ^ (α / 2))) =
      (2 * |Qx - Qy| * |(φ_τ p1 - φ_τ p2) * Qy|) / ‖p1 - p2‖ ^ α := by
    rw [div_mul_div_comm, hpow_half]; ring
  have hbsq_eq : (|(φ_τ p1 - φ_τ p2) * Qy| / ‖p1 - p2‖ ^ (α / 2)) ^ 2 =
      |(φ_τ p1 - φ_τ p2) * Qy| ^ 2 / ‖p1 - p2‖ ^ α := by
    rw [div_pow, ← Real.rpow_natCast (‖p1 - p2‖ ^ (α / 2)) 2,
      ← Real.rpow_mul hnp.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  have hdiv_le := div_le_div_of_nonneg_right hsq_bound hden_pos.le
  rw [add_div, add_div] at hdiv_le
  linarith [hcross_eq, hbsq_eq]

/-- Algebraic `L²` bound on `b_near` from `hnear_ker`. -/
private lemma near_sq_integral_bound {N s α L C₁ τ ω₁ K_b : ℝ}
    (hτ_pos : 0 < τ) (hα_def : α = N + 2 * s)
    (hK_b_def : K_b = (5 / 2 : ℝ) ^ N * ω₁ * (N * ω₁ / (2 * (1 - s))) * L ^ 2 * C₁ ^ 2 *
      (2 ^ (2 * α + 2 * s - 2)))
    {I_near : ℝ}
    (hI_near : I_near ≤
      ((5 * τ / 2) ^ N * ω₁) * (N * ω₁ * ((τ / 2) ^ (N + 2 - α) / (N + 2 - α)))) :
    ((L / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α))) * I_near ≤ K_b * τ ^ (-N - 6 * s) := by
  have hdiv1 : (τ / 2) ^ (-2 * α) = 2 ^ (2 * α) * τ ^ (-2 * α) := by
    rw [div_eq_mul_inv τ 2, Real.mul_rpow hτ_pos.le (by positivity),
      Real.inv_rpow zero_le_two, show (-2 : ℝ) * α = -(2 * α) by ring,
      Real.rpow_neg zero_le_two, inv_inv]
    ring
  have hdiv2 : (τ / 2) ^ (N + 2 - α) = 2 ^ (-(2 - 2 * s)) * τ ^ (2 - 2 * s) := by
    have hexp : N + 2 - α = 2 - 2 * s := by rw [hα_def]; ring
    rw [hexp, div_eq_mul_inv τ 2, Real.mul_rpow hτ_pos.le (by positivity),
      Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two]; ring
  have h52 : (5 * τ / 2) ^ N = (5 / 2 : ℝ) ^ N * τ ^ N := by
    rw [show 5 * τ / 2 = (5 / 2 : ℝ) * τ by ring, Real.mul_rpow (by positivity) hτ_pos.le]
  have hpow2 : (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 - 2 * s)) = 2 ^ (2 * α + 2 * s - 2) := by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have hpowτ : τ ^ (-(2 : ℝ)) * τ ^ (-2 * α) * τ ^ N * τ ^ (2 - 2 * s) = τ ^ (-N - 6 * s) := by
    rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]
    congr 1; rw [hα_def]; ring
  have hLτ : (L / τ) ^ 2 = L ^ 2 * τ ^ (-(2 : ℝ)) := by
    rw [div_pow, div_eq_mul_inv, ← Real.rpow_natCast τ 2, ← Real.rpow_neg hτ_pos.le]; simp
  have hden : N + 2 - α = 2 * (1 - s) := by rw [hα_def]; ring
  calc ((L / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α))) * I_near
      ≤ ((L / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α))) *
          (((5 * τ / 2) ^ N * ω₁) * (N * ω₁ * ((τ / 2) ^ (N + 2 - α) / (N + 2 - α)))) :=
        mul_le_mul_of_nonneg_left hI_near (by positivity)
    _ = ((5 / 2 : ℝ) ^ N * ω₁ * (N * ω₁ / (2 * (1 - s))) * L ^ 2 * C₁ ^ 2 *
          (2 ^ (2 * α) * 2 ^ (-(2 - 2 * s)))) *
          (τ ^ (-(2 : ℝ)) * τ ^ (-2 * α) * τ ^ N * τ ^ (2 - 2 * s)) := by
        rw [hdiv1, hdiv2, h52, hLτ, hden]; ring
    _ = K_b * τ ^ (-N - 6 * s) := by rw [hpow2, hpowτ, hK_b_def]

/-- Algebraic `L²`-tail bound for `k_far` from `hfar_ker`. -/
private lemma far_integral_bound {N s α M C₁ τ ω₁ K_far K_far_coeff : ℝ}
    (hτ_pos : 0 < τ) (hα_def : α = N + 2 * s)
    (hK_far_def : K_far = 2 * N * ω₁ * (2 ^ (2 * s) / (2 * s)) * (4 * M * C₁ + C₁ ^ 2) * ω₁)
    (hK_far_coeff_le : K_far_coeff ≤ (4 * M * C₁ + C₁ ^ 2) * τ ^ (-α))
    {I_far : ℝ} (hI_far_nn : 0 ≤ I_far)
    (hI_far : I_far ≤ (τ ^ N * ω₁) * (N * ω₁ * ((τ / 2) ^ (N - α) / (α - N))))
    (hM_nn : 0 ≤ M) (hC₁_nn : 0 ≤ C₁) :
    K_far_coeff * I_far ≤ (K_far / 2) * τ ^ (-(4 * s)) := by
  have hpowτ : τ ^ (-α) * τ ^ N * τ ^ (-(2 * s)) = τ ^ (-(4 * s)) := by
    rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; rw [hα_def]; ring
  have hdiv : (τ / 2) ^ (N - α) / (α - N) = 2 ^ (2 * s) / (2 * s) * τ ^ (-(2 * s)) := by
    have hexp1 : N - α = -(2 * s) := by rw [hα_def]; ring
    have hexp2 : α - N = 2 * s := by rw [hα_def]; ring
    rw [hexp1, hexp2]
    exact half_rpow_neg_div_eq hτ_pos
  calc K_far_coeff * I_far
      ≤ ((4 * M * C₁ + C₁ ^ 2) * τ ^ (-α)) *
          ((τ ^ N * ω₁) * (N * ω₁ * ((τ / 2) ^ (N - α) / (α - N)))) :=
        mul_le_mul hK_far_coeff_le hI_far hI_far_nn (by positivity)
    _ = (N * ω₁ * (2 ^ (2 * s) / (2 * s)) * (4 * M * C₁ + C₁ ^ 2) * ω₁) *
          (τ ^ (-α) * τ ^ N * τ ^ (-(2 * s))) := by rw [hdiv]; ring
    _ = (K_far / 2) * τ ^ (-(4 * s)) := by rw [hpowτ, hK_far_def]; ring

/-- Algebraic `L²`-tail bound for `k_mid` from `hmid_ker`. -/
private lemma mid_integral_bound {N s α C₁ τ ω₁ K_mid : ℝ}
    (hτ_pos : 0 < τ) (hτ_ge1 : 1 ≤ τ) (hα_def : α = N + 2 * s)
    (hK_mid_def : K_mid = 2 * (2 ^ N * ω₁) * (N * ω₁ * (2 ^ (2 * s) / (2 * s))) * (4 * C₁ ^ 2))
    {I_mid : ℝ}
    (hI_mid : I_mid ≤ ((2 * τ) ^ N * ω₁) * (N * ω₁ * ((τ / 2) ^ (N - α) / (α - N))))
    (hN_nn : 0 ≤ N) (hω_nn : 0 ≤ ω₁) (hs_pos : 0 < s) (hNs : 2 * s < N) :
    (4 * C₁ ^ 2 * τ ^ (-2 * α)) * I_mid ≤ (K_mid / 2) * τ ^ (-(4 * s)) := by
  have hτ_cmp : τ ^ (-N - 6 * s) ≤ τ ^ (-(4 * s)) :=
    Real.rpow_le_rpow_of_exponent_le hτ_ge1 (by linarith)
  have h2τ : (2 * τ) ^ N = 2 ^ N * τ ^ N := Real.mul_rpow zero_le_two hτ_pos.le
  have hpowτ : τ ^ (-2 * α) * τ ^ N * τ ^ (-(2 * s)) = τ ^ (-N - 6 * s) := by
    rw [← Real.rpow_add hτ_pos, ← Real.rpow_add hτ_pos]; congr 1; rw [hα_def]; ring
  have hdiv : (τ / 2) ^ (N - α) / (α - N) = 2 ^ (2 * s) / (2 * s) * τ ^ (-(2 * s)) := by
    have hexp1 : N - α = -(2 * s) := by rw [hα_def]; ring
    have hexp2 : α - N = 2 * s := by rw [hα_def]; ring
    rw [hexp1, hexp2]
    exact half_rpow_neg_div_eq hτ_pos
  have hmul_ker : (4 * C₁ ^ 2 * τ ^ (-2 * α)) * I_mid ≤
      (4 * C₁ ^ 2 * τ ^ (-2 * α)) *
        (((2 * τ) ^ N * ω₁) * (N * ω₁ * ((τ / 2) ^ (N - α) / (α - N)))) :=
    mul_le_mul_of_nonneg_left hI_mid (by positivity)
  have hmid_eq : (4 * C₁ ^ 2 * τ ^ (-2 * α)) *
        (((2 * τ) ^ N * ω₁) * (N * ω₁ * ((τ / 2) ^ (N - α) / (α - N)))) =
      (K_mid / 2) * τ ^ (-N - 6 * s) := by
    rw [h2τ, hdiv]
    calc (4 * C₁ ^ 2 * τ ^ (-2 * α)) *
          ((2 ^ N * τ ^ N * ω₁) * (N * ω₁ * (2 ^ (2 * s) / (2 * s) * τ ^ (-(2 * s)))))
        = (2 ^ N * ω₁ * (N * ω₁ * (2 ^ (2 * s) / (2 * s))) * (4 * C₁ ^ 2)) *
            (τ ^ (-2 * α) * τ ^ N * τ ^ (-(2 * s))) := by ring
      _ = (K_mid / 2) * τ ^ (-N - 6 * s) := by rw [hpowτ, hK_mid_def]; ring
  have hmid_tail : (K_mid / 2) * τ ^ (-N - 6 * s) ≤ (K_mid / 2) * τ ^ (-(4 * s)) := by
    rw [hK_mid_def]
    exact mul_le_mul_of_nonneg_left hτ_cmp (by positivity)
  exact hmul_ker.trans (hmid_eq ▸ hmid_tail)

/-- **Refined `O(τ^{-4s})` fractional Gagliardo localization for polynomially decaying profiles**:
if `0 < s < 1`, `2 * s < Module.finrank ℝ E` (so `N / 2 > s`), `φ : E → ℝ` is `L`-Lipschitz with
`0 ≤ φ ≤ 1`, `φ = 1` on `closedBall 0 1`, and `φ = 0` outside `closedBall 0 2`, and
`Q : RealFracSobolev E s` satisfies `∀ᵐ x, |Q x| ≤ M` and
`∀ᵐ x, 1 ≤ ‖x‖ → |Q x| ≤ C₁ * ‖x‖ ^ (-(N + 2 * s))`, then there exists `C ≥ 0` such that for
every `τ ≥ 2`, the rescaled cutoff `Q_τ(x) = φ (τ⁻¹ • x) * Q(x)` obeys
`[Q_τ]_{H^s}² ≤ [Q]_{H^s}² + C * τ ^ (-(4 * s))`. -/
theorem exists_fracSeminormSq_mulRescaledCutoff_le_add_rpow {s : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hNs : 2 * s < (Module.finrank ℝ E : ℝ)) {φ : E → ℝ} {L : ℝ≥0} (hlip : LipschitzWith L φ)
    (hφ_nn : ∀ x : E, 0 ≤ φ x) (hφ_le : ∀ x : E, φ x ≤ 1)
    (hφ_one : ∀ x : E, ‖x‖ ≤ 1 → φ x = 1) (hφ_zero : ∀ x : E, 2 < ‖x‖ → φ x = 0)
    {Q : RealFracSobolev E s} (hQ_bdd : ∃ M ≥ 0, ∀ᵐ x : E ∂volume, |Q x| ≤ M)
    (hQ_dec : ∃ C₁ ≥ 0, ∀ᵐ x : E ∂volume,
      1 ≤ ‖x‖ → |Q x| ≤ C₁ * ‖x‖ ^ (-((Module.finrank ℝ E : ℝ) + 2 * s))) :
    ∃ C ≥ 0, ∀ {τ : ℝ} (hτ : 2 ≤ τ),
      (mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip (by linarith : 0 < τ)) zero_le_one
          (fun x ↦ abs_le.mpr ⟨by linarith [hφ_nn (τ⁻¹ • x)], hφ_le (τ⁻¹ • x)⟩) Q).fracSeminormSq ≤
        Q.fracSeminormSq + C * τ ^ (-(4 * s)) := by
  rcases subsingleton_or_nontrivial E with hsub | hnt
  · exfalso
    have hN0 : (Module.finrank ℝ E : ℝ) = 0 := by simp [Module.finrank_zero_of_subsingleton]
    linarith
  obtain ⟨M, hM_nn, hQ_M⟩ := hQ_bdd
  obtain ⟨C₁, hC₁_nn, hQ_C₁⟩ := hQ_dec
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  set α : ℝ := N + 2 * s
  set ω₁ : ℝ := (volume : Measure E).real (ball (0 : E) 1)
  set c_cos : ℝ := cosineGagliardoConst E s
  have hc_cos : 0 < c_cos := cosineGagliardoConst_pos (E := E) hs₀ hs₁
  have hN_pos : 0 < N := Nat.cast_pos.mpr Module.finrank_pos
  have hω_pos : 0 < ω₁ :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne
  have hα_pos : 0 < α := by positivity
  set K_far : ℝ := 2 * N * ω₁ * (2 ^ (2 * s) / (2 * s)) * (4 * M * C₁ + C₁ ^ 2) * ω₁
  set K_mid : ℝ := 2 * (2 ^ N * ω₁) * (N * ω₁ * (2 ^ (2 * s) / (2 * s))) * (4 * C₁ ^ 2)
  set K_b : ℝ := (5 / 2 : ℝ) ^ N * ω₁ * (N * ω₁ / (2 * (1 - s))) * (L : ℝ) ^ 2 * C₁ ^ 2 *
    (2 ^ (2 * α + 2 * s - 2))
  set C_near_sq : ℝ := 2 * K_b
  set C_cross : ℝ := 4 * Real.sqrt (2 / c_cos * Q.fracSeminormSq) * Real.sqrt K_b
  set C : ℝ := (c_cos / 2) * (K_far + K_mid + C_near_sq + C_cross)
  have h1s : 0 < 1 - s := sub_pos.mpr hs₁
  have hK_far_nn : 0 ≤ K_far := by positivity
  have hK_mid_nn : 0 ≤ K_mid := by positivity
  have hK_b_nn : 0 ≤ K_b := by positivity
  have hC_cross_nn : 0 ≤ C_cross := by positivity
  have hC_nn : 0 ≤ C := by positivity
  refine ⟨C, hC_nn, fun {τ} hτ ↦ ?_⟩
  have hτ_pos : 0 < τ := by linarith
  have hτ_ge1 : 1 ≤ τ := by linarith
  have hτ_half_ge1 : 1 ≤ τ / 2 := by linarith
  set φ_τ : E → ℝ := fun x ↦ φ (τ⁻¹ • x)
  have hφ_τ_nn : ∀ x : E, 0 ≤ φ_τ x := fun x ↦ hφ_nn (τ⁻¹ • x)
  have hφ_τ_le : ∀ x : E, φ_τ x ≤ 1 := fun x ↦ hφ_le (τ⁻¹ • x)
  have hφ_τ_bdd : ∀ x : E, |φ_τ x| ≤ 1 := fun x ↦
    abs_le.mpr ⟨by linarith [hφ_τ_nn x], hφ_τ_le x⟩
  have hφ_τ_one : ∀ x : E, ‖x‖ ≤ τ → φ_τ x = 1 := fun x hx ↦ by
    apply hφ_one
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hτ_pos).le, ← div_eq_inv_mul]
    exact (div_le_one hτ_pos).mpr hx
  have hφ_τ_zero : ∀ x : E, 2 * τ < ‖x‖ → φ_τ x = 0 := fun x hx ↦ by
    apply hφ_zero
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hτ_pos).le, ← div_eq_inv_mul,
      lt_div_iff₀ hτ_pos]
    exact hx
  have hφ_τ_lip : ∀ x y : E, |φ_τ x - φ_τ y| ≤ ((L : ℝ) / τ) * ‖x - y‖ := fun x y ↦ by
    have h := (lipschitzWith_rescale hlip hτ_pos).dist_le_mul x y
    rw [NNReal.coe_mul, Real.coe_toNNReal τ⁻¹ (inv_pos.mpr hτ_pos).le, Real.dist_eq,
      dist_eq_norm, inv_mul_eq_div, div_mul_eq_mul_div, mul_comm (L : ℝ) ‖x - y‖,
      mul_div_assoc, mul_comm ‖x - y‖] at h
    exact h
  set Q_τ : RealFracSobolev E s :=
    mulBoundedLipschitz hs₀ hs₁ (lipschitzWith_rescale hlip hτ_pos) zero_le_one hφ_τ_bdd Q
  have hQ_int := integrable_gagliardo_sq hs₀ hs₁ Q
  have hQ_τ_int := integrable_gagliardo_sq hs₀ hs₁ Q_τ
  rw [fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ Q_τ,
    fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ Q]
  change (c_cos / 2) * (∫ p : E × E, (Q_τ p.1 - Q_τ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
      ∂(volume.prod volume)) ≤
    (c_cos / 2) * (∫ p : E × E, (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
      ∂(volume.prod volume)) + C * τ ^ (-(4 * s))
  have hae_Qτ : (Q_τ.toLp : E → ℝ) =ᵐ[volume] fun x : E ↦ φ_τ x * Q.toLp x :=
    mulBoundedLipschitz_toLp_ae hs₀ hs₁ (lipschitzWith_rescale hlip hτ_pos) zero_le_one hφ_τ_bdd Q
  have hprod_Qτ : ∀ᵐ p : E × E ∂(volume.prod volume),
      Q_τ p.1 = φ_τ p.1 * Q p.1 ∧ Q_τ p.2 = φ_τ p.2 * Q p.2 :=
    (Measure.quasiMeasurePreserving_fst.ae hae_Qτ).and
      (Measure.quasiMeasurePreserving_snd.ae hae_Qτ)
  have hprod_M : ∀ᵐ p : E × E ∂(volume.prod volume), |Q p.1| ≤ M ∧ |Q p.2| ≤ M :=
    (Measure.quasiMeasurePreserving_fst.ae hQ_M).and (Measure.quasiMeasurePreserving_snd.ae hQ_M)
  have hprod_C₁ : ∀ᵐ p : E × E ∂(volume.prod volume),
      (1 ≤ ‖p.1‖ → |Q p.1| ≤ C₁ * ‖p.1‖ ^ (-α)) ∧
      (1 ≤ ‖p.2‖ → |Q p.2| ≤ C₁ * ‖p.2‖ ^ (-α)) :=
    (Measure.quasiMeasurePreserving_fst.ae hQ_C₁).and (Measure.quasiMeasurePreserving_snd.ae hQ_C₁)
  set k_far : E × E → ℝ := fun p ↦
    if ‖p.1‖ ≤ τ ∧ τ / 2 < ‖p.1 - p.2‖ then ‖p.1 - p.2‖ ^ (-α) else 0
  set k_mid : E × E → ℝ := fun p ↦
    if ‖p.1‖ ≤ 2 * τ ∧ τ / 2 < ‖p.1 - p.2‖ then ‖p.1 - p.2‖ ^ (-α) else 0
  set k_near : E × E → ℝ := fun p ↦
    if ‖p.1‖ ≤ 5 * τ / 2 ∧ ‖p.1 - p.2‖ ≤ τ / 2 then ‖p.1 - p.2‖ ^ (2 - α) else 0
  set K_far_coeff : ℝ := 4 * M * C₁ * τ ^ (-α) + C₁ ^ 2 * τ ^ (-2 * α)
  have hK_far_coeff_le : K_far_coeff ≤ (4 * M * C₁ + C₁ ^ 2) * τ ^ (-α) := by
    have hτ_le1 : τ ^ (-2 * α) ≤ τ ^ (-α) :=
      Real.rpow_le_rpow_of_exponent_le hτ_ge1 (by linarith)
    dsimp only [K_far_coeff]
    nlinarith [mul_nonneg (sq_nonneg C₁) (sub_nonneg.mpr hτ_le1)]
  have hfar_ker := integral_ball_compl_kernel_le (E := E) (α := α) (R := τ) (r := τ / 2)
    (by dsimp [α]; linarith) hτ_pos (by positivity)
  have hmid_ker := integral_ball_compl_kernel_le (E := E) (α := α) (R := 2 * τ) (r := τ / 2)
    (by dsimp [α]; linarith) (by positivity) (by positivity)
  have hnear_ker := integral_ball_near_kernel_le (E := E) (α := α) (R := 5 * τ / 2) (r := τ / 2)
    (by dsimp [α]; linarith) (by positivity) (by positivity)
  change Integrable k_far (volume.prod volume) ∧ _ at hfar_ker
  change Integrable k_mid (volume.prod volume) ∧ _ at hmid_ker
  change Integrable k_near (volume.prod volume) ∧ _ at hnear_ker
  set S_near : Set (E × E) :=
    {p : E × E | τ / 2 ≤ ‖p.1‖ ∧ τ / 2 ≤ ‖p.2‖ ∧ ‖p.1‖ ≤ 5 * τ / 2 ∧ ‖p.1 - p.2‖ ≤ τ / 2}
  have hS_near_meas : MeasurableSet S_near :=
    (measurableSet_le measurable_const continuous_fst.norm.measurable).inter
      ((measurableSet_le measurable_const continuous_snd.norm.measurable).inter
        ((measurableSet_le continuous_fst.norm.measurable measurable_const).inter
          (measurableSet_le (continuous_fst.sub continuous_snd).norm.measurable measurable_const)))
  set a_Q : E × E → ℝ := fun p ↦ |Q p.1 - Q p.2| / ‖p.1 - p.2‖ ^ (α / 2)
  set b_near : E × E → ℝ := fun p ↦
    if p ∈ S_near then |(φ_τ p.1 - φ_τ p.2) * Q p.2| / ‖p.1 - p.2‖ ^ (α / 2) else 0
  have ha_Q_sq : ∀ p : E × E, (a_Q p) ^ 2 = (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α := fun p ↦ by
    dsimp only [a_Q]
    rw [div_pow, sq_abs, ← Real.rpow_natCast (‖p.1 - p.2‖ ^ (α / 2)) 2,
      ← Real.rpow_mul (norm_nonneg _), Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
  have ha_Q_memLp : MemLp a_Q 2 (volume.prod volume) := by
    have hnum : AEStronglyMeasurable (fun p : E × E ↦ |Q p.1 - Q p.2|) (volume.prod volume) :=
      ((Lp.aestronglyMeasurable Q.toLp).comp_fst.sub
        (Lp.aestronglyMeasurable Q.toLp).comp_snd).norm.congr
        (.of_forall fun p ↦ Real.norm_eq_abs _)
    have hden : AEStronglyMeasurable (fun p : E × E ↦ (‖p.1 - p.2‖ ^ (α / 2))⁻¹)
        (volume.prod volume) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
        (α / 2)).inv.aestronglyMeasurable
    have hmeas : AEStronglyMeasurable a_Q (volume.prod volume) :=
      (hnum.mul hden).congr (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
    rw [memLp_two_iff_integrable_sq hmeas]
    exact hQ_int.congr (.of_forall fun p ↦ (ha_Q_sq p).symm)
  have hb_near_meas : AEStronglyMeasurable b_near (volume.prod volume) := by
    have hφ_cont : Continuous (fun p : E × E ↦ φ_τ p.1 - φ_τ p.2) :=
      (hlip.continuous.comp (continuous_const_smul τ⁻¹)).comp continuous_fst |>.sub
        ((hlip.continuous.comp (continuous_const_smul τ⁻¹)).comp continuous_snd)
    have hnum : AEStronglyMeasurable (fun p : E × E ↦ |(φ_τ p.1 - φ_τ p.2) * Q p.2|)
        (volume.prod volume) :=
      (hφ_cont.aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable Q.toLp).comp_snd).norm.congr
        (.of_forall fun p ↦ Real.norm_eq_abs _)
    have hden : AEStronglyMeasurable (fun p : E × E ↦ (‖p.1 - p.2‖ ^ (α / 2))⁻¹)
        (volume.prod volume) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.pow_const
        (α / 2)).inv.aestronglyMeasurable
    have hbase : AEStronglyMeasurable
        (fun p : E × E ↦ |(φ_τ p.1 - φ_τ p.2) * Q p.2| / ‖p.1 - p.2‖ ^ (α / 2))
        (volume.prod volume) :=
      (hnum.mul hden).congr (.of_forall fun p ↦ (div_eq_mul_inv _ _).symm)
    exact (hbase.indicator hS_near_meas).congr (.of_forall fun p ↦ by simp [b_near, Set.indicator])
  have hb_near_sq_ae : ∀ᵐ p : E × E ∂(volume.prod volume),
      (b_near p) ^ 2 ≤ ((L : ℝ) / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α)) * k_near p := by
    filter_upwards [hprod_C₁] with p ⟨_, hQ2⟩
    dsimp only [b_near, k_near]
    by_cases hp : p ∈ S_near
    · simp only [hp, ↓reduceIte]
      rcases hp with ⟨_, hy_lo, hx_hi, hdiff⟩
      simp only [hx_hi, hdiff, and_self, ↓reduceIte]
      have hy_ge1 : 1 ≤ ‖p.2‖ := hτ_half_ge1.trans hy_lo
      have hQ2_bd : |Q p.2| ≤ C₁ * (τ / 2) ^ (-α) := (hQ2 hy_ge1).trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_nonpos (by positivity) hy_lo (neg_nonpos.mpr hα_pos.le)) hC₁_nn)
      have hlip_bd : |φ_τ p.1 - φ_τ p.2| ≤ ((L : ℝ) / τ) * ‖p.1 - p.2‖ := hφ_τ_lip p.1 p.2
      by_cases hxy : p.1 = p.2
      · rw [hxy, sub_self, zero_mul, abs_zero, zero_div, zero_pow two_ne_zero]; positivity
      · have hnp : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
        rw [div_pow, sq_abs, mul_pow, ← Real.rpow_natCast (‖p.1 - p.2‖ ^ (α / 2)) 2,
          ← Real.rpow_mul hnp.le, Nat.cast_ofNat, div_mul_cancel₀ _ two_ne_zero]
        have hφ_sq : (φ_τ p.1 - φ_τ p.2) ^ 2 ≤ ((L : ℝ) / τ) ^ 2 * ‖p.1 - p.2‖ ^ 2 := by
          rw [← sq_abs (φ_τ p.1 - φ_τ p.2), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hlip_bd 2
        have hQ_sq : (Q p.2) ^ 2 ≤ C₁ ^ 2 * (τ / 2) ^ (-2 * α) := by
          rw [← sq_abs (Q p.2)]
          calc |Q p.2| ^ 2 ≤ (C₁ * (τ / 2) ^ (-α)) ^ 2 :=
                pow_le_pow_left₀ (abs_nonneg _) hQ2_bd 2
            _ = C₁ ^ 2 * (τ / 2) ^ (-2 * α) := by
                rw [mul_pow, ← Real.rpow_natCast ((τ / 2) ^ (-α)) 2,
                  ← Real.rpow_mul (by positivity), Nat.cast_ofNat]; ring_nf
        have hmul_num : (φ_τ p.1 - φ_τ p.2) ^ 2 * (Q p.2) ^ 2 ≤
            ((L : ℝ) / τ) ^ 2 * ‖p.1 - p.2‖ ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α)) :=
          mul_le_mul hφ_sq hQ_sq (sq_nonneg _) (by positivity)
        calc ((φ_τ p.1 - φ_τ p.2) ^ 2 * (Q p.2) ^ 2) / ‖p.1 - p.2‖ ^ α
            ≤ (((L : ℝ) / τ) ^ 2 * ‖p.1 - p.2‖ ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α))) /
                ‖p.1 - p.2‖ ^ α :=
              div_le_div_of_nonneg_right hmul_num (Real.rpow_nonneg hnp.le _)
          _ = ((L : ℝ) / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α)) *
                (‖p.1 - p.2‖ ^ 2 / ‖p.1 - p.2‖ ^ α) := by ring
          _ = ((L : ℝ) / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α)) * ‖p.1 - p.2‖ ^ (2 - α) := by
              rw [← Real.rpow_two ‖p.1 - p.2‖, ← Real.rpow_sub hnp]
    · simp only [hp, ↓reduceIte, zero_pow two_ne_zero]; positivity
  have hb_near_memLp : MemLp b_near 2 (volume.prod volume) := by
    rw [memLp_two_iff_integrable_sq hb_near_meas]
    exact (hnear_ker.1.const_mul (((L : ℝ) / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α)))).mono'
      (hb_near_meas.pow 2) (hb_near_sq_ae.mono fun p hp ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hp)
  have hb_near_sq_int_le : (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume)) ≤
      K_b * τ ^ (-N - 6 * s) := by
    have hint_le : (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume)) ≤
        (((L : ℝ) / τ) ^ 2 * (C₁ ^ 2 * (τ / 2) ^ (-2 * α))) *
          ∫ p : E × E, k_near p ∂(volume.prod volume) := by
      rw [← integral_const_mul]
      exact integral_mono_ae ((memLp_two_iff_integrable_sq hb_near_meas).mp hb_near_memLp)
        (hnear_ker.1.const_mul _) hb_near_sq_ae
    exact hint_le.trans (near_sq_integral_bound hτ_pos rfl rfl hnear_ker.2)
  have hcross_int_le : (∫ p : E × E, 2 * (a_Q p * b_near p) ∂(volume.prod volume)) ≤
      (C_cross / 2) * τ ^ (-(4 * s)) := by
    have hcs : (∫ p : E × E, a_Q p * b_near p ∂(volume.prod volume)) ≤
        Real.sqrt (∫ p : E × E, (a_Q p) ^ 2 ∂(volume.prod volume)) *
          Real.sqrt (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume)) := by
      have ha_nn : 0 ≤ᵐ[volume.prod volume] a_Q := .of_forall fun p ↦
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)
      have hb_nn : 0 ≤ᵐ[volume.prod volume] b_near := .of_forall fun p ↦ by
        dsimp only [b_near]; split_ifs <;> positivity
      have hho := MeasureTheory.integral_mul_le_Lp_mul_Lq_of_nonneg
        Real.HolderConjugate.two_two ha_nn hb_nn
        (by simpa using ha_Q_memLp) (by simpa using hb_near_memLp)
      simpa only [Real.rpow_two, one_div, Real.sqrt_eq_rpow] using hho
    have ha_eq :
        (∫ p : E × E, (a_Q p) ^ 2 ∂(volume.prod volume)) = 2 / c_cos * Q.fracSeminormSq := by
      simp_rw [ha_Q_sq]
      rw [fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs₁ Q]
      change _ = 2 / c_cos * ((c_cos / 2) * _)
      field_simp [hc_cos.ne']
      rfl
    have hτ_cmp : τ ^ ((-N - 6 * s) / 2) ≤ τ ^ (-(4 * s)) :=
      Real.rpow_le_rpow_of_exponent_le hτ_ge1 (by linarith)
    have hb_sqrt : Real.sqrt (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume)) ≤
        Real.sqrt K_b * τ ^ ((-N - 6 * s) / 2) := by
      calc Real.sqrt (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume))
          ≤ Real.sqrt (K_b * τ ^ (-N - 6 * s)) := Real.sqrt_le_sqrt hb_near_sq_int_le
        _ = Real.sqrt K_b * Real.sqrt (τ ^ (-N - 6 * s)) := Real.sqrt_mul hK_b_nn _
        _ = Real.sqrt K_b * τ ^ ((-N - 6 * s) / 2) := by
            rw [Real.sqrt_eq_rpow (τ ^ (-N - 6 * s)), ← Real.rpow_mul hτ_pos.le, mul_one_div]
    rw [integral_const_mul]
    calc 2 * ∫ p : E × E, a_Q p * b_near p ∂(volume.prod volume)
        ≤ 2 * (Real.sqrt (∫ p : E × E, (a_Q p) ^ 2 ∂(volume.prod volume)) *
            Real.sqrt (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume))) := by gcongr
      _ ≤ 2 * (Real.sqrt (2 / c_cos * Q.fracSeminormSq) *
            (Real.sqrt K_b * τ ^ ((-N - 6 * s) / 2))) := by
          rw [ha_eq]
          gcongr
      _ ≤ 2 * (Real.sqrt (2 / c_cos * Q.fracSeminormSq) *
            (Real.sqrt K_b * τ ^ (-(4 * s)))) := by gcongr
      _ = (C_cross / 2) * τ ^ (-(4 * s)) := by dsimp only [C_cross]; ring
  set R_pt : E × E → ℝ := fun p ↦
    K_far_coeff * k_far p + K_far_coeff * k_far p.swap +
      (4 * C₁ ^ 2 * τ ^ (-2 * α)) * k_mid p +
      (4 * C₁ ^ 2 * τ ^ (-2 * α)) * k_mid p.swap +
      (b_near p) ^ 2 + (b_near p.swap) ^ 2 +
      2 * (a_Q p * b_near p) + 2 * (a_Q p * b_near p.swap)
  have hk_far_swap_int : Integrable (fun p : E × E ↦ k_far p.swap) (volume.prod volume) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hfar_ker.1
  have hk_mid_swap_int : Integrable (fun p : E × E ↦ k_mid p.swap) (volume.prod volume) :=
    (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr hmid_ker.1
  have hb_near_swap_memLp : MemLp (fun p : E × E ↦ b_near p.swap) 2 (volume.prod volume) := by
    have hmeas : AEStronglyMeasurable (fun p : E × E ↦ b_near p.swap) (volume.prod volume) :=
      hb_near_memLp.aestronglyMeasurable.comp_quasiMeasurePreserving
        Measure.measurePreserving_swap.quasiMeasurePreserving
    rw [memLp_two_iff_integrable_sq hmeas]
    exact (Measure.measurePreserving_swap.integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding).mpr
      ((memLp_two_iff_integrable_sq hb_near_meas).mp hb_near_memLp)
  have hR_pt_int : Integrable R_pt (volume.prod volume) :=
    (((((((hfar_ker.1.const_mul K_far_coeff).add
      (hk_far_swap_int.const_mul K_far_coeff)).add
      (hmid_ker.1.const_mul _)).add
      (hk_mid_swap_int.const_mul _)).add
      ((memLp_two_iff_integrable_sq hb_near_meas).mp hb_near_memLp)).add
      ((memLp_two_iff_integrable_sq hb_near_swap_memLp.aestronglyMeasurable).mp
        hb_near_swap_memLp)).add
      ((ha_Q_memLp.integrable_mul hb_near_memLp).const_mul 2)).add
      ((ha_Q_memLp.integrable_mul hb_near_swap_memLp).const_mul 2)
  have hpt_main : ∀ᵐ p : E × E ∂(volume.prod volume),
      (Q_τ p.1 - Q_τ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α ≤
        (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α + R_pt p := by
    filter_upwards [hprod_Qτ, hprod_M, hprod_C₁, ae_prod_ne_cutoff] with
      p ⟨hQ1_eq, hQ2_eq⟩ ⟨hM1, hM2⟩ ⟨hC1, hC2⟩ hne
    have hnp : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hden_pos : 0 < ‖p.1 - p.2‖ ^ α := Real.rpow_pos_of_pos hnp _
    have hk_far_nn : 0 ≤ k_far p := by dsimp only [k_far]; split_ifs <;> positivity
    have hk_far_sw_nn : 0 ≤ k_far p.swap := by dsimp only [k_far]; split_ifs <;> positivity
    have hk_mid_nn : 0 ≤ k_mid p := by dsimp only [k_mid]; split_ifs <;> positivity
    have hk_mid_sw_nn : 0 ≤ k_mid p.swap := by dsimp only [k_mid]; split_ifs <;> positivity
    have hKfc_nn : 0 ≤ K_far_coeff := by dsimp only [K_far_coeff]; positivity
    have hcross_nn : 0 ≤ 2 * (a_Q p * b_near p) := by
      dsimp only [a_Q, b_near]; split_ifs <;> positivity
    have hcross_sw_nn : 0 ≤ 2 * (a_Q p * b_near p.swap) := by
      dsimp only [a_Q, b_near]; split_ifs <;> positivity
    have hR_pt_nn : 0 ≤ R_pt p := by dsimp only [R_pt]; positivity
    rw [coe_apply, coe_apply, hQ1_eq, hQ2_eq]
    by_cases h12_small : ‖p.1‖ ≤ τ ∧ ‖p.2‖ ≤ τ
    · rw [hφ_τ_one p.1 h12_small.1, hφ_τ_one p.2 h12_small.2, one_mul, one_mul]; linarith
    · by_cases h12_large : 2 * τ < ‖p.1‖ ∧ 2 * τ < ‖p.2‖
      · rw [hφ_τ_zero p.1 h12_large.1, hφ_τ_zero p.2 h12_large.2, zero_mul, zero_mul, sub_zero,
          zero_pow two_ne_zero, zero_div]
        have hqnn : 0 ≤ (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α :=
          div_nonneg (sq_nonneg _) hden_pos.le
        linarith
      · by_cases hdiff : τ / 2 < ‖p.1 - p.2‖
        · by_cases h1_lt : ‖p.1‖ < τ
          · have h2_ge : τ ≤ ‖p.2‖ := by
              by_contra h2; exact h12_small ⟨h1_lt.le, (not_le.mp h2).le⟩
            have hf1 := cutoff_far_piece_le hτ_pos hτ_ge1 hα_pos hC₁_nn hφ_τ_nn hφ_τ_le hφ_τ_one
              h1_lt h2_ge hdiff hM1 hM2 hC2
            change _ ≤ _ + K_far_coeff * k_far p at hf1
            have hrem : K_far_coeff * k_far p ≤ R_pt p := by
              dsimp only [R_pt]
              linarith [mul_nonneg hKfc_nn hk_far_sw_nn,
                mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_nn,
                mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_sw_nn,
                sq_nonneg (b_near p), sq_nonneg (b_near p.swap)]
            linarith
          · by_cases h2_lt : ‖p.2‖ < τ
            · have h1_ge : τ ≤ ‖p.1‖ := le_of_not_gt h1_lt
              have hf2 := cutoff_far_piece_le hτ_pos hτ_ge1 hα_pos hC₁_nn hφ_τ_nn hφ_τ_le hφ_τ_one
                h2_lt h1_ge (by rwa [norm_sub_rev]) hM2 hM1 hC1
              have hsw1 : (φ_τ p.2 * Q p.2 - φ_τ p.1 * Q p.1) ^ 2 / ‖p.2 - p.1‖ ^ α =
                  (φ_τ p.1 * Q p.1 - φ_τ p.2 * Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α := by
                rw [norm_sub_rev, show (φ_τ p.2 * Q p.2 - φ_τ p.1 * Q p.1) ^ 2 =
                  (φ_τ p.1 * Q p.1 - φ_τ p.2 * Q p.2) ^ 2 by ring]
              have hsw2 : (Q p.2 - Q p.1) ^ 2 / ‖p.2 - p.1‖ ^ α =
                  (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α := by
                rw [norm_sub_rev, show (Q p.2 - Q p.1) ^ 2 = (Q p.1 - Q p.2) ^ 2 by ring]
              rw [hsw1, hsw2] at hf2
              change _ ≤ _ + K_far_coeff * k_far p.swap at hf2
              have hrem : K_far_coeff * k_far p.swap ≤ R_pt p := by
                dsimp only [R_pt]
                linarith [mul_nonneg hKfc_nn hk_far_nn,
                  mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_nn,
                  mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_sw_nn,
                  sq_nonneg (b_near p), sq_nonneg (b_near p.swap)]
              linarith
            · have h1_ge : τ ≤ ‖p.1‖ := le_of_not_gt h1_lt
              have h2_ge : τ ≤ ‖p.2‖ := le_of_not_gt h2_lt
              have hqnn : 0 ≤ (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α :=
                div_nonneg (sq_nonneg _) hden_pos.le
              by_cases h1_le2 : ‖p.1‖ ≤ 2 * τ
              · have hm1 := cutoff_mid_piece_le hτ_pos hτ_ge1 hα_pos hC₁_nn hφ_τ_bdd
                  h1_ge h2_ge h1_le2 hdiff hC1 hC2
                change _ ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p at hm1
                have hrem : 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p ≤ R_pt p := by
                  dsimp only [R_pt]
                  linarith [mul_nonneg hKfc_nn hk_far_nn, mul_nonneg hKfc_nn hk_far_sw_nn,
                    mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_sw_nn,
                    sq_nonneg (b_near p), sq_nonneg (b_near p.swap)]
                linarith
              · have h2_le2 : ‖p.2‖ ≤ 2 * τ := by
                  by_contra h2; exact h12_large ⟨lt_of_not_ge h1_le2, lt_of_not_ge h2⟩
                have hm2 := cutoff_mid_piece_le hτ_pos hτ_ge1 hα_pos hC₁_nn hφ_τ_bdd
                  h2_ge h1_ge h2_le2 (by rwa [norm_sub_rev]) hC2 hC1
                have hsw1 : (φ_τ p.2 * Q p.2 - φ_τ p.1 * Q p.1) ^ 2 / ‖p.2 - p.1‖ ^ α =
                    (φ_τ p.1 * Q p.1 - φ_τ p.2 * Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α := by
                  rw [norm_sub_rev, show (φ_τ p.2 * Q p.2 - φ_τ p.1 * Q p.1) ^ 2 =
                    (φ_τ p.1 * Q p.1 - φ_τ p.2 * Q p.2) ^ 2 by ring]
                rw [hsw1] at hm2
                change _ ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap at hm2
                have hrem : 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap ≤ R_pt p := by
                  dsimp only [R_pt]
                  linarith [mul_nonneg hKfc_nn hk_far_nn, mul_nonneg hKfc_nn hk_far_sw_nn,
                    mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_nn,
                    sq_nonneg (b_near p), sq_nonneg (b_near p.swap)]
                linarith
        · have hdiff_le : ‖p.1 - p.2‖ ≤ τ / 2 := le_of_not_gt hdiff
          obtain ⟨hp_mem, hnear_bd⟩ := cutoff_near_annulus_bound (α := α) hτ_pos
            hφ_τ_bdd h12_small h12_large hdiff_le hne (Q p.1) (Q p.2)
          have hp_in : p ∈ S_near := hp_mem
          have hb_eq : b_near p = |(φ_τ p.1 - φ_τ p.2) * Q p.2| / ‖p.1 - p.2‖ ^ (α / 2) := by
            simp [b_near, hp_in]
          change _ ≤ _ + 2 * (a_Q p * _) + _ at hnear_bd
          rw [← hb_eq] at hnear_bd
          have hrem : 2 * (a_Q p * b_near p) + b_near p ^ 2 ≤ R_pt p := by
            dsimp only [R_pt]
            linarith [mul_nonneg hKfc_nn hk_far_nn, mul_nonneg hKfc_nn hk_far_sw_nn,
              mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_nn,
              mul_nonneg (by positivity : 0 ≤ 4 * C₁ ^ 2 * τ ^ (-2 * α)) hk_mid_sw_nn,
              sq_nonneg (b_near p.swap)]
          linarith
  have hint_total : (∫ p : E × E, (Q_τ p.1 - Q_τ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
      ∂(volume.prod volume)) ≤
      (∫ p : E × E, (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α ∂(volume.prod volume)) +
        ∫ p : E × E, R_pt p ∂(volume.prod volume) := by
    rw [← integral_add hQ_int hR_pt_int]
    exact integral_mono_ae hQ_τ_int (hQ_int.add hR_pt_int) hpt_main
  have hfar_int_le : (∫ p : E × E, K_far_coeff * k_far p ∂(volume.prod volume)) ≤
      (K_far / 2) * τ ^ (-(4 * s)) := by
    rw [integral_const_mul]
    have hI_nn : 0 ≤ ∫ p : E × E, k_far p ∂(volume.prod volume) :=
      integral_nonneg fun p ↦ by dsimp only [k_far]; split_ifs <;> positivity
    exact far_integral_bound hτ_pos rfl rfl hK_far_coeff_le hI_nn hfar_ker.2 hM_nn hC₁_nn
  have hmid_int_le : (∫ p : E × E, (4 * C₁ ^ 2 * τ ^ (-2 * α)) * k_mid p ∂(volume.prod volume)) ≤
      (K_mid / 2) * τ ^ (-(4 * s)) := by
    rw [integral_const_mul]
    exact mid_integral_bound hτ_pos hτ_ge1 rfl rfl hmid_ker.2 hN_pos.le hω_pos.le hs₀ hNs
  have hb_near_sq_le_4s : (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume)) ≤
      (C_near_sq / 2) * τ ^ (-(4 * s)) := by
    have hτ_cmp : τ ^ (-N - 6 * s) ≤ τ ^ (-(4 * s)) :=
      Real.rpow_le_rpow_of_exponent_le hτ_ge1 (by linarith)
    calc (∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume))
        ≤ K_b * τ ^ (-N - 6 * s) := hb_near_sq_int_le
      _ ≤ K_b * τ ^ (-(4 * s)) := mul_le_mul_of_nonneg_left hτ_cmp hK_b_nn
      _ = (C_near_sq / 2) * τ ^ (-(4 * s)) := by dsimp only [C_near_sq]; ring
  have ha_swap : ∀ p : E × E, a_Q p = a_Q p.swap := fun p ↦ by
    dsimp only [a_Q, Prod.swap]; rw [norm_sub_rev p.2 p.1, abs_sub_comm (Q p.2) (Q p.1)]
  have hcross_swap_eq : (∫ p : E × E, 2 * (a_Q p * b_near p.swap) ∂(volume.prod volume)) =
      ∫ p : E × E, 2 * (a_Q p * b_near p) ∂(volume.prod volume) := by
    have heq : (fun p : E × E ↦ 2 * (a_Q p * b_near p.swap)) =
        fun p : E × E ↦ (fun q : E × E ↦ 2 * (a_Q q * b_near q)) p.swap := by
      funext p; dsimp only; rw [ha_swap p]
    rw [heq]
    exact Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (fun q : E × E ↦ 2 * (a_Q q * b_near q))
  have hfar_swap_eq : (∫ p : E × E, K_far_coeff * k_far p.swap ∂(volume.prod volume)) =
      ∫ p : E × E, K_far_coeff * k_far p ∂(volume.prod volume) :=
    Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (fun p ↦ K_far_coeff * k_far p)
  have hmid_swap_eq :
      (∫ p : E × E, (4 * C₁ ^ 2 * τ ^ (-2 * α)) * k_mid p.swap ∂(volume.prod volume)) =
        ∫ p : E × E, (4 * C₁ ^ 2 * τ ^ (-2 * α)) * k_mid p ∂(volume.prod volume) :=
    Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (fun p ↦ (4 * C₁ ^ 2 * τ ^ (-2 * α)) * k_mid p)
  have hb_swap_eq : (∫ p : E × E, (b_near p.swap) ^ 2 ∂(volume.prod volume)) =
      ∫ p : E × E, (b_near p) ^ 2 ∂(volume.prod volume) :=
    Measure.measurePreserving_swap.integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (fun p ↦ (b_near p) ^ 2)
  have hR_pt_le : (∫ p : E × E, R_pt p ∂(volume.prod volume)) ≤
      (K_far + K_mid + C_near_sq + C_cross) * τ ^ (-(4 * s)) := by
    have h1 := hfar_ker.1.const_mul K_far_coeff
    have h2 := hk_far_swap_int.const_mul K_far_coeff
    have h3 := hmid_ker.1.const_mul (4 * C₁ ^ 2 * τ ^ (-2 * α))
    have h4 := hk_mid_swap_int.const_mul (4 * C₁ ^ 2 * τ ^ (-2 * α))
    have h5 := (memLp_two_iff_integrable_sq hb_near_meas).mp hb_near_memLp
    have h6 := (memLp_two_iff_integrable_sq hb_near_swap_memLp.aestronglyMeasurable).mp
      hb_near_swap_memLp
    have h7 : Integrable (fun p : E × E ↦ 2 * (a_Q p * b_near p)) (volume.prod volume) :=
      (ha_Q_memLp.integrable_mul hb_near_memLp).const_mul 2
    have h8 : Integrable (fun p : E × E ↦ 2 * (a_Q p * b_near p.swap)) (volume.prod volume) :=
      (ha_Q_memLp.integrable_mul hb_near_swap_memLp).const_mul 2
    have hR1 : (∫ p : E × E, ((K_far_coeff * k_far p + K_far_coeff * k_far p.swap) +
          (4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p +
          4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap)) +
          ((b_near p ^ 2 + b_near p.swap ^ 2) +
          (2 * (a_Q p * b_near p) + 2 * (a_Q p * b_near p.swap))) ∂(volume.prod volume)) =
        ((∫ p : E × E, K_far_coeff * k_far p ∂(volume.prod volume)) +
          (∫ p : E × E, K_far_coeff * k_far p.swap ∂(volume.prod volume))) +
        ((∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p ∂(volume.prod volume)) +
          (∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap ∂(volume.prod volume))) +
        (((∫ p : E × E, b_near p ^ 2 ∂(volume.prod volume)) +
          (∫ p : E × E, b_near p.swap ^ 2 ∂(volume.prod volume))) +
        ((∫ p : E × E, 2 * (a_Q p * b_near p) ∂(volume.prod volume)) +
          (∫ p : E × E, 2 * (a_Q p * b_near p.swap) ∂(volume.prod volume)))) := by
      have h12 :
          (∫ p : E × E, K_far_coeff * k_far p + K_far_coeff * k_far p.swap ∂(volume.prod volume)) =
          (∫ p : E × E, K_far_coeff * k_far p ∂(volume.prod volume)) +
            ∫ p : E × E, K_far_coeff * k_far p.swap ∂(volume.prod volume) := integral_add h1 h2
      have h34 : (∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p +
            4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap ∂(volume.prod volume)) =
          (∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p ∂(volume.prod volume)) +
            ∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap ∂(volume.prod volume) :=
        integral_add h3 h4
      have h56 : (∫ p : E × E, b_near p ^ 2 + b_near p.swap ^ 2 ∂(volume.prod volume)) =
          (∫ p : E × E, b_near p ^ 2 ∂(volume.prod volume)) +
            ∫ p : E × E, b_near p.swap ^ 2 ∂(volume.prod volume) := integral_add h5 h6
      have h78 : (∫ p : E × E, 2 * (a_Q p * b_near p) +
            2 * (a_Q p * b_near p.swap) ∂(volume.prod volume)) =
          (∫ p : E × E, 2 * (a_Q p * b_near p) ∂(volume.prod volume)) +
            ∫ p : E × E, 2 * (a_Q p * b_near p.swap) ∂(volume.prod volume) := integral_add h7 h8
      have h1234 : (∫ p : E × E, (K_far_coeff * k_far p + K_far_coeff * k_far p.swap) +
            (4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p +
            4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap) ∂(volume.prod volume)) =
          ((∫ p : E × E, K_far_coeff * k_far p ∂(volume.prod volume)) +
            ∫ p : E × E, K_far_coeff * k_far p.swap ∂(volume.prod volume)) +
          ((∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p ∂(volume.prod volume)) +
            ∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap ∂(volume.prod volume)) := by
        exact (integral_add (h1.add h2) (h3.add h4)).trans (congrArg₂ (· + ·) h12 h34)
      have h5678 : (∫ p : E × E, (b_near p ^ 2 + b_near p.swap ^ 2) +
            (2 * (a_Q p * b_near p) + 2 * (a_Q p * b_near p.swap)) ∂(volume.prod volume)) =
          ((∫ p : E × E, b_near p ^ 2 ∂(volume.prod volume)) +
            ∫ p : E × E, b_near p.swap ^ 2 ∂(volume.prod volume)) +
          ((∫ p : E × E, 2 * (a_Q p * b_near p) ∂(volume.prod volume)) +
            ∫ p : E × E, 2 * (a_Q p * b_near p.swap) ∂(volume.prod volume)) := by
        exact (integral_add (h5.add h6) (h7.add h8)).trans (congrArg₂ (· + ·) h56 h78)
      exact (integral_add ((h1.add h2).add (h3.add h4)) ((h5.add h6).add (h7.add h8))).trans
        (congrArg₂ (· + ·) h1234 h5678)
    have hR_eq : (∫ p : E × E, R_pt p ∂(volume.prod volume)) =
        ((∫ p : E × E, K_far_coeff * k_far p ∂(volume.prod volume)) +
          (∫ p : E × E, K_far_coeff * k_far p.swap ∂(volume.prod volume))) +
        ((∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p ∂(volume.prod volume)) +
          (∫ p : E × E, 4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap ∂(volume.prod volume))) +
        (((∫ p : E × E, b_near p ^ 2 ∂(volume.prod volume)) +
          (∫ p : E × E, b_near p.swap ^ 2 ∂(volume.prod volume))) +
        ((∫ p : E × E, 2 * (a_Q p * b_near p) ∂(volume.prod volume)) +
          (∫ p : E × E, 2 * (a_Q p * b_near p.swap) ∂(volume.prod volume)))) := by
      calc (∫ p : E × E, R_pt p ∂(volume.prod volume))
          = (∫ p : E × E, ((K_far_coeff * k_far p + K_far_coeff * k_far p.swap) +
              (4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p +
              4 * C₁ ^ 2 * τ ^ (-2 * α) * k_mid p.swap)) +
              ((b_near p ^ 2 + b_near p.swap ^ 2) +
              (2 * (a_Q p * b_near p) + 2 * (a_Q p * b_near p.swap))) ∂(volume.prod volume)) := by
            congr 1; funext p; dsimp only [R_pt]; ring
        _ = _ := hR1
    rw [hR_eq, hfar_swap_eq, hmid_swap_eq, hb_swap_eq, hcross_swap_eq]
    linarith
  have hfinal_mul : (c_cos / 2) * ∫ p : E × E, (Q_τ p.1 - Q_τ p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
      ∂(volume.prod volume) ≤
      (c_cos / 2) * ((∫ p : E × E, (Q p.1 - Q p.2) ^ 2 / ‖p.1 - p.2‖ ^ α
        ∂(volume.prod volume)) + (K_far + K_mid + C_near_sq + C_cross) * τ ^ (-(4 * s))) :=
    mul_le_mul_of_nonneg_left (hint_total.trans (add_le_add_right hR_pt_le _)) (by positivity)
  refine hfinal_mul.trans_eq ?_
  dsimp only [C]
  ring

end PolynomialDecayLocalization

end TauCeti.RealFracSobolev
