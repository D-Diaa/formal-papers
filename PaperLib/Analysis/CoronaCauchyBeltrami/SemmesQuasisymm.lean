module

public import PaperLib.Analysis.CoronaCauchyBeltrami.SemmesArea

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Weak Quasisymmetry and Real-Axis Distortion of Global Planar Quasiconformal Maps

This module builds on `SemmesArea` to prove:

- Elementary annular logarithmic potential regularity and dyadic-ring Dirichlet energy bound.
- Weak `1`-quasisymmetry of every global analytic `K`-quasiconformal homeomorphism
  `ρ : ℂ ≃ₜ ℂ`: `∃ H ≥ 1, ∀ a b c, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖`.
- Two-sided real-axis distortion bounds, distance comparison to subsets `E ⊆ ρ(ℝ)`, and image-area
  upper bounds for axis-parallel squares under weakly quasisymmetric maps that are bi-Lipschitz
  on `ℝ`.
-/

@[expose] public section

namespace Complex

open PaperLib.Complex

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate ENNReal Topology

section AnnularLogPotential

/-- Clamped radial logarithmic potential on the annulus `R < ‖w - w₀‖ < d`:
equals `0` on `closedBall w₀ R`, equals `1` outside `ball w₀ d`, and is globally Lipschitz. -/
private noncomputable def annularLogPotential (w₀ : ℂ) (R d : ℝ) (w : ℂ) : ℝ :=
  max 0 (min 1 (Real.log (max R ‖w - w₀‖ / R) / Real.log (d / R)))

private lemma annularLogPotential_nonneg (w₀ : ℂ) (R d : ℝ) (w : ℂ) :
    0 ≤ annularLogPotential w₀ R d w := le_max_left _ _

private lemma annularLogPotential_le_one (w₀ : ℂ) (R d : ℝ) (w : ℂ) :
    annularLogPotential w₀ R d w ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma annularLogPotential_eq_zero {w₀ : ℂ} {R d : ℝ} (hR : 0 < R) {w : ℂ}
    (hw : ‖w - w₀‖ ≤ R) : annularLogPotential w₀ R d w = 0 := by
  simp [annularLogPotential, max_eq_left hw, div_self hR.ne']

private lemma annularLogPotential_eq_one {w₀ : ℂ} {R d : ℝ} (hR : 0 < R) (hRd : R < d) {w : ℂ}
    (hw : d ≤ ‖w - w₀‖) : annularLogPotential w₀ R d w = 1 := by
  have hlog_pos : 0 < Real.log (d / R) := Real.log_pos ((one_lt_div hR).mpr hRd)
  have hle : 1 ≤ Real.log (max R ‖w - w₀‖ / R) / Real.log (d / R) := by
    rw [one_le_div hlog_pos]
    refine Real.log_le_log (div_pos (hR.trans hRd) hR) ?_
    exact div_le_div_of_nonneg_right (le_trans hw (le_max_right _ _)) hR.le
  simp [annularLogPotential, min_eq_left hle]

private lemma abs_max_left_sub_le (c x y : ℝ) : |max c x - max c y| ≤ |x - y| := by
  rw [max_comm c x, max_comm c y]
  exact abs_max_sub_max_le_abs x y c

private lemma abs_min_left_sub_le (c x y : ℝ) : |min c x - min c y| ≤ |x - y| := by
  have hmin : ∀ a b : ℝ, min a b = -max (-a) (-b) := fun a b ↦ by
    rcases le_total a b with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [hmin c x, hmin c y, neg_sub_neg, abs_sub_comm]
  simpa only [neg_sub_neg, abs_sub_comm] using abs_max_left_sub_le (-c) (-x) (-y)

private lemma lipschitzWith_annularLogPotential {w₀ : ℂ} {R d : ℝ} (hR : 0 < R) (hRd : R < d) :
    ∃ L : NNReal, LipschitzWith L (annularLogPotential w₀ R d) := by
  have hlog_pos : 0 < Real.log (d / R) := Real.log_pos ((one_lt_div hR).mpr hRd)
  set C : ℝ := (R * Real.log (d / R))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (mul_nonneg hR.le hlog_pos.le)
  refine ⟨⟨C, hC⟩, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
  set r₁ := max R ‖w₁ - w₀‖
  set r₂ := max R ‖w₂ - w₀‖
  have hr₁ : R ≤ r₁ := le_max_left _ _
  have hr₂ : R ≤ r₂ := le_max_left _ _
  have hstep1 : |annularLogPotential w₀ R d w₁ - annularLogPotential w₀ R d w₂| ≤
      |Real.log (r₁ / R) / Real.log (d / R) - Real.log (r₂ / R) / Real.log (d / R)| :=
    (abs_max_left_sub_le 0 _ _).trans (abs_min_left_sub_le 1 _ _)
  have hlog_lip : |Real.log r₁ - Real.log r₂| ≤ R⁻¹ * |r₁ - r₂| := by
    have hlog_on : LipschitzOnWith ⟨R⁻¹, inv_nonneg.mpr hR.le⟩ Real.log (Ici R) := by
      refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (fun x hx ↦ ?_) (fun x hx ↦ ?_)
        (convex_Ici R)
      · exact Real.differentiableAt_log (hR.trans_le hx).ne'
      · rw [Real.deriv_log]
        change ‖x⁻¹‖ ≤ R⁻¹
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (hR.le.trans hx))]
        exact inv_anti₀ hR hx
    have h := hlog_on.dist_le_mul r₁ hr₁ r₂ hr₂
    rw [Real.dist_eq, Real.dist_eq] at h
    exact h
  have hdiv_sub : Real.log (r₁ / R) - Real.log (r₂ / R) = Real.log r₁ - Real.log r₂ := by
    rw [Real.log_div (hR.trans_le hr₁).ne' hR.ne', Real.log_div (hR.trans_le hr₂).ne' hR.ne']
    ring
  have hrmax : |r₁ - r₂| ≤ ‖w₁ - w₂‖ := by
    calc
      |max R ‖w₁ - w₀‖ - max R ‖w₂ - w₀‖| ≤ |‖w₁ - w₀‖ - ‖w₂ - w₀‖| :=
        abs_max_left_sub_le R _ _
      _ ≤ ‖(w₁ - w₀) - (w₂ - w₀)‖ := abs_norm_sub_norm_le _ _
      _ = ‖w₁ - w₂‖ := by rw [sub_sub_sub_cancel_right]
  rw [Real.dist_eq, dist_eq_norm]
  calc
    |annularLogPotential w₀ R d w₁ - annularLogPotential w₀ R d w₂|
        ≤ |Real.log (r₁ / R) / Real.log (d / R) - Real.log (r₂ / R) / Real.log (d / R)| := hstep1
    _ = |Real.log (r₁ / R) - Real.log (r₂ / R)| / Real.log (d / R) := by
      rw [← sub_div, abs_div, abs_of_pos hlog_pos]
    _ = |Real.log r₁ - Real.log r₂| / Real.log (d / R) := by rw [hdiv_sub]
    _ ≤ (R⁻¹ * |r₁ - r₂|) / Real.log (d / R) :=
      div_le_div_of_nonneg_right hlog_lip hlog_pos.le
    _ ≤ (R⁻¹ * ‖w₁ - w₂‖) / Real.log (d / R) :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hrmax (inv_nonneg.mpr hR.le))
        hlog_pos.le
    _ = C * ‖w₁ - w₂‖ := by simp only [C]; field_simp [hR.ne', hlog_pos.ne']

/-- Off the two boundary circles `sphere w₀ R ∪ sphere w₀ d`, `annularLogPotential w₀ R d` is
`ℝ`-differentiable with gradient norm bounded by `(log (d / R) * ‖w - w₀‖)⁻¹` on the annulus and
`0` outside it. -/
private lemma differentiableAt_and_norm_fderiv_annularLogPotential {w₀ : ℂ} {R d : ℝ}
    (hR : 0 < R) (hRd : R < d) {w : ℂ} (hwR : ‖w - w₀‖ ≠ R) (hwd : ‖w - w₀‖ ≠ d) :
    DifferentiableAt ℝ (annularLogPotential w₀ R d) w ∧
      ‖fderiv ℝ (annularLogPotential w₀ R d) w‖ ≤
        if R < ‖w - w₀‖ ∧ ‖w - w₀‖ < d then (Real.log (d / R) * ‖w - w₀‖)⁻¹ else 0 := by
  have hlog_pos : 0 < Real.log (d / R) := Real.log_pos ((one_lt_div hR).mpr hRd)
  by_cases hltR : ‖w - w₀‖ < R
  · have hev : annularLogPotential w₀ R d =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
      filter_upwards [isOpen_ball.mem_nhds (show w ∈ ball w₀ R by simpa [dist_eq_norm] using hltR)]
        with z hz
      have hlt : ‖z - w₀‖ < R := by simpa [mem_ball, dist_eq_norm] using hz
      exact annularLogPotential_eq_zero hR hlt.le
    have hnd : ¬ (R < ‖w - w₀‖ ∧ ‖w - w₀‖ < d) := fun h ↦ not_lt_of_gt hltR h.1
    rw [ite_eq_right_iff.mpr (fun h ↦ (hnd h).elim), hev.fderiv_eq, fderiv_const_apply]
    exact ⟨(differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq hev, by simp⟩
  · have hgtR : R < ‖w - w₀‖ := lt_of_le_of_ne (not_lt.mp hltR) hwR.symm
    by_cases hltd : ‖w - w₀‖ < d
    · have hann_open : IsOpen {z : ℂ | R < ‖z - w₀‖ ∧ ‖z - w₀‖ < d} :=
        (isOpen_lt continuous_const
            (continuous_norm.comp (continuous_id.sub continuous_const))).inter
          (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const)
      have hev : annularLogPotential w₀ R d =ᶠ[𝓝 w]
          fun z ↦ (Real.log (‖z - w₀‖ ^ 2) / 2 - Real.log R) / Real.log (d / R) := by
        filter_upwards [hann_open.mem_nhds ⟨hgtR, hltd⟩] with z ⟨hzR, hzd⟩
        have hz_pos : 0 < ‖z - w₀‖ := hR.trans hzR
        have hval0 : 0 ≤ Real.log (‖z - w₀‖ / R) / Real.log (d / R) :=
          div_nonneg (Real.log_nonneg ((one_le_div hR).mpr hzR.le)) hlog_pos.le
        have hval1 : Real.log (‖z - w₀‖ / R) / Real.log (d / R) ≤ 1 := by
          rw [div_le_one hlog_pos]
          exact Real.log_le_log (div_pos hz_pos hR) (div_le_div_of_nonneg_right hzd.le hR.le)
        rw [annularLogPotential, max_eq_right hzR.le, min_eq_right hval1, max_eq_right hval0,
          Real.log_div hz_pos.ne' hR.ne', Real.log_pow]
        ring
      have hsq : HasFDerivAt (fun z : ℂ ↦ ‖z - w₀‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (w - w₀)) w := by
        refine (((hasFDerivAt_id w).sub_const w₀).norm_sq).congr_fderiv ?_
        ext v
        simp [two_smul]
      have hsq_pos : 0 < ‖w - w₀‖ ^ 2 := sq_pos_of_pos (hR.trans hgtR)
      have hlog_sq : HasFDerivAt (fun z : ℂ ↦ Real.log (‖z - w₀‖ ^ 2))
          ((‖w - w₀‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (w - w₀))) w := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_log hsq_pos.ne').comp_hasFDerivAt w hsq
      have hlin : HasFDerivAt
          (fun z : ℂ ↦ (Real.log (‖z - w₀‖ ^ 2) / 2 - Real.log R) / Real.log (d / R))
          ((Real.log (d / R))⁻¹ • ((2 : ℝ)⁻¹ •
            ((‖w - w₀‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (w - w₀))))) w := by
        simpa [div_eq_inv_mul, smul_eq_mul] using
          ((hlog_sq.const_mul (2 : ℝ)⁻¹).sub_const (Real.log R)).const_mul (Real.log (d / R))⁻¹
      have hfd : HasFDerivAt (annularLogPotential w₀ R d)
          ((Real.log (d / R))⁻¹ • ((2 : ℝ)⁻¹ •
            ((‖w - w₀‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (w - w₀))))) w :=
        hlin.congr_of_eventuallyEq hev
      refine ⟨hfd.differentiableAt, ?_⟩
      rw [ite_eq_left_iff.mpr (fun h ↦ (h ⟨hgtR, hltd⟩).elim), hfd.fderiv]
      have hw_pos : 0 < ‖w - w₀‖ := hR.trans hgtR
      refine le_of_eq ?_
      calc
        ‖(Real.log (d / R))⁻¹ • ((2 : ℝ)⁻¹ •
            ((‖w - w₀‖ ^ 2)⁻¹ • ((2 : ℝ) • innerSL ℝ (w - w₀))))‖
            = (Real.log (d / R))⁻¹ * ((2 : ℝ)⁻¹ *
              ((‖w - w₀‖ ^ 2)⁻¹ * (2 * ‖innerSL ℝ (w - w₀)‖))) := by
          simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlog_pos.le),
            Real.norm_of_nonneg (inv_nonneg.mpr (by norm_num : (0 : ℝ) ≤ 2)),
            Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _)),
            Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        _ = (Real.log (d / R))⁻¹ * ((2 : ℝ)⁻¹ * ((‖w - w₀‖ ^ 2)⁻¹ * (2 * ‖w - w₀‖))) := by
          rw [innerSL_apply_norm]
        _ = (Real.log (d / R) * ‖w - w₀‖)⁻¹ := by
          field_simp [hlog_pos.ne', hw_pos.ne']
    · have hgtd : d < ‖w - w₀‖ := lt_of_le_of_ne (not_lt.mp hltd) hwd.symm
      have hev : annularLogPotential w₀ R d =ᶠ[𝓝 w] fun _ ↦ (1 : ℝ) := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds
            (show w ∈ (closedBall w₀ d)ᶜ by simpa [dist_eq_norm] using hgtd)] with z hz
        have hgt : d < ‖z - w₀‖ := by simpa [mem_compl_iff, mem_closedBall, dist_eq_norm] using hz
        exact annularLogPotential_eq_one hR hRd hgt.le
      have hnd : ¬ (R < ‖w - w₀‖ ∧ ‖w - w₀‖ < d) := fun h ↦ not_lt_of_gt hgtd h.2
      rw [ite_eq_right_iff.mpr (fun h ↦ (hnd h).elim), hev.fderiv_eq, fderiv_const_apply]
      exact ⟨(differentiableAt_const (1 : ℝ)).congr_of_eventuallyEq hev, by simp⟩

/-- Dyadic-shell existence: if `R < t < R * 2 ^ N` with `R > 0`, there exists `k < N` with
`R * 2 ^ k < t ≤ R * 2 ^ (k + 1)`. -/
private lemma exists_dyadic_shell {R t : ℝ} (hR : 0 < R) (ht : R < t) :
    ∀ N : ℕ, t < R * (2 : ℝ) ^ N →
      ∃ k < N, R * (2 : ℝ) ^ k < t ∧ t ≤ R * (2 : ℝ) ^ (k + 1) := by
  intro N
  induction N with
  | zero =>
    intro h
    simp only [pow_zero, mul_one] at h
    linarith
  | succ m ih =>
    intro hlt
    by_cases hle : t ≤ R * (2 : ℝ) ^ m
    · by_cases hltm : t < R * (2 : ℝ) ^ m
      · obtain ⟨k, hkm, hk1, hk2⟩ := ih hltm
        exact ⟨k, Nat.lt_succ_of_lt hkm, hk1, hk2⟩
      · have heq : t = R * (2 : ℝ) ^ m := le_antisymm hle (not_lt.mp hltm)
        cases m with
        | zero => simp only [pow_zero, mul_one] at heq; linarith
        | succ m' =>
          refine ⟨m', Nat.lt_succ_of_lt (Nat.lt_succ_self m'), ?_, by rw [heq]⟩
          rw [heq, pow_succ]
          nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) m']
    · exact ⟨m, Nat.lt_succ_self m, not_le.mp hle, hlt.le⟩

/-- Elementary dyadic-ring energy bound for the annular logarithmic potential:
when `2 * R < d`, `∫⁻ w, ofReal (‖Df(w)‖^2) ≤ ofReal ((8 * π / log 2) / log (d / R))`. -/
private lemma lintegral_norm_fderiv_sq_annularLogPotential_le {w₀ : ℂ} {R d : ℝ}
    (hR : 0 < R) (h2Rd : 2 * R < d) :
    ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ (annularLogPotential w₀ R d) w‖ ^ 2) ∂volume ≤
      ENNReal.ofReal ((8 * Real.pi / Real.log 2) / Real.log (d / R)) := by
  have hRd : R < d := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_gt : Real.log 2 < Real.log (d / R) :=
    Real.log_lt_log (by norm_num) ((lt_div_iff₀ hR).mpr h2Rd)
  have hlog_pos : 0 < Real.log (d / R) := hlog2.trans hlog_gt
  set A : Set ℂ := {w : ℂ | R < ‖w - w₀‖ ∧ ‖w - w₀‖ < d}
  have hA_meas : MeasurableSet A :=
    ((isOpen_lt continuous_const (continuous_norm.comp (continuous_id.sub continuous_const))).inter
      (isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const))
        continuous_const)).measurableSet
  set N : ℕ := Nat.ceil (Real.log (d / R) / Real.log 2)
  have hN_ge : Real.log (d / R) / Real.log 2 ≤ (N : ℝ) := Nat.le_ceil _
  have hN_le : (N : ℝ) ≤ 2 * (Real.log (d / R) / Real.log 2) := by
    have hq_ge : 1 ≤ Real.log (d / R) / Real.log 2 := (one_le_div hlog2).mpr hlog_gt.le
    have hlt := Nat.ceil_lt_add_one (by linarith : 0 ≤ Real.log (d / R) / Real.log 2)
    linarith
  have hd_le_pow : d ≤ R * (2 : ℝ) ^ N := by
    have hlog_pow : Real.log (d / R) ≤ Real.log ((2 : ℝ) ^ N) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog2).mp hN_ge
    have hdiv_le : d / R ≤ (2 : ℝ) ^ N :=
      (Real.log_le_log_iff (div_pos (hR.trans hRd) hR) (by positivity)).mp hlog_pow
    simpa [mul_comm] using (div_le_iff₀ hR).mp hdiv_le
  let B : ℕ → Set ℂ := fun k ↦
    closedBall w₀ (R * (2 : ℝ) ^ (k + 1)) \ closedBall w₀ (R * (2 : ℝ) ^ k)
  have hA_sub : A ⊆ ⋃ k ∈ Finset.range N, B k := by
    intro w ⟨hwR, hwd⟩
    obtain ⟨k, hk_lt, hk_gt, hk_le⟩ :=
      exists_dyadic_shell hR hwR N (hwd.trans_le hd_le_pow)
    exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt,
      by simpa [B, dist_eq_norm] using ⟨hk_le, hk_gt⟩⟩
  have hring : ∀ k : ℕ,
      ∫⁻ w in B k, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume ≤ ENNReal.ofReal (4 * Real.pi) := by
    intro k
    have hpos_rk : 0 < R * (2 : ℝ) ^ k := mul_pos hR (by positivity)
    calc
      ∫⁻ w in B k, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume
          ≤ ∫⁻ _ in B k, ENNReal.ofReal (((R * (2 : ℝ) ^ k) ^ 2)⁻¹) ∂volume := by
        refine setLIntegral_mono_ae (by fun_prop) (Eventually.of_forall fun w hw ↦ ?_)
        have hgt : R * (2 : ℝ) ^ k < ‖w - w₀‖ := by
          simpa [B, dist_eq_norm, not_le] using hw.2
        exact ENNReal.ofReal_le_ofReal (inv_anti₀ (sq_pos_of_pos hpos_rk)
          (sq_le_sq' (by linarith) hgt.le))
      _ = ENNReal.ofReal (((R * (2 : ℝ) ^ k) ^ 2)⁻¹) * volume (B k) := setLIntegral_const _ _
      _ ≤ ENNReal.ofReal (((R * (2 : ℝ) ^ k) ^ 2)⁻¹) *
            volume (closedBall w₀ (R * (2 : ℝ) ^ (k + 1))) := by
        gcongr
        exact sdiff_subset
      _ = ENNReal.ofReal (4 * Real.pi) := by
        rw [Complex.volume_closedBall, ← ENNReal.ofReal_pow (by positivity),
          ENNReal.coe_nnreal_eq, NNReal.coe_real_pi,
          ← ENNReal.ofReal_mul (sq_nonneg _),
          ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
        congr 1
        have hne : R * (2 : ℝ) ^ k ≠ 0 := hpos_rk.ne'
        rw [pow_succ]
        field_simp [hne]
        ring
  have hbiUnion_le : ∀ s : Finset ℕ,
      ∫⁻ w in ⋃ k ∈ s, B k, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume ≤
        ∑ k ∈ s, ∫⁻ w in B k, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert k s hks ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert hks]
      exact (lintegral_union_le _ _ _).trans (add_le_add_right ih _)
  have hAnn : ∫⁻ w in A, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume ≤
      ENNReal.ofReal ((8 * Real.pi / Real.log 2) * Real.log (d / R)) := by
    calc
      ∫⁻ w in A, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume
          ≤ ∫⁻ w in ⋃ k ∈ Finset.range N, B k, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume :=
        lintegral_mono_set hA_sub
      _ ≤ ∑ k ∈ Finset.range N, ∫⁻ w in B k, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume :=
        hbiUnion_le (Finset.range N)
      _ ≤ ∑ _ ∈ Finset.range N, ENNReal.ofReal (4 * Real.pi) :=
        Finset.sum_le_sum fun k _ ↦ hring k
      _ = (N : ℝ≥0∞) * ENNReal.ofReal (4 * Real.pi) := by simp
      _ = ENNReal.ofReal ((N : ℝ) * (4 * Real.pi)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal ((8 * Real.pi / Real.log 2) * Real.log (d / R)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hpi : 0 ≤ 4 * Real.pi := by positivity
        have := mul_le_mul_of_nonneg_right hN_le hpi
        calc
          (N : ℝ) * (4 * Real.pi) ≤ 2 * (Real.log (d / R) / Real.log 2) * (4 * Real.pi) := this
          _ = (8 * Real.pi / Real.log 2) * Real.log (d / R) := by ring
  have hsphere : volume (sphere w₀ R ∪ sphere w₀ d) = 0 := by
    rw [measure_union_null_iff]
    exact ⟨Measure.addHaar_sphere volume w₀ R, Measure.addHaar_sphere volume w₀ d⟩
  have hpt : ∀ᵐ w ∂volume,
      ENNReal.ofReal (‖fderiv ℝ (annularLogPotential w₀ R d) w‖ ^ 2) ≤
        A.indicator (fun z ↦ ENNReal.ofReal ((Real.log (d / R)) ^ 2)⁻¹ *
          ENNReal.ofReal ((‖z - w₀‖ ^ 2)⁻¹)) w := by
    filter_upwards [compl_mem_ae_iff.mpr hsphere] with w hw
    have hwR : ‖w - w₀‖ ≠ R := fun h ↦ hw (Or.inl (by simpa [dist_eq_norm] using h))
    have hwd : ‖w - w₀‖ ≠ d := fun h ↦ hw (Or.inr (by simpa [dist_eq_norm] using h))
    have hbd := (differentiableAt_and_norm_fderiv_annularLogPotential hR hRd hwR hwd).2
    by_cases hmem : R < ‖w - w₀‖ ∧ ‖w - w₀‖ < d
    · have hwA : w ∈ A := hmem
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hmem).elim)] at hbd
      rw [indicator_of_mem hwA, ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have hsq := sq_le_sq'
        (by linarith [norm_nonneg (fderiv ℝ (annularLogPotential w₀ R d) w)]) hbd
      calc
        ‖fderiv ℝ (annularLogPotential w₀ R d) w‖ ^ 2
            ≤ ((Real.log (d / R) * ‖w - w₀‖)⁻¹) ^ 2 := hsq
        _ = (Real.log (d / R) ^ 2)⁻¹ * (‖w - w₀‖ ^ 2)⁻¹ := by
          rw [inv_pow, mul_pow, mul_inv]
    · have hwA : w ∉ A := hmem
      rw [ite_eq_right_iff.mpr (fun h ↦ (hmem h).elim)] at hbd
      rw [indicator_of_notMem hwA]
      have h0 : ‖fderiv ℝ (annularLogPotential w₀ R d) w‖ = 0 :=
        le_antisymm hbd (norm_nonneg _)
      simp [h0]
  calc
    ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ (annularLogPotential w₀ R d) w‖ ^ 2) ∂volume
        ≤ ∫⁻ w, A.indicator (fun z ↦ ENNReal.ofReal ((Real.log (d / R)) ^ 2)⁻¹ *
            ENNReal.ofReal ((‖z - w₀‖ ^ 2)⁻¹)) w ∂volume :=
      lintegral_mono_ae hpt
    _ = ∫⁻ w in A, ENNReal.ofReal ((Real.log (d / R)) ^ 2)⁻¹ *
          ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume :=
      lintegral_indicator hA_meas _
    _ = ENNReal.ofReal ((Real.log (d / R)) ^ 2)⁻¹ *
          ∫⁻ w in A, ENNReal.ofReal ((‖w - w₀‖ ^ 2)⁻¹) ∂volume :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal ((Real.log (d / R)) ^ 2)⁻¹ *
          ENNReal.ofReal ((8 * Real.pi / Real.log 2) * Real.log (d / R)) := by
      gcongr
    _ = ENNReal.ofReal ((8 * Real.pi / Real.log 2) / Real.log (d / R)) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _))]
      congr 1
      field_simp [hlog_pos.ne']

end AnnularLogPotential

section WeakQuasisymmetry

/-- Helper packaging the projection oscillation bound for a compact zero-set `S ⊆ axisSquare a ℓ`
whose `ℓ^∞`-distance image covers `[p, q]`:
`(q - p) * ∫_Q v ≤ 8 * ℓ ^ 3 * √(∫_Q ‖Dv‖ ^ 2)`. -/
private lemma mul_setIntegral_le_of_compact_zero_cover {a : ℂ} {ℓ p q : ℝ} (hℓ : 0 < ℓ)
    (hpq : p ≤ q) {v : ℂ → ℝ} (hv_cont : Continuous v) (hv0 : ∀ z, 0 ≤ v z)
    (hv_diff : ∀ᵐ z ∂volume.restrict (axisSquare a ℓ), DifferentiableAt ℝ v z)
    (hv_x : ∀ᵐ y : ℝ ∂volume.restrict (Icc (a.im - ℓ / 2) (a.im + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ v ((x : ℂ) + (y : ℂ) * I))
        (a.re - ℓ / 2) (a.re + ℓ / 2))
    (hv_y : ∀ᵐ x : ℝ ∂volume.restrict (Icc (a.re - ℓ / 2) (a.re + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ v ((x : ℂ) + (y : ℂ) * I))
        (a.im - ℓ / 2) (a.im + ℓ / 2))
    (hv_grad : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ v z‖) (axisSquare a ℓ) volume)
    {S : Set ℂ} (hS_comp : IsCompact S) (hS_sub : S ⊆ axisSquare a ℓ)
    (hS_zero : ∀ z ∈ S, v z = 0)
    (hcov : Icc p q ⊆ (fun z : ℂ ↦ max |z.re - a.re| |z.im - a.im|) '' S) :
    (q - p) * ∫ z in axisSquare a ℓ, v z ∂volume ≤
      8 * ℓ ^ 2 * ∫ z in axisSquare a ℓ, ‖fderiv ℝ v z‖ ∂volume := by
  have hI_meas : MeasurableSet (Complex.re '' S) :=
    (hS_comp.image continuous_re).isClosed.measurableSet
  have hJ_meas : MeasurableSet (Complex.im '' S) :=
    (hS_comp.image continuous_im).isClosed.measurableSet
  have hI_sub : Complex.re '' S ⊆ Icc (a.re - ℓ / 2) (a.re + ℓ / 2) := by
    rintro _ ⟨z, hzS, rfl⟩
    have h := (mem_axisSquare_iff.mp (hS_sub hzS)).1
    rw [sub_re, abs_le] at h
    exact ⟨by linarith, by linarith⟩
  have hJ_sub : Complex.im '' S ⊆ Icc (a.im - ℓ / 2) (a.im + ℓ / 2) := by
    rintro _ ⟨z, hzS, rfl⟩
    have h := (mem_axisSquare_iff.mp (hS_sub hzS)).2
    rw [sub_im, abs_le] at h
    exact ⟨by linarith, by linarith⟩
  have hI_zero : ∀ x ∈ Complex.re '' S, ∃ y ∈ Icc (a.im - ℓ / 2) (a.im + ℓ / 2),
      v ((x : ℂ) + (y : ℂ) * I) = 0 := by
    rintro _ ⟨z, hzS, rfl⟩
    refine ⟨z.im, ?_, by rw [re_add_im]; exact hS_zero z hzS⟩
    have h := (mem_axisSquare_iff.mp (hS_sub hzS)).2
    rw [sub_im, abs_le] at h
    exact ⟨by linarith, by linarith⟩
  have hJ_zero : ∀ y ∈ Complex.im '' S, ∃ x ∈ Icc (a.re - ℓ / 2) (a.re + ℓ / 2),
      v ((x : ℂ) + (y : ℂ) * I) = 0 := by
    rintro _ ⟨z, hzS, rfl⟩
    refine ⟨z.re, ?_, by rw [re_add_im]; exact hS_zero z hzS⟩
    have h := (mem_axisSquare_iff.mp (hS_sub hzS)).1
    rw [sub_re, abs_le] at h
    exact ⟨by linarith, by linarith⟩
  have h1 := mul_setIntegral_le_of_re_zero_proj hℓ hv_cont hv0 hv_diff hv_x hv_y hv_grad
    hI_meas hI_sub hI_zero
  have h2 := mul_setIntegral_le_of_im_zero_proj hℓ hv_cont hv0 hv_diff hv_x hv_y hv_grad
    hJ_meas hJ_sub hJ_zero
  have hproj := sub_le_two_mul_proj_re_add_im hpq hS_sub hcov
  have hv_nn : 0 ≤ ∫ z in axisSquare a ℓ, v z ∂volume := integral_nonneg hv0
  nlinarith

/-- **Weak `1`-quasisymmetry of global analytic `K`-quasiconformal homeomorphisms**:
every global analytic `K`-quasiconformal homeomorphism `ρ : ℂ ≃ₜ ℂ` admits a constant `H ≥ 1`
such that `‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖` for all `a, b, c ∈ ℂ`. -/
theorem exists_weakQuasisymmetric_of_qc {K : ℝ} {ρ : ℂ ≃ₜ ℂ}
    (hqc : IsQuasiconformalHomeomorphOn K ρ Set.univ Set.univ) :
    ∃ H : ℝ, 1 ≤ H ∧ ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖ := by
  set H : ℝ := max 2 (Real.exp (96 ^ 2 * K * (8 * Real.pi / Real.log 2)))
  have h1H : 1 ≤ H := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨H, h1H, fun a b c habc ↦ ?_⟩
  by_cases hab : a = b
  · subst hab
    simp [mul_nonneg (le_trans zero_le_one h1H) (norm_nonneg _)]
  have hr_pos : 0 < ‖a - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab)
  have hac_ne : a ≠ c := fun h ↦ by
    subst h
    simp only [sub_self, norm_zero] at habc
    linarith
  set r : ℝ := ‖a - b‖
  set R : ℝ := ‖ρ a - ρ c‖
  set d : ℝ := ‖ρ a - ρ b‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h ↦ hac_ne (ρ.injective h)))
  by_cases hd_le : d ≤ 2 * R
  · exact hd_le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hR_pos.le)
  push Not at hd_le
  have hRd : R < d := by linarith
  have hlog_pos : 0 < Real.log (d / R) := Real.log_pos ((one_lt_div hR_pos).mpr hRd)
  set v : ℂ → ℝ := annularLogPotential (ρ a) R d
  set u : ℂ → ℝ := v ∘ (ρ : ℂ → ℂ)
  obtain ⟨Lv, hLv⟩ := lipschitzWith_annularLogPotential (w₀ := ρ a) hR_pos hRd
  have hu_cont : Continuous u := hLv.continuous.comp ρ.continuous
  have hu0 : ∀ z, 0 ≤ u z := fun z ↦ annularLogPotential_nonneg (ρ a) R d (ρ z)
  have hu1 : ∀ z, u z ≤ 1 := fun z ↦ annularLogPotential_le_one (ρ a) R d (ρ z)
  have hnull_pre : volume (ρ ⁻¹' (sphere (ρ a) R ∪ sphere (ρ a) d)) = 0 :=
    volume_preimage_eq_zero_of_qc hqc (by
      rw [measure_union_null_iff]
      exact ⟨Measure.addHaar_sphere volume (ρ a) R, Measure.addHaar_sphere volume (ρ a) d⟩)
  have hu_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ u z ∧
      ‖fderiv ℝ u z‖ ^ 2 ≤ K * complexJacobian ρ z * ‖fderiv ℝ v (ρ z)‖ ^ 2 := by
    have hdiff := hqc.ae_differentiableAt
    have hbel := hqc.ae_norm_planarWirtingerDerivBar_le
    rw [Measure.restrict_univ] at hdiff hbel
    filter_upwards [hdiff, hbel, compl_mem_ae_iff.mpr hnull_pre] with z hz_diff hz_bel hz_ns
    have hwR : ‖ρ z - ρ a‖ ≠ R := fun h ↦ hz_ns (Or.inl (by simpa [dist_eq_norm] using h))
    have hwd : ‖ρ z - ρ a‖ ≠ d := fun h ↦ hz_ns (Or.inr (by simpa [dist_eq_norm] using h))
    have hv_diff : DifferentiableAt ℝ v (ρ z) :=
      (differentiableAt_and_norm_fderiv_annularLogPotential hR_pos hRd hwR hwd).1
    refine ⟨hv_diff.comp z hz_diff, ?_⟩
    rw [fderiv_comp z hv_diff hz_diff]
    have hop : ‖(fderiv ℝ v (ρ z)).comp (fderiv ℝ (ρ : ℂ → ℂ) z)‖ ≤
        ‖fderiv ℝ v (ρ z)‖ * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    have hsq1 : ‖(fderiv ℝ v (ρ z)).comp (fderiv ℝ (ρ : ℂ → ℂ) z)‖ ^ 2 ≤
        ‖fderiv ℝ v (ρ z)‖ ^ 2 * ‖fderiv ℝ (ρ : ℂ → ℂ) z‖ ^ 2 := by
      nlinarith [norm_nonneg ((fderiv ℝ v (ρ z)).comp (fderiv ℝ (ρ : ℂ → ℂ) z)),
        mul_nonneg (norm_nonneg (fderiv ℝ v (ρ z))) (norm_nonneg (fderiv ℝ (ρ : ℂ → ℂ) z))]
    have hqc_sq := semmes_norm_sq_le_mul_cJac hqc.one_le hz_bel
    nlinarith [sq_nonneg ‖fderiv ℝ v (ρ z)‖]
  have hK_nonneg : 0 ≤ K := by linarith [hqc.one_le]
  have henergy : ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume ≤
      ENNReal.ofReal (K * (8 * Real.pi / Real.log 2) / Real.log (d / R)) := by
    calc
      ∫⁻ z, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume
          ≤ ∫⁻ z, ENNReal.ofReal K * (ENNReal.ofReal (complexJacobian ρ z) *
              ENNReal.ofReal (‖fderiv ℝ v (ρ z)‖ ^ 2)) ∂volume := by
        refine lintegral_mono_ae ?_
        have hj := hqc.ae_complexJacobian_pos
        rw [Measure.restrict_univ] at hj
        filter_upwards [hu_ae, hj] with z hz hjp
        rw [← ENNReal.ofReal_mul hjp.le, ← ENNReal.ofReal_mul hK_nonneg, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal hz.2
      _ = ENNReal.ofReal K * ∫⁻ z, ENNReal.ofReal (complexJacobian ρ z) *
            ENNReal.ofReal (‖fderiv ℝ v (ρ z)‖ ^ 2) ∂volume :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal K * ∫⁻ w, ENNReal.ofReal (‖fderiv ℝ v w‖ ^ 2) ∂volume :=
        mul_le_mul_of_nonneg_left
          (lintegral_complexJacobian_mul_comp_le hqc (fun w ↦ ENNReal.ofReal (‖fderiv ℝ v w‖ ^ 2)))
          zero_le
      _ ≤ ENNReal.ofReal K *
            ENNReal.ofReal ((8 * Real.pi / Real.log 2) / Real.log (d / R)) := by
        gcongr
        exact lintegral_norm_fderiv_sq_annularLogPotential_le hR_pos hd_le
      _ = ENNReal.ofReal (K * (8 * Real.pi / Real.log 2) / Real.log (d / R)) := by
        rw [← ENNReal.ofReal_mul hK_nonneg]
        congr 1
        ring
  set ℓ : ℝ := 4 * r
  have hℓ : 0 < ℓ := by positivity
  set Q : Set ℂ := axisSquare a ℓ
  have hfderiv_meas : Measurable (fun z : ℂ ↦ ‖fderiv ℝ u z‖) := (measurable_fderiv ℝ u).norm
  have hL2_Q : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖ ^ 2) Q volume := by
    refine ⟨(hfderiv_meas.pow_const 2).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have heq : ∫⁻ z in Q, ‖‖fderiv ℝ u z‖ ^ 2‖ₑ ∂volume =
        ∫⁻ z in Q, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume :=
      lintegral_congr fun z ↦ Real.eNorm_eq_ofReal (sq_nonneg _)
    rw [heq]
    exact ((setLIntegral_le_lintegral Q _).trans henergy).trans_lt ENNReal.ofReal_lt_top
  have hL1_Q : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u z‖) Q volume := by
    have hle : ∀ z : ℂ, ‖‖fderiv ℝ u z‖‖ ≤ 1 + ‖fderiv ℝ u z‖ ^ 2 := fun z ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      nlinarith [sq_nonneg (‖fderiv ℝ u z‖ - 1)]
    have hconst : IntegrableOn (fun _ : ℂ ↦ (1 : ℝ)) Q volume :=
      integrableOn_const (hs := (isCompact_axisSquare a ℓ).measure_lt_top.ne)
    exact (hconst.add hL2_Q).mono'
      hfderiv_meas.aestronglyMeasurable (Eventually.of_forall hle)
  have hE_real : ∫ z in Q, ‖fderiv ℝ u z‖ ^ 2 ∂volume ≤
      K * (8 * Real.pi / Real.log 2) / Real.log (d / R) := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      hL2_Q.aestronglyMeasurable]
    have hle : ∫⁻ z in Q, ENNReal.ofReal (‖fderiv ℝ u z‖ ^ 2) ∂volume ≤
        ENNReal.ofReal (K * (8 * Real.pi / Real.log 2) / Real.log (d / R)) :=
      (setLIntegral_le_lintegral Q _).trans henergy
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  set E_u : ℝ := Real.sqrt (∫ z in Q, ‖fderiv ℝ u z‖ ^ 2 ∂volume)
  have hCS : ∫ z in Q, ‖fderiv ℝ u z‖ ∂volume ≤ ℓ * E_u := by
    have hnonneg_Q : 0 ≤ ∫ z in Q, ‖fderiv ℝ u z‖ ^ 2 ∂volume :=
      integral_nonneg fun _ ↦ sq_nonneg _
    by_cases hE0 : E_u = 0
    · have hI0 : ∫ z in Q, ‖fderiv ℝ u z‖ ^ 2 ∂volume = 0 := by
        have := congrArg (· ^ 2) hE0
        simpa [E_u, Real.sq_sqrt hnonneg_Q] using this
      have hae0 : ∀ᵐ z ∂volume.restrict Q, ‖fderiv ℝ u z‖ ^ 2 = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _) hL2_Q).mp hI0
      have hae1 : ∀ᵐ z ∂volume.restrict Q, ‖fderiv ℝ u z‖ = 0 :=
        hae0.mono fun _ h ↦ sq_eq_zero_iff.mp h
      rw [integral_eq_zero_of_ae hae1, hE0, mul_zero]
    · have hE_pos : 0 < E_u := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hE0)
      set t : ℝ := E_u / ℓ
      have ht_pos : 0 < t := div_pos hE_pos hℓ
      have hpt : ∀ z : ℂ, ‖fderiv ℝ u z‖ ≤ t / 2 + (2 * t)⁻¹ * ‖fderiv ℝ u z‖ ^ 2 := fun z ↦ by
        have hsq : 0 ≤ (‖fderiv ℝ u z‖ - t) ^ 2 := sq_nonneg _
        have hmul : 2 * t * ‖fderiv ℝ u z‖ ≤ t ^ 2 + ‖fderiv ℝ u z‖ ^ 2 := by nlinarith
        have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * t)
        have hl : 2 * t * ‖fderiv ℝ u z‖ / (2 * t) = ‖fderiv ℝ u z‖ := by
          field_simp [ht_pos.ne']
        have hr : (t ^ 2 + ‖fderiv ℝ u z‖ ^ 2) / (2 * t) =
            t / 2 + (2 * t)⁻¹ * ‖fderiv ℝ u z‖ ^ 2 := by
          field_simp [ht_pos.ne']
        linarith
      have hQ_fin : volume Q ≠ ∞ := (isCompact_axisSquare a ℓ).measure_lt_top.ne
      have hint_rhs : IntegrableOn
          (fun z : ℂ ↦ t / 2 + (2 * t)⁻¹ * ‖fderiv ℝ u z‖ ^ 2) Q volume :=
        (integrableOn_const (hs := hQ_fin)).add (hL2_Q.const_mul (2 * t)⁻¹)
      have hint_le := integral_mono_ae hL1_Q hint_rhs (Eventually.of_forall hpt)
      rw [integral_add (integrableOn_const (hs := hQ_fin)) (hL2_Q.const_mul (2 * t)⁻¹),
        setIntegral_const, smul_eq_mul, volume_real_axisSquare, max_eq_left hℓ.le,
        integral_const_mul] at hint_le
      have hEsq : ∫ z in Q, ‖fderiv ℝ u z‖ ^ 2 ∂volume = E_u ^ 2 := (Real.sq_sqrt hnonneg_Q).symm
      rw [hEsq] at hint_le
      have hsim : ℓ ^ 2 * (t / 2) + (2 * t)⁻¹ * E_u ^ 2 = ℓ * E_u := by
        simp only [t]
        field_simp [hℓ.ne', hE_pos.ne']
        ring
      linarith
  have hrect_sub : closedComplexRect (a.re - ℓ / 2) (a.re + ℓ / 2)
      (a.im - ℓ / 2) (a.im + ℓ / 2) ⊆ Set.univ := subset_univ _
  obtain ⟨hρ_x, hρ_y⟩ := hqc.isACLOn (a.re - ℓ / 2) (a.re + ℓ / 2)
    (a.im - ℓ / 2) (a.im + ℓ / 2) (by linarith) (by linarith) hrect_sub
  have hu_x : ∀ᵐ y : ℝ ∂volume.restrict (Icc (a.im - ℓ / 2) (a.im + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun x : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I))
        (a.re - ℓ / 2) (a.re + ℓ / 2) :=
    hρ_x.mono fun y hy ↦ hLv.comp_absolutelyContinuousOnInterval hy
  have hu_y : ∀ᵐ x : ℝ ∂volume.restrict (Icc (a.re - ℓ / 2) (a.re + ℓ / 2)),
      AbsolutelyContinuousOnInterval (fun y : ℝ ↦ u ((x : ℂ) + (y : ℂ) * I))
        (a.im - ℓ / 2) (a.im + ℓ / 2) :=
    hρ_y.mono fun x hx ↦ hLv.comp_absolutelyContinuousOnInterval hx
  have hu_diff_Q : ∀ᵐ z ∂volume.restrict Q, DifferentiableAt ℝ u z :=
    ae_restrict_of_ae (hu_ae.mono fun _ h ↦ h.1)
  set g : ℂ → ℝ := fun z ↦ max |z.re - a.re| |z.im - a.im|
  have hg_cont : Continuous g :=
    ((continuous_re.sub continuous_const).abs).max ((continuous_im.sub continuous_const).abs)
  have hQ_eq_g : ∀ z : ℂ, z ∈ Q ↔ g z ≤ 2 * r := fun z ↦ by
    simp only [Q, mem_axisSquare_iff, g, ℓ, max_le_iff, sub_re, sub_im]
    constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
  -- Connected set E₀' = ρ⁻¹(closedBall (ρ a) R): covers g ∈ [0, r / 2].
  set E₀' : Set ℂ := ρ ⁻¹' closedBall (ρ a) R
  have hE₀_conn : IsConnected E₀' := by
    have hcb : IsConnected (closedBall (ρ a) R) :=
      (convex_closedBall (ρ a) R).isConnected (nonempty_closedBall.mpr hR_pos.le)
    have hpre : E₀' = ρ.symm '' closedBall (ρ a) R := by
      ext z
      exact ⟨fun hz ↦ ⟨ρ z, hz, ρ.symm_apply_apply z⟩,
        by rintro ⟨w, hw, rfl⟩; simpa [E₀'] using hw⟩
    rw [hpre]
    exact hcb.image ρ.symm ρ.symm.continuous.continuousOn
  have hgc_ge : r / 2 ≤ g c := by
    have hle1 : ‖c - a‖ ≤ |c.re - a.re| + |c.im - a.im| := by
      simpa only [sub_re, sub_im] using Complex.norm_le_abs_re_add_abs_im (c - a)
    have hge_r : r ≤ ‖c - a‖ := by simpa [r, norm_sub_rev] using habc
    linarith [le_max_left |c.re - a.re| |c.im - a.im|, le_max_right |c.re - a.re| |c.im - a.im|]
  have hIcc_A : Icc 0 (r / 2) ⊆ g '' (E₀' ∩ Q) := by
    intro t ht
    have ht_in : t ∈ g '' E₀' :=
      (hE₀_conn.isPreconnected.image g hg_cont.continuousOn).Icc_subset
        ⟨a, by simp [E₀', hR_pos.le], by simp [g]⟩
        ⟨c, by simp [E₀', R, dist_eq_norm, norm_sub_rev], rfl⟩ ⟨ht.1, ht.2.trans hgc_ge⟩
    obtain ⟨z, hzE, hgz⟩ := ht_in
    exact ⟨z, ⟨hzE, (hQ_eq_g z).mpr (by linarith [ht.2])⟩, hgz⟩
  have hu_int_le : ∫ z in Q, u z ∂volume ≤ 64 * ℓ ^ 2 * E_u := by
    have hA_comp : IsCompact (E₀' ∩ Q) :=
      (isCompact_axisSquare a ℓ).inter_left (isClosed_closedBall.preimage ρ.continuous)
    have hA_zero : ∀ z ∈ E₀' ∩ Q, u z = 0 := fun z hz ↦
      annularLogPotential_eq_zero hR_pos (by simpa [E₀', dist_eq_norm] using hz.1)
    have hmain := mul_setIntegral_le_of_compact_zero_cover hℓ (by positivity : (0 : ℝ) ≤ r / 2)
      hu_cont hu0 hu_diff_Q hu_x hu_y hL1_Q hA_comp inter_subset_right hA_zero hIcc_A
    have hmul := mul_le_mul_of_nonneg_left hCS (by positivity : (0 : ℝ) ≤ 8 * ℓ ^ 2)
    have h1 : (r / 2 - 0) * ∫ z in Q, u z ∂volume ≤ 8 * ℓ ^ 3 * E_u := by nlinarith
    have hℓeq : r / 2 - 0 = ℓ / 8 := by simp only [ℓ]; ring
    rw [hℓeq] at h1
    nlinarith
  -- Connected set E₁' = ρ⁻¹((ball (ρ a) d)ᶜ): covers g ∈ [r, 2 * r].
  set E₁' : Set ℂ := ρ ⁻¹' (ball (ρ a) d)ᶜ
  have hE₁_conn : IsConnected E₁' := by
    have hpre : E₁' = ρ.symm '' (ball (ρ a) d)ᶜ := by
      ext z
      exact ⟨fun hz ↦ ⟨ρ z, hz, ρ.symm_apply_apply z⟩,
        by rintro ⟨w, hw, rfl⟩; simpa [E₁'] using hw⟩
    rw [hpre]
    exact (isConnected_compl_ball (ρ a) d).image ρ.symm ρ.symm.continuous.continuousOn
  have hgb_le : g b ≤ r := by
    have h1 : |b.re - a.re| ≤ ‖b - a‖ := by
      simpa only [sub_re] using Complex.abs_re_le_norm (b - a)
    have h2 : |b.im - a.im| ≤ ‖b - a‖ := by
      simpa only [sub_im] using Complex.abs_im_le_norm (b - a)
    rw [norm_sub_rev] at h1 h2
    exact max_le h1 h2
  have hex_far : ∃ z₁ ∈ E₁', 2 * r ≤ g z₁ := by
    have hbdd : Bornology.IsBounded (ρ '' Q) :=
      ((isCompact_axisSquare a ℓ).image ρ.continuous).isBounded
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (ρ a)
    set Rfar : ℝ := max d (M + 1)
    set w₁ : ℂ := ρ a + (Rfar : ℂ)
    refine ⟨ρ.symm w₁, ?_, ?_⟩
    · simp only [E₁', mem_preimage, Homeomorph.apply_symm_apply, mem_compl_iff, mem_ball,
        w₁, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, not_lt]
      exact (le_max_left d (M + 1)).trans (le_abs_self _)
    · by_contra hlt
      have hmemQ : ρ.symm w₁ ∈ Q := (hQ_eq_g _).mpr (not_le.mp hlt).le
      have hw₁_in : w₁ ∈ closedBall (ρ a) M := hM ⟨ρ.symm w₁, hmemQ, ρ.apply_symm_apply w₁⟩
      have hRfar_le : Rfar ≤ M := by
        simp only [mem_closedBall, dist_eq_norm, w₁, add_sub_cancel_left, Complex.norm_real,
          Real.norm_eq_abs] at hw₁_in
        exact (le_abs_self _).trans hw₁_in
      linarith [le_max_right d (M + 1)]
  obtain ⟨z₁, hz₁_E₁, hgz₁⟩ := hex_far
  have hIcc_B : Icc r (2 * r) ⊆ g '' (E₁' ∩ Q) := by
    intro t ht
    have ht_in : t ∈ g '' E₁' :=
      (hE₁_conn.isPreconnected.image g hg_cont.continuousOn).Icc_subset
        ⟨b, by simp [E₁', d, dist_eq_norm, norm_sub_rev], rfl⟩
        ⟨z₁, hz₁_E₁, rfl⟩ ⟨hgb_le.trans ht.1, ht.2.trans hgz₁⟩
    obtain ⟨z, hzE, hgz⟩ := ht_in
    exact ⟨z, ⟨hzE, (hQ_eq_g z).mpr (hgz.le.trans ht.2)⟩, hgz⟩
  set u' : ℂ → ℝ := fun z ↦ 1 - u z
  have hu'_fderiv : ∀ z, ‖fderiv ℝ u' z‖ = ‖fderiv ℝ u z‖ := fun z ↦ by
    have : fderiv ℝ u' z = -fderiv ℝ u z := fderiv_const_sub (1 : ℝ)
    rw [this, norm_neg]
  have hu'_int_le : ∫ z in Q, u' z ∂volume ≤ 32 * ℓ ^ 2 * E_u := by
    have hB_comp : IsCompact (E₁' ∩ Q) :=
      (isCompact_axisSquare a ℓ).inter_left (isOpen_ball.isClosed_compl.preimage ρ.continuous)
    have hB_zero : ∀ z ∈ E₁' ∩ Q, u' z = 0 := fun z hz ↦ by
      dsimp only [u', u, v, Function.comp_apply]
      rw [annularLogPotential_eq_one hR_pos hRd (by simpa [E₁', dist_eq_norm, not_lt] using hz.1),
        sub_self]
    have hL1'_Q : IntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ u' z‖) Q volume := by
      simpa only [hu'_fderiv] using hL1_Q
    have hmain := mul_setIntegral_le_of_compact_zero_cover (v := u') hℓ (by linarith : r ≤ 2 * r)
      (continuous_const.sub hu_cont) (fun z ↦ sub_nonneg.mpr (hu1 z))
      (hu_diff_Q.mono fun z hz ↦ (differentiableAt_const (1 : ℝ)).sub hz)
      (hu_x.mono fun _ hy ↦
        (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub hy)
      (hu_y.mono fun _ hx ↦
        (LipschitzWith.const (1 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval.sub hx)
      hL1'_Q hB_comp inter_subset_right hB_zero hIcc_B
    simp_rw [hu'_fderiv] at hmain
    have hmul := mul_le_mul_of_nonneg_left hCS (by positivity : (0 : ℝ) ≤ 8 * ℓ ^ 2)
    have h1 : (2 * r - r) * ∫ z in Q, u' z ∂volume ≤ 8 * ℓ ^ 3 * E_u := by nlinarith
    have hℓeq : 2 * r - r = ℓ / 4 := by simp only [ℓ]; ring
    rw [hℓeq] at h1
    nlinarith
  have hsum_eq : (∫ z in Q, u z ∂volume) + (∫ z in Q, u' z ∂volume) = ℓ ^ 2 := by
    have hu_int : IntegrableOn u Q volume :=
      hu_cont.continuousOn.integrableOn_compact (isCompact_axisSquare a ℓ)
    have hu'_int : IntegrableOn u' Q volume :=
      (continuous_const.sub hu_cont).continuousOn.integrableOn_compact (isCompact_axisSquare a ℓ)
    rw [← integral_add hu_int hu'_int]
    have hfun : (fun z ↦ u z + u' z) = fun _ ↦ (1 : ℝ) := funext fun z ↦ by simp [u']
    rw [hfun, setIntegral_const, smul_eq_mul, mul_one, volume_real_axisSquare, max_eq_left hℓ.le]
  have h1_le_96 : (1 : ℝ) ≤ 96 * E_u := by nlinarith [sq_pos_of_pos hℓ]
  have hE_sq_ge : (1 : ℝ) ≤ 96 ^ 2 * ∫ z in Q, ‖fderiv ℝ u z‖ ^ 2 ∂volume := by
    have hnn : 0 ≤ ∫ z in Q, ‖fderiv ℝ u z‖ ^ 2 ∂volume := integral_nonneg fun _ ↦ sq_nonneg _
    have hsq := sq_le_sq' (by linarith) h1_le_96
    rw [one_pow, mul_pow, Real.sq_sqrt hnn] at hsq
    exact hsq
  have hlog_le : Real.log (d / R) ≤ 96 ^ 2 * K * (8 * Real.pi / Real.log 2) := by
    have h1 : (1 : ℝ) ≤ 96 ^ 2 * (K * (8 * Real.pi / Real.log 2) / Real.log (d / R)) :=
      hE_sq_ge.trans (mul_le_mul_of_nonneg_left hE_real (by positivity))
    have h2 : Real.log (d / R) * 1 ≤
        Real.log (d / R) * (96 ^ 2 * (K * (8 * Real.pi / Real.log 2) / Real.log (d / R))) :=
      mul_le_mul_of_nonneg_left h1 hlog_pos.le
    have hsimp : Real.log (d / R) * (96 ^ 2 * (K * (8 * Real.pi / Real.log 2) / Real.log (d / R))) =
        96 ^ 2 * K * (8 * Real.pi / Real.log 2) := by
      field_simp [hlog_pos.ne']
    linarith
  have hd_div_le : d / R ≤ Real.exp (96 ^ 2 * K * (8 * Real.pi / Real.log 2)) := by
    rw [← Real.exp_log (div_pos (hR_pos.trans hRd) hR_pos)]
    exact Real.exp_le_exp.mpr hlog_le
  exact (div_le_iff₀ hR_pos).mp (hd_div_le.trans (le_max_right _ _))

end WeakQuasisymmetry

section RealAxisDistortion

/-- Lower distortion bound from weak quasisymmetry + real-axis bi-Lipschitzness:
for every `z ∈ ℂ` and `t ∈ ℝ`, `(L * H)⁻¹ * ‖z - t‖ ≤ ‖ρ z - ρ t‖`. -/
theorem inv_mul_norm_sub_ofReal_le_of_weakQS {ρ : ℂ → ℂ} {H L : ℝ} (hH : 1 ≤ H)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖) (z : ℂ) (t : ℝ) :
    (L * H)⁻¹ * ‖z - (t : ℂ)‖ ≤ ‖ρ z - ρ t‖ := by
  set r : ℝ := ‖z - (t : ℂ)‖
  set s : ℝ := t + r
  have hts : ‖(t : ℂ) - (s : ℂ)‖ ≤ ‖(t : ℂ) - z‖ := by
    rw [norm_sub_rev (t : ℂ) z, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have : t - s = -r := by ring
    rw [this, abs_neg, abs_of_nonneg (norm_nonneg _)]
  have h1 := hqs (t : ℂ) (s : ℂ) z hts
  have h2 := hbilip t s
  have hts_abs : |t - s| = r := by
    have : t - s = -r := by ring
    rw [this, abs_neg, abs_of_nonneg (norm_nonneg _)]
  rw [hts_abs] at h2
  rw [norm_sub_rev (ρ t) (ρ z)] at h1
  have hHpos : 0 < H := by linarith
  calc
    (L * H)⁻¹ * r = H⁻¹ * (L⁻¹ * r) := by rw [mul_inv, mul_comm L⁻¹ H⁻¹, mul_assoc]
    _ ≤ H⁻¹ * (H * ‖ρ z - ρ t‖) :=
      mul_le_mul_of_nonneg_left (h2.trans h1) (inv_nonneg.mpr hHpos.le)
    _ = ‖ρ z - ρ t‖ := by field_simp [hHpos.ne']

/-- Upper distortion bound from weak quasisymmetry + real-axis bi-Lipschitzness:
for every `z ∈ ℂ` and `t ∈ ℝ`, `‖ρ z - ρ t‖ ≤ L * H * ‖z - t‖`. -/
theorem norm_image_sub_ofReal_le {ρ : ℂ → ℂ} {H L : ℝ} (hH : 0 ≤ H)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|) (z : ℂ) (t : ℝ) :
    ‖ρ z - ρ t‖ ≤ L * H * ‖z - (t : ℂ)‖ := by
  set r : ℝ := ‖z - (t : ℂ)‖
  set s : ℝ := t + r
  have hzt : ‖(t : ℂ) - z‖ ≤ ‖(t : ℂ) - (s : ℂ)‖ := by
    rw [norm_sub_rev (t : ℂ) z, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have : t - s = -r := by ring
    rw [this, abs_neg, abs_of_nonneg (norm_nonneg _)]
  have h1 := hqs (t : ℂ) z (s : ℂ) hzt
  have h2 := hlip t s
  have hts_abs : |t - s| = r := by
    have : t - s = -r := by ring
    rw [this, abs_neg, abs_of_nonneg (norm_nonneg _)]
  rw [hts_abs] at h2
  rw [norm_sub_rev (ρ t) (ρ z)] at h1
  calc
    ‖ρ z - ρ t‖ ≤ H * ‖ρ t - ρ s‖ := h1
    _ ≤ H * (L * r) := mul_le_mul_of_nonneg_left h2 hH
    _ = L * H * r := by ring

/-- Imaginary-part distance lower bound: for every `z ∈ ℂ` and `t ∈ ℝ`,
`(L * H)⁻¹ * |z.im| ≤ ‖ρ z - ρ t‖`. -/
theorem inv_mul_abs_im_le_norm_image_sub_ofReal {ρ : ℂ → ℂ} {H L : ℝ} (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖) (z : ℂ) (t : ℝ) :
    (L * H)⁻¹ * |z.im| ≤ ‖ρ z - ρ t‖ := by
  have him : |z.im| ≤ ‖z - (t : ℂ)‖ := by
    simpa [sub_im] using Complex.abs_im_le_norm (z - (t : ℂ))
  exact (mul_le_mul_of_nonneg_left him (inv_nonneg.mpr (by positivity))).trans
    (inv_mul_norm_sub_ofReal_le_of_weakQS hH hqs hbilip z t)

/-- Distance comparison to a nonempty subset `E ⊆ ρ(ℝ)`:
`(L * H)⁻¹ * infDist z (ρ ⁻¹' E) ≤ infDist (ρ z) E`. -/
theorem inv_mul_infDist_preimage_le_infDist_image {ρ : ℂ ≃ₜ ℂ} {H L : ℝ}
    (hH : 1 ≤ H) (hL : 1 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hbilip : ∀ s t : ℝ, L⁻¹ * |s - t| ≤ ‖ρ s - ρ t‖)
    {E : Set ℂ} (hE_ne : E.Nonempty) (hE_sub : E ⊆ ρ '' (Complex.ofReal '' Set.univ)) (z : ℂ) :
    (L * H)⁻¹ * Metric.infDist z (ρ ⁻¹' E) ≤ Metric.infDist (ρ z) E := by
  refine (Metric.le_infDist hE_ne).mpr fun w hw ↦ ?_
  obtain ⟨_, ⟨t, _, rfl⟩, rfl⟩ := hE_sub hw
  have ht_mem : (t : ℂ) ∈ ρ ⁻¹' E := hw
  have h1 : Metric.infDist z (ρ ⁻¹' E) ≤ ‖z - (t : ℂ)‖ := by
    simpa [dist_eq_norm] using Metric.infDist_le_dist_of_mem ht_mem
  have h2 := inv_mul_norm_sub_ofReal_le_of_weakQS hH hqs hbilip z t
  simpa [dist_eq_norm] using
    (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by positivity))).trans h2

/-- Image of an axis-parallel square `axisSquare z₀ ℓ` lies inside a closed ball centered at
`ρ z₀.re` of radius `L * H * (ℓ + |z₀.im|)`. -/
theorem image_axisSquare_subset_closedBall {ρ : ℂ → ℂ} {H L : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|) (z₀ : ℂ) (ℓ : ℝ) :
    ρ '' axisSquare z₀ ℓ ⊆ closedBall (ρ z₀.re) (L * H * (ℓ + |z₀.im|)) := by
  rintro _ ⟨w, hw, rfl⟩
  rw [mem_closedBall, dist_eq_norm]
  have hre : |w.re - z₀.re| ≤ ℓ / 2 := by simpa [sub_re] using (mem_axisSquare_iff.mp hw).1
  have him : |w.im - z₀.im| ≤ ℓ / 2 := by simpa [sub_im] using (mem_axisSquare_iff.mp hw).2
  have hw_dist : ‖w - (z₀.re : ℂ)‖ ≤ ℓ + |z₀.im| := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (w - (z₀.re : ℂ))
    simp only [sub_re, ofReal_re, sub_im, ofReal_im, sub_zero] at h1
    have h2 : |w.im| ≤ |w.im - z₀.im| + |z₀.im| := by
      simpa using abs_add_le (w.im - z₀.im) z₀.im
    linarith
  exact (norm_image_sub_ofReal_le hH hqs hlip w z₀.re).trans
    (mul_le_mul_of_nonneg_left hw_dist (mul_nonneg hL hH))

/-- Planar area upper bound for the image of an axis-parallel square `axisSquare z₀ ℓ`:
`volume.real (ρ '' axisSquare z₀ ℓ) ≤ π * (L * H * (ℓ + |z₀.im|)) ^ 2`. -/
theorem volume_real_image_axisSquare_le {ρ : ℂ → ℂ} {H L : ℝ} (hH : 0 ≤ H) (hL : 0 ≤ L)
    (hqs : ∀ a b c : ℂ, ‖a - b‖ ≤ ‖a - c‖ → ‖ρ a - ρ b‖ ≤ H * ‖ρ a - ρ c‖)
    (hlip : ∀ s t : ℝ, ‖ρ s - ρ t‖ ≤ L * |s - t|) (z₀ : ℂ) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    volume.real (ρ '' axisSquare z₀ ℓ) ≤ Real.pi * (L * H * (ℓ + |z₀.im|)) ^ 2 := by
  set R := L * H * (ℓ + |z₀.im|)
  have hR : 0 ≤ R := by positivity
  have hsub := image_axisSquare_subset_closedBall hH hL hqs hlip z₀ ℓ
  have hle : volume (ρ '' axisSquare z₀ ℓ) ≤ volume (closedBall (ρ z₀.re) R) := measure_mono hsub
  rw [Measure.real_def]
  calc
    (volume (ρ '' axisSquare z₀ ℓ)).toReal ≤ (volume (closedBall (ρ z₀.re) R)).toReal :=
      ENNReal.toReal_mono measure_closedBall_lt_top.ne hle
    _ = Real.pi * R ^ 2 := by
      rw [Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
        ENNReal.toReal_ofReal hR, ENNReal.coe_nnreal_eq,
        ENNReal.toReal_ofReal (NNReal.coe_nonneg _), NNReal.coe_real_pi]
      ring

/-- For any nonempty subset `E₀ ⊆ ℝ` and `z₀ ∈ ℂ`, `|z₀.im| ≤ infDist z₀ E₀`. -/
theorem abs_im_le_infDist_of_subset_ofReal {E₀ : Set ℂ} (hE₀_ne : E₀.Nonempty)
    (hE₀_real : E₀ ⊆ Complex.ofReal '' Set.univ) (z₀ : ℂ) :
    |z₀.im| ≤ Metric.infDist z₀ E₀ := by
  refine (Metric.le_infDist hE₀_ne).mpr fun w hw ↦ ?_
  obtain ⟨t, _, rfl⟩ := hE₀_real hw
  simpa [dist_eq_norm, sub_im] using Complex.abs_im_le_norm (z₀ - (t : ℂ))

end RealAxisDistortion

end Complex
