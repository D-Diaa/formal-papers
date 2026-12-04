module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Uncentered Hardy–Littlewood Maximal Operator on the Euclidean Plane

Defines the uncentered Hardy–Littlewood maximal operator on `EuclideanSpace ℝ (Fin 2)` in
`ℝ≥0∞`-valued (`PlanarMaximal.hlMaximalENNReal`) and `ℝ`-valued (`PlanarMaximal.hlMaximal`) forms,
and proves Borel measurability (`hlMaximalENNReal_measurable`, `hlMaximal_measurable`), ball-average
domination (`setAverage_le_hlMaximalENNReal`, `setAverage_ball_le_hlMaximalENNReal`,
`setAverage_le_hlMaximal`), the weak-$(1, 1)$ bound (`meas_hlMaximalENNReal_gt_le`), strong-$(q, q)$
Marcinkiewicz interpolation (`lintegral_hlMaximalENNReal_rpow_le_sharp`,
`lintegral_hlMaximalENNReal_rpow_le`, `memLp_hlMaximal`, `integral_hlMaximal_rpow_le`,
`setIntegral_hlMaximal_rpow_le`), and an explicit unit-disc indicator witness
(`hlMaximal_indicator_closedBall_zero`).
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal

namespace PlanarMaximal

/-! ### 1. Definition and Countable Rational-Ball Measurability -/

private abbrev ℝ2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def ballAvgENNReal (f : ℝ2 → ℝ) (z : ℝ2) (r : ℝ) : ℝ≥0∞ :=
  (volume (Metric.closedBall z r))⁻¹ * ∫⁻ y in Metric.closedBall z r, ‖f y‖ₑ

/-- Extended-nonnegative uncentered Hardy–Littlewood maximal function on `EuclideanSpace ℝ (Fin 2)`,
defined as the supremum of `L¹` averages over all Euclidean closed balls containing `x`. -/
noncomputable def hlMaximalENNReal (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ≥0∞ :=
  ⨆ (p : {p : EuclideanSpace ℝ (Fin 2) × ℝ // 0 < p.2 ∧ x ∈ Metric.closedBall p.1 p.2}),
    (volume (Metric.closedBall p.1.1 p.1.2))⁻¹ *
      ∫⁻ y in Metric.closedBall p.1.1 p.1.2, ‖f y‖ₑ

/-- Definitional unfolding of `hlMaximalENNReal`. -/
theorem hlMaximalENNReal_def (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    hlMaximalENNReal f x =
      ⨆ (p : {p : EuclideanSpace ℝ (Fin 2) × ℝ // 0 < p.2 ∧ x ∈ Metric.closedBall p.1 p.2}),
        (volume (Metric.closedBall p.1.1 p.1.2))⁻¹ *
          ∫⁻ y in Metric.closedBall p.1.1 p.1.2, ‖f y‖ₑ := rfl

private lemma ballAvgENNReal_le_hlMaximalENNReal {f : ℝ2 → ℝ} {z x : ℝ2} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ Metric.closedBall z r) :
    ballAvgENNReal f z r ≤ hlMaximalENNReal f x :=
  le_iSup (fun p : {p : ℝ2 × ℝ // 0 < p.2 ∧ x ∈ Metric.closedBall p.1 p.2} ↦
    ballAvgENNReal f p.1.1 p.1.2) ⟨(z, r), hr, hx⟩

private noncomputable def ratCenter (q : ℚ × ℚ) : ℝ2 :=
  WithLp.toLp 2 ![(q.1 : ℝ), (q.2 : ℝ)]

private lemma dist_ratCenter_le (q : ℚ × ℚ) (z : ℝ2) :
    dist (ratCenter q) z ≤ |(q.1 : ℝ) - z.ofLp 0| + |(q.2 : ℝ) - z.ofLp 1| := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [Real.norm_eq_abs, sq_abs, ratCenter, PiLp.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have ha : 0 ≤ |(q.1 : ℝ) - z.ofLp 0| := abs_nonneg _
  have hb : 0 ≤ |(q.2 : ℝ) - z.ofLp 1| := abs_nonneg _
  nlinarith [sq_abs ((q.1 : ℝ) - z.ofLp 0), sq_abs ((q.2 : ℝ) - z.ofLp 1)]

private lemma exists_ratBall_approx (z : ℝ2) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ q : (ℚ × ℚ) × ℚ, 0 < q.2 ∧
      Metric.closedBall z r ⊆ Metric.closedBall (ratCenter q.1) (q.2 : ℝ) ∧
      (q.2 : ℝ) < r + ε := by
  set z₀ : ℝ := z.ofLp 0; set z₁ : ℝ := z.ofLp 1; have hε4 : 0 < ε / 4 := by linarith
  obtain ⟨q₀, hq₀_lo, hq₀_hi⟩ := exists_rat_btwn (sub_lt_self z₀ hε4)
  obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_rat_btwn (sub_lt_self z₁ hε4)
  obtain ⟨rq, hrq₁, hrq₂⟩ := exists_rat_btwn (by linarith : r + ε / 2 < r + ε)
  refine ⟨((q₀, q₁), rq), (Rat.cast_pos (K := ℝ)).1 (by linarith), fun y hy ↦ ?_, hrq₂⟩
  rw [Metric.mem_closedBall] at hy ⊢
  have hd₀ : |(q₀ : ℝ) - z₀| < ε / 4 := abs_sub_lt_iff.2
    ⟨sub_lt_iff_lt_add.2 (hq₀_hi.trans (lt_add_of_pos_left z₀ hε4)), sub_lt_comm.1 hq₀_lo⟩
  have hd₁ : |(q₁ : ℝ) - z₁| < ε / 4 := abs_sub_lt_iff.2
    ⟨sub_lt_iff_lt_add.2 (hq₁_hi.trans (lt_add_of_pos_left z₁ hε4)), sub_lt_comm.1 hq₁_lo⟩
  have hdz : dist (ratCenter (q₀, q₁)) z < ε / 2 :=
    (dist_ratCenter_le (q₀, q₁) z).trans_lt (by linarith)
  calc dist y (ratCenter (q₀, q₁)) ≤ dist y z + dist z (ratCenter (q₀, q₁)) := dist_triangle _ _ _
    _ = dist y z + dist (ratCenter (q₀, q₁)) z := by rw [dist_comm z]
    _ ≤ r + ε / 2 := by linarith
    _ ≤ (rq : ℝ) := hrq₁.le

private noncomputable def hlMaximalRatENNReal (f : ℝ2 → ℝ) (x : ℝ2) : ℝ≥0∞ :=
  ⨆ q : (ℚ × ℚ) × ℚ,
    (if 0 < q.2 then Metric.closedBall (ratCenter q.1) (q.2 : ℝ) else ∅).indicator
      (fun _ ↦ ballAvgENNReal f (ratCenter q.1) (q.2 : ℝ)) x

private lemma volume_closedBall_pos {z : ℝ2} {r : ℝ} (hr : 0 < r) :
    0 < volume (Metric.closedBall z r) := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_pos (pow_ne_zero 2 (ENNReal.ofReal_pos.2 hr).ne')
    (ENNReal.ofReal_pos.2 Real.pi_pos).ne'

private lemma volume_closedBall_ne_top (z : ℝ2) (r : ℝ) :
    volume (Metric.closedBall z r) ≠ ⊤ := by
  rw [EuclideanSpace.volume_closedBall_fin_two]
  exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top

private lemma hlMaximalENNReal_eq_rat (f : ℝ2 → ℝ) (x : ℝ2) :
    hlMaximalENNReal f x = hlMaximalRatENNReal f x := by
  apply le_antisymm
  · refine iSup_le fun ⟨⟨z, r⟩, hr, hx⟩ ↦ ?_
    set I : ℝ≥0∞ := ∫⁻ y in Metric.closedBall z r, ‖f y‖ₑ
    by_cases hI : I = 0
    · simp [I, hI]
    · refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
      have hδ_ex : ∃ δ : ℝ, 0 < δ ∧
          ∀ q : (ℚ × ℚ) × ℚ, 0 < q.2 → r ≤ (q.2 : ℝ) → (q.2 : ℝ) < r + δ →
            c ≤ (volume (Metric.closedBall (ratCenter q.1) (q.2 : ℝ)))⁻¹ * I := by
        by_cases hI_top : I = ⊤
        · refine ⟨1, zero_lt_one, fun q _ _ _ ↦ ?_⟩
          rw [hI_top, ENNReal.mul_top (ENNReal.inv_ne_zero.2 (volume_closedBall_ne_top _ _))]
          exact le_top
        · have hc_top : c < ⊤ := hc.trans_le le_top
          have hc_real : c.toReal < I.toReal / (r ^ 2 * Real.pi) := by
            have hprod_top : (volume (Metric.closedBall z r))⁻¹ * I ≠ ⊤ :=
              ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (volume_closedBall_pos hr).ne') hI_top
            have hlt_real := (ENNReal.toReal_lt_toReal hc_top.ne hprod_top).2 hc
            rwa [ENNReal.toReal_mul, ENNReal.toReal_inv, EuclideanSpace.volume_closedBall_fin_two,
              ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le,
              ENNReal.toReal_ofReal Real.pi_pos.le, inv_mul_eq_div] at hlt_real
          have hcont : ContinuousAt (fun s : ℝ ↦ I.toReal / (s ^ 2 * Real.pi)) r :=
            ContinuousAt.div continuousAt_const ((continuousAt_id.pow 2).mul continuousAt_const)
              (by positivity)
          obtain ⟨δ, hδ, hδ_ball⟩ := Metric.continuousAt_iff.1 hcont
            (I.toReal / (r ^ 2 * Real.pi) - c.toReal) (sub_pos.2 hc_real)
          refine ⟨δ, hδ, fun q hq_pos hq_ge hq_lt ↦ ?_⟩
          have hq_r : 0 < (q.2 : ℝ) := Rat.cast_pos.2 hq_pos
          have hdist_val := hδ_ball (by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hq_ge)]; linarith : dist (q.2 : ℝ) r < δ)
          rw [Real.dist_eq, abs_sub_lt_iff] at hdist_val
          calc c = ENNReal.ofReal c.toReal := (ENNReal.ofReal_toReal hc_top.ne).symm
            _ ≤ ENNReal.ofReal (I.toReal / ((q.2 : ℝ) ^ 2 * Real.pi)) :=
              ENNReal.ofReal_le_ofReal (by linarith [hdist_val.1])
            _ = (volume (Metric.closedBall (ratCenter q.1) (q.2 : ℝ)))⁻¹ * I := by
              rw [div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm,
                ENNReal.ofReal_toReal hI_top, ENNReal.ofReal_inv_of_pos (by positivity),
                EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_mul (sq_nonneg _),
                ENNReal.ofReal_pow hq_r.le]
      obtain ⟨δ, hδ, hδ_bound⟩ := hδ_ex
      obtain ⟨q, hq_pos, hsub, hq_lt⟩ := exists_ratBall_approx z hr hδ
      have hq_ge : r ≤ (q.2 : ℝ) := by
        have hvol_le := measure_mono (μ := volume) hsub
        rw [EuclideanSpace.volume_closedBall_fin_two,
          EuclideanSpace.volume_closedBall_fin_two] at hvol_le
        have hsq : ENNReal.ofReal r ^ 2 ≤ ENNReal.ofReal (q.2 : ℝ) ^ 2 :=
          (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.2 Real.pi_pos).ne'
            ENNReal.ofReal_ne_top).1 hvol_le
        by_contra hlt; push Not at hlt
        have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff hr).2 hlt
        exact not_lt_of_ge hsq (by gcongr : ENNReal.ofReal (q.2 : ℝ) ^ 2 < ENNReal.ofReal r ^ 2)
      have hx_q : x ∈ if 0 < q.2 then Metric.closedBall (ratCenter q.1) (q.2 : ℝ) else ∅ := by
        rw [ite_eq_left hq_pos]; exact hsub hx
      calc c ≤ (volume (Metric.closedBall (ratCenter q.1) (q.2 : ℝ)))⁻¹ * I :=
          hδ_bound q hq_pos hq_ge hq_lt
        _ ≤ ballAvgENNReal f (ratCenter q.1) (q.2 : ℝ) := by
          unfold ballAvgENNReal; gcongr; exact lintegral_mono_set hsub
        _ = (if 0 < q.2 then Metric.closedBall (ratCenter q.1) (q.2 : ℝ) else ∅).indicator
              (fun _ ↦ ballAvgENNReal f (ratCenter q.1) (q.2 : ℝ)) x := by
          rw [indicator_of_mem hx_q]
        _ ≤ hlMaximalRatENNReal f x :=
          le_iSup (fun q' : (ℚ × ℚ) × ℚ ↦
            (if 0 < q'.2 then Metric.closedBall (ratCenter q'.1) (q'.2 : ℝ) else ∅).indicator
              (fun _ ↦ ballAvgENNReal f (ratCenter q'.1) (q'.2 : ℝ)) x) q
  · refine iSup_le fun q ↦ ?_
    by_cases hq : 0 < q.2
    · rw [ite_eq_left hq]
      by_cases hx : x ∈ Metric.closedBall (ratCenter q.1) (q.2 : ℝ)
      · rw [indicator_of_mem hx]; exact ballAvgENNReal_le_hlMaximalENNReal (Rat.cast_pos.2 hq) hx
      · rw [indicator_of_notMem hx]; exact bot_le
    · rw [ite_eq_right hq, indicator_empty]; exact bot_le

/-- `hlMaximalENNReal f` is Borel measurable for every function `f : EuclideanSpace ℝ (Fin 2) → ℝ`.
-/
theorem hlMaximalENNReal_measurable (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measurable (hlMaximalENNReal f) := by
  rw [funext (hlMaximalENNReal_eq_rat f)]
  refine Measurable.iSup fun q ↦ measurable_const.indicator ?_
  split_ifs
  · exact Metric.isClosed_closedBall.measurableSet
  · exact MeasurableSet.empty

/-- Pointwise monotonicity of `hlMaximalENNReal` in `|f|`. -/
theorem hlMaximalENNReal_mono {f g : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hfg : ∀ y, |f y| ≤ |g y|) (x : EuclideanSpace ℝ (Fin 2)) :
    hlMaximalENNReal f x ≤ hlMaximalENNReal g x := by
  refine iSup_le fun p ↦ le_iSup_of_le p ?_
  gcongr with y; rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs]
  exact ENNReal.ofReal_le_ofReal (hfg y)

/-- Uniform bound on `hlMaximalENNReal f` when `|f y| ≤ M` everywhere. -/
theorem hlMaximalENNReal_le_of_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {M : ℝ}
    (hf : ∀ y, |f y| ≤ M) (x : EuclideanSpace ℝ (Fin 2)) :
    hlMaximalENNReal f x ≤ ENNReal.ofReal M := by
  refine iSup_le fun ⟨⟨z, r⟩, hr, _⟩ ↦ ?_
  calc (volume (Metric.closedBall z r))⁻¹ * ∫⁻ y in Metric.closedBall z r, ‖f y‖ₑ
      ≤ (volume (Metric.closedBall z r))⁻¹ * ∫⁻ _ in Metric.closedBall z r, ENNReal.ofReal M := by
        gcongr; rw [Real.eNorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (hf _)
    _ = ((volume (Metric.closedBall z r))⁻¹ * volume (Metric.closedBall z r)) *
          ENNReal.ofReal M := by rw [setLIntegral_const]; ring
    _ = ENNReal.ofReal M := by
        rw [ENNReal.inv_mul_cancel (volume_closedBall_pos hr).ne' (volume_closedBall_ne_top z r),
          one_mul]

/-! ### 2. Domination of Ball and Closed-Ball Averages -/

/-- The `L¹` average of `|f|` over any Euclidean closed ball containing `x` is bounded above
by `hlMaximalENNReal f x`. -/
theorem setAverage_le_hlMaximalENNReal {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.closedBall z r)
    (hf : IntegrableOn f (Metric.closedBall z r) volume) :
    ENNReal.ofReal ((volume.real (Metric.closedBall z r))⁻¹ *
      ∫ y in Metric.closedBall z r, |f y|) ≤ hlMaximalENNReal f x := by
  have hvol_top : volume (Metric.closedBall z r) ≠ ⊤ := volume_closedBall_ne_top z r
  have hreal_pos : 0 < volume.real (Metric.closedBall z r) :=
    ENNReal.toReal_pos (volume_closedBall_pos hr).ne' hvol_top
  have hint_eq : ENNReal.ofReal (∫ y in Metric.closedBall z r, |f y|) =
      ∫⁻ y in Metric.closedBall z r, ‖f y‖ₑ := by
    rw [ofReal_integral_eq_lintegral_ofReal hf.abs (Eventually.of_forall fun _ ↦ abs_nonneg _)]
    exact setLIntegral_congr_fun Metric.isClosed_closedBall.measurableSet fun y _ ↦
      (Real.eNorm_eq_ofReal_abs _).symm
  rw [ENNReal.ofReal_mul (inv_nonneg.2 hreal_pos.le), ENNReal.ofReal_inv_of_pos hreal_pos,
    measureReal_def, ENNReal.ofReal_toReal hvol_top, hint_eq]
  exact ballAvgENNReal_le_hlMaximalENNReal hr hx

/-- The `L¹` average of `|f|` over any Euclidean open ball containing `x` is bounded above
by `hlMaximalENNReal f x`. -/
theorem setAverage_ball_le_hlMaximalENNReal {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball z r)
    (hf : IntegrableOn f (Metric.ball z r) volume) :
    ENNReal.ofReal ((volume.real (Metric.ball z r))⁻¹ *
      ∫ y in Metric.ball z r, |f y|) ≤ hlMaximalENNReal f x := by
  have hvol_eq : volume (Metric.ball z r) = volume (Metric.closedBall z r) := by
    rw [EuclideanSpace.volume_ball_fin_two, EuclideanSpace.volume_closedBall_fin_two]
  have hdiff : volume (Metric.closedBall z r \ Metric.ball z r) = 0 := by
    rw [MeasureTheory.measure_sdiff Metric.ball_subset_closedBall
      Metric.isOpen_ball.measurableSet.nullMeasurableSet
      (by rw [hvol_eq]; exact volume_closedBall_ne_top z r), hvol_eq, tsub_self]
  have hae : Metric.ball z r =ᵐ[volume] Metric.closedBall z r :=
    ae_eq_set.2 ⟨by simp [sdiff_eq_empty.2 Metric.ball_subset_closedBall], hdiff⟩
  simp only [measureReal_def, hvol_eq]; rw [setIntegral_congr_set hae]
  exact setAverage_le_hlMaximalENNReal hr (Metric.ball_subset_closedBall hx)
    (hf.congr_set_ae hae.symm)

/-! ### 3. Vitali Covering and Weak-(1, 1) Inequality -/

private lemma volume_closedBall_scale (z : ℝ2) (r : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    volume (Metric.closedBall z (c * r)) =
      ENNReal.ofReal (c ^ 2) * volume (Metric.closedBall z r) := by
  rw [EuclideanSpace.volume_closedBall_fin_two, EuclideanSpace.volume_closedBall_fin_two,
    ENNReal.ofReal_mul hc, mul_pow, ENNReal.ofReal_pow hc, mul_assoc]

private lemma measure_isCompact_hlMaximalENNReal_gt_le_scaled
    (g : ℝ2 → ℝ) {t : ℝ≥0} (ht : 0 < t) {K : Set ℝ2} (hK : IsCompact K)
    (hK_sub : K ⊆ {x | (t : ℝ≥0∞) < hlMaximalENNReal g x}) {δ τ : ℝ} (hδ : 0 < δ) (hτ : 3 < τ) :
    volume K ≤ ENNReal.ofReal ((τ * (1 + δ)) ^ 2 / (t : ℝ)) * ∫⁻ x, ‖g x‖ₑ := by
  by_cases hK_empty : K = ∅
  · simp [hK_empty]
  have hx_ball : ∀ x : K, ∃ (z : ℝ2) (r : ℝ),
      0 < r ∧ x.1 ∈ Metric.closedBall z r ∧ (t : ℝ≥0∞) < ballAvgENNReal g z r := by
    intro x; have hlt : (t : ℝ≥0∞) < hlMaximalENNReal g x.1 := hK_sub x.2
    obtain ⟨⟨⟨z, r⟩, hr, hx_mem⟩, havg⟩ := lt_iSup_iff.1 hlt
    exact ⟨z, r, hr, hx_mem, havg⟩
  choose z r hr hx_mem havg using hx_ball
  have hcover : K ⊆ ⋃ x : K, Metric.ball (z x) ((1 + δ) * r x) := by
    intro y hy; refine mem_iUnion.2 ⟨⟨y, hy⟩, Metric.mem_ball.2 ?_⟩
    have hy' : dist y (z ⟨y, hy⟩) ≤ r ⟨y, hy⟩ := Metric.mem_closedBall.1 (hx_mem ⟨y, hy⟩)
    nlinarith [hr ⟨y, hy⟩]
  obtain ⟨F, hF_cover⟩ := hK.elim_finite_subcover
    (fun x : K ↦ Metric.ball (z x) ((1 + δ) * r x)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hF_ne : F.Nonempty := by
    by_contra hF_empty; rw [Finset.not_nonempty_iff_eq_empty] at hF_empty; subst hF_empty
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, subset_empty_iff] at hF_cover
    exact hK_empty hF_cover
  obtain ⟨u, hu_sub, hu_disj, hu_cov⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      (F : Set K) z (fun x ↦ (1 + δ) * r x) (F.sup' hF_ne fun x ↦ (1 + δ) * r x)
      (fun x hx ↦ Finset.le_sup' (fun y : K ↦ (1 + δ) * r y) hx) τ hτ
  have hu_fin : u.Finite := F.finite_toSet.subset hu_sub
  let U : Finset K := hu_fin.toFinset
  have hK_enlarged : K ⊆ ⋃ b ∈ U, Metric.closedBall (z b) (τ * ((1 + δ) * r b)) := by
    intro y hy; obtain ⟨a, haF, hya⟩ := mem_iUnion₂.1 (hF_cover hy)
    obtain ⟨b, hbu, hab⟩ := hu_cov a haF
    exact mem_iUnion₂.2 ⟨b, hu_fin.mem_toFinset.2 hbu, hab (Metric.ball_subset_closedBall hya)⟩
  have hdisj_small : (U : Set K).PairwiseDisjoint fun b ↦ Metric.closedBall (z b) (r b) :=
    fun b₁ hb₁ b₂ hb₂ hne ↦
      (hu_disj (hu_fin.mem_toFinset.1 hb₁) (hu_fin.mem_toFinset.1 hb₂) hne).mono
        (Metric.closedBall_subset_closedBall (by nlinarith [hr b₁]))
        (Metric.closedBall_subset_closedBall (by nlinarith [hr b₂]))
  have hball_bound : ∀ b : K, volume (Metric.closedBall (z b) (r b)) ≤
      (t : ℝ≥0∞)⁻¹ * ∫⁻ y in Metric.closedBall (z b) (r b), ‖g y‖ₑ := by
    intro b
    have hmul : (t : ℝ≥0∞) * volume (Metric.closedBall (z b) (r b)) ≤
        ∫⁻ y in Metric.closedBall (z b) (r b), ‖g y‖ₑ := by
      have h1 := mul_le_mul_right (havg b).le (volume (Metric.closedBall (z b) (r b)))
      unfold ballAvgENNReal at h1
      rw [← mul_assoc, ENNReal.mul_inv_cancel (volume_closedBall_pos (hr b)).ne'
        (volume_closedBall_ne_top _ _), one_mul] at h1
      rwa [mul_comm] at h1
    calc volume (Metric.closedBall (z b) (r b))
        = (t : ℝ≥0∞)⁻¹ * ((t : ℝ≥0∞) * volume (Metric.closedBall (z b) (r b))) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.coe_pos.2 ht).ne' ENNReal.coe_ne_top,
            one_mul]
      _ ≤ (t : ℝ≥0∞)⁻¹ * ∫⁻ y in Metric.closedBall (z b) (r b), ‖g y‖ₑ := by gcongr
  calc volume K ≤ volume (⋃ b ∈ U, Metric.closedBall (z b) (τ * ((1 + δ) * r b))) :=
      measure_mono hK_enlarged
    _ ≤ ∑ b ∈ U, volume (Metric.closedBall (z b) (τ * ((1 + δ) * r b))) :=
      measure_biUnion_finset_le _ _
    _ = ENNReal.ofReal ((τ * (1 + δ)) ^ 2) * ∑ b ∈ U, volume (Metric.closedBall (z b) (r b)) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← mul_assoc, volume_closedBall_scale (z b) (r b) (by positivity)]
    _ ≤ ENNReal.ofReal ((τ * (1 + δ)) ^ 2) *
          ∑ b ∈ U, ((t : ℝ≥0∞)⁻¹ * ∫⁻ y in Metric.closedBall (z b) (r b), ‖g y‖ₑ) := by
      gcongr with b _; exact hball_bound b
    _ = ENNReal.ofReal ((τ * (1 + δ)) ^ 2 / (t : ℝ)) *
          ∫⁻ y in ⋃ b ∈ U, Metric.closedBall (z b) (r b), ‖g y‖ₑ := by
      rw [← Finset.mul_sum, ← mul_assoc,
        lintegral_biUnion_finset hdisj_small (fun _ _ ↦ Metric.isClosed_closedBall.measurableSet),
        div_eq_mul_inv, ENNReal.ofReal_mul (sq_nonneg _),
        ENNReal.ofReal_inv_of_pos (NNReal.coe_pos.2 ht), ENNReal.ofReal_coe_nnreal]
    _ ≤ ENNReal.ofReal ((τ * (1 + δ)) ^ 2 / (t : ℝ)) * ∫⁻ y, ‖g y‖ₑ := by
      gcongr; exact Measure.restrict_le_self

private lemma measure_isCompact_hlMaximalENNReal_gt_le (g : ℝ2 → ℝ) {t : ℝ≥0} (ht : 0 < t)
    {K : Set ℝ2} (hK : IsCompact K) (hK_sub : K ⊆ {x | (t : ℝ≥0∞) < hlMaximalENNReal g x}) :
    volume K ≤ ENNReal.ofReal (9 / (t : ℝ)) * ∫⁻ x, ‖g x‖ₑ := by
  set I : ℝ≥0∞ := ∫⁻ x, ‖g x‖ₑ
  by_cases hI_top : I = ⊤
  · rw [hI_top, ENNReal.mul_top
      (ENNReal.ofReal_pos.2 (div_pos (by norm_num) (NNReal.coe_pos.2 ht))).ne']; exact le_top
  · have hcont : ContinuousAt
        (fun ε : ℝ ↦ ENNReal.ofReal (((3 + ε) * (1 + ε)) ^ 2 / (t : ℝ)) * I) 0 :=
      ENNReal.Tendsto.mul_const
        (ENNReal.continuous_ofReal.continuousAt.comp (by fun_prop)) (Or.inr hI_top)
    have h0 : ENNReal.ofReal (((3 + (0 : ℝ)) * (1 + 0)) ^ 2 / (t : ℝ)) * I =
        ENNReal.ofReal (9 / (t : ℝ)) * I := by norm_num
    rw [← h0]
    refine ge_of_tendsto (hcont.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
      (eventually_nhdsWithin_of_forall fun ε hε ↦ ?_)
    simp only [mem_Ioi] at hε
    exact measure_isCompact_hlMaximalENNReal_gt_le_scaled g ht hK hK_sub hε (by linarith)

/-- Weak-$(1, 1)$ inequality for the planar uncentered Hardy–Littlewood maximal operator. -/
theorem meas_hlMaximalENNReal_gt_le (g : EuclideanSpace ℝ (Fin 2) → ℝ)
    {t : ℝ≥0} (ht : 0 < t) :
    volume {x | (t : ℝ≥0∞) < hlMaximalENNReal g x} ≤
      ENNReal.ofReal (9 / (t : ℝ)) * ∫⁻ x, ‖g x‖ₑ := by
  have hmeas : MeasurableSet {x | (t : ℝ≥0∞) < hlMaximalENNReal g x} :=
    measurableSet_lt measurable_const (hlMaximalENNReal_measurable g)
  rw [hmeas.measure_eq_iSup_isCompact volume]
  exact iSup₂_le fun K hK_sub ↦ iSup_le fun hK ↦
    measure_isCompact_hlMaximalENNReal_gt_le g ht hK hK_sub

/-! ### 4. Strong-(q, q) Marcinkiewicz Interpolation -/

private noncomputable def upperTrunc (f : ℝ2 → ℝ) (s : ℝ) (x : ℝ2) : ℝ :=
  if s < ‖f x‖ then f x else 0

private lemma hlMaximalENNReal_le_upperTrunc_add (f : ℝ2 → ℝ) (t : ℝ) (x : ℝ2) :
    hlMaximalENNReal f x ≤
      hlMaximalENNReal (upperTrunc f (t / 2)) x + ENNReal.ofReal (t / 2) := by
  refine iSup_le fun ⟨⟨z, r⟩, hr, hx⟩ ↦ ?_
  calc (volume (Metric.closedBall z r))⁻¹ * ∫⁻ y in Metric.closedBall z r, ‖f y‖ₑ
      ≤ (volume (Metric.closedBall z r))⁻¹ *
          ∫⁻ y in Metric.closedBall z r, (‖upperTrunc f (t / 2) y‖ₑ + ENNReal.ofReal (t / 2)) := by
        gcongr with y; unfold upperTrunc; split_ifs with h
        · exact le_self_add
        · push Not at h; simp only [eNorm_zero, zero_add, Real.eNorm_eq_ofReal_abs]
          exact ENNReal.ofReal_le_ofReal (by rwa [Real.norm_eq_abs] at h)
    _ = ballAvgENNReal (upperTrunc f (t / 2)) z r +
          ((volume (Metric.closedBall z r))⁻¹ * volume (Metric.closedBall z r)) *
            ENNReal.ofReal (t / 2) := by
        unfold ballAvgENNReal; rw [lintegral_add_right _ measurable_const, setLIntegral_const]; ring
    _ ≤ hlMaximalENNReal (upperTrunc f (t / 2)) x + ENNReal.ofReal (t / 2) := by
        rw [ENNReal.inv_mul_cancel (volume_closedBall_pos hr).ne' (volume_closedBall_ne_top z r),
          one_mul]
        exact add_le_add_left (ballAvgENNReal_le_hlMaximalENNReal hr hx) _

private lemma meas_hlMaximalENNReal_ofReal_gt_le (f : ℝ2 → ℝ) {t : ℝ} (ht : 0 < t) :
    volume {x | ENNReal.ofReal t < hlMaximalENNReal f x} ≤
      ENNReal.ofReal (18 / t) * ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ := by
  let t₂ : ℝ≥0 := ⟨t / 2, by positivity⟩
  have ht₂ : 0 < t₂ := by change 0 < t / 2; positivity
  have ht2_eq : (t₂ : ℝ≥0∞) = ENNReal.ofReal (t / 2) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  have hsub : {x | ENNReal.ofReal t < hlMaximalENNReal f x} ⊆
      {x | (t₂ : ℝ≥0∞) < hlMaximalENNReal (upperTrunc f (t / 2)) x} := by
    intro x hx; rw [mem_ofPred_eq] at hx ⊢; rw [ht2_eq]
    have h1 := hx.trans_le (hlMaximalENNReal_le_upperTrunc_add f t x)
    have hsplit : ENNReal.ofReal t = ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    rw [hsplit] at h1; exact (ENNReal.add_lt_add_iff_right ENNReal.ofReal_ne_top).1 h1
  calc volume {x | ENNReal.ofReal t < hlMaximalENNReal f x}
      ≤ volume {x | (t₂ : ℝ≥0∞) < hlMaximalENNReal (upperTrunc f (t / 2)) x} := measure_mono hsub
    _ ≤ ENNReal.ofReal (9 / (t₂ : ℝ)) * ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ :=
        meas_hlMaximalENNReal_gt_le _ ht₂
    _ = ENNReal.ofReal (18 / t) * ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ := by
        congr 2; change 9 / (t / 2) = 18 / t; ring

private lemma lintegral_enorm_upperTrunc {f : ℝ2 → ℝ}
    (hf : AEStronglyMeasurable f volume) {t : ℝ} (ht : 0 < t) :
    ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ =
      ENNReal.ofReal (t / 2) * volume {x | t / 2 < ‖f x‖} +
        ∫⁻ s in Ioi (t / 2), volume {x | s < ‖f x‖} := by
  have ht2 : 0 ≤ t / 2 := by positivity
  have hnorm_eq : ∀ x, ‖upperTrunc f (t / 2) x‖ =
      if t / 2 < ‖f x‖ then ‖f x‖ else 0 := fun x ↦ by unfold upperTrunc; split_ifs <;> simp
  have hae_meas : AEMeasurable (fun x ↦ ‖upperTrunc f (t / 2) x‖) volume := by
    have h_ind : (fun x ↦ ‖upperTrunc f (t / 2) x‖) =
        {x | t / 2 < ‖f x‖}.indicator (fun x ↦ ‖f x‖) := by
      ext x; rw [hnorm_eq, indicator_apply]; rfl
    rw [h_ind]
    exact hf.norm.aemeasurable.indicator₀ (hf.norm.aemeasurable.nullMeasurable measurableSet_Ioi)
  rw [lintegral_congr fun x ↦ (ofReal_norm _).symm,
    MeasureTheory.lintegral_eq_lintegral_meas_lt volume
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hae_meas,
    (Ioc_union_Ioi_eq_Ioi ht2).symm,
    lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
  congr 1
  · have hcongr : ∀ s ∈ Ioc (0 : ℝ) (t / 2),
        volume {x | s < ‖upperTrunc f (t / 2) x‖} = volume {x | t / 2 < ‖f x‖} := by
      intro s ⟨hs0, hst⟩; congr 1; ext x; simp only [mem_ofPred_eq, hnorm_eq]
      split_ifs with h
      · exact iff_of_true (lt_of_le_of_lt hst h) h
      · exact iff_of_false (not_lt_of_ge hs0.le) h
    rw [setLIntegral_congr_fun measurableSet_Ioc hcongr, setLIntegral_const,
      Real.volume_Ioc, sub_zero, mul_comm]
  · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    simp only [mem_Ioi] at hs; congr 1; ext x; simp only [mem_ofPred_eq, hnorm_eq]
    split_ifs with h
    · rfl
    · exact iff_of_false (not_lt_of_ge (le_of_lt (ht2.trans_lt hs))) fun h' ↦ h (hs.trans h')

private lemma lintegral_Ioi_half_mul_rpow (F : ℝ → ℝ≥0∞) (q : ℝ) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (18 * t ^ (q - 2)) * (ENNReal.ofReal (t / 2) * F (t / 2)) =
      ENNReal.ofReal (9 * 2 ^ q) * ∫⁻ u in Ioi (0 : ℝ), F u * ENNReal.ofReal (u ^ (q - 1)) := by
  let e : ℝ ≃ᵐ ℝ := (Homeomorph.smul (Units.mk0 (2 : ℝ)⁻¹ (by norm_num))).toMeasurableEquiv
  have hmap : Measure.map e volume = ENNReal.ofReal 2 • volume := by
    have hsmul := Measure.map_addHaar_smul (volume : Measure ℝ) (by norm_num : (2 : ℝ)⁻¹ ≠ 0)
    change Measure.map e volume = _ at hsmul
    rw [hsmul, Module.finrank_self ℝ, pow_one, inv_inv, abs_of_pos (by norm_num)]
  let G : ℝ → ℝ≥0∞ := fun u ↦ F u * ENNReal.ofReal (u ^ (q - 1))
  have h_ind_et : ∀ t : ℝ,
      (Ioi (0 : ℝ)).indicator G (e t) = (Ioi (0 : ℝ)).indicator (fun x ↦ G (x / 2)) t := by
    intro t; have het : e t = t / 2 := by simp [e, smul_eq_mul, inv_mul_eq_div]
    rw [het]; by_cases ht : 0 < t <;>
      simp [ht, show 0 < t / 2 ↔ 0 < t by constructor <;> intro <;> linarith]
  have hsub : ∫⁻ u in Ioi (0 : ℝ), G u = ENNReal.ofReal 2⁻¹ * ∫⁻ t in Ioi (0 : ℝ), G (t / 2) := by
    have h1 := lintegral_map_equiv ((Ioi (0 : ℝ)).indicator G) e (μ := volume)
    rw [hmap, lintegral_smul_measure, lintegral_indicator measurableSet_Ioi, smul_eq_mul] at h1
    simp_rw [h_ind_et] at h1; rw [lintegral_indicator measurableSet_Ioi] at h1
    rw [← h1, ← mul_assoc, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2⁻¹),
      inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.ofReal_one, one_mul]
  calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (18 * t ^ (q - 2)) * (ENNReal.ofReal (t / 2) * F (t / 2))
      = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (9 * 2 ^ q) * (ENNReal.ofReal 2⁻¹ * G (t / 2)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_; simp only [mem_Ioi] at ht
        have h1 : ENNReal.ofReal (18 * t ^ (q - 2)) * ENNReal.ofReal (t / 2) =
            ENNReal.ofReal (9 * 2 ^ q * (2⁻¹ * (t / 2) ^ (q - 1))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
          have ht_rpow : t ^ (q - 2) * t = t ^ (q - 1) := by
            conv_lhs => rhs; rw [← Real.rpow_one t]
            rw [← Real.rpow_add ht]; ring_nf
          have h2q : (2 : ℝ) ^ q * (2⁻¹ * ((2 : ℝ) ^ (q - 1))⁻¹) = 1 := by
            rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg_one,
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
              ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; ring_nf; exact Real.rpow_zero 2
          calc 18 * t ^ (q - 2) * (t / 2) = 9 * (1 * t ^ (q - 1)) := by rw [← ht_rpow]; ring
            _ = 9 * (((2 : ℝ) ^ q * (2⁻¹ * ((2 : ℝ) ^ (q - 1))⁻¹)) * t ^ (q - 1)) := by rw [h2q]
            _ = 9 * 2 ^ q * (2⁻¹ * (t / 2) ^ (q - 1)) := by
              rw [Real.div_rpow ht.le (by norm_num)]; ring
        dsimp only [G]
        rw [← mul_assoc, h1, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]; ring
    _ = ENNReal.ofReal (9 * 2 ^ q) * (ENNReal.ofReal 2⁻¹ * ∫⁻ t in Ioi (0 : ℝ), G (t / 2)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (9 * 2 ^ q) * ∫⁻ u in Ioi (0 : ℝ), G u := by rw [← hsub]

private lemma lintegral_Ioi_tail_swap {F : ℝ → ℝ≥0∞} (hF : Measurable F) {q : ℝ} (hq : 1 < q) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (18 * t ^ (q - 2)) * ∫⁻ s in Ioi (t / 2), F s =
      ENNReal.ofReal (9 * 2 ^ q / (q - 1)) *
        ∫⁻ s in Ioi (0 : ℝ), F s * ENNReal.ofReal (s ^ (q - 1)) := by
  let μ₀ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let R : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < 2 * p.2}
  let f₁ : ℝ → ℝ≥0∞ := fun u ↦ ENNReal.ofReal (18 * u ^ (q - 2))
  let K : ℝ × ℝ → ℝ≥0∞ := fun p ↦ f₁ p.1 * F p.2
  have hf₁_meas : Measurable f₁ :=
    ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
  have hR_meas : MeasurableSet R :=
    measurableSet_lt measurable_fst (measurable_const.mul measurable_snd)
  have h_lhs :
      ∫⁻ t in Ioi (0 : ℝ), f₁ t * ∫⁻ s in Ioi (t / 2), F s =
        ∫⁻ t, ∫⁻ s, R.indicator K (t, s) ∂μ₀ ∂μ₀ := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_; simp only [mem_Ioi] at ht
    have h_eq : (fun s ↦ R.indicator K (t, s)) = fun s ↦ f₁ t * (Ioi (t / 2)).indicator F s := by
      ext s; by_cases hs : t < 2 * s
      · simp [K, R, hs, show s ∈ Ioi (t / 2) from by rw [mem_Ioi]; linarith]
      · simp [K, R, hs, show s ∉ Ioi (t / 2) from by rw [mem_Ioi]; linarith]
    rw [h_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_indicator measurableSet_Ioi, Measure.restrict_restrict measurableSet_Ioi,
      inter_eq_left.2 (Ioi_subset_Ioi (by positivity))]
  have h_meas_pair : Measurable (Function.uncurry fun t s : ℝ ↦ R.indicator K (t, s)) :=
    ((hf₁_meas.comp measurable_fst).mul (hF.comp measurable_snd)).indicator hR_meas
  rw [h_lhs, lintegral_lintegral_swap h_meas_pair.aemeasurable,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_; simp only [mem_Ioi] at hs
  have h_eq : (fun t ↦ R.indicator K (t, s)) = fun t ↦ (Iio (2 * s)).indicator f₁ t * F s := by
    ext t; by_cases ht : t < 2 * s <;> simp [K, R, ht]
  have h_ae_ind : (Iio (2 * s)).indicator f₁ =ᵐ[μ₀] (Ioc 0 (2 * s)).indicator f₁ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      compl_mem_ae_iff.2 (measure_singleton (2 * s))] with t ht0 hne
    simp only [mem_Ioi] at ht0; simp only [mem_compl_iff, mem_singleton_iff] at hne
    by_cases hlt : t < 2 * s
    · simp [hlt, show t ∈ Ioc 0 (2 * s) from ⟨ht0, hlt.le⟩]
    · simp [hlt, show t ∉ Ioc 0 (2 * s) from fun h ↦ hlt (lt_of_le_of_ne h.2 hne)]
  rw [h_eq, lintegral_mul_const (F s) (hf₁_meas.indicator measurableSet_Iio),
    lintegral_congr_ae h_ae_ind, lintegral_indicator measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.2 Ioc_subset_Ioi_self]
  have hq2 : -1 < q - 2 := by linarith
  have h_intble : IntegrableOn (fun t : ℝ ↦ 18 * t ^ (q - 2)) (Ioc 0 (2 * s)) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)]
    exact (intervalIntegral.intervalIntegrable_rpow' hq2).const_mul 18
  rw [← ofReal_integral_eq_lintegral_ofReal h_intble
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by have := ht.1; positivity),
    ← intervalIntegral.integral_of_le (by positivity),
    intervalIntegral.integral_const_mul, integral_rpow (Or.inl hq2),
    show q - 2 + 1 = q - 1 by ring, Real.zero_rpow (by linarith : q - 1 ≠ 0), sub_zero,
    Real.mul_rpow (by norm_num) hs.le]
  have h2q : (2 : ℝ) ^ q = 2 * (2 : ℝ) ^ (q - 1) := by
    conv_lhs => rw [show q = 1 + (q - 1) by ring]
    rw [Real.rpow_add (by norm_num), Real.rpow_one]
  have h_alg : 18 * ((2 : ℝ) ^ (q - 1) * s ^ (q - 1) / (q - 1)) =
      9 * (2 : ℝ) ^ q / (q - 1) * s ^ (q - 1) := by rw [h2q]; ring
  rw [h_alg, ENNReal.ofReal_mul (by positivity)]; ring

private lemma lintegral_upperTrunc_le_rpow {f : ℝ2 → ℝ} {t q : ℝ} (ht : 0 < t) (hq : 1 < q) :
    ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ ≤
      ENNReal.ofReal ((t / 2) ^ (1 - q)) * ∫⁻ x, ‖f x‖ₑ ^ q := by
  have ht2 : 0 < t / 2 := by positivity
  calc ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ
      ≤ ∫⁻ x, ENNReal.ofReal ((t / 2) ^ (1 - q)) * ‖f x‖ₑ ^ q := by
        gcongr with x; unfold upperTrunc; split_ifs with h
        · rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by linarith),
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : 1 ≤ (t / 2) ^ (1 - q) * ‖f x‖ ^ (q - 1) := by
            have h1 := Real.rpow_le_rpow ht2.le h.le (by linarith : 0 ≤ q - 1)
            calc (1 : ℝ) = (t / 2) ^ (1 - q) * (t / 2) ^ (q - 1) := by
                  rw [← Real.rpow_add ht2]; ring_nf; exact (Real.rpow_zero _).symm
              _ ≤ (t / 2) ^ (1 - q) * ‖f x‖ ^ (q - 1) := by gcongr
          calc ‖f x‖ = 1 * ‖f x‖ := (one_mul _).symm
            _ ≤ ((t / 2) ^ (1 - q) * ‖f x‖ ^ (q - 1)) * ‖f x‖ := by gcongr
            _ = (t / 2) ^ (1 - q) * ‖f x‖ ^ q := by
              rw [mul_assoc]; congr 1; conv_rhs => rw [show q = (q - 1) + 1 by ring]
              rw [Real.rpow_add (ht2.trans h), Real.rpow_one]
        · simp
    _ = ENNReal.ofReal ((t / 2) ^ (1 - q)) * ∫⁻ x, ‖f x‖ₑ ^ q :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma ae_hlMaximalENNReal_ne_top_of_lintegral_rpow_ne_top {f : ℝ2 → ℝ} {q : ℝ} (hq : 1 < q)
    (hint : ∫⁻ x, ‖f x‖ₑ ^ q ≠ ⊤) :
    ∀ᵐ x ∂volume, hlMaximalENNReal f x ≠ ⊤ := by
  rw [ae_iff, show {a | ¬hlMaximalENNReal f a ≠ ⊤} = {x | hlMaximalENNReal f x = ⊤} by ext; simp]
  have h_le_n : ∀ n : ℕ, volume {x | hlMaximalENNReal f x = ⊤} ≤
      ENNReal.ofReal (18 * 2 ^ (q - 1) * ((n : ℝ) + 1) ^ (-q)) * ∫⁻ x, ‖f x‖ₑ ^ q := by
    intro n; set t : ℝ := (n : ℝ) + 1; have ht : 0 < t := by positivity
    have hsub : {x | hlMaximalENNReal f x = ⊤} ⊆ {x | ENNReal.ofReal t < hlMaximalENNReal f x} :=
      fun x hx ↦ by rw [mem_ofPred_eq] at hx ⊢; rw [hx]; exact ENNReal.ofReal_lt_top
    calc volume {x | hlMaximalENNReal f x = ⊤}
        ≤ volume {x | ENNReal.ofReal t < hlMaximalENNReal f x} := measure_mono hsub
      _ ≤ ENNReal.ofReal (18 / t) * ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ :=
          meas_hlMaximalENNReal_ofReal_gt_le f ht
      _ ≤ ENNReal.ofReal (18 / t) * (ENNReal.ofReal ((t / 2) ^ (1 - q)) * ∫⁻ x, ‖f x‖ₑ ^ q) := by
          gcongr; exact lintegral_upperTrunc_le_rpow ht hq
      _ = ENNReal.ofReal (18 * 2 ^ (q - 1) * t ^ (-q)) * ∫⁻ x, ‖f x‖ₑ ^ q := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]; congr 2
          rw [Real.div_rpow ht.le (by norm_num)]; simp only [div_eq_mul_inv]
          rw [← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (1 - q), neg_sub]
          have ht_pow : t⁻¹ * t ^ (1 - q) = t ^ (-q) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf
          calc 18 * t⁻¹ * (t ^ (1 - q) * (2 : ℝ) ^ (q - 1))
              = 18 * (2 : ℝ) ^ (q - 1) * (t⁻¹ * t ^ (1 - q)) := by ring
            _ = 18 * (2 : ℝ) ^ (q - 1) * t ^ (-q) := by rw [ht_pow]
  have htend : Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (18 * 2 ^ (q - 1) * ((n : ℝ) + 1) ^ (-q)) * ∫⁻ x, ‖f x‖ₑ ^ q)
      atTop (𝓝 0) := by
    rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 * ∫⁻ x, ‖f x‖ₑ ^ q by simp]
    refine ENNReal.Tendsto.mul_const (ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_)
      (Or.inr hint)
    have h_rpow : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-q)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < q)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa using tendsto_const_nhds.mul h_rpow
  exact le_bot_iff.1 (ge_of_tendsto' htend h_le_n)

/-- Sharp strong-$(q, q)$ Lebesgue integral bound for `hlMaximalENNReal` (`1 < q`). -/
theorem lintegral_hlMaximalENNReal_rpow_le_sharp {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AEStronglyMeasurable f volume) {q : ℝ} (hq : 1 < q) :
    ∫⁻ x, (hlMaximalENNReal f x) ^ q ≤
      ENNReal.ofReal (9 * 2 ^ q * q / (q - 1)) * ∫⁻ x, ‖f x‖ₑ ^ q := by
  have hq_pos : 0 < q := by linarith
  by_cases hrhs_top : ∫⁻ x, ‖f x‖ₑ ^ q = ⊤
  · rw [hrhs_top, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']; exact le_top
  let M_real : ℝ2 → ℝ := fun x ↦ (hlMaximalENNReal f x).toReal
  have h_ae_top := ae_hlMaximalENNReal_ne_top_of_lintegral_rpow_ne_top hq hrhs_top
  have h_lhs_eq : ∫⁻ x, (hlMaximalENNReal f x) ^ q = ∫⁻ x, ENNReal.ofReal (M_real x ^ q) := by
    refine lintegral_congr_ae ?_; filter_upwards [h_ae_top] with x hx; dsimp only [M_real]
    rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le, ENNReal.ofReal_toReal hx]
  have h_rhs_eq : ∫⁻ x, ‖f x‖ₑ ^ q = ∫⁻ x, ENNReal.ofReal (‖f x‖ ^ q) :=
    lintegral_congr fun x ↦ by
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  let μ_f : ℝ → ℝ≥0∞ := fun u ↦ volume {x | u < ‖f x‖}
  have hμf_meas : Measurable μ_f :=
    Antitone.measurable fun _ _ huv ↦ measure_mono fun _ hx ↦ huv.trans_lt hx
  let A : ℝ → ℝ≥0∞ := fun t ↦
    ENNReal.ofReal (18 * t ^ (q - 2)) * (ENNReal.ofReal (t / 2) * μ_f (t / 2))
  let B : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (18 * t ^ (q - 2)) * ∫⁻ s in Ioi (t / 2), μ_f s
  have h_tail_bound : ∀ t ∈ Ioi (0 : ℝ),
      volume {x | t < M_real x} * ENNReal.ofReal (t ^ (q - 1)) ≤ A t + B t := by
    intro t ht; simp only [mem_Ioi] at ht
    have hsub : {x | t < M_real x} ⊆ {x | ENNReal.ofReal t < hlMaximalENNReal f x} := by
      intro x hx; rw [mem_ofPred_eq] at hx ⊢
      have hx_top : hlMaximalENNReal f x ≠ ⊤ := by
        intro htop; dsimp only [M_real] at hx; simp [htop] at hx; linarith
      rwa [← ENNReal.ofReal_toReal hx_top, ENNReal.ofReal_lt_ofReal_iff_of_nonneg ht.le]
    have hweak : volume {x | t < M_real x} ≤
        ENNReal.ofReal (18 / t) * ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ :=
      (measure_mono hsub).trans (meas_hlMaximalENNReal_ofReal_gt_le f ht)
    calc volume {x | t < M_real x} * ENNReal.ofReal (t ^ (q - 1))
        ≤ (ENNReal.ofReal (18 / t) * ENNReal.ofReal (t ^ (q - 1))) *
            ∫⁻ x, ‖upperTrunc f (t / 2) x‖ₑ := by
          rw [mul_right_comm]; exact mul_le_mul_left hweak _
      _ = ENNReal.ofReal (18 * t ^ (q - 2)) *
            (ENNReal.ofReal (t / 2) * μ_f (t / 2) + ∫⁻ s in Ioi (t / 2), μ_f s) := by
          rw [lintegral_enorm_upperTrunc hf ht, ← ENNReal.ofReal_mul (by positivity)]; congr 2
          have ht_pow : t⁻¹ * t ^ (q - 1) = t ^ (q - 2) := by
            rw [← Real.rpow_neg_one, ← Real.rpow_add ht]; ring_nf
          calc 18 / t * t ^ (q - 1) = 18 * (t⁻¹ * t ^ (q - 1)) := by ring
            _ = 18 * t ^ (q - 2) := by rw [ht_pow]
      _ = A t + B t := mul_add _ _ _
  have hA_meas : Measurable A :=
    (ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))).mul
      ((ENNReal.measurable_ofReal.comp (measurable_id.div_const 2)).mul
        (hμf_meas.comp (measurable_id.div_const 2)))
  have h_sum_int :
      ∫⁻ t in Ioi (0 : ℝ), volume {x | t < M_real x} * ENNReal.ofReal (t ^ (q - 1)) ≤
        ENNReal.ofReal (9 * 2 ^ q + 9 * 2 ^ q / (q - 1)) *
          ∫⁻ s in Ioi (0 : ℝ), μ_f s * ENNReal.ofReal (s ^ (q - 1)) := by
    calc ∫⁻ t in Ioi (0 : ℝ), volume {x | t < M_real x} * ENNReal.ofReal (t ^ (q - 1))
        ≤ ∫⁻ t in Ioi (0 : ℝ), (A t + B t) := setLIntegral_mono' measurableSet_Ioi h_tail_bound
      _ = (∫⁻ t in Ioi (0 : ℝ), A t) + (∫⁻ t in Ioi (0 : ℝ), B t) := lintegral_add_left hA_meas _
      _ = ENNReal.ofReal (9 * 2 ^ q + 9 * 2 ^ q / (q - 1)) *
            ∫⁻ s in Ioi (0 : ℝ), μ_f s * ENNReal.ofReal (s ^ (q - 1)) := by
          dsimp only [A, B]
          simp only [lintegral_Ioi_half_mul_rpow μ_f q, lintegral_Ioi_tail_swap hμf_meas hq]
          rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [h_lhs_eq, MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul volume
      (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
      (hlMaximalENNReal_measurable f).ennreal_toReal.aemeasurable hq_pos,
    h_rhs_eq, MeasureTheory.lintegral_rpow_eq_lintegral_meas_lt_mul volume
      (Eventually.of_forall fun _ ↦ norm_nonneg _) hf.norm.aemeasurable hq_pos]
  calc ENNReal.ofReal q *
        ∫⁻ t in Ioi (0 : ℝ), volume {x | t < M_real x} * ENNReal.ofReal (t ^ (q - 1))
      ≤ ENNReal.ofReal q *
          (ENNReal.ofReal (9 * 2 ^ q + 9 * 2 ^ q / (q - 1)) *
            ∫⁻ s in Ioi (0 : ℝ), μ_f s * ENNReal.ofReal (s ^ (q - 1))) := by gcongr
    _ = ENNReal.ofReal (9 * 2 ^ q * q / (q - 1)) *
          (ENNReal.ofReal q * ∫⁻ s in Ioi (0 : ℝ), μ_f s * ENNReal.ofReal (s ^ (q - 1))) := by
        rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hq_pos.le,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; have hq1 : q - 1 ≠ 0 := sub_ne_zero.2 hq.ne'; field_simp; ring

/-- Strong-$(q, q)$ Lebesgue integral bound for `hlMaximalENNReal` (`1 < q`). -/
theorem lintegral_hlMaximalENNReal_rpow_le {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hf : AEStronglyMeasurable f volume) {q : ℝ} (hq : 1 < q) :
    ∫⁻ x, (hlMaximalENNReal f x) ^ q ≤
      ENNReal.ofReal (18 * 2 ^ q * q / (q - 1)) * ∫⁻ x, ‖f x‖ₑ ^ q :=
  (lintegral_hlMaximalENNReal_rpow_le_sharp hf hq).trans (by gcongr; norm_num)

/-! ### 5. Real-Valued Maximal Operator and L^q Integral Bounds -/

/-- Real-valued uncentered Hardy–Littlewood maximal function on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def hlMaximal (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (hlMaximalENNReal f x).toReal

/-- Definitional unfolding of `hlMaximal`. -/
theorem hlMaximal_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    hlMaximal f x = (hlMaximalENNReal f x).toReal := rfl

/-- Pointwise nonnegativity of `hlMaximal`. -/
theorem hlMaximal_nonneg (f : EuclideanSpace ℝ (Fin 2) → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ hlMaximal f x := ENNReal.toReal_nonneg

/-- Borel measurability of `hlMaximal f`. -/
theorem hlMaximal_measurable (f : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Measurable (hlMaximal f) := (hlMaximalENNReal_measurable f).ennreal_toReal

/-- Domination of closed-ball averages by `hlMaximal` where `hlMaximalENNReal f x ≠ ⊤`. -/
theorem setAverage_le_hlMaximal {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.closedBall z r)
    (hf : IntegrableOn f (Metric.closedBall z r) volume) (hfin : hlMaximalENNReal f x ≠ ⊤) :
    (volume.real (Metric.closedBall z r))⁻¹ * ∫ y in Metric.closedBall z r, |f y| ≤
      hlMaximal f x :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (setAverage_le_hlMaximalENNReal hr hx hf)

/-- Domination of open-ball averages by `hlMaximal` where `hlMaximalENNReal f x ≠ ⊤`. -/
theorem setAverage_ball_le_hlMaximal {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z x : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r) (hx : x ∈ Metric.ball z r)
    (hf : IntegrableOn f (Metric.ball z r) volume) (hfin : hlMaximalENNReal f x ≠ ⊤) :
    (volume.real (Metric.ball z r))⁻¹ * ∫ y in Metric.ball z r, |f y| ≤
      hlMaximal f x :=
  (ENNReal.ofReal_le_iff_le_toReal hfin).1 (setAverage_ball_le_hlMaximalENNReal hr hx hf)

/-- Domination of closed-ball averages by `hlMaximal` for globally bounded functions. -/
theorem setAverage_le_hlMaximal_of_bdd {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {z x : EuclideanSpace ℝ (Fin 2)} {r M : ℝ} (hr : 0 < r) (hx : x ∈ Metric.closedBall z r)
    (hf : IntegrableOn f (Metric.closedBall z r) volume) (hbdd : ∀ y, |f y| ≤ M) :
    (volume.real (Metric.closedBall z r))⁻¹ * ∫ y in Metric.closedBall z r, |f y| ≤
      hlMaximal f x :=
  setAverage_le_hlMaximal hr hx hf
    ((hlMaximalENNReal_le_of_le hbdd x).trans_lt ENNReal.ofReal_lt_top).ne

private lemma lintegral_enorm_rpow_lt_top_of_memLp {f : ℝ2 → ℝ} {q : ℝ} (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) volume) : ∫⁻ x, ‖f x‖ₑ ^ q < ⊤ := by
  have hq_pos : 0 < q := by linarith
  have hf_rpow : Integrable (fun x ↦ ‖f x‖ ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq_pos.le] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
  have h1 := hf_rpow.lintegral_lt_top
  have heq : (fun x ↦ ENNReal.ofReal (‖f x‖ ^ q)) = fun x ↦ ‖f x‖ₑ ^ q := by
    ext x; rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hq_pos.le]
  rwa [heq] at h1

/-- If `f ∈ L^q(ℝ²)` with `1 < q`, then `hlMaximal f ∈ L^q(ℝ²)`. -/
theorem memLp_hlMaximal {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    MemLp (hlMaximal f) (ENNReal.ofReal q) volume := by
  have hq_pos : 0 < q := by linarith
  have hlhs_lt_top : ∫⁻ x, (hlMaximalENNReal f x) ^ q < ⊤ :=
    (lintegral_hlMaximalENNReal_rpow_le hf.aestronglyMeasurable hq).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lintegral_enorm_rpow_lt_top_of_memLp hq hf))
  rw [← integrable_norm_rpow_iff (hlMaximal_measurable f).aestronglyMeasurable
      (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hq_pos.le]
  refine ⟨((hlMaximal_measurable f).norm.pow_const q).aestronglyMeasurable, ?_⟩
  change ∫⁻ x, ‖‖hlMaximal f x‖ ^ q‖ₑ < ⊤
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hlhs_lt_top
  rw [Real.eNorm_eq_ofReal_abs, Real.norm_of_nonneg (hlMaximal_nonneg f x),
    abs_of_nonneg (Real.rpow_nonneg (hlMaximal_nonneg f x) _),
    hlMaximal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le]
  exact ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le hq_pos.le

private lemma integrable_hlMaximal_rpow {f : ℝ2 → ℝ} {q : ℝ} (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) volume) : Integrable (fun x ↦ (hlMaximal f x) ^ q) volume := by
  have hq_pos : 0 < q := by linarith
  simpa [ENNReal.toReal_ofReal hq_pos.le, Real.norm_of_nonneg (hlMaximal_nonneg f _)] using
    (memLp_hlMaximal hq hf).integrable_norm_rpow (ENNReal.ofReal_pos.2 hq_pos).ne'
      ENNReal.ofReal_ne_top

/-- Global `L^q` integral bound for `hlMaximal` when `f ∈ L^q(ℝ²)` (`1 < q`). -/
theorem integral_hlMaximal_rpow_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) volume) :
    ∫ x, (hlMaximal f x) ^ q ≤ (18 * 2 ^ q * q / (q - 1)) * ∫ x, |f x| ^ q := by
  have hq_pos : 0 < q := by linarith
  have hf_int : Integrable (fun x ↦ |f x| ^ q) volume := by
    simpa [ENNReal.toReal_ofReal hq_pos.le, Real.norm_eq_abs] using
      hf.integrable_norm_rpow (ENNReal.ofReal_pos.2 hq_pos).ne' ENNReal.ofReal_ne_top
  have h_ae_top := ae_hlMaximalENNReal_ne_top_of_lintegral_rpow_ne_top hq
    (lintegral_enorm_rpow_lt_top_of_memLp hq hf).ne
  have hlhs_enn : ∫⁻ x, ENNReal.ofReal ((hlMaximal f x) ^ q) =
      ∫⁻ x, (hlMaximalENNReal f x) ^ q := by
    refine lintegral_congr_ae ?_; filter_upwards [h_ae_top] with x hx
    rw [hlMaximal_def, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hq_pos.le,
      ENNReal.ofReal_toReal hx]
  have hrhs_enn : ∫⁻ x, ENNReal.ofReal (|f x| ^ q) = ∫⁻ x, ‖f x‖ₑ ^ q :=
    lintegral_congr fun x ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq_pos.le]
  have hconst_nn : 0 ≤ 18 * 2 ^ q * q / (q - 1) := by positivity
  have h_enn_bound : ENNReal.ofReal (∫ x, (hlMaximal f x) ^ q) ≤
      ENNReal.ofReal ((18 * 2 ^ q * q / (q - 1)) * ∫ x, |f x| ^ q) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_hlMaximal_rpow hq hf)
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hlMaximal_nonneg f x) _),
      ENNReal.ofReal_mul hconst_nn, ofReal_integral_eq_lintegral_ofReal hf_int
        (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _), hlhs_enn, hrhs_enn]
    exact lintegral_hlMaximalENNReal_rpow_le hf.aestronglyMeasurable hq
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hconst_nn
    (integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _))).1 h_enn_bound

/-- Set-integral `L^q` bound for `hlMaximal` over any subset `S ⊆ ℝ²` (`1 < q`). -/
theorem setIntegral_hlMaximal_rpow_le {f : EuclideanSpace ℝ (Fin 2) → ℝ} {q : ℝ} (hq : 1 < q)
    (hf : MemLp f (ENNReal.ofReal q) volume) (S : Set (EuclideanSpace ℝ (Fin 2))) :
    ∫ x in S, (hlMaximal f x) ^ q ≤ (18 * 2 ^ q * q / (q - 1)) * ∫ x, |f x| ^ q :=
  (setIntegral_le_integral (integrable_hlMaximal_rpow hq hf)
    (Eventually.of_forall fun x ↦ Real.rpow_nonneg (hlMaximal_nonneg f x) _)).trans
    (integral_hlMaximal_rpow_le hq hf)

/-! ### 6. Concrete Non-Degenerate Witness -/

/-- Explicit witness: for the unit closed disc indicator `f`, `hlMaximalENNReal f 0 = 1`,
`hlMaximal f 0 = 1`, and `f ∈ L^2(ℝ²)`. -/
theorem hlMaximal_indicator_closedBall_zero :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ :=
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).indicator (fun _ ↦ (1 : ℝ))
    hlMaximalENNReal f 0 = 1 ∧ hlMaximal f 0 = 1 ∧ MemLp f (ENNReal.ofReal 2) volume := by
  intro f
  have hbdd : ∀ y, |f y| ≤ 1 := fun y ↦ by by_cases hy : y ∈ Metric.closedBall 0 1 <;> simp [f, hy]
  have h_ge : (1 : ℝ≥0∞) ≤ hlMaximalENNReal f 0 := by
    have hint : ∫⁻ y in Metric.closedBall (0 : ℝ2) 1, ‖f y‖ₑ =
        volume (Metric.closedBall (0 : ℝ2) 1) := by
      rw [setLIntegral_congr_fun (g := fun _ ↦ (1 : ℝ≥0∞))
        Metric.isClosed_closedBall.measurableSet (fun y hy ↦ by simp [f, hy]),
        setLIntegral_const, one_mul]
    calc (1 : ℝ≥0∞) = ballAvgENNReal f 0 1 := by
          unfold ballAvgENNReal
          rw [hint, ENNReal.inv_mul_cancel (volume_closedBall_pos zero_lt_one).ne'
            (volume_closedBall_ne_top _ _)]
      _ ≤ hlMaximalENNReal f 0 :=
          ballAvgENNReal_le_hlMaximalENNReal zero_lt_one (Metric.mem_closedBall_self zero_le_one)
  have henn : hlMaximalENNReal f 0 = 1 :=
    le_antisymm (by simpa using hlMaximalENNReal_le_of_le hbdd 0) h_ge
  refine ⟨henn, by simp [hlMaximal_def, henn], memLp_indicator_const (ENNReal.ofReal 2)
    (Metric.isClosed_closedBall (x := (0 : ℝ2)) (ε := 1)).nullMeasurableSet
    (1 : ℝ) (Or.inr (volume_closedBall_ne_top 0 1))⟩

end PlanarMaximal
