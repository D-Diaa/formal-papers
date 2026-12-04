module

public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Volume Entropy, Poincaré Series, and Critical Exponent

Asymptotic exponential volume growth rate (`MeasureTheory.volumeEntropy`) of a measure on a
pseudometric space and the Poincaré series (`MeasureTheory.poincareSeries`,
`MeasureTheory.poincareSeriesOf`) and critical exponent (`MeasureTheory.criticalExponent`,
`MeasureTheory.criticalExponentOf`) of an isometric group action, evaluated faithfully in `EReal`
via `ENNReal.log` (mapping zero measures to `⊥` and infinite-ball measures to `⊤`).

## Main declarations

- `volumeEntropy`, `volumeEntropy_eq_bot_iff`, `volumeEntropy_eq_top_of_measure_ball_eq_top`,
  `volumeEntropy_eq_limsup_closedBall`, `volumeEntropy_congr_basepoint`,
  `volumeEntropy_mono_measure`, `volumeEntropy_smul`, `volumeEntropy_map_of_isometry`
- `volumeEntropy_le_of_eventually_ball_le`, `exists_closedBall_le_mul_exp_of_volumeEntropy_lt`,
  `lintegral_exp_neg_lt_top_of_volumeEntropy_lt`, `integrable_exp_neg_of_volumeEntropy_lt`,
  `volumeEntropy_le_of_lintegral_exp_neg_lt_top`
- `poincareSeriesOf`, `criticalExponentOf`, `criticalExponentOf_eq_volumeEntropy_map_count`,
  `criticalExponentOf_eq_limsup_encard`, `poincareSeries`, `criticalExponent`,
  `criticalExponent_congr_basepoint`, `volumeEntropy_eq_criticalExponent_of_cocompact`
- Examples: `volumeEntropy_volume_real`, `volumeEntropy_volume_euclideanSpace`,
  `volumeEntropy_count_real`, `criticalExponent_zmultiples_real`,
  `criticalExponentOf_binaryTree`, `volumeEntropy_binaryTree`
-/

open Filter Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### Private `EReal` limsup helpers -/

private lemma tendsto_coe_ereal {α : Type*} {l : Filter α} {f : α → ℝ} {a : ℝ}
    (hf : Tendsto f l (𝓝 a)) : Tendsto (fun x ↦ (f x : EReal)) l (𝓝 (a : EReal)) :=
  (EReal.continuous_coe_iff.mpr continuous_id).continuousAt.tendsto.comp hf

private lemma tendsto_ereal_const_div_atTop (a : ℝ) :
    Tendsto (fun R : ℝ ↦ (a : EReal) / (R : EReal)) atTop (𝓝 0) :=
  (tendsto_coe_ereal (tendsto_const_nhds.div_atTop tendsto_id)).congr fun R ↦ EReal.coe_div a R

private lemma limsup_add_tendsto_zero {α : Type*} {l : Filter α} [NeBot l]
    {u v : α → EReal} (hv : Tendsto v l (𝓝 0)) : limsup (fun x ↦ u x + v x) l = limsup u l := by
  have hsup : limsup v l = 0 := hv.limsup_eq
  change limsup (u + v) l = limsup u l
  refine le_antisymm ?_
    (by simpa [hv.liminf_eq] using EReal.le_limsup_add (u := u) (v := v) (f := l))
  simpa [hsup] using EReal.limsup_add_le (u := u) (v := v) (f := l)
    (Or.inr (hsup ▸ EReal.zero_ne_top)) (Or.inr (hsup ▸ EReal.zero_ne_bot))

private lemma ereal_limsup_mul_le_of_tendsto_one {α : Type*} {l : Filter α}
    {u : α → EReal} {w : α → ℝ} (hw : Tendsto w l (𝓝 1)) :
    limsup (fun x ↦ u x * (w x : EReal)) l ≤ limsup u l := by
  refine le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_
  obtain ⟨a, ha₁, ha₂⟩ := EReal.exists_between_coe_real hb
  have hu : ∀ᶠ x in l, u x ≤ (a : EReal) := (eventually_lt_of_limsup_lt ha₁).mono fun _ h ↦ h.le
  have hlim : ∀ s : Set ℝ, Tendsto (fun t : ℝ ↦ ((a * t : ℝ) : EReal)) (𝓝[s] 1) (𝓝 (a : EReal)) :=
    fun s ↦ by
      have h1 : Tendsto (fun t : ℝ ↦ a * t) (𝓝[s] 1) (𝓝 (a * 1)) :=
        (continuous_const_mul a).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      rw [mul_one] at h1; exact tendsto_coe_ereal h1
  rcases le_or_gt 0 a with ha0 | ha0
  · refine (ge_of_tendsto (hlim (Ioi 1)) (eventually_nhdsWithin_of_forall fun t ht ↦
      limsup_le_of_le (by isBoundedDefault) ?_)).trans ha₂.le
    filter_upwards [hu, hw.eventually (Ioi_mem_nhds zero_lt_one),
      hw.eventually (Iic_mem_nhds ht)] with x hux hw0 hwt
    exact (mul_le_mul_of_nonneg_right hux (EReal.coe_nonneg.mpr hw0.le)).trans
      (by rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact mul_le_mul_of_nonneg_left hwt ha0)
  · refine (ge_of_tendsto (hlim (Iio 1)) (((eventually_nhdsWithin_of_eventually_nhds
      (Ioi_mem_nhds zero_lt_one)).and (eventually_nhdsWithin_of_forall fun _ ht ↦ ht)).mono
      fun t ⟨ht0, ht1⟩ ↦ limsup_le_of_le (by isBoundedDefault) ?_)).trans ha₂.le
    filter_upwards [hu, hw.eventually (Ici_mem_nhds ht1)] with x hux hwt
    exact (mul_le_mul_of_nonneg_right hux (EReal.coe_nonneg.mpr (ht0.le.trans hwt))).trans
      (by rw [← EReal.coe_mul, EReal.coe_le_coe_iff]; exact mul_le_mul_of_nonpos_left hwt ha0.le)

private lemma ereal_limsup_mul_eq_of_tendsto_one {α : Type*} {l : Filter α}
    {u : α → EReal} {w : α → ℝ} (hw : Tendsto w l (𝓝 1)) :
    limsup (fun x ↦ u x * (w x : EReal)) l = limsup u l := by
  refine le_antisymm (ereal_limsup_mul_le_of_tendsto_one hw) ?_
  have hcongr : (fun x ↦ (u x * (w x : EReal)) * ((w x)⁻¹ : ℝ)) =ᶠ[l] u :=
    (hw.eventually (Ioi_mem_nhds zero_lt_one)).mono fun x hwx ↦ by
      dsimp; rw [mul_assoc, ← EReal.coe_mul, mul_inv_cancel₀ hwx.ne', EReal.coe_one, mul_one]
  exact (limsup_congr hcongr.symm).trans_le
    (ereal_limsup_mul_le_of_tendsto_one (by simpa using hw.inv₀ one_ne_zero))

private lemma limsup_log_div_shift (f : ℝ → ℝ≥0∞) (c : ℝ) :
    limsup (fun R : ℝ ↦ ENNReal.log (f (R + c)) / (R : EReal)) atTop =
      limsup (fun R : ℝ ↦ ENNReal.log (f R) / (R : EReal)) atTop := by
  have hw : Tendsto (fun R : ℝ ↦ (R + c) / R) atTop (𝓝 1) :=
    (add_zero (1 : ℝ) ▸ (tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id) :
      Tendsto (fun R : ℝ ↦ (1 : ℝ) + c / R) atTop (𝓝 (1 + 0)))).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ by dsimp; field_simp [hR.ne'])
  have hcongr : (fun R : ℝ ↦ ENNReal.log (f (R + c)) / (R : EReal)) =ᶠ[atTop]
      (fun R : ℝ ↦ (ENNReal.log (f (R + c)) / ((R + c : ℝ) : EReal)) *
        (((R + c) / R : ℝ) : EReal)) := by
    filter_upwards [eventually_gt_atTop (max (0 : ℝ) (-c))] with R hR
    have hRc : 0 < R + c := by linarith [(le_max_right (0 : ℝ) (-c)).trans_lt hR]
    rw [EReal.coe_div]
    exact (EReal.div_mul_div_cancel (EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (EReal.coe_ne_zero.mpr hRc.ne')).symm
  rw [limsup_congr hcongr, ereal_limsup_mul_eq_of_tendsto_one hw]
  have hmap : map (fun R : ℝ ↦ R + c) atTop = atTop := by
    ext s; simp only [mem_map, mem_atTop_sets]
    exact ⟨fun ⟨a, ha⟩ ↦ ⟨a + c, fun b hb ↦ by simpa using ha (b - c) (by linarith)⟩,
      fun ⟨a, ha⟩ ↦ ⟨a - c, fun b hb ↦ ha (b + c) (by linarith)⟩⟩
  exact (limsup_comp (fun R : ℝ ↦ ENNReal.log (f R) / (R : EReal)) (· + c) atTop).trans
    (by rw [hmap])

private lemma limsup_log_mul_const_div (f : ℝ → ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) :
    limsup (fun R : ℝ ↦ ENNReal.log (c * f R) / (R : EReal)) atTop =
      limsup (fun R : ℝ ↦ ENNReal.log (f R) / (R : EReal)) atTop := by
  have hcongr : (fun R : ℝ ↦ ENNReal.log (c * f R) / (R : EReal)) =ᶠ[atTop]
      (fun R : ℝ ↦ ENNReal.log (f R) / (R : EReal) +
        ((Real.log c.toReal : ℝ) : EReal) / (R : EReal)) :=
    (eventually_gt_atTop (0 : ℝ)).mono fun R hR ↦ by
      dsimp; rw [ENNReal.log_mul_add, ENNReal.log_pos_real hc0 hc,
        EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr hR.le), add_comm]
  rw [limsup_congr hcongr]
  exact limsup_add_tendsto_zero (tendsto_ereal_const_div_atTop (Real.log c.toReal))

private lemma limsup_log_div_le_of_le_mul_shift {f g : ℝ → ℝ≥0∞} {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hc : c ≠ ⊤) (d : ℝ) (h : ∀ᶠ R in atTop, f R ≤ c * g (R + d)) :
    limsup (fun R : ℝ ↦ ENNReal.log (f R) / (R : EReal)) atTop ≤
      limsup (fun R : ℝ ↦ ENNReal.log (g R) / (R : EReal)) atTop :=
  (limsup_le_limsup (by
    filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with R hR hR0
    exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hR0)
      (ENNReal.log_le_log hR))).trans_eq
    ((limsup_log_mul_const_div (fun R ↦ g (R + d)) hc0 hc).trans (limsup_log_div_shift g d))

/-! ### Volume entropy -/

section VolumeEntropy

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The volume entropy of a measure `μ` on a pseudometric space `X` at basepoint `x₀`,
defined in `EReal` as $\limsup_{R \to \infty} \frac{\log \mu(B(x_0, R))}{R}$. -/
@[expose] public noncomputable def volumeEntropy (μ : Measure X) (x₀ : X) : EReal :=
  limsup (fun R : ℝ ↦ ENNReal.log (μ (Metric.ball x₀ R)) / (R : EReal)) atTop

public theorem volumeEntropy_def (μ : Measure X) (x₀ : X) :
    volumeEntropy μ x₀ =
      limsup (fun R : ℝ ↦ ENNReal.log (μ (Metric.ball x₀ R)) / (R : EReal)) atTop := rfl

@[simp]
public theorem volumeEntropy_zero (x₀ : X) : volumeEntropy (0 : Measure X) x₀ = ⊥ := by
  rw [volumeEntropy_def, limsup_congr (v := fun _ ↦ (⊥ : EReal)), limsup_const]
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  simp [EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hR) (EReal.coe_ne_top R)]

/-- If some metric ball around `x₀` has infinite `μ`-measure, then `volumeEntropy μ x₀ = ⊤`. -/
public theorem volumeEntropy_eq_top_of_measure_ball_eq_top {μ : Measure X} {x₀ : X} {R₀ : ℝ}
    (hR₀ : μ (Metric.ball x₀ R₀) = ⊤) : volumeEntropy μ x₀ = ⊤ := by
  rw [volumeEntropy_def, limsup_congr (v := fun _ ↦ (⊤ : EReal)), limsup_const]
  filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
  have htop : μ (Metric.ball x₀ R) = ⊤ :=
    top_unique (hR₀ ▸ measure_mono (Metric.ball_subset_ball ((le_max_left R₀ 1).trans hR)))
  rw [htop, ENNReal.log_top, EReal.top_div_of_pos_ne_top
    (EReal.coe_pos.mpr (by linarith [le_max_right R₀ 1])) (EReal.coe_ne_top R)]

public theorem measure_ball_lt_top_of_volumeEntropy_lt_top {μ : Measure X} {x₀ : X}
    (h : volumeEntropy μ x₀ < ⊤) (R : ℝ) : μ (Metric.ball x₀ R) < ⊤ :=
  lt_top_iff_ne_top.mpr fun htop ↦ h.ne (volumeEntropy_eq_top_of_measure_ball_eq_top htop)

public theorem measure_closedBall_lt_top_of_volumeEntropy_lt_top {μ : Measure X} {x₀ : X}
    (h : volumeEntropy μ x₀ < ⊤) (R : ℝ) : μ (Metric.closedBall x₀ R) < ⊤ :=
  (measure_mono (Metric.closedBall_subset_ball (lt_add_one R))).trans_lt
    (measure_ball_lt_top_of_volumeEntropy_lt_top h (R + 1))

/-- If some ball around `x₀` has positive `μ`-measure, then `0 ≤ volumeEntropy μ x₀`. -/
public theorem volumeEntropy_nonneg_of_exists_ball_pos {μ : Measure X} {x₀ : X}
    (h : ∃ R, 0 < μ (Metric.ball x₀ R)) : 0 ≤ volumeEntropy μ x₀ := by
  obtain ⟨R₀, hpos⟩ := h
  by_cases htop : μ (Metric.ball x₀ R₀) = ⊤
  · rw [volumeEntropy_eq_top_of_measure_ball_eq_top htop]; exact le_top
  refine (tendsto_ereal_const_div_atTop
    (Real.log (μ (Metric.ball x₀ R₀)).toReal)).limsup_eq.symm.trans_le (limsup_le_limsup ?_)
  filter_upwards [eventually_ge_atTop (max R₀ 1)] with R hR
  rw [← ENNReal.log_pos_real hpos.ne' htop]
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr (by linarith [le_max_right R₀ 1]))
    (ENNReal.log_le_log (measure_mono (Metric.ball_subset_ball ((le_max_left R₀ 1).trans hR))))

/-- Every nonzero measure on a pseudometric space has nonnegative volume entropy. -/
theorem volumeEntropy_nonneg_of_ne_zero {μ : Measure X} {x₀ : X} (hμ : μ ≠ 0) :
    0 ≤ volumeEntropy μ x₀ :=
  volumeEntropy_nonneg_of_exists_ball_pos <| by_contra fun hall ↦ by
    push Not at hall
    exact hμ <| Measure.measure_univ_eq_zero.mp <| by
      rw [show (Set.univ : Set X) = ⋃ n : ℕ, Metric.ball x₀ n by
        ext x; simp, measure_iUnion_null_iff]
      exact fun n ↦ le_antisymm (hall n) zero_le

@[simp]
theorem volumeEntropy_eq_bot_iff {μ : Measure X} {x₀ : X} : volumeEntropy μ x₀ = ⊥ ↔ μ = 0 :=
  ⟨fun h ↦ by_contra fun hμ ↦
    not_le_of_gt EReal.bot_lt_zero (h ▸ volumeEntropy_nonneg_of_ne_zero (x₀ := x₀) hμ),
   fun h ↦ h ▸ volumeEntropy_zero x₀⟩

/-- Volume entropy is unchanged when open balls are replaced by closed balls. -/
theorem volumeEntropy_eq_limsup_closedBall (μ : Measure X) (x₀ : X) :
    volumeEntropy μ x₀ =
      limsup (fun R : ℝ ↦ ENNReal.log (μ (Metric.closedBall x₀ R)) / (R : EReal)) atTop := by
  refine le_antisymm (limsup_le_limsup ?_)
    (limsup_log_div_le_of_le_mul_shift one_ne_zero ENNReal.one_ne_top 1
      (Eventually.of_forall fun R ↦ by
        rw [one_mul]; exact measure_mono (Metric.closedBall_subset_ball (lt_add_one R))))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  exact EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hR)
    (ENNReal.log_le_log (measure_mono Metric.ball_subset_closedBall))

/-- Volume entropy is independent of the choice of basepoint. -/
theorem volumeEntropy_congr_basepoint (μ : Measure X) (x₀ x₁ : X) :
    volumeEntropy μ x₀ = volumeEntropy μ x₁ := by
  have hle : ∀ a b : X, volumeEntropy μ a ≤ volumeEntropy μ b := fun a b ↦
    limsup_log_div_le_of_le_mul_shift one_ne_zero ENNReal.one_ne_top (dist a b)
      (Eventually.of_forall fun R ↦ by
        rw [one_mul]; refine measure_mono fun y hy ↦ ?_
        rw [Metric.mem_ball] at hy ⊢; linarith [dist_triangle y a b])
  exact le_antisymm (hle x₀ x₁) (hle x₁ x₀)

theorem volumeEntropy_mono_measure {μ ν : Measure X} (h : μ ≤ ν) (x₀ : X) :
    volumeEntropy μ x₀ ≤ volumeEntropy ν x₀ :=
  limsup_le_limsup (eventually_ge_atTop (0 : ℝ) |>.mono fun _ hR ↦
    EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hR) (ENNReal.log_le_log (h _)))

/-- Scaling a measure by a positive finite constant leaves volume entropy unchanged. -/
theorem volumeEntropy_smul {μ : Measure X} {c : ℝ≥0∞} (hc0 : c ≠ 0) (hc : c ≠ ⊤) (x₀ : X) :
    volumeEntropy (c • μ) x₀ = volumeEntropy μ x₀ := by
  simp only [volumeEntropy_def, smul_apply, smul_eq_mul]
  exact limsup_log_mul_const_div (fun R ↦ μ (Metric.ball x₀ R)) hc0 hc

theorem volumeEntropy_le_of_le_smul {μ ν : Measure X} {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (h : μ ≤ c • ν) (x₀ : X) : volumeEntropy μ x₀ ≤ volumeEntropy ν x₀ := by
  by_cases hc0 : c = 0
  · subst hc0; rw [zero_smul] at h
    exact ((volumeEntropy_mono_measure h x₀).trans_eq (volumeEntropy_zero x₀)).trans bot_le
  · exact (volumeEntropy_mono_measure h x₀).trans_eq (volumeEntropy_smul hc0 hc x₀)

/-- Pushforward along a measurable isometry preserves volume entropy. -/
theorem volumeEntropy_map_of_isometry {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace Y] {μ : Measure X} {f : X → Y} (hf : Isometry f) (hfm : Measurable f)
    (x₀ : X) : volumeEntropy (μ.map f) (f x₀) = volumeEntropy μ x₀ := by
  simp only [volumeEntropy_def]; congr 1; ext R
  rw [Measure.map_apply hfm Metric.isOpen_ball.measurableSet, hf.preimage_ball]

theorem volumeEntropy_map_isometryEquiv {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace X] [BorelSpace Y] (μ : Measure X) (e : X ≃ᵢ Y) (x₀ : X) :
    volumeEntropy (μ.map e) (e x₀) = volumeEntropy μ x₀ :=
  volumeEntropy_map_of_isometry e.isometry e.continuous.measurable x₀

/-! ### Exponential volume bounds and integrability -/

/-- An eventual exponential upper bound on ball volumes bounds the volume entropy from above. -/
theorem volumeEntropy_le_of_eventually_ball_le {μ : Measure X} {x₀ : X} {C : ℝ≥0∞} (hC : C ≠ ⊤)
    {h : ℝ} (hb : ∀ᶠ R in atTop, μ (Metric.ball x₀ R) ≤ C * ENNReal.ofReal (Real.exp (h * R))) :
    volumeEntropy μ x₀ ≤ (h : EReal) := by
  by_cases hC0 : C = 0
  · subst hC0; refine le_trans (le_of_eq ?_) bot_le
    rw [volumeEntropy_def, limsup_congr (v := fun _ ↦ (⊥ : EReal)), limsup_const]
    filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with R hR hR0
    rw [show μ (Metric.ball x₀ R) = 0 by simpa using hR, ENNReal.log_zero,
      EReal.bot_div_of_pos_ne_top (EReal.coe_pos.mpr hR0) (EReal.coe_ne_top R)]
  refine (limsup_le_limsup ?_).trans_eq (by
    rw [limsup_add_tendsto_zero (tendsto_ereal_const_div_atTop (Real.log C.toReal)), limsup_const])
  filter_upwards [hb, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  have hlog := ENNReal.log_le_log hR
  rw [ENNReal.log_mul_add, ENNReal.log_pos_real hC0 hC,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  have hdiv := EReal.div_le_div_right_of_nonneg (EReal.coe_nonneg.mpr hR0.le) hlog
  rwa [EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr hR0.le),
    show ((h * R : ℝ) : EReal) / (R : EReal) = (h : EReal) by
      rw [← EReal.coe_div, mul_div_cancel_right₀ h hR0.ne'], add_comm] at hdiv

/-- If `volumeEntropy μ x₀ < h`, then closed balls eventually have measure at most `exp (h * R)`. -/
theorem eventually_closedBall_le_exp_of_volumeEntropy_lt {μ : Measure X} {x₀ : X} {h : ℝ}
    (hlt : volumeEntropy μ x₀ < (h : EReal)) :
    ∀ᶠ R in atTop, μ (Metric.closedBall x₀ R) ≤ ENNReal.ofReal (Real.exp (h * R)) := by
  rw [volumeEntropy_eq_limsup_closedBall] at hlt
  filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_gt_atTop (0 : ℝ)] with R hR hR0
  have h1 := (EReal.div_lt_iff (EReal.coe_pos.mpr hR0) (EReal.coe_ne_top R)).mp hR
  rw [← EReal.coe_mul, ← Real.log_exp (h * R),
    ← ENNReal.log_ofReal_of_pos (Real.exp_pos (h * R)), ENNReal.log_lt_log_iff] at h1
  exact h1.le

/-- If `volumeEntropy μ x₀ < h`, then there exists `C > 0` such that every closed ball of radius
`R ≥ 0` has measure at most `C * exp (h * R)`. -/
theorem exists_closedBall_le_mul_exp_of_volumeEntropy_lt {μ : Measure X} {x₀ : X} {h : ℝ}
    (hlt : volumeEntropy μ x₀ < (h : EReal)) :
    ∃ C : ℝ, 0 < C ∧ ∀ R ≥ 0,
      μ (Metric.closedBall x₀ R) ≤ ENNReal.ofReal (C * Real.exp (h * R)) := by
  obtain ⟨R₀, hR₀⟩ := eventually_atTop.mp (eventually_closedBall_le_exp_of_volumeEntropy_lt hlt)
  set R₁ : ℝ := max R₀ 0
  have hR₁_fin := (hR₀ R₁ (le_max_left R₀ 0)).trans_lt ENNReal.ofReal_lt_top
  set C : ℝ := max 1 ((μ (Metric.closedBall x₀ R₁)).toReal * Real.exp (|h| * R₁))
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun R hR ↦ ?_⟩
  rcases le_or_gt R₁ R with hge | hltR
  · exact (hR₀ R ((le_max_left R₀ 0).trans hge)).trans <|
      ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (Real.exp_pos _).le (le_max_left _ _))
  · refine ((measure_mono (Metric.closedBall_subset_closedBall hltR.le)).trans_eq
      (ENNReal.ofReal_toReal hR₁_fin.ne).symm).trans (ENNReal.ofReal_le_ofReal ?_)
    have hexp : Real.exp (-(|h| * R₁)) ≤ Real.exp (h * R) := Real.exp_le_exp.mpr <| by
      have := mul_le_mul_of_nonneg_right (neg_abs_le h) hR
      have := mul_le_mul_of_nonneg_left hltR.le (abs_nonneg h); linarith
    refine (show (μ (Metric.closedBall x₀ R₁)).toReal = ((μ (Metric.closedBall x₀ R₁)).toReal *
      Real.exp (|h| * R₁)) * Real.exp (-(|h| * R₁)) by
        rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]).trans_le <|
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le).trans
        (mul_le_mul_of_nonneg_left hexp (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le)

/-- Whenever `volumeEntropy μ x₀ < s`, the exponentially decaying weight `exp (-s * dist x₀ x)`
has finite Lebesgue integral with respect to `μ`. -/
theorem lintegral_exp_neg_lt_top_of_volumeEntropy_lt [OpensMeasurableSpace X] {μ : Measure X}
    {x₀ : X} {s : ℝ} (hs : volumeEntropy μ x₀ < (s : EReal)) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (-s * dist x₀ x)) ∂μ < ⊤ := by
  by_cases hs0 : s ≤ 0
  · have hμ0 : μ = 0 := by_contra fun hne ↦
      not_lt_of_ge ((EReal.coe_nonpos.mpr hs0).trans (volumeEntropy_nonneg_of_ne_zero hne)) hs
    simp [hμ0]
  push Not at hs0
  obtain ⟨h, hlt, hhs⟩ := EReal.exists_between_coe_real hs
  obtain ⟨C, hC, hbound⟩ := exists_closedBall_le_mul_exp_of_volumeEntropy_lt hlt
  let A : ℕ → Set X := fun n ↦ Metric.ball x₀ (n + 1 : ℝ) \ Metric.ball x₀ (n : ℝ)
  have huniv : (Set.univ : Set X) = ⋃ n : ℕ, A n := by
    ext x; simp only [mem_univ, mem_iUnion, Set.mem_sdiff, Metric.mem_ball, A, true_iff]
    exact ⟨⌊dist x x₀⌋₊, Nat.lt_floor_add_one _, not_lt.mpr (Nat.floor_le dist_nonneg)⟩
  have hsum : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * dist x₀ x)) ∂μ ≤
      ∑' n : ℕ, ENNReal.ofReal (C * Real.exp h) * (ENNReal.ofReal (Real.exp (h - s))) ^ n := by
    rw [← Measure.restrict_univ (μ := μ), huniv]
    refine (lintegral_iUnion_le A _).trans (tsum_le_tsum fun n ↦ ?_)
    calc ∫⁻ x in A n, ENNReal.ofReal (Real.exp (-s * dist x₀ x)) ∂μ
        ≤ ENNReal.ofReal (Real.exp (-s * (n : ℝ))) * μ (A n) :=
            (setLIntegral_mono' (Metric.isOpen_ball.measurableSet.diff
              Metric.isOpen_ball.measurableSet) fun x hx ↦ ENNReal.ofReal_le_ofReal
                (Real.exp_le_exp.mpr <| by
                  have : (n : ℝ) ≤ dist x₀ x := by rw [dist_comm]; exact not_lt.mp hx.2
                  nlinarith)).trans_eq (setLIntegral_const _ _)
      _ ≤ ENNReal.ofReal (Real.exp (-s * (n : ℝ))) *
            ENNReal.ofReal (C * Real.exp (h * (n + 1 : ℝ))) :=
            mul_le_mul_right ((measure_mono (s := A n) fun _ hx ↦
              Metric.ball_subset_closedBall hx.1).trans (hbound (n + 1 : ℝ) (by positivity))) _
      _ = ENNReal.ofReal (C * Real.exp h) * (ENNReal.ofReal (Real.exp (h - s))) ^ n := by
            rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
              ← ENNReal.ofReal_mul (by positivity)]
            congr 1; rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add, mul_assoc,
              ← Real.exp_add]; congr 2; ring
  refine hsum.trans_lt ?_
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
  rw [ENNReal.inv_lt_top, tsub_pos_iff_lt, ← ENNReal.ofReal_one]
  exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr
    (Real.exp_lt_one_iff.mpr (sub_neg.mpr (EReal.coe_lt_coe_iff.mp hhs)))

/-- Bochner integrability of `x ↦ exp (-s * dist x₀ x)` whenever `volumeEntropy μ x₀ < s`. -/
theorem integrable_exp_neg_of_volumeEntropy_lt [OpensMeasurableSpace X] {μ : Measure X} {x₀ : X}
    {s : ℝ} (hs : volumeEntropy μ x₀ < (s : EReal)) :
    Integrable (fun x ↦ Real.exp (-s * dist x₀ x)) μ :=
  ⟨Continuous.aestronglyMeasurable (by fun_prop), by
    rw [hasFiniteIntegral_iff_eNorm]
    simpa only [Real.eNorm_eq_ofReal (Real.exp_pos _).le] using
      lintegral_exp_neg_lt_top_of_volumeEntropy_lt hs⟩

/-- Conversely, if `exp (-s * dist x₀ x)` has finite integral for some `s ≥ 0`, then
`volumeEntropy μ x₀ ≤ s`. -/
theorem volumeEntropy_le_of_lintegral_exp_neg_lt_top [OpensMeasurableSpace X] {μ : Measure X}
    {x₀ : X} {s : ℝ} (hs0 : 0 ≤ s)
    (hint : ∫⁻ x, ENNReal.ofReal (Real.exp (-s * dist x₀ x)) ∂μ < ⊤) :
    volumeEntropy μ x₀ ≤ (s : EReal) := by
  refine volumeEntropy_le_of_eventually_ball_le hint.ne
    (eventually_ge_atTop (0 : ℝ) |>.mono fun R hR ↦ ?_)
  have hlow : ENNReal.ofReal (Real.exp (-s * R)) * μ (Metric.ball x₀ R) ≤
      ∫⁻ x, ENNReal.ofReal (Real.exp (-s * dist x₀ x)) ∂μ :=
    (setLIntegral_const _ _).symm.trans_le <|
      (setLIntegral_mono' Metric.isOpen_ball.measurableSet fun x hx ↦ by
        rw [Metric.mem_ball, dist_comm] at hx
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))).trans
        (setLIntegral_le_lintegral _ _)
  have hmul := mul_le_mul_right hlow (ENNReal.ofReal (Real.exp (s * R)))
  rwa [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, neg_mul,
    add_neg_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul, mul_comm] at hmul

end VolumeEntropy

/-! ### Poincaré series and critical exponent -/

section CriticalExponentOf

variable {ι X : Type*} [PseudoMetricSpace X]

/-- The Poincaré series $\sum_{i \in \iota} e^{-s \, d(x_0, f(i))}$ of `f : ι → X` at `x₀`. -/
noncomputable def poincareSeriesOf (f : ι → X) (x₀ : X) (s : ℝ) : ℝ≥0∞ :=
  ∑' i : ι, ENNReal.ofReal (Real.exp (-s * dist x₀ (f i)))

theorem poincareSeriesOf_def (f : ι → X) (x₀ : X) (s : ℝ) :
    poincareSeriesOf f x₀ s = ∑' i : ι, ENNReal.ofReal (Real.exp (-s * dist x₀ (f i))) := rfl

theorem poincareSeriesOf_antitone (f : ι → X) (x₀ : X) : Antitone (poincareSeriesOf f x₀) :=
  fun _ _ hs ↦ tsum_le_tsum fun _ ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg hs) dist_nonneg))

/-- The critical exponent of `f : ι → X` at `x₀`: the infimum in `EReal` of nonnegative exponents
`r ≥ 0` at which the Poincaré series converges. -/
noncomputable def criticalExponentOf (f : ι → X) (x₀ : X) : EReal :=
  sInf {s : EReal | ∃ r : ℝ, 0 ≤ r ∧ s = (r : EReal) ∧ poincareSeriesOf f x₀ r < ⊤}

theorem criticalExponentOf_def (f : ι → X) (x₀ : X) :
    criticalExponentOf f x₀ =
      sInf {s : EReal | ∃ r : ℝ, 0 ≤ r ∧ s = (r : EReal) ∧ poincareSeriesOf f x₀ r < ⊤} := rfl

theorem criticalExponentOf_nonneg (f : ι → X) (x₀ : X) : 0 ≤ criticalExponentOf f x₀ :=
  le_sInf fun _ ⟨_, hr0, hs, _⟩ ↦ hs ▸ EReal.coe_nonneg.mpr hr0

private lemma criticalExponentOf_eq_of_dist_le {f g : ι → X} {x₀ x₁ : X} {C : ℝ}
    (hfg : ∀ i, dist x₀ (f i) ≤ dist x₁ (g i) + C)
    (hgf : ∀ i, dist x₁ (g i) ≤ dist x₀ (f i) + C) :
    criticalExponentOf f x₀ = criticalExponentOf g x₁ := by
  have hbd : ∀ (u v : ι → X) (a b : X), (∀ i, dist b (v i) ≤ dist a (u i) + C) →
      ∀ r : ℝ, 0 ≤ r → poincareSeriesOf u a r ≤
        ENNReal.ofReal (Real.exp (r * C)) * poincareSeriesOf v b r := fun u v a b h r hr0 ↦ by
    rw [poincareSeriesOf_def, poincareSeriesOf_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i ↦ ?_
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [h i]))
  simp only [criticalExponentOf_def]; congr 1; ext s
  exact ⟨fun ⟨r, hr0, hs, hr⟩ ↦ ⟨r, hr0, hs,
      (hbd g f x₁ x₀ hfg r hr0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr)⟩,
    fun ⟨r, hr0, hs, hr⟩ ↦ ⟨r, hr0, hs,
      (hbd f g x₀ x₁ hgf r hr0).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hr)⟩⟩

/-- The critical exponent of a fixed family `f : ι → X` is independent of the basepoint. -/
theorem criticalExponentOf_congr_basepoint (f : ι → X) (x₀ x₁ : X) :
    criticalExponentOf f x₀ = criticalExponentOf f x₁ :=
  criticalExponentOf_eq_of_dist_le (C := dist x₀ x₁)
    (fun i ↦ by linarith [dist_triangle x₀ x₁ (f i)])
    (fun i ↦ by linarith [dist_triangle x₁ x₀ (f i), dist_comm x₁ x₀])

theorem poincareSeriesOf_lt_top_of_criticalExponentOf_lt {f : ι → X} {x₀ : X} {s : ℝ}
    (hs : criticalExponentOf f x₀ < (s : EReal)) : poincareSeriesOf f x₀ s < ⊤ := by
  rw [criticalExponentOf_def, sInf_lt_iff] at hs
  obtain ⟨_, ⟨r, _, rfl, hr⟩, hrs⟩ := hs
  exact (poincareSeriesOf_antitone f x₀ (EReal.coe_lt_coe_iff.mp hrs).le).trans_lt hr

theorem poincareSeriesOf_eq_top_of_lt_criticalExponentOf {f : ι → X} {x₀ : X} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : (s : EReal) < criticalExponentOf f x₀) : poincareSeriesOf f x₀ s = ⊤ :=
  by_contra fun hne ↦ not_le_of_gt hs (sInf_le ⟨s, hs0, rfl, lt_top_iff_ne_top.mpr hne⟩)

/-- For infinite `ι`, the Poincaré series diverges for all `s < criticalExponentOf`. -/
theorem poincareSeriesOf_eq_top_of_lt_criticalExponentOf_of_infinite [Infinite ι] {f : ι → X}
    {x₀ : X} {s : ℝ} (hs : (s : EReal) < criticalExponentOf f x₀) :
    poincareSeriesOf f x₀ s = ⊤ :=
  (le_or_gt 0 s).elim (fun h ↦ poincareSeriesOf_eq_top_of_lt_criticalExponentOf h hs) fun h ↦
    top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero (α := ι) one_ne_zero) ▸
      tsum_le_tsum fun _ ↦ ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal
        (Real.one_le_exp (mul_nonneg (neg_nonneg.mpr h.le) dist_nonneg))

/-- For infinite `ι`, `criticalExponentOf` equals the supremum of divergence exponents. -/
theorem criticalExponentOf_eq_sSup_of_infinite [Infinite ι] (f : ι → X) (x₀ : X) :
    criticalExponentOf f x₀ =
      sSup {s : EReal | ∃ r : ℝ, s = (r : EReal) ∧ poincareSeriesOf f x₀ r = ⊤} := by
  refine le_antisymm (le_of_forall_lt_imp_le_of_dense fun b hb ↦ ?_)
    (sSup_le fun _ ⟨r, hs, hr⟩ ↦ hs ▸ by_contra fun hlt ↦
      (poincareSeriesOf_lt_top_of_criticalExponentOf_lt (not_le.mp hlt)).ne hr)
  obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real hb
  exact hr₁.le.trans (le_sSup ⟨r, rfl,
    poincareSeriesOf_eq_top_of_lt_criticalExponentOf_of_infinite hr₂⟩)

/-- For any nonempty `f : ι → X`, `criticalExponentOf f x₀` equals the volume entropy of the
pushforward of counting measure along `f`. -/
theorem criticalExponentOf_eq_volumeEntropy_map_count [Nonempty ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : ι → X) (x₀ : X) :
    criticalExponentOf f x₀ = volumeEntropy ((Measure.count : Measure ι).map f) x₀ := by
  set μ : Measure X := (Measure.count : Measure ι).map f
  have hf_meas : Measurable f := fun _ _ ↦ DiscreteMeasurableSpace.forall_measurableSet _
  have hlint : ∀ s : ℝ,
      ∫⁻ x, ENNReal.ofReal (Real.exp (-s * dist x₀ x)) ∂μ = poincareSeriesOf f x₀ s := fun s ↦ by
    have hcont : Continuous (fun x : X ↦ ENNReal.ofReal (Real.exp (-s * dist x₀ x))) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    rw [lintegral_map hcont.measurable hf_meas, lintegral_count, poincareSeriesOf_def]
  have hμ_ne : μ ≠ 0 := fun h0 ↦ by
    have huniv : μ Set.univ = 0 := by simp [h0]
    rw [Measure.map_apply hf_meas MeasurableSet.univ, preimage_univ,
      Measure.count_apply MeasurableSet.univ, ENat.toENNReal_eq_zero, Set.encard_eq_zero] at huniv
    exact Set.univ_nonempty.ne_empty huniv
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_)
    (le_sInf fun _ ⟨r, hr0, hs, hr⟩ ↦
      hs ▸ volumeEntropy_le_of_lintegral_exp_neg_lt_top hr0 (hlint r ▸ hr))
  obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real hb
  have hmem : (r : EReal) ∈
      {s : EReal | ∃ r : ℝ, 0 ≤ r ∧ s = (r : EReal) ∧ poincareSeriesOf f x₀ r < ⊤} :=
    ⟨r, EReal.coe_nonneg.mp ((volumeEntropy_nonneg_of_ne_zero hμ_ne).trans hr₁.le), rfl,
      hlint r ▸ lintegral_exp_neg_lt_top_of_volumeEntropy_lt hr₁⟩
  exact (sInf_le hmem).trans hr₂.le

/-- For any nonempty `f : ι → X`, `criticalExponentOf f x₀` equals
$\limsup_{R \to \infty} \frac{\log \#\{i \mid d(x_0, f(i)) \le R\}}{R}$. -/
theorem criticalExponentOf_eq_limsup_encard [Nonempty ι] (f : ι → X) (x₀ : X) :
    criticalExponentOf f x₀ =
      limsup (fun R : ℝ ↦ ENNReal.log {i : ι | dist x₀ (f i) ≤ R}.encard / (R : EReal)) atTop := by
  let _ : MeasurableSpace ι := ⊤; have _ : DiscreteMeasurableSpace ι := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace X := borel X; have _ : BorelSpace X := ⟨rfl⟩
  rw [criticalExponentOf_eq_volumeEntropy_map_count f x₀, volumeEntropy_eq_limsup_closedBall]
  congr 1; ext R
  have hf_meas : Measurable f := fun _ _ ↦ trivial
  rw [Measure.map_apply hf_meas Metric.isClosed_closedBall.measurableSet,
    Measure.count_apply MeasurableSpace.measurableSet_top,
    show f ⁻¹' Metric.closedBall x₀ R = {i : ι | dist x₀ (f i) ≤ R} by
      ext i; simp [Metric.mem_closedBall, dist_comm]]

end CriticalExponentOf

/-! ### Group actions: Poincaré series and critical exponent -/

section GroupAction

variable {G X : Type*} [PseudoMetricSpace X]

/-- The Poincaré series $\sum_{g \in G} e^{-s \, d(x_0, g \cdot x_0)}$ of `G` acting on `X`. -/
noncomputable def poincareSeries (G : Type*) [SMul G X] (x₀ : X) (s : ℝ) : ℝ≥0∞ :=
  poincareSeriesOf (fun g : G ↦ g • x₀) x₀ s

theorem poincareSeries_def [SMul G X] (x₀ : X) (s : ℝ) :
    poincareSeries G x₀ s = ∑' g : G, ENNReal.ofReal (Real.exp (-s * dist x₀ (g • x₀))) := rfl

/-- The critical exponent of an action of `G` on `X` at basepoint `x₀`. -/
noncomputable def criticalExponent (G : Type*) [SMul G X] (x₀ : X) : EReal :=
  criticalExponentOf (fun g : G ↦ g • x₀) x₀

theorem criticalExponent_def [SMul G X] (x₀ : X) :
    criticalExponent G x₀ =
      sInf {s : EReal | ∃ r : ℝ, 0 ≤ r ∧ s = (r : EReal) ∧ poincareSeries G x₀ r < ⊤} := rfl

theorem criticalExponent_nonneg [SMul G X] (x₀ : X) : 0 ≤ criticalExponent G x₀ :=
  criticalExponentOf_nonneg _ x₀

theorem poincareSeries_lt_top_of_criticalExponent_lt [SMul G X] {x₀ : X} {s : ℝ}
    (hs : criticalExponent G x₀ < (s : EReal)) : poincareSeries G x₀ s < ⊤ :=
  poincareSeriesOf_lt_top_of_criticalExponentOf_lt hs

theorem poincareSeries_eq_top_of_lt_criticalExponent [SMul G X] {x₀ : X} {s : ℝ}
    (hs0 : 0 ≤ s) (hs : (s : EReal) < criticalExponent G x₀) : poincareSeries G x₀ s = ⊤ :=
  poincareSeriesOf_eq_top_of_lt_criticalExponentOf hs0 hs

/-- The critical exponent of an isometric action is independent of the basepoint. -/
theorem criticalExponent_congr_basepoint [SMul G X] [IsIsometricSMul G X] (x₀ x₁ : X) :
    criticalExponent G x₀ = criticalExponent G x₁ :=
  criticalExponentOf_eq_of_dist_le (C := 2 * dist x₀ x₁)
    (fun g ↦ by
      have := dist_triangle x₀ x₁ (g • x₁); have h3 := dist_triangle x₀ (g • x₁) (g • x₀)
      rw [dist_comm (g • x₁) (g • x₀), dist_smul] at h3; linarith)
    (fun g ↦ by
      have h1 := dist_triangle x₁ x₀ (g • x₀); have h3 := dist_triangle x₁ (g • x₀) (g • x₁)
      rw [dist_comm x₁ x₀] at h1; rw [dist_smul] at h3; linarith)

theorem criticalExponent_eq_volumeEntropy_map_count [SMul G X] [Nonempty G]
    [MeasurableSpace G] [DiscreteMeasurableSpace G] [MeasurableSpace X] [OpensMeasurableSpace X]
    (x₀ : X) :
    criticalExponent G x₀ =
      volumeEntropy ((Measure.count : Measure G).map (fun g : G ↦ g • x₀)) x₀ :=
  criticalExponentOf_eq_volumeEntropy_map_count (fun g : G ↦ g • x₀) x₀

theorem criticalExponent_eq_limsup_encard [SMul G X] [Nonempty G] (x₀ : X) :
    criticalExponent G x₀ =
      limsup (fun R : ℝ ↦ ENNReal.log {g : G | dist x₀ (g • x₀) ≤ R}.encard / (R : EReal)) atTop :=
  criticalExponentOf_eq_limsup_encard (fun g : G ↦ g • x₀) x₀

end GroupAction

/-! ### Cocompact isometric actions: volume entropy equals critical exponent -/

section Cocompact

variable {G X : Type*} [Group G] [PseudoMetricSpace X] [MulAction G X]

private lemma preimage_inv_smul_ball [IsIsometricSMul G X] (g : G) (x₀ : X) (r : ℝ) :
    (fun x : X ↦ g⁻¹ • x) ⁻¹' Metric.ball x₀ r = Metric.ball (g • x₀) r := by
  ext x; simp only [mem_preimage, Metric.mem_ball]; rw [← dist_smul g (g⁻¹ • x) x₀, smul_inv_smul]

private lemma preimage_inv_smul_closedBall [IsIsometricSMul G X] (g : G) (x₀ : X) (r : ℝ) :
    (fun x : X ↦ g⁻¹ • x) ⁻¹' Metric.closedBall x₀ r = Metric.closedBall (g • x₀) r := by
  ext x; simp only [mem_preimage, Metric.mem_closedBall]
  rw [← dist_smul g (g⁻¹ • x) x₀, smul_inv_smul]

private lemma finite_orbit_ball_of_criticalExponent_lt_top {x₀ : X}
    (hlt : criticalExponent G x₀ < ⊤) (R : ℝ) : {g : G | dist x₀ (g • x₀) ≤ R}.Finite := by
  obtain ⟨r, hr₁, _⟩ := EReal.exists_between_coe_real hlt
  have hconv : poincareSeries G x₀ (max r 0) < ⊤ :=
    (poincareSeriesOf_antitone _ _ (le_max_left r 0)).trans_lt
      (poincareSeries_lt_top_of_criticalExponent_lt hr₁)
  by_contra hinf
  have _ : Infinite {g : G | dist x₀ (g • x₀) ≤ R} := Set.infinite_coe_iff.mpr hinf
  exact hconv.ne (top_unique <| (ENNReal.tsum_const_eq_top_of_ne_zero
    (α := {g : G | dist x₀ (g • x₀) ≤ R})
    (ENNReal.ofReal_pos.mpr (Real.exp_pos (-(max r 0) * R))).ne') ▸
    CompleteLattice.summable.tsum_le_tsum_of_inj (↑) Subtype.coe_injective (fun _ _ ↦ zero_le)
      (fun g ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr <| by
        simpa using mul_le_mul_of_nonpos_left g.2 (neg_nonpos.mpr (le_max_right r 0))))
      CompleteLattice.summable)

/-- **Cocompact covering upper bound**: if a measure-preserving isometric group action covers `X`
by translates of a finite-measure closed ball `Metric.closedBall x₀ D`, then
`volumeEntropy μ x₀ ≤ criticalExponent G x₀`. -/
theorem volumeEntropy_le_criticalExponent_of_cocompact [IsIsometricSMul G X] [MeasurableSpace X]
    {μ : Measure X} [SMulInvariantMeasure G X μ] {x₀ : X} {D : ℝ}
    (hcover : ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D) (hfin : μ (Metric.closedBall x₀ D) < ⊤) :
    volumeEntropy μ x₀ ≤ criticalExponent G x₀ := by
  by_cases htop : criticalExponent G x₀ = ⊤
  · rw [htop]; exact le_top
  have hball_fin := finite_orbit_ball_of_criticalExponent_lt_top (lt_top_iff_ne_top.mpr htop)
  by_cases hc0 : μ (Metric.closedBall x₀ D) = 0
  · have _ : Countable G := Set.countable_univ_iff.mp <|
      (show (Set.univ : Set G) = ⋃ n : ℕ, {g : G | dist x₀ (g • x₀) ≤ n} by
        ext g; simpa using exists_nat_ge (dist x₀ (g • x₀))) ▸
      Set.countable_iUnion fun n ↦ (hball_fin n).countable
    have hμ0 : μ = 0 := Measure.measure_univ_eq_zero.mp <| by
      rw [show (Set.univ : Set X) = ⋃ g : G, Metric.closedBall (g • x₀) D by
        ext x; simpa using hcover x, measure_iUnion_null_iff]
      exact fun g ↦ by rw [← preimage_inv_smul_closedBall, measure_preimage_smul]; exact hc0
    rw [hμ0, volumeEntropy_zero]; exact bot_le
  rw [volumeEntropy_def, criticalExponent_eq_limsup_encard]
  refine limsup_log_div_le_of_le_mul_shift hc0 hfin.ne D (Eventually.of_forall fun R ↦ ?_)
  classical
  let S : Finset G := (hball_fin (R + D)).toFinset
  have hsub : Metric.ball x₀ R ⊆ ⋃ g ∈ S, Metric.closedBall (g • x₀) D := fun x hx ↦ by
    obtain ⟨g, hg⟩ := hcover x; refine mem_biUnion ?_ hg
    rw [Finset.mem_coe, Set.Finite.mem_toFinset]; rw [Metric.mem_ball, dist_comm] at hx
    exact (dist_triangle x₀ x (g • x₀)).trans (add_le_add hx.le hg)
  refine ((measure_mono hsub).trans (measure_biUnion_finset_le S _)).trans_eq ?_
  rw [Finset.sum_congr rfl fun g _ ↦ by rw [← preimage_inv_smul_closedBall, measure_preimage_smul],
    Finset.sum_const, nsmul_eq_mul, mul_comm,
    (hball_fin (R + D)).encard_eq_coe_toFinset_card, ENat.toENNReal_coe]

/-- **Proper packing lower bound**: if a measure-preserving isometric group action has a
positive-measure open ball `Metric.ball x₀ r₀` and finite local orbit overlap
`{g : G | dist (g • x₀) x₀ < 2 * r₀}.Finite`, then `criticalExponent G x₀ ≤ volumeEntropy μ x₀`. -/
theorem criticalExponent_le_volumeEntropy_of_proper [IsIsometricSMul G X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [SMulInvariantMeasure G X μ] {x₀ : X} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hpos : 0 < μ (Metric.ball x₀ r₀))
    (hprop : {g : G | dist (g • x₀) x₀ < 2 * r₀}.Finite) :
    criticalExponent G x₀ ≤ volumeEntropy μ x₀ := by
  by_cases htop : volumeEntropy μ x₀ = ⊤
  · rw [htop]; exact le_top
  have hball_fin := measure_ball_lt_top_of_volumeEntropy_lt_top (lt_top_iff_ne_top.mpr htop)
  set v : ℝ≥0∞ := μ (Metric.ball x₀ r₀); have hv0 : v ≠ 0 := hpos.ne'
  have hv_top : v ≠ ⊤ := (hball_fin r₀).ne
  classical
  set M : ℕ := hprop.toFinset.card
  have hM_pos : 0 < M := Finset.card_pos.mpr ⟨1, by
    rw [Set.Finite.mem_toFinset]; simp only [mem_ofPred_eq, one_smul, dist_self]; linarith⟩
  have hoverlap : ∀ (F : Finset G) (x : X),
      (F.filter fun g ↦ x ∈ Metric.ball (g • x₀) r₀).card ≤ M := fun F x ↦ by
    by_cases hne : (F.filter fun g ↦ x ∈ Metric.ball (g • x₀) r₀).Nonempty
    · obtain ⟨g₀, hg₀⟩ := hne; rw [Finset.mem_filter, Metric.mem_ball] at hg₀
      refine Finset.card_le_card_of_injOn (fun g ↦ g₀⁻¹ * g) (fun g hg ↦ ?_)
        (fun _ _ _ _ hab ↦ mul_left_cancel hab)
      rw [Finset.mem_coe, Finset.mem_filter, Metric.mem_ball] at hg
      rw [Finset.mem_coe, Set.Finite.mem_toFinset, mem_ofPred_eq, mul_smul,
        ← dist_smul g₀ (g₀⁻¹ • (g • x₀)) x₀, smul_inv_smul]
      linarith [dist_triangle (g • x₀) x (g₀ • x₀), dist_comm (g • x₀) x, hg.2, hg₀.2]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]; exact Nat.zero_le M
  have hpack : ∀ (R : ℝ) (F : Finset G), (∀ g ∈ F, dist x₀ (g • x₀) ≤ R) →
      (F.card : ℝ≥0∞) * v ≤ (M : ℝ≥0∞) * μ (Metric.ball x₀ (R + r₀)) := fun R F hF ↦ by
    refine (show (F.card : ℝ≥0∞) * v =
        ∫⁻ x, (∑ g ∈ F, (Metric.ball (g • x₀) r₀).indicator (fun _ ↦ (1 : ℝ≥0∞)) x) ∂μ by
      rw [lintegral_finsetSum F (f := fun g x ↦ (Metric.ball (g • x₀) r₀).indicator (fun _ ↦ 1) x)
          fun _ _ ↦ measurable_const.indicator Metric.isOpen_ball.measurableSet,
        Finset.sum_congr rfl fun g _ ↦ by
          rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_one,
            ← preimage_inv_smul_ball, measure_preimage_smul],
        Finset.sum_const, nsmul_eq_mul]).trans_le ((lintegral_mono fun x ↦ ?_).trans_eq <| by
      rw [lintegral_indicator Metric.isOpen_ball.measurableSet, setLIntegral_const])
    by_cases hx : x ∈ Metric.ball x₀ (R + r₀)
    · rw [Set.indicator_of_mem hx]; simp only [Set.indicator_apply, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hoverlap F x
    · rw [Set.indicator_of_notMem hx]
      refine (Finset.sum_eq_zero fun g hg ↦ Set.indicator_of_notMem (fun hmem ↦ hx ?_) _).le
      rw [Metric.mem_ball] at hmem ⊢
      linarith [dist_triangle x (g • x₀) x₀, dist_comm (g • x₀) x₀, hF g hg]
  set C : ℝ≥0∞ := (M : ℝ≥0∞) / v
  have hC0 : C ≠ 0 := by
    rw [ne_eq, ENNReal.div_eq_zero_iff]; push Not; exact ⟨Nat.cast_ne_zero.mpr hM_pos.ne', hv_top⟩
  have hC_top : C ≠ ⊤ := (ENNReal.div_lt_top (ENNReal.natCast_ne_top M) hv0).ne
  rw [criticalExponent_eq_limsup_encard, volumeEntropy_def]
  refine limsup_log_div_le_of_le_mul_shift hC0 hC_top r₀ (Eventually.of_forall fun R ↦ ?_)
  have hdiv_le : ∀ F : Finset G, (∀ g ∈ F, dist x₀ (g • x₀) ≤ R) →
      (F.card : ℝ≥0∞) ≤ C * μ (Metric.ball x₀ (R + r₀)) := fun F hF ↦ by
    have h1 := (ENNReal.le_div_iff_mul_le (Or.inl hv0) (Or.inl hv_top)).mpr (hpack R F hF)
    rwa [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv] at h1
  set B : ℝ≥0∞ := C * μ (Metric.ball x₀ (R + r₀))
  have hB_fin : B < ⊤ := ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hC_top) (hball_fin (R + r₀))
  have hfin_S : {g : G | dist x₀ (g • x₀) ≤ R}.Finite := by_contra fun hinf ↦ by
    obtain ⟨F, hFsub, hFcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌊B.toReal⌋₊ + 1)
    have hleR : (F.card : ℝ) ≤ B.toReal := by
      simpa using ENNReal.toReal_mono hB_fin.ne (hdiv_le F fun g hg ↦ hFsub hg)
    rw [hFcard] at hleR; push_cast at hleR; linarith [Nat.lt_floor_add_one B.toReal]
  rw [hfin_S.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
  exact hdiv_le hfin_S.toFinset fun g hg ↦ (Set.Finite.mem_toFinset hfin_S).mp hg

/-- **Cocompact proper isometric action equality**: if a group `G` acts on `(X, μ)` by
measure-preserving isometries with a finite-measure covering ball `Metric.closedBall x₀ D`,
a positive-measure open ball `Metric.ball x₀ r₀`, and finite local orbit overlap at radius `2 * r₀`,
then `volumeEntropy μ x₀ = criticalExponent G x₀`. -/
theorem volumeEntropy_eq_criticalExponent_of_cocompact [IsIsometricSMul G X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {μ : Measure X} [SMulInvariantMeasure G X μ] {x₀ : X} {D r₀ : ℝ}
    (hcover : ∀ x : X, ∃ g : G, dist x (g • x₀) ≤ D) (hfin : μ (Metric.closedBall x₀ D) < ⊤)
    (hr₀ : 0 < r₀) (hpos : 0 < μ (Metric.ball x₀ r₀))
    (hprop : {g : G | dist (g • x₀) x₀ < 2 * r₀}.Finite) :
    volumeEntropy μ x₀ = criticalExponent G x₀ :=
  le_antisymm (volumeEntropy_le_criticalExponent_of_cocompact hcover hfin)
    (criticalExponent_le_volumeEntropy_of_proper hr₀ hpos hprop)

end Cocompact

/-! ### Concrete witnesses and exact computations -/

section Witnesses

private lemma tendsto_log_div_self_zero : Tendsto (fun R : ℝ ↦ Real.log R / R) atTop (𝓝 0) := by
  simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero

/-- The volume entropy of Lebesgue measure on `ℝ` is `0`. -/
theorem volumeEntropy_volume_real (x₀ : ℝ) : volumeEntropy (volume : Measure ℝ) x₀ = 0 := by
  have hreal : Tendsto (fun R : ℝ ↦ Real.log (2 * R) / R) atTop (𝓝 0) :=
    (by simpa using (tendsto_const_nhds.div_atTop tendsto_id).add tendsto_log_div_self_zero :
      Tendsto (fun R : ℝ ↦ Real.log 2 / R + Real.log R / R) atTop (𝓝 0)).congr'
      (eventually_gt_atTop (0 : ℝ) |>.mono fun R hR ↦ by
        dsimp; rw [Real.log_mul two_ne_zero hR.ne', add_div])
  refine ((tendsto_coe_ereal hreal).congr' ?_).limsup_eq
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [Real.volume_ball, ENNReal.log_ofReal_of_pos (by positivity), ← EReal.coe_div]

/-- The volume entropy of Lebesgue measure on `EuclideanSpace ℝ (Fin n)` (`n ≥ 1`) is `0`. -/
theorem volumeEntropy_volume_euclideanSpace (n : ℕ) [NeZero n] (x₀ : EuclideanSpace ℝ (Fin n)) :
    volumeEntropy (volume : Measure (EuclideanSpace ℝ (Fin n))) x₀ = 0 := by
  set c : ℝ := √Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)
  have hc_pos : 0 < c :=
    div_pos (pow_pos (Real.sqrt_pos.mpr Real.pi_pos) n) (Real.Gamma_pos_of_pos (by positivity))
  have hreal : Tendsto (fun R : ℝ ↦ (n : ℝ) * (Real.log R / R) + Real.log c / R) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul tendsto_log_div_self_zero).add
      (tendsto_const_nhds.div_atTop tendsto_id)
  refine ((tendsto_coe_ereal hreal).congr' ?_).limsup_eq
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.log_mul_add, ENNReal.log_pow,
    ENNReal.log_ofReal_of_pos hR, ENNReal.log_ofReal_of_pos hc_pos,
    EReal.add_div_of_nonneg_right (EReal.coe_nonneg.mpr hR.le), ← EReal.coe_coe_eq_natCast n,
    ← EReal.coe_mul, ← EReal.coe_div, ← EReal.coe_div, ← EReal.coe_add, mul_div_assoc]

/-- Counting measure on `ℝ` has volume entropy `⊤`, guarding against `ENNReal.toReal ⊤ = 0`. -/
theorem volumeEntropy_count_real (x₀ : ℝ) : volumeEntropy (Measure.count : Measure ℝ) x₀ = ⊤ := by
  refine volumeEntropy_eq_top_of_measure_ball_eq_top (R₀ := 1) ?_
  rw [Measure.count_apply Metric.isOpen_ball.measurableSet, ENat.toENNReal_eq_top,
    Set.encard_eq_top_iff]
  exact (Set.Ioo_infinite (lt_add_one x₀)).mono fun y hy ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hy.1, hy.2]

/-- Active witness for `volumeEntropy_eq_criticalExponent_of_cocompact`: integer translations
`Multiplicative (AddSubgroup.zmultiples (1 : ℝ))` acting cocompactly on `(ℝ, volume)`. -/
theorem criticalExponent_zmultiples_real (x₀ : ℝ) :
    criticalExponent (Multiplicative (AddSubgroup.zmultiples (1 : ℝ))) x₀ = 0 := by
  let H := AddSubgroup.zmultiples (1 : ℝ); let G := Multiplicative H
  have _ : IsIsometricVAdd H ℝ := ⟨fun c x y ↦ isometry_vadd ℝ (c : ℝ) x y⟩
  have _ : SMulInvariantMeasure G ℝ (volume : Measure ℝ) :=
    ⟨fun g s _ ↦ measure_preimage_vadd volume (g.toAdd : ℝ) s⟩
  have hcover : ∀ x : ℝ, ∃ g : G, dist x (g • x₀) ≤ 1 := fun x ↦
    ⟨Multiplicative.ofAdd ⟨(⌊x - x₀⌋ : ℝ), ⟨⌊x - x₀⌋, by simp⟩⟩, by
      change dist x ((⌊x - x₀⌋ : ℝ) + x₀) ≤ 1; rw [Real.dist_eq, abs_le]
      exact ⟨by linarith [Int.floor_le (x - x₀)], by linarith [Int.lt_floor_add_one (x - x₀)]⟩⟩
  have hprop : {g : G | dist (g • x₀) x₀ < 2 * (1 / 4 : ℝ)}.Finite :=
    (Set.finite_singleton (1 : G)).subset fun g hg ↦ by
      simp only [mem_ofPred_eq, mem_singleton_iff] at hg ⊢
      obtain ⟨k, hk⟩ := g.toAdd.2; have hval : (g.toAdd : ℝ) = (k : ℝ) := by simpa using hk.symm
      have hk0 : k = 0 := by_contra fun hne ↦ by
        have h1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        have : dist ((g.toAdd : ℝ) + x₀) x₀ < 2 * (1 / 4 : ℝ) := hg
        rw [Real.dist_eq, add_sub_cancel_right, hval] at this; linarith
      exact Multiplicative.toAdd.injective (Subtype.ext (by rw [hval, hk0, Int.cast_zero]; rfl))
  rw [← volumeEntropy_eq_criticalExponent_of_cocompact (G := G) (μ := (volume : Measure ℝ))
    (x₀ := x₀) (D := 1) (r₀ := 1 / 4) hcover
    (by rw [Real.volume_closedBall]; exact ENNReal.ofReal_lt_top) (by norm_num)
    (by rw [Real.volume_ball]; exact ENNReal.ofReal_pos.mpr (by norm_num)) hprop,
    volumeEntropy_volume_real]

/-- Positive-entropy witness: vertex depth on the binary tree `Σ n : ℕ, Fin n → Bool` has
critical exponent `Real.log 2`. -/
theorem criticalExponentOf_binaryTree (x₀ : ℝ) :
    criticalExponentOf (fun p : Σ n : ℕ, Fin n → Bool ↦ (p.1 : ℝ)) x₀ = (Real.log 2 : EReal) := by
  set f : (Σ n : ℕ, Fin n → Bool) → ℝ := fun p ↦ (p.1 : ℝ)
  rw [criticalExponentOf_congr_basepoint f x₀ 0]
  have hser : ∀ s : ℝ, poincareSeriesOf f 0 s = (1 - ENNReal.ofReal (2 * Real.exp (-s)))⁻¹ :=
    fun s ↦ by
      rw [poincareSeriesOf_def, tsum_sigma', ← ENNReal.tsum_geometric]; congr 1; ext n
      simp only [f, Real.dist_eq, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n),
        tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
  have hconv : ∀ r : ℝ, poincareSeriesOf f 0 r < ⊤ ↔ Real.log 2 < r := fun r ↦ by
    rw [hser, ENNReal.inv_lt_top, tsub_pos_iff_lt, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
    nth_rw 1 [← Real.exp_log two_pos]
    rw [← Real.exp_add, Real.exp_lt_one_iff]; constructor <;> intro h <;> linarith
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun b hb ↦ ?_)
    (le_sInf fun _ ⟨r, _, hs, hr⟩ ↦ hs ▸ EReal.coe_le_coe_iff.mpr ((hconv r).mp hr).le)
  obtain ⟨r, hr₁, hr₂⟩ := EReal.exists_between_coe_real hb
  have hr_gt : Real.log 2 < r := EReal.coe_lt_coe_iff.mp hr₁
  have hmem : (r : EReal) ∈ {s : EReal | ∃ r : ℝ, 0 ≤ r ∧ s = (r : EReal) ∧
      poincareSeriesOf f 0 r < ⊤} :=
    ⟨r, (Real.log_pos one_lt_two).le.trans hr_gt.le, rfl, (hconv r).mpr hr_gt⟩
  exact (sInf_le hmem).trans hr₂.le

/-- Positive-entropy measure witness: depth pushforward of counting measure on the binary tree. -/
theorem volumeEntropy_binaryTree (x₀ : ℝ) :
    volumeEntropy ((Measure.count : Measure (Σ n : ℕ, Fin n → Bool)).map fun p ↦ (p.1 : ℝ)) x₀ =
      (Real.log 2 : EReal) := by
  have _ : DiscreteMeasurableSpace (Σ n : ℕ, Fin n → Bool) :=
    ⟨fun s ↦ MeasurableSpace.measurableSet_iInf.mpr fun n ↦
      DiscreteMeasurableSpace.forall_measurableSet (Sigma.mk n ⁻¹' s)⟩
  rw [← criticalExponentOf_eq_volumeEntropy_map_count, criticalExponentOf_binaryTree]

end Witnesses

end MeasureTheory
