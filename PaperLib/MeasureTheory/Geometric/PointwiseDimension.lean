module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Pointwise (Local) Dimensions of Borel Measures

Lower and upper pointwise (local) dimensions $\underline{d}_\mu(x)$ and $\overline{d}_\mu(x)$ of a
measure $\mu$ on a pseudometric space $(X, d)$:
$$
  \underline{d}_\mu(x) := \liminf_{r \to 0^+} \frac{\log \mu(B(x, r))}{\log r}, \qquad
  \overline{d}_\mu(x) := \limsup_{r \to 0^+} \frac{\log \mu(B(x, r))}{\log r},
$$
valued in $[0, \infty] = \mathbb{R}_{\ge 0}^\infty$. To guard against Mathlib's totalized defaults
(`Real.log 0 = 0`, `ENNReal.toReal ⊤ = 0`), `MeasureTheory.pointwiseDimRatio` explicitly maps
`μ (B(x, r)) = 0` to `⊤` and `μ (B(x, r)) = ⊤` to `0`. For `1 < μ (B(x, r)) < ⊤` and `0 < r < 1`,
`ENNReal.ofReal` clamps negative ratios to `0`, preserving the exact limits as $r \to 0^+$ for all
locally finite measures.

## Main declarations

- Core API: `MeasureTheory.pointwiseDimRatio`, `MeasureTheory.lowerPointwiseDim`,
  `MeasureTheory.upperPointwiseDim`, `_def` lemmas,
  `MeasureTheory.lowerPointwiseDim_le_upperPointwiseDim`,
  `MeasureTheory.pointwiseDimRatio_anti_measure`, `MeasureTheory.lowerPointwiseDim_anti_measure`,
  `MeasureTheory.upperPointwiseDim_anti_measure`,
  `MeasureTheory.lowerPointwiseDim_eq_closedBall`, `MeasureTheory.upperPointwiseDim_eq_closedBall`.
- Discretization: `MeasureTheory.lowerPointwiseDim_eq_liminf_of_seq`,
  `MeasureTheory.upperPointwiseDim_eq_limsup_of_seq`,
  `MeasureTheory.tendsto_log_succ_div_log_of_ratio_bound`,
  `MeasureTheory.lowerPointwiseDim_eq_liminf_of_ratio_bound`,
  `MeasureTheory.upperPointwiseDim_eq_limsup_of_ratio_bound`,
  `MeasureTheory.lowerPointwiseDim_eq_liminf_pow`, `MeasureTheory.upperPointwiseDim_eq_limsup_pow`,
  `MeasureTheory.lowerPointwiseDim_eq_of_tendsto_seq`,
  `MeasureTheory.upperPointwiseDim_eq_of_tendsto_seq`,
  `MeasureTheory.upperPointwiseDim_eq_of_ball_seq_bounds`,
  `MeasureTheory.lowerPointwiseDim_eq_of_ball_seq_bounds`.
- Thresholds: `MeasureTheory.ofReal_le_lowerPointwiseDim_iff`,
  `MeasureTheory.upperPointwiseDim_le_ofReal_iff`, `MeasureTheory.ofReal_le_upperPointwiseDim_iff`,
  `MeasureTheory.lowerPointwiseDim_le_ofReal_iff`,
  `MeasureTheory.ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow`,
  `MeasureTheory.upperPointwiseDim_le_ofReal_of_eventually_mul_rpow_le`.
- Measurability: `MeasureTheory.lowerSemicontinuous_measure_ball`,
  `MeasureTheory.measurable_measure_ball`, `MeasureTheory.measurable_pointwiseDimRatio`,
  `MeasureTheory.measurable_lowerPointwiseDim`, `MeasureTheory.measurable_upperPointwiseDim`.
- Invariance: `MeasureTheory.lowerPointwiseDim_smul`, `MeasureTheory.upperPointwiseDim_smul`,
  `MeasureTheory.lowerPointwiseDim_map_of_lipschitz`,
  `MeasureTheory.upperPointwiseDim_map_of_lipschitz`,
  `MeasureTheory.lowerPointwiseDim_map_of_antilipschitz`,
  `MeasureTheory.upperPointwiseDim_map_of_antilipschitz`,
  `MeasureTheory.lowerPointwiseDim_map_of_biLipschitz`,
  `MeasureTheory.upperPointwiseDim_map_of_biLipschitz`,
  `MeasureTheory.lowerPointwiseDim_eq_of_equiv_metric`,
  `MeasureTheory.upperPointwiseDim_eq_of_equiv_metric`.
- Witnesses (`0`, `1`, `⊤`): `MeasureTheory.lowerPointwiseDim_zero`,
  `MeasureTheory.upperPointwiseDim_zero`, `MeasureTheory.lowerPointwiseDim_dirac_self`,
  `MeasureTheory.upperPointwiseDim_dirac_self`, `MeasureTheory.lowerPointwiseDim_dirac_of_dist_pos`,
  `MeasureTheory.upperPointwiseDim_dirac_of_dist_pos`,
  `MeasureTheory.lowerPointwiseDim_dirac_of_ne`, `MeasureTheory.upperPointwiseDim_dirac_of_ne`,
  `MeasureTheory.lowerPointwiseDim_volume`, `MeasureTheory.upperPointwiseDim_volume`.
-/

@[expose] public section

open Filter Function Metric Set
open scoped ENNReal MeasureTheory NNReal Topology

namespace MeasureTheory

/-! ### Private Ratio and Filter Helpers -/

section PrivateHelpers

private noncomputable def dimRatio (m : ℝ≥0∞) (r : ℝ) : ℝ≥0∞ :=
  if m = 0 then ⊤
  else if m = ⊤ then 0
  else ENNReal.ofReal (Real.log m.toReal / Real.log r)

private lemma dimRatio_zero (r : ℝ) : dimRatio 0 r = ⊤ := by simp [dimRatio]

private lemma dimRatio_top (r : ℝ) : dimRatio ⊤ r = 0 := by simp [dimRatio]

private lemma dimRatio_one (r : ℝ) : dimRatio 1 r = 0 := by simp [dimRatio]

private lemma dimRatio_of_ne {m : ℝ≥0∞} (h0 : m ≠ 0) (ht : m ≠ ⊤) (r : ℝ) :
    dimRatio m r = ENNReal.ofReal (Real.log m.toReal / Real.log r) := by simp [dimRatio, h0, ht]

private lemma div_le_div_of_neg_right {a b c : ℝ} (h : a ≤ b) (hc : c < 0) : b / c ≤ a / c := by
  simpa only [div_eq_mul_inv] using mul_le_mul_of_nonpos_right h (inv_lt_zero.mpr hc).le

private lemma div_log_le_div_log {a b c : ℝ} (ha : a < 0) (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) :
    a / Real.log b ≤ a / Real.log c := by
  rw [← neg_div_neg_eq a, ← neg_div_neg_eq a]
  exact div_le_div_of_nonneg_left (neg_nonneg.mpr ha.le)
    (neg_pos.mpr (Real.log_neg (hb.trans_le hbc) hc)) (neg_le_neg (Real.log_le_log hb hbc))

private lemma dimRatio_anti_left {m₁ m₂ : ℝ≥0∞} (hm : m₁ ≤ m₂) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) : dimRatio m₂ r ≤ dimRatio m₁ r := by
  by_cases h₁0 : m₁ = 0
  · rw [h₁0, dimRatio_zero]; exact le_top
  by_cases h₂top : m₂ = ⊤
  · rw [h₂top, dimRatio_top]; exact zero_le
  have h₂0 : m₂ ≠ 0 := fun h ↦ h₁0 (le_antisymm (hm.trans_eq h) zero_le)
  have h₁top : m₁ ≠ ⊤ := ne_top_of_le_ne_top h₂top hm
  rw [dimRatio_of_ne h₂0 h₂top, dimRatio_of_ne h₁0 h₁top]
  exact ENNReal.ofReal_le_ofReal <| div_le_div_of_neg_right
    (Real.log_le_log (ENNReal.toReal_pos h₁0 h₁top) (ENNReal.toReal_mono h₂top hm))
    (Real.log_neg hr0 hr1)

private lemma dimRatio_scale_right (m : ℝ≥0∞) {r₁ r₂ : ℝ}
    (hr₁0 : 0 < r₁) (hr₁1 : r₁ < 1) (hr₂0 : 0 < r₂) (hr₂1 : r₂ < 1) :
    dimRatio m r₂ = ENNReal.ofReal (Real.log r₁ / Real.log r₂) * dimRatio m r₁ := by
  have hlog₁ : Real.log r₁ < 0 := Real.log_neg hr₁0 hr₁1
  have hlog₂ : Real.log r₂ < 0 := Real.log_neg hr₂0 hr₂1
  have hq : 0 < Real.log r₁ / Real.log r₂ := div_pos_of_neg_of_neg hlog₁ hlog₂
  by_cases hm0 : m = 0
  · subst hm0; rw [dimRatio_zero, dimRatio_zero, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hq).ne']
  by_cases hmtop : m = ⊤
  · subst hmtop; simp [dimRatio_top]
  rw [dimRatio_of_ne hm0 hmtop, dimRatio_of_ne hm0 hmtop, ← ENNReal.ofReal_mul hq.le]
  congr 1; field_simp [hlog₁.ne, hlog₂.ne]

private lemma dimRatio_mul_le_add {c m : ℝ≥0∞} (hc0 : c ≠ 0) (hctop : c ≠ ⊤) (r : ℝ) :
    dimRatio (c * m) r ≤ dimRatio m r + ENNReal.ofReal |Real.log c.toReal / Real.log r| := by
  by_cases hm0 : m = 0
  · subst hm0; simp [dimRatio_zero]
  by_cases hmtop : m = ⊤
  · subst hmtop; rw [ENNReal.mul_top hc0, dimRatio_top]; exact zero_le
  rw [dimRatio_of_ne (mul_ne_zero hc0 hm0) (ENNReal.mul_ne_top hctop hmtop),
    dimRatio_of_ne hm0 hmtop, ENNReal.toReal_mul,
    Real.log_mul (ENNReal.toReal_pos hc0 hctop).ne' (ENNReal.toReal_pos hm0 hmtop).ne',
    add_div, add_comm]
  exact (ENNReal.ofReal_le_ofReal (by linarith [le_abs_self (Real.log c.toReal / Real.log r)]))
    |>.trans ENNReal.ofReal_add_le

private lemma ofReal_le_dimRatio_of_le_rpow {m : ℝ≥0∞} {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hm : m ≤ ENNReal.ofReal (r ^ t)) :
    ENNReal.ofReal t ≤ dimRatio m r := by
  by_cases hm0 : m = 0
  · rw [hm0, dimRatio_zero]; exact le_top
  have hmtop : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm
  rw [dimRatio_of_ne hm0 hmtop]
  have htoReal : m.toReal ≤ r ^ t := by
    simpa [ENNReal.toReal_ofReal (Real.rpow_pos_of_pos hr0 t).le] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  exact ENNReal.ofReal_le_ofReal <| (le_div_iff_of_neg (Real.log_neg hr0 hr1)).mpr <|
    (Real.log_le_log (ENNReal.toReal_pos hm0 hmtop) htoReal).trans_eq (Real.log_rpow hr0 t)

private lemma le_rpow_of_ofReal_lt_dimRatio {m : ℝ≥0∞} {r t u : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hu : 0 < u) (htu : t ≤ u)
    (h : ENNReal.ofReal u < dimRatio m r) : m ≤ ENNReal.ofReal (r ^ t) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le htu))
  by_cases hm0 : m = 0
  · rw [hm0]; exact zero_le
  by_cases hmtop : m = ⊤
  · rw [hmtop, dimRatio_top] at h; exact absurd h (not_lt_of_ge zero_le)
  rw [dimRatio_of_ne hm0 hmtop] at h
  have hlog : Real.log m.toReal < u * Real.log r :=
    (lt_div_iff_of_neg (Real.log_neg hr0 hr1)).mp
      ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg hu.le).mp h)
  rw [← ENNReal.ofReal_toReal hmtop]
  refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
  rwa [← Real.log_lt_log_iff (ENNReal.toReal_pos hm0 hmtop) (Real.rpow_pos_of_pos hr0 u),
    Real.log_rpow hr0 u]

private lemma dimRatio_le_ofReal_of_rpow_le {m : ℝ≥0∞} {r t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hm : ENNReal.ofReal (r ^ t) ≤ m) :
    dimRatio m r ≤ ENNReal.ofReal t := by
  have hrp : 0 < r ^ t := Real.rpow_pos_of_pos hr0 t
  have hm0 : m ≠ 0 := by
    rintro rfl; exact absurd (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hrp) hm) (lt_irrefl 0)
  by_cases hmtop : m = ⊤
  · rw [hmtop, dimRatio_top]; exact zero_le
  rw [dimRatio_of_ne hm0 hmtop]
  have htoReal : r ^ t ≤ m.toReal := by
    simpa [ENNReal.toReal_ofReal hrp.le] using ENNReal.toReal_mono hmtop hm
  exact ENNReal.ofReal_le_ofReal <| (div_le_iff_of_neg (Real.log_neg hr0 hr1)).mpr <|
    (Real.log_rpow hr0 t).symm.trans_le (Real.log_le_log hrp htoReal)

private lemma rpow_le_of_dimRatio_lt_ofReal {m : ℝ≥0∞} {r u t : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hu : 0 < u) (hut : u ≤ t)
    (h : dimRatio m r < ENNReal.ofReal u) : ENNReal.ofReal (r ^ t) ≤ m := by
  refine (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hr0 hr1.le hut)).trans ?_
  by_cases hm0 : m = 0
  · rw [hm0, dimRatio_zero] at h; exact absurd h (not_lt_of_ge le_top)
  by_cases hmtop : m = ⊤
  · rw [hmtop]; exact le_top
  rw [dimRatio_of_ne hm0 hmtop] at h
  have hlt : Real.log m.toReal / Real.log r < u := by
    by_cases hpos : 0 < Real.log m.toReal / Real.log r
    · exact (ENNReal.ofReal_lt_ofReal_iff hu).mp h
    · exact (le_of_not_gt hpos).trans_lt hu
  have hlog : u * Real.log r < Real.log m.toReal :=
    (div_lt_iff_of_neg (Real.log_neg hr0 hr1)).mp hlt
  rw [← ENNReal.ofReal_toReal hmtop]
  refine ENNReal.ofReal_le_ofReal (le_of_lt ?_)
  rwa [← Real.log_lt_log_iff (Real.rpow_pos_of_pos hr0 u) (ENNReal.toReal_pos hm0 hmtop),
    Real.log_rpow hr0 u]

private lemma liminf_mul_of_left_tendsto_one {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → ℝ≥0∞} (hu : Tendsto u l (𝓝 1)) :
    liminf (fun i ↦ u i * v i) l = liminf v l := by
  have hinf := hu.liminf_eq; have hsup := hu.limsup_eq
  exact le_antisymm
    ((ENNReal.liminf_mul_le (Or.inl (by simp [hsup])) (Or.inl (by simp [hsup]))).trans_eq
      (by simp [hsup]))
    ((by simp [hinf] : liminf v l = liminf u l * liminf v l).trans_le ENNReal.le_liminf_mul)

private lemma limsup_mul_of_left_tendsto_one {ι : Type*} {l : Filter ι} [l.NeBot]
    {u v : ι → ℝ≥0∞} (hu : Tendsto u l (𝓝 1)) :
    limsup (fun i ↦ u i * v i) l = limsup v l := by
  have hinf := hu.liminf_eq; have hsup := hu.limsup_eq
  refine le_antisymm
    ((ENNReal.limsup_mul_le' (Or.inl (by simp [hsup])) (Or.inl (by simp [hsup]))).trans_eq
      (by simp [hsup])) ?_
  calc limsup v l = limsup v l * liminf u l := by simp [hinf]
    _ ≤ limsup (fun i ↦ v i * u i) l := ENNReal.le_limsup_mul
    _ = limsup (fun i ↦ u i * v i) l := by simp_rw [mul_comm]

private lemma eventually_Ioo_zero_one : ∀ᶠ r : ℝ in 𝓝[>] 0, r ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

private lemma tendsto_ofReal_log_mul_div_log {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal (Real.log (c * r) / Real.log r)) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun r : ℝ ↦ Real.log (c * r) / Real.log r) (𝓝[>] 0) (𝓝 1) := by
    have h := (tendsto_const_nhds (x := Real.log c)).div_atBot Real.tendsto_log_nhdsGT_zero
      |>.add_const (1 : ℝ)
    simp only [zero_add] at h
    refine h.congr' <| eventually_Ioo_zero_one.mono fun r hr ↦ ?_
    dsimp only; rw [Real.log_mul hc.ne' hr.1.ne', add_div, div_self (Real.log_neg hr.1 hr.2).ne]
  simpa only [ENNReal.ofReal_one, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 1).comp h1

private lemma tendsto_mul_nhdsGT_zero {c : ℝ} (hc : 0 < c) :
    Tendsto (fun r : ℝ ↦ c * r) (𝓝[>] 0) (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
    (by simpa using ((continuous_const_mul c).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦ mul_pos hc hr)

private lemma eventually_dimRatio_scale_arg {c : ℝ} (hc : 0 < c) (m : ℝ → ℝ≥0∞) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, dimRatio (m (c * r)) r =
      ENNReal.ofReal (Real.log (c * r) / Real.log r) * dimRatio (m (c * r)) (c * r) := by
  filter_upwards [eventually_Ioo_zero_one,
    (tendsto_mul_nhdsGT_zero hc).eventually eventually_Ioo_zero_one] with r hr hcr
  exact dimRatio_scale_right (m (c * r)) hcr.1 hcr.2 hr.1 hr.2

private lemma liminf_dimRatio_le_of_scale {c : ℝ} (hc : 0 < c) {m₁ m₂ : ℝ → ℝ≥0∞}
    (h : ∀ᶠ r in 𝓝[>] 0, m₁ (c * r) ≤ m₂ r) :
    liminf (fun r ↦ dimRatio (m₂ r) r) (𝓝[>] 0) ≤
      liminf (fun r ↦ dimRatio (m₁ r) r) (𝓝[>] 0) := by
  have h1 := liminf_le_liminf <| (eventually_Ioo_zero_one.and h).mono fun _ ⟨hr, hm⟩ ↦
    dimRatio_anti_left hm hr.1 hr.2
  rw [liminf_congr (eventually_dimRatio_scale_arg hc m₁),
    liminf_mul_of_left_tendsto_one (tendsto_ofReal_log_mul_div_log hc)] at h1
  refine h1.trans ?_
  simpa only [Function.comp_def, mul_inv_cancel_left₀ hc.ne'] using
    (tendsto_mul_nhdsGT_zero (inv_pos.mpr hc)).liminf_le_liminf_comp
      (u := fun r ↦ dimRatio (m₁ (c * r)) (c * r))

private lemma limsup_dimRatio_le_of_scale {c : ℝ} (hc : 0 < c) {m₁ m₂ : ℝ → ℝ≥0∞}
    (h : ∀ᶠ r in 𝓝[>] 0, m₁ (c * r) ≤ m₂ r) :
    limsup (fun r ↦ dimRatio (m₂ r) r) (𝓝[>] 0) ≤
      limsup (fun r ↦ dimRatio (m₁ r) r) (𝓝[>] 0) := by
  have h1 := limsup_le_limsup <| (eventually_Ioo_zero_one.and h).mono fun _ ⟨hr, hm⟩ ↦
    dimRatio_anti_left hm hr.1 hr.2
  rw [limsup_congr (eventually_dimRatio_scale_arg hc m₁),
    limsup_mul_of_left_tendsto_one (tendsto_ofReal_log_mul_div_log hc)] at h1
  exact h1.trans ((tendsto_mul_nhdsGT_zero hc).limsup_comp_le_limsup
    (u := fun r ↦ dimRatio (m₁ r) r))

private lemma eventually_scale_flip {c : ℝ} (hc : 0 < c) {m₁ m₂ : ℝ → ℝ≥0∞}
    (h : ∀ᶠ r in 𝓝[>] 0, m₁ r ≤ m₂ (c * r)) :
    ∀ᶠ r in 𝓝[>] 0, m₁ (c⁻¹ * r) ≤ m₂ r :=
  ((tendsto_mul_nhdsGT_zero (inv_pos.mpr hc)).eventually h).mono fun _ hr ↦ by
    simpa [mul_inv_cancel_left₀ hc.ne'] using hr

private lemma liminf_dimRatio_le_of_scale_right {c : ℝ} (hc : 0 < c) {m₁ m₂ : ℝ → ℝ≥0∞}
    (h : ∀ᶠ r in 𝓝[>] 0, m₁ r ≤ m₂ (c * r)) :
    liminf (fun r ↦ dimRatio (m₂ r) r) (𝓝[>] 0) ≤
      liminf (fun r ↦ dimRatio (m₁ r) r) (𝓝[>] 0) :=
  liminf_dimRatio_le_of_scale (inv_pos.mpr hc) (eventually_scale_flip hc h)

private lemma limsup_dimRatio_le_of_scale_right {c : ℝ} (hc : 0 < c) {m₁ m₂ : ℝ → ℝ≥0∞}
    (h : ∀ᶠ r in 𝓝[>] 0, m₁ r ≤ m₂ (c * r)) :
    limsup (fun r ↦ dimRatio (m₂ r) r) (𝓝[>] 0) ≤
      limsup (fun r ↦ dimRatio (m₁ r) r) (𝓝[>] 0) :=
  limsup_dimRatio_le_of_scale (inv_pos.mpr hc) (eventually_scale_flip hc h)

private lemma tendsto_rpow_neg_nhdsGT_zero {t : ℝ} (ht : t < 0) :
    Tendsto (fun r : ℝ ↦ r ^ t) (𝓝[>] 0) atTop :=
  (Real.tendsto_exp_atTop.comp
    (Filter.Tendsto.const_mul_atBot_of_neg ht Real.tendsto_log_nhdsGT_zero)).congr' <|
    eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦ by
      simpa [Function.comp_def, mul_comm] using (Real.rpow_def_of_pos hr t).symm

end PrivateHelpers

/-! ### Core Definitions and Basic API -/

section CoreDefs

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The guarded logarithmic ball ratio $\log \mu(B(x, r)) / \log r \in [0, \infty]$ at radius $r$.
Explicitly maps $\mu(B(x, r)) = 0$ to `⊤` and $\mu(B(x, r)) = \infty$ to `0` to guard against
Mathlib's totalized defaults `Real.log 0 = 0` and `ENNReal.toReal ⊤ = 0`. -/
noncomputable def pointwiseDimRatio (μ : Measure X) (x : X) (r : ℝ) : ℝ≥0∞ :=
  if μ (Metric.ball x r) = 0 then ⊤
  else if μ (Metric.ball x r) = ⊤ then 0
  else ENNReal.ofReal (Real.log (μ.real (Metric.ball x r)) / Real.log r)

/-- Definitional unfolding of `MeasureTheory.pointwiseDimRatio`. -/
theorem pointwiseDimRatio_def (μ : Measure X) (x : X) (r : ℝ) :
    pointwiseDimRatio μ x r =
      if μ (Metric.ball x r) = 0 then ⊤
      else if μ (Metric.ball x r) = ⊤ then 0
      else ENNReal.ofReal (Real.log (μ.real (Metric.ball x r)) / Real.log r) := rfl

/-- When $\mu(B(x, r)) = 0$, the guarded ratio evaluates to `⊤`. -/
@[simp, grind =]
theorem pointwiseDimRatio_of_measure_eq_zero {μ : Measure X} {x : X} {r : ℝ}
    (h : μ (Metric.ball x r) = 0) : pointwiseDimRatio μ x r = ⊤ := by
  simp [pointwiseDimRatio_def, h]

/-- When $\mu(B(x, r)) = \infty$, the guarded ratio evaluates to `0`. -/
@[simp, grind =]
theorem pointwiseDimRatio_of_measure_eq_top {μ : Measure X} {x : X} {r : ℝ}
    (h : μ (Metric.ball x r) = ⊤) : pointwiseDimRatio μ x r = 0 := by
  simp [pointwiseDimRatio_def, h]

/-- Evaluation of `pointwiseDimRatio` when $0 < \mu(B(x, r)) < \infty$. -/
theorem pointwiseDimRatio_of_ne_zero_of_ne_top {μ : Measure X} {x : X} {r : ℝ}
    (h0 : μ (Metric.ball x r) ≠ 0) (htop : μ (Metric.ball x r) ≠ ⊤) :
    pointwiseDimRatio μ x r =
      ENNReal.ofReal (Real.log (μ.real (Metric.ball x r)) / Real.log r) := by
  simp [pointwiseDimRatio_def, h0, htop]

/-- Antitonicity of `pointwiseDimRatio` in the measure for $0 < r < 1$. -/
theorem pointwiseDimRatio_anti_measure {μ ν : Measure X} (h : μ ≤ ν) (x : X)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    pointwiseDimRatio ν x r ≤ pointwiseDimRatio μ x r :=
  dimRatio_anti_left (h (Metric.ball x r)) hr0 hr1

/-- The lower pointwise (local) dimension $\underline{d}_\mu(x) \in [0, \infty]$ of $\mu$ at $x$. -/
noncomputable def lowerPointwiseDim (μ : Measure X) (x : X) : ℝ≥0∞ :=
  Filter.liminf (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0)

/-- The upper pointwise (local) dimension $\overline{d}_\mu(x) \in [0, \infty]$ of $\mu$ at $x$. -/
noncomputable def upperPointwiseDim (μ : Measure X) (x : X) : ℝ≥0∞ :=
  Filter.limsup (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0)

/-- Definitional unfolding of `MeasureTheory.lowerPointwiseDim`. -/
theorem lowerPointwiseDim_def (μ : Measure X) (x : X) :
    lowerPointwiseDim μ x = Filter.liminf (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0) := rfl

/-- Definitional unfolding of `MeasureTheory.upperPointwiseDim`. -/
theorem upperPointwiseDim_def (μ : Measure X) (x : X) :
    upperPointwiseDim μ x = Filter.limsup (fun r ↦ pointwiseDimRatio μ x r) (𝓝[>] 0) := rfl

/-- $\underline{d}_\mu(x) \le \overline{d}_\mu(x)$. -/
theorem lowerPointwiseDim_le_upperPointwiseDim (μ : Measure X) (x : X) :
    lowerPointwiseDim μ x ≤ upperPointwiseDim μ x := Filter.liminf_le_limsup

/-- Measure antitonicity: $\mu \le \nu \implies \underline{d}_\nu(x) \le \underline{d}_\mu(x)$. -/
theorem lowerPointwiseDim_anti_measure {μ ν : Measure X} (h : μ ≤ ν) (x : X) :
    lowerPointwiseDim ν x ≤ lowerPointwiseDim μ x :=
  liminf_dimRatio_le_of_scale one_pos <| Eventually.of_forall fun r ↦ by simpa using h (ball x r)

/-- Measure antitonicity: $\mu \le \nu \implies \overline{d}_\nu(x) \le \overline{d}_\mu(x)$. -/
theorem upperPointwiseDim_anti_measure {μ ν : Measure X} (h : μ ≤ ν) (x : X) :
    upperPointwiseDim ν x ≤ upperPointwiseDim μ x :=
  limsup_dimRatio_le_of_scale one_pos <| Eventually.of_forall fun r ↦ by simpa using h (ball x r)

/-- Lower pointwise dimension is unchanged when replacing open balls by closed balls. -/
theorem lowerPointwiseDim_eq_closedBall (μ : Measure X) (x : X) :
    lowerPointwiseDim μ x =
      Filter.liminf (fun r ↦
        if μ (Metric.closedBall x r) = 0 then ⊤
        else if μ (Metric.closedBall x r) = ⊤ then 0
        else ENNReal.ofReal (Real.log (μ.real (Metric.closedBall x r)) / Real.log r))
        (𝓝[>] 0) :=
  le_antisymm
    (liminf_dimRatio_le_of_scale (by norm_num : (0 : ℝ) < 1 / 2) <|
      eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦
        measure_mono (Metric.closedBall_subset_ball (by linarith)))
    (liminf_dimRatio_le_of_scale one_pos <| Eventually.of_forall fun _ ↦
      measure_mono (by simpa using Metric.ball_subset_closedBall))

/-- Upper pointwise dimension is unchanged when replacing open balls by closed balls. -/
theorem upperPointwiseDim_eq_closedBall (μ : Measure X) (x : X) :
    upperPointwiseDim μ x =
      Filter.limsup (fun r ↦
        if μ (Metric.closedBall x r) = 0 then ⊤
        else if μ (Metric.closedBall x r) = ⊤ then 0
        else ENNReal.ofReal (Real.log (μ.real (Metric.closedBall x r)) / Real.log r))
        (𝓝[>] 0) :=
  le_antisymm
    (limsup_dimRatio_le_of_scale (by norm_num : (0 : ℝ) < 1 / 2) <|
      eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦
        measure_mono (Metric.closedBall_subset_ball (by linarith)))
    (limsup_dimRatio_le_of_scale one_pos <| Eventually.of_forall fun _ ↦
      measure_mono (by simpa using Metric.ball_subset_closedBall))

end CoreDefs

/-! ### Sequential and Geometric Discretization -/

section Discretization

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma tendsto_seq_nhdsGT_zero {r : ℕ → ℝ} (hr_pos : ∀ n, 0 < r n)
    (hr_zero : Tendsto r atTop (𝓝 0)) : Tendsto r atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hr_zero (Eventually.of_forall hr_pos)

private lemma exists_bracket_index {r : ℕ → ℝ} (hr_anti : Antitone r)
    (hr_zero : Tendsto r atTop (𝓝 0)) {N : ℕ} {t : ℝ}
    (ht0 : 0 < t) (ht_lt : t < min (r N) (r 0)) :
    ∃ n ≥ N, r (n + 1) ≤ t ∧ t < r n := by
  classical
  have hex : ∃ k : ℕ, r k ≤ t :=
    let ⟨k, hk⟩ := (hr_zero.eventually (gt_mem_nhds ht0)).exists; ⟨k, hk.le⟩
  have hne : Nat.find hex ≠ 0 := fun h0 ↦
    not_lt_of_ge (h0 ▸ Nat.find_spec hex) (ht_lt.trans_le (min_le_right _ _))
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hle : r (n + 1) ≤ t := by simpa [hn] using Nat.find_spec hex
  refine ⟨n, ?_, hle, lt_of_not_ge (Nat.find_min hex (by omega))⟩
  by_contra hlt
  exact not_lt_of_ge ((hr_anti (Nat.not_le.mp hlt)).trans hle) (ht_lt.trans_le (min_le_left _ _))

private lemma exists_lt_mul_of_lt {a b : ℝ≥0∞} (hab : a < b) :
    ∃ q : ℝ, 0 < q ∧ q < 1 ∧ a < ENNReal.ofReal q * b := by
  by_cases hbtop : b = ⊤
  · refine ⟨1 / 2, by norm_num, by norm_num, ?_⟩
    rw [hbtop, ENNReal.mul_top (by positivity)]; exact hab.trans_le le_top
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos (zero_le.trans_lt hab).ne' hbtop
  have hlt := (ENNReal.toReal_lt_toReal (ne_top_of_lt hab) hbtop).mpr hab
  obtain ⟨q, hq_gt, hq_lt⟩ := exists_between ((div_lt_one hbpos).mpr hlt)
  have hq0 : 0 < q := (div_nonneg ENNReal.toReal_nonneg hbpos.le).trans_lt hq_gt
  refine ⟨q, hq0, hq_lt, ?_⟩
  rw [← ENNReal.ofReal_toReal (ne_top_of_lt hab), ← ENNReal.ofReal_toReal hbtop,
    ← ENNReal.ofReal_mul hq0.le]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos hq0 hbpos)).mpr ((div_lt_iff₀ hbpos).mp hq_gt)

private lemma exists_gt_mul_of_lt {b a : ℝ≥0∞} (hba : b < a) :
    ∃ q : ℝ, 1 < q ∧ ENNReal.ofReal q * b < a := by
  have hbtop : b ≠ ⊤ := ne_top_of_lt hba
  by_cases ha_top : a = ⊤
  · refine ⟨2, by norm_num, ?_⟩
    rw [ha_top]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hbtop)
  by_cases hb0 : b = 0
  · exact ⟨2, by norm_num, by rw [hb0, mul_zero]; exact zero_le.trans_lt (hb0 ▸ hba)⟩
  have hbpos : 0 < b.toReal := ENNReal.toReal_pos hb0 hbtop
  have hlt := (ENNReal.toReal_lt_toReal hbtop ha_top).mpr hba
  obtain ⟨q, hq1, hqa⟩ := exists_between ((one_lt_div hbpos).mpr hlt)
  refine ⟨q, hq1, ?_⟩
  rw [← ENNReal.ofReal_toReal hbtop, ← ENNReal.ofReal_toReal ha_top,
    ← ENNReal.ofReal_mul (by linarith)]
  exact (ENNReal.ofReal_lt_ofReal_iff (hbpos.trans hlt)).mpr ((lt_div_iff₀ hbpos).mp hqa)

/-- Discretization of lower pointwise dimension along any positive antitone sequence $r_n \to 0$
with $\log r_{n+1} / \log r_n \to 1$. -/
theorem lowerPointwiseDim_eq_liminf_of_seq (μ : Measure X) (x : X) {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1)) :
    lowerPointwiseDim μ x = Filter.liminf (fun n ↦ pointwiseDimRatio μ x (r n)) atTop := by
  refine le_antisymm ((tendsto_seq_nhdsGT_zero hr_pos hr_zero).liminf_le_liminf_comp
    (u := fun t ↦ pointwiseDimRatio μ x t)) ?_
  rw [lowerPointwiseDim_def, Filter.le_liminf_iff]
  intro a ha
  obtain ⟨b, hab, hb_lt⟩ := exists_between ha
  obtain ⟨q, _, hq1, haqb⟩ := exists_lt_mul_of_lt hab
  have hlog_inv : Tendsto (fun n ↦ Real.log (r n) / Real.log (r (n + 1))) atTop (𝓝 1) := by
    simpa using hr_log.inv₀ one_ne_zero
  obtain ⟨N, hN⟩ := eventually_atTop.mp <| (eventually_lt_of_lt_liminf hb_lt).and <|
    (hlog_inv.eventually (lt_mem_nhds hq1)).and (hr_zero.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hr_pos N) (hr_pos 0))] with t ht
  obtain ⟨n, hnN, hle, hgt⟩ := exists_bracket_index hr_anti hr_zero ht.1 ht.2
  obtain ⟨hbn, hqn, hrn1⟩ := hN n hnN
  have ht1 : t < 1 := hgt.trans hrn1
  have hdiv := div_log_le_div_log (Real.log_neg (hr_pos n) hrn1) (hr_pos (n + 1)) hle ht1
  calc a < ENNReal.ofReal q * b := haqb
    _ ≤ ENNReal.ofReal (Real.log (r n) / Real.log (r (n + 1))) * pointwiseDimRatio μ x (r n) :=
        mul_le_mul' (ENNReal.ofReal_le_ofReal hqn.le) hbn.le
    _ ≤ ENNReal.ofReal (Real.log (r n) / Real.log t) * dimRatio (μ (ball x (r n))) (r n) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdiv) zero_le
    _ = dimRatio (μ (ball x (r n))) t :=
        (dimRatio_scale_right (μ (ball x (r n))) (hr_pos n) hrn1 ht.1 ht1).symm
    _ ≤ pointwiseDimRatio μ x t :=
        dimRatio_anti_left (measure_mono (Metric.ball_subset_ball hgt.le)) ht.1 ht1

/-- Discretization of upper pointwise dimension along any positive antitone sequence $r_n \to 0$
with $\log r_{n+1} / \log r_n \to 1$. -/
theorem upperPointwiseDim_eq_limsup_of_seq (μ : Measure X) (x : X) {r : ℕ → ℝ}
    (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1)) :
    upperPointwiseDim μ x = Filter.limsup (fun n ↦ pointwiseDimRatio μ x (r n)) atTop := by
  refine le_antisymm ?_ ((tendsto_seq_nhdsGT_zero hr_pos hr_zero).limsup_comp_le_limsup
    (u := fun t ↦ pointwiseDimRatio μ x t))
  rw [upperPointwiseDim_def, Filter.limsup_le_iff]
  intro a ha
  obtain ⟨b, hb_gt, hba⟩ := exists_between ha
  obtain ⟨q, hq1, hqba⟩ := exists_gt_mul_of_lt hba
  obtain ⟨N, hN⟩ := eventually_atTop.mp <|
    ((tendsto_add_atTop_nat 1).eventually (eventually_lt_of_limsup_lt hb_gt)).and <|
      (hr_log.eventually (gt_mem_nhds hq1)).and (hr_zero.eventually (gt_mem_nhds zero_lt_one))
  filter_upwards [Ioo_mem_nhdsGT (lt_min (hr_pos N) (hr_pos 0))] with t ht
  obtain ⟨n, hnN, hle, hgt⟩ := exists_bracket_index hr_anti hr_zero ht.1 ht.2
  obtain ⟨hbn, hqn, hrn1⟩ := hN n hnN
  have ht1 : t < 1 := hgt.trans hrn1
  have hrn1' : r (n + 1) < 1 := (hr_anti (Nat.le_succ n)).trans_lt hrn1
  have hdiv := div_log_le_div_log (Real.log_neg (hr_pos (n + 1)) hrn1') ht.1 hgt.le hrn1
  calc pointwiseDimRatio μ x t ≤ dimRatio (μ (ball x (r (n + 1)))) t :=
        dimRatio_anti_left (measure_mono (Metric.ball_subset_ball hle)) ht.1 ht1
    _ = ENNReal.ofReal (Real.log (r (n + 1)) / Real.log t) *
          dimRatio (μ (ball x (r (n + 1)))) (r (n + 1)) :=
        dimRatio_scale_right (μ (ball x (r (n + 1)))) (hr_pos (n + 1)) hrn1' ht.1 ht1
    _ ≤ ENNReal.ofReal (Real.log (r (n + 1)) / Real.log (r n)) *
          pointwiseDimRatio μ x (r (n + 1)) :=
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hdiv) zero_le
    _ ≤ ENNReal.ofReal q * b := mul_le_mul' (ENNReal.ofReal_le_ofReal hqn.le) hbn.le
    _ < a := hqba

/-- Positive sequences $r_n \to 0$ with $c r_n \le r_{n+1} \le r_n$ ($c > 0$) satisfy
$\log r_{n+1} / \log r_n \to 1$. -/
theorem tendsto_log_succ_div_log_of_ratio_bound {r : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hstep : ∀ n, c * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n) :
    Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1) := by
  have hlog := Real.tendsto_log_nhdsGT_zero.comp (tendsto_seq_nhdsGT_zero hr_pos hr_zero)
  have hupper : Tendsto (fun n ↦ Real.log c / Real.log (r n) + 1) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := Real.log c)).div_atBot hlog).add_const (1 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [hr_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    exact (le_div_iff_of_neg (Real.log_neg (hr_pos n) hn)).mpr
      (by simpa using Real.log_le_log (hr_pos (n + 1)) (hstep n).2)
  · filter_upwards [hr_zero.eventually (gt_mem_nhds zero_lt_one)] with n hn
    have hlogn : Real.log (r n) < 0 := Real.log_neg (hr_pos n) hn
    have h1 : Real.log c + Real.log (r n) ≤ Real.log (r (n + 1)) := by
      rw [← Real.log_mul hc.ne' (hr_pos n).ne']
      exact Real.log_le_log (mul_pos hc (hr_pos n)) (hstep n).1
    simpa [add_div, div_self hlogn.ne] using div_le_div_of_neg_right h1 hlogn

/-- Discretization of $\underline{d}_\mu(x)$ along a positive bounded-ratio sequence $r_n \to 0$. -/
theorem lowerPointwiseDim_eq_liminf_of_ratio_bound (μ : Measure X) (x : X) {r : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hstep : ∀ n, c * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n) :
    lowerPointwiseDim μ x = Filter.liminf (fun n ↦ pointwiseDimRatio μ x (r n)) atTop :=
  lowerPointwiseDim_eq_liminf_of_seq μ x hr_pos (antitone_nat_of_succ_le fun n ↦ (hstep n).2)
    hr_zero (tendsto_log_succ_div_log_of_ratio_bound hc hr_pos hr_zero hstep)

/-- Discretization of $\overline{d}_\mu(x)$ along a positive bounded-ratio sequence $r_n \to 0$. -/
theorem upperPointwiseDim_eq_limsup_of_ratio_bound (μ : Measure X) (x : X) {r : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hr_pos : ∀ n, 0 < r n) (hr_zero : Tendsto r atTop (𝓝 0))
    (hstep : ∀ n, c * r n ≤ r (n + 1) ∧ r (n + 1) ≤ r n) :
    upperPointwiseDim μ x = Filter.limsup (fun n ↦ pointwiseDimRatio μ x (r n)) atTop :=
  upperPointwiseDim_eq_limsup_of_seq μ x hr_pos (antitone_nat_of_succ_le fun n ↦ (hstep n).2)
    hr_zero (tendsto_log_succ_div_log_of_ratio_bound hc hr_pos hr_zero hstep)

/-- Geometric discretization of $\underline{d}_\mu(x)$ along $r_n = \rho^n$ ($\rho \in (0, 1)$). -/
theorem lowerPointwiseDim_eq_liminf_pow (μ : Measure X) (x : X) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    lowerPointwiseDim μ x = Filter.liminf (fun n : ℕ ↦ pointwiseDimRatio μ x (ρ ^ n)) atTop :=
  lowerPointwiseDim_eq_liminf_of_ratio_bound μ x hρ0 (fun n ↦ pow_pos hρ0 n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1) fun n ↦
    ⟨by rw [pow_succ, mul_comm], pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ n)⟩

/-- Geometric discretization of $\overline{d}_\mu(x)$ along $r_n = \rho^n$ ($\rho \in (0, 1)$). -/
theorem upperPointwiseDim_eq_limsup_pow (μ : Measure X) (x : X) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    upperPointwiseDim μ x = Filter.limsup (fun n : ℕ ↦ pointwiseDimRatio μ x (ρ ^ n)) atTop :=
  upperPointwiseDim_eq_limsup_of_ratio_bound μ x hρ0 (fun n ↦ pow_pos hρ0 n)
    (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1) fun n ↦
    ⟨by rw [pow_succ, mul_comm], pow_le_pow_of_le_one hρ0.le hρ1.le (Nat.le_succ n)⟩

/-- Evaluation of $\underline{d}_\mu(x)$ from convergence of `pointwiseDimRatio μ x (r n)`. -/
theorem lowerPointwiseDim_eq_of_tendsto_seq (μ : Measure X) (x : X) {r : ℕ → ℝ} {d : ℝ≥0∞}
    (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1))
    (htend : Tendsto (fun n ↦ pointwiseDimRatio μ x (r n)) atTop (𝓝 d)) :
    lowerPointwiseDim μ x = d := by
  rw [lowerPointwiseDim_eq_liminf_of_seq μ x hr_pos hr_anti hr_zero hr_log, htend.liminf_eq]

/-- Evaluation of $\overline{d}_\mu(x)$ from convergence of `pointwiseDimRatio μ x (r n)`. -/
theorem upperPointwiseDim_eq_of_tendsto_seq (μ : Measure X) (x : X) {r : ℕ → ℝ} {d : ℝ≥0∞}
    (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1))
    (htend : Tendsto (fun n ↦ pointwiseDimRatio μ x (r n)) atTop (𝓝 d)) :
    upperPointwiseDim μ x = d := by
  rw [upperPointwiseDim_eq_limsup_of_seq μ x hr_pos hr_anti hr_zero hr_log, htend.limsup_eq]

private lemma ofReal_le_of_forall_pos_lt {s : ℝ} {d : ℝ≥0∞}
    (h : ∀ a : ℝ, 0 < a → a < s → ENNReal.ofReal a ≤ d) : ENNReal.ofReal s ≤ d := by
  by_cases hs : s ≤ 0
  · rw [ENNReal.ofReal_eq_zero.mpr hs]; exact zero_le
  push Not at hs
  refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
  by_cases ha0 : a = 0
  · rw [ha0]; exact zero_le
  have hatop : a ≠ ⊤ := ne_top_of_lt ha
  have halt : a.toReal < s := by
    simpa [ENNReal.toReal_ofReal hs.le] using
      (ENNReal.toReal_lt_toReal hatop ENNReal.ofReal_ne_top).mpr ha
  rw [← ENNReal.ofReal_toReal hatop]; exact h a.toReal (ENNReal.toReal_pos ha0 hatop) halt

private lemma le_ofReal_of_forall_gt {s : ℝ} (hs : 0 ≤ s) {d : ℝ≥0∞}
    (h : ∀ t : ℝ, s < t → d ≤ ENNReal.ofReal t) : d ≤ ENNReal.ofReal s :=
  ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦
    (h (s + ε) (by linarith [NNReal.coe_pos.mpr hε])).trans_eq
      (by rw [ENNReal.ofReal_add hs (NNReal.coe_nonneg ε), ENNReal.ofReal_coe_nnreal])

/-- Direct evaluation of $\overline{d}_\mu(x) = s$ from sequential ball-measure bounds along a
positive antitone sequence $r_n \to 0$ with $\log r_{n+1} / \log r_n \to 1$. -/
theorem upperPointwiseDim_eq_of_ball_seq_bounds (μ : Measure X) (x : X) {r : ℕ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1))
    (h_lower : ∀ t, 0 < t → t < s →
      ∃ᶠ n in atTop, μ (Metric.ball x (r n)) ≤ ENNReal.ofReal (r n ^ t))
    (h_upper : ∀ t, s < t →
      ∀ᶠ n in atTop, ENNReal.ofReal (r n ^ t) ≤ μ (Metric.ball x (r n))) :
    upperPointwiseDim μ x = ENNReal.ofReal s := by
  rw [upperPointwiseDim_eq_limsup_of_seq μ x hr_pos hr_anti hr_zero hr_log]
  have hlt1 : ∀ᶠ n in atTop, r n < 1 := hr_zero.eventually (gt_mem_nhds zero_lt_one)
  refine le_antisymm
    (le_ofReal_of_forall_gt hs fun t hst ↦ limsup_le_of_le (by isBoundedDefault)
      ((hlt1.and (h_upper t hst)).mono fun n ⟨hn, hmn⟩ ↦
        dimRatio_le_ofReal_of_rpow_le (hr_pos n) hn hmn))
    (ofReal_le_of_forall_pos_lt fun t ht0 hts ↦ le_limsup_of_frequently_le
      (((h_lower t ht0 hts).and_eventually hlt1).mono fun n ⟨hmn, hn1⟩ ↦
        ofReal_le_dimRatio_of_le_rpow (hr_pos n) hn1 hmn))

/-- Direct evaluation of $\underline{d}_\mu(x) = s$ from sequential ball-measure bounds along a
positive antitone sequence $r_n \to 0$ with $\log r_{n+1} / \log r_n \to 1$. -/
theorem lowerPointwiseDim_eq_of_ball_seq_bounds (μ : Measure X) (x : X) {r : ℕ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hr_pos : ∀ n, 0 < r n) (hr_anti : Antitone r) (hr_zero : Tendsto r atTop (𝓝 0))
    (hr_log : Tendsto (fun n ↦ Real.log (r (n + 1)) / Real.log (r n)) atTop (𝓝 1))
    (h_lower : ∀ t, 0 < t → t < s →
      ∀ᶠ n in atTop, μ (Metric.ball x (r n)) ≤ ENNReal.ofReal (r n ^ t))
    (h_upper : ∀ t, s < t →
      ∃ᶠ n in atTop, ENNReal.ofReal (r n ^ t) ≤ μ (Metric.ball x (r n))) :
    lowerPointwiseDim μ x = ENNReal.ofReal s := by
  rw [lowerPointwiseDim_eq_liminf_of_seq μ x hr_pos hr_anti hr_zero hr_log]
  have hlt1 : ∀ᶠ n in atTop, r n < 1 := hr_zero.eventually (gt_mem_nhds zero_lt_one)
  refine le_antisymm
    (le_ofReal_of_forall_gt hs fun t hst ↦ liminf_le_of_frequently_le
      (((h_upper t hst).and_eventually hlt1).mono fun n ⟨hmn, hn1⟩ ↦
        dimRatio_le_ofReal_of_rpow_le (hr_pos n) hn1 hmn))
    (ofReal_le_of_forall_pos_lt fun t ht0 hts ↦ le_liminf_of_le (by isBoundedDefault)
      ((hlt1.and (h_lower t ht0 hts)).mono fun n ⟨hn1, hmn⟩ ↦
        ofReal_le_dimRatio_of_le_rpow (hr_pos n) hn1 hmn))

end Discretization

/-! ### Power-Law Threshold Characterizations -/

section Thresholds

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma eventually_measure_ball_le_rpow_of_neg {μ : Measure X} {x : X}
    (hfin : ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤) {t : ℝ} (ht : t < 0) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t) := by
  obtain ⟨r₀, hr₀_pos, hr₀_fin⟩ := hfin
  set M := (μ (Metric.ball x r₀)).toReal
  filter_upwards [Ioo_mem_nhdsGT hr₀_pos,
    (tendsto_rpow_neg_nhdsGT_zero ht).eventually (Ici_mem_atTop M)] with r hr hMr
  exact (measure_mono (Metric.ball_subset_ball hr.2.le)).trans <|
    (ENNReal.ofReal_toReal hr₀_fin.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hMr)

/-- Lower-threshold characterization of $\underline{d}_\mu(x)$ under local finiteness around $x$,
valid for all $s \in \mathbb{R}$. -/
theorem ofReal_le_lowerPointwiseDim_iff {μ : Measure X} {x : X}
    (hfin : ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤) (s : ℝ) :
    ENNReal.ofReal s ≤ lowerPointwiseDim μ x ↔
      ∀ t < s, ∀ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t) := by
  refine ⟨fun hs t hts ↦ ?_, fun h ↦ ofReal_le_of_forall_pos_lt fun t _ hts ↦
    le_liminf_of_le (by isBoundedDefault) ((eventually_Ioo_zero_one.and (h t hts)).mono
      fun _ ⟨hr, hmr⟩ ↦ ofReal_le_dimRatio_of_le_rpow hr.1 hr.2 hmr)⟩
  by_cases hs0 : s ≤ 0
  · exact eventually_measure_ball_le_rpow_of_neg hfin (hts.trans_le hs0)
  push Not at hs0
  obtain ⟨u, htu, hus⟩ := exists_between (max_lt hts hs0)
  have hult := ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr hus).trans_le hs
  filter_upwards [eventually_Ioo_zero_one, eventually_lt_of_lt_liminf hult] with r hr hru
  exact le_rpow_of_ofReal_lt_dimRatio hr.1 hr.2 ((le_max_right t 0).trans_lt htu)
    ((le_max_left t 0).trans_lt htu).le hru

/-- Upper-threshold characterization of $\overline{d}_\mu(x)$ for $s \ge 0$ (no finiteness
needed). -/
theorem upperPointwiseDim_le_ofReal_iff {μ : Measure X} {x : X} {s : ℝ} (hs : 0 ≤ s) :
    upperPointwiseDim μ x ≤ ENNReal.ofReal s ↔
      ∀ t > s, ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (r ^ t) ≤ μ (Metric.ball x r) := by
  refine ⟨fun hle t hst ↦ ?_, fun h ↦ le_ofReal_of_forall_gt hs fun t hst ↦
    limsup_le_of_le (by isBoundedDefault) ((eventually_Ioo_zero_one.and (h t hst)).mono
      fun _ ⟨hr, hmr⟩ ↦ dimRatio_le_ofReal_of_rpow_le hr.1 hr.2 hmr)⟩
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  have hlt := hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt hsu)).mpr hsu)
  filter_upwards [eventually_Ioo_zero_one, eventually_lt_of_limsup_lt hlt] with r hr hru
  exact rpow_le_of_dimRatio_lt_ofReal hr.1 hr.2 (hs.trans_lt hsu) hut.le hru

/-- Lower-threshold characterization of $\overline{d}_\mu(x)$ under local finiteness around $x$,
valid for all $s \in \mathbb{R}$. -/
theorem ofReal_le_upperPointwiseDim_iff {μ : Measure X} {x : X}
    (hfin : ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤) (s : ℝ) :
    ENNReal.ofReal s ≤ upperPointwiseDim μ x ↔
      ∀ t < s, ∃ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (r ^ t) := by
  refine ⟨fun hs t hts ↦ ?_, fun h ↦ ofReal_le_of_forall_pos_lt fun t _ hts ↦
    le_limsup_of_frequently_le (((h t hts).and_eventually eventually_Ioo_zero_one).mono
      fun _ ⟨hmr, hr⟩ ↦ ofReal_le_dimRatio_of_le_rpow hr.1 hr.2 hmr)⟩
  by_cases hs0 : s ≤ 0
  · exact (eventually_measure_ball_le_rpow_of_neg hfin (hts.trans_le hs0)).frequently
  push Not at hs0
  obtain ⟨u, htu, hus⟩ := exists_between (max_lt hts hs0)
  have hult := ((ENNReal.ofReal_lt_ofReal_iff hs0).mpr hus).trans_le hs
  exact ((frequently_lt_of_lt_limsup (by isBoundedDefault) hult).and_eventually
    eventually_Ioo_zero_one).mono fun _ ⟨hru, hr⟩ ↦
      le_rpow_of_ofReal_lt_dimRatio hr.1 hr.2 ((le_max_right t 0).trans_lt htu)
        ((le_max_left t 0).trans_lt htu).le hru

/-- Upper-threshold characterization of $\underline{d}_\mu(x)$ for $s \ge 0$ (no finiteness
needed). -/
theorem lowerPointwiseDim_le_ofReal_iff {μ : Measure X} {x : X} {s : ℝ} (hs : 0 ≤ s) :
    lowerPointwiseDim μ x ≤ ENNReal.ofReal s ↔
      ∀ t > s, ∃ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (r ^ t) ≤ μ (Metric.ball x r) := by
  refine ⟨fun hle t hst ↦ ?_, fun h ↦ le_ofReal_of_forall_gt hs fun t hst ↦
    liminf_le_of_frequently_le (((h t hst).and_eventually eventually_Ioo_zero_one).mono
      fun _ ⟨hmr, hr⟩ ↦ dimRatio_le_ofReal_of_rpow_le hr.1 hr.2 hmr)⟩
  obtain ⟨u, hsu, hut⟩ := exists_between hst
  have hlt := hle.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (hs.trans_lt hsu)).mpr hsu)
  exact ((frequently_lt_of_liminf_lt (by isBoundedDefault) hlt).and_eventually
    eventually_Ioo_zero_one).mono fun _ ⟨hru, hr⟩ ↦
      rpow_le_of_dimRatio_lt_ofReal hr.1 hr.2 (hs.trans_lt hsu) hut.le hru

/-- If $\mu(B(x, r)) \le C r^s$ eventually as $r \to 0^+$ ($C, s \in \mathbb{R}$), then
`ENNReal.ofReal s ≤ lowerPointwiseDim μ x`. -/
theorem ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow {μ : Measure X} {x : X}
    {C s : ℝ} (h : ∀ᶠ r : ℝ in 𝓝[>] 0, μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ENNReal.ofReal s ≤ lowerPointwiseDim μ x := by
  have hfin : ∃ r₀ > 0, μ (Metric.ball x r₀) < ⊤ :=
    let ⟨r₀, hr₀_pos, hr₀_le⟩ := ((eventually_mem_nhdsWithin.mono fun _ hr ↦ hr).and h).exists
    ⟨r₀, hr₀_pos, hr₀_le.trans_lt ENNReal.ofReal_lt_top⟩
  rw [ofReal_le_lowerPointwiseDim_iff hfin]
  intro t hts
  have hlarge := (tendsto_rpow_neg_nhdsGT_zero (sub_lt_zero.mpr hts)).eventually (Ici_mem_atTop C)
  filter_upwards [self_mem_nhdsWithin, h, hlarge] with r (hr : 0 < r) hmr hCr
  refine hmr.trans (ENNReal.ofReal_le_ofReal ?_)
  calc C * r ^ s ≤ r ^ (t - s) * r ^ s :=
        mul_le_mul_of_nonneg_right hCr (Real.rpow_pos_of_pos hr s).le
    _ = r ^ ((t - s) + s) := (Real.rpow_add hr (t - s) s).symm
    _ = r ^ t := by ring_nf

/-- If $c r^s \le \mu(B(x, r))$ eventually as $r \to 0^+$ ($c > 0$, $s \ge 0$), then
`upperPointwiseDim μ x ≤ ENNReal.ofReal s`. -/
theorem upperPointwiseDim_le_ofReal_of_eventually_mul_rpow_le {μ : Measure X} {x : X}
    {c s : ℝ} (hc : 0 < c) (hs : 0 ≤ s)
    (h : ∀ᶠ r : ℝ in 𝓝[>] 0, ENNReal.ofReal (c * r ^ s) ≤ μ (Metric.ball x r)) :
    upperPointwiseDim μ x ≤ ENNReal.ofReal s := by
  rw [upperPointwiseDim_le_ofReal_iff hs]
  intro t hst
  have hlarge :=
    (tendsto_rpow_neg_nhdsGT_zero (sub_lt_zero.mpr hst)).eventually (Ici_mem_atTop c⁻¹)
  filter_upwards [self_mem_nhdsWithin, h, hlarge] with r (hr : 0 < r) hmr hcr
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hmr
  have hmul : 1 ≤ c * r ^ (s - t) :=
    (mul_inv_cancel₀ hc.ne').symm.trans_le (mul_le_mul_of_nonneg_left hcr hc.le)
  calc r ^ t = 1 * r ^ t := (one_mul _).symm
    _ ≤ (c * r ^ (s - t)) * r ^ t :=
        mul_le_mul_of_nonneg_right hmul (Real.rpow_pos_of_pos hr t).le
    _ = c * r ^ ((s - t) + t) := by rw [mul_assoc, ← Real.rpow_add hr]
    _ = c * r ^ s := by ring_nf

end Thresholds

/-! ### Lower Semicontinuity and Borel Measurability -/

section Measurability

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- For any measure $\mu$ on a pseudometric space $X$ and any $r \in \mathbb{R}$,
$x \mapsto \mu(B(x, r))$ is lower semicontinuous (without measurability or countability). -/
theorem lowerSemicontinuous_measure_ball (μ : Measure X) (r : ℝ) :
    LowerSemicontinuous (fun x : X ↦ μ (Metric.ball x r)) := by
  intro x c hcx; dsimp only at hcx ⊢
  by_cases hr : r ≤ 0
  · rw [Metric.ball_eq_empty.mpr hr, measure_empty] at hcx; exact absurd hcx (not_lt_of_ge zero_le)
  push Not at hr
  have hmono : Monotone (fun n : ℕ ↦ Metric.ball x (r - r / ((n : ℝ) + 2))) := fun m n hmn ↦
    Metric.ball_subset_ball (sub_le_sub_left
      (div_le_div_of_nonneg_left hr.le (by positivity) (by gcongr)) r)
  have hunion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (r - r / ((n : ℝ) + 2)) := by
    ext y; simp only [mem_iUnion, Metric.mem_ball]
    refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ hn.trans (sub_lt_self r (div_pos hr (by positivity)))⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist y x))
    have hdiv : r / ((n : ℝ) + 2) < r - dist y x := by
      rw [div_lt_iff₀ (by positivity)]
      linarith [(div_lt_iff₀ (sub_pos.mpr hy)).mp (hn.trans (by linarith) :
        r / (r - dist y x) < (n : ℝ) + 2)]
    exact ⟨n, by linarith⟩
  rw [hunion, hmono.measure_iUnion] at hcx
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hcx
  set ε : ℝ := r / ((n : ℝ) + 2)
  filter_upwards [Metric.ball_mem_nhds x (div_pos hr (by positivity) : 0 < ε)] with y hy
  refine hn.trans_le (measure_mono fun z hz ↦ ?_)
  rw [Metric.mem_ball] at hz hy ⊢
  calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
    _ < (r - ε) + ε := add_lt_add hz (by rwa [dist_comm])
    _ = r := sub_add_cancel r ε

/-- Measurability of $x \mapsto \mu(B(x, r))$ under `[OpensMeasurableSpace X]`. -/
theorem measurable_measure_ball [OpensMeasurableSpace X] (μ : Measure X) (r : ℝ) :
    Measurable (fun x : X ↦ μ (Metric.ball x r)) :=
  (lowerSemicontinuous_measure_ball μ r).measurable

private lemma measurable_dimRatio (r : ℝ) : Measurable (fun m : ℝ≥0∞ ↦ dimRatio m r) := by
  unfold dimRatio
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  refine Measurable.ite (measurableSet_eq_fun measurable_id measurable_const) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp
    ((Real.measurable_log.comp ENNReal.measurable_toReal).div_const (Real.log r))

/-- Measurability of $x \mapsto \mathrm{pointwiseDimRatio}(\mu, x, r)$. -/
theorem measurable_pointwiseDimRatio [OpensMeasurableSpace X] (μ : Measure X) (r : ℝ) :
    Measurable (fun x : X ↦ pointwiseDimRatio μ x r) :=
  (measurable_dimRatio r).comp (measurable_measure_ball μ r)

/-- Borel measurability of the lower pointwise dimension $x \mapsto \underline{d}_\mu(x)$. -/
theorem measurable_lowerPointwiseDim [OpensMeasurableSpace X] (μ : Measure X) :
    Measurable (fun x : X ↦ lowerPointwiseDim μ x) := by
  have heq : (fun x : X ↦ lowerPointwiseDim μ x) =
      fun x ↦ Filter.liminf (fun n : ℕ ↦ pointwiseDimRatio μ x ((1 / 2 : ℝ) ^ n)) atTop :=
    funext fun x ↦ lowerPointwiseDim_eq_liminf_pow μ x (by norm_num) (by norm_num)
  exact heq ▸ Measurable.liminf fun n ↦ measurable_pointwiseDimRatio μ ((1 / 2 : ℝ) ^ n)

/-- Borel measurability of the upper pointwise dimension $x \mapsto \overline{d}_\mu(x)$. -/
theorem measurable_upperPointwiseDim [OpensMeasurableSpace X] (μ : Measure X) :
    Measurable (fun x : X ↦ upperPointwiseDim μ x) := by
  have heq : (fun x : X ↦ upperPointwiseDim μ x) =
      fun x ↦ Filter.limsup (fun n : ℕ ↦ pointwiseDimRatio μ x ((1 / 2 : ℝ) ^ n)) atTop :=
    funext fun x ↦ upperPointwiseDim_eq_limsup_pow μ x (by norm_num) (by norm_num)
  exact heq ▸ Measurable.limsup fun n ↦ measurable_pointwiseDimRatio μ ((1 / 2 : ℝ) ^ n)

end Measurability

/-! ### Scaling, Lipschitz, Bi-Lipschitz, and Metric-Equivalence Invariance -/

section Scaling

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma tendsto_ofReal_abs_log_div_log (a : ℝ) :
    Tendsto (fun r : ℝ ↦ ENNReal.ofReal |a / Real.log r|) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun r : ℝ ↦ |a / Real.log r|) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((tendsto_const_nhds (x := a)).div_atBot Real.tendsto_log_nhdsGT_zero).abs
  simpa only [ENNReal.ofReal_zero, Function.comp_def] using
    (ENNReal.continuous_ofReal.tendsto 0).comp h

private lemma eventually_smul_dimRatio_le (μ : Measure X) (x : X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, pointwiseDimRatio (c • μ) x r ≤
      pointwiseDimRatio μ x r + ENNReal.ofReal |Real.log c.toReal / Real.log r| :=
  Eventually.of_forall fun r ↦ by
    change dimRatio ((c • μ) (Metric.ball x r)) r ≤
      dimRatio (μ (Metric.ball x r)) r + ENNReal.ofReal |Real.log c.toReal / Real.log r|
    rw [smul_apply, smul_eq_mul]
    exact dimRatio_mul_le_add hc0 hctop r

private lemma lowerPointwiseDim_smul_le (μ : Measure X) (x : X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : lowerPointwiseDim (c • μ) x ≤ lowerPointwiseDim μ x :=
  (liminf_le_liminf (eventually_smul_dimRatio_le μ x hc0 hctop)).trans_eq <|
    ENNReal.liminf_add_of_right_tendsto_zero (tendsto_ofReal_abs_log_div_log (Real.log c.toReal)) _

private lemma upperPointwiseDim_smul_le (μ : Measure X) (x : X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : upperPointwiseDim (c • μ) x ≤ upperPointwiseDim μ x :=
  (limsup_le_limsup (eventually_smul_dimRatio_le μ x hc0 hctop)).trans_eq <|
    ENNReal.limsup_add_of_right_tendsto_zero (tendsto_ofReal_abs_log_div_log (Real.log c.toReal)) _

/-- Positive finite scalar multiplication leaves $\underline{d}_\mu(x)$ invariant. -/
theorem lowerPointwiseDim_smul (μ : Measure X) (x : X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : lowerPointwiseDim (c • μ) x = lowerPointwiseDim μ x := by
  refine le_antisymm (lowerPointwiseDim_smul_le μ x hc0 hctop) ?_
  have h := lowerPointwiseDim_smul_le (c • μ) x
    (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0)
  rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul] at h

/-- Positive finite scalar multiplication leaves $\overline{d}_\mu(x)$ invariant. -/
theorem upperPointwiseDim_smul (μ : Measure X) (x : X) {c : ℝ≥0∞}
    (hc0 : c ≠ 0) (hctop : c ≠ ⊤) : upperPointwiseDim (c • μ) x = upperPointwiseDim μ x := by
  refine le_antisymm (upperPointwiseDim_smul_le μ x hc0 hctop) ?_
  have h := upperPointwiseDim_smul_le (c • μ) x
    (ENNReal.inv_ne_zero.mpr hctop) (ENNReal.inv_ne_top.mpr hc0)
  rwa [smul_smul, ENNReal.inv_mul_cancel hc0 hctop, one_smul] at h

end Scaling

section MetricMaps

private lemma lt_of_le_mul_lt {a b C r : ℝ} (hC : 0 < C) (h : a ≤ C * b) (hb : b < C⁻¹ * r) :
    a < r :=
  calc a ≤ C * b := h
    _ < C * (C⁻¹ * r) := mul_lt_mul_of_pos_left hb hC
    _ = r := mul_inv_cancel_left₀ hC.ne' r

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  [MeasurableSpace X] [MeasurableSpace Y]

/-- Lipschitz pushforwards do not increase lower pointwise dimension. -/
theorem lowerPointwiseDim_map_of_lipschitz [OpensMeasurableSpace X] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (μ : Measure X) (x : X) :
    lowerPointwiseDim (μ.map f) (f x) ≤ lowerPointwiseDim μ x := by
  have hC : 0 < max (K : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine liminf_dimRatio_le_of_scale (inv_pos.mpr hC) <| Eventually.of_forall fun r ↦ ?_
  rw [Measure.map_apply hf.continuous.measurable Metric.isOpen_ball.measurableSet]
  exact measure_mono fun y hy ↦ lt_of_le_mul_lt hC
    ((hf.dist_le_mul y x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) hy

/-- Lipschitz pushforwards do not increase upper pointwise dimension. -/
theorem upperPointwiseDim_map_of_lipschitz [OpensMeasurableSpace X] [BorelSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : LipschitzWith K f) (μ : Measure X) (x : X) :
    upperPointwiseDim (μ.map f) (f x) ≤ upperPointwiseDim μ x := by
  have hC : 0 < max (K : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine limsup_dimRatio_le_of_scale (inv_pos.mpr hC) <| Eventually.of_forall fun r ↦ ?_
  rw [Measure.map_apply hf.continuous.measurable Metric.isOpen_ball.measurableSet]
  exact measure_mono fun y hy ↦ lt_of_le_mul_lt hC
    ((hf.dist_le_mul y x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)) hy

/-- Antilipschitz measurable pushforwards do not decrease lower pointwise dimension. -/
theorem lowerPointwiseDim_map_of_antilipschitz [OpensMeasurableSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) {μ : Measure X}
    (hfm : AEMeasurable f μ) (x : X) :
    lowerPointwiseDim μ x ≤ lowerPointwiseDim (μ.map f) (f x) := by
  have hC : 0 < max (K : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine liminf_dimRatio_le_of_scale_right hC <| Eventually.of_forall fun r ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hfm Metric.isOpen_ball.measurableSet]
  exact measure_mono fun y (hy : dist (f y) (f x) < r) ↦
    ((hf.le_mul_dist y x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)).trans_lt
      (mul_lt_mul_of_pos_left hy hC)

/-- Antilipschitz measurable pushforwards do not decrease upper pointwise dimension. -/
theorem upperPointwiseDim_map_of_antilipschitz [OpensMeasurableSpace Y]
    {K : ℝ≥0} {f : X → Y} (hf : AntilipschitzWith K f) {μ : Measure X}
    (hfm : AEMeasurable f μ) (x : X) :
    upperPointwiseDim μ x ≤ upperPointwiseDim (μ.map f) (f x) := by
  have hC : 0 < max (K : ℝ) 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine limsup_dimRatio_le_of_scale_right hC <| Eventually.of_forall fun r ↦ ?_
  rw [Measure.map_apply_of_aemeasurable hfm Metric.isOpen_ball.measurableSet]
  exact measure_mono fun y (hy : dist (f y) (f x) < r) ↦
    ((hf.le_mul_dist y x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)).trans_lt
      (mul_lt_mul_of_pos_left hy hC)

/-- Bi-Lipschitz invariance of lower pointwise dimension. -/
theorem lowerPointwiseDim_map_of_biLipschitz [OpensMeasurableSpace X] [BorelSpace Y]
    {K₁ K₂ : ℝ≥0} {f : X → Y} (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (μ : Measure X) (x : X) :
    lowerPointwiseDim (μ.map f) (f x) = lowerPointwiseDim μ x :=
  le_antisymm (lowerPointwiseDim_map_of_lipschitz hlip μ x)
    (lowerPointwiseDim_map_of_antilipschitz hanti hlip.continuous.measurable.aemeasurable x)

/-- Bi-Lipschitz invariance of upper pointwise dimension. -/
theorem upperPointwiseDim_map_of_biLipschitz [OpensMeasurableSpace X] [BorelSpace Y]
    {K₁ K₂ : ℝ≥0} {f : X → Y} (hanti : AntilipschitzWith K₁ f) (hlip : LipschitzWith K₂ f)
    (μ : Measure X) (x : X) :
    upperPointwiseDim (μ.map f) (f x) = upperPointwiseDim μ x :=
  le_antisymm (upperPointwiseDim_map_of_lipschitz hlip μ x)
    (upperPointwiseDim_map_of_antilipschitz hanti hlip.continuous.measurable.aemeasurable x)

end MetricMaps

section EquivMetric

/-- Equivalent pseudometrics ($C^{-1} d_1(y, x) \le d_2(y, x) \le C d_1(y, x)$) define the same
lower pointwise dimension at $x$. -/
theorem lowerPointwiseDim_eq_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : PseudoMetricSpace X) (μ : Measure X) (x : X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ y : X, C⁻¹ * @dist X m₁.toDist y x ≤ @dist X m₂.toDist y x)
    (hhi : ∀ y : X, @dist X m₂.toDist y x ≤ C * @dist X m₁.toDist y x) :
    @lowerPointwiseDim X m₂ _ μ x = @lowerPointwiseDim X m₁ _ μ x :=
  le_antisymm
    (liminf_dimRatio_le_of_scale (inv_pos.mpr hC) <| Eventually.of_forall fun _ ↦
      measure_mono fun y hy ↦ lt_of_le_mul_lt hC (hhi y) hy)
    (liminf_dimRatio_le_of_scale_right hC <| Eventually.of_forall fun _ ↦
      measure_mono fun y (hy : @dist X m₂.toDist y x < _) ↦ by
        have := mul_lt_mul_of_pos_left ((hlo y).trans_lt hy) hC
        rwa [mul_inv_cancel_left₀ hC.ne'] at this)

/-- Equivalent pseudometrics ($C^{-1} d_1(y, x) \le d_2(y, x) \le C d_1(y, x)$) define the same
upper pointwise dimension at $x$. -/
theorem upperPointwiseDim_eq_of_equiv_metric {X : Type*} [MeasurableSpace X]
    (m₁ m₂ : PseudoMetricSpace X) (μ : Measure X) (x : X) {C : ℝ} (hC : 0 < C)
    (hlo : ∀ y : X, C⁻¹ * @dist X m₁.toDist y x ≤ @dist X m₂.toDist y x)
    (hhi : ∀ y : X, @dist X m₂.toDist y x ≤ C * @dist X m₁.toDist y x) :
    @upperPointwiseDim X m₂ _ μ x = @upperPointwiseDim X m₁ _ μ x :=
  le_antisymm
    (limsup_dimRatio_le_of_scale (inv_pos.mpr hC) <| Eventually.of_forall fun _ ↦
      measure_mono fun y hy ↦ lt_of_le_mul_lt hC (hhi y) hy)
    (limsup_dimRatio_le_of_scale_right hC <| Eventually.of_forall fun _ ↦
      measure_mono fun y (hy : @dist X m₂.toDist y x < _) ↦ by
        have := mul_lt_mul_of_pos_left ((hlo y).trans_lt hy) hC
        rwa [mul_inv_cancel_left₀ hC.ne'] at this)

end EquivMetric

/-! ### Concrete Witnesses: Zero, Dirac, and Lebesgue Measures -/

section Witnesses

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The zero measure has lower pointwise dimension `⊤` everywhere. -/
@[simp, grind =]
theorem lowerPointwiseDim_zero (x : X) : lowerPointwiseDim (0 : Measure X) x = ⊤ := by
  simp [lowerPointwiseDim_def]

/-- The zero measure has upper pointwise dimension `⊤` everywhere. -/
@[simp, grind =]
theorem upperPointwiseDim_zero (x : X) : upperPointwiseDim (0 : Measure X) x = ⊤ := by
  simp [upperPointwiseDim_def]

/-- A Dirac mass $\delta_x$ has upper pointwise dimension `0` at its atom $x$. -/
@[simp, grind =]
theorem upperPointwiseDim_dirac_self (x : X) :
    upperPointwiseDim (Measure.dirac x) x = 0 := by
  rw [upperPointwiseDim_def, limsup_congr (eventually_mem_nhdsWithin.mono fun _ (hr : 0 < _) ↦ by
    change dimRatio (Measure.dirac x (Metric.ball x _)) _ = 0
    rw [Measure.dirac_apply_of_mem (Metric.mem_ball_self hr), dimRatio_one]), limsup_const]

/-- A Dirac mass $\delta_x$ has lower pointwise dimension `0` at its atom $x$. -/
@[simp, grind =]
theorem lowerPointwiseDim_dirac_self (x : X) :
    lowerPointwiseDim (Measure.dirac x) x = 0 :=
  le_antisymm ((lowerPointwiseDim_le_upperPointwiseDim _ _).trans_eq
    (upperPointwiseDim_dirac_self x)) zero_le

/-- A Dirac mass $\delta_y$ has lower pointwise dimension `⊤` at any $x$ with $d(y, x) > 0$. -/
theorem lowerPointwiseDim_dirac_of_dist_pos [OpensMeasurableSpace X] {x y : X}
    (h : 0 < dist y x) : lowerPointwiseDim (Measure.dirac y) x = ⊤ := by
  rw [lowerPointwiseDim_def, liminf_congr (eventually_of_mem (Ioo_mem_nhdsGT h) fun r hr ↦ by
    have hnot : y ∉ Metric.ball x r := by rw [Metric.mem_ball]; exact not_lt_of_ge hr.2.le
    rw [pointwiseDimRatio_of_measure_eq_zero]
    rw [Measure.dirac_apply' y Metric.isOpen_ball.measurableSet, indicator_of_notMem hnot]),
    liminf_const]

/-- A Dirac mass $\delta_y$ has upper pointwise dimension `⊤` at any $x$ with $d(y, x) > 0$. -/
theorem upperPointwiseDim_dirac_of_dist_pos [OpensMeasurableSpace X] {x y : X}
    (h : 0 < dist y x) : upperPointwiseDim (Measure.dirac y) x = ⊤ :=
  top_unique ((lowerPointwiseDim_dirac_of_dist_pos h).symm.trans_le
    (lowerPointwiseDim_le_upperPointwiseDim _ _))

end Witnesses

section MetricAndVolumeWitnesses

/-- In a metric space, $\delta_y$ has lower pointwise dimension `⊤` at any $x \ne y$. -/
theorem lowerPointwiseDim_dirac_of_ne {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x y : X} (h : x ≠ y) :
    lowerPointwiseDim (Measure.dirac y) x = ⊤ :=
  lowerPointwiseDim_dirac_of_dist_pos (dist_pos.mpr h.symm)

/-- In a metric space, $\delta_y$ has upper pointwise dimension `⊤` at any $x \ne y$. -/
theorem upperPointwiseDim_dirac_of_ne {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {x y : X} (h : x ≠ y) :
    upperPointwiseDim (Measure.dirac y) x = ⊤ :=
  upperPointwiseDim_dirac_of_dist_pos (dist_pos.mpr h.symm)

private lemma volume_ball_bounds (x : ℝ) :
    (1 : ℝ≥0∞) ≤ lowerPointwiseDim (volume : Measure ℝ) x ∧
      upperPointwiseDim (volume : Measure ℝ) x ≤ 1 :=
  ⟨by rw [← ENNReal.ofReal_one]
      exact ofReal_le_lowerPointwiseDim_of_eventually_le_mul_rpow (C := 2) <|
        eventually_mem_nhdsWithin.mono fun _ (_ : 0 < _) ↦ by simp [Real.volume_ball],
   by rw [← ENNReal.ofReal_one]
      exact upperPointwiseDim_le_ofReal_of_eventually_mul_rpow_le (c := 2)
        (by norm_num) zero_le_one <|
        eventually_mem_nhdsWithin.mono fun _ (_ : 0 < _) ↦ by simp [Real.volume_ball]⟩

/-- One-dimensional Lebesgue measure on $\mathbb{R}$ has lower pointwise dimension `1` everywhere
(nontrivial positive witness on a `[Nontrivial]` carrier). -/
theorem lowerPointwiseDim_volume (x : ℝ) : lowerPointwiseDim (volume : Measure ℝ) x = 1 :=
  le_antisymm ((lowerPointwiseDim_le_upperPointwiseDim _ _).trans (volume_ball_bounds x).2)
    (volume_ball_bounds x).1

/-- One-dimensional Lebesgue measure on $\mathbb{R}$ has upper pointwise dimension `1`
everywhere. -/
theorem upperPointwiseDim_volume (x : ℝ) : upperPointwiseDim (volume : Measure ℝ) x = 1 :=
  le_antisymm (volume_ball_bounds x).2
    ((volume_ball_bounds x).1.trans (lowerPointwiseDim_le_upperPointwiseDim _ _))

end MetricAndVolumeWitnesses

end MeasureTheory
