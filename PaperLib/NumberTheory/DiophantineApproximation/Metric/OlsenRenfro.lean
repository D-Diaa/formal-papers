module

public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleWith
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Olsen–Renfro Exact Gauge Hausdorff Dimension Criterion for Liouville Numbers

Formalization under standard Lean axioms of **Olsen–Renfro's Exact Gauge Hausdorff Dimension
Criterion** for $\{x \in \mathbb{R} : \mathrm{Liouville}(x)\}$ (Olsen–Renfro 2006):

- **Open-cover generalized Hausdorff measure** (`MeasureTheory.openCoverGaugeHausdorff`),
  equivalence `MeasureTheory.openCoverGaugeHausdorff_eq_gaugeHausdorffMeasure`, and
  `MeasureTheory.le_openCoverGaugeHausdorff_of_finset`.
- **Olsen–Renfro index function** (`MeasureTheory.olsenGamma`):
  $\Gamma_h(r) := \inf_{0 < s \le r} r\,h(s)/s$, antitone ratio
  `MeasureTheory.olsenGamma_div_antitone`, monotonicity `MeasureTheory.olsenGamma_monoOn`, and
  `IsDimensionFunction.tendsto_olsenGamma_zero`.
- **Olsen–Renfro dichotomy**:
  `MeasureTheory.gaugeHausdorffMeasure_liouville_eq_zero_of_limsup_div_rpow_eq_zero`,
  `MeasureTheory.not_sigmaFinite_gaugeHausdorffMeasure_liouville_of_limsup_div_rpow_pos`, and
  `MeasureTheory.gaugeHausdorffMeasure_liouville_eq_top_of_limsup_div_rpow_pos`.
- **Concrete witnesses**: `MeasureTheory.gaugeHausdorffMeasure_rpow_liouville_eq_zero`,
  `MeasureTheory.hausdorffMeasure_liouville_eq_zero`, `MeasureTheory.logInvGauge`
  (`MeasureTheory.isDimensionFunction_log_inv_witness`,
  `MeasureTheory.not_sigmaFinite_gaugeHausdorffMeasure_log_inv_liouville`,
  `MeasureTheory.gaugeHausdorffMeasure_log_inv_liouville_eq_top`), `olsenGamma_sq_eq_zero`, and
  `olsenGamma_rpow_eq_of_le_one`.
-/

@[expose] public section

open Filter Metric Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Open-Cover Generalized Hausdorff Measure -/

section OpenCoverHausdorff

/-- The open-cover generalized Hausdorff outer measure $\mathcal{H}_{\mathrm{open}}^h(E)$
computed from countable covers by open sets of diameter at most $\delta$ as $\delta \to 0^+$. -/
noncomputable def openCoverGaugeHausdorff {X : Type*} [EMetricSpace X]
    (h : ℝ → ℝ) (E : Set X) : ℝ≥0∞ :=
  ⨆ (δ : ℝ) (_ : 0 < δ),
    ⨅ (U : ℕ → Set X) (_ : ∀ n, IsOpen (U n)) (_ : E ⊆ ⋃ n, U n)
      (_ : ∀ n, Metric.ediam (U n) ≤ ENNReal.ofReal δ),
      ∑' n, ⨆ _ : (U n).Nonempty, gaugeWeight h (Metric.ediam (U n))

/-- Definitional unfolding of `MeasureTheory.openCoverGaugeHausdorff`. -/
theorem openCoverGaugeHausdorff_def {X : Type*} [EMetricSpace X]
    (h : ℝ → ℝ) (E : Set X) :
    openCoverGaugeHausdorff h E =
      ⨆ (δ : ℝ) (_ : 0 < δ),
        ⨅ (U : ℕ → Set X) (_ : ∀ n, IsOpen (U n)) (_ : E ⊆ ⋃ n, U n)
          (_ : ∀ n, Metric.ediam (U n) ≤ ENNReal.ofReal δ),
          ∑' n, ⨆ _ : (U n).Nonempty, gaugeWeight h (Metric.ediam (U n)) := rfl

/-- The open-cover generalized Hausdorff measure of the empty set is `0`. -/
@[simp]
theorem openCoverGaugeHausdorff_empty {X : Type*} [EMetricSpace X] (h : ℝ → ℝ) :
    openCoverGaugeHausdorff h (∅ : Set X) = 0 := by
  rw [openCoverGaugeHausdorff_def, ← nonpos_iff_eq_zero]
  exact iSup₂_le fun δ _ ↦ iInf₂_le_of_le (fun _ ↦ (∅ : Set X)) (fun _ ↦ isOpen_empty)
    (iInf_le_of_le (empty_subset _) <| iInf_le_of_le (fun _ ↦ by simp) (by simp))

/-- Monotonicity of `MeasureTheory.openCoverGaugeHausdorff` under set inclusion. -/
theorem openCoverGaugeHausdorff_mono {X : Type*} [EMetricSpace X] {h : ℝ → ℝ}
    {E F : Set X} (hEF : E ⊆ F) :
    openCoverGaugeHausdorff h E ≤ openCoverGaugeHausdorff h F :=
  iSup₂_mono fun _ _ ↦ iInf₂_mono fun _ _ ↦ iInf_mono' fun hFU ↦ ⟨hEF.trans hFU, le_rfl⟩

/-- `MeasureTheory.gaugeHausdorffMeasure` is bounded above by
`MeasureTheory.openCoverGaugeHausdorff`, since every open cover is a valid cover. -/
theorem gaugeHausdorffMeasure_le_openCoverGaugeHausdorff {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (h : ℝ → ℝ) (E : Set X) :
    gaugeHausdorffMeasure h E ≤ openCoverGaugeHausdorff h E := by
  rw [gaugeHausdorffMeasure_apply, openCoverGaugeHausdorff_def]
  refine iSup₂_le fun r hr ↦ ?_
  rcases ENNReal.lt_iff_exists_real_btwn.mp hr with ⟨δ, -, hδ_pos, hδ_lt⟩
  refine le_trans ?_ (le_iSup₂ δ (ENNReal.ofReal_pos.mp hδ_pos))
  refine le_iInf₂ fun U _ ↦ le_iInf₂ fun hEU hU_diam ↦ ?_
  exact iInf₂_le_of_le U hEU <| iInf_le_of_le (fun n ↦ (hU_diam n).trans hδ_lt.le) le_rfl

private lemma exists_thickening_radius_gaugeWeight {X : Type*} [EMetricSpace X]
    {h : ℝ → ℝ} (hh : IsDimensionFunction h) {δ : ℝ} (hδ : 0 < δ)
    {s : Set X} (hs : Metric.ediam s ≤ ENNReal.ofReal (δ / 2)) {ε₀ : ℝ≥0} (hε₀ : 0 < ε₀) :
    ∃ η : ℝ≥0, 0 < η ∧ 2 * (η : ℝ) ≤ δ / 2 ∧
      gaugeWeight h (Metric.ediam s + 2 * (η : ℝ≥0∞)) ≤
        gaugeWeight h (Metric.ediam s) + (ε₀ : ℝ≥0∞) := by
  have hd_top : Metric.ediam s ≠ ⊤ := (hs.trans_lt ENNReal.ofReal_lt_top).ne
  have hu_ex : ∃ u : ℝ, 0 < u ∧ u ≤ δ / 2 ∧
      gaugeWeight h (Metric.ediam s + ENNReal.ofReal u) ≤
        gaugeWeight h (Metric.ediam s) + (ε₀ : ℝ≥0∞) := by
    by_cases hd0 : Metric.ediam s = 0
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (hh.tendsto_zero.eventually (gt_mem_nhds (NNReal.coe_pos.mpr hε₀)))
      let u := min (δ / 2) (ρ / 2); have hu0 : 0 < u := lt_min (half_pos hδ) (half_pos hρ_pos)
      refine ⟨u, hu0, min_le_left _ _, ?_⟩
      rw [hd0, zero_add, gaugeWeight_ofReal_pos h hu0, gaugeWeight_zero, zero_add]
      exact (ENNReal.ofReal_le_ofReal (hρ_sub ⟨hu0, (min_le_right _ _).trans_lt
        (half_lt_self hρ_pos)⟩).le).trans_eq ENNReal.ofReal_coe_nnreal
    · let d₀ := (Metric.ediam s).toReal; have hd₀_pos : 0 < d₀ := ENNReal.toReal_pos hd0 hd_top
      have hadd : Filter.Tendsto (fun u : ℝ ↦ d₀ + u) (𝓝[>] 0) (𝓝 d₀) := by
        simpa using ((continuous_const_add d₀).tendsto 0).mono_left nhdsWithin_le_nhds
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
        (((hh.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hd₀_pos)).tendsto.comp hadd).eventually
          (gt_mem_nhds (lt_add_of_pos_right (h d₀) (NNReal.coe_pos.mpr hε₀))))
      let u := min (δ / 2) (ρ / 2); have hu0 : 0 < u := lt_min (half_pos hδ) (half_pos hρ_pos)
      refine ⟨u, hu0, min_le_left _ _, ?_⟩
      rw [← ENNReal.ofReal_toReal hd_top, ← ENNReal.ofReal_add hd₀_pos.le hu0.le,
        gaugeWeight_ofReal_pos h (add_pos hd₀_pos hu0), gaugeWeight_ofReal_pos h hd₀_pos]
      exact (ENNReal.ofReal_le_ofReal (hρ_sub ⟨hu0, (min_le_right _ _).trans_lt
        (half_lt_self hρ_pos)⟩).le).trans
        (ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_coe_nnreal]))
  obtain ⟨u, hu0, hu_le, hu_wt⟩ := hu_ex
  let η : ℝ≥0 := ⟨u / 2, (half_pos hu0).le⟩
  have h2η : 2 * (η : ℝ) = u := by change 2 * (u / 2) = u; ring
  exact ⟨η, half_pos hu0, h2η.symm ▸ hu_le, (by
    rw [← h2η, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal] :
    (2 * (η : ℝ≥0∞)) = ENNReal.ofReal u) ▸ hu_wt⟩

/-- For every dimension function $h$, `MeasureTheory.openCoverGaugeHausdorff` is bounded above
by `MeasureTheory.gaugeHausdorffMeasure` via small open thickenings of arbitrary covers. -/
theorem openCoverGaugeHausdorff_le_gaugeHausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {h : ℝ → ℝ} (hh : IsDimensionFunction h) (E : Set X) :
    openCoverGaugeHausdorff h E ≤ gaugeHausdorffMeasure h E := by
  rw [openCoverGaugeHausdorff_def, gaugeHausdorffMeasure_apply]
  refine iSup₂_le fun δ hδ ↦ le_trans ?_
    (le_iSup₂ (ENNReal.ofReal (δ / 2)) (ENNReal.ofReal_pos.mpr (half_pos hδ)))
  refine le_iInf₂ fun t hEt ↦ le_iInf fun htdiam ↦ ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨ε', hε'0, hε'⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  choose η hη_pos hη_le hη_wt using fun n ↦
    exists_thickening_radius_gaugeWeight hh hδ (htdiam n) (hε'0 n)
  let U : ℕ → Set X := fun n ↦ Metric.thickening (η n : ℝ) (t n)
  have hU_diam : ∀ n, Metric.ediam (U n) ≤ ENNReal.ofReal δ := fun n ↦ by
    have h2 : (2 * (η n : ℝ≥0∞)) ≤ ENNReal.ofReal (δ / 2) := by
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (hη_le n)
    exact (Metric.ediam_thickening_le (η n)).trans ((add_le_add (htdiam n) h2).trans_eq (by
      rw [← ENNReal.ofReal_add (half_pos hδ).le (half_pos hδ).le, add_halves]))
  refine (iInf₂_le U (fun _ ↦ Metric.isOpen_thickening)).trans ((iInf₂_le
    (hEt.trans (iUnion_mono fun n ↦ Metric.self_subset_thickening
      (NNReal.coe_pos.2 (hη_pos n)) _)) hU_diam).trans ?_)
  exact (tsum_le_tsum fun n ↦ iSup_le fun hUn ↦ by
    rw [iSup_pos ((Metric.thickening_nonempty_iff_of_pos (NNReal.coe_pos.2 (hη_pos n))).1 hUn)]
    exact ((gaugeWeight_mono hh.monotoneOn) (Metric.ediam_thickening_le (η n))).trans
      (hη_wt n)).trans (tsum_add.trans_le (add_le_add le_rfl hε'.le))

/-- **Equivalence of open-cover and arbitrary-cover gauge Hausdorff measures**. -/
theorem openCoverGaugeHausdorff_eq_gaugeHausdorffMeasure {X : Type*} [EMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {h : ℝ → ℝ} (hh : IsDimensionFunction h) (E : Set X) :
    openCoverGaugeHausdorff h E = gaugeHausdorffMeasure h E :=
  le_antisymm (openCoverGaugeHausdorff_le_gaugeHausdorffMeasure hh E)
    (gaugeHausdorffMeasure_le_openCoverGaugeHausdorff h E)

/-- **Compact finite-open-cover lower bound**. -/
theorem le_openCoverGaugeHausdorff_of_finset {X : Type*} [EMetricSpace X]
    {h : ℝ → ℝ} {K : Set X} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) {c : ℝ≥0∞}
    (hcov : ∀ (F : Finset ℕ) (U : ℕ → Set X), (∀ n ∈ F, IsOpen (U n)) →
      (∀ n ∈ F, (U n).Nonempty) → K ⊆ ⋃ n ∈ F, U n →
      (∀ n ∈ F, Metric.ediam (U n) ≤ ENNReal.ofReal δ) →
      c ≤ ∑ n ∈ F, gaugeWeight h (Metric.ediam (U n))) :
    c ≤ openCoverGaugeHausdorff h K := by
  classical
  rw [openCoverGaugeHausdorff_def]
  refine le_trans ?_ (le_iSup₂ δ hδ)
  refine le_iInf₂ fun U hU_open ↦ le_iInf₂ fun hKU hU_diam ↦ ?_
  obtain ⟨F₀, hKF₀⟩ := hK.elim_finite_subcover U hU_open hKU
  let F : Finset ℕ := F₀.filter (fun n ↦ (U n).Nonempty)
  have hF_ne : ∀ n ∈ F, (U n).Nonempty := fun n hn ↦ (Finset.mem_filter.mp hn).2
  exact (hcov F U (fun n _ ↦ hU_open n) hF_ne (fun x hx ↦ by
    obtain ⟨n, hnF₀, hxn⟩ := mem_iUnion₂.mp (hKF₀ hx)
    exact mem_iUnion₂.mpr ⟨n, Finset.mem_filter.mpr ⟨hnF₀, x, hxn⟩, hxn⟩)
    (fun n _ ↦ hU_diam n)).trans
    ((Finset.sum_congr rfl fun n hn ↦ by rw [iSup_pos (hF_ne n hn)]).trans_le (sum_le_tsum F))

end OpenCoverHausdorff

/-! ### Olsen–Renfro Auxiliary Index Function $\Gamma_h$ -/

section OlsenGamma

/-- The Olsen–Renfro index function $\Gamma_h(r) := \inf_{0 < s \le r} r\,h(s)/s$ for $r > 0$
(and $0$ for $r \le 0$). -/
noncomputable def olsenGamma (h : ℝ → ℝ) (r : ℝ) : ℝ :=
  if 0 < r then sInf {y : ℝ | ∃ s ∈ Set.Ioc 0 r, y = r * (h s / s)} else 0

/-- Definitional unfolding of `MeasureTheory.olsenGamma`. -/
theorem olsenGamma_def (h : ℝ → ℝ) (r : ℝ) :
    olsenGamma h r =
      if 0 < r then sInf {y : ℝ | ∃ s ∈ Set.Ioc 0 r, y = r * (h s / s)} else 0 := rfl

/-- Evaluation of `MeasureTheory.olsenGamma` at nonpositive radii. -/
@[simp]
theorem olsenGamma_of_nonpos (h : ℝ → ℝ) {r : ℝ} (hr : r ≤ 0) : olsenGamma h r = 0 := by
  simp [olsenGamma_def, not_lt.mpr hr]

private lemma bddBelow_olsenGamma_set {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 < s → 0 ≤ h s)
    {r : ℝ} (hr : 0 < r) : BddBelow {y : ℝ | ∃ s ∈ Set.Ioc 0 r, y = r * (h s / s)} :=
  ⟨0, by rintro _ ⟨s, hs, rfl⟩; exact mul_nonneg hr.le (div_nonneg (hh s hs.1) hs.1.le)⟩

/-- Nonnegativity of `MeasureTheory.olsenGamma` for nonnegative gauges on $(0, \infty)$. -/
theorem olsenGamma_nonneg {h : ℝ → ℝ} (hh : ∀ s : ℝ, 0 < s → 0 ≤ h s) (r : ℝ) :
    0 ≤ olsenGamma h r := by
  by_cases hr : 0 < r
  · simp only [olsenGamma_def, hr, ↓reduceIte]
    exact le_csInf ⟨h r, r, ⟨hr, le_rfl⟩, by field_simp [hr.ne']⟩
      (by rintro _ ⟨s, hs, rfl⟩; exact mul_nonneg hr.le (div_nonneg (hh s hs.1) hs.1.le))
  · rw [olsenGamma_of_nonpos h (not_lt.mp hr)]

/-- Upper bound $\Gamma_h(r) \le r\,h(s)/s$ for all $0 < s \le r$. -/
theorem olsenGamma_le_apply {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 < t → 0 ≤ h t) {s r : ℝ}
    (hs : 0 < s) (hsr : s ≤ r) : olsenGamma h r ≤ r * (h s / s) := by
  have hr : 0 < r := hs.trans_le hsr
  simp only [olsenGamma_def, hr, ↓reduceIte]
  exact csInf_le (bddBelow_olsenGamma_set hh hr) ⟨s, ⟨hs, hsr⟩, rfl⟩

/-- Upper bound $\Gamma_h(r) \le h(r)$ for all $r > 0$. -/
theorem olsenGamma_le {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 < t → 0 ≤ h t) {r : ℝ} (hr : 0 < r) :
    olsenGamma h r ≤ h r :=
  (olsenGamma_le_apply hh hr le_rfl).trans_eq (mul_div_cancel₀ _ hr.ne')

/-- Antitone ratio property: $r \mapsto \Gamma_h(r)/r$ is antitone on $(0, \infty)$. -/
theorem olsenGamma_div_antitone {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 < t → 0 ≤ h t)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : olsenGamma h b / b ≤ olsenGamma h a / a := by
  have hb : 0 < b := ha.trans_le hab
  rw [le_div_iff₀ ha]; simp only [olsenGamma_def, ha, ↓reduceIte]
  refine le_csInf ⟨h a, a, ⟨ha, le_rfl⟩, by field_simp [ha.ne']⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  have hdiv : olsenGamma h b / b ≤ h s / s :=
    (div_le_iff₀ hb).mpr ((olsenGamma_le_apply hh hs.1 (hs.2.trans hab)).trans_eq (mul_comm _ _))
  exact (mul_le_mul_of_nonneg_right hdiv ha.le).trans_eq (mul_comm _ _)

/-- When $h$ is monotone and nonnegative on $(0, \infty)$, `MeasureTheory.olsenGamma h` is
monotone on $(0, \infty)$. -/
theorem olsenGamma_monoOn {h : ℝ → ℝ} (hh_nn : ∀ t : ℝ, 0 < t → 0 ≤ h t)
    (hh_mono : MonotoneOn h (Set.Ioi 0)) :
    MonotoneOn (olsenGamma h) (Set.Ioi 0) := by
  intro a ha b hb hab
  have ha_pos : 0 < a := ha; have hb_pos : 0 < b := hb
  conv_rhs => simp only [olsenGamma_def, hb_pos, ↓reduceIte]
  refine le_csInf ⟨h b, b, ⟨hb_pos, le_rfl⟩, by field_simp [hb_pos.ne']⟩ ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases le_total s a with hsa | has
  · exact (olsenGamma_le_apply hh_nn hs.1 hsa).trans
      (mul_le_mul_of_nonneg_right hab (div_nonneg (hh_nn s hs.1) hs.1.le))
  · exact ((olsenGamma_le hh_nn ha_pos).trans (hh_mono ha_pos hs.1 has)).trans
      ((mul_div_cancel₀ _ hs.1.ne').symm.trans_le
        (mul_le_mul_of_nonneg_right hs.2 (div_nonneg (hh_nn s hs.1) hs.1.le)))

/-- Witness extraction below `MeasureTheory.olsenGamma h r`. -/
theorem exists_Ioc_mul_div_lt_of_olsenGamma_lt {h : ℝ → ℝ} (hh : ∀ t : ℝ, 0 < t → 0 ≤ h t)
    {r : ℝ} (y : ℝ) (hr : 0 < r) (hy : olsenGamma h r < y) :
    ∃ s ∈ Set.Ioc 0 r, r * (h s / s) < y := by
  simp only [olsenGamma_def, hr, ↓reduceIte] at hy
  obtain ⟨_, ⟨s, hs, rfl⟩, hlt⟩ := (csInf_lt_iff (bddBelow_olsenGamma_set hh hr)
    ⟨h r, r, ⟨hr, le_rfl⟩, by field_simp [hr.ne']⟩).mp hy
  exact ⟨s, hs, hlt⟩

/-- For every dimension function $h$, $\Gamma_h(r) \to 0$ as $r \to 0^+$. -/
theorem IsDimensionFunction.tendsto_olsenGamma_zero {h : ℝ → ℝ} (hh : IsDimensionFunction h) :
    Filter.Tendsto (olsenGamma h) (𝓝[>] 0) (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh.tendsto_zero
    (Eventually.of_forall fun r ↦ olsenGamma_nonneg (fun s hs ↦ (hh.pos hs).le) r) ?_
  filter_upwards [self_mem_nhdsWithin] with r hr; exact olsenGamma_le (fun s hs ↦ (hh.pos hs).le) hr

end OlsenGamma
/-! ### Concrete Gauge Witnesses -/
section WitnessGauges

/-- Logarithmic gauge witness $r \mapsto (\log(4 / \min(r, 1)))^{-1}$. -/
noncomputable def logInvGauge (r : ℝ) : ℝ :=
  (Real.log (4 / min r 1))⁻¹

/-- Definitional unfolding of `MeasureTheory.logInvGauge`. -/
theorem logInvGauge_def (r : ℝ) : logInvGauge r = (Real.log (4 / min r 1))⁻¹ := rfl

/-- Evaluation of `MeasureTheory.logInvGauge` on $(0, 1]$. -/
theorem logInvGauge_eq_of_le_one {r : ℝ} (hr : r ≤ 1) :
    logInvGauge r = (Real.log (4 / r))⁻¹ := by
  simp [logInvGauge_def, min_eq_left hr]

/-- `MeasureTheory.logInvGauge` is a genuine dimension function. -/
theorem isDimensionFunction_log_inv_witness : IsDimensionFunction logInvGauge := by
  have hmin_pos : ∀ r ∈ Set.Ioi (0 : ℝ), 0 < min r 1 := fun _ hr ↦ lt_min hr zero_lt_one
  have hlog_pos : ∀ r : ℝ, 0 < r → 0 < Real.log (4 / min r 1) := fun r hr ↦
    Real.log_pos ((lt_div_iff₀ (hmin_pos r hr)).mpr (by linarith [min_le_right r 1]))
  refine ⟨?_, ?_, fun r hr ↦ inv_pos.mpr (hlog_pos r hr), ?_⟩
  · intro a ha b hb hab
    exact inv_anti₀ (hlog_pos b hb) (Real.log_le_log (div_pos (by norm_num) (hmin_pos b hb))
      (div_le_div_of_nonneg_left (by norm_num) (hmin_pos a ha) (min_le_min_right 1 hab)))
  · intro r hr
    refine ContinuousAt.continuousWithinAt ?_
    have hm_pos := hmin_pos r hr
    have h4 : ContinuousAt (fun x : ℝ ↦ 4 / min x 1) r :=
      continuousAt_const.div ((continuous_id.min continuous_const).continuousAt (x := r))
        hm_pos.ne'
    have hlog_c : ContinuousAt (Real.log ∘ fun x : ℝ ↦ 4 / min x 1) r :=
      ContinuousAt.comp (g := Real.log) (f := fun x : ℝ ↦ 4 / min x 1)
        (Real.continuousAt_log (div_pos (by norm_num) hm_pos).ne') h4
    exact hlog_c.inv₀ (hlog_pos r hr).ne'
  · have htend_div : Filter.Tendsto (fun r : ℝ ↦ 4 / r) (𝓝[>] 0) atTop := by
      simp_rw [div_eq_mul_inv]; exact tendsto_inv_nhdsGT_zero.const_mul_atTop (by norm_num)
    refine (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp htend_div)).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r hr
    exact (logInvGauge_eq_of_le_one hr.2.le).symm

/-- On $(0, 1]$, `MeasureTheory.olsenGamma logInvGauge` agrees identically with `logInvGauge`. -/
theorem olsenGamma_logInvGauge_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) :
    olsenGamma logInvGauge r = logInvGauge r := by
  have hh_nn : ∀ t : ℝ, 0 < t → 0 ≤ logInvGauge t :=
    fun t ht ↦ (isDimensionFunction_log_inv_witness.pos ht).le
  refine le_antisymm (olsenGamma_le hh_nn hr0) ?_
  simp only [olsenGamma_def, hr0, ↓reduceIte]
  refine le_csInf ⟨logInvGauge r, r, ⟨hr0, le_rfl⟩, by field_simp [hr0.ne']⟩ ?_
  rintro _ ⟨s, ⟨hs0, hsr⟩, rfl⟩
  rw [logInvGauge_eq_of_le_one hr1, logInvGauge_eq_of_le_one (hsr.trans hr1)]
  have hexp_lt : Real.exp 1 < 4 := by
    have hb := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 2) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb; linarith
  have hlog4r_gt : 1 < Real.log (4 / r) := (Real.log_exp 1) ▸ Real.log_lt_log (Real.exp_pos 1)
    (hexp_lt.trans_le ((le_div_iff₀ hr0).mpr (by linarith)))
  have hu_pos : 0 < r / s := div_pos hr0 hs0
  have hlog_u : Real.log (r / s) ≤ (r / s - 1) * Real.log (4 / r) :=
    (Real.log_le_sub_one_of_pos hu_pos).trans
      (le_mul_of_one_le_right (sub_nonneg.mpr ((one_le_div hs0).mpr hsr)) hlog4r_gt.le)
  have hlog_s : Real.log (4 / s) = Real.log (4 / r) + Real.log (r / s) := by
    rw [← Real.log_mul (div_pos (by norm_num) hr0).ne' hu_pos.ne']
    congr 1; field_simp [hr0.ne', hs0.ne']
  have hs_log : s * Real.log (4 / s) ≤ r * Real.log (4 / r) :=
    (mul_le_mul_of_nonneg_left (show Real.log (4 / s) ≤ (r / s) * Real.log (4 / r) by
      rw [hlog_s]; linarith) hs0.le).trans_eq (by field_simp [hs0.ne'])
  have hlog_s_pos : 0 < Real.log (4 / s) :=
    Real.log_pos ((lt_div_iff₀ hs0).mpr (by linarith [hsr.trans hr1]))
  calc
    (Real.log (4 / r))⁻¹ = r * (r * Real.log (4 / r))⁻¹ := by
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hr0.ne', one_mul]
    _ ≤ r * (s * Real.log (4 / s))⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ (mul_pos hs0 hlog_s_pos) hs_log) hr0.le
    _ = r * ((Real.log (4 / s))⁻¹ / s) := by rw [mul_inv]; ring

/-- For every $t > 0$, the Olsen–Renfro limsup ratio of `MeasureTheory.logInvGauge` is $\top$. -/
theorem limsup_olsenGamma_logInvGauge_div_rpow_eq_top {t : ℝ} (ht : 0 < t) :
    Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma logInvGauge r / r ^ t))
      (𝓝[>] 0) = ⊤ := by
  have htend_rpow : Filter.Tendsto (fun r : ℝ ↦ (t / 2) * 4 ^ (-(t / 2)) * r ^ (-(t / 2)))
      (𝓝[>] 0) atTop := by
    refine (((tendsto_rpow_atTop (half_pos ht)).comp tendsto_inv_nhdsGT_zero).congr'
      ?_).const_mul_atTop (mul_pos (half_pos ht) (Real.rpow_pos_of_pos (by norm_num) _))
    filter_upwards [self_mem_nhdsWithin] with r hr; simp [Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  have htend_ratio : Filter.Tendsto (fun r : ℝ ↦ olsenGamma logInvGauge r / r ^ t)
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_ htend_rpow
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with r ⟨hr0, hr1⟩
    rw [olsenGamma_logInvGauge_eq hr0 hr1.le, logInvGauge_eq_of_le_one hr1.le]
    have h4r_pos : 0 < 4 / r := div_pos (by norm_num) hr0
    have hlog_pos : 0 < Real.log (4 / r) := Real.log_pos ((lt_div_iff₀ hr0).mpr (by linarith))
    have hlog_le : (t / 2) * Real.log (4 / r) ≤ (4 / r) ^ (t / 2) := by
      rw [← Real.log_rpow h4r_pos]
      exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos h4r_pos _)).trans (by linarith)
    have hlog_bound : Real.log (4 / r) ≤ (2 / t) * 4 ^ (t / 2) * r ^ (-(t / 2)) := by
      have h1 := mul_le_mul_of_nonneg_left hlog_le (show (0 : ℝ) ≤ 2 / t by positivity)
      rw [← mul_assoc, show (2 / t) * (t / 2) = 1 by field_simp [ht.ne'], one_mul] at h1
      refine h1.trans_eq ?_
      rw [Real.div_rpow (by norm_num) hr0.le, Real.rpow_neg hr0.le]; ring
    have hinv : (t / 2) * 4 ^ (-(t / 2)) * r ^ (t / 2) ≤ (Real.log (4 / r))⁻¹ := by
      refine (inv_anti₀ hlog_pos hlog_bound).trans_eq' ?_
      rw [mul_inv, mul_inv, Real.rpow_neg hr0.le, inv_inv, inv_div, Real.rpow_neg (by norm_num)]
    have hpow_split : r ^ t = r ^ (t / 2) * r ^ (t / 2) := by rw [← Real.rpow_add hr0, add_halves]
    calc
      (t / 2) * 4 ^ (-(t / 2)) * r ^ (-(t / 2))
          = ((t / 2) * 4 ^ (-(t / 2)) * r ^ (t / 2)) / (r ^ (t / 2) * r ^ (t / 2)) := by
            rw [Real.rpow_neg hr0.le]; field_simp [(Real.rpow_pos_of_pos hr0 (t / 2)).ne']
      _ = ((t / 2) * 4 ^ (-(t / 2)) * r ^ (t / 2)) / r ^ t := by rw [← hpow_split]
      _ ≤ (Real.log (4 / r))⁻¹ / r ^ t :=
            div_le_div_of_nonneg_right hinv (Real.rpow_pos_of_pos hr0 t).le
  exact (ENNReal.tendsto_ofReal_atTop.comp htend_ratio).limsup_eq

/-- Negative sharpness witness: for $s \mapsto s^2$, $\Gamma_{s \mapsto s^2}(r) = 0$. -/
theorem olsenGamma_sq_eq_zero (r : ℝ) : olsenGamma (fun s : ℝ ↦ s ^ (2 : ℝ)) r = 0 := by
  have hh_nn : ∀ t : ℝ, 0 < t → 0 ≤ t ^ (2 : ℝ) := fun t ht ↦ Real.rpow_nonneg ht.le _
  refine le_antisymm ?_ (olsenGamma_nonneg hh_nn r)
  by_cases hr : 0 < r
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rw [zero_add]; let s := min r (ε / (2 * r))
    have hs_pos : 0 < s := lt_min hr (div_pos hε (by positivity))
    calc
      olsenGamma (fun t : ℝ ↦ t ^ (2 : ℝ)) r ≤ r * (s ^ (2 : ℝ) / s) :=
        olsenGamma_le_apply hh_nn hs_pos (min_le_left _ _)
      _ = r * s := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; field_simp [hs_pos.ne']
      _ ≤ r * (ε / (2 * r)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hr.le
      _ = ε / 2 := by field_simp [hr.ne']
      _ ≤ ε := half_le_self hε.le
  · rw [olsenGamma_of_nonpos _ (not_lt.mp hr)]

/-- On $(0, \infty)$, `olsenGamma (fun x ↦ x ^ s)` equals `r ↦ r ^ s` for $s \le 1$. -/
theorem olsenGamma_rpow_eq_of_le_one {s : ℝ} (hs1 : s ≤ 1) {r : ℝ} (hr : 0 < r) :
    olsenGamma (fun x : ℝ ↦ x ^ s) r = r ^ s := by
  have hh_nn : ∀ t : ℝ, 0 < t → 0 ≤ t ^ s := fun t ht ↦ Real.rpow_nonneg ht.le s
  refine le_antisymm (olsenGamma_le hh_nn hr) ?_
  simp only [olsenGamma_def, hr, ↓reduceIte]
  refine le_csInf ⟨r ^ s, r, ⟨hr, le_rfl⟩, by field_simp [hr.ne']⟩ ?_
  rintro _ ⟨u, ⟨hu0, hur⟩, rfl⟩
  calc
    r ^ s = r * r ^ (s - 1) := by rw [Real.rpow_sub hr, Real.rpow_one]; field_simp [hr.ne']
    _ ≤ r * u ^ (s - 1) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu0 hur (sub_nonpos.mpr hs1)) hr.le
    _ = r * (u ^ s / u) := by rw [Real.rpow_sub hu0, Real.rpow_one]

end WitnessGauges
/-! ### Olsen–Renfro Criterion for Liouville Numbers -/
section OlsenRenfroNullity

private lemma exists_interval_cover_of_rpow_lt {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    {t r : ℝ} (hr : 0 < r) (hols : olsenGamma h r < r ^ t) :
    ∃ (s : ℝ) (K : ℕ), 0 < s ∧ s ≤ r ∧ 0 < K ∧
      (∀ c : ℝ, Metric.ball c r ⊆
        ⋃ k : Fin K, Set.Icc (c - r + (k : ℝ) * s) (c - r + ((k : ℝ) + 1) * s)) ∧
      (K : ℝ) * h s ≤ 4 * r ^ t := by
  have hh_nn : ∀ u : ℝ, 0 < u → 0 ≤ h u := fun u hu ↦ (hh.pos hu).le
  obtain ⟨s, ⟨hs0, hsr⟩, hslt⟩ := exists_Ioc_mul_div_lt_of_olsenGamma_lt hh_nn (r ^ t) hr hols
  let K : ℕ := Nat.ceil (2 * (r / s))
  have hK_le : (K : ℝ) ≤ 4 * (r / s) := by
    have hq_ge1 : 1 ≤ r / s := (one_le_div hs0).mpr hsr
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * (r / s))]
  refine ⟨s, K, hs0, hsr, Nat.ceil_pos.mpr (by positivity), fun c x hx ↦ ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hpos_x : 0 < x - (c - r) := by linarith
    refine mem_iUnion.mpr ⟨⟨Nat.floor ((x - (c - r)) / s), Nat.floor_lt_ceil_of_lt_of_pos
      (by rw [← mul_div_assoc, div_lt_div_iff_of_pos_right hs0]; linarith) (by positivity)⟩,
      by linarith [(le_div_iff₀ hs0).mp (Nat.floor_le (div_nonneg hpos_x.le hs0.le))],
      by linarith [(div_lt_iff₀ hs0).mp (Nat.lt_floor_add_one ((x - (c - r)) / s))]⟩
  · exact (mul_le_mul_of_nonneg_right hK_le (hh.pos hs0).le).trans
      ((by ring : (4 * (r / s)) * h s = 4 * (r * (h s / s))) ▸
        mul_le_mul_of_nonneg_left hslt.le (by norm_num))

private lemma liouville_Icc_card_mul_le (N q : ℕ) (hq : 1 ≤ q) :
    (((((N + 1 : ℤ) * q + 1 - -((N + 1 : ℤ) * q)).toNat : ℕ) : ℝ)) ≤ (2 * (N : ℝ) + 3) * q := by
  have hnn : 0 ≤ (N + 1 : ℤ) * q + 1 - -((N + 1 : ℤ) * q) := by
    have : (0 : ℤ) ≤ (N + 1 : ℤ) * q := mul_nonneg (by positivity) (by positivity); linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [(by exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; ring :
      (((N + 1 : ℤ) * q + 1 - -((N + 1 : ℤ) * q)).toNat : ℤ) = 2 * ((N : ℤ) + 1) * q + 1) :
    (((((N + 1 : ℤ) * q + 1 - -((N + 1 : ℤ) * q)).toNat : ℕ) : ℝ)) = 2 * ((N : ℝ) + 1) * q + 1)]
  linarith

private lemma gaugeHausdorffMeasure_liouville_inter_Icc_eq_zero {h : ℝ → ℝ}
    (hh : IsDimensionFunction h) {t : ℝ} (ht_pos : 0 < t)
    (ht : Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma h r / r ^ t)) (𝓝[>] 0) = 0)
    (N : ℕ) :
    gaugeHausdorffMeasure h ({x : ℝ | Liouville x} ∩ Set.Icc (-(N : ℝ)) (N : ℝ)) = 0 := by
  classical
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (eventually_lt_of_limsup_lt (ht.symm ▸ zero_lt_one))
  let τ : ℝ := 3 / t; have hτ_pos : 0 < τ := div_pos (by norm_num) ht_pos
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp ((eventually_ge_atTop 2).and
    (((tendsto_rpow_neg_atTop hτ_pos).comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (lt_min zero_lt_one hr₀_pos))))
  have hq_cov : ∀ q : ℕ, M₀ ≤ q → ∃ (s : ℝ) (K : ℕ), 0 < s ∧ s ≤ (q : ℝ) ^ (-τ) ∧ 0 < K ∧
      (∀ c : ℝ, Metric.ball c ((q : ℝ) ^ (-τ)) ⊆ ⋃ k : Fin K,
        Set.Icc (c - (q : ℝ) ^ (-τ) + (k : ℝ) * s) (c - (q : ℝ) ^ (-τ) + ((k : ℝ) + 1) * s)) ∧
      (K : ℝ) * h s ≤ 4 * ((q : ℝ) ^ (-τ)) ^ t := fun q hq ↦ by
    have hq_2 := (hM₀ q hq).1
    have hrq_pos : 0 < (q : ℝ) ^ (-τ) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (by omega)) (-τ)
    have hlt_1 : ENNReal.ofReal (olsenGamma h ((q : ℝ) ^ (-τ)) / ((q : ℝ) ^ (-τ)) ^ t) < 1 :=
      hr₀_sub ⟨hrq_pos, (hM₀ q hq).2.trans_le (min_le_right _ _)⟩
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt_1
    exact exists_interval_cover_of_rpow_lt hh hrq_pos
      ((div_lt_one (Real.rpow_pos_of_pos hrq_pos t)).mp hlt_1)
  let s_fun : ℕ → ℝ := fun q ↦ if hq : M₀ ≤ q then (hq_cov q hq).choose else 1
  let K_fun : ℕ → ℕ := fun q ↦ if hq : M₀ ≤ q then (hq_cov q hq).choose_spec.choose else 1
  let ι : ℕ → Type := fun M ↦ Σ q : {q : ℕ // max M₀ M ≤ q},
    {a : ℤ // a ∈ Finset.Icc (-((N + 1 : ℤ) * q.1)) ((N + 1 : ℤ) * q.1)} × Fin (K_fun q.1)
  let rad : ℕ → ℝ≥0∞ := fun M ↦ ENNReal.ofReal (((max M₀ M : ℕ) : ℝ) ^ (-τ))
  let cover : ∀ M : ℕ, ι M → Set ℝ := fun M i ↦
    Set.Icc ((i.2.1.1 : ℝ) / i.1.1 - (i.1.1 : ℝ) ^ (-τ) + (i.2.2 : ℝ) * s_fun i.1.1)
      ((i.2.1.1 : ℝ) / i.1.1 - (i.1.1 : ℝ) ^ (-τ) + ((i.2.2 : ℝ) + 1) * s_fun i.1.1)
  have hmax_atTop : Filter.Tendsto (fun M : ℕ ↦ max M₀ M) atTop atTop :=
    Filter.tendsto_atTop_mono (le_max_right M₀) tendsto_id
  have hdiam : ∀ M : ℕ, ∀ i : ι M, Metric.ediam (cover M i) ≤ rad M :=
    fun M ⟨⟨q, hq_ge⟩, ⟨a, _⟩, k⟩ ↦ by
    have hq_M0 := (le_max_left M₀ M).trans hq_ge
    have hs_le : s_fun q ≤ (q : ℝ) ^ (-τ) := by
      simp only [s_fun, hq_M0, ↓reduceDIte]; exact (hq_cov q hq_M0).choose_spec.choose_spec.2.1
    have hm_pos : (0 : ℝ) < (max M₀ M : ℕ) := by
      have : 2 ≤ max M₀ M := le_trans (hM₀ M₀ le_rfl).1 (le_max_left M₀ M)
      exact_mod_cast (by omega : 0 < max M₀ M)
    rw [show cover M ⟨⟨q, hq_ge⟩, ⟨a, _⟩, k⟩ = Set.Icc _ _ from rfl, Real.ediam_Icc,
      show ((a : ℝ) / q - (q : ℝ) ^ (-τ) + ((k : ℝ) + 1) * s_fun q) -
        ((a : ℝ) / q - (q : ℝ) ^ (-τ) + (k : ℝ) * s_fun q) = s_fun q by ring]
    exact ENNReal.ofReal_le_ofReal (hs_le.trans (Real.rpow_le_rpow_of_nonpos hm_pos
      (by exact_mod_cast hq_ge) (neg_nonpos.mpr hτ_pos.le)))
  have hcov_set : ∀ M : ℕ, {x : ℝ | Liouville x} ∩ Set.Icc (-(N : ℝ)) (N : ℝ) ⊆
      ⋃ i : ι M, cover M i := fun M x ⟨hx_liouv, hx_Icc⟩ ↦ by
    obtain ⟨q, hq_ge, a, _, hxa⟩ := ((eventually_ge_atTop (max M₀ M)).and_frequently
      (hx_liouv.frequently_exists_num (Nat.ceil τ))).exists
    have hq_M0 := (le_max_left M₀ M).trans hq_ge; have hq_2 := (hM₀ q hq_M0).1
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have hxa_r : |x - (a : ℝ) / q| < (q : ℝ) ^ (-τ) := hxa.trans_le (by
      rw [one_div, ← Real.rpow_natCast, ← Real.rpow_neg hq_pos.le]
      exact Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ q)) (neg_le_neg (Nat.le_ceil τ)))
    have ha_abs : |a| ≤ (N + 1 : ℤ) * (q : ℤ) := by
      have ha_div : |(a : ℝ) / q| < (N : ℝ) + 1 := calc
        |(a : ℝ) / q| = |((a : ℝ) / q - x) + x| := by ring_nf
        _ ≤ |(a : ℝ) / q - x| + |x| := abs_add_le _ _
        _ = |x - (a : ℝ) / q| + |x| := by rw [abs_sub_comm]
        _ < (q : ℝ) ^ (-τ) + (N : ℝ) := add_lt_add_of_lt_of_le hxa_r (abs_le.mpr hx_Icc)
        _ < (N : ℝ) + 1 := by
              have hq_lt1 : (q : ℝ) ^ (-τ) < 1 :=
                by simpa using (hM₀ q hq_M0).2.trans_le (min_le_left _ _)
              linarith
      rw [abs_div, abs_of_pos hq_pos, div_lt_iff₀ hq_pos] at ha_div; exact_mod_cast ha_div.le
    obtain ⟨k, hk⟩ := mem_iUnion.mp ((hq_cov q hq_M0).choose_spec.choose_spec.2.2.2.1 ((a : ℝ) / q)
      (by rwa [Metric.mem_ball, Real.dist_eq]))
    refine mem_iUnion.mpr ⟨⟨⟨q, hq_ge⟩, ⟨a, Finset.mem_Icc.mpr (abs_le.mp ha_abs)⟩,
      Fin.cast (by simp [K_fun, hq_M0]) k⟩, ?_⟩
    simpa only [cover, s_fun, hq_M0, ↓reduceDIte, Fin.val_cast] using hk
  have hle_liminf := Measure.mkMetric_le_liminf_tsum
    ({x : ℝ | Liouville x} ∩ Set.Icc (-(N : ℝ)) (N : ℝ)) rad
    (ENNReal.ofReal_zero ▸ ENNReal.tendsto_ofReal
      (((tendsto_rpow_neg_atTop hτ_pos).comp tendsto_natCast_atTop_atTop).comp hmax_atTop))
    cover (Eventually.of_forall hdiam) (Eventually.of_forall hcov_set) (gaugeWeight h)
  rw [← gaugeHausdorffMeasure_def] at hle_liminf; rw [← nonpos_iff_eq_zero]
  let C : ℝ := 4 * (2 * (N : ℝ) + 3)
  have htsum_ne_top : (∑' q : ℕ, ENNReal.ofReal ((q : ℝ) ^ (-2 : ℝ))) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun q ↦ Real.rpow_nonneg (Nat.cast_nonneg q) _)
      (Real.summable_nat_rpow.mpr (by norm_num))]; exact ENNReal.ofReal_ne_top
  have htend_bound : Filter.Tendsto (fun M : ℕ ↦
      ENNReal.ofReal C * ∑' q : {q : ℕ // q ∉ Finset.range (max M₀ M)},
        ENNReal.ofReal ((q.1 : ℝ) ^ (-2 : ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using ENNReal.Tendsto.const_mul
      ((ENNReal.tendsto_tsum_compl_atTop_zero htsum_ne_top).comp
        ((Finset.range_mono.tendsto_atTop_atTop fun t ↦ ⟨t.sup id + 1, fun x hx ↦
          Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hx))⟩).comp
          hmax_atTop))
      (Or.inr ENNReal.ofReal_ne_top)
  refine hle_liminf.trans
    ((liminf_le_liminf (Eventually.of_forall fun M ↦ ?_)).trans_eq htend_bound.liminf_eq)
  rw [tsum_sigma']
  let e : {q : ℕ // max M₀ M ≤ q} ≃ {q : ℕ // q ∉ Finset.range (max M₀ M)} :=
    ⟨fun q ↦ ⟨q.1, by simpa [Finset.mem_range] using q.2⟩,
     fun q ↦ ⟨q.1, by simpa [Finset.mem_range] using q.2⟩, fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← e.tsum_eq (fun q ↦ ENNReal.ofReal ((q.1 : ℝ) ^ (-2 : ℝ))), ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun ⟨q, hq_ge⟩ ↦ ?_
  have hq_M0 := (le_max_left M₀ M).trans hq_ge; have hq_2 := (hM₀ q hq_M0).1
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hspec := (hq_cov q hq_M0).choose_spec.choose_spec
  have hs_pos : 0 < s_fun q := by simp only [s_fun, hq_M0, ↓reduceDIte]; exact hspec.1
  have hKh_le : (K_fun q : ℝ) * h (s_fun q) ≤ 4 * (q : ℝ) ^ (-3 : ℝ) := by
    rw [← (by rw [← Real.rpow_mul hq_pos.le]; congr 1; dsimp [τ]; field_simp [ht_pos.ne'] :
      ((q : ℝ) ^ (-τ)) ^ t = (q : ℝ) ^ (-3 : ℝ))]
    simpa only [s_fun, K_fun, hq_M0, ↓reduceDIte] using hspec.2.2.2.2
  have hdiam_eq : ∀ a k, Metric.ediam (cover M ⟨⟨q, hq_ge⟩, a, k⟩) = ENNReal.ofReal (s_fun q) :=
    fun _ _ ↦ by
    change Metric.ediam (Set.Icc _ _) = ENNReal.ofReal (s_fun q); rw [Real.ediam_Icc]; congr 1; ring
  simp_rw [hdiam_eq, gaugeWeight_ofReal_pos h hs_pos, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, Int.card_Icc,
    nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ C)]
  refine ENNReal.ofReal_le_ofReal ?_
  have hq3 : (q : ℝ) * (q : ℝ) ^ (-3 : ℝ) = (q : ℝ) ^ (-2 : ℝ) := by
    nth_rw 1 [← Real.rpow_one (q : ℝ)]; rw [← Real.rpow_add hq_pos]; norm_num
  calc
    (((Int.toNat ((N + 1 : ℤ) * q + 1 - -((N + 1 : ℤ) * q)) * K_fun q : ℕ) : ℝ)) * h (s_fun q)
        = ((((N + 1 : ℤ) * q + 1 - -((N + 1 : ℤ) * q)).toNat : ℕ) : ℝ) *
            ((K_fun q : ℝ) * h (s_fun q)) := by push_cast; ring
    _ ≤ ((2 * (N : ℝ) + 3) * q) * (4 * (q : ℝ) ^ (-3 : ℝ)) := mul_le_mul
          (liouville_Icc_card_mul_le N q (by omega)) hKh_le
          (mul_nonneg (Nat.cast_nonneg _) (hh.pos hs_pos).le) (by positivity)
    _ = C * (q : ℝ) ^ (-2 : ℝ) := by rw [← hq3]; dsimp [C]; ring

/-- **Olsen–Renfro Criterion Part 1 (Nullity Regime)**: if $h$ is a dimension function and
$\limsup_{r \to 0^+} \Gamma_h(r) / r^t = 0$ for some $t > 0$, then
$\mathcal{H}^h(\{x : \mathrm{Liouville}(x)\}) = 0$. -/
theorem gaugeHausdorffMeasure_liouville_eq_zero_of_limsup_div_rpow_eq_zero
    {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (ht : ∃ t : ℝ, 0 < t ∧
      Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma h r / r ^ t)) (𝓝[>] 0) = 0) :
    gaugeHausdorffMeasure h {x : ℝ | Liouville x} = 0 := by
  obtain ⟨t, ht_pos, ht_lim⟩ := ht
  exact measure_mono_null (fun x hx ↦ by
    obtain ⟨N, hN⟩ := exists_nat_ge |x|; exact mem_iUnion.mpr ⟨N, hx, abs_le.mp hN⟩)
    (measure_iUnion_null_iff.mpr fun N ↦
      gaugeHausdorffMeasure_liouville_inter_Icc_eq_zero hh ht_pos ht_lim N)

end OlsenRenfroNullity

/-! ### Olsen–Renfro Criterion Part 2: Non-$\sigma$-finiteness via Cantor Liouville Families -/

section OlsenRenfroNonSigmaFinite

private lemma exists_olsen_step_params {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (ht : ∀ t : ℝ, 0 < t →
      0 < Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma h r / r ^ t)) (𝓝[>] 0))
    (m q_min : ℕ) {prev_δ prev_mass : ℝ} (hδ_pos : 0 < prev_δ) (hmass_pos : 0 < prev_mass) :
    ∃ (q N : ℕ) (δ mass : ℝ),
      max 24 q_min ≤ q ∧ (24 : ℝ) ≤ (q : ℝ) * prev_δ ∧
      δ = (q : ℝ) ^ (-((m : ℝ) + 2)) ∧ 0 < δ ∧ δ < prev_δ ∧
      N = Nat.floor ((q : ℝ) * prev_δ / 6) ∧ 4 ≤ N ∧ (q : ℝ) * prev_δ < 12 * (N : ℝ) ∧
      mass = prev_mass / (N : ℝ) ∧ 0 < mass ∧ mass ≤ olsenGamma h δ := by
  have hh_nn : ∀ u : ℝ, 0 < u → 0 ≤ h u := fun u hu ↦ (hh.pos hu).le
  let q₀ := max 24 (max q_min (Nat.ceil (24 / prev_δ)))
  have hq₀_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr (by omega)
  let M : ℝ := 12 * prev_mass / prev_δ; let exp_t : ℝ := ((m : ℝ) + 2)⁻¹
  have hexp_pos : 0 < exp_t := inv_pos.mpr (by positivity)
  obtain ⟨c_enn, _, hc_lt⟩ := ENNReal.lt_iff_exists_real_btwn.mp
    (lt_min zero_lt_one (ht (exp_t / 2) (half_pos hexp_pos)))
  have hc_real : 0 < c_enn := ENNReal.ofReal_pos.mp hc_lt.1
  have h2M_pos : 0 < 2 ^ (m + 2) * M := by positivity
  obtain ⟨r, hr_lt, hr_mem⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault)
    (lt_of_lt_of_le hc_lt.2 (min_le_right _ _))).and_eventually (Ioo_mem_nhdsGT
      (lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hq₀_pos _)
        (Real.rpow_pos_of_pos (div_pos hc_real h2M_pos) _))))).exists
  have hr0 : 0 < r := hr_mem.1
  have hcr : c_enn < olsenGamma h r / r ^ (exp_t / 2) :=
    (ENNReal.ofReal_lt_ofReal_iff (div_pos ((olsenGamma_nonneg hh_nn r).lt_or_eq.elim id fun h0 ↦ by
      exfalso; rw [← h0, zero_div, ENNReal.ofReal_zero] at hr_lt; exact hr_lt.not_ge zero_le)
      (Real.rpow_pos_of_pos hr0 _))).mp hr_lt
  have hols_r : 2 ^ (m + 2) * M < olsenGamma h r / r ^ exp_t := by
    have hpow : r ^ (exp_t / 2) < c_enn / (2 ^ (m + 2) * M) :=
      (Real.rpow_lt_rpow hr0.le (hr_mem.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        (half_pos hexp_pos)).trans_eq (by
        rw [← Real.rpow_mul (div_pos hc_real h2M_pos).le,
          show (2 / exp_t) * (exp_t / 2) = 1 by field_simp [hexp_pos.ne'], Real.rpow_one])
    have hmul := (lt_div_iff₀ h2M_pos).mp hpow
    have hcr' : 2 ^ (m + 2) * M < c_enn * r ^ (-(exp_t / 2)) := by
      rw [Real.rpow_neg hr0.le, ← div_eq_mul_inv]
      exact (lt_div_iff₀ (Real.rpow_pos_of_pos hr0 (exp_t / 2))).mpr (by linarith)
    calc
      2 ^ (m + 2) * M < c_enn * r ^ (-(exp_t / 2)) := hcr'
      _ < (olsenGamma h r / r ^ (exp_t / 2)) * r ^ (-(exp_t / 2)) :=
            mul_lt_mul_of_pos_right hcr (Real.rpow_pos_of_pos hr0 _)
      _ = olsenGamma h r / r ^ exp_t := by
            rw [show r ^ exp_t = r ^ (exp_t / 2) * r ^ (exp_t / 2) by
              rw [← Real.rpow_add hr0, add_halves], Real.rpow_neg hr0.le]; ring
  let q : ℕ := Nat.ceil (r ^ (-exp_t))
  have hq₀_lt_rpow : (q₀ : ℝ) < r ^ (-exp_t) :=
    (by rw [← Real.rpow_mul hq₀_pos.le,
      show -((m : ℝ) + 2) * -exp_t = 1 by dsimp [exp_t]; field_simp, Real.rpow_one] :
      (q₀ : ℝ) = ((q₀ : ℝ) ^ (-((m : ℝ) + 2))) ^ (-exp_t)) ▸
      Real.rpow_lt_rpow_of_neg hr0
        (hr_mem.2.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        (neg_lt_zero.mpr hexp_pos)
  have hq_ge_q0 : q₀ ≤ q := by exact_mod_cast (hq₀_lt_rpow.trans_le (Nat.le_ceil _)).le
  have hq_24 : 24 ≤ q := (le_max_left 24 _).trans hq_ge_q0
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  let δ : ℝ := (q : ℝ) ^ (-((m : ℝ) + 2)); have hδ_gt0 : 0 < δ := Real.rpow_pos_of_pos hq_pos _
  have hm_inv : -exp_t * -((m : ℝ) + 2) = 1 := by dsimp [exp_t]; field_simp
  have hδ_le_r : δ ≤ r := (by rw [← Real.rpow_mul hr0.le, hm_inv, Real.rpow_one] :
    (r ^ (-exp_t)) ^ (-((m : ℝ) + 2)) = r) ▸
      Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hr0 _) (Nat.le_ceil _) (by linarith)
  have hq_le_2r : (q : ℝ) ≤ 2 * r ^ (-exp_t) := by
    have : (1 : ℝ) < r ^ (-exp_t) := lt_of_lt_of_le (by norm_num)
      ((by exact_mod_cast (le_max_left 24 _ : 24 ≤ q₀) : (24 : ℝ) ≤ q₀).trans hq₀_lt_rpow.le)
    linarith [Nat.ceil_lt_add_one (Real.rpow_nonneg hr0.le (-exp_t))]
  have hδ_ge_2r : (2 : ℝ) ^ (-((m : ℝ) + 2)) * r ≤ δ :=
    (by rw [Real.mul_rpow zero_le_two (Real.rpow_nonneg hr0.le _), ← Real.rpow_mul hr0.le, hm_inv,
      Real.rpow_one] : (2 * r ^ (-exp_t)) ^ (-((m : ℝ) + 2)) = (2 : ℝ) ^ (-((m : ℝ) + 2)) * r) ▸
      Real.rpow_le_rpow_of_nonpos hq_pos hq_le_2r (by linarith)
  have h24_le : (24 : ℝ) ≤ (q : ℝ) * prev_δ := (div_le_iff₀ hδ_pos).mp ((Nat.le_ceil _).trans
    (by exact_mod_cast (le_trans (le_max_right _ _) (le_max_right 24 _)).trans hq_ge_q0))
  have hδ_lt_prev : δ < prev_δ := by
    have h3 : (q : ℝ) ^ (-1 : ℝ) ≤ prev_δ := by
      rw [Real.rpow_neg_one, inv_eq_one_div]
      linarith [(div_le_div_iff₀ hq_pos (by norm_num : (0 : ℝ) < 24)).mpr
        (by linarith : 1 * 24 ≤ prev_δ * q)]
    exact ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q) : (1 : ℝ) ≤ q)
      (by linarith : -((m : ℝ) + 2) ≤ -2)).trans_lt
      (Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast (by omega : 1 < q) : (1 : ℝ) < q)
        (by norm_num : (-2 : ℝ) < -1))).trans_le h3
  let N : ℕ := Nat.floor ((q : ℝ) * prev_δ / 6)
  have hN_ge : 4 ≤ N := Nat.le_floor (by linarith); have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr
    (by omega)
  have hqδ_lt : (q : ℝ) * prev_δ < 12 * (N : ℝ) := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
    linarith [Nat.lt_floor_add_one ((q : ℝ) * prev_δ / 6)]
  let mass : ℝ := prev_mass / (N : ℝ)
  have hq_inv : (q : ℝ)⁻¹ = δ ^ exp_t := by
    dsimp [δ, exp_t]
    rw [← Real.rpow_mul hq_pos.le, neg_mul, mul_inv_cancel₀ (by positivity), Real.rpow_neg_one]
  have hmass_le_M : mass ≤ M * δ ^ exp_t := by
    have hN_inv : (N : ℝ)⁻¹ < 12 / ((q : ℝ) * prev_δ) := by
      rw [inv_eq_one_div, div_lt_div_iff₀ hN_pos (by positivity)]; linarith
    exact ((mul_le_mul_of_nonneg_left hN_inv.le hmass_pos.le).trans_eq'
      (div_eq_mul_inv _ _)).trans_eq (by dsimp [M]; rw [← hq_inv]; ring)
  have hols_δ : M * δ ^ exp_t ≤ olsenGamma h δ := by
    have h1 : (2 : ℝ) ^ (-((m : ℝ) + 2)) * olsenGamma h r ≤ olsenGamma h δ :=
      ((by field_simp [hr0.ne'] : (2 : ℝ) ^ (-((m : ℝ) + 2)) * olsenGamma h r =
        (olsenGamma h r / r) * ((2 : ℝ) ^ (-((m : ℝ) + 2)) * r)).trans_le
        (mul_le_mul_of_nonneg_left hδ_ge_2r (div_nonneg (olsenGamma_nonneg hh_nn r) hr0.le))).trans
        ((le_div_iff₀ hδ_gt0).mp (olsenGamma_div_antitone hh_nn hδ_gt0 hδ_le_r))
    have h2pow : (2 : ℝ) ^ (-((m : ℝ) + 2)) * (2 : ℝ) ^ (m + 2) = 1 := by
      rw [← Real.rpow_natCast 2 (m + 2), ← Real.rpow_add zero_lt_two]; simp
    exact ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hδ_gt0.le hδ_le_r hexp_pos.le)
      (by positivity)).trans_eq (by rw [← mul_assoc, ← mul_assoc, h2pow, one_mul])).trans
      ((mul_le_mul_of_nonneg_left ((lt_div_iff₀ (Real.rpow_pos_of_pos hr0 exp_t)).mp hols_r).le
        (by positivity)).trans h1)
  exact ⟨q, N, δ, mass, max_le hq_24 ((le_trans (le_max_left _ _)
    (le_max_right 24 _)).trans hq_ge_q0), h24_le, rfl, hδ_gt0, hδ_lt_prev, rfl, hN_ge, hqδ_lt,
    rfl, div_pos hmass_pos hN_pos, hmass_le_M.trans hols_δ⟩

private structure OlsenState (h : ℝ → ℝ) (m : ℕ) where
  (q N prev_q : ℕ) (δ mass prev_δ prev_mass : ℝ)
  (hq_24 : 24 ≤ q) (hq_gt : prev_q < q) (h24_prod : (24 : ℝ) ≤ (q : ℝ) * prev_δ)
  (hδ_eq : δ = (q : ℝ) ^ (-((m : ℝ) + 2))) (hδ_pos : 0 < δ) (hδ_lt : δ < prev_δ)
  (hN_eq : N = Nat.floor ((q : ℝ) * prev_δ / 6)) (hN_ge : 4 ≤ N)
  (hqδ_lt : (q : ℝ) * prev_δ < 12 * (N : ℝ)) (hmass_eq : mass = prev_mass / (N : ℝ))
  (hmass_pos : 0 < mass) (hmass_ols : mass ≤ olsenGamma h δ)

private noncomputable def buildOlsenSeq {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (ht : ∀ t : ℝ, 0 < t →
      0 < Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma h r / r ^ t)) (𝓝[>] 0)) :
    ∀ m : ℕ, OlsenState h m
  | 0 =>
    let hex := exists_olsen_step_params hh ht 0 24 zero_lt_one zero_lt_one
    let hp := hex.choose_spec.choose_spec.choose_spec.choose_spec
    ⟨hex.choose, hex.choose_spec.choose, 0, hex.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.choose, 1, 1, (le_max_left 24 24).trans hp.1,
      by have := (le_max_left 24 24).trans hp.1; omega, hp.2.1, hp.2.2.1, hp.2.2.2.1,
      hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2⟩
  | m + 1 =>
    let prev := buildOlsenSeq hh ht m
    let hex := exists_olsen_step_params hh ht (m + 1) (prev.q + 1) prev.hδ_pos prev.hmass_pos
    let hp := hex.choose_spec.choose_spec.choose_spec.choose_spec
    ⟨hex.choose, hex.choose_spec.choose, prev.q, hex.choose_spec.choose_spec.choose,
      hex.choose_spec.choose_spec.choose_spec.choose, prev.δ, prev.mass,
      (le_max_left 24 _).trans hp.1, Nat.lt_of_succ_le ((le_max_right 24 (prev.q + 1)).trans hp.1),
      hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1,
      hp.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2⟩

private structure OlsenTree (h : ℝ → ℝ) where
  (seq : ∀ m : ℕ, OlsenState h m) (h0_δ : (seq 0).prev_δ = 1) (h0_mass : (seq 0).prev_mass = 1)
  (hstep_δ : ∀ m, (seq (m + 1)).prev_δ = (seq m).δ)
  (hstep_q : ∀ m, (seq (m + 1)).prev_q = (seq m).q)
  (hstep_mass : ∀ m, (seq (m + 1)).prev_mass = (seq m).mass)

private noncomputable def buildOlsenTree {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (ht : ∀ t : ℝ, 0 < t →
      0 < Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma h r / r ^ t)) (𝓝[>] 0)) :
    OlsenTree h := ⟨buildOlsenSeq hh ht, rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl⟩

private lemma olsenState_delta_le_half_inv_q {h : ℝ → ℝ} {m : ℕ} (s : OlsenState h m) :
    s.δ ≤ 1 / (2 * (s.q : ℝ)) := by
  have hq_pos : (0 : ℝ) < s.q := Nat.cast_pos.mpr (by have := s.hq_24; omega)
  have hq1 : (1 : ℝ) ≤ s.q := by exact_mod_cast (by have := s.hq_24; omega : 1 ≤ s.q)
  have hq24 : (24 : ℝ) ≤ s.q := by exact_mod_cast s.hq_24
  have hδ_le_sq : s.δ ≤ ((s.q : ℝ) ^ 2)⁻¹ := by
    rw [s.hδ_eq]
    simpa [Real.rpow_neg hq_pos.le] using Real.rpow_le_rpow_of_exponent_le hq1
      (show -((m : ℝ) + 2) ≤ -((2 : ℕ) : ℝ) by push_cast; linarith)
  calc
    s.δ ≤ ((s.q : ℝ) ^ 2)⁻¹ := hδ_le_sq
    _ ≤ (2 * (s.q : ℝ))⁻¹ := inv_anti₀ (by positivity) (by nlinarith)
    _ = 1 / (2 * (s.q : ℝ)) := (one_div _).symm

private def TreeNode {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) : ℕ → Type
  | 0 => Unit | m + 1 => TreeNode seq m × Fin (seq m).N

private def nodeChild {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) {m : ℕ}
    (par : TreeNode seq m) (j : Fin (seq m).N) : TreeNode seq (m + 1) := (par, j)

private instance instFintypeTreeNode {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) :
    ∀ m : ℕ, Fintype (TreeNode seq m)
  | 0 => inferInstanceAs (Fintype Unit)
  | m + 1 => @instFintypeProd _ _ (instFintypeTreeNode seq m) _

private instance instDecidableEqTreeNode {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) :
    ∀ m : ℕ, DecidableEq (TreeNode seq m)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | m + 1 => @instDecidableEqProd _ _ (instDecidableEqTreeNode seq m) _

private lemma instNonemptyTreeNode {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) :
    ∀ m : ℕ, Nonempty (TreeNode seq m)
  | 0 => ⟨()⟩
  | m + 1 => ⟨⟨(instNonemptyTreeNode seq m).some, ⟨0, by have := (seq m).hN_ge; omega⟩⟩⟩

private lemma card_treeNode_succ {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) (m : ℕ) :
    Fintype.card (TreeNode seq (m + 1)) = Fintype.card (TreeNode seq m) * (seq m).N := by
  change Fintype.card (TreeNode seq m × Fin (seq m).N) = _
  rw [Fintype.card_prod, Fintype.card_fin]

private lemma branchMass_eq {h : ℝ → ℝ} (T : OlsenTree h) (m : ℕ) :
    ((Fintype.card (TreeNode T.seq (m + 1)) : ℝ))⁻¹ = (T.seq m).mass := by
  induction m with
  | zero =>
    rw [card_treeNode_succ]; change ((Fintype.card Unit * (T.seq 0).N : ℕ) : ℝ)⁻¹ = (T.seq 0).mass
    rw [Fintype.card_unique, one_mul, (T.seq 0).hmass_eq, T.h0_mass, one_div]
  | succ m ih =>
    rw [card_treeNode_succ, Nat.cast_mul, mul_inv, ih, (T.seq (m + 1)).hmass_eq, T.hstep_mass m,
      div_eq_mul_inv]

private noncomputable def childNumerator {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    (ω : ℕ → Bool) (m : ℕ) (a b : ℝ) (j : Fin (seq m).N) : ℤ :=
  Int.ceil (((seq m).q : ℝ) * (if ω m then b - (seq m).prev_δ / 3 else a)) + (j : ℤ)

private noncomputable def treeEndpoints {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    (ω : ℕ → Bool) : ∀ m : ℕ, TreeNode seq m → ℝ × ℝ
  | 0, () => (0, 1)
  | m + 1, (par, j) =>
    let ab := treeEndpoints seq ω m par
    let p := childNumerator seq ω m ab.1 ab.2 j
    ((p : ℝ) / (seq m).q + (seq m).δ, (p : ℝ) / (seq m).q + 2 * (seq m).δ)

private noncomputable def treeInterval {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    (ω : ℕ → Bool) (m : ℕ) (idx : TreeNode seq m) : Set ℝ :=
  Set.Icc (treeEndpoints seq ω m idx).1 (treeEndpoints seq ω m idx).2

private lemma treeEndpoints_diff {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) (m : ℕ)
    (idx : TreeNode T.seq m) :
    (treeEndpoints T.seq ω m idx).2 - (treeEndpoints T.seq ω m idx).1 = (T.seq m).prev_δ := by
  rcases m with _ | m
  · cases idx; dsimp [treeEndpoints]; rw [T.h0_δ]; norm_num
  · rcases idx with ⟨par, j⟩; dsimp [treeEndpoints]; rw [T.hstep_δ m]; ring

private lemma treeInterval_subset_parent {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) (m : ℕ)
    (par : TreeNode T.seq m) (j : Fin (T.seq m).N) :
    treeInterval T.seq ω (m + 1) (par, j) ⊆
      (let ab := treeEndpoints T.seq ω m par
       if ω m then Set.Icc (ab.2 - (T.seq m).prev_δ / 3) ab.2
       else Set.Icc ab.1 (ab.1 + (T.seq m).prev_δ / 3)) := by
  dsimp only [treeInterval, treeEndpoints]
  set ab := treeEndpoints T.seq ω m par; have hlen := treeEndpoints_diff T ω m par
  have hq_pos : (0 : ℝ) < (T.seq m).q := Nat.cast_pos.mpr (by have := (T.seq m).hq_24; omega)
  have h2δ_le_invq : 2 * (T.seq m).δ ≤ 1 / (T.seq m).q :=
    (mul_le_mul_of_nonneg_left (olsenState_delta_le_half_inv_q (T.seq m)) zero_le_two).trans_eq
      (by rw [one_div, one_div, mul_inv]; ring)
  let u : ℝ := if ω m then ab.2 - (T.seq m).prev_δ / 3 else ab.1
  let v : ℝ := if ω m then ab.2 else ab.1 + (T.seq m).prev_δ / 3
  have huv : v - u = (T.seq m).prev_δ / 3 := by by_cases hω : ω m <;> simp [u, v, hω]
  let p₀ : ℤ := Int.ceil (((T.seq m).q : ℝ) * u); let p := childNumerator T.seq ω m ab.1 ab.2 j
  have hqu_le_p : ((T.seq m).q : ℝ) * u ≤ (p : ℝ) := by
    have h1 := Int.le_ceil (((T.seq m).q : ℝ) * u)
    have hj0 : (0 : ℝ) ≤ (j : ℤ) := by exact_mod_cast Nat.zero_le (j : ℕ)
    change ((T.seq m).q : ℝ) * u ≤ ((p₀ + (j : ℤ) : ℤ) : ℝ); rw [Int.cast_add]; linarith
  have hp1_le_qv : (p : ℝ) + 1 ≤ ((T.seq m).q : ℝ) * v := by
    have hp₀_lt := Int.ceil_lt_add_one (((T.seq m).q : ℝ) * u)
    have hj_le : (j : ℝ) + 1 ≤ ((T.seq m).N : ℝ) := by exact_mod_cast j.isLt
    have hN_le : ((T.seq m).N : ℝ) ≤ ((T.seq m).q : ℝ) * (T.seq m).prev_δ / 6 :=
      (T.seq m).hN_eq ▸ Nat.floor_le (by have := (T.seq m).h24_prod; linarith)
    have hqv_eq : ((T.seq m).q : ℝ) * v =
        ((T.seq m).q : ℝ) * u + ((T.seq m).q : ℝ) * (T.seq m).prev_δ / 3 := by
      rw [show v = u + (T.seq m).prev_δ / 3 by linarith [huv]]; ring
    change ((p₀ + (j : ℤ) : ℤ) : ℝ) + 1 ≤ ((T.seq m).q : ℝ) * v
    rw [Int.cast_add, Int.cast_natCast]; linarith [(T.seq m).h24_prod]
  have hu_le_pdiv : u ≤ (p : ℝ) / (T.seq m).q := (le_div_iff₀ hq_pos).mpr (by linarith)
  have hp1div_le_v : (p : ℝ) / (T.seq m).q + 1 / (T.seq m).q ≤ v := by
    rw [← add_div, div_le_iff₀ hq_pos]; linarith
  intro x ⟨hx1, hx2⟩
  have hx_mem : u ≤ x ∧ x ≤ v := ⟨by linarith, by linarith⟩
  by_cases hω : ω m <;> simp only [hω, ↓reduceIte, mem_Icc, u, v] at hx_mem ⊢ <;> exact hx_mem

private lemma treeInterval_subset_parent_full {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool)
    (m : ℕ) (par : TreeNode T.seq m) (j : Fin (T.seq m).N) :
    treeInterval T.seq ω (m + 1) (par, j) ⊆ treeInterval T.seq ω m par := by
  refine (treeInterval_subset_parent T ω m par j).trans ?_
  dsimp only [treeInterval]; set ab := treeEndpoints T.seq ω m par
  have hlen := treeEndpoints_diff T ω m par
  have hprev_pos : 0 < (T.seq m).prev_δ := (T.seq m).hδ_pos.trans (T.seq m).hδ_lt
  by_cases hω : ω m <;> simp only [hω, ↓reduceIte] <;>
    intro x ⟨hx1, hx2⟩ <;> exact ⟨by linarith, by linarith⟩

private lemma sibling_separation {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) (ω : ℕ → Bool)
    (m : ℕ) (par : TreeNode seq m) (j₁ j₂ : Fin (seq m).N) (hne : j₁ ≠ j₂) {x y : ℝ}
    (hx : x ∈ treeInterval seq ω (m + 1) (par, j₁))
    (hy : y ∈ treeInterval seq ω (m + 1) (par, j₂)) :
    1 / (2 * ((seq m).q : ℝ)) ≤ |x - y| := by
  have hq_pos : (0 : ℝ) < (seq m).q := Nat.cast_pos.mpr (by have := (seq m).hq_24; omega)
  have hδ_half := olsenState_delta_le_half_inv_q (seq m)
  dsimp only [treeInterval, treeEndpoints] at hx hy; set ab := treeEndpoints seq ω m par
  set p₁ := childNumerator seq ω m ab.1 ab.2 j₁; set p₂ := childNumerator seq ω m ab.1 ab.2 j₂
  have hp_ne : p₁ ≠ p₂ := by dsimp [p₁, p₂, childNumerator]; intro heq; apply hne; ext; omega
  have hfull : 1 / ((seq m).q : ℝ) - 1 / (2 * ((seq m).q : ℝ)) = 1 / (2 * ((seq m).q : ℝ)) := by
    field_simp [hq_pos.ne']; ring
  rcases lt_or_gt_of_ne hp_ne with hp_lt | hp_gt
  · have hp_step : (p₁ : ℝ) + 1 ≤ (p₂ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hp_lt
    have h1q : 1 / ((seq m).q : ℝ) ≤ ((p₂ : ℝ) - (p₁ : ℝ)) / (seq m).q :=
      div_le_div_of_nonneg_right (by linarith) hq_pos.le
    have hdiv : ((p₂ : ℝ) - (p₁ : ℝ)) / (seq m).q =
        (p₂ : ℝ) / (seq m).q - (p₁ : ℝ) / (seq m).q := sub_div _ _ _
    rw [abs_sub_comm]; linarith [hx.2, hy.1, le_abs_self (y - x)]
  · have hp_step : (p₂ : ℝ) + 1 ≤ (p₁ : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hp_gt
    have h1q : 1 / ((seq m).q : ℝ) ≤ ((p₁ : ℝ) - (p₂ : ℝ)) / (seq m).q :=
      div_le_div_of_nonneg_right (by linarith) hq_pos.le
    have hdiv : ((p₁ : ℝ) - (p₂ : ℝ)) / (seq m).q =
        (p₁ : ℝ) / (seq m).q - (p₂ : ℝ) / (seq m).q := sub_div _ _ _
    linarith [hy.2, hx.1, le_abs_self (x - y)]

private lemma treeInterval_separation {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) :
    ∀ m : ℕ, ∀ idx₁ idx₂ : TreeNode T.seq (m + 1), idx₁ ≠ idx₂ →
      ∀ x ∈ treeInterval T.seq ω (m + 1) idx₁, ∀ y ∈ treeInterval T.seq ω (m + 1) idx₂,
        1 / (2 * ((T.seq m).q : ℝ)) ≤ |x - y| := by
  intro m; induction m with
  | zero =>
    rintro ⟨⟨⟩, j₁⟩ ⟨⟨⟩, j₂⟩ hne x hx y hy
    exact sibling_separation T.seq ω 0 () j₁ j₂ (fun h ↦ hne (by subst h; rfl)) hx hy
  | succ m ih =>
    rintro ⟨par₁, j₁⟩ ⟨par₂, j₂⟩ hne x hx y hy
    by_cases hpar : par₁ = par₂
    · subst hpar; exact sibling_separation T.seq ω (m + 1) par₁ j₁ j₂
        (fun h ↦ hne (by subst h; rfl)) hx hy
    · have hsep := ih par₁ par₂ hpar
        x (treeInterval_subset_parent_full T ω (m + 1) par₁ j₁ hx)
        y (treeInterval_subset_parent_full T ω (m + 1) par₂ j₂ hy)
      have hq_lt : (T.seq m).q < (T.seq (m + 1)).q := by
        simpa [T.hstep_q m] using (T.seq (m + 1)).hq_gt
      have hqm_pos : (0 : ℝ) < (T.seq m).q := Nat.cast_pos.mpr (by have := (T.seq m).hq_24; omega)
      exact (one_div_le_one_div_of_le (by positivity) (by gcongr)).trans hsep

private lemma treeLevel_antitone_le {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) {m M : ℕ}
    (hmM : m ≤ M) :
    (⋃ idx : TreeNode T.seq M, treeInterval T.seq ω M idx) ⊆
      ⋃ idx : TreeNode T.seq m, treeInterval T.seq ω m idx := by
  induction hmM with
  | refl => exact Subset.rfl
  | @step M' _ ih =>
    intro x hx; obtain ⟨⟨par, j⟩, hxj⟩ := mem_iUnion.mp hx
    exact ih (mem_iUnion.mpr ⟨par, treeInterval_subset_parent_full T ω M' par j hxj⟩)

private noncomputable def cantorLiouvilleSet {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    (ω : ℕ → Bool) : Set ℝ :=
  ⋂ m : ℕ, ⋃ idx : TreeNode seq m, treeInterval seq ω m idx

private lemma isCompact_cantorLiouvilleSet {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    (ω : ℕ → Bool) : IsCompact (cantorLiouvilleSet seq ω) :=
  ((show (⋃ idx : TreeNode seq 0, treeInterval seq ω 0 idx) = Set.Icc (0 : ℝ) 1 from by
    ext x; exact ⟨by rintro ⟨_, ⟨⟨⟩, rfl⟩, hx⟩; exact hx, fun hx ↦ mem_iUnion.mpr ⟨(), hx⟩⟩) ▸
      isCompact_Icc).of_isClosed_subset
    (isClosed_iInter fun _ ↦ isClosed_iUnion_of_finite fun _ ↦ isClosed_Icc) (iInter_subset _ 0)

private lemma cantorLiouvilleSet_subset_liouville {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    (ω : ℕ → Bool) : cantorLiouvilleSet seq ω ⊆ {x : ℝ | Liouville x} := fun x hx n ↦ by
  obtain ⟨⟨par, j⟩, hxj⟩ := mem_iUnion.mp (mem_iInter.mp hx (n + 1))
  dsimp only [treeInterval, treeEndpoints] at hxj
  set p := childNumerator seq ω n (treeEndpoints seq ω n par).1 (treeEndpoints seq ω n par).2 j
  have hq24 := (seq n).hq_24; have hq_pos : (0 : ℝ) < (seq n).q := Nat.cast_pos.mpr (by omega)
  have hq_ge4 : (4 : ℝ) ≤ ((seq n).q : ℝ) ^ 2 := by
    have : (24 : ℝ) ≤ (seq n).q := by exact_mod_cast hq24
    nlinarith
  have hδ_eq : (seq n).δ = (((seq n).q : ℝ) ^ 2)⁻¹ * (((seq n).q : ℝ) ^ n)⁻¹ := by
    rw [(seq n).hδ_eq, Real.rpow_neg hq_pos.le,
      show ((n : ℝ) + 2) = (2 : ℕ) + (n : ℝ) by norm_num; ring,
      Real.rpow_add hq_pos, Real.rpow_natCast, Real.rpow_natCast, mul_inv]
  have h2δ_lt : 2 * (seq n).δ < 1 / (((seq n).q : ℤ) : ℝ) ^ n := by
    rw [Int.cast_natCast, hδ_eq, ← mul_assoc]
    calc
      (2 * (((seq n).q : ℝ) ^ 2)⁻¹) * (((seq n).q : ℝ) ^ n)⁻¹
          ≤ (2 * (4 : ℝ)⁻¹) * (((seq n).q : ℝ) ^ n)⁻¹ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) hq_ge4) zero_le_two) (by positivity)
      _ < 1 / ((seq n).q : ℝ) ^ n := by
            rw [one_div]
            simpa only [one_mul] using mul_lt_mul_of_pos_right
              (show (2 * (4 : ℝ)⁻¹ : ℝ) < 1 by norm_num) (inv_pos.mpr (pow_pos hq_pos n))
  have hq_cast : (((seq n).q : ℤ) : ℝ) = ((seq n).q : ℝ) := Int.cast_natCast _
  refine ⟨p, ((seq n).q : ℤ), by exact_mod_cast (by omega : 1 < (seq n).q),
    ne_of_gt (by rw [hq_cast]; linarith [hxj.1, (seq n).hδ_pos]),
    (by rw [hq_cast, abs_of_nonneg (by linarith [hxj.1, (seq n).hδ_pos])]; linarith [hxj.2] :
      |x - (p : ℝ) / (((seq n).q : ℤ) : ℝ)| ≤ 2 * (seq n).δ).trans_lt h2δ_lt⟩

private lemma treeInterval_inter_cantorLiouvilleSet_nonempty {h : ℝ → ℝ} (T : OlsenTree h)
    (ω : ℕ → Bool) (M : ℕ) (idx : TreeNode T.seq M) :
    (treeInterval T.seq ω M idx ∩ cantorLiouvilleSet T.seq ω).Nonempty := by
  let ext : ℕ → Σ k : ℕ, TreeNode T.seq k :=
    Nat.rec ⟨M, idx⟩ fun _ s ↦ ⟨s.1 + 1, (s.2, ⟨0, by have := (T.seq s.1).hN_ge; omega⟩)⟩
  have hext_fst : ∀ d : ℕ, (ext d).1 = M + d := fun d ↦ by
    induction d with | zero => rfl | succ d ih => dsimp [ext]; rw [ih]; ring
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun d ↦ treeInterval T.seq ω (ext d).1 (ext d).2)
    (fun d ↦ treeInterval_subset_parent_full T ω (ext d).1 (ext d).2 _)
    (fun d ↦ by
      rw [treeInterval, nonempty_Icc]
      have hdiff := treeEndpoints_diff T ω (ext d).1 (ext d).2
      linarith [(T.seq (ext d).1).hδ_pos.trans (T.seq (ext d).1).hδ_lt])
    isCompact_Icc (fun _ ↦ isClosed_Icc)
  refine ⟨x, mem_iInter.mp hx 0, mem_iInter.mpr fun m ↦ ?_⟩
  rcases le_total m M with hmM | hMm
  · exact treeLevel_antitone_le T ω hmM (mem_iUnion.mpr ⟨idx, mem_iInter.mp hx 0⟩)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hMm
    exact (hext_fst d) ▸ mem_iUnion.mpr ⟨(ext d).2, mem_iInter.mp hx d⟩

private noncomputable def leafPoint {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) (M : ℕ)
    (idx : TreeNode T.seq M) : ℝ :=
  (treeInterval_inter_cantorLiouvilleSet_nonempty T ω M idx).choose

private lemma leafPoint_mem {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) (M : ℕ)
    (idx : TreeNode T.seq M) :
    leafPoint T ω M idx ∈ treeInterval T.seq ω M idx ∧
      leafPoint T ω M idx ∈ cantorLiouvilleSet T.seq ω :=
  (treeInterval_inter_cantorLiouvilleSet_nonempty T ω M idx).choose_spec

private lemma treeEndpoints_eq_of_eq_lt {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    {ω₁ ω₂ : ℕ → Bool} {k : ℕ} (hk : ∀ j < k, ω₁ j = ω₂ j) :
    ∀ idx : TreeNode seq k, treeEndpoints seq ω₁ k idx = treeEndpoints seq ω₂ k idx := by
  induction k with
  | zero => intro idx; cases idx; rfl
  | succ k ih =>
    rintro ⟨par, j⟩; dsimp only [treeEndpoints, childNumerator]
    rw [ih (fun m hm ↦ hk m (Nat.lt_succ_of_lt hm)) par, hk k (Nat.lt_succ_self k)]

private lemma cantorLiouvilleSet_disjoint {h : ℝ → ℝ} (T : OlsenTree h) {ω₁ ω₂ : ℕ → Bool}
    (hne : ω₁ ≠ ω₂) : Disjoint (cantorLiouvilleSet T.seq ω₁) (cantorLiouvilleSet T.seq ω₂) := by
  classical
  have hex : ∃ k : ℕ, ω₁ k ≠ ω₂ k := by by_contra hnot; push Not at hnot; exact hne (funext hnot)
  let k := Nat.find hex; have hk_ne : ω₁ k ≠ ω₂ k := Nat.find_spec hex
  have hk_lt : ∀ j < k, ω₁ j = ω₂ j := fun j hj ↦ by
    by_contra hne_j; exact Nat.find_min hex hj hne_j
  rw [Set.disjoint_left]; intro x hx₁ hx₂
  obtain ⟨⟨par₁, j₁⟩, hx₁_sub⟩ := mem_iUnion.mp (mem_iInter.mp hx₁ (k + 1))
  obtain ⟨⟨par₂, j₂⟩, hx₂_sub⟩ := mem_iUnion.mp (mem_iInter.mp hx₂ (k + 1))
  have hx₁_par := treeInterval_subset_parent T ω₁ k par₁ j₁ hx₁_sub
  have hx₂_par := treeInterval_subset_parent T ω₂ k par₂ j₂ hx₂_sub
  have hx₁_k := treeInterval_subset_parent_full T ω₁ k par₁ j₁ hx₁_sub
  have hx₂_k : x ∈ treeInterval T.seq ω₁ k par₂ := by
    simpa [treeInterval, treeEndpoints_eq_of_eq_lt T.seq hk_lt par₂] using
      treeInterval_subset_parent_full T ω₂ k par₂ j₂ hx₂_sub
  have hpar_eq : par₁ = par₂ := by
    rcases k with _ | k'
    · cases par₁; cases par₂; rfl
    · by_contra hpar_ne
      have hsep := treeInterval_separation T ω₁ k' par₁ par₂ hpar_ne x hx₁_k x hx₂_k
      rw [sub_self, abs_zero] at hsep
      have hq_pos : (0 : ℝ) < (T.seq k').q := Nat.cast_pos.mpr (by have := (T.seq k').hq_24; omega)
      linarith [show (0 : ℝ) < 1 / (2 * ((T.seq k').q : ℝ)) by positivity]
  subst hpar_eq; rw [treeEndpoints_eq_of_eq_lt T.seq hk_lt par₁] at hx₁_par
  have hlen := treeEndpoints_diff T ω₂ k par₁
  have hprev_pos : 0 < (T.seq k).prev_δ := (T.seq k).hδ_pos.trans (T.seq k).hδ_lt
  cases hω₁ : ω₁ k <;> cases hω₂ : ω₂ k
  · exact hk_ne (hω₁.trans hω₂.symm)
  · simp only [hω₁, Bool.false_eq_true, ↓reduceIte, hω₂, mem_Icc] at hx₁_par hx₂_par; linarith
  · simp only [hω₁, ↓reduceIte, hω₂, Bool.false_eq_true, mem_Icc] at hx₁_par hx₂_par; linarith
  · exact hk_ne (hω₁.trans hω₂.symm)

private def ancestorNode {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) :
    ∀ {k M : ℕ}, k ≤ M → TreeNode seq M → TreeNode seq k
  | k, 0, hle, x => by have hk0 : k = 0 := Nat.eq_zero_of_le_zero hle; subst hk0; exact x
  | k, M + 1, _, idx =>
    if hk : k = M + 1 then hk ▸ idx else ancestorNode seq (by omega : k ≤ M) idx.1

private lemma ancestorNode_self {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) {k : ℕ}
    (hk : k ≤ k) (idx : TreeNode seq k) : ancestorNode seq hk idx = idx := by
  cases k <;> simp [ancestorNode]

private lemma ancestorNode_succ {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) {k M : ℕ}
    (hk : k ≤ M) (idx : TreeNode seq (M + 1)) :
    ancestorNode seq (Nat.le_succ_of_le hk) idx = ancestorNode seq hk idx.1 := by
  have hne : k ≠ M + 1 := by omega
  simp [ancestorNode, hne]

private lemma ancestorNode_fst {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) :
    ∀ {m M : ℕ} (hm1 : m + 1 ≤ M) (idx : TreeNode seq M),
      (ancestorNode seq hm1 idx).1 = ancestorNode seq (Nat.le_of_succ_le hm1) idx
  | m, 0, hm1, _ => by omega
  | m, M + 1, hm1, idx => by
    by_cases heq : m + 1 = M + 1
    · have heq' : m = M := Nat.succ.inj heq
      subst heq'; rw [ancestorNode_self, ancestorNode_succ seq le_rfl idx, ancestorNode_self]
    · have hm1' : m + 1 ≤ M := by omega
      rw [ancestorNode_succ seq hm1' idx, ancestorNode_succ seq (Nat.le_of_succ_le hm1') idx]
      exact ancestorNode_fst seq hm1' idx.1

private lemma treeInterval_subset_ancestor {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) :
    ∀ {k M : ℕ} (hk : k ≤ M) (idx : TreeNode T.seq M),
      treeInterval T.seq ω M idx ⊆ treeInterval T.seq ω k (ancestorNode T.seq hk idx)
  | _, 0, hk, idx => by have hk0 : _ = 0 := Nat.eq_zero_of_le_zero hk; subst hk0; exact Subset.rfl
  | k, M + 1, hk, idx => by
    by_cases heq : k = M + 1
    · subst heq; rw [ancestorNode_self]
    · have hkM : k ≤ M := by omega
      rw [ancestorNode_succ T.seq hkM idx]
      exact (treeInterval_subset_parent_full T ω M idx.1 idx.2).trans
        (treeInterval_subset_ancestor T ω hkM idx.1)

private lemma card_ancestor_fiber {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m) :
    ∀ {k M : ℕ} (hk : k ≤ M) (target : TreeNode seq k),
      ((Finset.univ : Finset (TreeNode seq M)).filter
          (fun idx ↦ ancestorNode seq hk idx = target)).card *
        Fintype.card (TreeNode seq k) = Fintype.card (TreeNode seq M)
  | _, 0, hk, target => by
    have hk0 : _ = 0 := Nat.eq_zero_of_le_zero hk; subst hk0
    rw [show (Finset.univ : Finset (TreeNode seq 0)).filter
        (fun idx ↦ ancestorNode seq hk idx = target) = {target} by ext x; simp [ancestorNode_self],
      Finset.card_singleton, one_mul]
  | k, M + 1, hk, target => by
    by_cases heq : k = M + 1
    · subst heq
      rw [show (Finset.univ : Finset (TreeNode seq (M + 1))).filter
          (fun idx ↦ ancestorNode seq hk idx = target) = {target} by
          ext x; simp [ancestorNode_self],
        Finset.card_singleton, one_mul]
    · have hkM : k ≤ M := by omega
      let e : TreeNode seq (M + 1) ≃ TreeNode seq M × Fin (seq M).N := Equiv.refl _
      have hprod : ((Finset.univ : Finset (TreeNode seq (M + 1))).filter
          (fun idx ↦ ancestorNode seq hk idx = target)).map e.toEmbedding =
          ((Finset.univ : Finset (TreeNode seq M)).filter
            (fun x ↦ ancestorNode seq hkM x = target)) ×ˢ
            (Finset.univ : Finset (Fin (seq M).N)) := by
        ext ⟨x, j⟩
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Equiv.coe_toEmbedding, Finset.mem_product, and_true]
        constructor
        · rintro ⟨idx, hidx, h⟩
          have hfst : idx.1 = x := congrArg Prod.fst (h : idx = (x, j))
          exact hfst ▸ (ancestorNode_succ seq hkM idx) ▸ hidx
        · intro hx; exact ⟨(x, j), (ancestorNode_succ seq hkM (x, j)).symm ▸ hx, rfl⟩
      rw [← Finset.card_map e.toEmbedding, hprod, Finset.card_product, Finset.card_univ,
        Fintype.card_fin, card_treeNode_succ, mul_right_comm, card_ancestor_fiber seq hkM target]

private lemma ncard_set_eq_filter_card {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    ({x : α | P x}.ncard : ℝ) = ((Finset.univ : Finset α).filter P).card := by
  congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma card_children_inter_le {h : ℝ → ℝ} (seq : ∀ m : ℕ, OlsenState h m)
    (ω : ℕ → Bool) (m : ℕ) (par : TreeNode seq m) {U : Set ℝ} {d : ℝ}
    (hd_pos : 0 < d) (hd_ge : (seq m).δ ≤ d) (hU_diam : Metric.ediam U ≤ ENNReal.ofReal d) :
    ({j : Fin (seq m).N | (U ∩ treeInterval seq ω (m + 1) (par, j)).Nonempty}.ncard : ℝ) ≤
      2 * ((seq m).q : ℝ) * d + 1 := by
  classical
  rw [ncard_set_eq_filter_card]
  let S := (Finset.univ : Finset (Fin (seq m).N)).filter
    (fun j ↦ (U ∩ treeInterval seq ω (m + 1) (par, j)).Nonempty)
  change (S.card : ℝ) ≤ 2 * ((seq m).q : ℝ) * d + 1
  by_cases hS : S.Nonempty
  · let jmin := S.min' hS; let jmax := S.max' hS
    have hmin_mem := Finset.min'_mem S hS; have hmax_mem := Finset.max'_mem S hS
    have hmin_le_max : (jmin : ℕ) ≤ (jmax : ℕ) := Finset.min'_le S jmax hmax_mem
    have hcardR : (S.card : ℝ) ≤ ((jmax : ℝ) - (jmin : ℝ)) + 1 := by
      have h1 : (S.card : ℝ) ≤ (((jmax : ℕ) - (jmin : ℕ) + 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by
        have := (Finset.card_le_card (fun j hj ↦ Finset.mem_Icc.mpr
          ⟨Finset.min'_le S j hj, Finset.le_max' S j hj⟩)).trans_eq (Fin.card_Icc jmin jmax)
        omega)
      rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hmin_le_max] at h1; exact h1
    obtain ⟨x, hxU, hxI⟩ := (Finset.mem_filter.mp hmin_mem).2
    obtain ⟨y, hyU, hyI⟩ := (Finset.mem_filter.mp hmax_mem).2
    have hdist_le : |x - y| ≤ d := (ENNReal.ofReal_le_ofReal_iff hd_pos.le).mp (by
      simpa [edist_dist, Real.dist_eq] using (Metric.edist_le_ediam_of_mem hxU hyU).trans hU_diam)
    dsimp only [treeInterval, treeEndpoints] at hxI hyI; set ab := treeEndpoints seq ω m par
    let p₀ : ℤ := Int.ceil (((seq m).q : ℝ) * (if ω m then ab.2 - (seq m).prev_δ / 3 else ab.1))
    have hx_le : x ≤ ((p₀ : ℝ) + (jmin : ℝ)) / (seq m).q + 2 * (seq m).δ := by
      simpa [childNumerator, p₀] using hxI.2
    have hy_ge : ((p₀ : ℝ) + (jmax : ℝ)) / (seq m).q + (seq m).δ ≤ y := by
      simpa [childNumerator, p₀] using hyI.1
    have hq_pos : (0 : ℝ) < (seq m).q := Nat.cast_pos.mpr (by have := (seq m).hq_24; omega)
    have hdiv : ((jmax : ℝ) - (jmin : ℝ)) / (seq m).q =
        ((p₀ : ℝ) + (jmax : ℝ)) / (seq m).q - ((p₀ : ℝ) + (jmin : ℝ)) / (seq m).q := by ring
    have hdiff_le : ((jmax : ℝ) - (jmin : ℝ)) / (seq m).q ≤ 2 * d := by
      have h1 : y - x ≤ |x - y| := neg_sub x y ▸ neg_le_abs (x - y); linarith
    linarith [(div_le_iff₀ hq_pos).mp hdiff_le]
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero]
    have hq_pos : (0 : ℝ) ≤ (seq m).q := Nat.cast_nonneg _; have hd0 := hd_pos.le; positivity

private lemma olsen_par_unique {h : ℝ → ℝ} (T : OlsenTree h) (ω : ℕ → Bool) {U : Set ℝ} {d : ℝ}
    (hd0 : 0 < d) (hU_diam : Metric.ediam U ≤ ENNReal.ofReal d)
    (m : ℕ) (hm_min : ∀ j < m, d < (T.seq j).δ) (par₁ par₂ : TreeNode T.seq m)
    (h1 : (U ∩ treeInterval T.seq ω m par₁).Nonempty)
    (h2 : (U ∩ treeInterval T.seq ω m par₂).Nonempty) : par₁ = par₂ := by
  rcases m with _ | k
  · cases par₁; cases par₂; rfl
  · by_contra hpar_ne
    obtain ⟨y₁, hy₁U, hy₁I⟩ := h1; obtain ⟨y₂, hy₂U, hy₂I⟩ := h2
    have hlt_k := hm_min k (Nat.lt_succ_self k)
    have hδ_sep := olsenState_delta_le_half_inv_q (T.seq k)
    have hsep := treeInterval_separation T ω k par₁ par₂ hpar_ne y₁ hy₁I y₂ hy₂I
    have hed := (Metric.edist_le_ediam_of_mem hy₁U hy₂U).trans hU_diam
    rw [edist_dist, Real.dist_eq] at hed; linarith [(ENNReal.ofReal_le_ofReal_iff hd0.le).mp hed]

private lemma olsen_mass_scale_bound {h : ℝ → ℝ} (hh : IsDimensionFunction h) (T : OlsenTree h)
    {d : ℝ} (hd0 : 0 < d) (hd_le_0 : d ≤ (T.seq 0).δ) (m : ℕ) (hm_δ_le : (T.seq m).δ ≤ d)
    (hm_min : ∀ j < m, d < (T.seq j).δ) :
    (2 * ((T.seq m).q : ℝ) * d + 1) * (T.seq m).mass ≤ 36 * h d := by
  have hh_nn : ∀ u : ℝ, 0 < u → 0 ≤ h u := fun u hu ↦ (hh.pos hu).le
  rcases lt_or_ge d (1 / ((T.seq m).q : ℝ)) with hlt | hge
  · have hq_pos : (0 : ℝ) < (T.seq m).q := Nat.cast_pos.mpr (by have := (T.seq m).hq_24; omega)
    have h3 : 2 * ((T.seq m).q : ℝ) * d + 1 < 3 := by have := (lt_div_iff₀ hq_pos).mp hlt; linarith
    have hmass_hd := ((T.seq m).hmass_ols.trans (olsenGamma_le hh_nn (T.seq m).hδ_pos)).trans
      (hh.monotoneOn (T.seq m).hδ_pos hd0 hm_δ_le)
    exact (mul_le_mul h3.le hmass_hd (T.seq m).hmass_pos.le (by norm_num)).trans
      (by linarith [hh.pos hd0])
  · rcases m with _ | k
    · exfalso
      have hq_pos : (0 : ℝ) < (T.seq 0).q := Nat.cast_pos.mpr (by have := (T.seq 0).hq_24; omega)
      have hδ_lt_1q : (T.seq 0).δ < 1 / ((T.seq 0).q : ℝ) :=
        (olsenState_delta_le_half_inv_q (T.seq 0)).trans_lt
          (by rw [one_div, one_div]; exact inv_strictAnti₀ hq_pos (by linarith))
      linarith
    · have hlt_k := hm_min k (Nat.lt_succ_self k); have hδk := (T.seq k).hδ_pos
      have hq_pos : (0 : ℝ) < (T.seq (k + 1)).q :=
        Nat.cast_pos.mpr (by have := (T.seq (k + 1)).hq_24; omega)
      have hqd : 1 ≤ ((T.seq (k + 1)).q : ℝ) * d := by
        rwa [one_div, inv_eq_one_div, div_le_iff₀' hq_pos] at hge
      have hN_pos : (0 : ℝ) < (T.seq (k + 1)).N :=
        Nat.cast_pos.mpr (by have := (T.seq (k + 1)).hN_ge; omega)
      have hmass_step : (T.seq (k + 1)).mass ≤
          (T.seq k).mass * (12 / (((T.seq (k + 1)).q : ℝ) * (T.seq k).δ)) := by
        have hqδ := (T.seq (k + 1)).hqδ_lt; rw [T.hstep_δ k] at hqδ
        rw [(T.seq (k + 1)).hmass_eq, T.hstep_mass k, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left
          (by rw [inv_eq_one_div, div_le_div_iff₀ hN_pos (mul_pos hq_pos hδk)]; linarith)
          (T.seq k).hmass_pos.le
      have hdiv_d := (le_div_iff₀ hd0).mp (olsenGamma_div_antitone hh_nn hd0 hlt_k.le)
      calc
        (2 * ((T.seq (k + 1)).q : ℝ) * d + 1) * (T.seq (k + 1)).mass
            ≤ (3 * ((T.seq (k + 1)).q : ℝ) * d) *
                ((T.seq k).mass * (12 / (((T.seq (k + 1)).q : ℝ) * (T.seq k).δ))) :=
              mul_le_mul (by linarith) hmass_step (T.seq (k + 1)).hmass_pos.le (by positivity)
        _ = 36 * (d / (T.seq k).δ) * (T.seq k).mass := by field_simp [hq_pos.ne', hδk.ne']; ring
        _ ≤ 36 * (d / (T.seq k).δ) * olsenGamma h (T.seq k).δ :=
              mul_le_mul_of_nonneg_left (T.seq k).hmass_ols (by positivity)
        _ = 36 * ((olsenGamma h (T.seq k).δ / (T.seq k).δ) * d) := by ring
        _ ≤ 36 * h d :=
              mul_le_mul_of_nonneg_left (hdiv_d.trans (olsenGamma_le hh_nn hd0)) (by norm_num)

private lemma cantorLiouvilleSet_piece_bound {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (T : OlsenTree h) (ω : ℕ → Bool) (M₀ : ℕ) {U : Set ℝ} {d : ℝ} (hd0 : 0 < d)
    (hd_le_0 : d ≤ (T.seq 0).δ) (hd_ge_M0 : (T.seq M₀).δ ≤ d)
    (hU_diam : Metric.ediam U ≤ ENNReal.ofReal d) :
    ({idx : TreeNode T.seq (M₀ + 1) | leafPoint T ω (M₀ + 1) idx ∈ U}.ncard : ℝ) *
      (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ)⁻¹ ≤ 36 * h d := by
  classical
  have hcard_pos : (0 : ℝ) < Fintype.card (TreeNode T.seq (M₀ + 1)) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ (instNonemptyTreeNode T.seq (M₀ + 1)))
  have hex_m : ∃ k : ℕ, (T.seq k).δ ≤ d := ⟨M₀, hd_ge_M0⟩
  obtain ⟨m, hm_le_M0, hm_δ_le, hm_min⟩ :
      ∃ m ≤ M₀, (T.seq m).δ ≤ d ∧ ∀ j < m, d < (T.seq j).δ :=
    ⟨Nat.find hex_m, Nat.find_min' hex_m hd_ge_M0, Nat.find_spec hex_m, fun j hj ↦ by
      by_contra hge; push Not at hge; exact Nat.find_min hex_m hj hge⟩
  have hm1_le : m + 1 ≤ M₀ + 1 := Nat.succ_le_succ hm_le_M0
  have hm_le : m ≤ M₀ + 1 := Nat.le_of_succ_le hm1_le
  let V_n := (Finset.univ : Finset (TreeNode T.seq (M₀ + 1))).filter
    (fun idx ↦ leafPoint T ω (M₀ + 1) idx ∈ U)
  rw [ncard_set_eq_filter_card]; change (V_n.card : ℝ) * _ ≤ _
  by_cases hV_ne : V_n.Nonempty
  · obtain ⟨idx₀, hidx₀_mem⟩ := hV_ne; have hidx₀_U := (Finset.mem_filter.mp hidx₀_mem).2
    let par : TreeNode T.seq m := ancestorNode T.seq hm_le idx₀
    have hpar_eq : ∀ idx : TreeNode T.seq (M₀ + 1), leafPoint T ω (M₀ + 1) idx ∈ U →
        (ancestorNode T.seq hm1_le idx).1 = par := fun idx hidx_U ↦ by
      rw [ancestorNode_fst T.seq hm1_le idx]
      exact olsen_par_unique T ω hd0 hU_diam m hm_min _ par
        ⟨_, hidx_U, treeInterval_subset_ancestor T ω hm_le idx
          (leafPoint_mem T ω (M₀ + 1) idx).1⟩
        ⟨_, hidx₀_U, treeInterval_subset_ancestor T ω hm_le idx₀
          (leafPoint_mem T ω (M₀ + 1) idx₀).1⟩
    let S := (Finset.univ : Finset (Fin (T.seq m).N)).filter
      (fun j ↦ (U ∩ treeInterval T.seq ω (m + 1) (nodeChild T.seq par j)).Nonempty)
    have hV_sub : V_n ⊆ S.biUnion (fun j ↦ (Finset.univ : Finset (TreeNode T.seq (M₀ + 1))).filter
        (fun idx ↦ ancestorNode T.seq hm1_le idx = nodeChild T.seq par j)) := fun idx hidx ↦ by
      have hidx_U := (Finset.mem_filter.mp hidx).2
      let cur : TreeNode T.seq m × Fin (T.seq m).N := ancestorNode T.seq hm1_le idx
      have hcur_eq : ancestorNode T.seq hm1_le idx = nodeChild T.seq par cur.2 :=
        Prod.ext (hpar_eq idx hidx_U) rfl
      have hmem_cur : leafPoint T ω (M₀ + 1) idx ∈
          treeInterval T.seq ω (m + 1) (nodeChild T.seq par cur.2) :=
        hcur_eq ▸ treeInterval_subset_ancestor T ω hm1_le idx (leafPoint_mem T ω (M₀ + 1) idx).1
      exact Finset.mem_biUnion.mpr ⟨cur.2,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hidx_U, hmem_cur⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcur_eq⟩⟩
    have hcard_fiber : ∀ j : Fin (T.seq m).N,
        (((Finset.univ : Finset (TreeNode T.seq (M₀ + 1))).filter
            (fun idx ↦ ancestorNode T.seq hm1_le idx = nodeChild T.seq par j)).card : ℝ) *
          (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ)⁻¹ = (T.seq m).mass := fun j ↦ by
      have hfibR : (((Finset.univ : Finset (TreeNode T.seq (M₀ + 1))).filter
          (fun idx ↦ ancestorNode T.seq hm1_le idx = nodeChild T.seq par j)).card : ℝ) *
          (Fintype.card (TreeNode T.seq (m + 1)) : ℝ) =
          (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ) := by
        exact_mod_cast card_ancestor_fiber T.seq hm1_le (nodeChild T.seq par j)
      have hC_ne : (((Finset.univ : Finset (TreeNode T.seq (M₀ + 1))).filter
          (fun idx ↦ ancestorNode T.seq hm1_le idx = nodeChild T.seq par j)).card : ℝ) ≠ 0 := by
        intro h0; rw [h0, zero_mul] at hfibR; exact hcard_pos.ne' hfibR.symm
      rw [← hfibR, mul_inv, ← mul_assoc, mul_inv_cancel₀ hC_ne, one_mul, branchMass_eq T m]
    have hV_card : (V_n.card : ℝ) * (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ)⁻¹ ≤
        (S.card : ℝ) * (T.seq m).mass :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr
        ((Finset.card_le_card hV_sub).trans Finset.card_biUnion_le))
        (inv_nonneg.mpr hcard_pos.le)).trans_eq (by
        push_cast; rw [Finset.sum_mul, Finset.sum_congr rfl fun j _ ↦ hcard_fiber j,
          Finset.sum_const, nsmul_eq_mul])
    exact (hV_card.trans (mul_le_mul_of_nonneg_right
      ((ncard_set_eq_filter_card
        (fun j : Fin (T.seq m).N ↦ (U ∩ treeInterval T.seq ω (m + 1) (par, j)).Nonempty)) ▸
        card_children_inter_le T.seq ω m par hd0 hm_δ_le hU_diam)
      (T.seq m).hmass_pos.le)).trans (olsen_mass_scale_bound hh T hd0 hd_le_0 m hm_δ_le hm_min)
  · rw [Finset.not_nonempty_iff_eq_empty.mp hV_ne, Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (by norm_num) (hh.pos hd0).le

private lemma cantorLiouvilleSet_measure_pos {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (T : OlsenTree h) (ω : ℕ → Bool) :
    ENNReal.ofReal (1 / 36 : ℝ) ≤ gaugeHausdorffMeasure h (cantorLiouvilleSet T.seq ω) := by
  classical
  rw [← openCoverGaugeHausdorff_eq_gaugeHausdorffMeasure hh]
  refine le_openCoverGaugeHausdorff_of_finset (isCompact_cantorLiouvilleSet T.seq ω)
    (T.seq 0).hδ_pos fun F U hU_open hU_ne hKU hU_diam ↦ ?_
  have hF_ne : F.Nonempty := by
    obtain ⟨n, hnF, _⟩ := mem_iUnion₂.mp (hKU (leafPoint_mem T ω 0 ()).2); exact ⟨n, hnF⟩
  have hed_pos : ∀ n ∈ F, 0 < Metric.ediam (U n) := fun n hn ↦ by
    obtain ⟨x, hxU⟩ := hU_ne n hn
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp (hU_open n hn) x hxU
    have hlt : 0 < edist x (x + ε / 2) := by
      rw [edist_dist, Real.dist_eq, sub_add_cancel_left, abs_neg, abs_of_pos (half_pos hε_pos)]
      exact ENNReal.ofReal_pos.mpr (half_pos hε_pos)
    exact hlt.trans_le (Metric.edist_le_ediam_of_mem hxU (hε_ball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε_pos)]
      exact half_lt_self hε_pos)))
  have hed_ne_top : ∀ n ∈ F, Metric.ediam (U n) ≠ ⊤ := fun n hn ↦
    ((hU_diam n hn).trans_lt ENNReal.ofReal_lt_top).ne
  let d_n : ℕ → ℝ := fun n ↦ (Metric.ediam (U n)).toReal
  have hd_pos : ∀ n ∈ F, 0 < d_n n := fun n hn ↦
    ENNReal.toReal_pos (hed_pos n hn).ne' (hed_ne_top n hn)
  have htend_δ : Filter.Tendsto (fun m : ℕ ↦ (T.seq m).δ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      ((tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).comp
        (tendsto_add_atTop_nat 2)) (fun m ↦ (T.seq m).hδ_pos.le) fun m ↦ by
      have hq2 : (2 : ℝ) ≤ (T.seq m).q := by
        exact_mod_cast (by have := (T.seq m).hq_24; omega : 2 ≤ (T.seq m).q)
      dsimp only [Function.comp_def]
      rw [(T.seq m).hδ_eq, Real.rpow_neg (by positivity),
        show (m : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
        one_div_pow, one_div]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ zero_le_two hq2 _)
  obtain ⟨M₀, hM₀⟩ :=
    (htend_δ.eventually (gt_mem_nhds ((Finset.lt_inf'_iff hF_ne).mpr hd_pos))).exists
  have hcard_pos : (0 : ℝ) < Fintype.card (TreeNode T.seq (M₀ + 1)) :=
    Nat.cast_pos.mpr (@Fintype.card_pos _ _ (instNonemptyTreeNode T.seq (M₀ + 1)))
  have hsum_real : (1 : ℝ) ≤ ∑ n ∈ F, 36 * h (d_n n) := calc
    (1 : ℝ) = (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ) *
        (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ)⁻¹ := (mul_inv_cancel₀ hcard_pos.ne').symm
    _ ≤ (∑ n ∈ F, ({idx : TreeNode T.seq (M₀ + 1) |
          leafPoint T ω (M₀ + 1) idx ∈ U n}.ncard : ℝ)) *
          (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right (by
          simp_rw [ncard_set_eq_filter_card]
          exact_mod_cast (Finset.card_le_card (fun idx _ ↦ by
            obtain ⟨n, hnF, hxn⟩ := mem_iUnion₂.mp (hKU (leafPoint_mem T ω (M₀ + 1) idx).2)
            exact Finset.mem_biUnion.mpr
              ⟨n, hnF, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxn⟩⟩)).trans
            Finset.card_biUnion_le) (inv_nonneg.mpr hcard_pos.le)
    _ = ∑ n ∈ F, ({idx : TreeNode T.seq (M₀ + 1) |
          leafPoint T ω (M₀ + 1) idx ∈ U n}.ncard : ℝ) *
          (Fintype.card (TreeNode T.seq (M₀ + 1)) : ℝ)⁻¹ := Finset.sum_mul _ _ _
    _ ≤ ∑ n ∈ F, 36 * h (d_n n) := Finset.sum_le_sum fun n hn ↦
          cantorLiouvilleSet_piece_bound hh T ω M₀ (hd_pos n hn)
            (ENNReal.toReal_le_of_le_ofReal (T.seq 0).hδ_pos.le (hU_diam n hn))
            (hM₀.le.trans (Finset.inf'_le d_n hn))
            (by dsimp [d_n]; rw [ENNReal.ofReal_toReal (hed_ne_top n hn)])
  refine ((ENNReal.ofReal_le_ofReal (by rw [← Finset.mul_sum] at hsum_real; linarith)).trans
    (ENNReal.ofReal_sum_of_nonneg fun n hn ↦ (hh.pos (hd_pos n hn)).le).le).trans_eq
    (Finset.sum_congr rfl fun n hn ↦
      (gaugeWeight_eq_ofReal h (hed_pos n hn).ne' (hed_ne_top n hn)).symm)

/-- **Olsen–Renfro Criterion Part 2 (Non-$\sigma$-finiteness Regime)**: if $h$ is a dimension
function and $\limsup_{r \to 0^+} \Gamma_h(r) / r^t > 0$ for every $t > 0$, then the restriction
of $\mathcal{H}^h$ to the set of Liouville numbers is not $\sigma$-finite. -/
theorem not_sigmaFinite_gaugeHausdorffMeasure_liouville_of_limsup_div_rpow_pos
    {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (ht : ∀ t : ℝ, 0 < t →
      0 < Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma h r / r ^ t)) (𝓝[>] 0)) :
    ¬ SigmaFinite ((gaugeHausdorffMeasure h).restrict {x : ℝ | Liouville x}) := by
  classical
  intro hsig; let T := buildOlsenTree hh ht
  let μ : Measure ℝ := (gaugeHausdorffMeasure h).restrict {x : ℝ | Liouville x}
  let S := spanningSets μ
  have hω_pos : ∀ ω : ℕ → Bool,
      ∃ n k : ℕ, ((k : ℝ≥0∞) + 1)⁻¹ ≤ μ (cantorLiouvilleSet T.seq ω ∩ S n) := fun ω ↦ by
    have hμ_ge : ENNReal.ofReal (1 / 36 : ℝ) ≤ μ (cantorLiouvilleSet T.seq ω) := by
      rw [Measure.restrict_apply (isCompact_cantorLiouvilleSet T.seq ω).measurableSet,
        inter_eq_left.mpr (cantorLiouvilleSet_subset_liouville T.seq ω)]
      exact cantorLiouvilleSet_measure_pos hh T ω
    have hsum_ge : ENNReal.ofReal (1 / 36 : ℝ) ≤ ∑' n : ℕ, μ (cantorLiouvilleSet T.seq ω ∩ S n) :=
      hμ_ge.trans ((measure_mono (fun x hx ↦ by
        obtain ⟨n, hxn⟩ := mem_iUnion.mp ((iUnion_spanningSets μ).symm ▸ mem_univ x)
        exact mem_iUnion.mpr ⟨n, hx, hxn⟩)).trans (measure_iUnion_le _))
    have hex_n : ∃ n : ℕ, 0 < μ (cantorLiouvilleSet T.seq ω ∩ S n) := by
      by_contra hnot; push Not at hnot
      simp only [fun n ↦ nonpos_iff_eq_zero.mp (hnot n), tsum_zero] at hsum_ge
      exact (ENNReal.ofReal_pos.mpr (by norm_num : (0 : ℝ) < 1 / 36)).not_ge hsum_ge
    obtain ⟨n, hn⟩ := hex_n; obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hn.ne'
    exact ⟨n, k, (ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ k)).trans hk.le⟩
  choose n_of k_of hnk using hω_pos
  have hunc : ¬ Countable (ℕ → Bool) := fun hcnt ↦ by
    obtain ⟨g, hg⟩ := @exists_surjective_nat (ℕ → Bool) inferInstance hcnt
    obtain ⟨i, hi⟩ := hg (fun i ↦ !(g i i))
    have hval := congrFun hi i; cases hgi : g i i <;> simp [hgi] at hval
  have hex_inf : ∃ nk : ℕ × ℕ, {ω : ℕ → Bool | (n_of ω, k_of ω) = nk}.Infinite := by
    by_contra hfin; push Not at hfin
    exact hunc (countable_univ_iff.mp (by
      rw [show (Set.univ : Set (ℕ → Bool)) = ⋃ nk : ℕ × ℕ, {ω : ℕ → Bool | (n_of ω, k_of ω) = nk}
        from by ext ω; simp]
      exact countable_iUnion fun nk ↦ (hfin nk).countable))
  obtain ⟨⟨n, k⟩, hinf⟩ := hex_inf
  let r : ℝ≥0∞ := ((k : ℝ≥0∞) + 1)⁻¹
  obtain ⟨M, hM⟩ := ENNReal.exists_nat_mul_gt (ENNReal.inv_pos.mpr
    (ENNReal.add_ne_top.mpr ⟨ENNReal.natCast_ne_top k, ENNReal.one_ne_top⟩)).ne'
    (measure_spanningSets_lt_top μ n).ne
  obtain ⟨F, hF_sub, hF_card⟩ := hinf.exists_subset_card_eq M
  exact hM.not_ge (calc
    (M : ℝ≥0∞) * r = ∑ _ω ∈ F, r := by rw [Finset.sum_const, hF_card, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ F, μ (cantorLiouvilleSet T.seq ω ∩ S n) := Finset.sum_le_sum fun ω hω ↦ by
      obtain ⟨hn_eq, hk_eq⟩ : n_of ω = n ∧ k_of ω = k := Prod.ext_iff.mp (hF_sub hω)
      simpa [r, hn_eq, hk_eq] using hnk ω
    _ = μ (⋃ ω ∈ F, cantorLiouvilleSet T.seq ω ∩ S n) :=
      (measure_biUnion_finset
        (fun _ _ _ _ hne ↦ (cantorLiouvilleSet_disjoint T hne).mono
          inter_subset_left inter_subset_left)
        fun ω _ ↦ (isCompact_cantorLiouvilleSet T.seq ω).measurableSet.inter
          (measurableSet_spanningSets μ n)).symm
    _ ≤ μ (S n) := measure_mono (iUnion₂_subset fun _ _ ↦ inter_subset_right))

/-- **Olsen–Renfro Divergence Corollary**: if $h$ is a dimension function and
$\limsup_{r \to 0^+} \Gamma_h(r) / r^t > 0$ for every $t > 0$, then
$\mathcal{H}^h(\{x \in \mathbb{R} : \mathrm{Liouville}(x)\}) = \infty$. -/
theorem gaugeHausdorffMeasure_liouville_eq_top_of_limsup_div_rpow_pos
    {h : ℝ → ℝ} (hh : IsDimensionFunction h)
    (ht : ∀ t : ℝ, 0 < t →
      0 < Filter.limsup (fun r : ℝ ↦ ENNReal.ofReal (olsenGamma h r / r ^ t)) (𝓝[>] 0)) :
    gaugeHausdorffMeasure h {x : ℝ | Liouville x} = ⊤ := by
  by_contra hne
  exact not_sigmaFinite_gaugeHausdorffMeasure_liouville_of_limsup_div_rpow_pos hh ht
    (⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hne⟩ :
      IsFiniteMeasure ((gaugeHausdorffMeasure h).restrict {x : ℝ | Liouville x})).toSigmaFinite

end OlsenRenfroNonSigmaFinite

/-! ### Concrete Liouville Witnesses -/

section LiouvilleWitnesses

/-- Concrete power-gauge witness: for every $s > 0$, the Liouville numbers have zero
`gaugeHausdorffMeasure (fun r ↦ r ^ s)` measure. -/
theorem gaugeHausdorffMeasure_rpow_liouville_eq_zero {s : ℝ} (hs : 0 < s) :
    gaugeHausdorffMeasure (fun r : ℝ ↦ r ^ s) {x : ℝ | Liouville x} = 0 := by
  refine gaugeHausdorffMeasure_liouville_eq_zero_of_limsup_div_rpow_eq_zero
    (isDimensionFunction_rpow hs) ⟨s / 2, half_pos hs, ?_⟩
  have hh_nn : ∀ u : ℝ, 0 < u → 0 ≤ u ^ s := fun u hu ↦ Real.rpow_nonneg hu.le s
  refine (ENNReal.tendsto_ofReal (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa [Real.zero_rpow (half_pos hs).ne'] using
      ((Real.continuous_rpow_const (half_pos hs).le).tendsto 0).mono_left nhdsWithin_le_nhds)
    (by filter_upwards [self_mem_nhdsWithin] with r hr
        exact div_nonneg (olsenGamma_nonneg hh_nn r) (Real.rpow_pos_of_pos hr _).le)
    (by filter_upwards [self_mem_nhdsWithin] with r hr
        exact (div_le_div_of_nonneg_right
          (olsenGamma_le hh_nn hr) (Real.rpow_pos_of_pos hr _).le).trans_eq
          (by rw [show r ^ s = r ^ (s / 2) * r ^ (s / 2) by rw [← Real.rpow_add hr, add_halves],
            mul_div_cancel_right₀ _ (Real.rpow_pos_of_pos hr _).ne'])))).limsup_eq.trans
    ENNReal.ofReal_zero

/-- Consequently, $\mu_{\mathrm{H}}^s(\{x \in \mathbb{R} : \mathrm{Liouville}(x)\}) = 0$ for every
$s > 0$. -/
theorem hausdorffMeasure_liouville_eq_zero {s : ℝ} (hs : 0 < s) :
    μH[s] {x : ℝ | Liouville x} = 0 := by
  rw [← gaugeHausdorffMeasure_rpow hs]; exact gaugeHausdorffMeasure_rpow_liouville_eq_zero hs

/-- Concrete non-$\sigma$-finite logarithmic-gauge witness. -/
theorem not_sigmaFinite_gaugeHausdorffMeasure_log_inv_liouville :
    ¬ SigmaFinite ((gaugeHausdorffMeasure logInvGauge).restrict {x : ℝ | Liouville x}) :=
  not_sigmaFinite_gaugeHausdorffMeasure_liouville_of_limsup_div_rpow_pos
    isDimensionFunction_log_inv_witness (fun _ ht ↦
      (limsup_olsenGamma_logInvGauge_div_rpow_eq_top ht).symm ▸ bot_lt_top)

/-- Consequently, `gaugeHausdorffMeasure logInvGauge {x : ℝ | Liouville x} = ⊤`. -/
theorem gaugeHausdorffMeasure_log_inv_liouville_eq_top :
    gaugeHausdorffMeasure logInvGauge {x : ℝ | Liouville x} = ⊤ :=
  gaugeHausdorffMeasure_liouville_eq_top_of_limsup_div_rpow_pos isDimensionFunction_log_inv_witness
    (fun _ ht ↦ (limsup_olsenGamma_logInvGauge_div_rpow_eq_top ht).symm ▸ bot_lt_top)

end LiouvilleWitnesses

end MeasureTheory
