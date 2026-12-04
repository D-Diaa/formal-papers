module

public import PaperLib.Analysis.MetricMeasure.DoublingMeasure
public import TauCeti.MeasureTheory.Covering.EssentialBoundary

/-!
# Quantitative Essential Boundaries, Borel Measurability, and Dyadic Density Jumps

This module formalizes quantitative essential boundaries `∂^*_η E` on pseudometric measure spaces,
their agreement with `TauCeti.essentialBoundary` at `η = 0`, upper semicontinuity and
right-continuity of closed-ball intersection measures, Borel measurability of `∂^*_η E` and
`TauCeti.essentialBoundary E`, and the doubling dyadic density-jump lemma.

## Main declarations

* `MeasureTheory.quantEssentialBoundary`, `MeasureTheory.quantEssentialBoundary_def`,
  `MeasureTheory.mem_quantEssentialBoundary_iff`, `MeasureTheory.quantEssentialBoundary_anti`,
  `MeasureTheory.quantEssentialBoundary_compl`, `MeasureTheory.quantEssentialBoundary_congr_ae`,
  `MeasureTheory.quantEssentialBoundary_zero_eq_essentialBoundary`.
* `MeasureTheory.upperSemicontinuous_measure_inter_closedBall`,
  `MeasureTheory.tendsto_measure_inter_closedBall_nhdsGT`,
  `MeasureTheory.measurableSet_quantEssentialBoundary`,
  `MeasureTheory.measurableSet_essentialBoundary`.
* `MeasureTheory.IsDoublingMeasureWith.exists_balanced_closedBall_of_mem_quantEssentialBoundary`.
-/

@[expose] public section

open Filter Metric MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section QuantitativeEssentialBoundary

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

private lemma measure_closedBall_lt_top_of_doubling {C : ℝ≥0} {μ : Measure X}
    [IsLocallyFiniteMeasure μ] (h : IsDoublingMeasureWith C μ) (x : X) (r : ℝ) :
    μ (closedBall x r) < ⊤ := by
  rcases μ.finiteAt_nhds x with ⟨s, hs_nhds, hs_lt⟩
  obtain ⟨r₀, hr₀, hsub₀⟩ := nhds_basis_closedBall.mem_iff.mp hs_nhds
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (r / r₀) one_lt_two
  exact ((measure_mono (closedBall_subset_closedBall ((div_lt_iff₀ hr₀).mp hk).le)).trans
    (h.measure_closedBall_two_pow_mul_le k x hr₀)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      ((measure_mono hsub₀).trans_lt hs_lt))

/-- The **quantitative essential boundary** `∂^*_η E` at threshold `η : ℝ≥0∞`: points where both
`E` and its complement have upper closed-ball density strictly exceeding `η`. -/
def quantEssentialBoundary (μ : Measure X) (η : ℝ≥0∞) (E : Set X) : Set X :=
  {x | η < limsup (fun r ↦ μ (E ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) ∧
    η < limsup (fun r ↦ μ (closedBall x r \ E) / μ (closedBall x r)) (𝓝[>] (0 : ℝ))}

/-- Definitional unfolding of `MeasureTheory.quantEssentialBoundary`. -/
theorem quantEssentialBoundary_def (μ : Measure X) (η : ℝ≥0∞) (E : Set X) :
    quantEssentialBoundary μ η E =
      {x | η < limsup (fun r ↦ μ (E ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) ∧
        η < limsup (fun r ↦ μ (closedBall x r \ E) / μ (closedBall x r)) (𝓝[>] (0 : ℝ))} := rfl

/-- Membership characterization of `MeasureTheory.quantEssentialBoundary`. -/
@[simp, grind =]
theorem mem_quantEssentialBoundary_iff {μ : Measure X} {η : ℝ≥0∞} {E : Set X} {x : X} :
    x ∈ quantEssentialBoundary μ η E ↔
      η < limsup (fun r ↦ μ (E ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) ∧
      η < limsup (fun r ↦ μ (closedBall x r \ E) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) := Iff.rfl

/-- Antitonicity of `quantEssentialBoundary` in the density threshold `η`. -/
theorem quantEssentialBoundary_anti (μ : Measure X) {η₁ η₂ : ℝ≥0∞} (hη : η₁ ≤ η₂) (E : Set X) :
    quantEssentialBoundary μ η₂ E ⊆ quantEssentialBoundary μ η₁ E :=
  fun _ hx ↦ ⟨hη.trans_lt hx.1, hη.trans_lt hx.2⟩

/-- Complement symmetry of `quantEssentialBoundary`. -/
@[simp]
theorem quantEssentialBoundary_compl (μ : Measure X) (η : ℝ≥0∞) (E : Set X) :
    quantEssentialBoundary μ η Eᶜ = quantEssentialBoundary μ η E := by
  ext x
  have h1 (r : ℝ) : closedBall x r \ Eᶜ = E ∩ closedBall x r := by ext y; simp [and_comm]
  have h2 (r : ℝ) : Eᶜ ∩ closedBall x r = closedBall x r \ E := by ext y; simp [and_comm]
  simp only [mem_quantEssentialBoundary_iff, h1, h2]; exact and_comm

/-- Almost-everywhere congruence of `quantEssentialBoundary` with respect to `μ`. -/
theorem quantEssentialBoundary_congr_ae {μ : Measure X} (η : ℝ≥0∞) {E₁ E₂ : Set X}
    (h : E₁ =ᵐ[μ] E₂) : quantEssentialBoundary μ η E₁ = quantEssentialBoundary μ η E₂ := by
  have hm₁ (x : X) (r : ℝ) : μ (E₁ ∩ closedBall x r) = μ (E₂ ∩ closedBall x r) :=
    measure_congr (h.inter EventuallyEqSet.rfl)
  have hm₂ (x : X) (r : ℝ) : μ (closedBall x r \ E₁) = μ (closedBall x r \ E₂) :=
    measure_congr (EventuallyEqSet.diff EventuallyEqSet.rfl h)
  ext x; simp only [mem_quantEssentialBoundary_iff, hm₁, hm₂]

/-- **Bridge to `TauCeti.essentialBoundary`:** for a locally finite open-positive measure `μ` and a
null-measurable set `E`, `quantEssentialBoundary μ 0 E` equals `TauCeti.essentialBoundary μ E`. -/
theorem quantEssentialBoundary_zero_eq_essentialBoundary {μ : Measure X}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {E : Set X} (hE : NullMeasurableSet E μ) :
    quantEssentialBoundary μ 0 E = TauCeti.essentialBoundary μ E := by
  ext x; rw [mem_quantEssentialBoundary_iff, TauCeti.mem_essentialBoundary]
  have h0_iff {S : Set X} :
      0 < limsup (fun r ↦ μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) ↔
        x ∉ TauCeti.essentialExterior μ S := by
    rw [TauCeti.mem_essentialExterior, TauCeti.hasDensityAt_iff, pos_iff_ne_zero]
    exact ⟨fun hne htend ↦ hne htend.limsup_eq,
      fun hnot hzero ↦ hnot (tendsto_of_le_liminf_of_limsup_le (by simp) hzero.le)⟩
  have hcompl_eq : (fun r ↦ μ (closedBall x r \ E) / μ (closedBall x r)) =
      fun r ↦ μ (Eᶜ ∩ closedBall x r) / μ (closedBall x r) :=
    funext fun r ↦ by congr 2; ext y; simp [and_comm]
  rw [hcompl_eq, h0_iff, h0_iff, TauCeti.essentialExterior_compl hE, and_comm]

private lemma tendsto_measure_inter_closedBall_seq [OpensMeasurableSpace X] {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) {E : Set X}
    (hE : MeasurableSet E) (x : X) (r₀ : ℝ) :
    Tendsto (fun k : ℕ ↦ μ (E ∩ closedBall x (r₀ + ((k : ℝ) + 1)⁻¹))) atTop
      (𝓝 (μ (E ∩ closedBall x r₀))) := by
  let s : ℕ → Set X := fun k ↦ E ∩ closedBall x (r₀ + ((k : ℝ) + 1)⁻¹)
  have hinter : ⋂ k : ℕ, s k = E ∩ closedBall x r₀ := by
    ext z; simp only [s, mem_iInter, mem_inter_iff, mem_closedBall]
    refine ⟨fun h ↦ ⟨(h 0).1, le_of_forall_pos_le_add fun ε hε ↦ ?_⟩,
      fun ⟨hzE, hzr⟩ k ↦ ⟨hzE, hzr.trans (by
        linarith [inv_pos.mpr (by positivity : (0 : ℝ) < k + 1)])⟩⟩
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    exact (h k).2.trans (by linarith [show ((k : ℝ) + 1)⁻¹ < ε by simpa [one_div] using hk])
  rw [← hinter]
  exact tendsto_measure_iInter_atTop (fun _ ↦ (hE.inter measurableSet_closedBall).nullMeasurableSet)
    (fun _ _ hij ↦ inter_subset_inter_right E (closedBall_subset_closedBall (by gcongr)))
    ⟨0, ((measure_mono (inter_subset_right.trans (closedBall_subset_closedBall (by simp)))).trans_lt
      (hfin x (lt_of_lt_of_le zero_lt_one (le_max_right (r₀ + 1) 1)))).ne⟩

/-- **Upper semicontinuity in the center** of `x ↦ μ (E ∩ closedBall x r)` for every fixed radius
`r : ℝ`, provided closed balls have finite measure. -/
theorem upperSemicontinuous_measure_inter_closedBall [OpensMeasurableSpace X] {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) {E : Set X}
    (hE : MeasurableSet E) (r : ℝ) :
    UpperSemicontinuous fun x : X ↦ μ (E ∩ closedBall x r) := by
  refine upperSemicontinuous_iff.mpr fun x ↦ upperSemicontinuousAt_iff.mpr fun y hy ↦ ?_
  obtain ⟨k, hk⟩ :=
    ((tendsto_measure_inter_closedBall_seq hfin hE x r).eventually (gt_mem_nhds hy)).exists
  filter_upwards [ball_mem_nhds x (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹)] with x' hx'
  have hsub : E ∩ closedBall x' r ⊆ E ∩ closedBall x (r + ((k : ℝ) + 1)⁻¹) := fun z ⟨hzE, hzr⟩ ↦
    ⟨hzE, by rw [mem_closedBall] at hzr ⊢; linarith [dist_triangle z x' x, mem_ball.mp hx']⟩
  exact (measure_mono hsub).trans_lt hk

/-- **Right-continuity in the radius** of `r ↦ μ (E ∩ closedBall x r)` at every `r₀ : ℝ`, provided
closed balls have finite measure. -/
theorem tendsto_measure_inter_closedBall_nhdsGT [OpensMeasurableSpace X] {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) {E : Set X}
    (hE : MeasurableSet E) (x : X) (r₀ : ℝ) :
    Tendsto (fun r ↦ μ (E ∩ closedBall x r)) (𝓝[>] r₀) (𝓝 (μ (E ∩ closedBall x r₀))) := by
  have hmono : Monotone fun r : ℝ ↦ μ (E ∩ closedBall x r) := fun _ _ h ↦
    measure_mono (inter_subset_inter_right E (closedBall_subset_closedBall h))
  refine tendsto_order.mpr ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with r (hr : r₀ < r); exact ha.trans_le (hmono hr.le)
  · obtain ⟨k, hk⟩ :=
      ((tendsto_measure_inter_closedBall_seq hfin hE x r₀).eventually (gt_mem_nhds hb)).exists
    filter_upwards [Ioo_mem_nhdsGT (lt_add_of_pos_right r₀
      (by positivity : (0 : ℝ) < ((k : ℝ) + 1)⁻¹))] with r hr
    exact (hmono hr.2.le).trans_lt hk

private lemma measurable_limsup_closedBall_ratio [OpensMeasurableSpace X] {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) {S : Set X}
    (hS : MeasurableSet S) :
    Measurable fun x : X ↦
      limsup (fun r ↦ μ (S ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) := by
  let q : X → ℝ → ℝ≥0∞ := fun x r ↦ μ (S ∩ closedBall x r) / μ (closedBall x r)
  have hq_meas (r : ℝ) : Measurable (fun x ↦ q x r) :=
    (upperSemicontinuous_measure_inter_closedBall hfin hS r).measurable.div
      (by simpa [univ_inter] using
        (upperSemicontinuous_measure_inter_closedBall hfin MeasurableSet.univ r).measurable)
  have hbasis : (𝓝[>] (0 : ℝ)).HasAntitoneBasis (fun n : ℕ ↦ Ioo (0 : ℝ) (((n : ℝ) + 1)⁻¹)) :=
    { mem_iff' := fun s ↦ by
        rw [(nhdsGT_basis_of_exists_gt ⟨1, zero_lt_one⟩).mem_iff]
        constructor
        · rintro ⟨ε, hε, hsub⟩
          obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
          exact ⟨n, trivial, (Ioo_subset_Ioo_right (by simpa [one_div] using hn.le)).trans hsub⟩
        · rintro ⟨n, -, hsub⟩; exact ⟨((n : ℝ) + 1)⁻¹, by positivity, hsub⟩
      antitone := fun _ _ hij ↦ Ioo_subset_Ioo_right (by gcongr) }
  have heq : (fun x ↦ limsup (q x) (𝓝[>] (0 : ℝ))) =
      fun x ↦ ⨅ n : ℕ, ⨆ (r : ℚ) (_ : (0 : ℝ) < r ∧ (r : ℝ) < ((n : ℝ) + 1)⁻¹), q x r := by
    funext x; rw [hbasis.limsup_eq_iInf_iSup]; simp only [ciInf_unique]
    refine iInf_congr fun n ↦ le_antisymm ?_ (iSup₂_le fun r hr ↦ le_iSup₂_of_le (r : ℝ) hr le_rfl)
    refine iSup₂_le fun r hr ↦ le_of_forall_lt_imp_le_of_dense fun t ht ↦ ?_
    have hpos : 0 < q x r := zero_le.trans_lt ht
    have hB0 : μ (closedBall x r) ≠ 0 := fun h0 ↦ by
      simp [q, measure_mono_null inter_subset_right h0] at hpos
    have hden : Tendsto (fun s ↦ μ (closedBall x s)) (𝓝[>] r) (𝓝 (μ (closedBall x r))) := by
      simpa [univ_inter] using tendsto_measure_inter_closedBall_nhdsGT hfin MeasurableSet.univ x r
    have hrat : Tendsto (q x) (𝓝[>] r) (𝓝 (q x r)) :=
      ENNReal.Tendsto.div (tendsto_measure_inter_closedBall_nhdsGT hfin hS x r) (Or.inr hB0) hden
        (Or.inl (hfin x hr.1).ne)
    obtain ⟨b, hrb, hb_lt⟩ := (nhdsGT_basis_of_exists_gt ⟨r + 1, lt_add_one r⟩).mem_iff.mp
      (hrat.eventually (lt_mem_nhds ht))
    obtain ⟨r', hr'_gt, hr'_lt⟩ := exists_rat_btwn (lt_min hr.2 hrb)
    exact (hb_lt ⟨hr'_gt, hr'_lt.trans_le (min_le_right _ _)⟩).le.trans
      (le_iSup₂_of_le r' ⟨hr.1.trans hr'_gt, hr'_lt.trans_le (min_le_left _ _)⟩ le_rfl)
  rw [heq]
  exact Measurable.iInf fun _ ↦ Measurable.iSup fun r ↦ Measurable.iSup fun _ ↦ hq_meas r

/-- **Borel measurability of `quantEssentialBoundary`:** when closed balls have finite measure,
`quantEssentialBoundary μ η E` is measurable for every measurable set `E` and `η : ℝ≥0∞`. -/
theorem measurableSet_quantEssentialBoundary [OpensMeasurableSpace X] {μ : Measure X}
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) (η : ℝ≥0∞) {E : Set X}
    (hE : MeasurableSet E) : MeasurableSet (quantEssentialBoundary μ η E) := by
  have h2 : Measurable fun x : X ↦
      limsup (fun r ↦ μ (closedBall x r \ E) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) := by
    have heq : (fun x : X ↦
        limsup (fun r ↦ μ (closedBall x r \ E) / μ (closedBall x r)) (𝓝[>] (0 : ℝ))) =
        fun x ↦ limsup (fun r ↦ μ (Eᶜ ∩ closedBall x r) / μ (closedBall x r)) (𝓝[>] (0 : ℝ)) :=
      funext fun x ↦ by congr 1; funext r; congr 2; ext y; simp [and_comm]
    rw [heq]; exact measurable_limsup_closedBall_ratio hfin hE.compl
  exact (measurableSet_lt measurable_const (measurable_limsup_closedBall_ratio hfin hE)).inter
    (measurableSet_lt measurable_const h2)

/-- **Borel measurability of `TauCeti.essentialBoundary`:** for a locally finite open-positive
measure with finite closed balls, `TauCeti.essentialBoundary μ E` is measurable for measurable `E`.
-/
theorem measurableSet_essentialBoundary [OpensMeasurableSpace X] {μ : Measure X}
    [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hfin : ∀ (x : X) {r : ℝ}, 0 < r → μ (closedBall x r) < ⊤) {E : Set X}
    (hE : MeasurableSet E) : MeasurableSet (TauCeti.essentialBoundary μ E) := by
  rw [← quantEssentialBoundary_zero_eq_essentialBoundary hE.nullMeasurableSet]
  exact measurableSet_quantEssentialBoundary hfin 0 hE

/-- **Doubling dyadic density-jump lemma:** for a locally finite open-positive `D`-doubling measure
`μ` (`1 ≤ D`), a measurable set `E`, `x ∈ quantEssentialBoundary μ η E`, and any scale `δ > 0`,
there exists `r ∈ Ioo 0 δ` such that both `E` and `Eᶜ` occupy at least `min η (2 * D)⁻¹ / D` of
`closedBall x r`. -/
theorem IsDoublingMeasureWith.exists_balanced_closedBall_of_mem_quantEssentialBoundary
    [OpensMeasurableSpace X] {D : ℝ≥0} {μ : Measure X} [IsLocallyFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (h_doub : IsDoublingMeasureWith D μ) (hD : 1 ≤ D) {E : Set X}
    (hE : MeasurableSet E) {η : ℝ≥0∞} {x : X}
    (hx : x ∈ quantEssentialBoundary μ η E) {δ : ℝ} (hδ : 0 < δ) :
    ∃ r ∈ Ioo 0 δ,
      min η ((2 * (D : ℝ≥0∞))⁻¹) / (D : ℝ≥0∞) * μ (closedBall x r) ≤
        min (μ (E ∩ closedBall x r)) (μ (closedBall x r \ E)) := by
  set γ : ℝ≥0∞ := min η ((2 * (D : ℝ≥0∞))⁻¹)
  set c₀ : ℝ≥0∞ := γ / (D : ℝ≥0∞)
  have hD_pos : (0 : ℝ≥0∞) < D := ENNReal.coe_pos.mpr (zero_lt_one.trans_le hD)
  have hD_ge1 : (1 : ℝ≥0∞) ≤ D := by exact_mod_cast hD
  have hγ_le_half : γ ≤ (2 : ℝ≥0∞)⁻¹ :=
    (min_le_right _ _).trans (ENNReal.inv_le_inv.mpr (le_mul_of_one_le_right zero_le hD_ge1))
  have hc₀_le_γ : c₀ ≤ γ := by
    dsimp [c₀]; rw [ENNReal.div_le_iff_le_mul (Or.inl hD_pos.ne') (Or.inl ENNReal.coe_ne_top)]
    exact le_mul_of_one_le_right zero_le hD_ge1
  obtain ⟨r₁, hr₁_dens, hr₁_Ioo⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault)
    hx.1).and_eventually (Ioo_mem_nhdsGT hδ)).exists
  obtain ⟨r₂, hr₂_dens, hr₂_Ioo⟩ := ((frequently_lt_of_lt_limsup (by isBoundedDefault)
    hx.2).and_eventually (Ioo_mem_nhdsGT hr₁_Ioo.1)).exists
  let s : ℕ → ℝ := fun j ↦ r₁ / (2 : ℝ) ^ j
  have hs_pos (j : ℕ) : 0 < s j := div_pos hr₁_Ioo.1 (by positivity)
  have hs_lt_δ (j : ℕ) : s j < δ :=
    (div_le_self hr₁_Ioo.1.le (one_le_pow₀ one_le_two)).trans_lt hr₁_Ioo.2
  have hball_ne (r : ℝ) (hr : 0 < r) : μ (closedBall x r) ≠ 0 ∧ μ (closedBall x r) ≠ ⊤ :=
    ⟨((Metric.measure_ball_pos μ x hr).trans_le (measure_mono ball_subset_closedBall)).ne',
      (measure_closedBall_lt_top_of_doubling h_doub x r).ne⟩
  obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (r₁ / r₂) one_lt_two
  have hex_lt : ∃ m : ℕ, s m < r₂ := ⟨N, by
    dsimp [s]; rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ N)]
    linarith [(div_lt_iff₀ hr₂_Ioo.1).mp hN]⟩
  classical
  set m₀ := Nat.find hex_lt
  have hm₀_pos : 0 < m₀ := by
    by_contra h0
    have hm_lt : s m₀ < r₂ := Nat.find_spec hex_lt
    rw [Nat.eq_zero_of_not_pos h0] at hm_lt
    simp only [s, pow_zero, div_one] at hm_lt; exact hm_lt.not_ge hr₂_Ioo.2.le
  set k := m₀ - 1
  have hk_lt : s (k + 1) < r₂ := by
    have : k + 1 = m₀ := Nat.sub_add_cancel hm₀_pos
    rw [this]; exact Nat.find_spec hex_lt
  have hk_le : r₂ ≤ s k := not_lt.mp (Nat.find_min hex_lt (Nat.sub_lt hm₀_pos zero_lt_one))
  have hk_good : c₀ * μ (closedBall x (s k)) ≤ μ (closedBall x (s k) \ E) := by
    have hsk_le : s k ≤ 2 * r₂ := by
      have : s k = 2 * s (k + 1) := by dsimp [s]; rw [pow_succ]; field_simp
      linarith
    have hr₂_mul : η * μ (closedBall x r₂) ≤ μ (closedBall x r₂ \ E) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (hball_ne r₂ hr₂_Ioo.1).1)
        (Or.inl (hball_ne r₂ hr₂_Ioo.1).2)).mp hr₂_dens.le
    calc c₀ * μ (closedBall x (s k))
        ≤ c₀ * ((D : ℝ≥0∞) * μ (closedBall x r₂)) := by
          gcongr; exact (measure_mono (closedBall_subset_closedBall hsk_le)).trans
            (h_doub x hr₂_Ioo.1)
      _ = γ * μ (closedBall x r₂) := by
          rw [← mul_assoc]; dsimp [c₀]; rw [ENNReal.div_mul_cancel hD_pos.ne' ENNReal.coe_ne_top]
      _ ≤ μ (closedBall x r₂ \ E) := (mul_le_mul_left (min_le_left _ _) _).trans hr₂_mul
      _ ≤ μ (closedBall x (s k) \ E) :=
          measure_mono (sdiff_subset_sdiff_left (closedBall_subset_closedBall hk_le))
  have hex_j : ∃ j, c₀ * μ (closedBall x (s j)) ≤ μ (closedBall x (s j) \ E) := ⟨k, hk_good⟩
  set j₀ := Nat.find hex_j
  refine ⟨s j₀, ⟨hs_pos j₀, hs_lt_δ j₀⟩, le_min ?_ (Nat.find_spec hex_j)⟩
  rcases Nat.eq_zero_or_pos j₀ with hj0 | hj_pos
  · rw [hj0]; simp only [s, pow_zero, div_one]
    have hr₁_mul : η * μ (closedBall x r₁) ≤ μ (E ∩ closedBall x r₁) :=
      (ENNReal.le_div_iff_mul_le (Or.inl (hball_ne r₁ hr₁_Ioo.1).1)
        (Or.inl (hball_ne r₁ hr₁_Ioo.1).2)).mp hr₁_dens.le
    exact (mul_le_mul_left (hc₀_le_γ.trans (min_le_left _ _)) _).trans hr₁_mul
  · set m := j₀ - 1
    have hsm_eq : s m = 2 * s j₀ := by
      have hjm : j₀ = m + 1 := (Nat.sub_add_cancel hj_pos).symm
      rw [hjm]; dsimp [s]; rw [pow_succ]; field_simp
    have hcompl_le : μ (closedBall x (s j₀) \ E) ≤ (2 : ℝ≥0∞)⁻¹ * μ (closedBall x (s j₀)) := by
      calc μ (closedBall x (s j₀) \ E)
          ≤ μ (closedBall x (s m) \ E) := measure_mono (sdiff_subset_sdiff_left
            (closedBall_subset_closedBall (by rw [hsm_eq]; linarith [hs_pos j₀])))
        _ ≤ c₀ * μ (closedBall x (s m)) :=
            (not_le.mp (Nat.find_min hex_j (Nat.sub_lt hj_pos zero_lt_one))).le
        _ ≤ c₀ * ((D : ℝ≥0∞) * μ (closedBall x (s j₀))) := by
            gcongr; rw [hsm_eq]; exact h_doub x (hs_pos j₀)
        _ = γ * μ (closedBall x (s j₀)) := by
            rw [← mul_assoc]; dsimp [c₀]; rw [ENNReal.div_mul_cancel hD_pos.ne' ENNReal.coe_ne_top]
        _ ≤ (2 : ℝ≥0∞)⁻¹ * μ (closedBall x (s j₀)) := mul_le_mul_left hγ_le_half _
    have hsplit : μ (E ∩ closedBall x (s j₀)) + μ (closedBall x (s j₀) \ E) =
        μ (closedBall x (s j₀)) := by
      have hdisj : Disjoint (E ∩ closedBall x (s j₀)) (closedBall x (s j₀) \ E) :=
        disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.1
      rw [← measure_union hdisj (measurableSet_closedBall.diff hE),
        show (E ∩ closedBall x (s j₀)) ∪ (closedBall x (s j₀) \ E) = closedBall x (s j₀) by
          ext y; simp; tauto]
    have hE_ge : (2 : ℝ≥0∞)⁻¹ * μ (closedBall x (s j₀)) ≤ μ (E ∩ closedBall x (s j₀)) := by
      refine (ENNReal.add_le_add_iff_right
        (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr two_ne_zero) (hball_ne _ (hs_pos j₀)).2)).mp ?_
      calc (2 : ℝ≥0∞)⁻¹ * μ (closedBall x (s j₀)) + (2 : ℝ≥0∞)⁻¹ * μ (closedBall x (s j₀))
          = μ (closedBall x (s j₀)) := by rw [← add_mul, ← one_div, ENNReal.add_halves 1, one_mul]
        _ = μ (E ∩ closedBall x (s j₀)) + μ (closedBall x (s j₀) \ E) := hsplit.symm
        _ ≤ μ (E ∩ closedBall x (s j₀)) + (2 : ℝ≥0∞)⁻¹ * μ (closedBall x (s j₀)) :=
            add_le_add_right hcompl_le _
    exact (mul_le_mul_left (hc₀_le_γ.trans hγ_le_half) _).trans hE_ge

end QuantitativeEssentialBoundary

end MeasureTheory
