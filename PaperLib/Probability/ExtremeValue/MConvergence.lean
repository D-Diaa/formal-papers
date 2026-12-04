module

public import PaperLib.Topology.MetricSpace.Enlargement
public import PaperLib.Probability.RandomMeasure.VagueConvergence
public import PaperLib.Probability.FunctionalLimit.ConvergenceModes
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# M-Convergence of Measures Off Closed Subsets

This module develops Lindskog–Resnick–Roy `M`-convergence (`MeasureTheory.TendstoM`) of Borel
measures on metric and extended-metric spaces outside a closed forbidden set `C`, together with
explicit Lipschitz cutoff bumps, Portmanteau semicontinuity and continuity-set theorems,
compatibility with vague convergence on `↥Cᶜ` (and equivalence in the compact case), the
continuous mapping theorem under preimage separation, and concrete Dirac witnesses on `ℝ`.

## Main declarations

* `MeasureTheory.TendstoM`, `tendstoM_def`, `tendstoM_iff`, `tendstoM_const`,
  `TendstoM.comp_tendsto`, `TendstoM.mono_left`, `TendstoM.mono_set`,
  `TendstoM.finite_measure_of_isBoundedAway`,
  `TendstoM.eventually_finite_measure_of_isBoundedAway`, `TendstoM.integrable`,
  `TendstoM.eventually_integrable`: definition and structural API.
* `MeasureTheory.infDistCutoff` and its boundedness, Lipschitz, continuity, and support API.
* `TendstoM.limsup_measure_le_of_isClosed`, `TendstoM.le_liminf_measure_of_isOpen`,
  `TendstoM.tendsto_measure_of_null_frontier`, `TendstoM.tendsto_measureReal_of_null_frontier`:
  Portmanteau theorems off `C`.
* `TendstoM.tendstoVaguely_comap_compl`, `TendstoM.isLocallyFiniteMeasure_comap_compl`,
  `TendstoM.tendsto_locallyFiniteMeasure_comap_compl`,
  `tendstoM_iff_tendstoVaguely_comap_compl_of_compactSpace`: vague compatibility on `↥Cᶜ`.
* `TendstoM.map_of_continuous`, `tendstoM_dirac_one_add_inv_real`,
  `tendstoM_dirac_inv_zero_real`, `not_tendstoM_dirac_nat_zero_real`: mapping theorem and `ℝ`
  witnesses.
-/

noncomputable section

public section

namespace MeasureTheory

open Metric Filter Topology Set ENNReal
open scoped ENNReal NNReal Topology CompactlySupported

/-! ### Definition and structural API for `M`-convergence -/

section Basic

variable {X ι κ : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]

/-- Lindskog–Resnick–Roy `M`-convergence of a family of measures `μs` to `μ` along a filter `l`
outside a subset `C`: `μ` and eventually `μs i` assign finite mass to every closed set bounded away
from `C`, and `∫ f ∂μs i → ∫ f ∂μ` for every bounded continuous `f : X → ℝ` whose support is
bounded away from `C`. -/
def TendstoM (C : Set X) (μs : ι → Measure X) (l : Filter ι) (μ : Measure X) : Prop :=
  (∀ F : Set X, IsClosed F → IsBoundedAway F C → μ F < ⊤) ∧
    (∀ᶠ i in l, ∀ F : Set X, IsClosed F → IsBoundedAway F C → μs i F < ⊤) ∧
    ∀ f : X → ℝ, Continuous f → Bornology.IsBounded (Set.range f) →
      IsBoundedAway (Function.support f) C →
      Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))

/-- Definitional unfolding of `MeasureTheory.TendstoM`. -/
theorem tendstoM_def {C : Set X} {μs : ι → Measure X} {l : Filter ι} {μ : Measure X} :
    TendstoM C μs l μ =
      ((∀ F : Set X, IsClosed F → IsBoundedAway F C → μ F < ⊤) ∧
        (∀ᶠ i in l, ∀ F : Set X, IsClosed F → IsBoundedAway F C → μs i F < ⊤) ∧
        ∀ f : X → ℝ, Continuous f → Bornology.IsBounded (Set.range f) →
          IsBoundedAway (Function.support f) C →
          Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ))) := by rfl

/-- Characterization of `MeasureTheory.TendstoM`. -/
theorem tendstoM_iff {C : Set X} {μs : ι → Measure X} {l : Filter ι} {μ : Measure X} :
    TendstoM C μs l μ ↔
      (∀ F : Set X, IsClosed F → IsBoundedAway F C → μ F < ⊤) ∧
        (∀ᶠ i in l, ∀ F : Set X, IsClosed F → IsBoundedAway F C → μs i F < ⊤) ∧
        ∀ f : X → ℝ, Continuous f → Bornology.IsBounded (Set.range f) →
          IsBoundedAway (Function.support f) C →
          Tendsto (fun i ↦ ∫ x, f x ∂μs i) l (𝓝 (∫ x, f x ∂μ)) := by rfl

/-- Any constant family of a measure finite on closed sets bounded away from `C` converges in
`TendstoM C` to itself along any filter. -/
theorem tendstoM_const {C : Set X} (μ : Measure X)
    (hμ : ∀ F : Set X, IsClosed F → IsBoundedAway F C → μ F < ⊤) (l : Filter ι) :
    TendstoM C (fun _ ↦ μ) l μ :=
  ⟨hμ, Eventually.of_forall fun _ ↦ hμ, fun _ _ _ _ ↦ tendsto_const_nhds⟩

/-- `M`-convergence is preserved under precomposition with a map tending to the base filter. -/
theorem TendstoM.comp_tendsto {C : Set X} {μs : ι → Measure X} {l : Filter ι} {l' : Filter κ}
    {μ : Measure X} {u : κ → ι} (h : TendstoM C μs l μ) (hu : Tendsto u l' l) :
    TendstoM C (fun k ↦ μs (u k)) l' μ :=
  ⟨h.1, hu.eventually h.2.1, fun f hf hbdd hsupp ↦ (h.2.2 f hf hbdd hsupp).comp hu⟩

/-- `M`-convergence is antitone in the filter argument. -/
theorem TendstoM.mono_left {C : Set X} {μs : ι → Measure X} {l₁ l₂ : Filter ι} {μ : Measure X}
    (h : TendstoM C μs l₂ μ) (hl : l₁ ≤ l₂) : TendstoM C μs l₁ μ :=
  h.comp_tendsto (tendsto_id'.2 hl)

/-- Enlarging the forbidden set `C` weakens `TendstoM`. -/
theorem TendstoM.mono_set {C₁ C₂ : Set X} {μs : ι → Measure X} {l : Filter ι} {μ : Measure X}
    (h : TendstoM C₁ μs l μ) (hC : C₁ ⊆ C₂) : TendstoM C₂ μs l μ :=
  ⟨fun F hFc hF ↦ h.1 F hFc (hF.mono Subset.rfl hC),
    h.2.1.mono fun _ hi F hFc hF ↦ hi F hFc (hF.mono Subset.rfl hC),
    fun f hf hbdd hsupp ↦ h.2.2 f hf hbdd (hsupp.mono Subset.rfl hC)⟩

/-- Any subset `A` bounded away from `C` has finite `μ`-measure under `TendstoM C μs l μ`. -/
theorem TendstoM.finite_measure_of_isBoundedAway {C : Set X} {μs : ι → Measure X}
    {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {A : Set X}
    (hA : IsBoundedAway A C) : μ A < ⊤ :=
  (measure_mono subset_closure).trans_lt
    (h.1 (closure A) isClosed_closure (isBoundedAway_closure_left.mpr hA))

/-- Any subset `A` bounded away from `C` eventually has finite `μs i`-measure along `l`. -/
theorem TendstoM.eventually_finite_measure_of_isBoundedAway {C : Set X} {μs : ι → Measure X}
    {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {A : Set X}
    (hA : IsBoundedAway A C) : ∀ᶠ i in l, μs i A < ⊤ :=
  h.2.1.mono fun _ hi ↦ (measure_mono subset_closure).trans_lt
    (hi (closure A) isClosed_closure (isBoundedAway_closure_left.mpr hA))

private lemma integrable_of_continuous_of_isBounded_of_isClosed_lt_top
    [OpensMeasurableSpace X] {ν : Measure X} {f : X → ℝ} {F : Set X}
    (hf : Continuous f) (hbdd : Bornology.IsBounded (Set.range f))
    (hFc : IsClosed F) (hsupp : Function.support f ⊆ F) (hν : ν F < ⊤) :
    Integrable f ν := by
  obtain ⟨M, hM⟩ := hbdd.exists_norm_le
  refine (integrableOn_const (C := max M 0) (hs := hν.ne)).integrable_indicator
    hFc.measurableSet |>.mono' hf.measurable.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ F
  · simp only [hx, indicator_of_mem]
    exact (hM (f x) (mem_range_self x)).trans (le_max_left M 0)
  · simp [hx, Function.notMem_support.mp fun hm ↦ hx (hsupp hm)]

/-- A bounded continuous function whose support is bounded away from `C` is `μ`-integrable. -/
theorem TendstoM.integrable [OpensMeasurableSpace X] {C : Set X} {μs : ι → Measure X}
    {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {f : X → ℝ}
    (hf : Continuous f) (hbdd : Bornology.IsBounded (Set.range f))
    (hsupp : IsBoundedAway (Function.support f) C) : Integrable f μ :=
  integrable_of_continuous_of_isBounded_of_isClosed_lt_top hf hbdd (isClosed_tsupport f)
    (subset_tsupport f) (h.finite_measure_of_isBoundedAway (isBoundedAway_closure_left.mpr hsupp))

/-- A bounded continuous function whose support is bounded away from `C` is eventually
`μs i`-integrable along `l`. -/
theorem TendstoM.eventually_integrable [OpensMeasurableSpace X] {C : Set X}
    {μs : ι → Measure X} {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {f : X → ℝ}
    (hf : Continuous f) (hbdd : Bornology.IsBounded (Set.range f))
    (hsupp : IsBoundedAway (Function.support f) C) : ∀ᶠ i in l, Integrable f (μs i) :=
  (h.eventually_finite_measure_of_isBoundedAway
    (isBoundedAway_closure_left.mpr hsupp)).mono fun _ hi ↦
      integrable_of_continuous_of_isBounded_of_isClosed_lt_top hf hbdd (isClosed_tsupport f)
        (subset_tsupport f) hi

end Basic

/-! ### Explicit Lipschitz cutoffs and the Portmanteau theorem for `M`-convergence -/

section Cutoff

variable {X : Type*} [PseudoMetricSpace X]

/-- Explicit continuous Lipschitz cutoff bump `max 0 (1 - ε⁻¹ * infDist x F)` equal to `1` on
`F` and supported in `thickening ε F ⊆ cthickening ε F` when `F` is nonempty and `ε > 0`. -/
def infDistCutoff (ε : ℝ) (F : Set X) (x : X) : ℝ := max 0 (1 - ε⁻¹ * infDist x F)

/-- Definitional unfolding of `MeasureTheory.infDistCutoff`. -/
theorem infDistCutoff_def (ε : ℝ) (F : Set X) :
    infDistCutoff ε F = fun x : X ↦ max 0 (1 - ε⁻¹ * infDist x F) := by rfl

/-- Application formula for `MeasureTheory.infDistCutoff`. -/
@[simp] theorem infDistCutoff_apply (ε : ℝ) (F : Set X) (x : X) :
    infDistCutoff ε F x = max 0 (1 - ε⁻¹ * infDist x F) := by rfl

/-- `infDistCutoff` is everywhere nonnegative. -/
theorem infDistCutoff_nonneg (ε : ℝ) (F : Set X) (x : X) : 0 ≤ infDistCutoff ε F x :=
  le_max_left _ _

/-- For `0 ≤ ε`, `infDistCutoff ε F x ≤ 1`. -/
theorem infDistCutoff_le_one {ε : ℝ} (hε : 0 ≤ ε) (F : Set X) (x : X) : infDistCutoff ε F x ≤ 1 :=
  max_le zero_le_one <| by
    linarith [mul_nonneg (inv_nonneg.mpr hε) (infDist_nonneg (x := x) (s := F))]

/-- For `0 ≤ ε`, `infDistCutoff ε F x ∈ Icc 0 1`. -/
theorem infDistCutoff_mem_Icc {ε : ℝ} (hε : 0 ≤ ε) (F : Set X) (x : X) :
    infDistCutoff ε F x ∈ Icc (0 : ℝ) 1 := ⟨infDistCutoff_nonneg ε F x, infDistCutoff_le_one hε F x⟩

/-- For `0 ≤ ε`, the range of `infDistCutoff ε F` is bounded. -/
theorem isBounded_range_infDistCutoff {ε : ℝ} (hε : 0 ≤ ε) (F : Set X) :
    Bornology.IsBounded (Set.range (infDistCutoff ε F)) :=
  isCompact_Icc.isBounded.subset (range_subset_iff.mpr (infDistCutoff_mem_Icc hε F))

/-- At every point of `F`, `infDistCutoff ε F x = 1`. -/
theorem infDistCutoff_eq_one_of_mem {ε : ℝ} {F : Set X} {x : X} (hx : x ∈ F) :
    infDistCutoff ε F x = 1 := by simp [infDist_zero_of_mem hx]

/-- `infDistCutoff ε F` is `Real.toNNReal ε⁻¹`-Lipschitz for `0 ≤ ε`. -/
theorem lipschitzWith_infDistCutoff {ε : ℝ} (hε : 0 ≤ ε) (F : Set X) :
    LipschitzWith (Real.toNNReal ε⁻¹) (infDistCutoff ε F) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h1 : |infDistCutoff ε F x - infDistCutoff ε F y| ≤ ε⁻¹ * |infDist x F - infDist y F| :=
    (abs_max_sub_max_le_max (0 : ℝ) (1 - ε⁻¹ * infDist x F) 0
      (1 - ε⁻¹ * infDist y F)).trans_eq (by
        rw [sub_self, abs_zero, max_eq_right (abs_nonneg _), show (1 - ε⁻¹ * infDist x F) -
          (1 - ε⁻¹ * infDist y F) = -(ε⁻¹ * (infDist x F - infDist y F)) by ring, abs_neg,
          abs_mul, abs_of_nonneg (inv_nonneg.mpr hε)])
  have h2 : |infDist x F - infDist y F| ≤ dist x y := abs_sub_le_iff.mpr
    ⟨by linarith [infDist_le_infDist_add_dist (x := x) (y := y) (s := F)],
     by rw [dist_comm]; linarith [infDist_le_infDist_add_dist (x := y) (y := x) (s := F)]⟩
  rw [Real.dist_eq, Real.coe_toNNReal _ (inv_nonneg.mpr hε)]
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hε))

/-- `infDistCutoff ε F` is continuous for every `ε ≥ 0`. -/
theorem continuous_infDistCutoff {ε : ℝ} (hε : 0 ≤ ε) (F : Set X) :
    Continuous (infDistCutoff ε F) := (lipschitzWith_infDistCutoff hε F).continuous

/-- For nonempty `F` and `ε > 0`, `Function.support (infDistCutoff ε F) ⊆ thickening ε F`. -/
theorem support_infDistCutoff_subset_thickening {ε : ℝ} (hε : 0 < ε) {F : Set X}
    (hF : F.Nonempty) : Function.support (infDistCutoff ε F) ⊆ thickening ε F := fun x hx ↦ by
  rw [Function.mem_support, infDistCutoff_apply] at hx
  have hpos : 0 < 1 - ε⁻¹ * infDist x F := lt_of_not_ge fun hle ↦ hx (max_eq_left hle)
  have hmul := mul_lt_mul_of_pos_left (sub_pos.mp hpos) hε
  rw [← mul_assoc, mul_inv_cancel₀ hε.ne', one_mul, mul_one] at hmul
  exact (mem_thickening_iff_infDist_lt hF).mpr hmul

/-- For nonempty `F` and `ε > 0`, `Function.support (infDistCutoff ε F) ⊆ cthickening ε F`. -/
theorem support_infDistCutoff_subset_cthickening {ε : ℝ} (hε : 0 < ε) {F : Set X}
    (hF : F.Nonempty) : Function.support (infDistCutoff ε F) ⊆ cthickening ε F :=
  (support_infDistCutoff_subset_thickening hε hF).trans (thickening_subset_cthickening ε F)

end Cutoff

section Portmanteau

/-- If `F` is bounded away from `C`, there is a positive radius `δ` such that `cthickening ε F`
remains bounded away from `C` for every `ε ≤ δ`. -/
theorem exists_pos_isBoundedAway_cthickening {X : Type*} [PseudoEMetricSpace X] {F C : Set X}
    (hFC : IsBoundedAway F C) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, ε ≤ δ → IsBoundedAway (cthickening ε F) C := by
  obtain ⟨δ, hδ, hdisj⟩ := isBoundedAway_iff_disjoint_cthickening_both.mp hFC
  exact ⟨δ, hδ, fun ε hε ↦ isBoundedAway_of_subset_compl_cthickening hδ
    ((cthickening_mono hε F).trans (subset_compl_iff_disjoint_right.mpr hdisj))⟩

private lemma measure_le_ofReal_integral_of_ge_indicator {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {S : Set X} (hSm : MeasurableSet S) {g : X → ℝ} (hg_int : Integrable g ν)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_one : ∀ x ∈ S, g x = 1) :
    ν S ≤ ENNReal.ofReal (∫ x, g x ∂ν) := by
  rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
    ← lintegral_indicator_one hSm]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ S <;> simp [hx, hg_one]

private lemma ofReal_integral_le_measure_of_support_subset {X : Type*} [MeasurableSpace X]
    {ν : Measure X} {S : Set X} (hSm : MeasurableSet S) {g : X → ℝ} (hg_int : Integrable g ν)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_le : ∀ x, g x ≤ 1) (hsupp : Function.support g ⊆ S) :
    ENNReal.ofReal (∫ x, g x ∂ν) ≤ ν S := by
  rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn),
    ← lintegral_indicator_one hSm]
  refine lintegral_mono fun x ↦ ?_
  by_cases hx : x ∈ S
  · simpa [hx] using ENNReal.ofReal_le_one.mpr (hg_le x)
  · simp [hx, Function.notMem_support.mp fun hm ↦ hx (hsupp hm)]

/-- **Portmanteau closed-set upper bound** for `M`-convergence: if `F` is closed and bounded away
from `C`, then `l.limsup (fun i ↦ μs i F) ≤ μ F`. -/
theorem TendstoM.limsup_measure_le_of_isClosed {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} {μs : ι → Measure X}
    {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {F : Set X}
    (hFc : IsClosed F) (hFC : IsBoundedAway F C) :
    l.limsup (fun i ↦ μs i F) ≤ μ F := by
  rcases l.eq_or_neBot with rfl | _; · simp
  rcases F.eq_empty_or_nonempty with rfl | hF; · simp
  obtain ⟨δ, hδ, hδ_away⟩ := exists_pos_isBoundedAway_cthickening hFC
  have hstep : ∀ ε ∈ Ioo 0 δ, l.limsup (fun i ↦ μs i F) ≤ μ (cthickening ε F) := by
    intro ε hε
    let g := infDistCutoff ε F
    have hgc := continuous_infDistCutoff hε.1.le F
    have hgb := isBounded_range_infDistCutoff hε.1.le F
    have hgs : IsBoundedAway (Function.support g) C :=
      (hδ_away ε hε.2.le).mono (support_infDistCutoff_subset_cthickening hε.1 hF) Subset.rfl
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (h.2.2 g hgc hgb hgs)
    have hev : ∀ᶠ i in l, μs i F ≤ ENNReal.ofReal (∫ x, g x ∂μs i) := by
      filter_upwards [h.eventually_integrable hgc hgb hgs] with i hi
      exact measure_le_ofReal_integral_of_ge_indicator hFc.measurableSet hi
        (infDistCutoff_nonneg ε F) (fun _ hx ↦ infDistCutoff_eq_one_of_mem hx)
    have hμ_le := ofReal_integral_le_measure_of_support_subset isClosed_cthickening.measurableSet
      (h.integrable hgc hgb hgs) (infDistCutoff_nonneg ε F) (infDistCutoff_le_one hε.1.le F)
      (support_infDistCutoff_subset_cthickening hε.1 hF)
    exact (limsup_le_limsup hev).trans (hlim.limsup_eq.le.trans hμ_le)
  let μ₀ : Measure X := μ.restrict (cthickening δ F)
  have : IsFiniteMeasure μ₀ :=
    ⟨by simpa [μ₀] using h.1 (cthickening δ F) isClosed_cthickening (hδ_away δ le_rfl)⟩
  have hcthick : Tendsto (fun ε : ℝ ↦ μ (cthickening ε F)) (𝓝[>] 0) (𝓝 (μ F)) := by
    have ht := Metric.tendsto_measure_cthickening_closure μ₀ F
    rw [hFc.closure_eq, show μ₀ F = μ F from by
      rw [Measure.restrict_apply hFc.measurableSet, inter_eq_left.mpr (self_subset_cthickening F)]]
      at ht
    refine ht.congr' (eventually_of_mem (Ioo_mem_nhdsGT hδ) fun ε hε ↦ ?_)
    rw [Measure.restrict_apply isClosed_cthickening.measurableSet,
      inter_eq_left.mpr (cthickening_mono hε.2.le F)]
  exact ge_of_tendsto hcthick (eventually_of_mem (Ioo_mem_nhdsGT hδ) hstep)

/-- **Portmanteau open-set lower bound** for `M`-convergence: if `U` is open and bounded away from
`C`, then `μ U ≤ l.liminf (fun i ↦ μs i U)`. -/
theorem TendstoM.le_liminf_measure_of_isOpen {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} {μs : ι → Measure X}
    {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {U : Set X}
    (hUo : IsOpen U) (hUC : IsBoundedAway U C) :
    μ U ≤ l.liminf (fun i ↦ μs i U) := by
  rcases l.eq_or_neBot with rfl | _; · simp
  rcases Set.eq_empty_or_nonempty Uᶜ with hUc | hUc
  · obtain rfl := compl_empty_iff.mp hUc
    have hfb : Bornology.IsBounded (Set.range fun _ : X ↦ (1 : ℝ)) :=
      (isCompact_singleton (x := (1 : ℝ))).isBounded.subset (range_subset_iff.mpr fun _ ↦ rfl)
    have hlim := (ENNReal.continuous_ofReal.tendsto _).comp
      (h.2.2 (fun _ ↦ 1) continuous_const hfb (hUC.mono (subset_univ _) Subset.rfl))
    have hint (ν : Measure X) (hν : ν univ < ⊤) : ENNReal.ofReal (∫ _, (1 : ℝ) ∂ν) = ν univ := by
      rw [integral_const, smul_eq_mul, mul_one]; exact ENNReal.ofReal_toReal hν.ne
    rw [← hint μ (h.finite_measure_of_isBoundedAway hUC)]
    refine hlim.liminf_eq.symm.le.trans (liminf_le_liminf ?_)
    filter_upwards [h.eventually_finite_measure_of_isBoundedAway hUC] with i hi
    exact (hint (μs i) hi).le
  · have hstep : ∀ ε : ℝ, 0 < ε → μ (innerShrinkage ε U) ≤ l.liminf (fun i ↦ μs i U) := by
      intro ε hε
      let g : X → ℝ := fun x ↦ 1 - infDistCutoff ε Uᶜ x
      have hgc : Continuous g := continuous_const.sub (continuous_infDistCutoff hε.le Uᶜ)
      have hgnn (x : X) : 0 ≤ g x := sub_nonneg.mpr (infDistCutoff_le_one hε.le Uᶜ x)
      have hgle (x : X) : g x ≤ 1 := sub_le_self 1 (infDistCutoff_nonneg ε Uᶜ x)
      have hgb : Bornology.IsBounded (Set.range g) :=
        isCompact_Icc.isBounded.subset (range_subset_iff.mpr fun x ↦ ⟨hgnn x, hgle x⟩)
      have hgU : Function.support g ⊆ U := fun x hx ↦ by
        by_contra hxU
        exact hx (by dsimp only [g]; rw [infDistCutoff_eq_one_of_mem (hxU : x ∈ Uᶜ), sub_self])
      have hgs : IsBoundedAway (Function.support g) C := hUC.mono hgU Subset.rfl
      have hμ_shrink : μ (innerShrinkage ε U) ≤ ENNReal.ofReal (∫ x, g x ∂μ) := by
        refine measure_le_ofReal_integral_of_ge_indicator
          (isOpen_innerShrinkage ε U).measurableSet (h.integrable hgc hgb hgs) hgnn fun x hx ↦ ?_
        have hlt := mul_lt_mul_of_pos_left
          ((mem_innerShrinkage_iff_lt_infDist hUc hε.le).mp hx) (inv_pos.mpr hε)
        rw [inv_mul_cancel₀ hε.ne'] at hlt
        dsimp only [g]; rw [infDistCutoff_apply, max_eq_left (by linarith), sub_zero]
      have hlim := (ENNReal.continuous_ofReal.tendsto _).comp (h.2.2 g hgc hgb hgs)
      have hev : ∀ᶠ i in l, ENNReal.ofReal (∫ x, g x ∂μs i) ≤ μs i U := by
        filter_upwards [h.eventually_integrable hgc hgb hgs] with i hi
        exact ofReal_integral_le_measure_of_support_subset hUo.measurableSet hi hgnn hgle hgU
      exact hμ_shrink.trans (hlim.liminf_eq.symm.le.trans (liminf_le_liminf hev))
    have ht := tendsto_measure_innerShrinkage_interior μ U
    rw [hUo.interior_eq] at ht
    exact le_of_tendsto ht (eventually_nhdsWithin_of_forall fun _ hε ↦ hstep _ hε)

/-- **Portmanteau continuity-set convergence** for `M`-convergence: if `B` is bounded away from
`C` and `μ (frontier B) = 0`, then `μs i B → μ B` along `l`. -/
theorem TendstoM.tendsto_measure_of_null_frontier {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} {μs : ι → Measure X}
    {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {B : Set X}
    (hBC : IsBoundedAway B C) (hfront : μ (frontier B) = 0) :
    Tendsto (fun i ↦ μs i B) l (𝓝 (μ B)) := by
  rcases l.eq_or_neBot with rfl | _; · exact tendsto_bot
  classical
  have hcl_eq : μ (closure B) = μ B := le_antisymm
    (by rw [closure_eq_self_union_frontier]
        exact (measure_union_le B (frontier B)).trans (by simp [hfront]))
    (measure_mono subset_closure)
  have hint_eq : μ (interior B) = μ B := le_antisymm (measure_mono interior_subset)
    ((measure_mono fun x hx ↦
      if hxi : x ∈ interior B then Or.inl hxi else Or.inr ⟨subset_closure hx, hxi⟩).trans
      ((measure_union_le (interior B) (frontier B)).trans (by simp [hfront])))
  have hsup : l.limsup (fun i ↦ μs i B) ≤ μ B :=
    ((limsup_le_limsup (Eventually.of_forall fun i ↦ measure_mono (μ := μs i) subset_closure)).trans
      (h.limsup_measure_le_of_isClosed isClosed_closure
        (isBoundedAway_closure_left.mpr hBC))).trans_eq hcl_eq
  have hinf : μ B ≤ l.liminf (fun i ↦ μs i B) := hint_eq.symm.le.trans
    ((h.le_liminf_measure_of_isOpen isOpen_interior (hBC.mono interior_subset Subset.rfl)).trans
      (liminf_le_liminf (Eventually.of_forall fun i ↦ measure_mono (μ := μs i) interior_subset)))
  exact tendsto_of_le_liminf_of_limsup_le hinf hsup

/-- Real-valued Portmanteau continuity-set convergence under `M`-convergence. -/
theorem TendstoM.tendsto_measureReal_of_null_frontier {X ι : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} {μs : ι → Measure X}
    {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) {B : Set X}
    (hBC : IsBoundedAway B C) (hfront : μ (frontier B) = 0) :
    Tendsto (fun i ↦ (μs i).real B) l (𝓝 (μ.real B)) :=
  (ENNReal.tendsto_toReal (h.finite_measure_of_isBoundedAway hBC).ne).comp
    (h.tendsto_measure_of_null_frontier hBC hfront)

end Portmanteau

/-! ### Compatibility and compact equivalence with vague convergence on `↥Cᶜ` -/

section VagueCompatibility

private noncomputable def extendComplZero {X : Type*} [TopologicalSpace X] (C : Set X)
    (f : C_c(↥(Cᶜ : Set X), ℝ)) : X → ℝ :=
  Function.extend (Subtype.val : ↥(Cᶜ : Set X) → X) f (fun _ ↦ 0)

private lemma extendComplZero_apply_subtype {X : Type*} [TopologicalSpace X] {C : Set X}
    (f : C_c(↥(Cᶜ : Set X), ℝ)) (y : ↥(Cᶜ : Set X)) : extendComplZero C f y.1 = f y :=
  Subtype.val_injective.extend_apply f (fun _ ↦ 0) y

private lemma extendComplZero_apply_mem {X : Type*} [TopologicalSpace X] {C : Set X}
    (f : C_c(↥(Cᶜ : Set X), ℝ)) {x : X} (hx : x ∈ C) : extendComplZero C f x = 0 :=
  Function.extend_apply' f (fun _ ↦ 0) x fun ⟨y, hy⟩ ↦ y.2 (hy.symm ▸ hx)

private lemma continuous_extendComplZero {X : Type*} [PseudoEMetricSpace X] {C : Set X}
    (hC : IsClosed C) (f : C_c(↥(Cᶜ : Set X), ℝ)) : Continuous (extendComplZero C f) := by
  classical
  let K : Set X := Subtype.val '' tsupport f
  have hdisj : Disjoint K C := disjoint_left.mpr fun _ ⟨y, _, hy⟩ hxC ↦ y.2 (hy.symm ▸ hxC)
  have hcl_disj : Disjoint (closure K) C := (isBoundedAway_closure_left.mpr
    ((f.hasCompactSupport.image continuous_subtype_val).isBoundedAway_of_isClosed_disjoint
      hC hdisj)).disjoint
  have hcov : Cᶜ ∪ (closure K)ᶜ = univ := by
    rw [← compl_inter, compl_univ_iff, inter_comm]; exact hcl_disj.inter_eq
  have h1 : ContinuousOn (extendComplZero C f) Cᶜ := by
    rw [continuousOn_iff_continuous_domRestrict,
      show (Cᶜ : Set X).domRestrict (extendComplZero C f) = ⇑f from
        funext fun y ↦ extendComplZero_apply_subtype f y]
    exact f.continuous
  have h2 : ContinuousOn (extendComplZero C f) (closure K)ᶜ :=
    continuousOn_const (c := (0 : ℝ)) |>.congr fun x hx ↦
      if hxC : x ∈ C then extendComplZero_apply_mem f hxC else by
        rw [extendComplZero_apply_subtype f ⟨x, hxC⟩, image_eq_zero_of_notMem_tsupport
          fun hm ↦ hx (subset_closure ⟨⟨x, hxC⟩, hm, rfl⟩)]
  rw [← continuousOn_univ, ← hcov]
  exact h1.union_of_isOpen h2 hC.isOpen_compl isClosed_closure.isOpen_compl

private lemma isBounded_range_extendComplZero {X : Type*} [TopologicalSpace X] {C : Set X}
    (f : C_c(↥(Cᶜ : Set X), ℝ)) : Bornology.IsBounded (Set.range (extendComplZero C f)) := by
  refine (isBounded_closedBall : Bornology.IsBounded
    (closedBall (0 : ℝ) ‖f.toBoundedContinuousFunction‖)).subset (range_subset_iff.mpr fun x ↦ ?_)
  rw [mem_closedBall, dist_zero_right]
  by_cases hx : x ∈ C
  · rw [extendComplZero_apply_mem f hx, norm_zero]; exact norm_nonneg _
  · rw [extendComplZero_apply_subtype f ⟨x, hx⟩]
    exact f.toBoundedContinuousFunction.norm_coe_le_norm ⟨x, hx⟩

private lemma isBoundedAway_support_extendComplZero {X : Type*} [PseudoEMetricSpace X]
    {C : Set X} (hC : IsClosed C) (f : C_c(↥(Cᶜ : Set X), ℝ)) :
    IsBoundedAway (Function.support (extendComplZero C f)) C := by
  refine ((f.hasCompactSupport.image continuous_subtype_val).isBoundedAway_of_isClosed_disjoint hC
    (disjoint_left.mpr fun _ ⟨y, _, hy⟩ hxC ↦ y.2 (hy.symm ▸ hxC))).mono (fun x hx ↦ ?_) Subset.rfl
  rw [Function.mem_support] at hx
  have hxC : x ∉ C := fun hxC' ↦ hx (extendComplZero_apply_mem f hxC')
  refine ⟨⟨x, hxC⟩, subset_tsupport f ?_, rfl⟩
  rw [Function.mem_support, ← extendComplZero_apply_subtype f ⟨x, hxC⟩]; exact hx

private lemma integral_comap_subtype_eq_extendComplZero {X : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} (hC : IsClosed C)
    (ν : Measure X) (f : C_c(↥(Cᶜ : Set X), ℝ)) :
    ∫ y, f y ∂(ν.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) = ∫ x, extendComplZero C f x ∂ν := by
  have hm := MeasurableEmbedding.subtype_coe hC.isOpen_compl.measurableSet
  have hmap : (ν.comap (Subtype.val : ↥(Cᶜ : Set X) → X)).map Subtype.val =
      ν.restrict Cᶜ := by rw [hm.map_comap, Subtype.range_val]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
    extendComplZero_apply_mem f (notMem_compl_iff.mp hx)]
  change _ = ∫ x, extendComplZero C f x ∂(ν.restrict Cᶜ)
  rw [← hmap, integral_map measurable_subtype_coe.aemeasurable
    (continuous_extendComplZero hC f).measurable.aestronglyMeasurable]
  simp [extendComplZero_apply_subtype]

/-- **`M`-convergence implies vague convergence on `↥Cᶜ`**: when `C` is closed, every compact
subset of `↥Cᶜ` has closure bounded away from `C`, and every `f : C_c(↥Cᶜ, ℝ)` extends by `0` on
`C` to a bounded continuous test function supported boundedly away from `C`. -/
theorem TendstoM.tendstoVaguely_comap_compl {X ι : Type*} [PseudoEMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X} (hC : IsClosed C)
    {μs : ι → Measure X} {l : Filter ι} {μ : Measure X} (h : TendstoM C μs l μ) :
    TendstoVaguely (fun i ↦ (μs i).comap (Subtype.val : ↥(Cᶜ : Set X) → X)) l
      (μ.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) := by
  have hm := MeasurableEmbedding.subtype_coe hC.isOpen_compl.measurableSet
  have hfin_of (ν : Measure X) (hν : ∀ F, IsClosed F → IsBoundedAway F C → ν F < ⊤) :
      IsFiniteMeasureOnCompacts (ν.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) := ⟨fun K hK ↦ by
    rw [hm.comap_apply]
    exact (measure_mono subset_closure).trans_lt (hν _ isClosed_closure
      (isBoundedAway_closure_left.mpr ((hK.image continuous_subtype_val
        ).isBoundedAway_of_isClosed_disjoint hC
          (disjoint_left.mpr fun _ ⟨y, _, hy⟩ hxC ↦ y.2 (hy.symm ▸ hxC)))))⟩
  rw [tendstoVaguely_iff]
  refine ⟨hfin_of μ h.1, h.2.1.mono fun i hi ↦ hfin_of (μs i) hi, fun f ↦ ?_⟩
  simp_rw [integral_comap_subtype_eq_extendComplZero hC]
  exact h.2.2 (extendComplZero C f) (continuous_extendComplZero hC f)
    (isBounded_range_extendComplZero f) (isBoundedAway_support_extendComplZero hC f)

/-- Under `TendstoM C μs l μ` on a locally compact space with closed `C`, the restricted measure
`μ.comap Subtype.val` is locally finite on `↥Cᶜ`. -/
theorem TendstoM.isLocallyFiniteMeasure_comap_compl {X ι : Type*} [PseudoEMetricSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X}
    (hC : IsClosed C) {μs : ι → Measure X} {l : Filter ι} {μ : Measure X}
    (h : TendstoM C μs l μ) :
    IsLocallyFiniteMeasure (μ.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) := by
  have : LocallyCompactSpace ↥(Cᶜ : Set X) := hC.isOpen_compl.locallyCompactSpace
  have hfin := (tendstoVaguely_iff.mp (h.tendstoVaguely_comap_compl hC)).1
  exact ⟨fun y ↦ let ⟨K, hKc, hKn⟩ := exists_compact_mem_nhds y
    ⟨K, hKn, hfin.lt_top_of_isCompact hKc⟩⟩

/-- Under `TendstoM C μs l μ` on a locally compact space with closed `C`, any family `νs` in
`LocallyFiniteMeasure ↥Cᶜ` eventually agreeing with `(μs i).comap Subtype.val` converges vaguely
to any `ν` representing `μ.comap Subtype.val`. -/
theorem TendstoM.tendsto_locallyFiniteMeasure_comap_compl {X ι : Type*} [PseudoEMetricSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {C : Set X}
    (hC : IsClosed C) {μs : ι → Measure X} {l : Filter ι} {μ : Measure X}
    (h : TendstoM C μs l μ) (νs : ι → LocallyFiniteMeasure ↥(Cᶜ : Set X))
    (ν : LocallyFiniteMeasure ↥(Cᶜ : Set X))
    (hνs : ∀ᶠ i in l, (νs i : Measure ↥(Cᶜ : Set X)) =
      (μs i).comap (Subtype.val : ↥(Cᶜ : Set X) → X))
    (hν : (ν : Measure ↥(Cᶜ : Set X)) = μ.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) :
    Tendsto νs l (𝓝 ν) := by
  have : LocallyCompactSpace ↥(Cᶜ : Set X) := hC.isOpen_compl.locallyCompactSpace
  rw [LocallyFiniteMeasure.tendsto_iff_forall_integral_tendsto]
  exact fun f ↦ (hν ▸ (tendstoVaguely_iff.mp (h.tendstoVaguely_comap_compl hC)).2.2 f).congr'
    (hνs.mono fun i hi ↦ by dsimp only; rw [hi])

/-- When `X` is compact and `C` is closed, `M`-convergence off `C` is equivalent to vague
convergence on `↥Cᶜ`. -/
theorem tendstoM_iff_tendstoVaguely_comap_compl_of_compactSpace {X ι : Type*}
    [PseudoEMetricSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {C : Set X} (hC : IsClosed C) {μs : ι → Measure X} {l : Filter ι} {μ : Measure X} :
    TendstoM C μs l μ ↔
      TendstoVaguely (fun i ↦ (μs i).comap (Subtype.val : ↥(Cᶜ : Set X) → X)) l
        (μ.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) := by
  refine ⟨fun h ↦ h.tendstoVaguely_comap_compl hC, fun hv ↦ ?_⟩
  rw [tendstoVaguely_iff] at hv
  have hm := MeasurableEmbedding.subtype_coe hC.isOpen_compl.measurableSet
  have hfin_of (ν : Measure X)
      (hν : IsFiniteMeasureOnCompacts (ν.comap (Subtype.val : ↥(Cᶜ : Set X) → X))) :
      ∀ F : Set X, IsClosed F → IsBoundedAway F C → ν F < ⊤ := fun F hFc hFC ↦ by
    have hK : IsCompact (Subtype.val ⁻¹' F : Set ↥(Cᶜ : Set X)) :=
      Topology.IsInducing.subtypeVal.isCompact_preimage' hFc.isCompact
        (by rw [Subtype.range_val]; exact subset_compl_iff_disjoint_right.mpr hFC.disjoint)
    rw [show ν F = (ν.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) (Subtype.val ⁻¹' F) by
      rw [hm.comap_apply, Subtype.image_preimage_coe,
        inter_eq_right.mpr (subset_compl_iff_disjoint_right.mpr hFC.disjoint)]]
    exact hK.measure_lt_top
  refine ⟨hfin_of μ hv.1, hv.2.1.mono fun i hi ↦ hfin_of (μs i) hi, fun f hf _ hsupp ↦ ?_⟩
  have hcl_sub : closure (Function.support f) ⊆ Cᶜ :=
    subset_compl_iff_disjoint_right.mpr (isBoundedAway_closure_left.mpr hsupp).disjoint
  have hcl_comp :
      IsCompact (Subtype.val ⁻¹' closure (Function.support f) : Set ↥(Cᶜ : Set X)) :=
    Topology.IsInducing.subtypeVal.isCompact_preimage' isClosed_closure.isCompact
      (by rw [Subtype.range_val]; exact hcl_sub)
  let g0 : C(↥(Cᶜ : Set X), ℝ) := ⟨f ∘ Subtype.val, hf.comp continuous_subtype_val⟩
  let g : C_c(↥(Cᶜ : Set X), ℝ) := ⟨g0, hcl_comp.of_isClosed_subset (isClosed_tsupport g0)
    (closure_minimal (fun _ hy ↦ subset_closure hy)
      (isClosed_closure.preimage continuous_subtype_val))⟩
  have hint (ν : Measure X) :
      ∫ x, f x ∂ν = ∫ y, g y ∂(ν.comap (Subtype.val : ↥(Cᶜ : Set X) → X)) := by
    have hmap : (ν.comap (Subtype.val : ↥(Cᶜ : Set X) → X)).map Subtype.val =
        ν.restrict Cᶜ := by rw [hm.map_comap, Subtype.range_val]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
      Function.notMem_support.mp fun hm' ↦ hcl_sub (subset_closure hm') (notMem_compl_iff.mp hx)]
    change ∫ x, f x ∂(ν.restrict Cᶜ) = _
    rw [← hmap, integral_map measurable_subtype_coe.aemeasurable hf.measurable.aestronglyMeasurable]
    rfl
  simp_rw [hint]; exact hv.2.2 g

end VagueCompatibility

/-! ### Continuous mapping / pushforward under `M`-convergence -/

section ContinuousMapping

/-- **Continuous mapping theorem for `M`-convergence**: if `T : X → Y` is continuous and preimages
of sets bounded away from `C'` are bounded away from `C`, then `TendstoM C μs l μ` implies
`TendstoM C' (fun i ↦ (μs i).map T) l (μ.map T)`. -/
theorem TendstoM.map_of_continuous {X Y ι : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [PseudoEMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {C : Set X} {C' : Set Y} {μs : ι → Measure X} {l : Filter ι} {μ : Measure X}
    (h : TendstoM C μs l μ) {T : X → Y} (hT : Continuous T)
    (hpre : ∀ B : Set Y, IsBoundedAway B C' → IsBoundedAway (T ⁻¹' B) C) :
    TendstoM C' (fun i ↦ (μs i).map T) l (μ.map T) := by
  refine ⟨fun F hFc hFC ↦ ?_, h.2.1.mono fun i hi F hFc hFC ↦ ?_, fun f hf hbdd hsupp ↦ ?_⟩
  · rw [Measure.map_apply hT.measurable hFc.measurableSet]
    exact h.1 (T ⁻¹' F) (hFc.preimage hT) (hpre F hFC)
  · rw [Measure.map_apply hT.measurable hFc.measurableSet]
    exact hi (T ⁻¹' F) (hFc.preimage hT) (hpre F hFC)
  · simp_rw [integral_map hT.measurable.aemeasurable hf.measurable.aestronglyMeasurable]
    exact h.2.2 (f ∘ T) (hf.comp hT) (hbdd.subset (range_comp_subset_range T f))
      (hpre (Function.support f) hsupp)

end ContinuousMapping

/-! ### Non-vacuity and mass-escape witnesses on `ℝ` -/

section RealWitnesses

/-- Positive witness on `ℝ` off `{0}`: `δ_{1 + 1 / (n + 1)} → δ₁` in `TendstoM {0}`. -/
theorem tendstoM_dirac_one_add_inv_real :
    TendstoM ({(0 : ℝ)} : Set ℝ)
      (fun n : ℕ ↦ Measure.dirac (1 + 1 / (n + 1 : ℝ))) atTop (Measure.dirac (1 : ℝ)) := by
  refine ⟨fun _ _ _ ↦ measure_lt_top _ _, Eventually.of_forall fun _ _ _ _ ↦ measure_lt_top _ _,
    fun f hf _ _ ↦ ?_⟩
  simpa [Function.comp_def, integral_dirac' f _ hf.stronglyMeasurable] using
    hf.continuousAt.tendsto.comp (by
      simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))

/-- Mass-escape witness on `ℝ` off `{0}`: `δ_{1 / (n + 1)}` converges in `TendstoM {0}` to `0`. -/
theorem tendstoM_dirac_inv_zero_real :
    TendstoM ({(0 : ℝ)} : Set ℝ) (fun n : ℕ ↦ Measure.dirac (1 / (n + 1 : ℝ))) atTop 0 := by
  refine ⟨fun _ _ _ ↦ measure_lt_top _ _, Eventually.of_forall fun _ _ _ _ ↦ measure_lt_top _ _,
    fun f hf _ hsupp ↦ ?_⟩
  obtain ⟨δ, hδ, hdist⟩ := isBoundedAway_def (Function.support f) {(0 : ℝ)} |>.mp hsupp
  have hev : ∀ᶠ n : ℕ in atTop, f (1 / (n + 1 : ℝ)) = 0 := by
    filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (gt_mem_nhds hδ)] with n hn
    by_contra hne
    have hle := hdist (1 / (n + 1 : ℝ)) hne 0 rfl
    rw [edist_dist, Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hle
    exact hn.not_ge ((ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle)
  simp only [integral_zero_measure]
  exact tendsto_const_nhds.congr'
    (hev.mono fun n hn ↦ by dsimp only; rw [integral_dirac' f _ hf.stronglyMeasurable, hn])

/-- Separation witness on `ℝ` off `{0}`: unlike vague convergence on `ℝ \ {0}`, `δₙ` does NOT
converge in `TendstoM {0}` to `0` because `M`-convergence forbids mass escaping to infinity. -/
theorem not_tendstoM_dirac_nat_zero_real :
    ¬ TendstoM ({(0 : ℝ)} : Set ℝ) (fun n : ℕ ↦ Measure.dirac (n : ℝ)) atTop 0 := by
  intro h
  let f : ℝ → ℝ := fun x ↦ infDistCutoff 1 (Ici (2 : ℝ)) x
  have hfc : Continuous f := continuous_infDistCutoff zero_le_one (Ici 2)
  have hfs : IsBoundedAway (Function.support f) {(0 : ℝ)} := by
    refine isBoundedAway_Iic_Ici_real.symm.mono
      ((support_infDistCutoff_subset_cthickening zero_lt_one ⟨2, self_mem_Ici⟩).trans
        fun x hx ↦ ?_) (singleton_subset_iff.mpr (mem_Iic.mpr le_rfl))
    rw [TauCeti.mem_cthickening_iff_infDist_le ⟨2, self_mem_Ici⟩ zero_le_one] at hx
    by_contra hlt; rw [mem_Ici, not_le] at hlt
    have h1 : 2 - x ≤ infDist x (Ici 2) := (le_infDist ⟨2, self_mem_Ici⟩).mpr fun y hy ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      exact (by linarith [mem_Ici.mp hy] : 2 - x ≤ y - x).trans (le_abs_self _)
    linarith
  have hlim := h.2.2 f hfc (isBounded_range_infDistCutoff zero_le_one (Ici 2)) hfs
  simp only [integral_zero_measure] at hlim
  have hev : ∀ᶠ n : ℕ in atTop, ∫ x, f x ∂Measure.dirac (n : ℝ) = 1 := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [integral_dirac' f _ hfc.stronglyMeasurable]
    dsimp only [f]; rw [infDistCutoff_eq_one_of_mem (mem_Ici.mpr (by exact_mod_cast hn))]
  exact zero_ne_one (tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)))

end RealWitnesses

end MeasureTheory
