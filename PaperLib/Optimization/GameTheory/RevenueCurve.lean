/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.ConcaveEnvelope
public import PaperLib.Statistics.Survival.Defs
public import Mathlib.Probability.Distributions.Pareto
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Quantile

import Mathlib.Analysis.Convex.Slope
import TauCeti.Probability.Distributions.Dirac
import TauCeti.Probability.Distributions.Pareto.Basic
import TauCeti.Probability.Distributions.Pareto.Quantile
import TauCeti.Probability.Distributions.Uniform.Quantile

/-!
# Concave Envelopes, Demand Quantile Revenue Curves, Ironing, and Regularity

Order-theoretic concave envelopes on convex subsets of real modules, together with Bulow–Roberts /
Myerson demand-quantile revenue curves, ironed revenue curves, monopoly pricing, and regularity
for real probability measures carried by `[0, ∞)`. All results use standard Lean axioms.

## Main declarations

* `Convex.concaveEnvelopeOn` with `_def`, `le_concaveEnvelopeOn`, `concaveOn_concaveEnvelopeOn`,
  `concaveEnvelopeOn_le_of_isConcaveMajorantOn`, `isConcaveEnvelopeOn_concaveEnvelopeOn`,
  `concaveEnvelopeOn_eq_self_of_concaveOn`, `IsConcaveEnvelopeOn.concaveEnvelopeOn_eqOn`.
* `MechanismDesign.demandQuantileVal`, `revenueCurve`, `ironedRevenueCurve`, `monopolyRevenue`,
  `IsMonopolyQuantile`, `IsMonopolyReserve`, `IsRevenueRegular` (with `_def`/`_iff` API,
  boundary bounds, ironing/regularity characterizations, and Dirac/uniform/Pareto witnesses).
-/

public section

/-! ### 1. Explicit Concave Envelope via Infimum of Concave Majorants -/

namespace Convex

section ConcaveEnvelopeConstruction

variable {E : Type*} [AddCommMonoid E] [Module ℝ E] {C : Set E} {f g : E → ℝ}

/-- Explicit concave envelope of `f` on `C` as the pointwise infimum of concave majorants. -/
noncomputable def concaveEnvelopeOn (C : Set E) (f : E → ℝ) (x : E) : ℝ :=
  sInf {y : ℝ | ∃ g, IsConcaveMajorantOn C f g ∧ g x = y}

/-- Definitional expansion of `Convex.concaveEnvelopeOn`. -/
theorem concaveEnvelopeOn_def (C : Set E) (f : E → ℝ) (x : E) :
    concaveEnvelopeOn C f x = sInf {y : ℝ | ∃ g, IsConcaveMajorantOn C f g ∧ g x = y} := by rfl

private lemma exists_concaveMajorantOn_const (hC : Convex ℝ C) (hbdd : BddAbove (f '' C)) :
    ∃ c : ℝ, IsConcaveMajorantOn C f (fun _ ↦ c) :=
  let ⟨M, hM⟩ := hbdd
  ⟨M, IsConcaveMajorantOn.const hC fun _ hx ↦ hM (Set.mem_image_of_mem f hx)⟩

private lemma bddBelow_majorant_values {x : E} (hx : x ∈ C) :
    BddBelow {y : ℝ | ∃ g, IsConcaveMajorantOn C f g ∧ g x = y} :=
  ⟨f x, fun _ ⟨_, hg, heq⟩ ↦ heq ▸ hg.le_of_mem hx⟩

/-- Any concave envelope `g` of `f` on `C` agrees on `C` with `concaveEnvelopeOn C f`. -/
theorem IsConcaveEnvelopeOn.concaveEnvelopeOn_eqOn (h : IsConcaveEnvelopeOn C f g) :
    Set.EqOn (concaveEnvelopeOn C f) g C := fun _ hx ↦ (h.eq_sInf hx).symm

/-- When `C` is convex and `f` is bounded above on `C`, `concaveEnvelopeOn C f` majorizes `f`. -/
theorem le_concaveEnvelopeOn (hC : Convex ℝ C) (hbdd : BddAbove (f '' C)) {x : E}
    (hx : x ∈ C) : f x ≤ concaveEnvelopeOn C f x := by
  obtain ⟨M, hM⟩ := exists_concaveMajorantOn_const hC hbdd
  rw [concaveEnvelopeOn_def]
  exact le_csInf ⟨M, fun _ ↦ M, hM, rfl⟩ fun _ ⟨_, hg, heq⟩ ↦ heq ▸ hg.le_of_mem hx

/-- Pointwise minimality of `concaveEnvelopeOn C f` below every concave majorant `g` on `C`. -/
theorem concaveEnvelopeOn_le_of_isConcaveMajorantOn (hg : IsConcaveMajorantOn C f g) {x : E}
    (hx : x ∈ C) : concaveEnvelopeOn C f x ≤ g x :=
  csInf_le (bddBelow_majorant_values hx) ⟨g, hg, rfl⟩

/-- `concaveEnvelopeOn C f` is the concave envelope of bounded `f` on convex `C`. -/
theorem isConcaveEnvelopeOn_concaveEnvelopeOn (hC : Convex ℝ C) (hbdd : BddAbove (f '' C)) :
    IsConcaveEnvelopeOn C f (concaveEnvelopeOn C f) := by
  obtain ⟨M, hM⟩ := exists_concaveMajorantOn_const hC hbdd
  refine ⟨⟨⟨hC, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun _ hx ↦ le_concaveEnvelopeOn hC hbdd hx⟩,
    fun _ hg _ hx ↦ concaveEnvelopeOn_le_of_isConcaveMajorantOn hg hx⟩
  rw [concaveEnvelopeOn_def C f (a • x + b • y)]
  refine le_csInf ⟨M, fun _ ↦ M, hM, rfl⟩ fun _ ⟨k, hk, heq⟩ ↦ ?_
  have hineq := hk.concaveOn.2 hx hy ha hb hab
  simp only [smul_eq_mul] at hineq ⊢
  nlinarith [concaveEnvelopeOn_le_of_isConcaveMajorantOn hk hx,
    concaveEnvelopeOn_le_of_isConcaveMajorantOn hk hy]

/-- When `C` is convex and `f` is bounded above on `C`, `concaveEnvelopeOn C f` is concave. -/
theorem concaveOn_concaveEnvelopeOn (hC : Convex ℝ C) (hbdd : BddAbove (f '' C)) :
    ConcaveOn ℝ C (concaveEnvelopeOn C f) :=
  (isConcaveEnvelopeOn_concaveEnvelopeOn hC hbdd).concaveOn

/-- A function that is already concave on `C` agrees with its `concaveEnvelopeOn` on `C`. -/
theorem concaveEnvelopeOn_eq_self_of_concaveOn (hf : ConcaveOn ℝ C f) :
    Set.EqOn (concaveEnvelopeOn C f) f C :=
  (IsConcaveEnvelopeOn.of_concaveOn hf).concaveEnvelopeOn_eqOn

end ConcaveEnvelopeConstruction

end Convex

/-! ### 2. Demand-Quantile Revenue Curves, Ironing, Monopoly Pricing, and Regularity -/

namespace MechanismDesign

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

section DemandAndRevenue

/-- Inverse demand function `v(q) = F_μ⁻¹⁺(1 - q)` at quantile `q`. -/
noncomputable def demandQuantileVal (μ : Measure ℝ) (q : ℝ) : ℝ := μ.upperQuantile (1 - q)

/-- Function-level definitional expansion of `MechanismDesign.demandQuantileVal`. -/
theorem demandQuantileVal_def (μ : Measure ℝ) :
    demandQuantileVal μ = fun q ↦ μ.upperQuantile (1 - q) := by rfl

@[simp, grind =]
theorem demandQuantileVal_apply (μ : Measure ℝ) (q : ℝ) :
    demandQuantileVal μ q = μ.upperQuantile (1 - q) := by rfl

private lemma ae_mem_Ici_zero_of_measure_Iio_eq_zero {μ : Measure ℝ} (h0 : μ (Set.Iio 0) = 0) :
    ∀ᵐ x ∂μ, x ∈ Set.Ici (0 : ℝ) := by rw [ae_iff]; convert h0 using 2; ext x; simp

private lemma cdf_eq_zero_of_measure_Iio_eq_zero {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {x : ℝ} (hx : x < 0) : cdf μ x = 0 := by
  have hμx : μ (Set.Iic x) = 0 := measure_mono_null (Set.Iic_subset_Iio.mpr hx) h0
  rw [cdf_eq_real, measureReal_def, hμx, ENNReal.toReal_zero]

private lemma mem_lowerBounds_setOf_lt_cdf {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    (0 : ℝ) ∈ lowerBounds {x : ℝ | t < cdf μ x} := by
  intro x hx; by_contra hlt
  have hcdf := cdf_eq_zero_of_measure_Iio_eq_zero h0 (not_le.mp hlt)
  have htx : t < cdf μ x := hx; linarith

/-- For a probability law carried by `[0, ∞)`, `μ.upperQuantile 0` is nonnegative. -/
theorem upperQuantile_zero_nonneg_of_measure_Iio_eq_zero {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) : 0 ≤ μ.upperQuantile 0 := by
  rw [Measure.upperQuantile_def]
  exact le_csInf (Measure.nonempty_setOf_lt_cdf μ zero_lt_one)
    (mem_lowerBounds_setOf_lt_cdf h0 le_rfl)

/-- For a probability law carried by `[0, ∞)`, `demandQuantileVal μ q` is nonnegative. -/
theorem demandQuantileVal_nonneg {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (q : ℝ) : 0 ≤ demandQuantileVal μ q := by
  rw [demandQuantileVal_apply]
  rcases lt_trichotomy (1 - q) 0 with hneg | hzero | hpos
  · rw [Measure.upperQuantile_of_neg μ hneg]
  · rw [hzero]; exact upperQuantile_zero_nonneg_of_measure_Iio_eq_zero h0
  · rcases lt_or_ge (1 - q) 1 with hlt1 | hge1
    · exact Set.ordConnected_Ici.upperQuantile_mem
        (ae_mem_Ici_zero_of_measure_Iio_eq_zero h0) hpos hlt1
    · rw [Measure.upperQuantile_of_one_le μ hge1]

/-- For a probability law on `[0, ∞)`, `demandQuantileVal μ` is antitone on `(0, 1]`. -/
theorem antitoneOn_demandQuantileVal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) : AntitoneOn (demandQuantileVal μ) (Set.Ioc (0 : ℝ) 1) := by
  intro q₁ hq₁ q₂ hq₂ hle
  simp only [demandQuantileVal_apply]
  rcases eq_or_lt_of_le hq₂.2 with hq₂1 | hq₂lt
  · rw [hq₂1, sub_self, Measure.upperQuantile_def, Measure.upperQuantile_def]
    exact csInf_le_csInf ⟨0, mem_lowerBounds_setOf_lt_cdf h0 le_rfl⟩
      (Measure.nonempty_setOf_lt_cdf μ (sub_lt_self 1 hq₁.1)) fun _ hx ↦
      (sub_nonneg.mpr hq₁.2).trans_lt hx
  · exact Measure.monotoneOn_upperQuantile μ ⟨sub_pos.mpr hq₂lt, sub_lt_self 1 hq₂.1⟩
      ⟨sub_pos.mpr (hq₂lt.trans_le' hle), sub_lt_self 1 hq₁.1⟩ (sub_le_sub_left hle 1)

/-- Bulow–Roberts / Myerson revenue curve `R_μ(q)` in quantile space `[0, 1]`. -/
noncomputable def revenueCurve (μ : Measure ℝ) (q : ℝ) : ℝ :=
  if q = 0 then Filter.limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ s * demandQuantileVal μ s)
  else if q ∈ Set.Ioc (0 : ℝ) 1 then q * demandQuantileVal μ q else 0

/-- Definitional expansion of `MechanismDesign.revenueCurve`. -/
theorem revenueCurve_def (μ : Measure ℝ) (q : ℝ) : revenueCurve μ q =
    if q = 0 then Filter.limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ s * demandQuantileVal μ s)
    else if q ∈ Set.Ioc (0 : ℝ) 1 then q * demandQuantileVal μ q else 0 := by rfl

/-- Evaluation of `revenueCurve μ` at `q = 0`. -/
theorem revenueCurve_zero (μ : Measure ℝ) :
    revenueCurve μ 0 = Filter.limUnder (𝓝[>] (0 : ℝ)) (fun s ↦ s * demandQuantileVal μ s) := by
  rw [revenueCurve_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]

/-- Evaluation of `revenueCurve μ` at `q ∈ Set.Ioc 0 1`. -/
theorem revenueCurve_apply_of_mem_Ioc (μ : Measure ℝ) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) :
    revenueCurve μ q = q * demandQuantileVal μ q := by
  rw [revenueCurve_def, ite_eq_right_iff.mpr fun h ↦ (hq.1.ne' h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hq).elim]

/-- Evaluation of `revenueCurve μ` at `q = 1`. -/
@[simp, grind =]
theorem revenueCurve_one (μ : Measure ℝ) : revenueCurve μ 1 = μ.upperQuantile 0 := by
  rw [revenueCurve_apply_of_mem_Ioc μ ⟨zero_lt_one, le_rfl⟩, one_mul, demandQuantileVal_apply,
    sub_self]

/-- Outside `[0, 1]`, `revenueCurve μ q` vanishes. -/
theorem revenueCurve_of_notMem_Icc (μ : Measure ℝ) {q : ℝ} (hq : q ∉ Set.Icc (0 : ℝ) 1) :
    revenueCurve μ q = 0 := by
  rw [revenueCurve_def,
    ite_eq_right_iff.mpr fun (h : q = 0) ↦ (hq (h.symm ▸ ⟨le_rfl, zero_le_one⟩)).elim,
    ite_eq_right_iff.mpr fun h ↦ (hq ⟨h.1.le, h.2⟩).elim]

/-- For a probability measure carried by `[0, ∞)`, `revenueCurve μ` is nonnegative on `(0, 1]`. -/
theorem revenueCurve_nonneg_of_mem_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) : 0 ≤ revenueCurve μ q :=
  revenueCurve_apply_of_mem_Ioc μ hq ▸ mul_nonneg hq.1.le (demandQuantileVal_nonneg h0 q)

/-- Tail-quantile integral bound for integrable probability laws. -/
theorem mul_demandQuantileVal_le_setIntegral_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hint : Integrable id μ) {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) :
    q * demandQuantileVal μ q ≤ ∫ u in Set.Ioo (1 - q) 1, μ.quantile u := by
  have hle := setIntegral_mono_on
    (integrableOn_const (C := demandQuantileVal μ q) (hs := measure_Ioo_lt_top.ne))
    (((Measure.integrableOn_quantile_iff μ).mpr hint).mono_set
      (Set.Ioo_subset_Ioo_left (sub_nonneg.mpr hq.2.le)))
    measurableSet_Ioo fun u hu ↦ by
      rw [demandQuantileVal_apply]
      exact Measure.upperQuantile_le_quantile μ (sub_pos.mpr hq.2) hu.1 hu.2
  have hvol : ∫ _ in Set.Ioo (1 - q) 1, demandQuantileVal μ q = q * demandQuantileVal μ q := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le (sub_le_self 1 hq.1.le)]; ring
  exact hvol ▸ hle

/-- For an integrable law on `[0, ∞)`, `s * demandQuantileVal μ s → 0` as `s → 0⁺`. -/
theorem tendsto_mul_demandQuantileVal_nhdsGT_zero_of_integrable {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    Tendsto (fun s ↦ s * demandQuantileVal μ s) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hIoo_mem : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
  have hlim_ind : Tendsto (fun q : ℝ ↦ ∫ u in Set.Ioo (0 : ℝ) 1,
      (Set.Ioo (1 - q) 1).indicator μ.quantile u) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
      (F := fun q u ↦ (Set.Ioo (1 - q) 1).indicator μ.quantile u) (f := fun _ ↦ (0 : ℝ))
      (fun u ↦ ‖μ.quantile u‖) (Eventually.of_forall fun _ ↦
        (Measure.measurable_quantile μ).aestronglyMeasurable.indicator measurableSet_Ioo)
      (Eventually.of_forall fun q ↦ ae_of_all _ fun u ↦ by
        by_cases hu : u ∈ Set.Ioo (1 - q) 1 <;> simp [hu])
      ((Measure.integrableOn_quantile_iff μ).mpr hint).norm
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u (hu : u ∈ Set.Ioo 0 1) ↦
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hu.2)] with q hq
          rw [Set.indicator_of_notMem fun h ↦ by linarith [h.1, hq.2]]))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hlim_ind.congr' (by
    filter_upwards [hIoo_mem] with q hq
    rw [setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo_left (sub_nonneg.mpr hq.2.le))]))
    (mem_of_superset hIoo_mem fun s hs ↦ mul_nonneg hs.1.le (demandQuantileVal_nonneg h0 s))
    (mem_of_superset hIoo_mem fun s hs ↦ mul_demandQuantileVal_le_setIntegral_quantile hint hs)

/-- For an integrable probability measure carried by `[0, ∞)`, `revenueCurve μ 0 = 0`. -/
theorem revenueCurve_zero_of_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) : revenueCurve μ 0 = 0 :=
  revenueCurve_zero μ ▸
    (tendsto_mul_demandQuantileVal_nhdsGT_zero_of_integrable h0 hint).limUnder_eq

private lemma upperQuantile_zero_le_setIntegral_quantile {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) : μ.upperQuantile 0 ≤ ∫ x, x ∂μ := by
  rw [← Measure.setIntegral_quantile_eq_integral μ]
  have hle := setIntegral_mono_on
    (integrableOn_const (C := μ.upperQuantile 0) (hs := measure_Ioo_lt_top.ne))
    ((Measure.integrableOn_quantile_iff μ).mpr hint) measurableSet_Ioo fun u hu ↦ by
      rw [Measure.upperQuantile_def]
      exact csInf_le ⟨0, mem_lowerBounds_setOf_lt_cdf h0 le_rfl⟩
        (hu.1.trans_le (Measure.le_cdf_quantile μ hu.2))
  simpa [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le zero_le_one] using hle

/-- Pointwise mean bound on `[0, 1]` for integrable probability measures carried by `[0, ∞)`. -/
theorem revenueCurve_le_integral_of_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    revenueCurve μ q ≤ ∫ x, x ∂μ := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · rw [revenueCurve_zero_of_integrable h0 hint]
    exact integral_nonneg_of_ae (ae_mem_Ici_zero_of_measure_Iio_eq_zero h0)
  · rcases eq_or_lt_of_le hq.2 with rfl | hq1
    · rw [revenueCurve_one]; exact upperQuantile_zero_le_setIntegral_quantile h0 hint
    · rw [revenueCurve_apply_of_mem_Ioc μ ⟨hq0, hq1.le⟩]
      refine (mul_demandQuantileVal_le_setIntegral_quantile hint ⟨hq0, hq1⟩).trans ?_
      rw [← Measure.setIntegral_quantile_eq_integral μ]
      exact setIntegral_mono_set ((Measure.integrableOn_quantile_iff μ).mpr hint)
        (ae_restrict_of_forall_mem measurableSet_Ioo fun _ hu ↦
          Set.ordConnected_Ici.quantile_mem (ae_mem_Ici_zero_of_measure_Iio_eq_zero h0) hu.1 hu.2)
        (Eventually.of_forall (Set.Ioo_subset_Ioo_left (sub_nonneg.mpr hq.2)))

/-- For an integrable probability measure on `[0, ∞)`, `revenueCurve μ` is bounded above. -/
theorem bddAbove_revenueCurve_of_integrable {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1) :=
  ⟨∫ x, x ∂μ, fun _ ⟨_, hq, heq⟩ ↦ heq ▸ revenueCurve_le_integral_of_integrable h0 hint hq⟩

end DemandAndRevenue

/-! ### 3. Ironed Revenue Curve and Monopoly Pricing -/

section IroningAndMonopoly

/-- Ironed revenue curve: the concave envelope of `revenueCurve μ` on `[0, 1]`. -/
noncomputable def ironedRevenueCurve (μ : Measure ℝ) (q : ℝ) : ℝ :=
  Convex.concaveEnvelopeOn (Set.Icc (0 : ℝ) 1) (revenueCurve μ) q

/-- Definitional expansion of `MechanismDesign.ironedRevenueCurve`. -/
theorem ironedRevenueCurve_def (μ : Measure ℝ) (q : ℝ) : ironedRevenueCurve μ q =
    Convex.concaveEnvelopeOn (Set.Icc (0 : ℝ) 1) (revenueCurve μ) q := by rfl

/-- Under `BddAbove`, `ironedRevenueCurve μ` is the concave envelope of `revenueCurve μ`. -/
theorem isConcaveEnvelopeOn_ironedRevenueCurve {μ : Measure ℝ}
    (hbdd : BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1)) :
    Convex.IsConcaveEnvelopeOn (Set.Icc (0 : ℝ) 1) (revenueCurve μ) (ironedRevenueCurve μ) :=
  Convex.isConcaveEnvelopeOn_concaveEnvelopeOn (convex_Icc 0 1) hbdd

/-- Pointwise majorant bound `revenueCurve μ q ≤ ironedRevenueCurve μ q` on `[0, 1]`. -/
theorem revenueCurve_le_ironedRevenueCurve {μ : Measure ℝ}
    (hbdd : BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1)) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    revenueCurve μ q ≤ ironedRevenueCurve μ q :=
  Convex.le_concaveEnvelopeOn (convex_Icc 0 1) hbdd hq

/-- Concavity of `ironedRevenueCurve μ` on `[0, 1]`. -/
theorem concaveOn_ironedRevenueCurve {μ : Measure ℝ}
    (hbdd : BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1)) :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (ironedRevenueCurve μ) :=
  Convex.concaveOn_concaveEnvelopeOn (convex_Icc 0 1) hbdd

/-- Minimality of `ironedRevenueCurve μ` against any concave majorant `g` on `[0, 1]`. -/
theorem ironedRevenueCurve_le_of_isConcaveMajorantOn {μ : Measure ℝ} {g : ℝ → ℝ}
    (hg : Convex.IsConcaveMajorantOn (Set.Icc (0 : ℝ) 1) (revenueCurve μ) g) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : ironedRevenueCurve μ q ≤ g q :=
  Convex.concaveEnvelopeOn_le_of_isConcaveMajorantOn hg hq

/-- Optimal single-buyer monopoly posted-price expected revenue: `sup_{p ≥ 0} p * S_μ(p)`. -/
noncomputable def monopolyRevenue (μ : Measure ℝ) : ℝ :=
  sSup ((fun p : ℝ ↦ p * ProbabilityTheory.survivalFun μ p) '' Set.Ici 0)

/-- Definitional expansion of `MechanismDesign.monopolyRevenue`. -/
theorem monopolyRevenue_def (μ : Measure ℝ) : monopolyRevenue μ =
    sSup ((fun p : ℝ ↦ p * ProbabilityTheory.survivalFun μ p) '' Set.Ici 0) := by rfl

private lemma postedPrice_le_demandQuantileVal {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p : ℝ} (hqpos : 0 < survivalFun μ p) : p ≤ demandQuantileVal μ (survivalFun μ p) := by
  set q := survivalFun μ p
  rw [demandQuantileVal_apply]
  rcases (survivalFun_le_one μ p).eq_or_lt with hq1 | hqlt
  · rw [show q = 1 from hq1, sub_self, Measure.upperQuantile_def]
    refine le_csInf (Measure.nonempty_setOf_lt_cdf μ zero_lt_one) fun x hx ↦ ?_
    have hcdfp : cdf μ p = 0 := by linarith [survivalFun_def μ p]
    by_contra hlt
    exact (hx.trans_le ((monotone_cdf μ (not_le.mp hlt).le).trans_eq hcdfp)).false
  · rw [Measure.le_upperQuantile_iff μ (sub_pos.mpr hqlt) (sub_lt_self 1 hqpos)]
    have hle : μ.real (Set.Iio p) ≤ cdf μ p :=
      cdf_eq_real μ p ▸ measureReal_mono Set.Iio_subset_Iic_self
    linarith [survivalFun_def μ p]

private lemma postedPrice_mul_survivalFun_le_sSup_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hbdd : BddAbove (revenueCurve μ '' Set.Ioc (0 : ℝ) 1)) (p : ℝ) :
    p * survivalFun μ p ≤ sSup (revenueCurve μ '' Set.Ioc (0 : ℝ) 1) := by
  rcases (survivalFun_nonneg μ p).eq_or_lt with hq0 | hqpos
  · rw [← hq0, mul_zero]
    exact (revenueCurve_nonneg_of_mem_Ioc h0 ⟨zero_lt_one, le_rfl⟩).trans
      (le_csSup hbdd ⟨1, ⟨zero_lt_one, le_rfl⟩, rfl⟩)
  · have hqmem : survivalFun μ p ∈ Set.Ioc (0 : ℝ) 1 := ⟨hqpos, survivalFun_le_one μ p⟩
    exact ((mul_comm p _).le.trans (mul_le_mul_of_nonneg_left
      (postedPrice_le_demandQuantileVal hqpos) hqpos.le)).trans
      ((revenueCurve_apply_of_mem_Ioc μ hqmem).symm ▸ le_csSup hbdd ⟨_, hqmem, rfl⟩)

private lemma revenueCurve_mem_Ioc_le_monopolyRevenue {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0)
    (hbddP : BddAbove ((fun p : ℝ ↦ p * survivalFun μ p) '' Set.Ici 0))
    {q : ℝ} (hq : q ∈ Set.Ioc (0 : ℝ) 1) : revenueCurve μ q ≤ monopolyRevenue μ := by
  rw [revenueCurve_apply_of_mem_Ioc μ hq]
  set v := demandQuantileVal μ q
  rcases (demandQuantileVal_nonneg h0 q).eq_or_lt with hvz | hvpos
  · rw [show v = 0 from hvz.symm, mul_zero, monopolyRevenue_def]
    exact le_csSup hbddP ⟨0, le_rfl, zero_mul _⟩
  · refine le_of_tendsto ((continuous_const_mul q).continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds : 𝓝[<] v ≤ 𝓝 v)) ?_
    filter_upwards [Ico_mem_nhdsLT hvpos] with p hp
    have hcdf : cdf μ p ≤ 1 - q := by
      by_contra hgt
      have hle : v ≤ p := by
        rcases eq_or_lt_of_le hq.2 with hq1 | hqlt
        · rw [show v = μ.upperQuantile 0 by simp [v, hq1], Measure.upperQuantile_def]
          exact csInf_le ⟨0, mem_lowerBounds_setOf_lt_cdf h0 le_rfl⟩
            (show (0 : ℝ) < cdf μ p by linarith [not_le.mp hgt, hq1])
        · exact Measure.upperQuantile_le_of_lt_cdf μ (sub_pos.mpr hqlt) (not_le.mp hgt)
      exact (hp.2.trans_le hle).false
    have hqS : q ≤ survivalFun μ p := by rw [survivalFun_def]; linarith
    exact ((mul_comm q p).le.trans (mul_le_mul_of_nonneg_left hqS hp.1)).trans
      (monopolyRevenue_def μ ▸ le_csSup hbddP ⟨p, hp.1, rfl⟩)

/-- Equivalence between posted-price supremum revenue and quantile-space supremum on `(0, 1]`. -/
theorem monopolyRevenue_eq_sSup_revenueCurve_Ioc {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hbdd : BddAbove (revenueCurve μ '' Set.Ioc (0 : ℝ) 1)) :
    monopolyRevenue μ = sSup (revenueCurve μ '' Set.Ioc (0 : ℝ) 1) := by
  have hbddP : BddAbove ((fun p : ℝ ↦ p * survivalFun μ p) '' Set.Ici 0) :=
    ⟨sSup (revenueCurve μ '' Set.Ioc (0 : ℝ) 1), fun _ ⟨p, _, heq⟩ ↦
      heq ▸ postedPrice_mul_survivalFun_le_sSup_Ioc h0 hbdd p⟩
  exact le_antisymm
    (monopolyRevenue_def μ ▸ csSup_le ⟨0, 0, le_rfl, zero_mul _⟩ fun _ ⟨p, _, heq⟩ ↦
      heq ▸ postedPrice_mul_survivalFun_le_sSup_Ioc h0 hbdd p)
    (csSup_le ⟨revenueCurve μ 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
      fun _ ⟨q, hq, heq⟩ ↦ heq ▸ revenueCurve_mem_Ioc_le_monopolyRevenue h0 hbddP hq)

/-- Equivalence of `monopolyRevenue μ` and `sSup (revenueCurve μ '' [0, 1])` under `0⁺` limit. -/
theorem monopolyRevenue_eq_sSup_revenueCurve {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h0 : μ (Set.Iio 0) = 0) (hbdd : BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1))
    (hlim : ∃ L, Tendsto (fun s ↦ s * demandQuantileVal μ s) (𝓝[>] (0 : ℝ)) (𝓝 L)) :
    monopolyRevenue μ = sSup (revenueCurve μ '' Set.Icc (0 : ℝ) 1) := by
  have hbddIoc := hbdd.mono (Set.image_mono Set.Ioc_subset_Icc_self)
  have hbddP : BddAbove ((fun p : ℝ ↦ p * survivalFun μ p) '' Set.Ici 0) :=
    ⟨sSup (revenueCurve μ '' Set.Ioc (0 : ℝ) 1), fun _ ⟨p, _, heq⟩ ↦
      heq ▸ postedPrice_mul_survivalFun_le_sSup_Ioc h0 hbddIoc p⟩
  refine le_antisymm ?_ (csSup_le ⟨revenueCurve μ 1, 1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    fun _ ⟨q, hq, heq⟩ ↦ ?_)
  · rw [monopolyRevenue_eq_sSup_revenueCurve_Ioc h0 hbddIoc]
    exact csSup_le_csSup hbdd ⟨revenueCurve μ 1, 1, ⟨zero_lt_one, le_rfl⟩, rfl⟩
      (Set.image_mono Set.Ioc_subset_Icc_self)
  · rw [← heq]
    rcases eq_or_lt_of_le hq.1 with rfl | hq0
    · obtain ⟨L, hL⟩ := hlim
      rw [revenueCurve_zero, hL.limUnder_eq]
      exact le_of_tendsto hL (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦
        (revenueCurve_apply_of_mem_Ioc μ ⟨hs.1, hs.2.le⟩).symm.trans_le
          (revenueCurve_mem_Ioc_le_monopolyRevenue h0 hbddP ⟨hs.1, hs.2.le⟩))
    · exact revenueCurve_mem_Ioc_le_monopolyRevenue h0 hbddP ⟨hq0, hq.2⟩

/-- For an integrable law on `[0, ∞)`, `monopolyRevenue μ = sSup (revenueCurve μ '' [0, 1])`. -/
theorem monopolyRevenue_eq_sSup_revenueCurve_of_integrable {μ : Measure ℝ}
    [IsProbabilityMeasure μ] (h0 : μ (Set.Iio 0) = 0) (hint : Integrable id μ) :
    monopolyRevenue μ = sSup (revenueCurve μ '' Set.Icc (0 : ℝ) 1) :=
  monopolyRevenue_eq_sSup_revenueCurve h0 (bddAbove_revenueCurve_of_integrable h0 hint)
    ⟨0, tendsto_mul_demandQuantileVal_nhdsGT_zero_of_integrable h0 hint⟩

/-- A quantile `q ∈ [0, 1]` is a monopoly quantile if `revenueCurve μ q = monopolyRevenue μ`. -/
def IsMonopolyQuantile (μ : Measure ℝ) (q : ℝ) : Prop :=
  q ∈ Set.Icc (0 : ℝ) 1 ∧ revenueCurve μ q = monopolyRevenue μ

/-- Definitional expansion of `MechanismDesign.IsMonopolyQuantile`. -/
theorem isMonopolyQuantile_def (μ : Measure ℝ) (q : ℝ) : IsMonopolyQuantile μ q ↔
    q ∈ Set.Icc (0 : ℝ) 1 ∧ revenueCurve μ q = monopolyRevenue μ := Iff.rfl

@[simp, grind =]
theorem isMonopolyQuantile_iff (μ : Measure ℝ) (q : ℝ) :
    IsMonopolyQuantile μ q ↔ 0 ≤ q ∧ q ≤ 1 ∧ revenueCurve μ q = monopolyRevenue μ := by
  simp only [isMonopolyQuantile_def, Set.mem_Icc, and_assoc]

/-- `r ≥ 0` is a monopoly reserve if `r = demandQuantileVal μ q` at a monopoly quantile `q`. -/
def IsMonopolyReserve (μ : Measure ℝ) (r : ℝ) : Prop :=
  0 ≤ r ∧ ∃ q, IsMonopolyQuantile μ q ∧ r = demandQuantileVal μ q

/-- Definitional expansion of `MechanismDesign.IsMonopolyReserve`. -/
theorem isMonopolyReserve_def (μ : Measure ℝ) (r : ℝ) : IsMonopolyReserve μ r ↔
    0 ≤ r ∧ ∃ q, IsMonopolyQuantile μ q ∧ r = demandQuantileVal μ q := Iff.rfl

@[simp, grind =]
theorem isMonopolyReserve_iff (μ : Measure ℝ) (r : ℝ) : IsMonopolyReserve μ r ↔
    0 ≤ r ∧ ∃ q, 0 ≤ q ∧ q ≤ 1 ∧ revenueCurve μ q = monopolyRevenue μ ∧
      r = μ.upperQuantile (1 - q) := by
  simp only [isMonopolyReserve_def, isMonopolyQuantile_iff, demandQuantileVal_apply, and_assoc]

end IroningAndMonopoly

/-! ### 4. Myerson / Bulow–Roberts Regularity -/

section Regularity

/-- A real measure `μ` is *regular* if `revenueCurve μ` is concave on `[0, 1]`. -/
class IsRevenueRegular (μ : Measure ℝ) : Prop where
  /-- Concavity of `revenueCurve μ` on `[0, 1]`. -/
  concaveOn_revenueCurve : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (revenueCurve μ)

@[simp, grind =]
theorem isRevenueRegular_iff (μ : Measure ℝ) :
    IsRevenueRegular μ ↔ ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (revenueCurve μ) :=
  ⟨fun h ↦ h.concaveOn_revenueCurve, fun h ↦ ⟨h⟩⟩

/-- Concavity of `revenueCurve μ` on `[0, 1]` under `[IsRevenueRegular μ]`. -/
theorem concaveOn_revenueCurve (μ : Measure ℝ) [IsRevenueRegular μ] :
    ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (revenueCurve μ) :=
  IsRevenueRegular.concaveOn_revenueCurve

private lemma bddAbove_of_concaveOn_Icc {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) :
    BddAbove (f '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨2 * (|f (1 / 2)| + |f 0| + |f 1|), fun _ ⟨x, hx, heq⟩ ↦ heq ▸ ?_⟩
  have hsym : ∀ {c d : ℝ}, c ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ f x → 1 / 2 ≤ d → d ≤ 1 →
      d • x + (1 - d) • c = 1 / 2 → f x ≤ 2 * (|f (1 / 2)| + |f c|) := by
    intro c d hc hfx hd1 hd2 he
    have h := hf.2 hx hc (show (0 : ℝ) ≤ d by linarith) (sub_nonneg.mpr hd2) (by ring)
    rw [he, smul_eq_mul, smul_eq_mul] at h
    nlinarith [mul_le_mul_of_nonneg_right hd1 hfx, le_abs_self (f (1 / 2)), neg_abs_le (f c),
      mul_le_mul_of_nonneg_left (neg_le_abs (f c)) (sub_nonneg.mpr hd2),
      mul_le_mul_of_nonneg_right (show 1 - d ≤ 1 by linarith) (abs_nonneg (f c))]
  rcases le_total (f x) 0 with hfx0 | hfx0
  · exact hfx0.trans (by positivity)
  · rcases le_total x (1 / 2) with hxle | hxge
    · have hpos : 0 < 1 - x := by linarith
      linarith [hsym (d := (1 / 2) / (1 - x)) ⟨zero_le_one, le_rfl⟩ hfx0 ((le_div_iff₀ hpos).mpr
        (by linarith [hx.1])) ((div_le_one hpos).mpr (by linarith))
        (by simp only [smul_eq_mul]; field_simp; ring), abs_nonneg (f 0)]
    · have hpos : 0 < x := by linarith
      linarith [hsym (d := (1 / 2) / x) ⟨le_rfl, zero_le_one⟩ hfx0 ((le_div_iff₀ hpos).mpr
        (by linarith [hx.2])) ((div_le_one hpos).mpr (by linarith))
        (by simp only [smul_eq_mul]; field_simp; ring), abs_nonneg (f 1)]

private lemma exists_tendsto_nhdsGT_zero_of_concaveOn_Icc {f : ℝ → ℝ}
    (hf : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) f) : ∃ L, Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  by_cases hinc : ∃ x ∈ Set.Ioc (0 : ℝ) 1, ∃ y ∈ Set.Ioc (0 : ℝ) 1, x < y ∧ f x < f y
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy, hfxy⟩ := hinc
    have hmono : MonotoneOn f (Set.Ioo (0 : ℝ) x₀) := fun u hu v hv huv ↦ huv.eq_or_lt.elim
      (fun h ↦ h ▸ le_rfl) fun huvlt ↦ (sub_pos.mp ((div_pos_iff_of_pos_right
        (sub_pos.mpr huvlt)).mp ((div_pos (sub_pos.mpr hfxy) (sub_pos.mpr hxy)).trans_le
        ((hf.slope_anti_adjacent ⟨hv.1.le, (hv.2.trans_le hx₀.2).le⟩ ⟨hy₀.1.le, hy₀.2⟩
          hv.2 hxy).trans (hf.slope_anti_adjacent ⟨hu.1.le, (hu.2.trans_le hx₀.2).le⟩
          ⟨hx₀.1.le, hx₀.2⟩ huvlt hv.2))))).le
    have hbdd : BddBelow (f '' Set.Ioo (0 : ℝ) x₀) := ⟨min (f 0) (f 1), fun _ ⟨z, hz, e⟩ ↦ e ▸ by
      have h := hf.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
        (sub_nonneg.mpr (hz.2.trans_le hx₀.2).le) hz.1.le (by ring)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at h
      nlinarith [min_le_left (f 0) (f 1), min_le_right (f 0) (f 1), hz.1.le,
        sub_nonneg.mpr (hz.2.trans_le hx₀.2).le]⟩
    exact ⟨sInf (f '' Set.Ioo (0 : ℝ) x₀),
      hmono.tendsto_nhdsWithin_Ioo_right ⟨x₀ / 2, by linarith [hx₀.1], by linarith [hx₀.1]⟩ hbdd⟩
  · push Not at hinc
    have hanti : AntitoneOn f (Set.Ioo (0 : ℝ) 1) := fun x hx y hy hxy ↦ hxy.eq_or_lt.elim
      (fun h ↦ h ▸ le_rfl) fun hlt ↦ hinc x ⟨hx.1, hx.2.le⟩ y ⟨hy.1, hy.2.le⟩ hlt
    exact ⟨sSup (f '' Set.Ioo (0 : ℝ) 1), hanti.tendsto_nhdsWithin_Ioo_right
      ⟨1 / 2, by norm_num, by norm_num⟩
      ((bddAbove_of_concaveOn_Icc hf).mono (Set.image_mono Set.Ioo_subset_Icc_self))⟩

/-- Any regular measure has a revenue curve bounded above on `[0, 1]`. -/
theorem bddAbove_revenueCurve_of_isRevenueRegular (μ : Measure ℝ) [IsRevenueRegular μ] :
    BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1) :=
  bddAbove_of_concaveOn_Icc (concaveOn_revenueCurve μ)

/-- For a regular law on `[0, ∞)`, `monopolyRevenue μ = sSup (revenueCurve μ '' [0, 1])`. -/
theorem monopolyRevenue_eq_sSup_revenueCurve_of_isRevenueRegular (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [IsRevenueRegular μ] (h0 : μ (Set.Iio 0) = 0) :
    monopolyRevenue μ = sSup (revenueCurve μ '' Set.Icc (0 : ℝ) 1) := by
  obtain ⟨L, hL⟩ := exists_tendsto_nhdsGT_zero_of_concaveOn_Icc (concaveOn_revenueCurve μ)
  refine monopolyRevenue_eq_sSup_revenueCurve h0 (bddAbove_revenueCurve_of_isRevenueRegular μ)
    ⟨L, hL.congr' (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) fun s hs ↦
      revenueCurve_apply_of_mem_Ioc μ ⟨hs.1, hs.2.le⟩)⟩

/-- Under `[IsRevenueRegular μ]`, the ironed revenue curve agrees with `revenueCurve μ` on
`[0, 1]`. -/
theorem ironedRevenueCurve_eqOn_revenueCurve_of_isRevenueRegular (μ : Measure ℝ)
    [IsRevenueRegular μ] :
    Set.EqOn (ironedRevenueCurve μ) (revenueCurve μ) (Set.Icc (0 : ℝ) 1) :=
  Convex.concaveEnvelopeOn_eq_self_of_concaveOn (concaveOn_revenueCurve μ)

/-- Bounded `revenueCurve μ` equal to `ironedRevenueCurve μ` on `[0, 1]` implies
`IsRevenueRegular μ`. -/
theorem isRevenueRegular_of_ironedRevenueCurve_eqOn {μ : Measure ℝ}
    (hbdd : BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1))
    (heq : Set.EqOn (ironedRevenueCurve μ) (revenueCurve μ) (Set.Icc (0 : ℝ) 1)) :
    IsRevenueRegular μ := ⟨(concaveOn_ironedRevenueCurve hbdd).congr heq⟩

/-- Regularity characterization via agreement of `ironedRevenueCurve μ` and `revenueCurve μ`. -/
theorem isRevenueRegular_iff_ironedRevenueCurve_eqOn {μ : Measure ℝ}
    (hbdd : BddAbove (revenueCurve μ '' Set.Icc (0 : ℝ) 1)) :
    IsRevenueRegular μ ↔ Set.EqOn (ironedRevenueCurve μ) (revenueCurve μ) (Set.Icc (0 : ℝ) 1) :=
  ⟨fun _ ↦ ironedRevenueCurve_eqOn_revenueCurve_of_isRevenueRegular μ,
    isRevenueRegular_of_ironedRevenueCurve_eqOn hbdd⟩

end Regularity

/-! ### 5. Canonical Examples and Separation Witnesses -/

section Examples

private lemma upperQuantile_eq_of_Ioi_of_continuousWithinAt {μ : Measure ℝ} (f : ℝ → ℝ)
    (hset : {x : ℝ | (0 : ℝ) < cdf μ x} = Set.Ioi (f 0))
    (hq : ∀ t ∈ Set.Ioo (0 : ℝ) 1, μ.quantile t = f t)
    (hcont : ∀ u ∈ Set.Ioo (0 : ℝ) 1, ContinuousWithinAt f (Set.Ioi u) u)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) : μ.upperQuantile u = f u := by
  rcases eq_or_lt_of_le hu.1 with rfl | hu0
  · rw [Measure.upperQuantile_def, hset, csInf_Ioi]
  · have hc : ContinuousWithinAt μ.quantile (Set.Ioi u) u :=
      (hcont u ⟨hu0, hu.2⟩).congr_of_eventuallyEq (mem_of_superset (Ioo_mem_nhdsGT hu.2)
        fun t ht ↦ hq t ⟨hu0.trans ht.1, ht.2⟩) (hq u ⟨hu0, hu.2⟩)
    rw [Measure.upperQuantile_eq_quantile_of_continuousWithinAt _ hc, hq u ⟨hu0, hu.2⟩]

private lemma revenueCurve_eq_on_Icc_of_Ioc {μ : Measure ℝ} (f : ℝ → ℝ) (hf : ContinuousAt f 0)
    (hIoc : ∀ s ∈ Set.Ioc (0 : ℝ) 1, s * demandQuantileVal μ s = f s)
    {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) : revenueCurve μ q = f q := by
  rcases eq_or_lt_of_le hq.1 with rfl | hq0
  · rw [revenueCurve_zero]
    exact ((hf.tendsto.mono_left nhdsWithin_le_nhds).congr' (by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
      exact (hIoc s ⟨hs.1, hs.2.le⟩).symm)).limUnder_eq
  · rw [revenueCurve_apply_of_mem_Ioc _ ⟨hq0, hq.2⟩]; exact hIoc q ⟨hq0, hq.2⟩

/-- Revenue curve of a Dirac point mass `Measure.dirac a` on `[0, 1]`. -/
theorem revenueCurve_dirac (a : ℝ) {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    revenueCurve (Measure.dirac a) q = q * a :=
  revenueCurve_eq_on_Icc_of_Ioc (fun s ↦ s * a) (by fun_prop) (fun s hs ↦ by
    rw [demandQuantileVal_apply,
      Measure.upperQuantile_dirac a (sub_nonneg.mpr hs.2) (sub_lt_self 1 hs.1)]) hq

/-- Every Dirac point mass `Measure.dirac a` is regular. -/
theorem isRevenueRegular_dirac (a : ℝ) : IsRevenueRegular (Measure.dirac a) :=
  ⟨convex_Icc 0 1, fun _ hx _ hy u v _ _ huv ↦ by
    rw [revenueCurve_dirac a hx, revenueCurve_dirac a hy,
      revenueCurve_dirac a ((convex_Icc (0 : ℝ) 1) hx hy (by assumption) (by assumption) huv)]
    simp only [smul_eq_mul]; exact le_of_eq (by ring)⟩

private lemma upperQuantile_uniformMeasure {a b u : ℝ} (hab : a < b)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (TauCeti.Probability.uniformMeasure a b).upperQuantile u = a + (b - a) * u := by
  refine upperQuantile_eq_of_Ioi_of_continuousWithinAt (fun t ↦ a + (b - a) * t) ?_
    (fun t ht ↦ TauCeti.Probability.quantile_uniformMeasure hab ht)
    (fun _ _ ↦ Continuous.continuousWithinAt (by fun_prop)) hu
  ext x; rw [mul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_Ioi,
    TauCeti.Probability.cdf_uniformMeasure hab x]
  split_ifs with hxa hbx
  · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hxa.not_gt h).elim⟩
  · exact ⟨fun _ ↦ hab.trans_le hbx, fun _ ↦ zero_lt_one⟩
  · exact ⟨fun _ ↦ not_le.mp hxa, fun hax ↦ div_pos (sub_pos.mpr hax) (sub_pos.mpr hab)⟩

/-- Closed-form revenue curve of `uniformMeasure a b` (`a < b`) on `[0, 1]`. -/
theorem revenueCurve_uniformMeasure {a b : ℝ} (hab : a < b) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    revenueCurve (TauCeti.Probability.uniformMeasure a b) q = b * q - (b - a) * q ^ 2 :=
  revenueCurve_eq_on_Icc_of_Ioc (fun s ↦ b * s - (b - a) * s ^ 2) (by fun_prop) (fun s hs ↦ by
    rw [demandQuantileVal_apply,
      upperQuantile_uniformMeasure hab ⟨sub_nonneg.mpr hs.2, sub_lt_self 1 hs.1⟩]; ring) hq

/-- Every nondegenerate uniform distribution `uniformMeasure a b` (`a < b`) is regular. -/
theorem isRevenueRegular_uniformMeasure {a b : ℝ} (hab : a < b) :
    IsRevenueRegular (TauCeti.Probability.uniformMeasure a b) :=
  ⟨convex_Icc 0 1, fun x hx y hy u v hu hv huv ↦ by
    rw [revenueCurve_uniformMeasure hab hx, revenueCurve_uniformMeasure hab hy,
      revenueCurve_uniformMeasure hab ((convex_Icc (0 : ℝ) 1) hx hy hu hv huv)]
    simp only [smul_eq_mul]
    have hsq : u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2 = u * v * (x - y) ^ 2 := by
      rw [← one_mul (u * x ^ 2 + v * y ^ 2), ← huv]; ring
    nlinarith [show b * (u * x + v * y) - (b - a) * (u * x + v * y) ^ 2 -
        (u * (b * x - (b - a) * x ^ 2) + v * (b * y - (b - a) * y ^ 2)) =
        (b - a) * (u * x ^ 2 + v * y ^ 2 - (u * x + v * y) ^ 2) by ring,
      hsq, mul_nonneg (mul_nonneg (sub_pos.mpr hab).le hu) hv, sq_nonneg (x - y)]⟩

private lemma upperQuantile_paretoMeasure {t r u : ℝ} (ht : 0 < t) (hr : 0 < r)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    (paretoMeasure t r).upperQuantile u = t * (1 - u) ^ (-1 / r) := by
  refine upperQuantile_eq_of_Ioi_of_continuousWithinAt (fun s ↦ t * (1 - s) ^ (-1 / r)) ?_
    (fun s hs ↦ TauCeti.Probability.quantile_paretoMeasure ht hr hs)
    (fun u hu' ↦ (continuousAt_const.mul ((continuousAt_const.sub continuousAt_id).rpow_const
      (Or.inl (sub_pos.mpr hu'.2).ne'))).continuousWithinAt) hu
  ext x; rw [sub_zero, Real.one_rpow, mul_one, Set.mem_ofPred_eq, Set.mem_Ioi,
    TauCeti.Probability.cdf_paretoMeasure_eq ht hr x]
  split_ifs with hxt
  · exact ⟨fun h ↦ (lt_irrefl 0 h).elim, fun h ↦ (hxt.not_gt h).elim⟩
  · rcases (not_lt.mp hxt).eq_or_lt with rfl | hlt
    · simp [div_self ht.ne']
    · exact ⟨fun _ ↦ hlt, fun _ ↦ sub_pos.mpr (Real.rpow_lt_one
        (div_nonneg ht.le (ht.trans hlt).le) ((div_lt_one (ht.trans hlt)).mpr hlt) hr)⟩

/-- Closed-form revenue curve of `paretoMeasure t r` (`0 < t`, `0 < r`) on `(0, 1]`. -/
theorem revenueCurve_paretoMeasure {t r : ℝ} (ht : 0 < t) (hr : 0 < r) {q : ℝ}
    (hq : q ∈ Set.Ioc (0 : ℝ) 1) : revenueCurve (paretoMeasure t r) q = t * q ^ (1 - 1 / r) := by
  rw [revenueCurve_apply_of_mem_Ioc _ hq, demandQuantileVal_apply,
    upperQuantile_paretoMeasure ht hr ⟨sub_nonneg.mpr hq.2, sub_lt_self 1 hq.1⟩,
    show 1 - (1 - q) = q by ring, show q * (t * q ^ (-1 / r)) = t * (q ^ (1 : ℝ) * q ^ (-1 / r))
      by rw [Real.rpow_one]; ring, ← Real.rpow_add hq.1, sub_eq_add_neg, neg_div]

/-- The critical Pareto law `paretoMeasure t 1` (`0 < t`) has constant revenue curve `t`. -/
theorem revenueCurve_paretoMeasure_one {t : ℝ} (ht : 0 < t) {q : ℝ}
    (hq : q ∈ Set.Icc (0 : ℝ) 1) : revenueCurve (paretoMeasure t 1) q = t :=
  revenueCurve_eq_on_Icc_of_Ioc (fun _ ↦ t) continuousAt_const (fun s hs ↦ by
    rw [← revenueCurve_apply_of_mem_Ioc _ hs, revenueCurve_paretoMeasure ht one_pos hs]; simp) hq

/-- Every critical Pareto law `paretoMeasure t 1` (`0 < t`) is regular. -/
theorem isRevenueRegular_paretoMeasure_one {t : ℝ} (ht : 0 < t) :
    IsRevenueRegular (paretoMeasure t 1) :=
  ⟨convex_Icc 0 1, fun _ hx _ hy u v _ _ huv ↦ by
    rw [revenueCurve_paretoMeasure_one ht hx, revenueCurve_paretoMeasure_one ht hy,
      revenueCurve_paretoMeasure_one ht ((convex_Icc (0 : ℝ) 1) hx hy ‹_› ‹_› huv)]
    simp only [smul_eq_mul]; nlinarith⟩

/-- Any heavy-tailed Pareto law `paretoMeasure t (1 / 2)` (`0 < t`) fails regularity. -/
theorem not_isRevenueRegular_paretoMeasure_half {t : ℝ} (ht : 0 < t) :
    ¬ IsRevenueRegular (paretoMeasure t (1 / 2)) := by
  intro hreg
  have hineq := hreg.concaveOn_revenueCurve.2 (by norm_num : (1 / 4 : ℝ) ∈ Set.Icc 0 1)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Icc 0 1) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • (1 / 4 : ℝ) + (1 / 2 : ℝ) • (1 / 2 : ℝ) = 3 / 8 by
      simp only [smul_eq_mul]; norm_num,
    revenueCurve_paretoMeasure ht (by norm_num) (by norm_num),
    revenueCurve_paretoMeasure ht (by norm_num) (by norm_num),
    revenueCurve_paretoMeasure ht (by norm_num) (by norm_num),
    show (1 - 1 / (1 / 2 : ℝ) : ℝ) = -1 by norm_num] at hineq
  simp only [smul_eq_mul, Real.rpow_neg_one] at hineq; norm_num at hineq; linarith

private lemma monopolyRevenue_eq_of_isRevenueRegular_attained {μ : Measure ℝ}
    [IsProbabilityMeasure μ] [IsRevenueRegular μ] (h0 : μ (Set.Iio 0) = 0) {q₀ : ℝ}
    (hq₀ : q₀ ∈ Set.Icc (0 : ℝ) 1)
    (hmax : ∀ q ∈ Set.Icc (0 : ℝ) 1, revenueCurve μ q ≤ revenueCurve μ q₀) :
    monopolyRevenue μ = revenueCurve μ q₀ :=
  monopolyRevenue_eq_sSup_revenueCurve_of_isRevenueRegular μ h0 ▸
    le_antisymm (csSup_le ⟨revenueCurve μ q₀, q₀, hq₀, rfl⟩ fun _ ⟨q, hq, heq⟩ ↦ heq ▸ hmax q hq)
      (le_csSup (bddAbove_revenueCurve_of_isRevenueRegular μ) ⟨q₀, hq₀, rfl⟩)

/-- Monopoly revenue of `Measure.dirac a` for `0 ≤ a` equals `a`. -/
theorem monopolyRevenue_dirac_of_nonneg {a : ℝ} (ha : 0 ≤ a) :
    monopolyRevenue (Measure.dirac a) = a := by
  have h0 : (Measure.dirac a) (Set.Iio 0) = 0 :=
    (Measure.dirac_apply' _ measurableSet_Iio).trans (by simp [not_lt.mpr ha])
  have _ : IsRevenueRegular (Measure.dirac a) := isRevenueRegular_dirac a
  rw [monopolyRevenue_eq_of_isRevenueRegular_attained h0 ⟨zero_le_one, le_rfl⟩ (fun q hq ↦ by
    rw [revenueCurve_dirac a hq, revenueCurve_dirac a ⟨zero_le_one, le_rfl⟩, one_mul]
    nlinarith [hq.1, hq.2, ha]), revenueCurve_dirac a ⟨zero_le_one, le_rfl⟩, one_mul]

/-- Monopoly revenue of `uniformMeasure 0 1` equals `1 / 4`. -/
theorem monopolyRevenue_uniformMeasure_zero_one :
    monopolyRevenue (TauCeti.Probability.uniformMeasure 0 1) = 1 / 4 := by
  let μ := TauCeti.Probability.uniformMeasure 0 1
  have h0 : μ (Set.Iio 0) = 0 := by
    simp [μ, TauCeti.Probability.uniformMeasure_Iio zero_lt_one zero_le_one]
  have _ : IsRevenueRegular μ := isRevenueRegular_uniformMeasure zero_lt_one
  rw [monopolyRevenue_eq_of_isRevenueRegular_attained h0 (q₀ := 1 / 2) (by norm_num) (fun q hq ↦ by
    rw [revenueCurve_uniformMeasure zero_lt_one hq,
      revenueCurve_uniformMeasure zero_lt_one (by norm_num)]
    nlinarith [sq_nonneg (q - 1 / 2)]), revenueCurve_uniformMeasure zero_lt_one (by norm_num)]
  norm_num

/-- Monopoly revenue of `paretoMeasure t 1` (`0 < t`) equals `t`. -/
theorem monopolyRevenue_paretoMeasure_one {t : ℝ} (ht : 0 < t) :
    monopolyRevenue (paretoMeasure t 1) = t := by
  have _ : IsProbabilityMeasure (paretoMeasure t 1) :=
    isProbabilityMeasure_paretoMeasure ht one_pos
  have h0 : (paretoMeasure t 1) (Set.Iio 0) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    ((TauCeti.Probability.ae_paretoMeasure_mem_Ici t 1).mono fun _ hx hlt ↦
      (ht.trans_le hx).not_gt hlt)
  have _ : IsRevenueRegular (paretoMeasure t 1) := isRevenueRegular_paretoMeasure_one ht
  rw [monopolyRevenue_eq_of_isRevenueRegular_attained h0 ⟨zero_le_one, le_rfl⟩ (fun q hq ↦ by
    rw [revenueCurve_paretoMeasure_one ht hq,
      revenueCurve_paretoMeasure_one ht ⟨zero_le_one, le_rfl⟩]),
    revenueCurve_paretoMeasure_one ht ⟨zero_le_one, le_rfl⟩]

/-- Positive monopoly revenue, quantile, and reserve witnesses. -/
theorem monopolyRevenue_pos_witnesses :
    (0 < monopolyRevenue (Measure.dirac (1 : ℝ)) ∧
        IsMonopolyQuantile (Measure.dirac (1 : ℝ)) 1 ∧
        IsMonopolyReserve (Measure.dirac (1 : ℝ)) 1) ∧
      (0 < monopolyRevenue (TauCeti.Probability.uniformMeasure 0 1) ∧
        IsMonopolyQuantile (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) ∧
        IsMonopolyReserve (TauCeti.Probability.uniformMeasure 0 1) (1 / 2)) ∧
      (0 < monopolyRevenue (paretoMeasure 1 1) ∧
        IsMonopolyQuantile (paretoMeasure 1 1) 1 ∧
        IsMonopolyReserve (paretoMeasure 1 1) 1) := by
  have hD := monopolyRevenue_dirac_of_nonneg zero_le_one
  have hU := monopolyRevenue_uniformMeasure_zero_one
  have hP := monopolyRevenue_paretoMeasure_one zero_lt_one
  have hqU : IsMonopolyQuantile (TauCeti.Probability.uniformMeasure 0 1) (1 / 2) :=
    (isMonopolyQuantile_iff _ _).mpr ⟨by norm_num, by norm_num, by
      rw [revenueCurve_uniformMeasure zero_lt_one (by norm_num), hU]; norm_num⟩
  have hqP : IsMonopolyQuantile (paretoMeasure 1 1) 1 :=
    (isMonopolyQuantile_iff _ _).mpr ⟨zero_le_one, le_rfl,
      (revenueCurve_paretoMeasure_one zero_lt_one ⟨zero_le_one, le_rfl⟩).trans hP.symm⟩
  refine ⟨⟨by rw [hD]; exact zero_lt_one, by simp [hD], ⟨zero_le_one, 1, by simp [hD], by simp⟩⟩,
    ⟨by rw [hU]; norm_num, hqU, ⟨by norm_num, 1 / 2, hqU, ?_⟩⟩,
    ⟨by rw [hP]; exact zero_lt_one, hqP, ⟨zero_le_one, 1, hqP, ?_⟩⟩⟩
  · rw [demandQuantileVal_apply, upperQuantile_uniformMeasure zero_lt_one (by norm_num)]
    norm_num
  · rw [demandQuantileVal_apply, sub_self,
      upperQuantile_paretoMeasure zero_lt_one one_pos ⟨le_rfl, zero_lt_one⟩]; norm_num

end Examples

end MechanismDesign
