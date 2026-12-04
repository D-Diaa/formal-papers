module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.MeasureTheory.Covering.Besicovitch
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.SeparableMeasure

import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Function.Lp.Duality
import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Characterization of $L^1 \to L^q$ Integral Operators ($1 \le q \le \infty$)

This module proves the sufficiency and necessity characterization of $L^1(\mu) \to L^q(\nu)$
boundedness for integral operators $(Tf)(y) = \int k(z, y) f(z)\,\mathrm{d}\mu(z)$ on general
measure spaces ($1 \le q \le \infty$), together with Bochner-to-Lebesgue integral comparison
lemmas shared across integral operator inequalities.

## Main declarations

* `MeasureTheory.ae_integrable_mul_of_eLpNorm_lintegral_lt_top`,
  `MeasureTheory.eLpNorm_integral_mul_le_lintegral`: general Bochner-to-lintegral bridges.
* `MeasureTheory.eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le`,
  `MeasureTheory.ae_integrable_mul_of_ae_eLpNorm_le`,
  `MeasureTheory.eLpNorm_integral_mul_le_of_ae_eLpNorm_le`,
  `MeasureTheory.memLp_integral_mul_of_ae_eLpNorm_le`:
  Minkowski sufficiency for $1 \le q \le \infty$.
* `MeasureTheory.eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_continuousOn`,
  `MeasureTheory.forall_mem_eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_continuousOn`,
  `MeasureTheory.forall_mem_eLpNorm_le_of_forall_eLpNorm_integral_mul_le_restrict`:
  pointwise necessity for continuous kernels.
* `MeasureTheory.ae_eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_vitaliFamily`,
  `MeasureTheory.ae_eLpNorm_le_of_forall_eLpNorm_integral_mul_le`,
  `MeasureTheory.forall_memLp_one_integral_mul_bound_iff`:
  general measurable a.e. necessity via Vitali/Besicovitch differentiation and $L^q$–$L^{q'}$
  duality on separable $\sigma$-finite spaces.

## References

* T. Tao, *Harmonic Analysis* (UCLA 247A Lecture Notes), Proposition 5.2.
* G. B. Folland, *Real Analysis*, 2nd ed., Chapter 6.
-/

public noncomputable section

open Filter Function Set Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section BochnerBridge

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

private lemma ae_aemeasurable_left [SFinite ν] {K : α → β → ℝ≥0∞}
    (hK : AEMeasurable (uncurry K) (μ.prod ν)) : ∀ᵐ z ∂μ, AEMeasurable (K z) ν :=
  (Measure.ae_ae_of_ae_prod hK.ae_eq_mk).mono fun _ h ↦
    (hK.measurable_mk.comp measurable_prodMk_left).aemeasurable.congr (h.mono fun _ h ↦ h.symm)

private lemma ae_aestronglyMeasurable_left [SFinite ν] {E : Type*} [TopologicalSpace E]
    {k : α → β → E} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν)) :
    ∀ᵐ z ∂μ, AEStronglyMeasurable (k z) ν :=
  (Measure.ae_ae_of_ae_prod hk.ae_eq_mk).mono fun _ h ↦
    (hk.stronglyMeasurable_mk.comp_measurable measurable_prodMk_left).aestronglyMeasurable.congr
      (h.mono fun _ h ↦ h.symm)

private lemma ae_aestronglyMeasurable_right [SFinite μ] [SFinite ν] {E : Type*} [TopologicalSpace E]
    {k : α → β → E} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν)) :
    ∀ᵐ y ∂ν, AEStronglyMeasurable (fun z ↦ k z y) μ :=
  (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν)
    (ν := μ)).quasiMeasurePreserving.ae hk.ae_eq_mk)).mono fun _ h ↦
      (hk.stronglyMeasurable_mk.comp_measurable measurable_prodMk_right).aestronglyMeasurable.congr
        (h.mono fun _ h ↦ h.symm)

private lemma ae_lt_top_of_eLpNorm_lt_top {f : β → ℝ≥0∞} {q : ℝ≥0∞} (hq0 : q ≠ 0)
    (hf : eLpNorm f q ν < ∞) : ∀ᵐ y ∂ν, f y < ∞ := by
  have hfm : AEStronglyMeasurable f ν := by
    by_contra hnot; rw [eLpNorm_of_not_aestronglyMeasurable hnot] at hf; exact (lt_irrefl ∞) hf
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hfm] at hf
    exact (ae_le_eLpNormEssSup (f := f) (μ := ν)).mono fun _ hy ↦
      (by simpa [eNorm_eq_self] using hy : f _ ≤ eLpNormEssSup f ν).trans_lt hf
  · have hr0 : 0 < q.toReal := ENNReal.toReal_pos hq0 hq_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hfm] at hf
    have hint_lt : ∫⁻ y, f y ^ q.toReal ∂ν < ∞ := by
      have hpow := ENNReal.rpow_lt_rpow hf hr0
      rw [one_div, ENNReal.rpow_inv_rpow hr0.ne', ENNReal.top_rpow_of_pos hr0] at hpow
      simpa only [eNorm_eq_self] using hpow
    exact (ae_lt_top' (hfm.aemeasurable.pow_const q.toReal) hint_lt.ne).mono fun _ hy ↦ by
      by_contra htop; rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos hr0] at hy; exact (lt_irrefl ∞) hy

/-- If the extended-real integral operator `y ↦ ∫⁻ z, ‖k z y‖ₑ * ‖f z‖ₑ ∂μ` has finite `L^q(ν)`
norm for some `q ≠ 0`, then `z ↦ k z y * f z` is `μ`-integrable for `ν`-almost every `y`. -/
theorem ae_integrable_mul_of_eLpNorm_lintegral_lt_top {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {p q : ℝ≥0∞} (hq0 : q ≠ 0) {f : α → 𝕜} (hf : MemLp f p μ)
    (hbound : eLpNorm (fun y ↦ ∫⁻ z, ‖k z y‖ₑ * ‖f z‖ₑ ∂μ) q ν < ∞) :
    ∀ᵐ y ∂ν, Integrable (fun z ↦ k z y * f z) μ := by
  filter_upwards [ae_lt_top_of_eLpNorm_lt_top hq0 hbound,
    ae_aestronglyMeasurable_right hk] with y hy hky
  exact ⟨hky.mul hf.aestronglyMeasurable, by simpa only [HasFiniteIntegral, eNorm_mul] using hy⟩

/-- Pointwise Bochner-to-lintegral domination in `L^q(ν)` for any integral operator with jointly
`AEStronglyMeasurable` kernel `k` and `f ∈ L^p(μ)`. -/
theorem eLpNorm_integral_mul_le_lintegral {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {p q : ℝ≥0∞} {f : α → 𝕜} (hf : MemLp f p μ) :
    eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤
      eLpNorm (fun y ↦ ∫⁻ z, ‖k z y‖ₑ * ‖f z‖ₑ ∂μ) q ν := by
  have hprod : AEStronglyMeasurable (uncurry fun y z ↦ k z y * f z) (ν.prod μ) :=
    (hk.mul hf.aestronglyMeasurable.comp_fst).comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving
  exact eLpNorm_mono_eNorm_ae hprod.integral_prod_right' (Eventually.of_forall fun _ ↦ by
    rw [eNorm_eq_self]
    exact (eNorm_integral_le_lintegral_eNorm _).trans_eq (by simp only [eNorm_mul]))

end BochnerBridge

section L1ToLqSufficiency

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α} {ν : Measure β}

/-- **Nonnegative $L^1 \to L^q$ integral operator bound ($1 \le q \le \infty$).** -/
theorem eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le [SFinite μ] [SFinite ν]
    {K : α → β → ℝ≥0∞} (hK : AEMeasurable (uncurry K) (μ.prod ν))
    {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0∞} (hC : ∀ᵐ z ∂μ, eLpNorm (K z) q ν ≤ C)
    {g : α → ℝ≥0∞} (hg : AEMeasurable g μ) :
    eLpNorm (fun y ↦ ∫⁻ z, K z y * g z ∂μ) q ν ≤ C * eLpNorm g 1 μ := by
  have hmeas_int : AEMeasurable (fun y ↦ ∫⁻ z, K z y * g z ∂μ) ν :=
    (hK.mul hg.comp_fst).lintegral_prod_left'
  rw [eLpNorm_one_eq_lintegral_eNorm hg.aestronglyMeasurable]; simp only [eNorm_eq_self]
  rcases eq_or_ne q ∞ with rfl | hq_top
  · rw [eLpNorm_exponent_top hmeas_int.aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
    have hmk : ∀ᵐ p ∂(μ.prod ν), hK.mk (uncurry K) p ≤ C := by
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hK.measurable_mk measurable_const)]
      filter_upwards [hC, ae_aemeasurable_left hK, Measure.ae_ae_of_ae_prod hK.ae_eq_mk]
        with z hz hKz hzeq
      rw [eLpNorm_exponent_top hKz.aestronglyMeasurable] at hz
      filter_upwards [hzeq, ae_le_eLpNormEssSup (f := K z) (μ := ν)] with y hy hyC
      rw [← hy]
      exact (by simpa [eNorm_eq_self] using hyC : K z y ≤ eLpNormEssSup (K z) ν).trans hz
    exact (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := ν)
      (ν := μ)).quasiMeasurePreserving.ae ((hK.ae_eq_mk.and hmk).mono
        fun _ ⟨h1, h2⟩ ↦ h1.le.trans h2))).mono fun _ hy ↦ by
      rw [eNorm_eq_self]
      exact (lintegral_mono_ae (hy.mono fun _ hz ↦ mul_le_mul_left hz _)).trans_eq
        (lintegral_const_mul'' C hg)
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hr : 1 ≤ q.toReal := by simpa using ENNReal.toReal_mono hq_top hq
    have hr0 : 0 < q.toReal := zero_lt_one.trans_le hr
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hmeas_int.aestronglyMeasurable]
    simp only [eNorm_eq_self]
    have hswap : AEMeasurable (uncurry fun y z ↦ K z y * g z) (ν.prod μ) :=
      (hK.mul hg.comp_fst).comp_quasiMeasurePreserving
        (Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving
    refine (TauCeti.lintegral_Lp_lintegral_le (μ := ν) (ν := μ) hswap hr).trans <|
      (lintegral_mono_ae ?_).trans_eq (lintegral_const_mul'' C hg)
    filter_upwards [hC, ae_aemeasurable_left hK] with z hz hKz
    simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hr0.le]
    rw [lintegral_mul_const'' _ (hKz.pow_const q.toReal),
      ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.2 hr0.le), one_div,
      ENNReal.rpow_rpow_inv hr0.ne',
      ← (by rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq0 hq_top hKz.aestronglyMeasurable, one_div]
            simp only [eNorm_eq_self] :
          eLpNorm (K z) q ν = (∫⁻ y, K z y ^ q.toReal ∂ν) ^ q.toReal⁻¹)]
    exact mul_le_mul_left hz _

private lemma ae_eLpNorm_enorm_le {𝕜 : Type*} [RCLike 𝕜] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν)) {q C : ℝ≥0∞}
    (hC : ∀ᵐ z ∂μ, eLpNorm (k z) q ν ≤ C) : ∀ᵐ z ∂μ, eLpNorm (fun y ↦ ‖k z y‖ₑ) q ν ≤ C :=
  (hC.and (ae_aestronglyMeasurable_left hk)).mono fun z ⟨hz, hkz⟩ ↦ by rwa [eLpNorm_eNorm (k z) hkz]

/-- **Almost-everywhere integrability for $L^1 \to L^q$ integral operators
($1 \le q \le \infty$).** -/
theorem ae_integrable_mul_of_ae_eLpNorm_le {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0∞} (hC_top : C ≠ ∞)
    (hC : ∀ᵐ z ∂μ, eLpNorm (k z) q ν ≤ C) {f : α → 𝕜} (hf : MemLp f 1 μ) :
    ∀ᵐ y ∂ν, Integrable (fun z ↦ k z y * f z) μ :=
  ae_integrable_mul_of_eLpNorm_lintegral_lt_top hk (zero_lt_one.trans_le hq).ne' hf <|
    (eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le hk.eNorm hq (ae_eLpNorm_enorm_le hk hC)
      hf.aestronglyMeasurable.eNorm).trans_lt (by
        rw [eLpNorm_eNorm f hf.aestronglyMeasurable]
        exact ENNReal.mul_lt_top hC_top.lt_top hf.eLpNorm_lt_top)

/-- **Bochner $L^1 \to L^q$ integral operator bound ($1 \le q \le \infty$).** -/
theorem eLpNorm_integral_mul_le_of_ae_eLpNorm_le {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0∞} (hC : ∀ᵐ z ∂μ, eLpNorm (k z) q ν ≤ C)
    {f : α → 𝕜} (hf : MemLp f 1 μ) :
    eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤ C * eLpNorm f 1 μ :=
  (eLpNorm_integral_mul_le_lintegral hk hf).trans <|
    (eLpNorm_lintegral_mul_le_of_ae_eLpNorm_le hk.eNorm hq (ae_eLpNorm_enorm_le hk hC)
      hf.aestronglyMeasurable.eNorm).trans_eq (by rw [eLpNorm_eNorm f hf.aestronglyMeasurable])

/-- Membership in $L^q(\nu)$ for an $L^1 \to L^q$ integral operator ($1 \le q \le \infty$). -/
theorem memLp_integral_mul_of_ae_eLpNorm_le {𝕜 : Type*} [RCLike 𝕜] [SFinite μ] [SFinite ν]
    {k : α → β → 𝕜} (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν))
    {q : ℝ≥0∞} (hq : 1 ≤ q) {C : ℝ≥0∞} (hC_top : C ≠ ∞)
    (hC : ∀ᵐ z ∂μ, eLpNorm (k z) q ν ≤ C) {f : α → 𝕜} (hf : MemLp f 1 μ) :
    MemLp (fun y ↦ ∫ z, k z y * f z ∂μ) q ν :=
  memLp_iff.2 ((eLpNorm_integral_mul_le_of_ae_eLpNorm_le hk hq hC hf).trans_lt
    (ENNReal.mul_lt_top hC_top.lt_top hf.eLpNorm_lt_top))

end L1ToLqSufficiency

section L1ToLqNecessity

private lemma eLpNorm_normalizedIndicator_one {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hpos : 0 < μ s) (hfin : μ s < ∞) :
    eLpNorm (s.indicator (fun _ ↦ (((μ.real s)⁻¹ : ℝ) : 𝕜))) 1 μ = 1 := by
  have hreal_pos : 0 < μ.real s := ENNReal.toReal_pos hpos.ne' hfin.ne
  rw [eLpNorm_indicator_const hs.nullMeasurableSet one_ne_zero ENNReal.one_ne_top]
  simp only [ENNReal.toReal_one, div_one, ENNReal.rpow_one]
  rw [← ofReal_norm, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hreal_pos),
    ENNReal.ofReal_inv_of_pos hreal_pos, measureReal_def, ENNReal.ofReal_toReal hfin.ne,
    ENNReal.inv_mul_cancel hpos.ne' hfin.ne]

private lemma memLp_normalizedIndicator_one {α 𝕜 : Type*} [MeasurableSpace α] [RCLike 𝕜]
    {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (hpos : 0 < μ s) (hfin : μ s < ∞) :
    MemLp (s.indicator (fun _ ↦ (((μ.real s)⁻¹ : ℝ) : 𝕜))) 1 μ := by
  rw [memLp_iff, eLpNorm_normalizedIndicator_one hs hpos hfin]; exact ENNReal.one_lt_top

private lemma integral_mul_normalizedIndicator_eq_setAverage {α 𝕜 : Type*} [MeasurableSpace α]
    [RCLike 𝕜] {μ : Measure α} {s : Set α} (hs : MeasurableSet s) (g : α → 𝕜) :
    ∫ z, g z * s.indicator (fun _ ↦ (((μ.real s)⁻¹ : ℝ) : 𝕜)) z ∂μ = ⨍ z in s, g z ∂μ := by
  rw [show (fun z ↦ g z * s.indicator (fun _ ↦ (((μ.real s)⁻¹ : ℝ) : 𝕜)) z) =
      s.indicator (fun z ↦ g z * (((μ.real s)⁻¹ : ℝ) : 𝕜)) by
        ext z; by_cases hz : z ∈ s <;> simp [hz],
    integral_indicator hs, integral_mul_const, setAverage_eq, mul_comm, RCLike.real_smul_eq_coe_mul]

/-- **Pointwise continuous-kernel converse of the $L^1 \to L^q$ bound.** -/
theorem eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_continuousOn
    {α β 𝕜 : Type*} [TopologicalSpace α] [FirstCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] {ν : Measure β}
    {U : Set α} (hU : IsOpen U) {z₀ : α} (hz₀ : z₀ ∈ U) (hsupp : ∀ s ∈ 𝓝 z₀, 0 < μ s)
    {k : α → β → 𝕜} (hk : ∀ᵐ y ∂ν, ContinuousOn (fun z ↦ k z y) U) {q M : ℝ≥0∞}
    (hM : ∀ f : α → 𝕜, MemLp f 1 μ →
      eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤ M * eLpNorm f 1 μ) :
    eLpNorm (k z₀) q ν ≤ M := by
  rcases eq_or_ne M ∞ with rfl | hM_top; · exact le_top
  obtain ⟨W₀, hW₀_nhds, hW₀_fin⟩ := μ.finiteAt_nhds z₀
  set W : Set α := interior W₀ ∩ U
  have hW_fin : μ W < ∞ := (measure_mono (inter_subset_left.trans interior_subset)).trans_lt hW₀_fin
  obtain ⟨B, hB⟩ := exists_antitone_basis (𝓝 z₀)
  set a : ℕ → Set α := fun n ↦ interior (B n) ∩ W
  have ha_open : ∀ n, IsOpen (a n) := fun _ ↦ isOpen_interior.inter (isOpen_interior.inter hU)
  have ha_pos : ∀ n, 0 < μ (a n) := fun n ↦ hsupp _ ((ha_open n).mem_nhds
    ⟨mem_interior_iff_mem_nhds.2 (hB.mem n), mem_interior_iff_mem_nhds.2 hW₀_nhds, hz₀⟩)
  have ha_fin : ∀ n, μ (a n) < ∞ := fun _ ↦ (measure_mono inter_subset_right).trans_lt hW_fin
  set g : ℕ → β → 𝕜 := fun n y ↦
    ∫ z, k z y * (a n).indicator (fun _ ↦ (((μ.real (a n))⁻¹ : ℝ) : 𝕜)) z ∂μ
  have hg_bound : ∀ n, eLpNorm (g n) q ν ≤ M := fun n ↦ by
    have h1 := hM _ (memLp_normalizedIndicator_one (ha_open n).measurableSet (ha_pos n) (ha_fin n))
    rwa [eLpNorm_normalizedIndicator_one (ha_open n).measurableSet (ha_pos n) (ha_fin n),
      mul_one] at h1
  have hg_meas : ∀ n, AEStronglyMeasurable (g n) ν := fun n ↦ by
    by_contra hnot; have h := hg_bound n
    rw [eLpNorm_of_not_aestronglyMeasurable hnot] at h; exact hM_top (top_le_iff.1 h)
  have htendsto : ∀ᵐ y ∂ν, Tendsto (fun n ↦ g n y) atTop (𝓝 (k z₀ y)) := by
    filter_upwards [hk] with y hy
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hBN⟩ := hB.mem_iff.1
      ((hy.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds (Metric.ball_mem_nhds _ (half_pos hε)))
    refine ⟨N, fun n hn ↦ ?_⟩
    have han_sub : a n ⊆ {z | dist (k z y) (k z₀ y) < ε / 2} :=
      (inter_subset_left.trans interior_subset).trans ((hB.antitone hn).trans hBN)
    have : IsFiniteMeasure (μ.restrict (a n)) := ⟨by simpa using ha_fin n⟩
    have haesm : AEStronglyMeasurable (fun z ↦ k z y) (μ.restrict (a n)) :=
      (hy.mono (inter_subset_right.trans inter_subset_right)).aestronglyMeasurable
        (ha_open n).measurableSet
    have hint : IntegrableOn (fun z ↦ k z y) (a n) μ :=
      (memLp_top_of_bound haesm (‖k z₀ y‖ + ε / 2) ((ae_restrict_iff' (ha_open n).measurableSet).2
        (Eventually.of_forall fun z hz ↦ by
          have hlt : ‖k z y - k z₀ y‖ < ε / 2 := by simpa [dist_eq_norm] using han_sub hz
          linarith [norm_sub_norm_le (k z y) (k z₀ y)]))).integrable le_top
    have hsmul_k : ∀ {f : α → 𝕜}, Integrable f (μ.restrict (a n)) →
        Integrable f ((μ (a n))⁻¹ • μ.restrict (a n)) := fun hf ↦
      (integrable_inv_smul_measure (μ := μ.restrict (a n)) (ha_pos n).ne' (ha_fin n).ne).2 hf
    have hsmul_r : ∀ {f : α → ℝ}, Integrable f (μ.restrict (a n)) →
        Integrable f ((μ (a n))⁻¹ • μ.restrict (a n)) := fun hf ↦
      (integrable_inv_smul_measure (μ := μ.restrict (a n)) (ha_pos n).ne' (ha_fin n).ne).2 hf
    have hconst := integrableOn_const (μ := μ) (s := a n) (C := k z₀ y) (ha_fin n).ne
    rw [show g n y = ⨍ z in a n, k z y ∂μ from
      integral_mul_normalizedIndicator_eq_setAverage (ha_open n).measurableSet (fun z ↦ k z y),
      dist_eq_norm, ← setAverage_const (ha_pos n).ne' (ha_fin n).ne (k z₀ y),
      setAverage_eq', setAverage_eq', ← integral_sub (hsmul_k hint) (hsmul_k hconst)]
    calc ‖∫ z, (k z y - k z₀ y) ∂((μ (a n))⁻¹ • μ.restrict (a n))‖
        ≤ ∫ z, ‖k z y - k z₀ y‖ ∂((μ (a n))⁻¹ • μ.restrict (a n)) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, (ε / 2) ∂((μ (a n))⁻¹ • μ.restrict (a n)) := integral_mono_ae
          (hsmul_r (hint.sub hconst).norm) (hsmul_r (integrableOn_const (ha_fin n).ne))
          (Measure.ae_smul_measure ((ae_restrict_iff' (ha_open n).measurableSet).2
            (Eventually.of_forall fun _ hz ↦
              le_of_lt (by simpa [dist_eq_norm] using han_sub hz))) _)
      _ = ε / 2 := by rw [← setAverage_eq', setAverage_const (ha_pos n).ne' (ha_fin n).ne (ε / 2)]
      _ < ε := half_lt_self hε
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall hg_bound) hg_meas
    (aestronglyMeasurable_of_tendsto_ae atTop hg_meas htendsto) htendsto

/-- Pointwise continuous-kernel converse on an open set for an open-positive measure. -/
theorem forall_mem_eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_continuousOn
    {α β 𝕜 : Type*} [TopologicalSpace α] [FirstCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure] {ν : Measure β}
    {U : Set α} (hU : IsOpen U) {k : α → β → 𝕜} (hk : ∀ᵐ y ∂ν, ContinuousOn (fun z ↦ k z y) U)
    {q M : ℝ≥0∞}
    (hM : ∀ f : α → 𝕜, MemLp f 1 μ →
      eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤ M * eLpNorm f 1 μ) :
    ∀ z ∈ U, eLpNorm (k z) q ν ≤ M := fun _ hz ↦
  eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_continuousOn hU hz
    (fun _ hs ↦ μ.measure_pos_of_mem_nhds hs) hk hM

/-- Pointwise continuous-kernel converse for a measure restricted to an open set `U`. -/
theorem forall_mem_eLpNorm_le_of_forall_eLpNorm_integral_mul_le_restrict
    {α β 𝕜 : Type*} [TopologicalSpace α] [FirstCountableTopology α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {ρ : Measure α} [IsLocallyFiniteMeasure ρ] [ρ.IsOpenPosMeasure] {ν : Measure β}
    {U : Set α} (hU : IsOpen U) {k : α → β → 𝕜} (hk : ∀ᵐ y ∂ν, ContinuousOn (fun z ↦ k z y) U)
    {q M : ℝ≥0∞}
    (hM : ∀ f : α → 𝕜, MemLp f 1 (ρ.restrict U) →
      eLpNorm (fun y ↦ ∫ z, k z y * f z ∂(ρ.restrict U)) q ν ≤ M * eLpNorm f 1 (ρ.restrict U)) :
    ∀ z ∈ U, eLpNorm (k z) q ν ≤ M := fun _ hz ↦
  eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_continuousOn hU hz
    (fun _ hs ↦ by
      rw [Measure.restrict_apply' hU.measurableSet]
      exact ρ.measure_pos_of_mem_nhds (Filter.inter_mem hs (hU.mem_nhds hz))) hk hM

private def radialClamp {𝕜 : Type*} [RCLike 𝕜] (R : ℝ) (w : 𝕜) : 𝕜 :=
  if ‖w‖ ≤ R then w else (R / ‖w‖ : ℝ) • w

private lemma norm_radialClamp_le {𝕜 : Type*} [RCLike 𝕜] {R : ℝ} (hR : 0 ≤ R) (w : 𝕜) :
    ‖radialClamp R w‖ ≤ R := by
  unfold radialClamp; split_ifs with h; · exact h
  · have hw : 0 < ‖w‖ := hR.trans_lt (not_le.1 h)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR hw.le), div_mul_cancel₀ _ hw.ne']

private lemma norm_radialClamp_le_norm {𝕜 : Type*} [RCLike 𝕜] {R : ℝ} (hR : 0 ≤ R) (w : 𝕜) :
    ‖radialClamp R w‖ ≤ ‖w‖ := by
  by_cases h : ‖w‖ ≤ R
  · simp [radialClamp, h]
  · exact (norm_radialClamp_le hR w).trans (not_le.1 h).le

private lemma norm_radialClamp_sub_le {𝕜 : Type*} [RCLike 𝕜] {R : ℝ} (hR : 0 ≤ R)
    {w z : 𝕜} (hz : ‖z‖ ≤ R) : ‖radialClamp R w - z‖ ≤ 2 * ‖w - z‖ := by
  unfold radialClamp; split_ifs with h; · linarith [norm_nonneg (w - z)]
  · have hw : R < ‖w‖ := not_le.1 h; have hwpos : 0 < ‖w‖ := hR.trans_lt hw
    have h1 : ‖(R / ‖w‖ : ℝ) • w - w‖ = ‖w‖ - R := by
      rw [show (R / ‖w‖ : ℝ) • w - w = (R / ‖w‖ - 1 : ℝ) • w by rw [sub_smul, one_smul], norm_smul,
        Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 ((div_le_one hwpos).2 hw.le)), neg_sub,
        sub_mul, one_mul, div_mul_cancel₀ _ hwpos.ne']
    have htri := norm_add_le ((R / ‖w‖ : ℝ) • w - w) (w - z)
    rw [show ((R / ‖w‖ : ℝ) • w - w) + (w - z) = (R / ‖w‖ : ℝ) • w - z by abel] at htri
    linarith [norm_sub_norm_le w z]

private lemma stronglyMeasurable_radialClamp {β 𝕜 : Type*} [MeasurableSpace β] [RCLike 𝕜]
    (R : ℝ) {g : β → 𝕜} (hg : StronglyMeasurable g) :
    StronglyMeasurable (fun y ↦ radialClamp R (g y)) :=
  StronglyMeasurable.ite (measurableSet_le hg.norm.measurable measurable_const) hg
    ((measurable_const.div hg.norm.measurable).stronglyMeasurable.smul hg)

private lemma eLpNorm_le_of_dense_clamped_pairing {β 𝕜 : Type*} [MeasurableSpace β] [RCLike 𝕜]
    {ν : Measure β} [SigmaFinite ν] {q q' pDense : ℝ≥0∞} [q.HolderConjugate q']
    [hpDense_ge1 : Fact (1 ≤ pDense)] (hpDense_eq : pDense = if q = 1 then 1 else q')
    {D : Set (Lp 𝕜 pDense ν)} (hD_dense : Dense D) {h : β → 𝕜} (hh_int : Integrable h ν)
    {M : ℝ≥0∞} (hM_top : M ≠ ∞)
    (hD_pair : ∀ d ∈ D, ∀ R : ℚ≥0,
      ‖∫ y, h y * radialClamp (R : ℝ) ((Lp.aestronglyMeasurable d).mk d y) ∂ν‖ₑ ≤
        M * (if q = 1 then ENNReal.ofReal (R : ℝ) else eLpNorm (d : β → 𝕜) q' ν)) :
    eLpNorm h q ν ≤ M := by
  let rep : Lp 𝕜 pDense ν → β → 𝕜 := fun d ↦ (Lp.aestronglyMeasurable d).mk d
  have hpair_of_bd : ∀ (g : β → 𝕜) (R : ℚ≥0), MemLp g pDense ν → (∀ᵐ y ∂ν, ‖g y‖ ≤ (R : ℝ)) →
      ‖∫ y, h y * g y ∂ν‖ₑ ≤
        M * (if q = 1 then ENNReal.ofReal (R : ℝ) else eLpNorm g q' ν) := by
    intro g R hg_mem hg_bd; have hR0 : (0 : ℝ) ≤ (R : ℝ) := NNRat.cast_nonneg R
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.1 (hD_dense (hg_mem.toLp g))
    have hu_norm : Tendsto (fun i ↦ eLpNorm (u i : β → 𝕜) pDense ν) atTop
        (𝓝 (eLpNorm g pDense ν)) := by
      have h2 := (ENNReal.continuous_ofReal.tendsto _).comp
        ((continuous_norm.tendsto _).comp hu_tend)
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
        eLpNorm_congr_ae hg_mem.coeFn_toLp] at h2
      exact h2.congr' (Eventually.of_forall fun _ ↦ by
        simp [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)])
    have h2u : Tendsto (fun i ↦ (2 : ℝ≥0∞) * eLpNorm ((u i : β → 𝕜) - g) pDense ν)
        atTop (𝓝 0) := by
      simpa only [mul_zero] using
        ENNReal.Tendsto.const_mul (a := (2 : ℝ≥0∞))
          ((Lp.tendsto_Lp_iff_tendsto_eLpNorm u g hg_mem).1 hu_tend) (Or.inr ENNReal.ofNat_ne_top)
    have hclamp_eLp : Tendsto (fun i ↦
        eLpNorm (fun y ↦ radialClamp (R : ℝ) (rep (u i) y) - g y) pDense ν) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2u
        (fun _ ↦ zero_le) (fun i ↦
          (eLpNorm_mono_ae ((stronglyMeasurable_radialClamp (R : ℝ)
            (Lp.aestronglyMeasurable (u i)).stronglyMeasurable_mk).aestronglyMeasurable.sub
            hg_mem.aestronglyMeasurable) (g := (2 : ℝ) • ((u i : β → 𝕜) - g))
            (((Lp.aestronglyMeasurable (u i)).ae_eq_mk.and hg_bd).mono fun y ⟨hy1, hy2⟩ ↦ by
              simpa [rep, ← hy1, norm_smul] using norm_radialClamp_sub_le hR0 hy2)).trans_eq (by
                rw [eLpNorm_const_smul, ← ofReal_norm]; simp))
    obtain ⟨φ, hφ_mono, hφ_ae⟩ := (tendstoInMeasure_of_tendsto_eLpNorm
      (zero_lt_one.trans_le hpDense_ge1.elim).ne' hclamp_eLp).exists_seq_tendsto_ae
    have hlim_lhs := continuous_eNorm.continuousAt.tendsto.comp
      (tendsto_integral_of_dominated_convergence
        (F := fun i y ↦ h y * radialClamp (R : ℝ) (rep (u (φ i)) y))
        (f := fun y ↦ h y * g y)
        (fun y ↦ ‖h y‖ * (R : ℝ))
        (fun i ↦ hh_int.aestronglyMeasurable.mul (stronglyMeasurable_radialClamp (R : ℝ)
          (Lp.aestronglyMeasurable (u (φ i))).stronglyMeasurable_mk).aestronglyMeasurable)
        (hh_int.norm.mul_const (R : ℝ))
        (fun _ ↦ Eventually.of_forall fun _ ↦ by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_radialClamp_le hR0 _) (norm_nonneg _))
        (hφ_ae.mono fun _ hy ↦ tendsto_const_nhds.mul hy))
    by_cases hq1 : q = 1
    · simp only [hq1, ↓reduceIte]
      exact le_of_tendsto hlim_lhs (Eventually.of_forall fun i ↦ by
        simpa [hq1] using hD_pair (u (φ i)) (hu_mem (φ i)) R)
    · have hpq' : pDense = q' := by simpa [hq1] using hpDense_eq
      simp only [hq1, ↓reduceIte, ← hpq']
      exact le_of_tendsto_of_tendsto hlim_lhs
        (ENNReal.Tendsto.const_mul (hu_norm.comp hφ_mono.tendsto_atTop) (Or.inr hM_top))
        (Eventually.of_forall fun i ↦ by
          simpa [hq1, ← hpq'] using hD_pair (u (φ i)) (hu_mem (φ i)) R)
  rcases eq_or_ne q ∞ with rfl | hq_top
  · have hq'1 : q' = 1 := (ENNReal.HolderConjugate.eq_top_iff_eq_one ∞ q').1 rfl
    refine hh_int.aestronglyMeasurable.eLpNorm_top_le_of_forall_enorm_integral_mul_le fun g hg ↦ ?_
    let C₀ : ℝ≥0 := g.range.sup (‖·‖₊)
    obtain ⟨R, hR⟩ := exists_nat_gt (C₀ : ℝ)
    simpa [hq'1] using hpair_of_bd g (R : ℚ≥0) (by simpa [hpDense_eq, hq'1] using hg)
      (Eventually.of_forall fun y ↦
        (NNReal.coe_le_coe.2 (Finset.le_sup (f := fun c ↦ ‖c‖₊)
          (SimpleFunc.mem_range_self g y))).trans (by exact_mod_cast hR.le))
  · refine hh_int.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := 𝕜)
      (q' := q') hq_top fun g s hs hsupp hg_top ↦ ?_
    rw [show ‖∫ y, inner 𝕜 (h y) (g y) ∂ν‖ₑ = ‖∫ y, h y * star (g y) ∂ν‖ₑ by
      have h1 : ∀ y, inner 𝕜 (h y) (g y) = star (h y * star (g y)) := fun y ↦ by
        simp [RCLike.inner_apply, mul_comm]
      simp_rw [h1, RCLike.star_def, integral_conj, RCLike.eNorm_conj]]
    have hsg_sm := continuous_star.comp_aestronglyMeasurable hg_top.aestronglyMeasurable
    have hsg_norm : ∀ p : ℝ≥0∞, eLpNorm (fun y ↦ star (g y)) p ν = eLpNorm g p ν := fun _ ↦
      le_antisymm (eLpNorm_mono_ae hsg_sm (Eventually.of_forall fun _ ↦ by simp))
        (eLpNorm_mono_ae hg_top.aestronglyMeasurable (Eventually.of_forall fun _ ↦ by simp))
    have hsg_pDense : MemLp (fun y ↦ star (g y)) pDense ν :=
      (memLp_iff.2 (hsg_norm ∞ ▸ hg_top.eLpNorm_lt_top)).mono_exponent_of_measure_support_ne_top
        (fun y hy ↦ by simp [hsupp y hy]) hs le_top
    have hae_bd : ∀ R : ℝ, (eLpNorm g ∞ ν).toReal ≤ R → ∀ᵐ y ∂ν, ‖star (g y)‖ ≤ R := fun R hR ↦
      (ae_le_eLpNormEssSup (f := g) (μ := ν)).mono fun y hy ↦ by
        rw [norm_star]
        have h2 := ENNReal.toReal_mono hg_top.eLpNorm_lt_top.ne
          (by rw [ofReal_norm, eLpNorm_exponent_top hg_top.aestronglyMeasurable]; exact hy :
            ENNReal.ofReal ‖g y‖ ≤ eLpNorm g ∞ ν)
        rw [ENNReal.toReal_ofReal (norm_nonneg _)] at h2; exact h2.trans hR
    by_cases hq1 : q = 1
    · rw [(ENNReal.HolderConjugate.eq_top_iff_eq_one q' q).2 hq1]
      refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
      have hε_pos : (0 : ℝ) < (ε : ℝ) := NNReal.coe_pos.2 hε
      set mR : ℝ := M.toReal; have hmR : 0 ≤ mR := ENNReal.toReal_nonneg
      have hε_div : 0 < (ε : ℝ) / (mR + 1) := div_pos hε_pos (by positivity)
      obtain ⟨R, hR_lo, hR_hi⟩ := exists_rat_btwn
        (lt_add_of_pos_right (eLpNorm g ∞ ν).toReal hε_div)
      let Rnn : ℚ≥0 := ⟨R, by exact_mod_cast (ENNReal.toReal_nonneg.trans hR_lo.le : (0 : ℝ) ≤ R)⟩
      have hpair := hpair_of_bd (fun y ↦ star (g y)) Rnn hsg_pDense (hae_bd R hR_lo.le)
      simp only [hq1, ↓reduceIte] at hpair
      have hR_le : ENNReal.ofReal (Rnn : ℝ) ≤
          eLpNorm g ∞ ν + ENNReal.ofReal ((ε : ℝ) / (mR + 1)) := by
        rw [← ENNReal.ofReal_toReal hg_top.eLpNorm_lt_top.ne,
          ← ENNReal.ofReal_add ENNReal.toReal_nonneg hε_div.le]
        exact ENNReal.ofReal_le_ofReal hR_hi.le
      calc ‖∫ y, h y * star (g y) ∂ν‖ₑ
          ≤ M * eLpNorm g ∞ ν + M * ENNReal.ofReal ((ε : ℝ) / (mR + 1)) :=
            hpair.trans ((mul_le_mul_right hR_le _).trans_eq (mul_add _ _ _))
        _ ≤ M * eLpNorm g ∞ ν + (ε : ℝ≥0∞) := by
            gcongr; rw [show M = ENNReal.ofReal mR from (ENNReal.ofReal_toReal hM_top).symm,
              ← ENNReal.ofReal_mul hmR, ← ENNReal.ofReal_coe_nnreal]
            exact ENNReal.ofReal_le_ofReal (by
              rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
    · obtain ⟨R, hR⟩ := exists_nat_gt (eLpNorm g ∞ ν).toReal
      have hpair := hpair_of_bd (fun y ↦ star (g y)) (R : ℚ≥0) hsg_pDense
        (hae_bd (R : ℝ) (by exact_mod_cast hR.le))
      simpa only [hq1, ↓reduceIte, hsg_norm] using hpair

private lemma ae_vitali_clamped_pairing_bound
    {α β 𝕜 : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
    [BorelSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] (v : VitaliFamily μ)
    {ν : Measure β} [SigmaFinite ν] {q q' pDense : ℝ≥0∞} [q.HolderConjugate q']
    {k : α → β → 𝕜} {k' : α × β → 𝕜} (hk'_sm : StronglyMeasurable k')
    (hk_ae : uncurry k =ᵐ[μ.prod ν] k')
    {U : Set α} (hU_open : IsOpen U) {E : Set β} (hE_meas : MeasurableSet E)
    (hk'_int : IntegrableOn k' (U ×ˢ E) (μ.prod ν)) {M : ℝ≥0∞}
    (hM : ∀ f : α → 𝕜, MemLp f 1 μ →
      eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤ M * eLpNorm f 1 μ)
    (d : Lp 𝕜 pDense ν) (R : ℚ≥0) :
    ∀ᵐ z ∂μ, z ∈ U →
      ‖∫ y, k z y * E.indicator (fun y ↦ radialClamp (R : ℝ)
          ((Lp.aestronglyMeasurable d).mk d y)) y ∂ν‖ₑ ≤
        M * (if q = 1 then ENNReal.ofReal (R : ℝ) else eLpNorm (d : β → 𝕜) q' ν) := by
  have hR0 : (0 : ℝ) ≤ (R : ℝ) := NNRat.cast_nonneg R
  set repd : β → 𝕜 := (Lp.aestronglyMeasurable d).mk d
  set gR : β → 𝕜 := E.indicator (fun y ↦ radialClamp (R : ℝ) (repd y))
  have hgR_sm : StronglyMeasurable gR :=
    (stronglyMeasurable_radialClamp (R : ℝ)
      (Lp.aestronglyMeasurable d).stronglyMeasurable_mk).indicator hE_meas
  have hgR_bd : ∀ y, ‖gR y‖ ≤ (R : ℝ) := fun y ↦ by
    by_cases hy : y ∈ E
    · simpa [gR, hy] using norm_radialClamp_le hR0 (repd y)
    · simpa [gR, hy] using hR0
  have hprod_int : Integrable (fun p : α × β ↦ k' p * gR p.2) ((μ.restrict U).prod ν) := by
    have hsm : AEStronglyMeasurable (fun p : α × β ↦ k' p * gR p.2) ((μ.restrict U).prod ν) :=
      (hk'_sm.mul (hgR_sm.comp_measurable measurable_snd)).aestronglyMeasurable
    refine ⟨hsm, ?_⟩; rw [HasFiniteIntegral]
    have hmono : ∫⁻ p, ‖k' p * gR p.2‖ₑ ∂((μ.restrict U).prod ν) ≤
        ENNReal.ofReal (R : ℝ) * ∫⁻ p, ‖k' p‖ₑ ∂((μ.restrict U).prod (ν.restrict E)) := by
      rw [lintegral_prod _ hsm.eNorm, lintegral_prod _ hk'_sm.eNorm.aemeasurable,
        ← lintegral_const_mul'' _ hk'_sm.eNorm.lintegral_prod_right'.aemeasurable]
      refine lintegral_mono fun w ↦ ?_
      have hm : AEMeasurable (fun y ↦ ‖k' (w, y)‖ₑ) (ν.restrict E) :=
        (hk'_sm.comp_measurable measurable_prodMk_left).eNorm.aemeasurable
      rw [← lintegral_const_mul'' _ hm, ← lintegral_indicator hE_meas]
      refine lintegral_mono fun y ↦ ?_
      by_cases hy : y ∈ E
      · simp only [eNorm_mul, indicator_of_mem hy]; rw [mul_comm]
        exact mul_le_mul_left (ofReal_norm (gR y) ▸ ENNReal.ofReal_le_ofReal (hgR_bd y)) _
      · simp [gR, hy]
    refine hmono.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    have hfin := hk'_int.2; rwa [HasFiniteIntegral, ← Measure.prod_restrict] at hfin
  set F : α → 𝕜 := fun w ↦ ∫ y, k' (w, y) * gR y ∂ν
  have hF_int : Integrable (U.indicator F) μ :=
    (integrable_indicator_iff hU_open.measurableSet).2 hprod_int.integral_prod_left
  have hBound_gR : eLpNorm gR q' ν ≤
      if q = 1 then ENNReal.ofReal (R : ℝ) else eLpNorm (d : β → 𝕜) q' ν := by
    by_cases hq1 : q = 1
    · simp only [hq1, ↓reduceIte]
      rw [(ENNReal.HolderConjugate.eq_top_iff_eq_one q' q).2 hq1,
        eLpNorm_exponent_top hgR_sm.aestronglyMeasurable]
      exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall fun y ↦
        ofReal_norm (gR y) ▸ ENNReal.ofReal_le_ofReal (hgR_bd y))
    · simp only [hq1, ↓reduceIte]; rw [eLpNorm_congr_ae (Lp.aestronglyMeasurable d).ae_eq_mk]
      refine eLpNorm_mono_ae hgR_sm.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      by_cases hy : y ∈ E
      · simpa [gR, hy] using norm_radialClamp_le_norm hR0 (repd y)
      · simp [gR, hy]
  have hk_right : ∀ᵐ y ∂ν, ∀ᵐ w ∂μ, k w y = k' (w, y) := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hk_ae)
  filter_upwards [v.ae_tendsto_average hF_int.locallyIntegrable, v.ae_eventually_measure_pos,
    Measure.ae_ae_of_ae_prod hk_ae] with z htz hposz hzeq hzU
  have havg_bd : ∀ᶠ a in v.filterAt z,
      ‖⨍ w in a, U.indicator F w ∂μ‖ₑ ≤
        M * (if q = 1 then ENNReal.ofReal (R : ℝ) else eLpNorm (d : β → 𝕜) q' ν) := by
    filter_upwards [v.eventually_filterAt_subset_of_nhds (hU_open.mem_nhds hzU),
      v.eventually_filterAt_measurableSet z, hposz, v.eventually_measure_lt_top z]
      with a haU ha_meas ha_pos ha_fin
    set φa : α → 𝕜 := a.indicator fun _ ↦ (((μ.real a)⁻¹ : ℝ) : 𝕜)
    have hswap_int : ∫ w in a, F w ∂μ = ∫ y, (∫ w in a, k' (w, y) ∂μ) * gR y ∂ν :=
      (integral_integral_swap (hprod_int.mono_measure
        (Measure.prod_mono (Measure.restrict_mono haU le_rfl) le_rfl))).trans
        (by congr 1; ext y; exact integral_mul_const _ _)
    rw [show ⨍ w in a, U.indicator F w ∂μ = ⨍ w in a, F w ∂μ by
        rw [setAverage_eq, setAverage_eq]
        exact congrArg _ (setIntegral_congr_fun ha_meas fun _ hw ↦ indicator_of_mem (haU hw) F),
      setAverage_eq, hswap_int, integral_congr_ae (hk_right.mono fun y hy ↦ congrArg (· * gR y)
        (setIntegral_congr_ae ha_meas (hy.mono fun _ hw _ ↦ hw.symm))), ← integral_smul,
      show (fun y ↦ (μ.real a)⁻¹ • ((∫ w in a, k w y ∂μ) * gR y)) =
        fun y ↦ (∫ w, k w y * φa w ∂μ) * gR y by
          ext y; rw [integral_mul_normalizedIndicator_eq_setAverage ha_meas, setAverage_eq,
            smul_mul_assoc]]
    calc ‖∫ y, (∫ w, k w y * φa w ∂μ) * gR y ∂ν‖ₑ
        ≤ eLpNorm (fun y ↦ ∫ w, k w y * φa w ∂μ) q ν * eLpNorm gR q' ν :=
          TauCeti.enorm_integral_mul_le
      _ ≤ (M * eLpNorm φa 1 μ) * eLpNorm gR q' ν :=
          mul_le_mul_left (hM _ (memLp_normalizedIndicator_one ha_meas ha_pos ha_fin)) _
      _ ≤ M * (if q = 1 then ENNReal.ofReal (R : ℝ) else eLpNorm (d : β → 𝕜) q' ν) := by
          rw [eLpNorm_normalizedIndicator_one ha_meas ha_pos ha_fin, mul_one]
          exact mul_le_mul_right hBound_gR _
  have hle := le_of_tendsto (continuous_eNorm.continuousAt.tendsto.comp htz) havg_bd
  rw [indicator_of_mem hzU] at hle
  rwa [show F z = ∫ y, k z y * gR y ∂ν from integral_congr_ae (hzeq.mono fun _ hy ↦ by
    dsimp only; rw [← hy]; rfl)] at hle

/-- **General measurable converse of the $L^1 \to L^q$ bound ($1 \le q \le \infty$) via a Vitali
family.** -/
theorem ae_eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_vitaliFamily
    {α β 𝕜 : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [SecondCountableTopology α]
    [BorelSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] (v : VitaliFamily μ)
    {ν : Measure β} [SigmaFinite ν] [IsSeparable ν] {q : ℝ≥0∞} (hq : 1 ≤ q) {k : α → β → 𝕜}
    (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν)) {M : ℝ≥0∞}
    (hInt : ∀ s : Set α, MeasurableSet s → μ s < ∞ → ∀ᵐ y ∂ν, IntegrableOn (fun z ↦ k z y) s μ)
    (hM : ∀ f : α → 𝕜, MemLp f 1 μ →
      eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤ M * eLpNorm f 1 μ) :
    ∀ᵐ z ∂μ, eLpNorm (k z) q ν ≤ M := by
  classical
  rcases eq_or_ne M ∞ with rfl | hM_top; · exact Eventually.of_forall fun _ ↦ le_top
  set q' : ℝ≥0∞ := (1 - q⁻¹)⁻¹
  have hqq' : q.HolderConjugate q' := by
    rw [ENNReal.holderConjugate_iff, inv_inv]; exact add_tsub_cancel_of_le (ENNReal.inv_le_one.2 hq)
  set pDense : ℝ≥0∞ := if q = 1 then 1 else q'
  have hpDense_ge1 : Fact (1 ≤ pDense) :=
    ⟨by by_cases hq1 : q = 1 <;> simp [pDense, hq1, hqq'.symm.one_le]⟩
  have hpDense_top : Fact (pDense ≠ ∞) := ⟨by
    by_cases hq1 : q = 1; · simp [pDense, hq1]
    · simpa [pDense, hq1] using hqq'.symm.ne_top_iff_ne_one.2 hq1⟩
  have : SecondCountableTopology (Lp 𝕜 pDense ν) := MeasureTheory.Lp.SecondCountableTopology
  obtain ⟨D, hD_count, hD_dense⟩ := TopologicalSpace.exists_countable_dense (Lp 𝕜 pDense ν)
  set k' : α × β → 𝕜 := hk.mk (uncurry k)
  have hk'_sm : StronglyMeasurable k' := hk.stronglyMeasurable_mk
  have hk_ae_left : ∀ᵐ z ∂μ, ∀ᵐ y ∂ν, k z y = k' (z, y) := Measure.ae_ae_of_ae_prod hk.ae_eq_mk
  have hk_ae_right : ∀ᵐ y ∂ν, ∀ᵐ z ∂μ, k z y = k' (z, y) := Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae hk.ae_eq_mk)
  let A := Measure.finiteSpanningSetsInOpen' μ
  let E : ℕ → ℕ → Set β := fun j n ↦
    spanningSets ν n ∩ {y | ∫⁻ w in A.set j, ‖k' (w, y)‖ₑ ∂μ ≤ (n : ℝ≥0∞)}
  have hE_meas : ∀ j n, MeasurableSet (E j n) := fun j n ↦
    (measurableSet_spanningSets ν n).inter <|
      measurableSet_le (hk'_sm.eNorm.lintegral_prod_left' (μ := μ.restrict (A.set j)))
        measurable_const
  have hk'_int_prod : ∀ j n, IntegrableOn k' (A.set j ×ˢ E j n) (μ.prod ν) := fun j n ↦ by
    refine ⟨hk'_sm.aestronglyMeasurable.restrict, ?_⟩
    rw [HasFiniteIntegral, ← Measure.prod_restrict, lintegral_prod_symm _ hk'_sm.eNorm.aemeasurable]
    have hE_le : ν (E j n) ≤ ν (spanningSets ν n) := measure_mono inter_subset_left
    exact ((setLIntegral_mono' (hE_meas j n) fun _ hy ↦ hy.2).trans_eq
      (setLIntegral_const (E j n) (n : ℝ≥0∞))).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_ne_top n).lt_top
        (hE_le.trans_lt (measure_spanningSets_lt_top ν n)))
  have hAll_int : ∀ᵐ z ∂μ, ∀ j n, z ∈ A.set j → IntegrableOn (k z) (E j n) ν := by
    simp only [ae_all_iff]; intro j n
    have hprod : Integrable k' ((μ.restrict (A.set j)).prod (ν.restrict (E j n))) := by
      have h0 := hk'_int_prod j n; rwa [IntegrableOn, ← Measure.prod_restrict] at h0
    filter_upwards [(ae_restrict_iff' (A.set_mem j).measurableSet).1 hprod.prod_right_ae,
      hk_ae_left] with z hz hzeq hzA
    exact (hz hzA).congr (ae_restrict_of_ae (hzeq.mono fun _ h ↦ h.symm))
  have hAll_diff : ∀ᵐ z ∂μ, ∀ j n, ∀ d ∈ D, ∀ R : ℚ≥0, z ∈ A.set j →
      ‖∫ y, k z y * (E j n).indicator (fun y ↦ radialClamp (R : ℝ)
          ((Lp.aestronglyMeasurable d).mk d y)) y ∂ν‖ₑ ≤
        M * (if q = 1 then ENNReal.ofReal (R : ℝ) else eLpNorm (d : β → 𝕜) q' ν) := by
    have : Countable ℚ≥0 := Function.Injective.countable (f := ((↑) : ℚ≥0 → ℚ))
      (fun _ _ h ↦ NNRat.ext h)
    simp_rw [ae_all_iff, ae_ball_iff hD_count]; intro j n d _; rw [ae_all_iff]; intro R
    exact ae_vitali_clamped_pairing_bound (q' := q') v hk'_sm hk.ae_eq_mk
      (A.set_mem j) (hE_meas j n) (hk'_int_prod j n) hM d R
  filter_upwards [hAll_int, hAll_diff, ae_aestronglyMeasurable_left hk] with z hzInt hzDiff hkz_sm
  obtain ⟨j, hzA⟩ : ∃ j, z ∈ A.set j := by simpa only [← A.spanning, mem_iUnion] using mem_univ z
  have htrunc : ∀ n : ℕ, eLpNorm ((E j n).indicator (k z)) q ν ≤ M := fun n ↦
    eLpNorm_le_of_dense_clamped_pairing (q' := q') (pDense := pDense) rfl hD_dense
      ((integrable_indicator_iff (hE_meas j n)).2 (hzInt j n hzA)) hM_top fun d hd R ↦ by
        rw [show (fun y ↦ (E j n).indicator (k z) y *
              radialClamp (R : ℝ) ((Lp.aestronglyMeasurable d).mk d y)) =
            fun y ↦ k z y * (E j n).indicator
              (fun y ↦ radialClamp (R : ℝ) ((Lp.aestronglyMeasurable d).mk d y)) y by
            ext y; by_cases hy : y ∈ E j n <;> simp [hy]]
        exact hzDiff j n d hd R hzA
  have htend : ∀ᵐ y ∂ν, Tendsto (fun n ↦ (E j n).indicator (k z) y) atTop (𝓝 (k z y)) := by
    filter_upwards [hInt (A.set j) (A.set_mem j).measurableSet (A.finite j), hk_ae_right]
      with y hyInt hyEq
    have hfin_int : ∫⁻ w in A.set j, ‖k' (w, y)‖ₑ ∂μ < ∞ := by
      rw [setLIntegral_congr_fun_ae (A.set_mem j).measurableSet
        (hyEq.mono fun _ hw _ ↦ by rw [← hw])]; exact hyInt.2
    obtain ⟨m₀, hm₀⟩ := ENNReal.exists_nat_gt hfin_int.ne
    obtain ⟨l₀, hl₀⟩ : ∃ l₀, y ∈ spanningSets ν l₀ := by
      simpa only [← iUnion_spanningSets ν, mem_iUnion] using mem_univ y
    exact tendsto_atTop_of_eventually_const (i₀ := max l₀ m₀) fun n hn ↦
      indicator_of_mem (s := E j n) ⟨monotone_spanningSets ν (le_of_max_le_left hn) hl₀,
        hm₀.le.trans (Nat.cast_le.2 (le_of_max_le_right hn))⟩ (k z)
  exact Lp.eLpNorm_le_of_ae_tendsto (Eventually.of_forall htrunc)
    (fun n ↦ hkz_sm.indicator (hE_meas j n)) hkz_sm htend

/-- **General measurable converse of the $L^1 \to L^q$ bound ($1 \le q \le \infty$) on Besicovitch
spaces** (including `ℝ`, `ℂ`, `EuclideanSpace ℝ (Fin d)`, and restrictions to open subsets). -/
theorem ae_eLpNorm_le_of_forall_eLpNorm_integral_mul_le
    {α β 𝕜 : Type*} [MetricSpace α] [HasBesicovitchCovering α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] {ν : Measure β} [SigmaFinite ν]
    [IsSeparable ν] {q : ℝ≥0∞} (hq : 1 ≤ q) {k : α → β → 𝕜}
    (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν)) {M : ℝ≥0∞}
    (hInt : ∀ s : Set α, MeasurableSet s → μ s < ∞ → ∀ᵐ y ∂ν, IntegrableOn (fun z ↦ k z y) s μ)
    (hM : ∀ f : α → 𝕜, MemLp f 1 μ →
      eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤ M * eLpNorm f 1 μ) :
    ∀ᵐ z ∂μ, eLpNorm (k z) q ν ≤ M :=
  ae_eLpNorm_le_of_forall_eLpNorm_integral_mul_le_of_vitaliFamily
    (Besicovitch.vitaliFamily μ) hq hk hInt hM

/-- **Characterization of $L^1 \to L^q$ integral operators ($1 \le q \le \infty$).** -/
theorem forall_memLp_one_integral_mul_bound_iff
    {α β 𝕜 : Type*} [MetricSpace α] [HasBesicovitchCovering α] [SecondCountableTopology α]
    [MeasurableSpace α] [BorelSpace α] [MeasurableSpace β] [RCLike 𝕜]
    {μ : Measure α} [IsLocallyFiniteMeasure μ] {ν : Measure β} [SigmaFinite ν]
    [IsSeparable ν] {q : ℝ≥0∞} (hq : 1 ≤ q) {k : α → β → 𝕜}
    (hk : AEStronglyMeasurable (uncurry k) (μ.prod ν)) {C : ℝ≥0∞} (hC_top : C ≠ ∞) :
    (∀ᵐ z ∂μ, eLpNorm (k z) q ν ≤ C) ↔
      ∀ f : α → 𝕜, MemLp f 1 μ →
        (∀ᵐ y ∂ν, Integrable (fun z ↦ k z y * f z) μ) ∧
          eLpNorm (fun y ↦ ∫ z, k z y * f z ∂μ) q ν ≤ C * eLpNorm f 1 μ := by
  refine ⟨fun hC f hf ↦ ⟨ae_integrable_mul_of_ae_eLpNorm_le hk hq hC_top hC hf,
      eLpNorm_integral_mul_le_of_ae_eLpNorm_le hk hq hC hf⟩, fun h ↦
    ae_eLpNorm_le_of_forall_eLpNorm_integral_mul_le hq hk (fun s hs hfin ↦
      ((h _ (memLp_indicator_const 1 hs.nullMeasurableSet (1 : 𝕜) (Or.inr hfin.ne))).1).mono
        fun _ hy ↦ (integrable_indicator_iff hs).1 (hy.congr (Eventually.of_forall fun z ↦ by
          by_cases hz : z ∈ s <;> simp [hz])))
      (fun f hf ↦ (h f hf).2)⟩

end L1ToLqNecessity

end MeasureTheory
