module

public import PaperLib.Probability.Quantile.WassersteinFrechetKusuoka.WassersteinFrechetCoupling
public import TauCeti.Probability.Distributions.Uniform.Basic
public import TauCeti.Probability.Distributions.Rademacher.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import TauCeti.Probability.Quantile
import TauCeti.Probability.Quantile.Map
import TauCeti.Probability.StochasticOrder
import TauCeti.Probability.Distributions.Uniform.Quantile
import TauCeti.MeasureTheory.Measure.Real
import TauCeti.MeasureTheory.Covering.Besicovitch
import TauCeti.Analysis.Convex.Midpoint
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Function.LpOrder
import Mathlib.Probability.CDF
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Kusuoka–Acerbi Spectral Risk Measures, Coherence, and Concrete Wasserstein Witnesses

This module builds on `WassersteinFrechetCoupling` to develop spectral risk measures,
Rockafellar–Uryasev variational representations, the Kusuoka–Acerbi coherence characterization,
and concrete Wasserstein, Rademacher, and spectral witnesses on canonical `Mathlib` and `TauCeti`
carriers under standard Lean axioms:

1. **Kusuoka–Acerbi spectral risk measures and coherence characterization**
   (`spectralRiskMeasure_kusuoka_coherent`): Rockafellar–Uryasev variational representation and
   coherence of `expectedShortfall`, finite Kusuoka CVaR-mixture representation of step spectra,
   sufficiency of `IsRiskSpectrum` for coherence and comonotonic additivity on `Lp ℝ ⊤ P` over
   any probability space, the gain-convention bridge, and Acerbi's converse characterization on
   `(Ioo 0 1, volume)`.
2. **Concrete positive and negative witnesses**: exact `W₂` distance between uniform laws
   (`wassersteinTwo_uniformMeasure_zero_one_one_three`), strict separation `-1 < 0 < 1` of
   antithetic, independent, and comonotonic couplings on Rademacher laws
   (`rademacher_coupling_strict_separation`), coherent CVaR and Gini spectra, and a non-monotone
   spectrum violating subadditivity (`nonmonotone_spectrum_fails_subadditivity`).
-/

public section

namespace PaperLib.Probability.Quantile

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal

private theorem isProbabilityMeasure_map_of_aemeasurable {Ω α : Type*}
    [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → α} (hf : AEMeasurable f P) : IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private theorem setIntegral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hf : IntegrableOn f (Set.Ioo a c)) :
    ∫ u in Set.Ioo a c, f u = (∫ u in Set.Ioo a b, f u) + ∫ u in Set.Ioo b c, f u := by
  have h1 : Set.Ioo a c \ {b} = Set.Ioo a b ∪ Set.Ioo b c := by
    ext u; simp only [Set.mem_sdiff, mem_Ioo, mem_singleton_iff, mem_union]
    constructor
    · rintro ⟨⟨h0, h1⟩, hne⟩
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨h0, h⟩
      · exact Or.inr ⟨h, h1⟩
    · rintro (⟨h0, h1⟩ | ⟨h0, h1⟩)
      · exact ⟨⟨h0, lt_of_lt_of_le h1 hbc⟩, ne_of_lt h1⟩
      · exact ⟨⟨lt_of_le_of_lt hab h0, h1⟩, ne_of_gt h0⟩
  have hsp : Set.Ioo a c =ᵐ[volume] Set.Ioo a b ∪ Set.Ioo b c := by
    rw [← h1]
    exact (sdiff_ae_eq_self.mpr (measure_mono_null inter_subset_right (measure_singleton b))).symm
  have hdisj : Disjoint (Set.Ioo a b) (Set.Ioo b c) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2.le h2.1
  rw [setIntegral_congr_set hsp,
    setIntegral_union hdisj measurableSet_Ioo (hf.mono_set (Set.Ioo_subset_Ioo le_rfl hbc))
      (hf.mono_set (Set.Ioo_subset_Ioo hab le_rfl))]

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ := by
  classical
  suffices h : Integrable (fun a ↦ ∑ i ∈ s, f i a) μ ∧
      ∫ a, (∑ i ∈ s, f i a) ∂μ = ∑ i ∈ s, ∫ a, f i a ∂μ from h.2
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    have hfa : Integrable (f a) μ := hf a (Finset.mem_insert_self a s)
    obtain ⟨hfs, hsum⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    refine ⟨?_, ?_⟩
    · simp only [Finset.sum_insert ha]
      exact hfa.add hfs
    · simp only [Finset.sum_insert ha]
      rw [integral_add hfa hfs, hsum]

/-! ## Section 1: Kusuoka–Acerbi Spectral Risk Measures & Coherence Characterization -/

/-- A function `σ : ℝ → ℝ` is a risk spectrum if it is nonnegative and nondecreasing on `[0, 1)`
and integrates to `1` on `(0, 1)`. -/
def IsRiskSpectrum (σ : ℝ → ℝ) : Prop :=
  (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t) ∧ MonotoneOn σ (Set.Ico (0 : ℝ) 1) ∧
    ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1

/-- Defining equivalence for `IsRiskSpectrum`. -/
theorem isRiskSpectrum_def (σ : ℝ → ℝ) :
    IsRiskSpectrum σ ↔ (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t) ∧
      MonotoneOn σ (Set.Ico (0 : ℝ) 1) ∧ ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1 := by rfl

/-- Grind characterization of `IsRiskSpectrum`. -/
@[grind =] theorem isRiskSpectrum_iff (σ : ℝ → ℝ) :
    IsRiskSpectrum σ ↔ (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t) ∧
      MonotoneOn σ (Set.Ico (0 : ℝ) 1) ∧ ∫ t in Set.Ioo (0 : ℝ) 1, σ t = 1 := by rfl

/-- Every risk spectrum is integrable on `(0, 1)`. -/
theorem IsRiskSpectrum.integrableOn {σ : ℝ → ℝ} (hσ : IsRiskSpectrum σ) :
    IntegrableOn σ (Set.Ioo (0 : ℝ) 1) := by by_contra h; linarith [integral_undef h, hσ.2.2]

/-- Spectral risk measure associated with spectrum `σ` on a law `μ` on `ℝ`. -/
noncomputable def spectralRiskMeasure (σ : ℝ → ℝ) (μ : Measure ℝ) : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, σ t * μ.quantile t

/-- Defining equation for `spectralRiskMeasure`. -/
theorem spectralRiskMeasure_def (σ : ℝ → ℝ) (μ : Measure ℝ) :
    spectralRiskMeasure σ μ = ∫ t in Set.Ioo (0 : ℝ) 1, σ t * μ.quantile t := by rfl

/-- Grind evaluation for `spectralRiskMeasure`. -/
@[grind =] theorem spectralRiskMeasure_apply (σ : ℝ → ℝ) (μ : Measure ℝ) :
    spectralRiskMeasure σ μ = ∫ t in Set.Ioo (0 : ℝ) 1, σ t * μ.quantile t := by rfl

/-- Expected Shortfall (CVaR) at confidence level `β ∈ [0, 1)` in loss convention. -/
noncomputable def expectedShortfall (μ : Measure ℝ) (β : ℝ) : ℝ :=
  (1 - β)⁻¹ * ∫ u in Set.Ioo β 1, μ.quantile u

/-- Defining equation for `expectedShortfall`. -/
theorem expectedShortfall_def (μ : Measure ℝ) (β : ℝ) :
    expectedShortfall μ β = (1 - β)⁻¹ * ∫ u in Set.Ioo β 1, μ.quantile u := by rfl

/-- Grind evaluation for `expectedShortfall`. -/
@[grind =] theorem expectedShortfall_apply (μ : Measure ℝ) (β : ℝ) :
    expectedShortfall μ β = (1 - β)⁻¹ * ∫ u in Set.Ioo β 1, μ.quantile u := by rfl

/-- The CVaR / Expected-Shortfall risk spectrum at level `β ∈ [0, 1)`. -/
noncomputable def cvarSpectrum (β t : ℝ) : ℝ := if β ≤ t ∧ t < 1 then (1 - β)⁻¹ else 0

/-- Defining equation for `cvarSpectrum`. -/
theorem cvarSpectrum_def (β t : ℝ) :
    cvarSpectrum β t = if β ≤ t ∧ t < 1 then (1 - β)⁻¹ else 0 := by rfl

/-- Grind evaluation for `cvarSpectrum`. -/
@[grind =] theorem cvarSpectrum_apply (β t : ℝ) :
    cvarSpectrum β t = if β ≤ t ∧ t < 1 then (1 - β)⁻¹ else 0 := by rfl

/-- Piecewise-constant step spectrum on a partition `t : Fin (n + 1) → ℝ` with heights `σ`. -/
noncomputable def stepSpectrum {n : ℕ} (t : Fin (n + 1) → ℝ) (σ : Fin n → ℝ) (u : ℝ) : ℝ :=
  ∑ j : Fin n, (Set.Ico (t j.castSucc) (t j.succ)).indicator (fun _ ↦ σ j) u

/-- Defining equation for `stepSpectrum`. -/
theorem stepSpectrum_def {n : ℕ} (t : Fin (n + 1) → ℝ) (σ : Fin n → ℝ) (u : ℝ) :
    stepSpectrum t σ u =
      ∑ j : Fin n, (Set.Ico (t j.castSucc) (t j.succ)).indicator (fun _ ↦ σ j) u := by rfl

/-- Grind evaluation for `stepSpectrum`. -/
@[grind =] theorem stepSpectrum_apply {n : ℕ} (t : Fin (n + 1) → ℝ) (σ : Fin n → ℝ) (u : ℝ) :
    stepSpectrum t σ u =
      ∑ j : Fin n, (Set.Ico (t j.castSucc) (t j.succ)).indicator (fun _ ↦ σ j) u := by rfl

/-- Kusuoka CVaR-mixture weight for step `j` of a step spectrum on grid `t` with heights `σ`. -/
def kusuokaWeight {n : ℕ} (t : Fin (n + 1) → ℝ) (σ : Fin n → ℝ) (j : Fin n) : ℝ :=
  (if j.1 = 0 then σ j else σ j - σ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) *
    (1 - t j.castSucc)

/-- Defining equation for `kusuokaWeight`. -/
theorem kusuokaWeight_def {n : ℕ} (t : Fin (n + 1) → ℝ) (σ : Fin n → ℝ) (j : Fin n) :
    kusuokaWeight t σ j =
      (if j.1 = 0 then σ j else σ j - σ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) *
        (1 - t j.castSucc) := by rfl

/-- Grind evaluation for `kusuokaWeight`. -/
@[grind =] theorem kusuokaWeight_apply {n : ℕ} (t : Fin (n + 1) → ℝ) (σ : Fin n → ℝ)
    (j : Fin n) : kusuokaWeight t σ j =
      (if j.1 = 0 then σ j else σ j - σ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) *
        (1 - t j.castSucc) := by rfl

/-- Artzner–Delbaen–Eber–Heath coherence axioms in loss convention on a preordered additive
commutative monoid with real scalar multiplication and cash unit `u`. -/
def IsCoherentRiskMeasure {E : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]
    (u : E) (ρ : E → ℝ) : Prop :=
  (∀ x y : E, x ≤ y → ρ x ≤ ρ y) ∧ (∀ (x : E) (c : ℝ), ρ (x + c • u) = ρ x + c) ∧
    (∀ (x : E) {c : ℝ}, 0 ≤ c → ρ (c • x) = c * ρ x) ∧ (∀ x y : E, ρ (x + y) ≤ ρ x + ρ y)

/-- Defining equivalence for `IsCoherentRiskMeasure`. -/
theorem isCoherentRiskMeasure_def {E : Type*} [AddCommMonoid E] [Module ℝ E] [Preorder E]
    (u : E) (ρ : E → ℝ) : IsCoherentRiskMeasure u ρ ↔
      (∀ x y : E, x ≤ y → ρ x ≤ ρ y) ∧ (∀ (x : E) (c : ℝ), ρ (x + c • u) = ρ x + c) ∧
      (∀ (x : E) {c : ℝ}, 0 ≤ c → ρ (c • x) = c * ρ x) ∧ (∀ x y : E, ρ (x + y) ≤ ρ x + ρ y) := by
  rfl

/-- Grind characterization of `IsCoherentRiskMeasure`. -/
@[grind =] theorem isCoherentRiskMeasure_iff {E : Type*} [AddCommMonoid E] [Module ℝ E]
    [Preorder E] (u : E) (ρ : E → ℝ) : IsCoherentRiskMeasure u ρ ↔
      (∀ x y : E, x ≤ y → ρ x ≤ ρ y) ∧ (∀ (x : E) (c : ℝ), ρ (x + c • u) = ρ x + c) ∧
      (∀ (x : E) {c : ℝ}, 0 ≤ c → ρ (c • x) = c * ρ x) ∧ (∀ x y : E, ρ (x + y) ≤ ρ x + ρ y) := by
  rfl

/-- For `β ∈ [0, 1)`, `cvarSpectrum β` is a valid risk spectrum. -/
theorem isRiskSpectrum_cvarSpectrum {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    IsRiskSpectrum (cvarSpectrum β) := by
  have hpos : 0 < 1 - β := by linarith [hβ.2]
  refine ⟨fun t _ ↦ by rw [cvarSpectrum_apply]; split_ifs <;> positivity,
    fun a _ b hb hab ↦ ?_, ?_⟩
  · rw [cvarSpectrum_apply, cvarSpectrum_apply]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨h1.1.trans hab, hb.2⟩ h2
    · positivity
    · exact le_rfl
  · rw [setIntegral_congr_fun measurableSet_Ioo
        (g := (Set.Ico β 1).indicator fun _ ↦ (1 - β)⁻¹) (fun t _ ↦ by
          rw [cvarSpectrum_apply, Set.indicator_apply]; simp [Set.mem_Ico]),
      setIntegral_indicator measurableSet_Ico, setIntegral_const, smul_eq_mul,
      show Set.Ioo (0 : ℝ) 1 ∩ Set.Ico β 1 = Set.Ico β 1 \ ({0} : Set ℝ) by
        ext t; simp only [mem_inter_iff, mem_Ioo, mem_Ico, Set.mem_sdiff, mem_singleton_iff]
        exact ⟨fun ⟨⟨h0, _⟩, h1, h2⟩ ↦ ⟨⟨h1, h2⟩, ne_of_gt h0⟩,
          fun ⟨⟨h1, h2⟩, h0⟩ ↦ ⟨⟨lt_of_le_of_ne (hβ.1.trans h1) (Ne.symm h0), h2⟩, h1, h2⟩⟩,
      Measure.real_def, measure_sdiff_null (measure_singleton 0), Real.volume_Ico,
      ENNReal.toReal_ofReal hpos.le, mul_inv_cancel₀ hpos.ne']

/-- Evaluating `spectralRiskMeasure` at `cvarSpectrum β` recovers `expectedShortfall μ β`. -/
theorem spectralRiskMeasure_cvarSpectrum {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) (μ : Measure ℝ) :
    spectralRiskMeasure (cvarSpectrum β) μ = expectedShortfall μ β := by
  rw [spectralRiskMeasure_apply, expectedShortfall_apply]
  have hnull : volume.restrict (Set.Ioo (0 : ℝ) 1) ({β} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton β)]
    exact measure_mono_null inter_subset_left (measure_singleton β)
  rw [integral_congr_ae (g := (Set.Ioo β 1).indicator fun t ↦ (1 - β)⁻¹ * μ.quantile t) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with t ht hne
      have hne' : t ≠ β := hne
      rw [cvarSpectrum_apply, Set.indicator_apply]
      by_cases hlt : β < t
      · simp [hlt, hlt.le, ht.2]
      · simp [not_le.mpr (lt_of_le_of_ne (not_lt.mp hlt) hne'), hlt]),
    setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hβ.1 le_rfl), integral_const_mul]

/-- **Rockafellar–Uryasev variational formula** for `expectedShortfall μ β` (`β ∈ [0, 1)`). -/
theorem expectedShortfall_eq_rockafellarUryasev {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hμ : Integrable id μ) {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    (∀ q : ℝ, expectedShortfall μ β ≤ q + (1 - β)⁻¹ * ∫ x, max (x - q) 0 ∂μ) ∧
    (0 < β → expectedShortfall μ β =
      μ.quantile β + (1 - β)⁻¹ * ∫ x, max (x - μ.quantile β) 0 ∂μ) ∧
    expectedShortfall μ β =
      sInf (Set.range fun q : ℝ ↦ q + (1 - β)⁻¹ * ∫ x, max (x - q) 0 ∂μ) := by
  have hpos : 0 < 1 - β := by linarith [hβ.2]
  have hq_int : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hμ
  have hq_sub : IntegrableOn μ.quantile (Set.Ioo β 1) :=
    hq_int.mono_set (Set.Ioo_subset_Ioo hβ.1 le_rfl)
  have hpush : ∀ q : ℝ, ∫ x, max (x - q) 0 ∂μ =
      ∫ u in Set.Ioo (0 : ℝ) 1, max (μ.quantile u - q) 0 := fun q ↦ by
    have hm : AEStronglyMeasurable (fun x : ℝ ↦ max (x - q) 0) μ :=
      ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
    conv_lhs => rw [← μ.map_quantile_volume_Ioo]
    exact integral_map μ.measurable_quantile.aemeasurable (by rwa [μ.map_quantile_volume_Ioo])
  have hmax_int : ∀ q : ℝ, IntegrableOn (fun u ↦ max (μ.quantile u - q) 0) (Set.Ioo (0 : ℝ) 1) :=
    fun q ↦ (hq_int.sub (integrableOn_const (by simp))).sup (integrableOn_const (by simp))
  have hlb : ∀ q : ℝ, expectedShortfall μ β ≤ q + (1 - β)⁻¹ * ∫ x, max (x - q) 0 ∂μ := fun q ↦ by
    rw [expectedShortfall_apply, hpush q]
    have h1 : ∫ u in Set.Ioo β 1, (μ.quantile u - q) ≤
        ∫ u in Set.Ioo (0 : ℝ) 1, max (μ.quantile u - q) 0 :=
      (setIntegral_mono_on (hq_sub.sub (integrableOn_const (by simp)))
        ((hmax_int q).mono_set (Set.Ioo_subset_Ioo hβ.1 le_rfl)) measurableSet_Ioo
        fun _ _ ↦ le_max_left _ _).trans
        (setIntegral_mono_set (hmax_int q) (Eventually.of_forall fun _ ↦ le_max_right _ _)
          (Eventually.of_forall (Set.Ioo_subset_Ioo hβ.1 le_rfl)))
    rw [integral_sub hq_sub (integrableOn_const (by simp)), setIntegral_const, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal hpos.le, smul_eq_mul] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul; linarith
  have hatt : 0 < β → expectedShortfall μ β =
      μ.quantile β + (1 - β)⁻¹ * ∫ x, max (x - μ.quantile β) 0 ∂μ := fun hβ0 ↦ by
    set q := μ.quantile β
    have hzero : ∫ u in Set.Ioo (0 : ℝ) β, max (μ.quantile u - q) 0 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun u hu ↦ max_eq_right
        (sub_nonpos.mpr (μ.monotoneOn_quantile ⟨hu.1, hu.2.trans hβ.2⟩ ⟨hβ0, hβ.2⟩ hu.2.le))
    have hpos_p : ∫ u in Set.Ioo β 1, max (μ.quantile u - q) 0 =
        ∫ u in Set.Ioo β 1, (μ.quantile u - q) :=
      setIntegral_congr_fun measurableSet_Ioo fun u hu ↦ max_eq_left
        (sub_nonneg.mpr (μ.monotoneOn_quantile ⟨hβ0, hβ.2⟩ ⟨hβ0.trans hu.1, hu.2⟩ hu.1.le))
    rw [expectedShortfall_apply, hpush q, setIntegral_Ioo_split hβ.1 hβ.2.le (hmax_int q), hzero,
      zero_add, hpos_p, integral_sub hq_sub (integrableOn_const (by simp)), setIntegral_const,
      Measure.real_def, Real.volume_Ioo, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, mul_sub,
      ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]; ring
  refine ⟨hlb, hatt, le_antisymm (le_csInf ⟨_, ⟨0, rfl⟩⟩ fun _ ⟨q, hq⟩ ↦ hq ▸ hlb q) ?_⟩
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
  · by_contra hlt; push Not at hlt
    set S := sInf (Set.range fun q : ℝ ↦ q + (1 - (0 : ℝ))⁻¹ * ∫ x, max (x - q) 0 ∂μ)
    have hS_le : ∀ n : ℕ, S ≤ ∫ x, max x (-(n : ℝ)) ∂μ := fun n ↦ by
      have hle : S ≤ (-(n : ℝ)) + (1 - (0 : ℝ))⁻¹ * ∫ x, max (x - -(n : ℝ)) 0 ∂μ :=
        csInf_le ⟨expectedShortfall μ 0, by rintro _ ⟨q, rfl⟩; exact hlb q⟩ ⟨-(n : ℝ), rfl⟩
      have h1 : Integrable (fun x : ℝ ↦ max (x + (n : ℝ)) 0) μ :=
        (hμ.add (integrable_const _)).sup (integrable_const 0)
      have h2 : ∫ x, max x (-(n : ℝ)) ∂μ = ∫ x, (max (x + (n : ℝ)) 0 - (n : ℝ)) ∂μ := by
        congr 1; ext x; rcases le_total (x + (n : ℝ)) 0 with h | h
        · rw [max_eq_right h, max_eq_right (by linarith)]; ring
        · rw [max_eq_left h, max_eq_left (by linarith)]; ring
      rw [h2, integral_sub h1 (integrable_const _), integral_const, probReal_univ, one_smul]
      simp only [sub_zero, inv_one, one_mul, sub_neg_eq_add] at hle; linarith
    have htend : Tendsto (fun n : ℕ ↦ ∫ x, max x (-(n : ℝ)) ∂μ) atTop (𝓝 (∫ x, x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |x|)
        (fun _ ↦ (continuous_id.max continuous_const).measurable.aestronglyMeasurable)
        hμ.abs (fun n ↦ Eventually.of_forall fun x ↦ ?_) (Eventually.of_forall fun x ↦ ?_)
      · rw [Real.norm_eq_abs]; rcases le_total x (-(n : ℝ)) with h | h
        · rw [max_eq_right h, abs_neg, abs_of_nonneg (Nat.cast_nonneg n),
            abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]; linarith
        · rw [max_eq_left h]
      · obtain ⟨N, hN⟩ := exists_nat_gt (-x)
        exact tendsto_const_nhds.congr' <| (eventually_ge_atTop N).mono fun n hn ↦
          (max_eq_left (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; linarith)).symm
    have hlim : S ≤ ∫ x, x ∂μ := ge_of_tendsto' htend hS_le
    rw [expectedShortfall_apply, sub_zero, inv_one, one_mul,
      Measure.setIntegral_quantile_eq_integral] at hlt; linarith
  · rw [hatt hβ0]
    exact csInf_le ⟨expectedShortfall μ β, by rintro _ ⟨q, rfl⟩; exact hlb q⟩ ⟨μ.quantile β, rfl⟩

/-- Subadditivity of `expectedShortfall` for integrable random variables on any probability
space. -/
theorem expectedShortfall_subadditive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P)
    {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    expectedShortfall (P.map (fun ω ↦ f ω + g ω)) β ≤
      expectedShortfall (P.map f) β + expectedShortfall (P.map g) β := by
  have hpos : 0 < 1 - β := by linarith [hβ.2]
  have hfg : Integrable (fun ω ↦ f ω + g ω) P := hf.add hg
  have : IsProbabilityMeasure (P.map f) := isProbabilityMeasure_map_of_aemeasurable hf.aemeasurable
  have : IsProbabilityMeasure (P.map g) := isProbabilityMeasure_map_of_aemeasurable hg.aemeasurable
  have : IsProbabilityMeasure (P.map (fun ω ↦ f ω + g ω)) :=
    isProbabilityMeasure_map_of_aemeasurable hfg.aemeasurable
  have hint_id : ∀ {Z : Ω → ℝ}, Integrable Z P → Integrable id (P.map Z) := fun hZ ↦
    (integrable_map_measure aestronglyMeasurable_id hZ.aemeasurable).mpr hZ
  rcases eq_or_lt_of_le hβ.1 with rfl | hβ0
  · simp only [expectedShortfall_apply, sub_zero, inv_one, one_mul,
      Measure.setIntegral_quantile_eq_integral]
    have hmap : ∀ {Z : Ω → ℝ} (_hZ : Integrable Z P), ∫ x, x ∂(P.map Z) = ∫ ω, Z ω ∂P :=
      fun hZ ↦ integral_map hZ.aemeasurable aestronglyMeasurable_id
    rw [hmap hfg, hmap hf, hmap hg]; exact (integral_add hf hg).le
  · set q₁ := (P.map f).quantile β; set q₂ := (P.map g).quantile β
    have h1 := (expectedShortfall_eq_rockafellarUryasev (hint_id hfg) hβ).1 (q₁ + q₂)
    have h2 := (expectedShortfall_eq_rockafellarUryasev (hint_id hf) hβ).2.1 hβ0
    have h3 := (expectedShortfall_eq_rockafellarUryasev (hint_id hg) hβ).2.1 hβ0
    have hpull : ∀ {Z : Ω → ℝ} (_hZ : Integrable Z P) (q : ℝ),
        ∫ x, max (x - q) 0 ∂(P.map Z) = ∫ ω, max (Z ω - q) 0 ∂P := fun hZ q ↦
      integral_map hZ.aemeasurable
        ((continuous_id.sub continuous_const).max continuous_const).aestronglyMeasurable
    rw [hpull hfg] at h1; rw [hpull hf] at h2; rw [hpull hg] at h3
    have hi1 : Integrable (fun ω ↦ max (f ω - q₁) 0) P :=
      (hf.sub (integrable_const _)).sup (integrable_const 0)
    have hi2 : Integrable (fun ω ↦ max (g ω - q₂) 0) P :=
      (hg.sub (integrable_const _)).sup (integrable_const 0)
    have hmono : ∫ ω, max (f ω + g ω - (q₁ + q₂)) 0 ∂P ≤
        ∫ ω, max (f ω - q₁) 0 ∂P + ∫ ω, max (g ω - q₂) 0 ∂P := by
      rw [← integral_add hi1 hi2]
      exact integral_mono ((hfg.sub (integrable_const _)).sup (integrable_const 0)) (hi1.add hi2)
        fun ω ↦ max_le (by linarith [le_max_left (f ω - q₁) 0, le_max_left (g ω - q₂) 0])
          (add_nonneg (le_max_right _ _) (le_max_right _ _))
    linarith [mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hpos.le)]

private theorem quantile_map_mono_of_ae_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f g : Ω → ℝ} (hf : AEMeasurable f P) (hg : AEMeasurable g P)
    (hfg : f ≤ᵐ[P] g) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (P.map f).quantile u ≤ (P.map g).quantile u := by
  have : IsProbabilityMeasure (P.map f) := isProbabilityMeasure_map_of_aemeasurable hf
  have : IsProbabilityMeasure (P.map g) := isProbabilityMeasure_map_of_aemeasurable hg
  refine (Measure.cdf_le_iff_quantile_le (P.map f) (P.map g)).mp (fun x ↦ ?_) u hu.1 hu.2
  rw [cdf_eq_real, cdf_eq_real, Measure.real_def, Measure.real_def,
    Measure.map_apply_of_aemeasurable hf measurableSet_Iic,
    Measure.map_apply_of_aemeasurable hg measurableSet_Iic]
  exact ENNReal.toReal_mono (measure_ne_top _ _)
    (measure_mono_ae (hfg.mono fun _ h hgx ↦ h.trans hgx))

private theorem quantile_map_add_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) (c : ℝ)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (P.map (fun ω ↦ f ω + c)).quantile u = (P.map f).quantile u + c := by
  have : IsProbabilityMeasure (P.map f) := isProbabilityMeasure_map_of_aemeasurable hf
  have hmap : P.map (fun ω ↦ f ω + c) = (P.map f).map (fun x : ℝ ↦ x + c) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_id.add_const c).aemeasurable hf).symm
  rw [hmap]
  exact Measure.quantile_map_of_monotone (monotone_id.add_const c)
    (continuous_id.add continuous_const) hu.1 hu.2

private theorem quantile_map_const_mul {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : AEMeasurable f P) {c : ℝ} (hc : 0 ≤ c)
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    (P.map (fun ω ↦ c * f ω)).quantile u = c * (P.map f).quantile u := by
  have : IsProbabilityMeasure (P.map f) := isProbabilityMeasure_map_of_aemeasurable hf
  have hmap : P.map (fun ω ↦ c * f ω) = (P.map f).map (fun x : ℝ ↦ c * x) :=
    (AEMeasurable.map_map_of_aemeasurable (measurable_const_mul c).aemeasurable hf).symm
  rw [hmap]; exact Measure.quantile_map_const_mul hc hu.1 hu.2

/-- Coherence of `expectedShortfall` on `Lp ℝ p P` for every `1 ≤ p` (including `p = 1, ⊤`). -/
theorem expectedShortfall_isCoherentRiskMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p : ℝ≥0∞} (hp : 1 ≤ p) {β : ℝ} (hβ : β ∈ Set.Ico (0 : ℝ) 1) :
    IsCoherentRiskMeasure (Lp.const p P (1 : ℝ))
      (fun f : Lp ℝ p P ↦ expectedShortfall (P.map (f : Ω → ℝ)) β) := by
  have hpos : 0 < 1 - β := by linarith [hβ.2]
  have hq_int : ∀ f : Lp ℝ p P, IntegrableOn (P.map (f : Ω → ℝ)).quantile (Set.Ioo β 1) :=
    fun f ↦ by
    have hm := (Lp.aestronglyMeasurable f).aemeasurable
    have : IsProbabilityMeasure (P.map (f : Ω → ℝ)) := isProbabilityMeasure_map_of_aemeasurable hm
    exact ((Measure.integrableOn_quantile_iff _).mpr
      ((integrable_map_measure aestronglyMeasurable_id hm).mpr
        ((Lp.memLp f).integrable hp))).mono_set (Set.Ioo_subset_Ioo hβ.1 le_rfl)
  refine ⟨fun f g hfg ↦ ?_, fun f c ↦ ?_, fun f c hc ↦ ?_, fun f g ↦ ?_⟩
  · dsimp only; rw [expectedShortfall_apply, expectedShortfall_apply]
    exact mul_le_mul_of_nonneg_left (setIntegral_mono_on (hq_int f) (hq_int g) measurableSet_Ioo
      fun u hu ↦ quantile_map_mono_of_ae_le (Lp.aestronglyMeasurable f).aemeasurable
        (Lp.aestronglyMeasurable g).aemeasurable ((Lp.coeFn_le f g).mpr hfg)
        ⟨hβ.1.trans_lt hu.1, hu.2⟩) (inv_nonneg.mpr hpos.le)
  · dsimp only
    have hae : ((f + c • Lp.const p P (1 : ℝ) : Lp ℝ p P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const p P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const p P (1 : ℝ)), Lp.coeFn_const p P (1 : ℝ)] with ω h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Function.const_apply, smul_eq_mul, mul_one]
    rw [expectedShortfall_apply, expectedShortfall_apply, Measure.map_congr hae,
      setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
        quantile_map_add_const (Lp.aestronglyMeasurable f).aemeasurable c
          ⟨hβ.1.trans_lt hu.1, hu.2⟩),
      integral_add (hq_int f) (integrableOn_const (by simp)), setIntegral_const, Measure.real_def,
      Real.volume_Ioo, ENNReal.toReal_ofReal hpos.le, smul_eq_mul, mul_add, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
  · dsimp only
    have hae : ((c • f : Lp ℝ p P) : Ω → ℝ) =ᵐ[P] fun ω ↦ c * f ω :=
      (Lp.coeFn_smul c f).mono fun _ h ↦ by rw [h, Pi.smul_apply, smul_eq_mul]
    rw [expectedShortfall_apply, expectedShortfall_apply, Measure.map_congr hae,
      setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦
        quantile_map_const_mul (Lp.aestronglyMeasurable f).aemeasurable hc
          ⟨hβ.1.trans_lt hu.1, hu.2⟩), integral_const_mul]; ring
  · dsimp only; rw [Measure.map_congr (Lp.coeFn_add f g)]
    exact expectedShortfall_subadditive ((Lp.memLp f).integrable hp) ((Lp.memLp g).integrable hp) hβ

private theorem stepSpectrum_eq_sum_cvarSpectrum {n : ℕ} {t : Fin (n + 1) → ℝ}
    (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t) (σ : Fin n → ℝ)
    {u : ℝ} (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    stepSpectrum t σ u = ∑ j : Fin n, kusuokaWeight t σ j * cvarSpectrum (t j.castSucc) u := by
  have ht_lt : ∀ j : Fin n, t j.castSucc < 1 := fun j ↦ ht1 ▸ ht (by simp [Fin.lt_def, Fin.last])
  have hne : (Finset.univ.filter fun i : Fin (n + 1) ↦ t i ≤ u).Nonempty :=
    ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht0.symm ▸ hu.1⟩⟩
  set m := (Finset.univ.filter fun i : Fin (n + 1) ↦ t i ≤ u).max' hne
  have hm_le : t m ≤ u := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
  have hm_lt : m.1 < n := by
    by_contra hge
    have hmeq : m = Fin.last n := Fin.ext (by simp [Fin.last]; omega)
    rw [hmeq, ht1] at hm_le; linarith [hu.2]
  set k : Fin n := ⟨m.1, hm_lt⟩
  have hkc : k.castSucc = m := Fin.ext rfl
  have hku_lt : u < t k.succ := by
    by_contra hle; push Not at hle
    have hle' : k.succ.1 ≤ m.1 := Finset.le_max' _ k.succ
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    simp [k] at hle'
  have hlhs : stepSpectrum t σ u = σ k := by
    rw [stepSpectrum_apply, Finset.sum_eq_single k]
    · exact Set.indicator_of_mem
        (show u ∈ Set.Ico (t k.castSucc) (t k.succ) from ⟨hkc.symm ▸ hm_le, hku_lt⟩) _
    · intro j _ hjk
      refine Set.indicator_of_notMem (fun hj ↦ hjk ?_) _
      by_contra hne'; rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have : t j.succ ≤ t k.castSucc := ht.monotone (by simp [Fin.le_def]; omega)
        linarith [hj.2, hkc.symm ▸ hm_le]
      · have : t k.succ ≤ t j.castSucc := ht.monotone (by simp [Fin.le_def]; omega)
        linarith [hj.1, hku_lt]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have hrhs : ∑ j : Fin n, kusuokaWeight t σ j * cvarSpectrum (t j.castSucc) u =
      ∑ j ∈ Finset.univ.filter (· ≤ k),
        (if j.1 = 0 then σ j else σ j - σ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [kusuokaWeight_apply, cvarSpectrum_apply]
    have hiff : t j.castSucc ≤ u ↔ j ≤ k :=
      ⟨fun hle ↦ Finset.le_max' _ j.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩),
        fun hjk ↦ (ht.monotone (Fin.castSucc_le_castSucc_iff.mpr hjk)).trans (hkc.symm ▸ hm_le)⟩
    by_cases hjk : j ≤ k
    · have h1m : 1 - t j.castSucc ≠ 0 := by linarith [ht_lt j]
      simp only [hiff.mpr hjk, hu.2, hjk, and_self, ↓reduceIte]
      rw [mul_assoc, mul_inv_cancel₀ h1m, mul_one]
    · have hcond : ¬ (t j.castSucc ≤ u ∧ u < 1) := fun h ↦ hjk (hiff.mp h.1)
      simp only [hcond, hjk, ↓reduceIte, mul_zero]
  have hteles : ∀ m' (hm' : m' < n), ∑ j ∈ Finset.univ.filter (· ≤ (⟨m', hm'⟩ : Fin n)),
      (if j.1 = 0 then σ j else σ j - σ ⟨j.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) j.2⟩) =
        σ ⟨m', hm'⟩ := by
    intro m'; induction m' with
    | zero =>
      intro hm'; rw [Finset.sum_eq_single (⟨0, hm'⟩ : Fin n)]
      · simp
      · intro j hj hne'
        exact absurd (Fin.ext (Nat.eq_zero_of_le_zero (Finset.mem_filter.mp hj).2)) hne'
      · intro h
        have h0 : (⟨0, hm'⟩ : Fin n) ∈ Finset.univ.filter (· ≤ (⟨0, hm'⟩ : Fin n)) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩
        exact absurd h0 h
    | succ r ih =>
      intro hm'
      have hsplit : Finset.univ.filter (· ≤ (⟨r + 1, hm'⟩ : Fin n)) =
          insert ⟨r + 1, hm'⟩ (Finset.univ.filter (· ≤ (⟨r, by omega⟩ : Fin n))) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.ext_iff]; omega
      rw [hsplit, Finset.sum_insert (by simp [Fin.le_def]), ih (by omega)]; simp
  rw [hlhs, hrhs, hteles k.1 k.2]

/-- **Finite Kusuoka CVaR-mixture representation of step spectra**. -/
theorem spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall {n : ℕ}
    {t : Fin (n + 1) → ℝ} (ht0 : t 0 = 0) (ht1 : t (Fin.last n) = 1) (ht : StrictMono t)
    {σ : Fin n → ℝ} (hσ0 : ∀ j, 0 ≤ σ j) (hσm : Monotone σ) :
    (∀ j : Fin n, 0 ≤ kusuokaWeight t σ j) ∧
    (∀ u ∈ Set.Ico (0 : ℝ) 1,
      stepSpectrum t σ u = ∑ j : Fin n, kusuokaWeight t σ j * cvarSpectrum (t j.castSucc) u) ∧
    (∑ j : Fin n, kusuokaWeight t σ j = ∫ u in Set.Ioo (0 : ℝ) 1, stepSpectrum t σ u) ∧
    (∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable id μ →
      spectralRiskMeasure (stepSpectrum t σ) μ =
        ∑ j : Fin n, kusuokaWeight t σ j * expectedShortfall μ (t j.castSucc)) := by
  have ht_lt : ∀ j : Fin n, t j.castSucc < 1 := fun j ↦ ht1 ▸ ht (by simp [Fin.lt_def, Fin.last])
  have ht_nn : ∀ j : Fin n, 0 ≤ t j.castSucc := fun j ↦ ht0 ▸ ht.monotone (Fin.zero_le _)
  have hw_nn : ∀ j : Fin n, 0 ≤ kusuokaWeight t σ j := fun j ↦ by
    rw [kusuokaWeight_apply]; refine mul_nonneg ?_ (by linarith [ht_lt j])
    split_ifs
    · exact hσ0 j
    · exact sub_nonneg.mpr (hσm (by simp [Fin.le_def]))
  have hpt : ∀ u ∈ Set.Ico (0 : ℝ) 1, stepSpectrum t σ u =
      ∑ j : Fin n, kusuokaWeight t σ j * cvarSpectrum (t j.castSucc) u :=
    fun _ hu ↦ stepSpectrum_eq_sum_cvarSpectrum ht0 ht1 ht σ hu
  have hsum : ∑ j : Fin n, kusuokaWeight t σ j = ∫ u in Set.Ioo (0 : ℝ) 1, stepSpectrum t σ u := by
    rw [setIntegral_congr_fun measurableSet_Ioo (fun u hu ↦ hpt u ⟨hu.1.le, hu.2⟩),
      integral_finset_sum_aux Finset.univ fun j _ ↦
        ((isRiskSpectrum_cvarSpectrum ⟨ht_nn j, ht_lt j⟩).integrableOn).const_mul _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, (isRiskSpectrum_cvarSpectrum ⟨ht_nn j, ht_lt j⟩).2.2, mul_one]
  refine ⟨hw_nn, hpt, hsum, fun μ _ hμ ↦ ?_⟩
  have hq_int : IntegrableOn μ.quantile (Set.Ioo (0 : ℝ) 1) :=
    (Measure.integrableOn_quantile_iff μ).mpr hμ
  rw [spectralRiskMeasure_apply,
    setIntegral_congr_fun measurableSet_Ioo
      (g := fun u ↦ ∑ j : Fin n,
        kusuokaWeight t σ j * (cvarSpectrum (t j.castSucc) u * μ.quantile u))
      (fun u hu ↦ by
        dsimp only; rw [hpt u ⟨hu.1.le, hu.2⟩, Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ mul_assoc _ _ _),
    integral_finset_sum_aux Finset.univ fun j _ ↦ ?_]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← spectralRiskMeasure_apply,
      spectralRiskMeasure_cvarSpectrum ⟨ht_nn j, ht_lt j⟩]
  · have hc_m : Measurable (cvarSpectrum (t j.castSucc)) := by
      rw [show cvarSpectrum (t j.castSucc) =
          (Set.Ico (t j.castSucc) 1).indicator (fun _ ↦ (1 - t j.castSucc)⁻¹) by
        ext u; rw [cvarSpectrum_apply, Set.indicator_apply]; simp [Set.mem_Ico]]
      exact measurable_const.indicator measurableSet_Ico
    refine ((hq_int.norm.const_mul (1 - t j.castSucc)⁻¹).mono'
      (hc_m.mul μ.measurable_quantile).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u _ ↦ ?_)).const_mul _
    rw [Pi.mul_apply, norm_mul, cvarSpectrum_apply]; split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (by linarith [ht_lt j]))]
    · simp only [norm_zero, zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (by linarith [ht_lt j])) (norm_nonneg _)

private theorem ae_abs_quantile_le_norm_Lp_top {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (f : Lp ℝ ⊤ P) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, |(P.map (f : Ω → ℝ)).quantile u| ≤ ‖f‖ := by
  have hm := (Lp.aestronglyMeasurable f).aemeasurable
  have : IsProbabilityMeasure (P.map (f : Ω → ℝ)) := isProbabilityMeasure_map_of_aemeasurable hm
  have hbound : ∀ᵐ ω ∂P, (f : Ω → ℝ) ω ∈ Set.Icc (-‖f‖) ‖f‖ := by
    have hlt' : eLpNormEssSup (f : Ω → ℝ) P ≠ ∞ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]; exact (Lp.memLp f).eLpNorm_lt_top.ne
    filter_upwards [ae_le_eLpNormEssSup (f := (f : Ω → ℝ)) (μ := P)] with ω hω
    have h1 : ‖(f : Ω → ℝ) ω‖ ≤ ‖f‖ := by
      rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable f)]
      simpa [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using
        ENNReal.toReal_mono hlt' hω
    exact abs_le.mp (by simpa [Real.norm_eq_abs] using h1)
  exact fun u hu ↦ abs_le.mpr
    (Set.ordConnected_Icc.quantile_mem ((ae_map_iff hm measurableSet_Icc).mpr hbound) hu.1 hu.2)

/-- Comonotonic additivity of `spectralRiskMeasure φ` on `Lp ℝ ⊤ P` for any integrable `φ`. -/
theorem spectralRiskMeasure_comonotonic_additive {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IntegrableOn φ (Set.Ioo (0 : ℝ) 1))
    {f g : Lp ℝ ⊤ P} (hcom : AreComonotonicPair P (f : Ω → ℝ) (g : Ω → ℝ)) :
    spectralRiskMeasure φ (P.map ((f + g : Lp ℝ ⊤ P) : Ω → ℝ)) =
      spectralRiskMeasure φ (P.map (f : Ω → ℝ)) + spectralRiskMeasure φ (P.map (g : Ω → ℝ)) := by
  rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply, spectralRiskMeasure_apply,
    Measure.map_congr (Lp.coeFn_add f g)]
  have hint : ∀ h : Lp ℝ ⊤ P,
      IntegrableOn (fun u ↦ φ u * (P.map (h : Ω → ℝ)).quantile u) (Set.Ioo (0 : ℝ) 1) := fun h ↦
    (hφ.norm.mul_const ‖h‖).mono'
      (hφ.aestronglyMeasurable.mul (Measure.measurable_quantile _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ae_abs_quantile_le_norm_Lp_top h u hu) (abs_nonneg _))
  rw [show ((f : Ω → ℝ) + (g : Ω → ℝ)) = fun ω ↦ f ω + g ω from rfl,
    setIntegral_congr_fun measurableSet_Ioo
      (g := fun u ↦ φ u * (P.map (f : Ω → ℝ)).quantile u + φ u * (P.map (g : Ω → ℝ)).quantile u)
      (fun u hu ↦ by
        dsimp only; rw [hcom.quantile_map_add (Lp.aestronglyMeasurable f).aemeasurable
          (Lp.aestronglyMeasurable g).aemeasurable hu, mul_add]), integral_add (hint f) (hint g)]

private theorem spectralRiskMeasure_subadditive_of_isRiskSpectrum {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsRiskSpectrum φ)
    (f g : Lp ℝ ⊤ P) :
    spectralRiskMeasure φ (P.map ((f + g : Lp ℝ ⊤ P) : Ω → ℝ)) ≤
      spectralRiskMeasure φ (P.map (f : Ω → ℝ)) + spectralRiskMeasure φ (P.map (g : Ω → ℝ)) := by
  set ψ : ℕ → ℝ → ℝ := fun n ↦
    stepSpectrum (fun j : Fin (2 ^ n + 1) ↦ (j.1 : ℝ) / (2 ^ n : ℝ))
      (fun j : Fin (2 ^ n) ↦ φ ((j.1 : ℝ) / (2 ^ n : ℝ)))
  have hsub_n : ∀ n : ℕ, spectralRiskMeasure (ψ n) (P.map ((f + g : Lp ℝ ⊤ P) : Ω → ℝ)) ≤
      spectralRiskMeasure (ψ n) (P.map (f : Ω → ℝ)) +
        spectralRiskMeasure (ψ n) (P.map (g : Ω → ℝ)) := fun n ↦ by
    have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    have hlt : ∀ {k : ℕ}, k < 2 ^ n → (k : ℝ) / (2 ^ n : ℝ) < 1 := fun hk ↦
      (div_lt_one h2pos).mpr (by exact_mod_cast hk)
    have hkus := spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall
      (t := fun j : Fin (2 ^ n + 1) ↦ (j.1 : ℝ) / (2 ^ n : ℝ)) (by simp) (by simp)
      (fun _ _ hab ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) h2pos)
      (fun j ↦ hφ.1 _ ⟨by positivity, hlt j.2⟩)
      (fun a b hab ↦ hφ.2.1 ⟨by positivity, hlt a.2⟩ ⟨by positivity, hlt b.2⟩
        (div_le_div_of_nonneg_right (Nat.cast_le.mpr hab) h2pos.le))
    have hint_id : ∀ h : Lp ℝ ⊤ P, Integrable id (P.map (h : Ω → ℝ)) := fun h ↦
      (integrable_map_measure aestronglyMeasurable_id (Lp.aestronglyMeasurable h).aemeasurable).mpr
        ((Lp.memLp h).integrable le_top)
    have : IsProbabilityMeasure (P.map (f : Ω → ℝ)) :=
      isProbabilityMeasure_map_of_aemeasurable (Lp.aestronglyMeasurable f).aemeasurable
    have : IsProbabilityMeasure (P.map (g : Ω → ℝ)) :=
      isProbabilityMeasure_map_of_aemeasurable (Lp.aestronglyMeasurable g).aemeasurable
    have : IsProbabilityMeasure (P.map ((f + g : Lp ℝ ⊤ P) : Ω → ℝ)) :=
      isProbabilityMeasure_map_of_aemeasurable (Lp.aestronglyMeasurable (f + g)).aemeasurable
    rw [hkus.2.2.2 _ (hint_id (f + g)), hkus.2.2.2 _ (hint_id f), hkus.2.2.2 _ (hint_id g),
      ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left
        ((expectedShortfall_isCoherentRiskMeasure (P := P) le_top
          ⟨by positivity, hlt j.2⟩).2.2.2 f g) (hkus.1 j)
  have hψ_val : ∀ n u, u ∈ Set.Ioo (0 : ℝ) 1 →
      ∃ k : ℕ, k < 2 ^ n ∧ (k : ℝ) / (2 ^ n : ℝ) ≤ u ∧ u < ((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ) ∧
        ψ n u = φ ((k : ℝ) / (2 ^ n : ℝ)) := fun n u hu ↦ by
    have hu0 : 0 < u := hu.1; have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
    set k := Nat.floor (u * (2 ^ n : ℝ))
    have hk_le : (k : ℝ) ≤ u * (2 ^ n : ℝ) := Nat.floor_le (by positivity)
    have hlt_k : u * (2 ^ n : ℝ) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hk_lt : k < 2 ^ n := by
      have hlt' : (k : ℝ) < ((2 ^ n : ℕ) : ℝ) := by
        push_cast; exact lt_of_le_of_lt hk_le (by nlinarith [hu.2])
      exact_mod_cast hlt'
    refine ⟨k, hk_lt, (div_le_iff₀ h2pos).mpr hk_le,
      (lt_div_iff₀ h2pos).mpr (by push_cast; linarith), ?_⟩
    dsimp only [ψ]; rw [stepSpectrum_apply, Finset.sum_eq_single ⟨k, hk_lt⟩]
    · exact Set.indicator_of_mem (show u ∈ Set.Ico ((k : ℝ) / (2 ^ n : ℝ))
        (((k + 1 : ℕ) : ℝ) / (2 ^ n : ℝ)) from
        ⟨(div_le_iff₀ h2pos).mpr hk_le, (lt_div_iff₀ h2pos).mpr (by push_cast; linarith)⟩) _
    · intro j _ hjk; refine Set.indicator_of_notMem (fun hj ↦ hjk ?_) _
      have h1 : (j.1 : ℝ) ≤ u * (2 ^ n : ℝ) := (div_le_iff₀ h2pos).mp hj.1
      have h2 : u * (2 ^ n : ℝ) < (j.1 : ℝ) + 1 := by
        have := (lt_div_iff₀ h2pos).mp hj.2
        have hs : (j.succ.1 : ℝ) = (j.1 : ℝ) + 1 := by simp [Fin.val_succ]
        linarith
      exact Fin.ext (le_antisymm (Nat.le_floor h1)
        (Nat.lt_succ_iff.mp (by exact_mod_cast lt_of_le_of_lt hk_le h2)))
    · intro h; exact absurd (Finset.mem_univ _) h
  have htend : ∀ h : Lp ℝ ⊤ P,
      Tendsto (fun n ↦ spectralRiskMeasure (ψ n) (P.map (h : Ω → ℝ))) atTop
        (𝓝 (spectralRiskMeasure φ (P.map (h : Ω → ℝ)))) := fun h ↦ by
    simp only [spectralRiskMeasure_apply]
    have hnull : volume.restrict (Set.Ioo (0 : ℝ) 1)
        {u | u ∈ Set.Ico (0 : ℝ) 1 ∧ ¬ContinuousWithinAt φ (Set.Ico (0 : ℝ) 1) u} = 0 :=
      le_antisymm ((Measure.restrict_le_self _).trans_eq
        (hφ.2.1.countable_not_continuousWithinAt.measure_zero volume)) bot_le
    refine tendsto_integral_of_dominated_convergence (fun u ↦ φ u * ‖h‖)
      (fun n ↦ ((Finset.measurable_sum _ fun _ _ ↦
        measurable_const.indicator measurableSet_Ico).mul
          (Measure.measurable_quantile _)).aestronglyMeasurable)
      (hφ.integrableOn.mul_const ‖h‖) (fun n ↦ ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      obtain ⟨k, hk_lt, hku, _, hval⟩ := hψ_val n u hu
      have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
      have hk1 : (k : ℝ) / (2 ^ n : ℝ) < 1 := (div_lt_one h2pos).mpr (by exact_mod_cast hk_lt)
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hval ▸ hφ.1 _ ⟨by positivity, hk1⟩),
        Real.norm_eq_abs]
      exact mul_le_mul (hval ▸ hφ.2.1 ⟨by positivity, hk1⟩ ⟨hu.1.le, hu.2⟩ hku)
        (ae_abs_quantile_le_norm_Lp_top h u hu) (abs_nonneg _) (hφ.1 u ⟨hu.1.le, hu.2⟩)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo,
        compl_mem_ae_iff.mpr hnull] with u hu hcont
      have hu0 : 0 < u := hu.1
      have hc : ContinuousWithinAt φ (Set.Ico (0 : ℝ) 1) u := by
        by_contra hnc; exact hcont ⟨⟨hu.1.le, hu.2⟩, hnc⟩
      have hseq : Tendsto (fun n : ℕ ↦ (Nat.floor (u * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ))
          atTop (𝓝[Set.Ico (0 : ℝ) 1] u) := by
        rw [tendsto_nhdsWithin_iff]; refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_,
          Eventually.of_forall fun n ↦ ?_⟩
        · obtain ⟨N, hN⟩ := exists_nat_gt ε⁻¹; refine ⟨N, fun n hn ↦ ?_⟩
          have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
          have hk_le : (Nat.floor (u * (2 ^ n : ℝ)) : ℝ) ≤ u * (2 ^ n : ℝ) :=
            Nat.floor_le (by positivity)
          have hlt1 : u - (Nat.floor (u * (2 ^ n : ℝ)) : ℝ) / (2 ^ n : ℝ) < (2 ^ n : ℝ)⁻¹ := by
            rw [sub_lt_iff_lt_add, inv_eq_one_div, ← add_div, lt_div_iff₀ h2pos]
            linarith [Nat.lt_floor_add_one (u * (2 ^ n : ℝ))]
          rw [Real.dist_eq, abs_sub_comm,
            abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀ h2pos).mpr hk_le))]
          have h2n : (N : ℝ) ≤ (2 ^ n : ℝ) := by exact_mod_cast hn.trans Nat.lt_two_pow_self.le
          exact hlt1.trans ((inv_lt_comm₀ h2pos hε).mpr (by linarith))
        · have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
          exact ⟨by positivity,
            ((div_le_iff₀ h2pos).mpr (Nat.floor_le (by positivity))).trans_lt hu.2⟩
      exact ((hc.tendsto.comp hseq).congr fun n ↦ by
        obtain ⟨k, _, hku, hku', hval⟩ := hψ_val n u hu
        have h2pos : (0 : ℝ) < (2 ^ n : ℝ) := by positivity
        have hk_eq : Nat.floor (u * (2 ^ n : ℝ)) = k := le_antisymm
          (Nat.lt_succ_iff.mp (by
            have : u * (2 ^ n : ℝ) < ((k + 1 : ℕ) : ℝ) := (lt_div_iff₀ h2pos).mp hku'
            exact_mod_cast lt_of_le_of_lt (Nat.floor_le (by positivity)) this))
          (Nat.le_floor ((div_le_iff₀ h2pos).mp hku))
        simp [hk_eq, hval]).mul_const _
  exact le_of_tendsto_of_tendsto (htend (f + g)) ((htend f).add (htend g))
    (Eventually.of_forall hsub_n)

/-- **Sufficiency of risk spectra for coherence**: for ANY probability space `(Ω, P)` and ANY
`φ` satisfying `IsRiskSpectrum φ`, `f ↦ spectralRiskMeasure φ (P.map f)` is coherent on
`Lp ℝ ⊤ P`. -/
theorem spectralRiskMeasure_isCoherentRiskMeasure {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsRiskSpectrum φ) :
    IsCoherentRiskMeasure (Lp.const ⊤ P (1 : ℝ))
      (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure φ (P.map (f : Ω → ℝ))) := by
  have hφ_int : IntegrableOn φ (Set.Ioo (0 : ℝ) 1) := hφ.integrableOn
  have hint_prod : ∀ f : Lp ℝ ⊤ P,
      IntegrableOn (fun u ↦ φ u * (P.map (f : Ω → ℝ)).quantile u) (Set.Ioo (0 : ℝ) 1) := fun f ↦
    (hφ_int.norm.mul_const ‖f‖).mono'
      (hφ_int.aestronglyMeasurable.mul (Measure.measurable_quantile _).aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (ae_abs_quantile_le_norm_Lp_top f u hu) (abs_nonneg _))
  refine ⟨fun f g hfg ↦ ?_, fun f c ↦ ?_, fun f c hc ↦ ?_,
    fun f g ↦ spectralRiskMeasure_subadditive_of_isRiskSpectrum hφ f g⟩
  · dsimp only; rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply]
    exact setIntegral_mono_on (hint_prod f) (hint_prod g) measurableSet_Ioo fun u hu ↦
      mul_le_mul_of_nonneg_left
        (quantile_map_mono_of_ae_le (Lp.aestronglyMeasurable f).aemeasurable
          (Lp.aestronglyMeasurable g).aemeasurable ((Lp.coeFn_le f g).mpr hfg) hu)
        (hφ.1 u ⟨hu.1.le, hu.2⟩)
  · dsimp only
    have hae : ((f + c • Lp.const ⊤ P (1 : ℝ) : Lp ℝ ⊤ P) : Ω → ℝ) =ᵐ[P] fun ω ↦ f ω + c := by
      filter_upwards [Lp.coeFn_add f (c • Lp.const ⊤ P (1 : ℝ)),
        Lp.coeFn_smul c (Lp.const ⊤ P (1 : ℝ)), Lp.coeFn_const ⊤ P (1 : ℝ)] with ω h1 h2 h3
      rw [h1, Pi.add_apply, h2, Pi.smul_apply, h3, Function.const_apply, smul_eq_mul, mul_one]
    rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply, Measure.map_congr hae,
      setIntegral_congr_fun measurableSet_Ioo
        (g := fun u ↦ φ u * (P.map (f : Ω → ℝ)).quantile u + c * φ u) (fun u hu ↦ by
          dsimp only
          rw [quantile_map_add_const (Lp.aestronglyMeasurable f).aemeasurable c hu]; ring),
      integral_add (hint_prod f) (hφ_int.const_mul c), integral_const_mul, hφ.2.2, mul_one]
  · dsimp only
    have hae : ((c • f : Lp ℝ ⊤ P) : Ω → ℝ) =ᵐ[P] fun ω ↦ c * f ω :=
      (Lp.coeFn_smul c f).mono fun _ h ↦ by rw [h, Pi.smul_apply, smul_eq_mul]
    rw [spectralRiskMeasure_apply, spectralRiskMeasure_apply, Measure.map_congr hae,
      setIntegral_congr_fun measurableSet_Ioo
        (g := fun u ↦ c * (φ u * (P.map (f : Ω → ℝ)).quantile u)) (fun u hu ↦ by
          dsimp only
          rw [quantile_map_const_mul (Lp.aestronglyMeasurable f).aemeasurable hc hu]; ring),
      integral_const_mul]

/-- Gain-convention bridge: `X ↦ spectralRiskMeasure φ (P.map (-X))` is antitone,
cash-subtractive, positively homogeneous, and subadditive on `Lp ℝ ⊤ P`. -/
theorem spectralRiskMeasure_gain_convention {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsRiskSpectrum φ) :
    let ρ : Lp ℝ ⊤ P → ℝ := fun X ↦ spectralRiskMeasure φ (P.map (-(X : Ω → ℝ)))
    (∀ X Y, X ≤ Y → ρ Y ≤ ρ X) ∧ (∀ X (c : ℝ), ρ (X + c • Lp.const ⊤ P (1 : ℝ)) = ρ X - c) ∧
    (∀ X {c : ℝ}, 0 ≤ c → ρ (c • X) = c * ρ X) ∧ (∀ X Y, ρ (X + Y) ≤ ρ X + ρ Y) := by
  intro ρ; have hcoh := spectralRiskMeasure_isCoherentRiskMeasure (P := P) hφ
  have hneg : ∀ X : Lp ℝ ⊤ P, ρ X = spectralRiskMeasure φ (P.map ((-X : Lp ℝ ⊤ P) : Ω → ℝ)) :=
    fun X ↦ by dsimp only [ρ]; rw [Measure.map_congr (Lp.coeFn_neg X).symm]
  refine ⟨fun X Y h ↦ by rw [hneg X, hneg Y]; exact hcoh.1 (-Y) (-X) (neg_le_neg h),
    fun X c ↦ by
      rw [hneg, hneg, show -(X + c • Lp.const ⊤ P (1 : ℝ)) = -X + (-c) • Lp.const ⊤ P (1 : ℝ) by
        rw [neg_add, neg_smul]]
      have h := hcoh.2.1 (-X) (-c); dsimp only at h; linarith,
    fun X c hc ↦ by
      rw [hneg, hneg, show -(c • X) = c • (-X) by rw [smul_neg]]; exact hcoh.2.2.1 (-X) hc,
    fun X Y ↦ by rw [hneg, hneg, hneg, neg_add]; exact hcoh.2.2.2 (-X) (-Y)⟩

private theorem map_indicator_eq_of_measure_eq {P : Measure ℝ} [IsFiniteMeasure P]
    {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (hAB : P A = P B) :
    P.map (A.indicator (fun _ ↦ (1 : ℝ))) = P.map (B.indicator (fun _ ↦ (1 : ℝ))) := by
  classical
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply (measurable_const.indicator hA) hs,
    Measure.map_apply (measurable_const.indicator hB) hs]
  have hpre : ∀ C : Set ℝ, C.indicator (fun _ ↦ (1 : ℝ)) ⁻¹' s =
      (if (1 : ℝ) ∈ s then C else ∅) ∪ (if (0 : ℝ) ∈ s then Cᶜ else ∅) := fun C ↦ by
    ext u
    by_cases hC : u ∈ C <;> by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;>
      simp [hC, h1, h0]
  rw [hpre A, hpre B]
  by_cases h1 : (1 : ℝ) ∈ s <;> by_cases h0 : (0 : ℝ) ∈ s <;> simp only [h1, h0, ↓reduceIte,
    union_empty, empty_union, union_compl_self, hAB]
  rw [measure_compl hA (measure_ne_top _ _), measure_compl hB (measure_ne_top _ _), hAB]

/-- **Acerbi's Converse Theorem**: on `(Ioo 0 1, volume.restrict (Ioo 0 1))`, if `φ` is integrable
on `(0, 1)` and `f ↦ spectralRiskMeasure φ (P.map f)` is coherent on `Lp ℝ ⊤ P`, then
`∫ u in Ioo 0 1, φ u = 1`, `0 ≤ φ` a.e., and `φ` agrees a.e. with a literal `IsRiskSpectrum σ`. -/
theorem spectralRiskMeasure_acerbi_converse {φ : ℝ → ℝ}
    (hφ : IntegrableOn φ (Set.Ioo (0 : ℝ) 1))
    (hcoh : let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
      have : IsFiniteMeasure P := ⟨by simp⟩
      IsCoherentRiskMeasure (Lp.const ⊤ P (1 : ℝ))
        (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure φ (P.map (f : ℝ → ℝ)))) :
    (∫ u in Set.Ioo (0 : ℝ) 1, φ u = 1) ∧
    (∀ᵐ u ∂(volume.restrict (Set.Ioo (0 : ℝ) 1)), 0 ≤ φ u) ∧
    (∃ σ : ℝ → ℝ, IsRiskSpectrum σ ∧ φ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] σ) := by
  set P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1) with hP_def
  have _hP_prob : IsProbabilityMeasure P := ⟨by simp [P]⟩
  have hcoh' : IsCoherentRiskMeasure (Lp.const ⊤ P (1 : ℝ))
      (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure φ (P.map (f : ℝ → ℝ))) := hcoh
  have hmono_eval : ∀ {f : ℝ → ℝ} (hf : MemLp f ⊤ P), MonotoneOn f (Set.Ioo (0 : ℝ) 1) →
      spectralRiskMeasure φ (P.map ((hf.toLp f : Lp ℝ ⊤ P) : ℝ → ℝ)) =
        ∫ u in Set.Ioo (0 : ℝ) 1, φ u * f u := fun hf hm ↦ by
    rw [spectralRiskMeasure_apply, Measure.map_congr hf.coeFn_toLp]
    exact integral_congr_ae <| (Measure.quantile_map_volume_Ioo_ae hm).mono fun _ hu ↦ by
      dsimp only; rw [hP_def, hu]
  have hint_one : ∫ u in Set.Ioo (0 : ℝ) 1, φ u = 1 := by
    have h0 : spectralRiskMeasure φ (P.map ((0 : Lp ℝ ⊤ P) : ℝ → ℝ)) = 0 := by
      simpa using hcoh'.2.2.1 (0 : Lp ℝ ⊤ P) (c := 0) le_rfl
    have h1 := hcoh'.2.1 (0 : Lp ℝ ⊤ P) 1; simp only [zero_add, one_smul, h0] at h1
    have hc : spectralRiskMeasure φ (P.map ((Lp.const ⊤ P (1 : ℝ) : Lp ℝ ⊤ P) : ℝ → ℝ)) =
        ∫ u in Set.Ioo (0 : ℝ) 1, φ u := by
      simpa using hmono_eval (memLp_const 1) monotoneOn_const
    linarith
  have hmem_ind : ∀ a b : ℝ, MemLp ((Set.Ioo a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) ⊤ P :=
    fun a b ↦ MemLp.of_bound (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable 1
      (Eventually.of_forall fun _ ↦ by rw [Set.indicator_apply]; split_ifs <;> simp)
  have hmono_tail : ∀ s : ℝ, MonotoneOn ((Set.Ioo s 1).indicator (fun _ ↦ (1 : ℝ)))
      (Set.Ioo (0 : ℝ) 1) := fun s _ _ _ hb hab ↦ by
    simp only [Set.indicator_apply, mem_Ioo]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨lt_of_lt_of_le h1.1 hab, hb.2⟩ h2
    · exact zero_le_one
    · exact le_rfl
  have heval_tail : ∀ {r : ℝ}, 0 ≤ r →
      ∫ u in Set.Ioo (0 : ℝ) 1, φ u * (Set.Ioo r 1).indicator (fun _ ↦ (1 : ℝ)) u =
        ∫ u in Set.Ioo r 1, φ u := fun {r} hr ↦ by
    rw [show (fun u ↦ φ u * (Set.Ioo r 1).indicator (fun _ ↦ (1 : ℝ)) u) =
        (Set.Ioo r 1).indicator φ by
          ext u; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> ring,
      setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo hr le_rfl)]
  have hsub_nonneg : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 → 0 ≤ ∫ u in Set.Ioo s t, φ u := by
    intro s t hs hst ht
    have hle : (hmem_ind t 1).toLp _ ≤ (hmem_ind s 1).toLp _ := (Lp.coeFn_le _ _).mp <| by
      filter_upwards [(hmem_ind t 1).coeFn_toLp, (hmem_ind s 1).coeFn_toLp] with u h1 h2
      rw [h1, h2, Set.indicator_apply, Set.indicator_apply]; split_ifs with h3 h4 h4
      · exact le_rfl
      · exact absurd ⟨lt_of_le_of_lt hst h3.1, h3.2⟩ h4
      · exact zero_le_one
      · exact le_rfl
    have hρ := hcoh'.1 _ _ hle; dsimp only at hρ
    rw [hmono_eval (hmem_ind t 1) (hmono_tail t), hmono_eval (hmem_ind s 1) (hmono_tail s),
      heval_tail (hs.trans hst), heval_tail hs,
      setIntegral_Ioo_split hst ht (hφ.mono_set (Set.Ioo_subset_Ioo hs le_rfl))] at hρ
    linarith
  have hmid_int : ∀ {a b c : ℝ}, 0 ≤ a → a ≤ b → b ≤ c → c ≤ 1 → b - a = c - b →
      ∫ u in Set.Ioo a b, φ u ≤ ∫ u in Set.Ioo b c, φ u := by
    intro a b c ha hab hbc hc hlen
    set f_fn : ℝ → ℝ :=
      (Set.Ioo a b).indicator (fun _ ↦ (1 : ℝ)) + (Set.Ioo c 1).indicator (fun _ ↦ (1 : ℝ))
    set g_fn : ℝ → ℝ := (Set.Ioo b 1).indicator (fun _ ↦ (1 : ℝ))
    have hf_mem : MemLp f_fn ⊤ P := (hmem_ind a b).add (hmem_ind c 1)
    have hg_mem : MemLp g_fn ⊤ P := hmem_ind b 1
    set fLp := hf_mem.toLp f_fn; set gLp := hg_mem.toLp g_fn
    have hsub := hcoh'.2.2.2 fLp gLp; dsimp only at hsub
    have hmap_fg : P.map f_fn = P.map g_fn := by
      have hdisj : Disjoint (Set.Ioo a b) (Set.Ioo c 1) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
      have hf_ind : f_fn = (Set.Ioo a b ∪ Set.Ioo c 1).indicator (fun _ ↦ (1 : ℝ)) := by
        ext u
        by_cases ha' : u ∈ Set.Ioo a b <;> by_cases hc' : u ∈ Set.Ioo c 1
        · exact absurd hc' (Set.disjoint_left.mp hdisj ha')
        · simp [f_fn, ha', hc']
        · simp [f_fn, ha', hc']
        · simp [f_fn, ha', hc']
      rw [hf_ind]; refine map_indicator_eq_of_measure_eq (measurableSet_Ioo.union measurableSet_Ioo)
        measurableSet_Ioo ?_
      rw [hP_def, Measure.restrict_apply (measurableSet_Ioo.union measurableSet_Ioo),
        Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.union_subset (Set.Ioo_subset_Ioo ha (hbc.trans hc))
          (Set.Ioo_subset_Ioo (ha.trans (hab.trans hbc)) le_rfl)),
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (ha.trans hab) le_rfl),
        measure_union hdisj measurableSet_Ioo, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo,
        ← ENNReal.ofReal_add (sub_nonneg.mpr hab) (sub_nonneg.mpr hc)]
      congr 1; linarith
    set h_fn : ℝ → ℝ :=
      (Set.Ioo a 1).indicator (fun _ ↦ (1 : ℝ)) + (Set.Ioo c 1).indicator (fun _ ↦ (1 : ℝ))
    have hh_mem : MemLp h_fn ⊤ P := (hmem_ind a 1).add (hmem_ind c 1)
    have hfg_ae : ((fLp + gLp : Lp ℝ ⊤ P) : ℝ → ℝ) =ᵐ[P] h_fn := by
      have hnull : P ({b} : Set ℝ) = 0 := by
        rw [hP_def, Measure.restrict_apply (measurableSet_singleton b)]
        exact measure_mono_null inter_subset_left (measure_singleton b)
      filter_upwards [Lp.coeFn_add fLp gLp, hf_mem.coeFn_toLp, hg_mem.coeFn_toLp,
        ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with u h1 h2 h3 hu hne
      have hne' : u ≠ b := hne
      change ((fLp + gLp : Lp ℝ ⊤ P) : ℝ → ℝ) u = h_fn u
      rw [h1, Pi.add_apply, h2, h3]
      simp only [f_fn, g_fn, h_fn, Pi.add_apply, Set.indicator_apply, mem_Ioo]
      rcases lt_or_gt_of_ne hne' with hub | hbu
      · have hnb : ¬ (b < u ∧ u < 1) := fun h ↦ by linarith [h.1]
        have hnc : ¬ (c < u ∧ u < 1) := fun h ↦ by linarith [h.1]
        have heq : (a < u ∧ u < b) ↔ (a < u ∧ u < 1) := ⟨fun h ↦ ⟨h.1, hu.2⟩, fun h ↦ ⟨h.1, hub⟩⟩
        simp only [hnb, hnc, heq, ↓reduceIte, add_zero]
      · have hnab : ¬ (a < u ∧ u < b) := fun h ↦ by linarith [h.2]
        have ha1 : a < u ∧ u < 1 := ⟨lt_of_le_of_lt hab hbu, hu.2⟩
        have hb1 : b < u ∧ u < 1 := ⟨hbu, hu.2⟩
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnab,
          ite_eq_left_iff.mpr fun h ↦ absurd ha1 h,
          ite_eq_left_iff.mpr fun h ↦ absurd hb1 h, zero_add, add_comm]
    have h1 : spectralRiskMeasure φ (P.map ((fLp + gLp : Lp ℝ ⊤ P) : ℝ → ℝ)) =
        (∫ u in Set.Ioo a 1, φ u) + (∫ u in Set.Ioo c 1, φ u) := by
      rw [Measure.map_congr hfg_ae, ← Measure.map_congr hh_mem.coeFn_toLp,
        hmono_eval hh_mem ((hmono_tail a).add (hmono_tail c)),
        show (fun u ↦ φ u * h_fn u) = fun u ↦
          (Set.Ioo a 1).indicator φ u + (Set.Ioo c 1).indicator φ u by
            ext u; simp only [h_fn, Pi.add_apply, Set.indicator_apply]; split_ifs <;> ring,
        integral_add (hφ.indicator measurableSet_Ioo) (hφ.indicator measurableSet_Ioo),
        setIntegral_indicator measurableSet_Ioo, setIntegral_indicator measurableSet_Ioo,
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo ha le_rfl),
        Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo (ha.trans (hab.trans hbc)) le_rfl)]
    have h2 : spectralRiskMeasure φ (P.map (gLp : ℝ → ℝ)) = ∫ u in Set.Ioo b 1, φ u := by
      rw [hmono_eval hg_mem (hmono_tail b), heval_tail (ha.trans hab)]
    have h3 : spectralRiskMeasure φ (P.map (fLp : ℝ → ℝ)) = ∫ u in Set.Ioo b 1, φ u := by
      rw [Measure.map_congr hf_mem.coeFn_toLp, hmap_fg, ← Measure.map_congr hg_mem.coeFn_toLp, h2]
    rw [h1, h2, h3] at hsub
    linarith [setIntegral_Ioo_split hab (hbc.trans hc) (hφ.mono_set (Set.Ioo_subset_Ioo ha le_rfl)),
      setIntegral_Ioo_split hbc hc (hφ.mono_set (Set.Ioo_subset_Ioo (ha.trans hab) le_rfl))]
  set φ₀ : ℝ → ℝ := (Set.Ioo (0 : ℝ) 1).indicator φ
  have hφ₀_int : Integrable φ₀ volume := (integrable_indicator_iff measurableSet_Ioo).mpr hφ
  set F : ℝ → ℝ := fun x ↦ ∫ u in (0 : ℝ)..x, φ₀ u
  have hF_sub : ∀ {s t : ℝ}, 0 ≤ s → s ≤ t → t ≤ 1 →
      F t - F s = ∫ u in Set.Ioo s t, φ u := fun {s t} hs hst ht ↦ by
    have h1 : F t - F s = ∫ u in s..t, φ₀ u := by
      dsimp [F]
      linarith [intervalIntegral.integral_add_adjacent_intervals
        (hφ₀_int.intervalIntegrable (a := 0) (b := s))
        (hφ₀_int.intervalIntegrable (a := s) (b := t))]
    rw [h1, intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun _ hu ↦
      Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1)
        ⟨lt_of_le_of_lt hs hu.1, lt_of_lt_of_le hu.2 ht⟩ φ
  have hF_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) F := by
    refine TauCeti.convexOn_of_midpoint (convex_Icc 0 1)
      (intervalIntegral.continuous_primitive (fun _ _ ↦ hφ₀_int.intervalIntegrable)
        0).continuousOn.upperSemicontinuousOn fun x hx y hy ↦ ?_
    have hstep : ∀ {p q : ℝ}, p ∈ Set.Icc (0 : ℝ) 1 → q ∈ Set.Icc (0 : ℝ) 1 → p ≤ q →
        F ((p + q) / 2) ≤ (F p + F q) / 2 := fun {p q} hp hq hpq ↦ by
      have hm1 : p ≤ (p + q) / 2 := by linarith
      have hm2 : (p + q) / 2 ≤ q := by linarith
      linarith [hF_sub hp.1 hm1 (hm2.trans hq.2), hF_sub (hp.1.trans hm1) hm2 hq.2,
        hmid_int hp.1 hm1 hm2 hq.2 (by ring)]
    rw [midpoint_eq_smul_add, invOf_eq_inv, smul_eq_mul,
      show (2 : ℝ)⁻¹ * (x + y) = (x + y) / 2 by ring]
    rcases le_total x y with hxy | hyx
    · linarith [hstep hx hy hxy]
    · rw [add_comm x y]; linarith [hstep hy hx hyx]
  have havg_eq : ∀ {x r : ℝ}, 0 < r → x - r ∈ Set.Icc (0 : ℝ) 1 → x + r ∈ Set.Icc (0 : ℝ) 1 →
      (⨍ y in Metric.closedBall x r, φ₀ y ∂volume) = (F (x + r) - F (x - r)) / (2 * r) := by
    intro x r hr h1 h2
    rw [Real.closedBall_eq_Icc, setAverage_eq, Measure.real_def, Real.volume_Icc,
      show (x + r) - (x - r) = 2 * r by ring, ENNReal.toReal_ofReal (by linarith), smul_eq_mul,
      integral_Icc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo (g := φ) (fun _ hu ↦
        Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) 1)
          ⟨lt_of_le_of_lt h1.1 hu.1, lt_of_lt_of_le hu.2 h2.2⟩ φ),
      ← hF_sub h1.1 (by linarith) h2.2]; ring
  set S : Set ℝ := {x ∈ Set.Ioo (0 : ℝ) 1 |
    Tendsto (fun r ↦ ⨍ y in Metric.closedBall x r, φ₀ y ∂volume) (𝓝[>] 0) (𝓝 (φ₀ x))}
  have hS_ae : ∀ᵐ x ∂P, x ∈ S := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae (Besicovitch.ae_tendsto_average_closedBall volume
        hφ₀_int.locallyIntegrable)] with x hx ht
    exact ⟨hx, ht⟩
  have hS_nn : ∀ x ∈ S, 0 ≤ φ x := fun x ⟨hx, ht⟩ ↦ by
    dsimp only [φ₀] at ht; rw [Set.indicator_of_mem hx] at ht
    refine ge_of_tendsto ht ?_
    filter_upwards [Ioo_mem_nhdsGT (lt_min hx.1 (sub_pos.mpr hx.2))] with r hr
    have hr1 : r < x := (lt_min_iff.mp hr.2).1; have hr2 : r < 1 - x := (lt_min_iff.mp hr.2).2
    rw [havg_eq hr.1 ⟨by linarith, by linarith [hx.2, hr.1]⟩ ⟨by linarith [hx.1, hr.1],
      by linarith⟩,
      hF_sub (by linarith) (by linarith [hr.1]) (by linarith)]
    exact div_nonneg (hsub_nonneg (by linarith) (by linarith [hr.1]) (by linarith))
      (by linarith [hr.1])
  have hS_mono : MonotoneOn φ S := fun x hx y hy hxy ↦ by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · have htx := hx.2; dsimp only [φ₀] at htx; rw [Set.indicator_of_mem hx.1] at htx
      have hty := hy.2; dsimp only [φ₀] at hty; rw [Set.indicator_of_mem hy.1] at hty
      refine le_of_tendsto_of_tendsto htx hty ?_
      filter_upwards [Ioo_mem_nhdsGT
        (lt_min (lt_min hx.1.1 (sub_pos.mpr hy.1.2)) (by linarith : 0 < (y - x) / 2))] with r hr
      have hr1 : r < x := hr.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hr2 : r < 1 - y := hr.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hr3 : r < (y - x) / 2 := hr.2.trans_le (min_le_right _ _)
      have hxm : x - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hx.1.2, hr.1]⟩
      have hxp : x + r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1.1, hr.1], by linarith [hy.1.2]⟩
      have hym : y - r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1.1], by linarith [hy.1.2, hr.1]⟩
      have hyp : y + r ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hy.1.1, hr.1], by linarith⟩
      rw [havg_eq hr.1 hxm hxp, havg_eq hr.1 hym hyp]
      have s1 := hF_conv.slope_mono_adjacent hxm hym (y := x + r)
        (by linarith [hr.1]) (by linarith)
      have s2 := hF_conv.slope_mono_adjacent hxp hyp (y := y - r)
        (by linarith) (by linarith [hr.1])
      rw [show (x + r) - (x - r) = 2 * r by ring] at s1
      rw [show (y + r) - (y - r) = 2 * r by ring] at s2
      exact s1.trans s2
  set σ : ℝ → ℝ := fun t ↦ if t ∈ Set.Ico (0 : ℝ) 1 then sSup (φ '' (S ∩ Set.Iic t)) else 0
  have hbdd : ∀ t ∈ Set.Ico (0 : ℝ) 1, BddAbove (φ '' (S ∩ Set.Iic t)) := fun t ht ↦ by
    have hpos : 0 < P (S ∩ Set.Ioo t 1) := by
      have h1 : P (S ∩ Set.Ioo t 1) = P (Set.Ioo t 1) :=
        measure_congr (hS_ae.mono fun _ hx ↦ by simp [hx])
      rw [h1, hP_def, Measure.restrict_apply measurableSet_Ioo,
        Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo ht.1 le_rfl), Real.volume_Ioo]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht.2)
    obtain ⟨y, hyS, hyt⟩ := nonempty_of_measure_ne_zero hpos.ne'
    exact ⟨φ y, by rintro _ ⟨x, ⟨hxS, hxt⟩, rfl⟩; exact hS_mono hxS hyS (hxt.trans hyt.1.le)⟩
  have hφ_ae_σ : φ =ᵐ[P] σ := hS_ae.mono fun x hx ↦ by
    have hico : x ∈ Set.Ico (0 : ℝ) 1 := ⟨hx.1.1.le, hx.1.2⟩
    have hmem : φ x ∈ φ '' (S ∩ Set.Iic x) := ⟨x, ⟨hx, le_rfl⟩, rfl⟩
    simp only [σ, hico, ↓reduceIte]
    exact (le_antisymm (csSup_le ⟨φ x, hmem⟩
      (by rintro _ ⟨y, ⟨hyS, hyx⟩, rfl⟩; exact hS_mono hyS hx hyx))
      (le_csSup (hbdd x hico) hmem)).symm
  have hσ_nn : ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ σ t := fun t ht ↦ by
    simp only [σ, ht, ↓reduceIte]
    rcases (φ '' (S ∩ Set.Iic t)).eq_empty_or_nonempty with hemp | ⟨_, ⟨x, ⟨hxS, hxt⟩, rfl⟩⟩
    · rw [hemp, Real.sSup_empty]
    · exact (hS_nn x hxS).trans (le_csSup (hbdd t ht) ⟨x, ⟨hxS, hxt⟩, rfl⟩)
  have hσ_mono : MonotoneOn σ (Set.Ico (0 : ℝ) 1) := fun a ha b hb hab ↦ by
    simp only [σ, ha, hb, ↓reduceIte]
    rcases (φ '' (S ∩ Set.Iic a)).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Real.sSup_empty]; simpa only [σ, hb, ↓reduceIte] using hσ_nn b hb
    · exact csSup_le_csSup (hbdd b hb) hne
        (Set.image_mono (Set.inter_subset_inter_right S (Set.Iic_subset_Iic.mpr hab)))
  exact ⟨hint_one, hS_ae.mono hS_nn,
    ⟨σ, ⟨hσ_nn, hσ_mono, by rw [← integral_congr_ae hφ_ae_σ, hint_one]⟩, hφ_ae_σ⟩⟩

/-- **Kusuoka–Acerbi coherence characterization for spectral risk measures**. -/
theorem spectralRiskMeasure_kusuoka_coherent.{u} :
    (∀ {φ : ℝ → ℝ}, IntegrableOn φ (Set.Ioo (0 : ℝ) 1) →
      ((let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
        have : IsFiniteMeasure P := ⟨by simp⟩
        IsCoherentRiskMeasure (Lp.const ⊤ P (1 : ℝ))
          (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure φ (P.map (f : ℝ → ℝ)))) ↔
      ∃ σ : ℝ → ℝ, IsRiskSpectrum σ ∧ φ =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] σ)) ∧
    (∀ {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {φ : ℝ → ℝ}, IsRiskSpectrum φ →
      IsCoherentRiskMeasure (Lp.const ⊤ P (1 : ℝ))
        (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure φ (P.map (f : Ω → ℝ))) ∧
      (∀ f g : Lp ℝ ⊤ P, AreComonotonicPair P (f : Ω → ℝ) (g : Ω → ℝ) →
        spectralRiskMeasure φ (P.map ((f + g : Lp ℝ ⊤ P) : Ω → ℝ)) =
          spectralRiskMeasure φ (P.map (f : Ω → ℝ)) +
            spectralRiskMeasure φ (P.map (g : Ω → ℝ)))) ∧
    (∀ {n : ℕ} {t : Fin (n + 1) → ℝ}, t 0 = 0 → t (Fin.last n) = 1 → StrictMono t →
      ∀ {σ : Fin n → ℝ}, (∀ j, 0 ≤ σ j) → Monotone σ →
        ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ], Integrable id μ →
          spectralRiskMeasure (stepSpectrum t σ) μ =
            ∑ j : Fin n, kusuokaWeight t σ j * expectedShortfall μ (t j.castSucc)) := by
  refine ⟨fun {φ} hφ ↦ ⟨fun hcoh ↦ (spectralRiskMeasure_acerbi_converse hφ hcoh).2.2,
      fun ⟨σ, hσ, hae⟩ ↦ ?_⟩,
    fun hφ ↦ ⟨spectralRiskMeasure_isCoherentRiskMeasure hφ,
      fun _ _ hcom ↦ spectralRiskMeasure_comonotonic_additive hφ.integrableOn hcom⟩,
    fun {_ _} ht0 ht1 ht {_} hσ0 hσm μ _ hμ ↦
      (spectralRiskMeasure_stepSpectrum_eq_sum_expectedShortfall ht0 ht1 ht hσ0 hσm).2.2.2 μ hμ⟩
  dsimp only; set P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have : IsProbabilityMeasure P := ⟨by simp [P]⟩
  rw [show (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure φ (P.map (f : ℝ → ℝ))) =
      fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure σ (P.map (f : ℝ → ℝ)) by
    ext f; exact integral_congr_ae (hae.mono fun _ hu ↦ by dsimp only; rw [hu])]
  exact spectralRiskMeasure_isCoherentRiskMeasure (P := P) hσ

/-! ## Section 2: Concrete Non-Degenerate Positive & Negative Witnesses -/

/-- Exact `W₂` evaluation on `uniformMeasure 0 1` vs `uniformMeasure 1 3`. -/
theorem wassersteinTwo_uniformMeasure_zero_one_one_three :
    TauCeti.wassersteinEDist 2 (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 1 3) ^ (2 : ℝ) = ENNReal.ofReal (7 / 3) ∧
    TauCeti.wassersteinEDist 2 (TauCeti.Probability.uniformMeasure 0 1)
        (TauCeti.Probability.uniformMeasure 1 3) = ENNReal.ofReal (Real.sqrt (7 / 3)) := by
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have : IsProbabilityMeasure (TauCeti.Probability.uniformMeasure (1 : ℝ) 3) :=
    TauCeti.Probability.isProbabilityMeasure_uniformMeasure (by norm_num)
  have hq := (wassersteinLp_oneDim_eq_quantileLp (p := 2) (by norm_num)
    (TauCeti.Probability.uniformMeasure 0 1) (TauCeti.Probability.uniformMeasure 1 3)).1
  rw [show ENNReal.ofReal (2 : ℝ) = 2 by norm_num] at hq
  have hcont : Continuous (fun t : ℝ ↦ (1 + t) ^ (2 : ℕ)) := by fun_prop
  have hint_real : ∫ u in Set.Ioo (0 : ℝ) 1, (1 + u) ^ (2 : ℕ) = (7 : ℝ) / 3 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (1 + t) ^ (3 : ℕ) / 3) ((1 + x) ^ (2 : ℕ)) x := fun x _ ↦ by
      simpa [show (3 : ℝ) * (1 + x) ^ 2 * (0 + 1) / 3 = (1 + x) ^ 2 by ring] using
        (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).pow 3).div_const (3 : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]; norm_num
  have hsq : TauCeti.wassersteinEDist 2 (TauCeti.Probability.uniformMeasure 0 1)
      (TauCeti.Probability.uniformMeasure 1 3) ^ (2 : ℝ) = ENNReal.ofReal (7 / 3) := by
    rw [hq, lintegral_congr_ae ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        rw [TauCeti.Probability.quantile_uniformMeasure (by norm_num) hu,
          TauCeti.Probability.quantile_uniformMeasure (by norm_num) hu, Real.eNorm_eq_ofReal_abs,
          show (0 : ℝ) + (1 - 0) * u - (1 + (3 - 1) * u) = -(1 + u) by ring, abs_neg,
          abs_of_pos (by linarith [hu.1]), ENNReal.ofReal_rpow_of_nonneg (by linarith [hu.1])
            (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]),
      ← ofReal_integral_eq_lintegral_ofReal
        ((hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
        (Eventually.of_forall fun _ ↦ sq_nonneg _), hint_real]
  refine ⟨hsq, ?_⟩
  have h1 := congrArg (· ^ ((2 : ℝ)⁻¹)) hsq
  rw [← ENNReal.rpow_mul, mul_inv_cancel₀ (by norm_num), ENNReal.rpow_one] at h1
  rw [h1, Real.sqrt_eq_rpow, ENNReal.ofReal_rpow_of_nonneg (by norm_num) (by norm_num), one_div]

/-- Strict separation `-1 < 0 < 1` between antithetic, independent, and comonotonic couplings on
the symmetric two-point Rademacher distribution. -/
theorem rademacher_coupling_strict_separation :
    (∫ z, z.1 * z.2 ∂(antitheticCoupling TauCeti.Probability.rademacherMeasure
      TauCeti.Probability.rademacherMeasure) = -1) ∧
    (∫ z, z.1 * z.2 ∂(TauCeti.Probability.rademacherMeasure.prod
      TauCeti.Probability.rademacherMeasure) = 0) ∧
    (∫ z, z.1 * z.2 ∂(TauCeti.Probability.rademacherMeasure.quantileCoupling
      TauCeti.Probability.rademacherMeasure) = 1) ∧
    (∫ z, z.1 * z.2 ∂(antitheticCoupling TauCeti.Probability.rademacherMeasure
      TauCeti.Probability.rademacherMeasure) <
     ∫ z, z.1 * z.2 ∂(TauCeti.Probability.rademacherMeasure.prod
      TauCeti.Probability.rademacherMeasure)) ∧
    (∫ z, z.1 * z.2 ∂(TauCeti.Probability.rademacherMeasure.prod
      TauCeti.Probability.rademacherMeasure) <
     ∫ z, z.1 * z.2 ∂(TauCeti.Probability.rademacherMeasure.quantileCoupling
      TauCeti.Probability.rademacherMeasure)) := by
  set μ := TauCeti.Probability.rademacherMeasure
  have hmul : Measurable (fun z : ℝ × ℝ ↦ z.1 * z.2) := measurable_fst.mul measurable_snd
  have hanti : ∫ z, z.1 * z.2 ∂(antitheticCoupling μ μ) = -1 := by
    have hm : Measurable (fun u : ℝ ↦ (μ.quantile u, μ.quantile (1 - u))) :=
      μ.measurable_quantile.prodMk (μ.measurable_quantile.comp (measurable_const.sub measurable_id))
    have hnull : volume.restrict (Set.Ioo (0 : ℝ) 1) ({(1 / 2 : ℝ)} : Set ℝ) = 0 := by
      rw [Measure.restrict_apply (measurableSet_singleton _)]
      exact measure_mono_null inter_subset_left (measure_singleton _)
    rw [antitheticCoupling_def, integral_map hm.aemeasurable hmul.aestronglyMeasurable,
      integral_congr_ae (g := fun _ ↦ (-1 : ℝ)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with u hu hne
        have hne' : u ≠ 1 / 2 := hne
        rw [TauCeti.Probability.quantile_rademacherMeasure hu,
          TauCeti.Probability.quantile_rademacherMeasure ⟨by linarith [hu.2], by linarith [hu.1]⟩]
        split_ifs
        · exfalso; exact hne' (by linarith)
        · norm_num
        · norm_num
        · exfalso; exact hne' (by linarith)),
      setIntegral_const, Measure.real_def, Real.volume_Ioo]; norm_num
  have hindep : ∫ z, z.1 * z.2 ∂(μ.prod μ) = 0 := by
    rw [integral_prod_mul (fun x : ℝ ↦ x) (fun y : ℝ ↦ y),
      TauCeti.Probability.integral_id_rademacherMeasure]; ring
  have hcomo : ∫ z, z.1 * z.2 ∂(μ.quantileCoupling μ) = 1 := by
    rw [Measure.quantileCoupling_def,
      integral_map (μ.measurable_quantile.prodMk μ.measurable_quantile).aemeasurable
        hmul.aestronglyMeasurable,
      integral_congr_ae (g :=
        fun _ ↦ (1 : ℝ)) ((ae_restrict_mem measurableSet_Ioo).mono fun u hu ↦ by
        rw [TauCeti.Probability.quantile_rademacherMeasure hu]; split_ifs <;> norm_num),
      setIntegral_const, Measure.real_def, Real.volume_Ioo]; norm_num
  exact ⟨hanti, hindep, hcomo, by linarith, by linarith⟩

/- Positive coherent spectral risk witnesses: `cvarSpectrum (1 / 2)` and the linear Gini
spectrum `t ↦ 2 * t`. -/
example {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    IsRiskSpectrum (cvarSpectrum (1 / 2)) ∧
    IsCoherentRiskMeasure (Lp.const ⊤ P (1 : ℝ))
      (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure (cvarSpectrum (1 / 2)) (P.map (f : Ω → ℝ))) ∧
    IsRiskSpectrum (fun t : ℝ ↦ 2 * t) ∧
    IsCoherentRiskMeasure (Lp.const ⊤ P (1 : ℝ))
      (fun f : Lp ℝ ⊤ P ↦ spectralRiskMeasure (fun t : ℝ ↦ 2 * t) (P.map (f : Ω → ℝ))) := by
  have hcvar : IsRiskSpectrum (cvarSpectrum (1 / 2)) := isRiskSpectrum_cvarSpectrum (by norm_num)
  have hgini : IsRiskSpectrum (fun t : ℝ ↦ 2 * t) := by
    refine ⟨fun t ht ↦ by linarith [ht.1], fun _ _ _ _ hab ↦ by linarith, ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ (2 : ℕ))
        (fun x _ ↦ by simpa using hasDerivAt_pow 2 x)
        ((by fun_prop : Continuous (fun t : ℝ ↦ 2 * t)).intervalIntegrable _ _)]; norm_num
  exact ⟨hcvar, spectralRiskMeasure_isCoherentRiskMeasure hcvar,
    hgini, spectralRiskMeasure_isCoherentRiskMeasure hgini⟩

/-- Negative sharpness witness: `φ u = if u ≤ 1 / 2 then 2 else 0` is nonnegative and normalized
on `(0, 1)`, is not a risk spectrum, and strictly violates subadditivity. -/
theorem nonmonotone_spectrum_fails_subadditivity :
    let φ : ℝ → ℝ := fun u ↦ if u ≤ 1 / 2 then 2 else 0
    let P : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
    let X : ℝ → ℝ := (Set.Ioo (1 / 2 : ℝ) 1).indicator (fun _ ↦ (1 : ℝ))
    let Y : ℝ → ℝ := (Set.Ioo (0 : ℝ) (1 / 2)).indicator (fun _ ↦ (1 : ℝ))
    (∀ t ∈ Set.Ico (0 : ℝ) 1, 0 ≤ φ t) ∧
    (∫ t in Set.Ioo (0 : ℝ) 1, φ t = 1) ∧
    ¬ IsRiskSpectrum φ ∧
    spectralRiskMeasure φ (P.map X) + spectralRiskMeasure φ (P.map Y) <
      spectralRiskMeasure φ (P.map (X + Y)) := by
  intro φ P X Y
  have hnull : P ({(1 / 2 : ℝ)} : Set ℝ) = 0 := by
    rw [Measure.restrict_apply (measurableSet_singleton _)]
    exact measure_mono_null inter_subset_left (measure_singleton _)
  have hint1 : ∫ t in Set.Ioo (0 : ℝ) 1, φ t = 1 := by
    rw [integral_congr_ae (g := (Set.Ioo (0 : ℝ) (1 / 2)).indicator fun _ ↦ (2 : ℝ)) (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with t ht hne
        have hne' : t ≠ 1 / 2 := hne
        dsimp only [φ]; rw [Set.indicator_apply]; simp only [mem_Ioo]
        split_ifs with h1 h2 h2
        · rfl
        · exfalso; exact h2 ⟨ht.1, lt_of_le_of_ne h1 hne'⟩
        · exfalso; linarith [h2.2]
        · rfl),
      setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_right.mpr (Set.Ioo_subset_Ioo le_rfl (by norm_num)), setIntegral_const,
      Measure.real_def, Real.volume_Ioo]; norm_num
  have hXm : MonotoneOn X (Set.Ioo (0 : ℝ) 1) := fun _ _ _ hb hab ↦ by
    dsimp only [X]; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd ⟨lt_of_lt_of_le h1.1 hab, hb.2⟩ h2
    · exact zero_le_one
    · exact le_rfl
  have hρX : spectralRiskMeasure φ (P.map X) = 0 := by
    rw [spectralRiskMeasure_apply, integral_congr_ae (g := fun _ ↦ (0 : ℝ)) (by
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        Measure.quantile_map_volume_Ioo_ae hXm] with u _ hq
      rw [hq]; dsimp only [φ, X]
      by_cases h1 : u ≤ 1 / 2
      · rw [Set.indicator_of_notMem (fun h ↦ by linarith [h.1]), mul_zero]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1, zero_mul]), integral_zero]
  have hmap_YX : P.map Y = P.map X := by
    have : IsFiniteMeasure P := ⟨by simp [P]⟩
    refine map_indicator_eq_of_measure_eq measurableSet_Ioo measurableSet_Ioo ?_
    rw [Measure.restrict_apply measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo,
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo le_rfl (by norm_num)),
      Set.inter_eq_left.mpr (Set.Ioo_subset_Ioo (by norm_num) le_rfl),
      Real.volume_Ioo, Real.volume_Ioo]; norm_num
  have hρXY : spectralRiskMeasure φ (P.map (X + Y)) = 1 := by
    have hae_one : (X + Y) =ᵐ[P] fun _ : ℝ ↦ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, compl_mem_ae_iff.mpr hnull] with u hu hne
      have hne' : u ≠ 1 / 2 := hne
      change X u + Y u = 1; dsimp only [X, Y]
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · rw [Set.indicator_of_notMem (s := Set.Ioo (1 / 2 : ℝ) 1) (fun h ↦ by linarith [h.1]),
          Set.indicator_of_mem (s := Set.Ioo (0 : ℝ) (1 / 2)) ⟨hu.1, hlt⟩, zero_add]
      · rw [Set.indicator_of_mem (s := Set.Ioo (1 / 2 : ℝ) 1) ⟨hgt, hu.2⟩,
          Set.indicator_of_notMem (s := Set.Ioo (0 : ℝ) (1 / 2)) (fun h ↦ by linarith [h.2]),
          add_zero]
    rw [spectralRiskMeasure_apply, Measure.map_congr hae_one,
      integral_congr_ae (g := φ) ((Measure.quantile_map_volume_Ioo_ae
        (monotoneOn_const (c := (1 : ℝ)))).mono fun _ hu ↦ by rw [hu, mul_one]), hint1]
  refine ⟨fun t _ ↦ by dsimp [φ]; split_ifs <;> norm_num, hint1, fun h ↦ ?_,
    by rw [hmap_YX, hρX, hρXY]; norm_num⟩
  have hle := h.2.1 (by norm_num : (1 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1)
    (by norm_num : (3 / 4 : ℝ) ∈ Set.Ico (0 : ℝ) 1) (by norm_num)
  norm_num [φ] at hle

end PaperLib.Probability.Quantile
