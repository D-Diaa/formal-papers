module

public import PaperLib.Probability.PointProcess.ConfigurationShift
public import PaperLib.Probability.PointProcess.HawkesCluster.Excitation

import PaperLib.Probability.PointProcess.SpecificEntropy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Integral.Lebesgue.Dirac

/-!
# Hawkes–Oakes Immigrant-Cluster Poisson Model and Quantitative Gaussian Approximation

Constructs the Hawkes–Oakes immigrant-cluster Poisson random measure `hawkesOakesLaw μ φ` on
configurations `Measure (ℝ × (List ℕ → Measure ℝ≥0))` with intensity
`immigrantClusterIntensity μ φ`, defines the superposition point measure `hawkesOakesSuperposition`
and integrated intensity functional `hawkesOakesIntegratedIntensity`, establishes measurability,
nonnegativity, Campbell mean, and the pathwise superposition identity, and proves the quantitative
inhomogeneous and homogeneous subcritical `1`-Wasserstein Gaussian approximation bounds together
with an explicit exponential-kernel witness.

## Main declarations

- `ProbabilityTheory.immigrantClusterIntensity`, `ProbabilityTheory.immigrantClusterIntensity_def`,
  `ProbabilityTheory.immigrantClusterIntensity_apply`,
  `ProbabilityTheory.immigrantClusterIntensity_prod`
- `ProbabilityTheory.hawkesOakesLaw`, `ProbabilityTheory.hawkesOakesLaw_def`,
  `ProbabilityTheory.isPoissonRandomMeasure_hawkesOakesLaw`
- `ProbabilityTheory.hawkesOakesSuperposition`, `ProbabilityTheory.hawkesOakesSuperposition_def`,
  `ProbabilityTheory.hawkesOakesSuperposition_apply`,
  `ProbabilityTheory.measurable_hawkesOakesSuperposition`
- `ProbabilityTheory.hawkesOakesIntegratedIntensity`,
  `ProbabilityTheory.hawkesOakesIntegratedIntensity_def`,
  `ProbabilityTheory.hawkesOakesIntegratedIntensity_apply`,
  `ProbabilityTheory.hawkesOakesIntegratedIntensity_eq_zero_of_nonpos`,
  `ProbabilityTheory.measurable_hawkesOakesIntegratedIntensity`,
  `ProbabilityTheory.hawkesOakesIntegratedIntensity_nonneg`,
  `ProbabilityTheory.integrable_hawkesOakesIntegratedIntensity`,
  `ProbabilityTheory.integral_hawkesOakesIntegratedIntensity`,
  `ProbabilityTheory.hawkesOakesIntegratedIntensity_eq_setIntegral_superposition`
- `ProbabilityTheory.wassersteinEDist_hawkesOakes_le`
- `ProbabilityTheory.exists_wassersteinEDist_hawkesOakes_const_le_of_resolvent`,
  `ProbabilityTheory.exists_wassersteinEDist_hawkesOakes_const_le`
- `ProbabilityTheory.exists_wassersteinEDist_hawkesOakes_half_exp_le`
-/

public section
noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Real Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Immigrant-Cluster Intensity, Poisson Law, Superposition, and Integrated Intensity -/

section ImmigrantClusterModel

/-- Immigrant-cluster intensity measure
`((volume.restrict (Ioi 0)).withDensity (fun t ↦ ENNReal.ofReal (μ t))).prod (hawkesClusterLaw φ)`
on `ℝ × (List ℕ → Measure ℝ≥0)`. -/
def immigrantClusterIntensity (μ φ : ℝ → ℝ) : Measure (ℝ × (List ℕ → Measure ℝ≥0)) :=
  ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (μ t)).prod
    (hawkesClusterLaw φ)

/-- Definitional unfolding of `immigrantClusterIntensity`. -/
theorem immigrantClusterIntensity_def (μ φ : ℝ → ℝ) :
    immigrantClusterIntensity μ φ =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity fun t ↦ ENNReal.ofReal (μ t)).prod
        (hawkesClusterLaw φ) := (rfl)

/-- `immigrantClusterIntensity μ φ` is `σ`-finite for every `μ, φ : ℝ → ℝ`. -/
instance instSigmaFiniteImmigrantClusterIntensity (μ φ : ℝ → ℝ) :
    SigmaFinite (immigrantClusterIntensity μ φ) := by
  rw [immigrantClusterIntensity_def]; infer_instance

/-- Evaluation of `immigrantClusterIntensity μ φ` on a measurable set `s`. -/
@[simp, grind =] theorem immigrantClusterIntensity_apply {μ : ℝ → ℝ} (hμ : Measurable μ)
    (φ : ℝ → ℝ) {s : Set (ℝ × (List ℕ → Measure ℝ≥0))} (hs : MeasurableSet s) :
    immigrantClusterIntensity μ φ s =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (μ t) *
        hawkesClusterLaw φ (Prod.mk t ⁻¹' s) := by
  have hslice : Measurable fun t : ℝ ↦ hawkesClusterLaw φ (Prod.mk t ⁻¹' s) := by
    have heq : (fun t : ℝ ↦ hawkesClusterLaw φ (Prod.mk t ⁻¹' s)) =
        fun t ↦ ∫⁻ ω, s.indicator (fun _ : ℝ × (List ℕ → Measure ℝ≥0) ↦ (1 : ℝ≥0∞)) (t, ω)
          ∂hawkesClusterLaw φ := funext fun t ↦ by
      rw [← lintegral_indicator_one (hs.preimage measurable_prodMk_left)]
      exact lintegral_congr fun ω ↦ by by_cases h : (t, ω) ∈ s <;> simp [h]
    rw [heq]; exact (measurable_const.indicator hs).lintegral_prod_right'
  rw [immigrantClusterIntensity_def, Measure.prod_apply hs,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hslice]
  rfl

/-- Product rectangle formula for `immigrantClusterIntensity μ φ`. -/
theorem immigrantClusterIntensity_prod (μ φ : ℝ → ℝ) (s : Set ℝ)
    (t : Set (List ℕ → Measure ℝ≥0)) :
    immigrantClusterIntensity μ φ (s ×ˢ t) =
      ((volume.restrict (Ioi (0 : ℝ))).withDensity (fun x ↦ ENNReal.ofReal (μ x)) s) *
        hawkesClusterLaw φ t := by
  rw [immigrantClusterIntensity_def, Measure.prod_prod]

/-- Canonical Hawkes–Oakes immigrant-cluster Poisson law on configurations
`Measure (ℝ × (List ℕ → Measure ℝ≥0))`. -/
def hawkesOakesLaw (μ φ : ℝ → ℝ) : Measure (Measure (ℝ × (List ℕ → Measure ℝ≥0))) :=
  (immigrantClusterIntensity μ φ).poissonLaw

/-- Definitional unfolding of `hawkesOakesLaw`. -/
theorem hawkesOakesLaw_def (μ φ : ℝ → ℝ) :
    hawkesOakesLaw μ φ = (immigrantClusterIntensity μ φ).poissonLaw := (rfl)

/-- `hawkesOakesLaw μ φ` is a probability measure for every `μ, φ : ℝ → ℝ`. -/
instance instIsProbabilityMeasureHawkesOakesLaw (μ φ : ℝ → ℝ) :
    IsProbabilityMeasure (hawkesOakesLaw μ φ) := by
  rw [hawkesOakesLaw_def]; infer_instance

/-- The identity map on configuration space under `hawkesOakesLaw μ φ` is a Poisson random measure
with intensity `immigrantClusterIntensity μ φ`. -/
theorem isPoissonRandomMeasure_hawkesOakesLaw (μ φ : ℝ → ℝ) :
    IsPoissonRandomMeasure (hawkesOakesLaw μ φ) id (immigrantClusterIntensity μ φ) := by
  rw [hawkesOakesLaw_def]
  exact isPoissonRandomMeasure_poissonLaw (immigrantClusterIntensity μ φ)

/-- Hawkes–Oakes superposition point measure on `ℝ` generated by an immigrant-cluster configuration
`ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))`:
`M_HO(ξ)(B) = ∫⁻ p in Ioi 0 ×ˢ univ, clusterMeasure p.2 ((· + p.1) ⁻¹' B) ∂ξ`. -/
def hawkesOakesSuperposition (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) : Measure ℝ :=
  (ξ.restrict (Ioi (0 : ℝ) ×ˢ univ)).bind fun p ↦ (clusterMeasure p.2).map (· + p.1)

/-- Definitional unfolding of `hawkesOakesSuperposition`. -/
theorem hawkesOakesSuperposition_def (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) :
    hawkesOakesSuperposition ξ =
      (ξ.restrict (Ioi (0 : ℝ) ×ˢ univ)).bind fun p ↦ (clusterMeasure p.2).map (· + p.1) := (rfl)

private lemma lintegral_clusterMeasure_eq_tsum {g : ℝ → ℝ≥0∞} (hg : Measurable g)
    (ω : List ℕ → Measure ℝ≥0) :
    ∫⁻ r, g r ∂clusterMeasure ω =
      ∑' u : List ℕ, if clusterBirthTime ω u ≠ ∞ then g (clusterBirthTime ω u).toReal else 0 := by
  rw [clusterMeasure_def, lintegral_sum_measure]
  refine tsum_congr fun u ↦ ?_
  by_cases hu : clusterBirthTime ω u ≠ ∞
  · simp [hu, lintegral_dirac' _ hg]
  · simp [hu]

private lemma measurable_lintegral_clusterMeasure {α : Type*} [MeasurableSpace α]
    {K : α × ℝ → ℝ≥0∞} (hK : Measurable K) {f : α → List ℕ → Measure ℝ≥0} (hf : Measurable f) :
    Measurable fun a : α ↦ ∫⁻ r, K (a, r) ∂clusterMeasure (f a) := by
  have heq : (fun a : α ↦ ∫⁻ r, K (a, r) ∂clusterMeasure (f a)) =
      fun a ↦ ∑' u : List ℕ, if clusterBirthTime (f a) u ≠ ∞ then
        K (a, (clusterBirthTime (f a) u).toReal) else 0 :=
    funext fun a ↦ lintegral_clusterMeasure_eq_tsum
      (hK.comp (measurable_const.prodMk measurable_id)) (f a)
  rw [heq]
  refine Measurable.tsum fun u ↦ Measurable.ite ?_ ?_ measurable_const
  · exact (measurableSet_singleton ∞).compl.preimage ((measurable_clusterBirthTime u).comp hf)
  · exact hK.comp (measurable_id.prodMk
      (ENNReal.measurable_toReal.comp ((measurable_clusterBirthTime u).comp hf)))

private lemma measurable_shift_clusterMeasure :
    Measurable fun p : ℝ × (List ℕ → Measure ℝ≥0) ↦ (clusterMeasure p.2).map (· + p.1) := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have hrew : (fun p : ℝ × (List ℕ → Measure ℝ≥0) ↦ ((clusterMeasure p.2).map (· + p.1)) s) =
      fun p ↦ ∫⁻ r, (s.indicator (1 : ℝ → ℝ≥0∞)) (r + p.1) ∂clusterMeasure p.2 := funext fun p ↦ by
    rw [Measure.map_apply (measurable_add_const p.1) hs,
      ← lintegral_indicator_one (hs.preimage (measurable_add_const p.1))]
    exact lintegral_congr fun r ↦ by by_cases hr : r + p.1 ∈ s <;> simp [hr]
  rw [hrew]
  exact measurable_lintegral_clusterMeasure
    ((measurable_const.indicator hs).comp (measurable_snd.add (measurable_fst.comp measurable_fst)))
    measurable_snd

/-- Evaluation of `hawkesOakesSuperposition ξ` on any measurable set `s ⊆ ℝ`. -/
@[simp, grind =] theorem hawkesOakesSuperposition_apply
    (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) {s : Set ℝ} (hs : MeasurableSet s) :
    hawkesOakesSuperposition ξ s =
      ∫⁻ p in Ioi (0 : ℝ) ×ˢ univ, clusterMeasure p.2 ((· + p.1) ⁻¹' s) ∂ξ := by
  rw [hawkesOakesSuperposition_def,
    Measure.bind_apply hs measurable_shift_clusterMeasure.aemeasurable]
  exact lintegral_congr fun p ↦ Measure.map_apply (measurable_add_const p.1) hs

/-- Giry measurability of `ξ ↦ hawkesOakesSuperposition ξ`. -/
@[fun_prop] theorem measurable_hawkesOakesSuperposition :
    Measurable hawkesOakesSuperposition := by
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  simp_rw [hawkesOakesSuperposition_apply _ hs]
  have hf : Measurable fun p : ℝ × (List ℕ → Measure ℝ≥0) ↦
      clusterMeasure p.2 ((· + p.1) ⁻¹' s) := by
    have heq : (fun p : ℝ × (List ℕ → Measure ℝ≥0) ↦ clusterMeasure p.2 ((· + p.1) ⁻¹' s)) =
        fun p ↦ ((clusterMeasure p.2).map (· + p.1)) s := funext fun p ↦
      (Measure.map_apply (measurable_add_const p.1) hs).symm
    rw [heq]
    exact (Measure.measurable_coe hs).comp measurable_shift_clusterMeasure
  exact (Measure.measurable_lintegral hf).comp
    (Measure.measurable_restrict (measurableSet_Ioi.prod .univ))

/-- Hawkes–Oakes integrated intensity functional over `(0, T]` on an immigrant-cluster
configuration `ξ`. -/
def hawkesOakesIntegratedIntensity (μ φ : ℝ → ℝ) (T : ℝ)
    (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) : ℝ :=
  (∫ s in Ioc 0 T, μ s) +
    ∫ p in Ioc 0 T ×ˢ univ, clusterExcitation φ (T - p.1) p.2 ∂ξ

/-- Definitional unfolding of `hawkesOakesIntegratedIntensity`. -/
theorem hawkesOakesIntegratedIntensity_def (μ φ : ℝ → ℝ) (T : ℝ)
    (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) :
    hawkesOakesIntegratedIntensity μ φ T ξ =
      (∫ s in Ioc 0 T, μ s) +
        ∫ p in Ioc 0 T ×ˢ univ, clusterExcitation φ (T - p.1) p.2 ∂ξ := (rfl)

/-- Pointwise evaluation of `hawkesOakesIntegratedIntensity`. -/
@[simp, grind =] theorem hawkesOakesIntegratedIntensity_apply (μ φ : ℝ → ℝ) (T : ℝ)
    (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) :
    hawkesOakesIntegratedIntensity μ φ T ξ =
      (∫ s in Ioc 0 T, μ s) +
        ∫ p in Ioc 0 T ×ˢ univ, clusterExcitation φ (T - p.1) p.2 ∂ξ := (rfl)

/-- `hawkesOakesIntegratedIntensity μ φ T ξ` vanishes for `T ≤ 0`. -/
theorem hawkesOakesIntegratedIntensity_eq_zero_of_nonpos (μ φ : ℝ → ℝ) {T : ℝ} (hT : T ≤ 0)
    (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) :
    hawkesOakesIntegratedIntensity μ φ T ξ = 0 := by
  rw [hawkesOakesIntegratedIntensity_apply, Set.Ioc_eq_empty (not_lt.mpr hT), Set.empty_prod]
  simp

/-- Nonnegativity of `hawkesOakesIntegratedIntensity μ φ T ξ` when `μ ≥ 0` and `φ ≥ 0` on
`[0, ∞)`. -/
theorem hawkesOakesIntegratedIntensity_nonneg {μ φ : ℝ → ℝ}
    (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (T : ℝ)
    (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) :
    0 ≤ hawkesOakesIntegratedIntensity μ φ T ξ :=
  add_nonneg
    (setIntegral_nonneg measurableSet_Ioc fun s hs ↦ hμ₀ s hs.1.le)
    (integral_nonneg fun p ↦ clusterExcitation_nonneg hφ₀ (T - p.1) p.2)

private lemma measurable_integral_nonneg_of_measurable {X : Type*} [MeasurableSpace X]
    {f : X → ℝ} (hf : Measurable f) (hf₀ : ∀ x, 0 ≤ f x) :
    Measurable fun ν : Measure X ↦ ∫ x, f x ∂ν := by
  have heq : (fun ν : Measure X ↦ ∫ x, f x ∂ν) =
      fun ν ↦ (∫⁻ x, ENNReal.ofReal (f x) ∂ν).toReal := funext fun ν ↦ by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hf₀) hf.aestronglyMeasurable]
  rw [heq]
  exact ENNReal.measurable_toReal.comp
    (Measure.measurable_lintegral (ENNReal.measurable_ofReal.comp hf))

/-- Giry measurability of `ξ ↦ hawkesOakesIntegratedIntensity μ φ T ξ`. -/
@[fun_prop] theorem measurable_hawkesOakesIntegratedIntensity (μ : ℝ → ℝ) {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (T : ℝ) :
    Measurable (hawkesOakesIntegratedIntensity μ φ T) := by
  have hf : Measurable fun p : ℝ × (List ℕ → Measure ℝ≥0) ↦ clusterExcitation φ (T - p.1) p.2 :=
    (measurable_clusterExcitation_uncurry hφ hφ₀).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have h2 : Measurable fun ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦
      ∫ p in Ioc 0 T ×ˢ univ, clusterExcitation φ (T - p.1) p.2 ∂ξ :=
    (measurable_integral_nonneg_of_measurable hf fun p ↦ clusterExcitation_nonneg hφ₀ _ _).comp
      (Measure.measurable_restrict (measurableSet_Ioc.prod .univ))
  exact measurable_const.add h2

/-- Evaluation of a `lintegral` against `immigrantClusterIntensity μ φ` by Tonelli's theorem. -/
private lemma lintegral_immigrantClusterIntensity {μ φ : ℝ → ℝ} (hμ : Measurable μ)
    {g : ℝ × (List ℕ → Measure ℝ≥0) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ p, g p ∂immigrantClusterIntensity μ φ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (μ t) * ∫⁻ ω, g (t, ω) ∂hawkesClusterLaw φ := by
  rw [immigrantClusterIntensity_def, lintegral_prod g hg.aemeasurable,
    lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hg.lintegral_prod_right']
  rfl

/-- Evaluation of a Bochner integral against `immigrantClusterIntensity μ φ` when the integrand is
supported on `Ioc 0 T ×ˢ univ`, nonnegative, and its `hawkesClusterLaw`-mean is uniformly bounded
on `Ioc 0 T`. -/
theorem integrable_and_integral_immigrantClusterIntensity_Ioc {μ φ : ℝ → ℝ}
    (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t) {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T))
    {f : ℝ × (List ℕ → Measure ℝ≥0) → ℝ} (hf : Measurable f) (hf₀ : ∀ p, 0 ≤ f p) (C : ℝ)
    (hf_int : ∀ t ∈ Ioc 0 T, Integrable (fun ω ↦ f (t, ω)) (hawkesClusterLaw φ))
    (hf_bd : ∀ t ∈ Ioc 0 T, ∫ ω, f (t, ω) ∂hawkesClusterLaw φ ≤ C) :
    Integrable ((Ioc 0 T ×ˢ univ).indicator f) (immigrantClusterIntensity μ φ) ∧
      ∫ p, (Ioc 0 T ×ˢ univ).indicator f p ∂immigrantClusterIntensity μ φ =
        ∫ t in Ioc 0 T, μ t * ∫ ω, f (t, ω) ∂hawkesClusterLaw φ := by
  let g : ℝ × (List ℕ → Measure ℝ≥0) → ℝ := (Ioc 0 T ×ˢ univ).indicator f
  have hg : Measurable g := hf.indicator (measurableSet_Ioc.prod .univ)
  have hg₀ : ∀ p, 0 ≤ g p := fun p ↦ Set.indicator_nonneg (fun _ _ ↦ hf₀ _) p
  let m : ℝ → ℝ := fun t ↦ ∫ ω, f (t, ω) ∂hawkesClusterLaw φ
  have hm_m : Measurable m := hf.stronglyMeasurable.integral_prod_right'.measurable
  have hm_nn : ∀ t, 0 ≤ m t := fun t ↦ integral_nonneg fun ω ↦ hf₀ (t, ω)
  have hm_int : IntegrableOn (fun t ↦ μ t * m t) (Ioc 0 T) := by
    refine (hμi.mul_const C).mono' (hμ.mul hm_m).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_of_nonneg (mul_nonneg (hμ₀ t ht.1.le) (hm_nn t))]
    exact mul_le_mul_of_nonneg_left (hf_bd t ht) (hμ₀ t ht.1.le)
  have hlin : ∫⁻ p, ENNReal.ofReal (g p) ∂immigrantClusterIntensity μ φ =
      ENNReal.ofReal (∫ t in Ioc 0 T, μ t * m t) := by
    rw [lintegral_immigrantClusterIntensity hμ (g := fun p ↦ ENNReal.ofReal (g p)) (by fun_prop),
      ofReal_integral_eq_lintegral_ofReal hm_int
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          mul_nonneg (hμ₀ t ht.1.le) (hm_nn t)),
      ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t ∈ Ioc 0 T
    · have ht_pos : t ∈ Ioi (0 : ℝ) := ht.1
      rw [Set.indicator_of_mem ht_pos, Set.indicator_of_mem ht, ENNReal.ofReal_mul (hμ₀ t ht.1.le)]
      congr 1
      have hinner : (fun ω ↦ ENNReal.ofReal (g (t, ω))) = fun ω ↦ ENNReal.ofReal (f (t, ω)) :=
        funext fun ω ↦ by simp [g, Set.indicator_of_mem (Set.mk_mem_prod ht (mem_univ ω))]
      rw [hinner, ← ofReal_integral_eq_lintegral_ofReal (hf_int t ht)
        (Eventually.of_forall fun ω ↦ hf₀ (t, ω))]
    · by_cases ht_pos : t ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem ht_pos, Set.indicator_of_notMem ht]
        have hzero : ∀ ω, ENNReal.ofReal (g (t, ω)) = 0 := fun ω ↦ by
          have hnot : (t, ω) ∉ Ioc 0 T ×ˢ (univ : Set _) := fun h ↦ ht h.1
          simp [g, Set.indicator_of_notMem hnot]
        simp [hzero]
      · rw [Set.indicator_of_notMem ht_pos, Set.indicator_of_notMem ht]
  have hfin : HasFiniteIntegral g (immigrantClusterIntensity μ φ) := by
    rw [HasFiniteIntegral]
    have heq : (fun p ↦ ‖g p‖ₑ) = fun p ↦ ENNReal.ofReal (g p) := funext fun p ↦
      Real.eNorm_eq_ofReal (hg₀ p)
    rw [heq, hlin]
    exact ENNReal.ofReal_lt_top
  refine ⟨⟨hg.aestronglyMeasurable, hfin⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hg₀) hg.aestronglyMeasurable,
    hlin, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun t ht ↦
      mul_nonneg (hμ₀ t ht.1.le) (hm_nn t))]

private lemma integrable_and_integral_clusterExcitation_immigrant {μ φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t)
    {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T)) :
    let g : ℝ × (List ℕ → Measure ℝ≥0) → ℝ :=
      (Ioc 0 T ×ˢ univ).indicator fun p ↦ clusterExcitation φ (T - p.1) p.2
    Integrable g (immigrantClusterIntensity μ φ) ∧
      ∫ p, g p ∂immigrantClusterIntensity μ φ =
        ∫ t in Ioc 0 T, μ t * ∫ y in Ioc 0 (T - t), halfLineResolvent φ y := by
  intro g
  set m : ℝ := ∫ t in Ici 0, φ t
  let f : ℝ × (List ℕ → Measure ℝ≥0) → ℝ := fun p ↦ clusterExcitation φ (T - p.1) p.2
  have hf_m : Measurable f :=
    (measurable_clusterExcitation_uncurry hφ hφ₀).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hbase := integrable_and_integral_immigrantClusterIntensity_Ioc (φ := φ) (f := f) hμ hμ₀ hμi
    hf_m (fun p ↦ clusterExcitation_nonneg hφ₀ _ _) (m / (1 - m))
    (fun t _ ↦ (memLp_clusterExcitation_three hφ hφ₀ hφi hm (T - t)).integrable (by norm_num))
    (fun t ht ↦ by
      dsimp only [f]
      rw [integral_clusterExcitation hφ hφ₀ hφi hm (sub_nonneg.mpr ht.2)]
      calc ∫ y in Ioc 0 (T - t), halfLineResolvent φ y
          ≤ ∫ y in Ici 0, halfLineResolvent φ y :=
            setIntegral_mono_set (integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hm)
              (Eventually.of_forall fun y ↦ halfLineResolvent_nonneg φ y)
              (Eventually.of_forall fun _ hy ↦ hy.1.le)
        _ = m / (1 - m) := setIntegral_Ici_halfLineResolvent hφ hφ₀ hφi hm)
  refine ⟨hbase.1, hbase.2.trans ?_⟩
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
  dsimp only [f]
  rw [integral_clusterExcitation hφ hφ₀ hφi hm (sub_nonneg.mpr ht.2)]

/-- Under `hawkesOakesLaw μ φ`, the integrated intensity functional
`hawkesOakesIntegratedIntensity μ φ T` is integrable in the subcritical regime `m < 1`. -/
theorem integrable_hawkesOakesIntegratedIntensity {μ φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t)
    {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T)) :
    Integrable (hawkesOakesIntegratedIntensity μ φ T) (hawkesOakesLaw μ φ) := by
  let g : ℝ × (List ℕ → Measure ℝ≥0) → ℝ :=
    (Ioc 0 T ×ˢ univ).indicator fun p ↦ clusterExcitation φ (T - p.1) p.2
  have hg_m : Measurable g :=
    ((measurable_clusterExcitation_uncurry hφ hφ₀).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)).indicator
      (measurableSet_Ioc.prod .univ)
  have hbase := integrable_and_integral_clusterExcitation_immigrant hφ hφ₀ hφi hm hμ hμ₀ hμi
  have hshot : Integrable (fun ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦ ∫ p, g p ∂ξ)
      (hawkesOakesLaw μ φ) :=
    (isPoissonRandomMeasure_hawkesOakesLaw μ φ).integrable_integral hg_m hbase.1
  have hrew : hawkesOakesIntegratedIntensity μ φ T =
      fun ξ ↦ (∫ s in Ioc 0 T, μ s) + ∫ p, g p ∂ξ := funext fun ξ ↦ by
    rw [hawkesOakesIntegratedIntensity_apply, ← integral_indicator (measurableSet_Ioc.prod .univ)]
  rw [hrew]
  exact (integrable_const _).add hshot

/-- Exact expectation of `hawkesOakesIntegratedIntensity μ φ T` under `hawkesOakesLaw μ φ`:
`E[I_{μ, φ}(T)] = (∫ s in Ioc 0 T, μ s) + ∫ t in Ioc 0 T, μ t * ∫ y in Ioc 0 (T - t), ψ y`. -/
theorem integral_hawkesOakesIntegratedIntensity {μ φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t)
    {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T)) :
    ∫ ξ, hawkesOakesIntegratedIntensity μ φ T ξ ∂hawkesOakesLaw μ φ =
      (∫ s in Ioc 0 T, μ s) +
        ∫ t in Ioc 0 T, μ t * ∫ y in Ioc 0 (T - t), halfLineResolvent φ y := by
  let g : ℝ × (List ℕ → Measure ℝ≥0) → ℝ :=
    (Ioc 0 T ×ˢ univ).indicator fun p ↦ clusterExcitation φ (T - p.1) p.2
  have hg_m : Measurable g :=
    ((measurable_clusterExcitation_uncurry hφ hφ₀).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)).indicator
      (measurableSet_Ioc.prod .univ)
  have hbase := integrable_and_integral_clusterExcitation_immigrant hφ hφ₀ hφi hm hμ hμ₀ hμi
  have hshot : Integrable (fun ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦ ∫ p, g p ∂ξ)
      (hawkesOakesLaw μ φ) :=
    (isPoissonRandomMeasure_hawkesOakesLaw μ φ).integrable_integral hg_m hbase.1
  have hrew : hawkesOakesIntegratedIntensity μ φ T =
      fun ξ ↦ (∫ s in Ioc 0 T, μ s) + ∫ p, g p ∂ξ := funext fun ξ ↦ by
    rw [hawkesOakesIntegratedIntensity_apply, ← integral_indicator (measurableSet_Ioc.prod .univ)]
  have hcamp := (isPoissonRandomMeasure_hawkesOakesLaw μ φ).integral_integral_eq hg_m hbase.1
  dsimp only [id_eq] at hcamp
  rw [hrew, integral_add (integrable_const _) hshot, integral_const,
    probReal_univ, one_smul, hcamp, hbase.2]

private lemma measurable_setIntegral_Ioc_right {ψ₀ : ℝ → ℝ} (hψ₀ : Measurable ψ₀) :
    Measurable fun a : ℝ ↦ ∫ y in Ioc 0 a, ψ₀ y := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | 0 < q.2 ∧ q.2 ≤ q.1}
  have hS : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst)
  have heq : (fun a : ℝ ↦ ∫ y in Ioc 0 a, ψ₀ y) =
      fun a ↦ ∫ y, S.indicator (fun q ↦ ψ₀ q.2) (a, y) := funext fun a ↦ by
    rw [← integral_indicator measurableSet_Ioc]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      by_cases hy : 0 < y ∧ y ≤ a <;> simp [S, Set.indicator, hy])
  rw [heq]
  exact ((hψ₀.comp measurable_snd).indicator
    hS).stronglyMeasurable.integral_prod_right'.measurable

private lemma lintegral_superposition_kernel_eq {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0)) {T : ℝ}
    {p : ℝ × (List ℕ → Measure ℝ≥0)} (hp1 : p.1 ∈ Ioc 0 T) (hfin_p : clusterSizeENN p.2 < ∞) :
    ∫⁻ s in Ioc 0 T,
        (∫⁻ r, (Ioo (0 : ℝ) s).indicator (fun u ↦ ENNReal.ofReal (φ (s - u))) (r + p.1)
          ∂clusterMeasure p.2) ∂volume =
      ENNReal.ofReal (clusterExcitation φ (T - p.1) p.2) := by
  let Φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hΦ : Measurable Φ := ENNReal.measurable_ofReal.comp hφ
  have hfin_cm : IsFiniteMeasure (clusterMeasure p.2) := ⟨by rwa [← clusterSizeENN_def]⟩
  have hm_pair : Measurable (Function.uncurry fun (s r : ℝ) ↦
      (Ioo (0 : ℝ) s).indicator (fun u ↦ Φ (s - u)) (r + p.1)) := by
    have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.2 + p.1 ∧ q.2 + p.1 < q.1} :=
      (measurableSet_lt measurable_const (measurable_snd.add measurable_const)).inter
        (measurableSet_lt (measurable_snd.add measurable_const) measurable_fst)
    have heq : (Function.uncurry fun (s r : ℝ) ↦
        (Ioo (0 : ℝ) s).indicator (fun u ↦ Φ (s - u)) (r + p.1)) =
          {q : ℝ × ℝ | 0 < q.2 + p.1 ∧ q.2 + p.1 < q.1}.indicator
            fun q ↦ Φ (q.1 - (q.2 + p.1)) := funext fun q ↦ by
      by_cases hq : 0 < q.2 + p.1 ∧ q.2 + p.1 < q.1 <;>
        simp [Function.uncurry, Set.indicator, hq]
    rw [heq]
    exact (hΦ.comp (measurable_fst.sub (measurable_snd.add measurable_const))).indicator hS
  rw [lintegral_lintegral_swap (μ := volume.restrict (Ioc 0 T)) (ν := clusterMeasure p.2)
    hm_pair.aemeasurable]
  have hae0 : ∀ᵐ r ∂clusterMeasure p.2, 0 ≤ r := by
    rw [ae_iff]; rw [show {r : ℝ | ¬ 0 ≤ r} = Iio 0 by ext r; simp, clusterMeasure_Iio_zero]
  have heq_p :
      ∫⁻ r, (∫⁻ s in Ioc 0 T,
          (Ioo (0 : ℝ) s).indicator (fun u ↦ Φ (s - u)) (r + p.1) ∂volume)
          ∂clusterMeasure p.2 =
        ∫⁻ r in Ico 0 (T - p.1), ENNReal.ofReal (∫ y in Ioc 0 (T - p.1 - r), φ y ∂volume)
          ∂clusterMeasure p.2 := by
    rw [← lintegral_indicator measurableSet_Ico]
    refine lintegral_congr_ae (hae0.mono fun r hr ↦ ?_)
    dsimp only
    by_cases hrt : r < T - p.1
    · rw [Set.indicator_of_mem (mem_Ico.mpr ⟨hr, hrt⟩),
        ofReal_integral_eq_lintegral_ofReal (hφi.mono_set fun _ (hy : _ ∈ Ioc _ _) ↦ hy.1.le)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ hφ₀ y hy.1.le),
        ← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
        ← lintegral_add_right_eq_self _ (r + p.1)]
      refine lintegral_congr fun y ↦ ?_
      by_cases hy : y ∈ Ioc 0 (T - p.1 - r)
      · have hs_mem : y + (r + p.1) ∈ Ioc 0 T := ⟨by linarith [hy.1, hp1.1], by linarith [hy.2]⟩
        have hrp : r + p.1 ∈ Ioo 0 (y + (r + p.1)) := ⟨by linarith [hp1.1], by linarith [hy.1]⟩
        simp only [Set.indicator_of_mem hs_mem, Set.indicator_of_mem hrp,
          Set.indicator_of_mem hy, Φ]
        congr 2; ring
      · by_cases hs_mem : y + (r + p.1) ∈ Ioc 0 T
        · have hnot : r + p.1 ∉ Ioo 0 (y + (r + p.1)) := fun h ↦
            hy ⟨by linarith [h.2], by linarith [hs_mem.2]⟩
          simp [Set.indicator_of_mem hs_mem, Set.indicator_of_notMem hnot,
            Set.indicator_of_notMem hy]
        · simp [Set.indicator_of_notMem hs_mem, Set.indicator_of_notMem hy]
    · rw [Set.indicator_of_notMem (fun (h : r ∈ Ico 0 (T - p.1)) ↦ hrt h.2)]
      refine setLIntegral_eq_zero measurableSet_Ioc fun s hs ↦ ?_
      have hnot : r + p.1 ∉ Ioo (0 : ℝ) s := fun h ↦ hrt (by linarith [h.2, hs.2])
      simp [Set.indicator_of_notMem hnot]
  rw [heq_p]
  have hce_lt : ∫⁻ r in Ico 0 (T - p.1), ENNReal.ofReal (∫ y in Ioc 0 (T - p.1 - r), φ y)
      ∂clusterMeasure p.2 < ∞ := by
    have hle_m (r : ℝ) : ∫ y in Ioc 0 (T - p.1 - r), φ y ≤ ∫ t in Ici 0, φ t :=
      setIntegral_mono_set hφi (ae_restrict_of_forall_mem measurableSet_Ici hφ₀)
        (Eventually.of_forall fun _ hy ↦ hy.1.le)
    calc ∫⁻ r in Ico 0 (T - p.1), ENNReal.ofReal (∫ y in Ioc 0 (T - p.1 - r), φ y)
          ∂clusterMeasure p.2
        ≤ ∫⁻ _ in Ico 0 (T - p.1), ENNReal.ofReal (∫ t in Ici 0, φ t) ∂clusterMeasure p.2 :=
          lintegral_mono fun r ↦ ENNReal.ofReal_le_ofReal (hle_m r)
      _ = ENNReal.ofReal (∫ t in Ici 0, φ t) * clusterMeasure p.2 (Ico 0 (T - p.1)) := by simp
      _ ≤ ENNReal.ofReal (∫ t in Ici 0, φ t) * clusterSizeENN p.2 := by
          rw [clusterSizeENN_def]; exact mul_le_mul_right (measure_mono (subset_univ _)) _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin_p
  have hsub_m : Measurable fun r : ℝ ↦ ∫ y in Ioc 0 (T - p.1 - r), φ y :=
    (measurable_setIntegral_Ioc_right hφ).comp (measurable_const.sub measurable_id)
  have hce_toReal :
      clusterExcitation φ (T - p.1) p.2 =
        (∫⁻ r in Ico 0 (T - p.1), ENNReal.ofReal (∫ y in Ioc 0 (T - p.1 - r), φ y)
          ∂clusterMeasure p.2).toReal := by
    rw [clusterExcitation_apply]
    exact integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun r ↦
        setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hφ₀ y hy.1.le)
      hsub_m.aestronglyMeasurable
  rw [hce_toReal, ENNReal.ofReal_toReal hce_lt.ne]

/-- Pathwise superposition identity: whenever `μ ∈ L¹((0, T])`, `φ ≥ 0` is integrable on `[0, ∞)`,
and `ξ` has finite total offspring count on `(0, T] × Ω_U`,
`hawkesOakesIntegratedIntensity μ φ T ξ` equals
`∫ s in Ioc 0 T, (μ s + ∫ r in Ioo 0 s, φ (s - r) ∂hawkesOakesSuperposition ξ)`. -/
theorem hawkesOakesIntegratedIntensity_eq_setIntegral_superposition {μ φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T))
    {ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))}
    (hξ_fin : ∫⁻ p in Ioc 0 T ×ˢ univ, clusterSizeENN p.2 ∂ξ < ∞) :
    hawkesOakesIntegratedIntensity μ φ T ξ =
      ∫ s in Ioc 0 T, (μ s + ∫ r in Ioo 0 s, φ (s - r) ∂hawkesOakesSuperposition ξ) := by
  let M : Measure ℝ := hawkesOakesSuperposition ξ
  let Φ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (φ x)
  have hΦ : Measurable Φ := ENNReal.measurable_ofReal.comp hφ
  have hK_m : Measurable fun q : ℝ × ℝ ↦
      (Ioo (0 : ℝ) q.1).indicator (fun r ↦ Φ (q.1 - r)) q.2 := by
    have hS : MeasurableSet {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1} :=
      (measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt measurable_snd measurable_fst)
    have heq : (fun q : ℝ × ℝ ↦ (Ioo (0 : ℝ) q.1).indicator (fun r ↦ Φ (q.1 - r)) q.2) =
        {q : ℝ × ℝ | 0 < q.2 ∧ q.2 < q.1}.indicator fun q ↦ Φ (q.1 - q.2) := funext fun q ↦ by
      by_cases hq : 0 < q.2 ∧ q.2 < q.1 <;> simp [Set.indicator, hq]
    rw [heq]; exact (hΦ.comp (measurable_fst.sub measurable_snd)).indicator hS
  have hinner_M (s : ℝ) :
      ∫⁻ r in Ioo 0 s, Φ (s - r) ∂M =
        ∫⁻ p in Ioi (0 : ℝ) ×ˢ univ,
          ∫⁻ r, (Ioo (0 : ℝ) s).indicator (fun u ↦ Φ (s - u)) (r + p.1)
            ∂clusterMeasure p.2 ∂ξ := by
    have hg_ind : Measurable ((Ioo (0 : ℝ) s).indicator fun u ↦ Φ (s - u)) :=
      (hΦ.comp (measurable_const.sub measurable_id)).indicator measurableSet_Ioo
    rw [← lintegral_indicator measurableSet_Ioo, show M = hawkesOakesSuperposition ξ from rfl,
      hawkesOakesSuperposition_def,
      Measure.lintegral_bind measurable_shift_clusterMeasure.aemeasurable hg_ind.aemeasurable]
    exact lintegral_congr fun p ↦ lintegral_map hg_ind (measurable_add_const p.1)
  have hinner_M_Ioc (s : ℝ) (hs : s ∈ Ioc 0 T) :
      ∫⁻ r in Ioo 0 s, Φ (s - r) ∂M =
        ∫⁻ p in Ioc 0 T ×ˢ univ,
          ∫⁻ r, (Ioo (0 : ℝ) s).indicator (fun u ↦ Φ (s - u)) (r + p.1)
            ∂clusterMeasure p.2 ∂ξ := by
    rw [hinner_M s, ← lintegral_indicator (measurableSet_Ioi.prod .univ),
      ← lintegral_indicator (measurableSet_Ioc.prod .univ)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p.1 ∈ Ioc 0 T
    · rw [Set.indicator_of_mem (Set.mk_mem_prod hp.1 (mem_univ p.2)),
        Set.indicator_of_mem (Set.mk_mem_prod hp (mem_univ p.2))]
    · by_cases hp0 : p.1 ∈ Ioi (0 : ℝ)
      · have hp_c : p ∉ Ioc 0 T ×ˢ (univ : Set _) := fun h ↦ hp h.1
        rw [Set.indicator_of_mem (Set.mk_mem_prod hp0 (mem_univ p.2)), Set.indicator_of_notMem hp_c]
        have hgt : T < p.1 := not_le.mp fun hle ↦ hp ⟨hp0, hle⟩
        refine lintegral_eq_zero_of_ae_eq_zero ?_
        have hae0 : ∀ᵐ r ∂clusterMeasure p.2, 0 ≤ r := by
          rw [ae_iff]; rw [show {r : ℝ | ¬ 0 ≤ r} = Iio 0 by ext r; simp, clusterMeasure_Iio_zero]
        filter_upwards [hae0] with r hr
        have hnot : r + p.1 ∉ Ioo (0 : ℝ) s := fun h ↦ not_lt_of_ge hs.2 (by linarith [h.2])
        simp [Set.indicator_of_notMem hnot]
      · have hp_i : p ∉ Ioi (0 : ℝ) ×ˢ (univ : Set _) := fun h ↦ hp0 h.1
        have hp_c : p ∉ Ioc 0 T ×ˢ (univ : Set _) := fun h ↦ hp h.1
        rw [Set.indicator_of_notMem hp_i, Set.indicator_of_notMem hp_c]
  have hσ_ξ : SigmaFinite (ξ.restrict (Ioc 0 T ×ˢ univ)) := by
    have hfin : (ξ.restrict (Ioc 0 T ×ˢ univ)) univ < ∞ := by
      rw [Measure.restrict_apply MeasurableSet.univ, univ_inter]
      calc ξ (Ioc 0 T ×ˢ univ) = ∫⁻ _ in Ioc 0 T ×ˢ univ, (1 : ℝ≥0∞) ∂ξ := by simp
        _ ≤ ∫⁻ p in Ioc 0 T ×ˢ univ, clusterSizeENN p.2 ∂ξ :=
            lintegral_mono fun p ↦ one_le_clusterSizeENN p.2
        _ < ∞ := hξ_fin
    have : IsFiniteMeasure (ξ.restrict (Ioc 0 T ×ˢ univ)) := ⟨hfin⟩
    infer_instance
  have hF_m : Measurable fun q : ℝ × (ℝ × (List ℕ → Measure ℝ≥0)) ↦
      ∫⁻ r, (Ioo (0 : ℝ) q.1).indicator (fun u ↦ Φ (q.1 - u)) (r + q.2.1)
        ∂clusterMeasure q.2.2 :=
    measurable_lintegral_clusterMeasure
      (hK_m.comp ((measurable_fst.comp measurable_fst).prodMk
        (measurable_snd.add (measurable_fst.comp (measurable_snd.comp measurable_fst)))))
      (measurable_snd.comp measurable_snd)
  have htonelli_enn :
      ∫⁻ s in Ioc 0 T, ∫⁻ r in Ioo 0 s, Φ (s - r) ∂M =
        ∫⁻ p in Ioc 0 T ×ˢ univ, ENNReal.ofReal (clusterExcitation φ (T - p.1) p.2) ∂ξ := by
    rw [setLIntegral_congr_fun measurableSet_Ioc hinner_M_Ioc,
      lintegral_lintegral_swap hF_m.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod .univ),
      ae_lt_top (measurable_clusterSizeENN.comp measurable_snd) hξ_fin.ne] with p hp hfin_p
    exact lintegral_superposition_kernel_eq hφ hφ₀ hφi hp.1 hfin_p
  have hce_lin_lt :
      ∫⁻ p in Ioc 0 T ×ˢ univ, ENNReal.ofReal (clusterExcitation φ (T - p.1) p.2) ∂ξ < ∞ := by
    have hae_fin : ∀ᵐ p ∂ξ.restrict (Ioc 0 T ×ˢ univ), clusterSizeENN p.2 < ∞ :=
      ae_lt_top (measurable_clusterSizeENN.comp measurable_snd) hξ_fin.ne
    set m : ℝ := ∫ t in Ici 0, φ t
    have hm_nn : 0 ≤ m := setIntegral_nonneg measurableSet_Ici hφ₀
    calc ∫⁻ p in Ioc 0 T ×ˢ univ, ENNReal.ofReal (clusterExcitation φ (T - p.1) p.2) ∂ξ
        ≤ ∫⁻ p in Ioc 0 T ×ˢ univ, ENNReal.ofReal m * clusterSizeENN p.2 ∂ξ := by
          refine lintegral_mono_ae (hae_fin.mono fun p hfin_p ↦ ?_)
          have hle := clusterExcitation_le_mul_clusterSize hφ hφ₀ hφi (T - p.1) hfin_p
          rw [← ENNReal.ofReal_toReal hfin_p.ne, ← clusterSize_def, ← ENNReal.ofReal_mul hm_nn]
          exact ENNReal.ofReal_le_ofReal hle
      _ = ENNReal.ofReal m * ∫⁻ p in Ioc 0 T ×ˢ univ, clusterSizeENN p.2 ∂ξ :=
          lintegral_const_mul _ (measurable_clusterSizeENN.comp measurable_snd)
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ_fin
  have hsuper_lin_lt : ∫⁻ s in Ioc 0 T, ∫⁻ r in Ioo 0 s, Φ (s - r) ∂M < ∞ := by
    rw [htonelli_enn]; exact hce_lin_lt
  let gM_enn : ℝ → ℝ≥0∞ := fun s ↦
    ∫⁻ p in Ioc 0 T ×ˢ univ,
      ∫⁻ r, (Ioo (0 : ℝ) s).indicator (fun u ↦ Φ (s - u)) (r + p.1) ∂clusterMeasure p.2 ∂ξ
  have hgM_enn_m : Measurable gM_enn := hF_m.lintegral_prod_right'
  have hgM_enn_eq (s : ℝ) (hs : s ∈ Ioc 0 T) : ∫⁻ r in Ioo 0 s, Φ (s - r) ∂M = gM_enn s :=
    hinner_M_Ioc s hs
  have hgM_enn_lt : ∫⁻ s in Ioc 0 T, gM_enn s < ∞ := by
    rwa [← setLIntegral_congr_fun measurableSet_Ioc hgM_enn_eq]
  have hae_s_lt : ∀ᵐ s ∂volume.restrict (Ioc 0 T), ∫⁻ r in Ioo 0 s, Φ (s - r) ∂M < ∞ := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_lt_top hgM_enn_m hgM_enn_lt.ne]
      with s hs hlt
    rwa [hgM_enn_eq s hs]
  have hshot_eq (s : ℝ) :
      ∫ r in Ioo 0 s, φ (s - r) ∂M = (∫⁻ r in Ioo 0 s, Φ (s - r) ∂M).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ hφ₀ (s - r) (sub_nonneg.mpr hr.2.le))
      (hφ.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
  have hshot_int : IntegrableOn (fun s ↦ ∫ r in Ioo 0 s, φ (s - r) ∂M) (Ioc 0 T) := by
    have haesm : AEStronglyMeasurable (fun s ↦ (gM_enn s).toReal) (volume.restrict (Ioc 0 T)) :=
      (ENNReal.measurable_toReal.comp hgM_enn_m).aestronglyMeasurable
    have hfin_int : HasFiniteIntegral (fun s ↦ (gM_enn s).toReal) (volume.restrict (Ioc 0 T)) := by
      rw [HasFiniteIntegral]
      refine (lintegral_mono_ae ?_).trans_lt hgM_enn_lt
      filter_upwards [ae_lt_top hgM_enn_m hgM_enn_lt.ne] with s hlt
      rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hlt.ne]
    exact Integrable.congr ⟨haesm, hfin_int⟩
      ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
        dsimp only; rw [hshot_eq s, hgM_enn_eq s hs])
  rw [hawkesOakesIntegratedIntensity_apply, integral_add hμi hshot_int]
  congr 1
  have hlhs_toReal :
      ∫ p in Ioc 0 T ×ˢ univ, clusterExcitation φ (T - p.1) p.2 ∂ξ =
        (∫⁻ p in Ioc 0 T ×ˢ univ,
          ENNReal.ofReal (clusterExcitation φ (T - p.1) p.2) ∂ξ).toReal :=
    integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun p ↦ clusterExcitation_nonneg hφ₀ _ _)
      (((measurable_clusterExcitation_uncurry hφ hφ₀).comp
        ((measurable_const.sub measurable_fst).prodMk measurable_snd)).aestronglyMeasurable)
  have hrhs_toReal :
      ∫ s in Ioc 0 T, (∫ r in Ioo 0 s, φ (s - r) ∂M) =
        (∫⁻ s in Ioc 0 T, ∫⁻ r in Ioo 0 s, Φ (s - r) ∂M).toReal := by
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun s ↦ setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        hφ₀ (s - r) (sub_nonneg.mpr hr.2.le))
      hshot_int.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    refine lintegral_congr_ae (hae_s_lt.mono fun s hlt ↦ ?_)
    dsimp only
    rw [hshot_eq s, ENNReal.ofReal_toReal hlt.ne]
  rw [hlhs_toReal, hrhs_toReal, htonelli_enn]

end ImmigrantClusterModel

/-! ### 2. Quantitative Inhomogeneous `1`-Wasserstein Gaussian Approximation -/

section InhomogeneousWasserstein

private lemma sq_and_cube_clusterExcitation_immigrant {μ φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t)
    {T : ℝ} (hμi : IntegrableOn μ (Ioc 0 T)) :
    let f₀ : ℝ × (List ℕ → Measure ℝ≥0) → ℝ := fun p ↦ clusterExcitation φ (T - p.1) p.2
    (Integrable ((Ioc 0 T ×ˢ univ).indicator fun p ↦ (f₀ p) ^ 2)
        (immigrantClusterIntensity μ φ) ∧
      ∫ p, (Ioc 0 T ×ˢ univ).indicator (fun p ↦ (f₀ p) ^ 2) p ∂immigrantClusterIntensity μ φ =
        ∫ t in Ioc 0 T, μ t * ∫ ω, (f₀ (t, ω)) ^ 2 ∂hawkesClusterLaw φ) ∧
    (Integrable ((Ioc 0 T ×ˢ univ).indicator fun p ↦ (f₀ p) ^ 3)
        (immigrantClusterIntensity μ φ) ∧
      ∫ p, (Ioc 0 T ×ˢ univ).indicator (fun p ↦ (f₀ p) ^ 3) p ∂immigrantClusterIntensity μ φ =
        ∫ t in Ioc 0 T, μ t * ∫ ω, (f₀ (t, ω)) ^ 3 ∂hawkesClusterLaw φ) := by
  intro f₀
  set m : ℝ := ∫ t in Ici 0, φ t
  have hf₀_m : Measurable f₀ :=
    (measurable_clusterExcitation_uncurry hφ hφ₀).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hf₀_nn (p : ℝ × (List ℕ → Measure ℝ≥0)) : 0 ≤ f₀ p := clusterExcitation_nonneg hφ₀ _ _
  have hh2 := integrable_and_integral_immigrantClusterIntensity_Ioc (φ := φ)
    (f := fun p ↦ (f₀ p) ^ 2) hμ hμ₀ hμi (hf₀_m.pow_const 2) (fun _ ↦ sq_nonneg _)
    (m ^ 2 * (1 / (1 - m) ^ 3))
    (fun t _ ↦ ((memLp_clusterExcitation_three hφ hφ₀ hφi hm (T - t)).mono_exponent
      (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq)
    (fun t _ ↦ by
      have hce_le : ∀ ω, clusterSizeENN ω < ∞ → f₀ (t, ω) ≤ m * clusterSize ω := fun _ hfin ↦
        clusterExcitation_le_mul_clusterSize hφ hφ₀ hφi (T - t) hfin
      have hcs_sq : Integrable (fun ω ↦ (clusterSize ω) ^ 2) (hawkesClusterLaw φ) :=
        ((memLp_clusterSize_three hφ hφ₀ hφi hm).mono_exponent
          (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq
      have hdom : Integrable (fun ω ↦ (m * clusterSize ω) ^ 2) (hawkesClusterLaw φ) :=
        (hcs_sq.const_mul (m ^ 2)).congr (Eventually.of_forall fun ω ↦ by dsimp only; ring)
      calc ∫ ω, (f₀ (t, ω)) ^ 2 ∂hawkesClusterLaw φ
          ≤ ∫ ω, (m * clusterSize ω) ^ 2 ∂hawkesClusterLaw φ :=
            integral_mono_ae
              (((memLp_clusterExcitation_three hφ hφ₀ hφi hm (T - t)).mono_exponent
                (by norm_num : (2 : ℝ≥0∞) ≤ 3)).integrable_sq) hdom
              ((ae_clusterSizeENN_lt_top hφ hφ₀ hφi hm).mono fun ω hfin ↦
                pow_le_pow_left₀ (hf₀_nn (t, ω)) (hce_le ω hfin) 2)
        _ = m ^ 2 * ∫ ω, (clusterSize ω) ^ 2 ∂hawkesClusterLaw φ := by
            rw [show (fun ω ↦ (m * clusterSize ω) ^ 2) = fun ω ↦ m ^ 2 * (clusterSize ω) ^ 2 from
              funext fun _ ↦ by ring, integral_const_mul]
        _ = m ^ 2 * (1 / (1 - m) ^ 3) := by rw [integral_sq_clusterSize hφ hφ₀ hφi hm])
  have hh3 := integrable_and_integral_immigrantClusterIntensity_Ioc (φ := φ)
    (f := fun p ↦ (f₀ p) ^ 3) hμ hμ₀ hμi (hf₀_m.pow_const 3)
    (fun p ↦ pow_nonneg (hf₀_nn p) 3) (m ^ 3 * ((1 + 2 * m) / (1 - m) ^ 5))
    (fun t _ ↦ by
      have h3 := (memLp_clusterExcitation_three hφ hφ₀ hφi hm (T - t)).integrable_norm_rpow
        (by norm_num) (by norm_num)
      refine h3.congr (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [f₀]
      have hr : (3 : ℝ≥0∞).toReal = (3 : ℕ) := by norm_num
      rw [hr, Real.rpow_natCast, Real.norm_of_nonneg (clusterExcitation_nonneg hφ₀ _ _)])
    (fun t _ ↦ integral_cube_clusterExcitation_le hφ hφ₀ hφi hm (T - t))
  exact ⟨hh2, hh3⟩

/-- **Inhomogeneous `1`-Wasserstein Gaussian approximation for the Hawkes–Oakes integrated
intensity.** In the subcritical regime `m = ∫ t in Ici 0, φ t < 1`, for any measurable nonnegative
baseline `μ ∈ L¹((0, T])`, horizon `T > 0`, and target standard deviation `σ > 0`, the normalized
centered integrated intensity `(I_{μ, φ}(T, ξ) - E[I_{μ, φ}(T)]) / √T` under `hawkesOakesLaw μ φ`
satisfies the explicit two-term Malliavin–Stein `W₁` bound with the renewal variance convolution
functional and cubic offspring remainder. -/
theorem wassersteinEDist_hawkesOakes_le {μ φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm : ∫ t in Ici 0, φ t < 1) (hμ : Measurable μ) (hμ₀ : ∀ t ≥ 0, 0 ≤ μ t)
    {T : ℝ} (hT : 0 < T) (hμi : IntegrableOn μ (Ioc 0 T)) {σ : ℝ} (hσ : 0 < σ) :
    let P := hawkesOakesLaw μ φ
    let mean := ∫ ξ, hawkesOakesIntegratedIntensity μ φ T ξ ∂P
    let ψ := halfLineResolvent φ
    let m := ∫ t in Ici 0, φ t
    TauCeti.wassersteinEDist 1
        (P.map fun ξ ↦ (hawkesOakesIntegratedIntensity μ φ T ξ - mean) / Real.sqrt T)
        (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
      ENNReal.ofReal
        ((Real.sqrt (2 / Real.pi) / σ) *
            |σ ^ 2 - (1 / T) * ∫ u in Ioc 0 T,
              (μ u + halfLineConv μ ψ u) * (∫ s in Ioc u T, ψ (s - u)) ^ 2| +
          (1 / σ ^ 2) * ((m ^ 3 * (1 + 2 * m) / (1 - m) ^ 5) *
            (((1 / T) * ∫ t in Ioc 0 T, μ t) / Real.sqrt T))) := by
  intro P mean ψ m
  let Λ := immigrantClusterIntensity μ φ
  have hp : IsPoissonRandomMeasure P id Λ := isPoissonRandomMeasure_hawkesOakesLaw μ φ
  have hsqrt : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hm_nn : 0 ≤ m := setIntegral_nonneg measurableSet_Ici hφ₀
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  let f₀ : ℝ × (List ℕ → Measure ℝ≥0) → ℝ := fun p ↦ clusterExcitation φ (T - p.1) p.2
  have hf₀_m : Measurable f₀ :=
    (measurable_clusterExcitation_uncurry hφ hφ₀).comp
      ((measurable_const.sub measurable_fst).prodMk measurable_snd)
  have hf₀_nn (p : ℝ × (List ℕ → Measure ℝ≥0)) : 0 ≤ f₀ p := clusterExcitation_nonneg hφ₀ _ _
  let h : ℝ × (List ℕ → Measure ℝ≥0) → ℝ := (Ioc 0 T ×ˢ univ).indicator f₀
  have hh_m : Measurable h := hf₀_m.indicator (measurableSet_Ioc.prod .univ)
  have hh_nn (p : ℝ × (List ℕ → Measure ℝ≥0)) : 0 ≤ h p :=
    Set.indicator_nonneg (fun _ _ ↦ hf₀_nn _) p
  let g : ℝ × (List ℕ → Measure ℝ≥0) → ℝ := fun p ↦ h p / Real.sqrt T
  have hg_m : Measurable g := hh_m.div_const (Real.sqrt T)
  have hg_nn (p : ℝ × (List ℕ → Measure ℝ≥0)) : 0 ≤ g p := div_nonneg (hh_nn p) hsqrt.le
  have hh1 := integrable_and_integral_clusterExcitation_immigrant hφ hφ₀ hφi hm hμ hμ₀ hμi
  obtain ⟨hh2, hh3⟩ := sq_and_cube_clusterExcitation_immigrant hφ hφ₀ hφi hm hμ hμ₀ hμi
  have hg1_int : Integrable g Λ := hh1.1.div_const (Real.sqrt T)
  have hg2_eq : (fun p ↦ (g p) ^ 2) =
      fun p ↦ (1 / T) * (Ioc 0 T ×ˢ univ).indicator (fun q ↦ (f₀ q) ^ 2) p := funext fun p ↦ by
    by_cases hp_mem : p ∈ Ioc 0 T ×ˢ (univ : Set _)
    · dsimp only [g, h]
      rw [Set.indicator_of_mem hp_mem, Set.indicator_of_mem hp_mem, div_pow, Real.sq_sqrt hT.le]
      ring
    · simp [g, h, Set.indicator_of_notMem hp_mem]
  have hg2_int : Integrable (fun p ↦ (g p) ^ 2) Λ := by rw [hg2_eq]; exact hh2.1.const_mul (1 / T)
  have hg3_eq : (fun p ↦ (g p) ^ 3) =
      fun p ↦ (1 / (T * Real.sqrt T)) *
        (Ioc 0 T ×ˢ univ).indicator (fun q ↦ (f₀ q) ^ 3) p := funext fun p ↦ by
    have hpow3 : (Real.sqrt T) ^ 3 = T * Real.sqrt T := by rw [pow_succ, Real.sq_sqrt hT.le]
    by_cases hp_mem : p ∈ Ioc 0 T ×ˢ (univ : Set _)
    · dsimp only [g, h]
      rw [Set.indicator_of_mem hp_mem, Set.indicator_of_mem hp_mem, div_pow, hpow3]
      ring
    · simp [g, h, Set.indicator_of_notMem hp_mem]
  have hg3_int : Integrable (fun p ↦ (g p) ^ 3) Λ := by rw [hg3_eq]; exact hh3.1.const_mul _
  let F : Measure (ℝ × (List ℕ → Measure ℝ≥0)) → ℝ :=
    fun ξ ↦ (hawkesOakesIntegratedIntensity μ φ T ξ - mean) / Real.sqrt T
  have hF_m : Measurable F :=
    ((measurable_hawkesOakesIntegratedIntensity μ hφ hφ₀ T).sub measurable_const).div_const _
  let u : (ℝ × (List ℕ → Measure ℝ≥0)) × Measure (ℝ × (List ℕ → Measure ℝ≥0)) → ℝ := fun q ↦ g q.1
  have hu_m : Measurable u := hg_m.comp measurable_fst
  have hF_eq_kabanov (ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))) :
      F ξ = poissonKabanovInt Λ u ξ := by
    have hmean_eq : mean = (∫ s in Ioc 0 T, μ s) + ∫ p, h p ∂Λ := by
      dsimp only [mean]
      have hshot_int := hp.integrable_integral hh_m hh1.1
      dsimp only [id_eq] at hshot_int
      have hrew : hawkesOakesIntegratedIntensity μ φ T =
          fun ν ↦ (∫ s in Ioc 0 T, μ s) + ∫ p, h p ∂ν := funext fun ν ↦ by
        rw [hawkesOakesIntegratedIntensity_apply,
          ← integral_indicator (measurableSet_Ioc.prod .univ)]
      have hcamp := hp.integral_integral_eq hh_m hh1.1
      dsimp only [id_eq] at hcamp
      rw [hrew, integral_add (integrable_const _) hshot_int, integral_const, probReal_univ,
        one_smul, hcamp]
    have hξ_eq : hawkesOakesIntegratedIntensity μ φ T ξ - mean = (∫ p, h p ∂ξ) - ∫ p, h p ∂Λ := by
      rw [hawkesOakesIntegratedIntensity_apply, ← integral_indicator (measurableSet_Ioc.prod .univ),
        hmean_eq]
      ring
    dsimp only [F, u, g]
    rw [poissonKabanovInt_apply, hξ_eq, sub_div, integral_div, integral_div]
  have hDF (p : ℝ × (List ℕ → Measure ℝ≥0))
      {ξ : Measure (ℝ × (List ℕ → Measure ℝ≥0))} (hξ : Integrable g ξ) :
      addOneDiff F p ξ = g p := by
    have hrew_F : F = fun ν ↦ (∫ z, g z ∂ν) - (∫ z, g z ∂Λ) := funext fun ν ↦ by
      rw [hF_eq_kabanov ν, poissonKabanovInt_apply]
    rw [hrew_F, addOneDiff_sub, addOneDiff_const, sub_zero, addOneDiff_integral hg_m p hξ]
  have hae_g_int : ∀ᵐ ξ ∂P, Integrable g ξ := hp.ae_integrable hg_m hg1_int
  have hae_prod : ∀ᵐ q ∂(Λ.prod P), Integrable g q.2 := by
    have hnull : P {ξ | Integrable g ξ}ᶜ = 0 := ae_iff.mp hae_g_int
    rw [ae_iff]
    have hpre : {q : (ℝ × (List ℕ → Measure ℝ≥0)) × Measure (ℝ × (List ℕ → Measure ℝ≥0)) |
        ¬ Integrable g q.2} = univ ×ˢ {ξ | Integrable g ξ}ᶜ := by ext q; simp
    rw [hpre, Measure.prod_prod, hnull, mul_zero]
  have hu_int : Integrable (fun q : (ℝ × (List ℕ → Measure ℝ≥0)) ×
      Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦ u (q.1, q.2 + Measure.dirac q.1)) (Λ.prod P) := by
    have heq : (fun q : (ℝ × (List ℕ → Measure ℝ≥0)) × Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦
        u (q.1, q.2 + Measure.dirac q.1)) = fun q ↦ g q.1 * (1 : ℝ) := funext fun q ↦ by simp [u]
    rw [heq]; exact hg1_int.mul_prod (integrable_const 1)
  have hDF_int : Integrable (fun q : (ℝ × (List ℕ → Measure ℝ≥0)) ×
      Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦
        addOneDiff F q.1 q.2 * u (q.1, q.2 + Measure.dirac q.1)) (Λ.prod P) := by
    refine (hg2_int.mul_prod (integrable_const (1 : ℝ))).congr ?_
    filter_upwards [hae_prod] with q hq
    dsimp only [u]; rw [hDF q.1 hq]; ring
  have hDF_sq_int : Integrable (fun q : (ℝ × (List ℕ → Measure ℝ≥0)) ×
      Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦
        |u (q.1, q.2 + Measure.dirac q.1)| * (addOneDiff F q.1 q.2) ^ 2) (Λ.prod P) := by
    refine (hg3_int.mul_prod (integrable_const (1 : ℝ))).congr ?_
    filter_upwards [hae_prod] with q hq
    dsimp only [u]; rw [abs_of_nonneg (hg_nn q.1), hDF q.1 hq]; ring
  have hstein := hp.wassersteinEDist_of_ae_eq_poissonKabanovInt_le hσ hu_m hF_m
    (Eventually.of_forall hF_eq_kabanov) hu_int hDF_int hDF_sq_int
  dsimp only [id_eq] at hstein
  refine hstein.trans (ENNReal.ofReal_le_ofReal ?_)
  have hvar_eq : ∫ p, (g p) ^ 2 ∂Λ =
      (1 / T) * ∫ u in Ioc 0 T,
        (μ u + halfLineConv μ ψ u) * (∫ s in Ioc u T, ψ (s - u)) ^ 2 := by
    rw [hg2_eq, integral_const_mul, hh2.2]
    congr 1
    exact setIntegral_Ioc_mul_integral_sq_clusterExcitation hφ hφ₀ hφi hm hμ hμ₀ hμi
  have hterm1_eq :
      ∫ ξ, |σ ^ 2 - ∫ p, addOneDiff F p ξ * u (p, ξ + Measure.dirac p) ∂Λ| ∂P =
        |σ ^ 2 - (1 / T) * ∫ u in Ioc 0 T,
          (μ u + halfLineConv μ ψ u) * (∫ s in Ioc u T, ψ (s - u)) ^ 2| := by
    have hae1 : (fun ξ ↦ |σ ^ 2 - ∫ p, addOneDiff F p ξ * u (p, ξ + Measure.dirac p) ∂Λ|) =ᵐ[P]
        fun _ ↦ |σ ^ 2 - ∫ p, (g p) ^ 2 ∂Λ| :=
      hae_g_int.mono fun ξ hξ ↦ by
        dsimp only [u]
        rw [show (fun p ↦ addOneDiff F p ξ * g p) = fun p ↦ (g p) ^ 2 from
          funext fun p ↦ by rw [hDF p hξ, sq]]
    rw [integral_congr_ae hae1, integral_const, probReal_univ, one_smul, hvar_eq]
  have hterm2_le :
      ∫ q, |u (q.1, q.2 + Measure.dirac q.1)| * (addOneDiff F q.1 q.2) ^ 2 ∂(Λ.prod P) ≤
        (m ^ 3 * (1 + 2 * m) / (1 - m) ^ 5) *
          (((1 / T) * ∫ t in Ioc 0 T, μ t) / Real.sqrt T) := by
    have hae2 : (fun q : (ℝ × (List ℕ → Measure ℝ≥0)) × Measure (ℝ × (List ℕ → Measure ℝ≥0)) ↦
        |u (q.1, q.2 + Measure.dirac q.1)| * (addOneDiff F q.1 q.2) ^ 2) =ᵐ[Λ.prod P]
        fun q ↦ (g q.1) ^ 3 * (1 : ℝ) :=
      hae_prod.mono fun q hq ↦ by
        dsimp only [u]; rw [abs_of_nonneg (hg_nn q.1), hDF q.1 hq]; ring
    rw [integral_congr_ae hae2, integral_prod_mul (f := fun p ↦ (g p) ^ 3) (g := fun _ ↦ (1 : ℝ)),
      integral_const, probReal_univ, one_smul, mul_one, hg3_eq, integral_const_mul, hh3.2]
    let K3 : ℝ := m ^ 3 * ((1 + 2 * m) / (1 - m) ^ 5)
    have hint_le :
        ∫ t in Ioc 0 T, μ t * (∫ ω, (f₀ (t, ω)) ^ 3 ∂hawkesClusterLaw φ) ≤
          K3 * ∫ t in Ioc 0 T, μ t := by
      have hlhs_i : IntegrableOn
          (fun t ↦ μ t * ∫ ω, (f₀ (t, ω)) ^ 3 ∂hawkesClusterLaw φ) (Ioc 0 T) := by
        refine (hμi.mul_const K3).mono'
          (hμ.mul (hf₀_m.pow_const 3).stronglyMeasurable.integral_prod_right'.measurable
            ).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        have hnn_c : 0 ≤ ∫ ω, (f₀ (t, ω)) ^ 3 ∂hawkesClusterLaw φ :=
          integral_nonneg fun ω ↦ pow_nonneg (hf₀_nn (t, ω)) 3
        rw [Real.norm_of_nonneg (mul_nonneg (hμ₀ t ht.1.le) hnn_c)]
        exact mul_le_mul_of_nonneg_left
          (integral_cube_clusterExcitation_le hφ hφ₀ hφi hm (T - t)) (hμ₀ t ht.1.le)
      calc ∫ t in Ioc 0 T, μ t * ∫ ω, (f₀ (t, ω)) ^ 3 ∂hawkesClusterLaw φ
          ≤ ∫ t in Ioc 0 T, μ t * K3 :=
            setIntegral_mono_on hlhs_i (hμi.mul_const K3) measurableSet_Ioc fun t ht ↦
              mul_le_mul_of_nonneg_left
                (integral_cube_clusterExcitation_le hφ hφ₀ hφi hm (T - t)) (hμ₀ t ht.1.le)
        _ = K3 * ∫ t in Ioc 0 T, μ t := by simp_rw [mul_comm _ K3]; exact integral_const_mul K3 _
    calc (1 / (T * Real.sqrt T)) *
          ∫ t in Ioc 0 T, μ t * ∫ ω, (f₀ (t, ω)) ^ 3 ∂hawkesClusterLaw φ
        ≤ (1 / (T * Real.sqrt T)) * (K3 * ∫ t in Ioc 0 T, μ t) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (m ^ 3 * (1 + 2 * m) / (1 - m) ^ 5) *
            (((1 / T) * ∫ t in Ioc 0 T, μ t) / Real.sqrt T) := by dsimp only [K3]; ring
  rw [hterm1_eq]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hterm2_le (by positivity))

end InhomogeneousWasserstein

/-! ### 3. Quantitative Homogeneous `1`-Wasserstein Gaussian Approximation -/

section HomogeneousWasserstein

private lemma setIntegral_Ioc_sub_eq_Ioc {ψ₀ : ℝ → ℝ} (u T : ℝ) :
    ∫ s in Ioc u T, ψ₀ (s - u) = ∫ y in Ioc 0 (T - u), ψ₀ y := by
  rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc,
    ← integral_add_right_eq_self _ u]
  refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
  by_cases hy : y ∈ Ioc 0 (T - u)
  · have hyu : y + u ∈ Ioc u T := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp only [Set.indicator_of_mem hy, Set.indicator_of_mem hyu, add_sub_cancel_right]
  · have hyu : y + u ∉ Ioc u T := fun h ↦ hy ⟨by linarith [h.1], by linarith [h.2]⟩
    simp only [Set.indicator_of_notMem hy, Set.indicator_of_notMem hyu]

private lemma measurable_setIntegral_Ioi_right {ψ₀ : ℝ → ℝ} (hψ₀ : Measurable ψ₀) :
    Measurable fun a : ℝ ↦ ∫ y in Ioi a, ψ₀ y := by
  let S : Set (ℝ × ℝ) := {q : ℝ × ℝ | q.1 < q.2}
  have hS : MeasurableSet S := measurableSet_lt measurable_fst measurable_snd
  have heq : (fun a : ℝ ↦ ∫ y in Ioi a, ψ₀ y) =
      fun a ↦ ∫ y, S.indicator (fun q ↦ ψ₀ q.2) (a, y) := funext fun a ↦ by
    rw [← integral_indicator measurableSet_Ioi]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by
      by_cases hy : a < y <;> simp [S, Set.indicator, hy])
  rw [heq]
  exact ((hψ₀.comp measurable_snd).indicator
    hS).stronglyMeasurable.integral_prod_right'.measurable

private lemma setIntegral_Ioc_reflect {R : ℝ → ℝ} (T : ℝ) :
    ∫ u in Ioc 0 T, R u = ∫ u in Ioc 0 T, R (T - u) := by
  have h1 : ∫ u in Ioc 0 T, R u = ∫ u in Icc 0 T, R u := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  have h2 : ∫ u in Ioc 0 T, R (T - u) = ∫ u in Icc 0 T, R (T - u) := by
    rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
  rw [h1, h2, ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc,
    ← integral_sub_left_eq_self _ volume T]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  by_cases hu : u ∈ Icc 0 T
  · have hTu : T - u ∈ Icc 0 T := ⟨sub_nonneg.mpr hu.2, sub_le_self T hu.1⟩
    simp only [Set.indicator_of_mem hu, Set.indicator_of_mem hTu]
  · have hTu : T - u ∉ Icc 0 T := fun h ↦ hu ⟨by linarith [h.2], by linarith [h.1]⟩
    simp only [Set.indicator_of_notMem hu, Set.indicator_of_notMem hTu]

private lemma homogeneous_variance_discrepancy_le {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm_pos : 0 < ∫ t in Ici 0, φ t) (hm : ∫ t in Ici 0, φ t < 1)
    (hφm : IntegrableOn (fun t ↦ t * φ t) (Ici 0)) {μ₀ T : ℝ} (hμ₀ : 0 < μ₀) (hT : 0 < T) :
    let m := ∫ t in Ici 0, φ t
    let ψ₀ := halfLineResolvent φ
    let Iψ := m / (1 - m)
    let M1ψ := ∫ s in Ici 0, s * ψ₀ s
    let V := (1 / T) * ∫ u in Ioc 0 T,
      (μ₀ + halfLineConv (fun _ ↦ μ₀) ψ₀ u) * (∫ s in Ioc u T, ψ₀ (s - u)) ^ 2
    0 ≤ V ∧
      V ≤ (μ₀ / (1 - m)) * Iψ ^ 2 ∧
      (μ₀ / (1 - m)) * Iψ ^ 2 - V ≤
        (3 * μ₀ * Iψ / (1 - m)) * (M1ψ / T + ∫ s in Ioi T, ψ₀ s) := by
  intro m ψ₀ Iψ M1ψ V
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  have hψ₀_m : Measurable ψ₀ := measurable_halfLineResolvent hφ
  have hψ₀_nn : ∀ x ≥ 0, 0 ≤ ψ₀ x := fun x _ ↦ halfLineResolvent_nonneg φ x
  have hψ₀_i : IntegrableOn ψ₀ (Ici 0) := integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hm
  have hψ₀_mom_i : IntegrableOn (fun t ↦ t * ψ₀ t) (Ici 0) :=
    integrableOn_mul_id_Ici_of_resolvent hφ hφ₀ hφi hm hφm hψ₀_m hψ₀_nn hψ₀_i
      (ae_halfLineResolvent_eq hφ hφ₀ hφi hm)
  have hIψ_eq0 : ∫ x in Ici 0, ψ₀ x = Iψ := setIntegral_Ici_halfLineResolvent hφ hφ₀ hφi hm
  let R : ℝ → ℝ := fun a ↦ ∫ y in Ioi a, ψ₀ y
  let M1 : ℝ → ℝ := fun a ↦ ∫ y in Ioc 0 a, ψ₀ y
  have hR_nn (a : ℝ) (ha : 0 ≤ a) : 0 ≤ R a :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦ hψ₀_nn y (ha.trans hy.le)
  have hM1_nn (a : ℝ) : 0 ≤ M1 a :=
    setIntegral_nonneg measurableSet_Ioc fun y hy ↦ hψ₀_nn y hy.1.le
  have hsplit_ψ₀ (a : ℝ) (ha : 0 ≤ a) : M1 a + R a = Iψ := by
    dsimp only [M1, R]
    have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioi a) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1.2 h2
    rw [← setIntegral_union hdisj measurableSet_Ioi
        (hψ₀_i.mono_set fun _ hy ↦ hy.1.le) (hψ₀_i.mono_set (Ioi_subset_Ici ha)),
      Ioc_union_Ioi_eq_Ioi ha, Measure.restrict_congr_set Ioi_ae_eq_Ici, hIψ_eq0]
  have h1_add_Iψ : 1 + Iψ = 1 / (1 - m) := by
    dsimp only [Iψ]; field_simp [h1m.ne']; ring
  have hV_rew : V = (1 / T) * ∫ u in Ioc 0 T,
      (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2 := by
    dsimp only [V]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    have hconv : halfLineConv (fun _ ↦ μ₀) ψ₀ u = μ₀ * M1 u := by
      rw [halfLineConv_comm, halfLineConv_eq_setIntegral_Ioc]
      dsimp only [M1]; simp_rw [mul_comm _ μ₀]; exact integral_const_mul μ₀ _
    have hsp := hsplit_ψ₀ u hu.1.le
    have hlin_u : μ₀ + μ₀ * M1 u = μ₀ / (1 - m) - μ₀ * R u := by
      have hsub_m1 : M1 u = Iψ - R u := eq_sub_of_add_eq hsp
      rw [hsub_m1, show μ₀ + μ₀ * (Iψ - R u) = μ₀ * (1 + Iψ) - μ₀ * R u by ring, h1_add_Iψ]
      ring
    rw [hconv, setIntegral_Ioc_sub_eq_Ioc, hlin_u]
  have hV_nn : 0 ≤ V := by
    dsimp only [V]
    refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioc fun u _ ↦ ?_)
    exact mul_nonneg (add_nonneg hμ₀.le (halfLineConv_nonneg (fun _ _ ↦ hμ₀.le) hψ₀_nn u))
      (sq_nonneg _)
  let σ2 : ℝ := (μ₀ / (1 - m)) * Iψ ^ 2
  have hpt_le (u : ℝ) (hu : u ∈ Ioc 0 T) :
      0 ≤ σ2 - (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2 ∧
        σ2 - (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2 ≤
          (μ₀ * Iψ / (1 - m)) * (2 * R (T - u) + R u) := by
    have hu0 : 0 ≤ u := hu.1.le
    have hTu0 : 0 ≤ T - u := sub_nonneg.mpr hu.2
    have hsp_Tu := hsplit_ψ₀ (T - u) hTu0
    have hRu_nn := hR_nn u hu0
    have hRTu_nn := hR_nn (T - u) hTu0
    have hM1Tu_nn := hM1_nn (T - u)
    have hM1Tu_le : M1 (T - u) ≤ Iψ := by linarith
    have hsq_le : M1 (T - u) ^ 2 ≤ Iψ ^ 2 := pow_le_pow_left₀ hM1Tu_nn hM1Tu_le 2
    have hcoef_le : μ₀ / (1 - m) - μ₀ * R u ≤ μ₀ / (1 - m) := by
      linarith [mul_nonneg hμ₀.le hRu_nn]
    have hnn_diff : 0 ≤ σ2 - (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2 := by
      dsimp only [σ2]
      have hmul := mul_le_mul hcoef_le hsq_le (sq_nonneg _) (by positivity)
      linarith
    have hdiff_sq : Iψ ^ 2 - M1 (T - u) ^ 2 ≤ 2 * Iψ * R (T - u) := by
      have : Iψ ^ 2 - M1 (T - u) ^ 2 = (Iψ + M1 (T - u)) * R (T - u) := by
        calc Iψ ^ 2 - M1 (T - u) ^ 2 = (Iψ + M1 (T - u)) * (Iψ - M1 (T - u)) := by ring
          _ = (Iψ + M1 (T - u)) * R (T - u) := by congr 1; linarith
      rw [this]; exact mul_le_mul_of_nonneg_right (by linarith) hRTu_nn
    have hμI_le : μ₀ * Iψ ≤ μ₀ / (1 - m) := by
      dsimp only [Iψ]
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (by nlinarith [hm.le, hμ₀.le] : μ₀ * m ≤ μ₀) h1m.le
    refine ⟨hnn_diff, ?_⟩
    calc σ2 - (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2
        = (μ₀ / (1 - m)) * (Iψ ^ 2 - M1 (T - u) ^ 2) + μ₀ * R u * M1 (T - u) ^ 2 := by
          dsimp only [σ2]; ring
      _ ≤ (μ₀ / (1 - m)) * (2 * Iψ * R (T - u)) + μ₀ * R u * Iψ ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hdiff_sq (by positivity))
            (mul_le_mul_of_nonneg_left hsq_le (mul_nonneg hμ₀.le hRu_nn))
      _ = (μ₀ * Iψ / (1 - m)) * (2 * R (T - u)) + (μ₀ * Iψ) * (Iψ * R u) := by ring
      _ ≤ (μ₀ * Iψ / (1 - m)) * (2 * R (T - u)) + (μ₀ / (1 - m)) * (Iψ * R u) :=
          add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hμI_le (mul_nonneg (by positivity) hRu_nn))
      _ = (μ₀ * Iψ / (1 - m)) * (2 * R (T - u) + R u) := by ring
  have hR_m : Measurable R := measurable_setIntegral_Ioi_right hψ₀_m
  have hM1_m : Measurable M1 := measurable_setIntegral_Ioc_right hψ₀_m
  have hint_V : IntegrableOn (fun u ↦ (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2) (Ioc 0 T) := by
    refine (integrableOn_const (C := σ2) (hs := measure_Ioc_lt_top.ne)).mono'
      (((measurable_const.sub (hR_m.const_mul μ₀)).mul
        ((hM1_m.comp (measurable_const.sub measurable_id)).pow_const 2)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hsp := hsplit_ψ₀ u hu.1.le
    have hnn_u : 0 ≤ (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2 := by
      have hsub_m1 : M1 u = Iψ - R u := eq_sub_of_add_eq hsp
      have hlin_u : μ₀ / (1 - m) - μ₀ * R u = μ₀ * (1 + M1 u) := by
        rw [hsub_m1, show μ₀ * (1 + (Iψ - R u)) = μ₀ * (1 + Iψ) - μ₀ * R u by ring, h1_add_Iψ]
        ring
      rw [hlin_u]
      exact mul_nonneg (mul_nonneg hμ₀.le (by linarith [hM1_nn u])) (sq_nonneg _)
    rw [Real.norm_of_nonneg hnn_u]
    linarith [(hpt_le u hu).1]
  have hσ2_int : ∫ _ in Ioc 0 T, σ2 = T * σ2 := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT.le]
  have hV_le : V ≤ σ2 := by
    rw [hV_rew]
    calc (1 / T) * ∫ u in Ioc 0 T, (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2
        ≤ (1 / T) * ∫ _ in Ioc 0 T, σ2 :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_on hint_V (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu ↦ by linarith [(hpt_le u hu).1])
            (by positivity)
      _ = σ2 := by rw [hσ2_int]; field_simp [hT.ne']
  have hR_le_Iψ (a : ℝ) (ha : 0 ≤ a) : R a ≤ Iψ := by linarith [hsplit_ψ₀ a ha, hM1_nn a]
  have hR_int_sub : IntegrableOn (fun u ↦ R (T - u)) (Ioc 0 T) := by
    refine (integrableOn_const (C := Iψ) (hs := measure_Ioc_lt_top.ne)).mono'
      (hR_m.comp (measurable_const.sub measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (hR_nn (T - u) (sub_nonneg.mpr hu.2))]
    exact hR_le_Iψ (T - u) (sub_nonneg.mpr hu.2)
  have hR_int : IntegrableOn R (Ioc 0 T) := by
    refine (integrableOn_const (C := Iψ) (hs := measure_Ioc_lt_top.ne)).mono'
      hR_m.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (hR_nn u hu.1.le)]
    exact hR_le_Iψ u hu.1.le
  have hR_tail_le : ∫ u in Ioc 0 T, R (T - u) ≤ M1ψ + T * ∫ s in Ioi T, ψ₀ s := by
    dsimp only [R]
    rw [setIntegral_Ioc_setIntegral_Ioi_sub hψ₀_i hT.le]
    exact add_le_add
      (setIntegral_mono_set hψ₀_mom_i
        (ae_restrict_of_forall_mem measurableSet_Ici fun s hs ↦ mul_nonneg hs (hψ₀_nn s hs))
        (Eventually.of_forall fun _ hs ↦ hs.1.le)) le_rfl
  have hsub_eq : σ2 - V =
      (1 / T) * ∫ u in Ioc 0 T, (σ2 - (μ₀ / (1 - m) - μ₀ * R u) * M1 (T - u) ^ 2) := by
    rw [hV_rew, integral_sub (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_V, hσ2_int]
    field_simp [hT.ne']
  have hdiff_bound : σ2 - V ≤ (3 * μ₀ * Iψ / (1 - m)) * (M1ψ / T + ∫ s in Ioi T, ψ₀ s) := by
    have hrhs_i : IntegrableOn
        (fun u ↦ (μ₀ * Iψ / (1 - m)) * (2 * R (T - u) + R u)) (Ioc 0 T) :=
      ((hR_int_sub.const_mul 2).add hR_int).const_mul (μ₀ * Iψ / (1 - m))
    calc σ2 - V
        ≤ (1 / T) * ∫ u in Ioc 0 T, (μ₀ * Iψ / (1 - m)) * (2 * R (T - u) + R u) := by
          rw [hsub_eq]
          exact mul_le_mul_of_nonneg_left
            (setIntegral_mono_on
              ((integrableOn_const (hs := measure_Ioc_lt_top.ne)).sub hint_V) hrhs_i
              measurableSet_Ioc fun u hu ↦ (hpt_le u hu).2)
            (by positivity)
      _ = (1 / T) * ((μ₀ * Iψ / (1 - m)) * (3 * ∫ u in Ioc 0 T, R (T - u))) := by
          rw [integral_const_mul, integral_add (hR_int_sub.const_mul 2) hR_int,
            integral_const_mul, setIntegral_Ioc_reflect (R := R) T]
          ring
      _ ≤ (1 / T) * ((μ₀ * Iψ / (1 - m)) * (3 * (M1ψ + T * ∫ s in Ioi T, ψ₀ s))) := by
          gcongr
      _ = (3 * μ₀ * Iψ / (1 - m)) * (M1ψ / T + ∫ s in Ioi T, ψ₀ s) := by
          field_simp [hT.ne']
  exact ⟨hV_nn, hV_le, hdiff_bound⟩

/-- **Homogeneous quantitative `1`-Wasserstein Gaussian approximation for any subcritical Volterra
resolvent.** Assume constant baseline `μ ≡ μ₀ > 0`, `0 < m = ∫ t in Ici 0, φ t < 1`, and finite
first reproduction moment `∫ t in Ici 0, t * φ t < ∞`. Let `ψ̃` be any measurable nonnegative
`L¹([0, ∞))` solution of `ψ̃ = φ + ψ̃ * φ` a.e. on `[0, ∞)`. With limiting standard deviation
`σ = √((μ₀ / (1 - m)) * (∫ x in Ici 0, ψ̃ x)²) > 0` (`σ² = μ₀ m² / (1 - m)³`), there exists an
explicit `C > 0` depending only on `(μ₀, φ)` such that for all `T > 0`,
`W₁((P_{μ₀, φ})_{F_T}, N(0, σ²)) ≤ ENNReal.ofReal (C * (1 / √T + ∫ s in Ioi T, ψ̃ s))`. -/
theorem exists_wassersteinEDist_hawkesOakes_const_le_of_resolvent {φ ψ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm_pos : 0 < ∫ t in Ici 0, φ t) (hm : ∫ t in Ici 0, φ t < 1)
    (hφm : IntegrableOn (fun t ↦ t * φ t) (Ici 0))
    (hψ : Measurable ψ) (hψ₀ : ∀ x ≥ 0, 0 ≤ ψ x) (hψi : IntegrableOn ψ (Ici 0))
    (hres : ∀ᵐ x ∂(volume.restrict (Ici 0)), ψ x = φ x + halfLineConv ψ φ x)
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    let σ := Real.sqrt ((μ₀ / (1 - ∫ t in Ici 0, φ t)) * (∫ x in Ici 0, ψ x) ^ 2)
    0 < σ ∧
      σ ^ 2 = μ₀ * (∫ t in Ici 0, φ t) ^ 2 / (1 - ∫ t in Ici 0, φ t) ^ 3 ∧
      ∃ C > 0, ∀ {T : ℝ}, 0 < T →
        let P := hawkesOakesLaw (fun _ ↦ μ₀) φ
        let mean := ∫ ξ, hawkesOakesIntegratedIntensity (fun _ ↦ μ₀) φ T ξ ∂P
        TauCeti.wassersteinEDist 1
            (P.map fun ξ ↦
              (hawkesOakesIntegratedIntensity (fun _ ↦ μ₀) φ T ξ - mean) / Real.sqrt T)
            (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
          ENNReal.ofReal (C * (1 / Real.sqrt T + ∫ s in Ioi T, ψ s)) := by
  intro σ
  set m : ℝ := ∫ t in Ici 0, φ t
  have h1m : 0 < 1 - m := sub_pos.mpr hm
  let ψ₀ := halfLineResolvent φ
  have hψ₀_m : Measurable ψ₀ := measurable_halfLineResolvent hφ
  have hψ₀_nn : ∀ x ≥ 0, 0 ≤ ψ₀ x := fun x _ ↦ halfLineResolvent_nonneg φ x
  have hψ₀_i : IntegrableOn ψ₀ (Ici 0) := integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hm
  have hae_ψ : ψ =ᵐ[volume.restrict (Ici 0)] ψ₀ :=
    ae_eq_of_resolvent_ae hφ hφ₀ hφi hm hψ hψ₀ hψi hψ₀_m hψ₀_nn hψ₀_i hres
      (ae_halfLineResolvent_eq hφ hφ₀ hφi hm)
  have hIψ : ∫ x in Ici 0, ψ x = m / (1 - m) :=
    setIntegral_Ici_eq_div_one_sub_of_resolvent hφ hφ₀ hφi hm hψ hψ₀ hψi hres
  have hIψ_pos : 0 < ∫ x in Ici 0, ψ x := by rw [hIψ]; positivity
  have hσ_arg_pos : 0 < (μ₀ / (1 - m)) * (∫ x in Ici 0, ψ x) ^ 2 := by positivity
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hσ_arg_pos
  have hσ_sq_raw : σ ^ 2 = (μ₀ / (1 - m)) * (∫ x in Ici 0, ψ x) ^ 2 :=
    Real.sq_sqrt hσ_arg_pos.le
  have hσ_sq : σ ^ 2 = μ₀ * m ^ 2 / (1 - m) ^ 3 := by
    rw [hσ_sq_raw, hIψ]; field_simp [h1m.ne']
  let M1ψ : ℝ := ∫ s in Ici 0, s * ψ₀ s
  have hM1ψ_nn : 0 ≤ M1ψ :=
    setIntegral_nonneg measurableSet_Ici fun s hs ↦ mul_nonneg hs (hψ₀_nn s hs)
  let Iψ : ℝ := m / (1 - m)
  let K3 : ℝ := m ^ 3 * (1 + 2 * m) / (1 - m) ^ 5
  have hK3_pos : 0 < K3 := by dsimp only [K3]; positivity
  let C : ℝ :=
    Real.sqrt (2 / Real.pi) * σ +
      (Real.sqrt (2 / Real.pi) / σ) * (3 * μ₀ * Iψ / (1 - m)) * (M1ψ + 1) +
      μ₀ * K3 / σ ^ 2
  have hC_pos : 0 < C := by
    have hrt : 0 < Real.sqrt (2 / Real.pi) := Real.sqrt_pos.mpr (div_pos zero_lt_two Real.pi_pos)
    dsimp only [C]; positivity
  refine ⟨hσ_pos, hσ_sq, C, hC_pos, fun {T} hT ↦ ?_⟩
  have htail_eq : ∫ s in Ioi T, ψ s = ∫ s in Ioi T, ψ₀ s :=
    integral_congr_ae (ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ici hT.le) hae_ψ)
  have hinhom := wassersteinEDist_hawkesOakes_le hφ hφ₀ hφi hm measurable_const
    (fun _ _ ↦ hμ₀.le) hT (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hσ_pos
  refine hinhom.trans (ENNReal.ofReal_le_ofReal ?_)
  have hμ_avg : (1 / T) * ∫ _ in Ioc 0 T, μ₀ = μ₀ := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hT.le]
    field_simp [hT.ne']
  rw [hμ_avg, htail_eq]
  obtain ⟨hV_nn, hV_le, hdiff_bound⟩ :=
    homogeneous_variance_discrepancy_le hφ hφ₀ hφi hm_pos hm hφm hμ₀ hT
  let V : ℝ := (1 / T) * ∫ u in Ioc 0 T,
    (μ₀ + halfLineConv (fun _ ↦ μ₀) ψ₀ u) * (∫ s in Ioc u T, ψ₀ (s - u)) ^ 2
  have hσ2_eq : σ ^ 2 = (μ₀ / (1 - m)) * Iψ ^ 2 := by rw [hσ_sq_raw, hIψ]
  have habs_V : |σ ^ 2 - V| = σ ^ 2 - V := abs_of_nonneg (sub_nonneg.mpr (hσ2_eq ▸ hV_le))
  change (Real.sqrt (2 / Real.pi) / σ) * |σ ^ 2 - V| +
      (1 / σ ^ 2) * (K3 * (μ₀ / Real.sqrt T)) ≤
    C * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s)
  rw [habs_V]
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  have hinv_sqrt_nn : 0 ≤ 1 / Real.sqrt T := by positivity
  have htail_nn : 0 ≤ ∫ s in Ioi T, ψ₀ s :=
    setIntegral_nonneg measurableSet_Ioi fun y hy ↦ hψ₀_nn y (hT.le.trans hy.le)
  have hrt_nn : 0 ≤ Real.sqrt (2 / Real.pi) := Real.sqrt_nonneg _
  rcases le_or_gt 1 T with hT1 | hT1
  · have h1_le_sqrt : 1 ≤ Real.sqrt T := Real.one_le_sqrt.mpr hT1
    have hinv_T_le : 1 / T ≤ 1 / Real.sqrt T := by
      have hsqrt_le_T : Real.sqrt T ≤ T := by
        calc Real.sqrt T = Real.sqrt T * 1 := (mul_one _).symm
          _ ≤ Real.sqrt T * Real.sqrt T := mul_le_mul_of_nonneg_left h1_le_sqrt hsqrt_pos.le
          _ = T := Real.mul_self_sqrt hT.le
      exact one_div_le_one_div_of_le hsqrt_pos hsqrt_le_T
    have hM1_div : M1ψ / T ≤ M1ψ * (1 / Real.sqrt T) := by
      rw [div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left hinv_T_le hM1ψ_nn
    let A : ℝ := (Real.sqrt (2 / Real.pi) / σ) * (3 * μ₀ * Iψ / (1 - m))
    have hA_nn : 0 ≤ A := by dsimp only [A]; positivity
    have hlin_tail : M1ψ * (1 / Real.sqrt T) + ∫ s in Ioi T, ψ₀ s ≤
        (M1ψ + 1) * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) := by
      have hexp_r : (M1ψ + 1) * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) =
          (M1ψ * (1 / Real.sqrt T) + ∫ s in Ioi T, ψ₀ s) +
            (1 / Real.sqrt T + M1ψ * ∫ s in Ioi T, ψ₀ s) := by ring
      rw [hexp_r]
      exact le_add_of_nonneg_right (add_nonneg hinv_sqrt_nn (mul_nonneg hM1ψ_nn htail_nn))
    have hstep1 : (Real.sqrt (2 / Real.pi) / σ) * (σ ^ 2 - V) ≤
        A * (M1ψ + 1) * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) := by
      calc (Real.sqrt (2 / Real.pi) / σ) * (σ ^ 2 - V)
          ≤ (Real.sqrt (2 / Real.pi) / σ) *
              ((3 * μ₀ * Iψ / (1 - m)) * (M1ψ / T + ∫ s in Ioi T, ψ₀ s)) :=
            mul_le_mul_of_nonneg_left (hσ2_eq ▸ hdiff_bound) (div_nonneg hrt_nn hσ_pos.le)
        _ = A * (M1ψ / T + ∫ s in Ioi T, ψ₀ s) := by dsimp only [A]; ring
        _ ≤ A * (M1ψ * (1 / Real.sqrt T) + ∫ s in Ioi T, ψ₀ s) :=
            mul_le_mul_of_nonneg_left (add_le_add hM1_div le_rfl) hA_nn
        _ ≤ A * ((M1ψ + 1) * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s)) :=
            mul_le_mul_of_nonneg_left hlin_tail hA_nn
        _ = A * (M1ψ + 1) * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) := by ring
    have hstep2 : (1 / σ ^ 2) * (K3 * (μ₀ / Real.sqrt T)) ≤
        (μ₀ * K3 / σ ^ 2) * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) := by
      rw [show (1 / σ ^ 2) * (K3 * (μ₀ / Real.sqrt T)) =
        (μ₀ * K3 / σ ^ 2) * (1 / Real.sqrt T) by ring]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nn) (by positivity)
    have hC_ge : A * (M1ψ + 1) + μ₀ * K3 / σ ^ 2 ≤ C := by
      dsimp only [C, A]
      linarith [mul_nonneg hrt_nn hσ_pos.le]
    calc (Real.sqrt (2 / Real.pi) / σ) * (σ ^ 2 - V) +
          (1 / σ ^ 2) * (K3 * (μ₀ / Real.sqrt T))
        ≤ (A * (M1ψ + 1) + μ₀ * K3 / σ ^ 2) * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) := by
          linarith
      _ ≤ C * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) :=
          mul_le_mul_of_nonneg_right hC_ge (add_nonneg hinv_sqrt_nn htail_nn)
  · have hone_le_inv : 1 ≤ 1 / Real.sqrt T :=
      (one_le_div hsqrt_pos).mpr (Real.sqrt_le_one.mpr hT1.le)
    have hV_triv : σ ^ 2 - V ≤ σ ^ 2 * (1 / Real.sqrt T) := by
      calc σ ^ 2 - V ≤ σ ^ 2 := sub_le_self _ hV_nn
        _ = σ ^ 2 * 1 := (mul_one _).symm
        _ ≤ σ ^ 2 * (1 / Real.sqrt T) := mul_le_mul_of_nonneg_left hone_le_inv (sq_nonneg σ)
    have hstep1 : (Real.sqrt (2 / Real.pi) / σ) * (σ ^ 2 - V) ≤
        (Real.sqrt (2 / Real.pi) * σ) * (1 / Real.sqrt T) := by
      calc (Real.sqrt (2 / Real.pi) / σ) * (σ ^ 2 - V)
          ≤ (Real.sqrt (2 / Real.pi) / σ) * (σ ^ 2 * (1 / Real.sqrt T)) :=
            mul_le_mul_of_nonneg_left hV_triv (div_nonneg hrt_nn hσ_pos.le)
        _ = (Real.sqrt (2 / Real.pi) * σ) * (1 / Real.sqrt T) := by
            field_simp [hσ_pos.ne']
    let B : ℝ := (Real.sqrt (2 / Real.pi) / σ) * (3 * μ₀ * Iψ / (1 - m)) * (M1ψ + 1)
    have hB_nn : 0 ≤ B := by dsimp only [B]; positivity
    have hC_ge : Real.sqrt (2 / Real.pi) * σ + μ₀ * K3 / σ ^ 2 ≤ C := by
      dsimp only [C, B] at hB_nn ⊢; linarith
    calc (Real.sqrt (2 / Real.pi) / σ) * (σ ^ 2 - V) +
          (1 / σ ^ 2) * (K3 * (μ₀ / Real.sqrt T))
        ≤ (Real.sqrt (2 / Real.pi) * σ + μ₀ * K3 / σ ^ 2) * (1 / Real.sqrt T) := by
          have heq_2 : (1 / σ ^ 2) * (K3 * (μ₀ / Real.sqrt T)) =
              (μ₀ * K3 / σ ^ 2) * (1 / Real.sqrt T) := by ring
          linarith
      _ ≤ C * (1 / Real.sqrt T) := mul_le_mul_of_nonneg_right hC_ge hinv_sqrt_nn
      _ ≤ C * (1 / Real.sqrt T + ∫ s in Ioi T, ψ₀ s) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_right htail_nn) hC_pos.le

/-- **Homogeneous quantitative `1`-Wasserstein Gaussian approximation for the canonical Volterra
resolvent `halfLineResolvent φ`.** -/
theorem exists_wassersteinEDist_hawkesOakes_const_le {φ : ℝ → ℝ}
    (hφ : Measurable φ) (hφ₀ : ∀ t ≥ 0, 0 ≤ φ t) (hφi : IntegrableOn φ (Ici 0))
    (hm_pos : 0 < ∫ t in Ici 0, φ t) (hm : ∫ t in Ici 0, φ t < 1)
    (hφm : IntegrableOn (fun t ↦ t * φ t) (Ici 0))
    {μ₀ : ℝ} (hμ₀ : 0 < μ₀) :
    let ψ := halfLineResolvent φ
    let σ := Real.sqrt ((μ₀ / (1 - ∫ t in Ici 0, φ t)) * (∫ x in Ici 0, ψ x) ^ 2)
    0 < σ ∧
      σ ^ 2 = μ₀ * (∫ t in Ici 0, φ t) ^ 2 / (1 - ∫ t in Ici 0, φ t) ^ 3 ∧
      ∃ C > 0, ∀ {T : ℝ}, 0 < T →
        let P := hawkesOakesLaw (fun _ ↦ μ₀) φ
        let mean := ∫ ξ, hawkesOakesIntegratedIntensity (fun _ ↦ μ₀) φ T ξ ∂P
        TauCeti.wassersteinEDist 1
            (P.map fun ξ ↦
              (hawkesOakesIntegratedIntensity (fun _ ↦ μ₀) φ T ξ - mean) / Real.sqrt T)
            (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) ≤
          ENNReal.ofReal (C * (1 / Real.sqrt T + ∫ s in Ioi T, ψ s)) :=
  exists_wassersteinEDist_hawkesOakes_const_le_of_resolvent hφ hφ₀ hφi hm_pos hm hφm
    (measurable_halfLineResolvent hφ) (fun x _ ↦ halfLineResolvent_nonneg φ x)
    (integrableOn_halfLineResolvent_Ici hφ hφ₀ hφi hm) (ae_halfLineResolvent_eq hφ hφ₀ hφi hm) hμ₀

end HomogeneousWasserstein

/-! ### 4. Concrete Exponential-Kernel Hawkes–Oakes Witness -/

section ExponentialWitness

/-- Concrete active witness for `exists_wassersteinEDist_hawkesOakes_const_le_of_resolvent`: for
baseline `μ₀ = 1` and exponential reproduction kernel `φ(t) = (1 / 2) * exp (-t)` (with resolvent
`ψ(t) = (1 / 2) * exp (-t / 2)` and limiting variance `σ² = 2`), there exists `C > 0` such that
for all `T > 0`, the `1`-Wasserstein distance to `N(0, 2)` is bounded by
`ENNReal.ofReal (C * (1 / √T + exp (-T / 2)))`. -/
theorem exists_wassersteinEDist_hawkesOakes_half_exp_le :
    let φ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.exp (-t)
    ∃ C > 0, ∀ {T : ℝ}, 0 < T →
      let P := hawkesOakesLaw (fun _ ↦ (1 : ℝ)) φ
      let mean := ∫ ξ, hawkesOakesIntegratedIntensity (fun _ ↦ (1 : ℝ)) φ T ξ ∂P
      TauCeti.wassersteinEDist 1
          (P.map fun ξ ↦
            (hawkesOakesIntegratedIntensity (fun _ ↦ (1 : ℝ)) φ T ξ - mean) / Real.sqrt T)
          (gaussianReal 0 2) ≤
        ENNReal.ofReal (C * (1 / Real.sqrt T + Real.exp (-(1 / 2) * T))) := by
  intro φ
  let ψ : ℝ → ℝ := fun t ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2) * t)
  have hφ : Measurable φ := by fun_prop
  have hφ₀ : ∀ t ≥ 0, 0 ≤ φ t := fun _ _ ↦ by positivity
  have hexp_i : IntegrableOn (fun x : ℝ ↦ Real.exp (-x)) (Ici 0) :=
    (integrableOn_exp_neg_Ioi 0).congr_set_ae Ioi_ae_eq_Ici.symm
  have hφi : IntegrableOn φ (Ici 0) := hexp_i.const_mul (1 / 2 : ℝ)
  have hm_eq : ∫ t in Ici 0, φ t = 1 / 2 := by
    dsimp only [φ]
    rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici, integral_const_mul,
      integral_exp_neg_Ioi_zero, mul_one]
  have hm_pos : 0 < ∫ t in Ici 0, φ t := by linarith
  have hm : ∫ t in Ici 0, φ t < 1 := by linarith
  have hφm : IntegrableOn (fun t ↦ t * φ t) (Ici 0) := by
    have hexp_m : Measurable fun y : ℝ ↦ Real.exp (-y) := by fun_prop
    have hexp_nn : ∀ y ≥ (0 : ℝ), 0 ≤ Real.exp (-y) := fun _ _ ↦ (Real.exp_pos _).le
    have hconv_exp : ∀ x ≥ 0,
        halfLineConv (fun y ↦ Real.exp (-y)) (fun y ↦ Real.exp (-y)) x = x * Real.exp (-x) :=
      fun x hx ↦ by
        rw [halfLineConv_apply, setIntegral_congr_fun measurableSet_Icc
            (g := fun _ ↦ Real.exp (-x)) fun y _ ↦ by rw [← Real.exp_add]; congr 1; ring,
          setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc, sub_zero,
          ENNReal.toReal_ofReal hx]
    have hm_int1 : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-t)) (Ici 0) :=
      (integrableOn_halfLineConv_Ici hexp_m hexp_m hexp_nn hexp_nn hexp_i hexp_i).congr_fun
        hconv_exp measurableSet_Ici
    exact IntegrableOn.congr_fun (hm_int1.const_mul (1 / 2 : ℝ))
      (fun t _ ↦ by dsimp only [φ]; ring) measurableSet_Ici
  have hψ : Measurable ψ := by fun_prop
  have hψ₀ : ∀ x ≥ 0, 0 ≤ ψ x := fun _ _ ↦ by positivity
  have hψi : IntegrableOn ψ (Ici 0) :=
    ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).congr_set_ae
      Ioi_ae_eq_Ici.symm).const_mul (1 / 2 : ℝ)
  obtain ⟨_, hσ_sq, C, hC, hbd⟩ := exists_wassersteinEDist_hawkesOakes_const_le_of_resolvent
    hφ hφ₀ hφi hm_pos hm hφm hψ hψ₀ hψi isHalfLineVolterraResolvent_half_exp.ae_eq zero_lt_one
  refine ⟨C, hC, fun {T} hT ↦ ?_⟩
  have htail_ψ : ∫ s in Ioi T, ψ s = Real.exp (-(1 / 2) * T) := by
    dsimp only [ψ]
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) T]
    ring
  have hvar2 : (⟨(Real.sqrt ((1 / (1 - ∫ t in Ici 0, φ t)) * (∫ x in Ici 0, ψ x) ^ 2)) ^ 2,
      sq_nonneg _⟩ : ℝ≥0) = 2 := by
    ext
    change (Real.sqrt ((1 / (1 - ∫ t in Ici 0, φ t)) * (∫ x in Ici 0, ψ x) ^ 2)) ^ 2 = 2
    rw [hσ_sq, hm_eq]
    norm_num
  have hgauss_eq : gaussianReal 0
      ⟨(Real.sqrt ((1 / (1 - ∫ t in Ici 0, φ t)) * (∫ x in Ici 0, ψ x) ^ 2)) ^ 2, sq_nonneg _⟩ =
        gaussianReal 0 2 :=
    congrArg (gaussianReal 0) hvar2
  have hbdT := hbd hT
  rwa [hgauss_eq, htail_ψ] at hbdT

end ExponentialWitness

end ProbabilityTheory

