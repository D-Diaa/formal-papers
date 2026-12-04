module

public import PaperLib.Probability.Coupling.PathCoupling
public import PaperLib.Probability.StatisticalMechanics.LocalSpecification
public import Mathlib.Probability.Kernel.Invariance

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Path Coupling Mixing on Finite Spaces with Integer-Valued Metrics

This module develops discrete diameter bounds, a local integer-valued metric bridge, and
quantitative total-variation mixing inequalities for Markov transition kernels satisfying
Bubley–Dyer path coupling with respect to an integer-valued graph or geodesic metric
$d : X \to X \to \mathbb{N}$ on a finite state space $X$.

Starting from an adjacency coupling inequality
$\int d(x', y')\,\mathrm{d}\gamma(x', y') \le 1 - \alpha$ for all pairs $(x, y)$ at unit
distance $d(x, y) = 1$, together with unit-step geodesic paths between arbitrary states, we equip
$X$ locally with the discrete metric `dist x y = (d x y : ℝ)`, deduce global
$(1, 1 - \alpha)$-Wasserstein contractivity via
`ProbabilityTheory.isWassersteinContractive_of_exists_isGeodesicChain_metric`, and convert the
resulting $W_1$-contraction into normalized total-variation (`ProbabilityTheory.probTvDist`)
bounds against a stationary probability measure $\pi$ via
`ProbabilityTheory.tvDist_pow_comp_le_of_isWassersteinContractive`. We also derive the
corresponding logarithmic mixing-time bound $\alpha^{-1} \log(\mathrm{diam}(X, d) / \varepsilon)$
and verify mixing below $\varepsilon = 1/4$ on a three-state path chain constructed from
`ProbabilityTheory.pathGraph3DriftKernel`.

## Main declarations

* `ProbabilityTheory.natMetricDiam`, `ProbabilityTheory.natMetricDiam_def`,
  `ProbabilityTheory.le_natMetricDiam`, `ProbabilityTheory.natMetricDiam_le`,
  `ProbabilityTheory.natMetricDiam_eq_zero_iff_subsingleton`: diameter of a finite nonempty space
  with an integer-valued distance function and its characterization of singletons.
* `ProbabilityTheory.probTvDist_pow_comp_le_of_natMetric_pathCoupling`: exponential total-variation
  distance bound $d_{\mathrm{TV}}(\kappa^T \circ_{\mathrm{m}} \pi_0, \pi) \le (1 - \alpha)^T
  \mathrm{diam}(X, d)$ from unit-distance path coupling.
* `ProbabilityTheory.probTvDist_pow_comp_le_eps_of_natMetric_pathCoupling`: logarithmic mixing-time
  bound $T \ge \alpha^{-1} \log(\mathrm{diam}(X, d) / \varepsilon) \implies
  d_{\mathrm{TV}}(\kappa^T \circ_{\mathrm{m}} \pi_0, \pi) \le \varepsilon$.
* `ProbabilityTheory.fin3PathDist`, `ProbabilityTheory.fin3PathDriftKernel`,
  `ProbabilityTheory.natMetricDiam_fin3PathDist`,
  `ProbabilityTheory.fin3PathDriftKernel_invariant_dirac_one`,
  `ProbabilityTheory.fin3PathDriftKernel_probTvDist_pow_comp_le`,
  `ProbabilityTheory.fin3PathDriftKernel_probTvDist_pow_comp_le_quarter`: explicit `Fin 3`
  non-vacuity witness built from `ProbabilityTheory.pathGraph3DriftKernel` verifying mixing below
  $\varepsilon = 1/4$ at $T \ge 5$.
-/

public section

noncomputable section

open MeasureTheory Set Filter TauCeti
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section NatMetricDiameter

/-- Diameter $\mathrm{diam}(X, d) = \max_{x, y \in X} d(x, y)$ of a nonempty finite type $X$
equipped with an integer-valued distance function $d : X \to X \to \mathbb{N}$. -/
def natMetricDiam {X : Type*} [Fintype X] [Nonempty X] (d : X → X → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty (fun p : X × X ↦ d p.1 p.2)

/-- Equational unfolding of `ProbabilityTheory.natMetricDiam`. -/
theorem natMetricDiam_def {X : Type*} [Fintype X] [Nonempty X] (d : X → X → ℕ) :
    natMetricDiam d = Finset.univ.sup' Finset.univ_nonempty (fun p : X × X ↦ d p.1 p.2) :=
  (rfl)

/-- Every pairwise distance $d(x, y)$ is bounded above by `natMetricDiam d`. -/
theorem le_natMetricDiam {X : Type*} [Fintype X] [Nonempty X] (d : X → X → ℕ) (x y : X) :
    d x y ≤ natMetricDiam d :=
  Finset.le_sup' (fun p : X × X ↦ d p.1 p.2) (Finset.mem_univ (x, y))

/-- A uniform upper bound $d(x, y) \le M$ over all pairs $x, y \in X$ yields
`natMetricDiam d ≤ M`. -/
theorem natMetricDiam_le {X : Type*} [Fintype X] [Nonempty X] {d : X → X → ℕ} {M : ℕ}
    (h : ∀ x y : X, d x y ≤ M) : natMetricDiam d ≤ M :=
  Finset.sup'_le _ _ fun p _ ↦ h p.1 p.2

/-- When $d(x, y) = 0 \iff x = y$, the diameter `natMetricDiam d` vanishes if and only if $X$ is a
subsingleton. -/
theorem natMetricDiam_eq_zero_iff_subsingleton {X : Type*} [Fintype X] [Nonempty X]
    {d : X → X → ℕ} (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) :
    natMetricDiam d = 0 ↔ Subsingleton X := by
  refine ⟨fun h0 ↦ ⟨fun x y ↦ (hd_eq x y).mp (Nat.eq_zero_of_le_zero ?_)⟩, fun _ ↦ ?_⟩
  · exact (le_natMetricDiam d x y).trans_eq h0
  · exact Nat.eq_zero_of_le_zero (natMetricDiam_le fun x y ↦
      le_of_eq ((hd_eq x y).mpr (Subsingleton.elim x y)))

end NatMetricDiameter

section LocalNatMetric

@[instance_reducible]
private def metricSpaceOfNatMetric {X : Type*} (d : X → X → ℕ)
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z) : MetricSpace X :=
  let _ : TopologicalSpace X := ⊥
  @MetricSpace.ofDistTopology X ⊥ (fun x y ↦ (d x y : ℝ))
    (fun x ↦ by simp [(hd_eq x x).mpr rfl])
    (fun x y ↦ by simp [hd_symm x y])
    (fun x y z ↦ by exact_mod_cast hd_tri x y z)
    (fun s ↦ ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ by
      have h0 : d x y = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hy)
      rwa [← (hd_eq x y).mp h0]⟩, fun _ ↦ trivial⟩)
    (fun x y h ↦ (hd_eq x y).mp (by exact_mod_cast h))

private lemma dist_metricSpaceOfNatMetric {X : Type*} (d : X → X → ℕ)
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z) (x y : X) :
    let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
    dist x y = (d x y : ℝ) := rfl

private lemma edist_metricSpaceOfNatMetric {X : Type*} (d : X → X → ℕ)
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z) (x y : X) :
    let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
    edist x y = ENNReal.ofReal (d x y : ℝ) := by
  let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
  dsimp only
  rw [edist_dist, dist_metricSpaceOfNatMetric]

private lemma one_le_dist_of_natMetric_ne {X : Type*} (d : X → X → ℕ)
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z) {x y : X} (hne : x ≠ y) :
    let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
    (1 : ℝ) ≤ dist x y := by
  dsimp only
  have hpos : 0 < d x y := Nat.pos_of_ne_zero fun h0 ↦ hne ((hd_eq x y).mp h0)
  rw [dist_metricSpaceOfNatMetric]
  exact_mod_cast hpos

private lemma discreteTopology_metricSpaceOfNatMetric {X : Type*} (d : X → X → ℕ)
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z) :
    let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
    DiscreteTopology X := by
  let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
  rw [discreteTopology_iff_isOpen_singleton]
  intro x
  suffices hball : Metric.ball x (2⁻¹ : ℝ) = {x} by rw [← hball]; exact Metric.isOpen_ball
  ext y
  simp only [Metric.mem_ball, mem_singleton_iff]
  refine ⟨fun hlt ↦ by_contra fun hne ↦ ?_, fun hy ↦ by simp [hy]⟩
  have hge := one_le_dist_of_natMetric_ne d hd_eq hd_symm hd_tri hne
  dsimp only at hge
  rw [dist_metricSpaceOfNatMetric] at hlt hge
  linarith

end LocalNatMetric

section NatMetricCoupling

private lemma isWassersteinContractive_of_natMetric_pathCoupling
    {X : Type*} [Finite X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] (d : X → X → ℕ)
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z)
    (hpath : ∀ x y : X, ∃ z : Fin (d x y + 1) → X,
      z 0 = x ∧ z (Fin.last (d x y)) = y ∧ ∀ i : Fin (d x y), d (z i.castSucc) (z i.succ) = 1)
    {α : ℝ} (hα : α ≤ 1)
    (hcouple : ∀ x y : X, d x y = 1 →
      ∃ γ : Measure (X × X), IsCoupling γ (κ x) (κ y) ∧
        ∫ p : X × X, (d p.1 p.2 : ℝ) ∂γ ≤ 1 - α) :
    let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
    IsWassersteinContractive 1 ⟨1 - α, sub_nonneg.mpr hα⟩ κ := by
  let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
  let _ : StandardBorelSpace X := inferInstance
  let c : ℝ≥0 := ⟨1 - α, sub_nonneg.mpr hα⟩
  have hd_meas : Measurable fun z : X × X ↦ edist z.1 z.2 := Measurable.of_discrete
  refine isWassersteinContractive_of_exists_isGeodesicChain_metric hd_meas le_rfl
    (R := fun u v ↦ d u v = 1) (fun u v huv ↦ ?_) (fun x y ↦ ?_)
  · obtain ⟨γ, hγ, hE⟩ := hcouple u v huv
    have hprob : IsProbabilityMeasure γ :=
      ⟨by rw [← Measure.fst_univ, hγ.fst_eq, measure_univ]⟩
    have hint : Integrable (fun p : X × X ↦ (d p.1 p.2 : ℝ)) γ := Integrable.of_finite
    have hnn : 0 ≤ᵐ[γ] fun p : X × X ↦ (d p.1 p.2 : ℝ) :=
      Eventually.of_forall fun _ ↦ Nat.cast_nonneg _
    have hed_uv : edist u v = 1 := by
      rw [edist_metricSpaceOfNatMetric]; simp [huv]
    have hed_eq : (fun p : X × X ↦ edist p.1 p.2) =
        fun p : X × X ↦ ENNReal.ofReal (d p.1 p.2 : ℝ) := by
      funext p; exact edist_metricSpaceOfNatMetric d hd_eq hd_symm hd_tri p.1 p.2
    calc wassersteinEDist 1 (κ u) (κ v)
        ≤ eLpNorm (fun p : X × X ↦ edist p.1 p.2) 1 γ := wassersteinEDist_le hγ 1
      _ = ∫⁻ p : X × X, edist p.1 p.2 ∂γ := by
          rw [eLpNorm_one_eq_lintegral_eNorm hd_meas.aestronglyMeasurable]
          rfl
      _ = ENNReal.ofReal (∫ p : X × X, (d p.1 p.2 : ℝ) ∂γ) := by
          rw [hed_eq, ofReal_integral_eq_lintegral_ofReal hint hnn]
      _ ≤ ENNReal.ofReal (1 - α) := ENNReal.ofReal_le_ofReal hE
      _ = (c : ℝ≥0∞) * edist u v := by
          rw [hed_uv, mul_one, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hα)]
          rfl
  · obtain ⟨z, hz0, hzlast, hzstep⟩ := hpath x y
    refine ⟨d x y, z, isGeodesicChain_iff.mpr ⟨hz0, hzlast, hzstep, ?_⟩⟩
    have hstep : ∀ i : Fin (d x y), edist (z i.castSucc) (z i.succ) = 1 := fun i ↦ by
      rw [edist_metricSpaceOfNatMetric]; simp [hzstep i]
    simp only [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [edist_metricSpaceOfNatMetric, ENNReal.ofReal_natCast]

/-- **Total-variation path coupling mixing inequality for integer-valued metrics.** Let $\kappa$
be a Markov kernel on a nonempty finite discrete measurable space $X$ with stationary probability
measure $\pi$, and let $d : X \to X \to \mathbb{N}$ be a metric with unit-step geodesic paths
between all pairs of points. If for every pair $(x, y)$ at distance $d(x, y) = 1$ there exists a
coupling $\gamma$ of $\kappa(x, \cdot)$ and $\kappa(y, \cdot)$ satisfying
$\int d(x', y')\,\mathrm{d}\gamma(x', y') \le 1 - \alpha$ with $\alpha \le 1$, then for every
initial probability distribution $\pi_0$ and every $T \in \mathbb{N}$,
$$d_{\mathrm{TV}}(\kappa^T \circ_{\mathrm{m}} \pi_0, \pi) \le (1 - \alpha)^T
\mathrm{diam}(X, d).$$ -/
theorem probTvDist_pow_comp_le_of_natMetric_pathCoupling
    {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {d : X → X → ℕ}
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z)
    (hpath : ∀ x y : X, ∃ z : Fin (d x y + 1) → X,
      z 0 = x ∧ z (Fin.last (d x y)) = y ∧ ∀ i : Fin (d x y), d (z i.castSucc) (z i.succ) = 1)
    {α : ℝ} (hα : α ≤ 1)
    (hcouple : ∀ x y : X, d x y = 1 →
      ∃ γ : Measure (X × X), IsCoupling γ (κ x) (κ y) ∧
        ∫ p : X × X, (d p.1 p.2 : ℝ) ∂γ ≤ 1 - α)
    {π₀ : Measure X} [IsProbabilityMeasure π₀] (T : ℕ) :
    probTvDist ((κ ^ T : Kernel X X) ∘ₘ π₀) π ≤ (1 - α) ^ T * (natMetricDiam d : ℝ) := by
  let _ : MetricSpace X := metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
  let _ : DiscreteTopology X := discreteTopology_metricSpaceOfNatMetric d hd_eq hd_symm hd_tri
  let _ : OpensMeasurableSpace X := ⟨fun _ _ ↦ MeasurableSet.of_discrete⟩
  let _ : TopologicalSpace.SeparableSpace X := inferInstance
  let _ : StandardBorelSpace X := inferInstance
  let c : ℝ≥0 := ⟨1 - α, sub_nonneg.mpr hα⟩
  have hcontr : IsWassersteinContractive 1 c κ :=
    isWassersteinContractive_of_natMetric_pathCoupling d hd_eq hd_symm hd_tri hpath hα hcouple
  have htv := tvDist_pow_comp_le_of_isWassersteinContractive (X := X) (d_min := 1) zero_lt_one
    (fun _ _ hne ↦ one_le_dist_of_natMetric_ne d hd_eq hd_symm hd_tri hne) hcontr
    (fun x ↦ hasFiniteMoment_of_boundedSpace (κ x))
    (hasFiniteMoment_of_boundedSpace π₀) (hasFiniteMoment_of_boundedSpace π) T
  rw [hπ.pow_comp T, div_one] at htv
  have hc_eq : (c : ℝ) = 1 - α := rfl
  rw [hc_eq] at htv
  have hprob : probTvDist ((κ ^ T : Kernel X X) ∘ₘ π₀) π ≤
      (1 - α) ^ T * (wassersteinEDist 1 π₀ π).toReal := by
    rw [probTvDist_def]
    linarith
  have hd_meas : Measurable fun z : X × X ↦ edist z.1 z.2 := Measurable.of_discrete
  have hprod : IsCoupling (π₀.prod π) π₀ π := ⟨Measure.fst_prod, Measure.snd_prod⟩
  have hW_le : wassersteinEDist 1 π₀ π ≤ (natMetricDiam d : ℝ≥0∞) := by
    calc wassersteinEDist 1 π₀ π
        ≤ eLpNorm (fun p : X × X ↦ edist p.1 p.2) 1 (π₀.prod π) := wassersteinEDist_le hprod 1
      _ = ∫⁻ p : X × X, edist p.1 p.2 ∂(π₀.prod π) := by
          rw [eLpNorm_one_eq_lintegral_eNorm hd_meas.aestronglyMeasurable]
          rfl
      _ ≤ ∫⁻ _ : X × X, (natMetricDiam d : ℝ≥0∞) ∂(π₀.prod π) := by
          refine lintegral_mono fun p ↦ ?_
          rw [edist_metricSpaceOfNatMetric, ENNReal.ofReal_natCast]
          exact_mod_cast le_natMetricDiam d p.1 p.2
      _ = (natMetricDiam d : ℝ≥0∞) := by
          simp [lintegral_const, measure_univ]
  have hW_real : (wassersteinEDist 1 π₀ π).toReal ≤ (natMetricDiam d : ℝ) := by
    simpa [ENNReal.toReal_natCast] using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hW_le
  have hpow_nonneg : 0 ≤ (1 - α) ^ T := pow_nonneg (sub_nonneg.mpr hα) T
  exact hprob.trans (mul_le_mul_of_nonneg_left hW_real hpow_nonneg)

/-- **Logarithmic mixing-time bound from integer-metric path coupling.** Under the hypotheses of
`ProbabilityTheory.probTvDist_pow_comp_le_of_natMetric_pathCoupling` with $0 < \alpha \le 1$, for
every $\varepsilon > 0$ and every $T \in \mathbb{N}$ satisfying
$\alpha^{-1} \log(\mathrm{diam}(X, d) / \varepsilon) \le T$, one has
$d_{\mathrm{TV}}(\kappa^T \circ_{\mathrm{m}} \pi_0, \pi) \le \varepsilon$. -/
theorem probTvDist_pow_comp_le_eps_of_natMetric_pathCoupling
    {X : Type*} [Fintype X] [Nonempty X] [MeasurableSpace X] [DiscreteMeasurableSpace X]
    {κ : Kernel X X} [IsMarkovKernel κ] {π : Measure X} [IsProbabilityMeasure π]
    (hπ : κ.Invariant π) {d : X → X → ℕ}
    (hd_eq : ∀ x y : X, d x y = 0 ↔ x = y) (hd_symm : ∀ x y : X, d x y = d y x)
    (hd_tri : ∀ x y z : X, d x z ≤ d x y + d y z)
    (hpath : ∀ x y : X, ∃ z : Fin (d x y + 1) → X,
      z 0 = x ∧ z (Fin.last (d x y)) = y ∧ ∀ i : Fin (d x y), d (z i.castSucc) (z i.succ) = 1)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1)
    (hcouple : ∀ x y : X, d x y = 1 →
      ∃ γ : Measure (X × X), IsCoupling γ (κ x) (κ y) ∧
        ∫ p : X × X, (d p.1 p.2 : ℝ) ∂γ ≤ 1 - α)
    {π₀ : Measure X} [IsProbabilityMeasure π₀] {ε : ℝ} (hε : 0 < ε) {T : ℕ}
    (hT : α⁻¹ * Real.log ((natMetricDiam d : ℝ) / ε) ≤ (T : ℝ)) :
    probTvDist ((κ ^ T : Kernel X X) ∘ₘ π₀) π ≤ ε := by
  have hmain := probTvDist_pow_comp_le_of_natMetric_pathCoupling hπ hd_eq hd_symm hd_tri hpath hα₁
    hcouple (π₀ := π₀) T
  by_cases hdiam : natMetricDiam d = 0
  · rw [hdiam, Nat.cast_zero, mul_zero] at hmain
    exact hmain.trans hε.le
  · have hdiam_pos : (0 : ℝ) < (natMetricDiam d : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdiam)
    have hlog_le : Real.log ((natMetricDiam d : ℝ) / ε) ≤ α * (T : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left hT hα₀.le
      rwa [← mul_assoc, mul_inv_cancel₀ hα₀.ne', one_mul] at hmul
    have hexp_ge : (natMetricDiam d : ℝ) / ε ≤ Real.exp (α * (T : ℝ)) := by
      have hexp := Real.exp_le_exp.mpr hlog_le
      rwa [Real.exp_log (div_pos hdiam_pos hε)] at hexp
    have hstep : 1 - α ≤ Real.exp (-α) := by
      simpa [sub_eq_neg_add] using Real.add_one_le_exp (-α)
    have hpow : (1 - α) ^ T ≤ Real.exp (-(α * (T : ℝ))) := by
      calc (1 - α) ^ T
          ≤ (Real.exp (-α)) ^ T := pow_le_pow_left₀ (sub_nonneg.mpr hα₁) hstep T
        _ = Real.exp ((T : ℝ) * (-α)) := (Real.exp_nat_mul (-α) T).symm
        _ = Real.exp (-(α * (T : ℝ))) := by ring_nf
    have hprod_le : Real.exp (-(α * (T : ℝ))) * (natMetricDiam d : ℝ) ≤ ε := by
      rw [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos (α * (T : ℝ)))]
      calc (natMetricDiam d : ℝ)
          = ((natMetricDiam d : ℝ) / ε) * ε := by field_simp
        _ ≤ Real.exp (α * (T : ℝ)) * ε := mul_le_mul_of_nonneg_right hexp_ge hε.le
    calc probTvDist ((κ ^ T : Kernel X X) ∘ₘ π₀) π
        ≤ (1 - α) ^ T * (natMetricDiam d : ℝ) := hmain
      _ ≤ Real.exp (-(α * (T : ℝ))) * (natMetricDiam d : ℝ) :=
          mul_le_mul_of_nonneg_right hpow hdiam_pos.le
      _ ≤ ε := hprod_le

end NatMetricCoupling

section Fin3Witness

/-- Path metric $d(i, j) = |i - j|$ on `Fin 3`. -/
def fin3PathDist (i j : Fin 3) : ℕ := Int.natAbs ((i : ℤ) - (j : ℤ))

/-- Equational unfolding of `ProbabilityTheory.fin3PathDist`. -/
theorem fin3PathDist_def :
    fin3PathDist = fun i j : Fin 3 ↦ Int.natAbs ((i : ℤ) - (j : ℤ)) := (rfl)

/-- Evaluation formula for `ProbabilityTheory.fin3PathDist`. -/
@[simp, grind =] theorem fin3PathDist_apply (i j : Fin 3) :
    fin3PathDist i j = Int.natAbs ((i : ℤ) - (j : ℤ)) := (rfl)

/-- The diameter of `(Fin 3, fin3PathDist)` is $2$. -/
theorem natMetricDiam_fin3PathDist : natMetricDiam fin3PathDist = 2 := by
  refine le_antisymm (natMetricDiam_le fun i j ↦ ?_) ?_
  · fin_cases i <;> fin_cases j <;> decide
  · simpa using le_natMetricDiam fin3PathDist 0 2

/-- Three-state drift-toward-center Markov kernel on `Fin 3` obtained by transporting
`ProbabilityTheory.pathGraph3DriftKernel` along `SimpleGraph.WithGraphDist.ofVert` and
`SimpleGraph.WithGraphDist.toVert`. -/
def fin3PathDriftKernel : Kernel (Fin 3) (Fin 3) :=
  (pathGraph3DriftKernel.map SimpleGraph.WithGraphDist.toVert).comap
    SimpleGraph.WithGraphDist.ofVert Measurable.of_discrete

/-- Equational unfolding of `ProbabilityTheory.fin3PathDriftKernel`. -/
theorem fin3PathDriftKernel_def :
    fin3PathDriftKernel =
      (pathGraph3DriftKernel.map SimpleGraph.WithGraphDist.toVert).comap
        SimpleGraph.WithGraphDist.ofVert Measurable.of_discrete := (rfl)

/-- Pointwise evaluation of `ProbabilityTheory.fin3PathDriftKernel`. -/
@[simp, grind =] theorem fin3PathDriftKernel_apply (i : Fin 3) :
    fin3PathDriftKernel i =
      (pathGraph3DriftKernel (.ofVert i)).map SimpleGraph.WithGraphDist.toVert := by
  rw [fin3PathDriftKernel_def, Kernel.comap_apply _ Measurable.of_discrete i,
    Kernel.map_apply _ Measurable.of_discrete]

/-- `ProbabilityTheory.fin3PathDriftKernel` is a Markov kernel on `Fin 3`. -/
scoped instance instIsMarkovKernelFin3PathDriftKernel : IsMarkovKernel fin3PathDriftKernel := by
  rw [fin3PathDriftKernel_def]
  have _ : IsMarkovKernel (pathGraph3DriftKernel.map SimpleGraph.WithGraphDist.toVert) :=
    Kernel.IsMarkovKernel.map _ Measurable.of_discrete
  exact Kernel.IsMarkovKernel.comap _ Measurable.of_discrete

/-- The Dirac measure $\delta_1$ at the center vertex `1 : Fin 3` is stationary for
`ProbabilityTheory.fin3PathDriftKernel`. -/
theorem fin3PathDriftKernel_invariant_dirac_one :
    fin3PathDriftKernel.Invariant (Measure.dirac (1 : Fin 3)) := by
  rw [Kernel.Invariant, Measure.dirac_bind (Kernel.measurable fin3PathDriftKernel) 1,
    fin3PathDriftKernel_apply, pathGraph3DriftKernel_ofVert_one]
  simp only [Measure.map_dirac]

private lemma fin3PathDist_eq_zero_iff (i j : Fin 3) : fin3PathDist i j = 0 ↔ i = j := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin3PathDist_symm (i j : Fin 3) : fin3PathDist i j = fin3PathDist j i := by
  fin_cases i <;> fin_cases j <;> decide

private lemma fin3PathDist_tri (i j k : Fin 3) :
    fin3PathDist i k ≤ fin3PathDist i j + fin3PathDist j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> decide

private lemma fin3PathDist_geodesic (i j : Fin 3) :
    ∃ z : Fin (fin3PathDist i j + 1) → Fin 3,
      z 0 = i ∧ z (Fin.last (fin3PathDist i j)) = j ∧
        ∀ k : Fin (fin3PathDist i j), fin3PathDist (z k.castSucc) (z k.succ) = 1 := by
  fin_cases i <;> fin_cases j
  · exact ⟨![0], rfl, rfl, fun k ↦ Fin.elim0 k⟩
  · exact ⟨![0, 1], rfl, rfl, fun k ↦ by fin_cases k; rfl⟩
  · exact ⟨![0, 1, 2], rfl, rfl, fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨![1, 0], rfl, rfl, fun k ↦ by fin_cases k; rfl⟩
  · exact ⟨![1], rfl, rfl, fun k ↦ Fin.elim0 k⟩
  · exact ⟨![1, 2], rfl, rfl, fun k ↦ by fin_cases k; rfl⟩
  · exact ⟨![2, 1, 0], rfl, rfl, fun k ↦ by fin_cases k <;> rfl⟩
  · exact ⟨![2, 1], rfl, rfl, fun k ↦ by fin_cases k; rfl⟩
  · exact ⟨![2], rfl, rfl, fun k ↦ Fin.elim0 k⟩

private lemma fin3PathDriftKernel_couple_step (i j : Fin 3) (hij : fin3PathDist i j = 1) :
    ∃ γ : Measure (Fin 3 × Fin 3),
      IsCoupling γ (fin3PathDriftKernel i) (fin3PathDriftKernel j) ∧
        ∫ p : Fin 3 × Fin 3, (fin3PathDist p.1 p.2 : ℝ) ∂γ ≤ 1 - (2⁻¹ : ℝ) := by
  refine ⟨(fin3PathDriftKernel i).prod (fin3PathDriftKernel j),
    ⟨Measure.fst_prod, Measure.snd_prod⟩, ?_⟩
  have hprod_int :
      ∫ p : Fin 3 × Fin 3, (fin3PathDist p.1 p.2 : ℝ) ∂
        ((fin3PathDriftKernel i).prod (fin3PathDriftKernel j)) =
      ∑ a : Fin 3, ∑ b : Fin 3,
        ((fin3PathDriftKernel i).real {a} * (fin3PathDriftKernel j).real {b}) *
          (fin3PathDist a b : ℝ) := by
    rw [integral_fintype Integrable.of_finite, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Set.singleton_prod_singleton, measureReal_def, Measure.prod_prod, ENNReal.toReal_mul,
      ← measureReal_def, ← measureReal_def, smul_eq_mul]
  rw [hprod_int]
  have h0 : fin3PathDriftKernel 0 = (2⁻¹ : ℝ≥0∞) • Measure.dirac 0 +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 := by
    rw [fin3PathDriftKernel_apply, pathGraph3DriftKernel_ofVert_zero,
      Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_dirac, Measure.map_dirac]
  have h1 : fin3PathDriftKernel 1 = Measure.dirac 1 := by
    rw [fin3PathDriftKernel_apply, pathGraph3DriftKernel_ofVert_one, Measure.map_dirac]
  have h2 : fin3PathDriftKernel 2 = (2⁻¹ : ℝ≥0∞) • Measure.dirac 1 +
      (2⁻¹ : ℝ≥0∞) • Measure.dirac 2 := by
    rw [fin3PathDriftKernel_apply, pathGraph3DriftKernel_ofVert_two,
      Measure.map_add _ _ Measurable.of_discrete,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_smul _ Measurable.of_discrete.aemeasurable,
      Measure.map_dirac, Measure.map_dirac]
  fin_cases i <;> fin_cases j <;> simp only [fin3PathDist_apply] at hij ⊢
  · simp at hij
  · rw [show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
      h0, h1, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, measureReal_def]; norm_num
  · simp at hij
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl,
      h1, h0, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, measureReal_def]; norm_num
  · simp at hij
  · rw [show (⟨1, by decide⟩ : Fin 3) = 1 from rfl, show (⟨2, by decide⟩ : Fin 3) = 2 from rfl,
      h1, h2, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, measureReal_def]; norm_num
  · simp at hij
  · rw [show (⟨2, by decide⟩ : Fin 3) = 2 from rfl, show (⟨1, by decide⟩ : Fin 3) = 1 from rfl,
      h2, h1, Fin.sum_univ_three]
    simp [Fin.sum_univ_three, measureReal_def]; norm_num
  · simp at hij

/-- Quantitative exponential total-variation mixing bound for `fin3PathDriftKernel` on `Fin 3`. -/
theorem fin3PathDriftKernel_probTvDist_pow_comp_le (π₀ : Measure (Fin 3))
    [IsProbabilityMeasure π₀] (T : ℕ) :
    probTvDist ((fin3PathDriftKernel ^ T : Kernel (Fin 3) (Fin 3)) ∘ₘ π₀) (Measure.dirac 1) ≤
      (2⁻¹ : ℝ) ^ T * 2 := by
  have hbound := probTvDist_pow_comp_le_of_natMetric_pathCoupling
    fin3PathDriftKernel_invariant_dirac_one fin3PathDist_eq_zero_iff fin3PathDist_symm
    fin3PathDist_tri fin3PathDist_geodesic (α := 2⁻¹) (by norm_num)
    fin3PathDriftKernel_couple_step (π₀ := π₀) T
  simpa [natMetricDiam_fin3PathDist, show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num] using hbound

/-- Explicit mixing-time witness for `fin3PathDriftKernel` on `Fin 3`: for every initial
probability measure $\pi_0$ and every $T \ge 5$, the normalized total-variation distance to
$\delta_1$ drops below $\varepsilon = 1/4$. -/
theorem fin3PathDriftKernel_probTvDist_pow_comp_le_quarter (π₀ : Measure (Fin 3))
    [IsProbabilityMeasure π₀] {T : ℕ} (hT : 5 ≤ T) :
    probTvDist ((fin3PathDriftKernel ^ T : Kernel (Fin 3) (Fin 3)) ∘ₘ π₀) (Measure.dirac 1) ≤
      1 / 4 := by
  have hlog : (2⁻¹ : ℝ)⁻¹ * Real.log ((natMetricDiam fin3PathDist : ℝ) / (1 / 4)) ≤ (T : ℝ) := by
    have hexp5 : (64 : ℝ) ≤ Real.exp 5 := by
      have hs := Real.sum_le_exp_of_nonneg (x := (5 : ℝ)) (by norm_num) 5
      have hval : ∑ i ∈ Finset.range 5, (5 : ℝ) ^ i / (i.factorial : ℝ) = 1569 / 24 := by
        norm_num [Finset.sum_range_succ, Nat.factorial]
      linarith
    have hlog64 : Real.log 64 ≤ 5 := by
      have h := Real.log_le_log (by norm_num) hexp5
      rwa [Real.log_exp] at h
    have hrew : (2⁻¹ : ℝ)⁻¹ * Real.log ((natMetricDiam fin3PathDist : ℝ) / (1 / 4)) =
        Real.log 64 := by
      rw [natMetricDiam_fin3PathDist]
      norm_num
      rw [show (2 : ℝ) * Real.log 8 = Real.log (8 ^ 2) from (Real.log_pow 8 2).symm]
      norm_num
    have h5T : (5 : ℝ) ≤ (T : ℝ) := by exact_mod_cast hT
    linarith
  exact probTvDist_pow_comp_le_eps_of_natMetric_pathCoupling
    fin3PathDriftKernel_invariant_dirac_one fin3PathDist_eq_zero_iff fin3PathDist_symm
    fin3PathDist_tri fin3PathDist_geodesic (α := 2⁻¹) (by norm_num) (by norm_num)
    fin3PathDriftKernel_couple_step (π₀ := π₀) (ε := 1 / 4) (by norm_num) hlog

end Fin3Witness

end ProbabilityTheory

end
