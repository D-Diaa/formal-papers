/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.FixedPoint.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Topology.CompactOpen
import PaperLib.Topology.FixedPoint.FanGlicksberg

/-!
# Continuous Games, Bilinear Weak-$*$ Expectations, and Glicksberg's Equilibrium Theorem

This module develops measure-theoretic two-player strategic games over compact Hausdorff strategy
spaces, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

- **Bilinear expectations on product probability spaces** (`PaperLib.GameTheory.bilinearIntegral`):
  iterated integration $I_f(\mu_1, \mu_2) = \int_{\Omega_2} \int_{\Omega_1} f(x, y)\,
  \mathrm{d}\mu_1(x)\,\mathrm{d}\mu_2(y)$ on `ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂`,
  uniform bounds, Dirac evaluation, mixture affinity, and joint weak-$*$ continuity
  (`PaperLib.GameTheory.continuous_bilinearIntegral`) via compact-open currying and finite covers.
- **Product weak-$*$ fixed-point transfer** (`PaperLib.GameTheory.prodToWeakDualBCF`,
  `PaperLib.GameTheory.exists_isKakutaniFixedPtOn_prod_probabilityMeasure`): continuous,
  injective, mixture-affine embedding of `ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂` into
  `WeakDual ℝ (Ω₁ →ᵇ ℝ) × WeakDual ℝ (Ω₂ →ᵇ ℝ)` and the resulting Kakutani–Fan–Glicksberg
  fixed-point theorem on products of weakly compact mixture-convex sets.
- **Glicksberg's continuous mixed-strategy Nash equilibrium theorem**
  (`PaperLib.GameTheory.IsContinuousMixedNashEquilibrium`,
  `PaperLib.GameTheory.continuousMixedBestResponse`,
  `PaperLib.GameTheory.exists_isContinuousMixedNashEquilibrium`,
  `PaperLib.GameTheory.isCompact_setOf_isContinuousMixedNashEquilibrium`): existence and weak-$*$
  compactness of mixed-strategy Nash equilibria for two-player continuous games on nonempty compact
  Hausdorff Borel spaces admitting outer approximation of closed sets.

## Main definitions

- `PaperLib.GameTheory.bilinearIntegral`: iterated expectation functional on
  `ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂`.
- `PaperLib.GameTheory.mixProbabilityMeasure`: convex mixture $a \mu_1 + b \mu_2$ in
  `ProbabilityMeasure Ω`.
- `PaperLib.GameTheory.prodToWeakDualBCF`: weak-$*$ embedding of
  `ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂` into
  `WeakDual ℝ (Ω₁ →ᵇ ℝ) × WeakDual ℝ (Ω₂ →ᵇ ℝ)`.
- `PaperLib.GameTheory.continuousMixedBestResponse₁`,
  `PaperLib.GameTheory.continuousMixedBestResponse₂`,
  `PaperLib.GameTheory.continuousMixedBestResponse`: unilateral and joint mixed-strategy
  best-response correspondences.
- `PaperLib.GameTheory.IsContinuousMixedNashEquilibrium`: mixed-strategy Nash equilibrium
  predicate for continuous two-player games.

## Main results

- `PaperLib.GameTheory.bilinearIntegral_dirac`, `PaperLib.GameTheory.abs_bilinearIntegral_le`,
  `PaperLib.GameTheory.bilinearIntegral_mix_left`,
  `PaperLib.GameTheory.bilinearIntegral_mix_right`,
  `PaperLib.GameTheory.continuous_bilinearIntegral`: Dirac evaluation, uniform bounds, mixture
  affinity, and joint weak-$*$ continuity of bilinear expectations.
- `PaperLib.GameTheory.continuous_prodToWeakDualBCF`,
  `PaperLib.GameTheory.injective_prodToWeakDualBCF`,
  `PaperLib.GameTheory.convex_image_prodToWeakDualBCF`,
  `PaperLib.GameTheory.exists_isKakutaniFixedPtOn_prod_probabilityMeasure`: product weak-$*$
  embedding properties and Kakutani–Fan–Glicksberg fixed-point theorem on products of
  `ProbabilityMeasure` spaces.
- `PaperLib.GameTheory.isContinuousMixedNashEquilibrium_iff_mem_bestResponse`,
  `PaperLib.GameTheory.exists_isContinuousMixedNashEquilibrium`,
  `PaperLib.GameTheory.isCompact_setOf_isContinuousMixedNashEquilibrium`: fixed-point
  characterization, Glicksberg's existence theorem, and weak-$*$ compactness of the Nash
  equilibrium set.

## References

- I. L. Glicksberg, *A further generalization of the Kakutani fixed theorem, with application to
  Nash equilibrium points*, Proc. Amer. Math. Soc. **3** (1952), 170–174,
  `doi:10.1090/s0002-9939-1952-0046638-5`.
- S. Kakutani, *A generalization of Brouwer's fixed point theorem*, Duke Math. J. **8** (1941),
  457–459, `doi:10.1215/s0012-7094-41-00838-4`.
- M. Sion, *On general minimax theorems*, Pacific J. Math. **8** (1958), 171–176,
  `doi:10.2140/pjm.1958.8.171`.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., John Wiley & Sons, 1999,
  `ISBN 0-471-19745-9`, `doi:10.1002/9780470316962`.
- C. D. Aliprantis and K. C. Border, *Infinite Dimensional Analysis: A Hitchhiker's Guide*, 3rd
  ed., Springer, 2006/2014, `doi:10.1007/978-3-662-03961-8`.

## Tags

game theory, continuous game, Glicksberg theorem, Nash equilibrium, weak-star topology,
probability measure
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped BoundedContinuousFunction ENNReal NNReal

namespace PaperLib.GameTheory

section BilinearIntegral

variable {Ω₁ Ω₂ : Type*}

/-- Iterated expectation $I_f(\mu_1, \mu_2) = \int_{\Omega_2} \bigl(\int_{\Omega_1} f(x, y)\,
\mathrm{d}\mu_1(x)\bigr)\,\mathrm{d}\mu_2(y)$ of a real-valued payoff function $f$ against a pair
of probability measures $(\mu_1, \mu_2) \in \mathcal{P}(\Omega_1) \times \mathcal{P}(\Omega_2)$. -/
noncomputable def bilinearIntegral [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (f : Ω₁ × Ω₂ → ℝ) (p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) : ℝ :=
  ∫ y, (∫ x, f (x, y) ∂(p.1 : Measure Ω₁)) ∂(p.2 : Measure Ω₂)

/-- Pointwise evaluation formula for `PaperLib.GameTheory.bilinearIntegral`. -/
@[grind =]
lemma bilinearIntegral_apply [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (f : Ω₁ × Ω₂ → ℝ) (μ₁ : ProbabilityMeasure Ω₁) (μ₂ : ProbabilityMeasure Ω₂) :
    bilinearIntegral f (μ₁, μ₂) =
      ∫ y, (∫ x, f (x, y) ∂(μ₁ : Measure Ω₁)) ∂(μ₂ : Measure Ω₂) := by
  rfl

/-- Evaluation of `PaperLib.GameTheory.bilinearIntegral` on Dirac point masses yields $f(x_0, y_0)$
whenever $f$ is measurable. -/
lemma bilinearIntegral_dirac [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {f : Ω₁ × Ω₂ → ℝ} (hf : Measurable f) (x₀ : Ω₁) (y₀ : Ω₂) :
    bilinearIntegral f (⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩,
      ⟨Measure.dirac y₀, Measure.dirac.isProbabilityMeasure⟩) = f (x₀, y₀) := by
  have hx : ∀ y, StronglyMeasurable (fun x ↦ f (x, y)) :=
    fun y ↦ (hf.comp (measurable_id.prodMk measurable_const)).stronglyMeasurable
  have hfun : (fun y ↦ ∫ x, f (x, y) ∂Measure.dirac x₀) = fun y ↦ f (x₀, y) := by
    ext y
    exact integral_dirac' _ x₀ (hx y)
  have hy : StronglyMeasurable (fun y ↦ ∫ x, f (x, y) ∂Measure.dirac x₀) := by
    rw [hfun]
    exact (hf.comp (measurable_const.prodMk measurable_id)).stronglyMeasurable
  unfold bilinearIntegral
  change ∫ y, (∫ x, f (x, y) ∂Measure.dirac x₀) ∂Measure.dirac y₀ = f (x₀, y₀)
  rw [integral_dirac' _ y₀ hy, integral_dirac' _ x₀ (hx y₀)]

/-- Uniform bound on `PaperLib.GameTheory.bilinearIntegral`: if $|f(x, y)| \le C$ everywhere,
then $|I_f(\mu_1, \mu_2)| \le C$. -/
theorem abs_bilinearIntegral_le [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {f : Ω₁ × Ω₂ → ℝ} {C : ℝ}
    (hbound : ∀ x y, |f (x, y)| ≤ C) (p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) :
    |bilinearIntegral f p| ≤ C := by
  have hinner : ∀ y, |∫ x, f (x, y) ∂(p.1 : Measure Ω₁)| ≤ C := fun y ↦ by
    have hle := norm_integral_le_of_norm_le_const (μ := (p.1 : Measure Ω₁)) (C := C)
      (Eventually.of_forall fun x ↦ (Real.norm_eq_abs _).trans_le (hbound x y))
    simpa [Real.norm_eq_abs] using hle
  have houter := norm_integral_le_of_norm_le_const (μ := (p.2 : Measure Ω₂)) (C := C)
    (Eventually.of_forall fun y ↦ (Real.norm_eq_abs _).trans_le (hinner y))
  simpa [bilinearIntegral, Real.norm_eq_abs] using houter

private lemma integrable_of_continuous {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    {g : Ω → ℝ} (hg : Continuous g) : Integrable g (μ : Measure Ω) := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn (f := g) hg.continuousOn
  exact Integrable.of_bound hg.aestronglyMeasurable C
    (Eventually.of_forall fun x ↦ hC x (Set.mem_univ x))

private lemma abs_integral_sub_le_dist {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : ProbabilityMeasure Ω)
    (h₁ h₂ : C(Ω, ℝ)) :
    |∫ x, h₁ x ∂(μ : Measure Ω) - ∫ x, h₂ x ∂(μ : Measure Ω)| ≤ dist h₁ h₂ := by
  rw [← integral_sub (integrable_of_continuous μ h₁.continuous)
    (integrable_of_continuous μ h₂.continuous)]
  have hle := norm_integral_le_of_norm_le_const (μ := (μ : Measure Ω))
    (f := fun x ↦ h₁ x - h₂ x) (C := dist h₁ h₂)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, ← Real.dist_eq]
      exact ContinuousMap.dist_apply_le_dist (f := h₁) (g := h₂) x)
  simpa [Real.norm_eq_abs] using hle

private lemma continuous_inner_integral [TopologicalSpace Ω₁] [CompactSpace Ω₁]
    [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂]
    {f : Ω₁ × Ω₂ → ℝ} (hf : Continuous f) (μ₁ : ProbabilityMeasure Ω₁) :
    Continuous (fun y : Ω₂ ↦ ∫ x, f (x, y) ∂(μ₁ : Measure Ω₁)) := by
  let F : C(Ω₂ × Ω₁, ℝ) := ⟨fun q ↦ f (q.2, q.1), hf.comp continuous_swap⟩
  let Φ : C(Ω₂, C(Ω₁, ℝ)) := ContinuousMap.curry F
  let evalInt : C(Ω₁, ℝ) → ℝ := fun h ↦ ∫ x, h x ∂(μ₁ : Measure Ω₁)
  have heval : Continuous evalInt := by
    rw [Metric.continuous_iff]
    intro h₁ ε hε
    refine ⟨ε, hε, fun h₂ hdist ↦ ?_⟩
    rw [Real.dist_eq]
    exact (abs_integral_sub_le_dist μ₁ h₂ h₁).trans_lt hdist
  exact heval.comp Φ.continuous

/-- Helper constructing the convex mixture $a \mu_1 + b \mu_2$ in `ProbabilityMeasure Ω`. -/
noncomputable def mixProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : ProbabilityMeasure Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    ProbabilityMeasure Ω :=
  ⟨ENNReal.ofReal a • (μ₁ : Measure Ω) + ENNReal.ofReal b • (μ₂ : Measure Ω), ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one, ← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]⟩⟩

/-- Underlying measure of `PaperLib.GameTheory.mixProbabilityMeasure`. -/
@[simp]
lemma toMeasure_mixProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ₁ μ₂ : ProbabilityMeasure Ω) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (mixProbabilityMeasure μ₁ μ₂ ha hb hab : Measure Ω) =
      ENNReal.ofReal a • (μ₁ : Measure Ω) + ENNReal.ofReal b • (μ₂ : Measure Ω) := by
  rfl

/-- Mixture affinity of `PaperLib.GameTheory.bilinearIntegral` in the first probability measure
when $f$ is continuous on compact spaces. -/
theorem bilinearIntegral_mix_left [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
    [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
    [OpensMeasurableSpace Ω₂] {f : Ω₁ × Ω₂ → ℝ} (hf : Continuous f)
    (μ₁ ν₁ : ProbabilityMeasure Ω₁) (μ₂ : ProbabilityMeasure Ω₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    bilinearIntegral f (mixProbabilityMeasure μ₁ ν₁ ha hb hab, μ₂) =
      a * bilinearIntegral f (μ₁, μ₂) + b * bilinearIntegral f (ν₁, μ₂) := by
  have hint : ∀ (ρ : ProbabilityMeasure Ω₁) (y : Ω₂),
      Integrable (fun x ↦ f (x, y)) (ρ : Measure Ω₁) := fun ρ y ↦
    integrable_of_continuous ρ (hf.comp (continuous_id.prodMk continuous_const))
  have hpoint : ∀ y : Ω₂,
      (∫ x, f (x, y) ∂(mixProbabilityMeasure μ₁ ν₁ ha hb hab : Measure Ω₁)) =
        a * (∫ x, f (x, y) ∂(μ₁ : Measure Ω₁)) + b * (∫ x, f (x, y) ∂(ν₁ : Measure Ω₁)) := by
    intro y
    rw [toMeasure_mixProbabilityMeasure,
      integral_add_measure ((hint μ₁ y).smul_measure ENNReal.ofReal_ne_top)
        ((hint ν₁ y).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]
  have hout : ∀ (ρ : ProbabilityMeasure Ω₁),
      Integrable (fun y ↦ ∫ x, f (x, y) ∂(ρ : Measure Ω₁)) (μ₂ : Measure Ω₂) := fun ρ ↦
    integrable_of_continuous μ₂ (continuous_inner_integral hf ρ)
  simp only [bilinearIntegral_apply, hpoint]
  rw [integral_add ((hout μ₁).const_mul a) ((hout ν₁).const_mul b),
    integral_const_mul, integral_const_mul]

/-- Mixture affinity of `PaperLib.GameTheory.bilinearIntegral` in the second probability measure
when $f$ is continuous on compact spaces. -/
theorem bilinearIntegral_mix_right [TopologicalSpace Ω₁] [CompactSpace Ω₁] [MeasurableSpace Ω₁]
    [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂] [CompactSpace Ω₂] [MeasurableSpace Ω₂]
    [OpensMeasurableSpace Ω₂] {f : Ω₁ × Ω₂ → ℝ} (hf : Continuous f)
    (μ₁ : ProbabilityMeasure Ω₁) (μ₂ ν₂ : ProbabilityMeasure Ω₂)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    bilinearIntegral f (μ₁, mixProbabilityMeasure μ₂ ν₂ ha hb hab) =
      a * bilinearIntegral f (μ₁, μ₂) + b * bilinearIntegral f (μ₁, ν₂) := by
  have hout : ∀ (ρ : ProbabilityMeasure Ω₂),
      Integrable (fun y ↦ ∫ x, f (x, y) ∂(μ₁ : Measure Ω₁)) (ρ : Measure Ω₂) := fun ρ ↦
    integrable_of_continuous ρ (continuous_inner_integral hf μ₁)
  simp only [bilinearIntegral_apply, toMeasure_mixProbabilityMeasure]
  rw [integral_add_measure ((hout μ₂).smul_measure ENNReal.ofReal_ne_top)
      ((hout ν₂).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, smul_eq_mul, smul_eq_mul]

/-- Joint weak-$*$ continuity of `PaperLib.GameTheory.bilinearIntegral` on
`ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂` for any continuous function $f : \Omega_1 \times
\Omega_2 \to \mathbb{R}$ on compact topological Borel spaces $\Omega_1, \Omega_2$. -/
@[fun_prop]
theorem continuous_bilinearIntegral [TopologicalSpace Ω₁] [CompactSpace Ω₁]
    [MeasurableSpace Ω₁] [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂] [CompactSpace Ω₂]
    [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂] {f : Ω₁ × Ω₂ → ℝ} (hf : Continuous f) :
    Continuous (bilinearIntegral f) := by
  -- Step 1: Cover the compact image of the curried map `y ↦ f (·, y)` by finite `(ε / 6)`-balls.
  rw [continuous_iff_continuousAt]
  rintro ⟨μ₁₀, μ₂₀⟩
  rw [Metric.continuousAt_iff']
  intro ε hε
  let F : C(Ω₂ × Ω₁, ℝ) := ⟨fun q ↦ f (q.2, q.1), hf.comp continuous_swap⟩
  let Φ : C(Ω₂, C(Ω₁, ℝ)) := ContinuousMap.curry F
  have hΦ_apply : ∀ y x, Φ y x = f (x, y) := fun _ _ ↦ rfl
  obtain ⟨t, ht_cov⟩ := (isCompact_range Φ.continuous).elim_finite_subcover
    (fun h : C(Ω₁, ℝ) ↦ Metric.ball h (ε / 6)) (fun _ ↦ Metric.isOpen_ball)
    (fun h _ ↦ Set.mem_iUnion.mpr ⟨h, Metric.mem_ball_self (by positivity)⟩)
  -- Step 2: Build open weak-* neighborhoods `U` of `μ₁₀` and `V` of `μ₂₀`.
  have hU_open : ∀ h ∈ t, IsOpen {μ : ProbabilityMeasure Ω₁ |
      |∫ x, h x ∂(μ : Measure Ω₁) - ∫ x, h x ∂(μ₁₀ : Measure Ω₁)| < ε / 6} := fun h _ ↦
    isOpen_lt ((ProbabilityMeasure.continuous_integral_continuousMap h).sub continuous_const).abs
      continuous_const
  let U : Set (ProbabilityMeasure Ω₁) :=
    ⋂ h ∈ t, {μ : ProbabilityMeasure Ω₁ |
      |∫ x, h x ∂(μ : Measure Ω₁) - ∫ x, h x ∂(μ₁₀ : Measure Ω₁)| < ε / 6}
  have hU_isOpen : IsOpen U := isOpen_biInter_finset hU_open
  have hμ₁₀U : μ₁₀ ∈ U := Set.mem_iInter₂.mpr fun h _ ↦ by simpa using by positivity
  let g₀ : C(Ω₂, ℝ) :=
    ⟨fun y ↦ ∫ x, Φ y x ∂(μ₁₀ : Measure Ω₁), continuous_inner_integral hf μ₁₀⟩
  let V : Set (ProbabilityMeasure Ω₂) :=
    {ν : ProbabilityMeasure Ω₂ |
      |∫ y, g₀ y ∂(ν : Measure Ω₂) - ∫ y, g₀ y ∂(μ₂₀ : Measure Ω₂)| < ε / 2}
  have hV_isOpen : IsOpen V :=
    isOpen_lt ((ProbabilityMeasure.continuous_integral_continuousMap g₀).sub continuous_const).abs
      continuous_const
  have hμ₂₀V : μ₂₀ ∈ V := by simpa [V] using by positivity
  -- Step 3: Uniformly bound the inner integral oscillation on `U`, then integrate over `V`.
  rw [_root_.eventually_nhds_iff]
  refine ⟨U ×ˢ V, ?_, hU_isOpen.prod hV_isOpen, ⟨hμ₁₀U, hμ₂₀V⟩⟩
  rintro ⟨μ₁, μ₂⟩ ⟨hμ₁U, hμ₂V⟩
  have hinner_diff : ∀ y : Ω₂,
      |(∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) - (∫ x, Φ y x ∂(μ₁₀ : Measure Ω₁))| < ε / 2 := by
    intro y
    rcases Set.mem_iUnion₂.mp (ht_cov ⟨y, rfl⟩) with ⟨h, hht, hy_ball⟩
    have hdist_h : dist (Φ y) h < ε / 6 := Metric.mem_ball.mp hy_ball
    have hμ₁_h : |∫ x, h x ∂(μ₁ : Measure Ω₁) - ∫ x, h x ∂(μ₁₀ : Measure Ω₁)| < ε / 6 :=
      Set.mem_iInter₂.mp hμ₁U h hht
    have h1 : |∫ x, Φ y x ∂(μ₁ : Measure Ω₁) - ∫ x, h x ∂(μ₁ : Measure Ω₁)| < ε / 6 :=
      (abs_integral_sub_le_dist μ₁ (Φ y) h).trans_lt hdist_h
    have h2 : |∫ x, h x ∂(μ₁₀ : Measure Ω₁) - ∫ x, Φ y x ∂(μ₁₀ : Measure Ω₁)| < ε / 6 :=
      (abs_integral_sub_le_dist μ₁₀ h (Φ y)).trans_lt (by simpa [dist_comm] using hdist_h)
    have h123 := abs_add_le
      (((∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) - (∫ x, h x ∂(μ₁ : Measure Ω₁))) +
        ((∫ x, h x ∂(μ₁ : Measure Ω₁)) - (∫ x, h x ∂(μ₁₀ : Measure Ω₁))))
      ((∫ x, h x ∂(μ₁₀ : Measure Ω₁)) - (∫ x, Φ y x ∂(μ₁₀ : Measure Ω₁)))
    have h12 := abs_add_le
      ((∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) - (∫ x, h x ∂(μ₁ : Measure Ω₁)))
      ((∫ x, h x ∂(μ₁ : Measure Ω₁)) - (∫ x, h x ∂(μ₁₀ : Measure Ω₁)))
    have hsum_eq :
        ((∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) - (∫ x, h x ∂(μ₁ : Measure Ω₁))) +
          ((∫ x, h x ∂(μ₁ : Measure Ω₁)) - (∫ x, h x ∂(μ₁₀ : Measure Ω₁))) +
          ((∫ x, h x ∂(μ₁₀ : Measure Ω₁)) - (∫ x, Φ y x ∂(μ₁₀ : Measure Ω₁))) =
          (∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) - (∫ x, Φ y x ∂(μ₁₀ : Measure Ω₁)) := by
      ring
    rw [hsum_eq] at h123
    linarith
  have hg₁_int : Integrable (fun y ↦ ∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) (μ₂ : Measure Ω₂) :=
    integrable_of_continuous μ₂ (continuous_inner_integral hf μ₁)
  have houter_diff :
      |(∫ y, (∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) ∂(μ₂ : Measure Ω₂)) -
        (∫ y, g₀ y ∂(μ₂ : Measure Ω₂))| ≤ ε / 2 := by
    rw [← integral_sub hg₁_int (integrable_of_continuous μ₂ g₀.continuous)]
    have hle := norm_integral_le_of_norm_le_const (μ := (μ₂ : Measure Ω₂))
      (f := fun y ↦ (∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) - g₀ y) (C := ε / 2)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]
        exact (hinner_diff y).le)
    simpa [Real.norm_eq_abs] using hle
  have hV_mem : |∫ y, g₀ y ∂(μ₂ : Measure Ω₂) - ∫ y, g₀ y ∂(μ₂₀ : Measure Ω₂)| < ε / 2 := hμ₂V
  rw [Real.dist_eq, bilinearIntegral_apply, bilinearIntegral_apply]
  simp only [← hΦ_apply]
  have hg₀_def : (∫ y, g₀ y ∂(μ₂₀ : Measure Ω₂)) =
      ∫ y, (∫ x, Φ y x ∂(μ₁₀ : Measure Ω₁)) ∂(μ₂₀ : Measure Ω₂) := rfl
  rw [← hg₀_def]
  calc |(∫ y, (∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) ∂(μ₂ : Measure Ω₂)) -
        (∫ y, g₀ y ∂(μ₂₀ : Measure Ω₂))|
      = |((∫ y, (∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) ∂(μ₂ : Measure Ω₂)) -
          (∫ y, g₀ y ∂(μ₂ : Measure Ω₂))) +
          ((∫ y, g₀ y ∂(μ₂ : Measure Ω₂)) - (∫ y, g₀ y ∂(μ₂₀ : Measure Ω₂)))| := by
        congr 1; ring
    _ ≤ |(∫ y, (∫ x, Φ y x ∂(μ₁ : Measure Ω₁)) ∂(μ₂ : Measure Ω₂)) -
          (∫ y, g₀ y ∂(μ₂ : Measure Ω₂))| +
          |(∫ y, g₀ y ∂(μ₂ : Measure Ω₂)) - (∫ y, g₀ y ∂(μ₂₀ : Measure Ω₂))| :=
        abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt houter_diff hV_mem
    _ = ε := add_halves ε

end BilinearIntegral

section ProductWeakDualKakutani

variable {Ω₁ Ω₂ : Type*}

/-- Product weak-$*$ embedding mapping $(\mu_1, \mu_2) \in \mathcal{P}(\Omega_1) \times
\mathcal{P}(\Omega_2)$ to $(\iota_1(\mu_1), \iota_2(\mu_2)) \in (C_b(\Omega_1; \mathbb{R})^*, w^*)
\times (C_b(\Omega_2; \mathbb{R})^*, w^*)$. -/
noncomputable def prodToWeakDualBCF [TopologicalSpace Ω₁] [MeasurableSpace Ω₁]
    [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]
    (p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) :
    WeakDual ℝ (Ω₁ →ᵇ ℝ) × WeakDual ℝ (Ω₂ →ᵇ ℝ) :=
  (p.1.toWeakDualBCF, p.2.toWeakDualBCF)

/-- Pointwise evaluation formula for `PaperLib.GameTheory.prodToWeakDualBCF`. -/
@[grind =]
lemma prodToWeakDualBCF_apply [TopologicalSpace Ω₁] [MeasurableSpace Ω₁]
    [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]
    (μ₁ : ProbabilityMeasure Ω₁) (μ₂ : ProbabilityMeasure Ω₂) :
    prodToWeakDualBCF (μ₁, μ₂) = (μ₁.toWeakDualBCF, μ₂.toWeakDualBCF) := by
  rfl

/-- Weak continuity of the product embedding `PaperLib.GameTheory.prodToWeakDualBCF`. -/
@[fun_prop]
theorem continuous_prodToWeakDualBCF [TopologicalSpace Ω₁] [MeasurableSpace Ω₁]
    [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂] :
    Continuous (prodToWeakDualBCF (Ω₁ := Ω₁) (Ω₂ := Ω₂)) :=
  (continuous_toWeakDualBCF.comp continuous_fst).prodMk
    (continuous_toWeakDualBCF.comp continuous_snd)

/-- Injectivity of `PaperLib.GameTheory.prodToWeakDualBCF` on Borel spaces admitting outer
approximation of closed sets. -/
theorem injective_prodToWeakDualBCF [TopologicalSpace Ω₁] [MeasurableSpace Ω₁]
    [HasOuterApproxClosed Ω₁] [BorelSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₂]
    [HasOuterApproxClosed Ω₂] [BorelSpace Ω₂] :
    Function.Injective (prodToWeakDualBCF (Ω₁ := Ω₁) (Ω₂ := Ω₂)) := by
  rintro ⟨μ₁, μ₂⟩ ⟨ν₁, ν₂⟩ h
  simp only [prodToWeakDualBCF_apply, Prod.mk.injEq] at h
  exact Prod.ext (injective_toWeakDualBCF h.1) (injective_toWeakDualBCF h.2)

private lemma toWeakDualBCF_eq_smul_add_smul {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω]
    [OpensMeasurableSpace Ω] {μ ν ρ : ProbabilityMeasure Ω} {a b : ℝ≥0}
    (hρ : (ρ : Measure Ω) = a • (μ : Measure Ω) + b • (ν : Measure Ω)) :
    ρ.toWeakDualBCF = (a : ℝ) • μ.toWeakDualBCF + (b : ℝ) • ν.toWeakDualBCF := by
  refine WeakDual.toStrongDual.injective ?_
  ext f
  simp only [map_add, map_smul, add_apply, smul_apply,
    WeakDual.toStrongDual_apply, ProbabilityMeasure.toWeakDualBCF_apply, smul_eq_mul, hρ]
  have hint₁ : Integrable f (a • (μ : Measure Ω)) :=
    (BoundedContinuousFunction.integrable (μ : Measure Ω) f).smul_measure ENNReal.coe_ne_top
  have hint₂ : Integrable f (b • (ν : Measure Ω)) :=
    (BoundedContinuousFunction.integrable (ν : Measure Ω) f).smul_measure ENNReal.coe_ne_top
  rw [integral_add_measure hint₁ hint₂, integral_smul_nnreal_measure, integral_smul_nnreal_measure]
  rfl

/-- Convexity of the image of any componentwise $\mathbb{R}_{\ge 0}$-measure-convex set
$S \subseteq \mathcal{P}(\Omega_1) \times \mathcal{P}(\Omega_2)$ under
`PaperLib.GameTheory.prodToWeakDualBCF`. -/
lemma convex_image_prodToWeakDualBCF [TopologicalSpace Ω₁] [MeasurableSpace Ω₁]
    [OpensMeasurableSpace Ω₁] [TopologicalSpace Ω₂] [MeasurableSpace Ω₂] [OpensMeasurableSpace Ω₂]
    {S : Set (ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂)}
    (hS : Convex ℝ≥0 (Prod.map ((↑) : ProbabilityMeasure Ω₁ → Measure Ω₁)
      ((↑) : ProbabilityMeasure Ω₂ → Measure Ω₂) '' S)) :
    Convex ℝ (prodToWeakDualBCF '' S) := by
  rintro _ ⟨⟨μ₁, μ₂⟩, hμ, rfl⟩ _ ⟨⟨ν₁, ν₂⟩, hν, rfl⟩ a b ha hb hab
  let a' : ℝ≥0 := ⟨a, ha⟩
  let b' : ℝ≥0 := ⟨b, hb⟩
  have hmem := hS ⟨(μ₁, μ₂), hμ, rfl⟩ ⟨(ν₁, ν₂), hν, rfl⟩ a'.coe_nonneg b'.coe_nonneg
    (Subtype.ext hab)
  rcases hmem with ⟨⟨ρ₁, ρ₂⟩, hρ, hρ_eq⟩
  have hρ₁ : (ρ₁ : Measure Ω₁) = a' • (μ₁ : Measure Ω₁) + b' • (ν₁ : Measure Ω₁) := by
    have h := congrArg Prod.fst hρ_eq
    simpa using h
  have hρ₂ : (ρ₂ : Measure Ω₂) = a' • (μ₂ : Measure Ω₂) + b' • (ν₂ : Measure Ω₂) := by
    have h := congrArg Prod.snd hρ_eq
    simpa using h
  refine ⟨(ρ₁, ρ₂), hρ, ?_⟩
  rw [prodToWeakDualBCF_apply, prodToWeakDualBCF_apply, prodToWeakDualBCF_apply]
  exact Prod.ext (toWeakDualBCF_eq_smul_add_smul hρ₁) (toWeakDualBCF_eq_smul_add_smul hρ₂)

/-- Product Kakutani–Fan–Glicksberg fixed-point theorem on `ProbabilityMeasure Ω₁ ×
ProbabilityMeasure Ω₂` for any correspondence $\Phi : \mathcal{P}(\Omega_1) \times
\mathcal{P}(\Omega_2) \to \mathcal{P}(\mathcal{P}(\Omega_1) \times \mathcal{P}(\Omega_2))$
having a closed graph on $K_1 \times K_2$ and nonempty values in $K_1 \times K_2$ that are convex
under componentwise measure mixtures. -/
theorem exists_isKakutaniFixedPtOn_prod_probabilityMeasure
    [TopologicalSpace Ω₁] [MeasurableSpace Ω₁] [HasOuterApproxClosed Ω₁] [BorelSpace Ω₁]
    [TopologicalSpace Ω₂] [MeasurableSpace Ω₂] [HasOuterApproxClosed Ω₂] [BorelSpace Ω₂]
    {K₁ : Set (ProbabilityMeasure Ω₁)} {K₂ : Set (ProbabilityMeasure Ω₂)}
    {Φ : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂ →
      Set (ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂)}
    (hne₁ : K₁.Nonempty) (hne₂ : K₂.Nonempty)
    (hcpt₁ : IsCompact K₁) (hcpt₂ : IsCompact K₂)
    (hconv₁ : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω₁ → Measure Ω₁) '' K₁))
    (hconv₂ : Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω₂ → Measure Ω₂) '' K₂))
    (hΦ_closed : HasClosedGraphOn (K₁ ×ˢ K₂) Φ)
    (hΦ_ne : ∀ p ∈ K₁ ×ˢ K₂, (Φ p).Nonempty)
    (hΦ_conv : ∀ p ∈ K₁ ×ˢ K₂, Convex ℝ≥0
      (Prod.map ((↑) : ProbabilityMeasure Ω₁ → Measure Ω₁)
        ((↑) : ProbabilityMeasure Ω₂ → Measure Ω₂) '' Φ p))
    (hΦ_sub : ∀ p ∈ K₁ ×ˢ K₂, Φ p ⊆ K₁ ×ˢ K₂) :
    ∃ pStar : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂,
      IsKakutaniFixedPtOn (K₁ ×ˢ K₂) Φ pStar := by
  have : LocallyConvexSpace ℝ (WeakDual ℝ (Ω₁ →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ω₁ →ᵇ ℝ)
  have : LocallyConvexSpace ℝ (WeakDual ℝ (Ω₂ →ᵇ ℝ)) := weakDual_locallyConvexSpace (Ω₂ →ᵇ ℝ)
  have hK_conv : Convex ℝ≥0
      (Prod.map ((↑) : ProbabilityMeasure Ω₁ → Measure Ω₁)
        ((↑) : ProbabilityMeasure Ω₂ → Measure Ω₂) '' (K₁ ×ˢ K₂)) := by
    rw [Set.prodMap_image_prod]
    exact hconv₁.prod hconv₂
  exact exists_isKakutaniFixedPtOn_of_continuousOn_injOn
    (hne₁.prod hne₂) (hcpt₁.prod hcpt₂)
    continuous_prodToWeakDualBCF.continuousOn injective_prodToWeakDualBCF.injOn
    (convex_image_prodToWeakDualBCF hK_conv) hΦ_closed hΦ_ne hΦ_sub
    (fun p hp ↦ convex_image_prodToWeakDualBCF (hΦ_conv p hp))

end ProductWeakDualKakutani

section GlicksbergContinuousNash

variable {Ω₁ Ω₂ : Type*}

/-- Best-response correspondence for player 1 in a continuous mixed-strategy game: given
$\mu_2 \in \mathcal{P}(\Omega_2)$, the set of probability measures $\nu_1 \in \mathcal{P}(\Omega_1)$
maximizing $I_{u_1}(\cdot, \mu_2)$. -/
noncomputable def continuousMixedBestResponse₁ [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (u₁ : Ω₁ × Ω₂ → ℝ) (μ₂ : ProbabilityMeasure Ω₂) : Set (ProbabilityMeasure Ω₁) :=
  {ν₁ : ProbabilityMeasure Ω₁ |
    ∀ η₁ : ProbabilityMeasure Ω₁, bilinearIntegral u₁ (η₁, μ₂) ≤ bilinearIntegral u₁ (ν₁, μ₂)}

/-- Membership characterization for `PaperLib.GameTheory.continuousMixedBestResponse₁`. -/
@[grind =]
lemma mem_continuousMixedBestResponse₁_iff [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₁ : Ω₁ × Ω₂ → ℝ} {μ₂ : ProbabilityMeasure Ω₂} {ν₁ : ProbabilityMeasure Ω₁} :
    ν₁ ∈ continuousMixedBestResponse₁ u₁ μ₂ ↔
      ∀ η₁ : ProbabilityMeasure Ω₁,
        bilinearIntegral u₁ (η₁, μ₂) ≤ bilinearIntegral u₁ (ν₁, μ₂) := by
  rfl

/-- Best-response correspondence for player 2 in a continuous mixed-strategy game: given
$\mu_1 \in \mathcal{P}(\Omega_1)$, the set of probability measures $\nu_2 \in \mathcal{P}(\Omega_2)$
maximizing $I_{u_2}(\mu_1, \cdot)$. -/
noncomputable def continuousMixedBestResponse₂ [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (u₂ : Ω₁ × Ω₂ → ℝ) (μ₁ : ProbabilityMeasure Ω₁) : Set (ProbabilityMeasure Ω₂) :=
  {ν₂ : ProbabilityMeasure Ω₂ |
    ∀ η₂ : ProbabilityMeasure Ω₂, bilinearIntegral u₂ (μ₁, η₂) ≤ bilinearIntegral u₂ (μ₁, ν₂)}

/-- Membership characterization for `PaperLib.GameTheory.continuousMixedBestResponse₂`. -/
@[grind =]
lemma mem_continuousMixedBestResponse₂_iff [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₂ : Ω₁ × Ω₂ → ℝ} {μ₁ : ProbabilityMeasure Ω₁} {ν₂ : ProbabilityMeasure Ω₂} :
    ν₂ ∈ continuousMixedBestResponse₂ u₂ μ₁ ↔
      ∀ η₂ : ProbabilityMeasure Ω₂,
        bilinearIntegral u₂ (μ₁, η₂) ≤ bilinearIntegral u₂ (μ₁, ν₂) := by
  rfl

/-- Joint best-response multifunction $(\mu_1, \mu_2) \mapsto \mathcal{B}_1(\mu_2) \times
\mathcal{B}_2(\mu_1)$ on $\mathcal{P}(\Omega_1) \times \mathcal{P}(\Omega_2)$. -/
noncomputable def continuousMixedBestResponse [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (u₁ u₂ : Ω₁ × Ω₂ → ℝ) (p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) :
    Set (ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) :=
  continuousMixedBestResponse₁ u₁ p.2 ×ˢ continuousMixedBestResponse₂ u₂ p.1

/-- Membership characterization for `PaperLib.GameTheory.continuousMixedBestResponse`. -/
@[grind =]
lemma mem_continuousMixedBestResponse_iff [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₁ u₂ : Ω₁ × Ω₂ → ℝ} {p q : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂} :
    q ∈ continuousMixedBestResponse u₁ u₂ p ↔
      q.1 ∈ continuousMixedBestResponse₁ u₁ p.2 ∧
        q.2 ∈ continuousMixedBestResponse₂ u₂ p.1 := by
  rfl

/-- A pair $(\mu_1^\star, \mu_2^\star) \in \mathcal{P}(\Omega_1) \times \mathcal{P}(\Omega_2)$ is a
continuous mixed-strategy Nash equilibrium for payoffs $(u_1, u_2)$ if neither player can improve
their mixed expected payoff by unilaterally switching to another Borel probability measure. -/
def IsContinuousMixedNashEquilibrium [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    (u₁ u₂ : Ω₁ × Ω₂ → ℝ) (pStar : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) : Prop :=
  (∀ η₁ : ProbabilityMeasure Ω₁,
    bilinearIntegral u₁ (η₁, pStar.2) ≤ bilinearIntegral u₁ (pStar.1, pStar.2)) ∧
  (∀ η₂ : ProbabilityMeasure Ω₂,
    bilinearIntegral u₂ (pStar.1, η₂) ≤ bilinearIntegral u₂ (pStar.1, pStar.2))

/-- Equivalence characterization for `PaperLib.GameTheory.IsContinuousMixedNashEquilibrium`. -/
@[grind =]
lemma isContinuousMixedNashEquilibrium_iff [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₁ u₂ : Ω₁ × Ω₂ → ℝ} {pStar : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂} :
    IsContinuousMixedNashEquilibrium u₁ u₂ pStar ↔
      (∀ η₁ : ProbabilityMeasure Ω₁,
        bilinearIntegral u₁ (η₁, pStar.2) ≤ bilinearIntegral u₁ (pStar.1, pStar.2)) ∧
      (∀ η₂ : ProbabilityMeasure Ω₂,
        bilinearIntegral u₂ (pStar.1, η₂) ≤ bilinearIntegral u₂ (pStar.1, pStar.2)) := by
  rfl

/-- Fixed-point characterization: $(\mu_1^\star, \mu_2^\star)$ is a continuous mixed-strategy Nash
equilibrium if and only if $(\mu_1^\star, \mu_2^\star) \in \mathcal{B}(\mu_1^\star,
\mu_2^\star)$. -/
theorem isContinuousMixedNashEquilibrium_iff_mem_bestResponse
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {u₁ u₂ : Ω₁ × Ω₂ → ℝ} {pStar : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂} :
    IsContinuousMixedNashEquilibrium u₁ u₂ pStar ↔
      pStar ∈ continuousMixedBestResponse u₁ u₂ pStar := by
  rfl

private lemma convex_image_univ_toMeasure (Ω : Type*) [MeasurableSpace Ω] :
    Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω → Measure Ω) ''
      (Set.univ : Set (ProbabilityMeasure Ω))) := by
  rintro _ ⟨μ, -, rfl⟩ _ ⟨ν, -, rfl⟩ a b _ _ hab
  have hprob : IsProbabilityMeasure (a • (μ : Measure Ω) + b • (ν : Measure Ω)) := ⟨by
    simp only [FunLike.coe_add, Pi.add_apply, Measure.coe_nnreal_smul_apply, measure_univ,
      mul_one, ← ENNReal.coe_add, hab, ENNReal.coe_one]⟩
  exact ⟨⟨a • (μ : Measure Ω) + b • (ν : Measure Ω), hprob⟩, Set.mem_univ _, rfl⟩

/-- **Glicksberg's Continuous Mixed-Strategy Nash Equilibrium Theorem**: for any two nonempty
compact Hausdorff Borel spaces $\Omega_1, \Omega_2$ admitting outer approximation of closed sets
and any continuous payoff functions $u_1, u_2 : \Omega_1 \times \Omega_2 \to \mathbb{R}$, there
exists at least one continuous mixed-strategy Nash equilibrium $(\mu_1^\star, \mu_2^\star) \in
\mathcal{P}(\Omega_1) \times \mathcal{P}(\Omega_2)$. -/
theorem exists_isContinuousMixedNashEquilibrium
    [TopologicalSpace Ω₁] [CompactSpace Ω₁] [T2Space Ω₁] [MeasurableSpace Ω₁]
    [HasOuterApproxClosed Ω₁] [BorelSpace Ω₁] [Nonempty Ω₁]
    [TopologicalSpace Ω₂] [CompactSpace Ω₂] [T2Space Ω₂] [MeasurableSpace Ω₂]
    [HasOuterApproxClosed Ω₂] [BorelSpace Ω₂] [Nonempty Ω₂]
    {u₁ u₂ : Ω₁ × Ω₂ → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) :
    ∃ pStar : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂,
      IsContinuousMixedNashEquilibrium u₁ u₂ pStar := by
  -- Step 1: Establish compactness, nonemptiness, and convexity of `𝒫(Ω₁)` and `𝒫(Ω₂)`.
  have hU₁_cont : Continuous (bilinearIntegral u₁) := continuous_bilinearIntegral hu₁
  have hU₂_cont : Continuous (bilinearIntegral u₂) := continuous_bilinearIntegral hu₂
  obtain ⟨x₁₀⟩ := ‹Nonempty Ω₁›
  obtain ⟨x₂₀⟩ := ‹Nonempty Ω₂›
  let δ₁ : ProbabilityMeasure Ω₁ := ⟨Measure.dirac x₁₀, Measure.dirac.isProbabilityMeasure⟩
  let δ₂ : ProbabilityMeasure Ω₂ := ⟨Measure.dirac x₂₀, Measure.dirac.isProbabilityMeasure⟩
  have hK₁_ne : (Set.univ : Set (ProbabilityMeasure Ω₁)).Nonempty := ⟨δ₁, Set.mem_univ _⟩
  have hK₂_ne : (Set.univ : Set (ProbabilityMeasure Ω₂)).Nonempty := ⟨δ₂, Set.mem_univ _⟩
  -- Step 2: Verify nonempty and mixture-convex fibers of both best-response correspondences.
  have hB₁_ne : ∀ p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂,
      (continuousMixedBestResponse₁ u₁ p.2).Nonempty := fun p ↦ by
    obtain ⟨ν₁, -, hmax⟩ := isCompact_univ.exists_isMaxOn hK₁_ne
      (hU₁_cont.comp (continuous_id.prodMk continuous_const)).continuousOn
    exact ⟨ν₁, fun η₁ ↦ hmax (Set.mem_univ η₁)⟩
  have hB₂_ne : ∀ p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂,
      (continuousMixedBestResponse₂ u₂ p.1).Nonempty := fun p ↦ by
    obtain ⟨ν₂, -, hmax⟩ := isCompact_univ.exists_isMaxOn hK₂_ne
      (hU₂_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
    exact ⟨ν₂, fun η₂ ↦ hmax (Set.mem_univ η₂)⟩
  have hB₁_conv : ∀ p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂,
      Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω₁ → Measure Ω₁) ''
        continuousMixedBestResponse₁ u₁ p.2) := by
    rintro ⟨μ₁, μ₂⟩ _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₁', hν₁', rfl⟩ a b _ _ hab
    have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    let ρ := mixProbabilityMeasure ν₁ ν₁' a.coe_nonneg b.coe_nonneg hab'
    have hρ_mem : ρ ∈ continuousMixedBestResponse₁ u₁ μ₂ := fun η₁ ↦ by
      rw [bilinearIntegral_mix_left hu₁ ν₁ ν₁' μ₂ a.coe_nonneg b.coe_nonneg hab']
      have h1 := mul_le_mul_of_nonneg_left (hν₁ η₁) a.coe_nonneg
      have h2 := mul_le_mul_of_nonneg_left (hν₁' η₁) b.coe_nonneg
      calc bilinearIntegral u₁ (η₁, μ₂)
          = ((a : ℝ) + (b : ℝ)) * bilinearIntegral u₁ (η₁, μ₂) := by rw [hab', one_mul]
        _ ≤ (a : ℝ) * bilinearIntegral u₁ (ν₁, μ₂) +
              (b : ℝ) * bilinearIntegral u₁ (ν₁', μ₂) := by linarith
    refine ⟨ρ, hρ_mem, ?_⟩
    ext s
    simp [ρ]
  have hB₂_conv : ∀ p : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂,
      Convex ℝ≥0 (((↑) : ProbabilityMeasure Ω₂ → Measure Ω₂) ''
        continuousMixedBestResponse₂ u₂ p.1) := by
    rintro ⟨μ₁, μ₂⟩ _ ⟨ν₂, hν₂, rfl⟩ _ ⟨ν₂', hν₂', rfl⟩ a b _ _ hab
    have hab' : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
    let ρ := mixProbabilityMeasure ν₂ ν₂' a.coe_nonneg b.coe_nonneg hab'
    have hρ_mem : ρ ∈ continuousMixedBestResponse₂ u₂ μ₁ := fun η₂ ↦ by
      rw [bilinearIntegral_mix_right hu₂ μ₁ ν₂ ν₂' a.coe_nonneg b.coe_nonneg hab']
      have h1 := mul_le_mul_of_nonneg_left (hν₂ η₂) a.coe_nonneg
      have h2 := mul_le_mul_of_nonneg_left (hν₂' η₂) b.coe_nonneg
      calc bilinearIntegral u₂ (μ₁, η₂)
          = ((a : ℝ) + (b : ℝ)) * bilinearIntegral u₂ (μ₁, η₂) := by rw [hab', one_mul]
        _ ≤ (a : ℝ) * bilinearIntegral u₂ (μ₁, ν₂) +
              (b : ℝ) * bilinearIntegral u₂ (μ₁, ν₂') := by linarith
    refine ⟨ρ, hρ_mem, ?_⟩
    ext s
    simp [ρ]
  -- Step 3: Show the joint best-response graph is closed and apply product Kakutani–Fan–Glicksberg.
  have hclosed : HasClosedGraphOn
      ((Set.univ : Set (ProbabilityMeasure Ω₁)) ×ˢ (Set.univ : Set (ProbabilityMeasure Ω₂)))
      (continuousMixedBestResponse u₁ u₂) := by
    rw [hasClosedGraphOn_iff]
    let S₁ : Set (↥((Set.univ : Set (ProbabilityMeasure Ω₁)) ×ˢ
        (Set.univ : Set (ProbabilityMeasure Ω₂))) ×
        ↥((Set.univ : Set (ProbabilityMeasure Ω₁)) ×ˢ
        (Set.univ : Set (ProbabilityMeasure Ω₂)))) :=
      ⋂ η₁ : ProbabilityMeasure Ω₁,
        {q | bilinearIntegral u₁ (η₁, (q.1 : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂).2) ≤
          bilinearIntegral u₁ ((q.2 : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂).1,
            (q.1 : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂).2)}
    let S₂ : Set (↥((Set.univ : Set (ProbabilityMeasure Ω₁)) ×ˢ
        (Set.univ : Set (ProbabilityMeasure Ω₂))) ×
        ↥((Set.univ : Set (ProbabilityMeasure Ω₁)) ×ˢ
        (Set.univ : Set (ProbabilityMeasure Ω₂)))) :=
      ⋂ η₂ : ProbabilityMeasure Ω₂,
        {q | bilinearIntegral u₂ ((q.1 : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂).1, η₂) ≤
          bilinearIntegral u₂ ((q.1 : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂).1,
            (q.2 : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂).2)}
    have hS₁ : IsClosed S₁ := isClosed_iInter fun η₁ ↦
      isClosed_le
        (hU₁_cont.comp (continuous_const.prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))
        (hU₁_cont.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_snd)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_fst))))
    have hS₂ : IsClosed S₂ := isClosed_iInter fun η₂ ↦
      isClosed_le
        (hU₂_cont.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          continuous_const))
        (hU₂_cont.comp ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))))
    have heq : correspondenceSubspaceGraph
        ((Set.univ : Set (ProbabilityMeasure Ω₁)) ×ˢ (Set.univ : Set (ProbabilityMeasure Ω₂)))
        (continuousMixedBestResponse u₁ u₂) = S₁ ∩ S₂ := by
      ext q
      simp [S₁, S₂, mem_continuousMixedBestResponse_iff, mem_continuousMixedBestResponse₁_iff,
        mem_continuousMixedBestResponse₂_iff]
    rw [heq]
    exact hS₁.inter hS₂
  obtain ⟨pStar, hpStar⟩ := exists_isKakutaniFixedPtOn_prod_probabilityMeasure
    hK₁_ne hK₂_ne isCompact_univ isCompact_univ
    (convex_image_univ_toMeasure Ω₁) (convex_image_univ_toMeasure Ω₂) hclosed
    (fun p _ ↦ (hB₁_ne p).prod (hB₂_ne p))
    (fun p _ ↦ by
      change Convex ℝ≥0
        (Prod.map ((↑) : ProbabilityMeasure Ω₁ → Measure Ω₁)
          ((↑) : ProbabilityMeasure Ω₂ → Measure Ω₂) ''
          (continuousMixedBestResponse₁ u₁ p.2 ×ˢ continuousMixedBestResponse₂ u₂ p.1))
      rw [Set.prodMap_image_prod]
      exact (hB₁_conv p).prod (hB₂_conv p))
    (fun _ _ ↦ by rw [Set.univ_prod_univ]; exact Set.subset_univ _)
  exact ⟨pStar, isContinuousMixedNashEquilibrium_iff_mem_bestResponse.mpr hpStar.mem_apply⟩

/-- Compactness of the set of continuous mixed-strategy Nash equilibria in
$\mathcal{P}(\Omega_1) \times \mathcal{P}(\Omega_2)$. -/
theorem isCompact_setOf_isContinuousMixedNashEquilibrium
    [TopologicalSpace Ω₁] [CompactSpace Ω₁] [T2Space Ω₁] [MeasurableSpace Ω₁]
    [BorelSpace Ω₁] [TopologicalSpace Ω₂] [CompactSpace Ω₂] [T2Space Ω₂]
    [MeasurableSpace Ω₂] [BorelSpace Ω₂]
    {u₁ u₂ : Ω₁ × Ω₂ → ℝ} (hu₁ : Continuous u₁) (hu₂ : Continuous u₂) :
    IsCompact {pStar : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂ |
      IsContinuousMixedNashEquilibrium u₁ u₂ pStar} := by
  have hU₁_cont : Continuous (bilinearIntegral u₁) := continuous_bilinearIntegral hu₁
  have hU₂_cont : Continuous (bilinearIntegral u₂) := continuous_bilinearIntegral hu₂
  let E₁ : Set (ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) :=
    ⋂ η₁ : ProbabilityMeasure Ω₁,
      {p | bilinearIntegral u₁ (η₁, p.2) ≤ bilinearIntegral u₁ (p.1, p.2)}
  let E₂ : Set (ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂) :=
    ⋂ η₂ : ProbabilityMeasure Ω₂,
      {p | bilinearIntegral u₂ (p.1, η₂) ≤ bilinearIntegral u₂ (p.1, p.2)}
  have hE₁ : IsClosed E₁ := isClosed_iInter fun η₁ ↦
    isClosed_le (hU₁_cont.comp (continuous_const.prodMk continuous_snd)) hU₁_cont
  have hE₂ : IsClosed E₂ := isClosed_iInter fun η₂ ↦
    isClosed_le (hU₂_cont.comp (continuous_fst.prodMk continuous_const)) hU₂_cont
  have heq : {pStar : ProbabilityMeasure Ω₁ × ProbabilityMeasure Ω₂ |
      IsContinuousMixedNashEquilibrium u₁ u₂ pStar} = E₁ ∩ E₂ := by
    ext p
    simp [E₁, E₂, isContinuousMixedNashEquilibrium_iff]
  rw [heq]
  exact (hE₁.inter hE₂).isCompact

end GlicksbergContinuousNash

section ContinuousGameWitness

private def intervalQuadraticPayoff (p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1) : ℝ :=
  -((p.1 : ℝ) - (p.2 : ℝ)) ^ 2

private lemma intervalQuadraticPayoff_apply (x y : Set.Icc (0 : ℝ) 1) :
    intervalQuadraticPayoff (x, y) = -((x : ℝ) - (y : ℝ)) ^ 2 :=
  rfl

private lemma continuous_intervalQuadraticPayoff : Continuous intervalQuadraticPayoff :=
  (((continuous_subtype_val.comp continuous_fst).sub
    (continuous_subtype_val.comp continuous_snd)).pow 2).neg

private theorem isContinuousMixedNashEquilibrium_intervalQuadratic_dirac_zero :
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let δ₀ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩
    IsContinuousMixedNashEquilibrium intervalQuadraticPayoff intervalQuadraticPayoff (δ₀, δ₀) := by
  intro x₀ δ₀
  have hcont := continuous_intervalQuadraticPayoff
  refine ⟨fun η₁ ↦ ?_, fun η₂ ↦ ?_⟩
  · have hdir : bilinearIntegral intervalQuadraticPayoff (δ₀, δ₀) = 0 := by
      rw [bilinearIntegral_dirac hcont.measurable x₀ x₀]
      simp [intervalQuadraticPayoff_apply, x₀]
    rw [hdir]
    have hnonpos : ∀ x : Set.Icc (0 : ℝ) 1,
        intervalQuadraticPayoff (x, x₀) ≤ 0 := fun x ↦ by
      rw [intervalQuadraticPayoff_apply, Left.neg_nonpos_iff]
      positivity
    have hm : StronglyMeasurable (fun y : Set.Icc (0 : ℝ) 1 ↦
        ∫ x : Set.Icc (0 : ℝ) 1, intervalQuadraticPayoff (x, y) ∂(η₁ : Measure _)) :=
      (continuous_inner_integral hcont η₁).measurable.stronglyMeasurable
    simp only [bilinearIntegral_apply]
    change ∫ y, (∫ x, intervalQuadraticPayoff (x, y) ∂(η₁ : Measure _))
      ∂Measure.dirac x₀ ≤ 0
    rw [integral_dirac' _ x₀ hm]
    exact integral_nonpos hnonpos
  · have hdir : bilinearIntegral intervalQuadraticPayoff (δ₀, δ₀) = 0 := by
      rw [bilinearIntegral_dirac hcont.measurable x₀ x₀]
      simp [intervalQuadraticPayoff_apply, x₀]
    rw [hdir]
    have hnonpos : ∀ y : Set.Icc (0 : ℝ) 1,
        intervalQuadraticPayoff (x₀, y) ≤ 0 := fun y ↦ by
      rw [intervalQuadraticPayoff_apply, Left.neg_nonpos_iff]
      positivity
    simp only [bilinearIntegral_apply]
    have hinner : ∀ y : Set.Icc (0 : ℝ) 1,
        (∫ x : Set.Icc (0 : ℝ) 1, intervalQuadraticPayoff (x, y) ∂(δ₀ : Measure _)) =
          intervalQuadraticPayoff (x₀, y) := fun y ↦
      integral_dirac' _ x₀
        ((hcont.comp (continuous_id.prodMk continuous_const)).measurable.stronglyMeasurable)
    simp_rw [hinner]
    exact integral_nonpos hnonpos

private theorem not_isContinuousMixedNashEquilibrium_intervalQuadratic_dirac_zero_one :
    let x₀ : Set.Icc (0 : ℝ) 1 := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    let x₁ : Set.Icc (0 : ℝ) 1 := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    let δ₀ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac x₀, Measure.dirac.isProbabilityMeasure⟩
    let δ₁ : ProbabilityMeasure (Set.Icc (0 : ℝ) 1) :=
      ⟨Measure.dirac x₁, Measure.dirac.isProbabilityMeasure⟩
    ¬ IsContinuousMixedNashEquilibrium
      intervalQuadraticPayoff intervalQuadraticPayoff (δ₀, δ₁) := by
  intro x₀ x₁ δ₀ δ₁ hNash
  have hcont := continuous_intervalQuadraticPayoff
  have hdev := hNash.1 δ₁
  have h01 : bilinearIntegral intervalQuadraticPayoff (δ₀, δ₁) = -1 := by
    rw [bilinearIntegral_dirac hcont.measurable x₀ x₁]
    simp [intervalQuadraticPayoff_apply, x₀, x₁]
  have h11 : bilinearIntegral intervalQuadraticPayoff (δ₁, δ₁) = 0 := by
    rw [bilinearIntegral_dirac hcont.measurable x₁ x₁]
    simp [intervalQuadraticPayoff_apply, x₁]
  linarith

end ContinuousGameWitness

end PaperLib.GameTheory
