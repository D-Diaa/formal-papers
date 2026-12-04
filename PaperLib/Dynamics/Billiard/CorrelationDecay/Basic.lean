module

public import Mathlib.Dynamics.BirkhoffSum.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.MetricSpace.Holder

/-!
# Statistical Correlations, Hölder Observables, and Central Limit Theorem

This module defines the core statistical predicates and observables for stationary
probability-preserving hyperbolic dynamical systems and dispersing billiards with singularities:

- The $n$-step correlation defect `Dynamics.billiardCorrelation` and stationary centered-covariance
  identity `Dynamics.billiardCorrelation_eq_abs_integral_centered`.
- Centered Birkhoff sums `Dynamics.centeredBirkhoffSum` bridged to `birkhoffSum`
  (`Dynamics.centeredBirkhoffSum_eq_birkhoffSum_sub`) and zero-mean stationarity
  (`Dynamics.integral_centeredBirkhoffSum_eq_zero`).
- Pairwise exponential correlation decay `Dynamics.HasPairCorrelationDecay` and the Central Limit
  Theorem predicate `Dynamics.HasCentralLimitTheorem` expressed directly via the canonical standard
  Gaussian CDF `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1)`, with equivalent
  unstandardized and Gaussian-variance characterizations
  (`Dynamics.hasCentralLimitTheorem_iff_div_sqrt`,
  `Dynamics.hasCentralLimitTheorem_iff_cdf_gaussianReal`).
- $\alpha$-Hölder observables `Dynamics.IsHolderObservable` bridged to Mathlib's `HolderWith`
  (`Dynamics.holderWith_iff_abs_sub_le`, `Dynamics.isHolderObservable_iff_exists_holderWith`,
  `HolderWith.isHolderObservable`), Bochner integrability `Dynamics.IsHolderObservable.integrable`,
  uniform exponential decay of correlations `Dynamics.HasExponentialDecayOfCorrelations`, and
  asymptotic mixing
  `Dynamics.tendsto_billiardCorrelation_zero_of_hasExponentialDecayOfCorrelations`.

## Main declarations

- `Dynamics.billiardCorrelation`, `Dynamics.billiardCorrelation_eq_abs_integral_centered`,
  `Dynamics.centeredBirkhoffSum`, `Dynamics.centeredBirkhoffSum_eq_birkhoffSum_sub`,
  `Dynamics.integral_centeredBirkhoffSum_eq_zero`: $n$-step correlation defect, centered covariance
  identity, centered Birkhoff sums bridged to `birkhoffSum`, and zero-mean stationarity.
- `Dynamics.HasPairCorrelationDecay`, `Dynamics.HasCentralLimitTheorem`,
  `Dynamics.hasCentralLimitTheorem_iff_div_sqrt`,
  `Dynamics.hasCentralLimitTheorem_iff_cdf_gaussianReal`: pairwise exponential correlation decay
  and Central Limit Theorem characterizations.
- `Dynamics.IsHolderObservable`, `Dynamics.IsHolderObservable.integrable`,
  `Dynamics.holderWith_iff_abs_sub_le`, `Dynamics.isHolderObservable_iff_exists_holderWith`,
  `HolderWith.isHolderObservable`, `Dynamics.HasExponentialDecayOfCorrelations`,
  `Dynamics.tendsto_billiardCorrelation_zero_of_hasExponentialDecayOfCorrelations`: Hölder
  observables, uniform exponential correlation decay, and asymptotic mixing.
-/

@[expose] public section

namespace Dynamics

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology NNReal

section StatisticalCorrelations

variable {M : Type*} [MeasurableSpace M]

private lemma integral_comp_iterate_of_measurePreserving {F : M → M} {ν : Measure M}
    (hF : MeasurePreserving F ν ν) {f : M → ℝ} (hf : AEStronglyMeasurable f ν) (n : ℕ) :
    ∫ x, f (F^[n] x) ∂ν = ∫ x, f x ∂ν := by
  have hmap := (hF.iterate n).map_eq
  have hf' : AEStronglyMeasurable f (ν.map (F^[n])) := hmap.symm ▸ hf
  rw [← integral_map (hF.iterate n).measurable.aemeasurable hf', hmap]

private lemma integrable_comp_iterate_of_measurePreserving {F : M → M} {ν : Measure M}
    (hF : MeasurePreserving F ν ν) {f : M → ℝ} (hf : Integrable f ν) (n : ℕ) :
    Integrable (fun x ↦ f (F^[n] x)) ν := by
  have hf' : Integrable f (ν.map (F^[n])) := by rwa [(hF.iterate n).map_eq]
  exact hf'.comp_measurable (hF.iterate n).measurable

/-- The $n$-step correlation defect of two observables $f, g : \mathcal{M} \to \mathbb{R}$ under a
self-map $F : \mathcal{M} \to \mathcal{M}$ and measure $\nu$:
$\mathcal{C}_n(F, \nu, f, g) = \left|\int f(F^{[n]} x)\, g(x)\, \mathrm{d}\nu(x)
  - \left(\int f\, \mathrm{d}\nu\right)\left(\int g\, \mathrm{d}\nu\right)\right|.$ -/
noncomputable def billiardCorrelation (F : M → M) (ν : Measure M) (f g : M → ℝ) (n : ℕ) : ℝ :=
  |∫ x, f (F^[n] x) * g x ∂ν - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)|

/-- Definitional integral formula for `Dynamics.billiardCorrelation`. -/
lemma billiardCorrelation_def (F : M → M) (ν : Measure M) (f g : M → ℝ) (n : ℕ) :
    billiardCorrelation F ν f g n =
      |∫ x, f (F^[n] x) * g x ∂ν - (∫ x, f x ∂ν) * (∫ x, g x ∂ν)| := rfl

/-- The $n$-step correlation defect `Dynamics.billiardCorrelation` is non-negative. -/
lemma billiardCorrelation_nonneg (F : M → M) (ν : Measure M) (f g : M → ℝ) (n : ℕ) :
    0 ≤ billiardCorrelation F ν f g n := abs_nonneg _

/-- On a probability space, the $n$-step correlation defect vanishes whenever the first observable
is constant. -/
@[simp]
lemma billiardCorrelation_const_left (F : M → M) (ν : Measure M) [IsProbabilityMeasure ν]
    (c : ℝ) (g : M → ℝ) (n : ℕ) :
    billiardCorrelation F ν (fun _ ↦ c) g n = 0 := by
  rw [billiardCorrelation_def, integral_const_mul, integral_const, probReal_univ, one_smul,
    sub_self, abs_zero]

/-- On a probability space with a measure-preserving map $F$, the $n$-step correlation defect
vanishes for every $n \in \mathbb{N}$ whenever the first observable is a.e. strongly measurable
and the second observable is constant. -/
lemma billiardCorrelation_const_right {F : M → M} {ν : Measure M} [IsProbabilityMeasure ν]
    (hF : MeasurePreserving F ν ν) {f : M → ℝ} (hf : AEStronglyMeasurable f ν) (c : ℝ) (n : ℕ) :
    billiardCorrelation F ν f (fun _ ↦ c) n = 0 := by
  rw [billiardCorrelation_def, integral_mul_const, integral_comp_iterate_of_measurePreserving hF hf,
    integral_const, probReal_univ, one_smul, sub_self, abs_zero]

/-- On a probability space, the $0$-step correlation defect vanishes whenever the second observable
is constant. -/
@[simp]
lemma billiardCorrelation_const_right_zero (F : M → M) (ν : Measure M) [IsProbabilityMeasure ν]
    (f : M → ℝ) (c : ℝ) :
    billiardCorrelation F ν f (fun _ ↦ c) 0 = 0 := by
  rw [billiardCorrelation_def]
  simp only [Function.iterate_zero, id_eq]
  rw [integral_mul_const, integral_const, probReal_univ, one_smul, sub_self, abs_zero]

/-- Stationary centered-covariance identity: on a probability space preserved by $F$, when $f$, $g$,
and $(f \circ F^{[n]}) \cdot g$ are integrable, the $n$-step correlation defect equals the absolute
value of the centered covariance integral
$\left|\int (f(F^{[n]} x) - \int f\,\mathrm{d}\nu)
  (g(x) - \int g\,\mathrm{d}\nu)\,\mathrm{d}\nu\right|$. -/
theorem billiardCorrelation_eq_abs_integral_centered {F : M → M} {ν : Measure M}
    [IsProbabilityMeasure ν] (hF : MeasurePreserving F ν ν) {f g : M → ℝ}
    (hf : Integrable f ν) (hg : Integrable g ν)
    {n : ℕ} (hfg : Integrable (fun x ↦ f (F^[n] x) * g x) ν) :
    billiardCorrelation F ν f g n =
      |∫ x, (f (F^[n] x) - ∫ y, f y ∂ν) * (g x - ∫ y, g y ∂ν) ∂ν| := by
  let μf := ∫ y, f y ∂ν
  let μg := ∫ y, g y ∂ν
  have hfn : Integrable (fun x ↦ f (F^[n] x)) ν :=
    integrable_comp_iterate_of_measurePreserving hF hf n
  have h1 : Integrable (fun x ↦ f (F^[n] x) * g x - f (F^[n] x) * μg) ν :=
    hfg.sub (hfn.mul_const μg)
  have h2 : Integrable (fun x ↦ μf * g x - μf * μg) ν :=
    (hg.const_mul μf).sub (integrable_const _)
  have hexp : ∫ x, (f (F^[n] x) - μf) * (g x - μg) ∂ν =
      ∫ x, ((f (F^[n] x) * g x - f (F^[n] x) * μg) - (μf * g x - μf * μg)) ∂ν :=
    integral_congr_ae (Eventually.of_forall fun x ↦ by ring)
  rw [billiardCorrelation_def, hexp, integral_sub h1 h2,
    integral_sub hfg (hfn.mul_const μg), integral_sub (hg.const_mul μf) (integrable_const _),
    integral_mul_const, integral_const_mul,
    integral_comp_iterate_of_measurePreserving hF hf.aestronglyMeasurable n,
    integral_const, probReal_univ, one_smul]
  congr 1
  ring

/-- The centered Birkhoff sum $\sum_{k=0}^{n-1} \bigl(f(F^{[k]} x) - \int f\, \mathrm{d}\nu\bigr)$
of an observable $f : \mathcal{M} \to \mathbb{R}$ at time $n \in \mathbb{N}$, defined via
`birkhoffSum`. -/
noncomputable def centeredBirkhoffSum (F : M → M) (ν : Measure M) (f : M → ℝ) (n : ℕ) (x : M) :
    ℝ :=
  birkhoffSum F (fun y ↦ f y - ∫ z, f z ∂ν) n x

/-- Definitional `birkhoffSum` formula for `Dynamics.centeredBirkhoffSum`. -/
lemma centeredBirkhoffSum_def (F : M → M) (ν : Measure M) (f : M → ℝ) (n : ℕ) (x : M) :
    centeredBirkhoffSum F ν f n x = birkhoffSum F (fun y ↦ f y - ∫ z, f z ∂ν) n x := rfl

/-- Decomposition of `Dynamics.centeredBirkhoffSum` into `birkhoffSum F f n x` minus $n$ times the
space average $\int f\,\mathrm{d}\nu$. -/
@[simp, grind =]
theorem centeredBirkhoffSum_eq_birkhoffSum_sub (F : M → M) (ν : Measure M) (f : M → ℝ) (n : ℕ)
    (x : M) :
    centeredBirkhoffSum F ν f n x = birkhoffSum F f n x - n • ∫ y, f y ∂ν :=
  (birkhoffSum_sub_apply F f (fun _ ↦ ∫ y, f y ∂ν) n x).trans
    (by simp [birkhoffSum])

/-- The centered Birkhoff sum at time $n = 0$ is zero. -/
lemma centeredBirkhoffSum_zero (F : M → M) (ν : Measure M) (f : M → ℝ) (x : M) :
    centeredBirkhoffSum F ν f 0 x = 0 := by simp

/-- Step recurrence for `Dynamics.centeredBirkhoffSum` at time $n + 1$. -/
lemma centeredBirkhoffSum_succ (F : M → M) (ν : Measure M) (f : M → ℝ) (n : ℕ) (x : M) :
    centeredBirkhoffSum F ν f (n + 1) x =
      centeredBirkhoffSum F ν f n x + (f (F^[n] x) - ∫ y, f y ∂ν) :=
  birkhoffSum_succ_apply F (fun y ↦ f y - ∫ z, f z ∂ν) n x

/-- On a probability space, the centered Birkhoff sum of a constant observable vanishes. -/
lemma centeredBirkhoffSum_const (F : M → M) (ν : Measure M) [IsProbabilityMeasure ν]
    (c : ℝ) (n : ℕ) (x : M) :
    centeredBirkhoffSum F ν (fun _ ↦ c) n x = 0 := by
  rw [centeredBirkhoffSum_eq_birkhoffSum_sub]
  simp [birkhoffSum, probReal_univ]

private lemma integrable_centeredBirkhoffSum {F : M → M} {ν : Measure M} [IsProbabilityMeasure ν]
    (hF : MeasurePreserving F ν ν) {f : M → ℝ} (hf : Integrable f ν) (n : ℕ) :
    Integrable (centeredBirkhoffSum F ν f n) ν := by
  induction n with
  | zero =>
    have h0 : centeredBirkhoffSum F ν f 0 = fun _ ↦ 0 := by ext; simp
    rw [h0]
    exact integrable_zero _ _ _
  | succ k ih =>
    have hstep : Integrable (fun x ↦ f (F^[k] x) - ∫ y, f y ∂ν) ν :=
      (integrable_comp_iterate_of_measurePreserving hF hf k).sub (integrable_const _)
    have heq : centeredBirkhoffSum F ν f (k + 1) =
        fun x ↦ centeredBirkhoffSum F ν f k x + (f (F^[k] x) - ∫ y, f y ∂ν) :=
      funext (centeredBirkhoffSum_succ F ν f k)
    rw [heq]
    exact ih.add hstep

/-- On a probability space with a measure-preserving map $F$, every centered Birkhoff sum of an
integrable observable $f$ has zero expectation: $\int S_n^\circ(F, \nu, f)\, \mathrm{d}\nu = 0$. -/
theorem integral_centeredBirkhoffSum_eq_zero {F : M → M} {ν : Measure M} [IsProbabilityMeasure ν]
    (hF : MeasurePreserving F ν ν) {f : M → ℝ} (hf : Integrable f ν) (n : ℕ) :
    ∫ x, centeredBirkhoffSum F ν f n x ∂ν = 0 := by
  induction n with
  | zero => simp
  | succ k ih =>
    let c : ℝ := ∫ y, f y ∂ν
    have hfk := integrable_comp_iterate_of_measurePreserving hF hf k
    have hstep : Integrable (fun x ↦ f (F^[k] x) - c) ν := hfk.sub (integrable_const c)
    have hsum : Integrable (centeredBirkhoffSum F ν f k) ν :=
      integrable_centeredBirkhoffSum hF hf k
    simp_rw [centeredBirkhoffSum_succ]
    rw [integral_add hsum hstep, ih, zero_add, integral_sub hfk (integrable_const c),
      integral_comp_iterate_of_measurePreserving hF hf.aestronglyMeasurable k,
      integral_const, probReal_univ, one_smul, sub_self]

/-- Pairwise exponential correlation decay predicate for two observables $f, g : \mathcal{M} \to
\mathbb{R}$ at rate $\vartheta$ on a stationary probability-preserving system $(\mathcal{M}, \nu,
F)$: $\nu$ is a probability measure, $F$ preserves $\nu$, and there exists $C \ge 0$ such that
$\mathcal{C}_n(F, \nu, f, g) \le C \vartheta^n$ for all $n \in \mathbb{N}$. -/
def HasPairCorrelationDecay (F : M → M) (ν : Measure M) (ϑ : ℝ) (f g : M → ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, billiardCorrelation F ν f g n ≤ C * ϑ ^ n

/-- Unfolding characterization of `Dynamics.HasPairCorrelationDecay`. -/
@[simp, grind =]
lemma hasPairCorrelationDecay_iff (F : M → M) (ν : Measure M) (ϑ : ℝ) (f g : M → ℝ) :
    HasPairCorrelationDecay F ν ϑ f g ↔
      IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, billiardCorrelation F ν f g n ≤ C * ϑ ^ n := Iff.rfl

/-- An observable $f : \mathcal{M} \to \mathbb{R}$ on a measurable space $\mathcal{M}$ with
measure $\nu$ and transformation $F : \mathcal{M} \to \mathcal{M}$ satisfies the **Central Limit
Theorem** with asymptotic standard deviation $\sigma > 0$ if $\nu$ is a probability measure, $F$
preserves $\nu$, $\sigma > 0$, $f$ is $\nu$-integrable, and for every standardized threshold
$z \in \mathbb{R}$ the normalized centered Birkhoff sums converge in distribution to the canonical
standard Gaussian CDF `ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 1) z`:
$\lim_{n \to \infty} \nu_{\mathbb{R}}\!\left(\left\{x \in \mathcal{M} : \frac{1}{\sigma\sqrt{n}}
  \sum_{k=0}^{n-1} \left(f(F^{[k]} x) - \int f\, \mathrm{d}\nu\right) \le z\right\}\right)
  = \Phi(z).$ -/
def HasCentralLimitTheorem (F : M → M) (ν : Measure M) (f : M → ℝ) (σ : ℝ) : Prop :=
  IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧ 0 < σ ∧ Integrable f ν ∧
    ∀ z : ℝ,
      Tendsto (fun n : ℕ ↦
        ν.real {x : M | centeredBirkhoffSum F ν f n x / (σ * Real.sqrt n) ≤ z})
        atTop (𝓝 (cdf (gaussianReal 0 1) z))

/-- Unfolding characterization of `Dynamics.HasCentralLimitTheorem`. -/
@[simp, grind =]
lemma hasCentralLimitTheorem_iff (F : M → M) (ν : Measure M) (f : M → ℝ) (σ : ℝ) :
    HasCentralLimitTheorem F ν f σ ↔
      IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧ 0 < σ ∧ Integrable f ν ∧
        ∀ z : ℝ,
          Tendsto (fun n : ℕ ↦
            ν.real {x : M | centeredBirkhoffSum F ν f n x / (σ * Real.sqrt n) ≤ z})
            atTop (𝓝 (cdf (gaussianReal 0 1) z)) := Iff.rfl

/-- Equivalent unstandardized threshold characterization of `Dynamics.HasCentralLimitTheorem`:
$S_n^\circ(F, \nu, f) / \sqrt{n} \le t$ converges in probability to $\Phi(t / \sigma)$. -/
theorem hasCentralLimitTheorem_iff_div_sqrt (F : M → M) (ν : Measure M) (f : M → ℝ) (σ : ℝ) :
    HasCentralLimitTheorem F ν f σ ↔
      IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧ 0 < σ ∧ Integrable f ν ∧
        ∀ t : ℝ,
          Tendsto (fun n : ℕ ↦
            ν.real {x : M | centeredBirkhoffSum F ν f n x / Real.sqrt n ≤ t})
            atTop (𝓝 (cdf (gaussianReal 0 1) (t / σ))) := by
  have hset : ∀ {σ : ℝ} (hσ : 0 < σ) (n : ℕ) (z : ℝ),
      {x : M | centeredBirkhoffSum F ν f n x / (σ * Real.sqrt n) ≤ z} =
        {x : M | centeredBirkhoffSum F ν f n x / Real.sqrt n ≤ z * σ} := by
    intro σ hσ n z
    ext x
    simp only [mem_ofPred_eq, div_mul_eq_div_div_swap, div_le_iff₀ hσ]
  refine ⟨fun ⟨hp, hmp, hσ, hint, hclt⟩ ↦ ⟨hp, hmp, hσ, hint, fun t ↦ ?_⟩,
    fun ⟨hp, hmp, hσ, hint, hclt⟩ ↦ ⟨hp, hmp, hσ, hint, fun z ↦ ?_⟩⟩
  · have ht := hclt (t / σ)
    simp_rw [hset hσ, div_mul_cancel₀ t hσ.ne'] at ht
    exact ht
  · have hz := hclt (z * σ)
    simp_rw [← hset hσ, mul_div_cancel_right₀ z hσ.ne'] at hz
    exact hz

/-- Equivalent Gaussian-variance characterization of `Dynamics.HasCentralLimitTheorem` in terms of
`ProbabilityTheory.cdf (ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩)`. -/
theorem hasCentralLimitTheorem_iff_cdf_gaussianReal (F : M → M) (ν : Measure M) (f : M → ℝ)
    (σ : ℝ) :
    HasCentralLimitTheorem F ν f σ ↔
      IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧ 0 < σ ∧ Integrable f ν ∧
        ∀ t : ℝ,
          Tendsto (fun n : ℕ ↦
            ν.real {x : M | centeredBirkhoffSum F ν f n x / Real.sqrt n ≤ t})
            atTop (𝓝 (cdf (gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩) t)) := by
  rw [hasCentralLimitTheorem_iff_div_sqrt]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun hσ ↦
    and_congr_right fun _ ↦ forall_congr' fun t ↦ ?_
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hmap : (gaussianReal 0 1).map (fun x : ℝ ↦ σ * x) = gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · ring
    · exact mul_one v
  have hcdf : cdf (gaussianReal 0 v) t = cdf (gaussianReal 0 1) (t / σ) := by
    rw [cdf_eq_real, cdf_eq_real, ← hmap, measureReal_def,
      Measure.map_apply (measurable_const_mul σ) measurableSet_Iic, ← measureReal_def]
    congr 1
    ext x
    simp [le_div_iff₀' hσ]
  change Tendsto (fun n : ℕ ↦ ν.real {x : M | centeredBirkhoffSum F ν f n x / Real.sqrt n ≤ t})
      atTop (𝓝 (cdf (gaussianReal 0 1) (t / σ))) ↔
    Tendsto (fun n : ℕ ↦ ν.real {x : M | centeredBirkhoffSum F ν f n x / Real.sqrt n ≤ t})
      atTop (𝓝 (cdf (gaussianReal 0 v) t))
  rw [hcdf]

end StatisticalCorrelations

section HolderCharacterization

/-- Real-valued characterization of Mathlib's `HolderWith C r f` on a pseudo-metric space via
$|f(x) - f(y)| \le C \cdot \mathrm{dist}(x, y)^r$. -/
theorem holderWith_iff_abs_sub_le {M : Type*} [PseudoMetricSpace M] {C r : ℝ≥0} {f : M → ℝ} :
    HolderWith C r f ↔ ∀ x y : M, |f x - f y| ≤ (C : ℝ) * dist x y ^ (r : ℝ) := by
  refine ⟨fun hf x y ↦ by simpa [Real.dist_eq] using hf.dist_le x y, fun h x y ↦ ?_⟩
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg r.coe_nonneg,
    ← ENNReal.ofReal_mul C.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by simpa [Real.dist_eq] using h x y)

end HolderCharacterization

section HolderCorrelations

variable {M : Type*} [MeasurableSpace M] [PseudoMetricSpace M]

/-- An observable $f : \mathcal{M} \to \mathbb{R}$ on a pseudo-metric measure space
$(\mathcal{M}, \nu)$ is an **$\alpha$-Hölder observable** if $\alpha > 0$, $f$ is
$\nu$-a.e. strongly measurable, $f$ is uniformly bounded ($\exists B \ge 0, \forall x, |f(x)| \le
B$), and $f$ satisfies the $\alpha$-Hölder seminorm bound $|f(x) - f(y)| \le H \cdot
\mathrm{dist}(x, y)^\alpha$ for some $H \ge 0$. -/
def IsHolderObservable (ν : Measure M) (α : ℝ) (f : M → ℝ) : Prop :=
  0 < α ∧ AEStronglyMeasurable f ν ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, |f x| ≤ B) ∧
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x y : M, |f x - f y| ≤ H * dist x y ^ α

/-- Unfolding characterization of `Dynamics.IsHolderObservable`. -/
@[simp, grind =]
lemma isHolderObservable_iff (ν : Measure M) (α : ℝ) (f : M → ℝ) :
    IsHolderObservable ν α f ↔
      0 < α ∧ AEStronglyMeasurable f ν ∧ (∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, |f x| ≤ B) ∧
        ∃ H : ℝ, 0 ≤ H ∧ ∀ x y : M, |f x - f y| ≤ H * dist x y ^ α := Iff.rfl

/-- An $\alpha$-Hölder observable has positive Hölder exponent $\alpha > 0$. -/
lemma IsHolderObservable.alpha_pos {ν : Measure M} {α : ℝ} {f : M → ℝ}
    (hf : IsHolderObservable ν α f) : 0 < α := hf.1

/-- An $\alpha$-Hölder observable is $\nu$-a.e. strongly measurable. -/
lemma IsHolderObservable.aestronglyMeasurable {ν : Measure M} {α : ℝ} {f : M → ℝ}
    (hf : IsHolderObservable ν α f) : AEStronglyMeasurable f ν := hf.2.1

/-- An $\alpha$-Hölder observable is uniformly bounded on $\mathcal{M}$. -/
lemma IsHolderObservable.exists_abs_le {ν : Measure M} {α : ℝ} {f : M → ℝ}
    (hf : IsHolderObservable ν α f) : ∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, |f x| ≤ B := hf.2.2.1

/-- An $\alpha$-Hölder observable satisfies the $\alpha$-Hölder seminorm inequality. -/
lemma IsHolderObservable.exists_holder_bound {ν : Measure M} {α : ℝ} {f : M → ℝ}
    (hf : IsHolderObservable ν α f) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ x y : M, |f x - f y| ≤ H * dist x y ^ α := hf.2.2.2

/-- Every $\alpha$-Hölder observable satisfies Mathlib's `HolderWith C ⟨α, _⟩ f` for some
$C \in \mathbb{R}_{\ge 0}$. -/
theorem IsHolderObservable.exists_holderWith {ν : Measure M} {α : ℝ} {f : M → ℝ}
    (hf : IsHolderObservable ν α f) :
    ∃ C : ℝ≥0, HolderWith C ⟨α, hf.alpha_pos.le⟩ f := by
  obtain ⟨H, hH0, hH⟩ := hf.exists_holder_bound
  exact ⟨⟨H, hH0⟩, holderWith_iff_abs_sub_le.mpr hH⟩

/-- Equivalence bridging `Dynamics.IsHolderObservable` to Mathlib's `HolderWith`. -/
theorem isHolderObservable_iff_exists_holderWith (ν : Measure M) (α : ℝ) (f : M → ℝ) :
    IsHolderObservable ν α f ↔
      ∃ hα : 0 < α, AEStronglyMeasurable f ν ∧
        (∃ B : ℝ, 0 ≤ B ∧ ∀ x : M, |f x| ≤ B) ∧ ∃ C : ℝ≥0, HolderWith C ⟨α, hα.le⟩ f := by
  refine ⟨fun hf ↦ ⟨hf.alpha_pos, hf.aestronglyMeasurable, hf.exists_abs_le, hf.exists_holderWith⟩,
    fun ⟨hα, hmeas, hB, C, hC⟩ ↦ ⟨hα, hmeas, hB, C, C.coe_nonneg, ?_⟩⟩
  exact holderWith_iff_abs_sub_le.mp hC

/-- On a space with measurable open sets, any uniformly bounded `HolderWith C r f` function with
$r > 0$ is an $r$-Hölder observable for every measure $\nu$. -/
theorem _root_.HolderWith.isHolderObservable [OpensMeasurableSpace M] {C r : ℝ≥0} {f : M → ℝ}
    (hf : HolderWith C r f) (hr : 0 < r) (ν : Measure M) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x : M, |f x| ≤ B) :
    IsHolderObservable ν (r : ℝ) f :=
  ⟨NNReal.coe_pos.mpr hr, (hf.continuous hr).aestronglyMeasurable, ⟨B, hB0, hB⟩,
    C, C.coe_nonneg, holderWith_iff_abs_sub_le.mp hf⟩

/-- On a finite measure space, every $\alpha$-Hölder observable is Bochner integrable. -/
lemma IsHolderObservable.integrable {ν : Measure M} [IsFiniteMeasure ν] {α : ℝ} {f : M → ℝ}
    (hf : IsHolderObservable ν α f) : Integrable f ν := by
  obtain ⟨B, _, hB⟩ := hf.exists_abs_le
  exact Integrable.of_bound hf.aestronglyMeasurable B
    (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

/-- On a finite measure space preserved by $F$, the product $(f \circ F^{[n]}) \cdot g$ of two
Hölder observables is Bochner integrable. -/
lemma IsHolderObservable.integrable_comp_iterate_mul {F : M → M} {ν : Measure M}
    [IsFiniteMeasure ν] (hF : MeasurePreserving F ν ν) {α β : ℝ} {f g : M → ℝ}
    (hf : IsHolderObservable ν α f) (hg : IsHolderObservable ν β g) (n : ℕ) :
    Integrable (fun x ↦ f (F^[n] x) * g x) ν := by
  obtain ⟨Bf, hBf0, hfB⟩ := hf.exists_abs_le
  obtain ⟨Bg, _, hgB⟩ := hg.exists_abs_le
  have hfn : AEStronglyMeasurable (fun x ↦ f (F^[n] x)) ν :=
    hf.aestronglyMeasurable.comp_quasiMeasurePreserving (hF.iterate n).quasiMeasurePreserving
  exact Integrable.of_bound (hfn.mul hg.aestronglyMeasurable) (Bf * Bg)
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hfB (F^[n] x)) (hgB x) (abs_nonneg _) hBf0)

/-- Every constant function $x \mapsto c$ is an $\alpha$-Hölder observable for any $\alpha > 0$. -/
lemma isHolderObservable_const (ν : Measure M) {α : ℝ} (hα : 0 < α) (c : ℝ) :
    IsHolderObservable ν α (fun _ : M ↦ c) :=
  ⟨hα, aestronglyMeasurable_const, ⟨|c|, abs_nonneg c, fun _ ↦ le_rfl⟩,
    ⟨0, le_rfl, fun _ _ ↦ by simp⟩⟩

/-- No observable satisfies `Dynamics.IsHolderObservable` for a non-positive exponent
$\alpha \le 0$. -/
lemma not_isHolderObservable_nonpos_alpha (ν : Measure M) {α : ℝ} (hα : α ≤ 0) (f : M → ℝ) :
    ¬ IsHolderObservable ν α f := fun hf ↦ by linarith [hf.alpha_pos]

/-- A dynamical system $(F, \nu)$ on a pseudo-metric measurable space $\mathcal{M}$ satisfies
**exponential decay of correlations for Hölder-continuous observables** if $\nu$ is a probability
measure, $F$ preserves $\nu$, and for every Hölder exponent $\alpha \in (0, 1]$ there exists a
decay rate $\vartheta \in (0, 1)$ such that for all $\alpha$-Hölder observables
$f, g : \mathcal{M} \to \mathbb{R}$ there is $C \ge 0$ with
$\mathcal{C}_n(F, \nu, f, g) \le C \vartheta^n$ for all $n \in \mathbb{N}$. -/
def HasExponentialDecayOfCorrelations (F : M → M) (ν : Measure M) : Prop :=
  IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧
    ∀ α : ℝ, 0 < α → α ≤ 1 →
      ∃ ϑ : ℝ, (0 < ϑ ∧ ϑ < 1) ∧
        ∀ f g : M → ℝ, IsHolderObservable ν α f → IsHolderObservable ν α g →
          ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, billiardCorrelation F ν f g n ≤ C * ϑ ^ n

/-- Unfolding characterization of `Dynamics.HasExponentialDecayOfCorrelations`. -/
@[simp, grind =]
lemma hasExponentialDecayOfCorrelations_iff (F : M → M) (ν : Measure M) :
    HasExponentialDecayOfCorrelations F ν ↔
      IsProbabilityMeasure ν ∧ MeasurePreserving F ν ν ∧
        ∀ α : ℝ, 0 < α → α ≤ 1 →
          ∃ ϑ : ℝ, (0 < ϑ ∧ ϑ < 1) ∧
            ∀ f g : M → ℝ, IsHolderObservable ν α f → IsHolderObservable ν α g →
              ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, billiardCorrelation F ν f g n ≤ C * ϑ ^ n := Iff.rfl

/-- Under `Dynamics.HasExponentialDecayOfCorrelations` for $(F, \nu)$, for every
$\alpha \in (0, 1]$ there exists a rate $\vartheta \in (0, 1)$ at which every pair of
$\alpha$-Hölder observables satisfies `Dynamics.HasPairCorrelationDecay`. -/
lemma HasExponentialDecayOfCorrelations.hasPairCorrelationDecay {F : M → M} {ν : Measure M}
    (hdec : HasExponentialDecayOfCorrelations F ν) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ ϑ : ℝ, (0 < ϑ ∧ ϑ < 1) ∧
      ∀ f g : M → ℝ, IsHolderObservable ν α f → IsHolderObservable ν α g →
        HasPairCorrelationDecay F ν ϑ f g := by
  obtain ⟨hprob, hmp, hall⟩ := hdec
  obtain ⟨ϑ, hϑ, hfg⟩ := hall α hα0 hα1
  exact ⟨ϑ, hϑ, fun f g hf hg ↦ ⟨hprob, hmp, hfg f g hf hg⟩⟩

/-- Exponential decay of correlations implies asymptotic uncorrelatedness (mixing): for any
$\alpha \in (0, 1]$ and any $\alpha$-Hölder observables $f, g$,
$\lim_{n \to \infty} \mathcal{C}_n(F, \nu, f, g) = 0$. -/
theorem tendsto_billiardCorrelation_zero_of_hasExponentialDecayOfCorrelations {F : M → M}
    {ν : Measure M} (hdec : HasExponentialDecayOfCorrelations F ν) {α : ℝ} (hα0 : 0 < α)
    (hα1 : α ≤ 1) {f g : M → ℝ} (hf : IsHolderObservable ν α f) (hg : IsHolderObservable ν α g) :
    Tendsto (billiardCorrelation F ν f g) atTop (𝓝 0) := by
  obtain ⟨ϑ, ⟨hϑ0, hϑ1⟩, hfg⟩ := hdec.hasPairCorrelationDecay hα0 hα1
  obtain ⟨_, _, C, _, hC⟩ := hfg f g hf hg
  have htend : Tendsto (fun n : ℕ ↦ C * ϑ ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hϑ0.le hϑ1).const_mul C
  exact squeeze_zero (billiardCorrelation_nonneg F ν f g) hC htend

end HolderCorrelations

end Dynamics
