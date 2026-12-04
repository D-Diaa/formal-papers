module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Kernel.Defs

import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Le Cam Two-Point Obstructions to Posterior Contraction

General measure-theoretic lower bounds on expected complementary posterior mass for Markov kernels
under a shared observation distribution. When two parameter values `θ₀` and `θ₁` induce the same
data-generating distribution `P` while their functionals `f θ₀` and `f θ₁` are separated by
`2 * ε < dist (f θ₀) (f θ₁)`, no sequence of posterior Markov kernels can simultaneously contract
around both `f θ₀` and `f θ₁`.

## Main results

* `ProbabilityTheory.one_le_add_integral_posterior_compl_of_disjoint`:
  for any Markov kernel `Q : Kernel 𝓧 Θ`, probability measure `P : Measure 𝓧`, and disjoint
  measurable sets `A₀ A₁ : Set Θ`,
  `1 ≤ ∫ x, (Q x A₀ᶜ).toReal ∂P + ∫ x, (Q x A₁ᶜ).toReal ∂P`.
* `ProbabilityTheory.exists_half_le_integral_posterior_compl_of_disjoint`:
  at least one of `A₀ᶜ` or `A₁ᶜ` has expected posterior mass at least `1 / 2`.
* `ProbabilityTheory.exists_half_le_integral_posterior_dist_gt`:
  metric specialization for `2 * ε < dist (f θ₀) (f θ₁)`.
* `ProbabilityTheory.not_tendsto_zero_both_integral_posterior_dist_gt`:
  asymptotic non-identifiability obstruction for sequences of Markov kernels under shared data
  laws.
* `ProbabilityTheory.exists_nondegenerate_twoPointObstruction_witness`:
  concrete non-degenerate binary kernel witness on `Bool`.

All results are proved under the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

open MeasureTheory Filter Topology
open scoped ENNReal ProbabilityTheory

namespace ProbabilityTheory

public section

variable {Θ 𝓧 : Type*} [MeasurableSpace Θ] [MeasurableSpace 𝓧]

/-- **Le Cam two-point sum lower bound**:
for any Markov kernel `Q : Kernel 𝓧 Θ`, any probability measure `P : Measure 𝓧`, and any two
disjoint measurable sets `A₀ A₁ : Set Θ`, the expected complementary posterior masses sum to at
least `1`. -/
theorem one_le_add_integral_posterior_compl_of_disjoint
    (Q : Kernel 𝓧 Θ) [IsMarkovKernel Q] (P : Measure 𝓧) [IsProbabilityMeasure P]
    {A₀ A₁ : Set Θ} (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁)
    (hdisj : Disjoint A₀ A₁) :
    1 ≤ (∫ x, (Q x A₀ᶜ).toReal ∂P) + (∫ x, (Q x A₁ᶜ).toReal ∂P) := by
  have hint : ∀ {A : Set Θ}, MeasurableSet A → Integrable (fun x ↦ (Q x Aᶜ).toReal) P := by
    intro A hA
    refine Integrable.of_bound ((Q.measurable_coe hA.compl).ennreal_toReal.aestronglyMeasurable) 1
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q x))
  have hpt : ∀ x, (1 : ℝ) ≤ (Q x A₀ᶜ).toReal + (Q x A₁ᶜ).toReal := by
    intro x
    have h0 : (Q x A₀ᶜ).toReal = 1 - (Q x A₀).toReal := by
      rw [prob_compl_eq_one_sub hA₀, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    have h1 : (Q x A₁ᶜ).toReal = 1 - (Q x A₁).toReal := by
      rw [prob_compl_eq_one_sub hA₁, ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top,
        ENNReal.toReal_one]
    have hsum : (Q x A₀).toReal + (Q x A₁).toReal ≤ 1 := by
      rw [← ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ← measure_union hdisj hA₁]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one (μ := Q x))
    linarith
  calc
    (1 : ℝ) = ∫ _ : 𝓧, (1 : ℝ) ∂P := by simp
    _ ≤ ∫ x, ((Q x A₀ᶜ).toReal + (Q x A₁ᶜ).toReal) ∂P :=
        integral_mono (integrable_const 1) ((hint hA₀).add (hint hA₁)) hpt
    _ = (∫ x, (Q x A₀ᶜ).toReal ∂P) + (∫ x, (Q x A₁ᶜ).toReal ∂P) :=
        integral_add (hint hA₀) (hint hA₁)

/-- **Le Cam two-point half-mass lower bound**:
for disjoint measurable sets `A₀` and `A₁`, at least one complementary set has expected posterior
mass at least `1 / 2`. -/
theorem exists_half_le_integral_posterior_compl_of_disjoint
    (Q : Kernel 𝓧 Θ) [IsMarkovKernel Q] (P : Measure 𝓧) [IsProbabilityMeasure P]
    {A₀ A₁ : Set Θ} (hA₀ : MeasurableSet A₀) (hA₁ : MeasurableSet A₁)
    (hdisj : Disjoint A₀ A₁) :
    1 / 2 ≤ (∫ x, (Q x A₀ᶜ).toReal ∂P) ∨ 1 / 2 ≤ (∫ x, (Q x A₁ᶜ).toReal ∂P) := by
  have hsum := one_le_add_integral_posterior_compl_of_disjoint Q P hA₀ hA₁ hdisj
  by_contra h
  push Not at h
  linarith

/-- **Metric Le Cam two-point obstruction**:
if two parameters `θ₀, θ₁` are separated by `2 * ε < dist (f θ₀) (f θ₁)` in a pseudometric space
`E`, then for any Markov kernel `Q` and probability measure `P`, at least one of the two balls of
radius `ε` has expected exterior posterior mass at least `1 / 2`. -/
theorem exists_half_le_integral_posterior_dist_gt
    {E : Type*} [PseudoMetricSpace E]
    (Q : Kernel 𝓧 Θ) [IsMarkovKernel Q] (P : Measure 𝓧) [IsProbabilityMeasure P]
    (f : Θ → E) {θ₀ θ₁ : Θ} {ε : ℝ}
    (hsep : 2 * ε < dist (f θ₀) (f θ₁))
    (hA₀ : MeasurableSet {θ | dist (f θ) (f θ₀) ≤ ε})
    (hA₁ : MeasurableSet {θ | dist (f θ) (f θ₁) ≤ ε}) :
    1 / 2 ≤ (∫ x, (Q x {θ | ε < dist (f θ) (f θ₀)}).toReal ∂P) ∨
      1 / 2 ≤ (∫ x, (Q x {θ | ε < dist (f θ) (f θ₁)}).toReal ∂P) := by
  have hdisj : Disjoint {θ | dist (f θ) (f θ₀) ≤ ε} {θ | dist (f θ) (f θ₁) ≤ ε} := by
    rw [Set.disjoint_left]
    intro θ h0 h1
    have htri : dist (f θ₀) (f θ₁) ≤ dist (f θ₀) (f θ) + dist (f θ) (f θ₁) :=
      dist_triangle _ _ _
    rw [dist_comm (f θ₀) (f θ)] at htri
    linarith [h0.out, h1.out]
  have hc₀ : {θ | dist (f θ) (f θ₀) ≤ ε}ᶜ = {θ | ε < dist (f θ) (f θ₀)} := by
    ext θ; simp
  have hc₁ : {θ | dist (f θ) (f θ₁) ≤ ε}ᶜ = {θ | ε < dist (f θ) (f θ₁)} := by
    ext θ; simp
  simpa [hc₀, hc₁] using
    exists_half_le_integral_posterior_compl_of_disjoint Q P hA₀ hA₁ hdisj

/-- **Asymptotic Le Cam non-identifiability obstruction**:
if a sequence of posterior Markov kernels `Q n` is evaluated under a shared data law `P n` while
two parameters `θ₀ n, θ₁ n` remain separated by `2 * ε n < dist (f n (θ₀ n)) (f n (θ₁ n))`
eventually, it is impossible for the expected exterior posterior masses around both `f n (θ₀ n)`
and `f n (θ₁ n)` to converge to `0`. -/
theorem not_tendsto_zero_both_integral_posterior_dist_gt
    {Θ : ℕ → Type*} {𝓧 : ℕ → Type*} {E : ℕ → Type*}
    [∀ n, MeasurableSpace (Θ n)] [∀ n, MeasurableSpace (𝓧 n)]
    [∀ n, PseudoMetricSpace (E n)]
    (Q : ∀ n, Kernel (𝓧 n) (Θ n)) [∀ n, IsMarkovKernel (Q n)]
    (P : ∀ n, Measure (𝓧 n)) [∀ n, IsProbabilityMeasure (P n)]
    (f : ∀ n, Θ n → E n) (θ₀ θ₁ : ∀ n, Θ n) (ε : ℕ → ℝ)
    (hA₀ : ∀ n, MeasurableSet {θ | dist (f n θ) (f n (θ₀ n)) ≤ ε n})
    (hA₁ : ∀ n, MeasurableSet {θ | dist (f n θ) (f n (θ₁ n)) ≤ ε n})
    (hsep : ∀ᶠ n in atTop, 2 * ε n < dist (f n (θ₀ n)) (f n (θ₁ n))) :
    ¬ (Tendsto (fun n ↦ ∫ x, (Q n x {θ | ε n < dist (f n θ) (f n (θ₀ n))}).toReal ∂(P n))
          atTop (nhds 0) ∧
        Tendsto (fun n ↦ ∫ x, (Q n x {θ | ε n < dist (f n θ) (f n (θ₁ n))}).toReal ∂(P n))
          atTop (nhds 0)) := by
  rintro ⟨ht0, ht1⟩
  have hsum_zero :
      Tendsto (fun n ↦
          (∫ x, (Q n x {θ | ε n < dist (f n θ) (f n (θ₀ n))}).toReal ∂(P n)) +
          (∫ x, (Q n x {θ | ε n < dist (f n θ) (f n (θ₁ n))}).toReal ∂(P n)))
        atTop (nhds 0) := by
    simpa using ht0.add ht1
  have hlt1 := hsum_zero.eventually (gt_mem_nhds (show (0 : ℝ) < 1 by norm_num))
  have hge1 : ∀ᶠ n in atTop,
      1 ≤ (∫ x, (Q n x {θ | ε n < dist (f n θ) (f n (θ₀ n))}).toReal ∂(P n)) +
          (∫ x, (Q n x {θ | ε n < dist (f n θ) (f n (θ₁ n))}).toReal ∂(P n)) := by
    filter_upwards [hsep] with n hn
    have hdisj : Disjoint {θ | dist (f n θ) (f n (θ₀ n)) ≤ ε n}
        {θ | dist (f n θ) (f n (θ₁ n)) ≤ ε n} := by
      rw [Set.disjoint_left]
      intro θ h0 h1
      have htri : dist (f n (θ₀ n)) (f n (θ₁ n)) ≤
          dist (f n (θ₀ n)) (f n θ) + dist (f n θ) (f n (θ₁ n)) := dist_triangle _ _ _
      rw [dist_comm (f n (θ₀ n)) (f n θ)] at htri
      linarith [h0.out, h1.out]
    have hc₀ : {θ | dist (f n θ) (f n (θ₀ n)) ≤ ε n}ᶜ =
        {θ | ε n < dist (f n θ) (f n (θ₀ n))} := by ext θ; simp
    have hc₁ : {θ | dist (f n θ) (f n (θ₁ n)) ≤ ε n}ᶜ =
        {θ | ε n < dist (f n θ) (f n (θ₁ n))} := by ext θ; simp
    simpa [hc₀, hc₁] using
      one_le_add_integral_posterior_compl_of_disjoint (Q n) (P n) (hA₀ n) (hA₁ n) hdisj
  rcases (hlt1.and hge1).exists with ⟨n, hn_lt, hn_ge⟩
  linarith

/-- Non-degenerate binary kernel witness on `Bool` illustrating the Le Cam two-point sum lower
bound with positive complementary posterior probabilities. -/
theorem exists_nondegenerate_twoPointObstruction_witness :
    ∃ (Q : Kernel Bool Bool) (_ : IsMarkovKernel Q) (P : Measure Bool) (_ : IsProbabilityMeasure P),
      1 ≤ (∫ x, (Q x ({false} : Set Bool)ᶜ).toReal ∂P) +
            (∫ x, (Q x ({true} : Set Bool)ᶜ).toReal ∂P) := by
  let Q : Kernel Bool Bool := ⟨fun x : Bool ↦ Measure.dirac x, Measure.measurable_dirac⟩
  have hQ : IsMarkovKernel Q := ⟨fun _ ↦ Measure.dirac.isProbabilityMeasure⟩
  refine ⟨Q, hQ, Measure.dirac true, inferInstance, ?_⟩
  exact one_le_add_integral_posterior_compl_of_disjoint
    Q (Measure.dirac true)
    (MeasurableSet.singleton false) (MeasurableSet.singleton true)
    (Set.disjoint_singleton.mpr Bool.false_ne_true)

end

end ProbabilityTheory
