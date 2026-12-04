module

public import TauCeti.Probability.Kernel.Composition.Power
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Rate-$1$ Poisson Continuization of Markov Kernels

This module develops bounded measurable real-valued observables on arbitrary measurable spaces,
the single-step transition expectation operator associated with a Markov kernel and its bridge to
canonical homogeneous Markov chain path laws, and the rate-$1$ Poisson-continuized Markov semigroup
together with its Chapman–Kolmogorov equation and Poisson tail truncation bounds:

1. **Bounded measurable observables** (`MeasureTheory.IsBoundedMeasurable`): measurable functions
   $f : E \to \mathbb{R}$ admitting a uniform pointwise absolute-value bound, equivalence with
   bounded metric range (`MeasureTheory.isBoundedMeasurable_iff_isBounded_range`), algebra and
   lattice-adjacent closure properties, finite-measure Bochner integrability
   (`MeasureTheory.IsBoundedMeasurable.integrable_finite`), automatic satisfaction on finite
   discrete measurable spaces (`MeasureTheory.isBoundedMeasurable_of_discrete`,
   `MeasureTheory.isBoundedMeasurable_of_bool`), and non-vacuity / non-tautology witnesses on
   $\mathbb{R}$ (`MeasureTheory.exists_isBoundedMeasurable_real`,
   `MeasureTheory.not_isBoundedMeasurable_id_real`,
   `MeasureTheory.exists_not_isBoundedMeasurable_real`).
2. **Single-step transition operator** (`ProbabilityTheory.markovStepOp`): kernel integration
   $(P_\kappa f)(x) = \int_E f(y)\,\kappa(x, \mathrm{d}y)$, sup-norm contractivity, preservation of
   bounded measurability, composition compatibility, identification of $n$-fold iterates with
   $n$-step kernel powers (`ProbabilityTheory.markovStepOp_iterate_eq_integral_pow`), and time-$n$
   expectation for arbitrary discrete-time processes with marginal law $\kappa^n(x, \cdot)$
   (`ProbabilityTheory.integral_eval_eq_markovStepOp_iterate_of_map_eq`,
   `ProbabilityTheory.HasLaw.integral_eq_markovStepOp_iterate`) and under
   `TauCeti.Probability.markovChainLaw`
   (`ProbabilityTheory.integral_markovChainLaw_eval_eq_markovStepOp_iterate`).
3. **Rate-$1$ Poisson semigroup** (`ProbabilityTheory.poissonSemigroup`): continuous-time
   Markov semigroup
   $(\mathcal{P}_t f)(x) = e^{-t} \sum_{n=0}^\infty \frac{t^n}{n!}
   \int_E f(y)\,\kappa^n(x, \mathrm{d}y)$, factorial-weighted series summability
   (`ProbabilityTheory.summable_pow_div_factorial_mul_of_abs_le`,
   `ProbabilityTheory.summable_poissonSemigroup_series`), contractivity and positivity for
   $t \ge 0$, Fubini interchange against finite measures
   (`ProbabilityTheory.integral_poissonSemigroup`), the Chapman–Kolmogorov semigroup identity
   (`ProbabilityTheory.poissonSemigroup_add`), and explicit finite-horizon Poisson tail bounds
   (`ProbabilityTheory.exp_neg_mul_tsum_eq_sum_add_tail`,
   `ProbabilityTheory.abs_exp_neg_mul_tsum_nat_add_le`,
   `ProbabilityTheory.tendsto_exp_neg_mul_tsum_nat_add`).

## Main declarations

* `MeasureTheory.IsBoundedMeasurable`: predicate asserting that $f : E \to \mathbb{R}$ is measurable
  and uniformly bounded in absolute value, with range characterization
  `MeasureTheory.isBoundedMeasurable_iff_isBounded_range` and finite-measure integrability
  `MeasureTheory.IsBoundedMeasurable.integrable_finite`.
* `ProbabilityTheory.markovStepOp`: single-step transition expectation operator
  $(P_\kappa f)(x) = \int_E f(y)\,\kappa(x, \mathrm{d}y)$.
* `ProbabilityTheory.markovStepOp_iterate_eq_integral_pow`,
  `ProbabilityTheory.integral_eval_eq_markovStepOp_iterate_of_map_eq`,
  `ProbabilityTheory.HasLaw.integral_eq_markovStepOp_iterate`,
  `ProbabilityTheory.integral_markovChainLaw_eval_eq_markovStepOp_iterate`: identification of the
  $n$-fold iterate $(P_\kappa)^n f(x)$ with $\int_E f(y)\,\kappa^n(x, \mathrm{d}y)$, with
  $\int_\Omega f(X_n(\omega))\,P(\mathrm{d}\omega)$ for any process whose $n$-step marginal law is
  $\kappa^n(x, \cdot)$, and with the time-$n$ coordinate expectation under
  `TauCeti.Probability.markovChainLaw`.
* `ProbabilityTheory.poissonSemigroup`: rate-$1$ Poisson-continuized semigroup
  $(\mathcal{P}_t f)(x) = e^{-t} \sum_{n=0}^\infty \frac{t^n}{n!}
  \int_E f(y)\,\kappa^n(x, \mathrm{d}y)$.
* `ProbabilityTheory.summable_pow_div_factorial_mul_of_abs_le`,
  `ProbabilityTheory.summable_poissonSemigroup_series`: absolute summability of Poisson-weighted
  bounded sequences and transition series.
* `ProbabilityTheory.poissonSemigroup_add`: Chapman–Kolmogorov semigroup identity
  $\mathcal{P}_{s+t} f(x) = \mathcal{P}_s(\mathcal{P}_t f)(x)$ for all $s, t \in \mathbb{R}$.
* `ProbabilityTheory.exp_neg_mul_tsum_eq_sum_add_tail`,
  `ProbabilityTheory.abs_exp_neg_mul_tsum_nat_add_le`,
  `ProbabilityTheory.tendsto_exp_neg_mul_tsum_nat_add`: exact finite-truncation decomposition,
  upper-tail bound, and tail vanishing as $N \to \infty$.
-/

@[expose] public section

section BoundedMeasurable

namespace MeasureTheory

section General

variable {E : Type*} [MeasurableSpace E]

/-- A real-valued observable $f : E \to \mathbb{R}$ on a measurable space $E$ is bounded and
measurable if $f$ is measurable and uniformly bounded in absolute value across $E$. -/
def IsBoundedMeasurable (f : E → ℝ) : Prop :=
  Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M

/-- Unfolding equivalence for `MeasureTheory.IsBoundedMeasurable`. -/
@[simp, grind =]
lemma isBoundedMeasurable_iff (f : E → ℝ) :
    IsBoundedMeasurable f ↔ Measurable f ∧ ∃ M : ℝ, ∀ x, |f x| ≤ M :=
  Iff.rfl

/-- Characterization of `MeasureTheory.IsBoundedMeasurable` via metric boundedness of the range in
$\mathbb{R}$. -/
lemma isBoundedMeasurable_iff_isBounded_range (f : E → ℝ) :
    IsBoundedMeasurable f ↔ Measurable f ∧ Bornology.IsBounded (Set.range f) := by
  simp_rw [isBoundedMeasurable_iff, isBounded_iff_forall_norm_le, Set.forall_mem_range,
    Real.norm_eq_abs]

/-- A bounded measurable observable is measurable. -/
lemma IsBoundedMeasurable.measurable {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    Measurable f :=
  hf.1

/-- A bounded measurable observable admits a uniform pointwise absolute-value bound. -/
lemma IsBoundedMeasurable.exists_abs_le {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∃ M : ℝ, ∀ x, |f x| ≤ M :=
  hf.2

/-- Every constant real-valued function on a measurable space is bounded and measurable. -/
lemma isBoundedMeasurable_const (c : ℝ) : IsBoundedMeasurable (fun _ : E ↦ c) :=
  ⟨measurable_const, |c|, fun _ ↦ le_rfl⟩

/-- The zero observable on a measurable space is bounded and measurable. -/
lemma isBoundedMeasurable_zero : IsBoundedMeasurable (0 : E → ℝ) :=
  isBoundedMeasurable_const 0

/-- Bounded measurable observables are closed under pointwise addition. -/
lemma IsBoundedMeasurable.add {f g : E → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (f + g) := by
  rcases hf with ⟨hfm, Mf, hMf⟩
  rcases hg with ⟨hgm, Mg, hMg⟩
  exact ⟨hfm.add hgm, Mf + Mg, fun x ↦ (abs_add_le (f x) (g x)).trans (add_le_add (hMf x) (hMg x))⟩

/-- Bounded measurable observables are closed under negation. -/
lemma IsBoundedMeasurable.neg {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (-f) := by
  rcases hf with ⟨hfm, M, hM⟩
  exact ⟨hfm.neg, M, fun x ↦ by simpa only [Pi.neg_apply, abs_neg] using hM x⟩

/-- Bounded measurable observables are closed under pointwise subtraction. -/
lemma IsBoundedMeasurable.sub {f g : E → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Bounded measurable observables are closed under scalar multiplication. -/
lemma IsBoundedMeasurable.smul {f : E → ℝ} (hf : IsBoundedMeasurable f) (c : ℝ) :
    IsBoundedMeasurable (c • f) := by
  rcases hf with ⟨hfm, M, hM⟩
  refine ⟨hfm.const_smul c, |c| * max M 0, fun x ↦ ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact mul_le_mul_of_nonneg_left ((hM x).trans (le_max_left M 0)) (abs_nonneg c)

/-- Bounded measurable observables are closed under left multiplication by a constant. -/
lemma IsBoundedMeasurable.const_mul {f : E → ℝ} (hf : IsBoundedMeasurable f) (c : ℝ) :
    IsBoundedMeasurable (fun x ↦ c * f x) :=
  hf.smul c

/-- Bounded measurable observables are closed under pointwise multiplication. -/
lemma IsBoundedMeasurable.mul {f g : E → ℝ}
    (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) :
    IsBoundedMeasurable (f * g) := by
  rcases hf with ⟨hfm, Mf, hMf⟩
  rcases hg with ⟨hgm, Mg, hMg⟩
  refine ⟨hfm.mul hgm, max Mf 0 * max Mg 0, fun x ↦ ?_⟩
  rw [Pi.mul_apply, abs_mul]
  exact mul_le_mul ((hMf x).trans (le_max_left Mf 0)) ((hMg x).trans (le_max_left Mg 0))
    (abs_nonneg _) (le_max_right Mf 0)

/-- Bounded measurable observables are closed under natural-number powers. -/
lemma IsBoundedMeasurable.pow {f : E → ℝ} (hf : IsBoundedMeasurable f) (n : ℕ) :
    IsBoundedMeasurable (f ^ n) := by
  induction n with
  | zero =>
    have h1 : (1 : E → ℝ) = fun _ ↦ 1 := by ext; simp
    rw [pow_zero, h1]
    exact isBoundedMeasurable_const 1
  | succ n ih =>
    simpa only [pow_succ] using ih.mul hf

/-- Finite sums of bounded measurable observables are bounded and measurable. -/
lemma IsBoundedMeasurable.finset_sum {ι : Type*} (s : Finset ι) {f : ι → E → ℝ}
    (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) :
    IsBoundedMeasurable (fun y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : (fun y : E ↦ ∑ i ∈ (∅ : Finset ι), f i y) = fun _ ↦ (0 : ℝ) := by
      ext y
      exact Finset.sum_empty
    rw [h0]
    exact isBoundedMeasurable_const 0
  | insert a s ha ih =>
    have ha_bm : IsBoundedMeasurable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_bm : IsBoundedMeasurable (fun y ↦ ∑ i ∈ s, f i y) :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum := ha_bm.add hs_bm
    have heq : (f a + fun y ↦ ∑ i ∈ s, f i y) = fun y ↦ ∑ i ∈ insert a s, f i y := by
      ext y
      exact (Finset.sum_insert (f := fun i ↦ f i y) ha).symm
    rwa [heq] at hsum

/-- Every bounded measurable observable is Bochner integrable with respect to any finite measure. -/
lemma IsBoundedMeasurable.integrable_finite {μ : Measure E} [IsFiniteMeasure μ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    Integrable f μ := by
  rcases hf with ⟨hfm, M, hM⟩
  refine Integrable.of_bound hfm.aestronglyMeasurable M (ae_of_all μ fun x ↦ ?_)
  rw [Real.norm_eq_abs]
  exact hM x

end General

section DiscreteAndWitnesses

/-- On a finite discrete measurable space, every real-valued observable is bounded and
measurable. -/
lemma isBoundedMeasurable_of_discrete {E : Type*} [MeasurableSpace E]
    [DiscreteMeasurableSpace E] [Finite E] (f : E → ℝ) :
    IsBoundedMeasurable f :=
  (isBoundedMeasurable_iff_isBounded_range f).mpr
    ⟨Measurable.of_discrete, (Set.finite_range f).isBounded⟩

/-- Every real-valued observable on `Bool` is bounded and measurable. -/
lemma isBoundedMeasurable_of_bool (f : Bool → ℝ) : IsBoundedMeasurable f :=
  isBoundedMeasurable_of_discrete f

/-- Non-vacuity witness: there exists a bounded measurable real observable on `ℝ` (witnessed by the
non-constant clamped map $x \mapsto \max(-1, \min(1, x))$). -/
theorem exists_isBoundedMeasurable_real : ∃ f : ℝ → ℝ, IsBoundedMeasurable f := by
  refine ⟨fun x ↦ max (-1) (min 1 x), ?_⟩
  refine ⟨(continuous_const.max (continuous_const.min continuous_id)).measurable, 1, fun x ↦ ?_⟩
  rw [abs_le]
  exact ⟨le_max_left (-1) (min 1 x), max_le (by norm_num) (min_le_left 1 x)⟩

/-- The identity map on `ℝ` is measurable yet fails `MeasureTheory.IsBoundedMeasurable` because its
range is unbounded. -/
theorem not_isBoundedMeasurable_id_real : ¬ IsBoundedMeasurable (id : ℝ → ℝ) := by
  rintro ⟨_, M, hM⟩
  have hle : |max M 0 + 1| ≤ M := hM (max M 0 + 1)
  have hpos : 0 ≤ max M 0 + 1 := by positivity
  rw [abs_of_nonneg hpos] at hle
  linarith [le_max_left M 0]

/-- Non-tautology witness: there exists a real function on `ℝ` that is not bounded and
measurable. -/
theorem exists_not_isBoundedMeasurable_real : ∃ f : ℝ → ℝ, ¬ IsBoundedMeasurable f :=
  ⟨id, not_isBoundedMeasurable_id_real⟩

end DiscreteAndWitnesses

end MeasureTheory

end BoundedMeasurable

section MarkovStepOperator

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a transition kernel $\kappa$ on a measurable space $E$ and a real-valued observable
$f : E \to \mathbb{R}$, the single-step transition expectation at $x \in E$ is
$(P_\kappa f)(x) = \int_E f(y)\,\kappa(x, \mathrm{d}y)$. -/
noncomputable def markovStepOp (κ : Kernel E E) (f : E → ℝ) (x : E) : ℝ :=
  ∫ y, f y ∂(κ x)

/-- Definitional equality for `ProbabilityTheory.markovStepOp`. -/
lemma markovStepOp_def (κ : Kernel E E) (f : E → ℝ) :
    markovStepOp κ f = fun x ↦ ∫ y, f y ∂(κ x) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.markovStepOp`. -/
@[simp, grind =]
lemma markovStepOp_apply (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovStepOp κ f x = ∫ y, f y ∂(κ x) :=
  rfl

/-- Applying `ProbabilityTheory.markovStepOp` to the zero observable yields $0$. -/
lemma markovStepOp_zero (κ : Kernel E E) (x : E) :
    markovStepOp κ 0 x = 0 := by
  simp [markovStepOp_apply]

/-- A Markov transition kernel preserves constant observables under
`ProbabilityTheory.markovStepOp`. -/
lemma markovStepOp_const (κ : Kernel E E) [IsMarkovKernel κ] (c : ℝ) (x : E) :
    markovStepOp κ (fun _ ↦ c) x = c := by
  rw [markovStepOp_apply, integral_const, probReal_univ, one_smul]

/-- Integrating a measurable observable against `ProbabilityTheory.Kernel.id` evaluates at the
starting state. -/
lemma markovStepOp_id (f : E → ℝ) (x : E) (hf : Measurable f) :
    markovStepOp Kernel.id f x = f x := by
  rw [markovStepOp_apply, Kernel.id_apply, integral_dirac' f x hf.stronglyMeasurable]

/-- Integrating a measurable observable against the unit kernel `1 : Kernel E E` evaluates at the
starting state. -/
lemma markovStepOp_one (f : E → ℝ) (x : E) (hf : Measurable f) :
    markovStepOp (1 : Kernel E E) f x = f x := by
  rw [Kernel.one_def]
  exact markovStepOp_id f x hf

/-- Pointwise congruence of `ProbabilityTheory.markovStepOp` under $\kappa(x, \cdot)$-almost
everywhere equality. -/
lemma markovStepOp_congr (κ : Kernel E E) {f g : E → ℝ} {x : E} (hfg : f =ᵐ[κ x] g) :
    markovStepOp κ f x = markovStepOp κ g x :=
  integral_congr_ae hfg

/-- For a Markov transition kernel $\kappa$ on $E$ and any $f : E \to \mathbb{R}$ bounded in
absolute value by $M$, the single-step expectation satisfies $|(P_\kappa f)(x)| \le M$ at every
$x \in E$. -/
lemma abs_markovStepOp_le (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ} {M : ℝ}
    (hfM : ∀ y, |f y| ≤ M) (x : E) :
    |markovStepOp κ f x| ≤ M := by
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans (hfM x)
  rw [markovStepOp_apply, ← Real.norm_eq_abs]
  calc
    ‖∫ y, f y ∂(κ x)‖ ≤ ∫ y, ‖f y‖ ∂(κ x) := norm_integral_le_integral_norm f
    _ ≤ ∫ _, M ∂(κ x) := by
      by_cases hint : Integrable (fun y ↦ ‖f y‖) (κ x)
      · exact integral_mono hint (integrable_const M) fun y ↦ by
          rw [Real.norm_eq_abs]
          exact hfM y
      · rw [integral_undef hint, integral_const, probReal_univ, one_smul]
        exact hM0
    _ = M := by rw [integral_const, probReal_univ, one_smul]

/-- For a Markov transition kernel $\kappa$, `ProbabilityTheory.markovStepOp` preserves bounded
measurability. -/
lemma isBoundedMeasurable_markovStepOp (κ : Kernel E E) [IsMarkovKernel κ] {f : E → ℝ}
    (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (markovStepOp κ f) := by
  rcases hf with ⟨hfm, M, hM⟩
  exact ⟨hfm.stronglyMeasurable.integral_kernel.measurable, M, abs_markovStepOp_le κ hM⟩

/-- Linearity of `ProbabilityTheory.markovStepOp` over addition of $\kappa(x, \cdot)$-integrable
observables. -/
lemma markovStepOp_add (κ : Kernel E E) {f g : E → ℝ} {x : E}
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) :
    markovStepOp κ (f + g) x = markovStepOp κ f x + markovStepOp κ g x :=
  integral_add hf hg

/-- Linearity of `ProbabilityTheory.markovStepOp` over subtraction of $\kappa(x, \cdot)$-integrable
observables. -/
lemma markovStepOp_sub (κ : Kernel E E) {f g : E → ℝ} {x : E}
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) :
    markovStepOp κ (f - g) x = markovStepOp κ f x - markovStepOp κ g x :=
  integral_sub hf hg

/-- Scalar homogeneity of `ProbabilityTheory.markovStepOp`. -/
lemma markovStepOp_smul (κ : Kernel E E) (c : ℝ) (f : E → ℝ) (x : E) :
    markovStepOp κ (c • f) x = c * markovStepOp κ f x :=
  integral_const_mul c f

/-- Constant-multiple homogeneity of `ProbabilityTheory.markovStepOp`. -/
lemma markovStepOp_const_mul (κ : Kernel E E) (c : ℝ) (f : E → ℝ) (x : E) :
    markovStepOp κ (fun y ↦ c * f y) x = c * markovStepOp κ f x :=
  integral_const_mul c f

/-- Commutation of `ProbabilityTheory.markovStepOp` with negation. -/
lemma markovStepOp_neg (κ : Kernel E E) (f : E → ℝ) (x : E) :
    markovStepOp κ (-f) x = -markovStepOp κ f x :=
  integral_neg f

/-- Monotonicity of `ProbabilityTheory.markovStepOp` on $\kappa(x, \cdot)$-integrable
observables. -/
lemma markovStepOp_mono (κ : Kernel E E) {f g : E → ℝ} {x : E}
    (hf : Integrable f (κ x)) (hg : Integrable g (κ x)) (hfg : ∀ y, f y ≤ g y) :
    markovStepOp κ f x ≤ markovStepOp κ g x :=
  integral_mono hf hg hfg

/-- Positivity of `ProbabilityTheory.markovStepOp` on pointwise non-negative observables. -/
lemma markovStepOp_nonneg (κ : Kernel E E) {f : E → ℝ} (hf : ∀ y, 0 ≤ f y) (x : E) :
    0 ≤ markovStepOp κ f x :=
  integral_nonneg hf

/-- Finite-sum linearity of `ProbabilityTheory.markovStepOp`. -/
lemma markovStepOp_finset_sum {ι : Type*} (κ : Kernel E E) (s : Finset ι)
    {f : ι → E → ℝ} {x : E} (hf : ∀ i ∈ s, Integrable (f i) (κ x)) :
    markovStepOp κ (fun y ↦ ∑ i ∈ s, f i y) x = ∑ i ∈ s, markovStepOp κ (f i) x :=
  integral_finsetSum s hf

/-- Composition identity $P_{\eta \circ \kappa} f = P_\kappa(P_\eta f)$ for finite transition
kernels on bounded measurable observables. -/
lemma markovStepOp_comp (η κ : Kernel E E) [IsFiniteKernel η] [IsFiniteKernel κ]
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    markovStepOp (η ∘ₖ κ) f x = markovStepOp κ (markovStepOp η f) x := by
  rw [markovStepOp_apply, Kernel.integral_comp hf.integrable_finite]
  rfl

/-- For a Markov transition kernel $\kappa$ on $E$ and a bounded measurable observable
$f : E \to \mathbb{R}$, the $n$-fold iterate of `ProbabilityTheory.markovStepOp` coincides with
integration against the $n$-step kernel power $\kappa^n$. -/
theorem markovStepOp_iterate_eq_integral_pow (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    (markovStepOp κ)^[n] f x = ∫ y, f y ∂((κ ^ n) x) := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply, pow_zero, ← markovStepOp_apply]
    exact (markovStepOp_one f x hf.measurable).symm
  | succ n ih =>
    rw [Function.iterate_succ_apply', Kernel.pow_add, pow_one, ← markovStepOp_apply,
      markovStepOp_comp (κ ^ n) κ hf x]
    exact markovStepOp_congr κ (ae_of_all _ fun y ↦ ih y)

/-- For a Markov transition kernel $\kappa$ on $E$, any $n \in \mathbb{N}$, and any observable
$f : E \to \mathbb{R}$ bounded in absolute value by $M$, the $n$-fold iterate of
`ProbabilityTheory.markovStepOp` satisfies $|((P_\kappa)^n f)(x)| \le M$ at every $x \in E$. -/
lemma abs_markovStepOp_iterate_le (κ : Kernel E E) [IsMarkovKernel κ] (n : ℕ)
    {f : E → ℝ} {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : E) :
    |(markovStepOp κ)^[n] f x| ≤ M := by
  induction n generalizing x with
  | zero =>
    rw [Function.iterate_zero_apply]
    exact hfM x
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact abs_markovStepOp_le κ ih x

/-- For any measurable space $\Omega$, measure $P$ on $\Omega$, discrete-time process
$X : \mathbb{N} \to \Omega \to E$, Markov transition kernel $\kappa$ on $E$, step
$n \in \mathbb{N}$, bounded measurable observable $f : E \to \mathbb{R}$, and state $x \in E$, if
$X_n$ is $P$-almost-everywhere measurable with pushforward law
$P \circ X_n^{-1} = \kappa^n(x, \cdot)$, then
$\int_\Omega f(X_n(\omega))\,P(\mathrm{d}\omega) = (P_\kappa)^n f(x)$. -/
theorem integral_eval_eq_markovStepOp_iterate_of_map_eq
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E}
    {κ : Kernel E E} [IsMarkovKernel κ] (n : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f)
    {x : E} (hXn : AEMeasurable (X n) P) (hlaw : P.map (X n) = (κ ^ n) x) :
    ∫ ω, f (X n ω) ∂P = (markovStepOp κ)^[n] f x := by
  rw [markovStepOp_iterate_eq_integral_pow κ n hf x, ← hlaw,
    integral_map hXn hf.measurable.aestronglyMeasurable]

/-- For any measurable space $\Omega$, measure $P$ on $\Omega$, discrete-time process
$X : \mathbb{N} \to \Omega \to E$, Markov transition kernel $\kappa$ on $E$, step
$n \in \mathbb{N}$, bounded measurable observable $f : E \to \mathbb{R}$, and state $x \in E$, if
$X_n$ has law $\kappa^n(x, \cdot)$ under $P$ (`ProbabilityTheory.HasLaw`), then
$\int_\Omega f(X_n(\omega))\,P(\mathrm{d}\omega) = (P_\kappa)^n f(x)$. -/
theorem HasLaw.integral_eq_markovStepOp_iterate
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → E}
    {κ : Kernel E E} [IsMarkovKernel κ] (n : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f)
    {x : E} (hlaw : HasLaw (X n) ((κ ^ n) x) P) :
    ∫ ω, f (X n ω) ∂P = (markovStepOp κ)^[n] f x :=
  integral_eval_eq_markovStepOp_iterate_of_map_eq n hf hlaw.aemeasurable hlaw.map_eq

/-- For a Markov transition kernel $\kappa$ on $E$ and a bounded measurable observable
$f : E \to \mathbb{R}$, the expectation of the time-$n$ coordinate under the canonical path law
`TauCeti.Probability.markovChainLaw` started from $\delta_x$ equals $(P_\kappa)^n f(x)$. -/
theorem integral_markovChainLaw_eval_eq_markovStepOp_iterate (κ : Kernel E E) [IsMarkovKernel κ]
    (n : ℕ) {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    ∫ ω, f (ω n) ∂(TauCeti.Probability.markovChainLaw (Measure.dirac x) κ) =
      (markovStepOp κ)^[n] f x := by
  refine integral_eval_eq_markovStepOp_iterate_of_map_eq (X := fun k (ω : ℕ → E) ↦ ω k) n hf
    (measurable_pi_apply n).aemeasurable ?_
  rw [← Kernel.markovChainKernel_apply, ← Kernel.map_apply _ (measurable_pi_apply n),
    Kernel.markovChainKernel_map_eval]

end ProbabilityTheory

end MarkovStepOperator

section PoissonSemigroupBasic

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For a transition kernel $\kappa$ on $E$, a real time parameter $t \in \mathbb{R}$, and an
observable $f : E \to \mathbb{R}$, the rate-$1$ Poisson-continuized semigroup at $x \in E$ is
$(\mathcal{P}_t f)(x) = e^{-t} \sum_{n=0}^\infty \frac{t^n}{n!}
\int_E f(y)\,\kappa^n(x, \mathrm{d}y)$. -/
noncomputable def poissonSemigroup (κ : Kernel E E) (t : ℝ) (f : E → ℝ) (x : E) : ℝ :=
  Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)

/-- Definitional equality for `ProbabilityTheory.poissonSemigroup`. -/
lemma poissonSemigroup_def (κ : Kernel E E) (t : ℝ) (f : E → ℝ) :
    poissonSemigroup κ t f =
      fun x ↦ Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x) :=
  rfl

/-- Pointwise evaluation of `ProbabilityTheory.poissonSemigroup`. -/
@[simp, grind =]
lemma poissonSemigroup_apply (κ : Kernel E E) (t : ℝ) (f : E → ℝ) (x : E) :
    poissonSemigroup κ t f x =
      Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x) :=
  rfl

/-- Pointwise congruence of `ProbabilityTheory.poissonSemigroup` for observables agreeing
everywhere. -/
lemma poissonSemigroup_congr (κ : Kernel E E) (t : ℝ) {f g : E → ℝ} (hfg : ∀ y, f y = g y)
    (x : E) :
    poissonSemigroup κ t f x = poissonSemigroup κ t g x := by
  simp_rw [poissonSemigroup_apply, hfg]

/-- Any real sequence $(a_n)_{n \in \mathbb{N}}$ uniformly bounded in absolute value is summable
against the factorial weights $t^n / n!$ for every $t \in \mathbb{R}$. -/
lemma summable_pow_div_factorial_mul_of_abs_le {a : ℕ → ℝ} {M : ℝ}
    (ha : ∀ n, |a n| ≤ M) (t : ℝ) :
    Summable (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * a n) := by
  have hM : ∀ n, |a n| ≤ |M| := fun n ↦ (ha n).trans (le_abs_self M)
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial |t|).mul_left |M|) fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_comm]
  exact mul_le_mul_of_nonneg_right (hM n)
    (div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _))

/-- For a Markov transition kernel $\kappa$ on $E$, any $t \in \mathbb{R}$, and any observable
$f : E \to \mathbb{R}$ bounded in absolute value by $M$, the Poisson series
$\sum_{n=0}^\infty \frac{t^n}{n!} \int_E f(y)\,\kappa^n(x, \mathrm{d}y)$ is summable at every
$x \in E$. -/
lemma summable_poissonSemigroup_series (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ)
    {f : E → ℝ} {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : E) :
    Summable (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)) :=
  summable_pow_div_factorial_mul_of_abs_le (fun n ↦ abs_markovStepOp_le (κ ^ n) hfM x) t

/-- Applying `ProbabilityTheory.poissonSemigroup` to the zero observable yields $0$. -/
lemma poissonSemigroup_zero_fun (κ : Kernel E E) (t : ℝ) (x : E) :
    poissonSemigroup κ t 0 x = 0 := by
  simp [poissonSemigroup_apply]

/-- At $t = 0$, the rate-$1$ Poisson-continuized semigroup of any transition kernel $\kappa$ on
$E$ evaluates a measurable observable $f : E \to \mathbb{R}$ as $(\mathcal{P}_0 f)(x) = f(x)$. -/
lemma poissonSemigroup_zero_time (κ : Kernel E E) {f : E → ℝ} (hf : Measurable f) (x : E) :
    poissonSemigroup κ 0 f x = f x := by
  rw [poissonSemigroup_apply, neg_zero, Real.exp_zero, one_mul, tsum_eq_single 0]
  · rw [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul, pow_zero,
      ← markovStepOp_apply, markovStepOp_one f x hf]
  · intro n hn
    rw [zero_pow hn, zero_div, zero_mul]

/-- For a Markov transition kernel $\kappa$ on $E$, the rate-$1$ Poisson-continuized semigroup
preserves constants: $(\mathcal{P}_t c)(x) = c$ for all $t, c \in \mathbb{R}$ and $x \in E$. -/
lemma poissonSemigroup_const (κ : Kernel E E) [IsMarkovKernel κ] (t c : ℝ) (x : E) :
    poissonSemigroup κ t (fun _ ↦ c) x = c := by
  have hterm : ∀ n : ℕ,
      (t ^ n / (n.factorial : ℝ)) * (∫ _, c ∂((κ ^ n) x)) = (t ^ n / (n.factorial : ℝ)) * c :=
    fun n ↦ by rw [← markovStepOp_apply, markovStepOp_const]
  simp_rw [poissonSemigroup_apply, hterm, tsum_mul_right,
    (NormedSpace.expSeries_div_hasSum_exp t).tsum_eq, ← Real.exp_eq_exp_ℝ,
    ← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Constant-multiple homogeneity of `ProbabilityTheory.poissonSemigroup`. -/
lemma poissonSemigroup_const_mul (κ : Kernel E E) (t c : ℝ) (f : E → ℝ) (x : E) :
    poissonSemigroup κ t (fun y ↦ c * f y) x = c * poissonSemigroup κ t f x := by
  simp_rw [poissonSemigroup_apply, integral_const_mul]
  have hterm : (fun n : ℕ ↦ (t ^ n / (n.factorial : ℝ)) * (c * ∫ y, f y ∂((κ ^ n) x))) =
      fun n : ℕ ↦ c * ((t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)) := by
    ext n
    ring
  rw [hterm, tsum_mul_left]
  ring

/-- Scalar homogeneity of `ProbabilityTheory.poissonSemigroup`. -/
lemma poissonSemigroup_smul (κ : Kernel E E) (t c : ℝ) (f : E → ℝ) (x : E) :
    poissonSemigroup κ t (c • f) x = c * poissonSemigroup κ t f x :=
  poissonSemigroup_const_mul κ t c f x

/-- Commutation of `ProbabilityTheory.poissonSemigroup` with negation. -/
lemma poissonSemigroup_neg (κ : Kernel E E) (t : ℝ) (f : E → ℝ) (x : E) :
    poissonSemigroup κ t (-f) x = -poissonSemigroup κ t f x := by
  simpa [neg_one_mul] using poissonSemigroup_const_mul κ t (-1) f x

/-- Additivity of `ProbabilityTheory.poissonSemigroup` on bounded measurable observables. -/
lemma poissonSemigroup_add_fun (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ)
    {f g : E → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) (x : E) :
    poissonSemigroup κ t (f + g) x = poissonSemigroup κ t f x + poissonSemigroup κ t g x := by
  obtain ⟨Mf, hMf⟩ := hf.exists_abs_le
  obtain ⟨Mg, hMg⟩ := hg.exists_abs_le
  have hsum_f := summable_poissonSemigroup_series κ t hMf x
  have hsum_g := summable_poissonSemigroup_series κ t hMg x
  have hterm : ∀ n : ℕ, (t ^ n / (n.factorial : ℝ)) * (∫ y, (f + g) y ∂((κ ^ n) x)) =
      (t ^ n / (n.factorial : ℝ)) * (∫ y, f y ∂((κ ^ n) x)) +
      (t ^ n / (n.factorial : ℝ)) * (∫ y, g y ∂((κ ^ n) x)) :=
    fun n ↦ by rw [integral_add' hf.integrable_finite hg.integrable_finite, mul_add]
  simp_rw [poissonSemigroup_apply, hterm, hsum_f.tsum_add hsum_g, mul_add]

/-- Linearity of `ProbabilityTheory.poissonSemigroup` over subtraction of bounded measurable
observables. -/
lemma poissonSemigroup_sub_fun (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ)
    {f g : E → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g) (x : E) :
    poissonSemigroup κ t (f - g) x = poissonSemigroup κ t f x - poissonSemigroup κ t g x := by
  rw [sub_eq_add_neg, poissonSemigroup_add_fun κ t hf hg.neg x, poissonSemigroup_neg,
    sub_eq_add_neg]

/-- Finite-sum linearity of `ProbabilityTheory.poissonSemigroup` on bounded measurable
observables. -/
lemma poissonSemigroup_finset_sum {ι : Type*} (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ)
    (s : Finset ι) {f : ι → E → ℝ} (hf : ∀ i ∈ s, IsBoundedMeasurable (f i)) (x : E) :
    poissonSemigroup κ t (fun y ↦ ∑ i ∈ s, f i y) x =
      ∑ i ∈ s, poissonSemigroup κ t (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : ∀ y : E, (∑ i ∈ (∅ : Finset ι), f i y) = (0 : E → ℝ) y := fun _ ↦ Finset.sum_empty
    rw [poissonSemigroup_congr κ t h0 x,
      Finset.sum_empty (f := fun i ↦ poissonSemigroup κ t (f i) x)]
    exact poissonSemigroup_zero_fun κ t x
  | insert a s ha ih =>
    have ha_bm : IsBoundedMeasurable (f a) := hf a (Finset.mem_insert_self a s)
    have hs_bm : IsBoundedMeasurable (fun y ↦ ∑ i ∈ s, f i y) :=
      IsBoundedMeasurable.finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hpt : ∀ y, (∑ i ∈ insert a s, f i y) = (f a + fun z ↦ ∑ i ∈ s, f i z) y :=
      fun y ↦ Finset.sum_insert (f := fun i ↦ f i y) ha
    rw [poissonSemigroup_congr κ t hpt x,
      poissonSemigroup_add_fun κ t ha_bm hs_bm x,
      ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      Finset.sum_insert (f := fun i ↦ poissonSemigroup κ t (f i) x) ha]

end ProbabilityTheory

end PoissonSemigroupBasic

section PoissonSemigroupBounds

open MeasureTheory
open scoped ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- For $t \ge 0$, `ProbabilityTheory.poissonSemigroup` preserves pointwise non-negativity. -/
lemma poissonSemigroup_nonneg (κ : Kernel E E) {t : ℝ} (ht : 0 ≤ t)
    {f : E → ℝ} (hf : ∀ y, 0 ≤ f y) (x : E) :
    0 ≤ poissonSemigroup κ t f x := by
  rw [poissonSemigroup_apply]
  refine mul_nonneg (Real.exp_nonneg _) (tsum_nonneg fun n ↦ ?_)
  exact mul_nonneg (div_nonneg (pow_nonneg ht n) (Nat.cast_nonneg _)) (integral_nonneg hf)

/-- For a Markov transition kernel $\kappa$ on $E$ and $t \ge 0$, the rate-$1$ Poisson-continuized
semigroup is order-preserving on bounded measurable observables. -/
lemma poissonSemigroup_mono (κ : Kernel E E) [IsMarkovKernel κ] {t : ℝ} (ht : 0 ≤ t)
    {f g : E → ℝ} (hf : IsBoundedMeasurable f) (hg : IsBoundedMeasurable g)
    (hfg : ∀ y, f y ≤ g y) (x : E) :
    poissonSemigroup κ t f x ≤ poissonSemigroup κ t g x := by
  have hsub := poissonSemigroup_sub_fun κ t hg hf x
  have hnn : 0 ≤ poissonSemigroup κ t (g - f) x :=
    poissonSemigroup_nonneg κ ht (fun y ↦ sub_nonneg.mpr (hfg y)) x
  linarith

/-- For a Markov transition kernel $\kappa$ on $E$, any $t \in \mathbb{R}$, and any observable
$f : E \to \mathbb{R}$ bounded in absolute value by $M$, the Poisson-continuized semigroup
satisfies $|(\mathcal{P}_t f)(x)| \le M e^{|t| - t}$ at every $x \in E$. -/
lemma abs_poissonSemigroup_le_exp (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ)
    {f : E → ℝ} {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : E) :
    |poissonSemigroup κ t f x| ≤ M * Real.exp (|t| - t) := by
  rw [poissonSemigroup_apply, abs_mul, abs_of_pos (Real.exp_pos (-t))]
  have hsum := summable_poissonSemigroup_series κ t hfM x
  have hdom : Summable (fun n : ℕ ↦ M * (|t| ^ n / (n.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial |t|).mul_left M
  have hterm_abs : ∀ n : ℕ, |(t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)| ≤
      M * (|t| ^ n / (n.factorial : ℝ)) := by
    intro n
    rw [abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_comm]
    exact mul_le_mul_of_nonneg_right (abs_markovStepOp_le (κ ^ n) hfM x)
      (div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _))
  have hle : |∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)| ≤
      ∑' n : ℕ, M * (|t| ^ n / (n.factorial : ℝ)) := by
    rw [abs_le]
    exact ⟨by
      rw [← tsum_neg]
      exact hdom.neg.tsum_le_tsum (fun n ↦ neg_le_of_abs_le (hterm_abs n)) hsum,
      hsum.tsum_le_tsum (fun n ↦ le_of_abs_le (hterm_abs n)) hdom⟩
  calc
    Real.exp (-t) * |∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)| ≤
        Real.exp (-t) * ∑' n : ℕ, M * (|t| ^ n / (n.factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (Real.exp_nonneg _)
    _ = M * Real.exp (|t| - t) := by
      rw [tsum_mul_left, (NormedSpace.expSeries_div_hasSum_exp |t|).tsum_eq, ← Real.exp_eq_exp_ℝ,
        mul_left_comm, ← Real.exp_add, sub_eq_add_neg, add_comm (-t)]

/-- For a Markov transition kernel $\kappa$ on $E$, $t \ge 0$, and any $f : E \to \mathbb{R}$
bounded in absolute value by $M$, $|(\mathcal{P}_t f)(x)| \le M$ at every $x \in E$. -/
lemma abs_poissonSemigroup_le (κ : Kernel E E) [IsMarkovKernel κ] {t : ℝ} (ht : 0 ≤ t)
    {f : E → ℝ} {M : ℝ} (hfM : ∀ y, |f y| ≤ M) (x : E) :
    |poissonSemigroup κ t f x| ≤ M := by
  simpa [abs_of_nonneg ht] using abs_poissonSemigroup_le_exp κ t hfM x

/-- For a Markov transition kernel $\kappa$ on $E$ and $t \in \mathbb{R}$, the rate-$1$
Poisson-continuized semigroup maps bounded measurable observables to bounded measurable
observables. -/
lemma isBoundedMeasurable_poissonSemigroup (κ : Kernel E E) [IsMarkovKernel κ] (t : ℝ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    IsBoundedMeasurable (poissonSemigroup κ t f) := by
  rcases hf with ⟨hfm, M, hM⟩
  have hmeas_sum : ∀ N : ℕ, Measurable (fun x : E ↦
      ∑ n ∈ Finset.range N, (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)) :=
    fun N ↦ Finset.measurable_sum (Finset.range N) fun n _ ↦
      measurable_const.mul hfm.stronglyMeasurable.integral_kernel.measurable
  have hmeas_tsum : Measurable (fun x : E ↦
      ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * ∫ y, f y ∂((κ ^ n) x)) :=
    measurable_of_tendsto_metrizable hmeas_sum
      (tendsto_pi_nhds.mpr fun x ↦
        (summable_poissonSemigroup_series κ t hM x).hasSum.tendsto_sum_nat)
  exact ⟨measurable_const.mul hmeas_tsum, M * Real.exp (|t| - t),
    abs_poissonSemigroup_le_exp κ t hM⟩

end ProbabilityTheory

end PoissonSemigroupBounds

section PoissonSemigroupChapmanKolmogorov

open MeasureTheory Filter Set
open scoped Topology ProbabilityTheory

namespace ProbabilityTheory

variable {E : Type*} [MeasurableSpace E]

/-- Poisson tail truncation bound: for any sequence $(a_n)_{n \in \mathbb{N}}$ bounded in absolute
value by $M$ and any $t \ge 0$ and $N \in \mathbb{N}$, the shifted Poisson tail satisfies
$\bigl|e^{-t}\sum_{k=0}^\infty \frac{t^{N+1+k}}{(N+1+k)!} a_{N+1+k}\bigr| \le
M e^{-t} \sum_{k=0}^\infty \frac{t^{N+1+k}}{(N+1+k)!}$. -/
theorem abs_exp_neg_mul_tsum_nat_add_le {a : ℕ → ℝ} {M t : ℝ}
    (ha : ∀ n, |a n| ≤ M) (ht : 0 ≤ t) (N : ℕ) :
    |Real.exp (-t) * ∑' k : ℕ, (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) * a (N + 1 + k)| ≤
      M * Real.exp (-t) * ∑' k : ℕ, t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ) := by
  have hsum_full := summable_pow_div_factorial_mul_of_abs_le ha t
  have hsum_tail :
      Summable (fun k : ℕ ↦ (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) * a (N + 1 + k)) := by
    simpa [Nat.add_comm] using (_root_.summable_nat_add_iff (N + 1)).mpr hsum_full
  have hdom_tail : Summable (fun k : ℕ ↦ M * (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ))) := by
    have hdom_full : Summable (fun n : ℕ ↦ M * (t ^ n / (n.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial t).mul_left M
    simpa [Nat.add_comm] using (_root_.summable_nat_add_iff (N + 1)).mpr hdom_full
  have hterm_abs : ∀ k : ℕ,
      |(t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) * a (N + 1 + k)| ≤
        M * (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) := by
    intro k
    have hwt : 0 ≤ t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ) :=
      div_nonneg (pow_nonneg ht _) (Nat.cast_nonneg _)
    rw [abs_mul, abs_of_nonneg hwt, mul_comm]
    exact mul_le_mul_of_nonneg_right (ha _) hwt
  have htsum_abs :
      |∑' k : ℕ, (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) * a (N + 1 + k)| ≤
        ∑' k : ℕ, M * (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) := by
    rw [abs_le]
    exact ⟨by
      rw [← tsum_neg]
      exact hdom_tail.neg.tsum_le_tsum (fun k ↦ neg_le_of_abs_le (hterm_abs k)) hsum_tail,
      hsum_tail.tsum_le_tsum (fun k ↦ le_of_abs_le (hterm_abs k)) hdom_tail⟩
  rw [abs_mul, abs_of_pos (Real.exp_pos (-t))]
  calc
    Real.exp (-t) * |∑' k : ℕ, (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) * a (N + 1 + k)| ≤
        Real.exp (-t) * ∑' k : ℕ, M * (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) :=
      mul_le_mul_of_nonneg_left htsum_abs (Real.exp_nonneg _)
    _ = M * Real.exp (-t) * ∑' k : ℕ, t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ) := by
      rw [tsum_mul_left]
      ring

/-- Splitting formula for a Poisson-weighted bounded sequence at truncation index $N + 1$. -/
theorem exp_neg_mul_tsum_eq_sum_add_tail {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |a n| ≤ M)
    (t : ℝ) (N : ℕ) :
    Real.exp (-t) * (∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) * a n) =
      Real.exp (-t) * (∑ n ∈ Finset.range (N + 1), (t ^ n / (n.factorial : ℝ)) * a n) +
      Real.exp (-t) *
        ∑' k : ℕ, (t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ)) * a (N + 1 + k) := by
  have hsum := summable_pow_div_factorial_mul_of_abs_le ha t
  rw [← hsum.sum_add_tsum_nat_add (N + 1), mul_add]
  simp_rw [Nat.add_comm _ (N + 1)]

/-- Vanishing of the rate-$1$ Poisson upper tail as the truncation horizon $N \to \infty$. -/
theorem tendsto_exp_neg_mul_tsum_nat_add (t : ℝ) :
    Tendsto (fun N : ℕ ↦ Real.exp (-t) * ∑' k : ℕ, t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ))
      atTop (𝓝 0) := by
  have h0 : Tendsto (fun i : ℕ ↦ ∑' k : ℕ, t ^ (k + i) / ((k + i).factorial : ℝ)) atTop (𝓝 0) :=
    tendsto_sum_nat_add (fun n : ℕ ↦ t ^ n / (n.factorial : ℝ))
  have h1 : Tendsto (fun N : ℕ ↦ ∑' k : ℕ, t ^ (N + 1 + k) / ((N + 1 + k).factorial : ℝ))
      atTop (𝓝 0) := by
    refine (h0.comp (tendsto_add_atTop_nat 1)).congr fun N ↦ tsum_congr fun k ↦ ?_
    dsimp only
    rw [Nat.add_comm k (N + 1)]
  simpa using h1.const_mul (Real.exp (-t))

private lemma add_pow_div_factorial_eq_sum_antidiagonal (s t : ℝ) (n : ℕ) :
    (s + t) ^ n / (n.factorial : ℝ) =
      ∑ kl ∈ Finset.antidiagonal n,
        (s ^ kl.1 / (kl.1.factorial : ℝ)) * (t ^ kl.2 / (kl.2.factorial : ℝ)) := by
  rw [(Commute.all s t).add_pow' n, Finset.sum_div]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  rw [nsmul_eq_mul, ← Finset.mem_antidiagonal.mp hkl]
  have hfac : ((kl.1 + kl.2).factorial : ℝ) =
      ((kl.1 + kl.2).choose kl.1 : ℝ) * (kl.1.factorial : ℝ) * (kl.2.factorial : ℝ) := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right kl.1 kl.2)
    rw [Nat.add_sub_cancel_left] at h
    exact_mod_cast h.symm
  have hc_ne : ((kl.1 + kl.2).choose kl.1 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_add_right kl.1 kl.2)).ne'
  rw [hfac]
  field_simp [Nat.factorial_ne_zero, hc_ne]

private lemma tsum_tsum_eq_tsum_sum_antidiagonal {F : ℕ × ℕ → ℝ} (hF : Summable F) :
    (∑' k : ℕ, ∑' l : ℕ, F (k, l)) =
      ∑' n : ℕ, ∑ kl ∈ Finset.antidiagonal n, F kl := by
  let e := Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)
  have hsig : Summable (fun x : Σ n : ℕ, Finset.antidiagonal n ↦ F (e x)) :=
    e.summable_iff.mpr hF
  rw [← hF.tsum_prod, ← e.tsum_eq F, hsig.tsum_sigma' fun _ ↦ (hasSum_fintype _).summable]
  exact tsum_congr fun n ↦ (tsum_fintype _).trans (Finset.sum_coe_sort (Finset.antidiagonal n) F)

/-- Fubini interchange for integrating `ProbabilityTheory.poissonSemigroup` against a finite
measure $\mu$ on $E$. -/
lemma integral_poissonSemigroup (κ : Kernel E E) [IsMarkovKernel κ] {μ : Measure E}
    [IsFiniteMeasure μ] (t : ℝ) {f : E → ℝ} (hf : IsBoundedMeasurable f) :
    ∫ y, poissonSemigroup κ t f y ∂μ =
      Real.exp (-t) * ∑' n : ℕ, (t ^ n / (n.factorial : ℝ)) *
        ∫ y, (∫ z, f z ∂((κ ^ n) y)) ∂μ := by
  obtain ⟨M, hM⟩ := hf.exists_abs_le
  let M' : ℝ := max M 0
  have hfM : ∀ y, |f y| ≤ M' := fun y ↦ (hM y).trans (le_max_left M 0)
  simp_rw [poissonSemigroup_apply, integral_const_mul]
  congr 1
  let F : ℕ → E → ℝ := fun n y ↦ (t ^ n / (n.factorial : ℝ)) * ∫ z, f z ∂((κ ^ n) y)
  have hF_int : ∀ n : ℕ, Integrable (F n) μ :=
    fun n ↦ (isBoundedMeasurable_markovStepOp (κ ^ n) hf).integrable_finite.const_mul _
  have hF_sum : Summable (fun n : ℕ ↦ ∫ y, ‖F n y‖ ∂μ) := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun y ↦ norm_nonneg _) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial |t|).mul_left (M' * μ.real univ))
    calc
      ∫ y, ‖F n y‖ ∂μ ≤ ∫ _, M' * (|t| ^ n / (n.factorial : ℝ)) ∂μ := by
        refine integral_mono (hF_int n).norm (integrable_const _) fun y ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, Nat.abs_cast, mul_comm]
        exact mul_le_mul_of_nonneg_right (abs_markovStepOp_le (κ ^ n) hfM y)
          (div_nonneg (pow_nonneg (abs_nonneg t) n) (Nat.cast_nonneg _))
      _ = (M' * μ.real univ) * (|t| ^ n / (n.factorial : ℝ)) := by
        rw [integral_const, smul_eq_mul]
        ring
  rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum]
  exact tsum_congr fun n ↦ integral_const_mul _ _

/-- Chapman–Kolmogorov semigroup identity for the rate-$1$ Poisson continuization on bounded
measurable observables: $\mathcal{P}_{s+t} f(x) = \mathcal{P}_s(\mathcal{P}_t f)(x)$ for all
$s, t \in \mathbb{R}$ and $x \in E$. -/
theorem poissonSemigroup_add (κ : Kernel E E) [IsMarkovKernel κ] (s t : ℝ)
    {f : E → ℝ} (hf : IsBoundedMeasurable f) (x : E) :
    poissonSemigroup κ (s + t) f x = poissonSemigroup κ s (poissonSemigroup κ t f) x := by
  have hstep : ∀ k : ℕ, ∫ y, poissonSemigroup κ t f y ∂((κ ^ k) x) =
      Real.exp (-t) * ∑' l : ℕ, (t ^ l / (l.factorial : ℝ)) * ∫ z, f z ∂((κ ^ (k + l)) x) := by
    intro k
    rw [integral_poissonSemigroup κ t hf]
    congr 1
    refine tsum_congr fun l ↦ ?_
    congr 1
    rw [← markovStepOp_def (κ ^ l) f, ← markovStepOp_apply (κ ^ k),
      ← markovStepOp_comp (κ ^ l) (κ ^ k) hf x, add_comm k l, ← Kernel.pow_add]
    rfl
  rw [poissonSemigroup_apply κ s]
  simp_rw [hstep]
  have hpull : (∑' k : ℕ, (s ^ k / (k.factorial : ℝ)) *
      (Real.exp (-t) * ∑' l : ℕ, (t ^ l / (l.factorial : ℝ)) * ∫ z, f z ∂((κ ^ (k + l)) x))) =
      Real.exp (-t) * ∑' k : ℕ, ∑' l : ℕ,
        (s ^ k / (k.factorial : ℝ)) * (t ^ l / (l.factorial : ℝ)) *
          ∫ z, f z ∂((κ ^ (k + l)) x) := by
    have hterm : (fun k : ℕ ↦ (s ^ k / (k.factorial : ℝ)) *
        (Real.exp (-t) * ∑' l : ℕ, (t ^ l / (l.factorial : ℝ)) * ∫ z, f z ∂((κ ^ (k + l)) x))) =
        fun k : ℕ ↦ Real.exp (-t) * ∑' l : ℕ,
          (s ^ k / (k.factorial : ℝ)) * (t ^ l / (l.factorial : ℝ)) *
            ∫ z, f z ∂((κ ^ (k + l)) x) := by
      ext k
      have hmul : (∑' l : ℕ, (s ^ k / (k.factorial : ℝ)) * (t ^ l / (l.factorial : ℝ)) *
          ∫ z, f z ∂((κ ^ (k + l)) x)) =
          (s ^ k / (k.factorial : ℝ)) *
            ∑' l : ℕ, (t ^ l / (l.factorial : ℝ)) * ∫ z, f z ∂((κ ^ (k + l)) x) := by
        simp_rw [mul_assoc]
        exact tsum_mul_left
      rw [hmul]
      ring
    rw [hterm, tsum_mul_left]
  rw [hpull, ← mul_assoc, ← Real.exp_add, ← neg_add, poissonSemigroup_apply]
  congr 1
  obtain ⟨M, hM⟩ := hf.exists_abs_le
  have hM0 : 0 ≤ M := (abs_nonneg (f x)).trans (hM x)
  let F : ℕ × ℕ → ℝ := fun kl ↦
    (s ^ kl.1 / (kl.1.factorial : ℝ)) * (t ^ kl.2 / (kl.2.factorial : ℝ)) *
      ∫ z, f z ∂((κ ^ (kl.1 + kl.2)) x)
  have hF_sum : Summable F := by
    have hdom_s : Summable (fun k : ℕ ↦ |s| ^ k / (k.factorial : ℝ)) :=
      Real.summable_pow_div_factorial |s|
    have hdom_t : Summable (fun l : ℕ ↦ M * (|t| ^ l / (l.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial |t|).mul_left M
    have hdom_prod : Summable (fun kl : ℕ × ℕ ↦
        (|s| ^ kl.1 / (kl.1.factorial : ℝ)) * (M * (|t| ^ kl.2 / (kl.2.factorial : ℝ)))) :=
      Summable.mul_of_nonneg hdom_s hdom_t
        (fun k ↦ div_nonneg (pow_nonneg (abs_nonneg s) k) (Nat.cast_nonneg _))
        (fun l ↦ mul_nonneg hM0 (div_nonneg (pow_nonneg (abs_nonneg t) l) (Nat.cast_nonneg _)))
    refine Summable.of_norm_bounded hdom_prod fun kl ↦ ?_
    rw [Real.norm_eq_abs]
    dsimp only [F]
    rw [abs_mul, abs_mul, abs_div, abs_pow, Nat.abs_cast, abs_div, abs_pow, Nat.abs_cast]
    have h1 : 0 ≤ |s| ^ kl.1 / (kl.1.factorial : ℝ) :=
      div_nonneg (pow_nonneg (abs_nonneg s) _) (Nat.cast_nonneg _)
    have h2 : 0 ≤ |t| ^ kl.2 / (kl.2.factorial : ℝ) :=
      div_nonneg (pow_nonneg (abs_nonneg t) _) (Nat.cast_nonneg _)
    calc
      (|s| ^ kl.1 / (kl.1.factorial : ℝ)) * (|t| ^ kl.2 / (kl.2.factorial : ℝ)) *
          |∫ z, f z ∂((κ ^ (kl.1 + kl.2)) x)| ≤
          (|s| ^ kl.1 / (kl.1.factorial : ℝ)) * (|t| ^ kl.2 / (kl.2.factorial : ℝ)) * M :=
        mul_le_mul_of_nonneg_left (abs_markovStepOp_le (κ ^ (kl.1 + kl.2)) hM x)
          (mul_nonneg h1 h2)
      _ = (|s| ^ kl.1 / (kl.1.factorial : ℝ)) * (M * (|t| ^ kl.2 / (kl.2.factorial : ℝ))) := by
        ring
  rw [tsum_tsum_eq_tsum_sum_antidiagonal hF_sum]
  refine tsum_congr fun n ↦ ?_
  rw [add_pow_div_factorial_eq_sum_antidiagonal s t n, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl ↦ ?_
  dsimp only [F]
  rw [Finset.mem_antidiagonal.mp hkl]

end ProbabilityTheory

end PoissonSemigroupChapmanKolmogorov
