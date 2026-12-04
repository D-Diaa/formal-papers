module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import PaperLib.Probability.Queueing.InfiniteServer
public import Mathlib.Probability.Moments.Variance

import PaperLib.InformationTheory.KullbackLeibler.ChiSqMoments
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Kernel.Invariance

/-!
# Poisson Poincaré Inequality and $M/M/\infty$ $L^2$ Dissipation

This module establishes the discrete Poisson Poincaré inequality (Klaassen 1985; Chafaï 2006) on
`ProbabilityTheory.poissonMeasure`, together with its $M/M/\infty$ semigroup gradient commutation,
$L^2$-dissipation and Grönwall variance decay, exact sharpness on the identity observable, and
Pearson $\chi^2$-divergence contraction for `ProbabilityTheory.mmInfKernel`.

For $\lambda \in \mathbb{R}_{\ge 0}$ and $f : \mathbb{N} \to \mathbb{R}$, the discrete Poisson
Dirichlet form is
$$
  \mathcal{E}_\lambda(f)
  = \lambda \sum_{k=0}^\infty \mathrm{Po}(\lambda)(\{k\})\,(f(k + 1) - f(k))^2.
$$
Using the exact commutation identity
$A_t f(k + 1) - A_t f(k) = e^{-\mu t}\,A_t(\Delta f)(k)$ for the $M/M/\infty$ Mehler semigroup
`ProbabilityTheory.mmInfSemigroup`, we obtain exponential Dirichlet-form contraction, smooth
$L^2$-variance dissipation $\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Var}(A_t f) =
-2\mu\,\mathcal{E}_{\lambda / \mu}(A_t f)$, conditional and unconditional exponential variance and
$\chi^2$-divergence decay, and the sharp inequality $\mathrm{Var}_{\mathrm{Po}(\lambda)}(f) \le
\mathcal{E}_\lambda(f)$ for every $f \in L^2(\mathrm{Po}(\lambda))$ of finite Dirichlet energy.

## Main declarations

* `ProbabilityTheory.poissonDirichletForm`: discrete Poisson Dirichlet form
  $\mathcal{E}_\lambda(f)$ on `ProbabilityTheory.poissonMeasure`, with basic API and integration
  by parts `ProbabilityTheory.poissonDirichletForm_eq_neg_inner_of_bdd`.
* `ProbabilityTheory.mmInfSemigroup_succ_sub` and
  `ProbabilityTheory.poissonDirichletForm_mmInfSemigroup_le`: forward-difference commutation and
  exponential Dirichlet-form contraction under `ProbabilityTheory.mmInfSemigroup`.
* `ProbabilityTheory.integrable_mmInfSemigroup`, `ProbabilityTheory.integral_mmInfSemigroup`,
  `ProbabilityTheory.memLp_two_mmInfSemigroup`, `ProbabilityTheory.integral_sq_mmInfSemigroup_le`:
  $L^1$/$L^2$ invariance and contraction of `ProbabilityTheory.mmInfSemigroup`.
* `ProbabilityTheory.hasDerivAt_tsum_mmInfSemigroup_sq_of_bdd`,
  `ProbabilityTheory.hasDerivAt_variance_mmInfSemigroup_of_bdd`,
  `ProbabilityTheory.variance_mmInfSemigroup_le_of_poincare`: smooth $L^2$-dissipation and
  Grönwall variance decay from any Poincaré constant on bounded observables, extended to $L^2$.
* `ProbabilityTheory.variance_le_poissonDirichletForm`,
  `ProbabilityTheory.variance_natCast_eq_poissonDirichletForm`,
  `ProbabilityTheory.exists_poissonDirichletForm_lt_variance_of_lt_one`: the Poisson Poincaré
  inequality and exact constant-$1$ sharpness on $k \mapsto k$.
* `ProbabilityTheory.variance_mmInfSemigroup_le`,
  `ProbabilityTheory.chiSqDiv_comp_mmInfKernel_le_of_poincare`,
  `ProbabilityTheory.chiSqDiv_comp_mmInfKernel_le`: sharp $L^2$ variance and Pearson
  $\chi^2$-divergence exponential contraction for the $M/M/\infty$ Markov kernel.
-/

public section

open Finset Filter MeasureTheory Real
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Discrete Poisson Dirichlet form and integration by parts -/

section PoissonDirichletForm

/-- The discrete Poisson Dirichlet form
$\mathcal{E}_\lambda(f) = \lambda \sum_{k=0}^\infty \mathrm{Po}(\lambda)(\{k\})(f(k + 1) - f(k))^2$
associated with `ProbabilityTheory.poissonMeasure lam`. -/
noncomputable def poissonDirichletForm (lam : NNReal) (f : ℕ → ℝ) : ℝ :=
  (lam : ℝ) * ∑' k : ℕ, (poissonMeasure lam).real {k} * (f (k + 1) - f k) ^ 2

/-- Definitional equation for `ProbabilityTheory.poissonDirichletForm`. -/
theorem poissonDirichletForm_def (lam : NNReal) (f : ℕ → ℝ) :
    poissonDirichletForm lam f =
      (lam : ℝ) * ∑' k : ℕ, (poissonMeasure lam).real {k} * (f (k + 1) - f k) ^ 2 := by
  rfl

/-- The Poisson Dirichlet form is nonnegative for every rate $\lambda \in \mathbb{R}_{\ge 0}$ and
observable $f : \mathbb{N} \to \mathbb{R}$. -/
theorem poissonDirichletForm_nonneg (lam : NNReal) (f : ℕ → ℝ) :
    0 ≤ poissonDirichletForm lam f := by
  rw [poissonDirichletForm_def]
  exact mul_nonneg lam.coe_nonneg (tsum_nonneg fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))

/-- At rate $\lambda = 0$, the Poisson Dirichlet form vanishes identically. -/
@[simp]
theorem poissonDirichletForm_zero_rate (f : ℕ → ℝ) : poissonDirichletForm 0 f = 0 := by
  simp [poissonDirichletForm_def]

/-- The Poisson Dirichlet form vanishes on every constant observable. -/
@[simp]
theorem poissonDirichletForm_const (lam : NNReal) (c : ℝ) :
    poissonDirichletForm lam (fun _ ↦ c) = 0 := by
  simp [poissonDirichletForm_def]

/-- The Poisson Dirichlet form is invariant under adding a constant to the observable. -/
@[simp]
theorem poissonDirichletForm_add_const (lam : NNReal) (f : ℕ → ℝ) (c : ℝ) :
    poissonDirichletForm lam (fun k ↦ f k + c) = poissonDirichletForm lam f := by
  simp only [poissonDirichletForm_def, add_sub_add_right_eq_sub]

/-- The Poisson Dirichlet form is invariant under subtracting a constant from the observable. -/
@[simp]
theorem poissonDirichletForm_sub_const (lam : NNReal) (f : ℕ → ℝ) (c : ℝ) :
    poissonDirichletForm lam (fun k ↦ f k - c) = poissonDirichletForm lam f := by
  simp only [poissonDirichletForm_def, sub_sub_sub_cancel_right]

/-- The Poisson Dirichlet form is invariant under negation of the observable. -/
@[simp]
theorem poissonDirichletForm_neg (lam : NNReal) (f : ℕ → ℝ) :
    poissonDirichletForm lam (-f) = poissonDirichletForm lam f := by
  simp only [poissonDirichletForm_def, Pi.neg_apply]
  congr 1; exact tsum_congr fun _ ↦ by ring

/-- Quadratic homogeneity of the Poisson Dirichlet form under scalar multiplication:
$\mathcal{E}_\lambda(c f) = c^2\,\mathcal{E}_\lambda(f)$. -/
@[simp]
theorem poissonDirichletForm_smul (lam : NNReal) (c : ℝ) (f : ℕ → ℝ) :
    poissonDirichletForm lam (c • f) = c ^ 2 * poissonDirichletForm lam f := by
  rw [poissonDirichletForm_def, poissonDirichletForm_def]
  have hterm : (fun k : ℕ ↦ (poissonMeasure lam).real {k} * ((c • f) (k + 1) - (c • f) k) ^ 2) =
      fun k : ℕ ↦ c ^ 2 * ((poissonMeasure lam).real {k} * (f (k + 1) - f k) ^ 2) := by
    ext k; simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hterm, tsum_mul_left]; ring

private lemma summable_poissonMeasure_real (r : NNReal) :
    Summable fun k : ℕ ↦ (poissonMeasure r).real {k} :=
  (summable_mmInfPoissonPMF (r : ℝ)).congr fun k ↦ mmInfPoissonPMF_coe_nnreal r k

private lemma tsum_poissonMeasure_real (r : NNReal) :
    (∑' k : ℕ, (poissonMeasure r).real {k}) = 1 := by
  simp_rw [← mmInfPoissonPMF_coe_nnreal]; exact tsum_mmInfPoissonPMF r.coe_nonneg

/-- Evaluation of `ProbabilityTheory.poissonDirichletForm` on the identity observable
$k \mapsto k$: $\mathcal{E}_\lambda(k \mapsto k) = \lambda$. -/
theorem poissonDirichletForm_natCast (lam : NNReal) :
    poissonDirichletForm lam (fun k : ℕ ↦ (k : ℝ)) = lam := by
  rw [poissonDirichletForm_def]
  have hterm : (fun k : ℕ ↦ (poissonMeasure lam).real {k} * (((k + 1 : ℕ) : ℝ) - (k : ℝ)) ^ 2) =
      fun k : ℕ ↦ (poissonMeasure lam).real {k} := by
    ext k; push_cast; ring
  rw [hterm, tsum_poissonMeasure_real, mul_one]

private lemma mul_mu_poissonMeasure_succ (lam mu : NNReal) (hmu : 0 < (mu : ℝ)) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * (mu : ℝ) * (poissonMeasure (lam / mu)).real {k + 1} =
      (lam : ℝ) * (poissonMeasure (lam / mu)).real {k} := by
  rw [← mmInfPoissonPMF_coe_nnreal, ← mmInfPoissonPMF_coe_nnreal, NNReal.coe_div]
  have h := congrArg (· * (mu : ℝ))
    (mmInfPoissonPMF_succ_mul (div_nonneg lam.coe_nonneg hmu.le) k)
  linear_combination h +
    mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) k * div_mul_cancel₀ (lam : ℝ) hmu.ne'

/-- Bilinear integration by parts for the $M/M/\infty$ generator against the stationary Poisson
measure $\mathrm{Po}(\lambda / \mu)$ on bounded observables when $\mu > 0$:
$\sum_{k=0}^\infty \mathrm{Po}(\lambda / \mu)(\{k\})\,f(k)\,(-\mathcal{M}_{\lambda, \mu} g(k)) =
\lambda \sum_{k=0}^\infty \mathrm{Po}(\lambda / \mu)(\{k\})\,(f(k + 1) - f(k))(g(k + 1) - g(k))$. -/
theorem tsum_poissonMeasure_mul_neg_mmInfGenerator_of_bdd (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {f g : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) (hg : ∃ C : ℝ, ∀ k : ℕ, |g k| ≤ C) :
    (∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} * f k *
        (-mmInfGenerator (lam : ℝ) (mu : ℝ) g k)) =
      (lam : ℝ) * ∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} *
        (f (k + 1) - f k) * (g (k + 1) - g k) := by
  rcases hf with ⟨Cf, hCf⟩; rcases hg with ⟨Cg, hCg⟩
  have hCf0 : 0 ≤ Cf := (abs_nonneg (f 0)).trans (hCf 0)
  have hdg : ∀ k : ℕ, |g (k + 1) - g k| ≤ 2 * Cg := fun k ↦ by
    linarith [abs_sub (g (k + 1)) (g k), hCg (k + 1), hCg k]
  let a : ℕ → ℝ := fun k ↦
    (poissonMeasure (lam / mu)).real {k} * f k * ((lam : ℝ) * (g k - g (k + 1)))
  let b : ℕ → ℝ := fun k ↦
    (poissonMeasure (lam / mu)).real {k} * f k * ((k : ℝ) * (mu : ℝ) * (g k - g (k - 1)))
  have hbd_step (u : ℝ) (hu : |u| ≤ Cf) (k : ℕ) :
      (poissonMeasure (lam / mu)).real {k} * (|u| * ((lam : ℝ) * |g (k + 1) - g k|)) ≤
        Cf * ((lam : ℝ) * (2 * Cg)) * (poissonMeasure (lam / mu)).real {k} := by
    have h1 : |u| * ((lam : ℝ) * |g (k + 1) - g k|) ≤ Cf * ((lam : ℝ) * (2 * Cg)) :=
      mul_le_mul hu (mul_le_mul_of_nonneg_left (hdg k) lam.coe_nonneg) (by positivity) hCf0
    simpa [mul_comm] using
      mul_le_mul_of_nonneg_left h1 (measureReal_nonneg (μ := poissonMeasure (lam / mu)) (s := {k}))
  have ha : Summable a := by
    refine Summable.of_norm_bounded
      ((summable_poissonMeasure_real (lam / mu)).mul_left (Cf * ((lam : ℝ) * (2 * Cg)))) fun k ↦ ?_
    simp only [a, Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg lam.coe_nonneg]
    rw [abs_sub_comm, mul_assoc]; exact hbd_step (f k) (hCf k) k
  have hb_shift : Summable fun k : ℕ ↦ b (k + 1) := by
    refine Summable.of_norm_bounded
      ((summable_poissonMeasure_real (lam / mu)).mul_left (Cf * ((lam : ℝ) * (2 * Cg)))) fun k ↦ ?_
    have heq : b (k + 1) = (poissonMeasure (lam / mu)).real {k} *
        (f (k + 1) * ((lam : ℝ) * (g (k + 1) - g k))) := by
      simp only [b, Nat.add_sub_cancel]
      linear_combination f (k + 1) * (g (k + 1) - g k) * mul_mu_poissonMeasure_succ lam mu hmu k
    rw [heq, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg lam.coe_nonneg]
    exact hbd_step (f (k + 1)) (hCf (k + 1)) k
  have hb : Summable b := (summable_nat_add_iff 1).mp hb_shift
  have hsplit : (fun k : ℕ ↦ (poissonMeasure (lam / mu)).real {k} * f k *
      (-mmInfGenerator (lam : ℝ) (mu : ℝ) g k)) = fun k ↦ a k + b k := by
    ext k; simp only [a, b, mmInfGenerator_apply]; ring
  rw [hsplit, ha.tsum_add hb, hb.tsum_eq_zero_add]
  have hb0 : b 0 = 0 := by simp [b]
  rw [hb0, zero_add, ← ha.tsum_add hb_shift, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  simp only [a, b, Nat.add_sub_cancel]
  linear_combination f (k + 1) * (g (k + 1) - g k) * mul_mu_poissonMeasure_succ lam mu hmu k

/-- Dirichlet-form representation via the $M/M/\infty$ generator on bounded observables: for
$\lambda \in \mathbb{R}_{\ge 0}$, $\mu > 0$, and bounded $f : \mathbb{N} \to \mathbb{R}$,
$\mu\,\mathcal{E}_{\lambda / \mu}(f) =
\sum_{k=0}^\infty \mathrm{Po}(\lambda / \mu)(\{k\})\,f(k)\,(-\mathcal{M}_{\lambda, \mu} f(k))$. -/
theorem poissonDirichletForm_eq_neg_inner_of_bdd (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    (mu : ℝ) * poissonDirichletForm (lam / mu) f =
      ∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} * f k *
        (-mmInfGenerator (lam : ℝ) (mu : ℝ) f k) := by
  rw [tsum_poissonMeasure_mul_neg_mmInfGenerator_of_bdd lam mu hmu hf hf, poissonDirichletForm_def,
    NNReal.coe_div, ← mul_assoc, mul_div_cancel₀ _ hmu.ne']
  congr 1; exact tsum_congr fun _ ↦ by ring

end PoissonDirichletForm

/-! ### 2. Forward-difference commutation and $L^2$ semigroup contraction -/

section CommutationAndL2Contraction

/-- Pascal recurrence at $n = 0$ for the Binomial–Poisson convolution:
$H_{k + 1}(a, b, 0) = (1 - a)\,H_k(a, b, 0)$. -/
theorem mmInfBinomPoissonConv_succ_zero (k : ℕ) (a b : ℝ) :
    mmInfBinomPoissonConv (k + 1) a b 0 = (1 - a) * mmInfBinomPoissonConv k a b 0 := by
  simp only [mmInfBinomPoissonConv_apply, zero_add, range_one, sum_singleton, Nat.sub_zero,
    mmInfBinomialPMF_succ_zero]; ring

/-- Pascal recurrence at $n + 1$ for the Binomial–Poisson convolution:
$H_{k + 1}(a, b, n + 1) = (1 - a)\,H_k(a, b, n + 1) + a\,H_k(a, b, n)$. -/
theorem mmInfBinomPoissonConv_succ_succ (k n : ℕ) (a b : ℝ) :
    mmInfBinomPoissonConv (k + 1) a b (n + 1) =
      (1 - a) * mmInfBinomPoissonConv k a b (n + 1) + a * mmInfBinomPoissonConv k a b n := by
  rw [mmInfBinomPoissonConv_apply, mmInfBinomPoissonConv_apply, mmInfBinomPoissonConv_apply,
    sum_range_succ' _ (n + 1), sum_range_succ' (fun j ↦ mmInfBinomialPMF k a j *
      mmInfPoissonPMF b (n + 1 - j)) (n + 1)]
  simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, mmInfBinomialPMF_succ_zero,
    mmInfBinomialPMF_succ_succ]
  have hsum :
      (∑ j ∈ range (n + 1), (a * mmInfBinomialPMF k a j +
          (1 - a) * mmInfBinomialPMF k a (j + 1)) * mmInfPoissonPMF b (n - j)) =
        a * (∑ j ∈ range (n + 1), mmInfBinomialPMF k a j * mmInfPoissonPMF b (n - j)) +
          (1 - a) * (∑ j ∈ range (n + 1),
            mmInfBinomialPMF k a (j + 1) * mmInfPoissonPMF b (n - j)) := by
    simp only [add_mul, sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; ring

/-- Forward-difference commutation identity for `ProbabilityTheory.mmInfSemigroup` under row-wise
summability: $(A_t f)(k + 1) - (A_t f)(k) = e^{-\mu t}\,(A_t(\Delta f))(k)$. -/
theorem mmInfSemigroup_succ_sub_of_summable (lam mu t : ℝ) {f : ℕ → ℝ} (k : ℕ)
    (hf0 : Summable fun n : ℕ ↦ f n * mmInfTransitionProb lam mu t k n)
    (hf1 : Summable fun n : ℕ ↦ f (n + 1) * mmInfTransitionProb lam mu t k n) :
    mmInfSemigroup lam mu t f (k + 1) - mmInfSemigroup lam mu t f k =
      exp (-mu * t) * mmInfSemigroup lam mu t (fun n ↦ f (n + 1) - f n) k := by
  set p : ℝ := mmInfSurvivalProb mu t
  have hshift : Summable fun n : ℕ ↦ f (n + 1) * mmInfTransitionProb lam mu t k (n + 1) :=
    (summable_nat_add_iff 1).mpr hf0
  have hterm : ∀ n : ℕ, f (n + 1) * mmInfTransitionProb lam mu t (k + 1) (n + 1) =
      (1 - p) * (f (n + 1) * mmInfTransitionProb lam mu t k (n + 1)) +
        p * (f (n + 1) * mmInfTransitionProb lam mu t k n) := fun n ↦ by
    rw [mmInfTransitionProb_apply, mmInfBinomPoissonConv_succ_succ]
    simp only [mmInfTransitionProb_apply, p]; ring
  have hsucc_shift :
      Summable fun n : ℕ ↦ f (n + 1) * mmInfTransitionProb lam mu t (k + 1) (n + 1) :=
    ((hshift.mul_left (1 - p)).add (hf1.mul_left p)).congr fun n ↦ (hterm n).symm
  have hsucc : Summable fun n : ℕ ↦ f n * mmInfTransitionProb lam mu t (k + 1) n :=
    (summable_nat_add_iff 1).mp hsucc_shift
  have hPsucc : mmInfSemigroup lam mu t f (k + 1) =
      (1 - p) * mmInfSemigroup lam mu t f k +
        p * mmInfSemigroup lam mu t (fun n ↦ f (n + 1)) k := by
    rw [mmInfSemigroup_apply, hsucc.tsum_eq_zero_add]
    have h0 : f 0 * mmInfTransitionProb lam mu t (k + 1) 0 =
        (1 - p) * (f 0 * mmInfTransitionProb lam mu t k 0) := by
      rw [mmInfTransitionProb_apply, mmInfBinomPoissonConv_succ_zero]
      simp only [mmInfTransitionProb_apply, p]; ring
    rw [h0, tsum_congr hterm, (hshift.mul_left (1 - p)).tsum_add (hf1.mul_left p),
      tsum_mul_left, tsum_mul_left, mmInfSemigroup_apply, hf0.tsum_eq_zero_add,
      mmInfSemigroup_apply]
    ring
  have hdiff : mmInfSemigroup lam mu t (fun n ↦ f (n + 1) - f n) k =
      mmInfSemigroup lam mu t (fun n ↦ f (n + 1)) k - mmInfSemigroup lam mu t f k := by
    rw [mmInfSemigroup_apply, mmInfSemigroup_apply, mmInfSemigroup_apply, ← hf1.tsum_sub hf0]
    exact tsum_congr fun _ ↦ by ring
  rw [hPsucc, hdiff, show p = exp (-mu * t) from rfl]; ring

/-- Forward-difference commutation identity for `ProbabilityTheory.mmInfSemigroup` on bounded
observables: for $\lambda, \mu, t \ge 0$ and bounded $f : \mathbb{N} \to \mathbb{R}$,
$(A_t f)(k + 1) - (A_t f)(k) = e^{-\mu t}\,(A_t(\Delta f))(k)$. -/
theorem mmInfSemigroup_succ_sub {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    mmInfSemigroup lam mu t f (k + 1) - mmInfSemigroup lam mu t f k =
      exp (-mu * t) * mmInfSemigroup lam mu t (fun n ↦ f (n + 1) - f n) k := by
  rcases hf with ⟨C, hC⟩
  exact mmInfSemigroup_succ_sub_of_summable lam mu t k
    (summable_mul_mmInfTransitionProb_of_bdd hlam hmu ht ⟨C, hC⟩ k)
    (summable_mul_mmInfTransitionProb_of_bdd hlam hmu ht ⟨C, fun n ↦ hC (n + 1)⟩ k)

/-- Sup-norm contractivity of `ProbabilityTheory.mmInfSemigroup`: if $|f(n)| \le C$ for all
$n \in \mathbb{N}$ and $\lambda, \mu, t \ge 0$, then $|(A_t f)(k)| \le C$ for every
$k \in \mathbb{N}$. -/
theorem abs_mmInfSemigroup_le_of_bdd {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    {f : ℕ → ℝ} {C : ℝ} (hC : ∀ n : ℕ, |f n| ≤ C) (k : ℕ) :
    |mmInfSemigroup lam mu t f k| ≤ C := by
  have hle : ∀ n : ℕ, ‖f n * mmInfTransitionProb lam mu t k n‖ ≤
      C * mmInfTransitionProb lam mu t k n := fun n ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mmInfTransitionProb_nonneg lam hmu ht k n)]
    exact mul_le_mul_of_nonneg_right (hC n) (mmInfTransitionProb_nonneg lam hmu ht k n)
  have hCsum := ((hasSum_mmInfTransitionProb hlam hmu ht k).mul_left C).summable
  have hsum_norm : Summable fun n : ℕ ↦ ‖f n * mmInfTransitionProb lam mu t k n‖ :=
    Summable.of_norm_bounded hCsum fun n ↦ by rw [norm_norm]; exact hle n
  calc |mmInfSemigroup lam mu t f k|
    _ = ‖∑' n : ℕ, f n * mmInfTransitionProb lam mu t k n‖ := by
      rw [mmInfSemigroup_apply, Real.norm_eq_abs]
    _ ≤ ∑' n : ℕ, ‖f n * mmInfTransitionProb lam mu t k n‖ := norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' n : ℕ, C * mmInfTransitionProb lam mu t k n := hsum_norm.tsum_le_tsum hle hCsum
    _ = C := by rw [tsum_mul_left, tsum_mmInfTransitionProb hlam hmu ht k, mul_one]

/-- Jensen / Cauchy–Schwarz inequality for `ProbabilityTheory.mmInfSemigroup`: when
$\lambda, \mu, t \ge 0$ and both $n \mapsto f(n) P_t(k, n)$ and $n \mapsto f(n)^2 P_t(k, n)$ are
summable, $((A_t f)(k))^2 \le (A_t (f^2))(k)$. -/
theorem mmInfSemigroup_sq_le {lam mu t : ℝ} (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (ht : 0 ≤ t)
    {f : ℕ → ℝ} (k : ℕ)
    (hf1 : Summable fun n : ℕ ↦ f n * mmInfTransitionProb lam mu t k n)
    (hf2 : Summable fun n : ℕ ↦ f n ^ 2 * mmInfTransitionProb lam mu t k n) :
    (mmInfSemigroup lam mu t f k) ^ 2 ≤ mmInfSemigroup lam mu t (fun n ↦ f n ^ 2) k := by
  set c : ℝ := mmInfSemigroup lam mu t f k
  have hP := summable_mmInfTransitionProb lam mu t k
  have hnonneg : 0 ≤ ∑' n : ℕ, (f n - c) ^ 2 * mmInfTransitionProb lam mu t k n :=
    tsum_nonneg fun n ↦ mul_nonneg (sq_nonneg _) (mmInfTransitionProb_nonneg lam hmu ht k n)
  have hexpand : (fun n : ℕ ↦ (f n - c) ^ 2 * mmInfTransitionProb lam mu t k n) =
      fun n : ℕ ↦ (f n ^ 2 * mmInfTransitionProb lam mu t k n -
        2 * c * (f n * mmInfTransitionProb lam mu t k n)) +
          c ^ 2 * mmInfTransitionProb lam mu t k n := by ext n; ring
  rw [hexpand, (hf2.sub (hf1.mul_left (2 * c))).tsum_add (hP.mul_left (c ^ 2)),
    hf2.tsum_sub (hf1.mul_left (2 * c)), tsum_mul_left, tsum_mul_left,
    tsum_mmInfTransitionProb hlam hmu ht k] at hnonneg
  change 0 ≤ mmInfSemigroup lam mu t (fun n ↦ f n ^ 2) k - 2 * c * c + c ^ 2 * 1 at hnonneg
  linarith

private lemma integral_poissonMeasure_eq_tsum (r : NNReal) (f : ℕ → ℝ) :
    ∫ k : ℕ, f k ∂poissonMeasure r = ∑' k : ℕ, (poissonMeasure r).real {k} * f k := by
  rw [integral_poissonMeasure]
  exact tsum_congr fun k ↦ by rw [smul_eq_mul, poissonMeasure_real_singleton]

private lemma integrable_poissonMeasure_iff_summable (r : NNReal) (f : ℕ → ℝ) :
    Integrable f (poissonMeasure r) ↔
      Summable fun k : ℕ ↦ (poissonMeasure r).real {k} * |f k| := by
  rw [integrable_poissonMeasure_iff]; simp_rw [Real.norm_eq_abs, poissonMeasure_real_singleton]

private lemma memLp_two_poissonMeasure_iff (r : NNReal) (f : ℕ → ℝ) :
    MemLp f 2 (poissonMeasure r) ↔
      Summable fun k : ℕ ↦ (poissonMeasure r).real {k} * f k ^ 2 := by
  rw [memLp_two_iff_integrable_sq Measurable.of_discrete.aestronglyMeasurable,
    integrable_poissonMeasure_iff_summable]
  simp_rw [abs_sq]

private lemma memLp_two_poissonMeasure_of_bdd (r : NNReal) {f : ℕ → ℝ}
    (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) : MemLp f 2 (poissonMeasure r) := by
  rcases hf with ⟨C, hC⟩
  rw [memLp_two_poissonMeasure_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) (fun k ↦ ?_)
    ((summable_poissonMeasure_real r).mul_right (C ^ 2))
  exact mul_le_mul_of_nonneg_left
    (by rw [← sq_abs (f k)]; exact pow_le_pow_left₀ (abs_nonneg _) (hC k) 2) measureReal_nonneg

/-- Row-wise absolute summability of $n \mapsto |f(n)|\,P_t(k, n)$ for every observable
$f \in L^1(\mathrm{Po}(\lambda / \mu))$ when $\mu > 0$ and $t \ge 0$. -/
theorem summable_abs_mul_mmInfTransitionProb_of_integrable (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (lam / mu))) (k : ℕ) :
    Summable fun n : ℕ ↦ |f n| * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n := by
  by_cases hlam : lam = 0
  · subst hlam
    refine summable_of_ne_finset_zero (s := range (k + 1)) fun n hn ↦ ?_
    rw [mem_range, not_lt] at hn
    have hP0 : mmInfTransitionProb (0 : ℝ) (mu : ℝ) t k n = 0 := by
      rw [mmInfTransitionProb_apply, mmInfArrivalMean_zero_left, mmInfBinomPoissonConv_apply]
      refine sum_eq_zero fun j hj ↦ ?_
      rw [mem_range, Nat.lt_succ_iff] at hj
      by_cases hjk : j ≤ k
      · have hne : n - j ≠ 0 := by omega
        simp [mmInfPoissonPMF_zero_left, hne]
      · rw [mmInfBinomialPMF_of_lt _ (not_le.mp hjk), zero_mul]
    rw [NNReal.coe_zero, hP0, mul_zero]
  · have hρ_pos : 0 < lam / mu := div_pos (pos_iff_ne_zero.mpr hlam) (NNReal.coe_pos.mp hmu)
    have hpk : 0 < (poissonMeasure (lam / mu)).real {k} :=
      poissonMeasure_real_singleton_pos k hρ_pos
    have hhf := (integrable_poissonMeasure_iff_summable (lam / mu) f).mp hf
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (abs_nonneg _)
        (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg ht k n))
      (fun n ↦ ?_) (hhf.div_const ((poissonMeasure (lam / mu)).real {k}))
    rw [le_div_iff₀ hpk]
    have hrev := mmInfTransitionProb_reversible lam.coe_nonneg hmu ht n k
    rw [← NNReal.coe_div, mmInfPoissonPMF_coe_nnreal, mmInfPoissonPMF_coe_nnreal] at hrev
    calc |f n| * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n *
          (poissonMeasure (lam / mu)).real {k}
      _ = |f n| * (mmInfTransitionProb (lam : ℝ) (mu : ℝ) t n k *
            (poissonMeasure (lam / mu)).real {n}) := by rw [mul_assoc, hrev]
      _ ≤ |f n| * (1 * (poissonMeasure (lam / mu)).real {n}) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right
            (mmInfTransitionProb_le_one lam.coe_nonneg mu.coe_nonneg ht n k)
            measureReal_nonneg) (abs_nonneg _)
      _ = (poissonMeasure (lam / mu)).real {n} * |f n| := by ring

private lemma summable_mul_mmInfTransitionProb_of_integrable (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (lam / mu))) (k : ℕ) :
    Summable fun n : ℕ ↦ f n * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n :=
  Summable.of_norm_bounded (summable_abs_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hf k)
    fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg ht k n)]

private lemma summable_prod_poisson_mmInfTransitionProb (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (lam / mu))) :
    Summable fun p : ℕ × ℕ ↦
      ‖(poissonMeasure (lam / mu)).real {p.1} *
        (f p.2 * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t p.1 p.2)‖ := by
  have hhf := (integrable_poissonMeasure_iff_summable (lam / mu) f).mp hf
  rw [← (Equiv.prodComm ℕ ℕ).summable_iff]
  dsimp only [Function.comp_def, Equiv.prodComm_apply, Prod.swap]
  rw [summable_prod_of_nonneg fun _ ↦ norm_nonneg _]
  have hcol : ∀ n : ℕ, HasSum
      (fun k : ℕ ↦ ‖(poissonMeasure (lam / mu)).real {k} *
        (f n * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n)‖)
      ((poissonMeasure (lam / mu)).real {n} * |f n|) := fun n ↦ by
    have heq : (fun k : ℕ ↦ ‖(poissonMeasure (lam / mu)).real {k} *
        (f n * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n)‖) =
        fun k : ℕ ↦ |f n| * (mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) k *
          mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n) := by
      ext k
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
        abs_of_nonneg (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg ht k n),
        ← NNReal.coe_div, mmInfPoissonPMF_coe_nnreal]; ring
    rw [heq]
    have hstat : HasSum (fun k : ℕ ↦ mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) k *
        mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n)
        (mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) n) := by
      have hrev : (fun k : ℕ ↦ mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) k *
          mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n) =
          fun k : ℕ ↦ mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) n *
            mmInfTransitionProb (lam : ℝ) (mu : ℝ) t n k := by
        ext k; rw [mul_comm, mmInfTransitionProb_reversible lam.coe_nonneg hmu ht, mul_comm]
      rw [hrev]
      simpa using (hasSum_mmInfTransitionProb lam.coe_nonneg mu.coe_nonneg ht n).mul_left
        (mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) n)
    have hmul := hstat.mul_left |f n|
    rw [← NNReal.coe_div, mmInfPoissonPMF_coe_nnreal, mul_comm] at hmul
    exact hmul
  exact ⟨fun n ↦ (hcol n).summable, hhf.congr fun n ↦ (hcol n).tsum_eq.symm⟩

/-- $L^1$-preservation of `ProbabilityTheory.mmInfSemigroup`: for $\mu > 0$, $t \ge 0$, and
$f \in L^1(\mathrm{Po}(\lambda / \mu))$, the evolved observable $A_t f$ is integrable with respect
to $\mathrm{Po}(\lambda / \mu)$. -/
theorem integrable_mmInfSemigroup (lam mu : NNReal) (hmu : 0 < (mu : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (lam / mu))) :
    Integrable (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) (poissonMeasure (lam / mu)) := by
  have hprod := summable_prod_poisson_mmInfTransitionProb lam mu hmu ht hf
  have houter := ((summable_prod_of_nonneg fun _ ↦ norm_nonneg _).mp hprod).2
  rw [integrable_poissonMeasure_iff_summable]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (abs_nonneg _))
    (fun k ↦ ?_) houter
  have hrow : Summable fun n : ℕ ↦ ‖f n * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n‖ :=
    (summable_abs_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hf k).congr fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg ht k n)]
  calc (poissonMeasure (lam / mu)).real {k} * |mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k|
    _ ≤ (poissonMeasure (lam / mu)).real {k} *
          ∑' n : ℕ, ‖f n * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n‖ :=
      mul_le_mul_of_nonneg_left (by
        rw [mmInfSemigroup_apply, ← Real.norm_eq_abs]
        exact norm_tsum_le_tsum_norm hrow) measureReal_nonneg
    _ = ∑' n : ℕ, ‖(poissonMeasure (lam / mu)).real {k} *
          (f n * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n)‖ := by
      rw [← tsum_mul_left]
      exact tsum_congr fun n ↦ by
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg]

/-- Expectation invariance of `ProbabilityTheory.mmInfSemigroup` under the stationary Poisson
measure $\mathrm{Po}(\lambda / \mu)$: for $\mu > 0$, $t \ge 0$, and
$f \in L^1(\mathrm{Po}(\lambda / \mu))$,
$\int A_t f\,\mathrm{d}\mathrm{Po}(\lambda / \mu) = \int f\,\mathrm{d}\mathrm{Po}(\lambda / \mu)$.
-/
theorem integral_mmInfSemigroup (lam mu : NNReal) (hmu : 0 < (mu : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : Integrable f (poissonMeasure (lam / mu))) :
    ∫ k : ℕ, mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k ∂poissonMeasure (lam / mu) =
      ∫ k : ℕ, f k ∂poissonMeasure (lam / mu) := by
  let g : ℕ → ℕ → ℝ := fun k n ↦
    (poissonMeasure (lam / mu)).real {k} * (f n * mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n)
  have hg : Summable (Function.uncurry g) :=
    (summable_prod_poisson_mmInfTransitionProb lam mu hmu ht hf).of_norm
  rw [integral_poissonMeasure_eq_tsum, integral_poissonMeasure_eq_tsum]
  calc ∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} * mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k
    _ = ∑' k : ℕ, ∑' n : ℕ, g k n :=
      tsum_congr fun k ↦ by rw [mmInfSemigroup_apply, ← tsum_mul_left]
    _ = ∑' n : ℕ, ∑' k : ℕ, g k n := hg.tsum_comm.symm
    _ = ∑' n : ℕ, (poissonMeasure (lam / mu)).real {n} * f n := by
      refine tsum_congr fun n ↦ ?_
      have hinner : (fun k : ℕ ↦ g k n) = fun k : ℕ ↦ f n *
          (mmInfPoissonPMF ((lam : ℝ) / (mu : ℝ)) k *
            mmInfTransitionProb (lam : ℝ) (mu : ℝ) t k n) := by
        ext k; simp only [g]; rw [← NNReal.coe_div, mmInfPoissonPMF_coe_nnreal]; ring
      rw [hinner, tsum_mul_left,
        tsum_mmInfPoissonPMF_mul_mmInfTransitionProb lam.coe_nonneg hmu ht n,
        ← NNReal.coe_div, mmInfPoissonPMF_coe_nnreal, mul_comm]

/-- $L^2$-preservation of `ProbabilityTheory.mmInfSemigroup`: for $\mu > 0$, $t \ge 0$, and
$f \in L^2(\mathrm{Po}(\lambda / \mu))$, $A_t f \in L^2(\mathrm{Po}(\lambda / \mu))$. -/
theorem memLp_two_mmInfSemigroup (lam mu : NNReal) (hmu : 0 < (mu : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (poissonMeasure (lam / mu))) :
    MemLp (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) 2 (poissonMeasure (lam / mu)) := by
  have hP2 := integrable_mmInfSemigroup lam mu hmu ht hf.integrable_sq
  rw [memLp_two_poissonMeasure_iff]
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
    (fun k ↦ ?_) ((integrable_poissonMeasure_iff_summable (lam / mu) _).mp hP2)
  have hsq := mmInfSemigroup_sq_le lam.coe_nonneg mu.coe_nonneg ht k
    (summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht (hf.integrable one_le_two) k)
    (summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hf.integrable_sq k)
  exact mul_le_mul_of_nonneg_left (hsq.trans (le_abs_self _)) measureReal_nonneg

/-- $L^2$-contractivity of `ProbabilityTheory.mmInfSemigroup`: for $\mu > 0$, $t \ge 0$, and
$f \in L^2(\mathrm{Po}(\lambda / \mu))$,
$\int (A_t f)^2\,\mathrm{d}\mathrm{Po}(\lambda / \mu) \le
\int f^2\,\mathrm{d}\mathrm{Po}(\lambda / \mu)$. -/
theorem integral_sq_mmInfSemigroup_le (lam mu : NNReal) (hmu : 0 < (mu : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (poissonMeasure (lam / mu))) :
    ∫ k : ℕ, (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k) ^ 2 ∂poissonMeasure (lam / mu) ≤
      ∫ k : ℕ, f k ^ 2 ∂poissonMeasure (lam / mu) := by
  calc ∫ k : ℕ, (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k) ^ 2 ∂poissonMeasure (lam / mu)
    _ ≤ ∫ k : ℕ, mmInfSemigroup (lam : ℝ) (mu : ℝ) t (fun n ↦ f n ^ 2) k
          ∂poissonMeasure (lam / mu) :=
      integral_mono (memLp_two_mmInfSemigroup lam mu hmu ht hf).integrable_sq
        (integrable_mmInfSemigroup lam mu hmu ht hf.integrable_sq) fun k ↦
          mmInfSemigroup_sq_le lam.coe_nonneg mu.coe_nonneg ht k
            (summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht
              (hf.integrable one_le_two) k)
            (summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hf.integrable_sq k)
    _ = ∫ k : ℕ, f k ^ 2 ∂poissonMeasure (lam / mu) :=
      integral_mmInfSemigroup lam mu hmu ht hf.integrable_sq

/-- Exponential Dirichlet-form contraction under `ProbabilityTheory.mmInfSemigroup`: for
$\lambda \in \mathbb{R}_{\ge 0}$, $\mu > 0$, $t \ge 0$, and bounded $f : \mathbb{N} \to \mathbb{R}$,
$\mathcal{E}_{\lambda / \mu}(A_t f) \le e^{-2\mu t}\,\mathcal{E}_{\lambda / \mu}(f)$. -/
theorem poissonDirichletForm_mmInfSemigroup_le (lam mu : NNReal) (hmu : 0 < (mu : ℝ)) {t : ℝ}
    (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    poissonDirichletForm (lam / mu) (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) ≤
      exp (-2 * (mu : ℝ) * t) * poissonDirichletForm (lam / mu) f := by
  rcases hf with ⟨C, hC⟩
  let g : ℕ → ℝ := fun n ↦ f (n + 1) - f n
  have hg_lp : MemLp g 2 (poissonMeasure (lam / mu)) :=
    memLp_two_poissonMeasure_of_bdd (lam / mu)
      ⟨2 * C, fun n ↦ by linarith [abs_sub (f (n + 1)) (f n), hC (n + 1), hC n]⟩
  have hexp_sq : exp (-(mu : ℝ) * t) ^ 2 = exp (-2 * (mu : ℝ) * t) := by
    rw [sq, ← exp_add]; congr 1; ring
  rw [poissonDirichletForm_def, poissonDirichletForm_def]
  have hlhs :
      (∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} *
        (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f (k + 1) -
          mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k) ^ 2) =
      exp (-2 * (mu : ℝ) * t) *
        ∫ k : ℕ, (mmInfSemigroup (lam : ℝ) (mu : ℝ) t g k) ^ 2 ∂poissonMeasure (lam / mu) := by
    rw [integral_poissonMeasure_eq_tsum, ← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    rw [mmInfSemigroup_succ_sub lam.coe_nonneg mu.coe_nonneg ht ⟨C, hC⟩ k, mul_pow, hexp_sq]; ring
  rw [hlhs, ← integral_poissonMeasure_eq_tsum (lam / mu) fun k ↦ g k ^ 2]
  calc ((lam / mu : NNReal) : ℝ) * (exp (-2 * (mu : ℝ) * t) *
          ∫ k : ℕ, (mmInfSemigroup (lam : ℝ) (mu : ℝ) t g k) ^ 2 ∂poissonMeasure (lam / mu))
    _ = exp (-2 * (mu : ℝ) * t) * (((lam / mu : NNReal) : ℝ) *
          ∫ k : ℕ, (mmInfSemigroup (lam : ℝ) (mu : ℝ) t g k) ^ 2 ∂poissonMeasure (lam / mu)) := by
      ring
    _ ≤ exp (-2 * (mu : ℝ) * t) * (((lam / mu : NNReal) : ℝ) *
          ∫ k : ℕ, g k ^ 2 ∂poissonMeasure (lam / mu)) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (integral_sq_mmInfSemigroup_le lam mu hmu ht hg_lp)
          (lam / mu).coe_nonneg)
        (exp_pos _).le

end CommutationAndL2Contraction

/-! ### 3. Smooth $L^2$-dissipation and Grönwall variance decay -/

section L2DissipationAndGronwall

/-- Continuity on $[0, \infty)$ of the stationary $L^2$ second moment
$s \mapsto \sum_{k=0}^\infty \mathrm{Po}(\lambda / \mu)(\{k\})\,((A_s f)(k))^2$ for bounded
observables $f : \mathbb{N} \to \mathbb{R}$. -/
theorem continuousOn_tsum_mmInfSemigroup_sq_of_bdd (lam mu : NNReal) {f : ℕ → ℝ}
    (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    ContinuousOn
      (fun s : ℝ ↦ ∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} *
        (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f k) ^ 2)
      (Set.Ici 0) := by
  rcases hf with ⟨C, hC⟩
  intro t ht
  refine tendsto_tsum_of_dominated_convergence
    ((summable_poissonMeasure_real (lam / mu)).mul_right (C ^ 2)) (fun k ↦ ?_) ?_
  · have hck := continuousOn_mmInfSemigroup_of_bdd lam.coe_nonneg mu.coe_nonneg ⟨C, hC⟩ k t ht
    exact (hck.pow 2).const_mul ((poissonMeasure (lam / mu)).real {k})
  · filter_upwards [self_mem_nhdsWithin] with s hs k
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg, abs_of_nonneg (sq_nonneg _)]
    have hle : (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f k) ^ 2 ≤ C ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _)
        (abs_mmInfSemigroup_le_of_bdd lam.coe_nonneg mu.coe_nonneg hs hC k) 2
    exact mul_le_mul_of_nonneg_left hle measureReal_nonneg

/-- Smooth $L^2$-dissipation identity for `ProbabilityTheory.mmInfSemigroup` on bounded
observables: for $\lambda \in \mathbb{R}_{\ge 0}$, $\mu > 0$, $t > 0$, and bounded
$f : \mathbb{N} \to \mathbb{R}$,
$\frac{\mathrm{d}}{\mathrm{d}t}\sum_{k=0}^\infty \mathrm{Po}(\lambda / \mu)(\{k\})\,((A_t f)(k))^2
= -2\mu\,\mathcal{E}_{\lambda / \mu}(A_t f)$. -/
theorem hasDerivAt_tsum_mmInfSemigroup_sq_of_bdd (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    HasDerivAt
      (fun s : ℝ ↦ ∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} *
        (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f k) ^ 2)
      (-2 * (mu : ℝ) * poissonDirichletForm (lam / mu) (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f))
      t := by
  rcases hf with ⟨C, hC⟩
  have hC0 : 0 ≤ C := (abs_nonneg (f 0)).trans (hC 0)
  have hsum_k : Summable fun k : ℕ ↦ (k : ℝ) * (poissonMeasure (lam / mu)).real {k} :=
    (summable_mul_mmInfPoissonPMF ((lam / mu : NNReal) : ℝ)).congr fun k ↦ by
      rw [mmInfPoissonPMF_coe_nnreal]
  let u : ℕ → ℝ := fun k ↦
    4 * C ^ 2 * ((lam : ℝ) * (poissonMeasure (lam / mu)).real {k} +
      (mu : ℝ) * ((k : ℝ) * (poissonMeasure (lam / mu)).real {k}))
  have hu : Summable u :=
    (((summable_poissonMeasure_real (lam / mu)).mul_left (lam : ℝ)).add
      (hsum_k.mul_left (mu : ℝ))).mul_left (4 * C ^ 2)
  have hterm_deriv (k : ℕ) (y : ℝ) (hy : y ∈ Set.Ioi (0 : ℝ)) :
      HasDerivAt
        (fun s : ℝ ↦ (poissonMeasure (lam / mu)).real {k} *
          (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f k) ^ 2)
        ((poissonMeasure (lam / mu)).real {k} *
          (2 * mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k *
            mmInfGenerator (lam : ℝ) (mu : ℝ) (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f) k)) y := by
    have hd := hasDerivAt_mmInfSemigroup_of_bdd lam.coe_nonneg mu.coe_nonneg hy ⟨C, hC⟩ k
    have hsq : HasDerivAt (fun s : ℝ ↦ (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f k) ^ 2)
        (2 * mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k *
          mmInfGenerator (lam : ℝ) (mu : ℝ) (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f) k) y := by
      simpa [pow_one] using hd.fun_pow 2
    exact hsq.const_mul ((poissonMeasure (lam / mu)).real {k})
  have hbound (k : ℕ) (y : ℝ) (hy : y ∈ Set.Ioi (0 : ℝ)) :
      ‖(poissonMeasure (lam / mu)).real {k} *
        (2 * mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k *
          mmInfGenerator (lam : ℝ) (mu : ℝ) (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f) k)‖ ≤ u k := by
    have hPy (m : ℕ) : |mmInfSemigroup (lam : ℝ) (mu : ℝ) y f m| ≤ C :=
      abs_mmInfSemigroup_le_of_bdd lam.coe_nonneg mu.coe_nonneg hy.le hC m
    have hgen :
        |mmInfGenerator (lam : ℝ) (mu : ℝ) (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f) k| ≤
          2 * C * ((lam : ℝ) + (k : ℝ) * (mu : ℝ)) := by
      rw [mmInfGenerator_apply]
      have hd1 : |mmInfSemigroup (lam : ℝ) (mu : ℝ) y f (k + 1) -
          mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k| ≤ 2 * C := by
        linarith [abs_sub (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f (k + 1))
          (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k), hPy (k + 1), hPy k]
      have hd2 : |mmInfSemigroup (lam : ℝ) (mu : ℝ) y f (k - 1) -
          mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k| ≤ 2 * C := by
        linarith [abs_sub (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f (k - 1))
          (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k), hPy (k - 1), hPy k]
      have htri := abs_add_le
        ((lam : ℝ) * (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f (k + 1) -
          mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k))
        ((k : ℝ) * (mu : ℝ) * (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f (k - 1) -
          mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k))
      rw [abs_mul, abs_mul, abs_of_nonneg lam.coe_nonneg,
        abs_of_nonneg (mul_nonneg k.cast_nonneg mu.coe_nonneg)] at htri
      nlinarith [lam.coe_nonneg, mul_nonneg k.cast_nonneg mu.coe_nonneg]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
    have hprod : 2 * |mmInfSemigroup (lam : ℝ) (mu : ℝ) y f k| *
        |mmInfGenerator (lam : ℝ) (mu : ℝ) (mmInfSemigroup (lam : ℝ) (mu : ℝ) y f) k| ≤
        2 * C * (2 * C * ((lam : ℝ) + (k : ℝ) * (mu : ℝ))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left (hPy k) (by positivity)) hgen (abs_nonneg _)
        (by positivity)
    calc (poissonMeasure (lam / mu)).real {k} * _
      _ ≤ (poissonMeasure (lam / mu)).real {k} *
            (2 * C * (2 * C * ((lam : ℝ) + (k : ℝ) * (mu : ℝ)))) :=
        mul_le_mul_of_nonneg_left hprod measureReal_nonneg
      _ = u k := by simp only [u]; ring
  have hPt_bdd : ∃ M : ℝ, ∀ k : ℕ, |mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k| ≤ M :=
    ⟨C, fun k ↦ abs_mmInfSemigroup_le_of_bdd lam.coe_nonneg mu.coe_nonneg ht.le hC k⟩
  have hsum_t := (memLp_two_poissonMeasure_iff (lam / mu) _).mp
    (memLp_two_poissonMeasure_of_bdd (lam / mu) hPt_bdd)
  convert hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    hterm_deriv hbound ht hsum_t ht using 1
  have hrew : (fun k : ℕ ↦ (poissonMeasure (lam / mu)).real {k} *
      (2 * mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k *
        mmInfGenerator (lam : ℝ) (mu : ℝ) (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) k)) =
      fun k : ℕ ↦ (-2 : ℝ) * ((poissonMeasure (lam / mu)).real {k} *
        mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k *
        (-mmInfGenerator (lam : ℝ) (mu : ℝ) (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) k)) := by
    ext k; ring
  rw [hrew, tsum_mul_left, ← poissonDirichletForm_eq_neg_inner_of_bdd lam mu hmu hPt_bdd]; ring

private lemma variance_mmInfSemigroup_eq_tsum_sub_of_bdd (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {s : ℝ} (hs : 0 ≤ s) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f) (poissonMeasure (lam / mu)) =
      (∑' k : ℕ, (poissonMeasure (lam / mu)).real {k} *
        (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f k) ^ 2) -
        (∫ k : ℕ, f k ∂poissonMeasure (lam / mu)) ^ 2 := by
  have hf_lp := memLp_two_poissonMeasure_of_bdd (lam / mu) hf
  rw [variance_eq_sub (memLp_two_mmInfSemigroup lam mu hmu hs hf_lp),
    integral_mmInfSemigroup lam mu hmu hs (hf_lp.integrable one_le_two)]
  congr 1
  exact integral_poissonMeasure_eq_tsum (lam / mu)
    fun k ↦ (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f k) ^ 2

/-- Continuity on $[0, \infty)$ of the stationary Poisson variance
$s \mapsto \mathrm{Var}_{\mathrm{Po}(\lambda / \mu)}(A_s f)$ for bounded observables when
$\mu > 0$. -/
theorem continuousOn_variance_mmInfSemigroup_of_bdd (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    ContinuousOn
      (fun s : ℝ ↦ variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f) (poissonMeasure (lam / mu)))
      (Set.Ici 0) :=
  ((continuousOn_tsum_mmInfSemigroup_sq_of_bdd lam mu hf).sub continuousOn_const).congr
    fun _ hs ↦ variance_mmInfSemigroup_eq_tsum_sub_of_bdd lam mu hmu hs hf

/-- Smooth variance dissipation for `ProbabilityTheory.mmInfSemigroup` on bounded observables:
for $\lambda \in \mathbb{R}_{\ge 0}$, $\mu > 0$, $t > 0$, and bounded
$f : \mathbb{N} \to \mathbb{R}$,
$\frac{\mathrm{d}}{\mathrm{d}t}\mathrm{Var}_{\mathrm{Po}(\lambda / \mu)}(A_t f) =
-2\mu\,\mathcal{E}_{\lambda / \mu}(A_t f)$. -/
theorem hasDerivAt_variance_mmInfSemigroup_of_bdd (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {t : ℝ} (ht : 0 < t) {f : ℕ → ℝ} (hf : ∃ C : ℝ, ∀ n : ℕ, |f n| ≤ C) :
    HasDerivAt
      (fun s : ℝ ↦ variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f) (poissonMeasure (lam / mu)))
      (-2 * (mu : ℝ) * poissonDirichletForm (lam / mu) (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f))
      t := by
  have hd := (hasDerivAt_tsum_mmInfSemigroup_sq_of_bdd lam mu hmu ht hf).sub_const
    ((∫ k : ℕ, f k ∂poissonMeasure (lam / mu)) ^ 2)
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s hs
  exact variance_mmInfSemigroup_eq_tsum_sub_of_bdd lam mu hmu (le_of_lt hs) hf

private def truncFun (M : ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  max (-(M : ℝ)) (min (M : ℝ) (f k))

private lemma abs_truncFun_le (M : ℕ) (f : ℕ → ℝ) (k : ℕ) : |truncFun M f k| ≤ (M : ℝ) := by
  rw [truncFun, abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) (min_le_left _ _)⟩

private lemma abs_truncFun_le_abs (M : ℕ) (f : ℕ → ℝ) (k : ℕ) : |truncFun M f k| ≤ |f k| := by
  rw [truncFun]
  rcases le_total 0 (f k) with h | h
  · rw [abs_of_nonneg h, max_eq_right (le_trans (by linarith [Nat.cast_nonneg (α := ℝ) M])
      (le_min (Nat.cast_nonneg M) h)), abs_of_nonneg (le_min (Nat.cast_nonneg M) h)]
    exact min_le_right _ _
  · rw [abs_of_nonpos h, min_eq_right (le_trans h (Nat.cast_nonneg M)),
      abs_of_nonpos (max_le (by linarith [Nat.cast_nonneg (α := ℝ) M]) h)]
    linarith [le_max_right (-(M : ℝ)) (f k)]

private lemma abs_truncFun_sub_truncFun_le (M : ℕ) (f : ℕ → ℝ) (k j : ℕ) :
    |truncFun M f k - truncFun M f j| ≤ |f k - f j| := by
  have hmax (a x y : ℝ) : |max a x - max a y| ≤ |x - y| := by
    rw [max_comm a x, max_comm a y]
    exact abs_max_sub_max_le_abs x y a
  have hmin (a x y : ℝ) : |min a x - min a y| ≤ |x - y| := by
    rw [abs_le]
    rcases le_total a x with hx | hx <;> rcases le_total a y with hy | hy
    · simp only [min_eq_left hx, min_eq_left hy, sub_self, abs_nonneg, neg_nonpos, and_self]
    · simp only [min_eq_left hx, min_eq_right hy]
      exact ⟨by linarith [abs_nonneg (x - y)], by linarith [le_abs_self (x - y)]⟩
    · simp only [min_eq_right hx, min_eq_left hy]
      exact ⟨by linarith [neg_le_abs (x - y)], by linarith [abs_nonneg (x - y)]⟩
    · simp only [min_eq_right hx, min_eq_right hy]
      exact abs_le.mp le_rfl
  exact (hmax _ _ _).trans (hmin _ _ _)

private lemma tendsto_truncFun (f : ℕ → ℝ) (k : ℕ) :
    Tendsto (fun M : ℕ ↦ truncFun M f k) atTop (𝓝 (f k)) := by
  obtain ⟨N, hN⟩ := exists_nat_gt |f k|
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun M hM ↦ ?_
  rcases abs_le.mp (hN.le.trans (Nat.cast_le.mpr hM)) with ⟨hl, hr⟩
  rw [truncFun, min_eq_right hr, max_eq_right hl]

private lemma tendsto_variance_truncFun (r : NNReal) {f : ℕ → ℝ}
    (hf : MemLp f 2 (poissonMeasure r)) :
    Tendsto (fun M : ℕ ↦ variance (truncFun M f) (poissonMeasure r)) atTop
      (𝓝 (variance f (poissonMeasure r))) := by
  have h1 : Tendsto (fun M : ℕ ↦ ∫ k : ℕ, truncFun M f k ∂poissonMeasure r) atTop
      (𝓝 (∫ k : ℕ, f k ∂poissonMeasure r)) :=
    tendsto_integral_of_dominated_convergence (fun k ↦ |f k|)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (hf.integrable one_le_two).abs
      (fun M ↦ ae_of_all _ fun k ↦ by rw [Real.norm_eq_abs]; exact abs_truncFun_le_abs M f k)
      (ae_of_all _ fun k ↦ tendsto_truncFun f k)
  have h2 : Tendsto (fun M : ℕ ↦ ∫ k : ℕ, (truncFun M f k) ^ 2 ∂poissonMeasure r) atTop
      (𝓝 (∫ k : ℕ, f k ^ 2 ∂poissonMeasure r)) :=
    tendsto_integral_of_dominated_convergence (fun k ↦ f k ^ 2)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hf.integrable_sq
      (fun M ↦ ae_of_all _ fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs (truncFun M f k),
          ← sq_abs (f k)]
        exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncFun_le_abs M f k) 2)
      (ae_of_all _ fun k ↦ (tendsto_truncFun f k).pow 2)
  have hsub := h2.sub (h1.pow 2)
  have hvf : variance f (poissonMeasure r) =
      (∫ k : ℕ, f k ^ 2 ∂poissonMeasure r) - (∫ k : ℕ, f k ∂poissonMeasure r) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hf
  rw [← hvf] at hsub
  refine hsub.congr fun M ↦ ?_
  simpa only [Pi.pow_apply] using
    (variance_eq_sub (memLp_two_poissonMeasure_of_bdd r ⟨(M : ℝ), abs_truncFun_le M f⟩)).symm

private lemma tendsto_variance_mmInfSemigroup_truncFun (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : MemLp f 2 (poissonMeasure (lam / mu))) :
    Tendsto (fun M : ℕ ↦ variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) t (truncFun M f))
        (poissonMeasure (lam / mu))) atTop
      (𝓝 (variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) (poissonMeasure (lam / mu)))) := by
  set ν := poissonMeasure (lam / mu)
  have hf1 : Integrable f ν := hf.integrable one_le_two
  have hf2 : Integrable (fun k : ℕ ↦ f k ^ 2) ν := hf.integrable_sq
  have hpt (k : ℕ) : Tendsto (fun M : ℕ ↦ mmInfSemigroup (lam : ℝ) (mu : ℝ) t (truncFun M f) k)
      atTop (𝓝 (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k)) := by
    simp_rw [mmInfSemigroup_apply]
    refine tendsto_tsum_of_dominated_convergence
      (summable_abs_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hf1 k)
      (fun n ↦ (tendsto_truncFun f n).mul_const _) (Eventually.of_forall fun M n ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg ht k n)]
    exact mul_le_mul_of_nonneg_right (abs_truncFun_le_abs M f n)
      (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg ht k n)
  have hmean : Tendsto (fun M : ℕ ↦ ∫ k : ℕ,
      mmInfSemigroup (lam : ℝ) (mu : ℝ) t (truncFun M f) k ∂ν) atTop
      (𝓝 (∫ k : ℕ, mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k ∂ν)) := by
    rw [integral_mmInfSemigroup lam mu hmu ht hf1]
    have htr : Tendsto (fun M : ℕ ↦ ∫ k : ℕ, truncFun M f k ∂ν) atTop (𝓝 (∫ k : ℕ, f k ∂ν)) :=
      tendsto_integral_of_dominated_convergence (fun k ↦ |f k|)
        (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hf1.abs
        (fun M ↦ ae_of_all _ fun k ↦ by rw [Real.norm_eq_abs]; exact abs_truncFun_le_abs M f k)
        (ae_of_all _ fun k ↦ tendsto_truncFun f k)
    exact htr.congr fun M ↦
      (integral_mmInfSemigroup lam mu hmu ht
        ((memLp_two_poissonMeasure_of_bdd (lam / mu) ⟨(M : ℝ), abs_truncFun_le M f⟩).integrable
          one_le_two)).symm
  have hsq : Tendsto (fun M : ℕ ↦ ∫ k : ℕ,
      (mmInfSemigroup (lam : ℝ) (mu : ℝ) t (truncFun M f) k) ^ 2 ∂ν) atTop
      (𝓝 (∫ k : ℕ, (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k) ^ 2 ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence
      (mmInfSemigroup (lam : ℝ) (mu : ℝ) t fun n ↦ f n ^ 2)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable)
      (integrable_mmInfSemigroup lam mu hmu ht hf2) (fun M ↦ ae_of_all _ fun k ↦ ?_)
      (ae_of_all _ fun k ↦ (hpt k).pow 2)
    have hM_lp := memLp_two_poissonMeasure_of_bdd (lam / mu) ⟨(M : ℝ), abs_truncFun_le M f⟩
    have h1 := mmInfSemigroup_sq_le lam.coe_nonneg mu.coe_nonneg ht k
      (summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht (hM_lp.integrable one_le_two) k)
      (summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hM_lp.integrable_sq k)
    have h2 : mmInfSemigroup (lam : ℝ) (mu : ℝ) t (fun n ↦ (truncFun M f n) ^ 2) k ≤
        mmInfSemigroup (lam : ℝ) (mu : ℝ) t (fun n ↦ f n ^ 2) k := by
      have hsM := summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hM_lp.integrable_sq k
      refine hsM.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right ?_
        (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg ht k n))
        (summable_mul_mmInfTransitionProb_of_integrable lam mu hmu ht hf2 k)
      dsimp only
      rw [← sq_abs (truncFun M f n), ← sq_abs (f n)]
      exact pow_le_pow_left₀ (abs_nonneg _) (abs_truncFun_le_abs M f n) 2
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact h1.trans h2
  have hsub := hsq.sub (hmean.pow 2)
  have hvf : variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) ν =
      (∫ k : ℕ, (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k) ^ 2 ∂ν) -
        (∫ k : ℕ, mmInfSemigroup (lam : ℝ) (mu : ℝ) t f k ∂ν) ^ 2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub (memLp_two_mmInfSemigroup lam mu hmu ht hf)
  rw [← hvf] at hsub
  refine hsub.congr fun M ↦ ?_
  simpa only [Pi.pow_apply] using
    (variance_eq_sub (memLp_two_mmInfSemigroup lam mu hmu ht
      (memLp_two_poissonMeasure_of_bdd (lam / mu) ⟨(M : ℝ), abs_truncFun_le M f⟩))).symm

private lemma variance_mmInfSemigroup_le_of_poincare_of_bdd (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {C : ℝ} (hC : 0 < C)
    (hP : ∀ g : ℕ → ℝ, (∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M) →
      variance g (poissonMeasure (lam / mu)) ≤
        C * (mu : ℝ) * poissonDirichletForm (lam / mu) g)
    {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : ∃ M : ℝ, ∀ k : ℕ, |f k| ≤ M) :
    variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) (poissonMeasure (lam / mu)) ≤
      exp (-2 * t / C) * variance f (poissonMeasure (lam / mu)) := by
  rcases hf with ⟨M, hM⟩
  let V : ℝ → ℝ := fun s ↦
    variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f) (poissonMeasure (lam / mu))
  let φ : ℝ → ℝ := fun s ↦ exp (2 * s / C) * V s
  have hcont : ContinuousOn φ (Set.Ici 0) :=
    (Continuous.continuousOn (by fun_prop)).mul
      (continuousOn_variance_mmInfSemigroup_of_bdd lam mu hmu ⟨M, hM⟩)
  have hderiv (s : ℝ) (hs : 0 < s) :
      HasDerivAt φ
        ((2 / C) * exp (2 * s / C) *
          (V s - C * (mu : ℝ) *
            poissonDirichletForm (lam / mu) (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f))) s := by
    have he : HasDerivAt (fun x : ℝ ↦ exp (2 * x / C)) ((2 / C) * exp (2 * s / C)) s := by
      have hlin : HasDerivAt (fun x : ℝ ↦ 2 * x / C) (2 / C) s := by
        simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).div_const C
      simpa [mul_comm] using hlin.exp
    convert he.mul (hasDerivAt_variance_mmInfSemigroup_of_bdd lam mu hmu hs ⟨M, hM⟩) using 1
    field_simp [hC.ne']; ring
  have hanti : AntitoneOn φ (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      (fun s hs ↦ by
        rw [interior_Ici] at hs
        exact (hderiv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ ?_)
    rw [interior_Ici] at hs
    rw [(hderiv s hs).deriv]
    have hle := hP (mmInfSemigroup (lam : ℝ) (mu : ℝ) s f)
      ⟨M, fun k ↦ abs_mmInfSemigroup_le_of_bdd lam.coe_nonneg mu.coe_nonneg hs.le hM k⟩
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hle)
  have hφ : φ t ≤ φ 0 := hanti Set.self_mem_Ici ht ht
  have hφ0 : φ 0 = variance f (poissonMeasure (lam / mu)) := by
    have hV0 : V 0 = variance f (poissonMeasure (lam / mu)) := by
      simp only [V]; congr 1; ext k; exact mmInfSemigroup_zero (lam : ℝ) (mu : ℝ) f k
    simp only [φ, mul_zero, zero_div, exp_zero, one_mul, hV0]
  rw [hφ0] at hφ
  have hmul := mul_le_mul_of_nonneg_left hφ (exp_pos (-2 * t / C)).le
  have hexp_cancel : exp (-2 * t / C) * exp (2 * t / C) = 1 := by
    rw [← exp_add, show -2 * t / C + 2 * t / C = 0 by ring, exp_zero]
  simpa only [φ, ← mul_assoc, hexp_cancel, one_mul] using hmul

/-- Conditional exponential $L^2$-variance decay for `ProbabilityTheory.mmInfSemigroup`: if
$\mathcal{M}_{\lambda, \mu}$ satisfies a Poincaré inequality with constant $C > 0$ on bounded
observables (i.e. $\mathrm{Var}(g) \le C\mu\,\mathcal{E}_{\lambda / \mu}(g)$), then for every
$t \ge 0$ and every $f \in L^2(\mathrm{Po}(\lambda / \mu))$,
$\mathrm{Var}_{\mathrm{Po}(\lambda / \mu)}(A_t f) \le
e^{-2t / C}\,\mathrm{Var}_{\mathrm{Po}(\lambda / \mu)}(f)$. -/
theorem variance_mmInfSemigroup_le_of_poincare (lam mu : NNReal) (hmu : 0 < (mu : ℝ))
    {C : ℝ} (hC : 0 < C)
    (hP : ∀ g : ℕ → ℝ, (∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M) →
      variance g (poissonMeasure (lam / mu)) ≤
        C * (mu : ℝ) * poissonDirichletForm (lam / mu) g)
    {t : ℝ} (ht : 0 ≤ t) {f : ℕ → ℝ} (hf : MemLp f 2 (poissonMeasure (lam / mu))) :
    variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) (poissonMeasure (lam / mu)) ≤
      exp (-2 * t / C) * variance f (poissonMeasure (lam / mu)) :=
  le_of_tendsto_of_tendsto (tendsto_variance_mmInfSemigroup_truncFun lam mu hmu ht hf)
    ((tendsto_variance_truncFun (lam / mu) hf).const_mul (exp (-2 * t / C)))
    (Eventually.of_forall fun M ↦
      variance_mmInfSemigroup_le_of_poincare_of_bdd lam mu hmu hC hP ht
        ⟨(M : ℝ), abs_truncFun_le M f⟩)

end L2DissipationAndGronwall

/-! ### 4. Poisson Poincaré inequality, sharpness, and $\chi^2$-divergence contraction -/

section PoissonPoincareAndChiSq

/-- Poisson Poincaré inequality on bounded observables: for every $\lambda \in \mathbb{R}_{\ge 0}$
and bounded $f : \mathbb{N} \to \mathbb{R}$,
$\mathrm{Var}_{\mathrm{Po}(\lambda)}(f) \le \mathcal{E}_\lambda(f)$. -/
theorem variance_le_poissonDirichletForm_of_bdd (lam : NNReal) {f : ℕ → ℝ}
    (hf : ∃ C : ℝ, ∀ k : ℕ, |f k| ≤ C) :
    variance f (poissonMeasure lam) ≤ poissonDirichletForm lam f := by
  by_cases hlam : lam = 0
  · subst hlam
    rw [TauCeti.Probability.poissonMeasure_zero, variance_dirac]
    exact poissonDirichletForm_nonneg 0 f
  · rcases hf with ⟨C, hC⟩
    have hlam_pos : 0 < (lam : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hlam)
    have hdiv : lam / (1 : NNReal) = lam := div_one lam
    let V : ℝ → ℝ := fun s ↦
      variance (mmInfSemigroup (lam : ℝ) 1 s f) (poissonMeasure lam)
    let ψ : ℝ → ℝ := fun s ↦ V s - exp (-2 * s) * poissonDirichletForm lam f
    have hcontV : ContinuousOn V (Set.Ici 0) := by
      simpa [V, hdiv] using continuousOn_variance_mmInfSemigroup_of_bdd lam 1 zero_lt_one ⟨C, hC⟩
    have hcont : ContinuousOn ψ (Set.Ici 0) :=
      hcontV.sub ((Continuous.continuousOn (by fun_prop)).mul continuousOn_const)
    have hderiv (s : ℝ) (hs : 0 < s) :
        HasDerivAt ψ
          (2 * (exp (-2 * s) * poissonDirichletForm lam f -
            poissonDirichletForm lam (mmInfSemigroup (lam : ℝ) 1 s f))) s := by
      have hv : HasDerivAt V
          (-2 * poissonDirichletForm lam (mmInfSemigroup (lam : ℝ) 1 s f)) s := by
        simpa [V, hdiv] using
          hasDerivAt_variance_mmInfSemigroup_of_bdd lam 1 zero_lt_one hs ⟨C, hC⟩
      have he : HasDerivAt (fun x : ℝ ↦ exp (-2 * x) * poissonDirichletForm lam f)
          (-2 * exp (-2 * s) * poissonDirichletForm lam f) s := by
        have hlin : HasDerivAt (fun x : ℝ ↦ -2 * x) (-2) s := by
          simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
        convert (hlin.exp).mul_const (poissonDirichletForm lam f) using 1; ring
      convert hv.sub he using 1; ring
    have hmono : MonotoneOn ψ (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
        (fun s hs ↦ by
          rw [interior_Ici] at hs
          exact (hderiv s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      rw [interior_Ici] at hs
      rw [(hderiv s hs).deriv]
      have hcon : poissonDirichletForm lam (mmInfSemigroup (lam : ℝ) 1 s f) ≤
          exp (-2 * s) * poissonDirichletForm lam f := by
        simpa [hdiv] using poissonDirichletForm_mmInfSemigroup_le lam 1 zero_lt_one hs.le ⟨C, hC⟩
      linarith
    have hV_lim : Tendsto V atTop (𝓝 0) := by
      have htsum_lim : Tendsto (fun T : ℝ ↦ ∑' k : ℕ, (poissonMeasure lam).real {k} *
          (mmInfSemigroup (lam : ℝ) 1 T f k) ^ 2) atTop
          (𝓝 ((∫ k : ℕ, f k ∂poissonMeasure lam) ^ 2)) := by
        have hlim_sum : (∑' k : ℕ, (poissonMeasure lam).real {k} *
            (∫ n : ℕ, f n ∂poissonMeasure lam) ^ 2) =
            (∫ n : ℕ, f n ∂poissonMeasure lam) ^ 2 := by
          rw [tsum_mul_right, tsum_poissonMeasure_real, one_mul]
        rw [← hlim_sum]
        refine tendsto_tsum_of_dominated_convergence
          ((summable_poissonMeasure_real lam).mul_right (C ^ 2)) (fun k ↦ ?_) ?_
        · have htend := tendsto_mmInfSemigroup_of_bdd hlam_pos zero_lt_one ⟨C, hC⟩ k
          have hmean : (∑' n : ℕ, f n * mmInfPoissonPMF ((lam : ℝ) / 1) n) =
              ∫ n : ℕ, f n ∂poissonMeasure lam := by
            rw [div_one, integral_poissonMeasure_eq_tsum]
            exact tsum_congr fun n ↦ by rw [mmInfPoissonPMF_coe_nnreal, mul_comm]
          rw [hmean] at htend
          exact (htend.pow 2).const_mul ((poissonMeasure lam).real {k})
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT k
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg measureReal_nonneg,
            abs_of_nonneg (sq_nonneg _)]
          have hle : (mmInfSemigroup (lam : ℝ) 1 T f k) ^ 2 ≤ C ^ 2 := by
            rw [← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _)
              (abs_mmInfSemigroup_le_of_bdd lam.coe_nonneg zero_le_one hT hC k) 2
          exact mul_le_mul_of_nonneg_left hle measureReal_nonneg
      have hsub := htsum_lim.sub_const ((∫ k : ℕ, f k ∂poissonMeasure lam) ^ 2)
      rw [sub_self] at hsub
      refine hsub.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      simpa [V, hdiv] using
        (variance_mmInfSemigroup_eq_tsum_sub_of_bdd lam 1 zero_lt_one hT ⟨C, hC⟩).symm
    have hexp_lim :
        Tendsto (fun T : ℝ ↦ exp (-2 * T) * poissonDirichletForm lam f) atTop (𝓝 0) := by
      have h0 : Tendsto (fun T : ℝ ↦ exp (-2 * T)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
      simpa using h0.mul_const (poissonDirichletForm lam f)
    have hψ_lim : Tendsto ψ atTop (𝓝 0) := by simpa [ψ] using hV_lim.sub hexp_lim
    have hψ0_le : ψ 0 ≤ 0 := ge_of_tendsto hψ_lim <| by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact hmono Set.self_mem_Ici hT hT
    have hψ0 : ψ 0 = variance f (poissonMeasure lam) - poissonDirichletForm lam f := by
      have hV0 : V 0 = variance f (poissonMeasure lam) := by
        simp only [V]; congr 1; ext k; exact mmInfSemigroup_zero (lam : ℝ) 1 f k
      simp [ψ, hV0]
    linarith

/-- Classical Poisson Poincaré inequality (Klaassen 1985; Chafaï 2006): for every
$\lambda \in \mathbb{R}_{\ge 0}$ and every $f \in L^2(\mathrm{Po}(\lambda))$ with finite discrete
Dirichlet energy $\sum_{k=0}^\infty \mathrm{Po}(\lambda)(\{k\})(f(k + 1) - f(k))^2 < \infty$,
$\mathrm{Var}_{\mathrm{Po}(\lambda)}(f) \le \mathcal{E}_\lambda(f)$. -/
theorem variance_le_poissonDirichletForm (lam : NNReal) {f : ℕ → ℝ}
    (hf : MemLp f 2 (poissonMeasure lam))
    (hE : Summable fun k : ℕ ↦ (poissonMeasure lam).real {k} * (f (k + 1) - f k) ^ 2) :
    variance f (poissonMeasure lam) ≤ poissonDirichletForm lam f := by
  refine le_of_tendsto (tendsto_variance_truncFun lam hf) (Eventually.of_forall fun M ↦ ?_)
  refine (variance_le_poissonDirichletForm_of_bdd lam ⟨(M : ℝ), abs_truncFun_le M f⟩).trans ?_
  rw [poissonDirichletForm_def, poissonDirichletForm_def]
  have hle (k : ℕ) :
      (poissonMeasure lam).real {k} * (truncFun M f (k + 1) - truncFun M f k) ^ 2 ≤
        (poissonMeasure lam).real {k} * (f (k + 1) - f k) ^ 2 := by
    rw [← sq_abs (truncFun M f (k + 1) - truncFun M f k), ← sq_abs (f (k + 1) - f k)]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) (abs_truncFun_sub_truncFun_le M f (k + 1) k) 2)
      measureReal_nonneg
  have hsumM :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _)) hle hE
  exact mul_le_mul_of_nonneg_left (hsumM.tsum_le_tsum hle hE) lam.coe_nonneg

/-- Exact sharpness of `ProbabilityTheory.variance_le_poissonDirichletForm`: on the identity
observable $k \mapsto k$, the Poisson variance and Poisson Dirichlet form are both equal to
$\lambda$. -/
theorem variance_natCast_eq_poissonDirichletForm (lam : NNReal) :
    variance (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure lam) =
      poissonDirichletForm lam (fun k : ℕ ↦ (k : ℝ)) := by
  rw [TauCeti.Probability.variance_natCast_poissonMeasure, poissonDirichletForm_natCast]

/-- Constant-sharpness witness for `ProbabilityTheory.variance_le_poissonDirichletForm`: for every
$\lambda > 0$ and every $C < 1$, the identity observable $k \mapsto k$ strictly violates the
Poincaré inequality with constant $C$. -/
theorem exists_poissonDirichletForm_lt_variance_of_lt_one {lam : NNReal} (hlam : 0 < (lam : ℝ))
    {C : ℝ} (hC : C < 1) :
    C * poissonDirichletForm lam (fun k : ℕ ↦ (k : ℝ)) <
      variance (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure lam) := by
  rw [TauCeti.Probability.variance_natCast_poissonMeasure, poissonDirichletForm_natCast]
  nlinarith

/-- Unconditional sharp exponential $L^2$-variance contraction for
`ProbabilityTheory.mmInfSemigroup`: for $\lambda \in \mathbb{R}_{\ge 0}$, $\mu > 0$, $t \ge 0$,
and every $f \in L^2(\mathrm{Po}(\lambda / \mu))$,
$\mathrm{Var}_{\mathrm{Po}(\lambda / \mu)}(A_t f) \le
e^{-2\mu t}\,\mathrm{Var}_{\mathrm{Po}(\lambda / \mu)}(f)$. -/
theorem variance_mmInfSemigroup_le (lam mu : NNReal) (hmu : 0 < (mu : ℝ)) {t : ℝ} (ht : 0 ≤ t)
    {f : ℕ → ℝ} (hf : MemLp f 2 (poissonMeasure (lam / mu))) :
    variance (mmInfSemigroup (lam : ℝ) (mu : ℝ) t f) (poissonMeasure (lam / mu)) ≤
      exp (-2 * (mu : ℝ) * t) * variance f (poissonMeasure (lam / mu)) := by
  have hP (g : ℕ → ℝ) (hg : ∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M) :
      variance g (poissonMeasure (lam / mu)) ≤
        (mu : ℝ)⁻¹ * (mu : ℝ) * poissonDirichletForm (lam / mu) g := by
    rw [inv_mul_cancel₀ hmu.ne', one_mul]
    exact variance_le_poissonDirichletForm_of_bdd (lam / mu) hg
  simpa only [div_inv_eq_mul, mul_right_comm] using
    variance_mmInfSemigroup_le_of_poincare lam mu hmu (inv_pos.mpr hmu) hP ht hf

/-- Density evolution under `ProbabilityTheory.mmInfKernel`: if $\mu > 0$ and $\rho$ is a
probability measure on $\mathbb{N}$ absolutely continuous with respect to
$\nu = \mathrm{Po}(\lambda / \mu)$, then the pushed-forward measure
`mmInfKernel lam mu t ∘ₘ ρ` equals $\nu$ weighted by the evolved density
$A_t(\mathrm{d}\rho / \mathrm{d}\nu)$. -/
theorem comp_mmInfKernel_eq_withDensity_of_ac (lam mu t : NNReal) (hmu : 0 < (mu : ℝ))
    {ρ : Measure ℕ} [IsProbabilityMeasure ρ] (hρ : ρ ≪ poissonMeasure (lam / mu)) :
    mmInfKernel lam mu t ∘ₘ ρ =
      (poissonMeasure (lam / mu)).withDensity (fun n : ℕ ↦
        ENNReal.ofReal (mmInfSemigroup (lam : ℝ) (mu : ℝ) (t : ℝ)
          (fun k : ℕ ↦ (ρ.rnDeriv (poissonMeasure (lam / mu)) k).toReal) n)) := by
  set ν := poissonMeasure (lam / mu)
  let f : ℕ → ℝ := fun k ↦ (ρ.rnDeriv ν k).toReal
  have hf_nn (k : ℕ) : 0 ≤ f k := ENNReal.toReal_nonneg
  have hf_int : Integrable f ν := Measure.integrable_toReal_rnDeriv
  have hρ_sing (k : ℕ) : ρ {k} = ENNReal.ofReal (f k) * ν {k} := by
    have hs : ρ {k} = ρ.rnDeriv ν k * ν {k} := by
      conv_lhs => rw [← Measure.withDensity_rnDeriv_eq ρ ν hρ]
      rw [withDensity_apply _ (measurableSet_singleton k), lintegral_singleton]
    by_cases hν0 : ν {k} = 0
    · rw [hs, hν0, mul_zero, mul_zero]
    · have hlt : ρ.rnDeriv ν k ≠ ∞ := fun htop ↦
        (measure_ne_top ρ {k}) (by rw [hs, htop, ENNReal.top_mul hν0])
      rw [hs, ENNReal.ofReal_toReal hlt]
  have hrev := Kernel.isReversible_iff_singleton.mp (isReversible_mmInfKernel lam mu t hmu)
  apply Measure.ext_of_singleton
  intro n
  rw [Measure.comp_eq_sum_of_countable, Measure.sum_apply _ (measurableSet_singleton n),
    withDensity_apply _ (measurableSet_singleton n), lintegral_singleton]
  have hswap : (∑' k : ℕ, (ρ {k} • mmInfKernel lam mu t k) {n}) =
      ∑' k : ℕ, ENNReal.ofReal (f k) * (ν {n} * mmInfKernel lam mu t n {k}) := by
    refine tsum_congr fun k ↦ ?_
    rw [smul_apply, smul_eq_mul, hρ_sing, mul_assoc, hrev k n]
  rw [hswap]
  have hpull : (∑' k : ℕ, ENNReal.ofReal (f k) * (ν {n} * mmInfKernel lam mu t n {k})) =
      ν {n} * ∑' k : ℕ, ENNReal.ofReal (f k) * mmInfKernel lam mu t n {k} := by
    rw [← ENNReal.tsum_mul_left]; exact tsum_congr fun _ ↦ by ring
  rw [hpull, mul_comm (ν {n})]
  congr 1
  have hsum := (summable_abs_mul_mmInfTransitionProb_of_integrable lam mu hmu t.coe_nonneg
    hf_int n).congr fun k ↦ by rw [abs_of_nonneg (hf_nn k)]
  rw [mmInfSemigroup_apply,
    ENNReal.ofReal_tsum_of_nonneg
      (fun k ↦ mul_nonneg (hf_nn k)
        (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg t.coe_nonneg n k)) hsum]
  exact tsum_congr fun k ↦ by rw [mmInfKernel_apply_singleton, ENNReal.ofReal_mul (hf_nn k)]

/-- Conditional Pearson $\chi^2$-divergence exponential contraction for
`ProbabilityTheory.mmInfKernel`: if $\mathcal{M}_{\lambda, \mu}$ satisfies a Poincaré inequality
with constant $C > 0$ on bounded observables, then for every probability measure $\rho$ on
$\mathbb{N}$ and every $t \in \mathbb{R}_{\ge 0}$,
$\chi^2(K_t \circ_m \rho \Vert \mathrm{Po}(\lambda / \mu)) \le
e^{-2t / C}\,\chi^2(\rho \Vert \mathrm{Po}(\lambda / \mu))$. -/
theorem chiSqDiv_comp_mmInfKernel_le_of_poincare (lam mu t : NNReal) (hmu : 0 < (mu : ℝ))
    {C : ℝ} (hC : 0 < C)
    (hP : ∀ g : ℕ → ℝ, (∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M) →
      variance g (poissonMeasure (lam / mu)) ≤
        C * (mu : ℝ) * poissonDirichletForm (lam / mu) g)
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    InformationTheory.chiSqDiv (mmInfKernel lam mu t ∘ₘ ρ) (poissonMeasure (lam / mu)) ≤
      ENNReal.ofReal (exp (-2 * (t : ℝ) / C)) *
        InformationTheory.chiSqDiv ρ (poissonMeasure (lam / mu)) := by
  set ν := poissonMeasure (lam / mu)
  by_cases hχ : InformationTheory.chiSqDiv ρ ν = ∞
  · rw [hχ, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (exp_pos _)).ne']; exact le_top
  · have hρν := InformationTheory.absolutelyContinuous_of_chiSqDiv_ne_top hχ
    let f : ℕ → ℝ := fun k ↦ (ρ.rnDeriv ν k).toReal
    let g : ℕ → ℝ := mmInfSemigroup (lam : ℝ) (mu : ℝ) (t : ℝ) f
    have hf_lp : MemLp f 2 ν := InformationTheory.memLp_two_rnDeriv_of_chiSqDiv_ne_top hχ
    have hg_lp : MemLp g 2 ν := memLp_two_mmInfSemigroup lam mu hmu t.coe_nonneg hf_lp
    have hg_nn (n : ℕ) : 0 ≤ g n :=
      tsum_nonneg fun k ↦ mul_nonneg ENNReal.toReal_nonneg
        (mmInfTransitionProb_nonneg (lam : ℝ) mu.coe_nonneg t.coe_nonneg n k)
    have hwd : mmInfKernel lam mu t ∘ₘ ρ = ν.withDensity (fun n ↦ ENNReal.ofReal (g n)) :=
      comp_mmInfKernel_eq_withDensity_of_ac lam mu t hmu hρν
    have hac : mmInfKernel lam mu t ∘ₘ ρ ≪ ν := by
      rw [hwd]; exact withDensity_absolutelyContinuous ν _
    have hrn : (mmInfKernel lam mu t ∘ₘ ρ).rnDeriv ν =ᵐ[ν] fun n ↦ ENNReal.ofReal (g n) := by
      rw [hwd]; exact Measure.rnDeriv_withDensity ν Measurable.of_discrete
    have hχt : InformationTheory.chiSqDiv (mmInfKernel lam mu t ∘ₘ ρ) ν =
        ENNReal.ofReal (variance g ν) := by
      rw [InformationTheory.chiSqDiv_of_ac hac]
      have hl : (∫⁻ n : ℕ,
          ENNReal.ofReal ((((mmInfKernel lam mu t ∘ₘ ρ).rnDeriv ν n).toReal - 1) ^ 2) ∂ν) =
          ∫⁻ n : ℕ, ENNReal.ofReal ((g n - 1) ^ 2) ∂ν := by
        refine lintegral_congr_ae (hrn.mono fun n hn ↦ ?_)
        dsimp only at hn ⊢; rw [hn, ENNReal.toReal_ofReal (hg_nn n)]
      have hg_mean : ∫ n : ℕ, g n ∂ν = 1 := by
        rw [integral_mmInfSemigroup lam mu hmu t.coe_nonneg (hf_lp.integrable one_le_two),
          Measure.integral_toReal_rnDeriv hρν, probReal_univ]
      have hvar : ∫ n : ℕ, (g n - 1) ^ 2 ∂ν = variance g ν := by
        rw [variance_eq_integral Measurable.of_discrete.aemeasurable, hg_mean]
      have hint : Integrable (fun n : ℕ ↦ (g n - 1) ^ 2) ν := by
        simpa only [Pi.sub_apply] using (hg_lp.sub (memLp_const (1 : ℝ))).integrable_sq
      rw [hl, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _), hvar]
    have hχ0 : InformationTheory.chiSqDiv ρ ν = ENNReal.ofReal (variance f ν) := by
      rw [InformationTheory.variance_rnDeriv_eq_toReal_chiSqDiv hχ, ENNReal.ofReal_toReal hχ]
    rw [hχt, hχ0, ← ENNReal.ofReal_mul (exp_pos _).le]
    exact ENNReal.ofReal_le_ofReal
      (variance_mmInfSemigroup_le_of_poincare lam mu hmu hC hP t.coe_nonneg hf_lp)

/-- Unconditional sharp Pearson $\chi^2$-divergence exponential contraction for
`ProbabilityTheory.mmInfKernel`: for $\lambda \in \mathbb{R}_{\ge 0}$, $\mu > 0$,
$t \in \mathbb{R}_{\ge 0}$, and every probability measure $\rho$ on $\mathbb{N}$,
$\chi^2(K_t \circ_m \rho \Vert \mathrm{Po}(\lambda / \mu)) \le
e^{-2\mu t}\,\chi^2(\rho \Vert \mathrm{Po}(\lambda / \mu))$. -/
theorem chiSqDiv_comp_mmInfKernel_le (lam mu t : NNReal) (hmu : 0 < (mu : ℝ))
    (ρ : Measure ℕ) [IsProbabilityMeasure ρ] :
    InformationTheory.chiSqDiv (mmInfKernel lam mu t ∘ₘ ρ) (poissonMeasure (lam / mu)) ≤
      ENNReal.ofReal (exp (-2 * (mu : ℝ) * (t : ℝ))) *
        InformationTheory.chiSqDiv ρ (poissonMeasure (lam / mu)) := by
  have hP (g : ℕ → ℝ) (hg : ∃ M : ℝ, ∀ k : ℕ, |g k| ≤ M) :
      variance g (poissonMeasure (lam / mu)) ≤
        (mu : ℝ)⁻¹ * (mu : ℝ) * poissonDirichletForm (lam / mu) g := by
    rw [inv_mul_cancel₀ hmu.ne', one_mul]
    exact variance_le_poissonDirichletForm_of_bdd (lam / mu) hg
  simpa only [div_inv_eq_mul, mul_right_comm] using
    chiSqDiv_comp_mmInfKernel_le_of_poincare lam mu t hmu (inv_pos.mpr hmu) hP ρ

end PoissonPoincareAndChiSq

end ProbabilityTheory
