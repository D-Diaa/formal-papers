module

public import PaperLib.InformationTheory.Entropy.MaxEnt.Gibbs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Minimum Cross-Entropy, Jaynes Maximum Entropy, and Dual Optimality

Maximum-entropy Lagrangian, dual log-partition objective, Tikhonov $L^2$-regularized dual,
coordinate partial derivatives and dual convexity, minimum cross-entropy and Jaynes maximum-entropy
optimality and rigidity for Gibbs distributions, first-order and global dual optimality, uniqueness
on convex subsets of the probability simplex, empirical entropy dominance, and support interiority.

## Main definitions

- `PaperLib.InformationTheory.maxEntLagrangian`: maximum-entropy Lagrangian functional.
- `PaperLib.InformationTheory.maxEntDual`: unconstrained dual log-partition objective.
- `PaperLib.InformationTheory.regMaxEntDual`: Tikhonov $L^2$-regularized dual objective.

## Main results

- **Unfolding and evaluation**: `PaperLib.InformationTheory.maxEntLagrangian_def`,
  `PaperLib.InformationTheory.maxEntLagrangian_apply`, `PaperLib.InformationTheory.maxEntDual_def`,
  `PaperLib.InformationTheory.maxEntDual_apply`, `PaperLib.InformationTheory.regMaxEntDual_def`,
  `PaperLib.InformationTheory.regMaxEntDual_apply`.
- **Lagrangian–dual identity, coordinate derivatives, and dual convexity**:
  `PaperLib.InformationTheory.maxEntLagrangian_gibbsDist`,
  `PaperLib.InformationTheory.hasDerivAt_maxEntLagrangian_coord`,
  `PaperLib.InformationTheory.hasDerivAt_maxEntDual_coord`,
  `PaperLib.InformationTheory.convexOn_maxEntDual`.
- **Minimum cross-entropy, Jaynes maximum entropy, and dual stationarity**:
  `PaperLib.InformationTheory.minCrossEnt_gibbsDist_le`,
  `PaperLib.InformationTheory.minCrossEnt_gibbsDist_eq_iff`,
  `PaperLib.InformationTheory.discreteEntropy_le_gibbsDist_one`,
  `PaperLib.InformationTheory.discreteEntropy_eq_gibbsDist_one_iff`,
  `PaperLib.InformationTheory.discreteEntropy_gibbsDist_one_eq_maxEntDual`,
  `PaperLib.InformationTheory.maxEntDual_stationary_iff`,
  `PaperLib.InformationTheory.isMinOn_maxEntDual_iff`,
  `PaperLib.InformationTheory.strictConvexOn_regMaxEntDual`,
  `PaperLib.InformationTheory.unique_isMinOn_regMaxEntDual`.
- **Convex-set uniqueness, empirical dominance, and support interiority**:
  `PaperLib.InformationTheory.unique_maxEnt_on_convex`,
  `PaperLib.InformationTheory.unique_minCrossEnt_on_convex`,
  `PaperLib.InformationTheory.discreteEntropy_le_of_mem_maxEnt`,
  `PaperLib.InformationTheory.pos_of_isMaxOn_linearFeatures`.

## References

- E. T. Jaynes, *Information Theory and Statistical Mechanics*, Physical Review 106 (1957),
  620–630. DOI `10.1103/physrev.106.620`.
- S. P. Boyd and L. Vandenberghe, *Convex Optimization*, Cambridge University Press, 2004.
  ISBN `978-0-521-83378-3`, DOI `10.1017/cbo9780511804441`.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006. ISBN `978-0-471-24195-9`, DOI `10.1002/047174882x`.
-/

public section

noncomputable section

open scoped BigOperators
open InformationTheory ProbabilityTheory PaperLib.ProbabilityTheory

namespace PaperLib.InformationTheory

/-! ### Maximum-entropy Lagrangian and dual objectives -/

section LagrangianAndDual

variable {X ι : Type*}

/-- Maximum-entropy Lagrangian
$\mathcal{L}(\phi, \mu; p, \lambda, \eta) = H_{\mathbb{R}}(p) +
\eta\bigl(\sum_{x \in X} p(x) - 1\bigr) +
\sum_{k \in I} \lambda_k \bigl(\sum_{x \in X} p(x) \phi_k(x) - \mu_k\bigr)$. -/
@[expose]
def maxEntLagrangian [Fintype X] [Fintype ι]
    (φ : ι → X → ℝ) (mu : ι → ℝ) (p : X → ℝ) (lam : ι → ℝ) (eta : ℝ) : ℝ :=
  discreteEntropy p + eta * (∑ x, p x - 1) + ∑ k, lam k * (∑ x, p x * φ k x - mu k)

/-- Definitional unfolding of `maxEntLagrangian`. -/
lemma maxEntLagrangian_def [Fintype X] [Fintype ι]
    (φ : ι → X → ℝ) (mu : ι → ℝ) (p : X → ℝ) (lam : ι → ℝ) :
    maxEntLagrangian φ mu p lam = fun eta ↦
      discreteEntropy p + eta * (∑ x, p x - 1) + ∑ k, lam k * (∑ x, p x * φ k x - mu k) :=
  rfl

/-- Pointwise evaluation of `maxEntLagrangian`. -/
@[simp, grind =]
lemma maxEntLagrangian_apply [Fintype X] [Fintype ι]
    (φ : ι → X → ℝ) (mu : ι → ℝ) (p : X → ℝ) (lam : ι → ℝ) (eta : ℝ) :
    maxEntLagrangian φ mu p lam eta =
      discreteEntropy p + eta * (∑ x, p x - 1) + ∑ k, lam k * (∑ x, p x * φ k x - mu k) :=
  rfl

/-- Dual maximum-entropy objective
$\mathcal{L}_{\mathrm{dual}}(q, \phi, \mu; \lambda) =
\psi_q(\lambda) - \sum_{k \in I} \lambda_k \mu_k$. -/
@[expose]
def maxEntDual [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (mu : ι → ℝ) (lam : ι → ℝ) : ℝ :=
  gibbsLogPartition q φ lam - ∑ k, lam k * mu k

/-- Definitional unfolding of `maxEntDual`. -/
lemma maxEntDual_def [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (mu : ι → ℝ) :
    maxEntDual q φ mu = fun lam ↦ gibbsLogPartition q φ lam - ∑ k, lam k * mu k :=
  rfl

/-- Pointwise evaluation of `maxEntDual`. -/
@[simp, grind =]
lemma maxEntDual_apply [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (mu : ι → ℝ) (lam : ι → ℝ) :
    maxEntDual q φ mu lam = gibbsLogPartition q φ lam - ∑ k, lam k * mu k :=
  rfl

/-- Tikhonov $L^2$-regularized dual maximum-entropy objective
$\mathcal{L}_{\mathrm{dual}}(q, \phi, \mu; \lambda) + \gamma \sum_{k \in I} \lambda_k^2$. -/
@[expose]
def regMaxEntDual [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (mu : ι → ℝ) (reg : ℝ) (lam : ι → ℝ) : ℝ :=
  maxEntDual q φ mu lam + reg * ∑ k, (lam k) ^ 2

/-- Definitional unfolding of `regMaxEntDual`. -/
lemma regMaxEntDual_def [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (mu : ι → ℝ) (reg : ℝ) :
    regMaxEntDual q φ mu reg = fun lam ↦ maxEntDual q φ mu lam + reg * ∑ k, (lam k) ^ 2 :=
  rfl

/-- Pointwise evaluation of `regMaxEntDual`. -/
@[simp, grind =]
lemma regMaxEntDual_apply [Fintype X] [Fintype ι]
    (q : X → ℝ) (φ : ι → X → ℝ) (mu : ι → ℝ) (reg : ℝ) (lam : ι → ℝ) :
    regMaxEntDual q φ mu reg lam = maxEntDual q φ mu lam + reg * ∑ k, (lam k) ^ 2 :=
  rfl

private lemma sum_update_comp [Fintype X] [DecidableEq X]
    (p : X → ℝ) (x : X) (t : ℝ) (g : X → ℝ → ℝ) :
    (∑ y, g y (Function.update p x t y)) =
      g x t + ∑ y ∈ Finset.univ.erase x, g y (p y) := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x), Function.update_self]
  congr 1
  exact Finset.sum_congr rfl fun y hy ↦ by
    rw [Function.update_of_ne (Finset.mem_erase.1 hy).1]

private lemma sum_mul_sum_eq [Fintype X] [Fintype ι]
    (p : X → ℝ) (φ : ι → X → ℝ) (lam : ι → ℝ) :
    (∑ k, lam k * ∑ x, p x * φ k x) = ∑ x, p x * ∑ k, lam k * φ k x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Evaluating the unweighted maximum-entropy Lagrangian at $p_{1,\lambda}$ cancels $\eta$ and
yields the unweighted dual objective $\mathcal{L}_{\mathrm{dual}}(1, \phi, \mu; \lambda)$. -/
theorem maxEntLagrangian_gibbsDist [Fintype X] [Fintype ι] [Nonempty X]
    (φ : ι → X → ℝ) (mu : ι → ℝ) (lam : ι → ℝ) (eta : ℝ) :
    maxEntLagrangian φ mu (gibbsDist (fun _ ↦ 1) φ lam) lam eta =
      maxEntDual (fun _ ↦ 1) φ mu lam := by
  let q : X → ℝ := fun _ ↦ 1
  have hq : ∀ x, 0 ≤ q x := fun _ ↦ zero_le_one
  have hq_pos : ∃ x, 0 < q x := ⟨Classical.arbitrary X, zero_lt_one⟩
  set p := gibbsDist q φ lam
  have hp : IsProbDist p := isProbDist_gibbsDist hq hq_pos φ lam
  have hent : discreteEntropy p =
      gibbsLogPartition q φ lam - ∑ k, lam k * ∑ x, p x * φ k x := by
    rw [discreteEntropy_def, sum_mul_sum_eq p φ lam]
    have hterm : ∀ x : X, Real.negMulLog (p x) =
        p x * gibbsLogPartition q φ lam - p x * ∑ k, lam k * φ k x := fun x ↦ by
      rw [Real.negMulLog, log_gibbsDist_eq hq hq_pos (zero_lt_one : 0 < q x) φ lam,
        Real.log_one, zero_add]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [maxEntLagrangian_apply, maxEntDual_apply, hent, hp.sum_eq_one, sub_self, mul_zero,
    add_zero]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Coordinate partial derivative of the maximum-entropy Lagrangian with respect to $p(x)$ on the
positive locus $p(x) > 0$:
$\frac{\partial \mathcal{L}}{\partial p(x)}(\phi, \mu; p, \lambda, \eta) =
-\log p(x) - 1 + \eta + \sum_{k \in I} \lambda_k \phi_k(x)$. -/
theorem hasDerivAt_maxEntLagrangian_coord [Fintype X] [Fintype ι] [DecidableEq X]
    (φ : ι → X → ℝ) (mu : ι → ℝ) {p : X → ℝ} {x : X} (hx : 0 < p x)
    (lam : ι → ℝ) (eta : ℝ) :
    HasDerivAt (fun t ↦ maxEntLagrangian φ mu (Function.update p x t) lam eta)
      (-Real.log (p x) - 1 + eta + ∑ k, lam k * φ k x) (p x) := by
  have hlog_ev : (fun t ↦ -t * Real.log t) =ᶠ[nhds (p x)] Real.negMulLog := by
    filter_upwards [eventually_gt_nhds hx] with t _
    rw [Real.negMulLog]
  have hnegMul : HasDerivAt Real.negMulLog (-Real.log (p x) - 1) (p x) := by
    have hmul := (hasDerivAt_id (p x)).neg.mul (Real.hasDerivAt_log hx.ne')
    dsimp only [Pi.mul_apply, Pi.neg_apply, id_eq] at hmul
    have hval : -1 * Real.log (p x) + -p x * (p x)⁻¹ = -Real.log (p x) - 1 := by
      have hne : p x ≠ 0 := hx.ne'
      field_simp
      ring
    rw [hval] at hmul
    exact hmul.congr_of_eventuallyEq hlog_ev.symm
  have hent : HasDerivAt (fun t ↦ discreteEntropy (Function.update p x t))
      (-Real.log (p x) - 1) (p x) := by
    have heq : (fun t ↦ discreteEntropy (Function.update p x t)) =
        fun t ↦ Real.negMulLog t + ∑ y ∈ Finset.univ.erase x, Real.negMulLog (p y) := by
      ext t
      rw [discreteEntropy_def]
      exact sum_update_comp p x t (fun _ u ↦ Real.negMulLog u)
    rw [heq]
    exact hnegMul.add_const _
  have hmass : HasDerivAt (fun t ↦ eta * ((∑ y, Function.update p x t y) - 1)) eta (p x) := by
    have heq : (fun t ↦ eta * ((∑ y, Function.update p x t y) - 1)) =
        fun t ↦ eta * (t + (∑ y ∈ Finset.univ.erase x, p y) - 1) := by
      ext t
      rw [sum_update_comp p x t (fun _ u ↦ u)]
    rw [heq]
    have hlin : HasDerivAt (fun t : ℝ ↦ t + (∑ y ∈ Finset.univ.erase x, p y) - 1) 1 (p x) :=
      ((hasDerivAt_id (p x)).add_const _).sub_const 1
    have hmul := hlin.const_mul eta
    rwa [mul_one] at hmul
  have hfeat : ∀ k : ι, HasDerivAt
      (fun t ↦ lam k * ((∑ y, Function.update p x t y * φ k y) - mu k))
      (lam k * φ k x) (p x) := fun k ↦ by
    have heq : (fun t ↦ lam k * ((∑ y, Function.update p x t y * φ k y) - mu k)) =
        fun t ↦ lam k * (t * φ k x + (∑ y ∈ Finset.univ.erase x, p y * φ k y) - mu k) := by
      ext t
      rw [sum_update_comp p x t (fun y u ↦ u * φ k y)]
    rw [heq]
    have hlin : HasDerivAt
        (fun t : ℝ ↦ t * φ k x + (∑ y ∈ Finset.univ.erase x, p y * φ k y) - mu k)
        (φ k x) (p x) := by
      have h1 := (hasDerivAt_id (p x)).mul_const (φ k x)
      have h2 := h1.add_const (∑ y ∈ Finset.univ.erase x, p y * φ k y)
      have h3 := h2.sub_const (mu k)
      rwa [one_mul] at h3
    exact hlin.const_mul (lam k)
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hfeat k
  have hsum_fun :
      (∑ k : ι, fun t ↦ lam k * ((∑ y, Function.update p x t y * φ k y) - mu k)) =
        fun t ↦ ∑ k, lam k * ((∑ y, Function.update p x t y * φ k y) - mu k) := by
    ext t
    simp
  rw [hsum_fun] at hsum
  have htot := (hent.add hmass).add hsum
  have hL_eq : (fun t ↦ maxEntLagrangian φ mu (Function.update p x t) lam eta) =
      fun t ↦ discreteEntropy (Function.update p x t) +
        eta * ((∑ y, Function.update p x t y) - 1) +
        ∑ k, lam k * ((∑ y, Function.update p x t y * φ k y) - mu k) := by
    ext t
    exact maxEntLagrangian_apply φ mu (Function.update p x t) lam eta
  rwa [hL_eq]

/-- Coordinate partial derivative of the dual objective:
$\frac{\partial \mathcal{L}_{\mathrm{dual}}}{\partial \lambda_k}(q, \phi, \mu; \lambda) =
\sum_{x \in X} p_{q,\lambda}(x) \phi_k(x) - \mu_k$. -/
theorem hasDerivAt_maxEntDual_coord [Fintype X] [Fintype ι] [DecidableEq ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (mu : ι → ℝ) (lam : ι → ℝ) (k : ι) :
    HasDerivAt (fun t ↦ maxEntDual q φ mu (Function.update lam k t))
      (∑ x, gibbsDist q φ lam x * φ k x - mu k) (lam k) := by
  have hpsi := hasDerivAt_gibbsLogPartition_coord hq hq_pos φ lam k
  have hlin : HasDerivAt (fun t ↦ ∑ j, Function.update lam k t j * mu j) (mu k) (lam k) := by
    have heq : (fun t ↦ ∑ j, Function.update lam k t j * mu j) =
        fun t ↦ t * mu k + ∑ j ∈ Finset.univ.erase k, lam j * mu j := by
      ext t
      exact sum_update_comp lam k t (fun j u ↦ u * mu j)
    rw [heq]
    have h0 := ((hasDerivAt_id (lam k)).mul_const (mu k)).add_const
      (∑ j ∈ Finset.univ.erase k, lam j * mu j)
    rwa [one_mul] at h0
  have hdual_eq : (fun t ↦ maxEntDual q φ mu (Function.update lam k t)) =
      fun t ↦ gibbsLogPartition q φ (Function.update lam k t) -
        ∑ j, Function.update lam k t j * mu j := by
    ext t
    exact maxEntDual_apply q φ mu (Function.update lam k t)
  rw [hdual_eq]
  exact hpsi.sub hlin

/-- Convexity of the dual objective
$\lambda \mapsto \mathcal{L}_{\mathrm{dual}}(q, \phi, \mu; \lambda)$ on $\mathbb{R}^I$ whenever
$q \ge 0$ and $q(x_0) > 0$ for some $x_0 \in X$. -/
theorem convexOn_maxEntDual [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (mu : ι → ℝ) :
    ConvexOn ℝ Set.univ (maxEntDual q φ mu) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ a b ha hb hab ↦ ?_⟩
  have hpsi := (convexOn_gibbsLogPartition hq hq_pos φ).2
    (Set.mem_univ lam₁) (Set.mem_univ lam₂) ha hb hab
  simp only [smul_eq_mul] at hpsi ⊢
  rw [maxEntDual_apply, maxEntDual_apply, maxEntDual_apply]
  have hlin : (∑ k, (a • lam₁ + b • lam₂) k * mu k) =
      a * (∑ k, lam₁ k * mu k) + b * (∑ k, lam₂ k * mu k) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith

end LagrangianAndDual

/-! ### Minimum cross-entropy, Jaynes maximum entropy, and dual optimality -/

section OptimalityAndDual

variable {X ι : Type*}

private lemma discreteKLDiv_gibbsDist_eq [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) {p : X → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ x, q x = 0 → p x = 0) :
    discreteKLDiv p (gibbsDist q φ lam) =
      discreteKLDiv p q - (∑ k, lam k * ∑ x, p x * φ k x) + gibbsLogPartition q φ lam := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, sum_mul_sum_eq p φ lam]
  have hlogZ : gibbsLogPartition q φ lam = ∑ x, p x * gibbsLogPartition q φ lam := by
    rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]
  rw [hlogZ, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rcases eq_or_ne (p x) 0 with hpx | hpx
  · simp [hpx]
  · have hqx_ne : q x ≠ 0 := mt (hsupp x) hpx
    have hqx : 0 < q x := lt_of_le_of_ne (hq x) (Ne.symm hqx_ne)
    have hpStar : 0 < gibbsDist q φ lam x := gibbsDist_pos hq hq_pos hqx φ lam
    rw [Real.log_div hpx hpStar.ne', Real.log_div hpx hqx.ne',
      log_gibbsDist_eq hq hq_pos hqx φ lam]
    ring

private lemma gibbsDist_supp_subset [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) {p : X → ℝ}
    (hsupp : ∀ x, q x = 0 → p x = 0) :
    ∀ x, gibbsDist q φ lam x = 0 → p x = 0 := by
  intro x hx
  apply hsupp x
  by_contra hqx_ne
  have hpos := gibbsDist_pos hq hq_pos (lt_of_le_of_ne (hq x) (Ne.symm hqx_ne)) φ lam
  linarith

private lemma discreteKLDiv_gibbsDist_pythagorean [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) {p : X → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ x, q x = 0 → p x = 0)
    (hmom : ∀ k, ∑ x, p x * φ k x = ∑ x, gibbsDist q φ lam x * φ k x) :
    discreteKLDiv p q =
      discreteKLDiv (gibbsDist q φ lam) q + discreteKLDiv p (gibbsDist q φ lam) := by
  set pStar := gibbsDist q φ lam
  have hpStar : IsProbDist pStar := isProbDist_gibbsDist hq hq_pos φ lam
  have hsuppStar : ∀ x, q x = 0 → pStar x = 0 := fun x hx ↦ by
    by_contra hne
    have hpos : 0 < pStar x := lt_of_le_of_ne (hpStar.nonneg x) (Ne.symm hne)
    linarith [(gibbsDist_pos_iff hq hq_pos φ lam x).1 hpos]
  have h1 := discreteKLDiv_gibbsDist_eq hq hq_pos φ lam hp hsupp
  have h2 := discreteKLDiv_gibbsDist_eq hq hq_pos φ lam hpStar hsuppStar
  rw [discreteKLDiv_self] at h2
  have hsum_eq : (∑ k, lam k * ∑ x, p x * φ k x) =
      ∑ k, lam k * ∑ x, pStar x * φ k x :=
    Finset.sum_congr rfl fun k _ ↦ by rw [hmom k]
  linarith

/-- **Minimum cross-entropy optimality**: for any discrete probability distribution $p$ on $X$
supported within $\{x : q(x) > 0\}$ and matching the feature expectations of $p_{q,\lambda}$,
$D_{\mathrm{KL}}(p_{q,\lambda} \Vert q) \le D_{\mathrm{KL}}(p \Vert q)$. -/
theorem minCrossEnt_gibbsDist_le [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) {p : X → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ x, q x = 0 → p x = 0)
    (hmom : ∀ k, ∑ x, p x * φ k x = ∑ x, gibbsDist q φ lam x * φ k x) :
    discreteKLDiv (gibbsDist q φ lam) q ≤ discreteKLDiv p q := by
  have hpyth := discreteKLDiv_gibbsDist_pythagorean hq hq_pos φ lam hp hsupp hmom
  have hpStar : IsProbDist (gibbsDist q φ lam) := isProbDist_gibbsDist hq hq_pos φ lam
  have hkl_nn := discreteKLDiv_nonneg hp.nonneg hpStar.nonneg hp.sum_eq_one hpStar.sum_eq_one
    (gibbsDist_supp_subset hq hq_pos φ lam hsupp)
  linarith

/-- **Minimum cross-entropy uniqueness**: for any discrete probability distribution $p$ on $X$
supported within $\{x : q(x) > 0\}$ and matching the feature expectations of $p_{q,\lambda}$,
$D_{\mathrm{KL}}(p_{q,\lambda} \Vert q) = D_{\mathrm{KL}}(p \Vert q)$ if and only if
$p = p_{q,\lambda}$. -/
theorem minCrossEnt_gibbsDist_eq_iff [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (lam : ι → ℝ) {p : X → ℝ} (hp : IsProbDist p)
    (hsupp : ∀ x, q x = 0 → p x = 0)
    (hmom : ∀ k, ∑ x, p x * φ k x = ∑ x, gibbsDist q φ lam x * φ k x) :
    discreteKLDiv (gibbsDist q φ lam) q = discreteKLDiv p q ↔ p = gibbsDist q φ lam := by
  have hpyth := discreteKLDiv_gibbsDist_pythagorean hq hq_pos φ lam hp hsupp hmom
  have hpStar : IsProbDist (gibbsDist q φ lam) := isProbDist_gibbsDist hq hq_pos φ lam
  have hiff := discreteKLDiv_eq_zero_of_isProbDist_iff hp hpStar
    (gibbsDist_supp_subset hq hq_pos φ lam hsupp)
  rw [← hiff]
  constructor <;> intro h <;> linarith

private lemma discreteKLDiv_one_eq_neg_discreteEntropy [Fintype X] (p : X → ℝ) :
    discreteKLDiv p (fun _ ↦ 1) = -discreteEntropy p := by
  rw [discreteKLDiv_eq_sum, discreteEntropy_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [div_one, Real.negMulLog]
  ring

/-- **Jaynes maximum-entropy optimality**: on a nonempty finite type $X$, any discrete probability
distribution $p$ matching the feature expectations of the unweighted Gibbs distribution
$p_{1,\lambda}$ satisfies $H_{\mathbb{R}}(p) \le H_{\mathbb{R}}(p_{1,\lambda})$. -/
theorem discreteEntropy_le_gibbsDist_one [Fintype X] [Fintype ι] [Nonempty X]
    (φ : ι → X → ℝ) (lam : ι → ℝ) {p : X → ℝ} (hp : IsProbDist p)
    (hmom : ∀ k, ∑ x, p x * φ k x = ∑ x, gibbsDist (fun _ ↦ 1) φ lam x * φ k x) :
    discreteEntropy p ≤ discreteEntropy (gibbsDist (fun _ ↦ 1) φ lam) := by
  have hle := minCrossEnt_gibbsDist_le (q := fun _ : X ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) ⟨Classical.arbitrary X, zero_lt_one⟩ φ lam hp
    (fun _ h ↦ absurd h one_ne_zero) hmom
  rw [discreteKLDiv_one_eq_neg_discreteEntropy, discreteKLDiv_one_eq_neg_discreteEntropy] at hle
  linarith

/-- **Jaynes maximum-entropy uniqueness**: on a nonempty finite type $X$, for any discrete
probability distribution $p$ matching the feature expectations of $p_{1,\lambda}$,
$H_{\mathbb{R}}(p) = H_{\mathbb{R}}(p_{1,\lambda})$ if and only if $p = p_{1,\lambda}$. -/
theorem discreteEntropy_eq_gibbsDist_one_iff [Fintype X] [Fintype ι] [Nonempty X]
    (φ : ι → X → ℝ) (lam : ι → ℝ) {p : X → ℝ} (hp : IsProbDist p)
    (hmom : ∀ k, ∑ x, p x * φ k x = ∑ x, gibbsDist (fun _ ↦ 1) φ lam x * φ k x) :
    discreteEntropy p = discreteEntropy (gibbsDist (fun _ ↦ 1) φ lam) ↔
      p = gibbsDist (fun _ ↦ 1) φ lam := by
  have heq := minCrossEnt_gibbsDist_eq_iff (q := fun _ : X ↦ (1 : ℝ))
    (fun _ ↦ zero_le_one) ⟨Classical.arbitrary X, zero_lt_one⟩ φ lam hp
    (fun _ h ↦ absurd h one_ne_zero) hmom
  rw [discreteKLDiv_one_eq_neg_discreteEntropy, discreteKLDiv_one_eq_neg_discreteEntropy] at heq
  simpa [eq_comm, neg_inj] using heq

/-- When $p_{1,\lambda}$ matches the target moments $\mu$, its Shannon entropy equals the
unweighted dual value $\mathcal{L}_{\mathrm{dual}}(1, \phi, \mu; \lambda)$. -/
theorem discreteEntropy_gibbsDist_one_eq_maxEntDual [Fintype X] [Fintype ι] [Nonempty X]
    (φ : ι → X → ℝ) (mu : ι → ℝ) (lam : ι → ℝ)
    (hmom : ∀ k, ∑ x, gibbsDist (fun _ ↦ 1) φ lam x * φ k x = mu k) :
    discreteEntropy (gibbsDist (fun _ ↦ 1) φ lam) = maxEntDual (fun _ ↦ 1) φ mu lam := by
  have hL := maxEntLagrangian_gibbsDist φ mu lam 0
  rw [maxEntLagrangian_apply, zero_mul, add_zero] at hL
  have hzero : (∑ k, lam k * (∑ x, gibbsDist (fun _ ↦ 1) φ lam x * φ k x - mu k)) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [hmom k, sub_self, mul_zero]
  rwa [hzero, add_zero] at hL

/-- First-order stationarity characterization for the dual objective: all coordinate partial
derivatives of $\mathcal{L}_{\mathrm{dual}}(q, \phi, \mu; \cdot)$ vanish at $\lambda$ if and
only if $\sum_{x \in X} p_{q,\lambda}(x) \phi_k(x) = \mu_k$ for every $k \in I$. -/
theorem maxEntDual_stationary_iff [Fintype X] [Fintype ι] [DecidableEq ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (mu : ι → ℝ) (lam : ι → ℝ) :
    (∀ k, HasDerivAt (fun t ↦ maxEntDual q φ mu (Function.update lam k t)) 0 (lam k)) ↔
      ∀ k, ∑ x, gibbsDist q φ lam x * φ k x = mu k := by
  refine ⟨fun h k ↦ ?_, fun h k ↦ ?_⟩
  · have huniq := (h k).unique (hasDerivAt_maxEntDual_coord hq hq_pos φ mu lam k)
    linarith
  · have hderiv := hasDerivAt_maxEntDual_coord hq hq_pos φ mu lam k
    rwa [h k, sub_self] at hderiv

/-- Global optimality characterization for the dual objective: $\lambda$ globally minimizes
$\mathcal{L}_{\mathrm{dual}}(q, \phi, \mu; \cdot)$ on $\mathbb{R}^I$ if and only if
$\sum_{x \in X} p_{q,\lambda}(x) \phi_k(x) = \mu_k$ for every $k \in I$. -/
theorem isMinOn_maxEntDual_iff [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (mu : ι → ℝ) (lam : ι → ℝ) :
    IsMinOn (maxEntDual q φ mu) Set.univ lam ↔
      ∀ k, ∑ x, gibbsDist q φ lam x * φ k x = mu k := by
  refine ⟨fun hmin k ↦ ?_, fun hmom lam' _ ↦ ?_⟩
  · classical
    have hloc : IsLocalMin (fun t ↦ maxEntDual q φ mu (Function.update lam k t)) (lam k) := by
      refine Filter.Eventually.of_forall fun t ↦ ?_
      have hle := hmin (Set.mem_univ (Function.update lam k t))
      rw [Set.mem_ofPred_eq] at hle
      simpa only [Function.update_eq_self] using hle
    have hzero := hloc.hasDerivAt_eq_zero (hasDerivAt_maxEntDual_coord hq hq_pos φ mu lam k)
    linarith
  · set p := gibbsDist q φ lam
    set p' := gibbsDist q φ lam'
    have hp : IsProbDist p := isProbDist_gibbsDist hq hq_pos φ lam
    have hp' : IsProbDist p' := isProbDist_gibbsDist hq hq_pos φ lam'
    have hsupp : ∀ x, q x = 0 → p x = 0 := fun x hx ↦ by
      by_contra hne
      have hpos : 0 < p x := lt_of_le_of_ne (hp.nonneg x) (Ne.symm hne)
      linarith [(gibbsDist_pos_iff hq hq_pos φ lam x).1 hpos]
    have h1 := discreteKLDiv_gibbsDist_eq hq hq_pos φ lam hp hsupp
    rw [discreteKLDiv_self] at h1
    have h2 := discreteKLDiv_gibbsDist_eq hq hq_pos φ lam' hp hsupp
    have hkl_nn := discreteKLDiv_nonneg hp.nonneg hp'.nonneg hp.sum_eq_one hp'.sum_eq_one
      (gibbsDist_supp_subset hq hq_pos φ lam' hsupp)
    have hsum1 : (∑ k, lam k * ∑ x, p x * φ k x) = ∑ k, lam k * mu k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hmom k]
    have hsum2 : (∑ k, lam' k * ∑ x, p x * φ k x) = ∑ k, lam' k * mu k :=
      Finset.sum_congr rfl fun k _ ↦ by rw [hmom k]
    rw [Set.mem_ofPred_eq, maxEntDual_apply, maxEntDual_apply]
    linarith

/-- Strict convexity of the Tikhonov $L^2$-regularized dual objective
$\lambda \mapsto \mathcal{L}_{\mathrm{dual}}(q, \phi, \mu; \lambda) + \gamma \sum_{k \in I}
\lambda_k^2$ on $\mathbb{R}^I$ for any $\gamma > 0$. -/
theorem strictConvexOn_regMaxEntDual [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (mu : ι → ℝ) {reg : ℝ} (hreg : 0 < reg) :
    StrictConvexOn ℝ Set.univ (regMaxEntDual q φ mu reg) := by
  refine ⟨convex_univ, fun lam₁ _ lam₂ _ hne a b ha hb hab ↦ ?_⟩
  have hcvx := (convexOn_maxEntDual hq hq_pos φ mu).2
    (Set.mem_univ lam₁) (Set.mem_univ lam₂) ha.le hb.le hab
  simp only [smul_eq_mul] at hcvx ⊢
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hne
  have hb_eq : b = 1 - a := by linarith
  have hsq_le : ∀ k ∈ (Finset.univ : Finset ι),
      ((a • lam₁ + b • lam₂) k) ^ 2 ≤ a * (lam₁ k) ^ 2 + b * (lam₂ k) ^ 2 := fun k _ ↦ by
    have hdiff : a * (lam₁ k) ^ 2 + b * (lam₂ k) ^ 2 - (a * lam₁ k + b * lam₂ k) ^ 2 =
        a * b * (lam₁ k - lam₂ k) ^ 2 := by
      rw [hb_eq]
      ring
    have hnn : 0 ≤ a * b * (lam₁ k - lam₂ k) ^ 2 := by positivity
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hsq_lt : ((a • lam₁ + b • lam₂) k₀) ^ 2 < a * (lam₁ k₀) ^ 2 + b * (lam₂ k₀) ^ 2 := by
    have hdiff : a * (lam₁ k₀) ^ 2 + b * (lam₂ k₀) ^ 2 - (a * lam₁ k₀ + b * lam₂ k₀) ^ 2 =
        a * b * (lam₁ k₀ - lam₂ k₀) ^ 2 := by
      rw [hb_eq]
      ring
    have hpos : 0 < a * b * (lam₁ k₀ - lam₂ k₀) ^ 2 :=
      mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.2 hk₀))
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  have hsum_lt : (∑ k, ((a • lam₁ + b • lam₂) k) ^ 2) <
      a * (∑ k, (lam₁ k) ^ 2) + b * (∑ k, (lam₂ k) ^ 2) := by
    have hlt := Finset.sum_lt_sum hsq_le ⟨k₀, Finset.mem_univ k₀, hsq_lt⟩
    simpa only [Finset.sum_add_distrib, ← Finset.mul_sum] using hlt
  have hreg_lt := mul_lt_mul_of_pos_left hsum_lt hreg
  rw [regMaxEntDual_apply, regMaxEntDual_apply, regMaxEntDual_apply]
  linarith

/-- Uniqueness of global minimizers for the Tikhonov $L^2$-regularized dual objective when
$\gamma > 0$. -/
theorem unique_isMinOn_regMaxEntDual [Fintype X] [Fintype ι]
    {q : X → ℝ} (hq : ∀ x, 0 ≤ q x) (hq_pos : ∃ x, 0 < q x)
    (φ : ι → X → ℝ) (mu : ι → ℝ) {reg : ℝ} (hreg : 0 < reg)
    {lam₁ lam₂ : ι → ℝ}
    (h₁ : IsMinOn (regMaxEntDual q φ mu reg) Set.univ lam₁)
    (h₂ : IsMinOn (regMaxEntDual q φ mu reg) Set.univ lam₂) :
    lam₁ = lam₂ := by
  by_contra hne
  have hlt := (strictConvexOn_regMaxEntDual hq hq_pos φ mu hreg).2
    (Set.mem_univ lam₁) (Set.mem_univ lam₂) hne
    (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
  have hle₁ := h₁ (Set.mem_univ ((2⁻¹ : ℝ) • lam₁ + (2⁻¹ : ℝ) • lam₂))
  have hle₂ := h₂ (Set.mem_univ ((2⁻¹ : ℝ) • lam₁ + (2⁻¹ : ℝ) • lam₂))
  rw [Set.mem_ofPred_eq] at hle₁ hle₂
  simp only [smul_eq_mul] at hlt
  linarith

end OptimalityAndDual

/-! ### Uniqueness on convex sets, empirical dominance, and support interiority -/

section ConvexUniquenessAndInteriority

variable {X ι : Type*}

/-- **Uniqueness of maximum-entropy distributions on convex sets**: if $S \subseteq \mathbb{R}^X$
is convex and consists of discrete probability distributions, then $H_{\mathbb{R}}$ attains its
maximum on $S$ at most once. -/
theorem unique_maxEnt_on_convex [Fintype X] {S : Set (X → ℝ)}
    (hS : Convex ℝ S) (hprob : ∀ p ∈ S, IsProbDist p)
    {p₁ p₂ : X → ℝ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hmax₁ : IsMaxOn discreteEntropy S p₁) (hmax₂ : IsMaxOn discreteEntropy S p₂) :
    p₁ = p₂ := by
  by_contra hne
  have hmid_mem : (2⁻¹ : ℝ) • p₁ + (2⁻¹ : ℝ) • p₂ ∈ S :=
    hS hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hmid_eq : ((2⁻¹ : ℝ) • p₁ + (2⁻¹ : ℝ) • p₂) = fun x ↦ 2⁻¹ * p₁ x + 2⁻¹ * p₂ x := rfl
  have hle := add_mul_discreteEntropy_le
    (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)
    (hprob p₁ hp₁) (hprob p₂ hp₂)
  have hne_eq : (2⁻¹ : ℝ) * discreteEntropy p₁ + 2⁻¹ * discreteEntropy p₂ ≠
      discreteEntropy (fun x ↦ 2⁻¹ * p₁ x + 2⁻¹ * p₂ x) :=
    (add_mul_discreteEntropy_eq_iff
      (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num)
      (hprob p₁ hp₁) (hprob p₂ hp₂)).not.2 hne
  have hlt : (2⁻¹ : ℝ) * discreteEntropy p₁ + 2⁻¹ * discreteEntropy p₂ <
      discreteEntropy ((2⁻¹ : ℝ) • p₁ + (2⁻¹ : ℝ) • p₂) := by
    rw [hmid_eq]
    exact lt_of_le_of_ne hle hne_eq
  have hle₁ := hmax₁ hmid_mem
  have hle₂ := hmax₂ hmid_mem
  rw [Set.mem_ofPred_eq] at hle₁ hle₂
  linarith

private lemma kl_abs_term_eq {u v : ℝ} (hu : 0 ≤ u) (hv : 0 < v) (v₀ : ℝ) (hv₀ : v = |v₀|) :
    v * klFun (u / v) = u * Real.log (u / v₀) + v - u := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · simp [klFun_zero]
  · have hlog_abs : Real.log (u / v) = Real.log (u / v₀) := by
      rw [hv₀, ← Real.log_abs (u / v₀), abs_div, abs_of_pos hu_pos]
    rw [klFun_apply, hlog_abs]
    have hv' : v ≠ 0 := hv.ne'
    field_simp

private lemma kl_abs_term_midpoint_le {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂) (hv : v ≠ 0) :
    ((2⁻¹ : ℝ) * u₁ + 2⁻¹ * u₂) * Real.log (((2⁻¹ : ℝ) * u₁ + 2⁻¹ * u₂) / v) + |v| -
        ((2⁻¹ : ℝ) * u₁ + 2⁻¹ * u₂) ≤
      2⁻¹ * (u₁ * Real.log (u₁ / v) + |v| - u₁) +
        2⁻¹ * (u₂ * Real.log (u₂ / v) + |v| - u₂) := by
  have hv_pos : 0 < |v| := abs_pos.2 hv
  have hpersp := mul_klFun_div_add_le
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hu₁)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hu₂)
    (mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) hv_pos)
    (mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) hv_pos)
  have hden : (2⁻¹ : ℝ) * |v| + 2⁻¹ * |v| = |v| := by ring
  have hnum₁ : ((2⁻¹ : ℝ) * u₁) / ((2⁻¹ : ℝ) * |v|) = u₁ / |v| := by field_simp
  have hnum₂ : ((2⁻¹ : ℝ) * u₂) / ((2⁻¹ : ℝ) * |v|) = u₂ / |v| := by field_simp
  rw [hden, hnum₁, hnum₂, mul_assoc (2⁻¹ : ℝ) |v|, mul_assoc (2⁻¹ : ℝ) |v|,
    kl_abs_term_eq (by positivity) hv_pos v rfl,
    kl_abs_term_eq hu₁ hv_pos v rfl,
    kl_abs_term_eq hu₂ hv_pos v rfl] at hpersp
  linarith

private lemma kl_abs_term_midpoint_lt {u₁ u₂ v : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (hne : u₁ ≠ u₂) (hv : v ≠ 0) :
    ((2⁻¹ : ℝ) * u₁ + 2⁻¹ * u₂) * Real.log (((2⁻¹ : ℝ) * u₁ + 2⁻¹ * u₂) / v) + |v| -
        ((2⁻¹ : ℝ) * u₁ + 2⁻¹ * u₂) <
      2⁻¹ * (u₁ * Real.log (u₁ / v) + |v| - u₁) +
        2⁻¹ * (u₂ * Real.log (u₂ / v) + |v| - u₂) := by
  have hv_pos : 0 < |v| := abs_pos.2 hv
  have hmul_ne : ((2⁻¹ : ℝ) * u₁) * ((2⁻¹ : ℝ) * |v|) ≠ ((2⁻¹ : ℝ) * u₂) * ((2⁻¹ : ℝ) * |v|) := by
    intro heq
    apply hne
    have hpos : (0 : ℝ) < 2⁻¹ * (2⁻¹ * |v|) := by positivity
    exact mul_right_cancel₀ hpos.ne' (by linarith)
  have hpersp := mul_klFun_div_add_lt_of_ne
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hu₁)
    (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) hu₂)
    (mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) hv_pos)
    (mul_pos (by norm_num : (0 : ℝ) < 2⁻¹) hv_pos) hmul_ne
  have hden : (2⁻¹ : ℝ) * |v| + 2⁻¹ * |v| = |v| := by ring
  have hnum₁ : ((2⁻¹ : ℝ) * u₁) / ((2⁻¹ : ℝ) * |v|) = u₁ / |v| := by field_simp
  have hnum₂ : ((2⁻¹ : ℝ) * u₂) / ((2⁻¹ : ℝ) * |v|) = u₂ / |v| := by field_simp
  rw [hden, hnum₁, hnum₂, mul_assoc (2⁻¹ : ℝ) |v|, mul_assoc (2⁻¹ : ℝ) |v|,
    kl_abs_term_eq (by positivity) hv_pos v rfl,
    kl_abs_term_eq hu₁ hv_pos v rfl,
    kl_abs_term_eq hu₂ hv_pos v rfl] at hpersp
  linarith

/-- **Uniqueness of minimum cross-entropy distributions on convex sets**: if
$S \subseteq \mathbb{R}^X$ is convex and every $p \in S$ is a discrete probability distribution
with $q(x) = 0 \implies p(x) = 0$, then $p \mapsto D_{\mathrm{KL}}(p \Vert q)$ attains its
minimum on $S$ at most once. -/
theorem unique_minCrossEnt_on_convex [Fintype X] {q : X → ℝ}
    {S : Set (X → ℝ)} (hS : Convex ℝ S)
    (hprob : ∀ p ∈ S, IsProbDist p ∧ (∀ x, q x = 0 → p x = 0))
    {p₁ p₂ : X → ℝ} (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S)
    (hmin₁ : IsMinOn (fun p ↦ discreteKLDiv p q) S p₁)
    (hmin₂ : IsMinOn (fun p ↦ discreteKLDiv p q) S p₂) :
    p₁ = p₂ := by
  by_contra hne
  obtain ⟨x₀, hx₀⟩ := Function.ne_iff.1 hne
  have hp₁_prob := (hprob p₁ hp₁).1
  have hsupp₁ := (hprob p₁ hp₁).2
  have hp₂_prob := (hprob p₂ hp₂).1
  have hsupp₂ := (hprob p₂ hp₂).2
  have hqx₀ : q x₀ ≠ 0 := fun hq0 ↦ hx₀ ((hsupp₁ x₀ hq0).trans (hsupp₂ x₀ hq0).symm)
  set m : X → ℝ := (2⁻¹ : ℝ) • p₁ + (2⁻¹ : ℝ) • p₂
  have hm_mem : m ∈ S := hS hp₁ hp₂ (by norm_num) (by norm_num) (by norm_num)
  have hm_prob := (hprob m hm_mem).1
  have hle_term : ∀ x ∈ (Finset.univ : Finset X),
      m x * Real.log (m x / q x) + |q x| - m x ≤
        2⁻¹ * (p₁ x * Real.log (p₁ x / q x) + |q x| - p₁ x) +
          2⁻¹ * (p₂ x * Real.log (p₂ x / q x) + |q x| - p₂ x) := fun x _ ↦ by
    rcases eq_or_ne (q x) 0 with hqx | hqx
    · have hm_eq : m x = (2⁻¹ : ℝ) * p₁ x + 2⁻¹ * p₂ x := rfl
      simp [hqx, hsupp₁ x hqx, hsupp₂ x hqx, hm_eq]
    · exact kl_abs_term_midpoint_le (hp₁_prob.nonneg x) (hp₂_prob.nonneg x) hqx
  have hlt_term : m x₀ * Real.log (m x₀ / q x₀) + |q x₀| - m x₀ <
      2⁻¹ * (p₁ x₀ * Real.log (p₁ x₀ / q x₀) + |q x₀| - p₁ x₀) +
        2⁻¹ * (p₂ x₀ * Real.log (p₂ x₀ / q x₀) + |q x₀| - p₂ x₀) :=
    kl_abs_term_midpoint_lt (hp₁_prob.nonneg x₀) (hp₂_prob.nonneg x₀) hx₀ hqx₀
  have hsum_lt := Finset.sum_lt_sum hle_term ⟨x₀, Finset.mem_univ x₀, hlt_term⟩
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← discreteKLDiv_eq_sum, hm_prob.sum_eq_one, hp₁_prob.sum_eq_one, hp₂_prob.sum_eq_one] at hsum_lt
  have hle₁ := hmin₁ hm_mem
  have hle₂ := hmin₂ hm_mem
  rw [Set.mem_ofPred_eq] at hle₁ hle₂
  linarith

/-- **Empirical entropy dominance**: if $\tilde{p}$ is a discrete probability distribution matching
the target moments $\mu_k = \sum_{x \in X} \tilde{p}(x) \phi_k(x)$ and $p^*$ maximizes
$H_{\mathbb{R}}$ over all discrete probability distributions satisfying those moment constraints,
then $H_{\mathbb{R}}(\tilde{p}) \le H_{\mathbb{R}}(p^*)$. -/
theorem discreteEntropy_le_of_mem_maxEnt [Fintype X]
    (φ : ι → X → ℝ) (mu : ι → ℝ) {pEmp pStar : X → ℝ}
    (hpEmp : IsProbDist pEmp) (hmom : ∀ k, ∑ x, pEmp x * φ k x = mu k)
    (hmax : IsMaxOn discreteEntropy {p | IsProbDist p ∧ ∀ k, ∑ x, p x * φ k x = mu k} pStar) :
    discreteEntropy pEmp ≤ discreteEntropy pStar :=
  hmax ⟨hpEmp, hmom⟩

/-- **Support interiority of maximum-entropy distributions**: if $\tilde{p}$ is a discrete
probability distribution matching the target moments $\mu_k = \sum_{x \in X} \tilde{p}(x) \phi_k(x)$
and $p^*$ maximizes $H_{\mathbb{R}}$ over all discrete probability distributions satisfying those
moment constraints, then every $x \in X$ with $\tilde{p}(x) > 0$ satisfies $p^*(x) > 0$. -/
theorem pos_of_isMaxOn_linearFeatures [Fintype X]
    (φ : ι → X → ℝ) (mu : ι → ℝ) {pEmp pStar : X → ℝ}
    (hpEmp : IsProbDist pEmp) (hmom : ∀ k, ∑ x, pEmp x * φ k x = mu k)
    (hpStar : pStar ∈ {p | IsProbDist p ∧ ∀ k, ∑ x, p x * φ k x = mu k})
    (hmax : IsMaxOn discreteEntropy {p | IsProbDist p ∧ ∀ k, ∑ x, p x * φ k x = mu k} pStar) :
    ∀ x, 0 < pEmp x → 0 < pStar x := by
  classical
  intro x₀ hx₀
  by_contra hnot_pos
  have hpStar_prob : IsProbDist pStar := hpStar.1
  have hmomStar : ∀ k, ∑ x, pStar x * φ k x = mu k := hpStar.2
  have hx₀_star : pStar x₀ = 0 :=
    le_antisymm (not_lt.1 hnot_pos) (hpStar_prob.nonneg x₀)
  set a : ℝ := pEmp x₀
  set C : ℝ := ∑ x ∈ Finset.univ.erase x₀, (Real.negMulLog (pEmp x) - Real.negMulLog (pStar x))
  set t : ℝ := min (2⁻¹ : ℝ) (2⁻¹ * (Real.exp (C / a) / a))
  have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
  have ht_lt_one : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.2 ht_lt_one.le
  set p_t : X → ℝ := (1 - t) • pStar + t • pEmp
  have hp_t_prob : IsProbDist p_t :=
    convex_isProbDist hpStar_prob hpEmp h1t_nonneg ht_pos.le (sub_add_cancel 1 t)
  have hp_t_mom : ∀ k, ∑ x, p_t x * φ k x = mu k := fun k ↦ by
    simp only [p_t, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      Finset.sum_add_distrib, ← Finset.mul_sum, hmomStar k, hmom k]
    ring
  have hle_max : discreteEntropy p_t ≤ discreteEntropy pStar := hmax ⟨hp_t_prob, hp_t_mom⟩
  have hconc : ∀ x : X, (1 - t) * Real.negMulLog (pStar x) + t * Real.negMulLog (pEmp x) ≤
      Real.negMulLog (p_t x) := fun x ↦ by
    have hpt_eq : p_t x = (1 - t) * pStar x + t * pEmp x := rfl
    rw [hpt_eq]
    exact Real.concaveOn_negMulLog.2
      (hpStar_prob.nonneg x) (hpEmp.nonneg x) h1t_nonneg ht_pos.le (sub_add_cancel 1 t)
  have hterm_ge : ∀ x ∈ Finset.univ.erase x₀,
      t * (Real.negMulLog (pEmp x) - Real.negMulLog (pStar x)) ≤
        Real.negMulLog (p_t x) - Real.negMulLog (pStar x) := fun x _ ↦ by
    linarith [hconc x]
  have hsum_ge : t * C ≤
      ∑ x ∈ Finset.univ.erase x₀, (Real.negMulLog (p_t x) - Real.negMulLog (pStar x)) := by
    dsimp only [C]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm_ge
  have hx₀_diff : Real.negMulLog (p_t x₀) - Real.negMulLog (pStar x₀) =
      t * (-a * Real.log (t * a)) := by
    have hpt0 : p_t x₀ = t * a := by
      simp [p_t, hx₀_star, a]
    rw [hpt0, hx₀_star, Real.negMulLog_zero, sub_zero, Real.negMulLog]
    ring
  have hdiff_ge :
      t * (-a * Real.log (t * a) + C) ≤ discreteEntropy p_t - discreteEntropy pStar := by
    rw [discreteEntropy_def, discreteEntropy_def, ← Finset.sum_sub_distrib,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ x₀), hx₀_diff]
    linarith
  have hta_lt : t * a < Real.exp (C / a) := by
    have ht_le : t ≤ 2⁻¹ * (Real.exp (C / a) / a) := min_le_right _ _
    have hmul : t * a ≤ 2⁻¹ * Real.exp (C / a) := by
      calc t * a ≤ (2⁻¹ * (Real.exp (C / a) / a)) * a := mul_le_mul_of_nonneg_right ht_le hx₀.le
        _ = 2⁻¹ * Real.exp (C / a) := by field_simp [hx₀.ne']
    linarith [Real.exp_pos (C / a)]
  have hlog_lt : Real.log (t * a) < C / a :=
    (Real.log_lt_log (mul_pos ht_pos hx₀) hta_lt).trans_eq (Real.log_exp _)
  have hmul_log_lt : a * Real.log (t * a) < C :=
    (mul_lt_mul_of_pos_left hlog_lt hx₀).trans_eq (mul_div_cancel₀ C hx₀.ne')
  have hinner_pos : 0 < -a * Real.log (t * a) + C := by linarith
  have hprod_pos : 0 < t * (-a * Real.log (t * a) + C) := mul_pos ht_pos hinner_pos
  linarith

end ConvexUniquenessAndInteriority

end PaperLib.InformationTheory

end
