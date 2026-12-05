/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.Kernel.WeightedGraphHeatKernel.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.PSeries

/-!
# Sub-Gaussian Heat Kernel Bounds, Poincaré Inequalities, and Power-Law Green Estimates

Analytic regularity theory and power-law Green function asymptotics for reversible random walks on
weighted graphs $(V, \mu)$:

* Two-sided sub-Gaussian heat kernel estimates `SatisfiesHK` ($\mathrm{HK}(\beta)$ for
  $\beta \ge 2$), polynomial ball-volume growth `HasVolumeGrowth` ($V(\alpha)$ for $\alpha > 0$),
  combined scale-invariant estimates `SatisfiesHKAlphaBeta` ($\mathrm{HK}(\alpha, \beta)$), and
  metric volume doubling `HasVolumeDoubling`;
* Weighted ball averages `ballAvg`, quadratic variance minimization and pairwise variance
  identities, and the scale-invariant discrete $L^2$ Poincaré inequality `HasPoincareInequality`
  ($\mathrm{PI}(\beta)$) together with its finite-sum characterization on connected weighted graphs
  with controlled weights;
* Comparable-weight invariance of $V(\alpha)$, volume doubling, and $\mathrm{PI}(\beta)$;
* Unit-ball volume ratio bounds, volume doubling from $\mathrm{HK}(\beta)$ or $V(\alpha)$, and the
  linear lower bound $\alpha \ge 1$ on infinite connected graphs with uniformly bounded-below
  vertex weights;
* The sharp transience dichotomy ($\beta < \alpha$) and uniform two-sided power-law Green function
  estimates $G_\mu(x, y) \asymp d_\mu(x, y)^{\beta - \alpha}$ under $\mathrm{HK}(\alpha, \beta)$.

## Main declarations

* **Sub-Gaussian, volume & Poincaré predicates**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.subGaussianFactor`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.SatisfiesHK`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasVolumeGrowth`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.SatisfiesHKAlphaBeta`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasVolumeDoubling`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.ballAvg`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.HasPoincareInequality`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasPoincareInequality_iff_finset`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.sum_sq_sub_ballAvg_eq_pairwise`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.sum_sq_sub_ballAvg_le_const`.
* **Comparable-weight invariance & volume regularity**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_of_hasComparableWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeGrowth_iff_of_hasComparableWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeDoubling_of_hasComparableWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeDoubling_iff_of_hasComparableWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasPoincareInequality_of_hasComparableWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasPoincareInequality_iff_of_hasComparableWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.volumeBall_one_le_of_hasControlledWeights`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeDoubling_of_satisfiesHK`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.hasVolumeDoubling_of_hasVolumeGrowth`, and
`PaperLib.ProbabilityTheory.WeightedGraphWalk.one_le_alpha_of_hasVolumeGrowth_of_vertexWeight_lower`
  on infinite connected graphs.
* **Power-law Green estimates & transience dichotomy**:
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.alpha_gt_beta_of_transient_hkAlphaBeta`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isTransient_of_hkAlphaBeta`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.isTransient_iff_beta_lt_alpha_of_hkAlphaBeta`,
  `PaperLib.ProbabilityTheory.WeightedGraphWalk.greenFunction_bounds_of_hkAlphaBeta`.

## References

* M. T. Barlow, *Random Walks and Heat Kernels on Graphs*, Cambridge University Press (2017),
  doi:10.1017/9781107415690.
* M. T. Barlow and R. F. Bass, *Stability of parabolic Harnack inequalities*,
  Trans. Amer. Math. Soc. 356 (2004), 1501–1533, doi:10.1090/S0002-9947-03-03414-7.
* T. Delmotte, *Parabolic Harnack inequality and estimates of Markov chains on graphs*,
  Rev. Mat. Iberoam. 15 (1999), 181–232, doi:10.4171/RMI/254.
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  De Gruyter (2010), doi:10.1515/9783110218091.
-/

public section

open Real Filter Topology

namespace PaperLib.ProbabilityTheory.WeightedGraphWalk

/-! ### Section 1: Sub-Gaussian Heat Kernel Bounds, Volume Regularity, and Poincaré Inequalities -/

section PredicatesAndPoincare
variable {V : Type*}

/-- Sub-Gaussian off-diagonal exponential factor
$\exp\bigl(-c (d_\mu(x, y)^\beta / n)^{1 / (\beta - 1)}\bigr)$ for $n \ge 1$, equal to $1$ at
$n = 0$. -/
noncomputable def subGaussianFactor (μ : V → V → ℝ) (β c : ℝ) (x y : V) (n : ℕ) : ℝ :=
  if n = 0 then 1
  else Real.exp (-c * (((graphDist μ x y : ℝ) ^ β / (n : ℝ)) ^ (1 / (β - 1))))

lemma subGaussianFactor_def (μ : V → V → ℝ) (β c : ℝ) (x y : V) (n : ℕ) :
    subGaussianFactor μ β c x y n =
      if n = 0 then 1
      else Real.exp (-c * (((graphDist μ x y : ℝ) ^ β / (n : ℝ)) ^ (1 / (β - 1)))) := by rfl

@[simp, grind =] lemma subGaussianFactor_zero (μ : V → V → ℝ) (β c : ℝ) (x y : V) :
    subGaussianFactor μ β c x y 0 = 1 := by simp [subGaussianFactor_def]

/-- Strict positivity of the sub-Gaussian off-diagonal factor. -/
theorem subGaussianFactor_pos (μ : V → V → ℝ) (β c : ℝ) (x y : V) (n : ℕ) :
    0 < subGaussianFactor μ β c x y n := by
  rw [subGaussianFactor_def]; split_ifs
  · exact zero_lt_one
  · exact Real.exp_pos _

/-- On the diagonal $x = y$, the sub-Gaussian factor equals $1$ whenever $\beta > 1$. -/
theorem subGaussianFactor_self {β : ℝ} (hβ : 1 < β) (μ : V → V → ℝ) (c : ℝ) (x : V)
    (n : ℕ) : subGaussianFactor μ β c x x n = 1 := by
  rw [subGaussianFactor_def]; split_ifs with hn
  · rfl
  · have hβ1 : (1 / (β - 1) : ℝ) ≠ 0 := one_div_ne_zero (by linarith)
    rw [graphDist_self, Nat.cast_zero, Real.zero_rpow (by linarith), zero_div,
      Real.zero_rpow hβ1, mul_zero, Real.exp_zero]

/-- Two-sided sub-Gaussian heat kernel estimate $\mathrm{HK}(\beta)$ with walk dimension
$\beta \ge 2$ inside the discrete-time light cone $d_\mu(x, y) \le n$. -/
@[expose] def SatisfiesHK (μ : V → V → ℝ) (β : ℝ) : Prop :=
  2 ≤ β ∧ ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
    ∀ (x y : V) (n : ℕ), graphDist μ x y ≤ n →
      (c₁ / volumeBall μ x ((n : ℝ) ^ (1 / β))) * subGaussianFactor μ β c₂ x y n ≤
        heatKernel μ x y n ∧
      heatKernel μ x y n ≤
        (c₃ / volumeBall μ x ((n : ℝ) ^ (1 / β))) * subGaussianFactor μ β c₄ x y n

lemma satisfiesHK_def (μ : V → V → ℝ) (β : ℝ) :
    SatisfiesHK μ β = (2 ≤ β ∧ ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (x y : V) (n : ℕ), graphDist μ x y ≤ n →
        (c₁ / volumeBall μ x ((n : ℝ) ^ (1 / β))) * subGaussianFactor μ β c₂ x y n ≤
          heatKernel μ x y n ∧
        heatKernel μ x y n ≤
          (c₃ / volumeBall μ x ((n : ℝ) ^ (1 / β))) * subGaussianFactor μ β c₄ x y n) := rfl

lemma satisfiesHK_iff (μ : V → V → ℝ) (β : ℝ) :
    SatisfiesHK μ β ↔ 2 ≤ β ∧ ∃ c₁ c₂ c₃ c₄ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧ 0 < c₄ ∧
      ∀ (x y : V) (n : ℕ), graphDist μ x y ≤ n →
        (c₁ / volumeBall μ x ((n : ℝ) ^ (1 / β))) * subGaussianFactor μ β c₂ x y n ≤
          heatKernel μ x y n ∧
        heatKernel μ x y n ≤
          (c₃ / volumeBall μ x ((n : ℝ) ^ (1 / β))) * subGaussianFactor μ β c₄ x y n := Iff.rfl

/-- Uniform polynomial ball-volume growth $V(\alpha)$: $\alpha > 0$ and
$V_\mu(x, r) \asymp r^\alpha$ uniformly for all $x \in V$ and $r \ge 1$. -/
@[expose] def HasVolumeGrowth (μ : V → V → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (x : V) (r : ℝ), 1 ≤ r →
    C₁ * r ^ α ≤ volumeBall μ x r ∧ volumeBall μ x r ≤ C₂ * r ^ α

lemma hasVolumeGrowth_def (μ : V → V → ℝ) (α : ℝ) :
    HasVolumeGrowth μ α = (0 < α ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (x : V) (r : ℝ), 1 ≤ r →
      C₁ * r ^ α ≤ volumeBall μ x r ∧ volumeBall μ x r ≤ C₂ * r ^ α) := rfl

lemma hasVolumeGrowth_iff (μ : V → V → ℝ) (α : ℝ) :
    HasVolumeGrowth μ α ↔ 0 < α ∧ ∃ C₁ C₂ : ℝ, 0 < C₁ ∧ 0 < C₂ ∧ ∀ (x : V) (r : ℝ), 1 ≤ r →
      C₁ * r ^ α ≤ volumeBall μ x r ∧ volumeBall μ x r ≤ C₂ * r ^ α := Iff.rfl

/-- Combined sub-Gaussian heat kernel and polynomial volume-growth condition
$\mathrm{HK}(\alpha, \beta)$. -/
@[expose] def SatisfiesHKAlphaBeta (μ : V → V → ℝ) (α β : ℝ) : Prop :=
  SatisfiesHK μ β ∧ HasVolumeGrowth μ α

lemma satisfiesHKAlphaBeta_def (μ : V → V → ℝ) (α β : ℝ) :
    SatisfiesHKAlphaBeta μ α β = (SatisfiesHK μ β ∧ HasVolumeGrowth μ α) := rfl

lemma satisfiesHKAlphaBeta_iff (μ : V → V → ℝ) (α β : ℝ) :
    SatisfiesHKAlphaBeta μ α β ↔ SatisfiesHK μ β ∧ HasVolumeGrowth μ α := Iff.rfl

/-- Metric volume doubling property $V_\mu(x, 2 r) \le C V_\mu(x, r)$ for all $x \in V$ and
$r > 0$. -/
@[expose] def HasVolumeDoubling (μ : V → V → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (x : V) (r : ℝ), 0 < r → volumeBall μ x (2 * r) ≤ C * volumeBall μ x r

lemma hasVolumeDoubling_def (μ : V → V → ℝ) :
    HasVolumeDoubling μ =
      (∃ C : ℝ, 0 < C ∧ ∀ (x : V) (r : ℝ), 0 < r →
        volumeBall μ x (2 * r) ≤ C * volumeBall μ x r) := rfl

lemma hasVolumeDoubling_iff (μ : V → V → ℝ) :
    HasVolumeDoubling μ ↔
      ∃ C : ℝ, 0 < C ∧ ∀ (x : V) (r : ℝ), 0 < r →
        volumeBall μ x (2 * r) ≤ C * volumeBall μ x r := Iff.rfl

private lemma tsum_indicator_closedBall_eq_sum_finset {μ : V → V → ℝ} (g : V → ℝ) {x₀ : V}
    {r : ℝ} (hfin : (closedBall μ x₀ r).Finite) :
    ∑' x : V, Set.indicator (closedBall μ x₀ r) g x = ∑ x ∈ hfin.toFinset, g x := by
  rw [tsum_eq_sum (s := hfin.toFinset)]
  · exact Finset.sum_congr rfl fun x hx ↦ Set.indicator_of_mem (hfin.mem_toFinset.mp hx) _
  · exact fun x hx ↦ Set.indicator_of_notMem (by rwa [← hfin.mem_toFinset]) _

/-- Vertex-weight-averaged mean $f_{B_\mu(x_0, r)} = V_\mu(x_0, r)^{-1}
\sum_{x \in B_\mu(x_0, r)} f(x) \mu(x)$ of $f$ over the closed ball $B_\mu(x_0, r)$. -/
noncomputable def ballAvg (μ : V → V → ℝ) (f : V → ℝ) (x₀ : V) (r : ℝ) : ℝ :=
  (volumeBall μ x₀ r)⁻¹ *
    ∑' x : V, Set.indicator (closedBall μ x₀ r) (fun x ↦ f x * vertexWeight μ x) x

lemma ballAvg_def (μ : V → V → ℝ) (f : V → ℝ) (x₀ : V) (r : ℝ) :
    ballAvg μ f x₀ r =
      (volumeBall μ x₀ r)⁻¹ *
        ∑' x : V, Set.indicator (closedBall μ x₀ r) (fun x ↦ f x * vertexWeight μ x) x := by rfl

/-- When $B_\mu(x_0, r)$ is finite, `ballAvg` equals the finite weighted average over
`hfin.toFinset`. -/
theorem ballAvg_eq_sum_finset {μ : V → V → ℝ} (f : V → ℝ) {x₀ : V} {r : ℝ}
    (hfin : (closedBall μ x₀ r).Finite) :
    ballAvg μ f x₀ r =
      (volumeBall μ x₀ r)⁻¹ * ∑ x ∈ hfin.toFinset, f x * vertexWeight μ x := by
  rw [ballAvg_def, tsum_indicator_closedBall_eq_sum_finset _ hfin]

private lemma sum_sub_ballAvg_mul_vertexWeight {μ : V → V → ℝ} (f : V → ℝ) {x₀ : V} {r : ℝ}
    (hfin : (closedBall μ x₀ r).Finite) (hV : volumeBall μ x₀ r ≠ 0) :
    ∑ x ∈ hfin.toFinset, (f x - ballAvg μ f x₀ r) * vertexWeight μ x = 0 := by
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← volumeBall_eq_sum_finset hfin, ballAvg_eq_sum_finset f hfin]
  have hcancel : volumeBall μ x₀ r ≠ 0 := hV
  calc (∑ x ∈ hfin.toFinset, f x * vertexWeight μ x) -
        ((volumeBall μ x₀ r)⁻¹ * ∑ x ∈ hfin.toFinset, f x * vertexWeight μ x) *
          volumeBall μ x₀ r
      = (∑ x ∈ hfin.toFinset, f x * vertexWeight μ x) -
          ((volumeBall μ x₀ r) * (volumeBall μ x₀ r)⁻¹) *
            ∑ x ∈ hfin.toFinset, f x * vertexWeight μ x := by ring
    _ = 0 := by rw [mul_inv_cancel₀ hcancel, one_mul, sub_self]

/-- Pairwise variance identity on a finite ball of nonnegative radius:
$\sum_{x \in B} (f(x) - f_B)^2 \mu(x) = (2 V_\mu(x_0, r))^{-1}
\sum_{x \in B} \sum_{y \in B} (f(x) - f(y))^2 \mu(x) \mu(y)$. -/
theorem sum_sq_sub_ballAvg_eq_pairwise {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (f : V → ℝ) {x₀ : V} {r : ℝ} (hr : 0 ≤ r) (hfin : (closedBall μ x₀ r).Finite) :
    ∑ x ∈ hfin.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x =
      (2 * volumeBall μ x₀ r)⁻¹ *
        ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
          (f x - f y) ^ 2 * (vertexWeight μ x * vertexWeight μ y) := by
  have hVpos : 0 < volumeBall μ x₀ r := volumeBall_pos_of_finite hμ hr hfin
  have hzero := sum_sub_ballAvg_mul_vertexWeight f hfin hVpos.ne'
  have hVB : ∑ y ∈ hfin.toFinset, vertexWeight μ y = volumeBall μ x₀ r :=
    (volumeBall_eq_sum_finset hfin).symm
  have hexpand : ∀ x y : V,
      (f x - f y) ^ 2 * (vertexWeight μ x * vertexWeight μ y) =
        ((f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x) * vertexWeight μ y +
          vertexWeight μ x * ((f y - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ y) -
          (2 * ((f x - ballAvg μ f x₀ r) * vertexWeight μ x)) *
            ((f y - ballAvg μ f x₀ r) * vertexWeight μ y) := fun x y ↦ by ring
  have hdouble : ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
        (f x - f y) ^ 2 * (vertexWeight μ x * vertexWeight μ y) =
      (2 * volumeBall μ x₀ r) *
        ∑ x ∈ hfin.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x := by
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
        ((f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x) * vertexWeight μ y =
        (∑ x ∈ hfin.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x) *
          volumeBall μ x₀ r := by
      simp_rw [← Finset.mul_sum, hVB]; rw [← Finset.sum_mul]
    have h2 : ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
        vertexWeight μ x * ((f y - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ y) =
        volumeBall μ x₀ r *
          ∑ y ∈ hfin.toFinset, (f y - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ y := by
      simp_rw [← Finset.mul_sum]; rw [← Finset.sum_mul, hVB]
    have h3 : ∑ x ∈ hfin.toFinset, ∑ y ∈ hfin.toFinset,
        (2 * ((f x - ballAvg μ f x₀ r) * vertexWeight μ x)) *
          ((f y - ballAvg μ f x₀ r) * vertexWeight μ y) = 0 := by
      simp_rw [← Finset.mul_sum, hzero, mul_zero]; rw [Finset.sum_const_zero]
    rw [h1, h2, h3]; ring
  rw [hdouble, inv_mul_cancel_left₀ (by positivity)]

/-- Quadratic variance minimization: the weighted ball mean `ballAvg` minimizes
$\sum_{x \in B_\mu(x_0, r)} (f(x) - a)^2 \mu(x)$ over all constants $a \in \mathbb{R}$. -/
theorem sum_sq_sub_ballAvg_le_const {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (f : V → ℝ) {x₀ : V} {r : ℝ} (hfin : (closedBall μ x₀ r).Finite) (a : ℝ) :
    ∑ x ∈ hfin.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x ≤
      ∑ x ∈ hfin.toFinset, (f x - a) ^ 2 * vertexWeight μ x := by
  by_cases hemp : hfin.toFinset = ∅
  · simp [hemp]
  · obtain ⟨y₀, hy₀⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
    have hVpos : 0 < volumeBall μ x₀ r := by
      rw [volumeBall_eq_sum_finset hfin]
      exact lt_of_lt_of_le (hμ.vertexWeight_pos y₀)
        (Finset.single_le_sum (fun y _ ↦ vertexWeight_nonneg hμ.nonneg y) hy₀)
    have hzero := sum_sub_ballAvg_mul_vertexWeight f hfin hVpos.ne'
    have hdecomp : ∀ x : V, (f x - a) ^ 2 * vertexWeight μ x =
        (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x +
          2 * (ballAvg μ f x₀ r - a) * ((f x - ballAvg μ f x₀ r) * vertexWeight μ x) +
          (ballAvg μ f x₀ r - a) ^ 2 * vertexWeight μ x := fun x ↦ by ring
    have hsum_eq : ∑ x ∈ hfin.toFinset, (f x - a) ^ 2 * vertexWeight μ x =
        (∑ x ∈ hfin.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x) +
          (ballAvg μ f x₀ r - a) ^ 2 * volumeBall μ x₀ r := by
      simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hzero, ← volumeBall_eq_sum_finset hfin]; ring
    rw [hsum_eq]
    linarith [mul_nonneg (sq_nonneg (ballAvg μ f x₀ r - a)) hVpos.le]

/-- Scale-invariant discrete $L^2$ Poincaré inequality $\mathrm{PI}(\beta)$ with exponent
$\beta \in \mathbb{R}$ and ball-dilation factor $C' \ge 1$. -/
@[expose] def HasPoincareInequality (μ : V → V → ℝ) (β : ℝ) : Prop :=
  ∃ C_P C' : ℝ, 0 < C_P ∧ 1 ≤ C' ∧ ∀ (f : V → ℝ) (x₀ : V) (r : ℝ), 0 < r →
    ∑' x : V, Set.indicator (closedBall μ x₀ r)
      (fun x ↦ (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x) x ≤
    C_P * r ^ β * ∑' x : V, Set.indicator (closedBall μ x₀ (C' * r))
      (fun x ↦ ∑' y : V, Set.indicator (closedBall μ x₀ (C' * r))
        (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x

lemma hasPoincareInequality_def (μ : V → V → ℝ) (β : ℝ) :
    HasPoincareInequality μ β =
      (∃ C_P C' : ℝ, 0 < C_P ∧ 1 ≤ C' ∧ ∀ (f : V → ℝ) (x₀ : V) (r : ℝ), 0 < r →
        ∑' x : V, Set.indicator (closedBall μ x₀ r)
          (fun x ↦ (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x) x ≤
        C_P * r ^ β * ∑' x : V, Set.indicator (closedBall μ x₀ (C' * r))
          (fun x ↦ ∑' y : V, Set.indicator (closedBall μ x₀ (C' * r))
            (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x) := rfl

lemma hasPoincareInequality_iff (μ : V → V → ℝ) (β : ℝ) :
    HasPoincareInequality μ β ↔
      ∃ C_P C' : ℝ, 0 < C_P ∧ 1 ≤ C' ∧ ∀ (f : V → ℝ) (x₀ : V) (r : ℝ), 0 < r →
        ∑' x : V, Set.indicator (closedBall μ x₀ r)
          (fun x ↦ (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x) x ≤
        C_P * r ^ β * ∑' x : V, Set.indicator (closedBall μ x₀ (C' * r))
          (fun x ↦ ∑' y : V, Set.indicator (closedBall μ x₀ (C' * r))
            (fun y ↦ (f x - f y) ^ 2 * μ x y) y) x := Iff.rfl

/-- Finite-sum characterization of `HasPoincareInequality` on any connected weighted graph with
controlled weights. -/
theorem hasPoincareInequality_iff_finset {μ : V → V → ℝ} (hμ : IsWeightedGraph μ)
    (hcw : HasControlledWeights μ) (hconn : (graphAdj μ).Connected) (β : ℝ) :
    HasPoincareInequality μ β ↔
      ∃ C_P C' : ℝ, 0 < C_P ∧ 1 ≤ C' ∧ ∀ (f : V → ℝ) (x₀ : V) (r : ℝ), 0 < r →
        ∑ x ∈ (finite_closedBall hμ hcw hconn x₀ r).toFinset,
          (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x ≤
        C_P * r ^ β *
          ∑ x ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
            ∑ y ∈ (finite_closedBall hμ hcw hconn x₀ (C' * r)).toFinset,
              (f x - f y) ^ 2 * μ x y := by
  rw [hasPoincareInequality_iff]
  refine exists_congr fun C_P ↦ exists_congr fun C' ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ forall_congr' fun f ↦ forall_congr' fun x₀ ↦
    forall_congr' fun r ↦ imp_congr_right fun _ ↦ ?_
  have hfin_r := finite_closedBall hμ hcw hconn x₀ r
  have hfin_Cr := finite_closedBall hμ hcw hconn x₀ (C' * r)
  rw [tsum_indicator_closedBall_eq_sum_finset _ hfin_r,
    tsum_indicator_closedBall_eq_sum_finset _ hfin_Cr]
  have hinner : ∑ x ∈ hfin_Cr.toFinset,
      (∑' y : V, Set.indicator (closedBall μ x₀ (C' * r)) (fun y ↦ (f x - f y) ^ 2 * μ x y) y) =
      ∑ x ∈ hfin_Cr.toFinset, ∑ y ∈ hfin_Cr.toFinset, (f x - f y) ^ 2 * μ x y :=
    Finset.sum_congr rfl fun x _ ↦ tsum_indicator_closedBall_eq_sum_finset _ hfin_Cr
  rw [hinner]

end PredicatesAndPoincare

/-! ### Section 2: Comparable-Weight Invariance, Volume Doubling, and Exponent Bounds -/

section InvarianceAndDoubling
variable {V : Type*}

/-- Polynomial volume growth $V(\alpha)$ transfers across comparable symmetric weights on a
standard weighted graph. -/
theorem hasVolumeGrowth_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) {α : ℝ} (hvg : HasVolumeGrowth μ α) :
    HasVolumeGrowth ν α := by
  have hstdν := isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp
  rcases hcomp with ⟨C, hC, hle⟩; rcases hvg with ⟨hα, C₁, C₂, hC₁, hC₂, hvol⟩
  refine ⟨hα, C⁻¹ * C₁, C * C₂, by positivity, by positivity, fun x r hr ↦ ?_⟩
  have hcomp_vol := HasComparableWeights.volumeBall_le hstd.isWeightedGraph
    hstdν.isWeightedGraph hC hle (hstd.finite_closedBall x r)
  rcases hvol x r hr with ⟨hlo, hhi⟩
  exact ⟨le_trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hC.le))
      hcomp_vol.1,
    le_trans hcomp_vol.2 (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hhi hC.le)⟩

/-- Equivalence of polynomial volume growth $V(\alpha)$ under comparable symmetric weights on a
standard weighted graph. -/
theorem hasVolumeGrowth_iff_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) (α : ℝ) :
    HasVolumeGrowth μ α ↔ HasVolumeGrowth ν α :=
  ⟨hasVolumeGrowth_of_hasComparableWeights hstd hν_symm hcomp,
    hasVolumeGrowth_of_hasComparableWeights
      (isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp)
      hstd.isWeightedGraph.symm hcomp.symm⟩

/-- Volume doubling transfers across comparable symmetric weights on a standard weighted graph. -/
theorem hasVolumeDoubling_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) (hvd : HasVolumeDoubling μ) :
    HasVolumeDoubling ν := by
  have hstdν := isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp
  rcases hcomp with ⟨C, hC, hle⟩; rcases hvd with ⟨C_D, hCD, hvol⟩
  refine ⟨C ^ 2 * C_D, by positivity, fun x r hr ↦ ?_⟩
  have h2r := HasComparableWeights.volumeBall_le hstd.isWeightedGraph
    hstdν.isWeightedGraph hC hle (hstd.finite_closedBall x (2 * r))
  have hr_le := HasComparableWeights.volumeBall_le hstd.isWeightedGraph
    hstdν.isWeightedGraph hC hle (hstd.finite_closedBall x r)
  have hμ_r : volumeBall μ x r ≤ C * volumeBall ν x r := by
    have := mul_le_mul_of_nonneg_left hr_le.1 hC.le
    rwa [mul_inv_cancel_left₀ hC.ne'] at this
  calc volumeBall ν x (2 * r)
      ≤ C * volumeBall μ x (2 * r) := h2r.2
    _ ≤ C * (C_D * volumeBall μ x r) := mul_le_mul_of_nonneg_left (hvol x r hr) hC.le
    _ ≤ C * (C_D * (C * volumeBall ν x r)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hμ_r hCD.le) hC.le
    _ = C ^ 2 * C_D * volumeBall ν x r := by ring

/-- Equivalence of volume doubling under comparable symmetric weights on a standard weighted
graph. -/
theorem hasVolumeDoubling_iff_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) :
    HasVolumeDoubling μ ↔ HasVolumeDoubling ν :=
  ⟨hasVolumeDoubling_of_hasComparableWeights hstd hν_symm hcomp,
    hasVolumeDoubling_of_hasComparableWeights
      (isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp)
      hstd.isWeightedGraph.symm hcomp.symm⟩

/-- The discrete $L^2$ Poincaré inequality $\mathrm{PI}(\beta)$ transfers across comparable
symmetric weights on a standard weighted graph. -/
theorem hasPoincareInequality_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) {β : ℝ} (hpi : HasPoincareInequality μ β) :
    HasPoincareInequality ν β := by
  have hstdν := isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp
  have hμ := hstd.isWeightedGraph; have hν := hstdν.isWeightedGraph
  rw [hasPoincareInequality_iff_finset hμ hstd.hasControlledWeights hstd.connected] at hpi
  rw [hasPoincareInequality_iff_finset hν hstdν.hasControlledWeights hstdν.connected]
  rcases hcomp with ⟨C, hC, hle⟩; rcases hpi with ⟨C_P, C', hCP, hC', hbound⟩
  refine ⟨C ^ 2 * C_P, C', by positivity, hC', fun f x₀ r hr ↦ ?_⟩
  let hfinμ_r := finite_closedBall hμ hstd.hasControlledWeights hstd.connected x₀ r
  let hfinν_r := finite_closedBall hν hstdν.hasControlledWeights hstdν.connected x₀ r
  let hfinμ_Cr := finite_closedBall hμ hstd.hasControlledWeights hstd.connected x₀ (C' * r)
  let hfinν_Cr := finite_closedBall hν hstdν.hasControlledWeights hstdν.connected x₀ (C' * r)
  have hset_r : hfinν_r.toFinset = hfinμ_r.toFinset := by
    ext x; simp [HasComparableWeights.closedBall_eq ⟨C, hC, hle⟩ x₀ r]
  have hset_Cr : hfinμ_Cr.toFinset = hfinν_Cr.toFinset := by
    ext x; simp [HasComparableWeights.closedBall_eq ⟨C, hC, hle⟩ x₀ (C' * r)]
  have hmin := sum_sq_sub_ballAvg_le_const hν f hfinν_r (ballAvg μ f x₀ r)
  have hlhs : ∑ x ∈ hfinν_r.toFinset, (f x - ballAvg ν f x₀ r) ^ 2 * vertexWeight ν x ≤
      C * ∑ x ∈ hfinμ_r.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x := by
    refine le_trans hmin ?_
    rw [hset_r, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    have hvx := (HasComparableWeights.vertexWeight_le hμ hν hle x).2
    linarith [mul_le_mul_of_nonneg_left hvx (sq_nonneg (f x - ballAvg μ f x₀ r))]
  have hrhs : ∑ x ∈ hfinμ_Cr.toFinset, ∑ y ∈ hfinμ_Cr.toFinset, (f x - f y) ^ 2 * μ x y ≤
      C * ∑ x ∈ hfinν_Cr.toFinset, ∑ y ∈ hfinν_Cr.toFinset, (f x - f y) ^ 2 * ν x y := by
    rw [hset_Cr, Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hedge : μ x y ≤ C * ν x y := by
      have h := mul_le_mul_of_nonneg_left (hle x y).1 hC.le
      rwa [mul_inv_cancel_left₀ hC.ne'] at h
    linarith [mul_le_mul_of_nonneg_left hedge (sq_nonneg (f x - f y))]
  calc ∑ x ∈ hfinν_r.toFinset, (f x - ballAvg ν f x₀ r) ^ 2 * vertexWeight ν x
      ≤ C * ∑ x ∈ hfinμ_r.toFinset, (f x - ballAvg μ f x₀ r) ^ 2 * vertexWeight μ x := hlhs
    _ ≤ C * (C_P * r ^ β *
          ∑ x ∈ hfinμ_Cr.toFinset, ∑ y ∈ hfinμ_Cr.toFinset, (f x - f y) ^ 2 * μ x y) :=
        mul_le_mul_of_nonneg_left (hbound f x₀ r hr) hC.le
    _ ≤ C * (C_P * r ^ β *
          (C * ∑ x ∈ hfinν_Cr.toFinset, ∑ y ∈ hfinν_Cr.toFinset, (f x - f y) ^ 2 * ν x y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hrhs (by positivity)) hC.le
    _ = C ^ 2 * C_P * r ^ β *
          ∑ x ∈ hfinν_Cr.toFinset, ∑ y ∈ hfinν_Cr.toFinset, (f x - f y) ^ 2 * ν x y := by ring

/-- Equivalence of the discrete $L^2$ Poincaré inequality $\mathrm{PI}(\beta)$ under comparable
symmetric weights on a standard weighted graph. -/
theorem hasPoincareInequality_iff_of_hasComparableWeights {μ ν : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) (hν_symm : ∀ x y, ν x y = ν y x)
    (hcomp : HasComparableWeights μ ν) (β : ℝ) :
    HasPoincareInequality μ β ↔ HasPoincareInequality ν β :=
  ⟨hasPoincareInequality_of_hasComparableWeights hstd hν_symm hcomp,
    hasPoincareInequality_of_hasComparableWeights
      (isStandardWeightedGraph_of_hasComparableWeights hstd hν_symm hcomp)
      hstd.isWeightedGraph.symm hcomp.symm⟩

/-- On a standard weighted graph, the unit-ball volume is uniformly bounded by a constant
multiple of the center vertex weight: $V_\mu(x, 1) \le C \mu(x)$. -/
theorem volumeBall_one_le_of_hasControlledWeights {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : V, volumeBall μ x 1 ≤ C * vertexWeight μ x := by
  classical
  have hμ := hstd.isWeightedGraph
  rcases hstd.hasControlledWeights with ⟨C₀, hC₀, hcw_bound⟩
  have hC₀pos : 0 < C₀ := lt_trans zero_lt_one hC₀
  refine ⟨1 + C₀ ^ 2, by positivity, fun x ↦ ?_⟩
  have hfin1 := hstd.finite_closedBall x 1
  rw [volumeBall_eq_sum_finset hfin1]
  have hadj_of_mem : ∀ y ∈ hfin1.toFinset.erase x, (graphAdj μ).Adj x y := fun y hy ↦ by
    rcases Finset.mem_erase.mp hy with ⟨hne, hmem⟩
    have hd : graphDist μ x y ≤ 1 := by
      exact_mod_cast (mem_closedBall_iff μ x y 1).mp (hfin1.mem_toFinset.mp hmem)
    have hpos : 0 < graphDist μ x y := graphDist_pos_of_ne hstd.connected (Ne.symm hne)
    exact (graphDist_eq_one_iff μ x y).mp (by omega)
  have hcard : (hfin1.toFinset.erase x).card ≤ C₀ := by
    have hsum_le : ∑ y ∈ hfin1.toFinset.erase x, markovKernel μ x y ≤ 1 :=
      le_trans ((summable_markovKernel hμ x).sum_le_tsum _ fun y _ ↦ markovKernel_nonneg hμ x y)
        (tsum_markovKernel_eq_one hμ x).le
    have hsum_ge : ((hfin1.toFinset.erase x).card : ℝ) * (1 / C₀) ≤
        ∑ y ∈ hfin1.toFinset.erase x, markovKernel μ x y := by
      simpa using Finset.sum_le_sum fun y hy ↦ hcw_bound x y (hadj_of_mem y hy)
    exact (div_le_one hC₀pos).mp (by linarith [mul_one_div ((hfin1.toFinset.erase x).card : ℝ) C₀])
  have hvy_le : ∀ y ∈ hfin1.toFinset.erase x, vertexWeight μ y ≤ C₀ * vertexWeight μ x := by
    intro y hy
    have h := hcw_bound y x (hadj_of_mem y hy).symm
    rw [markovKernel_def, div_le_div_iff₀ hC₀pos (hμ.vertexWeight_pos y), one_mul] at h
    have hmyx : μ y x ≤ vertexWeight μ x := hμ.symm y x ▸ hμ.le_vertexWeight x y
    linarith [mul_le_mul_of_nonneg_left hmyx hC₀pos.le]
  have hx_mem : x ∈ hfin1.toFinset :=
    hfin1.mem_toFinset.mpr (self_mem_closedBall μ x zero_le_one)
  rw [← Finset.add_sum_erase _ _ hx_mem]
  have hsum_er : ∑ y ∈ hfin1.toFinset.erase x, vertexWeight μ y ≤
      ((hfin1.toFinset.erase x).card : ℝ) * (C₀ * vertexWeight μ x) := by
    simpa using Finset.sum_le_sum hvy_le
  have hcard_mul :=
    mul_le_mul_of_nonneg_right hcard (mul_nonneg hC₀pos.le (hμ.vertexWeight_pos x).le)
  linarith [show C₀ * (C₀ * vertexWeight μ x) = C₀ ^ 2 * vertexWeight μ x by ring]

private lemma volumeBall_nat_le_of_hasControlledWeights {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (k : ℕ) (x : V), volumeBall μ x k ≤ C ^ k * vertexWeight μ x := by
  classical
  have hμ := hstd.isWeightedGraph
  obtain ⟨C₁, _, hball1⟩ := volumeBall_one_le_of_hasControlledWeights hstd
  let C := max C₁ 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  refine ⟨C, hC1, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro x
    have hfin0 := hstd.finite_closedBall x (0 : ℝ)
    have hsub0 : hfin0.toFinset ⊆ {x} := fun y hy ↦ by
      have hle := (mem_closedBall_iff μ x y 0).mp (hfin0.mem_toFinset.mp hy)
      have h0 : graphDist μ x y = 0 := by exact_mod_cast le_antisymm hle (Nat.cast_nonneg _)
      exact Finset.mem_singleton.mpr ((graphDist_eq_zero_iff hstd.connected).mp h0).symm
    rw [pow_zero, one_mul, Nat.cast_zero, volumeBall_eq_sum_finset hfin0]
    exact le_trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun y _ _ ↦ vertexWeight_nonneg hμ.nonneg y)
      (by simp)
  | succ k ih =>
    intro x
    have hfin_k1 := hstd.finite_closedBall x ((k + 1 : ℕ) : ℝ)
    have hfin_k := hstd.finite_closedBall x (k : ℝ)
    have hcov : hfin_k1.toFinset ⊆
        hfin_k.toFinset.biUnion fun z ↦ (hstd.finite_closedBall z 1).toFinset := fun y hy ↦ by
      have hy_dist : graphDist μ x y ≤ k + 1 := by
        exact_mod_cast (mem_closedBall_iff μ x y ((k + 1 : ℕ) : ℝ)).mp (hfin_k1.mem_toFinset.mp hy)
      by_cases hxy : x = y
      · subst hxy
        exact Finset.mem_biUnion.mpr ⟨x, hfin_k.mem_toFinset.mpr
          (self_mem_closedBall μ x (Nat.cast_nonneg k)),
          (hstd.finite_closedBall x 1).mem_toFinset.mpr (self_mem_closedBall μ x zero_le_one)⟩
      · obtain ⟨p, hp⟩ := hstd.connected.exists_walk_length_eq_dist x y
        have hp_rev : p.reverse.length = graphDist μ x y := by
          rw [SimpleGraph.Walk.length_reverse, hp, ← graphDist_def]
        cases hq : p.reverse with
        | nil =>
          rw [hq, SimpleGraph.Walk.length_nil] at hp_rev
          exact absurd ((graphDist_eq_zero_iff hstd.connected).mp hp_rev.symm) hxy
        | @cons _ z _ hadj_yz q' =>
          have hq'_len : q'.length + 1 = graphDist μ x y := by
            rw [hq, SimpleGraph.Walk.length_cons] at hp_rev; exact hp_rev
          have hxz : graphDist μ x z ≤ k := by
            have hdzx : graphDist μ z x ≤ q'.length := by
              rw [graphDist_def]; exact SimpleGraph.dist_le q'
            rw [graphDist_comm] at hdzx; omega
          have hzy : graphDist μ z y ≤ 1 := by rw [(graphDist_eq_one_iff μ z y).mpr hadj_yz.symm]
          exact Finset.mem_biUnion.mpr ⟨z, hfin_k.mem_toFinset.mpr
            ((mem_closedBall_iff μ x z (k : ℝ)).mpr (by exact_mod_cast hxz)),
            (hstd.finite_closedBall z 1).mem_toFinset.mpr
              ((mem_closedBall_iff μ z y 1).mpr (by exact_mod_cast hzy))⟩
    have hbiUnion_le : ∀ s : Finset V,
        ∑ y ∈ s.biUnion (fun z ↦ (hstd.finite_closedBall z 1).toFinset), vertexWeight μ y ≤
          ∑ z ∈ s, ∑ y ∈ (hstd.finite_closedBall z 1).toFinset, vertexWeight μ y := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ihs =>
        rw [Finset.biUnion_insert, Finset.sum_insert ha]
        have hun := Finset.sum_union_inter (s₁ := (hstd.finite_closedBall a 1).toFinset)
          (s₂ := s.biUnion (fun z ↦ (hstd.finite_closedBall z 1).toFinset)) (f := vertexWeight μ)
        have hnn := Finset.sum_nonneg (s := (hstd.finite_closedBall a 1).toFinset ∩
          s.biUnion (fun z ↦ (hstd.finite_closedBall z 1).toFinset))
          fun y _ ↦ vertexWeight_nonneg hμ.nonneg y
        linarith
    rw [volumeBall_eq_sum_finset hfin_k1]
    calc ∑ y ∈ hfin_k1.toFinset, vertexWeight μ y
        ≤ ∑ z ∈ hfin_k.toFinset, ∑ y ∈ (hstd.finite_closedBall z 1).toFinset, vertexWeight μ y :=
          le_trans (Finset.sum_le_sum_of_subset_of_nonneg hcov
            fun y _ _ ↦ vertexWeight_nonneg hμ.nonneg y) (hbiUnion_le _)
      _ = ∑ z ∈ hfin_k.toFinset, volumeBall μ z 1 :=
          Finset.sum_congr rfl fun z _ ↦
            (volumeBall_eq_sum_finset (hstd.finite_closedBall z 1)).symm
      _ ≤ ∑ z ∈ hfin_k.toFinset, C * vertexWeight μ z :=
          Finset.sum_le_sum fun z _ ↦ le_trans (hball1 z)
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (vertexWeight_nonneg hμ.nonneg z))
      _ = C * volumeBall μ x (k : ℝ) := by
          rw [← Finset.mul_sum, volumeBall_eq_sum_finset hfin_k]
      _ ≤ C ^ (k + 1) * vertexWeight μ x := by
          rw [pow_succ', mul_assoc]; exact mul_le_mul_of_nonneg_left (ih x) hCpos.le

/-- Two-sided sub-Gaussian heat kernel estimates $\mathrm{HK}(\beta)$ imply volume doubling on a
standard weighted graph. -/
theorem hasVolumeDoubling_of_satisfiesHK {μ : V → V → ℝ} (hstd : IsStandardWeightedGraph μ)
    {β : ℝ} (hhk : SatisfiesHK μ β) : HasVolumeDoubling μ := by
  classical
  have hμ := hstd.isWeightedGraph
  rcases hhk with ⟨hβ, c₁, c₂, _, _, hc₁, hc₂, _, _, hbound⟩
  obtain ⟨C_b, _, hball_nat⟩ := volumeBall_nat_le_of_hasControlledWeights hstd
  have hβpos : 0 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  let e₀ : ℝ := Real.exp (-c₂ * ((2 : ℝ) ^ (β + 1)) ^ (1 / (β - 1)))
  have he₀ : 0 < e₀ := Real.exp_pos _
  let K : ℝ := max ((c₁ * e₀)⁻¹) (C_b ^ 8)
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x r hr ↦ ?_⟩
  by_cases hr4 : 4 ≤ r
  · let n : ℕ := Nat.floor (r ^ β)
    have hrβ_ge : 4 * r ≤ r ^ β := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ r) hβ
      rw [Real.rpow_two, sq] at h1; nlinarith
    have hn_ge_half : r ^ β / 2 ≤ (n : ℝ) := by linarith [Nat.sub_one_lt_floor (r ^ β)]
    have hn_ge_2r : 2 * r ≤ (n : ℝ) := by linarith
    have hn_pos : 0 < n := by exact_mod_cast (show (0 : ℝ) < (n : ℝ) by linarith)
    have hn_rpow_le : (n : ℝ) ^ (1 / β) ≤ r := by
      calc (n : ℝ) ^ (1 / β)
          ≤ (r ^ β) ^ (1 / β) := Real.rpow_le_rpow (Nat.cast_nonneg n)
              (Nat.floor_le (by positivity)) (by positivity)
        _ = r := by rw [← Real.rpow_mul hr.le, mul_one_div_cancel hβpos.ne', Real.rpow_one]
    have hV_le := volumeBall_mono hμ.nonneg hn_rpow_le (hstd.finite_closedBall x r)
    have hV_pos : 0 < volumeBall μ x ((n : ℝ) ^ (1 / β)) := hstd.volumeBall_pos x (by positivity)
    have hfin2r := hstd.finite_closedBall x (2 * r)
    have hterm_lo : ∀ y ∈ hfin2r.toFinset,
        (c₁ * e₀ / volumeBall μ x r) * vertexWeight μ y ≤ markovKernelPow μ n x y := fun y hy ↦ by
      have hdy_le : (graphDist μ x y : ℝ) ≤ 2 * r :=
        (mem_closedBall_iff μ x y (2 * r)).mp (hfin2r.mem_toFinset.mp hy)
      have hlo := (hbound x y n (by exact_mod_cast le_trans hdy_le hn_ge_2r)).1
      have hfac_ge : e₀ ≤ subGaussianFactor μ β c₂ x y n := by
        rw [subGaussianFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne']
        apply Real.exp_le_exp.mpr
        have hquot_le : (graphDist μ x y : ℝ) ^ β / (n : ℝ) ≤ (2 : ℝ) ^ (β + 1) := by
          have hnum := Real.rpow_le_rpow (Nat.cast_nonneg _) hdy_le hβpos.le
          rw [Real.mul_rpow (by norm_num) hr.le] at hnum
          have hrβ_pos : 0 < r ^ β := by positivity
          calc (graphDist μ x y : ℝ) ^ β / (n : ℝ)
              ≤ ((2 : ℝ) ^ β * r ^ β) / (r ^ β / 2) :=
                div_le_div₀ (by positivity) hnum (by positivity) hn_ge_half
            _ = (2 : ℝ) ^ (β + 1) := by
                rw [Real.rpow_add (by norm_num), Real.rpow_one]; field_simp [hrβ_pos.ne']
        nlinarith [Real.rpow_le_rpow (by positivity) hquot_le (by positivity : 0 ≤ 1 / (β - 1))]
      have hdiv_ge := div_le_div_of_nonneg_left hc₁.le hV_pos hV_le
      have hp_ge : c₁ * e₀ / volumeBall μ x r ≤ heatKernel μ x y n := by
        calc c₁ * e₀ / volumeBall μ x r = (c₁ / volumeBall μ x r) * e₀ := by ring
          _ ≤ (c₁ / volumeBall μ x ((n : ℝ) ^ (1 / β))) * subGaussianFactor μ β c₂ x y n :=
              mul_le_mul hdiv_ge hfac_ge he₀.le (by positivity)
          _ ≤ heatKernel μ x y n := hlo
      have hvy_pos := hμ.vertexWeight_pos y
      simpa [heatKernel_def, div_mul_cancel₀ _ hvy_pos.ne'] using
        mul_le_mul_of_nonneg_right hp_ge hvy_pos.le
    have hsumm : Summable (fun y ↦ markovKernelPow μ n x y) :=
      summable_of_hasFiniteSupport
        (finite_support_markovKernelPow hμ hstd.hasControlledWeights n x)
    have hsum_ge : (c₁ * e₀ / volumeBall μ x r) * volumeBall μ x (2 * r) ≤ 1 := by
      rw [volumeBall_eq_sum_finset hfin2r, Finset.mul_sum]
      exact le_trans (Finset.sum_le_sum hterm_lo)
        (le_trans (hsumm.sum_le_tsum hfin2r.toFinset fun y _ ↦ markovKernelPow_nonneg hμ n x y)
          (markovKernelPow_tsum_eq_one hμ hstd.hasControlledWeights n x).le)
    have hV_r_pos : 0 < volumeBall μ x r := hstd.volumeBall_pos x hr.le
    have hbound_A : volumeBall μ x (2 * r) ≤ (c₁ * e₀)⁻¹ * volumeBall μ x r := by
      have h1 := (div_mul_eq_mul_div (c₁ * e₀) (volumeBall μ x r) (volumeBall μ x (2 * r))) ▸
        hsum_ge
      have h2 := (div_le_one hV_r_pos).mp h1
      have h3 := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr (mul_pos hc₁ he₀).le)
      rwa [inv_mul_cancel_left₀ (mul_pos hc₁ he₀).ne'] at h3
    exact le_trans hbound_A
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (volumeBall_nonneg hμ.nonneg x r))
  · push Not at hr4
    have hvx_le : vertexWeight μ x ≤ volumeBall μ x r := by
      rw [volumeBall_eq_sum_finset (hstd.finite_closedBall x r)]
      exact Finset.single_le_sum (fun y _ ↦ vertexWeight_nonneg hμ.nonneg y)
        ((hstd.finite_closedBall x r).mem_toFinset.mpr (self_mem_closedBall μ x hr.le))
    have hup : volumeBall μ x (2 * r) ≤ C_b ^ 8 * volumeBall μ x r :=
      calc volumeBall μ x (2 * r)
          ≤ volumeBall μ x ((8 : ℕ) : ℝ) :=
            volumeBall_mono hμ.nonneg (by norm_num; linarith) (hstd.finite_closedBall x _)
        _ ≤ C_b ^ 8 * vertexWeight μ x := hball_nat 8 x
        _ ≤ C_b ^ 8 * volumeBall μ x r := mul_le_mul_of_nonneg_left hvx_le (by positivity)
    exact le_trans hup
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (volumeBall_nonneg hμ.nonneg x r))

/-- Polynomial volume growth $V(\alpha)$ implies volume doubling on a standard weighted graph. -/
theorem hasVolumeDoubling_of_hasVolumeGrowth {μ : V → V → ℝ} (hstd : IsStandardWeightedGraph μ)
    {α : ℝ} (hvg : HasVolumeGrowth μ α) :
    HasVolumeDoubling μ := by
  have hμ := hstd.isWeightedGraph
  rcases hvg with ⟨_, C₁, C₂, hC₁, hC₂, hvol⟩
  obtain ⟨C_ball, hCball, hmu_ge⟩ := volumeBall_one_le_of_hasControlledWeights hstd
  let K := max (C₂ * (2 : ℝ) ^ α / C₁) (C_ball * (C₂ * (2 : ℝ) ^ α / C₁))
  refine ⟨K, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun x r hr ↦ ?_⟩
  by_cases hr1 : 1 ≤ r
  · have hup := (hvol x (2 * r) (by linarith)).2
    have hlo := (hvol x r hr1).1
    rw [Real.mul_rpow (by norm_num) (by linarith)] at hup
    have hbound : volumeBall μ x (2 * r) ≤ (C₂ * (2 : ℝ) ^ α / C₁) * volumeBall μ x r := by
      have h1 : (C₂ * (2 : ℝ) ^ α / C₁) * (C₁ * r ^ α) = C₂ * ((2 : ℝ) ^ α * r ^ α) := by
        field_simp [hC₁.ne']
      linarith [mul_le_mul_of_nonneg_left hlo (by positivity : 0 ≤ C₂ * (2 : ℝ) ^ α / C₁)]
    exact le_trans hbound
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (volumeBall_nonneg hμ.nonneg x r))
  · push Not at hr1
    have hup : volumeBall μ x (2 * r) ≤ C₂ * (2 : ℝ) ^ α :=
      le_trans (volumeBall_mono hμ.nonneg (by linarith) (hstd.finite_closedBall x 2))
        (hvol x 2 (by norm_num)).2
    have hlo1 : C₁ ≤ volumeBall μ x 1 := by simpa using (hvol x 1 le_rfl).1
    have hvx_le : vertexWeight μ x ≤ volumeBall μ x r := by
      rw [volumeBall_eq_sum_finset (hstd.finite_closedBall x r)]
      exact Finset.single_le_sum (fun y _ ↦ vertexWeight_nonneg hμ.nonneg y)
        ((hstd.finite_closedBall x r).mem_toFinset.mpr (self_mem_closedBall μ x hr.le))
    have h1 : C₁ ≤ C_ball * volumeBall μ x r :=
      le_trans hlo1 (le_trans (hmu_ge x) (mul_le_mul_of_nonneg_left hvx_le hCball.le))
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C₂ * (2 : ℝ) ^ α / C₁)
    have h3 : C₂ * (2 : ℝ) ^ α / C₁ * C₁ = C₂ * (2 : ℝ) ^ α := div_mul_cancel₀ _ hC₁.ne'
    have hbound : volumeBall μ x (2 * r) ≤
        (C_ball * (C₂ * (2 : ℝ) ^ α / C₁)) * volumeBall μ x r := by linarith
    exact le_trans hbound
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (volumeBall_nonneg hμ.nonneg x r))

private lemma exists_graphDist_eq_of_le {μ : V → V → ℝ} (hconn : (graphAdj μ).Connected)
    (x₀ : V) :
    ∀ (d : ℕ) (z : V), graphDist μ x₀ z = d → ∀ j ≤ d, ∃ v : V, graphDist μ x₀ v = j
  | 0, _, _, j, hj => ⟨x₀, by simp [Nat.le_zero.mp hj]⟩
  | d + 1, z, hz, j, hj => by
    by_cases hjd : j = d + 1
    · exact ⟨z, hjd ▸ hz⟩
    · obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist x₀ z
      have hp_rev : p.reverse.length = d + 1 := by
        rw [SimpleGraph.Walk.length_reverse, hp, ← graphDist_def, hz]
      cases hq : p.reverse with
      | nil => rw [hq] at hp_rev; simp at hp_rev
      | @cons _ w _ hadj_zw q =>
        have hq_len : q.length = d := by rw [hq, SimpleGraph.Walk.length_cons] at hp_rev; omega
        have hle_d : graphDist μ x₀ w ≤ d := by
          have hwx : graphDist μ w x₀ ≤ q.length := by
            rw [graphDist_def]; exact SimpleGraph.dist_le q
          rw [graphDist_comm] at hwx; omega
        have hge_d : d ≤ graphDist μ x₀ w := by
          have htri := graphDist_triangle hconn x₀ w z
          have hwz : graphDist μ w z = 1 := (graphDist_eq_one_iff μ w z).mpr hadj_zw.symm
          omega
        exact exists_graphDist_eq_of_le hconn x₀ d w (le_antisymm hle_d hge_d) j (by omega)

/-- On any infinite connected weighted graph whose vertex weights are uniformly bounded below by
$c_0 > 0$, polynomial volume growth $V(\alpha)$ forces $\alpha \ge 1$. -/
theorem one_le_alpha_of_hasVolumeGrowth_of_vertexWeight_lower [Infinite V] {μ : V → V → ℝ}
    (hconn : (graphAdj μ).Connected) (hμ : IsWeightedGraph μ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hvw : ∀ x : V, c₀ ≤ vertexWeight μ x) {α : ℝ} (hvg : HasVolumeGrowth μ α) :
    1 ≤ α := by
  classical
  rcases hvg with ⟨_, C₁, C₂, hC₁, hC₂, hvol⟩
  obtain ⟨x₀⟩ := hconn.nonempty
  have hlin : ∀ N : ℕ, 1 ≤ N → ((N + 1 : ℕ) : ℝ) * c₀ ≤ C₂ * (N : ℝ) ^ α := by
    intro N hN
    have hN1_r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    have hg_nn : ∀ y : V,
        0 ≤ Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ) y := fun y ↦ by
      by_cases hy : y ∈ closedBall μ x₀ (N : ℝ)
      · rw [Set.indicator_of_mem hy]; exact vertexWeight_nonneg hμ.nonneg y
      · rw [Set.indicator_of_notMem hy]
    have hsumm_g : Summable (Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ)) := by
      by_contra hns
      have h0 := tsum_eq_zero_of_not_summable hns
      rw [← volumeBall_def] at h0
      linarith [show 0 < C₁ * (N : ℝ) ^ α by positivity, (hvol x₀ (N : ℝ) hN1_r).1]
    have hfin_N : (closedBall μ x₀ (N : ℝ)).Finite := by
      by_contra hinf
      obtain ⟨s, hs_sub, hs_card⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq
        (Nat.floor (volumeBall μ x₀ (N : ℝ) / c₀) + 1)
      have hsum_le : ∑ y ∈ s,
          Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ) y ≤
          volumeBall μ x₀ (N : ℝ) := by
        rw [volumeBall_def]; exact hsumm_g.sum_le_tsum s fun y _ ↦ hg_nn y
      have hsum_ge : (s.card : ℝ) * c₀ ≤
          ∑ y ∈ s, Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ) y := by
        calc (s.card : ℝ) * c₀ = ∑ _ ∈ s, c₀ := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ y ∈ s, Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ) y :=
              Finset.sum_le_sum fun y hy ↦ by rw [Set.indicator_of_mem (hs_sub hy)]; exact hvw y
      have hgt : volumeBall μ x₀ (N : ℝ) < (s.card : ℝ) * c₀ := by
        rw [← div_lt_iff₀ hc₀, hs_card, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one _
      linarith
    have hex_out : ∃ z : V, z ∉ closedBall μ x₀ (N : ℝ) := by
      by_contra hall; push Not at hall
      have : Finite V := Set.finite_univ_iff.mp (hfin_N.subset fun z _ ↦ hall z)
      exact not_finite V
    obtain ⟨z, hz_out⟩ := hex_out
    have hz_gt : N < graphDist μ x₀ z := by
      rw [mem_closedBall_iff, not_le] at hz_out; exact_mod_cast hz_out
    have hex_all : ∀ j : ℕ, ∃ v : V, j ≤ N → graphDist μ x₀ v = j := fun j ↦ by
      by_cases hj : j ≤ N
      · obtain ⟨v, hv⟩ := exists_graphDist_eq_of_le hconn x₀ _ z rfl j (by omega)
        exact ⟨v, fun _ ↦ hv⟩
      · exact ⟨x₀, fun h ↦ absurd h hj⟩
    choose v hv_spec using hex_all
    have hinj : Set.InjOn v (Finset.range (N + 1) : Set ℕ) := fun i hi j hj hij ↦ by
      have hi' := hv_spec i (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hi)))
      have hj' := hv_spec j (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_coe.mp hj)))
      rw [hij] at hi'; exact hi'.symm.trans hj'
    let S : Finset V := (Finset.range (N + 1)).image v
    have hS_ge : ((N + 1 : ℕ) : ℝ) * c₀ ≤
        ∑ y ∈ S, Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ) y := by
      calc ((N + 1 : ℕ) : ℝ) * c₀
          = (S.card : ℝ) * c₀ := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
        _ = ∑ _ ∈ S, c₀ := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ S, Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ) y :=
            Finset.sum_le_sum fun y hy ↦ by
              rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
              have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
              have hmem : v j ∈ closedBall μ x₀ (N : ℝ) := by
                rw [mem_closedBall_iff, hv_spec j hjN]; exact_mod_cast hjN
              rw [Set.indicator_of_mem hmem]; exact hvw (v j)
    have hS_le : ∑ y ∈ S, Set.indicator (closedBall μ x₀ (N : ℝ)) (vertexWeight μ) y ≤
        volumeBall μ x₀ (N : ℝ) := by
      rw [volumeBall_def]; exact hsumm_g.sum_le_tsum S fun y _ ↦ hg_nn y
    exact le_trans hS_ge (le_trans hS_le (hvol x₀ (N : ℝ) hN1_r).2)
  by_contra hlt; push Not at hlt
  let δ : ℝ := 1 - α
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  let N : ℕ := max 1 (Nat.ceil ((C₂ / c₀ + 1) ^ (1 / δ)))
  have hN1 : 1 ≤ N := le_max_left _ _
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hN_ge : (C₂ / c₀ + 1) ^ (1 / δ) ≤ (N : ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right 1 _)
  have hrpow_ge : C₂ / c₀ + 1 ≤ (N : ℝ) ^ δ := by
    calc C₂ / c₀ + 1
        = ((C₂ / c₀ + 1) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hδ.ne', Real.rpow_one]
      _ ≤ (N : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hN_ge hδ.le
  have hmul : (C₂ + c₀) * (N : ℝ) ^ α ≤ c₀ * (N : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hrpow_ge (mul_pos hc₀ (Real.rpow_pos_of_pos hNpos α)).le
    have h2 : c₀ * (N : ℝ) ^ α * (C₂ / c₀ + 1) = (C₂ + c₀) * (N : ℝ) ^ α := by
      calc c₀ * (N : ℝ) ^ α * (C₂ / c₀ + 1)
          = (c₀ * (C₂ / c₀) + c₀) * (N : ℝ) ^ α := by ring
        _ = (C₂ + c₀) * (N : ℝ) ^ α := by rw [mul_div_cancel₀ _ hc₀.ne']
    have h3 : c₀ * (N : ℝ) ^ α * (N : ℝ) ^ δ = c₀ * (N : ℝ) := by
      rw [mul_assoc, ← Real.rpow_add hNpos, show α + δ = 1 by dsimp only [δ]; ring, Real.rpow_one]
    linarith
  have hup := hlin N hN1
  have hN1_gt : c₀ * (N : ℝ) < ((N + 1 : ℕ) : ℝ) * c₀ := by push_cast; nlinarith
  have hpos_term : 0 < c₀ * (N : ℝ) ^ α := mul_pos hc₀ (Real.rpow_pos_of_pos hNpos α)
  linarith

end InvarianceAndDoubling

/-! ### Section 3: Power-Law Green Function Estimates and Transience Dichotomy -/

section GreenTransience
variable {V : Type*}

private lemma rpow_tail_sum_upper {q : ℝ} (hq : 1 < q) :
    ∃ T₂ : ℝ, 0 < T₂ ∧ ∀ M : ℕ, 1 ≤ M →
      Summable (fun n : ℕ ↦ ((n + M : ℕ) : ℝ) ^ (-q)) ∧
      ∑' n : ℕ, ((n + M : ℕ) : ℝ) ^ (-q) ≤ T₂ * (M : ℝ) ^ (1 - q) := by
  have hsumm_all : Summable (fun n : ℕ ↦ (n : ℝ) ^ (-q)) :=
    (Real.summable_nat_rpow_inv.mpr hq).congr fun n ↦ by rw [Real.rpow_neg (Nat.cast_nonneg n)]
  let r : ℝ := (2 : ℝ) ^ (1 - q)
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hgeom : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  refine ⟨1 / (1 - r), by positivity, fun M hM ↦ ?_⟩
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hsumm : Summable (fun n : ℕ ↦ ((n + M : ℕ) : ℝ) ^ (-q)) :=
    (summable_nat_add_iff M).mpr hsumm_all
  refine ⟨hsumm, ?_⟩
  have hblock : ∀ K : ℕ,
      ∑ n ∈ Finset.range (2 ^ K * M - M), ((n + M : ℕ) : ℝ) ^ (-q) ≤
      (M : ℝ) ^ (1 - q) * (∑ k ∈ Finset.range K, r ^ k) := by
    intro K; induction K with
    | zero => simp
    | succ K ih =>
      have h1 : M ≤ 2 ^ K * M := Nat.le_mul_of_pos_left M (pow_pos (by norm_num) K)
      have h2 : 2 ^ (K + 1) * M = 2 ^ K * M + 2 ^ K * M := by ring
      have hadd : 2 ^ (K + 1) * M - M = (2 ^ K * M - M) + 2 ^ K * M := by omega
      rw [Finset.sum_range_succ, mul_add, hadd, Finset.sum_range_add]
      refine add_le_add ih ?_
      have hterm_le : ∀ j ∈ Finset.range (2 ^ K * M),
          (((2 ^ K * M - M + j) + M : ℕ) : ℝ) ^ (-q) ≤ ((2 : ℝ) ^ K * (M : ℝ)) ^ (-q) :=
        fun j _ ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
          (by exact_mod_cast (by omega : 2 ^ K * M ≤ (2 ^ K * M - M + j) + M)) (by linarith)
      have hsum_le := Finset.sum_le_sum hterm_le
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat] at hsum_le
      have hsimp : (2 : ℝ) ^ K * (M : ℝ) * ((2 : ℝ) ^ K * (M : ℝ)) ^ (-q) =
          (M : ℝ) ^ (1 - q) * r ^ K := by
        have hrK : r ^ K = (2 : ℝ) ^ ((K : ℝ) * (1 - q)) := by
          dsimp only [r]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm]
        have hMs : (M : ℝ) ^ (1 - q) = (M : ℝ) * (M : ℝ) ^ (-q) := by
          rw [show (1 - q : ℝ) = 1 + (-q) by ring, Real.rpow_add hMpos, Real.rpow_one]
        rw [Real.mul_rpow (by positivity) hMpos.le, hrK, hMs,
          show ((2 : ℝ) ^ K) ^ (-q) = (2 : ℝ) ^ ((K : ℝ) * (-q)) by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]]
        have h2eq : (2 : ℝ) ^ K * (2 : ℝ) ^ ((K : ℝ) * (-q)) =
            (2 : ℝ) ^ ((K : ℝ) * (1 - q)) := by
          rw [← Real.rpow_natCast (2 : ℝ) K, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
        calc (2 : ℝ) ^ K * (M : ℝ) * ((2 : ℝ) ^ ((K : ℝ) * (-q)) * (M : ℝ) ^ (-q))
            = ((2 : ℝ) ^ K * (2 : ℝ) ^ ((K : ℝ) * (-q))) * ((M : ℝ) * (M : ℝ) ^ (-q)) := by ring
          _ = (M : ℝ) * (M : ℝ) ^ (-q) * (2 : ℝ) ^ ((K : ℝ) * (1 - q)) := by rw [h2eq]; ring
      rwa [hsimp] at hsum_le
  have hle_const : ∀ K : ℕ,
      ∑ n ∈ Finset.range (2 ^ K * M - M), ((n + M : ℕ) : ℝ) ^ (-q) ≤
      1 / (1 - r) * (M : ℝ) ^ (1 - q) := fun K ↦ by
    refine le_trans (hblock K) ?_
    rw [one_div, mul_comm (1 - r)⁻¹, ← tsum_geometric_of_lt_one hr0 hr1]
    exact mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum _ fun _ _ ↦ pow_nonneg hr0 _)
      (Real.rpow_nonneg hMpos.le _)
  have htend_idx : Tendsto (fun K : ℕ ↦ 2 ^ K * M - M) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b + 1, fun K hK ↦ ?_⟩
    have h2K : K + 1 ≤ 2 ^ K := Nat.lt_two_pow_self
    have h1 : (K + 1) * M ≤ 2 ^ K * M := Nat.mul_le_mul_right M h2K
    have h2 : K * M + M = (K + 1) * M := by ring
    have h3 : b ≤ K * M := le_trans (by omega : b ≤ K) (Nat.le_mul_of_pos_right K hM)
    omega
  exact le_of_tendsto (hsumm.hasSum.tendsto_sum_nat.comp htend_idx)
    (Eventually.of_forall hle_const)

private lemma exp_neg_mul_rpow_le (c p : ℝ) (hc : 0 < c) (hp : 0 < p) :
    ∃ M : ℝ, 0 < M ∧ ∀ u : ℝ, 0 < u → Real.exp (-c * u) ≤ M * u ^ (-p) := by
  let m : ℕ := Nat.ceil p
  have hm : p ≤ (m : ℝ) := Nat.le_ceil p
  refine ⟨max 1 ((m.factorial : ℝ) / c ^ m), by positivity, fun u hu ↦ ?_⟩
  by_cases hu1 : u ≤ 1
  · have hexp_le : Real.exp (-c * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have h1_le : 1 ≤ u ^ (-p) := by
      rw [Real.rpow_neg hu.le, one_le_inv₀ (Real.rpow_pos_of_pos hu p)]
      exact Real.rpow_le_one hu.le hu1 hp.le
    calc Real.exp (-c * u) ≤ 1 := hexp_le
      _ ≤ max 1 ((m.factorial : ℝ) / c ^ m) * 1 := by
          linarith [le_max_left 1 ((m.factorial : ℝ) / c ^ m)]
      _ ≤ max 1 ((m.factorial : ℝ) / c ^ m) * u ^ (-p) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
  · push Not at hu1
    have hpow_le : (c * u) ^ m / (m.factorial : ℝ) ≤ Real.exp (c * u) :=
      Real.pow_div_factorial_le_exp (c * u) (by positivity) m
    have h1 : Real.exp (-c * u) ≤ (m.factorial : ℝ) / (c * u) ^ m := by
      rw [neg_mul, Real.exp_neg, le_div_iff₀ (pow_pos (mul_pos hc hu) m),
        inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _)]
      linarith [(div_le_iff₀ (by positivity : (0 : ℝ) < (m.factorial : ℝ))).mp hpow_le]
    have h2 : (m.factorial : ℝ) / (c * u) ^ m = ((m.factorial : ℝ) / c ^ m) * u ^ (-(m : ℝ)) := by
      rw [mul_pow, Real.rpow_neg hu.le, Real.rpow_natCast]; field_simp [hc.ne', hu.ne']
    have h3 : u ^ (-(m : ℝ)) ≤ u ^ (-p) :=
      Real.rpow_le_rpow_of_exponent_le hu1.le (by linarith)
    calc Real.exp (-c * u) ≤ ((m.factorial : ℝ) / c ^ m) * u ^ (-(m : ℝ)) := h2 ▸ h1
      _ ≤ ((m.factorial : ℝ) / c ^ m) * u ^ (-p) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ max 1 ((m.factorial : ℝ) / c ^ m) * u ^ (-p) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hu.le _)

private lemma volumeBall_nat_rpow_bounds {μ : V → V → ℝ} {α β C₁ C₂ : ℝ} (hβ : 0 < β)
    (hvol : ∀ (x : V) (r : ℝ), 1 ≤ r →
      C₁ * r ^ α ≤ volumeBall μ x r ∧ volumeBall μ x r ≤ C₂ * r ^ α)
    (x : V) {n : ℕ} (hn : 1 ≤ n) :
    C₁ * (n : ℝ) ^ (α / β) ≤ volumeBall μ x ((n : ℝ) ^ (1 / β)) ∧
      volumeBall μ x ((n : ℝ) ^ (1 / β)) ≤ C₂ * (n : ℝ) ^ (α / β) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h := hvol x ((n : ℝ) ^ (1 / β)) (Real.one_le_rpow hn1 (by positivity))
  rwa [← Real.rpow_mul hnpos.le, one_div_mul_eq_div] at h

/-- Transience together with $\mathrm{HK}(\alpha, \beta)$ on a standard weighted graph forces
$\beta < \alpha$. -/
theorem alpha_gt_beta_of_transient_hkAlphaBeta {μ : V → V → ℝ} (hstd : IsStandardWeightedGraph μ)
    (htrans : IsTransient μ) {α β : ℝ} (hhk : SatisfiesHKAlphaBeta μ α β) :
    β < α := by
  rcases hhk with ⟨⟨hβ, c₁, c₂, _, _, hc₁, _, _, _, hbound⟩, ⟨_, C₁, C₂, _, hC₂, hvol⟩⟩
  obtain ⟨x⟩ := hstd.nonempty
  by_contra hle; push Not at hle
  have hβpos : 0 < β := by linarith
  have hterm : ∀ n : ℕ, 1 ≤ n → (c₁ / C₂) * ((n : ℝ)⁻¹) ≤ heatKernel μ x x n := fun n hn ↦ by
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlo := (hbound x x n (by simp)).1
    rw [subGaussianFactor_self (by linarith) μ c₂ x n, mul_one] at hlo
    have hVup := (volumeBall_nat_rpow_bounds hβpos hvol x hn).2
    have hVpos : 0 < volumeBall μ x ((n : ℝ) ^ (1 / β)) := hstd.volumeBall_pos x (by positivity)
    have hdiv := div_le_div_of_nonneg_left hc₁.le hVpos hVup
    have hpow_le : (n : ℝ) ^ (α / β) ≤ (n : ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hn1 ((div_le_one hβpos).mpr hle)
    have hdiv2 : c₁ / (C₂ * (n : ℝ)) ≤ c₁ / (C₂ * (n : ℝ) ^ (α / β)) :=
      div_le_div_of_nonneg_left hc₁.le (by positivity) (mul_le_mul_of_nonneg_left hpow_le hC₂.le)
    have heq : (c₁ / C₂) * (n : ℝ)⁻¹ = c₁ / (C₂ * (n : ℝ)) := by field_simp [hC₂.ne', hnpos.ne']
    exact heq ▸ le_trans hdiv2 (le_trans hdiv hlo)
  have hshift : Summable (fun n : ℕ ↦ heatKernel μ x x (n + 1)) :=
    (summable_nat_add_iff 1).mpr (htrans x x)
  have hsumm_sc : Summable (fun n : ℕ ↦ (c₁ / C₂) * ((n + 1 : ℕ) : ℝ)⁻¹) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ hterm (n + 1) (Nat.succ_pos n)) hshift
  have h1 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
    (hsumm_sc.mul_left (c₁ / C₂)⁻¹).congr fun n ↦ by
      rw [inv_mul_cancel_left₀ (div_ne_zero hc₁.ne' hC₂.ne')]
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp h1)

/-- On a standard weighted graph satisfying $\mathrm{HK}(\alpha, \beta)$ with $\beta < \alpha$,
the reversible random walk is transient. -/
theorem isTransient_of_hkAlphaBeta {μ : V → V → ℝ} (hstd : IsStandardWeightedGraph μ)
    {α β : ℝ} (hαβ : β < α) (hhk : SatisfiesHKAlphaBeta μ α β) :
    IsTransient μ := by
  rcases hhk with ⟨⟨hβ, _, _, c₃, c₄, _, _, hc₃, _, hbound⟩, ⟨_, C₁, C₂, hC₁, _, hvol⟩⟩
  obtain ⟨x⟩ := hstd.nonempty
  have hβpos : 0 < β := by linarith
  refine (isTransient_iff_exists hstd).mp ⟨x, x, ?_⟩
  have hterm : ∀ n : ℕ, 1 ≤ n →
      heatKernel μ x x n ≤ (c₃ / C₁) * ((n : ℝ) ^ (α / β))⁻¹ := fun n hn ↦ by
    have hhi := (hbound x x n (by simp)).2
    rw [subGaussianFactor_self (by linarith) μ c₄ x n, mul_one] at hhi
    have hVlo := (volumeBall_nat_rpow_bounds hβpos hvol x hn).1
    have hdiv := div_le_div_of_nonneg_left hc₃.le (by positivity) hVlo
    have heq : c₃ / (C₁ * (n : ℝ) ^ (α / β)) = (c₃ / C₁) * ((n : ℝ) ^ (α / β))⁻¹ := by
      rw [div_mul_eq_div_div, div_eq_mul_inv]
    exact le_trans hhi (hdiv.trans_eq heq)
  have hgt1 : 1 < α / β := (one_lt_div hβpos).mpr hαβ
  have hsumm : Summable fun n : ℕ ↦ (c₃ / C₁) * (((n + 1 : ℕ) : ℝ) ^ (α / β))⁻¹ :=
    ((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hgt1)).mul_left (c₃ / C₁)
  exact (summable_nat_add_iff 1).mp <|
    Summable.of_nonneg_of_le (fun n ↦ heatKernel_nonneg hstd.isWeightedGraph x x (n + 1))
      (fun n ↦ hterm (n + 1) (Nat.succ_pos n)) hsumm

/-- Under $\mathrm{HK}(\alpha, \beta)$ on a standard weighted graph, transience is equivalent to
$\beta < \alpha$. -/
theorem isTransient_iff_beta_lt_alpha_of_hkAlphaBeta {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) {α β : ℝ} (hhk : SatisfiesHKAlphaBeta μ α β) :
    IsTransient μ ↔ β < α :=
  ⟨fun htrans ↦ alpha_gt_beta_of_transient_hkAlphaBeta hstd htrans hhk,
    fun hαβ ↦ isTransient_of_hkAlphaBeta hstd hαβ hhk⟩

private lemma greenFunction_diag_bounds_of_hkAlphaBeta {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) {α β : ℝ} (hαβ : β < α)
    (hhk : SatisfiesHKAlphaBeta μ α β) :
    ∃ D₁ D₂ : ℝ, 0 < D₁ ∧ 0 < D₂ ∧ ∀ x : V,
      D₁ ≤ greenFunction μ x x ∧ greenFunction μ x x ≤ D₂ := by
  have htrans := isTransient_of_hkAlphaBeta hstd hαβ hhk
  have hμ := hstd.isWeightedGraph
  obtain ⟨C_b, hCb, hball1⟩ := volumeBall_one_le_of_hasControlledWeights hstd
  rcases hhk with ⟨⟨hβ, c₁, c₂, c₃, c₄, hc₁, _, hc₃, _, hbound⟩, ⟨_, C₁, C₂, hC₁, hC₂, hvol⟩⟩
  have hβpos : 0 < β := by linarith
  have hq : 1 < α / β := (one_lt_div hβpos).mpr hαβ
  obtain ⟨T₂, hT₂, htail⟩ := rpow_tail_sum_upper hq
  refine ⟨c₁ / C₂, C_b / C₁ + (c₃ / C₁) * T₂, by positivity, by positivity, fun x ↦ ?_⟩
  constructor
  · have hlo1 := (hbound x x 1 (by simp)).1
    rw [subGaussianFactor_self (by linarith) μ c₂ x 1, mul_one, Nat.cast_one,
      Real.one_rpow] at hlo1
    have hV1 : volumeBall μ x 1 ≤ C₂ := by simpa using (hvol x 1 le_rfl).2
    have hdiv := div_le_div_of_nonneg_left hc₁.le (hstd.volumeBall_pos x zero_le_one) hV1
    rw [greenFunction_def]
    exact le_trans hdiv
      (le_trans hlo1 ((htrans x x).le_tsum 1 fun n _ ↦ heatKernel_nonneg hμ x x n))
  · rw [greenFunction_def, (htrans x x).tsum_eq_zero_add, heatKernel_zero_self]
    have hvw_ge : C₁ / C_b ≤ vertexWeight μ x := by
      have h1 : C₁ ≤ volumeBall μ x 1 := by simpa using (hvol x 1 le_rfl).1
      exact (div_le_iff₀' hCb).mpr (le_trans h1 (hball1 x))
    have h0_le : (vertexWeight μ x)⁻¹ ≤ C_b / C₁ := by
      have := (inv_le_inv₀ (hμ.vertexWeight_pos x) (by positivity)).mpr hvw_ge
      rwa [inv_div] at this
    obtain ⟨hsumm_p, hp_hi⟩ := htail 1 le_rfl
    rw [Nat.cast_one, Real.one_rpow, mul_one] at hp_hi
    have hterm : ∀ k : ℕ,
        heatKernel μ x x (k + 1) ≤ (c₃ / C₁) * ((k + 1 : ℕ) : ℝ) ^ (-(α / β)) := fun k ↦ by
      have hnpos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hhi := (hbound x x (k + 1) (by simp)).2
      rw [subGaussianFactor_self (by linarith) μ c₄ x (k + 1), mul_one] at hhi
      have hVlo := (volumeBall_nat_rpow_bounds hβpos hvol x (Nat.succ_pos k)).1
      calc heatKernel μ x x (k + 1)
          ≤ c₃ / volumeBall μ x (((k + 1 : ℕ) : ℝ) ^ (1 / β)) := hhi
        _ ≤ c₃ / (C₁ * ((k + 1 : ℕ) : ℝ) ^ (α / β)) :=
            div_le_div_of_nonneg_left hc₃.le (by positivity) hVlo
        _ = (c₃ / C₁) * ((k + 1 : ℕ) : ℝ) ^ (-(α / β)) := by
            rw [Real.rpow_neg hnpos.le, div_mul_eq_div_div, div_eq_mul_inv]
    have hshift : Summable (fun k : ℕ ↦ heatKernel μ x x (k + 1)) :=
      (summable_nat_add_iff 1).mpr (htrans x x)
    have hsum_tail : ∑' k : ℕ, heatKernel μ x x (k + 1) ≤ (c₃ / C₁) * T₂ := by
      calc ∑' k : ℕ, heatKernel μ x x (k + 1)
          ≤ ∑' k : ℕ, (c₃ / C₁) * ((k + 1 : ℕ) : ℝ) ^ (-(α / β)) :=
            hshift.tsum_le_tsum hterm (hsumm_p.mul_left _)
        _ = (c₃ / C₁) * ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) ^ (-(α / β)) := tsum_mul_left
        _ ≤ (c₃ / C₁) * T₂ := mul_le_mul_of_nonneg_left hp_hi (by positivity)
    exact add_le_add h0_le hsum_tail

private lemma greenFunction_offDiag_lower_of_hkAlphaBeta {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) {α β : ℝ} (hαβ : β < α)
    (hhk : SatisfiesHKAlphaBeta μ α β) :
    ∃ O₁ : ℝ, 0 < O₁ ∧ ∀ x y : V, x ≠ y →
      O₁ * (graphDist μ x y : ℝ) ^ (β - α) ≤ greenFunction μ x y := by
  have htrans := isTransient_of_hkAlphaBeta hstd hαβ hhk
  have hμ := hstd.isWeightedGraph
  rcases hhk with ⟨⟨hβ, c₁, c₂, _, _, hc₁, hc₂, _, _, hbound⟩, ⟨hα, C₁, C₂, _, hC₂, hvol⟩⟩
  have hβpos : 0 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hq : 1 < α / β := (one_lt_div hβpos).mpr hαβ
  have hq_pos : 0 < α / β := div_pos hα hβpos
  let K₀ : ℝ := (c₁ * Real.exp (-c₂)) / (C₂ * (2 : ℝ) ^ (α / β))
  have hK₀ : 0 < K₀ := by positivity
  refine ⟨K₀ * (2 : ℝ) ^ (1 - α / β), by positivity, fun x y hne ↦ ?_⟩
  have hR1 : 1 ≤ graphDist μ x y := graphDist_pos_of_ne hstd.connected hne
  have hRpos : (0 : ℝ) < (graphDist μ x y : ℝ) := by exact_mod_cast hR1
  have hR1_r : (1 : ℝ) ≤ (graphDist μ x y : ℝ) := by exact_mod_cast hR1
  let N : ℕ := Nat.ceil ((graphDist μ x y : ℝ) ^ β)
  have hRβ_ge1 : 1 ≤ (graphDist μ x y : ℝ) ^ β := Real.one_le_rpow hR1_r hβpos.le
  have hR_le_Rβ : (graphDist μ x y : ℝ) ≤ (graphDist μ x y : ℝ) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1_r (by linarith : (1 : ℝ) ≤ β)
  have hRβ_le_N : (graphDist μ x y : ℝ) ^ β ≤ (N : ℝ) := Nat.le_ceil _
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by linarith
  have hR_le_N : graphDist μ x y ≤ N := by exact_mod_cast le_trans hR_le_Rβ hRβ_le_N
  have hN_le_2Rβ : (N : ℝ) ≤ 2 * (graphDist μ x y : ℝ) ^ β := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (graphDist μ x y : ℝ) ^ β)]
  have hterm_ge : ∀ k ∈ Finset.range N,
      K₀ * (N : ℝ) ^ (-(α / β)) ≤ heatKernel μ x y (N + k) := fun k hk ↦ by
    have hk_lt : k < N := Finset.mem_range.mp hk
    have hk_lt_r : (k : ℝ) < (N : ℝ) := by exact_mod_cast hk_lt
    have hn_ge_R : graphDist μ x y ≤ N + k := by omega
    have hn_pos : 0 < N + k := by omega
    have hn_pos_r : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast hn_pos
    have hn_le_2N : ((N + k : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by push_cast; linarith
    have hlo := (hbound x y (N + k) hn_ge_R).1
    have hfac_ge : Real.exp (-c₂) ≤ subGaussianFactor μ β c₂ x y (N + k) := by
      rw [subGaussianFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne']
      apply Real.exp_le_exp.mpr
      have hquot_le1 : (graphDist μ x y : ℝ) ^ β / ((N + k : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hn_pos_r).mpr (le_trans hRβ_le_N (by exact_mod_cast Nat.le_add_right N k))
      have hrpow_le1 : ((graphDist μ x y : ℝ) ^ β / ((N + k : ℕ) : ℝ)) ^ (1 / (β - 1)) ≤ 1 :=
        Real.rpow_le_one (by positivity) hquot_le1 (by positivity)
      linarith [mul_le_mul_of_nonneg_left hrpow_le1 hc₂.le]
    have hVup : volumeBall μ x (((N + k : ℕ) : ℝ) ^ (1 / β)) ≤
        C₂ * (2 : ℝ) ^ (α / β) * (N : ℝ) ^ (α / β) := by
      have h1 := (volumeBall_nat_rpow_bounds hβpos hvol x hn_pos).2
      have h2 := Real.rpow_le_rpow hn_pos_r.le hn_le_2N hq_pos.le
      rw [Real.mul_rpow (by norm_num) hN_pos_r.le] at h2
      linarith [mul_le_mul_of_nonneg_left h2 hC₂.le]
    have hVpos : 0 < volumeBall μ x (((N + k : ℕ) : ℝ) ^ (1 / β)) :=
      hstd.volumeBall_pos x (by positivity)
    have hdiv_ge := div_le_div_of_nonneg_left hc₁.le hVpos hVup
    calc K₀ * (N : ℝ) ^ (-(α / β))
        = (c₁ / (C₂ * (2 : ℝ) ^ (α / β) * (N : ℝ) ^ (α / β))) * Real.exp (-c₂) := by
            dsimp only [K₀]; rw [Real.rpow_neg hN_pos_r.le]
            field_simp [hC₂.ne', (Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) (α / β)).ne',
              (Real.rpow_pos_of_pos hN_pos_r (α / β)).ne']
      _ ≤ (c₁ / volumeBall μ x (((N + k : ℕ) : ℝ) ^ (1 / β))) *
            subGaussianFactor μ β c₂ x y (N + k) :=
          mul_le_mul hdiv_ge hfac_ge (Real.exp_pos _).le (div_nonneg hc₁.le hVpos.le)
      _ ≤ heatKernel μ x y (N + k) := hlo
  have hinj_add : Set.InjOn (fun k : ℕ ↦ N + k) (Finset.range N : Set ℕ) :=
    fun _ _ _ _ h ↦ Nat.add_left_cancel h
  have hwindow_le : ∑ k ∈ Finset.range N, heatKernel μ x y (N + k) ≤ greenFunction μ x y := by
    rw [greenFunction_def, ← Finset.sum_image hinj_add]
    exact (htrans x y).sum_le_tsum _ fun n _ ↦ heatKernel_nonneg hμ x y n
  have hN_sum : K₀ * (N : ℝ) ^ (1 - α / β) ≤
      ∑ k ∈ Finset.range N, heatKernel μ x y (N + k) := by
    have h := Finset.sum_le_sum hterm_ge
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h
    have halg : (N : ℝ) * (K₀ * (N : ℝ) ^ (-(α / β))) = K₀ * (N : ℝ) ^ (1 - α / β) := by
      rw [show (1 - α / β : ℝ) = 1 + -(α / β) by ring, Real.rpow_add hN_pos_r, Real.rpow_one]
      ring
    linarith
  have hN_rpow_ge :
      (2 : ℝ) ^ (1 - α / β) * (graphDist μ x y : ℝ) ^ (β - α) ≤ (N : ℝ) ^ (1 - α / β) := by
    have h1 := Real.rpow_le_rpow_of_nonpos hN_pos_r hN_le_2Rβ (by linarith : 1 - α / β ≤ 0)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hRpos.le,
      show β * (1 - α / β) = β - α by rw [mul_sub, mul_one, mul_div_cancel₀ _ hβpos.ne']] at h1
    exact h1
  calc K₀ * (2 : ℝ) ^ (1 - α / β) * (graphDist μ x y : ℝ) ^ (β - α)
      = K₀ * ((2 : ℝ) ^ (1 - α / β) * (graphDist μ x y : ℝ) ^ (β - α)) := by ring
    _ ≤ K₀ * (N : ℝ) ^ (1 - α / β) := mul_le_mul_of_nonneg_left hN_rpow_ge hK₀.le
    _ ≤ ∑ k ∈ Finset.range N, heatKernel μ x y (N + k) := hN_sum
    _ ≤ greenFunction μ x y := hwindow_le

private lemma greenFunction_offDiag_upper_of_hkAlphaBeta {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) {α β : ℝ} (hαβ : β < α)
    (hhk : SatisfiesHKAlphaBeta μ α β) :
    ∃ O₂ : ℝ, 0 < O₂ ∧ ∀ x y : V, x ≠ y →
      greenFunction μ x y ≤ O₂ * (graphDist μ x y : ℝ) ^ (β - α) := by
  have htrans := isTransient_of_hkAlphaBeta hstd hαβ hhk
  have hμ := hstd.isWeightedGraph
  rcases hhk with ⟨⟨hβ, _, _, c₃, c₄, _, _, hc₃, hc₄, hbound⟩, ⟨_, C₁, C₂, hC₁, _, hvol⟩⟩
  have hβpos : 0 < β := by linarith
  have hβ1 : 0 < β - 1 := by linarith
  have hq : 1 < α / β := (one_lt_div hβpos).mpr hαβ
  obtain ⟨T₂, hT₂, htail⟩ := rpow_tail_sum_upper hq
  obtain ⟨M_exp, hMexp, hexp_dom⟩ :=
    exp_neg_mul_rpow_le c₄ ((α / β + 1) * (β - 1)) hc₄ (by positivity)
  let O₂ : ℝ := (c₃ / C₁) * (4 * M_exp + T₂)
  refine ⟨O₂, by positivity, fun x y hne ↦ ?_⟩
  have hR1 : 1 ≤ graphDist μ x y := graphDist_pos_of_ne hstd.connected hne
  have hRpos : (0 : ℝ) < (graphDist μ x y : ℝ) := by exact_mod_cast hR1
  have hR1_r : (1 : ℝ) ≤ (graphDist μ x y : ℝ) := by exact_mod_cast hR1
  let N : ℕ := Nat.ceil ((graphDist μ x y : ℝ) ^ β)
  have hRβ_ge1 : 1 ≤ (graphDist μ x y : ℝ) ^ β := Real.one_le_rpow hR1_r hβpos.le
  have hR_le_Rβ : (graphDist μ x y : ℝ) ≤ (graphDist μ x y : ℝ) ^ β := by
    simpa using Real.rpow_le_rpow_of_exponent_le hR1_r (by linarith : (1 : ℝ) ≤ β)
  have hRβ_le_N : (graphDist μ x y : ℝ) ^ β ≤ (N : ℝ) := Nat.le_ceil _
  have hN1 : 1 ≤ N := by exact_mod_cast (le_trans hRβ_ge1 hRβ_le_N : (1 : ℝ) ≤ (N : ℝ))
  have hN_pos_r : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hR_le_N : graphDist μ x y ≤ N := by exact_mod_cast le_trans hR_le_Rβ hRβ_le_N
  have hN_le_2Rβ : (N : ℝ) ≤ 2 * (graphDist μ x y : ℝ) ^ β := by
    linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ (graphDist μ x y : ℝ) ^ β)]
  rw [greenFunction_def, ← (htrans x y).sum_add_tsum_nat_add N]
  have hhead_term : ∀ n ∈ Finset.range N,
      heatKernel μ x y n ≤
        (c₃ / C₁) * M_exp * ((N : ℝ) / (graphDist μ x y : ℝ) ^ (α + β)) := fun n hn ↦ by
    have hn_lt_N : n < N := Finset.mem_range.mp hn
    by_cases hlt : n < graphDist μ x y
    · rw [heatKernel_eq_zero_of_lt_graphDist hμ hstd.connected x y hlt]; positivity
    · push Not at hlt
      have hn_pos : 0 < n := lt_of_lt_of_le hR1 hlt
      have hn_pos_r : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
      have hhi := (hbound x y n hlt).2
      have hVlo := (volumeBall_nat_rpow_bounds hβpos hvol x hn_pos).1
      have hdiv : c₃ / volumeBall μ x ((n : ℝ) ^ (1 / β)) ≤ (c₃ / C₁) * (n : ℝ) ^ (-(α / β)) := by
        calc c₃ / volumeBall μ x ((n : ℝ) ^ (1 / β))
            ≤ c₃ / (C₁ * (n : ℝ) ^ (α / β)) :=
              div_le_div_of_nonneg_left hc₃.le (by positivity) hVlo
          _ = (c₃ / C₁) * (n : ℝ) ^ (-(α / β)) := by
              rw [Real.rpow_neg hn_pos_r.le, div_mul_eq_div_div, div_eq_mul_inv]
      let s : ℝ := (graphDist μ x y : ℝ) ^ β / (n : ℝ)
      have hs_pos : 0 < s := by dsimp only [s]; positivity
      let u : ℝ := s ^ (1 / (β - 1))
      have hu_pos : 0 < u := Real.rpow_pos_of_pos hs_pos _
      have hfac_le : subGaussianFactor μ β c₄ x y n ≤
          M_exp * ((n : ℝ) ^ (α / β + 1) / (graphDist μ x y : ℝ) ^ (α + β)) := by
        rw [subGaussianFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne']
        change Real.exp (-c₄ * u) ≤ _
        refine le_trans (hexp_dom u hu_pos) ?_
        have hu_rpow : u ^ (-((α / β + 1) * (β - 1))) = s ^ (-(α / β + 1)) := by
          dsimp only [u]; rw [← Real.rpow_mul hs_pos.le]; congr 1; field_simp [hβ1.ne']
        have hs_rpow : s ^ (-(α / β + 1)) =
            (n : ℝ) ^ (α / β + 1) / (graphDist μ x y : ℝ) ^ (α + β) := by
          have hinv : s⁻¹ = (n : ℝ) / (graphDist μ x y : ℝ) ^ β := inv_div _ _
          rw [Real.rpow_neg hs_pos.le, ← Real.inv_rpow hs_pos.le, hinv,
            Real.div_rpow hn_pos_r.le (by positivity), ← Real.rpow_mul hRpos.le,
            show β * (α / β + 1) = α + β by rw [mul_add, mul_div_cancel₀ _ hβpos.ne', mul_one]]
        rw [hu_rpow, hs_rpow]
      have hn_le_N : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn_lt_N.le
      calc heatKernel μ x y n
          ≤ ((c₃ / C₁) * (n : ℝ) ^ (-(α / β))) *
              (M_exp * ((n : ℝ) ^ (α / β + 1) / (graphDist μ x y : ℝ) ^ (α + β))) :=
            le_trans hhi (mul_le_mul hdiv hfac_le
              (subGaussianFactor_pos μ β c₄ x y n).le (by positivity))
        _ = (c₃ / C₁) * M_exp *
              (((n : ℝ) ^ (-(α / β)) * (n : ℝ) ^ (α / β + 1)) /
                (graphDist μ x y : ℝ) ^ (α + β)) := by ring
        _ = (c₃ / C₁) * M_exp * ((n : ℝ) / (graphDist μ x y : ℝ) ^ (α + β)) := by
            rw [← Real.rpow_add hn_pos_r, show -(α / β) + (α / β + 1) = 1 by ring, Real.rpow_one]
        _ ≤ (c₃ / C₁) * M_exp * ((N : ℝ) / (graphDist μ x y : ℝ) ^ (α + β)) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right hn_le_N (by positivity)) (by positivity)
  have hhead_le : ∑ n ∈ Finset.range N, heatKernel μ x y n ≤
      (c₃ / C₁) * (4 * M_exp) * (graphDist μ x y : ℝ) ^ (β - α) := by
    have hsum := Finset.sum_le_sum hhead_term
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    have hN2 : (N : ℝ) ^ 2 ≤ 4 * (graphDist μ x y : ℝ) ^ (2 * β) := by
      have h1 := pow_le_pow_left₀ hN_pos_r.le hN_le_2Rβ 2
      have h2 : (2 * (graphDist μ x y : ℝ) ^ β) ^ 2 =
          4 * ((graphDist μ x y : ℝ) ^ β) ^ (2 : ℝ) := by rw [Real.rpow_two]; ring
      rwa [h2, ← Real.rpow_mul hRpos.le, mul_comm β 2] at h1
    calc ∑ n ∈ Finset.range N, heatKernel μ x y n
        ≤ (c₃ / C₁) * M_exp * ((N : ℝ) ^ 2 / (graphDist μ x y : ℝ) ^ (α + β)) :=
          le_trans hsum (by ring_nf; rfl)
      _ ≤ (c₃ / C₁) * M_exp *
            ((4 * (graphDist μ x y : ℝ) ^ (2 * β)) / (graphDist μ x y : ℝ) ^ (α + β)) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right hN2 (by positivity)) (by positivity)
      _ = (c₃ / C₁) * (4 * M_exp) * (graphDist μ x y : ℝ) ^ (β - α) := by
          rw [mul_div_assoc, ← Real.rpow_sub hRpos, show 2 * β - (α + β) = β - α by ring]; ring
  obtain ⟨hsumm_p, hp_hi⟩ := htail N hN1
  have htail_term : ∀ k : ℕ,
      heatKernel μ x y (k + N) ≤ (c₃ / C₁) * ((k + N : ℕ) : ℝ) ^ (-(α / β)) := fun k ↦ by
    have hn_ge_R : graphDist μ x y ≤ k + N := by omega
    have hn_pos : 0 < k + N := by omega
    have hn_pos_r : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast hn_pos
    have hhi := (hbound x y (k + N) hn_ge_R).2
    have hfac_le1 : subGaussianFactor μ β c₄ x y (k + N) ≤ 1 := by
      rw [subGaussianFactor_def, ite_eq_right_iff.mpr fun h ↦ absurd h hn_pos.ne']
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have hVlo := (volumeBall_nat_rpow_bounds hβpos hvol x hn_pos).1
    have hVpos : 0 < volumeBall μ x (((k + N : ℕ) : ℝ) ^ (1 / β)) :=
      hstd.volumeBall_pos x (by positivity)
    calc heatKernel μ x y (k + N)
        ≤ c₃ / volumeBall μ x (((k + N : ℕ) : ℝ) ^ (1 / β)) :=
          le_trans hhi (mul_le_of_le_one_right (div_nonneg hc₃.le hVpos.le) hfac_le1)
      _ ≤ c₃ / (C₁ * ((k + N : ℕ) : ℝ) ^ (α / β)) :=
          div_le_div_of_nonneg_left hc₃.le (by positivity) hVlo
      _ = (c₃ / C₁) * ((k + N : ℕ) : ℝ) ^ (-(α / β)) := by
          rw [Real.rpow_neg hn_pos_r.le, div_mul_eq_div_div, div_eq_mul_inv]
  have hN_rpow_le : (N : ℝ) ^ (1 - α / β) ≤ (graphDist μ x y : ℝ) ^ (β - α) := by
    have h1 := Real.rpow_le_rpow_of_nonpos (by positivity) hRβ_le_N (by linarith : 1 - α / β ≤ 0)
    rwa [← Real.rpow_mul hRpos.le,
      show β * (1 - α / β) = β - α by rw [mul_sub, mul_one, mul_div_cancel₀ _ hβpos.ne']] at h1
  have hshift : Summable (fun k : ℕ ↦ heatKernel μ x y (k + N)) :=
    (summable_nat_add_iff N).mpr (htrans x y)
  have htail_le : ∑' k : ℕ, heatKernel μ x y (k + N) ≤
      (c₃ / C₁) * T₂ * (graphDist μ x y : ℝ) ^ (β - α) := by
    calc ∑' k : ℕ, heatKernel μ x y (k + N)
        ≤ ∑' k : ℕ, (c₃ / C₁) * ((k + N : ℕ) : ℝ) ^ (-(α / β)) :=
          hshift.tsum_le_tsum htail_term (hsumm_p.mul_left _)
      _ = (c₃ / C₁) * ∑' k : ℕ, ((k + N : ℕ) : ℝ) ^ (-(α / β)) := tsum_mul_left
      _ ≤ (c₃ / C₁) * (T₂ * (N : ℝ) ^ (1 - α / β)) :=
          mul_le_mul_of_nonneg_left hp_hi (by positivity)
      _ ≤ (c₃ / C₁) * T₂ * (graphDist μ x y : ℝ) ^ (β - α) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hN_rpow_le hT₂.le) (by positivity)
  calc (∑ n ∈ Finset.range N, heatKernel μ x y n) + ∑' k : ℕ, heatKernel μ x y (k + N)
      ≤ (c₃ / C₁) * (4 * M_exp) * (graphDist μ x y : ℝ) ^ (β - α) +
          (c₃ / C₁) * T₂ * (graphDist μ x y : ℝ) ^ (β - α) := add_le_add hhead_le htail_le
    _ = O₂ * (graphDist μ x y : ℝ) ^ (β - α) := by dsimp only [O₂]; ring

/-- Uniform on-diagonal and power-law off-diagonal Green function bounds
$G_\mu(x, y) \asymp d_\mu(x, y)^{\beta - \alpha}$ under $\mathrm{HK}(\alpha, \beta)$ with
$\beta < \alpha$ on a standard weighted graph. -/
theorem greenFunction_bounds_of_hkAlphaBeta {μ : V → V → ℝ}
    (hstd : IsStandardWeightedGraph μ) {α β : ℝ} (hαβ : β < α)
    (hhk : SatisfiesHKAlphaBeta μ α β) :
    ∃ A₁ A₂ : ℝ, 0 < A₁ ∧ A₁ ≤ A₂ ∧
      (∀ x : V, A₁ ≤ greenFunction μ x x ∧ greenFunction μ x x ≤ A₂) ∧
      (∀ x y : V, x ≠ y →
        A₁ * (graphDist μ x y : ℝ) ^ (β - α) ≤ greenFunction μ x y ∧
        greenFunction μ x y ≤ A₂ * (graphDist μ x y : ℝ) ^ (β - α)) := by
  obtain ⟨D₁, D₂, hD₁, _, hdiag⟩ := greenFunction_diag_bounds_of_hkAlphaBeta hstd hαβ hhk
  obtain ⟨O₁, hO₁, hoff_lo⟩ := greenFunction_offDiag_lower_of_hkAlphaBeta hstd hαβ hhk
  obtain ⟨O₂, _, hoff_hi⟩ := greenFunction_offDiag_upper_of_hkAlphaBeta hstd hαβ hhk
  let A₁ : ℝ := min D₁ O₁
  let A₂ : ℝ := max (max D₂ O₂) A₁
  refine ⟨A₁, A₂, lt_min hD₁ hO₁, le_max_right _ _, fun x ↦ ?_, fun x y hne ↦ ?_⟩
  · exact ⟨le_trans (min_le_left _ _) (hdiag x).1,
      le_trans (hdiag x).2 (le_trans (le_max_left _ _) (le_max_left _ _))⟩
  · have hpow_nn : 0 ≤ (graphDist μ x y : ℝ) ^ (β - α) :=
      Real.rpow_nonneg (Nat.cast_nonneg _) _
    exact ⟨le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hpow_nn) (hoff_lo x y hne),
      le_trans (hoff_hi x y hne)
        (mul_le_mul_of_nonneg_right
          (le_trans (le_max_right _ _) (le_max_left _ _)) hpow_nn)⟩

end GreenTransience

end PaperLib.ProbabilityTheory.WeightedGraphWalk
