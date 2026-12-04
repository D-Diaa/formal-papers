module

public import PaperLib.NumericalAnalysis.Approximation.ChebyshevQuadrature.Basic
public import PaperLib.NumericalAnalysis.Quadrature.CompositeMidpoint

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Convergence of Gauss–Chebyshev Interval Quadrature

This module develops the Gauss–Chebyshev quadrature rule for unweighted Riemann integrals
$\int_a^b g(x)\,\mathrm{d}x$ on a compact interval $[a, b]$ ($a \le b$), obtained by pulling the
integral back along the trigonometric substitution $x = G(\cos \theta)$ where
$G(t) = a + \frac{b - a}{2}(t + 1)$ is `Polynomial.Chebyshev.affineMap` and applying the
$M$-panel composite midpoint rule on $[0, \pi]$.

## Main declarations

* `Quadrature.gaussChebyshevIntervalSum`, `Quadrature.gaussChebyshevIntervalSum_def`,
  `Quadrature.gaussChebyshevIntervalSum_eq_sum_Icc`: the $M$-node Gauss–Chebyshev quadrature sum
  on $[a, b]$ in both `Fin M` and $1$-indexed `Finset.Icc 1 M` forms.
* `Quadrature.gaussChebyshevIntervalRemainder`,
  `Quadrature.integral_eq_gaussChebyshevIntervalSum_add_remainder`: the quadrature remainder and
  exact integral decomposition.
* `Quadrature.gaussChebyshevIntervalSum_mono_on`, `Quadrature.gaussChebyshevIntervalSum_congr`,
  `Quadrature.gaussChebyshevIntervalSum_add`, `Quadrature.gaussChebyshevIntervalSum_smul`:
  order, congruence, and linearity properties.
* `Quadrature.gaussChebyshevIntervalSum_eq_compositeMidpointSum`,
  `Quadrature.intervalIntegral_eq_trig_sub`: reduction of the quadrature sum to
  `PaperLib.Quadrature.compositeMidpointSum` on $[0, \pi]$ and the matching trigonometric change of
  variables for $\int_a^b g(x)\,\mathrm{d}x$.
* `Quadrature.tendsto_compositeMidpointSum_of_continuousOn`: convergence of the composite midpoint
  rule for every continuous function on $[a, b]$.
* `Quadrature.tendsto_gaussChebyshevIntervalSum`,
  `Quadrature.tendsto_gaussChebyshevIntervalRemainder`: convergence of the Gauss–Chebyshev
  quadrature sum to $\int_a^b g(x)\,\mathrm{d}x$ and vanishing of the remainder as $M \to \infty$.
-/

public section

open Filter MeasureTheory Set Topology
open scoped BigOperators Real

namespace Quadrature

open PaperLib.Quadrature (compositeMidpointSum compositeMidpointSum_def)

/-! ### Definitions and basic algebraic properties -/

/-- The $M$-point Gauss–Chebyshev quadrature sum for $\int_a^b g(x)\,\mathrm{d}x$ using the
first-kind Chebyshev zero nodes `Polynomial.Chebyshev.gaussChebyshevNode M l` transported to
$[a, b]$ via `Polynomial.Chebyshev.affineMap a b`, vanishing at $M = 0$. -/
noncomputable def gaussChebyshevIntervalSum (M : ℕ) (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  ((b - a) / 2) * ∑ l : Fin M,
    (Real.pi / (M : ℝ)) *
      Real.sqrt (1 - Polynomial.Chebyshev.gaussChebyshevNode M l ^ 2) *
      g (Polynomial.Chebyshev.affineMap a b (Polynomial.Chebyshev.gaussChebyshevNode M l))

/-- Definitional formula for `Quadrature.gaussChebyshevIntervalSum`. -/
theorem gaussChebyshevIntervalSum_def (M : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    gaussChebyshevIntervalSum M a b g =
      ((b - a) / 2) * ∑ l : Fin M,
        (Real.pi / (M : ℝ)) *
          Real.sqrt (1 - Polynomial.Chebyshev.gaussChebyshevNode M l ^ 2) *
          g (Polynomial.Chebyshev.affineMap a b
            (Polynomial.Chebyshev.gaussChebyshevNode M l)) := by
  rfl

/-- The $0$-point Gauss–Chebyshev interval quadrature sum vanishes. -/
@[simp]
theorem gaussChebyshevIntervalSum_zero (a b : ℝ) (g : ℝ → ℝ) :
    gaussChebyshevIntervalSum 0 a b g = 0 := by
  simp [gaussChebyshevIntervalSum_def]

/-- The Gauss–Chebyshev interval quadrature sum vanishes on a degenerate interval $[a, a]$. -/
@[simp]
theorem gaussChebyshevIntervalSum_self (M : ℕ) (a : ℝ) (g : ℝ → ℝ) :
    gaussChebyshevIntervalSum M a a g = 0 := by
  simp [gaussChebyshevIntervalSum_def]

/-- Equivalence between `gaussChebyshevIntervalSum` and its $1$-indexed `Finset.Icc 1 M` form. -/
theorem gaussChebyshevIntervalSum_eq_sum_Icc (M : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    gaussChebyshevIntervalSum M a b g =
      ((b - a) / 2) * ∑ m ∈ Finset.Icc 1 M,
        (Real.pi / (M : ℝ)) *
          Real.sqrt (1 - Real.cos ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) ^ 2) *
          g ((b - a) / 2 * Real.cos ((2 * (m : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi) +
            (b + a) / 2) := by
  rw [gaussChebyshevIntervalSum_def]
  congr 1
  refine Finset.sum_bij (fun (l : Fin M) _ ↦ (l : ℕ) + 1) ?_ ?_ ?_ ?_
  · intro l _
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, l.isLt⟩
  · intro l₁ _ l₂ _ h
    exact Fin.ext (Nat.succ.inj h)
  · intro m hm
    rcases Finset.mem_Icc.mp hm with ⟨hm1, hmM⟩
    refine ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, ?_⟩
    exact Nat.sub_add_cancel hm1
  · intro l _
    have hθ :
        ((2 * ((l : ℕ) : ℝ) + 1) * Real.pi) / (2 * (M : ℝ)) =
          (2 * (((l : ℕ) + 1 : ℕ) : ℝ) - 1) / (2 * (M : ℝ)) * Real.pi := by
      push_cast
      ring
    have haff : ∀ t : ℝ,
        Polynomial.Chebyshev.affineMap a b t = (b - a) / 2 * t + (b + a) / 2 := fun t ↦ by
      rw [Polynomial.Chebyshev.affineMap_def]
      ring
    rw [Polynomial.Chebyshev.gaussChebyshevNode_def, hθ, haff]

/-- The remainder between $\int_a^b g(x)\,\mathrm{d}x$ and its $M$-point Gauss–Chebyshev
quadrature sum. -/
noncomputable def gaussChebyshevIntervalRemainder (M : ℕ) (a b : ℝ) (g : ℝ → ℝ) : ℝ :=
  (∫ x in a..b, g x) - gaussChebyshevIntervalSum M a b g

/-- Definitional formula for `Quadrature.gaussChebyshevIntervalRemainder`. -/
theorem gaussChebyshevIntervalRemainder_def (M : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    gaussChebyshevIntervalRemainder M a b g =
      (∫ x in a..b, g x) - gaussChebyshevIntervalSum M a b g := by
  rfl

/-- Exact decomposition of $\int_a^b g(x)\,\mathrm{d}x$ into the Gauss–Chebyshev quadrature sum
plus its remainder. -/
theorem integral_eq_gaussChebyshevIntervalSum_add_remainder (M : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    (∫ x in a..b, g x) =
      gaussChebyshevIntervalSum M a b g + gaussChebyshevIntervalRemainder M a b g := by
  rw [gaussChebyshevIntervalRemainder_def]
  ring

/-- Monotonicity of `gaussChebyshevIntervalSum` with respect to pointwise inequalities on
$[a, b]$. -/
theorem gaussChebyshevIntervalSum_mono_on {M : ℕ} {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, g₁ x ≤ g₂ x) :
    gaussChebyshevIntervalSum M a b g₁ ≤ gaussChebyshevIntervalSum M a b g₂ := by
  rw [gaussChebyshevIntervalSum_def, gaussChebyshevIntervalSum_def]
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine Finset.sum_le_sum fun l _ ↦ ?_
  have hw :
      0 ≤ (Real.pi / (M : ℝ)) *
        Real.sqrt (1 - Polynomial.Chebyshev.gaussChebyshevNode M l ^ 2) :=
    mul_nonneg (div_nonneg Real.pi_pos.le (Nat.cast_nonneg M)) (Real.sqrt_nonneg _)
  have hx :
      Polynomial.Chebyshev.affineMap a b (Polynomial.Chebyshev.gaussChebyshevNode M l) ∈
        Set.Icc a b :=
    Polynomial.Chebyshev.affineMap_mem_Icc hab
      (Polynomial.Chebyshev.gaussChebyshevNode_mem_Icc M l)
  exact mul_le_mul_of_nonneg_left (h _ hx) hw

/-- `gaussChebyshevIntervalSum` depends only on the values of the integrand on $[a, b]$. -/
theorem gaussChebyshevIntervalSum_congr {M : ℕ} {a b : ℝ} (hab : a ≤ b) {g₁ g₂ : ℝ → ℝ}
    (h : ∀ x ∈ Set.Icc a b, g₁ x = g₂ x) :
    gaussChebyshevIntervalSum M a b g₁ = gaussChebyshevIntervalSum M a b g₂ := by
  rw [gaussChebyshevIntervalSum_def, gaussChebyshevIntervalSum_def]
  congr 1
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  have hx :
      Polynomial.Chebyshev.affineMap a b (Polynomial.Chebyshev.gaussChebyshevNode M l) ∈
        Set.Icc a b :=
    Polynomial.Chebyshev.affineMap_mem_Icc hab
      (Polynomial.Chebyshev.gaussChebyshevNode_mem_Icc M l)
  rw [h _ hx]

/-- Additivity of `gaussChebyshevIntervalSum` in the integrand. -/
theorem gaussChebyshevIntervalSum_add (M : ℕ) (a b : ℝ) (g₁ g₂ : ℝ → ℝ) :
    gaussChebyshevIntervalSum M a b (fun x ↦ g₁ x + g₂ x) =
      gaussChebyshevIntervalSum M a b g₁ + gaussChebyshevIntervalSum M a b g₂ := by
  rw [gaussChebyshevIntervalSum_def, gaussChebyshevIntervalSum_def,
    gaussChebyshevIntervalSum_def]
  simp_rw [mul_add, Finset.sum_add_distrib]
  ring

/-- Homogeneity of `gaussChebyshevIntervalSum` with respect to real scalar multiplication. -/
theorem gaussChebyshevIntervalSum_smul (M : ℕ) (a b c : ℝ) (g : ℝ → ℝ) :
    gaussChebyshevIntervalSum M a b (fun x ↦ c * g x) =
      c * gaussChebyshevIntervalSum M a b g := by
  rw [gaussChebyshevIntervalSum_def, gaussChebyshevIntervalSum_def]
  have hsum :
      ∑ l : Fin M,
        (Real.pi / (M : ℝ)) *
          Real.sqrt (1 - Polynomial.Chebyshev.gaussChebyshevNode M l ^ 2) *
          (c * g (Polynomial.Chebyshev.affineMap a b
            (Polynomial.Chebyshev.gaussChebyshevNode M l))) =
      c * ∑ l : Fin M,
        (Real.pi / (M : ℝ)) *
          Real.sqrt (1 - Polynomial.Chebyshev.gaussChebyshevNode M l ^ 2) *
          g (Polynomial.Chebyshev.affineMap a b
            (Polynomial.Chebyshev.gaussChebyshevNode M l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [hsum]
  ring

/-! ### Reduction to composite midpoint quadrature and trigonometric substitution -/

/-- The $M$-point Gauss–Chebyshev quadrature sum on $[a, b]$ equals $(b - a)/2$ times the
$M$-panel composite midpoint sum of $\theta \mapsto \sin \theta \cdot g(G(\cos \theta))$ on
$[0, \pi]$. -/
theorem gaussChebyshevIntervalSum_eq_compositeMidpointSum (M : ℕ) (a b : ℝ) (g : ℝ → ℝ) :
    gaussChebyshevIntervalSum M a b g =
      ((b - a) / 2) *
        compositeMidpointSum
          (fun θ ↦ Real.sin θ * g (Polynomial.Chebyshev.affineMap a b (Real.cos θ)))
          0 Real.pi M := by
  rw [gaussChebyshevIntervalSum_def, compositeMidpointSum_def]
  congr 1
  simp_rw [Polynomial.Chebyshev.gaussChebyshevNode_def]
  rw [sub_zero, Finset.mul_sum, Fin.sum_univ_eq_sum_range
    (fun j ↦ (Real.pi / (M : ℝ)) *
      Real.sqrt (1 - Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (M : ℝ))) ^ 2) *
      g (Polynomial.Chebyshev.affineMap a b
        (Real.cos (((2 * (j : ℝ) + 1) * Real.pi) / (2 * (M : ℝ))))))]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjM : j < M := Finset.mem_range.mp hj
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set θ : ℝ := ((2 * (j : ℝ) + 1) * Real.pi) / (2 * (M : ℝ))
  have hθ_eq : 0 + ((j : ℝ) + 1 / 2) * (Real.pi / (M : ℝ)) = θ := by
    dsimp [θ]
    ring
  have hθ_nonneg : 0 ≤ θ := by
    dsimp [θ]
    positivity
  have hθ_le : θ ≤ Real.pi := by
    dsimp [θ]
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (M : ℝ))]
    have hjle : 2 * (j : ℝ) + 1 ≤ 2 * (M : ℝ) := by
      have : (j : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hjM
      linarith
    nlinarith [Real.pi_pos]
  have hsin_nonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_mem_Icc ⟨hθ_nonneg, hθ_le⟩
  have hsqrt : Real.sqrt (1 - Real.cos θ ^ 2) = Real.sin θ := by
    have hsq : 1 - Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq θ]
    rw [hsq, Real.sqrt_sq hsin_nonneg]
  rw [hθ_eq, hsqrt]
  ring

/-- Trigonometric substitution $x = G(\cos \theta)$ for the interval integral of a continuous
function on $[a, b]$. -/
theorem intervalIntegral_eq_trig_sub {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    (∫ x in a..b, g x) =
      ((b - a) / 2) *
        ∫ θ in (0 : ℝ)..Real.pi,
          Real.sin θ * g (Polynomial.Chebyshev.affineMap a b (Real.cos θ)) := by
  let u : ℝ → ℝ := fun θ ↦ Polynomial.Chebyshev.affineMap a b (Real.cos θ)
  let u' : ℝ → ℝ := fun θ ↦ -((b - a) / 2) * Real.sin θ
  have hu_cont : ContinuousOn u (Set.uIcc (0 : ℝ) Real.pi) :=
    ((Polynomial.Chebyshev.continuous_affineMap a b).comp Real.continuous_cos).continuousOn
  have hu_deriv :
      ∀ θ ∈ Set.Ioo (min (0 : ℝ) Real.pi) (max (0 : ℝ) Real.pi),
        HasDerivWithinAt u (u' θ) (Set.Ioi θ) θ := fun θ _ ↦ by
    have hd := (Polynomial.Chebyshev.hasDerivAt_affineMap a b (Real.cos θ)).comp θ
      (Real.hasDerivAt_cos θ)
    exact (hd.congr_deriv (by dsimp [u']; ring)).hasDerivWithinAt
  have hu'_cont : ContinuousOn u' (Set.uIcc (0 : ℝ) Real.pi) :=
    (continuous_const.mul Real.continuous_sin).continuousOn
  have hg_cont : ContinuousOn g (u '' Set.uIcc (0 : ℝ) Real.pi) := by
    refine hg.mono ?_
    rintro _ ⟨θ, hθ, rfl⟩
    rw [Set.uIcc_of_le Real.pi_pos.le] at hθ
    exact Polynomial.Chebyshev.mapsTo_affineMap_cos hab hθ
  have hsub := intervalIntegral.integral_comp_mul_deriv'' hu_cont hu_deriv hu'_cont hg_cont
  have hu0 : u 0 = b := by
    simp [u]
  have hupi : u Real.pi = a := by
    simp [u]
  rw [hu0, hupi, intervalIntegral.integral_symm a b] at hsub
  have hlhs :
      (∫ θ in (0 : ℝ)..Real.pi, (g ∘ u) θ * u' θ) =
        -((b - a) / 2) * ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ * g (u θ) := by
    have hfun :
        (fun θ ↦ (g ∘ u) θ * u' θ) =
          fun θ ↦ -((b - a) / 2) * (Real.sin θ * g (u θ)) := by
      ext θ
      dsimp [u']
      ring
    rw [hfun, intervalIntegral.integral_const_mul]
  rw [hlhs] at hsub
  linarith

/-! ### Convergence of composite midpoint and Gauss–Chebyshev quadrature -/

/-- General convergence of the composite midpoint rule for any continuous function on $[a, b]$. -/
theorem tendsto_compositeMidpointSum_of_continuousOn {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    Filter.Tendsto (compositeMidpointSum f a b) Filter.atTop (nhds (∫ x in a..b, f x)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hden_pos : 0 < b - a + 1 := by linarith
  set η : ℝ := ε / (b - a + 1)
  have hη_pos : 0 < η := div_pos hε hden_pos
  have huc : UniformContinuousOn f (Set.Icc a b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hf
  rcases Metric.uniformContinuousOn_iff.mp huc η hη_pos with ⟨δ, hδ_pos, hδ⟩
  rcases exists_nat_gt ((b - a) / δ) with ⟨N₀, hN₀⟩
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  set h : ℝ := (b - a) / (N : ℝ)
  have hh_nonneg : 0 ≤ h := div_nonneg (sub_nonneg.mpr hab) hNpos.le
  have hh_lt : h < δ := by
    have hNgt : (b - a) / δ < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    rw [div_lt_iff₀ hNpos]
    have := (div_lt_iff₀ hδ_pos).mp hNgt
    linarith
  let x : ℕ → ℝ := fun j ↦ a + (j : ℝ) * h
  let m : ℕ → ℝ := fun j ↦ a + ((j : ℝ) + 1 / 2) * h
  have hx_sub : ∀ j < N, Set.Icc (x j) (x (j + 1)) ⊆ Set.Icc a b := by
    intro j hj t ht
    have hj_le : (j : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hj
    have hleft : a ≤ x j := by
      dsimp [x]
      nlinarith [Nat.cast_nonneg (α := ℝ) j]
    have hright : x (j + 1) ≤ b := by
      dsimp [x, h]
      have : ((j + 1 : ℕ) : ℝ) * ((b - a) / (N : ℝ)) ≤ b - a := by
        rw [mul_div_assoc', div_le_iff₀ hNpos]
        push_cast
        nlinarith [sub_nonneg.mpr hab]
      linarith
    exact ⟨le_trans hleft ht.1, le_trans ht.2 hright⟩
  have hm_mem : ∀ j < N, m j ∈ Set.Icc (x j) (x (j + 1)) := by
    intro j _
    constructor
    · dsimp [x, m]; nlinarith
    · dsimp [x, m]; push_cast; nlinarith
  have hint_sub : ∀ j < N, IntervalIntegrable f volume (x j) (x (j + 1)) := by
    intro j hj
    have hle : x j ≤ x (j + 1) := by dsimp [x]; push_cast; nlinarith
    exact (hf.mono (by rw [Set.uIcc_of_le hle]; exact hx_sub j hj)).intervalIntegrable
  have hsplit : (∫ t in a..b, f t) = ∑ j ∈ Finset.range N, ∫ t in x j..x (j + 1), f t := by
    have h0 : x 0 = a := by simp [x]
    have hNend : x N = b := by
      dsimp [x, h]
      field_simp [hNpos.ne']
      ring
    rw [← h0, ← hNend]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun j hj ↦ hint_sub j hj)).symm
  have hmid_eq : compositeMidpointSum f a b N = ∑ j ∈ Finset.range N, h * f (m j) := by
    rw [compositeMidpointSum_def, Finset.mul_sum]
  have hpanel : ∀ j ∈ Finset.range N,
      |h * f (m j) - ∫ t in x j..x (j + 1), f t| ≤ η * h := by
    intro j hj
    have hjlt : j < N := Finset.mem_range.mp hj
    have hle : x j ≤ x (j + 1) := by dsimp [x]; push_cast; nlinarith
    have hlen : x (j + 1) - x j = h := by dsimp [x]; push_cast; ring
    have hconst : h * f (m j) = ∫ _ in x j..x (j + 1), f (m j) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen]
    rw [hconst, ← intervalIntegral.integral_sub intervalIntegrable_const (hint_sub j hjlt)]
    have hbound : ∀ t ∈ Set.uIoc (x j) (x (j + 1)), ‖f (m j) - f t‖ ≤ η := by
      intro t ht
      have ht' : t ∈ Set.Icc (x j) (x (j + 1)) := by
        rw [← Set.uIcc_of_le hle]
        exact Set.uIoc_subset_uIcc ht
      have hdist : dist (m j) t < δ := by
        rw [Real.dist_eq, abs_lt]
        have hm1 : x j ≤ m j := (hm_mem j hjlt).1
        have hm2 : m j ≤ x (j + 1) := (hm_mem j hjlt).2
        constructor <;> linarith [ht'.1, ht'.2, hlen]
      have hlt := hδ (m j) (hx_sub j hjlt (hm_mem j hjlt)) t (hx_sub j hjlt ht') hdist
      rw [Real.dist_eq] at hlt
      exact hlt.le
    calc
      |∫ t in x j..x (j + 1), (f (m j) - f t)|
          = ‖∫ t in x j..x (j + 1), (f (m j) - f t)‖ := (Real.norm_eq_abs _).symm
      _ ≤ η * |x (j + 1) - x j| :=
          intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ = η * h := by rw [hlen, abs_of_nonneg hh_nonneg]
  rw [Real.dist_eq, hmid_eq, hsplit, ← Finset.sum_sub_distrib]
  calc
    |∑ j ∈ Finset.range N, (h * f (m j) - ∫ t in x j..x (j + 1), f t)|
        ≤ ∑ j ∈ Finset.range N, |h * f (m j) - ∫ t in x j..x (j + 1), f t| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ ∈ Finset.range N, (η * h) := Finset.sum_le_sum hpanel
    _ = (N : ℝ) * (η * h) := by simp
    _ = η * (b - a) := by
        dsimp [h]
        field_simp [hNpos.ne']
    _ < ε := by
        dsimp [η]
        rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
        nlinarith

/-- Convergence of the Gauss–Chebyshev interval quadrature sum to $\int_a^b g(x)\,\mathrm{d}x$
for every function continuous on $[a, b]$. -/
theorem tendsto_gaussChebyshevIntervalSum {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    Filter.Tendsto (fun M ↦ gaussChebyshevIntervalSum M a b g) Filter.atTop
      (nhds (∫ x in a..b, g x)) := by
  have hcont :
      ContinuousOn (fun θ ↦ Real.sin θ * g (Polynomial.Chebyshev.affineMap a b (Real.cos θ)))
        (Set.Icc 0 Real.pi) :=
    Real.continuous_sin.continuousOn.mul
      (hg.comp
        ((Polynomial.Chebyshev.continuous_affineMap a b).comp Real.continuous_cos).continuousOn
        (Polynomial.Chebyshev.mapsTo_affineMap_cos hab))
  have hmid :=
    (tendsto_compositeMidpointSum_of_continuousOn Real.pi_pos.le hcont).const_mul ((b - a) / 2)
  rw [← intervalIntegral_eq_trig_sub hab hg] at hmid
  refine hmid.congr fun M ↦ ?_
  exact (gaussChebyshevIntervalSum_eq_compositeMidpointSum M a b g).symm

/-- The Gauss–Chebyshev interval quadrature remainder vanishes as $M \to \infty$ for every
function continuous on $[a, b]$. -/
theorem tendsto_gaussChebyshevIntervalRemainder {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b)) :
    Filter.Tendsto (fun M ↦ gaussChebyshevIntervalRemainder M a b g) Filter.atTop (nhds 0) := by
  have hsub :=
    (tendsto_const_nhds (x := ∫ x in a..b, g x)).sub (tendsto_gaussChebyshevIntervalSum hab hg)
  rw [sub_self] at hsub
  refine hsub.congr fun M ↦ ?_
  exact (gaussChebyshevIntervalRemainder_def M a b g).symm

end Quadrature
