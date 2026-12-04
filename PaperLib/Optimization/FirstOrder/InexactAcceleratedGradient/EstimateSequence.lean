module

public import PaperLib.Optimization.FirstOrder.InexactAcceleratedGradient.ProximalSmoothness

/-!
# Nesterov Estimate Sequences and Accelerated Inexact-Gradient Convergence

Estimate-sequence recurrences, non-accumulating error floors, and $O(1 / k^2)$ accelerated
convergence bounds for smooth convex minimization with $\delta$-approximate gradient oracles:

- `PaperLib.Optimization.IsEstimateStepSeq`, `PaperLib.Optimization.nesterovStepSeq`: admissible
  step-weight sequences $\alpha_k^2 \le A_k$ and Nesterov's sequence $\alpha_k = (k + 1) / 2$ with
  $A_k = (k + 1)(k + 2) / 4$.
- `PaperLib.Optimization.modelObj`, `PaperLib.Optimization.IsModelMinimizer`,
  `PaperLib.Optimization.SatisfiesEstimateBound`: strongly convex dual estimate models $\Psi_k$,
  unique minimizers $z_k \in Q$, and estimate recursing bounds
  $A_k f(y_k) \le \psi_k + A_k e_k$.
- `PaperLib.Optimization.IsCoupledApproxProxStep`, `PaperLib.Optimization.coupledErrorSeq`,
  `PaperLib.Optimization.sub_opt_le_three_delta_coupled`,
  `PaperLib.Optimization.sub_opt_le_eps_of_nesterov_coupled`: coupled approximate proximal steps
  maintaining $e_k \le 2 \delta$, yielding
  $f(y_k) - f(x^*) \le \frac{L d(x^*)}{\sigma A_k} + 3 \delta$ and $\varepsilon$-optimality
  whenever $\delta \le \varepsilon / 6$ and $(k + 1)^2 \ge \frac{8 L d(x^*)}{\sigma \varepsilon}$.
- `PaperLib.Optimization.sub_opt_le_unmodified_stepScaled`,
  `PaperLib.Optimization.sub_opt_le_unmodified_const_nesterov`: unconstrained proximal-step
  variants under step-scaled tolerances $\delta_{k+1} \le \tau_k \delta$ and constant tolerances.

## Main declarations

- `PaperLib.Optimization.cumWeight`, `PaperLib.Optimization.stepTau`,
  `PaperLib.Optimization.IsEstimateStepSeq`, `PaperLib.Optimization.nesterovStepSeq`.
- `PaperLib.Optimization.modelObj`, `PaperLib.Optimization.IsModelMinimizer`,
  `PaperLib.Optimization.SatisfiesEstimateBound`,
  `PaperLib.Optimization.satisfiesEstimateBound_zero`.
- `PaperLib.Optimization.IsCoupledApproxProxStep`, `PaperLib.Optimization.coupledErrorSeq`,
  `PaperLib.Optimization.sub_opt_le_three_delta_coupled`,
  `PaperLib.Optimization.sub_opt_le_eps_of_nesterov_coupled`,
  `PaperLib.Optimization.sub_opt_le_unmodified_stepScaled`,
  `PaperLib.Optimization.sub_opt_le_unmodified_const_nesterov`.
-/

public section

noncomputable section

open Finset Set

namespace PaperLib.Optimization

/-! ### 1. Step-Size Sequences and Cumulative Weights -/

/-- Cumulative step weight `A_k = ∑_{i=0}^k α_i`. -/
def cumWeight (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range (k + 1), α i

/-- Definitional unfolding of `cumWeight`. -/
lemma cumWeight_def (α : ℕ → ℝ) (k : ℕ) :
    cumWeight α k = ∑ i ∈ range (k + 1), α i := by
  rw [cumWeight]

/-- Initial cumulative weight `cumWeight α 0 = α 0`. -/
@[simp]
lemma cumWeight_zero (α : ℕ → ℝ) : cumWeight α 0 = α 0 := by simp [cumWeight]

/-- One-step recurrence `cumWeight α (k + 1) = cumWeight α k + α (k + 1)`. -/
lemma cumWeight_succ (α : ℕ → ℝ) (k : ℕ) :
    cumWeight α (k + 1) = cumWeight α k + α (k + 1) := by
  rw [cumWeight, sum_range_succ, cumWeight]

/-- Convex-combination weight `τ_k = α_{k+1} / A_{k+1}`. -/
def stepTau (α : ℕ → ℝ) (k : ℕ) : ℝ :=
  α (k + 1) / cumWeight α (k + 1)

/-- Definitional unfolding of `stepTau`. -/
lemma stepTau_def (α : ℕ → ℝ) (k : ℕ) : stepTau α k = α (k + 1) / cumWeight α (k + 1) := by
  rw [stepTau]

/-- Nesterov estimate-sequence step condition on `α : ℕ → ℝ`:
`0 < α 0 ≤ 1`, `0 ≤ α k`, and `(α k)^2 ≤ A_k` for all `k ≥ 0`. -/
def IsEstimateStepSeq (α : ℕ → ℝ) : Prop :=
  0 < α 0 ∧ α 0 ≤ 1 ∧ (∀ k, 0 ≤ α k) ∧ ∀ k, α k ^ 2 ≤ cumWeight α k

/-- Definitional unfolding of `IsEstimateStepSeq`. -/
lemma isEstimateStepSeq_def (α : ℕ → ℝ) :
    IsEstimateStepSeq α =
      (0 < α 0 ∧ α 0 ≤ 1 ∧ (∀ k, 0 ≤ α k) ∧ ∀ k, α k ^ 2 ≤ cumWeight α k) := by
  rw [IsEstimateStepSeq]

/-- Characterization of `IsEstimateStepSeq`. -/
lemma isEstimateStepSeq_iff {α : ℕ → ℝ} :
    IsEstimateStepSeq α ↔
      0 < α 0 ∧ α 0 ≤ 1 ∧ (∀ k, 0 ≤ α k) ∧ ∀ k, α k ^ 2 ≤ cumWeight α k := by
  rw [IsEstimateStepSeq]

/-- Positivity `0 < α 0` extracted from `IsEstimateStepSeq`. -/
lemma IsEstimateStepSeq.zero_pos {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) : 0 < α 0 :=
  hα.1

/-- Initial bound `α 0 ≤ 1` extracted from `IsEstimateStepSeq`. -/
lemma IsEstimateStepSeq.zero_le_one {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) : α 0 ≤ 1 :=
  hα.2.1

/-- Nonnegativity `0 ≤ α k` extracted from `IsEstimateStepSeq`. -/
lemma IsEstimateStepSeq.nonneg {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) : ∀ k, 0 ≤ α k :=
  hα.2.2.1

/-- Quadratic growth bound `α k ^ 2 ≤ cumWeight α k` extracted from `IsEstimateStepSeq`. -/
lemma IsEstimateStepSeq.sq_le_cumWeight {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) :
    ∀ k, α k ^ 2 ≤ cumWeight α k :=
  hα.2.2.2

/-- Positivity of `cumWeight α k` for an estimate step sequence. -/
lemma IsEstimateStepSeq.cumWeight_pos {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) (k : ℕ) :
    0 < cumWeight α k := by
  induction k with
  | zero => simpa using hα.zero_pos
  | succ n ih =>
    rw [cumWeight_succ]
    linarith [hα.nonneg (n + 1)]

/-- Nonnegativity of `stepTau α k` for an estimate step sequence. -/
lemma IsEstimateStepSeq.stepTau_nonneg {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) (k : ℕ) :
    0 ≤ stepTau α k :=
  div_nonneg (hα.nonneg (k + 1)) (hα.cumWeight_pos (k + 1)).le

/-- Upper bound `stepTau α k ≤ 1` for an estimate step sequence. -/
lemma IsEstimateStepSeq.stepTau_le_one {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) (k : ℕ) :
    stepTau α k ≤ 1 := by
  rw [stepTau, div_le_one (hα.cumWeight_pos (k + 1)), cumWeight_succ]
  linarith [(hα.cumWeight_pos k).le]

/-- Identity `1 - stepTau α k = cumWeight α k / cumWeight α (k + 1)`. -/
lemma IsEstimateStepSeq.one_sub_stepTau_eq {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) (k : ℕ) :
    1 - stepTau α k = cumWeight α k / cumWeight α (k + 1) := by
  have hpos := (hα.cumWeight_pos (k + 1)).ne'
  rw [stepTau, one_sub_div hpos, cumWeight_succ, add_sub_cancel_right]

/-- Nonnegativity of `1 - stepTau α k` for an estimate step sequence. -/
lemma IsEstimateStepSeq.one_sub_stepTau_nonneg {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) (k : ℕ) :
    0 ≤ 1 - stepTau α k :=
  sub_nonneg.mpr (hα.stepTau_le_one k)

/-- Step-weight inequality `stepTau α k ^ 2 ≤ (cumWeight α (k + 1))⁻¹`. -/
lemma IsEstimateStepSeq.stepTau_sq_le_inv_cumWeight {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) (k : ℕ) :
    stepTau α k ^ 2 ≤ (cumWeight α (k + 1))⁻¹ := by
  have hA := hα.cumWeight_pos (k + 1)
  rw [stepTau, div_pow, div_le_iff₀ (sq_pos_of_pos hA)]
  calc
    α (k + 1) ^ 2 ≤ cumWeight α (k + 1) := hα.sq_le_cumWeight (k + 1)
    _ = (cumWeight α (k + 1))⁻¹ * cumWeight α (k + 1) ^ 2 := by
        rw [sq, ← mul_assoc, inv_mul_cancel₀ hA.ne', one_mul]

/-- Nesterov's canonical linear step-size sequence `α_k = (k + 1) / 2`. -/
def nesterovStepSeq (k : ℕ) : ℝ :=
  ((k : ℝ) + 1) / 2

/-- Definitional unfolding of `nesterovStepSeq`. -/
lemma nesterovStepSeq_def (k : ℕ) : nesterovStepSeq k = ((k : ℝ) + 1) / 2 := by
  rw [nesterovStepSeq]

/-- Initial value `nesterovStepSeq 0 = 1 / 2`. -/
@[simp]
lemma nesterovStepSeq_zero : nesterovStepSeq 0 = 1 / 2 := by norm_num [nesterovStepSeq]

/-- Exact closed form `cumWeight nesterovStepSeq k = (k + 1)(k + 2) / 4`. -/
theorem cumWeight_nesterovStepSeq (k : ℕ) :
    cumWeight nesterovStepSeq k = ((k : ℝ) + 1) * ((k : ℝ) + 2) / 4 := by
  induction k with
  | zero =>
    simp [cumWeight_zero]
    norm_num
  | succ n ih =>
    rw [cumWeight_succ, ih, nesterovStepSeq]
    push_cast
    ring

/-- Quadratic growth lower bound `((k + 1)^2) / 4 ≤ cumWeight nesterovStepSeq k`. -/
theorem sq_div_four_le_cumWeight_nesterovStepSeq (k : ℕ) :
    ((k : ℝ) + 1) ^ 2 / 4 ≤ cumWeight nesterovStepSeq k := by
  rw [cumWeight_nesterovStepSeq]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith [show ((k : ℝ) + 1) * ((k : ℝ) + 2) - ((k : ℝ) + 1) ^ 2 = (k : ℝ) + 1 by ring]

/-- `nesterovStepSeq` satisfies `IsEstimateStepSeq`. -/
theorem isEstimateStepSeq_nesterovStepSeq : IsEstimateStepSeq nesterovStepSeq := by
  refine ⟨by norm_num [nesterovStepSeq], by norm_num [nesterovStepSeq], fun k ↦ ?_, fun k ↦ ?_⟩
  · rw [nesterovStepSeq]
    positivity
  · calc
      nesterovStepSeq k ^ 2 = ((k : ℝ) + 1) ^ 2 / 4 := by rw [nesterovStepSeq]; ring
      _ ≤ cumWeight nesterovStepSeq k := sq_div_four_le_cumWeight_nesterovStepSeq k

/-- Non-vacuity witness for `IsEstimateStepSeq`: the unscaled sequence `k ↦ k + 1` satisfies
`0 < α 0 ≤ 1`, `0 ≤ α k`, and `(α 0)^2 ≤ A_0`, yet violates `(α 1)^2 ≤ A_1` (`4 > 3`). -/
theorem not_isEstimateStepSeq_nat_succ : ¬ IsEstimateStepSeq (fun k : ℕ ↦ (k : ℝ) + 1) := by
  intro hα
  have h1 := hα.sq_le_cumWeight 1
  rw [cumWeight_succ, cumWeight_zero] at h1
  norm_num at h1

/-! ### 2. Accumulated Model Objective and `z_k` Subproblem -/

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Accumulated linear model `∑_{i=0}^k α_i * (f(x_i) + g_i(u - x_i))`. -/
def modelLinearSum (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) (gseq : ℕ → E →L[ℝ] ℝ)
    (k : ℕ) (u : E) : ℝ :=
  ∑ i ∈ range (k + 1), α i * (f (x i) + gseq i (u - x i))

/-- Initial accumulated linear model at `k = 0`. -/
@[simp]
lemma modelLinearSum_zero (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) (gseq : ℕ → E →L[ℝ] ℝ) (u : E) :
    modelLinearSum f α x gseq 0 u = α 0 * (f (x 0) + gseq 0 (u - x 0)) := by
  simp [modelLinearSum]

/-- One-step recurrence for `modelLinearSum` at `k + 1`. -/
lemma modelLinearSum_succ (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) (gseq : ℕ → E →L[ℝ] ℝ)
    (k : ℕ) (u : E) :
    modelLinearSum f α x gseq (k + 1) u =
      modelLinearSum f α x gseq k u +
        α (k + 1) * (f (x (k + 1)) + gseq (k + 1) (u - x (k + 1))) := by
  rw [modelLinearSum, sum_range_succ, modelLinearSum]

/-- Prox-regularized accumulated model objective
`Φ_k(u) = (L / σ) * d(u) + ∑_{i=0}^k α_i * (f(x_i) + g_i(u - x_i))`. -/
def modelObj (L σ : ℝ) (d f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) (gseq : ℕ → E →L[ℝ] ℝ)
    (k : ℕ) (u : E) : ℝ :=
  (L / σ) * d u + modelLinearSum f α x gseq k u

/-- Definitional unfolding of `modelObj`. -/
lemma modelObj_def (L σ : ℝ) (d f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) (gseq : ℕ → E →L[ℝ] ℝ)
    (k : ℕ) (u : E) :
    modelObj L σ d f α x gseq k u = (L / σ) * d u + modelLinearSum f α x gseq k u := by
  rw [modelObj]

/-- One-step recurrence for `modelObj` at `k + 1`. -/
lemma modelObj_succ (L σ : ℝ) (d f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E) (gseq : ℕ → E →L[ℝ] ℝ)
    (k : ℕ) (u : E) :
    modelObj L σ d f α x gseq (k + 1) u =
      modelObj L σ d f α x gseq k u +
        α (k + 1) * (f (x (k + 1)) + gseq (k + 1) (u - x (k + 1))) := by
  rw [modelObj, modelLinearSum_succ, modelObj, add_assoc]

/-- Affine decomposition `modelLinearSum f α x gseq k u = c₀ + ℓ u` with explicit constant `c₀ : ℝ`
and continuous linear functional `ℓ : E →L[ℝ] ℝ`. -/
lemma modelLinearSum_eq_const_add_clm (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E)
    (gseq : ℕ → E →L[ℝ] ℝ) (k : ℕ) :
    ∃ (c₀ : ℝ) (ℓ : E →L[ℝ] ℝ), ∀ u : E, modelLinearSum f α x gseq k u = c₀ + ℓ u := by
  refine ⟨∑ i ∈ range (k + 1), α i * (f (x i) - gseq i (x i)),
    ∑ i ∈ range (k + 1), α i • gseq i, fun u ↦ ?_⟩
  simp only [modelLinearSum, FunLike.coe_sum, Finset.sum_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, map_sub]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  ring

/-- `modelObj L σ d f α x gseq k` is `L`-strongly convex on `Q` whenever `IsProxFunctionOn Q σ d x₀`
and `0 ≤ L`. -/
theorem strongConvexOn_modelObj {Q : Set E} {L σ : ℝ} {d : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) (hL : 0 ≤ L) (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E)
    (gseq : ℕ → E →L[ℝ] ℝ) (k : ℕ) :
    StrongConvexOn Q L (modelObj L σ d f α x gseq k) := by
  have hdiv_nn : 0 ≤ L / σ := div_nonneg hL hd.sigma_pos.le
  have hsc_scaled : StrongConvexOn Q ((L / σ) * σ) (fun u ↦ (L / σ) * d u) :=
    strongConvexOn_const_mul hdiv_nn hd.strongConvexOn
  rw [div_mul_cancel₀ L hd.sigma_pos.ne'] at hsc_scaled
  obtain ⟨c₀, ℓ, hlin⟩ := modelLinearSum_eq_const_add_clm f α x gseq k
  have heq : modelObj L σ d f α x gseq k = fun u ↦ (L / σ) * d u + (c₀ + ℓ u) := by
    funext u
    rw [modelObj, hlin u]
  rw [heq]
  exact strongConvexOn_add_affine hsc_scaled c₀ ℓ

/-- `z ∈ Q` minimizes `modelObj L σ d f α x gseq k` over `Q`. -/
def IsModelMinimizer (Q : Set E) (L σ : ℝ) (d f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E)
    (gseq : ℕ → E →L[ℝ] ℝ) (k : ℕ) (z : E) : Prop :=
  z ∈ Q ∧ IsMinOn (modelObj L σ d f α x gseq k) Q z

/-- Definitional equivalence for `IsModelMinimizer`. -/
lemma isModelMinimizer_def (Q : Set E) (L σ : ℝ) (d f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E)
    (gseq : ℕ → E →L[ℝ] ℝ) (k : ℕ) (z : E) :
    IsModelMinimizer Q L σ d f α x gseq k z ↔
      z ∈ Q ∧ IsMinOn (modelObj L σ d f α x gseq k) Q z := by
  rw [IsModelMinimizer]

/-- Existence of a constrained minimizer `z_k ∈ Q` of `modelObj` on any nonempty compact `Q` when
`d` is continuous on `Q`. -/
theorem exists_isModelMinimizer {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    {L σ : ℝ} {d : E → ℝ} (hd_cont : ContinuousOn d Q) (f : E → ℝ) (α : ℕ → ℝ) (x : ℕ → E)
    (gseq : ℕ → E →L[ℝ] ℝ) (k : ℕ) :
    ∃ z, IsModelMinimizer Q L σ d f α x gseq k z := by
  obtain ⟨c₀, ℓ, hlin⟩ := modelLinearSum_eq_const_add_clm f α x gseq k
  have hcont : ContinuousOn (modelObj L σ d f α x gseq k) Q := by
    have heq : modelObj L σ d f α x gseq k = fun u ↦ (L / σ) * d u + (c₀ + ℓ u) := by
      funext u
      rw [modelObj, hlin u]
    rw [heq]
    exact (continuousOn_const.mul hd_cont).add (continuousOn_const.add ℓ.continuous.continuousOn)
  obtain ⟨z, hz, hmin⟩ := hQ_comp.exists_isMinOn hQ_ne hcont
  exact ⟨z, hz, hmin⟩

/-- Uniqueness of the model minimizer `z_k` when `0 < L`. -/
theorem eq_of_isModelMinimizer {Q : Set E} {L σ : ℝ} {d f : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) (hL : 0 < L) {α : ℕ → ℝ} {x : ℕ → E}
    {gseq : ℕ → E →L[ℝ] ℝ} {k : ℕ} {z₁ z₂ : E}
    (hz₁ : IsModelMinimizer Q L σ d f α x gseq k z₁)
    (hz₂ : IsModelMinimizer Q L σ d f α x gseq k z₂) :
    z₁ = z₂ :=
  eq_of_isMinOn_strongConvexOn (strongConvexOn_modelObj hd hL.le f α x gseq k) hL
    hz₁.1 hz₁.2 hz₂.1 hz₂.2

/-- Quadratic growth of `modelObj` around its constrained minimizer `z`:
`ψ_k + (1 / 2) * L * ‖u - z‖ ^ 2 ≤ modelObj ... k u` for all `u ∈ Q`. -/
theorem IsModelMinimizer.modelObj_add_quad_le {Q : Set E} {L σ : ℝ} {d f : E → ℝ} {x₀ : E}
    (hd : IsProxFunctionOn Q σ d x₀) (hL : 0 ≤ L) {α : ℕ → ℝ} {x : ℕ → E}
    {gseq : ℕ → E →L[ℝ] ℝ} {k : ℕ} {z : E}
    (hz : IsModelMinimizer Q L σ d f α x gseq k z) {u : E} (hu : u ∈ Q) :
    modelObj L σ d f α x gseq k z + (1 / 2) * L * ‖u - z‖ ^ 2 ≤
      modelObj L σ d f α x gseq k u :=
  add_half_mul_norm_sq_le_of_isMinOn_strongConvexOn
    (strongConvexOn_modelObj hd hL f α x gseq k) hz.1 hz.2 hu

/-- Upper bound on `ψ_k = modelObj ... k z_k` evaluated at any feasible comparator `x_star ∈ Q`. -/
theorem IsModelMinimizer.modelObj_le_at_point {Q : Set E} {L σ δ : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f')
    {α : ℕ → ℝ} (hα_nn : ∀ i, 0 ≤ α i) {k : ℕ} {x : ℕ → E} (hx : ∀ i ≤ k, x i ∈ Q)
    {gseq : ℕ → E →L[ℝ] ℝ} (hg : ∀ i ≤ k, IsApproxGradAt Q δ f' (x i) (gseq i))
    {z : E} (hz : IsModelMinimizer Q L σ d f α x gseq k z)
    {x_star : E} (hstar : x_star ∈ Q) :
    modelObj L σ d f α x gseq k z ≤
      (L / σ) * d x_star + cumWeight α k * f x_star + cumWeight α k * δ := by
  have hmin : modelObj L σ d f α x gseq k z ≤ modelObj L σ d f α x gseq k x_star := hz.2 hstar
  refine hmin.trans ?_
  rw [modelObj, cumWeight, sum_mul, sum_mul, add_assoc]
  gcongr
  rw [modelLinearSum, ← sum_add_distrib]
  refine sum_le_sum fun i hi ↦ ?_
  have hi_le : i ≤ k := Nat.le_of_lt_succ (mem_range.mp hi)
  have hconv := hf.apply_add_deriv_le (hx i hi_le) hstar
  have herr := (hg i hi_le).sub_le hstar (hx i hi_le)
  have hstep_i : f (x i) + gseq i (x_star - x i) ≤ f x_star + δ := by linarith
  have hmul_i := mul_le_mul_of_nonneg_left hstep_i (hα_nn i)
  linarith

/-- Estimate-sequence relationship `A_k * f(y_k) ≤ ψ_k + A_k * err` at step `k` with attained
model minimizer `z`. -/
def SatisfiesEstimateBound (L σ : ℝ) (d f : E → ℝ) (α : ℕ → ℝ) (x y : ℕ → E)
    (gseq : ℕ → E →L[ℝ] ℝ) (k : ℕ) (z : E) (err : ℝ) : Prop :=
  cumWeight α k * f (y k) ≤ modelObj L σ d f α x gseq k z + cumWeight α k * err

/-- Definitional equivalence for `SatisfiesEstimateBound`. -/
lemma satisfiesEstimateBound_def (L σ : ℝ) (d f : E → ℝ) (α : ℕ → ℝ) (x y : ℕ → E)
    (gseq : ℕ → E →L[ℝ] ℝ) (k : ℕ) (z : E) (err : ℝ) :
    SatisfiesEstimateBound L σ d f α x y gseq k z err ↔
      cumWeight α k * f (y k) ≤ modelObj L σ d f α x gseq k z + cumWeight α k * err := by
  rw [SatisfiesEstimateBound]

/-- Monotonicity of `SatisfiesEstimateBound` in the error term when `0 < cumWeight α k`. -/
lemma SatisfiesEstimateBound.mono {L σ : ℝ} {d f : E → ℝ} {α : ℕ → ℝ} (hα : IsEstimateStepSeq α)
    {x y : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ} {k : ℕ} {z : E} {err₁ err₂ : ℝ}
    (h : SatisfiesEstimateBound L σ d f α x y gseq k z err₁) (hle : err₁ ≤ err₂) :
    SatisfiesEstimateBound L σ d f α x y gseq k z err₂ := by
  rw [satisfiesEstimateBound_def] at h ⊢
  have hA := (hα.cumWeight_pos k).le
  have hmul : cumWeight α k * err₁ ≤ cumWeight α k * err₂ := mul_le_mul_of_nonneg_left hle hA
  linarith

/-! ### 3. Repaired Base Case `(R_0)` with `g(0, δ) = δ` -/

/-- **Repaired base case**: for any `0 < α 0 ≤ 1`, if `x 0 = x₀` is the prox-center of `d` on `Q`
and `y 0` solves the approximate proximal-gradient subproblem at `x 0` with tolerance `δ₀`, then
`A_0 * f(y 0) ≤ ψ_0 + A_0 * δ₀` (i.e. `g(0, δ) = δ`, repairing `g(0, δ) = α_0 δ`). -/
theorem satisfiesEstimateBound_zero {Q : Set E} {L σ δ₀ : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀) {α : ℕ → ℝ} (hα0_pos : 0 < α 0) (hα0_le : α 0 ≤ 1)
    {x y : ℕ → E} (hx0 : x 0 = x₀) {gseq : ℕ → E →L[ℝ] ℝ}
    (hg0 : IsApproxGradAt Q δ₀ f' (x 0) (gseq 0))
    (hy0 : IsApproxProxStep Q L (x 0) (gseq 0) (y 0))
    {z₀ : E} (hz0 : IsModelMinimizer Q L σ d f α x gseq 0 z₀) :
    SatisfiesEstimateBound L σ d f α x y gseq 0 z₀ δ₀ := by
  rw [satisfiesEstimateBound_def, cumWeight_zero, modelObj, modelLinearSum_zero]
  have hd_low : (1 / 2) * L * ‖z₀ - x 0‖ ^ 2 ≤ (L / σ) * d z₀ := by
    have hnorm := hd.half_mul_norm_sq_le hz0.1
    rw [← hx0] at hnorm
    have hdiv_nn : 0 ≤ L / σ := div_nonneg hf.lip_pos.le hd.sigma_pos.le
    have hmul := mul_le_mul_of_nonneg_left hnorm hdiv_nn
    have hcancel : (L / σ) * ((1 / 2) * σ * ‖z₀ - x 0‖ ^ 2) = (1 / 2) * L * ‖z₀ - x 0‖ ^ 2 := by
      have hne := hd.sigma_pos.ne'
      field_simp [hne]
    linarith
  have hα_quad : α 0 * ((1 / 2) * L * ‖z₀ - x 0‖ ^ 2) ≤ (1 / 2) * L * ‖z₀ - x 0‖ ^ 2 := by
    have hq_nn : 0 ≤ (1 / 2) * L * ‖z₀ - x 0‖ ^ 2 := by
      have hL := hf.lip_pos.le
      positivity
    nlinarith
  have hprox : proxGradObj L (x 0) (gseq 0) (y 0) ≤ proxGradObj L (x 0) (gseq 0) z₀ :=
    hy0.le_of_mem hz0.1
  rw [proxGradObj_def, proxGradObj_def] at hprox
  have hx0_mem : x 0 ∈ Q := hx0 ▸ hd.center_mem
  have hdesc := hf.apply_le_add_deriv_add_quad hx0_mem hy0.mem
  have herr := hg0.neg_sub_le hy0.mem hx0_mem
  have hstep : f (y 0) - δ₀ ≤ f (x 0) + gseq 0 (z₀ - x 0) + (1 / 2) * L * ‖z₀ - x 0‖ ^ 2 := by
    linarith
  have hmul_α := mul_le_mul_of_nonneg_left hstep hα0_pos.le
  linarith

/-! ### 4. Common Lower Bound Before Proximal-Step Specialization -/

/-- Shared intermediate estimate-sequence lower bound prior to specializing between the
unmodified and coupled `y_{k+1}` proximal updates, using the exact identity
`cumWeight α k • (y k - x (k + 1)) = α (k + 1) • (x (k + 1) - z_k)` to incur only a single
`stepTau α k * δ_next` oracle approximation term. -/
lemma modelObj_succ_ge_intermediate {Q : Set E} {L σ δ_next err_k : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀) {α : ℕ → ℝ} (hα : IsEstimateStepSeq α)
    {x y : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ} {k : ℕ} {z_k z_next : E}
    (hy_k : y k ∈ Q) (hz_k : IsModelMinimizer Q L σ d f α x gseq k z_k)
    (hRk : SatisfiesEstimateBound L σ d f α x y gseq k z_k err_k)
    (hx_next : x (k + 1) = stepTau α k • z_k + (1 - stepTau α k) • y k)
    (hg_next : IsApproxGradAt Q δ_next f' (x (k + 1)) (gseq (k + 1)))
    (hz_next : IsModelMinimizer Q L σ d f α x gseq (k + 1) z_next) :
    let w := stepTau α k • z_next + (1 - stepTau α k) • y k
    w ∈ Q ∧ w - x (k + 1) = stepTau α k • (z_next - z_k) ∧
      cumWeight α (k + 1) *
          (f (x (k + 1)) - (1 - stepTau α k) * err_k - stepTau α k * δ_next +
            ((1 / 2) * L * ‖w - x (k + 1)‖ ^ 2 + gseq (k + 1) (w - x (k + 1)))) ≤
        modelObj L σ d f α x gseq (k + 1) z_next := by
  intro w
  have hτ_nn := hα.stepTau_nonneg k
  have h1τ_nn := hα.one_sub_stepTau_nonneg k
  have hsum_τ : stepTau α k + (1 - stepTau α k) = 1 := add_sub_cancel _ 1
  have hx_next_mem : x (k + 1) ∈ Q := by
    rw [hx_next]
    exact hf.convex hz_k.1 hy_k hτ_nn h1τ_nn hsum_τ
  have hw_mem : w ∈ Q := hf.convex hz_next.1 hy_k hτ_nn h1τ_nn hsum_τ
  have hw_diff : w - x (k + 1) = stepTau α k • (z_next - z_k) := by
    dsimp [w]
    rw [hx_next]
    module
  refine ⟨hw_mem, hw_diff, ?_⟩
  have hquad := hz_k.modelObj_add_quad_le hd hf.lip_pos.le hz_next.1
  have hsucc := modelObj_succ L σ d f α x gseq k z_next
  rw [satisfiesEstimateBound_def] at hRk
  have hconv_yk := hf.apply_add_deriv_le hx_next_mem hy_k
  have herr_xz := hg_next.sub_le hx_next_mem hz_k.1
  have hAk_nn := (hα.cumWeight_pos k).le
  have hα_nn := hα.nonneg (k + 1)
  have hAk_conv : cumWeight α k * (f (x (k + 1)) + f' (x (k + 1)) (y k - x (k + 1))) ≤
      cumWeight α k * f (y k) := mul_le_mul_of_nonneg_left hconv_yk hAk_nn
  have hA1_pos := hα.cumWeight_pos (k + 1)
  have hvec : cumWeight α k • (y k - x (k + 1)) = α (k + 1) • (x (k + 1) - z_k) := by
    have hA_ne := hA1_pos.ne'
    have hx_scaled : cumWeight α (k + 1) • x (k + 1) =
        α (k + 1) • z_k + cumWeight α k • y k := by
      rw [hx_next, hα.one_sub_stepTau_eq k, stepTau, smul_add, smul_smul, smul_smul,
        mul_div_cancel₀ _ hA_ne, mul_div_cancel₀ _ hA_ne]
    calc
      cumWeight α k • (y k - x (k + 1))
          = cumWeight α k • y k - cumWeight α k • x (k + 1) := smul_sub _ _ _
      _ = (cumWeight α (k + 1) • x (k + 1) - α (k + 1) • z_k) - cumWeight α k • x (k + 1) := by
          rw [hx_scaled, add_sub_cancel_left]
      _ = (cumWeight α k + α (k + 1)) • x (k + 1) - α (k + 1) • z_k -
            cumWeight α k • x (k + 1) := by rw [← cumWeight_succ]
      _ = α (k + 1) • (x (k + 1) - z_k) := by module
  have hderiv_vec : cumWeight α k * f' (x (k + 1)) (y k - x (k + 1)) =
      α (k + 1) * f' (x (k + 1)) (x (k + 1) - z_k) := by
    have h := congrArg (f' (x (k + 1))) hvec
    simpa only [map_smul, smul_eq_mul] using h
  have hα_err : α (k + 1) * (gseq (k + 1) (x (k + 1) - z_k) - δ_next) ≤
      cumWeight α k * f' (x (k + 1)) (y k - x (k + 1)) := by
    rw [hderiv_vec]
    exact mul_le_mul_of_nonneg_left (by linarith) hα_nn
  have hg_comb : α (k + 1) * gseq (k + 1) (x (k + 1) - z_k) +
      α (k + 1) * gseq (k + 1) (z_next - x (k + 1)) =
      cumWeight α (k + 1) * gseq (k + 1) (w - x (k + 1)) := by
    have hsum_v : (x (k + 1) - z_k) + (z_next - x (k + 1)) = z_next - z_k := by abel
    have hlin : gseq (k + 1) (x (k + 1) - z_k) + gseq (k + 1) (z_next - x (k + 1)) =
        gseq (k + 1) (z_next - z_k) := by rw [← map_add, hsum_v]
    rw [← mul_add, hlin, hw_diff, map_smul, smul_eq_mul, stepTau]
    have hne := hA1_pos.ne'
    field_simp [hne]
  have htau_sq : cumWeight α (k + 1) * (stepTau α k ^ 2) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (hα.stepTau_sq_le_inv_cumWeight k) hA1_pos.le
    rwa [mul_inv_cancel₀ hA1_pos.ne'] at h
  have hquad_tau : cumWeight α (k + 1) * ((1 / 2) * L * ‖w - x (k + 1)‖ ^ 2) ≤
      (1 / 2) * L * ‖z_next - z_k‖ ^ 2 := by
    rw [hw_diff, norm_smul, Real.norm_of_nonneg hτ_nn, mul_pow]
    have hL_nn : 0 ≤ (1 / 2) * L * ‖z_next - z_k‖ ^ 2 := by
      have hL := hf.lip_pos.le
      positivity
    nlinarith
  have h1tau_mul : cumWeight α (k + 1) * ((1 - stepTau α k) * err_k) = cumWeight α k * err_k := by
    rw [hα.one_sub_stepTau_eq k]
    have hne := hA1_pos.ne'
    field_simp [hne]
  have htau_mul : cumWeight α (k + 1) * (stepTau α k * δ_next) = α (k + 1) * δ_next := by
    rw [stepTau]
    have hne := hA1_pos.ne'
    field_simp [hne]
  have hA_split : cumWeight α (k + 1) * f (x (k + 1)) =
      cumWeight α k * f (x (k + 1)) + α (k + 1) * f (x (k + 1)) := by
    rw [cumWeight_succ, add_mul]
  linarith

/-! ### 5. Repaired Recurrence and Convergence for the Unmodified Algorithm -/

/-- **Exact one-step error recurrence for the unmodified update `y_{k+1} = \tilde T_Q(x_{k+1})`**:
if `(R_k)` holds with error `err_k` and step `k + 1` has oracle precision `δ_next`, then `(R_{k+1})`
holds with `err_{k+1} = (1 - τ_k) * err_k + (1 + τ_k) * δ_next`. -/
theorem satisfiesEstimateBound_succ_unmodified {Q : Set E} {L σ δ_next err_k : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀) {α : ℕ → ℝ} (hα : IsEstimateStepSeq α)
    {x y : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ} {k : ℕ} {z_k z_next : E}
    (hy_k : y k ∈ Q) (hz_k : IsModelMinimizer Q L σ d f α x gseq k z_k)
    (hRk : SatisfiesEstimateBound L σ d f α x y gseq k z_k err_k)
    (hx_next : x (k + 1) = stepTau α k • z_k + (1 - stepTau α k) • y k)
    (hg_next : IsApproxGradAt Q δ_next f' (x (k + 1)) (gseq (k + 1)))
    (hy_next : IsApproxProxStep Q L (x (k + 1)) (gseq (k + 1)) (y (k + 1)))
    (hz_next : IsModelMinimizer Q L σ d f α x gseq (k + 1) z_next) :
    SatisfiesEstimateBound L σ d f α x y gseq (k + 1) z_next
      ((1 - stepTau α k) * err_k + (1 + stepTau α k) * δ_next) := by
  obtain ⟨hw_mem, _, hmid⟩ := modelObj_succ_ge_intermediate hf hd hα hy_k hz_k hRk hx_next
    hg_next hz_next
  let w := stepTau α k • z_next + (1 - stepTau α k) • y k
  have hx_next_mem : x (k + 1) ∈ Q := by
    rw [hx_next]
    exact hf.convex hz_k.1 hy_k (hα.stepTau_nonneg k) (hα.one_sub_stepTau_nonneg k)
      (add_sub_cancel _ 1)
  have hprox : proxGradObj L (x (k + 1)) (gseq (k + 1)) (y (k + 1)) ≤
      proxGradObj L (x (k + 1)) (gseq (k + 1)) w := hy_next.le_of_mem hw_mem
  rw [proxGradObj_def, proxGradObj_def] at hprox
  have herr_y := hg_next.neg_sub_le hy_next.mem hx_next_mem
  have hdesc_y := hf.apply_le_add_deriv_add_quad hx_next_mem hy_next.mem
  have hlow : f (y (k + 1)) - f (x (k + 1)) - δ_next ≤
      (1 / 2) * L * ‖w - x (k + 1)‖ ^ 2 + gseq (k + 1) (w - x (k + 1)) := by
    linarith
  have hA1_pos := (hα.cumWeight_pos (k + 1)).le
  have hmul := mul_le_mul_of_nonneg_left hlow hA1_pos
  rw [satisfiesEstimateBound_def]
  linarith

/-- Under step-scaled oracle tolerances `δ₀ ≤ δ` and `δ_{k+1} ≤ τ_k * δ`, the unmodified algorithm
satisfies `SatisfiesEstimateBound ... k (z k) (2 * δ)` for all `k ≥ 0`. -/
theorem satisfiesEstimateBound_unmodified_stepScaled {Q : Set E} {L σ δ : ℝ} (hδ : 0 ≤ δ)
    {d f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀) {α : ℕ → ℝ} (hα : IsEstimateStepSeq α)
    {x y z : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ} {δseq : ℕ → ℝ}
    (hx0 : x 0 = x₀)
    (hx_succ : ∀ k, x (k + 1) = stepTau α k • z k + (1 - stepTau α k) • y k)
    (hδ0 : δseq 0 ≤ δ)
    (hδ_succ : ∀ k, δseq (k + 1) ≤ stepTau α k * δ)
    (hg : ∀ k, IsApproxGradAt Q (δseq k) f' (x k) (gseq k))
    (hy : ∀ k, IsApproxProxStep Q L (x k) (gseq k) (y k))
    (hz : ∀ k, IsModelMinimizer Q L σ d f α x gseq k (z k)) :
    ∀ k, SatisfiesEstimateBound L σ d f α x y gseq k (z k) (2 * δ) := by
  intro k
  induction k with
  | zero =>
    have h0 := satisfiesEstimateBound_zero hf hd hα.zero_pos hα.zero_le_one hx0 (hg 0) (hy 0) (hz 0)
    exact h0.mono hα (by linarith)
  | succ n ih =>
    have hstep := satisfiesEstimateBound_succ_unmodified hf hd hα (hy n).mem (hz n) ih (hx_succ n)
      (hg (n + 1)) (hy (n + 1)) (hz (n + 1))
    refine hstep.mono hα ?_
    have hτ_le := hα.stepTau_le_one n
    have h1τ_nn := hα.one_sub_stepTau_nonneg n
    have hδn := hδ_succ n
    have hδn_nn : 0 ≤ δseq (n + 1) := (hg (n + 1)).nonneg ⟨x₀, hd.center_mem⟩
    have h2 : (1 + stepTau α n) * δseq (n + 1) ≤ 2 * (stepTau α n * δ) := by
      have h12 : 1 + stepTau α n ≤ 2 := by linarith
      calc
        (1 + stepTau α n) * δseq (n + 1) ≤ 2 * δseq (n + 1) :=
            mul_le_mul_of_nonneg_right h12 hδn_nn
        _ ≤ 2 * (stepTau α n * δ) := by linarith
    linarith

/-! ### 6. Coupled Step, Constant-Precision Recurrence, and Accelerated Convergence -/

/-- Coupled approximate proximal-gradient step on `τ • Q + (1 - τ) • y_curr`, matching the
feasible set prior to relaxation in the estimate-sequence derivation. -/
def IsCoupledApproxProxStep (Q : Set E) (L τ : ℝ) (x_next y_curr : E)
    (g : E →L[ℝ] ℝ) (y_next : E) : Prop :=
  (∃ u ∈ Q, y_next = τ • u + (1 - τ) • y_curr) ∧
    ∀ u ∈ Q, proxGradObj L x_next g y_next ≤ proxGradObj L x_next g (τ • u + (1 - τ) • y_curr)

/-- Definitional equivalence for `IsCoupledApproxProxStep`. -/
lemma isCoupledApproxProxStep_def (Q : Set E) (L τ : ℝ) (x_next y_curr : E)
    (g : E →L[ℝ] ℝ) (y_next : E) :
    IsCoupledApproxProxStep Q L τ x_next y_curr g y_next ↔
      (∃ u ∈ Q, y_next = τ • u + (1 - τ) • y_curr) ∧
        ∀ u ∈ Q, proxGradObj L x_next g y_next ≤
          proxGradObj L x_next g (τ • u + (1 - τ) • y_curr) := by
  rw [IsCoupledApproxProxStep]

/-- Existence of a coupled approximate proximal-gradient step on any nonempty compact `Q`. -/
theorem exists_isCoupledApproxProxStep {Q : Set E} (hQ_ne : Q.Nonempty) (hQ_comp : IsCompact Q)
    (L τ : ℝ) (x_next y_curr : E) (g : E →L[ℝ] ℝ) :
    ∃ y_next, IsCoupledApproxProxStep Q L τ x_next y_curr g y_next := by
  let φ : E → ℝ := fun u ↦ proxGradObj L x_next g (τ • u + (1 - τ) • y_curr)
  have hcont : ContinuousOn φ Q := by
    have h1 : Continuous (fun u : E ↦ τ • u + (1 - τ) • y_curr) := by fun_prop
    exact (continuous_proxGradObj L x_next g).comp_continuousOn h1.continuousOn
  obtain ⟨u, hu, hmin⟩ := hQ_comp.exists_isMinOn hQ_ne hcont
  exact ⟨τ • u + (1 - τ) • y_curr, ⟨u, hu, rfl⟩, fun v hv ↦ hmin hv⟩

/-- **Exact constant-precision error recurrence for the coupled step**: under constant tolerance
`δ`, `(R_k)` with `err_k` implies `(R_{k+1})` with `(1 - τ_k) * err_k + 2 * τ_k * δ`. -/
theorem satisfiesEstimateBound_succ_coupled {Q : Set E} {L σ δ err_k : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀) {α : ℕ → ℝ} (hα : IsEstimateStepSeq α)
    {x y : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ} {k : ℕ} {z_k z_next : E}
    (hy_k : y k ∈ Q) (hz_k : IsModelMinimizer Q L σ d f α x gseq k z_k)
    (hRk : SatisfiesEstimateBound L σ d f α x y gseq k z_k err_k)
    (hx_next : x (k + 1) = stepTau α k • z_k + (1 - stepTau α k) • y k)
    (hg_next : IsApproxGradAt Q δ f' (x (k + 1)) (gseq (k + 1)))
    (hy_next : IsCoupledApproxProxStep Q L (stepTau α k) (x (k + 1)) (y k)
      (gseq (k + 1)) (y (k + 1)))
    (hz_next : IsModelMinimizer Q L σ d f α x gseq (k + 1) z_next) :
    SatisfiesEstimateBound L σ d f α x y gseq (k + 1) z_next
      ((1 - stepTau α k) * err_k + 2 * stepTau α k * δ) := by
  obtain ⟨_, _, hmid⟩ := modelObj_succ_ge_intermediate hf hd hα hy_k hz_k hRk hx_next
    hg_next hz_next
  obtain ⟨⟨u_opt, hu_opt, hy_eq⟩, hy_min⟩ := hy_next
  have hτ_nn := hα.stepTau_nonneg k
  have h1τ_nn := hα.one_sub_stepTau_nonneg k
  have hsum_τ : stepTau α k + (1 - stepTau α k) = 1 := add_sub_cancel _ 1
  have hx_next_mem : x (k + 1) ∈ Q := by
    rw [hx_next]
    exact hf.convex hz_k.1 hy_k hτ_nn h1τ_nn hsum_τ
  have hy_next_mem : y (k + 1) ∈ Q := by
    rw [hy_eq]
    exact hf.convex hu_opt hy_k hτ_nn h1τ_nn hsum_τ
  have hy_diff : y (k + 1) - x (k + 1) = stepTau α k • (u_opt - z_k) := by
    rw [hy_eq, hx_next]
    module
  have hprox := hy_min z_next hz_next.1
  rw [proxGradObj_def, proxGradObj_def] at hprox
  have herr_y : f' (x (k + 1)) (y (k + 1) - x (k + 1)) -
      gseq (k + 1) (y (k + 1) - x (k + 1)) ≤ stepTau α k * δ := by
    rw [hy_diff]
    have h := (neg_le_abs _).trans (hg_next.smul_sub_le hτ_nn hu_opt hz_k.1)
    have heq : -((gseq (k + 1) - f' (x (k + 1))) (stepTau α k • (u_opt - z_k))) =
        f' (x (k + 1)) (stepTau α k • (u_opt - z_k)) -
          gseq (k + 1) (stepTau α k • (u_opt - z_k)) := by simp; ring
    rw [heq] at h
    exact h
  have hdesc_y := hf.apply_le_add_deriv_add_quad hx_next_mem hy_next_mem
  have hlow : f (y (k + 1)) - f (x (k + 1)) - stepTau α k * δ ≤
      (1 / 2) * L * ‖(stepTau α k • z_next + (1 - stepTau α k) • y k) - x (k + 1)‖ ^ 2 +
        gseq (k + 1) ((stepTau α k • z_next + (1 - stepTau α k) • y k) - x (k + 1)) := by
    linarith
  have hA1_pos := (hα.cumWeight_pos (k + 1)).le
  have hmul := mul_le_mul_of_nonneg_left hlow hA1_pos
  rw [satisfiesEstimateBound_def]
  linarith

/-- Recursive error sequence `coupledErrorSeq α δ 0 = δ` and
`coupledErrorSeq α δ (k + 1) = (1 - τ_k) * coupledErrorSeq α δ k + 2 * τ_k * δ`. -/
def coupledErrorSeq (α : ℕ → ℝ) (δ : ℝ) : ℕ → ℝ
  | 0 => δ
  | k + 1 => (1 - stepTau α k) * coupledErrorSeq α δ k + 2 * stepTau α k * δ

/-- Initial error value `coupledErrorSeq α δ 0 = δ`. -/
@[simp]
lemma coupledErrorSeq_zero (α : ℕ → ℝ) (δ : ℝ) : coupledErrorSeq α δ 0 = δ := by
  rw [coupledErrorSeq]

/-- One-step recurrence for `coupledErrorSeq α δ (k + 1)`. -/
lemma coupledErrorSeq_succ (α : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    coupledErrorSeq α δ (k + 1) =
      (1 - stepTau α k) * coupledErrorSeq α δ k + 2 * stepTau α k * δ := by
  rw [coupledErrorSeq]

/-- Definitional unfolding of `coupledErrorSeq`. -/
lemma coupledErrorSeq_def (α : ℕ → ℝ) (δ : ℝ) (k : ℕ) :
    coupledErrorSeq α δ k = match k with
      | 0 => δ
      | n + 1 => (1 - stepTau α n) * coupledErrorSeq α δ n + 2 * stepTau α n * δ := by
  cases k with
  | zero => rw [coupledErrorSeq_zero]
  | succ n => rw [coupledErrorSeq_succ]

/-- Uniform bound `coupledErrorSeq α δ k ≤ 2 * δ` for all `k ≥ 0` when `0 ≤ δ`. -/
theorem coupledErrorSeq_le_two_mul {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) {δ : ℝ} (hδ : 0 ≤ δ)
    (k : ℕ) : coupledErrorSeq α δ k ≤ 2 * δ := by
  induction k with
  | zero =>
    rw [coupledErrorSeq_zero]
    linarith
  | succ n ih =>
    rw [coupledErrorSeq_succ]
    have h1τ := hα.one_sub_stepTau_nonneg n
    have hmul := mul_le_mul_of_nonneg_left ih h1τ
    linarith

/-- **General suboptimality bound from `(R_k)`**: whenever `SatisfiesEstimateBound ... k z err`
holds and all oracle calls up to step `k` have precision `δ`, for every `x_star ∈ Q`:
`f(y_k) - f(x_star) ≤ L * d(x_star) / (cumWeight α k * σ) + δ + err`. -/
theorem sub_opt_le_of_satisfiesEstimateBound {Q : Set E} {L σ δ err : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} (hf : HasConvexLipschitzGradOn Q L f f')
    {α : ℕ → ℝ} (hα : IsEstimateStepSeq α) {k : ℕ} {x y : ℕ → E}
    (hx : ∀ i ≤ k, x i ∈ Q) {gseq : ℕ → E →L[ℝ] ℝ}
    (hg : ∀ i ≤ k, IsApproxGradAt Q δ f' (x i) (gseq i))
    {z : E} (hz : IsModelMinimizer Q L σ d f α x gseq k z)
    (hRk : SatisfiesEstimateBound L σ d f α x y gseq k z err)
    {x_star : E} (hstar : x_star ∈ Q) :
    f (y k) - f x_star ≤ L * d x_star / (cumWeight α k * σ) + δ + err := by
  rw [satisfiesEstimateBound_def] at hRk
  have hψ := hz.modelObj_le_at_point hf hα.nonneg hx hg hstar
  have hA_pos := hα.cumWeight_pos k
  have hcomb : cumWeight α k * (f (y k) - f x_star) ≤
      (L / σ) * d x_star + cumWeight α k * (δ + err) := by linarith
  calc
    f (y k) - f x_star = (cumWeight α k * (f (y k) - f x_star)) / cumWeight α k := by
        field_simp [hA_pos.ne']
    _ ≤ ((L / σ) * d x_star + cumWeight α k * (δ + err)) / cumWeight α k :=
        div_le_div_of_nonneg_right hcomb hA_pos.le
    _ = L * d x_star / (cumWeight α k * σ) + δ + err := by
        rw [add_div, mul_div_cancel_left₀ _ hA_pos.ne']
        ring

/-- **Convergence bound for the coupled approximate-gradient scheme**:
under constant precision `δ` and any `IsEstimateStepSeq α`, for every `x_star ∈ Q` and `k ≥ 0`:
`f(y_k) - f(x_star) ≤ L * d(x_star) / (cumWeight α k * σ) + δ + coupledErrorSeq α δ k`
`≤ L * d(x_star) / (cumWeight α k * σ) + 3 * δ`. -/
theorem sub_opt_le_three_delta_coupled {Q : Set E} {L σ δ : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀) {α : ℕ → ℝ} (hα : IsEstimateStepSeq α)
    {x y z : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ}
    (hx0 : x 0 = x₀)
    (hx_succ : ∀ k, x (k + 1) = stepTau α k • z k + (1 - stepTau α k) • y k)
    (hg : ∀ k, IsApproxGradAt Q δ f' (x k) (gseq k))
    (hy0 : IsApproxProxStep Q L (x 0) (gseq 0) (y 0))
    (hy_succ : ∀ k, IsCoupledApproxProxStep Q L (stepTau α k) (x (k + 1)) (y k)
      (gseq (k + 1)) (y (k + 1)))
    (hz : ∀ k, IsModelMinimizer Q L σ d f α x gseq k (z k))
    {x_star : E} (hstar : x_star ∈ Q) (k : ℕ) :
    f (y k) - f x_star ≤
        L * d x_star / (cumWeight α k * σ) + δ + coupledErrorSeq α δ k ∧
      f (y k) - f x_star ≤ L * d x_star / (cumWeight α k * σ) + 3 * δ := by
  have hmem : ∀ n, x n ∈ Q ∧ y n ∈ Q ∧
      SatisfiesEstimateBound L σ d f α x y gseq n (z n) (coupledErrorSeq α δ n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx0 ▸ hd.center_mem, hy0.mem, ?_⟩
      rw [coupledErrorSeq_zero]
      exact satisfiesEstimateBound_zero hf hd hα.zero_pos hα.zero_le_one hx0 (hg 0) hy0 (hz 0)
    | succ m ih =>
      rcases ih with ⟨_, hym, hRm⟩
      have hτ_nn := hα.stepTau_nonneg m
      have h1τ_nn := hα.one_sub_stepTau_nonneg m
      have hsum_τ : stepTau α m + (1 - stepTau α m) = 1 := add_sub_cancel _ 1
      have hxm1 : x (m + 1) ∈ Q := by
        rw [hx_succ m]
        exact hf.convex (hz m).1 hym hτ_nn h1τ_nn hsum_τ
      obtain ⟨⟨u_opt, hu_opt, hyeq⟩, _⟩ := hy_succ m
      have hym1 : y (m + 1) ∈ Q := by
        rw [hyeq]
        exact hf.convex hu_opt hym hτ_nn h1τ_nn hsum_τ
      have hRm1 := satisfiesEstimateBound_succ_coupled hf hd hα hym (hz m) hRm (hx_succ m)
        (hg (m + 1)) (hy_succ m) (hz (m + 1))
      exact ⟨hxm1, hym1, hRm1⟩
  have hδ_nn : 0 ≤ δ := (hg 0).nonneg ⟨x₀, hd.center_mem⟩
  have h1 := sub_opt_le_of_satisfiesEstimateBound hf hα (fun i _ ↦ (hmem i).1) (fun i _ ↦ hg i)
    (hz k) (hmem k).2.2 hstar
  have h2 := coupledErrorSeq_le_two_mul hα hδ_nn k
  exact ⟨h1, by linarith⟩

/-- **Explicit `O(1 / √ε)` iteration complexity**: with `nesterovStepSeq` (`α_k = (k + 1) / 2`)
and `δ ≤ ε / 6` (`0 < ε`), whenever `√(8 * L * d(x_star) / (σ * ε)) ≤ k + 1`, the coupled
approximate-gradient iterate satisfies `f(y_k) - f(x_star) ≤ ε`. -/
theorem sub_opt_le_eps_of_nesterov_coupled {Q : Set E} {L σ δ ε : ℝ} (hε : 0 < ε)
    (hδ : δ ≤ ε / 6) {d f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {x₀ : E}
    (hf : HasConvexLipschitzGradOn Q L f f') (hd : IsProxFunctionOn Q σ d x₀)
    {x y z : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ}
    (hx0 : x 0 = x₀)
    (hx_succ : ∀ k, x (k + 1) =
      stepTau nesterovStepSeq k • z k + (1 - stepTau nesterovStepSeq k) • y k)
    (hg : ∀ k, IsApproxGradAt Q δ f' (x k) (gseq k))
    (hy0 : IsApproxProxStep Q L (x 0) (gseq 0) (y 0))
    (hy_succ : ∀ k, IsCoupledApproxProxStep Q L (stepTau nesterovStepSeq k) (x (k + 1)) (y k)
      (gseq (k + 1)) (y (k + 1)))
    (hz : ∀ k, IsModelMinimizer Q L σ d f nesterovStepSeq x gseq k (z k))
    {x_star : E} (hstar : x_star ∈ Q) {k : ℕ}
    (hk : Real.sqrt (8 * L * d x_star / (σ * ε)) ≤ (k : ℝ) + 1) :
    f (y k) - f x_star ≤ ε := by
  have hconv := (sub_opt_le_three_delta_coupled hf hd isEstimateStepSeq_nesterovStepSeq
    hx0 hx_succ hg hy0 hy_succ hz hstar k).2
  have hd_nn := hd.nonneg hstar
  have hσ_pos := hd.sigma_pos
  have hL_pos := hf.lip_pos
  have hsq : 8 * L * d x_star / (σ * ε) ≤ ((k : ℝ) + 1) ^ 2 := by
    have hrad_nn : 0 ≤ 8 * L * d x_star / (σ * ε) := by positivity
    calc
      8 * L * d x_star / (σ * ε) = Real.sqrt (8 * L * d x_star / (σ * ε)) ^ 2 :=
          (Real.sq_sqrt hrad_nn).symm
      _ ≤ ((k : ℝ) + 1) ^ 2 :=
          sq_le_sq' (by linarith [Real.sqrt_nonneg (8 * L * d x_star / (σ * ε))]) hk
  have hA_low := sq_div_four_le_cumWeight_nesterovStepSeq k
  have hA_pos := isEstimateStepSeq_nesterovStepSeq.cumWeight_pos k
  have hterm1 : L * d x_star / (cumWeight nesterovStepSeq k * σ) ≤ ε / 2 := by
    rw [div_le_iff₀ (mul_pos hA_pos hσ_pos)]
    have h1 : 8 * L * d x_star ≤ ((k : ℝ) + 1) ^ 2 * (σ * ε) :=
      (div_le_iff₀ (mul_pos hσ_pos hε)).mp hsq
    have h2 : ((k : ℝ) + 1) ^ 2 * σ * ε ≤ 4 * cumWeight nesterovStepSeq k * σ * ε := by
      have hmul1 := mul_le_mul_of_nonneg_right hA_low (mul_nonneg hσ_pos.le hε.le)
      linarith
    linarith
  linarith

/-- Suboptimality bound for the unmodified algorithm under step-scaled tolerances
`δ₀ ≤ δ` and `δ_{k+1} ≤ τ_k * δ`:
`f(y_k) - f(x_star) ≤ L * d(x_star) / (cumWeight α k * σ) + 3 * δ`. -/
theorem sub_opt_le_unmodified_stepScaled {Q : Set E} {L σ δ : ℝ} (hδ : 0 ≤ δ)
    {d f : E → ℝ} {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀) {α : ℕ → ℝ} (hα : IsEstimateStepSeq α)
    {x y z : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ} {δseq : ℕ → ℝ}
    (hx0 : x 0 = x₀)
    (hx_succ : ∀ k, x (k + 1) = stepTau α k • z k + (1 - stepTau α k) • y k)
    (hδ0 : δseq 0 ≤ δ)
    (hδ_succ : ∀ k, δseq (k + 1) ≤ stepTau α k * δ)
    (hg : ∀ k, IsApproxGradAt Q (δseq k) f' (x k) (gseq k))
    (hy : ∀ k, IsApproxProxStep Q L (x k) (gseq k) (y k))
    (hz : ∀ k, IsModelMinimizer Q L σ d f α x gseq k (z k))
    {x_star : E} (hstar : x_star ∈ Q) (k : ℕ) :
    f (y k) - f x_star ≤ L * d x_star / (cumWeight α k * σ) + 3 * δ := by
  have hRk := satisfiesEstimateBound_unmodified_stepScaled hδ hf hd hα hx0 hx_succ hδ0 hδ_succ
    hg hy hz k
  have hx_mem : ∀ i, x i ∈ Q := by
    intro i
    induction i with
    | zero => exact hx0 ▸ hd.center_mem
    | succ m _ =>
      rw [hx_succ m]
      exact hf.convex (hz m).1 (hy m).mem (hα.stepTau_nonneg m) (hα.one_sub_stepTau_nonneg m)
        (add_sub_cancel _ 1)
  have hg_unif : ∀ i ≤ k, IsApproxGradAt Q δ f' (x i) (gseq i) := by
    intro i _
    rw [isApproxGradAt_def]
    intro u hu v hv
    have hgi := (isApproxGradAt_def Q (δseq i) f' (x i) (gseq i)).mp (hg i) u hu v hv
    refine hgi.trans ?_
    cases i with
    | zero => exact hδ0
    | succ m =>
      exact (hδ_succ m).trans (mul_le_of_le_one_left hδ (hα.stepTau_le_one m))
  have hsub := sub_opt_le_of_satisfiesEstimateBound hf hα (fun i _ ↦ hx_mem i) hg_unif
    (hz k) hRk hstar
  linarith

/-- Full trajectory convergence bound for the unmodified algorithm under constant precision `δ`
and `nesterovStepSeq`:
`f(y_k) - f(x_star) ≤ 4 * L * d(x_star) / ((k + 1)(k + 2) σ) + ((k + 9) / 3) * δ`. -/
theorem sub_opt_le_unmodified_const_nesterov {Q : Set E} {L σ δ : ℝ} {d f : E → ℝ}
    {f' : E → E →L[ℝ] ℝ} {x₀ : E} (hf : HasConvexLipschitzGradOn Q L f f')
    (hd : IsProxFunctionOn Q σ d x₀)
    {x y z : ℕ → E} {gseq : ℕ → E →L[ℝ] ℝ}
    (hx0 : x 0 = x₀)
    (hx_succ : ∀ k, x (k + 1) =
      stepTau nesterovStepSeq k • z k + (1 - stepTau nesterovStepSeq k) • y k)
    (hg : ∀ k, IsApproxGradAt Q δ f' (x k) (gseq k))
    (hy : ∀ k, IsApproxProxStep Q L (x k) (gseq k) (y k))
    (hz : ∀ k, IsModelMinimizer Q L σ d f nesterovStepSeq x gseq k (z k))
    {x_star : E} (hstar : x_star ∈ Q) (k : ℕ) :
    f (y k) - f x_star ≤
      4 * L * d x_star / (((k : ℝ) + 1) * ((k : ℝ) + 2) * σ) + (((k : ℝ) + 9) / 3) * δ := by
  have hδ_nn : 0 ≤ δ := (hg 0).nonneg ⟨x₀, hd.center_mem⟩
  have hα := isEstimateStepSeq_nesterovStepSeq
  have hmem : ∀ n, x n ∈ Q ∧
      SatisfiesEstimateBound L σ d f nesterovStepSeq x y gseq n (z n)
        ((((n : ℝ) + 6) / 3) * δ) := by
    intro n
    induction n with
    | zero =>
      refine ⟨hx0 ▸ hd.center_mem, ?_⟩
      have h0 := satisfiesEstimateBound_zero hf hd hα.zero_pos hα.zero_le_one hx0 (hg 0) (hy 0)
        (hz 0)
      exact h0.mono hα (by norm_num; linarith)
    | succ m ih =>
      rcases ih with ⟨_, hRm⟩
      have hτ_nn := hα.stepTau_nonneg m
      have h1τ_nn := hα.one_sub_stepTau_nonneg m
      have hxm1 : x (m + 1) ∈ Q := by
        rw [hx_succ m]
        exact hf.convex (hz m).1 (hy m).mem hτ_nn h1τ_nn (add_sub_cancel _ 1)
      have hstep := satisfiesEstimateBound_succ_unmodified hf hd hα (hy m).mem (hz m) hRm
        (hx_succ m) (hg (m + 1)) (hy (m + 1)) (hz (m + 1))
      refine ⟨hxm1, hstep.mono hα ?_⟩
      rw [hα.one_sub_stepTau_eq m, stepTau_def, cumWeight_nesterovStepSeq,
        cumWeight_nesterovStepSeq, nesterovStepSeq_def]
      push_cast
      have hm2 : (m : ℝ) + 1 + 1 ≠ 0 := by positivity
      have hm3 : (m : ℝ) + 1 + 2 ≠ 0 := by positivity
      have hm2' : (m : ℝ) + 2 ≠ 0 := by positivity
      have heq : (((m : ℝ) + 1) * ((m : ℝ) + 2) / 4 /
            (((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 2) / 4)) * (((m : ℝ) + 6) / 3 * δ) +
          (1 + (((m : ℝ) + 1 + 1) / 2 /
            (((m : ℝ) + 1 + 1) * ((m : ℝ) + 1 + 2) / 4))) * δ =
          ((m : ℝ) + 1 + 6) / 3 * δ := by
        field_simp [hm2, hm3, hm2']
        ring
      exact heq.le
  have hsub := sub_opt_le_of_satisfiesEstimateBound hf hα (fun i _ ↦ (hmem i).1)
    (fun i _ ↦ hg i) (hz k) (hmem k).2 hstar
  have hA_eq : L * d x_star / (cumWeight nesterovStepSeq k * σ) =
      4 * L * d x_star / (((k : ℝ) + 1) * ((k : ℝ) + 2) * σ) := by
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    have hσ_ne := hd.sigma_pos.ne'
    rw [cumWeight_nesterovStepSeq]
    field_simp [hk1, hk2, hσ_ne]
  linarith

end NormedSpace

end PaperLib.Optimization
