module

public import PaperLib.NumericalAnalysis.Approximation.TikhonovDifferentiation

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Tikhonov Regularization for Numerical Differentiation and Lu--Wang Convergence Rates

Variational Tikhonov numerical differentiation on uniform grids in `IntervalH2 a b E` over a real
Hilbert space $E$, proving the quantitative convergence theory of Lu and Wang (*Frontiers of
Mathematics in China* 1(3), 354--367, 2006) under standard Lean axioms: uniform-grid estimator
`TikhonovDiff.minimizer` (optimality, uniqueness, equivariance, linearity), variational error
inequality under $\int_a^b f_3 = 0$, quantitative $O(h^2 + \delta^{2/3})$ $L^2$ and
$O((h^2 + \delta^{2/3})^{3/4})$ $L^\infty$ rates, affine recovery, and boundary-curvature sharpness.

## Main declarations

* `TikhonovDiff.objective`, `TikhonovDiff.minimizer`, `TikhonovDiff.luWangAlpha`,
  `TikhonovDiff.minimizer_bilin_eq`, `TikhonovDiff.eq_minimizer_of_bilin_eq`,
  `TikhonovDiff.objective_minimizer_le`, `TikhonovDiff.eq_minimizer_of_isMinOn`,
  `TikhonovDiff.minimizer_mapIsometry`, `TikhonovDiff.minimizer_add`, `TikhonovDiff.minimizer_smul`
* `TikhonovDiff.variational_error_le`, `TikhonovDiff.deriv1_l2_error_le_unconditional`,
  `TikhonovDiff.deriv1_l2_error_le_luWang`, `TikhonovDiff.deriv1_sup_error_le_luWang`
* `TikhonovDiff.minimizer_affine`, `TikhonovDiff.minimizer_affine_deriv1`,
  `TikhonovDiff.quadCounterexample`, `TikhonovDiff.minimizer_quadCounterexample_one_ne`,
  `TikhonovDiff.unbounded_deriv1_error_without_boundary_cond`
-/

public section
noncomputable section

open MeasureTheory Set Filter Topology intervalIntegral SmoothingSpline
open scoped InnerProductSpace ENNReal NNReal

namespace TikhonovDiff

/-! ### 1. Uniform-Grid Tikhonov Differentiation Estimator -/

section Estimator
variable {a b : ℝ} {n : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma unitWeightSum_eq (n : ℕ) :
    smoothingSplineWeightSum (fun _ : Fin (n + 1) ↦ (1 : ℝ)) = (n + 1 : ℝ) := by
  rw [smoothingSplineWeightSum_def, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    Nat.cast_add, Nat.cast_one]

/-- Uniform-grid Tikhonov regularization objective on `IntervalH2 a b E`. -/
def objective (a b : ℝ) {n : ℕ} (y : Fin (n + 1) → E) (α : ℝ) (s : IntervalH2 a b E) : ℝ :=
  smoothingSplineObjective a b (uniformGrid a b n) (fun _ ↦ 1) y α s

theorem objective_def (a b : ℝ) {n : ℕ} (y : Fin (n + 1) → E) (α : ℝ) (s : IntervalH2 a b E) :
    objective a b y α s =
      smoothingSplineObjective a b (uniformGrid a b n) (fun _ ↦ 1) y α s := by rfl

/-- Explicit sample-average expansion of `TikhonovDiff.objective`. -/
@[simp, grind =]
theorem objective_eq (a b : ℝ) {n : ℕ} (y : Fin (n + 1) → E) (α : ℝ) (s : IntervalH2 a b E) :
    objective a b y α s = (∑ i : Fin (n + 1), ‖y i - s.eval (uniformGrid a b n i)‖ ^ 2) /
      (n + 1 : ℝ) + α * ‖s.deriv2‖ ^ 2 := by
  simp [objective_def, smoothingSplineObjective_def, unitWeightSum_eq]

/-- Lu--Wang a priori regularization parameter `((1 / n)^2 + δ^(2/3))^2` on `[0, 1]`. -/
def luWangAlpha (n : ℕ) (δ : ℝ) : ℝ := ((1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)) ^ 2

theorem luWangAlpha_def (n : ℕ) (δ : ℝ) :
    luWangAlpha n δ = ((1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)) ^ 2 := by rfl

/-- Strict positivity of `luWangAlpha n δ` for `1 ≤ n` and `0 ≤ δ`. -/
theorem luWangAlpha_pos {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) : 0 < luWangAlpha n δ := by
  have : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have : 0 ≤ δ ^ (2 / 3 : ℝ) := Real.rpow_nonneg hδ _
  rw [luWangAlpha_def]; positivity

variable [CompleteSpace E]

/-- Unique global minimizer of `TikhonovDiff.objective` on `IntervalH2 a b E`. -/
def minimizer (hab : a < b) (hn : 1 ≤ n) (y : Fin (n + 1) → E) {α : ℝ} (hα : 0 < α) :
    IntervalH2 a b E :=
  smoothingSplineMinimizer hab.le (uniformGrid a b n) (uniformGrid_mem_Icc hab.le hn)
    (uniformGrid_exists_distinct hab hn) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) y hα

theorem minimizer_def (hab : a < b) (hn : 1 ≤ n) (y : Fin (n + 1) → E) {α : ℝ} (hα : 0 < α) :
    minimizer hab hn y hα = smoothingSplineMinimizer hab.le (uniformGrid a b n)
      (uniformGrid_mem_Icc hab.le hn) (uniformGrid_exists_distinct hab hn)
      (fun _ ↦ 1) (fun _ ↦ zero_lt_one) y hα := by rfl

/-- Euler--Lagrange variational optimality equation for `TikhonovDiff.minimizer`. -/
theorem minimizer_bilin_eq (hab : a < b) (hn : 1 ≤ n) (y : Fin (n + 1) → E) {α : ℝ} (hα : 0 < α)
    (v : IntervalH2 a b E) :
    (∑ i : Fin (n + 1), ⟪(minimizer hab hn y hα).eval (uniformGrid a b n i),
        v.eval (uniformGrid a b n i)⟫_ℝ) / (n + 1 : ℝ) +
      α * ⟪(minimizer hab hn y hα).deriv2, v.deriv2⟫_ℝ =
      (∑ i : Fin (n + 1), ⟪y i, v.eval (uniformGrid a b n i)⟫_ℝ) / (n + 1 : ℝ) := by
  simpa only [minimizer_def, smoothingSplineBilin_apply, smoothingSplineLinear_apply,
    unitWeightSum_eq, one_mul] using smoothingSplineBilin_minimizer hab.le (uniformGrid a b n)
      (uniformGrid_mem_Icc hab.le hn) (uniformGrid_exists_distinct hab hn)
      (fun _ ↦ 1) (fun _ ↦ zero_lt_one) y hα v

/-- Uniqueness of the Euler--Lagrange variational characterization for `TikhonovDiff.minimizer`. -/
theorem eq_minimizer_of_bilin_eq (hab : a < b) (hn : 1 ≤ n) (y : Fin (n + 1) → E) {α : ℝ}
    (hα : 0 < α) {u : IntervalH2 a b E} (hu : ∀ v : IntervalH2 a b E,
      (∑ i : Fin (n + 1), ⟪u.eval (uniformGrid a b n i), v.eval (uniformGrid a b n i)⟫_ℝ) /
          (n + 1 : ℝ) + α * ⟪u.deriv2, v.deriv2⟫_ℝ =
        (∑ i : Fin (n + 1), ⟪y i, v.eval (uniformGrid a b n i)⟫_ℝ) / (n + 1 : ℝ)) :
    u = minimizer hab hn y hα := by
  let μ := uniformGrid a b n; have hμ := uniformGrid_mem_Icc hab.le hn
  obtain ⟨c, hc_pos, hcoerc⟩ := isCoercive_smoothingSplineBilin (E := E) hab.le μ hμ
    (uniformGrid_exists_distinct hab hn) (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hα
  set d := u - minimizer hab hn y hα
  have hB0 : smoothingSplineBilin hab.le μ hμ (fun _ ↦ 1) α d d = 0 := by
    have h1 := hu d; have h2 := minimizer_bilin_eq hab hn y hα d
    rw [smoothingSplineBilin_self, unitWeightSum_eq]
    have hsub_ev (i : Fin (n + 1)) : 1 * ‖d.eval (μ i)‖ ^ 2 =
        ⟪u.eval (μ i), d.eval (μ i)⟫_ℝ - ⟪(minimizer hab hn y hα).eval (μ i), d.eval (μ i)⟫_ℝ := by
      rw [one_mul, ← real_inner_self_eq_norm_sq, ← inner_sub_left,
        ← IntervalH2.eval_sub hab.le u (minimizer hab hn y hα) (hμ i)]
    have hsub_d2 : ‖d.deriv2‖ ^ 2 =
        ⟪u.deriv2, d.deriv2⟫_ℝ - ⟪(minimizer hab hn y hα).deriv2, d.deriv2⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_sub_left, ← IntervalH2.sub_deriv2]
    simp_rw [hsub_ev, Finset.sum_sub_distrib, sub_div, hsub_d2]; linarith
  exact sub_eq_zero.mp <| norm_eq_zero.mp <| sq_eq_zero_iff.mp <|
    le_antisymm (nonpos_of_mul_nonpos_right (by linarith [hcoerc d]) hc_pos) (sq_nonneg _)

/-- Global optimality of `TikhonovDiff.minimizer` for `TikhonovDiff.objective`. -/
theorem objective_minimizer_le (hab : a < b) (hn : 1 ≤ n) (y : Fin (n + 1) → E) {α : ℝ}
    (hα : 0 < α) (s : IntervalH2 a b E) :
    objective a b y α (minimizer hab hn y hα) ≤ objective a b y α s := by
  rw [objective_def, objective_def, minimizer_def]
  exact smoothingSplineObjective_minimizer_le hab.le (uniformGrid a b n)
    (uniformGrid_mem_Icc hab.le hn) (uniformGrid_exists_distinct hab hn)
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) y hα s

/-- Any global minimizer of `TikhonovDiff.objective` equals `TikhonovDiff.minimizer`. -/
theorem eq_minimizer_of_isMinOn (hab : a < b) (hn : 1 ≤ n) (y : Fin (n + 1) → E) {α : ℝ}
    (hα : 0 < α) {s : IntervalH2 a b E} (hs : IsMinOn (objective a b y α) Set.univ s) :
    s = minimizer hab hn y hα := by
  rw [minimizer_def]
  exact eq_smoothingSplineMinimizer_of_isMinOn hab.le (uniformGrid a b n)
    (uniformGrid_mem_Icc hab.le hn) (uniformGrid_exists_distinct hab hn)
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) y hα fun t ht ↦ by simpa only [← objective_def] using hs ht

/-- Linear-isometry equivariance of `TikhonovDiff.minimizer`. -/
theorem minimizer_mapIsometry {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] (hab : a < b) (hn : 1 ≤ n) (y : Fin (n + 1) → E) {α : ℝ} (hα : 0 < α)
    (Q : E ≃ₗᵢ[ℝ] F) :
    IntervalH2.mapIsometry Q (minimizer hab hn y hα) = minimizer hab hn (Q ∘ y) hα := by
  rw [minimizer_def, minimizer_def]
  exact smoothingSplineMinimizer_map_isometry hab.le (uniformGrid a b n)
    (uniformGrid_mem_Icc hab.le hn) (uniformGrid_exists_distinct hab hn)
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) y hα Q

/-- Additivity of `TikhonovDiff.minimizer` with respect to the sample vector `y`. -/
theorem minimizer_add (hab : a < b) (hn : 1 ≤ n) (y₁ y₂ : Fin (n + 1) → E) {α : ℝ} (hα : 0 < α) :
    minimizer hab hn (y₁ + y₂) hα = minimizer hab hn y₁ hα + minimizer hab hn y₂ hα := by
  symm; refine eq_minimizer_of_bilin_eq hab hn (y₁ + y₂) hα fun v ↦ ?_
  have h1 := minimizer_bilin_eq hab hn y₁ hα v; have h2 := minimizer_bilin_eq hab hn y₂ hα v
  have hev (i : Fin (n + 1)) :
      ⟪(minimizer hab hn y₁ hα + minimizer hab hn y₂ hα).eval (uniformGrid a b n i),
        v.eval (uniformGrid a b n i)⟫_ℝ =
      ⟪(minimizer hab hn y₁ hα).eval (uniformGrid a b n i), v.eval (uniformGrid a b n i)⟫_ℝ +
      ⟪(minimizer hab hn y₂ hα).eval (uniformGrid a b n i), v.eval (uniformGrid a b n i)⟫_ℝ := by
    rw [IntervalH2.eval_add hab.le _ _ (uniformGrid_mem_Icc hab.le hn i), inner_add_left]
  simp_rw [hev, Finset.sum_add_distrib, add_div, IntervalH2.add_deriv2, inner_add_left,
    Pi.add_apply, inner_add_left, Finset.sum_add_distrib, add_div]; linarith

/-- Scalar-multiplication homogeneity of `TikhonovDiff.minimizer` in the sample vector `y`. -/
theorem minimizer_smul (hab : a < b) (hn : 1 ≤ n) (c : ℝ) (y : Fin (n + 1) → E) {α : ℝ}
    (hα : 0 < α) : minimizer hab hn (c • y) hα = c • minimizer hab hn y hα := by
  symm; refine eq_minimizer_of_bilin_eq hab hn (c • y) hα fun v ↦ ?_
  have h1 := congrArg (c * ·) (minimizer_bilin_eq hab hn y hα v); change c * _ = c * _ at h1
  have hev (i : Fin (n + 1)) :
      ⟪(c • minimizer hab hn y hα).eval (uniformGrid a b n i), v.eval (uniformGrid a b n i)⟫_ℝ =
      c * ⟪(minimizer hab hn y hα).eval (uniformGrid a b n i), v.eval (uniformGrid a b n i)⟫_ℝ := by
    rw [IntervalH2.eval_smul c _ (uniformGrid_mem_Icc hab.le hn i), real_inner_smul_left]
  have hy (i : Fin (n + 1)) : ⟪(c • y) i, v.eval (uniformGrid a b n i)⟫_ℝ =
      c * ⟪y i, v.eval (uniformGrid a b n i)⟫_ℝ := by rw [Pi.smul_apply, real_inner_smul_left]
  simp_rw [hev, ← Finset.mul_sum, IntervalH2.smul_deriv2, real_inner_smul_left, hy,
    ← Finset.mul_sum]
  rw [mul_add] at h1; rw [mul_div_assoc, mul_left_comm α c, mul_div_assoc]; exact h1
end Estimator

/-! ### 2. Variational Error Inequality under Homogeneous Boundary Curvature -/

section VariationalError
private lemma finiteMeasure_Ioc_local (a b : ℝ) : IsFiniteMeasure (volume.restrict (Ioc a b)) :=
  ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_inner_deriv1_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hab : a ≤ b) (f3 : Lp E 2 (volume.restrict (Ioc a b)))
    (g : IntervalH2 a b E) :
    ∫ t in Ioc a b, ⟪f3 t, g.deriv1 t⟫_ℝ ≤ ‖f3‖ * Real.sqrt (∫ t in Ioc a b, ‖g.deriv1 t‖ ^ 2) := by
  have := finiteMeasure_Ioc_local a b
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (g.continuousOn_deriv1 hab)
  have hg1 : MemLp g.deriv1 2 (volume.restrict (Ioc a b)) := MemLp.of_bound
    (((g.continuousOn_deriv1 hab).aestronglyMeasurable measurableSet_Icc).mono_set
      Ioc_subset_Icc_self) C ((ae_restrict_mem measurableSet_Ioc).mono fun t ht ↦
        hC t (Ioc_subset_Icc_self ht))
  have hinner : ∫ t in Ioc a b, ⟪f3 t, g.deriv1 t⟫_ℝ = ⟪f3, hg1.toLp g.deriv1⟫_ℝ := by
    rw [L2.inner_def]
    exact MeasureTheory.integral_congr_ae (hg1.coeFn_toLp.mono fun t ht ↦ by dsimp; rw [ht])
  have hnsq : ‖hg1.toLp g.deriv1‖ ^ 2 = ∫ t in Ioc a b, ‖g.deriv1 t‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact MeasureTheory.integral_congr_ae (hg1.coeFn_toLp.mono fun t ht ↦ by
      dsimp; rw [ht, real_inner_self_eq_norm_sq])
  rw [hinner, ← hnsq, Real.sqrt_sq (norm_nonneg _)]; exact real_inner_le_norm f3 (hg1.toLp g.deriv1)

/-- **Lu--Wang variational error inequality under homogeneous boundary curvature**:
if `∫ s in a..b, f3 s = 0`, `f.deriv2 t = ∫ s in a..t, f3 s` a.e., and
`‖y i - f.eval (uniformGrid a b n i)‖ ≤ δ`, then `g = minimizer hab hn y hα - f` satisfies
`(1 / (2 * (n + 1))) * ∑ i, ‖g.eval (uniformGrid a b n i)‖^2 + α * ‖g.deriv2‖^2 ≤
  (1 / 2) * δ^2 + α * ‖f3‖ * √(∫ t in Ioc a b, ‖g.deriv1 t‖^2)`. -/
theorem variational_error_le {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {y : Fin (n + 1) → E} {δ α : ℝ}
    (hα : 0 < α) (f : IntervalH2 a b E)
    (hy : ∀ i : Fin (n + 1), ‖y i - f.eval (uniformGrid a b n i)‖ ≤ δ)
    {f3 : Lp E 2 (volume.restrict (Ioc a b))} (hbc : ∫ s in a..b, f3 s = 0)
    (hf2 : ∀ᵐ t ∂(volume.restrict (Ioc a b)), f.deriv2 t = ∫ s in a..t, f3 s) :
    (1 / (2 * (n + 1 : ℝ))) *
        ∑ i : Fin (n + 1), ‖(minimizer hab hn y hα - f).eval (uniformGrid a b n i)‖ ^ 2 +
      α * ‖(minimizer hab hn y hα - f).deriv2‖ ^ 2 ≤ (1 / 2) * δ ^ 2 +
        α * ‖f3‖ * Real.sqrt (∫ t in Ioc a b, ‖(minimizer hab hn y hα - f).deriv1 t‖ ^ 2) := by
  set g := minimizer hab hn y hα - f; set μ := uniformGrid a b n
  have hμ := uniformGrid_mem_Icc hab.le hn; have hn1_pos : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hvar := minimizer_bilin_eq hab hn y hα g
  have hrearr : (∑ i : Fin (n + 1), ‖g.eval (μ i)‖ ^ 2) / (n + 1 : ℝ) + α * ‖g.deriv2‖ ^ 2 =
      (∑ i : Fin (n + 1), ⟪y i - f.eval (μ i), g.eval (μ i)⟫_ℝ) / (n + 1 : ℝ) -
        α * ⟪f.deriv2, g.deriv2⟫_ℝ := by
    have hev (i : Fin (n + 1)) :
        ⟪(minimizer hab hn y hα).eval (uniformGrid a b n i), g.eval (uniformGrid a b n i)⟫_ℝ =
          ⟪f.eval (μ i), g.eval (μ i)⟫_ℝ + ‖g.eval (μ i)‖ ^ 2 := by
      have hsub : g.eval (μ i) = (minimizer hab hn y hα).eval (μ i) - f.eval (μ i) :=
        IntervalH2.eval_sub hab.le (minimizer hab hn y hα) f (hμ i)
      change ⟪(minimizer hab hn y hα).eval (μ i), g.eval (μ i)⟫_ℝ = _
      rw [show (minimizer hab hn y hα).eval (μ i) = f.eval (μ i) + g.eval (μ i) by
        rw [hsub]; abel, inner_add_left, real_inner_self_eq_norm_sq]
    have hd2 : ⟪(minimizer hab hn y hα).deriv2, g.deriv2⟫_ℝ =
        ⟪f.deriv2, g.deriv2⟫_ℝ + ‖g.deriv2‖ ^ 2 := by
      rw [show (minimizer hab hn y hα).deriv2 = f.deriv2 + g.deriv2 by
        dsimp only [g]; rw [IntervalH2.sub_deriv2]; abel, inner_add_left,
        real_inner_self_eq_norm_sq]
    change _ = (∑ i : Fin (n + 1), ⟪y i, g.eval (μ i)⟫_ℝ) / (n + 1 : ℝ) at hvar
    simp_rw [hev, Finset.sum_add_distrib, add_div, hd2] at hvar
    simp_rw [inner_sub_left, Finset.sum_sub_distrib, sub_div]; linarith
  have hdata_sum : (∑ i : Fin (n + 1), ⟪y i - f.eval (μ i), g.eval (μ i)⟫_ℝ) / (n + 1 : ℝ) ≤
      (1 / 2) * δ ^ 2 + (1 / (2 * (n + 1 : ℝ))) * ∑ i : Fin (n + 1), ‖g.eval (μ i)‖ ^ 2 := by
    have hsum : ∑ i : Fin (n + 1), ⟪y i - f.eval (μ i), g.eval (μ i)⟫_ℝ ≤
        ∑ i : Fin (n + 1), ((1 / 2) * δ ^ 2 + (1 / 2) * ‖g.eval (μ i)‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ by
        linarith [norm_sub_sq_real (y i - f.eval (μ i)) (g.eval (μ i)),
          sq_nonneg ‖(y i - f.eval (μ i)) - g.eval (μ i)‖,
          pow_le_pow_left₀ (norm_nonneg _) (hy i) 2]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hn1_pos.le
    rw [show ((n + 1 : ℕ) : ℝ) = (n + 1 : ℝ) by push_cast; ring] at hdiv
    exact hdiv.trans_eq (by field_simp [hn1_pos.ne'])
  have hibp : -(α * ⟪f.deriv2, g.deriv2⟫_ℝ) ≤
      α * ‖f3‖ * Real.sqrt (∫ t in Ioc a b, ‖g.deriv1 t‖ ^ 2) := by
    rw [IntervalH2.inner_deriv2_eq_neg_inner_deriv1 hab hbc f g hf2, mul_neg, neg_neg, mul_assoc]
    exact mul_le_mul_of_nonneg_left (integral_inner_deriv1_le hab.le f3 g) hα.le
  linarith [show (∑ i : Fin (n + 1), ‖g.eval (μ i)‖ ^ 2) / (n + 1 : ℝ) -
      (1 / (2 * (n + 1 : ℝ))) * ∑ i : Fin (n + 1), ‖g.eval (μ i)‖ ^ 2 =
      (1 / (2 * (n + 1 : ℝ))) * ∑ i : Fin (n + 1), ‖g.eval (μ i)‖ ^ 2 by
    field_simp [hn1_pos.ne']; ring]
end VariationalError

/-! ### 3. Quantitative Lu--Wang $L^2$ and $L^\infty$ First-Derivative Convergence Rates -/

section ConvergenceRates
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma rpow_two_thirds_cubed {δ : ℝ} (hδ : 0 ≤ δ) : (δ ^ (2 / 3 : ℝ)) ^ 3 = δ ^ 2 := by
  rcases eq_or_lt_of_le hδ with rfl | hδ_pos
  · rw [Real.zero_rpow (by positivity)]; norm_num
  · rw [← Real.rpow_natCast (δ ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul hδ]; norm_num

private lemma self_le_rpow_two_thirds {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    δ ≤ δ ^ (2 / 3 : ℝ) := by
  rcases eq_or_lt_of_le hδ0 with rfl | hδ_pos
  · rw [Real.zero_rpow (by positivity)]
  · simpa using Real.rpow_le_rpow_of_exponent_ge hδ_pos hδ1 (by norm_num : (2 / 3 : ℝ) ≤ 1)

private lemma sos_quartic (p q z : ℝ) :
    120 * p ^ 3 * q * z ≤ (1 / 4) * z ^ 4 + 1296 * p ^ 4 + 100 * p ^ 4 * q ^ 2 := by
  nlinarith [sq_nonneg (10 * p ^ 2 * q - 6 * p * z), sq_nonneg ((1 / 2) * z ^ 2 - 36 * p ^ 2)]

private lemma cross_sq_bound {δ K1 R M : ℝ} (hδ : 0 ≤ δ) (hK1 : 0 ≤ K1) (hR : 0 ≤ R)
    (hM : 0 ≤ M) : 640 * δ ^ 2 + 2 * K1 ^ 2 + 2812 * R ^ 2 + 100 * M ^ 2 * R ^ 2 ≤
      (26 * δ + 2 * K1 + 54 * R + 10 * M * R) ^ 2 := by
  nlinarith [mul_nonneg hδ hK1, mul_nonneg hδ hR, mul_nonneg hδ (mul_nonneg hM hR),
    mul_nonneg hK1 hR, mul_nonneg hK1 (mul_nonneg hM hR), mul_nonneg hR (mul_nonneg hM hR)]

private lemma real_self_bounding {h δ rδ M E0 E1 E2 S : ℝ}
    (hh : 0 < h) (hδ : 0 ≤ δ) (hrδ : 0 ≤ rδ) (hδ2 : δ ^ 2 = rδ ^ 3)
    (hM : 0 ≤ M) (hE0 : 0 ≤ E0) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hS : 0 ≤ S)
    (hvar : (1 / 2) * S + (h ^ 2 + rδ) ^ 2 * E2 ^ 2 ≤ (1 / 2) * δ ^ 2 + (h ^ 2 + rδ) ^ 2 * M * E1)
    (hgrid : E0 ^ 2 ≤ 4 * S + h ^ 4 / 8 * E2 ^ 2) (hgn : E1 ^ 2 ≤ 20 * E0 * E2 + 64 * E0 ^ 2) :
    let R := h ^ 2 + rδ
    E2 ^ 2 ≤ (1 / 2) * rδ + M * E1 ∧ E1 ≤ 26 * δ + (54 + 130 * M) * R + 1152 * M * R ^ 2 := by
  intro R; have hR_def : h ^ 2 + rδ = R := rfl; rw [hR_def] at hvar
  have hR_pos : 0 < R := by rw [← hR_def]; positivity
  have hrδ_le_R : rδ ≤ R := by rw [← hR_def]; linarith [sq_nonneg h]
  have hh4_le : h ^ 4 ≤ R ^ 2 :=
    by simpa only [← pow_mul] using pow_le_pow_left₀ (sq_nonneg h) (by linarith : h ^ 2 ≤ R) 2
  have hδ2_le : δ ^ 2 ≤ rδ * R ^ 2 := by
    rw [hδ2, show rδ ^ 3 = rδ * rδ ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrδ hrδ_le_R 2) hrδ
  have hE2_sq : E2 ^ 2 ≤ (1 / 2) * rδ + M * E1 :=
    le_of_mul_le_mul_left (by linarith : R ^ 2 * E2 ^ 2 ≤ R ^ 2 * ((1 / 2) * rδ + M * E1))
      (sq_pos_of_pos hR_pos)
  have hS_le : S ≤ δ ^ 2 + 2 * (R ^ 2 * M * E1) := by
    linarith [mul_nonneg (sq_nonneg R) (sq_nonneg E2)]
  have hE0_sq : E0 ^ 2 ≤ 5 * δ ^ 2 + 9 * R ^ 2 * M * E1 := by
    linarith [mul_le_mul_of_nonneg_right hh4_le (sq_nonneg E2), sq_nonneg δ,
      show 0 ≤ R ^ 2 * M * E1 by positivity,
      show h ^ 4 / 8 * E2 ^ 2 = (1 / 8) * (h ^ 4 * E2 ^ 2) by ring,
      show 9 * R ^ 2 * M * E1 = 9 * (R ^ 2 * M * E1) by ring]
  set q := Real.sqrt M; set z := Real.sqrt E1; set p := Real.sqrt R
  have hq_sq : q ^ 2 = M := Real.sq_sqrt hM; have hz_sq : z ^ 2 = E1 := Real.sq_sqrt hE1
  have hp_sq : p ^ 2 = R := Real.sq_sqrt hR_pos.le
  have hp6 : (p ^ 3) ^ 2 = R ^ 3 := by rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, hp_sq]
  have hE0_le : E0 ≤ 3 * δ + 3 * R * q * z := (sq_le_sq₀ hE0 (by positivity)).mp <| by
    have : (3 * R * q * z) ^ 2 = 9 * R ^ 2 * M * E1 := by
      rw [show (3 * R * q * z) ^ 2 = 9 * R ^ 2 * q ^ 2 * z ^ 2 by ring, hq_sq, hz_sq]
    linarith [sq_nonneg δ, show 0 ≤ δ * (R * q * z) by positivity,
      show (3 * δ + 3 * R * q * z) ^ 2 = 9 * δ ^ 2 + 18 * (δ * (R * q * z)) +
        (3 * R * q * z) ^ 2 by ring]
  have hE2_le : E2 ≤ Real.sqrt rδ + q * z := (sq_le_sq₀ hE2 (by positivity)).mp <| by
    have : (q * z) ^ 2 = M * E1 := by rw [mul_pow, hq_sq, hz_sq]
    linarith [Real.sq_sqrt hrδ, show 0 ≤ Real.sqrt rδ * (q * z) by positivity,
      show (Real.sqrt rδ + q * z) ^ 2 =
        (Real.sqrt rδ) ^ 2 + 2 * (Real.sqrt rδ * (q * z)) + (q * z) ^ 2 by ring]
  have hδ_rδ : δ * Real.sqrt rδ = rδ ^ 2 :=
    (sq_eq_sq₀ (by positivity) (sq_nonneg rδ)).mp (by rw [mul_pow, Real.sq_sqrt hrδ, hδ2]; ring)
  have hδq_le : δ * q ≤ p ^ 3 * q := (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
    rw [mul_pow, mul_pow, hp6, hδ2]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hrδ hrδ_le_R 3) (sq_nonneg q)
  have hRqr_le : R * q * Real.sqrt rδ ≤ p ^ 3 * q :=
    (sq_le_sq₀ (by positivity) (by positivity)).mp <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt hrδ, mul_pow, hp6, show R ^ 2 * q ^ 2 * rδ =
        (R ^ 2 * rδ) * q ^ 2 by ring, pow_succ R 2]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrδ_le_R (sq_nonneg R))
        (sq_nonneg q)
  have hprod : E0 * E2 ≤
      3 * rδ ^ 2 + 3 * R * M * E1 + 3 * (δ * q + R * q * Real.sqrt rδ) * z :=
    (mul_le_mul hE0_le hE2_le hE2 (by positivity)).trans_eq <| by
      rw [show (3 * δ + 3 * R * q * z) * (Real.sqrt rδ + q * z) = 3 * (δ * Real.sqrt rδ) +
        3 * R * q ^ 2 * z ^ 2 + 3 * (δ * q + R * q * Real.sqrt rδ) * z by ring,
        hδ_rδ, hq_sq, hz_sq]
  have hyoung_z : 60 * (δ * q + R * q * Real.sqrt rδ) * z ≤
      (1 / 4) * E1 ^ 2 + (1296 + 100 * M) * R ^ 2 := by
    have hsos := sos_quartic p q z
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, show p ^ 4 = (p ^ 2) ^ 2 by ring,
      hz_sq, hp_sq, hq_sq] at hsos
    linarith [mul_le_mul_of_nonneg_right
      (by linarith : 60 * (δ * q + R * q * Real.sqrt rδ) ≤ 120 * p ^ 3 * q) (Real.sqrt_nonneg E1)]
  set K1 := (576 * R ^ 2 + 60 * R) * M; have hK1_nn : 0 ≤ K1 := by positivity
  have hE1_sq : E1 ^ 2 ≤ 640 * δ ^ 2 + 2 * K1 ^ 2 + 2812 * R ^ 2 + 100 * M ^ 2 * R ^ 2 := by
    linarith [pow_le_pow_left₀ hrδ hrδ_le_R 2, sq_nonneg (K1 - (1 / 2) * E1),
      show (K1 - (1 / 2) * E1) ^ 2 = K1 ^ 2 - K1 * E1 + (1 / 4) * E1 ^ 2 by ring,
      mul_nonneg (sq_nonneg (1 - M)) (sq_nonneg R),
      show (1 - M) ^ 2 * R ^ 2 = R ^ 2 - 2 * M * R ^ 2 + M ^ 2 * R ^ 2 by ring,
      show 576 * R ^ 2 * M * E1 + 60 * R * M * E1 = K1 * E1 by dsimp [K1]; ring]
  have hlin : E1 ≤ 26 * δ + 2 * K1 + 54 * R + 10 * M * R := (sq_le_sq₀ hE1 (by positivity)).mp
    (hE1_sq.trans (cross_sq_bound hδ hK1_nn hR_pos.le hM))
  exact ⟨hE2_sq, by dsimp [K1] at hlin; linarith⟩

private lemma core_deriv1_deriv2_bounds {n : ℕ} (hn : 1 ≤ n) {y : Fin (n + 1) → E} {δ : ℝ}
    (hδ : 0 ≤ δ) (f : IntervalH2 0 1 E)
    (hy : ∀ i : Fin (n + 1), ‖y i - f.eval (uniformGrid 0 1 n i)‖ ≤ δ)
    {f3 : Lp E 2 (volume.restrict (Ioc 0 1))} (hbc : ∫ s in (0 : ℝ)..1, f3 s = 0)
    (hf2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), f.deriv2 t = ∫ s in (0 : ℝ)..t, f3 s) :
    let g := minimizer zero_lt_one hn y (luWangAlpha_pos hn hδ) - f
    let R := (1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)
    let E1 := Real.sqrt (∫ t in Ioc 0 1, ‖g.deriv1 t‖ ^ 2)
    ‖g.deriv2‖ ^ 2 ≤ (1 / 2) * δ ^ (2 / 3 : ℝ) + ‖f3‖ * E1 ∧
      E1 ≤ 26 * δ + (54 + 130 * ‖f3‖) * R + 1152 * ‖f3‖ * R ^ 2 := by
  intro g R E1; have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hI0_nn : 0 ≤ ∫ t in Ioc 0 1, ‖g.eval t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hI1_nn : 0 ≤ ∫ t in Ioc 0 1, ‖g.deriv1 t‖ ^ 2 :=
    setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _
  have hvar := variational_error_le zero_lt_one hn (luWangAlpha_pos hn hδ) f hy hbc hf2
  have hα1 : luWangAlpha n δ * ‖g.deriv2‖ ^ 2 = R ^ 2 * ‖g.deriv2‖ ^ 2 := by rw [luWangAlpha_def]
  have hα2 : luWangAlpha n δ * ‖f3‖ * E1 = R ^ 2 * ‖f3‖ * E1 := by rw [luWangAlpha_def]
  have hS_eq : (1 / (2 * (n + 1 : ℝ))) * ∑ i : Fin (n + 1), ‖g.eval (uniformGrid 0 1 n i)‖ ^ 2 =
      (1 / 2) * ((∑ i : Fin (n + 1), ‖g.eval (uniformGrid 0 1 n i)‖ ^ 2) / (n + 1 : ℝ)) := by
    field_simp [show (n + 1 : ℝ) ≠ 0 by positivity]
  have hgrid := g.integral_eval_sq_le_uniformGrid zero_lt_one hn
  rw [sub_zero, mul_one, ← Real.sq_sqrt hI0_nn] at hgrid
  have hgn := g.integral_deriv1_sq_le zero_lt_one
  rw [sub_zero, one_pow, div_one, ← Real.sq_sqrt hI0_nn, ← Real.sq_sqrt hI1_nn,
    Real.sqrt_sq (Real.sqrt_nonneg _)] at hgn
  refine real_self_bounding (h := 1 / (n : ℝ)) (rδ := δ ^ (2 / 3 : ℝ))
    (by positivity) hδ (Real.rpow_nonneg hδ _) (rpow_two_thirds_cubed hδ).symm
    (norm_nonneg f3) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (norm_nonneg _)
    (div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)) ?_ hgrid hgn
  dsimp only [g, R, E1] at hα1 hα2 hS_eq ⊢; linarith

/-- **Unconditional $L^2$ first-derivative error bound on `[0, 1]`** for all `1 ≤ n` and `δ ≥ 0`. -/
theorem deriv1_l2_error_le_unconditional {n : ℕ} (hn : 1 ≤ n) {y : Fin (n + 1) → E} {δ : ℝ}
    (hδ : 0 ≤ δ) (f : IntervalH2 0 1 E)
    (hy : ∀ i : Fin (n + 1), ‖y i - f.eval (uniformGrid 0 1 n i)‖ ≤ δ)
    {f3 : Lp E 2 (volume.restrict (Ioc 0 1))} (hbc : ∫ s in (0 : ℝ)..1, f3 s = 0)
    (hf2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), f.deriv2 t = ∫ s in (0 : ℝ)..t, f3 s) :
    let R := (1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)
    Real.sqrt (∫ t in Ioc 0 1,
        ‖(minimizer zero_lt_one hn y (luWangAlpha_pos hn hδ) - f).deriv1 t‖ ^ 2) ≤
      26 * δ + (54 + 130 * ‖f3‖) * R + 1152 * ‖f3‖ * R ^ 2 :=
  (core_deriv1_deriv2_bounds hn hδ f hy hbc hf2).2

private lemma rate_scale_le_two {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    (1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ) ≤ 2 := by
  have hh2 : (1 / (n : ℝ)) ^ 2 ≤ 1 := pow_le_one₀ (by positivity)
    (div_le_one_of_le₀ (by exact_mod_cast hn : (1 : ℝ) ≤ n) (by positivity))
  linarith [Real.rpow_le_one hδ hδ1 (by positivity : (0 : ℝ) ≤ 2 / 3)]

/-- **Quantitative Lu--Wang $O(h^2 + \delta^{2/3})$ $L^2$ first-derivative convergence rate**
for `1 ≤ n` and `0 ≤ δ ≤ 1` on `[0, 1]` under `f''(0) = f''(1) = 0`. -/
theorem deriv1_l2_error_le_luWang {n : ℕ} (hn : 1 ≤ n) {y : Fin (n + 1) → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (f : IntervalH2 0 1 E)
    (hy : ∀ i : Fin (n + 1), ‖y i - f.eval (uniformGrid 0 1 n i)‖ ≤ δ)
    {f3 : Lp E 2 (volume.restrict (Ioc 0 1))} (hbc : ∫ s in (0 : ℝ)..1, f3 s = 0)
    (hf2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), f.deriv2 t = ∫ s in (0 : ℝ)..t, f3 s) :
    Real.sqrt (∫ t in Ioc 0 1,
        ‖(minimizer zero_lt_one hn y (luWangAlpha_pos hn hδ) - f).deriv1 t‖ ^ 2) ≤
      2434 * (1 + ‖f3‖) * ((1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)) := by
  have huncond := deriv1_l2_error_le_unconditional hn hδ f hy hbc hf2
  set R := (1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)
  have hR_nn : 0 ≤ R := add_nonneg (sq_nonneg _) (Real.rpow_nonneg hδ _)
  have hδ_le_R : δ ≤ R :=
    (self_le_rpow_two_thirds hδ hδ1).trans (le_add_of_nonneg_left (sq_nonneg _))
  have hR2 : R ^ 2 ≤ 2 * R := by
    rw [sq]; exact mul_le_mul_of_nonneg_right (rate_scale_le_two hn hδ hδ1) hR_nn
  dsimp only at huncond
  linarith [mul_le_mul_of_nonneg_left hR2 (norm_nonneg f3), mul_nonneg (norm_nonneg f3) hR_nn]

/-- **Quantitative $O((h^2 + \delta^{2/3})^{3/4})$ pointwise $L^\infty$ first-derivative rate** on
`[0, 1]` via the 1D Agmon inequality. -/
theorem deriv1_sup_error_le_luWang {n : ℕ} (hn : 1 ≤ n) {y : Fin (n + 1) → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hδ1 : δ ≤ 1) (f : IntervalH2 0 1 E)
    (hy : ∀ i : Fin (n + 1), ‖y i - f.eval (uniformGrid 0 1 n i)‖ ≤ δ)
    {f3 : Lp E 2 (volume.restrict (Ioc 0 1))} (hbc : ∫ s in (0 : ℝ)..1, f3 s = 0)
    (hf2 : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), f.deriv2 t = ∫ s in (0 : ℝ)..t, f3 s)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    ‖(minimizer zero_lt_one hn y (luWangAlpha_pos hn hδ) - f).deriv1 t‖ ≤
      3500 * (1 + ‖f3‖) * ((1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  set g := minimizer zero_lt_one hn y (luWangAlpha_pos hn hδ) - f
  set R := (1 / (n : ℝ)) ^ 2 + δ ^ (2 / 3 : ℝ)
  set E1 := Real.sqrt (∫ r in Ioc 0 1, ‖g.deriv1 r‖ ^ 2); set M := ‖f3‖
  have hM_nn : 0 ≤ M := norm_nonneg f3; have hE1_nn : 0 ≤ E1 := Real.sqrt_nonneg _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hR_pos : 0 < R := add_pos_of_pos_of_nonneg (by positivity) (Real.rpow_nonneg hδ _)
  have hR_le2 : R ≤ 2 := rate_scale_le_two hn hδ hδ1
  have hE1_le : E1 ≤ 2434 * (1 + M) * R := deriv1_l2_error_le_luWang hn hδ hδ1 f hy hbc hf2
  have hE2_sq : ‖g.deriv2‖ ^ 2 ≤ (1 / 2) * δ ^ (2 / 3 : ℝ) + M * E1 :=
    (core_deriv1_deriv2_bounds hn hδ f hy hbc hf2).1
  have hE2_le : ‖g.deriv2‖ ≤ 50 * (1 + M) * Real.sqrt R :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp <| by
      rw [mul_pow, mul_pow, Real.sq_sqrt hR_pos.le]
      have hME1 := (mul_le_mul_of_nonneg_left hE1_le hM_nn).trans_eq
        (show M * (2434 * (1 + M) * R) = 2434 * M * (1 + M) * R by ring)
      have hpoly : (1 / 2 : ℝ) + 2434 * M * (1 + M) ≤ 50 ^ 2 * (1 + M) ^ 2 := by
        nlinarith [sq_nonneg M]
      linarith [le_add_of_nonneg_left (sq_nonneg (1 / (n : ℝ))) (a := δ ^ (2 / 3 : ℝ)),
        show ((1 / 2 : ℝ) + 2434 * M * (1 + M)) * R =
          (1 / 2) * R + 2434 * M * (1 + M) * R by ring,
        mul_le_mul_of_nonneg_right hpoly hR_pos.le]
  have hagmon := g.norm_deriv1_sq_le_agmon zero_lt_one ht
  rw [sub_zero, inv_one, one_mul,
    (Real.sq_sqrt (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)).symm,
    Real.sqrt_sq hE1_nn] at hagmon
  have hsqrtR_le2 : Real.sqrt R ≤ 2 :=
    (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp (by rw [Real.sq_sqrt hR_pos.le]; linarith)
  have hR_rpow_sq : (R ^ (3 / 4 : ℝ)) ^ 2 = R * Real.sqrt R := by
    rw [← Real.rpow_natCast (R ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul hR_pos.le,
      show (3 / 4 : ℝ) * (2 : ℕ) = 1 + 1 / 2 by norm_num, Real.rpow_add hR_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  have hR2_le : R ^ 2 ≤ 2 * (R * Real.sqrt R) := by
    rw [show R ^ 2 = R * (Real.sqrt R * Real.sqrt R) by rw [← sq, Real.sq_sqrt hR_pos.le]; ring]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hsqrtR_le2 (Real.sqrt_nonneg R)) hR_pos.le |>.trans_eq (by ring)
  have hE1_sq_le : E1 ^ 2 ≤ 2 * 2434 ^ 2 * (1 + M) ^ 2 * (R * Real.sqrt R) :=
    (by simpa only [mul_pow] using pow_le_pow_left₀ hE1_nn hE1_le 2 :
      E1 ^ 2 ≤ 2434 ^ 2 * (1 + M) ^ 2 * R ^ 2).trans
      (mul_le_mul_of_nonneg_left hR2_le (by positivity) |>.trans_eq (by ring))
  have h2E1E2 : 2 * E1 * ‖g.deriv2‖ ≤ 243400 * (1 + M) ^ 2 * (R * Real.sqrt R) := by
    have hm := mul_le_mul hE1_le hE2_le (norm_nonneg _) (by positivity)
    linarith [show 2 * (2434 * (1 + M) * R * (50 * (1 + M) * Real.sqrt R)) =
      243400 * (1 + M) ^ 2 * (R * Real.sqrt R) by ring]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, mul_pow, hR_rpow_sq]
  linarith [mul_le_mul_of_nonneg_right (by norm_num : (2 * 2434 ^ 2 + 243400 : ℝ) ≤ 3500 ^ 2)
    (mul_nonneg (sq_nonneg (1 + M)) (mul_nonneg hR_pos.le (Real.sqrt_nonneg R)))]
end ConvergenceRates

/-! ### 4. Affine Base Case and Sharpness of Homogeneous Boundary Curvature -/

section BaseCaseAndSharpness
/-- **Base case (exact noiseless recovery of affine signals)** on `[a, b]` for all `α > 0`. -/
theorem minimizer_affine {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (c₀ c₁ : E) :
    minimizer hab hn (fun i ↦ (IntervalH2.affine a b c₀ c₁).eval (uniformGrid a b n i)) hα =
      IntervalH2.affine a b c₀ c₁ := by
  have hy : (fun i ↦ (IntervalH2.affine a b c₀ c₁).eval (uniformGrid a b n i)) =
      fun i ↦ c₀ + uniformGrid a b n i • c₁ :=
    funext fun i ↦ IntervalH2.affine_eval c₀ c₁ (uniformGrid_mem_Icc hab.le hn i)
  rw [minimizer_def, hy]
  exact smoothingSplineMinimizer_affine hab.le (uniformGrid a b n)
    (uniformGrid_mem_Icc hab.le hn) (uniformGrid_exists_distinct hab hn)
    (fun _ ↦ 1) (fun _ ↦ zero_lt_one) hα c₀ c₁

/-- Noiseless affine recovery of the constant first derivative `c₁` at every `t ∈ [a, b]`. -/
theorem minimizer_affine_deriv1 {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] (hab : a < b) {n : ℕ} (hn : 1 ≤ n) {α : ℝ}
    (hα : 0 < α) (c₀ c₁ : E) {t : ℝ} (ht : t ∈ Icc a b) :
    (minimizer hab hn (fun i ↦ (IntervalH2.affine a b c₀ c₁).eval (uniformGrid a b n i)) hα).deriv1
      t = c₁ := by
  rw [minimizer_affine hab hn hα c₀ c₁, IntervalH2.affine_deriv1 c₀ c₁ ht]

/-- Quadratic test signal `f_C(t) = (C / 2) * t ^ 2` embedded into `IntervalH2 0 1 ℝ`. -/
def quadCounterexample (C : ℝ) : IntervalH2 0 1 ℝ :=
  IntervalH2.ofContDiff zero_lt_one (fun t : ℝ ↦ (C / 2) * t ^ 2) (by fun_prop)

theorem quadCounterexample_def (C : ℝ) : quadCounterexample C =
    IntervalH2.ofContDiff zero_lt_one (fun t : ℝ ↦ (C / 2) * t ^ 2) (by fun_prop) := by rfl

private lemma quadCounterexample_eval (C : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (quadCounterexample C).eval t = (C / 2) * t ^ 2 :=
  IntervalH2.ofContDiff_eval zero_lt_one _ _ ht

private lemma hasDerivAt_quadFn (C t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (C / 2) * s ^ 2) (C * t) t := by
  have hid : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
  convert ((hid.mul hid).const_mul (C / 2)) using 1
  · ext s; simp only [Pi.mul_apply]; ring
  · ring

private lemma quadCounterexample_deriv1 (C : ℝ) {t : ℝ} (ht : t ∈ Icc 0 1) :
    (quadCounterexample C).deriv1 t = C * t := by
  rw [quadCounterexample_def, IntervalH2.ofContDiff_deriv1 zero_lt_one _ _ ht]
  exact (hasDerivAt_quadFn C t).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one t ht)

private lemma iteratedDeriv_three_quadFn (C : ℝ) :
    iteratedDeriv 3 (fun s : ℝ ↦ (C / 2) * s ^ 2) = 0 := by
  have hd1 : deriv (fun s : ℝ ↦ (C / 2) * s ^ 2) = fun s ↦ C * s :=
    funext fun s ↦ (hasDerivAt_quadFn C s).deriv
  have hd2 : deriv (fun s : ℝ ↦ C * s) = fun _ ↦ C :=
    funext fun s ↦ ((hasDerivAt_id s).const_mul C).deriv.trans (mul_one C)
  have hd3 : deriv (fun _ : ℝ ↦ C) = fun _ ↦ (0 : ℝ) := funext fun s ↦ (hasDerivAt_const s C).deriv
  rw [show (3 : ℕ) = 2 + 1 by rfl, iteratedDeriv_succ, show (2 : ℕ) = 1 + 1 by rfl,
    iteratedDeriv_succ, iteratedDeriv_one, hd1, hd2, hd3]; rfl

private lemma deriv1_sub_local {a b : ℝ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (hab : a ≤ b) (u v : IntervalH2 a b E) {t : ℝ} (ht : t ∈ Icc a b) :
    (u - v).deriv1 t = u.deriv1 t - v.deriv1 t := by
  rw [show u - v = u + (-1 : ℝ) • v by rw [neg_one_smul, sub_eq_add_neg],
    IntervalH2.deriv1_add hab u ((-1 : ℝ) • v) ht, IntervalH2.deriv1_smul (-1) v ht,
    neg_one_smul, sub_eq_add_neg]

private lemma exists_deriv1_ne_zero_quad_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    let f₁ := quadCounterexample 1; let y₁ := fun i ↦ f₁.eval (uniformGrid 0 1 n i)
    ∃ t ∈ Icc (0 : ℝ) 1, (minimizer zero_lt_one hn y₁ hα - f₁).deriv1 t ≠ 0 := by
  intro f₁ y₁; let s₁ := minimizer zero_lt_one hn y₁ hα; let d := s₁ - f₁
  by_contra! hzero; have hμ := uniformGrid_mem_Icc zero_le_one hn
  have hd_const (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : d.eval t = d.valA := by
    rw [IntervalH2.eval_def, intervalIntegral.integral_congr (g := fun _ ↦ (0 : ℝ)) fun r hr ↦ by
      rw [uIcc_of_le ht.1] at hr; exact hzero r ⟨hr.1, hr.2.trans ht.2⟩,
      intervalIntegral.integral_zero, add_zero]
  have htc := minimizer_bilin_eq zero_lt_one hn y₁ hα (IntervalH2.affine 0 1 (1 : ℝ) 0)
  rw [IntervalH2.affine_deriv2, inner_zero_right, mul_zero, add_zero] at htc
  have hsum_eq : ∑ i : Fin (n + 1), s₁.eval (uniformGrid 0 1 n i) = ∑ i : Fin (n + 1), y₁ i := by
    have hev1 (i : Fin (n + 1)) :
        (IntervalH2.affine 0 1 (1 : ℝ) 0).eval (uniformGrid 0 1 n i) = 1 := by
      rw [IntervalH2.affine_eval (1 : ℝ) (0 : ℝ) (hμ i)]; simp
    simp_rw [hev1] at htc; simp only [RCLike.inner_apply, conj_trivial, one_mul] at htc
    exact (div_left_inj₀ (by positivity : (n + 1 : ℝ) ≠ 0)).mp htc
  have hd_valA : d.valA = 0 := by
    have hdiff : ∑ i : Fin (n + 1),
        (s₁.eval (uniformGrid 0 1 n i) - f₁.eval (uniformGrid 0 1 n i)) = 0 := by
      rw [Finset.sum_sub_distrib, hsum_eq, sub_self]
    have hterm (i : Fin (n + 1)) :
        s₁.eval (uniformGrid 0 1 n i) - f₁.eval (uniformGrid 0 1 n i) = d.valA := by
      rw [← IntervalH2.eval_sub zero_le_one s₁ f₁ (hμ i), hd_const _ (hμ i)]
    simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one] at hdiff
    exact (mul_eq_zero.mp hdiff).resolve_left (by positivity)
  have hs₁_interp (i : Fin (n + 1)) :
      (minimizer zero_lt_one hn y₁ hα).eval (uniformGrid 0 1 n i) = y₁ i := by
    have h := IntervalH2.eval_sub zero_le_one s₁ f₁ (hμ i)
    rw [hd_const _ (hμ i), hd_valA] at h; exact sub_eq_zero.mp h.symm
  have hts := minimizer_bilin_eq zero_lt_one hn y₁ hα s₁
  dsimp only [s₁] at hts; simp_rw [hs₁_interp] at hts
  have hs₁_d2 : ‖s₁.deriv2‖ = 0 := sq_eq_zero_iff.mp <| (mul_eq_zero.mp
    (show α * ‖s₁.deriv2‖ ^ 2 = 0 by rw [← real_inner_self_eq_norm_sq]; dsimp only [s₁]; linarith)
    ).resolve_left hα.ne'
  have hint0 : ∫ q in (0 : ℝ)..1, s₁.deriv2 q = 0 := norm_eq_zero.mp <| le_antisymm
    (by simpa [hs₁_d2] using s₁.norm_integral_deriv2_le zero_le_one (t := 1) ⟨zero_le_one, le_rfl⟩)
    (norm_nonneg _)
  have hs₁_eq01 : s₁.deriv1 1 = s₁.deriv1 0 := by
    rw [IntervalH2.deriv1_def, IntervalH2.deriv1_left, hint0, add_zero]
  have hd0 := hzero 0 ⟨le_rfl, zero_le_one⟩; have hd1 := hzero 1 ⟨zero_le_one, le_rfl⟩
  rw [deriv1_sub_local zero_le_one s₁ f₁ ⟨le_rfl, zero_le_one⟩,
    quadCounterexample_deriv1 1 ⟨le_rfl, zero_le_one⟩] at hd0
  rw [deriv1_sub_local zero_le_one s₁ f₁ ⟨zero_le_one, le_rfl⟩,
    quadCounterexample_deriv1 1 ⟨zero_le_one, le_rfl⟩] at hd1
  linarith

/-- For every `1 ≤ n` and `0 < α`, the uniform-grid Tikhonov estimator on noiseless samples of
`quadCounterexample 1` (`f_1(t) = t^2 / 2`) differs strictly from `quadCounterexample 1`. -/
theorem minimizer_quadCounterexample_one_ne {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    minimizer zero_lt_one hn (fun i ↦ (quadCounterexample 1).eval (uniformGrid 0 1 n i)) hα ≠
      quadCounterexample 1 := by
  intro heq; obtain ⟨t, ht, hne⟩ := exists_deriv1_ne_zero_quad_one hn hα
  exact hne (by rw [heq, sub_self, IntervalH2.deriv1_zero ht])

private lemma integral_deriv1_sq_pos_quad_one {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) :
    let f₁ := quadCounterexample 1; let y₁ := fun i ↦ f₁.eval (uniformGrid 0 1 n i)
    0 < ∫ t in Ioc 0 1, ‖(minimizer zero_lt_one hn y₁ hα - f₁).deriv1 t‖ ^ 2 := by
  intro f₁ y₁; set d := minimizer zero_lt_one hn y₁ hα - f₁
  obtain ⟨t₀, ht₀, hne⟩ := exists_deriv1_ne_zero_quad_one hn hα
  let φ : ℝ → ℝ := fun t ↦ ‖d.deriv1 t‖ ^ 2
  have hφ_cont : ContinuousOn φ (Icc 0 1) := (d.continuousOn_deriv1 zero_le_one).norm.pow 2
  have hφ_pos : 0 < φ t₀ := sq_pos_of_pos (norm_pos_iff.mpr hne)
  obtain ⟨r, hr_pos, hr⟩ := Metric.continuousOn_iff.mp hφ_cont t₀ ht₀ (φ t₀ / 2) (by linarith)
  set u := max (0 : ℝ) (t₀ - r / 2); set v := min (1 : ℝ) (t₀ + r / 2)
  have hu0 : 0 ≤ u := le_max_left _ _; have hv1 : v ≤ 1 := min_le_left _ _
  have huv : u < v := max_lt (lt_min zero_lt_one (by linarith [ht₀.1]))
    (lt_min (by linarith [ht₀.2]) (by linarith))
  have hpt (t : ℝ) (ht : t ∈ Ioc u v) : φ t₀ / 2 ≤ φ t := by
    have hclose := hr t ⟨hu0.trans ht.1.le, ht.2.trans hv1⟩ <| by
      rw [Real.dist_eq]
      exact abs_lt.mpr ⟨by linarith [(le_max_right 0 (t₀ - r / 2)).trans_lt ht.1],
        by linarith [ht.2.trans (min_le_right 1 (t₀ + r / 2))]⟩
    rw [Real.dist_eq] at hclose; linarith [(abs_lt.mp hclose).1]
  have hi_01 : IntegrableOn φ (Ioc 0 1) volume :=
    hφ_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hm1 := setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (hi_01.mono_set (Ioc_subset_Ioc hu0 hv1)) measurableSet_Ioc hpt
  rw [setIntegral_const, Real.volume_real_Ioc_of_le huv.le, smul_eq_mul] at hm1
  exact (mul_pos (sub_pos.mpr huv) (by linarith)).trans_le (hm1.trans <| setIntegral_mono_set hi_01
    (ae_of_all _ fun _ ↦ sq_nonneg _) (Filter.Eventually.of_forall (Ioc_subset_Ioc hu0 hv1)))

private lemma quadCounterexample_deriv1_err {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α) (C : ℝ)
    {t : ℝ} (ht : t ∈ Icc 0 1) :
    (minimizer zero_lt_one hn (fun i ↦ (quadCounterexample C).eval (uniformGrid 0 1 n i)) hα -
        quadCounterexample C).deriv1 t =
      C • (minimizer zero_lt_one hn (fun i ↦ (quadCounterexample 1).eval (uniformGrid 0 1 n i))
        hα - quadCounterexample 1).deriv1 t := by
  have hyC : (fun i ↦ (quadCounterexample C).eval (uniformGrid 0 1 n i)) =
      C • fun i ↦ (quadCounterexample 1).eval (uniformGrid 0 1 n i) := by
    ext i; simp only [Pi.smul_apply, smul_eq_mul,
      quadCounterexample_eval _ (uniformGrid_mem_Icc zero_le_one hn i)]; ring
  rw [hyC, minimizer_smul, deriv1_sub_local zero_le_one _ _ ht,
    deriv1_sub_local zero_le_one _ _ ht, IntervalH2.deriv1_smul C _ ht,
    quadCounterexample_deriv1 C ht, quadCounterexample_deriv1 1 ht, smul_eq_mul, smul_eq_mul]; ring

/-- **Hypothesis sharpness of homogeneous boundary curvature (`f''(0) = f''(1) = 0`)**:
for any `1 ≤ n`, `0 < α`, and `B : ℝ`, there exists `C > 0` such that `f_C(t) = (C / 2) * t^2` has
identically zero third derivative and noiseless grid samples (`δ = 0`), yet both its $L^2$ and
pointwise first-derivative errors on `[0, 1]` strictly exceed `B`. -/
theorem unbounded_deriv1_error_without_boundary_cond {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : 0 < α)
    (B : ℝ) :
    ∃ C > 0, iteratedDeriv 3 (fun s : ℝ ↦ (C / 2) * s ^ 2) = 0 ∧
      B < Real.sqrt (∫ t in Ioc 0 1,
        ‖(minimizer zero_lt_one hn (fun i ↦ (quadCounterexample C).eval (uniformGrid 0 1 n i)) hα -
          quadCounterexample C).deriv1 t‖ ^ 2) ∧
      ∃ t ∈ Icc 0 1, B < ‖(minimizer zero_lt_one hn
        (fun i ↦ (quadCounterexample C).eval (uniformGrid 0 1 n i)) hα -
          quadCounterexample C).deriv1 t‖ := by
  set d₁ := minimizer zero_lt_one hn
    (fun i ↦ (quadCounterexample 1).eval (uniformGrid 0 1 n i)) hα - quadCounterexample 1
  set cL2 := Real.sqrt (∫ t in Ioc 0 1, ‖d₁.deriv1 t‖ ^ 2)
  have hcL2_pos : 0 < cL2 := Real.sqrt_pos.mpr (integral_deriv1_sq_pos_quad_one hn hα)
  obtain ⟨t₀, ht₀, hne₀⟩ := exists_deriv1_ne_zero_quad_one hn hα
  have hm_pos : 0 < min cL2 ‖d₁.deriv1 t₀‖ := lt_min hcL2_pos (norm_pos_iff.mpr hne₀)
  set C := max 1 ((|B| + 1) / min cL2 ‖d₁.deriv1 t₀‖)
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨C, hC_pos, iteratedDeriv_three_quadFn C, ?_, t₀, ht₀, ?_⟩
  · have hpt (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
        ‖(minimizer zero_lt_one hn (fun i ↦ (quadCounterexample C).eval (uniformGrid 0 1 n i)) hα -
          quadCounterexample C).deriv1 t‖ ^ 2 = C ^ 2 * ‖d₁.deriv1 t‖ ^ 2 := by
      rw [quadCounterexample_deriv1_err hn hα C (Ioc_subset_Icc_self ht),
        norm_smul, mul_pow, Real.norm_of_nonneg hC_pos.le]
    rw [setIntegral_congr_fun measurableSet_Ioc hpt, MeasureTheory.integral_const_mul,
      Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC_pos.le]
    linarith [le_abs_self B, ((div_mul_cancel₀ (|B| + 1) hm_pos.ne').symm).trans_le
      (mul_le_mul (le_max_right _ _) (min_le_left _ _) hm_pos.le hC_pos.le)]
  · rw [quadCounterexample_deriv1_err hn hα C ht₀, norm_smul, Real.norm_of_nonneg hC_pos.le]
    linarith [le_abs_self B, ((div_mul_cancel₀ (|B| + 1) hm_pos.ne').symm).trans_le
      (mul_le_mul (le_max_right _ _) (min_le_right _ _) hm_pos.le hC_pos.le)]
end BaseCaseAndSharpness

end TikhonovDiff
