module

public import PaperLib.Optimization.ConservativeJacobian.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.NonlinearProgramming.QuadraticProgram
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Strongly Convex Quadratic Convergence for Conservative-Gradient Descent

This module establishes the smooth strongly convex quadratic base case accompanying the
Bolte–Pauwels definable conservative-gradient descent convergence theorem:

- `Optimization.isConservativeGradient_quadratic`: for any symmetric matrix `Q`, the quadratic
  form $\varphi(x) = \frac{1}{2} x^\top Q x + b^\top x$ admits the singleton conservative
  gradient $\{Q x + b\}$.
- `Optimization.strongly_convex_quadratic_gd_converges`: when `Q` is positive definite, gradient
  descent $x_{k+1} = x_k - \alpha_k (Q x_k + b)$ with $\alpha_k \ge 0$, $\sum \alpha_k = \infty$,
  and $\sum \alpha_k^2 < \infty$ is automatically bounded and converges to the unique global
  minimizer $x^* = -Q^{-1} b$ without assuming a priori boundedness of the iterates.

## Main declarations

- `Optimization.isConservativeGradient_quadratic`
- `Optimization.strongly_convex_quadratic_gd_converges`
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise InnerProductSpace Matrix

namespace Optimization

/-! ### Strongly Convex Quadratic Base Case -/

section QuadraticBaseCase

/-- A symmetric quadratic form `φ(x) = \frac{1}{2} x^\top Q x + b^\top x` on
`EuclideanSpace ℝ (Fin n)` admits the singleton conservative gradient `{Q x + b}`. -/
theorem isConservativeGradient_quadratic {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.IsSymm) (b : Fin n → ℝ) :
    IsConservativeGradient
      (fun u : EuclideanSpace ℝ (Fin n) ↦ (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) + b ⬝ᵥ u.ofLp)
      (fun u : EuclideanSpace ℝ (Fin n) ↦ {WithLp.toLp 2 (Q *ᵥ u.ofLp + b)}) := by
  let ee := EuclideanSpace.equiv (Fin n) ℝ
  let T : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ee.symm.toContinuousLinearMap.comp
      ((Matrix.toLin' Q).toContinuousLinearMap.comp ee.toContinuousLinearMap)
  let bE : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 b
  let φE : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ (1 / 2 : ℝ) * inner ℝ u (T u) + inner ℝ bE u
  have hT_ofLp : ∀ u : EuclideanSpace ℝ (Fin n), (T u).ofLp = Q *ᵥ u.ofLp := fun _ ↦ rfl
  have hφE_eq : (fun u : EuclideanSpace ℝ (Fin n) ↦
      (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp)) + b ⬝ᵥ u.ofLp) = φE := by
    ext u
    dsimp only [φE]
    have h1 : inner ℝ u (T u) = u.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hT_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
    have h2 : inner ℝ bE u = b ⬝ᵥ u.ofLp := by
      rw [PiLp.inner_apply, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [bE, mul_comm]
    rw [h1, h2]
  have hT_symm : ∀ u v : EuclideanSpace ℝ (Fin n), inner ℝ u (T v) = inner ℝ v (T u) := by
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    have hdot1 : ∑ i : Fin n, inner ℝ (u.ofLp i) ((T v).ofLp i) = u.ofLp ⬝ᵥ (Q *ᵥ v.ofLp) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hT_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
    have hdot2 : ∑ i : Fin n, inner ℝ (v.ofLp i) ((T u).ofLp i) = v.ofLp ⬝ᵥ (Q *ᵥ u.ofLp) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hT_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hdot1, hdot2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hQ.eq, dotProduct_comm]
  have hfd : ∀ u : EuclideanSpace ℝ (Fin n), HasFDerivAt φE (innerSL ℝ (T u + bE)) u := by
    intro u
    have h1 := ((hasFDerivAt_id u).inner ℝ T.hasFDerivAt).const_mul (1 / 2 : ℝ)
    have h2 : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ inner ℝ bE w) (innerSL ℝ bE) u :=
      (innerSL ℝ bE).hasFDerivAt
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    change (1 / 2 : ℝ) * (inner ℝ u (T v) + inner ℝ v (T u)) + inner ℝ bE v = inner ℝ (T u + bE) v
    rw [hT_symm u v, inner_add_left, real_inner_comm (T u) v]
    ring
  have hgrad_cont : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦ innerSL ℝ (T u + bE)) :=
    (innerSL ℝ).continuous.comp (T.continuous.add continuous_const)
  have hφE_cd : ContDiff ℝ 1 φE :=
    contDiff_one_iff_fderiv.2 ⟨fun u ↦ ⟨_, hfd u⟩, hgrad_cont.congr fun u ↦ (hfd u).fderiv.symm⟩
  have hgrad_eq : ∀ u : EuclideanSpace ℝ (Fin n),
      gradient φE u = WithLp.toLp 2 (Q *ᵥ u.ofLp + b) := fun u ↦ by
    have hg : HasGradientAt φE (T u + bE) u := (hasGradientAt_iff_hasFDerivAt).2 (hfd u)
    rw [hg.gradient]
    ext i; rfl
  rw [hφE_eq]
  simpa [hgrad_eq] using isConservativeGradient_of_contDiff hφE_cd

/-- **Unconditional convergence on strongly convex quadratics**: for `Q.PosDef` and `b : Fin n → ℝ`,
gradient descent `x_{k+1} = x_k - α_k (Q x_k + b)` with `α_k ≥ 0`, `∑ α_k = ∞`, `∑ α_k^2 < ∞`
is automatically bounded and converges to the unique global minimizer `x^* = -Q⁻¹ b`, without
assuming a priori boundedness of `(x_k)`. -/
theorem strongly_convex_quadratic_gd_converges {n : ℕ}
    {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q.PosDef) (b : Fin n → ℝ)
    {x : ℕ → (Fin n → ℝ)} {α : ℕ → ℝ}
    (hstep : ∀ k, x (k + 1) = x k - α k • (Q *ᵥ x k + b))
    (hα_nn : ∀ k, 0 ≤ α k)
    (hα_sum : ¬ Summable α)
    (hα_sq : Summable (fun k ↦ α k ^ 2)) :
    let φ : (Fin n → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) + b ⬝ᵥ z
    let xStar : Fin n → ℝ := -(Q⁻¹ *ᵥ b)
    (∃ R : ℝ, ∀ k, ‖x k‖ ≤ R) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    (∀ z : Fin n → ℝ, φ xStar ≤ φ z) ∧
    Tendsto (fun k ↦ φ (x k)) atTop (𝓝 (φ xStar)) ∧
    (0 : Fin n → ℝ) ∈ ({Q *ᵥ xStar + b} : Set (Fin n → ℝ)) := by
  classical
  dsimp only
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ (1 / 2 : ℝ) * (z ⬝ᵥ (Q *ᵥ z)) + b ⬝ᵥ z
  let xStar : Fin n → ℝ := -(Q⁻¹ *ᵥ b)
  have hxStar_stat : Q *ᵥ xStar + b = 0 := by
    have hmul : Q *ᵥ (-(Q⁻¹ *ᵥ b)) = -b := mulVec_qpUnconstrainedMin hQ b
    dsimp only [xStar]; rw [hmul, neg_add_cancel]
  have hmin : ∀ z : Fin n → ℝ, φ xStar ≤ φ z := fun z ↦ by
    have hsub := qpObj_sub_qpUnconstrainedMin hQ b z
    have hqp : ∀ w : Fin n → ℝ, qpObj Q b w = φ w := fun w ↦ by
      rw [qpObj_def]; dsimp only [φ]; ring
    have hqp_min : qpUnconstrainedMin Q b = xStar := qpUnconstrainedMin_def Q b
    rw [hqp, hqp, hqp_min] at hsub
    have hnn : 0 ≤ (z - xStar) ⬝ᵥ (Q *ᵥ (z - xStar)) := by
      simpa using hQ.posSemidef.dotProduct_mulVec_nonneg (z - xStar)
    linarith
  obtain ⟨μ, hμ, hray⟩ := exists_pos_le_dotProduct_mulVec_of_posDef hQ
  let ee := EuclideanSpace.equiv (Fin n) ℝ
  let QE : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ee.symm.toContinuousLinearMap.comp
      ((Matrix.toLin' Q).toContinuousLinearMap.comp ee.toContinuousLinearMap)
  have hQE_ofLp : ∀ u : EuclideanSpace ℝ (Fin n), (QE u).ofLp = Q *ᵥ u.ofLp := fun _ ↦ rfl
  let L : ℝ := ‖QE‖
  let e : ℕ → EuclideanSpace ℝ (Fin n) := fun k ↦ WithLp.toLp 2 (x k - xStar)
  have he_step : ∀ k, e (k + 1) = e k - α k • QE (e k) := fun k ↦ by
    ext i
    have hdiff : x (k + 1) - xStar = (x k - xStar) - α k • (Q *ᵥ (x k - xStar)) := by
      rw [hstep k, Matrix.mulVec_sub]
      have h0 : Q *ᵥ xStar = -b := eq_neg_of_add_eq_zero_left hxStar_stat
      rw [h0]
      module
    exact congr_fun hdiff i
  have he_sq : ∀ k, ‖e (k + 1)‖ ^ 2 ≤ (1 - 2 * μ * α k + L ^ 2 * α k ^ 2) * ‖e k‖ ^ 2 := by
    intro k
    rw [he_step k, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hα_nn k)]
    have hinner_ge : μ * ‖e k‖ ^ 2 ≤ inner ℝ (e k) (QE (e k)) := by
      have hdot : (e k).ofLp ⬝ᵥ (e k).ofLp = ‖e k‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [RCLike.inner_apply, conj_trivial]
      have hq : (e k).ofLp ⬝ᵥ (Q *ᵥ (e k).ofLp) = inner ℝ (e k) (QE (e k)) := by
        rw [PiLp.inner_apply, dotProduct]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hQE_ofLp, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [← hdot, ← hq]
      exact hray (e k).ofLp
    have hnorm_le : ‖QE (e k)‖ ≤ L * ‖e k‖ := QE.le_opNorm (e k)
    have hsq_le : ‖QE (e k)‖ ^ 2 ≤ L ^ 2 * ‖e k‖ ^ 2 := by
      calc
        ‖QE (e k)‖ ^ 2 ≤ (L * ‖e k‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = L ^ 2 * ‖e k‖ ^ 2 := mul_pow L ‖e k‖ 2
    have hinner_smul : inner ℝ (e k) (α k • QE (e k)) = α k * inner ℝ (e k) (QE (e k)) :=
      inner_smul_right _ _ _
    rw [hinner_smul]
    nlinarith [hα_nn k, sq_nonneg (α k)]
  have hα_lim : Tendsto α atTop (𝓝 0) := by
    have hsq := hα_sq.tendsto_atTop_zero
    refine squeeze_zero (fun k ↦ hα_nn k) (fun k ↦ ?_) (by simpa using hsq.sqrt)
    rw [Real.sqrt_sq (hα_nn k)]
  let c₀ : ℝ := min (1 / (μ + 1)) (μ / (L ^ 2 + 1))
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by positivity)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.1 (hα_lim.eventually (Iio_mem_nhds hc₀))
  have he_decay : ∀ k ≥ K₀, ‖e (k + 1)‖ ^ 2 ≤ Real.exp (-(μ * α k)) * ‖e k‖ ^ 2 := by
    intro k hk
    have hα_lt : α k < c₀ := hK₀ k hk
    have h1 : α k < 1 / (μ + 1) := hα_lt.trans_le (min_le_left _ _)
    have h2 : α k < μ / (L ^ 2 + 1) := hα_lt.trans_le (min_le_right _ _)
    have hL2 : L ^ 2 * α k ≤ μ := by
      have hmul : α k * (L ^ 2 + 1) < μ := (lt_div_iff₀ (by positivity)).1 h2
      nlinarith [hα_nn k]
    have hL2_sq : L ^ 2 * α k ^ 2 ≤ μ * α k := by
      calc
        L ^ 2 * α k ^ 2 = (L ^ 2 * α k) * α k := by ring
        _ ≤ μ * α k := mul_le_mul_of_nonneg_right hL2 (hα_nn k)
    have hμ_le : μ * α k ≤ 1 := by
      have hmul : α k * (μ + 1) < 1 := (lt_div_iff₀ (by positivity)).1 h1
      nlinarith [hα_nn k]
    have hexp : 1 - μ * α k ≤ Real.exp (-(μ * α k)) := by
      linarith [Real.add_one_le_exp (-(μ * α k))]
    calc
      ‖e (k + 1)‖ ^ 2 ≤ (1 - 2 * μ * α k + L ^ 2 * α k ^ 2) * ‖e k‖ ^ 2 := he_sq k
      _ ≤ (1 - μ * α k) * ‖e k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ Real.exp (-(μ * α k)) * ‖e k‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hexp (sq_nonneg _)
  have he_iter : ∀ d : ℕ,
      ‖e (K₀ + d)‖ ^ 2 ≤ Real.exp (-μ * ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j) * ‖e K₀‖ ^ 2 := by
    intro d
    induction d with
    | zero => simp
    | succ d ih =>
      have hk : K₀ + d ≥ K₀ := Nat.le_add_right K₀ d
      have hico : ∑ j ∈ Finset.Ico K₀ (K₀ + (d + 1)), α j =
          (∑ j ∈ Finset.Ico K₀ (K₀ + d), α j) + α (K₀ + d) := by
        rw [← add_assoc, Finset.sum_Ico_succ_top hk]
      calc
        ‖e (K₀ + (d + 1))‖ ^ 2 = ‖e ((K₀ + d) + 1)‖ ^ 2 := by ring_nf
        _ ≤ Real.exp (-(μ * α (K₀ + d))) * ‖e (K₀ + d)‖ ^ 2 := he_decay (K₀ + d) hk
        _ ≤ Real.exp (-(μ * α (K₀ + d))) *
              (Real.exp (-μ * ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j) * ‖e K₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih (Real.exp_nonneg _)
        _ = (Real.exp (-(μ * α (K₀ + d))) *
              Real.exp (-μ * ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j)) * ‖e K₀‖ ^ 2 := by ring
        _ = Real.exp (-μ * ∑ j ∈ Finset.Ico K₀ (K₀ + (d + 1)), α j) * ‖e K₀‖ ^ 2 := by
            rw [← Real.exp_add, hico]; ring_nf
  have hsum_top : Tendsto (fun N ↦ ∑ j ∈ Finset.range N, α j) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg hα_nn).1 hα_sum
  have hico_top : Tendsto (fun d : ℕ ↦ ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j) atTop atTop := by
    have hshift : Tendsto (fun d : ℕ ↦ ∑ j ∈ Finset.range (K₀ + d), α j) atTop atTop :=
      hsum_top.comp (tendsto_add_atTop_nat K₀ |>.congr fun d ↦ Nat.add_comm d K₀)
    have hsplit : (fun d : ℕ ↦ ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j) =
        fun d : ℕ ↦ (∑ j ∈ Finset.range (K₀ + d), α j) - ∑ j ∈ Finset.range K₀, α j := by
      ext d
      have := Finset.sum_range_add_sum_Ico α (Nat.le_add_right K₀ d)
      linarith
    rw [hsplit]
    exact tendsto_atTop_add_const_right atTop _ hshift
  have hexp_zero :
      Tendsto (fun d : ℕ ↦ Real.exp (-μ * ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j) * ‖e K₀‖ ^ 2)
        atTop (𝓝 0) := by
    have hatbot : Tendsto (fun d : ℕ ↦ -μ * ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j) atTop atBot := by
      rw [tendsto_atTop_atBot]
      intro B
      obtain ⟨D, hD⟩ := eventually_atTop.1 (hico_top.eventually (Ici_mem_atTop ((-B) / μ)))
      refine ⟨D, fun d hd ↦ ?_⟩
      have hmul : -B ≤ μ * ∑ j ∈ Finset.Ico K₀ (K₀ + d), α j := (div_le_iff₀' hμ).1 (hD d hd)
      linarith
    simpa using (Real.tendsto_exp_atBot.comp hatbot).mul_const (‖e K₀‖ ^ 2)
  have he_sq_shift : Tendsto (fun d : ℕ ↦ ‖e (K₀ + d)‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) he_iter hexp_zero
  have he_sq_lim : Tendsto (fun k : ℕ ↦ ‖e k‖ ^ 2) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat K₀).1 (he_sq_shift.congr fun d ↦ by rw [Nat.add_comm])
  have he_lim : Tendsto e atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := he_sq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  have hx_lim : Tendsto x atTop (𝓝 xStar) := by
    have hcomp : Tendsto (fun k ↦ (e k).ofLp + xStar) atTop (𝓝 (0 + xStar)) :=
      (ee.continuous.tendsto 0 |>.comp he_lim).add tendsto_const_nhds
    simpa [e, ee] using hcomp
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hx_lim.eventually (Metric.ball_mem_nhds xStar zero_lt_one))
  let R : ℝ := (‖xStar‖ + 1) + ∑ k ∈ Finset.range (N + 1), ‖x k‖
  have hx_bd : ∀ k, ‖x k‖ ≤ R := fun k ↦ by
    by_cases hk : N ≤ k
    · have h1 := Metric.mem_ball.1 (hN k hk)
      have h2 : ‖x k‖ ≤ ‖xStar‖ + 1 := by
        calc
          ‖x k‖ ≤ ‖xStar‖ + ‖x k - xStar‖ := norm_le_insert' (x k) xStar
          _ ≤ ‖xStar‖ + 1 := by rw [← dist_eq_norm]; linarith
      linarith [Finset.sum_nonneg (s := Finset.range (N + 1)) (f := fun j ↦ ‖x j‖)
        (fun _ _ ↦ norm_nonneg _)]
    · push Not at hk
      have hmem : k ∈ Finset.range (N + 1) := Finset.mem_range.2 (by omega)
      have hle := Finset.single_le_sum (f := fun j ↦ ‖x j‖) (fun _ _ ↦ norm_nonneg _) hmem
      linarith [norm_nonneg xStar]
  have hφ_cont : Continuous φ := by
    have heq : φ = fun z : Fin n → ℝ ↦ qpObj Q b z := by
      ext z; rw [qpObj_def]; dsimp only [φ]; ring
    rw [heq]; exact continuous_qpObj Q b
  exact ⟨⟨R, hx_bd⟩, hx_lim, hmin, (hφ_cont.tendsto xStar).comp hx_lim,
    mem_singleton_iff.2 hxStar_stat.symm⟩

end QuadraticBaseCase

end Optimization
