module

public import PaperLib.Optimization.Control.QuadraticHjbPde
public import PaperLib.Analysis.ParabolicCauchyRegularity.TychonoffUniqueness.Uniqueness

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Backward Tychonoff Parabolic Uniqueness and Stochastic LQG Riccati Verification

This module establishes global uniqueness of classical Hamilton--Jacobi--Bellman (HJB) solutions
and gradient identification $\nabla \varphi_t = \nabla v_t$ for conservative solutions of the
reverse-time Pontryagin PDE in Tychonoff's quadratic-exponential growth class, together with
multi-dimensional stochastic Linear-Quadratic-Gaussian (LQG) differential Riccati verification and
an explicit $1$-dimensional non-degenerate LQG witness.

## Main Definitions and Results

- `Optimization.backward_tychonoff_comparison` and `Optimization.backward_tychonoff_eq`:
  backward degenerate-parabolic comparison principle and uniqueness in Tychonoff's
  quadratic-exponential growth class via time reversal $s \mapsto T - s$.
- `Optimization.IsClassicalHjbSolution.eq_of_hasTychonoffGrowthOn`: global uniqueness of
  classical HJB solutions with Tychonoff growth and linear-growth closed-loop drift.
- `Optimization.gradient_eq_gradient_of_isPontryaginPdeSolution`: gradient identification
  $\nabla \varphi_t = \nabla v_t$ for conservative Pontryagin PDE solutions.
- `Optimization.riccati_lqg_hjb_iff`: exact equivalence between quadratic HJB solvability and
  the matrix differential Riccati equation $-\dot{P} = A^\top P + P A - P B R B^\top P + Q$
  with trace-integral offset
  $\gamma(t) = c_T + \frac{1}{2}\int_t^T \mathrm{tr}(S^\top P)\,\mathrm{d}s$.
- `Optimization.lqgUnitValue`, `Optimization.isClassicalHjbSolution_lqgUnitValue`,
  `Optimization.hasTychonoffGrowthOn_lqgUnitValue`,
  `Optimization.isPontryaginPdeSolution_gradient_lqgUnitValue`, and
  `Optimization.exists_isClassicalHjbSolution_lqg_fin_one`: non-degenerate $1$-dimensional LQG
  witness on $[0, 1] \times \mathbb{R}^1$.
-/

public section

open scoped ContDiff Matrix RealInnerProductSpace Topology
open Set

namespace Optimization

/-! ### Private calculus and rectangular matrix-vector helpers -/

section PrivateHelpers

private noncomputable def matToClm (d : ℕ) :
    Matrix (Fin d) (Fin d) ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ({ toFun := fun A ↦
      ({ toFun := fun v ↦ EuclideanGeometry.matVecMul A v
         map_add' := fun u v ↦ EuclideanGeometry.matVecMul_add A u v
         map_smul' := fun c v ↦ EuclideanGeometry.matVecMul_smul A c v } :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).toContinuousLinearMap
     map_add' := fun A B ↦ by
       ext v i
       simp [EuclideanGeometry.matVecMul_apply]
     map_smul' := fun c A ↦ by
       ext v i
       simp [EuclideanGeometry.matVecMul_apply] } :
    Matrix (Fin d) (Fin d) ℝ →ₗ[ℝ]
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)).toContinuousLinearMap

private def rectMatVecMul {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ ∑ j : Fin n, A i j * v j)

private lemma rectMatVecMul_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rectMatVecMul A (-v) = -rectMatVecMul A v := by
  ext i
  simp [rectMatVecMul, Finset.sum_neg_distrib]

private lemma rectMatVecMul_rectMatVecMul {m n k : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) (v : EuclideanSpace ℝ (Fin k)) :
    rectMatVecMul A (rectMatVecMul B v) = rectMatVecMul (A * B) v := by
  ext i
  simp only [rectMatVecMul, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma rectMatVecMul_sq_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    rectMatVecMul A v = EuclideanGeometry.matVecMul A v := by
  ext i; rfl

private lemma differentiableAt_gradient_of_two {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) :
    DifferentiableAt ℝ (gradient φ) x :=
  (((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry
    |>.toContinuousLinearMap).contDiff.contDiffAt.comp x
    (hφ.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero

private lemma toDual_gradient {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ x) = fderiv ℝ φ x := by
  simp [gradient]

private lemma fderiv_apply_eq_inner_gradient {d : ℕ} (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ x v = ⟪gradient φ x, v⟫ := by
  change fderiv ℝ φ x v = (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (gradient φ x)) v
  rw [toDual_gradient]

private lemma gradient_eq_of_forall_inner_eq {d : ℕ} {u₁ u₂ : EuclideanSpace ℝ (Fin d)}
    (h : ∀ v, ⟪u₁, v⟫ = ⟪u₂, v⟫) : u₁ = u₂ := by
  ext i
  have hi := h (EuclideanGeometry.stdBasisVec i)
  rwa [EuclideanGeometry.inner_stdBasisVec_right, EuclideanGeometry.inner_stdBasisVec_right] at hi

private lemma gradient_const_add_at {d : ℕ} (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun z ↦ f z + c) x = gradient f x := by
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  rw [← fderiv_apply_eq_inner_gradient, fderiv_add_const c,
    fderiv_apply_eq_inner_gradient]

private lemma gradient_const_fn {d : ℕ} (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    gradient (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) x = 0 := by
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  have hfc : (fun _ : EuclideanSpace ℝ (Fin d) ↦ c) = Function.const _ c := rfl
  rw [← fderiv_apply_eq_inner_gradient, hfc]
  simp

end PrivateHelpers

/-! ### Backward Tychonoff uniqueness and stochastic LQG Riccati verification -/

section BackwardTychonoffAndLqg

variable {dx du : ℕ}

private lemma trace_transpose_mul_euclideanHessian_eq_sum
    (S : Matrix (Fin dx) (Fin dx) ℝ) {φ : EuclideanSpace ℝ (Fin dx) → ℝ}
    {x : EuclideanSpace ℝ (Fin dx)} (hφ : ContDiffAt ℝ 2 φ x) :
    (Sᵀ * EuclideanGeometry.euclideanHessian φ x).trace =
      ∑ i : Fin dx, ∑ j : Fin dx,
        S i j * fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) := by
  have hg := differentiableAt_gradient_of_two hφ
  have hsym := EuclideanGeometry.euclideanHessian_isSymm hφ
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : EuclideanGeometry.euclideanHessian φ x j i =
      EuclideanGeometry.euclideanHessian φ x i j :=
    congrFun (congrFun hsym.eq i) j
  rw [← hij, EuclideanGeometry.euclideanHessian_apply_eq_fderiv_fderiv hg j i]
  rfl

private lemma psd_entry_bound_quadraticForm {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS_psd : S.PosSemidef) {C_S : ℝ} (hC_S : 0 ≤ C_S)
    (hS_bdd : ∀ i j, |S i j| ≤ C_S) (ξ : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ((1 / 2 : ℝ) • S).toQuadraticForm' ξ ∧
      ((1 / 2 : ℝ) • S).toQuadraticForm' ξ ≤ ((1 / 2 : ℝ) * C_S * (d : ℝ)) * ‖ξ‖ ^ 2 := by
  have hquad :
      ((1 / 2 : ℝ) • S).toQuadraticForm' ξ =
        (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (S *ᵥ ξ.ofLp)) := by
    rw [Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
      Matrix.toLinearMap₂'_apply', Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [hquad]
  refine ⟨mul_nonneg (by positivity) (hS_psd.dotProduct_mulVec_nonneg ξ.ofLp), ?_⟩
  have hsum :
      ξ.ofLp ⬝ᵥ (S *ᵥ ξ.ofLp) ≤ C_S * (∑ i : Fin d, |ξ i|) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    calc ξ i * (S i j * ξ j) ≤ |ξ i * (S i j * ξ j)| := le_abs_self _
      _ = |S i j| * (|ξ j| * |ξ i|) := by rw [abs_mul, abs_mul]; ring
      _ ≤ C_S * (|ξ j| * |ξ i|) :=
        mul_le_mul_of_nonneg_right (hS_bdd i j) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hcs : (∑ i : Fin d, |ξ i|) ^ 2 ≤ (d : ℝ) * ‖ξ‖ ^ 2 := by
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun _ : Fin d ↦ (1 : ℝ))
    let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ |ξ i|)
    have hinner : ⟪u, w⟫ = ∑ i : Fin d, |ξ i| := by
      simp [u, w, PiLp.inner_apply]
    have hnorm_u : ‖u‖ ^ 2 = (d : ℝ) := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
      simp [u]
    have hnorm_w : ‖w‖ ^ 2 = ‖ξ‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        PiLp.inner_apply, PiLp.inner_apply]
      simp [w]
    have hcs0 : (∑ i : Fin d, |ξ i|) ^ 2 ≤ ‖u‖ ^ 2 * ‖w‖ ^ 2 := by
      calc (∑ i : Fin d, |ξ i|) ^ 2 = ⟪u, w⟫ ^ 2 := by rw [hinner]
        _ ≤ (‖u‖ * ‖w‖) ^ 2 := by
          nlinarith [abs_real_inner_le_norm u w, abs_nonneg ⟪u, w⟫,
            mul_nonneg (norm_nonneg u) (norm_nonneg w), sq_abs ⟪u, w⟫]
        _ = ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
    rwa [hnorm_u, hnorm_w] at hcs0
  calc (1 / 2 : ℝ) * (ξ.ofLp ⬝ᵥ (S *ᵥ ξ.ofLp))
      ≤ (1 / 2 : ℝ) * (C_S * (∑ i : Fin d, |ξ i|) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ ≤ (1 / 2 : ℝ) * (C_S * ((d : ℝ) * ‖ξ‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs hC_S) (by positivity)
    _ = ((1 / 2 : ℝ) * C_S * (d : ℝ)) * ‖ξ‖ ^ 2 := by ring

/-- **Backward Tychonoff parabolic comparison principle**: if $u$ is a backward subsolution and
$v$ is a backward supersolution of
$\partial_t w + \langle \tilde{b}, \nabla_x w \rangle + \frac{1}{2}\mathrm{tr}(S^\top D_x^2 w)
+ c w$ on $(0, T) \times \mathbb{R}^{d_x}$ with $u(T, \cdot) \le v(T, \cdot)$ and
`HasTychonoffUpperBoundOn (u - v) T`, then $u \le v$ on $[0, T] \times \mathbb{R}^{d_x}$. -/
theorem backward_tychonoff_comparison
    {S : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin dx) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {c u v : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ} {T K_b K_c C_S : ℝ}
    (hS_psd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (S t x).PosSemidef)
    (hC_S : 0 ≤ C_S) (hS_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x i j, |S t x i j| ≤ C_S)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ K_b * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ K_c)
    (hucont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hvcont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (huv : TauCeti.PDE.HasTychonoffUpperBoundOn (u - v) T)
    (hucd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u t) x)
    (hvcd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x)
    (hudiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u s x) t)
    (hvdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ v s x) t + ⟪b t x, gradient (v t) x⟫ +
        (1 / 2 : ℝ) * ((S t x)ᵀ * EuclideanGeometry.euclideanHessian (v t) x).trace +
        c t x * v t x ≤
      deriv (fun s ↦ u s x) t + ⟪b t x, gradient (u t) x⟫ +
        (1 / 2 : ℝ) * ((S t x)ᵀ * EuclideanGeometry.euclideanHessian (u t) x).trace +
        c t x * u t x)
    (hterm : ∀ x, u T x ≤ v T x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u t x ≤ v t x := by
  have hrev_mem : ∀ {s : ℝ}, s ∈ Ioo 0 T → T - s ∈ Ioo 0 T := fun hs ↦
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hrev_maps : MapsTo (fun p : ℝ × EuclideanSpace ℝ (Fin dx) ↦ (T - p.1, p.2))
      (Icc 0 T ×ˢ univ) (Icc 0 T ×ˢ univ) := fun p hp ↦
    ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, trivial⟩
  rw [TauCeti.PDE.hasTychonoffUpperBoundOn_iff] at huv
  obtain ⟨M, hM, A, hA, hub⟩ := huv
  have hfwd := TauCeti.PDE.le_of_hasTychonoffUpperBoundOn_sub
    (a := fun s x ↦ (1 / 2 : ℝ) • S (T - s) x)
    (b := fun s x ↦ b (T - s) x)
    (c := fun s x ↦ c (T - s) x)
    (u := fun s x ↦ u (T - s) x) (v := fun s x ↦ v (T - s) x) (T := T)
    (Lam := (1 / 2 : ℝ) * C_S * (dx : ℝ)) (β := K_b) (γ := K_c)
    (fun s hs x ξ ↦ (psd_entry_bound_quadraticForm (hS_psd (hrev_mem hs) x) hC_S
      (hS_bdd (hrev_mem hs) x) ξ).1)
    (fun s hs x ξ ↦ (psd_entry_bound_quadraticForm (hS_psd (hrev_mem hs) x) hC_S
      (hS_bdd (hrev_mem hs) x) ξ).2)
    (fun s hs x ↦ hb (hrev_mem hs) x)
    (fun s hs x ↦ hc (hrev_mem hs) x)
    (hucont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      hrev_maps)
    (hvcont.comp ((continuous_const.sub continuous_fst).prodMk continuous_snd).continuousOn
      hrev_maps)
    ((TauCeti.PDE.hasTychonoffUpperBoundOn_iff).mpr
      ⟨M, hM, A, hA, fun s hs x ↦ hub (t := T - s)
        ⟨by linarith [hs.1, hs.2], by linarith [hs.1, hs.2]⟩ x⟩)
    (fun s hs x ↦ hucd (hrev_mem hs) x)
    (fun s hs x ↦ hvcd (hrev_mem hs) x)
    (fun s hs x ↦ (hudiff (hrev_mem hs) x).comp s ((hasDerivAt_id s).const_sub T).differentiableAt)
    (fun s hs x ↦ (hvdiff (hrev_mem hs) x).comp s ((hasDerivAt_id s).const_sub T).differentiableAt)
    (fun s hs x ↦ ?_)
    (fun x ↦ by simpa using hterm x)
  · intro t ht x
    have h := hfwd (t := T - t) ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩ x
    rwa [sub_sub_cancel] at h
  · have hdu : deriv (fun τ ↦ u (T - τ) x) s = -deriv (fun τ ↦ u τ x) (T - s) := by
      have h1 := (hudiff (hrev_mem hs) x).hasDerivAt.comp s ((hasDerivAt_id s).const_sub T)
      simpa [Function.comp_def] using h1.deriv
    have hdv : deriv (fun τ ↦ v (T - τ) x) s = -deriv (fun τ ↦ v τ x) (T - s) := by
      have h1 := (hvdiff (hrev_mem hs) x).hasDerivAt.comp s ((hasDerivAt_id s).const_sub T)
      simpa [Function.comp_def] using h1.deriv
    have hsp (w : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ)
        (hw : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ y, ContDiffAt ℝ 2 (w t) y) :
        (∑ i : Fin dx, ∑ j : Fin dx,
          ((1 / 2 : ℝ) • S (T - s) x) i j *
            fderiv ℝ (fderiv ℝ (w (T - s))) x (EuclideanSpace.single i 1)
              (EuclideanSpace.single j 1)) +
        fderiv ℝ (w (T - s)) x (b (T - s) x) =
        (1 / 2 : ℝ) * ((S (T - s) x)ᵀ * EuclideanGeometry.euclideanHessian (w (T - s)) x).trace +
          ⟪b (T - s) x, gradient (w (T - s)) x⟫ := by
      have h1 :
          (∑ i : Fin dx, ∑ j : Fin dx,
            ((1 / 2 : ℝ) • S (T - s) x) i j *
              fderiv ℝ (fderiv ℝ (w (T - s))) x (EuclideanSpace.single i 1)
                (EuclideanSpace.single j 1)) =
          (1 / 2 : ℝ) *
            ((S (T - s) x)ᵀ * EuclideanGeometry.euclideanHessian (w (T - s)) x).trace := by
        rw [trace_transpose_mul_euclideanHessian_eq_sum _ (hw (hrev_mem hs) x), Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by simp [smul_eq_mul]; ring
      have h2 : fderiv ℝ (w (T - s)) x (b (T - s) x) =
          ⟪b (T - s) x, gradient (w (T - s)) x⟫ := by
        rw [fderiv_apply_eq_inner_gradient, real_inner_comm]
      rw [h1, h2]
    rw [hdu, hdv, hsp u hucd, hsp v hvcd]
    linarith [hP (hrev_mem hs) x]

/-- **Backward Tychonoff parabolic uniqueness**: two classical solutions $u_1, u_2$ of
$\partial_t u + \langle \tilde{b}, \nabla_x u \rangle + \frac{1}{2}\mathrm{tr}(S^\top D_x^2 u)
+ c u = h$ on $[0, T] \times \mathbb{R}^{d_x}$ in Tychonoff's quadratic-exponential growth class
with $u_1(T, \cdot) = u_2(T, \cdot)$ coincide everywhere on $[0, T] \times \mathbb{R}^{d_x}$. -/
theorem backward_tychonoff_eq
    {S : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin dx) ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {c u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ} {T K_b K_c C_S : ℝ}
    (hS_psd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, (S t x).PosSemidef)
    (hC_S : 0 ≤ C_S) (hS_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x i j, |S t x i j| ≤ C_S)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b t x‖ ≤ K_b * (1 + ‖x‖))
    (hc : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, c t x ≤ K_c)
    (hu₁cont : ContinuousOn (Function.uncurry u₁) (Icc 0 T ×ˢ univ))
    (hu₂cont : ContinuousOn (Function.uncurry u₂) (Icc 0 T ×ˢ univ))
    (hu₁ : TauCeti.PDE.HasTychonoffGrowthOn u₁ T)
    (hu₂ : TauCeti.PDE.HasTychonoffGrowthOn u₂ T)
    (hu₁cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u₁ t) x)
    (hu₂cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (u₂ t) x)
    (hu₁diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u₁ s x) t)
    (hu₂diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ u₂ s x) t)
    (hP : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ u₁ s x) t + ⟪b t x, gradient (u₁ t) x⟫ +
        (1 / 2 : ℝ) * ((S t x)ᵀ * EuclideanGeometry.euclideanHessian (u₁ t) x).trace +
        c t x * u₁ t x =
      deriv (fun s ↦ u₂ s x) t + ⟪b t x, gradient (u₂ t) x⟫ +
        (1 / 2 : ℝ) * ((S t x)ᵀ * EuclideanGeometry.euclideanHessian (u₂ t) x).trace +
        c t x * u₂ t x)
    (hterm : ∀ x, u₁ T x = u₂ T x) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, u₁ t x = u₂ t x := fun _ ht x ↦
  le_antisymm
    (backward_tychonoff_comparison hS_psd hC_S hS_bdd hb hc hu₁cont hu₂cont
      (hu₁.sub hu₂).hasTychonoffUpperBoundOn hu₁cd hu₂cd hu₁diff hu₂diff
      (fun _ hs y ↦ (hP hs y).ge) (fun y ↦ (hterm y).le) ht x)
    (backward_tychonoff_comparison hS_psd hC_S hS_bdd hb hc hu₂cont hu₁cont
      (hu₂.sub hu₁).hasTychonoffUpperBoundOn hu₂cd hu₁cd hu₂diff hu₁diff
      (fun _ hs y ↦ (hP hs y).le) (fun y ↦ (hterm y).ge) ht x)

/-- **Global uniqueness of classical HJB solutions**: any two classical HJB solutions
$v^{(1)}, v^{(2)}$ with terminal datum $f$, Tychonoff quadratic-exponential growth, and
linear-growth effective closed-loop drifts
$\|b_t(x) + G_t(x) u_t^*(x, \nabla v_t^{(i)}(x))\| \le K_i (1 + \|x\|)$ coincide on
$[0, T] \times \mathbb{R}^{d_x}$. -/
theorem IsClassicalHjbSolution.eq_of_hasTychonoffGrowthOn
    {q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : ℝ → Matrix (Fin du) (Fin du) ℝ}
    {S : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {f : EuclideanSpace ℝ (Fin dx) → ℝ} {T K₁ K₂ C_S : ℝ}
    {v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    (hv₁ : IsClassicalHjbSolution q b G R S f T v₁)
    (hv₂ : IsClassicalHjbSolution q b G R S f T v₂)
    (hR_symm : ∀ ⦃t⦄, t ∈ Ioo 0 T → (R t).IsSymm)
    (hR_unit : ∀ ⦃t⦄, t ∈ Ioo 0 T → IsUnit (R t).det)
    (hS_psd : ∀ ⦃t⦄, t ∈ Ioo 0 T → (S t).PosSemidef)
    (hC_S : 0 ≤ C_S) (hS_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ i j, |S t i j| ≤ C_S)
    (hv₁_growth : TauCeti.PDE.HasTychonoffGrowthOn v₁ T)
    (hv₂_growth : TauCeti.PDE.HasTychonoffGrowthOn v₂ T)
    (hdrift₁ : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      ‖b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
        (optimalFeedbackControl (G t) (R t) x (gradient (v₁ t) x))‖ ≤
        K₁ * (1 + ‖x‖))
    (hdrift₂ : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      ‖b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
        (optimalFeedbackControl (G t) (R t) x (gradient (v₂ t) x))‖ ≤
        K₂ * (1 + ‖x‖)) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, v₁ t x = v₂ t x := by
  let b_eff : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx) := fun t x ↦
    b t x - (1 / 2 : ℝ) • EuclideanGeometry.matVecMul (G t x * R t * (G t x)ᵀ)
      (gradient (v₁ t) x + gradient (v₂ t) x)
  have hopt_id : ∀ t x (p : EuclideanSpace ℝ (Fin dx)),
      Matrix.toEuclideanLin (𝕜 := ℝ) (G t x) (optimalFeedbackControl (G t) (R t) x p) =
        -EuclideanGeometry.matVecMul (G t x * R t * (G t x)ᵀ) p := fun t x p ↦ by
    change rectMatVecMul (G t x) (-rectMatVecMul (R t * (G t x)ᵀ) p) = _
    rw [rectMatVecMul_neg, rectMatVecMul_rectMatVecMul, ← Matrix.mul_assoc, rectMatVecMul_sq_eq]
  have hb_eff_growth :
      ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ‖b_eff t x‖ ≤ ((K₁ + K₂) / 2) * (1 + ‖x‖) := by
    intro t ht x
    have hdecomp :
        b_eff t x =
          (1 / 2 : ℝ) • (b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₁ t) x))) +
          (1 / 2 : ℝ) • (b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₂ t) x))) := by
      rw [hopt_id, hopt_id]
      dsimp only [b_eff]
      rw [EuclideanGeometry.matVecMul_add, smul_add, smul_add, smul_add, smul_neg, smul_neg]
      module
    rw [hdecomp]
    calc ‖(1 / 2 : ℝ) • (b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₁ t) x))) +
          (1 / 2 : ℝ) • (b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₂ t) x)))‖
        ≤ ‖(1 / 2 : ℝ) • (b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₁ t) x)))‖ +
          ‖(1 / 2 : ℝ) • (b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₂ t) x)))‖ :=
          norm_add_le _ _
      _ = (1 / 2 : ℝ) * ‖b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₁ t) x))‖ +
          (1 / 2 : ℝ) * ‖b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
            (optimalFeedbackControl (G t) (R t) x (gradient (v₂ t) x))‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      _ ≤ (1 / 2 : ℝ) * (K₁ * (1 + ‖x‖)) + (1 / 2 : ℝ) * (K₂ * (1 + ‖x‖)) := by
          gcongr
          · exact hdrift₁ ht x
          · exact hdrift₂ ht x
      _ = ((K₁ + K₂) / 2) * (1 + ‖x‖) := by ring
  refine backward_tychonoff_eq
    (S := fun t _ ↦ S t) (b := b_eff) (c := fun _ _ ↦ 0)
    (K_b := (K₁ + K₂) / 2) (K_c := 0) (C_S := C_S)
    (fun _ ht _ ↦ hS_psd ht) hC_S (fun _ ht _ ↦ hS_bdd ht) hb_eff_growth
    (fun _ _ _ ↦ le_rfl) hv₁.1 hv₂.1 hv₁_growth hv₂_growth
    hv₁.2.1 hv₂.2.1 hv₁.2.2.1 hv₂.2.2.1 (fun t ht x ↦ ?_)
    (fun x ↦ by rw [hv₁.2.2.2.2 x, hv₂.2.2.2.2 x])
  have heq1 := hv₁.2.2.2.1 ht x
  have heq2 := hv₂.2.2.2.1 ht x
  rw [classicalHjbSpatialOp_def,
    invWeightedNormSq_mul_transpose_gradient (G t) (hR_unit ht) x] at heq1 heq2
  set M := G t x * R t * (G t x)ᵀ
  set p₁ := gradient (v₁ t) x
  set p₂ := gradient (v₂ t) x
  have hMsymm : M.IsSymm := by
    dsimp only [M, Matrix.IsSymm]
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      (hR_symm ht).eq, Matrix.mul_assoc]
  have hquad_diff :
      ⟪p₁, EuclideanGeometry.matVecMul M p₁⟫ - ⟪p₂, EuclideanGeometry.matVecMul M p₂⟫ =
        ⟪EuclideanGeometry.matVecMul M (p₁ + p₂), p₁ - p₂⟫ := by
    rw [EuclideanGeometry.matVecMul_add, inner_add_left, inner_sub_right, inner_sub_right,
      EuclideanGeometry.inner_matVecMul_of_isSymm hMsymm p₂ p₁,
      real_inner_comm p₂ (EuclideanGeometry.matVecMul M p₁),
      real_inner_comm p₁ (EuclideanGeometry.matVecMul M p₁),
      real_inner_comm p₂ (EuclideanGeometry.matVecMul M p₂)]
    ring
  have hdrift_diff :
      ⟪b t x, p₁⟫ - ⟪b t x, p₂⟫ -
        (1 / 2 : ℝ) * (⟪p₁, EuclideanGeometry.matVecMul M p₁⟫ -
          ⟪p₂, EuclideanGeometry.matVecMul M p₂⟫) =
        ⟪b_eff t x, p₁ - p₂⟫ := by
    rw [hquad_diff]
    dsimp only [b_eff, M, p₁, p₂]
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left]
    ring
  rw [inner_sub_right] at hdrift_diff
  linarith [heq1, heq2, hdrift_diff]

/-- **Pontryagin gradient identification**: under the spatial integration hypotheses, any
conservative Pontryagin PDE solution $y_t = \nabla \varphi_t$ with $\nabla \varphi_T = \nabla f$,
Tychonoff growth, and linear-growth effective drift satisfies $\nabla \varphi_t(x) = \nabla v_t(x)$
everywhere on $[0, T] \times \mathbb{R}^{d_x}$. -/
theorem gradient_eq_gradient_of_isPontryaginPdeSolution
    {q : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    {b : ℝ → EuclideanSpace ℝ (Fin dx) → EuclideanSpace ℝ (Fin dx)}
    {G : ℝ → EuclideanSpace ℝ (Fin dx) → Matrix (Fin dx) (Fin du) ℝ}
    {R : ℝ → Matrix (Fin du) (Fin du) ℝ}
    {S : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {f : EuclideanSpace ℝ (Fin dx) → ℝ} {T K_v K_φ C_S : ℝ}
    {v φ : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ}
    (hv : IsClassicalHjbSolution q b G R S f T v)
    (hv_growth : TauCeti.PDE.HasTychonoffGrowthOn v T)
    (hv_drift : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      ‖b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
        (optimalFeedbackControl (G t) (R t) x (gradient (v t) x))‖ ≤
        K_v * (1 + ‖x‖))
    (hφ_cont : ContinuousOn (Function.uncurry φ) (Icc 0 T ×ˢ univ))
    (hφ_growth : TauCeti.PDE.HasTychonoffGrowthOn φ T)
    (hφ_drift : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      ‖b t x + Matrix.toEuclideanLin (𝕜 := ℝ) (G t x)
        (optimalFeedbackControl (G t) (R t) x (gradient (φ t) x))‖ ≤
        K_φ * (1 + ‖x‖))
    (hq : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (q t) x)
    (hb : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (b t) x)
    (hG : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (G t) x)
    (hR_symm : ∀ ⦃t⦄, t ∈ Ioo 0 T → (R t).IsSymm)
    (hR_unit : ∀ ⦃t⦄, t ∈ Ioo 0 T → IsUnit (R t).det)
    (hS_psd : ∀ ⦃t⦄, t ∈ Ioo 0 T → (S t).PosSemidef)
    (hC_S : 0 ≤ C_S) (hS_bdd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ i j, |S t i j| ≤ C_S)
    (hφ3 : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 3 (φ t) x)
    (hφ_sdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ φ s x) t)
    (hφ_tdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      DifferentiableAt ℝ (fun z ↦ deriv (fun s ↦ φ s z) t) x)
    (hφ_comm : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ gradient (φ s) x) t = gradient (fun z ↦ deriv (fun s ↦ φ s z) t) x)
    (hr_cont : ContinuousOn
      (fun t ↦ deriv (fun s ↦ φ s 0) t +
        classicalHjbSpatialOp (q t) (b t) (G t) (R t) (S t) (φ t) 0) (Icc 0 T))
    (hφT_diff : Differentiable ℝ (φ T)) (hf_diff : Differentiable ℝ f)
    (hpmp : IsPontryaginPdeSolution q b G R S f T (fun t ↦ gradient (φ t))) :
    ∀ ⦃t⦄, t ∈ Icc 0 T → ∀ x, gradient (φ t) x = gradient (v t) x := by
  obtain ⟨c₀, hc₀_cont, hφ_hat_sol, hgrad_eq⟩ :=
    exists_classicalHjbSolution_shift_of_gradient_isPontryaginPdeSolution
      hφ_cont hq hb hG hR_symm hR_unit hφ3 hφ_sdiff hφ_tdiff hφ_comm hr_cont
      hφT_diff hf_diff hpmp
  have hc₀_growth :
      TauCeti.PDE.HasTychonoffGrowthOn (fun t (_ : EuclideanSpace ℝ (Fin dx)) ↦ c₀ t) T := by
    rw [TauCeti.PDE.hasTychonoffGrowthOn_iff]
    by_cases hne : (Icc (0 : ℝ) T).Nonempty
    · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc₀_cont
      refine ⟨max M 0, le_max_right _ _, 0, le_rfl, fun t ht _ ↦ ?_⟩
      rw [zero_mul, Real.exp_zero, mul_one]
      exact (hM t ht).trans (le_max_left M 0)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      exact ⟨0, le_rfl, 0, le_rfl, fun t ht _ ↦ by simp [hne] at ht⟩
  have hφ_hat_eq_v :=
    hφ_hat_sol.eq_of_hasTychonoffGrowthOn hv hR_symm hR_unit hS_psd hC_S hS_bdd
      (hφ_growth.add hc₀_growth) hv_growth
      (fun t ht x ↦ by simpa [hgrad_eq t] using hφ_drift ht x) hv_drift
  intro t ht x
  have hslice : (fun z ↦ φ t z + c₀ t) = v t := funext fun z ↦ hφ_hat_eq_v ht z
  rw [← hgrad_eq t x, hslice]

private lemma quadPotential_contDiff {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul M x⟫) := by
  have hbil :
      ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ⟪p.1, matToClm d M p.2⟫) :=
    (ContinuousLinearMap.bilinearComp
      (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
      (matToClm d M)).isBoundedBilinearMap.contDiff
  exact (hbil.comp (contDiff_id.prodMk contDiff_id)).const_smul (1 / 2 : ℝ)

private lemma gradient_quadPotential {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm)
    (x : EuclideanSpace ℝ (Fin d)) :
    gradient
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪z, EuclideanGeometry.matVecMul M z⟫)
        x =
      EuclideanGeometry.matVecMul M x := by
  have hdiff_id : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin d) ↦ z)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) x := hasFDerivAt_id x
  have hdiff_M : HasFDerivAt (fun z ↦ EuclideanGeometry.matVecMul M z) (matToClm d M) x :=
    (matToClm d M).hasFDerivAt
  have hd := (hdiff_id.inner ℝ hdiff_M).const_mul (1 / 2 : ℝ)
  refine gradient_eq_of_forall_inner_eq fun v ↦ ?_
  rw [← fderiv_apply_eq_inner_gradient, hd.fderiv]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, fderivInnerCLM_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply]
  change (1 / 2 : ℝ) * (⟪x, matToClm d M v⟫ +
    ⟪v, EuclideanGeometry.matVecMul M x⟫) = ⟪EuclideanGeometry.matVecMul M x, v⟫
  change (1 / 2 : ℝ) * (⟪x, EuclideanGeometry.matVecMul M v⟫ +
    ⟪v, EuclideanGeometry.matVecMul M x⟫) = ⟪EuclideanGeometry.matVecMul M x, v⟫
  have hsym_id : ⟪v, EuclideanGeometry.matVecMul M x⟫ = ⟪x, EuclideanGeometry.matVecMul M v⟫ := by
    rw [real_inner_comm, EuclideanGeometry.inner_matVecMul_of_isSymm hM x v]
  rw [hsym_id, EuclideanGeometry.inner_matVecMul_of_isSymm hM x v]
  ring

private lemma eq_of_isSymm_of_forall_inner_matVecMul_eq {d : ℕ}
    {M₁ M₂ : Matrix (Fin d) (Fin d) ℝ} (h₁ : M₁.IsSymm) (h₂ : M₂.IsSymm)
    (h : ∀ x : EuclideanSpace ℝ (Fin d),
      ⟪x, EuclideanGeometry.matVecMul M₁ x⟫ = ⟪x, EuclideanGeometry.matVecMul M₂ x⟫) :
    M₁ = M₂ := by
  have hdiag : ∀ i : Fin d, M₁ i i = M₂ i i := fun i ↦ by
    have hi := h (EuclideanGeometry.stdBasisVec i)
    simpa [EuclideanGeometry.inner_stdBasisVec_left, EuclideanGeometry.matVecMul_apply,
      EuclideanGeometry.stdBasisVec_apply] using hi
  ext i j
  by_cases hij : i = j
  · subst hij; exact hdiag i
  · have hsum := h (EuclideanGeometry.stdBasisVec i + EuclideanGeometry.stdBasisVec j)
    have hexp : ∀ M : Matrix (Fin d) (Fin d) ℝ, M.IsSymm →
        ⟪EuclideanGeometry.stdBasisVec i + EuclideanGeometry.stdBasisVec j,
          EuclideanGeometry.matVecMul M
            (EuclideanGeometry.stdBasisVec i + EuclideanGeometry.stdBasisVec j)⟫ =
        M i i + M j j + 2 * M i j := by
      intro M hM
      rw [EuclideanGeometry.matVecMul_add, inner_add_left, inner_add_right, inner_add_right]
      simp only [EuclideanGeometry.inner_stdBasisVec_left, EuclideanGeometry.matVecMul_apply,
        EuclideanGeometry.stdBasisVec_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hji : M j i = M i j := by simpa [Matrix.IsSymm] using congrFun (congrFun hM.eq i) j
      rw [hji]
      ring
    rw [hexp M₁ h₁, hexp M₂ h₂, hdiag i, hdiag j] at hsum
    linarith

private lemma euclideanHessian_quadPotential {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanGeometry.euclideanHessian
        (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪z, EuclideanGeometry.matVecMul M z⟫)
        x = M := by
  ext i j
  rw [EuclideanGeometry.euclideanHessian_apply]
  have hg :
      (fun y ↦ gradient
        (fun z ↦ (1 / 2 : ℝ) * ⟪z, EuclideanGeometry.matVecMul M z⟫) y i) =
      (fun y ↦ ∑ l : Fin d, M i l * y l) :=
    funext fun y ↦ by
      rw [gradient_quadPotential hM y, EuclideanGeometry.matVecMul_apply]
  rw [hg]
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ∑ l : Fin d, M i l * y l)
      (∑ l : Fin d, M i l • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l) x :=
    HasFDerivAt.fun_sum fun l _ ↦
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).hasFDerivAt.const_mul (M i l)
  rw [hd.fderiv]
  simp [PiLp.single_apply]

private lemma riccati_hjb_residual_eq
    {A Q P P_dot : Matrix (Fin dx) (Fin dx) ℝ}
    {B : Matrix (Fin dx) (Fin du) ℝ} {R : Matrix (Fin du) (Fin du) ℝ}
    {S : Matrix (Fin dx) (Fin dx) ℝ} {γ γ_dot : ℝ}
    (hR_unit : IsUnit R.det) (hPs : P.IsSymm)
    {v : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ} {t : ℝ}
    (hdv : ∀ x, deriv (fun s ↦ v s x) t =
      (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul P_dot x⟫ + γ_dot)
    (hv_eq : v t = fun x ↦ (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul P x⟫ + γ)
    (x : EuclideanSpace ℝ (Fin dx)) :
    deriv (fun s ↦ v s x) t +
      classicalHjbSpatialOp
        (fun z ↦ (1 / 2 : ℝ) * ⟪z, EuclideanGeometry.matVecMul Q z⟫)
        (fun z ↦ EuclideanGeometry.matVecMul A z)
        (fun _ ↦ B) R S (v t) x =
      (1 / 2 : ℝ) *
        ⟪x, EuclideanGeometry.matVecMul
          (P_dot + Aᵀ * P + P * A - P * B * R * Bᵀ * P + Q) x⟫ +
      (γ_dot + (1 / 2 : ℝ) * (Sᵀ * P).trace) := by
  have hgrad_v : gradient (v t) x = EuclideanGeometry.matVecMul P x := by
    rw [hv_eq, gradient_const_add_at γ, gradient_quadPotential hPs]
  have hhess_v : EuclideanGeometry.euclideanHessian (v t) x = P := by
    ext i j
    have hgrad_fn : gradient (v t) =
        gradient (fun z ↦ (1 / 2 : ℝ) * ⟪z, EuclideanGeometry.matVecMul P z⟫) :=
      funext fun z ↦ by rw [hv_eq, gradient_const_add_at γ]
    have hqh := congrFun (congrFun (euclideanHessian_quadPotential hPs x) i) j
    rw [EuclideanGeometry.euclideanHessian_apply] at hqh
    rw [EuclideanGeometry.euclideanHessian_apply, hgrad_fn]
    exact hqh
  have hdrift_term :
      ⟪EuclideanGeometry.matVecMul A x, EuclideanGeometry.matVecMul P x⟫ =
        (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (Aᵀ * P + P * A) x⟫ := by
    rw [EuclideanGeometry.inner_matVecMul_left, ← EuclideanGeometry.matVecMul_mul,
      EuclideanGeometry.add_matVecMul, inner_add_right,
      EuclideanGeometry.inner_matVecMul_right (P * A) x x,
      Matrix.transpose_mul, hPs.eq,
      real_inner_comm (EuclideanGeometry.matVecMul (Aᵀ * P) x) x]
    ring
  have hquad_term :
      invWeightedNormSq R
        (Matrix.toEuclideanLin (𝕜 := ℝ) (R * Bᵀ) (EuclideanGeometry.matVecMul P x)) =
        ⟪x, EuclideanGeometry.matVecMul (P * B * R * Bᵀ * P) x⟫ := by
    rw [invWeightedNormSq_mul_transpose_gradient (fun _ ↦ B) hR_unit x,
      EuclideanGeometry.inner_matVecMul_left,
      hPs.eq, ← EuclideanGeometry.matVecMul_mul, ← EuclideanGeometry.matVecMul_mul]
    simp only [Matrix.mul_assoc]
  rw [hdv x, classicalHjbSpatialOp_def, hgrad_v, hhess_v, hdrift_term, hquad_term]
  simp only [EuclideanGeometry.add_matVecMul, EuclideanGeometry.sub_matVecMul,
    inner_add_right, inner_sub_right]
  ring

private lemma integral_trace_eq_iff_hasDerivAt {g γ : ℝ → ℝ} {c_T T : ℝ}
    (hT : 0 < T) (hg_cont : ContinuousOn g (Icc 0 T))
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ γ t) :
    ((∀ ⦃t⦄, t ∈ Ioo 0 T → deriv γ t = -(1 / 2 : ℝ) * g t) ∧ γ T = c_T) ↔
      ∀ ⦃t⦄, t ∈ Icc 0 T → γ t = c_T + (1 / 2 : ℝ) * ∫ s in t..T, g s := by
  constructor
  · rintro ⟨hγ_ode, hγT⟩ t ht
    rcases ht.2.eq_or_lt with rfl | htT
    · simp [hγT]
    · have hint : IntervalIntegrable (fun s ↦ -(1 / 2 : ℝ) * g s) MeasureTheory.volume t T :=
        ((continuousOn_const.mul hg_cont).intervalIntegrable_of_Icc hT.le).mono_set
          (Set.uIcc_subset_uIcc (Set.mem_uIcc.mpr (Or.inl ht)) Set.right_mem_uIcc)
      have hsub_icc : Icc t T ⊆ Icc 0 T := Icc_subset_Icc_left ht.1
      have ha_tendsto : Filter.Tendsto γ (𝓝[>] t) (𝓝 (γ t)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsGT htT]
        exact ((hγ_cont.mono hsub_icc).continuousWithinAt ⟨le_rfl, htT.le⟩).mono_left
          (nhdsWithin_mono t Ioo_subset_Icc_self)
      have hb_tendsto : Filter.Tendsto γ (𝓝[<] T) (𝓝 (γ T)) := by
        rw [← nhdsWithin_Ioo_eq_nhdsLT htT]
        exact ((hγ_cont.mono hsub_icc).continuousWithinAt ⟨htT.le, le_rfl⟩).mono_left
          (nhdsWithin_mono T Ioo_subset_Icc_self)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto
        htT
        (fun s hs ↦ by
          have hs0T : s ∈ Ioo 0 T := ⟨lt_of_le_of_lt ht.1 hs.1, hs.2⟩
          simpa only [hγ_ode hs0T] using (hγ_diff hs0T).hasDerivAt)
        hint ha_tendsto hb_tendsto
      rw [intervalIntegral.integral_const_mul, hγT] at hftc
      linarith
  · intro hγ_int
    refine ⟨fun t ht ↦ ?_, by simpa using hγ_int ⟨hT.le, le_rfl⟩⟩
    have h0T : (0 : ℝ) ∈ Set.uIcc 0 T := Set.left_mem_uIcc
    have hTT : T ∈ Set.uIcc 0 T := Set.right_mem_uIcc
    have hint : IntervalIntegrable g MeasureTheory.volume 0 T :=
      hg_cont.intervalIntegrable_of_Icc hT.le
    have hsplit : ∀ s ∈ Ioo 0 T,
        γ s = (c_T + (1 / 2 : ℝ) * ∫ u in 0..T, g u) - (1 / 2 : ℝ) * ∫ u in 0..s, g u :=
      fun s hs ↦ by
        rw [hγ_int (Ioo_subset_Icc_self hs)]
        have hs_u : s ∈ Set.uIcc 0 T := Set.mem_uIcc.mpr (Or.inl (Ioo_subset_Icc_self hs))
        have hadd := intervalIntegral.integral_add_adjacent_intervals
          (hint.mono_set (Set.uIcc_subset_uIcc h0T hs_u))
          (hint.mono_set (Set.uIcc_subset_uIcc hs_u hTT))
        linarith
    have ht_u : t ∈ Set.uIcc 0 T := Set.mem_uIcc.mpr (Or.inl (Ioo_subset_Icc_self ht))
    have hprim : HasDerivAt (fun u ↦ ∫ x in 0..u, g x) (g t) t :=
      intervalIntegral.integral_hasDerivAt_right
        (hint.mono_set (Set.uIcc_subset_uIcc h0T ht_u))
        ((hg_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hg_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hprim_half :
        HasDerivAt (fun u ↦ (1 / 2 : ℝ) * ∫ x in 0..u, g x) ((1 / 2 : ℝ) * g t) t := by
      have hc : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 t := hasDerivAt_const t (1 / 2 : ℝ)
      convert (hc.hasFDerivAt.mul hprim.hasFDerivAt).hasDerivAt using 1
      simp
    have hd_rhs :
        HasDerivAt
          (fun s ↦ (c_T + (1 / 2 : ℝ) * ∫ u in 0..T, g u) - (1 / 2 : ℝ) * ∫ u in 0..s, g u)
          (-(1 / 2 : ℝ) * g t) t := by
      convert (hasDerivAt_const t (c_T + (1 / 2 : ℝ) * ∫ u in 0..T, g u)).sub hprim_half using 1
      ring
    have hev : γ =ᶠ[𝓝 t]
        fun s ↦ (c_T + (1 / 2 : ℝ) * ∫ u in 0..T, g u) - (1 / 2 : ℝ) * ∫ u in 0..s, g u := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact hsplit s hs
    exact (hd_rhs.congr_of_eventuallyEq hev).deriv

private lemma continuousOn_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    {s : Set α} (I : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousOn_finset_sum_euclid {α ι : Type*} {d : ℕ} [TopologicalSpace α]
    {s : Set α} (I : Finset ι) {f : ι → α → EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ I, ContinuousOn (f i) s) :
    ContinuousOn (fun x ↦ ∑ i ∈ I, f i x) s := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | @insert a I ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a I)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- **Multi-dimensional stochastic LQG differential Riccati verification**: for continuous matrix
curves $(A, B, Q, R, S)$ on $[0, T]$ ($T > 0$) with symmetric $Q(t)$ and symmetric invertible
$R(t)$, symmetric $P_T$, and $C^1$ symmetric $P \colon \mathbb{R} \to \mathbb{R}^{d_x \times d_x}$
and $C^1$ $\gamma \colon \mathbb{R} \to \mathbb{R}$, the quadratic value function
$v_t(x) := \frac{1}{2}\langle x, P(t) x \rangle + \gamma(t)$ is a classical HJB solution for
$q_t(x) = \frac{1}{2}\langle x, Q(t) x \rangle$, $b_t(x) = A(t) x$, $G_t(x) = B(t)$, and
$f(x) = \frac{1}{2}\langle x, P_T x \rangle + c_T$ if and only if
$$-\dot{P}(t) = A(t)^\top P(t) + P(t) A(t) - P(t) B(t) R(t) B(t)^\top P(t) + Q(t)$$
on $(0, T)$ with $P(T) = P_T$ and
$\gamma(t) = c_T + \frac{1}{2}\int_t^T \mathrm{tr}(S(s)^\top P(s))\,\mathrm{d}s$ on $[0, T]$. -/
theorem riccati_lqg_hjb_iff
    {A : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {B : ℝ → Matrix (Fin dx) (Fin du) ℝ}
    {Q : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {R : ℝ → Matrix (Fin du) (Fin du) ℝ}
    {S : ℝ → Matrix (Fin dx) (Fin dx) ℝ}
    {P_T : Matrix (Fin dx) (Fin dx) ℝ} {c_T T : ℝ}
    {P : ℝ → Matrix (Fin dx) (Fin dx) ℝ} {γ : ℝ → ℝ}
    (hT : 0 < T)
    (hS_cont : ContinuousOn S (Icc 0 T))
    (hQ_symm : ∀ ⦃t⦄, t ∈ Ioo 0 T → (Q t).IsSymm)
    (hR_symm : ∀ ⦃t⦄, t ∈ Ioo 0 T → (R t).IsSymm)
    (hR_unit : ∀ ⦃t⦄, t ∈ Ioo 0 T → IsUnit (R t).det)
    (hPT_symm : P_T.IsSymm)
    (hP_symm : ∀ ⦃t⦄, t ∈ Icc 0 T → (P t).IsSymm)
    (hP_cont : ContinuousOn P (Icc 0 T))
    (hP_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ P t)
    (hγ_cont : ContinuousOn γ (Icc 0 T))
    (hγ_diff : ∀ ⦃t⦄, t ∈ Ioo 0 T → DifferentiableAt ℝ γ t) :
    IsClassicalHjbSolution
        (fun t x ↦ (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (Q t) x⟫)
        (fun t x ↦ EuclideanGeometry.matVecMul (A t) x)
        (fun t _ ↦ B t) R S
        (fun x ↦ (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul P_T x⟫ + c_T)
        T (fun t x ↦ (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (P t) x⟫ + γ t) ↔
      (∀ ⦃t⦄, t ∈ Ioo 0 T →
        -deriv P t =
          (A t)ᵀ * P t + P t * A t - P t * B t * R t * (B t)ᵀ * P t + Q t) ∧
        P T = P_T ∧
        ∀ ⦃t⦄, t ∈ Icc 0 T →
          γ t = c_T + (1 / 2 : ℝ) * ∫ s in t..T, ((S s)ᵀ * P s).trace := by
  let v : ℝ → EuclideanSpace ℝ (Fin dx) → ℝ :=
    fun t x ↦ (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (P t) x⟫ + γ t
  have hfst_maps : MapsTo (Prod.fst : ℝ × EuclideanSpace ℝ (Fin dx) → ℝ)
      (Icc 0 T ×ˢ univ) (Icc 0 T) := fun _ hp ↦ hp.1
  have hv_cont : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ) := by
    have hMv : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin dx) ↦
        EuclideanGeometry.matVecMul (P p.1) p.2) (Icc 0 T ×ˢ univ) := by
      have hdecomp :
          (fun p : ℝ × EuclideanSpace ℝ (Fin dx) ↦ EuclideanGeometry.matVecMul (P p.1) p.2) =
            fun p ↦ ∑ i : Fin dx,
              (∑ j : Fin dx, P p.1 i j * p.2 j) • EuclideanGeometry.stdBasisVec i := by
        ext p i
        simp [EuclideanGeometry.matVecMul_apply, EuclideanGeometry.stdBasisVec_apply]
      rw [hdecomp]
      refine continuousOn_finset_sum_euclid _ fun i _ ↦ ?_
      exact (continuousOn_finset_sum_real _ fun j _ ↦
        ((continuous_apply_apply i j).comp_continuousOn
          (hP_cont.comp continuousOn_fst hfst_maps)).mul
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin dx ↦ ℝ) j).continuous.comp_continuousOn
            continuousOn_snd)).smul continuousOn_const
    exact (continuousOn_const.mul (continuousOn_snd.inner hMv)).add
      (hγ_cont.comp continuousOn_fst hfst_maps)
  have hv_cd : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, ContDiffAt ℝ 2 (v t) x := fun t _ x ↦
    ((quadPotential_contDiff (P t)).contDiffAt.of_le le_top).add contDiffAt_const
  have hP_entry_hasDeriv : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ i j : Fin dx,
      HasDerivAt (fun s ↦ P s i j) (deriv P t i j) t := by
    intro t ht i j
    let P' : ℝ → Fin dx → Fin dx → ℝ := P
    have hP'_diff : DifferentiableAt ℝ P' t := hP_diff ht
    have h1 : HasDerivAt (fun s ↦ P' s i) (fderiv ℝ P' t 1 i) t := by
      have hev1 : HasFDerivAt (fun M : Fin dx → Fin dx → ℝ ↦ M i)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dx ↦ Fin dx → ℝ) i) (P' t) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dx ↦ Fin dx → ℝ) i).hasFDerivAt
      exact (hev1.comp t hP'_diff.hasFDerivAt).hasDerivAt
    have h2 : HasDerivAt (fun s ↦ P' s i j) (fderiv ℝ P' t 1 i j) t := by
      have hev2 : HasFDerivAt (fun r : Fin dx → ℝ ↦ r j)
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dx ↦ ℝ) j) (P' t i) :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin dx ↦ ℝ) j).hasFDerivAt
      exact hev2.comp_hasDerivAt t h1
    convert h2 using 1
    simp only [deriv]
    rfl
  have hMv_hasDeriv : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ (x : EuclideanSpace ℝ (Fin dx)),
      HasDerivAt (fun s ↦ EuclideanGeometry.matVecMul (P s) x)
        (EuclideanGeometry.matVecMul (deriv P t) x) t := by
    intro t ht x
    have hdecomp :
        (fun s ↦ EuclideanGeometry.matVecMul (P s) x) =
          fun s ↦ ∑ i : Fin dx,
            (∑ j : Fin dx, P s i j * x j) • EuclideanGeometry.stdBasisVec i := by
      ext s i
      simp [EuclideanGeometry.matVecMul_apply, EuclideanGeometry.stdBasisVec_apply]
    have hrhs :
        EuclideanGeometry.matVecMul (deriv P t) x =
          ∑ i : Fin dx,
            (∑ j : Fin dx, deriv P t i j * x j) • EuclideanGeometry.stdBasisVec i := by
      ext i
      simp [EuclideanGeometry.matVecMul_apply, EuclideanGeometry.stdBasisVec_apply]
    rw [hdecomp, hrhs]
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hrow_hd :
        HasDerivAt (fun s ↦ ∑ j : Fin dx, P s i j * x j)
          (∑ j : Fin dx, deriv P t i j * x j) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hcx : HasDerivAt (fun _ : ℝ ↦ x j) 0 t := hasDerivAt_const t (x j)
      convert ((hP_entry_hasDeriv ht i j).hasFDerivAt.mul hcx.hasFDerivAt).hasDerivAt using 1
      simp; ring
    convert (hrow_hd.hasFDerivAt.smul_const (EuclideanGeometry.stdBasisVec i)).hasDerivAt using 1
    simp
  have hv_sdiff : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x, DifferentiableAt ℝ (fun s ↦ v s x) t := fun t ht x ↦
    (((differentiableAt_const x).inner ℝ (hMv_hasDeriv ht x).differentiableAt).const_mul
      (1 / 2 : ℝ)).add (hγ_diff ht)
  have hdv : ∀ ⦃t⦄, t ∈ Ioo 0 T → ∀ x,
      deriv (fun s ↦ v s x) t =
        (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (deriv P t) x⟫ + deriv γ t := by
    intro t ht x
    have hd : HasDerivAt (fun s ↦ v s x)
        ((1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (deriv P t) x⟫ + deriv γ t) t := by
      have hinner : HasDerivAt (fun s ↦ ⟪x, EuclideanGeometry.matVecMul (P s) x⟫)
          (⟪x, EuclideanGeometry.matVecMul (deriv P t) x⟫ +
            ⟪(0 : EuclideanSpace ℝ (Fin dx)), EuclideanGeometry.matVecMul (P t) x⟫) t :=
        (hasDerivAt_const t x).inner ℝ (hMv_hasDeriv ht x)
      have hc : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 t := hasDerivAt_const t (1 / 2 : ℝ)
      have h1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (P s) x⟫)
          ((1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (deriv P t) x⟫) t := by
        convert (hc.hasFDerivAt.mul hinner.hasFDerivAt).hasDerivAt using 1
        simp
      convert h1.add (hγ_diff ht).hasDerivAt using 1
    exact hd.deriv
  have htr_cont : ContinuousOn (fun s ↦ ((S s)ᵀ * P s).trace) (Icc 0 T) := by
    have htr_eq : (fun s ↦ ((S s)ᵀ * P s).trace) =
        fun s ↦ ∑ i : Fin dx, ∑ j : Fin dx, S s j i * P s j i :=
      funext fun s ↦ by simp [Matrix.trace, Matrix.mul_apply]
    rw [htr_eq]
    exact continuousOn_finset_sum_real _ fun i _ ↦ continuousOn_finset_sum_real _ fun j _ ↦
      ((continuous_apply_apply j i).comp_continuousOn hS_cont).mul
        ((continuous_apply_apply j i).comp_continuousOn hP_cont)
  constructor
  · intro hsol
    have hγ_ode : ∀ ⦃t⦄, t ∈ Ioo 0 T →
        deriv γ t = -(1 / 2 : ℝ) * ((S t)ᵀ * P t).trace := by
      intro t ht
      have h0 := hsol.2.2.2.1 ht 0
      rw [riccati_hjb_residual_eq (hR_unit ht) (hP_symm (Ioo_subset_Icc_self ht)) (hdv ht) rfl 0]
        at h0
      simp only [inner_zero_left, mul_zero, zero_add] at h0
      linarith
    have hP_ode : ∀ ⦃t⦄, t ∈ Ioo 0 T →
        -deriv P t = (A t)ᵀ * P t + P t * A t - P t * B t * R t * (B t)ᵀ * P t + Q t := by
      intro t ht
      have hPs : (P t).IsSymm := hP_symm (Ioo_subset_Icc_self ht)
      have hdP_symm : (deriv P t).IsSymm := by
        ext i j
        rw [Matrix.transpose_apply, ← (hP_entry_hasDeriv ht j i).deriv,
          ← (hP_entry_hasDeriv ht i j).deriv]
        have hev : (fun s ↦ P s j i) =ᶠ[𝓝 t] (fun s ↦ P s i j) := by
          filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
          exact congrFun (congrFun (hP_symm hs).eq i) j
        exact hev.deriv_eq
      have hAP_symm : ((A t)ᵀ * P t + P t * A t).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_transpose, hPs.eq, add_comm]
      have hPBR_symm : (P t * B t * R t * (B t)ᵀ * P t).IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
          Matrix.transpose_mul, Matrix.transpose_transpose, hPs.eq, (hR_symm ht).eq]
        simp only [Matrix.mul_assoc]
      have hE_symm :
          (deriv P t + (A t)ᵀ * P t + P t * A t -
            P t * B t * R t * (B t)ᵀ * P t + Q t).IsSymm := by
        have h1 : (deriv P t + ((A t)ᵀ * P t + P t * A t) -
            P t * B t * R t * (B t)ᵀ * P t + Q t).IsSymm :=
          ((hdP_symm.add hAP_symm).sub hPBR_symm).add (hQ_symm ht)
        simpa only [add_assoc] using h1
      have hE_zero :=
        eq_of_isSymm_of_forall_inner_matVecMul_eq hE_symm Matrix.isSymm_zero fun x ↦ by
          have h0 := hsol.2.2.2.1 ht x
          rw [riccati_hjb_residual_eq (hR_unit ht) hPs (hdv ht) rfl x, hγ_ode ht] at h0
          simp only [EuclideanGeometry.matVecMul_zero_matrix, inner_zero_right]
          linarith
      rw [neg_eq_iff_add_eq_zero]
      abel_nf at hE_zero ⊢
      exact hE_zero
    have hγT : γ T = c_T := by
      have h0 := hsol.2.2.2.2 0
      dsimp only [v] at h0
      simpa only [inner_zero_left, mul_zero, zero_add] using h0
    have hPT : P T = P_T := by
      refine eq_of_isSymm_of_forall_inner_matVecMul_eq
        (hP_symm ⟨hT.le, le_rfl⟩) hPT_symm fun x ↦ ?_
      have hx := hsol.2.2.2.2 x
      dsimp only [v] at hx
      rw [hγT] at hx
      linarith
    exact ⟨hP_ode, hPT,
      (integral_trace_eq_iff_hasDerivAt hT htr_cont hγ_cont hγ_diff).mp ⟨hγ_ode, hγT⟩⟩
  · rintro ⟨hP_ode, hPT, hγ_int⟩
    obtain ⟨hγ_ode, hγT⟩ :=
      (integral_trace_eq_iff_hasDerivAt hT htr_cont hγ_cont hγ_diff).mpr hγ_int
    refine ⟨hv_cont, hv_cd, hv_sdiff, fun t ht x ↦ ?_, fun x ↦ ?_⟩
    · have hP_zero :
          deriv P t + (A t)ᵀ * P t + P t * A t -
            P t * B t * R t * (B t)ᵀ * P t + Q t = 0 := by
        have h1 := hP_ode ht
        rw [neg_eq_iff_add_eq_zero] at h1
        abel_nf at h1 ⊢
        exact h1
      rw [riccati_hjb_residual_eq (hR_unit ht) (hP_symm (Ioo_subset_Icc_self ht)) (hdv ht) rfl x,
        hP_zero, hγ_ode ht]
      simp only [EuclideanGeometry.matVecMul_zero_matrix, inner_zero_right]
      ring
    · dsimp only [v]
      rw [hPT, hγT]

/-- Stationary $1$-dimensional LQG value function
$v_t(x) = \frac{1}{2}\|x\|^2 + \frac{1 - t}{2}$ on $[0, 1] \times \mathbb{R}^1$ associated to
$A = 0$, $B = I_1$, $Q = I_1$, $R = I_1$, $S = I_1$, $P_T = I_1$, and $c_T = 0$. -/
@[expose] noncomputable def lqgUnitValue (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫ +
    (1 - t) / 2

/-- `Optimization.lqgUnitValue` is a classical HJB solution on $[0, 1] \times \mathbb{R}^1$ for
the non-degenerate unit LQG problem. -/
theorem isClassicalHjbSolution_lqgUnitValue :
    IsClassicalHjbSolution
      (fun _ x ↦ (1 / 2 : ℝ) *
        ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫)
      (fun _ x ↦ EuclideanGeometry.matVecMul (0 : Matrix (Fin 1) (Fin 1) ℝ) x)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun x ↦ (1 / 2 : ℝ) *
        ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫ + 0)
      1 lqgUnitValue := by
  have hiff := riccati_lqg_hjb_iff (dx := 1) (du := 1)
    (A := fun _ ↦ 0) (B := fun _ ↦ 1) (Q := fun _ ↦ 1)
    (R := fun _ ↦ 1) (S := fun _ ↦ 1) (P_T := 1) (c_T := 0) (T := 1)
    (P := fun _ ↦ 1) (γ := fun t ↦ (1 - t) / 2)
    zero_lt_one continuousOn_const
    (fun _ _ ↦ Matrix.isSymm_one) (fun _ _ ↦ Matrix.isSymm_one)
    (fun _ _ ↦ by simp) Matrix.isSymm_one (fun _ _ ↦ Matrix.isSymm_one) continuousOn_const
    (fun _ _ ↦ differentiableAt_const _)
    ((continuous_const.sub continuous_id).div_const 2).continuousOn
    (fun t _ ↦ by
      have hd1 : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
      have hc : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 t := hasDerivAt_const t (1 / 2 : ℝ)
      have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-(1 / 2 : ℝ)) t := by
        convert (hc.hasFDerivAt.mul hd1.hasFDerivAt).hasDerivAt using 1
        · ext s; simp [Pi.mul_apply]; ring
        · simp
      exact hd2.differentiableAt)
  change IsClassicalHjbSolution _ _ _ _ _ _ 1
    (fun t x ↦ (1 / 2 : ℝ) *
      ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫ + (1 - t) / 2)
  rw [hiff]
  refine ⟨fun t _ ↦ ?_, rfl, fun t ht ↦ ?_⟩
  · have hconst :
        (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
          fun _ : ℝ ↦ (fun (_ _ : Fin 1) ↦ (1 : ℝ)) :=
      funext fun _ ↦ by ext i j; fin_cases i; fin_cases j; simp
    have hd0 : deriv (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) t = 0 := by
      have hfd : fderiv ℝ (fun _ : ℝ ↦ (fun (_ _ : Fin 1) ↦ (1 : ℝ))) t = 0 :=
        fderiv_const_apply (c := (fun (_ _ : Fin 1) ↦ (1 : ℝ)))
      have hstep : fderiv ℝ (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) t 1 =
          fderiv ℝ (fun _ : ℝ ↦ (fun (_ _ : Fin 1) ↦ (1 : ℝ))) t 1 := by
        rw [hconst]
        rfl
      change fderiv ℝ (fun _ : ℝ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) t 1 =
        (0 : Fin 1 → Fin 1 → ℝ)
      rw [hstep, hfd]
      rfl
    rw [hd0]
    ext i j
    fin_cases i
    fin_cases j
    simp
  · simp [intervalIntegral.integral_of_le ht.2, sub_nonneg.mpr ht.2]
    ring

/-- `Optimization.lqgUnitValue` belongs to Tychonoff's quadratic-exponential growth class on
$[0, 1] \times \mathbb{R}^1$. -/
theorem hasTychonoffGrowthOn_lqgUnitValue : TauCeti.PDE.HasTychonoffGrowthOn lqgUnitValue 1 := by
  rw [TauCeti.PDE.hasTychonoffGrowthOn_iff]
  refine ⟨1, zero_le_one, 1, zero_le_one, fun t ht x ↦ ?_⟩
  have hnonneg : 0 ≤ lqgUnitValue t x := by
    dsimp only [lqgUnitValue]
    rw [EuclideanGeometry.matVecMul_one, real_inner_self_eq_norm_sq]
    linarith [sq_nonneg ‖x‖, ht.2]
  rw [abs_of_nonneg hnonneg]
  dsimp only [lqgUnitValue]
  rw [EuclideanGeometry.matVecMul_one, real_inner_self_eq_norm_sq]
  have hexp : ‖x‖ ^ 2 + 1 ≤ Real.exp (1 * ‖x‖ ^ 2) := by
    simpa only [one_mul] using Real.add_one_le_exp (‖x‖ ^ 2)
  linarith [ht.1, ht.2, sq_nonneg ‖x‖]

/-- The spatial gradient $y_t(x) = \nabla v_t(x) = x$ of `Optimization.lqgUnitValue` solves the
reverse-time Pontryagin PDE on $[0, 1] \times \mathbb{R}^1$. -/
theorem isPontryaginPdeSolution_gradient_lqgUnitValue :
    IsPontryaginPdeSolution
      (fun _ x ↦ (1 / 2 : ℝ) *
        ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫)
      (fun _ x ↦ EuclideanGeometry.matVecMul (0 : Matrix (Fin 1) (Fin 1) ℝ) x)
      (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (fun x ↦ (1 / 2 : ℝ) *
        ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫ + 0)
      1 (fun t ↦ gradient (lqgUnitValue t)) := by
  have hgrad_eq : ∀ t : ℝ, gradient (lqgUnitValue t) = fun x ↦ x := fun t ↦ funext fun x ↦ by
    have hsplit : lqgUnitValue t =
        fun z ↦ (1 / 2 : ℝ) *
          ⟪z, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) z⟫ + (1 - t) / 2 := rfl
    rw [hsplit, gradient_const_add_at ((1 - t) / 2),
      gradient_quadPotential Matrix.isSymm_one, EuclideanGeometry.matVecMul_one]
  have hdv_eq : ∀ (t : ℝ) (z : EuclideanSpace ℝ (Fin 1)),
      deriv (fun s ↦ lqgUnitValue s z) t = -(1 / 2 : ℝ) := fun t z ↦ by
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    have hc : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ)) 0 t := hasDerivAt_const t (1 / 2 : ℝ)
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - s) / 2) (-(1 / 2 : ℝ)) t := by
      convert (hc.hasFDerivAt.mul hd_sub.hasFDerivAt).hasDerivAt using 1
      · ext s; simp [Pi.mul_apply]; ring
      · simp
    have hd : HasDerivAt (fun s ↦ lqgUnitValue s z) (-(1 / 2 : ℝ)) t := by
      dsimp only [lqgUnitValue]
      convert (hasDerivAt_const t ((1 / 2 : ℝ) *
        ⟪z, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) z⟫)).add hd1 using 1
      ring
    exact hd.deriv
  have hzero_vec :
      (fun x : EuclideanSpace ℝ (Fin 1) ↦
        EuclideanGeometry.matVecMul (0 : Matrix (Fin 1) (Fin 1) ℝ) x) = fun _ ↦ 0 :=
    funext fun x ↦ by ext i; simp
  refine isClassicalHjbSolution_lqgUnitValue.gradient_isPontryaginPdeSolution
    (fun _ _ x ↦ ((quadPotential_contDiff (1 : Matrix (Fin 1) (Fin 1) ℝ)).contDiffAt.of_le
      (by decide : (1 : WithTop ℕ∞) ≤ ⊤)).differentiableAt one_ne_zero)
    (fun _ _ x ↦ by rw [hzero_vec]; exact differentiableAt_const _)
    (fun _ _ _ ↦ differentiableAt_const _)
    (fun _ _ ↦ Matrix.isSymm_one)
    (fun _ _ ↦ by simp)
    (fun _ _ x ↦ ((quadPotential_contDiff (1 : Matrix (Fin 1) (Fin 1) ℝ)).contDiffAt.of_le
      le_top).add contDiffAt_const)
    (fun _ _ _ ↦ by simp only [hgrad_eq]; exact differentiableAt_const _)
    (fun t _ _ ↦ by
      rw [show (fun z ↦ deriv (fun s ↦ lqgUnitValue s z) t) = fun _ ↦ -(1 / 2 : ℝ) from
        funext fun z ↦ hdv_eq t z]
      exact differentiableAt_const _)
    (fun t _ _ ↦ by
      rw [show (fun z ↦ deriv (fun s ↦ lqgUnitValue s z) t) = fun _ ↦ -(1 / 2 : ℝ) from
        funext fun z ↦ hdv_eq t z]
      simp only [hgrad_eq, deriv_const', gradient_const_fn])

/-- Non-degenerate existence witness on $\mathbb{R}^1$ over $[0, 1]$ exhibiting positive definite
control and diffusion weights $R = I_1$, $S = I_1$, a classical HJB solution in the Tychonoff
growth class, and a conservative solution of the reverse-time Pontryagin PDE. -/
theorem exists_isClassicalHjbSolution_lqg_fin_one :
    ∃ (R S : Matrix (Fin 1) (Fin 1) ℝ) (v : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      R.PosDef ∧ S.PosDef ∧
        IsClassicalHjbSolution
          (fun _ x ↦ (1 / 2 : ℝ) *
            ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫)
          (fun _ x ↦ EuclideanGeometry.matVecMul (0 : Matrix (Fin 1) (Fin 1) ℝ) x)
          (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ R) (fun _ ↦ S)
          (fun x ↦ (1 / 2 : ℝ) *
            ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫ + 0)
          1 v ∧
        TauCeti.PDE.HasTychonoffGrowthOn v 1 ∧
        IsPontryaginPdeSolution
          (fun _ x ↦ (1 / 2 : ℝ) *
            ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫)
          (fun _ x ↦ EuclideanGeometry.matVecMul (0 : Matrix (Fin 1) (Fin 1) ℝ) x)
          (fun _ _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
          (fun _ ↦ R) (fun _ ↦ S)
          (fun x ↦ (1 / 2 : ℝ) *
            ⟪x, EuclideanGeometry.matVecMul (1 : Matrix (Fin 1) (Fin 1) ℝ) x⟫ + 0)
          1 (fun t ↦ gradient (v t)) :=
  ⟨1, 1, lqgUnitValue, Matrix.PosDef.one, Matrix.PosDef.one,
    isClassicalHjbSolution_lqgUnitValue, hasTychonoffGrowthOn_lqgUnitValue,
    isPontryaginPdeSolution_gradient_lqgUnitValue⟩

end BackwardTychonoffAndLqg

end Optimization
