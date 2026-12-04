module

public import PaperLib.NumericalAnalysis.NeuralNetwork.WideNTKHessian
public import PaperLib.Optimization.FirstOrder.PolyakLojasiewiczSGD

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Tangent-Kernel Perturbation and Local Polyak–Łojasiewicz Stability for Wide Networks

Under standard Lean axioms, this module combines the $O(m^{-1/2})$ second Fréchet derivative
operator-norm bound (`NeuralNetwork.norm_secondDeriv_ntkEval_le`) with local Polyak–Łojasiewicz
theory (`Optimization.IsPolyakLojasiewiczOn`) to establish:

1. **Gradient perturbation on parameter balls** (`NeuralNetwork.norm_ntkGrad_sub_le_of_ball`):
   uniform $O(R / \sqrt{m})$ stability of `ntkGrad` on `Metric.closedBall θ₀ R`.
2. **Empirical NTK entrywise and Rayleigh-quotient stability**:
   `NeuralNetwork.abs_ntkTangentKernel_entry_sub_le`,
   `NeuralNetwork.abs_quadraticForm_ntkTangentKernel_sub_le`, and
   `NeuralNetwork.eigenvalue_lower_bound_ntkTangentKernel`.
3. **Local Polyak–Łojasiewicz stability for wide networks**:
   `NeuralNetwork.isPolyakLojasiewiczOn_half_norm_sq_ntkEval` and explicit polynomial minimum-width
   sufficient condition `NeuralNetwork.minHiddenWidth_ntkKernelPerturbBalanced_le`.
-/

@[expose] public section

open MeasureTheory Matrix Real Set
open scoped BigOperators NNReal RealInnerProductSpace

namespace NeuralNetwork

section Stability

/-- Gradient perturbation bound `‖ntkGrad ρ d θ x - ntkGrad ρ d θ₀ x‖ ≤ (C_Hess / √m) * R`
for balanced-width NTK networks on `Metric.closedBall θ₀ R`. -/
theorem norm_ntkGrad_sub_le_of_ball {ρ : ℝ → ℝ} {L : ℕ} (hL : 2 ≤ L) {d : Fin (L + 1) → ℕ}
    (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1) {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ}
    (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hρ : ContDiff ℝ 2 ρ)
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {x : EuclideanSpace ℝ (Fin (d 0))}
    (hwc : IsNTKWellConditioned ρ d θ₀ x Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ‖x‖ ≤ Bₓ) :
    ‖ntkGrad ρ d θ x - ntkGrad ρ d θ₀ x‖ ≤
      (ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)) * R := by
  set F : NTKParamSpace d → ℝ := fun ϑ ↦ ntkEval ρ d ϑ x
  have hF : ContDiff ℝ 2 F := contDiff_ntkEval_param d hρ x
  have hF1 : ContDiff ℝ 1 (fderiv ℝ F) := hF.fderiv_right (by norm_num)
  have hdiff1 : Differentiable ℝ (fderiv ℝ F) := hF1.differentiable one_ne_zero
  let M : ℝ :=
    ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R / Real.sqrt (minHiddenWidth d)
  have hm_pos : (0 : ℝ) < Real.sqrt (minHiddenWidth d) :=
    Real.sqrt_pos.mpr (by exact_mod_cast minHiddenWidth_pos hL hd)
  have hB₀_nn : 0 ≤ B₀ := (abs_nonneg _).trans hB₀
  have hB₁_nn : 0 ≤ B₁ := (abs_nonneg _).trans (hB₁ 0)
  have hB₂_nn : 0 ≤ B₂ := (abs_nonneg _).trans (hB₂ 0)
  have hBₓ_nn : 0 ≤ Bₓ := (norm_nonneg _).trans hx
  have hκ_nn : 0 ≤ κ := zero_le_one.trans hκ
  have hΛ₀_nn : 0 ≤ Λ₀ := by
    let l0 : Fin L := ⟨0, by omega⟩
    have hsq_pos : 0 < Real.sqrt (max (d l0.castSucc : ℝ) (d l0.succ)) :=
      Real.sqrt_pos.mpr (lt_of_lt_of_le (by exact_mod_cast hd l0.castSucc) (le_max_left _ _))
    exact nonneg_of_mul_nonneg_left ((norm_nonneg _).trans (hwc.1 l0).1) hsq_pos
  have hγ₀_nn : 0 ≤ γ₀ := by
    let l0 : Fin L := ⟨0, by omega⟩
    exact (div_le_div_iff_of_pos_right hm_pos).mp
      (by simpa only [zero_div] using (norm_nonneg _).trans (hwc.2 l0))
  have hM_nn : 0 ≤ M :=
    div_nonneg (ntkHessianBoundBalanced_nonneg L hκ_nn hB₀_nn hB₁_nn hB₂_nn hBₓ_nn hΛ₀_nn hγ₀_nn hR)
      hm_pos.le
  have hdist : ‖θ - θ₀‖ ≤ R := by simpa [Metric.mem_closedBall, dist_eq_norm] using hθ
  have hiso : ‖ntkGrad ρ d θ x - ntkGrad ρ d θ₀ x‖ = ‖fderiv ℝ F θ - fderiv ℝ F θ₀‖ := by
    rw [ntkGrad_def, ntkGrad_def, ← map_sub, LinearIsometryEquiv.norm_map]
  rw [hiso]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hM_nn hR) fun u ↦ ?_
  let v : NTKParamSpace d := θ - θ₀
  let φ : ℝ → ℝ := fun t ↦ fderiv ℝ F (θ₀ + t • v) u
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt φ (fderiv ℝ (fderiv ℝ F) (θ₀ + t • v) v u) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ θ₀ + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add θ₀
    have hd1 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (θ₀ + t • v)) (θ₀ + t • v) :=
      (hdiff1 (θ₀ + t • v)).hasFDerivAt
    exact (ContinuousLinearMap.apply ℝ ℝ u).hasFDerivAt.comp_hasDerivAt t
      (hd1.comp_hasDerivAt t hline)
  have hφ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fderiv ℝ F) (θ₀ + t • v) v u‖ ≤ (M * R) * ‖u‖ := by
    intro t ht
    have hmem : θ₀ + t • v ∈ Metric.closedBall θ₀ R := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg ht.1]
      calc t * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg v)
        _ = ‖θ - θ₀‖ := one_mul _
        _ ≤ R := hdist
    have hH := norm_secondDeriv_ntkEval_le hL hd hd_out hκ hbal hρ hB₀ hB₁ hB₂ hwc hR hmem hx
    calc ‖fderiv ℝ (fderiv ℝ F) (θ₀ + t • v) v u‖
        ≤ ‖fderiv ℝ (fderiv ℝ F) (θ₀ + t • v) v‖ * ‖u‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖fderiv ℝ (fderiv ℝ F) (θ₀ + t • v)‖ * ‖v‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg u)
      _ ≤ (M * R) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul hH hdist (norm_nonneg v) hM_nn) (norm_nonneg u)
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t ht ↦ (hφ_deriv t ht).hasDerivWithinAt) hφ_bound
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  have hφ1 : φ 1 = fderiv ℝ F θ u := by
    dsimp [φ, v]
    rw [one_smul, add_sub_cancel]
  have hφ0 : φ 0 = fderiv ℝ F θ₀ u := by
    dsimp [φ]
    rw [zero_smul, add_zero]
  rw [sub_apply, ← hφ1, ← hφ0]
  calc ‖φ 1 - φ 0‖ ≤ (M * R) * ‖u‖ * ‖(1 : ℝ) - 0‖ := hmvt
    _ = M * R * ‖u‖ := by simp [mul_assoc]

/-- Entrywise perturbation bound for the empirical Neural Tangent Kernel `ntkTangentKernel` on
`Metric.closedBall θ₀ R`. -/
theorem abs_ntkTangentKernel_entry_sub_le {ρ : ℝ → ℝ} {L N : ℕ} (hL : 2 ≤ L)
    {d : Fin (L + 1) → ℕ} (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1)
    {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hρ : ContDiff ℝ 2 ρ)
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {xs : Fin N → EuclideanSpace ℝ (Fin (d 0))}
    (hwc : ∀ i : Fin N, IsNTKWellConditioned ρ d θ₀ (xs i) Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ∀ i : Fin N, ‖xs i‖ ≤ Bₓ)
    (i j : Fin N) :
    |ntkTangentKernel ρ d xs θ i j - ntkTangentKernel ρ d xs θ₀ i j| ≤
      let Δ :=
        ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R * R / Real.sqrt (minHiddenWidth d)
      let G₀ := ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀
      Δ * (2 * G₀ + Δ) := by
  dsimp only
  set Δ := ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R * R / Real.sqrt (minHiddenWidth d)
  set G₀ := ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀
  have hG_i : ‖ntkGrad ρ d θ₀ (xs i)‖ ≤ G₀ :=
    norm_ntkGrad_le_of_ball hL hd hd_out hκ hbal hρ hB₀ hB₁ (hwc i).1 (hx i)
  have hdiff_i : ‖ntkGrad ρ d θ (xs i) - ntkGrad ρ d θ₀ (xs i)‖ ≤ Δ := by
    have h := norm_ntkGrad_sub_le_of_ball hL hd hd_out hκ hbal hρ hB₀ hB₁ hB₂
      (hwc i) hR hθ (hx i)
    convert h using 1
    dsimp [Δ]; ring
  have hdiff_j : ‖ntkGrad ρ d θ (xs j) - ntkGrad ρ d θ₀ (xs j)‖ ≤ Δ := by
    have h := norm_ntkGrad_sub_le_of_ball hL hd hd_out hκ hbal hρ hB₀ hB₁ hB₂
      (hwc j) hR hθ (hx j)
    convert h using 1
    dsimp [Δ]; ring
  have hG_j_θ : ‖ntkGrad ρ d θ (xs j)‖ ≤ G₀ + Δ := by
    have hG_j : ‖ntkGrad ρ d θ₀ (xs j)‖ ≤ G₀ :=
      norm_ntkGrad_le_of_ball hL hd hd_out hκ hbal hρ hB₀ hB₁ (hwc j).1 (hx j)
    calc ‖ntkGrad ρ d θ (xs j)‖
        = ‖(ntkGrad ρ d θ (xs j) - ntkGrad ρ d θ₀ (xs j)) + ntkGrad ρ d θ₀ (xs j)‖ := by
          rw [sub_add_cancel]
      _ ≤ ‖ntkGrad ρ d θ (xs j) - ntkGrad ρ d θ₀ (xs j)‖ + ‖ntkGrad ρ d θ₀ (xs j)‖ :=
          norm_add_le _ _
      _ ≤ Δ + G₀ := add_le_add hdiff_j hG_j
      _ = G₀ + Δ := by ring
  rw [ntkTangentKernel_apply, ntkTangentKernel_apply]
  have hsplit : ⟪ntkGrad ρ d θ (xs i), ntkGrad ρ d θ (xs j)⟫ -
      ⟪ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ₀ (xs j)⟫ =
      ⟪ntkGrad ρ d θ (xs i) - ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j)⟫ +
        ⟪ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j) - ntkGrad ρ d θ₀ (xs j)⟫ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [hsplit]
  have h1 : |⟪ntkGrad ρ d θ (xs i) - ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j)⟫| ≤
      Δ * (G₀ + Δ) :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hdiff_i hG_j_θ (norm_nonneg _) ((norm_nonneg _).trans hdiff_i))
  have h2 : |⟪ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j) - ntkGrad ρ d θ₀ (xs j)⟫| ≤
      G₀ * Δ :=
    (abs_real_inner_le_norm _ _).trans
      (mul_le_mul hG_i hdiff_j (norm_nonneg _) ((norm_nonneg _).trans hG_i))
  calc |⟪ntkGrad ρ d θ (xs i) - ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j)⟫ +
          ⟪ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j) - ntkGrad ρ d θ₀ (xs j)⟫|
      ≤ |⟪ntkGrad ρ d θ (xs i) - ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j)⟫| +
          |⟪ntkGrad ρ d θ₀ (xs i), ntkGrad ρ d θ (xs j) - ntkGrad ρ d θ₀ (xs j)⟫| :=
        abs_add_le _ _
    _ ≤ Δ * (G₀ + Δ) + G₀ * Δ := add_le_add h1 h2
    _ = Δ * (2 * G₀ + Δ) := by ring

/-- Quadratic-form (Rayleigh quotient) perturbation bound for `ntkTangentKernel` on
`Metric.closedBall θ₀ R`. -/
theorem abs_quadraticForm_ntkTangentKernel_sub_le {ρ : ℝ → ℝ} {L N : ℕ} (hL : 2 ≤ L)
    {d : Fin (L + 1) → ℕ} (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1)
    {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hρ : ContDiff ℝ 2 ρ)
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {xs : Fin N → EuclideanSpace ℝ (Fin (d 0))}
    (hwc : ∀ i : Fin N, IsNTKWellConditioned ρ d θ₀ (xs i) Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ∀ i : Fin N, ‖xs i‖ ≤ Bₓ)
    (v : EuclideanSpace ℝ (Fin N)) :
    |⟪v, (ntkTangentKernel ρ d xs θ - ntkTangentKernel ρ d xs θ₀).toEuclideanLin v⟫| ≤
      ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R (minHiddenWidth d) * ‖v‖ ^ 2 := by
  by_cases hN : N = 0
  · subst hN
    have hv : v = 0 := Subsingleton.elim _ _
    subst hv
    simp
  have hpos : 0 < N := Nat.pos_of_ne_zero hN
  let E :=
    let Δ := ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R * R / Real.sqrt (minHiddenWidth d)
    let G₀ := ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀
    Δ * (2 * G₀ + Δ)
  have hE_nn : 0 ≤ E :=
    (abs_nonneg _).trans (abs_ntkTangentKernel_entry_sub_le hL hd hd_out hκ hbal hρ hB₀ hB₁ hB₂
      hwc hR hθ hx ⟨0, hpos⟩ ⟨0, hpos⟩)
  have hquad :
      ⟪v, (ntkTangentKernel ρ d xs θ - ntkTangentKernel ρ d xs θ₀).toEuclideanLin v⟫ =
        ∑ i : Fin N, ∑ j : Fin N,
          v i * (ntkTangentKernel ρ d xs θ i j - ntkTangentKernel ρ d xs θ₀ i j) * v j := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad]
  have hsum_abs :
      |∑ i : Fin N, ∑ j : Fin N,
        v i * (ntkTangentKernel ρ d xs θ i j - ntkTangentKernel ρ d xs θ₀ i j) * v j| ≤
        ∑ i : Fin N, ∑ j : Fin N, |v i| * E * |v j| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_mul]
    have hij := abs_ntkTangentKernel_entry_sub_le hL hd hd_out hκ hbal hρ hB₀ hB₁ hB₂
      hwc hR hθ hx i j
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hij (abs_nonneg _)) (abs_nonneg _)
  have hfactor :
      (∑ i : Fin N, ∑ j : Fin N, |v i| * E * |v j|) = E * (∑ i : Fin N, |v i|) ^ 2 := by
    have h1 : ∀ i : Fin N, (∑ j : Fin N, |v i| * E * |v j|) =
        |v i| * E * ∑ j : Fin N, |v j| := fun i ↦ by rw [Finset.mul_sum]
    simp_rw [h1, ← Finset.sum_mul]
    ring
  have hcs : (∑ i : Fin N, |v i|) ^ 2 ≤ (N : ℝ) * ‖v‖ ^ 2 := by
    have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : Fin N ↦ |v i|)
    rw [Finset.card_univ, Fintype.card_fin] at hsq
    have hnorm_sq : ∑ i : Fin N, |v i| ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs]
    rw [hnorm_sq] at hsq
    exact hsq
  calc |∑ i : Fin N, ∑ j : Fin N,
          v i * (ntkTangentKernel ρ d xs θ i j - ntkTangentKernel ρ d xs θ₀ i j) * v j|
      ≤ E * (∑ i : Fin N, |v i|) ^ 2 := hsum_abs.trans_eq hfactor
    _ ≤ E * ((N : ℝ) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hE_nn
    _ = ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R (minHiddenWidth d) * ‖v‖ ^ 2 := by
        rw [ntkKernelPerturbBalanced_def]
        dsimp only [E]
        ring

/-- Quadratic-form eigenvalue lower bound for `ntkTangentKernel` on `Metric.closedBall θ₀ R`. -/
theorem eigenvalue_lower_bound_ntkTangentKernel {ρ : ℝ → ℝ} {L N : ℕ} (hL : 2 ≤ L)
    {d : Fin (L + 1) → ℕ} (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1)
    {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R lam0 μ : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hρ : ContDiff ℝ 2 ρ)
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ θ₀ : NTKParamSpace d} {xs : Fin N → EuclideanSpace ℝ (Fin (d 0))}
    (hwc : ∀ i : Fin N, IsNTKWellConditioned ρ d θ₀ (xs i) Λ₀ γ₀)
    (hR : 0 ≤ R) (hθ : θ ∈ Metric.closedBall θ₀ R) (hx : ∀ i : Fin N, ‖xs i‖ ≤ Bₓ)
    (hlam0 : ∀ v : EuclideanSpace ℝ (Fin N),
      lam0 * ‖v‖ ^ 2 ≤ ⟪v, (ntkTangentKernel ρ d xs θ₀).toEuclideanLin v⟫)
    (hwidth : ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R (minHiddenWidth d) ≤ lam0 - μ)
    (v : EuclideanSpace ℝ (Fin N)) :
    μ * ‖v‖ ^ 2 ≤ ⟪v, (ntkTangentKernel ρ d xs θ).toEuclideanLin v⟫ := by
  have hpert := abs_quadraticForm_ntkTangentKernel_sub_le hL hd hd_out hκ hbal hρ hB₀ hB₁ hB₂
    hwc hR hθ hx v
  have hdiff :
      ⟪v, (ntkTangentKernel ρ d xs θ).toEuclideanLin v⟫ -
        ⟪v, (ntkTangentKernel ρ d xs θ₀).toEuclideanLin v⟫ =
      ⟪v, (ntkTangentKernel ρ d xs θ - ntkTangentKernel ρ d xs θ₀).toEuclideanLin v⟫ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
  have habs := abs_le.mp hpert
  have h1 : -(ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R (minHiddenWidth d) * ‖v‖ ^ 2) ≤
      ⟪v, (ntkTangentKernel ρ d xs θ).toEuclideanLin v⟫ -
        ⟪v, (ntkTangentKernel ρ d xs θ₀).toEuclideanLin v⟫ := by
    linarith [habs.1]
  have h2 : (lam0 - μ) * ‖v‖ ^ 2 ≥
      ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R (minHiddenWidth d) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hwidth (sq_nonneg ‖v‖)
  linarith [hlam0 v]

/-- **Wide-NTK Local Polyak–Łojasiewicz Theorem:** when the minimum hidden width `minHiddenWidth d`
is large enough that `ntkKernelPerturbBalanced ≤ lam0 - μ` (`0 < μ`), the empirical squared-error
loss `θ ↦ (1 / 2) * ∑ i, (ntkEval ρ d θ (xs i) - ys i) ^ 2` satisfies
`Optimization.IsPolyakLojasiewiczOn μ 0 (Metric.closedBall θ₀ R)`. -/
theorem isPolyakLojasiewiczOn_half_norm_sq_ntkEval {ρ : ℝ → ℝ} {L N : ℕ} (hL : 2 ≤ L)
    {d : Fin (L + 1) → ℕ} (hd : ∀ l, 0 < d l) (hd_out : d (Fin.last L) = 1)
    {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R lam0 μ : ℝ} (hκ : 1 ≤ κ)
    (hbal : ∀ l : Fin (L + 1), 0 < l.val → l.val < L → (d l : ℝ) ≤ κ * minHiddenWidth d)
    (hρ : ContDiff ℝ 2 ρ)
    (hB₀ : |ρ 0| ≤ B₀) (hB₁ : ∀ z, |deriv ρ z| ≤ B₁) (hB₂ : ∀ z, |deriv (deriv ρ) z| ≤ B₂)
    {θ₀ : NTKParamSpace d} {xs : Fin N → EuclideanSpace ℝ (Fin (d 0))} (ys : Fin N → ℝ)
    (hwc : ∀ i : Fin N, IsNTKWellConditioned ρ d θ₀ (xs i) Λ₀ γ₀)
    (hR : 0 ≤ R) (hx : ∀ i : Fin N, ‖xs i‖ ≤ Bₓ)
    (hlam0 : ∀ v : EuclideanSpace ℝ (Fin N),
      lam0 * ‖v‖ ^ 2 ≤ ⟪v, (ntkTangentKernel ρ d xs θ₀).toEuclideanLin v⟫)
    (hμ : 0 < μ)
    (hwidth : ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R (minHiddenWidth d) ≤ lam0 - μ) :
    Optimization.IsPolyakLojasiewiczOn μ 0 (Metric.closedBall θ₀ R)
      (fun θ ↦ (1 / 2 : ℝ) * ∑ i : Fin N, (ntkEval ρ d θ (xs i) - ys i) ^ 2)
      (fun θ ↦ ∑ i : Fin N, (ntkEval ρ d θ (xs i) - ys i) • ntkGrad ρ d θ (xs i)) := by
  let r : NTKParamSpace d → EuclideanSpace ℝ (Fin N) :=
    fun θ ↦ WithLp.toLp 2 fun i : Fin N ↦ ntkEval ρ d θ (xs i) - ys i
  let J : NTKParamSpace d → NTKParamSpace d →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    fun θ ↦
      { toLinearMap :=
          { toFun := fun u ↦ WithLp.toLp 2 fun i : Fin N ↦ ⟪ntkGrad ρ d θ (xs i), u⟫
            map_add' := fun u v ↦ by
              ext i; simp [inner_add_right]
            map_smul' := fun c u ↦ by
              ext i; simp [inner_smul_right] }
        cont := by
          have hcont : Continuous (fun u : NTKParamSpace d ↦
              fun i : Fin N ↦ ⟪ntkGrad ρ d θ (xs i), u⟫) :=
            continuous_pi fun i ↦ continuous_const.inner continuous_id
          exact (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv.continuous.comp
            hcont }
  have hr : ∀ θ : NTKParamSpace d, HasFDerivAt r (J θ) θ := by
    intro θ
    have hcoord : ∀ i : Fin N, HasFDerivAt (fun ϑ ↦ ntkEval ρ d ϑ (xs i) - ys i)
        (innerSL ℝ (ntkGrad ρ d θ (xs i))) θ := by
      intro i
      have hd_i := ((contDiff_ntkEval_param d hρ (xs i)).differentiable (by decide) θ).hasFDerivAt
      refine (hd_i.sub_const (ys i)).congr_fderiv ?_
      ext u
      simp [inner_ntkGrad_left]
    have hpi : HasFDerivAt (fun ϑ (i : Fin N) ↦ ntkEval ρ d ϑ (xs i) - ys i)
        (ContinuousLinearMap.pi fun i ↦ innerSL ℝ (ntkGrad ρ d θ (xs i))) θ :=
      hasFDerivAt_pi.mpr fun i ↦ hcoord i
    have hcomp := (WithLp.linearEquiv 2 ℝ (Fin N → ℝ)).symm.toContinuousLinearEquiv
      |>.hasFDerivAt.comp θ hpi
    refine hcomp.congr_fderiv ?_
    ext u i
    simp [J]
  have hadj : ∀ (θ : NTKParamSpace d) (v : EuclideanSpace ℝ (Fin N)),
      (J θ).adjoint v = ∑ i : Fin N, v i • ntkGrad ρ d θ (xs i) := by
    intro θ v
    refine ext_inner_right ℝ fun u ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [J, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, sum_inner, inner_smul_left]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hnorm_r : ∀ θ : NTKParamSpace d,
      (1 / 2 : ℝ) * ‖r θ‖ ^ 2 =
        (1 / 2 : ℝ) * ∑ i : Fin N, (ntkEval ρ d θ (xs i) - ys i) ^ 2 := by
    intro θ
    rw [EuclideanSpace.norm_sq_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [r, Real.norm_eq_abs]
  have hgrad_r : ∀ θ : NTKParamSpace d,
      (J θ).adjoint (r θ) =
        ∑ i : Fin N, (ntkEval ρ d θ (xs i) - ys i) • ntkGrad ρ d θ (xs i) := fun θ ↦ hadj θ (r θ)
  have hJ : ∀ θ ∈ Metric.closedBall θ₀ R, ∀ v : EuclideanSpace ℝ (Fin N),
      μ * ‖v‖ ^ 2 ≤ ‖(J θ).adjoint v‖ ^ 2 := by
    intro θ hθ v
    have hsq : ‖(J θ).adjoint v‖ ^ 2 =
        ⟪v, (ntkTangentKernel ρ d xs θ).toEuclideanLin v⟫ := by
      rw [hadj, ← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum, inner_smul_left, inner_smul_right]
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial, Finset.sum_mul, ntkTangentKernel_apply]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hsq]
    exact eigenvalue_lower_bound_ntkTangentKernel hL hd hd_out hκ hbal hρ hB₀ hB₁ hB₂
      hwc hR hθ hx hlam0 hwidth v
  have hpl := (Optimization.isPolyakLojasiewiczOn_half_norm_sq_of_adjoint hr hμ hJ).2
  convert hpl using 1
  · funext θ; exact (hnorm_r θ).symm
  · funext θ; exact (hgrad_r θ).symm

/-- Explicit polynomial minimum-width sufficient condition
`m ≥ (N * C_Hess * R * (2 G₀ + C_Hess * R) / (lam0 - μ))²` implying
`ntkKernelPerturbBalanced ≤ lam0 - μ`. -/
theorem minHiddenWidth_ntkKernelPerturbBalanced_le {L N : ℕ}
    {κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R lam0 μ : ℝ} {m : ℕ}
    (hκ : 0 ≤ κ) (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂) (hBₓ : 0 ≤ Bₓ)
    (hΛ₀ : 0 ≤ Λ₀) (hγ₀ : 0 ≤ γ₀) (hR : 0 ≤ R) (hm : 1 ≤ m) (hgap : 0 < lam0 - μ)
    (hwidth :
      let C := ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R
      let G₀ := ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀
      ((N : ℝ) * C * R * (2 * G₀ + C * R) / (lam0 - μ)) ^ 2 ≤ (m : ℝ)) :
    ntkKernelPerturbBalanced L N κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R m ≤ lam0 - μ := by
  rw [ntkKernelPerturbBalanced_def]
  set C := ntkHessianBoundBalanced L κ B₀ B₁ B₂ Bₓ Λ₀ γ₀ R
  set G₀ := ntkGradBoundBalanced L κ B₀ B₁ Bₓ Λ₀
  have hC_nn : 0 ≤ C := ntkHessianBoundBalanced_nonneg L hκ hB₀ hB₁ hB₂ hBₓ hΛ₀ hγ₀ hR
  have hG_nn : 0 ≤ G₀ := ntkGradBoundBalanced_nonneg L hκ hB₀ hB₁ hBₓ hΛ₀
  have hm_pos : (0 : ℝ) < Real.sqrt m := Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < m))
  have hm_ge1 : (1 : ℝ) ≤ Real.sqrt m := Real.one_le_sqrt.mpr (by exact_mod_cast hm)
  have hsq : (N : ℝ) * C * R * (2 * G₀ + C * R) / (lam0 - μ) ≤ Real.sqrt m := by
    have hnum_nn : 0 ≤ (N : ℝ) * C * R * (2 * G₀ + C * R) / (lam0 - μ) := by positivity
    calc (N : ℝ) * C * R * (2 * G₀ + C * R) / (lam0 - μ)
        = Real.sqrt (((N : ℝ) * C * R * (2 * G₀ + C * R) / (lam0 - μ)) ^ 2) :=
          (Real.sqrt_sq hnum_nn).symm
      _ ≤ Real.sqrt m := Real.sqrt_le_sqrt hwidth
  have hnum_le : (N : ℝ) * C * R * (2 * G₀ + C * R) ≤ (lam0 - μ) * Real.sqrt m :=
    ((div_le_iff₀ hgap).mp hsq).trans_eq (mul_comm _ _)
  have hdiv : (N : ℝ) * C * R * (2 * G₀ + C * R) / Real.sqrt m ≤ lam0 - μ :=
    (div_le_iff₀ hm_pos).mpr hnum_le
  have hterm :
      (N : ℝ) * (C * R / Real.sqrt m) * (2 * G₀ + C * R / Real.sqrt m) ≤
        (N : ℝ) * C * R * (2 * G₀ + C * R) / Real.sqrt m := by
    have hle1 : C * R / Real.sqrt m ≤ C * R := div_le_self (by positivity) hm_ge1
    have h1 :
        (N : ℝ) * (C * R / Real.sqrt m) * (2 * G₀ + C * R / Real.sqrt m) ≤
          (N : ℝ) * (C * R / Real.sqrt m) * (2 * G₀ + C * R) := by
      gcongr
    have h2 :
        (N : ℝ) * (C * R / Real.sqrt m) * (2 * G₀ + C * R) =
          (N : ℝ) * C * R * (2 * G₀ + C * R) / Real.sqrt m := by ring
    exact h1.trans_eq h2
  exact hterm.trans hdiv

end Stability

end NeuralNetwork
