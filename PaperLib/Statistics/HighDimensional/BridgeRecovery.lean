/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Mul

/-!
# Deterministic Quadratic-Curvature Bridge Recovery Bounds

Concave bridge power-difference inequalities and deterministic quadratic-curvature recovery bounds
in both $\ell_\infty$ and $\ell_2$ norms for weighted $\ell^q$ ($0 < q \le 1$) penalized
least-squares estimators.

## Main declarations

- `Statistics.abs_rpow_sub_abs_add_rpow_le`
- `Statistics.norm_sub_le_of_bridge_optimality`
- `Statistics.euclideanNorm_sub_le_of_bridge_optimality`
-/

public section

noncomputable section

open scoped Matrix

namespace Statistics


section RecoveryBounds

/-- **Concave bridge power difference bound**: for $0 < q \le 1$, $\theta_0 \ne 0$, and
$x \in \mathbb{R}$, $|\theta_0|^q - |\theta_0 + x|^q \le 2 |\theta_0|^{q - 1} |x|$. -/
theorem abs_rpow_sub_abs_add_rpow_le {q : ℝ} (hq : 0 < q ∧ q ≤ 1) {θ₀ : ℝ}
    (hθ₀ : θ₀ ≠ 0) (x : ℝ) :
    |θ₀| ^ q - |θ₀ + x| ^ q ≤ 2 * |θ₀| ^ (q - 1) * |x| := by
  have ha : 0 < |θ₀| := abs_pos.2 hθ₀
  have hle1 : |θ₀| ^ q - |θ₀ + x| ^ q ≤ |θ₀| ^ (q - 1) * |x| := by
    by_cases hba : |θ₀| ≤ |θ₀ + x|
    · linarith [Real.rpow_le_rpow ha.le hba hq.1.le,
        mul_nonneg (Real.rpow_nonneg ha.le (q - 1)) (abs_nonneg x)]
    · push Not at hba
      have hdiff : |θ₀| - |θ₀ + x| ≤ |x| := by
        simpa [sub_add_cancel_left, abs_neg] using abs_sub_abs_le_abs_sub θ₀ (θ₀ + x)
      have hmul := mul_le_mul_of_nonneg_left hdiff (Real.rpow_nonneg ha.le (q - 1))
      have hsub : |θ₀| ^ q - |θ₀ + x| ^ q ≤ |θ₀| ^ (q - 1) * (|θ₀| - |θ₀ + x|) := by
        by_cases hb0 : |θ₀ + x| = 0
        · rw [hb0, Real.zero_rpow hq.1.ne', sub_zero, sub_zero,
            ← Real.rpow_add_one ha.ne', sub_add_cancel]
        · have hb : 0 < |θ₀ + x| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hb0)
          have hrpow := Real.rpow_le_rpow_of_exponent_ge (div_pos hb ha)
            ((div_le_one ha).2 hba.le) hq.2
          rw [Real.rpow_one, Real.div_rpow hb.le ha.le,
            div_le_div_iff₀ ha (Real.rpow_pos_of_pos ha q)] at hrpow
          have haq : |θ₀| ^ q = |θ₀| ^ (q - 1) * |θ₀| := by
            rw [← Real.rpow_add_one ha.ne', sub_add_cancel]
          have heq : |θ₀ + x| * |θ₀| ^ q = (|θ₀| ^ (q - 1) * |θ₀ + x|) * |θ₀| := by rw [haq]; ring
          rw [heq] at hrpow
          have hle' := le_of_mul_le_mul_right hrpow ha
          nlinarith
      exact hsub.trans hmul
  linarith [mul_nonneg (Real.rpow_nonneg ha.le (q - 1)) (abs_nonneg x)]

private lemma symmQuadForm_cauchy_schwarz {p : ℕ} (G : Matrix (Fin p) (Fin p) ℝ)
    (hG : ∀ u : Fin p → ℝ, 0 ≤ u ⬝ᵥ (G *ᵥ u)) (u v : Fin p → ℝ) :
    ((u ⬝ᵥ (G *ᵥ v) + v ⬝ᵥ (G *ᵥ u)) / 2) ^ 2 ≤ (u ⬝ᵥ (G *ᵥ u)) * (v ⬝ᵥ (G *ᵥ v)) := by
  let B : (Fin p → ℝ) → (Fin p → ℝ) → ℝ := fun x y ↦ (x ⬝ᵥ (G *ᵥ y) + y ⬝ᵥ (G *ᵥ x)) / 2
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * B u u + 2 * t * B u v + B v v := fun t ↦ by
    have h0 := hG (t • u + v)
    have hid : (t • u + v) ⬝ᵥ (G *ᵥ (t • u + v)) = t ^ 2 * B u u + 2 * t * B u v + B v v := by
      simp only [B, Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
        smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    linarith
  have hB : (B u v) ^ 2 ≤ B u u * B v v := by
    rcases eq_or_lt_of_le (hG u) with hu0 | hu_pos
    · have hBuu : B u u = 0 := by simp [B, hu0]
      have hBuv : B u v = 0 := by
        by_contra hne
        have hneg := hquad (-(B v v + 1) / (2 * B u v))
        rw [hBuu, mul_zero, zero_add] at hneg
        have hsimp : 2 * (-(B v v + 1) / (2 * B u v)) * B u v = -(B v v + 1) := by field_simp [hne]
        linarith
      rw [hBuu, hBuv]; norm_num
    · have hBuu : 0 < B u u := by simpa [B] using hu_pos
      have hmin := hquad (-B u v / B u u)
      have hid : (-B u v / B u u) ^ 2 * B u u + 2 * (-B u v / B u u) * B u v + B v v =
          (B u u * B v v - (B u v) ^ 2) / B u u := by field_simp [hBuu.ne']; ring
      rw [hid, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩ <;> linarith
  simpa [B] using hB

private lemma coord_bridge_diff_le {p : ℕ} (θ₀ θ_hat w q : Fin p → ℝ)
    (hw : ∀ j, 0 ≤ w j) (hq : ∀ j, 0 < q j ∧ q j ≤ 1) (j : Fin p) :
    w j * (|θ₀ j| ^ (q j) - |θ_hat j| ^ (q j)) ≤
      2 * (if θ₀ j ≠ 0 then w j * |θ₀ j| ^ (q j - 1) else 0) * |θ_hat j - θ₀ j| := by
  by_cases hj : θ₀ j = 0
  · simp only [hj, abs_zero, Real.zero_rpow (hq j).1.ne', zero_sub, mul_neg, ne_eq,
      not_true_eq_false, ↓reduceIte, mul_zero, zero_mul, neg_nonpos]
    exact mul_nonneg (hw j) (Real.rpow_nonneg (abs_nonneg _) _)
  · simp only [ne_eq, hj, not_false_eq_true, ↓reduceIte]
    have hpow := abs_rpow_sub_abs_add_rpow_le (hq j) hj (θ_hat j - θ₀ j)
    rw [add_sub_cancel] at hpow
    linarith [mul_le_mul_of_nonneg_left hpow (hw j)]

private lemma quadBridge_curvature_step {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ) (θ_tilde θ₀ θ_hat : Fin p → ℝ)
    {c lam A B : ℝ} (w q : Fin p → ℝ) (hc : 0 < c) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (N : (Fin p → ℝ) → ℝ) (hG : ∀ u, c * N u ^ 2 ≤ u ⬝ᵥ (G *ᵥ u))
    (hmin : ∀ θ : Fin p → ℝ,
      ((θ_hat - θ_tilde) ⬝ᵥ (G *ᵥ (θ_hat - θ_tilde))) / 2 +
        lam * ∑ j : Fin p, w j * |θ_hat j| ^ (q j) ≤
      ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 +
        lam * ∑ j : Fin p, w j * |θ j| ^ (q j))
    (hr_bd : (θ₀ - θ_tilde) ⬝ᵥ (G *ᵥ (θ₀ - θ_tilde)) ≤ A * N (θ₀ - θ_tilde))
    (hpen_bd : lam * ∑ j : Fin p, w j * (|θ₀ j| ^ (q j) - |θ_hat j| ^ (q j)) ≤
      B * N (θ_hat - θ₀)) :
    N (θ_hat - θ₀) ≤ (2 * A + 2 * B) / c := by
  let Δ : Fin p → ℝ := θ_hat - θ₀
  let r : Fin p → ℝ := θ₀ - θ_tilde
  have hG_nn : ∀ u, 0 ≤ u ⬝ᵥ (G *ᵥ u) := fun u ↦ le_trans (mul_nonneg hc.le (sq_nonneg _)) (hG u)
  have hopt : (Δ ⬝ᵥ (G *ᵥ Δ)) / 2 + (Δ ⬝ᵥ (G *ᵥ r) + r ⬝ᵥ (G *ᵥ Δ)) / 2 ≤
      lam * ∑ j : Fin p, w j * (|θ₀ j| ^ (q j) - |θ_hat j| ^ (q j)) := by
    have h0 := hmin θ₀
    have hΔr : θ_hat - θ_tilde = Δ + r := by ext j; simp [Δ, r]
    have hexp : ((Δ + r) ⬝ᵥ (G *ᵥ (Δ + r))) / 2 - (r ⬝ᵥ (G *ᵥ r)) / 2 =
        (Δ ⬝ᵥ (G *ᵥ Δ)) / 2 + (Δ ⬝ᵥ (G *ᵥ r) + r ⬝ᵥ (G *ᵥ Δ)) / 2 := by
      simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]; ring
    rw [hΔr] at h0
    have hpen_eq : lam * ∑ j : Fin p, w j * |θ₀ j| ^ q j -
        lam * ∑ j : Fin p, w j * |θ_hat j| ^ q j =
        lam * ∑ j : Fin p, w j * (|θ₀ j| ^ q j - |θ_hat j| ^ q j) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      exact congrArg (lam * ·) (Finset.sum_congr rfl fun j _ ↦ by ring)
    linarith
  have hcross : -((Δ ⬝ᵥ (G *ᵥ r) + r ⬝ᵥ (G *ᵥ Δ)) / 2) ≤
      Real.sqrt (Δ ⬝ᵥ (G *ᵥ Δ)) * Real.sqrt (r ⬝ᵥ (G *ᵥ r)) := by
    rw [← Real.sqrt_mul (hG_nn Δ)]
    exact (neg_le_abs _).trans (Real.abs_le_sqrt (symmQuadForm_cauchy_schwarz G hG_nn Δ r))
  have hN_le : ∀ u, N u ≤ Real.sqrt (u ⬝ᵥ (G *ᵥ u)) / Real.sqrt c := fun u ↦ by
    rw [le_div_iff₀ (Real.sqrt_pos.2 hc)]; refine Real.le_sqrt_of_sq_le ?_
    rw [mul_comm, mul_pow, Real.sq_sqrt hc.le]; exact hG u
  have hSr_le : Real.sqrt (r ⬝ᵥ (G *ᵥ r)) ≤ A / Real.sqrt c := by
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (r ⬝ᵥ (G *ᵥ r))) with h0 | hpos
    · rw [← h0]; positivity
    · set Sr := Real.sqrt (r ⬝ᵥ (G *ᵥ r))
      exact le_of_mul_le_mul_right (by
        calc Sr * Sr = r ⬝ᵥ (G *ᵥ r) := by rw [← sq, Real.sq_sqrt (hG_nn r)]
          _ ≤ A * N r := hr_bd
          _ ≤ A * (Sr / Real.sqrt c) := mul_le_mul_of_nonneg_left (hN_le r) hA
          _ = (A / Real.sqrt c) * Sr := by ring) hpos
  set SΔ := Real.sqrt (Δ ⬝ᵥ (G *ᵥ Δ))
  have hSΔ_nn : 0 ≤ SΔ := Real.sqrt_nonneg _
  have hSΔ_sq : SΔ ^ 2 / 2 ≤ ((A + B) / Real.sqrt c) * SΔ := by
    rw [Real.sq_sqrt (hG_nn Δ)]
    have h1 : (Δ ⬝ᵥ (G *ᵥ Δ)) / 2 ≤ SΔ * Real.sqrt (r ⬝ᵥ (G *ᵥ r)) + B * N Δ := by linarith
    have h2 := mul_le_mul_of_nonneg_left hSr_le hSΔ_nn
    have h3 := mul_le_mul_of_nonneg_left (hN_le Δ) hB
    have hring : SΔ * (A / Real.sqrt c) + B * (SΔ / Real.sqrt c) =
        ((A + B) / Real.sqrt c) * SΔ := by ring
    linarith
  have hSΔ_le : SΔ ≤ 2 * (A + B) / Real.sqrt c := by
    rcases eq_or_lt_of_le hSΔ_nn with h0 | hpos
    · rw [← h0]; positivity
    · exact le_of_mul_le_mul_right (by
        calc SΔ * SΔ = 2 * (SΔ ^ 2 / 2) := by ring
          _ ≤ 2 * (((A + B) / Real.sqrt c) * SΔ) := by linarith
          _ = (2 * (A + B) / Real.sqrt c) * SΔ := by ring) hpos
  calc N (θ_hat - θ₀) = N Δ := rfl
    _ ≤ SΔ / Real.sqrt c := hN_le Δ
    _ ≤ (2 * (A + B) / Real.sqrt c) / Real.sqrt c :=
        div_le_div_of_nonneg_right hSΔ_le (Real.sqrt_nonneg c)
    _ = (2 * A + 2 * B) / c := by rw [div_div, ← sq, Real.sq_sqrt hc.le]; ring

/-- **Deterministic quadratic-curvature + bridge-penalty recovery bound**: if $\hat{\theta}$
minimizes $\frac{1}{2}(\theta - \tilde{\theta})^\top G (\theta - \tilde{\theta}) +
\lambda \sum_{j=0}^{p-1} w_j |\theta_j|^{q_j}$ with $c \|u\|^2 \le u^\top G u$ ($c > 0$),
$\lambda > 0$, $w_j \ge 0$, and $q_j \in (0, 1]$, then $\|\hat{\theta} - \theta_0\|$ is bounded
explicitly in terms of $\|G(\tilde{\theta} - \theta_0)\|$, $\lambda$, $w$, $q$, $\theta_0$, and $c$.
-/
theorem norm_sub_le_of_bridge_optimality {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ) (θ_tilde θ₀ θ_hat : Fin p → ℝ)
    {c lam : ℝ} (w q : Fin p → ℝ) (hc : 0 < c)
    (hG : ∀ u : Fin p → ℝ, c * ‖u‖ ^ 2 ≤ u ⬝ᵥ (G *ᵥ u))
    (hlam : 0 < lam) (hw : ∀ j : Fin p, 0 ≤ w j) (hq : ∀ j : Fin p, 0 < q j ∧ q j ≤ 1)
    (hmin : ∀ θ : Fin p → ℝ,
      ((θ_hat - θ_tilde) ⬝ᵥ (G *ᵥ (θ_hat - θ_tilde))) / 2 +
        lam * ∑ j : Fin p, w j * |θ_hat j| ^ (q j) ≤
      ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 +
        lam * ∑ j : Fin p, w j * |θ j| ^ (q j)) :
    ‖θ_hat - θ₀‖ ≤
      (2 * (p : ℝ) * ‖G *ᵥ (θ_tilde - θ₀)‖ +
        4 * lam * ∑ j : Fin p, if θ₀ j ≠ 0 then w j * |θ₀ j| ^ (q j - 1) else 0) / c := by
  let a : Fin p → ℝ := fun j ↦ if θ₀ j ≠ 0 then w j * |θ₀ j| ^ (q j - 1) else 0
  have ha_nn : ∀ j, 0 ≤ a j := fun j ↦ by
    by_cases hj : θ₀ j = 0
    · simp only [a, hj, ne_eq, not_true_eq_false, ↓reduceIte, le_rfl]
    · simp only [a, hj, ne_eq, not_false_eq_true, ↓reduceIte]
      exact mul_nonneg (hw j) (Real.rpow_nonneg (abs_nonneg _) _)
  have hr_bd : (θ₀ - θ_tilde) ⬝ᵥ (G *ᵥ (θ₀ - θ_tilde)) ≤
      ((p : ℝ) * ‖G *ᵥ (θ_tilde - θ₀)‖) * ‖θ₀ - θ_tilde‖ := by
    have hGr : ‖G *ᵥ (θ₀ - θ_tilde)‖ = ‖G *ᵥ (θ_tilde - θ₀)‖ := by
      have hr_eq : θ₀ - θ_tilde = -(θ_tilde - θ₀) := by ext j; simp
      rw [hr_eq, Matrix.mulVec_neg, norm_neg]
    calc (θ₀ - θ_tilde) ⬝ᵥ (G *ᵥ (θ₀ - θ_tilde))
        ≤ ∑ j : Fin p, |(θ₀ - θ_tilde) j| * |(G *ᵥ (θ₀ - θ_tilde)) j| :=
          Finset.sum_le_sum fun j _ ↦ by rw [← abs_mul]; exact le_abs_self _
      _ ≤ ∑ _j : Fin p, ‖θ₀ - θ_tilde‖ * ‖G *ᵥ (θ₀ - θ_tilde)‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul (norm_le_pi_norm (θ₀ - θ_tilde) j)
            (norm_le_pi_norm (G *ᵥ (θ₀ - θ_tilde)) j) (abs_nonneg _) (norm_nonneg _)
      _ = ((p : ℝ) * ‖G *ᵥ (θ_tilde - θ₀)‖) * ‖θ₀ - θ_tilde‖ := by simp [hGr]; ring
  have hpen_bd : lam * ∑ j : Fin p, w j * (|θ₀ j| ^ (q j) - |θ_hat j| ^ (q j)) ≤
      (2 * lam * ∑ j : Fin p, a j) * ‖θ_hat - θ₀‖ := by
    have hsum : ∑ j : Fin p, w j * (|θ₀ j| ^ (q j) - |θ_hat j| ^ (q j)) ≤
        (2 * ∑ j : Fin p, a j) * ‖θ_hat - θ₀‖ := by
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_le_sum fun j _ ↦ (coord_bridge_diff_le θ₀ θ_hat w q hw hq j).trans
        (mul_le_mul_of_nonneg_left (norm_le_pi_norm (θ_hat - θ₀) j)
          (mul_nonneg zero_le_two (ha_nn j)))
    linarith [mul_le_mul_of_nonneg_left hsum hlam.le]
  have hres := quadBridge_curvature_step G θ_tilde θ₀ θ_hat w q hc
    (mul_nonneg (Nat.cast_nonneg p) (norm_nonneg _))
    (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ha_nn j))
    (fun u ↦ ‖u‖) hG hmin hr_bd hpen_bd
  refine hres.trans_eq ?_; dsimp [a]; ring

/-- **Dimension-free Euclidean $\ell_2$ bridge recovery bound** under
$c \|u\|_2^2 \le u^\top G u$. -/
theorem euclideanNorm_sub_le_of_bridge_optimality {p : ℕ}
    (G : Matrix (Fin p) (Fin p) ℝ) (θ_tilde θ₀ θ_hat : Fin p → ℝ)
    {c lam : ℝ} (w q : Fin p → ℝ) (hc : 0 < c)
    (hG : ∀ u : Fin p → ℝ, c * (∑ j : Fin p, u j ^ 2) ≤ u ⬝ᵥ (G *ᵥ u))
    (hlam : 0 < lam) (hw : ∀ j : Fin p, 0 ≤ w j) (hq : ∀ j : Fin p, 0 < q j ∧ q j ≤ 1)
    (hmin : ∀ θ : Fin p → ℝ,
      ((θ_hat - θ_tilde) ⬝ᵥ (G *ᵥ (θ_hat - θ_tilde))) / 2 +
        lam * ∑ j : Fin p, w j * |θ_hat j| ^ (q j) ≤
      ((θ - θ_tilde) ⬝ᵥ (G *ᵥ (θ - θ_tilde))) / 2 +
        lam * ∑ j : Fin p, w j * |θ j| ^ (q j)) :
    Real.sqrt (∑ j : Fin p, (θ_hat j - θ₀ j) ^ 2) ≤
      (2 * Real.sqrt (∑ j : Fin p, (G *ᵥ (θ_tilde - θ₀)) j ^ 2) +
        4 * lam * Real.sqrt
          (∑ j : Fin p, if θ₀ j ≠ 0 then (w j * |θ₀ j| ^ (q j - 1)) ^ 2 else 0)) / c := by
  let l2 : (Fin p → ℝ) → ℝ := fun u ↦ Real.sqrt (∑ j : Fin p, u j ^ 2)
  have hl2_cs : ∀ u v : Fin p → ℝ, u ⬝ᵥ v ≤ l2 u * l2 v := fun u v ↦ by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin p)) u v
    rw [← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (le_abs_self _).trans (Real.abs_le_sqrt (by simpa [dotProduct, sq] using h))
  let a : Fin p → ℝ := fun j ↦ if θ₀ j ≠ 0 then w j * |θ₀ j| ^ (q j - 1) else 0
  have hr_bd : (θ₀ - θ_tilde) ⬝ᵥ (G *ᵥ (θ₀ - θ_tilde)) ≤
      l2 (G *ᵥ (θ_tilde - θ₀)) * l2 (θ₀ - θ_tilde) := by
    have hGr : l2 (G *ᵥ (θ₀ - θ_tilde)) = l2 (G *ᵥ (θ_tilde - θ₀)) := by
      have hr_eq : θ₀ - θ_tilde = -(θ_tilde - θ₀) := by ext j; simp
      rw [hr_eq, Matrix.mulVec_neg]
      exact congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ by simp)
    rw [← hGr, mul_comm]; exact hl2_cs (θ₀ - θ_tilde) (G *ᵥ (θ₀ - θ_tilde))
  have hpen_bd : lam * ∑ j : Fin p, w j * (|θ₀ j| ^ (q j) - |θ_hat j| ^ (q j)) ≤
      (2 * lam * l2 a) * l2 (θ_hat - θ₀) := by
    have hsum_le : ∑ j : Fin p, w j * (|θ₀ j| ^ (q j) - |θ_hat j| ^ (q j)) ≤
        2 * ∑ j : Fin p, a j * |(θ_hat - θ₀) j| := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦ (coord_bridge_diff_le θ₀ θ_hat w q hw hq j).trans_eq
        (by simp [a, Pi.sub_apply, mul_assoc])
    have hcs_a : ∑ j : Fin p, a j * |(θ_hat - θ₀) j| ≤ l2 a * l2 (θ_hat - θ₀) := by
      have h2 : l2 (fun j ↦ |(θ_hat - θ₀) j|) = l2 (θ_hat - θ₀) :=
        congrArg Real.sqrt (Finset.sum_congr rfl fun j _ ↦ sq_abs _)
      rw [← h2]; exact hl2_cs a (fun j ↦ |(θ_hat - θ₀) j|)
    linarith [mul_le_mul_of_nonneg_left
      (hsum_le.trans (mul_le_mul_of_nonneg_left hcs_a zero_le_two)) hlam.le]
  have hres := quadBridge_curvature_step G θ_tilde θ₀ θ_hat w q hc (Real.sqrt_nonneg _)
    (mul_nonneg (by positivity) (Real.sqrt_nonneg _)) l2
    (fun u ↦ by
      have h1 := hG u; rwa [← Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h1)
    hmin hr_bd hpen_bd
  refine hres.trans_eq ?_; dsimp [l2, a]
  have hsq_if : (∑ x : Fin p, (if θ₀ x ≠ 0 then w x * |θ₀ x| ^ (q x - 1) else 0) ^ 2) =
      ∑ x : Fin p, if θ₀ x ≠ 0 then (w x * |θ₀ x| ^ (q x - 1)) ^ 2 else 0 :=
    Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
  rw [hsq_if]; ring

end RecoveryBounds


end Statistics

end
