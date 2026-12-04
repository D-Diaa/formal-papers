/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.AugmentedLagrangian.TwoLevelAdmm.Basic
public import PaperLib.Optimization.AugmentedLagrangian.SlackFormulation
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Box Projections, Completion of Squares, and Plateau Counting for Two-Level ADMM

Supporting Euclidean and Hilbert-space primitives for two-level ADMM complexity:

1. **Euclidean box projection**: `AugmentedLagrangian.clampBoxLp` on `EuclideanSpace ℝ ι`
   lifting `AugmentedLagrangian.clampBox`, with `clampBoxLp_def`, `clampBoxLp_apply`,
   `clampBoxLp_mem_Icc`, `clampBoxLp_eq_self`, `norm_clampBoxLp_le_of_le`, and
   `norm_clampBoxLp_le_max`.
2. **Completion of squares and uniform dual/energy bounds**: exact quadratic completion
   `AugmentedLagrangian.threeBlockAugLag_eq_completion_sq`, uniform lower bound
   `AugmentedLagrangian.threeBlockAugLag_ge_sub_sq_div`, feasible initialization identity
   `AugmentedLagrangian.threeBlockAugLag_feasible_zero_eq`, $O(1/\sqrt{\theta})$ slack bound
   `AugmentedLagrangian.norm_u_le_inv_sqrt_of_le`, and $O(1/\theta)$ bounded-unprojected-dual
   slack bound `AugmentedLagrangian.norm_u_le_of_bounded_unprojected_dual`.
3. **Geometric series and adaptive $\theta$-plateau counting**:
   `AugmentedLagrangian.tsum_coe_mul_inv_pow` and
   `AugmentedLagrangian.sum_linear_plateau_mul_pow_le`.

## Main declarations

- `AugmentedLagrangian.clampBoxLp`, `AugmentedLagrangian.clampBoxLp_def`,
  `AugmentedLagrangian.clampBoxLp_apply`, `AugmentedLagrangian.clampBoxLp_mem_Icc`,
  `AugmentedLagrangian.clampBoxLp_eq_self`, `AugmentedLagrangian.norm_clampBoxLp_le_of_le`,
  `AugmentedLagrangian.norm_clampBoxLp_le_max`.
- `AugmentedLagrangian.threeBlockAugLag_eq_completion_sq`,
  `AugmentedLagrangian.threeBlockAugLag_ge_sub_sq_div`,
  `AugmentedLagrangian.threeBlockAugLag_feasible_zero_eq`,
  `AugmentedLagrangian.norm_u_le_inv_sqrt_of_le`,
  `AugmentedLagrangian.norm_u_le_of_bounded_unprojected_dual`.
- `AugmentedLagrangian.tsum_coe_mul_inv_pow`,
  `AugmentedLagrangian.sum_linear_plateau_mul_pow_le`.

## Formalization notes

None.
-/

public section

noncomputable section

open scoped RealInnerProductSpace

namespace AugmentedLagrangian

/-! ### 1. Euclidean Box Projection `clampBoxLp` -/

section BoxProjectionLp

/-- Euclidean box projection on `EuclideanSpace ℝ ι`, clamping each coordinate of `x` to the
box `[l, u]` via `AugmentedLagrangian.clampBox`. -/
def clampBoxLp {ι : Type*} (l u x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  WithLp.toLp 2 (clampBox l.ofLp u.ofLp x.ofLp)

/-- Definitional unfolding of `AugmentedLagrangian.clampBoxLp`. -/
theorem clampBoxLp_def {ι : Type*} (l u x : EuclideanSpace ℝ ι) :
    clampBoxLp l u x = WithLp.toLp 2 (clampBox l.ofLp u.ofLp x.ofLp) := by
  rfl

/-- Coordinatewise evaluation formula for `AugmentedLagrangian.clampBoxLp`. -/
@[simp, grind =]
theorem clampBoxLp_apply {ι : Type*} (l u x : EuclideanSpace ℝ ι) (i : ι) :
    (clampBoxLp l u x).ofLp i = max (l.ofLp i) (min (u.ofLp i) (x.ofLp i)) := by
  rfl

/-- Whenever `l ≤ u`, `clampBoxLp l u x` belongs to `Set.Icc l u`. -/
theorem clampBoxLp_mem_Icc {ι : Type*} {l u : EuclideanSpace ℝ ι} (hlu : l ≤ u)
    (x : EuclideanSpace ℝ ι) :
    clampBoxLp l u x ∈ Set.Icc l u :=
  clampBox_mem_Icc hlu x.ofLp

/-- Every point `x ∈ Set.Icc l u` is fixed by `clampBoxLp l u`. -/
@[simp]
theorem clampBoxLp_eq_self {ι : Type*} {l u x : EuclideanSpace ℝ ι} (hx : x ∈ Set.Icc l u) :
    clampBoxLp l u x = x := by
  rw [clampBoxLp_def, clampBox_eq_self (l := l.ofLp) (b := u.ofLp) (x := x.ofLp) hx,
    WithLp.toLp_ofLp]

private lemma abs_max_min_le_max_abs (a b c : ℝ) :
    |max a (min b c)| ≤ max |a| |b| := by
  rcases le_total (min b c) a with h | h
  · rw [max_eq_left h]
    exact le_max_left _ _
  · rw [max_eq_right h, abs_le]
    have h1 : -max |a| |b| ≤ a := by linarith [neg_le_abs a, le_max_left |a| |b|]
    have h2 : b ≤ max |a| |b| := (le_abs_self b).trans (le_max_right |a| |b|)
    exact ⟨h1.trans h, (min_le_left b c).trans h2⟩

/-- Coordinatewise norm bound for `clampBoxLp`: if `|l i| ≤ b i` and `|u i| ≤ b i` for all
`i`, then `‖clampBoxLp l u x‖ ≤ Real.sqrt (∑ i, b i ^ 2)`. -/
theorem norm_clampBoxLp_le_of_le {ι : Type*} [Fintype ι] {l u : EuclideanSpace ℝ ι}
    {b : ι → ℝ} (hb : ∀ i, |l.ofLp i| ≤ b i ∧ |u.ofLp i| ≤ b i)
    (x : EuclideanSpace ℝ ι) :
    ‖clampBoxLp l u x‖ ≤ Real.sqrt (∑ i, b i ^ 2) := by
  rw [PiLp.norm_eq_of_L2]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, clampBoxLp_apply]
  have hcoord : |max (l.ofLp i) (min (u.ofLp i) (x.ofLp i))| ≤ b i :=
    (abs_max_min_le_max_abs _ _ _).trans (max_le (hb i).1 (hb i).2)
  rw [← sq_abs (max (l.ofLp i) (min (u.ofLp i) (x.ofLp i)))]
  exact pow_le_pow_left₀ (abs_nonneg _) hcoord 2

/-- Box-endpoint norm bound for `clampBoxLp`: `‖clampBoxLp l u x‖ ≤ √(‖l‖² + ‖u‖²)`. -/
theorem norm_clampBoxLp_le_max {ι : Type*} [Fintype ι] (l u x : EuclideanSpace ℝ ι) :
    ‖clampBoxLp l u x‖ ≤ Real.sqrt (‖l‖ ^ 2 + ‖u‖ ^ 2) := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2,
    ← Finset.sum_add_distrib]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [Real.norm_eq_abs, sq_abs, clampBoxLp_apply]
  have h1 := abs_max_min_le_max_abs (l.ofLp i) (u.ofLp i) (x.ofLp i)
  have hsq : max (l.ofLp i) (min (u.ofLp i) (x.ofLp i)) ^ 2 ≤
      (max (|l.ofLp i|) (|u.ofLp i|)) ^ 2 := by
    rw [← sq_abs (max (l.ofLp i) (min (u.ofLp i) (x.ofLp i)))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hmax_sq : (max (|l.ofLp i|) (|u.ofLp i|)) ^ 2 ≤ l.ofLp i ^ 2 + u.ofLp i ^ 2 := by
    rcases le_total (|l.ofLp i|) (|u.ofLp i|) with hlu | hul
    · rw [max_eq_right hlu, sq_abs]
      linarith [sq_nonneg (l.ofLp i)]
    · rw [max_eq_left hul, sq_abs]
      linarith [sq_nonneg (u.ofLp i)]
  exact hsq.trans hmax_sq

end BoxProjectionLp

/-! ### 2. Completion of Squares and Uniform Dual/Energy Bounds -/

section CompletionAndBounds

variable {Ex Ey H : Type*}
  [SeminormedAddCommGroup Ex] [NormedSpace ℝ Ex]
  [SeminormedAddCommGroup Ey] [NormedSpace ℝ Ey]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Exact completion-of-squares identity for `threeBlockAugLag` under $\theta > 0$,
$\rho = 2\theta$, and the dual invariant $w + \theta u + v = 0$. -/
theorem threeBlockAugLag_eq_completion_sq (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ ρ : ℝ} (hθ : 0 < θ) (hρ : ρ = 2 * θ)
    (x : Ex) (y : Ey) {u v : H} (hinv : w + θ • u + v = 0) :
    threeBlockAugLag C A B w θ ρ x y u v =
      C x + (θ / 4) * ‖u + θ⁻¹ • w‖ ^ 2 - (1 / (2 * θ)) * ‖w‖ ^ 2 +
        θ * ‖(A x + B y + u) + (2 * θ)⁻¹ • v‖ ^ 2 := by
  set r : H := A x + B y + u
  have hv_eq : v = -(w + θ • u) := eq_neg_of_add_eq_zero_right hinv
  have hv_norm : ‖v‖ ^ 2 = ‖w‖ ^ 2 + 2 * θ * ⟪w, u⟫ + θ ^ 2 * ‖u‖ ^ 2 := by
    rw [hv_eq, norm_neg, norm_add_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hθ]
    ring
  have hu_sq : ‖u + θ⁻¹ • w‖ ^ 2 = ‖u‖ ^ 2 + 2 * θ⁻¹ * ⟪w, u⟫ + θ⁻¹ ^ 2 * ‖w‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm u w, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 hθ)]
    ring
  have hr_sq : ‖r + (2 * θ)⁻¹ • v‖ ^ 2 =
      ‖r‖ ^ 2 + 2 * (2 * θ)⁻¹ * ⟪v, r⟫ + (2 * θ)⁻¹ ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_right, real_inner_comm r v, norm_smul,
      Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
    ring
  rw [threeBlockAugLag_apply, hρ]
  change C x + ⟪w, u⟫ + θ / 2 * ‖u‖ ^ 2 + ⟪v, r⟫ + 2 * θ / 2 * ‖r‖ ^ 2 =
    C x + θ / 4 * ‖u + θ⁻¹ • w‖ ^ 2 - 1 / (2 * θ) * ‖w‖ ^ 2 + θ * ‖r + (2 * θ)⁻¹ • v‖ ^ 2
  rw [hu_sq, hr_sq, hv_norm]
  field_simp [hθ.ne']
  ring

/-- Uniform lower bound on `threeBlockAugLag`: under $0 < \theta_0 \le \theta$, $\rho = 2\theta$,
$w + \theta u + v = 0$, $C_{\min} \le C(x)$, and $\|w\| \le W$, we have
$C_{\min} - W^2 / (2\theta_0) \le \mathcal{L}_{w,\theta,\rho}(x, y, u, v)$. -/
theorem threeBlockAugLag_ge_sub_sq_div (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ₀ θ ρ C_min W : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hρ : ρ = 2 * θ)
    {x : Ex} (y : Ey) {u v : H} (hinv : w + θ • u + v = 0)
    (hC : C_min ≤ C x) (hw : ‖w‖ ≤ W) :
    C_min - W ^ 2 / (2 * θ₀) ≤ threeBlockAugLag C A B w θ ρ x y u v := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθ₀ hθ
  rw [threeBlockAugLag_eq_completion_sq C A B hθ_pos hρ x y hinv]
  have h1 : 0 ≤ (θ / 4) * ‖u + θ⁻¹ • w‖ ^ 2 := by positivity
  have h2 : 0 ≤ θ * ‖(A x + B y + u) + (2 * θ)⁻¹ • v‖ ^ 2 := by positivity
  have hw_sq : ‖w‖ ^ 2 ≤ W ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg w]) hw
  have hinv_le : 1 / (2 * θ) ≤ 1 / (2 * θ₀) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hw_term : (1 / (2 * θ)) * ‖w‖ ^ 2 ≤ W ^ 2 / (2 * θ₀) := by
    calc (1 / (2 * θ)) * ‖w‖ ^ 2 ≤ (1 / (2 * θ₀)) * ‖w‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)
      _ ≤ (1 / (2 * θ₀)) * W ^ 2 :=
          mul_le_mul_of_nonneg_left hw_sq (by positivity)
      _ = W ^ 2 / (2 * θ₀) := by ring
  linarith

/-- On a two-block feasible point $A x + B y = 0$ with $u = 0$ and $v = -w$,
`threeBlockAugLag` evaluates to $C(x)$ independently of $w, \theta, \rho$. -/
theorem threeBlockAugLag_feasible_zero_eq (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    (w : H) (θ ρ : ℝ) {x : Ex} {y : Ey} (h : A x + B y = 0) :
    threeBlockAugLag C A B w θ ρ x y 0 (-w) = C x := by
  simp [threeBlockAugLag_apply, h]

/-- Uniform $O(1/\sqrt{\theta})$ slack bound under safeguarded multiplier $\|w\| \le W$ and
upper Lagrangian bound $\mathcal{L}_{w,\theta,\rho}(x, y, u, v) \le L_{\mathrm{upper}}$. -/
theorem norm_u_le_inv_sqrt_of_le (C : Ex → ℝ) (A : Ex →L[ℝ] H) (B : Ey →L[ℝ] H)
    {w : H} {θ₀ θ ρ C_min W L_upper : ℝ} (hθ₀ : 0 < θ₀) (hθ : θ₀ ≤ θ) (hρ : ρ = 2 * θ)
    {x : Ex} {y : Ey} {u v : H} (hinv : w + θ • u + v = 0)
    (hL : threeBlockAugLag C A B w θ ρ x y u v ≤ L_upper)
    (hC : C_min ≤ C x) (hw : ‖w‖ ≤ W) :
    ‖u‖ ≤ (Real.sqrt (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) + W / Real.sqrt θ₀) /
      Real.sqrt θ := by
  have hθ_pos : 0 < θ := lt_of_lt_of_le hθ₀ hθ
  have hW_nn : 0 ≤ W := (norm_nonneg w).trans hw
  rw [threeBlockAugLag_eq_completion_sq C A B hθ_pos hρ x y hinv] at hL
  have h2_nn : 0 ≤ θ * ‖(A x + B y + u) + (2 * θ)⁻¹ • v‖ ^ 2 := by positivity
  have hw_sq : ‖w‖ ^ 2 ≤ W ^ 2 := sq_le_sq' (by linarith [norm_nonneg w]) hw
  have hinv_le : 1 / (2 * θ) ≤ 1 / (2 * θ₀) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hw_term : (1 / (2 * θ)) * ‖w‖ ^ 2 ≤ W ^ 2 / (2 * θ₀) :=
    ((mul_le_mul_of_nonneg_right hinv_le (sq_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hw_sq (by positivity))).trans_eq (by ring)
  have hquad_le : (θ / 4) * ‖u + θ⁻¹ • w‖ ^ 2 ≤
      max (L_upper - C_min) 0 + W ^ 2 / (2 * θ₀) := by
    have hdiff : L_upper - C x ≤ max (L_upper - C_min) 0 :=
      (sub_le_sub_left hC L_upper).trans (le_max_left _ _)
    linarith
  have hsq_le : ‖u + θ⁻¹ • w‖ ^ 2 ≤
      (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) / θ := by
    have hmul := mul_le_mul_of_nonneg_left hquad_le (by positivity : 0 ≤ 4 / θ)
    have hleft : (4 / θ) * ((θ / 4) * ‖u + θ⁻¹ • w‖ ^ 2) = ‖u + θ⁻¹ • w‖ ^ 2 := by
      field_simp [hθ_pos.ne']
    have hright : (4 / θ) * (max (L_upper - C_min) 0 + W ^ 2 / (2 * θ₀)) =
        (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) / θ := by
      field_simp [hθ_pos.ne', hθ₀.ne']
      ring
    linarith
  have hsqrt1 : ‖u + θ⁻¹ • w‖ ≤
      Real.sqrt (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) / Real.sqrt θ := by
    calc ‖u + θ⁻¹ • w‖ = Real.sqrt (‖u + θ⁻¹ • w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt ((4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) / θ) :=
          Real.sqrt_le_sqrt hsq_le
      _ = Real.sqrt (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) / Real.sqrt θ :=
          Real.sqrt_div (by positivity) θ
  have hsqrt_le : Real.sqrt θ₀ ≤ Real.sqrt θ := Real.sqrt_le_sqrt hθ
  have hsqrt2 : ‖θ⁻¹ • w‖ ≤ (W / Real.sqrt θ₀) / Real.sqrt θ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hθ_pos)]
    have h1 : θ⁻¹ * ‖w‖ ≤ W / θ := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hw (inv_pos.2 hθ_pos).le
    have h2 : W / θ = (W / Real.sqrt θ) / Real.sqrt θ := by
      rw [div_div, Real.mul_self_sqrt hθ_pos.le]
    have h3 : W / Real.sqrt θ ≤ W / Real.sqrt θ₀ :=
      div_le_div_of_nonneg_left hW_nn (Real.sqrt_pos.2 hθ₀) hsqrt_le
    exact h1.trans (h2 ▸ div_le_div_of_nonneg_right h3 (Real.sqrt_nonneg θ))
  have htri : ‖u‖ ≤ ‖u + θ⁻¹ • w‖ + ‖θ⁻¹ • w‖ := by
    calc ‖u‖ = ‖(u + θ⁻¹ • w) - θ⁻¹ • w‖ := by rw [add_sub_cancel_right]
      _ ≤ ‖u + θ⁻¹ • w‖ + ‖θ⁻¹ • w‖ := norm_sub_le _ _
  calc ‖u‖ ≤ ‖u + θ⁻¹ • w‖ + ‖θ⁻¹ • w‖ := htri
    _ ≤ Real.sqrt (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) / Real.sqrt θ +
        (W / Real.sqrt θ₀) / Real.sqrt θ := add_le_add hsqrt1 hsqrt2
    _ = (Real.sqrt (4 * max (L_upper - C_min) 0 + 2 * W ^ 2 / θ₀) + W / Real.sqrt θ₀) /
        Real.sqrt θ := (add_div _ _ _).symm

/-- Faster $O(1/\theta)$ slack bound under bounded unprojected dual multiplier
$\|w + \theta u\| \le W$ and $\|w\| \le W$. -/
theorem norm_u_le_of_bounded_unprojected_dual {w u : H} {θ W : ℝ} (hθ : 0 < θ)
    (hbound : ‖w + θ • u‖ ≤ W) (hw : ‖w‖ ≤ W) :
    ‖u‖ ≤ 2 * W / θ := by
  have hsmul : ‖θ • u‖ ≤ 2 * W := by
    calc ‖θ • u‖ = ‖(w + θ • u) - w‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖w + θ • u‖ + ‖w‖ := norm_sub_le _ _
      _ ≤ W + W := add_le_add hbound hw
      _ = 2 * W := by ring
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hθ] at hsmul
  exact (le_div_iff₀' hθ).2 hsmul

end CompletionAndBounds

/-! ### 3. Geometric Series and Adaptive $\theta$-Plateau Counting -/

section GeometricPlateau

/-- Weighted geometric series identity $\sum_{n=0}^{\infty} n \gamma^{-n} = \gamma / (\gamma - 1)^2$
for any $\gamma > 1$. -/
theorem tsum_coe_mul_inv_pow {γ : ℝ} (hγ : 1 < γ) :
    ∑' n : ℕ, (n : ℝ) * γ⁻¹ ^ n = γ / (γ - 1) ^ 2 := by
  have hnorm : ‖γ⁻¹‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 (by linarith))]
    exact inv_lt_one_of_one_lt₀ hγ
  rw [tsum_coe_mul_geometric_of_norm_lt_one hnorm]
  have hγ_ne : γ ≠ 0 := by linarith
  have hγ1_ne : γ - 1 ≠ 0 := by linarith
  field_simp

/-- Adaptive $\theta$-plateau geometric sum bound: for $\gamma > 1$ and $b, c \ge 0$,
$$\sum_{m=0}^{J-1} \bigl(b + c(J - m)\bigr) \gamma^m
  \le \gamma^J \left(\frac{b}{\gamma - 1} + \frac{c\gamma}{(\gamma - 1)^2}\right).$$ -/
theorem sum_linear_plateau_mul_pow_le {γ b c : ℝ} (hγ : 1 < γ) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (J : ℕ) :
    ∑ m ∈ Finset.range J, (b + c * (J - m : ℕ)) * γ ^ m ≤
      γ ^ J * (b / (γ - 1) + c * γ / (γ - 1) ^ 2) := by
  have hγ_pos : 0 < γ := by linarith
  have hγ1_pos : 0 < γ - 1 := by linarith
  have hsplit : ∑ m ∈ Finset.range J, (b + c * (J - m : ℕ)) * γ ^ m =
      b * ∑ m ∈ Finset.range J, γ ^ m +
        c * ∑ m ∈ Finset.range J, ((J - m : ℕ) : ℝ) * γ ^ m := by
    simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  have hgeom : ∑ m ∈ Finset.range J, γ ^ m ≤ γ ^ J / (γ - 1) := by
    rw [le_div_iff₀ hγ1_pos, geom_sum_mul]
    linarith
  have hlin : ∑ m ∈ Finset.range J, ((J - m : ℕ) : ℝ) * γ ^ m ≤
      γ ^ J * (γ / (γ - 1) ^ 2) := by
    have hrefl : ∑ m ∈ Finset.range J, ((J - m : ℕ) : ℝ) * γ ^ m =
        ∑ k ∈ Finset.range J, ((k + 1 : ℕ) : ℝ) * (γ ^ J * γ⁻¹ ^ (k + 1)) := by
      rw [← Finset.sum_range_reflect (fun m ↦ ((J - m : ℕ) : ℝ) * γ ^ m) J]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkJ : k < J := Finset.mem_range.1 hk
      have hsub : J - (J - 1 - k) = k + 1 := by omega
      have hpow : γ ^ (J - 1 - k) = γ ^ J * γ⁻¹ ^ (k + 1) := by
        have hexp : γ ^ (J - 1 - k) * γ ^ (k + 1) = γ ^ J := by
          rw [← pow_add, show J - 1 - k + (k + 1) = J by omega]
        rw [inv_pow]
        exact (eq_mul_inv_iff_mul_eq₀ (pow_ne_zero (k + 1) hγ_pos.ne')).2 hexp
      rw [hsub, hpow]
    have hshift : ∑ k ∈ Finset.range J, ((k + 1 : ℕ) : ℝ) * γ⁻¹ ^ (k + 1) ≤
        ∑ n ∈ Finset.range (J + 1), (n : ℝ) * γ⁻¹ ^ n := by
      rw [Finset.sum_range_succ']
      simp [Nat.cast_add]
    have hnorm : ‖γ⁻¹‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 hγ_pos)]
      exact inv_lt_one_of_one_lt₀ hγ
    have hsum := (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable
    have hle_tsum : ∑ n ∈ Finset.range (J + 1), (n : ℝ) * γ⁻¹ ^ n ≤
        ∑' n : ℕ, (n : ℝ) * γ⁻¹ ^ n :=
      hsum.sum_le_tsum (Finset.range (J + 1)) fun n _ ↦ by positivity
    calc ∑ m ∈ Finset.range J, ((J - m : ℕ) : ℝ) * γ ^ m
        = γ ^ J * ∑ k ∈ Finset.range J, ((k + 1 : ℕ) : ℝ) * γ⁻¹ ^ (k + 1) := by
          rw [hrefl, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ γ ^ J * ∑ n ∈ Finset.range (J + 1), (n : ℝ) * γ⁻¹ ^ n :=
          mul_le_mul_of_nonneg_left hshift (pow_nonneg hγ_pos.le J)
      _ ≤ γ ^ J * ∑' n : ℕ, (n : ℝ) * γ⁻¹ ^ n :=
          mul_le_mul_of_nonneg_left hle_tsum (pow_nonneg hγ_pos.le J)
      _ = γ ^ J * (γ / (γ - 1) ^ 2) := by rw [tsum_coe_mul_inv_pow hγ]
  have h1 := mul_le_mul_of_nonneg_left hgeom hb
  have h2 := mul_le_mul_of_nonneg_left hlin hc
  calc ∑ m ∈ Finset.range J, (b + c * (J - m : ℕ)) * γ ^ m
      = b * ∑ m ∈ Finset.range J, γ ^ m +
          c * ∑ m ∈ Finset.range J, ((J - m : ℕ) : ℝ) * γ ^ m := hsplit
    _ ≤ b * (γ ^ J / (γ - 1)) + c * (γ ^ J * (γ / (γ - 1) ^ 2)) := add_le_add h1 h2
    _ = γ ^ J * (b / (γ - 1) + c * γ / (γ - 1) ^ 2) := by ring

end GeometricPlateau

end AugmentedLagrangian

end
