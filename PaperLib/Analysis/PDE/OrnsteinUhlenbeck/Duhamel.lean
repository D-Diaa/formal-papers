module

public import PaperLib.Analysis.PDE.OrnsteinUhlenbeck.Semigroup

/-!
# Gradient Smoothing and Duhamel Integrals for the Ornstein–Uhlenbeck Semigroup

Gradient smoothing estimates and infinite-horizon / finite-horizon Duhamel integral theory for the
Ornstein–Uhlenbeck semigroup on `GaussianWeightedSpace N θ` (`X_θ`):

* spatial differentiation under the integral sign `hasFDerivAt_ouSemigroupFun` and `C¹` regularity
  `contDiff_one_ouSemigroupFun`,
* the gradient smoothing estimate `exists_ouSemigroup_grad_bound` and its `gradient` equivalent
  `exists_ouSemigroup_gradient_bound` with kernel weight `ouGradKernelWeight`,
* pointwise Duhamel integrals from `-∞` (`ouDuhamelInfFun`) and from a finite horizon `τ₀`
  (`ouDuhamelFinFun`),
* bundled `GaussianWeightedSpace N θ`-valued infinite-horizon and finite-horizon Duhamel integrals
  `ouDuhamelInfX` and `ouDuhamelFinX` for mean-zero continuous sources `g : ℝ → X_{θ₁}`
  (`0 < θ < θ₁ < 1`), with zero-mean preservation, exponential weighted norm bounds via
  `ouSpectralGapConst`, time continuity, and semigroup restart identities.

## Main declarations

* `TauCeti.PDE.ouGradKernelWeight`, `TauCeti.PDE.mehlerKernelFDerivY`,
  `TauCeti.PDE.hasFDerivAt_ouSemigroupFun`, `TauCeti.PDE.contDiff_one_ouSemigroupFun`,
  `TauCeti.PDE.exists_ouSemigroup_grad_bound`, `TauCeti.PDE.exists_ouSemigroup_gradient_bound`:
  spatial differentiability and gradient smoothing on `Q(X_{θ₁})`.
* `TauCeti.PDE.ouDuhamelInfFun`, `TauCeti.PDE.ouDuhamelFinFun`: pointwise infinite-horizon and
  finite-horizon Duhamel integrals.
* `TauCeti.PDE.ouDuhamelInfX`, `TauCeti.PDE.integral_ouDuhamelInfX_eq_zero`,
  `TauCeti.PDE.norm_ouDuhamelInfX_le`, `TauCeti.PDE.continuous_ouDuhamelInfX`,
  `TauCeti.PDE.continuousOn_ouDuhamelInfX`, `TauCeti.PDE.ouDuhamelInfFun_restart`: infinite-horizon
  Duhamel integral in `X_θ` on `(-∞, T_top]`.
* `TauCeti.PDE.ouDuhamelFinX`, `TauCeti.PDE.integral_ouDuhamelFinX_eq_zero`,
  `TauCeti.PDE.norm_ouDuhamelFinX_le`, `TauCeti.PDE.continuous_ouDuhamelFinX`,
  `TauCeti.PDE.continuousOn_ouDuhamelFinX`, `TauCeti.PDE.ouDuhamelFinFun_restart`: finite-horizon
  Duhamel integral in `X_θ` on `[T_bot, T_top]`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open Filter MeasureTheory Real Set
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

/-! ### Part 1: Gradient smoothing estimate -/

section GradientSmoothing

private theorem one_sub_sq_pos_duhamel {w : ℝ} (hw : |w| < 1) : 0 < 1 - w ^ 2 := by
  have : w ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg w]
  linarith

private theorem abs_exp_neg_half_lt_one_duhamel {s : ℝ} (hs : 0 < s) : |Real.exp (-s / 2)| < 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]; linarith

private theorem integrable_exp_neg_div_four_duhamel {N : ℕ} {θ : ℝ} (hθ : 0 < θ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-θ * ‖x‖ ^ 2 / 4)) := by
  rw [show (fun x : EuclideanSpace ℝ (Fin N) ↦ Real.exp (-θ * ‖x‖ ^ 2 / 4)) =
    fun x ↦ Real.exp (-(θ / 4) * ‖x‖ ^ 2) from funext fun x ↦ by congr 1; ring]
  exact integrable_exp_neg_mul_norm_sq (by positivity)

private theorem mul_exp_neg_le_duhamel {c t : ℝ} (hc : 0 < c) : t * Real.exp (-c * t) ≤ 1 / c := by
  have h1 : c * t ≤ Real.exp (c * t) := by linarith [Real.add_one_le_exp (c * t)]
  have h2 := (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, show c * t + -c * t = 0 by ring, Real.exp_zero])
  rw [le_div_iff₀ hc]; linarith

private theorem r_mul_exp_neg_sq_le_one {r : ℝ} : r * Real.exp (-(r ^ 2)) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ((by nlinarith [sq_nonneg (r - 1)] : r ≤ r ^ 2 + 1).trans
    (Real.add_one_le_exp (r ^ 2))) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

/-- The gradient smoothing kernel weight `k(s) = s^(-1/2)` for `s ≤ 1`, `exp(-s/2)` for `s > 1`. -/
def ouGradKernelWeight (s : ℝ) : ℝ :=
  if s ≤ 1 then s ^ (-(1 : ℝ) / 2) else Real.exp (-s / 2)

/-- Defining formula for `ouGradKernelWeight`. -/
theorem ouGradKernelWeight_def (s : ℝ) :
    ouGradKernelWeight s = if s ≤ 1 then s ^ (-(1 : ℝ) / 2) else Real.exp (-s / 2) := by rfl

theorem ouGradKernelWeight_of_le_one {s : ℝ} (hs : s ≤ 1) :
    ouGradKernelWeight s = s ^ (-(1 : ℝ) / 2) := ite_eq_left hs

theorem ouGradKernelWeight_of_one_lt {s : ℝ} (hs : 1 < s) :
    ouGradKernelWeight s = Real.exp (-s / 2) := ite_eq_right (not_le.mpr hs)

theorem ouGradKernelWeight_pos {s : ℝ} (hs : 0 < s) : 0 < ouGradKernelWeight s := by
  by_cases hs1 : s ≤ 1
  · rw [ouGradKernelWeight_of_le_one hs1]; positivity
  · rw [ouGradKernelWeight_of_one_lt (not_le.mp hs1)]; exact Real.exp_pos _

/-- Spatial Fréchet derivative `D_y K_w(y, x)` of the Mehler kernel. -/
def mehlerKernelFDerivY (N : ℕ) (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  (-(mehlerKernel N w y x / (2 * (1 - w ^ 2)))) •
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x))

/-- Defining formula for `mehlerKernelFDerivY`. -/
theorem mehlerKernelFDerivY_def (N : ℕ) (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    mehlerKernelFDerivY N w y x =
      (-(mehlerKernel N w y x / (2 * (1 - w ^ 2)))) •
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x)) := by rfl

private theorem hasFDerivAt_mehlerKernel_y {N : ℕ} {w : ℝ} (hw : |w| < 1)
    (y x : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (fun z ↦ mehlerKernel N w z x) (mehlerKernelFDerivY N w y x) y := by
  have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos_duhamel hw
  have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ ‖z - w • x‖ ^ 2)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x)) y :=
    ((hasFDerivAt_id y).sub_const (w • x)).norm_sq.congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply])
  have h2 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin N) ↦ -‖z - w • x‖ ^ 2 / (4 * (1 - w ^ 2)))
      ((-(1 / (4 * (1 - w ^ 2)))) •
        ((2 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x))) y := by
    rw [show (fun z : EuclideanSpace ℝ (Fin N) ↦ -‖z - w • x‖ ^ 2 / (4 * (1 - w ^ 2))) =
      fun z ↦ (-(1 / (4 * (1 - w ^ 2)))) * ‖z - w • x‖ ^ 2 from funext fun z ↦ by ring]
    exact h1.const_mul _
  rw [show (fun z ↦ mehlerKernel N w z x) = fun z ↦ (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) *
    Real.exp (-‖z - w • x‖ ^ 2 / (4 * (1 - w ^ 2))) from funext fun z ↦ mehlerKernel_def N w z x]
  refine ((h2.exp).const_mul _).congr_fderiv ?_
  ext v; simp only [mehlerKernelFDerivY_def, mehlerKernel_def, smul_apply, smul_eq_mul,
    InnerProductSpace.toDual_apply_apply]
  have : (1 - w ^ 2) ≠ 0 := hb.ne'; field_simp; ring

private theorem norm_mehlerKernelFDerivY {N : ℕ} {w : ℝ} (hw : |w| < 1)
    (y x : EuclideanSpace ℝ (Fin N)) :
    ‖mehlerKernelFDerivY N w y x‖ =
      mehlerKernel N w y x * (‖y - w • x‖ / (2 * (1 - w ^ 2))) := by
  have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos_duhamel hw
  rw [mehlerKernelFDerivY_def, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos (div_pos (mehlerKernel_pos hw y x) (by positivity)),
    LinearIsometryEquiv.norm_map]; ring

private theorem norm_mehlerKernelFDerivY_le_uniform {N : ℕ} {w : ℝ} (hw : |w| < 1)
    (y x : EuclideanSpace ℝ (Fin N)) :
    ‖mehlerKernelFDerivY N w y x‖ ≤
      (4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) / Real.sqrt (1 - w ^ 2) := by
  have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos_duhamel hw
  rw [norm_mehlerKernelFDerivY hw, mehlerKernel_def]
  set r : ℝ := ‖y - w • x‖ / (2 * Real.sqrt (1 - w ^ 2))
  rw [show -‖y - w • x‖ ^ 2 / (4 * (1 - w ^ 2)) = -(r ^ 2) by
      simp only [r, div_pow, mul_pow, Real.sq_sqrt hb.le]; ring,
    show ‖y - w • x‖ / (2 * (1 - w ^ 2)) = r / Real.sqrt (1 - w ^ 2) by
      simp only [r]; have := Real.sqrt_pos.mpr hb; field_simp; rw [Real.sq_sqrt hb.le]]
  calc _ = ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) / Real.sqrt (1 - w ^ 2)) *
          (r * Real.exp (-(r ^ 2))) := by ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) r_mul_exp_neg_sq_le_one

private def mehlerKernelFDerivYDerivW (N : ℕ) (w : ℝ) (y x : EuclideanSpace ℝ (Fin N)) :
    EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ :=
  mehlerKernel N w y x •
    ((1 / (2 * (1 - w ^ 2))) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x -
      (w / (1 - w ^ 2) ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x)) +
  mehlerKernelDerivW N w y x •
    (-(1 / (2 * (1 - w ^ 2))) •
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x))

private theorem hasDerivAt_mehlerKernelFDerivY_w {N : ℕ} {w : ℝ} (hw : |w| < 1)
    (y x : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (fun u ↦ mehlerKernelFDerivY N u y x) (mehlerKernelFDerivYDerivW N w y x) w := by
  have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos_duhamel hw
  rw [show (fun u ↦ mehlerKernelFDerivY N u y x) = fun u ↦ mehlerKernel N u y x •
      ((-(1 / (2 * (1 - u ^ 2)))) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - u • x)) from funext fun u ↦ by
    simp only [mehlerKernelFDerivY_def, smul_smul]; congr 1; ring]
  have hdb : HasDerivAt (fun u : ℝ ↦ 1 - u ^ 2) (-2 * w) w :=
    ((hasDerivAt_const w (1 : ℝ)).sub ((hasDerivAt_id w).pow 2)).congr_deriv (by simp [pow_one])
  have hdc : HasDerivAt (fun u : ℝ ↦ -(1 / (2 * (1 - u ^ 2)))) (-(w / (1 - w ^ 2) ^ 2)) w := by
    refine (((hasDerivAt_const w (1 : ℝ)).div (hdb.const_mul 2) (by positivity)).neg).congr_deriv ?_
    have : (1 - w ^ 2) ≠ 0 := hb.ne'; field_simp; ring
  have hdv : HasDerivAt (fun u : ℝ ↦
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - u • x))
      (-(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x)) w := by
    rw [show (fun u : ℝ ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - u • x)) =
      fun u ↦ InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) y -
        u • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x from
      funext fun u ↦ by simp [map_sub, map_smul]]
    exact ((hasDerivAt_const w _).sub ((hasDerivAt_id w).smul_const _)).congr_deriv (by simp)
  exact (hasDerivAt_mehlerKernel_w hw y x).smul ((hdc.smul hdv).congr_deriv (by
    ext v; simp only [add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul]; ring))

private theorem exists_bound_mehlerKernelFDerivYDerivW {N : ℕ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀)
    (hθ₀₁ : θ₀ < θ₁) (hθ₁ : θ₁ < 1) :
    ∃ C > 0, ∀ {w : ℝ}, 0 ≤ w → w ≤ Real.exp (-1 / 2) →
      ∀ y x : EuclideanSpace ℝ (Fin N),
        Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * ‖mehlerKernelFDerivYDerivW N w y x‖ *
            Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) ≤
          C * Real.exp (-(θ₀ * (1 - θ₀) * (1 - Real.exp (-1)) / 32) * (‖x‖ ^ 2 + ‖y‖ ^ 2)) := by
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set b₀ : ℝ := 1 - Real.exp (-1)
  have hb₀ : 0 < b₀ := sub_pos.mpr he1
  set c₃ : ℝ := θ₀ * (1 - θ₀) * b₀ / 32
  have hc₃ : 0 < c₃ := by have := hθ₀₁.trans hθ₁; positivity
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := exists_bound_mehlerKernelDerivW (N := N) hθ₀ hθ₀₁.le hθ₁
  set P₀ : ℝ := (4 * Real.pi * b₀) ^ (-(N : ℝ) / 2)
  set K₁ : ℝ := C₁ * (1 / b₀) * (1 + 1 / c₃)
  set K₂ : ℝ := P₀ * (1 / (2 * b₀) + 2 / b₀ ^ 2) * (1 + 1 / c₃)
  refine ⟨K₁ + K₂, by positivity, fun {w} hw0 hw y x ↦ ?_⟩
  have hw_le1 : w ≤ 1 := hw.trans (Real.exp_le_one_iff.mpr (by norm_num))
  have hw2 : w ^ 2 ≤ Real.exp (-1) :=
    (pow_le_pow_left₀ hw0 hw 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
  set b : ℝ := 1 - w ^ 2
  have hb_ge : b₀ ≤ b := by simp only [b, b₀]; linarith
  have hb_pos : 0 < b := hb₀.trans_le hb_ge
  have hw_abs : |w| < 1 := by
    rw [abs_of_nonneg hw0]; exact hw.trans_lt (Real.exp_lt_one_iff.mpr (by norm_num))
  set t : ℝ := ‖x‖ ^ 2 + ‖y‖ ^ 2
  have ht : 0 ≤ t := by positivity
  have hsub_le : ‖y - w • x‖ ≤ 2 * (1 + t) := by
    have h1 : ‖y - w • x‖ ≤ ‖y‖ + ‖x‖ := (norm_sub_le _ _).trans (by
      rw [norm_smul, Real.norm_of_nonneg hw0]; nlinarith [norm_nonneg x])
    nlinarith [sq_nonneg (‖y‖ - 1), sq_nonneg (‖x‖ - 1)]
  have hx_le : ‖x‖ ≤ 1 + t := by nlinarith [sq_nonneg (‖x‖ - 1), sq_nonneg ‖y‖]
  have habs_t : (1 + t) * Real.exp (-c₃ * t) ≤ 1 + 1 / c₃ := by
    have hte := mul_exp_neg_le_duhamel hc₃ (t := t)
    have he1' : Real.exp (-c₃ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hsplit : (1 + t) * Real.exp (-c₃ * t) = Real.exp (-c₃ * t) + t * Real.exp (-c₃ * t) := by
      ring
    linarith
  have hexp_s : Real.exp (-(2 * c₃) * t) = Real.exp (-c₃ * t) * Real.exp (-c₃ * t) := by
    rw [← Real.exp_add]; congr 1; ring
  have hterm1 : Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
      ‖mehlerKernelDerivW N w y x •
        (-(1 / (2 * b)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x))‖ *
      Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) ≤ K₁ * Real.exp (-c₃ * t) := by
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_neg,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * b)), LinearIsometryEquiv.norm_map]
    have hdw := hC₁ hw0 hw y x
    rw [show θ₀ * (1 - θ₀) * (1 - Real.exp (-1)) / 16 = 2 * c₃ by simp only [c₃, b₀]; ring] at hdw
    have hfac : 1 / (2 * b) * ‖y - w • x‖ ≤ (1 / b₀) * (1 + t) := by
      calc 1 / (2 * b) * ‖y - w • x‖ ≤ 1 / (2 * b) * (2 * (1 + t)) := by gcongr
        _ = (1 / b) * (1 + t) := by field_simp
        _ ≤ (1 / b₀) * (1 + t) := by gcongr
    calc _ = (Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * |mehlerKernelDerivW N w y x| *
            Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) * (1 / (2 * b) * ‖y - w • x‖) := by ring
      _ ≤ (C₁ * Real.exp (-(2 * c₃) * t)) * ((1 / b₀) * (1 + t)) :=
          mul_le_mul hdw hfac (by positivity) (by positivity)
      _ = C₁ * (1 / b₀) * ((1 + t) * Real.exp (-c₃ * t)) * Real.exp (-c₃ * t) := by
          rw [hexp_s]; ring
      _ ≤ K₁ * Real.exp (-c₃ * t) := by simp only [K₁]; gcongr
  have hterm2 : Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
      ‖mehlerKernel N w y x •
        ((1 / (2 * b)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x -
          (w / b ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x))‖ *
      Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) ≤ K₂ * Real.exp (-c₃ * t) := by
    rw [norm_smul, Real.norm_of_nonneg (mehlerKernel_pos hw_abs y x).le]
    have hvec_norm : ‖(1 / (2 * b)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x -
        (w / b ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x)‖ ≤
        (1 / (2 * b₀) + 2 / b₀ ^ 2) * (1 + t) := by
      have hdiv1 : 1 / (2 * b) ≤ 1 / (2 * b₀) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      have hdiv2 : w / b ^ 2 ≤ 1 / b₀ ^ 2 :=
        div_le_div₀ zero_le_one hw_le1 (by positivity) (pow_le_pow_left₀ hb₀.le hb_ge 2)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity), LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map]
      calc 1 / (2 * b) * ‖x‖ + w / b ^ 2 * ‖y - w • x‖
          ≤ 1 / (2 * b₀) * (1 + t) + (1 / b₀ ^ 2) * (2 * (1 + t)) := by gcongr
        _ = (1 / (2 * b₀) + 2 / b₀ ^ 2) * (1 + t) := by ring
    have hK_exp : Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * mehlerKernel N w y x *
        Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) ≤ P₀ * Real.exp (-(2 * c₃) * t) :=
      (mehlerKernel_weighted_decay hθ₀ hθ₀₁.le hθ₁ hw0 hw y x).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
          rw [show θ₀ * (1 - θ₀) * (1 - Real.exp (-1)) / 8 = 4 * c₃ by simp only [c₃, b₀]; ring]
          nlinarith)) (by positivity))
    calc _ = (Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * mehlerKernel N w y x * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) *
            ‖(1 / (2 * b)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x -
              (w / b ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x)‖ := by
          ring
      _ ≤ (P₀ * Real.exp (-(2 * c₃) * t)) * ((1 / (2 * b₀) + 2 / b₀ ^ 2) * (1 + t)) :=
          mul_le_mul hK_exp hvec_norm (norm_nonneg _) (by positivity)
      _ = P₀ * (1 / (2 * b₀) + 2 / b₀ ^ 2) * ((1 + t) * Real.exp (-c₃ * t)) *
            Real.exp (-c₃ * t) := by rw [hexp_s]; ring
      _ ≤ K₂ * Real.exp (-c₃ * t) := by simp only [K₂]; gcongr
  have hadd : ‖mehlerKernelFDerivYDerivW N w y x‖ ≤
      ‖mehlerKernel N w y x • ((1 / (2 * b)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) x -
        (w / b ^ 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x))‖ +
      ‖mehlerKernelDerivW N w y x • (-(1 / (2 * b)) •
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (y - w • x))‖ := norm_add_le _ _
  have hmul := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hadd (Real.exp_pos (θ₀ * ‖y‖ ^ 2 / 4)).le)
    (Real.exp_pos (-θ₁ * ‖x‖ ^ 2 / 4)).le
  linarith

private theorem continuous_mehlerKernelFDerivY_right {N : ℕ} (w : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : Continuous (fun x ↦ mehlerKernelFDerivY N w y x) :=
  (((continuous_mehlerKernel_right w y).div_const _).neg).smul
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp (by fun_prop))

private theorem continuous_mehlerKernelFDerivY_left {N : ℕ} (w : ℝ)
    (x : EuclideanSpace ℝ (Fin N)) : Continuous (fun y ↦ mehlerKernelFDerivY N w y x) :=
  (((continuous_mehlerKernel_left w x).div_const _).neg).smul
    ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))).continuous.comp (by fun_prop))

private theorem norm_smul_mehlerKernelFDerivY_le {N : ℕ} {θ₁ w : ℝ} (hw : |w| < 1)
    (g : GaussianWeightedSpace N θ₁) (y x : EuclideanSpace ℝ (Fin N)) :
    ‖g x • mehlerKernelFDerivY N w y x‖ ≤
      ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) / Real.sqrt (1 - w ^ 2)) *
        (‖g‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) := by
  rw [norm_smul, Real.norm_eq_abs]
  calc |g x| * ‖mehlerKernelFDerivY N w y x‖
      ≤ (‖g‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) *
          ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) / Real.sqrt (1 - w ^ 2)) :=
        mul_le_mul (g.abs_apply_le x) (norm_mehlerKernelFDerivY_le_uniform hw y x)
          (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Differentiation under the integral sign for `ouSemigroupFun s g` (`s > 0`, `g ∈ X_{θ₁}`). -/
theorem hasFDerivAt_ouSemigroupFun {N : ℕ} {θ₁ : ℝ} (hθ₁ : 0 < θ₁) {s : ℝ} (hs : 0 < s)
    (g : GaussianWeightedSpace N θ₁) (y : EuclideanSpace ℝ (Fin N)) :
    HasFDerivAt (ouSemigroupFun s g)
      (∫ x, g x • mehlerKernelFDerivY N (Real.exp (-s / 2)) y x) y := by
  set w : ℝ := Real.exp (-s / 2)
  have hw := abs_exp_neg_half_lt_one_duhamel hs
  rw [show ouSemigroupFun s g = fun z ↦ ∫ x, mehlerKernel N w z x * g x from
    funext fun z ↦ ouSemigroupFun_of_pos hs g z]
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z x ↦ mehlerKernel N w z x * g x) (F' := fun z x ↦ g x • mehlerKernelFDerivY N w z x)
    (bound := fun x ↦ ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) / Real.sqrt (1 - w ^ 2)) *
      (‖g‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)))
    Filter.univ_mem
    (Eventually.of_forall fun z ↦ (integrable_mehlerKernel_mul hw hθ₁ g z).aestronglyMeasurable)
    (integrable_mehlerKernel_mul hw hθ₁ g y)
    (g.continuous.smul (continuous_mehlerKernelFDerivY_right w y)).aestronglyMeasurable
    (Eventually.of_forall fun x z _ ↦ norm_smul_mehlerKernelFDerivY_le hw g z x)
    (((integrable_exp_neg_div_four_duhamel hθ₁).const_mul ‖g‖).const_mul _)
    (Eventually.of_forall fun x z _ ↦
      ((hasFDerivAt_mehlerKernel_y hw z x).mul_const (g x)).congr_fderiv (by ext v; simp [w]))

/-- `ouSemigroupFun s g` is `C¹` on `ℝ^N` for every `s > 0` and `g ∈ X_{θ₁}` (`0 < θ₁`). -/
theorem contDiff_one_ouSemigroupFun {N : ℕ} {θ₁ : ℝ} (hθ₁ : 0 < θ₁) {s : ℝ} (hs : 0 < s)
    (g : GaussianWeightedSpace N θ₁) : ContDiff ℝ 1 (ouSemigroupFun s g) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y ↦ (hasFDerivAt_ouSemigroupFun hθ₁ hs g y).differentiableAt, ?_⟩
  rw [show fderiv ℝ (ouSemigroupFun s g) =
    fun y ↦ ∫ x, g x • mehlerKernelFDerivY N (Real.exp (-s / 2)) y x from
      funext fun y ↦ (hasFDerivAt_ouSemigroupFun hθ₁ hs g y).fderiv]
  set w : ℝ := Real.exp (-s / 2)
  have hw := abs_exp_neg_half_lt_one_duhamel hs
  exact continuous_of_dominated (F := fun y x ↦ g x • mehlerKernelFDerivY N w y x)
    (bound := fun x ↦ ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2) / Real.sqrt (1 - w ^ 2)) *
      (‖g‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)))
    (fun z ↦ (g.continuous.smul (continuous_mehlerKernelFDerivY_right w z)).aestronglyMeasurable)
    (fun z ↦ Eventually.of_forall fun x ↦ norm_smul_mehlerKernelFDerivY_le hw g z x)
    (((integrable_exp_neg_div_four_duhamel hθ₁).const_mul ‖g‖).const_mul _)
    (Eventually.of_forall fun x ↦
      (continuous_const (y := g x)).smul (continuous_mehlerKernelFDerivY_left w x))

private theorem ouSemigroup_grad_bound_short {N : ℕ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (g : GaussianWeightedSpace N θ₁)
    (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
        ‖∫ x, g x • mehlerKernelFDerivY N (Real.exp (-s / 2)) y x‖ ≤
      ((1 / Real.sqrt (1 - θ₁)) * θ₁ ^ (-(N : ℝ) / 2) *
        (1 / Real.sqrt (1 - Real.exp (-1)))) * s ^ (-(1 : ℝ) / 2) * ‖g‖ := by
  have hθ₁_pos : 0 < θ₁ := hθ₀.trans hθ₀₁
  have hμ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set w : ℝ := Real.exp (-s / 2)
  have hw := abs_exp_neg_half_lt_one_duhamel hs
  set b : ℝ := 1 - w ^ 2
  have hb : 0 < b := one_sub_sq_pos_duhamel hw
  set b' : ℝ := b / θ₁
  have hb' : 0 < b' := by positivity
  have hpw : ∀ x : EuclideanSpace ℝ (Fin N),
      ‖g x • mehlerKernelFDerivY N w y x‖ ≤
        ((1 / Real.sqrt (1 - θ₁)) * (1 / Real.sqrt b) * θ₁ ^ (-(N : ℝ) / 2) * ‖g‖) *
          ((4 * Real.pi * b') ^ (-(N : ℝ) / 2) *
            Real.exp (-‖y - w • x‖ ^ 2 / (4 * b') - θ₁ * ‖x‖ ^ 2 / 4)) := fun x ↦ by
    rw [norm_smul, Real.norm_eq_abs, norm_mehlerKernelFDerivY hw, mehlerKernel_def]
    set r : ℝ := ‖y - w • x‖ / (2 * Real.sqrt b)
    have hre : r * Real.exp (-(1 - θ₁) * r ^ 2) ≤ 1 / Real.sqrt (1 - θ₁) := by
      have hu := r_mul_exp_neg_sq_le_one (r := Real.sqrt (1 - θ₁) * r)
      rw [show -((Real.sqrt (1 - θ₁) * r) ^ 2) = -(1 - θ₁) * r ^ 2 by
        rw [mul_pow, Real.sq_sqrt hμ.le]; ring] at hu
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hμ)]; linarith
    have hexp_split : Real.exp (-‖y - w • x‖ ^ 2 / (4 * b)) =
        Real.exp (-(1 - θ₁) * r ^ 2) * Real.exp (-‖y - w • x‖ ^ 2 / (4 * b')) := by
      rw [← Real.exp_add]; congr 1
      simp only [r, b', div_pow, mul_pow, Real.sq_sqrt hb.le]; field_simp; ring
    have hpre_split : (4 * Real.pi * b) ^ (-(N : ℝ) / 2) =
        θ₁ ^ (-(N : ℝ) / 2) * (4 * Real.pi * b') ^ (-(N : ℝ) / 2) := by
      rw [show 4 * Real.pi * b = θ₁ * (4 * Real.pi * b') by simp only [b']; field_simp,
        Real.mul_rpow hθ₁_pos.le (by positivity)]
    have hfac : ‖y - w • x‖ / (2 * b) = r * (1 / Real.sqrt b) := by
      simp only [r]; have := Real.sqrt_pos.mpr hb; field_simp; rw [Real.sq_sqrt hb.le]
    calc _ ≤ (‖g‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) * ((4 * Real.pi * b) ^ (-(N : ℝ) / 2) *
            Real.exp (-‖y - w • x‖ ^ 2 / (4 * b)) * (‖y - w • x‖ / (2 * b))) := by
          gcongr; exact g.abs_apply_le x
      _ = (r * Real.exp (-(1 - θ₁) * r ^ 2)) *
            ((1 / Real.sqrt b) * θ₁ ^ (-(N : ℝ) / 2) * ‖g‖ * ((4 * Real.pi * b') ^ (-(N : ℝ) / 2) *
              (Real.exp (-‖y - w • x‖ ^ 2 / (4 * b')) * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)))) := by
          rw [hpre_split, hexp_split, hfac]; ring
      _ ≤ (1 / Real.sqrt (1 - θ₁)) * _ := mul_le_mul_of_nonneg_right hre (by positivity)
      _ = _ := by
          rw [← Real.exp_add, show -‖y - w • x‖ ^ 2 / (4 * b') + -θ₁ * ‖x‖ ^ 2 / 4 =
            -‖y - w • x‖ ^ 2 / (4 * b') - θ₁ * ‖x‖ ^ 2 / 4 by ring]; ring
  have hD1 : w ^ 2 + θ₁ * b' = 1 := by simp only [b', b]; field_simp; ring
  have hnorm_int : ‖∫ x, g x • mehlerKernelFDerivY N w y x‖ ≤
      ((1 / Real.sqrt (1 - θ₁)) * (1 / Real.sqrt b) * θ₁ ^ (-(N : ℝ) / 2) * ‖g‖) *
        Real.exp (-θ₁ * ‖y‖ ^ 2 / 4) :=
    (norm_integral_le_of_norm_le
      (((@integrable_gaussian_shifted N w _ _ hb' hθ₁_pos y).const_mul _).const_mul _)
      (Eventually.of_forall hpw)).trans_eq (by
        rw [integral_const_mul, integral_const_mul, integral_gaussian_shifted hb' hθ₁_pos y,
          hD1, Real.one_rpow, one_mul, mul_one])
  have hb_ge_s : (1 - Real.exp (-1)) * s ≤ b := by
    have hbw : w ^ 2 = Real.exp (-s) := by simp only [w, sq, ← Real.exp_add]; congr 1; ring
    have hconv := convexOn_exp.2 (Set.mem_univ (-1 : ℝ)) (Set.mem_univ (0 : ℝ))
      hs.le (sub_nonneg.mpr hs1) (by ring)
    simp only [smul_eq_mul, mul_neg_one, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    simp only [b, hbw]; linarith
  have hinv_sqrt_b : 1 / Real.sqrt b ≤
      (1 / Real.sqrt (1 - Real.exp (-1))) * s ^ (-(1 : ℝ) / 2) := by
    have h1 : Real.sqrt (1 - Real.exp (-1)) * Real.sqrt s ≤ Real.sqrt b := by
      rw [← Real.sqrt_mul (sub_nonneg.mpr he1.le)]; exact Real.sqrt_le_sqrt hb_ge_s
    rw [show s ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt s by
      rw [neg_div, Real.rpow_neg hs.le, ← Real.sqrt_eq_rpow, one_div], one_div_mul_one_div]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hexp_le1 : Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * Real.exp (-θ₁ * ‖y‖ ^ 2 / 4) ≤ 1 := by
    rw [← Real.exp_add, Real.exp_le_one_iff]; nlinarith [show 0 ≤ ‖y‖ ^ 2 / 4 by positivity]
  calc Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * ‖∫ x, g x • mehlerKernelFDerivY N w y x‖
      ≤ ((1 / Real.sqrt (1 - θ₁)) * (1 / Real.sqrt b) * θ₁ ^ (-(N : ℝ) / 2) * ‖g‖) *
          (Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * Real.exp (-θ₁ * ‖y‖ ^ 2 / 4)) := by
        have := mul_le_mul_of_nonneg_left hnorm_int (Real.exp_pos (θ₀ * ‖y‖ ^ 2 / 4)).le
        linarith
    _ ≤ (1 / Real.sqrt (1 - θ₁)) * ((1 / Real.sqrt (1 - Real.exp (-1))) * s ^ (-(1 : ℝ) / 2)) *
          θ₁ ^ (-(N : ℝ) / 2) * ‖g‖ := by
        refine (mul_le_of_le_one_right (by positivity) hexp_le1).trans ?_; gcongr
    _ = _ := by ring

private theorem ouSemigroup_grad_bound_long {N : ℕ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (hC₂ : ∀ {w : ℝ}, 0 ≤ w → w ≤ Real.exp (-1 / 2) → ∀ y x : EuclideanSpace ℝ (Fin N),
      Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * ‖mehlerKernelFDerivYDerivW N w y x‖ *
          Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) ≤
        C₂ * Real.exp (-(θ₀ * (1 - θ₀) * (1 - Real.exp (-1)) / 32) * (‖x‖ ^ 2 + ‖y‖ ^ 2)))
    {s : ℝ} (hs1 : 1 < s) {g : GaussianWeightedSpace N θ₁} (hg_zero : ∫ x, g x = 0)
    (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
        ‖∫ x, g x • mehlerKernelFDerivY N (Real.exp (-s / 2)) y x‖ ≤
      C₂ * (Real.pi / (θ₀ * (1 - θ₀) * (1 - Real.exp (-1)) / 32)) ^ ((N : ℝ) / 2) *
        Real.exp (-s / 2) * ‖g‖ := by
  have hθ₁_pos : 0 < θ₁ := hθ₀.trans hθ₀₁
  have hs : 0 < s := by linarith
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  set c₃ : ℝ := θ₀ * (1 - θ₀) * (1 - Real.exp (-1)) / 32
  have hc₃ : 0 < c₃ := by have := hθ₀₁.trans hθ₁; positivity
  set w : ℝ := Real.exp (-s / 2)
  have hw0 : 0 < w := Real.exp_pos _
  have hw := abs_exp_neg_half_lt_one_duhamel hs
  have hw_le : w ≤ Real.exp (-1 / 2) := Real.exp_le_exp.mpr (by linarith)
  have hK0_indep : ∀ x, mehlerKernelFDerivY N 0 y x = mehlerKernelFDerivY N 0 y 0 := fun x ↦ by
    simp [mehlerKernelFDerivY_def, mehlerKernel_zero_eq_ouGaussian]
  have hK0_zero : ∫ x, g x • mehlerKernelFDerivY N 0 y x = 0 := by
    simp_rw [hK0_indep, integral_smul_const, hg_zero, zero_smul]
  have hint_w : Integrable (fun x ↦ g x • mehlerKernelFDerivY N w y x) :=
    ((g.integrable hθ₁_pos).norm.mul_const _).mono'
      (g.continuous.smul (continuous_mehlerKernelFDerivY_right w y)).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (norm_mehlerKernelFDerivY_le_uniform hw y x)
          (norm_nonneg _))
  have hdiff_eq : (∫ x, g x • mehlerKernelFDerivY N w y x) =
      ∫ x, g x • (mehlerKernelFDerivY N w y x - mehlerKernelFDerivY N 0 y x) := by
    simp_rw [smul_sub]
    rw [integral_sub hint_w
      (by simp_rw [hK0_indep]; exact (g.integrable hθ₁_pos).smul_const _), hK0_zero, sub_zero]
  have hc1 : Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * Real.exp (-θ₀ * ‖y‖ ^ 2 / 4) = 1 := by
    rw [← Real.exp_add, show θ₀ * ‖y‖ ^ 2 / 4 + -θ₀ * ‖y‖ ^ 2 / 4 = 0 by ring, Real.exp_zero]
  have hmvt : ∀ x : EuclideanSpace ℝ (Fin N),
      Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
          ‖mehlerKernelFDerivY N w y x - mehlerKernelFDerivY N 0 y x‖ *
          Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) ≤ w * C₂ * Real.exp (-c₃ * ‖x‖ ^ 2) := fun x ↦ by
    set B_x : ℝ := Real.exp (-θ₀ * ‖y‖ ^ 2 / 4) * Real.exp (θ₁ * ‖x‖ ^ 2 / 4) *
      (C₂ * Real.exp (-c₃ * ‖x‖ ^ 2))
    have hc2 : Real.exp (θ₁ * ‖x‖ ^ 2 / 4) * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) = 1 := by
      rw [← Real.exp_add, show θ₁ * ‖x‖ ^ 2 / 4 + -θ₁ * ‖x‖ ^ 2 / 4 = 0 by ring, Real.exp_zero]
    have hderiv_le : ∀ u ∈ Set.Icc (0 : ℝ) w, ‖mehlerKernelFDerivYDerivW N u y x‖ ≤ B_x :=
      fun u hu ↦ by
        have hexp_le : Real.exp (-c₃ * (‖x‖ ^ 2 + ‖y‖ ^ 2)) ≤ Real.exp (-c₃ * ‖x‖ ^ 2) :=
          Real.exp_le_exp.mpr (by nlinarith [sq_nonneg ‖y‖])
        have hmul := mul_le_mul_of_nonneg_left
          ((hC₂ hu.1 (hu.2.trans hw_le) y x).trans (mul_le_mul_of_nonneg_left hexp_le hC₂_pos.le))
          (mul_nonneg (Real.exp_pos (-θ₀ * ‖y‖ ^ 2 / 4)).le (Real.exp_pos (θ₁ * ‖x‖ ^ 2 / 4)).le)
        calc ‖mehlerKernelFDerivYDerivW N u y x‖
            = (Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * Real.exp (-θ₀ * ‖y‖ ^ 2 / 4)) *
                (Real.exp (θ₁ * ‖x‖ ^ 2 / 4) * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) *
                ‖mehlerKernelFDerivYDerivW N u y x‖ := by rw [hc1, hc2, one_mul, one_mul]
          _ ≤ B_x := by linarith
    have hlip := (convex_Icc (0 : ℝ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun u ↦ mehlerKernelFDerivY N u y x) (f' := fun u ↦ mehlerKernelFDerivYDerivW N u y x)
      (fun u hu ↦ (hasDerivAt_mehlerKernelFDerivY_w (by
        rw [abs_of_nonneg hu.1]
        exact (hu.2.trans hw_le).trans_lt (Real.exp_lt_one_iff.mpr (by norm_num)))
        y x).hasDerivWithinAt)
      hderiv_le (Set.left_mem_Icc.mpr hw0.le) (Set.right_mem_Icc.mpr hw0.le)
    rw [sub_zero, Real.norm_of_nonneg hw0.le] at hlip
    calc _ ≤ Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * (B_x * w) * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4) := by gcongr
      _ = (Real.exp (θ₀ * ‖y‖ ^ 2 / 4) * Real.exp (-θ₀ * ‖y‖ ^ 2 / 4)) *
            (Real.exp (θ₁ * ‖x‖ ^ 2 / 4) * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) *
            (w * C₂ * Real.exp (-c₃ * ‖x‖ ^ 2)) := by simp only [B_x]; ring
      _ = w * C₂ * Real.exp (-c₃ * ‖x‖ ^ 2) := by rw [hc1, hc2, one_mul, one_mul]
  rw [hdiff_eq]
  have h1 : ‖∫ x, g x • (mehlerKernelFDerivY N w y x - mehlerKernelFDerivY N 0 y x)‖ ≤
      Real.exp (-θ₀ * ‖y‖ ^ 2 / 4) * (w * C₂ * ‖g‖ * (Real.pi / c₃) ^ ((N : ℝ) / 2)) := by
    refine (norm_integral_le_of_norm_le (((integrable_exp_neg_mul_norm_sq (N := N) hc₃).const_mul
      (w * C₂ * ‖g‖)).const_mul (Real.exp (-θ₀ * ‖y‖ ^ 2 / 4)))
      (Eventually.of_forall fun x ↦ ?_)).trans_eq (by
      rw [integral_const_mul, integral_const_mul, integral_exp_neg_mul_norm_sq hc₃])
    rw [norm_smul, Real.norm_eq_abs]
    have hmul := mul_le_mul_of_nonneg_left (hmvt x)
      (by positivity : 0 ≤ Real.exp (-θ₀ * ‖y‖ ^ 2 / 4) * ‖g‖)
    have hstep : |g x| * ‖mehlerKernelFDerivY N w y x - mehlerKernelFDerivY N 0 y x‖ ≤
        (‖g‖ * Real.exp (-θ₁ * ‖x‖ ^ 2 / 4)) *
          ‖mehlerKernelFDerivY N w y x - mehlerKernelFDerivY N 0 y x‖ := by
      gcongr; exact g.abs_apply_le x
    have hrew := congrArg (· * (‖g‖ * ‖mehlerKernelFDerivY N w y x - mehlerKernelFDerivY N 0 y x‖ *
      Real.exp (-θ₁ * ‖x‖ ^ 2 / 4))) hc1
    linarith
  calc _ ≤ Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
          (Real.exp (-θ₀ * ‖y‖ ^ 2 / 4) * (w * C₂ * ‖g‖ * (Real.pi / c₃) ^ ((N : ℝ) / 2))) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = C₂ * (Real.pi / c₃) ^ ((N : ℝ) / 2) * w * ‖g‖ := by rw [← mul_assoc, hc1, one_mul]; ring

/-- Gradient smoothing estimate for the Ornstein–Uhlenbeck semigroup on mean-zero functions:
for `0 < θ₀ < θ₁ < 1`, there exists `C > 0` such that for all `s > 0` and `f ∈ X_{θ₁}`,
`S(s) (Q f)` is `C¹` and
`exp(θ₀ ‖y‖² / 4) * ‖fderiv ℝ (S(s) (Q f)) y‖ ≤ C * ouGradKernelWeight s * ‖f‖_{θ₁}`. -/
theorem exists_ouSemigroup_grad_bound {N : ℕ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) :
    ∃ C > 0, ∀ (s : ℝ) (_ : 0 < s) (f : GaussianWeightedSpace N θ₁),
      ContDiff ℝ 1 (ouSemigroupFun s (ouProjQ (hθ₀.trans hθ₀₁) hθ₁.le f)) ∧
      ∀ y : EuclideanSpace ℝ (Fin N),
        Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
            ‖fderiv ℝ (ouSemigroupFun s (ouProjQ (hθ₀.trans hθ₀₁) hθ₁.le f)) y‖ ≤
          C * ouGradKernelWeight s * ‖f‖ := by
  have hθ₁_pos : 0 < θ₁ := hθ₀.trans hθ₀₁
  have hμ : 0 < 1 - θ₁ := sub_pos.mpr hθ₁
  have he1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  obtain ⟨C₂, hC₂_pos, hC₂⟩ := exists_bound_mehlerKernelFDerivYDerivW (N := N) hθ₀ hθ₀₁ hθ₁
  set c₃ : ℝ := θ₀ * (1 - θ₀) * (1 - Real.exp (-1)) / 32
  have hc₃ : 0 < c₃ := by have := hθ₀₁.trans hθ₁; positivity
  set A_s : ℝ := (1 / Real.sqrt (1 - θ₁)) * θ₁ ^ (-(N : ℝ) / 2) *
    (1 / Real.sqrt (1 - Real.exp (-1)))
  set A_l : ℝ := C₂ * (Real.pi / c₃) ^ ((N : ℝ) / 2)
  set Q_bd : ℝ := 1 + θ₁ ^ (-(N : ℝ) / 2)
  refine ⟨max (A_s * Q_bd) (A_l * Q_bd), lt_of_lt_of_le (by positivity) (le_max_left _ _),
    fun s hs f ↦ ?_⟩
  set g : GaussianWeightedSpace N θ₁ := ouProjQ hθ₁_pos hθ₁.le f
  have hg_norm : ‖g‖ ≤ Q_bd * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_ouProjQ_le hθ₁_pos hθ₁.le) (norm_nonneg f))
  refine ⟨contDiff_one_ouSemigroupFun hθ₁_pos hs g, fun y ↦ ?_⟩
  rw [(hasFDerivAt_ouSemigroupFun hθ₁_pos hs g y).fderiv]
  by_cases hs1 : s ≤ 1
  · rw [ouGradKernelWeight_of_le_one hs1]
    calc _ ≤ A_s * s ^ (-(1 : ℝ) / 2) * ‖g‖ := ouSemigroup_grad_bound_short hθ₀ hθ₀₁ hθ₁ hs hs1 g y
      _ ≤ A_s * s ^ (-(1 : ℝ) / 2) * (Q_bd * ‖f‖) := by gcongr
      _ = A_s * Q_bd * s ^ (-(1 : ℝ) / 2) * ‖f‖ := by ring
      _ ≤ max (A_s * Q_bd) (A_l * Q_bd) * s ^ (-(1 : ℝ) / 2) * ‖f‖ := by
            gcongr; exact le_max_left _ _
  · push Not at hs1
    rw [ouGradKernelWeight_of_one_lt hs1]
    calc _ ≤ A_l * Real.exp (-s / 2) * ‖g‖ :=
            ouSemigroup_grad_bound_long hθ₀ hθ₀₁ hθ₁ hC₂_pos hC₂ hs1
              (integral_ouProjQ_eq_zero hθ₁_pos hθ₁.le f) y
      _ ≤ A_l * Real.exp (-s / 2) * (Q_bd * ‖f‖) := by gcongr
      _ = A_l * Q_bd * Real.exp (-s / 2) * ‖f‖ := by ring
      _ ≤ max (A_s * Q_bd) (A_l * Q_bd) * Real.exp (-s / 2) * ‖f‖ := by
            gcongr; exact le_max_right _ _

/-- Equivalent `gradient` form of the gradient smoothing estimate for `S(s) (Q f)`. -/
theorem exists_ouSemigroup_gradient_bound {N : ℕ} {θ₀ θ₁ : ℝ} (hθ₀ : 0 < θ₀) (hθ₀₁ : θ₀ < θ₁)
    (hθ₁ : θ₁ < 1) :
    ∃ C > 0, ∀ (s : ℝ) (_ : 0 < s) (f : GaussianWeightedSpace N θ₁),
      ContDiff ℝ 1 (ouSemigroupFun s (ouProjQ (hθ₀.trans hθ₀₁) hθ₁.le f)) ∧
      ∀ y : EuclideanSpace ℝ (Fin N),
        Real.exp (θ₀ * ‖y‖ ^ 2 / 4) *
            ‖gradient (ouSemigroupFun s (ouProjQ (hθ₀.trans hθ₀₁) hθ₁.le f)) y‖ ≤
          C * ouGradKernelWeight s * ‖f‖ := by
  obtain ⟨C, hC_pos, hC⟩ := exists_ouSemigroup_grad_bound (N := N) hθ₀ hθ₀₁ hθ₁
  refine ⟨C, hC_pos, fun s hs f ↦ ⟨(hC s hs f).1, fun y ↦ ?_⟩⟩
  rw [gradient, LinearIsometryEquiv.norm_map]; exact (hC s hs f).2 y

end GradientSmoothing

/-! ### Part 2: Duhamel integrals from `-∞` and finite horizons `[T_bot, T_top]` -/

section Duhamel

/-- Pointwise infinite-horizon Duhamel integral from `-∞` to `τ`:
`ouDuhamelInfFun g τ y = ∫ σ in Set.Iic τ, ouSemigroupFun (τ - σ) (g σ) y`. -/
def ouDuhamelInfFun {N : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ σ in Set.Iic τ, ouSemigroupFun (τ - σ) (g σ) y

/-- Defining formula for `ouDuhamelInfFun`. -/
theorem ouDuhamelInfFun_def {N : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelInfFun g τ y = ∫ σ in Set.Iic τ, ouSemigroupFun (τ - σ) (g σ) y := by rfl

/-- Endpoint-free form of `ouDuhamelInfFun` over `Set.Iio τ`. -/
theorem ouDuhamelInfFun_eq_setIntegral_Iio {N : ℕ} (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelInfFun g τ y = ∫ σ in Set.Iio τ, ouSemigroupFun (τ - σ) (g σ) y :=
  integral_Iic_eq_integral_Iio

/-- Pointwise finite-horizon Duhamel integral from `τ₀` to `τ`:
`ouDuhamelFinFun τ₀ g τ y = ∫ σ in Set.Icc τ₀ τ, ouSemigroupFun (τ - σ) (g σ) y`. -/
def ouDuhamelFinFun {N : ℕ} (τ₀ : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ℝ :=
  ∫ σ in Set.Icc τ₀ τ, ouSemigroupFun (τ - σ) (g σ) y

/-- Defining formula for `ouDuhamelFinFun`. -/
theorem ouDuhamelFinFun_def {N : ℕ} (τ₀ : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (τ : ℝ)
    (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelFinFun τ₀ g τ y = ∫ σ in Set.Icc τ₀ τ, ouSemigroupFun (τ - σ) (g σ) y := by rfl

@[simp]
theorem ouDuhamelFinFun_self {N : ℕ} (τ : ℝ) (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ)
    (y : EuclideanSpace ℝ (Fin N)) : ouDuhamelFinFun τ g τ y = 0 := by
  rw [ouDuhamelFinFun_def, Set.Icc_self, MeasureTheory.integral_singleton, Measure.real_def,
    measure_singleton, ENNReal.toReal_zero, zero_smul]

/-- Representation of `ouDuhamelFinFun` as an interval integral when `τ₀ ≤ τ`. -/
theorem ouDuhamelFinFun_eq_intervalIntegral {N : ℕ} {τ₀ τ : ℝ} (h : τ₀ ≤ τ)
    (g : ℝ → EuclideanSpace ℝ (Fin N) → ℝ) (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelFinFun τ₀ g τ y = ∫ σ in τ₀..τ, ouSemigroupFun (τ - σ) (g σ) y := by
  rw [ouDuhamelFinFun_def, integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le h]

/-! #### Shared analytic helpers for Duhamel integrals on measurable subsets `S ⊆ Iic τ` -/

private theorem integrableOn_exp_neg_half_sub_Iic (τ : ℝ) :
    IntegrableOn (fun σ : ℝ ↦ Real.exp (-(τ - σ) / 2)) (Set.Iic τ) := by
  rw [show (fun σ : ℝ ↦ Real.exp (-(τ - σ) / 2)) =
    fun σ ↦ Real.exp (-τ / 2) * Real.exp ((1 / 2 : ℝ) * σ) from
    funext fun σ ↦ by rw [← Real.exp_add]; congr 1; ring]
  exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) τ).const_mul _

private theorem integral_exp_neg_half_sub_Iic (τ a : ℝ) :
    ∫ σ in Set.Iic a, Real.exp (-(τ - σ) / 2) = 2 * Real.exp (-(τ - a) / 2) := by
  rw [show (fun σ : ℝ ↦ Real.exp (-(τ - σ) / 2)) =
      fun σ ↦ Real.exp (-τ / 2) * Real.exp ((1 / 2 : ℝ) * σ) from
      funext fun σ ↦ by rw [← Real.exp_add]; congr 1; ring,
    integral_const_mul, integral_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) a,
    show Real.exp ((1 / 2 : ℝ) * a) / (1 / 2 : ℝ) = 2 * Real.exp (a / 2) by field_simp,
    mul_left_comm, ← Real.exp_add]
  congr 2; ring

private theorem setIntegral_exp_neg_half_le_two {S : Set ℝ} {τ : ℝ} (hSτ : S ⊆ Set.Iic τ) :
    (∫ σ in S, Real.exp (-(τ - σ) / 2)) ≤ 2 := by
  refine (setIntegral_mono_set (integrableOn_exp_neg_half_sub_Iic τ)
    (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
    (Eventually.of_forall fun _ hσ ↦ hSτ hσ)).trans_eq ?_
  rw [integral_exp_neg_half_sub_Iic τ τ, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]

private theorem setIntegral_comp_add_right {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (S : Set ℝ) (h : ℝ) (hS : MeasurableSet S) :
    (∫ σ in (fun x ↦ x + h) '' S, f σ) = ∫ σ in S, f (σ + h) := by
  have himg : MeasurableSet ((fun x ↦ x + h) '' S) :=
    (Homeomorph.addRight h).measurableEmbedding.measurableSet_image.mpr hS
  rw [← integral_indicator himg, ← integral_indicator hS,
    ← integral_add_right_eq_self (Set.indicator ((fun x ↦ x + h) '' S) f) h]
  congr 1 with σ
  have hiff : σ + h ∈ (fun x ↦ x + h) '' S ↔ σ ∈ S :=
    ⟨fun ⟨x, hx, hxeq⟩ ↦ by rwa [add_right_cancel hxeq] at hx, fun hσ ↦ ⟨σ, hσ, rfl⟩⟩
  by_cases hσ : σ ∈ S
  · rw [Set.indicator_of_mem (hiff.mpr hσ), Set.indicator_of_mem hσ]
  · rw [Set.indicator_of_notMem (mt hiff.mp hσ), Set.indicator_of_notMem hσ]

private theorem continuousOn_ouSemigroupL_of_continuousOn {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} {g : ℝ → GaussianWeightedSpace N θ₁}
    (hg : ContinuousOn g S) (τ : ℝ) :
    ContinuousOn (fun σ : ℝ ↦ if hσ : σ ≤ τ then
      ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ) (sub_nonneg.mpr hσ) (g σ) else 0) (S ∩ Set.Iic τ) := by
  have hθ₁_pos : 0 < θ₁ := hθ.trans hθθ₁
  intro σ₀ hσ₀
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousWithinAt_iff.mp
    (continuousOn_ouSemigroupL hθ hθθ₁ hθ₁ (g σ₀) (τ - σ₀) (sub_nonneg.mpr hσ₀.2))
    (ε / 2) (half_pos hε)
  set M : ℝ := θ₁ ^ (-(N : ℝ) / 2)
  have hM : 0 < M := by positivity
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp (hg σ₀ hσ₀.1)
    (ε / (2 * M)) (by positivity)
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun σ hσ hdist ↦ ?_⟩
  have hσ_le : σ ≤ τ := Set.mem_Iic.mp hσ.2
  have hσ₀_le : σ₀ ≤ τ := Set.mem_Iic.mp hσ₀.2
  rw [dist_eq_norm, dite_eq_left hσ_le, dite_eq_left hσ₀_le]
  have hsplit : ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ) (sub_nonneg.mpr hσ_le) (g σ) -
      ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ₀) (sub_nonneg.mpr hσ₀_le) (g σ₀) =
      ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ) (sub_nonneg.mpr hσ_le) (g σ - g σ₀) +
      (ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ) (sub_nonneg.mpr hσ_le) (g σ₀) -
        ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ₀) (sub_nonneg.mpr hσ₀_le) (g σ₀)) := by
    rw [map_sub]; abel
  rw [hsplit]
  have hterm1 :
      ‖ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ) (sub_nonneg.mpr hσ_le) (g σ - g σ₀)‖ < ε / 2 := by
    have hnorm := (ContinuousLinearMap.le_opNorm _ (g σ - g σ₀)).trans
      (mul_le_mul_of_nonneg_right
        (norm_ouSemigroupL_le hθ hθθ₁.le hθ₁ (τ - σ) (sub_nonneg.mpr hσ_le)) (norm_nonneg _))
    have hg_lt : ‖g σ - g σ₀‖ < ε / (2 * M) := by
      simpa [dist_eq_norm] using hδ₂ hσ.1 (hdist.trans_le (min_le_right _ _))
    calc _ ≤ M * ‖g σ - g σ₀‖ := hnorm
      _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hg_lt hM
      _ = ε / 2 := by field_simp
  have hterm2 : ‖ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ) (sub_nonneg.mpr hσ_le) (g σ₀) -
      ouSemigroupL hθ hθθ₁.le hθ₁ (τ - σ₀) (sub_nonneg.mpr hσ₀_le) (g σ₀)‖ < ε / 2 := by
    have hS := hδ₁ (sub_nonneg.mpr hσ_le) (by
      rw [Real.dist_eq, show (τ - σ) - (τ - σ₀) = -(σ - σ₀) by ring, abs_neg]
      simpa [Real.dist_eq] using hdist.trans_le (min_le_left _ _))
    rwa [dist_eq_norm, dite_eq_left (sub_nonneg.mpr hσ_le),
      dite_eq_left (sub_nonneg.mpr hσ₀_le)] at hS
  exact (norm_add_le _ _).trans_lt (by linarith)

private theorem continuousOn_ouSemigroupFun_prod {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} {g : ℝ → GaussianWeightedSpace N θ₁}
    (hg : ContinuousOn g S) (τ : ℝ) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ouSemigroupFun (τ - p.1) (g p.1) p.2)
      ((S ∩ Set.Iic τ) ×ˢ Set.univ) := by
  have heval_prod : Continuous (fun p : GaussianWeightedSpace N θ × EuclideanSpace ℝ (Fin N) ↦
      p.1 p.2) := by
    have h1 : (fun p : GaussianWeightedSpace N θ × EuclideanSpace ℝ (Fin N) ↦ p.1 p.2) =
        fun p ↦ Real.exp (-θ * ‖p.2‖ ^ 2 / 4) * (GaussianWeightedSpace.toBCFLIE p.1) p.2 :=
      funext fun p ↦ by rw [p.1.coe_apply p.2, GaussianWeightedSpace.toBCFLIE_apply]
    rw [h1]
    exact (by fun_prop : Continuous fun p : GaussianWeightedSpace N θ × EuclideanSpace ℝ (Fin N) ↦
        Real.exp (-θ * ‖p.2‖ ^ 2 / 4)).mul
      (continuous_eval.comp
        ((GaussianWeightedSpace.toBCFLIE (N := N) (θ := θ)).continuous.prodMap continuous_id))
  have hpair : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      ((if hσ : p.1 ≤ τ then
        ouSemigroupL hθ hθθ₁.le hθ₁ (τ - p.1) (sub_nonneg.mpr hσ) (g p.1) else 0), p.2))
      ((S ∩ Set.Iic τ) ×ˢ Set.univ) :=
    ((continuousOn_ouSemigroupL_of_continuousOn hθ hθθ₁ hθ₁ hg τ).comp continuous_fst.continuousOn
      (fun _ hp ↦ (Set.mem_prod.mp hp).1)).prodMk continuous_snd.continuousOn
  refine (heval_prod.comp_continuousOn hpair).congr fun p hp ↦ ?_
  change ouSemigroupFun (τ - p.1) (g p.1) p.2 =
    (if hσ : p.1 ≤ τ then
      ouSemigroupL hθ hθθ₁.le hθ₁ (τ - p.1) (sub_nonneg.mpr hσ) (g p.1) else 0) p.2
  rw [dite_eq_left (Set.mem_Iic.mp (Set.mem_prod.mp hp).1.2), ouSemigroupL_apply]

private theorem abs_ouSemigroupFun_le_gap {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 ≤ s)
    {f : GaussianWeightedSpace N θ₁} (hf : ∫ y, f y = 0) (y : EuclideanSpace ℝ (Fin N)) :
    |ouSemigroupFun s f y| ≤
      ouSpectralGapConst N hθ hθθ₁ hθ₁ * Real.exp (-s / 2) * ‖f‖ *
        Real.exp (-θ * ‖y‖ ^ 2 / 4) := by
  have h1 := (ouSemigroupL hθ hθθ₁ hθ₁ s hs f).abs_apply_le y
  rw [ouSemigroupL_apply] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right
    (norm_ouSemigroupL_le_of_integral_eq_zero hθ hθθ₁ hθ₁ s hs hf) (Real.exp_pos _).le)

private theorem exp_mul_abs_ouSemigroupFun_le_gap {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ ≤ θ₁) (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 ≤ s)
    {f : GaussianWeightedSpace N θ₁} (hf : ∫ y, f y = 0) (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouSemigroupFun s f y| ≤
      ouSpectralGapConst N hθ hθθ₁ hθ₁ * (Real.exp (-s / 2) * ‖f‖) := by
  have h1 := (ouSemigroupL hθ hθθ₁ hθ₁ s hs f).exp_mul_abs_apply_le y
  rw [ouSemigroupL_apply] at h1
  exact (h1.trans (norm_ouSemigroupL_le_of_integral_eq_zero hθ hθθ₁ hθ₁ s hs hf)).trans_eq (by ring)

private theorem integrableOn_ouSemigroupFun_of_bdd {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} (hS : MeasurableSet S) {τ : ℝ}
    (hSτ : S ⊆ Set.Iic τ) {g : ℝ → GaussianWeightedSpace N θ₁} (hg_cont : ContinuousOn g S)
    (hg_zero : ∀ σ ∈ S, ∫ y, g σ y = 0) {G : ℝ} (hG : ∀ σ ∈ S, ‖g σ‖ ≤ G)
    (y : EuclideanSpace ℝ (Fin N)) :
    IntegrableOn (fun σ : ℝ ↦ ouSemigroupFun (τ - σ) (g σ) y) S := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  have hc : ContinuousOn (fun σ : ℝ ↦ ouSemigroupFun (τ - σ) (g σ) y) S := by
    have hprod := continuousOn_ouSemigroupFun_prod hθ hθθ₁ hθ₁ hg_cont τ
    rw [Set.inter_eq_left.mpr hSτ] at hprod
    exact hprod.comp (continuous_id.prodMk (continuous_const (y := y))).continuousOn
      (fun _ hσ ↦ ⟨hσ, trivial⟩)
  refine (((integrableOn_exp_neg_half_sub_Iic τ).mono_set hSτ).const_mul
    (C * G * Real.exp (-θ * ‖y‖ ^ 2 / 4))).mono' (hc.aestronglyMeasurable hS)
    ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun σ hσ ↦ ?_))
  rw [Real.norm_eq_abs]
  calc |ouSemigroupFun (τ - σ) (g σ) y|
      ≤ C * Real.exp (-(τ - σ) / 2) * ‖g σ‖ * Real.exp (-θ * ‖y‖ ^ 2 / 4) :=
        abs_ouSemigroupFun_le_gap hθ hθθ₁.le hθ₁ (sub_nonneg.mpr (hSτ hσ)) (hg_zero σ hσ) y
    _ ≤ C * Real.exp (-(τ - σ) / 2) * G * Real.exp (-θ * ‖y‖ ^ 2 / 4) := by gcongr; exact hG σ hσ
    _ = (C * G * Real.exp (-θ * ‖y‖ ^ 2 / 4)) * Real.exp (-(τ - σ) / 2) := by ring

private theorem integrableOn_exp_norm_of_bdd {N : ℕ} {θ₁ : ℝ} {S : Set ℝ} (hS : MeasurableSet S)
    {τ : ℝ} (hSτ : S ⊆ Set.Iic τ) {g : ℝ → GaussianWeightedSpace N θ₁}
    (hg_cont : ContinuousOn g S) {G : ℝ} (hG : ∀ σ ∈ S, ‖g σ‖ ≤ G) :
    IntegrableOn (fun σ : ℝ ↦ Real.exp (-(τ - σ) / 2) * ‖g σ‖) S :=
  (((integrableOn_exp_neg_half_sub_Iic τ).mono_set hSτ).const_mul G).mono'
    ((((continuous_const.sub continuous_id).neg.div_const 2).rexp.continuousOn.mul
      hg_cont.norm).aestronglyMeasurable hS)
    ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun σ hσ ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hG σ hσ) (Real.exp_pos _).le))

private theorem continuous_setIntegral_ouSemigroupFun {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} (hS : MeasurableSet S) {τ : ℝ}
    (hSτ : S ⊆ Set.Iic τ) {g : ℝ → GaussianWeightedSpace N θ₁} (hg_cont : ContinuousOn g S)
    (hg_zero : ∀ σ ∈ S, ∫ y, g σ y = 0) {G : ℝ} (hG : ∀ σ ∈ S, ‖g σ‖ ≤ G) :
    Continuous (fun y : EuclideanSpace ℝ (Fin N) ↦
      ∫ σ in S, ouSemigroupFun (τ - σ) (g σ) y) := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  refine continuous_of_dominated
    (F := fun y σ ↦ ouSemigroupFun (τ - σ) (g σ) y)
    (bound := fun σ ↦ (C * G) * Real.exp (-(τ - σ) / 2))
    (fun y ↦ (integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ hS hSτ hg_cont hg_zero hG
      y).aestronglyMeasurable)
    (fun y ↦ (ae_restrict_iff' hS).mpr (Eventually.of_forall fun σ hσ ↦ ?_))
    (((integrableOn_exp_neg_half_sub_Iic τ).mono_set hSτ).const_mul (C * G))
    ((ae_restrict_iff' hS).mpr (Eventually.of_forall fun σ hσ ↦
      continuous_ouSemigroupFun (hθ.trans hθθ₁) (sub_nonneg.mpr (hSτ hσ)) (g σ)))
  rw [Real.norm_eq_abs]
  have hexp1 : Real.exp (-θ * ‖y‖ ^ 2 / 4) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [show 0 ≤ ‖y‖ ^ 2 / 4 by positivity])
  have hG0 : 0 ≤ G := (norm_nonneg (g σ)).trans (hG σ hσ)
  calc |ouSemigroupFun (τ - σ) (g σ) y|
      ≤ C * Real.exp (-(τ - σ) / 2) * ‖g σ‖ * Real.exp (-θ * ‖y‖ ^ 2 / 4) :=
        abs_ouSemigroupFun_le_gap hθ hθθ₁.le hθ₁ (sub_nonneg.mpr (hSτ hσ)) (hg_zero σ hσ) y
    _ ≤ C * Real.exp (-(τ - σ) / 2) * G * 1 := by
        have h2 : ‖g σ‖ ≤ G := hG σ hσ; gcongr
    _ = (C * G) * Real.exp (-(τ - σ) / 2) := by ring

private theorem weighted_setIntegral_ouSemigroupFun_le {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} (hS : MeasurableSet S) {τ : ℝ}
    (hSτ : S ⊆ Set.Iic τ) {g : ℝ → GaussianWeightedSpace N θ₁} (hg_cont : ContinuousOn g S)
    (hg_zero : ∀ σ ∈ S, ∫ y, g σ y = 0) {G : ℝ} (hG : ∀ σ ∈ S, ‖g σ‖ ≤ G)
    (y : EuclideanSpace ℝ (Fin N)) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) * |∫ σ in S, ouSemigroupFun (τ - σ) (g σ) y| ≤
      ouSpectralGapConst N hθ hθθ₁.le hθ₁ *
        ∫ σ in S, Real.exp (-(τ - σ) / 2) * ‖g σ‖ := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hint_y := integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ hS hSτ hg_cont hg_zero hG y
  have hint_g := integrableOn_exp_norm_of_bdd hS hSτ hg_cont hG
  calc _ ≤ ∫ σ in S, Real.exp (θ * ‖y‖ ^ 2 / 4) * |ouSemigroupFun (τ - σ) (g σ) y| := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
    _ ≤ ∫ σ in S, C * (Real.exp (-(τ - σ) / 2) * ‖g σ‖) :=
        setIntegral_mono_on (hint_y.abs.const_mul _) (hint_g.const_mul C) hS fun σ hσ ↦
          exp_mul_abs_ouSemigroupFun_le_gap hθ hθθ₁.le hθ₁ (sub_nonneg.mpr (hSτ hσ))
            (hg_zero σ hσ) y
    _ = C * ∫ σ in S, Real.exp (-(τ - σ) / 2) * ‖g σ‖ := integral_const_mul C _

private theorem integrable_prod_ouSemigroupFun_of_bdd {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} (hS : MeasurableSet S) {τ : ℝ}
    (hSτ : S ⊆ Set.Iic τ) {g : ℝ → GaussianWeightedSpace N θ₁} (hg_cont : ContinuousOn g S)
    (hg_zero : ∀ σ ∈ S, ∫ y, g σ y = 0) {G : ℝ} (hG : ∀ σ ∈ S, ‖g σ‖ ≤ G) :
    Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ouSemigroupFun (τ - p.1) (g p.1) p.2)
      ((volume.restrict S).prod volume) := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  have hprod := continuousOn_ouSemigroupFun_prod hθ hθθ₁ hθ₁ hg_cont τ
  rw [Set.inter_eq_left.mpr hSτ] at hprod
  have hprod_meas : (volume.restrict S).prod (volume : Measure (EuclideanSpace ℝ (Fin N))) =
      (volume.prod (volume : Measure (EuclideanSpace ℝ (Fin N)))).restrict (S ×ˢ Set.univ) := by
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦ ouSemigroupFun (τ - p.1) (g p.1) p.2)
      ((volume.restrict S).prod volume) := by
    rw [hprod_meas]; exact hprod.aestronglyMeasurable (hS.prod MeasurableSet.univ)
  have hdom : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      (C * G * Real.exp (-(τ - p.1) / 2)) * Real.exp (-θ * ‖p.2‖ ^ 2 / 4))
      ((volume.restrict S).prod volume) :=
    (((integrableOn_exp_neg_half_sub_Iic τ).mono_set hSτ).const_mul (C * G)).mul_prod
      (integrable_exp_neg_div_four_duhamel hθ)
  refine hdom.mono' hmeas ?_
  have hmem : ∀ᵐ p ∂((volume.restrict S).prod
      (volume : Measure (EuclideanSpace ℝ (Fin N)))), p.1 ∈ S := by
    rw [hprod_meas, ae_restrict_iff' (hS.prod MeasurableSet.univ)]
    exact Eventually.of_forall fun p hp ↦ (Set.mem_prod.mp hp).1
  refine hmem.mono fun p hp ↦ ?_
  rw [Real.norm_eq_abs]
  have h1 := abs_ouSemigroupFun_le_gap hθ hθθ₁.le hθ₁ (sub_nonneg.mpr (hSτ hp)) (hg_zero p.1 hp) p.2
  have h2 : ‖g p.1‖ ≤ G := hG p.1 hp
  calc |ouSemigroupFun (τ - p.1) (g p.1) p.2|
      ≤ C * Real.exp (-(τ - p.1) / 2) * ‖g p.1‖ * Real.exp (-θ * ‖p.2‖ ^ 2 / 4) := h1
    _ ≤ C * Real.exp (-(τ - p.1) / 2) * G * Real.exp (-θ * ‖p.2‖ ^ 2 / 4) := by gcongr
    _ = (C * G * Real.exp (-(τ - p.1) / 2)) * Real.exp (-θ * ‖p.2‖ ^ 2 / 4) := by ring

private theorem ouSemigroupFun_setIntegral_swap {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} (hS : MeasurableSet S) {τ₀ τ : ℝ}
    (hSτ₀ : S ⊆ Set.Iic τ₀) (hlt : τ₀ < τ) {g : ℝ → GaussianWeightedSpace N θ₁}
    (hg_cont : ContinuousOn g S) (hg_zero : ∀ σ ∈ S, ∫ y, g σ y = 0)
    {G : ℝ} (hG : ∀ σ ∈ S, ‖g σ‖ ≤ G) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun (τ - τ₀) (fun x ↦ ∫ σ in S, ouSemigroupFun (τ₀ - σ) (g σ) x) y =
      ∫ σ in S, ouSemigroupFun (τ - σ) (g σ) y := by
  have hs_pos : 0 < τ - τ₀ := sub_pos.mpr hlt
  set w : ℝ := Real.exp (-(τ - τ₀) / 2)
  have hw := abs_exp_neg_half_lt_one_duhamel hs_pos
  have hb : 0 < 1 - w ^ 2 := one_sub_sq_pos_duhamel hw
  have hbase := integrable_prod_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ hS hSτ₀ hg_cont hg_zero hG
  have hprod_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin N) ↦
      mehlerKernel N w y p.2 * ouSemigroupFun (τ₀ - p.1) (g p.1) p.2)
      ((volume.restrict S).prod volume) := by
    refine (hbase.norm.const_mul ((4 * Real.pi * (1 - w ^ 2)) ^ (-(N : ℝ) / 2))).mono'
      (((continuous_mehlerKernel_right w y).comp continuous_snd).aestronglyMeasurable.mul
        hbase.aestronglyMeasurable) (Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, Real.norm_of_nonneg (mehlerKernel_pos hw y p.2).le]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mehlerKernel_eq_heatKernel]
    have hk := TauCeti.heatKernel_le hb (y - w • p.2)
    rwa [finrank_euclideanSpace_fin] at hk
  rw [ouSemigroupFun_of_pos hs_pos]
  have hinner : (fun x : EuclideanSpace ℝ (Fin N) ↦
      mehlerKernel N w y x * ∫ σ in S, ouSemigroupFun (τ₀ - σ) (g σ) x) =
      fun x ↦ ∫ σ in S, mehlerKernel N w y x * ouSemigroupFun (τ₀ - σ) (g σ) x :=
    funext fun x ↦ by rw [integral_const_mul]
  rw [hinner, ← integral_integral_swap hprod_int]
  refine setIntegral_congr_fun hS fun σ hσ ↦ ?_
  rw [← ouSemigroupFun_of_pos hs_pos]
  have hadd := ouSemigroupFun_add hs_pos.le (sub_nonneg.mpr (hSτ₀ hσ))
    ((g σ).integrable (hθ.trans hθθ₁)) y
  rw [show (τ - τ₀) + (τ₀ - σ) = τ - σ by ring] at hadd
  exact hadd.symm

private theorem ouSemigroupFun_sub_eq {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {s : ℝ} (hs : 0 ≤ s)
    (f₁ f₂ : GaussianWeightedSpace N θ₁) (y : EuclideanSpace ℝ (Fin N)) :
    ouSemigroupFun s f₁ y - ouSemigroupFun s f₂ y = ouSemigroupFun s (f₁ - f₂) y := by
  have hL := map_sub (ouSemigroupL hθ hθθ₁.le hθ₁ s hs) f₁ f₂
  simpa only [GaussianWeightedSpace.sub_apply, ouSemigroupL_apply] using
    (DFunLike.congr_fun hL y).symm

private theorem integral_sub_eq_zero {N : ℕ} {θ₁ : ℝ} (hθ₁ : 0 < θ₁)
    {f₁ f₂ : GaussianWeightedSpace N θ₁} (h₁ : ∫ y, f₁ y = 0) (h₂ : ∫ y, f₂ y = 0) :
    ∫ y, (f₁ - f₂) y = 0 := by
  have hsub : (fun y ↦ (f₁ - f₂) y) = fun y ↦ f₁ y - f₂ y :=
    funext fun y ↦ GaussianWeightedSpace.sub_apply _ _ y
  rw [hsub, integral_sub (f₁.integrable hθ₁) (f₂.integrable hθ₁), h₁, h₂, sub_self]

private theorem weighted_diff_integral_le {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} (hS : MeasurableSet S) {τ h : ℝ}
    (hSτ : S ⊆ Set.Iic τ) {g : ℝ → GaussianWeightedSpace N θ₁} (y : EuclideanSpace ℝ (Fin N))
    (hg_sh : IntegrableOn (fun σ ↦ ouSemigroupFun (τ - σ) (g (σ + h)) y) S)
    (hg_base : IntegrableOn (fun σ ↦ ouSemigroupFun (τ - σ) (g σ) y) S)
    (hmean : ∀ σ ∈ S, ∫ z, (g (σ + h) - g σ) z = 0) {δ : ℝ} (hδ : ∀ σ ∈ S, ‖g (σ + h) - g σ‖ ≤ δ) :
    Real.exp (θ * ‖y‖ ^ 2 / 4) *
        |∫ σ in S, ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y| ≤
      ouSpectralGapConst N hθ hθθ₁.le hθ₁ * δ * ∫ σ in S, Real.exp (-(τ - σ) / 2) := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  have hint_diff : IntegrableOn (fun σ ↦ ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y) S :=
    (hg_sh.sub hg_base).congr_fun
      (fun σ hσ ↦ ouSemigroupFun_sub_eq hθ hθθ₁ hθ₁ (sub_nonneg.mpr (hSτ hσ)) _ _ y) hS
  calc _ ≤ ∫ σ in S, Real.exp (θ * ‖y‖ ^ 2 / 4) *
          |ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y| := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
    _ ≤ ∫ σ in S, (C * δ) * Real.exp (-(τ - σ) / 2) :=
        setIntegral_mono_on (hint_diff.abs.const_mul _)
          (((integrableOn_exp_neg_half_sub_Iic τ).mono_set hSτ).const_mul _) hS fun σ hσ ↦ by
          have h1 := exp_mul_abs_ouSemigroupFun_le_gap hθ hθθ₁.le hθ₁ (sub_nonneg.mpr (hSτ hσ))
            (hmean σ hσ) y
          have h2 : ‖g (σ + h) - g σ‖ ≤ δ := hδ σ hσ
          calc _ ≤ C * (Real.exp (-(τ - σ) / 2) * ‖g (σ + h) - g σ‖) := h1
            _ ≤ C * (Real.exp (-(τ - σ) / 2) * δ) := by gcongr
            _ = (C * δ) * Real.exp (-(τ - σ) / 2) := by ring
    _ = C * δ * ∫ σ in S, Real.exp (-(τ - σ) / 2) := integral_const_mul _ _

private theorem setIntegral_ouSemigroupFun_mean_zero {N : ℕ} {θ θ₁ : ℝ}
    (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {S : Set ℝ} (hS : MeasurableSet S) {τ : ℝ}
    (hSτ : S ⊆ Set.Iic τ) {g : ℝ → GaussianWeightedSpace N θ₁} (hg_cont : ContinuousOn g S)
    (hg_zero : ∀ σ ∈ S, ∫ y, g σ y = 0) {G : ℝ} (hG : ∀ σ ∈ S, ‖g σ‖ ≤ G) :
    ∫ y, ∫ σ in S, ouSemigroupFun (τ - σ) (g σ) y = 0 := by
  rw [← integral_integral_swap (integrable_prod_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ hS hSτ
    hg_cont hg_zero hG)]
  refine setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ ?_
  rw [integral_ouSemigroupFun (sub_nonneg.mpr (hSτ hσ)) ((g σ).integrable (hθ.trans hθθ₁)),
    hg_zero σ hσ]

private theorem continuous_subtype_of_le_step {E : Type*} [SeminormedAddCommGroup E] {S : Set ℝ}
    (f : (τ : ℝ) → τ ∈ S → E)
    (hstep : ∀ τ₀ ∈ S, ∀ ε > 0, ∃ η > 0, ∀ (a b : ℝ) (ha : a ∈ S) (hb : b ∈ S),
      a ≤ b → b - a < η → |a - τ₀| < η → |b - τ₀| < η → ‖f b hb - f a ha‖ < ε) :
    Continuous (fun τ : S ↦ f τ.1 τ.2) := by
  rw [Metric.continuous_iff]
  intro ⟨τ₀, hτ₀⟩ ε hε
  obtain ⟨η, hη, hstep⟩ := hstep τ₀ hτ₀ ε hε
  refine ⟨η, hη, fun ⟨τ, hτ⟩ hdist ↦ ?_⟩
  change dist (f τ hτ) (f τ₀ hτ₀) < ε
  have hdist_r : |τ - τ₀| < η := by simpa [Subtype.dist_eq, Real.dist_eq] using hdist
  have hzero : |τ₀ - τ₀| < η := by simpa using hη
  rcases le_total τ₀ τ with hle | hle
  · rw [dist_eq_norm]
    exact hstep τ₀ τ hτ₀ hτ hle (by rwa [abs_of_nonneg (sub_nonneg.mpr hle)] at hdist_r)
      hzero hdist_r
  · rw [dist_comm, dist_eq_norm]
    exact hstep τ τ₀ hτ hτ₀ hle (by linarith [(abs_lt.mp hdist_r).1]) hdist_r hzero

/-! #### Infinite-horizon Duhamel integral on `(-∞, T_top]` -/

/-- Bundled infinite-horizon Duhamel integral in `GaussianWeightedSpace N θ` on `(-∞, T_top]`,
for `0 < θ < θ₁ < 1` and a bounded continuous mean-zero source `g : ℝ → X_{θ₁}`. -/
def ouDuhamelInfX {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1) {T_top : ℝ}
    (g : ℝ → GaussianWeightedSpace N θ₁) (hg_cont : ContinuousOn g (Set.Iic T_top))
    (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0) (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G)
    (τ : ℝ) (hτ : τ ≤ T_top) : GaussianWeightedSpace N θ :=
  GaussianWeightedSpace.mkOfBound (θ := θ) (ouDuhamelInfFun (fun σ ↦ g σ) τ)
    (continuous_setIntegral_ouSemigroupFun hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl
      (hg_cont.mono (Set.Iic_subset_Iic.mpr hτ)) (fun σ hσ ↦ hg_zero σ (le_trans hσ hτ))
      (fun σ hσ ↦ hg_bdd.choose_spec σ (le_trans hσ hτ)))
    (weighted_setIntegral_ouSemigroupFun_le hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl
      (hg_cont.mono (Set.Iic_subset_Iic.mpr hτ)) (fun σ hσ ↦ hg_zero σ (le_trans hσ hτ))
      (fun σ hσ ↦ hg_bdd.choose_spec σ (le_trans hσ hτ)))

@[simp]
theorem ouDuhamelInfX_apply {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁) (hg_cont : ContinuousOn g (Set.Iic T_top))
    (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0) (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G)
    (τ : ℝ) (hτ : τ ≤ T_top) (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ hτ y =
      ouDuhamelInfFun (fun σ ↦ g σ) τ y :=
  GaussianWeightedSpace.mkOfBound_apply _ _ _ y

/-- Integrability of `σ ↦ exp(-(τ - σ) / 2) * ‖g σ‖` on `Set.Iic τ` for a bounded continuous
source `g` on `Set.Iic T_top` (`τ ≤ T_top`). -/
theorem integrableOn_exp_neg_half_mul_norm_Iic {N : ℕ} {θ₁ : ℝ} {T_top : ℝ}
    {g : ℝ → GaussianWeightedSpace N θ₁} (hg_cont : ContinuousOn g (Set.Iic T_top))
    (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G) {τ : ℝ} (hτ : τ ≤ T_top) :
    IntegrableOn (fun σ : ℝ ↦ Real.exp (-(τ - σ) / 2) * ‖g σ‖) (Set.Iic τ) :=
  integrableOn_exp_norm_of_bdd measurableSet_Iic subset_rfl
    (hg_cont.mono (Set.Iic_subset_Iic.mpr hτ)) (fun σ hσ ↦ hg_bdd.choose_spec σ (le_trans hσ hτ))

/-- `X_θ`-norm estimate for the infinite-horizon Duhamel integral:
`‖ouDuhamelInfX ... τ hτ‖ ≤ ouSpectralGapConst ... * ∫ σ in Iic τ, exp(-(τ - σ) / 2) * ‖g σ‖`. -/
theorem norm_ouDuhamelInfX_le {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁) (hg_cont : ContinuousOn g (Set.Iic T_top))
    (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0) (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G)
    (τ : ℝ) (hτ : τ ≤ T_top) :
    ‖ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ hτ‖ ≤
      ouSpectralGapConst N hθ hθθ₁.le hθ₁ *
        ∫ σ in Set.Iic τ, Real.exp (-(τ - σ) / 2) * ‖g σ‖ :=
  GaussianWeightedSpace.norm_mkOfBound_le _ _
    (mul_nonneg (ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁).le
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
    (weighted_setIntegral_ouSemigroupFun_le hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl
      (hg_cont.mono (Set.Iic_subset_Iic.mpr hτ)) (fun σ hσ ↦ hg_zero σ (le_trans hσ hτ))
      (fun σ hσ ↦ hg_bdd.choose_spec σ (le_trans hσ hτ)))

/-- The infinite-horizon Duhamel integral has zero spatial mean for every `τ ≤ T_top`. -/
theorem integral_ouDuhamelInfX_eq_zero {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁)
    (hθ₁ : θ₁ < 1) {T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Iic T_top)) (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0)
    (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G) (τ : ℝ) (hτ : τ ≤ T_top) :
    ∫ y, ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ hτ y = 0 := by
  rw [show (fun y ↦ ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ hτ y) =
    fun y ↦ ∫ σ in Set.Iic τ, ouSemigroupFun (τ - σ) (g σ) y from
    funext fun y ↦ by rw [ouDuhamelInfX_apply, ouDuhamelInfFun_def]]
  exact setIntegral_ouSemigroupFun_mean_zero hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl
    (hg_cont.mono (Set.Iic_subset_Iic.mpr hτ)) (fun σ hσ ↦ hg_zero σ (le_trans hσ hτ))
    (fun σ hσ ↦ hg_bdd.choose_spec σ (le_trans hσ hτ))

private theorem ouDuhamelInfX_sub_norm_le {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁)
    (hθ₁ : θ₁ < 1) {T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Iic T_top)) (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0)
    (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G) {τ h Λ : ℝ} (hh : 0 ≤ h) (hτh : τ + h ≤ T_top)
    (hΛ : 0 < Λ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ σ ∈ Set.Icc (τ - Λ) τ, ‖g (σ + h) - g σ‖ ≤ δ) :
    ‖ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd (τ + h) hτh -
      ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ (by linarith)‖ ≤
      2 * ouSpectralGapConst N hθ hθθ₁.le hθ₁ * δ +
        4 * ouSpectralGapConst N hθ hθθ₁.le hθ₁ * hg_bdd.choose * Real.exp (-Λ / 2) := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  set G := hg_bdd.choose
  have hG : ∀ σ ≤ T_top, ‖g σ‖ ≤ G := hg_bdd.choose_spec
  have hG0 : 0 ≤ G := (norm_nonneg (g T_top)).trans (hG T_top le_rfl)
  have hτ : τ ≤ T_top := by linarith
  rw [GaussianWeightedSpace.norm_le_iff (by positivity)]
  intro y
  have himg : (fun x ↦ x + h) '' Set.Iic τ = Set.Iic (τ + h) := by
    ext x; simp only [Set.mem_image, Set.mem_Iic]
    exact ⟨fun ⟨a, ha, hxeq⟩ ↦ by linarith, fun hx ↦ ⟨x - h, by linarith, by ring⟩⟩
  rw [GaussianWeightedSpace.sub_apply, ouDuhamelInfX_apply, ouDuhamelInfX_apply,
    ouDuhamelInfFun_def, ouDuhamelInfFun_def, ← himg,
    setIntegral_comp_add_right (fun σ ↦ ouSemigroupFun (τ + h - σ) (g σ) y) (Set.Iic τ) h
      measurableSet_Iic]
  simp_rw [show ∀ σ, τ + h - (σ + h) = τ - σ from fun σ ↦ by ring]
  have hint1 : IntegrableOn (fun σ ↦ ouSemigroupFun (τ - σ) (g (σ + h)) y) (Set.Iic τ) :=
    integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl
      (hg_cont.comp (continuous_id.add continuous_const).continuousOn
        fun σ (hσ : σ ≤ τ) ↦ show σ + h ≤ T_top by linarith)
      (fun σ hσ ↦ hg_zero (σ + h) (by linarith [Set.mem_Iic.mp hσ]))
      (fun σ hσ ↦ hG (σ + h) (by linarith [Set.mem_Iic.mp hσ])) y
  have hint2 : IntegrableOn (fun σ ↦ ouSemigroupFun (τ - σ) (g σ) y) (Set.Iic τ) :=
    integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl
      (hg_cont.mono (Set.Iic_subset_Iic.mpr hτ)) (fun σ hσ ↦ hg_zero σ (le_trans hσ hτ))
      (fun σ hσ ↦ hG σ (le_trans hσ hτ)) y
  have hdiff_pt : EqOn (fun σ ↦ ouSemigroupFun (τ - σ) (g (σ + h)) y -
      ouSemigroupFun (τ - σ) (g σ) y)
      (fun σ ↦ ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y) (Set.Iic τ) :=
    fun σ hσ ↦ ouSemigroupFun_sub_eq hθ hθθ₁ hθ₁ (sub_nonneg.mpr hσ) _ _ y
  rw [← integral_sub hint1 hint2, setIntegral_congr_fun measurableSet_Iic hdiff_pt]
  have hint_diff : IntegrableOn (fun σ ↦ ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y) (Set.Iic τ) :=
    (hint1.sub hint2).congr_fun hdiff_pt measurableSet_Iic
  have hdisj : Disjoint (Set.Iic (τ - Λ)) (Set.Ioc (τ - Λ) τ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioc.mp h2).1
  rw [show Set.Iic τ = Set.Iic (τ - Λ) ∪ Set.Ioc (τ - Λ) τ from
    (Set.Iic_union_Ioc_eq_Iic (by linarith)).symm, setIntegral_union hdisj measurableSet_Ioc
    (hint_diff.mono_set (Set.Iic_subset_Iic.mpr (by linarith)))
    (hint_diff.mono_set (fun _ hσ ↦ hσ.2))]
  have hmean : ∀ σ ≤ τ, ∫ z, (g (σ + h) - g σ) z = 0 := fun σ hσ ↦
    integral_sub_eq_zero (hθ.trans hθθ₁) (hg_zero (σ + h) (by linarith)) (hg_zero σ (by linarith))
  have hsub_ioc : Set.Ioc (τ - Λ) τ ⊆ Set.Iic τ := fun _ hσ ↦ hσ.2
  have hnear : Real.exp (θ * ‖y‖ ^ 2 / 4) *
      |∫ σ in Set.Ioc (τ - Λ) τ, ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y| ≤ 2 * C * δ :=
    (weighted_diff_integral_le hθ hθθ₁ hθ₁ measurableSet_Ioc hsub_ioc y
      (hint1.mono_set hsub_ioc) (hint2.mono_set hsub_ioc)
      (fun σ hσ ↦ hmean σ hσ.2) (fun σ hσ ↦ hδ σ ⟨hσ.1.le, hσ.2⟩)).trans
      ((mul_le_mul_of_nonneg_left (setIntegral_exp_neg_half_le_two hsub_ioc)
        (by positivity)).trans_eq (by ring))
  have htail : Real.exp (θ * ‖y‖ ^ 2 / 4) *
      |∫ σ in Set.Iic (τ - Λ), ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y| ≤
        4 * C * G * Real.exp (-Λ / 2) := by
    have hsub_iic : Set.Iic (τ - Λ) ⊆ Set.Iic τ := Set.Iic_subset_Iic.mpr (by linarith)
    have hbd := weighted_diff_integral_le hθ hθθ₁ hθ₁ measurableSet_Iic hsub_iic y
      (hint1.mono_set hsub_iic) (hint2.mono_set hsub_iic) (fun σ hσ ↦ hmean σ (hsub_iic hσ))
      (δ := 2 * G) (fun σ hσ ↦ (norm_sub_le _ _).trans (by
        have hσ_le : σ ≤ τ := hsub_iic hσ
        linarith [hG (σ + h) (by linarith), hG σ (by linarith)]))
    rw [integral_exp_neg_half_sub_Iic τ (τ - Λ), show -(τ - (τ - Λ)) / 2 = -Λ / 2 by ring] at hbd
    linarith
  have htri := mul_le_mul_of_nonneg_left (abs_add_le
    (∫ σ in Set.Iic (τ - Λ), ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y)
    (∫ σ in Set.Ioc (τ - Λ) τ, ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y))
    (Real.exp_pos (θ * ‖y‖ ^ 2 / 4)).le
  linarith

/-- Continuity of `τ ↦ ouDuhamelInfX ... τ hτ` on `Set.Iic T_top`. -/
theorem continuous_ouDuhamelInfX {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁) (hg_cont : ContinuousOn g (Set.Iic T_top))
    (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0) (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G) :
    Continuous (fun τ : Set.Iic T_top ↦
      ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ.1 τ.2) := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  set G := hg_bdd.choose
  have hG : ∀ σ ≤ T_top, ‖g σ‖ ≤ G := hg_bdd.choose_spec
  have hG0 : 0 ≤ G := (norm_nonneg (g T_top)).trans (hG T_top le_rfl)
  refine continuous_subtype_of_le_step (S := Set.Iic T_top)
    (fun τ hτ ↦ ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ (Set.mem_Iic.mp hτ))
    fun τ₀ hτ₀ ε hε ↦ ?_
  obtain ⟨Λ, hΛ_pos, hΛ⟩ : ∃ Λ > 0, 4 * C * G * Real.exp (-Λ / 2) < ε / 2 := by
    have htend : Tendsto (fun r : ℝ ↦ 4 * C * G * Real.exp (-(1 / 2 : ℝ) * r)) atTop (𝓝 0) := by
      have hlin := Tendsto.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0) tendsto_id
      simpa using (Real.tendsto_exp_atBot.comp hlin).const_mul (4 * C * G)
    obtain ⟨Λ₀, hΛ₀⟩ := (htend.eventually (gt_mem_nhds (half_pos hε))).exists_forall_of_atTop
    refine ⟨max Λ₀ 1, by positivity, ?_⟩
    simpa only [show -max Λ₀ 1 / 2 = -(1 / 2 : ℝ) * max Λ₀ 1 by ring] using
      hΛ₀ (max Λ₀ 1) (le_max_left _ _)
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous
    (hg_cont.mono (fun _ hσ ↦ hσ.2 : Set.Icc (τ₀ - Λ - 1) T_top ⊆ Set.Iic T_top))
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * C)) (by positivity)
  refine ⟨min η 1, lt_min hη_pos one_pos, fun a b ha hb hab hba ha_near _ ↦ ?_⟩
  set h : ℝ := b - a
  have hh : 0 ≤ h := sub_nonneg.mpr hab
  have hab_eq : a + h = b := by simp only [h]; ring
  have hah : a + h ≤ T_top := by linarith [Set.mem_Iic.mp hb]
  have ha_low : τ₀ - 1 < a := by linarith [(abs_lt.mp (ha_near.trans_le (min_le_right _ _))).1]
  have hclose : ∀ σ ∈ Set.Icc (a - Λ) a, ‖g (σ + h) - g σ‖ ≤ ε / (4 * C) := fun σ hσ ↦ by
    have h1 : σ + h ∈ Set.Icc (τ₀ - Λ - 1) T_top := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have h2 : σ ∈ Set.Icc (τ₀ - Λ - 1) T_top := ⟨by linarith [hσ.1], by linarith [hσ.2]⟩
    have hd : dist (σ + h) σ < η := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hh]
      exact hba.trans_le (min_le_left _ _)
    have hlt : ‖g (σ + h) - g σ‖ < ε / (4 * C) := by
      simpa [dist_eq_norm] using hη (σ + h) h1 σ h2 hd
    exact hlt.le
  have hbd := ouDuhamelInfX_sub_norm_le hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd hh hah hΛ_pos
    (by positivity : 0 ≤ ε / (4 * C)) hclose
  have heq : ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd b (Set.mem_Iic.mp hb) =
      ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd (a + h) hah := by
    ext y; rw [ouDuhamelInfX_apply, ouDuhamelInfX_apply, hab_eq]
  rw [heq]
  calc _ ≤ 2 * C * (ε / (4 * C)) + 4 * C * G * Real.exp (-Λ / 2) := hbd
    _ = ε / 2 + 4 * C * G * Real.exp (-Λ / 2) := by field_simp; ring
    _ < ε := by linarith

/-- `ContinuousOn` form of `continuous_ouDuhamelInfX` on `Set.Iic T_top`. -/
theorem continuousOn_ouDuhamelInfX {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁) (hg_cont : ContinuousOn g (Set.Iic T_top))
    (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0) (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G) :
    ContinuousOn (fun τ : ℝ ↦ if hτ : τ ≤ T_top then
      ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd τ hτ else 0) (Set.Iic T_top) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_ouDuhamelInfX hθ hθθ₁ hθ₁ g hg_cont hg_zero hg_bdd).congr
    fun ⟨_, hτ⟩ ↦ (dite_eq_left (Set.mem_Iic.mp hτ)).symm

/-- Restart identity for the infinite-horizon Duhamel integral: for `τ₀ ≤ τ ≤ T_top`,
`ouDuhamelInfFun g τ y = ouSemigroupFun (τ - τ₀) (ouDuhamelInfFun g τ₀) y +
  ouDuhamelFinFun τ₀ g τ y`. -/
theorem ouDuhamelInfFun_restart {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁) (hg_cont : ContinuousOn g (Set.Iic T_top))
    (hg_zero : ∀ σ ≤ T_top, ∫ y, g σ y = 0) (hg_bdd : ∃ G, ∀ σ ≤ T_top, ‖g σ‖ ≤ G)
    {τ₀ τ : ℝ} (hτ₀τ : τ₀ ≤ τ) (hτ : τ ≤ T_top) (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelInfFun (fun σ ↦ g σ) τ y =
      ouSemigroupFun (τ - τ₀) (ouDuhamelInfFun (fun σ ↦ g σ) τ₀) y +
        ouDuhamelFinFun τ₀ (fun σ ↦ g σ) τ y := by
  rcases eq_or_lt_of_le hτ₀τ with rfl | hlt
  · simp [ouDuhamelFinFun_self]
  have hint_τ := integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl
    (hg_cont.mono (Set.Iic_subset_Iic.mpr hτ)) (fun σ hσ ↦ hg_zero σ (le_trans hσ hτ))
    (fun σ hσ ↦ hg_bdd.choose_spec σ (le_trans hσ hτ)) y
  have hdisj : Disjoint (Set.Iic τ₀) (Set.Ioc τ₀ τ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Iic.mp h1) (Set.mem_Ioc.mp h2).1
  rw [ouDuhamelInfFun_def, show Set.Iic τ = Set.Iic τ₀ ∪ Set.Ioc τ₀ τ from
    (Set.Iic_union_Ioc_eq_Iic hτ₀τ).symm, setIntegral_union hdisj measurableSet_Ioc
    (hint_τ.mono_set (Set.Iic_subset_Iic.mpr hτ₀τ)) (hint_τ.mono_set (fun _ hσ ↦ hσ.2)),
    ouDuhamelFinFun_def, integral_Icc_eq_integral_Ioc]
  congr 1
  exact (ouSemigroupFun_setIntegral_swap hθ hθθ₁ hθ₁ measurableSet_Iic subset_rfl hlt
    (hg_cont.mono (Set.Iic_subset_Iic.mpr (hτ₀τ.trans hτ)))
    (fun σ hσ ↦ hg_zero σ (le_trans hσ (hτ₀τ.trans hτ)))
    (fun σ hσ ↦ hg_bdd.choose_spec σ (le_trans hσ (hτ₀τ.trans hτ))) y).symm

/-! #### Finite-horizon Duhamel integral on `[T_bot, T_top]` -/

private theorem exists_bound_on_Icc {N : ℕ} {θ₁ : ℝ} {T_bot T_top : ℝ}
    {g : ℝ → GaussianWeightedSpace N θ₁} (hg_cont : ContinuousOn g (Set.Icc T_bot T_top)) :
    ∃ G ≥ 0, ∀ σ ∈ Set.Icc T_bot T_top, ‖g σ‖ ≤ G := by
  rcases (Set.Icc T_bot T_top).eq_empty_or_nonempty with hemp | hne
  · exact ⟨0, le_rfl, fun σ hσ ↦ by rw [hemp] at hσ; exact hσ.elim⟩
  · obtain ⟨σ₀, _, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hg_cont.norm
    exact ⟨‖g σ₀‖, norm_nonneg _, fun σ hσ ↦ hmax hσ⟩

/-- Bundled finite-horizon Duhamel integral in `GaussianWeightedSpace N θ` on `[T_bot, T_top]`,
for `0 < θ < θ₁ < 1` and a continuous mean-zero source `g : ℝ → X_{θ₁}`. -/
def ouDuhamelFinX {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0)
    (τ : ℝ) (hτ : τ ∈ Set.Icc T_bot T_top) : GaussianWeightedSpace N θ :=
  let hb := exists_bound_on_Icc hg_cont
  GaussianWeightedSpace.mkOfBound (θ := θ) (ouDuhamelFinFun T_bot (fun σ ↦ g σ) τ)
    (continuous_setIntegral_ouSemigroupFun hθ hθθ₁ hθ₁ measurableSet_Icc (fun _ hσ ↦ hσ.2)
      (hg_cont.mono (Set.Icc_subset_Icc_right hτ.2))
      (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans hτ.2⟩)
      (fun σ hσ ↦ hb.choose_spec.2 σ ⟨hσ.1, hσ.2.trans hτ.2⟩))
    (weighted_setIntegral_ouSemigroupFun_le hθ hθθ₁ hθ₁ measurableSet_Icc (fun _ hσ ↦ hσ.2)
      (hg_cont.mono (Set.Icc_subset_Icc_right hτ.2))
      (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans hτ.2⟩)
      (fun σ hσ ↦ hb.choose_spec.2 σ ⟨hσ.1, hσ.2.trans hτ.2⟩))

@[simp]
theorem ouDuhamelFinX_apply {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0)
    (τ : ℝ) (hτ : τ ∈ Set.Icc T_bot T_top) (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero τ hτ y =
      ouDuhamelFinFun T_bot (fun σ ↦ g σ) τ y :=
  GaussianWeightedSpace.mkOfBound_apply _ _ _ y

/-- `X_θ`-norm estimate for the finite-horizon Duhamel integral:
`‖ouDuhamelFinX ... τ hτ‖ ≤ C_gap * ∫ σ in Icc T_bot τ, exp(-(τ - σ) / 2) * ‖g σ‖`. -/
theorem norm_ouDuhamelFinX_le {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0)
    (τ : ℝ) (hτ : τ ∈ Set.Icc T_bot T_top) :
    ‖ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero τ hτ‖ ≤
      ouSpectralGapConst N hθ hθθ₁.le hθ₁ *
        ∫ σ in Set.Icc T_bot τ, Real.exp (-(τ - σ) / 2) * ‖g σ‖ :=
  GaussianWeightedSpace.norm_mkOfBound_le _ _
    (mul_nonneg (ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁).le
      (integral_nonneg fun _ ↦ mul_nonneg (Real.exp_pos _).le (norm_nonneg _)))
    (weighted_setIntegral_ouSemigroupFun_le hθ hθθ₁ hθ₁ measurableSet_Icc (fun _ hσ ↦ hσ.2)
      (hg_cont.mono (Set.Icc_subset_Icc_right hτ.2))
      (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans hτ.2⟩)
      (fun σ hσ ↦ (exists_bound_on_Icc hg_cont).choose_spec.2 σ ⟨hσ.1, hσ.2.trans hτ.2⟩))

/-- The finite-horizon Duhamel integral has zero spatial mean for every `τ ∈ [T_bot, T_top]`. -/
theorem integral_ouDuhamelFinX_eq_zero {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁)
    (hθ₁ : θ₁ < 1) {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0)
    (τ : ℝ) (hτ : τ ∈ Set.Icc T_bot T_top) :
    ∫ y, ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero τ hτ y = 0 := by
  obtain ⟨_, _, hG⟩ := exists_bound_on_Icc hg_cont
  rw [show (fun y ↦ ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero τ hτ y) =
    fun y ↦ ∫ σ in Set.Icc T_bot τ, ouSemigroupFun (τ - σ) (g σ) y from
    funext fun y ↦ by rw [ouDuhamelFinX_apply, ouDuhamelFinFun_def]]
  exact setIntegral_ouSemigroupFun_mean_zero hθ hθθ₁ hθ₁ measurableSet_Icc (fun _ hσ ↦ hσ.2)
    (hg_cont.mono (Set.Icc_subset_Icc_right hτ.2))
    (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans hτ.2⟩) (fun σ hσ ↦ hG σ ⟨hσ.1, hσ.2.trans hτ.2⟩)

private theorem ouDuhamelFinX_sub_norm_le {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁)
    (hθ₁ : θ₁ < 1) {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0)
    {G : ℝ} (hG0 : 0 ≤ G) (hG : ∀ σ ∈ Set.Icc T_bot T_top, ‖g σ‖ ≤ G)
    {τ h : ℝ} (hh : 0 ≤ h) (hτ : τ ∈ Set.Icc T_bot T_top)
    (hτh : τ + h ∈ Set.Icc T_bot T_top) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ σ ∈ Set.Icc T_bot τ, ‖g (σ + h) - g σ‖ ≤ δ) :
    ‖ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero (τ + h) hτh -
      ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero τ hτ‖ ≤
      2 * ouSpectralGapConst N hθ hθθ₁.le hθ₁ * δ +
        ouSpectralGapConst N hθ hθθ₁.le hθ₁ * G * h := by
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  rw [GaussianWeightedSpace.norm_le_iff (by positivity)]
  intro y
  rw [GaussianWeightedSpace.sub_apply, ouDuhamelFinX_apply, ouDuhamelFinX_apply,
    ouDuhamelFinFun_def, ouDuhamelFinFun_def]
  have hint_top := integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ measurableSet_Icc
    (fun _ hσ ↦ hσ.2) (hg_cont.mono (Set.Icc_subset_Icc_right hτh.2))
    (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans hτh.2⟩)
    (fun σ hσ ↦ hG σ ⟨hσ.1, hσ.2.trans hτh.2⟩) y
  have hint_bot := integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ measurableSet_Icc
    (fun _ hσ ↦ hσ.2) (hg_cont.mono (Set.Icc_subset_Icc_right hτ.2))
    (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans hτ.2⟩)
    (fun σ hσ ↦ hG σ ⟨hσ.1, hσ.2.trans hτ.2⟩) y
  have hdisj : Disjoint (Set.Icc T_bot (T_bot + h)) (Set.Ioc (T_bot + h) (τ + h)) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦
      not_lt_of_ge (Set.mem_Icc.mp h1).2 (Set.mem_Ioc.mp h2).1
  have himg : (fun x ↦ x + h) '' Set.Icc T_bot τ = Set.Icc (T_bot + h) (τ + h) := by
    ext x; simp only [Set.mem_image, Set.mem_Icc]
    exact ⟨fun ⟨a, ⟨h1, h2⟩, hxeq⟩ ↦ ⟨by linarith, by linarith⟩,
      fun ⟨h1, h2⟩ ↦ ⟨x - h, ⟨by linarith, by linarith⟩, by ring⟩⟩
  rw [show Set.Icc T_bot (τ + h) = Set.Icc T_bot (T_bot + h) ∪ Set.Ioc (T_bot + h) (τ + h) from
    (Set.Icc_union_Ioc_eq_Icc (by linarith) (by linarith [hτ.1])).symm,
    setIntegral_union hdisj measurableSet_Ioc
      (hint_top.mono_set (Set.Icc_subset_Icc_right (by linarith [hτ.1])))
      (hint_top.mono_set (fun _ hσ ↦ ⟨by linarith [hσ.1], hσ.2⟩)),
    ← integral_Icc_eq_integral_Ioc (x := T_bot + h), ← himg,
    setIntegral_comp_add_right (fun σ ↦ ouSemigroupFun (τ + h - σ) (g σ) y) (Set.Icc T_bot τ) h
      measurableSet_Icc]
  simp_rw [show ∀ σ, τ + h - (σ + h) = τ - σ from fun σ ↦ by ring]
  have hint_sh : IntegrableOn (fun σ ↦ ouSemigroupFun (τ - σ) (g (σ + h)) y) (Set.Icc T_bot τ) :=
    integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ measurableSet_Icc (fun _ hσ ↦ hσ.2)
      (hg_cont.comp (continuous_id.add continuous_const).continuousOn
        fun σ hσ ↦ ⟨show T_bot ≤ σ + h by linarith [hσ.1],
          show σ + h ≤ T_top by linarith [hσ.2, hτh.2]⟩)
      (fun σ hσ ↦ hg_zero (σ + h) ⟨by linarith [hσ.1], by linarith [hσ.2, hτh.2]⟩)
      (fun σ hσ ↦ hG (σ + h) ⟨by linarith [hσ.1], by linarith [hσ.2, hτh.2]⟩) y
  rw [add_sub_assoc, ← integral_sub hint_sh hint_bot,
    setIntegral_congr_fun measurableSet_Icc
      (fun σ hσ ↦ ouSemigroupFun_sub_eq hθ hθθ₁ hθ₁ (sub_nonneg.mpr hσ.2) _ _ y)]
  have hterm_extra : Real.exp (θ * ‖y‖ ^ 2 / 4) *
      |∫ σ in Set.Icc T_bot (T_bot + h), ouSemigroupFun (τ + h - σ) (g σ) y| ≤ C * G * h := by
    calc _ ≤ ∫ σ in Set.Icc T_bot (T_bot + h), Real.exp (θ * ‖y‖ ^ 2 / 4) *
            |ouSemigroupFun (τ + h - σ) (g σ) y| := by
          rw [integral_const_mul]
          exact mul_le_mul_of_nonneg_left abs_integral_le_integral_abs (Real.exp_pos _).le
      _ ≤ ∫ _ in Set.Icc T_bot (T_bot + h), C * G := by
          refine setIntegral_mono_on
            ((hint_top.mono_set (Set.Icc_subset_Icc_right (by linarith [hτ.1]))).abs.const_mul _)
            (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc fun σ hσ ↦ ?_
          have hσ_mem : σ ∈ Set.Icc T_bot T_top := ⟨hσ.1, by linarith [hσ.2, hτ.1, hτh.2]⟩
          have h2 : ‖g σ‖ ≤ G := hG σ hσ_mem
          have hexp1 : Real.exp (-(τ + h - σ) / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by linarith [hσ.2, hτ.1])
          calc _ ≤ C * (Real.exp (-(τ + h - σ) / 2) * ‖g σ‖) :=
                exp_mul_abs_ouSemigroupFun_le_gap hθ hθθ₁.le hθ₁ (by linarith [hσ.2, hτ.1])
                  (hg_zero σ hσ_mem) y
            _ ≤ C * (1 * G) := by gcongr
            _ = C * G := by ring
      _ = C * G * h := by
          rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
            show T_bot + h - T_bot = h by ring, max_eq_left hh, mul_comm]
  have hsub_icc : Set.Icc T_bot τ ⊆ Set.Iic τ := fun _ hσ ↦ hσ.2
  have hterm_main : Real.exp (θ * ‖y‖ ^ 2 / 4) *
      |∫ σ in Set.Icc T_bot τ, ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y| ≤ 2 * C * δ :=
    (weighted_diff_integral_le hθ hθθ₁ hθ₁ measurableSet_Icc hsub_icc y hint_sh hint_bot
      (fun σ hσ ↦ integral_sub_eq_zero (hθ.trans hθθ₁)
        (hg_zero (σ + h) ⟨by linarith [hσ.1], by linarith [hσ.2, hτh.2]⟩)
        (hg_zero σ ⟨hσ.1, hσ.2.trans hτ.2⟩)) hδ).trans
      ((mul_le_mul_of_nonneg_left (setIntegral_exp_neg_half_le_two hsub_icc)
        (by positivity)).trans_eq (by ring))
  have htri := mul_le_mul_of_nonneg_left (abs_add_le
    (∫ σ in Set.Icc T_bot (T_bot + h), ouSemigroupFun (τ + h - σ) (g σ) y)
    (∫ σ in Set.Icc T_bot τ, ouSemigroupFun (τ - σ) (g (σ + h) - g σ) y))
    (Real.exp_pos (θ * ‖y‖ ^ 2 / 4)).le
  linarith

/-- Continuity of `τ ↦ ouDuhamelFinX ... τ hτ` on `Set.Icc T_bot T_top`. -/
theorem continuous_ouDuhamelFinX {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0) :
    Continuous (fun τ : Set.Icc T_bot T_top ↦
      ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero τ.1 τ.2) := by
  obtain ⟨G, hG0, hG⟩ := exists_bound_on_Icc hg_cont
  set C := ouSpectralGapConst N hθ hθθ₁.le hθ₁
  have hC : 0 < C := ouSpectralGapConst_pos N hθ hθθ₁.le hθ₁
  have huc := isCompact_Icc.uniformContinuousOn_of_continuous hg_cont
  refine continuous_subtype_of_le_step (ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero)
    fun _ _ ε hε ↦ ?_
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (4 * C)) (by positivity)
  set η₂ : ℝ := ε / (2 * (C * G + 1))
  have hη₂_pos : 0 < η₂ := by positivity
  refine ⟨min η₁ η₂, lt_min hη₁_pos hη₂_pos, fun a b ha hb hab hba _ _ ↦ ?_⟩
  set h : ℝ := b - a
  have hh : 0 ≤ h := sub_nonneg.mpr hab
  have hab_eq : a + h = b := by simp only [h]; ring
  have hah : a + h ∈ Set.Icc T_bot T_top := by rwa [hab_eq]
  have hclose : ∀ σ ∈ Set.Icc T_bot a, ‖g (σ + h) - g σ‖ ≤ ε / (4 * C) := fun σ hσ ↦ by
    have hm1 : σ + h ∈ Set.Icc T_bot T_top := ⟨by linarith [hσ.1], by linarith [hσ.2, hah.2]⟩
    have hm2 : σ ∈ Set.Icc T_bot T_top := ⟨hσ.1, hσ.2.trans ha.2⟩
    have hd : dist (σ + h) σ < η₁ := by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hh]
      exact hba.trans_le (min_le_left _ _)
    have hlt : ‖g (σ + h) - g σ‖ < ε / (4 * C) := by
      simpa [dist_eq_norm] using hη₁ (σ + h) hm1 σ hm2 hd
    exact hlt.le
  have hbd := ouDuhamelFinX_sub_norm_le hθ hθθ₁ hθ₁ g hg_cont hg_zero hG0 hG hh ha hah
    (by positivity : 0 ≤ ε / (4 * C)) hclose
  have hh_lt : C * G * h < ε / 2 := by
    calc C * G * h ≤ (C * G + 1) * h := by nlinarith
      _ < (C * G + 1) * η₂ := by gcongr; exact hba.trans_le (min_le_right _ _)
      _ = ε / 2 := by simp only [η₂]; field_simp
  have heq : ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero b hb =
      ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero (a + h) hah := by
    ext y; simp only [ouDuhamelFinX_apply, hab_eq]
  rw [heq]
  calc _ ≤ 2 * C * (ε / (4 * C)) + C * G * h := hbd
    _ = ε / 2 + C * G * h := by field_simp; ring
    _ < ε := by linarith

/-- `ContinuousOn` form of `continuous_ouDuhamelFinX` on `Set.Icc T_bot T_top`. -/
theorem continuousOn_ouDuhamelFinX {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0) :
    ContinuousOn (fun τ : ℝ ↦ if hτ : τ ∈ Set.Icc T_bot T_top then
      ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero τ hτ else 0) (Set.Icc T_bot T_top) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact (continuous_ouDuhamelFinX hθ hθθ₁ hθ₁ g hg_cont hg_zero).congr
    fun ⟨_, hτ⟩ ↦ (dite_eq_left hτ).symm

/-- Restart identity for the finite-horizon Duhamel integral: for `T_bot ≤ τ₀ ≤ τ ≤ T_top`,
`ouDuhamelFinFun T_bot g τ y = ouSemigroupFun (τ - τ₀) (ouDuhamelFinFun T_bot g τ₀) y +
  ouDuhamelFinFun τ₀ g τ y`. -/
theorem ouDuhamelFinFun_restart {N : ℕ} {θ θ₁ : ℝ} (hθ : 0 < θ) (hθθ₁ : θ < θ₁) (hθ₁ : θ₁ < 1)
    {T_bot T_top : ℝ} (g : ℝ → GaussianWeightedSpace N θ₁)
    (hg_cont : ContinuousOn g (Set.Icc T_bot T_top))
    (hg_zero : ∀ σ ∈ Set.Icc T_bot T_top, ∫ y, g σ y = 0)
    {τ₀ τ : ℝ} (hTbot : T_bot ≤ τ₀) (hτ₀τ : τ₀ ≤ τ) (hτ : τ ≤ T_top)
    (y : EuclideanSpace ℝ (Fin N)) :
    ouDuhamelFinFun T_bot (fun σ ↦ g σ) τ y =
      ouSemigroupFun (τ - τ₀) (ouDuhamelFinFun T_bot (fun σ ↦ g σ) τ₀) y +
        ouDuhamelFinFun τ₀ (fun σ ↦ g σ) τ y := by
  rcases eq_or_lt_of_le hτ₀τ with rfl | hlt
  · simp [ouDuhamelFinFun_self]
  obtain ⟨_, _, hG⟩ := exists_bound_on_Icc hg_cont
  have hτ_mem : τ ∈ Set.Icc T_bot T_top := ⟨hTbot.trans hτ₀τ, hτ⟩
  have hint_τ := integrableOn_ouSemigroupFun_of_bdd hθ hθθ₁ hθ₁ measurableSet_Icc
    (fun _ hσ ↦ hσ.2) (hg_cont.mono (Set.Icc_subset_Icc_right hτ_mem.2))
    (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans hτ_mem.2⟩)
    (fun σ hσ ↦ hG σ ⟨hσ.1, hσ.2.trans hτ_mem.2⟩) y
  have hdisj : Disjoint (Set.Icc T_bot τ₀) (Set.Ioc τ₀ τ) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge (Set.mem_Icc.mp h1).2 (Set.mem_Ioc.mp h2).1
  rw [ouDuhamelFinFun_def, show Set.Icc T_bot τ = Set.Icc T_bot τ₀ ∪ Set.Ioc τ₀ τ from
    (Set.Icc_union_Ioc_eq_Icc hTbot hτ₀τ).symm, setIntegral_union hdisj measurableSet_Ioc
    (hint_τ.mono_set (Set.Icc_subset_Icc_right hτ₀τ))
    (hint_τ.mono_set (fun _ hσ ↦ ⟨hTbot.trans hσ.1.le, hσ.2⟩)),
    ouDuhamelFinFun_def, integral_Icc_eq_integral_Ioc (x := τ₀)]
  congr 1
  exact (ouSemigroupFun_setIntegral_swap hθ hθθ₁ hθ₁ measurableSet_Icc (fun _ hσ ↦ hσ.2) hlt
    (hg_cont.mono (Set.Icc_subset_Icc_right (hτ₀τ.trans hτ)))
    (fun σ hσ ↦ hg_zero σ ⟨hσ.1, hσ.2.trans (hτ₀τ.trans hτ)⟩)
    (fun σ hσ ↦ hG σ ⟨hσ.1, hσ.2.trans (hτ₀τ.trans hτ)⟩) y).symm

end Duhamel

end TauCeti.PDE
