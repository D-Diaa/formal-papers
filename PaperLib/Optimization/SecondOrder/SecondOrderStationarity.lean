module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Analysis.Calculus.Morse.Linearization

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient

/-!
# Second-Order Stationarity, Lipschitz Hessians, and Smooth Finite-Sum Variance Bounds

Second-order smoothness, cubic Taylor expansions, approximate second-order stationarity and
strict saddle points, finite-dimensional spectral extraction, inexact gradient descent
inequalities, and finite-sum gradient variance bounds on real inner product and Hilbert spaces.

To avoid duplicating or colliding with `TauCeti.hessian` (derivation matrices in
`TauCeti.RingTheory.LocalRing.Hessian`), this module reuses the canonical Hilbert-space Hessian
operator `TauCeti.hessianOperator` from `TauCeti.Analysis.Calculus.Morse.Linearization`,
satisfying `TauCeti.fderiv_gradient : fderiv ℝ (gradient f) x = hessianOperator f x`.

## Main declarations

* Smoothness & finite-sum variance: `HasLipschitzGrad.{differentiable,gradient_eq}`,
  `hasLipschitzGrad_gradient_iff`, `HasLipschitzGrad.norm_grad_sq_le_two_mul_sub`,
  `sum_norm_sub_avg_sq`, `gradient_sum`, `gradient_avg`, `hasLipschitzGrad_avg`,
  `sum_norm_gradient_sub_avg_sq_add_le`, `sum_norm_gradient_sub_avg_sq_le`,
  `avg_norm_gradient_sub_avg_sq_le`.
* Inexact descent: `HasLipschitzGrad.{apply_sub_smul_le,apply_sub_smul_le_inexact}` and
  `HasLipschitzGrad.apply_sub_smul_le_of_mul_le_one`.
* Lipschitz Hessian & Taylor calculus: `isSymmetric_hessianOperator_of_differentiableAt`,
  `hessianOperator_{neg,const_mul,sum,avg_eq}`, `HasLipschitzGrad.norm_hessianOperator_le`,
  `HasLipschitzHessian`, `hasLipschitzHessian_{def,iff,iff_fderiv,avg}`, and
  `HasLipschitzHessian.{gradient_sub_eq_integral_hessian,norm_gradient_sub_sub_hessian_le}`,
  `HasLipschitzHessian.{abs_sub_sub_inner_sub_half_hessian_le,sub_cubic_le_apply}`,
  `HasLipschitzHessian.apply_le_add_inner_add_half_hessian_add_cubic`.
* Stationarity & strict saddles: `IsSecondOrderStationary`, `IsStrictSaddlePoint`,
  `isSecondOrderStationary_iff_{unit,not_isStrictSaddlePoint}`,
  `not_isSecondOrderStationary_of_isStrictSaddlePoint`,
  `norm_grad_le_imp_isSecondOrderStationary_or_isStrictSaddlePoint`,
  `HasLipschitzHessian.{cubic_gap_of_inner_lt,strictSaddle_gap_lt}`,
  `HasLipschitzHessian.exists_min_eigenvector_of_isStrictSaddlePoint`.
* Witnesses: `hasLipschitzHessian_{half_norm_sq,neg_half_norm_sq,cube_div_six}`,
  `not_hasLipschitzHessian_cube_div_six_of_lt`, `isSecondOrderStationary_half_norm_sq_zero`,
  `not_isStrictSaddlePoint_half_norm_sq_zero`, `isStrictSaddlePoint_neg_half_norm_sq_zero`,
  `not_isSecondOrderStationary_neg_half_norm_sq_zero`.
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace PaperLib.Optimization

open TauCeti

private lemma norm_inv_nat_smul_sum_le {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {u : Fin n → F} {C : ℝ} (hC : 0 ≤ C) (hu : ∀ i : Fin n, ‖u i‖ ≤ C) :
    ‖(n : ℝ)⁻¹ • ∑ i : Fin n, u i‖ ≤ C := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg n))]
  by_cases hn : n = 0
  · subst hn; simpa using hC
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 (Nat.pos_of_ne_zero hn)
    calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, u i‖
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
      _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, C :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hu i) (inv_nonneg.2 hn_pos.le)
      _ = C := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]

private lemma hasDerivAt_seg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x y : E) (t : ℝ) : HasDerivAt (fun s : ℝ ↦ x + s • (y - x)) (y - x) t := by
  simpa only [one_smul] using ((hasDerivAt_id' t).smul_const (y - x)).const_add x

/-! ### Smoothness bridges, self-bounding inequality, and inexact descent -/

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace HasLipschitzGrad

/-- Every `L`-smooth function is everywhere Fréchet differentiable. -/
theorem differentiable {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g) :
    Differentiable ℝ f :=
  fun x ↦ (h.hasFDerivAt x).differentiableAt

/-- Smooth descent along an arbitrary step direction `d` and arbitrary real stepsize `s : ℝ`. -/
theorem apply_sub_smul_le {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g)
    (x d : E) (s : ℝ) :
    f (x - s • d) ≤ f x - s * ⟪g x, d⟫ + L / 2 * s ^ 2 * ‖d‖ ^ 2 := by
  have hdesc := h.apply_le_add_inner_add_div_norm_sq x (x - s • d)
  have hsub : (x - s • d) - x = -(s • d) := by abel
  rw [hsub, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs] at hdesc
  linarith

/-- **Inexact gradient descent smooth descent inequality.** Completed-square form holding for all
real stepsizes `s : ℝ` via polarization `⟪g x, d⟫ = (‖g x‖ ^ 2 + ‖d‖ ^ 2 - ‖d - g x‖ ^ 2) / 2`. -/
theorem apply_sub_smul_le_inexact {L : ℝ} {f : E → ℝ} {g : E → E} (h : HasLipschitzGrad L f g)
    (x d : E) (s : ℝ) :
    f (x - s • d) ≤
      f x - s / 2 * ‖g x‖ ^ 2 - s / 2 * (1 - L * s) * ‖d‖ ^ 2 + s / 2 * ‖d - g x‖ ^ 2 := by
  have hdesc := HasLipschitzGrad.apply_sub_smul_le h x d s
  have hpol : ‖d - g x‖ ^ 2 = ‖d‖ ^ 2 - 2 * ⟪g x, d⟫ + ‖g x‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  rw [show ⟪g x, d⟫ = (‖d‖ ^ 2 + ‖g x‖ ^ 2 - ‖d - g x‖ ^ 2) / 2 by linarith [hpol]] at hdesc
  have halg : f x - s * ((‖d‖ ^ 2 + ‖g x‖ ^ 2 - ‖d - g x‖ ^ 2) / 2) + L / 2 * s ^ 2 * ‖d‖ ^ 2 =
      f x - s / 2 * ‖g x‖ ^ 2 - s / 2 * (1 - L * s) * ‖d‖ ^ 2 + s / 2 * ‖d - g x‖ ^ 2 := by ring
  linarith

/-- Simplified inexact gradient descent inequality for `0 ≤ s` satisfying `L * s ≤ 1`. -/
theorem apply_sub_smul_le_of_mul_le_one {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x d : E) {s : ℝ} (hs : 0 ≤ s) (hLs : L * s ≤ 1) :
    f (x - s • d) ≤ f x - s / 2 * ‖g x‖ ^ 2 + s / 2 * ‖d - g x‖ ^ 2 := by
  have h1 := HasLipschitzGrad.apply_sub_smul_le_inexact h x d s
  have hnn : 0 ≤ s / 2 * (1 - L * s) * ‖d‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hLs)) (sq_nonneg _)
  linarith

/-- **Self-bounding gradient inequality for an arbitrary lower bound.** If `f` has `L`-Lipschitz
gradient `g` and `∀ y, f_low ≤ f y`, then `‖g x‖ ^ 2 ≤ 2 * L * (f x - f_low)`. Valid for `L = 0`
without requiring an attained global minimizer. -/
theorem norm_grad_sq_le_two_mul_sub {L f_low : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (hlow : ∀ y : E, f_low ≤ f y) (x : E) :
    ‖g x‖ ^ 2 ≤ 2 * L * (f x - f_low) := by
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · have hgx : g x = 0 := by
      by_contra hne
      have hpos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hne)
      set t : ℝ := (f x - f_low + 1) / ‖g x‖ ^ 2
      have hdesc := HasLipschitzGrad.apply_sub_smul_le h x (g x) t
      rw [← hL0, zero_div, zero_mul, zero_mul, add_zero, real_inner_self_eq_norm_sq] at hdesc
      have ht : t * ‖g x‖ ^ 2 = f x - f_low + 1 := div_mul_cancel₀ _ hpos.ne'
      linarith [hlow (x - t • g x)]
    simp [hgx, ← hL0]
  · have hdesc := HasLipschitzGrad.apply_sub_smul_le h x (g x) L⁻¹
    rw [real_inner_self_eq_norm_sq] at hdesc
    have halg : -L⁻¹ * ‖g x‖ ^ 2 + L / 2 * (L⁻¹) ^ 2 * ‖g x‖ ^ 2 = -(2 * L)⁻¹ * ‖g x‖ ^ 2 := by
      field_simp [hLpos.ne']; ring
    have hmul : 2 * L * ((2 * L)⁻¹ * ‖g x‖ ^ 2) ≤ 2 * L * (f x - f_low) :=
      mul_le_mul_of_nonneg_left (by linarith [hlow (x - L⁻¹ • g x)]) (by positivity)
    rwa [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul] at hmul

end HasLipschitzGrad

/-- Finite-sample variance identity in any real inner product space, valid for all `n : ℕ`:
`∑ i, ‖v i - v̄‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 - n * ‖v̄‖ ^ 2`. -/
theorem sum_norm_sub_avg_sq {n : ℕ} (v : Fin n → E) :
    ∑ i : Fin n, ‖v i - (n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 =
      (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖(n : ℝ)⁻¹ • ∑ j : Fin n, v j‖ ^ 2 := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    set vbar : E := (n : ℝ)⁻¹ • ∑ j : Fin n, v j
    have hsum_v : ∑ i : Fin n, v i = (n : ℝ) • vbar := by
      simp [vbar, smul_smul, mul_inv_cancel₀ hnR]
    calc ∑ i : Fin n, ‖v i - vbar‖ ^ 2
        = ∑ i : Fin n, (‖v i‖ ^ 2 - 2 * ⟪v i, vbar⟫ + ‖vbar‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ norm_sub_sq_real (v i) vbar
      _ = (∑ i : Fin n, ‖v i‖ ^ 2) - 2 * ∑ i : Fin n, ⟪v i, vbar⟫ + ∑ _i : Fin n, ‖vbar‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ i : Fin n, ‖v i‖ ^ 2) - 2 * ⟪∑ i : Fin n, v i, vbar⟫ + (n : ℝ) * ‖vbar‖ ^ 2 := by
          rw [← sum_inner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∑ i : Fin n, ‖v i‖ ^ 2) - (n : ℝ) * ‖vbar‖ ^ 2 := by
          rw [hsum_v, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring

end InnerProduct

/-! ### Complete inner product spaces: gradient bridges and Khaled–Richtárik variance bounds -/

section SmoothFiniteSum

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a Hilbert space, the gradient field in `HasLipschitzGrad L f g` equals `gradient f`. -/
theorem HasLipschitzGrad.gradient_eq {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x : E) : gradient f x = g x :=
  (hasGradientAt_iff_hasFDerivAt.2 ((h.hasFDerivAt x).congr_fderiv (by ext v; simp))).gradient

/-- Characterization of `HasLipschitzGrad L f (gradient f)` on a real Hilbert space. -/
theorem hasLipschitzGrad_gradient_iff {L : ℝ} {f : E → ℝ} :
    HasLipschitzGrad L f (gradient f) ↔
      0 ≤ L ∧ Differentiable ℝ f ∧
        ∀ x y : E, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖ := by
  refine ⟨fun h ↦ ⟨h.nonneg, HasLipschitzGrad.differentiable h, h.lipschitz⟩,
    fun ⟨hL, hd, hlip⟩ ↦ ⟨hL, ?_, hlip⟩⟩
  intro x
  exact (hasGradientAt_iff_hasFDerivAt.1 (hd x).hasGradientAt).congr_fderiv (by ext v; simp)

/-- Additivity of `gradient` over a finite set of functions differentiable at `x`. -/
theorem gradient_sum {ι : Type*} (s : Finset ι) (f_comp : ι → E → ℝ) {x : E}
    (hd : ∀ i ∈ s, DifferentiableAt ℝ (f_comp i) x) :
    gradient (fun y ↦ ∑ i ∈ s, f_comp i y) x = ∑ i ∈ s, gradient (f_comp i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gradient]
  | insert a t ha ih =>
    have ht : ∀ i ∈ t, DifferentiableAt ℝ (f_comp i) x :=
      fun i hi ↦ hd i (Finset.mem_insert_of_mem hi)
    have heq : (fun y ↦ ∑ i ∈ insert a t, f_comp i y) =
        f_comp a + fun y ↦ ∑ i ∈ t, f_comp i y := funext fun y ↦ Finset.sum_insert ha
    rw [heq, gradient_add (hd a (Finset.mem_insert_self a t)) (DifferentiableAt.fun_sum ht),
      Finset.sum_insert ha, ih ht]

/-- Gradient of the uniform finite-sum average `(n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y`. -/
theorem gradient_avg {n : ℕ} (f_comp : Fin n → E → ℝ) {x : E}
    (hd : ∀ i : Fin n, DifferentiableAt ℝ (f_comp i) x) :
    gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f_comp i) x := by
  have heq : (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y) =
      (n : ℝ)⁻¹ • fun y ↦ ∑ i : Fin n, f_comp i y := by ext y; simp [smul_eq_mul]
  rw [heq, gradient_const_smul]
  simp only [starRingEnd_apply, star_trivial]
  rw [gradient_sum Finset.univ f_comp (fun i _ ↦ hd i)]

/-- Uniform finite-sum averages preserve `L`-Lipschitz gradients for all `n : ℕ` (with `0 ≤ L`
guarding the vacuous `n = 0` case). -/
theorem hasLipschitzGrad_avg {n : ℕ} {L : ℝ} {f_comp : Fin n → E → ℝ} (hL : 0 ≤ L)
    (hcomp : ∀ i : Fin n, HasLipschitzGrad L (f_comp i) (gradient (f_comp i))) :
    HasLipschitzGrad L (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y)
      (gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y)) := by
  rw [hasLipschitzGrad_gradient_iff]
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f_comp i) :=
    fun i ↦ HasLipschitzGrad.differentiable (hcomp i)
  refine ⟨hL, fun x ↦ (DifferentiableAt.fun_sum fun i _ ↦ hdiff i x).const_mul (n : ℝ)⁻¹, ?_⟩
  intro x y
  rw [gradient_avg f_comp (fun i ↦ hdiff i x), gradient_avg f_comp (fun i ↦ hdiff i y),
    ← smul_sub, ← Finset.sum_sub_distrib]
  exact norm_inv_nat_smul_sum_le (mul_nonneg hL (norm_nonneg _))
    (fun i ↦ (hcomp i).lipschitz x y)

/-- **Khaled–Richtárik ABC variance-plus-norm inequality (sum form, valid for all `n : ℕ`).**
For uniform finite sum `f x = (n : ℝ)⁻¹ * ∑ i, f_comp i x` with `L`-smooth components bounded
below by `f_low_comp i`, and any `f_low : ℝ`, bounds
`∑ i, ‖∇ f_i x - ∇ f x‖ ^ 2 + n * ‖∇ f x‖ ^ 2`. -/
theorem sum_norm_gradient_sub_avg_sq_add_le {n : ℕ} {L f_low : ℝ}
    {f_comp : Fin n → E → ℝ} {f_low_comp : Fin n → ℝ}
    (hcomp : ∀ i : Fin n, HasLipschitzGrad L (f_comp i) (gradient (f_comp i)))
    (hlow : ∀ i : Fin n, ∀ y : E, f_low_comp i ≤ f_comp i y) (x : E) :
    (∑ i : Fin n, ‖gradient (f_comp i) x -
        gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f_comp j y) x‖ ^ 2) +
      (n : ℝ) * ‖gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f_comp j y) x‖ ^ 2 ≤
      2 * L * (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, f_comp i x) - f_low) +
        2 * L * ∑ i : Fin n, (f_low - f_low_comp i) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    rw [gradient_avg f_comp (fun i ↦ HasLipschitzGrad.differentiable (hcomp i) x),
      sum_norm_sub_avg_sq (fun i ↦ gradient (f_comp i) x), sub_add_cancel]
    calc ∑ i : Fin n, ‖gradient (f_comp i) x‖ ^ 2
        ≤ ∑ i : Fin n, (2 * L * (f_comp i x - f_low_comp i)) :=
          Finset.sum_le_sum fun i _ ↦
            HasLipschitzGrad.norm_grad_sq_le_two_mul_sub (hcomp i) (hlow i) x
      _ = 2 * L * ∑ i : Fin n, (f_comp i x - f_low_comp i) := (Finset.mul_sum _ _ _).symm
      _ = 2 * L * (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, f_comp i x) - f_low) +
            2 * L * ∑ i : Fin n, (f_low - f_low_comp i) := by
          have hsum_eq : ∑ i : Fin n, (f_comp i x - f_low_comp i) =
              (∑ i : Fin n, f_comp i x) - (n : ℝ) * f_low +
                ∑ i : Fin n, (f_low - f_low_comp i) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
          rw [hsum_eq]
          field_simp [hnR]

/-- **Khaled–Richtárik ABC variance inequality (sum form, valid for all `n : ℕ`).** -/
theorem sum_norm_gradient_sub_avg_sq_le {n : ℕ} {L f_low : ℝ}
    {f_comp : Fin n → E → ℝ} {f_low_comp : Fin n → ℝ}
    (hcomp : ∀ i : Fin n, HasLipschitzGrad L (f_comp i) (gradient (f_comp i)))
    (hlow : ∀ i : Fin n, ∀ y : E, f_low_comp i ≤ f_comp i y) (x : E) :
    ∑ i : Fin n, ‖gradient (f_comp i) x -
        gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f_comp j y) x‖ ^ 2 ≤
      2 * L * (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, f_comp i x) - f_low) +
        2 * L * ∑ i : Fin n, (f_low - f_low_comp i) := by
  have h := sum_norm_gradient_sub_avg_sq_add_le (f_low := f_low) hcomp hlow x
  have hnn : 0 ≤ (n : ℝ) *
      ‖gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f_comp j y) x‖ ^ 2 := by positivity
  linarith

/-- **Khaled–Richtárik ABC variance inequality (average form, `0 < n`).**
The guard `0 < n` is necessary: at `n = 0`, totalized division yields `0 ≤ -2 * L * f_low`,
which fails whenever `0 < L` and `0 < f_low`. -/
theorem avg_norm_gradient_sub_avg_sq_le {n : ℕ} (hn : 0 < n) {L f_low : ℝ}
    {f_comp : Fin n → E → ℝ} {f_low_comp : Fin n → ℝ}
    (hcomp : ∀ i : Fin n, HasLipschitzGrad L (f_comp i) (gradient (f_comp i)))
    (hlow : ∀ i : Fin n, ∀ y : E, f_low_comp i ≤ f_comp i y) (x : E) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f_comp i) x -
        gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ j : Fin n, f_comp j y) x‖ ^ 2 ≤
      2 * L * ((n : ℝ)⁻¹ * (∑ i : Fin n, f_comp i x) - f_low) +
        (2 * L / n) * ∑ i : Fin n, (f_low - f_low_comp i) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hmul := mul_le_mul_of_nonneg_left
    (sum_norm_gradient_sub_avg_sq_le (f_low := f_low) hcomp hlow x) (inv_nonneg.2 hn_pos.le)
  exact hmul.trans_eq (by field_simp [hn_pos.ne'])

end SmoothFiniteSum

/-! ### Lipschitz Hessians and second-order Taylor calculus -/

section LipschitzHessian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Symmetry of `hessianOperator f x` when `f` is differentiable near `x` and `gradient f` is
differentiable at `x`. -/
theorem isSymmetric_hessianOperator_of_differentiableAt {f : E → ℝ} {x : E}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x) :
    (hessianOperator f x : E →ₗ[ℝ] E).IsSymmetric := by
  rw [← fderiv_gradient]
  exact isSymmetric_of_hasFDerivAt_gradient hf hg.hasFDerivAt

/-- Negation rule for `hessianOperator`. -/
theorem hessianOperator_neg (f : E → ℝ) (x : E) :
    hessianOperator (-f) x = -hessianOperator f x := by
  rw [← fderiv_gradient, ← fderiv_gradient,
    show gradient (-f) = -gradient f from funext fun _ ↦ gradient_neg, fderiv_neg]

/-- Scalar multiplication rule for `hessianOperator`. -/
theorem hessianOperator_const_mul (c : ℝ) {f : E → ℝ} {x : E}
    (hg : DifferentiableAt ℝ (gradient f) x) :
    hessianOperator (fun y ↦ c * f y) x = c • hessianOperator f x := by
  rw [← fderiv_gradient, ← fderiv_gradient]
  have heq : gradient (fun y ↦ c * f y) = fun y ↦ c • gradient f y := by
    ext y
    have hsm : (fun z ↦ c * f z) = c • f := by ext z; simp [smul_eq_mul]
    rw [hsm, gradient_const_smul]; simp
  rw [heq]
  exact (hg.hasFDerivAt.const_smul c).fderiv

/-- Additivity of `hessianOperator` over a finite sum of differentiable functions. -/
theorem hessianOperator_sum {ι : Type*} (s : Finset ι) (f_comp : ι → E → ℝ) {x : E}
    (hf : ∀ i ∈ s, Differentiable ℝ (f_comp i))
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (gradient (f_comp i)) x) :
    hessianOperator (fun y ↦ ∑ i ∈ s, f_comp i y) x =
      ∑ i ∈ s, hessianOperator (f_comp i) x := by
  rw [← fderiv_gradient]
  have heq : gradient (fun y ↦ ∑ i ∈ s, f_comp i y) = fun y ↦ ∑ i ∈ s, gradient (f_comp i) y :=
    funext fun y ↦ gradient_sum s f_comp (fun i hi ↦ hf i hi y)
  rw [heq, (HasFDerivAt.fun_sum fun i hi ↦ (hg i hi).hasFDerivAt).fderiv]
  exact Finset.sum_congr rfl fun i _ ↦ fderiv_gradient (f_comp i) x

/-- Hessian operator of the uniform finite-sum average `(n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y`. -/
theorem hessianOperator_avg_eq {n : ℕ} (f_comp : Fin n → E → ℝ) {x : E}
    (hf : ∀ i : Fin n, Differentiable ℝ (f_comp i))
    (hg : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f_comp i)) x) :
    hessianOperator (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, hessianOperator (f_comp i) x := by
  have hsum_diff : DifferentiableAt ℝ (gradient (fun y ↦ ∑ i : Fin n, f_comp i y)) x := by
    have heq : gradient (fun y ↦ ∑ i : Fin n, f_comp i y) =
        fun y ↦ ∑ i : Fin n, gradient (f_comp i) y :=
      funext fun y ↦ gradient_sum Finset.univ f_comp (fun i _ ↦ hf i y)
    rw [heq]
    exact DifferentiableAt.fun_sum fun i _ ↦ hg i
  rw [hessianOperator_const_mul (n : ℝ)⁻¹ hsum_diff,
    hessianOperator_sum Finset.univ f_comp (fun i _ ↦ hf i) (fun i _ ↦ hg i)]

/-- Operator-norm bound on `hessianOperator f x` for any `L`-smooth function `f`. -/
theorem HasLipschitzGrad.norm_hessianOperator_le {L : ℝ} {f : E → ℝ} {g : E → E}
    (h : HasLipschitzGrad L f g) (x : E) : ‖hessianOperator f x‖ ≤ L := by
  rw [← fderiv_gradient]
  refine norm_fderiv_le_of_lip' ℝ h.nonneg (Eventually.of_forall fun y ↦ ?_)
  rw [HasLipschitzGrad.gradient_eq h y, HasLipschitzGrad.gradient_eq h x]
  exact h.lipschitz y x

/-- Global `ρ`-Lipschitz Hessian predicate on a real Hilbert space: `0 ≤ ρ`, `f` and
`gradient f` are everywhere differentiable, and `hessianOperator f` is `ρ`-Lipschitz. -/
@[expose] def HasLipschitzHessian (ρ : ℝ) (f : E → ℝ) : Prop :=
  0 ≤ ρ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
    ∀ x y : E, ‖hessianOperator f x - hessianOperator f y‖ ≤ ρ * ‖x - y‖

/-- Defining condition for `PaperLib.Optimization.HasLipschitzHessian`. -/
theorem hasLipschitzHessian_def (ρ : ℝ) (f : E → ℝ) :
    HasLipschitzHessian ρ f =
      (0 ≤ ρ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
        ∀ x y : E, ‖hessianOperator f x - hessianOperator f y‖ ≤ ρ * ‖x - y‖) := rfl

/-- Characterization of `PaperLib.Optimization.HasLipschitzHessian` in terms of
`hessianOperator`. -/
@[grind =]
theorem hasLipschitzHessian_iff {ρ : ℝ} {f : E → ℝ} :
    HasLipschitzHessian ρ f ↔
      0 ≤ ρ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
        ∀ x y : E, ‖hessianOperator f x - hessianOperator f y‖ ≤ ρ * ‖x - y‖ := Iff.rfl

/-- Characterization of `PaperLib.Optimization.HasLipschitzHessian` in terms of
`fderiv ℝ (gradient f)`. -/
theorem hasLipschitzHessian_iff_fderiv {ρ : ℝ} {f : E → ℝ} :
    HasLipschitzHessian ρ f ↔
      0 ≤ ρ ∧ Differentiable ℝ f ∧ Differentiable ℝ (gradient f) ∧
        ∀ x y : E, ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ ρ * ‖x - y‖ := by
  simp only [hasLipschitzHessian_iff, fderiv_gradient]

namespace HasLipschitzHessian

/-- Nonnegativity of `ρ`. -/
theorem nonneg {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) : 0 ≤ ρ := h.1

/-- Global Fréchet differentiability of `f`. -/
theorem differentiable {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) :
    Differentiable ℝ f := h.2.1

/-- Global Fréchet differentiability of `gradient f`. -/
theorem differentiable_gradient {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) :
    Differentiable ℝ (gradient f) := h.2.2.1

/-- Global `ρ`-Lipschitzness of `hessianOperator f`. -/
theorem lipschitz_hessian {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) (x y : E) :
    ‖hessianOperator f x - hessianOperator f y‖ ≤ ρ * ‖x - y‖ := h.2.2.2 x y

/-- Global `ρ`-Lipschitzness of `fderiv ℝ (gradient f)`. -/
theorem lipschitz_fderiv_gradient {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) (x y : E) :
    ‖fderiv ℝ (gradient f) x - fderiv ℝ (gradient f) y‖ ≤ ρ * ‖x - y‖ := by
  simpa only [fderiv_gradient] using h.lipschitz_hessian x y

/-- Monotonicity of `HasLipschitzHessian` in the constant `ρ ≤ ρ'`. -/
theorem mono {ρ ρ' : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) (hρ : ρ ≤ ρ') :
    HasLipschitzHessian ρ' f :=
  ⟨h.nonneg.trans hρ, h.differentiable, h.differentiable_gradient, fun x y ↦
    (h.lipschitz_hessian x y).trans (mul_le_mul_of_nonneg_right hρ (norm_nonneg _))⟩

/-- Continuity of the Hessian operator field `hessianOperator f`. -/
theorem continuous_hessian {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) :
    Continuous (hessianOperator f) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal ρ) fun x y ↦ by
    simpa [dist_eq_norm, Real.coe_toNNReal ρ h.nonneg] using h.lipschitz_hessian x y).continuous

/-- Symmetry of the Hessian operator at every point `x`. -/
theorem isSymmetric_hessian {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) (x : E) :
    (hessianOperator f x : E →ₗ[ℝ] E).IsSymmetric :=
  isSymmetric_hessianOperator_of_differentiableAt
    (Eventually.of_forall fun y ↦ h.differentiable y) (h.differentiable_gradient x)

/-- Negating a function preserves `HasLipschitzHessian ρ`. -/
theorem neg {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) :
    HasLipschitzHessian ρ (-f) := by
  refine ⟨h.nonneg, h.differentiable.neg, ?_, fun x y ↦ ?_⟩
  · rw [show gradient (-f) = -gradient f from funext fun _ ↦ gradient_neg]
    exact h.differentiable_gradient.neg
  · simp only [hessianOperator_neg, neg_sub_neg, norm_sub_rev]
    exact h.lipschitz_hessian x y

/-- **Integral representation of gradient increments:**
`gradient f y - gradient f x = ∫ t in (0 : ℝ)..1, hessianOperator f (x + t • (y - x)) (y - x)`. -/
theorem gradient_sub_eq_integral_hessian {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f)
    (x y : E) :
    gradient f y - gradient f x =
      ∫ t in (0 : ℝ)..1, hessianOperator f (x + t • (y - x)) (y - x) := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ gradient f (γ s)) (hessianOperator f (γ t) (y - x)) t := fun t _ ↦ by
    simpa only [Function.comp_def, fderiv_gradient] using
      (h.differentiable_gradient (γ t)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_seg x y t)
  have hint : IntervalIntegrable (fun t : ℝ ↦ hessianOperator f (γ t) (y - x)) volume 0 1 :=
    ((h.continuous_hessian.comp (by fun_prop)).clm_apply continuous_const).intervalIntegrable 0 1
  simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm

/-- **Quadratic gradient Taylor error bound:**
`‖gradient f y - gradient f x - hessianOperator f x (y - x)‖ ≤ ρ / 2 * ‖y - x‖ ^ 2`. -/
theorem norm_gradient_sub_sub_hessian_le {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f)
    (x y : E) :
    ‖gradient f y - gradient f x - hessianOperator f x (y - x)‖ ≤ ρ / 2 * ‖y - x‖ ^ 2 := by
  have hint₁ : IntervalIntegrable
      (fun t : ℝ ↦ hessianOperator f (x + t • (y - x)) (y - x)) volume 0 1 :=
    ((h.continuous_hessian.comp (by fun_prop)).clm_apply continuous_const).intervalIntegrable 0 1
  have hdiff : gradient f y - gradient f x - hessianOperator f x (y - x) =
      ∫ t in (0 : ℝ)..1, (hessianOperator f (x + t • (y - x)) - hessianOperator f x) (y - x) := by
    rw [h.gradient_sub_eq_integral_hessian x y]
    conv_lhs => rw [show hessianOperator f x (y - x) =
      ∫ _t in (0 : ℝ)..1, hessianOperator f x (y - x) by simp]
    rw [← intervalIntegral.integral_sub hint₁ intervalIntegrable_const]
    simp only [sub_apply]
  rw [hdiff]
  have hle : ‖∫ t in (0 : ℝ)..1,
      (hessianOperator f (x + t • (y - x)) - hessianOperator f x) (y - x)‖ ≤
      ∫ t in (0 : ℝ)..1, ρ * t * ‖y - x‖ ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ ρ * t * ‖y - x‖ ^ 2).intervalIntegrable 0 1)
    filter_upwards with t ht
    calc ‖(hessianOperator f (x + t • (y - x)) - hessianOperator f x) (y - x)‖
        ≤ ‖hessianOperator f (x + t • (y - x)) - hessianOperator f x‖ * ‖y - x‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (ρ * ‖(x + t • (y - x)) - x‖) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right (h.lipschitz_hessian _ x) (norm_nonneg _)
      _ = ρ * t * ‖y - x‖ ^ 2 := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]; ring
  refine hle.trans_eq ?_
  calc ∫ t in (0 : ℝ)..1, ρ * t * ‖y - x‖ ^ 2
      = (ρ * ‖y - x‖ ^ 2) * ∫ t in (0 : ℝ)..1, t := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    _ = ρ / 2 * ‖y - x‖ ^ 2 := by rw [integral_id]; ring

/-- **Cubic function-value Taylor error bound:**
`|f y - f x - ⟪gradient f x, y - x⟫ - (1 / 2) * ⟪hessianOperator f x (y - x), y - x⟫|`
is at most `ρ / 6 * ‖y - x‖ ^ 3`. -/
theorem abs_sub_sub_inner_sub_half_hessian_le {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f)
    (x y : E) :
    |f y - f x - ⟪gradient f x, y - x⟫ -
        (1 / 2) * ⟪hessianOperator f x (y - x), y - x⟫| ≤
      ρ / 6 * ‖y - x‖ ^ 3 := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  have hf_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ f (γ s)) ⟪gradient f (γ t), y - x⟫ t := fun t _ ↦ by
    have hg : HasFDerivAt f (innerSL ℝ (gradient f (γ t))) (γ t) :=
      (hasGradientAt_iff_hasFDerivAt.1 (h.differentiable (γ t)).hasGradientAt).congr_fderiv
        (by ext v; simp)
    simpa [Function.comp_def] using hg.comp_hasDerivAt t (hasDerivAt_seg x y t)
  have hint_f : IntervalIntegrable (fun t : ℝ ↦ ⟪gradient f (γ t), y - x⟫) volume 0 1 :=
    ((h.differentiable_gradient.continuous.comp (by fun_prop)).inner
      continuous_const).intervalIntegrable 0 1
  have hftc : f y - f x = ∫ t in (0 : ℝ)..1, ⟪gradient f (γ t), y - x⟫ := by
    simpa [γ] using (intervalIntegral.integral_eq_sub_of_hasDerivAt hf_deriv hint_f).symm
  have h2 : (1 / 2) * ⟪hessianOperator f x (y - x), y - x⟫ =
      ∫ t in (0 : ℝ)..1, t * ⟪hessianOperator f x (y - x), y - x⟫ := by
    rw [intervalIntegral.integral_mul_const, integral_id]; norm_num
  have hint_t : IntervalIntegrable
      (fun t : ℝ ↦ t * ⟪hessianOperator f x (y - x), y - x⟫) volume 0 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ t * _).intervalIntegrable 0 1
  have hrem : f y - f x - ⟪gradient f x, y - x⟫ -
      (1 / 2) * ⟪hessianOperator f x (y - x), y - x⟫ =
      ∫ t in (0 : ℝ)..1,
        ⟪gradient f (γ t) - gradient f x - hessianOperator f x (t • (y - x)), y - x⟫ := by
    rw [hftc]
    conv_lhs =>
      rw [show ⟪gradient f x, y - x⟫ = ∫ _t in (0 : ℝ)..1, ⟪gradient f x, y - x⟫ by simp, h2]
    rw [← intervalIntegral.integral_sub hint_f intervalIntegrable_const,
      ← intervalIntegral.integral_sub (hint_f.sub intervalIntegrable_const) hint_t]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [map_smul, inner_sub_left, inner_sub_left, real_inner_smul_left]
  rw [hrem, ← Real.norm_eq_abs]
  have hle : ‖∫ t in (0 : ℝ)..1,
      ⟪gradient f (γ t) - gradient f x - hessianOperator f x (t • (y - x)), y - x⟫‖ ≤
      ∫ t in (0 : ℝ)..1, ρ / 2 * t ^ 2 * ‖y - x‖ ^ 3 := by
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_
      ((by fun_prop : Continuous fun t : ℝ ↦ ρ / 2 * t ^ 2 * ‖y - x‖ ^ 3).intervalIntegrable 0 1)
    filter_upwards with t ht
    rw [Real.norm_eq_abs]
    have hq := h.norm_gradient_sub_sub_hessian_le x (γ t)
    rw [show γ t - x = t • (y - x) from add_sub_cancel_left x _, norm_smul,
      Real.norm_of_nonneg ht.1.le, mul_pow] at hq
    calc |⟪gradient f (γ t) - gradient f x - hessianOperator f x (t • (y - x)), y - x⟫|
        ≤ ‖gradient f (γ t) - gradient f x - hessianOperator f x (t • (y - x))‖ *
            ‖y - x‖ := abs_real_inner_le_norm _ _
      _ ≤ (ρ / 2 * (t ^ 2 * ‖y - x‖ ^ 2)) * ‖y - x‖ :=
          mul_le_mul_of_nonneg_right hq (norm_nonneg _)
      _ = ρ / 2 * t ^ 2 * ‖y - x‖ ^ 3 := by ring
  refine hle.trans_eq ?_
  calc ∫ t in (0 : ℝ)..1, ρ / 2 * t ^ 2 * ‖y - x‖ ^ 3
      = (ρ / 2 * ‖y - x‖ ^ 3) * ∫ t in (0 : ℝ)..1, t ^ 2 := by
        rw [← intervalIntegral.integral_const_mul]; congr 1; ext t; ring
    _ = ρ / 6 * ‖y - x‖ ^ 3 := by rw [integral_pow]; ring

/-- Cubic Taylor upper bound for a function with a `ρ`-Lipschitz Hessian. -/
theorem apply_le_add_inner_add_half_hessian_add_cubic {ρ : ℝ} {f : E → ℝ}
    (h : HasLipschitzHessian ρ f) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫ +
      (1 / 2) * ⟪hessianOperator f x (y - x), y - x⟫ + ρ / 6 * ‖y - x‖ ^ 3 := by
  linarith [(abs_le.1 (h.abs_sub_sub_inner_sub_half_hessian_le x y)).2]

/-- Cubic Taylor lower bound for a function with a `ρ`-Lipschitz Hessian. -/
theorem sub_cubic_le_apply {ρ : ℝ} {f : E → ℝ} (h : HasLipschitzHessian ρ f) (x y : E) :
    f x + ⟪gradient f x, y - x⟫ +
      (1 / 2) * ⟪hessianOperator f x (y - x), y - x⟫ - ρ / 6 * ‖y - x‖ ^ 3 ≤ f y := by
  linarith [(abs_le.1 (h.abs_sub_sub_inner_sub_half_hessian_le x y)).1]

end HasLipschitzHessian

/-- Uniform finite-sum averages preserve `ρ`-Lipschitz Hessians for all `n : ℕ` (with `0 ≤ ρ`
guarding the vacuous `n = 0` case). -/
theorem hasLipschitzHessian_avg {n : ℕ} {ρ : ℝ} {f_comp : Fin n → E → ℝ} (hρ : 0 ≤ ρ)
    (hcomp : ∀ i : Fin n, HasLipschitzHessian ρ (f_comp i)) :
    HasLipschitzHessian ρ (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y) := by
  have hdiff : ∀ i : Fin n, Differentiable ℝ (f_comp i) := fun i ↦ (hcomp i).differentiable
  have hgdiff : ∀ i : Fin n, Differentiable ℝ (gradient (f_comp i)) :=
    fun i ↦ (hcomp i).differentiable_gradient
  refine ⟨hρ, fun x ↦ (DifferentiableAt.fun_sum fun i _ ↦ hdiff i x).const_mul (n : ℝ)⁻¹,
    ?_, fun x y ↦ ?_⟩
  · rw [show gradient (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y) =
        fun y ↦ (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (f_comp i) y from
      funext fun y ↦ gradient_avg f_comp (fun i ↦ hdiff i y)]
    exact fun x ↦ (DifferentiableAt.fun_sum fun i _ ↦ hgdiff i x).const_smul (n : ℝ)⁻¹
  · rw [hessianOperator_avg_eq f_comp hdiff (fun i ↦ hgdiff i x),
      hessianOperator_avg_eq f_comp hdiff (fun i ↦ hgdiff i y),
      ← smul_sub, ← Finset.sum_sub_distrib]
    exact norm_inv_nat_smul_sum_le (mul_nonneg hρ (norm_nonneg _))
      (fun i ↦ (hcomp i).lipschitz_hessian x y)

end LipschitzHessian

/-! ### Second-order stationary points, strict saddles, spectral extraction, and cubic gap -/

section Stationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- An `(ε, √(ρ ε))`-approximate second-order stationary point of `f`:
`‖gradient f x‖ ≤ ε` and `-√(ρ ε) * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫` for all `v : E`. -/
@[expose] def IsSecondOrderStationary (f : E → ℝ) (ρ ε : ℝ) (x : E) : Prop :=
  ‖gradient f x‖ ≤ ε ∧ ∀ v : E, -Real.sqrt (ρ * ε) * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫

/-- Defining condition for `PaperLib.Optimization.IsSecondOrderStationary`. -/
theorem isSecondOrderStationary_def (f : E → ℝ) (ρ ε : ℝ) (x : E) :
    IsSecondOrderStationary f ρ ε x = (‖gradient f x‖ ≤ ε ∧
      ∀ v : E, -Real.sqrt (ρ * ε) * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫) := rfl

/-- Characterization of `PaperLib.Optimization.IsSecondOrderStationary`. -/
@[grind =]
theorem isSecondOrderStationary_iff {f : E → ℝ} {ρ ε : ℝ} {x : E} :
    IsSecondOrderStationary f ρ ε x ↔ ‖gradient f x‖ ≤ ε ∧
      ∀ v : E, -Real.sqrt (ρ * ε) * ‖v‖ ^ 2 ≤ ⟪hessianOperator f x v, v⟫ := Iff.rfl

/-- An `(ε, √(ρ ε))`-strict saddle point of `f`: `‖gradient f x‖ ≤ ε` and there exists a unit
direction `v` with `⟪hessianOperator f x v, v⟫ < -√(ρ ε)`. -/
@[expose] def IsStrictSaddlePoint (f : E → ℝ) (ρ ε : ℝ) (x : E) : Prop :=
  ‖gradient f x‖ ≤ ε ∧ ∃ v : E, ‖v‖ = 1 ∧ ⟪hessianOperator f x v, v⟫ < -Real.sqrt (ρ * ε)

/-- Defining condition for `PaperLib.Optimization.IsStrictSaddlePoint`. -/
theorem isStrictSaddlePoint_def (f : E → ℝ) (ρ ε : ℝ) (x : E) :
    IsStrictSaddlePoint f ρ ε x = (‖gradient f x‖ ≤ ε ∧
      ∃ v : E, ‖v‖ = 1 ∧ ⟪hessianOperator f x v, v⟫ < -Real.sqrt (ρ * ε)) := rfl

/-- Characterization of `PaperLib.Optimization.IsStrictSaddlePoint`. -/
@[grind =]
theorem isStrictSaddlePoint_iff {f : E → ℝ} {ρ ε : ℝ} {x : E} :
    IsStrictSaddlePoint f ρ ε x ↔ ‖gradient f x‖ ≤ ε ∧
      ∃ v : E, ‖v‖ = 1 ∧ ⟪hessianOperator f x v, v⟫ < -Real.sqrt (ρ * ε) := Iff.rfl

/-- Equivalent unit-sphere characterization of `IsSecondOrderStationary`. -/
theorem isSecondOrderStationary_iff_unit {f : E → ℝ} {ρ ε : ℝ} {x : E} :
    IsSecondOrderStationary f ρ ε x ↔ ‖gradient f x‖ ≤ ε ∧
      ∀ v : E, ‖v‖ = 1 → -Real.sqrt (ρ * ε) ≤ ⟪hessianOperator f x v, v⟫ := by
  refine ⟨fun ⟨hg, hc⟩ ↦ ⟨hg, fun v hv ↦ by simpa [hv] using hc v⟩, fun ⟨hg, hu⟩ ↦ ⟨hg, fun v ↦ ?_⟩⟩
  by_cases hv : v = 0
  · simp [hv]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hnorm : ‖‖v‖⁻¹ • v‖ = 1 := by
      simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hvn.le), inv_mul_cancel₀ hvn.ne']
    have hle := hu (‖v‖⁻¹ • v) hnorm
    simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hle
    exact (mul_le_mul_of_nonneg_right hle (sq_nonneg ‖v‖)).trans_eq (by field_simp [hvn.ne'])

/-- Disjointness: a strict saddle point cannot be second-order stationary. -/
theorem not_isSecondOrderStationary_of_isStrictSaddlePoint {f : E → ℝ} {ρ ε : ℝ} {x : E}
    (hs : IsStrictSaddlePoint f ρ ε x) : ¬ IsSecondOrderStationary f ρ ε x := by
  rintro ⟨_, hcurv⟩
  obtain ⟨_, v, hv, hlt⟩ := hs
  have hge := hcurv v; rw [hv, one_pow, mul_one] at hge; linarith

/-- Dichotomy: every point with `‖gradient f x‖ ≤ ε` is either second-order stationary or a
strict saddle point. -/
theorem norm_grad_le_imp_isSecondOrderStationary_or_isStrictSaddlePoint {f : E → ℝ} {ρ ε : ℝ}
    {x : E} (hg : ‖gradient f x‖ ≤ ε) :
    IsSecondOrderStationary f ρ ε x ∨ IsStrictSaddlePoint f ρ ε x := by
  by_cases h : ∀ v : E, ‖v‖ = 1 → -Real.sqrt (ρ * ε) ≤ ⟪hessianOperator f x v, v⟫
  · exact Or.inl (isSecondOrderStationary_iff_unit.2 ⟨hg, h⟩)
  · push Not at h; exact Or.inr ⟨hg, h⟩

/-- Under `‖gradient f x‖ ≤ ε`, second-order stationarity is equivalent to failing to be a strict
saddle point. -/
theorem isSecondOrderStationary_iff_not_isStrictSaddlePoint {f : E → ℝ} {ρ ε : ℝ} {x : E}
    (hg : ‖gradient f x‖ ≤ ε) :
    IsSecondOrderStationary f ρ ε x ↔ ¬ IsStrictSaddlePoint f ρ ε x :=
  ⟨fun h hs ↦ not_isSecondOrderStationary_of_isStrictSaddlePoint hs h,
    fun hns ↦ (norm_grad_le_imp_isSecondOrderStationary_or_isStrictSaddlePoint hg).resolve_right
      hns⟩

/-- **Negative-curvature cubic function-value gap** (valid in arbitrary real Hilbert spaces):
if `f` has `ρ`-Lipschitz Hessian (`0 < ρ`), is bounded below by `f_low`, and has unit vector `v`
with `⟪hessianOperator f x v, v⟫ < -μ` (`0 < μ`), then `2 / 3 * (μ ^ 3 / ρ ^ 2) < f x - f_low`. -/
theorem HasLipschitzHessian.cubic_gap_of_inner_lt {ρ f_low μ : ℝ} {f : E → ℝ} {x v : E}
    (h : HasLipschitzHessian ρ f) (hρ : 0 < ρ) (hlow : ∀ y : E, f_low ≤ f y)
    (hv : ‖v‖ = 1) (hμ : 0 < μ) (hlt : ⟪hessianOperator f x v, v⟫ < -μ) :
    (2 / 3) * (μ ^ 3 / ρ ^ 2) < f x - f_low := by
  set w : E := if ⟪gradient f x, v⟫ ≤ 0 then v else -v
  have hw_norm : ‖w‖ = 1 := by dsimp only [w]; split_ifs <;> simp [hv]
  have hw_grad : ⟪gradient f x, w⟫ ≤ 0 := by
    dsimp only [w]; split_ifs with hgv
    · exact hgv
    · rw [inner_neg_right]; linarith
  have hw_hess : ⟪hessianOperator f x w, w⟫ < -μ := by
    dsimp only [w]; split_ifs
    · exact hlt
    · simpa [map_neg, inner_neg_left, inner_neg_right] using hlt
  set t : ℝ := 2 * μ / ρ
  have ht_pos : 0 < t := by positivity
  have hcub := h.apply_le_add_inner_add_half_hessian_add_cubic x (x + t • w)
  rw [add_sub_cancel_left, real_inner_smul_right, map_smul, real_inner_smul_left,
    real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le, hw_norm, mul_one] at hcub
  have hterm1 : t * ⟪gradient f x, w⟫ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht_pos.le hw_grad
  have hterm2 : (1 / 2) * (t * (t * ⟪hessianOperator f x w, w⟫)) <
      (1 / 2) * (t * (t * (-μ))) := by nlinarith [show 0 < (1 / 2) * (t * t) by positivity]
  have halg : (1 / 2) * (t * (t * (-μ))) + ρ / 6 * t ^ 3 = -((2 / 3) * (μ ^ 3 / ρ ^ 2)) := by
    dsimp only [t]; field_simp [hρ.ne']; ring
  linarith [hlow (x + t • w)]

/-- **Strict-saddle cubic function-value gap:** if `f` has `ρ`-Lipschitz Hessian (`0 < ρ`),
`0 < ε`, is globally bounded below by `f_low`, and `x` is a strict saddle point, then
`(2 / 3) * (ε ^ ((3 : ℝ) / 2) / Real.sqrt ρ) < f x - f_low`. -/
theorem HasLipschitzHessian.strictSaddle_gap_lt {ρ ε f_low : ℝ} {f : E → ℝ} {x : E}
    (h : HasLipschitzHessian ρ f) (hρ : 0 < ρ) (hε : 0 < ε) (hlow : ∀ y : E, f_low ≤ f y)
    (hs : IsStrictSaddlePoint f ρ ε x) :
    (2 / 3) * (ε ^ ((3 : ℝ) / 2) / Real.sqrt ρ) < f x - f_low := by
  obtain ⟨_, v, hv, hlt⟩ := hs
  have hgap := h.cubic_gap_of_inner_lt hρ hlow hv (Real.sqrt_pos.2 (mul_pos hρ hε)) hlt
  have hpow : (Real.sqrt (ρ * ε)) ^ 3 / ρ ^ 2 = ε ^ ((3 : ℝ) / 2) / Real.sqrt ρ := by
    have hsq_re : Real.sqrt (ρ * ε) ^ 2 = ρ * ε := Real.sq_sqrt (mul_pos hρ hε).le
    have hsr : Real.sqrt ρ ≠ 0 := (Real.sqrt_pos.2 hρ).ne'
    have hrpow : ε ^ ((3 : ℝ) / 2) = ε * Real.sqrt ε := by
      rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hε, Real.rpow_one,
        ← Real.sqrt_eq_rpow]
    have hdiv : Real.sqrt ρ / ρ = (Real.sqrt ρ)⁻¹ := by
      rw [div_eq_iff hρ.ne', mul_comm, ← div_eq_mul_inv, eq_div_iff hsr, Real.mul_self_sqrt hρ.le]
    calc (Real.sqrt (ρ * ε)) ^ 3 / ρ ^ 2
        = (Real.sqrt (ρ * ε) ^ 2 * Real.sqrt (ρ * ε)) / ρ ^ 2 := by ring
      _ = ((ρ * ε) * (Real.sqrt ρ * Real.sqrt ε)) / ρ ^ 2 := by
          rw [hsq_re, Real.sqrt_mul hρ.le ε]
      _ = (ε * Real.sqrt ε) * (Real.sqrt ρ / ρ) := by field_simp [hρ.ne']
      _ = (ε * Real.sqrt ε) / Real.sqrt ρ := by rw [hdiv, div_eq_mul_inv]
      _ = ε ^ ((3 : ℝ) / 2) / Real.sqrt ρ := by rw [hrpow]
  rwa [hpow] at hgap

end Stationarity

section FiniteDimSpectral

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite-dimensional spectral extraction at a strict saddle point.**
If `E` is finite-dimensional, `f` has `ρ`-Lipschitz Hessian, and `x` is a strict saddle point of
`f`, then there exist a unit eigenvector `v` of `hessianOperator f x` and `ζ > √(ρ ε)` such that
`hessianOperator f x v = (-ζ) • v` and `∀ u, -ζ * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫`. -/
theorem HasLipschitzHessian.exists_min_eigenvector_of_isStrictSaddlePoint {ρ ε : ℝ} {f : E → ℝ}
    {x : E} (h : HasLipschitzHessian ρ f) (hs : IsStrictSaddlePoint f ρ ε x) :
    ∃ (v : E) (ζ : ℝ), ‖v‖ = 1 ∧ Real.sqrt (ρ * ε) < ζ ∧
      hessianOperator f x v = (-ζ) • v ∧
      ∀ u : E, -ζ * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫ := by
  obtain ⟨_, w, hw_norm, hw_lt⟩ := hs
  have hnt : Nontrivial E := ⟨⟨w, 0, fun h0 ↦ by simp [h0] at hw_norm⟩⟩
  set n : ℕ := Module.finrank ℝ E
  have hn : Module.finrank ℝ E = n := rfl
  have hsym : (hessianOperator f x : E →ₗ[ℝ] E).IsSymmetric := h.isSymmetric_hessian x
  let ev : Fin n → ℝ := hsym.eigenvalues hn
  let b : OrthonormalBasis (Fin n) ℝ E := hsym.eigenvectorBasis hn
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, Module.finrank_pos⟩, Finset.mem_univ _⟩
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image Finset.univ ev hne
  have hbound : ∀ u : E, ev i₀ * ‖u‖ ^ 2 ≤ ⟪hessianOperator f x u, u⟫ := by
    intro u
    have hquad : ⟪hessianOperator f x u, u⟫ = ∑ i : Fin n, ev i * (b.repr u i) ^ 2 := by
      rw [← b.repr.inner_map_map, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have happ := hsym.eigenvectorBasis_apply_self_apply hn u i
      change b.repr (hessianOperator f x u) i = ev i * b.repr u i at happ
      rw [RCLike.inner_apply, conj_trivial, happ]; ring
    have hnorm : ‖u‖ ^ 2 = ∑ i : Fin n, (b.repr u i) ^ 2 := by
      rw [← b.repr.norm_map u, PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (hi₀ i (Finset.mem_univ i)) (sq_nonneg _)
  refine ⟨b i₀, -ev i₀, b.orthonormal.1 i₀, ?_,
    by rw [neg_neg]; exact hsym.apply_eigenvectorBasis hn i₀,
    fun u ↦ by rw [neg_neg]; exact hbound u⟩
  have hw_ev := hbound w; rw [hw_norm, one_pow, mul_one] at hw_ev; linarith

end FiniteDimSpectral

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient of `x ↦ ‖x‖ ^ 2 / 2` is `id`. -/
theorem gradient_half_norm_sq (x : E) : gradient (fun y : E ↦ ‖y‖ ^ 2 / 2) x = x := by
  have heq : (fun y : E ↦ ‖y‖ ^ 2 / 2) = fun y : E ↦ (1 : ℝ) / 2 * ‖y‖ ^ 2 + 0 := by ext y; ring
  rw [heq, gradient_mul_norm_sq_add 1 0 x, one_smul]

/-- Hessian operator of `x ↦ ‖x‖ ^ 2 / 2` is the identity operator. -/
theorem hessianOperator_half_norm_sq (x : E) :
    hessianOperator (fun y : E ↦ ‖y‖ ^ 2 / 2) x = ContinuousLinearMap.id ℝ E := by
  rw [← fderiv_gradient, show gradient (fun y : E ↦ ‖y‖ ^ 2 / 2) = id from
    funext gradient_half_norm_sq, fderiv_id]

/-- Positive quadratic `x ↦ ‖x‖ ^ 2 / 2` has `0`-Lipschitz (constant) Hessian. -/
theorem hasLipschitzHessian_half_norm_sq : HasLipschitzHessian 0 (fun x : E ↦ ‖x‖ ^ 2 / 2) :=
  ⟨le_rfl, HasLipschitzGrad.differentiable (hasLipschitzGrad_half_norm_sq (E := E)),
    by rw [show gradient (fun y : E ↦ ‖y‖ ^ 2 / 2) = id from funext gradient_half_norm_sq]
       exact differentiable_id,
    fun _ _ ↦ by simp [hessianOperator_half_norm_sq]⟩

/-- Positive witness: `0` is second-order stationary for `x ↦ ‖x‖ ^ 2 / 2` (`0 ≤ ε`). -/
theorem isSecondOrderStationary_half_norm_sq_zero {ρ ε : ℝ} (hε : 0 ≤ ε) :
    IsSecondOrderStationary (fun x : E ↦ ‖x‖ ^ 2 / 2) ρ ε 0 := by
  refine ⟨by simp [gradient_half_norm_sq, hε], fun v ↦ ?_⟩
  rw [hessianOperator_half_norm_sq, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq]
  nlinarith [Real.sqrt_nonneg (ρ * ε), sq_nonneg ‖v‖]

/-- Negative witness: `0` is never a strict saddle point of `x ↦ ‖x‖ ^ 2 / 2`. -/
theorem not_isStrictSaddlePoint_half_norm_sq_zero (ρ ε : ℝ) :
    ¬ IsStrictSaddlePoint (fun x : E ↦ ‖x‖ ^ 2 / 2) ρ ε 0 := by
  rintro ⟨_, v, hv, hlt⟩
  rw [hessianOperator_half_norm_sq, ContinuousLinearMap.id_apply, real_inner_self_eq_norm_sq,
    hv, one_pow] at hlt
  linarith [Real.sqrt_nonneg (ρ * ε)]

/-- Negative quadratic `x ↦ -(‖x‖ ^ 2 / 2)` has `0`-Lipschitz (constant) Hessian. -/
theorem hasLipschitzHessian_neg_half_norm_sq :
    HasLipschitzHessian 0 (fun x : E ↦ -(‖x‖ ^ 2 / 2)) :=
  (hasLipschitzHessian_half_norm_sq (E := E)).neg

/-- Active strict-saddle witness on any nontrivial Hilbert space (`0 ≤ ε`, `√(ρ ε) < 1`). -/
theorem isStrictSaddlePoint_neg_half_norm_sq_zero [Nontrivial E] {ρ ε : ℝ}
    (hε : 0 ≤ ε) (hlt : Real.sqrt (ρ * ε) < 1) :
    IsStrictSaddlePoint (fun x : E ↦ -(‖x‖ ^ 2 / 2)) ρ ε 0 := by
  change IsStrictSaddlePoint (-(fun x : E ↦ ‖x‖ ^ 2 / 2)) ρ ε 0
  obtain ⟨w, hw⟩ := exists_ne (0 : E)
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw
  have hu : ‖‖w‖⁻¹ • w‖ = 1 := by
    simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hwn.le), inv_mul_cancel₀ hwn.ne']
  refine ⟨by simp [gradient_neg, gradient_half_norm_sq, hε], ‖w‖⁻¹ • w, hu, ?_⟩
  rw [hessianOperator_neg, hessianOperator_half_norm_sq, neg_apply, ContinuousLinearMap.id_apply,
    inner_neg_left, real_inner_self_eq_norm_sq, hu, one_pow]
  linarith

/-- Negative witness: `0` is not second-order stationary for `x ↦ -(‖x‖ ^ 2 / 2)`. -/
theorem not_isSecondOrderStationary_neg_half_norm_sq_zero [Nontrivial E] {ρ ε : ℝ}
    (hε : 0 ≤ ε) (hlt : Real.sqrt (ρ * ε) < 1) :
    ¬ IsSecondOrderStationary (fun x : E ↦ -(‖x‖ ^ 2 / 2)) ρ ε 0 :=
  not_isSecondOrderStationary_of_isStrictSaddlePoint
    (isStrictSaddlePoint_neg_half_norm_sq_zero hε hlt)

private lemma gradient_cube_div_six (x : ℝ) : gradient (fun y : ℝ ↦ y ^ 3 / 6) x = x ^ 2 / 2 := by
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 3 / 6) (x ^ 2 / 2) x := by
    convert (hasDerivAt_pow 3 x).div_const 6 using 1; ring
  exact (hasGradientAt_iff_hasFDerivAt.2 (hd.hasFDerivAt.congr_fderiv (by ext; simp))).gradient

private lemma hessianOperator_cube_div_six (x : ℝ) :
    hessianOperator (fun y : ℝ ↦ y ^ 3 / 6) x = x • ContinuousLinearMap.id ℝ ℝ := by
  rw [← fderiv_gradient, show gradient (fun y : ℝ ↦ y ^ 3 / 6) = fun y : ℝ ↦ y ^ 2 / 2 from
    funext gradient_cube_div_six]
  have hd : HasDerivAt (fun y : ℝ ↦ y ^ 2 / 2) x x := by
    convert (hasDerivAt_pow 2 x).div_const 2 using 1; ring
  exact (hd.hasFDerivAt.congr_fderiv (by ext; simp)).fderiv

/-- Non-vacuous positive-`ρ` witness: `x ↦ x ^ 3 / 6` on `ℝ` has `1`-Lipschitz Hessian. -/
theorem hasLipschitzHessian_cube_div_six : HasLipschitzHessian 1 (fun x : ℝ ↦ x ^ 3 / 6) :=
  ⟨zero_le_one, fun x ↦ ((hasDerivAt_pow 3 x).div_const 6).differentiableAt,
    by rw [show gradient (fun y : ℝ ↦ y ^ 3 / 6) = fun y : ℝ ↦ y ^ 2 / 2 from
         funext gradient_cube_div_six]
       exact fun x ↦ ((hasDerivAt_pow 2 x).div_const 2).differentiableAt,
    fun x y ↦ by rw [hessianOperator_cube_div_six, hessianOperator_cube_div_six, ← sub_smul,
      norm_smul, ContinuousLinearMap.norm_id, mul_one, one_mul]⟩

/-- Sharpness witness: `x ↦ x ^ 3 / 6` on `ℝ` does not have `ρ`-Lipschitz Hessian for `ρ < 1`. -/
theorem not_hasLipschitzHessian_cube_div_six_of_lt {ρ : ℝ} (hρ : ρ < 1) :
    ¬ HasLipschitzHessian ρ (fun x : ℝ ↦ x ^ 3 / 6) := by
  intro h
  have hlip := h.lipschitz_hessian 1 0
  rw [hessianOperator_cube_div_six, hessianOperator_cube_div_six, ← sub_smul, sub_zero,
    one_smul, ContinuousLinearMap.norm_id, norm_one, mul_one] at hlip
  linarith

end Witnesses

end PaperLib.Optimization

end
