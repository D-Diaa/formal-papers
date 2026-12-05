module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Distributions.Gaussian.Rank

/-!
# Randomized Subspace Gradient Descent, Canonical Random Projections, and Span Lower Bounds

Smooth nonconvex convergence theory, exact projection-preservation laws on canonical discrete and
continuous random $m$-subspace distributions, and deterministic dimension-span lower bounds for
randomized subspace gradient descent under standard Lean axioms.

## Main definitions

- **Step & iteration**: `PaperLib.Optimization.subspaceGradStep`,
  `PaperLib.Optimization.subspaceGradIter`, `PaperLib.Optimization.finSubspaceSeq`.
- **Canonical random $m$-subspaces**: `PaperLib.Optimization.coordSubspace`,
  `PaperLib.Optimization.uniformCoordMeasure`, `PaperLib.Optimization.gaussianSubspace`,
  `PaperLib.Optimization.gaussianMatrixMeasure`.

## Main results

- **$L$-smooth subspace descent**: `PaperLib.Optimization.inner_starProjection_self`,
  `PaperLib.Optimization.apply_add_le_of_lipschitzWith_gradient`,
  `PaperLib.Optimization.subspaceGradStep_le`, `PaperLib.Optimization.subspaceGradStep_le_half`,
  `PaperLib.Optimization.norm_gradient_sq_le_two_mul_sub`.
- **Global stationarity rates**:
  `PaperLib.Optimization.mul_sum_norm_gradient_sq_subspaceGradIter_le`,
  `PaperLib.Optimization.avg_norm_gradient_sq_subspaceGradIter_le`,
  `PaperLib.Optimization.inf'_norm_gradient_sq_subspaceGradIter_le`,
  `PaperLib.Optimization.exists_norm_gradient_sq_subspaceGradIter_le`,
  `PaperLib.Optimization.integral_subspaceGradStep_le`,
  `PaperLib.Optimization.mul_sum_integral_norm_gradient_sq_le`,
  `PaperLib.Optimization.avg_integral_norm_gradient_sq_le`,
  `PaperLib.Optimization.integral_inf'_norm_gradient_sq_le`,
  `PaperLib.Optimization.integral_inf'_norm_gradient_sq_subspaceGradIter_pi_le`,
  `PaperLib.Optimization.integral_inf'_norm_gradient_sq_gaussianSubspace_le`,
  `PaperLib.Optimization.integral_inf'_norm_gradient_sq_coordSubspace_le`.
- **Canonical random $m$-subspace projection laws**:
  `PaperLib.Optimization.finrank_coordSubspace`,
  `PaperLib.Optimization.starProjection_coordSubspace_apply`,
  `PaperLib.Optimization.inv_choose_mul_sum_norm_starProjection_coordSubspace_sq`,
  `PaperLib.Optimization.integral_norm_starProjection_coordSubspace_sq`,
  `PaperLib.Optimization.sum_norm_starProjection_orthonormalBasis_sq`,
  `PaperLib.Optimization.ae_finrank_gaussianSubspace_eq`,
  `PaperLib.Optimization.measurable_starProjection_gaussianSubspace`,
  `PaperLib.Optimization.integral_norm_starProjection_gaussianSubspace_map_sq`,
  `PaperLib.Optimization.integral_norm_starProjection_gaussianSubspace_sq`.
- **Span lower bound & quadratic sharpness**:
  `PaperLib.Optimization.subspaceGradIter_sub_mem_biSup`,
  `PaperLib.Optimization.finrank_biSup_range_le`,
  `PaperLib.Optimization.exists_unit_forall_norm_gradient_subspaceGradIter_eq_one`,
  `PaperLib.Optimization.subspaceGradStep_half_norm_sq_one`,
  `PaperLib.Optimization.norm_gradient_subspaceGradStep_half_norm_sq_one`,
  `PaperLib.Optimization.integral_norm_gradient_sq_half_norm_sq_pi`,
  `PaperLib.Optimization.integral_norm_gradient_sq_half_norm_sq_gaussianSubspace`,
  `PaperLib.Optimization.integral_norm_gradient_sq_half_norm_sq_coordSubspace`.

## References

- Yu. Nesterov, *Efficiency of Coordinate Descent Methods on Huge-Scale Optimization Problems*,
  *SIAM J. Optim.* 22 (2012), no. 2, 341–362, doi:10.1137/100802001.
- Yu. Nesterov, *Introductory Lectures on Convex Optimization*, Applied Optimization 87,
  Springer, 2004, doi:10.1007/978-1-4419-8853-9.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped Gradient InnerProductSpace NNReal ENNReal

namespace PaperLib.Optimization

/-! ### 1. Subspace Gradient Step and Iteration -/
section SubspaceGradDefs
private lemma starProjection_congr_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {K₁ K₂ : Submodule ℝ E} [K₁.HasOrthogonalProjection] [K₂.HasOrthogonalProjection]
    (hK : K₁ = K₂) (v : E) : K₁.starProjection v = K₂.starProjection v := by subst hK; congr

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- One step of subspace gradient descent on `f : E → ℝ` along `S` with step size `α`. -/
noncomputable def subspaceGradStep (f : E → ℝ) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (α : ℝ) (x : E) : E := x - α • S.starProjection (∇ f x)

/-- Definitional unfolding of `subspaceGradStep` as an operator `E → E`. -/
theorem subspaceGradStep_def (f : E → ℝ) (S : Submodule ℝ E) [S.HasOrthogonalProjection] (α : ℝ) :
    subspaceGradStep f S α = fun x ↦ x - α • S.starProjection (∇ f x) := by rfl

/-- Definitional application equality for `subspaceGradStep`. -/
@[grind =] theorem subspaceGradStep_apply (f : E → ℝ) (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (α : ℝ) (x : E) :
    subspaceGradStep f S α x = x - α • S.starProjection (∇ f x) := by rfl

/-- A subspace gradient step with zero step size leaves `x` fixed. -/
theorem subspaceGradStep_zero_step (f : E → ℝ) (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (x : E) : subspaceGradStep f S 0 x = x := by simp [subspaceGradStep_apply]

/-- A subspace gradient step at a critical point `∇ f x = 0` leaves `x` fixed. -/
theorem subspaceGradStep_of_gradient_eq_zero {f : E → ℝ} (S : Submodule ℝ E)
    [S.HasOrthogonalProjection] (α : ℝ) {x : E} (hx : ∇ f x = 0) :
    subspaceGradStep f S α x = x := by simp [subspaceGradStep_apply, hx]

/-- A subspace gradient step along `⊥` leaves `x` fixed. -/
theorem subspaceGradStep_bot (f : E → ℝ) (α : ℝ) (x : E) :
    subspaceGradStep f (⊥ : Submodule ℝ E) α x = x := by simp [subspaceGradStep_apply]

/-- A subspace gradient step along `⊤` reduces to full gradient descent `x - α • ∇ f x`. -/
theorem subspaceGradStep_top (f : E → ℝ) (α : ℝ) (x : E) :
    subspaceGradStep f (⊤ : Submodule ℝ E) α x = x - α • ∇ f x := by
  simp [subspaceGradStep_apply, Submodule.starProjection_top]

/-- The displacement `subspaceGradStep f S α x - x` lies in `S`. -/
theorem subspaceGradStep_sub_mem (f : E → ℝ) (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    (α : ℝ) (x : E) : subspaceGradStep f S α x - x ∈ S := by
  rw [subspaceGradStep_apply, sub_sub_cancel_left]
  exact S.neg_mem (S.smul_mem α (S.starProjection_apply_mem (∇ f x)))

/-- Trajectory of subspace gradient descent starting at `x₀` driven by `S` and `α`. -/
noncomputable def subspaceGradIter (f : E → ℝ) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] (α : ℕ → ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => subspaceGradStep f (S k) (α k) (subspaceGradIter f S α x₀ k)

/-- Non-recursive characterization of `subspaceGradIter` via `Nat.rec`. -/
theorem subspaceGradIter_def (f : E → ℝ) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    subspaceGradIter f S α x₀ k = Nat.rec x₀ (fun j x ↦ subspaceGradStep f (S j) (α j) x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change subspaceGradStep f (S k) (α k) (subspaceGradIter f S α x₀ k) =
      subspaceGradStep f (S k) (α k) _; rw [ih]

@[simp, grind =] theorem subspaceGradIter_zero (f : E → ℝ) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] (α : ℕ → ℝ) (x₀ : E) :
    subspaceGradIter f S α x₀ 0 = x₀ := by rfl

@[simp, grind =] theorem subspaceGradIter_succ (f : E → ℝ) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] (α : ℕ → ℝ) (x₀ : E) (k : ℕ) :
    subspaceGradIter f S α x₀ (k + 1) =
      subspaceGradStep f (S k) (α k) (subspaceGradIter f S α x₀ k) := by rfl

/-- The `k`-th iterate of `subspaceGradIter` depends only on indices `j < k`. -/
theorem subspaceGradIter_congr_of_lt (f : E → ℝ) {S₁ S₂ : ℕ → Submodule ℝ E}
    [∀ j, (S₁ j).HasOrthogonalProjection] [∀ j, (S₂ j).HasOrthogonalProjection]
    {α₁ α₂ : ℕ → ℝ} (x₀ : E) {k : ℕ}
    (hS : ∀ j < k, S₁ j = S₂ j) (hα : ∀ j < k, α₁ j = α₂ j) :
    subspaceGradIter f S₁ α₁ x₀ k = subspaceGradIter f S₂ α₂ x₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hprev := ih (fun j hj ↦ hS j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hα j (Nat.lt_succ_of_lt hj))
    simp only [subspaceGradIter_succ, subspaceGradStep_apply, hprev, hα k (Nat.lt_succ_self k)]
    rw [starProjection_congr_eq (hS k (Nat.lt_succ_self k))]
end SubspaceGradDefs

section FinSubspaceSeq
variable {E Θ : Type*} [AddCommGroup E] [Module ℝ E]
/-- Extension of `θ : Fin T → Θ` via `subspaceOf` to `ℕ → Submodule ℝ E`, padding `k ≥ T` by `⊤`. -/
def finSubspaceSeq (subspaceOf : Θ → Submodule ℝ E) {T : ℕ} (θ : Fin T → Θ) (k : ℕ) :
    Submodule ℝ E := if hk : k < T then subspaceOf (θ ⟨k, hk⟩) else ⊤

/-- Definitional unfolding of `finSubspaceSeq`. -/
theorem finSubspaceSeq_def (subspaceOf : Θ → Submodule ℝ E) {T : ℕ} (θ : Fin T → Θ) (k : ℕ) :
    finSubspaceSeq subspaceOf θ k = if hk : k < T then subspaceOf (θ ⟨k, hk⟩) else ⊤ := by rfl

@[simp, grind =] theorem finSubspaceSeq_of_lt (subspaceOf : Θ → Submodule ℝ E) {T : ℕ}
    (θ : Fin T → Θ) {k : ℕ} (hk : k < T) : finSubspaceSeq subspaceOf θ k = subspaceOf (θ ⟨k, hk⟩) :=
  by simp [finSubspaceSeq_def, hk]

@[simp, grind =] theorem finSubspaceSeq_of_ge (subspaceOf : Θ → Submodule ℝ E) {T : ℕ}
    (θ : Fin T → Θ) {k : ℕ} (hk : T ≤ k) : finSubspaceSeq subspaceOf θ k = ⊤ := by
  simp [finSubspaceSeq_def, Nat.not_lt.mpr hk]
end FinSubspaceSeq

/-! ### 2. One-Step $L$-Smooth Subspace Descent Lemma -/
section SmoothDescent
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Inner product with orthogonal projection: `⟪v, S.starProjection v⟫_ℝ = ‖S.starProjection v‖^2`.
-/
theorem inner_starProjection_self (S : Submodule ℝ E) [S.HasOrthogonalProjection] (v : E) :
    ⟪v, S.starProjection v⟫_ℝ = ‖S.starProjection v‖ ^ 2 := by
  have horth := S.starProjection_inner_eq_zero v (S.starProjection v) (S.starProjection_apply_mem v)
  rw [inner_sub_left, sub_eq_zero] at horth; rw [horth, real_inner_self_eq_norm_sq]

variable [CompleteSpace E]

/-- Hilbert-space $L$-smooth descent inequality for differentiable `f` with `L`-Lipschitz `∇ f`. -/
theorem apply_add_le_of_lipschitzWith_gradient {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) (x d : E) :
    f (x + d) ≤ f x + ⟪∇ f x, d⟫_ℝ + (L : ℝ) / 2 * ‖d‖ ^ 2 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪∇ f (x + t • d), d⟫_ℝ t :=
    fun t ↦ by
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
        simpa using ((hasDerivAt_id t).smul_const d).const_add x
      have hcomp : HasDerivAt (fun s : ℝ ↦ f (x + s • d))
          ((InnerProductSpace.toDual ℝ E (∇ f (x + t • d))) d) t :=
        (hf (x + t • d)).hasGradientAt.hasFDerivAt.comp_hasDerivAt t hline
      have hval : (InnerProductSpace.toDual ℝ E (∇ f (x + t • d))) d = ⟪∇ f (x + t • d), d⟫_ℝ :=
        InnerProductSpace.toDual_apply_apply
      rwa [hval] at hcomp
  have hcont_grad : Continuous (∇ f) := hL.continuous
  have hcont : Continuous (fun t : ℝ ↦ ⟪∇ f (x + t • d), d⟫_ℝ) := by fun_prop
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ ⟪∇ f (x + t • d), d⟫_ℝ) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hint0 : IntervalIntegrable (fun _ : ℝ ↦ ⟪∇ f x, d⟫_ℝ) volume 0 1 := intervalIntegrable_const
  have hftc : ∫ t in (0 : ℝ)..1, ⟪∇ f (x + t • d), d⟫_ℝ = f (x + d) - f x := by
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint1
  have hdiff : f (x + d) - f x - ⟪∇ f x, d⟫_ℝ =
      ∫ t in (0 : ℝ)..1, ⟪∇ f (x + t • d) - ∇ f x, d⟫_ℝ := by
    have hsub := intervalIntegral.integral_sub hint1 hint0
    simp only [← inner_sub_left] at hsub; rw [hsub, hftc, intervalIntegral.integral_const]; simp
  have hmaj_int : IntervalIntegrable (fun t : ℝ ↦ ((L : ℝ) * ‖d‖ ^ 2) * t) volume 0 1 :=
    (continuous_const.mul continuous_id).intervalIntegrable 0 1
  have hmono : ∫ t in (0 : ℝ)..1, ⟪∇ f (x + t • d) - ∇ f x, d⟫_ℝ ≤
      ∫ t in (0 : ℝ)..1, ((L : ℝ) * ‖d‖ ^ 2) * t := by
    refine intervalIntegral.integral_mono_on zero_le_one ((hint1.sub hint0).congr ?_) hmaj_int ?_
    · intro t _; simp [inner_sub_left]
    · intro t ht
      have h1 := real_inner_le_norm (∇ f (x + t • d) - ∇ f x) d
      have h2 : ‖∇ f (x + t • d) - ∇ f x‖ ≤ (L : ℝ) * ‖(x + t • d) - x‖ := by
        simpa [dist_eq_norm] using hL.dist_le_mul (x + t • d) x
      have h3 : ‖(x + t • d) - x‖ = t * ‖d‖ := by
        rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      calc ⟪∇ f (x + t • d) - ∇ f x, d⟫_ℝ
          ≤ ((L : ℝ) * ‖(x + t • d) - x‖) * ‖d‖ :=
            h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg d))
        _ = ((L : ℝ) * ‖d‖ ^ 2) * t := by rw [h3]; ring
  have hval : ∫ t in (0 : ℝ)..1, ((L : ℝ) * ‖d‖ ^ 2) * t = (L : ℝ) / 2 * ‖d‖ ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_id]; ring
  linarith [hdiff, hmono, hval]

/-- Exact one-step $L$-smooth subspace descent inequality for any step size `α : ℝ`. -/
theorem subspaceGradStep_le {f : E → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (∇ f)) (S : Submodule ℝ E) [S.HasOrthogonalProjection] (α : ℝ) (x : E) :
    f (subspaceGradStep f S α x) ≤
      f x - α * (1 - (L : ℝ) * α / 2) * ‖S.starProjection (∇ f x)‖ ^ 2 := by
  have hdesc := apply_add_le_of_lipschitzWith_gradient hf hL x (-(α • S.starProjection (∇ f x)))
  have hinner : ⟪∇ f x, -(α • S.starProjection (∇ f x))⟫_ℝ =
      -α * ‖S.starProjection (∇ f x)‖ ^ 2 := by
    rw [inner_neg_right, inner_smul_right, inner_starProjection_self]; ring
  have hnorm : ‖-(α • S.starProjection (∇ f x))‖ ^ 2 = α ^ 2 * ‖S.starProjection (∇ f x)‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [subspaceGradStep_apply, sub_eq_add_neg]; rw [hinner, hnorm] at hdesc; linarith

/-- Simplified one-step $L$-smooth subspace descent inequality when `0 ≤ α` and `(L : ℝ) * α ≤ 1`.
-/
theorem subspaceGradStep_le_half {f : E → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (∇ f)) (S : Submodule ℝ E) [S.HasOrthogonalProjection]
    {α : ℝ} (hα : 0 ≤ α) (hLα : (L : ℝ) * α ≤ 1) (x : E) :
    f (subspaceGradStep f S α x) ≤ f x - α / 2 * ‖S.starProjection (∇ f x)‖ ^ 2 := by
  have h1 := subspaceGradStep_le hf hL S α x
  have hmul := mul_le_mul_of_nonneg_right (by nlinarith : α / 2 ≤ α * (1 - (L : ℝ) * α / 2))
    (sq_nonneg ‖S.starProjection (∇ f x)‖)
  linarith

/-- Self-bounding gradient inequality for lower-bounded $L$-smooth functions. -/
theorem norm_gradient_sq_le_two_mul_sub {f : E → ℝ} {L : ℝ≥0} {f_star : ℝ}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f))
    (hf_star : ∀ y, f_star ≤ f y) (x : E) : ‖∇ f x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f_star) := by
  by_cases hL0 : (L : ℝ) = 0
  · by_contra hne; push Not at hne
    have hpos : 0 < ‖∇ f x‖ ^ 2 := by nlinarith [hf_star x]
    let t : ℝ := (f x - f_star + 1) / ‖∇ f x‖ ^ 2
    have hup := apply_add_le_of_lipschitzWith_gradient hf hL x (-(t • ∇ f x))
    rw [hL0, zero_div, zero_mul, add_zero, inner_neg_right, inner_smul_right,
      real_inner_self_eq_norm_sq] at hup
    linarith [hf_star (x + -(t • ∇ f x)), div_mul_cancel₀ (f x - f_star + 1) hpos.ne']
  · have hLpos : 0 < (L : ℝ) := lt_of_le_of_ne L.coe_nonneg (Ne.symm hL0)
    have hlow := hf_star (subspaceGradStep f (⊤ : Submodule ℝ E) (L : ℝ)⁻¹ x)
    have hstep := subspaceGradStep_le_half hf hL (⊤ : Submodule ℝ E)
      (inv_nonneg.mpr hLpos.le) (mul_inv_cancel₀ hLpos.ne').le x
    rw [Submodule.starProjection_top, ContinuousLinearMap.id_apply] at hstep
    have hmul := mul_le_mul_of_nonneg_left
      (by linarith : (L : ℝ)⁻¹ / 2 * ‖∇ f x‖ ^ 2 ≤ f x - f_star) (by positivity : 0 ≤ 2 * (L : ℝ))
    have hlhs : 2 * (L : ℝ) * ((L : ℝ)⁻¹ / 2 * ‖∇ f x‖ ^ 2) = ‖∇ f x‖ ^ 2 := by
      field_simp [hLpos.ne']
    rwa [hlhs] at hmul
end SmoothDescent

/-! ### 3. Deterministic and Stochastic Global Stationarity Convergence Rates -/
private lemma avg_le_two_mul_div_of_mul_sum_le {α ρ S Δ : ℝ} {T : ℕ}
    (hsum : α * ρ / 2 * S ≤ Δ) (hα : 0 < α) (hρ : 0 < ρ) (hT : 1 ≤ T) :
    (1 / (T : ℝ)) * S ≤ 2 * Δ / (α * ρ * T) := by
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ (by positivity : 0 < α * ρ * (T : ℝ))]
  have hrew : (1 / (T : ℝ)) * S * (α * ρ * (T : ℝ)) = 2 * (α * ρ / 2 * S) := by
    field_simp [hTpos.ne']
  linarith

section DeterministicRate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma apply_subspaceGradIter_le_initial {f : E → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (∇ f)) (S : ℕ → Submodule ℝ E) [∀ k, (S k).HasOrthogonalProjection]
    {α : ℝ} (hα : 0 ≤ α) (hLα : (L : ℝ) * α ≤ 1) (x₀ : E) (k : ℕ) :
    f (subspaceGradIter f S (fun _ ↦ α) x₀ k) ≤ f x₀ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    have hstep := subspaceGradStep_le_half hf hL (S k) hα hLα
      (subspaceGradIter f S (fun _ ↦ α) x₀ k)
    have hnn := mul_nonneg (div_nonneg hα zero_le_two)
      (sq_nonneg ‖(S k).starProjection (∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k))‖)
    change f (subspaceGradStep f (S k) α (subspaceGradIter f S (fun _ ↦ α) x₀ k)) ≤ f x₀; linarith

/-- Deterministic telescoping sum bound for subspace gradient descent. -/
theorem mul_sum_norm_gradient_sq_subspaceGradIter_le {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] {α ρ f_star : ℝ} (hα : 0 ≤ α) (hLα : (L : ℝ) * α ≤ 1)
    (hf_star : ∀ y, f_star ≤ f y) (x₀ : E) {T : ℕ}
    (hproj : ∀ k < T, ρ * ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 ≤
      ‖(S k).starProjection (∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k))‖ ^ 2) :
    α * ρ / 2 * ∑ k ∈ Finset.range T, ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 ≤
      f x₀ - f_star := by
  let x := subspaceGradIter f S (fun _ ↦ α) x₀
  have hstep : ∀ k ∈ Finset.range T, α * ρ / 2 * ‖∇ f (x k)‖ ^ 2 ≤ f (x k) - f (x (k + 1)) := by
    intro k hk
    have hdesc := subspaceGradStep_le_half hf hL (S k) hα hLα (x k)
    have hp := mul_le_mul_of_nonneg_left (hproj k (Finset.mem_range.mp hk))
      (div_nonneg hα zero_le_two)
    change α * ρ / 2 * ‖∇ f (x k)‖ ^ 2 ≤ f (x k) - f (subspaceGradStep f (S k) α (x k)); linarith
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ f (x k)) T] at hsum
  change α * ρ / 2 * ∑ k ∈ Finset.range T, ‖∇ f (x k)‖ ^ 2 ≤ f (x 0) - f_star
  linarith [hf_star (x T)]

/-- Deterministic average squared-gradient rate `2 * (f x₀ - f_star) / (α * ρ * T)` (`1 ≤ T`). -/
theorem avg_norm_gradient_sq_subspaceGradIter_le {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] {α ρ f_star : ℝ} (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1)
    (hρ : 0 < ρ) (hf_star : ∀ y, f_star ≤ f y) (x₀ : E) {T : ℕ} (hT : 1 ≤ T)
    (hproj : ∀ k < T, ρ * ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 ≤
      ‖(S k).starProjection (∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k))‖ ^ 2) :
    (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - f_star) / (α * ρ * T) :=
  avg_le_two_mul_div_of_mul_sum_le
    (mul_sum_norm_gradient_sq_subspaceGradIter_le hf hL S hα.le hLα hf_star x₀ hproj) hα hρ hT

/-- Deterministic minimum squared-gradient bound over `Finset.range T` (`1 ≤ T`). -/
theorem inf'_norm_gradient_sq_subspaceGradIter_le {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] {α ρ f_star : ℝ} (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1)
    (hρ : 0 < ρ) (hf_star : ∀ y, f_star ≤ f y) (x₀ : E) {T : ℕ} (hT : 1 ≤ T)
    (hproj : ∀ k < T, ρ * ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 ≤
      ‖(S k).starProjection (∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k))‖ ^ 2) :
    (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2) ≤
      2 * (f x₀ - f_star) / (α * ρ * T) := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  let m := (Finset.range T).inf' hne (fun k ↦ ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hle_sum : (T : ℝ) * m ≤
      ∑ k ∈ Finset.range T, ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 := by
    calc (T : ℝ) * m = ∑ _k ∈ Finset.range T, m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk ↦ Finset.inf'_le _ hk
  have hm_avg : m ≤ (1 / (T : ℝ)) *
      ∑ k ∈ Finset.range T, ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hle_sum (by positivity : 0 ≤ 1 / (T : ℝ))
    rwa [show (1 / (T : ℝ)) * ((T : ℝ) * m) = m by field_simp [hTpos.ne']] at hmul
  exact hm_avg.trans
    (avg_norm_gradient_sq_subspaceGradIter_le hf hL S hα hLα hρ hf_star x₀ hT hproj)

/-- Existence of an iterate `k < T` achieving squared gradient norm `≤ 2 * (f x₀ - f_star)/(α*ρ*T)`.
-/
theorem exists_norm_gradient_sq_subspaceGradIter_le {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] {α ρ f_star : ℝ} (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1)
    (hρ : 0 < ρ) (hf_star : ∀ y, f_star ≤ f y) (x₀ : E) {T : ℕ} (hT : 1 ≤ T)
    (hproj : ∀ k < T, ρ * ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 ≤
      ‖(S k).starProjection (∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k))‖ ^ 2) :
    ∃ k < T, ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2 ≤
      2 * (f x₀ - f_star) / (α * ρ * T) := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨k, hk, hk_eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun k ↦ ‖∇ f (subspaceGradIter f S (fun _ ↦ α) x₀ k)‖ ^ 2)
  exact ⟨k, Finset.mem_range.mp hk, hk_eq ▸
    inf'_norm_gradient_sq_subspaceGradIter_le hf hL S hα hLα hρ hf_star x₀ hT hproj⟩
end DeterministicRate

section StochasticRate
private lemma integrable_finset_inf' {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {s : Finset ι} (hs : s.Nonempty) {g : ι → Ω → ℝ} (hg : ∀ i ∈ s, Integrable (g i) μ) :
    Integrable (fun ω ↦ s.inf' hs (fun i ↦ g i ω)) μ := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hg a (Finset.mem_singleton_self a)
  | cons a t hat hne ih =>
    rw [show (fun ω ↦ (Finset.cons a t hat).inf' (Finset.cons_nonempty hat) (fun i ↦ g i ω)) =
      g a ⊓ fun ω ↦ t.inf' hne (fun i ↦ g i ω) from funext fun ω ↦ Finset.inf'_cons hne _]
    exact (hg a (Finset.mem_cons_self a t)).inf (ih fun i hi ↦ hg i (Finset.mem_cons_of_mem hi))

variable {Ω E : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Expected minimum squared-gradient bound compared to the time-averaged expected squared
gradient. -/
theorem integral_inf'_norm_gradient_sq_le_avg [CompleteSpace E] {f : E → ℝ} {x : ℕ → Ω → E}
    {T : ℕ} (hT : 1 ≤ T) (hgrad_int : ∀ k < T, Integrable (fun ω ↦ ‖∇ f (x k ω)‖ ^ 2) P) :
    ∫ ω, (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ‖∇ f (x k ω)‖ ^ 2) ∂P ≤
      (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P := by
  have hne : (Finset.range T).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hinf_int := integrable_finset_inf' hne fun k hk ↦ hgrad_int k (Finset.mem_range.mp hk)
  have hTpos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hsum : (T : ℝ) * ∫ ω, (Finset.range T).inf' hne (fun k ↦ ‖∇ f (x k ω)‖ ^ 2) ∂P ≤
      ∑ k ∈ Finset.range T, ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P := by
    calc (T : ℝ) * ∫ ω, (Finset.range T).inf' hne (fun k ↦ ‖∇ f (x k ω)‖ ^ 2) ∂P
        = ∑ _k ∈ Finset.range T, ∫ ω, (Finset.range T).inf' hne (fun j ↦ ‖∇ f (x j ω)‖ ^ 2) ∂P :=
          by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun k hk ↦ integral_mono hinf_int
          (hgrad_int k (Finset.mem_range.mp hk)) fun ω ↦ Finset.inf'_le _ hk
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (T : ℝ))
  rw [one_div]; rwa [one_div, inv_mul_cancel_left₀ hTpos.ne'] at hmul

variable [FiniteDimensional ℝ E]

/-- One-step expected objective decrease for randomized subspace gradient descent on `(Ω, P)`. -/
theorem integral_subspaceGradStep_le {f : E → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (∇ f)) {S : Ω → Submodule ℝ E} {x_curr x_next : Ω → E} {α ρ : ℝ}
    (hstep : ∀ ω, x_next ω = subspaceGradStep f (S ω) α (x_curr ω)) (hα : 0 ≤ α)
    (hLα : (L : ℝ) * α ≤ 1) (hf_curr : Integrable (fun ω ↦ f (x_curr ω)) P)
    (hf_next : Integrable (fun ω ↦ f (x_next ω)) P)
    (hproj_int : Integrable (fun ω ↦ ‖(S ω).starProjection (∇ f (x_curr ω))‖ ^ 2) P)
    (hproj : ρ * ∫ ω, ‖∇ f (x_curr ω)‖ ^ 2 ∂P ≤
      ∫ ω, ‖(S ω).starProjection (∇ f (x_curr ω))‖ ^ 2 ∂P) :
    ∫ ω, f (x_next ω) ∂P ≤
      ∫ ω, f (x_curr ω) ∂P - α * ρ / 2 * ∫ ω, ‖∇ f (x_curr ω)‖ ^ 2 ∂P := by
  have hpt : ∀ ω, f (x_next ω) ≤
      f (x_curr ω) - α / 2 * ‖(S ω).starProjection (∇ f (x_curr ω))‖ ^ 2 := fun ω ↦ by
    rw [hstep ω]; exact subspaceGradStep_le_half hf hL (S ω) hα hLα (x_curr ω)
  have hrhs_int : Integrable
      (fun ω ↦ f (x_curr ω) - α / 2 * ‖(S ω).starProjection (∇ f (x_curr ω))‖ ^ 2) P :=
    hf_curr.sub (hproj_int.const_mul (α / 2))
  have hint := integral_mono hf_next hrhs_int hpt
  rw [integral_sub hf_curr (hproj_int.const_mul (α / 2)), integral_const_mul] at hint
  linarith [mul_le_mul_of_nonneg_left hproj (div_nonneg hα zero_le_two)]

/-- Telescoped expected squared-gradient sum bound for stochastic subspace gradient descent. -/
theorem mul_sum_integral_norm_gradient_sq_le [IsProbabilityMeasure P] {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) {S : ℕ → Ω → Submodule ℝ E}
    {x : ℕ → Ω → E} {x₀ : E} {α ρ f_star : ℝ} {T : ℕ} (hx₀ : ∀ ω, x 0 ω = x₀)
    (hx_succ : ∀ k < T, ∀ ω, x (k + 1) ω = subspaceGradStep f (S k ω) α (x k ω))
    (hα : 0 ≤ α) (hLα : (L : ℝ) * α ≤ 1) (hf_star : ∀ y, f_star ≤ f y)
    (hf_int : ∀ k ≤ T, Integrable (fun ω ↦ f (x k ω)) P)
    (hproj_int : ∀ k < T, Integrable (fun ω ↦ ‖(S k ω).starProjection (∇ f (x k ω))‖ ^ 2) P)
    (hproj : ∀ k < T,
      ρ * ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖(S k ω).starProjection (∇ f (x k ω))‖ ^ 2 ∂P) :
    α * ρ / 2 * ∑ k ∈ Finset.range T, ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P ≤ f x₀ - f_star := by
  have hstep : ∀ k ∈ Finset.range T, α * ρ / 2 * ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P ≤
      ∫ ω, f (x k ω) ∂P - ∫ ω, f (x (k + 1) ω) ∂P := fun k hk ↦ by
    have hkT : k < T := Finset.mem_range.mp hk
    linarith [integral_subspaceGradStep_le hf hL (hx_succ k hkT) hα hLα
      (hf_int k hkT.le) (hf_int (k + 1) (Nat.succ_le_of_lt hkT)) (hproj_int k hkT) (hproj k hkT)]
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ ∫ ω, f (x k ω) ∂P) T] at hsum
  have h0 : ∫ ω, f (x 0 ω) ∂P = f x₀ := by simp [hx₀]
  have hT_low : f_star ≤ ∫ ω, f (x T ω) ∂P := by
    simpa using integral_mono (integrable_const f_star) (hf_int T le_rfl) fun ω ↦ hf_star (x T ω)
  linarith

/-- Time-averaged expected squared-gradient rate `2 * (f x₀ - f_star) / (α * ρ * T)` on `(Ω, P)`. -/
theorem avg_integral_norm_gradient_sq_le [IsProbabilityMeasure P] {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) {S : ℕ → Ω → Submodule ℝ E}
    {x : ℕ → Ω → E} {x₀ : E} {α ρ f_star : ℝ} {T : ℕ} (hx₀ : ∀ ω, x 0 ω = x₀)
    (hx_succ : ∀ k < T, ∀ ω, x (k + 1) ω = subspaceGradStep f (S k ω) α (x k ω))
    (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1) (hρ : 0 < ρ) (hf_star : ∀ y, f_star ≤ f y) (hT : 1 ≤ T)
    (hf_int : ∀ k ≤ T, Integrable (fun ω ↦ f (x k ω)) P)
    (hproj_int : ∀ k < T, Integrable (fun ω ↦ ‖(S k ω).starProjection (∇ f (x k ω))‖ ^ 2) P)
    (hproj : ∀ k < T,
      ρ * ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖(S k ω).starProjection (∇ f (x k ω))‖ ^ 2 ∂P) :
    (1 / (T : ℝ)) * ∑ k ∈ Finset.range T, ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P ≤
      2 * (f x₀ - f_star) / (α * ρ * T) :=
  avg_le_two_mul_div_of_mul_sum_le
    (mul_sum_integral_norm_gradient_sq_le hf hL hx₀ hx_succ hα.le hLα hf_star hf_int hproj_int
      hproj) hα hρ hT

/-- Global expected stationarity rate `2 * (f x₀ - f_star) / (α * ρ * T)` on `(Ω, P)`. -/
theorem integral_inf'_norm_gradient_sq_le [IsProbabilityMeasure P] {f : E → ℝ} {L : ℝ≥0}
    (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f)) {S : ℕ → Ω → Submodule ℝ E}
    {x : ℕ → Ω → E} {x₀ : E} {α ρ f_star : ℝ} {T : ℕ} (hx₀ : ∀ ω, x 0 ω = x₀)
    (hx_succ : ∀ k < T, ∀ ω, x (k + 1) ω = subspaceGradStep f (S k ω) α (x k ω))
    (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1) (hρ : 0 < ρ) (hf_star : ∀ y, f_star ≤ f y) (hT : 1 ≤ T)
    (hf_int : ∀ k ≤ T, Integrable (fun ω ↦ f (x k ω)) P)
    (hgrad_int : ∀ k < T, Integrable (fun ω ↦ ‖∇ f (x k ω)‖ ^ 2) P)
    (hproj_int : ∀ k < T, Integrable (fun ω ↦ ‖(S k ω).starProjection (∇ f (x k ω))‖ ^ 2) P)
    (hproj : ∀ k < T,
      ρ * ∫ ω, ‖∇ f (x k ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖(S k ω).starProjection (∇ f (x k ω))‖ ^ 2 ∂P) :
    ∫ ω, (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
        (fun k ↦ ‖∇ f (x k ω)‖ ^ 2) ∂P ≤ 2 * (f x₀ - f_star) / (α * ρ * T) :=
  (integral_inf'_norm_gradient_sq_le_avg hT hgrad_int).trans
    (avg_integral_norm_gradient_sq_le hf hL hx₀ hx_succ hα hLα hρ hf_star hT hf_int hproj_int hproj)
end StochasticRate

section IIDProductRate
private lemma measurable_comp₂ {α β γ δ : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ]
    {F : β → γ → δ} (hF : Measurable fun p : β × γ ↦ F p.1 p.2)
    {g : α → β} {h : α → γ} (hg : Measurable g) (hh : Measurable h) :
    Measurable fun a : α ↦ F (g a) (h a) := hF.comp (hg.prodMk hh)

private lemma nonempty_of_isProbabilityMeasure {Θ : Type*} [MeasurableSpace Θ]
    (μ : Measure Θ) [IsProbabilityMeasure μ] : Nonempty Θ := by
  by_contra! h
  have h0 : μ Set.univ = 0 := by simp [Set.eq_empty_of_isEmpty (Set.univ : Set Θ)]
  exact IsProbabilityMeasure.ne_zero μ (Measure.measure_univ_eq_zero.mp h0)

private lemma integrable_of_measurable_and_bdd {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Measurable g) (a b : ℝ) (hab : ∀ ω, a ≤ g ω ∧ g ω ≤ b) : Integrable g μ := by
  refine Integrable.mono' (integrable_const (max |a| |b|)) hg.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(hab ω).1, neg_abs_le a, le_max_left |a| |b|],
    by linarith [(hab ω).2, le_abs_self b, le_max_right |a| |b|]⟩

variable {Θ E : Type*} [MeasurableSpace Θ]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Measurability of `subspaceGradIter` driven by `finSubspaceSeq`. -/
theorem measurable_subspaceGradIter_finSubspaceSeq {f : E → ℝ} {L : ℝ≥0}
    (hL : LipschitzWith L (∇ f)) {subspaceOf : Θ → Submodule ℝ E}
    (hmeas_proj : Measurable fun p : Θ × E ↦ (subspaceOf p.1).starProjection p.2)
    (α : ℕ → ℝ) (x₀ : E) (T : ℕ) :
    ∀ k ≤ T, Measurable fun θ : Fin T → Θ ↦
      subspaceGradIter f (finSubspaceSeq subspaceOf θ) α x₀ k := by
  intro k hk; induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have hkT : k < T := Nat.lt_of_succ_le hk
    have hprev := ih hkT.le
    have hθ : Measurable fun θ : Fin T → Θ ↦ θ (⟨k, hkT⟩ : Fin T) :=
      measurable_pi_apply (⟨k, hkT⟩ : Fin T)
    have hproj_k := measurable_comp₂ (F := fun θ v ↦ (subspaceOf θ).starProjection v)
      hmeas_proj hθ (hL.continuous.measurable.comp hprev)
    rw [show (fun θ : Fin T → Θ ↦ subspaceGradIter f (finSubspaceSeq subspaceOf θ) α x₀ (k + 1)) =
      fun θ ↦ subspaceGradIter f (finSubspaceSeq subspaceOf θ) α x₀ k -
        α k • (subspaceOf (θ ⟨k, hkT⟩)).starProjection
          (∇ f (subspaceGradIter f (finSubspaceSeq subspaceOf θ) α x₀ k)) by
        ext θ; simp [subspaceGradStep_apply, hkT]]
    exact hprev.sub (hproj_k.const_smul (α k))

private lemma integral_norm_starProjection_pi_disintegrate
    (μ_sub : Measure Θ) [IsProbabilityMeasure μ_sub] {subspaceOf : Θ → Submodule ℝ E}
    (hmeas_proj : Measurable fun p : Θ × E ↦ (subspaceOf p.1).starProjection p.2)
    {M : ℕ} (i : Fin (M + 1)) {z : (Fin (M + 1) → Θ) → E} (hz_meas : Measurable z)
    {B ρ : ℝ} (hz_bdd : ∀ θ, ‖z θ‖ ^ 2 ≤ B)
    (hz_indep : ∀ (θ₁ θ₂ : Fin (M + 1) → Θ), (∀ j ≠ i, θ₁ j = θ₂ j) → z θ₁ = z θ₂) :
    ((∀ v : E, ρ * ‖v‖ ^ 2 ≤ ∫ s, ‖(subspaceOf s).starProjection v‖ ^ 2 ∂μ_sub) →
      ρ * ∫ θ, ‖z θ‖ ^ 2 ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ_sub) ≤
        ∫ θ, ‖(subspaceOf (θ i)).starProjection (z θ)‖ ^ 2
          ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ_sub)) ∧
    ((∀ v : E, ∫ s, ‖(subspaceOf s).starProjection v‖ ^ 2 ∂μ_sub = ρ * ‖v‖ ^ 2) →
      ∫ θ, ‖(subspaceOf (θ i)).starProjection (z θ)‖ ^ 2
        ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ_sub) =
        ρ * ∫ θ, ‖z θ‖ ^ 2 ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ_sub)) ∧
    (∀ (g : (Fin M → Θ) → E),
      (∀ rest : Fin M → Θ, ∃ θ₀ : Θ,
        z ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Θ) i).symm (θ₀, rest)) = g rest) →
      ∫ θ, ‖z θ‖ ^ 2 ∂(Measure.pi fun _ : Fin (M + 1) ↦ μ_sub) =
        ∫ rest, ‖g rest‖ ^ 2 ∂(Measure.pi fun _ : Fin M ↦ μ_sub)) := by
  obtain ⟨θ₀⟩ : Nonempty Θ := nonempty_of_isProbabilityMeasure μ_sub
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (M + 1) ↦ Θ) i
  let π_M : Measure (Fin M → Θ) := Measure.pi fun _ : Fin M ↦ μ_sub
  let P : Measure (Fin (M + 1) → Θ) := Measure.pi fun _ : Fin (M + 1) ↦ μ_sub
  have hmp : MeasurePreserving e.symm (μ_sub.prod π_M) P :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (M + 1) ↦ μ_sub) i).symm
  let g : (Fin M → Θ) → E := fun rest ↦ z (e.symm (θ₀, rest))
  have hz_eq : ∀ p : Θ × (Fin M → Θ), z (e.symm p) = g p.2 := fun p ↦
    hz_indep (e.symm p) (e.symm (θ₀, p.2)) fun j hj ↦ by
      obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hj
      change i.insertNth (α := fun _ ↦ Θ) p.1 p.2 (i.succAbove j') =
        i.insertNth (α := fun _ ↦ Θ) θ₀ p.2 (i.succAbove j')
      rw [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  have hemb := (measurable_const : Measurable fun _ : Fin M → Θ ↦ θ₀).prodMk measurable_id
  have hg_meas : Measurable g := hz_meas.comp (e.symm.measurable.comp hemb)
  have hfst : Measurable fun p : Θ × (Fin M → Θ) ↦ p.1 := measurable_fst
  have hsnd : Measurable fun p : Θ × (Fin M → Θ) ↦ p.2 := measurable_snd
  have hF_int : Integrable (fun p : Θ × (Fin M → Θ) ↦
      ‖(subspaceOf p.1).starProjection (g p.2)‖ ^ 2) (μ_sub.prod π_M) :=
    integrable_of_measurable_and_bdd ((continuous_norm.pow 2).measurable.comp
      (measurable_comp₂ (F := fun θ v ↦ (subspaceOf θ).starProjection v)
        hmeas_proj hfst (hg_meas.comp hsnd))) 0 B fun p ↦ ⟨sq_nonneg _,
      (pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ _) 2).trans
        (hz_bdd (e.symm (θ₀, p.2)))⟩
  have hproj_eq : ∫ θ, ‖(subspaceOf (θ i)).starProjection (z θ)‖ ^ 2 ∂P =
      ∫ rest, (∫ s, ‖(subspaceOf s).starProjection (g rest)‖ ^ 2 ∂μ_sub) ∂π_M := by
    rw [← hmp.integral_comp' (fun θ ↦ ‖(subspaceOf (θ i)).starProjection (z θ)‖ ^ 2)]
    have hcongr : (fun p : Θ × (Fin M → Θ) ↦
        ‖(subspaceOf ((e.symm p) i)).starProjection (z (e.symm p))‖ ^ 2) =
        fun p ↦ ‖(subspaceOf p.1).starProjection (g p.2)‖ ^ 2 := by
      ext p; rw [hz_eq p]
      change ‖(subspaceOf (i.insertNth (α := fun _ ↦ Θ) p.1 p.2 i)).starProjection (g p.2)‖ ^ 2 = _
      rw [Fin.insertNth_apply_same]
    rw [hcongr, integral_prod_symm _ hF_int]
  have hnorm_int : Integrable (fun p : Θ × (Fin M → Θ) ↦ ‖g p.2‖ ^ 2) (μ_sub.prod π_M) :=
    integrable_of_measurable_and_bdd
      ((continuous_norm.pow 2).measurable.comp (hg_meas.comp hsnd)) 0 B
      fun p ↦ ⟨sq_nonneg _, hz_bdd (e.symm (θ₀, p.2))⟩
  have hnorm_eq : ∫ θ, ‖z θ‖ ^ 2 ∂P = ∫ rest, ‖g rest‖ ^ 2 ∂π_M := by
    rw [← hmp.integral_comp' (fun θ ↦ ‖z θ‖ ^ 2)]
    rw [show (fun p : Θ × (Fin M → Θ) ↦ ‖z (e.symm p)‖ ^ 2) = fun p ↦ ‖g p.2‖ ^ 2 from
      funext fun p ↦ congrArg (‖·‖ ^ 2) (hz_eq p), integral_prod_symm _ hnorm_int]; simp
  have hg_sq_int : Integrable (fun rest : Fin M → Θ ↦ ‖g rest‖ ^ 2) π_M :=
    integrable_of_measurable_and_bdd ((continuous_norm.pow 2).measurable.comp hg_meas) 0 B
      fun rest ↦ ⟨sq_nonneg _, hz_bdd (e.symm (θ₀, rest))⟩
  refine ⟨fun hsub ↦ ?_, fun hsub ↦ ?_, fun g' hg' ↦ ?_⟩
  · rw [hproj_eq, hnorm_eq, ← integral_const_mul]
    exact integral_mono (hg_sq_int.const_mul ρ) hF_int.integral_prod_right fun r ↦ hsub (g r)
  · rw [hproj_eq, hnorm_eq]; simp_rw [hsub]; exact integral_const_mul ρ _
  · rw [hnorm_eq]; refine integral_congr_ae (Filter.Eventually.of_forall fun rest ↦ ?_)
    obtain ⟨θ', hθ'⟩ := hg' rest; exact congrArg (‖·‖ ^ 2) ((hz_eq (θ', rest)).symm.trans hθ')

/-- Global expected stationarity rate for `T` i.i.d. random subspace steps under `Measure.pi`. -/
theorem integral_inf'_norm_gradient_sq_subspaceGradIter_pi_le
    (μ_sub : Measure Θ) [IsProbabilityMeasure μ_sub] {subspaceOf : Θ → Submodule ℝ E}
    (hmeas_proj : Measurable fun p : Θ × E ↦ (subspaceOf p.1).starProjection p.2)
    {f : E → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f) (hL : LipschitzWith L (∇ f))
    {α ρ f_star : ℝ} (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1) (hρ : 0 < ρ)
    (hf_star : ∀ y, f_star ≤ f y)
    (hsub_proj : ∀ v : E, ρ * ‖v‖ ^ 2 ≤ ∫ θ, ‖(subspaceOf θ).starProjection v‖ ^ 2 ∂μ_sub)
    (x₀ : E) {T : ℕ} (hT : 1 ≤ T) :
    ∫ θ : Fin T → Θ,
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ‖∇ f (subspaceGradIter f (finSubspaceSeq subspaceOf θ) (fun _ ↦ α) x₀ k)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin T ↦ μ_sub) ≤ 2 * (f x₀ - f_star) / (α * ρ * T) := by
  let x : ℕ → (Fin T → Θ) → E := fun k θ ↦
    subspaceGradIter f (finSubspaceSeq subspaceOf θ) (fun _ ↦ α) x₀ k
  let P : Measure (Fin T → Θ) := Measure.pi fun _ : Fin T ↦ μ_sub
  have hx_meas := measurable_subspaceGradIter_finSubspaceSeq hL hmeas_proj (fun _ ↦ α) x₀ T
  have hgrad_cont : Continuous (∇ f) := hL.continuous
  let B : ℝ := 2 * (L : ℝ) * (f x₀ - f_star)
  have hB : ∀ k, ∀ θ : Fin T → Θ, ‖∇ f (x k θ)‖ ^ 2 ≤ B := fun k θ ↦ by
    have h1 := norm_gradient_sq_le_two_mul_sub hf hL hf_star (x k θ)
    have h2 := apply_subspaceGradIter_le_initial hf hL (finSubspaceSeq subspaceOf θ) hα.le hLα x₀ k
    dsimp only [B]; nlinarith [L.coe_nonneg]
  have hf_int : ∀ k ≤ T, Integrable (fun θ ↦ f (x k θ)) P := fun k hk ↦
    integrable_of_measurable_and_bdd (hf.continuous.measurable.comp (hx_meas k hk)) f_star (f x₀)
      fun θ ↦ ⟨hf_star (x k θ), apply_subspaceGradIter_le_initial hf hL _ hα.le hLα x₀ k⟩
  have hgrad_int : ∀ k < T, Integrable (fun θ ↦ ‖∇ f (x k θ)‖ ^ 2) P := fun k hk ↦
    integrable_of_measurable_and_bdd
      (((continuous_norm.pow 2).comp hgrad_cont).measurable.comp (hx_meas k hk.le)) 0 B
      fun θ ↦ ⟨sq_nonneg _, hB k θ⟩
  have hproj_int : ∀ k < T, Integrable
      (fun θ ↦ ‖(finSubspaceSeq subspaceOf θ k).starProjection (∇ f (x k θ))‖ ^ 2) P := by
    intro k hk
    have hθ : Measurable fun θ : Fin T → Θ ↦ θ (⟨k, hk⟩ : Fin T) :=
      measurable_pi_apply (⟨k, hk⟩ : Fin T)
    have hm : Measurable fun θ : Fin T → Θ ↦
        ‖(subspaceOf (θ ⟨k, hk⟩)).starProjection (∇ f (x k θ))‖ ^ 2 :=
      (continuous_norm.pow 2).measurable.comp
        (measurable_comp₂ (F := fun s v ↦ (subspaceOf s).starProjection v)
          hmeas_proj hθ (hgrad_cont.measurable.comp (hx_meas k hk.le)))
    refine integrable_of_measurable_and_bdd (by simpa [hk] using hm) 0 B fun θ ↦ ⟨sq_nonneg _, ?_⟩
    exact (pow_le_pow_left₀ (norm_nonneg _)
      (Submodule.norm_starProjection_apply_le _ _) 2).trans (hB k θ)
  have hproj : ∀ k < T, ρ * ∫ θ, ‖∇ f (x k θ)‖ ^ 2 ∂P ≤
      ∫ θ, ‖(finSubspaceSeq subspaceOf θ k).starProjection (∇ f (x k θ))‖ ^ 2 ∂P := by
    obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : T ≠ 0)
    intro k hk
    rw [show (fun θ : Fin (M + 1) → Θ ↦
        ‖(finSubspaceSeq subspaceOf θ k).starProjection (∇ f (x k θ))‖ ^ 2) =
        fun θ ↦ ‖(subspaceOf (θ ⟨k, hk⟩)).starProjection (∇ f (x k θ))‖ ^ 2 by ext θ; simp [hk]]
    exact (integral_norm_starProjection_pi_disintegrate μ_sub hmeas_proj ⟨k, hk⟩
      (hgrad_cont.measurable.comp
        (measurable_subspaceGradIter_finSubspaceSeq hL hmeas_proj (fun _ ↦ α) x₀ (M + 1) k hk.le))
      (hB k) fun θ₁ θ₂ hne ↦ congrArg (∇ f) <|
        subspaceGradIter_congr_of_lt f x₀ (fun j hj ↦ by
          have hjT : j < M + 1 := hj.trans hk
          rw [finSubspaceSeq_of_lt _ _ hjT, finSubspaceSeq_of_lt _ _ hjT,
            hne ⟨j, hjT⟩ (fun heq ↦ hj.ne (congrArg Fin.val heq))]) (fun _ _ ↦ rfl)).1 hsub_proj
  exact integral_inf'_norm_gradient_sq_le (S := fun k θ ↦ finSubspaceSeq subspaceOf θ k) (x := x)
    hf hL (fun _ ↦ rfl) (fun _ _ _ ↦ rfl) hα hLα hρ hf_star hT hf_int hgrad_int hproj_int hproj
end IIDProductRate

/-! ### 4. Canonical Random $m$-Subspace Distributions on `EuclideanSpace ℝ (Fin n)` -/
section CoordSubspace
/-- Coordinate subspace of `EuclideanSpace ℝ (Fin n)` spanned by `EuclideanSpace.single i 1`
for `i ∈ I`. -/
noncomputable def coordSubspace {n : ℕ} (I : Finset (Fin n)) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ ((fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) '' (I : Set (Fin n)))

/-- Definitional unfolding of `coordSubspace`. -/
theorem coordSubspace_def {n : ℕ} (I : Finset (Fin n)) :
    coordSubspace I =
      Submodule.span ℝ
        ((fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) '' (I : Set (Fin n))) := by rfl

/-- `x ∈ coordSubspace I` if and only if all coordinates of `x` outside `I` vanish. -/
theorem mem_coordSubspace_iff {n : ℕ} {I : Finset (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} : x ∈ coordSubspace I ↔ ∀ i ∉ I, x i = 0 := by
  rw [coordSubspace_def]; constructor
  · intro hx
    refine Submodule.span_induction ?_ (fun _ _ ↦ rfl)
      (fun y z _ _ hy hz i hi ↦ by simp [hy i hi, hz i hi])
      (fun c y _ hy i hi ↦ by simp [hy i hi]) hx
    rintro _ ⟨j, hj, rfl⟩ i hi; change Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) i = 0
    exact Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) (fun heq : i = j ↦ hi (heq ▸ hj)) 1
  · intro hx
    have hsum : x = ∑ j ∈ I, (x j) • EuclideanSpace.single j (1 : ℝ) := by
      ext i
      have hproj := map_sum (EuclideanSpace.proj (𝕜 := ℝ) i)
        (fun j ↦ (x j) • EuclideanSpace.single j (1 : ℝ)) I
      simp only [EuclideanSpace.coe_proj] at hproj; rw [hproj]
      by_cases hi : i ∈ I
      · rw [Finset.sum_eq_single i]
        · change x i = x i * Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) i
          rw [Pi.single_eq_same (M := fun _ : Fin n ↦ ℝ), mul_one]
        · intro j _ hji; change x j * Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) i = 0
          rw [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) hji.symm, mul_zero]
        · exact fun hnot ↦ absurd hi hnot
      · rw [hx i hi, Finset.sum_eq_zero]; intro j hj
        change x j * Pi.single (M := fun _ : Fin n ↦ ℝ) j (1 : ℝ) i = 0
        rw [Pi.single_eq_of_ne (M := fun _ : Fin n ↦ ℝ) (fun heq : i = j ↦ hi (heq ▸ hj)), mul_zero]
    rw [hsum]
    exact Submodule.sum_mem _ fun j hj ↦ Submodule.smul_mem _ (x j)
      (Submodule.subset_span ⟨j, hj, rfl⟩)

@[simp, grind =] theorem coordSubspace_empty {n : ℕ} : coordSubspace (∅ : Finset (Fin n)) = ⊥ := by
  ext x; simp [mem_coordSubspace_iff, Submodule.mem_bot, PiLp.ext_iff]

@[simp, grind =] theorem coordSubspace_univ {n : ℕ} :
    coordSubspace (Finset.univ : Finset (Fin n)) = ⊤ := by ext x; simp [mem_coordSubspace_iff]

/-- The dimension of `coordSubspace I` equals `I.card`. -/
@[simp] theorem finrank_coordSubspace {n : ℕ} (I : Finset (Fin n)) :
    Module.finrank ℝ (coordSubspace I) = I.card := by
  let v : I → EuclideanSpace ℝ (Fin n) := fun j ↦ EuclideanSpace.single (j : Fin n) (1 : ℝ)
  have hli : LinearIndependent ℝ v :=
    EuclideanSpace.orthonormal_single.linearIndependent.comp Subtype.val Subtype.val_injective
  have hrange : Set.range v =
      (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) '' (I : Set (Fin n)) := by ext x; simp [v]
  rw [coordSubspace_def, ← hrange, finrank_span_eq_card hli, Fintype.card_coe]

/-- Explicit coordinate formula for orthogonal projection onto `coordSubspace I`. -/
@[simp, grind =] theorem starProjection_coordSubspace_apply {n : ℕ} (I : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (coordSubspace I).starProjection v i = if i ∈ I then v i else 0 := by
  let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ if j ∈ I then v j else 0
  suffices h : (coordSubspace I).starProjection v = w by rw [h]
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun u hu ↦ ?_
  · rw [mem_coordSubspace_iff]; intro j hj; change (if j ∈ I then v j else 0) = 0; simp [hj]
  · rw [mem_coordSubspace_iff] at hu; rw [PiLp.inner_apply]
    refine Finset.sum_eq_zero fun j _ ↦ ?_; by_cases hj : j ∈ I <;> simp [w, hj, hu j]

/-- Squared Euclidean norm of the orthogonal projection onto `coordSubspace I`. -/
theorem norm_starProjection_coordSubspace_sq {n : ℕ} (I : Finset (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖(coordSubspace I).starProjection v‖ ^ 2 = ∑ i ∈ I, (v i) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [starProjection_coordSubspace_apply, ite_pow, zero_pow two_ne_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter]

private lemma card_filter_mem_powersetCard {n m : ℕ} (i : Fin n) :
    (((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun I ↦ i ∈ I)).card * n =
      m * Nat.choose n m := by
  cases m with
  | zero =>
    have hempty : ((Finset.univ : Finset (Fin n)).powersetCard 0).filter (fun I ↦ i ∈ I) = ∅ := by
      ext I; simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.card_eq_zero,
        Finset.notMem_empty, iff_false, not_and]
      rintro ⟨_, rfl⟩ hi; exact Finset.notMem_empty i hi
    rw [hempty]; simp
  | succ k =>
    let S := ((Finset.univ : Finset (Fin n)).powersetCard (k + 1)).filter (fun I ↦ i ∈ I)
    have hbij : S.card = ((Finset.univ.erase i).powersetCard k).card := by
      symm; refine Finset.card_bij (fun J _ ↦ insert i J) ?_ ?_ ?_
      · intro J hJ; rw [Finset.mem_powersetCard] at hJ
        have hiJ : i ∉ J := fun hi ↦ (Finset.mem_erase.mp (hJ.1 hi)).1 rfl
        exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
          by rw [Finset.card_insert_of_notMem hiJ, hJ.2]⟩, Finset.mem_insert_self i J⟩
      · intro J₁ hJ₁ J₂ hJ₂ heq; rw [Finset.mem_powersetCard] at hJ₁ hJ₂
        have hi₁ : i ∉ J₁ := fun hi ↦ (Finset.mem_erase.mp (hJ₁.1 hi)).1 rfl
        have hi₂ : i ∉ J₂ := fun hi ↦ (Finset.mem_erase.mp (hJ₂.1 hi)).1 rfl
        simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using
          congrArg (fun T : Finset (Fin n) ↦ T.erase i) heq
      · intro I hI; rw [Finset.mem_filter, Finset.mem_powersetCard] at hI
        refine ⟨I.erase i, Finset.mem_powersetCard.mpr ⟨fun j hj ↦ Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩, ?_⟩, Finset.insert_erase hI.2⟩
        rw [Finset.card_erase_of_mem hI.2, hI.1.2, Nat.add_sub_cancel]
    have hn1 : n - 1 + 1 = n := by have := i.isLt; omega
    rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_fin, mul_comm _ n]
    calc n * Nat.choose (n - 1) k = (n - 1 + 1) * Nat.choose (n - 1) k := by rw [hn1]
      _ = Nat.choose (n - 1 + 1) (k + 1) * (k + 1) := Nat.add_one_mul_choose_eq (n - 1) k
      _ = (k + 1) * Nat.choose n (k + 1) := by rw [hn1, mul_comm]

/-- Uniform $m$-coordinate subspace projection law (`1 ≤ n`, `m ≤ n`). -/
theorem inv_choose_mul_sum_norm_starProjection_coordSubspace_sq {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    (Nat.choose n m : ℝ)⁻¹ *
        ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m),
          ‖(coordSubspace I).starProjection v‖ ^ 2 = (m : ℝ) / n * ‖v‖ ^ 2 := by
  rw [show (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m) =
    (Finset.univ : Finset (Fin n)).powersetCard m by ext I; simp [Finset.mem_powersetCard]]
  simp_rw [norm_starProjection_coordSubspace_sq]
  have hswap : ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∑ i ∈ I, (v i) ^ 2 =
      ∑ i : Fin n,
        ((((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun I ↦ i ∈ I)).card : ℝ) *
          (v i) ^ 2 := by
    calc ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m, ∑ i ∈ I, (v i) ^ 2
        = ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            ∑ i : Fin n, (if i ∈ I then (v i) ^ 2 else 0) :=
          Finset.sum_congr rfl fun I _ ↦ by rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ = ∑ i : Fin n, ∑ I ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
            (if i ∈ I then (v i) ^ 2 else 0) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ ↦ by
            rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  have hchoose_pos : (0 : ℝ) < Nat.choose n m := Nat.cast_pos.mpr (Nat.choose_pos hm)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hterm : ∀ i : Fin n, (Nat.choose n m : ℝ)⁻¹ *
      (((((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun I ↦ i ∈ I)).card : ℝ) *
        (v i) ^ 2) = (m : ℝ) / n * (v i) ^ 2 := fun i ↦ by
    have hnat : ((((Finset.univ : Finset (Fin n)).powersetCard m).filter
        (fun I ↦ i ∈ I)).card : ℝ) * n = (m : ℝ) * Nat.choose n m := by
      exact_mod_cast card_filter_mem_powersetCard i
    have hdiv : (Nat.choose n m : ℝ)⁻¹ *
        ((((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun I ↦ i ∈ I)).card : ℝ) =
        (m : ℝ) / n := by rw [inv_mul_eq_div, div_eq_div_iff hchoose_pos.ne' hn_pos.ne']; linarith
    rw [← mul_assoc, hdiv]
  simp_rw [hterm, ← Finset.mul_sum]; rw [EuclideanSpace.real_norm_sq_eq]

/-- The uniform probability measure over all `m`-element subsets of `Fin n`. -/
noncomputable def uniformCoordMeasure (n m : ℕ) : Measure (Finset (Fin n)) :=
  (Nat.choose n m : ℝ≥0∞)⁻¹ •
    ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m), Measure.dirac I

/-- Definitional unfolding of `uniformCoordMeasure`. -/
theorem uniformCoordMeasure_def (n m : ℕ) :
    uniformCoordMeasure n m = (Nat.choose n m : ℝ≥0∞)⁻¹ •
      ∑ I ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m),
        Measure.dirac I := by rfl

private lemma sum_dirac_univ {X : Type*} [MeasurableSpace X] (s : Finset X) :
    (∑ x ∈ s, Measure.dirac x) Set.univ = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, add_apply, ih, Finset.card_insert_of_notMem ha,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, Nat.cast_add,
      Nat.cast_one, add_comm]

/-- For `m ≤ n`, `uniformCoordMeasure n m` is a probability measure on `Finset (Fin n)`. -/
theorem isProbabilityMeasure_uniformCoordMeasure {n m : ℕ} (hm : m ≤ n) :
    IsProbabilityMeasure (uniformCoordMeasure n m) := by
  refine ⟨?_⟩
  have hfilter : ((Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m)).card =
      Nat.choose n m := by
    rw [show (Finset.univ : Finset (Finset (Fin n))).filter (fun I ↦ I.card = m) =
      (Finset.univ : Finset (Fin n)).powersetCard m by ext I; simp [Finset.mem_powersetCard],
      Finset.card_powersetCard, Finset.card_fin]
  rw [uniformCoordMeasure_def, smul_apply, sum_dirac_univ, hfilter, smul_eq_mul]
  exact ENNReal.inv_mul_cancel
    (Nat.cast_ne_zero.mpr (Nat.choose_pos hm).ne') (ENNReal.natCast_ne_top _)

/-- Joint Borel measurability of `(I, v) ↦ (coordSubspace I).starProjection v`. -/
theorem measurable_starProjection_coordSubspace (n : ℕ) :
    Measurable fun p : Finset (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (coordSubspace p.1).starProjection p.2 := by
  rw [show (fun p : Finset (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (coordSubspace p.1).starProjection p.2) = ⇑(EuclideanSpace.equiv (Fin n) ℝ).symm ∘
        fun p i ↦ if i ∈ p.1 then p.2 i else 0 by
    ext p i; exact starProjection_coordSubspace_apply p.1 p.2 i]
  refine (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
    (measurable_pi_iff.mpr fun i ↦ ?_)
  have hsnd : Measurable fun p : Finset (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.2 := measurable_snd
  exact Measurable.ite ((measurableSet_mem_finset i).preimage measurable_fst)
    ((EuclideanSpace.proj i).continuous.measurable.comp hsnd) measurable_const

/-- Integral form of the uniform coordinate subspace projection law under `uniformCoordMeasure`. -/
theorem integral_norm_starProjection_coordSubspace_sq {n m : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ I, ‖(coordSubspace I).starProjection v‖ ^ 2 ∂uniformCoordMeasure n m =
      (m : ℝ) / n * ‖v‖ ^ 2 := by
  rw [uniformCoordMeasure_def, integral_smul_measure,
    integral_finsetSum_measure (fun I _ ↦ integrable_dirac (by simp))]
  rw [Finset.sum_congr rfl (fun I _ ↦ integral_dirac _ I), ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul]
  exact inv_choose_mul_sum_norm_starProjection_coordSubspace_sq hn hm v
end CoordSubspace

section GaussianSubspace
/-- Parseval trace identity: `∑ i, ‖K.starProjection (b i)‖ ^ 2 = Module.finrank ℝ K`. -/
theorem sum_norm_starProjection_orthonormalBasis_sq {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (b : OrthonormalBasis ι ℝ E) (K : Submodule ℝ E) :
    ∑ i : ι, ‖K.starProjection (b i)‖ ^ 2 = (Module.finrank ℝ K : ℝ) := by
  let u : OrthonormalBasis (Fin (Module.finrank ℝ K)) ℝ K := stdOrthonormalBasis ℝ K
  have hexpand : ∀ i : ι, ‖K.starProjection (b i)‖ ^ 2 =
      ∑ j : Fin (Module.finrank ℝ K), ⟪(u j : E), b i⟫_ℝ ^ 2 := fun i ↦ by
    change ‖K.orthogonalProjectionOnto (b i)‖ ^ 2 = _
    rw [← u.sum_sq_inner_right (K.orthogonalProjectionOnto (b i))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have horth := K.starProjection_inner_eq_zero (b i) (u j : E) (u j).2
    rw [real_inner_comm, inner_sub_right, sub_eq_zero] at horth; exact congrArg (· ^ 2) horth.symm
  simp_rw [hexpand]; rw [Finset.sum_comm]
  have hunit : ∀ j : Fin (Module.finrank ℝ K), ∑ i : ι, ⟪(u j : E), b i⟫_ℝ ^ 2 = 1 := fun j ↦ by
    simp_rw [show ∀ i : ι, ⟪(u j : E), b i⟫_ℝ ^ 2 = ⟪b i, (u j : E)⟫_ℝ ^ 2 from
      fun i ↦ by rw [real_inner_comm]]
    rw [b.sum_sq_inner_right (u j : E), Submodule.norm_coe, u.orthonormal.1 j, one_pow]
  simp [hunit]

/-- Subspace of `EuclideanSpace ℝ (Fin n)` spanned by the `m` rows of `A : Fin m → Fin n → ℝ`. -/
noncomputable def gaussianSubspace {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℝ (Set.range fun r : Fin m ↦ WithLp.toLp 2 (A r))

/-- Definitional unfolding of `gaussianSubspace`. -/
theorem gaussianSubspace_def {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    gaussianSubspace A =
      Submodule.span ℝ (Set.range fun r : Fin m ↦ WithLp.toLp 2 (A r)) := by rfl

/-- Exact identification of `Module.finrank ℝ (gaussianSubspace A)` with `(Matrix.of A).rank`. -/
theorem finrank_gaussianSubspace_eq_rank {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    Module.finrank ℝ (gaussianSubspace A) = (Matrix.of A).rank := by
  let e := (EuclideanSpace.equiv (Fin n) ℝ).symm.toLinearEquiv
  have hmap : gaussianSubspace A =
      (Submodule.span ℝ (Set.range (Matrix.of A).row)).map e.toLinearMap := by
    rw [gaussianSubspace_def, LinearMap.map_span, ← Set.range_comp]; rfl
  rw [hmap, LinearEquiv.finrank_map_eq, (Matrix.of A).rank_eq_finrank_span_row]

/-- Every `gaussianSubspace A` generated by `m` rows has dimension at most `m`. -/
theorem finrank_gaussianSubspace_le {m n : ℕ} (A : Fin m → Fin n → ℝ) :
    Module.finrank ℝ (gaussianSubspace A) ≤ m := by
  rw [finrank_gaussianSubspace_eq_rank]; exact Matrix.rank_le_height (Matrix.of A)

/-- The standard i.i.d. Gaussian matrix distribution on `Fin m → Fin n → ℝ`. -/
noncomputable def gaussianMatrixMeasure (m n : ℕ) : Measure (Fin m → Fin n → ℝ) :=
  Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1

/-- Definitional unfolding of `gaussianMatrixMeasure`. -/
theorem gaussianMatrixMeasure_def (m n : ℕ) :
    gaussianMatrixMeasure m n =
      Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1 := by rfl

/-- `gaussianMatrixMeasure m n` is a probability measure for all `m, n : ℕ`. -/
instance instIsProbabilityMeasureGaussianMatrixMeasure (m n : ℕ) :
    IsProbabilityMeasure (gaussianMatrixMeasure m n) := by
  rw [gaussianMatrixMeasure_def]; infer_instance

/-- Under `gaussianMatrixMeasure m n`, when `m ≤ n`, `gaussianSubspace A` has dimension `m` a.e. -/
theorem ae_finrank_gaussianSubspace_eq {m n : ℕ} (hm : m ≤ n) :
    ∀ᵐ A ∂gaussianMatrixMeasure m n, Module.finrank ℝ (gaussianSubspace A) = m := by
  rw [gaussianMatrixMeasure_def]
  filter_upwards [TauCeti.Probability.ae_rank_eq_min_pi_gaussianReal
    (0 : Matrix (Fin m) (Fin n) ℝ) (fun _ _ ↦ (1 : ℝ≥0)) (fun _ _ ↦ one_ne_zero)] with A hA
  rw [finrank_gaussianSubspace_eq_rank, hA, Fintype.card_fin, Fintype.card_fin, Nat.min_eq_left hm]

private lemma starProjection_span_range_eq_sum_gramSchmidtNormed {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (f : Fin m → E) (v : E) :
    (Submodule.span ℝ (Set.range f)).starProjection v =
      ∑ i : Fin m, ⟪InnerProductSpace.gramSchmidtNormed ℝ f i, v⟫_ℝ •
        InnerProductSpace.gramSchmidtNormed ℝ f i := by
  let u := InnerProductSpace.gramSchmidtNormed ℝ f
  have hspan := (InnerProductSpace.span_gramSchmidtNormed_range f).trans
    (InnerProductSpace.span_gramSchmidt ℝ f)
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero ?_ fun w hw ↦ ?_
  · rw [← hspan]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  · rw [← hspan] at hw
    refine Submodule.span_induction ?_ (by simp)
      (fun x y _ _ hx hy ↦ by rw [inner_add_right, hx, hy, add_zero])
      (fun c x _ hx ↦ by rw [inner_smul_right, hx, mul_zero]) hw
    rintro _ ⟨j, rfl⟩; rw [inner_sub_left, sum_inner]
    have hsum : ∑ i : Fin m, ⟪⟪u i, v⟫_ℝ • u i, u j⟫_ℝ = ⟪u j, v⟫_ℝ * ⟪u j, u j⟫_ℝ := by
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_left, RCLike.conj_to_real]
      · intro i _ hij
        have horth := InnerProductSpace.gramSchmidt_orthogonal ℝ f hij
        simp [u, InnerProductSpace.gramSchmidtNormed, inner_smul_left, inner_smul_right, horth]
      · exact fun hnot ↦ absurd (Finset.mem_univ j) hnot
    rw [hsum]
    by_cases huj : u j = 0
    · dsimp only [u] at huj ⊢; simp [huj]
    · rw [real_inner_self_eq_norm_sq, InnerProductSpace.gramSchmidtNormed_unit_length' huj,
        one_pow, mul_one, real_inner_comm, sub_self]

private lemma measurable_gramSchmidt_fin {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {m : ℕ} (i : Fin m) :
    Measurable fun f : Fin m → E ↦ InnerProductSpace.gramSchmidt ℝ f i := by
  refine wellFounded_lt.induction
    (C := fun k : Fin m ↦ Measurable fun f : Fin m → E ↦ InnerProductSpace.gramSchmidt ℝ f k)
    i fun k ih ↦ ?_
  rw [show (fun f : Fin m → E ↦ InnerProductSpace.gramSchmidt ℝ f k) = fun f ↦
      f k - ∑ j ∈ Finset.Iio k, (⟪InnerProductSpace.gramSchmidt ℝ f j, f k⟫_ℝ /
        ‖InnerProductSpace.gramSchmidt ℝ f j‖ ^ 2) • InnerProductSpace.gramSchmidt ℝ f j from
    funext fun f ↦ eq_sub_of_add_eq (InnerProductSpace.gramSchmidt_def'' ℝ f k).symm]
  have hfk : Measurable fun f : Fin m → E ↦ f k := measurable_pi_apply k
  refine hfk.sub (Finset.measurable_sum (Finset.Iio k) fun j hj ↦ ?_)
  have hgj := ih j (Finset.mem_Iio.mp hj)
  exact (((continuous_inner (𝕜 := ℝ) (E := E)).measurable.comp (hgj.prodMk hfk)).div
    ((continuous_norm.pow 2).measurable.comp hgj)).smul hgj

/-- Joint Borel measurability of `(A, v) ↦ (gaussianSubspace A).starProjection v`. -/
theorem measurable_starProjection_gaussianSubspace (m n : ℕ) :
    Measurable fun p : (Fin m → Fin n → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      (gaussianSubspace p.1).starProjection p.2 := by
  let rowToLp : (Fin m → Fin n → ℝ) → (Fin m → EuclideanSpace ℝ (Fin n)) :=
    fun A r ↦ WithLp.toLp 2 (A r)
  have hrow : Measurable rowToLp := measurable_pi_iff.mpr fun r ↦
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable.comp
      (measurable_pi_apply r : Measurable fun A : Fin m → Fin n → ℝ ↦ A r)
  have hgs : ∀ i : Fin m, Measurable fun A : Fin m → Fin n → ℝ ↦
      InnerProductSpace.gramSchmidtNormed ℝ (rowToLp A) i := fun i ↦ by
    have hg := (measurable_gramSchmidt_fin i).comp hrow
    exact ((continuous_norm.measurable.comp hg).inv).smul hg
  rw [show (fun p : (Fin m → Fin n → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      (gaussianSubspace p.1).starProjection p.2) = fun p ↦ ∑ i : Fin m,
        ⟪InnerProductSpace.gramSchmidtNormed ℝ (rowToLp p.1) i, p.2⟫_ℝ •
          InnerProductSpace.gramSchmidtNormed ℝ (rowToLp p.1) i by
    ext p j
    rw [gaussianSubspace_def, starProjection_span_range_eq_sum_gramSchmidtNormed (rowToLp p.1) p.2]]
  refine Finset.measurable_sum Finset.univ fun i _ ↦ ?_
  have hu : Measurable fun p : (Fin m → Fin n → ℝ) × EuclideanSpace ℝ (Fin n) ↦
      InnerProductSpace.gramSchmidtNormed ℝ (rowToLp p.1) i := (hgs i).comp measurable_fst
  have hsnd : Measurable fun p : (Fin m → Fin n → ℝ) × EuclideanSpace ℝ (Fin n) ↦ p.2 :=
    measurable_snd
  exact ((continuous_inner (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin n))).measurable.comp
    (hu.prodMk hsnd)).smul hu

/-- Integrability of `A ↦ ‖(gaussianSubspace A).starProjection v‖ ^ 2` under
`gaussianMatrixMeasure m n`. -/
theorem integrable_norm_starProjection_gaussianSubspace_sq (m n : ℕ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun A ↦ ‖(gaussianSubspace A).starProjection v‖ ^ 2)
      (gaussianMatrixMeasure m n) := by
  have hm := (continuous_norm.pow 2).measurable.comp
    (measurable_comp₂ (F := fun A w ↦ (gaussianSubspace A).starProjection w)
      (measurable_starProjection_gaussianSubspace m n)
      (measurable_id : Measurable (id : (Fin m → Fin n → ℝ) → _))
      (measurable_const : Measurable fun _ : Fin m → Fin n → ℝ ↦ v))
  exact integrable_of_measurable_and_bdd hm 0 (‖v‖ ^ 2) fun A ↦
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (Submodule.norm_starProjection_apply_le _ v) 2⟩

/-- Orthogonal equivariance of the expected squared projection norm under
`gaussianMatrixMeasure m n`. -/
theorem integral_norm_starProjection_gaussianSubspace_map_sq (m n : ℕ)
    (U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (v : EuclideanSpace ℝ (Fin n)) :
    ∫ A, ‖(gaussianSubspace A).starProjection (U v)‖ ^ 2 ∂gaussianMatrixMeasure m n =
      ∫ A, ‖(gaussianSubspace A).starProjection v‖ ^ 2 ∂gaussianMatrixMeasure m n := by
  let rowEquiv : (Fin n → ℝ) ≃ᵐ (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin n) ℝ).symm.toHomeomorph.toMeasurableEquiv.trans
      (U.toHomeomorph.toMeasurableEquiv.trans
        (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph.toMeasurableEquiv)
  have hrow_mp : MeasurePreserving rowEquiv (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
    have htoLp : Measurable (WithLp.toLp 2 : (Fin n → ℝ) → EuclideanSpace ℝ (Fin n)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous.measurable
    have hofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin n) → (Fin n → ℝ)) :=
      (EuclideanSpace.equiv (Fin n) ℝ).continuous.measurable
    have hU : Measurable (U : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :=
      U.continuous.measurable
    refine ⟨rowEquiv.measurable, ?_⟩
    have hcomp : (rowEquiv : (Fin n → ℝ) → Fin n → ℝ) = WithLp.ofLp ∘ (⇑U ∘ WithLp.toLp 2) := rfl
    rw [hcomp, ← Measure.map_map hofLp (hU.comp htoLp), ← Measure.map_map hU htoLp,
      ProbabilityTheory.map_pi_eq_stdGaussian, ProbabilityTheory.stdGaussian_map U,
      ← ProbabilityTheory.map_pi_eq_stdGaussian, Measure.map_map hofLp htoLp]
    simp only [Function.comp_def, Measure.map_id']
  let matEquiv := MeasurableEquiv.arrowCongr' (Equiv.refl (Fin m)) rowEquiv
  have hmp : MeasurePreserving matEquiv
      (gaussianMatrixMeasure m n) (gaussianMatrixMeasure m n) := by
    rw [gaussianMatrixMeasure_def]
    exact MeasureTheory.measurePreserving_arrowCongr' _ _ (Equiv.refl (Fin m)) rowEquiv
      fun _ ↦ hrow_mp
  rw [← hmp.integral_comp' (fun A ↦ ‖(gaussianSubspace A).starProjection (U v)‖ ^ 2)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A ↦ ?_)
  have hsub : gaussianSubspace (matEquiv A) =
      (gaussianSubspace A).map U.toLinearIsometry.toLinearMap := by
    rw [gaussianSubspace_def, gaussianSubspace_def, Submodule.map_span]
    congr 1; ext y; simp only [Set.mem_range, Set.mem_image]
    exact ⟨fun ⟨r, hr⟩ ↦ ⟨WithLp.toLp 2 (A r), ⟨r, rfl⟩, hr⟩, fun ⟨_, ⟨r, rfl⟩, hr⟩ ↦ ⟨r, hr⟩⟩
  have hproj : (gaussianSubspace (matEquiv A)).starProjection (U v) =
      U ((gaussianSubspace A).starProjection v) := by
    rw [hsub]; exact (U.toLinearIsometry.map_starProjection (gaussianSubspace A) v).symm
  change ‖(gaussianSubspace (matEquiv A)).starProjection (U v)‖ ^ 2 =
    ‖(gaussianSubspace A).starProjection v‖ ^ 2
  rw [hproj, U.norm_map]

/-- Exact Gaussian Grassmannian $m$-subspace projection law (`1 ≤ n`, `m ≤ n`). -/
theorem integral_norm_starProjection_gaussianSubspace_sq {m n : ℕ}
    (hn : 1 ≤ n) (hm : m ≤ n) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ A, ‖(gaussianSubspace A).starProjection v‖ ^ 2 ∂gaussianMatrixMeasure m n =
      (m : ℝ) / n * ‖v‖ ^ 2 := by
  by_cases hv : v = 0
  · simp [hv]
  · let u : EuclideanSpace ℝ (Fin n) := ‖v‖⁻¹ • v
    have hu_norm : ‖u‖ = 1 := norm_smul_inv_norm hv
    have hv_eq : v = ‖v‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hv)]
    have hscale : ∫ A, ‖(gaussianSubspace A).starProjection v‖ ^ 2 ∂gaussianMatrixMeasure m n =
        ‖v‖ ^ 2 * ∫ A, ‖(gaussianSubspace A).starProjection u‖ ^ 2 ∂gaussianMatrixMeasure m n := by
      rw [show (fun A : Fin m → Fin n → ℝ ↦ ‖(gaussianSubspace A).starProjection v‖ ^ 2) =
          fun A ↦ ‖v‖ ^ 2 * ‖(gaussianSubspace A).starProjection u‖ ^ 2 by
        ext A; conv_lhs => rw [hv_eq]
        rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs], integral_const_mul]
    let b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
      EuclideanSpace.basisFun (Fin n) ℝ
    have hconst : ∀ i : Fin n,
        ∫ A, ‖(gaussianSubspace A).starProjection (b i)‖ ^ 2 ∂gaussianMatrixMeasure m n =
          ∫ A, ‖(gaussianSubspace A).starProjection u‖ ^ 2 ∂gaussianMatrixMeasure m n := fun i ↦ by
      have hUu : Submodule.reflection (ℝ ∙ (u - b i))ᗮ u = b i :=
        Submodule.reflection_sub (by rw [hu_norm, b.orthonormal.1 i])
      rw [← hUu]; exact integral_norm_starProjection_gaussianSubspace_map_sq m n _ u
    have hsum_lhs : ∑ i : Fin n,
        ∫ A, ‖(gaussianSubspace A).starProjection (b i)‖ ^ 2 ∂gaussianMatrixMeasure m n =
        (m : ℝ) := by
      rw [← integral_finsetSum Finset.univ
        (fun i _ ↦ integrable_norm_starProjection_gaussianSubspace_sq m n (b i))]
      have hae : ∀ᵐ A ∂gaussianMatrixMeasure m n,
          (∑ i : Fin n, ‖(gaussianSubspace A).starProjection (b i)‖ ^ 2) = (m : ℝ) := by
        filter_upwards [ae_finrank_gaussianSubspace_eq hm] with A hA
        rw [sum_norm_starProjection_orthonormalBasis_sq b (gaussianSubspace A), hA]
      rw [integral_congr_ae hae]; simp
    have hsum_rhs : ∑ i : Fin n,
        ∫ A, ‖(gaussianSubspace A).starProjection (b i)‖ ^ 2 ∂gaussianMatrixMeasure m n =
        (n : ℝ) * ∫ A, ‖(gaussianSubspace A).starProjection u‖ ^ 2 ∂gaussianMatrixMeasure m n := by
      simp_rw [hconst]; rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hu_int : ∫ A, ‖(gaussianSubspace A).starProjection u‖ ^ 2 ∂gaussianMatrixMeasure m n =
        (m : ℝ) / n := by rw [eq_div_iff hn_pos.ne']; linarith [hsum_lhs, hsum_rhs]
    rw [hscale, hu_int]; ring

/-- Nonconvex global stationarity rate for i.i.d. Gaussian Grassmannian $m$-subspaces. -/
theorem integral_inf'_norm_gradient_sq_gaussianSubspace_le {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (∇ f)) {α f_star : ℝ} (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1)
    (hf_star : ∀ y, f_star ≤ f y) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℕ} (hT : 1 ≤ T) :
    ∫ A : Fin T → Fin m → Fin n → ℝ,
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ‖∇ f (subspaceGradIter f (finSubspaceSeq gaussianSubspace A)
            (fun _ ↦ α) x₀ k)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin T ↦ gaussianMatrixMeasure m n) ≤
      2 * (f x₀ - f_star) / (α * ((m : ℝ) / n) * T) := by
  have hn : 1 ≤ n := hm_pos.trans hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact integral_inf'_norm_gradient_sq_subspaceGradIter_pi_le (gaussianMatrixMeasure m n)
    (measurable_starProjection_gaussianSubspace m n) hf hL hα hLα (div_pos hm' hn') hf_star
    (fun v ↦ (integral_norm_starProjection_gaussianSubspace_sq hn hm v).ge) x₀ hT

/-- Nonconvex global stationarity rate for i.i.d. uniform $m$-coordinate subspaces. -/
theorem integral_inf'_norm_gradient_sq_coordSubspace_le {m n : ℕ} (hm_pos : 1 ≤ m) (hm : m ≤ n)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ≥0} (hf : Differentiable ℝ f)
    (hL : LipschitzWith L (∇ f)) {α f_star : ℝ} (hα : 0 < α) (hLα : (L : ℝ) * α ≤ 1)
    (hf_star : ∀ y, f_star ≤ f y) (x₀ : EuclideanSpace ℝ (Fin n)) {T : ℕ} (hT : 1 ≤ T) :
    ∫ I : Fin T → Finset (Fin n),
        (Finset.range T).inf' (Finset.nonempty_range_iff.mpr (by omega))
          (fun k ↦ ‖∇ f (subspaceGradIter f (finSubspaceSeq coordSubspace I)
            (fun _ ↦ α) x₀ k)‖ ^ 2)
        ∂(Measure.pi fun _ : Fin T ↦ uniformCoordMeasure n m) ≤
      2 * (f x₀ - f_star) / (α * ((m : ℝ) / n) * T) := by
  let _ : IsProbabilityMeasure (uniformCoordMeasure n m) :=
    isProbabilityMeasure_uniformCoordMeasure hm
  have hn : 1 ≤ n := hm_pos.trans hm
  have hm' : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hn' : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  exact integral_inf'_norm_gradient_sq_subspaceGradIter_pi_le (uniformCoordMeasure n m)
    (measurable_starProjection_coordSubspace n) hf hL hα hLα (div_pos hm' hn') hf_star
    (fun v ↦ (integral_norm_starProjection_coordSubspace_sq hn hm v).ge) x₀ hT
end GaussianSubspace

/-! ### 5. Dimension-Span Lower Bound and Quadratic Sharpness -/
section SpanDimBound
/-- Cumulative span dimension bound `Module.finrank ℝ ↥(⨆ j ∈ Finset.range T, S j) ≤ T * m`. -/
theorem finrank_biSup_range_le {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {S : ℕ → Submodule ℝ E} {T m : ℕ} (hS : ∀ k < T, Module.finrank ℝ (S k) ≤ m) :
    Module.finrank ℝ ↥(⨆ j ∈ Finset.range T, S j) ≤ T * m := by
  induction T with
  | zero =>
    have hbot : (⨆ j ∈ Finset.range 0, S j) = ⊥ := by simp
    rw [hbot, finrank_bot]; omega
  | succ T ih =>
    rw [Finset.range_add_one, Finset.iSup_insert]
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (S T) (⨆ j ∈ Finset.range T, S j)
    have hST := hS T (Nat.lt_succ_self T)
    have hprev := ih fun k hk ↦ hS k (Nat.lt_succ_of_lt hk)
    have hmul : (T + 1) * m = T * m + m := Nat.succ_mul T m
    omega
end SpanDimBound

section SpanHilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Every iterate `k ≤ T` satisfies `subspaceGradIter f S α x₀ k - x₀ ∈ ⨆ j ∈ Finset.range T, S j`.
-/
theorem subspaceGradIter_sub_mem_biSup (f : E → ℝ) (S : ℕ → Submodule ℝ E)
    [∀ k, (S k).HasOrthogonalProjection] (α : ℕ → ℝ) (x₀ : E) {T k : ℕ} (hk : k ≤ T) :
    subspaceGradIter f S α x₀ k - x₀ ∈ ⨆ j ∈ Finset.range T, S j := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_le hk
    have hstep_mem := (le_biSup S (Finset.mem_range.mpr hk_lt))
      (subspaceGradStep_sub_mem f (S k) (α k) (subspaceGradIter f S α x₀ k))
    rw [show subspaceGradIter f S α x₀ (k + 1) - x₀ =
        (subspaceGradStep f (S k) (α k) (subspaceGradIter f S α x₀ k) -
          subspaceGradIter f S α x₀ k) + (subspaceGradIter f S α x₀ k - x₀) by
      simp only [subspaceGradIter_succ]; abel]
    exact Submodule.add_mem _ hstep_mem (ih hk_lt.le)

private lemma hasGradientAt_half_norm_sq (x : E) : HasGradientAt (fun y : E ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun y : E ↦ ‖y‖ ^ 2 / 2) = fun y : E ↦ (1 / 2 : ℝ) * ⟪y, y⟫_ℝ by
      ext y; rw [real_inner_self_eq_norm_sq]; ring]
  have h1 := ((hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)).const_mul (1 / 2 : ℝ)
  have heq : InnerProductSpace.toDual ℝ E x = (1 / 2 : ℝ) • ((fderivInnerCLM ℝ (x, x)).comp
      ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) := by
    ext d; simp only [InnerProductSpace.toDual_apply_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
      fderivInnerCLM_apply, smul_eq_mul]; rw [real_inner_comm d x]; ring
  rwa [heq]

private lemma gradient_half_norm_sq (x : E) : ∇ (fun y : E ↦ ‖y‖ ^ 2 / 2) x = x :=
  (hasGradientAt_half_norm_sq x).gradient

/-- Unit-step subspace update on `f x = ‖x‖ ^ 2 / 2` equals `Kᗮ.starProjection x`. -/
theorem subspaceGradStep_half_norm_sq_one (K : Submodule ℝ E) [K.HasOrthogonalProjection] (x : E) :
    subspaceGradStep (fun y : E ↦ ‖y‖ ^ 2 / 2) K 1 x = Kᗮ.starProjection x := by
  rw [subspaceGradStep_apply, gradient_half_norm_sq, one_smul,
    ← Submodule.starProjection_orthogonal_val]

/-- Exact Pythagorean squared-gradient identity after one unit-step update on `f x = ‖x‖ ^ 2 / 2`.
-/
theorem norm_gradient_subspaceGradStep_half_norm_sq_one (K : Submodule ℝ E)
    [K.HasOrthogonalProjection] (x : E) :
    ‖∇ (fun y : E ↦ ‖y‖ ^ 2 / 2) (subspaceGradStep (fun y : E ↦ ‖y‖ ^ 2 / 2) K 1 x)‖ ^ 2 =
      ‖x‖ ^ 2 - ‖K.starProjection x‖ ^ 2 := by
  rw [subspaceGradStep_half_norm_sq_one, gradient_half_norm_sq]
  have horth : ⟪K.starProjection x, Kᗮ.starProjection x⟫_ℝ = 0 :=
    (K.mem_orthogonal (Kᗮ.starProjection x)).mp (Kᗮ.starProjection_apply_mem x)
      (K.starProjection x) (K.starProjection_apply_mem x)
  have hpyth : ‖x‖ * ‖x‖ = ‖K.starProjection x‖ * ‖K.starProjection x‖ +
      ‖Kᗮ.starProjection x‖ * ‖Kᗮ.starProjection x‖ := by
    conv_lhs => rw [show x = K.starProjection x + Kᗮ.starProjection x by
      rw [Submodule.starProjection_orthogonal_val]; abel]
    exact norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
  nlinarith [sq (‖x‖), sq (‖K.starProjection x‖), sq (‖Kᗮ.starProjection x‖), hpyth]
end SpanHilbert

section SpanLowerBoundAndSharpness
/-- Dimension-span lower bound on `EuclideanSpace ℝ (Fin n)` when `T * m < n`. -/
theorem exists_unit_forall_norm_gradient_subspaceGradIter_eq_one {n T m : ℕ}
    (hTm : T * m < n) (S : ℕ → Submodule ℝ (EuclideanSpace ℝ (Fin n)))
    (hS : ∀ k < T, Module.finrank ℝ (S k) ≤ m) (α : ℕ → ℝ) :
    ∃ x₀ : EuclideanSpace ℝ (Fin n), ‖x₀‖ = 1 ∧ x₀ ∈ (⨆ j ∈ Finset.range T, S j)ᗮ ∧
      ∀ k ≤ T, ‖∇ (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 / 2)
        (subspaceGradIter (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 / 2) S α x₀ k)‖ = 1 := by
  let W : Submodule ℝ (EuclideanSpace ℝ (Fin n)) := ⨆ j ∈ Finset.range T, S j
  have hfinW : Module.finrank ℝ W ≤ T * m := finrank_biSup_range_le hS
  have hsum : Module.finrank ℝ W + Module.finrank ℝ Wᗮ = n := by
    simpa [finrank_euclideanSpace_fin] using W.finrank_add_finrank_orthogonal
  have hnt : Nontrivial Wᗮ := Module.nontrivial_of_finrank_pos (by omega : 0 < Module.finrank ℝ Wᗮ)
  obtain ⟨w, hw⟩ := exists_ne (0 : Wᗮ)
  let x₀ : EuclideanSpace ℝ (Fin n) := ‖(w : EuclideanSpace ℝ (Fin n))‖⁻¹ • (w : _)
  have hx₀_norm : ‖x₀‖ = 1 := norm_smul_inv_norm (fun h0 ↦ hw (Subtype.ext h0))
  have hx₀_mem : x₀ ∈ Wᗮ := Wᗮ.smul_mem _ w.2
  refine ⟨x₀, hx₀_norm, hx₀_mem, ?_⟩
  suffices hfixed : ∀ k ≤ T,
      subspaceGradIter (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖x‖ ^ 2 / 2) S α x₀ k = x₀ by
    intro k hk; rw [hfixed k hk, gradient_half_norm_sq, hx₀_norm]
  intro k hk; induction k with
  | zero => rfl
  | succ k ih =>
    have hk_lt : k < T := Nat.lt_of_succ_le hk
    rw [subspaceGradIter_succ, ih hk_lt.le, subspaceGradStep_apply, gradient_half_norm_sq]
    have hx₀_Sk := Submodule.orthogonal_le (le_biSup S (Finset.mem_range.mpr hk_lt)) hx₀_mem
    have hproj0 : (S k).starProjection x₀ = 0 := by
      rw [Submodule.starProjection_apply, Submodule.coe_eq_zero,
        Submodule.orthogonalProjectionOnto_eq_zero_iff]; exact hx₀_Sk
    simp [hproj0]

/-- Exact `T`-step expected squared-gradient contraction `(1 - ρ) ^ T * ‖x₀‖ ^ 2` on
`f x = ‖x‖ ^ 2 / 2` with step size `α = 1` for any i.i.d. subspace law `μ_sub` with factor `ρ`. -/
theorem integral_norm_gradient_sq_half_norm_sq_pi {Θ E : Type*} [MeasurableSpace Θ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (μ_sub : Measure Θ) [IsProbabilityMeasure μ_sub] {subspaceOf : Θ → Submodule ℝ E}
    (hmeas_proj : Measurable fun p : Θ × E ↦ (subspaceOf p.1).starProjection p.2)
    {ρ : ℝ} (hsub_eq : ∀ v : E, ∫ θ, ‖(subspaceOf θ).starProjection v‖ ^ 2 ∂μ_sub = ρ * ‖v‖ ^ 2)
    (x₀ : E) (T : ℕ) :
    ∫ θ : Fin T → Θ,
        ‖∇ (fun y : E ↦ ‖y‖ ^ 2 / 2)
          (subspaceGradIter (fun y : E ↦ ‖y‖ ^ 2 / 2) (finSubspaceSeq subspaceOf θ)
            (fun _ ↦ 1) x₀ T)‖ ^ 2
        ∂(Measure.pi fun _ : Fin T ↦ μ_sub) = (1 - ρ) ^ T * ‖x₀‖ ^ 2 := by
  let f : E → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  have hL : LipschitzWith 1 (∇ f) := by
    rw [show ∇ f = id from funext gradient_half_norm_sq]; exact LipschitzWith.id
  have hnorm_le : ∀ {M : ℕ} (θ : Fin M → Θ) (k : ℕ),
      ‖subspaceGradIter f (finSubspaceSeq subspaceOf θ) (fun _ ↦ 1) x₀ k‖ ≤ ‖x₀‖ := by
    intro M θ k; induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [subspaceGradIter_succ]
      change ‖subspaceGradStep (fun y : E ↦ ‖y‖ ^ 2 / 2) (finSubspaceSeq subspaceOf θ k) 1 _‖ ≤ ‖x₀‖
      rw [subspaceGradStep_half_norm_sq_one]
      exact (Submodule.norm_starProjection_apply_le _ _).trans ih
  induction T with
  | zero => simp [gradient_half_norm_sq]
  | succ T ih =>
    obtain ⟨θ₀⟩ : Nonempty Θ := nonempty_of_isProbabilityMeasure μ_sub
    let π_succ : Measure (Fin (T + 1) → Θ) := Measure.pi fun _ : Fin (T + 1) ↦ μ_sub
    let x_T : (Fin (T + 1) → Θ) → E := fun θ ↦
      subspaceGradIter f (finSubspaceSeq subspaceOf θ) (fun _ ↦ 1) x₀ T
    have hxT_meas := measurable_subspaceGradIter_finSubspaceSeq hL hmeas_proj (fun _ ↦ 1) x₀
      (T + 1) T (Nat.le_succ T)
    have hstep_pt : ∀ θ : Fin (T + 1) → Θ,
        ‖∇ (fun y : E ↦ ‖y‖ ^ 2 / 2)
          (subspaceGradIter (fun y : E ↦ ‖y‖ ^ 2 / 2) (finSubspaceSeq subspaceOf θ)
            (fun _ ↦ 1) x₀ (T + 1))‖ ^ 2 =
        ‖x_T θ‖ ^ 2 - ‖(subspaceOf (θ (Fin.last T))).starProjection (x_T θ)‖ ^ 2 := fun θ ↦ by
      rw [subspaceGradIter_succ, finSubspaceSeq_of_lt _ _ (Nat.lt_succ_self T)]
      exact norm_gradient_subspaceGradStep_half_norm_sq_one _ (x_T θ)
    have h1_int : Integrable (fun θ ↦ ‖x_T θ‖ ^ 2) π_succ :=
      integrable_of_measurable_and_bdd ((continuous_norm.pow 2).measurable.comp hxT_meas)
        0 (‖x₀‖ ^ 2) fun θ ↦ ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (hnorm_le θ T) 2⟩
    have hlast_meas : Measurable fun θ : Fin (T + 1) → Θ ↦ θ (Fin.last T) :=
      measurable_pi_apply (Fin.last T)
    have h2_int : Integrable
        (fun θ ↦ ‖(subspaceOf (θ (Fin.last T))).starProjection (x_T θ)‖ ^ 2) π_succ :=
      integrable_of_measurable_and_bdd
        ((continuous_norm.pow 2).measurable.comp
          (measurable_comp₂ (F := fun s v ↦ (subspaceOf s).starProjection v)
            hmeas_proj hlast_meas hxT_meas))
        0 (‖x₀‖ ^ 2) fun θ ↦ ⟨sq_nonneg _, (pow_le_pow_left₀ (norm_nonneg _)
          (Submodule.norm_starProjection_apply_le _ _) 2).trans
          (pow_le_pow_left₀ (norm_nonneg _) (hnorm_le θ T) 2)⟩
    have hdis := integral_norm_starProjection_pi_disintegrate μ_sub hmeas_proj (Fin.last T)
      hxT_meas (ρ := ρ) (fun θ ↦ pow_le_pow_left₀ (norm_nonneg _) (hnorm_le θ T) 2)
      fun θ₁ θ₂ hne ↦ subspaceGradIter_congr_of_lt f x₀ (fun j hj ↦ by
        have hj_succ : j < T + 1 := Nat.lt_succ_of_lt hj
        rw [finSubspaceSeq_of_lt _ _ hj_succ, finSubspaceSeq_of_lt _ _ hj_succ,
          hne ⟨j, hj_succ⟩ (fun heq ↦ hj.ne (congrArg Fin.val heq))]) (fun _ _ ↦ rfl)
    simp_rw [hstep_pt]; rw [integral_sub h1_int h2_int, hdis.2.1 hsub_eq]
    have hprev := hdis.2.2 (fun rest ↦ subspaceGradIter f (finSubspaceSeq subspaceOf rest)
      (fun _ ↦ 1) x₀ T) fun rest ↦ ⟨θ₀, subspaceGradIter_congr_of_lt f x₀ (fun j hj ↦ by
        have hj_succ : j < T + 1 := Nat.lt_succ_of_lt hj
        rw [finSubspaceSeq_of_lt _ _ hj_succ, finSubspaceSeq_of_lt _ _ hj]
        change subspaceOf ((Fin.last T).insertNth (α := fun _ ↦ Θ) θ₀ rest ⟨j, hj_succ⟩) =
          subspaceOf (rest ⟨j, hj⟩)
        have hsucc : (⟨j, hj_succ⟩ : Fin (T + 1)) = (Fin.last T).succAbove ⟨j, hj⟩ := by
          rw [Fin.succAbove_last]; rfl
        rw [hsucc, Fin.insertNth_apply_succAbove]) (fun _ _ ↦ rfl)⟩
    have hih : ∫ rest : Fin T → Θ,
        ‖subspaceGradIter f (finSubspaceSeq subspaceOf rest) (fun _ ↦ 1) x₀ T‖ ^ 2
          ∂(Measure.pi fun _ : Fin T ↦ μ_sub) = (1 - ρ) ^ T * ‖x₀‖ ^ 2 := by
      simpa [f, gradient_half_norm_sq] using ih
    change ∫ θ, ‖x_T θ‖ ^ 2 ∂π_succ - ρ * ∫ θ, ‖x_T θ‖ ^ 2 ∂π_succ = _
    rw [hprev, hih]; ring

/-- Exact `T`-step expected squared-gradient decay `(1 - (m : ℝ) / n) ^ T * ‖x₀‖ ^ 2` on
`f x = ‖x‖ ^ 2 / 2` with step size `α = 1` under i.i.d. Gaussian Grassmannian $m$-subspaces. -/
theorem integral_norm_gradient_sq_half_norm_sq_gaussianSubspace
    {m n : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    ∫ A : Fin T → Fin m → Fin n → ℝ,
        ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2)
          (subspaceGradIter (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2)
            (finSubspaceSeq gaussianSubspace A) (fun _ ↦ 1) x₀ T)‖ ^ 2
        ∂(Measure.pi fun _ : Fin T ↦ gaussianMatrixMeasure m n) =
      (1 - (m : ℝ) / n) ^ T * ‖x₀‖ ^ 2 :=
  integral_norm_gradient_sq_half_norm_sq_pi (gaussianMatrixMeasure m n)
    (measurable_starProjection_gaussianSubspace m n)
    (integral_norm_starProjection_gaussianSubspace_sq hn hm) x₀ T

/-- Exact `T`-step expected squared-gradient decay `(1 - (m : ℝ) / n) ^ T * ‖x₀‖ ^ 2` on
`f x = ‖x‖ ^ 2 / 2` with step size `α = 1` under i.i.d. uniform $m$-coordinate subspaces. -/
theorem integral_norm_gradient_sq_half_norm_sq_coordSubspace
    {m n : ℕ} (hn : 1 ≤ n) (hm : m ≤ n) (x₀ : EuclideanSpace ℝ (Fin n)) (T : ℕ) :
    ∫ I : Fin T → Finset (Fin n),
        ‖∇ (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2)
          (subspaceGradIter (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ 2 / 2)
            (finSubspaceSeq coordSubspace I) (fun _ ↦ 1) x₀ T)‖ ^ 2
        ∂(Measure.pi fun _ : Fin T ↦ uniformCoordMeasure n m) =
      (1 - (m : ℝ) / n) ^ T * ‖x₀‖ ^ 2 := by
  let _ : IsProbabilityMeasure (uniformCoordMeasure n m) :=
    isProbabilityMeasure_uniformCoordMeasure hm
  exact integral_norm_gradient_sq_half_norm_sq_pi (uniformCoordMeasure n m)
    (measurable_starProjection_coordSubspace n)
    (integral_norm_starProjection_coordSubspace_sq hn hm) x₀ T
end SpanLowerBoundAndSharpness

end PaperLib.Optimization
