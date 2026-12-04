module

public import PaperLib.Analysis.Calculus.JacobianHessian.Matrices
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Multivariate Second-Order Taylor Remainders, Convexity, and Optimality

This module builds on the explicit Jacobian and Hessian matrix calculus in
`PaperLib.Analysis.Calculus.JacobianHessian.Matrices` to establish multivariate second-order
Taylor expansions, quantitative remainder bounds, second-order convexity and strong-convexity
characterizations, the `L`-smooth descent lemma, and second-order necessary and sufficient
optimality conditions on both coordinate spaces `ι → ℝ` and Euclidean spaces `EuclideanSpace ℝ ι`.

## Main declarations

- `CalculusMatrix.taylor2_integral_remainder`,
  `CalculusMatrix.euclidean_taylor2_integral_remainder`:
  exact second-order multivariate Taylor formula with integral Hessian remainder.
- `CalculusMatrix.taylor2_lagrange_remainder`,
  `CalculusMatrix.euclidean_taylor2_lagrange_remainder`:
  Lagrange mean-value second-order Taylor formula (`∃ θ ∈ (0, 1)`).
- `CalculusMatrix.taylor2_norm_bound`, `CalculusMatrix.euclidean_taylor2_norm_bound`,
  `CalculusMatrix.taylor2_cubic_bound`, `CalculusMatrix.euclidean_taylor2_cubic_bound`:
  quantitative quadratic `(L / 2) * ‖h‖ ^ 2` and Lipschitz-Hessian cubic `(M / 6) * ‖h‖ ^ 3`
  Taylor remainder bounds.
- `CalculusMatrix.convexOn_iff_posSemidef_hessianMat`,
  `CalculusMatrix.euclidean_convexOn_iff_posSemidef_hessianMat`:
  second-order characterization of convexity on open convex sets via PSD Hessian matrices.
- `CalculusMatrix.strongConvexOn_iff_posSemidef_euclideanHessianMat`,
  `CalculusMatrix.strongConvexOn_quad_lower_bound`:
  `m`-strong convexity characterization via `(euclideanHessianMat f x - m • 1).PosSemidef`.
- `CalculusMatrix.descent_lemma_hessian`, `CalculusMatrix.euclidean_descent_lemma_hessian`,
  `CalculusMatrix.euclidean_gradient_step_decrease`:
  `L`-smooth quadratic upper bound and one-step gradient descent decrease.
- `CalculusMatrix.posSemidef_hessianMat_of_isLocalMin`,
  `CalculusMatrix.exists_quadratic_growth_of_posDef_hessianMat`,
  `CalculusMatrix.isStrictLocalMin_of_posDef_hessianMat`:
  necessary PSD Hessian condition at local minima and sufficient PD Hessian quadratic-growth and
  strict local minimum criteria (on both `ι → ℝ` and `EuclideanSpace ℝ ι`).
-/

public section

open scoped Topology Matrix InnerProductSpace
open Filter Set

namespace CalculusMatrix

section Helpers

private lemma const_fin2_eq_vecCons {α : Type*} (v : α) : (fun _ : Fin 2 ↦ v) = ![v, v] := by
  ext k
  fin_cases k <;> rfl

private lemma integral_one_sub_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2) (1 - t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id t
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    convert h1.sub h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.sub continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma integral_one_sub_mul_zero_one : ∫ t in (0 : ℝ)..1, (1 - t) * t = 1 / 6 := by
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2 - s ^ 3 / 3) ((1 - t) * t) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) ((2 * t ^ (2 - 1)) / 2) t :=
      (hasDerivAt_pow 2 t).div_const 2
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) ((3 * t ^ (3 - 1)) / 3) t :=
      (hasDerivAt_pow 3 t).div_const 3
    convert h1.sub h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((continuous_const.sub continuous_id).mul continuous_id).intervalIntegrable 0 1)]
  norm_num

private lemma intervalIntegrable_one_sub_mul_const (c : ℝ) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) * c) MeasureTheory.volume 0 1 :=
  ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1

private lemma continuous_quadForm_matrix {ι : Type*} [Fintype ι] (v : ι → ℝ) :
    Continuous (fun M : Matrix ι ι ℝ ↦ v ⬝ᵥ (M *ᵥ v)) := by
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

private lemma intervalIntegrable_one_sub_hessian_quad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - t) * (h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h)))
      MeasureTheory.volume 0 1 := by
  have hcont : ContinuousOn (fun t : ℝ ↦ h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h)) (Set.Icc 0 1) := by
    intro t ht
    have hline : ContinuousAt (fun s : ℝ ↦ x + s • h) t := by fun_prop
    have hH : ContinuousAt (hessianMat f ∘ fun s : ℝ ↦ x + s • h) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ x + s • h) (g := hessianMat f)
        (continuousAt_hessianMat (hf t ht)) hline
    exact ((continuous_quadForm_matrix h).continuousAt.comp hH).continuousWithinAt
  exact ((continuous_const.sub continuous_id).continuousOn.mul hcont).intervalIntegrable_of_Icc
    zero_le_one

private lemma intervalIntegrable_one_sub_euclideanHessian_quad {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ} {x h : EuclideanSpace ℝ ι}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    IntervalIntegrable
      (fun t : ℝ ↦ (1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp)))
      MeasureTheory.volume 0 1 := by
  have hcont :
      ContinuousOn (fun t : ℝ ↦ h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp))
        (Set.Icc 0 1) := by
    intro t ht
    have hline : ContinuousAt (fun s : ℝ ↦ x + s • h) t := by fun_prop
    have hH : ContinuousAt (euclideanHessianMat f ∘ fun s : ℝ ↦ x + s • h) t :=
      ContinuousAt.comp (f := fun s : ℝ ↦ x + s • h) (g := euclideanHessianMat f)
        (continuousAt_euclideanHessianMat (hf t ht)) hline
    exact ((continuous_quadForm_matrix h.ofLp).continuousAt.comp hH).continuousWithinAt
  exact ((continuous_const.sub continuous_id).continuousOn.mul hcont).intervalIntegrable_of_Icc
    zero_le_one

private lemma abs_dotProduct_mulVec_le_toEuclideanCLM {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (h : EuclideanSpace ℝ ι) :
    |h.ofLp ⬝ᵥ (A *ᵥ h.ofLp)| ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖h‖ ^ 2 := by
  have hinner : h.ofLp ⬝ᵥ (A *ᵥ h.ofLp) = ⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ) A h⟫_ℝ := by
    have hto : Matrix.toEuclideanCLM (𝕜 := ℝ) A h = WithLp.toLp 2 (A *ᵥ h.ofLp) := by
      simpa using Matrix.toEuclideanCLM_toLp (𝕜 := ℝ) A h.ofLp
    rw [hto, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp
  rw [hinner]
  calc
    |⟪h, Matrix.toEuclideanCLM (𝕜 := ℝ) A h⟫_ℝ|
        ≤ ‖h‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A h‖ := abs_real_inner_le_norm _ _
    _ ≤ ‖h‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖h‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ h) (norm_nonneg h)
    _ = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖h‖ ^ 2 := by ring

private lemma deriv2_comp_add_smul_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x v : E} {t : ℝ} (hf : ContDiffAt ℝ 2 f (x + t • v)) :
    deriv (deriv (fun s : ℝ ↦ f (x + s • v))) t = iteratedFDeriv ℝ 2 f (x + t • v) ![v, v] := by
  have hline : ContinuousAt (fun s : ℝ ↦ x + s • v) t := by fun_prop
  have hf_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (x + s • v) :=
    (hline.eventually (hf.eventually (by simp))).mono fun s hs ↦ hs.differentiableAt (by simp)
  have hderiv_ev :
      deriv (fun s : ℝ ↦ f (x + s • v)) =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f (x + s • v) v :=
    hf_ev.mono fun s hs ↦ hs.deriv_comp_add_smul
  rw [hderiv_ev.deriv_eq]
  have h1 : deriv (fun s : ℝ ↦ iteratedFDeriv ℝ 1 f (x + s • v) (fun _ ↦ v)) t =
      iteratedFDeriv ℝ 2 f (x + t • v) (fun _ ↦ v) :=
    hf.deriv_fderiv_add_smul (n := 1)
  have hfun : (fun s : ℝ ↦ fderiv ℝ f (x + s • v) v) =
      fun s : ℝ ↦ iteratedFDeriv ℝ 1 f (x + s • v) (fun _ ↦ v) := by
    ext s
    simp [iteratedFDeriv_one_apply]
  rw [hfun, h1]
  exact congrArg (iteratedFDeriv ℝ 2 f (x + t • v)) (const_fin2_eq_vecCons v)

private lemma exists_coercivity_of_posDef {ι : Type*} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ v : ι → ℝ, c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (A *ᵥ v) := by
  classical
  by_cases hne : Nonempty ι
  · let S : Set (EuclideanSpace ℝ ι) := Metric.sphere 0 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : EuclideanSpace ℝ ι) 1
    have hS_ne : S.Nonempty := by
      obtain ⟨i₀⟩ := hne
      exact ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [S]⟩
    let q : EuclideanSpace ℝ ι → ℝ := fun u ↦ u.ofLp ⬝ᵥ (A *ᵥ u.ofLp)
    have hq_cont : Continuous q := by
      have hquad : Continuous (fun v : ι → ℝ ↦ v ⬝ᵥ (A *ᵥ v)) := by
        simp only [dotProduct, Matrix.mulVec]
        fun_prop
      exact hquad.comp (EuclideanSpace.equiv ι ℝ).continuous
    obtain ⟨u₀, hu₀S, hu₀min⟩ := hS_comp.exists_isMinOn hS_ne hq_cont.continuousOn
    have hu₀_ne : u₀.ofLp ≠ 0 := by
      intro hz
      have hnorm : ‖u₀‖ = 1 := by simpa [S, Metric.mem_sphere] using hu₀S
      have h0 : u₀ = 0 := by
        ext k
        exact congrFun hz k
      rw [h0, norm_zero] at hnorm
      exact zero_ne_one hnorm
    have hc_pos : 0 < q u₀ := by
      simpa [q] using (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hu₀_ne
    refine ⟨q u₀, hc_pos, fun v ↦ ?_⟩
    by_cases hv : v = 0
    · simp [hv]
    · let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
      have hu_norm_pos : 0 < ‖u‖ := by
        rw [norm_pos_iff]
        intro hu0
        apply hv
        ext k
        exact congrArg (fun z : EuclideanSpace ℝ ι ↦ z.ofLp k) hu0
      have hunit_mem : (‖u‖⁻¹ • u) ∈ S := by
        simp [S, norm_smul, inv_mul_cancel₀ hu_norm_pos.ne']
      have hmin : q u₀ ≤ q (‖u‖⁻¹ • u) := hu₀min hunit_mem
      have hnorm_sq : v ⬝ᵥ v = ‖u‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [u, dotProduct, sq]
      have hscale : q (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * (v ⬝ᵥ (A *ᵥ v)) := by
        have hsmul : (‖u‖⁻¹ • u).ofLp = ‖u‖⁻¹ • v := rfl
        simp only [q, hsmul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      rw [hscale] at hmin
      have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hu_norm_pos
      have hmul := mul_le_mul_of_nonneg_left hmin hsq_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hsq_pos.ne', one_mul, mul_comm, ← hnorm_sq] at hmul
      exact hmul
  · refine ⟨1, zero_lt_one, fun v ↦ ?_⟩
    have hv : v = 0 := by
      ext i
      exact (hne ⟨i⟩).elim
    simp [hv]

end Helpers

section TaylorIntegralAndLagrange

/-- Exact second-order multivariate Taylor formula with integral Hessian remainder on `ι → ℝ`:
`f (x + h) = f x + fderiv ℝ f x h +
  ∫ t in 0..1, (1 - t) * (h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h))`. -/
theorem taylor2_integral_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    f (x + h) = f x + fderiv ℝ f x h +
      ∫ t in (0 : ℝ)..1, (1 - t) * (h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h)) := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hf
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_one,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, smul_eq_mul, one_mul] at hT
  rw [hT]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  rw [dotProduct_hessianMat_mulVec_self]
  exact congrArg (iteratedFDeriv ℝ 2 f (x + t • h)) (const_fin2_eq_vecCons h)

/-- Exact second-order multivariate Taylor formula with integral Hessian remainder on
`EuclideanSpace ℝ ι`, using Mathlib's `gradient f x`. -/
theorem euclidean_taylor2_integral_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x h : EuclideanSpace ℝ ι}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    f (x + h) = f x + ⟪gradient f x, h⟫_ℝ +
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp)) := by
  have hT := map_add_eq_sum_add_integral_iteratedFDeriv (n := 1) hf
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_one,
    iteratedFDeriv_zero_apply, iteratedFDeriv_one_apply, smul_eq_mul, one_mul] at hT
  rw [hT, inner_gradient_left]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  congr 1
  rw [dotProduct_euclideanHessianMat_mulVec_self]
  exact congrArg (iteratedFDeriv ℝ 2 f (x + t • h)) (const_fin2_eq_vecCons h)

/-- Integral representation of the second-order Taylor residual on `ι → ℝ` obtained by
subtracting the quadratic term `(1 / 2) * (h ⬝ᵥ (hessianMat f x *ᵥ h))`. -/
theorem taylor2_integral_remainder_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) * (h ⬝ᵥ (hessianMat f x *ᵥ h)) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (h ⬝ᵥ ((hessianMat f (x + t • h) - hessianMat f x) *ᵥ h)) := by
  have hconst :
      ∫ t in (0 : ℝ)..1, (1 - t) * (h ⬝ᵥ (hessianMat f x *ᵥ h)) =
        (1 / 2 : ℝ) * (h ⬝ᵥ (hessianMat f x *ᵥ h)) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]
  rw [taylor2_integral_remainder hf]
  have hlhs :
      f x + fderiv ℝ f x h +
          (∫ t in (0 : ℝ)..1, (1 - t) * (h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h))) -
          f x - fderiv ℝ f x h - (1 / 2 : ℝ) * (h ⬝ᵥ (hessianMat f x *ᵥ h)) =
        (∫ t in (0 : ℝ)..1, (1 - t) * (h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h))) -
          ∫ t in (0 : ℝ)..1, (1 - t) * (h ⬝ᵥ (hessianMat f x *ᵥ h)) := by
    rw [hconst]
    ring
  rw [hlhs, ← intervalIntegral.integral_sub (intervalIntegrable_one_sub_hessian_quad hf)
    (intervalIntegrable_one_sub_mul_const _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  ring

/-- Integral representation of the second-order Taylor residual on `EuclideanSpace ℝ ι`. -/
theorem euclidean_taylor2_integral_remainder_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x h : EuclideanSpace ℝ ι}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    f (x + h) - f x - ⟪gradient f x, h⟫_ℝ -
        (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (euclideanHessianMat f x *ᵥ h.ofLp)) =
      ∫ t in (0 : ℝ)..1,
        (1 - t) *
          (h.ofLp ⬝ᵥ
            ((euclideanHessianMat f (x + t • h) - euclideanHessianMat f x) *ᵥ h.ofLp)) := by
  have hconst :
      ∫ t in (0 : ℝ)..1, (1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f x *ᵥ h.ofLp)) =
        (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (euclideanHessianMat f x *ᵥ h.ofLp)) := by
    rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one]
  rw [euclidean_taylor2_integral_remainder hf]
  have hlhs :
      f x + ⟪gradient f x, h⟫_ℝ +
          (∫ t in (0 : ℝ)..1,
            (1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp))) -
          f x - ⟪gradient f x, h⟫_ℝ -
          (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (euclideanHessianMat f x *ᵥ h.ofLp)) =
        (∫ t in (0 : ℝ)..1,
          (1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp))) -
          ∫ t in (0 : ℝ)..1,
            (1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f x *ᵥ h.ofLp)) := by
    rw [hconst]
    ring
  rw [hlhs, ← intervalIntegral.integral_sub (intervalIntegrable_one_sub_euclideanHessian_quad hf)
    (intervalIntegrable_one_sub_mul_const _)]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [Matrix.sub_mulVec, dotProduct_sub]
  ring

/-- Lagrange mean-value second-order multivariate Taylor theorem on `ι → ℝ`:
there exists `θ ∈ (0, 1)` such that
`f (x + h) = f x + fderiv ℝ f x h + (1 / 2) * (h ⬝ᵥ (hessianMat f (x + θ • h) *ᵥ h))`. -/
theorem taylor2_lagrange_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (x + h) = f x + fderiv ℝ f x h +
        (1 / 2 : ℝ) * (h ⬝ᵥ (hessianMat f (x + θ • h) *ᵥ h)) := by
  let g : ℝ → ℝ := fun t ↦ f (x + t • h)
  have hg_cd : ContDiffOn ℝ 2 g (Set.uIcc (0 : ℝ) 1) := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hline : ContDiffAt ℝ 2 (fun s : ℝ ↦ x + s • h) t :=
      contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
    exact ((hf t ht).comp t hline).contDiffWithinAt
  have hlag := taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := 1) (x₀ := 0) (n := 1)
    zero_ne_one hg_cd
  obtain ⟨θ, hθ, hEq⟩ := hlag
  rw [Set.uIoo_of_le zero_le_one] at hθ
  refine ⟨θ, hθ, ?_⟩
  have h01 : (Set.uIcc (0 : ℝ) 1) = Set.Icc (0 : ℝ) 1 := Set.uIcc_of_le zero_le_one
  have hg1 : g 1 = f (x + h) := by simp [g]
  have hg0 : g 0 = f x := by simp [g]
  have hg'_0 : derivWithin g (Set.Icc (0 : ℝ) 1) 0 = fderiv ℝ f x h := by
    have hdiff0 : DifferentiableAt ℝ g 0 :=
      ((hf 0 ⟨le_rfl, zero_le_one⟩).differentiableAt (by simp)).comp 0
        ((differentiableAt_const x).add (differentiableAt_id.smul_const h))
    rw [hdiff0.derivWithin (uniqueDiffOn_Icc zero_lt_one 0 ⟨le_rfl, zero_le_one⟩)]
    simpa [g] using ((hf 0 ⟨le_rfl, zero_le_one⟩).differentiableAt (by simp)).deriv_comp_add_smul
  have htaylor1 : taylorWithinEval g 1 (Set.uIcc (0 : ℝ) 1) 0 1 = f x + fderiv ℝ f x h := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval, h01, iteratedDerivWithin_one, hg0, hg'_0]
    norm_num
  have hθ_icc : θ ∈ Set.Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
  have hg''_θ : iteratedDeriv 2 g θ = h ⬝ᵥ (hessianMat f (x + θ • h) *ᵥ h) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, dotProduct_hessianMat_mulVec_self]
    exact deriv2_comp_add_smul_eq (hf θ hθ_icc)
  rw [hg1, htaylor1, hg''_θ] at hEq
  have hnum : ((1 + 1 : ℕ).factorial : ℝ) = 2 := by norm_num
  rw [hnum] at hEq
  linarith

/-- Lagrange mean-value second-order multivariate Taylor theorem on `EuclideanSpace ℝ ι`. -/
theorem euclidean_taylor2_lagrange_remainder {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x h : EuclideanSpace ℝ ι}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h)) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) 1,
      f (x + h) = f x + ⟪gradient f x, h⟫_ℝ +
        (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (euclideanHessianMat f (x + θ • h) *ᵥ h.ofLp)) := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  have hf' : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 (f ∘ e) (x.ofLp + t • h.ofLp) := fun t ht ↦ by
    have hpt : e (x.ofLp + t • h.ofLp) = x + t • h := by
      ext k
      rfl
    exact (hpt.symm ▸ hf t ht).comp (x.ofLp + t • h.ofLp) e.contDiff.contDiffAt
  obtain ⟨θ, hθ, hEq⟩ := taylor2_lagrange_remainder hf'
  refine ⟨θ, hθ, ?_⟩
  have hpt1 : e (x.ofLp + h.ofLp) = x + h := by
    ext k
    rfl
  have hpt0 : e x.ofLp = x := by
    ext k
    rfl
  have hfd : fderiv ℝ (f ∘ e) x.ofLp h.ofLp = ⟪gradient f x, h⟫_ℝ := by
    rw [inner_gradient_left]
    have hf0 : ContDiffAt ℝ 2 f x := by simpa using hf 0 ⟨le_rfl, zero_le_one⟩
    have hdiff' : DifferentiableAt ℝ f (e x.ofLp) := hpt0.symm ▸ hf0.differentiableAt (by simp)
    rw [fderiv_comp x.ofLp hdiff' e.differentiableAt, e.fderiv]
    simp [hpt0, e]
  have hH : hessianMat (f ∘ e) (x.ofLp + θ • h.ofLp) =
      euclideanHessianMat f (x + θ • h) := by
    rw [euclideanHessianMat_eq_hessianMat]
    have hof : (x + θ • h).ofLp = x.ofLp + θ • h.ofLp := rfl
    rw [hof]
    rfl
  rw [hfd, hH] at hEq
  simpa [Function.comp_def, hpt1, hpt0] using hEq

end TaylorIntegralAndLagrange

section QuantitativeBounds

/-- Quantitative quadratic remainder bound on `ι → ℝ` under a directional quadratic-form bound
`|h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h)| ≤ L * ‖h‖ ^ 2` along `[0, 1]`. -/
theorem taylor2_norm_bound_of_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ} {L : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, |h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h)| ≤ L * ‖h‖ ^ 2) :
    |f (x + h) - f x - fderiv ℝ f x h| ≤ (L / 2) * ‖h‖ ^ 2 := by
  have hrem : f (x + h) - f x - fderiv ℝ f x h =
      ∫ t in (0 : ℝ)..1, (1 - t) * (h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h)) := by
    linarith [taylor2_integral_remainder hf]
  rw [hrem, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) * (h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h))‖ ≤ (1 - t) * (L * ‖h‖ ^ 2) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact mul_le_mul_of_nonneg_left (hL t ⟨ht.1.le, ht.2⟩) (sub_nonneg.mpr ht.2)
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) (intervalIntegrable_one_sub_mul_const _)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hle
  linarith

/-- Quantitative quadratic Taylor remainder bound on `ι → ℝ` under an operator-norm bound
`‖iteratedFDeriv ℝ 2 f (x + t • h)‖ ≤ L` along the segment `[x, x + h]`:
`|f (x + h) - f x - fderiv ℝ f x h| ≤ (L / 2) * ‖h‖ ^ 2`. -/
theorem taylor2_norm_bound {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ} {L : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ 2 f (x + t • h)‖ ≤ L) :
    |f (x + h) - f x - fderiv ℝ f x h| ≤ (L / 2) * ‖h‖ ^ 2 := by
  classical
  refine taylor2_norm_bound_of_quadForm hf fun t ht ↦ ?_
  rw [dotProduct_hessianMat_mulVec_self, ← Real.norm_eq_abs]
  calc
    ‖iteratedFDeriv ℝ 2 f (x + t • h) ![h, h]‖
        ≤ ‖iteratedFDeriv ℝ 2 f (x + t • h)‖ * ∏ k : Fin 2, ‖(![h, h] : Fin 2 → ι → ℝ) k‖ :=
      ContinuousMultilinearMap.le_opNorm _ _
    _ = ‖iteratedFDeriv ℝ 2 f (x + t • h)‖ * ‖h‖ ^ 2 := by
      simp [Fin.prod_univ_two, sq]
    _ ≤ L * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (hL t ht) (sq_nonneg _)

/-- Quantitative quadratic Taylor remainder bound on `EuclideanSpace ℝ ι` under a spectral
operator-norm bound `‖Matrix.toEuclideanCLM ℝ (euclideanHessianMat f (x + t • h))‖ ≤ L`. -/
theorem euclidean_taylor2_norm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x h : EuclideanSpace ℝ ι} {L : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessianMat f (x + t • h))‖ ≤ L) :
    |f (x + h) - f x - ⟪gradient f x, h⟫_ℝ| ≤ (L / 2) * ‖h‖ ^ 2 := by
  have hrem : f (x + h) - f x - ⟪gradient f x, h⟫_ℝ =
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp)) := by
    linarith [euclidean_taylor2_integral_remainder hf]
  rw [hrem, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) * (h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp))‖ ≤
        (1 - t) * (L * ‖h‖ ^ 2) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    calc
      |h.ofLp ⬝ᵥ (euclideanHessianMat f (x + t • h) *ᵥ h.ofLp)|
          ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (euclideanHessianMat f (x + t • h))‖ * ‖h‖ ^ 2 :=
        abs_dotProduct_mulVec_le_toEuclideanCLM _ h
      _ ≤ L * ‖h‖ ^ 2 := mul_le_mul_of_nonneg_right (hL t ⟨ht.1.le, ht.2⟩) (sq_nonneg _)
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) (intervalIntegrable_one_sub_mul_const _)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hle
  linarith

/-- Quantitative cubic Taylor remainder bound on `ι → ℝ` under an `M`-Lipschitz Hessian condition
along the segment `[x, x + h]`:
`|f (x + h) - f x - fderiv ℝ f x h - (1 / 2) * (h ⬝ᵥ (hessianMat f x *ᵥ h))| ≤
  (M / 6) * ‖h‖ ^ 3`. -/
theorem taylor2_cubic_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ} {M : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖iteratedFDeriv ℝ 2 f (x + t • h) - iteratedFDeriv ℝ 2 f x‖ ≤ M * ‖t • h‖) :
    |f (x + h) - f x - fderiv ℝ f x h - (1 / 2 : ℝ) * (h ⬝ᵥ (hessianMat f x *ᵥ h))| ≤
      (M / 6) * ‖h‖ ^ 3 := by
  rw [taylor2_integral_remainder_sub hf, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) * (h ⬝ᵥ ((hessianMat f (x + t • h) - hessianMat f x) *ᵥ h))‖ ≤
        ((1 - t) * t) * (M * ‖h‖ ^ 3) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have hdiff : h ⬝ᵥ ((hessianMat f (x + t • h) - hessianMat f x) *ᵥ h) =
        (iteratedFDeriv ℝ 2 f (x + t • h) - iteratedFDeriv ℝ 2 f x) ![h, h] := by
      simp [Matrix.sub_mulVec, dotProduct_sub, dotProduct_hessianMat_mulVec_self]
    rw [hdiff, ← Real.norm_eq_abs]
    have hstep :
        ‖(iteratedFDeriv ℝ 2 f (x + t • h) - iteratedFDeriv ℝ 2 f x) ![h, h]‖ ≤
          t * (M * ‖h‖ ^ 3) := by
      calc
        ‖(iteratedFDeriv ℝ 2 f (x + t • h) - iteratedFDeriv ℝ 2 f x) ![h, h]‖
            ≤ ‖iteratedFDeriv ℝ 2 f (x + t • h) - iteratedFDeriv ℝ 2 f x‖ *
                ∏ k : Fin 2, ‖(![h, h] : Fin 2 → ι → ℝ) k‖ :=
          ContinuousMultilinearMap.le_opNorm _ _
        _ = ‖iteratedFDeriv ℝ 2 f (x + t • h) - iteratedFDeriv ℝ 2 f x‖ * ‖h‖ ^ 2 := by
          simp [Fin.prod_univ_two, sq]
        _ ≤ (M * ‖t • h‖) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (sq_nonneg _)
        _ = t * (M * ‖h‖ ^ 3) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
          ring
    calc
      (1 - t) * ‖(iteratedFDeriv ℝ 2 f (x + t • h) - iteratedFDeriv ℝ 2 f x) ![h, h]‖
          ≤ (1 - t) * (t * (M * ‖h‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr ht.2)
      _ = ((1 - t) * t) * (M * ‖h‖ ^ 3) := by ring
  have hintg : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) * t) * (M * ‖h‖ ^ 3))
      MeasureTheory.volume 0 1 :=
    (((continuous_const.sub continuous_id).mul continuous_id).mul
      continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) hintg
  rw [intervalIntegral.integral_mul_const, integral_one_sub_mul_zero_one] at hle
  linarith

/-- Quantitative cubic Taylor remainder bound on `EuclideanSpace ℝ ι` under an `M`-Lipschitz
Euclidean Hessian matrix in spectral operator norm. -/
theorem euclidean_taylor2_cubic_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x h : EuclideanSpace ℝ ι} {M : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclideanHessianMat f (x + t • h) - euclideanHessianMat f x)‖ ≤ M * ‖t • h‖) :
    |f (x + h) - f x - ⟪gradient f x, h⟫_ℝ -
        (1 / 2 : ℝ) * (h.ofLp ⬝ᵥ (euclideanHessianMat f x *ᵥ h.ofLp))| ≤
      (M / 6) * ‖h‖ ^ 3 := by
  rw [euclidean_taylor2_integral_remainder_sub hf, ← Real.norm_eq_abs]
  have hbound : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      ‖(1 - t) *
        (h.ofLp ⬝ᵥ
          ((euclideanHessianMat f (x + t • h) - euclideanHessianMat f x) *ᵥ h.ofLp))‖ ≤
        ((1 - t) * t) * (M * ‖h‖ ^ 3) := fun t ht ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2)]
    have hstep :
        |h.ofLp ⬝ᵥ
          ((euclideanHessianMat f (x + t • h) - euclideanHessianMat f x) *ᵥ h.ofLp)| ≤
          t * (M * ‖h‖ ^ 3) := by
      calc
        |h.ofLp ⬝ᵥ
          ((euclideanHessianMat f (x + t • h) - euclideanHessianMat f x) *ᵥ h.ofLp)|
            ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
                (euclideanHessianMat f (x + t • h) - euclideanHessianMat f x)‖ * ‖h‖ ^ 2 :=
          abs_dotProduct_mulVec_le_toEuclideanCLM _ h
        _ ≤ (M * ‖t • h‖) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hM t ⟨ht.1.le, ht.2⟩) (sq_nonneg _)
        _ = t * (M * ‖h‖ ^ 3) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1.le]
          ring
    calc
      (1 - t) *
          |h.ofLp ⬝ᵥ
            ((euclideanHessianMat f (x + t • h) - euclideanHessianMat f x) *ᵥ h.ofLp)|
          ≤ (1 - t) * (t * (M * ‖h‖ ^ 3)) :=
        mul_le_mul_of_nonneg_left hstep (sub_nonneg.mpr ht.2)
      _ = ((1 - t) * t) * (M * ‖h‖ ^ 3) := by ring
  have hintg : IntervalIntegrable (fun t : ℝ ↦ ((1 - t) * t) * (M * ‖h‖ ^ 3))
      MeasureTheory.volume 0 1 :=
    (((continuous_const.sub continuous_id).mul continuous_id).mul
      continuous_const).intervalIntegrable 0 1
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall hbound) hintg
  rw [intervalIntegral.integral_mul_const, integral_one_sub_mul_zero_one] at hle
  linarith

end QuantitativeBounds

section ConvexityAndStrongConvexity

/-- Second-order characterization of convexity on an open convex set `U ⊆ (ι → ℝ)`:
a `C²` function `f` is convex on `U` if and only if its Hessian matrix `hessianMat f x` is
positive semidefinite at every `x ∈ U`. -/
theorem convexOn_iff_posSemidef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U) :
    ConvexOn ℝ U f ↔ ∀ x ∈ U, (hessianMat f x).PosSemidef := by
  constructor
  · intro hconv x hx
    have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU_open.mem_nhds hx)
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨isHermitian_hessianMat hfx, fun v ↦ ?_⟩
    simp only [star_trivial]
    by_contra hneg
    push Not at hneg
    let c : ℝ := -(v ⬝ᵥ (hessianMat f x *ᵥ v))
    have hc : 0 < c := neg_pos.mpr hneg
    have hcont : ContinuousAt ((fun M : Matrix ι ι ℝ ↦ v ⬝ᵥ (M *ᵥ v)) ∘ hessianMat f) x :=
      (continuous_quadForm_matrix v).continuousAt.comp (continuousAt_hessianMat hfx)
    have hlt : v ⬝ᵥ (hessianMat f x *ᵥ v) < -(c / 2) := by
      dsimp only [c]
      linarith
    have hU_ev : ∀ᶠ y in 𝓝 x, y ∈ U ∧ v ⬝ᵥ (hessianMat f y *ᵥ v) < -(c / 2) := by
      filter_upwards [hU_open.mem_nhds hx, hcont.eventually (Iio_mem_nhds hlt)] with y hy1 hy2
      exact ⟨hy1, hy2⟩
    have hline : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
    have hU_ev' : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v), y ∈ U ∧ v ⬝ᵥ (hessianMat f y *ᵥ v) < -(c / 2) := by
      simpa using hU_ev
    have ht_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (x + t • v) ∈ U ∧ v ⬝ᵥ (hessianMat f (x + t • v) *ᵥ v) < -(c / 2) :=
      hline.eventually hU_ev'
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp ht_ev
    let ε : ℝ := δ / 2
    have hε_pos : 0 < ε := half_pos hδ_pos
    have hseg : ∀ s ∈ Set.Icc (-ε) ε,
        (x + s • v) ∈ U ∧ v ⬝ᵥ (hessianMat f (x + s • v) *ᵥ v) < -(c / 2) := fun s hs ↦ by
      apply hδ
      rw [Real.dist_eq, sub_zero, abs_lt]
      constructor <;> linarith [hs.1, hs.2, show ε = δ / 2 from rfl]
    have hpos_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • (ε • v)) := fun t ht ↦ by
      have hs : t * ε ∈ Set.Icc (-ε) ε := ⟨by nlinarith [ht.1, hε_pos], by nlinarith [ht.2, hε_pos]⟩
      rw [smul_smul]
      exact hf.contDiffAt (hU_open.mem_nhds (hseg (t * ε) hs).1)
    have hneg_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • (-(ε • v))) := fun t ht ↦ by
      have hs : -(t * ε) ∈ Set.Icc (-ε) ε :=
        ⟨by nlinarith [ht.2, hε_pos], by nlinarith [ht.1, hε_pos]⟩
      have hpt : x + t • (-(ε • v)) = x + (-(t * ε)) • v := by
        ext k
        simp
        ring
      rw [hpt]
      exact hf.contDiffAt (hU_open.mem_nhds (hseg (-(t * ε)) hs).1)
    obtain ⟨θ₁, hθ₁, hEq₁⟩ := taylor2_lagrange_remainder hpos_cd
    obtain ⟨θ₂, hθ₂, hEq₂⟩ := taylor2_lagrange_remainder hneg_cd
    have hmid : f x ≤ (1 / 2 : ℝ) * f (x + ε • v) + (1 / 2 : ℝ) * f (x + -(ε • v)) := by
      have hx1 : x + ε • v ∈ U := (hseg ε ⟨by linarith, le_rfl⟩).1
      have hx2 : x + -(ε • v) ∈ U := by
        have hEqx : x + -(ε • v) = x + (-ε) • v := by
          ext k
          simp
        rw [hEqx]
        exact (hseg (-ε) ⟨le_rfl, by linarith⟩).1
      have hcomb := hconv.2 hx1 hx2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
        (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      have havg : (1 / 2 : ℝ) • (x + ε • v) + (1 / 2 : ℝ) • (x + -(ε • v)) = x := by
        ext k
        simp
        ring
      rw [havg] at hcomb
      simpa [smul_eq_mul] using hcomb
    have hq₁ : (ε • v) ⬝ᵥ (hessianMat f (x + θ₁ • (ε • v)) *ᵥ (ε • v)) < -(c / 2) * ε ^ 2 := by
      have hscale :
          (ε • v) ⬝ᵥ (hessianMat f (x + θ₁ • (ε • v)) *ᵥ (ε • v)) =
            ε ^ 2 * (v ⬝ᵥ (hessianMat f (x + (θ₁ * ε) • v) *ᵥ v)) := by
        rw [smul_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
          smul_eq_mul]
        ring
      rw [hscale]
      have hs : θ₁ * ε ∈ Set.Icc (-ε) ε :=
        ⟨by nlinarith [hθ₁.1, hε_pos], by nlinarith [hθ₁.2, hε_pos]⟩
      nlinarith [(hseg (θ₁ * ε) hs).2, sq_pos_of_pos hε_pos]
    have hq₂ :
        (-(ε • v)) ⬝ᵥ (hessianMat f (x + θ₂ • (-(ε • v))) *ᵥ (-(ε • v))) < -(c / 2) * ε ^ 2 := by
      have hpt : x + θ₂ • (-(ε • v)) = x + (-(θ₂ * ε)) • v := by
        ext k
        simp
        ring
      have hscale :
          (-(ε • v)) ⬝ᵥ (hessianMat f (x + θ₂ • (-(ε • v))) *ᵥ (-(ε • v))) =
            ε ^ 2 * (v ⬝ᵥ (hessianMat f (x + (-(θ₂ * ε)) • v) *ᵥ v)) := by
        rw [hpt, Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg,
          Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale]
      have hs : -(θ₂ * ε) ∈ Set.Icc (-ε) ε :=
        ⟨by nlinarith [hθ₂.2, hε_pos], by nlinarith [hθ₂.1, hε_pos]⟩
      nlinarith [(hseg (-(θ₂ * ε)) hs).2, sq_pos_of_pos hε_pos]
    have hfd_neg : fderiv ℝ f x (-(ε • v)) = -fderiv ℝ f x (ε • v) := map_neg _ _
    rw [hfd_neg] at hEq₂
    have hsum : f (x + ε • v) + f (x + -(ε • v)) < 2 * f x := by
      nlinarith [hEq₁, hEq₂, hq₁, hq₂, hc, sq_pos_of_pos hε_pos]
    linarith
  · intro hpsd
    refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    let d : ι → ℝ := y - x
    let g : ℝ → ℝ := fun t ↦ f (x + t • d)
    have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • d ∈ U := fun t ht ↦ by
      have hcomb : x + t • d = (1 - t) • x + t • y := by
        ext k
        simp [d]
        ring
      rw [hcomb]
      exact hU_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
    have hseg_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • d) := fun t ht ↦
      hf.contDiffAt (hU_open.mem_nhds (hseg_mem t ht))
    have hg_diff : DifferentiableOn ℝ g (Set.Icc (0 : ℝ) 1) := fun t ht ↦
      (((hseg_cd t ht).differentiableAt (by simp)).comp t
        ((differentiableAt_const x).add (differentiableAt_id.smul_const d))).differentiableWithinAt
    have hg_diff2 : DifferentiableOn ℝ (deriv g) (Set.Icc (0 : ℝ) 1) := fun t ht ↦ by
      have hline : ContinuousAt (fun s : ℝ ↦ x + s • d) t := by fun_prop
      have hEv : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ f (x + s • d) :=
        (hline.eventually ((hseg_cd t ht).eventually (by simp))).mono
          fun s hs ↦ hs.differentiableAt (by simp)
      have hderiv_ev : deriv g =ᶠ[𝓝 t] fun s ↦ fderiv ℝ f (x + s • d) d :=
        hEv.mono fun s hs ↦ hs.deriv_comp_add_smul
      have hf' : DifferentiableAt ℝ (fderiv ℝ f) (x + t • d) :=
        ((hseg_cd t ht).fderiv_right (m := 1) (by decide)).differentiableAt (by simp)
      have hcomp_diff : DifferentiableAt ℝ (fun s ↦ fderiv ℝ f (x + s • d) d) t := by
        let ev : ((ι → ℝ) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ d
        exact ev.differentiableAt.comp t
          (hf'.comp t ((differentiableAt_const x).add (differentiableAt_id.smul_const d)))
      exact (hcomp_diff.congr_of_eventuallyEq hderiv_ev).differentiableWithinAt
    have hg_d2_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ (deriv^[2] g) t := fun t ht ↦ by
      change 0 ≤ deriv (deriv g) t
      rw [deriv2_comp_add_smul_eq (hseg_cd t ht), ← dotProduct_hessianMat_mulVec_self]
      have hpos :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd (x + t • d) (hseg_mem t ht))).2 d
      simpa using hpos
    have hg_conv : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) g :=
      convexOn_of_deriv2_nonneg' (convex_Icc 0 1) hg_diff hg_diff2 hg_d2_nonneg
    have hstep := hg_conv.2 ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ ha hb hab
    have hlhs : g b = f (a • x + b • y) := by
      simp only [g, d]
      congr 1
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    have hg0 : g 0 = f x := by simp [g]
    have hg1 : g 1 = f y := by simp [g, d]
    simpa [hlhs, hg0, hg1] using hstep

/-- Second-order characterization of convexity on an open convex set `U ⊆ EuclideanSpace ℝ ι`. -/
theorem euclidean_convexOn_iff_posSemidef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U) :
    ConvexOn ℝ U f ↔ ∀ x ∈ U, (euclideanHessianMat f x).PosSemidef := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  let U' : Set (ι → ℝ) := e ⁻¹' U
  have hU'_open : IsOpen U' := hU_open.preimage e.continuous
  have hU'_conv : Convex ℝ U' := hU_conv.linear_preimage e.toLinearMap
  have hf' : ContDiffOn ℝ 2 (f ∘ e) U' :=
    hf.comp e.contDiff.contDiffOn (Set.mapsTo_preimage e U)
  have hconv_iff : ConvexOn ℝ U f ↔ ConvexOn ℝ U' (f ∘ e) := by
    constructor
    · intro hconv
      refine ⟨hU'_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      simpa [Function.comp_def, map_add, map_smul] using hconv.2 hx hy ha hb hab
    · intro hconv
      refine ⟨hU_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
      have hx' : e.symm x ∈ U' := by simpa [U'] using hx
      have hy' : e.symm y ∈ U' := by simpa [U'] using hy
      have hstep := hconv.2 hx' hy' ha hb hab
      have hpt : e (a • e.symm x + b • e.symm y) = a • x + b • y := by
        simp [map_add, map_smul]
      simpa [Function.comp_def, hpt] using hstep
  rw [hconv_iff, convexOn_iff_posSemidef_hessianMat hU'_open hU'_conv hf']
  constructor
  · intro h x hx
    rw [euclideanHessianMat_eq_hessianMat]
    exact h x.ofLp (by simpa [U', e] using hx)
  · intro h y hy
    have hEq : hessianMat (f ∘ e) y = euclideanHessianMat f (e y) := by
      rw [euclideanHessianMat_eq_hessianMat]
      rfl
    rw [hEq]
    exact h (e y) hy

/-- Second-order characterization of `m`-strong convexity on an open convex set
`U ⊆ EuclideanSpace ℝ ι`: `StrongConvexOn U m f` holds if and only if
`euclideanHessianMat f x - m • 1` is positive semidefinite for all `x ∈ U`. -/
theorem strongConvexOn_iff_posSemidef_euclideanHessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} {m : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U) :
    StrongConvexOn U m f ↔
      ∀ x ∈ U, (euclideanHessianMat f x - m • (1 : Matrix ι ι ℝ)).PosSemidef := by
  rw [strongConvexOn_iff_convex]
  have hnorm_cd : ContDiff ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ (m / 2 : ℝ) * ‖x‖ ^ 2) :=
    contDiff_const.mul (contDiff_norm_sq ℝ)
  have hsub_cd : ContDiffOn ℝ 2 (fun x : EuclideanSpace ℝ ι ↦ f x - m / 2 * ‖x‖ ^ 2) U :=
    hf.sub hnorm_cd.contDiffOn
  rw [euclidean_convexOn_iff_posSemidef_hessianMat hU_open hU_conv hsub_cd]
  refine forall₂_congr fun x hx ↦ ?_
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU_open.mem_nhds hx)
  have hH_sub :
      euclideanHessianMat (fun y : EuclideanSpace ℝ ι ↦ f y - m / 2 * ‖y‖ ^ 2) x =
        euclideanHessianMat f x - m • (1 : Matrix ι ι ℝ) := by
    rw [euclideanHessianMat_sub hfx hnorm_cd.contDiffAt]
    congr 1
    have hfun :
        (fun y : EuclideanSpace ℝ ι ↦ m / 2 * ‖y‖ ^ 2) =
          fun y : EuclideanSpace ℝ ι ↦ m * ((1 / 2 : ℝ) * ‖y‖ ^ 2) := by
      ext y
      ring
    rw [hfun, euclideanHessianMat_smul, euclideanHessianMat_half_norm_sq]
  rw [hH_sub]

/-- Second-order quadratic lower bound for `C²` `m`-strongly convex functions on an open convex
set `U ⊆ EuclideanSpace ℝ ι`. -/
theorem strongConvexOn_quad_lower_bound {ι : Type*} [Fintype ι]
    {U : Set (EuclideanSpace ℝ ι)} {f : EuclideanSpace ℝ ι → ℝ} {m : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U)
    (hstrong : StrongConvexOn U m f) {x y : EuclideanSpace ℝ ι} (hx : x ∈ U) (hy : y ∈ U) :
    f x + ⟪gradient f x, y - x⟫_ℝ + (m / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  classical
  have hpsd := (strongConvexOn_iff_posSemidef_euclideanHessianMat hU_open hU_conv hf).mp hstrong
  let h : EuclideanSpace ℝ ι := y - x
  have hseg_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • h ∈ U := fun t ht ↦ by
    have hcomb : x + t • h = (1 - t) • x + t • y := by
      ext k
      simp [h]
      ring
    rw [hcomb]
    exact hU_conv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hseg_cd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h) := fun t ht ↦
    hf.contDiffAt (hU_open.mem_nhds (hseg_mem t ht))
  have hT := euclidean_taylor2_integral_remainder hseg_cd
  have hxy : x + h = y := add_sub_cancel x y
  rw [hxy] at hT
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_one_sub_mul_const (m * ‖h‖ ^ 2))
    (intervalIntegrable_one_sub_euclideanHessian_quad hseg_cd) fun t ht ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (hpsd (x + t • h) (hseg_mem t ht))).2 h.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpos
    have hnorm : h.ofLp ⬝ᵥ h.ofLp = ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hnorm] at hpos
    linarith
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hmono
  linarith

/-- Coordinate-space (`ι → ℝ`) second-order characterization of `m`-strong convexity via
the shifted quadratic `x ↦ f x - (m / 2) * (x ⬝ᵥ x)`. -/
theorem convexOn_sub_half_quad_iff_posSemidef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Set (ι → ℝ)} {f : (ι → ℝ) → ℝ} {m : ℝ}
    (hU_open : IsOpen U) (hU_conv : Convex ℝ U) (hf : ContDiffOn ℝ 2 f U) :
    ConvexOn ℝ U (fun x ↦ f x - (m / 2) * (x ⬝ᵥ x)) ↔
      ∀ x ∈ U, (hessianMat f x - m • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have hquad_cd : ContDiff ℝ 2 (fun x : ι → ℝ ↦ (m / 2) * (x ⬝ᵥ x)) := by
    simp only [dotProduct]
    fun_prop
  have hsub_cd : ContDiffOn ℝ 2 (fun x : ι → ℝ ↦ f x - (m / 2) * (x ⬝ᵥ x)) U :=
    hf.sub hquad_cd.contDiffOn
  rw [convexOn_iff_posSemidef_hessianMat hU_open hU_conv hsub_cd]
  refine forall₂_congr fun x hx ↦ ?_
  have hfx : ContDiffAt ℝ 2 f x := hf.contDiffAt (hU_open.mem_nhds hx)
  have hH : hessianMat (fun y : ι → ℝ ↦ f y - (m / 2) * (y ⬝ᵥ y)) x =
      hessianMat f x - m • (1 : Matrix ι ι ℝ) := by
    rw [hessianMat_sub hfx hquad_cd.contDiffAt]
    congr 1
    have hfun :
        (fun y : ι → ℝ ↦ (m / 2) * (y ⬝ᵥ y)) =
          fun y : ι → ℝ ↦ m * ((1 / 2 : ℝ) * (y ⬝ᵥ ((1 : Matrix ι ι ℝ) *ᵥ y))) := by
      ext y
      simp only [Matrix.one_mulVec]
      ring
    rw [hfun, hessianMat_smul, hessianMat_half_quadForm Matrix.isSymm_one]
  rw [hH]

end ConvexityAndStrongConvexity

section DescentLemma

/-- `L`-smooth quadratic descent lemma on `ι → ℝ`: if `L • 1 - hessianMat f (x + t • h)` is
positive semidefinite along `[0, 1]`, then
`f (x + h) ≤ f x + fderiv ℝ f x h + (L / 2) * (h ⬝ᵥ h)`. -/
theorem descent_lemma_hessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x h : ι → ℝ} {L : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1, (L • (1 : Matrix ι ι ℝ) - hessianMat f (x + t • h)).PosSemidef) :
    f (x + h) ≤ f x + fderiv ℝ f x h + (L / 2) * (h ⬝ᵥ h) := by
  rw [taylor2_integral_remainder hf]
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_one_sub_hessian_quad hf)
    (intervalIntegrable_one_sub_mul_const (L * (h ⬝ᵥ h))) fun t ht ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hL t ht)).2 h
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpos
    linarith
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hmono
  linarith

/-- `L`-smooth quadratic descent lemma on `EuclideanSpace ℝ ι`:
`f (x + h) ≤ f x + ⟪gradient f x, h⟫_ℝ + (L / 2) * ‖h‖ ^ 2`. -/
theorem euclidean_descent_lemma_hessian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x h : EuclideanSpace ℝ ι} {L : ℝ}
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • h))
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (L • (1 : Matrix ι ι ℝ) - euclideanHessianMat f (x + t • h)).PosSemidef) :
    f (x + h) ≤ f x + ⟪gradient f x, h⟫_ℝ + (L / 2) * ‖h‖ ^ 2 := by
  rw [euclidean_taylor2_integral_remainder hf]
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_one_sub_euclideanHessian_quad hf)
    (intervalIntegrable_one_sub_mul_const (L * ‖h‖ ^ 2)) fun t ht ↦ by
    refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr ht.2)
    have hpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hL t ht)).2 h.ofLp
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at hpos
    have hnorm : h.ofLp ⬝ᵥ h.ofLp = ‖h‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [dotProduct, sq]
    rw [hnorm] at hpos
    linarith
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hmono
  linarith

/-- One-step gradient descent sufficient decrease under an `L`-smooth Hessian bound (`L > 0`):
`f (x - L⁻¹ • gradient f x) ≤ f x - (1 / (2 * L)) * ‖gradient f x‖ ^ 2`. -/
theorem euclidean_gradient_step_decrease {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι} {L : ℝ} (hL_pos : 0 < L)
    (hf : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 f (x + t • (-(L⁻¹ • gradient f x))))
    (hL : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (L • (1 : Matrix ι ι ℝ) -
        euclideanHessianMat f (x + t • (-(L⁻¹ • gradient f x)))).PosSemidef) :
    f (x - L⁻¹ • gradient f x) ≤ f x - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
  have hdesc := euclidean_descent_lemma_hessian hf hL
  have hsub : x + -(L⁻¹ • gradient f x) = x - L⁻¹ • gradient f x := by abel
  have hinner : ⟪gradient f x, -(L⁻¹ • gradient f x)⟫_ℝ = -(L⁻¹ * ‖gradient f x‖ ^ 2) := by
    rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]
  have hnorm : ‖-(L⁻¹ • gradient f x)‖ ^ 2 = (L⁻¹) ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hL_pos), mul_pow]
  rw [hsub, hinner, hnorm] at hdesc
  have halg :
      f x + -(L⁻¹ * ‖gradient f x‖ ^ 2) + L / 2 * ((L⁻¹) ^ 2 * ‖gradient f x‖ ^ 2) =
        f x - (1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by
    field_simp [hL_pos.ne']
    ring
  linarith

end DescentLemma

section SecondOrderOptimality

/-- Second-order necessary optimality condition on `ι → ℝ`: at any local minimum `x` of a `C²`
function `f`, the Hessian matrix `hessianMat f x` is positive semidefinite. -/
theorem posSemidef_hessianMat_of_isLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ} (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    (hessianMat f x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_hessianMat hf, fun v ↦ ?_⟩
  simp only [star_trivial]
  by_contra hneg
  push Not at hneg
  let c : ℝ := -(v ⬝ᵥ (hessianMat f x *ᵥ v))
  have hc : 0 < c := neg_pos.mpr hneg
  have hstat : fderiv ℝ f x = 0 := hmin.fderiv_eq_zero
  have hcont : ContinuousAt ((fun M : Matrix ι ι ℝ ↦ v ⬝ᵥ (M *ᵥ v)) ∘ hessianMat f) x :=
    (continuous_quadForm_matrix v).continuousAt.comp (continuousAt_hessianMat hf)
  have hlt : v ⬝ᵥ (hessianMat f x *ᵥ v) < -(c / 2) := by
    dsimp only [c]
    linarith
  have hEv : ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ 2 f y ∧ f x ≤ f y ∧ v ⬝ᵥ (hessianMat f y *ᵥ v) < -(c / 2) := by
    filter_upwards [hf.eventually (by simp), hmin, hcont.eventually (Iio_mem_nhds hlt)] with
      y hy1 hy2 hy3
    exact ⟨hy1, hy2, hy3⟩
  have hline : ContinuousAt (fun t : ℝ ↦ x + t • v) 0 := by fun_prop
  have hEv' : ∀ᶠ y in 𝓝 (x + (0 : ℝ) • v),
      ContDiffAt ℝ 2 f y ∧ f x ≤ f y ∧ v ⬝ᵥ (hessianMat f y *ᵥ v) < -(c / 2) := by
    simpa using hEv
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hline.eventually hEv')
  let ε : ℝ := δ / 2
  have hε_pos : 0 < ε := half_pos hδ_pos
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 f (x + (t * ε) • v) ∧
        f x ≤ f (x + (t * ε) • v) ∧
        v ⬝ᵥ (hessianMat f (x + (t * ε) • v) *ᵥ v) < -(c / 2) := fun t ht ↦ by
    apply hδ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg ht.1 hε_pos.le)]
    nlinarith [ht.2, hε_pos, show ε = δ / 2 from rfl]
  have hcd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ 2 f (x + t • (ε • v)) := fun t ht ↦ by
    rw [smul_smul]
    exact (hseg t ht).1
  obtain ⟨θ, hθ, hEq⟩ := taylor2_lagrange_remainder hcd
  rw [hstat, zero_apply, add_zero] at hEq
  have hq : (ε • v) ⬝ᵥ (hessianMat f (x + θ • (ε • v)) *ᵥ (ε • v)) < -(c / 2) * ε ^ 2 := by
    have hscale :
        (ε • v) ⬝ᵥ (hessianMat f (x + θ • (ε • v)) *ᵥ (ε • v)) =
          ε ^ 2 * (v ⬝ᵥ (hessianMat f (x + (θ * ε) • v) *ᵥ v)) := by
      rw [smul_smul, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hscale]
    nlinarith [(hseg θ ⟨hθ.1.le, hθ.2.le⟩).2.2, sq_pos_of_pos hε_pos]
  have hle : f x ≤ f (x + ε • v) := by
    simpa [one_mul] using (hseg 1 ⟨zero_le_one, le_rfl⟩).2.1
  nlinarith [hEq, hq, hle, hc, sq_pos_of_pos hε_pos]

/-- Second-order necessary optimality condition on `EuclideanSpace ℝ ι`. -/
theorem euclidean_posSemidef_hessianMat_of_isLocalMin {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hmin : IsLocalMin f x) :
    (euclideanHessianMat f x).PosSemidef := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  rw [euclideanHessianMat_eq_hessianMat]
  have hf' : ContDiffAt ℝ 2 (f ∘ e) x.ofLp := hf.comp x.ofLp e.contDiff.contDiffAt
  have hmin1 : IsLocalMin f (e x.ofLp) := by simpa [e] using hmin
  exact posSemidef_hessianMat_of_isLocalMin hf' (hmin1.comp_of_tendsto e.continuousAt)

/-- Second-order sufficient quadratic-growth criterion on `ι → ℝ`: if `f` is `C²` at a
stationary point `x` with positive definite Hessian `hessianMat f x`, then there exists `μ > 0`
such that `f x + μ * ((y - x) ⬝ᵥ (y - x)) ≤ f y` for all `y` in a neighborhood of `x`. -/
theorem exists_quadratic_growth_of_posDef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hstat : fderiv ℝ f x = 0) (hpd : (hessianMat f x).PosDef) :
    ∃ μ > 0, ∀ᶠ y in 𝓝 x, f x + μ * ((y - x) ⬝ᵥ (y - x)) ≤ f y := by
  obtain ⟨c, hc_pos, hcoerc⟩ := exists_coercivity_of_posDef hpd
  let N : ℝ := (Fintype.card ι : ℝ) + 1
  have hN_pos : 0 < N := by positivity
  let η : ℝ := c / (2 * N)
  have hη_pos : 0 < η := div_pos hc_pos (mul_pos zero_lt_two hN_pos)
  have hH_ev : ∀ᶠ z in 𝓝 x,
      ContDiffAt ℝ 2 f z ∧ ∀ i j : ι, |hessianMat f z i j - hessianMat f x i j| < η := by
    refine (hf.eventually (by simp)).and ?_
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    have hij : ContinuousAt ((fun M : Matrix ι ι ℝ ↦ M i j) ∘ hessianMat f) x := by
      have hcoord : Continuous (fun M : Matrix ι ι ℝ ↦ M i j) := by fun_prop
      exact hcoord.continuousAt.comp (continuousAt_hessianMat hf)
    have hball : {r : ℝ | |r - hessianMat f x i j| < η} ∈ 𝓝 (hessianMat f x i j) := by
      simpa [Metric.ball, Real.dist_eq] using Metric.ball_mem_nhds (hessianMat f x i j) hη_pos
    exact hij.eventually hball
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hH_ev
  refine ⟨c / 4, by linarith, Metric.eventually_nhds_iff.mpr ⟨δ, hδ_pos, fun y hy ↦ ?_⟩⟩
  let h : ι → ℝ := y - x
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ContDiffAt ℝ 2 f (x + t • h) ∧
        ∀ i j : ι, |hessianMat f (x + t • h) i j - hessianMat f x i j| < η := fun t ht ↦ by
    apply hδ
    rw [dist_eq_norm] at hy ⊢
    have hsub : x + t • h - x = t • (y - x) := by simp [h]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) ht.2) hy
  have hT := taylor2_integral_remainder fun t ht ↦ (hseg t ht).1
  have hxy : x + h = y := add_sub_cancel x y
  rw [hxy, hstat, zero_apply, add_zero] at hT
  have hdiff_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |h ⬝ᵥ ((hessianMat f (x + t • h) - hessianMat f x) *ᵥ h)| ≤ (c / 2) * (h ⬝ᵥ h) :=
    fun t ht ↦ by
    have hsum_le :
        |h ⬝ᵥ ((hessianMat f (x + t • h) - hessianMat f x) *ᵥ h)| ≤
          η * (∑ i : ι, |h i|) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply]
      calc
        |∑ i : ι, h i * ∑ j : ι, (hessianMat f (x + t • h) i j - hessianMat f x i j) * h j|
            ≤ ∑ i : ι,
                |h i * ∑ j : ι, (hessianMat f (x + t • h) i j - hessianMat f x i j) * h j| :=
          Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : ι, |h i| * ∑ j : ι, η * |h j| := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          calc
            |∑ j : ι, (hessianMat f (x + t • h) i j - hessianMat f x i j) * h j|
                ≤ ∑ j : ι, |(hessianMat f (x + t • h) i j - hessianMat f x i j) * h j| :=
              Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ j : ι, η * |h j| := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul_of_nonneg_right ((hseg t ht).2 i j).le (abs_nonneg _)
        _ = η * (∑ i : ι, |h i|) ^ 2 := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
          ring
    have hcs : (∑ i : ι, |h i|) ^ 2 ≤ (Fintype.card ι : ℝ) * (h ⬝ᵥ h) := by
      have hsq := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i : ι ↦ |h i|)
      simpa [dotProduct, sq, sq_abs] using hsq
    have hcard_le : (Fintype.card ι : ℝ) ≤ N := by
      dsimp only [N]
      linarith
    have hdot_nn : 0 ≤ h ⬝ᵥ h := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (h i)
    calc
      |h ⬝ᵥ ((hessianMat f (x + t • h) - hessianMat f x) *ᵥ h)|
          ≤ η * (∑ i : ι, |h i|) ^ 2 := hsum_le
      _ ≤ η * ((Fintype.card ι : ℝ) * (h ⬝ᵥ h)) := mul_le_mul_of_nonneg_left hcs hη_pos.le
      _ ≤ η * (N * (h ⬝ᵥ h)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hdot_nn) hη_pos.le
      _ = (c / 2) * (h ⬝ᵥ h) := by
        dsimp only [η]
        field_simp [hN_pos.ne']
  have hlower : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      (c / 2) * (h ⬝ᵥ h) ≤ h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h) := fun t ht ↦ by
    have habs := abs_le.mp (hdiff_bound t ht)
    have hsplit :
        h ⬝ᵥ ((hessianMat f (x + t • h) - hessianMat f x) *ᵥ h) =
          h ⬝ᵥ (hessianMat f (x + t • h) *ᵥ h) - h ⬝ᵥ (hessianMat f x *ᵥ h) := by
      simp [Matrix.sub_mulVec, dotProduct_sub]
    rw [hsplit] at habs
    linarith [hcoerc h, habs.1]
  have hmono := intervalIntegral.integral_mono_on zero_le_one
    (intervalIntegrable_one_sub_mul_const _)
    (intervalIntegrable_one_sub_hessian_quad fun t ht ↦ (hseg t ht).1) fun t ht ↦
    mul_le_mul_of_nonneg_left (hlower t ht) (sub_nonneg.mpr ht.2)
  rw [intervalIntegral.integral_mul_const, integral_one_sub_zero_one] at hmono
  linarith

/-- Second-order sufficient strict local minimum condition on `ι → ℝ`:
if `f` is `C²` at `x`, `fderiv ℝ f x = 0`, and `hessianMat f x` is positive definite, then
`f x < f y` for all `y ≠ x` in a neighborhood of `x`. -/
theorem isStrictLocalMin_of_posDef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hstat : fderiv ℝ f x = 0) (hpd : (hessianMat f x).PosDef) :
    ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  obtain ⟨μ, hμ_pos, hgrowth⟩ := exists_quadratic_growth_of_posDef_hessianMat hf hstat hpd
  filter_upwards [nhdsWithin_le_nhds hgrowth, self_mem_nhdsWithin] with y hy hne
  have hsub_ne : y - x ≠ 0 := sub_ne_zero.mpr hne
  have hdot_pos : 0 < (y - x) ⬝ᵥ (y - x) := by
    obtain ⟨i, hi⟩ : ∃ i : ι, (y - x) i ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hsub_ne (funext hall)
    have hterm : 0 < (y - x) i * (y - x) i := mul_self_pos.mpr hi
    have hle : (y - x) i * (y - x) i ≤ ∑ k : ι, (y - x) k * (y - x) k :=
      Finset.single_le_sum (fun k _ ↦ mul_self_nonneg ((y - x) k)) (Finset.mem_univ i)
    exact lt_of_lt_of_le hterm hle
  nlinarith

/-- Second-order sufficient local minimum condition on `ι → ℝ`. -/
theorem isLocalMin_of_posDef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → ℝ) → ℝ} {x : ι → ℝ}
    (hf : ContDiffAt ℝ 2 f x) (hstat : fderiv ℝ f x = 0) (hpd : (hessianMat f x).PosDef) :
    IsLocalMin f x := by
  obtain ⟨μ, hμ_pos, hgrowth⟩ := exists_quadratic_growth_of_posDef_hessianMat hf hstat hpd
  filter_upwards [hgrowth] with y hy
  have hdot_nn : 0 ≤ (y - x) ⬝ᵥ (y - x) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((y - x) i)
  nlinarith

/-- Second-order sufficient quadratic-growth criterion on `EuclideanSpace ℝ ι`:
if `f` is `C²` at `x`, `gradient f x = 0`, and `euclideanHessianMat f x` is positive definite,
then `∃ μ > 0, ∀ᶠ y in 𝓝 x, f x + μ * ‖y - x‖ ^ 2 ≤ f y`. -/
theorem euclidean_exists_quadratic_growth_of_posDef_hessianMat {ι : Type*} [Fintype ι]
    [DecidableEq ι] {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hstat : gradient f x = 0)
    (hpd : (euclideanHessianMat f x).PosDef) :
    ∃ μ > 0, ∀ᶠ y in 𝓝 x, f x + μ * ‖y - x‖ ^ 2 ≤ f y := by
  let e : (ι → ℝ) ≃L[ℝ] EuclideanSpace ℝ ι := (EuclideanSpace.equiv ι ℝ).symm
  have hf' : ContDiffAt ℝ 2 (f ∘ e) x.ofLp := hf.comp x.ofLp e.contDiff.contDiffAt
  have hstat' : fderiv ℝ (f ∘ e) x.ofLp = 0 := by
    ext v
    have hdiff : DifferentiableAt ℝ f x := hf.differentiableAt (by simp)
    rw [fderiv_comp x.ofLp (by simpa [e] using hdiff) e.differentiableAt, e.fderiv]
    simp only [ContinuousLinearMap.comp_apply, zero_apply]
    have hgrad : fderiv ℝ f x (e v) = ⟪gradient f x, e v⟫_ℝ := (inner_gradient_left).symm
    change fderiv ℝ f x (e v) = 0
    rw [hgrad, hstat, inner_zero_left]
  have hpd' : (hessianMat (f ∘ e) x.ofLp).PosDef := by
    have hfun : (fun y : ι → ℝ ↦ f (WithLp.toLp 2 y)) = f ∘ e := rfl
    rw [euclideanHessianMat_eq_hessianMat, hfun] at hpd
    exact hpd
  obtain ⟨μ, hμ_pos, hgrowth⟩ := exists_quadratic_growth_of_posDef_hessianMat hf' hstat' hpd'
  refine ⟨μ, hμ_pos, ?_⟩
  have hev : ∀ᶠ y in 𝓝 x,
      f (e x.ofLp) + μ * ((y.ofLp - x.ofLp) ⬝ᵥ (y.ofLp - x.ofLp)) ≤ f (e y.ofLp) :=
    (EuclideanSpace.equiv ι ℝ).continuousAt.eventually hgrowth
  filter_upwards [hev] with y hy
  have hnorm : (y.ofLp - x.ofLp) ⬝ᵥ (y.ofLp - x.ofLp) = ‖y - x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [dotProduct, sq]
  simpa [e, hnorm] using hy

/-- Second-order sufficient strict local minimum condition on `EuclideanSpace ℝ ι`. -/
theorem euclidean_isStrictLocalMin_of_posDef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hstat : gradient f x = 0)
    (hpd : (euclideanHessianMat f x).PosDef) :
    ∀ᶠ y in 𝓝[≠] x, f x < f y := by
  obtain ⟨μ, hμ_pos, hgrowth⟩ :=
    euclidean_exists_quadratic_growth_of_posDef_hessianMat hf hstat hpd
  filter_upwards [nhdsWithin_le_nhds hgrowth, self_mem_nhdsWithin] with y hy hne
  have hnorm_pos : 0 < ‖y - x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
  nlinarith

/-- Second-order sufficient local minimum condition on `EuclideanSpace ℝ ι`. -/
theorem euclidean_isLocalMin_of_posDef_hessianMat {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    (hf : ContDiffAt ℝ 2 f x) (hstat : gradient f x = 0)
    (hpd : (euclideanHessianMat f x).PosDef) :
    IsLocalMin f x := by
  obtain ⟨μ, hμ_pos, hgrowth⟩ :=
    euclidean_exists_quadratic_growth_of_posDef_hessianMat hf hstat hpd
  filter_upwards [hgrowth] with y hy
  nlinarith [sq_nonneg ‖y - x‖]

end SecondOrderOptimality

section ExamplesAndSharpness

/-- Concrete non-vacuity witness: `f(x) = (x 0) ^ 2 + 2 * x 0 * x 1 + 3 * (x 1) ^ 2` is globally
convex on `Fin 2 → ℝ` by the positive-semidefinite Hessian characterization. -/
theorem convexOn_example_quadratic :
    ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ))
      (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + 2 * y 0 * y 1 + 3 * (y 1) ^ 2) := by
  have hcd : ContDiffOn ℝ 2
      (fun y : Fin 2 → ℝ ↦ (y 0) ^ 2 + 2 * y 0 * y 1 + 3 * (y 1) ^ 2) Set.univ := by
    fun_prop
  rw [convexOn_iff_posSemidef_hessianMat isOpen_univ convex_univ hcd]
  intro x _
  rw [hessianMat_example_quadratic, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
    nlinarith [sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]

/-- Concrete non-vacuity witness: `f(x) = (x 0) ^ 2 + 2 * x 0 * x 1 + 3 * (x 1) ^ 2` attains a
strict local minimum at `0 : Fin 2 → ℝ` by the positive-definite Hessian criterion. -/
theorem isStrictLocalMin_example_quadratic :
    ∀ᶠ y in 𝓝[≠] (0 : Fin 2 → ℝ),
      ((0 : Fin 2 → ℝ) 0) ^ 2 + 2 * (0 : Fin 2 → ℝ) 0 * (0 : Fin 2 → ℝ) 1 +
          3 * ((0 : Fin 2 → ℝ) 1) ^ 2 <
        (y 0) ^ 2 + 2 * y 0 * y 1 + 3 * (y 1) ^ 2 := by
  let f : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0) ^ 2 + 2 * y 0 * y 1 + 3 * (y 1) ^ 2
  have hcd : ContDiffAt ℝ 2 f 0 := by fun_prop
  have hstat : fderiv ℝ f 0 = 0 := by
    have hmin : IsLocalMin f 0 := Filter.Eventually.of_forall fun y ↦ by
      simp only [f, Pi.zero_apply]
      nlinarith [sq_nonneg (y 0 + y 1), sq_nonneg (y 1)]
    exact hmin.fderiv_eq_zero
  have hpd : (hessianMat f 0).PosDef := by
    rw [hessianMat_example_quadratic, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v hv ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
      have hnz : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
        by_contra h
        push Not at h
        apply hv
        ext i
        fin_cases i
        · exact h.1
        · exact h.2
      rcases hnz with h0 | h1
      · by_cases h1' : v 1 = 0
        · rw [h1']
          nlinarith [sq_pos_of_ne_zero h0]
        · nlinarith [sq_nonneg (v 0 + v 1), sq_pos_of_ne_zero h1']
      · nlinarith [sq_nonneg (v 0 + v 1), sq_pos_of_ne_zero h1]
  exact isStrictLocalMin_of_posDef_hessianMat hcd hstat hpd

/-- Concrete non-vacuity witness for strong convexity: `y ↦ ‖y‖ ^ 2` on `EuclideanSpace ℝ (Fin 2)`
is `2`-strongly convex via `strongConvexOn_iff_posSemidef_euclideanHessianMat`. -/
theorem strongConvexOn_example_euclidean_norm_sq :
    StrongConvexOn (Set.univ : Set (EuclideanSpace ℝ (Fin 2))) 2 (fun y ↦ ‖y‖ ^ 2) := by
  have hcd : ContDiffOn ℝ 2 (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) Set.univ :=
    (contDiff_norm_sq ℝ).contDiffOn
  rw [strongConvexOn_iff_posSemidef_euclideanHessianMat isOpen_univ convex_univ hcd]
  intro x _
  have hfun : (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2) =
      fun y ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖y‖ ^ 2) := by
    ext y
    ring
  rw [hfun, euclideanHessianMat_smul, euclideanHessianMat_half_norm_sq, sub_self]
  exact Matrix.PosSemidef.zero

/-- Sharpness witness for `isStrictLocalMin_of_posDef_hessianMat`:
`f(x) = (x 0) ^ 3 + (x 1) ^ 2` on `Fin 2 → ℝ` is `C²` with `fderiv ℝ f 0 = 0` and positive
semidefinite Hessian at `0`, yet `0` is not a local minimum. -/
theorem hessianMat_cubic_saddle_posSemidef_not_isLocalMin :
    let f : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0) ^ 3 + (y 1) ^ 2
    fderiv ℝ f 0 = 0 ∧ (hessianMat f 0).PosSemidef ∧ ¬ IsLocalMin f 0 := by
  intro f
  let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0
  let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1
  have hfd : fderiv ℝ f 0 = 0 := by
    have hp0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 0) ^ 3)
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (0 : Fin 2 → ℝ) := by
      have hcomp := (hasDerivAt_pow 3 (0 : ℝ)).comp_hasFDerivAt (0 : Fin 2 → ℝ) p0.hasFDerivAt
      simpa [Function.comp_def, p0] using hcomp
    have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2)
        (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (0 : Fin 2 → ℝ) := by
      have hcomp := (hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (0 : Fin 2 → ℝ) p1.hasFDerivAt
      simpa [Function.comp_def, p1] using hcomp
    have hfun : f = (fun y : Fin 2 → ℝ ↦ (y 0) ^ 3) + fun y : Fin 2 → ℝ ↦ (y 1) ^ 2 := rfl
    rw [hfun]
    simpa using (hp0.add hp1).fderiv
  have hH_eq : hessianMat f 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 0
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => 2 := by
    have h0 : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ (y 0) ^ 3) 0 := by fun_prop
    have h1 : ContDiffAt ℝ 2 (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2) 0 := by fun_prop
    rw [show f = fun y ↦ (y 0) ^ 3 + (y 1) ^ 2 from rfl, hessianMat_add h0 h1]
    have hH0 : hessianMat (fun y : Fin 2 → ℝ ↦ (y 0) ^ 3) 0 = 0 := by
      have hfd0 : fderiv ℝ (fun y : Fin 2 → ℝ ↦ (y 0) ^ 3) = fun y ↦ (3 * (y 0) ^ 2) • p0 := by
        ext y v
        have hp0 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ (z 0) ^ 3)
            ((3 * (y 0) ^ 2) • p0) y := by
          have hcomp := (hasDerivAt_pow 3 (y 0)).comp_hasFDerivAt y p0.hasFDerivAt
          convert hcomp using 1
          ext w
          simp [p0]
        rw [hp0.fderiv]
      have hd0 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 3 * (y 0) ^ 2)
          (0 : (Fin 2 → ℝ) →L[ℝ] ℝ) (0 : Fin 2 → ℝ) := by
        have hcomp := ((hasDerivAt_pow 2 (0 : ℝ)).comp_hasFDerivAt (0 : Fin 2 → ℝ)
          p0.hasFDerivAt).const_mul 3
        simpa [Function.comp_def, p0] using hcomp
      have hfd2 : fderiv ℝ (fderiv ℝ (fun y : Fin 2 → ℝ ↦ (y 0) ^ 3)) 0 = 0 := by
        rw [hfd0]
        simpa using (hd0.smul_const p0).fderiv
      ext i j
      rw [hessianMat_apply_eq_fderiv_fderiv, hfd2]
      simp
    have hH1 : hessianMat (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2) 0 =
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 0
          | 0, 1 => 0
          | 1, 0 => 0
          | 1, 1 => 2 := by
      let A : Matrix (Fin 2) (Fin 2) ℝ :=
        Matrix.of fun i j : Fin 2 ↦
          match i, j with
          | 0, 0 => 0
          | 0, 1 => 0
          | 1, 0 => 0
          | 1, 1 => 2
      have hA : A.IsSymm := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      have hfun : (fun y : Fin 2 → ℝ ↦ (y 1) ^ 2) =
          fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y)) := by
        ext y
        simp only [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
        ring
      rw [hfun]
      exact hessianMat_half_quadForm hA 0
    rw [hH0, hH1, zero_add]
  have hpsd : (hessianMat f 0).PosSemidef := by
    rw [hH_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v ↦ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply]
      nlinarith [sq_nonneg (v 1)]
  have hnotmin : ¬ IsLocalMin f 0 := by
    intro hmin
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hmin
    let y : Fin 2 → ℝ := fun i ↦ if i = 0 then -(δ / 2) else 0
    have hy_ball : dist y 0 < δ := by
      rw [dist_zero_right, pi_norm_lt_iff hδ_pos]
      intro i
      fin_cases i
      · simp [y, abs_of_pos hδ_pos]
        linarith
      · simpa [y] using hδ_pos
    have hle := hδ hy_ball
    have hval : f y = -(δ / 2) ^ 3 := by
      simp [f, y]
      ring
    have h0val : f 0 = 0 := by simp [f]
    rw [hval, h0val] at hle
    have hneg_val : -(δ / 2) ^ 3 < 0 := neg_lt_zero.mpr (pow_pos (half_pos hδ_pos) 3)
    linarith
  exact ⟨hfd, hpsd, hnotmin⟩

/-- Sharpness witness for `convexOn_iff_posSemidef_hessianMat`: the hyperbolic saddle
`f(x) = (x 0) ^ 2 - (x 1) ^ 2` is not convex on `Set.univ` and has indefinite Hessian at `0`. -/
theorem not_convexOn_hyperbolic_saddle :
    let f : (Fin 2 → ℝ) → ℝ := fun y ↦ (y 0) ^ 2 - (y 1) ^ 2
    ¬ ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) f ∧ ¬ (hessianMat f 0).PosSemidef := by
  intro f
  have hcd : ContDiffOn ℝ 2 f Set.univ := by fun_prop
  have hH_eq : hessianMat f 0 =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => -2 := by
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => 2
        | 0, 1 => 0
        | 1, 0 => 0
        | 1, 1 => -2
    have hA : A.IsSymm := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    have hfun : f = fun y : Fin 2 → ℝ ↦ (1 / 2 : ℝ) * (y ⬝ᵥ (A *ᵥ y)) := by
      ext y
      simp only [f, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
      ring
    rw [hfun]
    exact hessianMat_half_quadForm hA 0
  have hnotpsd : ¬ (hessianMat f 0).PosSemidef := by
    rw [hH_eq, Matrix.posSemidef_iff_dotProduct_mulVec]
    rintro ⟨_, hge⟩
    have hbad := hge (Pi.single 1 1)
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Pi.single_apply] at hbad
    norm_num at hbad
  have hnotconv : ¬ ConvexOn ℝ (Set.univ : Set (Fin 2 → ℝ)) f := by
    rw [convexOn_iff_posSemidef_hessianMat isOpen_univ convex_univ hcd]
    intro hall
    exact hnotpsd (hall 0 trivial)
  exact ⟨hnotconv, hnotpsd⟩

end ExamplesAndSharpness

end CalculusMatrix
