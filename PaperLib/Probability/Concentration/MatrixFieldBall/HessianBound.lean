module

public import PaperLib.Optimization.SecondOrder.SecondOrderStationarity
public import Mathlib.Analysis.CStarAlgebra.Matrix

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Uniform Hessian Operator-Norm Bound and Euclidean Hessian Matrix API

This module establishes:

1. **Uniform Hessian operator-norm bound**
   (`Optimization.norm_hessianOperator_le_sqrt_two_mul`): on any real Hilbert
   space `E`, if `f` is convex on `Set.univ`, globally `L₀`-Lipschitz (`0 ≤ L₀`), and has
   `L`-Lipschitz Hessian, then `‖TauCeti.hessianOperator f x‖ ≤ √(2 * L * L₀)` everywhere.
2. **Euclidean Hessian matrix API** (`Matrix.hessianOpMatrix`): matrix representation of
   `TauCeti.hessianOperator` in the canonical orthonormal basis `EuclideanSpace.basisFun (Fin d) ℝ`,
   establishing symmetry, positive semidefiniteness under convexity, isometric `L2Operator` norm
   identification, `L`-Lipschitzness, the `√(2 * L * L₀)` bound, and linearity (`neg`, `add`,
   `const_mul`, `sum`, `avg_eq`).
3. **Concrete `Fin 2` sharpness witnesses**: an explicit `C^{2,1}` piecewise-cubic convex
   `(1 / 2)`-Lipschitz `1`-Hessian-Lipschitz function on `EuclideanSpace ℝ (Fin 2)` attaining
   `‖hessianOpMatrix f 0‖ = 1 = √(2 * 1 * (1 / 2))`, and `x ↦ ‖x‖ ^ 2 / 2` refuting the bound
   when global `L₀`-Lipschitzness is dropped.

## Main declarations

* `Optimization.inner_hessianOperator_self_nonneg`,
  `Optimization.norm_hessianOperator_le_sqrt_two_mul`.
* `Matrix.hessianOpMatrix`, `Matrix.hessianOpMatrix_def`, `Matrix.toEuclideanLin_hessianOpMatrix`,
  `Matrix.toEuclideanCLM_hessianOpMatrix`, `Matrix.hessianOpMatrix_apply`,
  `Matrix.isSymm_hessianOpMatrix`, `Matrix.posSemidef_hessianOpMatrix_of_convexOn`,
  `Matrix.l2_opNorm_hessianOpMatrix_eq`, `Matrix.l2_opNorm_hessianOpMatrix_sub_le`,
  `Matrix.l2_opNorm_hessianOpMatrix_le_sqrt_two_mul`, `Matrix.hessianOpMatrix_neg`,
  `Matrix.hessianOpMatrix_add`, `Matrix.hessianOpMatrix_const_mul`, `Matrix.hessianOpMatrix_sum`,
  `Matrix.hessianOpMatrix_avg_eq`.
* `Matrix.hessianOpMatrix_tentCubic_sharpness_fin_two`,
  `Matrix.not_l2_opNorm_hessianOpMatrix_le_of_not_lipschitz_fin_two`.
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

/-! ### 1. Uniform Hessian Operator-Norm Bound on Real Hilbert Spaces -/

namespace Optimization

open PaperLib.Optimization TauCeti

section HessianOpBound

private lemma opNorm_le_of_isSymmetric_of_inner_nonneg_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {H : E →L[ℝ] E} (hsym : (H : E →ₗ[ℝ] E).IsSymmetric)
    (hpsd : ∀ u : E, 0 ≤ ⟪H u, u⟫) {C : ℝ} (hC : 0 ≤ C)
    (hunit : ∀ v : E, ‖v‖ = 1 → ⟪H v, v⟫ ≤ C) : ‖H‖ ≤ C := by
  have hquad : ∀ u : E, ⟪H u, u⟫ ≤ C * ‖u‖ ^ 2 := by
    intro u
    by_cases hu : u = 0
    · subst hu; simp
    · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hvn : ‖‖u‖⁻¹ • u‖ = 1 := by
        simp [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hun.le), inv_mul_cancel₀ hun.ne']
      have hv := hunit (‖u‖⁻¹ • u) hvn
      simp only [map_smul, real_inner_smul_left, real_inner_smul_right] at hv
      have hmul := mul_le_mul_of_nonneg_right hv (sq_nonneg ‖u‖)
      calc ⟪H u, u⟫ = (‖u‖⁻¹ * (‖u‖⁻¹ * ⟪H u, u⟫)) * ‖u‖ ^ 2 := by field_simp [hun.ne']
        _ ≤ C * ‖u‖ ^ 2 := hmul
  refine ContinuousLinearMap.opNorm_le_bound H hC fun x ↦ ?_
  set w : E := H x
  have hquad_poly : ∀ t : ℝ, 0 ≤ ⟪H x, x⟫ + 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪H w, w⟫ := fun t ↦ by
    have h0 := hpsd (x + t • w)
    have hxw : ⟪H x, w⟫ = ‖w‖ ^ 2 := real_inner_self_eq_norm_sq w
    have hsym_xw : ⟪H w, x⟫ = ⟪w, H x⟫ := hsym w x
    have h_exp : ⟪H (x + t • w), x + t • w⟫ =
        ⟪H x, x⟫ + 2 * t * ‖w‖ ^ 2 + t ^ 2 * ⟪H w, w⟫ := by
      simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
        real_inner_smul_right]
      rw [hxw, hsym_xw, show ⟪w, H x⟫ = ‖w‖ ^ 2 from real_inner_self_eq_norm_sq w]
      ring
    linarith
  by_cases hwn : w = 0
  · change ‖w‖ ≤ C * ‖x‖; rw [hwn, norm_zero]; positivity
  · have hw2 : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hwn)
    by_cases hw0 : ⟪H w, w⟫ = 0
    · have hbad := hquad_poly (-(⟪H x, x⟫ + 1) / (2 * ‖w‖ ^ 2))
      rw [hw0, mul_zero, add_zero] at hbad
      have hcalc : 2 * (-(⟪H x, x⟫ + 1) / (2 * ‖w‖ ^ 2)) * ‖w‖ ^ 2 = -(⟪H x, x⟫ + 1) := by
        field_simp [hw2.ne']
      linarith
    · have hw_pos : 0 < ⟪H w, w⟫ := (hpsd w).lt_of_ne' hw0
      have hdisc := hquad_poly (-(‖w‖ ^ 2) / ⟪H w, w⟫)
      have hmul := mul_le_mul_of_nonneg_left hdisc hw_pos.le
      have halg : ⟪H w, w⟫ * (⟪H x, x⟫ + 2 * (-(‖w‖ ^ 2) / ⟪H w, w⟫) * ‖w‖ ^ 2 +
          (-(‖w‖ ^ 2) / ⟪H w, w⟫) ^ 2 * ⟪H w, w⟫) =
          ⟪H x, x⟫ * ⟪H w, w⟫ - (‖w‖ ^ 2) ^ 2 := by
        field_simp [hw_pos.ne']; ring
      rw [mul_zero, halg] at hmul
      have h4 : ‖w‖ ^ 4 ≤ (C * ‖x‖) ^ 2 * ‖w‖ ^ 2 := by
        calc ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
          _ ≤ ⟪H x, x⟫ * ⟪H w, w⟫ := by linarith
          _ ≤ (C * ‖x‖ ^ 2) * (C * ‖w‖ ^ 2) :=
              mul_le_mul (hquad x) (hquad w) (hpsd w) (mul_nonneg hC (sq_nonneg _))
          _ = (C * ‖x‖) ^ 2 * ‖w‖ ^ 2 := by ring
      have hsq : ‖w‖ ^ 2 ≤ (C * ‖x‖) ^ 2 := by
        nlinarith [show ‖w‖ ^ 4 = ‖w‖ ^ 2 * ‖w‖ ^ 2 by ring]
      exact (sq_le_sq₀ (norm_nonneg w) (mul_nonneg hC (norm_nonneg x))).mp hsq

private lemma inner_hessianOperator_self_nonneg_of_eventually {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} {x : E}
    (hconv : ConvexOn ℝ univ f) (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ (gradient f) x) (v : E) :
    0 ≤ ⟪hessianOperator f x v, v⟫ := by
  have hmono : ∀ᶠ t : ℝ in 𝓝[>] 0,
      0 ≤ ⟪slope (fun s ↦ gradient f (x + s • v)) 0 t, v⟫ := by
    have hfx : DifferentiableAt ℝ f x := hf.self_of_nhds
    have htend : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] 0) (𝓝 x) :=
      ((continuous_const.add (continuous_id.smul continuous_const)).tendsto 0 |>.mono_left
        nhdsWithin_le_nhds).trans_eq (by simp)
    filter_upwards [htend.eventually hf, self_mem_nhdsWithin] with t hft (ht : 0 < t)
    have h1 := hconv.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt.mp hfx.hasGradientAt) (x + t • v)
    have h2 := hconv.add_inner_le_of_hasFDerivAt
      (hasGradientAt_iff_hasFDerivAt.mp hft.hasGradientAt) x
    have hgrad_mono : 0 ≤ ⟪gradient f (x + t • v) - gradient f x, t • v⟫ := by
      have ha : f x + ⟪gradient f x, t • v⟫ ≤ f (x + t • v) := by simpa using h1
      have hb : f (x + t • v) + ⟪gradient f (x + t • v), -(t • v)⟫ ≤ f x := by
        simpa [sub_eq_add_neg] using h2
      rw [inner_neg_right] at hb
      rw [inner_sub_left]; linarith
    rw [real_inner_smul_right] at hgrad_mono
    have hnn : 0 ≤ ⟪gradient f (x + t • v) - gradient f x, v⟫ :=
      nonneg_of_mul_nonneg_right hgrad_mono ht
    rw [slope_def_module, zero_smul, add_zero, sub_zero, real_inner_smul_left]
    exact mul_nonneg (inv_nonneg.mpr ht.le) hnn
  have hpath : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have hderiv : HasDerivAt (fun s : ℝ ↦ gradient f (x + s • v)) (hessianOperator f x v) 0 := by
    have hfgrad : HasFDerivAt (gradient f) (hessianOperator f x) (x + (0 : ℝ) • v) := by
      simpa only [zero_smul, add_zero, fderiv_gradient] using hg.hasFDerivAt
    simpa [Function.comp_def] using hfgrad.comp_hasDerivAt 0 hpath
  have htend : Tendsto (fun t : ℝ ↦ ⟪slope (fun s ↦ gradient f (x + s • v)) 0 t, v⟫)
      (𝓝[>] (0 : ℝ)) (𝓝 ⟪hessianOperator f x v, v⟫) := by
    have hslope : Tendsto (slope (fun s ↦ gradient f (x + s • v)) 0) (𝓝[>] (0 : ℝ))
        (𝓝 (hessianOperator f x v)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left
        (nhdsWithin_mono (0 : ℝ) fun t ht ↦ ne_of_gt (Set.mem_Ioi.mp ht))
    exact hslope.inner tendsto_const_nhds
  exact ge_of_tendsto htend hmono

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- On a real Hilbert space, a twice-differentiable convex function has positive semidefinite
Hessian operator at every point `x`. -/
theorem inner_hessianOperator_self_nonneg {L : ℝ} {f : E → ℝ}
    (h : PaperLib.Optimization.HasLipschitzHessian L f) (hconv : ConvexOn ℝ univ f) (x v : E) :
    0 ≤ ⟪hessianOperator f x v, v⟫ :=
  inner_hessianOperator_self_nonneg_of_eventually hconv
    (Eventually.of_forall h.differentiable) (h.differentiable_gradient x) v

/-- **Uniform Hessian operator-norm bound (`√(2 L L₀)`):** on any real Hilbert space `E`, if
`f` is convex on `Set.univ`, globally `L₀`-Lipschitz (`0 ≤ L₀`), and has `L`-Lipschitz Hessian,
then `‖hessianOperator f x‖ ≤ √(2 * L * L₀)` at every `x : E`. -/
theorem norm_hessianOperator_le_sqrt_two_mul {L L₀ : ℝ} {f : E → ℝ}
    (h : PaperLib.Optimization.HasLipschitzHessian L f) (hconv : ConvexOn ℝ univ f) (hL₀ : 0 ≤ L₀)
    (hlip : ∀ x y : E, |f x - f y| ≤ L₀ * ‖x - y‖) (x : E) :
    ‖hessianOperator f x‖ ≤ √(2 * L * L₀) := by
  refine opNorm_le_of_isSymmetric_of_inner_nonneg_le (h.isSymmetric_hessian x)
    (fun v ↦ inner_hessianOperator_self_nonneg h hconv x v) (Real.sqrt_nonneg _) fun v hv ↦ ?_
  set M : ℝ := ⟪hessianOperator f x v, v⟫
  have hM_nn : 0 ≤ M := inner_hessianOperator_self_nonneg h hconv x v
  rcases hM_nn.eq_or_lt with hM0 | hMpos
  · rw [← hM0]; exact Real.sqrt_nonneg _
  let g : ℝ → ℝ := fun t ↦ ⟪gradient f (x + t • v), v⟫
  let g' : ℝ → ℝ := fun t ↦ ⟪hessianOperator f (x + t • v) v, v⟫
  have hg_bdd : ∀ t : ℝ, |g t| ≤ L₀ := fun t ↦ by
    have hfd_le : ‖fderiv ℝ f (x + t • v)‖ ≤ L₀ :=
      norm_fderiv_le_of_lip' ℝ hL₀ (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs]; exact hlip y (x + t • v))
    have hgrad_le : ‖gradient f (x + t • v)‖ ≤ L₀ := by rwa [norm_gradient_eq_norm_fderiv]
    calc |g t| = |⟪gradient f (x + t • v), v⟫| := rfl
      _ ≤ ‖gradient f (x + t • v)‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ ≤ L₀ * 1 := mul_le_mul hgrad_le hv.le (norm_nonneg v) hL₀
      _ = L₀ := mul_one L₀
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hpath : HasDerivAt (fun s : ℝ ↦ x + s • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x
    have hfgrad := (h.differentiable_gradient (x + t • v)).hasFDerivAt
    rw [fderiv_gradient] at hfgrad
    have hcomp := (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt t (hfgrad.comp_hasDerivAt t hpath)
    simpa [g, g', Function.comp_def, real_inner_comm] using hcomp
  have hg'_cont : Continuous g' := by
    have hcont_h : Continuous fun t : ℝ ↦ hessianOperator f (x + t • v) :=
      h.continuous_hessian.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact (hcont_h.clm_apply continuous_const).inner continuous_const
  have hg'_lower : ∀ t : ℝ, M - L * |t| ≤ g' t := fun t ↦ by
    have hdiff : |M - g' t| ≤ L * |t| := calc
      |M - g' t| = |⟪(hessianOperator f x - hessianOperator f (x + t • v)) v, v⟫| := by
        simp [M, g', inner_sub_left]
      _ ≤ ‖(hessianOperator f x - hessianOperator f (x + t • v)) v‖ * ‖v‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ (‖hessianOperator f x - hessianOperator f (x + t • v)‖ * ‖v‖) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg v)
      _ ≤ (L * ‖x - (x + t • v)‖ * ‖v‖) * ‖v‖ := by
          gcongr; exact h.lipschitz_hessian x (x + t • v)
      _ = L * |t| := by
          rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, hv, mul_one, mul_one,
            mul_one]
    linarith [(abs_le.mp hdiff).2]
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · set T : ℝ := (L₀ + 1) / M
    have hTpos : 0 < T := div_pos (by linarith) hMpos
    have hle : ∫ _t in (-T)..T, M ≤ ∫ t in (-T)..T, g' t := by
      refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
        (hg'_cont.intervalIntegrable _ _) fun t _ ↦ ?_
      have := hg'_lower t
      rwa [← hL0, zero_mul, sub_zero] at this
    have hlhs : ∫ _t in (-T)..T, M = 2 * L₀ + 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add, ← two_mul]
      dsimp only [T]; field_simp [hMpos.ne']
    have hrhs : ∫ t in (-T)..T, g' t = g T - g (-T) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
        (hg'_cont.intervalIntegrable _ _)
    linarith [(abs_le.mp (hg_bdd T)).2, (abs_le.mp (hg_bdd (-T))).1]
  · set a : ℝ := M / L
    have hapos : 0 < a := div_pos hMpos hLpos
    have hle : ∫ t in (-a)..a, (M - L * |t|) ≤ ∫ t in (-a)..a, g' t :=
      intervalIntegral.integral_mono_on (by linarith)
        ((continuous_const.sub (continuous_const.mul continuous_abs)).intervalIntegrable _ _)
        (hg'_cont.intervalIntegrable _ _) fun t _ ↦ hg'_lower t
    have hsplit : ∫ t in (-a)..a, (M - L * |t|) =
        (∫ t in (-a)..0, (M + L * t)) + (∫ t in (0 : ℝ)..a, (M - L * t)) := by
      have hi1 : ∫ t in (-a)..0, (M - L * |t|) = ∫ t in (-a)..0, (M + L * t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at ht; rw [abs_of_nonpos ht.2]; ring
      have hi2 : ∫ t in (0 : ℝ)..a, (M - L * |t|) = ∫ t in (0 : ℝ)..a, (M - L * t) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [Set.uIcc_of_le hapos.le] at ht; rw [abs_of_nonneg ht.1]
      rw [← hi1, ← hi2]
      exact (intervalIntegral.integral_add_adjacent_intervals
        ((continuous_const.sub (continuous_const.mul continuous_abs)).intervalIntegrable (-a) 0)
        ((continuous_const.sub (continuous_const.mul continuous_abs)).intervalIntegrable 0 a)).symm
    have hi1_val : ∫ t in (-a)..0, (M + L * t) = M ^ 2 / (2 * L) := by
      have hd : ∀ t ∈ Set.uIcc (-a) 0, HasDerivAt (fun u : ℝ ↦ M * u + L / 2 * u ^ 2)
          (M + L * t) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ M * u) M t := by
          simpa using (hasDerivAt_id t).const_mul M
        have h2 : HasDerivAt (fun u : ℝ ↦ L / 2 * u ^ 2) (L * t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul (L / 2)) using 1; ring
        exact h1.add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.add (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      dsimp only [a]; field_simp [hLpos.ne']; ring
    have hi2_val : ∫ t in (0 : ℝ)..a, (M - L * t) = M ^ 2 / (2 * L) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) a, HasDerivAt (fun u : ℝ ↦ M * u - L / 2 * u ^ 2)
          (M - L * t) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ M * u) M t := by
          simpa using (hasDerivAt_id t).const_mul M
        have h2 : HasDerivAt (fun u : ℝ ↦ L / 2 * u ^ 2) (L * t) t := by
          convert ((hasDerivAt_pow 2 t).const_mul (L / 2)) using 1; ring
        exact h1.sub h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      dsimp only [a]; field_simp [hLpos.ne']; ring
    have hrhs : ∫ t in (-a)..a, g' t = g a - g (-a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hg_deriv t)
        (hg'_cont.intervalIntegrable _ _)
    have hdiv : M ^ 2 / L ≤ 2 * L₀ := by
      have h_eq : M ^ 2 / (2 * L) + M ^ 2 / (2 * L) = M ^ 2 / L := by ring
      linarith [(abs_le.mp (hg_bdd a)).2, (abs_le.mp (hg_bdd (-a))).1]
    exact Real.le_sqrt_of_sq_le ((div_le_iff₀ hLpos).mp hdiv |>.trans_eq (by ring))

end HessianOpBound

end Optimization

/-! ### 2. Euclidean Hessian Matrix API (`Matrix.hessianOpMatrix`) -/

namespace Matrix

section HessianOpMatrix

variable {d : ℕ}

/-- Matrix representation of the Hilbert-space Hessian operator `TauCeti.hessianOperator f x` in the
canonical orthonormal basis `EuclideanSpace.basisFun (Fin d) ℝ`. -/
def hessianOpMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap

/-- Definitional unfolding of `Matrix.hessianOpMatrix`. -/
theorem hessianOpMatrix_def (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianOpMatrix f x =
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis (TauCeti.hessianOperator f x).toLinearMap :=
  rfl

/-- Applying `Matrix.toEuclideanLin` to `hessianOpMatrix f x` recovers
`(TauCeti.hessianOperator f x).toLinearMap`. -/
@[simp]
theorem toEuclideanLin_hessianOpMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    toEuclideanLin (hessianOpMatrix f x) = (TauCeti.hessianOperator f x).toLinearMap := by
  rw [hessianOpMatrix_def, toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

/-- Applying `Matrix.toEuclideanCLM` to `hessianOpMatrix f x` recovers
`TauCeti.hessianOperator f x`. -/
@[simp]
theorem toEuclideanCLM_hessianOpMatrix (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    toEuclideanCLM (𝕜 := ℝ) (hessianOpMatrix f x) = TauCeti.hessianOperator f x := by
  ext v
  simp [Matrix.toEuclideanCLM_apply]

/-- Entrywise evaluation of `Matrix.hessianOpMatrix` in the standard Euclidean basis. -/
@[simp, grind =]
theorem hessianOpMatrix_apply (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    hessianOpMatrix f x i j =
      ⟪EuclideanSpace.basisFun (Fin d) ℝ i,
        TauCeti.hessianOperator f x (EuclideanSpace.basisFun (Fin d) ℝ j)⟫ := by
  rw [hessianOpMatrix_def, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_toBasis]
  rfl

/-- Symmetry of `Matrix.hessianOpMatrix f x` when `f` is differentiable near `x` and `gradient f`
is differentiable at `x`. -/
theorem isSymm_hessianOpMatrix {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x) :
    (hessianOpMatrix f x).IsSymm := by
  have hsym := PaperLib.Optimization.isSymmetric_hessianOperator_of_differentiableAt hf hg
  ext i j
  rw [transpose_apply, hessianOpMatrix_apply, hessianOpMatrix_apply, real_inner_comm]
  exact hsym _ _

/-- Positive semidefiniteness of `Matrix.hessianOpMatrix f x` for a convex function `f` that is
differentiable near `x` with `gradient f` differentiable at `x`. -/
theorem posSemidef_hessianOpMatrix_of_convexOn {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hconv : ConvexOn ℝ univ f)
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y) (hg : DifferentiableAt ℝ (gradient f) x) :
    (hessianOpMatrix f x).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr (isSymm_hessianOpMatrix hf hg)) fun v ↦ ?_
  set u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have huv : star v ⬝ᵥ (hessianOpMatrix f x) *ᵥ v = ⟪TauCeti.hessianOperator f x u, u⟫ := by
    rw [real_inner_comm, ← toEuclideanCLM_hessianOpMatrix f x, Matrix.toEuclideanCLM_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [u, toEuclideanLin, toLpLin_apply, WithLp.ofLp_toLp, star_trivial]
  rw [huv]
  exact Optimization.inner_hessianOperator_self_nonneg_of_eventually hconv hf hg u

/-- The `L2Operator` norm of `Matrix.hessianOpMatrix f x` equals the continuous linear operator norm
of `TauCeti.hessianOperator f x`. -/
theorem l2_opNorm_hessianOpMatrix_eq (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianOpMatrix f x‖ = ‖TauCeti.hessianOperator f x‖ := by
  rw [← l2_opNorm_toEuclideanCLM, toEuclideanCLM_hessianOpMatrix]

/-- If `f` has `L`-Lipschitz Hessian on `EuclideanSpace ℝ (Fin d)`, then `hessianOpMatrix f` is
`L`-Lipschitz in the `L2Operator` norm. -/
theorem l2_opNorm_hessianOpMatrix_sub_le {L : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : PaperLib.Optimization.HasLipschitzHessian L f) (x y : EuclideanSpace ℝ (Fin d)) :
    ‖hessianOpMatrix f x - hessianOpMatrix f y‖ ≤ L * ‖x - y‖ := by
  rw [← l2_opNorm_toEuclideanCLM, map_sub, toEuclideanCLM_hessianOpMatrix,
    toEuclideanCLM_hessianOpMatrix]
  exact h.lipschitz_hessian x y

/-- **Uniform Hessian `L2Operator`-norm bound:** for any convex `L₀`-Lipschitz `f` with
`L`-Lipschitz Hessian on `EuclideanSpace ℝ (Fin d)`, `‖hessianOpMatrix f x‖ ≤ √(2 * L * L₀)`
everywhere. -/
theorem l2_opNorm_hessianOpMatrix_le_sqrt_two_mul {L L₀ : ℝ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (h : PaperLib.Optimization.HasLipschitzHessian L f) (hconv : ConvexOn ℝ univ f) (hL₀ : 0 ≤ L₀)
    (hlip : ∀ x y : EuclideanSpace ℝ (Fin d), |f x - f y| ≤ L₀ * ‖x - y‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖hessianOpMatrix f x‖ ≤ √(2 * L * L₀) := by
  rw [l2_opNorm_hessianOpMatrix_eq]
  exact Optimization.norm_hessianOperator_le_sqrt_two_mul h hconv hL₀ hlip x

/-- Negation rule for `Matrix.hessianOpMatrix`. -/
@[simp]
theorem hessianOpMatrix_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    hessianOpMatrix (-f) x = -hessianOpMatrix f x := by
  rw [hessianOpMatrix_def, PaperLib.Optimization.hessianOperator_neg,
    ContinuousLinearMap.toLinearMap_neg, map_neg, ← hessianOpMatrix_def]

/-- Additivity of `Matrix.hessianOpMatrix` when `f` and `g` are differentiable near `x` and their
gradients are differentiable at `x`. -/
theorem hessianOpMatrix_add {f g : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f y)
    (hg : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hf' : DifferentiableAt ℝ (gradient f) x)
    (hg' : DifferentiableAt ℝ (gradient g) x) :
    hessianOpMatrix (fun y ↦ f y + g y) x = hessianOpMatrix f x + hessianOpMatrix g x := by
  have hgrad_eq : gradient (fun y ↦ f y + g y) =ᶠ[𝓝 x] gradient f + gradient g := by
    filter_upwards [hf, hg] with y hfy hgy
    exact TauCeti.gradient_add hfy hgy
  have hop : TauCeti.hessianOperator (fun y ↦ f y + g y) x =
      TauCeti.hessianOperator f x + TauCeti.hessianOperator g x := by
    rw [← TauCeti.fderiv_gradient, hgrad_eq.fderiv_eq, fderiv_add hf' hg',
      TauCeti.fderiv_gradient, TauCeti.fderiv_gradient]
  rw [hessianOpMatrix_def, hop, ContinuousLinearMap.toLinearMap_add, map_add,
    ← hessianOpMatrix_def, ← hessianOpMatrix_def]

/-- Scalar multiplication rule for `Matrix.hessianOpMatrix`. -/
theorem hessianOpMatrix_const_mul (c : ℝ) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hg : DifferentiableAt ℝ (gradient f) x) :
    hessianOpMatrix (fun y ↦ c * f y) x = c • hessianOpMatrix f x := by
  rw [hessianOpMatrix_def, PaperLib.Optimization.hessianOperator_const_mul c hg,
    ContinuousLinearMap.toLinearMap_smul, map_smul, ← hessianOpMatrix_def]

/-- Additivity of `Matrix.hessianOpMatrix` over a finite sum. -/
theorem hessianOpMatrix_sum {ι : Type*} (s : Finset ι)
    (f_comp : ι → EuclideanSpace ℝ (Fin d) → ℝ) {x : EuclideanSpace ℝ (Fin d)}
    (hf : ∀ i ∈ s, Differentiable ℝ (f_comp i))
    (hg : ∀ i ∈ s, DifferentiableAt ℝ (gradient (f_comp i)) x) :
    hessianOpMatrix (fun y ↦ ∑ i ∈ s, f_comp i y) x = ∑ i ∈ s, hessianOpMatrix (f_comp i) x := by
  rw [hessianOpMatrix_def, PaperLib.Optimization.hessianOperator_sum s f_comp hf hg]
  simp only [ContinuousLinearMap.toLinearMap_sum, map_sum, ← hessianOpMatrix_def]

/-- Hessian matrix of the uniform finite-sum average `(n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y`. -/
theorem hessianOpMatrix_avg_eq {n : ℕ} (f_comp : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    {x : EuclideanSpace ℝ (Fin d)} (hf : ∀ i : Fin n, Differentiable ℝ (f_comp i))
    (hg : ∀ i : Fin n, DifferentiableAt ℝ (gradient (f_comp i)) x) :
    hessianOpMatrix (fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, f_comp i y) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, hessianOpMatrix (f_comp i) x := by
  rw [hessianOpMatrix_def, PaperLib.Optimization.hessianOperator_avg_eq f_comp hf hg,
    ContinuousLinearMap.toLinearMap_smul, map_smul,
    ContinuousLinearMap.toLinearMap_sum, map_sum]
  simp only [← hessianOpMatrix_def]

end HessianOpMatrix

/-! ### 3. Concrete `Fin 2` Hessian Bound Sharpness Witnesses -/

section HessianSharpnessWitnesses

private def tentCubic (t : ℝ) : ℝ :=
  if t ≤ -1 then -t / 2 - 1 / 6
  else if t ≤ 0 then t ^ 2 / 2 + t ^ 3 / 6
  else if t ≤ 1 then t ^ 2 / 2 - t ^ 3 / 6
  else t / 2 - 1 / 6

private def tentCubicDeriv (t : ℝ) : ℝ :=
  if t ≤ -1 then -1 / 2
  else if t ≤ 0 then t + t ^ 2 / 2
  else if t ≤ 1 then t - t ^ 2 / 2
  else 1 / 2

private def tentCubicDeriv2 (t : ℝ) : ℝ :=
  if t ≤ -1 then 0
  else if t ≤ 0 then 1 + t
  else if t ≤ 1 then 1 - t
  else 0

private lemma tentCubicDeriv2_eq_max (t : ℝ) : tentCubicDeriv2 t = max (1 - |t|) 0 := by
  dsimp only [tentCubicDeriv2]
  split_ifs with h1 h2 h3
  · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
  · rw [abs_of_nonpos h2, sub_neg_eq_add, max_eq_left (by linarith)]
  · rw [abs_of_nonneg (by linarith), max_eq_left (by linarith)]
  · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]

private lemma hasDerivWithinAt_piece_Iic {f g : ℝ → ℝ} {a f' : ℝ}
    (hmem : ∀ t ∈ Ioc (a - 1) a, f t = g t) (hfa : f a = g a)
    (hg : HasDerivAt g f' a) : HasDerivWithinAt f f' (Iic a) a := by
  have hev : f =ᶠ[𝓝[Iic a] a] g := by
    filter_upwards [Ioc_mem_nhdsLE (sub_lt_self a zero_lt_one)] with t ht; exact hmem t ht
  exact hg.hasDerivWithinAt.congr_of_eventuallyEq hev hfa

private lemma hasDerivWithinAt_piece_Ici {f g : ℝ → ℝ} {a f' : ℝ}
    (hmem : ∀ t ∈ Ico a (a + 1), f t = g t) (hfa : f a = g a)
    (hg : HasDerivAt g f' a) : HasDerivWithinAt f f' (Ici a) a := by
  have hev : f =ᶠ[𝓝[Ici a] a] g := by
    filter_upwards [Ico_mem_nhdsGE (lt_add_one a)] with t ht; exact hmem t ht
  exact hg.hasDerivWithinAt.congr_of_eventuallyEq hev hfa

private lemma abs_max_zero_sub_max_zero_le (a b : ℝ) : |max a 0 - max b 0| ≤ |a - b| := by
  rcases le_total a 0 with ha | ha <;> rcases le_total b 0 with hb | hb
  · simp [max_eq_right ha, max_eq_right hb]
  · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
      abs_of_nonpos (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha, abs_of_nonneg (by linarith)]
    linarith
  · rw [max_eq_left ha, max_eq_left hb]

private lemma hasDerivAt_tentCubic (t : ℝ) : HasDerivAt tentCubic (tentCubicDeriv t) t := by
  let p1 : ℝ → ℝ := fun u ↦ -u / 2 - 1 / 6
  let p2 : ℝ → ℝ := fun u ↦ u ^ 2 / 2 + u ^ 3 / 6
  let p3 : ℝ → ℝ := fun u ↦ u ^ 2 / 2 - u ^ 3 / 6
  let p4 : ℝ → ℝ := fun u ↦ u / 2 - 1 / 6
  have hp1 : ∀ u, HasDerivAt p1 (-1 / 2) u := fun u ↦ by
    convert ((hasDerivAt_id' u).neg.div_const 2).sub_const (1 / 6 : ℝ) using 1
  have hp2 : ∀ u, HasDerivAt p2 (u + u ^ 2 / 2) u := fun u ↦ by
    convert ((hasDerivAt_pow 2 u).div_const 2).add ((hasDerivAt_pow 3 u).div_const 6) using 1
    ring
  have hp3 : ∀ u, HasDerivAt p3 (u - u ^ 2 / 2) u := fun u ↦ by
    convert ((hasDerivAt_pow 2 u).div_const 2).sub ((hasDerivAt_pow 3 u).div_const 6) using 1
    ring
  have hp4 : ∀ u, HasDerivAt p4 (1 / 2) u := fun u ↦ by
    convert ((hasDerivAt_id' u).div_const 2).sub_const (1 / 6 : ℝ) using 1
  rcases lt_trichotomy t (-1) with hlt1 | rfl | hgt1
  · rw [show tentCubicDeriv t = -1 / 2 by simp [tentCubicDeriv, hlt1.le]]
    exact (hp1 t).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt1)
      fun u (hu : u < -1) ↦ by simp [tentCubic, hu.le, p1])
  · rw [show tentCubicDeriv (-1) = -1 / 2 by norm_num [tentCubicDeriv],
      ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (-1 : ℝ))]
    refine HasDerivWithinAt.union
      (hasDerivWithinAt_piece_Iic (g := p1)
        (fun u hu ↦ by simp [tentCubic, hu.2, p1]) (by norm_num [tentCubic, p1]) (hp1 (-1)))
      (hasDerivWithinAt_piece_Ici (g := p2)
        (fun u hu ↦ by
          rcases hu.1.eq_or_lt with rfl | hlt
          · norm_num [tentCubic, p2]
          · simp [tentCubic, not_le.mpr hlt, show u ≤ 0 by linarith [hu.2], p2])
        (by norm_num [tentCubic, p2]) (by convert hp2 (-1) using 1; norm_num))
  · rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
    · rw [show tentCubicDeriv t = t + t ^ 2 / 2 by
        simp [tentCubicDeriv, not_le.mpr hgt1, hlt0.le]]
      exact (hp2 t).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt1 hlt0)
        fun u hu ↦ by simp [tentCubic, not_le.mpr hu.1, hu.2.le, p2])
    · rw [show tentCubicDeriv 0 = 0 + 0 ^ 2 / 2 by norm_num [tentCubicDeriv],
        ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union
        (hasDerivWithinAt_piece_Iic (g := p2)
          (fun u hu ↦ by
            simp [tentCubic, not_le.mpr (show -1 < u by linarith [hu.1]), hu.2, p2])
          (by norm_num [tentCubic, p2]) (hp2 0))
        (hasDerivWithinAt_piece_Ici (g := p3)
          (fun u hu ↦ by
            rcases hu.1.eq_or_lt with rfl | hlt
            · norm_num [tentCubic, p3]
            · simp [tentCubic, not_le.mpr (show -1 < u by linarith), not_le.mpr hlt,
                show u ≤ 1 by linarith [hu.2], p3])
          (by norm_num [tentCubic, p3]) (by convert hp3 0 using 1; norm_num))
    · rcases lt_trichotomy t 1 with hlt1' | rfl | hgt1'
      · rw [show tentCubicDeriv t = t - t ^ 2 / 2 by
          simp [tentCubicDeriv, not_le.mpr (show -1 < t by linarith), not_le.mpr hgt0, hlt1'.le]]
        exact (hp3 t).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt0 hlt1')
          fun u hu ↦ by
            simp [tentCubic, not_le.mpr (show -1 < u by linarith [hu.1]),
              not_le.mpr hu.1, hu.2.le, p3])
      · rw [show tentCubicDeriv 1 = 1 - 1 ^ 2 / 2 by norm_num [tentCubicDeriv],
          ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
        refine HasDerivWithinAt.union
          (hasDerivWithinAt_piece_Iic (g := p3)
            (fun u hu ↦ by
              simp [tentCubic, not_le.mpr (show -1 < u by linarith [hu.1]),
                not_le.mpr (show 0 < u by linarith [hu.1]), hu.2, p3])
            (by norm_num [tentCubic, p3]) (hp3 1))
          (hasDerivWithinAt_piece_Ici (g := p4)
            (fun u hu ↦ by
              rcases hu.1.eq_or_lt with rfl | hlt
              · norm_num [tentCubic, p4]
              · simp [tentCubic, not_le.mpr (show -1 < u by linarith),
                  not_le.mpr (show 0 < u by linarith), not_le.mpr hlt, p4])
            (by norm_num [tentCubic, p4]) (by convert hp4 1 using 1; norm_num))
      · rw [show tentCubicDeriv t = 1 / 2 by
          simp [tentCubicDeriv, not_le.mpr (show -1 < t by linarith),
            not_le.mpr hgt0, not_le.mpr hgt1']]
        exact (hp4 t).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt1')
          fun u (hu : 1 < u) ↦ by
            simp [tentCubic, not_le.mpr (show -1 < u by linarith),
              not_le.mpr (show 0 < u by linarith), not_le.mpr hu, p4])

private lemma hasDerivAt_tentCubicDeriv (t : ℝ) :
    HasDerivAt tentCubicDeriv (tentCubicDeriv2 t) t := by
  let q1 : ℝ → ℝ := fun _ ↦ -1 / 2
  let q2 : ℝ → ℝ := fun u ↦ u + u ^ 2 / 2
  let q3 : ℝ → ℝ := fun u ↦ u - u ^ 2 / 2
  let q4 : ℝ → ℝ := fun _ ↦ 1 / 2
  have hq1 : ∀ u, HasDerivAt q1 0 u := fun u ↦ hasDerivAt_const u _
  have hq2 : ∀ u, HasDerivAt q2 (1 + u) u := fun u ↦ by
    convert (hasDerivAt_id' u).add ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
  have hq3 : ∀ u, HasDerivAt q3 (1 - u) u := fun u ↦ by
    convert (hasDerivAt_id' u).sub ((hasDerivAt_pow 2 u).div_const 2) using 1; ring
  have hq4 : ∀ u, HasDerivAt q4 0 u := fun u ↦ hasDerivAt_const u _
  rcases lt_trichotomy t (-1) with hlt1 | rfl | hgt1
  · rw [show tentCubicDeriv2 t = 0 by simp [tentCubicDeriv2, hlt1.le]]
    exact (hq1 t).congr_of_eventuallyEq (eventually_of_mem (Iio_mem_nhds hlt1)
      fun u (hu : u < -1) ↦ by simp [tentCubicDeriv, hu.le, q1])
  · rw [show tentCubicDeriv2 (-1) = 0 by norm_num [tentCubicDeriv2],
      ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (-1 : ℝ))]
    refine HasDerivWithinAt.union
      (hasDerivWithinAt_piece_Iic (g := q1)
        (fun u hu ↦ by simp [tentCubicDeriv, hu.2, q1])
        (by norm_num [tentCubicDeriv, q1]) (hq1 (-1)))
      (hasDerivWithinAt_piece_Ici (g := q2)
        (fun u hu ↦ by
          rcases hu.1.eq_or_lt with rfl | hlt
          · norm_num [tentCubicDeriv, q2]
          · simp [tentCubicDeriv, not_le.mpr hlt, show u ≤ 0 by linarith [hu.2], q2])
        (by norm_num [tentCubicDeriv, q2]) (by convert hq2 (-1) using 1; norm_num))
  · rcases lt_trichotomy t 0 with hlt0 | rfl | hgt0
    · rw [show tentCubicDeriv2 t = 1 + t by
        simp [tentCubicDeriv2, not_le.mpr hgt1, hlt0.le]]
      exact (hq2 t).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt1 hlt0)
        fun u hu ↦ by simp [tentCubicDeriv, not_le.mpr hu.1, hu.2.le, q2])
    · rw [show tentCubicDeriv2 0 = 1 + 0 by norm_num [tentCubicDeriv2],
        ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (0 : ℝ))]
      refine HasDerivWithinAt.union
        (hasDerivWithinAt_piece_Iic (g := q2)
          (fun u hu ↦ by
            simp [tentCubicDeriv, not_le.mpr (show -1 < u by linarith [hu.1]), hu.2, q2])
          (by norm_num [tentCubicDeriv, q2]) (hq2 0))
        (hasDerivWithinAt_piece_Ici (g := q3)
          (fun u hu ↦ by
            rcases hu.1.eq_or_lt with rfl | hlt
            · norm_num [tentCubicDeriv, q3]
            · simp [tentCubicDeriv, not_le.mpr (show -1 < u by linarith), not_le.mpr hlt,
                show u ≤ 1 by linarith [hu.2], q3])
          (by norm_num [tentCubicDeriv, q3]) (by convert hq3 0 using 1; norm_num))
    · rcases lt_trichotomy t 1 with hlt1' | rfl | hgt1'
      · rw [show tentCubicDeriv2 t = 1 - t by
          simp [tentCubicDeriv2, not_le.mpr (show -1 < t by linarith), not_le.mpr hgt0, hlt1'.le]]
        exact (hq3 t).congr_of_eventuallyEq (eventually_of_mem (Ioo_mem_nhds hgt0 hlt1')
          fun u hu ↦ by
            simp [tentCubicDeriv, not_le.mpr (show -1 < u by linarith [hu.1]),
              not_le.mpr hu.1, hu.2.le, q3])
      · rw [show tentCubicDeriv2 1 = 1 - 1 by norm_num [tentCubicDeriv2],
          ← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := (1 : ℝ))]
        refine HasDerivWithinAt.union
          (hasDerivWithinAt_piece_Iic (g := q3)
            (fun u hu ↦ by
              simp [tentCubicDeriv, not_le.mpr (show -1 < u by linarith [hu.1]),
                not_le.mpr (show 0 < u by linarith [hu.1]), hu.2, q3])
            (by norm_num [tentCubicDeriv, q3]) (hq3 1))
          (hasDerivWithinAt_piece_Ici (g := q4)
            (fun u hu ↦ by
              rcases hu.1.eq_or_lt with rfl | hlt
              · norm_num [tentCubicDeriv, q4]
              · simp [tentCubicDeriv, not_le.mpr (show -1 < u by linarith),
                  not_le.mpr (show 0 < u by linarith), not_le.mpr hlt, q4])
            (by norm_num [tentCubicDeriv, q4]) (by convert hq4 1 using 1; norm_num))
      · rw [show tentCubicDeriv2 t = 0 by
          simp [tentCubicDeriv2, not_le.mpr (show -1 < t by linarith),
            not_le.mpr hgt0, not_le.mpr hgt1']]
        exact (hq4 t).congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds hgt1')
          fun u (hu : 1 < u) ↦ by
            simp [tentCubicDeriv, not_le.mpr (show -1 < u by linarith),
              not_le.mpr (show 0 < u by linarith), not_le.mpr hu, q4])

private lemma convexOn_tentCubic : ConvexOn ℝ univ tentCubic := by
  have hd1 : Differentiable ℝ tentCubic := fun t ↦ (hasDerivAt_tentCubic t).differentiableAt
  have hdeq : deriv tentCubic = tentCubicDeriv :=
    funext fun t ↦ (hasDerivAt_tentCubic t).deriv
  refine convexOn_of_deriv2_nonneg convex_univ hd1.continuous.continuousOn
    hd1.differentiableOn ?_ fun t _ ↦ ?_
  · rw [hdeq]
    exact fun t _ ↦ (hasDerivAt_tentCubicDeriv t).differentiableAt.differentiableWithinAt
  · change 0 ≤ deriv (deriv tentCubic) t
    rw [hdeq, (hasDerivAt_tentCubicDeriv t).deriv, tentCubicDeriv2_eq_max]
    exact le_max_right _ _

private lemma abs_tentCubic_sub_le (x y : ℝ) : |tentCubic x - tentCubic y| ≤ (1 / 2) * |x - y| := by
  have hbound : ∀ t : ℝ, ‖deriv tentCubic t‖ ≤ (1 / 2 : ℝ) := fun t ↦ by
    rw [(hasDerivAt_tentCubic t).deriv, Real.norm_eq_abs]
    dsimp only [tentCubicDeriv]
    split_ifs with h1 h2 h3
    · norm_num
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
    · norm_num
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := tentCubic)
    (fun t _ ↦ (hasDerivAt_tentCubic t).differentiableAt) (fun t _ ↦ hbound t)
    convex_univ (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs] using h

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)`:** an explicit convex `(1 / 2)`-Lipschitz,
`1`-Hessian-Lipschitz function attains `‖hessianOpMatrix f 0‖ = 1 = √(2 * 1 * (1 / 2))`, proving
that no strictly smaller constant `B < √(2 * L * L₀)` can hold uniformly. -/
theorem hessianOpMatrix_tentCubic_sharpness_fin_two :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ,
      ConvexOn ℝ univ f ∧
      (∀ x y : EuclideanSpace ℝ (Fin 2), |f x - f y| ≤ (1 / 2) * ‖x - y‖) ∧
      PaperLib.Optimization.HasLipschitzHessian 1 f ∧
      ‖hessianOpMatrix f 0‖ = 1 ∧
      ‖hessianOpMatrix f 0‖ = √(2 * 1 * (1 / 2)) ∧
      ∀ B < (1 : ℝ), ¬ (∀ x : EuclideanSpace ℝ (Fin 2), ‖hessianOpMatrix f x‖ ≤ B) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ tentCubic (x 0)
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.basisFun (Fin 2) ℝ 0
  have he0_norm : ‖e0‖ = 1 := (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0
  have hcoord : ∀ x : EuclideanSpace ℝ (Fin 2), x 0 = ⟪e0, x⟫ := fun x ↦ by
    simp [e0, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hf_conv : ConvexOn ℝ univ f := by
    have hL : f = tentCubic ∘ (innerSL ℝ e0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ) := by
      ext x; simp [f, hcoord x]
    rw [hL]
    exact convexOn_tentCubic.comp_linearMap (innerSL ℝ e0 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ)
  have hf_lip : ∀ x y : EuclideanSpace ℝ (Fin 2), |f x - f y| ≤ (1 / 2) * ‖x - y‖ := fun x y ↦ by
    refine (abs_tentCubic_sub_le (x 0) (y 0)).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hf_grad : ∀ x : EuclideanSpace ℝ (Fin 2), gradient f x = tentCubicDeriv (x 0) • e0 := by
    intro x
    have hd_x : HasDerivAt tentCubic (tentCubicDeriv (x 0)) (innerSL ℝ e0 x) := by
      rw [innerSL_apply_apply, ← hcoord x]; exact hasDerivAt_tentCubic (x 0)
    have hfd : HasFDerivAt f (tentCubicDeriv (x 0) • innerSL ℝ e0) x := by
      simpa [f, Function.comp_def, hcoord, smul_eq_mul] using
        hd_x.comp_hasFDerivAt x (innerSL ℝ e0).hasFDerivAt
    have hgrad_at : HasGradientAt f (tentCubicDeriv (x 0) • e0) x := by
      rw [hasGradientAt_iff_hasFDerivAt]
      exact hfd.congr_fderiv (by ext v; simp)
    exact hgrad_at.gradient
  let P0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.smulRight (innerSL ℝ e0) e0
  have hP0_norm : ‖P0‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [one_mul, ContinuousLinearMap.smulRight_apply, norm_smul, he0_norm, mul_one,
      innerSL_apply_apply, Real.norm_eq_abs]
    calc |⟪e0, v⟫| ≤ ‖e0‖ * ‖v‖ := abs_real_inner_le_norm _ _
      _ = ‖v‖ := by rw [he0_norm, one_mul]
  have hf_hess_op : ∀ x : EuclideanSpace ℝ (Fin 2),
      TauCeti.hessianOperator f x = tentCubicDeriv2 (x 0) • P0 := fun x ↦ by
    have heq : gradient f = fun y ↦ tentCubicDeriv (y 0) • e0 := funext hf_grad
    have hd2_x : HasDerivAt tentCubicDeriv (tentCubicDeriv2 (x 0)) (innerSL ℝ e0 x) := by
      rw [innerSL_apply_apply, ← hcoord x]; exact hasDerivAt_tentCubicDeriv (x 0)
    have hc' : HasFDerivAt (fun y ↦ tentCubicDeriv (y 0))
        (tentCubicDeriv2 (x 0) • innerSL ℝ e0) x := by
      simpa [Function.comp_def, hcoord] using
        hd2_x.comp_hasFDerivAt x (innerSL ℝ e0).hasFDerivAt
    have hfd_g : HasFDerivAt (fun y ↦ tentCubicDeriv (y 0) • e0)
        (tentCubicDeriv2 (x 0) • P0) x :=
      (hc'.smul_const e0).congr_fderiv (by
        ext v; simp [P0, ContinuousLinearMap.smulRight_apply]; ring)
    rw [← TauCeti.fderiv_gradient, heq, hfd_g.fderiv]
  have hf_hess : PaperLib.Optimization.HasLipschitzHessian 1 f := by
    refine ⟨zero_le_one, ?_, ?_, fun x y ↦ ?_⟩
    · intro x
      have hd_x : HasDerivAt tentCubic (tentCubicDeriv (x 0)) (innerSL ℝ e0 x) := by
        rw [innerSL_apply_apply, ← hcoord x]; exact hasDerivAt_tentCubic (x 0)
      have hfd : HasFDerivAt f (tentCubicDeriv (x 0) • innerSL ℝ e0) x := by
        simpa [f, Function.comp_def, hcoord] using
          hd_x.comp_hasFDerivAt x (innerSL ℝ e0).hasFDerivAt
      exact hfd.differentiableAt
    · intro x
      have heq : gradient f = fun y ↦ tentCubicDeriv (y 0) • e0 := funext hf_grad
      rw [heq]
      have hd2_x : HasDerivAt tentCubicDeriv (tentCubicDeriv2 (x 0)) (innerSL ℝ e0 x) := by
        rw [innerSL_apply_apply, ← hcoord x]; exact hasDerivAt_tentCubicDeriv (x 0)
      have hc' : HasFDerivAt (fun y ↦ tentCubicDeriv (y 0))
          (tentCubicDeriv2 (x 0) • innerSL ℝ e0) x := by
        simpa [Function.comp_def, hcoord] using
          hd2_x.comp_hasFDerivAt x (innerSL ℝ e0).hasFDerivAt
      exact (hc'.smul_const e0).differentiableAt
    · rw [hf_hess_op x, hf_hess_op y, ← sub_smul, norm_smul, Real.norm_eq_abs, one_mul]
      have hlip2 : |tentCubicDeriv2 (x 0) - tentCubicDeriv2 (y 0)| ≤ |x 0 - y 0| := by
        rw [tentCubicDeriv2_eq_max, tentCubicDeriv2_eq_max]
        calc |max (1 - |x 0|) 0 - max (1 - |y 0|) 0|
            ≤ |(1 - |x 0|) - (1 - |y 0|)| := abs_max_zero_sub_max_zero_le _ _
          _ = |(|y 0|) - (|x 0|)| := by ring_nf
          _ ≤ |y 0 - x 0| := abs_abs_sub_abs_le _ _
          _ = |x 0 - y 0| := abs_sub_comm _ _
      calc |tentCubicDeriv2 (x 0) - tentCubicDeriv2 (y 0)| * ‖P0‖
          ≤ |x 0 - y 0| * 1 := mul_le_mul hlip2 hP0_norm (norm_nonneg _) (abs_nonneg _)
        _ = |x 0 - y 0| := mul_one _
        _ ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hmat0 : hessianOpMatrix f 0 = Matrix.diagonal ![1, 0] := by
    ext i j
    rw [hessianOpMatrix_apply, hf_hess_op 0]
    simp only [PiLp.zero_apply, show tentCubicDeriv2 0 = 1 by norm_num [tentCubicDeriv2],
      one_smul, P0, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
    fin_cases i <;> fin_cases j <;>
      simp [e0, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  have hnorm0 : ‖hessianOpMatrix f 0‖ = 1 := by
    rw [hmat0, Matrix.l2_opNorm_diagonal]
    refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by
      fin_cases i <;> norm_num) (by simpa using norm_le_pi_norm (![1, 0] : Fin 2 → ℝ) 0)
  have hsqrt : (1 : ℝ) = √(2 * 1 * (1 / 2)) := by norm_num
  exact ⟨f, hf_conv, hf_lip, hf_hess, hnorm0, hnorm0.trans hsqrt,
    fun B hB hle ↦ by linarith [hle 0]⟩

/-- **Negative sharpness witness (necessity of global `L₀`-Lipschitzness):** on
`EuclideanSpace ℝ (Fin 2)`, the convex quadratic `x ↦ ‖x‖ ^ 2 / 2` has `0`-Lipschitz Hessian, yet
`‖hessianOpMatrix f 0‖ = 1 > √(2 * 0 * L₀)` for every `L₀ ≥ 0`. -/
theorem not_l2_opNorm_hessianOpMatrix_le_of_not_lipschitz_fin_two (L₀ : ℝ) :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ ‖x‖ ^ 2 / 2
    ConvexOn ℝ univ f ∧
      PaperLib.Optimization.HasLipschitzHessian 0 f ∧
      ‖hessianOpMatrix f 0‖ = 1 ∧
      √(2 * 0 * L₀) < ‖hessianOpMatrix f 0‖ := by
  intro f
  have hf_conv : ConvexOn ℝ univ f := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    change ‖a • x + b • y‖ ^ 2 / 2 ≤ a * (‖x‖ ^ 2 / 2) + b * (‖y‖ ^ 2 / 2)
    have htri : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : (a * ‖x‖ + b * ‖y‖) ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        calc a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2
            = (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - (a * ‖x‖ + b * ‖y‖) ^ 2 := by
              rw [hab, one_mul]
          _ = a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖x‖ - ‖y‖))]
    linarith [pow_le_pow_left₀ (norm_nonneg _) htri 2]
  have hnorm0 : ‖hessianOpMatrix f 0‖ = 1 := by
    rw [l2_opNorm_hessianOpMatrix_eq, PaperLib.Optimization.hessianOperator_half_norm_sq 0,
      ContinuousLinearMap.norm_id]
  exact ⟨hf_conv, PaperLib.Optimization.hasLipschitzHessian_half_norm_sq, hnorm0, by simp [hnorm0]⟩

end HessianSharpnessWitnesses

end Matrix
