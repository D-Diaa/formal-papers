/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Bilevel.SmoothStronglyConvex

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Adjoint Lipschitz Regularity and Contraction Bounds for Bilevel Hypergradients

Coercivity, implicit differentiation of $y^*$, adjoint vector Lipschitz continuity, hyperobjective
gradient Lipschitz smoothness, lower-level gradient and Hessian contraction estimates, and positive
and sharpness witnesses for `IsSmoothStronglyConvexBilevel` under standard Lean axioms.

## Main declarations

- `Optimization.Bilevel.norm_upperGradY_le`, `lowerHessYY_coercive`, `norm_lowerHessYY_le`,
  `norm_lowerCrossHessXY_le`, `norm_ringInverse_lowerHessYY_le`, `norm_adjointArgmin_le`,
  `lowerHessYY_adjointArgmin_add_upperGradY_eq_zero`, `strongConvex_le_lipschitzGrad`.
- `Optimization.Bilevel.lipschitzWith_lowerArgmin`, `hasFDerivAt_lowerArgmin`,
  `hasGradientAt_hyperobjective`, `lipschitzWith_adjointArgmin`,
  `lipschitzWith_implicitHypergradient`, `hasLipschitzGrad_hyperobjective`,
  `exists_pos_lipschitz_bilevel_constants`.
- `Optimization.Bilevel.norm_sub_smul_lowerGradY_le`,
  `norm_sub_smul_lowerGradY_le_of_nontrivial`, `opNorm_one_sub_smul_le_of_coercive_selfAdjoint`,
  `opNorm_one_sub_smul_le_of_coercive_selfAdjoint_of_nontrivial`,
  `opNorm_one_sub_smul_lowerHessYY_le`, `opNorm_one_sub_smul_lowerHessYY_le_of_nontrivial`.
- `Optimization.Bilevel.exists_nontrivial_smoothStronglyConvexBilevel_avg`,
  `not_existsUnique_lowerMinimizer_of_flat`.
-/

public section

namespace Optimization.Bilevel

section CoercivityAndLipschitz

variable {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {f g : Ex → Ey → ℝ} {fx gx : Ex → Ey → Ex} {fy gy : Ex → Ey → Ey}
  {gxy : Ex → Ey → Ey →L[ℝ] Ex} {gyy : Ex → Ey → Ey →L[ℝ] Ey}
  {C_f L_f L_g L_gxy L_gyy μ_g : ℝ}

private theorem hasFDerivAt_upperObj_snd
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    HasFDerivAt (f x) (innerSL ℝ (fy x y)) y := by
  have hcomp := (hb.hasFDerivAt_f x y).comp y (hasFDerivAt_prodMk_right x y)
  simpa [Function.comp_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.fst_comp_inr, ContinuousLinearMap.snd_comp_inr] using hcomp

private theorem hasFDerivAt_lowerObj_snd
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    HasFDerivAt (g x) (innerSL ℝ (gy x y)) y := by
  have hcomp := (hb.hasFDerivAt_g x y).comp y (hasFDerivAt_prodMk_right x y)
  simpa [Function.comp_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.fst_comp_inr, ContinuousLinearMap.snd_comp_inr] using hcomp

private theorem hasFDerivAt_lowerGradY_fst
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    HasFDerivAt (fun x' ↦ gy x' y) (gxy x y).adjoint x := by
  have hcomp := HasFDerivAt.comp x (hb.hasFDerivAt_gy x y)
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
  simpa [Function.comp_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.fst_comp_inl, ContinuousLinearMap.snd_comp_inl] using hcomp

private theorem hasFDerivAt_lowerGradY_snd
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    HasFDerivAt (gy x) (gyy x y) y := by
  have hcomp := (hb.hasFDerivAt_gy x y).comp y (hasFDerivAt_prodMk_right x y)
  simpa [Function.comp_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.fst_comp_inr, ContinuousLinearMap.snd_comp_inr] using hcomp

private theorem opNorm_le_of_hasFDerivAt_of_lipschitz
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {h : E₁ → E₂} {A : E₁ →L[ℝ] E₂} {z : E₁} {C : ℝ}
    (hC : 0 ≤ C) (hd : HasFDerivAt h A z)
    (hlip : ∀ u₁ u₂, ‖h u₁ - h u₂‖ ≤ C * ‖u₁ - u₂‖) :
    ‖A‖ ≤ C := by
  refine ContinuousLinearMap.opNorm_le_bound A hC fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hev : ∀ᶠ u in nhds z, ‖h u - h z - A (u - z)‖ ≤ (ε / ‖v‖) * ‖u - z‖ :=
      hd.isLittleO.bound (div_pos hε hvpos)
    have hcont : Continuous fun t : ℝ ↦ z + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ ↦ z + t • v) (nhds (0 : ℝ)) (nhds z) := by
      simpa using hcont.tendsto 0
    rcases Metric.eventually_nhds_iff.mp (htend.eventually hev) with ⟨δ, hδ, hδ_bound⟩
    have ht : 0 < δ / 2 := half_pos hδ
    have hdist : dist (δ / 2) 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hδ] using half_lt_self hδ
    have hrem := hδ_bound hdist
    have hlip_t := hlip (z + (δ / 2) • v) z
    simp only [add_sub_cancel_left] at hrem hlip_t
    have hnormA : (δ / 2) * ‖A v‖ = ‖A ((δ / 2) • v)‖ := by
      rw [A.map_smul, norm_smul, Real.norm_of_nonneg ht.le]
    have htri : ‖A ((δ / 2) • v)‖ ≤
        ‖h (z + (δ / 2) • v) - h z‖ + ‖h (z + (δ / 2) • v) - h z - A ((δ / 2) • v)‖ := by
      calc
        ‖A ((δ / 2) • v)‖
          = ‖(h (z + (δ / 2) • v) - h z) - (h (z + (δ / 2) • v) - h z - A ((δ / 2) • v))‖ := by
            abel_nf
        _ ≤ ‖h (z + (δ / 2) • v) - h z‖ + ‖h (z + (δ / 2) • v) - h z - A ((δ / 2) • v)‖ :=
            norm_sub_le _ _
    have hnorm_tv : ‖(δ / 2) • v‖ = (δ / 2) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hbound_t : (δ / 2) * ‖A v‖ ≤ (δ / 2) * (C * ‖v‖ + ε) := by
      calc
        (δ / 2) * ‖A v‖ = ‖A ((δ / 2) • v)‖ := hnormA
        _ ≤ C * ‖(δ / 2) • v‖ + (ε / ‖v‖) * ‖(δ / 2) • v‖ :=
            htri.trans (add_le_add hlip_t hrem)
        _ = (δ / 2) * (C * ‖v‖ + ε) := by
            rw [hnorm_tv]
            field_simp [hvpos.ne']
    exact (mul_le_mul_iff_right₀ ht).mp (by linarith)

/-- Uniform bound on the `y`-gradient of the upper-level objective `f`. -/
theorem norm_upperGradY_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    ‖fy x y‖ ≤ C_f := by
  have hop : ‖innerSL ℝ (fy x y)‖ ≤ C_f := by
    refine opNorm_le_of_hasFDerivAt_of_lipschitz hb.cf_nonneg (hasFDerivAt_upperObj_snd hb x y)
      fun y₁ y₂ ↦ ?_
    simpa [Real.norm_eq_abs] using hb.lip_f_snd x y₁ y₂
  rcases eq_or_ne (fy x y) 0 with h0 | hne
  · rw [h0, norm_zero]
    exact hb.cf_nonneg
  · have hpos : 0 < ‖fy x y‖ := norm_pos_iff.mpr hne
    have hsq : ‖fy x y‖ ^ 2 ≤ C_f * ‖fy x y‖ := by
      calc
        ‖fy x y‖ ^ 2 = ‖inner ℝ (fy x y) (fy x y)‖ := by
          rw [real_inner_self_eq_norm_sq, Real.norm_of_nonneg (sq_nonneg _)]
        _ = ‖innerSL ℝ (fy x y) (fy x y)‖ := rfl
        _ ≤ ‖innerSL ℝ (fy x y)‖ * ‖fy x y‖ := (innerSL ℝ (fy x y)).le_opNorm _
        _ ≤ C_f * ‖fy x y‖ := mul_le_mul_of_nonneg_right hop hpos.le
    nlinarith

/-- Uniform coercivity of the lower-level `yy`-Hessian `gyy x y` with modulus `μ_g`. -/
theorem lowerHessYY_coercive
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) (v : Ey) :
    μ_g * ‖v‖ ^ 2 ≤ inner ℝ (gyy x y v) v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ u in nhds y,
        ‖gy x u - gy x y - gyy x y (u - y)‖ ≤ (ε / ‖v‖ ^ 2) * ‖u - y‖ :=
      (hasFDerivAt_lowerGradY_snd hb x y).isLittleO.bound (div_pos hε (sq_pos_of_pos hvpos))
    have hcont : Continuous fun t : ℝ ↦ y + t • v :=
      continuous_const.add (continuous_id.smul continuous_const)
    have htend : Filter.Tendsto (fun t : ℝ ↦ y + t • v) (nhds (0 : ℝ)) (nhds y) := by
      simpa using hcont.tendsto 0
    rcases Metric.eventually_nhds_iff.mp (htend.eventually hev) with ⟨δ, hδ, hδ_bound⟩
    have ht : 0 < δ / 2 := half_pos hδ
    have hdist : dist (δ / 2) 0 < δ := by
      simpa [Real.dist_eq, abs_of_pos hδ] using half_lt_self hδ
    have hrem := hδ_bound hdist
    have hsc := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
      (hb.strongConvex_g x) (hasFDerivAt_lowerObj_snd hb x) (y + (δ / 2) • v) y
    simp only [add_sub_cancel_left] at hrem hsc
    have hnorm_tv : ‖(δ / 2) • v‖ = (δ / 2) * ‖v‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hrhs_eq : inner ℝ (gy x (y + (δ / 2) • v) - gy x y) ((δ / 2) • v) =
        (δ / 2) * inner ℝ (gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)) v +
          (δ / 2) ^ 2 * inner ℝ (gyy x y v) v := by
      have hdecomp : gy x (y + (δ / 2) • v) - gy x y =
          (gy x (y + (δ / 2) • v) - gy x y - (δ / 2) • gyy x y v) + (δ / 2) • gyy x y v := by
        abel
      calc
        inner ℝ (gy x (y + (δ / 2) • v) - gy x y) ((δ / 2) • v)
          = (δ / 2) * inner ℝ (gy x (y + (δ / 2) • v) - gy x y) v := by
            rw [inner_smul_right]
        _ = (δ / 2) * inner ℝ
              ((gy x (y + (δ / 2) • v) - gy x y - (δ / 2) • gyy x y v) + (δ / 2) • gyy x y v)
              v := by conv_lhs => rw [hdecomp]
        _ = (δ / 2) * inner ℝ (gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)) v +
              (δ / 2) ^ 2 * inner ℝ (gyy x y v) v := by
            rw [inner_add_left, inner_smul_left, conj_trivial, (gyy x y).map_smul]
            ring
    have hrem' : (δ / 2) * ‖gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)‖ * ‖v‖ ≤
        (δ / 2) ^ 2 * ε := by
      calc
        (δ / 2) * ‖gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)‖ * ‖v‖
          ≤ (δ / 2) * ((ε / ‖v‖ ^ 2) * ‖(δ / 2) • v‖) * ‖v‖ := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrem ht.le)
              (norm_nonneg v)
        _ = (δ / 2) ^ 2 * ε := by
            rw [hnorm_tv]
            field_simp [hvpos.ne']
    have hcs : inner ℝ (gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)) v ≤
        ‖gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)‖ * ‖v‖ :=
      real_inner_le_norm _ _
    have hle2 : (δ / 2) ^ 2 * (μ_g * ‖v‖ ^ 2) ≤
        (δ / 2) ^ 2 * (inner ℝ (gyy x y v) v + ε) := by
      have hlhs : μ_g * ‖(δ / 2) • v‖ ^ 2 = (δ / 2) ^ 2 * (μ_g * ‖v‖ ^ 2) := by
        rw [hnorm_tv]; ring
      have h1 : (δ / 2) * inner ℝ (gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)) v ≤
          (δ / 2) ^ 2 * ε := by
        calc
          (δ / 2) * inner ℝ (gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)) v
            ≤ (δ / 2) * (‖gy x (y + (δ / 2) • v) - gy x y - gyy x y ((δ / 2) • v)‖ * ‖v‖) :=
              mul_le_mul_of_nonneg_left hcs ht.le
          _ ≤ (δ / 2) ^ 2 * ε := by linarith
      linarith
    exact (mul_le_mul_iff_right₀ (sq_pos_of_pos ht)).mp hle2

/-- Operator-norm bound on the lower-level `yy`-Hessian `gyy x y`. -/
theorem norm_lowerHessYY_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    ‖gyy x y‖ ≤ L_g :=
  opNorm_le_of_hasFDerivAt_of_lipschitz hb.lg_pos.le (hasFDerivAt_lowerGradY_snd hb x y)
    fun y₁ y₂ ↦ hb.lip_grad_g.prod_snd.lipschitz_snd x y₁ y₂

/-- Operator-norm bound on the cross-Hessian `gxy x y`. -/
theorem norm_lowerCrossHessXY_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    ‖gxy x y‖ ≤ L_g := by
  have hadj : ‖(gxy x y).adjoint‖ ≤ L_g :=
    opNorm_le_of_hasFDerivAt_of_lipschitz hb.lg_pos.le (hasFDerivAt_lowerGradY_fst hb x y)
      fun x₁ x₂ ↦ hb.lip_grad_g.prod_snd.lipschitz_fst x₁ x₂ y
  simpa [LinearIsometryEquiv.norm_map] using hadj

/-- Operator-norm bound on the inverse `yy`-Hessian `Ring.inverse (gyy x y)`. -/
theorem norm_ringInverse_lowerHessYY_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) :
    ‖Ring.inverse (gyy x y)‖ ≤ μ_g⁻¹ :=
  TauCeti.norm_ringInverse_le_of_coercive (gyy x y) hb.mug_pos (lowerHessYY_coercive hb x y)

/-- Uniform norm bound on the adjoint vector `adjointArgmin fy g gyy x`. -/
theorem norm_adjointArgmin_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    ‖adjointArgmin fy g gyy x‖ ≤ C_f / μ_g := by
  rw [adjointArgmin_apply, norm_neg]
  calc
    ‖Ring.inverse (gyy x (lowerArgmin g x)) (fy x (lowerArgmin g x))‖
      ≤ ‖Ring.inverse (gyy x (lowerArgmin g x))‖ * ‖fy x (lowerArgmin g x)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ μ_g⁻¹ * C_f :=
        mul_le_mul (norm_ringInverse_lowerHessYY_le hb x (lowerArgmin g x))
          (norm_upperGradY_le hb x (lowerArgmin g x)) (norm_nonneg _)
          (inv_nonneg.mpr hb.mug_pos.le)
    _ = C_f / μ_g := by rw [div_eq_inv_mul, mul_comm]

/-- Linear adjoint system satisfied by `adjointArgmin fy g gyy x`. -/
theorem lowerHessYY_adjointArgmin_add_upperGradY_eq_zero
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    gyy x (lowerArgmin g x) (adjointArgmin fy g gyy x) + fy x (lowerArgmin g x) = 0 := by
  have hunit : IsUnit (gyy x (lowerArgmin g x)) :=
    ContinuousLinearMap.isUnit_of_coercive (gyy x (lowerArgmin g x)) hb.mug_pos fun v ↦ by
      simpa using lowerHessYY_coercive hb x (lowerArgmin g x) v
  have hinv : gyy x (lowerArgmin g x) * Ring.inverse (gyy x (lowerArgmin g x)) = 1 :=
    Ring.mul_inverse_cancel _ hunit
  rw [adjointArgmin_apply, map_neg]
  have hmul : gyy x (lowerArgmin g x)
      (Ring.inverse (gyy x (lowerArgmin g x)) (fy x (lowerArgmin g x))) =
        fy x (lowerArgmin g x) := by
    rw [← mul_apply_eq_comp, hinv, one_apply_eq_self]
  rw [hmul, neg_add_cancel]

/-- Strong convexity modulus `μ_g` is at most the gradient Lipschitz constant `L_g` when `Ey`
is nontrivial. -/
theorem strongConvex_le_lipschitzGrad [Nontrivial Ey]
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g) :
    μ_g ≤ L_g :=
  StrongConvexOn.le_of_hasLipschitzGrad (hb.strongConvex_g 0) (hasLipschitzGrad_lowerObj hb 0)

/-- Global Lipschitz continuity of `lowerArgmin g` with constant `L_g / μ_g`. -/
theorem lipschitzWith_lowerArgmin
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g) :
    LipschitzWith (L_g / μ_g).toNNReal (lowerArgmin g) := by
  refine TauCeti.lipschitzWith_argMin_of_strongConvexOn (gy := gy) hb.mug_pos hb.lg_pos.le
    hb.strongConvex_g (fun x y ↦ ?_) ?_ (lowerArgmin_isMinOn hb)
  · rw [hasGradientAt_iff_hasFDerivAt]
    convert hasFDerivAt_lowerObj_snd hb x y using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  · exact fun x₁ x₂ y ↦ hb.lip_grad_g.prod_snd.lipschitz_fst x₁ x₂ y

/-- Implicit Fréchet differentiability of `lowerArgmin g`. -/
theorem hasFDerivAt_lowerArgmin
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    HasFDerivAt (lowerArgmin g)
      (-(Ring.inverse (gyy x (lowerArgmin g x))).comp (gxy x (lowerArgmin g x)).adjoint) x := by
  have hlip : ∃ C ≥ 0, ∀ᶠ x' in nhds x,
      ‖lowerArgmin g x' - lowerArgmin g x‖ ≤ C * ‖x' - x‖ := by
    refine ⟨L_g / μ_g, div_nonneg hb.lg_pos.le hb.mug_pos.le,
      Filter.Eventually.of_forall fun x' ↦ ?_⟩
    have hdist := (lipschitzWith_lowerArgmin hb).dist_le_mul x' x
    simpa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hb.lg_pos.le hb.mug_pos.le)] using hdist
  have himpl := TauCeti.hasFDerivAt_implicit_of_coercive
    (gy := Function.uncurry gy) (yStar := lowerArgmin g) (x₀ := x)
    (K := (gxy x (lowerArgmin g x)).adjoint) (H := gyy x (lowerArgmin g x))
    hb.mug_pos (lowerHessYY_coercive hb x (lowerArgmin g x))
    (Filter.Eventually.of_forall (lowerGradY_lowerArgmin_eq_zero hb))
    hlip (hb.hasFDerivAt_gy x (lowerArgmin g x))
  simpa [ContinuousLinearMap.neg_comp] using himpl

/-- Implicit gradient formula for `hyperobjective f g`. -/
theorem hasGradientAt_hyperobjective
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) :
    HasGradientAt (hyperobjective f g) (implicitHypergradient fx fy g gxy gyy x) x := by
  have hlip : ∃ C ≥ 0, ∀ᶠ x' in nhds x,
      ‖lowerArgmin g x' - lowerArgmin g x‖ ≤ C * ‖x' - x‖ := by
    refine ⟨L_g / μ_g, div_nonneg hb.lg_pos.le hb.mug_pos.le,
      Filter.Eventually.of_forall fun x' ↦ ?_⟩
    have hdist := (lipschitzWith_lowerArgmin hb).dist_le_mul x' x
    simpa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hb.lg_pos.le hb.mug_pos.le)] using hdist
  have hgrad := TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint
    (gy := Function.uncurry gy) (yStar := lowerArgmin g) (f := Function.uncurry f)
    (x₀ := x) (gx_f := fx x (lowerArgmin g x)) (gy_f := fy x (lowerArgmin g x))
    (K := (gxy x (lowerArgmin g x)).adjoint) (H := gyy x (lowerArgmin g x))
    hb.mug_pos (lowerHessYY_coercive hb x (lowerArgmin g x))
    (hb.adjoint_gyy x (lowerArgmin g x))
    (Filter.Eventually.of_forall (lowerGradY_lowerArgmin_eq_zero hb))
    hlip (hb.hasFDerivAt_gy x (lowerArgmin g x)) (hb.hasFDerivAt_f x (lowerArgmin g x))
  have hgrad' :
      fx x (lowerArgmin g x) -
        ((gxy x (lowerArgmin g x)).adjoint).adjoint
          (Ring.inverse (gyy x (lowerArgmin g x)) (fy x (lowerArgmin g x))) =
        implicitHypergradient fx fy g gxy gyy x := by
    rw [ContinuousLinearMap.adjoint_adjoint, sub_eq_add_neg, ← map_neg, ← adjointArgmin_apply,
      ← implicitHypergradient_apply]
  rw [hgrad'] at hgrad
  simpa [hyperobjective_def, Function.uncurry] using hgrad

private theorem prod_sqrt_lowerArgmin_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x₁ x₂ : Ex) :
    Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖lowerArgmin g x₁ - lowerArgmin g x₂‖ ^ 2) ≤
      Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
  have hy : ‖lowerArgmin g x₁ - lowerArgmin g x₂‖ ≤ (L_g / μ_g) * ‖x₁ - x₂‖ := by
    have hdist := (lipschitzWith_lowerArgmin hb).dist_le_mul x₁ x₂
    simpa [dist_eq_norm, Real.coe_toNNReal _ (div_nonneg hb.lg_pos.le hb.mug_pos.le)] using hdist
  have hysq : ‖lowerArgmin g x₁ - lowerArgmin g x₂‖ ^ 2 ≤ ((L_g / μ_g) * ‖x₁ - x₂‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (lowerArgmin g x₁ - lowerArgmin g x₂)]) hy
  have hsum : ‖x₁ - x₂‖ ^ 2 + ‖lowerArgmin g x₁ - lowerArgmin g x₂‖ ^ 2 ≤
      (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ ^ 2 := by
    nlinarith
  calc
    Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖lowerArgmin g x₁ - lowerArgmin g x₂‖ ^ 2)
      ≤ Real.sqrt ((1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ ^ 2) := Real.sqrt_le_sqrt hsum
    _ = Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _)]

/-- Global Lipschitz continuity of `adjointArgmin fy g gyy`. -/
theorem lipschitzWith_adjointArgmin
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g) :
    LipschitzWith
      ((L_f / μ_g + C_f * L_gyy / μ_g ^ 2) * Real.sqrt (1 + (L_g / μ_g) ^ 2)).toNNReal
      (adjointArgmin fy g gyy) := by
  have hLz_nonneg :
      0 ≤ (L_f / μ_g + C_f * L_gyy / μ_g ^ 2) * Real.sqrt (1 + (L_g / μ_g) ^ 2) := by
    have := hb.cf_nonneg; have := hb.lf_nonneg
    have := hb.lgyy_nonneg; have := hb.mug_pos
    positivity
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ hLz_nonneg, dist_eq_norm, dist_eq_norm]
  set y₁ := lowerArgmin g x₁
  set y₂ := lowerArgmin g x₂
  set z₁ := adjointArgmin fy g gyy x₁
  set z₂ := adjointArgmin fy g gyy x₂
  set H₁ := gyy x₁ y₁
  set H₂ := gyy x₂ y₂
  have hlin : H₁ (z₁ - z₂) = (fy x₂ y₂ - fy x₁ y₁) + (H₂ - H₁) z₂ := by
    rw [map_sub, sub_apply]
    have h1 : H₁ z₁ = -fy x₁ y₁ :=
      eq_neg_of_add_eq_zero_left (lowerHessYY_adjointArgmin_add_upperGradY_eq_zero hb x₁)
    have h2 : H₂ z₂ = -fy x₂ y₂ :=
      eq_neg_of_add_eq_zero_left (lowerHessYY_adjointArgmin_add_upperGradY_eq_zero hb x₂)
    rw [h1, h2]
    abel
  have hunit : IsUnit H₁ :=
    ContinuousLinearMap.isUnit_of_coercive H₁ hb.mug_pos fun v ↦ by
      simpa using lowerHessYY_coercive hb x₁ y₁ v
  have hinv_mul : Ring.inverse H₁ * H₁ = 1 := Ring.inverse_mul_cancel H₁ hunit
  have hdiff : z₁ - z₂ = Ring.inverse H₁ ((fy x₂ y₂ - fy x₁ y₁) + (H₂ - H₁) z₂) := by
    have h := congrArg (fun v ↦ Ring.inverse H₁ v) hlin
    rwa [← mul_apply_eq_comp, hinv_mul, one_apply_eq_self] at h
  have hprod := prod_sqrt_lowerArgmin_le hb x₁ x₂
  have hfy_diff : ‖fy x₂ y₂ - fy x₁ y₁‖ ≤ L_f * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
    rw [norm_sub_rev]
    calc
      ‖fy x₁ y₁ - fy x₂ y₂‖
        ≤ L_f * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
          hb.lip_grad_f.prod_snd.norm_le x₁ x₂ y₁ y₂
      _ ≤ L_f * (Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left hprod hb.lf_nonneg
      _ = L_f * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by ring
  have hH_diff : ‖H₂ - H₁‖ ≤ L_gyy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
    rw [norm_sub_rev]
    calc
      ‖H₁ - H₂‖
        ≤ L_gyy * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := hb.lip_gyy.norm_le x₁ x₂ y₁ y₂
      _ ≤ L_gyy * (Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left hprod hb.lgyy_nonneg
      _ = L_gyy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by ring
  have hsum_le :
      ‖(fy x₂ y₂ - fy x₁ y₁) + (H₂ - H₁) z₂‖ ≤
        L_f * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ +
          (L_gyy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) * (C_f / μ_g) := by
    have hnormz : ‖(H₂ - H₁) z₂‖ ≤
        (L_gyy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) * (C_f / μ_g) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hH_diff (norm_adjointArgmin_le hb x₂) (norm_nonneg _) (by
          have := hb.lgyy_nonneg; positivity))
    exact (norm_add_le _ _).trans (add_le_add hfy_diff hnormz)
  rw [hdiff]
  calc
    ‖Ring.inverse H₁ ((fy x₂ y₂ - fy x₁ y₁) + (H₂ - H₁) z₂)‖
      ≤ ‖Ring.inverse H₁‖ * ‖(fy x₂ y₂ - fy x₁ y₁) + (H₂ - H₁) z₂‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ μ_g⁻¹ * (L_f * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ +
          (L_gyy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) * (C_f / μ_g)) :=
        mul_le_mul (norm_ringInverse_lowerHessYY_le hb x₁ y₁) hsum_le (norm_nonneg _)
          (inv_nonneg.mpr hb.mug_pos.le)
    _ = (L_f / μ_g + C_f * L_gyy / μ_g ^ 2) * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
        have hμ : μ_g ≠ 0 := hb.mug_pos.ne'
        field_simp [hμ]

/-- Global Lipschitz continuity of `implicitHypergradient fx fy g gxy gyy`. -/
theorem lipschitzWith_implicitHypergradient
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g) :
    LipschitzWith
      ((L_f + C_f * L_gxy / μ_g + L_g * (L_f / μ_g + C_f * L_gyy / μ_g ^ 2)) *
        Real.sqrt (1 + (L_g / μ_g) ^ 2)).toNNReal
      (implicitHypergradient fx fy g gxy gyy) := by
  have hLΦ_nonneg :
      0 ≤ (L_f + C_f * L_gxy / μ_g + L_g * (L_f / μ_g + C_f * L_gyy / μ_g ^ 2)) *
        Real.sqrt (1 + (L_g / μ_g) ^ 2) := by
    have := hb.cf_nonneg; have := hb.lf_nonneg; have := hb.lg_pos
    have := hb.lgxy_nonneg; have := hb.lgyy_nonneg; have := hb.mug_pos
    positivity
  have hLz_nonneg :
      0 ≤ (L_f / μ_g + C_f * L_gyy / μ_g ^ 2) * Real.sqrt (1 + (L_g / μ_g) ^ 2) := by
    have := hb.cf_nonneg; have := hb.lf_nonneg
    have := hb.lgyy_nonneg; have := hb.mug_pos
    positivity
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ hLΦ_nonneg, dist_eq_norm, dist_eq_norm]
  set y₁ := lowerArgmin g x₁
  set y₂ := lowerArgmin g x₂
  set z₁ := adjointArgmin fy g gyy x₁
  set z₂ := adjointArgmin fy g gyy x₂
  have hdecomp :
      implicitHypergradient fx fy g gxy gyy x₁ - implicitHypergradient fx fy g gxy gyy x₂ =
        (fx x₁ y₁ - fx x₂ y₂) + ((gxy x₁ y₁ - gxy x₂ y₂) z₂ + gxy x₁ y₁ (z₁ - z₂)) := by
    simp only [implicitHypergradient_apply, sub_apply, map_sub]
    abel
  have hprod := prod_sqrt_lowerArgmin_le hb x₁ x₂
  have hfx_diff : ‖fx x₁ y₁ - fx x₂ y₂‖ ≤ L_f * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
    calc
      ‖fx x₁ y₁ - fx x₂ y₂‖
        ≤ L_f * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
          hb.lip_grad_f.prod_fst.norm_le x₁ x₂ y₁ y₂
      _ ≤ L_f * (Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left hprod hb.lf_nonneg
      _ = L_f * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by ring
  have hgxy_diff :
      ‖gxy x₁ y₁ - gxy x₂ y₂‖ ≤ L_gxy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
    calc
      ‖gxy x₁ y₁ - gxy x₂ y₂‖
        ≤ L_gxy * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := hb.lip_gxy.norm_le x₁ x₂ y₁ y₂
      _ ≤ L_gxy * (Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left hprod hb.lgxy_nonneg
      _ = L_gxy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by ring
  have hz_diff :
      ‖z₁ - z₂‖ ≤
        (L_f / μ_g + C_f * L_gyy / μ_g ^ 2) * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
    have hdist := (lipschitzWith_adjointArgmin hb).dist_le_mul x₁ x₂
    simpa [z₁, z₂, dist_eq_norm, Real.coe_toNNReal _ hLz_nonneg] using hdist
  have ht2 : ‖(gxy x₁ y₁ - gxy x₂ y₂) z₂‖ ≤
      (L_gxy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) * (C_f / μ_g) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hgxy_diff (norm_adjointArgmin_le hb x₂) (norm_nonneg _) (by
        have := hb.lgxy_nonneg; positivity))
  have ht3 : ‖gxy x₁ y₁ (z₁ - z₂)‖ ≤
      L_g * ((L_f / μ_g + C_f * L_gyy / μ_g ^ 2) * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (norm_lowerCrossHessXY_le hb x₁ y₁) hz_diff (norm_nonneg _) hb.lg_pos.le)
  rw [hdecomp]
  calc
    ‖(fx x₁ y₁ - fx x₂ y₂) + ((gxy x₁ y₁ - gxy x₂ y₂) z₂ + gxy x₁ y₁ (z₁ - z₂))‖
      ≤ ‖fx x₁ y₁ - fx x₂ y₂‖ + (‖(gxy x₁ y₁ - gxy x₂ y₂) z₂‖ + ‖gxy x₁ y₁ (z₁ - z₂)‖) :=
        (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
    _ ≤ L_f * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ +
          ((L_gxy * Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖) * (C_f / μ_g) +
            L_g * ((L_f / μ_g + C_f * L_gyy / μ_g ^ 2) *
              Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖)) :=
        add_le_add hfx_diff (add_le_add ht2 ht3)
    _ = (L_f + C_f * L_gxy / μ_g + L_g * (L_f / μ_g + C_f * L_gyy / μ_g ^ 2)) *
          Real.sqrt (1 + (L_g / μ_g) ^ 2) * ‖x₁ - x₂‖ := by
        ring

/-- Smoothness (`HasLipschitzGrad`) of `hyperobjective f g` with explicit Lipschitz constant. -/
theorem hasLipschitzGrad_hyperobjective
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g) :
    TauCeti.HasLipschitzGrad
      ((L_f + C_f * L_gxy / μ_g + L_g * (L_f / μ_g + C_f * L_gyy / μ_g ^ 2)) *
        Real.sqrt (1 + (L_g / μ_g) ^ 2))
      (hyperobjective f g) (implicitHypergradient fx fy g gxy gyy) := by
  have hLΦ_nonneg :
      0 ≤ (L_f + C_f * L_gxy / μ_g + L_g * (L_f / μ_g + C_f * L_gyy / μ_g ^ 2)) *
        Real.sqrt (1 + (L_g / μ_g) ^ 2) := by
    have := hb.cf_nonneg
    have := hb.lf_nonneg
    have := hb.lg_pos
    have := hb.lgxy_nonneg
    have := hb.lgyy_nonneg
    have := hb.mug_pos
    positivity
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hLΦ_nonneg, fun x ↦ ?_, fun x₁ x₂ ↦ ?_⟩
  · have hgrad := (hasGradientAt_hyperobjective hb x).hasFDerivAt
    convert hgrad using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply]
  · have hdist := (lipschitzWith_implicitHypergradient hb).dist_le_mul x₁ x₂
    simpa [dist_eq_norm, Real.coe_toNNReal _ hLΦ_nonneg] using hdist

/-- Existence of strictly positive Lipschitz constants for `hyperobjective`, `lowerArgmin`, and
`adjointArgmin`. -/
theorem exists_pos_lipschitz_bilevel_constants
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g) :
    ∃ L_Φ > (0 : ℝ), ∃ L_y > (0 : ℝ), ∃ L_z > (0 : ℝ),
      TauCeti.HasLipschitzGrad L_Φ (hyperobjective f g) (implicitHypergradient fx fy g gxy gyy) ∧
      LipschitzWith L_y.toNNReal (lowerArgmin g) ∧
      LipschitzWith L_z.toNNReal (adjointArgmin fy g gyy) := by
  set L_Φ₀ := (L_f + C_f * L_gxy / μ_g + L_g * (L_f / μ_g + C_f * L_gyy / μ_g ^ 2)) *
    Real.sqrt (1 + (L_g / μ_g) ^ 2)
  set L_z₀ := (L_f / μ_g + C_f * L_gyy / μ_g ^ 2) * Real.sqrt (1 + (L_g / μ_g) ^ 2)
  have hΦ_nonneg : 0 ≤ L_Φ₀ := (hasLipschitzGrad_hyperobjective hb).nonneg
  have hz_nonneg : 0 ≤ L_z₀ := by
    have := hb.cf_nonneg
    have := hb.lf_nonneg
    have := hb.lgyy_nonneg
    have := hb.mug_pos
    positivity
  refine ⟨L_Φ₀ + 1, by linarith, L_g / μ_g, div_pos hb.lg_pos hb.mug_pos, L_z₀ + 1, by linarith,
    (hasLipschitzGrad_hyperobjective hb).mono (by linarith), lipschitzWith_lowerArgmin hb, ?_⟩
  refine (lipschitzWith_adjointArgmin hb).weaken ?_
  exact Real.toNNReal_mono (by linarith)

end CoercivityAndLipschitz

section GradientAndHessianContraction

variable {Ex Ey : Type*}
  [NormedAddCommGroup Ex] [InnerProductSpace ℝ Ex] [CompleteSpace Ex]
  [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [CompleteSpace Ey]
  {f g : Ex → Ey → ℝ} {fx gx : Ex → Ey → Ex} {fy gy : Ex → Ey → Ey}
  {gxy : Ex → Ey → Ey →L[ℝ] Ex} {gyy : Ex → Ey → Ey →L[ℝ] Ey}
  {C_f L_f L_g L_gxy L_gyy μ_g : ℝ}

/-- One-step contraction of lower-level gradient descent toward `lowerArgmin g x`. -/
theorem norm_sub_smul_lowerGradY_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 2 / (μ_g + L_g)) (hμβ : μ_g * β ≤ 1) :
    ‖(y - β • gy x y) - lowerArgmin g x‖ ≤ (1 - β * μ_g) * ‖y - lowerArgmin g x‖ := by
  have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
    hb.mug_pos hb.lg_pos (hb.strongConvex_g x) (hasLipschitzGrad_lowerObj hb x)
    hβ0 hβ hμβ y (lowerArgmin g x)
  rw [lowerGradY_lowerArgmin_eq_zero hb x, smul_zero, sub_zero] at hstep
  simpa [mul_comm] using hstep

/-- One-step contraction of lower-level gradient descent toward `lowerArgmin g x` when `Ey` is
nontrivial (automatically ensuring `μ_g * β ≤ 1`). -/
theorem norm_sub_smul_lowerGradY_le_of_nontrivial [Nontrivial Ey]
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) {β : ℝ} (hβ0 : 0 ≤ β) (hβ : β ≤ 2 / (μ_g + L_g)) :
    ‖(y - β • gy x y) - lowerArgmin g x‖ ≤ (1 - β * μ_g) * ‖y - lowerArgmin g x‖ := by
  have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad_of_nontrivial
    hb.mug_pos hb.lg_pos (hb.strongConvex_g x) (hasLipschitzGrad_lowerObj hb x)
    hβ0 hβ y (lowerArgmin g x)
  rw [lowerGradY_lowerArgmin_eq_zero hb x, smul_zero, sub_zero] at hstep
  simpa [mul_comm] using hstep

private theorem strongConvexOn_half_inner_of_coercive_selfAdjoint
    {μ : ℝ} (H : Ey →L[ℝ] Ey) (hsa : H.adjoint = H)
    (hcoer : ∀ v, μ * ‖v‖ ^ 2 ≤ inner ℝ (H v) v) :
    StrongConvexOn Set.univ μ (fun v ↦ (2 : ℝ)⁻¹ * inner ℝ (H v) v) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hsymm : inner ℝ (H u) v = inner ℝ (H v) u := by
    calc
      inner ℝ (H u) v = inner ℝ u (H.adjoint v) :=
        (ContinuousLinearMap.adjoint_inner_right H u v).symm
      _ = inner ℝ u (H v) := by rw [hsa]
      _ = inner ℝ (H v) u := real_inner_comm _ _
  have hquad :
      a * inner ℝ (H u) u + b * inner ℝ (H v) v - inner ℝ (H (a • u + b • v)) (a • u + b • v) =
        a * b * inner ℝ (H (u - v)) (u - v) := by
    rw [H.map_add, H.map_smul, H.map_smul, H.map_sub]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, conj_trivial, hsymm]
    have ha' : a - a ^ 2 = a * b := by nlinarith
    have hb' : b - b ^ 2 = a * b := by nlinarith
    linear_combination (inner ℝ (H u) u) * ha' + (inner ℝ (H v) v) * hb'
  have hc := mul_le_mul_of_nonneg_left (hcoer (u - v)) (mul_nonneg ha hb)
  have hdiv :
      (2 : ℝ)⁻¹ * inner ℝ (H (a • u + b • v)) (a • u + b • v) ≤
        a * ((2 : ℝ)⁻¹ * inner ℝ (H u) u) + b * ((2 : ℝ)⁻¹ * inner ℝ (H v) v) -
          a * b * (μ / 2 * ‖u - v‖ ^ 2) := by
    linarith [hquad, hc]
  simpa [smul_eq_mul] using hdiv

private theorem hasLipschitzGrad_half_inner_of_selfAdjoint
    {L : ℝ} (H : Ey →L[ℝ] Ey) (hL : 0 < L) (hsa : H.adjoint = H) (hbound : ‖H‖ ≤ L) :
    TauCeti.HasLipschitzGrad L (fun v ↦ (2 : ℝ)⁻¹ * inner ℝ (H v) v) H := by
  refine TauCeti.hasLipschitzGrad_iff.mpr ⟨hL.le, fun v ↦ ?_, fun u v ↦ ?_⟩
  · have hinner := HasFDerivAt.inner ℝ (H.hasFDerivAt (x := v))
      ((ContinuousLinearMap.id ℝ Ey).hasFDerivAt (x := v))
    have hsmul := hinner.const_smul (2 : ℝ)⁻¹
    refine hsmul.congr_fderiv ?_
    ext w
    have hsymm : inner ℝ (H w) v = inner ℝ (H v) w := by
      calc
        inner ℝ (H w) v = inner ℝ w (H.adjoint v) :=
          (ContinuousLinearMap.adjoint_inner_right H w v).symm
        _ = inner ℝ w (H v) := by rw [hsa]
        _ = inner ℝ (H v) w := real_inner_comm _ _
    simp only [smul_apply, ContinuousLinearMap.comp_apply, fderivInnerCLM_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      smul_eq_mul]
    rw [hsymm]
    ring
  · rw [← H.map_sub]
    exact (H.le_opNorm (u - v)).trans (mul_le_mul_of_nonneg_right hbound (norm_nonneg _))

/-- Operator-norm contraction bound `‖I - γ H‖ ≤ 1 - γ μ` for any coercive self-adjoint
bounded linear operator `H`. -/
theorem opNorm_one_sub_smul_le_of_coercive_selfAdjoint
    {μ L γ : ℝ} (H : Ey →L[ℝ] Ey)
    (hμ : 0 < μ) (hL : 0 < L) (hsa : H.adjoint = H)
    (hcoer : ∀ v, μ * ‖v‖ ^ 2 ≤ inner ℝ (H v) v) (hbound : ‖H‖ ≤ L)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ + L)) (hμγ : μ * γ ≤ 1) :
    ‖(1 : Ey →L[ℝ] Ey) - γ • H‖ ≤ 1 - γ * μ := by
  have hconv := strongConvexOn_half_inner_of_coercive_selfAdjoint H hsa hcoer
  have hsmooth := hasLipschitzGrad_half_inner_of_selfAdjoint H hL hsa hbound
  refine ContinuousLinearMap.opNorm_le_bound _ (by linarith) fun v ↦ ?_
  have hstep := TauCeti.norm_gradStep_sub_le_of_strongConvexOn_of_hasLipschitzGrad
    hμ hL hconv hsmooth hγ0 hγ hμγ v 0
  simpa [sub_apply, one_apply_eq_self, smul_apply, mul_comm] using hstep

/-- Operator-norm contraction bound `‖I - γ H‖ ≤ 1 - γ μ` when `Ey` is nontrivial
(automatically ensuring `μ * γ ≤ 1`). -/
theorem opNorm_one_sub_smul_le_of_coercive_selfAdjoint_of_nontrivial [Nontrivial Ey]
    {μ L γ : ℝ} (H : Ey →L[ℝ] Ey)
    (hμ : 0 < μ) (hL : 0 < L) (hsa : H.adjoint = H)
    (hcoer : ∀ v, μ * ‖v‖ ^ 2 ≤ inner ℝ (H v) v) (hbound : ‖H‖ ≤ L)
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ + L)) :
    ‖(1 : Ey →L[ℝ] Ey) - γ • H‖ ≤ 1 - γ * μ := by
  have hconv := strongConvexOn_half_inner_of_coercive_selfAdjoint H hsa hcoer
  have hsmooth := hasLipschitzGrad_half_inner_of_selfAdjoint H hL hsa hbound
  have hμL : μ ≤ L := StrongConvexOn.le_of_hasLipschitzGrad hconv hsmooth
  have hμγ : μ * γ ≤ 1 := by
    have h1 : γ ≤ 2 / (μ + μ) :=
      hγ.trans (div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith))
    calc
      μ * γ ≤ μ * (2 / (μ + μ)) := mul_le_mul_of_nonneg_left h1 hμ.le
      _ = 1 := by
          field_simp [hμ.ne']
          ring
  exact opNorm_one_sub_smul_le_of_coercive_selfAdjoint H hμ hL hsa hcoer hbound hγ0 hγ hμγ

/-- Operator-norm contraction bound specialized to the lower-level `yy`-Hessian `gyy x y`. -/
theorem opNorm_one_sub_smul_lowerHessYY_le
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ_g + L_g)) (hμγ : μ_g * γ ≤ 1) :
    ‖(1 : Ey →L[ℝ] Ey) - γ • gyy x y‖ ≤ 1 - γ * μ_g :=
  opNorm_one_sub_smul_le_of_coercive_selfAdjoint (gyy x y) hb.mug_pos hb.lg_pos
    (hb.adjoint_gyy x y) (lowerHessYY_coercive hb x y) (norm_lowerHessYY_le hb x y)
    hγ0 hγ hμγ

/-- Operator-norm contraction bound specialized to `gyy x y` when `Ey` is nontrivial. -/
theorem opNorm_one_sub_smul_lowerHessYY_le_of_nontrivial [Nontrivial Ey]
    (hb : IsSmoothStronglyConvexBilevel f g fx gx fy gy gxy gyy C_f L_f L_g L_gxy L_gyy μ_g)
    (x : Ex) (y : Ey) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ : γ ≤ 2 / (μ_g + L_g)) :
    ‖(1 : Ey →L[ℝ] Ey) - γ • gyy x y‖ ≤ 1 - γ * μ_g :=
  opNorm_one_sub_smul_le_of_coercive_selfAdjoint_of_nontrivial (gyy x y) hb.mug_pos hb.lg_pos
    (hb.adjoint_gyy x y) (lowerHessYY_coercive hb x y) (norm_lowerHessYY_le hb x y) hγ0 hγ

end GradientAndHessianContraction

section Witnesses

private theorem quad_bilevel_worker (c d : ℝ) (hc : |c| ≤ 3) (hd : d ^ 2 ≤ 4) :
    IsSmoothStronglyConvexBilevel
      (fun x y : ℝ ↦ (2 : ℝ)⁻¹ * x ^ 2 + c * y)
      (fun x y : ℝ ↦ y ^ 2 + d * x * y)
      (fun x _ : ℝ ↦ x)
      (fun _ y : ℝ ↦ d * y)
      (fun _ _ : ℝ ↦ c)
      (fun x y : ℝ ↦ 2 * y + d * x)
      (fun _ _ : ℝ ↦ d • ContinuousLinearMap.id ℝ ℝ)
      (fun _ _ : ℝ ↦ (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      3 1 4 0 0 2 := by
  refine
    { cf_nonneg := by norm_num
      lf_nonneg := by norm_num
      lg_pos := by norm_num
      lgxy_nonneg := by norm_num
      lgyy_nonneg := by norm_num
      mug_pos := by norm_num
      lip_f_snd := fun x y₁ y₂ ↦ ?_
      hasFDerivAt_f := fun x y ↦ ?_
      hasFDerivAt_g := fun x y ↦ ?_
      hasFDerivAt_gy := fun x y ↦ ?_
      adjoint_gyy := fun _ _ ↦ ?_
      lip_grad_f := ?_
      lip_grad_g := ?_
      lip_gxy := ?_
      lip_gyy := ?_
      strongConvex_g := fun x ↦ ?_ }
  · rw [show (2 : ℝ)⁻¹ * x ^ 2 + c * y₁ - ((2 : ℝ)⁻¹ * x ^ 2 + c * y₂) = c * (y₁ - y₂) by ring,
      abs_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hc (abs_nonneg _)
  · have h1 := (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).pow 2).const_mul (2 : ℝ)⁻¹).add
      ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).const_mul c)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    simp
    ring
  · have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).pow 2).add
      (((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).const_mul d).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))))
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    simp
    ring
  · have h1 := ((hasFDerivAt_snd (𝕜 := ℝ) (p := (x, y))).const_mul (2 : ℝ)).add
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (x, y))).const_mul d)
    refine h1.congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨a, b⟩
    simp [map_smul, ContinuousLinearMap.adjoint_id]
    ring
  · rw [map_smul, ContinuousLinearMap.adjoint_id]
  · refine isProdL2Lipschitz_prod_iff.mpr ⟨by norm_num, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    simp
    nlinarith [sq_nonneg (y₁ - y₂)]
  · refine isProdL2Lipschitz_prod_iff.mpr ⟨by norm_num, fun x₁ x₂ y₁ y₂ ↦ ?_⟩
    simp only [Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (x₁ - x₂), sq_nonneg (y₁ - y₂),
      sq_nonneg (2 * (y₁ - y₂) - d * (x₁ - x₂))]
  · exact isProdL2Lipschitz_iff.mpr ⟨by norm_num, fun _ _ _ _ ↦ by simp⟩
  · exact isProdL2Lipschitz_iff.mpr ⟨by norm_num, fun _ _ _ _ ↦ by simp⟩
  · refine strongConvexOn_iff_convex.mpr ?_
    have hlin : (fun y : ℝ ↦ y ^ 2 + d * x * y - (2 : ℝ) / 2 * ‖y‖ ^ 2) = fun y ↦ (d * x) * y := by
      ext y
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    rw [hlin]
    exact ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ by simp only [smul_eq_mul]; nlinarith⟩

/-- Non-degenerate 2-worker coupled bilevel average on `ℝ × ℝ` exhibiting nontrivial
`lowerArgmin`, `adjointArgmin`, and `implicitHypergradient`. -/
theorem exists_nontrivial_smoothStronglyConvexBilevel_avg :
    let f : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then 2⁻¹ * x ^ 2 + y else 2⁻¹ * x ^ 2 + 3 * y
    let g : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦
      if i = 0 then y ^ 2 + 2 * x * y else y ^ 2
    let fx : Fin 2 → ℝ → ℝ → ℝ := fun _ x _ ↦ x
    let fy : Fin 2 → ℝ → ℝ → ℝ := fun i _ _ ↦ if i = 0 then 1 else 3
    let gx : Fin 2 → ℝ → ℝ → ℝ := fun i _ y ↦ if i = 0 then 2 * y else 0
    let gy : Fin 2 → ℝ → ℝ → ℝ := fun i x y ↦ if i = 0 then 2 * y + 2 * x else 2 * y
    let gxy : Fin 2 → ℝ → ℝ → ℝ →L[ℝ] ℝ := fun i _ _ ↦
      if i = 0 then (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ else 0
    let gyy : Fin 2 → ℝ → ℝ → ℝ →L[ℝ] ℝ := fun _ _ _ ↦
      (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let fAvg : ℝ → ℝ → ℝ := fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, f i x y
    let gAvg : ℝ → ℝ → ℝ := fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, g i x y
    let fxAvg : ℝ → ℝ → ℝ := fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, fx i x y
    let gxAvg : ℝ → ℝ → ℝ := fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, gx i x y
    let fyAvg : ℝ → ℝ → ℝ := fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, fy i x y
    let gyAvg : ℝ → ℝ → ℝ := fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, gy i x y
    let gxyAvg : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
      fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, gxy i x y
    let gyyAvg : ℝ → ℝ → ℝ →L[ℝ] ℝ :=
      fun x y ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ i, gyy i x y
    (∀ i, IsSmoothStronglyConvexBilevel (f i) (g i) (fx i) (gx i) (fy i) (gy i)
      (gxy i) (gyy i) 3 1 4 0 0 2) ∧
    IsSmoothStronglyConvexBilevel fAvg gAvg fxAvg gxAvg fyAvg gyAvg gxyAvg gyyAvg 3 1 4 0 0 2 ∧
    (∀ x, lowerArgmin gAvg x = -x / 2) ∧
    (∀ x, adjointArgmin fyAvg gAvg gyyAvg x = -1) ∧
    (∀ x, implicitHypergradient fxAvg fyAvg gAvg gxyAvg gyyAvg x = x - 1) ∧
    lowerArgmin gAvg 0 ≠ lowerArgmin gAvg 2 := by
  intro f g fx fy gx gy gxy gyy fAvg gAvg fxAvg gxAvg fyAvg gyAvg gxyAvg gyyAvg
  have hworkers : ∀ i, IsSmoothStronglyConvexBilevel (f i) (g i) (fx i) (gx i) (fy i) (gy i)
      (gxy i) (gyy i) 3 1 4 0 0 2 := by
    intro i
    fin_cases i
    · have hw0 := quad_bilevel_worker 1 2 (by norm_num) (by norm_num)
      convert hw0 using 1 <;> ext x y <;> simp [f, g, gx, fy, gy, gxy]
    · have hw1 := quad_bilevel_worker 3 0 (by norm_num) (by norm_num)
      convert hw1 using 1 <;> ext x y <;> simp [f, g, gx, fy, gy, gxy]
  have havg : IsSmoothStronglyConvexBilevel fAvg gAvg fxAvg gxAvg fyAvg gyAvg
      gxyAvg gyyAvg 3 1 4 0 0 2 :=
    isSmoothStronglyConvexBilevel_avg hworkers
  have hyStar : ∀ x, lowerArgmin gAvg x = -x / 2 := by
    intro x
    have hgy : gyAvg x (-x / 2) = 0 := by
      simp [gyAvg, gy, Fin.sum_univ_two]
      ring
    exact ((eq_lowerArgmin_iff_lowerGradY_eq_zero havg x (-x / 2)).mpr hgy).symm
  have hzStar : ∀ x, adjointArgmin fyAvg gAvg gyyAvg x = -1 := by
    intro x
    have hsys := lowerHessYY_adjointArgmin_add_upperGradY_eq_zero havg x
    have hgyy : gyyAvg x (lowerArgmin gAvg x) = (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [gyyAvg, gyy]
    have hfy : fyAvg x (lowerArgmin gAvg x) = 2 := by
      simp [fyAvg, fy, Fin.sum_univ_two]
      norm_num
    rw [hgyy, hfy, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul] at hsys
    linarith
  have hgrad : ∀ x, implicitHypergradient fxAvg fyAvg gAvg gxyAvg gyyAvg x = x - 1 := by
    intro x
    have hfx : fxAvg x (lowerArgmin gAvg x) = x := by
      simp [fxAvg, fx]
    have hgxy : gxyAvg x (lowerArgmin gAvg x) = ContinuousLinearMap.id ℝ ℝ := by
      ext
      simp [gxyAvg, gxy]
    rw [implicitHypergradient_apply, hfx, hgxy, hzStar x, ContinuousLinearMap.id_apply]
    ring
  refine ⟨hworkers, havg, hyStar, hzStar, hgrad, ?_⟩
  rw [hyStar 0, hyStar 2]
  norm_num

/-- Sharpness witness: without positive strong convexity (`μ_g = 0`), uniqueness of the
lower-level minimizer fails on any nontrivial inner product space even for smooth convex
objectives. -/
theorem not_existsUnique_lowerMinimizer_of_flat
    {Ey : Type*} [NormedAddCommGroup Ey] [InnerProductSpace ℝ Ey] [Nontrivial Ey] :
    StrongConvexOn Set.univ (0 : ℝ) (fun _ : Ey ↦ (0 : ℝ)) ∧
    TauCeti.HasLipschitzGrad (1 : ℝ) (fun _ : Ey ↦ (0 : ℝ)) (fun _ : Ey ↦ (0 : Ey)) ∧
    ¬ ∃! y : Ey, IsMinOn (fun _ : Ey ↦ (0 : ℝ)) Set.univ y := by
  refine ⟨strongConvexOn_zero.mpr (convexOn_const 0 convex_univ), ?_, ?_⟩
  · refine TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, fun y ↦ ?_, fun y₁ y₂ ↦ by simp⟩
    convert hasFDerivAt_const (0 : ℝ) y
    simp
  · rintro ⟨y₀, _, huniq⟩
    obtain ⟨y₁, y₂, hne⟩ := exists_pair_ne Ey
    have hy₁ : y₁ = y₀ := huniq y₁ fun _ _ ↦ le_rfl
    have hy₂ : y₂ = y₀ := huniq y₂ fun _ _ ↦ le_rfl
    exact hne (hy₁.trans hy₂.symm)

end Witnesses

end Optimization.Bilevel
