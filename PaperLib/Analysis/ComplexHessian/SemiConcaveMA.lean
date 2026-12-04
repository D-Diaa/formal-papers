/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.ComplexHessian.Minkowski
public import PaperLib.Analysis.Convex.SemiConcave
public import PaperLib.Analysis.Convolution.HolderMollifier
public import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import PaperLib.Analysis.ComplexHessian.BedfordTaylor
import PaperLib.Analysis.ComplexHessian.GardingCone
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Complex.LeviForm
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Radial Mollification and Second-Order Taylor Limits for Semi-Concave PSH Functions

Standard Lean axioms for radial smooth mollification of continuous plurisubharmonic and
semi-concave functions on `EuclideanSpace ℂ (Fin n)`, pointwise second-order Taylor (`T₂`)
convergence of real Hessians, Levi matrices, and complex $m$-Hessian operators, and spectral /
plurisubharmonicity properties of quadratic models:

1. **Radial mollification of PSH and semi-concave functions**:
   `Complex.isPlurisubharmonicOn_radialMollification`,
   `Complex.isSemiConcaveOn_radialMollification`,
   `Complex.posSemidef_sub_leviMatrix_radialMollification`,
   `Complex.complexHessianOp_radialMollification_le`.
2. **Pointwise second-order Taylor limit of `leviMatrix` and `complexHessianOp`**:
   `Complex.integral_sub_mul_rescaledMollifier_symm_eq_zero`,
   `Complex.tendsto_fderiv_fderiv_radialMollification_of_isLittleO`,
   `Complex.tendsto_leviMatrix_radialMollification_of_isLittleO`,
   `Complex.tendsto_complexHessianOp_radialMollification_of_isLittleO`,
   `Complex.posSemidef_leviMatrix_of_isLittleO`.
3. **Truncated ball mollification and quadratic-model spectral lemmas**:
   `Complex.exists_mollified_psh_of_isSemiConcaveOn`,
   `Complex.posDef_of_posSemidef_of_det_re_pos`,
   `Complex.exists_pos_sub_posDef_of_posDef`,
   `Complex.leviMatrix_quad_add_mul_norm_sq`,
   `Complex.isPlurisubharmonicOn_quad_add_mul_norm_sq`,
   `Complex.tendsto_complexHessianOp_quad_add_mul_norm_sq`,
   `Complex.isPlurisubharmonicOn_quad_sub_mul_norm_sq`,
   `Complex.tendsto_complexHessianOp_quad_sub_mul_norm_sq`.
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped BigOperators ComplexOrder ContDiff InnerProductSpace Real Topology

namespace Complex

/-! ### Section 1: Plurisubharmonicity & Semiconcavity Under Radial Mollification -/

section RadialMollification

variable {n : ℕ}

private lemma normalizedRadialBump_eq_zero_of_le (y : EuclideanSpace ℂ (Fin n)) (hy : 1 ≤ ‖y‖) :
    normalizedRadialBump y = 0 :=
  normalizedRadialBump_eq_zero_of_one_le_norm hy

/-- Radial mollification by `MeasureTheory.normalizedRadialBump` maps continuous plurisubharmonic
functions on `ball 0 R` (that are globally locally integrable) to globally `C^∞` functions that
are plurisubharmonic on `ball 0 R₁` whenever `0 < R₁`, `0 < δ`, and `R₁ + δ ≤ R`. -/
theorem isPlurisubharmonicOn_radialMollification {R R₁ δ : ℝ} (_hR₁ : 0 < R₁) (hδ : 0 < δ)
    (hsum : R₁ + δ ≤ R) {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_loc : LocallyIntegrable u volume)
    (hu_cont : ContinuousOn u (ball 0 R))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball 0 R)) :
    ContDiff ℝ ∞ (radialMollification normalizedRadialBump δ u) ∧
      IsPlurisubharmonicOn
        (fun z ↦ (radialMollification normalizedRadialBump δ u z : EReal)) (ball 0 R₁) := by
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := normalizedRadialBump
  let uδ : EuclideanSpace ℂ (Fin n) → ℝ := radialMollification φ δ u
  have huδ_cd : ContDiff ℝ ∞ uδ :=
    contDiff_radialMollification hδ normalizedRadialBump_eq_zero_of_le
      contDiff_normalizedRadialBump hu_loc
  refine ⟨huδ_cd, (isPlurisubharmonicOn_coe_iff huδ_cd.continuous.continuousOn).2
    fun z _ v hD ↦ ?_⟩
  have hslice_mem : ∀ y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) δ,
      ∀ ζ ∈ closedBall (0 : ℂ) 1, z - y + ζ • v ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R := by
    intro y hy ζ hζ
    have hzv : z + ζ • v ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₁ :=
      hD (mem_image_of_mem _ hζ)
    rw [mem_ball_zero_iff] at hzv ⊢
    rw [mem_closedBall_zero_iff] at hy
    calc ‖z - y + ζ • v‖ = ‖(z + ζ • v) - y‖ := by congr 1; abel
      _ ≤ ‖z + ζ • v‖ + ‖y‖ := norm_sub_le _ _
      _ < R₁ + δ := add_lt_add_of_lt_of_le hzv hy
      _ ≤ R := hsum
  let F : EuclideanSpace ℂ (Fin n) → ℝ → ℝ :=
    fun y θ ↦ rescaledMollifier φ δ y * u (z - y + circleMap 0 1 θ • v)
  let S : Set (EuclideanSpace ℂ (Fin n) × ℝ) :=
    closedBall (0 : EuclideanSpace ℂ (Fin n)) δ ×ˢ Icc (0 : ℝ) (2 * π)
  have hφδ_cont : Continuous (rescaledMollifier φ δ) :=
    (contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 0))).continuous
  have hF_cont_on : ContinuousOn (Function.uncurry F) S := by
    have hmap : ContinuousOn
        (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ z - p.1 + circleMap 0 1 p.2 • v) S := by
      fun_prop
    have hmaps : MapsTo
        (fun p : EuclideanSpace ℂ (Fin n) × ℝ ↦ z - p.1 + circleMap 0 1 p.2 • v)
        S (ball 0 R) := by
      rintro ⟨y, θ⟩ ⟨hy, _⟩
      exact hslice_mem y hy (circleMap 0 1 θ) (by simp)
    exact (hφδ_cont.comp continuous_fst).continuousOn.mul (hu_cont.comp hmap hmaps)
  have hS_comp : IsCompact S := (isCompact_closedBall _ _).prod isCompact_Icc
  let ν : Measure ℝ := (volume : Measure ℝ).restrict (Ioc (0 : ℝ) (2 * π))
  have hF_int : Integrable (Function.uncurry F)
      ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν) := by
    have hF_ind : Integrable (Set.indicator S (Function.uncurry F))
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν) :=
      (hF_cont_on.integrableOn_compact hS_comp).integrable_indicator hS_comp.measurableSet
    refine hF_ind.congr ?_
    have hprod_eq : (volume : Measure (EuclideanSpace ℂ (Fin n))).prod ν =
        ((volume : Measure (EuclideanSpace ℂ (Fin n))).prod (volume : Measure ℝ)).restrict
          (univ ×ˢ Ioc (0 : ℝ) (2 * π)) := by
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    rw [hprod_eq]
    refine ae_restrict_of_forall_mem (MeasurableSet.univ.prod measurableSet_Ioc) fun p hp ↦ ?_
    by_cases hpS : p ∈ S
    · exact Set.indicator_of_mem hpS _
    · rw [Set.indicator_of_notMem hpS]
      have hy : δ ≤ ‖p.1‖ := by
        by_contra! hlt
        exact hpS ⟨mem_closedBall_zero_iff.2 hlt.le, Ioc_subset_Icc_self hp.2⟩
      dsimp only [Function.uncurry, F]
      rw [rescaledMollifier_eq_zero_of_le_norm hδ normalizedRadialBump_eq_zero_of_le hy, zero_mul]
  have hpoint : ∀ y, u (z - y) * rescaledMollifier φ δ y ≤
      (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := fun y ↦ by
    by_cases hy : y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) δ
    · have hsubD : (fun ζ : ℂ ↦ (z - y) + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ ball 0 R := by
        rintro _ ⟨ζ, hζ, rfl⟩
        exact hslice_mem y hy ζ hζ
      have hzmy : z - y ∈ ball 0 R := by
        simpa using hsubD ⟨0, mem_closedBall_self zero_le_one, rfl⟩
      have hpsh_y := hu_psh.le_circleAverage hu_cont hzmy hsubD
      have hcircle_eq : rescaledMollifier φ δ y *
          Real.circleAverage (fun ζ ↦ u (z - y + ζ • v)) 0 1 =
          (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ := by
        rw [Real.circleAverage_def, smul_eq_mul,
          intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π),
          ← mul_assoc, mul_comm (rescaledMollifier φ δ y), mul_assoc, ← integral_const_mul]
      rw [mul_comm (u (z - y)), ← hcircle_eq]
      exact mul_le_mul_of_nonneg_left hpsh_y
        (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg y)
    · have hle_norm : δ ≤ ‖y‖ := by
        by_contra! hlt
        exact hy (mem_closedBall_zero_iff.2 hlt.le)
      have h0 : rescaledMollifier φ δ y = 0 :=
        rescaledMollifier_eq_zero_of_le_norm hδ normalizedRadialBump_eq_zero_of_le hle_norm
      have hF0 : ∀ θ, F y θ = 0 := fun θ ↦ by dsimp only [F]; rw [h0, zero_mul]
      rw [h0, mul_zero]
      simp_rw [hF0]
      rw [integral_zero, mul_zero]
  have hLHS_int : Integrable (fun y ↦ u (z - y) * rescaledMollifier φ δ y) volume :=
    integrable_mul_rescaledMollifier_of_locallyIntegrable hδ
      (contDiff_normalizedRadialBump (n := 0)).continuous normalizedRadialBump_eq_zero_of_le
      hu_loc z
  have hRHS_int : Integrable (fun y ↦ (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ) volume :=
    (hF_int.integral_prod_left).const_mul (2 * π)⁻¹
  have hle := integral_mono hLHS_int hRHS_int hpoint
  have hswap : ∫ y, (2 * π)⁻¹ * ∫ θ in Ioc (0 : ℝ) (2 * π), F y θ =
      Real.circleAverage (fun ζ ↦ uδ (z + ζ • v)) 0 1 := by
    rw [integral_const_mul, MeasureTheory.integral_integral_swap hF_int, Real.circleAverage_def,
      smul_eq_mul, intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * π)]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ ↦ ?_
    simp only [uδ, radialMollification_apply, F]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [show z + circleMap 0 1 θ • v - y = z - y + circleMap 0 1 θ • v by abel, mul_comm]
  rw [← radialMollification_apply φ δ u z] at hle
  exact hle.trans_eq hswap

/-- Radial mollification by `MeasureTheory.normalizedRadialBump` preserves `K`-semiconcavity from
`ball 0 R` down to `ball 0 R₁` whenever `0 < δ` and `R₁ + δ ≤ R`. -/
theorem isSemiConcaveOn_radialMollification {K R R₁ δ : ℝ} (hδ : 0 < δ) (hsum : R₁ + δ ≤ R)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_loc : LocallyIntegrable u volume)
    (_hu_cont : ContinuousOn u (ball 0 R)) (hu_semi : TauCeti.IsSemiConcaveOn K (ball 0 R) u) :
    TauCeti.IsSemiConcaveOn K (ball 0 R₁) (radialMollification normalizedRadialBump δ u) := by
  rw [TauCeti.isSemiConcaveOn_iff_convexOn isOpen_ball (convex_ball 0 R₁)]
  refine ⟨convex_ball 0 R₁, fun z₁ hz₁ z₂ hz₂ a b ha hb hab ↦ ?_⟩
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := normalizedRadialBump
  let uδ : EuclideanSpace ℂ (Fin n) → ℝ := radialMollification φ δ u
  let z : EuclideanSpace ℂ (Fin n) := a • z₁ + b • z₂
  let w : EuclideanSpace ℂ (Fin n) → ℝ := fun x ↦ (K / 2) * ‖x‖ ^ 2 - u x
  have hw_conv : ConvexOn ℝ (ball 0 R) w :=
    hu_semi.convexOn_half_mul_norm_sq_sub (convex_ball 0 R)
  have hball_mem : ∀ x ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ y : EuclideanSpace ℂ (Fin n), ‖y‖ < δ → x - y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R :=
    fun x hx y hy ↦ by
      rw [mem_ball_zero_iff] at hx ⊢
      calc ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
        _ < R₁ + δ := add_lt_add hx hy
        _ ≤ R := hsum
  have hpoint : ∀ y : EuclideanSpace ℂ (Fin n),
      (a * u (z₁ - y) + b * u (z₂ - y) - u (z - y)) * rescaledMollifier φ δ y ≤
        (a * ((K / 2) * ‖z₁‖ ^ 2) + b * ((K / 2) * ‖z₂‖ ^ 2) - (K / 2) * ‖z‖ ^ 2) *
          rescaledMollifier φ δ y := fun y ↦ by
    by_cases hy : δ ≤ ‖y‖
    · rw [rescaledMollifier_eq_zero_of_le_norm hδ normalizedRadialBump_eq_zero_of_le hy,
        mul_zero, mul_zero]
    · push Not at hy
      have hz1_y : z₁ - y ∈ ball 0 R := hball_mem z₁ hz₁ y hy
      have hz2_y : z₂ - y ∈ ball 0 R := hball_mem z₂ hz₂ y hy
      have hcomb : a • (z₁ - y) + b • (z₂ - y) = z - y := by
        calc a • (z₁ - y) + b • (z₂ - y) = (a • z₁ + b • z₂) - (a + b) • y := by module
          _ = z - y := by rw [hab, one_smul]
      have hw_ineq := hw_conv.2 hz1_y hz2_y ha hb hab
      rw [hcomb] at hw_ineq
      simp only [w, smul_eq_mul] at hw_ineq
      have hnorm_z : ‖z - y‖ ^ 2 = ‖z‖ ^ 2 - 2 * ⟪z, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real z y
      have hnorm_1 : ‖z₁ - y‖ ^ 2 = ‖z₁‖ ^ 2 - 2 * ⟪z₁, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real z₁ y
      have hnorm_2 : ‖z₂ - y‖ ^ 2 = ‖z₂‖ ^ 2 - 2 * ⟪z₂, y⟫_ℝ + ‖y‖ ^ 2 := norm_sub_sq_real z₂ y
      have hinner : ⟪z, y⟫_ℝ = a * ⟪z₁, y⟫_ℝ + b * ⟪z₂, y⟫_ℝ := by
        simp only [z, inner_add_left, real_inner_smul_left]
      have hquad_id : (K / 2) * ‖z - y‖ ^ 2 - a * ((K / 2) * ‖z₁ - y‖ ^ 2) -
          b * ((K / 2) * ‖z₂ - y‖ ^ 2) =
          (K / 2) * ‖z‖ ^ 2 - a * ((K / 2) * ‖z₁‖ ^ 2) - b * ((K / 2) * ‖z₂‖ ^ 2) := by
        rw [hnorm_z, hnorm_1, hnorm_2, hinner]
        linear_combination -(K / 2) * ‖y‖ ^ 2 * hab
      have hdiff : a * u (z₁ - y) + b * u (z₂ - y) - u (z - y) ≤
          a * ((K / 2) * ‖z₁‖ ^ 2) + b * ((K / 2) * ‖z₂‖ ^ 2) - (K / 2) * ‖z‖ ^ 2 := by
        linarith
      exact mul_le_mul_of_nonneg_right hdiff
        (rescaledMollifier_nonneg hδ.le normalizedRadialBump_nonneg y)
  have hφ_cont : Continuous φ := (contDiff_normalizedRadialBump (n := 0)).continuous
  have hi1 := integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    normalizedRadialBump_eq_zero_of_le hu_loc z₁
  have hi2 := integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    normalizedRadialBump_eq_zero_of_le hu_loc z₂
  have hiz := integrable_mul_rescaledMollifier_of_locallyIntegrable hδ hφ_cont
    normalizedRadialBump_eq_zero_of_le hu_loc z
  have hi12 : Integrable
      (fun y ↦ a * (u (z₁ - y) * rescaledMollifier φ δ y) +
        b * (u (z₂ - y) * rescaledMollifier φ δ y)) volume :=
    (hi1.const_mul a).add (hi2.const_mul b)
  have hLHS_int : Integrable (fun y ↦
      (a * u (z₁ - y) + b * u (z₂ - y) - u (z - y)) * rescaledMollifier φ δ y) volume := by
    have heq : (fun y ↦ (a * u (z₁ - y) + b * u (z₂ - y) - u (z - y)) * rescaledMollifier φ δ y) =
        fun y ↦ a * (u (z₁ - y) * rescaledMollifier φ δ y) +
          b * (u (z₂ - y) * rescaledMollifier φ δ y) - u (z - y) * rescaledMollifier φ δ y := by
      ext y; ring
    rw [heq]
    exact hi12.sub hiz
  have hRHS_int : Integrable (fun y ↦
      (a * ((K / 2) * ‖z₁‖ ^ 2) + b * ((K / 2) * ‖z₂‖ ^ 2) - (K / 2) * ‖z‖ ^ 2) *
        rescaledMollifier φ δ y) volume :=
    (integrable_rescaledMollifier hδ integrable_normalizedRadialBump).const_mul _
  have hmono := integral_mono hLHS_int hRHS_int hpoint
  have hLHS_eq : ∫ y, (a * u (z₁ - y) + b * u (z₂ - y) - u (z - y)) * rescaledMollifier φ δ y =
      a * uδ z₁ + b * uδ z₂ - uδ z := by
    have heq : (fun y ↦ (a * u (z₁ - y) + b * u (z₂ - y) - u (z - y)) * rescaledMollifier φ δ y) =
        fun y ↦ a * (u (z₁ - y) * rescaledMollifier φ δ y) +
          b * (u (z₂ - y) * rescaledMollifier φ δ y) - u (z - y) * rescaledMollifier φ δ y := by
      ext y; ring
    rw [heq]
    calc (∫ y, a * (u (z₁ - y) * rescaledMollifier φ δ y) +
            b * (u (z₂ - y) * rescaledMollifier φ δ y) - u (z - y) * rescaledMollifier φ δ y)
        = (∫ y, a * (u (z₁ - y) * rescaledMollifier φ δ y) +
            b * (u (z₂ - y) * rescaledMollifier φ δ y)) -
            ∫ y, u (z - y) * rescaledMollifier φ δ y := integral_sub hi12 hiz
      _ = ((∫ y, a * (u (z₁ - y) * rescaledMollifier φ δ y)) +
            (∫ y, b * (u (z₂ - y) * rescaledMollifier φ δ y))) -
            ∫ y, u (z - y) * rescaledMollifier φ δ y := by
          rw [integral_add (hi1.const_mul a) (hi2.const_mul b)]
      _ = a * uδ z₁ + b * uδ z₂ - uδ z := by
          rw [integral_const_mul, integral_const_mul]; simp only [uδ, radialMollification_apply]
  have hRHS_eq : ∫ y, (a * ((K / 2) * ‖z₁‖ ^ 2) + b * ((K / 2) * ‖z₂‖ ^ 2) - (K / 2) * ‖z‖ ^ 2) *
      rescaledMollifier φ δ y =
      a * ((K / 2) * ‖z₁‖ ^ 2) + b * ((K / 2) * ‖z₂‖ ^ 2) - (K / 2) * ‖z‖ ^ 2 := by
    rw [integral_const_mul, integral_rescaledMollifier hδ, integral_normalizedRadialBump, mul_one]
  rw [hLHS_eq, hRHS_eq] at hmono
  simp only [smul_eq_mul]
  change (K / 2) * ‖z‖ ^ 2 - uδ z ≤
    a * ((K / 2) * ‖z₁‖ ^ 2 - uδ z₁) + b * ((K / 2) * ‖z₂‖ ^ 2 - uδ z₂)
  linarith

/-- For a `K`-semiconcave locally integrable function `u` on `ball 0 R`, the complex Hessian of
its radial mollification `uδ` is bounded above in the Hermitian Loewner order by `(K / 2) • 1` on
`ball 0 R₁` (`R₁ + δ ≤ R`). -/
theorem posSemidef_sub_leviMatrix_radialMollification {K R R₁ δ : ℝ} (hδ : 0 < δ)
    (hsum : R₁ + δ ≤ R) {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_loc : LocallyIntegrable u volume)
    (hu_cont : ContinuousOn u (ball 0 R)) (hu_semi : TauCeti.IsSemiConcaveOn K (ball 0 R) u)
    {z : EuclideanSpace ℂ (Fin n)} (hz : z ∈ ball 0 R₁) :
    ((K / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) -
      leviMatrix (radialMollification normalizedRadialBump δ u) z).PosSemidef := by
  let uδ : EuclideanSpace ℂ (Fin n) → ℝ := radialMollification normalizedRadialBump δ u
  have huδ_cd : ContDiff ℝ ∞ uδ :=
    contDiff_radialMollification hδ normalizedRadialBump_eq_zero_of_le
      contDiff_normalizedRadialBump hu_loc
  have huδ_semi : TauCeti.IsSemiConcaveOn K (ball 0 R₁) uδ :=
    isSemiConcaveOn_radialMollification hδ hsum hu_loc hu_cont hu_semi
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ (K / 2) * ‖w‖ ^ 2 - uδ w
  have hf_conv : ConvexOn ℝ (ball 0 R₁) f :=
    huδ_semi.convexOn_half_mul_norm_sq_sub (convex_ball 0 R₁)
  have hf_cd : ContDiffAt ℝ 2 f z :=
    (((contDiff_norm_sq ℝ).const_smul (K / 2)).sub (huδ_cd.of_le (by simp))).contDiffAt
  have hf_levi : leviMatrix f z = (K / 2 : ℂ) • 1 - leviMatrix uδ z := by
    have hf_eq : f =
        ((K / 2 : ℝ) • fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) + (-1 : ℝ) • uδ := by
      ext w; simp [f, sub_eq_add_neg]
    have h1 : ContDiffAt ℝ 2 ((K / 2 : ℝ) • fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w‖ ^ 2) z :=
      ((contDiff_norm_sq ℝ).const_smul (K / 2)).contDiffAt
    have h2 : ContDiffAt ℝ 2 ((-1 : ℝ) • uδ) z :=
      ((huδ_cd.of_le (by simp)).const_smul (-1 : ℝ)).contDiffAt
    rw [hf_eq, leviMatrix_add h1 h2, leviMatrix_smul, leviMatrix_smul, leviMatrix_norm_sq]
    have hcast : ((K / 2 : ℝ) : ℂ) = (K / 2 : ℂ) := by push_cast; rfl
    simp [hcast, sub_eq_add_neg]
  have hreal_psd : (realHessianMatrix f z).PosSemidef :=
    posSemidef_realHessianMatrix_of_convexOn hf_cd hf_conv (isOpen_ball.mem_nhds hz)
  have h2_psd : ((2 : ℂ) • leviMatrix f z).PosSemidef := by
    rw [← realSymmToHermitian_realHessianMatrix]
    exact realSymmToHermitian_posSemidef hreal_psd
  have hM_psd : (leviMatrix f z).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at h2_psd ⊢
    refine ⟨isHermitian_leviMatrix hf_cd, fun v ↦ ?_⟩
    have hnonneg : 0 ≤ (1 / 2 : ℂ) := Complex.le_def.mpr ⟨by norm_num, by simp⟩
    have hmul : star v ⬝ᵥ (leviMatrix f z).mulVec v =
        (1 / 2 : ℂ) * (star v ⬝ᵥ ((2 : ℂ) • leviMatrix f z).mulVec v) := by
      simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
      ring
    rw [hmul]
    exact mul_nonneg hnonneg (h2_psd.2 v)
  rwa [hf_levi] at hM_psd

/-- For a continuous plurisubharmonic `K`-semiconcave locally integrable function `u` on
`ball 0 R` (`0 ≤ K`), the complex Monge–Ampère operator of its radial mollification `uδ` satisfies
`0 ≤ complexHessianOp n uδ z` and `2 ^ n * complexHessianOp n uδ z ≤ K ^ n` on `ball 0 R₁`
(`0 < R₁`, `0 < δ`, `R₁ + δ ≤ R`). -/
theorem complexHessianOp_radialMollification_le {K R R₁ δ : ℝ} (_hK : 0 ≤ K) (hR₁ : 0 < R₁)
    (hδ : 0 < δ) (hsum : R₁ + δ ≤ R) {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume) (hu_cont : ContinuousOn u (ball 0 R))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball 0 R))
    (hu_semi : TauCeti.IsSemiConcaveOn K (ball 0 R) u) {z : EuclideanSpace ℂ (Fin n)}
    (hz : z ∈ ball 0 R₁) :
    0 ≤ complexHessianOp n (radialMollification normalizedRadialBump δ u) z ∧
      2 ^ n * complexHessianOp n (radialMollification normalizedRadialBump δ u) z ≤ K ^ n := by
  let uδ : EuclideanSpace ℂ (Fin n) → ℝ := radialMollification normalizedRadialBump δ u
  obtain ⟨huδ_cd, huδ_psh⟩ :=
    isPlurisubharmonicOn_radialMollification hR₁ hδ hsum hu_loc hu_cont hu_psh
  have huδ_c2 : ContDiffOn ℝ 2 uδ (ball 0 R₁) := (huδ_cd.of_le (by simp)).contDiffOn
  refine ⟨complexHessianOp_self_nonneg_of_isPlurisubharmonicOn isOpen_ball huδ_c2 huδ_psh z hz,
    ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [complexHessianOp_zero_deg]
  · have hL_psd : (leviMatrix uδ z).PosSemidef :=
      posSemidef_leviMatrix_of_isPlurisubharmonicOn isOpen_ball huδ_c2 huδ_psh hz
    have hB_psd : ((K / 2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) - leviMatrix uδ z).PosSemidef :=
      posSemidef_sub_leviMatrix_radialMollification hδ hsum hu_loc hu_cont hu_semi hz
    have hmono := hermitianElemSymm_le_add_posSemidef hn le_rfl le_rfl
      (isHermitianGarding_of_posSemidef n hL_psd) hB_psd
    rw [add_sub_cancel, show (K / 2 : ℂ) = ((K / 2 : ℝ) : ℂ) by push_cast; rfl,
      hermitianElemSymm_smul, hermitianElemSymm_one_matrix, Nat.choose_self, Nat.cast_one,
      mul_one] at hmono
    rw [← complexHessianOp_def] at hmono
    calc 2 ^ n * complexHessianOp n uδ z ≤ (2 : ℝ) ^ n * (K / 2) ^ n :=
          mul_le_mul_of_nonneg_left hmono (by positivity)
      _ = K ^ n := by rw [div_pow]; field_simp

end RadialMollification

/-! ### Section 2: Pointwise Second-Order Taylor Limit of `leviMatrix` and `complexHessianOp` -/

section SecondOrderTaylorLimit

variable {n : ℕ}

/-- Symmetry cancellation of linear moments against `rescaledMollifier normalizedRadialBump δ`:
`∫ y, v y * rescaledMollifier normalizedRadialBump δ y = 0` for every continuous linear functional
`v : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ`. -/
theorem integral_sub_mul_rescaledMollifier_symm_eq_zero {δ : ℝ} (_hδ : 0 < δ)
    (v : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) :
    ∫ y : EuclideanSpace ℂ (Fin n), v y * rescaledMollifier normalizedRadialBump δ y = 0 := by
  let I : ℝ := ∫ y : EuclideanSpace ℂ (Fin n), v y * rescaledMollifier normalizedRadialBump δ y
  have hshift : I = ∫ y : EuclideanSpace ℂ (Fin n),
      v (-y) * rescaledMollifier normalizedRadialBump δ (-y) := by
    simpa only [I, zero_sub] using
      (MeasureTheory.integral_sub_left_eq_self
        (fun y : EuclideanSpace ℂ (Fin n) ↦ v y * rescaledMollifier normalizedRadialBump δ y)
        volume (0 : EuclideanSpace ℂ (Fin n))).symm
  have hneg : ∫ y : EuclideanSpace ℂ (Fin n),
      v (-y) * rescaledMollifier normalizedRadialBump δ (-y) = -I := by
    have hpt : ∀ y : EuclideanSpace ℂ (Fin n),
        v (-y) * rescaledMollifier normalizedRadialBump δ (-y) =
          -(v y * rescaledMollifier normalizedRadialBump δ y) := fun y ↦ by
      rw [map_neg, rescaledMollifier_apply, smul_neg, normalizedRadialBump_neg,
        ← rescaledMollifier_apply, neg_mul]
    simp_rw [hpt, integral_neg]
    rfl
  linarith

private lemma contDiff_quadModel (c : ℝ) (p z₀ : EuclideanSpace ℂ (Fin n))
    (A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)) :
    ContDiff ℝ ∞
      (fun z ↦ c + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2) := by
  have hlin : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ c + ⟪p, z - z₀⟫_ℝ) :=
    contDiff_const.add ((innerSL ℝ p).contDiff.comp (contDiff_id.sub contDiff_const))
  have hquad : ContDiff ℝ ∞ (fun z : EuclideanSpace ℂ (Fin n) ↦ ⟪A (z - z₀), z - z₀⟫_ℝ / 2) :=
    ((A.contDiff.comp (contDiff_id.sub contDiff_const)).inner ℝ
      (contDiff_id.sub contDiff_const)).div_const 2
  exact hlin.add hquad

private lemma hasFDerivAt_quadModel (c : ℝ) (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA : A.IsSymmetric)
    (z : EuclideanSpace ℂ (Fin n)) :
    HasFDerivAt (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2)
      (innerSL ℝ p + innerSL ℝ (A (z - z₀))) z := by
  have h1 : HasFDerivAt (fun w ↦ c + ⟪p, w - z₀⟫_ℝ) (innerSL ℝ p) z := by
    have hsub := ((innerSL ℝ p).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)).const_add c
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id, innerSL_apply_apply]
      using hsub
  have h2_inner : HasFDerivAt (fun w ↦ ⟪A (w - z₀), w - z₀⟫_ℝ)
      ((2 : ℝ) • innerSL ℝ (A (z - z₀))) z := by
    have hA_diff : HasFDerivAt (fun w ↦ A (w - z₀)) A z := by
      simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
        A.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const z₀)
    have h_raw := hA_diff.inner ℝ ((hasFDerivAt_id z).sub_const z₀)
    refine h_raw.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, id_eq]
    have hsym : ⟪A v, z - z₀⟫_ℝ = ⟪v, A (z - z₀)⟫_ℝ := hA v (z - z₀)
    rw [hsym, real_inner_comm v (A (z - z₀))]
    ring
  have h2 : HasFDerivAt (fun w ↦ ⟪A (w - z₀), w - z₀⟫_ℝ / 2) (innerSL ℝ (A (z - z₀))) z := by
    have hdiv : HasFDerivAt (fun w ↦ (2 : ℝ)⁻¹ * ⟪A (w - z₀), w - z₀⟫_ℝ)
        (innerSL ℝ (A (z - z₀))) z := by
      simpa only [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_smul] using
        h2_inner.const_mul (2 : ℝ)⁻¹
    simpa only [div_eq_inv_mul] using hdiv
  exact h1.add h2

private lemma fderiv_fderiv_quadModel (c : ℝ) (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA : A.IsSymmetric)
    (z : EuclideanSpace ℂ (Fin n)) :
    fderiv ℝ (fderiv ℝ (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2)) z =
      (innerSL ℝ (E := EuclideanSpace ℂ (Fin n))).comp A := by
  let Q : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2
  have hfd : fderiv ℝ Q = fun w ↦ innerSL ℝ p + ((innerSL ℝ).comp A) (w - z₀) :=
    funext fun w ↦ (hasFDerivAt_quadModel c p z₀ hA w).fderiv
  rw [show fderiv ℝ (fderiv ℝ Q) z =
      fderiv ℝ (fun w ↦ innerSL ℝ p + ((innerSL ℝ).comp A) (w - z₀)) z
    from congrArg (fun g ↦ fderiv ℝ g z) hfd]
  have hd : HasFDerivAt (fun w ↦ innerSL ℝ p + ((innerSL ℝ).comp A) (w - z₀))
      ((innerSL ℝ).comp A) z := by
    have hcomp := (((innerSL ℝ).comp A).hasFDerivAt.comp z
      ((hasFDerivAt_id z).sub_const z₀)).const_add (innerSL ℝ p)
    simpa only [Function.comp_apply, id_eq, ContinuousLinearMap.comp_id] using hcomp
  exact hd.fderiv

private lemma radialMollification_quadModel {δ : ℝ} (hδ : 0 < δ) (c : ℝ)
    (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA : A.IsSymmetric) :
    radialMollification normalizedRadialBump δ
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) =
      fun z ↦ (c + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2) +
        ∫ y : EuclideanSpace ℂ (Fin n),
          (⟪A y, y⟫_ℝ / 2) * rescaledMollifier normalizedRadialBump δ y := by
  ext z
  let φδ : EuclideanSpace ℂ (Fin n) → ℝ := rescaledMollifier normalizedRadialBump δ
  let Qz : ℝ := c + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2
  let L : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ := innerSL ℝ (p + A (z - z₀))
  have hQ_pt : ∀ y : EuclideanSpace ℂ (Fin n),
      (c + ⟪p, (z - y) - z₀⟫_ℝ + ⟪A ((z - y) - z₀), (z - y) - z₀⟫_ℝ / 2) * φδ y =
        Qz * φδ y - L y * φδ y + (⟪A y, y⟫_ℝ / 2) * φδ y := fun y ↦ by
    have hsub : (z - y) - z₀ = (z - z₀) - y := by abel
    have hsymm_term : ⟪A y, z - z₀⟫_ℝ = ⟪A (z - z₀), y⟫_ℝ :=
      (hA y (z - z₀)).trans (real_inner_comm _ _)
    have h1 : ⟪p, (z - y) - z₀⟫_ℝ = ⟪p, z - z₀⟫_ℝ - ⟪p, y⟫_ℝ := by
      rw [hsub, inner_sub_right]
    have h2 : ⟪A ((z - y) - z₀), (z - y) - z₀⟫_ℝ =
        ⟪A (z - z₀), z - z₀⟫_ℝ - 2 * ⟪A (z - z₀), y⟫_ℝ + ⟪A y, y⟫_ℝ := by
      rw [hsub, map_sub, inner_sub_left]
      rw [inner_sub_right (A (z - z₀)), inner_sub_right (A y), hsymm_term]
      ring
    rw [h1, h2]
    simp only [Qz, L, innerSL_apply_apply, inner_add_left]
    ring
  have hφδ_cont : Continuous φδ :=
    (contDiff_rescaledMollifier δ (contDiff_normalizedRadialBump (n := 0))).continuous
  have hφδ_cs : HasCompactSupport φδ :=
    hasCompactSupport_rescaledMollifier hδ normalizedRadialBump_eq_zero_of_le
  have hi_c : Integrable (fun y ↦ Qz * φδ y) volume :=
    (integrable_rescaledMollifier hδ integrable_normalizedRadialBump).const_mul Qz
  have hi_L : Integrable (fun y ↦ L y * φδ y) volume :=
    (L.continuous.mul hφδ_cont).integrable_of_hasCompactSupport hφδ_cs.mul_left
  have hi_q : Integrable (fun y ↦ (⟪A y, y⟫_ℝ / 2) * φδ y) volume :=
    (((A.continuous.inner continuous_id).div_const 2).mul hφδ_cont
      ).integrable_of_hasCompactSupport hφδ_cs.mul_left
  rw [radialMollification_apply]
  dsimp only [φδ] at hQ_pt hi_c hi_L hi_q
  simp_rw [hQ_pt]
  have hi_cL : Integrable (fun y ↦
      Qz * rescaledMollifier normalizedRadialBump δ y -
        L y * rescaledMollifier normalizedRadialBump δ y) volume := hi_c.sub hi_L
  rw [integral_add hi_cL hi_q, integral_sub hi_c hi_L, integral_const_mul,
    integral_rescaledMollifier hδ, integral_normalizedRadialBump, mul_one,
    integral_sub_mul_rescaledMollifier_symm_eq_zero hδ L, sub_zero]

private lemma integral_norm_iteratedFDeriv_two_rescaledMollifier {δ : ℝ} (hδ : 0 < δ) :
    ∫ y : EuclideanSpace ℂ (Fin n),
        ‖iteratedFDeriv ℝ 2 (rescaledMollifier normalizedRadialBump δ) y‖ =
      (δ⁻¹) ^ 2 *
        mollifierSecondDerivConst (normalizedRadialBump : EuclideanSpace ℂ (Fin n) → ℝ) := by
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := normalizedRadialBump
  have hφ : ContDiff ℝ 2 φ := contDiff_normalizedRadialBump
  have h_it : ∀ y : EuclideanSpace ℂ (Fin n),
      iteratedFDeriv ℝ 2 (rescaledMollifier φ δ) y =
        (δ ^ (-(Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) : ℝ)) * (δ⁻¹) ^ 2) •
          iteratedFDeriv ℝ 2 φ (δ⁻¹ • y) := fun y ↦ by
    have h_eq : rescaledMollifier φ δ =
        fun z ↦ δ ^ (-(Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) : ℝ)) • φ (δ⁻¹ • z) := by
      ext z; simp [rescaledMollifier_apply, smul_eq_mul]
    rw [h_eq, iteratedFDeriv_const_smul_apply' (f := fun z ↦ φ (δ⁻¹ • z))
        (hφ.comp (contDiff_id.const_smul δ⁻¹)).contDiffAt,
      iteratedFDeriv_comp_const_smul δ⁻¹ hφ, smul_smul]
  have h_pt : ∀ y : EuclideanSpace ℂ (Fin n),
      ‖iteratedFDeriv ℝ 2 (rescaledMollifier φ δ) y‖ =
        (δ ^ (-(Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) : ℝ)) * (δ⁻¹) ^ 2) *
          ‖iteratedFDeriv ℝ 2 φ (δ⁻¹ • y)‖ := fun y ↦ by
    rw [h_it y, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hδ.le _) (pow_nonneg (inv_nonneg.mpr hδ.le) _))]
  change ∫ y : EuclideanSpace ℂ (Fin n), ‖iteratedFDeriv ℝ 2 (rescaledMollifier φ δ) y‖ =
    (δ⁻¹) ^ 2 * mollifierSecondDerivConst φ
  simp_rw [h_pt]
  rw [integral_const_mul,
    Measure.integral_comp_inv_smul_of_nonneg volume (fun y ↦ ‖iteratedFDeriv ℝ 2 φ y‖) hδ.le,
    smul_eq_mul, Real.rpow_neg hδ.le, Real.rpow_natCast, ← mollifierSecondDerivConst_def]
  have hne : δ ^ Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) ≠ 0 :=
    pow_ne_zero (Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) hδ.ne'
  calc (δ ^ Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))⁻¹ * (δ⁻¹) ^ 2 *
        (δ ^ Module.finrank ℝ (EuclideanSpace ℂ (Fin n)) * mollifierSecondDerivConst φ)
      = ((δ ^ Module.finrank ℝ (EuclideanSpace ℂ (Fin n)))⁻¹ *
          δ ^ Module.finrank ℝ (EuclideanSpace ℂ (Fin n))) *
          ((δ⁻¹) ^ 2 * mollifierSecondDerivConst φ) := by ring
    _ = (δ⁻¹) ^ 2 * mollifierSecondDerivConst φ := by rw [inv_mul_cancel₀ hne, one_mul]

private lemma tendsto_fderiv_fderiv_radialMollification_of_isLittleO_zero
    {R : EuclideanSpace ℂ (Fin n) → ℝ} (hR_loc : LocallyIntegrable R volume)
    {z₀ : EuclideanSpace ℂ (Fin n)} (hR_zero : R z₀ = 0)
    (hR_o : R =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    Tendsto (fun δ ↦ fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ R)) z₀)
      (𝓝[>] 0) (𝓝 0) := by
  let φ : EuclideanSpace ℂ (Fin n) → ℝ := normalizedRadialBump
  let C : ℝ := mollifierSecondDerivConst φ
  have hC_nonneg : 0 ≤ C := mollifierSecondDerivConst_nonneg φ
  rw [Metric.tendsto_nhds]
  intro ε hε
  let ε' : ℝ := ε / (C + 1)
  have hε' : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨r, hr, hr_bound⟩ := Metric.eventually_nhds_iff.1 (hR_o.bound hε')
  filter_upwards [Ioo_mem_nhdsGT hr] with δ ⟨hδ, hδr⟩
  rw [dist_zero_right,
    fderiv_fderiv_radialMollification_eq_integral_sub hδ normalizedRadialBump_eq_zero_of_le
      contDiff_normalizedRadialBump hR_loc z₀]
  let g : EuclideanSpace ℂ (Fin n) →
      EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ :=
    fun y ↦ fderiv ℝ (fderiv ℝ (rescaledMollifier φ δ)) y
  have hg_norm : ∀ y, ‖g y‖ = ‖iteratedFDeriv ℝ 2 (rescaledMollifier φ δ) y‖ := fun y ↦ by
    rw [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one]
  have hg_int : Integrable (fun y ↦ ‖g y‖) volume := by
    simp_rw [hg_norm]
    exact ((contDiff_rescaledMollifier δ
      (contDiff_normalizedRadialBump (n := 2))).continuous_iteratedFDeriv
      le_rfl).norm.integrable_of_hasCompactSupport
      ((hasCompactSupport_rescaledMollifier hδ normalizedRadialBump_eq_zero_of_le).iteratedFDeriv
        (𝕜 := ℝ) 2).norm
  have hg_zero : ∀ y, δ < ‖y‖ → g y = 0 := fun y hy ↦ by
    have hfd_zero : ∀ z, δ < ‖z‖ → fderiv ℝ (rescaledMollifier φ δ) z = 0 := fun z hz ↦ by
      refine Filter.EventuallyEq.fderiv_eq ?_ |>.trans (fderiv_const_apply (0 : ℝ))
      filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hz] with w hw
      exact rescaledMollifier_eq_zero_of_le_norm hδ normalizedRadialBump_eq_zero_of_le hw.le
    refine Filter.EventuallyEq.fderiv_eq ?_ |>.trans
      (fderiv_const_apply (0 : EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ))
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hy] with z hz
    exact hfd_zero z hz
  have hpt : ∀ y, ‖(R (z₀ - y) - R z₀) • g y‖ ≤ (ε' * δ ^ 2) * ‖g y‖ := fun y ↦ by
    rw [hR_zero, sub_zero, norm_smul, Real.norm_eq_abs]
    by_cases hy : ‖y‖ ≤ δ
    · have hdist : dist (z₀ - y) z₀ < r := by
        simpa [dist_eq_norm] using hy.trans_lt hδr
      have hRb := hr_bound hdist
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_sub_cancel_left, norm_neg,
        abs_of_nonneg (sq_nonneg ‖y‖)] at hRb
      have hsq : ‖y‖ ^ 2 ≤ δ ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hy 2
      exact mul_le_mul_of_nonneg_right
        (hRb.trans (mul_le_mul_of_nonneg_left hsq hε'.le)) (norm_nonneg _)
    · push Not at hy
      rw [hg_zero y hy, norm_zero, mul_zero, mul_zero]
  have hnorm_le :
      ‖∫ y, (R (z₀ - y) - R z₀) • g y‖ ≤ (ε' * δ ^ 2) * ∫ y, ‖g y‖ :=
    (norm_integral_le_of_norm_le (hg_int.const_mul (ε' * δ ^ 2))
      (Eventually.of_forall hpt)).trans_eq (integral_const_mul _ _)
  have hint_eq : ∫ y, ‖g y‖ = (δ⁻¹) ^ 2 * C := by
    simp_rw [hg_norm]
    exact integral_norm_iteratedFDeriv_two_rescaledMollifier hδ
  rw [hint_eq] at hnorm_le
  have hprod : (ε' * δ ^ 2) * ((δ⁻¹) ^ 2 * C) = ε' * C := by
    field_simp [hδ.ne']
  have hlt : ε' * C < ε := by
    dsimp only [ε']
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    linarith
  exact hnorm_le.trans_lt (hprod ▸ hlt)

/-- **Pointwise second-order Taylor limit of the real Hessian under radial mollification.** If `u`
is globally locally integrable and admits a second-order Taylor expansion at `z₀` with gradient
`p` and symmetric real Hessian `A`, then `D² u^δ(z₀)` converges to `(innerSL ℝ).comp A` (the
second derivative of the quadratic model) as `δ → 0⁺`. -/
theorem tendsto_fderiv_fderiv_radialMollification_of_isLittleO
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_loc : LocallyIntegrable u volume)
    {z₀ p : EuclideanSpace ℂ (Fin n)}
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (hu_T2 : (fun z ↦ u z - u z₀ - ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2)
      =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    Tendsto (fun δ ↦ fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ u)) z₀)
      (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fderiv ℝ
        (fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2)) z₀)) := by
  let Q : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2
  let R_rem : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ u z - Q z
  have hQ_cd : ContDiff ℝ ∞ Q := contDiff_quadModel (u z₀) p z₀ A
  have hQ_loc : LocallyIntegrable Q volume := hQ_cd.continuous.locallyIntegrable
  have hR_loc : LocallyIntegrable R_rem volume := hu_loc.sub hQ_loc
  have hR_zero : R_rem z₀ = 0 := by simp [R_rem, Q]
  have hR_o : R_rem =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2 := by
    refine hu_T2.congr_left fun z ↦ ?_
    simp only [R_rem, Q]
    ring
  have htend := tendsto_fderiv_fderiv_radialMollification_of_isLittleO_zero hR_loc hR_zero hR_o
  have h_eq : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ u)) z₀ =
        fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ R_rem)) z₀ +
          fderiv ℝ (fderiv ℝ Q) z₀ := by
    filter_upwards [self_mem_nhdsWithin] with δ (hδ : 0 < δ)
    have hφ_cont : Continuous (normalizedRadialBump : EuclideanSpace ℂ (Fin n) → ℝ) :=
      (contDiff_normalizedRadialBump (n := 0)).continuous
    have hu_split : u = fun z ↦ R_rem z + Q z := by ext z; simp [R_rem]
    have h_moll_add : radialMollification normalizedRadialBump δ u =
        radialMollification normalizedRadialBump δ R_rem +
          radialMollification normalizedRadialBump δ Q := by
      ext z
      conv_lhs => rw [hu_split]
      exact radialMollification_add hδ hφ_cont normalizedRadialBump_eq_zero_of_le hR_loc hQ_loc z
    have hRδ_c2 : ContDiff ℝ 2 (radialMollification normalizedRadialBump δ R_rem) :=
      contDiff_radialMollification hδ normalizedRadialBump_eq_zero_of_le
        contDiff_normalizedRadialBump hR_loc
    have hQδ_c2 : ContDiff ℝ 2 (radialMollification normalizedRadialBump δ Q) :=
      contDiff_radialMollification hδ normalizedRadialBump_eq_zero_of_le
        contDiff_normalizedRadialBump hQ_loc
    have hQδ_eq : radialMollification normalizedRadialBump δ Q =
        fun z ↦ Q z + ∫ y : EuclideanSpace ℂ (Fin n),
          (⟪A y, y⟫_ℝ / 2) * rescaledMollifier normalizedRadialBump δ y :=
      radialMollification_quadModel hδ (u z₀) p z₀ hA_symm
    have hfd_Qδ : fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ Q)) z₀ =
        fderiv ℝ (fderiv ℝ Q) z₀ := by
      have h1 : fderiv ℝ (radialMollification normalizedRadialBump δ Q) = fderiv ℝ Q := by
        funext z; rw [hQδ_eq]; exact fderiv_add_const _
      rw [h1]
    have hfd_sum : fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ R_rem +
        radialMollification normalizedRadialBump δ Q)) =
        fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ R_rem)) +
          fderiv ℝ (fderiv ℝ (radialMollification normalizedRadialBump δ Q)) := by
      have hfd1 : fderiv ℝ (radialMollification normalizedRadialBump δ R_rem +
          radialMollification normalizedRadialBump δ Q) =
          fderiv ℝ (radialMollification normalizedRadialBump δ R_rem) +
            fderiv ℝ (radialMollification normalizedRadialBump δ Q) := by
        funext w
        exact fderiv_add (hRδ_c2.differentiable (by norm_num) w)
          (hQδ_c2.differentiable (by norm_num) w)
      rw [hfd1]
      funext z
      exact fderiv_add
        ((show ContDiff ℝ 1 (fderiv ℝ (radialMollification normalizedRadialBump δ R_rem)) from
          hRδ_c2.fderiv_right (by norm_num)).differentiable (by norm_num) z)
        ((show ContDiff ℝ 1 (fderiv ℝ (radialMollification normalizedRadialBump δ Q)) from
          hQδ_c2.fderiv_right (by norm_num)).differentiable (by norm_num) z)
    rw [h_moll_add, hfd_sum, Pi.add_apply, hfd_Qδ]
  have hsum := htend.add_const (fderiv ℝ (fderiv ℝ Q) z₀)
  rw [zero_add] at hsum
  exact hsum.congr' (h_eq.mono fun _ h ↦ h.symm)

private def secondFDerivToLeviMatrix
    (B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j ↦
    (((B (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        B (EuclideanSpace.single i Complex.I) (EuclideanSpace.single j Complex.I)) / 4 : ℝ) : ℂ) +
      (((B (EuclideanSpace.single i Complex.I) (EuclideanSpace.single j 1) -
        B (EuclideanSpace.single i 1) (EuclideanSpace.single j Complex.I)) / 4 : ℝ) : ℂ) *
        Complex.I

private lemma secondFDerivToLeviMatrix_fderiv_fderiv (φ : EuclideanSpace ℂ (Fin n) → ℝ)
    (z : EuclideanSpace ℂ (Fin n)) :
    secondFDerivToLeviMatrix (fderiv ℝ (fderiv ℝ φ) z) = leviMatrix φ z := by
  have hI : ∀ i : Fin n,
      Complex.I • (EuclideanSpace.single i (1 : ℂ) : EuclideanSpace ℂ (Fin n)) =
        EuclideanSpace.single i Complex.I := fun i ↦ by
    ext k; simp [PiLp.single_apply]
  ext i j
  apply Complex.ext <;>
    simp [secondFDerivToLeviMatrix, leviMatrix_apply, TauCeti.re_leviForm_apply,
      TauCeti.im_leviForm_apply, hI]

private lemma continuous_secondFDerivToLeviMatrix :
    Continuous (secondFDerivToLeviMatrix (n := n)) := by
  refine continuous_matrix fun i j ↦ ?_
  have heval (u v : EuclideanSpace ℂ (Fin n)) :
      Continuous (fun B : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ ↦
        B u v) :=
    (ContinuousLinearMap.apply ℝ ℝ v).continuous.comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℂ (Fin n) →L[ℝ] ℝ) u).continuous
  exact (Complex.continuous_ofReal.comp
      (((heval _ _).add (heval _ _)).div_const 4)).add
    ((Complex.continuous_ofReal.comp
      (((heval _ _).sub (heval _ _)).div_const 4)).mul continuous_const)

private lemma continuous_charpoly_coeff (k : ℕ) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M.charpoly.coeff k) := by
  have hprod_coeff : ∀ (s : Finset (Fin n))
      (P : Fin n → Matrix (Fin n) (Fin n) ℂ → Polynomial ℂ),
      (∀ i j, Continuous (fun M ↦ (P i M).coeff j)) →
      ∀ m, Continuous (fun M ↦ (∏ i ∈ s, P i M).coeff m) := by
    intro s P hP
    classical
    induction s using Finset.induction_on with
    | empty =>
      intro m
      simpa using continuous_const
    | @insert a s has ih =>
      intro m
      have heq : (fun M ↦ (∏ i ∈ insert a s, P i M).coeff m) =
          fun M ↦ ∑ p ∈ Finset.antidiagonal m,
            (P a M).coeff p.1 * (∏ i ∈ s, P i M).coeff p.2 := by
        ext M
        rw [Finset.prod_insert has, Polynomial.coeff_mul]
      rw [heq]
      have _ := hP a
      have _ := ih
      fun_prop
  have hchar_coeff : ∀ (a b : Fin n) (j : ℕ),
      Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (Matrix.charmatrix M a b).coeff j) := by
    intro a b j
    by_cases hab : a = b
    · subst hab
      have hterm : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (Matrix.charmatrix M a a).coeff j) =
          fun M ↦ (Polynomial.X : Polynomial ℂ).coeff j - (Polynomial.C (M a a)).coeff j := by
        ext M; simp [Matrix.charmatrix_apply_eq]
      rw [hterm]
      have _ : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a a) :=
        Continuous.matrix_elem continuous_id a a
      simp only [Polynomial.coeff_X, Polynomial.coeff_C]; split_ifs <;> fun_prop
    · have hterm : (fun M : Matrix (Fin n) (Fin n) ℂ ↦ (Matrix.charmatrix M a b).coeff j) =
          fun M ↦ -(Polynomial.C (M a b)).coeff j := by
        ext M; simp [Matrix.charmatrix_apply_ne, hab]
      rw [hterm]
      have _ : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M a b) :=
        Continuous.matrix_elem continuous_id a b
      simp only [Polynomial.coeff_C]; split_ifs <;> fun_prop
  have hdet_eq : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      M.charpoly.coeff k = ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin n, Matrix.charmatrix M (σ i) i).coeff k := by
    intro M
    rw [Matrix.charpoly, Matrix.det_apply, ← Polynomial.lcoeff_apply (R := ℂ) k, map_sum]
    simp only [Polynomial.lcoeff_apply, Units.smul_def, zsmul_eq_mul,
      Polynomial.coeff_intCast_mul]
  simp_rw [hdet_eq]
  have _ : ∀ σ : Equiv.Perm (Fin n), Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin n, Matrix.charmatrix M (σ i) i).coeff k) :=
    fun σ ↦ continuous_const.mul (hprod_coeff Finset.univ (fun i M ↦ Matrix.charmatrix M (σ i) i)
      (fun i j ↦ hchar_coeff (σ i) i j) k)
  fun_prop

private lemma continuous_hermitianElemSymm (m : ℕ) :
    Continuous (hermitianElemSymm (n := n) m) := by
  change Continuous (fun A : Matrix (Fin n) (Fin n) ℂ ↦ hermitianElemSymm m A)
  by_cases hmn : m ≤ n
  · simp_rw [hermitianElemSymm_of_le hmn]
    exact Complex.continuous_re.comp (continuous_const.mul (continuous_charpoly_coeff (n - m)))
  · have hgt : n < m := Nat.lt_of_not_ge hmn
    simp_rw [hermitianElemSymm_of_gt hgt]
    exact continuous_const

/-- **Pointwise second-order Taylor limit of the Levi matrix under radial mollification.** -/
theorem tendsto_leviMatrix_radialMollification_of_isLittleO
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_loc : LocallyIntegrable u volume)
    {z₀ p : EuclideanSpace ℂ (Fin n)}
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (hu_T2 : (fun z ↦ u z - u z₀ - ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2)
      =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    Tendsto (fun δ ↦ leviMatrix (radialMollification normalizedRadialBump δ u) z₀)
      (𝓝[>] 0)
      (𝓝 (leviMatrix
        (fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2) z₀)) := by
  have ht := (continuous_secondFDerivToLeviMatrix.tendsto _).comp
    (tendsto_fderiv_fderiv_radialMollification_of_isLittleO hu_loc hA_symm hu_T2)
  simpa only [Function.comp_def, secondFDerivToLeviMatrix_fderiv_fderiv] using ht

/-- **Pointwise second-order Taylor limit of `complexHessianOp m` under radial mollification.** -/
theorem tendsto_complexHessianOp_radialMollification_of_isLittleO (m : ℕ)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_loc : LocallyIntegrable u volume)
    {z₀ p : EuclideanSpace ℂ (Fin n)}
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (hu_T2 : (fun z ↦ u z - u z₀ - ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2)
      =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    Tendsto (fun δ ↦ complexHessianOp m (radialMollification normalizedRadialBump δ u) z₀)
      (𝓝[>] 0)
      (𝓝 (complexHessianOp m
        (fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2) z₀)) := by
  simp_rw [complexHessianOp_def]
  exact (continuous_hermitianElemSymm m).tendsto _ |>.comp
    (tendsto_leviMatrix_radialMollification_of_isLittleO hu_loc hA_symm hu_T2)

/-- **Positive semidefiniteness of the Alexandrov Levi matrix for continuous PSH functions.** If
`u` is globally locally integrable, continuous and plurisubharmonic on `ball 0 R`, and admits a
second-order Taylor expansion at `z₀ ∈ ball 0 R` with symmetric real Hessian `A`, then the Levi
matrix of its quadratic model at `z₀` is Hermitian positive semidefinite. -/
theorem posSemidef_leviMatrix_of_isLittleO {R : ℝ} {u : EuclideanSpace ℂ (Fin n) → ℝ}
    (hu_loc : LocallyIntegrable u volume) (hu_cont : ContinuousOn u (ball 0 R))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball 0 R))
    {z₀ p : EuclideanSpace ℂ (Fin n)} (hz₀ : z₀ ∈ ball 0 R)
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (hu_T2 : (fun z ↦ u z - u z₀ - ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2)
      =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) :
    (leviMatrix (fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2) z₀).PosSemidef := by
  let Q : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2
  have hQ_herm : (leviMatrix Q z₀).IsHermitian :=
    isHermitian_leviMatrix ((contDiff_quadModel (u z₀) p z₀ A).of_le (by simp)).contDiffAt
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hQ_herm, fun v ↦ ?_⟩
  let R₁ : ℝ := (‖z₀‖ + R) / 2
  rw [mem_ball_zero_iff] at hz₀
  have hR₁ : 0 < R₁ := by dsimp only [R₁]; linarith [norm_nonneg z₀]
  have hz₀_R₁ : z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₁ := by
    rw [mem_ball_zero_iff]; dsimp only [R₁]; linarith
  have hgap : 0 < R - R₁ := by dsimp only [R₁]; linarith
  have hev_psd : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      (leviMatrix (radialMollification normalizedRadialBump δ u) z₀).PosSemidef := by
    filter_upwards [Ioo_mem_nhdsGT hgap] with δ ⟨hδ, hδ_lt⟩
    obtain ⟨huδ_cd, huδ_psh⟩ := isPlurisubharmonicOn_radialMollification hR₁ hδ
      (by linarith) hu_loc hu_cont hu_psh
    exact posSemidef_leviMatrix_of_isPlurisubharmonicOn isOpen_ball
      (huδ_cd.of_le (by simp)).contDiffOn huδ_psh hz₀_R₁
  have ht_quad : Tendsto
      (fun δ ↦ star v ⬝ᵥ
        (leviMatrix (radialMollification normalizedRadialBump δ u) z₀).mulVec v)
      (𝓝[>] 0) (𝓝 (star v ⬝ᵥ (leviMatrix Q z₀).mulVec v)) := by
    have hcont : Continuous (fun M : Matrix (Fin n) (Fin n) ℂ ↦ star v ⬝ᵥ M.mulVec v) := by
      simp only [dotProduct, Matrix.mulVec]; fun_prop
    exact (hcont.tendsto _).comp
      (tendsto_leviMatrix_radialMollification_of_isLittleO hu_loc hA_symm hu_T2)
  have hre_nonneg : 0 ≤ (star v ⬝ᵥ (leviMatrix Q z₀).mulVec v).re :=
    ge_of_tendsto (Complex.continuous_re.tendsto _ |>.comp ht_quad)
      (hev_psd.mono fun δ hδ_psd ↦
        (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hδ_psd).2 v)).1)
  have him_zero : (star v ⬝ᵥ (leviMatrix Q z₀).mulVec v).im = 0 :=
    tendsto_nhds_unique (Complex.continuous_im.tendsto _ |>.comp ht_quad)
      (tendsto_const_nhds.congr' (hev_psd.mono fun δ hδ_psd ↦ by
        dsimp only [Function.comp_def]
        exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp hδ_psd).2 v)).2))
  exact Complex.le_def.mpr ⟨hre_nonneg, him_zero.symm⟩

end SecondOrderTaylorLimit

/-! ### Section 3: Truncated Ball Wrapper & Quadratic Model PSH/Spectral Lemmas -/

section TruncatedAndQuadraticModels

variable {n : ℕ}

/-- Given a continuous plurisubharmonic `K`-semiconcave function `u` on `ball 0 R` (`0 < R₁ < R`,
`0 ≤ K`), cutting off `u` by indicator on `closedBall 0 ((R₁ + R) / 2)` and applying radial
mollification yields a family `φ δ` (`δ ∈ Ioc 0 ((R - R₁) / 4)`) that is globally `C^∞`,
plurisubharmonic on `ball 0 R₁`, satisfies `0 ≤ complexHessianOp n (φ δ) ≤ (K / 2) ^ n`
(equivalently `2 ^ n * complexHessianOp n (φ δ) ≤ K ^ n`) on `ball 0 R₁`, converges uniformly to
`u` on `ball 0 R₁` as `δ → 0⁺`, and at every `z₀ ∈ ball 0 R₁` where `u` has a `T₂` expansion
`(p, A)` converges in `complexHessianOp n` to the quadratic model with PSD Levi matrix. -/
theorem exists_mollified_psh_of_isSemiConcaveOn {K R R₁ : ℝ} (hR₁ : 0 < R₁) (hR : R₁ < R)
    (hK : 0 ≤ K) {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u (ball 0 R))
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) (ball 0 R))
    (hu_semi : TauCeti.IsSemiConcaveOn K (ball 0 R) u) :
    ∃ φ : ℝ → EuclideanSpace ℂ (Fin n) → ℝ,
      (∀ δ ∈ Ioc (0 : ℝ) ((R - R₁) / 4),
        ContDiff ℝ ∞ (φ δ) ∧
        IsPlurisubharmonicOn (fun z ↦ (φ δ z : EReal)) (ball 0 R₁) ∧
        ∀ z ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₁,
          0 ≤ complexHessianOp n (φ δ) z ∧ 2 ^ n * complexHessianOp n (φ δ) z ≤ K ^ n) ∧
      TendstoUniformlyOn φ u (𝓝[>] 0) (ball 0 R₁) ∧
      ∀ z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₁, ∀ p : EuclideanSpace ℂ (Fin n),
        ∀ A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n), A.IsSymmetric →
          ((fun z ↦ u z - u z₀ - ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2)
            =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2) →
          Tendsto (fun δ ↦ complexHessianOp n (φ δ) z₀) (𝓝[>] 0)
            (𝓝 (complexHessianOp n
              (fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2) z₀)) ∧
            (leviMatrix (fun z ↦ u z₀ + ⟪p, z - z₀⟫_ℝ + ⟪A (z - z₀), z - z₀⟫_ℝ / 2)
              z₀).PosSemidef := by
  let R₂ : ℝ := (R₁ + R) / 2
  have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
  have hR₂_lt : R₂ < R := by dsimp only [R₂]; linarith
  have hR₁_lt_R₂ : R₁ < R₂ := by dsimp only [R₂]; linarith
  let u_cut : EuclideanSpace ℂ (Fin n) → ℝ := Set.indicator (closedBall 0 R₂) u
  let φ : ℝ → EuclideanSpace ℂ (Fin n) → ℝ :=
    fun δ ↦ radialMollification normalizedRadialBump δ u_cut
  have hu_cut_int : Integrable u_cut volume :=
    ((hu_cont.mono (closedBall_subset_ball hR₂_lt)).integrableOn_compact
      (isCompact_closedBall 0 R₂)).integrable_indicator isClosed_closedBall.measurableSet
  have hu_cut_loc : LocallyIntegrable u_cut volume := hu_cut_int.locallyIntegrable
  have hu_cut_eq : EqOn u_cut u (ball 0 R₂) := fun z hz ↦
    Set.indicator_of_mem (ball_subset_closedBall hz) u
  have hu_cut_cont : ContinuousOn u_cut (ball 0 R₂) :=
    (hu_cont.mono (ball_subset_ball hR₂_lt.le)).congr hu_cut_eq
  have hu_cut_psh : IsPlurisubharmonicOn (fun z ↦ (u_cut z : EReal)) (ball 0 R₂) :=
    (hu_psh.mono (ball_subset_ball hR₂_lt.le)).congr fun z hz ↦ by
      simp [hu_cut_eq hz]
  have hu_cut_semi : TauCeti.IsSemiConcaveOn K (ball 0 R₂) u_cut := by
    intro z hz
    obtain ⟨p, hp⟩ := hu_semi z (ball_subset_ball hR₂_lt.le hz)
    refine ⟨p, fun y hy ↦ ?_⟩
    rw [hu_cut_eq hy, hu_cut_eq hz]
    exact hp y (ball_subset_ball hR₂_lt.le hy)
  refine ⟨φ, fun δ ⟨hδ_pos, hδ_le⟩ ↦ ?_, ?_, fun z₀ hz₀ p A hA_symm hu_T2 ↦ ?_⟩
  · have hsum : R₁ + δ ≤ R₂ := by dsimp only [R₂]; linarith
    refine ⟨contDiff_radialMollification hδ_pos normalizedRadialBump_eq_zero_of_le
        contDiff_normalizedRadialBump hu_cut_loc,
      (isPlurisubharmonicOn_radialMollification hR₁ hδ_pos hsum hu_cut_loc hu_cut_cont
        hu_cut_psh).2,
      fun z hz ↦ complexHessianOp_radialMollification_le hK hR₁ hδ_pos hsum hu_cut_loc
        hu_cut_cont hu_cut_psh hu_cut_semi hz⟩
  · rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hu_uc : UniformContinuousOn u (closedBall 0 R₂) :=
      (isCompact_closedBall (0 : EuclideanSpace ℂ (Fin n)) R₂).uniformContinuousOn_of_continuous
        (hu_cont.mono (closedBall_subset_ball hR₂_lt))
    obtain ⟨η, hη_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hu_uc (ε / 2) (half_pos hε)
    let m : ℝ := min ((R - R₁) / 4) η
    have hm_pos : 0 < m := lt_min (by linarith) hη_pos
    filter_upwards [Ioo_mem_nhdsGT hm_pos] with δ ⟨hδ_pos, hδ_lt⟩ z hz
    have hδ_le : δ ≤ (R - R₁) / 4 := hδ_lt.le.trans (min_le_left _ _)
    have hδ_lt_η : δ < η := hδ_lt.trans_le (min_le_right _ _)
    have hz_cl : z ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₂ :=
      ball_subset_closedBall (ball_subset_ball hR₁_lt_R₂.le hz)
    have hdiff : u z - φ δ z = ∫ y : EuclideanSpace ℂ (Fin n),
        (u z - u_cut (z - y)) * rescaledMollifier normalizedRadialBump δ y := by
      have hconst : u z =
          ∫ y : EuclideanSpace ℂ (Fin n), u z * rescaledMollifier normalizedRadialBump δ y := by
        rw [integral_const_mul, integral_rescaledMollifier hδ_pos, integral_normalizedRadialBump,
          mul_one]
      have h1 : Integrable (fun y : EuclideanSpace ℂ (Fin n) ↦
          u z * rescaledMollifier normalizedRadialBump δ y) volume :=
        (integrable_rescaledMollifier hδ_pos integrable_normalizedRadialBump).const_mul (u z)
      have h2 : Integrable (fun y : EuclideanSpace ℂ (Fin n) ↦
          u_cut (z - y) * rescaledMollifier normalizedRadialBump δ y) volume :=
        integrable_mul_rescaledMollifier_of_locallyIntegrable hδ_pos
          (contDiff_normalizedRadialBump (n := 0)).continuous normalizedRadialBump_eq_zero_of_le
          hu_cut_loc z
      calc u z - φ δ z = (∫ y : EuclideanSpace ℂ (Fin n),
              u z * rescaledMollifier normalizedRadialBump δ y) -
            ∫ y : EuclideanSpace ℂ (Fin n),
              u_cut (z - y) * rescaledMollifier normalizedRadialBump δ y := by
            conv_lhs => rw [hconst]; dsimp only [φ]; rw [radialMollification_apply]
        _ = ∫ y : EuclideanSpace ℂ (Fin n), (u z * rescaledMollifier normalizedRadialBump δ y -
              u_cut (z - y) * rescaledMollifier normalizedRadialBump δ y) :=
            (integral_sub h1 h2).symm
        _ = ∫ y : EuclideanSpace ℂ (Fin n),
              (u z - u_cut (z - y)) * rescaledMollifier normalizedRadialBump δ y :=
            integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
    rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
    have h_tight : ∀ y : EuclideanSpace ℂ (Fin n),
        ‖(u z - u_cut (z - y)) * rescaledMollifier normalizedRadialBump δ y‖ ≤
          (ε / 2) * rescaledMollifier normalizedRadialBump δ y := fun y ↦ by
      by_cases hy : δ ≤ ‖y‖
      · rw [rescaledMollifier_eq_zero_of_le_norm hδ_pos normalizedRadialBump_eq_zero_of_le hy,
          mul_zero, mul_zero, norm_zero]
      · push Not at hy
        have hzy_ball : z - y ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₂ := by
          rw [mem_ball_zero_iff] at hz ⊢
          calc ‖z - y‖ ≤ ‖z‖ + ‖y‖ := norm_sub_le z y
            _ < R₁ + δ := add_lt_add hz hy
            _ ≤ R₂ := by dsimp only [R₂]; linarith [hδ_le, hR]
        have hzy_cl : z - y ∈ closedBall (0 : EuclideanSpace ℂ (Fin n)) R₂ :=
          ball_subset_closedBall hzy_ball
        rw [hu_cut_eq hzy_ball, norm_mul, Real.norm_eq_abs,
          Real.norm_of_nonneg (rescaledMollifier_nonneg hδ_pos.le normalizedRadialBump_nonneg y)]
        have hdist : dist z (z - y) < η := by
          simpa [dist_eq_norm] using hy.trans hδ_lt_η
        exact mul_le_mul_of_nonneg_right (hη_uc z hz_cl (z - y) hzy_cl hdist).le
          (rescaledMollifier_nonneg hδ_pos.le normalizedRadialBump_nonneg y)
    have hint_rhs : Integrable (fun y : EuclideanSpace ℂ (Fin n) ↦
        (ε / 2) * rescaledMollifier normalizedRadialBump δ y) volume :=
      (integrable_rescaledMollifier hδ_pos integrable_normalizedRadialBump).const_mul (ε / 2)
    have h_int_bound : ‖∫ y : EuclideanSpace ℂ (Fin n), (u z - u_cut (z - y)) *
        rescaledMollifier normalizedRadialBump δ y‖ ≤ ε / 2 := by
      calc ‖∫ y : EuclideanSpace ℂ (Fin n),
              (u z - u_cut (z - y)) * rescaledMollifier normalizedRadialBump δ y‖
          ≤ ∫ y : EuclideanSpace ℂ (Fin n),
              (ε / 2) * rescaledMollifier normalizedRadialBump δ y :=
            norm_integral_le_of_norm_le hint_rhs (Eventually.of_forall h_tight)
        _ = ε / 2 := by
            rw [integral_const_mul, integral_rescaledMollifier hδ_pos,
              integral_normalizedRadialBump, mul_one]
    exact h_int_bound.trans_lt (half_lt_self hε)
  · have hz₀_R₂ : z₀ ∈ ball (0 : EuclideanSpace ℂ (Fin n)) R₂ :=
      ball_subset_ball hR₁_lt_R₂.le hz₀
    have hu_cut_ev : u_cut =ᶠ[𝓝 z₀] u := by
      filter_upwards [isOpen_ball.mem_nhds hz₀_R₂] with z hz
      exact hu_cut_eq hz
    have hu_cut_T2 :
        (fun z ↦ u_cut z - u_cut z₀ - ⟪p, z - z₀⟫_ℝ - ⟪A (z - z₀), z - z₀⟫_ℝ / 2)
          =o[𝓝 z₀] fun z ↦ ‖z - z₀‖ ^ 2 := by
      refine hu_T2.congr' ?_ EventuallyEq.rfl
      filter_upwards [hu_cut_ev] with z hz
      rw [hz, hu_cut_eq hz₀_R₂]
    have ht := tendsto_complexHessianOp_radialMollification_of_isLittleO n hu_cut_loc hA_symm
      hu_cut_T2
    have hpsd := posSemidef_leviMatrix_of_isLittleO hu_cut_loc hu_cut_cont hu_cut_psh hz₀_R₂
      hA_symm hu_cut_T2
    dsimp only [φ]
    rw [hu_cut_eq hz₀_R₂] at ht hpsd
    exact ⟨ht, hpsd⟩

/-- A complex Hermitian positive semidefinite matrix `M` with `0 < M.det.re` is positive definite.
-/
theorem posDef_of_posSemidef_of_det_re_pos (_hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosSemidef) (hdet : 0 < M.det.re) : M.PosDef :=
  hM.posDef_iff_det_ne_zero.mpr (fun h0 ↦ by simp [h0] at hdet)

/-- Every `n × n` (`1 ≤ n`) complex Hermitian positive definite matrix `M` remains positive
definite after subtracting `(δ : ℂ) • 1` for some `δ > 0`. -/
theorem exists_pos_sub_posDef_of_posDef (hn : 1 ≤ n) {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.PosDef) : ∃ δ : ℝ, 0 < δ ∧ (M - (δ : ℂ) • 1).PosDef := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  let lam_min : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
  have hlam_pos : 0 < lam_min :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
  let δ : ℝ := lam_min / 2
  have hδ : 0 < δ := half_pos hlam_pos
  refine ⟨δ, hδ, ?_⟩
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hM.isHermitian.sub (Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])),
    fun v hv ↦ ?_⟩
  let U : Matrix (Fin n) (Fin n) ℂ := hM.isHermitian.eigenvectorUnitary
  have hU_mul : U * star U = 1 :=
    Matrix.mem_unitaryGroup_iff.mp hM.isHermitian.eigenvectorUnitary.2
  have hM_spec :
      M = U * Matrix.diagonal (fun i ↦ (hM.isHermitian.eigenvalues i : ℂ)) * star U := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using
      hM.isHermitian.spectral_theorem
  let D : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.diagonal fun i ↦ ((hM.isHermitian.eigenvalues i - δ : ℝ) : ℂ)
  have hsub_spec : M - (δ : ℂ) • 1 = U * D * star U := by
    have h1_diag : (δ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        U * Matrix.diagonal (fun _ : Fin n ↦ (δ : ℂ)) * star U := by
      have hdiag : Matrix.diagonal (fun _ : Fin n ↦ (δ : ℂ)) =
          (δ : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hdiag, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU_mul]
    rw [hM_spec, h1_diag, ← sub_mul, ← mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j <;> simp [D, hij]
  let w : Fin n → ℂ := (star U).mulVec v
  have hw_ne : w ≠ 0 := fun hw0 ↦ hv (by
    calc v = (1 : Matrix (Fin n) (Fin n) ℂ).mulVec v := (Matrix.one_mulVec v).symm
      _ = (U * star U).mulVec v := by rw [hU_mul]
      _ = U.mulVec w := (Matrix.mulVec_mulVec v U (star U)).symm
      _ = 0 := by rw [hw0, Matrix.mulVec_zero])
  have hquad : star v ⬝ᵥ (M - (δ : ℂ) • 1).mulVec v = star w ⬝ᵥ D.mulVec w := by
    rw [hsub_spec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, Matrix.star_mulVec (star U) v,
      ← Matrix.star_eq_conjTranspose, star_star]
  rw [hquad]
  have hsum : star w ⬝ᵥ D.mulVec w =
      ∑ i : Fin n, (((hM.isHermitian.eigenvalues i - δ) * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec_diagonal, D, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hconj : starRingEnd ℂ (w i) * (w i) = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc starRingEnd ℂ (w i) * (((hM.isHermitian.eigenvalues i - δ : ℝ) : ℂ) * w i)
        = ((hM.isHermitian.eigenvalues i - δ : ℝ) : ℂ) * (starRingEnd ℂ (w i) * w i) := by ring
      _ = (((hM.isHermitian.eigenvalues i - δ) * ‖w i‖ ^ 2 : ℝ) : ℂ) := by
          rw [hconj]; push_cast; rfl
  rw [hsum, ← Complex.ofReal_sum, Complex.lt_def]
  refine ⟨?_, rfl⟩
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw_ne
  refine Finset.sum_pos' (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · have hge : δ ≤ hM.isHermitian.eigenvalues i := by
      have : lam_min ≤ hM.isHermitian.eigenvalues i := Finset.inf'_le _ (Finset.mem_univ i)
      dsimp only [δ]; linarith
    exact mul_nonneg (sub_nonneg.mpr hge) (sq_nonneg _)
  · have hlt : δ < hM.isHermitian.eigenvalues i₀ := by
      have : lam_min ≤ hM.isHermitian.eigenvalues i₀ := Finset.inf'_le _ (Finset.mem_univ i₀)
      dsimp only [δ]; linarith
    exact mul_pos (sub_pos.mpr hlt) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))

/-- The Levi matrix of a quadratic model `Q(z) = c + ⟪p, z - z₀⟫_ℝ + ⟪A(z - z₀), z - z₀⟫_ℝ / 2`
is constant in `z`, and adding `ε * ‖z - z₀‖ ^ 2` shifts it by `(ε : ℂ) • 1`. -/
theorem leviMatrix_quad_add_mul_norm_sq (c : ℝ) (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (ε : ℝ) (z : EuclideanSpace ℂ (Fin n)) :
    leviMatrix (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 + ε * ‖w - z₀‖ ^ 2) z =
      leviMatrix (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ +
        (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  let Q : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2
  have hQ_const : leviMatrix Q z = leviMatrix Q z₀ := by
    rw [← secondFDerivToLeviMatrix_fderiv_fderiv, ← secondFDerivToLeviMatrix_fderiv_fderiv,
      fderiv_fderiv_quadModel c p z₀ hA_symm z, fderiv_fderiv_quadModel c p z₀ hA_symm z₀]
  have hnorm_shift : leviMatrix (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w - z₀‖ ^ 2) z = 1 := by
    have heq : (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w - z₀‖ ^ 2) =
        fun w ↦ ‖w + (-z₀)‖ ^ 2 := by
      ext w; simp [sub_eq_add_neg]
    rw [heq, leviMatrix_comp_add_right (fun w ↦ ‖w‖ ^ 2) (-z₀) z, leviMatrix_norm_sq]
  have h1 : ContDiffAt ℝ 2 Q z := ((contDiff_quadModel c p z₀ A).of_le (by simp)).contDiffAt
  have h2 : ContDiffAt ℝ 2 (ε • fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w - z₀‖ ^ 2) z :=
    (((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).const_smul ε).contDiffAt
  have hadd : (fun w ↦ Q w + ε * ‖w - z₀‖ ^ 2) =
      Q + ε • (fun w : EuclideanSpace ℂ (Fin n) ↦ ‖w - z₀‖ ^ 2) := by
    ext w; simp [smul_eq_mul]
  rw [hadd, leviMatrix_add h1 h2, leviMatrix_smul, hQ_const, hnorm_shift]

/-- If the Levi matrix of a quadratic model `Q` at `z₀` is positive semidefinite, then for every
`ε ≥ 0`, `z ↦ Q z + ε * ‖z - z₀‖ ^ 2` is globally plurisubharmonic on `ℂⁿ`, with constant
`complexHessianOp m` converging to `complexHessianOp m Q z₀` as `ε → 0`. -/
theorem isPlurisubharmonicOn_quad_add_mul_norm_sq (m : ℕ) (c : ℝ)
    (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (hQ_psd : (leviMatrix
      (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀).PosSemidef)
    {ε : ℝ} (hε : 0 ≤ ε) :
    IsPlurisubharmonicOn
      (fun w ↦ ((c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 + ε * ‖w - z₀‖ ^ 2 : ℝ) : EReal))
      univ ∧
    (∀ z : EuclideanSpace ℂ (Fin n),
      complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 + ε * ‖w - z₀‖ ^ 2) z =
        hermitianElemSymm m
          (leviMatrix (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ +
            (ε : ℂ) • 1)) := by
  let Q : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ Q w + ε * ‖w - z₀‖ ^ 2
  have hf_cd : ContDiff ℝ 2 f :=
    ((contDiff_quadModel c p z₀ A).of_le (by simp)).add
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  have hε_psd : ((ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]), fun v ↦ ?_⟩
    rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul]
    have hε_c : (0 : ℂ) ≤ (ε : ℂ) := Complex.le_def.mpr ⟨hε, rfl⟩
    have hv_nn : (0 : ℂ) ≤ star v ⬝ᵥ v := by
      nth_rw 2 [← Matrix.one_mulVec v]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp Matrix.PosSemidef.one).2 v
    exact mul_nonneg hε_c hv_nn
  have hL_psd : ∀ z : EuclideanSpace ℂ (Fin n), (leviMatrix f z).PosSemidef := fun z ↦ by
    rw [show leviMatrix f z = leviMatrix Q z₀ + (ε : ℂ) • 1 from
      leviMatrix_quad_add_mul_norm_sq c p z₀ hA_symm ε z]
    exact hQ_psd.add hε_psd
  refine ⟨(isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hf_cd.contDiffOn).2
    fun z _ v ↦ ?_, fun z ↦ ?_⟩
  · have hdot := dotProduct_leviMatrix_mulVec f z v.ofLp v.ofLp
    rw [show (WithLp.toLp 2 v.ofLp : EuclideanSpace ℂ (Fin n)) = v from rfl] at hdot
    rw [← hdot]
    exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hL_psd z)).2 v.ofLp)).1
  · rw [complexHessianOp_def, leviMatrix_quad_add_mul_norm_sq c p z₀ hA_symm ε z]

/-- Continuity limit of `complexHessianOp m` for positive quadratic perturbations
`z ↦ Q z + ε * ‖z - z₀‖ ^ 2` as `ε → 0`. -/
theorem tendsto_complexHessianOp_quad_add_mul_norm_sq (m : ℕ) (c : ℝ)
    (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (z : EuclideanSpace ℂ (Fin n)) :
    Tendsto (fun ε : ℝ ↦
      complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 + ε * ‖w - z₀‖ ^ 2) z)
      (𝓝 0)
      (𝓝 (complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀)) := by
  let Q : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2
  have heq : (fun ε : ℝ ↦ complexHessianOp m (fun w ↦ Q w + ε * ‖w - z₀‖ ^ 2) z) =
      fun ε : ℝ ↦ hermitianElemSymm m (leviMatrix Q z₀ + (ε : ℂ) • 1) := by
    ext ε; rw [complexHessianOp_def, leviMatrix_quad_add_mul_norm_sq c p z₀ hA_symm ε z]
  rw [heq, complexHessianOp_def]
  have hcont : Continuous (fun ε : ℝ ↦ hermitianElemSymm m (leviMatrix Q z₀ + (ε : ℂ) • 1)) :=
    (continuous_hermitianElemSymm m).comp
      (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
  simpa only [Complex.ofReal_zero, zero_smul, add_zero] using hcont.tendsto 0

/-- If `leviMatrix Q z₀ - (δ : ℂ) • 1` is positive semidefinite (`0 ≤ δ`), then for every
`ε ∈ Icc 0 δ`, `z ↦ Q z - ε * ‖z - z₀‖ ^ 2` is globally plurisubharmonic on `ℂⁿ`, with constant
`complexHessianOp m` converging to `complexHessianOp m Q z₀` as `ε → 0`. -/
theorem isPlurisubharmonicOn_quad_sub_mul_norm_sq (m : ℕ) (c : ℝ)
    (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    {δ ε : ℝ} (_hε0 : 0 ≤ ε) (hεδ : ε ≤ δ)
    (hQ_sub : (leviMatrix
      (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ - (δ : ℂ) • 1).PosSemidef) :
    IsPlurisubharmonicOn
      (fun w ↦ ((c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 - ε * ‖w - z₀‖ ^ 2 : ℝ) : EReal))
      univ ∧
    (∀ z : EuclideanSpace ℂ (Fin n),
      complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 - ε * ‖w - z₀‖ ^ 2) z =
        hermitianElemSymm m
          (leviMatrix (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀ -
            (ε : ℂ) • 1)) := by
  let Q : EuclideanSpace ℂ (Fin n) → ℝ :=
    fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2
  let f : EuclideanSpace ℂ (Fin n) → ℝ := fun w ↦ Q w - ε * ‖w - z₀‖ ^ 2
  have hf_cd : ContDiff ℝ 2 f :=
    ((contDiff_quadModel c p z₀ A).of_le (by simp)).sub
      (contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)))
  have hlevi_sub : ∀ z : EuclideanSpace ℂ (Fin n),
      leviMatrix f z = leviMatrix Q z₀ - (ε : ℂ) • 1 := fun z ↦ by
    have hf_eq : f = fun w ↦ Q w + (-ε) * ‖w - z₀‖ ^ 2 := by ext w; simp [f, sub_eq_add_neg]
    rw [hf_eq, leviMatrix_quad_add_mul_norm_sq c p z₀ hA_symm (-ε) z, Complex.ofReal_neg,
      neg_smul, sub_eq_add_neg]
  have hL_psd : ∀ z : EuclideanSpace ℂ (Fin n), (leviMatrix f z).PosSemidef := fun z ↦ by
    rw [hlevi_sub z]
    have hsplit : leviMatrix Q z₀ - (ε : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) =
        (leviMatrix Q z₀ - (δ : ℂ) • 1) + ((δ - ε : ℝ) : ℂ) • 1 := by
      push_cast; rw [sub_smul]; abel
    have hrem_psd : (((δ - ε : ℝ) : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ)).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint]), fun v ↦ ?_⟩
      rw [Matrix.smul_mulVec, dotProduct_smul, Matrix.one_mulVec, smul_eq_mul]
      have hnonneg : (0 : ℂ) ≤ ((δ - ε : ℝ) : ℂ) :=
        Complex.le_def.mpr ⟨sub_nonneg.mpr hεδ, rfl⟩
      have hv_nn : (0 : ℂ) ≤ star v ⬝ᵥ v := by
        nth_rw 2 [← Matrix.one_mulVec v]
        exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp Matrix.PosSemidef.one).2 v
      exact mul_nonneg hnonneg hv_nn
    rw [hsplit]
    exact hQ_sub.add hrem_psd
  refine ⟨(isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg isOpen_univ hf_cd.contDiffOn).2
    fun z _ v ↦ ?_, fun z ↦ ?_⟩
  · have hdot := dotProduct_leviMatrix_mulVec f z v.ofLp v.ofLp
    rw [show (WithLp.toLp 2 v.ofLp : EuclideanSpace ℂ (Fin n)) = v from rfl] at hdot
    rw [← hdot]
    exact (Complex.le_def.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (hL_psd z)).2 v.ofLp)).1
  · rw [complexHessianOp_def, hlevi_sub z]

/-- Continuity limit of `complexHessianOp m` for negative quadratic perturbations
`z ↦ Q z - ε * ‖z - z₀‖ ^ 2` as `ε → 0`. -/
theorem tendsto_complexHessianOp_quad_sub_mul_norm_sq (m : ℕ) (c : ℝ)
    (p z₀ : EuclideanSpace ℂ (Fin n))
    {A : EuclideanSpace ℂ (Fin n) →L[ℝ] EuclideanSpace ℂ (Fin n)} (hA_symm : A.IsSymmetric)
    (z : EuclideanSpace ℂ (Fin n)) :
    Tendsto (fun ε : ℝ ↦
      complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 - ε * ‖w - z₀‖ ^ 2) z)
      (𝓝 0)
      (𝓝 (complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2) z₀)) := by
  have heq : (fun ε : ℝ ↦
      complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 - ε * ‖w - z₀‖ ^ 2) z) =
      fun ε : ℝ ↦ complexHessianOp m
        (fun w ↦ c + ⟪p, w - z₀⟫_ℝ + ⟪A (w - z₀), w - z₀⟫_ℝ / 2 + (-ε) * ‖w - z₀‖ ^ 2) z := by
    ext ε; simp [sub_eq_add_neg]
  rw [heq]
  exact (tendsto_complexHessianOp_quad_add_mul_norm_sq m c p z₀ hA_symm z).comp
    (by simpa only [neg_zero] using (continuous_neg.tendsto (0 : ℝ)))

end TruncatedAndQuadraticModels

end Complex
