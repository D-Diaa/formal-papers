/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.LocalSchauder
import PaperLib.Analysis.PDE.Schauder.CoordinateSchauder
import TauCeti.Analysis.PDE.MaximumPrinciple.NonDivergence.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted Schauder Estimate and Global Maximum Principle

This file establishes the global a priori theory for second-order elliptic operators on the
Blaschke-weighted Banach spaces `WeightedC2Alpha D r₀` and `WeightedC0Alpha D r₀`:

1. **Generalized chart-elliptic operators** (`ChartEllipticOp`, `ChartEllipticOp.eval`,
   `ChartEllipticOp.convexComb`): packages uniform Blaschke-chart ellipticity and `C^{0,1/2}`
   coefficient bounds for both `linearOp (weightedPotential D v) p c` and convex combinations
   `(1 - t) L₀ + t L₁` along continuity-method paths.
2. **Weighted Schauder estimate and `WeightedC2Alpha` bootstrap**
   (`exists_weighted_schauder_const`): lifts the single-ball lower-order Schauder estimate of
   `LocalSchauder.lean` across Blaschke chart transitions to bound all `C^{2,1/2}` chart norms by
   `C * (M₀ + K_f)` with `C` depending only on the uniform chart coefficient parameters.
3. **Global maximum principle via the Blaschke exhaustion barrier**
   (`ChartEllipticOp.max_principle`): using `φ(x) = -log(-D.u₀ x)` (which diverges to `+∞` at
   `∂D.domain` while having uniformly bounded Blaschke gradient and Hessian), shows that for
   `c > 0` every bounded `C²` function satisfies `|η x| ≤ c⁻¹ * M_f` without boundary conditions.
4. **Full invertibility estimate for `linearOpCLM`** (`exists_weighted_a_priori_const`,
   `linearOpCLM_a_priori_estimate`, `linearOpCLM_injective`): combines Schauder + maximum
   principle to yield `‖η‖ ≤ C * ‖linearOpCLM D hr₀ v hv p c η‖` when `c > 0`.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology
open scoped ContDiff InnerProductSpace Matrix NNReal Gradient

namespace TauCeti

/-! ### Generalized chart-elliptic operators and weighted Schauder estimate -/

section ChartElliptic

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Uniformly chart-elliptic second-order linear operator data on `D.domain`, packaging both
`linearOp (weightedPotential D v) p c` and convex-combination operators `(1 - t) L₀ + t L₁` for
the method of continuity. -/
structure ChartEllipticOp (D : SmoothStrictlyConvexDomain n) (r₀ : D.ChartRadius) where
  /-- Principal symmetric positive-definite endomorphism field `A(x)` on `D.domain`. -/
  A : E → (E →L[ℝ] E)
  /-- Drift vector field `b(x)` on `D.domain`. -/
  b : E → E
  /-- Constant zeroth-order coefficient `c`. -/
  c : ℝ
  /-- Symmetry of `A(x)` on `D.domain`. -/
  symm : ∀ x ∈ D.domain, (A x).toLinearMap.IsSymmetric
  /-- Lower ellipticity constant in Blaschke chart coordinates. -/
  lam : ℝ
  /-- Upper ellipticity constant in Blaschke chart coordinates. -/
  Lam : ℝ
  /-- Operator-norm bound on the chart-pulled-back principal matrix. -/
  mA : ℝ
  /-- `C^{0,1/2}` Hölder bound on the chart-pulled-back principal matrix. -/
  kA : ℝ
  /-- Norm bound on the chart-pulled-back drift vector. -/
  mB : ℝ
  /-- `C^{0,1/2}` Hölder bound on the chart-pulled-back drift vector. -/
  kB : ℝ
  hlam : 0 < lam
  hLam : lam ≤ Lam
  hMA : 0 ≤ mA
  hKA : 0 ≤ kA
  hMb : 0 ≤ mB
  hKb : 0 ≤ kB
  /-- Uniform ellipticity, norm, and `C^{0,1/2}` bounds on every Blaschke chart `closedBall 0 r₀`.
  Here `Ac y = S₀⁻¹ A(T_{x₀} y) S₀⁻¹` and `bc y = S₀⁻¹ b(T_{x₀} y)`. -/
  chart_bounds : ∀ x₀ ∈ D.domain,
    let Sinv := Ring.inverse (D.chartInvSqrt x₀)
    let Ac : E → (E →L[ℝ] E) := fun y ↦ Sinv ∘L A (D.chartMap x₀ y) ∘L Sinv
    let bc : E → E := fun y ↦ Sinv (b (D.chartMap x₀ y))
    (∀ y ∈ closedBall (0 : E) r₀.val,
      (∀ w : E, lam * ‖w‖ ^ 2 ≤ ⟪Ac y w, w⟫_ℝ ∧ ⟪Ac y w, w⟫_ℝ ≤ Lam * ‖w‖ ^ 2) ∧
      ‖Ac y‖ ≤ mA ∧ ‖bc y‖ ≤ mB) ∧
    HolderOnWith kA.toNNReal weightedAlpha Ac (closedBall (0 : E) r₀.val) ∧
    HolderOnWith kB.toNNReal weightedAlpha bc (closedBall (0 : E) r₀.val)

/-- Pointwise evaluation of a `ChartEllipticOp` operator:
`L.eval η x = tr(A(x) D²η(x)) + ⟪b(x), ∇η(x)⟫ - c η(x)`. -/
def ChartEllipticOp.eval {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) (η : E → ℝ) (x : E) : ℝ :=
  LinearMap.trace ℝ E ((L.A x ∘L fderiv ℝ (∇ η) x).toLinearMap) +
    ⟪L.b x, ∇ η x⟫_ℝ - L.c * η x

@[simp]
lemma ChartEllipticOp.eval_zero {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) (x : E) : L.eval 0 x = 0 := by
  have h1 : ∇ (0 : E → ℝ) = 0 := by ext y; simp [gradient]
  simp [ChartEllipticOp.eval, h1]

/-- Chart pullback identity for `ChartEllipticOp.eval`. -/
lemma ChartEllipticOp.eval_chartMap {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) {η : E → ℝ} {x₀ y : E} (hx₀ : x₀ ∈ D.domain)
    (hη : ContDiffAt ℝ 2 η (D.chartMap x₀ y)) :
    L.eval η (D.chartMap x₀ y) =
      LinearMap.trace ℝ E
        (((Ring.inverse (D.chartInvSqrt x₀) ∘L L.A (D.chartMap x₀ y) ∘L
            Ring.inverse (D.chartInvSqrt x₀)) ∘L
          fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y).toLinearMap) +
      ⟪Ring.inverse (D.chartInvSqrt x₀) (L.b (D.chartMap x₀ y)),
        ∇ (η ∘ D.chartMap x₀) y⟫_ℝ - L.c * (η ∘ D.chartMap x₀) y := by
  set S := D.chartInvSqrt x₀
  set Sinv := Ring.inverse S
  set x := D.chartMap x₀ y
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hSU := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
  have hLS : Sinv ∘L S = ContinuousLinearMap.id ℝ E := Ring.inverse_mul_cancel S hSU
  have hRS : S ∘L Sinv = ContinuousLinearMap.id ℝ E := Ring.mul_inverse_cancel S hSU
  have hhess : fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y = S ∘L fderiv ℝ (∇ η) x ∘L S :=
    fderiv_gradient_comp_affine_apply hS hη
  have hgrad : ∇ (η ∘ D.chartMap x₀) y = S (∇ η x) :=
    gradient_comp_affine_apply hS (hη.differentiableAt (by norm_num))
  have htr : LinearMap.trace ℝ E
      (((Sinv ∘L L.A x ∘L Sinv) ∘L fderiv ℝ (∇ (η ∘ D.chartMap x₀)) y).toLinearMap) =
      LinearMap.trace ℝ E ((L.A x ∘L fderiv ℝ (∇ η) x).toLinearMap) := by
    rw [hhess]
    have hcomp : (Sinv ∘L L.A x ∘L Sinv) ∘L (S ∘L fderiv ℝ (∇ η) x ∘L S) =
        Sinv ∘L (L.A x ∘L fderiv ℝ (∇ η) x) ∘L S := by
      calc (Sinv ∘L L.A x ∘L Sinv) ∘L (S ∘L fderiv ℝ (∇ η) x ∘L S)
          = Sinv ∘L L.A x ∘L (Sinv ∘L S) ∘L fderiv ℝ (∇ η) x ∘L S := by
              simp only [ContinuousLinearMap.comp_assoc]
        _ = Sinv ∘L (L.A x ∘L fderiv ℝ (∇ η) x) ∘L S := by
            rw [hLS, ContinuousLinearMap.id_comp]; simp only [ContinuousLinearMap.comp_assoc]
    rw [hcomp]
    dsimp only [Sinv]
    exact trace_conj_ringInverse hSU
  have hdr : ⟪Sinv (L.b x), ∇ (η ∘ D.chartMap x₀) y⟫_ℝ = ⟪L.b x, ∇ η x⟫_ℝ := by
    rw [hgrad]
    have hs := hS (Sinv (L.b x)) (∇ η x)
    change ⟪S (Sinv (L.b x)), ∇ η x⟫_ℝ = ⟪Sinv (L.b x), S (∇ η x)⟫_ℝ at hs
    rw [← hs]
    have hR : S (Sinv (L.b x)) = L.b x := by
      simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hRS (L.b x)
    rw [hR]
  rw [ChartEllipticOp.eval, htr, hdr]
  rfl

/-- Convex combination `(1 - t) L₀ + t L₁` of two `ChartEllipticOp` operators with the same
mass coefficient `c`, with uniform constants independent of `t ∈ [0, 1]`. -/
def ChartEllipticOp.convexComb {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L₀ L₁ : ChartEllipticOp D r₀) (_hc : L₀.c = L₁.c) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ChartEllipticOp D r₀ where
  A x := (1 - t) • L₀.A x + t • L₁.A x
  b x := (1 - t) • L₀.b x + t • L₁.b x
  c := L₀.c
  symm := fun x hx v w ↦ by
    simp only [ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
      LinearMap.add_apply, LinearMap.smul_apply, inner_add_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [L₀.symm x hx v w, L₁.symm x hx v w]
  lam := min L₀.lam L₁.lam
  Lam := max L₀.Lam L₁.Lam
  mA := max L₀.mA L₁.mA
  kA := max L₀.kA L₁.kA
  mB := max L₀.mB L₁.mB
  kB := max L₀.kB L₁.kB
  hlam := lt_min L₀.hlam L₁.hlam
  hLam := (min_le_left _ _).trans (L₀.hLam.trans (le_max_left _ _))
  hMA := L₀.hMA.trans (le_max_left _ _)
  hKA := L₀.hKA.trans (le_max_left _ _)
  hMb := L₀.hMb.trans (le_max_left _ _)
  hKb := L₀.hKb.trans (le_max_left _ _)
  chart_bounds x₀ hx₀ := by
    have h0 := L₀.chart_bounds x₀ hx₀
    have h1 := L₁.chart_bounds x₀ hx₀
    set Sinv := Ring.inverse (D.chartInvSqrt x₀)
    have hAc : ∀ y,
        Sinv ∘L ((1 - t) • L₀.A (D.chartMap x₀ y) + t • L₁.A (D.chartMap x₀ y)) ∘L Sinv =
        (1 - t) • (Sinv ∘L L₀.A (D.chartMap x₀ y) ∘L Sinv) +
        t • (Sinv ∘L L₁.A (D.chartMap x₀ y) ∘L Sinv) := fun y ↦ by
      refine ContinuousLinearMap.ext fun w ↦ ?_
      simp [ContinuousLinearMap.comp_apply]
    have hbc : ∀ y, Sinv ((1 - t) • L₀.b (D.chartMap x₀ y) + t • L₁.b (D.chartMap x₀ y)) =
        (1 - t) • Sinv (L₀.b (D.chartMap x₀ y)) + t • Sinv (L₁.b (D.chartMap x₀ y)) := fun y ↦ by
      simp [map_add, map_smul]
    have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
    have hcvx_A : ∀ (a b : E →L[ℝ] E),
        ‖(1 - t) • a + t • b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := fun a b ↦ by
      calc ‖(1 - t) • a + t • b‖
          ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
        _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    have hcvx_b : ∀ (a b : E),
        ‖(1 - t) • a + t • b‖ ≤ (1 - t) * ‖a‖ + t * ‖b‖ := fun a b ↦ by
      calc ‖(1 - t) • a + t • b‖
          ≤ ‖(1 - t) • a‖ + ‖t • b‖ := norm_add_le _ _
        _ = (1 - t) * ‖a‖ + t * ‖b‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg h1t, Real.norm_of_nonneg ht0]
    refine ⟨fun y hy ↦ ⟨fun w ↦ ?_, ?_, ?_⟩, ?_, ?_⟩
    · dsimp only
      rw [hAc y]
      simp only [add_apply, smul_apply, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      have hl0 := ((h0.1 y hy).1 w).1
      have hu0 := ((h0.1 y hy).1 w).2
      have hl1 := ((h1.1 y hy).1 w).1
      have hu1 := ((h1.1 y hy).1 w).2
      have hm0 : min L₀.lam L₁.lam * ‖w‖ ^ 2 ≤ L₀.lam * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
      have hm1 : min L₀.lam L₁.lam * ‖w‖ ^ 2 ≤ L₁.lam * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _)
      have hM0 : L₀.Lam * ‖w‖ ^ 2 ≤ max L₀.Lam L₁.Lam * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
      have hM1 : L₁.Lam * ‖w‖ ^ 2 ≤ max L₀.Lam L₁.Lam * ‖w‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
      constructor <;> nlinarith
    · dsimp only
      rw [hAc y]
      have hA0 := (h0.1 y hy).2.1.trans (le_max_left L₀.mA L₁.mA)
      have hA1 := (h1.1 y hy).2.1.trans (le_max_right L₀.mA L₁.mA)
      have hn := hcvx_A (Sinv ∘L L₀.A (D.chartMap x₀ y) ∘L Sinv)
        (Sinv ∘L L₁.A (D.chartMap x₀ y) ∘L Sinv)
      nlinarith
    · dsimp only
      rw [hbc y]
      have hb0 := (h0.1 y hy).2.2.trans (le_max_left L₀.mB L₁.mB)
      have hb1 := (h1.1 y hy).2.2.trans (le_max_right L₀.mB L₁.mB)
      have hn := hcvx_b (Sinv (L₀.b (D.chartMap x₀ y))) (Sinv (L₁.b (D.chartMap x₀ y)))
      nlinarith
    · rw [holderOnWith_iff_dist_le]
      intro y₁ hy₁ y₂ hy₂
      rw [Real.coe_toNNReal _ (L₀.hKA.trans (le_max_left _ _)), dist_eq_norm, hAc y₁, hAc y₂]
      have d0 := h0.2.1.dist_le hy₁ hy₂
      have d1 := h1.2.1.dist_le hy₁ hy₂
      rw [Real.coe_toNNReal _ L₀.hKA, dist_eq_norm] at d0
      rw [Real.coe_toNNReal _ L₁.hKA, dist_eq_norm] at d1
      have hsub : ((1 - t) • (Sinv ∘L L₀.A (D.chartMap x₀ y₁) ∘L Sinv) +
            t • (Sinv ∘L L₁.A (D.chartMap x₀ y₁) ∘L Sinv)) -
          ((1 - t) • (Sinv ∘L L₀.A (D.chartMap x₀ y₂) ∘L Sinv) +
            t • (Sinv ∘L L₁.A (D.chartMap x₀ y₂) ∘L Sinv)) =
          (1 - t) • (Sinv ∘L L₀.A (D.chartMap x₀ y₁) ∘L Sinv -
            Sinv ∘L L₀.A (D.chartMap x₀ y₂) ∘L Sinv) +
          t • (Sinv ∘L L₁.A (D.chartMap x₀ y₁) ∘L Sinv -
            Sinv ∘L L₁.A (D.chartMap x₀ y₂) ∘L Sinv) := by
        simp only [smul_sub]; abel
      rw [hsub]
      have hnorm := hcvx_A
        (Sinv ∘L L₀.A (D.chartMap x₀ y₁) ∘L Sinv - Sinv ∘L L₀.A (D.chartMap x₀ y₂) ∘L Sinv)
        (Sinv ∘L L₁.A (D.chartMap x₀ y₁) ∘L Sinv - Sinv ∘L L₁.A (D.chartMap x₀ y₂) ∘L Sinv)
      have hle0 : L₀.kA * dist y₁ y₂ ^ (weightedAlpha : ℝ) ≤
          max L₀.kA L₁.kA * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hle1 : L₁.kA * dist y₁ y₂ ^ (weightedAlpha : ℝ) ≤
          max L₀.kA L₁.kA * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      nlinarith
    · rw [holderOnWith_iff_dist_le]
      intro y₁ hy₁ y₂ hy₂
      rw [Real.coe_toNNReal _ (L₀.hKb.trans (le_max_left _ _)), dist_eq_norm, hbc y₁, hbc y₂]
      have d0 := h0.2.2.dist_le hy₁ hy₂
      have d1 := h1.2.2.dist_le hy₁ hy₂
      rw [Real.coe_toNNReal _ L₀.hKb, dist_eq_norm] at d0
      rw [Real.coe_toNNReal _ L₁.hKb, dist_eq_norm] at d1
      have hsub : ((1 - t) • Sinv (L₀.b (D.chartMap x₀ y₁)) +
            t • Sinv (L₁.b (D.chartMap x₀ y₁))) -
          ((1 - t) • Sinv (L₀.b (D.chartMap x₀ y₂)) +
            t • Sinv (L₁.b (D.chartMap x₀ y₂))) =
          (1 - t) • (Sinv (L₀.b (D.chartMap x₀ y₁)) - Sinv (L₀.b (D.chartMap x₀ y₂))) +
          t • (Sinv (L₁.b (D.chartMap x₀ y₁)) - Sinv (L₁.b (D.chartMap x₀ y₂))) := by
        simp only [smul_sub]; abel
      rw [hsub]
      have hnorm := hcvx_b
        (Sinv (L₀.b (D.chartMap x₀ y₁)) - Sinv (L₀.b (D.chartMap x₀ y₂)))
        (Sinv (L₁.b (D.chartMap x₀ y₁)) - Sinv (L₁.b (D.chartMap x₀ y₂)))
      have hle0 : L₀.kB * dist y₁ y₂ ^ (weightedAlpha : ℝ) ≤
          max L₀.kB L₁.kB * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have hle1 : L₁.kB * dist y₁ y₂ ^ (weightedAlpha : ℝ) ≤
          max L₀.kB L₁.kB * dist y₁ y₂ ^ (weightedAlpha : ℝ) :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
      nlinarith

@[simp]
lemma ChartEllipticOp.eval_convexComb {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L₀ L₁ : ChartEllipticOp D r₀) (hc : L₀.c = L₁.c) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (η : E → ℝ) (x : E) :
    (L₀.convexComb L₁ hc ht0 ht1).eval η x = (1 - t) * L₀.eval η x + t * L₁.eval η x := by
  simp only [ChartEllipticOp.eval, ChartEllipticOp.convexComb,
    ContinuousLinearMap.add_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.toLinearMap_add, ContinuousLinearMap.toLinearMap_smul,
    map_add, map_smul, smul_eq_mul, inner_add_left, inner_smul_left, RCLike.conj_to_real, ← hc]
  ring

open PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification in
private theorem exists_weighted_schauder_const_succ {m : ℕ}
    (D : SmoothStrictlyConvexDomain (m + 1)) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (lam Lam mA kA mB kB c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ChartEllipticOp D r₀),
        L.lam = lam → L.Lam = Lam → L.mA = mA → L.kA = kA → L.mB = mB → L.kB = kB →
        L.c = c →
        ∀ {η : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {M₀ K_f : ℝ}, 0 ≤ M₀ → 0 ≤ K_f →
          ContDiffOn ℝ 2 η D.domain →
          (∀ x ∈ D.domain, |η x| ≤ M₀) →
          (∀ x₀ ∈ D.domain, ∀ ρ < r₀.val, ∃ V : ℝ≥0,
            HolderOnWith V weightedAlpha (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))
              (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ)) →
          (∀ x₀ ∈ D.domain,
            HolderOnWith K_f.toNNReal weightedAlpha (fun y ↦ L.eval η (D.chartMap x₀ y))
              (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀.val)) →
          ∀ x₀ ∈ D.domain,
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀.val,
              |η (D.chartMap x₀ y)| ≤ C * (M₀ + K_f)) ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀.val,
              ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖ ≤ C * (M₀ + K_f)) ∧
            (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀.val,
              ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖ ≤ C * (M₀ + K_f)) ∧
            HolderOnWith (C * (M₀ + K_f)).toNNReal weightedAlpha
              (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))
              (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀.val) := by
  obtain ⟨C_loc, hCloc, hLoc⟩ :=
    PaperLib.PDE.Schauder.exists_holderOnWith_iteratedFDeriv_two_closedBall_innerDrift (m := m)
      weightedAlpha_pos weightedAlpha_lt_one
      (r := r₀.val / 2) (half_pos r₀.pos) lam (max Lam mA) kA.toNNReal mB.toNNReal
      kB.toNNReal c
  set c1 : ℝ := Real.sqrt 2 * (4 / r₀.val + C_loc * (r₀.val / 4) ^ (3 / 2 : ℝ))
  set c2 : ℝ := 2 * (32 / r₀.val ^ 2 + 3 * C_loc * (r₀.val / 4) ^ (1 / 2 : ℝ))
  set cH : ℝ := 2 * (2 : ℝ) ^ (1 / 4 : ℝ) * C_loc +
    2 * c2 * (r₀.val / (2 * Real.sqrt 2)) ^ (-(1 / 2 : ℝ))
  set C_tot : ℝ := max 1 (max c1 (max c2 cH))
  refine ⟨C_tot, by positivity, ?_⟩
  intro L hlam hLam hMA hKA hMb hKb hc η M₀ K_f hM₀ hKf hη hη0 hV hKf_bd
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀.val ⊆
      closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hHalf : ∀ x₁ ∈ D.domain,
      HolderOnWith (C_loc * (M₀ + K_f)).toNNReal weightedAlpha
        (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁))
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r₀.val / 2)) := by
    intro x₁ hx₁
    have hcb := L.chart_bounds x₁ hx₁
    set Sinv := Ring.inverse (D.chartInvSqrt x₁)
    set Ac : EuclideanSpace ℝ (Fin (m + 1)) →
        (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1))) :=
      fun y ↦ Sinv ∘L L.A (D.chartMap x₁ y) ∘L Sinv
    set bc : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)) :=
      fun y ↦ Sinv (L.b (D.chartMap x₁ y))
    have h2r : 2 * (r₀.val / 2) = r₀.val := by ring
    have hBsub : ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2)) ⊆
        closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r₀.val := by
      rw [h2r]; exact ball_subset_closedBall
    have hEll : PDE.UniformlyEllipticOn
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2)))
        (fun y ↦ PaperLib.PDE.Schauder.operatorMatrix (Ac y)) lam (max Lam mA) :=
      PaperLib.PDE.Schauder.uniformlyEllipticOn_operatorMatrix (hlam ▸ L.hlam)
        ((hlam ▸ hLam ▸ L.hLam).trans (le_max_left _ _))
        fun y hy ↦ ⟨fun w ↦ hlam ▸ ((hcb.1 y (hBsub hy)).1 w).1,
          (hMA ▸ (hcb.1 y (hBsub hy)).2.1).trans (le_max_right _ _)⟩
    have hKa : ∀ i j, HolderOnWith kA.toNNReal weightedAlpha
        (fun y ↦ PaperLib.PDE.Schauder.operatorMatrix (Ac y) i j)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2))) := fun i j ↦
      (PaperLib.PDE.Schauder.holderOnWith_operatorMatrix_entry
        (hKA ▸ hcb.2.1) i j).mono hBsub
    have hbM : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2)),
        ‖bc y‖ ≤ mB.toNNReal := fun y hy ↦ by
      rw [Real.coe_toNNReal _ (hMb ▸ L.hMb)]
      exact hMb ▸ (hcb.1 y (hBsub hy)).2.2
    have hbH : HolderOnWith kB.toNNReal weightedAlpha bc
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2))) :=
      (hKb ▸ hcb.2.2).mono hBsub
    have hcd : ContDiffOn ℝ 2 (η ∘ D.chartMap x₁)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2))) :=
      hη.comp ((D.contDiff_chartMap x₁).of_le (by simp)).contDiffOn fun y hy ↦
        r₀.mapsTo x₁ hx₁ (hsub (hBsub hy))
    have hMu : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2)),
        |(η ∘ D.chartMap x₁) y| ≤ M₀.toNNReal := fun y hy ↦ by
      rw [Real.coe_toNNReal _ hM₀]
      exact hη0 _ (r₀.mapsTo x₁ hx₁ (hsub (hBsub hy)))
    have hV' : ∀ ρ < 2 * (r₀.val / 2), ∃ V : ℝ≥0,
        HolderOnWith V weightedAlpha (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₁))
          (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) := fun ρ hρ ↦
      hV x₁ hx₁ ρ (h2r ▸ hρ)
    have hS₁ := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁)
      (D.posDef_blaschkeMetric hx₁)
    have hS₁U := isUnit_of_forall_inner_pos
      (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₁) (D.posDef_blaschkeMetric hx₁))
    have hSinv_sym := isSymmetric_ringInverse hS₁ hS₁U
    have hOp_eq : ∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2)),
        ∑ i, ∑ j, PaperLib.PDE.Schauder.operatorMatrix (Ac y) i j •
            fderiv ℝ (fderiv ℝ (η ∘ D.chartMap x₁)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ⟪bc y, ∇ (η ∘ D.chartMap x₁) y⟫_ℝ - c * (η ∘ D.chartMap x₁) y =
        L.eval η (D.chartMap x₁ y) := fun y hy ↦ by
      have hx : D.chartMap x₁ y ∈ D.domain := r₀.mapsTo x₁ hx₁ (hsub (hBsub hy))
      have hη_at : ContDiffAt ℝ 2 η (D.chartMap x₁ y) :=
        hη.contDiffAt (D.isOpen_domain.mem_nhds hx)
      have hch_at : ContDiffAt ℝ 2 (η ∘ D.chartMap x₁) y :=
        hη_at.comp y ((D.contDiff_chartMap x₁).of_le (by simp)).contDiffAt
      have hAc_sym : (Ac y).toLinearMap.IsSymmetric :=
        isSymmetric_conj_symmetric hSinv_sym (L.symm _ hx)
      rw [L.eval_chartMap hx₁ hη_at,
        PaperLib.PDE.Schauder.trace_comp_fderiv_gradient_eq_sum hAc_sym hch_at, hc]
    have hOp : HolderOnWith K_f.toNNReal weightedAlpha
        (fun y ↦ ∑ i, ∑ j, PaperLib.PDE.Schauder.operatorMatrix (Ac y) i j •
            fderiv ℝ (fderiv ℝ (η ∘ D.chartMap x₁)) y
              (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
          ⟪bc y, ∇ (η ∘ D.chartMap x₁) y⟫_ℝ - c * (η ∘ D.chartMap x₁) y)
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (2 * (r₀.val / 2))) := by
      rw [holderOnWith_iff_dist_le]
      intro y₁ hy₁ y₂ hy₂
      rw [hOp_eq y₁ hy₁, hOp_eq y₂ hy₂]
      exact (hKf_bd x₁ hx₁).dist_le (hBsub hy₁) (hBsub hy₂)
    have hres := hLoc hEll hKa hbM hbH hcd hMu hV' hOp
    have hcoe : (C_loc * ((M₀.toNNReal : ℝ) + (K_f.toNNReal : ℝ))).toNNReal =
        (C_loc * (M₀ + K_f)).toNNReal := by
      rw [Real.coe_toNNReal _ hM₀, Real.coe_toNNReal _ hKf]
    rwa [hcoe] at hres
  have hLift := chartC2Alpha_bounds_of_halfBall_holder D hr₀ hη hM₀ (by positivity) hη0 hHalf
  have hr₀_pos : 0 < r₀.val := r₀.pos
  intro x₀ hx₀
  obtain ⟨h1, h2, hH⟩ := hLift x₀ hx₀
  have hc1_le : Real.sqrt 2 * (4 * M₀ / r₀.val +
      (C_loc * (M₀ + K_f)) * (r₀.val / 4) ^ (3 / 2 : ℝ)) ≤ c1 * (M₀ + K_f) := by
    have h4 : 4 * M₀ / r₀.val ≤ 4 / r₀.val * (M₀ + K_f) := by
      have : 0 ≤ 4 / r₀.val := by positivity
      nlinarith [div_mul_eq_mul_div (4 : ℝ) r₀.val M₀]
    dsimp only [c1]
    have hs : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hp : 0 ≤ (r₀.val / 4) ^ (3 / 2 : ℝ) := by positivity
    nlinarith
  have hc2_le : 2 * (32 * M₀ / r₀.val ^ 2 +
      3 * (C_loc * (M₀ + K_f)) * (r₀.val / 4) ^ (1 / 2 : ℝ)) ≤ c2 * (M₀ + K_f) := by
    have h32 : 32 * M₀ / r₀.val ^ 2 ≤ 32 / r₀.val ^ 2 * (M₀ + K_f) := by
      have : 0 ≤ 32 / r₀.val ^ 2 := by positivity
      nlinarith [div_mul_eq_mul_div (32 : ℝ) (r₀.val ^ 2) M₀]
    dsimp only [c2]
    have hp : 0 ≤ (r₀.val / 4) ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  have hcH_le : 2 * (2 : ℝ) ^ (1 / 4 : ℝ) * (C_loc * (M₀ + K_f)) +
      2 * (2 * (32 * M₀ / r₀.val ^ 2 +
        3 * (C_loc * (M₀ + K_f)) * (r₀.val / 4) ^ (1 / 2 : ℝ))) *
        (r₀.val / (2 * Real.sqrt 2)) ^ (-(1 / 2 : ℝ)) ≤ cH * (M₀ + K_f) := by
    have hδp : 0 ≤ (r₀.val / (2 * Real.sqrt 2)) ^ (-(1 / 2 : ℝ)) := by positivity
    have := mul_le_mul_of_nonneg_right hc2_le (by positivity :
      0 ≤ 2 * (r₀.val / (2 * Real.sqrt 2)) ^ (-(1 / 2 : ℝ)))
    dsimp only [cH]
    linarith
  have hC1 : c1 ≤ C_tot := (le_max_left _ _).trans (le_max_right _ _)
  have hC2 : c2 ≤ C_tot := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  have hCH : cH ≤ C_tot := ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
  refine ⟨fun y hy ↦ (hη0 _ (r₀.mapsTo x₀ hx₀ (hsub hy))).trans (by
      have h1C : (1 : ℝ) ≤ C_tot := le_max_left _ _
      nlinarith),
    fun y hy ↦ (h1 y hy).trans (hc1_le.trans (mul_le_mul_of_nonneg_right hC1 (by positivity))),
    fun y hy ↦ (h2 y hy).trans (hc2_le.trans (mul_le_mul_of_nonneg_right hC2 (by positivity))),
    hH.mono_const (Real.toNNReal_le_toNNReal
      (hcH_le.trans (mul_le_mul_of_nonneg_right hCH (by positivity))))⟩

/-- **Uniform weighted Schauder estimate and `WeightedC2Alpha` bootstrap.**
Given uniform chart ellipticity/Hölder parameters `(lam, Lam, mA, kA, mB, kB, c)`, there exists
`C ≥ 0` depending ONLY on `(n, r₀, lam, Lam, mA, kA, mB, kB, |c|)` such that for ANY
`L : ChartEllipticOp D r₀` with those constants and ANY `C²` function `η` on `D.domain` whose
Hessian is locally `1/2`-Hölder on `D.domain`, with `|η| ≤ M₀` on `D.domain` and
`[L.eval η ∘ T_{x₀}]_{1/2} ≤ K_f` on every `closedBall 0 r₀.val`, all four `C^{2,1/2}` chart
seminorms of `η` on every `closedBall 0 r₀.val` are bounded by `C * (M₀ + K_f)`. -/
theorem exists_weighted_schauder_const (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (lam Lam mA kA mB kB c : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (L : ChartEllipticOp D r₀),
        L.lam = lam → L.Lam = Lam → L.mA = mA → L.kA = kA → L.mB = mB → L.kB = kB →
        L.c = c →
        ∀ {η : E → ℝ} {M₀ K_f : ℝ}, 0 ≤ M₀ → 0 ≤ K_f →
          ContDiffOn ℝ 2 η D.domain →
          (∀ x ∈ D.domain, |η x| ≤ M₀) →
          (∀ x₀ ∈ D.domain, ∀ ρ < r₀.val, ∃ V : ℝ≥0,
            HolderOnWith V weightedAlpha (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))
              (closedBall (0 : E) ρ)) →
          (∀ x₀ ∈ D.domain,
            HolderOnWith K_f.toNNReal weightedAlpha (fun y ↦ L.eval η (D.chartMap x₀ y))
              (closedBall (0 : E) r₀.val)) →
          ∀ x₀ ∈ D.domain,
            (∀ y ∈ closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)| ≤ C * (M₀ + K_f)) ∧
            (∀ y ∈ closedBall (0 : E) r₀.val,
              ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖ ≤ C * (M₀ + K_f)) ∧
            (∀ y ∈ closedBall (0 : E) r₀.val,
              ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖ ≤ C * (M₀ + K_f)) ∧
            HolderOnWith (C * (M₀ + K_f)).toNNReal weightedAlpha
              (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀)) (closedBall (0 : E) r₀.val) :=
  match n, D, r₀, hr₀ with
  | 0, D, r₀, _ => by
      refine ⟨1, zero_le_one, fun L _ _ _ _ _ _ _ η M₀ K_f hM₀ hKf _ hη0 _ _ x₀ hx₀ ↦ ?_⟩
      have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 0)) r₀.val ⊆
          closedBall (0 : EuclideanSpace ℝ (Fin 0)) (2 * r₀.val) :=
        closedBall_subset_closedBall (by linarith [r₀.pos])
      refine ⟨fun y hy ↦ by linarith [hη0 _ (r₀.mapsTo x₀ hx₀ (hsub hy))],
        fun y _ ↦ ?_, fun y _ ↦ ?_, ?_⟩
      · have : fderiv ℝ (η ∘ D.chartMap x₀) y = 0 := by ext w; simp [Subsingleton.elim w 0]
        rw [this, norm_zero]; positivity
      · have : iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y = 0 := by
          ext v
          have hv : v = 0 := Subsingleton.elim v 0
          rw [hv]; simp
        rw [this, norm_zero]; positivity
      · rw [holderOnWith_iff_dist_le]
        intro y₁ _ y₂ _
        have hy : y₁ = y₂ := Subsingleton.elim y₁ y₂
        rw [hy, dist_self]; positivity
  | m + 1, D, _, hr₀ =>
      exists_weighted_schauder_const_succ D hr₀ lam Lam mA kA mB kB c

end ChartElliptic

/-! ### Global maximum principle via the Blaschke exhaustion barrier -/

section MaximumPrinciple

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private def exhaustionBarrier (D : SmoothStrictlyConvexDomain n) (x : E) : ℝ :=
  -Real.log (-D.u₀ x)

private lemma exhaustionBarrier_chart_bounds (D : SmoothStrictlyConvexDomain n)
    {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    ContDiffAt ℝ 2 (exhaustionBarrier D) x₀ ∧
    ‖∇ (exhaustionBarrier D ∘ D.chartMap x₀) 0‖ ≤ Real.sqrt 2 ∧
    ‖fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap x₀)) 0‖ ≤ 4 := by
  have h0mem : (0 : E) ∈ closedBall (0 : E) (2 * r₀.val) :=
    mem_closedBall_self (by linarith [r₀.pos])
  have hopen : IsOpen (D.chartMap x₀ ⁻¹' D.domain) :=
    D.isOpen_domain.preimage (D.contDiff_chartMap x₀).continuous
  have h0U : (0 : E) ∈ D.chartMap x₀ ⁻¹' D.domain := by simpa [D.chartMap_zero] using hx₀
  have hcd : ContDiffAt ℝ 2 (exhaustionBarrier D) x₀ := by
    have hu : ContDiffAt ℝ 2 (fun z ↦ -D.u₀ z) x₀ :=
      ((D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hx₀)).of_le (by simp)).neg
    exact (hu.log (D.neg_u₀_pos_of_mem hx₀).ne').neg
  have hgrad_eq : ∇ (exhaustionBarrier D ∘ D.chartMap x₀) =ᶠ[𝓝 (0 : E)]
      fun y ↦ -chartLogGrad₀ D x₀ y := by
    filter_upwards [hopen.mem_nhds h0U] with y _
    change ∇ (fun z ↦ -Real.log (-D.u₀ (D.chartMap x₀ z))) y =
      -∇ (fun z ↦ Real.log (-D.u₀ (D.chartMap x₀ z))) y
    simp only [gradient, fderiv_fun_neg, map_neg]
  have h0g : ∇ (exhaustionBarrier D ∘ D.chartMap x₀) 0 = -chartLogGrad₀ D x₀ 0 :=
    hgrad_eq.self_of_nhds
  have h0h : fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap x₀)) 0 =
      -fderiv ℝ (chartLogGrad₀ D x₀) 0 := by
    rw [hgrad_eq.fderiv_eq, fderiv_fun_neg]
  refine ⟨hcd, ?_, ?_⟩
  · rw [h0g, norm_neg]
    exact norm_chartLogGrad₀_le D hr₀ hx₀ h0mem
  · rw [h0h, norm_neg]
    exact norm_fderiv_chartLogGrad₀_le D hr₀ hx₀ h0mem

/-- **Global maximum principle on `D.domain` for `ChartEllipticOp` with `L.c > 0`.**
Using the Blaschke exhaustion barrier `φ(x) = -log(-D.u₀ x)`, every bounded `C²` function `η`
on `D.domain` satisfies `|η x| ≤ L.c⁻¹ * M_f` whenever `|L.eval η| ≤ M_f` on `D.domain`, with no
boundary condition required on `η`. -/
theorem ChartEllipticOp.max_principle {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (L : ChartEllipticOp D r₀) (hc : 0 < L.c)
    {η : E → ℝ} (hη : ContDiffOn ℝ 2 η D.domain)
    {M_η M_f : ℝ} (hM_η : ∀ x ∈ D.domain, |η x| ≤ M_η) (hM_f : ∀ x ∈ D.domain, |L.eval η x| ≤ M_f)
    {x : E} (hx : x ∈ D.domain) :
    |η x| ≤ L.c⁻¹ * M_f := by
  have hMf_nn : 0 ≤ M_f := (abs_nonneg _).trans (hM_f x hx)
  set B_φ : ℝ := 4 * (n : ℝ) * L.mA + Real.sqrt 2 * L.mB
  have hBφ_nn : 0 ≤ B_φ := by have := L.hMA; have := L.hMb; positivity
  have hKcl : IsCompact (closure D.domain) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_closure D.bounded.closure
  obtain ⟨M_ρ, hMρ_pos, hMρ⟩ : ∃ M_ρ : ℝ, 0 < M_ρ ∧ ∀ z ∈ D.domain, -D.ρ z ≤ M_ρ := by
    obtain ⟨z₀, _, hz₀⟩ := hKcl.exists_isMaxOn (D.nonempty.mono subset_closure)
      D.smooth.continuous.neg.continuousOn
    refine ⟨max (-D.ρ z₀) 1, by positivity, fun z hz ↦ ?_⟩
    exact (hz₀ (subset_closure hz)).trans (le_max_left _ _)
  set C_sh : ℝ := 1 + Real.log (Real.sqrt M_ρ) + B_φ / L.c
  set ψ : E → ℝ := fun z ↦ exhaustionBarrier D z + C_sh
  have hneg_u₀_sq : ∀ z, -D.u₀ z = Real.sqrt (-D.ρ z) := fun z ↦ by
    change -(-Real.sqrt (-D.ρ z)) = Real.sqrt (-D.ρ z); ring
  have hψ_ge : ∀ z ∈ D.domain, 1 + B_φ / L.c ≤ ψ z := fun z hz ↦ by
    have hsq : -D.u₀ z ≤ Real.sqrt M_ρ := by
      rw [hneg_u₀_sq]; exact Real.sqrt_le_sqrt (hMρ z hz)
    have hlog : Real.log (-D.u₀ z) ≤ Real.log (Real.sqrt M_ρ) :=
      Real.log_le_log (D.neg_u₀_pos_of_mem hz) hsq
    dsimp only [ψ, exhaustionBarrier, C_sh]
    linarith
  have hψ_L_nonpos : ∀ z ∈ D.domain, L.eval ψ z ≤ 0 := fun z hz ↦ by
    obtain ⟨hcd_φ, hg_φ, hh_φ⟩ := exhaustionBarrier_chart_bounds D hr₀ hz
    have hcb := L.chart_bounds z hz
    have h0mem : (0 : E) ∈ closedBall (0 : E) r₀.val := mem_closedBall_self r₀.pos.le
    have hcd_ψ : ContDiffAt ℝ 2 ψ (D.chartMap z 0) := by
      rw [D.chartMap_zero]; exact hcd_φ.add contDiffAt_const
    have hev := L.eval_chartMap hz hcd_ψ
    rw [D.chartMap_zero] at hev
    rw [hev]
    have hconst_g : ∇ (ψ ∘ D.chartMap z) = ∇ (exhaustionBarrier D ∘ D.chartMap z) := by
      ext y; simp [ψ, Function.comp_def, gradient, fderiv_add_const]
    rw [hconst_g]
    set Ac := Ring.inverse (D.chartInvSqrt z) ∘L L.A z ∘L Ring.inverse (D.chartInvSqrt z)
    set bc := Ring.inverse (D.chartInvSqrt z) (L.b z)
    have hAc_n : ‖Ac‖ ≤ L.mA := by simpa [D.chartMap_zero] using (hcb.1 0 h0mem).2.1
    have hbc_n : ‖bc‖ ≤ L.mB := by simpa [D.chartMap_zero] using (hcb.1 0 h0mem).2.2
    have htr_le : |LinearMap.trace ℝ E ((Ac ∘L
        fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap z)) 0).toLinearMap)| ≤
        4 * (n : ℝ) * L.mA := by
      rw [trace_toLinearMap_eq_coordMatrix_trace, Matrix.trace]
      simp only [Matrix.diag_apply]
      calc |∑ i : Fin n, coordMatrix (Ac ∘L
              fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap z)) 0) i i|
          ≤ ∑ i : Fin n, |coordMatrix (Ac ∘L
              fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap z)) 0) i i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin n, L.mA * 4 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [coordMatrix_apply]
            set ei : E := EuclideanSpace.single i (1 : ℝ)
            have h1 : ‖ei‖ = 1 := by
              have hsq : ‖ei‖ ^ 2 = 1 := by
                dsimp only [ei]
                rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_single_right]; simp
              nlinarith [norm_nonneg ei]
            calc |⟪(Ac ∘L fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap z)) 0) ei, ei⟫_ℝ|
                ≤ ‖(Ac ∘L fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap z)) 0) ei‖ * ‖ei‖ :=
                  abs_real_inner_le_norm _ _
              _ ≤ (‖Ac ∘L fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap z)) 0‖ * ‖ei‖) * ‖ei‖ := by
                  gcongr; exact ContinuousLinearMap.le_opNorm _ _
              _ ≤ ‖Ac‖ * ‖fderiv ℝ (∇ (exhaustionBarrier D ∘ D.chartMap z)) 0‖ := by
                  rw [h1, mul_one, mul_one]; exact ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ L.mA * 4 := mul_le_mul hAc_n hh_φ (norm_nonneg _) L.hMA
        _ = 4 * (n : ℝ) * L.mA := by simp; ring
    have hdr_le : |⟪bc, ∇ (exhaustionBarrier D ∘ D.chartMap z) 0⟫_ℝ| ≤ Real.sqrt 2 * L.mB := by
      calc |⟪bc, ∇ (exhaustionBarrier D ∘ D.chartMap z) 0⟫_ℝ|
          ≤ ‖bc‖ * ‖∇ (exhaustionBarrier D ∘ D.chartMap z) 0‖ := abs_real_inner_le_norm _ _
        _ ≤ L.mB * Real.sqrt 2 := mul_le_mul hbc_n hg_φ (norm_nonneg _) L.hMb
        _ = Real.sqrt 2 * L.mB := mul_comm _ _
    have hcψ : B_φ + L.c ≤ L.c * (ψ ∘ D.chartMap z) 0 := by
      simp only [Function.comp_apply, D.chartMap_zero]
      have h1 := mul_le_mul_of_nonneg_left (hψ_ge z hz) hc.le
      have h2 : L.c * (1 + B_φ / L.c) = B_φ + L.c := by field_simp; ring
      linarith
    have htr1 := (le_abs_self _).trans htr_le
    have hdr1 := (le_abs_self _).trans hdr_le
    dsimp only [B_φ] at hcψ
    linarith
  have hupper : ∀ (u : E → ℝ), ContDiffOn ℝ 2 u D.domain →
      (∀ z ∈ D.domain, |u z| ≤ M_η) → (∀ z ∈ D.domain, -L.eval u z ≤ M_f) →
      u x ≤ L.c⁻¹ * M_f := by
    intro u hu hu_bd hu_L
    have hε_le : ∀ ε : ℝ, 0 < ε → u x - ε * ψ x ≤ L.c⁻¹ * M_f := by
      intro ε hε
      set w : E → ℝ := fun z ↦ u z - ε * ψ z
      set δ : ℝ := Real.exp (-2 * ((M_η - w x) / ε + 1 - C_sh))
      have hδ : 0 < δ := Real.exp_pos _
      set K : Set E := closure D.domain ∩ {z | D.ρ z ≤ -δ}
      have hK_comp : IsCompact K :=
        hKcl.inter_right (isClosed_le D.smooth.continuous continuous_const)
      have hK_sub : K ⊆ D.domain := fun z hz ↦ by
        have hρ : D.ρ z ≤ -δ := hz.2
        change D.ρ z < 0
        linarith
      have hwx_out : ∀ z ∈ D.domain, z ∉ K → w z < w x := by
        intro z hz hzK
        have hρ_gt : -δ < D.ρ z := by
          by_contra hle
          exact hzK ⟨subset_closure hz, not_lt.mp hle⟩
        have hpos : -D.ρ z < δ := by linarith
        have hu0 : -D.u₀ z < Real.sqrt δ := by
          rw [hneg_u₀_sq]
          exact Real.sqrt_lt_sqrt (neg_pos.mpr hz).le hpos
        have hlog : Real.log (-D.u₀ z) < Real.log (Real.sqrt δ) :=
          Real.log_lt_log (D.neg_u₀_pos_of_mem hz) hu0
        have hlog_sq : Real.log (Real.sqrt δ) = -((M_η - w x) / ε + 1 - C_sh) := by
          rw [Real.log_sqrt hδ.le, Real.log_exp]; ring
        have hψ_big : (M_η - w x) / ε + 1 < ψ z := by
          dsimp only [ψ, exhaustionBarrier]; linarith
        have hu_le : u z ≤ M_η := (le_abs_self _).trans (hu_bd z hz)
        have hεψ : M_η - w x + ε < ε * ψ z := by
          have := mul_lt_mul_of_pos_left hψ_big hε
          have hcancel : ε * ((M_η - w x) / ε + 1) = M_η - w x + ε := by field_simp
          linarith
        dsimp only [w]; linarith
      have hxK : x ∈ K := by
        by_contra h
        exact lt_irrefl (w x) (hwx_out x hx h)
      have hw_cont : ContinuousOn w K := by
        refine (hu.continuousOn.mono hK_sub).sub (continuousOn_const.mul ?_)
        have hpos : ∀ z ∈ K, -D.u₀ z ≠ 0 := fun z hz ↦ (D.neg_u₀_pos_of_mem (hK_sub hz)).ne'
        exact ((D.contDiffOn_u₀.continuousOn.mono hK_sub).neg.log hpos).neg.add continuousOn_const
      obtain ⟨xm, hxmK, hxm_max⟩ := hK_comp.exists_isMaxOn ⟨x, hxK⟩ hw_cont
      have hxm : xm ∈ D.domain := hK_sub hxmK
      have hglobal : ∀ z ∈ D.domain, w z ≤ w xm := fun z hz ↦ by
        by_cases hzK : z ∈ K
        · exact hxm_max hzK
        · exact (hwx_out z hz hzK).le.trans (hxm_max hxK)
      have hloc_max : IsLocalMax w xm := by
        filter_upwards [D.isOpen_domain.mem_nhds hxm] with z hz
        exact hglobal z hz
      have hw_cd : ContDiffAt ℝ 2 w xm := by
        have hcd_φ := (exhaustionBarrier_chart_bounds D hr₀ hxm).1
        exact (hu.contDiffAt (D.isOpen_domain.mem_nhds hxm)).sub
          (contDiffAt_const.mul (hcd_φ.add contDiffAt_const))
      have hgrad0 : ∇ w xm = 0 := by
        rw [gradient, hloc_max.fderiv_eq_zero, map_zero]
      have htr_nonpos : LinearMap.trace ℝ E ((L.A xm ∘L fderiv ℝ (∇ w) xm).toLinearMap) ≤ 0 := by
        rw [PaperLib.PDE.Schauder.trace_comp_fderiv_gradient_eq_sum (L.symm xm hxm) hw_cd]
        have hpos_quad :
            ∀ ξ : E, 0 ≤ (PaperLib.PDE.Schauder.operatorMatrix (L.A xm)).toQuadraticForm' ξ :=
          fun ξ ↦ by
          rw [PaperLib.PDE.Schauder.operatorMatrix_toQuadraticForm']
          have hcb := L.chart_bounds xm hxm
          have h0mem : (0 : E) ∈ closedBall (0 : E) r₀.val := mem_closedBall_self r₀.pos.le
          set S := D.chartInvSqrt xm
          have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hxm)
            (D.posDef_blaschkeMetric hxm)
          have hSU := isUnit_of_forall_inner_pos
            (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hxm)
              (D.posDef_blaschkeMetric hxm))
          have hSinv_sym := isSymmetric_ringInverse hS hSU
          have hLS : Ring.inverse S ∘L S = ContinuousLinearMap.id ℝ E :=
            Ring.inverse_mul_cancel S hSU
          have hR : Ring.inverse S (S ξ) = ξ := by
            simpa [ContinuousLinearMap.comp_apply] using DFunLike.congr_fun hLS ξ
          have h1 := ((hcb.1 0 h0mem).1 (S ξ)).1
          simp only [D.chartMap_zero, ContinuousLinearMap.comp_apply, hR] at h1
          have h2 := hSinv_sym (L.A xm ξ) (S ξ)
          change ⟪Ring.inverse S (L.A xm ξ), S ξ⟫_ℝ = ⟪L.A xm ξ, Ring.inverse S (S ξ)⟫_ℝ at h2
          rw [h2, hR] at h1
          exact (mul_nonneg L.hlam.le (sq_nonneg _)).trans h1
        simpa [smul_eq_mul] using
          PDE.sum_mul_fderiv_fderiv_nonpos_of_isLocalMax hpos_quad hw_cd hloc_max
      have hLw : L.eval w xm = L.eval u xm - ε * L.eval ψ xm := by
        have hcd_φ := (exhaustionBarrier_chart_bounds D hr₀ hxm).1
        have hcd_ψ : ContDiffAt ℝ 2 ψ xm := hcd_φ.add contDiffAt_const
        have hu_at := hu.contDiffAt (D.isOpen_domain.mem_nhds hxm)
        have hd_g : ∇ w xm = ∇ u xm - ε • ∇ ψ xm := by
          have h1 := gradient_sub_apply (hu_at.differentiableAt (by norm_num))
            (hcd_ψ.differentiableAt (by norm_num) |>.const_mul ε)
          have h2 : ∇ (fun z ↦ ε * ψ z) xm = ε • ∇ ψ xm := by
            rw [gradient, fderiv_const_mul (hcd_ψ.differentiableAt (by norm_num)), map_smul]; rfl
          simpa [w, h2] using h1
        have hd_h : fderiv ℝ (∇ w) xm = fderiv ℝ (∇ u) xm - ε • fderiv ℝ (∇ ψ) xm := by
          have hev : ∇ w =ᶠ[𝓝 xm] fun z ↦ ∇ u z - ε • ∇ ψ z := by
            filter_upwards [D.isOpen_domain.mem_nhds hxm] with z hz
            have huz := (hu.contDiffAt (D.isOpen_domain.mem_nhds hz)).differentiableAt (by norm_num)
            have hψz : DifferentiableAt ℝ ψ z :=
              ((exhaustionBarrier_chart_bounds D hr₀ hz).1.add
                (contDiffAt_const (c := C_sh))).differentiableAt (by norm_num)
            have h1 := gradient_sub_apply huz (hψz.const_mul ε)
            have h2 : ∇ (fun y ↦ ε * ψ y) z = ε • ∇ ψ z := by
              rw [gradient, fderiv_const_mul hψz, map_smul]; rfl
            simpa [w, h2] using h1
          rw [hev.fderiv_eq]
          have hdu : DifferentiableAt ℝ (∇ u) xm :=
            ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp xm
              (hu_at.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
          have hdψ : DifferentiableAt ℝ (∇ ψ) xm :=
            ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp xm
              (hcd_ψ.fderiv_right (m := 1) (by norm_num))).differentiableAt (by norm_num)
          exact (hdu.hasFDerivAt.sub (hdψ.hasFDerivAt.const_smul ε)).fderiv
        simp only [ChartEllipticOp.eval, hd_h, hd_g, ContinuousLinearMap.comp_sub,
          ContinuousLinearMap.comp_smul, ContinuousLinearMap.toLinearMap_sub,
          ContinuousLinearMap.toLinearMap_smul, map_sub, map_smul, smul_eq_mul,
          inner_sub_right, inner_smul_right]
        dsimp only [w]
        ring
      have hLw_le : L.c * w xm ≤ M_f := by
        have h1 : L.eval w xm = LinearMap.trace ℝ E ((L.A xm ∘L fderiv ℝ (∇ w) xm).toLinearMap) -
            L.c * w xm := by
          simp [ChartEllipticOp.eval, hgrad0]
        have h2 : -L.eval w xm ≤ M_f := by
          rw [hLw]
          have hψ0 := mul_nonpos_of_nonneg_of_nonpos hε.le (hψ_L_nonpos xm hxm)
          linarith [hu_L xm hxm]
        linarith
      have hwx_le : w x ≤ w xm := hglobal x hx
      have hdiv : w xm ≤ L.c⁻¹ * M_f := by
        rw [inv_mul_eq_div, le_div_iff₀' hc]; exact hLw_le
      exact hwx_le.trans hdiv
    by_contra hgt
    push Not at hgt
    have hψ_pos : 0 < ψ x := by
      have := hψ_ge x hx
      have : 0 ≤ B_φ / L.c := by positivity
      linarith
    set ε : ℝ := (u x - L.c⁻¹ * M_f) / (2 * ψ x)
    have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
    have hbound := hε_le ε hε
    have hmul : ε * ψ x = (u x - L.c⁻¹ * M_f) / 2 := by dsimp only [ε]; field_simp
    linarith
  rw [abs_le]
  refine ⟨?_, hupper η hη hM_η fun z hz ↦ (neg_le_abs _).trans (hM_f z hz)⟩
  have hneg := hupper (-η) hη.neg (fun z hz ↦ by simpa using hM_η z hz) fun z hz ↦ by
    have hev : L.eval (-η) z = -L.eval η z := by
      have hgn : ∇ (-η) z = -∇ η z := by simp [gradient, fderiv_neg]
      have hhn : fderiv ℝ (∇ (-η)) z = -fderiv ℝ (∇ η) z := by
        have heq : ∇ (-η) = fun y ↦ -∇ η y := funext fun y ↦ by simp [gradient, fderiv_neg]
        rw [heq, fderiv_fun_neg]
      simp only [ChartEllipticOp.eval, hhn, hgn, Pi.neg_apply, ContinuousLinearMap.comp_neg,
        ContinuousLinearMap.toLinearMap_neg, map_neg, inner_neg_right, mul_neg]
      ring
    rw [hev, neg_neg]
    exact (le_abs_self _).trans (hM_f z hz)
  simp only [Pi.neg_apply] at hneg
  linarith

end MaximumPrinciple

/-! ### Specialization to `linearOpCLM` and a priori estimate -/

section LinearOpSpecialization

variable {n : ℕ} (D : SmoothStrictlyConvexDomain n)

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma linearOp_chart_identities {r₀ : D.ChartRadius}
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p : ℝ)
    {x₀ y : E} (hx₀ : x₀ ∈ D.domain) (hy : y ∈ closedBall (0 : E) r₀.val) :
    (Ring.inverse (D.chartInvSqrt x₀) ∘L
        Ring.inverse (blaschkeMetricOf (weightedPotential D v) (D.chartMap x₀ y)) ∘L
        Ring.inverse (D.chartInvSqrt x₀) =
      Ring.inverse (pulledBackMetricOf D v x₀ y)) ∧
    (Ring.inverse (D.chartInvSqrt x₀) (p • Ring.inverse (blaschkeMetricOf (weightedPotential D v)
        (D.chartMap x₀ y)) (∇ (fun z ↦ Real.log (-weightedPotential D v z)) (D.chartMap x₀ y))) =
      p • Ring.inverse (pulledBackMetricOf D v x₀ y)
        (chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y)) := by
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  set S := D.chartInvSqrt x₀
  have hS := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
    (D.posDef_blaschkeMetric hx₀)
  have hSU := isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))
  have hLS : Ring.inverse S ∘L S = ContinuousLinearMap.id ℝ E := Ring.inverse_mul_cancel S hSU
  have hRS : S ∘L Ring.inverse S = ContinuousLinearMap.id ℝ E := Ring.mul_inverse_cancel S hSU
  have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
  set g_u := blaschkeMetricOf (weightedPotential D v) (D.chartMap x₀ y)
  have hgU := isUnit_of_forall_inner_pos (posDef_blaschkeMetricOf_weightedPotential D hv hx)
  have hRg : g_u ∘L Ring.inverse g_u = ContinuousLinearMap.id ℝ E :=
    Ring.mul_inverse_cancel g_u hgU
  have hU_pb : IsUnit (pulledBackMetricOf D v x₀ y) := by
    change IsUnit (S ∘L g_u ∘L S); exact hSU.mul (hgU.mul hSU)
  have hLpb : Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L pulledBackMetricOf D v x₀ y =
      ContinuousLinearMap.id ℝ E := Ring.inverse_mul_cancel _ hU_pb
  have hprod : pulledBackMetricOf D v x₀ y ∘L
      (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) = ContinuousLinearMap.id ℝ E := by
    change (S ∘L g_u ∘L S) ∘L (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) = _
    calc (S ∘L g_u ∘L S) ∘L (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S)
        = S ∘L g_u ∘L (S ∘L Ring.inverse S) ∘L Ring.inverse g_u ∘L Ring.inverse S := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = S ∘L (g_u ∘L Ring.inverse g_u) ∘L Ring.inverse S := by
            rw [hRS, ContinuousLinearMap.id_comp, ContinuousLinearMap.comp_assoc]
      _ = ContinuousLinearMap.id ℝ E := by rw [hRg, ContinuousLinearMap.id_comp, hRS]
  have hA_eq : Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S =
      Ring.inverse (pulledBackMetricOf D v x₀ y) := by
    symm
    calc Ring.inverse (pulledBackMetricOf D v x₀ y)
        = Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L ContinuousLinearMap.id ℝ E := by simp
      _ = Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L (pulledBackMetricOf D v x₀ y ∘L
            (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S)) := by rw [← hprod]
      _ = (Ring.inverse (pulledBackMetricOf D v x₀ y) ∘L pulledBackMetricOf D v x₀ y) ∘L
            (Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S) := by
            simp only [ContinuousLinearMap.comp_assoc]
      _ = Ring.inverse S ∘L Ring.inverse g_u ∘L Ring.inverse S := by
            rw [hLpb, ContinuousLinearMap.id_comp]
  refine ⟨hA_eq, ?_⟩
  have hlog_ev : (fun z ↦ Real.log (-weightedPotential D v z)) =ᶠ[𝓝 (D.chartMap x₀ y)]
      fun z ↦ Real.log (-D.u₀ z) + v z := by
    filter_upwards [D.isOpen_domain.mem_nhds hx] with z hz
    rw [weightedPotential_apply, ← neg_mul, Real.log_mul (D.neg_u₀_pos_of_mem hz).ne'
      (Real.exp_pos _).ne', Real.log_exp]
  have hdu₀ : DifferentiableAt ℝ (fun z ↦ Real.log (-D.u₀ z)) (D.chartMap x₀ y) :=
    ((D.contDiffOn_u₀.contDiffAt (D.isOpen_domain.mem_nhds hx)).differentiableAt
      (by simp)).neg.log (D.neg_u₀_pos_of_mem hx).ne'
  have hdv : DifferentiableAt ℝ v (D.chartMap x₀ y) :=
    (v.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx)).differentiableAt (by norm_num)
  have hgrad_sum : ∇ (fun z ↦ Real.log (-weightedPotential D v z)) (D.chartMap x₀ y) =
      ∇ (fun z ↦ Real.log (-D.u₀ z)) (D.chartMap x₀ y) + ∇ v (D.chartMap x₀ y) := by
    rw [gradient, hlog_ev.fderiv_eq]
    exact gradient_add_apply hdu₀ hdv
  have hlog_c : chartLogGrad₀ D x₀ y + ∇ (v ∘ D.chartMap x₀) y =
      S (∇ (fun z ↦ Real.log (-weightedPotential D v z)) (D.chartMap x₀ y)) := by
    have hv_g : ∇ (v ∘ D.chartMap x₀) y = S (∇ v (D.chartMap x₀ y)) :=
      gradient_comp_affine_apply hS hdv
    rw [hgrad_sum, map_add, chartLogGrad₀_eq_chartInvSqrt D hx₀ hx, hv_g]
  rw [map_smul, ← hA_eq, hlog_c]
  simp only [ContinuousLinearMap.comp_apply]
  have hLS_app : Ring.inverse S (S (∇ (fun z ↦ Real.log (-weightedPotential D v z))
      (D.chartMap x₀ y))) =
      ∇ (fun z ↦ Real.log (-weightedPotential D v z)) (D.chartMap x₀ y) :=
    DFunLike.congr_fun hLS _
  rw [hLS_app]

/-- Existence of `ChartEllipticOp` packaging `linearOp (weightedPotential D v) p c`. -/
lemma exists_linearOpChartOp {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ) :
    ∃ L : ChartEllipticOp D r₀,
      (∀ x, L.A x = Ring.inverse (blaschkeMetricOf (weightedPotential D v) x)) ∧
      (∀ x, L.b x = p • Ring.inverse (blaschkeMetricOf (weightedPotential D v) x)
        (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x)) ∧
      L.c = c := by
  obtain ⟨lam, Lam, mA, kA, mB, kB, hlam, hLam, hMA, hKA, hMb, hKb, hbound⟩ :=
    exists_chart_coeff_bounds D hr₀ hv p
  refine ⟨{
    A := fun x ↦ Ring.inverse (blaschkeMetricOf (weightedPotential D v) x)
    b := fun x ↦ p • Ring.inverse (blaschkeMetricOf (weightedPotential D v) x)
      (∇ (fun z ↦ Real.log (-weightedPotential D v z)) x)
    c := c
    symm := fun x hx ↦
      isSymmetric_ringInverse (isSymmetric_blaschkeMetricOf_weightedPotential D v hx)
        (isUnit_of_forall_inner_pos (posDef_blaschkeMetricOf_weightedPotential D hv hx))
    lam := lam
    Lam := Lam
    mA := mA
    kA := kA
    mB := mB
    kB := kB
    hlam := hlam
    hLam := hLam
    hMA := hMA
    hKA := hKA
    hMb := hMb
    hKb := hKb
    chart_bounds := fun x₀ hx₀ ↦ by
      have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
        closedBall_subset_closedBall (by linarith [r₀.pos])
      have hall := hbound x₀ hx₀
      refine ⟨fun y hy ↦ ?_, ?_, ?_⟩
      · dsimp only
        obtain ⟨hA_eq, hb_eq⟩ := linearOp_chart_identities D v hv p hx₀ hy
        rw [hA_eq, hb_eq]
        exact ⟨(hall.1 y (hsub hy)).1, (hall.1 y (hsub hy)).2, hall.2.2.1 y hy⟩
      · rw [holderOnWith_iff_dist_le]
        intro y₁ hy₁ y₂ hy₂
        rw [(linearOp_chart_identities D v hv p hx₀ hy₁).1,
          (linearOp_chart_identities D v hv p hx₀ hy₂).1]
        exact hall.2.1.dist_le hy₁ hy₂
      · rw [holderOnWith_iff_dist_le]
        intro y₁ hy₁ y₂ hy₂
        rw [(linearOp_chart_identities D v hv p hx₀ hy₁).2,
          (linearOp_chart_identities D v hv p hx₀ hy₂).2]
        exact hall.2.2.2.dist_le hy₁ hy₂ }, fun _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-- Package `linearOp (weightedPotential D v) p c` as a `ChartEllipticOp D r₀`. -/
def linearOpChartOp {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ) :
    ChartEllipticOp D r₀ :=
  (exists_linearOpChartOp D hr₀ v hv p c).choose

@[simp]
lemma linearOpChartOp_c {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ) :
    (linearOpChartOp D hr₀ v hv p c).c = c :=
  (exists_linearOpChartOp D hr₀ v hv p c).choose_spec.2.2

@[simp]
lemma linearOpChartOp_eval {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v) (p c : ℝ)
    (η : E → ℝ) (x : E) :
    (linearOpChartOp D hr₀ v hv p c).eval η x = linearOp (weightedPotential D v) p c η x := by
  have hspec := (exists_linearOpChartOp D hr₀ v hv p c).choose_spec
  change LinearMap.trace ℝ E
      (((linearOpChartOp D hr₀ v hv p c).A x ∘L fderiv ℝ (∇ η) x).toLinearMap) +
    ⟪(linearOpChartOp D hr₀ v hv p c).b x, ∇ η x⟫_ℝ -
    (linearOpChartOp D hr₀ v hv p c).c * η x = linearOp (weightedPotential D v) p c η x
  rw [linearOpChartOp, hspec.1 x, hspec.2.1 x, hspec.2.2, inner_smul_left, RCLike.conj_to_real]
  rfl

/-- **A priori weighted `C^{2,1/2}` estimate for any `ChartEllipticOp` with `L.c > 0`.**
The constant `C > 0` depends ONLY on `(n, r₀, lam, Lam, mA, kA, mB, kB, c)`, so it is
automatically uniform along any continuity-method convex combination `t ∈ [0, 1]`. -/
theorem exists_weighted_a_priori_const {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {lam Lam mA kA mB kB c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (L : ChartEllipticOp D r₀),
        L.lam = lam → L.Lam = Lam → L.mA = mA → L.kA = kA → L.mB = mB → L.kB = kB →
        L.c = c →
        ∀ (η : WeightedC2Alpha D r₀) (f : WeightedC0Alpha D r₀),
          (∀ x ∈ D.domain, L.eval η x = f x) → ‖η‖ ≤ C * ‖f‖ := by
  obtain ⟨C_sch, hCsch, hSch⟩ :=
    exists_weighted_schauder_const D hr₀ lam Lam mA kA mB kB c
  refine ⟨4 * C_sch * (c⁻¹ + 1) + 1, by positivity, ?_⟩
  intro L hlam hLam hMA hKA hMb hKb hc_eq η f hEq
  have hfn : 0 ≤ ‖f‖ := norm_nonneg f
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith [r₀.pos])
  have hf_pt : ∀ x ∈ D.domain, |L.eval η x| ≤ ‖f‖ := fun x hx ↦ by
    rw [hEq x hx]; exact f.abs_apply_le_norm x
  have hη_sup : ∀ x ∈ D.domain, |η x| ≤ ‖η‖ := fun x _ ↦ η.abs_apply_le_norm x
  have hmax : ∀ x ∈ D.domain, |η x| ≤ c⁻¹ * ‖f‖ := fun x hx ↦ by
    simpa [hc_eq] using L.max_principle hr₀ (hc_eq ▸ hc) η.contDiffOn hη_sup hf_pt hx
  have hV : ∀ x₀ ∈ D.domain, ∀ ρ < r₀.val, ∃ V : ℝ≥0,
      HolderOnWith V weightedAlpha (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))
        (closedBall (0 : E) ρ) := fun x₀ hx₀ ρ hρ ↦
    ⟨‖η‖.toNNReal, (η.chart_bounds_le_norm hx₀).2.2.2.mono (closedBall_subset_closedBall hρ.le)⟩
  have hKf : ∀ x₀ ∈ D.domain,
      HolderOnWith ‖f‖.toNNReal weightedAlpha (fun y ↦ L.eval η (D.chartMap x₀ y))
        (closedBall (0 : E) r₀.val) := fun x₀ hx₀ ↦ by
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    rw [hEq _ (r₀.mapsTo x₀ hx₀ (hsub hy₁)), hEq _ (r₀.mapsTo x₀ hx₀ (hsub hy₂))]
    exact (f.holderOnWith_chart_norm hx₀).dist_le hy₁ hy₂
  have hbd := hSch L hlam hLam hMA hKA hMb hKb hc_eq (by positivity) hfn η.contDiffOn hmax hV hKf
  refine WeightedC2Alpha.norm_le_of_forall_chartC2AlphaNorm_le η fun x₀ hx₀ ↦ ?_
  obtain ⟨b0, b1, b2, bH⟩ := hbd x₀ hx₀
  have hne : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have s0 : (⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)|) ≤
      C_sch * (c⁻¹ * ‖f‖ + ‖f‖) := ciSup_le fun y ↦ b0 y.1 y.2
  have s1 : (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖) ≤
      C_sch * (c⁻¹ * ‖f‖ + ‖f‖) := ciSup_le fun y ↦ b1 y.1 y.2
  have s2 : (⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖) ≤
      C_sch * (c⁻¹ * ‖f‖ + ‖f‖) := ciSup_le fun y ↦ b2 y.1 y.2
  have sH : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
      (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) : ℝ) ≤ C_sch * (c⁻¹ * ‖f‖ + ‖f‖) :=
    (NNReal.coe_le_coe.mpr bH.holderWith.nnholderNorm_le).trans_eq
      (Real.coe_toNNReal _ (by positivity))
  change (⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)|) +
    (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖) +
    (⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖) +
    (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
      (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) : ℝ) ≤ (4 * C_sch * (c⁻¹ + 1) + 1) * ‖f‖
  nlinarith

/-- **Weighted a priori estimate for `linearOpCLM` when `c > 0`**:
`∃ C > 0, ∀ η : WeightedC2Alpha D r₀, ‖η‖ ≤ C * ‖linearOpCLM D hr₀ v hv p c η‖`. -/
theorem linearOpCLM_a_priori_estimate {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : WeightedC2Alpha D r₀,
      ‖η‖ ≤ C * ‖linearOpCLM D hr₀ v hv p c η‖ := by
  set L := linearOpChartOp D hr₀ v hv p c
  obtain ⟨C, hC, hEst⟩ := exists_weighted_a_priori_const D hr₀ (lam := L.lam) (Lam := L.Lam)
    (mA := L.mA) (kA := L.kA) (mB := L.mB) (kB := L.kB) (c := c) hc
  refine ⟨C, hC, fun η ↦ hEst L rfl rfl rfl rfl rfl rfl (linearOpChartOp_c D hr₀ v hv p c)
    η (linearOpCLM D hr₀ v hv p c η) fun x hx ↦ ?_⟩
  rw [linearOpChartOp_eval, linearOpCLM_apply D hr₀ v hv p c η hx]

/-- Injectivity of `linearOpCLM D hr₀ v hv p c` when `c > 0`. -/
theorem linearOpCLM_injective {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀)
    {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    Function.Injective (linearOpCLM D hr₀ v hv p c) := by
  obtain ⟨C, _, hEst⟩ := linearOpCLM_a_priori_estimate D hr₀ hv p hc
  rw [injective_iff_map_eq_zero]
  intro η hη
  have h0 : ‖η‖ ≤ 0 := by simpa [hη] using hEst η
  exact norm_eq_zero.mp (le_antisymm h0 (norm_nonneg η))

end LinearOpSpecialization

end TauCeti
