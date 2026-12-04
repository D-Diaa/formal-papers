/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ModelOperator
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.WeightedSchauder

import PaperLib.Analysis.PDE.Schauder.CoordinateSchauder
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Holder.Interpolation

/-!
# Linear Invertibility via Global Model Solvability and the Method of Continuity

1. **Boundedness of `ChartEllipticOp` and the model operator** (`ChartEllipticOp.toCLM`,
   `modelOpChartOp`, `modelOpCLM`): packages any `ChartEllipticOp D r₀` and `modelOp D c` as a
   continuous linear map `WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀`.
2. **Global solvability of `modelOpCLM`** (`modelOpCLM_surjective`): solves `L₀ g_k = f_k` on
   sublevel domains `U_k = {D.ρ < -1/(k+1)}` for mollified RHS, applies local Schauder bounds on
   `r₀/4`-charts, extracts a global `C²` solution by countable chart cover + Arzelà–Ascoli
   diagonal extraction, and lifts into `WeightedC2Alpha D r₀` via `exists_weighted_schauder_const`.
3. **Method of continuity and invertibility of `linearOpCLM`** (`method_of_continuity`,
   `linearOpCLM_surjective`, `linearOpCLM_bijective`, `linearOpCLE`): proves `linearOpCLM` is a
   `ContinuousLinearEquiv` for every admissible weight `v`, drift exponent `p`, and `c > 0`.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology TopologicalSpace
open scoped ContDiff InnerProductSpace Matrix NNReal Gradient

namespace TauCeti

open PaperLib.PDE.Schauder

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-! ### 1. Bilinear norm helpers and `ChartEllipticOp` as a continuous linear map -/

section ChartEllipticCLM

private lemma norm_bilin_eq_multilinear (L : E →L[ℝ] E →L[ℝ] ℝ) (M : E [×2]→L[ℝ] ℝ)
    (h : ∀ m : Fin 2 → E, M m = L (m 0) (m 1)) : ‖L‖ = ‖M‖ := by
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg M) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg M) (norm_nonneg u))
      fun v ↦ ?_
    have h1 := M.le_opNorm ![u, v]
    rw [h ![u, v], Fin.prod_univ_two] at h1
    simpa [mul_assoc] using h1
  · refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg L) fun m ↦ ?_
    rw [h m, Fin.prod_univ_two]
    calc ‖L (m 0) (m 1)‖ ≤ ‖L (m 0)‖ * ‖m 1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (‖L‖ * ‖m 0‖) * ‖m 1‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ = ‖L‖ * (‖m 0‖ * ‖m 1‖) := by ring

private lemma norm_fderiv_fderiv_eq_iteratedFDeriv_two (f : E → ℝ) (y : E) :
    ‖fderiv ℝ (fderiv ℝ f) y‖ = ‖iteratedFDeriv ℝ 2 f y‖ :=
  norm_bilin_eq_multilinear _ _ fun m ↦ by simp [iteratedFDeriv_two_apply]

private lemma dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two (f : E → ℝ) (y₁ y₂ : E) :
    dist (fderiv ℝ (fderiv ℝ f) y₁) (fderiv ℝ (fderiv ℝ f) y₂) =
      dist (iteratedFDeriv ℝ 2 f y₁) (iteratedFDeriv ℝ 2 f y₂) := by
  rw [dist_eq_norm, dist_eq_norm]
  exact norm_bilin_eq_multilinear _ _ fun m ↦ by simp [iteratedFDeriv_two_apply]

private lemma isUnit_chartInvSqrt_inv {D : SmoothStrictlyConvexDomain n} {x₀ : E}
    (hx₀ : x₀ ∈ D.domain) : IsUnit (D.chartInvSqrt x₀) :=
  isUnit_of_forall_inner_pos
    (posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀))

private lemma chartMap_eq (D : SmoothStrictlyConvexDomain n) (x₀ y : E) :
    D.chartMap x₀ y = x₀ + D.chartInvSqrt x₀ y := rfl

private lemma chartEllipticOp_eval_eq {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) (η : E → ℝ) (x : E) :
    L.eval η x = LinearMap.trace ℝ E ((L.A x).comp (fderiv ℝ (∇ η) x)) +
      ⟪L.b x, ∇ η x⟫_ℝ - L.c * η x := rfl

private lemma chartEllipticOp_eval_add {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) {η₁ η₂ : E → ℝ} {x : E}
    (h₁ : ContDiffAt ℝ 2 η₁ x) (h₂ : ContDiffAt ℝ 2 η₂ x) :
    L.eval (fun y ↦ η₁ y + η₂ y) x = L.eval η₁ x + L.eval η₂ x := by
  have hd1 : DifferentiableAt ℝ η₁ x := h₁.differentiableAt (by norm_num)
  have hd2 : DifferentiableAt ℝ η₂ x := h₂.differentiableAt (by norm_num)
  have hgrad_ev : ∇ (fun y ↦ η₁ y + η₂ y) =ᶠ[𝓝 x] fun y ↦ ∇ η₁ y + ∇ η₂ y := by
    filter_upwards [h₁.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞),
      h₂.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)] with y hy1 hy2
    exact gradient_add_apply (hy1.differentiableAt (by norm_num))
      (hy2.differentiableAt (by norm_num))
  have hg1 : DifferentiableAt ℝ (∇ η₁) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (h₁.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hg2 : DifferentiableAt ℝ (∇ η₂) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (h₂.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hfg : fderiv ℝ (∇ (fun y ↦ η₁ y + η₂ y)) x = fderiv ℝ (∇ η₁) x + fderiv ℝ (∇ η₂) x := by
    rw [hgrad_ev.fderiv_eq, fderiv_fun_add hg1 hg2]
  rw [chartEllipticOp_eval_eq, chartEllipticOp_eval_eq, chartEllipticOp_eval_eq]
  simp only [hfg, gradient_add_apply hd1 hd2, ContinuousLinearMap.comp_add,
    ContinuousLinearMap.toLinearMap_add, map_add, inner_add_right]
  ring

private lemma chartEllipticOp_eval_smul {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) {η : E → ℝ} {a : ℝ} {x : E} (hη : ContDiffAt ℝ 2 η x) :
    L.eval (fun y ↦ a * η y) x = a * L.eval η x := by
  have hd : DifferentiableAt ℝ η x := hη.differentiableAt (by norm_num)
  have hgrad_ev : ∇ (fun y ↦ a * η y) =ᶠ[𝓝 x] fun y ↦ a • ∇ η y := by
    filter_upwards [hη.eventually (by norm_num : (2 : WithTop ℕ∞) ≠ ∞)] with y hy
    exact gradient_const_mul_apply (hy.differentiableAt (by norm_num))
  have hg : DifferentiableAt ℝ (∇ η) x :=
    ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp x
      (hη.fderiv_right (m := 1) (by norm_num))).differentiableAt one_ne_zero
  have hfg : fderiv ℝ (∇ (fun y ↦ a * η y)) x = a • fderiv ℝ (∇ η) x := by
    rw [hgrad_ev.fderiv_eq, fderiv_fun_const_smul hg]
  rw [chartEllipticOp_eval_eq, chartEllipticOp_eval_eq]
  simp only [hfg, gradient_const_mul_apply hd, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.toLinearMap_smul, map_smul, smul_eq_mul, inner_smul_right]
  ring

private lemma chartEllipticOp_chart_bounds {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) :
    let d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
    let C_pt : ℝ := (n : ℝ) ^ 2 * L.mA + L.mB + |L.c|
    let C_ho : ℝ := (n : ℝ) ^ 2 * (L.mA + L.kA) + L.mB * d_r + L.kB + |L.c| * d_r
    ∀ (η : WeightedC2Alpha D r₀), ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E) r₀.val, |L.eval η (D.chartMap x₀ y)| ≤ C_pt * ‖η‖) ∧
      HolderOnWith (C_ho * ‖η‖).toNNReal weightedAlpha
        (fun y ↦ L.eval η (D.chartMap x₀ y)) (closedBall (0 : E) r₀.val) := by
  intro d_r C_pt C_ho η x₀ hx₀
  have hr₀_pos : 0 < r₀.val := r₀.pos
  have hdr_nn : 0 ≤ d_r := by positivity
  have hη_nn : 0 ≤ ‖η‖ := norm_nonneg η
  have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
    closedBall_subset_closedBall (by linarith)
  let S := D.chartInvSqrt x₀
  let Sinv := Ring.inverse S
  have hS_sym : S.toLinearMap.IsSymmetric :=
    isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀)
  have hSinv_sym : Sinv.toLinearMap.IsSymmetric :=
    isSymmetric_ringInverse hS_sym (isUnit_chartInvSqrt_inv hx₀)
  let g : E → ℝ := η.toFun ∘ D.chartMap x₀
  let Ac : E → E →L[ℝ] E := fun y ↦ Sinv ∘L L.A (D.chartMap x₀ y) ∘L Sinv
  let bc : E → E := fun y ↦ Sinv (L.b (D.chartMap x₀ y))
  have hLcb := L.chart_bounds x₀ hx₀
  have hcb := η.chart_bounds_le_norm hx₀
  have hEval : ∀ y ∈ closedBall (0 : E) r₀.val,
      L.eval η (D.chartMap x₀ y) =
        (∑ i : Fin n, ∑ j : Fin n, coordMatrix (Ac y) i j *
          fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
          ⟪bc y, ∇ g y⟫_ℝ - L.c * g y := fun y hy ↦ by
    have hx : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ (hsub hy)
    have hη_at : ContDiffAt ℝ 2 η (D.chartMap x₀ y) :=
      η.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx)
    have hg_at : ContDiffAt ℝ 2 g y := η.contDiffAt_chart hx₀ (hsub hy)
    have hAc_sym : (Ac y).toLinearMap.IsSymmetric :=
      isSymmetric_conj_symmetric hSinv_sym (L.symm _ hx)
    rw [L.eval_chartMap hx₀ hη_at, trace_comp_fderiv_gradient_eq_sum hAc_sym hg_at]; rfl
  have hgrad_bd : ∀ y ∈ closedBall (0 : E) r₀.val, ‖∇ g y‖ ≤ ‖η‖ := fun y hy ↦ by
    rw [show ‖∇ g y‖ = ‖fderiv ℝ g y‖ from LinearIsometryEquiv.norm_map _ _]; exact hcb.2.1 y hy
  have hsingle : ∀ i : Fin n, ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ = 1 := fun i ↦ by simp
  have hAc_entry_bd : ∀ i j : Fin n, ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖coordMatrix (Ac y) i j‖ ≤ L.mA := fun i j y hy ↦ by
    rw [Real.norm_eq_abs]
    have h1 : |⟪Ac y (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ| ≤ ‖Ac y‖ := by
      calc |⟪Ac y (EuclideanSpace.single j 1), EuclideanSpace.single i 1⟫_ℝ|
          ≤ (‖Ac y‖ * ‖(EuclideanSpace.single j (1 : ℝ) : E)‖) *
              ‖(EuclideanSpace.single i (1 : ℝ) : E)‖ :=
            (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        _ = ‖Ac y‖ := by rw [hsingle i, hsingle j, mul_one, mul_one]
    exact h1.trans (hLcb.1 y hy).2.1
  have hH_entry_bd : ∀ i j : Fin n, ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖ ≤
        ‖η‖ := fun i j y hy ↦ by
    calc ‖fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)‖
        ≤ (‖fderiv ℝ (fderiv ℝ g) y‖ * ‖(EuclideanSpace.single i (1 : ℝ) : E)‖) *
            ‖(EuclideanSpace.single j (1 : ℝ) : E)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ = ‖iteratedFDeriv ℝ 2 g y‖ := by
            rw [hsingle i, hsingle j, mul_one, mul_one, norm_fderiv_fderiv_eq_iteratedFDeriv_two]
      _ ≤ ‖η‖ := hcb.2.2.1 y hy
  constructor
  · intro y hy
    rw [hEval y hy]
    have htr : |∑ i : Fin n, ∑ j : Fin n, coordMatrix (Ac y) i j *
        fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
        (n : ℝ) ^ 2 * L.mA * ‖η‖ := by
      calc _ ≤ ∑ i : Fin n, ∑ j : Fin n, |coordMatrix (Ac y) i j *
              fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (L.mA * ‖η‖) :=
            Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
              rw [abs_mul]
              exact mul_le_mul (by simpa [Real.norm_eq_abs] using hAc_entry_bd i j y hy)
                (by simpa [Real.norm_eq_abs] using hH_entry_bd i j y hy) (abs_nonneg _) L.hMA
        _ = (n : ℝ) ^ 2 * L.mA * ‖η‖ := by simp [sq, mul_assoc]
    have hdrift : |⟪bc y, ∇ g y⟫_ℝ| ≤ L.mB * ‖η‖ :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hLcb.1 y hy).2.2 (hgrad_bd y hy) (norm_nonneg _) L.hMb)
    have hmass : |L.c * g y| ≤ |L.c| * ‖η‖ := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hcb.1 y hy) (abs_nonneg _)
    have htri : |(∑ i : Fin n, ∑ j : Fin n, coordMatrix (Ac y) i j *
        fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
        ⟪bc y, ∇ g y⟫_ℝ - L.c * g y| ≤
        |∑ i : Fin n, ∑ j : Fin n, coordMatrix (Ac y) i j *
          fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| +
        |⟪bc y, ∇ g y⟫_ℝ| + |L.c * g y| :=
      (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hgoal : (n : ℝ) ^ 2 * L.mA * ‖η‖ + L.mB * ‖η‖ + |L.c| * ‖η‖ = C_pt * ‖η‖ := by
      dsimp only [C_pt]; ring
    linarith
  · have hH_entry_hol : ∀ i j : Fin n, HolderOnWith ‖η‖.toNNReal weightedAlpha
        (fun y ↦ fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (closedBall (0 : E) r₀.val) := fun i j ↦
      holderOnWith_iff_dist_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
        rw [Real.coe_toNNReal _ hη_nn, Real.dist_eq]
        let ei : E := EuclideanSpace.single i 1
        let ej : E := EuclideanSpace.single j 1
        have h1 : |fderiv ℝ (fderiv ℝ g) y₁ ei ej - fderiv ℝ (fderiv ℝ g) y₂ ei ej| ≤
            dist (iteratedFDeriv ℝ 2 g y₁) (iteratedFDeriv ℝ 2 g y₂) := by
          rw [show fderiv ℝ (fderiv ℝ g) y₁ ei ej - fderiv ℝ (fderiv ℝ g) y₂ ei ej =
              (fderiv ℝ (fderiv ℝ g) y₁ - fderiv ℝ (fderiv ℝ g) y₂) ei ej by simp,
            ← Real.norm_eq_abs, ← dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two, dist_eq_norm]
          calc _ ≤ (‖fderiv ℝ (fderiv ℝ g) y₁ - fderiv ℝ (fderiv ℝ g) y₂‖ * ‖ei‖) * ‖ej‖ :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
            _ = ‖fderiv ℝ (fderiv ℝ g) y₁ - fderiv ℝ (fderiv ℝ g) y₂‖ := by
                rw [hsingle i, hsingle j, mul_one, mul_one]
        have h2 := hcb.2.2.2.dist_le hy₁ hy₂
        rw [Real.coe_toNNReal _ hη_nn] at h2; exact h1.trans h2
    have htr_hol : HolderOnWith ((n : ℝ) ^ 2 * (L.mA + L.kA) * ‖η‖).toNNReal weightedAlpha
        (fun y ↦ ∑ i : Fin n, ∑ j : Fin n, coordMatrix (Ac y) i j *
          fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
        (closedBall (0 : E) r₀.val) := by
      have hterm : ∀ i j : Fin n, HolderOnWith ((L.mA + L.kA) * ‖η‖).toNNReal weightedAlpha
          (fun y ↦ coordMatrix (Ac y) i j *
            fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (closedBall (0 : E) r₀.val) := fun i j ↦ by
        have hmul := holderOnWith_bilinear_apply (ContinuousLinearMap.mul ℝ ℝ)
          L.hMA hη_nn L.hKA hη_nn (hAc_entry_bd i j) (hH_entry_bd i j)
          (holderOnWith_operatorMatrix_entry hLcb.2.1 i j) (hH_entry_hol i j)
        refine hmul.mono_const (Real.toNNReal_le_toNNReal ?_)
        have hB : ‖ContinuousLinearMap.mul ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.opNorm_mul_le ℝ ℝ
        have hnn : 0 ≤ L.kA * ‖η‖ + L.mA * ‖η‖ := by
          have := L.hMA; have := L.hKA; positivity
        nlinarith
      have hinner : ∀ i : Fin n, HolderOnWith ((n : ℝ) * ((L.mA + L.kA) * ‖η‖)).toNNReal
          weightedAlpha (fun y ↦ ∑ j : Fin n, coordMatrix (Ac y) i j *
            fderiv ℝ (fderiv ℝ g) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
          (closedBall (0 : E) r₀.val) := fun i ↦ by
        refine (holderOnWith_finset_sum (s := closedBall (0 : E) r₀.val) (t := Finset.univ)
          (fun j _ ↦ hterm i j)).mono_const ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_sum,
          Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n)
            (mul_nonneg (add_nonneg L.hMA L.hKA) hη_nn))]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Real.coe_toNNReal _ (mul_nonneg (add_nonneg L.hMA L.hKA) hη_nn)]
        exact le_rfl
      refine (holderOnWith_finset_sum (s := closedBall (0 : E) r₀.val) (t := Finset.univ)
        (fun i _ ↦ hinner i)).mono_const ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum,
        Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (sq_nonneg _)
          (add_nonneg L.hMA L.hKA)) hη_nn)]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.coe_toNNReal _ (mul_nonneg (Nat.cast_nonneg n)
          (mul_nonneg (add_nonneg L.hMA L.hKA) hη_nn))]
      exact le_of_eq (by ring)
    have hgrad_hol : HolderOnWith (‖η‖ * d_r).toNNReal weightedAlpha (∇ g)
        (closedBall (0 : E) r₀.val) :=
      holderOnWith_closedBall_of_norm_fderiv_le hr₀_pos
        (fun y hy ↦ ((InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp y
          ((η.contDiffAt_chart hx₀ (hsub hy)).fderiv_right (m := 1) (by norm_num))).differentiableAt
            one_ne_zero)
        hη_nn (fun y hy ↦ by
          change ‖fderiv ℝ (∇ g) y‖ ≤ ‖η‖
          rw [← norm_fderiv_fderiv_eq_norm_fderiv_gradient (η.contDiffAt_chart hx₀ (hsub hy)),
            norm_fderiv_fderiv_eq_iteratedFDeriv_two]
          exact hcb.2.2.1 y hy)
    have hdrift_hol : HolderOnWith (L.mB * (‖η‖ * d_r) + L.kB * ‖η‖).toNNReal weightedAlpha
        (fun y ↦ ⟪bc y, ∇ g y⟫_ℝ) (closedBall (0 : E) r₀.val) := by
      have hmul := holderOnWith_bilinear_apply (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)
        L.hMb hη_nn L.hKb (mul_nonneg hη_nn hdr_nn)
        (fun y hy ↦ (hLcb.1 y hy).2.2) hgrad_bd hLcb.2.2 hgrad_hol
      refine hmul.mono_const (Real.toNNReal_le_toNNReal ?_)
      have hB : ‖(innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ)‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦
          ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
            simpa [one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm u v
      have hnn : 0 ≤ L.kB * ‖η‖ + L.mB * (‖η‖ * d_r) := by
        have := L.hMb; have := L.hKb; positivity
      nlinarith
    have hg_hol : HolderOnWith (‖η‖ * d_r).toNNReal weightedAlpha g (closedBall (0 : E) r₀.val) :=
      holderOnWith_closedBall_of_norm_fderiv_le hr₀_pos
        (fun y hy ↦ (η.contDiffAt_chart hx₀ (hsub hy)).differentiableAt (by norm_num))
        hη_nn (fun y hy ↦ hcb.2.1 y hy)
    rw [holderOnWith_iff_dist_le]
    intro y₁ hy₁ y₂ hy₂
    have hC_nn : 0 ≤ C_ho * ‖η‖ := by
      have : 0 ≤ C_ho := by
        dsimp only [C_ho]; have := L.hMA; have := L.hKA; have := L.hMb; have := L.hKb; positivity
      exact mul_nonneg this hη_nn
    rw [Real.coe_toNNReal _ hC_nn, hEval y₁ hy₁, hEval y₂ hy₂, Real.dist_eq]
    have h1 := htr_hol.dist_le hy₁ hy₂
    have h2 := hdrift_hol.dist_le hy₁ hy₂
    have h3 := hg_hol.dist_le hy₁ hy₂
    rw [Real.coe_toNNReal _ (mul_nonneg (mul_nonneg (sq_nonneg _)
      (add_nonneg L.hMA L.hKA)) hη_nn), Real.dist_eq] at h1
    rw [Real.coe_toNNReal _ (add_nonneg (mul_nonneg L.hMb (mul_nonneg hη_nn hdr_nn))
      (mul_nonneg L.hKb hη_nn)), Real.dist_eq] at h2
    rw [Real.coe_toNNReal _ (mul_nonneg hη_nn hdr_nn), Real.dist_eq] at h3
    have h3' : |L.c * g y₁ - L.c * g y₂| ≤ |L.c| * (‖η‖ * d_r) *
        dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
      rw [← mul_sub, abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
    have hsplit : ∀ a₁ a₂ b₁ b₂ c₁ c₂ : ℝ,
        |(a₁ + b₁ - c₁) - (a₂ + b₂ - c₂)| ≤ |a₁ - a₂| + |b₁ - b₂| + |c₁ - c₂| := by
      intro a₁ a₂ b₁ b₂ c₁ c₂
      rw [show (a₁ + b₁ - c₁) - (a₂ + b₂ - c₂) = (a₁ - a₂) + (b₁ - b₂) - (c₁ - c₂) by ring]
      exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum_eq : (n : ℝ) ^ 2 * (L.mA + L.kA) * ‖η‖ * dist y₁ y₂ ^ (weightedAlpha : ℝ) +
        (L.mB * (‖η‖ * d_r) + L.kB * ‖η‖) * dist y₁ y₂ ^ (weightedAlpha : ℝ) +
        |L.c| * (‖η‖ * d_r) * dist y₁ y₂ ^ (weightedAlpha : ℝ) =
        C_ho * ‖η‖ * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by dsimp only [C_ho]; ring
    exact (hsplit _ _ _ _ _ _).trans (by linarith)

/-- Underlying linear map of a `ChartEllipticOp` on weighted Hölder spaces. -/
def ChartEllipticOp.toLinearMap {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) : WeightedC2Alpha D r₀ →ₗ[ℝ] WeightedC0Alpha D r₀ where
  toFun η :=
    { toFun := fun x ↦ @ite _ (x ∈ D.domain) (Classical.propDecidable _) (L.eval η x) 0
      zero_outside := fun x hx ↦ by simp [hx]
      bounded := by
        let d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
        let C_pt : ℝ := (n : ℝ) ^ 2 * L.mA + L.mB + |L.c|
        let C_ho : ℝ := (n : ℝ) ^ 2 * (L.mA + L.kA) + L.mB * d_r + L.kB + |L.c| * d_r
        have hbd := chartEllipticOp_chart_bounds L η
        have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
          closedBall_subset_closedBall (by linarith [r₀.pos])
        refine ⟨max C_pt C_ho * ‖η‖, fun x₀ hx₀ ↦ ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩⟩
        · simp only [r₀.mapsTo x₀ hx₀ (hsub hy), ↓reduceIte]
          exact ((hbd x₀ hx₀).1 y hy).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg η))
        · change edist (@ite _ (D.chartMap x₀ y₁ ∈ D.domain) (Classical.propDecidable _) _ 0)
            (@ite _ (D.chartMap x₀ y₂ ∈ D.domain) (Classical.propDecidable _) _ 0) ≤ _
          simp only [r₀.mapsTo x₀ hx₀ (hsub hy₁), r₀.mapsTo x₀ hx₀ (hsub hy₂), ↓reduceIte]
          refine ((hbd x₀ hx₀).2 y₁ hy₁ y₂ hy₂).trans
            (mul_le_mul_of_nonneg_right (ENNReal.coe_le_coe.mpr (Real.toNNReal_le_toNNReal
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg η)))) (by positivity)) }
  map_add' η₁ η₂ := WeightedC0Alpha.ext_on_domain fun x hx ↦ by
    change @ite _ (x ∈ D.domain) (Classical.propDecidable _)
        (L.eval (fun y ↦ η₁ y + η₂ y) x) 0 =
      @ite _ (x ∈ D.domain) (Classical.propDecidable _) (L.eval η₁ x) 0 +
      @ite _ (x ∈ D.domain) (Classical.propDecidable _) (L.eval η₂ x) 0
    simp only [hx, ↓reduceIte]
    exact chartEllipticOp_eval_add L (η₁.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))
      (η₂.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))
  map_smul' a η := WeightedC0Alpha.ext_on_domain fun x hx ↦ by
    change @ite _ (x ∈ D.domain) (Classical.propDecidable _) (L.eval (fun y ↦ a * η y) x) 0 =
      a * @ite _ (x ∈ D.domain) (Classical.propDecidable _) (L.eval η x) 0
    simp only [hx, ↓reduceIte]
    exact chartEllipticOp_eval_smul L (η.contDiffOn.contDiffAt (D.isOpen_domain.mem_nhds hx))

/-- Any `ChartEllipticOp D r₀` defines a continuous linear map
`WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀`. -/
def ChartEllipticOp.toCLM {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) : WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀ :=
  let d_r : ℝ := (2 * r₀.val) ^ (1 / 2 : ℝ)
  let C_pt : ℝ := (n : ℝ) ^ 2 * L.mA + L.mB + |L.c|
  let C_ho : ℝ := (n : ℝ) ^ 2 * (L.mA + L.kA) + L.mB * d_r + L.kB + |L.c| * d_r
  LinearMap.mkContinuous L.toLinearMap (C_pt + C_ho) fun η ↦ by
    have hbd := chartEllipticOp_chart_bounds L η
    have hsub : closedBall (0 : E) r₀.val ⊆ closedBall (0 : E) (2 * r₀.val) :=
      closedBall_subset_closedBall (by linarith [r₀.pos])
    have hCho_nn : 0 ≤ C_ho := by
      dsimp only [C_ho, d_r]
      have := L.hMA; have := L.hKA; have := L.hMb; have := L.hKb; have := r₀.pos; positivity
    refine WeightedC0Alpha.norm_le_of_forall_chartC0AlphaNorm_le _ fun x₀ hx₀ ↦ ?_
    have hne : Nonempty (closedBall (0 : E) r₀.val) := ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
    have h1 : (⨆ y : closedBall (0 : E) r₀.val,
        |(L.toLinearMap η) (D.chartMap x₀ y)|) ≤ C_pt * ‖η‖ := ciSup_le fun y ↦ by
      change |@ite _ (D.chartMap x₀ y.1 ∈ D.domain) (Classical.propDecidable _) _ 0| ≤ _
      simp only [r₀.mapsTo x₀ hx₀ (hsub y.2), ↓reduceIte]; exact (hbd x₀ hx₀).1 y.1 y.2
    have h2 : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        ((L.toLinearMap η).toFun ∘ D.chartMap x₀)) : ℝ) ≤ C_ho * ‖η‖ := by
      have hH : HolderOnWith (C_ho * ‖η‖).toNNReal weightedAlpha
          ((L.toLinearMap η).toFun ∘ D.chartMap x₀) (closedBall (0 : E) r₀.val) :=
        fun y₁ hy₁ y₂ hy₂ ↦ by
          change edist (@ite _ (D.chartMap x₀ y₁ ∈ D.domain) (Classical.propDecidable _) _ 0)
            (@ite _ (D.chartMap x₀ y₂ ∈ D.domain) (Classical.propDecidable _) _ 0) ≤ _
          simp only [r₀.mapsTo x₀ hx₀ (hsub hy₁), r₀.mapsTo x₀ hx₀ (hsub hy₂), ↓reduceIte]
          exact (hbd x₀ hx₀).2 y₁ hy₁ y₂ hy₂
      exact (NNReal.coe_le_coe.mpr hH.holderWith.nnholderNorm_le).trans_eq
        (Real.coe_toNNReal _ (mul_nonneg hCho_nn (norm_nonneg η)))
    change (⨆ y : closedBall (0 : E) r₀.val, |(L.toLinearMap η) (D.chartMap x₀ y)|) +
      (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        ((L.toLinearMap η).toFun ∘ D.chartMap x₀)) : ℝ) ≤ (C_pt + C_ho) * ‖η‖
    linarith

@[simp]
lemma ChartEllipticOp.toCLM_apply {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (L : ChartEllipticOp D r₀) (η : WeightedC2Alpha D r₀) {x : E} (hx : x ∈ D.domain) :
    L.toCLM η x = L.eval η x := by
  dsimp only [ChartEllipticOp.toCLM, LinearMap.mkContinuous_apply, ChartEllipticOp.toLinearMap]
  change @ite _ (x ∈ D.domain) (Classical.propDecidable _) _ 0 = _
  simp only [hx, ↓reduceIte]

/-- Package the divergence-form model operator `modelOp D c` as a `ChartEllipticOp D r₀`. -/
def modelOpChartOp (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (c : ℝ) : ChartEllipticOp D r₀ :=
  let h := exists_modelOp_chart_bounds D hr₀
  let hspec := h.choose_spec.choose_spec.choose_spec
  { A := modelOpA D, b := modelOpB D, c := c
    symm := fun _ hx ↦ isSymmetric_modelOpA D hx
    lam := 1 / 2, Lam := 2, mA := 2, kA := h.choose
    mB := h.choose_spec.choose, kB := h.choose_spec.choose_spec.choose
    hlam := by norm_num, hLam := by norm_num, hMA := by norm_num
    hKA := hspec.1, hMb := hspec.2.1, hKb := hspec.2.2.1
    chart_bounds := hspec.2.2.2 }

@[simp] lemma modelOpChartOp_c (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (c : ℝ) : (modelOpChartOp D hr₀ c).c = c := rfl
@[simp] lemma modelOpChartOp_eval (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (c : ℝ) (η : E → ℝ) (x : E) :
    (modelOpChartOp D hr₀ c).eval η x = modelOp D c η x := rfl
/-- The divergence-form model operator `modelOp D c` as a continuous linear map
`WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀`. -/
def modelOpCLM (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (c : ℝ) :
    WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀ :=
  (modelOpChartOp D hr₀ c).toCLM
@[simp] lemma modelOpCLM_apply (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (c : ℝ) (η : WeightedC2Alpha D r₀) {x : E}
    (hx : x ∈ D.domain) : modelOpCLM D hr₀ c η x = modelOp D c η x :=
  (modelOpChartOp D hr₀ c).toCLM_apply η hx
end ChartEllipticCLM

/-! ### 2. Arzelà–Ascoli, diagonal extraction, chart covers, and local-to-compact Hölder -/

section CompactnessHelpers

private lemma exists_subseq_tendstoUniformlyOn_of_holder
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    {x₀ : E} {ρ M K : ℝ} (hK : 0 ≤ K) {F : ℕ → E → Y}
    (hM : ∀ p, ∀ x ∈ closedBall x₀ ρ, ‖F p x‖ ≤ M)
    (hHol : ∀ p, ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      dist (F p x) (F p y) ≤ K * dist x y ^ (1 / 2 : ℝ)) :
    ∃ (φ : ℕ → ℕ) (G : E → Y), StrictMono φ ∧ ContinuousOn G (closedBall x₀ ρ) ∧
      TendstoUniformlyOn (fun p ↦ F (φ p)) G atTop (closedBall x₀ ρ) := by
  let S : Set E := closedBall x₀ ρ
  have instComp : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ ρ)
  have hF_cont : ∀ p, ContinuousOn (F p) S := fun p ↦ Metric.continuousOn_iff.mpr fun x hx ε hε ↦ by
    refine ⟨(ε / (K + 1)) ^ 2, by positivity, fun y hy hxy ↦ ?_⟩
    have h2 : dist y x ^ (1 / 2 : ℝ) ≤ ε / (K + 1) :=
      (Real.rpow_le_rpow dist_nonneg hxy.le (by norm_num)).trans_eq
        (by rw [← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)])
    have h3 : K * (ε / (K + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact (hHol p y hy x hx).trans_lt ((mul_le_mul_of_nonneg_left h2 hK).trans_lt h3)
  let f : ℕ → BoundedContinuousFunction S Y := fun p ↦
    BoundedContinuousFunction.mkOfBound ⟨S.domRestrict (F p), (hF_cont p).domRestrict⟩ (2 * M)
      fun z w ↦ (dist_le_norm_add_norm _ _).trans (by
        have hz := hM p z.1 z.2; have hw := hM p w.1 w.2
        change ‖F p z.1‖ + ‖F p w.1‖ ≤ 2 * M; linarith)
  have hcomp_cl : IsCompact (closure (range f)) := by
    refine BoundedContinuousFunction.arzela_ascoli (closedBall (0 : Y) M)
      (isCompact_closedBall 0 M) (range f) (by
        rintro g z ⟨p, rfl⟩; rw [mem_closedBall_zero_iff]; exact hM p z.1 z.2) fun z ↦ ?_
    rw [Metric.equicontinuousAt_iff_pair]
    intro ε hε
    let δ : ℝ := (ε / (K + 1)) ^ 2 / 2
    refine ⟨Metric.ball z δ, Metric.ball_mem_nhds z (by positivity), ?_⟩
    rintro w₁ hw₁ w₂ hw₂ ⟨_, p, rfl⟩
    have hwdist : dist w₁.1 w₂.1 < 2 * δ := by
      calc dist w₁.1 w₂.1 ≤ dist w₁.1 z.1 + dist z.1 w₂.1 := dist_triangle _ _ _
        _ = dist w₁ z + dist w₂ z := by rw [dist_comm z.1 w₂.1]; rfl
        _ < δ + δ := add_lt_add (mem_ball.mp hw₁) (mem_ball.mp hw₂)
        _ = 2 * δ := by ring
    have hpow : dist w₁.1 w₂.1 ^ (1 / 2 : ℝ) ≤ ε / (K + 1) :=
      (Real.rpow_le_rpow dist_nonneg hwdist.le (by norm_num)).trans_eq (by
        rw [show 2 * δ = (ε / (K + 1)) ^ 2 by dsimp only [δ]; ring,
          ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)])
    have h3 : K * (ε / (K + 1)) < ε := by rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
    exact (hHol p w₁.1 w₁.2 w₂.1 w₂.2).trans_lt ((mul_le_mul_of_nonneg_left hpow hK).trans_lt h3)
  obtain ⟨g, -, φ, hφ_mono, hφ_tend⟩ := hcomp_cl.isSeqCompact (fun p ↦ subset_closure ⟨p, rfl⟩)
  let G : E → Y := fun x ↦ @dite _ (x ∈ S) (Classical.propDecidable _) (fun hx ↦ g ⟨x, hx⟩)
    (fun _ ↦ 0)
  have hG_cont : ContinuousOn G S := by
    rw [continuousOn_iff_continuous_domRestrict,
      show S.domRestrict G = g from funext fun z ↦ by simp [G, z.2]]
    exact g.continuous
  refine ⟨φ, G, hφ_mono, hG_cont, Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hφ_tend) ε hε
  refine Filter.eventually_atTop.mpr ⟨N, fun p hp x hx ↦ ?_⟩
  have hpt : dist (g ⟨x, hx⟩) (f (φ p) ⟨x, hx⟩) ≤ dist g (f (φ p)) := by
    rw [dist_comm, dist_comm g]; exact BoundedContinuousFunction.dist_coe_le_dist (⟨x, hx⟩ : S)
  have hGx : G x = g ⟨x, hx⟩ := by dsimp only [G]; rw [dite_eq_left_of_eq_true (eq_true hx)]
  rw [hGx]; exact hpt.trans_lt (by simpa [dist_comm] using hN p hp)

private lemma exists_diagonal_subseq_tendstoUniformlyOn
    {Y : Type*} [PseudoMetricSpace Y] {S : Set E} (F : ℕ → ℕ → E → Y)
    (hstep : ∀ (m : ℕ) (σ : ℕ → ℕ), StrictMono σ →
      ∃ (τ : ℕ → ℕ) (G : E → Y), StrictMono τ ∧
        TendstoUniformlyOn (fun p ↦ F m (σ (τ p))) G atTop S) :
    ∃ (φ : ℕ → ℕ) (G : ℕ → E → Y), StrictMono φ ∧
      ∀ m : ℕ, TendstoUniformlyOn (fun p ↦ F m (φ p)) (G m) atTop S := by
  let nextStep (m : ℕ) (σ : ℕ → ℕ) : ℕ → ℕ :=
    @dite _ (StrictMono σ) (Classical.propDecidable _)
      (fun hσ ↦ (hstep m σ hσ).choose) (fun _ ↦ id)
  have hnext_mono : ∀ m σ, StrictMono σ → StrictMono (nextStep m σ) := fun m σ hσ ↦ by
    simp only [nextStep, hσ, ↓reduceDIte]; exact (hstep m σ hσ).choose_spec.choose_spec.1
  have hnext_tu : ∀ m σ (hσ : StrictMono σ),
      TendstoUniformlyOn (fun p ↦ F m (σ (nextStep m σ p)))
        (hstep m σ hσ).choose_spec.choose atTop S := fun m σ hσ ↦ by
    simp only [nextStep, hσ, ↓reduceDIte]; exact (hstep m σ hσ).choose_spec.choose_spec.2
  let seq : ℕ → (ℕ → ℕ) :=
    Nat.rec (nextStep 0 id) (fun m prev ↦ prev ∘ nextStep (m + 1) prev)
  have hseq_mono : ∀ m, StrictMono (seq m) := fun m ↦ by
    induction m with
    | zero => exact hnext_mono 0 id strictMono_id
    | succ m ih => exact ih.comp (hnext_mono (m + 1) (seq m) ih)
  let G : ℕ → E → Y := fun m ↦
    match m with
    | 0 => (hstep 0 id strictMono_id).choose_spec.choose
    | m + 1 => (hstep (m + 1) (seq m) (hseq_mono m)).choose_spec.choose
  have hseq_tu : ∀ m, TendstoUniformlyOn (fun p ↦ F m (seq m p)) (G m) atTop S := fun m ↦ by
    cases m with
    | zero => exact hnext_tu 0 id strictMono_id
    | succ m => exact hnext_tu (m + 1) (seq m) (hseq_mono m)
  let tail (m : ℕ) : ℕ → (ℕ → ℕ) :=
    Nat.rec id (fun d prev ↦ prev ∘ nextStep (m + d + 1) (seq (m + d)))
  have htail_mono : ∀ m d, StrictMono (tail m d) := fun m d ↦ by
    induction d with
    | zero => exact strictMono_id
    | succ d ih => exact ih.comp (hnext_mono (m + d + 1) (seq (m + d)) (hseq_mono (m + d)))
  have htail_eq : ∀ m d, seq (m + d) = seq m ∘ tail m d := fun m d ↦ by
    induction d with
    | zero => rfl
    | succ d ih =>
      change seq (m + d) ∘ nextStep (m + d + 1) (seq (m + d)) =
        seq m ∘ (tail m d ∘ nextStep (m + d + 1) (seq (m + d)))
      rw [ih]; rfl
  refine ⟨fun k ↦ seq k k, G, strictMono_nat_of_lt_succ fun k ↦
    (hseq_mono k) (lt_of_lt_of_le (Nat.lt_succ_self k)
      ((hnext_mono (k + 1) (seq k) (hseq_mono k)).id_le (k + 1))),
    fun m ↦ Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp (hseq_tu m) ε hε)
  refine Filter.eventually_atTop.mpr ⟨max N m, fun p hp x hx ↦ ?_⟩
  have hφ_eq : seq p p = seq m (tail m (p - m) p) := by
    have heq := congrArg (fun f : ℕ → ℕ ↦ f p) (htail_eq m (p - m))
    rwa [Nat.add_sub_cancel' ((le_max_right N m).trans hp)] at heq
  dsimp only; rw [hφ_eq]
  exact hN (tail m (p - m) p)
    (((le_max_left N m).trans hp).trans ((htail_mono m (p - m)).id_le p)) x hx

private lemma exists_countable_chart_cover_radius (D : SmoothStrictlyConvexDomain n)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ x_seq : ℕ → E, (∀ m, x_seq m ∈ D.domain) ∧
      ∀ x ∈ D.domain, ∃ m, x ∈ D.chartMap (x_seq m) '' ball (0 : E) ρ := by
  let U : E → Set E := fun x₀ ↦ D.chartMap x₀ '' ball (0 : E) ρ
  have hU_open : ∀ x₀ ∈ D.domain, IsOpen (U x₀) := fun x₀ hx₀ ↦ by
    have hSU := isUnit_chartInvSqrt_inv hx₀
    let invChart : E → E := fun x ↦ Ring.inverse (D.chartInvSqrt x₀) (x - x₀)
    have hpre : U x₀ = invChart ⁻¹' ball (0 : E) ρ := by
      ext x; constructor
      · rintro ⟨y, hy, rfl⟩
        have hL : invChart (D.chartMap x₀ y) = y := by
          dsimp only [invChart]; rw [chartMap_eq, add_sub_cancel_left]
          simpa [ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun (Ring.inverse_mul_cancel _ hSU) y
        simpa [hL] using hy
      · intro hx; refine ⟨invChart x, hx, ?_⟩
        have hR : D.chartInvSqrt x₀ (invChart x) = x - x₀ := by
          simpa [invChart, ContinuousLinearMap.comp_apply] using
            DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU) (x - x₀)
        rw [chartMap_eq, hR, add_sub_cancel]
    rw [hpre]
    exact isOpen_ball.preimage
      ((Ring.inverse (D.chartInvSqrt x₀)).continuous.comp (continuous_id.sub continuous_const))
  obtain ⟨T, hT_sub, hT_cnt, hT_eq⟩ :=
    TopologicalSpace.isOpen_biUnion_countable D.domain U hU_open
  have hcov : D.domain ⊆ ⋃ x₀ ∈ D.domain, U x₀ := fun x hx ↦
    mem_biUnion hx ⟨0, mem_ball_self hρ, D.chartMap_zero x⟩
  obtain ⟨x_init, hx_init⟩ := D.nonempty
  have hx_mem : x_init ∈ ⋃ x₀ ∈ T, U x₀ := by rw [hT_eq]; exact hcov hx_init
  simp only [mem_iUnion, exists_prop] at hx_mem
  obtain ⟨x_t, hx_t, -⟩ := hx_mem
  obtain ⟨x_seq, hx_seq_range⟩ := hT_cnt.exists_eq_range ⟨x_t, hx_t⟩
  refine ⟨x_seq, fun m ↦ hT_sub (by rw [hx_seq_range]; exact mem_range_self m), fun x hx ↦ ?_⟩
  have hx' : x ∈ ⋃ x₀ ∈ T, U x₀ := by rw [hT_eq]; exact hcov hx
  simp only [mem_iUnion, exists_prop] at hx'
  obtain ⟨x₀, hx₀T, hxU⟩ := hx'; rw [hx_seq_range] at hx₀T; obtain ⟨m, rfl⟩ := hx₀T; exact ⟨m, hxU⟩

private lemma exists_holderOnWith_of_locally_holderOn
    {Y : Type*} [NormedAddCommGroup Y] {K : Set E} (hK : IsCompact K)
    {F : E → Y} (hF_cont : ContinuousOn F K) {α : ℝ≥0} (hα : 0 < (α : ℝ))
    (hloc : ∀ x ∈ K, ∃ r > 0, ∃ C : ℝ≥0, HolderOnWith C α F (ball x r)) :
    ∃ C : ℝ≥0, HolderOnWith C α F K := by
  by_cases hne : K.Nonempty
  · choose r hr C hC using hloc
    let r_of (x : E) : ℝ :=
      @dite _ (x ∈ K) (Classical.propDecidable _) (fun hx ↦ r x hx) (fun _ ↦ 1)
    let C_of (x : E) : ℝ≥0 :=
      @dite _ (x ∈ K) (Classical.propDecidable _) (fun hx ↦ C x hx) (fun _ ↦ 0)
    have hr_pos : ∀ x ∈ K, 0 < r_of x := fun x hx ↦ by simp [r_of, hx, hr x hx]
    have hC_loc : ∀ x ∈ K, HolderOnWith (C_of x) α F (ball x (r_of x)) := fun x hx ↦ by
      simp [r_of, C_of, hx, hC x hx]
    obtain ⟨t_set, ht_sub_s, ht_fin, hcov_s⟩ := hK.elim_finite_subcover_image
      (c := fun x ↦ ball x (r_of x / 2)) (fun _ _ ↦ isOpen_ball)
      fun x hx ↦ mem_biUnion hx (mem_ball_self (half_pos (hr_pos x hx)))
    let t : Finset E := ht_fin.toFinset
    have ht_sub : ∀ x ∈ t, x ∈ K := fun x hx ↦ ht_sub_s (ht_fin.mem_toFinset.mp hx)
    have hcov : K ⊆ ⋃ x ∈ t, ball x (r_of x / 2) := fun x hx ↦ by
      have hx' := hcov_s hx; simp only [mem_iUnion, exists_prop] at hx' ⊢
      obtain ⟨a, ha, hba⟩ := hx'; exact ⟨a, ht_fin.mem_toFinset.mpr ha, hba⟩
    have ht_ne : t.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hne
      have hx₀' := hcov hx₀; simp only [mem_iUnion, exists_prop] at hx₀'
      obtain ⟨a, ha, -⟩ := hx₀'; exact ⟨a, ha⟩
    obtain ⟨M', hM'⟩ := hK.exists_bound_of_continuousOn hF_cont
    let M : ℝ := max M' 0
    have hM_nn : 0 ≤ M := le_max_right _ _
    let δ : ℝ := t.inf' ht_ne (fun x ↦ r_of x / 2)
    have hδ : 0 < δ := (Finset.lt_inf'_iff ht_ne).mpr fun x hx ↦ half_pos (hr_pos x (ht_sub x hx))
    let C_glob : ℝ := max (t.sup' ht_ne fun x ↦ (C_of x : ℝ)) (2 * M * δ ^ (-(α : ℝ)))
    refine ⟨C_glob.toNNReal, holderOnWith_iff_dist_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    rw [Real.coe_toNNReal _ (le_max_of_le_right (by positivity))]
    by_cases hlt : dist y₁ y₂ < δ
    · have hy₁' := hcov hy₁; simp only [mem_iUnion, exists_prop] at hy₁'
      obtain ⟨a, ha, hy₁a⟩ := hy₁'
      have haK : a ∈ K := ht_sub a ha
      have hδ_le : δ ≤ r_of a / 2 := Finset.inf'_le (f := fun x ↦ r_of x / 2) ha
      have hy₁_b : y₁ ∈ ball a (r_of a) := by rw [mem_ball] at hy₁a ⊢; linarith [hr_pos a haK]
      have hy₂_b : y₂ ∈ ball a (r_of a) := by
        rw [mem_ball] at hy₁a ⊢
        calc dist y₂ a ≤ dist y₂ y₁ + dist y₁ a := dist_triangle _ _ _
          _ = dist y₁ y₂ + dist y₁ a := by rw [dist_comm y₂ y₁]
          _ < δ + r_of a / 2 := add_lt_add hlt hy₁a
          _ ≤ r_of a := by linarith
      exact ((hC_loc a haK).dist_le hy₁_b hy₂_b).trans (mul_le_mul_of_nonneg_right
        ((Finset.le_sup' (f := fun x ↦ (C_of x : ℝ)) ha).trans (le_max_left _ _))
        (Real.rpow_nonneg dist_nonneg _))
    · have hpow : δ ^ (α : ℝ) ≤ dist y₁ y₂ ^ (α : ℝ) :=
        Real.rpow_le_rpow hδ.le (le_of_not_gt hlt) hα.le
      have hcancel : δ ^ (-(α : ℝ)) * δ ^ (α : ℝ) = 1 := by
        rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
      calc dist (F y₁) (F y₂) ≤ ‖F y₁‖ + ‖F y₂‖ := dist_le_norm_add_norm _ _
        _ ≤ 2 * M := by linarith [(hM' y₁ hy₁).trans (le_max_left M' 0),
            (hM' y₂ hy₂).trans (le_max_left M' 0)]
        _ = (2 * M * δ ^ (-(α : ℝ))) * δ ^ (α : ℝ) := by rw [mul_assoc, hcancel, mul_one]
        _ ≤ C_glob * dist y₁ y₂ ^ (α : ℝ) :=
            (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
              (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg dist_nonneg _))
  · refine ⟨0, ?_⟩; rw [not_nonempty_iff_eq_empty.mp hne]; intro _ h; exact False.elim h

end CompactnessHelpers

/-! ### 3. Global solvability of `modelOpCLM` via exhaustion and Arzelà–Ascoli -/

section ModelSolvability

private lemma modelOpCLM_surjective_zero (D : SmoothStrictlyConvexDomain 0)
    {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) {c : ℝ} (hc : 0 < c) :
    Function.Surjective (modelOpCLM D hr₀ c) := by
  intro f
  let E0 := EuclideanSpace ℝ (Fin 0)
  let ηFun : E0 → ℝ := fun x ↦ -c⁻¹ * f x
  have hη_const : ηFun = fun _ ↦ ηFun 0 := funext fun x ↦ congrArg ηFun (Subsingleton.elim x 0)
  have hη_cd : ContDiffOn ℝ 2 ηFun D.domain := by rw [hη_const]; exact contDiffOn_const
  have hη_zero : ∀ x ∉ D.domain, ηFun x = 0 := fun x hx ↦ by simp [ηFun, f.zero_outside x hx]
  have hη_bd : ∃ M : ℝ, ∀ x₀ ∈ D.domain,
      (∀ y ∈ closedBall (0 : E0) r₀.val, |ηFun (D.chartMap x₀ y)| ≤ M) ∧
      (∀ y ∈ closedBall (0 : E0) r₀.val, ‖fderiv ℝ (ηFun ∘ D.chartMap x₀) y‖ ≤ M) ∧
      (∀ y ∈ closedBall (0 : E0) r₀.val, ‖iteratedFDeriv ℝ 2 (ηFun ∘ D.chartMap x₀) y‖ ≤ M) ∧
      HolderOnWith M.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (ηFun ∘ D.chartMap x₀))
        (closedBall (0 : E0) r₀.val) := by
    refine ⟨c⁻¹ * ‖f‖, fun x₀ _ ↦ ?_⟩
    have hcomp : ηFun ∘ D.chartMap x₀ = fun _ ↦ ηFun 0 :=
      funext fun y ↦ congrArg ηFun (Subsingleton.elim _ 0)
    refine ⟨fun y _ ↦ ?_, fun y _ ↦ ?_, fun y _ ↦ ?_, fun y₁ _ y₂ _ ↦ ?_⟩
    · simp only [ηFun, abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hc)]
      exact mul_le_mul_of_nonneg_left (f.abs_apply_le_norm _) (inv_nonneg.mpr hc.le)
    · rw [hcomp, fderiv_const_apply, norm_zero]; positivity
    · rw [hcomp, iteratedFDeriv_const_of_ne (by norm_num : 2 ≠ 0), Pi.zero_apply, norm_zero]
      positivity
    · rw [Subsingleton.elim y₁ y₂, edist_self]; exact bot_le
  let η : WeightedC2Alpha D r₀ :=
    { toFun := ηFun, zero_outside := hη_zero, contDiffOn := hη_cd, bounded := hη_bd }
  refine ⟨η, WeightedC0Alpha.ext_on_domain fun x hx ↦ ?_⟩
  rw [modelOpCLM_apply D hr₀ c η hx]
  have htr : LinearMap.trace ℝ E0 ((modelOpA D x ∘L fderiv ℝ (∇ η.toFun) x).toLinearMap) = 0 := by
    rw [LinearMap.trace_eq_matrix_trace ℝ (EuclideanSpace.basisFun (Fin 0) ℝ).toBasis]; simp
  have hgrad0 : ∇ η.toFun x = 0 := Subsingleton.elim _ _
  change LinearMap.trace ℝ E0 ((modelOpA D x ∘L fderiv ℝ (∇ η.toFun) x).toLinearMap) +
    ⟪modelOpB D x, ∇ η.toFun x⟫_ℝ - c * (-c⁻¹ * f x) = f x
  rw [htr, hgrad0, inner_zero_right, zero_add, zero_sub,
    show -(c * (-c⁻¹ * f x)) = (c * c⁻¹) * f x by ring, mul_inv_cancel₀ hc.ne', one_mul]

/-- Local `C^{2,1/2}` Schauder estimate on `closedBall 0 (r₀/4)` and `C²` interpolation on
`closedBall 0 (r₀/8)` for smooth solutions `g` of `modelOp D c g = mollifyWeighted f ε` on an
open subdomain `U ⊆ D.domain`. -/
private lemma modelOp_local_chart_schauder {m : ℕ} (D : SmoothStrictlyConvexDomain (m + 1))
    {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) {c : ℝ} (hc : 0 < c) :
    ∃ C_loc : ℝ, 0 ≤ C_loc ∧
      ∀ (f : WeightedC0Alpha D r₀) (U : Opens (EuclideanSpace ℝ (Fin (m + 1))))
        (_hU_sub : (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ D.domain)
        {ε : ℝ} (hε : 0 < ε) {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ContDiffOn ℝ ∞ g U →
        (∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))),
          modelOp D c g x = mollifyWeighted D r₀ f hε x) →
        (∀ x ∈ (U : Set (EuclideanSpace ℝ (Fin (m + 1)))), |g x| ≤ c⁻¹ * ‖f‖) →
        ∀ x₀ ∈ D.domain,
          D.chartMap x₀ '' closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r₀.val / 2) ⊆
            (U : Set (EuclideanSpace ℝ (Fin (m + 1)))) →
          ε * ‖Ring.inverse (D.chartInvSqrt x₀)‖ ≤ r₀.val / 2 →
          let M₀ := c⁻¹ * ‖f‖
          let H_loc := C_loc * (M₀ + ‖f‖)
          let r16 := r₀.val / 16
          ContDiffOn ℝ ∞ (g ∘ D.chartMap x₀)
            (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) (r₀.val / 2)) ∧
          HolderOnWith H_loc.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀))
            (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r₀.val / 4)) ∧
          (∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) (r₀.val / 8),
            ‖fderiv ℝ (g ∘ D.chartMap x₀) y‖ ≤ 2 * M₀ / r16 + H_loc * r16 ^ (3 / 2 : ℝ) ∧
            ‖iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀) y‖ ≤
              2 * M₀ / r16 ^ 2 + 3 * H_loc * r16 ^ (1 / 2 : ℝ)) := by
  let E' := EuclideanSpace ℝ (Fin (m + 1))
  let L₀ : ChartEllipticOp D r₀ := modelOpChartOp D hr₀ c
  have hr₀_pos : 0 < r₀.val := r₀.pos
  let r4 : ℝ := r₀.val / 4; let r8 : ℝ := r₀.val / 8; let r16 : ℝ := r₀.val / 16
  have hr4_pos : 0 < r4 := by positivity
  have hr16_pos : 0 < r16 := by positivity
  obtain ⟨C_loc, hCloc_nn, hLoc⟩ :=
    exists_holderOnWith_iteratedFDeriv_two_closedBall_innerDrift (m := m) weightedAlpha_pos
      weightedAlpha_lt_one hr4_pos L₀.lam (max L₀.Lam L₀.mA) L₀.kA.toNNReal L₀.mB.toNNReal
      L₀.kB.toNNReal c
  refine ⟨C_loc, hCloc_nn, fun f U hU_sub ε hε g hg_sm hg_pde hg_bd x₀ hx₀ hUk hεk ↦ ?_⟩
  have hf_nn : 0 ≤ ‖f‖ := norm_nonneg f
  let M₀ : ℝ := c⁻¹ * ‖f‖; have hM₀_nn : 0 ≤ M₀ := by positivity
  let H_loc : ℝ := C_loc * (M₀ + ‖f‖); have hHloc_nn : 0 ≤ H_loc := by positivity
  have h2r4 : 2 * r4 = r₀.val / 2 := by dsimp only [r4]; ring
  have hBsub_half : ball (0 : E') (2 * r4) ⊆ closedBall (0 : E') (r₀.val / 2) := by
    rw [h2r4]; exact ball_subset_closedBall
  have hBsub_r0 : ball (0 : E') (2 * r4) ⊆ closedBall (0 : E') r₀.val :=
    hBsub_half.trans (closedBall_subset_closedBall (by linarith))
  have hcd_inf : ContDiffOn ℝ ∞ (g ∘ D.chartMap x₀) (ball (0 : E') (r₀.val / 2)) :=
    hg_sm.comp (D.contDiff_chartMap x₀).contDiffOn fun y hy ↦
      hUk ⟨y, ball_subset_closedBall hy, rfl⟩
  have hcd2 : ContDiffOn ℝ 2 (g ∘ D.chartMap x₀) (ball (0 : E') (2 * r4)) := by
    rw [h2r4]; exact hcd_inf.of_le (by simp)
  let Sinv := Ring.inverse (D.chartInvSqrt x₀)
  let Ac : E' → E' →L[ℝ] E' := fun y ↦ Sinv ∘L L₀.A (D.chartMap x₀ y) ∘L Sinv
  let bc : E' → E' := fun y ↦ Sinv (L₀.b (D.chartMap x₀ y))
  have hLcb := L₀.chart_bounds x₀ hx₀
  have hEll : PDE.UniformlyEllipticOn (ball (0 : E') (2 * r4))
      (fun y ↦ operatorMatrix (Ac y)) L₀.lam (max L₀.Lam L₀.mA) :=
    uniformlyEllipticOn_operatorMatrix L₀.hlam (L₀.hLam.trans (le_max_left _ _))
      fun y hy ↦ ⟨fun w ↦ ((hLcb.1 y (hBsub_r0 hy)).1 w).1,
        (hLcb.1 y (hBsub_r0 hy)).2.1.trans (le_max_right _ _)⟩
  have hKa : ∀ i j, HolderOnWith L₀.kA.toNNReal weightedAlpha
      (fun y ↦ operatorMatrix (Ac y) i j) (ball (0 : E') (2 * r4)) := fun i j ↦
    (holderOnWith_operatorMatrix_entry hLcb.2.1 i j).mono hBsub_r0
  have hbM : ∀ y ∈ ball (0 : E') (2 * r4), ‖bc y‖ ≤ L₀.mB.toNNReal := fun y hy ↦ by
    rw [Real.coe_toNNReal _ L₀.hMb]; exact (hLcb.1 y (hBsub_r0 hy)).2.2
  have hbH : HolderOnWith L₀.kB.toNNReal weightedAlpha bc (ball (0 : E') (2 * r4)) :=
    hLcb.2.2.mono hBsub_r0
  have hMu : ∀ y ∈ ball (0 : E') (2 * r4), |(g ∘ D.chartMap x₀) y| ≤ M₀.toNNReal := fun y hy ↦ by
    rw [Real.coe_toNNReal _ hM₀_nn]; exact hg_bd _ (hUk ⟨y, hBsub_half hy, rfl⟩)
  have hV : ∀ ρ < 2 * r4, ∃ V : ℝ≥0, HolderOnWith V weightedAlpha
      (iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀)) (closedBall (0 : E') ρ) := fun ρ hρ ↦ by
    by_cases hρ_pos : 0 < ρ
    · have hcd_d2 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (g ∘ D.chartMap x₀)))
          (ball (0 : E') (r₀.val / 2)) :=
        (hcd_inf.fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)).fderiv_of_isOpen
          (m := ∞) isOpen_ball (by simp)
      have hcd_d3 : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (fderiv ℝ (g ∘ D.chartMap x₀))))
          (ball (0 : E') (r₀.val / 2)) := hcd_d2.fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)
      have hsub_ρ : closedBall (0 : E') ρ ⊆ ball (0 : E') (r₀.val / 2) :=
        closedBall_subset_ball (h2r4 ▸ hρ)
      obtain ⟨L', hL'⟩ := (isCompact_closedBall (0 : E') ρ).exists_bound_of_continuousOn
        (hcd_d3.continuousOn.mono hsub_ρ)
      have hH2 := holderOnWith_closedBall_of_norm_fderiv_le hρ_pos
        (fun y hy ↦ (hcd_d2.differentiableOn (by simp) y (hsub_ρ hy)).differentiableAt
          (isOpen_ball.mem_nhds (hsub_ρ hy)))
        (le_max_right _ _) (fun y hy ↦ (hL' y hy).trans (le_max_left _ _))
      refine ⟨(max L' 0 * (2 * ρ) ^ (1 / 2 : ℝ)).toNNReal,
        holderOnWith_iff_dist_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
      rw [← dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two]
      exact hH2.dist_le hy₁ hy₂
    · refine ⟨0, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
      have h0 : ∀ y ∈ closedBall (0 : E') ρ, y = 0 := fun y hy ↦ by
        rw [mem_closedBall, dist_zero_right] at hy
        exact norm_eq_zero.mp (le_antisymm (hy.trans (le_of_not_gt hρ_pos)) (norm_nonneg _))
      rw [h0 y₁ hy₁, h0 y₂ hy₂, edist_self]; exact bot_le
  have hS_sym : (D.chartInvSqrt x₀).toLinearMap.IsSymmetric :=
    isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀)
  have hSinv_sym : Sinv.toLinearMap.IsSymmetric :=
    isSymmetric_ringInverse hS_sym (isUnit_chartInvSqrt_inv hx₀)
  have hOp_eq : ∀ y ∈ ball (0 : E') (2 * r4),
      ∑ i, ∑ j, operatorMatrix (Ac y) i j • fderiv ℝ (fderiv ℝ (g ∘ D.chartMap x₀)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ⟪bc y, ∇ (g ∘ D.chartMap x₀) y⟫_ℝ - c * (g ∘ D.chartMap x₀) y =
      mollifyWeighted D r₀ f hε (D.chartMap x₀ y) := fun y hy ↦ by
    have hxU : D.chartMap x₀ y ∈ (U : Set E') := hUk ⟨y, hBsub_half hy, rfl⟩
    have hg_at : ContDiffAt ℝ 2 g (D.chartMap x₀ y) :=
      (hg_sm.of_le (by simp)).contDiffAt (U.isOpen.mem_nhds hxU)
    have hch_at : ContDiffAt ℝ 2 (g ∘ D.chartMap x₀) y :=
      hg_at.comp y ((D.contDiff_chartMap x₀).of_le (by simp)).contDiffAt
    have hAc_sym : (Ac y).toLinearMap.IsSymmetric :=
      isSymmetric_conj_symmetric hSinv_sym (L₀.symm _ (hU_sub hxU))
    rw [← hg_pde _ hxU, ← modelOpChartOp_eval D hr₀ c, L₀.eval_chartMap hx₀ hg_at,
      trace_comp_fderiv_gradient_eq_sum hAc_sym hch_at]; rfl
  have hOp : HolderOnWith ‖f‖.toNNReal weightedAlpha
      (fun y ↦ ∑ i, ∑ j, operatorMatrix (Ac y) i j • fderiv ℝ (fderiv ℝ (g ∘ D.chartMap x₀)) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) +
        ⟪bc y, ∇ (g ∘ D.chartMap x₀) y⟫_ℝ - c * (g ∘ D.chartMap x₀) y)
      (ball (0 : E') (2 * r4)) :=
    holderOnWith_iff_dist_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [hOp_eq y₁ hy₁, hOp_eq y₂ hy₂]
      exact (holderOnWith_mollifyWeighted_chart D r₀ f hx₀ hε hεk).dist_le
        (hBsub_half hy₁) (hBsub_half hy₂)
  have hHol_r4 : HolderOnWith H_loc.toNNReal weightedAlpha
      (iteratedFDeriv ℝ 2 (g ∘ D.chartMap x₀)) (closedBall (0 : E') r4) := by
    have hres := hLoc hEll hKa hbM hbH hcd2 hMu hV hOp
    have hcoe : (C_loc * ((M₀.toNNReal : ℝ) + (‖f‖.toNNReal : ℝ))).toNNReal = H_loc.toNNReal := by
      rw [Real.coe_toNNReal _ hM₀_nn, Real.coe_toNNReal _ hf_nn]
    rwa [hcoe] at hres
  refine ⟨hcd_inf, hHol_r4, fun y hy ↦ ?_⟩
  have hcb_sub2 : closedBall y (2 * r16) ⊆ closedBall (0 : E') r4 := fun z hz ↦ by
    rw [mem_closedBall, dist_zero_right]
    have hy_n : ‖y‖ ≤ r8 := by simpa [mem_closedBall, dist_zero_right, r8] using hy
    have hzy : ‖z - y‖ ≤ 2 * r16 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by simpa [sub_add_cancel] using norm_add_le (z - y) y
    dsimp only [r4, r8, r16] at hy_n hzy ⊢; linarith
  have hcb_sub1 : closedBall y r16 ⊆ closedBall (0 : E') r4 :=
    (closedBall_subset_closedBall (by linarith)).trans hcb_sub2
  have hM' : ∀ z ∈ closedBall (0 : E') r4, ‖(g ∘ D.chartMap x₀) z‖ ≤ M₀ := fun z hz ↦ by
    rw [Real.norm_eq_abs]
    exact hg_bd _ (hUk ⟨z, closedBall_subset_closedBall (by dsimp only [r4]; linarith) hz, rfl⟩)
  have hcd2' : ContDiffOn ℝ 2 (g ∘ D.chartMap x₀) (ball (0 : E') (r₀.val / 2)) :=
    hcd_inf.of_le (by simp)
  have h1 := hHol_r4.norm_fderiv_le_of_contDiffOn isOpen_ball hcd2'
    (closedBall_subset_ball (by dsimp only [r4]; linarith)) hM' hr16_pos hcb_sub1
  have h2 := hHol_r4.norm_iteratedFDeriv_two_le_of_contDiffOn isOpen_ball hcd2'
    (closedBall_subset_ball (by dsimp only [r4]; linarith)) hM' hr16_pos hcb_sub2
  rw [Real.coe_toNNReal _ hHloc_nn, show (weightedAlpha : ℝ) = 1 / 2 from rfl] at h1 h2
  refine ⟨h1.trans ?_, h2⟩
  rw [show (1 + 1 / 2 : ℝ) = 3 / 2 by norm_num]
  have hnn : 0 ≤ M₀ / r16 := by positivity
  have h2M : 2 * M₀ / r16 = 2 * (M₀ / r16) := by ring
  dsimp only [M₀, H_loc, r16] at hnn h2M ⊢; linarith

/-- Transfer local `1/2`-Hölder continuity of the Hessian from a countable `r8`-chart cover to
every compact subball `closedBall 0 ρ` (`ρ < r₀.val`) in any Blaschke chart `x₀`. -/
private lemma local_holder_chart_transfer {m : ℕ} (D : SmoothStrictlyConvexDomain (m + 1))
    {r₀ : D.ChartRadius} {η_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hη_c2 : ContDiffOn ℝ 2 η_lim D.domain)
    {r8 H_loc : ℝ} (hHloc_nn : 0 ≤ H_loc)
    {x_seq : ℕ → EuclideanSpace ℝ (Fin (m + 1))} (hx_dom : ∀ j, x_seq j ∈ D.domain)
    (hx_cover : ∀ x ∈ D.domain,
      ∃ j, x ∈ D.chartMap (x_seq j) '' ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r8)
    (hHol_cover : ∀ j,
      ContDiffOn ℝ 2 (η_lim ∘ D.chartMap (x_seq j))
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r8) ∧
      HolderOnWith H_loc.toNNReal weightedAlpha
        (iteratedFDeriv ℝ 2 (η_lim ∘ D.chartMap (x_seq j)))
        (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r8)) :
    ∀ x₀ ∈ D.domain, ∀ ρ < r₀.val, ∃ V : ℝ≥0,
      HolderOnWith V weightedAlpha (iteratedFDeriv ℝ 2 (η_lim ∘ D.chartMap x₀))
        (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) ρ) := by
  let E' := EuclideanSpace ℝ (Fin (m + 1))
  intro x₀ hx₀ ρ hρ
  have hsub_r0 : closedBall (0 : E') ρ ⊆ ball (0 : E') r₀.val := closedBall_subset_ball hρ
  have hcd_x0 : ContDiffOn ℝ 2 (η_lim ∘ D.chartMap x₀) (ball (0 : E') r₀.val) :=
    hη_c2.comp ((D.contDiff_chartMap x₀).of_le (by simp)).contDiffOn fun z hz ↦
      r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos])
        (ball_subset_closedBall hz))
  have hF_cont : ContinuousOn (iteratedFDeriv ℝ 2 (η_lim ∘ D.chartMap x₀))
      (closedBall (0 : E') ρ) :=
    ((hcd_x0.continuousOn_iteratedFDerivWithin (by simp) isOpen_ball.uniqueDiffOn).congr
      fun z hz ↦ (iteratedFDerivWithin_of_isOpen 2 isOpen_ball hz).symm).mono hsub_r0
  refine exists_holderOnWith_of_locally_holderOn (isCompact_closedBall 0 ρ) hF_cont
    (show (0 : ℝ) < weightedAlpha from weightedAlpha_pos) fun y hy ↦ ?_
  have hxy : D.chartMap x₀ y ∈ D.domain :=
    r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos])
      (ball_subset_closedBall (hsub_r0 hy)))
  obtain ⟨j, z₀, hz₀, hzx⟩ := hx_cover _ hxy
  have hSU_j := isUnit_chartInvSqrt_inv (hx_dom j)
  let M_tr : E' →L[ℝ] E' := Ring.inverse (D.chartInvSqrt (x_seq j)) ∘L D.chartInvSqrt x₀
  let T_tr : E' → E' := fun w ↦ z₀ + M_tr (w - y)
  have hT_eq : ∀ w : E', D.chartMap (x_seq j) (T_tr w) = D.chartMap x₀ w := fun w ↦ by
    have hR : D.chartInvSqrt (x_seq j) (M_tr (w - y)) = D.chartInvSqrt x₀ (w - y) := by
      simpa [M_tr, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU_j) (D.chartInvSqrt x₀ (w - y))
    dsimp only [T_tr]; rw [chartMap_eq, chartMap_eq] at hzx ⊢
    rw [map_add, hR, map_sub,
      show x_seq j + (D.chartInvSqrt (x_seq j) z₀ + (D.chartInvSqrt x₀ w - D.chartInvSqrt x₀ y)) =
        (x_seq j + D.chartInvSqrt (x_seq j) z₀) + D.chartInvSqrt x₀ w -
        D.chartInvSqrt x₀ y by abel, hzx]; abel
  have hT_cont : Continuous T_tr :=
    continuous_const.add (M_tr.continuous.comp (continuous_id.sub continuous_const))
  have hpre_open : IsOpen (T_tr ⁻¹' ball (0 : E') r8) := isOpen_ball.preimage hT_cont
  obtain ⟨δ, hδ_pos, hδ_sub⟩ :=
    Metric.isOpen_iff.mp hpre_open y (by simpa [T_tr] using hz₀)
  let C_tr : ℝ := H_loc * ‖M_tr‖ ^ 2 * ‖M_tr‖ ^ (1 / 2 : ℝ)
  refine ⟨δ, hδ_pos, C_tr.toNNReal, holderOnWith_iff_dist_le.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  rw [Real.coe_toNNReal _ (by positivity)]
  have hcomp_eq : η_lim ∘ D.chartMap x₀ = (η_lim ∘ D.chartMap (x_seq j)) ∘ T_tr :=
    funext fun w ↦ by simp [Function.comp_apply, hT_eq w]
  have hT_aff : ∀ z, T_tr z = (z₀ - M_tr y) + M_tr z := fun z ↦ by
    simp only [T_tr, map_sub]; abel
  have hfd_tr : ∀ w ∈ ball y δ, ∀ u v : E',
      fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap x₀)) w u v =
        fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap (x_seq j))) (T_tr w) (M_tr u) (M_tr v) := by
    intro w hw u v
    have hTw : T_tr w ∈ ball (0 : E') r8 := hδ_sub hw
    have hcd_j : ContDiffAt ℝ 2 (η_lim ∘ D.chartMap (x_seq j)) (T_tr w) :=
      (hHol_cover j).1.contDiffAt (isOpen_ball.mem_nhds hTw)
    have hfd1_ev : fderiv ℝ (η_lim ∘ D.chartMap x₀) =ᶠ[𝓝 w]
        ((fun L : E' →L[ℝ] ℝ ↦ L.comp M_tr) ∘ fderiv ℝ (η_lim ∘ D.chartMap (x_seq j)) ∘ T_tr) := by
      filter_upwards [hpre_open.mem_nhds hTw] with z hz
      have hdj : DifferentiableAt ℝ (η_lim ∘ D.chartMap (x_seq j)) (T_tr z) :=
        ((hHol_cover j).1.contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by norm_num)
      have hT_d : HasFDerivAt T_tr M_tr z := by
        rw [show T_tr = fun a ↦ (z₀ - M_tr y) + M_tr a from funext hT_aff]
        exact (M_tr.hasFDerivAt (x := z)).const_add _
      rw [hcomp_eq]; exact (hdj.hasFDerivAt.comp z hT_d).fderiv
    have hfd2_j : DifferentiableAt ℝ (fderiv ℝ (η_lim ∘ D.chartMap (x_seq j))) (T_tr w) :=
      (hcd_j.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    have hT_dw : HasFDerivAt T_tr M_tr w := by
      rw [show T_tr = fun a ↦ (z₀ - M_tr y) + M_tr a from funext hT_aff]
      exact (M_tr.hasFDerivAt (x := w)).const_add _
    have hpost : HasFDerivAt (fun L : E' →L[ℝ] ℝ ↦ L.comp M_tr)
        ((ContinuousLinearMap.compL ℝ E' E' ℝ).flip M_tr)
        (fderiv ℝ (η_lim ∘ D.chartMap (x_seq j)) (T_tr w)) :=
      ((ContinuousLinearMap.compL ℝ E' E' ℝ).flip M_tr).hasFDerivAt
    rw [hfd1_ev.fderiv_eq, (hpost.comp w (hfd2_j.hasFDerivAt.comp w hT_dw)).fderiv]; rfl
  have hnorm_diff : ‖fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap x₀)) w₁ -
      fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap x₀)) w₂‖ ≤
      ‖M_tr‖ ^ 2 * dist (iteratedFDeriv ℝ 2 (η_lim ∘ D.chartMap (x_seq j)) (T_tr w₁))
        (iteratedFDeriv ℝ 2 (η_lim ∘ D.chartMap (x_seq j)) (T_tr w₂)) := by
    rw [← dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two, dist_eq_norm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [sub_apply, hfd_tr w₁ hw₁ u v, hfd_tr w₂ hw₂ u v]
    let D_diff := fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap (x_seq j))) (T_tr w₁) -
      fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap (x_seq j))) (T_tr w₂)
    change ‖D_diff (M_tr u) (M_tr v)‖ ≤ _
    calc ‖D_diff (M_tr u) (M_tr v)‖
        ≤ (‖D_diff‖ * ‖M_tr u‖) * ‖M_tr v‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
      _ ≤ (‖D_diff‖ * (‖M_tr‖ * ‖u‖)) * (‖M_tr‖ * ‖v‖) := by
          gcongr; exacts [ContinuousLinearMap.le_opNorm _ _, ContinuousLinearMap.le_opNorm _ _]
      _ = ‖M_tr‖ ^ 2 * ‖D_diff‖ * ‖u‖ * ‖v‖ := by ring
  have hdist_T : dist (T_tr w₁) (T_tr w₂) ≤ ‖M_tr‖ * dist w₁ w₂ := by
    rw [dist_eq_norm, dist_eq_norm, show T_tr w₁ - T_tr w₂ = M_tr (w₁ - w₂) by
      simp only [T_tr, add_sub_add_left_eq_sub, ← map_sub, sub_sub_sub_cancel_right]]
    exact ContinuousLinearMap.le_opNorm M_tr (w₁ - w₂)
  have hHol_step := (hHol_cover j).2.dist_le (hδ_sub hw₁) (hδ_sub hw₂)
  rw [Real.coe_toNNReal _ hHloc_nn] at hHol_step
  have hpow_T : dist (T_tr w₁) (T_tr w₂) ^ (weightedAlpha : ℝ) ≤
      ‖M_tr‖ ^ (1 / 2 : ℝ) * dist w₁ w₂ ^ (weightedAlpha : ℝ) := by
    rw [show (weightedAlpha : ℝ) = 1 / 2 from rfl, ← Real.mul_rpow (norm_nonneg M_tr) dist_nonneg]
    exact Real.rpow_le_rpow dist_nonneg hdist_T (by norm_num)
  rw [← dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two, dist_eq_norm]
  calc _ ≤ ‖M_tr‖ ^ 2 * (H_loc * dist (T_tr w₁) (T_tr w₂) ^ (weightedAlpha : ℝ)) :=
        hnorm_diff.trans (mul_le_mul_of_nonneg_left hHol_step (sq_nonneg _))
    _ ≤ ‖M_tr‖ ^ 2 * (H_loc * (‖M_tr‖ ^ (1 / 2 : ℝ) * dist w₁ w₂ ^ (weightedAlpha : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_T hHloc_nn) (sq_nonneg _)
    _ = C_tr * dist w₁ w₂ ^ (weightedAlpha : ℝ) := by dsimp only [C_tr]; ring

private lemma c2_limit_of_tendstoUniformlyOn_jets {m : ℕ} {r8 r_big H_loc : ℝ}
    (hsub : closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r8 ⊆
      ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_big)
    (hHloc_nn : 0 ≤ H_loc)
    {seq : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {lim G0 : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {G1 : EuclideanSpace ℝ (Fin (m + 1)) → (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    {G2 : EuclideanSpace ℝ (Fin (m + 1)) →
      (EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ)}
    (hcd_k : ∀ k, ContDiffOn ℝ ∞ (seq k) (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r_big))
    (hHol_k : ∀ k, HolderOnWith H_loc.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 (seq k))
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r8))
    (h0 : TendstoUniformlyOn seq G0 atTop (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r8))
    (h1 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (seq k)) G1 atTop
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r8))
    (h2 : TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (seq k))) G2 atTop
      (closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r8))
    (hval : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r8, lim y = G0 y) :
    ContDiffOn ℝ 2 lim (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r8) ∧
    (∀ y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r8,
      fderiv ℝ lim y = G1 y ∧ fderiv ℝ (fderiv ℝ lim) y = G2 y) ∧
    HolderOnWith H_loc.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 lim)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r8) := by
  let E' := EuclideanSpace ℝ (Fin (m + 1))
  have hcd1 : ∀ k, ContDiffOn ℝ ∞ (fderiv ℝ (seq k)) (ball (0 : E') r_big) := fun k ↦
    (hcd_k k).fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)
  have hcd2 : ∀ k, ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ (seq k))) (ball (0 : E') r_big) := fun k ↦
    (hcd1 k).fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)
  have hd1 : ∀ y ∈ ball (0 : E') r8, HasFDerivAt lim (G1 y) y := fun y hy ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (h1.mono ball_subset_closedBall)
      (fun k z hz ↦ ((hcd_k k).differentiableOn (by simp) z
        (hsub (ball_subset_closedBall hz))).differentiableAt
          (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz))) |>.hasFDerivAt)
      (fun z hz ↦ by
        rw [hval z (ball_subset_closedBall hz)]
        exact h0.tendsto_at (ball_subset_closedBall hz)) hy
  have hd2 : ∀ y ∈ ball (0 : E') r8, HasFDerivAt G1 (G2 y) y := fun y hy ↦
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (h2.mono ball_subset_closedBall)
      (fun k z hz ↦ ((hcd1 k).differentiableOn (by simp) z
        (hsub (ball_subset_closedBall hz))).differentiableAt
          (isOpen_ball.mem_nhds (hsub (ball_subset_closedBall hz))) |>.hasFDerivAt)
      (fun z hz ↦ h1.tendsto_at (ball_subset_closedBall hz)) hy
  have hG2_cont : ContinuousOn G2 (closedBall (0 : E') r8) :=
    h2.continuousOn (Eventually.of_forall fun k ↦ (hcd2 k).continuousOn.mono hsub).frequently
  have hfd1_eq : EqOn (fderiv ℝ lim) G1 (ball (0 : E') r8) := fun y hy ↦ (hd1 y hy).fderiv
  have hfd2_eq : ∀ y ∈ ball (0 : E') r8, fderiv ℝ (fderiv ℝ lim) y = G2 y := fun y hy ↦ by
    rw [Filter.EventuallyEq.fderiv_eq (Filter.eventually_of_mem (isOpen_ball.mem_nhds hy) hfd1_eq)]
    exact (hd2 y hy).fderiv
  have hcd : ContDiffOn ℝ 2 lim (ball (0 : E') r8) := by
    rw [show (2 : WithTop ℕ∞) = (1 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun y hy ↦ (hd1 y hy).differentiableAt.differentiableWithinAt,
      fun h ↦ by simp at h, ?_⟩
    rw [contDiffOn_congr hfd1_eq, show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun y hy ↦ (hd2 y hy).differentiableAt.differentiableWithinAt, fun h ↦ by simp at h,
      contDiffOn_zero.mpr
        ((hG2_cont.mono ball_subset_closedBall).congr fun y hy ↦ (hd2 y hy).fderiv)⟩
  have hHol : HolderOnWith H_loc.toNNReal weightedAlpha (iteratedFDeriv ℝ 2 lim)
      (ball (0 : E') r8) := holderOnWith_iff_dist_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
    rw [← dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two, hfd2_eq y₁ hy₁, hfd2_eq y₂ hy₂,
      Real.coe_toNNReal _ hHloc_nn]
    refine le_of_tendsto ((h2.tendsto_at (ball_subset_closedBall hy₁)).dist
      (h2.tendsto_at (ball_subset_closedBall hy₂))) (Eventually.of_forall fun k ↦ ?_)
    rw [dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two]
    have hdk := (hHol_k k).dist_le hy₁ hy₂; rwa [Real.coe_toNNReal _ hHloc_nn] at hdk
  exact ⟨hcd, fun y hy ↦ ⟨hfd1_eq hy, hfd2_eq y hy⟩, hHol⟩

private lemma modelOp_eval_eq_of_jet_tendsto {m : ℕ} (D : SmoothStrictlyConvexDomain (m + 1))
    {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) {c : ℝ}
    {x₀ y : EuclideanSpace ℝ (Fin (m + 1))} (hx₀ : x₀ ∈ D.domain) (hx : D.chartMap x₀ y ∈ D.domain)
    {η_lim : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hη_at : ContDiffAt ℝ 2 η_lim (D.chartMap x₀ y))
    {g_k : ℕ → EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {f_k : ℕ → ℝ} {fx : ℝ}
    {v0 : ℝ} {v1 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    {v2 : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ}
    (hv0 : η_lim (D.chartMap x₀ y) = v0)
    (hv1 : fderiv ℝ (η_lim ∘ D.chartMap x₀) y = v1)
    (hv2 : fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap x₀)) y = v2)
    (hlim : Tendsto (fun k ↦ (g_k k (D.chartMap x₀ y), fderiv ℝ (g_k k ∘ D.chartMap x₀) y,
      fderiv ℝ (fderiv ℝ (g_k k ∘ D.chartMap x₀)) y)) atTop (𝓝 (v0, v1, v2)))
    (hlim_rhs : Tendsto f_k atTop (𝓝 fx))
    (hev : ∀ᶠ k in atTop, ContDiffAt ℝ 2 (g_k k) (D.chartMap x₀ y) ∧
      modelOp D c (g_k k) (D.chartMap x₀ y) = f_k k) :
    (modelOpChartOp D hr₀ c).eval η_lim (D.chartMap x₀ y) = fx := by
  let E' := EuclideanSpace ℝ (Fin (m + 1))
  let Jet := ℝ × (E' →L[ℝ] ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ)
  let L₀ : ChartEllipticOp D r₀ := modelOpChartOp D hr₀ c
  let Sinv := Ring.inverse (D.chartInvSqrt x₀)
  let Ac_y : E' →L[ℝ] E' := Sinv ∘L L₀.A (D.chartMap x₀ y) ∘L Sinv
  let bc_y : E' := Sinv (L₀.b (D.chartMap x₀ y))
  have hAc_sym : Ac_y.toLinearMap.IsSymmetric := isSymmetric_conj_symmetric
    (isSymmetric_ringInverse (isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
      (D.posDef_blaschkeMetric hx₀)) (isUnit_chartInvSqrt_inv hx₀)) (L₀.symm _ hx)
  have hch_at : ContDiffAt ℝ 2 (η_lim ∘ D.chartMap x₀) y :=
    hη_at.comp y ((D.contDiff_chartMap x₀).of_le (by simp)).contDiffAt
  let evalJet : Jet → ℝ := fun jet ↦
    (∑ i, ∑ l, coordMatrix Ac_y i l • jet.2.2
      (EuclideanSpace.single i 1) (EuclideanSpace.single l 1)) +
    ⟪bc_y, (InnerProductSpace.toDual ℝ E').symm jet.2.1⟫_ℝ - c * jet.1
  have hcont_sum : ∀ {ι : Type} (s : Finset ι) (h : ι → Jet → ℝ),
      (∀ i ∈ s, Continuous (h i)) → Continuous fun jet ↦ ∑ i ∈ s, h i jet := fun s h hh ↦ by
    induction s using Finset.cons_induction with
    | empty => simpa using continuous_const
    | cons a s _ ih =>
      simp only [Finset.sum_cons]
      exact (hh a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hh i (Finset.mem_cons_of_mem hi))
  have hevalJet_cont : Continuous evalJet := by
    refine Continuous.sub (Continuous.add ?_ ?_) (continuous_const.mul continuous_fst)
    · refine hcont_sum Finset.univ _ fun i _ ↦ hcont_sum Finset.univ _ fun l _ ↦
        (continuous_const_smul (coordMatrix Ac_y i l)).comp
          ((ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single l (1 : ℝ))).continuous.comp
            ((ContinuousLinearMap.apply ℝ (E' →L[ℝ] ℝ)
              (EuclideanSpace.single i (1 : ℝ))).continuous.comp
              (continuous_snd.comp continuous_snd)))
    · exact (innerSL ℝ bc_y).continuous.comp
        ((InnerProductSpace.toDual ℝ E').symm.continuous.comp (continuous_fst.comp continuous_snd))
  have hLHS : L₀.eval η_lim (D.chartMap x₀ y) = evalJet (v0, v1, v2) := by
    rw [L₀.eval_chartMap hx₀ hη_at, trace_comp_fderiv_gradient_eq_sum hAc_sym hch_at]
    dsimp only [evalJet, gradient, Function.comp_apply]; rw [hv0, hv1, hv2]; rfl
  have hlim_lhs := hLHS ▸ hevalJet_cont.continuousAt.tendsto.comp hlim
  have hev_eq : (fun k ↦ evalJet (g_k k (D.chartMap x₀ y), fderiv ℝ (g_k k ∘ D.chartMap x₀) y,
      fderiv ℝ (fderiv ℝ (g_k k ∘ D.chartMap x₀)) y)) =ᶠ[atTop] f_k := by
    filter_upwards [hev] with k ⟨hg_at, hpde⟩
    have hch_at' : ContDiffAt ℝ 2 (g_k k ∘ D.chartMap x₀) y :=
      hg_at.comp y ((D.contDiff_chartMap x₀).of_le (by simp)).contDiffAt
    dsimp only [evalJet]
    rw [← hpde, ← modelOpChartOp_eval D hr₀ c, L₀.eval_chartMap hx₀ hg_at,
      trace_comp_fderiv_gradient_eq_sum hAc_sym hch_at']; rfl
  exact tendsto_nhds_unique hlim_lhs (hlim_rhs.congr' hev_eq.symm)

private lemma modelOpCLM_surjective_succ {m : ℕ} (D : SmoothStrictlyConvexDomain (m + 1))
    {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) {c : ℝ} (hc : 0 < c) :
    Function.Surjective (modelOpCLM D hr₀ c) := by
  intro f
  let E' := EuclideanSpace ℝ (Fin (m + 1))
  let L₀ : ChartEllipticOp D r₀ := modelOpChartOp D hr₀ c
  have hr₀_pos : 0 < r₀.val := r₀.pos
  have hf_nn : 0 ≤ ‖f‖ := norm_nonneg f
  let U : ℕ → Opens E' := fun k ↦
    ⟨{x : E' | D.ρ x < -(1 / ((k : ℝ) + 1))}, isOpen_lt D.smooth.continuous continuous_const⟩
  have hU_cl : ∀ k, closure ((U k : Opens E') : Set E') ⊆ D.domain := fun k x hx ↦ by
    have hle : D.ρ x ≤ -(1 / ((k : ℝ) + 1)) := closure_minimal
      (fun _ hy ↦ show D.ρ _ ≤ _ from le_of_lt hy)
      (isClosed_le D.smooth.continuous continuous_const) hx
    have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    change D.ρ x < 0; linarith
  have hU_exhaust : ∀ K : Set E', IsCompact K → K ⊆ D.domain →
      ∃ N : ℕ, ∀ k ≥ N, K ⊆ ((U k : Opens E') : Set E') := fun K hK hK_sub ↦ by
    by_cases hne : K.Nonempty
    · obtain ⟨x_max, hx_max, hmax⟩ := hK.exists_isMaxOn hne D.smooth.continuous.continuousOn
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (neg_pos.mpr (hK_sub hx_max : D.ρ x_max < 0))
      refine ⟨N, fun k hk x hx ↦ ?_⟩
      have h1 : 1 / ((k : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)
      have h2 : D.ρ x ≤ D.ρ x_max := hmax hx
      change D.ρ x < -(1 / ((k : ℝ) + 1)); linarith [hN]
    · exact ⟨0, fun _ _ x hx ↦ False.elim (hne ⟨x, hx⟩)⟩
  let ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let f_seq : ℕ → E' → ℝ := fun k ↦ mollifyWeighted D r₀ f (hε_pos k)
  choose g_seq hg_smooth hg_bd hg_pde using fun k ↦
    exists_smooth_modelOp_solution_on_compact_sub D (U k)
      (D.bounded.subset (subset_closure.trans (hU_cl k))).isCompact_closure (hU_cl k) hc hf_nn
      (contDiff_mollifyWeighted D r₀ f (hε_pos k)).contDiffOn
      (fun x _ ↦ abs_mollifyWeighted_le D r₀ f (hε_pos k) x)
  obtain ⟨C_loc, hCloc_nn, hLoc⟩ := modelOp_local_chart_schauder D hr₀ hc
  let r4 : ℝ := r₀.val / 4
  let r8 : ℝ := r₀.val / 8
  let r16 : ℝ := r₀.val / 16
  have hr8_pos : 0 < r8 := by positivity
  let M₀ : ℝ := c⁻¹ * ‖f‖
  have hM₀_nn : 0 ≤ M₀ := by positivity
  let H_loc : ℝ := C_loc * (M₀ + ‖f‖)
  have hHloc_nn : 0 ≤ H_loc := by positivity
  let B₁ : ℝ := 2 * M₀ / r16 + H_loc * r16 ^ (3 / 2 : ℝ)
  let B₂ : ℝ := 2 * M₀ / r16 ^ 2 + 3 * H_loc * r16 ^ (1 / 2 : ℝ)
  obtain ⟨x_seq, hx_dom, hx_cover⟩ := exists_countable_chart_cover_radius D hr8_pos
  choose N_seq hN_seq using fun j ↦ show ∃ N : ℕ, ∀ k ≥ N,
      D.chartMap (x_seq j) '' closedBall (0 : E') (r₀.val / 2) ⊆ ((U k : Opens E') : Set E') ∧
      ε k * ‖Ring.inverse (D.chartInvSqrt (x_seq j))‖ ≤ r₀.val / 2 from by
    obtain ⟨N₁, hN₁⟩ := hU_exhaust _
      ((isCompact_closedBall (0 : E') (r₀.val / 2)).image
        (D.contDiff_chartMap (x_seq j)).continuous)
      (fun _ ⟨_, hy, hx⟩ ↦ hx ▸ r₀.mapsTo (x_seq j) (hx_dom j)
        (closedBall_subset_closedBall (by linarith) hy))
    have hlim_mul : Tendsto (fun k ↦ ε k * ‖Ring.inverse (D.chartInvSqrt (x_seq j))‖)
        atTop (𝓝 0) := by simpa using hε_lim.mul_const ‖Ring.inverse (D.chartInvSqrt (x_seq j))‖
    obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
      (hlim_mul.eventually (Iio_mem_nhds (half_pos hr₀_pos)))
    exact ⟨max N₁ N₂, fun k hk ↦ ⟨hN₁ k ((le_max_left _ _).trans hk),
      (hN₂ k ((le_max_right _ _).trans hk)).le⟩⟩
  have hchart_est : ∀ j k, N_seq j ≤ k →
      ContDiffOn ℝ ∞ (g_seq k ∘ D.chartMap (x_seq j)) (ball (0 : E') (r₀.val / 2)) ∧
      HolderOnWith H_loc.toNNReal weightedAlpha
        (iteratedFDeriv ℝ 2 (g_seq k ∘ D.chartMap (x_seq j))) (closedBall (0 : E') r4) ∧
      (∀ y ∈ closedBall (0 : E') r8,
        ‖fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j)) y‖ ≤ B₁ ∧
        ‖iteratedFDeriv ℝ 2 (g_seq k ∘ D.chartMap (x_seq j)) y‖ ≤ B₂) := fun j k hk ↦
    hLoc f (U k) (subset_closure.trans (hU_cl k)) (hε_pos k) (hg_smooth k) (hg_pde k) (hg_bd k)
      (x_seq j) (hx_dom j) (hN_seq j k hk).1 (hN_seq j k hk).2
  let Jet := ℝ × (E' →L[ℝ] ℝ) × (E' →L[ℝ] E' →L[ℝ] ℝ)
  let F : ℕ → ℕ → E' → Jet := fun j k y ↦
    (g_seq k (D.chartMap (x_seq j) y),
     fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j)) y,
     fderiv ℝ (fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j))) y)
  let M_jet : ℝ := max M₀ (max B₁ B₂)
  have hMjet_nn : 0 ≤ M_jet := le_max_of_le_left hM₀_nn
  let K_hol : ℝ := max H_loc (M_jet * (2 * r8) ^ (1 / 2 : ℝ))
  have hKhol_nn : 0 ≤ K_hol := le_max_of_le_left hHloc_nn
  have hF_est : ∀ j k, N_seq j ≤ k →
      (∀ y ∈ closedBall (0 : E') r8, ‖F j k y‖ ≤ M_jet) ∧
      (∀ y₁ ∈ closedBall (0 : E') r8, ∀ y₂ ∈ closedBall (0 : E') r8,
        dist (F j k y₁) (F j k y₂) ≤ K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ)) := fun j k hk ↦ by
    obtain ⟨hUk, _⟩ := hN_seq j k hk
    obtain ⟨hcd_inf, hHol_r4, hB12⟩ := hchart_est j k hk
    have hsub84 : closedBall (0 : E') r8 ⊆ closedBall (0 : E') r4 :=
      closedBall_subset_closedBall (by dsimp only [r4, r8]; linarith)
    have hsub8h : closedBall (0 : E') r8 ⊆ ball (0 : E') (r₀.val / 2) :=
      closedBall_subset_ball (by dsimp only [r8]; linarith)
    refine ⟨fun y hy ↦ ?_, fun y₁ hy₁ y₂ hy₂ ↦ ?_⟩
    · rw [Prod.norm_def, Prod.norm_def]
      refine max_le ?_ (max_le ((hB12 y hy).1.trans
          ((le_max_left _ _).trans (le_max_right _ _))) ?_)
      · rw [Real.norm_eq_abs]
        exact (hg_bd k _ (hUk ⟨y, closedBall_subset_closedBall
          (by dsimp only [r8]; linarith) hy, rfl⟩)).trans (le_max_left _ _)
      · rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
        exact (hB12 y hy).2.trans ((le_max_right _ _).trans (le_max_right _ _))
    · have h0 : dist (g_seq k (D.chartMap (x_seq j) y₁)) (g_seq k (D.chartMap (x_seq j) y₂)) ≤
          K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
        have h1 := (holderOnWith_closedBall_of_norm_fderiv_le hr8_pos
          (fun y hy ↦ (hcd_inf.differentiableOn (by simp) y (hsub8h hy)).differentiableAt
            (isOpen_ball.mem_nhds (hsub8h hy)))
          hMjet_nn (fun y hy ↦ (hB12 y hy).1.trans
            ((le_max_left _ _).trans (le_max_right _ _)))).dist_le hy₁ hy₂
        rw [Real.coe_toNNReal _ (by positivity)] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg dist_nonneg _))
      have h1 : dist (fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j)) y₁)
          (fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j)) y₂) ≤
          K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
        have hfd_cd : ContDiffOn ℝ ∞ (fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j)))
            (ball (0 : E') (r₀.val / 2)) := hcd_inf.fderiv_of_isOpen (m := ∞) isOpen_ball (by simp)
        have h1' := (holderOnWith_closedBall_of_norm_fderiv_le hr8_pos
          (fun y hy ↦ (hfd_cd.differentiableOn (by simp) y (hsub8h hy)).differentiableAt
            (isOpen_ball.mem_nhds (hsub8h hy)))
          hMjet_nn (fun y hy ↦ by
            rw [norm_fderiv_fderiv_eq_iteratedFDeriv_two]
            exact (hB12 y hy).2.trans
              ((le_max_right _ _).trans (le_max_right _ _)))).dist_le hy₁ hy₂
        rw [Real.coe_toNNReal _ (by positivity)] at h1'
        exact h1'.trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (Real.rpow_nonneg dist_nonneg _))
      have h2 : dist (fderiv ℝ (fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j))) y₁)
          (fderiv ℝ (fderiv ℝ (g_seq k ∘ D.chartMap (x_seq j))) y₂) ≤
          K_hol * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
        rw [dist_fderiv_fderiv_eq_dist_iteratedFDeriv_two]
        have h2' := hHol_r4.dist_le (hsub84 hy₁) (hsub84 hy₂)
        rw [Real.coe_toNNReal _ hHloc_nn] at h2'
        exact h2'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (Real.rpow_nonneg dist_nonneg _))
      rw [Prod.dist_eq, Prod.dist_eq]; exact max_le h0 (max_le h1 h2)
  obtain ⟨φ, G, hφ_mono, hG_tu⟩ := exists_diagonal_subseq_tendstoUniformlyOn F fun j σ hσ ↦ by
    let σ' : ℕ → ℕ := fun p ↦ σ (p + N_seq j)
    have hge : ∀ p, N_seq j ≤ σ' p := fun p ↦ (Nat.le_add_left _ _).trans (hσ.id_le (p + N_seq j))
    obtain ⟨τ₀, Gj, hτ₀_mono, -, hτ₀_tu⟩ := exists_subseq_tendstoUniformlyOn_of_holder
      (F := fun p ↦ F j (σ' p)) hKhol_nn
      (fun p y hy ↦ (hF_est j (σ' p) (hge p)).1 y hy)
      (fun p y₁ hy₁ y₂ hy₂ ↦ (hF_est j (σ' p) (hge p)).2 y₁ hy₁ y₂ hy₂)
    exact ⟨fun p ↦ τ₀ p + N_seq j, Gj,
      fun a b hab ↦ Nat.add_lt_add_right (hτ₀_mono hab) _, hτ₀_tu⟩
  let η_lim : E' → ℝ := fun x ↦
    @ite _ (x ∈ D.domain) (Classical.propDecidable _) (limUnder atTop fun k ↦ g_seq (φ k) x) 0
  have hη_zero : ∀ x ∉ D.domain, η_lim x = 0 := fun x hx ↦ by simp [η_lim, hx]
  have hG_comp : ∀ j,
      TendstoUniformlyOn (fun k ↦ g_seq (φ k) ∘ D.chartMap (x_seq j))
        (fun y ↦ (G j y).1) atTop (closedBall (0 : E') r8) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (g_seq (φ k) ∘ D.chartMap (x_seq j)))
        (fun y ↦ (G j y).2.1) atTop (closedBall (0 : E') r8) ∧
      TendstoUniformlyOn (fun k ↦ fderiv ℝ (fderiv ℝ (g_seq (φ k) ∘ D.chartMap (x_seq j))))
        (fun y ↦ (G j y).2.2) atTop (closedBall (0 : E') r8) := fun j ↦ by
    have htu := Metric.tendstoUniformlyOn_iff.mp (hG_tu j)
    refine ⟨Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_,
      Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_,
      Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ ?_⟩
    · filter_upwards [htu δ hδ] with k hk y hy
      have h1 := hk y hy; rw [Prod.dist_eq] at h1; exact (le_max_left _ _).trans_lt h1
    · filter_upwards [htu δ hδ] with k hk y hy
      have h1 := hk y hy; rw [Prod.dist_eq, Prod.dist_eq] at h1
      exact ((le_max_left _ _).trans (le_max_right _ _)).trans_lt h1
    · filter_upwards [htu δ hδ] with k hk y hy
      have h1 := hk y hy; rw [Prod.dist_eq, Prod.dist_eq] at h1
      exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt h1
  have hshift_tu : ∀ {Y : Type} [PseudoMetricSpace Y] {seq : ℕ → E' → Y} {lim : E' → Y}
      {S : Set E'} (N : ℕ), TendstoUniformlyOn seq lim atTop S →
      TendstoUniformlyOn (fun k ↦ seq (k + N)) lim atTop S := fun N htu ↦
    Metric.tendstoUniformlyOn_iff.mpr fun δ hδ ↦ by
      obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp htu δ hδ)
      exact Filter.eventually_atTop.mpr ⟨K, fun k hk ↦ hK (k + N) (hk.trans (Nat.le_add_right _ _))⟩
  have hchart_c2 : ∀ j,
      (∀ y ∈ closedBall (0 : E') r8, η_lim (D.chartMap (x_seq j) y) = (G j y).1) ∧
      ContDiffOn ℝ 2 (η_lim ∘ D.chartMap (x_seq j)) (ball (0 : E') r8) ∧
      (∀ y ∈ ball (0 : E') r8,
        fderiv ℝ (η_lim ∘ D.chartMap (x_seq j)) y = (G j y).2.1 ∧
        fderiv ℝ (fderiv ℝ (η_lim ∘ D.chartMap (x_seq j))) y = (G j y).2.2) ∧
      HolderOnWith H_loc.toNNReal weightedAlpha
        (iteratedFDeriv ℝ 2 (η_lim ∘ D.chartMap (x_seq j))) (ball (0 : E') r8) := fun j ↦ by
    obtain ⟨h0, h1, h2⟩ := hG_comp j
    have hval : ∀ y ∈ closedBall (0 : E') r8, η_lim (D.chartMap (x_seq j) y) = (G j y).1 := by
      intro y hy
      have hmem : D.chartMap (x_seq j) y ∈ D.domain := r₀.mapsTo (x_seq j) (hx_dom j)
        (closedBall_subset_closedBall (by dsimp only [r8]; linarith) hy)
      simp only [η_lim, hmem, ↓reduceIte]; exact (h0.tendsto_at hy).limUnder_eq
    have hψ_ge : ∀ k, N_seq j ≤ φ (k + N_seq j) := fun k ↦
      (Nat.le_add_left _ _).trans (hφ_mono.id_le (k + N_seq j))
    have hsub84 : ball (0 : E') r8 ⊆ closedBall (0 : E') r4 := ball_subset_closedBall.trans
      (closedBall_subset_closedBall (by dsimp only [r4, r8]; linarith))
    exact ⟨hval, c2_limit_of_tendstoUniformlyOn_jets
      (closedBall_subset_ball (by dsimp only [r8]; linarith)) hHloc_nn
      (fun k ↦ (hchart_est j _ (hψ_ge k)).1)
      (fun k ↦ (hchart_est j _ (hψ_ge k)).2.1.mono hsub84)
      (hshift_tu (N_seq j) h0) (hshift_tu (N_seq j) h1) (hshift_tu (N_seq j) h2) hval⟩
  have hη_c2 : ContDiffOn ℝ 2 η_lim D.domain := fun x hx ↦ by
    obtain ⟨j, y, hy, rfl⟩ := hx_cover x hx
    have hSU := isUnit_chartInvSqrt_inv (hx_dom j)
    let L : E' →L[ℝ] E' := Ring.inverse (D.chartInvSqrt (x_seq j))
    let invChart : E' → E' := fun z ↦ L (z - x_seq j)
    have hinv_back : invChart (D.chartMap (x_seq j) y) = y := by
      dsimp only [invChart]; rw [chartMap_eq, add_sub_cancel_left]
      simpa [L, ContinuousLinearMap.comp_apply] using
        DFunLike.congr_fun (Ring.inverse_mul_cancel _ hSU) y
    have hcomp_eq : (η_lim ∘ D.chartMap (x_seq j)) ∘ invChart = η_lim := funext fun z ↦ by
      have hR : D.chartInvSqrt (x_seq j) (invChart z) = z - x_seq j := by
        simpa [invChart, L, ContinuousLinearMap.comp_apply] using
          DFunLike.congr_fun (Ring.mul_inverse_cancel _ hSU) (z - x_seq j)
      dsimp only [Function.comp_apply]; rw [chartMap_eq, hR, add_sub_cancel]
    have htot := ((hinv_back ▸ (hchart_c2 j).2.1.contDiffAt (isOpen_ball.mem_nhds hy)).comp
      (D.chartMap (x_seq j) y) (L.contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt)
    rw [hcomp_eq] at htot; exact htot.contDiffWithinAt
  have hη_bd : ∀ x ∈ D.domain, |η_lim x| ≤ M₀ := fun x hx ↦ by
    obtain ⟨j, y, hy, rfl⟩ := hx_cover x hx
    rw [(hchart_c2 j).1 y (ball_subset_closedBall hy)]
    refine le_of_tendsto ((hG_comp j).1.tendsto_at (ball_subset_closedBall hy)).abs
      (Filter.eventually_atTop.mpr ⟨N_seq j, fun k hk ↦ hg_bd (φ k) _
        ((hN_seq j (φ k) (hk.trans (hφ_mono.id_le k))).1 ⟨y, closedBall_subset_closedBall
          (by dsimp only [r8]; linarith) (ball_subset_closedBall hy), rfl⟩)⟩)
  have hη_pde : ∀ x ∈ D.domain, L₀.eval η_lim x = f x := fun x hx ↦ by
    obtain ⟨j, y, hy, rfl⟩ := hx_cover x hx
    exact modelOp_eval_eq_of_jet_tendsto D hr₀ (hx_dom j) hx
      (hη_c2.contDiffAt (D.isOpen_domain.mem_nhds hx))
      ((hchart_c2 j).1 y (ball_subset_closedBall hy)) ((hchart_c2 j).2.2.1 y hy).1
      ((hchart_c2 j).2.2.1 y hy).2 ((hG_tu j).tendsto_at (ball_subset_closedBall hy))
      ((tendsto_mollifyWeighted D r₀ f hx hε_pos hε_lim).comp hφ_mono.tendsto_atTop)
      (Filter.eventually_atTop.mpr ⟨N_seq j, fun k hk ↦
        have hxU : D.chartMap (x_seq j) y ∈ ((U (φ k) : Opens E') : Set E') :=
          (hN_seq j (φ k) (hk.trans (hφ_mono.id_le k))).1 ⟨y, closedBall_subset_closedBall
            (by dsimp only [r8]; linarith) (ball_subset_closedBall hy), rfl⟩
        ⟨((hg_smooth (φ k)).of_le (by simp)).contDiffAt ((U (φ k)).isOpen.mem_nhds hxU),
          hg_pde (φ k) _ hxU⟩⟩)
  obtain ⟨C_sch, _, hSch⟩ :=
    exists_weighted_schauder_const D hr₀ L₀.lam L₀.Lam L₀.mA L₀.kA L₀.mB L₀.kB c
  refine ⟨⟨η_lim, hη_zero, hη_c2, ⟨C_sch * (M₀ + ‖f‖),
    hSch L₀ rfl rfl rfl rfl rfl rfl rfl hM₀_nn hf_nn hη_c2 hη_bd
      (local_holder_chart_transfer D hη_c2 hHloc_nn hx_dom hx_cover
        fun j ↦ ⟨(hchart_c2 j).2.1, (hchart_c2 j).2.2.2⟩)
      fun x₀ hx₀ ↦ holderOnWith_iff_dist_le.mpr fun y₁ hy₁ y₂ hy₂ ↦ by
        have hsub : closedBall (0 : E') r₀.val ⊆ closedBall (0 : E') (2 * r₀.val) :=
          closedBall_subset_closedBall (by linarith)
        rw [hη_pde _ (r₀.mapsTo x₀ hx₀ (hsub hy₁)), hη_pde _ (r₀.mapsTo x₀ hx₀ (hsub hy₂))]
        exact (f.holderOnWith_chart_norm hx₀).dist_le hy₁ hy₂⟩⟩,
    WeightedC0Alpha.ext_on_domain fun x hx ↦ (modelOpCLM_apply D hr₀ c _ hx).trans (hη_pde x hx)⟩

/-- **Global surjectivity of the divergence-form model operator `modelOpCLM D hr₀ c`** for `c > 0`.
-/
theorem modelOpCLM_surjective (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {c : ℝ} (hc : 0 < c) :
    Function.Surjective (modelOpCLM D hr₀ c) :=
  match n, D, r₀, hr₀ with
  | 0, D, _, hr₀ => modelOpCLM_surjective_zero D hr₀ hc
  | _ + 1, D, _, hr₀ => modelOpCLM_surjective_succ D hr₀ hc

end ModelSolvability

/-! ### 4. Banach-space method of continuity and invertibility of `linearOpCLM` -/

section MethodOfContinuity

/-- **Method of continuity for continuous linear operators between Banach spaces.**
If `L₀, L₁ : X →L[ℝ] Y` satisfy a uniform a priori estimate
`‖x‖ ≤ C * ‖((1 - t) • L₀ + t • L₁) x‖` for all `t ∈ [0, 1]` and `L₀` is surjective, then `L₁` is
surjective. -/
theorem method_of_continuity {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (L₀ L₁ : X →L[ℝ] Y) {C : ℝ} (hC : 0 < C)
    (hest : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : X, ‖x‖ ≤ C * ‖((1 - t) • L₀ + t • L₁) x‖)
    (hsurj₀ : Function.Surjective L₀) :
    Function.Surjective L₁ := by
  let L : ℝ → (X →L[ℝ] Y) := fun t ↦ (1 - t) • L₀ + t • L₁
  let M : ℝ := ‖L₁ - L₀‖ + 1
  have hM : 0 < M := by positivity
  let δ : ℝ := 1 / (2 * C * M)
  have hδ : 0 < δ := by positivity
  have hstep : ∀ t₀ ∈ Icc (0 : ℝ) 1, ∀ t₁ ∈ Icc (0 : ℝ) 1, |t₁ - t₀| ≤ δ →
      Function.Surjective (L t₀) → Function.Surjective (L t₁) := by
    intro t₀ ht₀ t₁ _ hdt hsurj_t₀ y
    have hinj : Function.Injective (L t₀) := (injective_iff_map_eq_zero (L t₀)).mpr fun x hx ↦
      norm_eq_zero.mp (le_antisymm (by
        have h := hest t₀ ht₀ x; change ‖x‖ ≤ C * ‖L t₀ x‖ at h; simpa [hx] using h)
        (norm_nonneg x))
    let inv : Y → X := Function.surjInv hsurj_t₀
    have hright : ∀ z : Y, L t₀ (inv z) = z := Function.surjInv_eq hsurj_t₀
    have hinv_sub : ∀ z₁ z₂ : Y, inv z₁ - inv z₂ = inv (z₁ - z₂) := fun z₁ z₂ ↦
      hinj (by rw [map_sub, hright, hright, hright])
    have hinv_norm : ∀ z : Y, ‖inv z‖ ≤ C * ‖z‖ := fun z ↦ by
      have h := hest t₀ ht₀ (inv z); change ‖inv z‖ ≤ C * ‖L t₀ (inv z)‖ at h; rwa [hright z] at h
    let Φ : X → X := fun x ↦ inv (y + (t₀ - t₁) • (L₁ - L₀) x)
    have hΦ_lip : ContractingWith (1 / 2 : ℝ≥0) Φ := ⟨by norm_num,
      LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, show ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 by norm_num]
        dsimp only [Φ]
        rw [hinv_sub, show (y + (t₀ - t₁) • (L₁ - L₀) x₁) - (y + (t₀ - t₁) • (L₁ - L₀) x₂) =
            (t₀ - t₁) • (L₁ - L₀) (x₁ - x₂) by rw [add_sub_add_left_eq_sub, ← smul_sub, ← map_sub]]
        have hdt' : |t₀ - t₁| ≤ δ := by rwa [abs_sub_comm]
        have hcoeff : C * (|t₀ - t₁| * ‖L₁ - L₀‖) ≤ 1 / 2 := calc
          C * (|t₀ - t₁| * ‖L₁ - L₀‖) ≤ C * (δ * M) := by
            gcongr; exact le_add_of_le_of_nonneg le_rfl zero_le_one
          _ = 1 / 2 := by dsimp only [δ]; field_simp
        calc ‖inv ((t₀ - t₁) • (L₁ - L₀) (x₁ - x₂))‖
            ≤ C * ‖(t₀ - t₁) • (L₁ - L₀) (x₁ - x₂)‖ := hinv_norm _
          _ = C * (|t₀ - t₁| * ‖(L₁ - L₀) (x₁ - x₂)‖) := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ C * (|t₀ - t₁| * (‖L₁ - L₀‖ * ‖x₁ - x₂‖)) := by
              gcongr; exact ContinuousLinearMap.le_opNorm _ _
          _ = (C * (|t₀ - t₁| * ‖L₁ - L₀‖)) * ‖x₁ - x₂‖ := by ring
          _ ≤ (1 / 2) * ‖x₁ - x₂‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)⟩
    obtain ⟨x, hx_fix, -, -⟩ := hΦ_lip.exists_fixedPoint 0 (edist_ne_top 0 (Φ 0))
    refine ⟨x, ?_⟩
    have hL_diff : L t₁ x = L t₀ x + (t₁ - t₀) • (L₁ - L₀) x := by
      simp only [L, FunLike.coe_add, FunLike.coe_sub, FunLike.coe_smul,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply]; module
    have hx_eq : L t₀ x = y + (t₀ - t₁) • (L₁ - L₀) x := by
      have h1 := congrArg (L t₀) hx_fix; dsimp only [Function.IsFixedPt, Φ] at h1
      rw [hright] at h1; exact h1.symm
    rw [hL_diff, hx_eq, add_assoc, ← add_smul, show (t₀ - t₁) + (t₁ - t₀) = 0 by ring,
      zero_smul, add_zero]
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hind : ∀ k ≤ N + 1, Function.Surjective (L ((k : ℝ) / ((N : ℝ) + 1))) := fun k ↦ by
    induction k with
    | zero =>
      intro _
      have hL0 : L ((0 : ℕ) / ((N : ℝ) + 1)) = L₀ := by simp [L]
      rwa [hL0]
    | succ k ih =>
      intro hk
      have hk_le : k ≤ N + 1 := Nat.le_of_succ_le hk
      have hNpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
      have ht0 : (k : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hk_le)⟩
      have ht1 : ((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) ∈ Icc (0 : ℝ) 1 :=
        ⟨by positivity, (div_le_one hNpos).mpr (by exact_mod_cast hk)⟩
      have hdt : |((k + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) - (k : ℝ) / ((N : ℝ) + 1)| ≤ δ := by
        rw [Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left,
          abs_of_pos (div_pos one_pos hNpos)]; exact hN.le
      exact hstep _ ht0 _ ht1 hdt (ih hk_le)
  have h1 := hind (N + 1) le_rfl
  rw [show L (((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1)) = L₁ by
    rw [show ((N + 1 : ℕ) : ℝ) / ((N : ℝ) + 1) = 1 by
      rw [Nat.cast_add, Nat.cast_one, div_self (by positivity)]]; simp [L]] at h1
  exact h1

/-- **Global surjectivity of `linearOpCLM D hr₀ v hv p c`** for every admissible weight `v`,
drift exponent `p : ℝ`, and positive mass coefficient `c > 0`. -/
theorem linearOpCLM_surjective (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v)
    (p : ℝ) {c : ℝ} (hc : 0 < c) : Function.Surjective (linearOpCLM D hr₀ v hv p c) := by
  let L₀ : ChartEllipticOp D r₀ := modelOpChartOp D hr₀ c
  let L₁ : ChartEllipticOp D r₀ := linearOpChartOp D hr₀ v hv p c
  have hc_eq : L₀.c = L₁.c :=
    (modelOpChartOp_c D hr₀ c).trans (linearOpChartOp_c D hr₀ v hv p c).symm
  obtain ⟨C, hC, hEst⟩ := exists_weighted_a_priori_const D hr₀
    (lam := min L₀.lam L₁.lam) (Lam := max L₀.Lam L₁.Lam) (mA := max L₀.mA L₁.mA)
    (kA := max L₀.kA L₁.kA) (mB := max L₀.mB L₁.mB) (kB := max L₀.kB L₁.kB) (c := c) hc
  refine method_of_continuity (modelOpCLM D hr₀ c) (linearOpCLM D hr₀ v hv p c) hC
    (fun t ht η ↦ ?_) (modelOpCLM_surjective D hr₀ hc)
  refine hEst (L₀.convexComb L₁ hc_eq ht.1 ht.2) rfl rfl rfl rfl rfl rfl (modelOpChartOp_c D hr₀ c)
    η (((1 - t) • modelOpCLM D hr₀ c + t • linearOpCLM D hr₀ v hv p c) η) fun x hx ↦ ?_
  change (L₀.convexComb L₁ hc_eq ht.1 ht.2).eval η x =
    (1 - t) * modelOpCLM D hr₀ c η x + t * linearOpCLM D hr₀ v hv p c η x
  rw [L₀.eval_convexComb L₁ hc_eq ht.1 ht.2 η x, modelOpChartOp_eval,
    modelOpCLM_apply D hr₀ c η hx, linearOpChartOp_eval, linearOpCLM_apply D hr₀ v hv p c η hx]

/-- **Bijectivity of `linearOpCLM D hr₀ v hv p c`** for admissible `v`, `p : ℝ`, and `c > 0`. -/
theorem linearOpCLM_bijective (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) {v : WeightedC2Alpha D r₀} (hv : IsAdmissibleWeight D r₀ v)
    (p : ℝ) {c : ℝ} (hc : 0 < c) : Function.Bijective (linearOpCLM D hr₀ v hv p c) :=
  ⟨linearOpCLM_injective D hr₀ hv p hc, linearOpCLM_surjective D hr₀ hv p hc⟩
/-- **Continuous linear isomorphism `linearOpCLE`** for `linearOpCLM D hr₀ v hv p c` (`c > 0`). -/
def linearOpCLE (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v)
    (p : ℝ) {c : ℝ} (hc : 0 < c) : WeightedC2Alpha D r₀ ≃L[ℝ] WeightedC0Alpha D r₀ :=
  ContinuousLinearEquiv.ofBijective (linearOpCLM D hr₀ v hv p c)
    (LinearMap.ker_eq_bot.mpr (linearOpCLM_injective D hr₀ hv p hc))
    (LinearMap.range_eq_top.mpr (linearOpCLM_surjective D hr₀ hv p hc))
@[simp] lemma linearOpCLE_toContinuousLinearMap (D : SmoothStrictlyConvexDomain n)
    {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) (v : WeightedC2Alpha D r₀)
    (hv : IsAdmissibleWeight D r₀ v) (p : ℝ) {c : ℝ} (hc : 0 < c) :
    (linearOpCLE D hr₀ v hv p hc : WeightedC2Alpha D r₀ →L[ℝ] WeightedC0Alpha D r₀) =
      linearOpCLM D hr₀ v hv p c := rfl
@[simp] lemma linearOpCLE_apply (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) (v : WeightedC2Alpha D r₀) (hv : IsAdmissibleWeight D r₀ v)
    (p : ℝ) {c : ℝ} (hc : 0 < c) (η : WeightedC2Alpha D r₀) :
    linearOpCLE D hr₀ v hv p hc η = linearOpCLM D hr₀ v hv p c η := rfl
end MethodOfContinuity
end TauCeti
