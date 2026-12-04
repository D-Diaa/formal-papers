module

public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.BlaschkeGeometry
public import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.WeightedSpaces

import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.CalabiInvariant
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ChartGeometry
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.ChartPullback
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.DirectionalCalculus
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.InteriorThirdOrder
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SimplexNormalization
import PaperLib.Geometry.AffineDifferentialGeometry.ChengYauClassification.SmoothC2Estimate
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniform `WeightedC2Alpha` A Priori Estimate for the Continuity Path

This file proves the smooth a priori estimate along the Cheng–Yau continuity path `t ∈ [0, 1]`
on a smooth strictly convex bounded domain `D : SmoothStrictlyConvexDomain n` (`1 ≤ n`) with a
uniform Blaschke chart radius `r₀ : D.ChartRadius` (`hr₀ : D.IsUniformChartRadius r₀`).

Combining the global `C⁰` and Blaschke metric `C²` bounds from `SmoothC2Estimate.lean` with the
interior Calabi third-order cutoff estimate from `InteriorThirdOrder.lean` in every Blaschke
chart ball `ball 0 ((3/2) * r₀.val) ⊂ ball 0 (2 * r₀.val)`, we obtain uniform `C³` bounds on
chart pullbacks of `ψ` and hence a uniform `WeightedC2Alpha` bound `‖ψ‖ ≤ M` independent of
`t ∈ [0, 1]` and `ψ`.

## Main declaration

- `TauCeti.uniform_weightedC2Alpha_apriori_bound`: uniform `WeightedC2Alpha` norm bound for every
  smooth strictly convex solution `u = D.u₀ * exp ψ` of `(-u)^(n+2) det(D²u) = F₀^(1-t)` with
  `t ∈ [0, 1]`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric Set Topology
open scoped ContDiff Gradient InnerProductSpace Matrix NNReal Real

namespace TauCeti

section LogCalculusHelpers

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

private lemma chartMap_eq {D : SmoothStrictlyConvexDomain n} (x₀ y : E) :
    D.chartMap x₀ y = x₀ + D.chartInvSqrt x₀ y := rfl

private lemma chartScaledRho_eq {D : SmoothStrictlyConvexDomain n} (x₀ y : E) :
    D.chartScaledRho x₀ y = (-D.ρ x₀)⁻¹ * (-D.ρ (D.chartMap x₀ y)) := rfl

private lemma dirDeriv_eq (w : E) (f : E → ℝ) (x : E) :
    dirDeriv w f x = fderiv ℝ f x w := rfl

private lemma dirDeriv_eq_deriv_line {f : E → ℝ} {x v : E}
    (hf : DifferentiableAt ℝ f x) :
    dirDeriv v f x = deriv (fun s : ℝ ↦ f (x + s • v)) 0 := by
  have h1 : HasDerivAt (fun s : ℝ ↦ x + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
  have h0 : x + (0 : ℝ) • v = x := by simp
  have hf0 : HasFDerivAt f (fderiv ℝ f x) (x + (0 : ℝ) • v) := h0.symm ▸ hf.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ ↦ f (x + s • v)) (fderiv ℝ f x v) 0 :=
    hf0.comp_hasDerivAt 0 h1
  exact h2.deriv.symm

private lemma chartC2AlphaNorm_eq {D : SmoothStrictlyConvexDomain n} {r₀ : D.ChartRadius}
    (η : E → ℝ) (x₀ : E) :
    chartC2AlphaNorm D r₀ η x₀ =
      (⨆ y : closedBall (0 : E) r₀.val, |η (D.chartMap x₀ y)|) +
      (⨆ y : closedBall (0 : E) r₀.val, ‖fderiv ℝ (η ∘ D.chartMap x₀) y‖) +
      (⨆ y : closedBall (0 : E) r₀.val, ‖iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀) y‖) +
      (nnHolderNorm weightedAlpha
        ((closedBall (0 : E) r₀.val).domRestrict
          (iteratedFDeriv ℝ 2 (η ∘ D.chartMap x₀))) : ℝ) := rfl

private lemma dirDeriv_div {v : E} {f g : E → ℝ} {x : E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    dirDeriv v (fun y ↦ f y / g y) x =
      (dirDeriv v f x * g x - f x * dirDeriv v g x) / (g x) ^ 2 := by
  have heq : (fun y ↦ f y / g y) = fun y ↦ f y * (g y)⁻¹ :=
    funext fun _ ↦ div_eq_mul_inv _ _
  rw [heq, dirDeriv_mul hf (hg.fun_inv hne), dirDeriv_inv hg hne]
  field_simp [hne]
  ring

private lemma dirDeriv_log_pos {h : E → ℝ} {x : E} (hh : DifferentiableAt ℝ h x)
    (hpos : 0 < h x) (w : E) :
    dirDeriv w (fun y ↦ Real.log (h y)) x = dirDeriv w h x / h x := by
  rw [dirDeriv_log hh hpos.ne', div_eq_mul_inv, mul_comm]

private lemma dirDeriv_dirDeriv_log_pos {h : E → ℝ} {x : E} (hh : ContDiffAt ℝ 2 h x)
    (hpos : 0 < h x) (w₁ w₂ : E) :
    dirDeriv w₁ (dirDeriv w₂ (fun y ↦ Real.log (h y))) x =
      dirDeriv w₁ (dirDeriv w₂ h) x / h x -
        dirDeriv w₁ h x * dirDeriv w₂ h x / (h x) ^ 2 := by
  have hev : dirDeriv w₂ (fun y ↦ Real.log (h y)) =ᶠ[𝓝 x]
      fun y ↦ dirDeriv w₂ h y / h y := by
    have hgt : ∀ᶠ y in 𝓝 x, 0 < h y := hh.continuousAt.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hh.eventually (by simp), hgt] with y hhy hpy
    exact dirDeriv_log_pos (hhy.differentiableAt (by norm_num)) hpy w₂
  rw [dirDeriv_congr_of_eventuallyEq hev]
  have hd_h : DifferentiableAt ℝ h x := hh.differentiableAt (by norm_num)
  have hd_dh : DifferentiableAt ℝ (dirDeriv w₂ h) x :=
    (contDiffAt_dirDeriv (r := 1) (hh.of_le (by norm_num))).differentiableAt one_ne_zero
  rw [dirDeriv_div hd_dh hd_h hpos.ne']
  field_simp [hpos.ne']

private lemma dirDeriv_three_log_pos {h : E → ℝ} {x : E} (hh : ContDiffAt ℝ 3 h x)
    (hpos : 0 < h x) (w₁ w₂ w₃ : E) :
    dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ (fun y ↦ Real.log (h y)))) x =
      dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ h)) x / h x -
        (dirDeriv w₁ (dirDeriv w₂ h) x * dirDeriv w₃ h x +
         dirDeriv w₁ (dirDeriv w₃ h) x * dirDeriv w₂ h x +
         dirDeriv w₂ (dirDeriv w₃ h) x * dirDeriv w₁ h x) / (h x) ^ 2 +
        2 * dirDeriv w₁ h x * dirDeriv w₂ h x * dirDeriv w₃ h x / (h x) ^ 3 := by
  have hev : dirDeriv w₂ (dirDeriv w₃ (fun y ↦ Real.log (h y))) =ᶠ[𝓝 x]
      fun y ↦ dirDeriv w₂ (dirDeriv w₃ h) y / h y -
        dirDeriv w₂ h y * dirDeriv w₃ h y / (h y) ^ 2 := by
    have hgt : ∀ᶠ y in 𝓝 x, 0 < h y := hh.continuousAt.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hh.eventually (by simp), hgt] with y hhy hpy
    exact dirDeriv_dirDeriv_log_pos (hhy.of_le (by norm_num)) hpy w₂ w₃
  rw [dirDeriv_congr_of_eventuallyEq hev]
  have hd_h : DifferentiableAt ℝ h x := hh.differentiableAt (by norm_num)
  have hd_h2 : DifferentiableAt ℝ (dirDeriv w₂ h) x :=
    (contDiffAt_dirDeriv (r := 1) (hh.of_le (by norm_num))).differentiableAt one_ne_zero
  have hd_h3 : DifferentiableAt ℝ (dirDeriv w₃ h) x :=
    (contDiffAt_dirDeriv (r := 1) (hh.of_le (by norm_num))).differentiableAt one_ne_zero
  have hd_h23 : DifferentiableAt ℝ (dirDeriv w₂ (dirDeriv w₃ h)) x :=
    (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
      (hh.of_le (by norm_num)))).differentiableAt one_ne_zero
  have hh2_ne : (h x) ^ 2 ≠ 0 := pow_ne_zero 2 hpos.ne'
  have hd_hsq : DifferentiableAt ℝ (fun y ↦ (h y) ^ 2) x := hd_h.pow 2
  have hd_t1 : DifferentiableAt ℝ (fun y ↦ dirDeriv w₂ (dirDeriv w₃ h) y / h y) x := by
    simpa only [div_eq_mul_inv] using hd_h23.fun_mul (hd_h.fun_inv hpos.ne')
  have hd_t2 :
      DifferentiableAt ℝ (fun y ↦ dirDeriv w₂ h y * dirDeriv w₃ h y / (h y) ^ 2) x := by
    simpa only [div_eq_mul_inv] using (hd_h2.fun_mul hd_h3).fun_mul (hd_hsq.fun_inv hh2_ne)
  have hd_sq_val : dirDeriv w₁ (fun y ↦ (h y) ^ 2) x = 2 * h x * dirDeriv w₁ h x := by
    have hsq_eq : (fun y ↦ (h y) ^ 2) = fun y ↦ h y * h y := funext fun _ ↦ sq _
    rw [hsq_eq, dirDeriv_mul hd_h hd_h]; ring
  rw [dirDeriv_sub hd_t1 hd_t2, dirDeriv_div hd_h23 hd_h hpos.ne',
    dirDeriv_div (hd_h2.fun_mul hd_h3) hd_hsq hh2_ne, dirDeriv_mul hd_h2 hd_h3, hd_sq_val]
  field_simp [hpos.ne']
  ring

/-- Pointwise `C¹`, `C²`, `C³` operator-norm bounds for `y ↦ Real.log (h y)` from a positive
lower bound `c ≤ h y` and `C¹`, `C²`, `C³` bounds on `h`. -/
private lemma norm_derivs_log_pos {h : E → ℝ} {y : E} (hh : ContDiffAt ℝ 3 h y)
    {c B₁ B₂ B₃ : ℝ} (hc : 0 < c) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (hB₃ : 0 ≤ B₃) (hlow : c ≤ h y)
    (h1 : ‖fderiv ℝ h y‖ ≤ B₁)
    (h2 : ‖iteratedFDeriv ℝ 2 h y‖ ≤ B₂)
    (h3 : ‖iteratedFDeriv ℝ 3 h y‖ ≤ B₃) :
    ‖fderiv ℝ (fun z ↦ Real.log (h z)) y‖ ≤ B₁ / c ∧
    ‖iteratedFDeriv ℝ 2 (fun z ↦ Real.log (h z)) y‖ ≤ B₂ / c + B₁ ^ 2 / c ^ 2 ∧
    ‖iteratedFDeriv ℝ 3 (fun z ↦ Real.log (h z)) y‖ ≤
      B₃ / c + 3 * B₂ * B₁ / c ^ 2 + 2 * B₁ ^ 3 / c ^ 3 := by
  have hpos : 0 < h y := lt_of_lt_of_le hc hlow
  have hlog_cd : ContDiffAt ℝ 3 (fun z ↦ Real.log (h z)) y := hh.log hpos.ne'
  have hd1_le : ∀ w : E, |dirDeriv w h y| ≤ B₁ * ‖w‖ := fun w ↦ by
    calc |dirDeriv w h y| = ‖fderiv ℝ h y w‖ := by rw [dirDeriv_eq, Real.norm_eq_abs]
      _ ≤ ‖fderiv ℝ h y‖ * ‖w‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ B₁ * ‖w‖ := mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
  have hd2_le :
      ∀ w₁ w₂ : E, |dirDeriv w₁ (dirDeriv w₂ h) y| ≤ B₂ * ‖w₁‖ * ‖w₂‖ :=
    fun w₁ w₂ ↦ by
      have hle := abs_dirDeriv_dirDeriv_le (hh.of_le (by norm_num)) (v := w₁) (w := w₂)
      calc |dirDeriv w₁ (dirDeriv w₂ h) y|
          ≤ ‖iteratedFDeriv ℝ 2 h y‖ * ‖w₁‖ * ‖w₂‖ := hle
        _ ≤ B₂ * ‖w₁‖ * ‖w₂‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)) (norm_nonneg _)
  have hd3_le : ∀ w₁ w₂ w₃ : E,
      |dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ h)) y| ≤
        B₃ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ :=
    fun w₁ w₂ w₃ ↦ by
      have hle := abs_dirDeriv_three_le hh (v₁ := w₁) (v₂ := w₂) (v₃ := w₃)
      calc |dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ h)) y|
          ≤ ‖iteratedFDeriv ℝ 3 h y‖ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ := hle
        _ ≤ B₃ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h3 (norm_nonneg _)) (norm_nonneg _))
              (norm_nonneg _)
  have hinv1 : (h y)⁻¹ ≤ c⁻¹ := inv_anti₀ hc hlow
  have hinv2 : ((h y) ^ 2)⁻¹ ≤ (c ^ 2)⁻¹ :=
    inv_anti₀ (sq_pos_of_pos hc) (pow_le_pow_left₀ hc.le hlow 2)
  have hinv3 : ((h y) ^ 3)⁻¹ ≤ (c ^ 3)⁻¹ :=
    inv_anti₀ (pow_pos hc 3) (pow_le_pow_left₀ hc.le hlow 3)
  refine ⟨?_, ?_, ?_⟩
  · refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
    rw [Real.norm_eq_abs]
    change |dirDeriv w (fun z ↦ Real.log (h z)) y| ≤ _
    rw [dirDeriv_log_pos (hh.differentiableAt (by norm_num)) hpos w, abs_div, abs_of_pos hpos,
      div_eq_mul_inv]
    calc |dirDeriv w h y| * (h y)⁻¹
        ≤ (B₁ * ‖w‖) * c⁻¹ :=
          mul_le_mul (hd1_le w) hinv1 (inv_nonneg.mpr hpos.le) (by positivity)
      _ = B₁ / c * ‖w‖ := by ring
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    have hm : m = ![m 0, m 1] := by ext i; fin_cases i <;> rfl
    rw [hm, Fin.prod_univ_two, Real.norm_eq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    set w₁ := m 0; set w₂ := m 1
    rw [← dirDeriv_dirDeriv_eq_iteratedFDeriv_two (hlog_cd.of_le (by norm_num)),
      dirDeriv_dirDeriv_log_pos (hh.of_le (by norm_num)) hpos w₁ w₂]
    have ht1 :
        |dirDeriv w₁ (dirDeriv w₂ h) y / h y| ≤ B₂ / c * (‖w₁‖ * ‖w₂‖) := by
      rw [abs_div, abs_of_pos hpos, div_eq_mul_inv]
      calc |dirDeriv w₁ (dirDeriv w₂ h) y| * (h y)⁻¹
          ≤ (B₂ * ‖w₁‖ * ‖w₂‖) * c⁻¹ :=
            mul_le_mul (hd2_le w₁ w₂) hinv1 (inv_nonneg.mpr hpos.le) (by positivity)
        _ = B₂ / c * (‖w₁‖ * ‖w₂‖) := by ring
    have ht2 : |dirDeriv w₁ h y * dirDeriv w₂ h y / (h y) ^ 2| ≤
        B₁ ^ 2 / c ^ 2 * (‖w₁‖ * ‖w₂‖) := by
      rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hpos), div_eq_mul_inv]
      have hp :
          |dirDeriv w₁ h y| * |dirDeriv w₂ h y| ≤ B₁ ^ 2 * (‖w₁‖ * ‖w₂‖) := by
        calc |dirDeriv w₁ h y| * |dirDeriv w₂ h y|
            ≤ (B₁ * ‖w₁‖) * (B₁ * ‖w₂‖) :=
              mul_le_mul (hd1_le w₁) (hd1_le w₂) (abs_nonneg _) (by positivity)
          _ = B₁ ^ 2 * (‖w₁‖ * ‖w₂‖) := by ring
      calc |dirDeriv w₁ h y| * |dirDeriv w₂ h y| * ((h y) ^ 2)⁻¹
          ≤ (B₁ ^ 2 * (‖w₁‖ * ‖w₂‖)) * (c ^ 2)⁻¹ :=
            mul_le_mul hp hinv2 (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
        _ = B₁ ^ 2 / c ^ 2 * (‖w₁‖ * ‖w₂‖) := by ring
    calc |dirDeriv w₁ (dirDeriv w₂ h) y / h y -
            dirDeriv w₁ h y * dirDeriv w₂ h y / (h y) ^ 2|
        ≤ |dirDeriv w₁ (dirDeriv w₂ h) y / h y| +
            |dirDeriv w₁ h y * dirDeriv w₂ h y / (h y) ^ 2| := abs_sub _ _
      _ ≤ B₂ / c * (‖w₁‖ * ‖w₂‖) +
            B₁ ^ 2 / c ^ 2 * (‖w₁‖ * ‖w₂‖) := add_le_add ht1 ht2
      _ = (B₂ / c + B₁ ^ 2 / c ^ 2) * (‖w₁‖ * ‖w₂‖) := by ring
  · refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
    have hm : m = ![m 0, m 1, m 2] := by ext i; fin_cases i <;> rfl
    rw [hm, Fin.prod_univ_three, Real.norm_eq_abs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    set w₁ := m 0; set w₂ := m 1; set w₃ := m 2
    rw [← dirDeriv_three_eq_iteratedFDeriv_three hlog_cd,
      dirDeriv_three_log_pos hh hpos w₁ w₂ w₃]
    have hP_nn : 0 ≤ ‖w₁‖ * ‖w₂‖ * ‖w₃‖ := by positivity
    have ht1 : |dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ h)) y / h y| ≤
        B₃ / c * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by
      rw [abs_div, abs_of_pos hpos, div_eq_mul_inv]
      calc |dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ h)) y| * (h y)⁻¹
          ≤ (B₃ * ‖w₁‖ * ‖w₂‖ * ‖w₃‖) * c⁻¹ :=
            mul_le_mul (hd3_le w₁ w₂ w₃) hinv1 (inv_nonneg.mpr hpos.le) (by positivity)
        _ = B₃ / c * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by ring
    have hcross : ∀ a b d : E,
        |dirDeriv a (dirDeriv b h) y * dirDeriv d h y| ≤
          B₂ * B₁ * (‖a‖ * ‖b‖ * ‖d‖) :=
      fun a b d ↦ by
        rw [abs_mul]
        calc |dirDeriv a (dirDeriv b h) y| * |dirDeriv d h y|
            ≤ (B₂ * ‖a‖ * ‖b‖) * (B₁ * ‖d‖) :=
              mul_le_mul (hd2_le a b) (hd1_le d) (abs_nonneg _) (by positivity)
          _ = B₂ * B₁ * (‖a‖ * ‖b‖ * ‖d‖) := by ring
    have ht2 : |(dirDeriv w₁ (dirDeriv w₂ h) y * dirDeriv w₃ h y +
        dirDeriv w₁ (dirDeriv w₃ h) y * dirDeriv w₂ h y +
        dirDeriv w₂ (dirDeriv w₃ h) y * dirDeriv w₁ h y) / (h y) ^ 2| ≤
        3 * B₂ * B₁ / c ^ 2 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos hpos), div_eq_mul_inv]
      have hnum : |dirDeriv w₁ (dirDeriv w₂ h) y * dirDeriv w₃ h y +
          dirDeriv w₁ (dirDeriv w₃ h) y * dirDeriv w₂ h y +
          dirDeriv w₂ (dirDeriv w₃ h) y * dirDeriv w₁ h y| ≤
          3 * B₂ * B₁ * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by
        have h12 := hcross w₁ w₂ w₃
        have h13 := hcross w₁ w₃ w₂
        have h23 := hcross w₂ w₃ w₁
        have htri1 := abs_add_le
          (dirDeriv w₁ (dirDeriv w₂ h) y * dirDeriv w₃ h y +
            dirDeriv w₁ (dirDeriv w₃ h) y * dirDeriv w₂ h y)
          (dirDeriv w₂ (dirDeriv w₃ h) y * dirDeriv w₁ h y)
        have htri2 := abs_add_le
          (dirDeriv w₁ (dirDeriv w₂ h) y * dirDeriv w₃ h y)
          (dirDeriv w₁ (dirDeriv w₃ h) y * dirDeriv w₂ h y)
        have heq1 : B₂ * B₁ * (‖w₁‖ * ‖w₃‖ * ‖w₂‖) =
            B₂ * B₁ * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by ring
        have heq2 : B₂ * B₁ * (‖w₂‖ * ‖w₃‖ * ‖w₁‖) =
            B₂ * B₁ * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by ring
        linarith
      calc _ * ((h y) ^ 2)⁻¹
          ≤ (3 * B₂ * B₁ * (‖w₁‖ * ‖w₂‖ * ‖w₃‖)) * (c ^ 2)⁻¹ :=
            mul_le_mul hnum hinv2 (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
        _ = 3 * B₂ * B₁ / c ^ 2 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by ring
    have ht3 : |2 * dirDeriv w₁ h y * dirDeriv w₂ h y * dirDeriv w₃ h y / (h y) ^ 3| ≤
        2 * B₁ ^ 3 / c ^ 3 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
        abs_of_pos (pow_pos hpos 3), div_eq_mul_inv]
      have hnum : 2 * |dirDeriv w₁ h y| * |dirDeriv w₂ h y| * |dirDeriv w₃ h y| ≤
          2 * B₁ ^ 3 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by
        have hp12 : |dirDeriv w₁ h y| * |dirDeriv w₂ h y| ≤
            (B₁ * ‖w₁‖) * (B₁ * ‖w₂‖) :=
          mul_le_mul (hd1_le w₁) (hd1_le w₂) (abs_nonneg _) (by positivity)
        have hp123 : |dirDeriv w₁ h y| * |dirDeriv w₂ h y| * |dirDeriv w₃ h y| ≤
            (B₁ * ‖w₁‖) * (B₁ * ‖w₂‖) * (B₁ * ‖w₃‖) :=
          mul_le_mul hp12 (hd1_le w₃) (abs_nonneg _) (by positivity)
        linarith [show 2 * ((B₁ * ‖w₁‖) * (B₁ * ‖w₂‖) * (B₁ * ‖w₃‖)) =
          2 * B₁ ^ 3 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) by ring]
      calc _ * ((h y) ^ 3)⁻¹
          ≤ (2 * B₁ ^ 3 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖)) * (c ^ 3)⁻¹ :=
            mul_le_mul hnum hinv3 (inv_nonneg.mpr (pow_nonneg hpos.le 3)) (by positivity)
        _ = 2 * B₁ ^ 3 / c ^ 3 * (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by ring
    have htri : |dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ h)) y / h y -
        (dirDeriv w₁ (dirDeriv w₂ h) y * dirDeriv w₃ h y +
         dirDeriv w₁ (dirDeriv w₃ h) y * dirDeriv w₂ h y +
         dirDeriv w₂ (dirDeriv w₃ h) y * dirDeriv w₁ h y) / (h y) ^ 2 +
        2 * dirDeriv w₁ h y * dirDeriv w₂ h y * dirDeriv w₃ h y / (h y) ^ 3| ≤
        |dirDeriv w₁ (dirDeriv w₂ (dirDeriv w₃ h)) y / h y| +
        |(dirDeriv w₁ (dirDeriv w₂ h) y * dirDeriv w₃ h y +
          dirDeriv w₁ (dirDeriv w₃ h) y * dirDeriv w₂ h y +
          dirDeriv w₂ (dirDeriv w₃ h) y * dirDeriv w₁ h y) / (h y) ^ 2| +
        |2 * dirDeriv w₁ h y * dirDeriv w₂ h y * dirDeriv w₃ h y / (h y) ^ 3| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    calc _ ≤ (B₃ / c + 3 * B₂ * B₁ / c ^ 2 + 2 * B₁ ^ 3 / c ^ 3) *
            (‖w₁‖ * ‖w₂‖ * ‖w₃‖) := by linarith [htri, ht1, ht2, ht3]

/-- Operator-norm bound `‖D² v(y)‖ ≤ Λ` from `0 ≤ ⟪D² v(y) w, w⟫ ≤ Λ ‖w‖²`
via symmetric polarization on `H = fderiv ℝ (∇ v) y`. -/
private lemma norm_iteratedFDeriv_two_le_of_hessian_bound {v : E → ℝ} {y : E}
    (hv : ContDiffAt ℝ 2 v y) {Λ : ℝ} (hΛ : 0 ≤ Λ)
    (hlow : ∀ w : E, 0 ≤ ⟪fderiv ℝ (∇ v) y w, w⟫_ℝ)
    (hup : ∀ w : E, ⟪fderiv ℝ (∇ v) y w, w⟫_ℝ ≤ Λ * ‖w‖ ^ 2) :
    ‖iteratedFDeriv ℝ 2 v y‖ ≤ Λ := by
  let H : E →L[ℝ] E := fderiv ℝ (∇ v) y
  have hnorm_eq : ‖iteratedFDeriv ℝ 2 v y‖ = ‖H‖ := by
    change ‖iteratedFDeriv ℝ 2 v y‖ = ‖fderiv ℝ (∇ v) y‖
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    change _ = ‖iteratedFDeriv ℝ 1 ((InnerProductSpace.toDual ℝ E).symm ∘ fderiv ℝ v) y‖
    rw [(InnerProductSpace.toDual ℝ E).symm.norm_iteratedFDeriv_comp_left,
      norm_iteratedFDeriv_fderiv]
  rw [hnorm_eq]
  have hSym : ∀ a b : E, ⟪H a, b⟫_ℝ = ⟪a, H b⟫_ℝ := isSymmetric_fderiv_gradient hv
  refine ContinuousLinearMap.opNorm_le_bound H hΛ fun w ↦ ?_
  by_cases hw : w = 0
  · simp [hw]
  by_cases hHw : H w = 0
  · rw [hHw, norm_zero]; positivity
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hHw_pos : 0 < ‖H w‖ := norm_pos_iff.mpr hHw
  let a : E := ‖w‖⁻¹ • w
  let b : E := ‖H w‖⁻¹ • H w
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
  have hb_norm : ‖b‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hHw_pos.ne']
  have hpol : 4 * ⟪H a, b⟫_ℝ = ⟪H (a + b), a + b⟫_ℝ - ⟪H (a - b), a - b⟫_ℝ := by
    rw [map_add, map_sub, inner_add_left, inner_add_right, inner_add_right, inner_sub_left,
      inner_sub_right, inner_sub_right, hSym b a, real_inner_comm b (H a)]
    ring
  have hpar : ‖a + b‖ ^ 2 + ‖a - b‖ ^ 2 = 4 := by
    have h := parallelogram_law_with_norm ℝ a b
    rw [ha_norm, hb_norm] at h; linarith
  have hinner_le : ⟪H a, b⟫_ℝ ≤ Λ := by
    have h4 : 4 * ⟪H a, b⟫_ℝ ≤ 4 * Λ := by
      rw [hpol]
      have h1 := hup (a + b)
      have h2 := hlow (a - b)
      have h3 := hup (a - b)
      have h4' : ⟪H (a + b), a + b⟫_ℝ - ⟪H (a - b), a - b⟫_ℝ ≤
          Λ * (‖a + b‖ ^ 2 + ‖a - b‖ ^ 2) := by
        nlinarith [sq_nonneg ‖a - b‖]
      rw [hpar] at h4'; linarith
    linarith
  have hval : ⟪H a, b⟫_ℝ = ‖H w‖ / ‖w‖ := by
    dsimp only [a, b]
    rw [map_smul, real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq]
    field_simp [hw_pos.ne', hHw_pos.ne']
  rw [hval, div_le_iff₀ hw_pos] at hinner_le
  exact hinner_le

/-- Uniform `C⁰`–`C³` bounds on `D.chartScaledRho x₀` on `closedBall 0 (2 * r₀)`
for every `x₀ ∈ D.domain`. -/
private lemma chartScaledRho_C3_bounds (D : SmoothStrictlyConvexDomain n)
    {r₀ : D.ChartRadius} (hr₀ : D.IsUniformChartRadius r₀) :
    ∃ B₁ B₂ B₃ : ℝ, 0 ≤ B₁ ∧ 0 ≤ B₂ ∧ 0 ≤ B₃ ∧
      ∀ x₀ ∈ D.domain, ∀ y ∈ closedBall (0 : E) (2 * r₀.val),
        (1 / 2 : ℝ) ≤ D.chartScaledRho x₀ y ∧
        ‖fderiv ℝ (D.chartScaledRho x₀) y‖ ≤ B₁ ∧
        ‖iteratedFDeriv ℝ 2 (D.chartScaledRho x₀) y‖ ≤ B₂ ∧
        ‖iteratedFDeriv ℝ 3 (D.chartScaledRho x₀) y‖ ≤ B₃ := by
  have hcont2 : ContinuousOn (iteratedFDeriv ℝ 2 D.ρ) (closure D.domain) :=
    (D.smooth.continuous_iteratedFDeriv (m := 2) (by simp)).continuousOn
  have hcont3 : ContinuousOn (iteratedFDeriv ℝ 3 D.ρ) (closure D.domain) :=
    (D.smooth.continuous_iteratedFDeriv (m := 3) (by simp)).continuousOn
  obtain ⟨M₂', hM₂'⟩ := D.isCompact_closure_domain.exists_bound_of_continuousOn hcont2
  obtain ⟨M₃', hM₃'⟩ := D.isCompact_closure_domain.exists_bound_of_continuousOn hcont3
  let M_ρ2 : ℝ := max M₂' 0
  let M_ρ3 : ℝ := max M₃' 0
  let S_bnd : ℝ := Real.sqrt (2 * D.maxNegRho / D.c₀)
  let B₁ : ℝ := 4 * Real.sqrt 2
  let B₂ : ℝ := 2 * M_ρ2 / D.c₀
  let B₃ : ℝ := (2 * M_ρ3 / D.c₀) * S_bnd
  have hB₁_nn : 0 ≤ B₁ := by dsimp only [B₁]; positivity
  have hB₂_nn : 0 ≤ B₂ := by have := D.hc₀; dsimp only [B₂, M_ρ2]; positivity
  have hB₃_nn : 0 ≤ B₃ := by have := D.hc₀; dsimp only [B₃, M_ρ3, S_bnd]; positivity
  refine ⟨B₁, B₂, B₃, hB₁_nn, hB₂_nn, hB₃_nn, fun x₀ hx₀ y hy ↦ ?_⟩
  have hpos₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
  have hρne : D.ρ x₀ ≠ 0 := (neg_pos.mp hpos₀).ne
  have hTy : D.chartMap x₀ y ∈ D.domain := r₀.mapsTo x₀ hx₀ hy
  have hpos_Ty : 0 < -D.ρ (D.chartMap x₀ y) := neg_pos.mpr hTy
  have heq_rho := hr₀.equiv_rho x₀ hx₀ y hy
  have hlow : (1 / 2 : ℝ) ≤ D.chartScaledRho x₀ y := by
    rw [chartScaledRho_eq, inv_mul_eq_div, le_div_iff₀ hpos₀]; linarith [heq_rho.1]
  have h1 : ‖fderiv ℝ (D.chartScaledRho x₀) y‖ ≤ B₁ := by
    refine ContinuousLinearMap.opNorm_le_bound _ hB₁_nn fun w ↦ ?_
    rw [D.fderiv_chartScaledRho, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_mul, abs_of_pos (inv_pos.mpr hpos₀),
      ← inner_gradient_left]
    have hbm := D.inner_blaschkeMetric_apply hTy (D.chartInvSqrt x₀ w) (D.chartInvSqrt x₀ w)
    have hhess_nn : 0 ≤ (2 * (-D.ρ (D.chartMap x₀ y)))⁻¹ *
        ⟪fderiv ℝ (∇ D.ρ) (D.chartMap x₀ y) (D.chartInvSqrt x₀ w),
          D.chartInvSqrt x₀ w⟫_ℝ := by
      have hsc := D.strictConvex _ (subset_closure hTy) (D.chartInvSqrt x₀ w)
      have hnn : 0 ≤ D.c₀ * ‖D.chartInvSqrt x₀ w‖ ^ 2 :=
        mul_nonneg D.hc₀.le (sq_nonneg _)
      exact mul_nonneg (inv_nonneg.mpr (by positivity)) (hnn.trans hsc)
    have hell := (hr₀.elliptic x₀ hx₀ y hy w).2
    have hbm_le : ⟪D.blaschkeMetric (D.chartMap x₀ y) (D.chartInvSqrt x₀ w),
        D.chartInvSqrt x₀ w⟫_ℝ ≤ 2 * ‖w‖ ^ 2 := by
      have hS_sym := isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀)
        (D.posDef_blaschkeMetric hx₀)
      have hs := hS_sym (D.blaschkeMetric (D.chartMap x₀ y) (D.chartInvSqrt x₀ w)) w
      change ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ =
        ⟪D.blaschkeMetric (D.chartMap x₀ y) (D.chartInvSqrt x₀ w), D.chartInvSqrt x₀ w⟫_ℝ at hs
      linarith
    have hsq_le : (4 * (-D.ρ (D.chartMap x₀ y)) ^ 2)⁻¹ *
        ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ ^ 2 ≤ 2 * ‖w‖ ^ 2 := by
      nlinarith [hbm, hhess_nn, hbm_le,
        show ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ *
            ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ =
          ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ ^ 2 by ring]
    have h4pos : 0 < 4 * (-D.ρ (D.chartMap x₀ y)) ^ 2 := by positivity
    have hsq2 : ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ ^ 2 ≤
        (2 * Real.sqrt 2 * (-D.ρ (D.chartMap x₀ y)) * ‖w‖) ^ 2 := by
      have hmul := (inv_mul_le_iff₀ h4pos).mp hsq_le
      have hsr : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
      nlinarith [show (2 * Real.sqrt 2 * (-D.ρ (D.chartMap x₀ y)) * ‖w‖) ^ 2 =
        4 * Real.sqrt 2 ^ 2 * (-D.ρ (D.chartMap x₀ y)) ^ 2 * ‖w‖ ^ 2 by ring]
    have habs : |⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ| ≤
        2 * Real.sqrt 2 * (-D.ρ (D.chartMap x₀ y)) * ‖w‖ := by
      rw [← sq_abs] at hsq2
      have hr : 0 ≤ 2 * Real.sqrt 2 * (-D.ρ (D.chartMap x₀ y)) * ‖w‖ := by positivity
      nlinarith [sq_nonneg (|⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ| -
        2 * Real.sqrt 2 * (-D.ρ (D.chartMap x₀ y)) * ‖w‖),
        abs_nonneg ⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ]
    have habs2 : |⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ| ≤
        4 * Real.sqrt 2 * (-D.ρ x₀) * ‖w‖ := by
      have hmul := mul_le_mul_of_nonneg_left heq_rho.2
        (by positivity : 0 ≤ 2 * Real.sqrt 2)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (norm_nonneg w)
      linarith
    calc (-D.ρ x₀)⁻¹ * |⟪∇ D.ρ (D.chartMap x₀ y), D.chartInvSqrt x₀ w⟫_ℝ|
        ≤ (-D.ρ x₀)⁻¹ * (4 * Real.sqrt 2 * (-D.ρ x₀) * ‖w‖) :=
          mul_le_mul_of_nonneg_left habs2 (inv_nonneg.mpr hpos₀.le)
      _ = B₁ * ‖w‖ := by dsimp only [B₁]; field_simp [hpos₀.ne', hρne]
  have hS2 : ‖D.chartInvSqrt x₀‖ ^ 2 ≤ 2 * (-D.ρ x₀) / D.c₀ := by
    have h1' := D.norm_chartInvSqrt_le hx₀
    have hsq : Real.sqrt (2 * (-D.ρ x₀) / D.c₀) ^ 2 = 2 * (-D.ρ x₀) / D.c₀ :=
      Real.sq_sqrt (div_nonneg (by positivity) D.hc₀.le)
    nlinarith [norm_nonneg (D.chartInvSqrt x₀), Real.sqrt_nonneg (2 * (-D.ρ x₀) / D.c₀)]
  have hS1 : ‖D.chartInvSqrt x₀‖ ≤ S_bnd :=
    (D.norm_chartInvSqrt_le hx₀).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (D.neg_rho_le_maxNegRho (subset_closure hx₀)) (by norm_num))
      D.hc₀.le))
  have hpull : ∀ k : ℕ, ‖iteratedFDeriv ℝ k (D.chartScaledRho x₀) y‖ ≤
      (-D.ρ x₀)⁻¹ * (‖iteratedFDeriv ℝ k D.ρ (D.chartMap x₀ y)‖ *
        ‖D.chartInvSqrt x₀‖ ^ k) := fun k ↦ by
    have heq : D.chartScaledRho x₀ =
        (-((-D.ρ x₀)⁻¹)) • (fun z ↦ D.ρ (x₀ + D.chartInvSqrt x₀ z)) := by
      ext z; rw [chartScaledRho_eq, chartMap_eq]; simp
    have hcd : ContDiffAt ℝ k (fun z ↦ D.ρ (x₀ + D.chartInvSqrt x₀ z)) y :=
      ((D.smooth.comp (D.contDiff_chartMap x₀)).contDiffAt).of_le (by simp)
    rw [heq, iteratedFDeriv_const_smul_apply hcd, norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (inv_pos.mpr hpos₀)]
    exact mul_le_mul_of_nonneg_left
      (norm_iteratedFDeriv_comp_affine_le D.smooth x₀ (D.chartInvSqrt x₀) k y)
      (inv_nonneg.mpr hpos₀.le)
  have h2 : ‖iteratedFDeriv ℝ 2 (D.chartScaledRho x₀) y‖ ≤ B₂ := by
    have hM : ‖iteratedFDeriv ℝ 2 D.ρ (D.chartMap x₀ y)‖ ≤ M_ρ2 :=
      (hM₂' _ (subset_closure hTy)).trans (le_max_left _ _)
    calc ‖iteratedFDeriv ℝ 2 (D.chartScaledRho x₀) y‖
        ≤ (-D.ρ x₀)⁻¹ * (‖iteratedFDeriv ℝ 2 D.ρ (D.chartMap x₀ y)‖ *
            ‖D.chartInvSqrt x₀‖ ^ 2) := hpull 2
      _ ≤ (-D.ρ x₀)⁻¹ * (M_ρ2 * (2 * (-D.ρ x₀) / D.c₀)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hM hS2 (sq_nonneg _) (le_max_right _ _)) (inv_nonneg.mpr hpos₀.le)
      _ = B₂ := by dsimp only [B₂]; field_simp [hpos₀.ne', hρne, D.hc₀.ne']
  have h3 : ‖iteratedFDeriv ℝ 3 (D.chartScaledRho x₀) y‖ ≤ B₃ := by
    have hM : ‖iteratedFDeriv ℝ 3 D.ρ (D.chartMap x₀ y)‖ ≤ M_ρ3 :=
      (hM₃' _ (subset_closure hTy)).trans (le_max_left _ _)
    have hS3 : ‖D.chartInvSqrt x₀‖ ^ 3 ≤ (2 * (-D.ρ x₀) / D.c₀) * S_bnd := by
      rw [pow_succ]
      exact mul_le_mul hS2 hS1 (norm_nonneg _) (div_nonneg (by positivity) D.hc₀.le)
    calc ‖iteratedFDeriv ℝ 3 (D.chartScaledRho x₀) y‖
        ≤ (-D.ρ x₀)⁻¹ * (‖iteratedFDeriv ℝ 3 D.ρ (D.chartMap x₀ y)‖ *
            ‖D.chartInvSqrt x₀‖ ^ 3) := hpull 3
      _ ≤ (-D.ρ x₀)⁻¹ * (M_ρ3 * ((2 * (-D.ρ x₀) / D.c₀) * S_bnd)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hM hS3 (pow_nonneg (norm_nonneg _) 3) (le_max_right _ _))
            (inv_nonneg.mpr hpos₀.le)
      _ = B₃ := by dsimp only [B₃]; field_simp [hpos₀.ne', hρne, D.hc₀.ne']
  exact ⟨hlow, h1, h2, h3⟩

/-- `HolderOnWith` of `iteratedFDeriv ℝ 2 g` on `closedBall 0 r` with exponent `weightedAlpha`
from a uniform `C³` norm bound `‖iteratedFDeriv ℝ 3 g y‖ ≤ M₃` on `closedBall 0 r`. -/
private lemma holderOnWith_iteratedFDeriv_two_of_C3 {g : E → ℝ} {r M₃ : ℝ}
    (hr : 0 < r) (hM₃ : 0 ≤ M₃)
    (hg : ContDiffOn ℝ 3 g (ball (0 : E) (2 * r)))
    (h3 : ∀ y ∈ closedBall (0 : E) r, ‖iteratedFDeriv ℝ 3 g y‖ ≤ M₃) :
    HolderOnWith (M₃ * (2 * r) ^ (1 / 2 : ℝ)).toNNReal weightedAlpha
      (iteratedFDeriv ℝ 2 g) (closedBall (0 : E) r) := by
  have hsub : closedBall (0 : E) r ⊆ ball (0 : E) (2 * r) :=
    closedBall_subset_ball (by linarith)
  have hdiff_at : ∀ z ∈ closedBall (0 : E) r,
      DifferentiableAt ℝ (iteratedFDeriv ℝ 2 g) z := fun z hz ↦
    ((hg.contDiffAt (isOpen_ball.mem_nhds (hsub hz))).iteratedFDeriv_right
      (m := 1) (i := 2) (by norm_num)).differentiableAt one_ne_zero
  have hfderiv_le : ∀ y ∈ closedBall (0 : E) r,
      ‖fderiv ℝ (iteratedFDeriv ℝ 2 g) y‖ ≤ M₃ := fun y hy ↦ by
    rw [norm_fderiv_iteratedFDeriv]; exact h3 y hy
  have hlip : ∀ y₁ ∈ closedBall (0 : E) r, ∀ y₂ ∈ closedBall (0 : E) r,
      ‖iteratedFDeriv ℝ 2 g y₁ - iteratedFDeriv ℝ 2 g y₂‖ ≤
        M₃ * ‖y₁ - y₂‖ :=
    fun y₁ hy₁ y₂ hy₂ ↦
      (convex_closedBall (0 : E) r).norm_image_sub_le_of_norm_fderiv_le
        hdiff_at hfderiv_le hy₂ hy₁
  refine HolderOnWith.of_dist_le fun y₁ hy₁ y₂ hy₂ ↦ ?_
  have hd_le : dist y₁ y₂ ≤ 2 * r := by
    calc dist y₁ y₂ ≤ dist y₁ 0 + dist 0 y₂ := dist_triangle y₁ 0 y₂
      _ = dist y₁ 0 + dist y₂ 0 := by rw [dist_comm 0 y₂]
      _ ≤ r + r := add_le_add (mem_closedBall.mp hy₁) (mem_closedBall.mp hy₂)
      _ = 2 * r := by ring
  have hd_split : dist y₁ y₂ ≤ (2 * r) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) := by
    have hsq : dist y₁ y₂ ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) =
        dist y₁ y₂ := by
      by_cases h0 : dist y₁ y₂ = 0
      · simp [h0]
      · rw [← Real.rpow_add (lt_of_le_of_ne dist_nonneg (Ne.symm h0))]; norm_num
    have h1 := Real.rpow_le_rpow dist_nonneg hd_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    calc dist y₁ y₂
        = dist y₁ y₂ ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) := hsq.symm
      _ ≤ (2 * r) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg dist_nonneg _)
  have hcoe : ((M₃ * (2 * r) ^ (1 / 2 : ℝ)).toNNReal : ℝ) = M₃ * (2 * r) ^ (1 / 2 : ℝ) :=
    Real.coe_toNNReal _ (by positivity)
  rw [hcoe, dist_eq_norm]
  calc ‖iteratedFDeriv ℝ 2 g y₁ - iteratedFDeriv ℝ 2 g y₂‖
      ≤ M₃ * ‖y₁ - y₂‖ := hlip y₁ hy₁ y₂ hy₂
    _ = M₃ * dist y₁ y₂ := by rw [dist_eq_norm]
    _ ≤ M₃ * ((2 * r) ^ (1 / 2 : ℝ) * dist y₁ y₂ ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hd_split hM₃
    _ = (M₃ * (2 * r) ^ (1 / 2 : ℝ)) * dist y₁ y₂ ^ (weightedAlpha : ℝ) := by
        change _ = (M₃ * (2 * r) ^ (1 / 2 : ℝ)) * dist y₁ y₂ ^ (1 / 2 : ℝ); ring

end LogCalculusHelpers

section ChartCalabiEstimate

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- Uniform `C⁰`, `C¹`, `C²`, `C³` bounds on the chart-rescaled potential
`v(y) = (-u x₀)⁻¹ * u (D.chartMap x₀ y)` over `closedBall 0 r₀.val` via the interior Calabi
cutoff estimate on `ball 0 ((3/2) * r₀.val) ⊂ ball 0 (2 * r₀.val)`. -/
private lemma chartRescaled_C3_bounds (hn : 1 ≤ n)
    (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀)
    {U_F : Set E} {F_ext : E → ℝ} {c_F M_F2 M_F3 C₀ lam₂ Lam₂ : ℝ}
    (hU_open : IsOpen U_F) (hU_sub : closure D.domain ⊆ U_F)
    (hF_cd : ContDiffOn ℝ ∞ F_ext U_F) (hc_F : 0 < c_F)
    (hF_eq : ∀ x ∈ D.domain, F_ext x = D.F₀ x)
    (hF_low : ∀ x ∈ closure D.domain, c_F ≤ F_ext x)
    (hMF2 : 0 ≤ M_F2) (hMF3 : 0 ≤ M_F3)
    (hlog2 : ∀ x ∈ closure D.domain,
      ‖iteratedFDeriv ℝ 2 (fun y ↦ Real.log (F_ext y)) x‖ ≤ M_F2)
    (hlog3 : ∀ x ∈ closure D.domain,
      ‖iteratedFDeriv ℝ 3 (fun y ↦ Real.log (F_ext y)) x‖ ≤ M_F3)
    (hlam₂ : 0 < lam₂) (hLam₂ : lam₂ ≤ Lam₂)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    {u : E → ℝ} (hu_cd : ContDiffOn ℝ ∞ u D.domain)
    (hu_neg : ∀ x ∈ D.domain, u x < 0)
    (hu_pde : ∀ x ∈ D.domain,
      (-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = (D.F₀ x) ^ (1 - t))
    (hu_C0 : ∀ x ∈ D.domain,
      Real.exp (-C₀) * (-D.u₀ x) ≤ -u x ∧ -u x ≤ Real.exp C₀ * (-D.u₀ x))
    (hu_C2 : ∀ x ∈ D.domain, ∀ w : E,
      lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ ≤
        (-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ∧
      (-u x)⁻¹ * ⟪fderiv ℝ (∇ u) x w, w⟫_ℝ ≤
        Lam₂ * ⟪D.blaschkeMetric x w, w⟫_ℝ)
    {x₀ : E} (hx₀ : x₀ ∈ D.domain) :
    let c_v := Real.exp (-2 * C₀) / Real.sqrt 2
    let C_v := Real.exp (2 * C₀) * Real.sqrt 2
    let lam_v := c_v * lam₂ / 2
    let Lam_v := 2 * C_v * Lam₂
    let M_v1 := 2 * C_v / r₀.val
    let R := (3 / 2 : ℝ) * r₀.val
    let D₁ := M_v1 * (Real.sqrt lam_v)⁻¹
    let S_bnd := Real.sqrt (2 * D.maxNegRho / D.c₀)
    let SA_bnd := S_bnd * (Real.sqrt lam_v)⁻¹
    let K₀ := ((n : ℝ) + 2) / c_v
    let F₂ := ((n : ℝ) + 2) * (c_v⁻¹ + D₁ ^ 2 / c_v ^ 2) + M_F2 * SA_bnd ^ 2
    let F₃ := ((n : ℝ) + 2) * (3 * D₁ / c_v ^ 2 + 2 * D₁ ^ 3 / c_v ^ 3) + M_F3 * SA_bnd ^ 3
    let C_cal := calabiConst n lam_v (R ^ 2) (2 * R) 2 K₀ F₂ F₃
    let M_v3 := Lam_v * Real.sqrt Lam_v * Real.sqrt (C_cal / ((5 / 4 : ℝ) * r₀.val ^ 2) ^ 2)
    let v : E → ℝ := fun y ↦ (-u x₀)⁻¹ * u (D.chartMap x₀ y)
    ∀ y ∈ closedBall (0 : E) r₀.val,
      c_v ≤ -v y ∧ ‖fderiv ℝ v y‖ ≤ M_v1 ∧
      ‖iteratedFDeriv ℝ 2 v y‖ ≤ Lam_v ∧ ‖iteratedFDeriv ℝ 3 v y‖ ≤ M_v3 := by
  intro c_v C_v lam_v Lam_v M_v1 R D₁ S_bnd SA_bnd K₀ F₂ F₃ C_cal M_v3 v
  have hLam₂_pos : 0 < Lam₂ := lt_of_lt_of_le hlam₂ hLam₂
  have hcv_pos : 0 < c_v := by dsimp only [c_v]; positivity
  have hCv_pos : 0 < C_v := by dsimp only [C_v]; positivity
  have hlamv_pos : 0 < lam_v := by dsimp only [lam_v]; positivity
  have hLamv_pos : 0 < Lam_v := by dsimp only [Lam_v]; positivity
  have hR_pos : 0 < R := by have := r₀.pos; dsimp only [R]; positivity
  have hMv1_pos : 0 < M_v1 := by have := r₀.pos; dsimp only [M_v1]; positivity
  have hD₁_nn : 0 ≤ D₁ := by dsimp only [D₁]; positivity
  have hSbnd_nn : 0 ≤ S_bnd := Real.sqrt_nonneg _
  have hSA_nn : 0 ≤ SA_bnd := by dsimp only [SA_bnd]; positivity
  have hK₀_nn : 0 ≤ K₀ := by dsimp only [K₀]; positivity
  have hF₂_nn : 0 ≤ F₂ := by dsimp only [F₂]; positivity
  have hF₃_nn : 0 ≤ F₃ := by dsimp only [F₃]; positivity
  let W : Set E := ball (0 : E) (2 * r₀.val)
  let U : Set E := ball (0 : E) R
  have hW_sub_cb : W ⊆ closedBall (0 : E) (2 * r₀.val) := ball_subset_closedBall
  have hU_cl_W : closure U ⊆ W := by
    rw [closure_ball (0 : E) hR_pos.ne']
    exact closedBall_subset_ball (by dsimp only [R]; linarith [r₀.pos])
  have hmaps_W : MapsTo (D.chartMap x₀) W D.domain := fun y hy ↦
    r₀.mapsTo x₀ hx₀ (hW_sub_cb hy)
  have hnu₀_pos : 0 < -u x₀ := neg_pos.mpr (hu_neg x₀ hx₀)
  let S : E →L[ℝ] E := D.chartInvSqrt x₀
  have hS_sym : S.toLinearMap.IsSymmetric :=
    isSymmetric_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀)
  have hS_pd : ∀ w : E, w ≠ 0 → 0 < ⟪S w, w⟫_ℝ :=
    posDef_posDefInvSqrt (D.isSymmetric_blaschkeMetric hx₀) (D.posDef_blaschkeMetric hx₀)
  have hv_cd : ContDiffOn ℝ ∞ v W :=
    contDiffOn_const.mul (hu_cd.comp (D.contDiff_chartMap x₀).contDiffOn hmaps_W)
  -- `C⁰` bounds on `-v` over `W`.
  have hv_bounds : ∀ y ∈ W, c_v ≤ -v y ∧ -v y ≤ C_v := fun y hy ↦ by
    have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hy
    have hC0_x₀ := hu_C0 x₀ hx₀
    have hC0_Ty := hu_C0 _ hTy
    have hρ_eq := hr₀.equiv_rho x₀ hx₀ y (hW_sub_cb hy)
    have hρ₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
    have hu₀_x₀ : 0 < -D.u₀ x₀ := D.neg_u₀_pos_of_mem hx₀
    have hsq_lo : (-D.u₀ x₀) / Real.sqrt 2 ≤ -D.u₀ (D.chartMap x₀ y) := by
      rw [D.neg_u₀, D.neg_u₀, ← Real.sqrt_div hρ₀.le]
      exact Real.sqrt_le_sqrt hρ_eq.1
    have hsq_hi : -D.u₀ (D.chartMap x₀ y) ≤ Real.sqrt 2 * (-D.u₀ x₀) := by
      rw [D.neg_u₀, D.neg_u₀, ← Real.sqrt_mul zero_le_two]
      exact Real.sqrt_le_sqrt hρ_eq.2
    have hnv : -v y = (-u (D.chartMap x₀ y)) / (-u x₀) := by
      dsimp only [v]; rw [div_eq_inv_mul, mul_neg]
    rw [hnv]
    constructor
    · rw [le_div_iff₀ hnu₀_pos]
      have h1 : Real.exp (-2 * C₀) * Real.exp C₀ = Real.exp (-C₀) := by
        rw [← Real.exp_add]; ring_nf
      calc c_v * (-u x₀) ≤ c_v * (Real.exp C₀ * (-D.u₀ x₀)) :=
            mul_le_mul_of_nonneg_left hC0_x₀.2 hcv_pos.le
        _ = Real.exp (-C₀) * ((-D.u₀ x₀) / Real.sqrt 2) := by
            dsimp only [c_v]; rw [← h1]; ring
        _ ≤ Real.exp (-C₀) * (-D.u₀ (D.chartMap x₀ y)) :=
            mul_le_mul_of_nonneg_left hsq_lo (Real.exp_pos _).le
        _ ≤ -u (D.chartMap x₀ y) := hC0_Ty.1
    · rw [div_le_iff₀ hnu₀_pos]
      have h1 : Real.exp (2 * C₀) * Real.exp (-C₀) = Real.exp C₀ := by
        rw [← Real.exp_add]; ring_nf
      calc -u (D.chartMap x₀ y) ≤ Real.exp C₀ * (-D.u₀ (D.chartMap x₀ y)) := hC0_Ty.2
        _ ≤ Real.exp C₀ * (Real.sqrt 2 * (-D.u₀ x₀)) :=
            mul_le_mul_of_nonneg_left hsq_hi (Real.exp_pos _).le
        _ = C_v * (Real.exp (-C₀) * (-D.u₀ x₀)) := by
            dsimp only [C_v]; rw [← h1]; ring
        _ ≤ C_v * (-u x₀) := mul_le_mul_of_nonneg_left hC0_x₀.1 hCv_pos.le
  -- Gradient and Hessian formulas for `v` on `W`.
  have hgrad_v :
      ∀ y ∈ W, ∇ v y = (-u x₀)⁻¹ • S (∇ u (D.chartMap x₀ y)) := fun y hy ↦ by
    have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hy
    have hd_u : HasFDerivAt u (fderiv ℝ u (D.chartMap x₀ y)) (D.chartMap x₀ y) :=
      ((hu_cd.contDiffAt (D.isOpen_domain.mem_nhds hTy)).differentiableAt (by simp)).hasFDerivAt
    have hd_v : HasFDerivAt v ((-u x₀)⁻¹ • (fderiv ℝ u (D.chartMap x₀ y) ∘L S)) y :=
      (hd_u.comp y ((S.hasFDerivAt (x := y)).const_add x₀)).const_mul (-u x₀)⁻¹
    apply (InnerProductSpace.toDual ℝ E).injective
    ext w
    rw [InnerProductSpace.toDual_apply_apply, inner_gradient_left, hd_v.fderiv, smul_apply,
      ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply,
      real_inner_smul_left, ← inner_gradient_left]
    have hs := hS_sym (∇ u (D.chartMap x₀ y)) w
    change ⟪S (∇ u (D.chartMap x₀ y)), w⟫_ℝ =
      ⟪∇ u (D.chartMap x₀ y), S w⟫_ℝ at hs
    rw [hs]; rfl
  have hhess_v : ∀ y ∈ W, fderiv ℝ (∇ v) y =
      (-u x₀)⁻¹ • (S ∘L fderiv ℝ (∇ u) (D.chartMap x₀ y) ∘L S) := fun y hy ↦ by
    have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hy
    have hev : ∇ v =ᶠ[𝓝 y] fun z ↦ (-u x₀)⁻¹ • S (∇ u (D.chartMap x₀ z)) :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hy) hgrad_v
    have hd_gu :
        HasFDerivAt (∇ u) (fderiv ℝ (∇ u) (D.chartMap x₀ y)) (D.chartMap x₀ y) := by
      have hcd_gu : ContDiffAt ℝ ∞ (∇ u) (D.chartMap x₀ y) :=
        (InnerProductSpace.toDual ℝ E).symm.contDiff.contDiffAt.comp _
          ((hu_cd.contDiffAt (D.isOpen_domain.mem_nhds hTy)).fderiv_right (m := ∞) (by simp))
      exact (hcd_gu.differentiableAt (by simp)).hasFDerivAt
    have hd_comp : HasFDerivAt (fun z ↦ (-u x₀)⁻¹ • S (∇ u (D.chartMap x₀ z)))
        ((-u x₀)⁻¹ • (S ∘L fderiv ℝ (∇ u) (D.chartMap x₀ y) ∘L S)) y :=
      (S.hasFDerivAt.comp y (hd_gu.comp y ((S.hasFDerivAt (x := y)).const_add x₀))).const_smul
        (-u x₀)⁻¹
    rw [hev.fderiv_eq, hd_comp.fderiv]
  have hhess_v_inner : ∀ y ∈ W, ∀ w : E,
      ⟪fderiv ℝ (∇ v) y w, w⟫_ℝ =
        (-v y) * ((-u (D.chartMap x₀ y))⁻¹ *
          ⟪fderiv ℝ (∇ u) (D.chartMap x₀ y) (S w), S w⟫_ℝ) := fun y hy w ↦ by
    rw [hhess_v y hy, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      real_inner_smul_left]
    have hs := hS_sym (fderiv ℝ (∇ u) (D.chartMap x₀ y) (S w)) w
    change ⟪S (fderiv ℝ (∇ u) (D.chartMap x₀ y) (S w)), w⟫_ℝ =
      ⟪fderiv ℝ (∇ u) (D.chartMap x₀ y) (S w), S w⟫_ℝ at hs
    rw [hs]
    have hTy_pos : 0 < -u (D.chartMap x₀ y) := neg_pos.mpr (hu_neg _ (hmaps_W hy))
    have hnv : -v y = (-u x₀)⁻¹ * (-u (D.chartMap x₀ y)) := by dsimp only [v]; ring
    rw [hnv, mul_assoc, ← mul_assoc (-u (D.chartMap x₀ y)),
      mul_inv_cancel₀ hTy_pos.ne', one_mul]
  -- Two-sided Hessian bounds on `v` over `W`, and convexity gradient bound on `U`.
  have hv_hess_bounds : ∀ y ∈ W, ∀ w : E,
      lam_v * ‖w‖ ^ 2 ≤ ⟪fderiv ℝ (∇ v) y w, w⟫_ℝ ∧
      ⟪fderiv ℝ (∇ v) y w, w⟫_ℝ ≤ Lam_v * ‖w‖ ^ 2 := fun y hy w ↦ by
    have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hy
    have hvb := hv_bounds y hy
    have hC2 := hu_C2 _ hTy (S w)
    have hell := hr₀.elliptic x₀ hx₀ y (hW_sub_cb hy) w
    have hbm_eq : ⟪D.blaschkeMetric (D.chartMap x₀ y) (S w), S w⟫_ℝ =
        ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ :=
      (hS_sym (D.blaschkeMetric (D.chartMap x₀ y) (S w)) w).symm
    rw [hbm_eq] at hC2
    rw [hhess_v_inner y hy w]
    have hbm_nn : 0 ≤ ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ := by
      linarith [hell.1, sq_nonneg ‖w‖]
    constructor
    · calc lam_v * ‖w‖ ^ 2
          = c_v * (lam₂ * ((1 / 2 : ℝ) * ‖w‖ ^ 2)) := by dsimp only [lam_v]; ring
        _ ≤ (-v y) * (lam₂ * ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ) :=
            mul_le_mul hvb.1 (mul_le_mul_of_nonneg_left hell.1 hlam₂.le) (by positivity)
              (hcv_pos.le.trans hvb.1)
        _ ≤ (-v y) * ((-u (D.chartMap x₀ y))⁻¹ *
              ⟪fderiv ℝ (∇ u) (D.chartMap x₀ y) (S w), S w⟫_ℝ) :=
            mul_le_mul_of_nonneg_left hC2.1 (hcv_pos.le.trans hvb.1)
    · calc (-v y) * ((-u (D.chartMap x₀ y))⁻¹ *
            ⟪fderiv ℝ (∇ u) (D.chartMap x₀ y) (S w), S w⟫_ℝ)
          ≤ C_v * (Lam₂ * ⟪D.pulledBackMetric x₀ y w, w⟫_ℝ) :=
            mul_le_mul hvb.2 hC2.2
              ((mul_nonneg hlam₂.le hbm_nn).trans hC2.1) hCv_pos.le
        _ ≤ C_v * (Lam₂ * (2 * ‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hell.2 hLam₂_pos.le) hCv_pos.le
        _ = Lam_v * ‖w‖ ^ 2 := by dsimp only [Lam_v]; ring
  have hv_pd : ∀ y ∈ W, ∀ w : E, w ≠ 0 →
      0 < ⟪fderiv ℝ (∇ v) y w, w⟫_ℝ := fun y hy w hw ↦
    lt_of_lt_of_le (mul_pos hlamv_pos (sq_pos_of_pos (norm_pos_iff.mpr hw)))
      (hv_hess_bounds y hy w).1
  have hv_grad_U : ∀ y ∈ U, ‖∇ v y‖ ≤ M_v1 := fun y hy ↦ by
    have hball_sub : ball y (r₀.val / 2) ⊆ W := fun z hz ↦ by
      rw [mem_ball, dist_zero_right]
      have hyR : ‖y‖ < R := by simpa [U, mem_ball, dist_zero_right] using hy
      have hzy : ‖z - y‖ < r₀.val / 2 := by simpa [mem_ball, dist_eq_norm] using hz
      have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
        simpa [sub_add_cancel] using norm_add_le (z - y) y
      dsimp only [R] at hyR; linarith
    have hgrad := norm_gradient_le_of_convex_ball isOpen_ball (convex_ball (0 : E) (2 * r₀.val))
      (hv_cd.of_le (by simp))
      (fun z hz w ↦ (mul_nonneg hlamv_pos.le (sq_nonneg ‖w‖)).trans (hv_hess_bounds z hz w).1)
      hCv_pos.le (half_pos r₀.pos)
      (fun z hz ↦ by linarith [(hv_bounds z hz).1])
      (fun z hz ↦ by linarith [(hv_bounds z hz).2])
      hball_sub
    have heq : C_v / (r₀.val / 2) = M_v1 := by dsimp only [M_v1]; ring
    rwa [heq] at hgrad
  -- Monge–Ampère PDE `log det(D² v) = f` on `U`.
  let const₀ : ℝ := Real.log (((-u x₀)⁻¹) ^ (2 * n + 2) * S.det ^ 2)
  let logF : E → ℝ := fun x ↦ Real.log (F_ext x)
  let f : E → ℝ := fun y ↦ const₀ - ((n : ℝ) + 2) * Real.log (-v y) +
    (1 - t) * logF (D.chartMap x₀ y)
  have hS_det_ne : S.det ≠ 0 := by
    rw [det_toLinearMap_eq_coordMatrix_det]
    exact ((coordMatrix_posDef_iff S).mpr ⟨hS_sym, hS_pd⟩).det_pos.ne'
  have hv_pde : ∀ y ∈ U, Real.log (fderiv ℝ (∇ v) y).det = f y := fun y hy ↦ by
    have hyW : y ∈ W := hU_cl_W (subset_closure hy)
    have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hyW
    have hdet_v : (fderiv ℝ (∇ v) y).det =
        ((-u x₀)⁻¹) ^ n * S.det ^ 2 * (fderiv ℝ (∇ u) (D.chartMap x₀ y)).det := by
      rw [hhess_v y hyW]
      change ((-u x₀)⁻¹ • (S.toLinearMap.comp
        ((fderiv ℝ (∇ u) (D.chartMap x₀ y)).toLinearMap.comp S.toLinearMap))).det = _
      rw [LinearMap.det_smul, finrank_euclideanSpace_fin, LinearMap.det_comp, LinearMap.det_comp]
      change ((-u x₀)⁻¹) ^ n *
        (S.det * ((fderiv ℝ (∇ u) (D.chartMap x₀ y)).det * S.det)) = _
      ring
    have hTy_pos : 0 < -u (D.chartMap x₀ y) := neg_pos.mpr (hu_neg _ hTy)
    have hnv_pos : 0 < -v y := lt_of_lt_of_le hcv_pos (hv_bounds y hyW).1
    have hF_pos : 0 < F_ext (D.chartMap x₀ y) :=
      lt_of_lt_of_le hc_F (hF_low _ (subset_closure hTy))
    have hdet_u : (fderiv ℝ (∇ u) (D.chartMap x₀ y)).det =
        ((-u (D.chartMap x₀ y)) ^ (n + 2))⁻¹ * (F_ext (D.chartMap x₀ y)) ^ (1 - t) := by
      have hpde := hu_pde _ hTy
      rw [← hF_eq _ hTy] at hpde
      have hne : (-u (D.chartMap x₀ y)) ^ (n + 2) ≠ 0 := pow_ne_zero _ hTy_pos.ne'
      field_simp [hne]; linarith
    have hprod_eq : (fderiv ℝ (∇ v) y).det =
        (((-u x₀)⁻¹) ^ (2 * n + 2) * S.det ^ 2) * (((-v y) ^ (n + 2))⁻¹ *
          (F_ext (D.chartMap x₀ y)) ^ (1 - t)) := by
      rw [hdet_v, hdet_u]
      have hrel : -u (D.chartMap x₀ y) = (-u x₀) * (-v y) := by
        dsimp only [v]
        rw [mul_neg, ← mul_assoc, mul_inv_cancel₀ hnu₀_pos.ne', one_mul]
      rw [hrel, mul_pow, mul_inv]
      have hpow :
          ((-u x₀)⁻¹) ^ n * ((-u x₀) ^ (n + 2))⁻¹ = ((-u x₀)⁻¹) ^ (2 * n + 2) := by
        rw [← inv_pow, ← pow_add]; congr 1; omega
      calc ((-u x₀)⁻¹) ^ n * S.det ^ 2 *
            (((-u x₀) ^ (n + 2))⁻¹ * ((-v y) ^ (n + 2))⁻¹ *
              (F_ext (D.chartMap x₀ y)) ^ (1 - t))
          = (((-u x₀)⁻¹) ^ n * ((-u x₀) ^ (n + 2))⁻¹) * S.det ^ 2 *
              (((-v y) ^ (n + 2))⁻¹ * (F_ext (D.chartMap x₀ y)) ^ (1 - t)) := by ring
        _ = (((-u x₀)⁻¹) ^ (2 * n + 2) * S.det ^ 2) *
              (((-v y) ^ (n + 2))⁻¹ * (F_ext (D.chartMap x₀ y)) ^ (1 - t)) := by rw [hpow]
    have hc_pos : 0 < ((-u x₀)⁻¹) ^ (2 * n + 2) * S.det ^ 2 :=
      mul_pos (pow_pos (inv_pos.mpr hnu₀_pos) _) (sq_pos_of_ne_zero hS_det_ne)
    have hrhs_pos : 0 < ((-v y) ^ (n + 2))⁻¹ * (F_ext (D.chartMap x₀ y)) ^ (1 - t) :=
      mul_pos (inv_pos.mpr (pow_pos hnv_pos _)) (Real.rpow_pos_of_pos hF_pos _)
    rw [hprod_eq, Real.log_mul hc_pos.ne' hrhs_pos.ne',
      Real.log_mul (inv_pos.mpr (pow_pos hnv_pos _)).ne' (Real.rpow_pos_of_pos hF_pos _).ne',
      Real.log_inv, Real.log_pow, Real.log_rpow hF_pos]
    dsimp only [f, const₀, logF]; push_cast; ring
  -- Apply `calabi_third_order_cutoff_bound` with quadratic ball cutoff `φ(y) = R² - ‖y‖²`.
  let φ : E → ℝ := fun y ↦ R ^ 2 - ‖y‖ ^ 2
  have hφ_cd : ContDiffOn ℝ 2 φ W :=
    contDiffOn_const.sub (contDiff_norm_sq ℝ (n := 2)).contDiffOn
  have hφ_pos : ∀ y ∈ U, 0 < φ y := fun y hy ↦ by
    have hlt : ‖y‖ < R := by simpa [U, mem_ball, dist_zero_right] using hy
    have hsq : ‖y‖ ^ 2 < R ^ 2 := sq_lt_sq' (by linarith [norm_nonneg y]) hlt
    dsimp only [φ]; linarith
  have hφ_fr : ∀ y ∈ frontier U, φ y = 0 := fun y hy ↦ by
    have hsp : y ∈ sphere (0 : E) R := frontier_ball_subset_sphere hy
    have hnr : ‖y‖ = R := by simpa [mem_sphere, dist_zero_right] using hsp
    dsimp only [φ]; rw [hnr, sub_self]
  have hφ_le : ∀ y ∈ U, φ y ≤ R ^ 2 := fun y _ ↦ by
    dsimp only [φ]; linarith [sq_nonneg ‖y‖]
  have hφ_d1_eq : ∀ (w : E) (y : E), dirDeriv w φ y = -2 * ⟪y, w⟫_ℝ := fun w y ↦ by
    have hdiff : DifferentiableAt ℝ φ y :=
      (contDiff_const.sub (contDiff_norm_sq ℝ (n := 2))).differentiable (by norm_num) y
    rw [dirDeriv_eq_deriv_line hdiff]
    have hline : (fun s : ℝ ↦ φ (y + s • w)) = fun s ↦
        (R ^ 2 - ‖y‖ ^ 2) - (2 * ⟪y, w⟫_ℝ) * s - ‖w‖ ^ 2 * s ^ 2 := funext fun s ↦ by
      dsimp only [φ]
      rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow |s| ‖w‖ 2, sq_abs,
        real_inner_smul_right]
      ring
    rw [hline]
    have hd : HasDerivAt
        (fun s : ℝ ↦ (R ^ 2 - ‖y‖ ^ 2) - (2 * ⟪y, w⟫_ℝ) * s - ‖w‖ ^ 2 * s ^ 2)
        (-2 * ⟪y, w⟫_ℝ) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ (2 * ⟪y, w⟫_ℝ) * s) (2 * ⟪y, w⟫_ℝ) 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * ⟪y, w⟫_ℝ)
      have h2 : HasDerivAt (fun s : ℝ ↦ ‖w‖ ^ 2 * s ^ 2) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (‖w‖ ^ 2)
      have h3 := ((hasDerivAt_const (0 : ℝ) (R ^ 2 - ‖y‖ ^ 2)).sub h1).sub h2
      refine h3.congr_deriv ?_; ring
    exact hd.deriv
  have hφ1 : ∀ y ∈ U, ∀ w : E, |dirDeriv w φ y| ≤ (2 * R) * ‖w‖ := fun y hy w ↦ by
    rw [hφ_d1_eq, abs_mul, abs_neg, abs_of_pos zero_lt_two]
    have hyR : ‖y‖ ≤ R := (by simpa [U, mem_ball, dist_zero_right] using hy : ‖y‖ < R).le
    have hcs := abs_real_inner_le_norm y w
    calc 2 * |⟪y, w⟫_ℝ|
        ≤ 2 * (‖y‖ * ‖w‖) := mul_le_mul_of_nonneg_left hcs zero_le_two
      _ ≤ 2 * (R * ‖w‖) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hyR (norm_nonneg _)) zero_le_two
      _ = 2 * R * ‖w‖ := by ring
  have hφ2 :
      ∀ y ∈ U, ∀ w : E, |dirDeriv w (dirDeriv w φ) y| ≤ 2 * ‖w‖ ^ 2 := fun y _ w ↦ by
    have heq : dirDeriv w φ = fun z : E ↦ -2 * ⟪z, w⟫_ℝ := funext (hφ_d1_eq w)
    rw [heq]
    have hdiff : DifferentiableAt ℝ (fun z : E ↦ -2 * ⟪z, w⟫_ℝ) y :=
      ((differentiableAt_id (x := y)).inner ℝ (differentiableAt_const w)).const_mul (-2)
    rw [dirDeriv_eq_deriv_line hdiff]
    have hline : (fun s : ℝ ↦ -2 * ⟪y + s • w, w⟫_ℝ) =
        fun s ↦ -2 * ⟪y, w⟫_ℝ + (-2 * ‖w‖ ^ 2) * s := funext fun s ↦ by
      rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]; ring
    rw [hline]
    have hd : HasDerivAt (fun s : ℝ ↦ -2 * ⟪y, w⟫_ℝ + (-2 * ‖w‖ ^ 2) * s)
        (-2 * ‖w‖ ^ 2) 0 := by
      have h1 := ((hasDerivAt_id (0 : ℝ)).const_mul (-2 * ‖w‖ ^ 2)).const_add (-2 * ⟪y, w⟫_ℝ)
      simpa using h1
    rw [hd.deriv, abs_mul, abs_neg, abs_of_pos (zero_lt_two : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg ‖w‖)]
  -- Affine-normalized 2nd and 3rd derivative bounds on `f` at every `y ∈ U`.
  have hf_norm : ∀ y ∈ U,
      (∀ i p : Fin n,
        |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p)
          (fun z ↦ f (y + posDefInvSqrt (fderiv ℝ (∇ v) y) z))) 0| ≤ F₂) ∧
      (∀ i j k : Fin n,
        |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
          (fun z ↦ f (y + posDefInvSqrt (fderiv ℝ (∇ v) y) z)))) 0| ≤
        K₀ * |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
          (fun z ↦ v (y + posDefInvSqrt (fderiv ℝ (∇ v) y) z)))) 0| + F₃) := by
    intro y hyU
    have hyW : y ∈ W := hU_cl_W (subset_closure hyU)
    have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hyW
    have hv3 : ContDiffAt ℝ 3 v y := (hv_cd.contDiffAt (isOpen_ball.mem_nhds hyW)).of_le (by simp)
    have hSym_v : (fderiv ℝ (∇ v) y).toLinearMap.IsSymmetric :=
      isSymmetric_fderiv_gradient (hv3.of_le (by norm_num))
    let A := posDefInvSqrt (fderiv ℝ (∇ v) y)
    let w : E → ℝ := fun z ↦ v (y + A z)
    let h_neg : E → ℝ := fun z ↦ -w z
    let g_F : E → ℝ := fun z ↦ logF (D.chartMap x₀ (y + A z))
    have h0 : y + A 0 = y := by simp
    have haff : ContDiffAt ℝ 3 (fun z : E ↦ y + A z) 0 :=
      contDiffAt_const.add A.contDiff.contDiffAt
    have hv3' : ContDiffAt ℝ 3 v (y + A 0) := by rwa [h0]
    have hw3 : ContDiffAt ℝ 3 w 0 := by
      change ContDiffAt ℝ 3 (v ∘ fun z ↦ y + A z) 0
      exact hv3'.comp (0 : E) haff
    have hh3 : ContDiffAt ℝ 3 h_neg 0 := hw3.neg
    have hlogF3 : ContDiffAt ℝ 3 logF (D.chartMap x₀ y) := by
      have hF3 : ContDiffAt ℝ 3 F_ext (D.chartMap x₀ y) :=
        (hF_cd.contDiffAt (hU_open.mem_nhds (hU_sub (subset_closure hTy)))).of_le (by simp)
      exact hF3.log (lt_of_lt_of_le hc_F (hF_low _ (subset_closure hTy))).ne'
    have hgF_eq : g_F = fun z ↦ logF (D.chartMap x₀ y + (S ∘L A) z) := funext fun z ↦ by
      dsimp only [g_F]; rw [chartMap_eq, chartMap_eq, map_add, ContinuousLinearMap.comp_apply]
      abel_nf; rfl
    have hgF3 : ContDiffAt ℝ 3 g_F 0 := by
      rw [hgF_eq]
      have h0' : D.chartMap x₀ y + (S ∘L A) 0 = D.chartMap x₀ y := by simp
      have hlogF3' : ContDiffAt ℝ 3 logF (D.chartMap x₀ y + (S ∘L A) 0) := by rwa [h0']
      exact hlogF3'.comp (0 : E) (contDiffAt_const.add (S ∘L A).contDiff.contDiffAt)
    have hh0_pos : 0 < h_neg 0 := by
      dsimp only [h_neg, w]; rw [h0]; exact lt_of_lt_of_le hcv_pos (hv_bounds y hyW).1
    have hh0_ge : c_v ≤ h_neg 0 := by
      dsimp only [h_neg, w]; rw [h0]; exact (hv_bounds y hyW).1
    have hA_le : ∀ a : Fin n, ‖A (stdBasis n a)‖ ≤ (Real.sqrt lam_v)⁻¹ := fun a ↦ by
      have h1 := norm_posDefInvSqrt_apply_le hSym_v (hv_pd y hyW) hlamv_pos
        (fun u' ↦ (hv_hess_bounds y hyW u').1) (stdBasis n a)
      simpa [(stdBasis n).orthonormal.1 a] using h1
    have hSA_le : ∀ a : Fin n, ‖(S ∘L A) (stdBasis n a)‖ ≤ SA_bnd := fun a ↦ by
      rw [ContinuousLinearMap.comp_apply]
      have hS_norm : ‖S‖ ≤ S_bnd :=
        (D.norm_chartInvSqrt_le hx₀).trans (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (D.neg_rho_le_maxNegRho (subset_closure hx₀)) (by norm_num))
          D.hc₀.le))
      calc ‖S (A (stdBasis n a))‖
          ≤ ‖S‖ * ‖A (stdBasis n a)‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ S_bnd * (Real.sqrt lam_v)⁻¹ :=
            mul_le_mul hS_norm (hA_le a) (norm_nonneg _) hSbnd_nn
    have hd1_h : ∀ a : Fin n, |dirDeriv (stdBasis n a) h_neg 0| ≤ D₁ := fun a ↦ by
      have h1 : dirDeriv (stdBasis n a) h_neg 0 = -dirDeriv (stdBasis n a) w 0 :=
        dirDeriv_neg _ _ _
      have hd_v0 : DifferentiableAt ℝ v (y + A 0) := by
        rw [h0]; exact hv3.differentiableAt (by norm_num)
      rw [h1, abs_neg, dirDeriv_comp_affine y A hd_v0, h0, dirDeriv_eq, ← inner_gradient_left]
      calc |⟪∇ v y, A (stdBasis n a)⟫_ℝ| ≤ ‖∇ v y‖ * ‖A (stdBasis n a)‖ :=
            abs_real_inner_le_norm _ _
        _ ≤ M_v1 * (Real.sqrt lam_v)⁻¹ :=
            mul_le_mul (hv_grad_U y hyU) (hA_le a) (norm_nonneg _) hMv1_pos.le
    have hid : hessMat (stdBasis n) w 0 = 1 :=
      hessMat_comp_posDefInvSqrt (hv3.of_le (by norm_num)) hSym_v (hv_pd y hyW)
    have hd2_h : ∀ a b : Fin n,
        |dirDeriv (stdBasis n a) (dirDeriv (stdBasis n b) h_neg) 0| ≤ 1 := fun a b ↦ by
      have heq : dirDeriv (stdBasis n b) h_neg = fun z ↦ -dirDeriv (stdBasis n b) w z :=
        funext fun z ↦ dirDeriv_neg _ _ _
      rw [heq, dirDeriv_neg, abs_neg]
      have hmat : dirDeriv (stdBasis n a) (dirDeriv (stdBasis n b) w) 0 =
          (hessMat (stdBasis n) w 0) a b := rfl
      rw [hmat, hid]
      by_cases hab : a = b
      · rw [hab, Matrix.one_apply_eq]; norm_num
      · simp [Matrix.one_apply_ne hab]
    have hd3_h : ∀ a b d : Fin n,
        |dirDeriv (stdBasis n a) (dirDeriv (stdBasis n b) (dirDeriv (stdBasis n d) h_neg)) 0| =
        |dirDeriv (stdBasis n a) (dirDeriv (stdBasis n b) (dirDeriv (stdBasis n d) w)) 0| :=
      fun a b d ↦ by
        have h1 : dirDeriv (stdBasis n d) h_neg = fun z ↦ -dirDeriv (stdBasis n d) w z :=
          funext fun z ↦ dirDeriv_neg _ _ _
        have h2 : dirDeriv (stdBasis n b) (dirDeriv (stdBasis n d) h_neg) =
            fun z ↦ -dirDeriv (stdBasis n b) (dirDeriv (stdBasis n d) w) z := by
          rw [h1]; exact funext fun z ↦ dirDeriv_neg _ _ _
        rw [h2, dirDeriv_neg, abs_neg]
    have hlogh3 : ContDiffAt ℝ 3 (fun z ↦ Real.log (h_neg z)) 0 := hh3.log hh0_pos.ne'
    have hf_decomp : (fun z ↦ f (y + A z)) =
        fun z ↦ const₀ + (-(((n : ℝ) + 2) * Real.log (h_neg z)) + (1 - t) * g_F z) :=
      funext fun z ↦ by dsimp only [f, h_neg, w, g_F]; ring
    have h1t_le : |1 - t| ≤ 1 := by rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
    have hinv1 : (h_neg 0)⁻¹ ≤ c_v⁻¹ := inv_anti₀ hcv_pos hh0_ge
    have hinv2 : ((h_neg 0) ^ 2)⁻¹ ≤ (c_v ^ 2)⁻¹ :=
      inv_anti₀ (sq_pos_of_pos hcv_pos) (pow_le_pow_left₀ hcv_pos.le hh0_ge 2)
    have hinv3 : ((h_neg 0) ^ 3)⁻¹ ≤ (c_v ^ 3)⁻¹ :=
      inv_anti₀ (pow_pos hcv_pos 3) (pow_le_pow_left₀ hcv_pos.le hh0_ge 3)
    have hev_d1 : ∀ p : Fin n,
        dirDeriv (stdBasis n p) (fun z ↦ f (y + A z)) =ᶠ[𝓝 (0 : E)]
        fun z ↦ -((n : ℝ) + 2) * dirDeriv (stdBasis n p) (fun s ↦ Real.log (h_neg s)) z +
          (1 - t) * dirDeriv (stdBasis n p) g_F z := fun p ↦ by
      rw [hf_decomp]
      filter_upwards [hlogh3.eventually (by simp), hgF3.eventually (by simp)] with z hz1 hz2
      have hd1 := hz1.differentiableAt (by norm_num)
      have hd2 := hz2.differentiableAt (by norm_num)
      have hlin :
          (fun s ↦ const₀ + (-(((n : ℝ) + 2) * Real.log (h_neg s)) + (1 - t) * g_F s)) =
          fun s ↦ const₀ + ((-(n + 2 : ℝ)) * Real.log (h_neg s) + (1 - t) * g_F s) :=
        funext fun s ↦ by ring
      rw [hlin, dirDeriv_add (differentiableAt_const const₀)
          ((hd1.const_mul _).fun_add (hd2.const_mul _)), dirDeriv_const, zero_add,
        dirDeriv_add (hd1.const_mul _) (hd2.const_mul _),
        dirDeriv_const_mul _ hd1, dirDeriv_const_mul _ hd2]
    have hsplit2 : ∀ i p : Fin n,
        dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) (fun z ↦ f (y + A z))) 0 =
        -((n : ℝ) + 2) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p)
            (fun z ↦ Real.log (h_neg z))) 0 +
          (1 - t) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) g_F) 0 := by
      intro i p
      have hd1 : DifferentiableAt ℝ (dirDeriv (stdBasis n p) (fun s ↦ Real.log (h_neg s))) 0 :=
        (contDiffAt_dirDeriv (r := 1) (hlogh3.of_le (by norm_num))).differentiableAt one_ne_zero
      have hd2 : DifferentiableAt ℝ (dirDeriv (stdBasis n p) g_F) 0 :=
        (contDiffAt_dirDeriv (r := 1) (hgF3.of_le (by norm_num))).differentiableAt one_ne_zero
      rw [dirDeriv_congr_of_eventuallyEq (hev_d1 p),
        dirDeriv_add (hd1.const_mul _) (hd2.const_mul _),
        dirDeriv_const_mul _ hd1, dirDeriv_const_mul _ hd2]
    constructor
    · intro i p
      rw [hsplit2 i p]
      have hterm1 : |-((n : ℝ) + 2) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p)
          (fun z ↦ Real.log (h_neg z))) 0| ≤
          ((n : ℝ) + 2) * (c_v⁻¹ + D₁ ^ 2 / c_v ^ 2) := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2),
          dirDeriv_dirDeriv_log_pos (hh3.of_le (by norm_num)) hh0_pos]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have ha1 : |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) h_neg) 0 / h_neg 0| ≤
            c_v⁻¹ := by
          rw [abs_div, abs_of_pos hh0_pos, div_eq_mul_inv]
          calc _ ≤ 1 * c_v⁻¹ :=
                mul_le_mul (hd2_h i p) hinv1 (inv_nonneg.mpr hh0_pos.le) zero_le_one
            _ = c_v⁻¹ := one_mul _
        have ha2 : |dirDeriv (stdBasis n i) h_neg 0 * dirDeriv (stdBasis n p) h_neg 0 /
            (h_neg 0) ^ 2| ≤ D₁ ^ 2 / c_v ^ 2 := by
          rw [abs_div, abs_mul, abs_of_pos (sq_pos_of_pos hh0_pos), div_eq_mul_inv]
          have hp : |dirDeriv (stdBasis n i) h_neg 0| * |dirDeriv (stdBasis n p) h_neg 0| ≤
              D₁ ^ 2 := by
            rw [sq]; exact mul_le_mul (hd1_h i) (hd1_h p) (abs_nonneg _) hD₁_nn
          calc _ ≤ D₁ ^ 2 * (c_v ^ 2)⁻¹ :=
                mul_le_mul hp hinv2 (inv_nonneg.mpr (sq_nonneg _)) (sq_nonneg _)
            _ = D₁ ^ 2 / c_v ^ 2 := by ring
        exact (abs_sub _ _).trans (add_le_add ha1 ha2)
      have hterm2 : |(1 - t) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n p) g_F) 0| ≤
          M_F2 * SA_bnd ^ 2 := by
        rw [abs_mul, hgF_eq]
        have h0' : D.chartMap x₀ y + (S ∘L A) 0 = D.chartMap x₀ y := by simp
        rw [dirDeriv_dirDeriv_comp_affine (D.chartMap x₀ y) (S ∘L A)
            (by rw [h0']; exact hlogF3.of_le (by norm_num)), h0']
        have hbd := abs_dirDeriv_dirDeriv_le (hlogF3.of_le (by norm_num))
          (v := (S ∘L A) (stdBasis n i)) (w := (S ∘L A) (stdBasis n p))
        have hbd2 : |dirDeriv ((S ∘L A) (stdBasis n i))
            (dirDeriv ((S ∘L A) (stdBasis n p)) logF) (D.chartMap x₀ y)| ≤
            M_F2 * SA_bnd ^ 2 := by
          calc _ ≤ ‖iteratedFDeriv ℝ 2 logF (D.chartMap x₀ y)‖ *
                ‖(S ∘L A) (stdBasis n i)‖ * ‖(S ∘L A) (stdBasis n p)‖ := hbd
            _ ≤ M_F2 * SA_bnd * SA_bnd :=
                mul_le_mul (mul_le_mul (hlog2 _ (subset_closure hTy)) (hSA_le i)
                  (norm_nonneg _) hMF2) (hSA_le p) (norm_nonneg _) (mul_nonneg hMF2 hSA_nn)
            _ = M_F2 * SA_bnd ^ 2 := by ring
        calc |1 - t| * _ ≤ 1 * (M_F2 * SA_bnd ^ 2) :=
              mul_le_mul h1t_le hbd2 (abs_nonneg _) zero_le_one
          _ = M_F2 * SA_bnd ^ 2 := one_mul _
      exact (abs_add_le _ _).trans (add_le_add hterm1 hterm2)
    · intro i j k
      have hsplit3 :
          dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
            (fun z ↦ f (y + A z)))) 0 =
          -((n : ℝ) + 2) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
              (dirDeriv (stdBasis n k) (fun z ↦ Real.log (h_neg z)))) 0 +
            (1 - t) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
              (dirDeriv (stdBasis n k) g_F)) 0 := by
        have hev2 : dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
            (fun z ↦ f (y + A z))) =ᶠ[𝓝 (0 : E)]
            fun z ↦ -((n : ℝ) + 2) * dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k)
                (fun s ↦ Real.log (h_neg s))) z +
              (1 - t) * dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) g_F) z := by
          filter_upwards [(hev_d1 k).eventually_nhds, hlogh3.eventually (by simp),
            hgF3.eventually (by simp)] with z hz hz1 hz2
          rw [dirDeriv_congr_of_eventuallyEq hz]
          have hd1 : DifferentiableAt ℝ
              (dirDeriv (stdBasis n k) (fun s ↦ Real.log (h_neg s))) z :=
            (contDiffAt_dirDeriv (r := 1) (hz1.of_le (by norm_num))).differentiableAt one_ne_zero
          have hd2 : DifferentiableAt ℝ (dirDeriv (stdBasis n k) g_F) z :=
            (contDiffAt_dirDeriv (r := 1) (hz2.of_le (by norm_num))).differentiableAt one_ne_zero
          rw [dirDeriv_add (hd1.const_mul _) (hd2.const_mul _),
            dirDeriv_const_mul _ hd1, dirDeriv_const_mul _ hd2]
        rw [dirDeriv_congr_of_eventuallyEq hev2]
        have hd1 : DifferentiableAt ℝ
            (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) (fun s ↦ Real.log (h_neg s)))) 0 :=
          (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
            (hlogh3.of_le (by norm_num)))).differentiableAt one_ne_zero
        have hd2 : DifferentiableAt ℝ
            (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) g_F)) 0 :=
          (contDiffAt_dirDeriv (r := 1) (contDiffAt_dirDeriv (r := 2)
            (hgF3.of_le (by norm_num)))).differentiableAt one_ne_zero
        rw [dirDeriv_add (hd1.const_mul _) (hd2.const_mul _),
          dirDeriv_const_mul _ hd1, dirDeriv_const_mul _ hd2]
      rw [hsplit3]
      have hterm1 : |-((n : ℝ) + 2) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
          (dirDeriv (stdBasis n k) (fun z ↦ Real.log (h_neg z)))) 0| ≤
          K₀ * |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
            (dirDeriv (stdBasis n k) w)) 0| +
          ((n : ℝ) + 2) * (3 * D₁ / c_v ^ 2 + 2 * D₁ ^ 3 / c_v ^ 3) := by
        rw [abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 2),
          dirDeriv_three_log_pos hh3 hh0_pos]
        have ha1 : |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
            (dirDeriv (stdBasis n k) h_neg)) 0 / h_neg 0| ≤
            c_v⁻¹ * |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
              (dirDeriv (stdBasis n k) w)) 0| := by
          rw [abs_div, abs_of_pos hh0_pos, div_eq_mul_inv, hd3_h i j k, mul_comm]
          exact mul_le_mul_of_nonneg_right hinv1 (abs_nonneg _)
        have hcross : ∀ a b d : Fin n,
            |dirDeriv (stdBasis n a) (dirDeriv (stdBasis n b) h_neg) 0 *
              dirDeriv (stdBasis n d) h_neg 0| ≤ D₁ := fun a b d ↦ by
          rw [abs_mul]
          calc _ ≤ 1 * D₁ := mul_le_mul (hd2_h a b) (hd1_h d) (abs_nonneg _) zero_le_one
            _ = D₁ := one_mul _
        have ha2 : |(dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) h_neg) 0 *
              dirDeriv (stdBasis n k) h_neg 0 +
            dirDeriv (stdBasis n i) (dirDeriv (stdBasis n k) h_neg) 0 *
              dirDeriv (stdBasis n j) h_neg 0 +
            dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) h_neg) 0 *
              dirDeriv (stdBasis n i) h_neg 0) / (h_neg 0) ^ 2| ≤ 3 * D₁ / c_v ^ 2 := by
          rw [abs_div, abs_of_pos (sq_pos_of_pos hh0_pos), div_eq_mul_inv]
          have hnum : |dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j) h_neg) 0 *
                dirDeriv (stdBasis n k) h_neg 0 +
              dirDeriv (stdBasis n i) (dirDeriv (stdBasis n k) h_neg) 0 *
                dirDeriv (stdBasis n j) h_neg 0 +
              dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) h_neg) 0 *
                dirDeriv (stdBasis n i) h_neg 0| ≤ 3 * D₁ := by
            refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
            linarith [hcross i j k, hcross i k j, hcross j k i]
          calc _ ≤ (3 * D₁) * (c_v ^ 2)⁻¹ :=
                mul_le_mul hnum hinv2 (inv_nonneg.mpr (sq_nonneg _)) (by positivity)
            _ = 3 * D₁ / c_v ^ 2 := by ring
        have ha3 : |2 * dirDeriv (stdBasis n i) h_neg 0 * dirDeriv (stdBasis n j) h_neg 0 *
            dirDeriv (stdBasis n k) h_neg 0 / (h_neg 0) ^ 3| ≤ 2 * D₁ ^ 3 / c_v ^ 3 := by
          rw [abs_div, abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two,
            abs_of_pos (pow_pos hh0_pos 3), div_eq_mul_inv]
          have hp : |dirDeriv (stdBasis n i) h_neg 0| * |dirDeriv (stdBasis n j) h_neg 0| *
              |dirDeriv (stdBasis n k) h_neg 0| ≤ D₁ ^ 3 := by
            have h12 := mul_le_mul (hd1_h i) (hd1_h j) (abs_nonneg _) hD₁_nn
            have h123 := mul_le_mul h12 (hd1_h k) (abs_nonneg _) (mul_nonneg hD₁_nn hD₁_nn)
            linarith [show D₁ * D₁ * D₁ = D₁ ^ 3 by ring]
          calc _ ≤ (2 * D₁ ^ 3) * (c_v ^ 3)⁻¹ :=
                mul_le_mul (by linarith) hinv3 (inv_nonneg.mpr (pow_nonneg hh0_pos.le 3))
                  (by positivity)
            _ = 2 * D₁ ^ 3 / c_v ^ 3 := by ring
        have htri : ∀ a b d : ℝ, |a - b + d| ≤ |a| + |b| + |d| := fun a b d ↦
          (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
        refine (mul_le_mul_of_nonneg_left ((htri _ _ _).trans
          (by linarith [ha1, ha2, ha3] : _ ≤ c_v⁻¹ * |dirDeriv (stdBasis n i)
            (dirDeriv (stdBasis n j) (dirDeriv (stdBasis n k) w)) 0| +
            (3 * D₁ / c_v ^ 2 + 2 * D₁ ^ 3 / c_v ^ 3))) (by positivity)).trans_eq ?_
        dsimp only [K₀]; ring
      have hterm2 : |(1 - t) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
          (dirDeriv (stdBasis n k) g_F)) 0| ≤ M_F3 * SA_bnd ^ 3 := by
        rw [abs_mul, hgF_eq]
        have h0' : D.chartMap x₀ y + (S ∘L A) 0 = D.chartMap x₀ y := by simp
        rw [dirDeriv_three_comp_affine (D.chartMap x₀ y) (S ∘L A)
          (by rw [h0']; exact hlogF3), h0']
        have hbd := abs_dirDeriv_three_le hlogF3
          (v₁ := (S ∘L A) (stdBasis n i)) (v₂ := (S ∘L A) (stdBasis n j))
          (v₃ := (S ∘L A) (stdBasis n k))
        have hbd2 : |dirDeriv ((S ∘L A) (stdBasis n i)) (dirDeriv ((S ∘L A) (stdBasis n j))
            (dirDeriv ((S ∘L A) (stdBasis n k)) logF)) (D.chartMap x₀ y)| ≤
            M_F3 * SA_bnd ^ 3 := by
          calc _ ≤ ‖iteratedFDeriv ℝ 3 logF (D.chartMap x₀ y)‖ *
                ‖(S ∘L A) (stdBasis n i)‖ * ‖(S ∘L A) (stdBasis n j)‖ *
                ‖(S ∘L A) (stdBasis n k)‖ := hbd
            _ ≤ M_F3 * SA_bnd * SA_bnd * SA_bnd :=
                mul_le_mul (mul_le_mul (mul_le_mul (hlog3 _ (subset_closure hTy)) (hSA_le i)
                  (norm_nonneg _) hMF3) (hSA_le j) (norm_nonneg _) (mul_nonneg hMF3 hSA_nn))
                  (hSA_le k) (norm_nonneg _) (by positivity)
            _ = M_F3 * SA_bnd ^ 3 := by ring
        calc |1 - t| * _ ≤ 1 * (M_F3 * SA_bnd ^ 3) :=
              mul_le_mul h1t_le hbd2 (abs_nonneg _) zero_le_one
          _ = M_F3 * SA_bnd ^ 3 := one_mul _
      have htri := abs_add_le
        (-((n : ℝ) + 2) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
          (dirDeriv (stdBasis n k) (fun z ↦ Real.log (h_neg z)))) 0)
        ((1 - t) * dirDeriv (stdBasis n i) (dirDeriv (stdBasis n j)
          (dirDeriv (stdBasis n k) g_F)) 0)
      dsimp only [F₃]; linarith
  have hcal := calabi_third_order_cutoff_bound hn isOpen_ball isOpen_ball isBounded_ball hU_cl_W
    (hv_cd.of_le (by simp)) hφ_cd hv_pd hv_pde hlamv_pos (sq_nonneg R) (by positivity) zero_le_two
    hK₀_nn hF₂_nn hF₃_nn (fun y hy w ↦ (hv_hess_bounds y (hU_cl_W (subset_closure hy)) w).1)
    hφ_pos hφ_fr hφ_le hφ1 hφ2 (fun y hy ↦ (hf_norm y hy).1) (fun y hy ↦ (hf_norm y hy).2)
  -- Conclude `C⁰`, `C¹`, `C²`, `C³` bounds for `v` on `closedBall 0 r₀.val ⊆ U`.
  intro y hy
  have hyU : y ∈ U := closedBall_subset_ball (by dsimp only [R]; linarith [r₀.pos]) hy
  have hyW : y ∈ W := hU_cl_W (subset_closure hyU)
  have hv3_y : ContDiffAt ℝ 3 v y :=
    (hv_cd.contDiffAt (isOpen_ball.mem_nhds hyW)).of_le (by simp)
  have hSym_y : (fderiv ℝ (∇ v) y).toLinearMap.IsSymmetric :=
    isSymmetric_fderiv_gradient (hv3_y.of_le (by norm_num))
  have h1_y : ‖fderiv ℝ v y‖ ≤ M_v1 := by
    have hnorm_eq : ‖fderiv ℝ v y‖ = ‖∇ v y‖ := by
      change ‖fderiv ℝ v y‖ = ‖(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ v y)‖
      rw [LinearIsometryEquiv.norm_map]
    rw [hnorm_eq]; exact hv_grad_U y hyU
  have h2_y : ‖iteratedFDeriv ℝ 2 v y‖ ≤ Lam_v :=
    norm_iteratedFDeriv_two_le_of_hessian_bound (hv3_y.of_le (by norm_num)) hLamv_pos.le
      (fun w ↦ (mul_nonneg hlamv_pos.le (sq_nonneg ‖w‖)).trans (hv_hess_bounds y hyW w).1)
      (fun w ↦ (hv_hess_bounds y hyW w).2)
  have h3_y : ‖iteratedFDeriv ℝ 3 v y‖ ≤ M_v3 := by
    have hφ_ge : (5 / 4 : ℝ) * r₀.val ^ 2 ≤ φ y := by
      have hnr : ‖y‖ ≤ r₀.val := by simpa [mem_closedBall, dist_zero_right] using hy
      have hsq : ‖y‖ ^ 2 ≤ r₀.val ^ 2 := pow_le_pow_left₀ (norm_nonneg y) hnr 2
      dsimp only [φ, R]; nlinarith
    have hS_nn : 0 ≤ calabiS v y := calabiS_nonneg hv3_y hSym_y (hv_pd y hyW)
    have hS_le : calabiS v y ≤ C_cal / ((5 / 4 : ℝ) * r₀.val ^ 2) ^ 2 := by
      have hφ_sq : ((5 / 4 : ℝ) * r₀.val ^ 2) ^ 2 ≤ (φ y) ^ 2 :=
        pow_le_pow_left₀ (by have := r₀.pos; positivity) hφ_ge 2
      have hmul : ((5 / 4 : ℝ) * r₀.val ^ 2) ^ 2 * calabiS v y ≤ C_cal :=
        (mul_le_mul_of_nonneg_right hφ_sq hS_nn).trans (hcal y hyU)
      exact (le_div_iff₀' (sq_pos_of_pos (by have := r₀.pos; positivity))).mpr hmul
    have hnorm3 := norm_iteratedFDeriv_three_le_of_calabiS hv3_y hSym_y (hv_pd y hyW)
      hLamv_pos.le (fun w ↦ (hv_hess_bounds y hyW w).2)
    exact hnorm3.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hS_le) (by positivity))
  exact ⟨(hv_bounds y hyW).1, h1_y, h2_y, h3_y⟩

end ChartCalabiEstimate

section MainAprioriTheorem

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin n)

/-- **Uniform `WeightedC2Alpha` a priori bound along the Cheng–Yau continuity path.**
Let `D : SmoothStrictlyConvexDomain n` (`1 ≤ n`) with a uniform chart radius
`hr₀ : D.IsUniformChartRadius r₀`. Then there exists a constant `M > 0` depending only on
`(D, r₀)` such that every `ψ : WeightedC2Alpha D r₀` whose induced potential
`u(x) = D.u₀(x) * exp(ψ(x))` is `C^∞` strictly convex on `D.domain` and solves
`(-u x) ^ (n + 2) * (fderiv ℝ (∇ u) x).det = (D.F₀ x) ^ (1 - t)` for some `t ∈ [0, 1]`
satisfies `‖ψ‖ ≤ M`. -/
theorem uniform_weightedC2Alpha_apriori_bound (hn : 1 ≤ n)
    (D : SmoothStrictlyConvexDomain n) {r₀ : D.ChartRadius}
    (hr₀ : D.IsUniformChartRadius r₀) :
    ∃ M : ℝ, 0 < M ∧
      ∀ (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      ∀ (ψ : WeightedC2Alpha D r₀),
        ContDiffOn ℝ ∞ (fun x ↦ D.u₀ x * Real.exp (ψ x)) D.domain →
        (∀ x ∈ D.domain, ∀ v : E, v ≠ 0 →
          0 < ⟪fderiv ℝ (∇ fun y ↦ D.u₀ y * Real.exp (ψ y)) x v, v⟫_ℝ) →
        (∀ x ∈ D.domain,
          (-(D.u₀ x * Real.exp (ψ x))) ^ (n + 2) *
            (fderiv ℝ (∇ fun y ↦ D.u₀ y * Real.exp (ψ y)) x).det =
          (D.F₀ x) ^ (1 - t)) →
        ‖ψ‖ ≤ M := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := uniform_C0_bound_of_continuityPDE D
  obtain ⟨lam₂, Lam₂, hlam₂_pos, hlam₂_le, hC₂⟩ :=
    uniform_blaschkeMetric_bounds_of_continuityPDE hn D hr₀
  obtain ⟨B₁_ρ, B₂_ρ, B₃_ρ, hB₁_ρ, hB₂_ρ, hB₃_ρ, hρ_C3⟩ :=
    chartScaledRho_C3_bounds D hr₀
  obtain ⟨U_F, F_ext, c_F, _, hU_open, hU_sub, hF_cd, hc_F, hF_eq, hF_bnd⟩ :=
    D.exists_F₀_smooth_and_bounds
  let U_pos : Set E := U_F ∩ {x : E | 0 < F_ext x}
  have hU_pos_open : IsOpen U_pos := hF_cd.continuousOn.isOpen_inter_preimage hU_open isOpen_Ioi
  have hU_pos_sub : closure D.domain ⊆ U_pos := fun x hx ↦
    ⟨hU_sub hx, lt_of_lt_of_le hc_F (hF_bnd x hx).1⟩
  let logF : E → ℝ := fun x ↦ Real.log (F_ext x)
  have hlogF_cd : ContDiffOn ℝ ∞ logF U_pos := fun x hx ↦
    ((hF_cd.contDiffAt (hU_open.mem_nhds hx.1)).log hx.2.ne').contDiffWithinAt
  have hlogF_cont : ∀ k : ℕ, ContinuousOn (iteratedFDeriv ℝ k logF) (closure D.domain) :=
    fun k ↦ ((hlogF_cd.continuousOn_iteratedFDerivWithin (m := k) (by simp)
      hU_pos_open.uniqueDiffOn).mono hU_pos_sub).congr fun x hx ↦
      (iteratedFDerivWithin_of_isOpen k hU_pos_open (hU_pos_sub hx)).symm
  obtain ⟨M₂', hM₂'⟩ := D.isCompact_closure_domain.exists_bound_of_continuousOn (hlogF_cont 2)
  obtain ⟨M₃', hM₃'⟩ := D.isCompact_closure_domain.exists_bound_of_continuousOn (hlogF_cont 3)
  let M_F2 : ℝ := max M₂' 0
  let M_F3 : ℝ := max M₃' 0
  have hlog2 : ∀ x ∈ closure D.domain, ‖iteratedFDeriv ℝ 2 logF x‖ ≤ M_F2 :=
    fun x hx ↦ (hM₂' x hx).trans (le_max_left _ _)
  have hlog3 : ∀ x ∈ closure D.domain, ‖iteratedFDeriv ℝ 3 logF x‖ ≤ M_F3 :=
    fun x hx ↦ (hM₃' x hx).trans (le_max_left _ _)
  -- Assemble universal constants for `v`, `log(-v)`, `log(chartScaledRho)`, and `ψ`.
  let c_v := Real.exp (-2 * C₀) / Real.sqrt 2
  let C_v := Real.exp (2 * C₀) * Real.sqrt 2
  let lam_v := c_v * lam₂ / 2
  let Lam_v := 2 * C_v * Lam₂
  let M_v1 := 2 * C_v / r₀.val
  let R := (3 / 2 : ℝ) * r₀.val
  let D₁ := M_v1 * (Real.sqrt lam_v)⁻¹
  let S_bnd := Real.sqrt (2 * D.maxNegRho / D.c₀)
  let SA_bnd := S_bnd * (Real.sqrt lam_v)⁻¹
  let K₀ := ((n : ℝ) + 2) / c_v
  let F₂ := ((n : ℝ) + 2) * (c_v⁻¹ + D₁ ^ 2 / c_v ^ 2) + M_F2 * SA_bnd ^ 2
  let F₃ := ((n : ℝ) + 2) * (3 * D₁ / c_v ^ 2 + 2 * D₁ ^ 3 / c_v ^ 3) + M_F3 * SA_bnd ^ 3
  let C_cal := calabiConst n lam_v (R ^ 2) (2 * R) 2 K₀ F₂ F₃
  let M_v3 := Lam_v * Real.sqrt Lam_v * Real.sqrt (C_cal / ((5 / 4 : ℝ) * r₀.val ^ 2) ^ 2)
  have hcv_pos : 0 < c_v := by dsimp only [c_v]; positivity
  have hCv_pos : 0 < C_v := by dsimp only [C_v]; positivity
  have hLam₂_pos : 0 < Lam₂ := lt_of_lt_of_le hlam₂_pos hlam₂_le
  have hLamv_nn : 0 ≤ Lam_v := by dsimp only [Lam_v]; positivity
  have hMv1_nn : 0 ≤ M_v1 := by have := r₀.pos; dsimp only [M_v1]; positivity
  have hMv3_nn : 0 ≤ M_v3 := by dsimp only [M_v3]; positivity
  let L₁_v := M_v1 / c_v
  let L₂_v := Lam_v / c_v + M_v1 ^ 2 / c_v ^ 2
  let L₃_v := M_v3 / c_v + 3 * Lam_v * M_v1 / c_v ^ 2 + 2 * M_v1 ^ 3 / c_v ^ 3
  let L₁_ρ := B₁_ρ / (1 / 2 : ℝ)
  let L₂_ρ := B₂_ρ / (1 / 2 : ℝ) + B₁_ρ ^ 2 / (1 / 2 : ℝ) ^ 2
  let L₃_ρ := B₃_ρ / (1 / 2 : ℝ) + 3 * B₂_ρ * B₁_ρ / (1 / 2 : ℝ) ^ 2 +
    2 * B₁_ρ ^ 3 / (1 / 2 : ℝ) ^ 3
  let M₁_ψ := L₁_v + (1 / 2 : ℝ) * L₁_ρ
  let M₂_ψ := L₂_v + (1 / 2 : ℝ) * L₂_ρ
  let M₃_ψ := L₃_v + (1 / 2 : ℝ) * L₃_ρ
  let M_hol := M₃_ψ * (2 * r₀.val) ^ (1 / 2 : ℝ)
  let M : ℝ := C₀ + M₁_ψ + M₂_ψ + M_hol
  have hM₁_nn : 0 ≤ M₁_ψ := by dsimp only [M₁_ψ, L₁_v, L₁_ρ]; positivity
  have hM₂_nn : 0 ≤ M₂_ψ := by dsimp only [M₂_ψ, L₂_v, L₂_ρ]; positivity
  have hM₃_nn : 0 ≤ M₃_ψ := by dsimp only [M₃_ψ, L₃_v, L₃_ρ]; positivity
  have hMhol_nn : 0 ≤ M_hol := by have := r₀.pos; dsimp only [M_hol]; positivity
  have hM_pos : 0 < M := by dsimp only [M]; linarith
  refine ⟨M, hM_pos, fun t ht ψ hu_cd hu_pd hu_pde ↦ ?_⟩
  let u : E → ℝ := fun x ↦ D.u₀ x * Real.exp (ψ x)
  obtain ⟨hu_cont, hu_fr⟩ := continuousOn_u₀_mul_exp_of_weightedC2Alpha ψ
  have hu_neg : ∀ x ∈ D.domain, u x < 0 := fun x hx ↦
    mul_neg_of_neg_of_pos (D.u₀_neg_of_mem hx) (Real.exp_pos _)
  have hu_C0 := hC₀ t ht u hu_cont hu_cd hu_neg hu_fr hu_pd hu_pde
  have hu_C2 := hC₂ t ht u hu_cont hu_cd hu_neg hu_fr hu_pd hu_pde
  have hψ_C0 : ∀ x ∈ D.domain, |ψ x| ≤ C₀ := fun x hx ↦ by
    have hnu₀ : 0 < -D.u₀ x := D.neg_u₀_pos_of_mem hx
    have hnu : -u x = (-D.u₀ x) * Real.exp (ψ x) := by dsimp only [u]; ring
    have ⟨hlo, hhi⟩ := hu_C0 x hx
    rw [hnu] at hlo hhi
    have hlo' : Real.exp (-C₀) ≤ Real.exp (ψ x) := by nlinarith
    have hhi' : Real.exp (ψ x) ≤ Real.exp C₀ := by nlinarith
    exact abs_le.mpr ⟨Real.exp_le_exp.mp hlo', Real.exp_le_exp.mp hhi'⟩
  refine ψ.norm_le_of_forall_chartC2AlphaNorm_le fun x₀ hx₀ ↦ ?_
  let W : Set E := ball (0 : E) (2 * r₀.val)
  let v : E → ℝ := fun y ↦ (-u x₀)⁻¹ * u (D.chartMap x₀ y)
  let g₁ : E → ℝ := fun y ↦ Real.log (-v y)
  let g₂ : E → ℝ := fun y ↦ Real.log (D.chartScaledRho x₀ y)
  have hmaps_W : MapsTo (D.chartMap x₀) W D.domain := fun y hy ↦
    r₀.mapsTo x₀ hx₀ (ball_subset_closedBall hy)
  have hv_cd : ContDiffOn ℝ ∞ v W :=
    contDiffOn_const.mul (hu_cd.comp (D.contDiff_chartMap x₀).contDiffOn hmaps_W)
  have hψ_chart_eq :
      ∀ y ∈ W, ψ (D.chartMap x₀ y) = ψ x₀ + g₁ y - (1 / 2 : ℝ) * g₂ y := by
    intro y hy
    have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hy
    have hρ₀ : 0 < -D.ρ x₀ := neg_pos.mpr hx₀
    have hρy : 0 < -D.ρ (D.chartMap x₀ y) := neg_pos.mpr hTy
    have hnu₀ : 0 < -D.u₀ x₀ := D.neg_u₀_pos_of_mem hx₀
    have hnv : -v y = Real.exp (ψ (D.chartMap x₀ y) - ψ x₀) *
        Real.sqrt (D.chartScaledRho x₀ y) := by
      have hsq : Real.sqrt (D.chartScaledRho x₀ y) =
          (-D.u₀ (D.chartMap x₀ y)) / (-D.u₀ x₀) := by
        rw [chartScaledRho_eq, inv_mul_eq_div, Real.sqrt_div hρy.le, D.neg_u₀, D.neg_u₀]
      rw [hsq, Real.exp_sub]
      dsimp only [v, u]
      have he : Real.exp (ψ x₀) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hnu₀.ne', he]
    have hsr_pos : 0 < D.chartScaledRho x₀ y := by
      rw [chartScaledRho_eq]; exact mul_pos (inv_pos.mpr hρ₀) hρy
    dsimp only [g₁, g₂]
    rw [hnv, Real.log_mul (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hsr_pos).ne',
      Real.log_exp, Real.log_sqrt hsr_pos.le]
    ring
  have hg₁_cd : ContDiffOn ℝ ∞ g₁ W := fun y hy ↦ by
    have hneg : 0 < -v y := by
      have hTy : D.chartMap x₀ y ∈ D.domain := hmaps_W hy
      dsimp only [v]
      have hmul_neg : -((-u x₀)⁻¹ * u (D.chartMap x₀ y)) =
          (-u x₀)⁻¹ * (-u (D.chartMap x₀ y)) := by ring
      rw [hmul_neg]
      exact mul_pos (inv_pos.mpr (neg_pos.mpr (hu_neg x₀ hx₀))) (neg_pos.mpr (hu_neg _ hTy))
    exact ((hv_cd.contDiffAt (isOpen_ball.mem_nhds hy)).neg.log hneg.ne').contDiffWithinAt
  have hg₂_cd : ContDiffOn ℝ ∞ g₂ W := fun y hy ↦ by
    have hpos : 0 < D.chartScaledRho x₀ y := by
      rw [chartScaledRho_eq]
      exact mul_pos (inv_pos.mpr (neg_pos.mpr hx₀)) (neg_pos.mpr (hmaps_W hy))
    exact (((D.contDiff_chartScaledRho x₀).contDiffAt).log hpos.ne').contDiffWithinAt
  have hψc_cd : ContDiffOn ℝ 3 (ψ ∘ D.chartMap x₀) W := by
    have hcomb : ContDiffOn ℝ 3 (fun y ↦ ψ x₀ + g₁ y - (1 / 2 : ℝ) * g₂ y) W :=
      ((contDiffOn_const.add hg₁_cd).sub (contDiffOn_const.mul hg₂_cd)).of_le (by simp)
    exact hcomb.congr hψ_chart_eq
  have hv_C3 := chartRescaled_C3_bounds hn D hr₀ hU_open hU_sub hF_cd hc_F hF_eq
    (fun x hx ↦ (hF_bnd x hx).1) (le_max_right _ _) (le_max_right _ _) hlog2 hlog3
    hlam₂_pos hlam₂_le ht hu_cd hu_neg hu_pde hu_C0 hu_C2 hx₀
  -- Pointwise `C¹`, `C²`, `C³` bounds for `ψ ∘ D.chartMap x₀` on `closedBall 0 r₀.val`.
  have hψc_derivs : ∀ y ∈ closedBall (0 : E) r₀.val,
      ‖fderiv ℝ (ψ ∘ D.chartMap x₀) y‖ ≤ M₁_ψ ∧
      ‖iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) y‖ ≤ M₂_ψ ∧
      ‖iteratedFDeriv ℝ 3 (ψ ∘ D.chartMap x₀) y‖ ≤ M₃_ψ := by
    intro y hy
    have hyW : y ∈ W := closedBall_subset_ball (by linarith [r₀.pos]) hy
    have hy2 : y ∈ closedBall (0 : E) (2 * r₀.val) := ball_subset_closedBall hyW
    have hv3_at : ContDiffAt ℝ 3 (fun z ↦ -v z) y :=
      ((hv_cd.contDiffAt (isOpen_ball.mem_nhds hyW)).of_le (by simp)).neg
    have hneg_v_norms :
        ‖fderiv ℝ (fun z ↦ -v z) y‖ ≤ M_v1 ∧
        ‖iteratedFDeriv ℝ 2 (fun z ↦ -v z) y‖ ≤ Lam_v ∧
        ‖iteratedFDeriv ℝ 3 (fun z ↦ -v z) y‖ ≤ M_v3 := by
      have ⟨_, h1, h2, h3⟩ := hv_C3 y hy
      refine ⟨?_, ?_, ?_⟩
      · rw [fderiv_fun_neg, norm_neg]; exact h1
      · rw [show (fun z ↦ -v z) = -v from rfl, iteratedFDeriv_neg_apply, norm_neg]; exact h2
      · rw [show (fun z ↦ -v z) = -v from rfl, iteratedFDeriv_neg_apply, norm_neg]; exact h3
    have hg₁_bnd := norm_derivs_log_pos hv3_at hcv_pos hMv1_nn hLamv_nn hMv3_nn
      (hv_C3 y hy).1 hneg_v_norms.1 hneg_v_norms.2.1 hneg_v_norms.2.2
    have hρ_y := hρ_C3 x₀ hx₀ y hy2
    have hg₂_bnd := norm_derivs_log_pos
      (((D.contDiff_chartScaledRho x₀).contDiffAt).of_le (by simp))
      (by norm_num : (0 : ℝ) < 1 / 2) hB₁_ρ hB₂_ρ hB₃_ρ
      hρ_y.1 hρ_y.2.1 hρ_y.2.2.1 hρ_y.2.2.2
    have hev : (ψ ∘ D.chartMap x₀) =ᶠ[𝓝 y]
        fun z ↦ ψ x₀ + g₁ z - (1 / 2 : ℝ) * g₂ z :=
      Filter.Eventually.mono (isOpen_ball.mem_nhds hyW) hψ_chart_eq
    have hg₁_at : ContDiffAt ℝ 3 g₁ y :=
      (hg₁_cd.contDiffAt (isOpen_ball.mem_nhds hyW)).of_le (by simp)
    have hg₂_at : ContDiffAt ℝ 3 g₂ y :=
      (hg₂_cd.contDiffAt (isOpen_ball.mem_nhds hyW)).of_le (by simp)
    have hd_comb : ∀ k : ℕ, 1 ≤ k → k ≤ 3 →
        ‖iteratedFDeriv ℝ k (ψ ∘ D.chartMap x₀) y‖ ≤
          ‖iteratedFDeriv ℝ k g₁ y‖ + (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ k g₂ y‖ :=
      fun k hk1 hk3 ↦ by
        rw [(Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hev k).eq_of_nhds]
        have hk_le : (k : WithTop ℕ∞) ≤ 3 := by exact_mod_cast hk3
        have hc1 : ContDiffAt ℝ k (fun _ : E ↦ ψ x₀) y := contDiffAt_const
        have hc2 : ContDiffAt ℝ k g₁ y := hg₁_at.of_le hk_le
        have hc3 : ContDiffAt ℝ k g₂ y := hg₂_at.of_le hk_le
        have hc3' : ContDiffAt ℝ k ((1 / 2 : ℝ) • g₂) y := hc3.const_smul (1 / 2 : ℝ)
        have h23 : ContDiffAt ℝ k (g₁ - (1 / 2 : ℝ) • g₂) y := hc2.sub hc3'
        have hsub : (fun z ↦ ψ x₀ + g₁ z - (1 / 2 : ℝ) * g₂ z) =
            (fun _ ↦ ψ x₀) + (g₁ - (1 / 2 : ℝ) • g₂) := funext fun z ↦ by simp; ring
        rw [hsub, iteratedFDeriv_add_apply hc1 h23,
          iteratedFDeriv_const_of_ne (by omega : k ≠ 0), Pi.zero_apply, zero_add,
          iteratedFDeriv_sub_apply hc2 hc3', iteratedFDeriv_const_smul_apply hc3]
        calc ‖iteratedFDeriv ℝ k g₁ y - (1 / 2 : ℝ) • iteratedFDeriv ℝ k g₂ y‖
            ≤ ‖iteratedFDeriv ℝ k g₁ y‖ +
                ‖(1 / 2 : ℝ) • iteratedFDeriv ℝ k g₂ y‖ := norm_sub_le _ _
          _ = ‖iteratedFDeriv ℝ k g₁ y‖ +
                (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ k g₂ y‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    refine ⟨?_, ?_, ?_⟩
    · have h1 := hd_comb 1 le_rfl (by norm_num)
      rw [norm_iteratedFDeriv_one, norm_iteratedFDeriv_one, norm_iteratedFDeriv_one] at h1
      dsimp only [M₁_ψ, L₁_v, L₁_ρ]; linarith [hg₁_bnd.1, hg₂_bnd.1]
    · have h2 := hd_comb 2 (by norm_num) (by norm_num)
      dsimp only [M₂_ψ, L₂_v, L₂_ρ]; linarith [hg₁_bnd.2.1, hg₂_bnd.2.1]
    · have h3 := hd_comb 3 (by norm_num) le_rfl
      dsimp only [M₃_ψ, L₃_v, L₃_ρ]; linarith [hg₁_bnd.2.2, hg₂_bnd.2.2]
  have hhol := holderOnWith_iteratedFDeriv_two_of_C3 r₀.pos hM₃_nn hψc_cd
    (fun y hy ↦ (hψc_derivs y hy).2.2)
  have hne_cb : Nonempty (closedBall (0 : E) r₀.val) :=
    ⟨⟨0, mem_closedBall_self r₀.pos.le⟩⟩
  have hsup0 : (⨆ y : closedBall (0 : E) r₀.val, |ψ (D.chartMap x₀ y)|) ≤ C₀ :=
    ciSup_le fun y ↦
      hψ_C0 _ (r₀.mapsTo x₀ hx₀ (closedBall_subset_closedBall (by linarith [r₀.pos]) y.2))
  have hsup1 : (⨆ y : closedBall (0 : E) r₀.val,
      ‖fderiv ℝ (ψ ∘ D.chartMap x₀) y‖) ≤ M₁_ψ :=
    ciSup_le fun y ↦ (hψc_derivs y y.2).1
  have hsup2 : (⨆ y : closedBall (0 : E) r₀.val,
      ‖iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀) y‖) ≤ M₂_ψ :=
    ciSup_le fun y ↦ (hψc_derivs y y.2).2.1
  have hsup_hol : (nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
      (iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀))) : ℝ) ≤ M_hol := by
    have hh : nnHolderNorm weightedAlpha ((closedBall (0 : E) r₀.val).domRestrict
        (iteratedFDeriv ℝ 2 (ψ ∘ D.chartMap x₀))) ≤ M_hol.toNNReal :=
      hhol.holderWith.nnholderNorm_le
    exact (NNReal.coe_le_coe.mpr hh).trans_eq (Real.coe_toNNReal _ hMhol_nn)
  rw [chartC2AlphaNorm_eq]
  dsimp only [M]
  linarith

end MainAprioriTheorem

end TauCeti
