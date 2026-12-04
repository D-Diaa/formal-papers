module

public import PaperLib.NumericalAnalysis.DiscontinuousGalerkin.SimplexInverse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Affine
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Simplicial Polynomial Trace Inequalities and Inverse Scaling Sharpness

Reusable mathematical infrastructure on `Vec2 = EuclideanSpace ℝ (Fin 2)` proving discrete
polynomial trace inequalities and scaling sharpness on planar triangles:

1. **Discrete polynomial trace inequalities** (`\label{thm:dg-simplex-trace-ineq}`):
   boundary $L^2(\partial K, \mu_{\mathrm{HE}}^1)$ trace bound in `(inscribedDiam2D K)⁻¹`
   (`exists_frontier_sq_le_inscribedDiam2D_inv_integral_sq`), together with gradient and
   directional-Hessian trace corollaries (`exists_frontier_grad2D_sq_le`,
   `exists_frontier_hessianNormal_sq_le`).
2. **Necessity of `m ≤ l` and negative-power sharpness** (`\label{thm:dg-simplex-trace-sharpness}`):
   necessity of `m ≤ l` on every affine triangle (`not_exists_polySobolevSeminorm2D_inverse_of_lt`),
   and exact scaling ratios on `scaledRefTri τ hτ` (`diam_scaledRefTri_le`), refuting scale-free
   trace and Sobolev bounds (`trace_ratio_scaledRefTri_one`,
   `not_exists_scaleFree_polySobolevSeminorm2D_of_lt`).

## Main declarations

* Discrete trace inequalities: `exists_frontier_sq_le_inscribedDiam2D_inv_integral_sq`,
  `exists_frontier_grad2D_sq_le`, `exists_frontier_hessianNormal_sq_le`.
* Necessity & sharpness: `not_exists_polySobolevSeminorm2D_inverse_of_lt`, `scaledRefTri`,
  `scaledRefTri_points_zero`, `scaledRefTri_points_one`, `scaledRefTri_points_two`,
  `triArea2D_scaledRefTri`, `triPerimeter2D_scaledRefTri`, `inscribedDiam2D_scaledRefTri`,
  `diam_scaledRefTri_le`, `trace_ratio_scaledRefTri_one`,
  `not_exists_scaleFree_polySobolevSeminorm2D_of_lt`.
-/

@[expose] public section

namespace NumericalAnalysis.DiscontinuousGalerkin

open FiniteElement.TaylorHood MeasureTheory
open PaperLib.FiniteElement.TaylorHood
open scoped ENNReal InnerProductSpace EuclideanGeometry

/-! ### 1. Discrete Polynomial Trace Inequalities (`thm:dg-simplex-trace-ineq`) -/

section DiscreteTraceInequalities

/-- **Discrete polynomial trace inequality** (`\label{thm:dg-simplex-trace-ineq}`): for
`σ_reg > 0` and degree `k`, there exists `C_tr > 0` such that for every `σ_reg`-shape-regular
triangle `K` and every `q ∈ Module.polyFunSubmodule Vec2 k`,
`∫ x in frontier K.closedInterior, (q x) ^ 2 ∂μHE[1] ≤
  C_tr * (inscribedDiam2D K)⁻¹ * ∫ x in K.closedInterior, (q x) ^ 2`. -/
theorem exists_frontier_sq_le_inscribedDiam2D_inv_integral_sq {σ_reg : ℝ} (_hσ : 0 < σ_reg)
    (k : ℕ) :
    ∃ C_tr > 0, ∀ K : Affine.Triangle ℝ Vec2,
      Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K →
      ∀ q ∈ Module.polyFunSubmodule Vec2 k,
        ∫ x in frontier K.closedInterior, (q x) ^ 2 ∂μHE[1] ≤
          C_tr * (inscribedDiam2D K)⁻¹ * ∫ x in K.closedInterior, (q x) ^ 2 := by
  refine ⟨(FiniteElement.discreteTraceConst 2 k (2 * σ_reg)) ^ 2,
    sq_pos_of_pos (FiniteElement.discreteTraceConst_pos 2 k (2 * σ_reg)), fun K hreg q hq ↦ ?_⟩
  have hshape : FiniteElement.IsShapeRegularSimplex K (2 * σ_reg) :=
    (FiniteElement.isShapeRegularSimplex_iff).mpr <| by
      rw [inscribedDiam2D_eq_two_mul_simplexInradius] at hreg
      linarith
  have htr := FiniteElement.diam_mul_setIntegral_frontier_subset_sq_le hshape
    (subset_rfl : frontier K.closedInterior ⊆ frontier K.closedInterior) hq
  simp only [show (2 - 1 : ℕ) = 1 from rfl] at htr
  have hdiam_pos : 0 < Metric.diam K.closedInterior := FiniteElement.diam_closedInterior_pos K
  have hinsc_pos : 0 < inscribedDiam2D K := inscribedDiam2D_pos K
  have hinv_le : (Metric.diam K.closedInterior)⁻¹ ≤ (inscribedDiam2D K)⁻¹ :=
    (inv_le_inv₀ hdiam_pos hinsc_pos).mpr (inscribedDiam2D_le_diam_closedInterior K)
  have hint_nn : 0 ≤ ∫ x in K.closedInterior, (q x) ^ 2 :=
    integral_nonneg fun _ ↦ sq_nonneg _
  calc ∫ x in frontier K.closedInterior, (q x) ^ 2 ∂μHE[1]
      = (Metric.diam K.closedInterior)⁻¹ *
          (Metric.diam K.closedInterior * ∫ x in frontier K.closedInterior, (q x) ^ 2 ∂μHE[1]) := by
          field_simp [hdiam_pos.ne']
    _ ≤ (Metric.diam K.closedInterior)⁻¹ *
          ((FiniteElement.discreteTraceConst 2 k (2 * σ_reg)) ^ 2 *
            ∫ x in K.closedInterior, (q x) ^ 2) :=
          mul_le_mul_of_nonneg_left htr (inv_nonneg.mpr hdiam_pos.le)
    _ = (FiniteElement.discreteTraceConst 2 k (2 * σ_reg)) ^ 2 *
          (Metric.diam K.closedInterior)⁻¹ * ∫ x in K.closedInterior, (q x) ^ 2 := by ring
    _ ≤ (FiniteElement.discreteTraceConst 2 k (2 * σ_reg)) ^ 2 *
          (inscribedDiam2D K)⁻¹ * ∫ x in K.closedInterior, (q x) ^ 2 := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hinv_le (sq_nonneg _)) hint_nn

/-- **Discrete polynomial gradient trace inequality**: boundary integral of `‖grad2D q x‖²` is
bounded by `C * (inscribedDiam2D K)⁻¹ * ∫_K ‖grad2D q‖²`. -/
theorem exists_frontier_grad2D_sq_le {σ_reg : ℝ} (hσ : 0 < σ_reg) (k : ℕ) :
    ∃ C > 0, ∀ K : Affine.Triangle ℝ Vec2,
      Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K →
      ∀ q ∈ Module.polyFunSubmodule Vec2 k,
        ∫ x in frontier K.closedInterior, ‖grad2D q x‖ ^ 2 ∂μHE[1] ≤
          C * (inscribedDiam2D K)⁻¹ * ∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2 := by
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ :=
    exists_frontier_sq_le_inscribedDiam2D_inv_integral_sq hσ k
  refine ⟨C_tr, hCtr_pos, fun K hreg q hq ↦ ?_⟩
  have hqx_mem : partialX q ∈ Module.polyFunSubmodule Vec2 k :=
    coordPartial2D_mem_polyFunSubmodule hq 0
  have hqy_mem : partialY q ∈ Module.polyFunSubmodule Vec2 k :=
    coordPartial2D_mem_polyFunSubmodule hq 1
  have hqx := hCtr K hreg (partialX q) hqx_mem
  have hqy := hCtr K hreg (partialY q) hqy_mem
  have hint_front_x : IntegrableOn (fun x ↦ (partialX q x) ^ 2)
      (frontier K.closedInterior) μHE[1] := by
    rw [frontier_closedInterior_eq_iUnion_triangleEdge]
    exact integrableOn_finite_iUnion.mpr fun i ↦ by
      rw [triangleEdge_eq_segment]
      exact integrableOn_segment_euclideanHausdorff1_of_continuousOn
        ((continuous_of_mem_polyFunSubmodule hqx_mem).pow 2).continuousOn
  have hint_front_y : IntegrableOn (fun x ↦ (partialY q x) ^ 2)
      (frontier K.closedInterior) μHE[1] := by
    rw [frontier_closedInterior_eq_iUnion_triangleEdge]
    exact integrableOn_finite_iUnion.mpr fun i ↦ by
      rw [triangleEdge_eq_segment]
      exact integrableOn_segment_euclideanHausdorff1_of_continuousOn
        ((continuous_of_mem_polyFunSubmodule hqy_mem).pow 2).continuousOn
  have hint_vol_x : IntegrableOn (fun x ↦ (partialX q x) ^ 2) K.closedInterior volume :=
    ((continuous_of_mem_polyFunSubmodule hqx_mem).pow 2).continuousOn.integrableOn_compact
      K.isCompact_closedInterior
  have hint_vol_y : IntegrableOn (fun x ↦ (partialY q x) ^ 2) K.closedInterior volume :=
    ((continuous_of_mem_polyFunSubmodule hqy_mem).pow 2).continuousOn.integrableOn_compact
      K.isCompact_closedInterior
  have hfront_eq : ∫ x in frontier K.closedInterior, ‖grad2D q x‖ ^ 2 ∂μHE[1] =
      (∫ x in frontier K.closedInterior, (partialX q x) ^ 2 ∂μHE[1]) +
      (∫ x in frontier K.closedInterior, (partialY q x) ^ 2 ∂μHE[1]) := by
    rw [← integral_add hint_front_x hint_front_y]
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
    rw [norm_sq_eq_coord_sum, grad2D_zero, grad2D_one]
  have hvol_eq : ∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2 =
      (∫ x in K.closedInterior, (partialX q x) ^ 2) +
      (∫ x in K.closedInterior, (partialY q x) ^ 2) := by
    rw [← integral_add hint_vol_x hint_vol_y]
    refine setIntegral_congr_fun K.isClosed_closedInterior.measurableSet fun x _ ↦ ?_
    rw [norm_sq_eq_coord_sum, grad2D_zero, grad2D_one]
  rw [hfront_eq, hvol_eq]
  linarith

/-- **Discrete polynomial directional-Hessian trace inequality**: for every unit/sub-unit normal
`n : Vec2` (`‖n‖ ≤ 1`), the boundary integral of `‖(D²q) n‖²` is bounded by
`C * ((inscribedDiam2D K) ^ 3)⁻¹ * ∫_K ‖grad2D q‖²`. -/
theorem exists_frontier_hessianNormal_sq_le {σ_reg : ℝ} (hσ : 0 < σ_reg) (k : ℕ) :
    ∃ C > 0, ∀ K : Affine.Triangle ℝ Vec2,
      Metric.diam K.closedInterior ≤ σ_reg * inscribedDiam2D K →
      ∀ q ∈ Module.polyFunSubmodule Vec2 k, ∀ n : Vec2, ‖n‖ ≤ 1 →
        ∫ x in frontier K.closedInterior,
            ((partialX (partialX q) x * n 0 + partialX (partialY q) x * n 1) ^ 2 +
              (partialY (partialX q) x * n 0 + partialY (partialY q) x * n 1) ^ 2) ∂μHE[1] ≤
          C * ((inscribedDiam2D K) ^ 3)⁻¹ * ∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2 := by
  obtain ⟨C_tr, hCtr_pos, hCtr⟩ :=
    exists_frontier_sq_le_inscribedDiam2D_inv_integral_sq hσ k
  obtain ⟨C_inv, hCinv_pos, hCinv⟩ := exists_sum_secondPartials_sq_le_grad_sq hσ k
  refine ⟨C_tr * C_inv, mul_pos hCtr_pos hCinv_pos, fun K hreg q hq n hn ↦ ?_⟩
  have hmem_α : ∀ α : Fin 2 → Fin 2, iteratedPartial2D α q ∈ Module.polyFunSubmodule Vec2 k :=
    fun α ↦ iteratedPartial2D_mem_polyFunSubmodule hq α
  have hfront_meas : MeasurableSet (frontier K.closedInterior) := isClosed_frontier.measurableSet
  have hint_lhs : IntegrableOn (fun x ↦
      (partialX (partialX q) x * n 0 + partialX (partialY q) x * n 1) ^ 2 +
        (partialY (partialX q) x * n 0 + partialY (partialY q) x * n 1) ^ 2)
      (frontier K.closedInterior) μHE[1] := by
    rw [frontier_closedInterior_eq_iUnion_triangleEdge]
    refine integrableOn_finite_iUnion.mpr fun i ↦ by
      rw [triangleEdge_eq_segment]
      refine integrableOn_segment_euclideanHausdorff1_of_continuousOn ?_
      have c1 := continuous_of_mem_polyFunSubmodule (hmem_α ![0, 0])
      have c2 := continuous_of_mem_polyFunSubmodule (hmem_α ![0, 1])
      have c3 := continuous_of_mem_polyFunSubmodule (hmem_α ![1, 0])
      have c4 := continuous_of_mem_polyFunSubmodule (hmem_α ![1, 1])
      have h00 : iteratedPartial2D ![0, 0] q = partialX (partialX q) := rfl
      have h01 : iteratedPartial2D ![0, 1] q = partialX (partialY q) := rfl
      have h10 : iteratedPartial2D ![1, 0] q = partialY (partialX q) := rfl
      have h11 : iteratedPartial2D ![1, 1] q = partialY (partialY q) := rfl
      rw [h00] at c1; rw [h01] at c2; rw [h10] at c3; rw [h11] at c4
      exact (((c1.mul continuous_const).add (c2.mul continuous_const)).pow 2).add
        (((c3.mul continuous_const).add (c4.mul continuous_const)).pow 2) |>.continuousOn
  have hint_term : ∀ α : Fin 2 → Fin 2,
      IntegrableOn (fun x ↦ (iteratedPartial2D α q x) ^ 2) (frontier K.closedInterior) μHE[1] :=
    fun α ↦ by
      rw [frontier_closedInterior_eq_iUnion_triangleEdge]
      exact integrableOn_finite_iUnion.mpr fun i ↦ by
        rw [triangleEdge_eq_segment]
        exact integrableOn_segment_euclideanHausdorff1_of_continuousOn
          ((continuous_of_mem_polyFunSubmodule (hmem_α α)).pow 2).continuousOn
  have hint_rhs : IntegrableOn (fun x ↦ ∑ α : Fin 2 → Fin 2, (iteratedPartial2D α q x) ^ 2)
      (frontier K.closedInterior) μHE[1] :=
    integrable_finsetSum Finset.univ fun α _ ↦ hint_term α
  have hpt_le : ∫ x in frontier K.closedInterior,
      ((partialX (partialX q) x * n 0 + partialX (partialY q) x * n 1) ^ 2 +
        (partialY (partialX q) x * n 0 + partialY (partialY q) x * n 1) ^ 2) ∂μHE[1] ≤
      ∑ α : Fin 2 → Fin 2,
        ∫ x in frontier K.closedInterior, (iteratedPartial2D α q x) ^ 2 ∂μHE[1] := by
    rw [← integral_finsetSum Finset.univ fun α _ ↦ hint_term α]
    exact setIntegral_mono_on hint_lhs hint_rhs hfront_meas
      fun x _ ↦ norm_sq_hessianNormal_le_sum_sq_iteratedPartial2D_two q hn x
  have htr_sum : ∑ α : Fin 2 → Fin 2,
      ∫ x in frontier K.closedInterior, (iteratedPartial2D α q x) ^ 2 ∂μHE[1] ≤
      C_tr * (inscribedDiam2D K)⁻¹ *
        ∑ α : Fin 2 → Fin 2, ∫ x in K.closedInterior, (iteratedPartial2D α q x) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun α _ ↦ hCtr K hreg (iteratedPartial2D α q) (hmem_α α)
  have hinsc_pos : 0 < inscribedDiam2D K := inscribedDiam2D_pos K
  calc ∫ x in frontier K.closedInterior,
        ((partialX (partialX q) x * n 0 + partialX (partialY q) x * n 1) ^ 2 +
          (partialY (partialX q) x * n 0 + partialY (partialY q) x * n 1) ^ 2) ∂μHE[1]
      ≤ ∑ α : Fin 2 → Fin 2,
          ∫ x in frontier K.closedInterior, (iteratedPartial2D α q x) ^ 2 ∂μHE[1] := hpt_le
    _ ≤ C_tr * (inscribedDiam2D K)⁻¹ *
          ∑ α : Fin 2 → Fin 2, ∫ x in K.closedInterior, (iteratedPartial2D α q x) ^ 2 := htr_sum
    _ ≤ C_tr * (inscribedDiam2D K)⁻¹ *
          (C_inv * ((inscribedDiam2D K) ^ 2)⁻¹ * ∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (hCinv K hreg q hq) (by positivity)
    _ = C_tr * C_inv * ((inscribedDiam2D K) ^ 3)⁻¹ *
          ∫ x in K.closedInterior, ‖grad2D q x‖ ^ 2 := by
        field_simp [hinsc_pos.ne']

end DiscreteTraceInequalities

/-! ### 2. Necessity of `m ≤ l` and Negative-Power Sharpness (`thm:dg-simplex-trace-sharpness`) -/

section SharpnessAndNecessity

private lemma coordZero_pow_mem_polyFunSubmodule {l k : ℕ} (hlk : l ≤ k) :
    (fun x : Vec2 ↦ (x 0) ^ l) ∈ Module.polyFunSubmodule Vec2 k := by
  refine Module.mem_polyFunSubmodule_euclidean_iff.mpr ⟨(MvPolynomial.X 0) ^ l, ?_, fun x ↦ by
    simp⟩
  rw [MvPolynomial.mem_restrictTotalDegree]
  exact (MvPolynomial.totalDegree_X_pow 0 l).le.trans hlk

private lemma iteratedPartial2D_coordZero_pow_eq_zero_of_lt {l m : ℕ} (hlm : l < m)
    (γ : Fin m → Fin 2) :
    iteratedPartial2D γ (fun x : Vec2 ↦ (x 0) ^ l) = 0 :=
  iteratedPartial2D_eq_zero_of_lt hlm (coordZero_pow_mem_polyFunSubmodule le_rfl) γ

private lemma iteratedPartial2D_coordZero_pow_all_zero (l : ℕ) (x : Vec2) :
    iteratedPartial2D (fun _ : Fin l ↦ (0 : Fin 2)) (fun y : Vec2 ↦ (y 0) ^ l) x =
      (l.factorial : ℝ) := by
  rw [iteratedPartial2D_coordZero_pow_zeros, Nat.sub_self, pow_zero, mul_one,
    Nat.descFactorial_self]

/-- **Necessity of `m ≤ l`**: whenever `l < m` and `l ≤ k`, `q(x) = x₀ ^ l` lies in
`Module.polyFunSubmodule Vec2 k`, has strictly positive $W^{l, p}(K)$ seminorm, and has
vanishing $W^{m, r}(K)$ seminorm on every triangle `K` and exponents `1 ≤ p, r ≤ ⊤`, so no
inverse inequality can hold. -/
theorem not_exists_polySobolevSeminorm2D_inverse_of_lt {l m k : ℕ} (hlm : l < m) (hlk : l ≤ k)
    (K : Affine.Triangle ℝ Vec2) {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    (fun x : Vec2 ↦ (x 0) ^ l) ∈ Module.polyFunSubmodule Vec2 k ∧
    0 < polySobolevSeminorm2D K l p (fun x : Vec2 ↦ (x 0) ^ l) ∧
    polySobolevSeminorm2D K m r (fun x : Vec2 ↦ (x 0) ^ l) = 0 ∧
    ¬ ∃ C : ℝ, polySobolevSeminorm2D K l p (fun x : Vec2 ↦ (x 0) ^ l) ≤
      C * polySobolevSeminorm2D K m r (fun x : Vec2 ↦ (x 0) ^ l) := by
  let q : Vec2 → ℝ := fun x ↦ (x 0) ^ l
  have hq_mem : q ∈ Module.polyFunSubmodule Vec2 k := coordZero_pow_mem_polyFunSubmodule hlk
  have h_all0 : ∀ x : Vec2,
      iteratedPartial2D (fun _ : Fin l ↦ (0 : Fin 2)) q x = (l.factorial : ℝ) :=
    iteratedPartial2D_coordZero_pow_all_zero l
  have hpos : 0 < polySobolevSeminorm2D K l p q := by
    have hfac_pos : (0 : ℝ) < l.factorial := Nat.cast_pos.mpr (Nat.factorial_pos l)
    by_cases hpt : p = ⊤
    · subst hpt
      rw [polySobolevSeminorm2D_top]
      have hmem0 : K.points 0 ∈ K.closedInterior := K.point_mem_closedInterior 0
      have hbdd : BddAbove ((fun x ↦ |iteratedPartial2D (fun _ : Fin l ↦ (0 : Fin 2)) q x|) ''
          K.closedInterior) :=
        (K.isCompact_closedInterior.image
          (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq_mem _))
          ).bddAbove
      have hle1 : (l.factorial : ℝ) ≤ FiniteElement.supNormOn K.closedInterior
          (iteratedPartial2D (fun _ : Fin l ↦ (0 : Fin 2)) q) := by
        have h2 := FiniteElement.abs_apply_le_supNormOn hbdd hmem0
        rw [h_all0, abs_of_pos hfac_pos] at h2
        exact h2
      exact lt_of_lt_of_le hfac_pos
        (hle1.trans (Finset.le_sup' (fun α : Fin l → Fin 2 ↦
          FiniteElement.supNormOn K.closedInterior (iteratedPartial2D α q))
          (Finset.mem_univ (fun _ ↦ 0))))
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      rw [polySobolevSeminorm2D_of_ne_top K l hpt]
      have hint_pos : 0 < ∫ x in K.closedInterior,
          |iteratedPartial2D (fun _ : Fin l ↦ (0 : Fin 2)) q x| ^ p.toReal := by
        simp_rw [h_all0, abs_of_pos hfac_pos]
        rw [setIntegral_const, smul_eq_mul, volume_real_closedInterior_eq_triArea2D]
        exact mul_pos (triArea2D_pos K) (Real.rpow_pos_of_pos hfac_pos _)
      have hsum_pos : 0 < ∑ α : Fin l → Fin 2,
          ∫ x in K.closedInterior, |iteratedPartial2D α q x| ^ p.toReal :=
        lt_of_lt_of_le hint_pos (Finset.single_le_sum
          (f := fun α : Fin l → Fin 2 ↦
            ∫ x in K.closedInterior, |iteratedPartial2D α q x| ^ p.toReal)
          (fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Finset.mem_univ (fun _ ↦ 0)))
      exact Real.rpow_pos_of_pos hsum_pos _
  have hzero : polySobolevSeminorm2D K m r q = 0 := by
    have hderiv0 : ∀ γ : Fin m → Fin 2, iteratedPartial2D γ q = 0 :=
      iteratedPartial2D_coordZero_pow_eq_zero_of_lt hlm
    by_cases hrt : r = ⊤
    · subst hrt
      rw [polySobolevSeminorm2D_top]
      simp_rw [hderiv0, FiniteElement.supNormOn_zero]
      simp
    · have hr_pos : 0 < r.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hr).ne' hrt
      rw [polySobolevSeminorm2D_of_ne_top K m hrt]
      have hsum0 : (∑ γ : Fin m → Fin 2,
          ∫ x in K.closedInterior, |iteratedPartial2D γ q x| ^ r.toReal) = 0 := by
        refine Finset.sum_eq_zero fun γ _ ↦ ?_
        simp [hderiv0 γ, Real.zero_rpow hr_pos.ne']
      rw [hsum0, Real.zero_rpow (inv_pos.mpr hr_pos).ne']
  refine ⟨hq_mem, hpos, hzero, ?_⟩
  rintro ⟨C, hC⟩
  rw [hzero, mul_zero] at hC
  linarith

/-- Scaled right-isosceles reference triangle
$K_\tau := \tau\,\mathrm{conv}\{(0, 0), (1, 0), (0, 1)\}$ for `τ > 0`. -/
noncomputable def scaledRefTri (τ : ℝ) (hτ : 0 < τ) : Affine.Triangle ℝ Vec2 where
  points := ![vec2 0 0, vec2 τ 0, vec2 0 τ]
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin 3),
      ← linearIndependent_equiv (finSuccAboveEquiv (0 : Fin 3))]
    refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
    have h0 := congrArg (fun u : Vec2 ↦ u 0) hg
    have h1 := congrArg (fun u : Vec2 ↦ u 1) hg
    have hp0 : (![vec2 0 0, vec2 τ 0, vec2 0 τ] : Fin 3 → Vec2) 0 = vec2 0 0 := rfl
    have hp1 : (![vec2 0 0, vec2 τ 0, vec2 0 τ] : Fin 3 → Vec2) 1 = vec2 τ 0 := rfl
    have hp2 : (![vec2 0 0, vec2 τ 0, vec2 0 τ] : Fin 3 → Vec2) 2 = vec2 0 τ := rfl
    simp only [Fin.sum_univ_two, finSuccAboveEquiv_apply, Fin.succAbove_zero, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, Function.comp_apply, vsub_eq_sub, hp0, hp1, hp2, PiLp.add_apply,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply, vec2_zero, vec2_one, smul_eq_mul,
      sub_zero, mul_zero, add_zero, zero_add] at h0 h1
    fin_cases j
    · exact (mul_eq_zero.mp h0).resolve_right hτ.ne'
    · exact (mul_eq_zero.mp h1).resolve_right hτ.ne'

@[simp]
theorem scaledRefTri_points_zero (τ : ℝ) (hτ : 0 < τ) :
    (scaledRefTri τ hτ).points 0 = vec2 0 0 := rfl

@[simp]
theorem scaledRefTri_points_one (τ : ℝ) (hτ : 0 < τ) :
    (scaledRefTri τ hτ).points 1 = vec2 τ 0 := rfl

@[simp]
theorem scaledRefTri_points_two (τ : ℝ) (hτ : 0 < τ) :
    (scaledRefTri τ hτ).points 2 = vec2 0 τ := rfl

/-- Exact unsigned area `τ² / 2` of `scaledRefTri τ hτ`. -/
theorem triArea2D_scaledRefTri (τ : ℝ) (hτ : 0 < τ) :
    triArea2D (scaledRefTri τ hτ) = τ ^ 2 / 2 := by
  rw [triArea2D_def, triSignedArea2D_def]
  simp only [scaledRefTri_points_zero, scaledRefTri_points_one, scaledRefTri_points_two,
    vec2_zero, vec2_one, sub_zero, mul_zero]
  rw [show τ * τ / 2 = τ ^ 2 / 2 by ring, abs_of_pos (by positivity)]

/-- Exact perimeter `(2 + √2) * τ` of `scaledRefTri τ hτ`. -/
theorem triPerimeter2D_scaledRefTri (τ : ℝ) (hτ : 0 < τ) :
    triPerimeter2D (scaledRefTri τ hτ) = (2 + Real.sqrt 2) * τ := by
  rw [triPerimeter2D_def, Fin.sum_univ_three, edgeLength2D_def, edgeLength2D_def, edgeLength2D_def]
  simp only [Fin.reduceAdd, Fin.isValue, scaledRefTri_points_zero, scaledRefTri_points_one,
    scaledRefTri_points_two]
  have h01 : dist (vec2 τ 0) (vec2 0 τ) = Real.sqrt 2 * τ := by
    have hsq : dist (vec2 τ 0) (vec2 0 τ) ^ 2 = (Real.sqrt 2 * τ) ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_coord_sum, mul_pow, Real.sq_sqrt (by norm_num)]
      simp; ring
    nlinarith [dist_nonneg (x := vec2 τ 0) (y := vec2 0 τ),
      mul_nonneg (Real.sqrt_nonneg 2) hτ.le]
  have h02 : dist (vec2 0 τ) (vec2 0 0) = τ := by
    have hsq : dist (vec2 0 τ) (vec2 0 0) ^ 2 = τ ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_coord_sum]; simp
    nlinarith [dist_nonneg (x := vec2 0 τ) (y := vec2 0 0), hτ.le]
  have h12 : dist (vec2 0 0) (vec2 τ 0) = τ := by
    have hsq : dist (vec2 0 0) (vec2 τ 0) ^ 2 = τ ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_coord_sum]; simp
    nlinarith [dist_nonneg (x := vec2 0 0) (y := vec2 τ 0), hτ.le]
  rw [h01, h02, h12]; ring

/-- Exact inscribed-circle diameter `(2 - √2) * τ` of `scaledRefTri τ hτ`. -/
theorem inscribedDiam2D_scaledRefTri (τ : ℝ) (hτ : 0 < τ) :
    inscribedDiam2D (scaledRefTri τ hτ) = (2 - Real.sqrt 2) * τ := by
  rw [inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D,
    triArea2D_scaledRefTri, triPerimeter2D_scaledRefTri]
  have hpos1 : (0 : ℝ) < 2 + Real.sqrt 2 := by positivity
  have hsq : (2 + Real.sqrt 2) * (2 - Real.sqrt 2) = 2 := by
    have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    nlinarith
  field_simp [hτ.ne', hpos1.ne']
  nlinarith

/-- Uniform `(1 + √2)` shape regularity of `scaledRefTri τ hτ` for every `τ > 0`. -/
theorem diam_scaledRefTri_le (τ : ℝ) (hτ : 0 < τ) :
    Metric.diam (scaledRefTri τ hτ).closedInterior ≤
      (1 + Real.sqrt 2) * inscribedDiam2D (scaledRefTri τ hτ) := by
  have hdiam_le : Metric.diam (scaledRefTri τ hτ).closedInterior ≤ Real.sqrt 2 * τ := by
    rw [← (scaledRefTri τ hτ).convexHull_eq_closedInterior, convexHull_diam]
    refine Metric.diam_le_of_forall_dist_le (by positivity) ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hsq : dist ((scaledRefTri τ hτ).points i) ((scaledRefTri τ hτ).points j) ^ 2 ≤
        (Real.sqrt 2 * τ) ^ 2 := by
      rw [dist_eq_norm, norm_sq_eq_coord_sum, mul_pow, Real.sq_sqrt (by norm_num)]
      fin_cases i <;> fin_cases j <;> simp <;> nlinarith [sq_nonneg τ]
    nlinarith [dist_nonneg (x := (scaledRefTri τ hτ).points i) (y := (scaledRefTri τ hτ).points j),
      mul_nonneg (Real.sqrt_nonneg 2) hτ.le]
  rw [inscribedDiam2D_scaledRefTri]
  have h2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have heq : (1 + Real.sqrt 2) * ((2 - Real.sqrt 2) * τ) = Real.sqrt 2 * τ := by nlinarith
  exact hdiam_le.trans_eq heq.symm

/-- **Exact trace ratio sharpness**: on `scaledRefTri τ hτ`, the constant polynomial `1` satisfies
`∫ x in frontier K_τ, 1² dμHE[1] = 4 * (inscribedDiam2D K_τ)⁻¹ * ∫ x in K_τ, 1²`, refuting any
scale-independent trace bound across all `τ > 0` (complementing
`FiniteElement.trace_ratio_thinTriangle2D` and
`FiniteElement.not_exists_uniform_discreteTrace_fin_two`). -/
theorem trace_ratio_scaledRefTri_one (τ : ℝ) (hτ : 0 < τ) :
    (∫ _x in frontier (scaledRefTri τ hτ).closedInterior, (1 : ℝ) ^ 2 ∂μHE[1] =
      4 * (inscribedDiam2D (scaledRefTri τ hτ))⁻¹ *
        ∫ _x in (scaledRefTri τ hτ).closedInterior, (1 : ℝ) ^ 2) ∧
    ¬ ∃ C : ℝ, ∀ (t : ℝ) (ht : 0 < t),
      ∫ _x in frontier (scaledRefTri t ht).closedInterior, (1 : ℝ) ^ 2 ∂μHE[1] ≤
        C * ∫ _x in (scaledRefTri t ht).closedInterior, (1 : ℝ) ^ 2 := by
  have hexact : ∀ (t : ℝ) (ht : 0 < t),
      ∫ _x in frontier (scaledRefTri t ht).closedInterior, (1 : ℝ) ^ 2 ∂μHE[1] =
        4 * (inscribedDiam2D (scaledRefTri t ht))⁻¹ *
          ∫ _x in (scaledRefTri t ht).closedInterior, (1 : ℝ) ^ 2 := fun t ht ↦ by
    let K := scaledRefTri t ht
    have hfront : ∫ _x in frontier K.closedInterior, (1 : ℝ) ^ 2 ∂μHE[1] =
        ∑ i : Fin 3, ∫ _x in triangleEdge K i, (1 : ℝ) ^ 2 ∂μHE[1] :=
      setIntegral_frontier_closedInterior_eq_sum_triangleEdge K fun i ↦ by
        rw [triangleEdge_eq_segment]
        exact integrableOn_segment_euclideanHausdorff1_of_continuousOn continuousOn_const
    have hsum : (∑ i : Fin 3, ∫ _x in triangleEdge K i, (1 : ℝ) ^ 2 ∂μHE[1]) =
        triPerimeter2D K := by
      simp_rw [one_pow, setIntegral_const, smul_eq_mul, mul_one, triangleEdge_eq_segment,
        measureReal_segment_euclideanHausdorff1]
      rfl
    have hvol : ∫ _x in K.closedInterior, (1 : ℝ) ^ 2 = triArea2D K := by
      simp [volume_real_closedInterior_eq_triArea2D]
    rw [hfront, hsum, hvol, inscribedDiam2D_eq_four_mul_triArea2D_div_triPerimeter2D]
    have hperim_pos : 0 < triPerimeter2D (scaledRefTri t ht) := triPerimeter2D_pos _
    have harea_pos : 0 < triArea2D (scaledRefTri t ht) := triArea2D_pos _
    dsimp only [K]
    field_simp [hperim_pos.ne', harea_pos.ne']
  refine ⟨hexact τ hτ, ?_⟩
  rintro ⟨C, hC⟩
  let t : ℝ := 4 / ((2 - Real.sqrt 2) * (max C 0 + 1))
  have h2m : 0 < 2 - Real.sqrt 2 := by
    nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have ht : 0 < t := by positivity
  have hle := hC t ht
  rw [hexact t ht] at hle
  have hvol_pos : 0 < ∫ _x in (scaledRefTri t ht).closedInterior, (1 : ℝ) ^ 2 := by
    simp [volume_real_closedInterior_eq_triArea2D, triArea2D_pos]
  have h4inv : 4 * (inscribedDiam2D (scaledRefTri t ht))⁻¹ ≤ C :=
    le_of_mul_le_mul_right hle hvol_pos
  have hinsc_val : 4 * (inscribedDiam2D (scaledRefTri t ht))⁻¹ = max C 0 + 1 := by
    rw [inscribedDiam2D_scaledRefTri t ht]
    dsimp only [t]
    field_simp [h2m.ne']
  rw [hinsc_val] at h4inv
  linarith [le_max_left C 0, le_max_right C 0]

private lemma coordPartial2D_comp_homothety {k : ℕ} (τ : ℝ) (hτ : 0 < τ)
    {g : Vec2 → ℝ} (hg : g ∈ Module.polyFunSubmodule Vec2 k) (i : Fin 2) :
    coordPartial2D i (g ∘ FiniteElement.homothetyAffineEquiv (0 : Vec2) hτ.ne') =
      τ • (coordPartial2D i g ∘ FiniteElement.homothetyAffineEquiv (0 : Vec2) hτ.ne') := by
  let A := FiniteElement.homothetyAffineEquiv (0 : Vec2) hτ.ne'
  ext v
  have hgd : DifferentiableAt ℝ g (A v) :=
    (FiniteElement.differentiable_and_continuous_fderiv_of_mem_polyFunSubmodule hg).1 (A v)
  have hA_line : HasDerivAt (fun s : ℝ ↦ A (v + s • EuclideanSpace.single i (1 : ℝ)))
      (τ • EuclideanSpace.single i (1 : ℝ)) 0 := by
    have hlin : (fun s : ℝ ↦ A (v + s • EuclideanSpace.single i (1 : ℝ))) =
        fun s : ℝ ↦ A v + s • (τ • EuclideanSpace.single i (1 : ℝ)) := by
      ext s j; simp [A, smul_add, smul_smul, mul_comm s τ]
    rw [hlin]
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (τ • EuclideanSpace.single i (1 : ℝ))).const_add (A v)
  have hgd0 : HasFDerivAt g (fderiv ℝ g (A v))
      (A (v + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ))) := by
    simpa using hgd.hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ g (A (v + s • EuclideanSpace.single i (1 : ℝ))))
      (fderiv ℝ g (A v) (τ • EuclideanSpace.single i (1 : ℝ))) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hgd0 hA_line
  have hl : HasDerivAt (fun s : ℝ ↦ A v + s • EuclideanSpace.single i (1 : ℝ))
      (EuclideanSpace.single i (1 : ℝ)) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single i (1 : ℝ))
      ).const_add (A v)
  have hgd1 : HasFDerivAt g (fderiv ℝ g (A v))
      (A v + (0 : ℝ) • EuclideanSpace.single i (1 : ℝ)) := by
    simpa using hgd.hasFDerivAt
  have hg_line : HasDerivAt (fun s : ℝ ↦ g (A v + s • EuclideanSpace.single i (1 : ℝ)))
      (fderiv ℝ g (A v) (EuclideanSpace.single i (1 : ℝ))) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 hgd1 hl
  have hL : coordPartial2D i (g ∘ A) v =
      fderiv ℝ g (A v) (τ • EuclideanSpace.single i (1 : ℝ)) := by
    fin_cases i <;> exact hline.deriv
  have hR : coordPartial2D i g (A v) = fderiv ℝ g (A v) (EuclideanSpace.single i (1 : ℝ)) := by
    fin_cases i <;> exact hg_line.deriv
  change coordPartial2D i (g ∘ A) v = τ * coordPartial2D i g (A v)
  rw [hL, hR, map_smul, smul_eq_mul]

private lemma iteratedPartial2D_comp_homothety {d : ℕ} (β : Fin d → Fin 2) (τ : ℝ) (hτ : 0 < τ)
    {f : Vec2 → ℝ} {k : ℕ} (hf : f ∈ Module.polyFunSubmodule Vec2 k) :
    ∀ u : Vec2,
      iteratedPartial2D β (f ∘ FiniteElement.homothetyAffineEquiv (0 : Vec2) hτ.ne') u =
        τ ^ d *
          iteratedPartial2D β f (FiniteElement.homothetyAffineEquiv (0 : Vec2) hτ.ne' u) := by
  let A := FiniteElement.homothetyAffineEquiv (0 : Vec2) hτ.ne'
  induction d generalizing f with
  | zero => intro u; simp [iteratedPartial2D_zero]
  | succ d ih =>
    intro u
    have hA_mem : ∀ {g : Vec2 → ℝ}, g ∈ Module.polyFunSubmodule Vec2 k →
        g ∘ A ∈ Module.polyFunSubmodule Vec2 k := fun {g} hg ↦
      FiniteElement.comp_affineEquiv_mem_polyFunSubmodule A hg
    have hsplit : iteratedPartial2D β (f ∘ A) u =
        iteratedPartial2D (fun j ↦ β j.succ) (coordPartial2D (β 0) (f ∘ A)) u :=
      congrFun (coordPartial2D_iteratedPartial2D_comm (β 0) (fun j ↦ β j.succ) (hA_mem hf)) u
    have hcd_mem := coordPartial2D_mem_polyFunSubmodule hf (β 0)
    rw [hsplit, coordPartial2D_comp_homothety τ hτ hf (β 0),
      iteratedPartial2D_smul_poly τ (hA_mem hcd_mem), Pi.smul_apply, smul_eq_mul,
      ih (fun j : Fin d ↦ β j.succ) hcd_mem u]
    have hcomm := congrFun (coordPartial2D_iteratedPartial2D_comm (β 0) (fun j ↦ β j.succ) hf)
      (A u)
    have hsucc : iteratedPartial2D β f (A u) =
        coordPartial2D (β 0) (iteratedPartial2D (fun j ↦ β j.succ) f) (A u) := by
      rcases Fin.exists_iff.mp ⟨β 0, rfl⟩ with _
      by_cases h0 : β 0 = 0
      · rw [iteratedPartial2D_succ_zero h0, h0, coordPartial2D_zero]
      · have h1 : β 0 = 1 := by omega
        rw [iteratedPartial2D_succ_one h1, h1, coordPartial2D_one]
    rw [hsucc, hcomm]
    ring

private lemma polySobolevSeminorm2D_scaledRefTri_coordZero_pow {s l k : ℕ} (hsl : s ≤ l)
    (hlk : l ≤ k) (τ : ℝ) (hτ : 0 < τ) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    polySobolevSeminorm2D (scaledRefTri τ hτ) s p (fun x : Vec2 ↦ (x 0) ^ l) =
      τ ^ ((l : ℝ) - (s : ℝ) + 2 * (p⁻¹).toReal) *
        polySobolevSeminorm2D FiniteElement.refTriangle2D s p (fun x : Vec2 ↦ (x 0) ^ l) := by
  let q : Vec2 → ℝ := fun x ↦ (x 0) ^ l
  have hq_mem : q ∈ Module.polyFunSubmodule Vec2 k := coordZero_pow_mem_polyFunSubmodule hlk
  let A := FiniteElement.homothetyAffineEquiv (0 : Vec2) hτ.ne'
  have himg : A '' FiniteElement.refTriangle2D.closedInterior =
      (scaledRefTri τ hτ).closedInterior := by
    ext y; simp only [Set.mem_image]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [mem_refTriangle2D_closedInterior_iff] at hu
      let w : Fin 3 → ℝ := ![1 - u 0 - u 1, u 0, u 1]
      have hws : ∑ i : Fin 3, w i = 1 := by rw [Fin.sum_univ_three]; simp [w]; ring
      have hcomb : Finset.univ.affineCombination ℝ (scaledRefTri τ hτ).points w = A u := by
        rw [Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hws 0,
          Finset.weightedVSubOfPoint_apply]
        simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, Fin.sum_univ_three,
          scaledRefTri_points_zero, scaledRefTri_points_one, scaledRefTri_points_two]
        ext m; fin_cases m <;> simp [w, A, vec2_zero, vec2_one] <;> ring
      rw [← hcomb, (scaledRefTri τ hτ).affineCombination_mem_closedInterior_iff hws]
      intro i; fin_cases i <;> simp [w] <;> constructor <;> linarith [hu.1, hu.2.1, hu.2.2]
    · intro hy
      rw [← (scaledRefTri τ hτ).convexHull_eq_closedInterior,
        convexHull_range_eq_exists_affineCombination] at hy
      obtain ⟨s, w, hw_nn, hw_sum, hcomb⟩ := hy
      let w' : Fin 3 → ℝ := fun j ↦ if j ∈ s then w j else 0
      have hw'_nn : ∀ j, 0 ≤ w' j := fun j ↦ by by_cases hj : j ∈ s <;> simp [w', hj, hw_nn]
      have hw'_sum : ∑ j : Fin 3, w' j = 1 := by rw [← hw_sum]; simp [w', Finset.sum_ite_mem]
      have hcomb' : w' 0 • (scaledRefTri τ hτ).points 0 + w' 1 • (scaledRefTri τ hτ).points 1 +
          w' 2 • (scaledRefTri τ hτ).points 2 = y := by
        rw [← hcomb,
          Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _ hw_sum 0,
          Finset.weightedVSubOfPoint_apply]
        simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero]
        have hs : ∑ j : Fin 3, w' j • (scaledRefTri τ hτ).points j =
            ∑ j ∈ s, w j • (scaledRefTri τ hτ).points j := by
          simp only [w', ite_smul, zero_smul, Finset.sum_ite_mem, Finset.univ_inter]
        rw [← hs, Fin.sum_univ_three]
      rw [Fin.sum_univ_three] at hw'_sum
      refine ⟨vec2 (w' 1) (w' 2), (mem_refTriangle2D_closedInterior_iff _).mpr
        ⟨by simp [hw'_nn 1], by simp [hw'_nn 2], by simp; linarith [hw'_nn 0]⟩, ?_⟩
      rw [← hcomb']
      simp only [scaledRefTri_points_zero, scaledRefTri_points_one, scaledRefTri_points_two]
      ext m; fin_cases m <;> simp [A, vec2_zero, vec2_one] <;> ring
  have hq_comp : q ∘ A = (τ ^ l) • q := by ext u; simp [q, A, mul_pow]
  have hderiv : ∀ (α : Fin s → Fin 2) (u : Vec2),
      iteratedPartial2D α q (A u) = τ ^ (l - s) * iteratedPartial2D α q u := fun α u ↦ by
    have hL : iteratedPartial2D α (q ∘ A) u = τ ^ l * iteratedPartial2D α q u := by
      rw [hq_comp, iteratedPartial2D_smul_poly (τ ^ l) hq_mem α, Pi.smul_apply, smul_eq_mul]
    have hR : iteratedPartial2D α (q ∘ A) u = τ ^ s * iteratedPartial2D α q (A u) :=
      iteratedPartial2D_comp_homothety α τ hτ hq_mem u
    have hpow_mul : τ ^ s * (τ ^ (l - s) * iteratedPartial2D α q u) =
        τ ^ l * iteratedPartial2D α q u := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hsl]
    exact mul_left_cancel₀ (pow_ne_zero s hτ.ne') (hR.symm.trans (hL.trans hpow_mul.symm))
  have htau_sub : τ ^ (l - s) = τ ^ ((l : ℝ) - (s : ℝ)) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hsl]
  by_cases hpt : p = ⊤
  · subst hpt
    simp only [ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, add_zero, polySobolevSeminorm2D_top]
    have hsup_eq : ∀ α : Fin s → Fin 2,
        FiniteElement.supNormOn (scaledRefTri τ hτ).closedInterior (iteratedPartial2D α q) =
          τ ^ (l - s) * FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
            (iteratedPartial2D α q) :=
      fun α ↦ by
        rw [← himg, FiniteElement.supNormOn_image_comp]
        have hcomp_eq : iteratedPartial2D α q ∘ A = (τ ^ (l - s)) • iteratedPartial2D α q :=
          funext (hderiv α)
        rw [hcomp_eq, FiniteElement.supNormOn_smul, abs_of_pos (pow_pos hτ _)]
    change (Finset.univ.sup' Finset.univ_nonempty fun α : Fin s → Fin 2 ↦
      FiniteElement.supNormOn (scaledRefTri τ hτ).closedInterior (iteratedPartial2D α q)) = _
    simp_rw [hsup_eq]
    rw [← htau_sub]
    let f : (Fin s → Fin 2) → ℝ := fun α ↦
      FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior (iteratedPartial2D α q)
    apply le_antisymm
    · refine Finset.sup'_le Finset.univ_nonempty _ fun α _ ↦ ?_
      exact mul_le_mul_of_nonneg_left (Finset.le_sup' f (Finset.mem_univ α)) (pow_nonneg hτ.le _)
    · obtain ⟨α₀, -, hα₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f
      rw [hα₀]
      exact Finset.le_sup' (fun α ↦ τ ^ (l - s) * f α) (Finset.mem_univ α₀)
  · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
    rw [polySobolevSeminorm2D_of_ne_top _ _ hpt, polySobolevSeminorm2D_of_ne_top _ _ hpt]
    have hdetA : |LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2)| = τ ^ 2 := by
      let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
      have hL : ∀ u : Vec2, A.linear u = τ • u := fun u ↦ by
        have hv := A.map_vadd 0 u
        rw [vadd_eq_add, vadd_eq_add, add_zero] at hv
        have h0 : A 0 = 0 := by simp [A]
        have hA : A u = τ • u := by simp [A]
        rw [h0, add_zero, hA] at hv
        exact hv.symm
      rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
      have h00 : LinearMap.toMatrix b b (A.linear : Vec2 →ₗ[ℝ] Vec2) 0 0 = τ := by
        simp [LinearMap.toMatrix_apply, b, hL]
      have h01 : LinearMap.toMatrix b b (A.linear : Vec2 →ₗ[ℝ] Vec2) 0 1 = 0 := by
        simp [LinearMap.toMatrix_apply, b, hL]
      have h10 : LinearMap.toMatrix b b (A.linear : Vec2 →ₗ[ℝ] Vec2) 1 0 = 0 := by
        simp [LinearMap.toMatrix_apply, b, hL]
      have h11 : LinearMap.toMatrix b b (A.linear : Vec2 →ₗ[ℝ] Vec2) 1 1 = τ := by
        simp [LinearMap.toMatrix_apply, b, hL]
      rw [h00, h01, h10, h11, mul_zero, sub_zero, ← sq, abs_of_pos (pow_pos hτ 2)]
    have hint_eq : ∀ α : Fin s → Fin 2,
        ∫ x in (scaledRefTri τ hτ).closedInterior, |iteratedPartial2D α q x| ^ p.toReal =
          τ ^ (2 + ((l - s : ℕ) : ℝ) * p.toReal) *
            ∫ u in FiniteElement.refTriangle2D.closedInterior,
              |iteratedPartial2D α q u| ^ p.toReal := fun α ↦ by
      let Ac : Vec2 →ᴬ[ℝ] Vec2 := A.toContinuousAffineEquiv.toContinuousAffineMap
      have hf' : ∀ u ∈ FiniteElement.refTriangle2D.closedInterior,
          HasFDerivWithinAt (A : Vec2 → Vec2) Ac.contLinear
            FiniteElement.refTriangle2D.closedInterior u := fun u _ ↦ Ac.hasFDerivWithinAt
      have hdet : Ac.contLinear.det = LinearMap.det (A.linear : Vec2 →ₗ[ℝ] Vec2) := rfl
      have hchg := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
        FiniteElement.refTriangle2D.isClosed_closedInterior.measurableSet hf' A.injective.injOn
        (fun x ↦ |iteratedPartial2D α q x| ^ p.toReal)
      rw [himg] at hchg
      simp_rw [hdet, hdetA, smul_eq_mul, hderiv α] at hchg
      have hpull : (fun u ↦ τ ^ 2 * |τ ^ (l - s) * iteratedPartial2D α q u| ^ p.toReal) =
          fun u ↦ τ ^ (2 + ((l - s : ℕ) : ℝ) * p.toReal) *
            |iteratedPartial2D α q u| ^ p.toReal := by
        ext u
        rw [abs_mul, abs_of_pos (pow_pos hτ _),
          Real.mul_rpow (pow_nonneg hτ.le _) (abs_nonneg _), ← mul_assoc,
          ← Real.rpow_natCast τ 2, ← Real.rpow_natCast τ (l - s), ← Real.rpow_mul hτ.le,
          ← Real.rpow_add hτ]
        rfl
      rw [hchg, hpull, integral_const_mul]
    have hsum_eq : (∑ α : Fin s → Fin 2,
        ∫ x in (scaledRefTri τ hτ).closedInterior, |iteratedPartial2D α q x| ^ p.toReal) =
        τ ^ (2 + ((l - s : ℕ) : ℝ) * p.toReal) *
          ∑ α : Fin s → Fin 2,
            ∫ u in FiniteElement.refTriangle2D.closedInterior,
              |iteratedPartial2D α q u| ^ p.toReal := by
      simp_rw [hint_eq, ← Finset.mul_sum]
    change (∑ α : Fin s → Fin 2,
        ∫ x in (scaledRefTri τ hτ).closedInterior, |iteratedPartial2D α q x| ^ p.toReal) ^
        (p.toReal)⁻¹ =
      τ ^ ((l : ℝ) - (s : ℝ) + 2 * (p⁻¹).toReal) *
        (∑ α : Fin s → Fin 2,
          ∫ u in FiniteElement.refTriangle2D.closedInterior,
            |iteratedPartial2D α q u| ^ p.toReal) ^ (p.toReal)⁻¹
    rw [hsum_eq]
    have hsum_nn : 0 ≤ ∑ α : Fin s → Fin 2,
        ∫ u in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D α q u| ^ p.toReal :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
    rw [Real.mul_rpow (Real.rpow_nonneg hτ.le _) hsum_nn, ← Real.rpow_mul hτ.le, ENNReal.toReal_inv]
    congr 1; congr 1
    rw [Nat.cast_sub hsl]
    field_simp [hp_pos.ne']; ring

/-- **Sharpness of negative-power scaling `(inscribedDiam2D K) ^ (m - l)`**: for `m < l ≤ k`
and `1 ≤ p ≤ ⊤`, `q(x) = x₀ ^ l` satisfies an exact scaling ratio `c * τ ^ (m - l)` on
`scaledRefTri τ hτ` with `c > 0`, refuting any `h_K`-independent Sobolev bound
`polySobolevSeminorm2D (scaledRefTri τ hτ) l p q ≤`
`C * polySobolevSeminorm2D (scaledRefTri τ hτ) m p q` across all `τ > 0`. -/
theorem not_exists_scaleFree_polySobolevSeminorm2D_of_lt {m l k : ℕ} (hml : m < l) (hlk : l ≤ k)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    ¬ ∃ C : ℝ, ∀ (τ : ℝ) (hτ : 0 < τ),
      polySobolevSeminorm2D (scaledRefTri τ hτ) l p (fun x : Vec2 ↦ (x 0) ^ l) ≤
        C * polySobolevSeminorm2D (scaledRefTri τ hτ) m p (fun x : Vec2 ↦ (x 0) ^ l) := by
  let q : Vec2 → ℝ := fun x ↦ (x 0) ^ l
  have hL_pos : 0 < polySobolevSeminorm2D FiniteElement.refTriangle2D l p q :=
    (not_exists_polySobolevSeminorm2D_inverse_of_lt (Nat.lt_succ_self l) hlk
      FiniteElement.refTriangle2D hp hp).2.1
  have hR_pos : 0 < polySobolevSeminorm2D FiniteElement.refTriangle2D m p q := by
    let α₀ : Fin m → Fin 2 := fun _ ↦ 0
    have hq_mem : q ∈ Module.polyFunSubmodule Vec2 k := coordZero_pow_mem_polyFunSubmodule hlk
    have hderiv : ∀ x : Vec2, iteratedPartial2D α₀ q x =
        (l.descFactorial m : ℝ) * (x 0) ^ (l - m) :=
      iteratedPartial2D_coordZero_pow_zeros m l
    by_cases hpt : p = ⊤
    · subst hpt
      rw [polySobolevSeminorm2D_top]
      have hmem1 : vec2 1 0 ∈ FiniteElement.refTriangle2D.closedInterior :=
        (mem_refTriangle2D_closedInterior_iff (vec2 1 0)).mpr (by simp)
      have hbdd : BddAbove ((fun x ↦ |iteratedPartial2D α₀ q x|) ''
          FiniteElement.refTriangle2D.closedInterior) :=
        (FiniteElement.refTriangle2D.isCompact_closedInterior.image
          (continuous_abs.comp (continuous_iteratedPartial2D_of_mem_polyFunSubmodule hq_mem _))
          ).bddAbove
      have hval1 : (l.descFactorial m : ℝ) ≤
          FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
            (iteratedPartial2D α₀ q) := by
        have h1 := FiniteElement.abs_apply_le_supNormOn hbdd hmem1
        rw [hderiv, vec2_zero, one_pow, mul_one,
          abs_of_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hml.le))] at h1
        exact h1
      have hfac_pos : (0 : ℝ) < l.descFactorial m :=
        Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hml.le)
      exact lt_of_lt_of_le hfac_pos
        (hval1.trans (Finset.le_sup' (fun α : Fin m → Fin 2 ↦
          FiniteElement.supNormOn FiniteElement.refTriangle2D.closedInterior
            (iteratedPartial2D α q))
          (Finset.mem_univ α₀)))
    · have hp_pos : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hpt
      rw [polySobolevSeminorm2D_of_ne_top _ _ hpt]
      have hopen : IsOpen
          (interior FiniteElement.refTriangle2D.closedInterior ∩ {x : Vec2 | 0 < x 0}) :=
        isOpen_interior.inter (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0))
      have hne_pt : vec2 (1 / 3) (1 / 3) ∈
          interior FiniteElement.refTriangle2D.closedInterior ∩ {x : Vec2 | 0 < x 0} := by
        refine ⟨?_, by simp⟩
        refine mem_interior.mpr ⟨{x : Vec2 | 0 < x 0 ∧ 0 < x 1 ∧ x 0 + x 1 < 1}, ?_, ?_, ?_⟩
        · intro y hy
          exact (mem_refTriangle2D_closedInterior_iff y).mpr ⟨hy.1.le, hy.2.1.le, hy.2.2.le⟩
        · exact (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)).inter
            ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 1)).inter
              (isOpen_lt ((PiLp.continuous_apply 2 _ 0).add (PiLp.continuous_apply 2 _ 1))
                continuous_const))
        · exact ⟨by simp, by simp, by simp; norm_num⟩
      have hsub : interior FiniteElement.refTriangle2D.closedInterior ∩ {x : Vec2 | 0 < x 0} ⊆
          FiniteElement.refTriangle2D.closedInterior := Set.inter_subset_left.trans interior_subset
      have hmeas_pos :
          0 < volume (interior FiniteElement.refTriangle2D.closedInterior ∩ {x : Vec2 | 0 < x 0}) :=
        hopen.measure_pos volume ⟨_, hne_pt⟩
      have hint_pos : 0 < ∫ x in FiniteElement.refTriangle2D.closedInterior,
          |iteratedPartial2D α₀ q x| ^ p.toReal := by
        have hint_sub : 0 < ∫ x in
            interior FiniteElement.refTriangle2D.closedInterior ∩ {x : Vec2 | 0 < x 0},
            |iteratedPartial2D α₀ q x| ^ p.toReal := by
          rw [setIntegral_pos_iff_support_of_nonneg_ae]
          · have hsupp : interior FiniteElement.refTriangle2D.closedInterior ∩
                  {x : Vec2 | 0 < x 0} ⊆
                Function.support (fun x ↦ |iteratedPartial2D α₀ q x| ^ p.toReal) ∩
                  (interior FiniteElement.refTriangle2D.closedInterior ∩ {x : Vec2 | 0 < x 0}) :=
              fun x hx ↦
              ⟨by
                rw [Function.mem_support, hderiv]
                have hfac_pos : (0 : ℝ) < l.descFactorial m :=
                  Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hml.le)
                have hx0 : 0 < x 0 := hx.2
                have hval_pos : 0 < |(l.descFactorial m : ℝ) * (x 0) ^ (l - m)| ^ p.toReal :=
                  Real.rpow_pos_of_pos
                    (abs_pos.mpr (mul_ne_zero hfac_pos.ne' (pow_ne_zero _ hx0.ne'))) _
                exact hval_pos.ne', hx⟩
            exact lt_of_lt_of_le hmeas_pos (measure_mono hsupp)
          · exact Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
          · exact (integrableOn_abs_iteratedPartial2D_rpow hq_mem α₀ hp_pos.le).mono_set hsub
        exact lt_of_lt_of_le hint_sub (setIntegral_mono_set
          (integrableOn_abs_iteratedPartial2D_rpow hq_mem α₀ hp_pos.le)
          (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hsub.eventuallySubset)
      have hsum_pos : 0 < ∑ α : Fin m → Fin 2,
          ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D α q x| ^ p.toReal :=
        lt_of_lt_of_le hint_pos (Finset.single_le_sum
          (f := fun α : Fin m → Fin 2 ↦
            ∫ x in FiniteElement.refTriangle2D.closedInterior, |iteratedPartial2D α q x| ^ p.toReal)
          (fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          (Finset.mem_univ α₀))
      exact Real.rpow_pos_of_pos hsum_pos _
  rintro ⟨C, hC⟩
  let c : ℝ := polySobolevSeminorm2D FiniteElement.refTriangle2D l p q /
    polySobolevSeminorm2D FiniteElement.refTriangle2D m p q
  have hc_pos : 0 < c := div_pos hL_pos hR_pos
  let τ : ℝ := min (1 / 2) ((c / (max C 0 + 1)) ^ (((l : ℝ) - (m : ℝ))⁻¹))
  have hml_sub_pos : (0 : ℝ) < (l : ℝ) - (m : ℝ) := by
    have : (m : ℝ) < (l : ℝ) := Nat.cast_lt.mpr hml
    linarith
  have hτ_pos : 0 < τ := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
  have hle := hC τ hτ_pos
  rw [polySobolevSeminorm2D_scaledRefTri_coordZero_pow le_rfl hlk τ hτ_pos hp,
    polySobolevSeminorm2D_scaledRefTri_coordZero_pow hml.le hlk τ hτ_pos hp] at hle
  have hL_split : τ ^ ((l : ℝ) - (l : ℝ) + 2 * (p⁻¹).toReal) =
      τ ^ ((m : ℝ) - (l : ℝ)) * τ ^ ((l : ℝ) - (m : ℝ) + 2 * (p⁻¹).toReal) := by
    rw [← Real.rpow_add hτ_pos]; congr 1; ring
  rw [hL_split] at hle
  have hdiv_le : τ ^ ((m : ℝ) - (l : ℝ)) * c ≤ C := by
    have h1 : τ ^ ((m : ℝ) - (l : ℝ)) * polySobolevSeminorm2D FiniteElement.refTriangle2D l p q ≤
        C * polySobolevSeminorm2D FiniteElement.refTriangle2D m p q := by
      have hmul : (τ ^ ((m : ℝ) - (l : ℝ)) *
            polySobolevSeminorm2D FiniteElement.refTriangle2D l p q) *
          τ ^ ((l : ℝ) - (m : ℝ) + 2 * (p⁻¹).toReal) ≤
          (C * polySobolevSeminorm2D FiniteElement.refTriangle2D m p q) *
          τ ^ ((l : ℝ) - (m : ℝ) + 2 * (p⁻¹).toReal) := by
        linarith [hle]
      exact le_of_mul_le_mul_right hmul (Real.rpow_pos_of_pos hτ_pos _)
    rw [← div_le_iff₀ hR_pos] at h1
    simpa [c, mul_div_assoc] using h1
  have hpow_le : τ ^ ((l : ℝ) - (m : ℝ)) ≤ (c / (max C 0 + 1)) := by
    have h1 : τ ≤ (c / (max C 0 + 1)) ^ (((l : ℝ) - (m : ℝ))⁻¹) := min_le_right _ _
    have h2 := Real.rpow_le_rpow hτ_pos.le h1 hml_sub_pos.le
    rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hml_sub_pos.ne', Real.rpow_one] at h2
    exact h2
  have hinv_ge : max C 0 + 1 ≤ τ ^ ((m : ℝ) - (l : ℝ)) * c := by
    rw [show (m : ℝ) - (l : ℝ) = -((l : ℝ) - (m : ℝ)) by ring, Real.rpow_neg hτ_pos.le]
    have hpow_pos : 0 < τ ^ ((l : ℝ) - (m : ℝ)) := Real.rpow_pos_of_pos hτ_pos _
    rw [inv_mul_eq_div, le_div_iff₀ hpow_pos]
    have hmul := mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ max C 0 + 1 by positivity)
    have hcancel : (max C 0 + 1) * (c / (max C 0 + 1)) = c := by
      field_simp [show max C 0 + 1 ≠ 0 by positivity]
    linarith
  linarith [le_max_left C 0, le_max_right C 0]

end SharpnessAndNecessity

end NumericalAnalysis.DiscontinuousGalerkin
