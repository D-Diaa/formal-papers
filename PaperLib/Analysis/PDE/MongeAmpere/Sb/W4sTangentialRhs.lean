/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sTangentialPde
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.Topology.Instances.Matrix

/-!
# Building Blocks for `L^s` Bounds of the Twice-Differentiated Chart PDE RHS

Defines `tangentialTwiceFullRhs` and proves matrix-inverse, chart-composition, pointwise and
difference estimates, continuity of `tangentialTwiceRhsLow`, and `L^s(halfBallOpen m r)` bounds
for bounded functions and the `D²g` composition term used for
`tangential_mongeAmpere_twice_pde_identity` (`W4sTangentialPde`).
-/

open PaperLib.PDE (mongeAmpereDet mongeAmpereHessian mongeAmpereHessian_apply
  mongeAmpereHessian_isSymm)
@[expose] public section

noncomputable section

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section MatrixAndChartBounds

/-- Uniform invertibility and entry/diagonal bounds for
`(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹` on `halfBall 0 0 c.R`. -/
theorem chartHessian_inv_bounds {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) :
    let M := chartHessian (mongeAmpereHessian u) c.Φ y
    (∀ i j : Fin (m + 1), |M⁻¹ i j| ≤ c.L' ^ 2 / lam_H) ∧
      (Lam_H * c.L ^ 2)⁻¹ ≤ M⁻¹ 0 0 ∧
      (M * M⁻¹ = 1 ∧ M⁻¹ * M = 1) := by
  intro M
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hM_ell : UniformlyEllipticOn (halfBall 0 0 c.R)
      (chartHessian (mongeAmpereHessian u) c.Φ) (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) :=
    chartHessian_uniformlyElliptic (by norm_num) c (fun w hw ↦ (mem_halfBall.1 hw).1)
      hlam hLam (hH_ell.mono_set (mapsTo_iff_image_subset.1 hmaps))
  have hM_symm : ∀ w ∈ halfBall 0 0 c.R,
      (chartHessian (mongeAmpereHessian u) c.Φ w).IsSymm := fun w hw ↦
    chartHessian_isSymm c.Φ
      (mongeAmpereHessian_isSymm (hu.contDiffAt (hΩ_open.mem_nhds (hmaps hw))))
  have hMinv_ell := uniformlyEllipticOn_inv_of_symm hM_ell hM_symm
  have hy_ell := (uniformlyEllipticOn_iff.1 hM_ell).2.2 hy
  have hy_inv_ell := (uniformlyEllipticOn_iff.1 hMinv_ell).2.2 hy
  have hdet_ne : M.det ≠ 0 := by
    have hpos : 0 < lam_H / c.L' ^ 2 := div_pos hlam (pow_pos (lt_of_lt_of_le zero_lt_one
      c.one_le_L_and_L'.2) 2)
    have hq := hy_ell.1
    by_contra h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let vE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v
    have hvE_ne : vE ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
    have hzero := hq vE
    have hmul : v ⬝ᵥ (M *ᵥ v) = 0 := by simp [hv0]
    rw [Matrix.toQuadraticForm'_apply] at hzero
    change lam_H / c.L' ^ 2 * ‖vE‖ ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) at hzero
    rw [hmul] at hzero
    have hvn : 0 < ‖vE‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hvE_ne)
    linarith [mul_pos hpos hvn]
  refine ⟨fun i j ↦ ?_, ?_,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet_ne),
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet_ne)⟩
  · have hup := hy_inv_ell.2 (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
    have hi : ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hj : ‖(EuclideanSpace.single j (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hdot : (WithLp.ofLp (EuclideanSpace.single i (1 : ℝ))) ⬝ᵥ
        (M⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) = M⁻¹ i j := by
      simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
    rw [hdot, hi, hj, mul_one, mul_one, inv_div] at hup
    exact hup
  · have hlo := hy_inv_ell.1 (EuclideanSpace.single 0 (1 : ℝ))
    have h0 : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
      simp [PiLp.norm_single]
    have hdot : (WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) ⬝ᵥ
        (M⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) = M⁻¹ 0 0 := by
      simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
    rw [Matrix.toQuadraticForm'_apply] at hlo
    change (Lam_H * c.L ^ 2)⁻¹ * ‖(EuclideanSpace.single 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin (m + 1)))‖ ^ 2 ≤
      (WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) ⬝ᵥ
        (M⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single 0 (1 : ℝ))) at hlo
    rwa [hdot, h0, one_pow, mul_one] at hlo

/-- Entrywise difference bound for `(chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ -
(chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹`. -/
theorem chartHessian_inv_sub_entry_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ Ω) (hu₂ : ContDiffOn ℝ 2 u₂ Ω)
    {lam_H Lam_H δ2 : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H) (hδ2 : 0 ≤ δ2)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hdiff2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R)
    (i j : Fin (m + 1)) :
    |(chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j -
      (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) ^ 2 * c.L ^ 2 * δ2 := by
  let M₁ := chartHessian (mongeAmpereHessian u₁) c.Φ y
  let M₂ := chartHessian (mongeAmpereHessian u₂) c.Φ y
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  obtain ⟨hM1_inv, -, hM1_mul, -⟩ := chartHessian_inv_bounds hΩ_open c hu₁ hlam hLam hH₁ hy
  obtain ⟨hM2_inv, -, -, hM2_mul⟩ := chartHessian_inv_bounds hΩ_open c hu₂ hlam hLam hH₂ hy
  have hB_nn : 0 ≤ c.L' ^ 2 / lam_H := by positivity
  have hL_nn : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hid : M₂⁻¹ - M₁⁻¹ = M₂⁻¹ * (M₁ - M₂) * M₁⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hM1_mul, Matrix.mul_one,
      hM2_mul, Matrix.one_mul]
  have hMdiff : ∀ k l : Fin (m + 1), |M₁ k l - M₂ k l| ≤ c.L ^ 2 * δ2 := fun k l ↦ by
    dsimp only [M₁, M₂]
    have hmat : ∀ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        mongeAmpereHessian u = fun x ↦ Matrix.of fun a b ↦
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
      fun u ↦ by ext x a b; simp [mongeAmpereHessian_apply]
    rw [hmat u₁, hmat u₂, chartHessian_bilinear_eq, chartHessian_bilinear_eq]
    have hDΦ_k : ‖fderiv ℝ c.Φ y (EuclideanSpace.single k 1)‖ ≤ c.L := by
      calc ‖fderiv ℝ c.Φ y (EuclideanSpace.single k 1)‖
          ≤ ‖fderiv ℝ c.Φ y‖ * ‖(EuclideanSpace.single k (1 : ℝ) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ := (fderiv ℝ c.Φ y).le_opNorm _
        _ ≤ c.L := by simp [PiLp.norm_single, c.norm_fderiv_Φ_le y hy_ball]
    have hDΦ_l : ‖fderiv ℝ c.Φ y (EuclideanSpace.single l 1)‖ ≤ c.L := by
      calc ‖fderiv ℝ c.Φ y (EuclideanSpace.single l 1)‖
          ≤ ‖fderiv ℝ c.Φ y‖ * ‖(EuclideanSpace.single l (1 : ℝ) :
              EuclideanSpace ℝ (Fin (m + 1)))‖ := (fderiv ℝ c.Φ y).le_opNorm _
        _ ≤ c.L := by simp [PiLp.norm_single, c.norm_fderiv_Φ_le y hy_ball]
    have hsub : fderiv ℝ (fderiv ℝ u₁) (c.Φ y)
          (fderiv ℝ c.Φ y (EuclideanSpace.single k 1))
          (fderiv ℝ c.Φ y (EuclideanSpace.single l 1)) -
        fderiv ℝ (fderiv ℝ u₂) (c.Φ y)
          (fderiv ℝ c.Φ y (EuclideanSpace.single k 1))
          (fderiv ℝ c.Φ y (EuclideanSpace.single l 1)) =
        (iteratedFDeriv ℝ 2 u₁ (c.Φ y) - iteratedFDeriv ℝ 2 u₂ (c.Φ y))
          ![fderiv ℝ c.Φ y (EuclideanSpace.single k 1),
            fderiv ℝ c.Φ y (EuclideanSpace.single l 1)] := by
      simp [iteratedFDeriv_two_apply]
    rw [hsub]
    calc |(iteratedFDeriv ℝ 2 u₁ (c.Φ y) - iteratedFDeriv ℝ 2 u₂ (c.Φ y))
            ![fderiv ℝ c.Φ y (EuclideanSpace.single k 1),
              fderiv ℝ c.Φ y (EuclideanSpace.single l 1)]|
        ≤ ‖iteratedFDeriv ℝ 2 u₁ (c.Φ y) - iteratedFDeriv ℝ 2 u₂ (c.Φ y)‖ *
            ∏ t : Fin 2, ‖![fderiv ℝ c.Φ y (EuclideanSpace.single k 1),
              fderiv ℝ c.Φ y (EuclideanSpace.single l 1)] t‖ :=
          (iteratedFDeriv ℝ 2 u₁ (c.Φ y) - iteratedFDeriv ℝ 2 u₂ (c.Φ y)).le_opNorm _
      _ ≤ δ2 * (c.L * c.L) := by
          refine mul_le_mul (hdiff2 _ hyΩ) ?_ (by positivity) hδ2
          simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_fin_one]
          exact mul_le_mul hDΦ_k hDΦ_l (norm_nonneg _) hL_nn
      _ = c.L ^ 2 * δ2 := by ring
  change |(M₂⁻¹ - M₁⁻¹) i j| ≤ _
  rw [hid]
  simp only [Matrix.mul_apply, Matrix.sub_apply]
  calc |∑ x : Fin (m + 1), (∑ k : Fin (m + 1), M₂⁻¹ i k * (M₁ k x - M₂ k x)) * M₁⁻¹ x j|
      ≤ ∑ x : Fin (m + 1),
          |(∑ k : Fin (m + 1), M₂⁻¹ i k * (M₁ k x - M₂ k x)) * M₁⁻¹ x j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Fin (m + 1),
          (((m + 1 : ℕ) : ℝ) * ((c.L' ^ 2 / lam_H) * (c.L ^ 2 * δ2))) * (c.L' ^ 2 / lam_H) := by
        refine Finset.sum_le_sum fun x _ ↦ ?_
        rw [abs_mul]
        refine mul_le_mul ?_ (hM1_inv x j) (abs_nonneg _) (by positivity)
        calc |∑ k : Fin (m + 1), M₂⁻¹ i k * (M₁ k x - M₂ k x)|
            ≤ ∑ k : Fin (m + 1), |M₂⁻¹ i k * (M₁ k x - M₂ k x)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _k : Fin (m + 1), (c.L' ^ 2 / lam_H) * (c.L ^ 2 * δ2) := by
              refine Finset.sum_le_sum fun k _ ↦ ?_
              rw [abs_mul]
              exact mul_le_mul (hM2_inv i k) (hMdiff k x) (abs_nonneg _) hB_nn
          _ = ((m + 1 : ℕ) : ℝ) * ((c.L' ^ 2 / lam_H) * (c.L ^ 2 * δ2)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) ^ 2 * c.L ^ 2 * δ2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Entrywise bound for `(jacMat c.Φ y)⁻¹` on `ball 0 c.R`. -/
theorem jacMat_inv_entry_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R)
    (i j : Fin (m + 1)) :
    |(jacMat c.Φ y)⁻¹ i j| ≤ c.c₀⁻¹ * ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1)) := by
  have h1L : 1 ≤ c.L := c.one_le_L_and_L'.1
  have hJ_bnd : ∀ r s : Fin (m + 1), |jacMat c.Φ y r s| ≤ c.L := fun r s ↦ by
    rw [jacMat_apply]
    have h1 := PiLp.norm_apply_le (fderiv ℝ c.Φ y (EuclideanSpace.single s (1 : ℝ))) r
    rw [Real.norm_eq_abs] at h1
    calc |fderiv ℝ c.Φ y (EuclideanSpace.single s 1) r|
        ≤ ‖fderiv ℝ c.Φ y (EuclideanSpace.single s (1 : ℝ))‖ := h1
      _ ≤ ‖fderiv ℝ c.Φ y‖ * ‖(EuclideanSpace.single s (1 : ℝ) :
            EuclideanSpace ℝ (Fin (m + 1)))‖ := (fderiv ℝ c.Φ y).le_opNorm _
      _ ≤ c.L := by simp [PiLp.norm_single, c.norm_fderiv_Φ_le y hy]
  have hadj := abs_adjugate_le_of_entry_le h1L hJ_bnd i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv,
    det_jacMat]
  have hdet_inv : |(fderiv ℝ c.Φ y).det|⁻¹ ≤ c.c₀⁻¹ :=
    inv_anti₀ c.c₀_pos (c.abs_det_fderiv_Φ_ge y hy)
  exact mul_le_mul hdet_inv hadj (abs_nonneg _) (inv_nonneg.2 c.c₀_pos.le)

/-- General Faà di Bruno composition bound on `halfBall 0 0 r` (`r < c.R`) for `k ≤ 4`. -/
theorem norm_iteratedFDeriv_comp_chart_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {r C2Φ C3Φ C4Φ : ℝ} (hr_lt : r < c.R)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {k : ℕ} (hk : k ≤ 4)
    (hh : ContDiffOn ℝ k h Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) :
    let BΦ := max c.L (max C2Φ (max C3Φ C4Φ))
    ‖iteratedFDeriv ℝ k (h ∘ c.Φ) y‖ ≤
      BΦ ^ k * ∑ p : OrderedFinpartition k, ‖iteratedFDeriv ℝ p.length h (c.Φ y)‖ := by
  intro BΦ
  have hy_R : y ∈ halfBall 0 0 c.R :=
    mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1, (mem_halfBall.1 hy).2⟩
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy_R).1
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hh_at : ContDiffAt ℝ k h (c.Φ y) := hh.contDiffAt (hΩ_open.mem_nhds hyΩ)
  have hΦ_at : ContDiffAt ℝ k c.Φ y :=
    ((c.contDiffOn_Φ.of_le (by exact_mod_cast (by omega : k ≤ 5))).contDiffAt
      (isOpen_ball.mem_nhds hy_ball))
  have h1B : 1 ≤ BΦ := c.one_le_L_and_L'.1.trans (le_max_left _ _)
  have hB : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ BΦ := fun j hj1 hjk ↦ by
    have hj4 : j ≤ 4 := hjk.trans hk
    interval_cases j
    · rw [norm_iteratedFDeriv_one]
      exact (c.norm_fderiv_Φ_le y hy_ball).trans (le_max_left _ _)
    · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := c.Φ),
        ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
      exact (hΦ2 y hy_cb).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2) (f := c.Φ),
        ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
        ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
      exact (hΦ3 y hy_cb).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · rw [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 3) (f := c.Φ),
        ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2),
        ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
        ← norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0), norm_iteratedFDeriv_zero]
      exact (hΦ4 y hy_cb).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hsum := hh_at.norm_iteratedFDeriv_comp_le_sum hΦ_at hB
  rwa [max_eq_right h1B] at hsum

/-- Evaluation of `D²(∂_p (h ∘ c.Φ))` bounded by `‖iteratedFDeriv ℝ 3 (h ∘ c.Φ)‖`. -/
theorem abs_snd_partial_one_comp_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : ContDiffOn ℝ 3 h Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p i j : Fin (m + 1)) :
    |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (h ∘ c.Φ) z (EuclideanSpace.single p 1))) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      ‖iteratedFDeriv ℝ 3 (h ∘ c.Φ) y‖ := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_open : IsOpen S := isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hΦ3 : ContDiffOn ℝ 3 c.Φ S :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have hcomp : ContDiffOn ℝ 3 (h ∘ c.Φ) S := hh.comp hΦ3 hmaps
  have hid := hasDerivAt_snd_partial_eq_gen hS_open hcomp hy p i j
  have h2_eq : ∀ z, fderiv ℝ (fderiv ℝ (h ∘ c.Φ)) z
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
      iteratedFDeriv ℝ 2 (h ∘ c.Φ) z ![EuclideanSpace.single i 1, EuclideanSpace.single j 1] :=
    fun z ↦ by simp [iteratedFDeriv_two_apply]
  have hid' : HasDerivAt
      (fun t : ℝ ↦ fderiv ℝ (fderiv ℝ (h ∘ c.Φ)) (y + t • EuclideanSpace.single p 1)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (iteratedFDeriv ℝ 3 (h ∘ c.Φ) y
        ![EuclideanSpace.single p 1, EuclideanSpace.single i 1, EuclideanSpace.single j 1])
      0 := by
    simp_rw [h2_eq]
    have h2_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 (h ∘ c.Φ)) y := by
      have h3c : ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) (h ∘ c.Φ) y := by
        simpa using hcomp.contDiffAt (hS_open.mem_nhds hy)
      exact h3c.iteratedFDeriv_right (m := 1) le_rfl
    have hfd := (h2_cd.differentiableAt one_ne_zero).hasFDerivAt
    let ev2 : ContinuousMultilinearMap ℝ
        (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ →L[ℝ] ℝ :=
      ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ
        ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hγ0 : y + (0 : ℝ) • EuclideanSpace.single p (1 : ℝ) = y := by simp
    have hfd0 : HasFDerivAt (ev2 ∘ iteratedFDeriv ℝ 2 (h ∘ c.Φ))
        (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (h ∘ c.Φ)) y))
        (y + (0 : ℝ) • EuclideanSpace.single p 1) := by
      rw [hγ0]; exact ev2.hasFDerivAt.comp y hfd
    have hγ : HasDerivAt (fun t : ℝ ↦ y + t • EuclideanSpace.single p (1 : ℝ))
        (EuclideanSpace.single p 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ))).const_add y
    refine ((hfd0.comp_hasDerivAt 0 hγ).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [iteratedFDeriv_succ_apply_left]
    have htail : Fin.tail ![EuclideanSpace.single p (1 : ℝ),
        EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
        ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] := rfl
    change (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (h ∘ c.Φ)) y))
      (EuclideanSpace.single p 1) = _
    simp [ev2, htail]
  rw [hid.unique hid']
  calc |iteratedFDeriv ℝ 3 (h ∘ c.Φ) y
          ![EuclideanSpace.single p 1, EuclideanSpace.single i 1, EuclideanSpace.single j 1]|
      ≤ ‖iteratedFDeriv ℝ 3 (h ∘ c.Φ) y‖ * ∏ k : Fin 3,
          ‖![EuclideanSpace.single p (1 : ℝ),
            EuclideanSpace.single i 1, EuclideanSpace.single j 1] k‖ :=
        (iteratedFDeriv ℝ 3 (h ∘ c.Φ) y).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 3 (h ∘ c.Φ) y‖ := by simp [Fin.prod_univ_three, PiLp.norm_single]

/-- Evaluation of `D²(∂_q ∂_p (h ∘ c.Φ))` bounded by `‖iteratedFDeriv ℝ 4 (h ∘ c.Φ)‖`. -/
theorem abs_snd_partial_two_comp_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : ContDiffOn ℝ 4 h Ω)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q i j : Fin (m + 1)) :
    |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (h ∘ c.Φ) w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      ‖iteratedFDeriv ℝ 4 (h ∘ c.Φ) y‖ := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_open : IsOpen S := isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hΦ4 : ContDiffOn ℝ 4 c.Φ S :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have hcomp : ContDiffOn ℝ 4 (h ∘ c.Φ) S := hh.comp hΦ4 hmaps
  rw [← iteratedFDeriv_four_eval_eq_snd_partial hS_open hcomp hy p q j i]
  calc |iteratedFDeriv ℝ 4 (h ∘ c.Φ) y
          ![EuclideanSpace.single i 1, EuclideanSpace.single j 1,
            EuclideanSpace.single q 1, EuclideanSpace.single p 1]|
      ≤ ‖iteratedFDeriv ℝ 4 (h ∘ c.Φ) y‖ * ∏ k : Fin 4,
          ‖![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1,
            EuclideanSpace.single q 1, EuclideanSpace.single p 1] k‖ :=
        (iteratedFDeriv ℝ 4 (h ∘ c.Φ) y).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 4 (h ∘ c.Φ) y‖ := by simp [Fin.prod_univ_four, PiLp.norm_single]

end MatrixAndChartBounds

section TwiceRhsBounds

/-- Full right-hand side of the twice-differentiated tangential Monge–Ampère PDE in flat chart
coordinates. -/
def tangentialTwiceFullRhs {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) : ℝ :=
  (g (Φ y))⁻¹ * fderiv ℝ (fderiv ℝ g) (Φ y)
      (fderiv ℝ Φ y (EuclideanSpace.single q 1)) (fderiv ℝ Φ y (EuclideanSpace.single p 1)) +
    tangentialTwiceRhsLow Φ u φ g y p q

theorem tangentialTwiceFullRhs_def {m : ℕ}
    (Φ : EuclideanSpace ℝ (Fin (m + 1)) → EuclideanSpace ℝ (Fin (m + 1)))
    (u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ)
    (y : EuclideanSpace ℝ (Fin (m + 1))) (p q : Fin (m + 1)) :
    tangentialTwiceFullRhs Φ u φ g y p q =
      (g (Φ y))⁻¹ * fderiv ℝ (fderiv ℝ g) (Φ y)
          (fderiv ℝ Φ y (EuclideanSpace.single q 1)) (fderiv ℝ Φ y (EuclideanSpace.single p 1)) +
        tangentialTwiceRhsLow Φ u φ g y p q :=
  rfl

/-- Twice-differentiated tangential Monge–Ampère PDE identity written with
`tangentialTwiceFullRhs`. -/
theorem tangential_mongeAmpere_twice_full_identity {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (hφ : ContDiffOn ℝ 4 φ Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (hdet : ∀ x ∈ Ω, mongeAmpereDet u x = g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) (p q : Fin (m + 1)) :
    let ep : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single p 1
    let eq_ : EuclideanSpace ℝ (Fin (m + 1)) := EuclideanSpace.single q 1
    let M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
      chartHessian (mongeAmpereHessian u) c.Φ y
    let zpq : EuclideanSpace ℝ (Fin (m + 1)) → ℝ :=
      fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (fun a ↦ u (c.Φ a) - φ (c.Φ a)) w ep) z eq_
    ∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      M⁻¹ i j * fderiv ℝ (fderiv ℝ zpq) y (EuclideanSpace.single i 1)
        (EuclideanSpace.single j 1) =
    tangentialTwiceFullRhs c.Φ u φ g y p q :=
  tangential_mongeAmpere_twice_pde_identity hΩ_open c hu hφ hg hg_pos hdet hy p q

/-- `L^s` norm bound on `halfBallOpen m r` from a uniform pointwise bound on `halfBall 0 0 r`. -/
theorem eLpNorm_le_of_halfBall {m : ℕ}
    {s : ℝ≥0∞} (hs : 1 ≤ s) (_hs_top : s ≠ ⊤)
    {r C : ℝ} (_hC : 0 ≤ C) {f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf_meas : AEStronglyMeasurable f
      (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))))
    (hf_bnd : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r, |f y| ≤ C) :
    eLpNorm f s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal C * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ ∧
    eLpNorm f s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≠ ⊤ := by
  have hs0 : s ≠ 0 := (zero_lt_one.trans_le hs).ne'
  have hmeas : MeasurableSet (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) :=
    (halfBallOpen m r).isOpen.measurableSet
  have hae : ∀ᵐ y ∂volume.restrict (halfBallOpen m r : Set _), ‖f y‖ ≤ C :=
    (ae_restrict_mem hmeas).mono fun y hy ↦ by
      have hy' : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r :=
        mem_halfBall.2 (mem_halfBallOpen.1 hy)
      simpa [Real.norm_eq_abs] using hf_bnd y hy'
  have h1 : eLpNorm f s (volume.restrict (halfBallOpen m r : Set _)) ≤
      (volume (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ^ s.toReal⁻¹ *
        ENNReal.ofReal C := by
    refine (eLpNorm_le_of_ae_bound hf_meas hae).trans_eq ?_
    rw [Measure.restrict_apply_univ]
  have hsub :
      (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 r := fun y hy ↦
    (mem_halfBallOpen.1 hy).1
  have hvol_le : volume (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) ≤
      volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r) := measure_mono hsub
  have h2 : eLpNorm f s (volume.restrict (halfBallOpen m r : Set _)) ≤
      ENNReal.ofReal C * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ := by
    refine h1.trans ?_
    rw [mul_comm]
    exact mul_le_mul_right (ENNReal.rpow_le_rpow hvol_le (by positivity)) _
  have hne : ENNReal.ofReal C *
      (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne)
  exact ⟨h2, ne_top_of_le_ne_top hne h2⟩

/-- `L^s(halfBallOpen m r)` bound for `y ↦ a y * D²g(c.Φ y)(DΦ y e_q)(DΦ y e_p)`. -/
theorem eLpNorm_d2g_comp_halfBall_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {s : ℝ≥0∞} (_hs : 1 ≤ s) (_hs_top : s ≠ ⊤)
    {r A Kg : ℝ} (hr_lt : r < c.R) (hA : 0 ≤ A) (_hKg : 0 ≤ Kg)
    {a : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg : ContDiffOn ℝ 2 g Ω)
    (ha_cont : ContinuousOn a (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))))
    (ha_bnd : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r, |a y| ≤ A)
    (hg_2s : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg)
    (p q : Fin (m + 1)) :
    let f : EuclideanSpace ℝ (Fin (m + 1)) → ℝ := fun y ↦
      a y * fderiv ℝ (fderiv ℝ g) (c.Φ y)
        (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
        (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
    eLpNorm f s (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
      ENNReal.ofReal (A * c.L ^ 2) *
        ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal * ENNReal.ofReal Kg) ∧
    eLpNorm f s
        (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≠ ⊤ := by
  intro f
  let H := (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))
  have hH_open : IsOpen H := (halfBallOpen m r).isOpen
  have hH_meas : MeasurableSet H := hH_open.measurableSet
  have hH_ball : H ⊆ ball 0 c.R := fun y hy ↦ ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1
  have hmaps : MapsTo c.Φ H Ω := fun y hy ↦
    (c.mem_Ω_iff y (hH_ball hy)).2 (mem_halfBallOpen.1 hy).2
  have hΦ_diff : DifferentiableOn ℝ c.Φ (ball 0 c.R) :=
    c.contDiffOn_Φ.differentiableOn (by norm_num)
  have hDΦ_cont : ContinuousOn (fderiv ℝ c.Φ) H :=
    (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hH_ball
  have hg2_cont : ContinuousOn (iteratedFDeriv ℝ 2 g) Ω :=
    ContinuousOn.continuousOn_iteratedFDeriv hg hΩ_open (by simp)
  have hf_cont : ContinuousOn f H := by
    refine ha_cont.mul ?_
    have hD2g_cont : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ g) (c.Φ y)) H := by
      have h2 := (hg.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)).continuousOn_fderiv_of_isOpen
        hΩ_open le_rfl
      exact h2.comp (c.contDiffOn_Φ.continuousOn.mono hH_ball) hmaps
    have hDΦ_q : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) H :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single q (1 : ℝ))).continuous.comp_continuousOn
        hDΦ_cont
    have hDΦ_p : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single p 1)) H :=
      (ContinuousLinearMap.apply ℝ _ (EuclideanSpace.single p (1 : ℝ))).continuous.comp_continuousOn
        hDΦ_cont
    exact (hD2g_cont.clm_apply hDΦ_q).clm_apply hDΦ_p
  have hf_meas : AEStronglyMeasurable f (volume.restrict H) :=
    hf_cont.aestronglyMeasurable hH_meas
  have hpt : ∀ᵐ y ∂volume.restrict H, ‖f y‖ ≤ (A * c.L ^ 2) * ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖ :=
    (ae_restrict_mem hH_meas).mono fun y hy ↦ by
      have hy_hb : y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r :=
        mem_halfBall.2 (mem_halfBallOpen.1 hy)
      have hy_R : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := hH_ball hy
      have hL_nn : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
      have hDΦq : ‖fderiv ℝ c.Φ y (EuclideanSpace.single q 1)‖ ≤ c.L := by
        calc ‖fderiv ℝ c.Φ y (EuclideanSpace.single q 1)‖
            ≤ ‖fderiv ℝ c.Φ y‖ * ‖(EuclideanSpace.single q (1 : ℝ) :
                EuclideanSpace ℝ (Fin (m + 1)))‖ := (fderiv ℝ c.Φ y).le_opNorm _
          _ ≤ c.L := by simp [PiLp.norm_single, c.norm_fderiv_Φ_le y hy_R]
      have hDΦp : ‖fderiv ℝ c.Φ y (EuclideanSpace.single p 1)‖ ≤ c.L := by
        calc ‖fderiv ℝ c.Φ y (EuclideanSpace.single p 1)‖
            ≤ ‖fderiv ℝ c.Φ y‖ * ‖(EuclideanSpace.single p (1 : ℝ) :
                EuclideanSpace ℝ (Fin (m + 1)))‖ := (fderiv ℝ c.Φ y).le_opNorm _
          _ ≤ c.L := by simp [PiLp.norm_single, c.norm_fderiv_Φ_le y hy_R]
      have hid : fderiv ℝ (fderiv ℝ g) (c.Φ y)
            (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
            (fderiv ℝ c.Φ y (EuclideanSpace.single p 1)) =
          iteratedFDeriv ℝ 2 g (c.Φ y)
            ![fderiv ℝ c.Φ y (EuclideanSpace.single q 1),
              fderiv ℝ c.Φ y (EuclideanSpace.single p 1)] := by
        simp [iteratedFDeriv_two_apply]
      have hd2 : |fderiv ℝ (fderiv ℝ g) (c.Φ y)
            (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
            (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))| ≤
          c.L ^ 2 * ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖ := by
        rw [hid]
        calc |iteratedFDeriv ℝ 2 g (c.Φ y)
                ![fderiv ℝ c.Φ y (EuclideanSpace.single q 1),
                  fderiv ℝ c.Φ y (EuclideanSpace.single p 1)]|
            ≤ ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖ * ∏ k : Fin 2,
                ‖![fderiv ℝ c.Φ y (EuclideanSpace.single q 1),
                  fderiv ℝ c.Φ y (EuclideanSpace.single p 1)] k‖ :=
              (iteratedFDeriv ℝ 2 g (c.Φ y)).le_opNorm _
          _ ≤ ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖ * (c.L * c.L) := by
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.cons_val_fin_one]
              exact mul_le_mul hDΦq hDΦp (norm_nonneg _) hL_nn
          _ = c.L ^ 2 * ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖ := by ring
      rw [Real.norm_eq_abs, abs_mul]
      calc |a y| * |fderiv ℝ (fderiv ℝ g) (c.Φ y)
              (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
              (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))|
          ≤ A * (c.L ^ 2 * ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖) :=
            mul_le_mul (ha_bnd y hy_hb) hd2 (abs_nonneg _) hA
        _ = (A * c.L ^ 2) * ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖ := by ring
  have h1 : eLpNorm f s (volume.restrict H) ≤
      ENNReal.ofReal (A * c.L ^ 2) *
        eLpNorm (fun y ↦ iteratedFDeriv ℝ 2 g (c.Φ y)) s (volume.restrict H) := by
    have hsm : (fun y ↦ (A * c.L ^ 2) * ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖) =
        (A * c.L ^ 2) • fun y ↦ ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖ := by
      ext y; simp [Pi.smul_apply, smul_eq_mul]
    have hmono := eLpNorm_mono_ae (p := s) hf_meas (hpt.mono fun y hy ↦ hy.trans_eq
      (Real.norm_of_nonneg (by positivity)).symm)
    rw [hsm, eLpNorm_const_smul, Real.eNorm_of_nonneg (by positivity)] at hmono
    have hnorm_eq :
        eLpNorm (fun y ↦ ‖iteratedFDeriv ℝ 2 g (c.Φ y)‖) s (volume.restrict H) =
          eLpNorm (fun y ↦ iteratedFDeriv ℝ 2 g (c.Φ y)) s (volume.restrict H) :=
      eLpNorm_norm _ ((hg2_cont.comp (c.contDiffOn_Φ.continuousOn.mono hH_ball)
        hmaps).aestronglyMeasurable hH_meas)
    exact hmono.trans_eq (congrArg _ hnorm_eq)
  have hcomp : eLpNorm (fun y ↦ iteratedFDeriv ℝ 2 g (c.Φ y)) s (volume.restrict H) ≤
      (ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal * ENNReal.ofReal Kg := by
    have hjac := eLpNorm_comp_restrict_le (μ := volume) (p := s) isOpen_ball hΦ_diff
      (c.leftInvOn.injOn.mono hH_ball) hH_ball hH_meas c.c₀_pos
      (fun y hy ↦ c.abs_det_fderiv_Φ_ge y (hH_ball hy)) (iteratedFDeriv ℝ 2 g)
    have himg : eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict (c.Φ '' H)) ≤
        ENNReal.ofReal Kg :=
      (eLpNorm_mono_measure _
        (Measure.restrict_mono (mapsTo_iff_image_subset.1 hmaps) le_rfl)).trans hg_2s
    exact hjac.trans (mul_le_mul_of_nonneg_left himg zero_le)
  have hfinal : eLpNorm f s (volume.restrict H) ≤ ENNReal.ofReal (A * c.L ^ 2) *
      ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal * ENNReal.ofReal Kg) :=
    h1.trans (mul_le_mul_of_nonneg_left hcomp zero_le)
  have hne_rhs : ENNReal.ofReal (A * c.L ^ 2) *
      ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal * ENNReal.ofReal Kg) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
        (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 c.c₀_pos).ne'))
      ENNReal.ofReal_ne_top)
  exact ⟨hfinal, ne_top_of_le_ne_top hne_rhs hfinal⟩

/-- Continuity of `(chartHessian (mongeAmpereHessian u) c.Φ ·)⁻¹ i j` on `halfBall 0 0 c.R`. -/
theorem continuousOn_chartHessian_inv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (i j : Fin (m + 1)) :
    ContinuousOn (fun y ↦ (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ i j)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_open : IsOpen S := isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hhess_c := continuousOn_mongeAmpereHessian hΩ_open hu
  have hDΦ_c : ContinuousOn (fderiv ℝ c.Φ) S :=
    (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono
      fun w hw ↦ (mem_halfBall.1 hw).1
  have hM_c : ContinuousOn (fun y ↦ chartHessian (mongeAmpereHessian u) c.Φ y) S := by
    refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦ ?_
    have hma : (fun y ↦ chartHessian (mongeAmpereHessian u) c.Φ y a b) =
        fun y ↦ ∑ r : Fin (m + 1), ∑ t : Fin (m + 1),
          fderiv ℝ c.Φ y (EuclideanSpace.single a 1) r *
            mongeAmpereHessian u (c.Φ y) r t *
            fderiv ℝ c.Φ y (EuclideanSpace.single b 1) t := by
      ext y
      simp only [chartHessian_apply]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hma]
    refine continuousOn_sum_sb Finset.univ fun r _ ↦ continuousOn_sum_sb Finset.univ fun t _ ↦ ?_
    have hc1 : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single a 1) r) S :=
      ((EuclideanSpace.proj r : _ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single a (1 : ℝ)))).continuous.comp_continuousOn hDΦ_c
    have hc2 : ContinuousOn (fun y ↦ mongeAmpereHessian u (c.Φ y) r t) S :=
      ((continuous_apply_apply r t).comp_continuousOn
        (hhess_c.comp (c.contDiffOn_Φ.continuousOn.mono fun w hw ↦ (mem_halfBall.1 hw).1) hmaps))
    have hc3 : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single b 1) t) S :=
      ((EuclideanSpace.proj t : _ →L[ℝ] ℝ).comp
        (ContinuousLinearMap.apply ℝ _
          (EuclideanSpace.single b (1 : ℝ)))).continuous.comp_continuousOn hDΦ_c
    exact (hc1.mul hc2).mul hc3
  intro y hy
  have hdet_ne : (chartHessian (mongeAmpereHessian u) c.Φ y).det ≠ 0 := by
    obtain ⟨_, _, hmul, _⟩ := chartHessian_inv_bounds hΩ_open c hu hlam hLam hH_ell hy
    intro h0
    have := congrArg Matrix.det hmul
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at this
    exact one_ne_zero this.symm
  exact ((hM_c.continuousAt (hS_open.mem_nhds hy)).matrix_inv_apply hdet_ne i j).continuousWithinAt

private lemma continuousOn_jacMat_inv {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    (i j : Fin (m + 1)) :
    ContinuousOn (fun y ↦ (jacMat c.Φ y)⁻¹ i j)
      (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R) := by
  have hDΦ_c : ContinuousOn (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)
  have hJ_c : ContinuousOn (jacMat c.Φ) (ball 0 c.R) := by
    refine continuousOn_pi.2 fun a ↦ continuousOn_pi.2 fun b ↦ ?_
    have hja : (fun y ↦ jacMat c.Φ y a b) = fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single b 1) a :=
      funext fun y ↦ jacMat_apply c.Φ y a b
    rw [hja]
    exact ((EuclideanSpace.proj a : _ →L[ℝ] ℝ).comp
      (ContinuousLinearMap.apply ℝ _
        (EuclideanSpace.single b (1 : ℝ)))).continuous.comp_continuousOn hDΦ_c
  intro y hy
  have hdet_ne : (jacMat c.Φ y).det ≠ 0 := by
    rw [det_jacMat]
    exact abs_pos.1 (c.c₀_pos.trans_le (c.abs_det_fderiv_Φ_ge y hy))
  exact
    ((hJ_c.continuousAt (isOpen_ball.mem_nhds hy)).matrix_inv_apply hdet_ne i j).continuousWithinAt

/-- Product difference bound `|a₁ b₁ - a₂ b₂| ≤ da bM + aM db`. -/
theorem abs_mul2_sub_le {a₁ a₂ b₁ b₂ aM bM da db : ℝ} (haM : 0 ≤ aM) (_hbM : 0 ≤ bM)
    (ha₂ : |a₂| ≤ aM) (hb₁ : |b₁| ≤ bM) (hda : |a₁ - a₂| ≤ da) (hdb : |b₁ - b₂| ≤ db) :
    |a₁ * b₁ - a₂ * b₂| ≤ da * bM + aM * db := by
  have h : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_mul hda hb₁ (abs_nonneg _) (le_trans (abs_nonneg _) hda))
    (mul_le_mul ha₂ hdb (abs_nonneg _) haM)

/-- Triple product difference bound. -/
theorem abs_mul3_sub_le {a₁ a₂ b₁ b₂ c₁ c₂ aM bM cM da db dc : ℝ}
    (haM : 0 ≤ aM) (hbM : 0 ≤ bM) (hcM : 0 ≤ cM)
    (ha₂ : |a₂| ≤ aM) (hb₁ : |b₁| ≤ bM) (hb₂ : |b₂| ≤ bM) (hc₁ : |c₁| ≤ cM)
    (hda : |a₁ - a₂| ≤ da) (hdb : |b₁ - b₂| ≤ db) (hdc : |c₁ - c₂| ≤ dc) :
    |a₁ * b₁ * c₁ - a₂ * b₂ * c₂| ≤ da * bM * cM + aM * db * cM + aM * bM * dc := by
  have hsub := abs_mul2_sub_le (a₁ := a₁ * b₁) (a₂ := a₂ * b₂) (b₁ := c₁) (b₂ := c₂)
    (mul_nonneg haM hbM) hcM (by rw [abs_mul]; exact mul_le_mul ha₂ hb₂ (abs_nonneg _) haM) hc₁
    (abs_mul2_sub_le haM hbM ha₂ hb₁ hda hdb) hdc
  refine hsub.trans_eq ?_
  ring

/-- Entrywise bound for a product of two `(m + 1) × (m + 1)` real matrices. -/
theorem abs_mat2_le {m : ℕ} (A B : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b)
    (i j : Fin (m + 1)) :
    |(A * B) i j| ≤ ((m + 1 : ℕ) : ℝ) * a * b := by
  rw [Matrix.mul_apply]
  calc |∑ k : Fin (m + 1), A i k * B k j|
      ≤ ∑ k : Fin (m + 1), |A i k * B k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin (m + 1), a * b := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hA i k) (hB k j) (abs_nonneg _) ha
    _ = ((m + 1 : ℕ) : ℝ) * a * b := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Entrywise bound for a product of three `(m + 1) × (m + 1)` real matrices. -/
theorem abs_mat3_le {m : ℕ} (A B C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (hC : ∀ i j, |C i j| ≤ c)
    (i j : Fin (m + 1)) :
    |(A * B * C) i j| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * a * b * c := by
  have hAB := abs_mat2_le A B ha hb hA hB
  refine (abs_mat2_le (A * B) C (by positivity) hc hAB hC i j).trans_eq ?_
  ring

/-- Entrywise bound for `-A * B * C`. -/
theorem abs_neg_mat3_le {m : ℕ} (A B C : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {a b c : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) (hC : ∀ i j, |C i j| ≤ c)
    (i j : Fin (m + 1)) :
    |(-A * B * C) i j| ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * a * b * c := by
  rw [Matrix.neg_mul, Matrix.neg_mul, Matrix.neg_apply, abs_neg]
  exact abs_mat3_le A B C ha hb hc hA hB hC i j

/-- Entrywise difference bound for `(-A₁ * B₁ * A₁) - (-A₂ * B₂ * A₂)`. -/
theorem abs_neg_mat3_sub_le {m : ℕ}
    (A₁ A₂ B₁ B₂ : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) {a b da db : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hda : 0 ≤ da) (hdb : 0 ≤ db)
    (hA₁ : ∀ i j, |A₁ i j| ≤ a) (hA₂ : ∀ i j, |A₂ i j| ≤ a)
    (hB₁ : ∀ i j, |B₁ i j| ≤ b) (hB₂ : ∀ i j, |B₂ i j| ≤ b)
    (hdA : ∀ i j, |A₁ i j - A₂ i j| ≤ da) (hdB : ∀ i j, |B₁ i j - B₂ i j| ≤ db)
    (i j : Fin (m + 1)) :
    |(-A₁ * B₁ * A₁) i j - (-A₂ * B₂ * A₂) i j| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * a * b * da + a ^ 2 * db) := by
  have hid : (-A₁ * B₁ * A₁) - (-A₂ * B₂ * A₂) =
      -(A₁ - A₂) * B₁ * A₁ + (-A₂) * (B₁ - B₂) * A₁ + (-A₂) * B₂ * (A₁ - A₂) := by
    simp only [sub_mul, mul_sub, neg_mul, neg_sub]; abel
  change |((-A₁ * B₁ * A₁) - (-A₂ * B₂ * A₂)) i j| ≤ _
  rw [hid, Matrix.add_apply, Matrix.add_apply]
  refine (abs_add_le _ _).trans ?_
  have h12 := (abs_add_le _ _).trans (add_le_add
    (abs_neg_mat3_le (A₁ - A₂) B₁ A₁ hda hb ha hdA hB₁ hA₁ i j)
    (abs_neg_mat3_le A₂ (B₁ - B₂) A₁ ha hdb ha hA₂ hdB hA₁ i j))
  have h3 := abs_neg_mat3_le A₂ B₂ (A₁ - A₂) ha hb hda hA₂ hB₂ hdA i j
  refine (add_le_add h12 h3).trans_eq ?_
  ring

/-- First Fréchet derivative of `f₁ - f₂` on an open set. -/
theorem fderiv_sub_on_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {f₁ f₂ : E → F} (hf₁ : ContDiffOn ℝ 1 f₁ Ω) (hf₂ : ContDiffOn ℝ 1 f₂ Ω) {x : E}
    (hx : x ∈ Ω) :
    fderiv ℝ (f₁ - f₂) x = fderiv ℝ f₁ x - fderiv ℝ f₂ x :=
  fderiv_sub ((hf₁.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)
    ((hf₂.contDiffAt (hΩ.mem_nhds hx)).differentiableAt one_ne_zero)

/-- Second Fréchet derivative of `f₁ - f₂` on an open set. -/
theorem fderiv2_sub_on_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {f₁ f₂ : E → F} (hf₁ : ContDiffOn ℝ 2 f₁ Ω) (hf₂ : ContDiffOn ℝ 2 f₂ Ω) {x : E}
    (hx : x ∈ Ω) :
    fderiv ℝ (fderiv ℝ (f₁ - f₂)) x =
      fderiv ℝ (fderiv ℝ f₁) x - fderiv ℝ (fderiv ℝ f₂) x := by
  have hev : fderiv ℝ (f₁ - f₂) =ᶠ[𝓝 x] fderiv ℝ f₁ - fderiv ℝ f₂ :=
    eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
      fderiv_sub_on_open hΩ (hf₁.of_le (by norm_num)) (hf₂.of_le (by norm_num)) hy
  rw [hev.fderiv_eq]
  exact fderiv_sub_on_open hΩ (hf₁.fderiv_of_isOpen (m := 1) hΩ (by norm_num))
    (hf₂.fderiv_of_isOpen (m := 1) hΩ (by norm_num)) hx

/-- Third Fréchet derivative of `f₁ - f₂` on an open set. -/
theorem fderiv3_sub_on_open {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Set E} (hΩ : IsOpen Ω)
    {f₁ f₂ : E → F} (hf₁ : ContDiffOn ℝ 3 f₁ Ω) (hf₂ : ContDiffOn ℝ 3 f₂ Ω) {x : E}
    (hx : x ∈ Ω) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ (f₁ - f₂))) x =
      fderiv ℝ (fderiv ℝ (fderiv ℝ f₁)) x - fderiv ℝ (fderiv ℝ (fderiv ℝ f₂)) x := by
  have hev : fderiv ℝ (fderiv ℝ (f₁ - f₂)) =ᶠ[𝓝 x]
      fderiv ℝ (fderiv ℝ f₁) - fderiv ℝ (fderiv ℝ f₂) :=
    eventually_of_mem (hΩ.mem_nhds hx) fun y hy ↦
      fderiv2_sub_on_open hΩ (hf₁.of_le (by norm_num)) (hf₂.of_le (by norm_num)) hy
  rw [hev.fderiv_eq]
  exact fderiv_sub_on_open hΩ
    ((hf₁.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).fderiv_of_isOpen (m := 1) hΩ (by norm_num))
    ((hf₂.fderiv_of_isOpen (m := 2) hΩ (by norm_num)).fderiv_of_isOpen (m := 1) hΩ (by norm_num))
    hx

/-- Norm equality `‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖`. -/
theorem norm_fderiv1_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ f x‖ = ‖iteratedFDeriv ℝ 1 f x‖ := (norm_iteratedFDeriv_one (𝕜 := ℝ) f).symm

/-- Norm equality `‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖`. -/
theorem norm_fderiv2_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ f) x‖ = ‖iteratedFDeriv ℝ 2 f x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ f)),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1)]

/-- Norm equality `‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖`. -/
theorem norm_fderiv3_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (x : E) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x‖ = ‖iteratedFDeriv ℝ 3 f x‖ := by
  rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ) (f := fderiv ℝ (fderiv ℝ (fderiv ℝ f))),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 0),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1),
    norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 2)]

/-- Directional chart Jacobian norm bound `‖fderiv ℝ c.Φ y (single i 1)‖ ≤ c.L`. -/
theorem norm_fderiv_single_Φ_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m 5 Ω x₀) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R) (i : Fin (m + 1)) :
    ‖fderiv ℝ c.Φ y (EuclideanSpace.single i 1)‖ ≤ c.L := by
  calc ‖fderiv ℝ c.Φ y (EuclideanSpace.single i 1)‖
      ≤ ‖fderiv ℝ c.Φ y‖ * ‖(EuclideanSpace.single i (1 : ℝ) :
          EuclideanSpace ℝ (Fin (m + 1)))‖ := (fderiv ℝ c.Φ y).le_opNorm _
    _ ≤ c.L := by simp [PiLp.norm_single, c.norm_fderiv_Φ_le y hy]

/-- Pointwise bound for `chartHessianDir u c.Φ y (e_q)` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_chartHessianDir_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {r M2 M3 C2Φ : ℝ}
    (_hM2 : 0 ≤ M2) (_hM3 : 0 ≤ M3) (_hC2Φ : 0 ≤ C2Φ)
    (hu2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u x‖ ≤ M2)
    (hu3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u x‖ ≤ M3)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hr_lt : r < c.R) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ halfBall 0 0 r) (q i j : Fin (m + 1)) :
    |chartHessianDir u c.Φ y (EuclideanSpace.single q 1) i j| ≤
      M3 * c.L ^ 3 + 2 * (M2 * C2Φ * c.L) := by
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hL : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hDq := norm_fderiv_single_Φ_le c hy_ball q
  have hDi := norm_fderiv_single_Φ_le c hy_ball i
  have hDj := norm_fderiv_single_Φ_le c hy_ball j
  have hd2Φ : ∀ a b : Fin (m + 1),
      ‖fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ C2Φ :=
    fun a b ↦ by
      have h1 := (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single a 1)).le_opNorm
        (EuclideanSpace.single b 1)
      have h2 := (fderiv ℝ (fderiv ℝ c.Φ) y).le_opNorm (EuclideanSpace.single a 1)
      have ha : ‖(EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
        simp [PiLp.norm_single]
      have hb : ‖(EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (Fin (m + 1)))‖ = 1 := by
        simp [PiLp.norm_single]
      rw [hb, mul_one] at h1
      rw [ha, mul_one] at h2
      exact h1.trans (h2.trans (hΦ2 y hy_cb))
  have h3u : |fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
        (fderiv ℝ c.Φ y (EuclideanSpace.single i 1))
        (fderiv ℝ c.Φ y (EuclideanSpace.single j 1))| ≤ M3 * c.L ^ 3 := by
    have h1 := (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)
      (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
      (fderiv ℝ c.Φ y (EuclideanSpace.single i 1))).le_opNorm
      (fderiv ℝ c.Φ y (EuclideanSpace.single j 1))
    have h2 := (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)
      (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))).le_opNorm
      (fderiv ℝ c.Φ y (EuclideanSpace.single i 1))
    have h3 := (fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)).le_opNorm
      (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
    rw [norm_fderiv3_eq] at h3
    rw [← Real.norm_eq_abs]
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)
              (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
              (fderiv ℝ c.Φ y (EuclideanSpace.single i 1))‖ *
            ‖fderiv ℝ c.Φ y (EuclideanSpace.single j 1)‖ := h1
      _ ≤ (‖iteratedFDeriv ℝ 3 u (c.Φ y)‖ * ‖fderiv ℝ c.Φ y (EuclideanSpace.single q 1)‖ *
            ‖fderiv ℝ c.Φ y (EuclideanSpace.single i 1)‖) *
            ‖fderiv ℝ c.Φ y (EuclideanSpace.single j 1)‖ := by
          gcongr; exact h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))
      _ ≤ (M3 * c.L * c.L) * c.L := by
          gcongr; exact hu3 _ hyΩ
      _ = M3 * c.L ^ 3 := by ring
  have h2u : ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B →
      ∀ a b : EuclideanSpace ℝ (Fin (m + 1)), ‖a‖ ≤ A → ‖b‖ ≤ B →
      |fderiv ℝ (fderiv ℝ u) (c.Φ y) a b| ≤ M2 * A * B := fun {A B} _ _ a b ha hb ↦ by
    have h1 := (fderiv ℝ (fderiv ℝ u) (c.Φ y) a).le_opNorm b
    have h2 := (fderiv ℝ (fderiv ℝ u) (c.Φ y)).le_opNorm a
    rw [norm_fderiv2_eq] at h2
    rw [← Real.norm_eq_abs]
    calc _ ≤ ‖fderiv ℝ (fderiv ℝ u) (c.Φ y) a‖ * ‖b‖ := h1
      _ ≤ (‖iteratedFDeriv ℝ 2 u (c.Φ y)‖ * ‖a‖) * ‖b‖ :=
          mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
      _ ≤ (M2 * A) * B := by gcongr; exact hu2 _ hyΩ
      _ = M2 * A * B := by ring
  have hC2_nn : 0 ≤ C2Φ := (norm_nonneg _).trans (hd2Φ q i)
  rw [chartHessianDir_def]
  have ht1 : |fderiv ℝ (fderiv ℝ u) (c.Φ y)
      (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single i 1))
      (fderiv ℝ c.Φ y (EuclideanSpace.single j 1))| ≤ M2 * C2Φ * c.L :=
    h2u hC2_nn hL _ _ (hd2Φ q i) hDj
  have ht2 : |fderiv ℝ (fderiv ℝ u) (c.Φ y)
      (fderiv ℝ c.Φ y (EuclideanSpace.single i 1))
      (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single j 1))| ≤
      M2 * C2Φ * c.L :=
    (h2u hL hC2_nn _ _ hDi (hd2Φ q j)).trans_eq (by ring)
  have h12 : |fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
        (fderiv ℝ c.Φ y (EuclideanSpace.single i 1))
        (fderiv ℝ c.Φ y (EuclideanSpace.single j 1)) +
      fderiv ℝ (fderiv ℝ u) (c.Φ y)
        (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single i 1))
        (fderiv ℝ c.Φ y (EuclideanSpace.single j 1))| ≤ M3 * c.L ^ 3 + M2 * C2Φ * c.L :=
    (abs_add_le _ _).trans (add_le_add h3u ht1)
  exact ((abs_add_le _ _).trans (add_le_add h12 ht2)).trans_eq (by ring)

/-- Entrywise difference bound for `chartHessianDir` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_chartHessianDir_sub_le {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    {r δ2 δ3 C2Φ : ℝ} (hr_lt : r < c.R) (hδ2 : 0 ≤ δ2) (hδ3 : 0 ≤ δ3) (hC2Φ : 0 ≤ C2Φ)
    (hd2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    (hd3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x - iteratedFDeriv ℝ 3 u₂ x‖ ≤ δ3)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (q i j : Fin (m + 1)) :
    |chartHessianDir u₁ c.Φ y (EuclideanSpace.single q 1) i j -
      chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) i j| ≤
      δ3 * c.L ^ 3 + 2 * (δ2 * C2Φ * c.L) := by
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hsub_eq : chartHessianDir u₁ c.Φ y (EuclideanSpace.single q 1) i j -
      chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) i j =
      chartHessianDir (u₁ - u₂) c.Φ y (EuclideanSpace.single q 1) i j := by
    rw [chartHessianDir_def, chartHessianDir_def, chartHessianDir_def]
    rw [fderiv3_sub_on_open hΩ_open hu₁ hu₂ hyΩ,
      fderiv2_sub_on_open hΩ_open (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) hyΩ]
    simp only [sub_apply]
    ring
  rw [hsub_eq]
  have hd2' : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 (u₁ - u₂) x‖ ≤ δ2 := fun x hx ↦ by
    rw [iteratedFDeriv_sub_apply ((hu₁.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))
      ((hu₂.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))]
    exact hd2 x hx
  have hd3' : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 (u₁ - u₂) x‖ ≤ δ3 := fun x hx ↦ by
    rw [iteratedFDeriv_sub_apply (hu₁.contDiffAt (hΩ_open.mem_nhds hx))
      (hu₂.contDiffAt (hΩ_open.mem_nhds hx))]
    exact hd3 x hx
  exact abs_chartHessianDir_le c hδ2 hδ3 hC2Φ hd2' hd3' hΦ2 hr_lt hy q i j

/-- Double sum product bound `|∑ i j, A i j * B i j| ≤ (m + 1)^2 * a * b`. -/
theorem abs_sum2_mul_le {m : ℕ} (A B : Fin (m + 1) → Fin (m + 1) → ℝ) {a b : ℝ}
    (ha : 0 ≤ a) (_hb : 0 ≤ b) (hA : ∀ i j, |A i j| ≤ a) (hB : ∀ i j, |B i j| ≤ b) :
    |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j * B i j| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * a * b := by
  calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A i j * B i j|
      ≤ ∑ i : Fin (m + 1), |∑ j : Fin (m + 1), A i j * B i j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * (a * b) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc |∑ j : Fin (m + 1), A i j * B i j|
            ≤ ∑ j : Fin (m + 1), |A i j * B i j| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (m + 1), a * b := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul]; exact mul_le_mul (hA i j) (hB i j) (abs_nonneg _) ha
          _ = ((m + 1 : ℕ) : ℝ) * (a * b) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * a * b := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Double sum product difference bound. -/
theorem abs_sum2_mul_sub_le {m : ℕ}
    (A₁ A₂ B₁ B₂ : Fin (m + 1) → Fin (m + 1) → ℝ) {a b da db : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (_hda : 0 ≤ da) (_hdb : 0 ≤ db)
    (hA₂ : ∀ i j, |A₂ i j| ≤ a) (hB₁ : ∀ i j, |B₁ i j| ≤ b)
    (hdA : ∀ i j, |A₁ i j - A₂ i j| ≤ da) (hdB : ∀ i j, |B₁ i j - B₂ i j| ≤ db) :
    |(∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A₁ i j * B₁ i j) -
        (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A₂ i j * B₂ i j)| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (da * b + a * db) := by
  have hsub : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A₁ i j * B₁ i j) -
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1), A₂ i j * B₂ i j) =
      ∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (A₁ i j * B₁ i j - A₂ i j * B₂ i j) := by
    simp only [Finset.sum_sub_distrib]
  rw [hsub]
  calc |∑ i : Fin (m + 1), ∑ j : Fin (m + 1), (A₁ i j * B₁ i j - A₂ i j * B₂ i j)|
      ≤ ∑ i : Fin (m + 1), |∑ j : Fin (m + 1), (A₁ i j * B₁ i j - A₂ i j * B₂ i j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ) * (da * b + a * db) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc |∑ j : Fin (m + 1), (A₁ i j * B₁ i j - A₂ i j * B₂ i j)|
            ≤ ∑ j : Fin (m + 1), |A₁ i j * B₁ i j - A₂ i j * B₂ i j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _j : Fin (m + 1), (da * b + a * db) :=
              Finset.sum_le_sum fun j _ ↦
                abs_mul2_sub_le ha hb (hA₂ i j) (hB₁ i j) (hdA i j) (hdB i j)
          _ = ((m + 1 : ℕ) : ℝ) * (da * b + a * db) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (da * b + a * db) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma continuousOn_chartHessianDir {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    (q i j : Fin (m + 1)) :
    ContinuousOn (fun y ↦ chartHessianDir u c.Φ y (EuclideanSpace.single q 1) i j)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_ball : S ⊆ ball 0 c.R := fun y hy ↦ (mem_halfBall.1 hy).1
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (hS_ball hw)).2 (mem_halfBall.1 hw).2
  have hΦ_c : ContinuousOn c.Φ S := c.contDiffOn_Φ.continuousOn.mono hS_ball
  have hDΦ_c : ContinuousOn (fderiv ℝ c.Φ) S :=
    (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hS_ball
  have hD2Φ_c : ContinuousOn (fderiv ℝ (fderiv ℝ c.Φ)) S :=
    ((c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball
      (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hS_ball
  have hu1_cd : ContDiffOn ℝ 2 (fderiv ℝ u) Ω :=
    hu.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)
  have hu2_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1_cd.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)
  have hD2u_c : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ u) (c.Φ y)) S :=
    hu2_cd.continuousOn.comp hΦ_c hmaps
  have hD3u_c : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)) S :=
    (hu2_cd.continuousOn_fderiv_of_isOpen hΩ_open le_rfl).comp hΦ_c hmaps
  have hDq : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) S :=
    hDΦ_c.clm_apply continuousOn_const
  have hDi : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single i 1)) S :=
    hDΦ_c.clm_apply continuousOn_const
  have hDj : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single j 1)) S :=
    hDΦ_c.clm_apply continuousOn_const
  have hDqi : ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single i 1)) S :=
    (hD2Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hDqj : ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single j 1)) S :=
    (hD2Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const
  simp_rw [chartHessianDir_def]
  exact (((hD3u_c.clm_apply hDq).clm_apply hDi).clm_apply hDj).add
    ((hD2u_c.clm_apply hDqi).clm_apply hDj) |>.add
    ((hD2u_c.clm_apply hDi).clm_apply hDqj)

private lemma continuousOn_snd_fderiv_partial_comp {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hh : ContDiffOn ℝ 3 h Ω)
    (p i j : Fin (m + 1)) :
    ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (h ∘ c.Φ) z (EuclideanSpace.single p 1))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_open : IsOpen S := isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hΦ3 : ContDiffOn ℝ 3 c.Φ S :=
    (c.contDiffOn_Φ.of_le (by norm_num)).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have hwp : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (h ∘ c.Φ) z (EuclideanSpace.single p 1)) S :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp_contDiffOn
      ((hh.comp hΦ3 hmaps).fderiv_of_isOpen (m := 2) hS_open (by norm_num))
  have h2 := (hwp.fderiv_of_isOpen (m := 1) hS_open (by norm_num)).continuousOn_fderiv_of_isOpen
    hS_open le_rfl
  exact (h2.clm_apply continuousOn_const).clm_apply continuousOn_const

private lemma continuousOn_chart_Nprime {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (q i j : Fin (m + 1)) :
    ContinuousOn (fun y ↦
      (-(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ *
        chartHessianDir u c.Φ y (EuclideanSpace.single q 1) *
        (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹) i j)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hMinv : ∀ a b, ContinuousOn
      (fun y ↦ (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ a b) S :=
    continuousOn_chartHessian_inv hΩ_open c (hu.of_le (by norm_num)) hlam hLam hH_ell
  have hHdir : ∀ a b, ContinuousOn
      (fun y ↦ chartHessianDir u c.Φ y (EuclideanSpace.single q 1) a b) S :=
    continuousOn_chartHessianDir hΩ_open c hu q
  have heq : (fun y ↦ (-(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ *
      chartHessianDir u c.Φ y (EuclideanSpace.single q 1) *
      (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹) i j) = fun y ↦
      ∑ a : Fin (m + 1), ∑ b : Fin (m + 1),
        -((chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ i b *
          chartHessianDir u c.Φ y (EuclideanSpace.single q 1) b a *
          (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ a j) := by
    ext y
    simp only [Matrix.mul_apply, Matrix.neg_apply, Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  rw [heq]
  exact continuousOn_sum_sb Finset.univ fun a _ ↦ continuousOn_sum_sb Finset.univ fun b _ ↦
    (((hMinv i b).mul (hHdir b a)).mul (hMinv a j)).neg

private lemma continuousOn_twiceDt1 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x) (p q : Fin (m + 1)) :
    ContinuousOn (fun y ↦ twiceDt1 c.Φ g y p q)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_ball : S ⊆ ball 0 c.R := fun w hw ↦ (mem_halfBall.1 hw).1
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (hS_ball hw)).2 (mem_halfBall.1 hw).2
  have hΦ_c : ContinuousOn c.Φ S := c.contDiffOn_Φ.continuousOn.mono hS_ball
  have hDΦ_c : ContinuousOn (fderiv ℝ c.Φ) S :=
    (c.contDiffOn_Φ.continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hS_ball
  have hD2Φ_c : ContinuousOn (fderiv ℝ (fderiv ℝ c.Φ)) S :=
    ((c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball
      (by norm_num)).continuousOn_fderiv_of_isOpen isOpen_ball (by norm_num)).mono hS_ball
  have hginv : ContinuousOn (fun y ↦ (g (c.Φ y))⁻¹) S :=
    (hg.continuousOn.comp hΦ_c hmaps).inv₀ fun y hy ↦ (hg_pos _ (hmaps hy)).ne'
  have hDg : ContinuousOn (fun y ↦ fderiv ℝ g (c.Φ y)) S :=
    (hg.continuousOn_fderiv_of_isOpen hΩ_open (by norm_num)).comp hΦ_c hmaps
  have hDp : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single p 1)) S :=
    hDΦ_c.clm_apply continuousOn_const
  have hDq : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) S :=
    hDΦ_c.clm_apply continuousOn_const
  have hDqp : ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)) S :=
    (hD2Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const
  simp_rw [twiceDt1_def]
  exact (((hginv.pow 2).neg.mul (hDg.clm_apply hDq)).mul (hDg.clm_apply hDp)).add
    (hginv.mul (hDg.clm_apply hDqp))

private lemma continuousOn_twiceDt2 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    (p q : Fin (m + 1)) :
    ContinuousOn (fun y ↦ twiceDt2 c.Φ y p q)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_ball : S ⊆ ball 0 c.R := fun w hw ↦ (mem_halfBall.1 hw).1
  have hD2Φ_cd : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    (c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)).fderiv_of_isOpen
      (m := 3) isOpen_ball (by norm_num)
  have hD2Φ_c : ContinuousOn (fderiv ℝ (fderiv ℝ c.Φ)) S := hD2Φ_cd.continuousOn.mono hS_ball
  have hD3Φ_c : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) S :=
    (hD2Φ_cd.fderiv_of_isOpen (m := 2) isOpen_ball (by norm_num)).continuousOn.mono hS_ball
  have hJinv : ∀ i j, ContinuousOn (fun y ↦ (jacMat c.Φ y)⁻¹ i j) S := fun i j ↦
    (continuousOn_jacMat_inv c i j).mono hS_ball
  have hJp : ∀ i j, ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single p 1) (EuclideanSpace.single j 1) i) S :=
    fun i j ↦ (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.comp_continuousOn
      ((hD2Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hJq : ∀ i j, ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single j 1) i) S :=
    fun i j ↦ (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.comp_continuousOn
      ((hD2Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const)
  have hJqp : ∀ i j, ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single q 1)
        (EuclideanSpace.single p 1) (EuclideanSpace.single j 1) i) S :=
    fun i j ↦ (EuclideanSpace.proj i : _ →L[ℝ] ℝ).continuous.comp_continuousOn
      (((hD3Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
        continuousOn_const)
  have heq : (fun y ↦ twiceDt2 c.Φ y p q) = fun y ↦ 2 * ∑ i : Fin (m + 1),
      ((∑ k : Fin (m + 1), (∑ a : Fin (m + 1), (∑ b : Fin (m + 1),
        -((jacMat c.Φ y)⁻¹ i b) *
          fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single a 1) b) *
        (jacMat c.Φ y)⁻¹ a k) *
        fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single p 1) (EuclideanSpace.single i 1) k) +
      ∑ k : Fin (m + 1), (jacMat c.Φ y)⁻¹ i k *
        fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single q 1)
          (EuclideanSpace.single p 1) (EuclideanSpace.single i 1) k) := by
    ext y
    rw [twiceDt2_def]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.add_apply, Matrix.mul_apply,
      Matrix.neg_apply, Matrix.of_apply, Finset.sum_mul, Finset.sum_neg_distrib, neg_mul]
  rw [heq]
  refine continuousOn_const.mul (continuousOn_sum_sb Finset.univ fun i _ ↦ ContinuousOn.add ?_ ?_)
  · refine continuousOn_sum_sb Finset.univ fun k _ ↦ ?_
    refine (continuousOn_sum_sb Finset.univ fun a _ ↦ ?_).mul (hJp k i)
    refine (continuousOn_sum_sb Finset.univ fun b _ ↦ ?_).mul (hJinv a k)
    exact ((hJinv i b).neg).mul (hJq b a)
  · refine continuousOn_sum_sb Finset.univ fun k _ ↦ (hJinv i k).mul (hJqp k i)

private lemma continuousOn_twiceDt3 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (hφ : ContDiffOn ℝ 4 φ Ω)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (p q : Fin (m + 1)) :
    ContinuousOn (fun y ↦ twiceDt3 c.Φ u φ y p q)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_open : IsOpen S := isOpen_halfBall 0 0 c.R
  have hS_ball : S ⊆ ball 0 c.R := fun w hw ↦ (mem_halfBall.1 hw).1
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (hS_ball hw)).2 (mem_halfBall.1 hw).2
  have hΦ4 : ContDiffOn ℝ 4 c.Φ S := (c.contDiffOn_Φ.of_le (by norm_num)).mono hS_ball
  have hφp_cd : ContDiffOn ℝ 3 (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z (EuclideanSpace.single p 1)) S :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp_contDiffOn
      ((hφ.comp hΦ4 hmaps).fderiv_of_isOpen (m := 3) hS_open (by norm_num))
  have hφpq_cd : ContDiffOn ℝ 2 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ ∘ c.Φ) w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1)) S :=
    (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single q (1 : ℝ))).contDiff.comp_contDiffOn
      (hφp_cd.fderiv_of_isOpen (m := 2) hS_open (by norm_num))
  have hφpq2 : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      fderiv ℝ (φ ∘ c.Φ) w (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) y) S :=
    (hφpq_cd.fderiv_of_isOpen (m := 1) hS_open (by norm_num)).continuousOn_fderiv_of_isOpen
      hS_open le_rfl
  simp_rw [twiceDt3_def]
  refine ContinuousOn.add (continuousOn_sum_sb Finset.univ fun i _ ↦
      continuousOn_sum_sb Finset.univ fun j _ ↦
        (continuousOn_chart_Nprime hΩ_open c (hu.of_le (by norm_num)) hlam hLam hH_ell q i j).mul
          (continuousOn_snd_fderiv_partial_comp c (hφ.of_le (by norm_num)) p i j))
    (continuousOn_sum_sb Finset.univ fun i _ ↦ continuousOn_sum_sb Finset.univ fun j _ ↦
      (continuousOn_chartHessian_inv hΩ_open c (hu.of_le (by norm_num)) hlam hLam hH_ell i j).mul
        ((hφpq2.clm_apply continuousOn_const).clm_apply continuousOn_const))

private lemma continuousOn_twiceDt4 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 4 u Ω)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (p q : Fin (m + 1)) :
    ContinuousOn (fun y ↦ twiceDt4 c.Φ u y p q)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_ball : S ⊆ ball 0 c.R := fun w hw ↦ (mem_halfBall.1 hw).1
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (hS_ball hw)).2 (mem_halfBall.1 hw).2
  have hΦ_c : ContinuousOn c.Φ S := c.contDiffOn_Φ.continuousOn.mono hS_ball
  have hDΦ_cd : ContDiffOn ℝ 4 (fderiv ℝ c.Φ) (ball 0 c.R) :=
    c.contDiffOn_Φ.fderiv_of_isOpen (m := 4) isOpen_ball (by norm_num)
  have hD2Φ_cd : ContDiffOn ℝ 3 (fderiv ℝ (fderiv ℝ c.Φ)) (ball 0 c.R) :=
    hDΦ_cd.fderiv_of_isOpen (m := 3) isOpen_ball (by norm_num)
  have hD3Φ_cd : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) (ball 0 c.R) :=
    hD2Φ_cd.fderiv_of_isOpen (m := 2) isOpen_ball (by norm_num)
  have hDΦ_c : ContinuousOn (fderiv ℝ c.Φ) S := hDΦ_cd.continuousOn.mono hS_ball
  have hD2Φ_c : ContinuousOn (fderiv ℝ (fderiv ℝ c.Φ)) S := hD2Φ_cd.continuousOn.mono hS_ball
  have hD3Φ_c : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) S :=
    hD3Φ_cd.continuousOn.mono hS_ball
  have hD4Φ_c : ContinuousOn (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)))) S :=
    (hD3Φ_cd.fderiv_of_isOpen (m := 1) isOpen_ball (by norm_num)).continuousOn.mono hS_ball
  have hu1_cd : ContDiffOn ℝ 3 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen (m := 3) hΩ_open (by norm_num)
  have hu2_cd : ContDiffOn ℝ 2 (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1_cd.fderiv_of_isOpen (m := 2) hΩ_open (by norm_num)
  have hu3_cd : ContDiffOn ℝ 1 (fderiv ℝ (fderiv ℝ (fderiv ℝ u))) Ω :=
    hu2_cd.fderiv_of_isOpen (m := 1) hΩ_open (by norm_num)
  have hDu_c : ContinuousOn (fun y ↦ fderiv ℝ u (c.Φ y)) S := hu1_cd.continuousOn.comp hΦ_c hmaps
  have hD2u_c : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ u) (c.Φ y)) S :=
    hu2_cd.continuousOn.comp hΦ_c hmaps
  have hD3u_c : ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)) S :=
    hu3_cd.continuousOn.comp hΦ_c hmaps
  have hDp : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single p 1)) S :=
    hDΦ_c.clm_apply continuousOn_const
  have hDq : ContinuousOn (fun y ↦ fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) S :=
    hDΦ_c.clm_apply continuousOn_const
  have hDqp : ContinuousOn (fun y ↦
      fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)) S :=
    (hD2Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hDij : ∀ i j, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ c.Φ) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S := fun _ _ ↦
    (hD2Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const
  have hDpij : ∀ i j, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y
      (EuclideanSpace.single p 1) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S :=
    fun _ _ ↦ ((hD3Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
      continuousOn_const
  have hDqij : ∀ i j, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S :=
    fun _ _ ↦ ((hD3Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
      continuousOn_const
  have hDqpij : ∀ i j, ContinuousOn (fun y ↦ fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) S :=
    fun _ _ ↦ (((hD4Φ_c.clm_apply continuousOn_const).clm_apply continuousOn_const).clm_apply
      continuousOn_const).clm_apply continuousOn_const
  simp_rw [twiceDt4_def]
  refine ContinuousOn.add
    (continuousOn_sum_sb Finset.univ fun i _ ↦ continuousOn_sum_sb Finset.univ fun j _ ↦
      (continuousOn_chart_Nprime hΩ_open c (hu.of_le (by norm_num)) hlam hLam hH_ell q i j).mul
        (((hD2u_c.clm_apply hDp).clm_apply (hDij i j)).add (hDu_c.clm_apply (hDpij i j))))
    (continuousOn_sum_sb Finset.univ fun i _ ↦ continuousOn_sum_sb Finset.univ fun j _ ↦
      (continuousOn_chartHessian_inv hΩ_open c (hu.of_le (by norm_num)) hlam hLam hH_ell i j).mul
        ((((((hD3u_c.clm_apply hDq).clm_apply hDp).clm_apply (hDij i j)).add
          ((hD2u_c.clm_apply hDqp).clm_apply (hDij i j))).add
          ((hD2u_c.clm_apply hDp).clm_apply (hDqij i j))).add
          ((hD2u_c.clm_apply hDq).clm_apply (hDpij i j)) |>.add
          (hDu_c.clm_apply (hDqpij i j))))

/-- Continuity of `tangentialTwiceRhsLow c.Φ u φ g · p q` on `halfBall 0 0 c.R`. -/
theorem continuousOn_tangentialTwiceRhsLow {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m 5 Ω x₀)
    {u φ g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 4 u Ω) (hφ : ContDiffOn ℝ 4 φ Ω) (hg : ContDiffOn ℝ 2 g Ω)
    (hg_pos : ∀ x ∈ Ω, 0 < g x)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (p q : Fin (m + 1)) :
    ContinuousOn (fun y ↦ tangentialTwiceRhsLow c.Φ u φ g y p q)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
  have hlhs : ContinuousOn (fun y ↦ twiceLhsExtra c.Φ u φ y p q)
      (halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R) := by
    have heq : (fun y ↦ twiceLhsExtra c.Φ u φ y p q) = fun y ↦ ∑ i : Fin (m + 1),
        ∑ j : Fin (m + 1), (-(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ *
          chartHessianDir u c.Φ y (EuclideanSpace.single q 1) *
          (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹) i j *
          fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ ((u - φ) ∘ c.Φ) z
            (EuclideanSpace.single p 1))) y
            (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := rfl
    rw [heq]
    exact continuousOn_sum_sb Finset.univ fun i _ ↦ continuousOn_sum_sb Finset.univ fun j _ ↦
      (continuousOn_chart_Nprime hΩ_open c (hu.of_le (by norm_num)) hlam hLam hH_ell q i j).mul
        (continuousOn_snd_fderiv_partial_comp c ((hu.sub hφ).of_le (by norm_num)) p i j)
  simp_rw [tangentialTwiceRhsLow_def]
  exact (((continuousOn_twiceDt1 hΩ_open c hg hg_pos p q).add
    (continuousOn_twiceDt2 c p q)).sub
    (continuousOn_twiceDt3 hΩ_open c hu hφ hlam hLam hH_ell p q)).add
    (continuousOn_twiceDt4 hΩ_open c hu hlam hLam hH_ell p q) |>.sub hlhs

end TwiceRhsBounds

end TauCeti.PDE

end
