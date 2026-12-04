/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.MongeAmpere.Sb.W4sTangentialRhs

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Pointwise and `L^s` Bounds for Twice-Differentiated Chart PDE RHS

Proves explicit pointwise uniform and difference bounds for `twiceDt1..4`, `twiceLhsExtra`, and
`tangentialTwiceRhsLow`, together with `L^s(halfBallOpen m r)` bounds for `tangentialTwiceFullRhs`
and its differences, parameterized over `GraphBoundaryChart m k Ω x₀` with minimal chart
regularity `k`. All results are proved under standard Lean axioms.

## Main declarations

* `PaperLib.PDE.abs_twiceDt1_le`, `PaperLib.PDE.abs_twiceDt1_sub_le`: pointwise uniform and
  difference bounds for `twiceDt1`.
* `PaperLib.PDE.abs_twiceDt2_le`: pointwise uniform bound for `twiceDt2`.
* `PaperLib.PDE.abs_twiceDt3_le`, `PaperLib.PDE.abs_twiceDt3_sub_le`: pointwise uniform and
  difference bounds for `twiceDt3`.
* `PaperLib.PDE.abs_twiceDt4_le`, `PaperLib.PDE.abs_twiceDt4_sub_le`: pointwise uniform and
  difference bounds for `twiceDt4`.
* `PaperLib.PDE.abs_twiceLhsExtra_le`, `PaperLib.PDE.abs_twiceLhsExtra_sub_le`: pointwise uniform
  and difference bounds for `twiceLhsExtra`.
* `PaperLib.PDE.exists_lpNorm_tangentialTwiceFullRhs_le`,
  `PaperLib.PDE.exists_lpNorm_tangentialTwiceFullRhs_sub_le`: uniform and difference
  `L^s(halfBallOpen m r)` bounds for `tangentialTwiceFullRhs`.
-/

public section

noncomputable section

namespace PaperLib.PDE

open Filter InnerProductSpace Matrix MeasureTheory Metric Set TopologicalSpace TauCeti.PDE
open scoped ContDiff ENNReal Gradient InnerProductSpace NNReal Topology

section PointwiseBounds

private lemma norm_d2Φ_single_le {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r C2Φ : ℝ}
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) (a b : Fin (m + 1)) :
    ‖fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single a 1) (EuclideanSpace.single b 1)‖ ≤ C2Φ := by
  have h1 := (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single a 1)).le_opNorm
    (EuclideanSpace.single b 1)
  have h2 := (fderiv ℝ (fderiv ℝ c.Φ) y).le_opNorm (EuclideanSpace.single a 1)
  simp only [PiLp.norm_single, norm_one, mul_one] at h1 h2
  exact h1.trans (h2.trans (hΦ2 y hy))

private lemma norm_d3Φ_single_le {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r C3Φ : ℝ}
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) (a b d : Fin (m + 1)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) (EuclideanSpace.single d 1)‖ ≤ C3Φ := by
  have h1 := (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single a 1)
    (EuclideanSpace.single b 1)).le_opNorm (EuclideanSpace.single d 1)
  have h2 := (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single a 1)).le_opNorm
    (EuclideanSpace.single b 1)
  have h3 := (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y).le_opNorm (EuclideanSpace.single a 1)
  simp only [PiLp.norm_single, norm_one, mul_one] at h1 h2 h3
  exact h1.trans (h2.trans (h3.trans (hΦ3 y hy)))

private lemma norm_d4Φ_single_le {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r C4Φ : ℝ}
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r) (a b d e : Fin (m + 1)) :
    ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) (EuclideanSpace.single d 1)
      (EuclideanSpace.single e 1)‖ ≤ C4Φ := by
  have h1 := (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y (EuclideanSpace.single a 1)
    (EuclideanSpace.single b 1) (EuclideanSpace.single d 1)).le_opNorm (EuclideanSpace.single e 1)
  have h2 := (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y (EuclideanSpace.single a 1)
    (EuclideanSpace.single b 1)).le_opNorm (EuclideanSpace.single d 1)
  have h3 := (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y
    (EuclideanSpace.single a 1)).le_opNorm (EuclideanSpace.single b 1)
  have h4 := (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y).le_opNorm
    (EuclideanSpace.single a 1)
  simp only [PiLp.norm_single, norm_one, mul_one] at h1 h2 h3 h4
  exact h1.trans (h2.trans (h3.trans (h4.trans (hΦ4 y hy))))

private lemma abs_fderiv1_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x a : E} {M A : ℝ}
    (hf : ‖iteratedFDeriv ℝ 1 f x‖ ≤ M) (ha : ‖a‖ ≤ A) :
    |fderiv ℝ f x a| ≤ M * A := by
  have h1 := (fderiv ℝ f x).le_opNorm a
  rw [norm_fderiv1_eq] at h1; rw [← Real.norm_eq_abs]
  exact h1.trans (mul_le_mul hf ha (norm_nonneg _) ((norm_nonneg _).trans hf))

private lemma abs_fderiv2_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x a b : E} {M A B : ℝ}
    (hf : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) :
    |fderiv ℝ (fderiv ℝ f) x a b| ≤ M * A * B := by
  have h1 := (fderiv ℝ (fderiv ℝ f) x a).le_opNorm b
  have h2 := (fderiv ℝ (fderiv ℝ f) x).le_opNorm a
  rw [norm_fderiv2_eq] at h2; rw [← Real.norm_eq_abs]
  have hM : 0 ≤ M := (norm_nonneg _).trans hf
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  exact h1.trans ((mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans
    (mul_le_mul (mul_le_mul hf ha (norm_nonneg _) hM) hb (norm_nonneg _) (mul_nonneg hM hA)))

private lemma abs_fderiv3_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x a b d : E} {M A B D : ℝ}
    (hf : ‖iteratedFDeriv ℝ 3 f x‖ ≤ M) (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) (hd : ‖d‖ ≤ D) :
    |fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b d| ≤ M * A * B * D := by
  have h1 := (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a b).le_opNorm d
  have h2 := (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x a).le_opNorm b
  have h3 := (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x).le_opNorm a
  rw [norm_fderiv3_eq] at h3; rw [← Real.norm_eq_abs]
  have hM : 0 ≤ M := (norm_nonneg _).trans hf
  have hA : 0 ≤ A := (norm_nonneg _).trans ha
  have hB : 0 ≤ B := (norm_nonneg _).trans hb
  exact h1.trans ((mul_le_mul_of_nonneg_right
    (h2.trans (mul_le_mul_of_nonneg_right h3 (norm_nonneg _))) (norm_nonneg _)).trans
    (mul_le_mul (mul_le_mul (mul_le_mul hf ha (norm_nonneg _) hM) hb (norm_nonneg _)
      (mul_nonneg hM hA)) hd (norm_nonneg _) (mul_nonneg (mul_nonneg hM hA) hB)))

private lemma norm_fderiv_single_Φ_le' {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R) (i : Fin (m + 1)) :
    ‖fderiv ℝ c.Φ y (EuclideanSpace.single i 1)‖ ≤ c.L := by
  simpa [PiLp.norm_single] using
    ((fderiv ℝ c.Φ y).le_opNorm (EuclideanSpace.single i (1 : ℝ))).trans
      (mul_le_mul_of_nonneg_right (c.norm_fderiv_Φ_le y hy) (norm_nonneg _))

private lemma jacMat_inv_entry_le' {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {y : EuclideanSpace ℝ (Fin (m + 1))}
    (hy : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R) (i j : Fin (m + 1)) :
    |(jacMat c.Φ y)⁻¹ i j| ≤ c.c₀⁻¹ * ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1)) := by
  have hJ_bnd : ∀ r s : Fin (m + 1), |jacMat c.Φ y r s| ≤ c.L := fun r s ↦ by
    rw [jacMat_apply, ← Real.norm_eq_abs]
    exact (PiLp.norm_apply_le _ r).trans (norm_fderiv_single_Φ_le' c hy s)
  have hadj := abs_adjugate_le_of_entry_le c.one_le_L_and_L'.1 hJ_bnd i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, abs_mul, Ring.inverse_eq_inv', abs_inv,
    det_jacMat]
  exact mul_le_mul (inv_anti₀ c.c₀_pos (c.abs_det_fderiv_Φ_ge y hy)) hadj
    (abs_nonneg _) (inv_nonneg.2 c.c₀_pos.le)

private lemma chartHessian_inv_bounds' {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u Ω)
    {lam_H Lam_H : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R) :
    let M := chartHessian (mongeAmpereHessian u) c.Φ y
    (∀ i j : Fin (m + 1), |M⁻¹ i j| ≤ c.L' ^ 2 / lam_H) ∧ (M * M⁻¹ = 1 ∧ M⁻¹ * M = 1) := by
  intro M
  have hmaps : MapsTo c.Φ (halfBall 0 0 c.R) Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hM_ell : UniformlyEllipticOn (halfBall 0 0 c.R)
      (chartHessian (mongeAmpereHessian u) c.Φ) (lam_H / c.L' ^ 2) (Lam_H * c.L ^ 2) :=
    chartHessian_uniformlyElliptic hk c (fun w hw ↦ (mem_halfBall.1 hw).1)
      hlam hLam (hH_ell.mono_set (mapsTo_iff_image_subset.1 hmaps))
  have hM_symm : ∀ w ∈ halfBall 0 0 c.R,
      (chartHessian (mongeAmpereHessian u) c.Φ w).IsSymm := fun w hw ↦
    chartHessian_isSymm c.Φ
      (mongeAmpereHessian_isSymm (hu.contDiffAt (hΩ_open.mem_nhds (hmaps hw))))
  have hy_ell := (uniformlyEllipticOn_iff.1 hM_ell).2.2 hy
  have hy_inv_ell :=
    (uniformlyEllipticOn_iff.1 (uniformlyEllipticOn_inv_of_symm hM_ell hM_symm)).2.2 hy
  have hdet_ne : M.det ≠ 0 := by
    have hpos : 0 < lam_H / c.L' ^ 2 :=
      div_pos hlam (pow_pos (lt_of_lt_of_le zero_lt_one c.one_le_L_and_L'.2) 2)
    by_contra h0
    obtain ⟨v, hv_ne, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    let vE : EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 v
    have hvE_ne : vE ≠ 0 := fun h ↦ hv_ne (congrArg WithLp.ofLp h)
    have hzero := hy_ell.1 vE
    rw [Matrix.toQuadraticForm'_apply] at hzero
    change lam_H / c.L' ^ 2 * ‖vE‖ ^ 2 ≤ v ⬝ᵥ (M *ᵥ v) at hzero
    rw [show v ⬝ᵥ (M *ᵥ v) = 0 by simp [hv0]] at hzero
    linarith [mul_pos hpos (sq_pos_of_pos (norm_pos_iff.2 hvE_ne))]
  refine ⟨fun i j ↦ ?_,
    Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.2 hdet_ne),
    Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.2 hdet_ne)⟩
  have hdot : (WithLp.ofLp (EuclideanSpace.single i (1 : ℝ))) ⬝ᵥ
      (M⁻¹ *ᵥ WithLp.ofLp (EuclideanSpace.single j (1 : ℝ))) = M⁻¹ i j := by
    simp [dotProduct, Matrix.mulVec, PiLp.single_apply]
  simpa [hdot, PiLp.norm_single, inv_div] using
    hy_inv_ell.2 (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))

private lemma chartHessian_inv_sub_entry_le' {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 2 u₁ Ω) (hu₂ : ContDiffOn ℝ 2 u₂ Ω)
    {lam_H Lam_H δ2 : ℝ} (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H) (hδ2 : 0 ≤ δ2)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hdiff2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 c.R)
    (i j : Fin (m + 1)) :
    |(chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j -
      (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (c.L' ^ 2 / lam_H) ^ 2 * c.L ^ 2 * δ2 := by
  let M₁ := chartHessian (mongeAmpereHessian u₁) c.Φ y
  let M₂ := chartHessian (mongeAmpereHessian u₂) c.Φ y
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R := (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  obtain ⟨hM1_inv, -, hM1_mul⟩ := chartHessian_inv_bounds' hk hΩ_open c hu₁ hlam hLam hH₁ hy
  obtain ⟨hM2_inv, hM2_mul, -⟩ := chartHessian_inv_bounds' hk hΩ_open c hu₂ hlam hLam hH₂ hy
  have hB_nn : 0 ≤ c.L' ^ 2 / lam_H := by positivity
  have hL_nn : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hid : M₁⁻¹ - M₂⁻¹ = M₁⁻¹ * (M₂ - M₁) * M₂⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc M₁⁻¹, hM2_mul, Matrix.mul_one,
      hM1_mul, Matrix.one_mul]
  have hMdiff : ∀ r s : Fin (m + 1), |M₂ r s - M₁ r s| ≤ c.L ^ 2 * δ2 := fun r s ↦ by
    dsimp only [M₁, M₂]
    have hmat : ∀ u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ,
        mongeAmpereHessian u = fun x ↦ Matrix.of fun a b ↦
          fderiv ℝ (fderiv ℝ u) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) :=
      fun u ↦ by ext x a b; simp [mongeAmpereHessian_apply]
    rw [hmat u₁, hmat u₂, chartHessian_bilinear_eq, chartHessian_bilinear_eq]
    have hDΦ_r := norm_fderiv_single_Φ_le' c hy_ball r
    have hDΦ_s := norm_fderiv_single_Φ_le' c hy_ball s
    have hsub : fderiv ℝ (fderiv ℝ u₂) (c.Φ y)
          (fderiv ℝ c.Φ y (EuclideanSpace.single r 1))
          (fderiv ℝ c.Φ y (EuclideanSpace.single s 1)) -
        fderiv ℝ (fderiv ℝ u₁) (c.Φ y)
          (fderiv ℝ c.Φ y (EuclideanSpace.single r 1))
          (fderiv ℝ c.Φ y (EuclideanSpace.single s 1)) =
        (iteratedFDeriv ℝ 2 u₂ (c.Φ y) - iteratedFDeriv ℝ 2 u₁ (c.Φ y))
          ![fderiv ℝ c.Φ y (EuclideanSpace.single r 1),
            fderiv ℝ c.Φ y (EuclideanSpace.single s 1)] := by
      simp [iteratedFDeriv_two_apply]
    rw [hsub]
    calc |(iteratedFDeriv ℝ 2 u₂ (c.Φ y) - iteratedFDeriv ℝ 2 u₁ (c.Φ y))
            ![fderiv ℝ c.Φ y (EuclideanSpace.single r 1),
              fderiv ℝ c.Φ y (EuclideanSpace.single s 1)]|
        ≤ ‖iteratedFDeriv ℝ 2 u₂ (c.Φ y) - iteratedFDeriv ℝ 2 u₁ (c.Φ y)‖ *
            ∏ t : Fin 2, ‖![fderiv ℝ c.Φ y (EuclideanSpace.single r 1),
              fderiv ℝ c.Φ y (EuclideanSpace.single s 1)] t‖ :=
          (iteratedFDeriv ℝ 2 u₂ (c.Φ y) - iteratedFDeriv ℝ 2 u₁ (c.Φ y)).le_opNorm _
      _ ≤ δ2 * (c.L * c.L) := by
          refine mul_le_mul ?_ ?_ (by positivity) hδ2
          · rw [norm_sub_rev]; exact hdiff2 _ hyΩ
          · simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_fin_one]
            exact mul_le_mul hDΦ_r hDΦ_s (norm_nonneg _) hL_nn
      _ = c.L ^ 2 * δ2 := by ring
  have hM1M2 : ∀ a b, |(M₁⁻¹ * (M₂ - M₁)) a b| ≤
      ((m + 1 : ℕ) : ℝ) * (c.L' ^ 2 / lam_H) * (c.L ^ 2 * δ2) := fun a b ↦
    (abs_mat2_le M₁⁻¹ (M₂ - M₁) hB_nn (by positivity) hM1_inv hMdiff a b).trans_eq (by ring)
  have hres := abs_mat2_le (M₁⁻¹ * (M₂ - M₁)) M₂⁻¹
    (by positivity) hB_nn hM1M2 hM2_inv i j
  change |(M₁⁻¹ - M₂⁻¹) i j| ≤ _
  rw [hid]
  exact hres.trans_eq (by ring)

private lemma abs_chartHessianDir_le' {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {r M2 M3 C2Φ : ℝ}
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
  have hDq := norm_fderiv_single_Φ_le' c hy_ball q
  have hDi := norm_fderiv_single_Φ_le' c hy_ball i
  have hDj := norm_fderiv_single_Φ_le' c hy_ball j
  have h3u := abs_fderiv3_le (hu3 _ hyΩ) hDq hDi hDj
  have ht1 := abs_fderiv2_le (hu2 _ hyΩ) (norm_d2Φ_single_le c hΦ2 hy_cb q i) hDj
  have ht2 := abs_fderiv2_le (hu2 _ hyΩ) hDi (norm_d2Φ_single_le c hΦ2 hy_cb q j)
  rw [chartHessianDir_def]
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h3u ht1)) ht2)
    ).trans_eq (by ring)

private lemma abs_chartHessianDir_sub_le' {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    {r δ2 δ3 C2Φ : ℝ} (hr_lt : r < c.R)
    (hd2 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 2 u₁ x - iteratedFDeriv ℝ 2 u₂ x‖ ≤ δ2)
    (hd3 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 3 u₁ x - iteratedFDeriv ℝ 3 u₂ x‖ ≤ δ3)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (q i j : Fin (m + 1)) :
    |chartHessianDir u₁ c.Φ y (EuclideanSpace.single q 1) i j -
      chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) i j| ≤
      δ3 * c.L ^ 3 + 2 * (δ2 * C2Φ * c.L) := by
  have hyΩ : c.Φ y ∈ Ω :=
    (c.mem_Ω_iff y (ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1)).2 (mem_halfBall.1 hy).2
  have hsub : chartHessianDir u₁ c.Φ y (EuclideanSpace.single q 1) i j -
      chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) i j =
      chartHessianDir (u₁ - u₂) c.Φ y (EuclideanSpace.single q 1) i j := by
    simp only [chartHessianDir_def]
    rw [fderiv3_sub_on_open hΩ_open hu₁ hu₂ hyΩ,
      fderiv2_sub_on_open hΩ_open (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) hyΩ]
    simp only [sub_apply]; ring
  rw [hsub]
  refine abs_chartHessianDir_le' c (fun x hx ↦ ?_) (fun x hx ↦ ?_) hΦ2 hr_lt hy q i j
  · rw [iteratedFDeriv_sub_apply ((hu₁.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))
      ((hu₂.of_le (by norm_num)).contDiffAt (hΩ_open.mem_nhds hx))]
    exact hd2 x hx
  · rw [iteratedFDeriv_sub_apply (hu₁.contDiffAt (hΩ_open.mem_nhds hx))
      (hu₂.contDiffAt (hΩ_open.mem_nhds hx))]
    exact hd3 x hx

private lemma abs_snd_partial_one_comp_le' {m : ℕ} {k : WithTop ℕ∞} (hk : (3 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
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
    (c.contDiffOn_Φ.of_le hk).mono fun w hw ↦ (mem_halfBall.1 hw).1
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
    have h2_cd : ContDiffAt ℝ 1 (iteratedFDeriv ℝ 2 (h ∘ c.Φ)) y :=
      (show ContDiffAt ℝ ((1 : ℕ) + 2 : ℕ) (h ∘ c.Φ) y by
        simpa using hcomp.contDiffAt (hS_open.mem_nhds hy)).iteratedFDeriv_right (m := 1) le_rfl
    let ev2 := ContinuousMultilinearMap.apply ℝ
      (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin (m + 1))) ℝ
      ![EuclideanSpace.single i 1, EuclideanSpace.single j 1]
    have hfd0 : HasFDerivAt (ev2 ∘ iteratedFDeriv ℝ 2 (h ∘ c.Φ))
        (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (h ∘ c.Φ)) y))
        (y + (0 : ℝ) • EuclideanSpace.single p 1) := by
      rw [zero_smul, add_zero]
      exact ev2.hasFDerivAt.comp y (h2_cd.differentiableAt one_ne_zero).hasFDerivAt
    have hγ : HasDerivAt (fun t : ℝ ↦ y + t • EuclideanSpace.single p (1 : ℝ))
        (EuclideanSpace.single p 1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single p (1 : ℝ))).const_add y
    refine ((hfd0.comp_hasDerivAt 0 hγ).congr_deriv ?_).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
    rw [iteratedFDeriv_succ_apply_left]
    change (ev2.comp (fderiv ℝ (iteratedFDeriv ℝ 2 (h ∘ c.Φ)) y))
      (EuclideanSpace.single p 1) = _
    simp [ev2, show Fin.tail ![EuclideanSpace.single p (1 : ℝ),
        EuclideanSpace.single i 1, EuclideanSpace.single j 1] =
      ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1] from rfl]
  rw [hid.unique hid', ← Real.norm_eq_abs]
  simpa [Fin.prod_univ_three, PiLp.norm_single] using (iteratedFDeriv ℝ 3 (h ∘ c.Φ) y).le_opNorm
    ![EuclideanSpace.single p (1 : ℝ), EuclideanSpace.single i 1, EuclideanSpace.single j 1]

private lemma abs_snd_partial_two_comp_le' {m : ℕ} {k : WithTop ℕ∞} (hk : (4 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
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
    (c.contDiffOn_Φ.of_le hk).mono fun w hw ↦ (mem_halfBall.1 hw).1
  have hcomp : ContDiffOn ℝ 4 (h ∘ c.Φ) S := hh.comp hΦ4 hmaps
  rw [← iteratedFDeriv_four_eval_eq_snd_partial hS_open hcomp hy p q j i, ← Real.norm_eq_abs]
  simpa [Fin.prod_univ_four, PiLp.norm_single] using (iteratedFDeriv ℝ 4 (h ∘ c.Φ) y).le_opNorm
    ![EuclideanSpace.single i (1 : ℝ), EuclideanSpace.single j 1,
      EuclideanSpace.single q 1, EuclideanSpace.single p 1]

private lemma norm_iteratedFDeriv_comp_chart_k_le {m : ℕ} {k₀ : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k₀ Ω x₀)
    {r C2Φ C3Φ C4Φ : ℝ} (hr_lt : r < c.R)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {h : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {k : ℕ} (hk : k ≤ 4) (hk₀ : (k : WithTop ℕ∞) ≤ k₀)
    (hh : ContDiffOn ℝ k h Ω) {M : ℝ} (hh_bnd : ∀ j ≤ k, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j h x‖ ≤ M)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) :
    ‖iteratedFDeriv ℝ k (h ∘ c.Φ) y‖ ≤
      (max c.L (max C2Φ (max C3Φ C4Φ))) ^ k * (Fintype.card (OrderedFinpartition k) : ℝ) * M := by
  let BΦ := max c.L (max C2Φ (max C3Φ C4Φ))
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (mem_halfBall.1 hy).1
  have hyΩ : c.Φ y ∈ Ω := (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2
  have hh_at : ContDiffAt ℝ k h (c.Φ y) := hh.contDiffAt (hΩ_open.mem_nhds hyΩ)
  have hΦ_at : ContDiffAt ℝ k c.Φ y :=
    (c.contDiffOn_Φ.of_le hk₀).contDiffAt (isOpen_ball.mem_nhds hy_ball)
  have h1B : 1 ≤ BΦ := c.one_le_L_and_L'.1.trans (le_max_left _ _)
  have hB : ∀ j, 1 ≤ j → j ≤ k → ‖iteratedFDeriv ℝ j c.Φ y‖ ≤ BΦ := fun j _ hjk ↦ by
    have hj4 : j ≤ 4 := hjk.trans hk
    interval_cases j
    · rw [norm_iteratedFDeriv_one]
      exact (c.norm_fderiv_Φ_le y hy_ball).trans (le_max_left _ _)
    · simp only [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_zero]
      exact (hΦ2 y hy_cb).trans ((le_max_left _ _).trans (le_max_right _ _))
    · simp only [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_zero]
      exact (hΦ3 y hy_cb).trans
        (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · simp only [← norm_iteratedFDeriv_fderiv (𝕜 := ℝ), norm_iteratedFDeriv_zero]
      exact (hΦ4 y hy_cb).trans
        (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have hM : 0 ≤ M := (norm_nonneg _).trans (hh_bnd 0 (Nat.zero_le k) _ hyΩ)
  rw [iteratedFDeriv_comp hh_at hΦ_at le_rfl]
  simp only [FormalMultilinearSeries.taylorComp,
    FormalMultilinearSeries.compAlongOrderedFinpartition, ftaylorSeries]
  calc ‖∑ p : OrderedFinpartition k,
          p.compAlongOrderedFinpartition (iteratedFDeriv ℝ p.length h (c.Φ y))
            (fun a ↦ iteratedFDeriv ℝ (p.partSize a) c.Φ y)‖
      ≤ ∑ p : OrderedFinpartition k,
          ‖p.compAlongOrderedFinpartition (iteratedFDeriv ℝ p.length h (c.Φ y))
            (fun a ↦ iteratedFDeriv ℝ (p.partSize a) c.Φ y)‖ := norm_sum_le _ _
    _ ≤ ∑ p : OrderedFinpartition k,
          ‖iteratedFDeriv ℝ p.length h (c.Φ y)‖ *
            ∏ a : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize a) c.Φ y‖ := by
        gcongr with p; exact p.norm_compAlongOrderedFinpartition_le _ _
    _ ≤ ∑ _p : OrderedFinpartition k, M * BΦ ^ k := by
        refine Finset.sum_le_sum fun p _ ↦ mul_le_mul (hh_bnd p.length p.length_le _ hyΩ) ?_
          (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) hM
        calc ∏ a : Fin p.length, ‖iteratedFDeriv ℝ (p.partSize a) c.Φ y‖
            ≤ ∏ _a : Fin p.length, BΦ := by
              gcongr with a; exact hB _ (p.partSize_pos a) (p.partSize_le a)
          _ = BΦ ^ p.length := by simp
          _ ≤ BΦ ^ k := pow_le_pow_right₀ h1B p.length_le
    _ = BΦ ^ k * (Fintype.card (OrderedFinpartition k) : ℝ) * M := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private lemma halfBall_mem_chart_data {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r : ℝ} (hr_lt : r < c.R)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) :
    y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R ∧
      y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r ∧ c.Φ y ∈ Ω :=
  let hy_ball := ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1
  ⟨hy_ball, ball_subset_closedBall (mem_halfBall.1 hy).1,
    (c.mem_Ω_iff y hy_ball).2 (mem_halfBall.1 hy).2⟩

private lemma abs_inv_sub_inv_le {a b c_g δ : ℝ} (hc_g : 0 < c_g) (hδ : 0 ≤ δ)
    (ha : c_g ≤ a) (hb : c_g ≤ b) (hd : |a - b| ≤ δ) :
    |a⁻¹ - b⁻¹| ≤ c_g⁻¹ ^ 2 * δ := by
  have hap : 0 < a := hc_g.trans_le ha
  have hbp : 0 < b := hc_g.trans_le hb
  rw [show a⁻¹ - b⁻¹ = (b - a) / (a * b) by field_simp [hap.ne', hbp.ne'],
    abs_div, abs_of_pos (mul_pos hap hbp), div_eq_mul_inv, abs_sub_comm]
  exact (mul_le_mul hd (inv_anti₀ (mul_pos hc_g hc_g) (mul_le_mul ha hb hc_g.le hap.le))
    (inv_nonneg.2 (mul_pos hap hbp).le) hδ).trans_eq (by ring)

/-- Pointwise uniform bound for `twiceDt1 c.Φ g y p q` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_twiceDt1_le {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))}
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {r c_g Mg1 C2Φ : ℝ}
    (hc_g : 0 < c_g) (hr_lt : r < c.R)
    (hg_lo : ∀ x ∈ Ω, c_g ≤ g x)
    (hg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    |twiceDt1 c.Φ g y p q| ≤ c_g⁻¹ ^ 2 * (Mg1 * c.L) ^ 2 + c_g⁻¹ * (Mg1 * C2Φ) := by
  obtain ⟨hy_ball, hy_cb, hyΩ⟩ := halfBall_mem_chart_data c hr_lt hy
  have hginv : |(g (c.Φ y))⁻¹| ≤ c_g⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (hc_g.trans_le (hg_lo _ hyΩ)))]
    exact inv_anti₀ hc_g (hg_lo _ hyΩ)
  have hgp := abs_fderiv1_le (hg1 _ hyΩ) (norm_fderiv_single_Φ_le' c hy_ball p)
  have hgq := abs_fderiv1_le (hg1 _ hyΩ) (norm_fderiv_single_Φ_le' c hy_ball q)
  have hgqp := abs_fderiv1_le (hg1 _ hyΩ) (norm_d2Φ_single_le c hΦ2 hy_cb q p)
  have hMg1L : 0 ≤ Mg1 * c.L := (abs_nonneg _).trans hgp
  rw [twiceDt1_def]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_mul, abs_neg, abs_pow]
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hginv 2
    exact (mul_le_mul (mul_le_mul hpow hgq (abs_nonneg _) (by positivity)) hgp
      (abs_nonneg _) (mul_nonneg (by positivity) hMg1L)).trans_eq (by ring)
  · rw [abs_mul]
    exact mul_le_mul hginv hgqp (abs_nonneg _) (inv_nonneg.2 hc_g.le)

/-- Pointwise difference bound for `twiceDt1` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_twiceDt1_sub_le {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hg₁_cd : ContDiffOn ℝ 1 g₁ Ω) (hg₂_cd : ContDiffOn ℝ 1 g₂ Ω)
    {r c_g Mg1 C2Φ δg0 δg1 : ℝ}
    (hc_g : 0 < c_g) (hMg1 : 0 ≤ Mg1) (hC2Φ : 0 ≤ C2Φ)
    (hδg0 : 0 ≤ δg0) (hδg1 : 0 ≤ δg1) (hr_lt : r < c.R)
    (hg₁_lo : ∀ x ∈ Ω, c_g ≤ g₁ x) (hg₂_lo : ∀ x ∈ Ω, c_g ≤ g₂ x)
    (hg₁_1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1)
    (hg₂_1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1)
    (hdg0 : ∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0)
    (hdg1 : ∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    |twiceDt1 c.Φ g₁ y p q - twiceDt1 c.Φ g₂ y p q| ≤
      (2 * c_g⁻¹ ^ 3 * (Mg1 * c.L) ^ 2 + c_g⁻¹ ^ 2 * Mg1 * C2Φ) * δg0 +
        (2 * c_g⁻¹ ^ 2 * Mg1 * c.L ^ 2 + c_g⁻¹ * C2Φ) * δg1 := by
  obtain ⟨hy_ball, hy_cb, hyΩ⟩ := halfBall_mem_chart_data c hr_lt hy
  have hL : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hinv1 : |(g₁ (c.Φ y))⁻¹| ≤ c_g⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (hc_g.trans_le (hg₁_lo _ hyΩ)))]; exact inv_anti₀ hc_g (hg₁_lo _ hyΩ)
  have hinv2 : |(g₂ (c.Φ y))⁻¹| ≤ c_g⁻¹ := by
    rw [abs_of_pos (inv_pos.2 (hc_g.trans_le (hg₂_lo _ hyΩ)))]; exact inv_anti₀ hc_g (hg₂_lo _ hyΩ)
  have hinv_diff := abs_inv_sub_inv_le hc_g hδg0 (hg₁_lo _ hyΩ) (hg₂_lo _ hyΩ) (hdg0 _ hyΩ)
  have hinv2_diff : |-(g₁ (c.Φ y))⁻¹ ^ 2 - -(g₂ (c.Φ y))⁻¹ ^ 2| ≤ 2 * c_g⁻¹ ^ 3 * δg0 := by
    rw [show -(g₁ (c.Φ y))⁻¹ ^ 2 - -(g₂ (c.Φ y))⁻¹ ^ 2 =
        -((g₁ (c.Φ y))⁻¹ - (g₂ (c.Φ y))⁻¹) * ((g₁ (c.Φ y))⁻¹ + (g₂ (c.Φ y))⁻¹) by ring,
      abs_mul, abs_neg]
    have hsum : |(g₁ (c.Φ y))⁻¹ + (g₂ (c.Φ y))⁻¹| ≤ 2 * c_g⁻¹ :=
      ((abs_add_le _ _).trans (add_le_add hinv1 hinv2)).trans_eq (by ring)
    exact (mul_le_mul hinv_diff hsum (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hdg_v : ∀ v : EuclideanSpace ℝ (Fin (m + 1)), ∀ A : ℝ, 0 ≤ A → ‖v‖ ≤ A →
      |fderiv ℝ g₁ (c.Φ y) v - fderiv ℝ g₂ (c.Φ y) v| ≤ δg1 * A := fun v A _ hv ↦ by
    have hsub : fderiv ℝ g₁ (c.Φ y) v - fderiv ℝ g₂ (c.Φ y) v =
        fderiv ℝ (g₁ - g₂) (c.Φ y) v := by
      rw [← sub_apply, fderiv_sub_on_open hΩ_open hg₁_cd hg₂_cd hyΩ]
    rw [hsub, ← Real.norm_eq_abs]
    have h1 := (fderiv ℝ (g₁ - g₂) (c.Φ y)).le_opNorm v
    rw [norm_fderiv1_eq, iteratedFDeriv_sub_apply (hg₁_cd.contDiffAt (hΩ_open.mem_nhds hyΩ))
      (hg₂_cd.contDiffAt (hΩ_open.mem_nhds hyΩ))] at h1
    exact h1.trans (mul_le_mul (hdg1 _ hyΩ) hv (norm_nonneg _) hδg1)
  have hd1 := abs_mul3_sub_le (show 0 ≤ c_g⁻¹ ^ 2 by positivity)
    (mul_nonneg hMg1 hL) (mul_nonneg hMg1 hL)
    (by rw [abs_neg, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hinv2 2)
    (abs_fderiv1_le (hg₁_1 _ hyΩ) (norm_fderiv_single_Φ_le' c hy_ball q))
    (abs_fderiv1_le (hg₂_1 _ hyΩ) (norm_fderiv_single_Φ_le' c hy_ball q))
    (abs_fderiv1_le (hg₁_1 _ hyΩ) (norm_fderiv_single_Φ_le' c hy_ball p))
    hinv2_diff (hdg_v _ c.L hL (norm_fderiv_single_Φ_le' c hy_ball q))
    (hdg_v _ c.L hL (norm_fderiv_single_Φ_le' c hy_ball p))
  have hd2 := abs_mul2_sub_le (inv_nonneg.2 hc_g.le) (mul_nonneg hMg1 hC2Φ)
    hinv2 (abs_fderiv1_le (hg₁_1 _ hyΩ) (norm_d2Φ_single_le c hΦ2 hy_cb q p))
    hinv_diff (hdg_v _ C2Φ hC2Φ (norm_d2Φ_single_le c hΦ2 hy_cb q p))
  rw [twiceDt1_def, twiceDt1_def, show ∀ a₁ b₁ a₂ b₂ : ℝ, (a₁ + b₁) - (a₂ + b₂) =
    (a₁ - a₂) + (b₁ - b₂) from fun _ _ _ _ ↦ by ring]
  exact ((abs_add_le _ _).trans (add_le_add hd1 hd2)).trans_eq (by ring)

/-- Pointwise uniform bound for `twiceDt2 c.Φ y p q` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_twiceDt2_le {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {r C2Φ C3Φ : ℝ}
    (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ) (hr_lt : r < c.R)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    let CJ : ℝ := c.c₀⁻¹ * ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1))
    |twiceDt2 c.Φ y p q| ≤
      2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2 * CJ ^ 2 * C2Φ ^ 2 + CJ * C3Φ) := by
  intro CJ
  have hy_ball : y ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 1))) c.R :=
    ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1
  have hy_cb : y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r :=
    ball_subset_closedBall (mem_halfBall.1 hy).1
  have hL : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hCJ : 0 ≤ CJ := mul_nonneg (inv_nonneg.2 c.c₀_pos.le) (by positivity)
  have hJinv : ∀ a b, |(jacMat c.Φ y)⁻¹ a b| ≤ CJ := fun a b ↦ jacMat_inv_entry_le' c hy_ball a b
  have hJ2 : ∀ v a b, |fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single v 1)
      (EuclideanSpace.single b 1) a| ≤ C2Φ := fun v a b ↦ by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (fderiv ℝ (fderiv ℝ c.Φ) y
      (EuclideanSpace.single v 1) (EuclideanSpace.single b 1)) a).trans
      (norm_d2Φ_single_le c hΦ2 hy_cb v b)
  have hJ3 : ∀ a b, |fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single q 1)
      (EuclideanSpace.single p 1) (EuclideanSpace.single b 1) a| ≤ C3Φ := fun a b ↦ by
    simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)
      (EuclideanSpace.single b 1)) a).trans (norm_d3Φ_single_le c hΦ3 hy_cb q p b)
  let M2q : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun a b ↦
    fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1) (EuclideanSpace.single b 1) a
  let M2p : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun a b ↦
    fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single p 1) (EuclideanSpace.single b 1) a
  let M3 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.of fun a b ↦
    fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single q 1)
      (EuclideanSpace.single p 1) (EuclideanSpace.single b 1) a
  rw [twiceDt2_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_assoc (2 : ℝ)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (by norm_num)
  have hN' : ∀ a b, |(-(jacMat c.Φ y)⁻¹ * M2q * (jacMat c.Φ y)⁻¹) a b| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * CJ ^ 2 * C2Φ := fun a b ↦
    (abs_neg_mat3_le (jacMat c.Φ y)⁻¹ M2q (jacMat c.Φ y)⁻¹ hCJ hC2Φ hCJ hJinv
      (hJ2 q) hJinv a b).trans_eq (by ring)
  calc ∑ i : Fin (m + 1), |((-(jacMat c.Φ y)⁻¹ * M2q * (jacMat c.Φ y)⁻¹) * M2p +
          (jacMat c.Φ y)⁻¹ * M3) i i|
      ≤ ∑ _i : Fin (m + 1), ((m + 1 : ℕ) : ℝ) *
          ((((m + 1 : ℕ) : ℝ) ^ 2 * CJ ^ 2 * C2Φ) * C2Φ + CJ * C3Φ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [Matrix.add_apply]
        have ht1 := abs_mat2_le _ M2p
          (show 0 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * CJ ^ 2 * C2Φ by positivity)
          hC2Φ hN' (hJ2 p) i i
        have ht2 := abs_mat2_le (jacMat c.Φ y)⁻¹ M3 hCJ hC3Φ hJinv hJ3 i i
        exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
    _ = ((m + 1 : ℕ) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2 * CJ ^ 2 * C2Φ ^ 2 + CJ * C3Φ) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Common inverse-Hessian and `N'` entry bounds for `twiceDt3`, `twiceDt4`, `twiceLhsExtra`. -/
private lemma chart_Nprime_entry_bound {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hu : ContDiffOn ℝ 3 u Ω)
    {r lam_H Lam_H Mu C2Φ : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hC2Φ : 0 ≤ C2Φ)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hu_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ Mu)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * (Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L))
    y ∈ halfBall 0 0 c.R ∧ 0 ≤ c.L ∧ 0 ≤ B ∧ 0 ≤ CN ∧
      (∀ i j, |(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ i j| ≤ B) ∧
      (∀ i j, |(-(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ *
        chartHessianDir u c.Φ y (EuclideanSpace.single q 1) *
        (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹) i j| ≤ CN) := by
  intro B CN
  have hy_R : y ∈ halfBall 0 0 c.R :=
    mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1, (mem_halfBall.1 hy).2⟩
  have hMinv := (chartHessian_inv_bounds' hk hΩ_open c (hu.of_le (by norm_num))
    hlam hLam hH_ell hy_R).1
  have hdir : ∀ i j, |chartHessianDir u c.Φ y (EuclideanSpace.single q 1) i j| ≤
      Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L) := fun i j ↦
    abs_chartHessianDir_le' c (hu_bnd 2 (by norm_num)) (hu_bnd 3 le_rfl) hΦ2 hr_lt hy q i j
  have hL : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hB_nn : 0 ≤ B := div_nonneg (sq_nonneg _) hlam.le
  have hCdir_nn : 0 ≤ Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L) := by positivity
  have hCN_nn : 0 ≤ CN := by
    dsimp only [CN]; exact mul_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hCdir_nn
  have hN' : ∀ i j, |(-(chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹ *
      chartHessianDir u c.Φ y (EuclideanSpace.single q 1) *
      (chartHessian (mongeAmpereHessian u) c.Φ y)⁻¹) i j| ≤ CN := fun i j ↦
    (abs_neg_mat3_le _ _ _ hB_nn hCdir_nn hB_nn hMinv hdir hMinv i j).trans_eq (by ring)
  exact ⟨hy_R, hL, hB_nn, hCN_nn, hMinv, hN'⟩

private lemma abs_φ_comp_3_4_le {m : ℕ} {k : WithTop ℕ∞} (hk : (4 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ : ContDiffOn ℝ 4 φ Ω)
    {r Mφ C2Φ C3Φ C4Φ : ℝ} (hr_lt : r < c.R) (hMφ : 0 ≤ Mφ) (hL : 0 ≤ c.L)
    (hφ_bnd : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (hy_R : y ∈ halfBall 0 0 c.R)
    (p q : Fin (m + 1)) :
    let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
    0 ≤ BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * Mφ ∧
    0 ≤ BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * Mφ ∧
    (∀ i j, |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (φ ∘ c.Φ) z
      (EuclideanSpace.single p 1))) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * Mφ) ∧
    (∀ i j, |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ (φ ∘ c.Φ) w
      (EuclideanSpace.single p 1)) z (EuclideanSpace.single q 1))) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * Mφ) := by
  intro BΦ
  have hk3 : (3 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  have hBΦ : 0 ≤ BΦ := le_trans hL (le_max_left _ _)
  refine ⟨by positivity, by positivity, fun i j ↦ ?_, fun i j ↦ ?_⟩
  · exact (abs_snd_partial_one_comp_le' hk3 c (hφ.of_le (by norm_num)) hy_R p i j).trans
      (norm_iteratedFDeriv_comp_chart_k_le hΩ_open c hr_lt hΦ2 hΦ3 hΦ4 (k := 3) (by norm_num)
        hk3 (hφ.of_le (by norm_num)) (fun j hj ↦ hφ_bnd j (hj.trans (by norm_num))) hy)
  · exact (abs_snd_partial_two_comp_le' hk c hφ hy_R p q i j).trans
      (norm_iteratedFDeriv_comp_chart_k_le hΩ_open c hr_lt hΦ2 hΦ3 hΦ4 le_rfl hk hφ hφ_bnd hy)

/-- Pointwise uniform bound for `twiceDt3 c.Φ u φ y p q` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_twiceDt3_le {m : ℕ} {k : WithTop ℕ∞} (hk : (4 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hφ : ContDiffOn ℝ 4 φ Ω)
    {r lam_H Lam_H Mu Mφ C2Φ C3Φ C4Φ : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hC2Φ : 0 ≤ C2Φ)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hu_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ Mu)
    (hφ_bnd : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * (Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L))
    let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
    |twiceDt3 c.Φ u φ y p q| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * CN *
          (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * Mφ) +
        ((m + 1 : ℕ) : ℝ) ^ 2 * B *
          (BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * Mφ) := by
  intro B CN BΦ
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  obtain ⟨hy_R, hL, hB_nn, hCN_nn, hMinv, hN'⟩ :=
    chart_Nprime_entry_bound hk1 hΩ_open c hu hr_lt hlam hLam hMu hC2Φ hH_ell hu_bnd hΦ2 hy q
  obtain ⟨hφ3_nn, hφ4_nn, hφ3, hφ4⟩ :=
    abs_φ_comp_3_4_le hk hΩ_open c hφ hr_lt hMφ hL hφ_bnd hΦ2 hΦ3 hΦ4 hy hy_R p q
  rw [twiceDt3_def]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_sum2_mul_le _ _ hCN_nn hφ3_nn hN' hφ3)
    (abs_sum2_mul_le _ _ hB_nn hφ4_nn hMinv hφ4))

/-- Common difference bounds for `M⁻¹` and `N'` entries across `sub_le` lemmas. -/
private lemma chart_Nprime_sub_entry_bound {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    {r lam_H Lam_H Mu C2Φ δu : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hC2Φ : 0 ≤ C2Φ) (hδu : 0 ≤ δu)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hu₁_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ Mu)
    (hu₂_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₂ x‖ ≤ Mu)
    (hdu : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖ ≤ δu)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let dB : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * c.L ^ 2 * δu
    let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * (Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L))
    let dN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 *
      (2 * B * (Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L)) * dB +
        B ^ 2 * (δu * c.L ^ 3 + 2 * (δu * C2Φ * c.L)))
    y ∈ halfBall 0 0 c.R ∧ 0 ≤ c.L ∧ 0 ≤ B ∧ 0 ≤ dB ∧ 0 ≤ CN ∧ 0 ≤ dN ∧
      (∀ i j, |(chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j| ≤ B) ∧
      (∀ i j, |(chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j -
        (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j| ≤ dB) ∧
      (∀ i j, |(-(chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ *
        chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) *
        (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹) i j| ≤ CN) ∧
      (∀ i j, |(-(chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ *
        chartHessianDir u₁ c.Φ y (EuclideanSpace.single q 1) *
        (chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹) i j -
        (-(chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ *
        chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) *
        (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹) i j| ≤ dN) := by
  intro B dB CN dN
  set Cdir : ℝ := Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L)
  set ddir : ℝ := δu * c.L ^ 3 + 2 * (δu * C2Φ * c.L)
  have hy_R : y ∈ halfBall 0 0 c.R :=
    mem_halfBall.2 ⟨ball_subset_ball hr_lt.le (mem_halfBall.1 hy).1, (mem_halfBall.1 hy).2⟩
  have hM1 := (chartHessian_inv_bounds' hk hΩ_open c (hu₁.of_le (by norm_num)) hlam hLam hH₁ hy_R).1
  have hM2 := (chartHessian_inv_bounds' hk hΩ_open c (hu₂.of_le (by norm_num)) hlam hLam hH₂ hy_R).1
  have hMd : ∀ i j, |(chartHessian (mongeAmpereHessian u₁) c.Φ y)⁻¹ i j -
      (chartHessian (mongeAmpereHessian u₂) c.Φ y)⁻¹ i j| ≤ dB := fun i j ↦
    chartHessian_inv_sub_entry_le' hk hΩ_open c (hu₁.of_le (by norm_num))
      (hu₂.of_le (by norm_num)) hlam hLam hδu hH₁ hH₂ (hdu 2 (by norm_num)) hy_R i j
  have hD1 : ∀ i j, |chartHessianDir u₁ c.Φ y (EuclideanSpace.single q 1) i j| ≤ Cdir := fun i j ↦
    abs_chartHessianDir_le' c (hu₁_bnd 2 (by norm_num)) (hu₁_bnd 3 le_rfl) hΦ2 hr_lt hy q i j
  have hD2 : ∀ i j, |chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) i j| ≤ Cdir := fun i j ↦
    abs_chartHessianDir_le' c (hu₂_bnd 2 (by norm_num)) (hu₂_bnd 3 le_rfl) hΦ2 hr_lt hy q i j
  have hDd : ∀ i j, |chartHessianDir u₁ c.Φ y (EuclideanSpace.single q 1) i j -
      chartHessianDir u₂ c.Φ y (EuclideanSpace.single q 1) i j| ≤ ddir := fun i j ↦
    abs_chartHessianDir_sub_le' hΩ_open c hu₁ hu₂ hr_lt
      (hdu 2 (by norm_num)) (hdu 3 le_rfl) hΦ2 hy q i j
  have hL : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hB_nn : 0 ≤ B := div_nonneg (sq_nonneg _) hlam.le
  have hdB_nn : 0 ≤ dB := by dsimp only [dB]; positivity
  have hCdir_nn : 0 ≤ Cdir := by dsimp only [Cdir]; positivity
  have hddir_nn : 0 ≤ ddir := by dsimp only [ddir]; positivity
  refine ⟨hy_R, hL, hB_nn, hdB_nn, by dsimp only [CN]; positivity, by dsimp only [dN]; positivity,
    hM2, hMd, fun i j ↦ (abs_neg_mat3_le _ _ _ hB_nn hCdir_nn hB_nn hM2 hD2 hM2 i j).trans_eq
      (by ring),
    fun i j ↦ abs_neg_mat3_sub_le _ _ _ _ hB_nn hCdir_nn hdB_nn hddir_nn
      hM1 hM2 hD1 hD2 hMd hDd i j⟩

/-- Pointwise difference bound for `twiceDt3` (`u₁, u₂` with fixed `φ`) on `halfBall 0 0 r`. -/
theorem abs_twiceDt3_sub_le {m : ℕ} {k : WithTop ℕ∞} (hk : (4 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u₁ u₂ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω) (hφ : ContDiffOn ℝ 4 φ Ω)
    {r lam_H Lam_H Mu Mφ C2Φ C3Φ C4Φ δu : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hC2Φ : 0 ≤ C2Φ) (hδu : 0 ≤ δu)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hu₁_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ Mu)
    (hu₂_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₂ x‖ ≤ Mu)
    (hdu : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖ ≤ δu)
    (hφ_bnd : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let dB : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * c.L ^ 2 * δu
    let Cdir : ℝ := Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L)
    let ddir : ℝ := δu * c.L ^ 3 + 2 * (δu * C2Φ * c.L)
    let dN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * B * Cdir * dB + B ^ 2 * ddir)
    let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
    |twiceDt3 c.Φ u₁ φ y p q - twiceDt3 c.Φ u₂ φ y p q| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * dN *
          (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * Mφ) +
        ((m + 1 : ℕ) : ℝ) ^ 2 * dB *
          (BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * Mφ) := by
  intro B dB Cdir ddir dN BΦ
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  obtain ⟨hy_R, hL, -, hdB_nn, -, hdN_nn, -, hMd, -, hNd⟩ :=
    chart_Nprime_sub_entry_bound hk1 hΩ_open c hu₁ hu₂ hr_lt hlam hLam hMu hC2Φ hδu
      hH₁ hH₂ hu₁_bnd hu₂_bnd hdu hΦ2 hy q
  obtain ⟨hφ3_nn, hφ4_nn, hφ3, hφ4⟩ :=
    abs_φ_comp_3_4_le hk hΩ_open c hφ hr_lt hMφ hL hφ_bnd hΦ2 hΦ3 hΦ4 hy hy_R p q
  rw [twiceDt3_def, twiceDt3_def, add_sub_add_comm]
  simp only [← Finset.sum_sub_distrib, ← sub_mul]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_sum2_mul_le _ _ hdN_nn hφ3_nn hNd hφ3)
    (abs_sum2_mul_le _ _ hdB_nn hφ4_nn hMd hφ4))

/-- Pointwise bound on the two `u`-dependent factors appearing inside `twiceDt4`. -/
private lemma abs_twiceDt4_factors_le {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {r Mu C2Φ C3Φ C4Φ : ℝ} (hr_lt : r < c.R)
    (hu_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ Mu)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q i j : Fin (m + 1)) :
    let ep := EuclideanSpace.single p (1 : ℝ)
    let eq_ := EuclideanSpace.single q (1 : ℝ)
    let ei := EuclideanSpace.single i (1 : ℝ)
    let ej := EuclideanSpace.single j (1 : ℝ)
    |fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep) (fderiv ℝ (fderiv ℝ c.Φ) y ei ej) +
        fderiv ℝ u (c.Φ y) (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep ei ej)| ≤
      Mu * (c.L * C2Φ + C3Φ) ∧
    |fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y) (fderiv ℝ c.Φ y eq_) (fderiv ℝ c.Φ y ep)
          (fderiv ℝ (fderiv ℝ c.Φ) y ei ej) +
        fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y eq_ ep)
          (fderiv ℝ (fderiv ℝ c.Φ) y ei ej) +
        fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y ep)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y eq_ ei ej) +
        fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y eq_)
          (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y ep ei ej) +
        fderiv ℝ u (c.Φ y) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y eq_ ep ei ej)| ≤
      Mu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ) := by
  obtain ⟨hy_ball, hy_cb, hyΩ⟩ := halfBall_mem_chart_data c hr_lt hy
  have h1 := abs_fderiv2_le (hu_bnd 2 (by norm_num) _ hyΩ)
    (norm_fderiv_single_Φ_le' c hy_ball p) (norm_d2Φ_single_le c hΦ2 hy_cb i j)
  have h2 := abs_fderiv1_le (hu_bnd 1 (by norm_num) _ hyΩ)
    (norm_d3Φ_single_le c hΦ3 hy_cb p i j)
  have k1 := abs_fderiv3_le (hu_bnd 3 le_rfl _ hyΩ) (norm_fderiv_single_Φ_le' c hy_ball q)
    (norm_fderiv_single_Φ_le' c hy_ball p) (norm_d2Φ_single_le c hΦ2 hy_cb i j)
  have k2 := abs_fderiv2_le (hu_bnd 2 (by norm_num) _ hyΩ)
    (norm_d2Φ_single_le c hΦ2 hy_cb q p) (norm_d2Φ_single_le c hΦ2 hy_cb i j)
  have k3 := abs_fderiv2_le (hu_bnd 2 (by norm_num) _ hyΩ)
    (norm_fderiv_single_Φ_le' c hy_ball p) (norm_d3Φ_single_le c hΦ3 hy_cb q i j)
  have k4 := abs_fderiv2_le (hu_bnd 2 (by norm_num) _ hyΩ)
    (norm_fderiv_single_Φ_le' c hy_ball q) (norm_d3Φ_single_le c hΦ3 hy_cb p i j)
  have k5 := abs_fderiv1_le (hu_bnd 1 (by norm_num) _ hyΩ)
    (norm_d4Φ_single_le c hΦ4 hy_cb q p i j)
  refine ⟨((abs_add_le _ _).trans (add_le_add h1 h2)).trans_eq (by ring), ?_⟩
  exact ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add k1 k2)) k3)) k4))
    k5)).trans_eq (by ring)

private lemma norm_iteratedFDeriv_sub_le_3 {m : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {f₁ f₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hf₁ : ContDiffOn ℝ 3 f₁ Ω) (hf₂ : ContDiffOn ℝ 3 f₂ Ω) {M : ℝ}
    (h : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j f₁ x - iteratedFDeriv ℝ j f₂ x‖ ≤ M) :
    ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j (f₁ - f₂) x‖ ≤ M := fun j hj x hx ↦ by
  rw [iteratedFDeriv_sub_apply
    ((hf₁.of_le (show (j : WithTop ℕ∞) ≤ 3 by exact_mod_cast hj)).contDiffAt (hΩ_open.mem_nhds hx))
    ((hf₂.of_le (show (j : WithTop ℕ∞) ≤ 3 by exact_mod_cast hj)).contDiffAt (hΩ_open.mem_nhds hx))]
  exact h j hj x hx

/-- Pointwise uniform bound for `twiceDt4 c.Φ u y p q` on `halfBall 0 0 r` (`r < c.R`). -/
theorem abs_twiceDt4_le {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω)
    {r lam_H Lam_H Mu C2Φ C3Φ C4Φ : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ) (hC4Φ : 0 ≤ C4Φ)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hu_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ Mu)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * (Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L))
    |twiceDt4 c.Φ u y p q| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * CN * (Mu * (c.L * C2Φ + C3Φ)) +
        ((m + 1 : ℕ) : ℝ) ^ 2 * B *
          (Mu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ)) := by
  intro B CN
  obtain ⟨-, hL, hB_nn, hCN_nn, hMinv, hN'⟩ :=
    chart_Nprime_entry_bound hk hΩ_open c hu hr_lt hlam hLam hMu hC2Φ hH_ell hu_bnd hΦ2 hy q
  have hF1_nn : 0 ≤ Mu * (c.L * C2Φ + C3Φ) := by positivity
  have hF2_nn : 0 ≤ Mu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ) := by positivity
  rw [twiceDt4_def]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_sum2_mul_le _ _ hCN_nn hF1_nn hN' fun i j ↦
      (abs_twiceDt4_factors_le c hr_lt hu_bnd hΦ2 hΦ3 hΦ4 hy p q i j).1)
    (abs_sum2_mul_le _ _ hB_nn hF2_nn hMinv fun i j ↦
      (abs_twiceDt4_factors_le c hr_lt hu_bnd hΦ2 hΦ3 hΦ4 hy p q i j).2))

/-- Pointwise difference bound for `twiceDt4` (`u₁, u₂`) on `halfBall 0 0 r`. -/
theorem abs_twiceDt4_sub_le {m : ℕ} {k : WithTop ℕ∞} (hk : (1 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u₁ u₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω)
    {r lam_H Lam_H Mu C2Φ C3Φ C4Φ δu : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hC2Φ : 0 ≤ C2Φ) (hC3Φ : 0 ≤ C3Φ) (hC4Φ : 0 ≤ C4Φ) (hδu : 0 ≤ δu)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hu₁_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ Mu)
    (hu₂_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₂ x‖ ≤ Mu)
    (hdu : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖ ≤ δu)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let dB : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * c.L ^ 2 * δu
    let Cdir : ℝ := Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L)
    let ddir : ℝ := δu * c.L ^ 3 + 2 * (δu * C2Φ * c.L)
    let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * Cdir
    let dN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * B * Cdir * dB + B ^ 2 * ddir)
    |twiceDt4 c.Φ u₁ y p q - twiceDt4 c.Φ u₂ y p q| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * (dN * (Mu * (c.L * C2Φ + C3Φ)) + CN * (δu * (c.L * C2Φ + C3Φ))) +
        ((m + 1 : ℕ) : ℝ) ^ 2 * (dB * (Mu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ)) +
          B * (δu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ))) := by
  intro B dB Cdir ddir CN dN
  obtain ⟨-, -, hyΩ⟩ := halfBall_mem_chart_data c hr_lt hy
  obtain ⟨-, hL, hB_nn, hdB_nn, hCN_nn, hdN_nn, hM2, hMd, hN2, hNd⟩ :=
    chart_Nprime_sub_entry_bound hk hΩ_open c hu₁ hu₂ hr_lt hlam hLam hMu hC2Φ hδu
      hH₁ hH₂ hu₁_bnd hu₂_bnd hdu hΦ2 hy q
  have hdu_bnd := norm_iteratedFDeriv_sub_le_3 hΩ_open hu₁ hu₂ hdu
  let F1 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (i j : Fin (m + 1)) : ℝ :=
    fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
      (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    fderiv ℝ u (c.Φ y) (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single p 1)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  let F2 (u : EuclideanSpace ℝ (Fin (m + 1)) → ℝ) (i j : Fin (m + 1)) : ℝ :=
    fderiv ℝ (fderiv ℝ (fderiv ℝ u)) (c.Φ y)
      (fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
      (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single q 1)
      (EuclideanSpace.single p 1)) (fderiv ℝ (fderiv ℝ c.Φ) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1)) +
    fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single q 1)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    fderiv ℝ (fderiv ℝ u) (c.Φ y) (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
      (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y (EuclideanSpace.single p 1)
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) +
    fderiv ℝ u (c.Φ y) (fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y
      (EuclideanSpace.single q 1) (EuclideanSpace.single p 1)
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1))
  have hF1_d : ∀ i j, |F1 u₁ i j - F1 u₂ i j| ≤ δu * (c.L * C2Φ + C3Φ) := fun i j ↦ by
    convert (abs_twiceDt4_factors_le c hr_lt hdu_bnd hΦ2 hΦ3 hΦ4 hy p q i j).1 using 2
    dsimp only [F1]
    rw [fderiv2_sub_on_open hΩ_open (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) hyΩ,
      fderiv_sub_on_open hΩ_open (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) hyΩ]
    simp only [sub_apply]; ring
  have hF2_d : ∀ i j, |F2 u₁ i j - F2 u₂ i j| ≤
      δu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ) := fun i j ↦ by
    convert (abs_twiceDt4_factors_le c hr_lt hdu_bnd hΦ2 hΦ3 hΦ4 hy p q i j).2 using 2
    dsimp only [F2]
    rw [fderiv3_sub_on_open hΩ_open hu₁ hu₂ hyΩ,
      fderiv2_sub_on_open hΩ_open (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) hyΩ,
      fderiv_sub_on_open hΩ_open (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num)) hyΩ]
    simp only [sub_apply]; ring
  rw [twiceDt4_def, twiceDt4_def, add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add
    (abs_sum2_mul_sub_le _ _ _ _ hCN_nn (by positivity) hdN_nn (by positivity) hN2
      (fun i j ↦ (abs_twiceDt4_factors_le c hr_lt hu₁_bnd hΦ2 hΦ3 hΦ4 hy p q i j).1) hNd hF1_d)
    (abs_sum2_mul_sub_le _ _ _ _ hB_nn (by positivity) hdB_nn (by positivity) hM2
      (fun i j ↦ (abs_twiceDt4_factors_le c hr_lt hu₁_bnd hΦ2 hΦ3 hΦ4 hy p q i j).2) hMd hF2_d))

/-- Pointwise uniform bound for `twiceLhsExtra c.Φ u φ y p q` on `halfBall 0 0 r`. -/
theorem abs_twiceLhsExtra_le {m : ℕ} {k : WithTop ℕ∞} (hk : (3 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu : ContDiffOn ℝ 3 u Ω) (hφ : ContDiffOn ℝ 3 φ Ω)
    {r lam_H Lam_H Mu Mφ C2Φ C3Φ C4Φ : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hC2Φ : 0 ≤ C2Φ)
    (hH_ell : UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H)
    (hu_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ Mu)
    (hφ_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * (Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L))
    let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
    |twiceLhsExtra c.Φ u φ y p q| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 * CN *
        (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ)) := by
  intro B CN BΦ
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  obtain ⟨hy_R, hL, -, hCN_nn, -, hN'⟩ :=
    chart_Nprime_entry_bound hk1 hΩ_open c hu hr_lt hlam hLam hMu hC2Φ hH_ell hu_bnd hΦ2 hy q
  have hBΦ : 0 ≤ BΦ := le_trans hL (le_max_left _ _)
  have hdiff_bnd := norm_iteratedFDeriv_sub_le_3 hΩ_open hu hφ fun j hj x hx ↦
    (norm_sub_le _ _).trans (add_le_add (hu_bnd j hj x hx) (hφ_bnd j hj x hx))
  have h3_comp : ∀ i j, |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      u (c.Φ w) - φ (c.Φ w)) z (EuclideanSpace.single p 1))) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ) := fun i j ↦
    (abs_snd_partial_one_comp_le' hk c (hu.sub hφ) hy_R p i j).trans
      (norm_iteratedFDeriv_comp_chart_k_le hΩ_open c hr_lt hΦ2 hΦ3 hΦ4 (by norm_num) hk
        (hu.sub hφ) hdiff_bnd hy)
  rw [twiceLhsExtra_def]
  exact abs_sum2_mul_le _ _ hCN_nn (by positivity) hN' h3_comp

/-- Pointwise difference bound for `twiceLhsExtra` (`u₁, u₂` with fixed `φ`) on `halfBall 0 0 r`. -/
theorem abs_twiceLhsExtra_sub_le {m : ℕ} {k : WithTop ℕ∞} (hk : (3 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {u₁ u₂ φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    (hu₁ : ContDiffOn ℝ 3 u₁ Ω) (hu₂ : ContDiffOn ℝ 3 u₂ Ω) (hφ : ContDiffOn ℝ 3 φ Ω)
    {r lam_H Lam_H Mu Mφ C2Φ C3Φ C4Φ δu : ℝ}
    (hr_lt : r < c.R) (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hC2Φ : 0 ≤ C2Φ) (hδu : 0 ≤ δu)
    (hH₁ : UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H)
    (hH₂ : UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H)
    (hu₁_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ Mu)
    (hu₂_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₂ x‖ ≤ Mu)
    (hdu : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖ ≤ δu)
    (hφ_bnd : ∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ)
    (hΦ2 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ c.Φ) y‖ ≤ C2Φ)
    (hΦ3 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ)) y‖ ≤ C3Φ)
    (hΦ4 : ∀ y ∈ closedBall (0 : EuclideanSpace ℝ (Fin (m + 1))) r,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ (fderiv ℝ c.Φ))) y‖ ≤ C4Φ)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) (p q : Fin (m + 1)) :
    let B : ℝ := c.L' ^ 2 / lam_H
    let dB : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * c.L ^ 2 * δu
    let Cdir : ℝ := Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L)
    let ddir : ℝ := δu * c.L ^ 3 + 2 * (δu * C2Φ * c.L)
    let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * Cdir
    let dN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * B * Cdir * dB + B ^ 2 * ddir)
    let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
    |twiceLhsExtra c.Φ u₁ φ y p q - twiceLhsExtra c.Φ u₂ φ y p q| ≤
      ((m + 1 : ℕ) : ℝ) ^ 2 *
        (dN * (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ)) +
          CN * (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * δu)) := by
  intro B dB Cdir ddir CN dN BΦ
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  let S := halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 c.R
  have hS_open : IsOpen S := isOpen_halfBall 0 0 c.R
  have hmaps : MapsTo c.Φ S Ω := fun w hw ↦
    (c.mem_Ω_iff w (mem_halfBall.1 hw).1).2 (mem_halfBall.1 hw).2
  have hΦ3_cd : ContDiffOn ℝ 3 c.Φ S :=
    (c.contDiffOn_Φ.of_le hk).mono fun w hw ↦ (mem_halfBall.1 hw).1
  obtain ⟨hy_R, hL, -, -, hCN_nn, hdN_nn, -, -, hN2, hNd⟩ :=
    chart_Nprime_sub_entry_bound hk1 hΩ_open c hu₁ hu₂ hr_lt hlam hLam hMu hC2Φ hδu
      hH₁ hH₂ hu₁_bnd hu₂_bnd hdu hΦ2 hy q
  have hBΦ : 0 ≤ BΦ := le_trans hL (le_max_left _ _)
  have hB3m_nn : 0 ≤ BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ) := by
    positivity
  have hB3d_nn : 0 ≤ BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * δu := by positivity
  have hdiff1_bnd := norm_iteratedFDeriv_sub_le_3 hΩ_open hu₁ hφ fun j hj x hx ↦
    (norm_sub_le _ _).trans (add_le_add (hu₁_bnd j hj x hx) (hφ_bnd j hj x hx))
  have hB1 : ∀ i j, |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      u₁ (c.Φ w) - φ (c.Φ w)) z (EuclideanSpace.single p 1))) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ) := fun i j ↦
    (abs_snd_partial_one_comp_le' hk c (hu₁.sub hφ) hy_R p i j).trans
      (norm_iteratedFDeriv_comp_chart_k_le hΩ_open c hr_lt hΦ2 hΦ3 hΦ4 (by norm_num) hk
        (hu₁.sub hφ) hdiff1_bnd hy)
  have hdu_bnd := norm_iteratedFDeriv_sub_le_3 hΩ_open hu₁ hu₂ hdu
  have hBd : ∀ i j, |fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      u₁ (c.Φ w) - φ (c.Φ w)) z (EuclideanSpace.single p 1))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦
      u₂ (c.Φ w) - φ (c.Φ w)) z (EuclideanSpace.single p 1))) y
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤
      BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * δu := fun i j ↦ by
    let f₁ := fun z ↦ fderiv ℝ ((u₁ - φ) ∘ c.Φ) z (EuclideanSpace.single p 1)
    let f₂ := fun z ↦ fderiv ℝ ((u₂ - φ) ∘ c.Φ) z (EuclideanSpace.single p 1)
    have hsub1 : ContDiffOn ℝ 2 ((u₁ - φ) ∘ c.Φ) S :=
      ((hu₁.sub hφ).comp hΦ3_cd hmaps).of_le (by norm_num)
    have hsub2 : ContDiffOn ℝ 2 ((u₂ - φ) ∘ c.Φ) S :=
      ((hu₂.sub hφ).comp hΦ3_cd hmaps).of_le (by norm_num)
    have hf₁_cd : ContDiffOn ℝ 2 f₁ S :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp_contDiffOn
        (((hu₁.sub hφ).comp hΦ3_cd hmaps).fderiv_of_isOpen (m := 2) hS_open (by norm_num))
    have hf₂_cd : ContDiffOn ℝ 2 f₂ S :=
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single p (1 : ℝ))).contDiff.comp_contDiffOn
        (((hu₂.sub hφ).comp hΦ3_cd hmaps).fderiv_of_isOpen (m := 2) hS_open (by norm_num))
    have hfd_sub : f₁ - f₂ =ᶠ[𝓝 y]
        fun z ↦ fderiv ℝ ((u₁ - u₂) ∘ c.Φ) z (EuclideanSpace.single p 1) := by
      filter_upwards [hS_open.mem_nhds hy_R] with z hz
      have hdiff_sub : ((u₁ - φ) ∘ c.Φ) - ((u₂ - φ) ∘ c.Φ) = (u₁ - u₂) ∘ c.Φ := by
        ext w; simp [Pi.sub_apply]
      dsimp only [Pi.sub_apply, f₁, f₂]
      rw [← sub_apply, ← fderiv_sub_on_open hS_open (hsub1.of_le (by norm_num))
        (hsub2.of_le (by norm_num)) hz, hdiff_sub]
    have hsub_eq : fderiv ℝ (fderiv ℝ f₁) y (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1) -
        fderiv ℝ (fderiv ℝ f₂) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) =
        fderiv ℝ (fderiv ℝ (fun z ↦ fderiv ℝ ((u₁ - u₂) ∘ c.Φ) z (EuclideanSpace.single p 1))) y
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) := by
      rw [← sub_apply, ← sub_apply, ← fderiv2_sub_on_open hS_open hf₁_cd hf₂_cd hy_R,
        hfd_sub.fderiv.fderiv_eq]
    change |fderiv ℝ (fderiv ℝ f₁) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) -
      fderiv ℝ (fderiv ℝ f₂) y (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)| ≤ _
    rw [hsub_eq]
    exact (abs_snd_partial_one_comp_le' hk c (hu₁.sub hu₂) hy_R p i j).trans
      (norm_iteratedFDeriv_comp_chart_k_le hΩ_open c hr_lt hΦ2 hΦ3 hΦ4 (by norm_num) hk
        (hu₁.sub hu₂) hdu_bnd hy)
  rw [twiceLhsExtra_def, twiceLhsExtra_def]
  exact abs_sum2_mul_sub_le _ _ _ _ hCN_nn hB3m_nn hdN_nn hB3d_nn hN2 hB1 hNd hBd

end PointwiseBounds

section LpRhsBounds

private def chartCast5 {m : ℕ} {k : WithTop ℕ∞} (hk : (5 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) : GraphBoundaryChart m 5 Ω x₀ :=
  { c with contDiffOn_Φ := c.contDiffOn_Φ.of_le hk, contDiffOn_Ψ := c.contDiffOn_Ψ.of_le hk }

private lemma halfBallOpen_data {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {s : ℝ≥0∞} {r : ℝ} (hr_lt : r < c.R) :
    let H := (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))
    H ⊆ halfBall 0 0 c.R ∧ H ⊆ ball 0 c.R ∧ MapsTo c.Φ H Ω ∧
      (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ ≠ ⊤ ∧
      (ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal ≠ ⊤ := by
  have hsub : (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ halfBall 0 0 c.R :=
    fun y hy ↦ mem_halfBall.2
      ⟨ball_subset_ball hr_lt.le (mem_halfBallOpen.1 hy).1, (mem_halfBallOpen.1 hy).2⟩
  have hball : (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆ ball 0 c.R :=
    fun y hy ↦ (mem_halfBall.1 (hsub hy)).1
  exact ⟨hsub, hball, fun y hy ↦ (c.mem_Ω_iff y (hball hy)).2 (mem_halfBallOpen.1 hy).2,
    ENNReal.rpow_ne_top_of_nonneg (by positivity) measure_ball_lt_top.ne,
    ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg
      (ENNReal.inv_ne_top.2 (ENNReal.ofReal_pos.2 c.c₀_pos).ne')⟩

private lemma abs_inv_le_of_halfBall {m : ℕ} {k : WithTop ℕ∞}
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} {x₀ : EuclideanSpace ℝ (Fin (m + 1))}
    (c : GraphBoundaryChart m k Ω x₀) {g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ}
    {r c_g : ℝ} (hc_g : 0 < c_g) (hr_lt : r < c.R) (hg_lo : ∀ x ∈ Ω, c_g ≤ g x)
    {y : EuclideanSpace ℝ (Fin (m + 1))} (hy : y ∈ halfBall 0 0 r) :
    |(g (c.Φ y))⁻¹| ≤ c_g⁻¹ := by
  have hyΩ := (halfBall_mem_chart_data c hr_lt hy).2.2
  rw [abs_of_pos (inv_pos.2 (hc_g.trans_le (hg_lo _ hyΩ)))]
  exact inv_anti₀ hc_g (hg_lo _ hyΩ)

/-- Existence of a uniform `L^s(halfBallOpen m r)` bound on `tangentialTwiceFullRhs`
(`0 < r < c.R`). -/
theorem exists_lpNorm_tangentialTwiceFullRhs_le {m : ℕ} {k : WithTop ℕ∞} (hk : (5 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {s : ℝ≥0∞} (hs : 1 ≤ s) (hs_top : s ≠ ⊤)
    {r lam_H Lam_H Mu Mφ c_g Mg1 Kg : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < c.R)
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hc_g : 0 < c_g) (hMg1 : 0 ≤ Mg1) (hKg : 0 ≤ Kg)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u g : EuclideanSpace ℝ (Fin (m + 1)) → ℝ},
        ContDiffOn ℝ 4 u Ω → ContDiffOn ℝ 2 g Ω →
        UniformlyEllipticOn Ω (mongeAmpereHessian u) lam_H Lam_H →
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u x‖ ≤ Mu) →
        (∀ x ∈ Ω, c_g ≤ g x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g x‖ ≤ Mg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        ∀ p q : Fin (m + 1),
          eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q) s
            (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
            ENNReal.ofReal C := by
  have _ := hr_pos
  have hk4 : (4 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  have hk3 : (3 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  let c5 := chartCast5 hk c
  obtain ⟨C2Φ, C3Φ, C4Φ, hC2Φ, hC3Φ, hC4Φ, hΦ2, hΦ3, hΦ4⟩ := exists_chart_c4_bounds c5 hr_lt
  let B : ℝ := c.L' ^ 2 / lam_H
  let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * (Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L))
  let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
  let CJ : ℝ := c.c₀⁻¹ * ((Nat.factorial (m + 1) : ℝ) * c.L ^ (m + 1))
  let Clow : ℝ := (c_g⁻¹ ^ 2 * (Mg1 * c.L) ^ 2 + c_g⁻¹ * (Mg1 * C2Φ)) +
    (2 * ((m + 1 : ℕ) : ℝ) ^ 2 * (((m + 1 : ℕ) : ℝ) ^ 2 * CJ ^ 2 * C2Φ ^ 2 + CJ * C3Φ)) +
    (((m + 1 : ℕ) : ℝ) ^ 2 * CN * (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * Mφ) +
      ((m + 1 : ℕ) : ℝ) ^ 2 * B * (BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * Mφ)) +
    (((m + 1 : ℕ) : ℝ) ^ 2 * CN * (Mu * (c.L * C2Φ + C3Φ)) +
      ((m + 1 : ℕ) : ℝ) ^ 2 * B * (Mu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ))) +
    (((m + 1 : ℕ) : ℝ) ^ 2 * CN *
      (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ)))
  let V : ℝ := ((volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹).toReal
  let K0 : ℝ := ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal).toReal
  let C_tot : ℝ := c_g⁻¹ * c.L ^ 2 * K0 * Kg + Clow * V
  have hL : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
  have hClow : 0 ≤ Clow := by
    have hL' : 0 ≤ c.L' := by linarith [c.one_le_L_and_L'.2]
    have _ := c.c₀_pos.le; have : 0 ≤ BΦ := le_trans hL (le_max_left _ _)
    dsimp only [Clow, CN, B, CJ]; positivity
  refine ⟨C_tot, by dsimp only [C_tot, V, K0]; positivity,
    fun {u g} hu hg hH_ell hu_bnd hg_lo hg1 hg_2s p q ↦ ?_⟩
  let H := (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))
  obtain ⟨hH_sub, hH_ball, hmaps, hV_ne, hK0_ne⟩ := halfBallOpen_data c (s := s) hr_lt
  have hg_pos : ∀ x ∈ Ω, 0 < g x := fun x hx ↦ lt_of_lt_of_le hc_g (hg_lo x hx)
  have hlow_cont : ContinuousOn (fun y ↦ tangentialTwiceRhsLow c.Φ u φ g y p q) H :=
    (continuousOn_tangentialTwiceRhsLow hΩ_open c5 hu hφ hg hg_pos hlam hLam hH_ell p q).mono
      hH_sub
  have hlow_bnd : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r,
      |tangentialTwiceRhsLow c.Φ u φ g y p q| ≤ Clow := fun y hy ↦ by
    have h1 := abs_twiceDt1_le c hc_g hr_lt hg_lo hg1 hΦ2 hy p q
    have h2 := abs_twiceDt2_le c hC2Φ hC3Φ hr_lt hΦ2 hΦ3 hy p q
    have h3 := abs_twiceDt3_le hk4 hΩ_open c (hu.of_le (by norm_num)) hφ hr_lt hlam hLam hMu hMφ
      hC2Φ hH_ell hu_bnd hφ_bnd hΦ2 hΦ3 hΦ4 hy p q
    have h4 := abs_twiceDt4_le hk1 hΩ_open c (hu.of_le (by norm_num)) hr_lt hlam hLam hMu hC2Φ
      hC3Φ hC4Φ hH_ell hu_bnd hΦ2 hΦ3 hΦ4 hy p q
    have h5 := abs_twiceLhsExtra_le hk3 hΩ_open c (hu.of_le (by norm_num)) (hφ.of_le (by norm_num))
      hr_lt hlam hLam hMu hMφ hC2Φ hH_ell hu_bnd (fun j hj ↦ hφ_bnd j (hj.trans (by norm_num)))
      hΦ2 hΦ3 hΦ4 hy p q
    rw [tangentialTwiceRhsLow_def]
    exact (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) h3)) h4)) h5)
  obtain ⟨hlow_lp, -⟩ := eLpNorm_le_of_halfBall hs hs_top hClow
    (hlow_cont.aestronglyMeasurable (halfBallOpen m r).isOpen.measurableSet) hlow_bnd
  have ha_cont : ContinuousOn (fun y ↦ (g (c.Φ y))⁻¹) H :=
    (hg.continuousOn.comp (c.contDiffOn_Φ.continuousOn.mono hH_ball) hmaps).inv₀
      fun y hy ↦ (hg_pos _ (hmaps hy)).ne'
  obtain ⟨hlead_lp, -⟩ := eLpNorm_d2g_comp_halfBall_le hΩ_open c5 hs hs_top hr_lt
    (inv_nonneg.2 hc_g.le) hKg hg ha_cont (fun _ hy ↦ abs_inv_le_of_halfBall c hc_g hr_lt hg_lo hy)
    hg_2s p q
  calc eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u φ g y p q) s (volume.restrict H)
      ≤ eLpNorm (fun y ↦ (g (c.Φ y))⁻¹ * fderiv ℝ (fderiv ℝ g) (c.Φ y)
          (fderiv ℝ c.Φ y (EuclideanSpace.single q 1))
          (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))) s (volume.restrict H) +
          eLpNorm (fun y ↦ tangentialTwiceRhsLow c.Φ u φ g y p q) s (volume.restrict H) :=
        eLpNorm_add_le hs
    _ ≤ ENNReal.ofReal (c_g⁻¹ * c.L ^ 2) *
          ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal * ENNReal.ofReal Kg) +
        ENNReal.ofReal Clow * (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ :=
        add_le_add hlead_lp hlow_lp
    _ = ENNReal.ofReal C_tot := by
        rw [← ENNReal.ofReal_toReal hV_ne, ← ENNReal.ofReal_toReal hK0_ne,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; dsimp only [C_tot, V, K0]; ring

/-- Existence of a uniform `L^s(halfBallOpen m r)` difference bound for `tangentialTwiceFullRhs`
(`0 < r < c.R`). -/
theorem exists_lpNorm_tangentialTwiceFullRhs_sub_le {m : ℕ} {k : WithTop ℕ∞}
    (hk : (5 : WithTop ℕ∞) ≤ k)
    {Ω : Set (EuclideanSpace ℝ (Fin (m + 1)))} (hΩ_open : IsOpen Ω)
    {x₀ : EuclideanSpace ℝ (Fin (m + 1))} (c : GraphBoundaryChart m k Ω x₀)
    {s : ℝ≥0∞} (hs : 1 ≤ s) (hs_top : s ≠ ⊤)
    {r lam_H Lam_H Mu Mφ c_g Mg1 Kg : ℝ}
    (hr_pos : 0 < r) (hr_lt : r < c.R)
    (hlam : 0 < lam_H) (hLam : lam_H ≤ Lam_H)
    (hMu : 0 ≤ Mu) (hMφ : 0 ≤ Mφ) (hc_g : 0 < c_g) (hMg1 : 0 ≤ Mg1) (hKg : 0 ≤ Kg)
    {φ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} (hφ : ContDiffOn ℝ 4 φ Ω)
    (hφ_bnd : ∀ j ≤ 4, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j φ x‖ ≤ Mφ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {u₁ u₂ g₁ g₂ : EuclideanSpace ℝ (Fin (m + 1)) → ℝ} {δu δg0 δg1 δKg : ℝ},
        0 ≤ δu → 0 ≤ δg0 → 0 ≤ δg1 → 0 ≤ δKg →
        ContDiffOn ℝ 4 u₁ Ω → ContDiffOn ℝ 4 u₂ Ω →
        ContDiffOn ℝ 2 g₁ Ω → ContDiffOn ℝ 2 g₂ Ω →
        UniformlyEllipticOn Ω (mongeAmpereHessian u₁) lam_H Lam_H →
        UniformlyEllipticOn Ω (mongeAmpereHessian u₂) lam_H Lam_H →
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x‖ ≤ Mu) →
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₂ x‖ ≤ Mu) →
        (∀ j ≤ 3, ∀ x ∈ Ω, ‖iteratedFDeriv ℝ j u₁ x - iteratedFDeriv ℝ j u₂ x‖ ≤ δu) →
        (∀ x ∈ Ω, c_g ≤ g₁ x) → (∀ x ∈ Ω, c_g ≤ g₂ x) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₂ x‖ ≤ Mg1) →
        (∀ x ∈ Ω, |g₁ x - g₂ x| ≤ δg0) →
        (∀ x ∈ Ω, ‖iteratedFDeriv ℝ 1 g₁ x - iteratedFDeriv ℝ 1 g₂ x‖ ≤ δg1) →
        eLpNorm (iteratedFDeriv ℝ 2 g₂) s (volume.restrict Ω) ≤ ENNReal.ofReal Kg →
        eLpNorm (iteratedFDeriv ℝ 2 (g₁ - g₂)) s (volume.restrict Ω) ≤ ENNReal.ofReal δKg →
        ∀ p q : Fin (m + 1),
          eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q -
              tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q) s
            (volume.restrict (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))) ≤
            ENNReal.ofReal (C * (δu + δg0 + δg1 + δKg)) := by
  have _ := hr_pos
  have hk4 : (4 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  have hk3 : (3 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  have hk1 : (1 : WithTop ℕ∞) ≤ k := le_trans (by norm_num) hk
  let c5 := chartCast5 hk c
  obtain ⟨C2Φ, C3Φ, C4Φ, hC2Φ, hC3Φ, hC4Φ, hΦ2, hΦ3, hΦ4⟩ := exists_chart_c4_bounds c5 hr_lt
  let B : ℝ := c.L' ^ 2 / lam_H
  let Cdir : ℝ := Mu * c.L ^ 3 + 2 * (Mu * C2Φ * c.L)
  let CN : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * Cdir
  let BΦ : ℝ := max c.L (max C2Φ (max C3Φ C4Φ))
  let A_dt1_0 : ℝ := 2 * c_g⁻¹ ^ 3 * (Mg1 * c.L) ^ 2 + c_g⁻¹ ^ 2 * Mg1 * C2Φ
  let A_dt1_1 : ℝ := 2 * c_g⁻¹ ^ 2 * Mg1 * c.L ^ 2 + c_g⁻¹ * C2Φ
  let dB_coeff : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * B ^ 2 * c.L ^ 2
  let ddir_coeff : ℝ := c.L ^ 3 + 2 * (C2Φ * c.L)
  let dN_coeff : ℝ := ((m + 1 : ℕ) : ℝ) ^ 2 * (2 * B * Cdir * dB_coeff + B ^ 2 * ddir_coeff)
  let A_u : ℝ :=
    (((m + 1 : ℕ) : ℝ) ^ 2 * dN_coeff * (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * Mφ) +
      ((m + 1 : ℕ) : ℝ) ^ 2 * dB_coeff *
        (BΦ ^ 4 * (Fintype.card (OrderedFinpartition 4) : ℝ) * Mφ)) +
    (((m + 1 : ℕ) : ℝ) ^ 2 * (dN_coeff * (Mu * (c.L * C2Φ + C3Φ)) + CN * (c.L * C2Φ + C3Φ)) +
      ((m + 1 : ℕ) : ℝ) ^ 2 * (dB_coeff * (Mu * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ)) +
        B * (c.L ^ 2 * C2Φ + C2Φ ^ 2 + 2 * c.L * C3Φ + C4Φ))) +
    (((m + 1 : ℕ) : ℝ) ^ 2 *
      (dN_coeff * (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ) * (Mu + Mφ)) +
        CN * (BΦ ^ 3 * (Fintype.card (OrderedFinpartition 3) : ℝ))))
  let V : ℝ := ((volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹).toReal
  let K0 : ℝ := ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal).toReal
  let C_u : ℝ := A_u * V
  let C_g0 : ℝ := A_dt1_0 * V + c_g⁻¹ ^ 2 * c.L ^ 2 * K0 * Kg
  let C_g1 : ℝ := A_dt1_1 * V
  let C_Kg : ℝ := c_g⁻¹ * c.L ^ 2 * K0
  let C_tot : ℝ := max C_u (max C_g0 (max C_g1 C_Kg))
  refine ⟨C_tot, (show 0 ≤ C_Kg by positivity).trans
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
    fun {u₁ u₂ g₁ g₂ δu δg0 δg1 δKg} hδu hδg0 hδg1 hδKg hu₁ hu₂ hg₁ hg₂
      hH₁ hH₂ hu₁_bnd hu₂_bnd hdu hg₁_lo hg₂_lo hg₁_1 hg₂_1 hdg0 hdg1 hg₂_2s hg_diff2s p q ↦ ?_⟩
  let H := (halfBallOpen m r : Set (EuclideanSpace ℝ (Fin (m + 1))))
  obtain ⟨hH_sub, hH_ball, hmaps, hV_ne, hK0_ne⟩ := halfBallOpen_data c (s := s) hr_lt
  have hg₁_pos : ∀ x ∈ Ω, 0 < g₁ x := fun x hx ↦ lt_of_lt_of_le hc_g (hg₁_lo x hx)
  have hg₂_pos : ∀ x ∈ Ω, 0 < g₂ x := fun x hx ↦ lt_of_lt_of_le hc_g (hg₂_lo x hx)
  have hlow_cont : ContinuousOn (fun y ↦ tangentialTwiceRhsLow c.Φ u₁ φ g₁ y p q -
      tangentialTwiceRhsLow c.Φ u₂ φ g₂ y p q) H :=
    ((continuousOn_tangentialTwiceRhsLow hΩ_open c5 hu₁ hφ hg₁ hg₁_pos hlam hLam hH₁ p q).sub
      (continuousOn_tangentialTwiceRhsLow hΩ_open c5 hu₂ hφ hg₂ hg₂_pos hlam hLam hH₂ p q)).mono
      hH_sub
  let Clow_diff : ℝ := A_u * δu + A_dt1_0 * δg0 + A_dt1_1 * δg1
  have hClow_nn : 0 ≤ Clow_diff := by
    have hL : 0 ≤ c.L := by linarith [c.one_le_L_and_L'.1]
    have hL' : 0 ≤ c.L' := by linarith [c.one_le_L_and_L'.2]
    have : 0 ≤ BΦ := le_trans hL (le_max_left _ _)
    dsimp only [Clow_diff, A_u, A_dt1_0, A_dt1_1, dN_coeff, dB_coeff, ddir_coeff, CN, Cdir, B]
    positivity
  have hlow_bnd : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r,
      |tangentialTwiceRhsLow c.Φ u₁ φ g₁ y p q - tangentialTwiceRhsLow c.Φ u₂ φ g₂ y p q| ≤
        Clow_diff := fun y hy ↦ by
    have h1 := abs_twiceDt1_sub_le hΩ_open c (hg₁.of_le (by norm_num)) (hg₂.of_le (by norm_num))
      hc_g hMg1 hC2Φ hδg0 hδg1 hr_lt hg₁_lo hg₂_lo hg₁_1 hg₂_1 hdg0 hdg1 hΦ2 hy p q
    have h3 := abs_twiceDt3_sub_le hk4 hΩ_open c (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num))
      hφ hr_lt hlam hLam hMu hMφ hC2Φ hδu hH₁ hH₂ hu₁_bnd hu₂_bnd hdu hφ_bnd hΦ2 hΦ3 hΦ4 hy p q
    have h4 := abs_twiceDt4_sub_le hk1 hΩ_open c (hu₁.of_le (by norm_num)) (hu₂.of_le (by norm_num))
      hr_lt hlam hLam hMu hC2Φ hC3Φ hC4Φ hδu hH₁ hH₂ hu₁_bnd hu₂_bnd hdu hΦ2 hΦ3 hΦ4 hy p q
    have h5 := abs_twiceLhsExtra_sub_le hk3 hΩ_open c (hu₁.of_le (by norm_num))
      (hu₂.of_le (by norm_num)) (hφ.of_le (by norm_num)) hr_lt hlam hLam hMu hMφ hC2Φ
      hδu hH₁ hH₂ hu₁_bnd hu₂_bnd hdu (fun j hj ↦ hφ_bnd j (hj.trans (by norm_num)))
      hΦ2 hΦ3 hΦ4 hy p q
    rw [tangentialTwiceRhsLow_def, tangentialTwiceRhsLow_def,
      show ∀ a₁ b₁ c₁ d₁ e₁ a₂ b₂ c₂ d₂ e₂ : ℝ,
        (a₁ + b₁ - c₁ + d₁ - e₁) - (a₂ + b₂ - c₂ + d₂ - e₂) =
        (a₁ - a₂) - (c₁ - c₂) + (d₁ - d₂) - (e₁ - e₂) + (b₁ - b₂) from fun _ _ _ _ _ _ _ _ _ _ ↦ by
          ring, sub_self, add_zero]
    refine ((abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
      ((abs_sub _ _).trans (add_le_add h1 h3)) h4)) h5)).trans_eq ?_
    dsimp only [Clow_diff, A_u, A_dt1_0, A_dt1_1, dN_coeff, dB_coeff, ddir_coeff, CN, Cdir, B, BΦ]
    ring
  obtain ⟨hlow_lp, -⟩ := eLpNorm_le_of_halfBall hs hs_top hClow_nn
    (hlow_cont.aestronglyMeasurable (halfBallOpen m r).isOpen.measurableSet) hlow_bnd
  have ha1_cont : ContinuousOn (fun y ↦ (g₁ (c.Φ y))⁻¹) H :=
    (hg₁.continuousOn.comp (c.contDiffOn_Φ.continuousOn.mono hH_ball) hmaps).inv₀
      fun y hy ↦ (hg₁_pos _ (hmaps hy)).ne'
  have ha2_cont : ContinuousOn (fun y ↦ (g₁ (c.Φ y))⁻¹ - (g₂ (c.Φ y))⁻¹) H :=
    ha1_cont.sub ((hg₂.continuousOn.comp (c.contDiffOn_Φ.continuousOn.mono hH_ball) hmaps).inv₀
      fun y hy ↦ (hg₂_pos _ (hmaps hy)).ne')
  have ha2_bnd : ∀ y ∈ halfBall (0 : EuclideanSpace ℝ (Fin (m + 1))) 0 r,
      |(g₁ (c.Φ y))⁻¹ - (g₂ (c.Φ y))⁻¹| ≤ c_g⁻¹ ^ 2 * δg0 := fun y hy ↦
    let hyΩ := (halfBall_mem_chart_data c hr_lt hy).2.2
    abs_inv_sub_inv_le hc_g hδg0 (hg₁_lo _ hyΩ) (hg₂_lo _ hyΩ) (hdg0 _ hyΩ)
  obtain ⟨hlead1_lp, -⟩ := eLpNorm_d2g_comp_halfBall_le hΩ_open c5 hs hs_top hr_lt
    (inv_nonneg.2 hc_g.le) hδKg (hg₁.sub hg₂) ha1_cont
    (fun _ hy ↦ abs_inv_le_of_halfBall c hc_g hr_lt hg₁_lo hy) hg_diff2s p q
  obtain ⟨hlead2_lp, -⟩ := eLpNorm_d2g_comp_halfBall_le hΩ_open c5 hs hs_top hr_lt
    (by positivity) hKg hg₂ ha2_cont ha2_bnd hg₂_2s p q
  let fLow := fun y ↦
    tangentialTwiceRhsLow c.Φ u₁ φ g₁ y p q - tangentialTwiceRhsLow c.Φ u₂ φ g₂ y p q
  let fLead1 := fun y ↦ (g₁ (c.Φ y))⁻¹ * fderiv ℝ (fderiv ℝ (g₁ - g₂)) (c.Φ y)
    (fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
  let fLead2 := fun y ↦ ((g₁ (c.Φ y))⁻¹ - (g₂ (c.Φ y))⁻¹) * fderiv ℝ (fderiv ℝ g₂) (c.Φ y)
    (fderiv ℝ c.Φ y (EuclideanSpace.single q 1)) (fderiv ℝ c.Φ y (EuclideanSpace.single p 1))
  have hcongr : fLow + (fLead1 + fLead2) =ᵐ[volume.restrict H]
      fun y ↦ tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q -
        tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q := by
    refine (ae_restrict_mem (halfBallOpen m r).isOpen.measurableSet).mono fun y hy ↦ ?_
    simp only [Pi.add_apply, fLow, fLead1, fLead2, tangentialTwiceFullRhs_def]
    rw [fderiv2_sub_on_open hΩ_open hg₁ hg₂ (hmaps hy)]; simp only [sub_apply]; ring
  have htri := (eLpNorm_congr_ae hcongr).symm.trans_le
    ((eLpNorm_add_le hs).trans (add_le_add le_rfl (eLpNorm_add_le hs)))
  have hnum : Clow_diff * V + c_g⁻¹ * c.L ^ 2 * K0 * δKg +
      c_g⁻¹ ^ 2 * δg0 * c.L ^ 2 * K0 * Kg ≤ C_tot * (δu + δg0 + δg1 + δKg) := by
    rw [show Clow_diff * V + c_g⁻¹ * c.L ^ 2 * K0 * δKg +
        c_g⁻¹ ^ 2 * δg0 * c.L ^ 2 * K0 * Kg =
        C_u * δu + C_g0 * δg0 + C_g1 * δg1 + C_Kg * δKg by
      dsimp only [Clow_diff, C_u, C_g0, C_g1, C_Kg]; ring]
    have hc1 : C_u ≤ C_tot := le_max_left _ _
    have hc2 : C_g0 ≤ C_tot := (le_max_left _ _).trans (le_max_right _ _)
    have hc3 : C_g1 ≤ C_tot := ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    have hc4 : C_Kg ≤ C_tot :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)
    exact (add_le_add (add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc1 hδu)
      (mul_le_mul_of_nonneg_right hc2 hδg0)) (mul_le_mul_of_nonneg_right hc3 hδg1))
      (mul_le_mul_of_nonneg_right hc4 hδKg)).trans_eq (by ring)
  calc eLpNorm (fun y ↦ tangentialTwiceFullRhs c.Φ u₁ φ g₁ y p q -
          tangentialTwiceFullRhs c.Φ u₂ φ g₂ y p q) s (volume.restrict H)
      ≤ ENNReal.ofReal Clow_diff *
            (volume (ball (0 : EuclideanSpace ℝ (Fin (m + 1))) r)) ^ s.toReal⁻¹ +
          (ENNReal.ofReal (c_g⁻¹ * c.L ^ 2) *
            ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal * ENNReal.ofReal δKg) +
          ENNReal.ofReal (c_g⁻¹ ^ 2 * δg0 * c.L ^ 2) *
            ((ENNReal.ofReal c.c₀)⁻¹ ^ (1 / s).toReal * ENNReal.ofReal Kg)) :=
        htri.trans (add_le_add hlow_lp (add_le_add hlead1_lp hlead2_lp))
    _ = ENNReal.ofReal (Clow_diff * V + c_g⁻¹ * c.L ^ 2 * K0 * δKg +
          c_g⁻¹ ^ 2 * δg0 * c.L ^ 2 * K0 * Kg) := by
        rw [← ENNReal.ofReal_toReal hV_ne, ← ENNReal.ofReal_toReal hK0_ne,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity), ← add_assoc]
        congr 1; dsimp only [V, K0]; ring
    _ ≤ ENNReal.ofReal (C_tot * (δu + δg0 + δg1 + δKg)) := ENNReal.ofReal_le_ofReal hnum

end LpRhsBounds

end PaperLib.PDE

end
