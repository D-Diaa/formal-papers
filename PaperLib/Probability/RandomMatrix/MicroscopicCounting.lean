/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.RandomMatrix.MicroscopicBootstrap

import PaperLib.Probability.RandomMatrix.MicroscopicDistortionNorm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Resolvent.Basic

/-!
# Microscopic Erdős--Schlein--Yau Eigenvalue Counting (`lem:ESY`)

Deterministic Poisson-kernel / Lipschitz-grid eigenvalue counting and (under standard Lean axioms)
microscopic
Erdős--Schlein--Yau counting for real symmetric sub-Gaussian random matrices
$A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$):

1. `ProbabilityTheory.symmEigCount` and its singular-value order-statistic equivalences.
2. Deterministic Lipschitz stability and Poisson-kernel `arctan` integral bounds relating
   microscopic resolvent concentration to $N_A(-t, t) / (\sqrt{n} t) \in [\pi^{-1}, 3 \pi^{-1}]$.
3. standard Lean axioms `ProbabilityTheory.HasSymmEntryLaw.measureReal_esy_counting_gt_le`
   (`\label{lem:ESY}`, with the `> π⁻¹` erratum repair replacing `> π` on line 1311).
4. The Layer-3 predicate `ProbabilityTheory.HasMicroESYCounting` with `_def`/`_iff` API and
   `[Nontrivial]` positive and negative witnesses.

## Main declarations

* `ProbabilityTheory.symmEigCount`, `ProbabilityTheory.symmEigCount_def`,
  `ProbabilityTheory.symmEigCount_neg_eq_card_singularValues_lt`,
  `ProbabilityTheory.symmEigCount_lt_of_le_singularValues`,
  `ProbabilityTheory.le_symmEigCount_of_singularValues_lt`.
* `ProbabilityTheory.HasSymmEntryLaw.measureReal_esy_counting_gt_le`.
* `ProbabilityTheory.HasMicroESYCounting`, `ProbabilityTheory.hasMicroESYCounting_def`,
  `ProbabilityTheory.hasMicroESYCounting_iff`, `ProbabilityTheory.hasMicroESYCounting_of_lt`,
  `ProbabilityTheory.not_hasMicroESYCounting_zero`.
-/

public section
noncomputable section

open PaperLib.ProbabilityTheory
open scoped ComplexConjugate ENNReal InnerProductSpace Matrix NNReal Matrix.Norms.L2Operator

/-! ### 2. Eigenvalue counting and microscopic Erdős--Schlein--Yau bounds (`lem:ESY`) -/

namespace ProbabilityTheory

section ESYCounting

open Complex MeasureTheory TauCeti.Probability

/-- Number of eigenvalues of a real symmetric $n \times n$ matrix $A$ lying strictly in `(a, b)`,
written $N_A(a, b)$ in the paper. -/
@[expose] def symmEigCount {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (a b : ℝ) : ℕ :=
  (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
    a < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i ∧
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i < b).card

/-- Definitional unfolding of `ProbabilityTheory.symmEigCount`. -/
theorem symmEigCount_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) (a b : ℝ) :
    symmEigCount hA a b = (Finset.univ.filter fun i : Fin (Fintype.card (Fin n)) ↦
      a < (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i ∧
        (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues₀ i < b).card := rfl

/-- Symmetric interval eigenvalue count $N_A(-t, t)$ equals the number of singular values of $A$
strictly below $t$. -/
theorem symmEigCount_neg_eq_card_singularValues_lt {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (t : ℝ) :
    symmEigCount hA (-t) t =
      (Finset.univ.filter fun i : Fin n ↦ A.toEuclideanLin.singularValues i < t).card := by
  simpa only [symmEigCount_def, abs_lt] using
    Matrix.IsSymm.card_eigenvalues₀_abs_lt_eq_card_singularValues_lt hA t

/-- If $\sigma_{n-k}(A) \ge t$ for $1 \le k \le n$, then $N_A(-t, t) < k$. -/
theorem symmEigCount_lt_of_le_singularValues {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {t : ℝ}
    (ht : t ≤ A.toEuclideanLin.singularValues (n - k)) :
    symmEigCount hA (-t) t < k := by
  rw [symmEigCount_neg_eq_card_singularValues_lt hA t]
  by_contra hge
  push Not at hge
  have hlt := (Matrix.singularValues_sub_lt_iff_le_card hk1 hkn A t).mpr hge
  linarith

/-- If $\sigma_{n-k}(A) < t$ for $1 \le k \le n$, then $k \le N_A(-t, t)$. -/
theorem le_symmEigCount_of_singularValues_lt {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) {t : ℝ}
    (ht : A.toEuclideanLin.singularValues (n - k) < t) :
    k ≤ symmEigCount hA (-t) t := by
  rw [symmEigCount_neg_eq_card_singularValues_lt hA t]
  exact (Matrix.singularValues_sub_lt_iff_le_card hk1 hkn A t).mp ht

private lemma singularValues_smul_eq_abs_mul {m n : ℕ} (c : ℝ)
    (M : Matrix (Fin m) (Fin n) ℝ) (i : ℕ) :
    (c • M).toEuclideanLin.singularValues i = |c| * M.toEuclideanLin.singularValues i := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have h1 : (c • M).toEuclideanLin.singularValues i ≤ |c| * M.toEuclideanLin.singularValues i :=
      LinearMap.singularValues_le_mul_of_norm_apply_le
        (fun x ↦ by simp [norm_smul, Real.norm_eq_abs]) i
    have h2 : M.toEuclideanLin.singularValues i ≤
        |c⁻¹| * (c • M).toEuclideanLin.singularValues i :=
      LinearMap.singularValues_le_mul_of_norm_apply_le (fun x ↦ by
        rw [show M.toEuclideanLin x = c⁻¹ • (c • M).toEuclideanLin x by
          simp [smul_smul, inv_mul_cancel₀ hc], norm_smul, Real.norm_eq_abs]) i
    rw [abs_inv] at h2
    linarith [(le_inv_mul_iff₀ (abs_pos.mpr hc)).mp h2]

private lemma norm_normalized_trace_resolvent_sub_le {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) {E₁ E₂ η : ℝ} (hη : 0 < η) :
    let z₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * Complex.I
    let z₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * Complex.I
    ‖((n : ℂ)⁻¹) * ((H.map Complex.ofReal - z₁ • 1)⁻¹).trace -
        ((n : ℂ)⁻¹) * ((H.map Complex.ofReal - z₂ • 1)⁻¹).trace‖ ≤
      |E₁ - E₂| / η ^ 2 := by
  intro z₁ z₂
  have hHh : (H.map Complex.ofReal).IsHermitian := by
    ext a b; simp [Matrix.conjTranspose_apply, hH.apply a b]
  have hz₁ : z₁.im ≠ 0 := by simp [z₁, hη.ne']
  have hz₂ : z₂.im ≠ 0 := by simp [z₂, hη.ne']
  rw [← mul_sub, ← Matrix.trace_sub]
  have htr := Matrix.norm_normalized_trace_le_l2_opNorm
    ((H.map Complex.ofReal - z₁ • 1)⁻¹ - (H.map Complex.ofReal - z₂ • 1)⁻¹)
  rw [Fintype.card_fin] at htr
  refine htr.trans ?_
  rw [hHh.inv_sub_smul_one_sub_inv_sub_smul_one_eq hz₁ hz₂, norm_smul]
  have hzw : ‖z₁ - z₂‖ = |E₁ - E₂| := by
    rw [show z₁ - z₂ = ((E₁ - E₂ : ℝ) : ℂ) by dsimp only [z₁, z₂]; push_cast; ring,
      Complex.norm_real, Real.norm_eq_abs]
  have hz₁' : RCLike.im z₁ ≠ 0 := hz₁
  have hz₂' : RCLike.im z₂ ≠ 0 := hz₂
  have hR1 : ‖(H.map Complex.ofReal - z₁ • 1)⁻¹‖ ≤ η⁻¹ := by
    simpa [z₁, abs_of_pos hη] using hHh.l2_opNorm_inv_sub_smul_one_le hz₁'
  have hR2 : ‖(H.map Complex.ofReal - z₂ • 1)⁻¹‖ ≤ η⁻¹ := by
    simpa [z₂, abs_of_pos hη] using hHh.l2_opNorm_inv_sub_smul_one_le hz₂'
  calc ‖z₁ - z₂‖ * ‖(H.map Complex.ofReal - z₁ • 1)⁻¹ * (H.map Complex.ofReal - z₂ • 1)⁻¹‖
      ≤ |E₁ - E₂| * (‖(H.map Complex.ofReal - z₁ • 1)⁻¹‖ *
          ‖(H.map Complex.ofReal - z₂ • 1)⁻¹‖) := by
        rw [hzw]; exact mul_le_mul_of_nonneg_left (norm_mul_le _ _) (abs_nonneg _)
    _ ≤ |E₁ - E₂| * (η⁻¹ * η⁻¹) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hR1 hR2 (norm_nonneg _) (by positivity))
          (abs_nonneg _)
    _ = |E₁ - E₂| / η ^ 2 := by rw [div_eq_mul_inv, ← inv_pow, sq]

private lemma norm_resolventTransform_sub_le (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {E₁ E₂ η : ℝ} (hη : 0 < η) :
    let z₁ : ℂ := (E₁ : ℂ) + (η : ℂ) * Complex.I
    let z₂ : ℂ := (E₂ : ℂ) + (η : ℂ) * Complex.I
    ‖resolventTransform ν z₁ - resolventTransform ν z₂‖ ≤ |E₁ - E₂| / η ^ 2 := by
  intro z₁ z₂
  have hint (z : ℂ) (hz : z.im = η) : Integrable (fun x : ℝ ↦ ((x : ℂ) - z)⁻¹) ν := by
    refine Integrable.of_bound (Continuous.aestronglyMeasurable (by
      have hne (x : ℝ) : (x : ℂ) - z ≠ 0 := fun h ↦ by
        have := congrArg Complex.im h; simp [hz, hη.ne'] at this
      exact Continuous.inv₀ (continuous_ofReal.sub continuous_const) hne)) η⁻¹ ?_
    filter_upwards with x; rw [norm_inv]
    exact inv_anti₀ hη (by simpa [hz, abs_of_pos hη] using Complex.abs_im_le_norm ((x : ℂ) - z))
  simp only [resolventTransform_def, resolvent, Ring.inverse_eq_inv']
  rw [← integral_sub
    (by simpa using hint z₁ (by simp [z₁])) (by simpa using hint z₂ (by simp [z₂]))]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt (x : ℝ) :
      ‖(algebraMap ℝ ℂ x - z₁)⁻¹ - (algebraMap ℝ ℂ x - z₂)⁻¹‖ ≤ |E₁ - E₂| / η ^ 2 := by
    have h1 : (x : ℂ) - z₁ ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp [z₁, hη.ne'] at this
    have h2 : (x : ℂ) - z₂ ≠ 0 := fun h ↦ by
      have := congrArg Complex.im h; simp [z₂, hη.ne'] at this
    have heq : ((x : ℂ) - z₁)⁻¹ - ((x : ℂ) - z₂)⁻¹ =
        (z₁ - z₂) * (((x : ℂ) - z₁)⁻¹ * ((x : ℂ) - z₂)⁻¹) := by
      field_simp [h1, h2]; ring
    have hzw : ‖z₁ - z₂‖ = |E₁ - E₂| := by
      rw [show z₁ - z₂ = ((E₁ - E₂ : ℝ) : ℂ) by dsimp only [z₁, z₂]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
    have hb1 : ‖((x : ℂ) - z₁)⁻¹‖ ≤ η⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hη (by simpa [z₁, abs_of_pos hη] using Complex.abs_im_le_norm ((x : ℂ) - z₁))
    have hb2 : ‖((x : ℂ) - z₂)⁻¹‖ ≤ η⁻¹ := by
      rw [norm_inv]
      exact inv_anti₀ hη (by simpa [z₂, abs_of_pos hη] using Complex.abs_im_le_norm ((x : ℂ) - z₂))
    change ‖((x : ℂ) - z₁)⁻¹ - ((x : ℂ) - z₂)⁻¹‖ ≤ |E₁ - E₂| / η ^ 2
    calc ‖((x : ℂ) - z₁)⁻¹ - ((x : ℂ) - z₂)⁻¹‖
        = ‖z₁ - z₂‖ * (‖((x : ℂ) - z₁)⁻¹‖ * ‖((x : ℂ) - z₂)⁻¹‖) := by
          rw [heq, norm_mul, norm_mul]
      _ ≤ |E₁ - E₂| * (η⁻¹ * η⁻¹) := by rw [hzw]; gcongr
      _ = |E₁ - E₂| / η ^ 2 := by rw [div_eq_mul_inv, ← inv_pow, sq]
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const _)
    (ae_of_all _ hpt)).trans_eq (by simp)

private lemma im_normalized_trace_resolvent_eq {n : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.IsSymm) (E : ℝ) {η : ℝ} (hη : 0 < η) :
    let hHh : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
    let z : ℂ := (E : ℂ) + (η : ℂ) * Complex.I
    (((n : ℂ)⁻¹) * ((H.map Complex.ofReal - z • 1)⁻¹).trace).im =
      (n : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin n)),
        η / ((hHh.eigenvalues₀ i - E) ^ 2 + η ^ 2) := by
  intro hHh z
  let U : Matrix (Fin n) (Fin n) ℝ := hHh.eigenvectorUnitary
  let Uℂ : Matrix (Fin n) (Fin n) ℂ := U.map Complex.ofReal
  let Utℂ : Matrix (Fin n) (Fin n) ℂ := (star U).map Complex.ofReal
  have hmap_mul (X Y : Matrix (Fin n) (Fin n) ℝ) :
      (X * Y).map Complex.ofReal = X.map Complex.ofReal * Y.map Complex.ofReal := by
    ext a b; simp [Matrix.mul_apply]
  have hU_Ut : Uℂ * Utℂ = 1 := by
    dsimp only [Uℂ, Utℂ]; rw [← hmap_mul, show U * star U = 1 from
      Unitary.coe_mul_star_self hHh.eigenvectorUnitary]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hUt_U : Utℂ * Uℂ = 1 := by
    dsimp only [Uℂ, Utℂ]; rw [← hmap_mul, show star U * U = 1 from
      Unitary.coe_star_mul_self hHh.eigenvectorUnitary]
    ext a b; by_cases hab : a = b <;> simp [hab, Matrix.one_apply]
  have hdiag_map (g : Fin n → ℝ) : (U * Matrix.diagonal g * star U).map Complex.ofReal =
      Uℂ * Matrix.diagonal (fun a ↦ (g a : ℂ)) * Utℂ := by
    dsimp only [Uℂ, Utℂ]; rw [hmap_mul, hmap_mul]; congr 2
    ext a b; by_cases hab : a = b <;> simp [hab]
  have hH_eq : H.map Complex.ofReal =
      Uℂ * Matrix.diagonal (fun a ↦ (hHh.eigenvalues a : ℂ)) * Utℂ := by
    have hspec := hHh.spectral_theorem
    simp only [Unitary.conjStarAlgAut_apply, RCLike.ofReal_real_eq_id] at hspec
    change H = U * Matrix.diagonal hHh.eigenvalues * star U at hspec
    exact (congrArg (Matrix.map · Complex.ofReal) hspec).trans (hdiag_map hHh.eigenvalues)
  have hne (a : Fin n) : (hHh.eigenvalues a : ℂ) - z ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp [z, hη.ne'] at this
  have hres : (H.map Complex.ofReal - z • 1)⁻¹ =
      Uℂ * Matrix.diagonal (fun a ↦ ((hHh.eigenvalues a : ℂ) - z)⁻¹) * Utℂ := by
    refine Matrix.inv_eq_right_inv ?_
    have hz1 : z • (1 : Matrix (Fin n) (Fin n) ℂ) =
        Uℂ * Matrix.diagonal (fun _ ↦ z) * Utℂ := by
      have hd : Matrix.diagonal (fun _ : Fin n ↦ z) = z • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext a b; by_cases hab : a = b <;> simp [hab]
      rw [hd, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hU_Ut]
    have hL : H.map Complex.ofReal - z • 1 =
        Uℂ * Matrix.diagonal (fun a ↦ (hHh.eigenvalues a : ℂ) - z) * Utℂ := by
      rw [hH_eq, hz1, ← Matrix.sub_mul, ← Matrix.mul_sub, Matrix.diagonal_sub]
    rw [hL]
    calc Uℂ * Matrix.diagonal (fun a ↦ (hHh.eigenvalues a : ℂ) - z) * Utℂ *
          (Uℂ * Matrix.diagonal (fun a ↦ ((hHh.eigenvalues a : ℂ) - z)⁻¹) * Utℂ)
        = Uℂ * Matrix.diagonal (fun a ↦ (hHh.eigenvalues a : ℂ) - z) * (Utℂ * Uℂ) *
            Matrix.diagonal (fun a ↦ ((hHh.eigenvalues a : ℂ) - z)⁻¹) * Utℂ := by
          simp only [mul_assoc]
      _ = Uℂ * (Matrix.diagonal (fun a ↦ (hHh.eigenvalues a : ℂ) - z) *
            Matrix.diagonal (fun a ↦ ((hHh.eigenvalues a : ℂ) - z)⁻¹)) * Utℂ := by
          rw [hUt_U, mul_one]; simp only [mul_assoc]
      _ = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          have h1 : Matrix.diagonal (fun a ↦ ((hHh.eigenvalues a : ℂ) - z) *
              ((hHh.eigenvalues a : ℂ) - z)⁻¹) = 1 := by
            convert Matrix.diagonal_one using 2; ext a; exact mul_inv_cancel₀ (hne a)
          rw [h1, mul_one, hU_Ut]
  have htr : ((H.map Complex.ofReal - z • 1)⁻¹).trace =
      ∑ a : Fin n, ((hHh.eigenvalues a : ℂ) - z)⁻¹ := by
    rw [hres, Matrix.trace_mul_cycle, hUt_U, one_mul, Matrix.trace_diagonal]
  rw [htr, show ((n : ℂ)⁻¹) = (((n : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.im_ofReal_mul, Complex.im_sum]
  congr 1
  have hsum : ∑ a : Fin n, (((hHh.eigenvalues a : ℂ) - z)⁻¹).im =
      ∑ i : Fin (Fintype.card (Fin n)), (((hHh.eigenvalues₀ i : ℂ) - z)⁻¹).im := by
    simp only [Matrix.IsHermitian.eigenvalues]
    exact Equiv.sum_comp (Fintype.equivOfCardEq (by simp)).symm
      (fun i ↦ (((hHh.eigenvalues₀ i : ℂ) - z)⁻¹).im)
  rw [hsum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have him := Complex.im_resolvent_real z (hHh.eigenvalues₀ i)
  simpa [resolvent, Ring.inverse_eq_inv', z] using him

private lemma integral_poisson_kernel_eq_arctan (lam a b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∫ E in a..b, η / ((lam - E) ^ 2 + η ^ 2) =
      Real.arctan ((b - lam) / η) - Real.arctan ((a - lam) / η) := by
  let F : ℝ → ℝ := fun E ↦ -Real.arctan ((lam - E) / η)
  have hF (E : ℝ) (_ : E ∈ Set.uIcc a b) : HasDerivAt F (η / ((lam - E) ^ 2 + η ^ 2)) E := by
    have hin : HasDerivAt (fun x : ℝ ↦ (lam - x) / η) (-η⁻¹) E := by
      simpa [neg_div, one_div] using ((hasDerivAt_const E lam).sub (hasDerivAt_id E)).div_const η
    refine (hin.arctan).neg.congr_deriv ?_
    field_simp [hη.ne']; ring
  have hcont : Continuous fun E : ℝ ↦ η / ((lam - E) ^ 2 + η ^ 2) :=
    continuous_const.div (Continuous.add ((continuous_const.sub continuous_id).pow 2)
      continuous_const) (fun _ ↦ by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable a b)]
  simp only [F]
  rw [show (lam - a) / η = -((a - lam) / η) by ring, Real.arctan_neg,
    show (lam - b) / η = -((b - lam) / η) by ring, Real.arctan_neg]
  ring

private lemma arctan_le_self_of_nonneg {y : ℝ} (hy : 0 ≤ y) : Real.arctan y ≤ y := by
  have hF (x : ℝ) (_ : x ∈ Set.uIcc 0 y) : HasDerivAt Real.arctan (1 + x ^ 2)⁻¹ x :=
    (Real.hasDerivAt_arctan x).congr_deriv (one_div _)
  have hcont : Continuous (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) :=
    (Continuous.add continuous_const (continuous_id.pow 2)).inv₀ fun x ↦
      ne_of_gt (by positivity : 0 < 1 + x ^ 2)
  have harc : Real.arctan y = ∫ x in (0 : ℝ)..y, (1 + x ^ 2)⁻¹ := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hF (hcont.intervalIntegrable 0 y)
    simp only [Real.arctan_zero, sub_zero] at h; exact h.symm
  rw [harc]
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hy (hcont.intervalIntegrable 0 y)
    (continuous_const.intervalIntegrable 0 y) fun x _ ↦
      inv_le_one_of_one_le₀ (by linarith [sq_nonneg x])
  simpa using hmono

private lemma pi_div_two_sub_inv_le_arctan {x : ℝ} (hx : 0 < x) :
    Real.pi / 2 - x⁻¹ ≤ Real.arctan x := by
  linarith [Real.arctan_inv_of_pos hx, arctan_le_self_of_nonneg (inv_nonneg.mpr hx.le)]

private lemma esy_counting_of_resolvent_bounds {n : ℕ} (hn : 1 ≤ n)
    {H : Matrix (Fin n) (Fin n) ℝ} (hH : H.IsSymm) {s : ℝ} (hs : 0 < s) (hs1 : s ≤ 1)
    (hgrid : ∀ E : ℝ, |E| ≤ 21 / 20 * s →
      ‖((n : ℂ)⁻¹) * ((H.map Complex.ofReal - (((E : ℂ) + ((s / 12000 : ℝ) : ℂ) *
        Complex.I) • 1))⁻¹).trace - resolventTransform (semicircleReal 0 1)
          ((E : ℂ) + ((s / 12000 : ℝ) : ℂ) * Complex.I)‖ ≤ 1 / 100)
    (hcoarse : ‖((n : ℂ)⁻¹) * ((H.map Complex.ofReal - (((s : ℂ) * Complex.I) • 1))⁻¹).trace -
      resolventTransform (semicircleReal 0 1) ((s : ℂ) * Complex.I)‖ ≤ 1 / 4) :
    |(symmEigCount hH (-s) s : ℝ) / ((n : ℝ) * s) - 2 * Real.pi⁻¹| ≤ Real.pi⁻¹ := by
  let hHh : H.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hH
  let η : ℝ := s / 12000
  have hη : 0 < η := by positivity
  have hη_le : η ≤ 1 / 100 := by dsimp only [η]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let f : ℝ → ℝ := fun E ↦ (((n : ℂ)⁻¹) * ((H.map Complex.ofReal - (((E : ℂ) + (η : ℂ) *
    Complex.I) • 1))⁻¹).trace).im
  have hf_eq (E : ℝ) : f E = (n : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin n)),
      η / ((hHh.eigenvalues₀ i - E) ^ 2 + η ^ 2) :=
    im_normalized_trace_resolvent_eq hH E hη
  have hterm_cont (i : Fin (Fintype.card (Fin n))) :
      Continuous (fun E : ℝ ↦ η / ((hHh.eigenvalues₀ i - E) ^ 2 + η ^ 2)) :=
    continuous_const.div (Continuous.add ((continuous_const.sub continuous_id).pow 2)
      continuous_const) (fun _ ↦ by positivity)
  have hf_cont : Continuous f := by
    rw [show f = fun E ↦ (n : ℝ)⁻¹ * ∑ i, η / ((hHh.eigenvalues₀ i - E) ^ 2 + η ^ 2) from
      funext hf_eq]
    exact (continuous_finsetSum _ fun i _ ↦ hterm_cont i).const_mul _
  have hf_int (a b : ℝ) :
      ∫ E in a..b, f E = (n : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin n)),
        (Real.arctan ((b - hHh.eigenvalues₀ i) / η) -
          Real.arctan ((a - hHh.eigenvalues₀ i) / η)) := by
    simp_rw [hf_eq]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
      fun i _ ↦ (hterm_cont i).intervalIntegrable a b]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦
      integral_poisson_kernel_eq_arctan (hHh.eigenvalues₀ i) a b hη
  let a₁ : ℝ := -(21 / 20) * s
  let b₁ : ℝ := (21 / 20) * s
  have ha₁_le_b₁ : a₁ ≤ b₁ := by dsimp only [a₁, b₁]; linarith
  have hf_upper (E : ℝ) (hE : E ∈ Set.Icc a₁ b₁) : f E ≤ 101 / 100 := by
    dsimp only [a₁, b₁] at hE
    have hE_abs : |E| ≤ 21 / 20 * s := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hE21 : |E| ≤ 21 / 20 := hE_abs.trans (by nlinarith)
    have hstab := semicircleReal_zero_one_stability_bounds hE21 hη (hη_le.trans (by norm_num))
    have hdiff : f E - (resolventTransform (semicircleReal 0 1)
        ((E : ℂ) + (η : ℂ) * Complex.I)).im ≤ 1 / 100 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (by simpa only [← Complex.sub_im] using hgrid E hE_abs)
    linarith [hstab.2.1]
  have hint_upper : ∫ E in a₁..b₁, f E ≤ (2121 / 1000) * s := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) ha₁_le_b₁
      (hf_cont.intervalIntegrable a₁ b₁) (continuous_const.intervalIntegrable a₁ b₁) hf_upper
    refine hmono.trans_eq ?_
    simp only [intervalIntegral.integral_const, smul_eq_mul, a₁, b₁]; ring
  let S_in : Finset (Fin (Fintype.card (Fin n))) :=
    Finset.univ.filter fun i ↦ -s < hHh.eigenvalues₀ i ∧ hHh.eigenvalues₀ i < s
  have hS_in_card : (S_in.card : ℝ) = symmEigCount hH (-s) s := rfl
  have hlow_in (i : Fin (Fintype.card (Fin n))) (hi : i ∈ S_in) :
      Real.pi - 1 / 300 ≤ Real.arctan ((b₁ - hHh.eigenvalues₀ i) / η) -
        Real.arctan ((a₁ - hHh.eigenvalues₀ i) / η) := by
    have hi' := (Finset.mem_filter.mp hi).2
    have hb : 600 ≤ (b₁ - hHh.eigenvalues₀ i) / η := by
      dsimp only [b₁, η]; rw [le_div_iff₀ (by positivity)]; linarith [hi'.2]
    have ha : (a₁ - hHh.eigenvalues₀ i) / η ≤ -600 := by
      dsimp only [a₁, η]; rw [div_le_iff₀ (by positivity)]; linarith [hi'.1]
    have hpi : Real.pi / 2 - (600 : ℝ)⁻¹ ≤ Real.arctan 600 :=
      pi_div_two_sub_inv_le_arctan (by norm_num)
    have h1 := hpi.trans (Real.arctan_mono hb)
    have h2 : Real.arctan ((a₁ - hHh.eigenvalues₀ i) / η) ≤ -(Real.pi / 2 - (600 : ℝ)⁻¹) := by
      rw [← neg_le_neg_iff, neg_neg, ← Real.arctan_neg]
      exact hpi.trans (Real.arctan_mono (by linarith [ha] : 600 ≤ -((a₁ - hHh.eigenvalues₀ i) / η)))
    linarith
  have hlow_out (i : Fin (Fintype.card (Fin n))) :
      0 ≤ Real.arctan ((b₁ - hHh.eigenvalues₀ i) / η) -
        Real.arctan ((a₁ - hHh.eigenvalues₀ i) / η) :=
    sub_nonneg.mpr (Real.arctan_mono (div_le_div_of_nonneg_right (by linarith) hη.le))
  have hint_lower : (n : ℝ)⁻¹ * ((S_in.card : ℝ) * (Real.pi - 1 / 300)) ≤ ∫ E in a₁..b₁, f E := by
    rw [hf_int a₁ b₁]
    gcongr
    calc (S_in.card : ℝ) * (Real.pi - 1 / 300)
        = ∑ _i ∈ S_in, (Real.pi - 1 / 300) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ S_in, (Real.arctan ((b₁ - hHh.eigenvalues₀ i) / η) -
            Real.arctan ((a₁ - hHh.eigenvalues₀ i) / η)) :=
          Finset.sum_le_sum fun i hi ↦ hlow_in i hi
      _ ≤ ∑ i : Fin (Fintype.card (Fin n)), (Real.arctan ((b₁ - hHh.eigenvalues₀ i) / η) -
            Real.arctan ((a₁ - hHh.eigenvalues₀ i) / η)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S_in) fun i _ _ ↦ hlow_out i
  have hupper_ratio : (symmEigCount hH (-s) s : ℝ) / ((n : ℝ) * s) ≤ 3 * Real.pi⁻¹ := by
    have hmul : (S_in.card : ℝ) * (Real.pi - 1 / 300) ≤ (2121 / 1000) * ((n : ℝ) * s) := by
      have h2 := mul_le_mul_of_nonneg_left (hint_lower.trans hint_upper) hn_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul] at h2; linarith
    have hpi_sub : 0 < Real.pi - 1 / 300 := by linarith [Real.pi_gt_three]
    have h3 : (2121 / 1000 : ℝ) / (Real.pi - 1 / 300) ≤ 3 / Real.pi := by
      rw [div_le_div_iff₀ hpi_sub Real.pi_pos]; linarith [Real.pi_gt_three]
    rw [← hS_in_card, div_le_iff₀ (by positivity)]
    calc (S_in.card : ℝ)
        ≤ (2121 / 1000 * ((n : ℝ) * s)) / (Real.pi - 1 / 300) := (le_div_iff₀ hpi_sub).mpr hmul
      _ = ((2121 / 1000 : ℝ) / (Real.pi - 1 / 300)) * ((n : ℝ) * s) := by ring
      _ ≤ (3 / Real.pi) * ((n : ℝ) * s) := by gcongr
      _ = 3 * Real.pi⁻¹ * ((n : ℝ) * s) := by ring
  let a₂ : ℝ := -(19 / 20) * s
  let b₂ : ℝ := (19 / 20) * s
  have ha₂_le_b₂ : a₂ ≤ b₂ := by dsimp only [a₂, b₂]; linarith
  have hf_lower (E : ℝ) (hE : E ∈ Set.Icc a₂ b₂) : (86 / 100 : ℝ) ≤ f E := by
    dsimp only [a₂, b₂] at hE
    have hE19s : |E| ≤ 19 / 20 * s := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hE19 : |E| ≤ 19 / 20 := by nlinarith
    have hE_abs : |E| ≤ 21 / 20 * s := by linarith
    have hstab := semicircleReal_zero_one_stability_bounds (by linarith : |E| ≤ 21 / 20)
      hη (hη_le.trans (by norm_num))
    have hdiff : (resolventTransform (semicircleReal 0 1)
        ((E : ℂ) + (η : ℂ) * Complex.I)).im - f E ≤ 1 / 100 := by
      have hnorm_sym : ‖resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I) -
          ((n : ℂ)⁻¹) * ((H.map Complex.ofReal -
            (((E : ℂ) + (η : ℂ) * Complex.I) • 1))⁻¹).trace‖ ≤ 1 / 100 := by
        rw [norm_sub_rev]; exact hgrid E hE_abs
      exact ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (by simpa only [← Complex.sub_im] using hnorm_sym)
    linarith [hstab.2.2.2.2.2.2 hE19 hη_le]
  have hint_lower2 : (1634 / 1000 : ℝ) * s ≤ ∫ E in a₂..b₂, f E := by
    calc (1634 / 1000 : ℝ) * s = (b₂ - a₂) * (86 / 100) := by dsimp only [a₂, b₂]; ring
      _ = ∫ _ in a₂..b₂, (86 / 100 : ℝ) := by simp; ring
      _ ≤ ∫ E in a₂..b₂, f E := intervalIntegral.integral_mono_on (μ := volume) ha₂_le_b₂
          (continuous_const.intervalIntegrable a₂ b₂) (hf_cont.intervalIntegrable a₂ b₂) hf_lower
  have him_is : (n : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin n)),
      s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2) ≤ 5 / 4 := by
    have h1 := im_normalized_trace_resolvent_eq hH 0 hs
    simp only [Complex.ofReal_zero, zero_add] at h1; rw [← h1]
    have hstab0 := semicircleReal_zero_one_stability_bounds (E := 0) (by norm_num) hs
      (hs1.trans one_le_two)
    have him_m : (resolventTransform (semicircleReal 0 1) ((s : ℂ) * Complex.I)).im ≤ 1 := by
      simpa using hstab0.2.1
    have him_d : (((n : ℂ)⁻¹) * ((H.map Complex.ofReal - ((s : ℂ) * Complex.I) • 1)⁻¹).trace).im -
        (resolventTransform (semicircleReal 0 1) ((s : ℂ) * Complex.I)).im ≤ 1 / 4 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans
        (by simpa only [← Complex.sub_im] using hcoarse)
    linarith
  have hterm_out (i : Fin (Fintype.card (Fin n))) (hi : i ∉ S_in) :
      Real.arctan ((b₂ - hHh.eigenvalues₀ i) / η) -
        Real.arctan ((a₂ - hHh.eigenvalues₀ i) / η) ≤
        (19 / 10 * s) * (800 * η / s) * (s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2)) := by
    have hlam_ge : s ≤ |hHh.eigenvalues₀ i| := by
      by_contra hlt; push Not at hlt
      exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, abs_lt.mp hlt⟩)
    rw [← integral_poisson_kernel_eq_arctan (hHh.eigenvalues₀ i) a₂ b₂ hη]
    let C_out : ℝ := (800 * η / s) * (s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2))
    refine (intervalIntegral.integral_mono_on ha₂_le_b₂ ((hterm_cont i).intervalIntegrable a₂ b₂)
      (continuous_const.intervalIntegrable a₂ b₂)
      (f := fun E ↦ η / ((hHh.eigenvalues₀ i - E) ^ 2 + η ^ 2)) (g := fun _ ↦ C_out)
      fun E hE ↦ ?_).trans_eq (by
        simp only [intervalIntegral.integral_const, smul_eq_mul, a₂, b₂, C_out]; ring)
    dsimp only [a₂, b₂] at hE
    have hE_abs : |E| ≤ 19 / 20 * s := abs_le.mpr ⟨by linarith [hE.1], by linarith [hE.2]⟩
    have hdist : |hHh.eigenvalues₀ i| / 20 ≤ |hHh.eigenvalues₀ i - E| := by
      have h1 : |hHh.eigenvalues₀ i| - |E| ≤ |hHh.eigenvalues₀ i - E| :=
        sub_le_iff_le_add.mpr (by simpa using abs_add_le (hHh.eigenvalues₀ i - E) E)
      linarith
    have hsq1 : hHh.eigenvalues₀ i ^ 2 / 400 ≤ (hHh.eigenvalues₀ i - E) ^ 2 := by
      have h2 := pow_le_pow_left₀ (by positivity) hdist 2
      rw [div_pow, sq_abs, sq_abs] at h2; linarith
    have hsq2 : (hHh.eigenvalues₀ i ^ 2 + s ^ 2) / 800 ≤ (hHh.eigenvalues₀ i - E) ^ 2 + η ^ 2 := by
      have hs2 : s ^ 2 ≤ hHh.eigenvalues₀ i ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ hs.le hlam_ge 2
      nlinarith [sq_nonneg η]
    have hdiv : η / ((hHh.eigenvalues₀ i - E) ^ 2 + η ^ 2) ≤
        η / ((hHh.eigenvalues₀ i ^ 2 + s ^ 2) / 800) :=
      div_le_div_of_nonneg_left hη.le (by positivity) hsq2
    have hden_ne : hHh.eigenvalues₀ i ^ 2 + s ^ 2 ≠ 0 := by positivity
    refine hdiv.trans_eq ?_
    dsimp only [C_out]; rw [sub_zero]; field_simp [hs.ne', hden_ne]
  have hint_upper2 : ∫ E in a₂..b₂, f E ≤
      (n : ℝ)⁻¹ * (S_in.card : ℝ) * Real.pi + (160 / 1000 : ℝ) * s := by
    rw [hf_int a₂ b₂, ← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S_in)]
    have hfilt1 : Finset.univ.filter (· ∈ S_in) = S_in := by ext i; simp
    have hsum1 : ∑ i ∈ S_in, (Real.arctan ((b₂ - hHh.eigenvalues₀ i) / η) -
        Real.arctan ((a₂ - hHh.eigenvalues₀ i) / η)) ≤ (S_in.card : ℝ) * Real.pi := by
      calc ∑ i ∈ S_in, (Real.arctan ((b₂ - hHh.eigenvalues₀ i) / η) -
            Real.arctan ((a₂ - hHh.eigenvalues₀ i) / η))
          ≤ ∑ _i ∈ S_in, Real.pi := Finset.sum_le_sum fun i _ ↦ by
            linarith [Real.arctan_lt_pi_div_two ((b₂ - hHh.eigenvalues₀ i) / η),
              Real.neg_pi_div_two_lt_arctan ((a₂ - hHh.eigenvalues₀ i) / η)]
        _ = (S_in.card : ℝ) * Real.pi := by rw [Finset.sum_const, nsmul_eq_mul]
    have hsum2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (· ∉ S_in),
        (Real.arctan ((b₂ - hHh.eigenvalues₀ i) / η) -
          Real.arctan ((a₂ - hHh.eigenvalues₀ i) / η)) ≤ (160 / 1000 : ℝ) * s := by
      have h1 : ∑ i ∈ Finset.univ.filter (· ∉ S_in),
          (Real.arctan ((b₂ - hHh.eigenvalues₀ i) / η) -
            Real.arctan ((a₂ - hHh.eigenvalues₀ i) / η)) ≤
          ((19 / 10 * s) * (800 * η / s)) * ∑ i : Fin (Fintype.card (Fin n)),
            s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2) := by
        calc ∑ i ∈ Finset.univ.filter (· ∉ S_in),
              (Real.arctan ((b₂ - hHh.eigenvalues₀ i) / η) -
                Real.arctan ((a₂ - hHh.eigenvalues₀ i) / η))
            ≤ ∑ i ∈ Finset.univ.filter (· ∉ S_in), ((19 / 10 * s) * (800 * η / s) *
                (s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2))) :=
              Finset.sum_le_sum fun i hi ↦ hterm_out i (Finset.mem_filter.mp hi).2
          _ ≤ ∑ i : Fin (Fintype.card (Fin n)), ((19 / 10 * s) * (800 * η / s) *
                (s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2))) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ ↦ by positivity
          _ = _ := by rw [← Finset.mul_sum]
      have hcoef : (19 / 10 * s) * (800 * η / s) = 19 / 150 * s := by
        dsimp only [η]; field_simp [hs.ne']; ring
      have h2 : (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (· ∉ S_in),
          (Real.arctan ((b₂ - hHh.eigenvalues₀ i) / η) -
            Real.arctan ((a₂ - hHh.eigenvalues₀ i) / η)) ≤
          (19 / 150 * s) * ((n : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin n)),
            s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2)) := by
        calc (n : ℝ)⁻¹ * _ ≤ (n : ℝ)⁻¹ * (((19 / 10 * s) * (800 * η / s)) *
              ∑ i : Fin (Fintype.card (Fin n)), s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hn_pos.le)
          _ = (19 / 150 * s) * ((n : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin n)),
              s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2)) := by rw [hcoef]; ring
      calc (n : ℝ)⁻¹ * ∑ i ∈ Finset.univ.filter (· ∉ S_in), _
          ≤ (19 / 150 * s) * ((n : ℝ)⁻¹ * ∑ i : Fin (Fintype.card (Fin n)),
              s / ((hHh.eigenvalues₀ i - 0) ^ 2 + s ^ 2)) := h2
        _ ≤ (19 / 150 * s) * (5 / 4) := by gcongr
        _ ≤ (160 / 1000 : ℝ) * s := by linarith
    rw [hfilt1, mul_add]
    linarith [mul_le_mul_of_nonneg_left hsum1 (inv_nonneg.mpr hn_pos.le)]
  have hlower_ratio : Real.pi⁻¹ ≤ (symmEigCount hH (-s) s : ℝ) / ((n : ℝ) * s) := by
    have hmul : (1474 / 1000 : ℝ) * ((n : ℝ) * s) ≤ (S_in.card : ℝ) * Real.pi := by
      have h1 : (1474 / 1000 : ℝ) * s ≤ (n : ℝ)⁻¹ * (S_in.card : ℝ) * Real.pi := by
        linarith [hint_lower2, hint_upper2]
      have h2 := mul_le_mul_of_nonneg_left h1 hn_pos.le
      have h2' : (1474 / 1000 : ℝ) * ((n : ℝ) * s) = (n : ℝ) * (1474 / 1000 * s) := by ring
      have h3' : (n : ℝ) * ((n : ℝ)⁻¹ * (S_in.card : ℝ) * Real.pi) = (S_in.card : ℝ) * Real.pi := by
        field_simp [hn_pos.ne']
      linarith
    rw [← hS_in_card, le_div_iff₀ (by positivity)]
    calc Real.pi⁻¹ * ((n : ℝ) * s)
        = (1 * ((n : ℝ) * s)) / Real.pi := by ring
      _ ≤ (1474 / 1000 * ((n : ℝ) * s)) / Real.pi := by gcongr; norm_num
      _ ≤ (S_in.card : ℝ) := (div_le_iff₀ Real.pi_pos).mpr hmul
  rw [abs_sub_le_iff]; constructor <;> linarith

/-- **Under standard Lean axioms, microscopic Erdős--Schlein--Yau eigenvalue counting
(`\label{lem:ESY}`)**,
with the `> π⁻¹` erratum repair replacing `> π` on line 1311 of `RSM3-pi-Revised-3.tex`:
for $A \sim \mathrm{Sym}_n(\mu)$ ($\mu \in \Gamma_B$) and $t \in [C_{\mathrm{esy}}
\max(1, \log n) / \sqrt{n}, \sqrt{n}]$,
$\mathbb{P}(|N_A(-t, t) / (\sqrt{n} t) - 2 \pi^{-1}| > \pi^{-1}) \le 2 \exp(-c_{\mathrm{esy}} t
\sqrt{n})$. -/
theorem HasSymmEntryLaw.measureReal_esy_counting_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} (hn : 1 ≤ n) {A : Ω → Matrix (Fin n) (Fin n) ℝ} {μ : Measure ℝ} {P : Measure Ω}
    {B : ℝ} (hA : HasSymmEntryLaw A μ P) (hμ : IsSubgaussianUnitVar id μ B) {t : ℝ}
    (ht_lo : (80 * 480000000 * (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2)) *
        max 1 (Real.log n) / Real.sqrt n ≤ t)
    (ht_hi : t ≤ Real.sqrt n) :
    P.real {ω | Real.pi⁻¹ <
        |(symmEigCount (hA.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ≤
      2 * Real.exp (-((2 * 480000000 * (300000 * 4 * 16416 * (32 * B ^ 2) ^ 2))⁻¹ *
        t * Real.sqrt n)) := by
  have : IsProbabilityMeasure P := hA.isProbabilityMeasure
  have hB2_ge : (1 / 2 : ℝ) ≤ B ^ 2 := by
    have h1 := (div_le_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hμ.one_div_sqrt_two_le
    nlinarith [Real.sq_sqrt two_pos.le]
  set C_boot : ℝ := 300000 * 4 * 16416 * (32 * B ^ 2) ^ 2
  set C_esy : ℝ := 80 * 480000000 * C_boot
  set c_esy : ℝ := (2 * 480000000 * C_boot)⁻¹
  have hC_boot : 1 ≤ C_boot := by dsimp only [C_boot]; nlinarith [hB2_ge]
  have hC_esy : 1 ≤ C_esy := by dsimp only [C_esy]; linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  have ht_sqrt : C_esy * max 1 (Real.log n) ≤ t * Real.sqrt n :=
    (div_le_iff₀ hsqrt_pos).mp ht_lo
  have ht_pos : 0 < t :=
    pos_of_mul_pos_left ((by positivity : 0 < C_esy * max 1 (Real.log n)).trans_le ht_sqrt)
      hsqrt_pos.le
  let s : ℝ := t / Real.sqrt n
  have hs_pos : 0 < s := div_pos ht_pos hsqrt_pos
  have hs_le1 : s ≤ 1 := (div_le_one hsqrt_pos).mpr ht_hi
  have hns_eq : (n : ℝ) * s = t * Real.sqrt n := by
    dsimp only [s]
    calc (n : ℝ) * (t / Real.sqrt n) = (Real.sqrt n * Real.sqrt n) * (t / Real.sqrt n) := by
          rw [Real.mul_self_sqrt hn_pos.le]
      _ = t * Real.sqrt n := by field_simp [hsqrt_pos.ne']
  have hs_ge_inv_n : (n : ℝ)⁻¹ ≤ s := by
    rw [inv_le_iff_one_le_mul₀ hn_pos, mul_comm s, hns_eq]
    exact (one_le_mul_of_one_le_of_one_le hC_esy (le_max_left _ _)).trans ht_sqrt
  let η : ℝ := s / 12000
  have hη_pos : 0 < η := by positivity
  have hη_le2 : η ≤ 2 := by dsimp only [η]; linarith
  let hstep : ℝ := η ^ 2 / 400
  have hstep_pos : 0 < hstep := by positivity
  let K : ℕ := Nat.ceil ((21 / 10 : ℝ) * s / hstep) + 1
  have hK_pos : 0 < K := Nat.succ_pos _
  let δ_grid : ℝ := (21 / 10 : ℝ) * s / (K : ℝ)
  have hδ_grid_pos : 0 < δ_grid := by positivity
  have hδ_grid_le : δ_grid ≤ hstep := by
    have hK_ge : (21 / 10 : ℝ) * s / hstep ≤ (K : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    dsimp only [δ_grid]; rw [div_le_iff₀ (Nat.cast_pos.mpr hK_pos)]
    exact ((div_le_iff₀ hstep_pos).mp hK_ge).trans_eq (mul_comm _ _)
  let Egrid : Fin (K + 1) → ℝ := fun j ↦ -(21 / 20 : ℝ) * s + (j.1 : ℝ) * δ_grid
  have hEgrid_abs (j : Fin (K + 1)) : |Egrid j| ≤ 21 / 20 := by
    have hj : (j.1 : ℝ) ≤ K := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hK_eq : (K : ℝ) * δ_grid = 21 / 10 * s := by
      dsimp only [δ_grid]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
    have h1 : -(21 / 20 : ℝ) ≤ Egrid j := by
      have : 0 ≤ (j.1 : ℝ) * δ_grid := mul_nonneg (Nat.cast_nonneg _) hδ_grid_pos.le
      dsimp only [Egrid]; linarith
    have h2 : Egrid j ≤ 21 / 20 := by
      calc Egrid j ≤ -(21 / 20 : ℝ) * s + (K : ℝ) * δ_grid := by dsimp only [Egrid]; gcongr
        _ = (21 / 20 : ℝ) * s := by rw [hK_eq]; ring
        _ ≤ 21 / 20 := by linarith
    exact abs_le.mpr ⟨h1, h2⟩
  let H : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω ↦ (Real.sqrt n)⁻¹ • A ω
  let badGrid : Fin (K + 1) → Set Ω := fun j ↦
    let z : ℂ := (Egrid j : ℂ) + (η : ℂ) * Complex.I
    {ω | (1 / 200 : ℝ) < ‖((n : ℂ)⁻¹) * ((H ω).map Complex.ofReal - z • 1)⁻¹.trace -
      resolventTransform (semicircleReal 0 1) z‖}
  let badCoarse : Set Ω :=
    let z : ℂ := (s : ℂ) * Complex.I
    {ω | (1 / 4 : ℝ) < ‖((n : ℂ)⁻¹) * ((H ω).map Complex.ofReal - z • 1)⁻¹.trace -
      resolventTransform (semicircleReal 0 1) z‖}
  have hsub : {ω | Real.pi⁻¹ <
      |(symmEigCount (hA.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ⊆
      badCoarse ∪ ⋃ j : Fin (K + 1), badGrid j := by
    intro ω hω; by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists, badCoarse, badGrid,
      Set.mem_ofPred_eq, not_lt] at hnot
    have hH_symm : (H ω).IsSymm := by ext a b; simp [H, (hA.isSymm ω).apply a b]
    have hgrid (E : ℝ) (hE : |E| ≤ 21 / 20 * s) :
        ‖((n : ℂ)⁻¹) * ((H ω).map Complex.ofReal -
            (((E : ℂ) + (η : ℂ) * Complex.I) • 1))⁻¹.trace -
          resolventTransform (semicircleReal 0 1) ((E : ℂ) + (η : ℂ) * Complex.I)‖ ≤ 1 / 100 := by
      have hE_lo : -(21 / 20 : ℝ) * s ≤ E := by linarith [(abs_le.mp hE).1]
      have hE_hi : E ≤ (21 / 20 : ℝ) * s := (abs_le.mp hE).2
      obtain ⟨j, hj_dist⟩ : ∃ j : Fin (K + 1), |E - Egrid j| ≤ δ_grid := by
        by_cases htop : E = 21 / 20 * s
        · refine ⟨⟨K, Nat.lt_succ_self K⟩, ?_⟩
          have hK_eq : (K : ℝ) * δ_grid = 21 / 10 * s := by
            dsimp only [δ_grid]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
          have hE_eq : Egrid ⟨K, Nat.lt_succ_self K⟩ = 21 / 20 * s := by
            dsimp only [Egrid]; rw [hK_eq]; ring
          rw [htop, hE_eq, sub_self, abs_zero]; exact hδ_grid_pos.le
        · have hlt : E < 21 / 20 * s := lt_of_le_of_ne hE_hi htop
          let q : ℝ := (E + 21 / 20 * s) / δ_grid
          have hq_nn : 0 ≤ q := div_nonneg (by linarith) hδ_grid_pos.le
          have hq_lt : q < K := by
            have hK_eq : (K : ℝ) * δ_grid = 21 / 10 * s := by
              dsimp only [δ_grid]; field_simp [(Nat.cast_pos.mpr hK_pos).ne']
            dsimp only [q]; rw [div_lt_iff₀ hδ_grid_pos, hK_eq]; linarith
          let j₀ : ℕ := Nat.floor q
          have hj₀_lt : j₀ < K := by
            by_contra hge; push Not at hge
            have : (K : ℝ) ≤ q := (Nat.cast_le.mpr hge).trans (Nat.floor_le hq_nn); linarith
          refine ⟨⟨j₀, Nat.lt_succ_of_lt hj₀_lt⟩, ?_⟩
          have h1 : 0 ≤ E - Egrid ⟨j₀, Nat.lt_succ_of_lt hj₀_lt⟩ := by
            dsimp only [Egrid]
            have := mul_le_mul_of_nonneg_right (Nat.floor_le hq_nn) hδ_grid_pos.le
            dsimp only [q] at this; rw [div_mul_cancel₀ _ hδ_grid_pos.ne'] at this; linarith
          have h2 : E - Egrid ⟨j₀, Nat.lt_succ_of_lt hj₀_lt⟩ ≤ δ_grid := by
            dsimp only [Egrid]
            have := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one q) hδ_grid_pos
            dsimp only [q] at this; rw [div_mul_cancel₀ _ hδ_grid_pos.ne'] at this; linarith
          exact abs_le.mpr ⟨by linarith, h2⟩
      have hlip1 := norm_normalized_trace_resolvent_sub_le hH_symm (E₁ := E) (E₂ := Egrid j) hη_pos
      have hlip2 := norm_resolventTransform_sub_le (semicircleReal 0 1) (E₁ := E) (E₂ := Egrid j)
        hη_pos
      have hlip_comb : 2 * |E - Egrid j| / η ^ 2 ≤ 1 / 200 := by
        calc 2 * |E - Egrid j| / η ^ 2 ≤ 2 * δ_grid / η ^ 2 := by gcongr
          _ ≤ 2 * hstep / η ^ 2 := by gcongr
          _ = 1 / 200 := by dsimp only [hstep]; field_simp [hη_pos.ne']; ring
      let z := (E : ℂ) + (η : ℂ) * Complex.I
      let zj := (Egrid j : ℂ) + (η : ℂ) * Complex.I
      let sE := ((n : ℂ)⁻¹) * ((H ω).map Complex.ofReal - z • 1)⁻¹.trace
      let sj := ((n : ℂ)⁻¹) * ((H ω).map Complex.ofReal - zj • 1)⁻¹.trace
      let mE := resolventTransform (semicircleReal 0 1) z
      let mj := resolventTransform (semicircleReal 0 1) zj
      have htri : ‖sE - mE‖ ≤ ‖sE - sj‖ + (‖sj - mj‖ + ‖mj - mE‖) :=
        (norm_sub_le_norm_sub_add_norm_sub sE sj mE).trans
          (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub sj mj mE))
      have hlip1' : ‖sE - sj‖ ≤ |E - Egrid j| / η ^ 2 := hlip1
      have hmj_mE : ‖mj - mE‖ ≤ |E - Egrid j| / η ^ 2 := by rw [norm_sub_rev]; exact hlip2
      have hgrid_j : ‖sj - mj‖ ≤ 1 / 200 := hnot.2 j
      change ‖sE - mE‖ ≤ 1 / 100
      linarith [show |E - Egrid j| / η ^ 2 + |E - Egrid j| / η ^ 2 =
        2 * |E - Egrid j| / η ^ 2 by ring]
    have hcount := esy_counting_of_resolvent_bounds hn hH_symm hs_pos hs_le1 hgrid hnot.1
    have hcard_eq : symmEigCount (hA.isSymm ω) (-t) t = symmEigCount hH_symm (-s) s := by
      rw [symmEigCount_neg_eq_card_singularValues_lt, symmEigCount_neg_eq_card_singularValues_lt]
      congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hsv : (H ω).toEuclideanLin.singularValues (i : ℕ) =
          (Real.sqrt n)⁻¹ * (A ω).toEuclideanLin.singularValues (i : ℕ) := by
        dsimp only [H]; rw [singularValues_smul_eq_abs_mul, abs_of_nonneg (by positivity)]
      rw [hsv, show s = (Real.sqrt n)⁻¹ * t by dsimp only [s]; ring]
      exact (mul_lt_mul_iff_right₀ (inv_pos.mpr hsqrt_pos)).symm
    have hns_nt : Real.sqrt n * t = (n : ℝ) * s := by rw [hns_eq]; ring
    rw [Set.mem_ofPred_eq, hcard_eq, hns_nt] at hω; linarith
  have hlog_grid : C_boot * max 1 (Real.log n) ≤ (1 / 200 : ℝ) ^ 2 * ((n : ℝ) * η) := by
    have h1 : (1 / 200 : ℝ) ^ 2 * ((n : ℝ) * η) = (480000000 : ℝ)⁻¹ * (t * Real.sqrt n) := by
      rw [← hns_eq]; dsimp only [η]; ring
    rw [h1]
    have h2 : (80 : ℝ) * (C_boot * max 1 (Real.log n)) ≤ (480000000 : ℝ)⁻¹ * (t * Real.sqrt n) := by
      have : C_esy = 80 * 480000000 * C_boot := rfl
      rw [this] at ht_sqrt; linarith
    have hnn : 0 ≤ C_boot * max 1 (Real.log n) := by positivity
    linarith
  have hgrid_prob (j : Fin (K + 1)) :
      P.real (badGrid j) ≤ 2 * Real.exp (-(2 * c_esy * t * Real.sqrt n)) := by
    have hboot :=
      HasSymmEntryLaw.measureReal_normalized_trace_resolvent_sub_semicircleReal_gt_le hn hA hμ
        (E := Egrid j) (η := η) (δ := 1 / 200) (hEgrid_abs j) hη_pos hη_le2
        (by norm_num) (by norm_num) hlog_grid
    refine hboot.trans_eq ?_
    have hη_eq : (n : ℝ) * η = (t * Real.sqrt n) / 12000 := by
      rw [← hns_eq]; dsimp only [η]; ring
    congr 2; rw [hη_eq]; dsimp only [C_boot, c_esy]; ring
  have hlog_coarse : C_boot * max 1 (Real.log n) ≤ (1 / 4 : ℝ) ^ 2 * ((n : ℝ) * s) :=
    hlog_grid.trans (by dsimp only [η]; nlinarith [mul_pos hn_pos hs_pos])
  have hcoarse_prob : P.real badCoarse ≤ 2 * Real.exp (-(2 * c_esy * t * Real.sqrt n)) := by
    have hboot :=
      HasSymmEntryLaw.measureReal_normalized_trace_resolvent_sub_semicircleReal_gt_le hn hA hμ
        (E := 0) (η := s) (δ := 1 / 4) (by norm_num) hs_pos (hs_le1.trans one_le_two)
        (by norm_num) (by norm_num) hlog_coarse
    have hset : badCoarse = {ω | (1 / 4 : ℝ) < ‖((n : ℂ)⁻¹) *
        ((((((Real.sqrt n)⁻¹ • A ω).map Complex.ofReal) -
          (((0 : ℂ) + (s : ℂ) * Complex.I) • 1))⁻¹).trace) -
        resolventTransform (semicircleReal 0 1) ((0 : ℂ) + (s : ℂ) * Complex.I)‖} := by
      ext ω; simp [badCoarse, H]
    rw [hset]
    refine hboot.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg ?_)) zero_le_two)
    rw [hns_eq]
    have hpos_t : 0 ≤ C_boot⁻¹ * (t * Real.sqrt n) := by positivity
    calc 2 * c_esy * t * Real.sqrt n = (480000000 : ℝ)⁻¹ * (C_boot⁻¹ * (t * Real.sqrt n)) := by
          dsimp only [c_esy, C_boot]; field_simp
      _ ≤ (1 / 4 : ℝ) ^ 2 * (C_boot⁻¹ * (t * Real.sqrt n)) := by linarith
      _ = C_boot⁻¹ * (1 / 4) ^ 2 * (t * Real.sqrt n) := by ring
  have hK_bound : (K + 2 : ℝ) ≤ 2 ^ 37 * (n : ℝ) := by
    have hceil : (K : ℝ) ≤ 120960000000 / s + 2 := by
      have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (21 / 10 : ℝ) * s / hstep)).le
      have h2 : (21 / 10 : ℝ) * s / hstep = 120960000000 / s := by
        dsimp only [hstep, η]; field_simp [hs_pos.ne']; ring
      have hK_cast : (K : ℝ) = ((Nat.ceil ((21 / 10 : ℝ) * s / hstep) : ℕ) : ℝ) + 1 := by
        dsimp only [K]; push_cast; ring
      linarith
    have hinv_s : 120960000000 / s ≤ 120960000000 * (n : ℝ) := by
      rw [div_eq_mul_inv]
      have hinv : s⁻¹ ≤ (n : ℝ) := by
        rw [inv_le_iff_one_le_mul₀ hs_pos, hns_eq]
        exact (one_le_mul_of_one_le_of_one_le hC_esy (le_max_left _ _)).trans ht_sqrt
      gcongr
    have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hpref : ((K + 2 : ℝ) * 2) ≤ Real.exp (39 * max 1 (Real.log n)) := by
    have h2_38 : (2 : ℝ) ^ 38 ≤ Real.exp 38 := by
      rw [show Real.exp 38 = Real.exp 1 ^ 38 by rw [← Real.exp_nat_mul]; norm_num]
      exact pow_le_pow_left₀ zero_le_two (by linarith [Real.add_one_le_exp (1 : ℝ)]) 38
    calc ((K + 2 : ℝ) * 2) ≤ 2 ^ 38 * (n : ℝ) := by linarith
      _ ≤ Real.exp 38 * Real.exp (Real.log n) := by rw [Real.exp_log hn_pos]; gcongr
      _ = Real.exp (38 + Real.log n) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (39 * max 1 (Real.log n)) := Real.exp_le_exp.mpr
          (by linarith [le_max_left (1 : ℝ) (Real.log n), le_max_right (1 : ℝ) (Real.log n)])
  have hexp_drop : 39 * max 1 (Real.log n) - 2 * c_esy * t * Real.sqrt n ≤
      -(c_esy * t * Real.sqrt n) := by
    have hc_ge : 40 * max 1 (Real.log n) ≤ c_esy * t * Real.sqrt n := by
      have h1 : 40 * max 1 (Real.log n) ≤ (t * Real.sqrt n) * c_esy := by
        dsimp only [c_esy]; rw [le_mul_inv_iff₀ (by positivity)]
        linarith [show C_esy = 80 * 480000000 * C_boot from rfl]
      linarith
    linarith [le_max_left (1 : ℝ) (Real.log n)]
  calc P.real {ω | Real.pi⁻¹ <
          |(symmEigCount (hA.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|}
      ≤ P.real (badCoarse ∪ ⋃ j : Fin (K + 1), badGrid j) :=
        measureReal_mono hsub (measure_ne_top P _)
    _ ≤ P.real badCoarse + ∑ j : Fin (K + 1), P.real (badGrid j) :=
        (measureReal_union_le _ _).trans (add_le_add le_rfl (measureReal_iUnion_fintype_le _))
    _ ≤ 2 * Real.exp (-(2 * c_esy * t * Real.sqrt n)) +
          ∑ _j : Fin (K + 1), 2 * Real.exp (-(2 * c_esy * t * Real.sqrt n)) :=
        add_le_add hcoarse_prob (Finset.sum_le_sum fun j _ ↦ hgrid_prob j)
    _ = ((K + 2 : ℝ) * 2) * Real.exp (-(2 * c_esy * t * Real.sqrt n)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; push_cast; ring
    _ ≤ Real.exp (39 * max 1 (Real.log n)) * Real.exp (-(2 * c_esy * t * Real.sqrt n)) :=
        mul_le_mul_of_nonneg_right hpref (Real.exp_pos _).le
    _ = Real.exp (39 * max 1 (Real.log n) - 2 * c_esy * t * Real.sqrt n) := by
        rw [← Real.exp_add, sub_eq_add_neg]
    _ ≤ 2 * Real.exp (-(c_esy * t * Real.sqrt n)) := by
        linarith [Real.exp_le_exp.mpr hexp_drop, Real.exp_pos (-(c_esy * t * Real.sqrt n))]

/-- **Microscopic Erdős--Schlein--Yau eigenvalue counting hypothesis** (`\label{lem:ESY}`,
with the `> π⁻¹` erratum fix replacing `> π` on line 1311 of `RSM3-pi-Revised-3.tex`):
for all $t \in [C_{\mathrm{esy}} n^{-1/2}, n^{1/2}]$,
$\mathbb{P}(|N_A(-t, t) / (\sqrt{n} t) - 2 \pi^{-1}| > \pi^{-1}) \le
C_0 \exp(-c_1 (t^2 n)^{1/4})$. -/
@[expose] def HasMicroESYCounting {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) (C₀ C_esy c₁ : ℝ) : Prop :=
  0 < C₀ ∧ 0 < C_esy ∧ 0 < c₁ ∧ ∃ hSym : ∀ ω, (A ω).IsSymm,
    ∀ t : ℝ, C_esy / Real.sqrt n ≤ t → t ≤ Real.sqrt n →
      P.real {ω | Real.pi⁻¹ <
        |(symmEigCount (hSym ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ≤
        C₀ * Real.exp (-(c₁ * (t ^ 2 * n) ^ ((1 : ℝ) / 4)))

/-- Definitional unfolding of `ProbabilityTheory.HasMicroESYCounting`. -/
theorem hasMicroESYCounting_def {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) (C₀ C_esy c₁ : ℝ) :
    HasMicroESYCounting A P C₀ C_esy c₁ =
      (0 < C₀ ∧ 0 < C_esy ∧ 0 < c₁ ∧ ∃ hSym : ∀ ω, (A ω).IsSymm,
        ∀ t : ℝ, C_esy / Real.sqrt n ≤ t → t ≤ Real.sqrt n →
          P.real {ω | Real.pi⁻¹ <
            |(symmEigCount (hSym ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ≤
            C₀ * Real.exp (-(c₁ * (t ^ 2 * n) ^ ((1 : ℝ) / 4)))) := rfl

/-- Characterization of `ProbabilityTheory.HasMicroESYCounting`. -/
@[simp, grind =]
theorem hasMicroESYCounting_iff {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (A : Ω → Matrix (Fin n) (Fin n) ℝ) (P : Measure Ω) (C₀ C_esy c₁ : ℝ) :
    HasMicroESYCounting A P C₀ C_esy c₁ ↔
      0 < C₀ ∧ 0 < C_esy ∧ 0 < c₁ ∧ ∃ hSym : ∀ ω, (A ω).IsSymm,
        ∀ t : ℝ, C_esy / Real.sqrt n ≤ t → t ≤ Real.sqrt n →
          P.real {ω | Real.pi⁻¹ <
            |(symmEigCount (hSym ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ≤
            C₀ * Real.exp (-(c₁ * (t ^ 2 * n) ^ ((1 : ℝ) / 4))) := Iff.rfl

theorem HasMicroESYCounting.hC₀ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {A : Ω →
    Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {C₀ C_esy c₁ : ℝ}
    (h : HasMicroESYCounting A P C₀ C_esy c₁) : 0 < C₀ := h.1

theorem HasMicroESYCounting.hC_esy {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {A : Ω →
    Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {C₀ C_esy c₁ : ℝ}
    (h : HasMicroESYCounting A P C₀ C_esy c₁) : 0 < C_esy := h.2.1

theorem HasMicroESYCounting.hc₁ {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {A : Ω →
    Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {C₀ C_esy c₁ : ℝ}
    (h : HasMicroESYCounting A P C₀ C_esy c₁) : 0 < c₁ := h.2.2.1

theorem HasMicroESYCounting.isSymm {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {A : Ω →
    Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {C₀ C_esy c₁ : ℝ}
    (h : HasMicroESYCounting A P C₀ C_esy c₁) (ω : Ω) : (A ω).IsSymm := h.2.2.2.choose ω

theorem HasMicroESYCounting.bound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] {A : Ω →
    Matrix (Fin n) (Fin n) ℝ} {P : Measure Ω} {C₀ C_esy c₁ : ℝ}
    (h : HasMicroESYCounting A P C₀ C_esy c₁) {t : ℝ}
    (ht_lo : C_esy / Real.sqrt n ≤ t) (ht_hi : t ≤ Real.sqrt n) :
    P.real {ω | Real.pi⁻¹ <
        |(symmEigCount (h.isSymm ω) (-t) t : ℝ) / (Real.sqrt n * t) - 2 * Real.pi⁻¹|} ≤
      C₀ * Real.exp (-(c₁ * (t ^ 2 * n) ^ ((1 : ℝ) / 4))) :=
  h.2.2.2.choose_spec t ht_lo ht_hi

/-- Positive witness: `HasMicroESYCounting` holds vacuously when `n < C_esy` (empty scale
interval). -/
theorem hasMicroESYCounting_of_lt {n : ℕ} (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hSym : ∀ ω, (A ω).IsSymm) (P : Measure Ω)
    {C₀ C_esy c₁ : ℝ} (hC₀ : 0 < C₀) (hc₁ : 0 < c₁) (hgt : (n : ℝ) < C_esy) :
    HasMicroESYCounting A P C₀ C_esy c₁ := by
  refine ⟨hC₀, (Nat.cast_nonneg n).trans_lt hgt, hc₁, hSym, fun _ ht_lo ht_hi ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hmul : C_esy ≤ Real.sqrt n * Real.sqrt n :=
    (div_le_iff₀ (Real.sqrt_pos.mpr hn_pos)).mp (ht_lo.trans ht_hi)
  rw [Real.mul_self_sqrt hn_pos.le] at hmul; linarith

/-- Negative witness on `[Nontrivial]` `Matrix (Fin 2) (Fin 2) ℝ`: the deterministic zero matrix
has all eigenvalues at `0`, violating `HasMicroESYCounting` at `C₀ = 1 / 2`, `C_esy = 1`,
`c₁ = 1 / 4`. -/
theorem not_hasMicroESYCounting_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] :
    ¬ HasMicroESYCounting (fun _ : Ω ↦ (0 : Matrix (Fin 2) (Fin 2) ℝ)) P (1 / 2) 1 (1 / 4) := by
  intro h
  have ht_lo : (1 : ℝ) / Real.sqrt (2 : ℕ) ≤ 1 :=
    div_le_one_of_le₀ (Real.one_le_sqrt.mpr (by norm_num)) (Real.sqrt_nonneg _)
  have hbd := h.bound ht_lo (Real.one_le_sqrt.mpr (by norm_num))
  have hcard : ∀ ω : Ω, symmEigCount (h.isSymm ω) (-1) 1 = 2 := fun ω ↦ by
    rw [symmEigCount_neg_eq_card_singularValues_lt, Finset.filter_true_of_mem (by
      intro i _
      have := Matrix.singularValues_le_l2_opNorm (0 : Matrix (Fin 2) (Fin 2) ℝ) i
      rw [norm_zero] at this; linarith), Finset.card_univ, Fintype.card_fin]
  have hgt : Real.pi⁻¹ < |(2 : ℝ) / (Real.sqrt 2 * 1) - 2 * Real.pi⁻¹| := by
    have hpi_inv : Real.pi⁻¹ < 1 / 3 :=
      inv_lt_of_inv_lt₀ (by norm_num) (by simpa using Real.pi_gt_three)
    have hsqrt2 : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sq_sqrt zero_le_two]
    have hdiv : (4 / 3 : ℝ) < 2 / (Real.sqrt 2 * 1) := by
      rw [mul_one, lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)]; linarith
    exact (by linarith : Real.pi⁻¹ < 2 / (Real.sqrt 2 * 1) - 2 * Real.pi⁻¹).trans_le (le_abs_self _)
  have hev : {ω : Ω | Real.pi⁻¹ < |(symmEigCount (h.isSymm ω) (-1) 1 : ℝ) /
      (Real.sqrt (2 : ℕ) * 1) - 2 * Real.pi⁻¹|} = Set.univ := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, hcard ω]; simpa using hgt
  rw [hev] at hbd; simp only [Measure.real, measure_univ, ENNReal.toReal_one] at hbd
  linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity :
    (0 : ℝ) ≤ (1 / 4 : ℝ) * ((1 : ℝ) ^ 2 * 2) ^ ((1 : ℝ) / 4)))]

end ESYCounting

end ProbabilityTheory
