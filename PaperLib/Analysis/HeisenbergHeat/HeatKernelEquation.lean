/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.HeisenbergHeat.GaveauHulanicki

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Smoothness, Heat Equation, Unit Mass, and Minimum Principle for the Gaveau–Hulanicki Kernel

This module establishes the first half of the analytic theory of the Gaveau–Hulanicki heat kernel
`HeisenbergGroupN.heisenbergHeatKernel` on the $n$-dimensional Heisenberg group ($n \ge 1$):
1. frequency-variable integral representation ($s = 4 t \lambda$);
2. joint $C^\infty$ smoothness on $(0, \infty) \times \mathbf{H}_n$ and joint measurability;
3. exact heat equation $\partial_t h_t = \Delta_{\mathrm{H}} h_t$ on
   $(0, \infty) \times \mathbf{H}_n$;
4. unit mass $\int_{\mathbf{H}_n} h_t(\eta)\,d\eta = 1$ via Gaussian Fubini and 1D Fourier
   inversion;
5. parabolic minimum principle on $\mathbf{H}_n$ and left-to-right convolution symmetry.

## Main declarations

- `HeisenbergGroupN.heisenbergHeatKernel_eq_freq_integral`,
  `HeisenbergGroupN.heisenbergHeatKernel_eq_freq_cos_integral`
- `HeisenbergGroupN.contDiffOn_heisenbergHeatKernel`,
  `HeisenbergGroupN.contDiffAt_heisenbergHeatKernel`,
  `HeisenbergGroupN.contDiff_heisenbergHeatKernel_space`,
  `HeisenbergGroupN.contDiffOn_heisenbergHeatKernel_time`,
  `HeisenbergGroupN.continuousOn_heisenbergHeatKernel_prod`,
  `HeisenbergGroupN.measurable_heisenbergHeatKernel_prod`,
  `HeisenbergGroupN.measurable_heisenbergHeatKernel_shift`
- `HeisenbergGroupN.heatEq_heisenbergHeatKernel`,
  `HeisenbergGroupN.integral_heisenbergHeatKernel`
- `HeisenbergGroupN.parabolic_nonneg_of_heatEq`,
  `HeisenbergGroupN.integral_mul_heisenbergHeatKernel_eq_right`
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform Real

namespace HeisenbergGroupN

/-! ### 1. Frequency-Variable Representation and Smoothness -/

section FrequencyAndSmoothness

private abbrev ProdSpace (n : ℕ) :=
  EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ

private theorem sinh_ne_zero_of_ne_zero {x : ℝ} (hx : x ≠ 0) : Real.sinh x ≠ 0 := by
  intro h
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have := Real.sinh_strictMono hlt; rw [Real.sinh_zero] at this; linarith
  · have := Real.sinh_strictMono hgt; rw [Real.sinh_zero] at this; linarith

private theorem prefactor_cancel (n : ℕ) {t : ℝ} (ht : 0 < t) :
    1 / (2 * (4 * π * t) ^ (n + 1)) * (4 * t) * (4 * t) ^ n = 1 / (2 * π ^ (n + 1)) := by
  have h4t : 4 * t ≠ 0 := by linarith
  have hpi : π ^ (n + 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  rw [show 4 * π * t = (4 * t) * π by ring, mul_pow, pow_succ]
  field_simp

/-- Frequency-variable complex integral representation ($s = 4 t \lambda$) of the Gaveau–Hulanicki
heat kernel for $t > 0$. -/
theorem heisenbergHeatKernel_eq_freq_integral (n : ℕ) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      (1 / (2 * π ^ (n + 1))) *
        (∫ lam : ℝ,
          Complex.exp (Complex.I * (lam : ℂ) * (η.τ : ℂ) -
            ((lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
              (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) : ℝ) : ℂ)) *
          ((lam / Real.sinh (4 * t * lam) : ℝ) : ℂ) ^ n).re := by
  rw [heisenbergHeatKernel_eq_gh ht]
  have h4t : (0 : ℝ) < 4 * t := by linarith
  have hsub : ∫ s : ℝ, ghIntegrand n t η (s : ℂ) =
      (4 * t : ℝ) • ∫ lam : ℝ, ghIntegrand n t η ((4 * t * lam : ℝ) : ℂ) := by
    rw [Measure.integral_comp_mul_left (fun s : ℝ ↦ ghIntegrand n t η (s : ℂ)) (4 * t),
      abs_of_pos (inv_pos.mpr h4t), smul_inv_smul₀ h4t.ne']
  have hfac : ∀ᵐ lam : ℝ, ghIntegrand n t η ((4 * t * lam : ℝ) : ℂ) =
      ((4 * t) ^ n : ℝ) •
        (Complex.exp (Complex.I * (lam : ℂ) * (η.τ : ℂ) -
          ((lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
            (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) : ℝ) : ℂ)) *
        ((lam / Real.sinh (4 * t * lam) : ℝ) : ℂ) ^ n) := by
    filter_upwards [show ∀ᵐ lam : ℝ, lam ≠ 0 by rw [ae_iff]; simp] with lam hlam
    have hs : 4 * t * lam ≠ 0 := mul_ne_zero h4t.ne' hlam
    rw [ghIntegrand_ofReal, sCothR_of_ne_zero hs, sinhRatioR_of_ne_zero hs, Complex.real_smul,
      show 4 * t * lam * η.τ / (4 * t) = lam * η.τ by field_simp,
      show 4 * t * lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
          (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t) =
          lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
            (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) by field_simp,
      show (4 * t * lam / Real.sinh (4 * t * lam)) ^ n =
          (4 * t) ^ n * (lam / Real.sinh (4 * t * lam)) ^ n by
        rw [show 4 * t * lam / Real.sinh (4 * t * lam) =
          (4 * t) * (lam / Real.sinh (4 * t * lam)) by ring, mul_pow],
      sub_eq_add_neg, Complex.exp_add,
      show Complex.I * (lam : ℂ) * (η.τ : ℂ) = ((lam * η.τ : ℝ) : ℂ) * Complex.I by
        push_cast; ring]
    push_cast; ring
  rw [hsub, integral_congr_ae hfac, integral_smul, Complex.real_smul, Complex.real_smul,
    Complex.mul_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, zero_mul, sub_zero, sub_zero, ← mul_assoc, ← mul_assoc,
    prefactor_cancel n ht]

/-- Real cosine frequency-variable representation ($s = 4 t \lambda$) of the Gaveau–Hulanicki
heat kernel for $n \ge 1$ and $t > 0$. -/
theorem heisenbergHeatKernel_eq_freq_cos_integral {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η =
      (1 / (2 * π ^ (n + 1))) *
        ∫ lam : ℝ,
          Real.cos (lam * η.τ) *
            Real.exp (-(lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
              (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) *
            (lam / Real.sinh (4 * t * lam)) ^ n := by
  rw [heisenbergHeatKernel_eq_cos_integral hn ht]
  have h4t : (0 : ℝ) < 4 * t := by linarith
  have hsub : ∫ s : ℝ, Real.cos (s * η.τ / (4 * t)) *
        Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR s ^ n =
      (4 * t) * ∫ lam : ℝ, Real.cos (4 * t * lam * η.τ / (4 * t)) *
        Real.exp (-(sCothR (4 * t * lam) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) *
        sinhRatioR (4 * t * lam) ^ n := by
    rw [Measure.integral_comp_mul_left
      (fun s : ℝ ↦ Real.cos (s * η.τ / (4 * t)) *
        Real.exp (-(sCothR s * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) * sinhRatioR s ^ n) (4 * t),
      abs_of_pos (inv_pos.mpr h4t), smul_eq_mul, mul_inv_cancel_left₀ h4t.ne']
  have hfac : ∀ᵐ lam : ℝ,
      Real.cos (4 * t * lam * η.τ / (4 * t)) *
        Real.exp (-(sCothR (4 * t * lam) * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t))) *
        sinhRatioR (4 * t * lam) ^ n =
      (4 * t) ^ n * (Real.cos (lam * η.τ) *
        Real.exp (-(lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
          (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) *
        (lam / Real.sinh (4 * t * lam)) ^ n) := by
    filter_upwards [show ∀ᵐ lam : ℝ, lam ≠ 0 by rw [ae_iff]; simp] with lam hlam
    have hs : 4 * t * lam ≠ 0 := mul_ne_zero h4t.ne' hlam
    rw [sCothR_of_ne_zero hs, sinhRatioR_of_ne_zero hs,
      show 4 * t * lam * η.τ / (4 * t) = lam * η.τ by field_simp,
      show 4 * t * lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
          (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) / (4 * t) =
          lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
            (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) by field_simp,
      show (4 * t * lam / Real.sinh (4 * t * lam)) ^ n =
          (4 * t) ^ n * (lam / Real.sinh (4 * t * lam)) ^ n by
        rw [show 4 * t * lam / Real.sinh (4 * t * lam) =
          (4 * t) * (lam / Real.sinh (4 * t * lam)) by ring, mul_pow]]
    ring
  rw [hsub, integral_congr_ae hfac, integral_const_mul, ← mul_assoc, ← mul_assoc,
    prefactor_cancel n ht]

private noncomputable def coordA {n : ℕ} (q : ℝ × ProdSpace n) : ℝ := q.2.2.2 / (4 * q.1)

private noncomputable def coordB {n : ℕ} (q : ℝ × ProdSpace n) : ℝ :=
  (‖q.2.1‖ ^ 2 + ‖q.2.2.1‖ ^ 2) / (4 * q.1)

private theorem contDiffOn_coordA (n : ℕ) :
    ContDiffOn ℝ ⊤ (coordA (n := n)) (Ioi (0 : ℝ) ×ˢ univ) :=
  (contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.div
    (contDiff_const.mul contDiff_fst).contDiffOn fun q hq ↦ by linarith [mem_Ioi.mp hq.1]

private theorem contDiffOn_coordB (n : ℕ) :
    ContDiffOn ℝ ⊤ (coordB (n := n)) (Ioi (0 : ℝ) ×ˢ univ) := by
  have hsq : ∀ f : ℝ × ProdSpace n → EuclideanSpace ℝ (Fin n),
      ContDiff ℝ ⊤ f → ContDiff ℝ ⊤ (fun q ↦ ‖f q‖ ^ 2) := fun f hf ↦ by
    rw [show (fun q ↦ ‖f q‖ ^ 2) = fun q ↦ ∑ j : Fin n, (f q j) ^ 2 by
      ext q; rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]]
    exact ContDiff.sum fun j _ ↦ ((EuclideanSpace.proj j).contDiff.comp hf).pow 2
  exact ((hsq _ (contDiff_fst.comp contDiff_snd)).add
    (hsq _ (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))).contDiffOn.div
    (contDiff_const.mul contDiff_fst).contDiffOn fun q hq ↦ by linarith [mem_Ioi.mp hq.1]

private theorem norm_iteratedFDerivWithin_comp_const_mul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U) {g : ℝ → ℝ}
    {f : E → ℝ} (hg : ContDiff ℝ ⊤ g) (hf : ContDiffOn ℝ ⊤ f U) {q : E} (hq : q ∈ U)
    {c M D : ℝ} {i : ℕ} (hD1 : 1 ≤ D) (hcD : |c| * M ≤ D)
    (hg_bd : ∀ j ≤ i, ‖iteratedFDeriv ℝ j g (c * f q)‖ ≤ 1)
    (hf_bd : ∀ j, 1 ≤ j → j ≤ i → ‖iteratedFDeriv ℝ j f q‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ i (fun x ↦ g (c * f x)) U q‖ ≤ (Nat.factorial i : ℝ) * D ^ i := by
  have hcomp := norm_iteratedFDerivWithin_comp_le (n := i) (N := (⊤ : WithTop ℕ∞))
    (s := U) (t := univ) (C := 1) (D := D) hg.contDiffOn (contDiffOn_const.mul hf) (by simp)
    uniqueDiffOn_univ hU.uniqueDiffOn (mapsTo_univ _ _) hq
    (fun j hj ↦ by rw [iteratedFDerivWithin_univ]; exact hg_bd j hj)
    (fun j hj1 hji ↦ by
      rw [iteratedFDerivWithin_of_isOpen j hU hq]
      have hsm : iteratedFDeriv ℝ j (fun x ↦ c * f x) q = c • iteratedFDeriv ℝ j f q := by
        change iteratedFDeriv ℝ j (c • f) q = _
        exact iteratedFDeriv_const_smul_apply (i := j) (a := c)
          ((hf.contDiffAt (hU.mem_nhds hq)).of_le (by simp))
      rw [hsm, norm_smul, Real.norm_eq_abs]
      exact ((mul_le_mul_of_nonneg_left (hf_bd j hj1 hji) (abs_nonneg c)).trans hcD).trans
        (by simpa using pow_le_pow_right₀ hD1 hj1))
  simpa [Function.comp_def, mul_one] using hcomp

private theorem contDiffOn_iteratedFDeriv_param {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} (hU : IsOpen U) {H : E × F → G}
    (hH : ContDiffOn ℝ ∞ H (U ×ˢ univ)) :
    ∀ k : ℕ, ContDiffOn ℝ ∞
      (fun z : E × F ↦ iteratedFDeriv ℝ k (fun x ↦ H (x, z.2)) z.1) (U ×ˢ univ)
  | 0 => by
    rw [show (fun z : E × F ↦ iteratedFDeriv ℝ 0 (fun x ↦ H (x, z.2)) z.1) =
        fun z ↦ (continuousMultilinearCurryFin0 ℝ E G).symm (H z) by
      ext z m; simp [iteratedFDeriv_zero_apply]]
    exact (continuousMultilinearCurryFin0 ℝ E G).symm.contDiff.comp_contDiffOn hH
  | k + 1 => by
    have ih := contDiffOn_iteratedFDeriv_param hU hH k
    have hopen : IsOpen (U ×ˢ (univ : Set F)) := hU.prod isOpen_univ
    have hfderiv : ContDiffOn ℝ ∞
        (fderiv ℝ (fun z : E × F ↦ iteratedFDeriv ℝ k (fun x ↦ H (x, z.2)) z.1)) (U ×ˢ univ) :=
      (ih.fderivWithin hopen.uniqueDiffOn (by simp) : ContDiffOn ℝ ∞ _ _).congr
        fun z hz ↦ (fderivWithin_of_isOpen hopen hz).symm
    let inlL : E →L[ℝ] E × F := ContinuousLinearMap.inl ℝ E F
    let compL := (ContinuousLinearMap.compL ℝ E (E × F)
      (ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ E) G)).flip inlL
    let curryL := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) G
      ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    refine (curryL.contDiff.comp_contDiffOn (compL.contDiff.comp_contDiffOn hfderiv)).congr
      fun z hz ↦ ?_
    have hinl : HasFDerivAt (fun x : E ↦ (x, z.2)) inlL z.1 := by
      simpa [inlL, ContinuousLinearMap.inl] using
        (hasFDerivAt_id z.1).prodMk (hasFDerivAt_const z.2 z.1)
    have hcomp : HasFDerivAt
        ((fun w : E × F ↦ iteratedFDeriv ℝ k (fun x' ↦ H (x', w.2)) w.1) ∘ fun x : E ↦ (x, z.2))
        ((fderiv ℝ (fun w : E × F ↦ iteratedFDeriv ℝ k (fun x' ↦ H (x', w.2)) w.1) z).comp inlL)
        z.1 :=
      ((ih.contDiffAt (hopen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt.comp z.1 hinl
    ext m
    change iteratedFDeriv ℝ (k + 1) (fun x ↦ H (x, z.2)) z.1 m =
      curryL (compL (fderiv ℝ (fun w : E × F ↦ iteratedFDeriv ℝ k (fun x' ↦ H (x', w.2)) w.1) z)) m
    rw [iteratedFDeriv_succ_apply_left]
    change ((fderiv ℝ ((fun w : E × F ↦ iteratedFDeriv ℝ k (fun x' ↦ H (x', w.2)) w.1) ∘
      fun x : E ↦ (x, z.2)) z.1) (m 0)) (Fin.tail m) = _
    rw [hcomp.fderiv]; rfl

/-- Joint $C^\infty$ smoothness of the Gaveau–Hulanicki heat kernel on
$(0, \infty) \times \mathbf{H}_n$ (in global product coordinates) for $n \ge 1$. -/
theorem contDiffOn_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) :
    ContDiffOn ℝ ∞
      (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ↦
        heisenbergHeatKernel n q.1 (equivProd.symm q.2))
      (Ioi (0 : ℝ) ×ˢ univ) := by
  intro q₀ hq₀
  have ht₀ : 0 < q₀.1 := mem_Ioi.mp hq₀.1
  let U : Set (ℝ × ProdSpace n) := Ioo (q₀.1 / 2) (2 * q₀.1) ×ˢ ball q₀.2 1
  let K : Set (ℝ × ProdSpace n) := Icc (q₀.1 / 2) (2 * q₀.1) ×ˢ closedBall q₀.2 1
  have hU_open : IsOpen U := isOpen_Ioo.prod isOpen_ball
  have hq₀U : q₀ ∈ U := ⟨⟨by linarith, by linarith⟩, mem_ball_self zero_lt_one⟩
  have hUK : U ⊆ K := prod_mono Ioo_subset_Icc_self ball_subset_closedBall
  have hK_sub : K ⊆ Ioi (0 : ℝ) ×ˢ univ := fun q hq ↦
    ⟨mem_Ioi.mpr (by have := hq.1.1; linarith), mem_univ _⟩
  have hopen0 : IsOpen (Ioi (0 : ℝ) ×ˢ (univ : Set (ProdSpace n))) := isOpen_Ioi.prod isOpen_univ
  have ha : ContDiffOn ℝ ⊤ (coordA (n := n)) U := (contDiffOn_coordA n).mono (hUK.trans hK_sub)
  have hb : ContDiffOn ℝ ⊤ (coordB (n := n)) U := (contDiffOn_coordB n).mono (hUK.trans hK_sub)
  let F : (ℝ × ProdSpace n) → ℝ → ℝ := fun q s ↦
    Real.cos (s * coordA q) * Real.exp (-(sCothR s) * coordB q) * sinhRatioR s ^ n
  have hF_smooth : ∀ s : ℝ, ContDiffOn ℝ ⊤ (fun q ↦ F q s) U := fun s ↦
    ((Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul ha)).mul
      (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hb))).mul contDiffOn_const
  have hM : ∀ k : ℕ, ∃ M : ℝ, 1 ≤ M ∧ ∀ i ≤ k, ∀ q ∈ U,
      ‖iteratedFDeriv ℝ i (coordA (n := n)) q‖ ≤ M ∧
      ‖iteratedFDeriv ℝ i (coordB (n := n)) q‖ ≤ M := fun k ↦ by
    have hbd : ∀ i : ℕ, ∃ C : ℝ, ∀ q ∈ K,
        ‖iteratedFDeriv ℝ i (coordA (n := n)) q‖ ≤ C ∧
        ‖iteratedFDeriv ℝ i (coordB (n := n)) q‖ ≤ C := fun i ↦ by
      have hca : ContinuousOn (fun q ↦ ‖iteratedFDeriv ℝ i (coordA (n := n)) q‖) K :=
        (((contDiffOn_coordA n).continuousOn_iteratedFDerivWithin (m := i) (by simp)
          hopen0.uniqueDiffOn).mono hK_sub |>.congr fun q hq ↦
            (iteratedFDerivWithin_of_isOpen i hopen0 (hK_sub hq)).symm).norm
      have hcb : ContinuousOn (fun q ↦ ‖iteratedFDeriv ℝ i (coordB (n := n)) q‖) K :=
        (((contDiffOn_coordB n).continuousOn_iteratedFDerivWithin (m := i) (by simp)
          hopen0.uniqueDiffOn).mono hK_sub |>.congr fun q hq ↦
            (iteratedFDerivWithin_of_isOpen i hopen0 (hK_sub hq)).symm).norm
      obtain ⟨qm, _, hm⟩ := (isCompact_Icc.prod (isCompact_closedBall _ _)).exists_isMaxOn
        ⟨q₀, hUK hq₀U⟩ (hca.add hcb)
      refine ⟨‖iteratedFDeriv ℝ i (coordA (n := n)) qm‖ +
        ‖iteratedFDeriv ℝ i (coordB (n := n)) qm‖, fun q hq ↦ ?_⟩
      have hle : ‖iteratedFDeriv ℝ i (coordA (n := n)) q‖ +
          ‖iteratedFDeriv ℝ i (coordB (n := n)) q‖ ≤
          ‖iteratedFDeriv ℝ i (coordA (n := n)) qm‖ +
            ‖iteratedFDeriv ℝ i (coordB (n := n)) qm‖ := hm hq
      exact ⟨by linarith [norm_nonneg (iteratedFDeriv ℝ i (coordB (n := n)) q)],
        by linarith [norm_nonneg (iteratedFDeriv ℝ i (coordA (n := n)) q)]⟩
    choose fC hfC using hbd
    let M : ℝ := max 1 (∑ i ∈ Finset.range (k + 1), max 0 (fC i))
    refine ⟨M, le_max_left _ _, fun i hi q hq ↦ ?_⟩
    have hleM : fC i ≤ M := (le_max_right _ _).trans <| (Finset.single_le_sum
      (fun _ _ ↦ le_max_left _ _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))).trans
      (le_max_right _ _)
    exact ⟨(hfC i q (hUK hq)).1.trans hleM, (hfC i q (hUK hq)).2.trans hleM⟩
  choose M hM1 hMbd using hM
  let coeff : ℕ → ℝ := fun k ↦
    (∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (k - i) : ℝ)) * M k ^ k
  let bound : ℕ → ℝ → ℝ := fun k s ↦ coeff k * (1 + |s|) ^ k * sinhRatioR s ^ n
  have hbound_le : ∀ s : ℝ, ∀ q ∈ U, ∀ k : ℕ,
      ‖iteratedFDeriv ℝ k (fun q' ↦ F q' s) q‖ ≤ bound k s := fun s q hq k ↦ by
    have h1 : ContDiffOn ℝ ⊤ (fun q' ↦ Real.cos (s * coordA q')) U :=
      Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.mul ha)
    have h2 : ContDiffOn ℝ ⊤ (fun q' ↦ Real.exp (-(sCothR s) * coordB q')) U :=
      Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hb)
    have hconst : iteratedFDeriv ℝ k (fun q' ↦ F q' s) q =
        sinhRatioR s ^ n • iteratedFDeriv ℝ k
          (fun q' ↦ Real.cos (s * coordA q') * Real.exp (-(sCothR s) * coordB q')) q := by
      rw [show (fun q' ↦ F q' s) = sinhRatioR s ^ n •
        (fun q' ↦ Real.cos (s * coordA q') * Real.exp (-(sCothR s) * coordB q')) by
          ext q'; simp only [F, Pi.smul_apply, smul_eq_mul]; ring]
      exact iteratedFDeriv_const_smul_apply (i := k) (a := sinhRatioR s ^ n)
        ((h1.mul h2).contDiffAt (hU_open.mem_nhds hq) |>.of_le (by simp))
    rw [hconst, norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (sinhRatioR_pos s).le n)]
    have hmul := norm_iteratedFDerivWithin_mul_le h1 h2 hU_open.uniqueDiffOn hq (n := k) (by simp)
    rw [iteratedFDerivWithin_of_isOpen k hU_open hq] at hmul
    have hD1 : 1 ≤ (1 + |s|) * M k :=
      one_le_mul_of_one_le_of_one_le (by linarith [abs_nonneg s]) (hM1 k)
    have hcos_bd : ∀ i ≤ k,
        ‖iteratedFDerivWithin ℝ i (fun q' ↦ Real.cos (s * coordA q')) U q‖ ≤
          (Nat.factorial i : ℝ) * ((1 + |s|) * M k) ^ i := fun i hi ↦
      norm_iteratedFDerivWithin_comp_const_mul hU_open Real.contDiff_cos ha hq hD1
        (mul_le_mul_of_nonneg_right (by linarith : |s| ≤ 1 + |s|) (by linarith [hM1 k]))
        (fun j _ ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
          exact Real.abs_iteratedDeriv_cos_le_one j _)
        (fun j _ hji ↦ (hMbd k j (hji.trans hi) q hq).1)
    have hexp_bd : ∀ i ≤ k,
        ‖iteratedFDerivWithin ℝ i (fun q' ↦ Real.exp (-(sCothR s) * coordB q')) U q‖ ≤
          (Nat.factorial i : ℝ) * ((1 + |s|) * M k) ^ i := fun i hi ↦
      norm_iteratedFDerivWithin_comp_const_mul hU_open Real.contDiff_exp hb hq hD1
        (by rw [abs_neg, abs_of_pos (sCothR_pos s)]
            exact mul_le_mul_of_nonneg_right (sCothR_le_one_add_abs s) (by linarith [hM1 k]))
        (fun j _ ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,
            show iteratedDeriv j Real.exp (-(sCothR s) * coordB q) =
              Real.exp (-(sCothR s) * coordB q) by
              simpa using congrFun (iteratedDeriv_exp_const_mul j (1 : ℝ)) _,
            Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
          exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sCothR_pos s).le)
            (div_nonneg (by positivity) (by linarith [mem_Ioi.mp (hK_sub (hUK hq)).1])))
        (fun j _ hji ↦ (hMbd k j (hji.trans hi) q hq).2)
    have hsum_le : ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i (fun q' ↦ Real.cos (s * coordA q')) U q‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun q' ↦ Real.exp (-(sCothR s) * coordB q')) U q‖ ≤
        coeff k * (1 + |s|) ^ k := by
      dsimp only [coeff]; rw [mul_assoc, Finset.sum_mul]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hprod := mul_le_mul_of_nonneg_left (mul_le_mul (hcos_bd i hik)
        (hexp_bd (k - i) (Nat.sub_le k i)) (norm_nonneg _) (by positivity))
        (Nat.cast_nonneg (k.choose i))
      have hpow_eq : ((1 + |s|) * M k) ^ i * ((1 + |s|) * M k) ^ (k - i) =
          M k ^ k * (1 + |s|) ^ k := by
        rw [← pow_add, Nat.add_sub_of_le hik, mul_pow, mul_comm]
      calc (k.choose i : ℝ) * _ * _ = (k.choose i : ℝ) * (_ * _) := mul_assoc _ _ _
        _ ≤ _ := hprod
        _ = (k.choose i : ℝ) * (Nat.factorial i : ℝ) * (Nat.factorial (k - i) : ℝ) *
            (((1 + |s|) * M k) ^ i * ((1 + |s|) * M k) ^ (k - i)) := by ring
        _ = _ := by rw [hpow_eq]
    have := mul_le_mul_of_nonneg_left (hmul.trans hsum_le) (pow_nonneg (sinhRatioR_pos s).le n)
    dsimp only [bound]; linarith
  let H : (ℝ × ProdSpace n) × (ℝ × ℝ) → ℝ := fun z ↦
    Real.cos (z.2.1 * coordA z.1) * Real.exp (-z.2.2 * coordB z.1)
  have hH_smooth : ContDiffOn ℝ ⊤ H (U ×ˢ univ) :=
    (Real.contDiff_cos.comp_contDiffOn
      ((contDiff_fst.comp contDiff_snd).contDiffOn.mul
        (ha.comp (contDiff_fst.contDiffOn (s := U ×ˢ univ)) fun _ hz ↦ hz.1))).mul
    (Real.contDiff_exp.comp_contDiffOn
      ((contDiff_snd.comp contDiff_snd).contDiffOn.neg.mul
        (hb.comp (contDiff_fst.contDiffOn (s := U ×ˢ univ)) fun _ hz ↦ hz.1)))
  have hF_meas : ∀ q ∈ U, ∀ k : ℕ,
      AEStronglyMeasurable (fun s : ℝ ↦ iteratedFDeriv ℝ k (fun q' ↦ F q' s) q) volume := by
    intro q hq k
    refine ((continuous_sinhRatioR.pow n).smul <|
      (contDiffOn_iteratedFDeriv_param hU_open (hH_smooth.of_le (by simp)) k).continuousOn
        |>.comp_continuous (continuous_const.prodMk (continuous_id.prodMk continuous_sCothR))
        fun _ ↦ ⟨hq, mem_univ _⟩).aestronglyMeasurable.congr (Eventually.of_forall fun s ↦ ?_)
    dsimp only
    rw [show (fun q' ↦ F q' s) = sinhRatioR s ^ n • fun q' ↦ H (q', (s, sCothR s)) by
      ext q'; simp only [F, H, Pi.smul_apply, smul_eq_mul]; ring]
    exact (iteratedFDeriv_const_smul_apply (i := k) (a := sinhRatioR s ^ n)
      (((hH_smooth.comp (contDiff_id.prodMk contDiff_const).contDiffOn
        fun _ hq' ↦ ⟨hq', mem_univ _⟩).contDiffAt (hU_open.mem_nhds hq)).of_le (by simp))).symm
  have htaylor := hasFTaylorSeriesUpToOn_integral_of_le_bound (n := ∞) (μ := volume) (F := F)
    (p := fun q s ↦ ftaylorSeriesWithin ℝ (fun q' ↦ F q' s) U q) (bound := bound) hU_open
    (fun q hq i _ ↦ (hF_meas q hq i).congr (Eventually.of_forall fun s ↦
      (iteratedFDerivWithin_of_isOpen i hU_open hq).symm))
    (Eventually.of_forall fun s q hq i _ ↦ by
      change ‖iteratedFDerivWithin ℝ i (fun q' ↦ F q' s) U q‖ ≤ bound i s
      rw [iteratedFDerivWithin_of_isOpen i hU_open hq]; exact hbound_le s q hq i)
    (fun i _ ↦ integrable_poly_mul_sinhRatioR_pow hn (coeff i) i)
    (Eventually.of_forall fun s ↦
      ((hF_smooth s).of_le (by simp)).ftaylorSeriesWithin hU_open.uniqueDiffOn)
  have hpre : ContDiffOn ℝ ∞ (fun q : ℝ × ProdSpace n ↦ 1 / (2 * (4 * π * q.1) ^ (n + 1))) U :=
    contDiffOn_const.div
      (contDiffOn_const.mul ((contDiffOn_const.mul contDiff_fst.contDiffOn).pow (n + 1)))
      fun q hq ↦ by have : 0 < q.1 := mem_Ioi.mp (hK_sub (hUK hq)).1; positivity
  have hprod_smooth : ContDiffOn ℝ ∞
      (fun q : ℝ × ProdSpace n ↦ heisenbergHeatKernel n q.1 (equivProd.symm q.2)) U := by
    refine (hpre.mul htaylor.contDiffOn).congr fun q hq ↦ ?_
    rw [heisenbergHeatKernel_eq_cos_integral hn (mem_Ioi.mp (hK_sub (hUK hq)).1)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    simp only [F, coordA, coordB, equivProd_symm_apply]
    congr 1; congr 1 <;> [congr 1; congr 1] <;> ring
  exact (hprod_smooth.contDiffAt (hU_open.mem_nhds hq₀U)).contDiffWithinAt

/-- Joint $C^\infty$ smoothness of `heisenbergHeatKernel` at every $(t, p)$ with $t > 0$. -/
theorem contDiffAt_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    ContDiffAt ℝ ∞
      (fun q : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) × ℝ) ↦
        heisenbergHeatKernel n q.1 (equivProd.symm q.2))
      (t, equivProd η) :=
  (contDiffOn_heisenbergHeatKernel hn).contDiffAt
    ((isOpen_Ioi.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)

/-- Spatial $C^\infty$ smoothness of `heisenbergHeatKernel n t` for fixed $t > 0$ and $n \ge 1$. -/
theorem contDiff_heisenbergHeatKernel_space {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ (heisenbergHeatKernel n t ∘ equivProd.symm) :=
  (contDiffOn_heisenbergHeatKernel hn).comp_contDiff (contDiff_const.prodMk contDiff_id)
    fun _ ↦ ⟨ht, mem_univ _⟩

/-- Temporal $C^\infty$ smoothness of `t ↦ heisenbergHeatKernel n t η` on $(0, \infty)$ for
fixed $\eta \in \mathbf{H}_n$ and $n \ge 1$. -/
theorem contDiffOn_heisenbergHeatKernel_time {n : ℕ} (hn : 1 ≤ n) (η : HeisenbergGroupN n) :
    ContDiffOn ℝ ∞ (fun t : ℝ ↦ heisenbergHeatKernel n t η) (Ioi (0 : ℝ)) := by
  rw [show (fun t : ℝ ↦ heisenbergHeatKernel n t η) =
      (fun q : ℝ × ProdSpace n ↦ heisenbergHeatKernel n q.1 (equivProd.symm q.2)) ∘
        fun t ↦ (t, equivProd η) by ext t; simp]
  exact (contDiffOn_heisenbergHeatKernel hn).comp (contDiff_id.prodMk contDiff_const).contDiffOn
    fun t ht ↦ ⟨ht, mem_univ _⟩

/-- Joint continuity of `(t, η) ↦ heisenbergHeatKernel n t η` on $(0, \infty) \times \mathbf{H}_n$
for $n \ge 1$. -/
theorem continuousOn_heisenbergHeatKernel_prod {n : ℕ} (hn : 1 ≤ n) :
    ContinuousOn (fun p : ℝ × HeisenbergGroupN n ↦ heisenbergHeatKernel n p.1 p.2)
      (Ioi (0 : ℝ) ×ˢ univ) := by
  rw [show (fun p : ℝ × HeisenbergGroupN n ↦ heisenbergHeatKernel n p.1 p.2) =
      (fun q : ℝ × ProdSpace n ↦ heisenbergHeatKernel n q.1 (equivProd.symm q.2)) ∘
        fun p : ℝ × HeisenbergGroupN n ↦ (p.1, homeomorphProd p.2) by ext p; rfl]
  exact (contDiffOn_heisenbergHeatKernel hn).continuousOn.comp
    (continuous_fst.prodMk (homeomorphProd.continuous.comp continuous_snd)).continuousOn
    fun p hp ↦ ⟨hp.1, mem_univ _⟩

/-- Joint measurability of `(t, η) ↦ heisenbergHeatKernel n t η` on
$\mathbb{R} \times \mathbf{H}_n$ for every $n \ge 1$. -/
theorem measurable_heisenbergHeatKernel_prod {n : ℕ} (hn : 1 ≤ n) :
    Measurable (fun p : ℝ × HeisenbergGroupN n ↦ heisenbergHeatKernel n p.1 p.2) := by
  let f : ℝ × HeisenbergGroupN n → ℝ := fun p ↦ heisenbergHeatKernel n p.1 p.2
  have hf_cont : ContinuousOn f (Ioi (0 : ℝ) ×ˢ univ) :=
    continuousOn_heisenbergHeatKernel_prod hn
  refine measurable_of_isOpen fun U hU ↦ ?_
  rw [show f ⁻¹' U = (f ⁻¹' U ∩ (Ioi (0 : ℝ) ×ˢ univ)) ∪ (f ⁻¹' U ∩ (Iic (0 : ℝ) ×ˢ univ)) by
    ext p; simp only [mem_union, mem_inter_iff, mem_prod, mem_Ioi, mem_Iic, mem_univ, and_true]
    exact ⟨fun hp ↦ (lt_or_ge 0 p.1).imp (⟨hp, ·⟩) (⟨hp, ·⟩), fun h ↦ h.elim And.left And.left⟩]
  refine MeasurableSet.union (by rw [inter_comm]; exact
    (hf_cont.isOpen_inter_preimage (isOpen_Ioi.prod isOpen_univ) hU).measurableSet) ?_
  by_cases h0 : (0 : ℝ) ∈ U
  · rw [show f ⁻¹' U ∩ (Iic (0 : ℝ) ×ˢ univ) = Iic (0 : ℝ) ×ˢ univ by
      ext p; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_univ, and_true,
        and_iff_right_iff_imp]; intro hle; dsimp only [f]; rw [heisenbergHeatKernel_of_nonpos hle]
      exact h0]
    exact measurableSet_Iic.prod MeasurableSet.univ
  · rw [show f ⁻¹' U ∩ (Iic (0 : ℝ) ×ˢ univ) = ∅ by
      ext p; simp only [mem_inter_iff, mem_preimage, mem_prod, mem_Iic, mem_univ, and_true,
        mem_empty_iff_false, iff_false, not_and]
      intro hp hle; dsimp only [f] at hp
      rw [heisenbergHeatKernel_of_nonpos hle] at hp; exact h0 hp]
    exact MeasurableSet.empty

/-- Joint measurability of `(t, ζ) ↦ heisenbergHeatKernel n t (ζ⁻¹ * η)` on
$\mathbb{R} \times \mathbf{H}_n$ for every $n \ge 1$ and $\eta \in \mathbf{H}_n$. -/
theorem measurable_heisenbergHeatKernel_shift {n : ℕ} (hn : 1 ≤ n) (η : HeisenbergGroupN n) :
    Measurable (fun p : ℝ × HeisenbergGroupN n ↦ heisenbergHeatKernel n p.1 (p.2⁻¹ * η)) :=
  (measurable_heisenbergHeatKernel_prod hn).comp
    (measurable_fst.prodMk ((continuous_inv.measurable.comp measurable_snd).mul measurable_const))

end FrequencyAndSmoothness

/-! ### 2. Heat Equation $\partial_t h_t = \Delta_{\mathrm{H}} h_t$ -/

section HeatEquation

private theorem antitoneOn_sinhRatioR_Ici : AntitoneOn sinhRatioR (Ici (0 : ℝ)) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 0) continuous_sinhRatioR.continuousOn ?_ ?_
  · intro x hx
    have hx0 : 0 < x := by simpa [interior_Ici] using hx
    have hev : sinhRatioR =ᶠ[𝓝 x] fun u ↦ u / Real.sinh u := by
      filter_upwards [isOpen_ne.mem_nhds hx0.ne'] with u hu; exact sinhRatioR_of_ne_zero hu
    exact (hev.differentiableAt_iff.mpr (differentiableAt_id.div
      Real.differentiable_sinh.differentiableAt
      (sinh_ne_zero_of_ne_zero hx0.ne'))).differentiableWithinAt
  · intro x hx
    have hx0 : 0 < x := by simpa [interior_Ici] using hx
    have hev : sinhRatioR =ᶠ[𝓝 x] fun u ↦ u / Real.sinh u := by
      filter_upwards [isOpen_ne.mem_nhds hx0.ne'] with u hu; exact sinhRatioR_of_ne_zero hu
    have hsh : 0 < Real.sinh x := by rw [← Real.sinh_zero]; exact Real.sinh_strictMono hx0
    have hderiv : HasDerivAt (fun u : ℝ ↦ u / Real.sinh u)
        ((Real.sinh x - x * Real.cosh x) / Real.sinh x ^ 2) x := by
      convert (hasDerivAt_id' x).div (Real.hasDerivAt_sinh x) hsh.ne' using 1; ring
    rw [hev.deriv_eq, hderiv.deriv]
    have h1 := one_le_sCothR x; rw [sCothR_of_ne_zero hx0.ne', one_le_div hsh] at h1
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)

private theorem sinhRatioR_le_of_le_abs {a b : ℝ} (h : |a| ≤ |b|) :
    sinhRatioR b ≤ sinhRatioR a := by
  have hev : ∀ x, sinhRatioR x = sinhRatioR |x| := fun x ↦ by
    rcases le_total 0 x with hx | hx <;>
      [rw [abs_of_nonneg hx]; rw [abs_of_nonpos hx, sinhRatioR_even]]
  rw [hev a, hev b]; exact antitoneOn_sinhRatioR_Ici (abs_nonneg a) (abs_nonneg b) h

private theorem integrable_poly_mul_sinhRatioR_scale {n : ℕ} (hn : 1 ≤ n) {a : ℝ} (ha : 0 < a)
    (C : ℝ) (deg : ℕ) :
    Integrable (fun lam : ℝ ↦ C * (1 + |lam|) ^ deg * sinhRatioR (a * lam) ^ n) := by
  let M : ℝ := max 1 a⁻¹
  have hdom : Integrable (fun lam : ℝ ↦
      (|C| * M ^ deg) * (1 + |a * lam|) ^ deg * sinhRatioR (a * lam) ^ n) :=
    (integrable_poly_mul_sinhRatioR_pow hn (|C| * M ^ deg) deg).comp_mul_left' ha.ne'
  refine hdom.mono' (((continuous_const.mul ((continuous_const.add continuous_abs).pow deg)).mul
    ((continuous_sinhRatioR.comp (continuous_const.mul continuous_id)).pow n)
    ).aestronglyMeasurable) (Eventually.of_forall fun lam ↦ ?_)
  have h1 : 1 + |lam| ≤ M * (1 + |a * lam|) := by
    rw [abs_mul, abs_of_pos ha]
    have hinv : |lam| ≤ M * (a * |lam|) := by
      have : a⁻¹ * (a * |lam|) = |lam| := by field_simp
      nlinarith [le_max_right (1 : ℝ) a⁻¹, mul_nonneg ha.le (abs_nonneg lam)]
    nlinarith [le_max_left (1 : ℝ) a⁻¹]
  have hpow : (1 + |lam|) ^ deg ≤ M ^ deg * (1 + |a * lam|) ^ deg := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h1 deg
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg (add_nonneg zero_le_one (abs_nonneg lam)) deg),
    abs_of_nonneg (pow_nonneg (sinhRatioR_pos _).le n)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (abs_nonneg C))
    (pow_nonneg (sinhRatioR_pos _).le n)).trans_eq (by ring)

private noncomputable def freqA (t lam : ℝ) : ℝ := sCothR (4 * t * lam) / (4 * t)

private noncomputable def freqB (t lam : ℝ) : ℝ := sinhRatioR (4 * t * lam) / (4 * t)

private noncomputable def freqKern (n : ℕ) (t : ℝ) (η : HeisenbergGroupN n) (lam : ℝ) : ℝ :=
  Real.cos (lam * η.τ) * Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * freqB t lam ^ n

private theorem freqA_pos {t : ℝ} (ht : 0 < t) (lam : ℝ) : 0 < freqA t lam :=
  div_pos (sCothR_pos _) (by linarith)

private theorem freqB_pos {t : ℝ} (ht : 0 < t) (lam : ℝ) : 0 < freqB t lam :=
  div_pos (sinhRatioR_pos _) (by linarith)

private theorem freqA_le_lin {t : ℝ} (ht : 0 < t) (lam : ℝ) :
    freqA t lam ≤ max (4 * t)⁻¹ 1 * (1 + |lam|) := by
  have h4t : 0 < 4 * t := by linarith
  rw [freqA, div_eq_inv_mul]
  have hc := sCothR_le_one_add_abs (4 * t * lam)
  rw [abs_mul (4 * t), abs_of_pos h4t] at hc
  have h1 := mul_le_mul_of_nonneg_left hc (inv_pos.mpr h4t).le
  have h2 : (4 * t)⁻¹ * (1 + 4 * t * |lam|) = (4 * t)⁻¹ + |lam| := by field_simp
  rw [h2] at h1
  nlinarith [le_max_left (4 * t)⁻¹ 1, le_max_right (4 * t)⁻¹ 1, abs_nonneg lam]

private theorem abs_freqKern_le {n : ℕ} {t : ℝ} (ht : 0 < t) (η : HeisenbergGroupN n) (lam : ℝ) :
    |freqKern n t η lam| ≤ (4 * t)⁻¹ ^ n * sinhRatioR (4 * t * lam) ^ n := by
  have h4t : 0 < 4 * t := by linarith
  rw [freqKern, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (pow_pos (freqB_pos ht lam) n), freqB, div_eq_inv_mul, mul_pow]
  have he : Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (freqA_pos ht lam).le (by positivity)))
  have h1 : |Real.cos (lam * η.τ)| * Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) ≤ 1 :=
    (mul_le_mul (Real.abs_cos_le_one _) he (Real.exp_pos _).le zero_le_one).trans_eq (mul_one _)
  exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg (inv_pos.mpr h4t).le n)
    (pow_nonneg (sinhRatioR_pos _).le n))).trans_eq (one_mul _)

private theorem heisenbergHeatKernel_eq_freqKern {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    heisenbergHeatKernel n t η = (1 / (2 * π ^ (n + 1))) * ∫ lam : ℝ, freqKern n t η lam := by
  rw [heisenbergHeatKernel_eq_freq_cos_integral hn ht]
  congr 1; refine integral_congr_ae ?_
  filter_upwards [show ∀ᵐ lam : ℝ, lam ≠ 0 by rw [ae_iff]; simp] with lam hlam
  have h4t : 4 * t ≠ 0 := by linarith
  have hs : 4 * t * lam ≠ 0 := mul_ne_zero h4t hlam
  simp only [freqKern, freqA, freqB, sCothR_of_ne_zero hs, sinhRatioR_of_ne_zero hs]
  congr 1 <;> [congr 1; congr 1]
  · congr 1; congr 1; field_simp
  · field_simp

private theorem hasDerivAt_freqKern_time {n : ℕ} {t lam : ℝ} (ht : 0 < t) (hlam : lam ≠ 0)
    (η : HeisenbergGroupN n) :
    HasDerivAt (fun s : ℝ ↦ freqKern n s η lam)
      ((4 * freqB t lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 4 * (n : ℝ) * freqA t lam) *
        freqKern n t η lam) t := by
  have hs0 : 4 * t * lam ≠ 0 := mul_ne_zero (by linarith) hlam
  have hsh : Real.sinh (4 * t * lam) ≠ 0 := sinh_ne_zero_of_ne_zero hs0
  have hev : (fun s : ℝ ↦ freqKern n s η lam) =ᶠ[𝓝 t] fun s ↦
      Real.cos (lam * η.τ) *
        Real.exp (-(lam * Real.cosh (4 * s * lam) / Real.sinh (4 * s * lam) *
          (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * (lam / Real.sinh (4 * s * lam)) ^ n := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hs_ne : s ≠ 0 := (mem_Ioi.mp hs).ne'
    have hsl : 4 * s * lam ≠ 0 := mul_ne_zero (by linarith [mem_Ioi.mp hs]) hlam
    simp only [freqKern, freqA, freqB, sCothR_of_ne_zero hsl, sinhRatioR_of_ne_zero hsl]
    congr 1 <;> [congr 1; congr 1]
    · congr 1; congr 1; field_simp
    · field_simp
  have hu : HasDerivAt (fun s : ℝ ↦ 4 * s * lam) (4 * lam) t := by
    simpa using ((hasDerivAt_id t).const_mul 4).mul_const lam
  have hsinh := (Real.hasDerivAt_sinh _).comp t hu
  have hcosh := (Real.hasDerivAt_cosh _).comp t hu
  have hA : HasDerivAt (fun s : ℝ ↦ lam * Real.cosh (4 * s * lam) / Real.sinh (4 * s * lam))
      (-4 * (lam / Real.sinh (4 * t * lam)) ^ 2) t :=
    ((hcosh.const_mul lam).div hsinh hsh).congr_deriv (by
      simp only [Function.comp_apply]
      have hsq := Real.cosh_sq (4 * t * lam); field_simp; ring_nf at hsq ⊢; linarith)
  have hB : HasDerivAt (fun s : ℝ ↦ lam / Real.sinh (4 * s * lam))
      (-4 * (lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam)) *
        (lam / Real.sinh (4 * t * lam))) t :=
    ((hasDerivAt_const t lam).div hsinh hsh).congr_deriv (by
      simp only [Function.comp_apply]; field_simp; ring)
  have hBn : HasDerivAt (fun s : ℝ ↦ (lam / Real.sinh (4 * s * lam)) ^ n)
      (-4 * (n : ℝ) * (lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam)) *
        (lam / Real.sinh (4 * t * lam)) ^ n) t := by
    cases n with
    | zero => simp [hasDerivAt_const]
    | succ m => exact (hB.pow (m + 1)).congr_deriv (by rw [pow_succ]; push_cast; ring)
  have hexp : HasDerivAt
      (fun s : ℝ ↦ Real.exp (-(lam * Real.cosh (4 * s * lam) / Real.sinh (4 * s * lam) *
        (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))))
      (Real.exp (-(lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) *
        (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) *
        (4 * (lam / Real.sinh (4 * t * lam)) ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) t :=
    (((hA.mul_const (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2)).neg).exp).congr_deriv
      (by simp only [Pi.neg_apply]; ring)
  refine (((hexp.const_mul (Real.cos (lam * η.τ))).mul hBn).congr_of_eventuallyEq hev).congr_deriv
    ?_
  have hAeq : freqA t lam = lam * Real.cosh (4 * t * lam) / Real.sinh (4 * t * lam) := by
    simp only [freqA, sCothR_of_ne_zero hs0]; field_simp
  have hBeq : freqB t lam = lam / Real.sinh (4 * t * lam) := by
    simp only [freqB, sinhRatioR_of_ne_zero hs0]; field_simp
  simp only [freqKern, hAeq, hBeq]; ring

/-- Second application of `leftFieldX j` equals the second directional derivative along `e_j`. -/
theorem leftFieldX_sq_eq_second_deriv {n : ℕ} (j : Fin n) (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    leftFieldX j (leftFieldX j f) η =
      deriv (deriv (fun s : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩))) 0 := by
  rw [leftFieldX_def]; congr 1; ext s; rw [leftFieldX_def]
  rw [show (fun u : ℝ ↦ f (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩ *
      ⟨u • EuclideanSpace.single j 1, 0, 0⟩)) =
      fun u ↦ (fun v : ℝ ↦ f (η * ⟨v • EuclideanSpace.single j 1, 0, 0⟩)) (s + u) by
    ext u; congr 1; rw [mul_assoc]; congr 1; ext <;> [simp [add_smul]; simp; simp]]
  simpa using deriv_comp_const_add (a := s)
    (f := fun v : ℝ ↦ f (η * ⟨v • EuclideanSpace.single j 1, 0, 0⟩)) (x := (0 : ℝ))

/-- Second application of `leftFieldY j` equals the second directional derivative along `e_j`. -/
theorem leftFieldY_sq_eq_second_deriv {n : ℕ} (j : Fin n) (f : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    leftFieldY j (leftFieldY j f) η =
      deriv (deriv (fun s : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩))) 0 := by
  rw [leftFieldY_def]; congr 1; ext s; rw [leftFieldY_def]
  rw [show (fun u : ℝ ↦ f (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩ *
      ⟨0, u • EuclideanSpace.single j 1, 0⟩)) =
      fun u ↦ (fun v : ℝ ↦ f (η * ⟨0, v • EuclideanSpace.single j 1, 0⟩)) (s + u) by
    ext u; congr 1; rw [mul_assoc]; congr 1; ext <;> [simp; simp [add_smul]; simp]]
  simpa using deriv_comp_const_add (a := s)
    (f := fun v : ℝ ↦ f (η * ⟨0, v • EuclideanSpace.single j 1, 0⟩)) (x := (0 : ℝ))

private theorem second_deriv_integral_cos_exp {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (τ r2 α β : ℝ) (hr2 : ∀ s : ℝ, 0 ≤ r2 + 2 * β * s + s ^ 2) :
    let h := fun lam : ℝ ↦
      ((-(α ^ 2 * lam ^ 2) - 2 * freqA t lam + 4 * β ^ 2 * freqA t lam ^ 2) *
          Real.cos (lam * τ) +
        4 * α * β * lam * freqA t lam * Real.sin (lam * τ)) *
      Real.exp (-(freqA t lam * r2)) * freqB t lam ^ n
    deriv (deriv (fun s : ℝ ↦
        ∫ lam : ℝ, Real.cos (lam * (τ + α * s)) *
          Real.exp (-(freqA t lam * (r2 + 2 * β * s + s ^ 2))) * freqB t lam ^ n)) 0 =
      ∫ lam : ℝ, h lam ∧ Integrable h := by
  intro h
  let g : ℝ → ℝ → ℝ := fun s lam ↦
    Real.cos (lam * (τ + α * s)) *
      Real.exp (-(freqA t lam * (r2 + 2 * β * s + s ^ 2))) * freqB t lam ^ n
  let g' : ℝ → ℝ → ℝ := fun s lam ↦
    (-(α * lam) * Real.sin (lam * (τ + α * s)) -
      2 * (β + s) * freqA t lam * Real.cos (lam * (τ + α * s))) *
      Real.exp (-(freqA t lam * (r2 + 2 * β * s + s ^ 2))) * freqB t lam ^ n
  let g'' : ℝ → ℝ → ℝ := fun s lam ↦
    ((-(α ^ 2 * lam ^ 2) - 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2) *
        Real.cos (lam * (τ + α * s)) +
      4 * α * (β + s) * lam * freqA t lam * Real.sin (lam * (τ + α * s))) *
      Real.exp (-(freqA t lam * (r2 + 2 * β * s + s ^ 2))) * freqB t lam ^ n
  have h4t : (0 : ℝ) < 4 * t := by linarith
  have hE_le : ∀ s lam, Real.exp (-(freqA t lam * (r2 + 2 * β * s + s ^ 2))) ≤ 1 := fun s lam ↦
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg (freqA_pos ht lam).le (hr2 s)))
  have hB_pow : ∀ lam, freqB t lam ^ n = (4 * t)⁻¹ ^ n * sinhRatioR (4 * t * lam) ^ n :=
    fun lam ↦ by simp only [freqB, div_eq_inv_mul, mul_pow]
  have hcont_A : Continuous (freqA t) :=
    (continuous_sCothR.comp (continuous_const.mul continuous_id)).div_const _
  have hcont_B : Continuous (freqB t) :=
    (continuous_sinhRatioR.comp (continuous_const.mul continuous_id)).div_const _
  have hg_cont : ∀ s, Continuous (g s) := fun s ↦ by dsimp only [g]; fun_prop
  have hg'_cont : ∀ s, Continuous (g' s) := fun s ↦ by dsimp only [g']; fun_prop
  have hg''_cont : ∀ s, Continuous (g'' s) := fun s ↦ by dsimp only [g'']; fun_prop
  have hhasD_lin : ∀ s lam, HasDerivAt (fun u ↦ lam * (τ + α * u)) (lam * α) s := fun s lam ↦ by
    simpa using (((hasDerivAt_id s).const_mul α).const_add τ).const_mul lam
  have hhasD_exp : ∀ s lam, HasDerivAt
      (fun u ↦ Real.exp (-(freqA t lam * (r2 + 2 * β * u + u ^ 2))))
      (Real.exp (-(freqA t lam * (r2 + 2 * β * s + s ^ 2))) *
        (-(freqA t lam * (2 * β + 2 * s)))) s := fun s lam ↦ by
    have h1 : HasDerivAt (fun u ↦ r2 + 2 * β * u + u ^ 2) (2 * β + 2 * s) s := by
      convert (((hasDerivAt_id s).const_mul (2 * β)).const_add r2).add (hasDerivAt_pow 2 s) using 1
      · ext u; simp only [Pi.add_apply, id_eq]
      · norm_num
    exact ((h1.const_mul (freqA t lam)).neg).exp
  have hg_hasDeriv : ∀ s lam, HasDerivAt (fun u ↦ g u lam) (g' s lam) s := fun s lam ↦
    ((((Real.hasDerivAt_cos _).comp s (hhasD_lin s lam)).mul (hhasD_exp s lam)).mul_const
      (freqB t lam ^ n)).congr_deriv (by simp only [g', Function.comp_apply]; ring)
  have hg'_hasDeriv : ∀ s lam, HasDerivAt (fun u ↦ g' u lam) (g'' s lam) s := fun s lam ↦ by
    have hbra := (((Real.hasDerivAt_sin _).comp s (hhasD_lin s lam)).const_mul (-(α * lam))).sub
      ((by simpa using ((((hasDerivAt_id s).const_add β).const_mul 2).mul_const (freqA t lam)) :
        HasDerivAt (fun u ↦ 2 * (β + u) * freqA t lam) (2 * freqA t lam) s).mul
        ((Real.hasDerivAt_cos _).comp s (hhasD_lin s lam)))
    exact ((hbra.mul (hhasD_exp s lam)).mul_const (freqB t lam ^ n)).congr_deriv
      (by simp only [g'', Pi.sub_apply, Pi.mul_apply, Function.comp_apply]; ring)
  let M₀ : ℝ := max (4 * t)⁻¹ 1
  have hM₀ : 0 ≤ M₀ := by positivity
  let C₁ : ℝ := (|α| + 2 * (|β| + 1) * M₀) * (4 * t)⁻¹ ^ n
  let C₂ : ℝ := (α ^ 2 + 2 * M₀ + 4 * (|β| + 1) ^ 2 * M₀ ^ 2 + 4 * |α| * (|β| + 1) * M₀) *
    (4 * t)⁻¹ ^ n
  have hmul_eb : ∀ s lam {P K : ℝ}, 0 ≤ K → |P| ≤ K →
      ‖P * Real.exp (-(freqA t lam * (r2 + 2 * β * s + s ^ 2))) * freqB t lam ^ n‖ ≤
        K * (4 * t)⁻¹ ^ n * sinhRatioR (4 * t * lam) ^ n := fun s lam P K hK hP ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (pow_pos (freqB_pos ht lam) n), hB_pow]
    have h1 := mul_le_mul hP (hE_le s lam) (Real.exp_pos _).le hK
    rw [mul_one] at h1
    exact (mul_le_mul_of_nonneg_right h1 (mul_nonneg (pow_nonneg (inv_pos.mpr h4t).le n)
      (pow_nonneg (sinhRatioR_pos _).le n))).trans_eq (by ring)
  have hg'_bd : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ lam : ℝ,
      ‖g' s lam‖ ≤ C₁ * (1 + |lam|) ^ 1 * sinhRatioR (4 * t * lam) ^ n := fun s hs lam ↦ by
    have hsb : |β + s| ≤ |β| + 1 := (abs_add_le β s).trans (by linarith [abs_lt.mpr hs])
    have ha1 : |-(α * lam) * Real.sin (lam * (τ + α * s))| ≤ |α| * (1 + |lam|) := by
      rw [abs_mul, abs_neg, abs_mul]
      have h1 : |α| * |lam| ≤ |α| * (1 + |lam|) :=
        mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg α)
      exact (mul_le_mul h1 (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have ha2 : |2 * (β + s) * freqA t lam * Real.cos (lam * (τ + α * s))| ≤
        2 * (|β| + 1) * M₀ * (1 + |lam|) := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos zero_lt_two, abs_of_pos (freqA_pos ht lam)]
      have h3 : 2 * |β + s| * freqA t lam ≤ 2 * (|β| + 1) * M₀ * (1 + |lam|) := by
        have hA := freqA_le_lin ht lam
        have h2 := mul_le_mul (mul_le_mul_of_nonneg_left hsb zero_le_two) hA
          (freqA_pos ht lam).le (by positivity)
        linarith
      exact (mul_le_mul h3 (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have h1 : |-(α * lam) * Real.sin (lam * (τ + α * s)) -
        2 * (β + s) * freqA t lam * Real.cos (lam * (τ + α * s))| ≤
        (|α| + 2 * (|β| + 1) * M₀) * (1 + |lam|) := (abs_sub _ _).trans (by linarith)
    exact (hmul_eb s lam (by positivity) h1).trans_eq (by dsimp only [C₁]; ring)
  have hg''_bd : ∀ s ∈ Ioo (-1 : ℝ) 1, ∀ lam : ℝ,
      ‖g'' s lam‖ ≤ C₂ * (1 + |lam|) ^ 2 * sinhRatioR (4 * t * lam) ^ n := fun s hs lam ↦ by
    have hsb : |β + s| ≤ |β| + 1 := (abs_add_le β s).trans (by linarith [abs_lt.mpr hs])
    have hA := freqA_le_lin ht lam
    have h1l : (1 : ℝ) ≤ 1 + |lam| := by linarith [abs_nonneg lam]
    have h1l_sq : 1 + |lam| ≤ (1 + |lam|) ^ 2 := by nlinarith
    have hlam_sq : lam ^ 2 ≤ (1 + |lam|) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg lam]
    have hA_sq : freqA t lam ^ 2 ≤ M₀ ^ 2 * (1 + |lam|) ^ 2 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (freqA_pos ht lam).le hA 2
    have hsq_b : (β + s) ^ 2 ≤ (|β| + 1) ^ 2 := by
      rw [← sq_abs (β + s)]; exact pow_le_pow_left₀ (abs_nonneg _) hsb 2
    have htri : |-(α ^ 2 * lam ^ 2) - 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2| ≤
        (α ^ 2 + 2 * M₀ + 4 * (|β| + 1) ^ 2 * M₀ ^ 2) * (1 + |lam|) ^ 2 := by
      have h0 : |-(α ^ 2 * lam ^ 2) - 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2| ≤
          α ^ 2 * lam ^ 2 + 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2 := by
        calc |-(α ^ 2 * lam ^ 2) - 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2|
            = |-(α ^ 2 * lam ^ 2 + 2 * freqA t lam) + 4 * (β + s) ^ 2 * freqA t lam ^ 2| := by
                ring_nf
          _ ≤ |-(α ^ 2 * lam ^ 2 + 2 * freqA t lam)| + |4 * (β + s) ^ 2 * freqA t lam ^ 2| :=
              abs_add_le _ _
          _ = α ^ 2 * lam ^ 2 + 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2 := by
              rw [abs_neg,
                abs_of_nonneg (add_nonneg (mul_nonneg (sq_nonneg α) (sq_nonneg lam))
                  (by linarith [freqA_pos ht lam])),
                abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (sq_nonneg _))]
      have h3 := mul_le_mul hsq_b hA_sq (sq_nonneg _) (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left hlam_sq (sq_nonneg α)]
    have hc1 : |(-(α ^ 2 * lam ^ 2) - 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2) *
        Real.cos (lam * (τ + α * s))| ≤
        (α ^ 2 + 2 * M₀ + 4 * (|β| + 1) ^ 2 * M₀ ^ 2) * (1 + |lam|) ^ 2 := by
      rw [abs_mul]
      exact (mul_le_mul htri (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have hc2 : |4 * α * (β + s) * lam * freqA t lam * Real.sin (lam * (τ + α * s))| ≤
        4 * |α| * (|β| + 1) * M₀ * (1 + |lam|) ^ 2 := by
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos (freqA_pos ht lam)]
      have hprod : 4 * |α| * |β + s| * |lam| * freqA t lam ≤
          4 * |α| * (|β| + 1) * M₀ * (1 + |lam|) ^ 2 := by
        have h1 : 4 * |α| * |β + s| ≤ 4 * |α| * (|β| + 1) :=
          mul_le_mul_of_nonneg_left hsb (by positivity)
        have h2 : |lam| * freqA t lam ≤ (1 + |lam|) * (M₀ * (1 + |lam|)) :=
          mul_le_mul (by linarith) hA (freqA_pos ht lam).le (by positivity)
        have h3 := mul_le_mul h1 h2 (mul_nonneg (abs_nonneg lam) (freqA_pos ht lam).le)
          (by positivity)
        linarith
      exact (mul_le_mul hprod (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)).trans_eq
        (mul_one _)
    have hbr : |(-(α ^ 2 * lam ^ 2) - 2 * freqA t lam + 4 * (β + s) ^ 2 * freqA t lam ^ 2) *
        Real.cos (lam * (τ + α * s)) +
        4 * α * (β + s) * lam * freqA t lam * Real.sin (lam * (τ + α * s))| ≤
        (α ^ 2 + 2 * M₀ + 4 * (|β| + 1) ^ 2 * M₀ ^ 2 + 4 * |α| * (|β| + 1) * M₀) *
          (1 + |lam|) ^ 2 := (abs_add_le _ _).trans (by linarith)
    exact (hmul_eb s lam (by positivity) hbr).trans_eq (by dsimp only [C₂]; ring)
  have h0 : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hderiv1 : ∀ s ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt (fun u ↦ ∫ lam : ℝ, g u lam) (∫ lam : ℝ, g' s lam) s := fun s hs ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-1 : ℝ) 1)
      (bound := fun lam ↦ C₁ * (1 + |lam|) ^ 1 * sinhRatioR (4 * t * lam) ^ n)
      (isOpen_Ioo.mem_nhds hs)
      (Eventually.of_forall fun u ↦ (hg_cont u).aestronglyMeasurable)
      ((integrable_poly_mul_sinhRatioR_scale hn h4t ((4 * t)⁻¹ ^ n) 0).mono'
        (hg_cont s).aestronglyMeasurable (Eventually.of_forall fun lam ↦
          (hmul_eb s lam zero_le_one (Real.abs_cos_le_one (lam * (τ + α * s)))).trans_eq
            (by ring)))
      (hg'_cont s).aestronglyMeasurable
      (Eventually.of_forall fun lam u hu ↦ hg'_bd u hu lam)
      (integrable_poly_mul_sinhRatioR_scale hn h4t C₁ 1)
      (Eventually.of_forall fun lam u _ ↦ hg_hasDeriv u lam)).2
  have hev_deriv : deriv (fun u ↦ ∫ lam : ℝ, g u lam) =ᶠ[𝓝 (0 : ℝ)]
      fun s ↦ ∫ lam : ℝ, g' s lam := by
    filter_upwards [isOpen_Ioo.mem_nhds h0] with s hs; exact (hderiv1 s hs).deriv
  have hderiv2 : HasDerivAt (fun s ↦ ∫ lam : ℝ, g' s lam) (∫ lam : ℝ, g'' 0 lam) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (-1 : ℝ) 1)
      (bound := fun lam ↦ C₂ * (1 + |lam|) ^ 2 * sinhRatioR (4 * t * lam) ^ n)
      (isOpen_Ioo.mem_nhds h0)
      (Eventually.of_forall fun u ↦ (hg'_cont u).aestronglyMeasurable)
      ((integrable_poly_mul_sinhRatioR_scale hn h4t C₁ 1).mono'
        (hg'_cont 0).aestronglyMeasurable (Eventually.of_forall (hg'_bd 0 h0)))
      (hg''_cont 0).aestronglyMeasurable
      (Eventually.of_forall fun lam u hu ↦ hg''_bd u hu lam)
      (integrable_poly_mul_sinhRatioR_scale hn h4t C₂ 2)
      (Eventually.of_forall fun lam u _ ↦ hg'_hasDeriv u lam)).2
  have hg''0_eq : g'' 0 = h := by ext lam; simp [g'', h]
  exact ⟨by rw [hev_deriv.deriv_eq, hderiv2.deriv, hg''0_eq], by
    rw [← hg''0_eq]
    exact (integrable_poly_mul_sinhRatioR_scale hn h4t C₂ 2).mono'
      (hg''_cont 0).aestronglyMeasurable (Eventually.of_forall (hg''_bd 0 h0))⟩

/-- **Heat equation** on `HeisenbergGroupN n`: for every $n \ge 1$, $t > 0$, and
$\eta \in \mathbf{H}_n$,
$$\partial_t h_t(\eta) = \Delta_{\mathrm{H}} h_t(\eta).$$ -/
theorem heatEq_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t)
    (η : HeisenbergGroupN n) :
    deriv (fun s : ℝ ↦ heisenbergHeatKernel n s η) t =
      subLaplacian (heisenbergHeatKernel n t) η := by
  have h2t : (0 : ℝ) < 2 * t := by linarith
  have h4t : (0 : ℝ) < 4 * t := by linarith
  let dtF : ℝ → ℝ → ℝ := fun s lam ↦
    (4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 4 * (n : ℝ) * freqA s lam) *
      freqKern n s η lam
  have hcont_fk : ∀ s, 0 < s → Continuous (freqKern n s η) := fun s _ ↦
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).mul
      (Real.continuous_exp.comp
        (((continuous_sCothR.comp (continuous_const.mul continuous_id)).div_const _).mul
          continuous_const |>.neg))).mul
      (((continuous_sinhRatioR.comp (continuous_const.mul continuous_id)).div_const _).pow n)
  let M₁ : ℝ := max (2 * t)⁻¹ 4
  let C_t : ℝ := (4 * (2 * t)⁻¹ ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * (n : ℝ) * M₁) *
    (2 * t)⁻¹ ^ n
  have hdt_bd : ∀ s ∈ Ioo (t / 2) (2 * t), ∀ lam : ℝ,
      ‖dtF s lam‖ ≤ C_t * (1 + |lam|) ^ 1 * sinhRatioR (2 * t * lam) ^ n := fun s hs lam ↦ by
    have hs_pos : 0 < s := by linarith [hs.1]
    have h4s : 0 < 4 * s := by linarith
    have h4s_ge : 2 * t ≤ 4 * s := by linarith [hs.1]
    have hsr : sinhRatioR (4 * s * lam) ≤ sinhRatioR (2 * t * lam) :=
      sinhRatioR_le_of_le_abs (by
        rw [abs_mul (2 * t), abs_mul (4 * s), abs_of_pos h2t, abs_of_pos h4s]
        nlinarith [abs_nonneg lam])
    have hinv : (4 * s)⁻¹ ≤ (2 * t)⁻¹ := inv_anti₀ h2t h4s_ge
    have hB_le1 : freqB s lam ≤ (2 * t)⁻¹ := by
      rw [freqB, div_eq_inv_mul]
      exact (mul_le_mul hinv (sinhRatioR_le_one _) (sinhRatioR_pos _).le
        (inv_pos.mpr h2t).le).trans_eq (mul_one _)
    have hA_le : freqA s lam ≤ M₁ * (1 + |lam|) :=
      (freqA_le_lin hs_pos lam).trans (mul_le_mul_of_nonneg_right
        (max_le (hinv.trans (le_max_left _ _))
          (le_trans (by norm_num : (1 : ℝ) ≤ 4) (le_max_right _ _))) (by positivity))
    have hfk_bd : |freqKern n s η lam| ≤ (2 * t)⁻¹ ^ n * sinhRatioR (2 * t * lam) ^ n := by
      refine (abs_freqKern_le hs_pos η lam).trans ?_
      rw [← mul_pow, ← mul_pow]
      exact pow_le_pow_left₀ (mul_nonneg (inv_pos.mpr h4s).le (sinhRatioR_pos _).le)
        (mul_le_mul hinv hsr (sinhRatioR_pos _).le (inv_pos.mpr h2t).le) n
    have hfac_bd : |4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 4 * (n : ℝ) * freqA s lam| ≤
        (4 * (2 * t)⁻¹ ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * (n : ℝ) * M₁) * (1 + |lam|) := by
      have htri : |4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) - 4 * (n : ℝ) * freqA s lam| ≤
          4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 4 * (n : ℝ) * freqA s lam := by
        refine (abs_sub _ _).trans_eq ?_
        rw [abs_of_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) (by positivity)),
          abs_of_nonneg (mul_nonneg (by positivity) (freqA_pos hs_pos lam).le)]
      have hBsq : freqB s lam ^ 2 ≤ (2 * t)⁻¹ ^ 2 :=
        pow_le_pow_left₀ (freqB_pos hs_pos lam).le hB_le1 2
      have hterm1 : 4 * freqB s lam ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) ≤
          4 * (2 * t)⁻¹ ^ 2 * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) * (1 + |lam|) :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBsq (by norm_num : (0 : ℝ) ≤ 4))
          (by positivity)).trans (le_mul_of_one_le_right (by positivity)
            (by linarith [abs_nonneg lam]))
      have hterm2 := mul_le_mul_of_nonneg_left hA_le (show 0 ≤ 4 * (n : ℝ) by positivity)
      linarith
    rw [Real.norm_eq_abs, abs_mul, pow_one]
    have := mul_le_mul hfac_bd hfk_bd (abs_nonneg _) (by positivity)
    dsimp only [C_t]; linarith
  have ht_mem : t ∈ Ioo (t / 2) (2 * t) := ⟨by linarith, by linarith⟩
  have hdt_int : HasDerivAt (fun s : ℝ ↦ ∫ lam : ℝ, freqKern n s η lam)
      (∫ lam : ℝ, dtF t lam) t :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := Ioo (t / 2) (2 * t))
      (bound := fun lam ↦ C_t * (1 + |lam|) ^ 1 * sinhRatioR (2 * t * lam) ^ n)
      (isOpen_Ioo.mem_nhds ht_mem)
      (by filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
          exact (hcont_fk s (by linarith [hs.1])).aestronglyMeasurable)
      ((integrable_poly_mul_sinhRatioR_scale hn h4t ((4 * t)⁻¹ ^ n) 0).mono'
        (hcont_fk t ht).aestronglyMeasurable (Eventually.of_forall fun lam ↦ by
          simpa [Real.norm_eq_abs] using abs_freqKern_le ht η lam))
      ((((continuous_const.mul (((continuous_sinhRatioR.comp
          (continuous_const.mul continuous_id)).div_const _).pow 2)).mul continuous_const).sub
        (continuous_const.mul ((continuous_sCothR.comp
          (continuous_const.mul continuous_id)).div_const _))).mul (hcont_fk t ht)
        |>.aestronglyMeasurable)
      (Eventually.of_forall fun lam s hs ↦ hdt_bd s hs lam)
      (integrable_poly_mul_sinhRatioR_scale hn h2t C_t 1)
      (by filter_upwards [show ∀ᵐ lam : ℝ, lam ≠ 0 by rw [ae_iff]; simp] with lam hlam s hs
          exact hasDerivAt_freqKern_time (by linarith [hs.1]) hlam η)).2
  have htime_eq : deriv (fun s : ℝ ↦ heisenbergHeatKernel n s η) t =
      (1 / (2 * π ^ (n + 1))) * ∫ lam : ℝ, dtF t lam := by
    have hev : (fun s : ℝ ↦ heisenbergHeatKernel n s η) =ᶠ[𝓝 t]
        fun s ↦ (1 / (2 * π ^ (n + 1))) * ∫ lam : ℝ, freqKern n s η lam := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
      exact heisenbergHeatKernel_eq_freqKern hn hs η
    rw [hev.deriv_eq]; exact (hdt_int.const_mul _).deriv
  have hnorm_single : ∀ (v : EuclideanSpace ℝ (Fin n)) (j : Fin n) (s : ℝ),
      ‖v + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = ‖v‖ ^ 2 + 2 * v j * s + s ^ 2 :=
    fun v j s ↦ by
    rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, PiLp.norm_single, norm_one,
      mul_one, sq_abs, real_inner_smul_right, EuclideanSpace.inner_single_right]; simp; ring
  have hderiv2_mul : ∀ (c : ℝ) (f : ℝ → ℝ), deriv (deriv (fun s ↦ c * f s)) 0 =
      c * deriv (deriv f) 0 := fun c f ↦ by
    have h1 : deriv (fun s ↦ c * f s) = fun s ↦ c * deriv f s :=
      funext fun s ↦ deriv_const_mul_field c
    rw [h1, deriv_const_mul_field]
  have hsub_j : ∀ j : Fin n,
      leftFieldX j (leftFieldX j (heisenbergHeatKernel n t)) η +
      leftFieldY j (leftFieldY j (heisenbergHeatKernel n t)) η =
      (1 / (2 * π ^ (n + 1))) * ∫ lam : ℝ,
        (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) *
          freqKern n t η lam ∧
      Integrable (fun lam : ℝ ↦
        (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) *
          freqKern n t η lam) := fun j ↦ by
    have hX := second_deriv_integral_cos_exp hn ht η.τ (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) (-2 * η.y j) (η.x j)
      fun s ↦ by
        rw [show ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.x j * s + s ^ 2 =
          ‖η.x + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 + ‖η.y‖ ^ 2 by rw [hnorm_single]; ring]
        positivity
    have hY := second_deriv_integral_cos_exp hn ht η.τ (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) (2 * η.x j) (η.y j)
      fun s ↦ by
        rw [show ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2 =
          ‖η.x‖ ^ 2 + ‖η.y + s • EuclideanSpace.single j (1 : ℝ)‖ ^ 2 by rw [hnorm_single]; ring]
        positivity
    have hXeq : leftFieldX j (leftFieldX j (heisenbergHeatKernel n t)) η =
        (1 / (2 * π ^ (n + 1))) * deriv (deriv (fun s : ℝ ↦
          ∫ lam : ℝ, Real.cos (lam * (η.τ + (-2 * η.y j) * s)) *
            Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.x j * s + s ^ 2))) *
            freqB t lam ^ n)) 0 := by
      rw [leftFieldX_sq_eq_second_deriv]
      rw [show (fun s : ℝ ↦ heisenbergHeatKernel n t (η * ⟨s • EuclideanSpace.single j 1, 0, 0⟩)) =
          fun s ↦ (1 / (2 * π ^ (n + 1))) *
            ∫ lam : ℝ, Real.cos (lam * (η.τ + (-2 * η.y j) * s)) *
              Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.x j * s + s ^ 2))) *
              freqB t lam ^ n by
        ext s; rw [heisenbergHeatKernel_eq_freqKern hn ht]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        simp only [freqKern, mul_x, mul_y, mul_τ, add_zero, inner_zero_right, zero_sub,
          real_inner_smul_left, EuclideanSpace.inner_single_left, conj_trivial, hnorm_single]
        rw [show lam * (η.τ + 2 * -(s * (1 * η.y j))) = lam * (η.τ + (-2 * η.y j) * s) by ring,
          show ‖η.x‖ ^ 2 + 2 * η.x j * s + s ^ 2 + ‖η.y‖ ^ 2 =
            ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.x j * s + s ^ 2 by ring]]
      exact hderiv2_mul _ _
    have hYeq : leftFieldY j (leftFieldY j (heisenbergHeatKernel n t)) η =
        (1 / (2 * π ^ (n + 1))) * deriv (deriv (fun s : ℝ ↦
          ∫ lam : ℝ, Real.cos (lam * (η.τ + (2 * η.x j) * s)) *
            Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.y j * s + s ^ 2))) *
            freqB t lam ^ n)) 0 := by
      rw [leftFieldY_sq_eq_second_deriv]
      rw [show (fun s : ℝ ↦ heisenbergHeatKernel n t (η * ⟨0, s • EuclideanSpace.single j 1, 0⟩)) =
          fun s ↦ (1 / (2 * π ^ (n + 1))) *
            ∫ lam : ℝ, Real.cos (lam * (η.τ + (2 * η.x j) * s)) *
              Real.exp (-(freqA t lam * ((‖η.x‖ ^ 2 + ‖η.y‖ ^ 2) + 2 * η.y j * s + s ^ 2))) *
              freqB t lam ^ n by
        ext s; rw [heisenbergHeatKernel_eq_freqKern hn ht]
        congr 1; refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
        simp only [freqKern, mul_x, mul_y, mul_τ, add_zero, inner_zero_left, sub_zero,
          real_inner_smul_right, EuclideanSpace.inner_single_right, conj_trivial, hnorm_single]
        rw [show lam * (η.τ + 2 * (s * (1 * η.x j))) = lam * (η.τ + (2 * η.x j) * s) by ring,
          show ‖η.x‖ ^ 2 + (‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2) =
            ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 + 2 * η.y j * s + s ^ 2 by ring]]
      exact hderiv2_mul _ _
    have hpt : ∀ lam : ℝ,
        ((((-2 * η.y j) ^ 2 * lam ^ 2 * (-1) - 2 * freqA t lam +
            4 * η.x j ^ 2 * freqA t lam ^ 2) * Real.cos (lam * η.τ) +
          4 * (-2 * η.y j) * η.x j * lam * freqA t lam * Real.sin (lam * η.τ)) *
            Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * freqB t lam ^ n) +
        ((((2 * η.x j) ^ 2 * lam ^ 2 * (-1) - 2 * freqA t lam +
            4 * η.y j ^ 2 * freqA t lam ^ 2) * Real.cos (lam * η.τ) +
          4 * (2 * η.x j) * η.y j * lam * freqA t lam * Real.sin (lam * η.τ)) *
            Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * freqB t lam ^ n) =
        (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) *
          freqKern n t η lam := fun lam ↦ by
      have hpyth : freqA t lam ^ 2 - lam ^ 2 = freqB t lam ^ 2 := by
        have hsq := sCothR_sq_sub_sq (4 * t * lam)
        simp only [freqA, freqB]; field_simp; linear_combination hsq
      simp only [freqKern]
      linear_combination 4 * (η.x j ^ 2 + η.y j ^ 2) * Real.cos (lam * η.τ) *
        Real.exp (-(freqA t lam * (‖η.x‖ ^ 2 + ‖η.y‖ ^ 2))) * freqB t lam ^ n * hpyth
    refine ⟨?_, (hX.2.add hY.2).congr (Eventually.of_forall fun lam ↦ by
      simpa [mul_neg, mul_one, neg_mul] using hpt lam)⟩
    rw [hXeq, hYeq, hX.1, hY.1, ← mul_add, ← integral_add hX.2 hY.2]
    congr 1; exact integral_congr_ae (Eventually.of_forall fun lam ↦ by
      simpa [mul_neg, mul_one, neg_mul] using hpt lam)
  rw [htime_eq, subLaplacian_def]; simp_rw [fun j ↦ (hsub_j j).1]; rw [← Finset.mul_sum]; congr 1
  rw [← integral_finsetSum _ fun j _ ↦ (hsub_j j).2]
  refine integral_congr_ae (Eventually.of_forall fun lam ↦ ?_)
  have hnorm_sq : ‖η.x‖ ^ 2 + ‖η.y‖ ^ 2 = ∑ j : Fin n, (η.x j ^ 2 + η.y j ^ 2) := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [Real.norm_eq_abs, sq_abs]
  change dtF t lam = ∑ j : Fin n,
    (4 * freqB t lam ^ 2 * (η.x j ^ 2 + η.y j ^ 2) - 4 * freqA t lam) * freqKern n t η lam
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hnorm_sq,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  dsimp only [dtF]; ring

end HeatEquation

/-! ### 3. Unit Integral $\int_{\mathbf{H}_n} h_t(\eta)\,d\eta = 1$ -/

section UnitIntegral

private theorem integral_heisenbergHeatKernel_one_xy {n : ℕ} (hn : 1 ≤ n) (τ : ℝ) :
    ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      heisenbergHeatKernel n 1 ⟨p.1, p.2, τ⟩ =
      (1 / (8 * π)) * ∫ s : ℝ, Real.cos (s * τ / 4) * (Real.cosh s)⁻¹ ^ n := by
  have heq : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        heisenbergHeatKernel n 1 ⟨p.1, p.2, τ⟩) =
      fun p ↦ (1 / (2 * (4 * π) ^ (n + 1))) *
        ∫ s : ℝ, Real.cos (s * τ / 4) *
          Real.exp (-(sCothR s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) * sinhRatioR s ^ n := by
    ext p; rw [heisenbergHeatKernel_eq_cos_integral hn zero_lt_one]; simp
  rw [heq, integral_const_mul]
  have hjoint : Integrable (Function.uncurry fun
      (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (s : ℝ) ↦
        Real.cos (s * τ / 4) * Real.exp (-(sCothR s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) *
          sinhRatioR s ^ n) := by
    have hx : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) := by
      refine (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
        (V := EuclideanSpace ℝ (Fin n)) (b := ((1 / 4 : ℝ) : ℂ)) (by norm_num) 0 0).norm.congr
        (Eventually.of_forall fun x ↦ ?_)
      simp only [zero_mul, add_zero, Complex.norm_exp]; congr 1
      rw [show -((1 / 4 : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2 = ((-(1 / 4 : ℝ) * ‖x‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, Complex.ofReal_re]
    have hcont : Continuous (Function.uncurry fun
        (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) (s : ℝ) ↦
          Real.cos (s * τ / 4) * Real.exp (-(sCothR s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) *
            sinhRatioR s ^ n) := by
      change Continuous (fun q : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) × ℝ ↦
        Real.cos (q.2 * τ / 4) * Real.exp (-(sCothR q.2 * (‖q.1.1‖ ^ 2 + ‖q.1.2‖ ^ 2) / 4)) *
          sinhRatioR q.2 ^ n)
      exact ((Real.continuous_cos.comp ((continuous_snd.mul continuous_const).div_const _)).mul
        (Real.continuous_exp.comp
          ((((continuous_sCothR.comp continuous_snd).mul
            (((continuous_fst.comp continuous_fst).norm.pow 2).add
              ((continuous_snd.comp continuous_fst).norm.pow 2))).div_const _).neg))).mul
        ((continuous_sinhRatioR.comp continuous_snd).pow n)
    refine ((hx.mul_prod hx).mul_prod (by simpa using integrable_pow_mul_sinhRatioR_pow hn 0 :
      Integrable fun s : ℝ ↦ sinhRatioR s ^ n)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun ⟨⟨x, y⟩, s⟩ ↦ ?_)
    simp only [Function.uncurry_apply_pair, Real.norm_eq_abs, abs_mul,
      abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos (sinhRatioR_pos s) n)]
    have hexp : Real.exp (-(sCothR s * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4)) ≤
        Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2) * Real.exp (-(1 / 4 : ℝ) * ‖y‖ ^ 2) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      nlinarith [one_le_sCothR s, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
    simpa [one_mul] using mul_le_mul_of_nonneg_right
      (mul_le_mul (Real.abs_cos_le_one (s * τ / 4)) hexp (Real.exp_pos _).le zero_le_one)
      (pow_nonneg (sinhRatioR_pos s).le n)
  rw [integral_integral_swap hjoint]
  have hinner : ∀ s : ℝ,
      ∫ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        Real.cos (s * τ / 4) * Real.exp (-(sCothR s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) *
          sinhRatioR s ^ n =
      (4 * π) ^ n * (Real.cos (s * τ / 4) * (Real.cosh s)⁻¹ ^ n) := fun s ↦ by
    have hsep : (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.cos (s * τ / 4) * Real.exp (-(sCothR s * (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 4)) *
            sinhRatioR s ^ n) =
        fun p ↦ (Real.cos (s * τ / 4) * sinhRatioR s ^ n) *
          (Real.exp (-(sCothR s / 4) * ‖p.1‖ ^ 2) * Real.exp (-(sCothR s / 4) * ‖p.2‖ ^ 2)) := by
      ext ⟨x, y⟩
      rw [← Real.exp_add, show -(sCothR s / 4) * ‖x‖ ^ 2 + -(sCothR s / 4) * ‖y‖ ^ 2 =
        -(sCothR s * (‖x‖ ^ 2 + ‖y‖ ^ 2) / 4) by ring]; ring
    have hg : ∫ x : EuclideanSpace ℝ (Fin n), Real.exp (-(sCothR s / 4) * ‖x‖ ^ 2) =
        (π / (sCothR s / 4)) ^ ((n : ℝ) / 2) := by
      simpa [finrank_euclideanSpace_fin] using GaussianFourier.integral_rexp_neg_mul_sq_norm
        (V := EuclideanSpace ℝ (Fin n)) (div_pos (sCothR_pos s) (by norm_num))
    rw [hsep, integral_const_mul, Measure.volume_eq_prod,
      MeasureTheory.integral_prod_mul (fun x : EuclideanSpace ℝ (Fin n) ↦
        Real.exp (-(sCothR s / 4) * ‖x‖ ^ 2))
        (fun y : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-(sCothR s / 4) * ‖y‖ ^ 2)),
      hg, ← Real.rpow_add (div_pos Real.pi_pos (div_pos (sCothR_pos s) (by norm_num))),
      show ((n : ℝ) / 2) + ((n : ℝ) / 2) = (n : ℝ) by ring, Real.rpow_natCast]
    have hsc := sCothR_eq_sinhRatioR_mul_cosh s
    have hsh0 : sinhRatioR s ≠ 0 := (sinhRatioR_pos s).ne'
    have hch0 : Real.cosh s ≠ 0 := (Real.cosh_pos s).ne'
    rw [show π / (sCothR s / 4) = (4 * π) * (sinhRatioR s)⁻¹ * (Real.cosh s)⁻¹ by
      rw [hsc]; field_simp, mul_pow, mul_pow]
    have hcancel : sinhRatioR s ^ n * (sinhRatioR s)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ hsh0, one_pow]
    linear_combination Real.cos (s * τ / 4) * (4 * π) ^ n * (Real.cosh s)⁻¹ ^ n * hcancel
  simp_rw [hinner, integral_const_mul, ← mul_assoc]
  congr 1; have h4pi : (4 * π) ≠ 0 := by positivity
  rw [pow_succ]; field_simp; ring

private theorem integral_heisenbergHeatKernel_one {n : ℕ} (hn : 1 ≤ n) :
    ∫ η : HeisenbergGroupN n, heisenbergHeatKernel n 1 η = 1 := by
  let E := EuclideanSpace ℝ (Fin n)
  let eAll : (ℝ × (E × E)) ≃ᵐ HeisenbergGroupN n :=
    (MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc).trans measurableEquivProd.symm
  have hmp_swap : MeasurePreserving (MeasurableEquiv.prodComm : (ℝ × (E × E)) ≃ᵐ ((E × E) × ℝ))
      volume volume := by
    rw [Measure.volume_eq_prod, Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have hmp : MeasurePreserving eAll volume (volume : Measure (HeisenbergGroupN n)) :=
    (⟨measurableEquivProd.symm.measurable, volume_def.symm⟩ :
      MeasurePreserving (measurableEquivProd (n := n)).symm volume volume).comp
      (volume_preserving_prodAssoc.comp hmp_swap)
  have hint_prod : Integrable (fun q : ℝ × (E × E) ↦ heisenbergHeatKernel n 1 (eAll q)) :=
    (hmp.integrable_comp_emb eAll.measurableEmbedding).mpr
      (integrable_heisenbergHeatKernel hn zero_lt_one)
  have htrans : ∫ η : HeisenbergGroupN n, heisenbergHeatKernel n 1 η =
      ∫ τ : ℝ, ∫ p : E × E, heisenbergHeatKernel n 1 ⟨p.1, p.2, τ⟩ := by
    rw [← hmp.integral_comp eAll.measurableEmbedding, Measure.volume_eq_prod,
      integral_prod _ (by simpa [Measure.volume_eq_prod] using hint_prod)]; rfl
  let φ : ℝ → ℂ := fun ξ ↦ (((Real.cosh (8 * π * ξ))⁻¹ ^ n : ℝ) : ℂ)
  have hφ_cont : Continuous φ := Complex.continuous_ofReal.comp <|
    ((Real.continuous_cosh.comp (continuous_const.mul continuous_id)).inv₀
      fun _ ↦ (Real.cosh_pos _).ne').pow n
  have h8pi : (0 : ℝ) < 8 * π := by positivity
  have hφ_int : Integrable φ := by
    refine (integrable_poly_mul_sinhRatioR_scale hn h8pi 1 0).mono'
      hφ_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (pow_pos (inv_pos.mpr (Real.cosh_pos _)) n), pow_zero, mul_one, one_mul]
    refine pow_le_pow_left₀ (inv_pos.mpr (Real.cosh_pos _)).le ?_ n
    have hsc := sCothR_eq_sinhRatioR_mul_cosh (8 * π * ξ)
    have h1 := one_le_sCothR (8 * π * ξ)
    exact (inv_le_iff_one_le_mul₀ (Real.cosh_pos _)).mpr (by linarith)
  have hFφ : ∀ τ : ℝ, 𝓕 φ τ =
      ((∫ p : E × E, heisenbergHeatKernel n 1 ⟨p.1, p.2, τ⟩ : ℝ) : ℂ) := fun τ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, integral_heisenbergHeatKernel_one_xy hn τ]
    have hsub : ∫ ξ : ℝ, Complex.exp (((-2 * π * ξ * τ : ℝ) : ℂ) * Complex.I) • φ ξ =
        (8 * π)⁻¹ • ∫ s : ℝ, Complex.exp (((-(s * τ / 4) : ℝ) : ℂ) * Complex.I) *
            (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ) := by
      have h := Measure.integral_comp_mul_left
        (fun s : ℝ ↦ Complex.exp (((-(s * τ / 4) : ℝ) : ℂ) * Complex.I) *
          (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ)) (8 * π)
      rw [abs_of_pos (inv_pos.mpr h8pi)] at h
      rw [← h]; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      simp only [φ, smul_eq_mul]; congr 2; congr 1; congr 1
      have : π ≠ 0 := Real.pi_ne_zero; field_simp; ring
    rw [hsub, Complex.real_smul]
    have hint_s : Integrable (fun s : ℝ ↦
        Complex.exp (((-(s * τ / 4) : ℝ) : ℂ) * Complex.I) * (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ)) :=
      ((hφ_int.comp_mul_left' (inv_pos.mpr h8pi).ne').congr
        (show (fun s : ℝ ↦ φ ((8 * π)⁻¹ * s)) =ᶠ[ae volume]
            fun s : ℝ ↦ (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ) from
          Eventually.of_forall fun s ↦ by
            simp only [φ, mul_inv_cancel_left₀ h8pi.ne'])).norm.mono'
        ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          ((continuous_id.mul continuous_const).div_const _).neg).mul continuous_const)).mul
          (Complex.continuous_ofReal.comp
            ((Real.continuous_cosh.inv₀ fun x ↦ (Real.cosh_pos x).ne').pow n))
          |>.aestronglyMeasurable)
        (Eventually.of_forall fun s ↦ by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hre : (∫ s : ℝ, Complex.exp (((-(s * τ / 4) : ℝ) : ℂ) * Complex.I) *
        (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ)).re =
        ∫ s : ℝ, Real.cos (s * τ / 4) * (Real.cosh s)⁻¹ ^ n := by
      rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_s]
      exact integral_congr_ae (Eventually.of_forall fun s ↦ by
        simp only [Complex.reCLM_apply, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
          Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
          Real.cos_neg])
    have him : (∫ s : ℝ, Complex.exp (((-(s * τ / 4) : ℝ) : ℂ) * Complex.I) *
        (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ)).im = 0 := by
      rw [← Complex.imCLM_apply, ← ContinuousLinearMap.integral_comp_comm Complex.imCLM hint_s]
      have hneg := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
        (MeasurableEquiv.neg ℝ).measurableEmbedding (fun s : ℝ ↦
          (Complex.exp (((-(s * τ / 4) : ℝ) : ℂ) * Complex.I) *
            (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ)).im)
      have hodd : ∀ s : ℝ,
          (Complex.exp (((-((-s) * τ / 4) : ℝ) : ℂ) * Complex.I) *
            (((Real.cosh (-s))⁻¹ ^ n : ℝ) : ℂ)).im =
          -((Complex.exp (((-(s * τ / 4) : ℝ) : ℂ) * Complex.I) *
            (((Real.cosh s)⁻¹ ^ n : ℝ) : ℂ)).im) := fun s ↦ by
        simp only [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, Real.cosh_neg,
          neg_mul, neg_div, neg_neg, Real.sin_neg]
      simp only [Complex.imCLM_apply]; simp only [hodd, integral_neg] at hneg; linarith
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hre,
        one_div]
    · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, him,
        mul_zero]
  have hFφ_int : Integrable (𝓕 φ) := by
    rw [show 𝓕 φ = fun τ ↦
      ((∫ p : E × E, heisenbergHeatKernel n 1 ⟨p.1, p.2, τ⟩ : ℝ) : ℂ) from funext hFφ]
    have hprod : Integrable (fun q : ℝ × (E × E) ↦ heisenbergHeatKernel n 1 (eAll q))
        (volume.prod volume) := by simpa [Measure.volume_eq_prod] using hint_prod
    exact Complex.ofRealCLM.integrable_comp hprod.integral_prod_left
  have hinv := congrFun (hφ_cont.fourierInv_fourier_eq hφ_int hFφ_int) (0 : ℝ)
  rw [Real.fourierInv_eq'] at hinv
  simp only [inner_zero_right, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    one_smul, hFφ, φ, Real.cosh_zero, inv_one, one_pow, Complex.ofReal_one] at hinv
  have hre_inv := congrArg Complex.re hinv
  have hint_re : Integrable (fun τ : ℝ ↦
      ((∫ p : E × E, heisenbergHeatKernel n 1 ⟨p.1, p.2, τ⟩ : ℝ) : ℂ)) := by
    simpa only [show (fun τ : ℝ ↦
      ((∫ p : E × E, heisenbergHeatKernel n 1 ⟨p.1, p.2, τ⟩ : ℝ) : ℂ)) = 𝓕 φ from
      (funext hFφ).symm] using hFφ_int
  rw [← Complex.reCLM_apply,
    ← ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_re] at hre_inv
  simp only [Complex.reCLM_apply, Complex.ofReal_re, Complex.one_re] at hre_inv
  rw [htrans, hre_inv]

/-- **Unit mass** of the Gaveau–Hulanicki heat kernel: for every $n \ge 1$ and $t > 0$,
$$\int_{\mathbf{H}_n} h_t(\eta)\,d\eta = 1.$$ -/
theorem integral_heisenbergHeatKernel {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∫ η : HeisenbergGroupN n, heisenbergHeatKernel n t η = 1 := by
  rw [show heisenbergHeatKernel n t = fun η ↦
      t ^ (-(n + 1 : ℤ)) * heisenbergHeatKernel n 1 (dilation (Real.sqrt t)⁻¹ η) from
      funext (heisenbergHeatKernel_eq_unit n ht),
    integral_const_mul, integral_comp_dilation_real (inv_pos.mpr (Real.sqrt_pos.mpr ht)),
    integral_heisenbergHeatKernel_one hn, mul_one]
  have hpow : (Real.sqrt t)⁻¹ ^ (-(2 * n + 2 : ℝ)) = t ^ ((n + 1 : ℕ) : ℝ) := by
    rw [Real.inv_rpow (Real.sqrt_nonneg t), Real.rpow_neg (Real.sqrt_nonneg t), inv_inv,
      Real.sqrt_eq_rpow, ← Real.rpow_mul ht.le]; congr 1; push_cast; ring
  rw [hpow, Real.rpow_natCast,
    show -(n + 1 : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
    inv_mul_cancel₀ (pow_ne_zero _ ht.ne')]

end UnitIntegral

/-! ### 4. Parabolic Minimum Principle, Nonnegativity, and Convolution Semigroup -/

section ParabolicAndSemigroup

/-- Continuity of the Korányi norm on `HeisenbergGroupN n`. -/
theorem continuous_koranyiNorm {n : ℕ} : Continuous (koranyiNorm (n := n)) := by
  simpa [dist_eq] using continuous_id.dist (continuous_const (y := (1 : HeisenbergGroupN n)))

/-- Every closed Korányi ball around the identity is compact. -/
theorem isCompact_closedBall_one {n : ℕ} (R : ℝ) :
    IsCompact (Metric.closedBall (1 : HeisenbergGroupN n) R) := by
  rcases lt_or_ge R 0 with hR | hR
  · rw [Metric.closedBall_eq_empty.mpr hR]; exact isCompact_empty
  have hbox : IsCompact (homeomorphProd.symm ''
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R ×ˢ
          Metric.closedBall (0 : ℝ) (R ^ 2)))) :=
    ((isCompact_closedBall _ _).prod ((isCompact_closedBall _ _).prod
      (isCompact_closedBall _ _))).image homeomorphProd.symm.continuous
  refine hbox.of_isClosed_subset isClosed_closedBall fun η hη ↦ ?_
  have hk : koranyiNorm η ≤ R := by simpa [Metric.mem_closedBall, dist_eq] using hη
  refine ⟨equivProd η, ⟨?_, ?_, ?_⟩, equivProd.symm_apply_apply η⟩
  · simpa [Metric.mem_closedBall] using (norm_x_le_koranyiNorm η).trans hk
  · simpa [Metric.mem_closedBall] using (norm_y_le_koranyiNorm η).trans hk
  · simpa [Metric.mem_closedBall, Real.dist_eq] using
      (abs_τ_le_koranyiNorm_sq η).trans (pow_le_pow_left₀ (koranyiNorm_nonneg η) hk 2)

/-- Every closed Korányi ball has finite Haar measure. -/
theorem volume_closedBall_lt_top {n : ℕ} (η : HeisenbergGroupN n) (R : ℝ) :
    volume (Metric.closedBall η R) < ⊤ := by
  rcases lt_or_ge R 0 with hR | hR
  · simp [Metric.closedBall_eq_empty.mpr hR]
  · rw [volume_closedBall_eq η hR]
    exact ENNReal.mul_lt_top (unitKoranyiBallVol_lt_top n) ENNReal.ofReal_lt_top

/-- Every closed Korányi ball of positive radius has strictly positive real Haar measure. -/
theorem volume_closedBall_pos {n : ℕ} (η : HeisenbergGroupN n) {R : ℝ} (hR : 0 < R) :
    0 < (volume (Metric.closedBall η R)).toReal := by
  rw [volume_closedBall_eq η hR.le, ENNReal.toReal_mul]
  exact mul_pos (ENNReal.toReal_pos (unitKoranyiBallVol_pos n).ne' (unitKoranyiBallVol_lt_top n).ne)
    (ENNReal.toReal_pos (by positivity) ENNReal.ofReal_lt_top.ne)

/-- **Parabolic minimum principle** on `HeisenbergGroupN n`: a solution $u$ of the heat equation
$\partial_t u = \Delta_{\mathrm{H}} u$ on $(0, T] \times \mathbf{H}_n$, continuous on
$[0, T] \times \mathbf{H}_n$, nonnegative at $t = 0$, and vanishing uniformly as
$|\eta|_{\mathbf{H}_n} \to \infty$, is nonnegative throughout $[0, T] \times \mathbf{H}_n$. -/
theorem parabolic_nonneg_of_heatEq {n : ℕ} {T : ℝ} (hT : 0 < T)
    {u : ℝ → HeisenbergGroupN n → ℝ}
    (hcont : ContinuousOn (fun p : ℝ × HeisenbergGroupN n ↦ u p.1 p.2) (Icc 0 T ×ˢ univ))
    (hc2 : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      ContDiffAt ℝ 2 (u t ∘ equivProd.symm) (equivProd η))
    (hdiff : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n, DifferentiableAt ℝ (fun s ↦ u s η) t)
    (heq : ∀ t ∈ Ioc 0 T, ∀ η : HeisenbergGroupN n,
      deriv (fun s ↦ u s η) t = subLaplacian (u t) η)
    (h0 : ∀ η : HeisenbergGroupN n, 0 ≤ u 0 η)
    (hvan : ∀ ε > 0, ∃ R : ℝ, ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n,
      R < koranyiNorm η → |u t η| < ε) :
    ∀ t ∈ Icc 0 T, ∀ η : HeisenbergGroupN n, 0 ≤ u t η := by
  intro t₁ ht₁ η₁
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (2 * (T + 1))
  have hε : 0 < ε := by positivity
  obtain ⟨R₀, hR₀⟩ := hvan (δ / 2) (by linarith)
  let R : ℝ := max (max R₀ 0) (koranyiNorm η₁) + 1
  let v : ℝ × HeisenbergGroupN n → ℝ := fun p ↦ u p.1 p.2 + ε * p.1
  let K : Set (ℝ × HeisenbergGroupN n) := Icc 0 T ×ˢ Metric.closedBall (1 : HeisenbergGroupN n) R
  have hv_cont : ContinuousOn v K :=
    (hcont.mono (prod_mono Subset.rfl (subset_univ _))).add
      (continuousOn_const.mul continuousOn_fst)
  have hη₁K : (t₁, η₁) ∈ K := ⟨ht₁, by
    simp only [Metric.mem_closedBall, dist_eq, inv_one, one_mul]
    linarith [le_max_right (max R₀ 0) (koranyiNorm η₁)]⟩
  obtain ⟨⟨t₀, η₀⟩, hmem₀, hmin₀⟩ :=
    (isCompact_Icc.prod (isCompact_closedBall_one R)).exists_isMinOn ⟨(t₁, η₁), hη₁K⟩ hv_cont
  have hbound : -(δ / 2) ≤ v (t₀, η₀) := by
    by_contra hlt; push Not at hlt
    have hk_le : koranyiNorm η₀ ≤ R₀ := by
      by_contra hgt; push Not at hgt
      have h1 := (abs_lt.mp (hR₀ t₀ hmem₀.1 η₀ hgt)).1
      have h2 : 0 ≤ ε * t₀ := mul_nonneg hε.le hmem₀.1.1
      dsimp only [v] at hlt; linarith
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le hmem₀.1.1 with rfl | hpos
      · have := h0 η₀; dsimp only [v] at hlt; linarith
      · exact hpos
    have ht₀ : t₀ ∈ Ioc 0 T := ⟨ht₀_pos, hmem₀.1.2⟩
    have hloc_space : IsLocalMin (u t₀) η₀ := by
      have hball : Metric.ball (1 : HeisenbergGroupN n) R ∈ 𝓝 η₀ :=
        isOpen_ball.mem_nhds (by
          simp only [Metric.mem_ball, dist_eq, inv_one, one_mul]
          linarith [le_max_left R₀ 0, le_max_left (max R₀ 0) (koranyiNorm η₁)])
      filter_upwards [hball] with η hη
      have hmin_η : v (t₀, η₀) ≤ v (t₀, η) := hmin₀ ⟨hmem₀.1, ball_subset_closedBall hη⟩
      dsimp only [v] at hmin_η; linarith
    have hsub_nn : 0 ≤ subLaplacian (u t₀) η₀ :=
      subLaplacian_nonneg_of_isLocalMin (hc2 t₀ ht₀ η₀) hloc_space
    have hderiv_v : HasDerivAt (fun s : ℝ ↦ v (s, η₀)) (subLaplacian (u t₀) η₀ + ε) t₀ := by
      have h1 := (hdiff t₀ ht₀ η₀).hasDerivAt; rw [heq t₀ ht₀ η₀] at h1
      have h2 : HasDerivAt (fun s : ℝ ↦ ε * s) ε t₀ := by
        simpa using (hasDerivAt_id t₀).const_mul ε
      exact h1.add h2
    have hderiv_nonpos : subLaplacian (u t₀) η₀ + ε ≤ 0 := by
      refine le_of_tendsto hderiv_v.tendsto_slope_zero_left ?_
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht₀_pos)] with h hh
      have hs_mem : t₀ + h ∈ Icc 0 T := ⟨by linarith [hh.1], by linarith [hh.2, hmem₀.1.2]⟩
      have hge : v (t₀, η₀) ≤ v (t₀ + h, η₀) := hmin₀ ⟨hs_mem, hmem₀.2⟩
      rw [smul_eq_mul]
      exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr hh.2.le) (by linarith)
    linarith
  have hle₁ : v (t₀, η₀) ≤ v (t₁, η₁) := hmin₀ hη₁K
  have hεt : ε * t₁ ≤ δ / 2 := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [ht₁.2]
  dsimp only [v] at hle₁; linarith

/-- Left-to-right change of variables for convolution with `heisenbergHeatKernel`. -/
theorem integral_mul_heisenbergHeatKernel_eq_right {n : ℕ} (t : ℝ) (v : HeisenbergGroupN n → ℝ)
    (η : HeisenbergGroupN n) :
    ∫ ζ : HeisenbergGroupN n, v ζ * heisenbergHeatKernel n t (ζ⁻¹ * η) =
      ∫ ζ : HeisenbergGroupN n, v (η * ζ⁻¹) * heisenbergHeatKernel n t ζ := by
  have h1 := integral_inv_eq_self (fun ζ : HeisenbergGroupN n ↦
    v (η * ζ) * heisenbergHeatKernel n t ζ⁻¹) (volume : Measure (HeisenbergGroupN n))
  have h2 := integral_mul_left_eq_self (μ := (volume : Measure (HeisenbergGroupN n)))
    (fun ζ : HeisenbergGroupN n ↦ v ζ * heisenbergHeatKernel n t (ζ⁻¹ * η)) η
  simp only [mul_inv_rev, inv_mul_cancel_right] at h2
  rw [← h2, ← h1]; simp only [inv_inv]


end ParabolicAndSemigroup

end HeisenbergGroupN
