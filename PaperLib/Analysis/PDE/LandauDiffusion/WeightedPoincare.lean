/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.LandauDiffusion.Divergence

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Gressman–Krieger–Strain Weighted Poincaré Inequality

Convolutional derivative identity, kernel bilinear $L^2$ pairing, and the sharp
Gressman–Krieger–Strain nonlocal weighted Poincaré identity and inequality for the
$d$-dimensional Landau–Coulomb collision kernel `PDE.landauKernel` and diffusion matrix
`PDE.landauMatrix` on `EuclideanSpace ℝ (Fin d)` ($d \ge 3$) in Lean under standard Lean
axioms:

1. **Translation-derivative identity**: `PDE.fderiv_landauMatrix_eq_landauMatrix_fderiv`
   establishes $D(A_{ij}[h])(x)(v) = A_{ij}[Dh(\cdot)(v)](x)$ for $h \in C^1(\mathbb{R}^d)
   \cap L^1(\mathbb{R}^d)$ with $\nabla h \in L^1(\mathbb{R}^d)$.
2. **Kernel bilinear $L^2$ pairing**: `PDE.integral_gradient_landauKernel_gradient_eq_sq`
   proves $\int_{\mathbb{R}^d} \langle \nabla h(x), \int_{\mathbb{R}^d} K_d(x - y)
   \nabla h(y)\,dy \rangle\,dx = \int_{\mathbb{R}^d} h(x)^2\,dx$ when $h$ and $\nabla h$
   are also bounded on $\mathbb{R}^d$.
3. **Gressman–Krieger–Strain weighted Poincaré identity and inequalities**: for $p > 1$ and
   nonnegative $u \in C^1(\mathbb{R}^d) \cap L^1(\mathbb{R}^d)$ with $\nabla u \in
   L^1(\mathbb{R}^d)$ and bounded $u, \nabla u$:
   * `PDE.gressman_krieger_strain_identity` proves product integrability and the exact
     symmetric difference identity for $\Delta_{u,p}(x, y) = u(y)^{1/2}\nabla(u^{p/2})(x)
     - u(x)^{1/2}\nabla(u^{p/2})(y)$;
   * `PDE.gressman_krieger_strain_poincare` deduces the Bochner bound
     $\int u^{p+1} \le ((p + 1) / p)^2 \int \langle \nabla(u^{p/2}), A[u]\nabla(u^{p/2})
     \rangle$;
   * `PDE.lintegral_gressman_krieger_strain_poincare` proves the unconditional
     `[0, ∞]` `lintegral` inequality without assuming finite dissipation.
4. **Gaussian witness and nonnegativity sharpness**:
   `PDE.gressman_krieger_strain_gaussian_witness` verifies all hypotheses and strict
   positivity of both integrals on `wholeSpaceGaussian 1 1` at $p = 2$, while
   `PDE.gressman_krieger_strain_sign_sharpness` shows on `-wholeSpaceGaussian 1 1` that
   the hypothesis $u \ge 0$ cannot be dropped.

## Main declarations

* `PDE.fderiv_landauMatrix_eq_landauMatrix_fderiv`
* `PDE.integral_gradient_landauKernel_gradient_eq_sq`
* `PDE.gressman_krieger_strain_identity`
* `PDE.gressman_krieger_strain_poincare`
* `PDE.lintegral_gressman_krieger_strain_poincare`
* `PDE.gressman_krieger_strain_gaussian_witness`
* `PDE.gressman_krieger_strain_sign_sharpness`
-/

public section

noncomputable section

namespace PDE

open Filter KineticTransport MeasureTheory Metric Set Topology TauCeti.PDE
open scoped ContDiff ENNReal Gradient RealInnerProductSpace

private abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-! ### 1. Whole-Space Integration by Parts via Smooth Radial Cutoffs -/

section IntegrationByParts

private lemma integral_mul_pointwiseDiv_eq_neg_integral_inner_gradient {d : ℕ}
    {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_int : Integrable φ volume)
    (hgrad_int : Integrable (gradient φ) volume)
    {F : E d → E d} (hF : ContDiff ℝ 1 F) {M : ℝ} (hFM : ∀ x, ‖F x‖ ≤ M)
    (hdiv_int : Integrable (fun x ↦ φ x * pointwiseDiv F x) volume) :
    ∫ x, φ x * pointwiseDiv F x = -∫ x, inner ℝ (gradient φ x) (F x) := by
  have hM0 : 0 ≤ M := (norm_nonneg (F 0)).trans (hFM 0)
  let χ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let χn : ℕ → E d → ℝ := fun n x ↦ χ (ε n • x)
  let Φ : ℕ → E d → ℝ := fun n x ↦ χn n x * φ x
  have hχn_cs (n : ℕ) : HasCompactSupport (χn n) := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_closedBall (0 : E d) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
    refine hx (χ.zero_of_le_dist ?_)
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hε_pos n)]
    dsimp [ε]; rw [one_div, le_inv_mul_iff₀ (by positivity)]; linarith
  have hχn_cd (n : ℕ) : ContDiff ℝ 1 (χn n) :=
    (χ.contDiff (n := 1)).comp (contDiff_id.const_smul (ε n))
  have hΦ_cd (n : ℕ) : ContDiff ℝ 1 (Φ n) := (hχn_cd n).mul hφ
  have hΦ_cs (n : ℕ) : HasCompactSupport (Φ n) := (hχn_cs n).mul_right
  have hχn_fd (n : ℕ) (x : E d) : HasFDerivAt (χn n) (ε n • fderiv ℝ χ (ε n • x)) x :=
    (((χ.contDiff (n := 1)).differentiable one_ne_zero (ε n • x)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).const_smul (ε n))).congr_fderiv (by ext w; simp [smul_apply])
  have hΦ_fd (n : ℕ) (x : E d) :
      HasFDerivAt (Φ n) (φ x • (ε n • fderiv ℝ χ (ε n • x)) + χn n x • fderiv ℝ φ x) x :=
    ((hχn_fd n x).mul (hφ.differentiable one_ne_zero x).hasFDerivAt).congr_fderiv
      (by ext w; simp [add_apply, smul_apply, smul_eq_mul]; ring)
  have hFi_cd (i : Fin d) : ContDiff ℝ 1 (fun w ↦ F w i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hF
  have hGi_int (n : ℕ) (i : Fin d) :
      Integrable (fun x ↦ fderiv ℝ (Φ n) x (EuclideanSpace.single i 1) * F x i) volume :=
    ((((hΦ_cd n).continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
      (hFi_cd i).continuous).integrable_of_hasCompactSupport
      (((hΦ_cs n).fderiv_apply (𝕜 := ℝ) (EuclideanSpace.single i 1)).mul_right)
  have hFi_int (n : ℕ) (i : Fin d) :
      Integrable (fun x ↦ Φ n x * fderiv ℝ (fun w ↦ F w i) x (EuclideanSpace.single i 1))
        volume :=
    ((hΦ_cd n).continuous.mul (((hFi_cd i).continuous_fderiv one_ne_zero).clm_apply
      continuous_const)).integrable_of_hasCompactSupport ((hΦ_cs n).mul_right)
  have hibp_coord (n : ℕ) (i : Fin d) :
      ∫ x, Φ n x * fderiv ℝ (fun w ↦ F w i) x (EuclideanSpace.single i 1) =
        -∫ x, fderiv ℝ (Φ n) x (EuclideanSpace.single i 1) * F x i := by
    have h3 : Integrable (fun x ↦ Φ n x * F x i) volume :=
      ((hΦ_cd n).continuous.mul (hFi_cd i).continuous).integrable_of_hasCompactSupport
        ((hΦ_cs n).mul_right)
    simpa only [ContinuousLinearMap.mul_apply'] using
      integral_bilinear_hasFDerivAt_right_eq_neg_left_of_integrable
        (B := ContinuousLinearMap.mul ℝ ℝ) (hGi_int n i) (hFi_int n i) h3
        (fun x _ ↦ (hΦ_cd n).differentiable one_ne_zero x |>.hasFDerivAt)
        (fun x _ ↦ (hFi_cd i).differentiable one_ne_zero x |>.hasFDerivAt)
  have hφg_cont : Continuous (gradient φ) := hφ.continuous_gradient one_ne_zero
  have hinner_int : Integrable (fun x ↦ inner ℝ (gradient φ x) (F x)) volume :=
    (hgrad_int.norm.mul_const M).mono' (hφg_cont.inner hF.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hFM x) (norm_nonneg _)))
  have hibp_sum (n : ℕ) :
      ∫ x, χn n x * (φ x * pointwiseDiv F x) =
        -(∫ x, ε n * φ x * fderiv ℝ χ (ε n • x) (F x)) -
          ∫ x, χn n x * inner ℝ (gradient φ x) (F x) := by
    have hlhs : ∫ x, χn n x * (φ x * pointwiseDiv F x) =
        ∑ i : Fin d, ∫ x, Φ n x * fderiv ℝ (fun w ↦ F w i) x (EuclideanSpace.single i 1) := by
      rw [← integral_finsetSum Finset.univ fun i _ ↦ hFi_int n i]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [Φ]
      rw [pointwiseDiv_eq_sum (hF.differentiable one_ne_zero x), ← mul_assoc, Finset.mul_sum]
    have herr_int : Integrable (fun x ↦ ε n * φ x * fderiv ℝ χ (ε n • x) (F x)) volume := by
      refine ((continuous_const.mul hφ.continuous).mul
        ((((χ.contDiff (n := 1)).continuous_fderiv one_ne_zero).comp
          (continuous_const_smul (ε n))).clm_apply hF.continuous)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : E d) (2 * ((n : ℝ) + 1))) fun x hx ↦ ?_)
      rw [mem_closedBall_zero_iff]; by_contra hgt; push Not at hgt
      have hnot : ε n • x ∉ tsupport (χ : E d → ℝ) := by
        rw [χ.tsupport_eq, mem_closedBall_zero_iff, not_le, norm_smul, Real.norm_eq_abs,
          abs_of_pos (hε_pos n)]
        change 2 < ε n * ‖x‖; dsimp [ε]; rw [one_div, lt_inv_mul_iff₀ (by positivity)]; linarith
      have hχ0 : (χ : E d → ℝ) =ᶠ[𝓝 (ε n • x)] 0 :=
        Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hnot) fun w hw ↦
          image_eq_zero_of_notMem_tsupport hw
      exact hx (by simp [hχ0.fderiv_eq])
    have hmain_int : Integrable (fun x ↦ χn n x * inner ℝ (gradient φ x) (F x)) volume :=
      hinner_int.norm.mono'
        ((hχn_cd n).continuous.mul (hφg_cont.inner hF.continuous)).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg, Real.norm_eq_abs]
          exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one)
    have hrhs_pt (x : E d) :
        (∑ i : Fin d, fderiv ℝ (Φ n) x (EuclideanSpace.single i 1) * F x i) =
          ε n * φ x * fderiv ℝ χ (ε n • x) (F x) + χn n x * inner ℝ (gradient φ x) (F x) := by
      have hFrepr : F x = ∑ i : Fin d, F x i • EuclideanSpace.single i (1 : ℝ) := by
        ext k; simp [Pi.single_apply]
      have hL (L : E d →L[ℝ] ℝ) :
          (∑ i : Fin d, L (EuclideanSpace.single i 1) * F x i) = L (F x) := by
        conv_rhs => rw [hFrepr]
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
      simp_rw [(hΦ_fd n x).fderiv, add_apply, smul_apply, smul_eq_mul, add_mul,
        Finset.sum_add_distrib]
      have h1 : (∑ i : Fin d, φ x * (ε n * fderiv ℝ χ (ε n • x) (EuclideanSpace.single i 1)) *
            F x i) = ε n * φ x * fderiv ℝ χ (ε n • x) (F x) := by
        rw [← hL (fderiv ℝ χ (ε n • x)), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h2 : (∑ i : Fin d, χn n x * fderiv ℝ φ x (EuclideanSpace.single i 1) * F x i) =
          χn n x * inner ℝ (gradient φ x) (F x) := by
        rw [inner_gradient_left, ← hL (fderiv ℝ φ x), Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [h1, h2]
    rw [hlhs, Finset.sum_congr rfl fun i _ ↦ hibp_coord n i, Finset.sum_neg_distrib,
      ← integral_finsetSum Finset.univ fun i _ ↦ hGi_int n i,
      integral_congr_ae (ae_of_all _ hrhs_pt), integral_add herr_int hmain_int]
    ring
  have hχn_lim (x : E d) : Tendsto (fun n ↦ χn n x) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hε_lim.eventually (gt_mem_nhds (by positivity : 0 < 1 / (‖x‖ + 1)))]
      with n hn
    refine (χ.one_of_mem_closedBall ?_).symm
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hε_pos n)]
    have hlt := mul_lt_mul_of_pos_right hn (by positivity : 0 < ‖x‖ + 1)
    rw [one_div_mul_cancel (by positivity)] at hlt
    nlinarith [norm_nonneg x, hε_pos n]
  have h_dom {g : E d → ℝ} (hg : Integrable g volume) :
      Tendsto (fun n ↦ ∫ x, χn n x * g x) atTop (𝓝 (∫ x, g x)) :=
    tendsto_integral_filter_of_dominated_convergence (fun x ↦ ‖g x‖)
      (Eventually.of_forall fun n ↦
        (hχn_cd n).continuous.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg χ.nonneg, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) χ.le_one)
      hg.norm (ae_of_all _ fun x ↦ by simpa only [one_mul] using (hχn_lim x).mul_const (g x))
  obtain ⟨Cχ, hCχ⟩ := ((χ.contDiff.continuous_fderiv one_ne_zero).bounded_above_of_compact_support
    (χ.hasCompactSupport.fderiv ℝ))
  have hCχ0 : 0 ≤ Cχ := (norm_nonneg _).trans (hCχ 0)
  have hR_err : Tendsto (fun n ↦ ∫ x, ε n * φ x * fderiv ℝ χ (ε n • x) (F x)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa only [zero_mul] using hε_lim.mul_const (Cχ * M * ∫ x, ‖φ x‖))
    refine (norm_integral_le_of_norm_le (hφ_int.norm.const_mul (ε n * Cχ * M))
      (ae_of_all _ fun x ↦ ?_)).trans_eq (by rw [integral_const_mul]; ring)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (hε_pos n), ← Real.norm_eq_abs]
    have hfd_le : |fderiv ℝ χ (ε n • x) (F x)| ≤ Cχ * M :=
      ((fderiv ℝ χ (ε n • x)).le_opNorm (F x)).trans
        (mul_le_mul (hCχ (ε n • x)) (hFM x) (norm_nonneg _) hCχ0)
    calc ε n * ‖φ x‖ * |fderiv ℝ χ (ε n • x) (F x)|
        ≤ ε n * ‖φ x‖ * (Cχ * M) :=
          mul_le_mul_of_nonneg_left hfd_le (mul_nonneg (hε_pos n).le (norm_nonneg _))
      _ = ε n * Cχ * M * ‖φ x‖ := by ring
  have hR_lim : Tendsto
      (fun n ↦ -(∫ x, ε n * φ x * fderiv ℝ χ (ε n • x) (F x)) -
        ∫ x, χn n x * inner ℝ (gradient φ x) (F x))
      atTop (𝓝 (-∫ x, inner ℝ (gradient φ x) (F x))) := by
    simpa only [neg_zero, zero_sub] using hR_err.neg.sub (h_dom hinner_int)
  exact tendsto_nhds_unique (h_dom hdiv_int) (hR_lim.congr fun n ↦ (hibp_sum n).symm)

private lemma integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable_of_bdd {d : ℕ}
    {φ : E d → ℝ} (hφ : ContDiff ℝ 1 φ) (hφ_int : Integrable φ volume)
    (hgrad_int : Integrable (gradient φ) volume)
    {ψ : E d → ℝ} (hψ : ContDiff ℝ 1 ψ) {M : ℝ} (hψM : ∀ y, |ψ y| ≤ M)
    (v : E d) (hφψ'_int : Integrable (fun y ↦ φ y * fderiv ℝ ψ y v) volume) :
    ∫ y, φ y * fderiv ℝ ψ y v = -∫ y, fderiv ℝ φ y v * ψ y := by
  let F : E d → E d := fun y ↦ ψ y • v
  have hF_cd : ContDiff ℝ 1 F := hψ.smul contDiff_const
  have hF_bdd (y : E d) : ‖F y‖ ≤ M * ‖v‖ := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_right (hψM y) (norm_nonneg v)
  have hdiv_F (y : E d) : pointwiseDiv F y = fderiv ℝ ψ y v := by
    rw [pointwiseDiv_eq_sum (hF_cd.differentiable one_ne_zero y)]
    have hcoord (i : Fin d) :
        fderiv ℝ (fun w ↦ F w i) y (EuclideanSpace.single i 1) =
          v i * fderiv ℝ ψ y (EuclideanSpace.single i 1) := by
      have hfd := ((hψ.differentiable one_ne_zero y).hasFDerivAt.mul_const (v i)).fderiv
      change fderiv ℝ (fun w ↦ ψ w * v i) y (EuclideanSpace.single i 1) = _
      rw [hfd]; simp
    simp_rw [hcoord]
    have hvrepr : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext k; simp [Pi.single_apply]
    conv_rhs => rw [hvrepr]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
  have hibp := integral_mul_pointwiseDiv_eq_neg_integral_inner_gradient hφ hφ_int hgrad_int
    hF_cd hF_bdd (by simpa only [hdiv_F] using hφψ'_int)
  simp_rw [hdiv_F] at hibp
  rw [hibp]; congr 1
  exact integral_congr_ae (ae_of_all _ fun y ↦ by
    dsimp only [F]; rw [real_inner_smul_right, inner_gradient_left, mul_comm])

end IntegrationByParts

/-! ### 2. Convolutional Derivative Identity and Kernel Bilinear $L^2$ Pairing -/

section KernelBilinearPairing

private lemma integrable_landauKernel_toEuclideanLin_of_bounded {d : ℕ} (hd : 2 ≤ d)
    {V : E d → E d} (hV_int : Integrable V volume) {B : ℝ} (hVB : ∀ y, ‖V y‖ ≤ B) (x : E d) :
    Integrable (fun y ↦ (landauKernel d (x - y)).toEuclideanLin (V y)) volume := by
  have hentry (i j : Fin d) :
      Integrable (fun y ↦ V y j * landauKernel d (x - y) i j) volume :=
    integrable_mul_landauKernel_of_bounded hd ((EuclideanSpace.proj (𝕜 := ℝ) j).integrable_comp
      hV_int) (fun y ↦ (PiLp.norm_apply_le (V y) j).trans (hVB y)) x i j
  have hveq : (fun y ↦ (landauKernel d (x - y)).toEuclideanLin (V y)) =
      fun y ↦ ∑ i : Fin d, (∑ j : Fin d, V y j * landauKernel d (x - y) i j) •
        EuclideanSpace.single i (1 : ℝ) := by
    ext y i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply, mul_comm]
  rw [hveq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (integrable_finsetSum Finset.univ fun j _ ↦ hentry i j).smul_const _

/-- **Translation-derivative identity for `landauMatrix`** (`\label{lem:ld-wp-kernel-l2}`(a)):
for `d ≥ 3` and `h ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` with `gradient h ∈ L^1(ℝ^d)`, every directional
derivative of `y ↦ landauMatrix d h y i j` commutes with the Landau–Coulomb convolution:
`fderiv ℝ (fun y ↦ landauMatrix d h y i j) x v = landauMatrix d (fun y ↦ fderiv ℝ h y v) x i j`. -/
theorem fderiv_landauMatrix_eq_landauMatrix_fderiv {d : ℕ} (hd : 3 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_int : Integrable h volume) (hgrad_int : Integrable (gradient h) volume)
    (x v : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    fderiv ℝ (fun y ↦ landauMatrix d h y i j) x v =
      landauMatrix d (fun y ↦ fderiv ℝ h y v) x i j := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hc0 : 0 ≤ landauConst d := landauConst_nonneg (by omega)
  let χ : ContDiffBump (0 : E d) := ⟨1, 2, zero_lt_one, one_lt_two⟩
  let g_far : E d → ℝ := fun w ↦ (1 - χ w) * landauKernel d w i j
  have hg_far_cd : ContDiff ℝ ∞ g_far := by
    rw [contDiff_iff_contDiffAt]; intro z
    rcases eq_or_ne z 0 with rfl | hz
    · exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
        (χ.eventuallyEq_one.mono fun w hw ↦ by simp [g_far, hw])
    · exact (contDiffAt_const (c := (1 : ℝ)).sub χ.contDiff.contDiffAt).mul
        (contDiffAt_landauKernel_apply d hz i j)
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : E d) 2).exists_bound_of_continuousOn
    hg_far_cd.continuous.continuousOn
  let K₀ : ℝ := max M₀ (landauConst d * (2 : ℝ) ^ (2 - (d : ℝ)))
  have hK₀ (z : E d) : |g_far z| ≤ K₀ := by
    by_cases hz : z ∈ closedBall (0 : E d) 2
    · exact (by simpa [Real.norm_eq_abs] using hM₀ z hz : |g_far z| ≤ M₀).trans (le_max_left _ _)
    · have hgt : 2 < ‖z‖ := by simpa [mem_closedBall_zero_iff] using hz
      have hχ0 : χ z = 0 := χ.zero_of_le_dist (by simpa [χ, dist_zero_right] using hgt.le)
      simp only [g_far, hχ0, sub_zero, one_mul]
      exact ((abs_landauKernel_apply_le (by omega) z i j).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_two hgt.le (by linarith))
          hc0)).trans (le_max_right _ _)
  obtain ⟨M₁, hM₁⟩ := (isCompact_closedBall (0 : E d) 2).exists_bound_of_continuousOn
    (hg_far_cd.continuous_fderiv (by simp)).continuousOn
  let C₁ : ℝ := 2 * (d : ℝ) * landauConst d
  let K₁ : ℝ := max M₁ (C₁ * (2 : ℝ) ^ (1 - (d : ℝ)))
  have hK₁ (z : E d) : ‖fderiv ℝ g_far z‖ ≤ K₁ := by
    by_cases hz : z ∈ closedBall (0 : E d) 2
    · exact (hM₁ z hz).trans (le_max_left _ _)
    · have hgt : 2 < ‖z‖ := by simpa [mem_closedBall_zero_iff] using hz
      have hz0 : z ≠ 0 := norm_pos_iff.mp (zero_lt_two.trans hgt)
      have hz_ts : z ∉ tsupport (χ : E d → ℝ) := by
        rw [χ.tsupport_eq, show χ.rOut = 2 from rfl]; exact hz
      have hnhds : g_far =ᶠ[𝓝 z] fun w ↦ landauKernel d w i j :=
        Filter.mem_of_superset ((isClosed_tsupport _).isOpen_compl.mem_nhds hz_ts) fun w hw ↦ by
          simp [g_far, image_eq_zero_of_notMem_tsupport hw]
      rw [hnhds.fderiv_eq]
      exact ((norm_fderiv_landauKernel_apply_le hd hz0 i j).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos zero_lt_two hgt.le (by linarith))
          (mul_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg d)) hc0))).trans
        (le_max_right _ _)
  have hnear_base : Integrable (fun z : E d ↦ χ z * landauKernel d z i j) volume :=
    ((locallyIntegrable_landauKernel hd i j).integrable_smul_right_of_hasCompactSupport
      χ.continuous χ.hasCompactSupport).congr (ae_of_all _ fun z ↦ mul_comm _ _)
  have hnear_clm : Integrable
      (fun z : E d ↦ (χ z * landauKernel d z i j) • fderiv ℝ h (x - z)) volume := by
    obtain ⟨L, hL⟩ := (isCompact_closedBall x 3).exists_bound_of_continuousOn
      (hh.continuous_fderiv one_ne_zero).continuousOn
    refine (hnear_base.norm.const_mul (max L 0)).mono'
      (hnear_base.aestronglyMeasurable.smul
        ((hh.continuous_fderiv one_ne_zero).comp (continuous_sub_left x)).aestronglyMeasurable)
      (ae_of_all _ fun z ↦ ?_)
    by_cases hz : z ∈ ball (0 : E d) 2
    · have hxz : x - z ∈ closedBall x 3 := by
        rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
        exact (mem_ball_zero_iff.mp hz).le.trans (by norm_num)
      rw [norm_smul, mul_comm (max L 0)]
      exact mul_le_mul_of_nonneg_left ((hL _ hxz).trans (le_max_left _ _)) (norm_nonneg _)
    · simp [χ.zero_of_le_dist (by simpa [χ, mem_ball, dist_zero_right] using hz)]
  have hfar_clm : Integrable (fun y : E d ↦ h y • fderiv ℝ g_far (x - y)) volume :=
    (hh_int.norm.const_mul K₁).mono'
      (hh_int.aestronglyMeasurable.smul
        ((hg_far_cd.continuous_fderiv (by simp)).comp
          (continuous_sub_left x)).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [norm_smul, mul_comm K₁]
        exact mul_le_mul_of_nonneg_left (hK₁ (x - y)) (norm_nonneg _))
  rw [(hasFDerivAt_landauMatrix_apply hd χ hh hh_int x i j).fderiv, add_apply,
    ContinuousLinearMap.integral_apply hnear_clm v, ContinuousLinearMap.integral_apply hfar_clm v]
  have hnear_eq :
      (∫ z : E d, ((χ z * landauKernel d z i j) • fderiv ℝ h (x - z)) v) =
        ∫ y : E d, fderiv ℝ h y v * (χ (x - y) * landauKernel d (x - y) i j) := by
    rw [← integral_sub_left_eq_self
      (fun y : E d ↦ fderiv ℝ h y v * (χ (x - y) * landauKernel d (x - y) i j)) volume x]
    exact integral_congr_ae (ae_of_all _ fun z ↦ by
      simp only [smul_apply, smul_eq_mul, sub_sub_cancel, mul_comm])
  have hnear_int_y :
      Integrable (fun y : E d ↦ fderiv ℝ h y v * (χ (x - y) * landauKernel d (x - y) i j))
        volume :=
    ((hnear_clm.apply_continuousLinearMap v).comp_sub_left x).congr
      (ae_of_all _ fun y ↦ by simp only [smul_apply, smul_eq_mul, sub_sub_cancel, mul_comm])
  let ψ : E d → ℝ := fun y ↦ g_far (x - y)
  have hψ_cd : ContDiff ℝ 1 ψ := (hg_far_cd.of_le (by simp)).comp (contDiff_const.sub contDiff_id)
  have hψ_fd (y : E d) : fderiv ℝ ψ y v = -fderiv ℝ g_far (x - y) v := by
    have hcomp := (((hg_far_cd.differentiable (by simp) (x - y)).hasFDerivAt).comp y
      ((hasFDerivAt_const x y).sub (hasFDerivAt_id y))).fderiv
    change fderiv ℝ ψ y = _ at hcomp; rw [hcomp]; simp
  have hhψ'_int : Integrable (fun y : E d ↦ h y * fderiv ℝ ψ y v) volume :=
    (hfar_clm.apply_continuousLinearMap v).neg.congr
      (ae_of_all _ fun y ↦ by simp only [Pi.neg_apply, smul_apply, smul_eq_mul, hψ_fd y, mul_neg])
  have hibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable_of_bdd hh hh_int hgrad_int
    hψ_cd (fun y ↦ hK₀ (x - y)) v hhψ'_int
  have hfar_eq : (∫ y : E d, (h y • fderiv ℝ g_far (x - y)) v) =
      ∫ y : E d, fderiv ℝ h y v * g_far (x - y) := by
    have hneg : (∫ y : E d, h y * fderiv ℝ ψ y v) =
        -∫ y : E d, (h y • fderiv ℝ g_far (x - y)) v :=
      (integral_congr_ae (ae_of_all _ fun y ↦ by
        simp only [smul_apply, smul_eq_mul, hψ_fd y, mul_neg])).trans (integral_neg _)
    linarith [hibp, hneg]
  have hfdh_int : Integrable (fun y : E d ↦ fderiv ℝ h y v) volume :=
    (hgrad_int.norm.mul_const ‖v‖).mono'
      (((hh.continuous_fderiv one_ne_zero).clm_apply continuous_const).aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [← inner_gradient_left, Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
  have hfar_int_y : Integrable (fun y : E d ↦ fderiv ℝ h y v * g_far (x - y)) volume :=
    (hfdh_int.norm.mul_const K₀).mono'
      (hfdh_int.aestronglyMeasurable.mul hψ_cd.continuous.aestronglyMeasurable)
      (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hK₀ (x - y)) (abs_nonneg _))
  rw [hnear_eq, hfar_eq, ← integral_add hnear_int_y hfar_int_y, landauMatrix_apply]
  exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only [g_far]; ring)

/-- **Kernel bilinear $L^2$ pairing** (`\label{lem:ld-wp-kernel-l2}`(b)): for `d ≥ 3` and
`h ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` with `gradient h ∈ L^1(ℝ^d)` and bounded `h, gradient h`,
`∫ x, ⟪∇h(x), ∫ y, K_d(x - y) ∇h(y)⟫ = ∫ x, h(x)^2`. -/
theorem integral_gradient_landauKernel_gradient_eq_sq {d : ℕ} (hd : 3 ≤ d)
    {h : EuclideanSpace ℝ (Fin d) → ℝ} (hh : ContDiff ℝ 1 h)
    (hh_int : Integrable h volume) (hgrad_int : Integrable (gradient h) volume)
    {B : ℝ} (hBh : ∀ x, |h x| ≤ B ∧ ‖gradient h x‖ ≤ B) :
    ∫ x, inner ℝ (gradient h x)
      (∫ y, (landauKernel d (x - y)).toEuclideanLin (gradient h y)) = ∫ x, h x ^ 2 := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hB0 : 0 ≤ B := (abs_nonneg (h 0)).trans (hBh 0).1
  have hcoord_eq (y : E d) (i : Fin d) :
      gradient h y i = fderiv ℝ h y (EuclideanSpace.single i 1) := by
    rw [← inner_gradient_left, EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  have hconv_eq (x : E d) :
      (∫ y, (landauKernel d (x - y)).toEuclideanLin (gradient h y)) =
        -newtonianField d h x := by
    have hvec_int :=
      integrable_landauKernel_toEuclideanLin_of_bounded (by omega) hgrad_int
        (fun y ↦ (hBh y).2) x
    ext j
    have hproj : (∫ y, (landauKernel d (x - y)).toEuclideanLin (gradient h y)) j =
        ∫ y, ((landauKernel d (x - y)).toEuclideanLin (gradient h y)) j :=
      ((EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hvec_int).symm
    have hcoord_y (y : E d) :
        ((landauKernel d (x - y)).toEuclideanLin (gradient h y)) j =
          ∑ i : Fin d, fderiv ℝ h y (EuclideanSpace.single i 1) *
            landauKernel d (x - y) i j := by
      simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [(landauKernel_isSymm d (x - y)).apply j i, hcoord_eq y i, mul_comm]
    have hentry_symm (i : Fin d) :
        Integrable (fun y ↦ fderiv ℝ h y (EuclideanSpace.single i 1) *
          landauKernel d (x - y) i j) volume := by
      have hgi := integrable_mul_landauKernel_of_bounded (by omega)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hgrad_int)
        (fun y ↦ (PiLp.norm_apply_le (gradient h y) i).trans (hBh y).2) x i j
      exact hgi.congr (ae_of_all _ fun y ↦ by simp only [PiLp.proj_apply, hcoord_eq y i])
    rw [hproj, integral_congr_ae (ae_of_all _ hcoord_y),
      integral_finsetSum Finset.univ fun i _ ↦ hentry_symm i]
    have hsum_A :
        (∑ i : Fin d, ∫ y, fderiv ℝ h y (EuclideanSpace.single i 1) *
          landauKernel d (x - y) i j) =
          ∑ i : Fin d, fderiv ℝ (fun y ↦ landauMatrix d h y i j) x
            (EuclideanSpace.single i 1) :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [fderiv_landauMatrix_eq_landauMatrix_fderiv hd hh hh_int hgrad_int x
          (EuclideanSpace.single i 1) i j, landauMatrix_apply]
    rw [hsum_A, sum_fderiv_landauMatrix_eq_neg_newtonianField hd hh hh_int x j, PiLp.neg_apply]
  have hp_gt : (d : ℝ) < ((d + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hh_memLp : MemLp h (ENNReal.ofReal ((d + 1 : ℕ) : ℝ)) volume := by
    have hp0 : ENNReal.ofReal ((d + 1 : ℕ) : ℝ) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    rw [← integrable_norm_rpow_iff hh_int.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    refine (hh_int.norm.const_mul (B ^ d)).mono'
      (hh.continuous.norm.rpow_const fun _ ↦ Or.inr (Nat.cast_nonneg _)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hBh x).1 d
  have hh_memL1 : MemLp h (ENNReal.ofReal 1) volume := by
    simpa only [ENNReal.ofReal_one] using memLp_one_iff_integrable.mpr hh_int
  obtain ⟨c₀, _, hc₀⟩ := norm_newtonianField_le_Lp_mul_Lq (by omega : 2 ≤ d)
    (p := 1) (q := ((d + 1 : ℕ) : ℝ)) le_rfl (by exact_mod_cast (by omega : 1 < d)) hp_gt
  have hE_cd : ContDiff ℝ 1 (newtonianField d h) :=
    contDiff_one_newtonianField hd hh hh_int
  have hh2_int : Integrable (fun x ↦ h x * pointwiseDiv (newtonianField d h) x) volume := by
    simp_rw [pointwiseDiv_newtonianField hd hh hh_int]
    exact (hh_int.norm.const_mul B).mono' (hh.continuous.mul hh.continuous).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, ← Real.norm_eq_abs (h x)]
        exact mul_le_mul_of_nonneg_right (hBh x).1 (norm_nonneg _))
  have hibp := integral_mul_pointwiseDiv_eq_neg_integral_inner_gradient hh hh_int hgrad_int
    hE_cd (fun x ↦ hc₀ hh_memL1 hh_memLp x) hh2_int
  simp_rw [pointwiseDiv_newtonianField hd hh hh_int, ← sq] at hibp
  simp_rw [hconv_eq, inner_neg_right, integral_neg]
  linarith [hibp]

end KernelBilinearPairing

/-! ### 3. Gressman–Krieger–Strain Weighted Poincaré Identity and Inequality -/

section WeightedPoincare

private def rpowPos (α t : ℝ) : ℝ := if 0 < t then t ^ α else 0

private lemma rpowPos_of_nonneg {α t : ℝ} (hα : 0 < α) (ht : 0 ≤ t) :
    rpowPos α t = t ^ α := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [rpowPos, Real.zero_rpow hα.ne']
  · simp [rpowPos, hpos]

private lemma abs_rpowPos_le (α t : ℝ) : |rpowPos α t| ≤ |t| ^ α := by
  by_cases ht : 0 < t
  · simp only [rpowPos, ht, ↓reduceIte, abs_of_pos (Real.rpow_pos_of_pos ht α), abs_of_pos ht]
    exact le_rfl
  · simp only [rpowPos, ht, ↓reduceIte, abs_zero]
    exact Real.rpow_nonneg (abs_nonneg t) α

private lemma hasDerivAt_rpowPos {α : ℝ} (hα : 1 < α) (t : ℝ) :
    HasDerivAt (rpowPos α) (α * rpowPos (α - 1) t) t := by
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have hev : rpowPos α =ᶠ[𝓝 t] 0 := by
      filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 0)
      simp [rpowPos, not_lt.mpr hs.le]
    rw [show α * rpowPos (α - 1) t = 0 by simp [rpowPos, not_lt.mpr ht.le]]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  · rw [show α * rpowPos (α - 1) 0 = 0 by simp [rpowPos], hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Continuous (fun s : ℝ ↦ |s| ^ (α - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (α - 1)) (𝓝[≠] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : α - 1 ≠ 0)] using
        (h1.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero_norm (fun s ↦ ?_) hlim
    simp only [zero_add, rpowPos, lt_irrefl, ↓reduceIte, sub_zero, smul_eq_mul, Real.norm_eq_abs]
    by_cases hs : 0 < s
    · simp only [hs, ↓reduceIte, abs_of_pos hs]
      rw [abs_mul, abs_of_pos (inv_pos.mpr hs), abs_of_pos (Real.rpow_pos_of_pos hs α),
        ← Real.rpow_neg_one s, ← Real.rpow_add hs, show (-1 : ℝ) + α = α - 1 by ring]
    · simp only [hs, ↓reduceIte, mul_zero, abs_zero]
      exact Real.rpow_nonneg (abs_nonneg s) _
  · have hev : rpowPos α =ᶠ[𝓝 t] fun s ↦ s ^ α := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s); simp [rpowPos, hs]
    rw [show α * rpowPos (α - 1) t = α * t ^ (α - 1) by simp [rpowPos, ht]]
    exact (Real.hasDerivAt_rpow_const (p := α) (Or.inl ht.ne')).congr_of_eventuallyEq hev

private lemma contDiff_one_rpowPos {α : ℝ} (hα : 1 < α) : ContDiff ℝ 1 (rpowPos α) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_rpowPos hα t).differentiableAt, ?_⟩
  rw [show deriv (rpowPos α) = fun t ↦ α * rpowPos (α - 1) t from
    funext fun t ↦ (hasDerivAt_rpowPos hα t).deriv]
  refine continuous_const.mul (continuous_iff_continuousAt.mpr fun t ↦ ?_)
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · refine (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) t).congr ?_
    filter_upwards [isOpen_Iio.mem_nhds ht] with s (hs : s < 0)
    simp [rpowPos, not_lt.mpr hs.le]
  · rw [ContinuousAt, show rpowPos (α - 1) 0 = 0 by simp [rpowPos]]
    have h1 : Continuous (fun s : ℝ ↦ |s| ^ (α - 1)) :=
      continuous_abs.rpow_const fun _ ↦ Or.inr (by linarith)
    have hlim : Tendsto (fun s : ℝ ↦ |s| ^ (α - 1)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by linarith : α - 1 ≠ 0)] using (h1.continuousAt (x := 0)).tendsto
    exact squeeze_zero_norm (fun s ↦ by simpa [Real.norm_eq_abs] using abs_rpowPos_le _ s) hlim
  · refine (continuousAt_id.rpow_const (p := α - 1) (Or.inl ht.ne')).congr ?_
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s (hs : 0 < s); simp [rpowPos, hs]

private lemma rpow_half_add_one_properties {d : ℕ} {p : ℝ} (hp : 1 < p)
    {u : E d → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_int : Integrable u volume) (hgrad_int : Integrable (gradient u) volume)
    {B : ℝ} (hBu : ∀ x, u x ≤ B ∧ ‖gradient u x‖ ≤ B) :
    let h : E d → ℝ := fun x ↦ u x ^ ((p + 1) / 2)
    ContDiff ℝ 1 h ∧
      (∀ x, gradient h x = ((p + 1) / 2 * u x ^ ((p - 1) / 2)) • gradient u x) ∧
      Integrable h volume ∧ Integrable (gradient h) volume ∧
      (∃ B_h ≥ 0, ∀ x, |h x| ≤ B_h ∧ ‖gradient h x‖ ≤ B_h) ∧
      (∀ x, u x ^ (1 / 2 : ℝ) • gradient (fun y ↦ u y ^ (p / 2)) x =
        (p / (p + 1)) • gradient h x) ∧
      Measurable (gradient (fun y ↦ u y ^ (p / 2))) ∧
      Integrable (fun x ↦ u x ^ (p + 1)) volume ∧
      (∀ x, h x ^ 2 = u x ^ (p + 1)) := by
  intro h
  have hB0 : 0 ≤ B := (hu_nn 0).trans (hBu 0).1
  have hα : 1 < (p + 1) / 2 := by linarith
  have hpm1 : 0 < (p - 1) / 2 := by linarith
  have hh_eq : h = rpowPos ((p + 1) / 2) ∘ u :=
    funext fun x ↦ (rpowPos_of_nonneg (by linarith) (hu_nn x)).symm
  have hh_cd : ContDiff ℝ 1 h := by rw [hh_eq]; exact (contDiff_one_rpowPos hα).comp hu
  have hh_grad (x : E d) :
      gradient h x = ((p + 1) / 2 * u x ^ ((p - 1) / 2)) • gradient u x := by
    have hfd : HasFDerivAt h
        ((((p + 1) / 2) * rpowPos ((p + 1) / 2 - 1) (u x)) • fderiv ℝ u x) x := by
      rw [hh_eq]
      exact (hasDerivAt_rpowPos hα (u x)).comp_hasFDerivAt x
        (hu.differentiable one_ne_zero x).hasFDerivAt
    have hrw : rpowPos ((p + 1) / 2 - 1) (u x) = u x ^ ((p - 1) / 2) := by
      rw [show (p + 1) / 2 - 1 = (p - 1) / 2 by ring]; exact rpowPos_of_nonneg hpm1 (hu_nn x)
    simp only [gradient, hfd.fderiv, hrw, map_smul]
  have hh_int : Integrable h volume := by
    refine (hu_int.norm.const_mul (B ^ ((p - 1) / 2))).mono' hh_cd.continuous.aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_nn x) _), Real.norm_of_nonneg (hu_nn x)]
    rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
    · simp [← h0, Real.zero_rpow (by linarith : (p + 1) / 2 ≠ 0)]
    · rw [show (p + 1) / 2 = (p - 1) / 2 + 1 by ring, Real.rpow_add_one hpos.ne']
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hu_nn x) (hBu x).1 hpm1.le) (hu_nn x)
  have hgh_int : Integrable (gradient h) volume := by
    refine (hgrad_int.norm.const_mul ((p + 1) / 2 * B ^ ((p - 1) / 2))).mono'
      (hh_cd.continuous_gradient one_ne_zero).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    have hux : 0 ≤ u x := hu_nn x
    rw [hh_grad x, norm_smul, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hux (hBu x).1 hpm1.le) (by positivity))
      (norm_nonneg _)
  let B_h : ℝ := max (B ^ ((p + 1) / 2)) ((p + 1) / 2 * B ^ ((p - 1) / 2) * B)
  have hBh0 : 0 ≤ B_h := le_max_of_le_left (Real.rpow_nonneg hB0 _)
  have hBh (x : E d) : |h x| ≤ B_h ∧ ‖gradient h x‖ ≤ B_h := by
    have hux : 0 ≤ u x := hu_nn x
    refine ⟨?_, ?_⟩
    · rw [abs_of_nonneg (Real.rpow_nonneg hux _)]
      exact (Real.rpow_le_rpow hux (hBu x).1 (by linarith)).trans (le_max_left _ _)
    · rw [hh_grad x, norm_smul, Real.norm_of_nonneg (by positivity)]
      have h1 : (p + 1) / 2 * u x ^ ((p - 1) / 2) ≤ (p + 1) / 2 * B ^ ((p - 1) / 2) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hux (hBu x).1 hpm1.le) (by positivity)
      exact (mul_le_mul h1 (hBu x).2 (norm_nonneg _) (by positivity)).trans (le_max_right _ _)
  have hg_piecewise (x : E d) :
      gradient (fun y ↦ u y ^ (p / 2)) x =
        if 0 < u x then (p / 2 * u x ^ (p / 2 - 1)) • gradient u x else 0 := by
    rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
    · simp only [← h0, lt_irrefl, ↓reduceIte]
      have hmin : IsLocalMin (fun y ↦ u y ^ (p / 2)) x :=
        Eventually.of_forall fun y ↦ by
          dsimp only; rw [← h0, Real.zero_rpow (by linarith : p / 2 ≠ 0)]
          exact Real.rpow_nonneg (hu_nn y) _
      simp [gradient, hmin.fderiv_eq_zero]
    · simp only [hpos, ↓reduceIte]
      have hfd : fderiv ℝ (fun y ↦ u y ^ (p / 2)) x =
          (p / 2 * u x ^ (p / 2 - 1)) • fderiv ℝ u x :=
        ((Real.hasDerivAt_rpow_const (p := p / 2) (Or.inl hpos.ne')).comp_hasFDerivAt x
          (hu.differentiable one_ne_zero x).hasFDerivAt).fderiv
      rw [gradient, gradient, hfd, map_smul]
  have hpt_id (x : E d) :
      u x ^ (1 / 2 : ℝ) • gradient (fun y ↦ u y ^ (p / 2)) x =
        (p / (p + 1)) • gradient h x := by
    rw [hg_piecewise x, hh_grad x]
    rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
    · simp [← h0, Real.zero_rpow hpm1.ne']
    · simp only [hpos, ↓reduceIte, smul_smul]; congr 1
      have hexp : u x ^ (1 / 2 : ℝ) * u x ^ (p / 2 - 1) = u x ^ ((p - 1) / 2) := by
        rw [← Real.rpow_add hpos]; congr 1; ring
      calc u x ^ (1 / 2 : ℝ) * (p / 2 * u x ^ (p / 2 - 1))
          = p / 2 * (u x ^ (1 / 2 : ℝ) * u x ^ (p / 2 - 1)) := by ring
        _ = p / 2 * u x ^ ((p - 1) / 2) := by rw [hexp]
        _ = p / (p + 1) * ((p + 1) / 2 * u x ^ ((p - 1) / 2)) := by
            field_simp [show p + 1 ≠ 0 by linarith]
  have hg_meas : Measurable (gradient (fun y ↦ u y ^ (p / 2))) :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous.measurable.comp
      (measurable_fderiv ℝ (fun y ↦ u y ^ (p / 2)))
  have hup1_int : Integrable (fun x ↦ u x ^ (p + 1)) volume := by
    refine (hu_int.norm.const_mul (B ^ p)).mono'
      (hu.continuous.rpow_const fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (hu_nn x) _), Real.norm_of_nonneg (hu_nn x)]
    rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
    · simp [← h0, Real.zero_rpow (by positivity : p + 1 ≠ 0)]
    · rw [Real.rpow_add_one hpos.ne']
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hu_nn x) (hBu x).1 (by positivity))
        (hu_nn x)
  have hh_sq (x : E d) : h x ^ 2 = u x ^ (p + 1) := by
    dsimp only [h]; rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn x)]; congr 1; ring
  exact ⟨hh_cd, hh_grad, hh_int, hgh_int, ⟨B_h, hBh0, hBh⟩, hpt_id, hg_meas, hup1_int, hh_sq⟩

private lemma measurable_inner_toEuclideanLin {d : ℕ} {α : Type*} [MeasurableSpace α]
    {f g : α → E d} (hf : Measurable f) (hg : Measurable g)
    {M : α → Matrix (Fin d) (Fin d) ℝ} (hM : ∀ i j, Measurable fun a ↦ M a i j) :
    Measurable (fun a ↦ inner ℝ (f a) ((M a).toEuclideanLin (g a))) := by
  have heq : (fun a ↦ inner ℝ (f a) ((M a).toEuclideanLin (g a))) =
      fun a ↦ ∑ i : Fin d, ∑ j : Fin d, M a i j * (g a j * f a i) := by
    ext a
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun i _ ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    (hM i j).mul (((EuclideanSpace.proj j).continuous.measurable.comp hg).mul
      ((EuclideanSpace.proj i).continuous.measurable.comp hf))

private lemma integrable_prod_inner_landauKernel_of_bounded {d : ℕ} (hd : 3 ≤ d)
    {V : E d → E d} (hV_meas : Measurable V) (hV_int : Integrable V volume)
    {B : ℝ} (hVB : ∀ x, ‖V x‖ ≤ B) :
    Integrable (fun z : E d × E d ↦
      inner ℝ (V z.1) ((landauKernel d (z.1 - z.2)).toEuclideanLin (V z.2))) volume := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hB0 : 0 ≤ B := (norm_nonneg (V 0)).trans (hVB 0)
  let Ψ : E d × E d → ℝ := fun z ↦
    inner ℝ (V z.1) ((landauKernel d (z.1 - z.2)).toEuclideanLin (V z.2))
  have hΨ_meas : Measurable Ψ :=
    measurable_inner_toEuclideanLin (hV_meas.comp measurable_fst) (hV_meas.comp measurable_snd)
      fun i j ↦ ((measurable_landauKernel d).comp (measurable_fst.sub measurable_snd)).eval_matrix
  have hw_memLp : MemLp (fun y ↦ ‖V y‖) (ENNReal.ofReal (d : ℝ)) volume := by
    have hp0 : ENNReal.ofReal (d : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    rw [← integrable_norm_rpow_iff hV_int.norm.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Nat.cast_nonneg _)]
    refine (hV_int.norm.const_mul (B ^ (d - 1))).mono'
      (hV_meas.norm.norm.pow_const (d : ℝ)).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    set a : ℝ := ‖V y‖
    have hpow : a ^ d = a ^ (d - 1) * a := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ]
    rw [Real.norm_of_nonneg (norm_nonneg _), Real.rpow_natCast,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), hpow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hVB y) _) (norm_nonneg _)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := abs_landauMatrix_apply_le hd (p := (d : ℝ)) (by linarith)
  let M_w : ℝ := C₀ *
    (eLpNorm (fun y ↦ ‖V y‖) (ENNReal.ofReal (d : ℝ)) volume).toReal ^
      ((d : ℝ) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1))) *
    (∫ y, |‖V y‖|) ^ ((2 * (d : ℝ) - (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1)))
  have htr_le (z : E d) :
      landauConst d * ‖z‖ ^ (2 - (d : ℝ)) ≤ ∑ i : Fin d, landauKernel d z i i := by
    rcases eq_or_ne z 0 with rfl | hz
    · simp [Real.zero_rpow (by linarith : 2 - (d : ℝ) ≠ 0)]
    · change _ ≤ (landauKernel d z).trace
      rw [trace_landauKernel_eq hd hz, landauConst_def]
      have hω := TauCeti.volume_real_unitBall_pos d
      have hd1 : (0 : ℝ) < (d : ℝ) - 1 := by linarith
      have hd0 : (0 : ℝ) < d := by linarith
      have h1 : (((d : ℝ) - 1) * d * volume.real (ball (0 : E d) 1))⁻¹ ≤
          ((d : ℝ) * volume.real (ball (0 : E d) 1))⁻¹ := by
        rw [inv_le_inv₀ (mul_pos (mul_pos hd1 hd0) hω) (mul_pos hd0 hω)]
        nlinarith [mul_pos hd0 hω]
      exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (norm_nonneg z) _)
  rw [Measure.volume_eq_prod, integrable_prod_iff hΨ_meas.aestronglyMeasurable]
  have hslice (x : E d) :
      Integrable (fun y ↦ Ψ (x, y)) volume ∧ (∫ y, ‖Ψ (x, y)‖) ≤ ((d : ℝ) * M_w) * ‖V x‖ := by
    have hdiag_int (i : Fin d) :
        Integrable (fun y ↦ ‖V y‖ * landauKernel d (x - y) i i) volume :=
      integrable_mul_landauKernel_of_bounded (by omega) hV_int.norm
        (fun y ↦ by rw [abs_of_nonneg (norm_nonneg _)]; exact hVB y) x i i
    have hpt (y : E d) :
        ‖Ψ (x, y)‖ ≤ ‖V x‖ * ∑ i : Fin d, ‖V y‖ * landauKernel d (x - y) i i := by
      dsimp only [Ψ]; rw [Real.norm_eq_abs, ← Finset.mul_sum]
      calc |inner ℝ (V x) ((landauKernel d (x - y)).toEuclideanLin (V y))|
          ≤ ‖V x‖ * ‖(landauKernel d (x - y)).toEuclideanLin (V y)‖ := abs_real_inner_le_norm _ _
        _ ≤ ‖V x‖ * (landauConst d * ‖x - y‖ ^ (2 - (d : ℝ)) * ‖V y‖) :=
            mul_le_mul_of_nonneg_left (norm_landauKernel_toEuclideanLin_le (by omega) _ _)
              (norm_nonneg _)
        _ = ‖V x‖ * (‖V y‖ * (landauConst d * ‖x - y‖ ^ (2 - (d : ℝ)))) := by ring
        _ ≤ ‖V x‖ * (‖V y‖ * ∑ i : Fin d, landauKernel d (x - y) i i) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (htr_le _) (norm_nonneg _))
              (norm_nonneg _)
    have hdom_int : Integrable
        (fun y ↦ ‖V x‖ * ∑ i : Fin d, ‖V y‖ * landauKernel d (x - y) i i) volume :=
      (integrable_finsetSum Finset.univ fun i _ ↦ hdiag_int i).const_mul _
    have hΨx_int : Integrable (fun y ↦ Ψ (x, y)) volume :=
      hdom_int.mono' (hΨ_meas.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        (ae_of_all _ hpt)
    refine ⟨hΨx_int, ?_⟩
    calc ∫ y, ‖Ψ (x, y)‖
        ≤ ∫ y, ‖V x‖ * ∑ i : Fin d, ‖V y‖ * landauKernel d (x - y) i i :=
          integral_mono hΨx_int.norm hdom_int hpt
      _ = ‖V x‖ * ∑ i : Fin d, landauMatrix d (fun y ↦ ‖V y‖) x i i := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun i _ ↦ hdiag_int i]
          rfl
      _ ≤ ‖V x‖ * ∑ _i : Fin d, M_w :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
            (le_abs_self _).trans (hC₀ _ hV_int.norm hw_memLp x i i)) (norm_nonneg _)
      _ = ((d : ℝ) * M_w) * ‖V x‖ := by simp [mul_comm]
  refine ⟨ae_of_all _ fun x ↦ (hslice x).1, ?_⟩
  refine (hV_int.norm.const_mul ((d : ℝ) * M_w)).mono'
    hΨ_meas.aestronglyMeasurable.norm.integral_prod_right' (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_of_nonneg (integral_nonneg fun y ↦ norm_nonneg _)]
  exact (hslice x).2

/-- **Gressman–Krieger–Strain exact symmetric difference identity**
(`\label{thm:ld-wp-poincare}`(b), identity): for `d ≥ 3`, `p > 1`, and nonnegative
`u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` with `gradient u ∈ L^1(ℝ^d)`, bounded `u, gradient u`, and integrable
dissipation `x ↦ ⟪∇(u^{p/2})(x), A[u](x) ∇(u^{p/2})(x)⟫`, the double-difference form
`Δ(x, y) = u(y)^{1/2} ∇(u^{p/2})(x) - u(x)^{1/2} ∇(u^{p/2})(y)` has integrable kernel quadratic
form on `ℝ^d × ℝ^d` and satisfies
`∫ ⟪∇(u^{p/2}), A[u] ∇(u^{p/2})⟫ - (p / (p + 1))^2 ∫ u^{p+1} = (1 / 2) ∬ ⟪Δ, K_d Δ⟫ ≥ 0`. -/
theorem gressman_krieger_strain_identity {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_int : Integrable u volume) (hgrad_int : Integrable (gradient u) volume)
    {B : ℝ} (hBu : ∀ x, u x ≤ B ∧ ‖gradient u x‖ ≤ B)
    (hD_int : Integrable (fun x ↦
      inner ℝ (gradient (fun y ↦ u y ^ (p / 2)) x)
        ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ (p / 2)) x))) volume) :
    let Δ : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
      fun z ↦ u z.2 ^ (1 / 2 : ℝ) • gradient (fun w ↦ u w ^ (p / 2)) z.1 -
        u z.1 ^ (1 / 2 : ℝ) • gradient (fun w ↦ u w ^ (p / 2)) z.2
    Integrable (fun z ↦ inner ℝ (Δ z) ((landauKernel d (z.1 - z.2)).toEuclideanLin (Δ z)))
        volume ∧
      (∫ x, inner ℝ (gradient (fun y ↦ u y ^ (p / 2)) x)
          ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ (p / 2)) x))) -
        (p / (p + 1)) ^ 2 * ∫ x, u x ^ (p + 1) =
        (1 / 2 : ℝ) * ∫ z, inner ℝ (Δ z) ((landauKernel d (z.1 - z.2)).toEuclideanLin (Δ z)) ∧
      0 ≤ (1 / 2 : ℝ) *
        ∫ z, inner ℝ (Δ z) ((landauKernel d (z.1 - z.2)).toEuclideanLin (Δ z)) := by
  intro Δ
  obtain ⟨hh_cd, _, hh_int, hgh_int, ⟨B_h, _, hBh⟩, hpt_id, hg_meas, _, hh_sq⟩ :=
    rpow_half_add_one_properties hp hu hu_nn hu_int hgrad_int hBu
  let h : E d → ℝ := fun x ↦ u x ^ ((p + 1) / 2)
  let g : E d → E d := gradient (fun y ↦ u y ^ (p / 2))
  let D : E d → ℝ := fun x ↦ inner ℝ (g x) ((landauMatrix d u x).toEuclideanLin (g x))
  let T₁ : E d × E d → ℝ := fun z ↦
    u z.2 * inner ℝ (g z.1) ((landauKernel d (z.1 - z.2)).toEuclideanLin (g z.1))
  let T₂ : E d × E d → ℝ := fun z ↦
    u z.1 * inner ℝ (g z.2) ((landauKernel d (z.1 - z.2)).toEuclideanLin (g z.2))
  let Ψ : E d × E d → ℝ := fun z ↦
    inner ℝ (gradient h z.1) ((landauKernel d (z.1 - z.2)).toEuclideanLin (gradient h z.2))
  have hint_u (x : E d) (i j : Fin d) :
      Integrable (fun y ↦ u y * landauKernel d (x - y) i j) volume :=
    integrable_mul_landauKernel_of_continuous hd hu.continuous hu_int x i j
  have hT₁_nn (z : E d × E d) : 0 ≤ T₁ z :=
    mul_nonneg (hu_nn z.2) (inner_landauKernel_nonneg (by omega) _ _)
  have hT₁_meas : Measurable T₁ :=
    (hu.continuous.measurable.comp measurable_snd).mul
      (measurable_inner_toEuclideanLin (hg_meas.comp measurable_fst)
        (hg_meas.comp measurable_fst) fun i j ↦
          ((measurable_landauKernel d).comp (measurable_fst.sub measurable_snd)).eval_matrix)
  have hT₁_slice (x : E d) :
      Integrable (fun y ↦ T₁ (x, y)) volume ∧ (∫ y, T₁ (x, y)) = D x := by
    have hexp (y : E d) :
        T₁ (x, y) = ∑ i : Fin d, ∑ j : Fin d,
          (u y * landauKernel d (x - y) i j) * (g x j * g x i) := by
      dsimp only [T₁]
      simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hint_slice : Integrable (fun y ↦ T₁ (x, y)) volume := by
      simp_rw [hexp]
      exact integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦ (hint_u x i j).mul_const _
    exact ⟨hint_slice, (inner_landauMatrix_toEuclideanLin (hint_u x) (g x)).symm⟩
  have hT₁_int : Integrable T₁ volume := by
    rw [Measure.volume_eq_prod, integrable_prod_iff hT₁_meas.aestronglyMeasurable]
    refine ⟨ae_of_all _ fun x ↦ (hT₁_slice x).1, hD_int.congr (ae_of_all _ fun x ↦ ?_)⟩
    change D x = ∫ y, ‖T₁ (x, y)‖
    rw [← (hT₁_slice x).2]
    exact integral_congr_ae (ae_of_all _ fun y ↦ (Real.norm_of_nonneg (hT₁_nn (x, y))).symm)
  have hT₁_val : ∫ z, T₁ z = ∫ x, D x := by
    rw [Measure.volume_eq_prod, integral_prod T₁ (by rwa [← Measure.volume_eq_prod])]
    exact integral_congr_ae (ae_of_all _ fun x ↦ (hT₁_slice x).2)
  have hT₂_swap : T₂ = T₁ ∘ Prod.swap := by
    ext ⟨x, y⟩; dsimp only [T₂, T₁, Function.comp_apply, Prod.swap_prod_mk]
    rw [← neg_sub y x, landauKernel_neg]
  have hmp_swap : MeasurePreserving (Prod.swap : E d × E d → E d × E d) volume volume := by
    rw [Measure.volume_eq_prod]; exact Measure.measurePreserving_swap
  have hT₂_int : Integrable T₂ volume := by
    rw [hT₂_swap]
    exact (hmp_swap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hT₁_int
  have hT₂_val : ∫ z, T₂ z = ∫ x, D x := by
    rw [hT₂_swap]
    exact (hmp_swap.integral_comp MeasurableEquiv.prodComm.measurableEmbedding T₁).trans hT₁_val
  have hΨ_int : Integrable Ψ volume :=
    integrable_prod_inner_landauKernel_of_bounded hd
      (hh_cd.continuous_gradient one_ne_zero).measurable hgh_int fun x ↦ (hBh x).2
  have hΨ_val : ∫ z, Ψ z = ∫ x, u x ^ (p + 1) := by
    rw [Measure.volume_eq_prod, integral_prod Ψ (by rwa [← Measure.volume_eq_prod])]
    have hinner_pull (x : E d) :
        (∫ y, Ψ (x, y)) =
          inner ℝ (gradient h x)
            (∫ y, (landauKernel d (x - y)).toEuclideanLin (gradient h y)) :=
      (innerSL ℝ (gradient h x)).integral_comp_comm
        (integrable_landauKernel_toEuclideanLin_of_bounded (by omega) hgh_int
          (fun y ↦ (hBh y).2) x)
    simp_rw [hinner_pull]
    rw [integral_gradient_landauKernel_gradient_eq_sq hd hh_cd hh_int hgh_int hBh]
    exact integral_congr_ae (ae_of_all _ hh_sq)
  have hsymm_lin {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsSymm) (a b : E d) :
      inner ℝ a (M.toEuclideanLin b) = inner ℝ b (M.toEuclideanLin a) := by
    simp only [PiLp.inner_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [hM.apply i j]; ring
  have hΔ_exp (z : E d × E d) :
      inner ℝ (Δ z) ((landauKernel d (z.1 - z.2)).toEuclideanLin (Δ z)) =
        (T₁ z + T₂ z) - (2 * (p / (p + 1)) ^ 2) * Ψ z := by
    rcases z with ⟨x, y⟩
    let K := landauKernel d (x - y)
    let a : E d := u y ^ (1 / 2 : ℝ) • g x
    let b : E d := u x ^ (1 / 2 : ℝ) • g y
    have hquad : inner ℝ (a - b) (K.toEuclideanLin (a - b)) =
        (inner ℝ a (K.toEuclideanLin a) + inner ℝ b (K.toEuclideanLin b)) -
          2 * inner ℝ a (K.toEuclideanLin b) := by
      rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right,
        hsymm_lin (landauKernel_isSymm d (x - y)) b a]; ring
    have haa : inner ℝ a (K.toEuclideanLin a) = T₁ (x, y) := by
      dsimp only [a, T₁, K]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn y)]; norm_num
    have hbb : inner ℝ b (K.toEuclideanLin b) = T₂ (x, y) := by
      dsimp only [b, T₂, K]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right, ← mul_assoc, ← sq,
        ← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn x)]; norm_num
    have hab : inner ℝ a (K.toEuclideanLin b) = (p / (p + 1)) ^ 2 * Ψ (x, y) := by
      have hswap : inner ℝ a (K.toEuclideanLin b) =
          inner ℝ (u x ^ (1 / 2 : ℝ) • g x) (K.toEuclideanLin (u y ^ (1 / 2 : ℝ) • g y)) := by
        dsimp only [a, b]
        rw [map_smul, real_inner_smul_left, real_inner_smul_right, map_smul,
          real_inner_smul_left, real_inner_smul_right]; ring
      rw [hswap, hpt_id x, hpt_id y, map_smul, real_inner_smul_left, real_inner_smul_right]
      dsimp only [Ψ, K]; ring
    change inner ℝ (a - b) (K.toEuclideanLin (a - b)) = _
    rw [hquad, haa, hbb, hab]; ring
  have hΔ_int :
      Integrable (fun z ↦ inner ℝ (Δ z) ((landauKernel d (z.1 - z.2)).toEuclideanLin (Δ z)))
        volume := by
    simp_rw [hΔ_exp]; exact (hT₁_int.add hT₂_int).sub (hΨ_int.const_mul _)
  have hΔ_val :
      (∫ z, inner ℝ (Δ z) ((landauKernel d (z.1 - z.2)).toEuclideanLin (Δ z))) =
        2 * ((∫ x, D x) - (p / (p + 1)) ^ 2 * ∫ x, u x ^ (p + 1)) := by
    simp_rw [hΔ_exp]
    rw [integral_sub (f := fun z ↦ T₁ z + T₂ z) (g := fun z ↦ 2 * (p / (p + 1)) ^ 2 * Ψ z)
        (hT₁_int.add hT₂_int) (hΨ_int.const_mul _),
      integral_add hT₁_int hT₂_int, integral_const_mul, hT₁_val, hT₂_val, hΨ_val]
    ring
  refine ⟨hΔ_int, by rw [hΔ_val]; ring,
    mul_nonneg (by positivity) (integral_nonneg fun z ↦ inner_landauKernel_nonneg (by omega) _ _)⟩

/-- **Gressman–Krieger–Strain weighted Poincaré inequality (Bochner form)**
(`\label{thm:ld-wp-poincare}`(b), inequality): for `d ≥ 3`, `p > 1`, and nonnegative
`u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` with `gradient u ∈ L^1(ℝ^d)`, bounded `u, gradient u`, and integrable
dissipation `x ↦ ⟪∇(u^{p/2})(x), A[u](x) ∇(u^{p/2})(x)⟫`,
`∫ x, u x ^ (p + 1) ≤ ((p + 1) / p) ^ 2 * ∫ x, ⟪∇(u^{p/2})(x), A[u](x) ∇(u^{p/2})(x)⟫`. -/
theorem gressman_krieger_strain_poincare {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_int : Integrable u volume) (hgrad_int : Integrable (gradient u) volume)
    {B : ℝ} (hBu : ∀ x, u x ≤ B ∧ ‖gradient u x‖ ≤ B)
    (hD_int : Integrable (fun x ↦
      inner ℝ (gradient (fun y ↦ u y ^ (p / 2)) x)
        ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ (p / 2)) x))) volume) :
    ∫ x, u x ^ (p + 1) ≤
      ((p + 1) / p) ^ 2 *
        ∫ x, inner ℝ (gradient (fun y ↦ u y ^ (p / 2)) x)
          ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ (p / 2)) x)) := by
  obtain ⟨_, hid, hnn⟩ :=
    gressman_krieger_strain_identity hd hp hu hu_nn hu_int hgrad_int hBu hD_int
  have hle : (p / (p + 1)) ^ 2 * ∫ x, u x ^ (p + 1) ≤
      ∫ x, inner ℝ (gradient (fun y ↦ u y ^ (p / 2)) x)
        ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ (p / 2)) x)) := by
    linarith [hid, hnn]
  have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg ((p + 1) / p))
  have hinv : ((p + 1) / p) ^ 2 * (p / (p + 1)) ^ 2 = 1 := by
    field_simp [show p ≠ 0 by linarith, show p + 1 ≠ 0 by linarith]
  calc ∫ x, u x ^ (p + 1)
      = (((p + 1) / p) ^ 2 * (p / (p + 1)) ^ 2) * ∫ x, u x ^ (p + 1) := by rw [hinv, one_mul]
    _ = ((p + 1) / p) ^ 2 * ((p / (p + 1)) ^ 2 * ∫ x, u x ^ (p + 1)) := by ring
    _ ≤ ((p + 1) / p) ^ 2 *
          ∫ x, inner ℝ (gradient (fun y ↦ u y ^ (p / 2)) x)
            ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ (p / 2)) x)) := hmul

/-- **Gressman–Krieger–Strain weighted Poincaré inequality (`lintegral` form)**
(`\label{thm:ld-wp-poincare}`(a)): for `d ≥ 3`, `p > 1`, and nonnegative
`u ∈ C^1(ℝ^d) ∩ L^1(ℝ^d)` with `gradient u ∈ L^1(ℝ^d)` and bounded `u, gradient u`, one has
unconditionally in `ℝ≥0∞` (without assuming integrability of the dissipation):
`∫⁻ x, ENNReal.ofReal (u x ^ (p + 1)) ≤ ENNReal.ofReal (((p + 1) / p) ^ 2) *
  ∫⁻ x, ENNReal.ofReal ⟪∇(u^{p/2})(x), A[u](x) ∇(u^{p/2})(x)⟫`. -/
theorem lintegral_gressman_krieger_strain_poincare {d : ℕ} (hd : 3 ≤ d) {p : ℝ} (hp : 1 < p)
    {u : EuclideanSpace ℝ (Fin d) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hu_int : Integrable u volume) (hgrad_int : Integrable (gradient u) volume)
    {B : ℝ} (hBu : ∀ x, u x ≤ B ∧ ‖gradient u x‖ ≤ B) :
    ∫⁻ x, ENNReal.ofReal (u x ^ (p + 1)) ≤
      ENNReal.ofReal (((p + 1) / p) ^ 2) *
        ∫⁻ x, ENNReal.ofReal
          (inner ℝ (gradient (fun y ↦ u y ^ (p / 2)) x)
            ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ (p / 2)) x))) := by
  obtain ⟨_, _, _, _, _, _, hg_meas, hup1_int, _⟩ :=
    rpow_half_add_one_properties hp hu hu_nn hu_int hgrad_int hBu
  let g : E d → E d := gradient (fun y ↦ u y ^ (p / 2))
  let D : E d → ℝ := fun x ↦ inner ℝ (g x) ((landauMatrix d u x).toEuclideanLin (g x))
  have hD_nn (x : E d) : 0 ≤ D x :=
    inner_landauMatrix_toEuclideanLin_nonneg (by omega) hu_nn
      (fun i j ↦ integrable_mul_landauKernel_of_continuous hd hu.continuous hu_int x i j) (g x)
  have hD_meas : Measurable D :=
    measurable_inner_toEuclideanLin hg_meas hg_meas fun i j ↦
      (contDiff_one_landauMatrix_apply hd hu hu_int i j).continuous.measurable
  rcases eq_top_or_lt_top (∫⁻ x, ENNReal.ofReal (D x)) with htop | hlt
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (by positivity))).ne']
    exact le_top
  · have hD_int : Integrable D volume := ⟨hD_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_eNorm, show (fun x ↦ ‖D x‖ₑ) = fun x ↦ ENNReal.ofReal (D x) from
        funext fun x ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hD_nn x)]]
      exact hlt⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hup1_int
        (ae_of_all _ fun x ↦ Real.rpow_nonneg (hu_nn x) _),
      ← ofReal_integral_eq_lintegral_ofReal hD_int (ae_of_all _ hD_nn),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (gressman_krieger_strain_poincare hd hp hu hu_nn hu_int hgrad_int hBu hD_int)

end WeightedPoincare

/-! ### 4. Gaussian Witness and Nonnegativity Sharpness -/

section Witnesses

private lemma gaussian_weighted_poincare_data {d : ℕ} (hd : 3 ≤ d) :
    let u : E d → ℝ := wholeSpaceGaussian 1 1
    ContDiff ℝ 1 u ∧ (∀ x, 0 ≤ u x) ∧ Integrable u volume ∧ Integrable (gradient u) volume ∧
      (∀ x, u x ≤ 1 ∧ ‖gradient u x‖ ≤ 1) ∧
      Integrable (fun x ↦ inner ℝ (gradient u x) ((landauMatrix d u x).toEuclideanLin
        (gradient u x))) volume ∧
      0 < ∫ x, u x ^ 3 := by
  intro u
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hu_cd : ContDiff ℝ 1 u := (contDiff_wholeSpaceGaussian 1 1).of_le (by simp)
  have hu_nn (x : E d) : 0 ≤ u x := wholeSpaceGaussian_nonneg zero_le_one 1 x
  have hu_int : Integrable u volume :=
    (memWeightedL1_wholeSpaceGaussian 0 1 zero_lt_one).integrable le_rfl
  have h2abs : |(-2 : ℝ) * 1| = 2 := by norm_num
  have hgrad_norm (x : E d) : ‖gradient u x‖ = 2 * u x * ‖x‖ := by
    rw [gradient_wholeSpaceGaussian 1 1 x, norm_smul, Real.norm_eq_abs, abs_mul, h2abs,
      abs_of_nonneg (hu_nn x)]
  have hgrad_int : Integrable (gradient u) volume := by
    refine ((memWeightedL1_wholeSpaceGaussian 1 1 zero_lt_one).const_mul 2).mono'
      (hu_cd.continuous_gradient one_ne_zero).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [hgrad_norm x, Real.rpow_one]
    nlinarith [norm_le_japaneseBracket x, hu_nn x]
  have hBu (x : E d) : u x ≤ 1 ∧ ‖gradient u x‖ ≤ 1 := by
    have hu_le : u x ≤ 1 := by
      simp only [u, wholeSpaceGaussian_apply, one_mul, neg_mul, Real.exp_le_one_iff]
      linarith [sq_nonneg ‖x‖]
    refine ⟨hu_le, ?_⟩
    rw [hgrad_norm x]
    have h2x : 2 * ‖x‖ ≤ Real.exp (‖x‖ ^ 2) :=
      (by nlinarith [sq_nonneg (‖x‖ - 1)] : 2 * ‖x‖ ≤ ‖x‖ ^ 2 + 1).trans
        (Real.add_one_le_exp (‖x‖ ^ 2))
    calc 2 * u x * ‖x‖
        = Real.exp (-‖x‖ ^ 2) * (2 * ‖x‖) := by simp only [u, wholeSpaceGaussian_apply]; ring_nf
      _ ≤ Real.exp (-‖x‖ ^ 2) * Real.exp (‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2x (Real.exp_nonneg _)
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hup : MemLp u (ENNReal.ofReal (d : ℝ)) volume := by
    have hp0 : ENNReal.ofReal (d : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr hd_pos).ne'
    rw [← integrable_norm_rpow_iff hu_cd.continuous.aestronglyMeasurable hp0 ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hd_pos.le]
    have heq : (fun x : E d ↦ ‖u x‖ ^ (d : ℝ)) = wholeSpaceGaussian 1 (d : ℝ) := by
      ext x
      simp only [u, wholeSpaceGaussian_apply, one_mul, neg_mul,
        Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_mul]; congr 1; ring
    rw [heq]
    exact (memWeightedL1_wholeSpaceGaussian 0 1 hd_pos).integrable le_rfl
  obtain ⟨C₀, _, hC₀⟩ := norm_toEuclideanLin_landauMatrix_le hd (p := (d : ℝ)) (by linarith)
  let M_A : ℝ := C₀ *
    (eLpNorm u (ENNReal.ofReal (d : ℝ)) volume).toReal ^
      ((d : ℝ) * ((d : ℝ) - 2) / ((d : ℝ) * ((d : ℝ) - 1))) *
    (∫ y, |u y|) ^ ((2 * (d : ℝ) - (d : ℝ)) / ((d : ℝ) * ((d : ℝ) - 1)))
  have hD_int :
      Integrable (fun x ↦ inner ℝ (gradient u x)
        ((landauMatrix d u x).toEuclideanLin (gradient u x))) volume := by
    have hgu_meas := (hu_cd.continuous_gradient one_ne_zero).measurable
    have hm := measurable_inner_toEuclideanLin hgu_meas hgu_meas fun i j ↦
      (contDiff_one_landauMatrix_apply hd hu_cd hu_int i j).continuous.measurable
    refine (hgrad_int.norm.const_mul M_A).mono' hm.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    have hM0 : 0 ≤ M_A := by
      have h0 := hC₀ u hu_int hup 0 (EuclideanSpace.single ⟨0, by omega⟩ 1)
      rw [show ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ) : E d)‖ = 1 by simp, mul_one] at h0
      exact (norm_nonneg _).trans h0
    calc |inner ℝ (gradient u x) ((landauMatrix d u x).toEuclideanLin (gradient u x))|
        ≤ ‖gradient u x‖ * (M_A * ‖gradient u x‖) :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left (hC₀ u hu_int hup x _) (norm_nonneg _))
      _ ≤ 1 * (M_A * ‖gradient u x‖) :=
          mul_le_mul_of_nonneg_right (hBu x).2 (mul_nonneg hM0 (norm_nonneg _))
      _ = M_A * ‖gradient u x‖ := one_mul _
  have hu3_pos : 0 < ∫ x, u x ^ 3 := by
    have heq : (fun x : E d ↦ u x ^ 3) = wholeSpaceGaussian 1 3 := by
      ext x; simp only [u, wholeSpaceGaussian_apply, one_mul, neg_mul, ← Real.exp_nat_mul]
      congr 1; ring
    rw [heq, integral_wholeSpaceGaussian 1 (by norm_num : (0 : ℝ) < 3), one_mul]
    exact Real.rpow_pos_of_pos (div_pos Real.pi_pos (by norm_num)) _
  exact ⟨hu_cd, hu_nn, hu_int, hgrad_int, hBu, hD_int, hu3_pos⟩

/-- **Gaussian non-vacuity witness** (`\label{prop:ld-wp-witness-sharpness}`(a)): for `d ≥ 3`,
the unit Gaussian `u = wholeSpaceGaussian 1 1` satisfies all hypotheses of
`gressman_krieger_strain_poincare` at `p = 2` (where `u^{p/2} = u`), with strictly positive cubic
mass `0 < ∫ u^3`, strictly positive Landau dissipation `0 < ∫ ⟪∇u, A[u] ∇u⟫`, and the Poincaré
bound `∫ u^3 ≤ (9 / 4) ∫ ⟪∇u, A[u] ∇u⟫`. -/
theorem gressman_krieger_strain_gaussian_witness {d : ℕ} (hd : 3 ≤ d) :
    let u : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
    ContDiff ℝ 1 u ∧ (∀ x, 0 ≤ u x) ∧ Integrable u volume ∧ Integrable (gradient u) volume ∧
      (∀ x, u x ≤ 1 ∧ ‖gradient u x‖ ≤ 1) ∧
      Integrable (fun x ↦ inner ℝ (gradient u x)
        ((landauMatrix d u x).toEuclideanLin (gradient u x))) volume ∧
      0 < ∫ x, u x ^ 3 ∧
      0 < ∫ x, inner ℝ (gradient u x) ((landauMatrix d u x).toEuclideanLin (gradient u x)) ∧
      (∫ x, u x ^ 3) ≤
        (9 / 4 : ℝ) *
          ∫ x, inner ℝ (gradient u x) ((landauMatrix d u x).toEuclideanLin (gradient u x)) := by
  intro u
  obtain ⟨hu_cd, hu_nn, hu_int, hgrad_int, hBu, hD_int, hu3_pos⟩ :=
    gaussian_weighted_poincare_data hd
  have hu_pow1 : (fun y : E d ↦ u y ^ ((2 : ℝ) / 2)) = u := by
    ext y; rw [div_self two_ne_zero, Real.rpow_one]
  have hu_pow3 : (fun x : E d ↦ u x ^ ((2 : ℝ) + 1)) = fun x ↦ u x ^ 3 := by
    ext x; rw [show (2 : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hD_int' : Integrable (fun x ↦ inner ℝ (gradient (fun y ↦ u y ^ ((2 : ℝ) / 2)) x)
      ((landauMatrix d u x).toEuclideanLin (gradient (fun y ↦ u y ^ ((2 : ℝ) / 2)) x)))
      volume := by rwa [hu_pow1]
  have hpoinc := gressman_krieger_strain_poincare hd (p := 2) one_lt_two hu_cd hu_nn hu_int
    hgrad_int hBu hD_int'
  rw [hu_pow1, hu_pow3, show ((2 + 1) / (2 : ℝ)) ^ 2 = (9 / 4 : ℝ) by norm_num] at hpoinc
  exact ⟨hu_cd, hu_nn, hu_int, hgrad_int, hBu, hD_int, hu3_pos, by linarith, hpoinc⟩

/-- **Sharpness of nonnegativity `0 ≤ u`** (`\label{prop:ld-wp-witness-sharpness}`(b)): for
`d ≥ 3`, the negated unit Gaussian `u = -wholeSpaceGaussian 1 1` belongs to `C^1(ℝ^d) ∩ L^1(ℝ^d)`
with `gradient u ∈ L^1(ℝ^d)` and bounded `|u|, ‖gradient u‖`, satisfies
`landauMatrix d u x = -landauMatrix d (wholeSpaceGaussian 1 1) x` and nonpositive quadratic form
`⟪ξ, A[u](x) ξ⟫ ≤ 0`, and has `0 < ∫ |u|^3` while `∫ ⟪∇u, A[u] ∇u⟫ < 0`, violating
`∫ |u|^3 ≤ (9 / 4) ∫ ⟪∇u, A[u] ∇u⟫`. -/
theorem gressman_krieger_strain_sign_sharpness {d : ℕ} (hd : 3 ≤ d) :
    let u₀ : EuclideanSpace ℝ (Fin d) → ℝ := wholeSpaceGaussian 1 1
    let u : EuclideanSpace ℝ (Fin d) → ℝ := fun x ↦ -u₀ x
    ContDiff ℝ 1 u ∧ Integrable u volume ∧ Integrable (gradient u) volume ∧
      (∀ x, |u x| ≤ 1 ∧ ‖gradient u x‖ ≤ 1) ∧
      (∀ x, landauMatrix d u x = -landauMatrix d u₀ x) ∧
      (∀ x ξ, inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) ≤ 0) ∧
      0 < ∫ x, |u x| ^ 3 ∧
      (∫ x, inner ℝ (gradient u x) ((landauMatrix d u x).toEuclideanLin (gradient u x))) < 0 ∧
      ¬((∫ x, |u x| ^ 3) ≤
        (9 / 4 : ℝ) *
          ∫ x, inner ℝ (gradient u x)
            ((landauMatrix d u x).toEuclideanLin (gradient u x))) := by
  intro u₀ u
  obtain ⟨hu₀_cd, hu₀_nn, hu₀_int, hgrad₀_int, hBu₀, _, hu₀3_pos, hD₀_pos, _⟩ :=
    gressman_krieger_strain_gaussian_witness hd
  have hgrad_neg (x : E d) : gradient u x = -gradient u₀ x := by
    have hfd : fderiv ℝ u x = -fderiv ℝ u₀ x := fderiv_neg
    simp [gradient, hfd]
  have hmat_neg (x : E d) : landauMatrix d u x = -landauMatrix d u₀ x := by
    rw [show u = fun y ↦ (-1 : ℝ) * u₀ y from funext fun y ↦ by simp [u],
      landauMatrix_const_mul, neg_one_smul]
  have hquad_nonpos (x ξ : E d) : inner ℝ ξ ((landauMatrix d u x).toEuclideanLin ξ) ≤ 0 := by
    rw [hmat_neg x, map_neg (Matrix.toEuclideanLin), LinearMap.neg_apply, inner_neg_right,
      neg_nonpos]
    exact inner_landauMatrix_toEuclideanLin_nonneg (by omega) hu₀_nn
      (fun i j ↦ integrable_mul_landauKernel_of_continuous hd hu₀_cd.continuous hu₀_int x i j) ξ
  have habs3 : (∫ x, |u x| ^ 3) = ∫ x, u₀ x ^ 3 :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only [u]; rw [abs_neg, abs_of_nonneg (hu₀_nn x)])
  have hD_neg :
      (∫ x, inner ℝ (gradient u x) ((landauMatrix d u x).toEuclideanLin (gradient u x))) =
        -∫ x, inner ℝ (gradient u₀ x) ((landauMatrix d u₀ x).toEuclideanLin (gradient u₀ x)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [hgrad_neg x, hmat_neg x, map_neg (Matrix.toEuclideanLin), LinearMap.neg_apply,
      map_neg, neg_neg, inner_neg_left]
  refine ⟨hu₀_cd.neg, hu₀_int.neg,
    (hgrad₀_int.neg).congr (ae_of_all _ fun x ↦ (hgrad_neg x).symm),
    fun x ↦ ⟨by dsimp only [u]; rw [abs_neg, abs_of_nonneg (hu₀_nn x)]; exact (hBu₀ x).1,
      by rw [hgrad_neg x, norm_neg]; exact (hBu₀ x).2⟩,
    hmat_neg, hquad_nonpos, by rwa [habs3], by linarith [hD_neg, hD₀_pos],
    by linarith [habs3, hu₀3_pos, hD_neg, hD₀_pos]⟩

end Witnesses

end PDE
