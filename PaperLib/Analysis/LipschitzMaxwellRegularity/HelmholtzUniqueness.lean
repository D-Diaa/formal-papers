module

public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.SobolevGraph
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.VectorCalculus
public import PaperLib.Analysis.LipschitzMaxwellRegularity.Defs.WeakDerivative

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.BumpFunction.Convolution
import TauCeti.MeasureTheory.Function.LocallyIntegrable
import TauCeti.MeasureTheory.Function.Lp.ApproximateIdentity

/-!
# Distributional Uniqueness for the Screened Laplacian $(1 - \Delta)$ on $\mathbb{R}^3$

This module proves that any $L^2(\mathbb{R}^3; \mathbb{C}^3)$ vector field $d$ orthogonal to
$(1 - \Delta) C_c^\infty(\mathbb{R}^3; \mathbb{C}^3)$ vanishes almost everywhere on
$\mathbb{R}^3$, without Fourier transforms or singular integrals:
1. Smooth mollification $g = \rho_n \star f$ of each real/imaginary coordinate satisfies
   $(1 - \Delta) g = 0$ pointwise everywhere on $\mathbb{R}^3$.
2. Testing $(1 - \Delta) g = 0$ against $\chi_R^2 g$ with radial cutoffs $\chi_R(x) = b(x / R)$
   and completing the square gives $\int_{B(0, R)} g^2 \le \frac{3 M^2}{R^2} \int_{\mathbb{R}^3}
   g^2 \to 0$, forcing $g = 0$.
3. Letting $\rho_n$ shrink to $0$ via `TauCeti.tendsto_normedBumpLp` yields $f = 0$ a.e.

## Main declarations

* `MeasureTheory.classicalLaplacianC`, `MeasureTheory.classicalLaplacianVec3C`: classical
  complex scalar and vector Laplacians on $\mathbb{R}^3$.
* `MeasureTheory.ae_zero_of_orthogonal_one_sub_laplacian_vec`: distributional injectivity of
  $(1 - \Delta)^*$ on $L^2(\mathbb{R}^3; \mathbb{C}^3)$.
-/

@[expose] public section

namespace MeasureTheory

section ScreenedLaplacianUniqueness

open ContinuousLinearMap Filter Metric Set
open scoped ContDiff Convolution ENNReal InnerProductSpace Topology

/-- Classical complex scalar Laplacian $\Delta \varphi = \sum_{k=0}^2 \partial_k^2 \varphi$. -/
noncomputable def classicalLaplacianC (φ : Euclid3 → ℂ) (x : Euclid3) : ℂ :=
  ∑ k : Fin 3, partialDerivComplex k (partialDerivComplex k φ) x

/-- Pointwise evaluation of `classicalLaplacianC`. -/
lemma classicalLaplacianC_apply (φ : Euclid3 → ℂ) (x : Euclid3) :
    classicalLaplacianC φ x =
      ∑ k : Fin 3, partialDerivComplex k (partialDerivComplex k φ) x := rfl

/-- Classical complex vector Laplacian $(\Delta \Phi)_j = \Delta (\Phi_j)$. -/
noncomputable def classicalLaplacianVec3C (Φ : Euclid3 → Vec3C) (x : Euclid3) : Vec3C :=
  WithLp.toLp 2 fun j : Fin 3 ↦ classicalLaplacianC (fun y ↦ Φ y j) x

/-- Coordinate evaluation of `classicalLaplacianVec3C`. -/
lemma classicalLaplacianVec3C_apply (Φ : Euclid3 → Vec3C) (x : Euclid3) (j : Fin 3) :
    classicalLaplacianVec3C Φ x j = classicalLaplacianC (fun y ↦ Φ y j) x := rfl

private lemma integral_complex_ofReal {μ : Measure Euclid3} {f : Euclid3 → ℝ}
    (hf : Integrable f μ) :
    (∫ x, (f x : ℂ) ∂μ) = ((∫ x, f x ∂μ : ℝ) : ℂ) :=
  Complex.ofRealCLM.integral_comp_comm hf

/-- Pointwise identity `(1 - Δ) g = 0` for the smooth mollification `g = ρ.normed ⋆ f` of an `L²`
real function orthogonal to `(1 - Δ) C_c^∞(ℝ³)`. -/
private lemma mollification_sub_laplacian_eq_zero {f : Euclid3 → ℝ}
    (hf : MemLp f 2 volume)
    (horth : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn univ φ →
      ∫ x, f x * (φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x) = 0)
    (ρ : ContDiffBump (0 : Euclid3)) (x : Euclid3) :
    let g := ρ.normed volume ⋆[lsmul ℝ ℝ, volume] f
    g x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k g) x = 0 := by
  intro g
  have hf_loc : LocallyIntegrable f volume := hf.locallyIntegrable one_le_two
  have hρ_cd : ContDiff ℝ ∞ (ρ.normed volume) := ρ.contDiff_normed
  have hρ_cs : HasCompactSupport (ρ.normed volume) := ρ.hasCompactSupport_normed
  have hpre (h : Euclid3 → ℝ) (hcs : HasCompactSupport h) (hcd : ContDiff ℝ 1 h)
      (k : Fin 3) (y : Euclid3) :
      partialDerivReal k (h ⋆[lsmul ℝ ℝ, volume] f) y =
        (partialDerivReal k h ⋆[lsmul ℝ ℝ, volume] f) y := by
    have hfd := hcs.hasFDerivAt_convolution_right (lsmul ℝ ℝ).flip hf_loc hcd y
    rw [partialDerivReal_apply, ← convolution_flip, hfd.fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ).flip hf_loc (hcs.fderiv ℝ)
        (hcd.continuous_fderiv one_ne_zero),
      convolution_flip]
    rfl
  have hderiv_g (k : Fin 3) :
      partialDerivReal k g = (partialDerivReal k (ρ.normed volume)) ⋆[lsmul ℝ ℝ, volume] f :=
    funext fun y ↦ hpre (ρ.normed volume) hρ_cs (hρ_cd.of_le (by simp)) k y
  have hderiv2_g (k : Fin 3) :
      partialDerivReal k (partialDerivReal k g) =
        (partialDerivReal k (partialDerivReal k (ρ.normed volume))) ⋆[lsmul ℝ ℝ, volume] f := by
    rw [hderiv_g k]
    exact funext fun y ↦ hpre _ (hasCompactSupport_partialDerivReal k hρ_cs)
      ((contDiff_partialDerivReal k hρ_cd).of_le (by simp)) k y
  let φ : Euclid3 → ℝ := fun y ↦ ρ.normed volume (x - y)
  have hφ_supp : IsSmoothCompactSupportedOn univ φ :=
    ⟨hρ_cs.comp_homeomorph (Homeomorph.subLeft x),
      hρ_cd.comp (contDiff_const.sub contDiff_id), subset_univ _⟩
  have hφ_d1 (k : Fin 3) (y : Euclid3) :
      partialDerivReal k φ y = -partialDerivReal k (ρ.normed volume) (x - y) := by
    have h1 : HasFDerivAt (fun t : Euclid3 ↦ x - t) (-ContinuousLinearMap.id ℝ Euclid3) y :=
      (hasFDerivAt_id y).const_sub x
    have h2 : HasFDerivAt φ
        ((fderiv ℝ (ρ.normed volume) (x - y)).comp (-ContinuousLinearMap.id ℝ Euclid3)) y :=
      (hρ_cd.differentiable (by simp) (x - y)).hasFDerivAt.comp y h1
    rw [partialDerivReal_apply, h2.fderiv]
    simp [partialDerivReal_apply]
  have hφ_d2 (k : Fin 3) (y : Euclid3) :
      partialDerivReal k (partialDerivReal k φ) y =
        partialDerivReal k (partialDerivReal k (ρ.normed volume)) (x - y) := by
    have heq : partialDerivReal k φ = fun t ↦ -partialDerivReal k (ρ.normed volume) (x - t) :=
      funext (hφ_d1 k)
    have h1 : HasFDerivAt (fun t : Euclid3 ↦ x - t) (-ContinuousLinearMap.id ℝ Euclid3) y :=
      (hasFDerivAt_id y).const_sub x
    have h2 : HasFDerivAt (partialDerivReal k φ)
        (-((fderiv ℝ (partialDerivReal k (ρ.normed volume)) (x - y)).comp
          (-ContinuousLinearMap.id ℝ Euclid3))) y := by
      rw [heq]
      exact ((contDiff_partialDerivReal k hρ_cd).differentiable (by simp) (x - y)
        ).hasFDerivAt.comp y h1 |>.neg
    rw [partialDerivReal_apply, h2.fderiv]
    simp [partialDerivReal_apply]
  have hconv_eq (h : Euclid3 → ℝ) :
      (h ⋆[lsmul ℝ ℝ, volume] f) x = ∫ y, f y * h (x - y) := by
    rw [convolution_def]
    simp only [lsmul_apply, smul_eq_mul]
    rw [← integral_sub_left_eq_self (fun t ↦ h t * f (x - t)) volume x]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [sub_sub_cancel, mul_comm]
  have hint_g : Integrable (fun y ↦ f y * φ y) volume :=
    hf_loc.integrable_smul_right_of_hasCompactSupport hφ_supp.2.1.continuous hφ_supp.1
  have hint_d2 (k : Fin 3) :
      Integrable (fun y ↦ f y * partialDerivReal k (partialDerivReal k φ) y) volume :=
    hf_loc.integrable_smul_right_of_hasCompactSupport
      ((hφ_supp.partialDerivReal k).partialDerivReal k).2.1.continuous
      ((hφ_supp.partialDerivReal k).partialDerivReal k).1
  calc g x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k g) x
    _ = (∫ y, f y * φ y) -
          ∑ k : Fin 3, ∫ y, f y * partialDerivReal k (partialDerivReal k φ) y := by
        rw [show g x = ∫ y, f y * φ y from hconv_eq (ρ.normed volume)]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hderiv2_g k, hconv_eq]
        exact integral_congr_ae (Eventually.of_forall fun y ↦ by dsimp only; rw [hφ_d2 k y])
    _ = (∫ y, f y * φ y) -
          ∫ y, ∑ k : Fin 3, f y * partialDerivReal k (partialDerivReal k φ) y := by
        rw [integral_finsetSum _ fun k _ ↦ hint_d2 k]
    _ = ∫ y, f y * (φ y - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) y) := by
        rw [← integral_sub hint_g (integrable_finsetSum _ fun k _ ↦ hint_d2 k)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only; rw [mul_sub, Finset.mul_sum]
    _ = 0 := horth φ hφ_supp

/-- Energy uniqueness for smooth $L^2(\mathbb{R}^3; \mathbb{R})$ solutions of $(1 - \Delta) g = 0$:
completing the square after testing against $\chi_R^2 g$ yields $\int_{B(0, R)} g^2 \le
\frac{3 M^2}{R^2} \int g^2 \to 0$, forcing $g = 0$. -/
private lemma eq_zero_of_contDiff_memLp_sub_laplacian_eq_zero {g : Euclid3 → ℝ}
    (hg_cd : ContDiff ℝ ∞ g) (hg_lp : MemLp g 2 volume)
    (hpde : ∀ x, g x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k g) x = 0) :
    ∀ x, g x = 0 := by
  let b : ContDiffBump (0 : Euclid3) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨M, hM⟩ := ((b.contDiff (n := 1)).continuous_fderiv one_ne_zero).norm
    |>.bddAbove_range_of_hasCompactSupport ((b.hasCompactSupport.fderiv ℝ).norm)
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, rfl⟩)
  have hsq_cs {u : Euclid3 → ℝ} (hu : HasCompactSupport u) :
      HasCompactSupport (fun x ↦ u x ^ 2) := by
    have heq : (fun x ↦ u x ^ 2) = u * u := funext fun x ↦ sq (u x)
    rw [heq]; exact hu.mul_right
  have hball_le (R : ℝ) (hR : 0 < R) :
      ∫ x in closedBall (0 : Euclid3) R, g x ^ 2 ≤
        (3 * M ^ 2 / R ^ 2) * ∫ x, g x ^ 2 := by
    let χ : Euclid3 → ℝ := fun x ↦ b (R⁻¹ • x)
    have hχ_cd : ContDiff ℝ ∞ χ := b.contDiff.comp (contDiff_const_smul R⁻¹)
    have hχ_cs : HasCompactSupport χ :=
      b.hasCompactSupport.comp_homeomorph (Homeomorph.smulOfNeZero R⁻¹ (inv_ne_zero hR.ne'))
    have hχ_one : ∀ x ∈ closedBall (0 : Euclid3) R, χ x = 1 := fun x hx ↦ by
      apply b.one_of_mem_closedBall
      rw [mem_closedBall_zero_iff] at hx ⊢
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), inv_mul_le_iff₀ hR]
      simpa [b] using hx
    have hχ_grad (k : Fin 3) (x : Euclid3) : |partialDerivReal k χ x| ≤ M / R := by
      have hfd : fderiv ℝ χ x = R⁻¹ • fderiv ℝ b (R⁻¹ • x) := by
        have h1 : HasFDerivAt (fun y : Euclid3 ↦ R⁻¹ • y)
            (R⁻¹ • ContinuousLinearMap.id ℝ Euclid3) x :=
          (hasFDerivAt_id x).const_smul R⁻¹
        have h2 : HasFDerivAt χ
            ((fderiv ℝ b (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Euclid3)) x :=
          ((b.contDiff (n := 1)).differentiable one_ne_zero (R⁻¹ • x)).hasFDerivAt.comp x h1
        rw [h2.fderiv]; ext v; simp
      rw [partialDerivReal_apply, hfd, smul_apply, smul_eq_mul, abs_mul,
        abs_of_pos (inv_pos.mpr hR), ← Real.norm_eq_abs]
      have he : ‖(EuclideanSpace.single k (1 : ℝ) : Euclid3)‖ = 1 := by
        rw [PiLp.norm_single 2 (fun _ : Fin 3 ↦ ℝ), norm_one]
      have hle : ‖fderiv ℝ b (R⁻¹ • x) (EuclideanSpace.single k 1)‖ ≤ M := by
        calc ‖fderiv ℝ b (R⁻¹ • x) (EuclideanSpace.single k 1)‖
          _ ≤ ‖fderiv ℝ b (R⁻¹ • x)‖ * ‖(EuclideanSpace.single k (1 : ℝ) : Euclid3)‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ = ‖fderiv ℝ b (R⁻¹ • x)‖ := by rw [he, mul_one]
          _ ≤ M := hM ⟨R⁻¹ • x, rfl⟩
      calc R⁻¹ * ‖fderiv ℝ b (R⁻¹ • x) (EuclideanSpace.single k 1)‖
        _ ≤ R⁻¹ * M := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hR.le)
        _ = M / R := by ring
    let test : Euclid3 → ℝ := fun x ↦ χ x ^ 2 * g x
    have htest_supp : IsSmoothCompactSupportedOn univ test :=
      ⟨(hsq_cs hχ_cs).mul_right, (hχ_cd.pow 2).mul hg_cd, subset_univ _⟩
    have htest_d (k : Fin 3) (x : Euclid3) :
        partialDerivReal k test x =
          2 * χ x * partialDerivReal k χ x * g x + χ x ^ 2 * partialDerivReal k g x := by
      have h1 : HasFDerivAt (fun y ↦ χ y ^ 2) ((2 * χ x) • fderiv ℝ χ x) x := by
        have hmul := (hχ_cd.differentiable (by simp) x).hasFDerivAt.mul
          (hχ_cd.differentiable (by simp) x).hasFDerivAt
        convert hmul using 1
        · ext y; simp [sq]
        · ext v; simp; ring
      have h2 : HasFDerivAt test
          (χ x ^ 2 • fderiv ℝ g x + g x • ((2 * χ x) • fderiv ℝ χ x)) x :=
        h1.mul (hg_cd.differentiable (by simp) x).hasFDerivAt
      rw [partialDerivReal_apply, h2.fderiv]
      simp [partialDerivReal_apply]; ring
    have hibp (k : Fin 3) :
        (∫ x, partialDerivReal k (partialDerivReal k g) x * test x) =
          -∫ x, partialDerivReal k g x * partialDerivReal k test x := by
      have h0 := setIntegral_partialDerivReal_mul_add_mul_partialDerivReal_eq_zero k
        ((contDiff_partialDerivReal k hg_cd).of_le (by simp)) htest_supp
      simp only [Measure.restrict_univ] at h0
      linarith
    have hint_g2 : Integrable (fun x ↦ g x * test x) volume :=
      (hg_cd.continuous.mul htest_supp.2.1.continuous).integrable_of_hasCompactSupport
        htest_supp.1.mul_left
    have hint_d2 (k : Fin 3) :
        Integrable (fun x ↦ partialDerivReal k (partialDerivReal k g) x * test x) volume :=
      ((contDiff_partialDerivReal k (contDiff_partialDerivReal k hg_cd)).continuous.mul
        htest_supp.2.1.continuous).integrable_of_hasCompactSupport htest_supp.1.mul_left
    have hint_rhs (k : Fin 3) :
        Integrable (fun x ↦ (partialDerivReal k χ x) ^ 2 * g x ^ 2) volume :=
      ((((contDiff_partialDerivReal k hχ_cd).continuous.pow 2).mul (hg_cd.continuous.pow 2))
      ).integrable_of_hasCompactSupport
        ((hsq_cs (hasCompactSupport_partialDerivReal k hχ_cs)).mul_right)
    have hint_d1 (k : Fin 3) :
        Integrable (fun x ↦ partialDerivReal k g x * partialDerivReal k test x) volume :=
      ((contDiff_partialDerivReal k hg_cd).continuous.mul
        (htest_supp.partialDerivReal k).2.1.continuous).integrable_of_hasCompactSupport
        (htest_supp.partialDerivReal k).1.mul_left
    have hzero : (∫ x, χ x ^ 2 * g x ^ 2) +
        ∑ k : Fin 3, ∫ x, partialDerivReal k g x * partialDerivReal k test x = 0 := by
      have h0 : ∫ x, (g x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k g) x) *
          test x = 0 := by
        simp_rw [hpde, zero_mul, integral_zero]
      have hsplit : (fun x ↦ (g x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k g) x) *
          test x) = fun x ↦ g x * test x -
            ∑ k : Fin 3, partialDerivReal k (partialDerivReal k g) x * test x := by
        ext x; rw [sub_mul, Finset.sum_mul]
      rw [hsplit, integral_sub hint_g2 (integrable_finsetSum _ fun k _ ↦ hint_d2 k),
        integral_finsetSum _ fun k _ ↦ hint_d2 k] at h0
      have hterm0 : (fun x ↦ g x * test x) = fun x ↦ χ x ^ 2 * g x ^ 2 := by
        ext x; simp only [test]; ring
      rw [hterm0] at h0
      have hsum_ibp : ∑ k : Fin 3, ∫ x, partialDerivReal k (partialDerivReal k g) x * test x =
          -∑ k : Fin 3, ∫ x, partialDerivReal k g x * partialDerivReal k test x := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hibp k
      linarith
    have hcomp (k : Fin 3) :
        (∫ x, partialDerivReal k g x * partialDerivReal k test x) +
          (∫ x, (partialDerivReal k χ x) ^ 2 * g x ^ 2) =
          ∫ x, (χ x * partialDerivReal k g x + partialDerivReal k χ x * g x) ^ 2 := by
      rw [← integral_add (hint_d1 k) (hint_rhs k)]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only
      rw [htest_d k x]; ring
    have hchi_le : ∫ x, χ x ^ 2 * g x ^ 2 ≤
        ∑ k : Fin 3, ∫ x, (partialDerivReal k χ x) ^ 2 * g x ^ 2 := by
      have hsum_nn : 0 ≤ ∑ k : Fin 3,
          ∫ x, (χ x * partialDerivReal k g x + partialDerivReal k χ x * g x) ^ 2 :=
        Finset.sum_nonneg fun k _ ↦ integral_nonneg fun x ↦ sq_nonneg _
      have hsum_id : (∑ k : Fin 3, ∫ x, partialDerivReal k g x * partialDerivReal k test x) +
          (∑ k : Fin 3, ∫ x, (partialDerivReal k χ x) ^ 2 * g x ^ 2) =
          ∑ k : Fin 3, ∫ x, (χ x * partialDerivReal k g x + partialDerivReal k χ x * g x) ^ 2 := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hcomp k
      linarith
    have hg_sq_int : Integrable (fun x ↦ g x ^ 2) volume := hg_lp.integrable_sq
    have hterm_le (k : Fin 3) :
        ∫ x, (partialDerivReal k χ x) ^ 2 * g x ^ 2 ≤ (M ^ 2 / R ^ 2) * ∫ x, g x ^ 2 := by
      rw [← integral_const_mul]
      refine integral_mono (hint_rhs k) (hg_sq_int.const_mul _) fun x ↦ ?_
      have h1 : (partialDerivReal k χ x) ^ 2 ≤ (M / R) ^ 2 := by
        rw [← sq_abs (partialDerivReal k χ x)]
        exact sq_le_sq' (by linarith [abs_nonneg (partialDerivReal k χ x), div_nonneg hM_nn hR.le])
          (hχ_grad k x)
      rw [div_pow] at h1
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
    have hball_le_chi : ∫ x in closedBall (0 : Euclid3) R, g x ^ 2 ≤ ∫ x, χ x ^ 2 * g x ^ 2 := by
      rw [← integral_indicator isClosed_closedBall.measurableSet]
      have hint_chi : Integrable (fun x ↦ χ x ^ 2 * g x ^ 2) volume := by
        simpa [test, mul_assoc, mul_left_comm, sq] using hint_g2
      refine integral_mono (hg_sq_int.indicator isClosed_closedBall.measurableSet) hint_chi
        fun x ↦ ?_
      by_cases hx : x ∈ closedBall (0 : Euclid3) R
      · simp [Set.indicator_of_mem hx, hχ_one x hx]
      · simp [Set.indicator_of_notMem hx, mul_nonneg (sq_nonneg _) (sq_nonneg _)]
    calc ∫ x in closedBall (0 : Euclid3) R, g x ^ 2
      _ ≤ ∫ x, χ x ^ 2 * g x ^ 2 := hball_le_chi
      _ ≤ ∑ k : Fin 3, ∫ x, (partialDerivReal k χ x) ^ 2 * g x ^ 2 := hchi_le
      _ ≤ ∑ _k : Fin 3, (M ^ 2 / R ^ 2) * ∫ x, g x ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (3 * M ^ 2 / R ^ 2) * ∫ x, g x ^ 2 := by simp; ring
  intro x₀
  have hg_sq_int : Integrable (fun x ↦ g x ^ 2) volume := hg_lp.integrable_sq
  let r : ℝ := ‖x₀‖ + 1
  have hr : 0 < r := by positivity
  have hint_zero : ∫ x in closedBall (0 : Euclid3) r, g x ^ 2 = 0 := by
    refine le_antisymm ?_
      (setIntegral_nonneg isClosed_closedBall.measurableSet fun _ _ ↦ sq_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let I : ℝ := ∫ x, g x ^ 2
    have hI_nn : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
    let R : ℝ := max r (Real.sqrt (3 * M ^ 2 * I / ε) + 1)
    have hR_ge_r : r ≤ R := le_max_left _ _
    have hR_pos : 0 < R := lt_of_lt_of_le hr hR_ge_r
    have hR_gt : Real.sqrt (3 * M ^ 2 * I / ε) < R :=
      lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
    have hmono : ∫ x in closedBall (0 : Euclid3) r, g x ^ 2 ≤
        ∫ x in closedBall (0 : Euclid3) R, g x ^ 2 :=
      setIntegral_mono_set hg_sq_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall (closedBall_subset_closedBall hR_ge_r))
    have hsq_R : 3 * M ^ 2 * I / ε < R ^ 2 := by
      have hnn : 0 ≤ 3 * M ^ 2 * I / ε := by positivity
      calc 3 * M ^ 2 * I / ε
        _ = (Real.sqrt (3 * M ^ 2 * I / ε)) ^ 2 := (Real.sq_sqrt hnn).symm
        _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 * M ^ 2 * I / ε)]) hR_gt
    have hbound : (3 * M ^ 2 / R ^ 2) * I ≤ ε := by
      have h1 : 3 * M ^ 2 * I < R ^ 2 * ε := (div_lt_iff₀ hε).mp hsq_R
      rw [show (3 * M ^ 2 / R ^ 2) * I = (3 * M ^ 2 * I) / R ^ 2 by ring,
        div_le_iff₀ (sq_pos_of_pos hR_pos)]
      linarith
    linarith [hmono.trans (hball_le R hR_pos)]
  have hae_ball : ∀ᵐ x ∂(volume.restrict (ball (0 : Euclid3) r)), g x ^ 2 = 0 := by
    have hball_zero : ∫ x in ball (0 : Euclid3) r, g x ^ 2 = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg isOpen_ball.measurableSet fun _ _ ↦ sq_nonneg _)
      exact (setIntegral_mono_set hg_sq_int.integrableOn (Eventually.of_forall fun _ ↦ sq_nonneg _)
        (Eventually.of_forall ball_subset_closedBall)).trans_eq hint_zero
    exact (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hg_sq_int.integrableOn).mp
      hball_zero
  have hae_zero : g =ᵐ[volume.restrict (ball (0 : Euclid3) r)] (0 : Euclid3 → ℝ) :=
    hae_ball.mono fun x hx ↦ sq_eq_zero_iff.mp hx
  have hx₀ : x₀ ∈ ball (0 : Euclid3) r := by
    rw [mem_ball_zero_iff]; dsimp [r]; linarith
  exact Measure.eqOn_open_of_ae_eq hae_zero isOpen_ball hg_cd.continuous.continuousOn
    continuousOn_const hx₀

/-- Injectivity of $(1 - \Delta)^*$ on $L^2(\mathbb{R}^3; \mathbb{R})$: any real $L^2$ function
orthogonal to $(1 - \Delta) C_c^\infty(\mathbb{R}^3; \mathbb{R})$ vanishes almost everywhere. -/
theorem ae_zero_of_orthogonal_one_sub_laplacian_real {f : Euclid3 → ℝ}
    (hf : MemLp f 2 volume)
    (horth : ∀ φ : Euclid3 → ℝ, IsSmoothCompactSupportedOn univ φ →
      ∫ x, f x * (φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x) = 0) :
    f =ᵐ[volume] 0 := by
  let ρ : ℕ → ContDiffBump (0 : Euclid3) := ContDiffBump.shrinking one_pos
  have h2ne : (2 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have hconv_zero (n : ℕ) : ((ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f) = 0 := by
    let g := (ρ n).normed volume ⋆[lsmul ℝ ℝ, volume] f
    have hg_cd : ContDiff ℝ ∞ g :=
      (ρ n).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
        (ρ n).contDiff_normed (hf.locallyIntegrable one_le_two)
    have hg_lp : MemLp g 2 volume :=
      (Lp.memLp _).ae_eq (TauCeti.normedBumpLp_ae_eq_convolution h2ne (ρ n) hf)
    exact funext (eq_zero_of_contDiff_memLp_sub_laplacian_eq_zero hg_cd hg_lp
      (mollification_sub_laplacian_eq_zero hf horth (ρ n)))
  have hlp_zero (n : ℕ) : TauCeti.normedBumpLp h2ne (ρ n) volume (hf.toLp f) = 0 := by
    apply Lp.ext
    filter_upwards [TauCeti.normedBumpLp_ae_eq_convolution h2ne (ρ n) hf,
      Lp.coeFn_zero ℝ 2 volume] with x hx h0
    rw [hx, hconv_zero n, h0]
  have htend : Tendsto (fun _ : ℕ ↦ (0 : Lp ℝ 2 volume)) atTop (𝓝 (hf.toLp f)) := by
    have h := TauCeti.tendsto_normedBumpLp h2ne
      (ContDiffBump.tendsto_rOut_shrinking (c := (0 : Euclid3)) one_pos) (hf.toLp f)
    exact h.congr hlp_zero
  have hf_lp_zero : hf.toLp f = 0 := tendsto_nhds_unique htend tendsto_const_nhds
  filter_upwards [hf.coeFn_toLp, Lp.coeFn_zero ℝ 2 volume] with x hx h0
  rw [← hx, hf_lp_zero, h0]

private lemma isSmoothCompactVec3TestOn_single_real (j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : IsSmoothCompactSupportedOn univ φ) :
    IsSmoothCompactVec3TestOn univ (fun x ↦ (φ x : ℂ) • EuclideanSpace.single j (1 : ℂ)) := by
  intro m
  have hzero : IsSmoothCompactSupportedOn univ (0 : Euclid3 → ℝ) :=
    ⟨HasCompactSupport.zero, contDiff_const, subset_univ _⟩
  by_cases hm : m = j
  · subst hm
    have hre : (fun x ↦ (((φ x : ℂ) • EuclideanSpace.single m (1 : ℂ)) m).re) = φ := by
      ext x; simp
    have him : (fun x ↦ (((φ x : ℂ) • EuclideanSpace.single m (1 : ℂ)) m).im) = 0 := by
      ext x; simp
    rw [isSmoothCompactComplexTestOn_iff, hre, him]
    exact ⟨hφ, hzero⟩
  · have hre : (fun x ↦ (((φ x : ℂ) • EuclideanSpace.single j (1 : ℂ)) m).re) = 0 := by
      ext x; simp [hm]
    have him : (fun x ↦ (((φ x : ℂ) • EuclideanSpace.single j (1 : ℂ)) m).im) = 0 := by
      ext x; simp [hm]
    rw [isSmoothCompactComplexTestOn_iff, hre, him]
    exact ⟨hzero, hzero⟩

private lemma classicalLaplacianVec3C_single_real (j : Fin 3) {φ : Euclid3 → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (x : Euclid3) (m : Fin 3) :
    classicalLaplacianVec3C (fun y ↦ (φ y : ℂ) • EuclideanSpace.single j (1 : ℂ)) x m =
      if m = j then ((∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x : ℝ) : ℂ)
      else 0 := by
  rw [classicalLaplacianVec3C_apply]
  by_cases hm : m = j
  · subst hm
    have hφm : (fun y ↦ ((φ y : ℂ) • EuclideanSpace.single m (1 : ℂ)) m) =
        fun y ↦ (φ y : ℂ) := funext fun y ↦ by simp
    simp only [↓reduceIte, classicalLaplacianC_apply, hφm]
    push_cast
    have hφc : ContDiff ℝ ∞ (fun y ↦ (φ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hφ
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hd1 : partialDerivComplex k (fun y ↦ (φ y : ℂ)) =
        fun y ↦ (partialDerivReal k φ y : ℂ) := funext fun y ↦ by
      rw [partialDerivComplex_eq_re_add_I_im hφc k y]
      simp
    have hdkc : ContDiff ℝ ∞ (fun y ↦ (partialDerivReal k φ y : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (contDiff_partialDerivReal k hφ)
    rw [hd1, partialDerivComplex_eq_re_add_I_im hdkc k x]
    simp; rfl
  · have hφm : (fun y ↦ ((φ y : ℂ) • EuclideanSpace.single j (1 : ℂ)) m) = 0 :=
      funext fun y ↦ by simp [hm]
    have h0 (k : Fin 3) : partialDerivComplex k (0 : Euclid3 → ℂ) = 0 := funext fun y ↦ by
      rw [partialDerivComplex_apply]
      change fderiv ℝ (fun _ : Euclid3 ↦ (0 : ℂ)) y (EuclideanSpace.single k 1) = 0
      rw [fderiv_fun_const]; rfl
    simp only [hm, ↓reduceIte, classicalLaplacianC_apply, hφm, h0, Pi.zero_apply,
      Finset.sum_const_zero]

/-- Complex vector version of $(1 - \Delta)^*$ injectivity on $L^2(\mathbb{R}^3; \mathbb{C}^3)$. -/
theorem ae_zero_of_orthogonal_one_sub_laplacian_vec {d : Euclid3 → Vec3C}
    (hd : MemLp d 2 (volume.restrict (univ : Set Euclid3)))
    (horth : ∀ Φ : Euclid3 → Vec3C, IsSmoothCompactVec3TestOn univ Φ →
      ∫ x in (univ : Set Euclid3), ⟪d x, Φ x - classicalLaplacianVec3C Φ x⟫_ℂ = 0) :
    d =ᵐ[volume.restrict (univ : Set Euclid3)] 0 := by
  rw [Measure.restrict_univ] at hd ⊢
  have hcoord (j : Fin 3) :
      (fun x ↦ (d x j).re) =ᵐ[volume] 0 ∧ (fun x ↦ (d x j).im) =ᵐ[volume] 0 := by
    have hdj : MemLp (fun x ↦ d x j) 2 volume :=
      (EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).comp_memLp' hd
    have htest (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn univ φ) :
        ∫ x, star (d x j) *
            ((φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x : ℝ) : ℂ) = 0 := by
      let Φ : Euclid3 → Vec3C := fun x ↦ (φ x : ℂ) • EuclideanSpace.single j (1 : ℂ)
      have h0 := horth Φ (isSmoothCompactVec3TestOn_single_real j hφ)
      rw [Measure.restrict_univ] at h0
      have hinner (x : Euclid3) :
          ⟪d x, Φ x - classicalLaplacianVec3C Φ x⟫_ℂ =
            star (d x j) *
              ((φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x : ℝ) : ℂ) := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        have hterm (m : Fin 3) :
            (Φ x - classicalLaplacianVec3C Φ x) m * star (d x m) =
              if m = j then
                star (d x j) *
                  ((φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x : ℝ) : ℂ)
              else 0 := by
          dsimp only [Φ]
          rw [PiLp.sub_apply, classicalLaplacianVec3C_single_real j hφ.2.1 x m]
          by_cases hm : m = j
          · subst hm
            have he : (EuclideanSpace.single m (1 : ℂ)) m = 1 := by simp
            simp only [↓reduceIte, PiLp.smul_apply, smul_eq_mul, he, mul_one, Complex.ofReal_sub]
            ring
          · simp [hm]
        simp_rw [Pi.star_apply, hterm]
        fin_cases j <;> simp [Fin.sum_univ_three]
      simpa only [hinner] using h0
    have hsplit_re_im (φ : Euclid3 → ℝ) (hφ : IsSmoothCompactSupportedOn univ φ) :
        (∫ x, (d x j).re * (φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x)) = 0 ∧
        (∫ x, (d x j).im * (φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x)) = 0 :=
      by
      let ψ : Euclid3 → ℝ :=
        fun x ↦ φ x - ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x
      have hψ_supp : IsSmoothCompactSupportedOn univ ψ := by
        have hlap : IsSmoothCompactSupportedOn univ
            (fun x ↦ ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x) := by
          have heq : (fun x ↦ ∑ k : Fin 3, partialDerivReal k (partialDerivReal k φ) x) =
              (partialDerivReal 0 (partialDerivReal 0 φ) +
                partialDerivReal 1 (partialDerivReal 1 φ)) +
                partialDerivReal 2 (partialDerivReal 2 φ) := by
            ext x; simp [Fin.sum_univ_three, add_assoc]
          rw [heq]
          exact ⟨(((hφ.partialDerivReal 0).partialDerivReal 0).1.add
              ((hφ.partialDerivReal 1).partialDerivReal 1).1).add
              ((hφ.partialDerivReal 2).partialDerivReal 2).1,
            (((hφ.partialDerivReal 0).partialDerivReal 0).2.1.add
              ((hφ.partialDerivReal 1).partialDerivReal 1).2.1).add
              ((hφ.partialDerivReal 2).partialDerivReal 2).2.1, subset_univ _⟩
        exact ⟨hφ.1.sub hlap.1, hφ.2.1.sub hlap.2.1, subset_univ _⟩
      have h0 := htest φ hφ
      have hre_r : Integrable (fun x ↦ (d x j).re * ψ x) volume :=
        ((Complex.reCLM.comp_memLp' hdj).locallyIntegrable one_le_two
          ).integrable_smul_right_of_hasCompactSupport hψ_supp.2.1.continuous hψ_supp.1
      have him_r : Integrable (fun x ↦ (d x j).im * ψ x) volume :=
        ((Complex.imCLM.comp_memLp' hdj).locallyIntegrable one_le_two
          ).integrable_smul_right_of_hasCompactSupport hψ_supp.2.1.continuous hψ_supp.1
      have hre_c : Integrable (fun x ↦ (((d x j).re * ψ x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hre_r
      have him_c : Integrable (fun x ↦ (((d x j).im * ψ x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp him_r
      have heq : (fun x ↦ star (d x j) * (ψ x : ℂ)) = fun x ↦
          (((d x j).re * ψ x : ℝ) : ℂ) - Complex.I * (((d x j).im * ψ x : ℝ) : ℂ) := by
        ext x; apply Complex.ext <;> simp
      rw [heq, integral_sub hre_c (him_c.const_mul Complex.I),
        integral_const_mul, integral_complex_ofReal hre_r, integral_complex_ofReal him_r] at h0
      exact ⟨by simpa [ψ] using congrArg Complex.re h0, by simpa [ψ] using congrArg Complex.im h0⟩
    exact ⟨ae_zero_of_orthogonal_one_sub_laplacian_real (Complex.reCLM.comp_memLp' hdj)
        fun φ hφ ↦ (hsplit_re_im φ hφ).1,
      ae_zero_of_orthogonal_one_sub_laplacian_real (Complex.imCLM.comp_memLp' hdj)
        fun φ hφ ↦ (hsplit_re_im φ hφ).2⟩
  filter_upwards [(hcoord 0).1, (hcoord 0).2, (hcoord 1).1, (hcoord 1).2,
    (hcoord 2).1, (hcoord 2).2] with x h0r h0i h1r h1i h2r h2i
  ext j; fin_cases j
  · exact Complex.ext h0r h0i
  · exact Complex.ext h1r h1i
  · exact Complex.ext h2r h2i

end ScreenedLaplacianUniqueness

end MeasureTheory
