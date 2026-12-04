/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.CoulombEigenfunction.KatoRegularity
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.PDE.HeatKernel.Derivatives
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Far Yukawa Kernel Smoothness, Radial Cutoffs, and Coulomb Potential Derivatives

Smoothness and higher-order derivative estimates supporting the Fournais–Sørensen (2018)
single-particle regularity bootstrap for multi-center Coulomb eigenfunctions:

* Smooth radial cutoffs `radialCutoff δ` with scale-invariant `iteratedFDeriv` bounds
  `C_m δ⁻ᵐ`.
* Higher-order derivative bounds `C_m ‖v‖^{-(m+1)}` for `‖v‖⁻¹` on `ℝ³ \ {0}` and for
  the single-particle Coulomb potential `particlePotential R Z i` away from coincidence sets.
* Smoothness and shifted `iteratedFDeriv` bounds for the far Yukawa kernel
  `farYukawaKernel lam δ z = (1 - radialCutoff δ z) * yukawaKernel lam z`, together with first-
  moment integrability of `‖z‖ * yukawaKernel lam z`.

## Main declarations

* `radialCutoff`, `exists_norm_iteratedFDeriv_radialCutoff_le`: smooth radial cutoffs at scale `δ`.
* `particlePotential`, `exists_norm_iteratedFDeriv_particlePotential_le`: single-particle Coulomb
  potential and arbitrary-order derivative bounds in the `i`-th particle coordinate.
* `nearYukawaKernel`, `farYukawaKernel`, `contDiff_farYukawaKernel`,
  `exists_norm_iteratedFDeriv_farYukawaKernel_shift_le`: near/far Yukawa kernel splitting and
  shifted derivative bounds.
* `exists_integral_norm_mul_yukawaKernel_le`: $L^1$ first-moment bound for the Yukawa kernel.
-/

public section
noncomputable section

namespace CoulombEigenfunction

open Filter InnerProductSpace MeasureTheory Metric Real Set TauCeti Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

section YukawaKernelBounds

/-! ### Difference-Quotient Bounds and Smooth Radial Cutoffs -/

/-- Mean-value bound for a forward/backward difference quotient `t⁻¹ • (f t - f 0)`. -/
theorem norm_sub_div_le_of_hasDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {t M : ℝ} (ht : t ≠ 0)
    (hder : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f (f' s) s)
    (hbd : ∀ s ∈ uIcc (0 : ℝ) t, ‖f' s‖ ≤ M) :
    ‖t⁻¹ • (f t - f 0)‖ ≤ M := by
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s hs ↦ (hder s hs).hasDerivWithinAt) hbd (convex_uIcc 0 t) left_mem_uIcc right_mem_uIcc
  rw [norm_smul, norm_inv, Real.norm_eq_abs]
  calc |t|⁻¹ * ‖f t - f 0‖ ≤ |t|⁻¹ * (M * ‖t - 0‖) :=
        mul_le_mul_of_nonneg_left hmv (inv_nonneg.mpr (abs_nonneg t))
    _ = M := by rw [sub_zero, Real.norm_eq_abs]; field_simp [abs_ne_zero.mpr ht]

/-- Deviation of a difference quotient from `f' 0` when `f'` is Lipschitz at `0`. -/
theorem norm_diffQuot_sub_deriv_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {t L : ℝ} (ht : t ≠ 0) (hL : 0 ≤ L)
    (hder : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt f (f' s) s)
    (hlip : ∀ s ∈ uIcc (0 : ℝ) t, ‖f' s - f' 0‖ ≤ L * |s|) :
    ‖t⁻¹ • (f t - f 0) - f' 0‖ ≤ L * |t| := by
  let g : ℝ → F := f - fun s ↦ id s • f' 0
  have hgder : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt g (f' s - f' 0) s := fun s hs ↦ by
    have h1 := (hder s hs).sub ((hasDerivAt_id s).smul_const (f' 0))
    simpa only [one_smul] using h1
  have hgbd : ∀ s ∈ uIcc (0 : ℝ) t, ‖f' s - f' 0‖ ≤ L * |t| := fun s hs ↦ by
    refine (hlip s hs).trans (mul_le_mul_of_nonneg_left ?_ hL)
    rcases le_total 0 t with ht0 | ht0
    · rw [uIcc_of_le ht0] at hs
      rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]; exact hs.2
    · rw [uIcc_of_ge ht0] at hs
      rw [abs_of_nonpos hs.2, abs_of_nonpos ht0]; linarith [hs.1]
  have hres := norm_sub_div_le_of_hasDerivAt ht hgder hgbd
  have heq : t⁻¹ • (g t - g 0) = t⁻¹ • (f t - f 0) - f' 0 := by
    simp only [g, Pi.sub_apply, id_eq, zero_smul, sub_zero, smul_sub, inv_smul_smul₀ ht]; abel
  rwa [heq] at hres

/-- Cauchy comparison of two difference quotients when `f'` is Lipschitz at `0`. -/
theorem norm_diffQuot_sub_diffQuot_le {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f f' : ℝ → F} {ε t₁ t₂ L : ℝ} (hL : 0 ≤ L) (ht₁ : t₁ ≠ 0)
    (ht₂ : t₂ ≠ 0)
    (ht₁ε : |t₁| ≤ ε) (ht₂ε : |t₂| ≤ ε)
    (hder : ∀ s ∈ Icc (-ε) ε, HasDerivAt f (f' s) s)
    (hlip : ∀ s ∈ Icc (-ε) ε, ‖f' s - f' 0‖ ≤ L * |s|) :
    ‖t₁⁻¹ • (f t₁ - f 0) - t₂⁻¹ • (f t₂ - f 0)‖ ≤ 2 * L * ε := by
  have hsub : ∀ {t : ℝ}, |t| ≤ ε → uIcc (0 : ℝ) t ⊆ Icc (-ε) ε :=
    fun {t} ht s hs ↦ by
      have hε : 0 ≤ ε := (abs_nonneg t).trans ht
      have htabs := abs_le.mp ht
      rcases le_total 0 t with ht0 | ht0
      · rw [uIcc_of_le ht0] at hs; exact ⟨by linarith [hs.1], hs.2.trans htabs.2⟩
      · rw [uIcc_of_ge ht0] at hs; exact ⟨htabs.1.trans hs.1, hs.2.trans hε⟩
  have h1 := norm_diffQuot_sub_deriv_le ht₁ hL
    (fun s hs ↦ hder s (hsub ht₁ε hs)) (fun s hs ↦ hlip s (hsub ht₁ε hs))
  have h2 := norm_diffQuot_sub_deriv_le ht₂ hL
    (fun s hs ↦ hder s (hsub ht₂ε hs)) (fun s hs ↦ hlip s (hsub ht₂ε hs))
  calc ‖t₁⁻¹ • (f t₁ - f 0) - t₂⁻¹ • (f t₂ - f 0)‖
      = ‖(t₁⁻¹ • (f t₁ - f 0) - f' 0) -
          (t₂⁻¹ • (f t₂ - f 0) - f' 0)‖ := by abel_nf
    _ ≤ ‖t₁⁻¹ • (f t₁ - f 0) - f' 0‖ +
          ‖t₂⁻¹ • (f t₂ - f 0) - f' 0‖ := norm_sub_le _ _
    _ ≤ L * |t₁| + L * |t₂| := add_le_add h1 h2
    _ ≤ L * ε + L * ε := add_le_add (mul_le_mul_of_nonneg_left ht₁ε hL)
          (mul_le_mul_of_nonneg_left ht₂ε hL)
    _ = 2 * L * ε := by ring

private def unitBump (E : Type*) [NormedAddCommGroup E] :
    ContDiffBump (0 : E) where
  rIn := 1 / 2
  rOut := 1
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Smooth radial cutoff equal to `1` on `‖z‖ ≤ δ / 2` and `0` on `‖z‖ ≥ δ`. -/
def radialCutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (δ : ℝ) (z : E) : ℝ :=
  unitBump E (δ⁻¹ • z)

theorem contDiff_radialCutoff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (δ : ℝ) : ContDiff ℝ ∞ (radialCutoff (E := E) δ) :=
  (unitBump E).contDiff.comp (contDiff_const.smul contDiff_id)

theorem radialCutoff_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (δ : ℝ) (z : E) : 0 ≤ radialCutoff δ z :=
  (unitBump E).nonneg

theorem radialCutoff_le_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (δ : ℝ) (z : E) : radialCutoff δ z ≤ 1 :=
  (unitBump E).le_one

theorem radialCutoff_eq_one_of_norm_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {δ : ℝ} (hδ : 0 < δ) {z : E}
    (hz : ‖z‖ ≤ δ / 2) : radialCutoff δ z = 1 := by
  refine (unitBump E).one_of_mem_closedBall ?_
  rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le]
  change δ⁻¹ * ‖z‖ ≤ 1 / 2
  calc δ⁻¹ * ‖z‖ ≤ δ⁻¹ * (δ / 2) := mul_le_mul_of_nonneg_left hz (inv_pos.mpr hδ).le
    _ = 1 / 2 := by field_simp [hδ.ne']

theorem radialCutoff_eq_zero_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {δ : ℝ} (hδ : 0 < δ) {z : E}
    (hz : δ ≤ ‖z‖) : radialCutoff δ z = 0 := by
  refine (unitBump E).zero_of_le_dist ?_
  rw [dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hδ).le]
  change 1 ≤ δ⁻¹ * ‖z‖
  calc (1 : ℝ) = δ⁻¹ * δ := (inv_mul_cancel₀ hδ.ne').symm
    _ ≤ δ⁻¹ * ‖z‖ := mul_le_mul_of_nonneg_left hz (inv_pos.mpr hδ).le

theorem exists_norm_iteratedFDeriv_radialCutoff_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ) :
    ∃ C > 0, ∀ {δ : ℝ}, 0 < δ → ∀ z : E,
      ‖iteratedFDeriv ℝ m (radialCutoff (E := E) δ) z‖ ≤ C * δ⁻¹ ^ m := by
  obtain ⟨B, hB⟩ := ((unitBump E).contDiff.continuous_iteratedFDeriv (n := m)
    (by simp)).norm.bddAbove_range_of_hasCompactSupport
    ((unitBump E).hasCompactSupport.iteratedFDeriv m).norm
  refine ⟨max B 1, by positivity, fun {δ} hδ z ↦ ?_⟩
  have heq : radialCutoff (E := E) δ = fun w ↦ unitBump E (δ⁻¹ • w) := rfl
  have hcd : ContDiff ℝ (m : WithTop ℕ∞) (unitBump E) :=
    (unitBump E).contDiff.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [heq, iteratedFDeriv_comp_const_smul δ⁻¹ hcd, norm_smul, norm_pow,
    Real.norm_of_nonneg (inv_pos.mpr hδ).le]
  calc δ⁻¹ ^ m * ‖iteratedFDeriv ℝ m (unitBump E) (δ⁻¹ • z)‖
      ≤ δ⁻¹ ^ m * max B 1 :=
        mul_le_mul_of_nonneg_left
          ((hB ⟨δ⁻¹ • z, rfl⟩).trans (le_max_left B 1)) (by positivity)
    _ = max B 1 * δ⁻¹ ^ m := mul_comm _ _

/-! ### Single-Particle Coulomb Potential and Higher-Order Derivatives -/

private lemma exists_norm_iteratedFDeriv_inv_norm_le (m : ℕ) :
    ∃ C > 0, ∀ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 →
      ‖iteratedFDeriv ℝ m (fun u : EuclideanSpace ℝ (Fin 3) ↦ ‖u‖⁻¹) v‖ ≤
        C * ‖v‖⁻¹ ^ (m + 1) := by
  let f : EuclideanSpace ℝ (Fin 3) → ℝ := fun u ↦ ‖u‖⁻¹
  have hf_smooth : ContDiffOn ℝ ∞ f ({0}ᶜ) :=
    (contDiffOn_id.norm ℝ fun u hu ↦ hu).inv fun u hu ↦ norm_ne_zero_iff.mpr hu
  have hsph : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ⊆ ({0}ᶜ) := fun u hu ↦ by
    simp only [mem_compl_iff, mem_singleton_iff]; exact fun h ↦ by simp [h] at hu
  have hcont : ContinuousOn (fun u ↦ ‖iteratedFDeriv ℝ m f u‖)
      (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ((hf_smooth.continuousOn_iteratedFDerivWithin (by simp)
        isOpen_compl_singleton.uniqueDiffOn).mono hsph).congr
      (fun u hu ↦
        (iteratedFDerivWithin_of_isOpen m isOpen_compl_singleton (hsph hu)).symm) |>.norm
  obtain ⟨B, hB⟩ :=
    (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).exists_bound_of_continuousOn hcont
  refine ⟨max B 1, by positivity, fun v hv ↦ ?_⟩
  set r : ℝ := ‖v‖
  have hr : 0 < r := norm_pos_iff.mpr hv
  set u : EuclideanSpace ℝ (Fin 3) := r⁻¹ • v
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le, inv_mul_cancel₀ hr.ne']
  have hu_mem : u ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp [hu_norm]
  have hu_ne : u ≠ 0 := hsph hu_mem
  have hru : r • u = v := smul_inv_smul₀ hr.ne' v
  -- Smooth global proxy `g` agreeing with `f` near both `u` and `v`
  set ρ : ℝ := min 1 r / 2
  have hρ : 0 < ρ := by positivity
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ (1 - radialCutoff ρ w) * f w
  have hg_cd : ContDiff ℝ (m : WithTop ℕ∞) g := by
    rw [contDiff_iff_contDiffAt]
    intro w
    by_cases hw : ‖w‖ < ρ / 2
    · have h0 : EventuallyEq (𝓝 w) g 0 := by
        filter_upwards [isOpen_ball.mem_nhds
          (show w ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (ρ / 2) by simpa)] with y hy
        simp [g, radialCutoff_eq_one_of_norm_le hρ (mem_ball_zero_iff.mp hy).le]
      exact contDiffAt_const.congr_of_eventuallyEq h0
    · push Not at hw
      have hw_ne : w ≠ 0 := by intro h; simp [h] at hw; linarith
      exact ((contDiff_const.sub (contDiff_radialCutoff ρ)).contDiffAt.of_le (by simp)).mul
        ((hf_smooth.contDiffAt (isOpen_compl_singleton.mem_nhds hw_ne)).of_le (by simp))
  have hgf_near : ∀ {w : EuclideanSpace ℝ (Fin 3)}, ρ < ‖w‖ →
      EventuallyEq (𝓝 w) g f := fun {w} hw ↦ by
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | ρ < ‖y‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [hopen.mem_nhds hw] with y hy
    simp [g, radialCutoff_eq_zero_of_norm_ge hρ hy.le]
  have hρ_v : ρ < ‖v‖ := by change ρ < r; dsimp [ρ]; linarith [min_le_right 1 r]
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))
  have hcomp_eq : EventuallyEq (𝓝 u) (fun w ↦ g (L w)) (fun w ↦ r⁻¹ * f w) := by
    have hL_cont : ContinuousAt L u := L.continuous.continuousAt
    have hmem : L ⁻¹' {y : EuclideanSpace ℝ (Fin 3) | ρ < ‖y‖} ∈ 𝓝 u :=
      hL_cont.preimage_mem_nhds ((isOpen_lt continuous_const continuous_norm).mem_nhds
        (by simpa [L, hru] using hρ_v))
    filter_upwards [hmem] with w hw
    have hgw : g (L w) = f (L w) := by
      simp [g, radialCutoff_eq_zero_of_norm_ge hρ (le_of_lt hw)]
    rw [hgw]
    simp only [f, L, FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply,
      norm_smul, Real.norm_of_nonneg hr.le, mul_inv]
  have hiter_eq :
      iteratedFDeriv ℝ m (fun w ↦ g (L w)) u = r⁻¹ • iteratedFDeriv ℝ m f u := by
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hcomp_eq m).eq_of_nhds]
    change iteratedFDeriv ℝ m (r⁻¹ • f) u = r⁻¹ • iteratedFDeriv ℝ m f u
    exact iteratedFDeriv_const_smul_apply (R := ℝ) ((hf_smooth.contDiffAt
      (isOpen_compl_singleton.mem_nhds hu_ne)).of_le (WithTop.coe_le_coe.mpr le_top))
  have hchain : iteratedFDeriv ℝ m (fun w ↦ g (L w)) u =
      (iteratedFDeriv ℝ m g (L u)).compContinuousLinearMap (fun _ ↦ L) :=
    L.iteratedFDeriv_comp_right hg_cd u le_rfl
  have hLu : L u = v := by simp [L, hru]
  rw [hLu, (Filter.EventuallyEq.iteratedFDeriv ℝ (hgf_near hρ_v) m).eq_of_nhds] at hchain
  have hscale : (iteratedFDeriv ℝ m f v).compContinuousLinearMap (fun _ ↦ L) =
      r ^ m • iteratedFDeriv ℝ m f v := by
    ext w
    simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply,
      ContinuousMultilinearMap.map_smul_univ]
  rw [hscale] at hchain
  have hmain : iteratedFDeriv ℝ m f v = r⁻¹ ^ (m + 1) • iteratedFDeriv ℝ m f u := by
    have h1 : r ^ m • iteratedFDeriv ℝ m f v = r⁻¹ • iteratedFDeriv ℝ m f u :=
      hchain.symm.trans hiter_eq
    have hrm : r ^ m ≠ 0 := pow_ne_zero m hr.ne'
    calc iteratedFDeriv ℝ m f v
        = (r ^ m)⁻¹ • (r ^ m • iteratedFDeriv ℝ m f v) := (inv_smul_smul₀ hrm _).symm
      _ = (r ^ m)⁻¹ • (r⁻¹ • iteratedFDeriv ℝ m f u) := by rw [h1]
      _ = r⁻¹ ^ (m + 1) • iteratedFDeriv ℝ m f u := by
          rw [smul_smul, ← inv_pow, ← pow_succ]
  rw [hmain, norm_smul, norm_pow, Real.norm_of_nonneg (inv_pos.mpr hr).le]
  have hBu : ‖iteratedFDeriv ℝ m f u‖ ≤ B := by
    simpa [Real.norm_of_nonneg (norm_nonneg _)] using hB u hu_mem
  calc r⁻¹ ^ (m + 1) * ‖iteratedFDeriv ℝ m f u‖
      ≤ r⁻¹ ^ (m + 1) * max B 1 :=
        mul_le_mul_of_nonneg_left (hBu.trans (le_max_left B 1)) (by positivity)
    _ = max B 1 * r⁻¹ ^ (m + 1) := mul_comm _ _

/-- The part of the multi-center Coulomb potential involving particle `i`. -/
def particlePotential {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (i : Fin N) (x : Config N) : ℝ :=
  -∑ l : Fin M, Z l / ‖x i - R l‖ + ∑ k ∈ Finset.univ.erase i, (1 : ℝ) / ‖x i - x k‖

theorem particlePotential_def {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) (i : Fin N) (x : Config N) :
    particlePotential R Z i x =
      -∑ l : Fin M, Z l / ‖x i - R l‖ +
        ∑ k ∈ Finset.univ.erase i, (1 : ℝ) / ‖x i - x k‖ := by
  rw [particlePotential]

theorem coulombPotential_eq_without_add_particle {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N) (x : Config N) :
    coulombPotential R Z x = coulombPotentialWithout R Z i x + particlePotential R Z i x := by
  rw [coulombPotential_eq_without_add R Z i x, particlePotential_def]; ring

/-- Embedding of a single-particle displacement `h ∈ ℝ³` into the `i`-th slot of `Config N`. -/
def particleEmbed {N : ℕ} (i : Fin N) (h : EuclideanSpace ℝ (Fin 3)) : Config N :=
  updateParticle 0 i h

theorem particleEmbed_def {N : ℕ} (i : Fin N) (h : EuclideanSpace ℝ (Fin 3)) :
    particleEmbed i h = updateParticle 0 i h := by rw [particleEmbed]

@[simp]
theorem particleEmbed_apply_self {N : ℕ} (i : Fin N) (h : EuclideanSpace ℝ (Fin 3)) :
    particleEmbed i h i = h := by
  rw [particleEmbed_def, updateParticle_self]

@[simp]
theorem particleEmbed_apply_ne {N : ℕ} {i j : Fin N} (hij : j ≠ i)
    (h : EuclideanSpace ℝ (Fin 3)) : particleEmbed i h j = 0 := by
  rw [particleEmbed_def, updateParticle_of_ne 0 hij]; rfl

@[simp]
theorem particleEmbed_zero {N : ℕ} (i : Fin N) : particleEmbed i 0 = 0 := by
  ext j a; by_cases hj : j = i <;> simp [hj]

@[simp]
theorem particleEmbed_add {N : ℕ} (i : Fin N) (h₁ h₂ : EuclideanSpace ℝ (Fin 3)) :
    particleEmbed i (h₁ + h₂) = particleEmbed i h₁ + particleEmbed i h₂ := by
  ext j a; by_cases hj : j = i <;> simp [hj]

@[simp]
theorem particleEmbed_smul {N : ℕ} (i : Fin N) (c : ℝ) (h : EuclideanSpace ℝ (Fin 3)) :
    particleEmbed i (c • h) = c • particleEmbed i h := by
  ext j a; by_cases hj : j = i <;> simp [hj]

/-- Unit coordinate vector in `Config N` along coordinate `a : Fin 3` of particle `i`. -/
def dirVec {N : ℕ} (i : Fin N) (a : Fin 3) : Config N :=
  particleEmbed i (EuclideanSpace.single a 1)

theorem dirVec_def {N : ℕ} (i : Fin N) (a : Fin 3) :
    dirVec i a = particleEmbed i (EuclideanSpace.single a 1) := by
  rw [dirVec]

theorem add_particleEmbed_eq_updateParticle {N : ℕ} (i : Fin N) (x : Config N)
    (h : EuclideanSpace ℝ (Fin 3)) :
    x + particleEmbed i h = updateParticle x i (x i + h) := by
  ext j a
  by_cases hj : j = i
  · subst hj; simp [particleEmbed]
  · simp [particleEmbed, hj]

@[simp]
theorem norm_particleEmbed {N : ℕ} (i : Fin N) (h : EuclideanSpace ℝ (Fin 3)) :
    ‖particleEmbed i h‖ = ‖h‖ := by
  have hsq : ‖particleEmbed i h‖ ^ 2 = ‖h‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single i]
    · simp [particleEmbed]
    · intro j _ hji; simp [particleEmbed, hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  nlinarith [norm_nonneg (particleEmbed i h), norm_nonneg h]

@[simp]
theorem norm_dirVec {N : ℕ} (i : Fin N) (a : Fin 3) : ‖dirVec i a‖ = 1 := by
  rw [dirVec, norm_particleEmbed]
  have hsq : ‖EuclideanSpace.single a (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single a]
    · simp
    · intro b _ hba; simp [EuclideanSpace.single, hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  nlinarith [norm_nonneg (EuclideanSpace.single a (1 : ℝ))]

private lemma particleDist_le_add_nuclear {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (i : Fin N) (l : Fin M) (y : Config N) (h : EuclideanSpace ℝ (Fin 3)) :
    particleDist R i (y + particleEmbed i h) ≤ ‖y i + h - R l‖ := by
  have hle := particleDist_le_nuclear R i l (y + particleEmbed i h)
  rwa [show (y + particleEmbed i h) i = y i + h by
    rw [add_particleEmbed_eq_updateParticle, updateParticle_self]] at hle

private lemma particleDist_le_add_pair {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    {i k : Fin N} (hki : k ≠ i) (y : Config N) (h : EuclideanSpace ℝ (Fin 3)) :
    particleDist R i (y + particleEmbed i h) ≤ ‖y i + h - y k‖ := by
  have hle := particleDist_le_pair R hki (y + particleEmbed i h)
  rwa [show (y + particleEmbed i h) i = y i + h by
      rw [add_particleEmbed_eq_updateParticle, updateParticle_self],
    show (y + particleEmbed i h) k = y k by
      rw [add_particleEmbed_eq_updateParticle, updateParticle_of_ne y hki]] at hle

/-- Arbitrary-order derivative bound for `u ↦ particlePotential R Z i (y + particleEmbed i u)`
in terms of `particleDist R i (y + particleEmbed i h)`. -/
theorem exists_norm_iteratedFDeriv_particlePotential_le {N M : ℕ}
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (i : Fin N) (m : ℕ) :
    ∃ C > 0, ∀ (y : Config N) (h : EuclideanSpace ℝ (Fin 3)),
      0 < particleDist R i (y + particleEmbed i h) →
      ContDiffAt ℝ m (fun u : EuclideanSpace ℝ (Fin 3) ↦
        particlePotential R Z i (y + particleEmbed i u)) h ∧
      ‖iteratedFDeriv ℝ m (fun u : EuclideanSpace ℝ (Fin 3) ↦
        particlePotential R Z i (y + particleEmbed i u)) h‖ ≤
        C * (particleDist R i (y + particleEmbed i h))⁻¹ ^ (m + 1) := by
  obtain ⟨C₀, hC₀, hinv⟩ := exists_norm_iteratedFDeriv_inv_norm_le m
  set W₀ : ℝ := (∑ l : Fin M, |Z l|) + (N : ℝ) + 1
  refine ⟨C₀ * W₀, by positivity, fun y h hpos ↦ ?_⟩
  set r : ℝ := particleDist R i (y + particleEmbed i h)
  have hne_nuc : ∀ l : Fin M, y i + h - R l ≠ 0 := fun l heq ↦ by
    have := particleDist_le_add_nuclear R i l y h; rw [heq, norm_zero] at this; linarith
  have hne_pair : ∀ k ∈ Finset.univ.erase i, y i + h - y k ≠ 0 := fun k hk heq ↦ by
    have := particleDist_le_add_pair R (Finset.ne_of_mem_erase hk) y h
    rw [heq, norm_zero] at this; linarith
  have hshift_norm : ∀ (c : EuclideanSpace ℝ (Fin 3)) (a : ℝ),
      y i + h - c ≠ 0 → r ≤ ‖y i + h - c‖ →
      ContDiffAt ℝ m (fun u : EuclideanSpace ℝ (Fin 3) ↦ a / ‖y i + u - c‖) h ∧
      ‖iteratedFDeriv ℝ m (fun u : EuclideanSpace ℝ (Fin 3) ↦
          a / ‖y i + u - c‖) h‖ ≤
        |a| * (C₀ * r⁻¹ ^ (m + 1)) := fun c a hne hle ↦ by
    have hfun : (fun u : EuclideanSpace ℝ (Fin 3) ↦ a / ‖y i + u - c‖) =
        a • (fun u : EuclideanSpace ℝ (Fin 3) ↦
          (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖⁻¹) (u + (y i - c))) := by
      ext u
      rw [show y i + u - c = u + (y i - c) by abel, div_eq_mul_inv, Pi.smul_apply, smul_eq_mul]
    have hne' : h + (y i - c) ≠ 0 := by rwa [show h + (y i - c) = y i + h - c by abel]
    have hle' : r ≤ ‖h + (y i - c)‖ := by rwa [show h + (y i - c) = y i + h - c by abel]
    have hcd_inv :
        ContDiffAt ℝ (m : WithTop ℕ∞) (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖⁻¹)
          (h + (y i - c)) :=
      ((contDiffAt_id.norm ℝ hne').inv (norm_ne_zero_iff.mpr hne')).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hcd_add : ContDiffAt ℝ (m : WithTop ℕ∞)
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ u + (y i - c)) h :=
      contDiffAt_id.add contDiffAt_const
    have hcd_shift : ContDiffAt ℝ (m : WithTop ℕ∞)
        (fun u : EuclideanSpace ℝ (Fin 3) ↦ (fun w ↦ ‖w‖⁻¹) (u + (y i - c))) h :=
      ContDiffAt.comp (g := fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖⁻¹) h hcd_inv hcd_add
    refine ⟨hfun ▸ hcd_shift.const_smul a, ?_⟩
    rw [hfun, iteratedFDeriv_const_smul_apply (R := ℝ) hcd_shift,
      iteratedFDeriv_comp_add_right (f := fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖⁻¹),
      norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((hinv _ hne').trans ?_) (abs_nonneg a)
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) (inv_anti₀ hpos hle') _) hC₀.le
  have heq : (fun u : EuclideanSpace ℝ (Fin 3) ↦
      particlePotential R Z i (y + particleEmbed i u)) =
      (fun u ↦ -(∑ l : Fin M, Z l / ‖y i + u - R l‖)) +
        (fun u ↦ ∑ k ∈ Finset.univ.erase i, (1 : ℝ) / ‖y i + u - y k‖) := by
    ext u
    simp only [particlePotential, add_particleEmbed_eq_updateParticle, updateParticle_self,
      Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun k hk ↦ by
      rw [updateParticle_of_ne y (Finset.ne_of_mem_erase hk)]
  rw [heq]
  have hcd_nuc : ∀ l ∈ (Finset.univ : Finset (Fin M)),
      ContDiffAt ℝ m (fun u : EuclideanSpace ℝ (Fin 3) ↦ Z l / ‖y i + u - R l‖) h :=
    fun l _ ↦
      (hshift_norm (R l) (Z l) (hne_nuc l) (particleDist_le_add_nuclear R i l y h)).1
  have hcd_pair : ∀ k ∈ Finset.univ.erase i,
      ContDiffAt ℝ m (fun u : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) / ‖y i + u - y k‖) h :=
    fun k hk ↦ (hshift_norm (y k) 1 (hne_pair k hk)
      (particleDist_le_add_pair R (Finset.ne_of_mem_erase hk) y h)).1
  refine ⟨(ContDiffAt.sum hcd_nuc).neg.add (ContDiffAt.sum hcd_pair), ?_⟩
  rw [iteratedFDeriv_add_apply (ContDiffAt.sum hcd_nuc).neg (ContDiffAt.sum hcd_pair),
    show (fun u ↦ -∑ l : Fin M, Z l / ‖y i + u - R l‖) =
        -(fun u ↦ ∑ l, Z l / ‖y i + u - R l‖) from rfl,
    iteratedFDeriv_neg_apply, iteratedFDeriv_fun_sum_apply hcd_nuc,
    iteratedFDeriv_fun_sum_apply hcd_pair]
  have h1 : ‖∑ l : Fin M, iteratedFDeriv ℝ m
      (fun u : EuclideanSpace ℝ (Fin 3) ↦ Z l / ‖y i + u - R l‖) h‖ ≤
      (∑ l : Fin M, |Z l|) * (C₀ * r⁻¹ ^ (m + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun l _ ↦
      (hshift_norm (R l) (Z l) (hne_nuc l) (particleDist_le_add_nuclear R i l y h)).2
  have h2 : ‖∑ k ∈ Finset.univ.erase i, iteratedFDeriv ℝ m
      (fun u : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) / ‖y i + u - y k‖) h‖ ≤
      (N : ℝ) * (C₀ * r⁻¹ ^ (m + 1)) := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ k ∈ Finset.univ.erase i,
          ‖iteratedFDeriv ℝ m (fun u ↦ (1 : ℝ) / ‖y i + u - y k‖) h‖
        ≤ ∑ _k ∈ Finset.univ.erase i, (C₀ * r⁻¹ ^ (m + 1)) :=
          Finset.sum_le_sum fun k hk ↦ by
            simpa using (hshift_norm (y k) 1 (hne_pair k hk)
              (particleDist_le_add_pair R (Finset.ne_of_mem_erase hk) y h)).2
      _ = ((Finset.univ.erase i).card : ℝ) * (C₀ * r⁻¹ ^ (m + 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * (C₀ * r⁻¹ ^ (m + 1)) := by
          gcongr
          exact_mod_cast (Finset.card_le_univ (Finset.univ.erase i)).trans_eq (Fintype.card_fin N)
  calc ‖-(∑ l : Fin M, iteratedFDeriv ℝ m (fun u ↦ Z l / ‖y i + u - R l‖) h) +
        ∑ k ∈ Finset.univ.erase i,
          iteratedFDeriv ℝ m (fun u ↦ (1 : ℝ) / ‖y i + u - y k‖) h‖
      ≤ (∑ l : Fin M, |Z l|) * (C₀ * r⁻¹ ^ (m + 1)) +
          (N : ℝ) * (C₀ * r⁻¹ ^ (m + 1)) := by
        refine (norm_add_le _ _).trans ?_; rw [norm_neg]; exact add_le_add h1 h2
    _ ≤ C₀ * W₀ * r⁻¹ ^ (m + 1) := by
        have hnn : 0 ≤ C₀ * r⁻¹ ^ (m + 1) := by positivity
        dsimp [W₀]; nlinarith

/-! ### Far Yukawa Kernel Smoothness, Shifted Derivative Bounds, and First Moment -/

private lemma rpow_neg_half_mul_exp_neg_le (m : ℕ) {t a : ℝ} (ht : 0 < t) (ha : 0 < a) :
    t ^ (-(m : ℝ) / 2) * Real.exp (-a / t) ≤
      ((Nat.factorial m : ℝ) + 1) * a ^ (-(m : ℝ) / 2) := by
  have hfac := pow_div_factorial_le_exp (a / t) (by positivity) m
  have hexp : Real.exp (-a / t) ≤ (Nat.factorial m : ℝ) * (a / t)⁻¹ ^ m := by
    rw [show -a / t = -(a / t) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' (exp_pos _)]
    have h1 : (a / t)⁻¹ ^ m * (a / t) ^ m = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ (div_pos ha ht).ne', one_pow]
    have h2 : (a / t) ^ m ≤ Real.exp (a / t) * (Nat.factorial m : ℝ) := by
      rwa [div_le_iff₀ (by positivity)] at hfac
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (a / t)⁻¹ ^ m)
    linarith
  have h1 : Real.exp (-a / t) ≤ ((Nat.factorial m : ℝ) + 1) * (t / a) ^ ((m : ℝ) / 2) := by
    by_cases hta : t / a ≤ 1
    · have hpow : (t / a) ^ m ≤ (t / a) ^ ((m : ℝ) / 2) := by
        rw [← rpow_natCast (t / a) m]
        exact rpow_le_rpow_of_exponent_ge (div_pos ht ha) hta
          (by linarith [Nat.cast_nonneg (α := ℝ) m])
      calc Real.exp (-a / t)
          ≤ (Nat.factorial m : ℝ) * (t / a) ^ m := by simpa [inv_div] using hexp
        _ ≤ ((Nat.factorial m : ℝ) + 1) * (t / a) ^ ((m : ℝ) / 2) := by gcongr; linarith
    · push Not at hta
      have hge1 : 1 ≤ (t / a) ^ ((m : ℝ) / 2) := one_le_rpow hta.le (by positivity)
      calc Real.exp (-a / t) ≤ 1 := exp_le_one_iff.mpr (by rw [neg_div]; linarith [div_pos ha ht])
        _ ≤ ((Nat.factorial m : ℝ) + 1) * 1 := by
            linarith [Nat.cast_nonneg (α := ℝ) (Nat.factorial m)]
        _ ≤ ((Nat.factorial m : ℝ) + 1) * (t / a) ^ ((m : ℝ) / 2) := by gcongr
  calc t ^ (-(m : ℝ) / 2) * Real.exp (-a / t)
      ≤ t ^ (-(m : ℝ) / 2) * (((Nat.factorial m : ℝ) + 1) * (t / a) ^ ((m : ℝ) / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((Nat.factorial m : ℝ) + 1) * (t ^ (-(m : ℝ) / 2) * t ^ ((m : ℝ) / 2)) *
          a ^ (-(m : ℝ) / 2) := by
        rw [div_rpow ht.le ha.le, show -(m : ℝ) / 2 = -((m : ℝ) / 2) by ring,
          rpow_neg ha.le, div_eq_mul_inv]; ring
    _ = ((Nat.factorial m : ℝ) + 1) * a ^ (-(m : ℝ) / 2) := by
        rw [← rpow_add ht, show -(m : ℝ) / 2 + (m : ℝ) / 2 = 0 by ring, rpow_zero, mul_one]

private lemma heatKernel_scale_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {t c : ℝ} (ht : 0 < t) (hc : 1 ≤ c) {z w : E} (hzw : ‖z‖ ^ 2 ≤ c * ‖w‖ ^ 2) :
    heatKernel t w ≤ c ^ ((Module.finrank ℝ E : ℝ) / 2) * heatKernel (c * t) z := by
  have hc0 : 0 < c := zero_lt_one.trans_le hc
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  rw [heatKernel_apply, heatKernel_apply]
  have hpref : (4 * π * t) ^ (-d / 2) = c ^ (d / 2) * (4 * π * (c * t)) ^ (-d / 2) := by
    have hfac : 4 * π * (c * t) = c * (4 * π * t) := by ring
    rw [hfac, mul_rpow hc0.le (by positivity), show -d / 2 = -(d / 2) by ring, rpow_neg hc0.le,
      mul_inv_cancel_left₀ (rpow_pos_of_pos hc0 _).ne']
  rw [hpref, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity))
    (by positivity)
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [hzw]

private lemma heatKernel_two_eq_mul_four {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (u : E) :
    heatKernel (2 * t) u = (2 : ℝ) ^ ((Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-‖u‖ ^ 2 / (16 * t)) * heatKernel (4 * t) u := by
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  rw [heatKernel_apply, heatKernel_apply]
  have hpref : (4 * π * (2 * t)) ^ (-d / 2) =
      (2 : ℝ) ^ (d / 2) * (4 * π * (4 * t)) ^ (-d / 2) := by
    have hfac : 4 * π * (4 * t) = 2 * (4 * π * (2 * t)) := by ring
    rw [hfac, mul_rpow zero_le_two (by positivity), show -d / 2 = -(d / 2) by ring,
      rpow_neg zero_le_two, mul_inv_cancel_left₀ (rpow_pos_of_pos zero_lt_two _).ne']
  have hexp : Real.exp (-‖u‖ ^ 2 / (4 * (2 * t))) =
      Real.exp (-‖u‖ ^ 2 / (16 * t)) * Real.exp (-‖u‖ ^ 2 / (4 * (4 * t))) := by
    rw [← Real.exp_add]; congr 1; ring
  change (4 * π * (2 * t)) ^ (-d / 2) * Real.exp (-‖u‖ ^ 2 / (4 * (2 * t))) =
    (2 : ℝ) ^ (d / 2) * Real.exp (-‖u‖ ^ 2 / (16 * t)) *
      ((4 * π * (4 * t)) ^ (-d / 2) * Real.exp (-‖u‖ ^ 2 / (4 * (4 * t))))
  rw [hpref, hexp]; ring

private lemma integrableOn_exp_mul_heatKernel_scale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {z : E}
    (hz : z ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * heatKernel (c * t) z)
      (Ioi 0) volume := by
  have hbase := integrableOn_exp_mul_heatKernel_Ioi (lam := lam / √c) (by positivity) hz
  rw [← integrable_indicator_iff measurableSet_Ioi] at hbase ⊢
  refine (hbase.comp_mul_left' hc.ne').congr (ae_of_all _ fun t ↦ ?_)
  simp only [Set.indicator_apply, mem_Ioi, mul_pos_iff_of_pos_left hc]
  split_ifs with ht
  · have hsq : (lam / √c) ^ 2 * (c * t) = lam ^ 2 * t := by
      rw [div_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne']
    rw [show -(lam / √c) ^ 2 * (c * t) = -((lam / √c) ^ 2 * (c * t)) by ring, hsq, neg_mul]
  · rfl

private lemma integral_exp_mul_heatKernel_scale {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {lam c : ℝ} (hlam : 0 < lam) (hc : 0 < c) {z : E} :
    (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel (c * t) z) =
      c⁻¹ * yukawaKernel (lam / √c) z := by
  rw [yukawaKernel_def]
  have hsub := integral_comp_mul_left_Ioi
    (fun s : ℝ ↦ Real.exp (-(lam / √c) ^ 2 * s) * heatKernel s z) (0 : ℝ) hc
  simp only [mul_zero, smul_eq_mul] at hsub
  rw [← hsub]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  have hsq : (lam / √c) ^ 2 * (c * t) = lam ^ 2 * t := by
    rw [div_pow, Real.sq_sqrt hc.le]; field_simp [hc.ne']
  rw [show -(lam / √c) ^ 2 * (c * t) = -((lam / √c) ^ 2 * (c * t)) by ring, hsq, neg_mul]

private lemma exists_contDiffAt_and_norm_iteratedFDeriv_yukawaKernel_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m : ℕ) :
    ∃ C > 0, ∀ {lam δ : ℝ}, 0 < lam → 0 < δ → ∀ {z : E}, δ / 2 ≤ ‖z‖ →
      ContDiffAt ℝ m (yukawaKernel lam) z ∧
      ‖iteratedFDeriv ℝ m (yukawaKernel lam) z‖ ≤
        C * δ⁻¹ ^ m * yukawaKernel (lam / 2) z := by
  have hdom_k : ∀ k : ℕ, ∃ D > 0, ∀ {t δ : ℝ}, 0 < t → 0 < δ → ∀ {z w : E},
      δ / 2 ≤ ‖z‖ → w ∈ ball z (δ / 4) →
      ‖iteratedFDeriv ℝ k (heatKernel t) w‖ ≤
        D * δ⁻¹ ^ k * heatKernel (16 * t) z := fun k ↦ by
    obtain ⟨Dk, _, hDk⟩ :=
      exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) k
    set d : ℝ := (Module.finrank ℝ E : ℝ)
    set D : ℝ :=
      max Dk 1 * ((Nat.factorial k : ℝ) + 1) * (16 : ℝ) ^ k * (2 : ℝ) ^ (3 * d / 2)
    refine ⟨D, by positivity, fun {t δ} ht hδ {z w} hz hw ↦ ?_⟩
    have hw_dist : ‖w - z‖ < δ / 4 := by simpa [dist_eq_norm] using hw
    have hw_ge_δ : δ / 4 ≤ ‖w‖ := by
      have := norm_sub_norm_le z w; rw [norm_sub_rev] at this; linarith
    have hw_ge_z : ‖z‖ / 2 ≤ ‖w‖ := by
      have := norm_sub_norm_le z w; rw [norm_sub_rev] at this; linarith
    have hsq_w : (δ / 4) ^ 2 ≤ ‖w‖ ^ 2 := by nlinarith [hw_ge_δ, hδ]
    have hexp_w : Real.exp (-‖w‖ ^ 2 / (16 * t)) ≤ Real.exp (-(δ ^ 2 / 256) / t) :=
      exp_le_exp.mpr (by rw [div_le_div_iff₀ (by positivity) ht]; nlinarith [hsq_w, ht])
    have hpow_bd := rpow_neg_half_mul_exp_neg_le k ht (by positivity : 0 < δ ^ 2 / 256)
    have ha_eq : (δ ^ 2 / 256) ^ (-(k : ℝ) / 2) = (16 : ℝ) ^ k * δ⁻¹ ^ k := by
      rw [show δ ^ 2 / 256 = (δ / 16) ^ 2 by ring, ← rpow_natCast (δ / 16) 2,
        ← rpow_mul (by positivity), Nat.cast_ofNat,
        show (2 : ℝ) * (-(k : ℝ) / 2) = -(k : ℝ) by ring,
        rpow_neg (by positivity), rpow_natCast, div_pow, inv_div, inv_pow, div_eq_mul_inv]
    have h4to16 : heatKernel (4 * t) w ≤ (4 : ℝ) ^ (d / 2) * heatKernel (16 * t) z := by
      have hzw : ‖z‖ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith [hw_ge_z, norm_nonneg z]
      simpa [show (4 : ℝ) * (4 * t) = 16 * t by ring] using
        heatKernel_scale_le (by positivity : 0 < 4 * t) (by norm_num : (1 : ℝ) ≤ 4) hzw
    have h2pow : (2 : ℝ) ^ (d / 2) * (4 : ℝ) ^ (d / 2) = (2 : ℝ) ^ (3 * d / 2) := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℝ) by norm_num, ← rpow_mul zero_le_two,
        ← rpow_add zero_lt_two]; congr 1; ring
    have hstep : t ^ (-(k : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (16 * t)) ≤
        ((Nat.factorial k : ℝ) + 1) * (16 : ℝ) ^ k * δ⁻¹ ^ k :=
      (mul_le_mul_of_nonneg_left hexp_w (by positivity)).trans
        (hpow_bd.trans_eq (by rw [ha_eq]; ring))
    calc ‖iteratedFDeriv ℝ k (heatKernel t) w‖
        ≤ max Dk 1 * t ^ (-(k : ℝ) / 2) * heatKernel (2 * t) w :=
          (hDk t ht w).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left Dk 1) (by positivity))
            (heatKernel_pos (by positivity) w).le)
      _ = max Dk 1 * (2 : ℝ) ^ (d / 2) *
            (t ^ (-(k : ℝ) / 2) * Real.exp (-‖w‖ ^ 2 / (16 * t))) * heatKernel (4 * t) w := by
          rw [heatKernel_two_eq_mul_four ht w]; ring
      _ ≤ max Dk 1 * (2 : ℝ) ^ (d / 2) *
            (((Nat.factorial k : ℝ) + 1) * (16 : ℝ) ^ k * δ⁻¹ ^ k) *
            ((4 : ℝ) ^ (d / 2) * heatKernel (16 * t) z) :=
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hstep (by positivity))
            (heatKernel_pos (by positivity) w).le).trans
          (mul_le_mul_of_nonneg_left h4to16 (by positivity))
      _ = D * δ⁻¹ ^ k * heatKernel (16 * t) z := by dsimp [D]; rw [← h2pow]; ring
  have hmeas_it : ∀ (lam : ℝ) (j : ℕ) (u : E), AEStronglyMeasurable
      (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • iteratedFDeriv ℝ j (heatKernel t) u)
      (volume.restrict (Ioi 0)) := fun lam j u ↦ by
    have hcont_t : ContinuousOn
        (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • iteratedFDeriv ℝ j (heatKernel t) u)
        (Ioi 0) := by
      refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.smul ?_
      have hscale : ∀ t ∈ Ioi (0 : ℝ), iteratedFDeriv ℝ j (heatKernel t) u =
          (t ^ (-(Module.finrank ℝ E : ℝ) / 2 - (j : ℝ) / 2)) •
            iteratedFDeriv ℝ j (heatKernel 1) ((√t)⁻¹ • u) := fun t ht ↦ by
        have hK : heatKernel t = t ^ (-(Module.finrank ℝ E : ℝ) / 2) •
            (fun v : E ↦ heatKernel 1 ((√t)⁻¹ • v)) := by
          ext v
          simp only [heatKernel_apply, mul_one, norm_smul, Real.norm_of_nonneg
            (inv_pos.mpr (Real.sqrt_pos.mpr ht)).le, mul_pow, inv_pow, Real.sq_sqrt ht.le,
            Pi.smul_apply, smul_eq_mul]
          rw [show 4 * π * t = (4 * π) * t by ring, mul_rpow (by positivity) ht.le]; ring_nf
        have hcd1 : ContDiff ℝ (j : WithTop ℕ∞) (heatKernel (E := E) 1) :=
          (contDiff_heatKernel (E := E) 1).of_le (WithTop.coe_le_coe.mpr le_top)
        have hcd_comp : ContDiffAt ℝ (j : WithTop ℕ∞)
            (fun v : E ↦ heatKernel 1 ((√t)⁻¹ • v)) u :=
          (hcd1.comp (contDiff_const.smul contDiff_id)).contDiffAt
        rw [hK, iteratedFDeriv_const_smul_apply hcd_comp,
          iteratedFDeriv_comp_const_smul (√t)⁻¹ hcd1, smul_smul]
        congr 1
        rw [← rpow_natCast (√t)⁻¹ j, inv_rpow (Real.sqrt_nonneg t),
          Real.sqrt_eq_rpow, ← rpow_mul ht.le, ← rpow_neg ht.le, ← rpow_add ht]
        congr 1; ring
      refine ContinuousOn.congr ?_ hscale
      exact (continuousOn_id.rpow_const fun t (ht : t ∈ Ioi (0 : ℝ)) ↦ Or.inl ht.ne').smul
        (((contDiff_heatKernel (E := E) 1).continuous_iteratedFDeriv (n := j)
            (by simp)).continuousOn.comp
          ((Real.continuous_sqrt.continuousOn.inv₀ fun t (ht : t ∈ Ioi (0 : ℝ)) ↦
            (Real.sqrt_pos.mpr ht).ne').smul continuousOn_const) (mapsTo_univ _ _))
    exact hcont_t.aestronglyMeasurable measurableSet_Ioi
  have hiter : ∀ k : ℕ, ∀ {lam δ : ℝ}, 0 < lam → 0 < δ → ∀ {z : E},
      δ / 2 ≤ ‖z‖ →
      ContDiffOn ℝ k (yukawaKernel lam) (ball z (δ / 4)) ∧
      ∀ w ∈ ball z (δ / 4), iteratedFDeriv ℝ k (yukawaKernel lam) w =
        ∫ t in Ioi (0 : ℝ),
          Real.exp (-lam ^ 2 * t) • iteratedFDeriv ℝ k (heatKernel t) w := by
    intro k
    induction k with
    | zero =>
      intro lam δ hlam hδ z hz
      obtain ⟨D₀, _, hbd₀⟩ := hdom_k 0
      have hz_ne : z ≠ 0 := by intro h; simp [h] at hz; linarith
      have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) *
          (D₀ * δ⁻¹ ^ 0 * heatKernel (16 * t) z)) (Ioi 0) volume :=
        ((integrableOn_exp_mul_heatKernel_scale hlam (by norm_num : (0 : ℝ) < 16) hz_ne).const_mul
          (D₀ * δ⁻¹ ^ 0)).congr (ae_of_all _ fun _ ↦ by ring)
      have hcont : ContinuousOn (yukawaKernel lam) (ball z (δ / 4)) := fun w hw ↦ by
        have heq : yukawaKernel (E := E) lam = fun u ↦ ∫ t in Ioi (0 : ℝ),
            Real.exp (-lam ^ 2 * t) * heatKernel t u := funext fun u ↦ yukawaKernel_def lam u
        rw [heq]
        refine (continuousAt_of_dominated
          (F := fun u t ↦ Real.exp (-lam ^ 2 * t) * heatKernel t u)
          (bound := fun t ↦
            Real.exp (-lam ^ 2 * t) * (D₀ * δ⁻¹ ^ 0 * heatKernel (16 * t) z))
          ?_ ?_ hint ?_).continuousWithinAt
        · filter_upwards [isOpen_ball.mem_nhds hw] with u _
          have hc :
              ContinuousOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) * heatKernel t u) (Ioi 0) := by
            refine (continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
            simp_rw [heatKernel_apply (E := E)]
            exact ((continuousOn_const.mul continuousOn_id).rpow_const
              fun s (hs : s ∈ Ioi (0 : ℝ)) ↦
              Or.inl (mul_pos (mul_pos (by norm_num) pi_pos) hs).ne').mul
              (continuous_exp.comp_continuousOn (continuousOn_const.div
                (continuousOn_const.mul continuousOn_id)
                fun s (hs : s ∈ Ioi (0 : ℝ)) ↦ (mul_pos (by norm_num) hs).ne'))
          exact hc.aestronglyMeasurable measurableSet_Ioi
        · filter_upwards [isOpen_ball.mem_nhds hw] with u hu
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le (heatKernel_pos ht u).le)]
          have h0 := hbd₀ ht hδ hz hu
          rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (heatKernel_pos ht u).le] at h0
          exact mul_le_mul_of_nonneg_left h0 (exp_pos _).le
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          exact ((contDiff_heatKernel (E := E) (k := ⊤) t).continuous).continuousAt.const_mul _
      refine ⟨contDiffOn_zero.mpr hcont, fun w _ ↦ ?_⟩
      let L₀ := (continuousMultilinearCurryFin0 ℝ E ℝ).symm.toContinuousLinearEquiv
      have hcurry : ∀ t : ℝ, Real.exp (-lam ^ 2 * t) • iteratedFDeriv ℝ 0 (heatKernel t) w =
          L₀ (Real.exp (-lam ^ 2 * t) * heatKernel t w) :=
        fun t ↦ by ext u; simp [L₀, iteratedFDeriv_zero_apply]
      simp_rw [hcurry]
      rw [L₀.integral_comp_comm]
      ext v; simp [L₀, yukawaKernel_def]
    | succ k ih =>
      intro lam δ hlam hδ z hz
      obtain ⟨hcd_k, hiter_k⟩ := ih hlam hδ hz
      obtain ⟨D_succ, _, hbd_succ⟩ := hdom_k (k + 1)
      obtain ⟨D_k, _, hbd_k⟩ := hdom_k k
      have hz_ne : z ≠ 0 := by intro h; simp [h] at hz; linarith
      have hint_succ : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) *
          (D_succ * δ⁻¹ ^ (k + 1) * heatKernel (16 * t) z)) (Ioi 0) volume :=
        ((integrableOn_exp_mul_heatKernel_scale hlam (by norm_num : (0 : ℝ) < 16) hz_ne).const_mul
          (D_succ * δ⁻¹ ^ (k + 1))).congr (ae_of_all _ fun _ ↦ by ring)
      have hint_k : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) *
          (D_k * δ⁻¹ ^ k * heatKernel (16 * t) z)) (Ioi 0) volume :=
        ((integrableOn_exp_mul_heatKernel_scale hlam (by norm_num : (0 : ℝ) < 16) hz_ne).const_mul
          (D_k * δ⁻¹ ^ k)).congr (ae_of_all _ fun _ ↦ by ring)
      let L_k := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ E) ℝ)
        |>.toContinuousLinearEquiv
      have hcurry : ∀ (t : ℝ) (u : E), fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) u =
          L_k (iteratedFDeriv ℝ (k + 1) (heatKernel t) u) := fun t u ↦ by
        ext v w; simp [L_k, iteratedFDeriv_succ_apply_left]
      have hhasFDeriv : ∀ w ∈ ball z (δ / 4),
          HasFDerivAt (iteratedFDeriv ℝ k (yukawaKernel lam))
            (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
              fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) w) w := fun w hw ↦ by
        have heq_nhds : EventuallyEq (𝓝 w) (iteratedFDeriv ℝ k (yukawaKernel lam))
            (fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
              iteratedFDeriv ℝ k (heatKernel t) u) := by
          filter_upwards [isOpen_ball.mem_nhds hw] with u hu; exact hiter_k u hu
        rw [heq_nhds.hasFDerivAt_iff]
        have hF'_meas : AEStronglyMeasurable (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) •
              fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) w)
            (volume.restrict (Ioi 0)) := by
          simp_rw [hcurry _ w, ← map_smul]
          exact L_k.continuous.comp_aestronglyMeasurable (hmeas_it lam (k + 1) w)
        have hF_int : Integrable (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) •
            iteratedFDeriv ℝ k (heatKernel t) w) (volume.restrict (Ioi 0)) := by
          refine hint_k.mono' (hmeas_it lam k w) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hbd_k ht hδ hz hw) (exp_pos _).le
        exact hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hw)
          (F' := fun u t ↦
            Real.exp (-lam ^ 2 * t) • fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) u)
          (Eventually.of_forall fun u ↦ hmeas_it lam k u) hF_int hF'_meas
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
            rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, norm_fderiv_iteratedFDeriv]
            exact mul_le_mul_of_nonneg_left (hbd_succ ht hδ hz hu) (exp_pos _).le)
          hint_succ
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
            exact (((contDiff_heatKernel (E := E) t).differentiable_iteratedFDeriv (m := k)
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) u).hasFDerivAt.const_smul
              (Real.exp (-lam ^ 2 * t)))
      have hiter_succ : ∀ w ∈ ball z (δ / 4), iteratedFDeriv ℝ (k + 1) (yukawaKernel lam) w =
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
            iteratedFDeriv ℝ (k + 1) (heatKernel t) w := fun w hw ↦ by
        have hint_it : Integrable (fun t : ℝ ↦
              Real.exp (-lam ^ 2 * t) • iteratedFDeriv ℝ (k + 1) (heatKernel t) w)
            (volume.restrict (Ioi 0)) := by
          refine hint_succ.mono' (hmeas_it lam (k + 1) w) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hbd_succ ht hδ hz hw) (exp_pos _).le
        ext v
        set ev : (E [×k]→L[ℝ] ℝ) →L[ℝ] ℝ :=
          ContinuousMultilinearMap.apply ℝ _ ℝ (Fin.tail v)
        have hev_norm : ‖ev‖ ≤ ∏ i : Fin k, ‖Fin.tail v i‖ :=
          ContinuousLinearMap.opNorm_le_bound _ (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
            fun M ↦ (M.le_opNorm (Fin.tail v)).trans_eq (mul_comm _ _)
        set P : ℝ := ∏ i : Fin k, ‖Fin.tail v i‖
        have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ ↦ norm_nonneg _
        have hLHS : HasFDerivAt (fun u ↦ (iteratedFDeriv ℝ k (yukawaKernel lam) u) (Fin.tail v))
            (ev.comp (fderiv ℝ (iteratedFDeriv ℝ k (yukawaKernel lam)) w)) w :=
          ev.hasFDerivAt.comp w (hhasFDeriv w hw).differentiableAt.hasFDerivAt
        have heq_ev : EventuallyEq (𝓝 w)
            (fun u ↦ (iteratedFDeriv ℝ k (yukawaKernel lam) u) (Fin.tail v))
            (fun u ↦ ∫ t in Ioi (0 : ℝ),
              Real.exp (-lam ^ 2 * t) * (iteratedFDeriv ℝ k (heatKernel t) u) (Fin.tail v)) := by
          filter_upwards [isOpen_ball.mem_nhds hw] with u hu
          have hint_u : Integrable
              (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) • iteratedFDeriv ℝ k (heatKernel t) u)
              (volume.restrict (Ioi 0)) := by
            refine hint_k.mono' (hmeas_it lam k u) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
            exact mul_le_mul_of_nonneg_left (hbd_k ht hδ hz hu) (exp_pos _).le
          rw [hiter_k u hu, ContinuousMultilinearMap.integral_apply hint_u (Fin.tail v)]
          rfl
        have hF_meas_ev : ∀ u : E, AEStronglyMeasurable
            (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) *
              (iteratedFDeriv ℝ k (heatKernel t) u) (Fin.tail v))
            (volume.restrict (Ioi 0)) := fun u ↦ by
          simpa [ev, smul_eq_mul] using ev.continuous.comp_aestronglyMeasurable (hmeas_it lam k u)
        have hF_int_ev : Integrable
            (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) *
              (iteratedFDeriv ℝ k (heatKernel t) w) (Fin.tail v))
            (volume.restrict (Ioi 0)) := by
          refine (hint_k.const_mul P).mono' (hF_meas_ev w) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_pos _).le]
          calc Real.exp (-lam ^ 2 * t) * |(iteratedFDeriv ℝ k (heatKernel t) w) (Fin.tail v)|
              ≤ Real.exp (-lam ^ 2 * t) * (‖iteratedFDeriv ℝ k (heatKernel t) w‖ * P) := by
                gcongr; exact (iteratedFDeriv ℝ k (heatKernel t) w).le_opNorm (Fin.tail v)
            _ ≤ Real.exp (-lam ^ 2 * t) * (D_k * δ⁻¹ ^ k * heatKernel (16 * t) z * P) := by
                gcongr; exact hbd_k ht hδ hz hw
            _ = _ := by ring
        have hL_cont : Continuous (fun (M : E [×(k + 1)]→L[ℝ] ℝ) ↦ ev.comp (L_k M)) :=
          (ContinuousLinearMap.compL ℝ E (E [×k]→L[ℝ] ℝ) ℝ ev).continuous.comp
            L_k.continuous
        have hev_fd : ∀ (t : ℝ) (u : E),
            fderiv ℝ (fun y ↦ (iteratedFDeriv ℝ k (heatKernel t) y) (Fin.tail v)) u =
              ev.comp (fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) u) := fun t u ↦ by
          have hd : HasFDerivAt (iteratedFDeriv ℝ k (heatKernel t))
              (fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) u) u :=
            (((contDiff_heatKernel (E := E) t).differentiable_iteratedFDeriv (m := k)
              (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) u).hasFDerivAt
          exact (ev.hasFDerivAt.comp u hd).fderiv
        have hF'_meas_ev : AEStronglyMeasurable
            (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) •
              fderiv ℝ (fun u ↦ (iteratedFDeriv ℝ k (heatKernel t) u) (Fin.tail v)) w)
            (volume.restrict (Ioi 0)) := by
          have h1 : (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) •
                fderiv ℝ (fun u ↦ (iteratedFDeriv ℝ k (heatKernel t) u) (Fin.tail v)) w) =
              fun t : ℝ ↦ ev.comp (L_k (Real.exp (-lam ^ 2 * t) •
                iteratedFDeriv ℝ (k + 1) (heatKernel t) w)) := by
            funext t; rw [hev_fd t w, hcurry t w, map_smul]; ext y; simp
          rw [h1]
          exact hL_cont.comp_aestronglyMeasurable (hmeas_it lam (k + 1) w)
        have hint_fd_ev : Integrable
            (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) •
              fderiv ℝ (fun u ↦ (iteratedFDeriv ℝ k (heatKernel t) u) (Fin.tail v)) w)
            (volume.restrict (Ioi 0)) := by
          refine (hint_succ.const_mul P).mono' hF'_meas_ev ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, hev_fd t w]
          have hnorm : ‖ev.comp (fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) w)‖ ≤
              P * ‖iteratedFDeriv ℝ (k + 1) (heatKernel t) w‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul hev_norm (by rw [norm_fderiv_iteratedFDeriv]) (norm_nonneg _) hP_nn)
          calc Real.exp (-lam ^ 2 * t) *
                  ‖ev.comp (fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) w)‖
              ≤ Real.exp (-lam ^ 2 * t) *
                  (P * (D_succ * δ⁻¹ ^ (k + 1) * heatKernel (16 * t) z)) :=
                mul_le_mul_of_nonneg_left
                  (hnorm.trans (mul_le_mul_of_nonneg_left (hbd_succ ht hδ hz hw) hP_nn))
                  (exp_pos _).le
            _ = _ := by ring
        have hRHS := hasFDerivAt_integral_of_dominated_of_fderiv_le (isOpen_ball.mem_nhds hw)
          (F := fun u t ↦
            Real.exp (-lam ^ 2 * t) * (iteratedFDeriv ℝ k (heatKernel t) u) (Fin.tail v))
          (F' := fun u t ↦ Real.exp (-lam ^ 2 * t) •
            fderiv ℝ (fun y ↦ (iteratedFDeriv ℝ k (heatKernel t) y) (Fin.tail v)) u)
          (Eventually.of_forall hF_meas_ev) hF_int_ev hF'_meas_ev
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht u hu
            rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le, hev_fd t u]
            have hnorm : ‖ev.comp (fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) u)‖ ≤
                P * ‖iteratedFDeriv ℝ (k + 1) (heatKernel t) u‖ :=
              (ContinuousLinearMap.opNorm_comp_le _ _).trans
                (mul_le_mul hev_norm (by rw [norm_fderiv_iteratedFDeriv]) (norm_nonneg _) hP_nn)
            calc Real.exp (-lam ^ 2 * t) *
                    ‖ev.comp (fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) u)‖
                ≤ Real.exp (-lam ^ 2 * t) *
                    (P * (D_succ * δ⁻¹ ^ (k + 1) * heatKernel (16 * t) z)) :=
                  mul_le_mul_of_nonneg_left
                    (hnorm.trans (mul_le_mul_of_nonneg_left (hbd_succ ht hδ hz hu) hP_nn))
                    (exp_pos _).le
              _ = _ := by ring)
          (hint_succ.const_mul P)
          (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ u _
            have hd : HasFDerivAt (iteratedFDeriv ℝ k (heatKernel t))
                (fderiv ℝ (iteratedFDeriv ℝ k (heatKernel t)) u) u :=
              (((contDiff_heatKernel (E := E) t).differentiable_iteratedFDeriv (m := k)
                (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))) u).hasFDerivAt
            have h1 := ((ev.hasFDerivAt.comp u hd).const_smul (Real.exp (-lam ^ 2 * t)))
            rw [← hev_fd t u] at h1
            exact h1)
        have heq_fderiv := hLHS.unique (hRHS.congr_of_eventuallyEq heq_ev)
        have hval := congrArg (fun L : E →L[ℝ] ℝ ↦ L (v 0)) heq_fderiv
        simp only [ContinuousLinearMap.comp_apply, ev, ContinuousMultilinearMap.apply_apply] at hval
        rw [iteratedFDeriv_succ_apply_left, hval,
          ContinuousLinearMap.integral_apply hint_fd_ev (v 0),
          ContinuousMultilinearMap.integral_apply hint_it v]
        refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
        dsimp only
        rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, hev_fd t w,
          ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.apply_apply,
          iteratedFDeriv_succ_apply_left]
      have hcont_succ : ContinuousOn (iteratedFDeriv ℝ (k + 1) (yukawaKernel lam))
          (ball z (δ / 4)) := fun w hw ↦ by
        have heq : EventuallyEq (𝓝 w) (iteratedFDeriv ℝ (k + 1) (yukawaKernel lam))
            (fun u ↦ ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) •
              iteratedFDeriv ℝ (k + 1) (heatKernel t) u) := by
          filter_upwards [isOpen_ball.mem_nhds hw] with u hu; exact hiter_succ u hu
        refine (ContinuousAt.congr ?_ heq.symm).continuousWithinAt
        refine continuousAt_of_dominated
          (F := fun u t ↦ Real.exp (-lam ^ 2 * t) • iteratedFDeriv ℝ (k + 1) (heatKernel t) u)
          (bound := fun t ↦
            Real.exp (-lam ^ 2 * t) * (D_succ * δ⁻¹ ^ (k + 1) * heatKernel (16 * t) z))
          (Eventually.of_forall fun u ↦ hmeas_it lam (k + 1) u) ?_ hint_succ ?_
        · filter_upwards [isOpen_ball.mem_nhds hw] with u hu
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
          exact mul_le_mul_of_nonneg_left (hbd_succ ht hδ hz hu) (exp_pos _).le
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
          exact ((contDiff_heatKernel (E := E) t).continuous_iteratedFDeriv
            (m := k + 1) le_top).continuousAt.const_smul (Real.exp (-lam ^ 2 * t))
      refine
        ⟨(contDiffOn_iff_continuousOn_differentiableOn isOpen_ball.uniqueDiffOn).mpr ⟨?_, ?_⟩,
          hiter_succ⟩
      · intro i hi
        have hi_le : i ≤ k + 1 := by exact_mod_cast hi
        rcases eq_or_lt_of_le hi_le with hik | hi_lt
        · rw [hik]
          exact hcont_succ.congr fun u hu ↦ iteratedFDerivWithin_of_isOpen (k + 1) isOpen_ball hu
        · exact hcd_k.continuousOn_iteratedFDerivWithin
            (by exact_mod_cast Nat.lt_succ_iff.mp hi_lt) isOpen_ball.uniqueDiffOn
      · intro i hi
        have hi_le : i ≤ k := Nat.lt_succ_iff.mp (by exact_mod_cast hi)
        rcases eq_or_lt_of_le hi_le with hik | hi_lt
        · rw [hik]
          intro w hw
          have heq : EventuallyEq (𝓝 w)
              (iteratedFDerivWithin ℝ k (yukawaKernel lam) (ball z (δ / 4)))
              (iteratedFDeriv ℝ k (yukawaKernel lam)) := by
            filter_upwards [isOpen_ball.mem_nhds hw] with u hu
            exact iteratedFDerivWithin_of_isOpen k isOpen_ball hu
          exact ((hhasFDeriv w hw).differentiableAt.congr_of_eventuallyEq
            heq).differentiableWithinAt
        · exact hcd_k.differentiableOn_iteratedFDerivWithin (by exact_mod_cast hi_lt)
            isOpen_ball.uniqueDiffOn
  obtain ⟨Dm, _, hDm⟩ :=
    exists_norm_iteratedFDeriv_heatKernel_le_mul_rpow_mul_heatKernel (E := E) m
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set C : ℝ := max Dm 1 * ((Nat.factorial m : ℝ) + 1) * (8 : ℝ) ^ m * (2 : ℝ) ^ (d / 2)
  refine ⟨C, by positivity, fun {lam δ} hlam hδ {z} hz ↦ ?_⟩
  obtain ⟨hcd_m, hiter_m⟩ := hiter m hlam hδ hz
  have hz_mem : z ∈ ball z (δ / 4) := mem_ball_self (by positivity)
  have hz_ne : z ≠ 0 := by intro h; simp [h] at hz; linarith
  refine ⟨hcd_m.contDiffAt (isOpen_ball.mem_nhds hz_mem), ?_⟩
  rw [hiter_m z hz_mem]
  have hint4 : IntegrableOn (fun t : ℝ ↦ Real.exp (-lam ^ 2 * t) *
      (C * δ⁻¹ ^ m * heatKernel (4 * t) z)) (Ioi 0) volume :=
    ((integrableOn_exp_mul_heatKernel_scale hlam (by norm_num : (0 : ℝ) < 4) hz_ne).const_mul
      (C * δ⁻¹ ^ m)).congr (ae_of_all _ fun _ ↦ by ring)
  refine (norm_integral_le_of_norm_le hint4 ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := ht
    rw [norm_smul, Real.norm_of_nonneg (exp_pos _).le]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    have hsq_z : (δ / 2) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith [hz, hδ]
    have hexp_z : Real.exp (-‖z‖ ^ 2 / (16 * t)) ≤ Real.exp (-(δ ^ 2 / 64) / t) :=
      exp_le_exp.mpr (by rw [div_le_div_iff₀ (by positivity) ht0]; nlinarith [hsq_z, ht0])
    have hpow_bd := rpow_neg_half_mul_exp_neg_le m ht0 (by positivity : 0 < δ ^ 2 / 64)
    have ha_eq : (δ ^ 2 / 64) ^ (-(m : ℝ) / 2) = (8 : ℝ) ^ m * δ⁻¹ ^ m := by
      rw [show δ ^ 2 / 64 = (δ / 8) ^ 2 by ring, ← rpow_natCast (δ / 8) 2,
        ← rpow_mul (by positivity), Nat.cast_ofNat,
        show (2 : ℝ) * (-(m : ℝ) / 2) = -(m : ℝ) by ring,
        rpow_neg (by positivity), rpow_natCast, div_pow, inv_div, inv_pow, div_eq_mul_inv]
    have hstep : t ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (16 * t)) ≤
        ((Nat.factorial m : ℝ) + 1) * (8 : ℝ) ^ m * δ⁻¹ ^ m :=
      (mul_le_mul_of_nonneg_left hexp_z (by positivity)).trans
        (hpow_bd.trans_eq (by rw [ha_eq]; ring))
    calc ‖iteratedFDeriv ℝ m (heatKernel t) z‖
        ≤ max Dm 1 * t ^ (-(m : ℝ) / 2) * heatKernel (2 * t) z :=
          (hDm t ht0 z).trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left Dm 1) (by positivity))
            (heatKernel_pos (by positivity) z).le)
      _ = max Dm 1 * (2 : ℝ) ^ (d / 2) *
            (t ^ (-(m : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / (16 * t))) * heatKernel (4 * t) z := by
          rw [heatKernel_two_eq_mul_four ht0 z]; ring
      _ ≤ max Dm 1 * (2 : ℝ) ^ (d / 2) *
            (((Nat.factorial m : ℝ) + 1) * (8 : ℝ) ^ m * δ⁻¹ ^ m) * heatKernel (4 * t) z :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep (by positivity))
            (heatKernel_pos (by positivity) z).le
      _ = C * δ⁻¹ ^ m * heatKernel (4 * t) z := by dsimp [C]; ring
  · have heq : (∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) *
        (C * δ⁻¹ ^ m * heatKernel (4 * t) z)) =
        C * δ⁻¹ ^ m *
          ∫ t in Ioi (0 : ℝ), Real.exp (-lam ^ 2 * t) * heatKernel (4 * t) z := by
      rw [← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [heq, integral_exp_mul_heatKernel_scale hlam (by norm_num : (0 : ℝ) < 4),
      show √(4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
    exact mul_le_mul_of_nonneg_left (by nlinarith [yukawaKernel_nonneg (lam / 2) z]) (by positivity)

/-- Far part `(1 - radialCutoff δ z) * yukawaKernel lam z` of the Yukawa kernel. -/
def farYukawaKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (lam δ : ℝ) (z : E) : ℝ :=
  (1 - radialCutoff δ z) * yukawaKernel lam z

/-- Near part `radialCutoff δ z * yukawaKernel lam z` of the Yukawa kernel. -/
def nearYukawaKernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (lam δ : ℝ) (z : E) : ℝ :=
  radialCutoff δ z * yukawaKernel lam z

theorem nearYukawaKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (lam δ : ℝ) (z : E) :
    nearYukawaKernel lam δ z = radialCutoff δ z * yukawaKernel lam z := by rw [nearYukawaKernel]

theorem farYukawaKernel_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (lam δ : ℝ) (z : E) :
    farYukawaKernel lam δ z = (1 - radialCutoff δ z) * yukawaKernel lam z := by
  rw [farYukawaKernel]

theorem yukawaKernel_eq_near_add_far {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (lam δ : ℝ) (z : E) :
    yukawaKernel lam z = nearYukawaKernel lam δ z + farYukawaKernel lam δ z := by
  simp only [nearYukawaKernel, farYukawaKernel]; ring

theorem nearYukawaKernel_nonneg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (lam δ : ℝ) (z : E) : 0 ≤ nearYukawaKernel lam δ z :=
  mul_nonneg (radialCutoff_nonneg δ z) (yukawaKernel_nonneg lam z)

theorem nearYukawaKernel_le_yukawaKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (lam δ : ℝ) (z : E) :
    nearYukawaKernel lam δ z ≤ yukawaKernel lam z :=
  mul_le_of_le_one_left (yukawaKernel_nonneg lam z) (radialCutoff_le_one δ z)

theorem nearYukawaKernel_eq_zero_of_norm_ge {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {lam δ : ℝ} (hδ : 0 < δ) {z : E}
    (hz : δ ≤ ‖z‖) : nearYukawaKernel lam δ z = 0 := by
  simp [nearYukawaKernel, radialCutoff_eq_zero_of_norm_ge hδ hz]

theorem contDiff_farYukawaKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {lam δ : ℝ} (hlam : 0 < lam)
    (hδ : 0 < δ) :
    ContDiff ℝ ∞ (farYukawaKernel (E := E) lam δ) := by
  rw [contDiff_infty]
  intro m
  rw [contDiff_iff_contDiffAt]
  intro z
  by_cases hz : ‖z‖ < δ / 2
  · have heq : EventuallyEq (𝓝 z) (farYukawaKernel lam δ) 0 := by
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : E) (δ / 2) by simpa)] with w hw
      simp [farYukawaKernel, radialCutoff_eq_one_of_norm_le hδ (mem_ball_zero_iff.mp hw).le]
    exact contDiffAt_const.congr_of_eventuallyEq heq
  · push Not at hz
    obtain ⟨_, _, hcd⟩ := exists_contDiffAt_and_norm_iteratedFDeriv_yukawaKernel_le (E := E) m
    exact ((contDiff_const.sub (contDiff_radialCutoff δ)).contDiffAt.of_le (by simp)).mul
      (hcd hlam hδ hz).1

/-- Shifted arbitrary-order derivative bound for `farYukawaKernel lam δ`: for `‖w‖ ≤ δ / 8`,
`‖D^m G_λ^{far}(z + w)‖ ≤ C_m δ⁻ᵐ G_{λ/4}(z)` uniformly in `lam, δ, z, w`. -/
theorem exists_norm_iteratedFDeriv_farYukawaKernel_shift_le {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (m : ℕ) :
    ∃ C > 0, ∀ {lam δ : ℝ}, 0 < lam → 0 < δ → ∀ {z w : E}, ‖w‖ ≤ δ / 8 →
      ‖iteratedFDeriv ℝ m (farYukawaKernel (E := E) lam δ) (z + w)‖ ≤
        C * δ⁻¹ ^ m * yukawaKernel (lam / 4) z := by
  have hcut : ∀ j : ℕ, ∃ C₁ > 0, ∀ {δ : ℝ}, 0 < δ → ∀ u : E,
      ‖iteratedFDeriv ℝ j (fun v : E ↦ 1 - radialCutoff δ v) u‖ ≤ C₁ * δ⁻¹ ^ j :=
    fun j ↦ by
      obtain ⟨C₁, _, hbd⟩ := exists_norm_iteratedFDeriv_radialCutoff_le E j
      refine ⟨max C₁ 1, by positivity, fun {δ} hδ u ↦ ?_⟩
      cases j with
      | zero =>
        rw [norm_iteratedFDeriv_zero, pow_zero, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (radialCutoff_le_one δ u))]
        linarith [radialCutoff_nonneg δ u, le_max_right C₁ 1]
      | succ j =>
        have hsub : (fun v : E ↦ 1 - radialCutoff δ v) =
            (fun _ : E ↦ (1 : ℝ)) + (fun v : E ↦ -radialCutoff δ v) := by
          ext v; simp [sub_eq_add_neg]
        rw [hsub, iteratedFDeriv_add_apply contDiffAt_const
          ((contDiff_radialCutoff δ).neg.contDiffAt.of_le (by simp)),
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j), Pi.zero_apply, zero_add,
          show (fun v : E ↦ -radialCutoff δ v) = -radialCutoff δ from rfl,
          iteratedFDeriv_neg_apply, norm_neg]
        exact (hbd hδ u).trans (mul_le_mul_of_nonneg_right (le_max_left C₁ 1) (by positivity))
  choose Ccut hCcut_pos hCcut using hcut
  choose Cyuk hCyuk_pos hCyuk using
    fun j : ℕ ↦ exists_contDiffAt_and_norm_iteratedFDeriv_yukawaKernel_le (E := E) j
  set d : ℝ := (Module.finrank ℝ E : ℝ)
  set C₀ : ℝ := ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * Ccut j * Cyuk (m - j)
  have hC₀_nn : 0 ≤ C₀ := Finset.sum_nonneg fun j _ ↦
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCcut_pos j).le) (hCyuk_pos (m - j)).le
  refine ⟨C₀ * (4 : ℝ) ^ (d / 2) + 1, by positivity, fun {lam δ} hlam hδ {z w} hw ↦ ?_⟩
  by_cases hzw : ‖z + w‖ < δ / 2
  · have heq : EventuallyEq (𝓝 (z + w)) (farYukawaKernel lam δ) 0 := by
      filter_upwards [isOpen_ball.mem_nhds
        (show z + w ∈ ball (0 : E) (δ / 2) by simpa)] with u hu
      simp [farYukawaKernel, radialCutoff_eq_one_of_norm_le hδ (mem_ball_zero_iff.mp hu).le]
    rw [(Filter.EventuallyEq.iteratedFDeriv ℝ heq m).eq_of_nhds, iteratedFDeriv_zero,
      Pi.zero_apply, norm_zero]
    exact mul_nonneg (by positivity) (yukawaKernel_nonneg _ _)
  · push Not at hzw
    have hfactor : farYukawaKernel (E := E) lam δ =
        fun u ↦ (1 - radialCutoff δ u) * farYukawaKernel lam (δ / 4) u := by
      ext u
      by_cases hu : ‖u‖ ≤ δ / 2
      · simp [farYukawaKernel, radialCutoff_eq_one_of_norm_le hδ hu]
      · push Not at hu
        have hu4 : δ / 4 ≤ ‖u‖ := by linarith
        simp [farYukawaKernel, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < δ / 4) hu4]
    have hcd1 : ContDiff ℝ (m : WithTop ℕ∞) (fun v : E ↦ 1 - radialCutoff δ v) :=
      (contDiff_const.sub (contDiff_radialCutoff δ)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hcd2 : ContDiff ℝ (m : WithTop ℕ∞) (farYukawaKernel (E := E) lam (δ / 4)) :=
      (contDiff_farYukawaKernel hlam (by positivity)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hfar_eq : EventuallyEq (𝓝 (z + w)) (farYukawaKernel (E := E) lam (δ / 4))
        (yukawaKernel lam) := by
      have hopen : IsOpen {u : E | δ / 4 < ‖u‖} := isOpen_lt continuous_const continuous_norm
      filter_upwards [hopen.mem_nhds (show δ / 4 < ‖z + w‖ by linarith)] with u hu
      simp [farYukawaKernel, radialCutoff_eq_zero_of_norm_ge (by positivity : 0 < δ / 4) hu.le]
    have hsum : ‖iteratedFDeriv ℝ m (farYukawaKernel lam δ) (z + w)‖ ≤
        C₀ * δ⁻¹ ^ m * yukawaKernel (lam / 2) (z + w) := by
      rw [hfactor]
      refine (norm_iteratedFDeriv_mul_le hcd1 hcd2 (n := m) (x := z + w) le_rfl).trans ?_
      calc ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun v : E ↦ 1 - radialCutoff δ v) (z + w)‖ *
              ‖iteratedFDeriv ℝ (m - j) (farYukawaKernel lam (δ / 4)) (z + w)‖
          = ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) *
              ‖iteratedFDeriv ℝ j (fun v : E ↦ 1 - radialCutoff δ v) (z + w)‖ *
              ‖iteratedFDeriv ℝ (m - j) (yukawaKernel lam) (z + w)‖ :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [(Filter.EventuallyEq.iteratedFDeriv ℝ hfar_eq (m - j)).eq_of_nhds]
        _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (Ccut j * δ⁻¹ ^ j) *
              (Cyuk (m - j) * δ⁻¹ ^ (m - j) * yukawaKernel (lam / 2) (z + w)) :=
            Finset.sum_le_sum fun j _ ↦ by
              have h1 := hCcut j hδ (z + w)
              have h2 := (hCyuk (m - j) hlam hδ hzw).2
              have hnn : 0 ≤ (m.choose j : ℝ) * (Ccut j * δ⁻¹ ^ j) :=
                mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (hCcut_pos j).le (by positivity))
              gcongr
        _ = C₀ * δ⁻¹ ^ m * yukawaKernel (lam / 2) (z + w) := by
            dsimp [C₀]; rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hpow : δ⁻¹ ^ j * δ⁻¹ ^ (m - j) = δ⁻¹ ^ m := by
              rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            calc (m.choose j : ℝ) * (Ccut j * δ⁻¹ ^ j) *
                  (Cyuk (m - j) * δ⁻¹ ^ (m - j) * yukawaKernel (lam / 2) (z + w))
                = (m.choose j : ℝ) * Ccut j * Cyuk (m - j) *
                    (δ⁻¹ ^ j * δ⁻¹ ^ (m - j)) * yukawaKernel (lam / 2) (z + w) := by ring
              _ = _ := by rw [hpow]
    have hz_ge : (3 / 8 : ℝ) * δ ≤ ‖z‖ := by linarith [norm_add_le z w]
    have hz_ne : z ≠ 0 := by intro h; simp [h] at hz_ge; linarith
    have hzw_ne : z + w ≠ 0 := by intro h; simp [h] at hzw; linarith
    have hz_sq : ‖z‖ ^ 2 ≤ 4 * ‖z + w‖ ^ 2 := by
      have h1 : ‖z‖ ≤ ‖z + w‖ + ‖w‖ := by simpa using norm_sub_le (z + w) w
      nlinarith [norm_nonneg z, norm_nonneg (z + w)]
    have hyuk_shift : yukawaKernel (lam / 2) (z + w) ≤
        (4 : ℝ) ^ (d / 2) * yukawaKernel (lam / 4) z := by
      rw [yukawaKernel_def]
      have hint4 : IntegrableOn (fun t : ℝ ↦ Real.exp (-(lam / 2) ^ 2 * t) *
          ((4 : ℝ) ^ (d / 2) * heatKernel (4 * t) z)) (Ioi 0) volume :=
        ((integrableOn_exp_mul_heatKernel_scale (lam := lam / 2) (half_pos hlam)
          (by norm_num : (0 : ℝ) < 4) hz_ne).const_mul ((4 : ℝ) ^ (d / 2))).congr
          (ae_of_all _ fun _ ↦ by ring)
      have h1 : (∫ t in Ioi (0 : ℝ), Real.exp (-(lam / 2) ^ 2 * t) * heatKernel t (z + w)) ≤
          ∫ t in Ioi (0 : ℝ), Real.exp (-(lam / 2) ^ 2 * t) *
            ((4 : ℝ) ^ (d / 2) * heatKernel (4 * t) z) :=
        setIntegral_mono_on (integrableOn_exp_mul_heatKernel_Ioi (half_pos hlam) hzw_ne) hint4
          measurableSet_Ioi fun t ht ↦ mul_le_mul_of_nonneg_left
            (heatKernel_scale_le ht (by norm_num : (1 : ℝ) ≤ 4) hz_sq) (exp_pos _).le
      have h2 : (∫ t in Ioi (0 : ℝ), Real.exp (-(lam / 2) ^ 2 * t) *
            ((4 : ℝ) ^ (d / 2) * heatKernel (4 * t) z)) =
          (4 : ℝ) ^ (d / 2) * (4 : ℝ)⁻¹ * yukawaKernel (lam / 4) z := by
        have hpull : (∫ t in Ioi (0 : ℝ), Real.exp (-(lam / 2) ^ 2 * t) *
              ((4 : ℝ) ^ (d / 2) * heatKernel (4 * t) z)) =
            (4 : ℝ) ^ (d / 2) * ∫ t in Ioi (0 : ℝ),
              Real.exp (-(lam / 2) ^ 2 * t) * heatKernel (4 * t) z := by
          rw [← integral_const_mul]
          exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
        rw [hpull, integral_exp_mul_heatKernel_scale (half_pos hlam) (by norm_num : (0 : ℝ) < 4),
          show √(4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two],
          show lam / 2 / 2 = lam / 4 by ring, mul_assoc]
      exact h1.trans (h2.trans_le (mul_le_mul_of_nonneg_right
        (by nlinarith [rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (d / 2)])
        (yukawaKernel_nonneg _ _)))
    calc ‖iteratedFDeriv ℝ m (farYukawaKernel lam δ) (z + w)‖
        ≤ C₀ * δ⁻¹ ^ m * ((4 : ℝ) ^ (d / 2) * yukawaKernel (lam / 4) z) :=
          hsum.trans (mul_le_mul_of_nonneg_left hyuk_shift (by positivity))
      _ ≤ (C₀ * (4 : ℝ) ^ (d / 2) + 1) * δ⁻¹ ^ m * yukawaKernel (lam / 4) z := by
          have hnn : 0 ≤ δ⁻¹ ^ m * yukawaKernel (lam / 4) z :=
            mul_nonneg (by positivity) (yukawaKernel_nonneg _ _)
          nlinarith

/-- First-moment integrability and scaling bound `∫ ‖z‖ G_λ(z) dz ≤ C λ⁻³`. -/
theorem exists_integral_norm_mul_yukawaKernel_le (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∃ C > 0, ∀ {lam : ℝ}, 0 < lam →
      Integrable (fun z : E ↦ ‖z‖ * yukawaKernel lam z) volume ∧
      (∫ z : E, ‖z‖ * yukawaKernel lam z) ≤ C * lam⁻¹ ^ 3 := by
  obtain ⟨K₁, hK₁_pos, hK₁⟩ :=
    exists_integral_norm_iteratedFDeriv_heatKernel_mul_rpow_le (E := E) 0 (α := 1) zero_le_one
  set I_half := ∫ s in Ioi (0 : ℝ), s ^ (1 / 2 : ℝ) * Real.exp (-s)
  have hI_nn : 0 ≤ I_half := setIntegral_nonneg measurableSet_Ioi fun s hs ↦
    mul_nonneg (rpow_nonneg hs.le _) (exp_pos _).le
  refine ⟨K₁ * (I_half + 1), by positivity, fun {lam} hlam ↦ ?_⟩
  have hmeas_ty : Measurable (fun p : E × ℝ ↦ ENNReal.ofReal
      (‖p.1‖ * (Real.exp (-lam ^ 2 * p.2) * heatKernel p.2 p.1))) := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hK : Measurable (fun p : E × ℝ ↦ heatKernel p.2 p.1) := by
      simp only [heatKernel_apply]; fun_prop
    exact (continuous_norm.measurable.comp measurable_fst).mul
      ((measurable_exp.comp (measurable_const.mul measurable_snd)).mul hK)
  have hlint : (∫⁻ z : E, ENNReal.ofReal (‖z‖ * yukawaKernel lam z)) ≤
      ENNReal.ofReal (K₁ * (I_half + 1) * lam⁻¹ ^ 3) := by
    have hstep1 : (∫⁻ z : E, ENNReal.ofReal (‖z‖ * yukawaKernel lam z)) ≤
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ z : E, ENNReal.ofReal
          (‖z‖ * (Real.exp (-lam ^ 2 * t) * heatKernel t z)) := by
      rw [← lintegral_lintegral_swap hmeas_ty.aemeasurable]
      refine lintegral_mono fun z ↦ ?_
      rw [yukawaKernel_def, ENNReal.ofReal_mul (norm_nonneg z)]
      refine (mul_le_mul_of_nonneg_left
        TauCeti.MeasureTheory.ofReal_integral_le_lintegral_ofReal (by positivity)).trans_eq ?_
      rw [← lintegral_const_mul'' _ (by
        have hK : Measurable (fun t : ℝ ↦ heatKernel t z) := by
          simp only [heatKernel_apply]; fun_prop
        exact (ENNReal.measurable_ofReal.comp
          ((measurable_exp.comp (measurable_const.mul measurable_id)).mul hK)).aemeasurable)]
      exact lintegral_congr fun t ↦ (ENNReal.ofReal_mul (norm_nonneg z)).symm
    have hslice : ∀ t ∈ Ioi (0 : ℝ), (∫⁻ z : E, ENNReal.ofReal
        (‖z‖ * (Real.exp (-lam ^ 2 * t) * heatKernel t z))) ≤
        ENNReal.ofReal (K₁ * (t ^ (1 / 2 : ℝ) * Real.exp (-lam ^ 2 * t))) := fun t ht ↦ by
      have ht0 : 0 < t := ht
      have hK_bd := hK₁ t ht0
      simp only [Nat.cast_zero, sub_zero, rpow_one] at hK_bd
      have hint_z : Integrable (fun z : E ↦ ‖z‖ * (Real.exp (-lam ^ 2 * t) * heatKernel t z))
          volume := by
        have h1 := (integrable_norm_rpow_mul_heatKernel
          (E := E) ht0 (α := 1) zero_le_one).const_mul (Real.exp (-lam ^ 2 * t))
        refine h1.congr (ae_of_all _ fun z ↦ ?_)
        dsimp only; rw [rpow_one]; ring
      rw [← ofReal_integral_eq_lintegral_ofReal hint_z (ae_of_all _ fun z ↦
        mul_nonneg (norm_nonneg z) (mul_nonneg (exp_pos _).le (heatKernel_pos ht0 z).le))]
      refine ENNReal.ofReal_le_ofReal ?_
      have heq : (∫ z : E, ‖z‖ * (Real.exp (-lam ^ 2 * t) * heatKernel t z)) =
          Real.exp (-lam ^ 2 * t) *
            ∫ z : E, ‖iteratedFDeriv ℝ 0 (heatKernel t) z‖ * ‖z‖ := by
        rw [← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only
        rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (heatKernel_pos ht0 z).le]; ring
      rw [heq]
      calc Real.exp (-lam ^ 2 * t) *
              ∫ z : E, ‖iteratedFDeriv ℝ 0 (heatKernel t) z‖ * ‖z‖
          ≤ Real.exp (-lam ^ 2 * t) * (K₁ * t ^ ((1 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hK_bd (exp_pos _).le
        _ = K₁ * (t ^ (1 / 2 : ℝ) * Real.exp (-lam ^ 2 * t)) := by ring
    refine hstep1.trans ((setLIntegral_mono_ae' measurableSet_Ioi
      (ae_of_all _ fun t ht ↦ hslice t ht)).trans ?_)
    have hint_t :
        IntegrableOn (fun t : ℝ ↦ K₁ * (t ^ (1 / 2 : ℝ) * Real.exp (-lam ^ 2 * t)))
          (Ioi 0) volume :=
      (integrableOn_rpow_mul_exp_Ioi (a := 1 / 2) (c := lam ^ 2) (by norm_num)
        (sq_pos_of_pos hlam)).const_mul K₁
    rw [← ofReal_integral_eq_lintegral_ofReal hint_t (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      exact mul_nonneg hK₁_pos.le (mul_nonneg (rpow_nonneg ht.le _) (exp_pos _).le))]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_rpow_mul_exp_Ioi_eq (sq_pos_of_pos hlam)]
    have hlam_pow : (lam ^ 2) ^ (-((1 / 2 : ℝ) + 1)) = lam⁻¹ ^ 3 := by
      rw [show -((1 / 2 : ℝ) + 1) = -(3 / 2 : ℝ) by norm_num, ← rpow_natCast lam 2,
        ← rpow_mul hlam.le, Nat.cast_ofNat, show (2 : ℝ) * -(3 / 2) = -(3 : ℝ) by norm_num,
        rpow_neg hlam.le, show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast, inv_pow]
    rw [hlam_pow]
    calc K₁ * (lam⁻¹ ^ 3 * I_half)
        ≤ K₁ * (lam⁻¹ ^ 3 * (I_half + 1)) := by gcongr; linarith
      _ = K₁ * (I_half + 1) * lam⁻¹ ^ 3 := by ring
  have hmeas : AEStronglyMeasurable (fun z : E ↦ ‖z‖ * yukawaKernel lam z) volume :=
    continuous_norm.aestronglyMeasurable.mul
      (integrable_yukawaKernel (E := E) hlam).aestronglyMeasurable
  have hnn : ∀ z : E, 0 ≤ ‖z‖ * yukawaKernel lam z := fun z ↦
    mul_nonneg (norm_nonneg z) (yukawaKernel_nonneg lam z)
  have hint : Integrable (fun z : E ↦ ‖z‖ * yukawaKernel lam z) volume :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hnn)).mpr
      (hlint.trans_lt ENNReal.ofReal_lt_top)⟩
  exact ⟨hint, (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
    ((ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hnn)).symm ▸ hlint)⟩

end YukawaKernelBounds

end CoulombEigenfunction
