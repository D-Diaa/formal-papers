/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.Biharmonic
public import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Potential

import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Analysis.Calculus.BumpFunction.HolderApproximation
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.DistributionalLaplacian
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Gain
import TauCeti.Analysis.PDE.FundamentalSolution.Planar.Schauder
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Planar Newtonian Potential Schauder and $C^{1,\gamma}$ Regularity

This module establishes the real-linear isometric identification
`EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` and extends `TauCeti`'s planar Newtonian potential theory to
global $C^{2,\alpha}$ Schauder estimates, coordinate partial-derivative commutation, $C^{m+2}$
higher regularity for Hölder sources, and global $C^{1,\gamma}$ regularity together with the
distributional Poisson equation for bounded compactly supported measurable sources.

## Main declarations

* `TauCeti.PDE.e2C`: canonical real-linear isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ`, together
  with component evaluation and partial-derivative bridge lemmas
  (`TauCeti.PDE.partialDeriv_zero_comp_e2C`, `TauCeti.PDE.partialDeriv_one_comp_e2C`,
  `TauCeti.PDE.fderiv_comp_e2C_symm_one`, `TauCeti.PDE.fderiv_comp_e2C_symm_I`).
* `TauCeti.PDE.planarNewtonianKernel_conv_sub_eq`: linearity of planar Newtonian convolution under
  subtraction of continuous compactly supported sources.
* `TauCeti.PDE.exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution`,
  `TauCeti.PDE.fderiv_planarNewtonianKernel_convolution_apply_eq`,
  `TauCeti.PDE.partialDeriv_planarNewtonianKernel_convolution_comp_e2C`,
  `TauCeti.PDE.contDiff_add_two_planarNewtonianKernel_convolution`: global $C^{2,\alpha}$ Schauder
  regularity, Poisson equation, directional and coordinate partial-derivative commutation, and
  $C^{m+2}$ higher regularity for compactly supported Hölder sources.
* `TauCeti.PDE.exists_contDiffOn_holderOnWith_fderiv_planarNewtonianKernel_convolution_of_bounded`:
  global $C^{1,\gamma}$ regularity, uniform fixed-disc bounds, and distributional Poisson equation
  for bounded compactly supported measurable sources.
-/

@[expose] public section

noncomputable section

open Complex ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Convolution ENNReal NNReal RealInnerProductSpace Topology

namespace TauCeti.PDE

open PaperLib.Analysis.PDE

/-! ### Isometric Identification `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` -/

section PlanarEquiv

/-- Canonical real-linear isometry `EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ` sending `e₀ ↦ 1`,
`e₁ ↦ I`. -/
def e2C : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm

theorem e2C_def : e2C = Complex.orthonormalBasisOneI.repr.symm := rfl

@[simp, grind =]
theorem e2C_single_zero : e2C (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by rw [e2C_def]; simp

@[simp, grind =]
theorem e2C_single_one : e2C (EuclideanSpace.single 1 (1 : ℝ)) = Complex.I := by rw [e2C_def]; simp

@[simp, grind =]
theorem e2C_symm_one : e2C.symm (1 : ℂ) = EuclideanSpace.single 0 (1 : ℝ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, e2C_single_zero]

@[simp, grind =]
theorem e2C_symm_I : e2C.symm Complex.I = EuclideanSpace.single 1 (1 : ℝ) := by
  rw [LinearIsometryEquiv.symm_apply_eq, e2C_single_one]

private lemma euc2_decomp (x : EuclideanSpace ℝ (Fin 2)) :
    x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 (1 : ℝ) := by
  ext i; fin_cases i <;> simp

@[simp, grind =]
theorem e2C_re (x : EuclideanSpace ℝ (Fin 2)) : (e2C x).re = x 0 := by
  conv_lhs => rw [euc2_decomp x, map_add, map_smul, map_smul, e2C_single_zero, e2C_single_one]
  simp

@[simp, grind =]
theorem e2C_im (x : EuclideanSpace ℝ (Fin 2)) : (e2C x).im = x 1 := by
  conv_lhs => rw [euc2_decomp x, map_add, map_smul, map_smul, e2C_single_zero, e2C_single_one]
  simp

@[simp, grind =]
theorem e2C_symm_apply_zero (z : ℂ) : e2C.symm z 0 = z.re := by
  simpa using (e2C_re (e2C.symm z)).symm

@[simp, grind =]
theorem e2C_symm_apply_one (z : ℂ) : e2C.symm z 1 = z.im := by
  simpa using (e2C_im (e2C.symm z)).symm

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

private lemma fderiv_comp_e2C (g : ℂ → F) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun y ↦ g (e2C y)) x = (fderiv ℝ g (e2C x)).comp e2C.toContinuousLinearMap := by
  by_cases hg : DifferentiableAt ℝ g (e2C x)
  · exact (hg.hasFDerivAt.comp x e2C.toContinuousLinearMap.hasFDerivAt).fderiv
  · have hc : ¬ DifferentiableAt ℝ (fun y ↦ g (e2C y)) x := fun h ↦ hg <| by
      have h' : DifferentiableAt ℝ (fun y ↦ g (e2C y)) (e2C.symm (e2C x)) := by simpa using h
      simpa [Function.comp_def] using
        h'.comp (e2C x) e2C.symm.toContinuousLinearMap.differentiableAt
    rw [fderiv_zero_of_not_differentiableAt hc, fderiv_zero_of_not_differentiableAt hg, zero_comp]

/-- The `0`-th coordinate partial derivative of `g ∘ e2C` equals the Fréchet derivative of `g` in
direction `1`. -/
theorem partialDeriv_zero_comp_e2C (g : ℂ → F) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (fun y ↦ g (e2C y)) x = fderiv ℝ g (e2C x) 1 := by
  rw [partialDeriv_apply, fderiv_comp_e2C]; simp [e2C_single_zero]

/-- The `1`-st coordinate partial derivative of `g ∘ e2C` equals the Fréchet derivative of `g` in
direction `I`. -/
theorem partialDeriv_one_comp_e2C (g : ℂ → F) (x : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 1 (fun y ↦ g (e2C y)) x = fderiv ℝ g (e2C x) Complex.I := by
  rw [partialDeriv_apply, fderiv_comp_e2C]; simp [e2C_single_one]

/-- The Fréchet derivative of `f ∘ e2C.symm` in direction `1` equals `partialDeriv 0 f`. -/
theorem fderiv_comp_e2C_symm_one (f : EuclideanSpace ℝ (Fin 2) → F) (z : ℂ) :
    fderiv ℝ (fun w ↦ f (e2C.symm w)) z 1 = partialDeriv 0 f (e2C.symm z) := by
  simpa using (partialDeriv_zero_comp_e2C (fun w ↦ f (e2C.symm w)) (e2C.symm z)).symm

/-- The Fréchet derivative of `f ∘ e2C.symm` in direction `I` equals `partialDeriv 1 f`. -/
theorem fderiv_comp_e2C_symm_I (f : EuclideanSpace ℝ (Fin 2) → F) (z : ℂ) :
    fderiv ℝ (fun w ↦ f (e2C.symm w)) z Complex.I = partialDeriv 1 f (e2C.symm z) := by
  simpa using (partialDeriv_one_comp_e2C (fun w ↦ f (e2C.symm w)) (e2C.symm z)).symm

end PlanarEquiv

/-! ### Planar Newtonian Potential: Schauder Regularity and Higher-Order Commutation -/

section PlanarSchauder

private lemma norm_clm_complex_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : ℂ →L[ℝ] F) : ‖L‖ ≤ ‖L 1‖ + ‖L Complex.I‖ :=
  L.opNorm_le_bound (by positivity) fun v ↦ by
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    calc ‖v.re • L 1 + v.im • L Complex.I‖ ≤ |v.re| * ‖L 1‖ + |v.im| * ‖L Complex.I‖ := by
          simpa [norm_smul] using norm_add_le (v.re • L 1) (v.im • L Complex.I)
      _ ≤ (‖L 1‖ + ‖L Complex.I‖) * ‖v‖ := by
          nlinarith [Complex.abs_re_le_norm v, Complex.abs_im_le_norm v,
            norm_nonneg (L 1), norm_nonneg (L Complex.I)]

private lemma norm_fderiv_fderiv_le_iteratedFDeriv_two (w : ℂ → ℝ) (x : ℂ) :
    ‖fderiv ℝ (fderiv ℝ w) x‖ ≤ ‖iteratedFDeriv ℝ 2 w x‖ :=
  opNorm_le_bound _ (norm_nonneg _) fun v₁ ↦ opNorm_le_bound _ (by positivity) fun v₂ ↦ by
    rw [show fderiv ℝ (fderiv ℝ w) x v₁ v₂ = iteratedFDeriv ℝ 2 w x ![v₁, v₂] by
      simpa using (iteratedFDeriv_two_apply w x ![v₁, v₂]).symm]
    simpa [Fin.prod_univ_two, mul_assoc] using (iteratedFDeriv ℝ 2 w x).le_opNorm ![v₁, v₂]

private lemma norm_iteratedFDeriv_two_sub_le (u v : ℂ → ℝ) (x : ℂ) :
    ‖iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 v x‖ ≤
      ‖fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x‖ :=
  ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) fun m ↦ by
    rw [show (iteratedFDeriv ℝ 2 u x - iteratedFDeriv ℝ 2 v x) m =
        (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x) (m 0) (m 1) by
      simp only [sub_apply, iteratedFDeriv_two_apply], Fin.prod_univ_two, ← mul_assoc]
    exact (fderiv ℝ (fderiv ℝ u) x - fderiv ℝ (fderiv ℝ v) x).le_opNorm₂ (m 0) (m 1)

private lemma holderWith_half_of_holderWith_norm_le {h : ℂ → ℝ} {K α : ℝ≥0} {δ : ℝ}
    (hδ : 0 ≤ δ) (hH : HolderWith K α h) (hN : ∀ x, ‖h x‖ ≤ δ) :
    HolderWith (Real.sqrt (2 * (K : ℝ) * δ)).toNNReal (α / 2) h :=
  holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
    have h1 : dist (h x) (h y) ≤ 2 * δ :=
      (dist_le_norm_add_norm (h x) (h y)).trans (by linarith [hN x, hN y])
    have hsq : dist (h x) (h y) ^ 2 ≤ (2 * (K : ℝ) * δ) * dist x y ^ (α : ℝ) := by
      rw [sq]
      exact (mul_le_mul h1 (hH.dist_le x y) dist_nonneg (by positivity)).trans_eq (by ring)
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq dist_nonneg, Real.sqrt_mul (by positivity),
      show Real.sqrt (dist x y ^ (α : ℝ)) = dist x y ^ ((α / 2 : ℝ≥0) : ℝ) by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul dist_nonneg]; simp [div_eq_mul_inv]] at hsqrt
    exact hsqrt

private lemma exists_tendstoUniformlyOn_of_uniformCauchy {X E : Type*} [NormedAddCommGroup E]
    [CompleteSpace E] {F : ℕ → X → E} {s : Set X}
    (hC : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ s, ‖F m x - F n x‖ < ε) :
    ∃ G : X → E, TendstoUniformlyOn F G atTop s := by
  classical
  have hpt : ∀ x ∈ s, ∃ y : E, Tendsto (fun n ↦ F n x) atTop (𝓝 y) := fun x hx ↦
    cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := hC ε hε
      exact ⟨N, fun m hm n hn ↦ by rw [dist_eq_norm]; exact hN m hm n hn x hx⟩)
  refine ⟨fun x ↦ if hx : x ∈ s then (hpt x hx).choose else 0,
    Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hC (ε / 2) (half_pos hε)
  refine eventually_atTop.mpr ⟨N, fun n hn x hx ↦ ?_⟩
  have hlim : Tendsto (fun m ↦ F m x) atTop (𝓝 (if hx : x ∈ s then (hpt x hx).choose else 0)) := by
    simpa only [dite_eq_left hx] using (hpt x hx).choose_spec
  have hle : dist (if hx : x ∈ s then (hpt x hx).choose else 0) (F n x) ≤ ε / 2 :=
    le_of_tendsto (hlim.dist tendsto_const_nhds) (eventually_atTop.mpr ⟨N, fun m hm ↦ by
      rw [dist_eq_norm]; exact (hN m hm n hn x hx).le⟩)
  linarith

/-- Convolution with `planarNewtonianKernel` distributes over subtraction of continuous compactly
supported real-valued functions on `ℂ`. -/
theorem planarNewtonianKernel_conv_sub_eq {f₁ f₂ : ℂ → ℝ}
    (h₁ : Continuous f₁) (hc₁ : HasCompactSupport f₁)
    (h₂ : Continuous f₂) (hc₂ : HasCompactSupport f₂) :
    planarNewtonianKernel ⋆ (f₁ - f₂) =
      planarNewtonianKernel ⋆ f₁ - planarNewtonianKernel ⋆ f₂ := funext fun w ↦ by
  simp only [Pi.sub_apply, convolution_def]
  rw [← integral_sub
    (hc₁.convolutionExists_right (lsmul ℝ ℝ) locallyIntegrable_planarNewtonianKernel h₁ w)
    (hc₂.convolutionExists_right (lsmul ℝ ℝ) locallyIntegrable_planarNewtonianKernel h₂ w)]
  exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_sub])

private lemma support_sub_subset_of_subset {f₁ f₂ : ℂ → ℝ} {s : Set ℂ}
    (h₁ : Function.support f₁ ⊆ s) (h₂ : Function.support f₂ ⊆ s) :
    Function.support (f₁ - f₂) ⊆ s := fun z hz ↦ by
  by_contra hnot
  exact hz (by simp [Function.notMem_support.mp fun h ↦ hnot (h₁ h),
    Function.notMem_support.mp fun h ↦ hnot (h₂ h)])

/-- Smooth mollifications of a Hölder source yield uniformly convergent first and second
derivatives of the planar Newtonian potential on any closed disc `closedBall c (R + 1)`. -/
private lemma planarNewtonianKernel_mollified_limits {α H : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c : ℂ} {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) {f : ℂ → ℝ} {g : ℕ → ℂ → ℝ}
    (hs : Function.support f ⊆ closedBall c r) (hf : HolderWith H α f)
    (hgsmooth : ∀ n, ContDiff ℝ ∞ (g n)) (hgs : ∀ n, Function.support (g n) ⊆ closedBall c (r + 1))
    (hgH : ∀ n, HolderWith H α (g n)) (hglim : TendstoUniformly g f atTop) :
    let u := planarNewtonianKernel ⋆ f
    let un := fun n ↦ planarNewtonianKernel ⋆ g n
    ContDiffOn ℝ 2 u (ball c (R + 1)) ∧ (∀ x ∈ ball c (R + 1), Δ u x = -f x) ∧
    (∀ x ∈ closedBall c R, Tendsto (fun n ↦ fderiv ℝ (un n) x) atTop (𝓝 (fderiv ℝ u x))) ∧
    (∀ x ∈ closedBall c R,
      Tendsto (fun n ↦ iteratedFDeriv ℝ 2 (un n) x) atTop (𝓝 (iteratedFDeriv ℝ 2 u x))) := by
  intro u un
  have hgc (n : ℕ) : HasCompactSupport (g n) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c (r + 1)) (hgs n)
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r) hs
  have hun_smooth (n : ℕ) : ContDiff ℝ ∞ (un n) :=
    contDiff_planarNewtonianKernel_convolution (hgsmooth n) (hgc n)
  have hdiff_un (m n : ℕ) : un m - un n = planarNewtonianKernel ⋆ (g m - g n) :=
    (planarNewtonianKernel_conv_sub_eq (hgsmooth m).continuous (hgc m)
      (hgsmooth n).continuous (hgc n)).symm
  have hpair_bd {δ : ℝ} (hδ : 0 < δ) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ z, ‖(g m - g n) z‖ ≤ δ := by
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hglim) (δ / 2) (half_pos hδ))
    exact ⟨N, fun m hm n hn z ↦ by
      rw [Pi.sub_apply, ← dist_eq_norm]
      exact (dist_triangle (g m z) (f z) (g n z)).trans (by
        rw [dist_comm (g m z)]; linarith [(hN m hm z).le, (hN n hn z).le])⟩
  have hun_pt (x : ℂ) (hx : x ∈ closedBall c (R + 1)) :
      Tendsto (fun n ↦ un n x) atTop (𝓝 (u x)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    let I0 := ∫ z, ‖(closedBall (0 : ℂ) ((r + 1) + (R + 1))).indicator planarNewtonianKernel z‖
    have hI0 : 0 ≤ I0 := integral_nonneg fun _ ↦ norm_nonneg _
    obtain ⟨N, hN⟩ := eventually_atTop.mp
      ((Metric.tendstoUniformly_iff.mp hglim) (ε / (I0 + 1)) (by positivity))
    refine ⟨N, fun n hn ↦ ?_⟩
    have hsub_eq := congrFun (planarNewtonianKernel_conv_sub_eq (hgsmooth n).continuous (hgc n)
      (hf.continuous hα) hfc) x
    simp only [Pi.sub_apply] at hsub_eq
    dsimp only [un, u]
    rw [dist_eq_norm, ← hsub_eq]
    have hbd (z : ℂ) : ‖(g n - f) z‖ ≤ ε / (I0 + 1) := by
      have h := hN n hn z; rw [dist_comm, dist_eq_norm] at h; exact h.le
    calc ‖(planarNewtonianKernel ⋆ (g n - f)) x‖ ≤ I0 * (ε / (I0 + 1)) :=
          norm_planarNewtonianKernel_convolution_le
            (support_sub_subset_of_subset (hgs n)
              (hs.trans (closedBall_subset_closedBall (by linarith))))
            hbd hx
      _ < (I0 + 1) * (ε / (I0 + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hD1_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ closedBall c (R + 1),
      ‖fderiv ℝ (un m) x - fderiv ℝ (un n) x‖ < ε := fun ε hε ↦ by
    let B1 : ℝ := 4 * ((r + 1) + (R + 1)) + 1
    obtain ⟨N, hN⟩ := hpair_bd (δ := ε / B1) (by positivity)
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    rw [← fderiv_sub ((hun_smooth m).differentiable (by simp) x)
      ((hun_smooth n).differentiable (by simp) x), hdiff_un m n]
    have hgm_sub : ContDiff ℝ 1 (g m - g n) :=
      ((hgsmooth m).sub (hgsmooth n)).of_le (by simp)
    have h1I := abs_fderiv_planarNewtonianKernel_convolution_apply_one_le_and_apply_I_le
      hgm_sub (by linarith) (by linarith)
      (support_sub_subset_of_subset (hgs m) (hgs n)) (hN m hm n hn) hx
    calc ‖fderiv ℝ (planarNewtonianKernel ⋆ (g m - g n)) x‖
        ≤ ‖fderiv ℝ (planarNewtonianKernel ⋆ (g m - g n)) x 1‖ +
          ‖fderiv ℝ (planarNewtonianKernel ⋆ (g m - g n)) x I‖ := norm_clm_complex_le _
      _ ≤ 2 * ((r + 1) + (R + 1)) * (ε / B1) + 2 * ((r + 1) + (R + 1)) * (ε / B1) := by
          simpa only [Real.norm_eq_abs] using add_le_add h1I.1 h1I.2
      _ < B1 * (ε / B1) := by nlinarith [div_pos hε (by positivity : 0 < B1)]
      _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨C₂, hC₂⟩ :=
    TauCeti.exists_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
      (half_pos hα) (lt_trans (NNReal.half_lt_self hα.ne') hα1) c
      (r := r + 1) (R := R + 1) (by linarith) (by linarith)
  have hD2_cauchy : ∀ ε > 0, ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ x ∈ closedBall c (R + 1),
      ‖fderiv ℝ (fderiv ℝ (un m)) x - fderiv ℝ (fderiv ℝ (un n)) x‖ < ε := fun ε hε ↦ by
    let C2p : ℝ := (C₂ : ℝ) + 1; let η : ℝ := ε / (2 * C2p)
    let δ : ℝ := min (η / 2) (η ^ 2 / (4 * (2 * (H : ℝ)) + 1))
    have hη : 0 < η := by positivity
    have hδ : 0 < δ := lt_min (half_pos hη) (by positivity)
    obtain ⟨N, hN⟩ := hpair_bd hδ
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    have hfd2_sub : fderiv ℝ (fderiv ℝ (un m)) x - fderiv ℝ (fderiv ℝ (un n)) x =
        fderiv ℝ (fderiv ℝ (planarNewtonianKernel ⋆ (g m - g n))) x := by
      rw [← hdiff_un m n,
        show fderiv ℝ (un m - un n) = fderiv ℝ (un m) - fderiv ℝ (un n) from funext fun y ↦
          fderiv_sub ((hun_smooth m).differentiable (by simp) y)
            ((hun_smooth n).differentiable (by simp) y),
        fderiv_sub (((hun_smooth m).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)
          (((hun_smooth n).fderiv_right (m := 1) (by simp)).differentiable one_ne_zero x)]
    have hgm_smooth : ContDiff ℝ ∞ (g m - g n) := (hgsmooth m).sub (hgsmooth n)
    have hS2 := (hC₂ hgm_smooth (support_sub_subset_of_subset (hgs m) (hgs n))
      (holderWith_half_of_holderWith_norm_le hδ.le
        (holderOnWith_univ.mp (((hgH m).holderOnWith univ).sub ((hgH n).holderOnWith univ)))
        (hN m hm n hn))
      (fun z ↦ by rw [Real.coe_toNNReal _ hδ.le]; exact hN m hm n hn z)).2 x hx
    have hsqrt_le : Real.sqrt (2 * ((H + H : ℝ≥0) : ℝ) * δ) ≤ η :=
      Real.sqrt_le_iff.mpr ⟨hη.le,
        (mul_le_mul (by push_cast; linarith [H.coe_nonneg]) (min_le_right _ _) hδ.le
          (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))⟩
    rw [hfd2_sub]
    calc ‖fderiv ℝ (fderiv ℝ (planarNewtonianKernel ⋆ (g m - g n))) x‖
        ≤ ‖iteratedFDeriv ℝ 2 (planarNewtonianKernel ⋆ (g m - g n)) x‖ :=
          norm_fderiv_fderiv_le_iteratedFDeriv_two _ x
      _ ≤ (C₂ : ℝ) * (Real.sqrt (2 * ((H + H : ℝ≥0) : ℝ) * δ) + δ) := by
          simpa only [NNReal.coe_mul, NNReal.coe_add, Real.coe_toNNReal _ (Real.sqrt_nonneg _),
            Real.coe_toNNReal _ hδ.le] using hS2
      _ ≤ (C₂ : ℝ) * (η + η / 2) := by gcongr; exact min_le_left _ _
      _ < C2p * (2 * η) := by dsimp only [C2p]; nlinarith [C₂.coe_nonneg, hη]
      _ = ε := by dsimp [η]; field_simp [(by positivity : C2p ≠ 0)]
  obtain ⟨G₁, hG₁⟩ := exists_tendstoUniformlyOn_of_uniformCauchy hD1_cauchy
  obtain ⟨G₂, hG₂⟩ := exists_tendstoUniformlyOn_of_uniformCauchy hD2_cauchy
  have hG₂_cont : ContinuousOn G₂ (closedBall c (R + 1)) := hG₂.continuousOn
    ((Eventually.of_forall fun n ↦
      (((hun_smooth n).fderiv_right (m := 1) (by simp)).continuous_fderiv
        one_ne_zero).continuousOn).frequently)
  have hDer1 (x : ℂ) (hx : x ∈ ball c (R + 1)) : HasFDerivAt u (G₁ x) x :=
    hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hG₁.mono ball_subset_closedBall)
      (fun n y _ ↦ ((hun_smooth n).differentiable (by simp) y).hasFDerivAt)
      (fun y hy ↦ hun_pt y (ball_subset_closedBall hy)) hx
  have hDer2 (x : ℂ) (hx : x ∈ ball c (R + 1)) : HasFDerivAt (fderiv ℝ u) (G₂ x) x :=
    (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball (hG₂.mono ball_subset_closedBall)
      (fun n y _ ↦ (((hun_smooth n).fderiv_right (m := 1) (by simp)).differentiable
        one_ne_zero y).hasFDerivAt)
      (fun y hy ↦ hG₁.tendsto_at (ball_subset_closedBall hy)) hx).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hx) fun y hy ↦ (hDer1 y hy).fderiv)
  have hsub : closedBall c R ⊆ ball c (R + 1) := closedBall_subset_ball (by linarith)
  refine ⟨?_, fun x hx ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    refine ⟨fun x hx ↦ (hDer1 x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball]
    exact ⟨fun x hx ↦ (hDer2 x hx).differentiableAt.differentiableWithinAt, by simp,
      contDiffOn_zero.mpr ((hG₂_cont.mono ball_subset_closedBall).congr fun x hx ↦
        (hDer2 x hx).fderiv)⟩
  · have hL : Tendsto (fun n ↦ Δ (un n) x) atTop (𝓝 (Δ u x)) := by
      simp_rw [TauCeti.laplacian_eq_traceL _ x]; rw [(hDer2 x hx).fderiv]
      exact (ContinuousLinearMap.continuous _).continuousAt.tendsto.comp
        (hG₂.tendsto_at (ball_subset_closedBall hx))
    have hR' : Tendsto (fun n ↦ Δ (un n) x) atTop (𝓝 (-f x)) := by
      have heq : (fun n ↦ Δ (un n) x) = fun n ↦ -g n x := funext fun n ↦ by
        simpa [un] using congrFun (laplacian_planarNewtonianKernel_convolution
          ((hgsmooth n).of_le (by simp)) (hgc n)) x
      rw [heq]; exact (hglim.tendsto_at x).neg
    exact tendsto_nhds_unique hL hR'
  · rw [(hDer1 x (hsub hx)).fderiv]; exact hG₁.tendsto_at (ball_subset_closedBall (hsub hx))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_iteratedFDeriv_two_sub_le (un n) u x) ?_
    rw [(hDer2 x (hsub hx)).fderiv]
    exact tendsto_iff_norm_sub_tendsto_zero.mp (hG₂.tendsto_at (ball_subset_closedBall (hsub hx)))

/-- **Global $C^{2,\alpha}$ regularity, Poisson equation, and uniform fixed-disc Schauder estimates
for planar Newtonian potentials of Hölder sources.** -/
theorem exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
    {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1) (c : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ {f : ℂ → ℝ} {H M : ℝ≥0},
      Function.support f ⊆ closedBall c r → HolderWith H α f → (∀ x, ‖f x‖ ≤ M) →
      let u := planarNewtonianKernel ⋆ f
      ContDiff ℝ 2 u ∧ Δ u = -f ∧
      HolderOnWith (C * (H + M)) α (iteratedFDeriv ℝ 2 u) (closedBall c R) ∧
      (∀ x ∈ closedBall c R, ‖iteratedFDeriv ℝ 2 u x‖ ≤ C * (H + M)) ∧
      HolderOnWith (C * (H + M)) α (fderiv ℝ u) (closedBall c R) ∧
      (∀ x ∈ closedBall c R, ‖fderiv ℝ u x‖ ≤ C * M) ∧
      (∀ x ∈ closedBall c R, ‖u x‖ ≤ C * M) := by
  obtain ⟨C₀, hC₀⟩ :=
    TauCeti.exists_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
      hα hα1 c (by linarith : 0 ≤ r + 1) hR
  let J : ℝ≥0 :=
    (∫ z, ‖(closedBall (0 : ℂ) (r + R)).indicator planarNewtonianKernel z‖).toNNReal
  let K₁ : ℝ≥0 := (4 * (r + 1 + R)).toNNReal
  let C : ℝ≥0 := max C₀ (max K₁ J)
  have hC0 : C₀ ≤ C := le_max_left _ _
  have hKC : K₁ ≤ C := (le_max_left K₁ J).trans (le_max_right C₀ _)
  have hJC : J ≤ C := (le_max_right K₁ J).trans (le_max_right C₀ _)
  refine ⟨C, fun {f H M} hs hf hM ↦ ?_⟩; intro u
  obtain ⟨g, hgsmooth, hgs, hgH, hgM, hglim⟩ :=
    exists_contDiff_support_subset_holderWith_tendstoUniformly hα hf hM hs
  have hloc (x : ℂ) : ContDiffAt ℝ 2 u x ∧ Δ u x = -f x := by
    obtain ⟨hcd, hΔ, -⟩ := planarNewtonianKernel_mollified_limits hα hα1 hr
      (dist_nonneg (x := x) (y := c)) hs hf hgsmooth hgs hgH hglim
    have hx : x ∈ ball c (dist x c + 1) := by rw [mem_ball]; linarith
    exact ⟨hcd.contDiffAt (isOpen_ball.mem_nhds hx), hΔ x hx⟩
  obtain ⟨_, _, hD1_lim, hD2_lim⟩ :=
    planarNewtonianKernel_mollified_limits hα hα1 hr hR hs hf hgsmooth hgs hgH hglim
  have hSn (n : ℕ) := hC₀ (hgsmooth n) (hgs n) (hgH n) (hgM n)
  refine ⟨contDiff_iff_contDiffAt.mpr fun x ↦ (hloc x).1, funext fun x ↦ (hloc x).2,
    HolderOnWith.of_dist_le fun x hx y hy ↦ (le_of_tendsto ((hD2_lim x hx).dist (hD2_lim y hy))
      (Eventually.of_forall fun n ↦ (hSn n).1.dist_le hx hy)).trans (by gcongr),
    fun x hx ↦ (by simpa only [NNReal.coe_mul, NNReal.coe_add] using
      le_of_tendsto (hD2_lim x hx).norm (Eventually.of_forall fun n ↦ (hSn n).2 x hx) :
      ‖iteratedFDeriv ℝ 2 u x‖ ≤ (C₀ : ℝ) * ((H : ℝ) + M)).trans (by gcongr),
    HolderOnWith.of_dist_le fun x hx y hy ↦ ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hstep (n : ℕ) : dist (fderiv ℝ (planarNewtonianKernel ⋆ g n) x)
        (fderiv ℝ (planarNewtonianKernel ⋆ g n) y) ≤ ((K₁ * H : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
      have h1I := holderOnWith_fderiv_planarNewtonianKernel_convolution_apply_one_and_apply_I
        hα (hgH n) ((hgsmooth n).of_le (by simp)) (by linarith) hR (hgs n)
      rw [dist_eq_norm]
      calc ‖fderiv ℝ (planarNewtonianKernel ⋆ g n) x - fderiv ℝ (planarNewtonianKernel ⋆ g n) y‖
          ≤ dist (fderiv ℝ (planarNewtonianKernel ⋆ g n) x 1)
              (fderiv ℝ (planarNewtonianKernel ⋆ g n) y 1) +
            dist (fderiv ℝ (planarNewtonianKernel ⋆ g n) x I)
              (fderiv ℝ (planarNewtonianKernel ⋆ g n) y I) := by
            simpa [dist_eq_norm] using norm_clm_complex_le
              (fderiv ℝ (planarNewtonianKernel ⋆ g n) x - fderiv ℝ (planarNewtonianKernel ⋆ g n) y)
        _ ≤ ((2 * (r + 1 + R)).toNNReal * H : ℝ≥0) * dist x y ^ (α : ℝ) +
            ((2 * (r + 1 + R)).toNNReal * H : ℝ≥0) * dist x y ^ (α : ℝ) :=
          add_le_add (h1I.1.dist_le hx hy) (h1I.2.dist_le hx hy)
        _ = ((K₁ * H : ℝ≥0) : ℝ) * dist x y ^ (α : ℝ) := by
          simp only [K₁, NNReal.coe_mul, Real.coe_toNNReal _ (by linarith : 0 ≤ 2 * (r + 1 + R)),
            Real.coe_toNNReal _ (by linarith : 0 ≤ 4 * (r + 1 + R))]; ring
    exact (le_of_tendsto ((hD1_lim x hx).dist (hD1_lim y hy))
      (Eventually.of_forall hstep)).trans (by gcongr; exact le_self_add)
  · have hstep (n : ℕ) : ‖fderiv ℝ (planarNewtonianKernel ⋆ g n) x‖ ≤ (K₁ : ℝ) * M := by
      have h1I := abs_fderiv_planarNewtonianKernel_convolution_apply_one_le_and_apply_I_le
        ((hgsmooth n).of_le (by simp)) (by linarith) hR (hgs n) (hgM n) hx
      calc ‖fderiv ℝ (planarNewtonianKernel ⋆ g n) x‖
          ≤ 2 * (r + 1 + R) * M + 2 * (r + 1 + R) * M := (norm_clm_complex_le _).trans
            (by simpa only [Real.norm_eq_abs] using add_le_add h1I.1 h1I.2)
        _ = (K₁ : ℝ) * M := by
            simp only [K₁, Real.coe_toNNReal _ (by linarith : 0 ≤ 4 * (r + 1 + R))]; ring
    exact (le_of_tendsto (hD1_lim x hx).norm (Eventually.of_forall hstep)).trans (by gcongr)
  · have hJ_eq : (J : ℝ) =
        ∫ z, ‖(closedBall (0 : ℂ) (r + R)).indicator planarNewtonianKernel z‖ :=
      Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)
    exact ((norm_planarNewtonianKernel_convolution_le hs hM hx).trans_eq
      (by rw [← hJ_eq])).trans (by gcongr)

/-- Directional derivatives commute with convolution against the planar Newtonian kernel for `C¹`
compactly supported sources. -/
theorem fderiv_planarNewtonianKernel_convolution_apply_eq {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f)
    (hc : HasCompactSupport f) (v : ℂ) :
    (fun w ↦ fderiv ℝ (planarNewtonianKernel ⋆ f) w v) =
      planarNewtonianKernel ⋆ (fun z ↦ fderiv ℝ f z v) := funext fun w ↦ by
  rw [(hc.hasFDerivAt_convolution_right (lsmul ℝ ℝ) locallyIntegrable_planarNewtonianKernel
      hf w).fderiv,
    convolution_precompR_apply _ locallyIntegrable_planarNewtonianKernel (hc.fderiv ℝ)
      (hf.continuous_fderiv one_ne_zero)]

/-- Coordinate partial derivatives on `EuclideanSpace ℝ (Fin 2)` commute with the planar Newtonian
potential transported via `e2C`. -/
theorem partialDeriv_planarNewtonianKernel_convolution_comp_e2C
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g)
    (i : Fin 2) :
    partialDeriv i (fun x ↦ (planarNewtonianKernel ⋆ (g ∘ e2C.symm)) (e2C x)) =
      fun x ↦ (planarNewtonianKernel ⋆ ((partialDeriv i g) ∘ e2C.symm)) (e2C x) := by
  have hg' : ContDiff ℝ 1 (g ∘ e2C.symm) := hg.comp e2C.symm.toContinuousLinearMap.contDiff
  have hc' : HasCompactSupport (g ∘ e2C.symm) := hc.comp_homeomorph e2C.symm.toHomeomorph
  funext x
  match i with
  | 0 =>
    rw [partialDeriv_zero_comp_e2C,
      congrFun (fderiv_planarNewtonianKernel_convolution_apply_eq hg' hc' 1) (e2C x)]
    congr 1; funext z; exact fderiv_comp_e2C_symm_one g z
  | 1 =>
    rw [partialDeriv_one_comp_e2C,
      congrFun (fderiv_planarNewtonianKernel_convolution_apply_eq hg' hc' Complex.I) (e2C x)]
    congr 1; funext z; exact fderiv_comp_e2C_symm_I g z

private lemma contDiff_of_apply_one_and_I {n : WithTop ℕ∞} {F : ℂ → ℂ →L[ℝ] ℝ}
    (h1 : ContDiff ℝ n fun w ↦ F w 1) (hI : ContDiff ℝ n fun w ↦ F w Complex.I) :
    ContDiff ℝ n F := by
  have hEq : F = fun w ↦ F w 1 • innerSL ℝ (1 : ℂ) + F w Complex.I • innerSL ℝ Complex.I := by
    funext w; ext v
    have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by apply Complex.ext <;> simp
    conv_lhs => rw [hv, map_add, map_smul, map_smul]
    simp [Complex.inner]; ring
  rw [hEq]; exact (h1.smul contDiff_const).add (hI.smul contDiff_const)

/-- **Higher-order regularity of the planar Newtonian potential.** If `f : ℂ → ℝ` is `C^m` with
compact support and `α`-Hölder `m`-th Fréchet derivative (`0 < α < 1`), then
`planarNewtonianKernel ⋆ f` is `C^(m + 2)` on `ℂ`. -/
theorem contDiff_add_two_planarNewtonianKernel_convolution {m : ℕ} {α H : ℝ≥0}
    (hα : 0 < α) (hα1 : α < 1) {f : ℂ → ℝ} (hf : ContDiff ℝ m f) (hc : HasCompactSupport f)
    (hH : HolderWith H α (iteratedFDeriv ℝ m f)) :
    ContDiff ℝ (m + 2) (planarNewtonianKernel ⋆ f) := by
  induction m generalizing f H with
  | zero =>
    obtain ⟨r, hr, hsub⟩ := hc.isCompact.isBounded.subset_closedBall_lt 0 (0 : ℂ)
    obtain ⟨M, hM⟩ := hf.continuous.bounded_above_of_compact_support hc
    have hfH : HolderWith H α f := holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦
      (by rw [dist_eq_norm, dist_eq_norm,
            show f x - f y = (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y) Fin.elim0 by
              simp [iteratedFDeriv_zero_apply]]
          simpa using (iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 f y).le_opNorm Fin.elim0 :
        dist (f x) (f y) ≤ dist (iteratedFDeriv ℝ 0 f x) (iteratedFDeriv ℝ 0 f y)).trans
        (hH.dist_le x y)
    obtain ⟨_, hC⟩ :=
      exists_contDiff_holderOnWith_iteratedFDeriv_two_planarNewtonianKernel_convolution
        hα hα1 0 hr.le le_rfl
    simpa using (hC ((subset_tsupport f).trans hsub) hfH fun x ↦
      (hM x).trans (Real.le_coe_toNNReal M)).1
  | succ m ih =>
    have hf1 : ContDiff ℝ 1 f := hf.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))
    have hdir (v : ℂ) : ContDiff ℝ (m + 2) (fun w ↦ fderiv ℝ (planarNewtonianKernel ⋆ f) w v) := by
      rw [fderiv_planarNewtonianKernel_convolution_apply_eq hf1 hc v]
      let fv : ℂ → ℝ := fun z ↦ fderiv ℝ f z v
      have hHv : HolderWith (‖v‖₊ * H) α (iteratedFDeriv ℝ m fv) :=
        holderOnWith_univ.mp <| HolderOnWith.of_dist_le fun x _ y _ ↦ by
          rw [dist_eq_norm]
          have hnorm : ‖iteratedFDeriv ℝ m fv x - iteratedFDeriv ℝ m fv y‖ ≤
              ‖v‖ * ‖iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y‖ :=
            ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun u ↦ by
              have hval (z : ℂ) : iteratedFDeriv ℝ m fv z u =
                  iteratedFDeriv ℝ (m + 1) f z (Fin.snoc u v) := by
                rw [iteratedFDeriv_succ_apply_right, Fin.init_snoc, Fin.snoc_last]
                exact congrArg (fun M ↦ M u)
                  ((ContinuousLinearMap.apply ℝ ℝ v).iteratedFDeriv_comp_left
                    ((hf.fderiv_right (m := m) (by norm_cast)).contDiffAt (x := z)) le_rfl)
              simp only [sub_apply, hval]
              have hle := (iteratedFDeriv ℝ (m + 1) f x - iteratedFDeriv ℝ (m + 1) f y).le_opNorm
                (Fin.snoc u v)
              simp only [sub_apply] at hle
              exact hle.trans_eq (by
                rw [Fin.prod_univ_castSucc]; simp only [Fin.snoc_castSucc, Fin.snoc_last]; ring)
          exact hnorm.trans (by
            rw [← dist_eq_norm]
            exact (mul_le_mul_of_nonneg_left (hH.dist_le x y) (norm_nonneg v)).trans_eq
              (by push_cast; ring))
      exact ih ((hf.fderiv_right (m := m) (by norm_cast)).clm_apply contDiff_const)
        (hc.fderiv_apply (𝕜 := ℝ) v) hHv
    rw [show ((m + 1 : ℕ) : WithTop ℕ∞) + 2 = ((m + 2 : ℕ) : WithTop ℕ∞) + 1 by push_cast; ring]
    exact contDiff_succ_iff_fderiv.mpr
      ⟨(contDiff_planarNewtonianKernel_convolution hf1 hc).differentiable one_ne_zero, by simp,
        contDiff_of_apply_one_and_I (hdir 1) (hdir Complex.I)⟩

end PlanarSchauder

/-! ### Planar Newtonian Potential: $C^{1,\gamma}$ Regularity for Bounded Measurable Data -/

section PlanarBoundedC1Gamma

private lemma fderiv_planarNewtonianKernel_apply_eq_re (z v : ℂ) :
    fderiv ℝ planarNewtonianKernel z v = -(2 * Real.pi)⁻¹ * (z⁻¹ * v).re := by
  rw [fderiv_planarNewtonianKernel_apply]
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [show z⁻¹ = starRingEnd ℂ z / ((‖z‖ ^ 2 : ℝ) : ℂ) by
        rw [Complex.inv_def, Complex.normSq_eq_norm_sq, div_eq_mul_inv, Complex.ofReal_inv],
      div_mul_eq_mul_div, Complex.div_ofReal_re, mul_comm (starRingEnd ℂ z) v, ← Complex.inner,
      real_inner_comm]
    ring

private lemma norm_fderiv_planarNewtonianKernel_sub_le {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) :
    ‖fderiv ℝ planarNewtonianKernel a - fderiv ℝ planarNewtonianKernel b‖ ≤
      (2 * Real.pi)⁻¹ * (‖a - b‖ / (‖a‖ * ‖b‖)) :=
  opNorm_le_bound _ (by positivity) fun v ↦ by
    rw [sub_apply, fderiv_planarNewtonianKernel_apply_eq_re,
      fderiv_planarNewtonianKernel_apply_eq_re,
      show -(2 * Real.pi)⁻¹ * (a⁻¹ * v).re - -(2 * Real.pi)⁻¹ * (b⁻¹ * v).re =
        -(2 * Real.pi)⁻¹ * ((a⁻¹ - b⁻¹) * v).re by rw [sub_mul, Complex.sub_re]; ring,
      Real.norm_eq_abs, abs_mul, abs_neg, abs_inv, abs_of_pos (mul_pos two_pos Real.pi_pos)]
    have hinv : ‖a⁻¹ - b⁻¹‖ = ‖a - b‖ / (‖a‖ * ‖b‖) := by
      rw [inv_sub_inv ha hb, norm_div, norm_sub_rev, norm_mul]
    calc (2 * Real.pi)⁻¹ * |((a⁻¹ - b⁻¹) * v).re|
        ≤ (2 * Real.pi)⁻¹ * (‖a⁻¹ - b⁻¹‖ * ‖v‖) := by
          gcongr; exact (Complex.abs_re_le_norm _).trans_eq (norm_mul _ _)
      _ = (2 * Real.pi)⁻¹ * (‖a - b‖ / (‖a‖ * ‖b‖)) * ‖v‖ := by rw [hinv]; ring

private lemma integrable_of_aestronglyMeasurable_support_bounded {f : ℂ → ℝ} {c : ℂ} {r : ℝ}
    {M : ℝ≥0} (hf : AEStronglyMeasurable f volume) (hs : Function.support f ⊆ closedBall c r)
    (hM : ∀ x, |f x| ≤ M) : Integrable f volume :=
  ((integrableOn_const (C := (M : ℝ)) (hs := measure_closedBall_lt_top.ne)).integrable_indicator
    measurableSet_closedBall).mono' hf (.of_forall fun x ↦ by
      by_cases hx : x ∈ closedBall c r
      · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hM x
      · rw [indicator_of_notMem hx, Function.notMem_support.mp fun h ↦ hx (hs h), norm_zero])

private lemma integrable_fderiv_planarNewtonianKernel_smul_sub {f : ℂ → ℝ} {c : ℂ} {r : ℝ}
    {M : ℝ≥0} (hf : AEStronglyMeasurable f volume) (hs : Function.support f ⊆ closedBall c r)
    (hM : ∀ x, |f x| ≤ M) (w : ℂ) :
    Integrable (fun z ↦ f (w - z) • fderiv ℝ planarNewtonianKernel z) volume := by
  let Rw : ℝ := r + dist w c
  have hK : Integrable ((closedBall (0 : ℂ) Rw).indicator (fderiv ℝ planarNewtonianKernel))
      volume := (locallyIntegrable_fderiv_planarNewtonianKernel.integrableOn_isCompact
    (isCompact_closedBall 0 Rw)).integrable_indicator measurableSet_closedBall
  refine (hK.norm.const_mul (M : ℝ)).mono'
    ((hf.comp_quasiMeasurePreserving
        (Measure.measurePreserving_sub_left volume w).quasiMeasurePreserving).smul
      (measurable_fderiv ℝ planarNewtonianKernel).aestronglyMeasurable)
    (.of_forall fun z ↦ ?_)
  by_cases hz : z ∈ closedBall (0 : ℂ) Rw
  · rw [norm_smul, Real.norm_eq_abs, indicator_of_mem hz]
    exact mul_le_mul_of_nonneg_right (hM _) (norm_nonneg _)
  · have hfz : f (w - z) = 0 := Function.notMem_support.mp fun h ↦ hz <| by
      rw [mem_closedBall_zero_iff, show ‖z‖ = dist w (w - z) by simp]
      exact (dist_triangle w c (w - z)).trans
        (by rw [dist_comm c]; linarith [mem_closedBall.mp (hs h)])
    rw [hfz, zero_smul, norm_zero]; positivity

private lemma continuous_planarNewtonianKernel_convolution_of_bounded {f : ℂ → ℝ} {c : ℂ} {r : ℝ}
    {M : ℝ≥0} (hf : AEStronglyMeasurable f volume) (hs : Function.support f ⊆ closedBall c r)
    (hM : ∀ x, |f x| ≤ M) : Continuous (planarNewtonianKernel ⋆ f) :=
  continuous_iff_continuousAt.mpr fun w₀ ↦ by
    let R₀ : ℝ := dist w₀ c + 1
    let K_T := (closedBall (0 : ℂ) (r + R₀)).indicator planarNewtonianKernel
    have hKT : Integrable K_T volume := integrable_indicator_planarNewtonianKernel (r + R₀)
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
      (by simpa using (hKT.tendsto_integral_norm_translate_sub tendsto_id).const_mul (M : ℝ))
    filter_upwards [ball_mem_nhds w₀ zero_lt_one] with w hw
    have hwR : w ∈ closedBall c R₀ :=
      mem_closedBall.mpr ((dist_triangle w w₀ c).trans (by linarith [mem_ball.mp hw]))
    have hconv_eq (x : ℂ) (hx : x ∈ closedBall c R₀) :
        (planarNewtonianKernel ⋆ f) x = ∫ z, K_T (x - z) * f z := by
      rw [planarNewtonianKernel_convolution_eq_indicator hs hx]
      simpa only [smul_eq_mul, sub_sub_cancel] using
        (integral_sub_left_eq_self (fun z ↦ K_T z * f (x - z)) volume x).symm
    have hint (x : ℂ) : Integrable (fun z ↦ K_T (x - z) * f z) volume :=
      ((hKT.comp_sub_left x).norm.mul_const (M : ℝ)).mono'
        ((hKT.comp_sub_left x).aestronglyMeasurable.mul hf) (.of_forall fun z ↦ by
          rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_left (hM z) (abs_nonneg _))
    have hKev (x : ℂ) : K_T (-x) = K_T x := by
      dsimp only [K_T]
      by_cases hx : x ∈ closedBall (0 : ℂ) (r + R₀)
      · rw [indicator_of_mem hx, indicator_of_mem (by simpa [mem_closedBall_zero_iff] using hx),
          planarNewtonianKernel_neg]
      · rw [indicator_of_notMem hx,
          indicator_of_notMem (by simpa [mem_closedBall_zero_iff] using hx)]
    rw [hconv_eq w hwR, hconv_eq w₀ (mem_closedBall.mpr (by linarith)),
      ← integral_sub (hint w) (hint w₀), ← integral_const_mul]
    refine norm_integral_le_of_norm_le
      (((hKT.comp_sub_right w).sub (hKT.comp_sub_right w₀)).norm.const_mul (M : ℝ))
      (.of_forall fun z ↦ by
        simp only [← sub_mul, norm_mul, Real.norm_eq_abs]
        rw [mul_comm |K_T (w - z) - K_T (w₀ - z)|, ← hKev (w - z), ← hKev (w₀ - z),
          neg_sub, neg_sub]
        gcongr
        exact hM z)

private lemma integrableOn_norm_sub_inv_closedBall (w : ℂ) (ρ : ℝ) :
    IntegrableOn (fun z : ℂ ↦ ‖z - w‖⁻¹) (closedBall w ρ) volume := by
  simpa only [IntegrableOn, norm_inv, norm_sub_rev] using
    ((Complex.locallyIntegrable_sub_inv w).integrableOn_isCompact (isCompact_closedBall w ρ)).norm

private lemma norm_setIntegral_fderiv_kernel_diff_near {γ : ℝ≥0} (hγ1 : γ < 1) {c w₁ w₂ : ℂ}
    {r R : ℝ} {f : ℂ → ℝ} {M : ℝ≥0} (hw₁ : w₁ ∈ closedBall c R) (hw₂ : w₂ ∈ closedBall c R)
    (hne : w₁ ≠ w₂) (hM : ∀ x, |f x| ≤ M) :
    let h := ‖w₁ - w₂‖
    ‖∫ z in closedBall c r ∩ ball w₁ (2 * h),
        f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
          fderiv ℝ planarNewtonianKernel (w₂ - z))‖ ≤
      (M : ℝ) * (5 * (2 * R) ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ)) := by
  intro h
  have hh : 0 < h := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1γ : 0 < 1 - (γ : ℝ) := sub_pos.mpr (by exact_mod_cast hγ1)
  have hh2R : h ≤ 2 * R := by
    have htri := dist_triangle w₁ c w₂
    rw [dist_eq_norm] at htri
    have hcw₂ : dist c w₂ ≤ R := by simpa [dist_comm] using mem_closedBall.mp hw₂
    linarith [mem_closedBall.mp hw₁]
  let A := closedBall c r ∩ ball w₁ (2 * h)
  have hi1 := integrableOn_norm_sub_inv_closedBall w₁ (2 * h)
  have hi2 := integrableOn_norm_sub_inv_closedBall w₂ (3 * h)
  have hA1 : A ⊆ closedBall w₁ (2 * h) := inter_subset_right.trans ball_subset_closedBall
  have hA2 : A ⊆ closedBall w₂ (3 * h) := fun z hz ↦ mem_closedBall.mpr <| by
    have h2 : dist w₁ w₂ = h := dist_eq_norm w₁ w₂
    linarith [dist_triangle z w₁ w₂, mem_ball.mp hz.2]
  calc ‖∫ z in A, f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
          fderiv ℝ planarNewtonianKernel (w₂ - z))‖
      ≤ ∫ z in A, (M : ℝ) * (2 * Real.pi)⁻¹ * (‖z - w₁‖⁻¹ + ‖z - w₂‖⁻¹) :=
        norm_integral_le_of_norm_le (((hi1.mono_set hA1).add (hi2.mono_set hA2)).const_mul _)
          (.of_forall fun z ↦ by
            rw [norm_smul, Real.norm_eq_abs]
            exact (mul_le_mul (hM z) (norm_sub_le _ _) (norm_nonneg _) M.coe_nonneg).trans_eq
              (by simp only [norm_fderiv_planarNewtonianKernel, norm_sub_rev, mul_inv]; ring))
    _ = (M : ℝ) * (2 * Real.pi)⁻¹ * ((∫ z in A, ‖z - w₁‖⁻¹) + ∫ z in A, ‖z - w₂‖⁻¹) := by
        rw [integral_const_mul, integral_add (hi1.mono_set hA1) (hi2.mono_set hA2)]
    _ ≤ (M : ℝ) * (2 * Real.pi)⁻¹ *
          ((∫ z in closedBall w₁ (2 * h), ‖z - w₁‖⁻¹) +
            ∫ z in closedBall w₂ (3 * h), ‖z - w₂‖⁻¹) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (setIntegral_mono_set hi1 (.of_forall fun _ ↦ by positivity) hA1.eventuallySubset)
          (setIntegral_mono_set hi2 (.of_forall fun _ ↦ by positivity) hA2.eventuallySubset))
          (by positivity)
    _ = (M : ℝ) * (5 * h) := by
        rw [integral_norm_sub_inv_closedBall (by positivity) w₁,
          integral_norm_sub_inv_closedBall (by positivity) w₂]; field_simp [Real.pi_ne_zero]; ring
    _ ≤ (M : ℝ) * (5 * (2 * R) ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ)) := by
        have hhpow : h ≤ (2 * R) ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ) := by
          calc h = h ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ) := by
                rw [← Real.rpow_add hh, sub_add_cancel, Real.rpow_one]
            _ ≤ (2 * R) ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ) := by gcongr
        exact mul_le_mul_of_nonneg_left (by linarith) M.coe_nonneg

private lemma norm_setIntegral_fderiv_kernel_diff_far {γ : ℝ≥0} (hγ1 : γ < 1) {c w₁ w₂ : ℂ}
    {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) {f : ℂ → ℝ} {M : ℝ≥0}
    (hw₁ : w₁ ∈ closedBall c R) (hne : w₁ ≠ w₂) (hM : ∀ x, |f x| ≤ M) :
    let h := ‖w₁ - w₂‖
    ‖∫ z in closedBall c r \ ball w₁ (2 * h),
        f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
          fderiv ℝ planarNewtonianKernel (w₂ - z))‖ ≤
      (M : ℝ) * (2 * (r + R) ^ (1 - (γ : ℝ)) / (1 - (γ : ℝ)) * h ^ (γ : ℝ)) := by
  intro h
  have hh : 0 < h := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have h1γ : 0 < 1 - (γ : ℝ) := sub_pos.mpr (by exact_mod_cast hγ1)
  have hs_gt : -(Module.finrank ℝ ℂ : ℝ) < -(1 + (γ : ℝ)) := by
    rw [Complex.finrank_real_complex]; norm_num; exact_mod_cast hγ1
  let B := closedBall c r \ ball w₁ (2 * h)
  have hB_sub : B ⊆ closedBall w₁ (r + R) := fun z hz ↦ mem_closedBall.mpr <|
    (dist_triangle z c w₁).trans
      (add_le_add (mem_closedBall.mp hz.1) (by simpa [dist_comm] using mem_closedBall.mp hw₁))
  have hi_rpow : IntegrableOn (fun z : ℂ ↦ ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))))
      (closedBall w₁ (r + R)) volume := by
    rw [IntegrableOn, Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball w₁ (r + R))]
    exact integrableOn_norm_sub_rpow_ball hs_gt w₁
  calc ‖∫ z in B, f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
          fderiv ℝ planarNewtonianKernel (w₂ - z))‖
      ≤ ∫ z in B, (M : ℝ) * Real.pi⁻¹ * h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))) := by
        refine norm_integral_le_of_norm_le ((hi_rpow.mono_set hB_sub).const_mul _)
          ((ae_restrict_mem (measurableSet_closedBall.diff measurableSet_ball)).mono fun z hz ↦ ?_)
        have hzw1 : 2 * h ≤ ‖w₁ - z‖ := by
          have hnot : ¬ dist z w₁ < 2 * h := by simpa [mem_ball] using hz.2
          rwa [not_lt, dist_comm, dist_eq_norm] at hnot
        have hn1 : 0 < ‖w₁ - z‖ := by linarith
        have hzw2 : (1 / 2 : ℝ) * ‖w₁ - z‖ ≤ ‖w₂ - z‖ := by
          have htri : ‖w₁ - z‖ ≤ ‖w₁ - w₂‖ + ‖w₂ - z‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le (w₁ - w₂) (w₂ - z)
          linarith
        have hdiffK := norm_fderiv_planarNewtonianKernel_sub_le
          (norm_pos_iff.mp hn1) (norm_pos_iff.mp (by linarith : 0 < ‖w₂ - z‖))
        rw [sub_sub_sub_cancel_right] at hdiffK
        have hquot : h / (‖w₁ - z‖ * ‖w₂ - z‖) ≤
            2 * h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))) := by
          have hstep2 : h / (‖w₁ - z‖ * ((1 / 2 : ℝ) * ‖w₁ - z‖)) =
              2 * (h / ‖w₁ - z‖) ^ (1 - (γ : ℝ)) *
                (h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ)))) := by
            rw [Real.div_rpow hh.le hn1.le, Real.rpow_neg hn1.le]
            have hr1 : h ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ) = h := by
              rw [← Real.rpow_add hh, sub_add_cancel, Real.rpow_one]
            have hr2 : ‖w₁ - z‖ ^ (1 - (γ : ℝ)) * ‖w₁ - z‖ ^ (1 + (γ : ℝ)) = ‖w₁ - z‖ ^ 2 := by
              rw [← Real.rpow_add hn1, show (1 - (γ : ℝ)) + (1 + (γ : ℝ)) = 2 by ring,
                Real.rpow_two]
            calc h / (‖w₁ - z‖ * ((1 / 2 : ℝ) * ‖w₁ - z‖))
                = 2 * h / ‖w₁ - z‖ ^ 2 := by field_simp [hn1.ne']
              _ = 2 * (h ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ)) /
                    (‖w₁ - z‖ ^ (1 - (γ : ℝ)) * ‖w₁ - z‖ ^ (1 + (γ : ℝ))) := by rw [hr1, hr2]
              _ = 2 * (h ^ (1 - (γ : ℝ)) / ‖w₁ - z‖ ^ (1 - (γ : ℝ))) *
                    (h ^ (γ : ℝ) * (‖w₁ - z‖ ^ (1 + (γ : ℝ)))⁻¹) := by ring
          have hratio : (h / ‖w₁ - z‖) ^ (1 - (γ : ℝ)) ≤ 1 :=
            Real.rpow_le_one (div_nonneg hh.le hn1.le) ((div_le_one hn1).mpr (by linarith)) h1γ.le
          calc h / (‖w₁ - z‖ * ‖w₂ - z‖)
              ≤ h / (‖w₁ - z‖ * ((1 / 2 : ℝ) * ‖w₁ - z‖)) := by gcongr
            _ = 2 * (h / ‖w₁ - z‖) ^ (1 - (γ : ℝ)) *
                  (h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ)))) := hstep2
            _ ≤ 2 * 1 * (h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ)))) := by gcongr
            _ = 2 * h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))) := by ring
        rw [norm_smul, Real.norm_eq_abs]
        calc |f z| * ‖fderiv ℝ planarNewtonianKernel (w₁ - z) -
                fderiv ℝ planarNewtonianKernel (w₂ - z)‖
            ≤ (M : ℝ) * ((2 * Real.pi)⁻¹ * (h / (‖w₁ - z‖ * ‖w₂ - z‖))) :=
              mul_le_mul (hM z) hdiffK (norm_nonneg _) M.coe_nonneg
          _ ≤ (M : ℝ) * ((2 * Real.pi)⁻¹ * (2 * h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))))) := by
              gcongr
          _ = (M : ℝ) * Real.pi⁻¹ * h ^ (γ : ℝ) * ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))) := by
              field_simp [Real.pi_ne_zero]
    _ = (M : ℝ) * Real.pi⁻¹ * h ^ (γ : ℝ) * ∫ z in B, ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))) :=
        integral_const_mul _ _
    _ ≤ (M : ℝ) * Real.pi⁻¹ * h ^ (γ : ℝ) *
          ∫ z in closedBall w₁ (r + R), ‖w₁ - z‖ ^ (-(1 + (γ : ℝ))) :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hi_rpow
          (.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hB_sub.eventuallySubset)
          (by positivity)
    _ = (M : ℝ) * (2 * (r + R) ^ (1 - (γ : ℝ)) / (1 - (γ : ℝ)) * h ^ (γ : ℝ)) := by
        rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball w₁ (r + R)),
          TauCeti.integral_norm_sub_rpow_ball hs_gt (add_nonneg hr hR) w₁,
          Complex.finrank_real_complex,
          show volume.real (ball (0 : ℂ) 1) = Real.pi by simp [Measure.real],
          show ((2 : ℕ) : ℝ) + -(1 + (γ : ℝ)) = 1 - (γ : ℝ) by norm_num; ring]
        field_simp [Real.pi_ne_zero]; push_cast; ring

private lemma holderOnWith_fderiv_kernel_conv_of_bounded {γ : ℝ≥0} (hγ1 : γ < 1)
    (c : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) {f : ℂ → ℝ} {M : ℝ≥0}
    (hf : AEStronglyMeasurable f volume) (hs : Function.support f ⊆ closedBall c r)
    (hM : ∀ x, |f x| ≤ M) :
    let G : ℂ → ℂ →L[ℝ] ℝ := fderiv ℝ planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] f
    let Cg : ℝ≥0 :=
      (5 * (2 * R) ^ (1 - (γ : ℝ)) + 2 * (r + R) ^ (1 - (γ : ℝ)) / (1 - (γ : ℝ))).toNNReal
    HolderOnWith (Cg * M) γ G (closedBall c R) ∧ (∀ x ∈ closedBall c R, ‖G x‖ ≤ (r + R) * M) := by
  intro G Cg
  have h1γ : 0 < 1 - (γ : ℝ) := sub_pos.mpr (by exact_mod_cast hγ1)
  have hCg_nonneg :
      0 ≤ 5 * (2 * R) ^ (1 - (γ : ℝ)) + 2 * (r + R) ^ (1 - (γ : ℝ)) / (1 - (γ : ℝ)) := by
    positivity
  have hG_swap (w : ℂ) : G w = ∫ z, f z • fderiv ℝ planarNewtonianKernel (w - z) := by
    dsimp only [G]; rw [convolution_def]
    simpa only [flip_apply, lsmul_apply, sub_sub_cancel] using
      (integral_sub_left_eq_self
        (fun z ↦ f (w - z) • fderiv ℝ planarNewtonianKernel z) volume w).symm
  have hG_int (w : ℂ) :
      Integrable (fun z ↦ f z • fderiv ℝ planarNewtonianKernel (w - z)) volume := by
    simpa only [sub_sub_cancel] using
      (integrable_fderiv_planarNewtonianKernel_smul_sub hf hs hM w).comp_sub_left w
  constructor
  · refine HolderOnWith.of_dist_le fun w₁ hw₁ w₂ hw₂ ↦ ?_
    rcases eq_or_ne w₁ w₂ with rfl | hne
    · simp only [dist_self]; positivity
    set h : ℝ := ‖w₁ - w₂‖
    let A := closedBall c r ∩ ball w₁ (2 * h); let B := closedBall c r \ ball w₁ (2 * h)
    have hdiff_eq : G w₁ - G w₂ = ∫ z in closedBall c r,
        f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
          fderiv ℝ planarNewtonianKernel (w₂ - z)) := by
      rw [hG_swap w₁, hG_swap w₂, ← integral_sub (hG_int w₁) (hG_int w₂),
        ← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall c r
      · rw [indicator_of_mem hz, smul_sub]
      · dsimp only
        rw [indicator_of_notMem hz, Function.notMem_support.mp fun h0 ↦ hz (hs h0)]; simp
    have hint_diff : IntegrableOn (fun z ↦ f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
        fderiv ℝ planarNewtonianKernel (w₂ - z))) (closedBall c r) volume :=
      (MeasureTheory.Integrable.sub (hG_int w₁) (hG_int w₂)).integrableOn.congr_fun
        (fun _ _ ↦ by simp [smul_sub]) measurableSet_closedBall
    have hAB_union : A ∪ B = closedBall c r := Set.inter_union_sdiff _ _
    have hAB_disj : Disjoint A B := Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2
    rw [dist_eq_norm, hdiff_eq, ← hAB_union, setIntegral_union hAB_disj
      (measurableSet_closedBall.diff measurableSet_ball)
      (hint_diff.mono_set (hAB_union ▸ subset_union_left))
      (hint_diff.mono_set (hAB_union ▸ subset_union_right))]
    calc ‖(∫ z in A, f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
              fderiv ℝ planarNewtonianKernel (w₂ - z))) +
            ∫ z in B, f z • (fderiv ℝ planarNewtonianKernel (w₁ - z) -
              fderiv ℝ planarNewtonianKernel (w₂ - z))‖
        ≤ (M : ℝ) * (5 * (2 * R) ^ (1 - (γ : ℝ)) * h ^ (γ : ℝ)) +
          (M : ℝ) * (2 * (r + R) ^ (1 - (γ : ℝ)) / (1 - (γ : ℝ)) * h ^ (γ : ℝ)) :=
          (norm_add_le _ _).trans (add_le_add
            (norm_setIntegral_fderiv_kernel_diff_near hγ1 hw₁ hw₂ hne hM)
            (norm_setIntegral_fderiv_kernel_diff_far hγ1 hr hR hw₁ hne hM))
      _ = ((Cg * M : ℝ≥0) : ℝ) * dist w₁ w₂ ^ (γ : ℝ) := by
          rw [NNReal.coe_mul, Real.coe_toNNReal _ hCg_nonneg, dist_eq_norm]; ring
  · intro x hx
    have hsub : closedBall c r ⊆ closedBall x (r + R) := fun z hz ↦ mem_closedBall.mpr <|
      (dist_triangle z c x).trans
        (add_le_add (mem_closedBall.mp hz) (by simpa [dist_comm] using mem_closedBall.mp hx))
    have hG_eq : G x = ∫ z in closedBall c r, f z • fderiv ℝ planarNewtonianKernel (x - z) := by
      rw [hG_swap x, ← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (.of_forall fun z ↦ ?_)
      by_cases hz : z ∈ closedBall c r
      · rw [indicator_of_mem hz]
      · dsimp only
        rw [indicator_of_notMem hz, Function.notMem_support.mp fun h0 ↦ hz (hs h0)]; simp
    rw [hG_eq]
    calc ‖∫ z in closedBall c r, f z • fderiv ℝ planarNewtonianKernel (x - z)‖
        ≤ ∫ z in closedBall c r, (M : ℝ) * (2 * Real.pi)⁻¹ * ‖z - x‖⁻¹ :=
          norm_integral_le_of_norm_le
            (((integrableOn_norm_sub_inv_closedBall x (r + R)).mono_set hsub).const_mul _)
            (.of_forall fun z ↦ by
              rw [norm_smul, Real.norm_eq_abs, norm_fderiv_planarNewtonianKernel, norm_sub_rev,
                mul_inv]
              exact (mul_le_mul_of_nonneg_right (hM z) (by positivity)).trans_eq (by ring))
      _ = (M : ℝ) * (2 * Real.pi)⁻¹ * ∫ z in closedBall c r, ‖z - x‖⁻¹ := integral_const_mul _ _
      _ ≤ (M : ℝ) * (2 * Real.pi)⁻¹ * (2 * Real.pi * (r + R)) := by
          gcongr; exact integral_norm_sub_inv_closedBall_le_add hr hx
      _ = (r + R) * M := by field_simp [Real.pi_ne_zero]

private lemma hasWeakFDerivOn_planarNewtonianKernel_convolution_of_bounded {f : ℂ → ℝ} {c : ℂ}
    {r : ℝ} {M : ℝ≥0} (hr : 0 ≤ r) (hf : AEStronglyMeasurable f volume)
    (hs : Function.support f ⊆ closedBall c r) (hM : ∀ x, |f x| ≤ M) :
    HasWeakFDerivOn volume (⊤ : Opens ℂ) (planarNewtonianKernel ⋆ f)
      (fderiv ℝ planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] f) := by
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r) hs
  have hfi : Integrable f volume := integrable_of_aestronglyMeasurable_support_bounded hf hs hM
  have hu_cont : Continuous (planarNewtonianKernel ⋆ f) :=
    continuous_planarNewtonianKernel_convolution_of_bounded hf hs hM
  have hG_cont : Continuous (fderiv ℝ planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] f) :=
    continuous_iff_continuousAt.mpr fun w₀ ↦
      ((holderOnWith_fderiv_kernel_conv_of_bounded (γ := 1 / 2) (by norm_num) c hr
        (by positivity : 0 ≤ dist w₀ c + 1) hf hs hM).1.continuousOn (by norm_num)).continuousAt
        (closedBall_mem_nhds_of_mem (by rw [mem_ball]; linarith))
  refine hasWeakFDerivOn_of_forall_integral_fderiv_smul hu_cont.locallyIntegrable
    hG_cont.locallyIntegrable (fun φ hφ hφc v ↦ ?_) ⊤
  have hD (x : ℂ) : (fderiv ℝ planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] f) x v =
      ((fun z ↦ fderiv ℝ planarNewtonianKernel z v) ⋆ f) x := by
    rw [convolution_def]; simp only [flip_apply, lsmul_apply]
    rw [ContinuousLinearMap.integral_apply
      (integrable_fderiv_planarNewtonianKernel_smul_sub hf hs hM x), convolution_lsmul]
    simp only [smul_apply, smul_eq_mul, mul_comm]
  have hKv : LocallyIntegrable fun z ↦ fderiv ℝ planarNewtonianKernel z v := by
    rw [← locallyIntegrableOn_univ]
    simpa [Function.comp_def] using (ContinuousLinearMap.apply ℝ ℝ v).locallyIntegrableOn_comp
      (locallyIntegrable_fderiv_planarNewtonianKernel.locallyIntegrableOn univ)
  simp only [smul_eq_mul, hD]
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub
      ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const) (hφc.fderiv_apply (𝕜 := ℝ) v)
      locallyIntegrable_planarNewtonianKernel hfi hfc,
    integral_mul_convolution_eq_integral_mul_integral_left_comp_sub hφ.continuous hφc hKv hfi hfc,
    ← integral_neg]
  refine integral_congr_ae (.of_forall fun t ↦ ?_)
  simp only [mul_comm (fderiv ℝ φ _ v), mul_comm (φ _),
    integral_planarNewtonianKernel_sub_mul_fderiv_eq_neg_fderiv_mul hφ hφc v t]; ring

/-- **$C^{1,\gamma}$ regularity and distributional Poisson equation for planar Newtonian potentials
of bounded measurable sources.** -/
theorem exists_contDiffOn_holderOnWith_fderiv_planarNewtonianKernel_convolution_of_bounded
    {γ : ℝ≥0} (hγ : 0 < γ) (hγ1 : γ < 1) (c : ℂ) {r R : ℝ} (hr : 0 ≤ r) (hR : 0 ≤ R) :
    ∃ C : ℝ≥0, ∀ {f : ℂ → ℝ} {M : ℝ≥0},
      AEStronglyMeasurable f volume → Function.support f ⊆ closedBall c r → (∀ x, |f x| ≤ M) →
      let u := planarNewtonianKernel ⋆ f
      ContDiff ℝ 1 u ∧ HolderOnWith (C * M) γ (fderiv ℝ u) (closedBall c R) ∧
      (∀ x ∈ closedBall c R, ‖fderiv ℝ u x‖ ≤ C * M) ∧
      (∀ x ∈ closedBall c R, ‖u x‖ ≤ C * M) ∧
      (∀ φ : ℂ → ℝ, ContDiff ℝ 2 φ → HasCompactSupport φ →
        ∫ x, Δ φ x * u x = -∫ x, φ x * f x) := by
  let Cg : ℝ≥0 :=
    (5 * (2 * R) ^ (1 - (γ : ℝ)) + 2 * (r + R) ^ (1 - (γ : ℝ)) / (1 - (γ : ℝ))).toNNReal
  let J : ℝ≥0 :=
    (∫ z, ‖(closedBall (0 : ℂ) (r + R)).indicator planarNewtonianKernel z‖).toNNReal
  let C : ℝ≥0 := max Cg (max (r + R).toNNReal J)
  have hCgC : Cg ≤ C := le_max_left _ _
  have hrRC : (r + R).toNNReal ≤ C := (le_max_left _ J).trans (le_max_right Cg _)
  have hJC : J ≤ C := (le_max_right _ J).trans (le_max_right Cg _)
  refine ⟨C, fun {f M} hf hs hM ↦ ?_⟩; intro u
  have hfc : HasCompactSupport f :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c r) hs
  have hfi : Integrable f volume := integrable_of_aestronglyMeasurable_support_bounded hf hs hM
  have hu_cont : Continuous u := continuous_planarNewtonianKernel_convolution_of_bounded hf hs hM
  let G : ℂ → ℂ →L[ℝ] ℝ := fderiv ℝ planarNewtonianKernel ⋆[(lsmul ℝ ℝ).flip] f
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun w₀ ↦
    ((holderOnWith_fderiv_kernel_conv_of_bounded hγ1 c hr (by positivity : 0 ≤ dist w₀ c + 1)
      hf hs hM).1.continuousOn hγ).continuousAt
      (closedBall_mem_nhds_of_mem (by rw [mem_ball]; linarith))
  have hweak := hasWeakFDerivOn_planarNewtonianKernel_convolution_of_bounded hr hf hs hM
  have hfd_eq (x : ℂ) : fderiv ℝ u x = G x :=
    hweak.fderiv_eq_of_continuousOn hu_cont.continuousOn hG_cont.continuousOn (mem_univ x)
  obtain ⟨hGH, hGN⟩ := holderOnWith_fderiv_kernel_conv_of_bounded hγ1 c hr hR hf hs hM
  have hJ_eq : (J : ℝ) =
      ∫ z, ‖(closedBall (0 : ℂ) (r + R)).indicator planarNewtonianKernel z‖ :=
    Real.coe_toNNReal _ (integral_nonneg fun _ ↦ norm_nonneg _)
  have hu_c1 : ContDiff ℝ 1 u := by
    simpa [Opens.coe_top, contDiffOn_univ] using
      hweak.contDiffOn_succ hu_cont.continuousOn (n := 0)
        (contDiffOn_zero.mpr hG_cont.continuousOn)
  refine ⟨hu_c1,
    by rw [show fderiv ℝ u = G from funext hfd_eq]; exact hGH.mono_const (by gcongr),
    fun x hx ↦ by
      rw [hfd_eq x]
      exact (hGN x hx).trans ((by rw [Real.coe_toNNReal _ (add_nonneg hr hR)] :
        (r + R) * M ≤ ((r + R).toNNReal : ℝ) * M).trans (by gcongr)),
    fun x hx ↦ ((norm_planarNewtonianKernel_convolution_le hs
      (fun z ↦ by simpa only [Real.norm_eq_abs] using hM z) hx).trans_eq
      (by rw [← hJ_eq])).trans (by gcongr),
    fun φ hφ hφc ↦ ?_⟩
  rw [integral_mul_convolution_eq_integral_mul_integral_left_comp_sub hφ.continuous_laplacian
    hφc.laplacian locallyIntegrable_planarNewtonianKernel hfi hfc, ← integral_neg]
  exact integral_congr_ae (.of_forall fun t ↦ by
    simp only [integral_laplacian_mul_planarNewtonianKernel_sub hφ hφc t]; ring)

end PlanarBoundedC1Gamma

/-! ### Non-Vacuity Witnesses -/

section Witnesses

/-- Non-vacuity witness: `e2C` maps the two standard basis vectors of `EuclideanSpace ℝ (Fin 2)` to
distinct points of `ℂ`. -/
theorem e2C_single_zero_ne_single_one :
    e2C (EuclideanSpace.single 0 (1 : ℝ)) ≠ e2C (EuclideanSpace.single 1 (1 : ℝ)) := by
  rw [e2C_single_zero, e2C_single_one]
  intro h
  have him := congrArg Complex.im h
  simp at him

/-- Non-vacuity witness: there exists a smooth compactly supported source `f : ℂ → ℝ` whose planar
Newtonian potential `u = planarNewtonianKernel ⋆ f` is smooth and satisfies `Δ u 0 = -f 0 ≠ 0`. -/
theorem exists_laplacian_planarNewtonianKernel_convolution_ne_zero :
    ∃ f : ℂ → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧
      Δ (planarNewtonianKernel ⋆ f) 0 = -f 0 ∧ Δ (planarNewtonianKernel ⋆ f) 0 ≠ 0 := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hΔ0 : Δ (planarNewtonianKernel ⋆ (b : ℂ → ℝ)) 0 = -b 0 :=
    congrFun (laplacian_planarNewtonianKernel_convolution b.contDiff b.hasCompactSupport) 0
  refine ⟨b, b.contDiff, b.hasCompactSupport, hΔ0, ?_⟩
  rw [hΔ0, b.one_of_mem_closedBall (mem_closedBall_self zero_le_one)]
  norm_num

end Witnesses

end TauCeti.PDE

end
