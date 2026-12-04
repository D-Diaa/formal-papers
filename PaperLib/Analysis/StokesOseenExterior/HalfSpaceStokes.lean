/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.StokesOseenExterior.HarmonicReflection
public import PaperLib.Analysis.StokesOseenExterior.PoissonHalfSpace

import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import TauCeti.Analysis.Sobolev.W1p.Mollification

/-!
# Half-Space Stokes Representation in $L^p$

This module proves the exact $L^p$ ($1 < p < \infty$) half-space Stokes representation identities
for the explicit operators `stokesHalfSpaceGradP` and `stokesHalfSpaceHess` constructed in
`PoissonHalfSpace`:

1. **Smooth odd-in-$y_0$ half-space identity** (`stokesHalfSpace_eq_of_schwartz_odd`): for any
   Schwartz vector field $w : \mathrm{Fin}\, 3 \to \mathcal{S}(\mathrm{Half3}, \mathbb{C})$ odd in
   the normal coordinate $y_0$ and any Schwartz scalar $\pi$, the half-space Stokes operators
   recover $(\partial_a \pi)|_H$ and $(\partial_a \partial_b w_i)|_H$ in $L^2(H)$.
2. **Sobolev density extension** (`stokesHalfSpace_rep_real` and `stokesHalfSpace_rep_complex`):
   for compactly supported $w \in W^{2,p}(H)^3$ with zero boundary trace (`Wkp.firstOrder 1 (w i)
   ∈ w1p0Submodule`) and $\pi \in W^{1,p}(H)$, the half-space Stokes operators recover $\nabla \pi$
   and $D^2 w$ in $L^p(H)$ for every $1 < p < \infty$.
-/

public section

noncomputable section

open Filter _root_.MeasureTheory Metric Module Set TopologicalSpace
open scoped Distributions ENNReal FourierTransform InnerProductSpace Laplacian LineDeriv
  NNReal Real SchwartzMap Topology

namespace TauCeti.PDE

open PaperLib.Analysis.Sobolev PaperLib.Analysis.StokesOseenExterior
open PaperLib.Analysis (hessianMult2DL2 hessianMult2DLp hessianMult2DLp_coeFn_of_memLp_two)

/-! ### Section 1: Smooth Odd-in-$y_0$ Half-Space Stokes Identity in $L^2(H)$ -/

section SmoothHalfSpaceStokes

private lemma one_lt_two_ennreal : (1 : ℝ≥0∞) < 2 := by norm_num

private lemma hessianMult2DLp_two (v w : Euclid2) (u : Lp ℂ 2 (volume : Measure Half3)) :
    hessianMult2DLp (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top v w u =
      hessianMult2DL2 v w u := by
  have heq : u = (Lp.memLp u).toLp u := Lp.ext (Lp.memLp u).coeFn_toLp.symm
  conv_lhs => rw [heq]
  exact Lp.ext (hessianMult2DLp_coeFn_of_memLp_two
    (by norm_num : (1 : ℝ≥0∞) < 2) ENNReal.ofNat_ne_top v w u (Lp.memLp u))

private lemma star_hessianSymbolLp (v w : Half3) :
    star (hessianSymbolLp v w) = hessianSymbolLp v w := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (hessianSymbolLp v w), coeFn_hessianSymbolLp v w] with ξ h1 h2
  rw [h1, Pi.star_apply, h2, hessianSymbol_apply, RCLike.star_def, Complex.conj_ofReal]

private lemma inner_hessianMultL2_right (v w : Half3)
    (g f : Lp ℂ 2 (volume : Measure Half3)) :
    ⟪g, hessianMultL2 v w f⟫_ℂ = ⟪hessianMultL2 v w g, f⟫_ℂ := by
  rw [hessianMultL2_eq, ← ContinuousLinearMap.adjoint_inner_left,
    Lp.adjoint_fourierMultiplierCLM, star_hessianSymbolLp]

private lemma schwartz_toLp_add_half3 (f g : 𝓢(Half3, ℂ)) :
    (f + g).toLp 2 (volume : Measure Half3) = f.toLp 2 volume + g.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(f + g).coeFn_toLp 2 volume, Lp.coeFn_add (f.toLp 2 volume) (g.toLp 2 volume),
    f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume] with y h1 h2 h3 h4
  rw [h1, h2, Pi.add_apply, h3, h4, add_apply]

private lemma schwartz_toLp_neg_half3 (f : 𝓢(Half3, ℂ)) :
    (-f).toLp 2 (volume : Measure Half3) = -(f.toLp 2 volume) := by
  apply Lp.ext
  filter_upwards [(-f).coeFn_toLp 2 volume, Lp.coeFn_neg (f.toLp 2 volume),
    f.coeFn_toLp 2 volume] with y h1 h2 h3
  rw [h1, h2, Pi.neg_apply, h3, neg_apply]

private lemma schwartz_toLp_sum_half3 {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Half3, ℂ)) :
    (∑ j ∈ s, f j).toLp 2 (volume : Measure Half3) =
      ∑ j ∈ s, (f j).toLp 2 volume := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    apply Lp.ext
    filter_upwards [(0 : 𝓢(Half3, ℂ)).coeFn_toLp 2 volume,
      Lp.coeFn_zero ℂ 2 (volume : Measure Half3)] with y h1 h2
    rw [h1, h2]; rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, schwartz_toLp_add_half3, ih, Finset.sum_insert ha]

private lemma lineDerivOp_postcompCLM_half3 (v : Half3) (φ : 𝓢(Half3, ℝ)) :
    ∂_{v} (SchwartzMap.postcompCLM Complex.ofRealCLM φ) =
      SchwartzMap.postcompCLM Complex.ofRealCLM (∂_{v} φ) := by
  ext y
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, SchwartzMap.postcompCLM_apply,
    SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hf : (⇑(SchwartzMap.postcompCLM Complex.ofRealCLM φ) : Half3 → ℂ) =
      fun x ↦ Complex.ofRealCLM (φ x) := funext fun _ ↦ rfl
  have hd : HasFDerivAt (fun x ↦ Complex.ofRealCLM (φ x))
      (Complex.ofRealCLM.comp (fderiv ℝ φ y)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y φ.differentiableAt.hasFDerivAt
  rw [hf, hd.fderiv]
  rfl

private lemma laplacian_postcompCLM_half3 (φ : 𝓢(Half3, ℝ)) :
    Δ (SchwartzMap.postcompCLM Complex.ofRealCLM φ) =
      SchwartzMap.postcompCLM Complex.ofRealCLM (Δ φ) := by
  rw [SchwartzMap.laplacian_eq_sum half3Basis, SchwartzMap.laplacian_eq_sum half3Basis, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [lineDerivOp_postcompCLM_half3, lineDerivOp_postcompCLM_half3]

private lemma tsupport_lineDerivOp_subset_half3 (v : Half3) (φ : 𝓢(Half3, ℝ)) :
    tsupport ((∂_{v} φ : 𝓢(Half3, ℝ)) : Half3 → ℝ) ⊆ tsupport (φ : Half3 → ℝ) := by
  refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
  by_contra hnot
  have hzero : (φ : Half3 → ℝ) =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 hnot
  have hfd : fderiv ℝ (φ : Half3 → ℝ) y = 0 := by
    rw [hzero.fderiv_eq]; simp
  apply hy
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, hfd]
  simp

private lemma tsupport_laplacian_subset_half3 (φ : 𝓢(Half3, ℝ)) :
    tsupport ((Δ φ : 𝓢(Half3, ℝ)) : Half3 → ℝ) ⊆ tsupport (φ : Half3 → ℝ) := by
  refine closure_minimal (fun y hy ↦ ?_) (isClosed_tsupport _)
  by_contra hnot
  apply hy
  rw [SchwartzMap.laplacian_eq_sum half3Basis, sum_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  have h1 : y ∉ tsupport ((∂_{half3Basis k} (∂_{half3Basis k} φ) : 𝓢(Half3, ℝ)) : Half3 → ℝ) :=
    fun hm ↦ hnot (tsupport_lineDerivOp_subset_half3 _ _ (tsupport_lineDerivOp_subset_half3 _ _ hm))
  exact image_eq_zero_of_notMem_tsupport h1

private lemma integral_realSchwartz_mul_extZeroH_eq_inner (ψ : 𝓢(Half3, ℝ))
    (u : Lp ℂ 2 (volume.restrict halfSpaceSet)) :
    ∫ y : Half3, (ψ y : ℂ) * (extZeroH 2 u : Half3 → ℂ) y =
      ⟪(SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume, extZeroH 2 u⟫_ℂ := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(SchwartzMap.postcompCLM Complex.ofRealCLM ψ).coeFn_toLp 2 volume] with y hy
  rw [hy, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply, RCLike.inner_apply',
    Complex.conj_ofReal]

private lemma inner_realSchwartz_extZeroH_restrictH (ψ : 𝓢(Half3, ℝ))
    (hψ : tsupport (ψ : Half3 → ℝ) ⊆ halfSpaceSet) (u : Lp ℂ 2 (volume : Measure Half3)) :
    ⟪(SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume, extZeroH 2 (restrictH 2 u)⟫_ℂ =
      ⟪(SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume, u⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  have hrestr : (extZeroH 2 (restrictH 2 u) : Half3 → ℂ) =ᵐ[volume]
      halfSpaceSet.indicator (u : Half3 → ℂ) := by
    have h1 := coeFn_extZeroH (restrictH 2 u)
    have h2 := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1 (coeFn_restrictH u)
    exact h1.trans h2
  filter_upwards [(SchwartzMap.postcompCLM Complex.ofRealCLM ψ).coeFn_toLp 2 volume, hrestr]
    with y hy hu
  rw [hy, hu, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply]
  by_cases hmem : y ∈ halfSpaceSet
  · rw [indicator_of_mem hmem]
  · have h0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hmem (hψ hm)
    simp [h0]

private lemma sum_sq_inner_half3Basis (ξ : Half3) :
    (∑ j : Fin 3, (⟪ξ, half3Basis j⟫_ℝ : ℂ) ^ 2) = ((‖ξ‖ ^ 2 : ℝ) : ℂ) := by
  have hsq : ∑ j : Fin 3, ⟪ξ, half3Basis j⟫_ℝ ^ 2 = ‖ξ‖ ^ 2 := by
    have h := half3Basis.sum_sq_norm_inner_right ξ
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using h
  rw [← hsq]
  push_cast
  rfl

private lemma inner_schwartz_fourier_eq (u v : 𝓢(Half3, ℂ)) :
    ⟪u.toLp 2 volume, v.toLp 2 volume⟫_ℂ =
      ∫ ξ : Half3, star ((𝓕 u : 𝓢(Half3, ℂ)) ξ) * (𝓕 v : 𝓢(Half3, ℂ)) ξ := by
  rw [← (Lp.fourierTransformₗᵢ Half3 ℂ).inner_map_map, L2.inner_def]
  have hu : Lp.fourierTransformₗᵢ Half3 ℂ (u.toLp 2 volume) = (𝓕 u : 𝓢(Half3, ℂ)).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq u
  have hv : Lp.fourierTransformₗᵢ Half3 ℂ (v.toLp 2 volume) = (𝓕 v : 𝓢(Half3, ℂ)).toLp 2 volume :=
    SchwartzMap.toLp_fourier_eq v
  rw [hu, hv]
  refine integral_congr_ae ?_
  filter_upwards [(𝓕 u : 𝓢(Half3, ℂ)).coeFn_toLp 2 volume,
    (𝓕 v : 𝓢(Half3, ℂ)).coeFn_toLp 2 volume] with ξ h1 h2
  rw [h1, h2, RCLike.inner_apply', RCLike.star_def]

private lemma isHarmonic_sub_stokesQ0 (w : Fin 3 → 𝓢(Half3, ℂ)) (pr : 𝓢(Half3, ℂ))
    (a : Fin 3) :
    let f : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun i ↦ restrictH 2 ((-Δ (w i) + ∂_{half3Basis i} pr).toLp 2 volume)
    let G : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun c ↦
        restrictH 2 ((∑ j : Fin 3, ∂_{half3Basis c} (∂_{half3Basis j} (w j))).toLp 2 volume)
    IsHarmonicOnHalfSpace
      (restrictH 2 ((∂_{half3Basis a} pr).toLp 2 volume) -
        stokesQ0 one_lt_two_ennreal ENNReal.ofNat_ne_top f G a) := by
  intro f G φ hφ
  set φC : 𝓢(Half3, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM φ
  have hΔφ_supp : tsupport ((Δ φ : 𝓢(Half3, ℝ)) : Half3 → ℝ) ⊆ halfSpaceSet :=
    (tsupport_laplacian_subset_half3 φ).trans hφ
  have hD2φ_supp : ∀ j : Fin 3,
      tsupport ((∂_{half3Basis a} (∂_{half3Basis j} φ) : 𝓢(Half3, ℝ)) : Half3 → ℝ) ⊆
        halfSpaceSet := fun j ↦
    (tsupport_lineDerivOp_subset_half3 _ _).trans
      ((tsupport_lineDerivOp_subset_half3 _ _).trans hφ)
  rw [integral_realSchwartz_mul_extZeroH_eq_inner, map_sub, inner_sub_right, sub_eq_zero]
  have hLHS : ⟪(SchwartzMap.postcompCLM Complex.ofRealCLM (Δ φ)).toLp 2 volume,
        extZeroH 2 (restrictH 2 ((∂_{half3Basis a} pr).toLp 2 volume))⟫_ℂ =
      ⟪(SchwartzMap.postcompCLM Complex.ofRealCLM (Δ φ)).toLp 2 volume,
        (∂_{half3Basis a} pr).toLp 2 volume⟫_ℂ :=
    inner_realSchwartz_extZeroH_restrictH (Δ φ) hΔφ_supp ((∂_{half3Basis a} pr).toLp 2 volume)
  rw [hLHS, stokesQ0_eq, map_sum, inner_sum]
  have hterm : ∀ j : Fin 3,
      ⟪(SchwartzMap.postcompCLM Complex.ofRealCLM (Δ φ)).toLp 2 volume,
        extZeroH 2 (restrictH 2 (hessianMultLp one_lt_two_ennreal ENNReal.ofNat_ne_top
          (half3Basis a) (half3Basis j) (extZeroH 2 (f j + G j))))⟫_ℂ =
      ⟪(∂_{half3Basis a} (∂_{half3Basis j} φC)).toLp 2 volume,
        (-Δ (w j) + ∂_{half3Basis j} pr +
          ∑ k : Fin 3, ∂_{half3Basis j} (∂_{half3Basis k} (w k))).toLp 2 volume⟫_ℂ := by
    intro j
    rw [inner_realSchwartz_extZeroH_restrictH (Δ φ) hΔφ_supp, hessianMultLp_two,
      inner_hessianMultL2_right, ← laplacian_postcompCLM_half3, hessianMultL2_eq,
      ← SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM φC
        (half3Basis a) (half3Basis j)]
    have hfg : f j + G j = restrictH 2
        ((-Δ (w j) + ∂_{half3Basis j} pr +
          ∑ k : Fin 3, ∂_{half3Basis j} (∂_{half3Basis k} (w k))).toLp 2 volume) := by
      rw [← map_add, ← schwartz_toLp_add_half3]
    rw [hfg, lineDerivOp_postcompCLM_half3, lineDerivOp_postcompCLM_half3]
    exact inner_realSchwartz_extZeroH_restrictH
      (∂_{half3Basis a} (∂_{half3Basis j} φ)) (hD2φ_supp j) _
  simp_rw [hterm]
  rw [← laplacian_postcompCLM_half3, inner_schwartz_fourier_eq]
  simp_rw [inner_schwartz_fourier_eq]
  have hint_j : ∀ j : Fin 3,
      Integrable (fun ξ : Half3 ↦
        star ((𝓕 (∂_{half3Basis a} (∂_{half3Basis j} φC)) : 𝓢(Half3, ℂ)) ξ) *
          (𝓕 (-Δ (w j) + ∂_{half3Basis j} pr +
            ∑ k : Fin 3, ∂_{half3Basis j} (∂_{half3Basis k} (w k))) : 𝓢(Half3, ℂ)) ξ)
        volume := by
    intro j
    have h1 :=
      ((𝓕 (∂_{half3Basis a} (∂_{half3Basis j} φC)) : 𝓢(Half3, ℂ)).memLp 2 volume).star
    have h2 := (𝓕 (-Δ (w j) + ∂_{half3Basis j} pr +
      ∑ k : Fin 3, ∂_{half3Basis j} (∂_{half3Basis k} (w k))) : 𝓢(Half3, ℂ)).memLp 2
        volume
    exact h1.integrable_mul h2
  rw [← integral_finsetSum Finset.univ (fun j _ ↦ hint_j j)]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  have hF_D2 : ∀ j : Fin 3,
      star ((𝓕 (∂_{half3Basis a} (∂_{half3Basis j} φC)) : 𝓢(Half3, ℂ)) ξ) =
        -(4 * (π : ℂ) ^ 2 * (⟪ξ, half3Basis a⟫_ℝ : ℂ) * (⟪ξ, half3Basis j⟫_ℝ : ℂ)) *
          (starRingEnd ℂ) ((𝓕 φC : 𝓢(Half3, ℂ)) ξ) := fun j ↦ by
    rw [SchwartzMap.fourier_lineDerivOp_apply, SchwartzMap.fourier_lineDerivOp_apply,
      smul_eq_mul, smul_eq_mul]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat]
    linear_combination (4 * (π : ℂ) ^ 2 * (⟪ξ, half3Basis a⟫_ℝ : ℂ) *
      (⟪ξ, half3Basis j⟫_ℝ : ℂ) *
      (starRingEnd ℂ) ((𝓕 φC : 𝓢(Half3, ℂ)) ξ)) * Complex.I_sq
  have hF_rhs : ∀ j : Fin 3,
      (𝓕 (-Δ (w j) + ∂_{half3Basis j} pr +
        ∑ k : Fin 3, ∂_{half3Basis j} (∂_{half3Basis k} (w k))) : 𝓢(Half3, ℂ)) ξ =
      (4 * (π : ℂ) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * (𝓕 (w j) : 𝓢(Half3, ℂ)) ξ +
        (2 * (π : ℂ) * Complex.I * (⟪ξ, half3Basis j⟫_ℝ : ℂ)) * (𝓕 pr : 𝓢(Half3, ℂ)) ξ -
        (4 * (π : ℂ) ^ 2 * (⟪ξ, half3Basis j⟫_ℝ : ℂ)) *
          ∑ k : Fin 3, (⟪ξ, half3Basis k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(Half3, ℂ)) ξ := fun j ↦ by
    change (SchwartzMap.fourierTransformCLM ℂ
      (-Δ (w j) + ∂_{half3Basis j} pr +
        ∑ k : Fin 3, ∂_{half3Basis j} (∂_{half3Basis k} (w k)))) ξ = _
    simp only [map_add, map_neg, map_sum, add_apply, neg_apply, sum_apply]
    change -(𝓕 (Δ (w j)) : 𝓢(Half3, ℂ)) ξ + (𝓕 (∂_{half3Basis j} pr) : 𝓢(Half3, ℂ)) ξ +
      ∑ k : Fin 3,
        (𝓕 (∂_{half3Basis j} (∂_{half3Basis k} (w k))) : 𝓢(Half3, ℂ)) ξ = _
    simp only [SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_lineDerivOp_apply,
      Complex.real_smul, smul_eq_mul]
    have hsum_k : ∑ k : Fin 3,
          (2 * (π : ℂ) * Complex.I * (⟪ξ, half3Basis j⟫_ℝ : ℂ)) *
            ((2 * (π : ℂ) * Complex.I * (⟪ξ, half3Basis k⟫_ℝ : ℂ)) *
              (𝓕 (w k) : 𝓢(Half3, ℂ)) ξ) =
        -(4 * (π : ℂ) ^ 2 * (⟪ξ, half3Basis j⟫_ℝ : ℂ)) *
          ∑ k : Fin 3,
            (⟪ξ, half3Basis k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(Half3, ℂ)) ξ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      linear_combination (4 * (π : ℂ) ^ 2 * (⟪ξ, half3Basis j⟫_ℝ : ℂ) *
        (⟪ξ, half3Basis k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(Half3, ℂ)) ξ) * Complex.I_sq
    rw [hsum_k]
    push_cast
    ring
  dsimp only
  simp_rw [hF_D2, hF_rhs]
  rw [SchwartzMap.fourier_laplacian_apply, SchwartzMap.fourier_lineDerivOp_apply,
    Complex.real_smul, smul_eq_mul]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
  have hsplit : ∀ j : Fin 3,
      (-(4 * (π : ℂ) ^ 2 * (⟪ξ, half3Basis a⟫_ℝ : ℂ) *
          (⟪ξ, half3Basis j⟫_ℝ : ℂ)) *
          (starRingEnd ℂ) ((𝓕 φC : 𝓢(Half3, ℂ)) ξ)) *
        ((4 * (π : ℂ) ^ 2 * ((‖ξ‖ ^ 2 : ℝ) : ℂ)) * (𝓕 (w j) : 𝓢(Half3, ℂ)) ξ +
          (2 * (π : ℂ) * Complex.I * (⟪ξ, half3Basis j⟫_ℝ : ℂ)) *
            (𝓕 pr : 𝓢(Half3, ℂ)) ξ -
          (4 * (π : ℂ) ^ 2 * (⟪ξ, half3Basis j⟫_ℝ : ℂ)) *
            ∑ k : Fin 3,
              (⟪ξ, half3Basis k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(Half3, ℂ)) ξ) =
      (-(16 * (π : ℂ) ^ 4 * (⟪ξ, half3Basis a⟫_ℝ : ℂ) * ((‖ξ‖ ^ 2 : ℝ) : ℂ) *
          (starRingEnd ℂ) ((𝓕 φC : 𝓢(Half3, ℂ)) ξ))) *
        ((⟪ξ, half3Basis j⟫_ℝ : ℂ) * (𝓕 (w j) : 𝓢(Half3, ℂ)) ξ) +
      (-(8 * (π : ℂ) ^ 3 * Complex.I * (⟪ξ, half3Basis a⟫_ℝ : ℂ) *
          (starRingEnd ℂ) ((𝓕 φC : 𝓢(Half3, ℂ)) ξ) * (𝓕 pr : 𝓢(Half3, ℂ)) ξ)) *
        ((⟪ξ, half3Basis j⟫_ℝ : ℂ) ^ 2) +
      (16 * (π : ℂ) ^ 4 * (⟪ξ, half3Basis a⟫_ℝ : ℂ) *
          (starRingEnd ℂ) ((𝓕 φC : 𝓢(Half3, ℂ)) ξ) *
          ∑ k : Fin 3, (⟪ξ, half3Basis k⟫_ℝ : ℂ) * (𝓕 (w k) : 𝓢(Half3, ℂ)) ξ) *
        ((⟪ξ, half3Basis j⟫_ℝ : ℂ) ^ 2) := fun j ↦ by ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, sum_sq_inner_half3Basis]
  push_cast
  ring

private lemma inner_schwartz_stokesQ0 (ψ : 𝓢(Half3, ℝ))
    (hψ : tsupport (ψ : Half3 → ℝ) ⊆ halfSpaceSet)
    (f G : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)) (a : Fin 3) :
    ⟪(SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume,
      extZeroH 2 (stokesQ0 one_lt_two_ennreal ENNReal.ofNat_ne_top f G a)⟫_ℂ =
    ∑ j : Fin 3,
      ∫ ξ : Half3, hessianSymbol (half3Basis a) (half3Basis j) ξ *
        ⟪((𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM ψ) : 𝓢(Half3, ℂ)) ξ),
          (Lp.fourierTransformₗᵢ Half3 ℂ
            (extZeroH 2 (f j + G j)) : Half3 → ℂ) ξ⟫_ℂ := by
  rw [stokesQ0_eq, map_sum, inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_realSchwartz_extZeroH_restrictH ψ hψ, hessianMultLp_two, hessianMultL2_eq,
    Lp.inner_fourierMultiplierCLM_apply]
  refine integral_congr_ae ?_
  have hF : (Lp.fourierTransformₗᵢ Half3 ℂ
      ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume) : Half3 → ℂ) =ᵐ[volume]
      fun ξ ↦ (𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM ψ) : 𝓢(Half3, ℂ)) ξ := by
    have h := SchwartzMap.toLp_fourier_eq (SchwartzMap.postcompCLM Complex.ofRealCLM ψ)
    exact (EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : Half3 → ℂ)) h)).trans
      ((𝓕 (SchwartzMap.postcompCLM Complex.ofRealCLM ψ) : 𝓢(Half3, ℂ)).coeFn_toLp 2 volume)
  filter_upwards [coeFn_hessianSymbolLp (half3Basis a) (half3Basis j), hF] with ξ hs hf
  rw [hs]
  change hessianSymbol (half3Basis a) (half3Basis j) ξ *
      inner ℂ ((Lp.fourierTransformₗᵢ Half3 ℂ
        ((SchwartzMap.postcompCLM Complex.ofRealCLM ψ).toLp 2 volume) : Half3 → ℂ) ξ) _ = _
  rw [hf]
  rfl

private lemma isCurlFree_sub_stokesQ0 (w : Fin 3 → 𝓢(Half3, ℂ)) (pr : 𝓢(Half3, ℂ)) :
    let f : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun i ↦ restrictH 2 ((-Δ (w i) + ∂_{half3Basis i} pr).toLp 2 volume)
    let G : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun c ↦
        restrictH 2 ((∑ j : Fin 3, ∂_{half3Basis c} (∂_{half3Basis j} (w j))).toLp 2 volume)
    IsCurlFreeOnHalfSpace
      (fun a ↦ restrictH 2 ((∂_{half3Basis a} pr).toLp 2 volume) -
        stokesQ0 one_lt_two_ennreal ENNReal.ofNat_ne_top f G a) := by
  intro f G a b φ hφ
  set φC : 𝓢(Half3, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM φ
  have ha_supp :
      tsupport ((∂_{half3Basis a} φ : 𝓢(Half3, ℝ)) : Half3 → ℝ) ⊆ halfSpaceSet :=
    (tsupport_lineDerivOp_subset_half3 _ _).trans hφ
  have hb_supp :
      tsupport ((∂_{half3Basis b} φ : 𝓢(Half3, ℝ)) : Half3 → ℝ) ⊆ halfSpaceSet :=
    (tsupport_lineDerivOp_subset_half3 _ _).trans hφ
  rw [integral_realSchwartz_mul_extZeroH_eq_inner, integral_realSchwartz_mul_extZeroH_eq_inner,
    map_sub, map_sub, inner_sub_right, inner_sub_right]
  congr 1
  · rw [inner_realSchwartz_extZeroH_restrictH _ ha_supp,
      inner_realSchwartz_extZeroH_restrictH _ hb_supp,
      ← lineDerivOp_postcompCLM_half3, ← lineDerivOp_postcompCLM_half3,
      inner_schwartz_fourier_eq, inner_schwartz_fourier_eq]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    simp only [SchwartzMap.fourier_lineDerivOp_apply, smul_eq_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    ring
  · rw [inner_schwartz_stokesQ0 _ ha_supp, inner_schwartz_stokesQ0 _ hb_supp]
    refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    rw [← lineDerivOp_postcompCLM_half3, ← lineDerivOp_postcompCLM_half3]
    simp only [hessianSymbol_apply, RCLike.inner_apply', SchwartzMap.fourier_lineDerivOp_apply,
      smul_eq_mul, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
    push_cast
    ring

private lemma lineDerivOp_odd_half3 {ψ : 𝓢(Half3, ℂ)}
    (hodd : ∀ y : Half3, ψ (normalReflection Euclid2 0 y) = -ψ y) (a : Fin 3) (y : Half3) :
    (∂_{half3Basis a} ψ) (normalReflection Euclid2 0 y) =
      -((if a = 0 then (-1 : ℝ) else 1) • (∂_{half3Basis a} ψ) y) := by
  let R : Half3 →L[ℝ] Half3 := (normalLinearReflection Euclid2).toContinuousLinearMap
  have hcomp : (fun x : Half3 ↦ ψ (R x)) = fun x ↦ -ψ x := by
    ext x; rw [reflCLM_apply]; exact hodd x
  have hd1 : HasFDerivAt (fun x : Half3 ↦ ψ (R x))
      ((fderiv ℝ (ψ : Half3 → ℂ) (R y)).comp R) y :=
    ψ.differentiableAt.hasFDerivAt.comp y R.hasFDerivAt
  have hd2 : HasFDerivAt (fun x : Half3 ↦ -ψ x) (-(fderiv ℝ (ψ : Half3 → ℂ) y)) y :=
    ψ.differentiableAt.hasFDerivAt.neg
  rw [hcomp] at hd1
  have hfd := hd1.unique hd2
  have happ := congrArg (fun L : Half3 →L[ℝ] ℂ ↦ L (half3Basis a)) hfd
  simp only [ContinuousLinearMap.comp_apply, neg_apply] at happ
  have hR : R (half3Basis a) = (if a = 0 then (-1 : ℝ) else 1) • half3Basis a :=
    reflSign_apply_basis a
  rw [hR, map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv, reflCLM_apply] at happ
  have hsq : (if a = 0 then (-1 : ℝ) else 1) * (if a = 0 then (-1 : ℝ) else 1) = 1 := by
    fin_cases a <;> norm_num
  have hmul := congrArg (fun z : ℂ ↦ (if a = 0 then (-1 : ℝ) else 1) • z) happ
  rw [smul_smul, hsq, one_smul, smul_neg] at hmul
  exact hmul

private lemma laplacian_odd_half3 {ψ : 𝓢(Half3, ℂ)}
    (hodd : ∀ y : Half3, ψ (normalReflection Euclid2 0 y) = -ψ y) (y : Half3) :
    (Δ ψ) (normalReflection Euclid2 0 y) = -(Δ ψ) y := by
  rw [SchwartzMap.laplacian_eq_sum half3Basis, sum_apply, sum_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let s : ℝ := if a = 0 then (-1 : ℝ) else 1
  let R : Half3 →L[ℝ] Half3 := (normalLinearReflection Euclid2).toContinuousLinearMap
  have hcomp : (fun x : Half3 ↦ (∂_{half3Basis a} ψ) (R x)) =
      fun x ↦ -(s • (∂_{half3Basis a} ψ) x) := by
    ext x; rw [reflCLM_apply]; exact lineDerivOp_odd_half3 hodd a x
  have hd1 : HasFDerivAt (fun x : Half3 ↦ (∂_{half3Basis a} ψ) (R x))
      ((fderiv ℝ ((∂_{half3Basis a} ψ : 𝓢(Half3, ℂ)) : Half3 → ℂ) (R y)).comp R) y :=
    (∂_{half3Basis a} ψ).differentiableAt.hasFDerivAt.comp y R.hasFDerivAt
  have hd2 : HasFDerivAt (fun x : Half3 ↦ -(s • (∂_{half3Basis a} ψ) x))
      (-(s • fderiv ℝ ((∂_{half3Basis a} ψ : 𝓢(Half3, ℂ)) : Half3 → ℂ) y)) y :=
    ((∂_{half3Basis a} ψ).differentiableAt.hasFDerivAt.const_smul s).neg
  rw [hcomp] at hd1
  have hfd := hd1.unique hd2
  have happ := congrArg (fun L : Half3 →L[ℝ] ℂ ↦ L (half3Basis a)) hfd
  simp only [ContinuousLinearMap.comp_apply, neg_apply, smul_apply] at happ
  have hR : R (half3Basis a) = s • half3Basis a := reflSign_apply_basis a
  rw [hR, map_smul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv,
    ← SchwartzMap.lineDerivOp_apply_eq_fderiv, reflCLM_apply] at happ
  have hsq : s * s = 1 := by fin_cases a <;> simp [s]
  have hmul := congrArg (fun z : ℂ ↦ s • z) happ
  rw [smul_smul, hsq, one_smul, smul_neg, smul_smul, hsq, one_smul] at hmul
  exact hmul

private lemma extOddH_restrictH_of_odd {ψ : 𝓢(Half3, ℂ)}
    (hodd : ∀ y : Half3, ψ (normalReflection Euclid2 0 y) = -ψ y) :
    extOddH 2 (restrictH 2 (ψ.toLp 2 volume)) = ψ.toLp 2 volume := by
  apply Lp.ext
  have hzero_slice : ∀ᵐ y ∂(volume : Measure Half3), y.fst ≠ 0 := by
    have hqmp : QuasiMeasurePreserving (fun y : Half3 ↦ y.fst) volume volume :=
      Measure.quasiMeasurePreserving_fst.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
    have h0 : (volume : Measure ℝ) {t : ℝ | ¬t ≠ 0} = 0 := by
      have heq : {t : ℝ | ¬t ≠ 0} = {0} := by ext t; simp
      rw [heq, Real.volume_singleton]
    exact hqmp.ae (ae_iff.2 h0)
  have hrestr : (restrictH 2 (ψ.toLp 2 volume) : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (ψ : Half3 → ℂ) :=
    (coeFn_restrictH (ψ.toLp 2 volume)).trans (ae_restrict_of_ae (ψ.coeFn_toLp 2 volume))
  have hind := (ae_eq_restrict_iff_indicator_ae_eq measurableSet_halfSpaceSet).1 hrestr
  have hindρ :=
    (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae_eq_comp hind
  filter_upwards [coeFn_extOddH (restrictH 2 (ψ.toLp 2 volume)), hind, hindρ,
    ψ.coeFn_toLp 2 volume, hzero_slice] with y h1 h2 h3 h4 hy0
  rw [h1, h2, h4]
  simp only [Function.comp_apply] at h3
  rw [h3]
  have hrf : (normalReflection Euclid2 0 y).fst = -y.fst := by simp [normalReflection_apply]
  rcases lt_or_gt_of_ne hy0 with hlt | hgt
  · have h1' : y ∉ halfSpaceSet := by rw [mem_halfSpaceSet]; linarith
    have h2' : normalReflection Euclid2 0 y ∈ halfSpaceSet := by
      rw [mem_halfSpaceSet, hrf]; linarith
    rw [indicator_of_notMem h1', indicator_of_mem h2', hodd y, zero_sub, neg_neg]
  · have h1' : y ∈ halfSpaceSet := by rw [mem_halfSpaceSet]; exact hgt
    have h2' : normalReflection Euclid2 0 y ∉ halfSpaceSet := by
      rw [mem_halfSpaceSet, hrf]; linarith
    rw [indicator_of_mem h1', indicator_of_notMem h2', sub_zero]

private lemma extZeroH_injective (u v : Lp ℂ 2 (volume.restrict halfSpaceSet))
    (h : extZeroH 2 u = extZeroH 2 v) : u = v := by
  apply Lp.ext
  have heq : (extZeroH 2 u : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
      (extZeroH 2 v : Half3 → ℂ) :=
    ae_restrict_of_ae
      (EventuallyEq.of_eq (congrArg (fun f : Lp ℂ 2 volume ↦ (f : Half3 → ℂ)) h))
  filter_upwards [ae_restrict_of_ae (coeFn_extZeroH u), ae_restrict_of_ae (coeFn_extZeroH v),
    heq, ae_restrict_mem measurableSet_halfSpaceSet] with y hu hv huv hy
  rw [indicator_of_mem hy] at hu hv
  exact hu.symm.trans (huv.trans hv)

private lemma poissonDerivSymbol_half_eq_harmonicLambda (a : Fin 3) {t : ℝ} {ξ' : Euclid2}
    (hξ' : ξ' ≠ 0) :
    poissonDerivSymbol a (t / 2) ξ' * (Real.exp (-(2 * π * ‖ξ'‖ * (t / 2))) : ℂ) =
      -(2 : ℂ)⁻¹ * ((2 * π * ‖ξ'‖ * t : ℝ) : ℂ) * harmonicLambda a ξ' *
        (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) := by
  have hnorm : (‖ξ'‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ')
  have hexp : (Real.exp (-(2 * π * (t / 2) * ‖ξ'‖)) : ℂ) *
      (Real.exp (-(2 * π * ‖ξ'‖ * (t / 2))) : ℂ) =
      (Real.exp (-(2 * π * ‖ξ'‖ * t)) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
  match a with
  | 0 =>
    rw [poissonDerivSymbol_zero, harmonicLambda_zero, mul_assoc, mul_assoc, hexp]
    push_cast; ring
  | 1 =>
    rw [poissonDerivSymbol_one,
      show harmonicLambda 1 ξ' = -(Complex.I * (ξ' 0 : ℂ) / (‖ξ'‖ : ℂ))
        from harmonicLambda_succ 0 ξ', mul_assoc, mul_assoc, hexp]
    push_cast; field_simp [hnorm]
  | 2 =>
    rw [poissonDerivSymbol_two,
      show harmonicLambda 2 ξ' = -(Complex.I * (ξ' 1 : ℂ) / (‖ξ'‖ : ℂ))
        from harmonicLambda_succ 1 ξ', mul_assoc, mul_assoc, hexp]
    push_cast; field_simp [hnorm]

private lemma stokesOddHess_eq_sub_oddRefl (h12 : (1 : ℝ≥0∞) < 2)
    (w : Fin 3 → 𝓢(Half3, ℂ)) (pr : 𝓢(Half3, ℂ))
    (hodd : ∀ i : Fin 3, ∀ y : Half3, w i (normalReflection Euclid2 0 y) = -w i y)
    (i a b : Fin 3) :
    let f : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun j ↦ restrictH 2 ((-Δ (w j) + ∂_{half3Basis j} pr).toLp 2 volume)
    let G : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun c ↦
        restrictH 2 ((∑ j : Fin 3, ∂_{half3Basis c} (∂_{half3Basis j} (w j))).toLp 2 volume)
    let h := fun c ↦
      restrictH 2 ((∂_{half3Basis c} pr).toLp 2 volume) -
        stokesQ0 h12 ENNReal.ofNat_ne_top f G c
    stokesOddHess h12 ENNReal.ofNat_ne_top f G i a b =
      restrictH 2 ((∂_{half3Basis a} (∂_{half3Basis b} (w i))).toLp 2 volume) -
        restrictH 2 (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))) := by
  intro f G h
  have hF0_eq : stokesF0 h12 ENNReal.ofNat_ne_top f G i =
      restrictH 2 ((Δ (w i)).toLp 2 volume) - h i := by
    rw [stokesF0_eq]
    have hf_split : f i = -restrictH 2 ((Δ (w i)).toLp 2 volume) +
        restrictH 2 ((∂_{half3Basis i} pr).toLp 2 volume) := by
      dsimp only [f]
      rw [schwartz_toLp_add_half3, schwartz_toLp_neg_half3, map_add, map_neg]
    rw [hf_split]; dsimp only [h]; abel
  have hL2 : hessianMultL2 (half3Basis a) (half3Basis b) ((Δ (w i)).toLp 2 volume) =
      (∂_{half3Basis a} (∂_{half3Basis b} (w i))).toLp 2 volume := by
    rw [hessianMultL2_eq]
    exact (SchwartzMap.toLp_lineDerivOp_lineDerivOp_eq_fourierMultiplierCLM
      (w i) (half3Basis a) (half3Basis b)).symm
  have hoddF : extOddH 2 (stokesF0 h12 ENNReal.ofNat_ne_top f G i) =
      (Δ (w i)).toLp 2 volume - extOddH 2 (h i) := by
    rw [hF0_eq, map_sub, extOddH_restrictH_of_odd (laplacian_odd_half3 (hodd i))]
  have h1 := stokesOddHess_eq h12 ENNReal.ofNat_ne_top f G i a b
  have h2 : hessianMultLp h12 ENNReal.ofNat_ne_top (half3Basis a) (half3Basis b)
        (extOddH 2 (stokesF0 h12 ENNReal.ofNat_ne_top f G i)) =
      (∂_{half3Basis a} (∂_{half3Basis b} (w i))).toLp 2 volume -
        hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i)) := by
    rw [hoddF, hessianMultLp_two]
    exact ((hessianMultL2 (half3Basis a) (half3Basis b)).map_sub _ _).trans
      (congrArg (· - hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))) hL2)
  exact h1.trans ((congrArg (restrictH 2) h2).trans ((restrictH 2).map_sub _ _))

private lemma ae_snd_ne_zero_half3 : ∀ᵐ y : Half3 ∂volume, y.snd ≠ 0 := by
  have hq₂ : QuasiMeasurePreserving (fun y : Half3 ↦ y.snd) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
  have hne0 : ∀ᵐ ξ' ∂(volume : Measure Euclid2), ξ' ≠ 0 := by
    refine ae_iff.2 ?_
    have heq : {ξ' : Euclid2 | ¬ξ' ≠ 0} = {0} := by ext ξ'; simp
    rw [heq, measure_singleton]
  exact hq₂.ae hne0

private lemma stokesHalfSpace_p1_of_tf (h12 : (1 : ℝ≥0∞) < 2)
    {f G h : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)}
    {D2w : Fin 3 → Fin 3 → Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)}
    {c0 : Euclid2 → ℂ}
    (hGa : ∀ a : Fin 3, G a = ∑ i : Fin 3, D2w i a i)
    (hc_lam_eq : ∀ a : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (h a)) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          (harmonicLambda a y.snd * c0 y.snd) *
            (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hOdd_eq : ∀ i a b : Fin 3,
      stokesOddHess h12 ENNReal.ofNat_ne_top f G i a b =
        D2w i a b - restrictH 2 (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))))
    (hOdd_TF : ∀ i a b : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (restrictH 2
        (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))))) : Half3 → ℂ)
        =ᵐ[volume]
      fun y ↦ if 0 < y.fst then
        ((if a = 0 then (2 : ℂ)⁻¹ * harmonicLambda b y.snd else 0) +
          (if b = 0 then (2 : ℂ)⁻¹ * harmonicLambda a y.snd else 0) -
          (2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) *
            harmonicLambda a y.snd * harmonicLambda b y.snd) *
          (harmonicLambda i y.snd * c0 y.snd) *
          (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (a : Fin 3) :
    stokesGradP1 h12 ENNReal.ofNat_ne_top f G a = h a := by
  apply extZeroH_injective
  apply tangentialFourierL2.injective
  apply Lp.ext
  have hdiff : stokesGradP1 h12 ENNReal.ofNat_ne_top f G a =
      (2 : ℂ) • ∑ i : Fin 3, restrictH 2
        (hessianMultL2 (half3Basis a) (half3Basis i) (extOddH 2 (h i))) := by
    rw [stokesGradP1_eq, hGa a]
    congr 1
    simp_rw [hOdd_eq, Finset.sum_sub_distrib, sub_sub_cancel]
  rw [hdiff, map_smul, map_sum, map_smul, map_sum]
  filter_upwards [Lp.coeFn_smul (2 : ℂ) (∑ i : Fin 3, tangentialFourierL2 (extZeroH 2
      (restrictH 2 (hessianMultL2 (half3Basis a) (half3Basis i) (extOddH 2 (h i)))))),
    Lp.coeFn_finsetSum Finset.univ (fun i ↦ tangentialFourierL2 (extZeroH 2
      (restrictH 2 (hessianMultL2 (half3Basis a) (half3Basis i) (extOddH 2 (h i)))))),
    ae_all_iff.2 (fun i ↦ hOdd_TF i a i), hc_lam_eq a, ae_snd_ne_zero_half3]
    with y h1 h2 h3 h4 hξ'
  rw [h1, Pi.smul_apply, h2, Finset.sum_apply, h4, smul_eq_mul]
  simp_rw [h3]
  by_cases hy : 0 < y.fst
  · simp only [hy, ite_true]
    have hsq0 : ∑ i : Fin 3, (harmonicLambda i y.snd) ^ 2 = 0 := sum_sq_harmonicLambda hξ'
    have hsplit : ∀ i : Fin 3,
        ((if a = 0 then (2 : ℂ)⁻¹ * harmonicLambda i y.snd else 0) +
          (if i = 0 then (2 : ℂ)⁻¹ * harmonicLambda a y.snd else 0) -
          (2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) *
            harmonicLambda a y.snd * harmonicLambda i y.snd) *
          (harmonicLambda i y.snd * c0 y.snd) *
          (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) =
        ((if a = 0 then (2 : ℂ)⁻¹ else 0) * c0 y.snd *
          (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ)) * (harmonicLambda i y.snd) ^ 2 +
        (if i = 0 then (2 : ℂ)⁻¹ * harmonicLambda a y.snd * harmonicLambda 0 y.snd *
          c0 y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) -
        ((2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) * harmonicLambda a y.snd *
          c0 y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ)) *
          (harmonicLambda i y.snd) ^ 2 := by
      intro i; by_cases ha : a = 0 <;> by_cases hi : i = 0 <;> simp [ha, hi] <;> ring
    simp_rw [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsq0]
    simp only [mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, harmonicLambda_zero]
    ring
  · simp [hy]

private lemma stokesHMat_tf (h12 : (1 : ℝ≥0∞) < 2)
    {f G h : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)}
    {c0 : Euclid2 → ℂ}
    (hc_lam_eq : ∀ a : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (h a)) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          (harmonicLambda a y.snd * c0 y.snd) *
            (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hP1 : ∀ a : Fin 3, stokesGradP1 h12 ENNReal.ofNat_ne_top f G a = h a)
    (c1 c2 : Fin 3) :
    (tangentialFourierL2 (extZeroH 2
      (stokesHMat h12 ENNReal.ofNat_ne_top f G c1 c2)) : Half3 → ℂ) =ᵐ[volume]
    fun y ↦ if 0 < y.fst then
      harmonicLambda c1 y.snd * harmonicLambda c2 y.snd * c0 y.snd *
        (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := by
  have htang : ∀ (m n : Fin 2),
      (tangentialFourierL2 (extZeroH 2 (-restrictH 2 (hessianMult2DLp h12
        ENNReal.ofNat_ne_top (euclid2Basis m) (euclid2Basis n) (extZeroH 2 (h 0))))) :
        Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then
        harmonicLambda m.succ y.snd * harmonicLambda n.succ y.snd * c0 y.snd *
          (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := fun m n ↦ by
    rw [hessianMult2DLp_two, map_neg, map_neg]
    filter_upwards [Lp.coeFn_neg (tangentialFourierL2 (extZeroH 2 (restrictH 2
        (hessianMult2DL2 (euclid2Basis m) (euclid2Basis n) (extZeroH 2 (h 0)))))),
      tangentialFourierL2_extZeroH_restrictH
        (hessianMult2DL2 (euclid2Basis m) (euclid2Basis n) (extZeroH 2 (h 0))),
      tangentialFourierL2_hessianMult2DL2 (euclid2Basis m) (euclid2Basis n) (extZeroH 2 (h 0)),
      hc_lam_eq 0, ae_snd_ne_zero_half3] with y hn h1 h2 h3 hξ'
    rw [hn, Pi.neg_apply, h1]
    by_cases hy : 0 < y.fst
    · simp only [hy, ite_true]
      rw [h2, h3]
      simp only [hy, ite_true]
      have hbm : ⟪y.snd, euclid2Basis m⟫_ℝ = y.snd m := by
        rw [euclid2Basis_apply, EuclideanSpace.inner_single_right]; simp
      have hbn : ⟪y.snd, euclid2Basis n⟫_ℝ = y.snd n := by
        rw [euclid2Basis_apply, EuclideanSpace.inner_single_right]; simp
      simp only [harmonicLambda_zero, one_mul, hessianSymbol_apply, hbm, hbn, harmonicLambda_succ]
      have hnorm : (‖y.snd‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hξ')
      push_cast
      field_simp [hnorm]
      ring_nf
      rw [Complex.I_sq]
      ring
    · simp [hy]
  have hzero_left : ∀ a : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (h a)) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          harmonicLambda 0 y.snd * harmonicLambda a y.snd * c0 y.snd *
            (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := fun a ↦ by
    filter_upwards [hc_lam_eq a] with y hy
    rw [hy]; by_cases ht : 0 < y.fst <;> simp [ht, harmonicLambda_zero]
  have hzero_right : ∀ a : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (h a)) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          harmonicLambda a y.snd * harmonicLambda 0 y.snd * c0 y.snd *
            (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := fun a ↦ by
    filter_upwards [hc_lam_eq a] with y hy
    rw [hy]; by_cases ht : 0 < y.fst <;> simp [ht, harmonicLambda_zero]
  rw [stokesHMat_eq]
  simp_rw [hP1]
  match c1, c2 with
  | 0, a => exact hzero_left a
  | 1, 0 => exact hzero_right 1
  | 2, 0 => exact hzero_right 2
  | 1, 1 => exact htang 0 0
  | 1, 2 => exact htang 0 1
  | 2, 1 => exact htang 1 0
  | 2, 2 => exact htang 1 1

private lemma stokesK_tf (h12 : (1 : ℝ≥0∞) < 2)
    {f G h : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)}
    {c0 : Euclid2 → ℂ}
    (hc_lam_eq : ∀ a : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (h a)) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          (harmonicLambda a y.snd * c0 y.snd) *
            (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hP1 : ∀ a : Fin 3, stokesGradP1 h12 ENNReal.ofNat_ne_top f G a = h a)
    (a b i : Fin 3) :
    (tangentialFourierL2 (extZeroH 2 (poissonDerivOpL a 2 ENNReal.ofNat_ne_top
      (stokesHMat h12 ENNReal.ofNat_ne_top f G b i))) : Half3 → ℂ) =ᵐ[volume]
    fun y ↦ if 0 < y.fst then
      -(2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) *
        harmonicLambda a y.snd * harmonicLambda b y.snd * harmonicLambda i y.snd *
        c0 y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := by
  have hq_half : QuasiMeasurePreserving (fun y : Half3 ↦ WithLp.toLp 2 (y.fst / 2, y.snd))
      volume volume := by
    have hmeas_toLp : Measurable (@WithLp.toLp 2 (ℝ × Euclid2)) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × Euclid2)).symm.toContinuousLinearEquiv.continuous.measurable
    have hmeas_ofLp : Measurable (@WithLp.ofLp 2 (ℝ × Euclid2)) :=
      (WithLp.linearEquiv 2 ℝ (ℝ × Euclid2)).toContinuousLinearEquiv.continuous.measurable
    have hm : Measurable (fun t : ℝ ↦ t / 2) := measurable_id.div_const 2
    have hm_prod : Measurable (Prod.map (fun t : ℝ ↦ t / 2) (id : Euclid2 → Euclid2)) :=
      hm.prodMap measurable_id
    have hm_half : Measurable (fun y : Half3 ↦ WithLp.toLp 2 (y.fst / 2, y.snd)) :=
      hmeas_toLp.comp (hm_prod.comp hmeas_ofLp)
    refine ⟨hm_half.aemeasurable, Measure.AbsolutelyContinuous.mk fun s hs hs0 ↦ ?_⟩
    rw [Measure.map_apply hm_half hs]
    have hpre : (fun y : Half3 ↦ WithLp.toLp 2 (y.fst / 2, y.snd)) ⁻¹' s =
        (@WithLp.ofLp 2 (ℝ × Euclid2)) ⁻¹'
          (Prod.map (fun t : ℝ ↦ t / 2) id ⁻¹'
            ((@WithLp.toLp 2 (ℝ × Euclid2)) ⁻¹' s)) := by
      ext y; rfl
    have hmeas_s' : MeasurableSet ((@WithLp.toLp 2 (ℝ × Euclid2)) ⁻¹' s) := hmeas_toLp hs
    rw [hpre, volume_preserving_half3_ofLp.measure_preimage (hm_prod hmeas_s').nullMeasurableSet]
    have hmap2 : Measure.map (Prod.map (fun t : ℝ ↦ t / 2) (id : Euclid2 → Euclid2))
        ((volume : Measure ℝ).prod (volume : Measure Euclid2)) =
        (2 : ℝ≥0∞) • ((volume : Measure ℝ).prod (volume : Measure Euclid2)) := by
      have h1' : Measure.map (fun t : ℝ ↦ t / 2) (volume : Measure ℝ) =
          (2 : ℝ≥0∞) • (volume : Measure ℝ) := by
        have heq : (fun t : ℝ ↦ t / 2) = fun t ↦ (2⁻¹ : ℝ) * t := by ext t; ring
        rw [heq, Real.map_volume_mul_left (by norm_num)]
        norm_num
      rw [← Measure.map_prod_map _ _ hm measurable_id, h1', Measure.map_id, Measure.prod_smul_left]
    have hval := congrArg (fun μ : Measure (ℝ × Euclid2) ↦
      μ ((@WithLp.toLp 2 (ℝ × Euclid2)) ⁻¹' s)) hmap2
    rw [Measure.map_apply hm_prod hmeas_s', smul_apply, smul_eq_mul] at hval
    rw [hval, volume_preserving_half3_toLp.measure_preimage hs.nullMeasurableSet, hs0, mul_zero]
  filter_upwards [tangentialFourierL2_poissonDerivOpL a
      (stokesHMat h12 ENNReal.ofNat_ne_top f G b i),
    hq_half.ae (stokesHMat_tf h12 hc_lam_eq hP1 b i), ae_snd_ne_zero_half3] with y h1 h2 hξ'
  rw [h1]
  by_cases hy : 0 < y.fst
  · have hy2 : 0 < y.fst / 2 := half_pos hy
    simp only [hy, ite_true]
    rw [h2]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, hy2, ite_true]
    have hsym := poissonDerivSymbol_half_eq_harmonicLambda a (t := y.fst) hξ'
    have hre : poissonDerivSymbol a (y.fst / 2) y.snd *
          (harmonicLambda b y.snd * harmonicLambda i y.snd * c0 y.snd *
            (Real.exp (-(2 * π * ‖y.snd‖ * (y.fst / 2))) : ℂ)) =
        (poissonDerivSymbol a (y.fst / 2) y.snd *
            (Real.exp (-(2 * π * ‖y.snd‖ * (y.fst / 2))) : ℂ)) *
          (harmonicLambda b y.snd * harmonicLambda i y.snd * c0 y.snd) := by ring
    rw [hre, hsym]; ring
  · simp [hy]

private lemma stokesHalfSpace_hess_of_tf (h12 : (1 : ℝ≥0∞) < 2)
    {f G h : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)}
    {D2w : Fin 3 → Fin 3 → Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet)}
    {c0 : Euclid2 → ℂ}
    (hc_lam_eq : ∀ a : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (h a)) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          (harmonicLambda a y.snd * c0 y.snd) *
            (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hOdd_eq : ∀ i a b : Fin 3,
      stokesOddHess h12 ENNReal.ofNat_ne_top f G i a b =
        D2w i a b - restrictH 2 (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))))
    (hOdd_TF : ∀ i a b : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (restrictH 2
        (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))))) : Half3 → ℂ)
        =ᵐ[volume]
      fun y ↦ if 0 < y.fst then
        ((if a = 0 then (2 : ℂ)⁻¹ * harmonicLambda b y.snd else 0) +
          (if b = 0 then (2 : ℂ)⁻¹ * harmonicLambda a y.snd else 0) -
          (2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) *
            harmonicLambda a y.snd * harmonicLambda b y.snd) *
          (harmonicLambda i y.snd * c0 y.snd) *
          (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0)
    (hP1 : ∀ a : Fin 3, stokesGradP1 h12 ENNReal.ofNat_ne_top f G a = h a)
    (i a b : Fin 3) :
    D2w i a b = stokesHalfSpaceHess h12 ENNReal.ofNat_ne_top f G i a b := by
  let T : Lp ℂ 2 (volume.restrict halfSpaceSet) →ₗ[ℂ] Lp ℂ 2 (volume : Measure Half3) :=
    tangentialFourierL2.toLinearEquiv.toLinearMap.comp (extZeroH 2).toLinearMap
  have hT_inj : Function.Injective T := tangentialFourierL2.injective.comp extZeroH_injective
  have hT_eq : ∀ u, T u = tangentialFourierL2 (extZeroH 2 u) := fun _ ↦ rfl
  have hu_ite_TF : ∀ (c1 c2 : Fin 3),
      (T (if c1 = 0 then (2 : ℂ)⁻¹ •
        stokesHMat h12 ENNReal.ofNat_ne_top f G c2 i else 0) : Half3 → ℂ) =ᵐ[volume]
      fun y ↦ if 0 < y.fst then
        (if c1 = 0 then (2 : ℂ)⁻¹ * harmonicLambda c2 y.snd * harmonicLambda i y.snd *
          c0 y.snd * (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0) else 0 := by
    intro c1 c2
    by_cases hc1 : c1 = 0
    · simp only [hc1, ite_true]
      rw [T.map_smul]
      filter_upwards [Lp.coeFn_smul (2 : ℂ)⁻¹ (T (stokesHMat h12 ENNReal.ofNat_ne_top f G c2 i)),
        stokesHMat_tf h12 hc_lam_eq hP1 c2 i] with y h1 h2
      rw [h1, Pi.smul_apply, hT_eq, h2, smul_eq_mul]
      by_cases hy : 0 < y.fst <;> simp [hy]; ring
    · simp only [hc1, ite_false]
      rw [T.map_zero]
      filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Half3)] with y h1
      rw [h1]; simp
  let u1 := restrictH 2 (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i)))
  let u2 : Lp ℂ 2 (volume.restrict halfSpaceSet) :=
    if a = 0 then (2 : ℂ)⁻¹ • stokesHMat h12 ENNReal.ofNat_ne_top f G b i else 0
  let u3 : Lp ℂ 2 (volume.restrict halfSpaceSet) :=
    if b = 0 then (2 : ℂ)⁻¹ • stokesHMat h12 ENNReal.ofNat_ne_top f G a i else 0
  let u4 := poissonDerivOpL a 2 ENNReal.ofNat_ne_top
    (stokesHMat h12 ENNReal.ofNat_ne_top f G b i)
  have hu1_eq : u1 = u2 + (u3 + u4) := by
    apply hT_inj
    have hT3 : T (u2 + (u3 + u4)) = T u2 + (T u3 + T u4) :=
      (T.map_add u2 _).trans (congrArg (T u2 + ·) (T.map_add u3 u4))
    rw [hT3]
    apply Lp.ext
    filter_upwards [hOdd_TF i a b, Lp.coeFn_add (T u2) (T u3 + T u4),
      Lp.coeFn_add (T u3) (T u4), hu_ite_TF a b, hu_ite_TF b a,
      stokesK_tf h12 hc_lam_eq hP1 a b i] with y h1 ha2 ha3 h2 h3 h4
    rw [ha2, Pi.add_apply, ha3, Pi.add_apply, h2, h3, hT_eq u1, h1, hT_eq u4, h4]
    by_cases hy : 0 < y.fst
    · simp only [hy, ite_true]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb] <;> ring
    · simp [hy]
  rw [stokesHalfSpaceHess_eq, hOdd_eq i a b]
  change D2w i a b = D2w i a b - u1 + u2 + u3 + u4
  rw [hu1_eq]
  abel

/-- Exact $L^2(H)$ half-space Stokes representation for Schwartz fields $(w, \pi)$ on `Half3`
where $w$ is odd in the normal coordinate $y_0$. -/
theorem stokesHalfSpace_eq_of_schwartz_odd (h12 : (1 : ℝ≥0∞) < 2)
    (w : Fin 3 → 𝓢(Half3, ℂ)) (pr : 𝓢(Half3, ℂ))
    (hodd : ∀ i : Fin 3, ∀ y : Half3, w i (normalReflection Euclid2 0 y) = -w i y) :
    let f : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun i ↦ restrictH 2 ((-Δ (w i) + ∂_{half3Basis i} pr).toLp 2 volume)
    let G : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
      fun a ↦
        restrictH 2 ((∑ j : Fin 3, ∂_{half3Basis a} (∂_{half3Basis j} (w j))).toLp 2 volume)
    (∀ a : Fin 3, restrictH 2 ((∂_{half3Basis a} pr).toLp 2 volume) =
        stokesHalfSpaceGradP h12 ENNReal.ofNat_ne_top f G a) ∧
    (∀ i a b : Fin 3,
        restrictH 2 ((∂_{half3Basis a} (∂_{half3Basis b} (w i))).toLp 2 volume) =
          stokesHalfSpaceHess h12 ENNReal.ofNat_ne_top f G i a b) := by
  intro f G
  let Dpr : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
    fun a ↦ restrictH 2 ((∂_{half3Basis a} pr).toLp 2 volume)
  let D2w : Fin 3 → Fin 3 → Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
    fun i a b ↦ restrictH 2 ((∂_{half3Basis a} (∂_{half3Basis b} (w i))).toLp 2 volume)
  let h : Fin 3 → Lp ℂ 2 (volume.restrict halfSpaceSet) :=
    fun a ↦ Dpr a - stokesQ0 h12 ENNReal.ofNat_ne_top f G a
  have hharm : ∀ a : Fin 3, IsHarmonicOnHalfSpace (h a) :=
    fun a ↦ isHarmonic_sub_stokesQ0 w pr a
  have hcurl : IsCurlFreeOnHalfSpace h := isCurlFree_sub_stokesQ0 w pr
  choose c hc_meas hc_eq using fun a ↦ exists_tangentialFourier_of_harmonic_halfSpace (hharm a)
  have hq₂ : QuasiMeasurePreserving (fun y : Half3 ↦ y.snd) volume volume :=
    Measure.quasiMeasurePreserving_snd.comp volume_preserving_half3_ofLp.quasiMeasurePreserving
  have hc_rel : ∀ a : Fin 3, ∀ᵐ ξ' ∂(volume : Measure Euclid2),
      c a ξ' = harmonicLambda a ξ' * c 0 ξ' := fun a ↦ by
    match a with
    | 0 => exact Eventually.of_forall fun ξ' ↦ by simp [harmonicLambda_zero]
    | 1 =>
      filter_upwards [tangentialFourier_curlFree_halfSpace hc_meas hc_eq hcurl 0] with ξ' hξ'
      rw [show harmonicLambda 1 ξ' = -(Complex.I * (ξ' 0 : ℂ) / (‖ξ'‖ : ℂ)) from
        harmonicLambda_succ 0 ξ']
      exact hξ'
    | 2 =>
      filter_upwards [tangentialFourier_curlFree_halfSpace hc_meas hc_eq hcurl 1] with ξ' hξ'
      rw [show harmonicLambda 2 ξ' = -(Complex.I * (ξ' 1 : ℂ) / (‖ξ'‖ : ℂ)) from
        harmonicLambda_succ 1 ξ']
      exact hξ'
  have hc_lam_meas : ∀ a : Fin 3,
      AEStronglyMeasurable (fun ξ' ↦ harmonicLambda a ξ' * c 0 ξ') volume :=
    fun a ↦ (hc_meas a).congr (hc_rel a)
  have hc_lam_eq : ∀ a : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (h a)) : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ if 0 < y.fst then
          (harmonicLambda a y.snd * c 0 y.snd) *
            (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := fun a ↦ by
    filter_upwards [hc_eq a, hq₂.ae (hc_rel a)] with y h1 h2
    rw [h1, h2]
  have hOdd_eq : ∀ i a b : Fin 3,
      stokesOddHess h12 ENNReal.ofNat_ne_top f G i a b =
        D2w i a b - restrictH 2 (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))) :=
    fun i a b ↦ stokesOddHess_eq_sub_oddRefl h12 w pr hodd i a b
  have hOdd_TF : ∀ i a b : Fin 3,
      (tangentialFourierL2 (extZeroH 2 (restrictH 2
        (hessianMultL2 (half3Basis a) (half3Basis b) (extOddH 2 (h i))))) : Half3 → ℂ)
        =ᵐ[volume]
      fun y ↦ if 0 < y.fst then
        ((if a = 0 then (2 : ℂ)⁻¹ * harmonicLambda b y.snd else 0) +
          (if b = 0 then (2 : ℂ)⁻¹ * harmonicLambda a y.snd else 0) -
          (2 : ℂ)⁻¹ * ((2 * π * ‖y.snd‖ * y.fst : ℝ) : ℂ) *
            harmonicLambda a y.snd * harmonicLambda b y.snd) *
          (harmonicLambda i y.snd * c 0 y.snd) *
          (Real.exp (-(2 * π * ‖y.snd‖ * y.fst)) : ℂ) else 0 := fun i a b ↦
    tangentialFourierL2_restrictH_hessianMultL2_extOddH (hc_lam_meas i) (hc_lam_eq i) a b
  have hGa : ∀ a : Fin 3, G a = ∑ i : Fin 3, D2w i a i := fun a ↦ by
    dsimp only [G, D2w]; rw [schwartz_toLp_sum_half3, map_sum]
  have hP1 : ∀ a : Fin 3, stokesGradP1 h12 ENNReal.ofNat_ne_top f G a = h a :=
    stokesHalfSpace_p1_of_tf h12 hGa hc_lam_eq hOdd_eq hOdd_TF
  refine ⟨fun a ↦ ?_, fun i a b ↦
      stokesHalfSpace_hess_of_tf h12 hc_lam_eq hOdd_eq hOdd_TF hP1 i a b⟩
  change Dpr a = stokesHalfSpaceGradP h12 ENNReal.ofNat_ne_top f G a
  rw [stokesHalfSpaceGradP_eq, hP1 a]; dsimp only [h]; abel

end SmoothHalfSpaceStokes

/-! ### Section 2: Sobolev Density Extension on the Half-Space -/

section SobolevHalfSpaceStokes

private lemma stokesHalfSpace_eq_of_oddTestFun {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ∞) (ψ : Fin 3 → 𝓓((⊤ : Opens Half3), ℝ)) (χ : 𝓓((⊤ : Opens Half3), ℝ)) :
    let R_Lp : Lp ℂ p (volume : Measure Half3) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
      (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
        (measurePreserving_normalReflection (E := Euclid2) 0)).toContinuousLinearMap
    let Dpr : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) := fun a ↦
      restrictH p ((gradEntryC (half3Basis a)).compLpL p volume
        (lpOfTopL Half3 Half3 p (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p χ))))
    let D2raw : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume : Measure Half3) := fun i a b ↦
      (hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
        (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p
          (Wkp.iteratedGradient 1
            (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ i))))
    let D2odd : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
      fun i a b ↦
        restrictH p ((2 : ℂ)⁻¹ • (D2raw i a b -
          (((if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) •
            R_Lp (D2raw i a b)))
    let f := fun i ↦ -(∑ k : Fin 3, D2odd i k k) + Dpr i
    let G := fun a ↦ ∑ j : Fin 3, D2odd j a j
    (∀ a : Fin 3, Dpr a = stokesHalfSpaceGradP hp hpt f G a) ∧
    (∀ i a b : Fin 3, D2odd i a b = stokesHalfSpaceHess hp hpt f G i a b) := by
  intro R_Lp Dpr D2raw D2odd f G
  let wS : Fin 3 → 𝓢(Half3, ℂ) := fun i ↦ testFunToSchwartzC (oddTestFunHalf3 (ψ i))
  let prS : 𝓢(Half3, ℂ) := testFunToSchwartzC χ
  let fFun : Fin 3 → Half3 → ℂ := fun i y ↦ (-Δ (wS i) + ∂_{half3Basis i} prS) y
  let GFun : Fin 3 → Half3 → ℂ :=
    fun a y ↦ (∑ j : Fin 3, ∂_{half3Basis a} (∂_{half3Basis j} (wS j))) y
  have hf_mem : ∀ q : ℝ≥0∞, ∀ i : Fin 3,
      MemLp (fFun i) q (volume.restrict halfSpaceSet) :=
    fun q i ↦ (SchwartzMap.memLp _ q volume).restrict halfSpaceSet
  have hG_mem : ∀ q : ℝ≥0∞, ∀ a : Fin 3,
      MemLp (GFun a) q (volume.restrict halfSpaceSet) :=
    fun q a ↦ (SchwartzMap.memLp _ q volume).restrict halfSpaceSet
  have hDpr_ae : ∀ a : Fin 3,
      (Dpr a : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        fun y ↦ (∂_{half3Basis a} prS) y := by
    intro a
    filter_upwards [coeFn_restrictH (p := p) _,
      ae_restrict_of_ae ((gradEntryC (half3Basis a)).coeFn_compLpL
        (lpOfTopL Half3 Half3 p (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p χ)))),
      ae_restrict_of_ae (coeFn_lpOfTopL (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p χ))),
      ae_restrict_of_ae (W1p.gradient_ofTestFunctionₗ_top_ae (p := p) χ)] with y h0 h1 h2 h3
    rw [h0, h1, h2, h3, lineDerivOp_testFunToSchwartzC, iteratedGradientTestFunction_zero]
  have hD2raw_ae : ∀ i a b : Fin 3,
      (D2raw i a b : Half3 → ℂ) =ᵐ[volume]
        fun y ↦ (∂_{half3Basis a} (∂_{half3Basis b} (testFunToSchwartzC (ψ i)))) y := by
    intro i a b
    have hgrad : (iteratedGradientTestFunctionLp (mu := volume) (Omega := ⊤) p 1 (ψ i) :
        Half3 → (Half3 →L[ℝ] Half3)) =ᵐ[volume] iteratedGradientTestFunction (ψ i) 1 :=
      (iteratedGradientTestFunctionLp_apply_ae (mu := volume) p 1 (ψ i)).filter_mono
        (ae_mono (by rw [Opens.coe_top, Measure.restrict_univ]))
    have hEq :=
      Wkp.iteratedGradient_ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 1 (ψ i)
    filter_upwards [(hessEntryC (half3Basis a) (half3Basis b)).coeFn_compLpL
        (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p
          (Wkp.iteratedGradient 1
            (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ i)))),
      coeFn_lpOfTopL (Wkp.iteratedGradient 1
        (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ i))),
      (EventuallyEq.of_eq (congrArg
        (fun u : Lp (Half3 →L[ℝ] Half3) p
            (volume.restrict ((⊤ : Opens Half3) : Set Half3)) ↦
          (u : Half3 → (Half3 →L[ℝ] Half3))) hEq)).trans hgrad] with y h1 h2 h3
    rw [h1, h2, h3, secondLineDerivOp_testFunToSchwartzC]
  have hD2_ae : ∀ i a b : Fin 3,
      (D2odd i a b : Half3 → ℂ) =ᵐ[volume.restrict halfSpaceSet]
        fun y ↦ (∂_{half3Basis a} (∂_{half3Basis b} (wS i))) y := by
    intro i a b
    set s : ℂ :=
      (((if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ)
    have hcomp : (R_Lp (D2raw i a b) : Half3 → ℂ) =ᵐ[volume]
        (D2raw i a b : Half3 → ℂ) ∘ (normalReflection Euclid2 0) :=
      Lp.coeFn_compMeasurePreserving (D2raw i a b)
        (measurePreserving_normalReflection (E := Euclid2) 0)
    have hD2ρ :=
      (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae_eq_comp
        (hD2raw_ae i a b)
    filter_upwards [coeFn_restrictH (p := p) _,
      ae_restrict_of_ae (Lp.coeFn_smul (2 : ℂ)⁻¹ (D2raw i a b - s • R_Lp (D2raw i a b))),
      ae_restrict_of_ae (Lp.coeFn_sub (D2raw i a b) (s • R_Lp (D2raw i a b))),
      ae_restrict_of_ae (Lp.coeFn_smul s (R_Lp (D2raw i a b))),
      ae_restrict_of_ae (hD2raw_ae i a b), ae_restrict_of_ae hcomp, ae_restrict_of_ae hD2ρ]
      with y h0 h1 h2 h3 h4 h5 h6
    rw [h0, h1, Pi.smul_apply, h2, Pi.sub_apply, h3, Pi.smul_apply, h4, h5, Function.comp_apply]
    simp only [Function.comp_apply] at h6
    rw [h6, smul_eq_mul, smul_eq_mul]
    exact (secondLineDerivOp_oddTestFunHalf3 (ψ i) a b y).symm
  have hf_eq : ∀ i, f i = (hf_mem p i).toLp (fFun i) := fun i ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_add (-(∑ k : Fin 3, D2odd i k k)) (Dpr i),
      Lp.coeFn_neg (∑ k : Fin 3, D2odd i k k),
      Lp.coeFn_finsetSum Finset.univ (fun k ↦ D2odd i k k),
      ae_all_iff.2 (fun k ↦ hD2_ae i k k), hDpr_ae i, (hf_mem p i).coeFn_toLp]
      with y h1 h2 h3 h4 h5 h6
    rw [h1, Pi.add_apply, h2, Pi.neg_apply, h3, Finset.sum_apply, h5, h6]
    simp only [fFun, add_apply, neg_apply, SchwartzMap.laplacian_eq_sum half3Basis, sum_apply]
    congr 2
    exact Finset.sum_congr rfl fun k _ ↦ h4 k
  have hG_eq : ∀ a, G a = (hG_mem p a).toLp (GFun a) := fun a ↦ by
    apply Lp.ext
    filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun j ↦ D2odd j a j),
      ae_all_iff.2 (fun j ↦ hD2_ae j a j), (hG_mem p a).coeFn_toLp] with y h1 h2 h3
    rw [h1, Finset.sum_apply, h3]
    simp only [GFun, sum_apply]
    exact Finset.sum_congr rfl fun j _ ↦ h2 j
  have hS := stokesHalfSpace_eq_of_schwartz_odd one_lt_two_ennreal wS prS
    (fun i y ↦ testFunToSchwartzC_oddTestFunHalf3_odd (ψ i) y)
  have hC := stokesHalfSpace_consistent hp hpt one_lt_two_ennreal ENNReal.ofNat_ne_top
    (hf_mem p) (hf_mem 2) (hG_mem p) (hG_mem 2)
  have hf2_eq : (fun i ↦ (hf_mem 2 i).toLp (fFun i)) =
      fun i ↦ restrictH 2 ((-Δ (wS i) + ∂_{half3Basis i} prS).toLp 2 volume) :=
    funext fun i ↦ by
      apply Lp.ext
      filter_upwards [(hf_mem 2 i).coeFn_toLp, coeFn_restrictH (p := 2) _,
        ae_restrict_of_ae ((-Δ (wS i) + ∂_{half3Basis i} prS).coeFn_toLp 2 volume)]
        with y h1 h2 h3
      rw [h1, h2, h3]
  have hG2_eq : (fun a ↦ (hG_mem 2 a).toLp (GFun a)) =
      fun a ↦ restrictH 2
        ((∑ j : Fin 3, ∂_{half3Basis a} (∂_{half3Basis j} (wS j))).toLp 2 volume) :=
    funext fun a ↦ by
      apply Lp.ext
      filter_upwards [(hG_mem 2 a).coeFn_toLp, coeFn_restrictH (p := 2) _,
        ae_restrict_of_ae
          ((∑ j : Fin 3, ∂_{half3Basis a} (∂_{half3Basis j} (wS j))).coeFn_toLp 2 volume)]
        with y h1 h2 h3
      rw [h1, h2, h3]
  constructor
  · intro a
    apply Lp.ext
    have hfun : f = fun i ↦ (hf_mem p i).toLp (fFun i) := funext hf_eq
    have hGfun : G = fun c ↦ (hG_mem p c).toLp (GFun c) := funext hG_eq
    rw [hfun, hGfun]
    have h2 := hC.1 a
    rw [hf2_eq, hG2_eq, ← hS.1 a] at h2
    have h1 : (fun y ↦ (∂_{half3Basis a} prS) y) =ᵐ[volume.restrict halfSpaceSet]
        ((∂_{half3Basis a} prS).toLp 2 volume : Half3 → ℂ) :=
      ae_restrict_of_ae ((∂_{half3Basis a} prS).coeFn_toLp 2 volume).symm
    exact (hDpr_ae a).trans (h1.trans ((coeFn_restrictH (p := 2) _).symm.trans h2.symm))
  · intro i a b
    apply Lp.ext
    have hfun : f = fun j ↦ (hf_mem p j).toLp (fFun j) := funext hf_eq
    have hGfun : G = fun c ↦ (hG_mem p c).toLp (GFun c) := funext hG_eq
    rw [hfun, hGfun]
    have h2 := hC.2 i a b
    rw [hf2_eq, hG2_eq, ← hS.2 i a b] at h2
    have h1 : (fun y ↦ (∂_{half3Basis a} (∂_{half3Basis b} (wS i))) y)
        =ᵐ[volume.restrict halfSpaceSet]
        ((∂_{half3Basis a} (∂_{half3Basis b} (wS i))).toLp 2 volume : Half3 → ℂ) :=
      ae_restrict_of_ae ((∂_{half3Basis a} (∂_{half3Basis b} (wS i))).coeFn_toLp 2 volume).symm
    exact (hD2_ae i a b).trans (h1.trans ((coeFn_restrictH (p := 2) _).symm.trans h2.symm))

private lemma tendsto_stokesHalfSpace_of_tendsto {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p)
    (hpt : p ≠ ∞)
    {fn : ℕ → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)}
    {Gn : ℕ → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)}
    {fLp GLp : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet)}
    (hf_lim : ∀ i, Tendsto (fun n ↦ fn n i) atTop (𝓝 (fLp i)))
    (hG_lim : ∀ a, Tendsto (fun n ↦ Gn n a) atTop (𝓝 (GLp a))) :
    (∀ a, Tendsto (fun n ↦ stokesHalfSpaceGradP hp hpt (fn n) (Gn n) a) atTop
      (𝓝 (stokesHalfSpaceGradP hp hpt fLp GLp a))) ∧
    (∀ i a b, Tendsto (fun n ↦ stokesHalfSpaceHess hp hpt (fn n) (Gn n) i a b) atTop
      (𝓝 (stokesHalfSpaceHess hp hpt fLp GLp i a b))) := by
  obtain ⟨C, _, hC⟩ := exists_norm_stokesHalfSpace_le hp hpt
  have hsum_zero : Tendsto (fun n ↦
      C * ((∑ j : Fin 3, ‖fn n j - fLp j‖) + (∑ a : Fin 3, ‖Gn n a - GLp a‖)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ ∑ j : Fin 3, ‖fn n j - fLp j‖) atTop (𝓝 0) := by
      simp only [Fin.sum_univ_three]
      simpa only [add_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.1 (hf_lim 0)).add
          (tendsto_iff_norm_sub_tendsto_zero.1 (hf_lim 1))).add
          (tendsto_iff_norm_sub_tendsto_zero.1 (hf_lim 2))
    have h2 : Tendsto (fun n ↦ ∑ a : Fin 3, ‖Gn n a - GLp a‖) atTop (𝓝 0) := by
      simp only [Fin.sum_univ_three]
      simpa only [add_zero] using
        ((tendsto_iff_norm_sub_tendsto_zero.1 (hG_lim 0)).add
          (tendsto_iff_norm_sub_tendsto_zero.1 (hG_lim 1))).add
          (tendsto_iff_norm_sub_tendsto_zero.1 (hG_lim 2))
    simpa only [add_zero, mul_zero] using (h1.add h2).const_mul C
  refine ⟨fun a ↦ ?_, fun i a b ↦ ?_⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_zero
    have h1 := stokesHalfSpaceGradP_add hp hpt (fn n - fLp) fLp (Gn n - GLp) GLp a
    rw [sub_add_cancel, sub_add_cancel] at h1
    rw [h1, add_sub_cancel_right]
    exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)).trans
      ((le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).trans
          (hC (fn n - fLp) (Gn n - GLp)))
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hsum_zero
    have h1 := stokesHalfSpaceHess_add hp hpt (fn n - fLp) fLp (Gn n - GLp) GLp i a b
    rw [sub_add_cancel, sub_add_cancel] at h1
    rw [h1, add_sub_cancel_right]
    have hle1 := Finset.single_le_sum (f := fun d ↦
      ‖stokesHalfSpaceHess hp hpt (fn n - fLp) (Gn n - GLp) i a d‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ b)
    have hle2 := Finset.single_le_sum (f := fun c ↦ ∑ d : Fin 3,
      ‖stokesHalfSpaceHess hp hpt (fn n - fLp) (Gn n - GLp) i c d‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ a)
    have hle3 := Finset.single_le_sum (f := fun j ↦ ∑ c : Fin 3, ∑ d : Fin 3,
      ‖stokesHalfSpaceHess hp hpt (fn n - fLp) (Gn n - GLp) j c d‖)
      (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i)
    exact (((hle1.trans hle2).trans hle3).trans
      (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans
        (hC (fn n - fLp) (Gn n - GLp))

/-- Exact half-space Stokes representation for compactly supported real Sobolev fields
$w \in W^{2,p}(H)^3$ with zero Dirichlet trace and $\pi \in W^{1,p}(H)$ ($1 < p < \infty$). -/
theorem stokesHalfSpace_rep_real {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (w : Fin 3 → Wkp (volume : Measure Half3) (normalHalfSpace 0) p 2)
    (hw0 : ∀ i : Fin 3,
      Wkp.firstOrder 1 (w i) ∈ w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) p)
    (pr : W1p (volume : Measure Half3) (normalHalfSpace 0) p)
    {K : Set Half3} (hK : IsCompact K)
    (hw_supp : ∀ i : Fin 3,
      ∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ K → Wkp.value 2 (w i) y = 0)
    (hpr_supp : ∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ K → W1p.value pr y = 0) :
    let DprLp : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) := fun a ↦
      (gradEntryC (half3Basis a)).compLpL p (volume.restrict halfSpaceSet)
        (lpOfNormalHalfSpaceL Half3 p (W1p.gradient pr))
    let D2wLp : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
      fun i a b ↦
        (hessEntryC (half3Basis a) (half3Basis b)).compLpL p (volume.restrict halfSpaceSet)
          (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 (w i)))
    let fLp : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
      fun i ↦ -(∑ k : Fin 3, D2wLp i k k) + DprLp i
    let GLp : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
      fun a ↦ ∑ j : Fin 3, D2wLp j a j
    (∀ a : Fin 3, DprLp a = stokesHalfSpaceGradP hp hpt fLp GLp a) ∧
    (∀ i a b : Fin 3, D2wLp i a b = stokesHalfSpaceHess hp hpt fLp GLp i a b) := by
  intro DprLp D2wLp fLp GLp
  let S : Set Half3 := (normalHalfSpace (E := Euclid2) 0 : Set Half3)
  choose W hW_val hW_hess using fun i ↦
    Wkp.exists_value_ae_eq_sub_comp_normalReflection (w i) (hw0 i)
  let P : W1p (volume : Measure Half3) ⊤ p := W1p.extendByReflectionL 0 pr
  let K' : Set Half3 := K ∪ (normalReflection Euclid2 0) '' K
  have hK' : IsCompact K' := hK.union (hK.image (normalReflection Euclid2 0).continuous)
  have hInd_supp : ∀ {g : Half3 → ℝ},
      (∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ K → g y = 0) →
      ∀ᵐ y ∂volume, y ∉ K → S.indicator g y = 0 := fun hg ↦ by
    filter_upwards [(ae_restrict_iff' measurableSet_halfSpaceSet).1 hg] with y hy hny
    by_cases hm : y ∈ S
    · rw [indicator_of_mem hm]; exact hy (halfSpaceSet_eq_normalHalfSpace.symm ▸ hm) hny
    · rw [indicator_of_notMem hm]
  have hW_supp : ∀ i : Fin 3,
      ∀ᵐ y ∂(volume.restrict ((⊤ : Opens Half3) : Set Half3)),
        y ∉ K' → Wkp.value 2 (W i) y = 0 := fun i ↦ by
    have h1 := hInd_supp (hw_supp i)
    have h1ρ := (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae h1
    refine ae_restrict_of_ae ?_
    filter_upwards [hW_val i, h1, h1ρ] with y hval hy hyρ hnot
    rw [hval, hy (fun hm ↦ hnot (Or.inl hm)),
      hyρ (fun hm ↦ hnot (Or.inr ⟨_, hm, normalReflection_normalReflection 0 y⟩)), sub_self]
  have hP_supp : ∀ᵐ y ∂(volume : Measure Half3), y ∉ K' → W1p.value P y = 0 := by
    have h1 := hInd_supp hpr_supp
    have h1ρ := (measurePreserving_normalReflection (E := Euclid2) 0).quasiMeasurePreserving.ae h1
    filter_upwards [W1p.value_extendByReflectionL_ae 0 pr, h1, h1ρ] with y hval hy hyρ hnot
    rw [hval, hy (fun hm ↦ hnot (Or.inl hm)),
      hyρ (fun hm ↦ hnot (Or.inr ⟨_, hm, normalReflection_normalReflection 0 y⟩)), add_zero]
  let phi : ℕ → ContDiffBump (0 : Half3) := fun n ↦
    ⟨1 / ((n : ℝ) + 1) / 2, 1 / ((n : ℝ) + 1), by positivity, half_lt_self (by positivity)⟩
  have hphi : Tendsto (fun n ↦ (phi n).rOut) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  choose ψ hψ using fun n i ↦
    Wkp.normedBumpL_mem_range_of_value_ae_eq_zero hpt (phi n) 1 (W i) hK' (hW_supp i)
  choose χ hχ using fun n ↦
    W1p.normedBumpL_mem_range_of_ae_eq_zero hpt (phi n) hK'
      (w1p_value_ae_eq_zero_to_jet P hK' hP_supp)
  let R_Lp : Lp ℂ p (volume : Measure Half3) →L[ℂ] Lp ℂ p (volume : Measure Half3) :=
    (Lp.compMeasurePreservingₗᵢ ℂ (normalReflection Euclid2 0)
      (measurePreserving_normalReflection (E := Euclid2) 0)).toContinuousLinearMap
  let Dprn : ℕ → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) := fun n a ↦
    restrictH p ((gradEntryC (half3Basis a)).compLpL p volume
      (lpOfTopL Half3 Half3 p (W1p.gradient (W1p.ofTestFunctionₗ volume ⊤ p (χ n)))))
  let D2rawn : ℕ → Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume : Measure Half3) :=
    fun n i a b ↦
      (hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
        (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p
          (Wkp.iteratedGradient 1
            (Wkp.ofTestFunctionₗ (mu := volume) (Omega := ⊤) (p := p) 2 (ψ n i))))
  let D2n : ℕ → Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
    fun n i a b ↦
      restrictH p ((2 : ℂ)⁻¹ • (D2rawn n i a b -
        (((if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ) •
          R_Lp (D2rawn n i a b)))
  let fn : ℕ → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
    fun n i ↦ -(∑ k : Fin 3, D2n n i k k) + Dprn n i
  let Gn : ℕ → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
    fun n a ↦ ∑ j : Fin 3, D2n n j a j
  have hDpr_lim : ∀ a, Tendsto (fun n ↦ Dprn n a) atTop (𝓝 (DprLp a)) := fun a ↦ by
    have hL : Continuous (((restrictH p).restrictScalars ℝ).comp
        (((gradEntryC (half3Basis a)).compLpL p (volume : Measure Half3)).comp
          (lpOfTopL Half3 Half3 p))) := ContinuousLinearMap.continuous _
    have h1 := (hL.tendsto _).comp (tendsto_gradient_mollify_half3 hpt hphi P χ hχ)
    dsimp only [DprLp]
    exact restr_extendByReflection_grad pr a ▸ h1
  have hD2_lim : ∀ i a b, Tendsto (fun n ↦ D2n n i a b) atTop (𝓝 (D2wLp i a b)) :=
    fun i a b ↦ by
      have hL : Continuous (((hessEntryC (half3Basis a) (half3Basis b)).compLpL p
          (volume : Measure Half3)).comp (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p)) :=
        ContinuousLinearMap.continuous _
      have hraw := (hL.tendsto _).comp (tendsto_hessian_mollify_half3 hpt hphi (W i)
        (fun n ↦ ψ n i) (fun n ↦ hψ n i))
      let s : ℂ :=
        (((if a = 0 then (-1 : ℝ) else 1) * (if b = 0 then (-1 : ℝ) else 1) : ℝ) : ℂ)
      let M : Lp ℂ p (volume : Measure Half3) →L[ℂ] Lp ℂ p (volume.restrict halfSpaceSet) :=
        (restrictH p).comp ((2 : ℂ)⁻¹ • (ContinuousLinearMap.id ℂ _ - s • R_Lp))
      have hlim := (M.continuous.tendsto _).comp hraw
      have hM_eq : M ((hessEntryC (half3Basis a) (half3Basis b)).compLpL p volume
          (lpOfTopL Half3 (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 (W i)))) =
          D2wLp i a b :=
        (congrArg (restrictH p) (oddRefl_hess_sym (w i) (W i) (hW_hess i) a b)).trans
          (restr_oddRefl_hess (w i) (W i) (hW_hess i) a b)
      exact hM_eq ▸ hlim
  have hf_lim : ∀ i, Tendsto (fun n ↦ fn n i) atTop (𝓝 (fLp i)) := fun i ↦ by
    simp only [fn, fLp, Fin.sum_univ_three]
    exact ((((hD2_lim i 0 0).add (hD2_lim i 1 1)).add (hD2_lim i 2 2)).neg).add (hDpr_lim i)
  have hG_lim : ∀ a, Tendsto (fun n ↦ Gn n a) atTop (𝓝 (GLp a)) := fun a ↦ by
    simp only [Gn, GLp, Fin.sum_univ_three]
    exact ((hD2_lim 0 a 0).add (hD2_lim 1 a 1)).add (hD2_lim 2 a 2)
  have hS_lim := tendsto_stokesHalfSpace_of_tendsto hp hpt hf_lim hG_lim
  refine ⟨fun a ↦ ?_, fun i a b ↦ ?_⟩
  · have hP_eq : (fun n ↦ Dprn n a) = fun n ↦ stokesHalfSpaceGradP hp hpt (fn n) (Gn n) a :=
      funext fun n ↦ (stokesHalfSpace_eq_of_oddTestFun hp hpt (ψ n) (χ n)).1 a
    exact tendsto_nhds_unique (hP_eq ▸ hDpr_lim a) (hS_lim.1 a)
  · have hH_eq :
        (fun n ↦ D2n n i a b) = fun n ↦ stokesHalfSpaceHess hp hpt (fn n) (Gn n) i a b :=
      funext fun n ↦ (stokesHalfSpace_eq_of_oddTestFun hp hpt (ψ n) (χ n)).2 i a b
    exact tendsto_nhds_unique (hH_eq ▸ hD2_lim i a b) (hS_lim.2 i a b)

/-- Complexified half-space Stokes representation for compactly supported $W^{2,p}(H)^3 \times
W^{1,p}(H)$ fields with zero Dirichlet trace ($1 < p < \infty$), obtained by splitting real and
imaginary parts. -/
theorem stokesHalfSpace_rep_complex {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 1 < p) (hpt : p ≠ ∞)
    (wRe wIm : Fin 3 → Wkp (volume : Measure Half3) (normalHalfSpace 0) p 2)
    (hwRe0 : ∀ i : Fin 3,
      Wkp.firstOrder 1 (wRe i) ∈ w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) p)
    (hwIm0 : ∀ i : Fin 3,
      Wkp.firstOrder 1 (wIm i) ∈ w1p0Submodule (volume : Measure Half3) (normalHalfSpace 0) p)
    (prRe prIm : W1p (volume : Measure Half3) (normalHalfSpace 0) p)
    {K : Set Half3} (hK : IsCompact K)
    (hwRe_supp : ∀ i,
      ∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ K → Wkp.value 2 (wRe i) y = 0)
    (hwIm_supp : ∀ i,
      ∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ K → Wkp.value 2 (wIm i) y = 0)
    (hprRe_supp : ∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ K → W1p.value prRe y = 0)
    (hprIm_supp : ∀ᵐ y ∂(volume.restrict halfSpaceSet), y ∉ K → W1p.value prIm y = 0) :
    let DprLp : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) := fun a ↦
      (gradEntryC (half3Basis a)).compLpL p (volume.restrict halfSpaceSet)
          (lpOfNormalHalfSpaceL Half3 p (W1p.gradient prRe)) +
        Complex.I • (gradEntryC (half3Basis a)).compLpL p (volume.restrict halfSpaceSet)
          (lpOfNormalHalfSpaceL Half3 p (W1p.gradient prIm))
    let D2wLp : Fin 3 → Fin 3 → Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
      fun i a b ↦
        (hessEntryC (half3Basis a) (half3Basis b)).compLpL p (volume.restrict halfSpaceSet)
            (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 (wRe i))) +
          Complex.I • (hessEntryC (half3Basis a) (half3Basis b)).compLpL p
              (volume.restrict halfSpaceSet)
            (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 (wIm i)))
    let fLp : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
      fun i ↦ -(∑ k : Fin 3, D2wLp i k k) + DprLp i
    let GLp : Fin 3 → Lp ℂ p (volume.restrict halfSpaceSet) :=
      fun a ↦ ∑ j : Fin 3, D2wLp j a j
    (∀ a : Fin 3, DprLp a = stokesHalfSpaceGradP hp hpt fLp GLp a) ∧
    (∀ i a b : Fin 3, D2wLp i a b = stokesHalfSpaceHess hp hpt fLp GLp i a b) := by
  intro DprLp D2wLp fLp GLp
  have hRe := stokesHalfSpace_rep_real hp hpt wRe hwRe0 prRe hK hwRe_supp hprRe_supp
  have hIm := stokesHalfSpace_rep_real hp hpt wIm hwIm0 prIm hK hwIm_supp hprIm_supp
  let DprRe := fun a ↦ (gradEntryC (half3Basis a)).compLpL p (volume.restrict halfSpaceSet)
    (lpOfNormalHalfSpaceL Half3 p (W1p.gradient prRe))
  let DprIm := fun a ↦ (gradEntryC (half3Basis a)).compLpL p (volume.restrict halfSpaceSet)
    (lpOfNormalHalfSpaceL Half3 p (W1p.gradient prIm))
  let D2Re := fun i a b ↦ (hessEntryC (half3Basis a) (half3Basis b)).compLpL p
    (volume.restrict halfSpaceSet)
    (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 (wRe i)))
  let D2Im := fun i a b ↦ (hessEntryC (half3Basis a) (half3Basis b)).compLpL p
    (volume.restrict halfSpaceSet)
    (lpOfNormalHalfSpaceL (Half3 →L[ℝ] Half3) p (Wkp.iteratedGradient 1 (wIm i)))
  let fRe := fun i ↦ -(∑ k : Fin 3, D2Re i k k) + DprRe i
  let fIm := fun i ↦ -(∑ k : Fin 3, D2Im i k k) + DprIm i
  let GRe := fun a ↦ ∑ j : Fin 3, D2Re j a j
  let GIm := fun a ↦ ∑ j : Fin 3, D2Im j a j
  have hf_eq : fLp = fRe + Complex.I • fIm := by
    ext1 i
    simp only [fLp, D2wLp, DprLp, fRe, fIm, D2Re, D2Im, DprRe, DprIm, Pi.add_apply, Pi.smul_apply,
      Finset.sum_add_distrib, ← Finset.smul_sum, neg_add, smul_add, smul_neg]
    abel
  have hG_eq : GLp = GRe + Complex.I • GIm := by
    ext1 a
    simp only [GLp, D2wLp, GRe, GIm, D2Re, D2Im, Pi.add_apply, Pi.smul_apply,
      Finset.sum_add_distrib, ← Finset.smul_sum]
  refine ⟨fun a ↦ ?_, fun i a b ↦ ?_⟩
  · have h1 := stokesHalfSpaceGradP_add hp hpt fRe (Complex.I • fIm) GRe (Complex.I • GIm) a
    have h2 := stokesHalfSpaceGradP_smul hp hpt Complex.I fIm GIm a
    rw [hf_eq, hG_eq, h1, h2]
    exact congrArg₂ (· + Complex.I • ·) (hRe.1 a) (hIm.1 a)
  · have h1 := stokesHalfSpaceHess_add hp hpt fRe (Complex.I • fIm) GRe (Complex.I • GIm) i a b
    have h2 := stokesHalfSpaceHess_smul hp hpt Complex.I fIm GIm i a b
    rw [hf_eq, hG_eq, h1, h2]
    exact congrArg₂ (· + Complex.I • ·) (hRe.2 i a b) (hIm.2 i a b)

end SobolevHalfSpaceStokes

end TauCeti.PDE
