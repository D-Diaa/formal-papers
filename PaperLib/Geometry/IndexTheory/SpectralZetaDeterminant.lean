/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.LSeries.HurwitzZetaDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected

/-!
# Spectral Zeta Determinants, Hawking Scaling, and Ray–Singer Analytic Torsion

Develops spectral zeta regularization of nonnegative discrete Laplacian spectra, complex-analytic
continuation uniqueness, Schwarz reflection reality at `s = 0`, Hawking eigenvalue rescaling,
Ray–Singer analytic torsion and determinant-line norms, finite-sum algebraic identities modeling
even-dimensional Poincaré duality vanishing and pre-expanded Künneth products, termwise
differentiation helpers for `1`-parameter families, and the twisted circle Hodge Laplacian
spectrum via Lerch–Hurwitz reflection.

## Main definitions

- `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum`: nonnegative discrete eigenvalue
  sequence equipped with its meromorphically continued spectral zeta function regular at `s = 0`.
- `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum.zetaRegularizedDet`:
  zeta-regularized functional determinant `exp(-ζ'_Δ(0))`.
- `PaperLib.Geometry.IndexTheory.raySingerLogTorsion`,
  `PaperLib.Geometry.IndexTheory.raySingerAnalyticTorsion`,
  `PaperLib.Geometry.IndexTheory.raySingerNorm`: Ray–Singer logarithmic torsion, analytic torsion,
  and determinant-line norm.
- `PaperLib.Geometry.IndexTheory.circleModeLaplacianSpectrum`,
  `PaperLib.Geometry.IndexTheory.circleLaplacianSpectrum`: twisted Hodge Laplacian spectrum on `S¹`.

## Main results

- `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum.zetaFun_eq_on_compl_union`,
  `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum.deriv_zetaFun_zero_unique`:
  complex-analytic uniqueness of `ζ_Δ(0)` and `ζ'_Δ(0)`.
- `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum.zetaFun_conj_conj`,
  `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum.zeta_zero_im`,
  `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum.deriv_zero_im`: Schwarz reflection
  symmetry and reality of `ζ_Δ(0)` and `ζ'_Δ(0)`.
- `PaperLib.Geometry.IndexTheory.RegularizedLaplacianSpectrum.zetaRegularizedDet_scale`,
  `PaperLib.Geometry.IndexTheory.raySingerAnalyticTorsion_scale`: Hawking rescaling laws for
  `det_ζ(c Δ)` and Ray–Singer analytic torsion.
- `PaperLib.Geometry.IndexTheory.raySingerLogTorsion_even_eq_zero`,
  `PaperLib.Geometry.IndexTheory.raySingerLogTorsion_product`,
  `PaperLib.Geometry.IndexTheory.hasDerivAt_raySingerLogTorsion`: finite-sum even-dimensional
  vanishing, pre-expanded Künneth product identity, and termwise differentiation helpers.
- `PaperLib.Geometry.IndexTheory.spectralZetaDerivZero_circleModeLaplacianSpectrum`: exact
  evaluation `ζ'_{Δ_1}(0) = -2 log(2 sin(πθ))` on `S¹` via Lerch–Hurwitz reflection.

## References

- D. B. Ray and I. M. Singer (1971), *R-torsion and the Laplacian on Riemannian manifolds*,
  Adv. Math. 7, 145–210.
- S. W. Hawking (1977), *Zeta function regularization of path integrals in curved spacetime*,
  Comm. Math. Phys. 55, 133–148.
-/

public section

noncomputable section

open Complex Filter Function Set Topology

namespace PaperLib.Geometry.IndexTheory

section SpectralZetaAndTorsionDefs

/-- Single-eigenvalue Dirichlet zeta summand `lam ^ (-s)` for `0 < lam`, and `0` for `lam ≤ 0`
(filtering out harmonic zero modes). -/
def spectralZetaTerm (lam : ℝ) (s : ℂ) : ℂ :=
  if 0 < lam then (lam : ℂ) ^ (-s) else 0

/-- Definitional unfolding of `spectralZetaTerm`. -/
theorem spectralZetaTerm_def (lam : ℝ) (s : ℂ) :
    spectralZetaTerm lam s = if 0 < lam then (lam : ℂ) ^ (-s) else 0 := by
  rfl

/-- For `0 < lam`, `spectralZetaTerm lam s = (lam : ℂ) ^ (-s)`. -/
theorem spectralZetaTerm_of_pos {lam : ℝ} (h : 0 < lam) (s : ℂ) :
    spectralZetaTerm lam s = (lam : ℂ) ^ (-s) := by
  simp [spectralZetaTerm, h]

/-- For `lam ≤ 0`, `spectralZetaTerm lam s = 0`. -/
@[simp, grind =]
theorem spectralZetaTerm_of_nonpos {lam : ℝ} (h : lam ≤ 0) (s : ℂ) :
    spectralZetaTerm lam s = 0 := by
  have hnp : ¬ 0 < lam := not_lt.mpr h
  simp [spectralZetaTerm, hnp]

/-- At `s = 0`, `spectralZetaTerm lam 0` equals `1` if `0 < lam` and `0` otherwise. -/
@[simp]
theorem spectralZetaTerm_zero_right (lam : ℝ) :
    spectralZetaTerm lam 0 = if 0 < lam then 1 else 0 := by
  simp [spectralZetaTerm]

/-- Every single-eigenvalue spectral zeta summand is entire in `s : ℂ`. -/
theorem differentiable_spectralZetaTerm (lam : ℝ) :
    Differentiable ℂ (spectralZetaTerm lam) := by
  by_cases h : 0 < lam
  · have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
    have hfun : spectralZetaTerm lam = fun s : ℂ ↦ (lam : ℂ) ^ (-s) :=
      funext fun s ↦ spectralZetaTerm_of_pos h s
    rw [hfun]
    exact fun s ↦ (differentiableAt_id.neg).const_cpow (Or.inl hne)
  · have hle : lam ≤ 0 := not_lt.mp h
    have hfun : spectralZetaTerm lam = fun _ : ℂ ↦ (0 : ℂ) :=
      funext fun s ↦ spectralZetaTerm_of_nonpos hle s
    rw [hfun]
    exact differentiable_const 0

/-- Multiplicative homogeneity of `spectralZetaTerm` under positive eigenvalue rescaling `0 < c`:
`spectralZetaTerm (c * lam) s = (c : ℂ) ^ (-s) * spectralZetaTerm lam s`. -/
theorem spectralZetaTerm_mul_pos {c : ℝ} (hc : 0 < c) (lam : ℝ) (s : ℂ) :
    spectralZetaTerm (c * lam) s = (c : ℂ) ^ (-s) * spectralZetaTerm lam s := by
  by_cases hlam : 0 < lam
  · rw [spectralZetaTerm_of_pos (mul_pos hc hlam), spectralZetaTerm_of_pos hlam,
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg hc.le hlam.le (-s)]
  · have hle : lam ≤ 0 := not_lt.mp hlam
    rw [spectralZetaTerm_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hc.le hle),
      spectralZetaTerm_of_nonpos hle, mul_zero]

/-- Unregularized spectral zeta Dirichlet series `∑' i, spectralZetaTerm (lam i) s`. -/
def spectralZetaSeries {ι : Type*} (lam : ι → ℝ) (s : ℂ) : ℂ :=
  ∑' i : ι, spectralZetaTerm (lam i) s

/-- Definitional unfolding of `spectralZetaSeries`. -/
theorem spectralZetaSeries_def {ι : Type*} (lam : ι → ℝ) (s : ℂ) :
    spectralZetaSeries lam s = ∑' i : ι, spectralZetaTerm (lam i) s := by
  rfl

/-- A **regularized Laplacian spectrum** over an index type `ι`, bundling a nonnegative discrete
eigenvalue family `lam : ι → ℝ` with its meromorphic spectral zeta continuation `zetaFun : ℂ → ℂ`
holomorphic outside `poles`, regular at `s = 0`, and converging to `∑' i, (lam i)^{-s}` on
`{s ∉ poles | sigma0 < s.re}`. -/
structure RegularizedLaplacianSpectrum (ι : Type*) where
  /-- Nonnegative discrete eigenvalue family (zero modes are filtered by `spectralZetaTerm`). -/
  lam : ι → ℝ
  /-- Nonnegativity of all Laplacian eigenvalues. -/
  nonneg_lam : ∀ i : ι, 0 ≤ lam i
  /-- Finite set of complex poles of `zetaFun` (disjoint from `0`). -/
  poles : Finset ℂ
  /-- Regularity of `ζ_Δ(s)` at `s = 0` (Seeley 1967; Ray–Singer 1971). -/
  zero_notMem_poles : (0 : ℂ) ∉ poles
  /-- Abscissa of convergence `sigma0` of the spectral Dirichlet series. -/
  sigma0 : ℝ
  /-- Meromorphically continued spectral zeta function `ζ_Δ(s)`. -/
  zetaFun : ℂ → ℂ
  /-- Holomorphicity of `zetaFun` on `ℂ \ poles`. -/
  differentiableOn_zetaFun : DifferentiableOn ℂ zetaFun (poles : Set ℂ)ᶜ
  /-- Agreement with the spectral Dirichlet series on `{s ∉ poles | sigma0 < s.re}`. -/
  hasSum_zetaFun : ∀ s : ℂ, sigma0 < s.re → s ∉ poles →
    HasSum (fun i : ι ↦ spectralZetaTerm (lam i) s) (zetaFun s)

namespace RegularizedLaplacianSpectrum

/-- Trivial zero-eigenvalue `RegularizedLaplacianSpectrum` on `ι`, with `lam = 0` and
`zetaFun = 0`. -/
def zero (ι : Type*) : RegularizedLaplacianSpectrum ι where
  lam := 0
  nonneg_lam _ := le_rfl
  poles := ∅
  zero_notMem_poles := Finset.notMem_empty 0
  sigma0 := 0
  zetaFun := 0
  differentiableOn_zetaFun := differentiableOn_const 0
  hasSum_zetaFun _ _ _ := by simp

/-- Default inhabitant of `RegularizedLaplacianSpectrum ι`. -/
instance instInhabited (ι : Type*) : Inhabited (RegularizedLaplacianSpectrum ι) :=
  ⟨zero ι⟩

/-- Differentiability of `S.zetaFun` at `s = 0`. -/
theorem differentiableAt_zetaFun_zero {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    DifferentiableAt ℂ S.zetaFun 0 :=
  S.differentiableOn_zetaFun.differentiableAt
    ((S.poles.finite_toSet.isClosed).isOpen_compl.mem_nhds S.zero_notMem_poles)

private theorem one_lt_rank_real_complex : 1 < Module.rank ℝ ℂ := by
  rw [← Module.finrank_eq_rank ℝ ℂ, Complex.finrank_real_complex]
  norm_num

private theorem isPreconnected_compl_finset_complex (P : Finset ℂ) :
    IsPreconnected (P : Set ℂ)ᶜ :=
  (Set.Countable.isConnected_compl_of_one_lt_rank one_lt_rank_real_complex
    P.countable_toSet).isPreconnected

/-- **Complex-analytic uniqueness of the meromorphic spectral zeta continuation**: any two
`RegularizedLaplacianSpectrum` structures sharing the same eigenvalue sequence `lam` agree on the
complement of the union of their pole sets. -/
theorem zetaFun_eq_on_compl_union {ι : Type*}
    (S₁ S₂ : RegularizedLaplacianSpectrum ι) (hlam : S₁.lam = S₂.lam) :
    EqOn S₁.zetaFun S₂.zetaFun ((S₁.poles ∪ S₂.poles : Finset ℂ) : Set ℂ)ᶜ := by
  classical
  let P : Finset ℂ := S₁.poles ∪ S₂.poles
  let U : Set ℂ := (P : Set ℂ)ᶜ
  have hU_open : IsOpen U := (P.finite_toSet.isClosed).isOpen_compl
  have hU_pre : IsPreconnected U := isPreconnected_compl_finset_complex P
  have hsub₁ : U ⊆ (S₁.poles : Set ℂ)ᶜ :=
    compl_subset_compl.mpr (by exact_mod_cast Finset.subset_union_left)
  have hsub₂ : U ⊆ (S₂.poles : Set ℂ)ᶜ :=
    compl_subset_compl.mpr (by exact_mod_cast Finset.subset_union_right)
  have han₁ : AnalyticOnNhd ℂ S₁.zetaFun U :=
    (S₁.differentiableOn_zetaFun.mono hsub₁).analyticOnNhd hU_open
  have han₂ : AnalyticOnNhd ℂ S₂.zetaFun U :=
    (S₂.differentiableOn_zetaFun.mono hsub₂).analyticOnNhd hU_open
  let M_pole : ℝ := ∑ z ∈ P, ‖z‖
  let σ_max : ℝ := max 0 (max S₁.sigma0 S₂.sigma0)
  let x₀ : ℝ := σ_max + M_pole + 2
  let z₀ : ℂ := (x₀ : ℂ)
  have hM_bound : ∀ z ∈ P, ‖z‖ ≤ M_pole := fun z hz ↦
    Finset.single_le_sum (fun w _ ↦ norm_nonneg w) hz
  have hM_nonneg : 0 ≤ M_pole := Finset.sum_nonneg fun w _ ↦ norm_nonneg w
  have hσ_nonneg : 0 ≤ σ_max := le_max_left 0 _
  have hσ₁ : S₁.sigma0 ≤ σ_max := (le_max_left _ _).trans (le_max_right 0 _)
  have hσ₂ : S₂.sigma0 ≤ σ_max := (le_max_right _ _).trans (le_max_right 0 _)
  let W : Set ℂ := Metric.ball z₀ 1
  have hW_re : ∀ w ∈ W, x₀ - 1 < w.re := fun w hw ↦ by
    have hd : ‖w - z₀‖ < 1 := by simpa [W, Metric.mem_ball, dist_eq_norm] using hw
    have hre : |w.re - x₀| ≤ ‖w - z₀‖ := by simpa [z₀] using Complex.abs_re_le_norm (w - z₀)
    linarith [abs_lt.mp (lt_of_le_of_lt hre hd)]
  have hW_not_P : ∀ w ∈ W, w ∉ P := fun w hw hp ↦ by
    have hbd := hM_bound w hp
    have hw_re := hW_re w hw
    have hle : w.re ≤ ‖w‖ := Complex.re_le_norm w
    dsimp only [x₀] at hw_re
    linarith
  have hz₀W : z₀ ∈ W := Metric.mem_ball_self zero_lt_one
  have hz₀U : z₀ ∈ U := fun hp ↦ hW_not_P z₀ hz₀W (by simpa using hp)
  have hev : S₁.zetaFun =ᶠ[𝓝 z₀] S₂.zetaFun := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun w hw ↦ ?_
    have hw_re := hW_re w hw
    have hnotP : w ∉ P := hW_not_P w hw
    have hp₁ : w ∉ S₁.poles := fun h ↦ hnotP (Finset.mem_union_left _ h)
    have hp₂ : w ∉ S₂.poles := fun h ↦ hnotP (Finset.mem_union_right _ h)
    have hs₁ := S₁.hasSum_zetaFun w (by dsimp only [x₀] at hw_re; linarith) hp₁
    have hs₂ := S₂.hasSum_zetaFun w (by dsimp only [x₀] at hw_re; linarith) hp₂
    rw [hlam] at hs₁
    exact hs₁.unique hs₂
  exact han₁.eqOn_of_preconnected_of_eventuallyEq han₂ hU_pre hz₀U hev

/-- **Uniqueness of `ζ_Δ(0)`**: `zetaFun 0` depends solely on `lam`. -/
theorem zetaFun_zero_unique {ι : Type*}
    (S₁ S₂ : RegularizedLaplacianSpectrum ι) (hlam : S₁.lam = S₂.lam) :
    S₁.zetaFun 0 = S₂.zetaFun 0 := by
  classical
  have h0 : (0 : ℂ) ∈ ((S₁.poles ∪ S₂.poles : Finset ℂ) : Set ℂ)ᶜ := by
    simp [S₁.zero_notMem_poles, S₂.zero_notMem_poles]
  exact zetaFun_eq_on_compl_union S₁ S₂ hlam h0

/-- **Uniqueness of `ζ'_Δ(0)`**: `deriv zetaFun 0` depends solely on `lam`. -/
theorem deriv_zetaFun_zero_unique {ι : Type*}
    (S₁ S₂ : RegularizedLaplacianSpectrum ι) (hlam : S₁.lam = S₂.lam) :
    deriv S₁.zetaFun 0 = deriv S₂.zetaFun 0 := by
  classical
  let U : Set ℂ := ((S₁.poles ∪ S₂.poles : Finset ℂ) : Set ℂ)ᶜ
  have hU_open : IsOpen U := ((S₁.poles ∪ S₂.poles).finite_toSet.isClosed).isOpen_compl
  have h0U : (0 : ℂ) ∈ U := by
    simp [U, S₁.zero_notMem_poles, S₂.zero_notMem_poles]
  have hev : S₁.zetaFun =ᶠ[𝓝 (0 : ℂ)] S₂.zetaFun :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds h0U) fun z hz ↦
      zetaFun_eq_on_compl_union S₁ S₂ hlam hz
  exact hev.deriv_eq

private theorem starRingEnd_spectralZetaTerm (lam : ℝ) (s : ℂ) :
    starRingEnd ℂ (spectralZetaTerm lam s) = spectralZetaTerm lam (starRingEnd ℂ s) := by
  by_cases h : 0 < lam
  · have hne : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h.ne'
    rw [spectralZetaTerm_of_pos h, spectralZetaTerm_of_pos h,
      Complex.cpow_def_of_ne_zero hne, Complex.cpow_def_of_ne_zero hne,
      ← Complex.ofReal_log h.le, ← Complex.exp_conj, map_mul, map_neg, Complex.conj_ofReal]
  · have hle : lam ≤ 0 := not_lt.mp h
    rw [spectralZetaTerm_of_nonpos hle, spectralZetaTerm_of_nonpos hle, map_zero]

private theorem hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {d z₀ : ℂ}
    (hf : HasDerivAt f d (starRingEnd ℂ z₀)) :
    HasDerivAt (fun z : ℂ ↦ starRingEnd ℂ (f (starRingEnd ℂ z))) (starRingEnd ℂ d) z₀ := by
  rw [hasDerivAt_iff_isLittleO_nhds_zero] at hf ⊢
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc
  have hten : Tendsto (starRingEnd ℂ) (𝓝 (0 : ℂ)) (𝓝 (0 : ℂ)) := by
    simpa only [map_zero] using Complex.continuous_conj.tendsto (0 : ℂ)
  filter_upwards [hten.eventually (hf hc)] with h hh
  have hdiff : starRingEnd ℂ (f (starRingEnd ℂ (z₀ + h))) -
      starRingEnd ℂ (f (starRingEnd ℂ z₀)) - h • starRingEnd ℂ d =
      starRingEnd ℂ (f (starRingEnd ℂ z₀ + starRingEnd ℂ h) -
        f (starRingEnd ℂ z₀) - starRingEnd ℂ h • d) := by
    simp only [smul_eq_mul, map_sub, map_add, map_mul, starRingEnd_self_apply]
  rw [hdiff, Complex.norm_conj]
  simpa only [Complex.norm_conj] using hh

/-- **Schwarz reflection for `S.zetaFun`**: since all eigenvalues `S.lam i` are real,
`starRingEnd ℂ ∘ S.zetaFun ∘ starRingEnd ℂ` agrees with `S.zetaFun` on
`((S.poles : Set ℂ) ∪ starRingEnd ℂ '' (S.poles : Set ℂ))ᶜ`. -/
theorem zetaFun_conj_conj {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    EqOn (fun s : ℂ ↦ starRingEnd ℂ (S.zetaFun (starRingEnd ℂ s))) S.zetaFun
      ((S.poles : Set ℂ) ∪ starRingEnd ℂ '' (S.poles : Set ℂ))ᶜ := by
  classical
  let f : ℂ → ℂ := fun s ↦ starRingEnd ℂ (S.zetaFun (starRingEnd ℂ s))
  let P : Finset ℂ := S.poles ∪ S.poles.image (starRingEnd ℂ)
  let U : Set ℂ := (P : Set ℂ)ᶜ
  have hU_eq : U = ((S.poles : Set ℂ) ∪ starRingEnd ℂ '' (S.poles : Set ℂ))ᶜ := by
    ext z
    simp [U, P]
  have hU_open : IsOpen U := (P.finite_toSet.isClosed).isOpen_compl
  have hU_pre : IsPreconnected U := isPreconnected_compl_finset_complex P
  have hsub : U ⊆ (S.poles : Set ℂ)ᶜ :=
    compl_subset_compl.mpr (by exact_mod_cast Finset.subset_union_left)
  have han_S : AnalyticOnNhd ℂ S.zetaFun U :=
    (S.differentiableOn_zetaFun.mono hsub).analyticOnNhd hU_open
  have hdiff_f : DifferentiableOn ℂ f U := fun s hs ↦ by
    have hnotP : s ∉ P := by simpa [U] using hs
    have hconj_not : starRingEnd ℂ s ∉ (S.poles : Set ℂ) := fun hmem ↦
      hnotP (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨starRingEnd ℂ s, hmem, by simp⟩))
    have hda : DifferentiableAt ℂ S.zetaFun (starRingEnd ℂ s) :=
      S.differentiableOn_zetaFun.differentiableAt
        ((S.poles.finite_toSet.isClosed).isOpen_compl.mem_nhds hconj_not)
    exact (hasDerivAt_conj_comp_conj hda.hasDerivAt).differentiableAt.differentiableWithinAt
  have han_f : AnalyticOnNhd ℂ f U := hdiff_f.analyticOnNhd hU_open
  let M_pole : ℝ := ∑ z ∈ P, ‖z‖
  let σ_max : ℝ := max 0 S.sigma0
  let x₀ : ℝ := σ_max + M_pole + 2
  let z₀ : ℂ := (x₀ : ℂ)
  have hM_bound : ∀ z ∈ P, ‖z‖ ≤ M_pole := fun z hz ↦
    Finset.single_le_sum (fun w _ ↦ norm_nonneg w) hz
  have hM_nonneg : 0 ≤ M_pole := Finset.sum_nonneg fun w _ ↦ norm_nonneg w
  have hσ_nonneg : 0 ≤ σ_max := le_max_left 0 _
  have hσ : S.sigma0 ≤ σ_max := le_max_right 0 _
  let W : Set ℂ := Metric.ball z₀ 1
  have hW_re : ∀ w ∈ W, x₀ - 1 < w.re := fun w hw ↦ by
    have hd : ‖w - z₀‖ < 1 := by simpa [W, Metric.mem_ball, dist_eq_norm] using hw
    have hre : |w.re - x₀| ≤ ‖w - z₀‖ := by simpa [z₀] using Complex.abs_re_le_norm (w - z₀)
    linarith [abs_lt.mp (lt_of_le_of_lt hre hd)]
  have hW_not_P : ∀ w ∈ W, w ∉ P := fun w hw hp ↦ by
    have hbd := hM_bound w hp
    have hw_re := hW_re w hw
    have hle : w.re ≤ ‖w‖ := Complex.re_le_norm w
    dsimp only [x₀] at hw_re
    linarith
  have hz₀W : z₀ ∈ W := Metric.mem_ball_self zero_lt_one
  have hz₀U : z₀ ∈ U := fun hp ↦ hW_not_P z₀ hz₀W (by simpa using hp)
  have hev : f =ᶠ[𝓝 z₀] S.zetaFun := by
    refine Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z₀ zero_lt_one) fun w hw ↦ ?_
    have hw_re := hW_re w hw
    have hnotP : w ∉ P := hW_not_P w hw
    have hp₁ : w ∉ S.poles := fun h ↦ hnotP (Finset.mem_union_left _ h)
    have hp₂ : starRingEnd ℂ w ∉ S.poles := fun h ↦
      hnotP (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨starRingEnd ℂ w, h, by simp⟩))
    have hre₁ : S.sigma0 < w.re := by dsimp only [x₀] at hw_re; linarith
    have hre₂ : S.sigma0 < (starRingEnd ℂ w).re := by
      simpa only [Complex.conj_re] using hre₁
    have hs₁ := S.hasSum_zetaFun w hre₁ hp₁
    have hs₂ := (S.hasSum_zetaFun (starRingEnd ℂ w) hre₂ hp₂).map
      (starRingEnd ℂ) Complex.continuous_conj
    have hfun : (fun i : ι ↦ starRingEnd ℂ (spectralZetaTerm (S.lam i) (starRingEnd ℂ w))) =
        fun i : ι ↦ spectralZetaTerm (S.lam i) w :=
      funext fun i ↦ by rw [starRingEnd_spectralZetaTerm, starRingEnd_self_apply]
    change HasSum (fun i : ι ↦ starRingEnd ℂ (spectralZetaTerm (S.lam i) (starRingEnd ℂ w))) (f w)
      at hs₂
    rw [hfun] at hs₂
    exact hs₂.unique hs₁
  rw [← hU_eq]
  exact han_f.eqOn_of_preconnected_of_eventuallyEq han_S hU_pre hz₀U hev

/-- For any real `x` outside `S.poles`, `S.zetaFun (x : ℂ)` is real (`im = 0`). -/
theorem zetaFun_ofReal_im {ι : Type*} (S : RegularizedLaplacianSpectrum ι)
    {x : ℝ} (hx : (x : ℂ) ∉ S.poles) :
    (S.zetaFun (x : ℂ)).im = 0 := by
  have hxU : (x : ℂ) ∈ ((S.poles : Set ℂ) ∪ starRingEnd ℂ '' (S.poles : Set ℂ))ᶜ := by
    rintro (h | ⟨a, ha, ha_eq⟩)
    · exact hx h
    · have hax : a = (x : ℂ) := by
        simpa [Complex.conj_ofReal] using congrArg (starRingEnd ℂ) ha_eq
      exact hx (hax ▸ ha)
  have heq := S.zetaFun_conj_conj hxU
  dsimp only at heq
  rw [Complex.conj_ofReal] at heq
  exact Complex.conj_eq_iff_im.mp heq

/-- For any real `x` outside `S.poles`, `deriv S.zetaFun (x : ℂ)` is real (`im = 0`). -/
theorem deriv_zetaFun_ofReal_im {ι : Type*} (S : RegularizedLaplacianSpectrum ι)
    {x : ℝ} (hx : (x : ℂ) ∉ S.poles) :
    (deriv S.zetaFun (x : ℂ)).im = 0 := by
  classical
  let P : Finset ℂ := S.poles ∪ S.poles.image (starRingEnd ℂ)
  let U : Set ℂ := (P : Set ℂ)ᶜ
  have hU_eq : U = ((S.poles : Set ℂ) ∪ starRingEnd ℂ '' (S.poles : Set ℂ))ᶜ := by
    ext z; simp [U, P]
  have hU_open : IsOpen U := (P.finite_toSet.isClosed).isOpen_compl
  have hxU : (x : ℂ) ∈ U := by
    rw [hU_eq]
    rintro (h | ⟨a, ha, ha_eq⟩)
    · exact hx h
    · have hax : a = (x : ℂ) := by
        simpa [Complex.conj_ofReal] using congrArg (starRingEnd ℂ) ha_eq
      exact hx (hax ▸ ha)
  have hev : (fun s : ℂ ↦ starRingEnd ℂ (S.zetaFun (starRingEnd ℂ s))) =ᶠ[𝓝 (x : ℂ)] S.zetaFun :=
    Filter.eventuallyEq_of_mem (hU_open.mem_nhds hxU) fun s hs ↦
      S.zetaFun_conj_conj (hU_eq ▸ hs)
  have hda : DifferentiableAt ℂ S.zetaFun (starRingEnd ℂ (x : ℂ)) := by
    rw [Complex.conj_ofReal]
    exact S.differentiableOn_zetaFun.differentiableAt
      ((S.poles.finite_toSet.isClosed).isOpen_compl.mem_nhds hx)
  have hd_conj := (hasDerivAt_conj_comp_conj hda.hasDerivAt).deriv
  rw [Complex.conj_ofReal] at hd_conj
  have hderiv_eq : starRingEnd ℂ (deriv S.zetaFun (x : ℂ)) = deriv S.zetaFun (x : ℂ) :=
    hd_conj.symm.trans hev.deriv_eq
  exact Complex.conj_eq_iff_im.mp hderiv_eq

/-- Reality of `ζ_Δ(0)` derived from Schwarz reflection and regularity at `s = 0`. -/
theorem zeta_zero_im {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    (S.zetaFun 0).im = 0 := by
  simpa using S.zetaFun_ofReal_im (x := 0) (by simpa using S.zero_notMem_poles)

/-- Reality of `ζ'_Δ(0)` derived from Schwarz reflection and regularity at `s = 0`. -/
theorem deriv_zero_im {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    (deriv S.zetaFun 0).im = 0 := by
  simpa using S.deriv_zetaFun_ofReal_im (x := 0) (by simpa using S.zero_notMem_poles)

/-- Regularized spectral zeta value `ζ_Δ(0) ∈ ℝ` at `s = 0`. -/
def spectralZetaZero {ι : Type*} (S : RegularizedLaplacianSpectrum ι) : ℝ :=
  (S.zetaFun 0).re

/-- Definitional unfolding of `spectralZetaZero`. -/
theorem spectralZetaZero_def {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    S.spectralZetaZero = (S.zetaFun 0).re := by
  rfl

/-- Regularized spectral zeta derivative `ζ'_Δ(0) ∈ ℝ` at `s = 0`. -/
def spectralZetaDerivZero {ι : Type*} (S : RegularizedLaplacianSpectrum ι) : ℝ :=
  (deriv S.zetaFun 0).re

/-- Definitional unfolding of `spectralZetaDerivZero`. -/
theorem spectralZetaDerivZero_def {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    S.spectralZetaDerivZero = (deriv S.zetaFun 0).re := by
  rfl

/-- Zeta-regularized functional determinant `det_ζ(Δ) = exp(-ζ'_Δ(0)) > 0`. -/
def zetaRegularizedDet {ι : Type*} (S : RegularizedLaplacianSpectrum ι) : ℝ :=
  Real.exp (-S.spectralZetaDerivZero)

/-- Definitional unfolding of `zetaRegularizedDet`. -/
theorem zetaRegularizedDet_def {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    S.zetaRegularizedDet = Real.exp (-S.spectralZetaDerivZero) := by
  rfl

/-- Exact complex decomposition `S.zetaFun 0 = (S.spectralZetaZero : ℂ)`. -/
theorem zetaFun_zero_eq_ofReal {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    S.zetaFun 0 = (S.spectralZetaZero : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using S.zeta_zero_im

/-- Exact complex decomposition `deriv S.zetaFun 0 = (S.spectralZetaDerivZero : ℂ)`. -/
theorem deriv_zetaFun_zero_eq_ofReal {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    deriv S.zetaFun 0 = (S.spectralZetaDerivZero : ℂ) := by
  apply Complex.ext
  · rfl
  · simpa using S.deriv_zero_im

/-- Strict positivity of `zetaRegularizedDet`. -/
@[simp]
theorem zetaRegularizedDet_pos {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    0 < S.zetaRegularizedDet :=
  Real.exp_pos _

/-- Logarithm of `zetaRegularizedDet` recovers `-S.spectralZetaDerivZero`. -/
@[simp, grind =]
theorem log_zetaRegularizedDet {ι : Type*} (S : RegularizedLaplacianSpectrum ι) :
    Real.log S.zetaRegularizedDet = -S.spectralZetaDerivZero :=
  Real.log_exp _

/-- On the trivial zero spectrum, `spectralZetaZero = 0`. -/
@[simp, grind =]
theorem spectralZetaZero_zero (ι : Type*) :
    (zero ι).spectralZetaZero = 0 := by
  simp [spectralZetaZero, zero]

/-- On the trivial zero spectrum, `spectralZetaDerivZero = 0` and `zetaRegularizedDet = 1`. -/
@[simp, grind =]
theorem spectralZetaDerivZero_zero (ι : Type*) :
    (zero ι).spectralZetaDerivZero = 0 := by
  change (deriv (fun _ : ℂ ↦ (0 : ℂ)) 0).re = 0
  rw [deriv_const]
  exact Complex.zero_re

/-- On the trivial zero spectrum, `zetaRegularizedDet = 1`. -/
@[simp, grind =]
theorem zetaRegularizedDet_zero (ι : Type*) :
    (zero ι).zetaRegularizedDet = 1 := by
  simp [zetaRegularizedDet]

private theorem hasDerivAt_scaled_zetaFun {ι : Type*} (S : RegularizedLaplacianSpectrum ι)
    {c : ℝ} (hc : 0 < c) :
    HasDerivAt (fun s : ℂ ↦ (c : ℂ) ^ (-s) * S.zetaFun s)
      (((S.spectralZetaDerivZero - Real.log c * S.spectralZetaZero : ℝ) : ℂ)) 0 := by
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have hpow : HasDerivAt (fun s : ℂ ↦ (c : ℂ) ^ (-s)) (-Complex.log (c : ℂ)) 0 :=
    (HasDerivAt.const_cpow (hasDerivAt_id (0 : ℂ)).neg (Or.inl hc_ne)).congr_deriv (by simp)
  have hmul := hpow.mul S.differentiableAt_zetaFun_zero.hasDerivAt
  refine hmul.congr_deriv ?_
  rw [← Complex.ofReal_log hc.le, S.zetaFun_zero_eq_ofReal, S.deriv_zetaFun_zero_eq_ofReal]
  simp only [neg_zero, Complex.cpow_zero, one_mul]
  push_cast
  ring

/-- **Hawking Eigenvalue Rescaling of a Regularized Laplacian Spectrum**: for `0 < c`, scaling
every eigenvalue by `c` multiplies `zetaFun s` by `c ^ (-s)`. -/
def scale {ι : Type*} (S : RegularizedLaplacianSpectrum ι) (c : ℝ) (hc : 0 < c) :
    RegularizedLaplacianSpectrum ι where
  lam i := c * S.lam i
  nonneg_lam i := mul_nonneg hc.le (S.nonneg_lam i)
  poles := S.poles
  zero_notMem_poles := S.zero_notMem_poles
  sigma0 := S.sigma0
  zetaFun s := (c : ℂ) ^ (-s) * S.zetaFun s
  differentiableOn_zetaFun := by
    have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hpow : Differentiable ℂ (fun s : ℂ ↦ (c : ℂ) ^ (-s)) :=
      fun s ↦ (differentiableAt_id.neg).const_cpow (Or.inl hc_ne)
    exact hpow.differentiableOn.mul S.differentiableOn_zetaFun
  hasSum_zetaFun s hs hp :=
    ((S.hasSum_zetaFun s hs hp).mul_left ((c : ℂ) ^ (-s))).congr_fun fun i ↦
      spectralZetaTerm_mul_pos hc (S.lam i) s

/-- Eigenvalues of `S.scale c hc` equal `c * S.lam i`. -/
@[simp, grind =]
theorem scale_lam {ι : Type*} (S : RegularizedLaplacianSpectrum ι) {c : ℝ} (hc : 0 < c) (i : ι) :
    (S.scale c hc).lam i = c * S.lam i := by
  rfl

/-- Meromorphic zeta function of `S.scale c hc` equals `(c : ℂ) ^ (-s) * S.zetaFun s`. -/
@[simp, grind =]
theorem scale_zetaFun {ι : Type*} (S : RegularizedLaplacianSpectrum ι) {c : ℝ} (hc : 0 < c)
    (s : ℂ) :
    (S.scale c hc).zetaFun s = (c : ℂ) ^ (-s) * S.zetaFun s := by
  rfl

/-- Rescaling preserves `spectralZetaZero` (`ζ_{cΔ}(0) = ζ_Δ(0)`). -/
@[simp, grind =]
theorem spectralZetaZero_scale {ι : Type*} (S : RegularizedLaplacianSpectrum ι)
    {c : ℝ} (hc : 0 < c) :
    (S.scale c hc).spectralZetaZero = S.spectralZetaZero := by
  simp [scale, spectralZetaZero]

/-- **Hawking Rescaling Anomaly for `ζ'_{cΔ}(0)`**:
`ζ'_{cΔ}(0) = ζ'_Δ(0) - (log c) * ζ_Δ(0)`. -/
@[simp, grind =]
theorem spectralZetaDerivZero_scale {ι : Type*} (S : RegularizedLaplacianSpectrum ι)
    {c : ℝ} (hc : 0 < c) :
    (S.scale c hc).spectralZetaDerivZero =
      S.spectralZetaDerivZero - Real.log c * S.spectralZetaZero := by
  dsimp only [spectralZetaDerivZero, scale]
  rw [(hasDerivAt_scaled_zetaFun S hc).deriv, Complex.ofReal_re]
  rfl

/-- **Hawking Multiplicative Anomaly Formula for Zeta-Regularized Determinants**:
for every `0 < c`, `det_ζ(c Δ) = c ^ (ζ_Δ(0)) * det_ζ(Δ)`. -/
theorem zetaRegularizedDet_scale {ι : Type*} (S : RegularizedLaplacianSpectrum ι)
    {c : ℝ} (hc : 0 < c) :
    (S.scale c hc).zetaRegularizedDet = c ^ S.spectralZetaZero * S.zetaRegularizedDet := by
  rw [zetaRegularizedDet, spectralZetaDerivZero_scale, neg_sub,
    show Real.log c * S.spectralZetaZero - S.spectralZetaDerivZero =
      Real.log c * S.spectralZetaZero + (-S.spectralZetaDerivZero) by ring,
    Real.exp_add, ← Real.rpow_def_of_pos hc]
  rfl

end RegularizedLaplacianSpectrum

/-- Alternating degree-weighted Ray–Singer log-torsion functional
`(1 / 2) * ∑_{q = 0}^n (-1)^q * q * zetaDeriv q` (note the `q = 0` term vanishes identically). -/
def raySingerLogTorsionFromZetaDeriv (n : ℕ) (zetaDeriv : ℕ → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1), (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv q

/-- Definitional unfolding of `raySingerLogTorsionFromZetaDeriv`. -/
theorem raySingerLogTorsionFromZetaDeriv_def (n : ℕ) (zetaDeriv : ℕ → ℝ) :
    raySingerLogTorsionFromZetaDeriv n zetaDeriv =
      (1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1), (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv q := by
  rfl

/-- Shifting out the `q = 0` summand expresses `raySingerLogTorsionFromZetaDeriv` over `1 ≤ q ≤ n`
(`q = k + 1` for `k < n`). -/
theorem raySingerLogTorsionFromZetaDeriv_eq_sum_succ (n : ℕ) (zetaDeriv : ℕ → ℝ) :
    raySingerLogTorsionFromZetaDeriv n zetaDeriv =
      (1 / 2 : ℝ) * ∑ k ∈ Finset.range n,
        (-1 : ℝ) ^ (k + 1) * ((k + 1 : ℕ) : ℝ) * zetaDeriv (k + 1) := by
  rw [raySingerLogTorsionFromZetaDeriv_def, Finset.sum_range_succ']
  simp

/-- Ray–Singer logarithmic analytic torsion
`log T_RS(M, F, g) = (1 / 2) * ∑_{q = 0}^n (-1)^q * q * ζ'_{Δ_q}(0)`. -/
def raySingerLogTorsion {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) : ℝ :=
  raySingerLogTorsionFromZetaDeriv n fun q ↦ (spec q).spectralZetaDerivZero

/-- Definitional unfolding of `raySingerLogTorsion`. -/
theorem raySingerLogTorsion_def {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) :
    raySingerLogTorsion n spec =
      (1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ q * (q : ℝ) * (spec q).spectralZetaDerivZero := by
  rfl

/-- Ray–Singer analytic torsion `T_RS(M, F, g) = exp(log T_RS(M, F, g)) > 0`. -/
def raySingerAnalyticTorsion {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) : ℝ :=
  Real.exp (raySingerLogTorsion n spec)

/-- Definitional unfolding of `raySingerAnalyticTorsion`. -/
theorem raySingerAnalyticTorsion_def {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) :
    raySingerAnalyticTorsion n spec = Real.exp (raySingerLogTorsion n spec) := by
  rfl

/-- Strict positivity of `raySingerAnalyticTorsion`. -/
@[simp]
theorem raySingerAnalyticTorsion_pos {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) :
    0 < raySingerAnalyticTorsion n spec :=
  Real.exp_pos _

/-- Logarithm of `raySingerAnalyticTorsion` recovers `raySingerLogTorsion`. -/
@[simp, grind =]
theorem log_raySingerAnalyticTorsion {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) :
    Real.log (raySingerAnalyticTorsion n spec) = raySingerLogTorsion n spec :=
  Real.log_exp _

/-- Ray–Singer determinant-line norm `‖v‖_RS = T_RS(M, F, g) * ‖v‖_{L²}` on a determinant line
`L`. -/
def raySingerNorm {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q))
    {L : Type*} [SeminormedAddCommGroup L] (v : L) : ℝ :=
  raySingerAnalyticTorsion n spec * ‖v‖

/-- Definitional unfolding of `raySingerNorm`. -/
@[grind =]
theorem raySingerNorm_apply {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q))
    {L : Type*} [SeminormedAddCommGroup L] (v : L) :
    raySingerNorm n spec v = raySingerAnalyticTorsion n spec * ‖v‖ := by
  rfl


end SpectralZetaAndTorsionDefs

/-! ### 2. Finite-Sum Torsion Identities, Hawking Scaling, and Differentiation Helpers -/

section TorsionIdentitiesAndCalculus

private lemma neg_one_pow_two_mul_sub {m q : ℕ} (hq : q ≤ 2 * m) :
    (-1 : ℝ) ^ (2 * m - q) = (-1 : ℝ) ^ q := by
  have hsq : (-1 : ℝ) ^ q * (-1 : ℝ) ^ q = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  have hprod : (-1 : ℝ) ^ (2 * m - q) * (-1 : ℝ) ^ q = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hq, pow_mul]
    norm_num
  calc (-1 : ℝ) ^ (2 * m - q)
      = ((-1 : ℝ) ^ (2 * m - q) * (-1 : ℝ) ^ q) * (-1 : ℝ) ^ q := by
        rw [mul_assoc, hsq, mul_one]
    _ = (-1 : ℝ) ^ q := by rw [hprod, one_mul]

/-- **Finite-Sum Vanishing Under Hodge-Star Symmetry and McKean–Singer Cancellation in Even
Dimensions**: if `n = 2 * m` and `zetaDeriv : ℕ → ℝ` obeys `zetaDeriv (2 * m - q) = zetaDeriv q`
(`q ≤ 2 * m`) together with `∑_{q=0}^{2m} (-1)^q zetaDeriv q = 0`, then
`raySingerLogTorsionFromZetaDeriv (2 * m) zetaDeriv = 0`. -/
theorem raySingerLogTorsion_even_eq_zero (m : ℕ) {zetaDeriv : ℕ → ℝ}
    (hHodge : ∀ q : ℕ, q ≤ 2 * m → zetaDeriv (2 * m - q) = zetaDeriv q)
    (hMS : ∑ q ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ q * zetaDeriv q = 0) :
    raySingerLogTorsionFromZetaDeriv (2 * m) zetaDeriv = 0 := by
  let S : ℝ := ∑ q ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv q
  have hrefl : S = ∑ q ∈ Finset.range (2 * m + 1),
      ((2 * (m : ℝ)) * ((-1 : ℝ) ^ q * zetaDeriv q) -
        (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv q) := by
    dsimp only [S]
    conv_lhs =>
      rw [← Finset.sum_range_reflect (fun q ↦ (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv q) (2 * m + 1)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hle : q ≤ 2 * m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
    have hsub : 2 * m + 1 - 1 - q = 2 * m - q := by omega
    rw [hsub, neg_one_pow_two_mul_sub hle, hHodge q hle, Nat.cast_sub hle, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  have hdouble : S = (2 * (m : ℝ)) * (∑ q ∈ Finset.range (2 * m + 1), (-1 : ℝ) ^ q * zetaDeriv q) -
      S := by
    conv_lhs => rw [hrefl]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hMS, mul_zero, zero_sub] at hdouble
  have hS0 : S = 0 := by linarith
  rw [raySingerLogTorsionFromZetaDeriv_def]
  change (1 / 2 : ℝ) * S = 0
  rw [hS0, mul_zero]

/-- **Even-Dimensional Ray–Singer Analytic Torsion Equals `1`** under Hodge-star degree symmetry
and McKean–Singer alternating-sum cancellation of `spectralZetaDerivZero`. -/
theorem raySingerAnalyticTorsion_even_eq_one {ι : ℕ → Type*} (m : ℕ)
    {spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)}
    (hHodge : ∀ q : ℕ, q ≤ 2 * m →
      (spec (2 * m - q)).spectralZetaDerivZero = (spec q).spectralZetaDerivZero)
    (hMS : ∑ q ∈ Finset.range (2 * m + 1),
      (-1 : ℝ) ^ q * (spec q).spectralZetaDerivZero = 0) :
    raySingerAnalyticTorsion (2 * m) spec = 1 := by
  rw [raySingerAnalyticTorsion_def, raySingerLogTorsion,
    raySingerLogTorsion_even_eq_zero m hHodge hMS, Real.exp_zero]

/-- **Algebraic Künneth Sum Identity for Logarithmic Analytic Torsion**: given `betti₁, betti₂`
and `z₁, z₂` obeying `∑_{p=0}^{n₁} (-1)^p z₁ p = 0` and `∑_{q=0}^{n₂} (-1)^q z₂ q = 0`, the
pre-expanded Künneth double sum equals `χ₂ * log T_RS(z₁) + χ₁ * log T_RS(z₂)`, where
`χᵢ = ∑ (-1)^k bettiᵢ k`. -/
theorem raySingerLogTorsion_product (n₁ n₂ : ℕ) {betti₁ betti₂ z₁ z₂ : ℕ → ℝ}
    (hMS₁ : ∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * z₁ p = 0)
    (hMS₂ : ∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * z₂ q = 0) :
    (1 / 2 : ℝ) * (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        (-1 : ℝ) ^ (p + q) * ((p : ℝ) + (q : ℝ)) * (betti₂ q * z₁ p + betti₁ p * z₂ q)) =
      (∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * betti₂ q) *
          raySingerLogTorsionFromZetaDeriv n₁ z₁ +
        (∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * betti₁ p) *
          raySingerLogTorsionFromZetaDeriv n₂ z₂ := by
  have hsplit : (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
      (-1 : ℝ) ^ (p + q) * ((p : ℝ) + (q : ℝ)) * (betti₂ q * z₁ p + betti₁ p * z₂ q)) =
      (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        ((-1 : ℝ) ^ q * betti₂ q) * ((-1 : ℝ) ^ p * (p : ℝ) * z₁ p)) +
      (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        ((-1 : ℝ) ^ p * z₁ p) * ((-1 : ℝ) ^ q * (q : ℝ) * betti₂ q)) +
      (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        ((-1 : ℝ) ^ p * (p : ℝ) * betti₁ p) * ((-1 : ℝ) ^ q * z₂ q)) +
      (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        ((-1 : ℝ) ^ p * betti₁ p) * ((-1 : ℝ) ^ q * (q : ℝ) * z₂ q)) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [pow_add]
    ring
  have ht1 : (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
      ((-1 : ℝ) ^ q * betti₂ q) * ((-1 : ℝ) ^ p * (p : ℝ) * z₁ p)) =
      (∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * betti₂ q) *
        (∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * (p : ℝ) * z₁ p) := by
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Finset.mul_sum]
  have ht2 : (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
      ((-1 : ℝ) ^ p * z₁ p) * ((-1 : ℝ) ^ q * (q : ℝ) * betti₂ q)) = 0 := by
    have hfac : (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        ((-1 : ℝ) ^ p * z₁ p) * ((-1 : ℝ) ^ q * (q : ℝ) * betti₂ q)) =
        (∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * z₁ p) *
          (∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * (q : ℝ) * betti₂ q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfac, hMS₁, zero_mul]
  have ht3 : (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
      ((-1 : ℝ) ^ p * (p : ℝ) * betti₁ p) * ((-1 : ℝ) ^ q * z₂ q)) = 0 := by
    have hfac : (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        ((-1 : ℝ) ^ p * (p : ℝ) * betti₁ p) * ((-1 : ℝ) ^ q * z₂ q)) =
        (∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * (p : ℝ) * betti₁ p) *
          (∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * z₂ q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
    rw [hfac, hMS₂, mul_zero]
  have ht4 : (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
      ((-1 : ℝ) ^ p * betti₁ p) * ((-1 : ℝ) ^ q * (q : ℝ) * z₂ q)) =
      (∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * betti₁ p) *
        (∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * (q : ℝ) * z₂ q) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
  rw [hsplit, ht1, ht2, ht3, ht4, raySingerLogTorsionFromZetaDeriv_def,
    raySingerLogTorsionFromZetaDeriv_def]
  ring

/-- Exponential form of the pre-expanded Künneth product identity
`exp(log T_RS(M₁ × M₂)) = T_RS(M₁) ^ χ(M₂) * T_RS(M₂) ^ χ(M₁)`. -/
theorem raySingerAnalyticTorsion_product {ι₁ ι₂ : ℕ → Type*} (n₁ n₂ : ℕ)
    (spec₁ : ∀ p : ℕ, RegularizedLaplacianSpectrum (ι₁ p))
    (spec₂ : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι₂ q))
    (betti₁ betti₂ : ℕ → ℝ)
    (hMS₁ : ∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * (spec₁ p).spectralZetaDerivZero = 0)
    (hMS₂ : ∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * (spec₂ q).spectralZetaDerivZero = 0) :
    Real.exp ((1 / 2 : ℝ) * (∑ p ∈ Finset.range (n₁ + 1), ∑ q ∈ Finset.range (n₂ + 1),
        (-1 : ℝ) ^ (p + q) * ((p : ℝ) + (q : ℝ)) *
          (betti₂ q * (spec₁ p).spectralZetaDerivZero +
            betti₁ p * (spec₂ q).spectralZetaDerivZero))) =
      (raySingerAnalyticTorsion n₁ spec₁) ^
          (∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * betti₂ q) *
        (raySingerAnalyticTorsion n₂ spec₂) ^
          (∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * betti₁ p) := by
  rw [raySingerLogTorsion_product n₁ n₂ hMS₁ hMS₂, Real.exp_add]
  have h1 : Real.exp ((∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * betti₂ q) *
      raySingerLogTorsion n₁ spec₁) =
      (raySingerAnalyticTorsion n₁ spec₁) ^
        (∑ q ∈ Finset.range (n₂ + 1), (-1 : ℝ) ^ q * betti₂ q) := by
    rw [Real.rpow_def_of_pos (raySingerAnalyticTorsion_pos n₁ spec₁),
      log_raySingerAnalyticTorsion, mul_comm]
  have h2 : Real.exp ((∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * betti₁ p) *
      raySingerLogTorsion n₂ spec₂) =
      (raySingerAnalyticTorsion n₂ spec₂) ^
        (∑ p ∈ Finset.range (n₁ + 1), (-1 : ℝ) ^ p * betti₁ p) := by
    rw [Real.rpow_def_of_pos (raySingerAnalyticTorsion_pos n₂ spec₂),
      log_raySingerAnalyticTorsion, mul_comm]
  exact congrArg₂ (· * ·) h1 h2

/-- **Hawking Scaling Formula for Ray–Singer Logarithmic Torsion**: rescaling every degree's
spectrum by `0 < c` shifts `raySingerLogTorsion n spec` by
`-(1 / 2) * (∑ q ∈ Finset.range (n + 1), (-1)^q * q * ζ_{Δ_q}(0)) * log c`. -/
theorem raySingerLogTorsion_scale {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) {c : ℝ} (hc : 0 < c) :
    raySingerLogTorsion n (fun q ↦ (spec q).scale c hc) =
      raySingerLogTorsion n spec -
        ((1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ q * (q : ℝ) * (spec q).spectralZetaZero) * Real.log c := by
  rw [raySingerLogTorsion_def, raySingerLogTorsion_def]
  have hsum :
      (∑ q ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ q * (q : ℝ) * ((spec q).scale c hc).spectralZetaDerivZero) =
      (∑ q ∈ Finset.range (n + 1), (-1 : ℝ) ^ q * (q : ℝ) * (spec q).spectralZetaDerivZero) -
        (∑ q ∈ Finset.range (n + 1), (-1 : ℝ) ^ q * (q : ℝ) * (spec q).spectralZetaZero) *
          Real.log c := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [RegularizedLaplacianSpectrum.spectralZetaDerivZero_scale (spec q) hc]
    ring
  rw [hsum]
  ring

/-- **Hawking Scaling Formula for Ray–Singer Analytic Torsion**:
`T_RS(c · spec) = c ^ (-(1 / 2) * ∑ (-1)^q * q * ζ_{Δ_q}(0)) * T_RS(spec)`. -/
theorem raySingerAnalyticTorsion_scale {ι : ℕ → Type*} (n : ℕ)
    (spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)) {c : ℝ} (hc : 0 < c) :
    raySingerAnalyticTorsion n (fun q ↦ (spec q).scale c hc) =
      c ^ (-((1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ q * (q : ℝ) * (spec q).spectralZetaZero)) *
        raySingerAnalyticTorsion n spec := by
  rw [raySingerAnalyticTorsion_def, raySingerLogTorsion_scale n spec hc, sub_eq_add_neg,
    Real.exp_add, ← neg_mul, Real.rpow_def_of_pos hc,
    mul_comm (Real.log c) _, mul_comm (Real.exp (raySingerLogTorsion n spec))]
  rfl

/-- When the alternating degree-weighted sum of `spectralZetaZero` vanishes, Ray–Singer analytic
torsion is invariant under uniform positive eigenvalue rescaling `c > 0`. -/
theorem raySingerAnalyticTorsion_scale_eq_self {ι : ℕ → Type*} (n : ℕ)
    {spec : ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)} {c : ℝ} (hc : 0 < c)
    (hzero : ∑ q ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ q * (q : ℝ) * (spec q).spectralZetaZero = 0) :
    raySingerAnalyticTorsion n (fun q ↦ (spec q).scale c hc) =
      raySingerAnalyticTorsion n spec := by
  rw [raySingerAnalyticTorsion_scale n spec hc, hzero, mul_zero, neg_zero, Real.rpow_zero, one_mul]

private lemma hasDerivAt_finset_sum_real (n : ℕ) {f f' : ℕ → ℝ → ℝ} {u : ℝ}
    (hf : ∀ q ∈ Finset.range n, HasDerivAt (f q) (f' q u) u) :
    HasDerivAt (fun r : ℝ ↦ ∑ q ∈ Finset.range n, f q r)
      (∑ q ∈ Finset.range n, f' q u) u := by
  induction n with
  | zero => simpa using hasDerivAt_const u (0 : ℝ)
  | succ k ih =>
    have hstep : (fun r : ℝ ↦ ∑ q ∈ Finset.range (k + 1), f q r) =
        fun r : ℝ ↦ (∑ q ∈ Finset.range k, f q r) + f k r :=
      funext fun r ↦ Finset.sum_range_succ (fun q ↦ f q r) k
    rw [hstep, Finset.sum_range_succ]
    exact (ih fun q hq ↦
      hf q (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hq)))).add
      (hf k (Finset.self_mem_range_succ k))

/-- Termwise differentiation of `raySingerLogTorsionFromZetaDeriv` along a `1`-parameter family. -/
theorem hasDerivAt_raySingerLogTorsionFromZetaDeriv (n : ℕ)
    {zetaDeriv : ℝ → ℕ → ℝ} {zetaDeriv' : ℕ → ℝ} {u : ℝ}
    (hDeriv : ∀ q : ℕ, q ≤ n → HasDerivAt (fun r : ℝ ↦ zetaDeriv r q) (zetaDeriv' q) u) :
    HasDerivAt (fun r : ℝ ↦ raySingerLogTorsionFromZetaDeriv n (zetaDeriv r))
      ((1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv' q) u := by
  have hsum := hasDerivAt_finset_sum_real (n + 1)
    (f := fun q r ↦ (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv r q)
    (f' := fun q _ ↦ (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv' q) (u := u) fun q hq ↦ by
      have hle : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
      simpa only [mul_assoc] using (hDeriv q hle).const_mul ((-1 : ℝ) ^ q * (q : ℝ))
  exact hsum.const_mul (1 / 2 : ℝ)

/-- Termwise differentiation of `raySingerLogTorsion` along a `1`-parameter family of regularized
Laplacian spectra. -/
theorem hasDerivAt_raySingerLogTorsion {ι : ℕ → Type*} (n : ℕ)
    {spec : ℝ → ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)}
    {zetaDeriv' : ℕ → ℝ} {u : ℝ}
    (hDeriv : ∀ q : ℕ, q ≤ n →
      HasDerivAt (fun r : ℝ ↦ (spec r q).spectralZetaDerivZero) (zetaDeriv' q) u) :
    HasDerivAt (fun r : ℝ ↦ raySingerLogTorsion n (spec r))
      ((1 / 2 : ℝ) * ∑ q ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ q * (q : ℝ) * zetaDeriv' q) u :=
  hasDerivAt_raySingerLogTorsionFromZetaDeriv n hDeriv

/-- Elementary `1`-parameter calculus constancy criterion for `raySingerLogTorsion`: for arbitrary
`n : ℕ`, if the degreewise spectral zeta derivatives vary differentiably in `u : ℝ` with
`∑_{q=0}^n (-1)^q q d_q(u) = 0` for all `u`, then `raySingerLogTorsion n (spec u)` is constant.

In geometric Ray–Singer theory on odd-dimensional closed manifolds, deriving this vanishing along a
metric variation requires the variational Hodge–heat–kernel formula and local Seeley–DeWitt
asymptotics, which are outside the scope of this spectral-zeta module. -/
theorem raySingerLogTorsion_const_of_hasDerivAt {ι : ℕ → Type*} (n : ℕ)
    {spec : ℝ → ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)}
    {zetaVar : ℝ → ℕ → ℝ}
    (hDeriv : ∀ (u : ℝ) (q : ℕ), q ≤ n →
      HasDerivAt (fun r : ℝ ↦ (spec r q).spectralZetaDerivZero) (zetaVar u q) u)
    (hSumZero : ∀ u : ℝ,
      ∑ q ∈ Finset.range (n + 1), (-1 : ℝ) ^ q * (q : ℝ) * zetaVar u q = 0)
    (u₁ u₂ : ℝ) :
    raySingerLogTorsion n (spec u₁) = raySingerLogTorsion n (spec u₂) := by
  let g : ℝ → ℝ := fun u ↦ raySingerLogTorsion n (spec u)
  have hg_deriv : ∀ u : ℝ, HasDerivAt g 0 u := fun u ↦ by
    have hd := hasDerivAt_raySingerLogTorsion n (hDeriv u)
    rw [hSumZero u, mul_zero] at hd
    exact hd
  exact is_const_of_deriv_eq_zero (fun u ↦ (hg_deriv u).differentiableAt)
    (fun u ↦ (hg_deriv u).deriv) u₁ u₂

/-- Elementary `1`-parameter calculus constancy criterion for `raySingerAnalyticTorsion`,
immediate from `raySingerLogTorsion_const_of_hasDerivAt`. -/
theorem raySingerAnalyticTorsion_const_of_hasDerivAt {ι : ℕ → Type*} (n : ℕ)
    {spec : ℝ → ∀ q : ℕ, RegularizedLaplacianSpectrum (ι q)}
    {zetaVar : ℝ → ℕ → ℝ}
    (hDeriv : ∀ (u : ℝ) (q : ℕ), q ≤ n →
      HasDerivAt (fun r : ℝ ↦ (spec r q).spectralZetaDerivZero) (zetaVar u q) u)
    (hSumZero : ∀ u : ℝ,
      ∑ q ∈ Finset.range (n + 1), (-1 : ℝ) ^ q * (q : ℝ) * zetaVar u q = 0)
    (u₁ u₂ : ℝ) :
    raySingerAnalyticTorsion n (spec u₁) = raySingerAnalyticTorsion n (spec u₂) :=
  congrArg Real.exp (raySingerLogTorsion_const_of_hasDerivAt n hDeriv hSumZero u₁ u₂)

end TorsionIdentitiesAndCalculus

/-! ### 3. Twisted Circle Laplacian Spectrum via Lerch–Hurwitz Reflection -/

section CircleTorsionWitness

/-- Eigenvalue sequence `(n + θ)²` (`n : ℤ`) of the twisted Hodge Laplacian `Δ_q = (-i ∂_x + θ)²`
on `S¹ = ℝ / 2πℤ` (`q ∈ {0, 1}`). -/
def circleLaplacianEigenval (θ : ℝ) (n : ℤ) : ℝ :=
  ((n : ℝ) + θ) ^ 2

/-- Definitional unfolding of `circleLaplacianEigenval`. -/
@[grind =]
theorem circleLaplacianEigenval_apply (θ : ℝ) (n : ℤ) :
    circleLaplacianEigenval θ n = ((n : ℝ) + θ) ^ 2 := by
  rfl

/-- For `θ ∈ (0, 1)`, every twisted circle Laplacian eigenvalue `(n + θ)²` is strictly positive. -/
theorem circleLaplacianEigenval_pos {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) (n : ℤ) :
    0 < circleLaplacianEigenval θ n := by
  rw [circleLaplacianEigenval_apply]
  apply sq_pos_of_ne_zero
  intro h0
  rcases le_or_gt 0 n with hn | hn
  · have hn0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hθ.1]
  · have hn1 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn
    linarith [hθ.2]

private lemma sq_cpow_neg_eq_one_div_two_mul {r : ℝ} (hr : 0 < r) (s : ℂ) :
    (((r ^ 2 : ℝ) : ℂ)) ^ (-s) = 1 / (r : ℂ) ^ (2 * s) := by
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
  have hr2_ne : (((r ^ 2 : ℝ) : ℂ)) ≠ 0 := Complex.ofReal_ne_zero.mpr hr2_pos.ne'
  rw [one_div, ← Complex.cpow_neg, Complex.cpow_def_of_ne_zero hr2_ne,
    Complex.cpow_def_of_ne_zero hr_ne, ← Complex.ofReal_log hr2_pos.le,
    ← Complex.ofReal_log hr.le, Real.log_pow]
  congr 1
  push_cast
  ring

private lemma hasSum_int_split_nat {α : Type*} [AddCommGroup α] [TopologicalSpace α]
    [IsTopologicalAddGroup α] {f : ℤ → α} {a b : α}
    (ha : HasSum (fun n : ℕ ↦ f (n : ℤ)) a)
    (hb : HasSum (fun m : ℕ ↦ f (Int.negSucc m)) b) :
    HasSum f (a + b) := by
  let e : ℕ ⊕ ℕ ≃ ℤ :=
    { toFun := Sum.elim Nat.cast Int.negSucc
      invFun := fun z ↦ match z with
        | Int.ofNat n => Sum.inl n
        | Int.negSucc m => Sum.inr m
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun z ↦ by cases z <;> rfl }
  exact e.hasSum_iff.mp (ha.sum hb)

private lemma hasDerivAt_circle_hurwitz_zeta {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt
      (fun s : ℂ ↦ HurwitzZeta.hurwitzZeta (θ : UnitAddCircle) (2 * s) +
        HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle) (2 * s))
      (((-2 * Real.log (2 * Real.sin (Real.pi * θ)) : ℝ) : ℂ)) 0 := by
  have h1θ : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hlin : HasDerivAt (fun s : ℂ ↦ 2 * s) 2 0 := by
    simpa using (hasDerivAt_id (0 : ℂ)).const_mul (2 : ℂ)
  have hz0 : (2 : ℂ) * 0 = 0 := mul_zero 2
  have hd₁ : HasDerivAt (fun s : ℂ ↦ HurwitzZeta.hurwitzZeta (θ : UnitAddCircle) (2 * s))
      (deriv (HurwitzZeta.hurwitzZeta (θ : UnitAddCircle)) 0 * 2) 0 := by
    have hg0 := HurwitzZeta.hasDerivAt_hurwitzZeta_zero hθ
    rw [← hz0] at hg0
    have hc := hg0.comp (0 : ℂ) hlin
    rw [← HurwitzZeta.deriv_hurwitzZeta_zero hθ] at hc
    exact hc
  have hd₂ : HasDerivAt
      (fun s : ℂ ↦ HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle) (2 * s))
      (deriv (HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle)) 0 * 2) 0 := by
    have hg0 := HurwitzZeta.hasDerivAt_hurwitzZeta_zero h1θ
    rw [← hz0] at hg0
    have hc := hg0.comp (0 : ℂ) hlin
    rw [← HurwitzZeta.deriv_hurwitzZeta_zero h1θ] at hc
    exact hc
  refine (hd₁.add hd₂).congr_deriv ?_
  rw [← add_mul, HurwitzZeta.deriv_hurwitzZeta_zero_add_one_sub hθ]
  push_cast
  ring

/-- Canonical `RegularizedLaplacianSpectrum` on `ℤ` for `Δ_q = (-i ∂_x + θ)²` (`θ ∈ (0, 1)`) on
`S¹`, with meromorphic continuation `ζ_H(2s, θ) + ζ_H(2s, 1 - θ)` (single pole at `s = 1 / 2`). -/
def circleModeLaplacianSpectrum (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    RegularizedLaplacianSpectrum ℤ where
  lam := circleLaplacianEigenval θ
  nonneg_lam n := (circleLaplacianEigenval_pos hθ n).le
  poles := {(1 / 2 : ℂ)}
  zero_notMem_poles := by norm_num
  sigma0 := 1 / 2
  zetaFun s := HurwitzZeta.hurwitzZeta (θ : UnitAddCircle) (2 * s) +
    HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle) (2 * s)
  differentiableOn_zetaFun s hs := by
    have hs_ne : s ≠ (1 / 2 : ℂ) := by simpa using hs
    have h2s : 2 * s ≠ 1 := fun h ↦ hs_ne (by linear_combination (1 / 2 : ℂ) * h)
    have hmul : DifferentiableAt ℂ (fun z : ℂ ↦ 2 * z) s := differentiableAt_id.const_mul 2
    exact (((HurwitzZeta.differentiableAt_hurwitzZeta (θ : UnitAddCircle) h2s).comp s hmul).add
      ((HurwitzZeta.differentiableAt_hurwitzZeta
        ((1 - θ : ℝ) : UnitAddCircle) h2s).comp s hmul)).differentiableWithinAt
  hasSum_zetaFun s hs _ := by
    have h2re : 1 < (2 * s).re := by
      have hre : (2 * s).re = 2 * s.re := by simp
      linarith
    have hθ_icc : θ ∈ Icc (0 : ℝ) 1 := ⟨hθ.1.le, hθ.2.le⟩
    have h1θ_oo : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have h1θ_icc : 1 - θ ∈ Icc (0 : ℝ) 1 := ⟨h1θ_oo.1.le, h1θ_oo.2.le⟩
    have hpos : HasSum (fun n : ℕ ↦ spectralZetaTerm (circleLaplacianEigenval θ (n : ℤ)) s)
        (HurwitzZeta.hurwitzZeta (θ : UnitAddCircle) (2 * s)) := by
      refine (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re hθ_icc h2re).congr_fun fun n ↦ ?_
      have hr : 0 < (n : ℝ) + θ := by linarith [Nat.cast_nonneg (α := ℝ) n, hθ.1]
      rw [circleLaplacianEigenval_apply, Int.cast_natCast,
        spectralZetaTerm_of_pos (sq_pos_of_pos hr), sq_cpow_neg_eq_one_div_two_mul hr s]
      push_cast; rfl
    have hneg : HasSum
        (fun m : ℕ ↦ spectralZetaTerm (circleLaplacianEigenval θ (Int.negSucc m)) s)
        (HurwitzZeta.hurwitzZeta ((1 - θ : ℝ) : UnitAddCircle) (2 * s)) := by
      refine (HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re h1θ_icc h2re).congr_fun fun m ↦ ?_
      have hr : 0 < (m : ℝ) + (1 - θ) := by linarith [Nat.cast_nonneg (α := ℝ) m, h1θ_oo.1]
      have hsq_eq : circleLaplacianEigenval θ (Int.negSucc m) = ((m : ℝ) + (1 - θ)) ^ 2 := by
        rw [circleLaplacianEigenval_apply, Int.cast_negSucc]
        push_cast; ring
      rw [hsq_eq, spectralZetaTerm_of_pos (sq_pos_of_pos hr), sq_cpow_neg_eq_one_div_two_mul hr s]
      push_cast; rfl
    exact hasSum_int_split_nat hpos hneg

/-- Eigenvalue sequence of `circleModeLaplacianSpectrum θ hθ`. -/
@[simp, grind =]
theorem circleModeLaplacianSpectrum_lam {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (circleModeLaplacianSpectrum θ hθ).lam = circleLaplacianEigenval θ := by
  rfl

/-- Exact evaluation `ζ'_{Δ_1}(0) = -2 log(2 sin(πθ))` on `S¹` (`θ ∈ (0, 1)`). -/
@[simp, grind =]
theorem spectralZetaDerivZero_circleModeLaplacianSpectrum {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (circleModeLaplacianSpectrum θ hθ).spectralZetaDerivZero =
      -2 * Real.log (2 * Real.sin (Real.pi * θ)) := by
  dsimp only [RegularizedLaplacianSpectrum.spectralZetaDerivZero, circleModeLaplacianSpectrum]
  rw [(hasDerivAt_circle_hurwitz_zeta hθ).deriv, Complex.ofReal_re]

/-- Exact evaluation `ζ_{Δ_1}(0) = 0` on `S¹` (`θ ∈ (0, 1)`). -/
@[simp, grind =]
theorem spectralZetaZero_circleModeLaplacianSpectrum {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    (circleModeLaplacianSpectrum θ hθ).spectralZetaZero = 0 := by
  have h1θ : 1 - θ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  dsimp only [RegularizedLaplacianSpectrum.spectralZetaZero, circleModeLaplacianSpectrum]
  simp only [mul_zero, HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioo hθ,
    HurwitzZeta.hurwitzZeta_apply_zero_of_mem_Ioo h1θ]
  have hsum : (((1 / 2 - (θ : ℂ)) + (1 / 2 - (((1 - θ : ℝ) : ℂ)))) : ℂ) = 0 := by
    push_cast
    ring
  rw [hsum, Complex.zero_re]

/-- Full graded Hodge Laplacian spectrum family on `S¹` (`q = 0, 1` carry `(n + θ)²`; `q ≥ 2` are
zero). -/
def circleLaplacianSpectrum (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (q : ℕ) :
    RegularizedLaplacianSpectrum ℤ :=
  if q ≤ 1 then circleModeLaplacianSpectrum θ hθ else RegularizedLaplacianSpectrum.zero ℤ

/-- Evaluation of `circleLaplacianSpectrum` in degree `q`. -/
@[grind =]
theorem circleLaplacianSpectrum_apply (θ : ℝ) (hθ : θ ∈ Ioo (0 : ℝ) 1) (q : ℕ) :
    circleLaplacianSpectrum θ hθ q =
      if q ≤ 1 then circleModeLaplacianSpectrum θ hθ else RegularizedLaplacianSpectrum.zero ℤ := by
  rfl

/-- Rescaling invariance of twisted circle Ray–Singer analytic torsion under uniform positive
eigenvalue rescaling `c > 0` (since `ζ_{Δ_q}(0) = 0` on `S¹`). -/
theorem raySingerAnalyticTorsion_circleLaplacianSpectrum_scale
    {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : 0 < c) :
    raySingerAnalyticTorsion 1 (fun q ↦ (circleLaplacianSpectrum θ hθ q).scale c hc) =
      raySingerAnalyticTorsion 1 (circleLaplacianSpectrum θ hθ) := by
  refine raySingerAnalyticTorsion_scale_eq_self 1 hc ?_
  have hz : ∀ q : ℕ, (circleLaplacianSpectrum θ hθ q).spectralZetaZero = 0 := fun q ↦ by
    rw [circleLaplacianSpectrum_apply]
    split_ifs <;> simp
  simp [hz]

end CircleTorsionWitness

end PaperLib.Geometry.IndexTheory
