/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Wave.SphericalMean

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Punctured Spherical Means, Superharmonic Monotonicity, and Jensen Bounds

This module extends `PaperLib.Analysis.Wave.SphericalMean` from globally `C^k` functions to
functions defined and regular on concentric open annuli `{y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}`
(`0 ≤ a`) and punctured neighborhoods `({x}ᶜ : Set E)` or `ball x R \ {x}`. Using smooth radial
cutoffs built from `Real.smoothTransition` on `‖y - x‖ ^ 2`, global `C^k` spherical-mean
regularity, radial differentiation, and the Euclidean Darboux equation localize directly to
annular and punctured domains.

In addition, this module establishes:
1. Origin limits `lim_{r → 0} M_f(r, x) = f(x)` at points of continuity with sphere-measurable
   slices near `0`, plus closed-interval and global radial continuity of `r ↦ M_f(r, x)`.
2. Superharmonic spherical-mean monotonicity in dimensions `d ≥ 2`: for `f ∈ C^2(ball x R \ {x}, ℝ)`
   with `Δ f ≤ 0`, `r ↦ r ^ (d - 1) * ∂_r M_f(r, x)` is antitone on `(0, R)`; adding continuity at
   `x` forces `r ^ (d - 1) * ∂_r M_f(r, x) ≤ 0` on `(0, R)`, hence `r ↦ M_f(r, x)` is antitone on
   `[0, R)` and `M_f(r, x) ≤ f(x)`. Global punctured `{x}ᶜ` variants follow by exhaustion.
3. Spherical-mean Jensen inequalities `g (M_f(r, x)) ≤ M_{g ∘ f}(r, x)` for convex `g` and the
   reverse bound for concave `g` on closed sets `s : Set ℝ`.
4. Concrete `[Nontrivial]` positive and sharpness witnesses via the Newtonian kernel
   `y ↦ ‖y‖ ^ (-1 : ℝ)` on `EuclideanSpace ℝ (Fin 3)` and `y ↦ ‖y‖` on `EuclideanSpace ℝ (Fin 1)`.

## Main declarations

* `InnerProductSpace.sphericalMean_contDiffOn_Ioo`,
  `InnerProductSpace.sphericalMean_contDiffOn_Ioi`
* `InnerProductSpace.hasDerivAt_sphericalMean_of_contDiffOn_annulus`,
  `InnerProductSpace.deriv_sphericalMean_of_contDiffOn_annulus`,
  `InnerProductSpace.hasDerivAt_sphericalMean_of_contDiffOn_compl`,
  `InnerProductSpace.deriv_sphericalMean_of_contDiffOn_compl`
* `InnerProductSpace.hasDerivAt_pow_mul_deriv_sphericalMean_of_contDiffOn_annulus`,
  `InnerProductSpace.hasDerivAt_pow_mul_deriv_sphericalMean_of_contDiffOn_compl`,
  `InnerProductSpace.deriv_deriv_sphericalMean_add_of_contDiffOn_annulus`,
  `InnerProductSpace.deriv_deriv_sphericalMean_add_of_contDiffOn_compl`
* `InnerProductSpace.tendsto_sphericalMean_zero_of_continuousAt`,
  `InnerProductSpace.continuousOn_sphericalMean_Icc_of_continuousOn`,
  `InnerProductSpace.continuous_sphericalMean_of_continuous`
* `InnerProductSpace.antitoneOn_pow_mul_deriv_sphericalMean_of_laplacian_nonpos`,
  `InnerProductSpace.pow_mul_deriv_sphericalMean_nonpos_of_laplacian_nonpos`,
  `InnerProductSpace.antitoneOn_sphericalMean_of_laplacian_nonpos`,
  `InnerProductSpace.sphericalMean_le_of_laplacian_nonpos`,
  `InnerProductSpace.antitoneOn_pow_mul_deriv_sphericalMean_of_laplacian_nonpos_compl`,
  `InnerProductSpace.pow_mul_deriv_sphericalMean_nonpos_of_laplacian_nonpos_compl`,
  `InnerProductSpace.antitoneOn_sphericalMean_of_laplacian_nonpos_compl`,
  `InnerProductSpace.sphericalMean_le_of_laplacian_nonpos_compl`
* `InnerProductSpace.convexOn_map_sphericalMean_le`,
  `InnerProductSpace.concaveOn_le_map_sphericalMean`
* `InnerProductSpace.newtonian_punctured_witness_fin3`,
  `InnerProductSpace.newtonian_ball_witness_fin3`,
  `InnerProductSpace.norm_sharpness_witness_fin1`
-/

public section

noncomputable section

namespace InnerProductSpace

open InnerProductSpace Laplacian MeasureTheory Metric Set Filter Topology TauCeti
open scoped ContDiff

/-! ### Annular and punctured regularity, radial derivative, and Darboux equation -/

section AnnularAndPunctured

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] in
/-- Smooth radial cutoff equal to `1` on an open sub-annulus containing `sphere x r` and
supported inside `{y | a < ‖y - x‖ ∧ ‖y - x‖ < b}`. -/
private lemma exists_annular_smoothTransition_cutoff (x : E) {a r b : ℝ}
    (ha : 0 ≤ a) (har : a < r) (hrb : r < b) :
    ∃ α₂ β₁ : ℝ, 0 < α₂ ∧ α₂ < r ∧ r < β₁ ∧ β₁ < b ∧
      ∃ ψ : E → ℝ, ContDiff ℝ ∞ ψ ∧
        (∀ y ∈ {y : E | α₂ < ‖y - x‖ ∧ ‖y - x‖ < β₁}, ψ y = 1) ∧
        tsupport ψ ⊆ {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b} := by
  set α₁ : ℝ := a + (r - a) / 3
  set α₂ : ℝ := a + 2 * (r - a) / 3
  set β₁ : ℝ := b - 2 * (b - r) / 3
  set β₂ : ℝ := b - (b - r) / 3
  have ha1 : a < α₁ := by dsimp [α₁]; linarith
  have ha12 : α₁ < α₂ := by dsimp [α₁, α₂]; linarith
  have ha2r : α₂ < r := by dsimp [α₂]; linarith
  have hrb1 : r < β₁ := by dsimp [β₁]; linarith
  have hb12 : β₁ < β₂ := by dsimp [β₁, β₂]; linarith
  have hb2 : β₂ < b := by dsimp [β₂]; linarith
  have hα₁0 : 0 < α₁ := ha.trans_lt ha1
  have hα₂0 : 0 < α₂ := hα₁0.trans ha12
  have hβ₁0 : 0 < β₁ := (hα₂0.trans ha2r).trans hrb1
  have hD₁ : 0 < α₂ ^ 2 - α₁ ^ 2 := by nlinarith
  have hD₂ : 0 < β₂ ^ 2 - β₁ ^ 2 := by nlinarith
  let ψ : E → ℝ := fun y ↦
    Real.smoothTransition ((‖y - x‖ ^ 2 - α₁ ^ 2) / (α₂ ^ 2 - α₁ ^ 2)) *
      Real.smoothTransition ((β₂ ^ 2 - ‖y - x‖ ^ 2) / (β₂ ^ 2 - β₁ ^ 2))
  have hnorm_sq : ContDiff ℝ ∞ (fun y : E ↦ ‖y - x‖ ^ 2) :=
    (contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)
  have hψ : ContDiff ℝ ∞ ψ :=
    (Real.smoothTransition.contDiff.comp ((hnorm_sq.sub contDiff_const).div_const _)).mul
      (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hnorm_sq).div_const _))
  refine ⟨α₂, β₁, hα₂0, ha2r, hrb1, hb12.trans hb2, ψ, hψ, fun y hy ↦ ?_, ?_⟩
  · have h₁ : 1 ≤ (‖y - x‖ ^ 2 - α₁ ^ 2) / (α₂ ^ 2 - α₁ ^ 2) := by
      rw [le_div_iff₀ hD₁]
      nlinarith [hy.1]
    have h₂ : 1 ≤ (β₂ ^ 2 - ‖y - x‖ ^ 2) / (β₂ ^ 2 - β₁ ^ 2) := by
      rw [le_div_iff₀ hD₂]
      nlinarith [hy.2, norm_nonneg (y - x)]
    simp [ψ, Real.smoothTransition.one_of_one_le h₁, Real.smoothTransition.one_of_one_le h₂]
  · have hcl : IsClosed {y : E | α₁ ≤ ‖y - x‖ ∧ ‖y - x‖ ≤ β₂} :=
      (isClosed_le continuous_const (continuous_id.sub continuous_const).norm).inter
        (isClosed_le (continuous_id.sub continuous_const).norm continuous_const)
    refine (closure_minimal (fun y hy ↦ ?_) hcl).trans fun y hy ↦
      ⟨ha1.trans_le hy.1, hy.2.trans_lt hb2⟩
    by_contra hnot
    rw [mem_ofPred_eq, not_and_or, not_le, not_le] at hnot
    rcases hnot with hlo | hhi
    · have hle : (‖y - x‖ ^ 2 - α₁ ^ 2) / (α₂ ^ 2 - α₁ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith [norm_nonneg (y - x)]) hD₁.le
      exact hy (by simp [ψ, Real.smoothTransition.zero_of_nonpos hle])
    · have hle : (β₂ ^ 2 - ‖y - x‖ ^ 2) / (β₂ ^ 2 - β₁ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by nlinarith) hD₂.le
      exact hy (by simp [ψ, Real.smoothTransition.zero_of_nonpos hle])

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Every open annulus `{y : E | 0 < ‖y - x‖ ∧ ‖y - x‖ < R}` lies inside `{x}ᶜ`. -/
private lemma annulus_zero_subset_compl {x : E} {R : ℝ} :
    {y : E | (0 : ℝ) < ‖y - x‖ ∧ ‖y - x‖ < R} ⊆ ({x}ᶜ : Set E) := fun y hy hxy ↦ by
  have hy0 : (0 : ℝ) < ‖y - x‖ := hy.1
  rw [hxy, sub_self, norm_zero] at hy0
  exact lt_irrefl 0 hy0

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- Every open annulus `{y : E | 0 < ‖y - x‖ ∧ ‖y - x‖ < R}` lies inside `ball x R \ {x}`. -/
private lemma annulus_zero_subset_ball_sdiff_singleton {x : E} {R : ℝ} :
    {y : E | (0 : ℝ) < ‖y - x‖ ∧ ‖y - x‖ < R} ⊆ ball x R \ {x} := fun y hy ↦
  ⟨mem_ball.mpr (by rw [dist_eq_norm]; exact hy.2), annulus_zero_subset_compl hy⟩

/-- Localizes a `C^k` function on `{y | a < ‖y - x‖ ∧ ‖y - x‖ < b}` (`0 ≤ a`) to a globally
`C^k` function agreeing with `f` (and its `fderiv` and `Δ`) near the sphere of radius `r`,
preserving `sphericalMean`, `radialDerivSphericalMean`, and `sphericalMean (Δ ·)` on an open
interval around `r`. -/
private lemma exists_contDiff_eq_sphericalMean_on_annulus {k : ℕ∞} {f : E → F} {x : E}
    {a b r : ℝ} (ha : 0 ≤ a) (hr : r ∈ Ioo a b)
    (hf : ContDiffOn ℝ k f {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}) :
    ∃ α₂ β₁ : ℝ, 0 < α₂ ∧ α₂ < r ∧ r < β₁ ∧ β₁ < b ∧
      ∃ g : E → F, ContDiff ℝ k g ∧
        (∀ s ∈ Ioo α₂ β₁, sphericalMean g s x = sphericalMean f s x) ∧
        (∀ s ∈ Ioo α₂ β₁, radialDerivSphericalMean g s x = radialDerivSphericalMean f s x) ∧
        (∀ s ∈ Ioo α₂ β₁, sphericalMean (Δ g) s x = sphericalMean (Δ f) s x) := by
  obtain ⟨α₂, β₁, hα₂, har, hrb, hβ₁b, ψ, hψ, hψ1, hψs⟩ :=
    exists_annular_smoothTransition_cutoff x ha hr.1 hr.2
  set S : Set E := {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}
  set V : Set E := {y : E | α₂ < ‖y - x‖ ∧ ‖y - x‖ < β₁}
  have hSopen : IsOpen S :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  have hVopen : IsOpen V :=
    (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).inter
      (isOpen_lt (continuous_id.sub continuous_const).norm continuous_const)
  let g : E → F := fun y ↦ ψ y • f y
  have hg : ContDiff ℝ k g :=
    hf.contDiff_smul_of_tsupport_subset hSopen
      ((hψ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffOn) hψs
  have hVeq : ∀ y ∈ V, g =ᶠ[𝓝 y] f := fun y hy ↦ by
    filter_upwards [hVopen.mem_nhds hy] with z hz
    simp [g, hψ1 z hz]
  have hsV : ∀ s ∈ Ioo α₂ β₁, ∀ θ : sphere (0 : E) 1, x + s • (θ : E) ∈ V := fun s hs θ ↦ by
    have hs0 : 0 < s := hα₂.trans hs.1
    have hnorm : ‖(x + s • (θ : E)) - x‖ = s := by
      rw [add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_of_nonneg hs0.le]
    exact ⟨by rw [hnorm]; exact hs.1, by rw [hnorm]; exact hs.2⟩
  refine ⟨α₂, β₁, hα₂, har, hrb, hβ₁b, g, hg, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs ↦ ?_⟩
  · rw [sphericalMean_def, sphericalMean_def]
    congr 1; funext θ; exact (hVeq _ (hsV s hs θ)).eq_of_nhds
  · rw [radialDerivSphericalMean_def, radialDerivSphericalMean_def]
    congr 1; funext θ; rw [(hVeq _ (hsV s hs θ)).fderiv_eq]
  · rw [sphericalMean_def, sphericalMean_def]
    congr 1; funext θ; rw [(laplacian_congr_nhds (hVeq _ (hsV s hs θ))).eq_of_nhds]

/-- **Annular `C^k` regularity of the spherical mean.** If `0 ≤ a` and `f` is `C^k` on the
open annulus `{y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}`, then `r ↦ sphericalMean f r x` is `C^k`
on the open interval `(a, b)`. -/
theorem sphericalMean_contDiffOn_Ioo {k : ℕ∞} {f : E → F} {x : E} {a b : ℝ}
    (ha : 0 ≤ a) (hf : ContDiffOn ℝ k f {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}) :
    ContDiffOn ℝ k (fun r ↦ sphericalMean f r x) (Ioo a b) := by
  intro r hr
  obtain ⟨α₂, β₁, -, har, hrb, -, g, hg, hM, -, -⟩ :=
    exists_contDiff_eq_sphericalMean_on_annulus ha hr hf
  have hMg : ContDiffAt ℝ k (fun s ↦ sphericalMean g s x) r :=
    ((contDiff_sphericalMean hg).comp (contDiff_id.prodMk contDiff_const)).contDiffAt
  have hev : (fun s ↦ sphericalMean f s x) =ᶠ[𝓝 r] fun s ↦ sphericalMean g s x := by
    filter_upwards [Ioo_mem_nhds har hrb] with s hs
    exact (hM s hs).symm
  exact (hMg.congr_of_eventuallyEq hev).contDiffWithinAt

/-- **Punctured `C^k` regularity of the spherical mean.** If `f` is `C^k` on the punctured space
`({x}ᶜ : Set E)`, then `r ↦ sphericalMean f r x` is `C^k` on `(0, ∞)`. -/
theorem sphericalMean_contDiffOn_Ioi {k : ℕ∞} {f : E → F} {x : E}
    (hf : ContDiffOn ℝ k f ({x}ᶜ : Set E)) :
    ContDiffOn ℝ k (fun r ↦ sphericalMean f r x) (Ioi 0) := by
  intro r hr
  have hIoo := sphericalMean_contDiffOn_Ioo (a := 0) (b := r + 1) le_rfl
    (hf.mono annulus_zero_subset_compl)
  exact (hIoo.contDiffAt (Ioo_mem_nhds hr (lt_add_one r))).contDiffWithinAt

/-- **Annular radial derivative of the spherical mean (`HasDerivAt`).** If `0 ≤ a` and `f` is
`C¹` on `{y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}`, then for every `r ∈ (a, b)`, `s ↦ M_f(s, x)` has
derivative `radialDerivSphericalMean f r x` at `r`. -/
theorem hasDerivAt_sphericalMean_of_contDiffOn_annulus {f : E → F} {x : E} {a b r : ℝ}
    (ha : 0 ≤ a) (hf : ContDiffOn ℝ 1 f {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}) (hr : r ∈ Ioo a b) :
    HasDerivAt (fun s ↦ sphericalMean f s x) (radialDerivSphericalMean f r x) r := by
  obtain ⟨α₂, β₁, -, har, hrb, -, g, hg, hM, hR, -⟩ :=
    exists_contDiff_eq_sphericalMean_on_annulus ha hr hf
  refine ((hasDerivAt_sphericalMean hg r x).congr_of_eventuallyEq ?_).congr_deriv
    (hR r ⟨har, hrb⟩)
  filter_upwards [Ioo_mem_nhds har hrb] with s hs
  exact (hM s hs).symm

/-- **Annular radial derivative of the spherical mean (`deriv`).** -/
theorem deriv_sphericalMean_of_contDiffOn_annulus {f : E → F} {x : E} {a b r : ℝ}
    (ha : 0 ≤ a) (hf : ContDiffOn ℝ 1 f {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}) (hr : r ∈ Ioo a b) :
    deriv (fun s ↦ sphericalMean f s x) r = radialDerivSphericalMean f r x :=
  (hasDerivAt_sphericalMean_of_contDiffOn_annulus ha hf hr).deriv

/-- **Punctured radial derivative of the spherical mean (`HasDerivAt`).** If `f` is `C¹` on
`({x}ᶜ : Set E)`, then for every `r > 0`, `s ↦ M_f(s, x)` has derivative
`radialDerivSphericalMean f r x` at `r`. -/
theorem hasDerivAt_sphericalMean_of_contDiffOn_compl {f : E → F} {x : E}
    (hf : ContDiffOn ℝ 1 f ({x}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun s ↦ sphericalMean f s x) (radialDerivSphericalMean f r x) r :=
  hasDerivAt_sphericalMean_of_contDiffOn_annulus le_rfl (hf.mono annulus_zero_subset_compl)
    ⟨hr, lt_add_one r⟩

/-- **Punctured radial derivative of the spherical mean (`deriv`).** -/
theorem deriv_sphericalMean_of_contDiffOn_compl {f : E → F} {x : E}
    (hf : ContDiffOn ℝ 1 f ({x}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) :
    deriv (fun s ↦ sphericalMean f s x) r = radialDerivSphericalMean f r x :=
  (hasDerivAt_sphericalMean_of_contDiffOn_compl hf hr).deriv

section AnnularDarboux

variable [Nontrivial E] [CompleteSpace F]

/-- **Annular Euclidean Darboux equation (radial divergence weight form).** If `0 ≤ a` and `f` is
`C²` on `{y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}` with values in a Banach space, then for every
`r ∈ (a, b)`, `d/dr (r ^ (d - 1) • ∂_r M_f(r, x)) = r ^ (d - 1) • M_{Δ f}(r, x)`. -/
theorem hasDerivAt_pow_mul_deriv_sphericalMean_of_contDiffOn_annulus {f : E → F} {x : E}
    {a b r : ℝ} (ha : 0 ≤ a) (hf : ContDiffOn ℝ 2 f {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b})
    (hr : r ∈ Ioo a b) :
    HasDerivAt
      (fun s ↦ s ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean f t x) s)
      (r ^ (Module.finrank ℝ E - 1) • sphericalMean (Δ f) r x) r := by
  obtain ⟨α₂, β₁, -, har, hrb, -, g, hg, hM, -, hΔ⟩ :=
    exists_contDiff_eq_sphericalMean_on_annulus ha hr hf
  have hev :
      (fun s ↦ s ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean f t x) s) =ᶠ[𝓝 r]
        fun s ↦ s ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean g t x) s := by
    filter_upwards [Ioo_mem_nhds har hrb] with s hs
    have hloc : (fun t ↦ sphericalMean f t x) =ᶠ[𝓝 s] fun t ↦ sphericalMean g t x := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact (hM t ht).symm
    rw [hloc.deriv_eq]
  refine ((hasDerivAt_pow_mul_deriv_sphericalMean hg x r).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [hΔ r ⟨har, hrb⟩]

/-- **Punctured Euclidean Darboux equation (radial divergence weight form).** If `f` is `C²` on
`({x}ᶜ : Set E)` with values in a Banach space, then for every `r > 0`,
`d/dr (r ^ (d - 1) • ∂_r M_f(r, x)) = r ^ (d - 1) • M_{Δ f}(r, x)`. -/
theorem hasDerivAt_pow_mul_deriv_sphericalMean_of_contDiffOn_compl {f : E → F} {x : E}
    (hf : ContDiffOn ℝ 2 f ({x}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) :
    HasDerivAt
      (fun s ↦ s ^ (Module.finrank ℝ E - 1) • deriv (fun t ↦ sphericalMean f t x) s)
      (r ^ (Module.finrank ℝ E - 1) • sphericalMean (Δ f) r x) r :=
  hasDerivAt_pow_mul_deriv_sphericalMean_of_contDiffOn_annulus le_rfl
    (hf.mono annulus_zero_subset_compl) ⟨hr, lt_add_one r⟩

/-- **Annular Euclidean Darboux equation (classical singular form).** For `0 ≤ a`,
`f ∈ C²({a < ‖y - x‖ < b}, F)`, and `r ∈ (a, b)`,
`∂_r² M_f(r, x) + ((d - 1) / r) • ∂_r M_f(r, x) = M_{Δ f}(r, x)`. -/
theorem deriv_deriv_sphericalMean_add_of_contDiffOn_annulus {f : E → F} {x : E} {a b r : ℝ}
    (ha : 0 ≤ a) (hf : ContDiffOn ℝ 2 f {y : E | a < ‖y - x‖ ∧ ‖y - x‖ < b}) (hr : r ∈ Ioo a b) :
    deriv (deriv (fun s ↦ sphericalMean f s x)) r +
      (((Module.finrank ℝ E : ℝ) - 1) / r) • deriv (fun s ↦ sphericalMean f s x) r =
      sphericalMean (Δ f) r x := by
  obtain ⟨α₂, β₁, -, har, hrb, -, g, hg, hM, -, hΔ⟩ :=
    exists_contDiff_eq_sphericalMean_on_annulus ha hr hf
  have hloc : (fun s ↦ sphericalMean f s x) =ᶠ[𝓝 r] fun s ↦ sphericalMean g s x := by
    filter_upwards [Ioo_mem_nhds har hrb] with s hs
    exact (hM s hs).symm
  have hloc_d : deriv (fun s ↦ sphericalMean f s x) =ᶠ[𝓝 r]
      deriv (fun s ↦ sphericalMean g s x) := by
    filter_upwards [Ioo_mem_nhds har hrb] with s hs
    have hs' : (fun t ↦ sphericalMean f t x) =ᶠ[𝓝 s] fun t ↦ sphericalMean g t x := by
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht
      exact (hM t ht).symm
    exact hs'.deriv_eq
  rw [hloc_d.deriv_eq, hloc.deriv_eq,
    deriv_deriv_sphericalMean_add hg x (ha.trans_lt hr.1).ne', hΔ r ⟨har, hrb⟩]

/-- **Punctured Euclidean Darboux equation (classical singular form).** For `f ∈ C²({x}ᶜ, F)`
and `r > 0`, `∂_r² M_f(r, x) + ((d - 1) / r) • ∂_r M_f(r, x) = M_{Δ f}(r, x)`. -/
theorem deriv_deriv_sphericalMean_add_of_contDiffOn_compl {f : E → F} {x : E}
    (hf : ContDiffOn ℝ 2 f ({x}ᶜ : Set E)) {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s ↦ sphericalMean f s x)) r +
      (((Module.finrank ℝ E : ℝ) - 1) / r) • deriv (fun s ↦ sphericalMean f s x) r =
      sphericalMean (Δ f) r x :=
  deriv_deriv_sphericalMean_add_of_contDiffOn_annulus le_rfl (hf.mono annulus_zero_subset_compl)
    ⟨hr, lt_add_one r⟩

end AnnularDarboux

end AnnularAndPunctured

/-! ### Origin limit and radial continuity -/

section Continuity

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- **Origin limit of the spherical mean.** If `f` is continuous at `x` and `θ ↦ f (x + r • θ)`
is `toSphere`-a.e. strongly measurable for `r` near `0`, then
`Tendsto (fun r ↦ sphericalMean f r x) (𝓝 0) (𝓝 (f x))`. -/
theorem tendsto_sphericalMean_zero_of_continuousAt [Nontrivial E] [CompleteSpace F]
    {f : E → F} {x : E} (hf : ContinuousAt f x)
    (hf_meas : ∀ᶠ r in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
        (volume : Measure E).toSphere) :
    Tendsto (fun r ↦ sphericalMean f r x) (𝓝 0) (𝓝 (f x)) := by
  have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
  have hvol_pos : 0 < (volume : Measure E).toSphere.real univ := measureReal_univ_pos
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hf (ε / 2) (half_pos hε))
  filter_upwards [hf_meas, Metric.ball_mem_nhds (0 : ℝ) hδ] with r hr_meas hr_ball
  have hr_abs : |r| < δ := by simpa [Real.dist_eq] using hr_ball
  have hpt : ∀ θ : sphere (0 : E) 1, ‖f (x + r • (θ : E)) - f x‖ ≤ ε / 2 := fun θ ↦ by
    have hdist : dist (x + r • (θ : E)) x < δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
        Real.norm_eq_abs]
      exact hr_abs
    rw [← dist_eq_norm]
    exact (hball (mem_ball.mpr hdist)).le
  have hint : Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere := by
    refine Integrable.of_bound hr_meas (‖f x‖ + ε / 2) (ae_of_all _ fun θ ↦ ?_)
    calc ‖f (x + r • (θ : E))‖
        = ‖(f (x + r • (θ : E)) - f x) + f x‖ := by rw [sub_add_cancel]
      _ ≤ ‖f (x + r • (θ : E)) - f x‖ + ‖f x‖ := norm_add_le _ _
      _ ≤ ε / 2 + ‖f x‖ := add_le_add (hpt θ) le_rfl
      _ = ‖f x‖ + ε / 2 := add_comm _ _
  have hsub : sphericalMean f r x - f x =
      ((volume : Measure E).toSphere.real univ)⁻¹ •
        ∫ θ : sphere (0 : E) 1, (f (x + r • (θ : E)) - f x) ∂(volume : Measure E).toSphere := by
    conv_lhs => rw [← sphericalMean_const (E := E) (f x) r x, sphericalMean_def, sphericalMean_def,
      ← average_fun_sub hint (integrable_const _), average_eq]
  rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvol_pos.le)]
  calc ((volume : Measure E).toSphere.real univ)⁻¹ *
        ‖∫ θ : sphere (0 : E) 1, (f (x + r • (θ : E)) - f x) ∂(volume : Measure E).toSphere‖
      ≤ ((volume : Measure E).toSphere.real univ)⁻¹ *
          ((ε / 2) * (volume : Measure E).toSphere.real univ) := by
        gcongr
        exact norm_integral_le_of_norm_le_const (ae_of_all _ fun θ ↦ hpt θ)
    _ = ε / 2 := by rw [mul_comm, mul_assoc, mul_inv_cancel₀ hvol_pos.ne', mul_one]
    _ < ε := half_lt_self hε

/-- **Closed-interval continuity of the spherical mean.** If `f` is continuous on `closedBall x R`,
then `r ↦ sphericalMean f r x` is continuous on `Icc 0 R`. -/
theorem continuousOn_sphericalMean_Icc_of_continuousOn {f : E → F} {x : E} {R : ℝ}
    (hf : ContinuousOn f (closedBall x R)) :
    ContinuousOn (fun r ↦ sphericalMean f r x) (Icc 0 R) := by
  have hg : ContinuousOn (fun y : E ↦ f (x + y)) (closedBall (0 : E) R) :=
    hf.comp (continuous_const.add continuous_id).continuousOn fun y hy ↦ by
      simpa [mem_closedBall, dist_eq_norm] using hy
  have hint := hg.integral_toSphere_smul (μ := (volume : Measure E))
  have hfun : (fun r ↦ sphericalMean f r x) =
      fun r ↦ ((volume : Measure E).toSphere.real univ)⁻¹ •
        ∫ u : sphere (0 : E) 1, f (x + r • (u : E)) ∂(volume : Measure E).toSphere :=
    funext fun r ↦ sphericalMean_eq_integral f r x
  rw [hfun]
  exact continuousOn_const.smul hint

/-- **Global radial continuity of the spherical mean.** If `f` is continuous on `E`, then
`r ↦ sphericalMean f r x` is continuous on `ℝ`. -/
theorem continuous_sphericalMean_of_continuous {f : E → F} {x : E} (hf : Continuous f) :
    Continuous (fun r ↦ sphericalMean f r x) := by
  rw [continuous_iff_continuousAt]
  intro r
  have hIcc : ContinuousOn (fun s ↦ sphericalMean f s x) (Icc 0 (|r| + 1)) :=
    continuousOn_sphericalMean_Icc_of_continuousOn hf.continuousOn
  have hcomp : ContinuousOn (fun s : ℝ ↦ sphericalMean f |s| x) (ball r 1) := by
    refine hIcc.comp continuous_abs.continuousOn fun s hs ↦ ⟨abs_nonneg s, ?_⟩
    have hsr : |s - r| < 1 := by simpa [Real.dist_eq] using hs
    linarith [abs_sub_abs_le_abs_sub s r]
  have hEq : (fun s ↦ sphericalMean f s x) = fun s ↦ sphericalMean f |s| x := funext fun s ↦ by
    rcases le_total 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_nonpos hs, sphericalMean_neg_radius]
  rw [hEq]
  exact hcomp.continuousAt (ball_mem_nhds r one_pos)

end Continuity

/-! ### Superharmonic spherical-mean monotonicity (`F = ℝ`, `dim_ℝ E ≥ 2`) -/

section SuperharmonicMonotonicity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A function `C²` on `ball x R \ {x}` and continuous at `x` is continuous on `ball x R`. -/
private lemma continuousOn_ball_of_contDiffOn_sdiff_singleton {f : E → ℝ} {x : E} {R : ℝ}
    (hf : ContDiffOn ℝ 2 f (ball x R \ {x})) (hfc : ContinuousAt f x) :
    ContinuousOn f (ball x R) := by
  intro y hy
  rcases eq_or_ne y x with rfl | hne
  · exact hfc.continuousWithinAt
  · exact (hf.continuousOn.continuousAt
      ((isOpen_ball.sdiff isClosed_singleton).mem_nhds ⟨hy, hne⟩)).continuousWithinAt

/-- **Antitonicity of the weighted radial derivative of a superharmonic spherical mean on a
punctured ball.** For `f ∈ C²(ball x R \ {x}, ℝ)` with `Δ f ≤ 0` on `ball x R \ {x}`,
`r ↦ r ^ (dim_ℝ E - 1) * ∂_r M_f(r, x)` is antitone on `(0, R)`. -/
theorem antitoneOn_pow_mul_deriv_sphericalMean_of_laplacian_nonpos [Nontrivial E]
    {f : E → ℝ} {x : E} {R : ℝ}
    (hf : ContDiffOn ℝ 2 f (ball x R \ {x})) (hΔ : ∀ y ∈ ball x R \ {x}, Δ f y ≤ 0) :
    AntitoneOn
      (fun r ↦ r ^ (Module.finrank ℝ E - 1) * deriv (fun s ↦ sphericalMean f s x) r)
      (Ioo 0 R) := by
  have hf_ann : ContDiffOn ℝ 2 f {y : E | (0 : ℝ) < ‖y - x‖ ∧ ‖y - x‖ < R} :=
    hf.mono annulus_zero_subset_ball_sdiff_singleton
  let w : ℝ → ℝ := fun r ↦ r ^ (Module.finrank ℝ E - 1) * deriv (fun s ↦ sphericalMean f s x) r
  have hw_deriv : ∀ r ∈ Ioo 0 R,
      HasDerivAt w (r ^ (Module.finrank ℝ E - 1) * sphericalMean (Δ f) r x) r := fun r hr ↦ by
    simpa only [smul_eq_mul] using
      hasDerivAt_pow_mul_deriv_sphericalMean_of_contDiffOn_annulus le_rfl hf_ann hr
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioo 0 R)
    (fun r hr ↦ (hw_deriv r hr).continuousAt.continuousWithinAt)
    (fun r hr ↦ (hw_deriv r (interior_subset hr)).hasDerivWithinAt) fun r hr ↦ ?_
  have hr' : r ∈ Ioo 0 R := interior_subset hr
  refine mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hr'.1.le _) ?_
  rw [sphericalMean_eq_integral, smul_eq_mul]
  refine mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr measureReal_nonneg) ?_
  refine integral_nonpos fun θ ↦ hΔ (x + r • (θ : E)) ⟨mem_ball.mpr ?_, fun hxy ↦ ?_⟩
  · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_eq_of_mem_sphere θ, mul_one,
      Real.norm_of_nonneg hr'.1.le]
    exact hr'.2
  · have hzero : r • (θ : E) = 0 := by simpa using hxy
    rcases smul_eq_zero.mp hzero with h | h
    · exact hr'.1.ne' h
    · simpa [h] using norm_eq_of_mem_sphere θ

/-- **Nonpositivity of the weighted radial derivative of a superharmonic spherical mean on a
punctured ball.** In dimension `dim_ℝ E ≥ 2`, if `f ∈ C²(ball x R \ {x}, ℝ)` is continuous at `x`
and `Δ f ≤ 0` on `ball x R \ {x}`, then `r ^ (dim_ℝ E - 1) * ∂_r M_f(r, x) ≤ 0` for all
`r ∈ (0, R)`. -/
theorem pow_mul_deriv_sphericalMean_nonpos_of_laplacian_nonpos (hd : 2 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {x : E} {R : ℝ} (hf : ContDiffOn ℝ 2 f (ball x R \ {x}))
    (hfc : ContinuousAt f x) (hΔ : ∀ y ∈ ball x R \ {x}, Δ f y ≤ 0) :
    ∀ r ∈ Ioo 0 R,
      r ^ (Module.finrank ℝ E - 1) * deriv (fun s ↦ sphericalMean f s x) r ≤ 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  intro r hr
  by_contra! hpos
  let d : ℕ := Module.finrank ℝ E
  let M : ℝ → ℝ := fun s ↦ sphericalMean f s x
  let w : ℝ → ℝ := fun s ↦ s ^ (d - 1) * deriv M s
  have hanti : AntitoneOn w (Ioo 0 R) :=
    antitoneOn_pow_mul_deriv_sphericalMean_of_laplacian_nonpos hf hΔ
  have hf_ann : ContDiffOn ℝ 2 f {y : E | (0 : ℝ) < ‖y - x‖ ∧ ‖y - x‖ < R} :=
    hf.mono annulus_zero_subset_ball_sdiff_singleton
  have hM2 : ContDiffOn ℝ 2 M (Ioo 0 R) := sphericalMean_contDiffOn_Ioo le_rfl hf_ann
  have hM_diff : ∀ s ∈ Ioo 0 R, HasDerivAt M (deriv M s) s := fun s hs ↦
    ((hM2.contDiffAt (isOpen_Ioo.mem_nhds hs)).differentiableAt (by norm_num)).hasDerivAt
  have hM'cont : ContinuousOn (deriv M) (Ioo 0 R) := by
    have hfd := (hM2.continuousOn_fderiv_of_isOpen isOpen_Ioo (by norm_num)).clm_apply
      (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo 0 R))
    refine hfd.congr fun s _ ↦ ?_
    simp
  let c : ℝ := w r / r ^ (d - 2)
  have hc : 0 < c := div_pos hpos (pow_pos hr.1 _)
  have hM_Icc : ContinuousOn M (Icc 0 r) :=
    continuousOn_sphericalMean_Icc_of_continuousOn
      ((continuousOn_ball_of_contDiffOn_sdiff_singleton hf hfc).mono
        (closedBall_subset_ball hr.2))
  have hM_lim : Tendsto (fun ε ↦ M r - M ε) (𝓝[>] 0) (𝓝 (M r - M 0)) := by
    have h0 : Tendsto M (𝓝[>] 0) (𝓝 (M 0)) :=
      (hM_Icc 0 ⟨le_rfl, hr.1.le⟩).tendsto.mono_left
        (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT hr.1) Ioo_subset_Icc_self))
    exact tendsto_const_nhds.sub h0
  have hlog_top : Tendsto (fun ε ↦ c * (Real.log r - Real.log ε)) (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hlog_bot : Tendsto Real.log (𝓝[>] 0) atBot :=
      Real.tendsto_log_nhdsNE_zero.mono_left (nhdsWithin_mono 0 fun _ h ↦ h.ne')
    have hneg : Tendsto (fun ε ↦ -Real.log ε) (𝓝[>] 0) atTop :=
      tendsto_neg_atBot_atTop.comp hlog_bot
    filter_upwards [(Filter.tendsto_atTop.mp hneg) (B / c - Real.log r)] with ε hε
    have hle : B / c ≤ Real.log r - Real.log ε := by linarith
    exact (div_le_iff₀' hc).mp hle
  have hev_all := Filter.Eventually.and (Ioo_mem_nhdsGT hr.1)
    ((hM_lim.eventually (gt_mem_nhds (lt_add_one (M r - M 0)))).and
      (hlog_top.eventually_gt_atTop (M r - M 0 + 1)))
  obtain ⟨ε, hε, hMε_lt, hlog_gt⟩ := hev_all.exists
  have hIcc_sub : Icc ε r ⊆ Ioo 0 R := fun s hs ↦
    ⟨hε.1.trans_le hs.1, hs.2.trans_lt hr.2⟩
  have hi_inv : IntervalIntegrable (fun s : ℝ ↦ c * s⁻¹) volume ε r :=
    (continuousOn_const.mul (continuousOn_inv₀.mono fun s hs ↦ by
      rw [uIcc_of_le hε.2.le] at hs; exact (hε.1.trans_le hs.1).ne')).intervalIntegrable
  have hi_M : IntervalIntegrable (deriv M) volume ε r :=
    (hM'cont.mono (by rw [uIcc_of_le hε.2.le]; exact hIcc_sub)).intervalIntegrable
  have hmono_int : ∫ s in ε..r, c * s⁻¹ ≤ ∫ s in ε..r, deriv M s := by
    refine intervalIntegral.integral_mono_on hε.2.le hi_inv hi_M fun s hs ↦ ?_
    have hs0 : 0 < s := hε.1.trans_le hs.1
    have hsR : s ∈ Ioo 0 R := hIcc_sub hs
    have hws : w r ≤ w s := hanti hsR hr hs.2
    have hpow_split : s ^ (d - 1) = s * s ^ (d - 2) := by
      have hd1 : d - 1 = (d - 2) + 1 := by omega
      rw [hd1, pow_succ']
    have hpow_le : s ^ (d - 1) ≤ s * r ^ (d - 2) := by
      rw [hpow_split]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0.le hs.2 _) hs0.le
    have hpow_pos : 0 < s ^ (d - 1) := pow_pos hs0 _
    calc c * s⁻¹ = w r / (s * r ^ (d - 2)) := by dsimp [c]; ring
      _ ≤ w r / s ^ (d - 1) := div_le_div_of_nonneg_left hpos.le hpow_pos hpow_le
      _ ≤ w s / s ^ (d - 1) := div_le_div_of_nonneg_right hws hpow_pos.le
      _ = deriv M s := by dsimp [w]; rw [mul_div_cancel_left₀ _ hpow_pos.ne']
  have hLHS : ∫ s in ε..r, c * s⁻¹ = c * (Real.log r - Real.log ε) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hε.1 hr.1,
      Real.log_div hr.1.ne' hε.1.ne']
  have hRHS : ∫ s in ε..r, deriv M s = M r - M ε :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hM_diff s (hIcc_sub (by rwa [uIcc_of_le hε.2.le] at hs))) hi_M
  linarith

/-- **Antitonicity of the spherical mean of a superharmonic function on a ball.** In dimension
`dim_ℝ E ≥ 2`, if `f ∈ C²(ball x R \ {x}, ℝ)` is continuous at `x` and `Δ f ≤ 0` on
`ball x R \ {x}`, then `r ↦ sphericalMean f r x` is antitone on `[0, R)`. -/
theorem antitoneOn_sphericalMean_of_laplacian_nonpos (hd : 2 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {x : E} {R : ℝ} (hf : ContDiffOn ℝ 2 f (ball x R \ {x}))
    (hfc : ContinuousAt f x) (hΔ : ∀ y ∈ ball x R \ {x}, Δ f y ≤ 0) :
    AntitoneOn (fun r ↦ sphericalMean f r x) (Ico 0 R) := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hf_cont : ContinuousOn f (ball x R) :=
    continuousOn_ball_of_contDiffOn_sdiff_singleton hf hfc
  have hf_ann : ContDiffOn ℝ 2 f {y : E | (0 : ℝ) < ‖y - x‖ ∧ ‖y - x‖ < R} :=
    hf.mono annulus_zero_subset_ball_sdiff_singleton
  have hM2 : ContDiffOn ℝ 2 (fun s ↦ sphericalMean f s x) (Ioo 0 R) :=
    sphericalMean_contDiffOn_Ioo le_rfl hf_ann
  have hcont : ContinuousOn (fun s ↦ sphericalMean f s x) (Ico 0 R) := by
    intro r hr
    let r' : ℝ := (r + R) / 2
    have hrr' : r < r' := by dsimp [r']; linarith [hr.2]
    have hr'R : r' < R := by dsimp [r']; linarith [hr.2]
    have hIcc : ContinuousOn (fun s ↦ sphericalMean f s x) (Icc 0 r') :=
      continuousOn_sphericalMean_Icc_of_continuousOn (hf_cont.mono (closedBall_subset_ball hr'R))
    have hnhds : Icc 0 r' ∈ 𝓝[Ico 0 R] r :=
      mem_nhdsWithin.mpr ⟨Iio r', isOpen_Iio, hrr', fun s hs ↦ ⟨hs.2.1, hs.1.le⟩⟩
    exact ContinuousWithinAt.mono_of_mem_nhdsWithin (hIcc r ⟨hr.1, hrr'.le⟩) hnhds
  refine antitoneOn_of_deriv_nonpos (convex_Ico 0 R) hcont
    (fun r hr ↦ by
      rw [interior_Ico] at hr
      exact ((hM2.contDiffAt (isOpen_Ioo.mem_nhds hr)).differentiableAt
        (by norm_num)).differentiableWithinAt)
    fun r hr ↦ ?_
  rw [interior_Ico] at hr
  have hle := pow_mul_deriv_sphericalMean_nonpos_of_laplacian_nonpos hd hf hfc hΔ r hr
  exact nonpos_of_mul_nonpos_right hle (pow_pos hr.1 _)

/-- **Center-value bound for superharmonic functions on a ball.** Under the hypotheses of
`InnerProductSpace.antitoneOn_sphericalMean_of_laplacian_nonpos`,
`sphericalMean f r x ≤ f x` for every `r ∈ [0, R)`. -/
theorem sphericalMean_le_of_laplacian_nonpos (hd : 2 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {x : E} {R : ℝ} (hf : ContDiffOn ℝ 2 f (ball x R \ {x}))
    (hfc : ContinuousAt f x) (hΔ : ∀ y ∈ ball x R \ {x}, Δ f y ≤ 0)
    {r : ℝ} (hr : r ∈ Ico 0 R) :
    sphericalMean f r x ≤ f x := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) (by omega)
  have hanti := antitoneOn_sphericalMean_of_laplacian_nonpos hd hf hfc hΔ
  exact (hanti ⟨le_rfl, hr.1.trans_lt hr.2⟩ hr hr.1).trans_eq (sphericalMean_zero_radius f x)

/-- **Global punctured antitonicity of the weighted radial derivative.** For `f ∈ C²({x}ᶜ, ℝ)`
with `Δ f ≤ 0` on `{x}ᶜ`, `r ↦ r ^ (dim_ℝ E - 1) * ∂_r M_f(r, x)` is antitone on `(0, ∞)`. -/
theorem antitoneOn_pow_mul_deriv_sphericalMean_of_laplacian_nonpos_compl [Nontrivial E]
    {f : E → ℝ} {x : E} (hf : ContDiffOn ℝ 2 f ({x}ᶜ : Set E))
    (hΔ : ∀ y ∈ ({x}ᶜ : Set E), Δ f y ≤ 0) :
    AntitoneOn
      (fun r ↦ r ^ (Module.finrank ℝ E - 1) * deriv (fun s ↦ sphericalMean f s x) r)
      (Ioi 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  refine antitoneOn_pow_mul_deriv_sphericalMean_of_laplacian_nonpos (R := r₂ + 1)
    (hf.mono fun _ hy ↦ hy.2) (fun y hy ↦ hΔ y hy.2)
    ⟨hr₁, hle.trans_lt (lt_add_one r₂)⟩ ⟨hr₂, lt_add_one r₂⟩ hle

/-- **Global punctured nonpositivity of the weighted radial derivative.** In dimension
`dim_ℝ E ≥ 2`, for `f ∈ C²({x}ᶜ, ℝ)` continuous at `x` with `Δ f ≤ 0` on `{x}ᶜ`,
`r ^ (dim_ℝ E - 1) * ∂_r M_f(r, x) ≤ 0` for all `r > 0`. -/
theorem pow_mul_deriv_sphericalMean_nonpos_of_laplacian_nonpos_compl
    (hd : 2 ≤ Module.finrank ℝ E) {f : E → ℝ} {x : E}
    (hf : ContDiffOn ℝ 2 f ({x}ᶜ : Set E)) (hfc : ContinuousAt f x)
    (hΔ : ∀ y ∈ ({x}ᶜ : Set E), Δ f y ≤ 0) :
    ∀ r ∈ Ioi 0,
      r ^ (Module.finrank ℝ E - 1) * deriv (fun s ↦ sphericalMean f s x) r ≤ 0 := by
  intro r hr
  exact pow_mul_deriv_sphericalMean_nonpos_of_laplacian_nonpos hd (R := r + 1)
    (hf.mono fun _ hy ↦ hy.2) hfc (fun y hy ↦ hΔ y hy.2) r ⟨hr, lt_add_one r⟩

/-- **Global punctured antitonicity of the spherical mean.** In dimension `dim_ℝ E ≥ 2`, for
`f ∈ C²({x}ᶜ, ℝ)` continuous at `x` with `Δ f ≤ 0` on `{x}ᶜ`, `r ↦ sphericalMean f r x` is
antitone on `[0, ∞)`. -/
theorem antitoneOn_sphericalMean_of_laplacian_nonpos_compl (hd : 2 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {x : E} (hf : ContDiffOn ℝ 2 f ({x}ᶜ : Set E)) (hfc : ContinuousAt f x)
    (hΔ : ∀ y ∈ ({x}ᶜ : Set E), Δ f y ≤ 0) :
    AntitoneOn (fun r ↦ sphericalMean f r x) (Ici 0) := by
  intro r₁ hr₁ r₂ hr₂ hle
  exact antitoneOn_sphericalMean_of_laplacian_nonpos hd (R := r₂ + 1)
    (hf.mono fun _ hy ↦ hy.2) hfc (fun y hy ↦ hΔ y hy.2)
    ⟨hr₁, hle.trans_lt (lt_add_one r₂)⟩ ⟨hr₂, lt_add_one r₂⟩ hle

/-- **Global punctured center-value bound for superharmonic functions.** Under the hypotheses of
`InnerProductSpace.antitoneOn_sphericalMean_of_laplacian_nonpos_compl`,
`sphericalMean f r x ≤ f x` for every `r ≥ 0`. -/
theorem sphericalMean_le_of_laplacian_nonpos_compl (hd : 2 ≤ Module.finrank ℝ E)
    {f : E → ℝ} {x : E} (hf : ContDiffOn ℝ 2 f ({x}ᶜ : Set E)) (hfc : ContinuousAt f x)
    (hΔ : ∀ y ∈ ({x}ᶜ : Set E), Δ f y ≤ 0) {r : ℝ} (hr : 0 ≤ r) :
    sphericalMean f r x ≤ f x :=
  sphericalMean_le_of_laplacian_nonpos hd (R := r + 1)
    (hf.mono fun _ hy ↦ hy.2) hfc (fun y hy ↦ hΔ y hy.2) ⟨hr, lt_add_one r⟩

end SuperharmonicMonotonicity

/-! ### Spherical-mean Jensen inequalities -/

section Jensen

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

/-- **Spherical-mean Jensen inequality (convex case).** If `g : ℝ → ℝ` is convex and continuous on
a closed set `s : Set ℝ`, and `θ ↦ f (x + r • θ)` is continuous on `sphere (0 : E) 1` with values
in `s`, then `g (sphericalMean f r x) ≤ sphericalMean (g ∘ f) r x`. -/
theorem convexOn_map_sphericalMean_le {s : Set ℝ} {g : ℝ → ℝ} {f : E → ℝ} {r : ℝ} {x : E}
    (hsc : IsClosed s) (hg : ConvexOn ℝ s g) (hgc : ContinuousOn g s)
    (hf_cont : Continuous (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))))
    (hf_mem : ∀ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∈ s) :
    g (sphericalMean f r x) ≤ sphericalMean (g ∘ f) r x := by
  have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
  have hfi : Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (g ∘ fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere :=
    (hgc.comp_continuous hf_cont hf_mem).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simpa only [sphericalMean_def, Function.comp_def] using
    hg.map_average_le hgc hsc (ae_of_all _ hf_mem) hfi hgi

/-- **Spherical-mean Jensen inequality (concave case).** If `g : ℝ → ℝ` is concave and continuous
on a closed set `s : Set ℝ`, and `θ ↦ f (x + r • θ)` is continuous on `sphere (0 : E) 1` with
values in `s`, then `sphericalMean (g ∘ f) r x ≤ g (sphericalMean f r x)`. -/
theorem concaveOn_le_map_sphericalMean {s : Set ℝ} {g : ℝ → ℝ} {f : E → ℝ} {r : ℝ} {x : E}
    (hsc : IsClosed s) (hg : ConcaveOn ℝ s g) (hgc : ContinuousOn g s)
    (hf_cont : Continuous (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E))))
    (hf_mem : ∀ θ : sphere (0 : E) 1, f (x + r • (θ : E)) ∈ s) :
    sphericalMean (g ∘ f) r x ≤ g (sphericalMean f r x) := by
  have : NeZero (volume : Measure E).toSphere := ⟨(volume : Measure E).toSphere_ne_zero⟩
  have hfi : Integrable (fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere :=
    hf_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hgi : Integrable (g ∘ fun θ : sphere (0 : E) 1 ↦ f (x + r • (θ : E)))
      (volume : Measure E).toSphere :=
    (hgc.comp_continuous hf_cont hf_mem).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simpa only [sphericalMean_def, Function.comp_def] using
    hg.le_map_average hgc hsc (ae_of_all _ hf_mem) hfi hgi

end Jensen

/-! ### Positive and sharpness witnesses -/

section Witness

/-- **Three-dimensional punctured Newtonian potential witness.** On `EuclideanSpace ℝ (Fin 3)`,
`u y = ‖y‖ ^ (-1 : ℝ)` is `C²` and harmonic on `{0}ᶜ`, with `M_u(r, 0) = r⁻¹` and
`r ^ 2 * ∂_r M_u(r, 0) = -1` for all `r > 0`. In particular, `r ↦ r ^ 2 * ∂_r M_u(r, 0)` is
antitone on `(0, ∞)`, whereas `u 0 = 0 < 1 = M_u(1, 0)` shows that continuity at the center cannot
be omitted in `InnerProductSpace.sphericalMean_le_of_laplacian_nonpos_compl`. -/
theorem newtonian_punctured_witness_fin3 :
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ (-1 : ℝ)
    ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) ∧
      (∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), Δ u y = 0) ∧
      (∀ r > 0, sphericalMean u r 0 = r⁻¹ ∧
        r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) - 1) *
          deriv (fun s ↦ sphericalMean u s 0) r = -1) ∧
      u 0 < sphericalMean u 1 0 := by
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ (-1 : ℝ)
  have hcd : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun y hy ↦
    ((contDiffAt_norm ℝ hy).rpow_const_of_ne (norm_ne_zero_iff.mpr hy)).contDiffWithinAt
  have hΔ : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))), Δ u y = 0 := fun y hy ↦ by
    rw [show u = fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ) from rfl,
      laplacian_norm_rpow_of_ne (-1) hy, finrank_euclideanSpace_fin]
    norm_num
  have hmean : ∀ r > 0, sphericalMean u r 0 = r⁻¹ := fun r hr ↦ by
    have hconst : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦ u (0 + r • (θ : _))) =
        fun _ ↦ r⁻¹ := funext fun θ ↦ by
      simp [u, norm_smul, norm_eq_of_mem_sphere θ, Real.norm_of_nonneg hr.le, Real.rpow_neg_one]
    rw [sphericalMean_def]
    simp_rw [hconst]
    simpa [sphericalMean_def] using sphericalMean_const (E := EuclideanSpace ℝ (Fin 3)) r⁻¹ r 0
  refine ⟨hcd, hΔ, fun r hr ↦ ⟨hmean r hr, ?_⟩, ?_⟩
  · have hev : (fun s ↦ sphericalMean u s 0) =ᶠ[𝓝 r] fun s ↦ s⁻¹ := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hmean s hs
    have hderiv : deriv (fun s ↦ sphericalMean u s 0) r = -(r ^ 2)⁻¹ := by
      rw [hev.deriv_eq, (hasDerivAt_inv hr.ne').deriv, neg_inv]
    rw [finrank_euclideanSpace_fin, hderiv]
    norm_num
    field_simp [hr.ne']
  · rw [hmean 1 one_pos]
    simp

/-- **Three-dimensional ball non-vacuity witness.** Centered at `x = EuclideanSpace.single 0 1`
in `EuclideanSpace ℝ (Fin 3)`, `u y = ‖y‖ ^ (-1 : ℝ)` satisfies all hypotheses of
`InnerProductSpace.sphericalMean_le_of_laplacian_nonpos` and
`InnerProductSpace.antitoneOn_sphericalMean_of_laplacian_nonpos` on `ball x 1`, yielding
`sphericalMean u r x ≤ u x` for all `r ∈ [0, 1)`. -/
theorem newtonian_ball_witness_fin3 :
    let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ (-1 : ℝ)
    ContDiffOn ℝ 2 u (ball x 1 \ {x}) ∧ ContinuousAt u x ∧
      (∀ y ∈ ball x 1 \ {x}, Δ u y ≤ 0) ∧
      ∀ r ∈ Ico (0 : ℝ) 1, sphericalMean u r x ≤ u x := by
  let x : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let u : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ (-1 : ℝ)
  have hx : x ≠ 0 := by
    intro h
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    simp [x] at this
  have hxnorm : ‖x‖ = 1 := by simp [x]
  have hsub : ball x 1 \ {x} ⊆ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3))) := fun y hy hy0 ↦ by
    have hlt : dist y x < 1 := mem_ball.mp hy.1
    rw [hy0, dist_zero_left, hxnorm] at hlt
    exact lt_irrefl 1 hlt
  have hcd : ContDiffOn ℝ 2 u (ball x 1 \ {x}) := fun y hy ↦
    ((contDiffAt_norm ℝ (hsub hy)).rpow_const_of_ne
      (norm_ne_zero_iff.mpr (hsub hy))).contDiffWithinAt
  have hcont : ContinuousAt u x :=
    continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hx))
  have hΔ : ∀ y ∈ ball x 1 \ {x}, Δ u y ≤ 0 := fun y hy ↦ by
    have hy0 : y ≠ 0 := hsub hy
    rw [show u = fun z : EuclideanSpace ℝ (Fin 3) ↦ ‖z‖ ^ (-1 : ℝ) from rfl,
      laplacian_norm_rpow_of_ne (-1) hy0, finrank_euclideanSpace_fin]
    norm_num
  have hdim : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    rw [finrank_euclideanSpace_fin]; norm_num
  exact ⟨hcd, hcont, hΔ, fun r hr ↦ sphericalMean_le_of_laplacian_nonpos hdim hcd hcont hΔ hr⟩

/-- **One-dimensional sharpness witness for `2 ≤ dim_ℝ E`.** On `EuclideanSpace ℝ (Fin 1)`
(which is nontrivial of dimension `1 < 2`), `u y = ‖y‖` satisfies `u ∈ C²({0}ᶜ)`,
`ContinuousAt u 0`, and `Δ u = 0 ≤ 0` on `{0}ᶜ`, yet `M_u(r, 0) = r` for `r > 0`, so
`r ^ (1 - 1) * ∂_r M_u(r, 0) = 1 > 0` and `u 0 = 0 < 1 = M_u(1, 0) < 2 = M_u(2, 0)`. Thus the
dimension lower bound `2 ≤ Module.finrank ℝ E` in
`InnerProductSpace.pow_mul_deriv_sphericalMean_nonpos_of_laplacian_nonpos_compl`,
`InnerProductSpace.antitoneOn_sphericalMean_of_laplacian_nonpos_compl`, and
`InnerProductSpace.sphericalMean_le_of_laplacian_nonpos_compl` is sharp. -/
theorem norm_sharpness_witness_fin1 :
    let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖
    ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) ∧ ContinuousAt u 0 ∧
      (∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))), Δ u y = 0) ∧
      (∀ r > 0, sphericalMean u r 0 = r ∧
        r ^ (Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) - 1) *
          deriv (fun s ↦ sphericalMean u s 0) r = 1) ∧
      u 0 < sphericalMean u 1 0 ∧ sphericalMean u 1 0 < sphericalMean u 2 0 := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖
  have hcd : ContDiffOn ℝ 2 u ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))) := fun y hy ↦
    (contDiffAt_norm ℝ hy).contDiffWithinAt
  have hΔ : ∀ y ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 1))), Δ u y = 0 := fun y hy ↦ by
    have hpow : (fun z : EuclideanSpace ℝ (Fin 1) ↦ ‖z‖ ^ (1 : ℝ)) = u :=
      funext fun z ↦ Real.rpow_one ‖z‖
    have h := laplacian_norm_rpow_of_ne (1 : ℝ) hy
    rw [hpow, finrank_euclideanSpace_fin] at h
    norm_num at h
    exact h
  have hmean : ∀ r > 0, sphericalMean u r 0 = r := fun r hr ↦ by
    have hconst : (fun θ : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 ↦ u (0 + r • (θ : _))) =
        fun _ ↦ r := funext fun θ ↦ by
      simp [u, norm_smul, norm_eq_of_mem_sphere θ, Real.norm_of_nonneg hr.le]
    rw [sphericalMean_def]
    simp_rw [hconst]
    simpa [sphericalMean_def] using sphericalMean_const (E := EuclideanSpace ℝ (Fin 1)) r r 0
  refine ⟨hcd, continuous_norm.continuousAt, hΔ, fun r hr ↦ ⟨hmean r hr, ?_⟩, ?_, ?_⟩
  · have hev : (fun s ↦ sphericalMean u s 0) =ᶠ[𝓝 r] id := by
      filter_upwards [Ioi_mem_nhds hr] with s hs
      exact hmean s hs
    rw [hev.deriv_eq, deriv_id, finrank_euclideanSpace_fin]
    norm_num
  · rw [hmean 1 one_pos]; simp
  · rw [hmean 1 one_pos, hmean 2 two_pos]; norm_num

end Witness

end InnerProductSpace
