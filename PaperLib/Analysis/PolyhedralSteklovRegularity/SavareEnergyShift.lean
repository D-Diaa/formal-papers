/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PolyhedralSteklovRegularity.SobolevScale
public import PaperLib.Analysis.PolyhedralSteklovRegularity.VariableSteklov

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.LipschitzDomain.GlobalExtension
import TauCeti.Analysis.Sobolev.W1p.DifferenceQuotient
import TauCeti.Analysis.Sobolev.W1p.Localization
import TauCeti.Analysis.Sobolev.W1p.Translation

/-!
# Savar\'e's Localized Shift-Energy and Boundary-Strip Estimates

Localized translation difference-quotient estimates for the variable-coefficient Robin/Steklov
source operator `varSteklovSourceSol` on bounded Lipschitz domains, following Savar\'e (1998):

* Translation helpers `W1p.translateL` and localized shift-difference operator `localizedShiftDiffL`
  on `W^{1,2}(\Omega)`.
* Extension-free segment `L^2` value-increment estimate on open subdomains whose shifted segments
  remain inside `\Omega`.
* Shared bilinear-form shift energy inequality retaining the negative boundary-strip term
  `-\alpha_0 \int_{\Sigma_h} \eta \|\nabla u\|^2`.
* Lipschitz boundary chart inward-cone geometry and the boundary-strip trace estimate
  `\|\gamma_\Omega(\delta_h u)\|_{L^2(\partial\Omega)}^2 \le A_0 \|h\| (\int_{\Sigma_h} \eta
  \|\nabla u\|^2 + M \|h\| \|\nabla u\|^2)`.
* Combined `O(\|h\|)` `L^2` gradient-shift bounds on boundary charts (along `inwardCone e L`) and
  on interior subdomains (in all directions).

## Main declarations
* `TauCeti.varSteklovFormL_shift_energy_bound`: shared bilinear-form shift energy inequality.
* `TauCeti.savare_interior_shift_bound`: `O(\|f\|^2 \|h\|)` all-directions gradient-shift bound
  for `varSteklovSourceSol` on an interior subdomain.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ContDiff Distributions ENNReal Gradient InnerProductSpace NNReal
open PaperLib (frontierSurfaceMeasure)

namespace TauCeti

/-! ### Measure-theoretic translation helpers and `localizedShiftDiffL` -/

section ShiftHelpers

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X]

/-- An a.e. property on `Ω` pulls back along right-translation `· + h` on any `U` with
`U + h ⊆ Ω`. -/
theorem ae_comp_add_right_of_mapsTo {U Ω : Set X} {h : X}
    (hUO : MapsTo (· + h) U Ω) {P : X → Prop} (hP : ∀ᵐ y ∂volume.restrict Ω, P y) :
    ∀ᵐ x ∂volume.restrict U, P (x + h) :=
  (((measurePreserving_add_right volume h).restrict_preimage_emb
    (measurableEmbedding_addRight h) Ω).quasiMeasurePreserving.ae hP).filter_mono
    (ae_mono (Measure.restrict_mono_set volume hUO.subset_preimage))

private lemma setIntegral_comp_add_right_eq_image {S : Set X} (hS : MeasurableSet S)
    (h : X) (F : X → ℝ) :
    ∫ x in S, F (x + h) = ∫ y in (· + h) '' S, F y := by
  have hSh : MeasurableSet ((· + h) '' S) :=
    (measurableEmbedding_addRight h).measurableSet_image.2 hS
  rw [← integral_indicator hS, ← integral_indicator hSh,
    ← integral_add_right_eq_self (((· + h) '' S).indicator F) h]
  congr 1
  ext x
  by_cases hx : x ∈ S
  · have hx' : x + h ∈ (· + h) '' S := ⟨x, hx, rfl⟩
    rw [indicator_of_mem hx, indicator_of_mem hx']
  · have hx' : x + h ∉ (· + h) '' S := by
      rintro ⟨z, hz, hzx⟩
      exact hx ((add_right_cancel hzx) ▸ hz)
    rw [indicator_of_notMem hx, indicator_of_notMem hx']

private lemma integrableOn_comp_add_right_of_mapsTo {U Ω : Set X} {h : X}
    (hUO : MapsTo (· + h) U Ω) {F : X → ℝ} (hF : IntegrableOn F Ω volume) :
    IntegrableOn (fun x ↦ F (x + h)) U volume := by
  rw [IntegrableOn, ← memLp_one_iff_integrable] at hF ⊢
  exact hF.comp_add_right_restrict_of_mapsTo hUO

omit [MeasurableSpace X] [BorelSpace X] in
/-- Mean value bound `|η y - η x| ≤ M ‖y - x‖` from a global gradient bound `‖∇ η‖ ≤ M`. -/
theorem abs_sub_le_of_norm_gradient_le {η : X → ℝ} (hη : ContDiff ℝ ∞ η) {M : ℝ}
    (hgηM : ∀ x, ‖∇ η x‖ ≤ M) (x y : X) :
    |η y - η x| ≤ M * ‖y - x‖ := by
  have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := η) (s := univ)
    (fun z _ ↦ (hη.differentiable (by simp)).differentiableAt)
    (fun z _ ↦ by
      have hz := hgηM z
      rwa [_root_.gradient, LinearIsometryEquiv.norm_map] at hz)
    convex_univ (mem_univ x) (mem_univ y)
  rwa [Real.norm_eq_abs] at h1

private lemma integral_sq_value_comp_add_le {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) (u : W1p volume Ω 2) :
    ∫ x in (U : Set X), (W1p.value u (x + h)) ^ 2 ≤ ‖W1p.value u‖ ^ 2 := by
  have hint : IntegrableOn (fun y ↦ (W1p.value u y) ^ 2) (Ω : Set X) volume := by
    have h2 := (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (W1p.value u)).aestronglyMeasurable).1 (Lp.memLp (W1p.value u))
    exact h2.congr (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [setIntegral_comp_add_right_eq_image U.isOpen.measurableSet h (fun y ↦ (W1p.value u y) ^ 2),
    ← W1p.integral_value_sq_eq_norm_value_sq u]
  exact setIntegral_mono_set hint (Eventually.of_forall fun _ ↦ sq_nonneg _)
    (Eventually.of_forall hUO.image_subset)

private lemma integrable_norm_gradient_sq {Ω : Opens X} (u : W1p volume Ω 2) :
    IntegrableOn (fun y ↦ ‖W1p.gradient u y‖ ^ 2) (Ω : Set X) volume :=
  (Lp.memLp (W1p.gradient u)).integrable_norm_pow (by norm_num)

private lemma integral_norm_sq_gradient_comp_add_le {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) (u : W1p volume Ω 2) :
    ∫ x in (U : Set X), ‖W1p.gradient u (x + h)‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
  rw [setIntegral_comp_add_right_eq_image U.isOpen.measurableSet h
    (fun y ↦ ‖W1p.gradient u y‖ ^ 2), ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
  exact setIntegral_mono_set (integrable_norm_gradient_sq u)
    (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hUO.image_subset)

private lemma translate_add {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) (u v : W1p volume Ω 2) :
    W1p.translate hUO (u + v) = W1p.translate hUO u + W1p.translate hUO v := by
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.value_translate_ae hUO (u + v),
    W1p.value_add_ae (W1p.translate hUO u) (W1p.translate hUO v),
    W1p.value_translate_ae hUO u, W1p.value_translate_ae hUO v,
    ae_comp_add_right_of_mapsTo hUO (W1p.value_add_ae u v)]
    with x h1 h2 h3 h4 h5
  rw [h1, h2, Pi.add_apply, h3, h4]
  exact h5

private lemma translate_smul {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) (c : ℝ) (u : W1p volume Ω 2) :
    W1p.translate hUO (c • u) = c • W1p.translate hUO u := by
  apply W1p.ext_value
  apply Lp.ext
  filter_upwards [W1p.value_translate_ae hUO (c • u),
    W1p.value_smul_ae c (W1p.translate hUO u),
    W1p.value_translate_ae hUO u,
    ae_comp_add_right_of_mapsTo hUO (W1p.value_smul_ae c u)]
    with x h1 h2 h3 h4
  rw [h1, h2, Pi.smul_apply, h3]
  exact h4

private lemma norm_translate_le {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) (u : W1p volume Ω 2) :
    ‖W1p.translate hUO u‖ ≤ ‖u‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg u)
  rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (W1p.translate hUO u),
    W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
  have hv : ‖W1p.value (W1p.translate hUO u)‖ ^ 2 ≤ ‖W1p.value u‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq]
    have hcongr : ∫ x in (U : Set X), (W1p.value (W1p.translate hUO u) x) ^ 2 =
        ∫ x in (U : Set X), (W1p.value u (x + h)) ^ 2 :=
      integral_congr_ae <| (W1p.value_translate_ae hUO u).mono fun _ hx ↦ by
        dsimp only at hx ⊢
        rw [hx]
    rw [hcongr]
    exact integral_sq_value_comp_add_le hUO u
  have hg : ‖W1p.gradient (W1p.translate hUO u)‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
    rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
    have hcongr : ∫ x in (U : Set X), ‖W1p.gradient (W1p.translate hUO u) x‖ ^ 2 =
        ∫ x in (U : Set X), ‖W1p.gradient u (x + h)‖ ^ 2 :=
      integral_congr_ae <| (W1p.gradient_translate_ae hUO u).mono fun _ hx ↦ by
        dsimp only at hx ⊢
        rw [hx]
    rw [hcongr]
    exact integral_norm_sq_gradient_comp_add_le hUO u
  exact add_le_add hv hg

/-- Local translation `u ↦ u (· + h)` bundled as a contractive continuous linear map
`W^{1,2}(\Omega) →L[ℝ] W^{1,2}(U)` whenever `U + h ⊆ \Omega`. -/
def W1p.translateL {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) :
    W1p volume Ω 2 →L[ℝ] W1p volume U 2 :=
  LinearMap.mkContinuous
    { toFun := W1p.translate hUO
      map_add' := translate_add hUO
      map_smul' := translate_smul hUO }
    1 fun u ↦ by simpa [one_mul] using norm_translate_le hUO u

private lemma value_translateL_ae {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) (u : W1p volume Ω 2) :
    W1p.value (W1p.translateL hUO u) =ᵐ[volume.restrict (U : Set X)]
      fun x ↦ W1p.value u (x + h) :=
  W1p.value_translate_ae hUO u

private lemma gradient_translateL_ae {Ω U : Opens X} {h : X}
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X)) (u : W1p volume Ω 2) :
    W1p.gradient (W1p.translateL hUO u) =ᵐ[volume.restrict (U : Set X)]
      fun x ↦ W1p.gradient u (x + h) :=
  W1p.gradient_translate_ae hUO u

/-- Localized shift-difference operator `u ↦ \eta \cdot (u(\cdot + h) - u)` extended by zero to
`\Omega`, as a continuous linear map `W^{1,2}(\Omega) →L[ℝ] W^{1,2}(\Omega)`. -/
def localizedShiftDiffL {Ω U : Opens X} {h : X} (hU : U ≤ Ω)
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X))
    (η : X → ℝ) (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M)
    (hηM : ∀ x ∈ U, |η x| ≤ M) (hgηM : ∀ x ∈ U, ‖∇ η x‖ ≤ M)
    (hsupp : (Ω : Set X) ∩ tsupport η ⊆ U) :
    W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
  (W1p.localizeL hU η hη hM hηM hgηM hsupp).comp (W1p.translateL hUO - W1p.restrictL hU)

/-- Pointwise a.e. value formula for `localizedShiftDiffL`. -/
theorem value_localizedShiftDiffL_ae {Ω U : Opens X} {h : X} (hU : U ≤ Ω)
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X))
    {η : X → ℝ} (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M)
    (hηM : ∀ x ∈ U, |η x| ≤ M) (hgηM : ∀ x ∈ U, ‖∇ η x‖ ≤ M)
    (hsupp : (Ω : Set X) ∩ tsupport η ⊆ U) (u : W1p volume Ω 2) :
    W1p.value (localizedShiftDiffL hU hUO η hη hM hηM hgηM hsupp u) =ᵐ[volume.restrict (Ω : Set X)]
      (U : Set X).indicator (fun x ↦ η x * (W1p.value u (x + h) - W1p.value u x)) := by
  let diffL : W1p volume Ω 2 →L[ℝ] W1p volume U 2 := W1p.translateL hUO - W1p.restrictL hU
  have hsubU : W1p.value (diffL u) =ᵐ[volume.restrict (U : Set X)]
      fun x ↦ W1p.value u (x + h) - W1p.value u x := by
    filter_upwards [W1p.value_sub_ae (W1p.translateL hUO u) (W1p.restrictL hU u),
      value_translateL_ae hUO u, W1p.value_restrictL_ae hU u] with x h1 h2 h3
    dsimp only [diffL] at *
    rw [sub_apply, h1, Pi.sub_apply, h2, h3]
  filter_upwards [W1p.value_localizeL_ae hU hη hM hηM hgηM hsupp (diffL u),
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hsubU)] with x hx hxu
  rw [localizedShiftDiffL, ContinuousLinearMap.comp_apply, hx]
  by_cases hxU : x ∈ (U : Set X)
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, smul_eq_mul, hxu hxU]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

private lemma gradient_localizedShiftDiffL_ae {Ω U : Opens X} {h : X} (hU : U ≤ Ω)
    (hUO : MapsTo (· + h) (U : Set X) (Ω : Set X))
    {η : X → ℝ} (hη : ContDiff ℝ ∞ η) {M : ℝ} (hM : 0 ≤ M)
    (hηM : ∀ x ∈ U, |η x| ≤ M) (hgηM : ∀ x ∈ U, ‖∇ η x‖ ≤ M)
    (hsupp : (Ω : Set X) ∩ tsupport η ⊆ U) (u : W1p volume Ω 2) :
    W1p.gradient (localizedShiftDiffL hU hUO η hη hM hηM hgηM hsupp u)
      =ᵐ[volume.restrict (Ω : Set X)]
      (U : Set X).indicator (fun x ↦
        η x • (W1p.gradient u (x + h) - W1p.gradient u x) +
          (W1p.value u (x + h) - W1p.value u x) • ∇ η x) := by
  let diffL : W1p volume Ω 2 →L[ℝ] W1p volume U 2 := W1p.translateL hUO - W1p.restrictL hU
  have hvalU : W1p.value (diffL u) =ᵐ[volume.restrict (U : Set X)]
      fun x ↦ W1p.value u (x + h) - W1p.value u x := by
    filter_upwards [W1p.value_sub_ae (W1p.translateL hUO u) (W1p.restrictL hU u),
      value_translateL_ae hUO u, W1p.value_restrictL_ae hU u] with x h1 h2 h3
    dsimp only [diffL] at *
    rw [sub_apply, h1, Pi.sub_apply, h2, h3]
  have hgradU : W1p.gradient (diffL u) =ᵐ[volume.restrict (U : Set X)]
      fun x ↦ W1p.gradient u (x + h) - W1p.gradient u x := by
    have hgsub : W1p.gradient (W1p.translateL hUO u - W1p.restrictL hU u)
        =ᵐ[volume.restrict (U : Set X)]
        ⇑(W1p.gradient (W1p.translateL hUO u)) - ⇑(W1p.gradient (W1p.restrictL hU u)) := by
      simpa only [← W1p.gradientL_apply, map_sub] using
        Lp.coeFn_sub (W1p.gradient (W1p.translateL hUO u)) (W1p.gradient (W1p.restrictL hU u))
    filter_upwards [hgsub, gradient_translateL_ae hUO u, W1p.gradient_restrictL_ae hU u]
      with x h1 h2 h3
    dsimp only [diffL] at *
    rw [sub_apply, h1, Pi.sub_apply, h2, h3]
  filter_upwards [W1p.gradient_localizeL_ae hU hη hM hηM hgηM hsupp (diffL u),
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hvalU),
    ae_restrict_of_ae ((ae_restrict_iff' U.isOpen.measurableSet).1 hgradU)] with x hx hxv hxg
  rw [localizedShiftDiffL, ContinuousLinearMap.comp_apply, hx]
  by_cases hxU : x ∈ (U : Set X)
  · rw [indicator_of_mem hxU, indicator_of_mem hxU, hxv hxU, hxg hxU]
  · rw [indicator_of_notMem hxU, indicator_of_notMem hxU]

end ShiftHelpers

/-! ### Segment `L^2` value-increment bound and bilinear-form shift energy inequality -/

section EnergyShift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_value_translate_sub_sq_le
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {h : WithLp 2 (ℝ × E)}
    (hseg : ∀ x ∈ (U : Set (WithLp 2 (ℝ × E))), ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • h ∈ (Ω : Set (WithLp 2 (ℝ × E))))
    (u : W1p volume Ω 2) :
    ∫ x in (U : Set (WithLp 2 (ℝ × E))), (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤
      ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  have hUΩ : (U : Set X) ⊆ (Ω : Set X) := fun x hx ↦ by
    simpa using hseg x hx 0 ⟨le_rfl, zero_le_one⟩
  have hUO : MapsTo (· + h) (U : Set X) (Ω : Set X) := fun x hx ↦ by
    simpa using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  obtain ⟨T, hT, -⟩ := W1p.exists_extensionL_of_isLipschitzDomainWith (p := 2) hΩ hb
  let w : W1p volume (⊤ : Opens X) 2 := T u
  have hw_rest : W1p.restrictL (le_top : Ω ≤ ⊤) w = u := by
    simpa [w] using congrArg (· u) hT
  have hw_val : W1p.value w =ᵐ[volume.restrict (Ω : Set X)] W1p.value u := by
    simpa only [hw_rest] using (W1p.value_restrictL_ae (le_top : Ω ≤ ⊤) w).symm
  have hw_grad : W1p.gradient w =ᵐ[volume.restrict (Ω : Set X)] W1p.gradient u := by
    simpa only [hw_rest] using (W1p.gradient_restrictL_ae (le_top : Ω ≤ ⊤) w).symm
  have hmain := W1p.eLpNorm_value_comp_add_sub_le_of_top (p := 2) ENNReal.ofNat_ne_top w h
    Ω.isOpen.measurableSet hseg
  have hL : eLpNorm (fun x ↦ W1p.value w (x + h) - W1p.value w x) 2 (volume.restrict (U : Set X)) =
      eLpNorm (fun x ↦ W1p.value u (x + h) - W1p.value u x) 2 (volume.restrict (U : Set X)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [ae_comp_add_right_of_mapsTo hUO hw_val,
      hw_val.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ))] with x hx1 hx2
    rw [hx1, hx2]
  have hR : eLpNorm (fun x ↦ ⟪h, W1p.gradient w x⟫_ℝ) 2 (volume.restrict (Ω : Set X)) =
      eLpNorm (fun x ↦ ⟪h, W1p.gradient u x⟫_ℝ) 2 (volume.restrict (Ω : Set X)) := by
    refine eLpNorm_congr_ae ?_
    filter_upwards [hw_grad] with x hx
    rw [hx]
  rw [hL, hR] at hmain
  have hsq := ENNReal.rpow_le_rpow hmain (show (0 : ℝ) ≤ 2 by norm_num)
  have hp2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have hp_top : (2 : ℝ≥0∞) ≠ (∞ : ℝ≥0∞) := ENNReal.ofNat_ne_top
  have hmem_lhs : MemLp (fun x ↦ W1p.value u (x + h) - W1p.value u x) 2
      (volume.restrict (U : Set X)) :=
    ((Lp.memLp (W1p.value u)).comp_add_right_restrict_of_mapsTo hUO).sub
      ((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono_set volume hUΩ))
  have hmeas_rhs : AEStronglyMeasurable (fun x ↦ ⟪h, W1p.gradient u x⟫_ℝ)
      (volume.restrict (Ω : Set X)) :=
    ((continuous_inner.comp (continuous_const.prodMk continuous_id)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient u)))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2 hp_top hmem_lhs.aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp2 hp_top hmeas_rhs,
    ENNReal.toReal_ofNat, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one, ENNReal.rpow_one] at hsq
  have hint_lhs : IntegrableOn (fun x ↦ (W1p.value u (x + h) - W1p.value u x) ^ 2)
      (U : Set X) volume :=
    ((memLp_two_iff_integrable_sq_norm hmem_lhs.aestronglyMeasurable).1 hmem_lhs).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hlhs_eq : ENNReal.ofReal (∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2) =
      ∫⁻ x in (U : Set X), ‖W1p.value u (x + h) - W1p.value u x‖ₑ ^ (2 : ℝ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_lhs (Eventually.of_forall fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
      Real.rpow_two, sq_abs]
  have hrhs_le : (∫⁻ x in (Ω : Set X), ‖⟪h, W1p.gradient u x⟫_ℝ‖ₑ ^ (2 : ℝ)) ≤
      ENNReal.ofReal (‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2) := by
    calc
      ∫⁻ x in (Ω : Set X), ‖⟪h, W1p.gradient u x⟫_ℝ‖ₑ ^ (2 : ℝ)
          ≤ ∫⁻ x in (Ω : Set X), ENNReal.ofReal (‖h‖ ^ 2 * ‖W1p.gradient u x‖ ^ 2) := by
            refine lintegral_mono fun x ↦ ?_
            rw [Real.eNorm_eq_ofReal_abs,
              ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
              Real.rpow_two, sq_abs]
            refine ENNReal.ofReal_le_ofReal ?_
            have hcs := abs_real_inner_le_norm h (W1p.gradient u x)
            have hsq' : ⟪h, W1p.gradient u x⟫_ℝ ^ 2 ≤ (‖h‖ * ‖W1p.gradient u x‖) ^ 2 :=
              sq_le_sq.2 (by
                rw [abs_of_nonneg (mul_nonneg (norm_nonneg h) (norm_nonneg _))]
                exact hcs)
            simpa only [mul_pow] using hsq'
      _ = ENNReal.ofReal (∫ x in (Ω : Set X), ‖h‖ ^ 2 * ‖W1p.gradient u x‖ ^ 2) := by
            rw [ofReal_integral_eq_lintegral_ofReal
              ((integrable_norm_gradient_sq u).const_mul (‖h‖ ^ 2))
              (Eventually.of_forall fun _ ↦ by positivity)]
      _ = ENNReal.ofReal (‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2) := by
            rw [integral_const_mul, W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 (hlhs_eq.trans_le (hsq.trans hrhs_le))

/-- Pointwise convexity identity for squared norms in an inner product space. -/
private lemma norm_convex_combo_sq_le {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (a b : X) :
    ‖(1 - t) • a + t • b‖ ^ 2 ≤ (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 := by
  have hident : (1 - t) * ‖a‖ ^ 2 + t * ‖b‖ ^ 2 - ‖(1 - t) • a + t • b‖ ^ 2 =
      t * (1 - t) * ‖a - b‖ ^ 2 := by
    rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 ht1), abs_of_nonneg ht0,
      inner_smul_left, inner_smul_right]
    simp only [conj_trivial]
    ring
  have hnn : 0 ≤ t * (1 - t) * ‖a - b‖ ^ 2 := mul_nonneg (mul_nonneg ht0 (sub_nonneg.2 ht1))
    (sq_nonneg _)
  linarith

private lemma bilinear_sub_diag_eq {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x) (u d : V) :
    B d d = (B (u + d) (u + d) - B u u) - 2 * B u d := by
  have hexp : B (u + d) (u + d) = B u u + 2 * B u d + B d d := by
    rw [map_add (B (u + d)), map_add B, add_apply, add_apply, hsymm d u]
    ring
  linarith

private lemma shift_energy_lower_bound
    {Ω U : Opens (WithLp 2 (ℝ × E))}
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (hU : U ≤ Ω) {h : WithLp 2 (ℝ × E)}
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hgηM : ∀ x, ‖∇ η x‖ ≤ M)
    (u δu : W1p volume Ω 2)
    (hgrad_δu : W1p.gradient δu =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (U : Set (WithLp 2 (ℝ × E))).indicator (fun x ↦
        η x • (W1p.gradient u (x + h) - W1p.gradient u x) +
          (W1p.value u (x + h) - W1p.value u x) • ∇ η x))
    (hval_diff_le : ∫ x in (U : Set (WithLp 2 (ℝ × E))),
        (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤ ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2)
    (hval_diff_int : IntegrableOn (fun x ↦ (W1p.value u (x + h) - W1p.value u x) ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume)
    (hgrad_diff_int : IntegrableOn (fun x ↦ ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume) :
    (α₀ / 2) * (∫ x in (U : Set (WithLp 2 (ℝ × E))),
        (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) ≤
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top δu δu +
        α₀ * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨hα₀, -, -, hβ₀, -, -, -, -, -, -⟩
  have hUΩ : (U : Set X) ⊆ (Ω : Set X) := SetLike.coe_subset_coe.2 hU
  have hδu_form : α₀ * ∫ x in (U : Set X), ‖W1p.gradient δu x‖ ^ 2 ≤
      varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top δu δu := by
    have h1 := varSteklovFormL_lower_split hcoeff δu
    have h2 : ∫ x in (U : Set X), ‖W1p.gradient δu x‖ ^ 2 ≤ ‖W1p.gradient δu‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq δu]
      exact setIntegral_mono_set (integrable_norm_gradient_sq δu)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hUΩ)
    have h3 : α₀ * ∫ x in (U : Set X), ‖W1p.gradient δu x‖ ^ 2 ≤ α₀ * ‖W1p.gradient δu‖ ^ 2 :=
      mul_le_mul_of_nonneg_left h2 hα₀.le
    have h4 : 0 ≤ β₀ * ‖W1p.value δu‖ ^ 2 := mul_nonneg hβ₀.le (sq_nonneg _)
    linarith only [h1, h3, h4]
  have hη_diff_int : IntegrableOn
      (fun x ↦ (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2)
      (U : Set X) volume := by
    refine hgrad_diff_int.mono'
      (((hη.continuous.pow 2).aestronglyMeasurable).mul hgrad_diff_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    have hηx := hη01 x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hsq1 : (η x) ^ 2 ≤ 1 := by
      rw [sq]
      exact (mul_le_mul hηx.2 hηx.2 hηx.1 zero_le_one).trans_eq (one_mul 1)
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsq1 (sq_nonneg ‖W1p.gradient u (x + h) - W1p.gradient u x‖)
  have hpt_low : ∀ᵐ x ∂volume.restrict (U : Set X),
      (1 / 2 : ℝ) * ((η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) ≤
        ‖W1p.gradient δu x‖ ^ 2 + M ^ 2 * (W1p.value u (x + h) - W1p.value u x) ^ 2 := by
    have hgrad_δu_U := hgrad_δu.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ))
    filter_upwards [hgrad_δu_U, ae_restrict_mem U.isOpen.measurableSet] with x hx hxU
    rw [hx, indicator_of_mem hxU]
    set aVec := η x • (W1p.gradient u (x + h) - W1p.gradient u x)
    set bVec := (W1p.value u (x + h) - W1p.value u x) • ∇ η x
    have hnorm_a : ‖aVec‖ ^ 2 = (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnorm_b : ‖bVec‖ ^ 2 ≤ M ^ 2 * (W1p.value u (x + h) - W1p.value u x) ^ 2 := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have hgn : ‖∇ η x‖ ^ 2 ≤ M ^ 2 :=
        sq_le_sq.2 (by rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg hM]; exact hgηM x)
      have := mul_le_mul_of_nonneg_left hgn (sq_nonneg (W1p.value u (x + h) - W1p.value u x))
      linarith only [this]
    have htri : ‖aVec‖ ^ 2 ≤ 2 * ‖aVec + bVec‖ ^ 2 + 2 * ‖bVec‖ ^ 2 := by
      have h1 : ‖aVec‖ ≤ ‖aVec + bVec‖ + ‖bVec‖ := by
        simpa [add_sub_cancel_right] using norm_sub_le (aVec + bVec) bVec
      have hsq : ‖aVec‖ ^ 2 ≤ (‖aVec + bVec‖ + ‖bVec‖) ^ 2 :=
        sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
      have h2 : 0 ≤ (‖aVec + bVec‖ - ‖bVec‖) ^ 2 := sq_nonneg _
      nlinarith only [hsq, h2]
    linarith only [hnorm_a, hnorm_b, htri]
  have hgrad_δu_U_int : IntegrableOn (fun x ↦ ‖W1p.gradient δu x‖ ^ 2) (U : Set X) volume :=
    IntegrableOn.mono_set (integrable_norm_gradient_sq δu) hUΩ
  have hint_low := integral_mono_ae (hη_diff_int.const_mul (1 / 2 : ℝ))
    (hgrad_δu_U_int.add (hval_diff_int.const_mul (M ^ 2))) hpt_low
  dsimp only [Pi.add_apply] at hint_low
  rw [integral_const_mul, integral_add hgrad_δu_U_int (hval_diff_int.const_mul (M ^ 2)),
    integral_const_mul] at hint_low
  have hm1 := mul_le_mul_of_nonneg_left hint_low hα₀.le
  have hm2 := mul_le_mul_of_nonneg_left hval_diff_le (mul_nonneg hα₀.le (sq_nonneg M))
  linarith only [hδu_form, hm1, hm2]

private lemma shift_energy_reaction_bound
    {Ω U : Opens (WithLp 2 (ℝ × E))}
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (hU : U ≤ Ω) {h : WithLp 2 (ℝ × E)}
    (hUO : MapsTo (· + h) (U : Set (WithLp 2 (ℝ × E))) (Ω : Set (WithLp 2 (ℝ × E))))
    (hh_pos : 0 < ‖h‖)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1)
    (u w : W1p volume Ω 2)
    (hval_w_ae : W1p.value w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ W1p.value u x + (U : Set (WithLp 2 (ℝ × E))).indicator
        (fun y ↦ η y * (W1p.value u (y + h) - W1p.value u y)) x)
    (hval_diff_le : ∫ x in (U : Set (WithLp 2 (ℝ × E))),
        (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤ ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2)
    (hval_u_sq_int : IntegrableOn (fun x ↦ (W1p.value u x) ^ 2)
      (Ω : Set (WithLp 2 (ℝ × E))) volume)
    (hval_u_U_int : IntegrableOn (fun x ↦ (W1p.value u x) ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume)
    (hval_uh_U_int : IntegrableOn (fun x ↦ (W1p.value u (x + h)) ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume)
    (hval_diff_int : IntegrableOn (fun x ↦ (W1p.value u (x + h) - W1p.value u x) ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume)
    (hβ_val_int : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ β x * (W1p.value v x) ^ 2) (Ω : Set (WithLp 2 (ℝ × E))) volume) :
    ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2) ≤
      2 * Mβ * ‖h‖ * ‖u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨-, -, -, hβ₀, hβ₀Mβ, -, -, -, hβ_ae, -⟩
  have hMβ_nn : 0 ≤ Mβ := hβ₀.le.trans hβ₀Mβ
  have hUΩ : (U : Set X) ⊆ (Ω : Set X) := SetLike.coe_subset_coe.2 hU
  have hred : ∫ x in (Ω : Set X), (β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2) =
      ∫ x in (U : Set X), (β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2) := by
    have hzero : ∀ᵐ x ∂volume.restrict (Ω : Set X), x ∉ (U : Set X) →
        β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2 = 0 := by
      filter_upwards [hval_w_ae] with x hxw hxU
      rw [hxw, indicator_of_notMem hxU, add_zero, sub_self]
    have hcongr : (fun x ↦ β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2)
        =ᵐ[volume.restrict (Ω : Set X)]
        (U : Set X).indicator
          (fun x ↦ β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2) := by
      filter_upwards [hzero] with x hx
      by_cases hxU : x ∈ (U : Set X)
      · rw [indicator_of_mem hxU]
      · rw [indicator_of_notMem hxU, hx hxU]
    rw [integral_congr_ae hcongr, integral_indicator U.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset hUΩ]
  rw [hred]
  have hpt_r : ∀ᵐ x ∂volume.restrict (U : Set X),
      β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2 ≤
        Mβ * (‖h‖ * (W1p.value u x) ^ 2 + ‖h‖ * (W1p.value u (x + h)) ^ 2 +
          2 * ‖h‖⁻¹ * (W1p.value u (x + h) - W1p.value u x) ^ 2) := by
    filter_upwards [hval_w_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ)),
      hβ_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ)),
      ae_restrict_mem U.isOpen.measurableSet] with x hxw hβx hxU
    rw [hxw, indicator_of_mem hxU]
    set ux := W1p.value u x
    set uh := W1p.value u (x + h)
    set Δ := uh - ux
    set t := η x
    have ht0 : 0 ≤ t := (hη01 x).1
    have ht1 : t ≤ 1 := (hη01 x).2
    have hdiff_sq : (ux + t * Δ) ^ 2 - ux ^ 2 = ((2 - t) * ux + t * uh) * (t * Δ) := by
      dsimp only [Δ]; ring
    have habs_fac1 : |(2 - t) * ux + t * uh| ≤ 2 * |ux| + |uh| := by
      calc
        |(2 - t) * ux + t * uh| ≤ |(2 - t) * ux| + |t * uh| := abs_add_le _ _
        _ = (2 - t) * |ux| + t * |uh| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [ht1]), abs_of_nonneg ht0]
        _ ≤ 2 * |ux| + |uh| := by
              have h1 := mul_le_mul_of_nonneg_right (by linarith only [ht0] : 2 - t ≤ 2)
                (abs_nonneg ux)
              have h2 := mul_le_mul_of_nonneg_right ht1 (abs_nonneg uh)
              linarith only [h1, h2]
    have habs_fac2 : |t * Δ| ≤ |Δ| := by
      rw [abs_mul, abs_of_nonneg ht0]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ht1 (abs_nonneg Δ)
    have habs_prod : |(ux + t * Δ) ^ 2 - ux ^ 2| ≤ (2 * |ux| + |uh|) * |Δ| := by
      rw [hdiff_sq, abs_mul]
      exact mul_le_mul habs_fac1 habs_fac2 (abs_nonneg _) (by positivity)
    have ham1 : 2 * |ux| * |Δ| ≤ ‖h‖ * ux ^ 2 + ‖h‖⁻¹ * Δ ^ 2 := by
      have hsq : 0 ≤ (‖h‖ * |ux| - |Δ|) ^ 2 := sq_nonneg _
      have hmul : 2 * ‖h‖ * |ux| * |Δ| ≤ ‖h‖ ^ 2 * ux ^ 2 + Δ ^ 2 := by
        nlinarith only [hsq, sq_abs ux, sq_abs Δ]
      have hdiv := div_le_div_of_nonneg_right hmul hh_pos.le
      field_simp [hh_pos.ne'] at hdiv ⊢
      linarith only [hdiv]
    have ham2 : |uh| * |Δ| ≤ ‖h‖ * uh ^ 2 + ‖h‖⁻¹ * Δ ^ 2 := by
      have hsq : 0 ≤ (‖h‖ * |uh| - |Δ|) ^ 2 := sq_nonneg _
      have hmul : 2 * ‖h‖ * |uh| * |Δ| ≤ ‖h‖ ^ 2 * uh ^ 2 + Δ ^ 2 := by
        nlinarith only [hsq, sq_abs uh, sq_abs Δ]
      have hdiv := div_le_div_of_nonneg_right hmul hh_pos.le
      field_simp [hh_pos.ne'] at hdiv ⊢
      have hnn : 0 ≤ ‖h‖ * |uh| * |Δ| := by positivity
      linarith only [hdiv, hnn]
    have hβ_pos : 0 ≤ β x := hβ₀.le.trans hβx.1
    calc
      β x * (ux + t * Δ) ^ 2 - β x * ux ^ 2 = β x * ((ux + t * Δ) ^ 2 - ux ^ 2) := by ring
      _ ≤ β x * |(ux + t * Δ) ^ 2 - ux ^ 2| := mul_le_mul_of_nonneg_left (le_abs_self _) hβ_pos
      _ ≤ Mβ * ((2 * |ux| + |uh|) * |Δ|) :=
            mul_le_mul hβx.2 habs_prod (abs_nonneg _) hMβ_nn
      _ ≤ Mβ * (‖h‖ * ux ^ 2 + ‖h‖ * uh ^ 2 + 2 * ‖h‖⁻¹ * Δ ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ hMβ_nn
            linarith only [ham1, ham2]
  have hint_rhs : IntegrableOn
      (fun x ↦ Mβ * (‖h‖ * (W1p.value u x) ^ 2 + ‖h‖ * (W1p.value u (x + h)) ^ 2 +
        2 * ‖h‖⁻¹ * (W1p.value u (x + h) - W1p.value u x) ^ 2)) (U : Set X) volume :=
    (((hval_u_U_int.const_mul ‖h‖).add (hval_uh_U_int.const_mul ‖h‖)).add
      (hval_diff_int.const_mul (2 * ‖h‖⁻¹))).const_mul Mβ
  have hstep := integral_mono_ae (((hβ_val_int w).sub (hβ_val_int u)).mono_set hUΩ) hint_rhs hpt_r
  dsimp only [Pi.add_apply, Pi.sub_apply] at hstep
  have h12_int : IntegrableOn
      (fun x ↦ ‖h‖ * (W1p.value u x) ^ 2 + ‖h‖ * (W1p.value u (x + h)) ^ 2) (U : Set X) volume :=
    (hval_u_U_int.const_mul ‖h‖).add (hval_uh_U_int.const_mul ‖h‖)
  rw [integral_const_mul, integral_add h12_int (hval_diff_int.const_mul (2 * ‖h‖⁻¹)),
    integral_add (hval_u_U_int.const_mul ‖h‖) (hval_uh_U_int.const_mul ‖h‖),
    integral_const_mul, integral_const_mul, integral_const_mul] at hstep
  have hu_U_le : ∫ x in (U : Set X), (W1p.value u x) ^ 2 ≤ ‖W1p.value u‖ ^ 2 := by
    rw [← W1p.integral_value_sq_eq_norm_value_sq u]
    exact setIntegral_mono_set hval_u_sq_int (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (Eventually.of_forall hUΩ)
  have huh_U_le := integral_sq_value_comp_add_le hUO u
  have h2inv : 2 * ‖h‖⁻¹ * ∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤
      2 * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by
    calc
      2 * ‖h‖⁻¹ * ∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2
          ≤ 2 * ‖h‖⁻¹ * (‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hval_diff_le (by positivity)
      _ = 2 * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by field_simp [hh_pos.ne']
  have hu_sq := W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u
  have hsum :
      ‖h‖ * (∫ x in (U : Set X), (W1p.value u x) ^ 2) +
        ‖h‖ * (∫ x in (U : Set X), (W1p.value u (x + h)) ^ 2) +
        2 * ‖h‖⁻¹ * (∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2) ≤
      2 * ‖h‖ * ‖u‖ ^ 2 := by
    have hm1 := mul_le_mul_of_nonneg_left hu_U_le hh_pos.le
    have hm2 := mul_le_mul_of_nonneg_left huh_U_le hh_pos.le
    have hmul_eq : 2 * ‖h‖ * ‖u‖ ^ 2 =
        2 * ‖h‖ * ‖W1p.value u‖ ^ 2 + 2 * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by
      rw [hu_sq]; ring
    linarith only [hm1, hm2, h2inv, hmul_eq]
  have hmulM := mul_le_mul_of_nonneg_left hsum hMβ_nn
  have hmul_rhs : Mβ * (2 * ‖h‖ * ‖u‖ ^ 2) = 2 * Mβ * ‖h‖ * ‖u‖ ^ 2 := by ring
  linarith only [hstep, hmulM, hmul_rhs]

private lemma shift_energy_cov_bound
    {Ω U : Opens (WithLp 2 (ℝ × E))}
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (hU : U ≤ Ω) {h : WithLp 2 (ℝ × E)}
    (hUO : MapsTo (· + h) (U : Set (WithLp 2 (ℝ × E))) (Ω : Set (WithLp 2 (ℝ × E))))
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hgηM : ∀ x, ‖∇ η x‖ ≤ M)
    (hsupp : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆ U)
    (u : W1p volume Ω 2)
    (hαη_g0_int : IntegrableOn (fun x ↦ α x * η x * ‖W1p.gradient u x‖ ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume) :
    (∫ x in (U : Set (WithLp 2 (ℝ × E))), α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2) -
      (∫ x in (U : Set (WithLp 2 (ℝ × E))), α x * η x * ‖W1p.gradient u x‖ ^ 2) ≤
      -α₀ * (∫ y in (Ω : Set (WithLp 2 (ℝ × E))) \ ((· + h) '' (Ω : Set (WithLp 2 (ℝ × E)))),
          η y * ‖W1p.gradient u y‖ ^ 2) +
        (Lα + Mα * M) * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨hα₀, hα₀Mα, hLα_nn, -, -, -, -, hα_ae, -, hα_lip⟩
  have hMα_nn : 0 ≤ Mα := hα₀.le.trans hα₀Mα
  have hUΩ : (U : Set X) ⊆ (Ω : Set X) := SetLike.coe_subset_coe.2 hU
  let strip : Set X := (Ω : Set X) \ ((· + h) '' (Ω : Set X))
  let Uh : Set X := (· + h) '' (U : Set X)
  have hUh_meas : MeasurableSet Uh :=
    (measurableEmbedding_addRight h).measurableSet_image.2 U.isOpen.measurableSet
  have hUh_sub : Uh ⊆ (Ω : Set X) := hUO.image_subset
  have hstrip_meas : MeasurableSet strip :=
    Ω.isOpen.measurableSet.diff
      ((measurableEmbedding_addRight h).measurableSet_image.2 Ω.isOpen.measurableSet)
  have hcov : ∫ x in (U : Set X), α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2 =
      ∫ y in Uh, α (y - h) * η (y - h) * ‖W1p.gradient u y‖ ^ 2 := by
    simpa only [add_sub_cancel_right] using
      setIntegral_comp_add_right_eq_image U.isOpen.measurableSet h
        (fun y ↦ α (y - h) * η (y - h) * ‖W1p.gradient u y‖ ^ 2)
  let F₁ : X → ℝ := Uh.indicator (fun y ↦ α (y - h) * η (y - h) * ‖W1p.gradient u y‖ ^ 2)
  let F₂ : X → ℝ := (U : Set X).indicator (fun y ↦ α y * η y * ‖W1p.gradient u y‖ ^ 2)
  have hF₁_int : IntegrableOn F₁ (Ω : Set X) volume := by
    have hbase : IntegrableOn (fun y ↦ α (y - h) * η (y - h) * ‖W1p.gradient u y‖ ^ 2)
        Uh volume := by
      have hmaps : MapsTo (· + (-h)) Uh (Ω : Set X) := by
        rintro y ⟨x, hxU, rfl⟩
        simpa using hUΩ hxU
      have hmeas : AEStronglyMeasurable
          (fun y ↦ α (y - h) * η (y - h) * ‖W1p.gradient u y‖ ^ 2)
          (volume.restrict Uh) := by
        have hα_sub : AEStronglyMeasurable (fun y ↦ α (y - h)) (volume.restrict Uh) := by
          have h1 := ((hcoeff.memLp_alpha_top).comp_add_right_restrict_of_mapsTo
            hmaps).aestronglyMeasurable
          simpa [sub_eq_add_neg] using h1
        have hgrad_Uh : IntegrableOn (fun y ↦ ‖W1p.gradient u y‖ ^ 2) Uh volume :=
          IntegrableOn.mono_set (integrable_norm_gradient_sq u) hUh_sub
        exact (hα_sub.mul (hη.continuous.comp (continuous_id.sub continuous_const)
          |>.aestronglyMeasurable)).mul hgrad_Uh.aestronglyMeasurable
      have hgrad_Uh : IntegrableOn (fun y ↦ ‖W1p.gradient u y‖ ^ 2) Uh volume :=
        IntegrableOn.mono_set (integrable_norm_gradient_sq u) hUh_sub
      refine (hgrad_Uh.const_mul Mα).mono' hmeas ?_
      have hα_sub_ae : ∀ᵐ y ∂volume.restrict Uh, α₀ ≤ α (y - h) ∧ α (y - h) ≤ Mα := by
        simpa [sub_eq_add_neg] using ae_comp_add_right_of_mapsTo hmaps hα_ae
      filter_upwards [hα_sub_ae] with y hαy
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hα₀.le.trans hαy.1)
        (hη01 (y - h)).1) (sq_nonneg _))]
      have hle : α (y - h) * η (y - h) ≤ Mα :=
        (mul_le_mul hαy.2 (hη01 (y - h)).2 (hη01 (y - h)).1 hMα_nn).trans_eq (mul_one Mα)
      exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
    rw [IntegrableOn, integrable_indicator_iff hUh_meas, IntegrableOn,
      Measure.restrict_restrict_of_subset hUh_sub]
    exact hbase
  have hF₂_int : IntegrableOn F₂ (Ω : Set X) volume := by
    rw [IntegrableOn, integrable_indicator_iff U.isOpen.measurableSet, IntegrableOn,
      Measure.restrict_restrict_of_subset hUΩ]
    exact hαη_g0_int
  have hI₁ : ∫ x in (U : Set X), α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2 =
      ∫ y in (Ω : Set X), F₁ y := by
    rw [hcov, ← Measure.restrict_restrict_of_subset hUh_sub, ← integral_indicator hUh_meas]
  have hI₂ : ∫ x in (U : Set X), α x * η x * ‖W1p.gradient u x‖ ^ 2 =
      ∫ y in (Ω : Set X), F₂ y := by
    rw [← Measure.restrict_restrict_of_subset hUΩ, ← integral_indicator U.isOpen.measurableSet]
  rw [hI₁, hI₂, ← integral_sub hF₁_int hF₂_int]
  have hηg_int : IntegrableOn (fun y ↦ η y * ‖W1p.gradient u y‖ ^ 2) (Ω : Set X) volume := by
    refine (integrable_norm_gradient_sq u).mono'
      (hη.continuous.aestronglyMeasurable.mul
        (integrable_norm_gradient_sq u).aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hη01 y).1 (sq_nonneg _))]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hη01 y).2 (sq_nonneg ‖W1p.gradient u y‖)
  let G_strip : X → ℝ := strip.indicator (fun y ↦ η y * ‖W1p.gradient u y‖ ^ 2)
  have hG_strip_int : IntegrableOn G_strip (Ω : Set X) volume := by
    rw [IntegrableOn, integrable_indicator_iff hstrip_meas, IntegrableOn,
      Measure.restrict_restrict_of_subset sdiff_subset]
    exact hηg_int.mono_set sdiff_subset
  have hpt_cov : ∀ᵐ y ∂volume.restrict (Ω : Set X),
      F₁ y - F₂ y ≤ -α₀ * G_strip y + (Lα + Mα * M) * ‖h‖ * ‖W1p.gradient u y‖ ^ 2 := by
    filter_upwards [hα_ae, ae_restrict_mem Ω.isOpen.measurableSet] with y hαy hyΩ
    have hF₂_eq : F₂ y = α y * η y * ‖W1p.gradient u y‖ ^ 2 := by
      dsimp only [F₂]
      by_cases hyU : y ∈ (U : Set X)
      · rw [indicator_of_mem hyU]
      · have hnot : y ∉ tsupport η := fun hts ↦ hyU (hsupp ⟨hyΩ, hts⟩)
        rw [indicator_of_notMem hyU, image_eq_zero_of_notMem_tsupport hnot, mul_zero, zero_mul]
    rw [hF₂_eq]
    by_cases hyUh : y ∈ Uh
    · rcases hyUh with ⟨x, hxU, rfl⟩
      have hy_not_strip : x + h ∉ strip := fun hmem ↦ hmem.2 ⟨x, hUΩ hxU, rfl⟩
      have hxUh : x + h ∈ Uh := ⟨x, hxU, rfl⟩
      rw [show F₁ (x + h) = α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2 by
            dsimp only [F₁]; rw [indicator_of_mem hxUh, add_sub_cancel_right],
        show G_strip (x + h) = 0 by dsimp only [G_strip]; rw [indicator_of_notMem hy_not_strip],
        mul_zero, zero_add]
      have hα_diff : |α x - α (x + h)| ≤ Lα * ‖h‖ := by
        simpa [sub_add_cancel_left, norm_neg] using hα_lip x (hUΩ hxU) (x + h) hyΩ
      have hη_diff : |η x - η (x + h)| ≤ M * ‖h‖ := by
        simpa [sub_add_cancel_left, norm_neg] using abs_sub_le_of_norm_gradient_le hη hgηM
          (x + h) x
      have hcoeff_diff : α x * η x - α (x + h) * η (x + h) ≤ (Lα + Mα * M) * ‖h‖ := by
        have h1 : α x * η x - α (x + h) * η (x + h) =
            (α x - α (x + h)) * η x + α (x + h) * (η x - η (x + h)) := by ring
        have h2 : (α x - α (x + h)) * η x ≤ Lα * ‖h‖ := by
          calc
            (α x - α (x + h)) * η x ≤ |α x - α (x + h)| * η x :=
              mul_le_mul_of_nonneg_right (le_abs_self _) (hη01 x).1
            _ ≤ (Lα * ‖h‖) * 1 :=
              mul_le_mul hα_diff (hη01 x).2 (hη01 x).1 (by positivity)
            _ = Lα * ‖h‖ := mul_one _
        have h3 : α (x + h) * (η x - η (x + h)) ≤ Mα * M * ‖h‖ := by
          calc
            α (x + h) * (η x - η (x + h)) ≤ α (x + h) * |η x - η (x + h)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) (hα₀.le.trans hαy.1)
            _ ≤ Mα * (M * ‖h‖) :=
              mul_le_mul hαy.2 hη_diff (abs_nonneg _) hMα_nn
            _ = Mα * M * ‖h‖ := by ring
        have hrhs : (Lα + Mα * M) * ‖h‖ = Lα * ‖h‖ + Mα * M * ‖h‖ := by ring
        linarith only [h1, h2, h3, hrhs]
      have hmul := mul_le_mul_of_nonneg_right hcoeff_diff (sq_nonneg ‖W1p.gradient u (x + h)‖)
      linarith only [hmul]
    · rw [show F₁ y = 0 by simp only [F₁, indicator_of_notMem hyUh], zero_sub]
      have hnn : 0 ≤ (Lα + Mα * M) * ‖h‖ * ‖W1p.gradient u y‖ ^ 2 := by positivity
      by_cases hystrip : y ∈ strip
      · rw [show G_strip y = η y * ‖W1p.gradient u y‖ ^ 2 by
              simp only [G_strip, indicator_of_mem hystrip]]
        have hlow : α₀ * (η y * ‖W1p.gradient u y‖ ^ 2) ≤
            α y * η y * ‖W1p.gradient u y‖ ^ 2 := by
          have h1 : α₀ * η y ≤ α y * η y := mul_le_mul_of_nonneg_right hαy.1 (hη01 y).1
          have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖W1p.gradient u y‖)
          linarith only [h2]
        linarith only [hlow, hnn]
      · rw [show G_strip y = 0 by simp only [G_strip, indicator_of_notMem hystrip],
          mul_zero, zero_add]
        have hpos : 0 ≤ α y * η y * ‖W1p.gradient u y‖ ^ 2 :=
          mul_nonneg (mul_nonneg (hα₀.le.trans hαy.1) (hη01 y).1) (sq_nonneg _)
        linarith only [hpos, hnn]
  have hres := integral_mono_ae (hF₁_int.sub hF₂_int)
    ((hG_strip_int.const_mul (-α₀)).add
      ((integrable_norm_gradient_sq u).const_mul ((Lα + Mα * M) * ‖h‖))) hpt_cov
  dsimp only [Pi.add_apply, Pi.sub_apply] at hres
  rw [integral_add (hG_strip_int.const_mul (-α₀))
      ((integrable_norm_gradient_sq u).const_mul ((Lα + Mα * M) * ‖h‖)),
    integral_const_mul, integral_const_mul,
    W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u] at hres
  have hG_eq : ∫ y in (Ω : Set X), G_strip y = ∫ y in strip, η y * ‖W1p.gradient u y‖ ^ 2 := by
    rw [integral_indicator hstrip_meas, Measure.restrict_restrict_of_subset sdiff_subset]
  rwa [hG_eq] at hres

private lemma shift_energy_diffusion_bound
    {Ω U : Opens (WithLp 2 (ℝ × E))}
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (hU : U ≤ Ω) {h : WithLp 2 (ℝ × E)}
    (hUO : MapsTo (· + h) (U : Set (WithLp 2 (ℝ × E))) (Ω : Set (WithLp 2 (ℝ × E))))
    (hh_pos : 0 < ‖h‖)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hgηM : ∀ x, ‖∇ η x‖ ≤ M)
    (hsupp : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆ U)
    (u w : W1p volume Ω 2)
    (hgrad_w_ae : W1p.gradient w =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      fun x ↦ W1p.gradient u x + (U : Set (WithLp 2 (ℝ × E))).indicator (fun y ↦
        η y • (W1p.gradient u (y + h) - W1p.gradient u y) +
          (W1p.value u (y + h) - W1p.value u y) • ∇ η y) x)
    (hval_diff_le : ∫ x in (U : Set (WithLp 2 (ℝ × E))),
        (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤ ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2)
    (hval_diff_int : IntegrableOn (fun x ↦ (W1p.value u (x + h) - W1p.value u x) ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume)
    (hgrad_u_U_int : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume)
    (hgrad_uh_U_int : IntegrableOn (fun x ↦ ‖W1p.gradient u (x + h)‖ ^ 2)
      (U : Set (WithLp 2 (ℝ × E))) volume)
    (hα_grad_int : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ α x * ‖W1p.gradient v x‖ ^ 2) (Ω : Set (WithLp 2 (ℝ × E))) volume) :
    ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2) ≤
      -α₀ * (∫ y in (Ω : Set (WithLp 2 (ℝ × E))) \ ((· + h) '' (Ω : Set (WithLp 2 (ℝ × E)))),
          η y * ‖W1p.gradient u y‖ ^ 2) +
        (Lα + 5 * Mα * M) * ‖h‖ * ‖W1p.gradient u‖ ^ 2 +
        Mα * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨hα₀, hα₀Mα, -, -, -, hα_meas, -, hα_ae, -, -⟩
  have hMα_nn : 0 ≤ Mα := hα₀.le.trans hα₀Mα
  have hUΩ : (U : Set X) ⊆ (Ω : Set X) := SetLike.coe_subset_coe.2 hU
  have hred : ∫ x in (Ω : Set X), (α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2) =
      ∫ x in (U : Set X), (α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2) := by
    have hzero : ∀ᵐ x ∂volume.restrict (Ω : Set X), x ∉ (U : Set X) →
        α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2 = 0 := by
      filter_upwards [hgrad_w_ae] with x hxw hxU
      rw [hxw, indicator_of_notMem hxU, add_zero, sub_self]
    have hcongr : (fun x ↦ α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2)
        =ᵐ[volume.restrict (Ω : Set X)]
        (U : Set X).indicator
          (fun x ↦ α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2) := by
      filter_upwards [hzero] with x hx
      by_cases hxU : x ∈ (U : Set X)
      · rw [indicator_of_mem hxU]
      · rw [indicator_of_notMem hxU, hx hxU]
    rw [integral_congr_ae hcongr, integral_indicator U.isOpen.measurableSet,
      Measure.restrict_restrict_of_subset hUΩ]
  rw [hred]
  have hpt_d : ∀ᵐ x ∂volume.restrict (U : Set X),
      α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2 ≤
        (α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2 - α x * η x * ‖W1p.gradient u x‖ ^ 2) +
          Mα * M * (‖h‖ * ‖W1p.gradient u x‖ ^ 2 + ‖h‖ * ‖W1p.gradient u (x + h)‖ ^ 2 +
            2 * ‖h‖⁻¹ * (W1p.value u (x + h) - W1p.value u x) ^ 2) +
          Mα * M ^ 2 * (W1p.value u (x + h) - W1p.value u x) ^ 2 := by
    filter_upwards [hgrad_w_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ)),
      hα_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ)),
      ae_restrict_mem U.isOpen.measurableSet] with x hxw hαx hxU
    rw [hxw, indicator_of_mem hxU]
    set t := η x
    set g0 := W1p.gradient u x
    set g1 := W1p.gradient u (x + h)
    set Δ := W1p.value u (x + h) - W1p.value u x
    set pVec := (1 - t) • g0 + t • g1
    set qVec := Δ • ∇ η x
    have hdecomp : g0 + (t • (g1 - g0) + qVec) = pVec + qVec := by
      dsimp only [pVec]
      rw [sub_smul (1 : ℝ) t g0, one_smul, smul_sub]
      abel
    rw [hdecomp, norm_add_sq_real]
    have hconv := norm_convex_combo_sq_le (hη01 x).1 (hη01 x).2 g0 g1
    have hp_norm : ‖pVec‖ ≤ ‖g0‖ + ‖g1‖ := by
      calc
        ‖(1 - t) • g0 + t • g1‖ ≤ ‖(1 - t) • g0‖ + ‖t • g1‖ := norm_add_le _ _
        _ = (1 - t) * ‖g0‖ + t * ‖g1‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.2 (hη01 x).2), abs_of_nonneg (hη01 x).1]
        _ ≤ ‖g0‖ + ‖g1‖ := by
              have h1 := mul_le_mul_of_nonneg_right (by linarith only [(hη01 x).1] : 1 - t ≤ 1)
                (norm_nonneg g0)
              have h2 := mul_le_mul_of_nonneg_right (hη01 x).2 (norm_nonneg g1)
              linarith only [h1, h2]
    have hq_norm : ‖qVec‖ ≤ M * |Δ| := by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_right (hgηM x) (abs_nonneg Δ)
    have hcross : 2 * ⟪pVec, qVec⟫_ℝ ≤
        M * (‖h‖ * ‖g0‖ ^ 2 + ‖h‖ * ‖g1‖ ^ 2 + 2 * ‖h‖⁻¹ * Δ ^ 2) := by
      have hcs : 2 * ⟪pVec, qVec⟫_ℝ ≤ 2 * (‖g0‖ + ‖g1‖) * (M * |Δ|) := by
        have h1 := real_inner_le_norm pVec qVec
        have h2 : ‖pVec‖ * ‖qVec‖ ≤ (‖g0‖ + ‖g1‖) * (M * |Δ|) :=
          mul_le_mul hp_norm hq_norm (norm_nonneg qVec) (by positivity)
        linarith only [h1, h2]
      have ham0 : 2 * ‖g0‖ * |Δ| ≤ ‖h‖ * ‖g0‖ ^ 2 + ‖h‖⁻¹ * Δ ^ 2 := by
        have hsq : 0 ≤ (‖h‖ * ‖g0‖ - |Δ|) ^ 2 := sq_nonneg _
        have hmul : 2 * ‖h‖ * ‖g0‖ * |Δ| ≤ ‖h‖ ^ 2 * ‖g0‖ ^ 2 + Δ ^ 2 := by
          nlinarith only [hsq, sq_abs Δ]
        have hdiv := div_le_div_of_nonneg_right hmul hh_pos.le
        field_simp [hh_pos.ne'] at hdiv ⊢
        linarith only [hdiv]
      have ham1 : 2 * ‖g1‖ * |Δ| ≤ ‖h‖ * ‖g1‖ ^ 2 + ‖h‖⁻¹ * Δ ^ 2 := by
        have hsq : 0 ≤ (‖h‖ * ‖g1‖ - |Δ|) ^ 2 := sq_nonneg _
        have hmul : 2 * ‖h‖ * ‖g1‖ * |Δ| ≤ ‖h‖ ^ 2 * ‖g1‖ ^ 2 + Δ ^ 2 := by
          nlinarith only [hsq, sq_abs Δ]
        have hdiv := div_le_div_of_nonneg_right hmul hh_pos.le
        field_simp [hh_pos.ne'] at hdiv ⊢
        linarith only [hdiv]
      have hfac : 2 * (‖g0‖ + ‖g1‖) * (M * |Δ|) = M * (2 * ‖g0‖ * |Δ| + 2 * ‖g1‖ * |Δ|) := by ring
      calc
        2 * ⟪pVec, qVec⟫_ℝ ≤ M * (2 * ‖g0‖ * |Δ| + 2 * ‖g1‖ * |Δ|) := by linarith only [hcs, hfac]
        _ ≤ M * (‖h‖ * ‖g0‖ ^ 2 + ‖h‖ * ‖g1‖ ^ 2 + 2 * ‖h‖⁻¹ * Δ ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hM
              linarith only [ham0, ham1]
    have hq_sq : ‖qVec‖ ^ 2 ≤ M ^ 2 * Δ ^ 2 := by
      have h1 : ‖qVec‖ ^ 2 ≤ (M * |Δ|) ^ 2 :=
        sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
      simpa [mul_pow, sq_abs] using h1
    have hα_nn : 0 ≤ α x := hα₀.le.trans hαx.1
    have hterm1 : α x * ‖pVec‖ ^ 2 - α x * ‖g0‖ ^ 2 ≤
        α x * t * ‖g1‖ ^ 2 - α x * t * ‖g0‖ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_left hconv hα_nn
      have hring : α x * ((1 - t) * ‖g0‖ ^ 2 + t * ‖g1‖ ^ 2) - α x * ‖g0‖ ^ 2 =
          α x * t * ‖g1‖ ^ 2 - α x * t * ‖g0‖ ^ 2 := by ring
      linarith only [hm, hring]
    have hterm2 : α x * (2 * ⟪pVec, qVec⟫_ℝ) ≤
        Mα * M * (‖h‖ * ‖g0‖ ^ 2 + ‖h‖ * ‖g1‖ ^ 2 + 2 * ‖h‖⁻¹ * Δ ^ 2) := by
      calc
        α x * (2 * ⟪pVec, qVec⟫_ℝ)
            ≤ α x * (M * (‖h‖ * ‖g0‖ ^ 2 + ‖h‖ * ‖g1‖ ^ 2 + 2 * ‖h‖⁻¹ * Δ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcross hα_nn
        _ ≤ Mα * (M * (‖h‖ * ‖g0‖ ^ 2 + ‖h‖ * ‖g1‖ ^ 2 + 2 * ‖h‖⁻¹ * Δ ^ 2)) :=
              mul_le_mul_of_nonneg_right hαx.2 (by positivity)
        _ = Mα * M * (‖h‖ * ‖g0‖ ^ 2 + ‖h‖ * ‖g1‖ ^ 2 + 2 * ‖h‖⁻¹ * Δ ^ 2) := by ring
    have hterm3 : α x * ‖qVec‖ ^ 2 ≤ Mα * M ^ 2 * Δ ^ 2 := by
      calc
        α x * ‖qVec‖ ^ 2 ≤ α x * (M ^ 2 * Δ ^ 2) := mul_le_mul_of_nonneg_left hq_sq hα_nn
        _ ≤ Mα * (M ^ 2 * Δ ^ 2) := mul_le_mul_of_nonneg_right hαx.2 (by positivity)
        _ = Mα * M ^ 2 * Δ ^ 2 := by ring
    have hmul_expand : α x * (‖pVec‖ ^ 2 + 2 * ⟪pVec, qVec⟫_ℝ + ‖qVec‖ ^ 2) - α x * ‖g0‖ ^ 2 =
        (α x * ‖pVec‖ ^ 2 - α x * ‖g0‖ ^ 2) + α x * (2 * ⟪pVec, qVec⟫_ℝ) + α x * ‖qVec‖ ^ 2 := by
      ring
    linarith only [hterm1, hterm2, hterm3, hmul_expand]
  have hαη_g1_int : IntegrableOn (fun x ↦ α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2)
      (U : Set X) volume := by
    refine (hgrad_uh_U_int.const_mul Mα).mono'
      (((hα_meas.mono_measure (Measure.restrict_mono_set volume hUΩ)).mul
        hη.continuous.aestronglyMeasurable).mul hgrad_uh_U_int.aestronglyMeasurable) ?_
    filter_upwards [hα_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ))] with x hαx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hα₀.le.trans hαx.1)
      (hη01 x).1) (sq_nonneg _))]
    have hle : α x * η x ≤ Mα :=
      (mul_le_mul hαx.2 (hη01 x).2 (hη01 x).1 hMα_nn).trans_eq (mul_one Mα)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hαη_g0_int : IntegrableOn (fun x ↦ α x * η x * ‖W1p.gradient u x‖ ^ 2)
      (U : Set X) volume := by
    refine (hgrad_u_U_int.const_mul Mα).mono'
      (((hα_meas.mono_measure (Measure.restrict_mono_set volume hUΩ)).mul
        hη.continuous.aestronglyMeasurable).mul hgrad_u_U_int.aestronglyMeasurable) ?_
    filter_upwards [hα_ae.filter_mono (ae_mono (Measure.restrict_mono_set volume hUΩ))] with x hαx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hα₀.le.trans hαx.1)
      (hη01 x).1) (sq_nonneg _))]
    have hle : α x * η x ≤ Mα :=
      (mul_le_mul hαx.2 (hη01 x).2 (hη01 x).1 hMα_nn).trans_eq (mul_one Mα)
    exact mul_le_mul_of_nonneg_right hle (sq_nonneg _)
  have hcross_int : IntegrableOn
      (fun x ↦ Mα * M * (‖h‖ * ‖W1p.gradient u x‖ ^ 2 + ‖h‖ * ‖W1p.gradient u (x + h)‖ ^ 2 +
        2 * ‖h‖⁻¹ * (W1p.value u (x + h) - W1p.value u x) ^ 2)) (U : Set X) volume :=
    (((hgrad_u_U_int.const_mul ‖h‖).add (hgrad_uh_U_int.const_mul ‖h‖)).add
      (hval_diff_int.const_mul (2 * ‖h‖⁻¹))).const_mul (Mα * M)
  have hq_int : IntegrableOn
      (fun x ↦ Mα * M ^ 2 * (W1p.value u (x + h) - W1p.value u x) ^ 2) (U : Set X) volume :=
    hval_diff_int.const_mul (Mα * M ^ 2)
  have hsub_int : IntegrableOn
      (fun x ↦ α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2 - α x * η x * ‖W1p.gradient u x‖ ^ 2)
      (U : Set X) volume := hαη_g1_int.sub hαη_g0_int
  have hsub_cross_int : IntegrableOn
      (fun x ↦ (α x * η x * ‖W1p.gradient u (x + h)‖ ^ 2 - α x * η x * ‖W1p.gradient u x‖ ^ 2) +
        Mα * M * (‖h‖ * ‖W1p.gradient u x‖ ^ 2 + ‖h‖ * ‖W1p.gradient u (x + h)‖ ^ 2 +
          2 * ‖h‖⁻¹ * (W1p.value u (x + h) - W1p.value u x) ^ 2)) (U : Set X) volume :=
    hsub_int.add hcross_int
  have hint_d := integral_mono_ae (((hα_grad_int w).sub (hα_grad_int u)).mono_set hUΩ)
    (hsub_cross_int.add hq_int) hpt_d
  dsimp only [Pi.add_apply, Pi.sub_apply] at hint_d
  rw [integral_add hsub_cross_int hq_int, integral_add hsub_int hcross_int,
    integral_sub hαη_g1_int hαη_g0_int] at hint_d
  have hcross_le : ∫ x in (U : Set X),
      Mα * M * (‖h‖ * ‖W1p.gradient u x‖ ^ 2 + ‖h‖ * ‖W1p.gradient u (x + h)‖ ^ 2 +
        2 * ‖h‖⁻¹ * (W1p.value u (x + h) - W1p.value u x) ^ 2) ≤
      4 * Mα * M * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by
    have hg01_int : IntegrableOn
        (fun x ↦ ‖h‖ * ‖W1p.gradient u x‖ ^ 2 + ‖h‖ * ‖W1p.gradient u (x + h)‖ ^ 2)
        (U : Set X) volume :=
      (hgrad_u_U_int.const_mul ‖h‖).add (hgrad_uh_U_int.const_mul ‖h‖)
    rw [integral_const_mul, integral_add hg01_int (hval_diff_int.const_mul (2 * ‖h‖⁻¹)),
      integral_add (hgrad_u_U_int.const_mul ‖h‖) (hgrad_uh_U_int.const_mul ‖h‖),
      integral_const_mul, integral_const_mul, integral_const_mul]
    have hg0_le : ∫ x in (U : Set X), ‖W1p.gradient u x‖ ^ 2 ≤ ‖W1p.gradient u‖ ^ 2 := by
      rw [← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq u]
      exact setIntegral_mono_set (integrable_norm_gradient_sq u)
        (Eventually.of_forall fun _ ↦ sq_nonneg _) (Eventually.of_forall hUΩ)
    have hg1_le := integral_norm_sq_gradient_comp_add_le hUO u
    have h2inv : 2 * ‖h‖⁻¹ * ∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤
        2 * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by
      calc
        2 * ‖h‖⁻¹ * ∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2
            ≤ 2 * ‖h‖⁻¹ * (‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hval_diff_le (by positivity)
        _ = 2 * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by field_simp [hh_pos.ne']
    have hsum :
        ‖h‖ * (∫ x in (U : Set X), ‖W1p.gradient u x‖ ^ 2) +
          ‖h‖ * (∫ x in (U : Set X), ‖W1p.gradient u (x + h)‖ ^ 2) +
          2 * ‖h‖⁻¹ * (∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2) ≤
        4 * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by
      have hm0 := mul_le_mul_of_nonneg_left hg0_le hh_pos.le
      have hm1 := mul_le_mul_of_nonneg_left hg1_le hh_pos.le
      linarith only [hm0, hm1, h2inv]
    have hmul := mul_le_mul_of_nonneg_left hsum (mul_nonneg hMα_nn hM)
    have hrhs : Mα * M * (4 * ‖h‖ * ‖W1p.gradient u‖ ^ 2) =
        4 * Mα * M * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by ring
    linarith only [hmul, hrhs]
  have hq_le : ∫ x in (U : Set X), Mα * M ^ 2 * (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤
      Mα * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by
    rw [integral_const_mul]
    calc
      Mα * M ^ 2 * ∫ x in (U : Set X), (W1p.value u (x + h) - W1p.value u x) ^ 2
          ≤ Mα * M ^ 2 * (‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hval_diff_le (mul_nonneg hMα_nn (sq_nonneg M))
      _ = Mα * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by ring
  have hshift_term := shift_energy_cov_bound hcoeff hU hUO hη hη01 hM hgηM hsupp u hαη_g0_int
  have hcoeff_eq : (Lα + Mα * M) * ‖h‖ * ‖W1p.gradient u‖ ^ 2 +
      4 * Mα * M * ‖h‖ * ‖W1p.gradient u‖ ^ 2 =
      (Lα + 5 * Mα * M) * ‖h‖ * ‖W1p.gradient u‖ ^ 2 := by ring
  linarith only [hint_d, hcross_le, hq_le, hshift_term, hcoeff_eq]

private lemma varSteklovFormL_diag_sub_eq
    {Ω : Opens (WithLp 2 (ℝ × E))}
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (u w : W1p volume Ω 2)
    (hα_grad_int : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ α x * ‖W1p.gradient v x‖ ^ 2) (Ω : Set (WithLp 2 (ℝ × E))) volume)
    (hβ_val_int : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ β x * (W1p.value v x) ^ 2) (Ω : Set (WithLp 2 (ℝ × E))) volume) :
    let B := varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top
    B w w - B u u =
      (∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2)) +
      ∫ x in (Ω : Set (WithLp 2 (ℝ × E))),
        (β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2) := by
  let X := WithLp 2 (ℝ × E)
  intro B
  have hdiag : ∀ v : W1p volume Ω 2, B v v =
      (∫ x in (Ω : Set X), α x * ‖W1p.gradient v x‖ ^ 2) +
        ∫ x in (Ω : Set X), β x * (W1p.value v x) ^ 2 := fun v ↦ by
    rw [varSteklovFormL_apply, ← integral_add (hα_grad_int v) (hβ_val_int v)]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp only [real_inner_self_eq_norm_sq, sq])
  have hsubα :
      (∫ x in (Ω : Set X), (α x * ‖W1p.gradient w x‖ ^ 2 - α x * ‖W1p.gradient u x‖ ^ 2)) =
        (∫ x in (Ω : Set X), α x * ‖W1p.gradient w x‖ ^ 2) -
          ∫ x in (Ω : Set X), α x * ‖W1p.gradient u x‖ ^ 2 :=
    integral_sub (hα_grad_int w) (hα_grad_int u)
  have hsubβ :
      (∫ x in (Ω : Set X), (β x * (W1p.value w x) ^ 2 - β x * (W1p.value u x) ^ 2)) =
        (∫ x in (Ω : Set X), β x * (W1p.value w x) ^ 2) -
          ∫ x in (Ω : Set X), β x * (W1p.value u x) ^ 2 :=
    integral_sub (hβ_val_int w) (hβ_val_int u)
  rw [hdiag w, hdiag u, hsubα, hsubβ]
  ring

private lemma varSteklovFormL_shift_energy_aux
    {Ω U : Opens (WithLp 2 (ℝ × E))}
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (hU : U ≤ Ω) {h : WithLp 2 (ℝ × E)}
    (hUO : MapsTo (· + h) (U : Set (WithLp 2 (ℝ × E))) (Ω : Set (WithLp 2 (ℝ × E))))
    (hh_pos : 0 < ‖h‖)
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hgηM : ∀ x, ‖∇ η x‖ ≤ M)
    (hsupp : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆ U)
    (u δu : W1p volume Ω 2)
    (hval_δu_ae : W1p.value δu =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (U : Set (WithLp 2 (ℝ × E))).indicator
        (fun x ↦ η x * (W1p.value u (x + h) - W1p.value u x)))
    (hgrad_δu_ae : W1p.gradient δu =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
      (U : Set (WithLp 2 (ℝ × E))).indicator (fun x ↦
        η x • (W1p.gradient u (x + h) - W1p.gradient u x) +
          (W1p.value u (x + h) - W1p.value u x) • ∇ η x))
    (hval_diff_le : ∫ x in (U : Set (WithLp 2 (ℝ × E))),
      (W1p.value u (x + h) - W1p.value u x) ^ 2 ≤ ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2) :
    let strip : Set (WithLp 2 (ℝ × E)) := (Ω : Set (WithLp 2 (ℝ × E))) \
      ((· + h) '' (Ω : Set (WithLp 2 (ℝ × E))))
    (α₀ / 2) * (∫ x in (U : Set (WithLp 2 (ℝ × E))),
        (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) +
      α₀ * (∫ y in strip, η y * ‖W1p.gradient u y‖ ^ 2) ≤
      -2 * varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u δu +
        (Lα + 5 * Mα * M + 2 * Mβ) * ‖h‖ * ‖u‖ ^ 2 +
        (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  intro strip
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨hα₀, hα₀Mα, hLα_nn, hβ₀, hβ₀Mβ, hα_meas, hβ_meas, hα_ae, hβ_ae, -⟩
  have hMα_nn : 0 ≤ Mα := hα₀.le.trans hα₀Mα
  have hMβ_nn : 0 ≤ Mβ := hβ₀.le.trans hβ₀Mβ
  have hUΩ : (U : Set X) ⊆ (Ω : Set X) := SetLike.coe_subset_coe.2 hU
  let B := varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top
  let w : W1p volume Ω 2 := u + δu
  have hsymm_id : B δu δu = (B w w - B u u) - 2 * B u δu :=
    bilinear_sub_diag_eq B
      (varSteklovFormL_symm Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top) u δu
  have hval_u_sq_int : IntegrableOn (fun x ↦ (W1p.value u x) ^ 2) (Ω : Set X) volume := by
    have h2 := (memLp_two_iff_integrable_sq_norm
      (Lp.memLp (W1p.value u)).aestronglyMeasurable).1 (Lp.memLp (W1p.value u))
    exact h2.congr (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hval_u_U_int : IntegrableOn (fun x ↦ (W1p.value u x) ^ 2) (U : Set X) volume :=
    hval_u_sq_int.mono_set hUΩ
  have hval_uh_U_int : IntegrableOn (fun x ↦ (W1p.value u (x + h)) ^ 2) (U : Set X) volume :=
    integrableOn_comp_add_right_of_mapsTo hUO hval_u_sq_int
  have hval_diff_int : IntegrableOn (fun x ↦ (W1p.value u (x + h) - W1p.value u x) ^ 2)
      (U : Set X) volume := by
    have hmem : MemLp (fun x ↦ W1p.value u (x + h) - W1p.value u x) 2
        (volume.restrict (U : Set X)) :=
      ((Lp.memLp (W1p.value u)).comp_add_right_restrict_of_mapsTo hUO).sub
        ((Lp.memLp (W1p.value u)).mono_measure (Measure.restrict_mono_set volume hUΩ))
    exact ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem).congr
      (Eventually.of_forall fun x ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hgrad_u_U_int : IntegrableOn (fun x ↦ ‖W1p.gradient u x‖ ^ 2) (U : Set X) volume :=
    IntegrableOn.mono_set (integrable_norm_gradient_sq u) hUΩ
  have hgrad_uh_U_int : IntegrableOn (fun x ↦ ‖W1p.gradient u (x + h)‖ ^ 2) (U : Set X) volume :=
    integrableOn_comp_add_right_of_mapsTo hUO (integrable_norm_gradient_sq u)
  have hgrad_diff_int : IntegrableOn (fun x ↦ ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2)
      (U : Set X) volume := by
    have hmem : MemLp (fun x ↦ W1p.gradient u (x + h) - W1p.gradient u x) 2
        (volume.restrict (U : Set X)) :=
      ((Lp.memLp (W1p.gradient u)).comp_add_right_restrict_of_mapsTo hUO).sub
        ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set volume hUΩ))
    exact (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
  have hval_w_ae : W1p.value w =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ W1p.value u x +
        (U : Set X).indicator (fun y ↦ η y * (W1p.value u (y + h) - W1p.value u y)) x := by
    filter_upwards [W1p.value_add_ae u δu, hval_δu_ae] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]
  have hgrad_w_ae : W1p.gradient w =ᵐ[volume.restrict (Ω : Set X)]
      fun x ↦ W1p.gradient u x + (U : Set X).indicator (fun y ↦
        η y • (W1p.gradient u (y + h) - W1p.gradient u y) +
          (W1p.value u (y + h) - W1p.value u y) • ∇ η y) x := by
    have hgadd : W1p.gradient (u + δu) =ᵐ[volume.restrict (Ω : Set X)]
        ⇑(W1p.gradient u) + ⇑(W1p.gradient δu) := by
      simpa only [← W1p.gradientL_apply, map_add] using
        Lp.coeFn_add (W1p.gradient u) (W1p.gradient δu)
    filter_upwards [hgadd, hgrad_δu_ae] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]
  have hα_grad_int : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ α x * ‖W1p.gradient v x‖ ^ 2) (Ω : Set X) volume := fun v ↦ by
    refine (integrable_norm_gradient_sq v |>.const_mul Mα).mono'
      (hα_meas.mul (integrable_norm_gradient_sq v).aestronglyMeasurable) ?_
    filter_upwards [hα_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hα₀.le.trans hx.1) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have hβ_val_int : ∀ v : W1p volume Ω 2,
      IntegrableOn (fun x ↦ β x * (W1p.value v x) ^ 2) (Ω : Set X) volume := fun v ↦ by
    have hv2 : IntegrableOn (fun x ↦ (W1p.value v x) ^ 2) (Ω : Set X) volume := by
      have h2 := (memLp_two_iff_integrable_sq_norm
        (Lp.memLp (W1p.value v)).aestronglyMeasurable).1 (Lp.memLp (W1p.value v))
      exact h2.congr (Eventually.of_forall fun y ↦ by simp [Real.norm_eq_abs, sq_abs])
    refine (hv2.const_mul Mβ).mono' (hβ_meas.mul hv2.aestronglyMeasurable) ?_
    filter_upwards [hβ_ae] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hβ₀.le.trans hx.1) (sq_nonneg _))]
    exact mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
  have ha_split := varSteklovFormL_diag_sub_eq hcoeff u w hα_grad_int hβ_val_int
  have hlow_δu := shift_energy_lower_bound hcoeff hU hη hη01 hM hgηM u δu hgrad_δu_ae
    hval_diff_le hval_diff_int hgrad_diff_int
  have hreact_le := shift_energy_reaction_bound hcoeff hU hUO hh_pos hη01 u w hval_w_ae
    hval_diff_le hval_u_sq_int hval_u_U_int hval_uh_U_int hval_diff_int hβ_val_int
  have hdiff_le := shift_energy_diffusion_bound hcoeff hU hUO hh_pos hη hη01 hM hgηM hsupp u w
    hgrad_w_ae hval_diff_le hval_diff_int hgrad_u_U_int hgrad_uh_U_int hα_grad_int
  have hgrad_le_u : ‖W1p.gradient u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    rw [W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq u]
    linarith only [sq_nonneg ‖W1p.value u‖]
  have htermA : (Lα + 5 * Mα * M) * ‖h‖ * ‖W1p.gradient u‖ ^ 2 ≤
      (Lα + 5 * Mα * M) * ‖h‖ * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hgrad_le_u (by positivity)
  have htermB : (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 ≤
      (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hgrad_le_u (by positivity)
  have heqA : (Lα + 5 * Mα * M + 2 * Mβ) * ‖h‖ * ‖u‖ ^ 2 =
      (Lα + 5 * Mα * M) * ‖h‖ * ‖u‖ ^ 2 + 2 * Mβ * ‖h‖ * ‖u‖ ^ 2 := by ring
  have heqB : (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 =
      α₀ * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 +
        Mα * M ^ 2 * ‖h‖ ^ 2 * ‖W1p.gradient u‖ ^ 2 := by ring
  linarith only [hsymm_id, ha_split, hlow_δu, hreact_le, hdiff_le, htermA, htermB, heqA, heqB]

/-- Shared bilinear-form shift energy inequality for localized inward translations, keeping the
negative boundary-strip energy `-\alpha_0 \int_{\Sigma_h} \eta \|\nabla u\|^2` on the left-hand
side. -/
theorem varSteklovFormL_shift_energy_bound
    {Ω U : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    (hU : U ≤ Ω) {h : WithLp 2 (ℝ × E)}
    (hseg : ∀ x ∈ (U : Set (WithLp 2 (ℝ × E))), ∀ t ∈ Icc (0 : ℝ) 1,
      x + t • h ∈ (Ω : Set (WithLp 2 (ℝ × E))))
    {η : WithLp 2 (ℝ × E) → ℝ} (hη : ContDiff ℝ ∞ η)
    (hη01 : ∀ x, η x ∈ Icc (0 : ℝ) 1) {M : ℝ} (hM : 0 ≤ M)
    (hηM : ∀ x, |η x| ≤ M) (hgηM : ∀ x, ‖∇ η x‖ ≤ M)
    (hsupp : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η ⊆ U)
    (u : W1p volume Ω 2) :
    let hUO : MapsTo (· + h) (U : Set (WithLp 2 (ℝ × E))) (Ω : Set (WithLp 2 (ℝ × E))) :=
      fun x hx ↦ by simpa using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
    let δu := localizedShiftDiffL hU hUO η hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgηM x) hsupp u
    let strip : Set (WithLp 2 (ℝ × E)) := (Ω : Set (WithLp 2 (ℝ × E))) \
      ((· + h) '' (Ω : Set (WithLp 2 (ℝ × E))))
    (α₀ / 2) * (∫ x in (U : Set (WithLp 2 (ℝ × E))),
        (η x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) +
      α₀ * (∫ y in strip, η y * ‖W1p.gradient u y‖ ^ 2) ≤
      -2 * varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u δu +
        (Lα + 5 * Mα * M + 2 * Mβ) * ‖h‖ * ‖u‖ ^ 2 +
        (α₀ + Mα) * M ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 := by
  let X := WithLp 2 (ℝ × E)
  intro hUO δu strip
  rcases eq_or_ne h 0 with rfl | hh_ne
  · have hδu0 : δu = 0 := by
      apply W1p.ext_value
      rw [← W1p.valueL_apply (0 : W1p volume Ω 2), map_zero]
      apply Lp.ext
      filter_upwards [value_localizedShiftDiffL_ae hU hUO hη hM (fun x _ ↦ hηM x)
        (fun x _ ↦ hgηM x) hsupp u, Lp.coeFn_zero ℝ 2 (volume.restrict (Ω : Set X))] with x hx h0
      rw [hx, h0]
      by_cases hxU : x ∈ (U : Set X) <;> simp [hxU]
    have hstrip0 : strip = ∅ := by
      ext y
      simp only [strip, Set.mem_sdiff, mem_image, add_zero, exists_eq_right, and_not_self,
        mem_empty_iff_false]
    rw [hδu0, map_zero, hstrip0]
    simp only [add_zero, sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, integral_zero,
      Measure.restrict_empty, integral_zero_measure, zero_mul, le_rfl]
  · exact varSteklovFormL_shift_energy_aux hcoeff hU hUO (norm_pos_iff.2 hh_ne) hη hη01 hM hgηM
      hsupp u δu
      (value_localizedShiftDiffL_ae hU hUO hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgηM x) hsupp u)
      (gradient_localizedShiftDiffL_ae hU hUO hη hM (fun x _ ↦ hηM x) (fun x _ ↦ hgηM x) hsupp u)
      (integral_value_translate_sub_sq_le hΩ hb hseg u)



private lemma frontierTrace_localizedShiftDiffL_eq_zero
    {Ω U₀ : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    (hU₀ : U₀ ≤ Ω) {h : WithLp 2 (ℝ × E)}
    (hUO : MapsTo (· + h) (U₀ : Set (WithLp 2 (ℝ × E))) (Ω : Set (WithLp 2 (ℝ × E))))
    {η₀ : WithLp 2 (ℝ × E) → ℝ} {M₀ : ℝ}
    (hη₀ : ContDiff ℝ ∞ η₀) (hM₀ : 0 ≤ M₀)
    (hη₀M : ∀ x, |η₀ x| ≤ M₀) (hgη₀M : ∀ x, ‖∇ η₀ x‖ ≤ M₀)
    (hsupp₀ : tsupport η₀ ⊆ U₀)
    (hsuppU : (Ω : Set (WithLp 2 (ℝ × E))) ∩ tsupport η₀ ⊆ U₀)
    (v : W1p volume Ω 2) :
    W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb
      (localizedShiftDiffL hU₀ hUO η₀ hη₀ hM₀ (fun x _ ↦ hη₀M x)
        (fun x _ ↦ hgη₀M x) hsuppU v) = 0 := by
  let X := WithLp 2 (ℝ × E)
  let δOp : W1p volume Ω 2 →L[ℝ] W1p volume Ω 2 :=
    localizedShiftDiffL hU₀ hUO η₀ hη₀ hM₀ (fun x _ ↦ hη₀M x) (fun x _ ↦ hgη₀M x) hsuppU
  have heq : ⇑((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp δOp) =
      fun _ ↦ (0 : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set X))) :=
    (W1p.denseRange_restrictL_ofTestFunctionₗ_top (p := 2)
      ENNReal.ofNat_ne_top hΩ hb).equalizer
      ((W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb).comp δOp).continuous
      continuous_const (funext fun φ₀ ↦ ?_)
  · exact congrFun heq v
  · let u₀ := W1p.restrictL (le_top : Ω ≤ ⊤) (W1p.ofTestFunctionₗ volume ⊤ 2 φ₀)
    have hu₀_val : W1p.value u₀ =ᵐ[volume.restrict (Ω : Set X)] (φ₀ : X → ℝ) :=
      W1p.value_restrictL_ofTestFunctionₗ_ae (le_top : Ω ≤ ⊤) φ₀
    have hδu₀_val : W1p.value (δOp u₀) =ᵐ[volume.restrict (Ω : Set X)]
        fun x ↦ η₀ x * ((φ₀ : X → ℝ) (x + h) - (φ₀ : X → ℝ) x) := by
      filter_upwards [value_localizedShiftDiffL_ae hU₀ hUO hη₀ hM₀ (fun x _ ↦ hη₀M x)
          (fun x _ ↦ hgη₀M x) hsuppU u₀,
        ae_restrict_of_ae ((ae_restrict_iff' U₀.isOpen.measurableSet).1
          (ae_comp_add_right_of_mapsTo hUO hu₀_val)),
        hu₀_val, ae_restrict_mem Ω.isOpen.measurableSet] with x hx hx1 hx2 _
      rw [hx]
      by_cases hxU : x ∈ (U₀ : Set X)
      · rw [indicator_of_mem hxU, hx1 hxU, hx2]
      · have hnot : x ∉ tsupport η₀ := fun hts ↦ hxU (hsupp₀ hts)
        rw [indicator_of_notMem hxU, image_eq_zero_of_notMem_tsupport hnot, zero_mul]
    have htr_ae := W1p.frontierTrace_ae_eq_of_continuousOn ENNReal.ofNat_ne_top hΩ hb
      (hη₀.continuous.mul ((φ₀.continuous.comp (continuous_id.add continuous_const)).sub
        φ₀.continuous)).continuousOn hδu₀_val
    apply Lp.ext
    filter_upwards [htr_ae, Lp.coeFn_zero ℝ 2 _,
      ae_restrict_mem isClosed_frontier.measurableSet] with x hx h0 hxF
    have hnotΩ : x ∉ (Ω : Set X) := (Ω.isOpen.frontier_eq ▸ hxF).2
    have hnot : x ∉ tsupport η₀ := fun hts ↦ hnotΩ (hU₀ (hsupp₀ hts))
    dsimp only [Function.comp_apply]
    rw [ContinuousLinearMap.comp_apply]
    change (W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb (δOp u₀) : X → ℝ) x =
      (0 : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set X))) x
    rw [hx, h0, Pi.mul_apply, image_eq_zero_of_notMem_tsupport hnot, zero_mul, Pi.zero_apply]

/-- **Savar\'e's interior all-directions shift bound**: if a smooth cutoff `\eta_0 \equiv 1` on
`V_0` has compact support inside an open set `U_0 \subseteq \Omega` whose `\varepsilon`-shifted
segments stay inside `\Omega`, then there exists `C_{\mathrm{int}} \ge 0` (independent of `f` and
`h`) such that every measurable representative `g` of `\nabla(\mathrm{varSteklovSourceSol}\,f)`
satisfies `\int_{V_0} \|g(x + h) - g(x)\|^2\,dx \le C_{\mathrm{int}} \|f\|^2 \|h\|` for all
`h \in B(0, \varepsilon)`. -/
theorem savare_interior_shift_bound
    {Ω : Opens (WithLp 2 (ℝ × E))} {L : ℝ≥0}
    (hΩ : (Ω : Set (WithLp 2 (ℝ × E))).IsLipschitzDomainWith L)
    (hb : IsBounded (Ω : Set (WithLp 2 (ℝ × E))))
    {α β : WithLp 2 (ℝ × E) → ℝ} {α₀ Mα Lα β₀ Mβ : ℝ}
    (hcoeff : IsEllipticSteklovCoeff Ω α β α₀ Mα Lα β₀ Mβ)
    {U₀ : Opens (WithLp 2 (ℝ × E))} (hU₀ : U₀ ≤ Ω) {ε : ℝ} (hε : 0 < ε)
    (hseg₀ : ∀ h ∈ ball (0 : WithLp 2 (ℝ × E)) ε,
      ∀ x ∈ (U₀ : Set (WithLp 2 (ℝ × E))), ∀ t ∈ Icc (0 : ℝ) 1,
        x + t • h ∈ (Ω : Set (WithLp 2 (ℝ × E))))
    {V₀ : Set (WithLp 2 (ℝ × E))} {η₀ : WithLp 2 (ℝ × E) → ℝ} {M₀ : ℝ}
    (hη₀ : ContDiff ℝ ∞ η₀) (hη₀01 : ∀ x, η₀ x ∈ Icc (0 : ℝ) 1) (hM₀ : 0 ≤ M₀)
    (hη₀M : ∀ x, |η₀ x| ≤ M₀) (hgη₀M : ∀ x, ‖∇ η₀ x‖ ≤ M₀)
    (hsupp₀ : tsupport η₀ ⊆ U₀) (hη₀V : ∀ x ∈ V₀, η₀ x = 1) :
    ∃ C_int : ℝ, 0 ≤ C_int ∧
      ∀ (f : Lp ℝ 2 (frontierSurfaceMeasure (Ω : Set (WithLp 2 (ℝ × E)))))
        {g : WithLp 2 (ℝ × E) → WithLp 2 (ℝ × E)},
        Measurable g →
        g =ᵐ[volume.restrict (Ω : Set (WithLp 2 (ℝ × E)))]
          W1p.gradient (varSteklovSourceSol hΩ hb hcoeff f) →
        ∀ h ∈ ball (0 : WithLp 2 (ℝ × E)) ε,
          ∫⁻ x in V₀, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤
            ENNReal.ofReal (C_int * ‖f‖ ^ 2 * ‖h‖) := by
  let X := WithLp 2 (ℝ × E)
  rcases (isEllipticSteklovCoeff_iff Ω α β α₀ Mα Lα β₀ Mβ).1 hcoeff with
    ⟨hα₀, hα₀Mα, hLα_nn, hβ₀, hβ₀Mβ, -, -, -, -, -⟩
  have hMα_nn : 0 ≤ Mα := hα₀.le.trans hα₀Mα
  have hMβ_nn : 0 ≤ Mβ := hβ₀.le.trans hβ₀Mβ
  set C_sol : ℝ := ‖W1p.frontierTrace (p := 2) ENNReal.ofNat_ne_top hΩ hb‖ / min α₀ β₀
  have hC_sol_nn : 0 ≤ C_sol := div_nonneg (norm_nonneg _) (lt_min hα₀ hβ₀).le
  set C_int : ℝ := (2 / α₀) *
    (((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) * C_sol ^ 2)
  have hC_int_nn : 0 ≤ C_int := by positivity
  refine ⟨C_int, hC_int_nn, fun f g _ hg_ae h hh_ball ↦ ?_⟩
  have hh_lt : ‖h‖ < ε := by simpa [mem_ball_zero_iff] using hh_ball
  let u := varSteklovSourceSol hΩ hb hcoeff f
  have hseg : ∀ x ∈ (U₀ : Set X), ∀ t ∈ Icc (0 : ℝ) 1, x + t • h ∈ (Ω : Set X) :=
    hseg₀ h hh_ball
  have hUO : MapsTo (· + h) (U₀ : Set X) (Ω : Set X) :=
    fun x hx ↦ by simpa using hseg x hx 1 ⟨zero_le_one, le_rfl⟩
  have hsuppU : (Ω : Set X) ∩ tsupport η₀ ⊆ U₀ := fun _ hx ↦ hsupp₀ hx.2
  have hV₀_sub : V₀ ⊆ (U₀ : Set X) := fun x hxV ↦
    hsupp₀ (subset_tsupport η₀ (by simp [Function.mem_support, hη₀V x hxV]))
  let δu : W1p volume Ω 2 :=
    localizedShiftDiffL hU₀ hUO η₀ hη₀ hM₀ (fun x _ ↦ hη₀M x) (fun x _ ↦ hgη₀M x) hsuppU u
  let strip : Set X := (Ω : Set X) \ ((· + h) '' (Ω : Set X))
  have hstrip_meas : MeasurableSet strip :=
    Ω.isOpen.measurableSet.diff
      ((measurableEmbedding_addRight h).measurableSet_image.2 Ω.isOpen.measurableSet)
  set I_U : ℝ :=
    ∫ x in (U₀ : Set X), (η₀ x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2
  set I_strip : ℝ := ∫ y in strip, η₀ y * ‖W1p.gradient u y‖ ^ 2
  have henergy :
      (α₀ / 2) * I_U + α₀ * I_strip ≤
        -2 * varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u δu +
          (Lα + 5 * Mα * M₀ + 2 * Mβ) * ‖h‖ * ‖u‖ ^ 2 +
          (α₀ + Mα) * M₀ ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 :=
    varSteklovFormL_shift_energy_bound hΩ hb hcoeff hU₀ hseg hη₀ hη₀01 hM₀
      hη₀M hgη₀M hsuppU u
  have hvar0 : varSteklovFormL Ω hcoeff.memLp_alpha_top hcoeff.memLp_beta_top u δu = 0 := by
    rw [varSteklovSourceSol_spec hΩ hb hcoeff f δu,
      frontierTrace_localizedShiftDiffL_eq_zero hΩ hb hU₀ hUO hη₀ hM₀ hη₀M hgη₀M hsupp₀ hsuppU u,
      inner_zero_right]
  have hstrip_nn : 0 ≤ α₀ * I_strip :=
    mul_nonneg hα₀.le
      (setIntegral_nonneg hstrip_meas fun y _ ↦ mul_nonneg (hη₀01 y).1 (sq_nonneg _))
  have hu_le : ‖u‖ ^ 2 ≤ C_sol ^ 2 * ‖f‖ ^ 2 := by
    have h1 : ‖u‖ ≤ C_sol * ‖f‖ := norm_varSteklovSourceSol_le hΩ hb hcoeff f
    have h2 : ‖u‖ ^ 2 ≤ (C_sol * ‖f‖) ^ 2 :=
      sq_le_sq.2 (by rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)])
    simpa [mul_pow] using h2
  have hU₀_bound : I_U ≤ C_int * ‖f‖ ^ 2 * ‖h‖ := by
    have hh2_le : ‖h‖ ^ 2 ≤ ε * ‖h‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right hh_lt.le (norm_nonneg h)
    have h1 : (α₀ + Mα) * M₀ ^ 2 * ‖h‖ ^ 2 * ‖u‖ ^ 2 ≤
        (α₀ + Mα) * M₀ ^ 2 * ε * ‖h‖ * ‖u‖ ^ 2 := by
      have h1a := mul_le_mul_of_nonneg_left hh2_le (by positivity : 0 ≤ (α₀ + Mα) * M₀ ^ 2)
      have h1b := mul_le_mul_of_nonneg_right h1a (sq_nonneg ‖u‖)
      simpa only [mul_assoc] using h1b
    have h2 : ((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) * ‖h‖ * ‖u‖ ^ 2 ≤
        ((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) * ‖h‖ * (C_sol ^ 2 * ‖f‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hu_le (by positivity)
    have hstep : (α₀ / 2) * I_U ≤
        (((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) * C_sol ^ 2) *
          ‖f‖ ^ 2 * ‖h‖ := by
      rw [hvar0, mul_zero, zero_add] at henergy
      have heq_a : ((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) * ‖h‖ * ‖u‖ ^ 2 =
          (Lα + 5 * Mα * M₀ + 2 * Mβ) * ‖h‖ * ‖u‖ ^ 2 +
            (α₀ + Mα) * M₀ ^ 2 * ε * ‖h‖ * ‖u‖ ^ 2 := by ring
      have heq_b : ((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) * ‖h‖ *
            (C_sol ^ 2 * ‖f‖ ^ 2) =
          (((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) * C_sol ^ 2) *
            ‖f‖ ^ 2 * ‖h‖ := by ring
      linarith only [henergy, hstrip_nn, h1, h2, heq_a, heq_b]
    have hmul := mul_le_mul_of_nonneg_left hstep (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hα₀.le)
    have hleft : (2 / α₀) * ((α₀ / 2) * I_U) = I_U := by field_simp [hα₀.ne']
    have hright : (2 / α₀) * ((((Lα + 5 * Mα * M₀ + 2 * Mβ) + (α₀ + Mα) * M₀ ^ 2 * ε) *
        C_sol ^ 2) * ‖f‖ ^ 2 * ‖h‖) = C_int * ‖f‖ ^ 2 * ‖h‖ := by
      rw [show C_int = (2 / α₀) * (((Lα + 5 * Mα * M₀ + 2 * Mβ) +
        (α₀ + Mα) * M₀ ^ 2 * ε) * C_sol ^ 2) from rfl]
      ring
    linarith only [hmul, hleft, hright]
  have hηg_diff_int : IntegrableOn
      (fun x ↦ (η₀ x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2)
      (U₀ : Set X) volume := by
    have hmem : MemLp (fun x ↦ W1p.gradient u (x + h) - W1p.gradient u x) 2
        (volume.restrict (U₀ : Set X)) :=
      ((Lp.memLp (W1p.gradient u)).comp_add_right_restrict_of_mapsTo hUO).sub
        ((Lp.memLp (W1p.gradient u)).mono_measure (Measure.restrict_mono_set volume
          (SetLike.coe_subset_coe.2 hU₀)))
    have hdiff_int := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).1 hmem
    refine hdiff_int.mono'
      (((hη₀.continuous.pow 2).aestronglyMeasurable).mul hdiff_int.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    have hsq1 : (η₀ x) ^ 2 ≤ 1 := by
      rw [sq]
      exact (mul_le_mul (hη₀01 x).2 (hη₀01 x).2 (hη₀01 x).1 zero_le_one).trans_eq (one_mul 1)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hsq1
      (sq_nonneg ‖W1p.gradient u (x + h) - W1p.gradient u x‖)
  have hcongr_V₀ :
      ∀ᵐ x ∂volume.restrict V₀,
        ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2) ≤
          ENNReal.ofReal ((η₀ x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) := by
    have h1 := (ae_comp_add_right_of_mapsTo hUO hg_ae).filter_mono
      (ae_mono (Measure.restrict_mono_set volume hV₀_sub))
    have h2 := hg_ae.filter_mono
      (ae_mono (Measure.restrict_mono_set volume (hV₀_sub.trans (SetLike.coe_subset_coe.2 hU₀))))
    have h3 : ∀ᵐ x ∂volume.restrict V₀, η₀ x = 1 := by
      have hm : MeasurableSet {x : X | ¬ η₀ x = 1} :=
        (isClosed_eq hη₀.continuous continuous_const).measurableSet.compl
      rw [ae_iff, Measure.restrict_apply hm]
      have hemp : {x : X | ¬ η₀ x = 1} ∩ V₀ = ∅ := by
        ext x
        simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rintro ⟨hne, hxV⟩
        exact hne (hη₀V x hxV)
      rw [hemp, measure_empty]
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, one_pow, one_mul]
  calc
    ∫⁻ x in V₀, ENNReal.ofReal (‖g (x + h) - g x‖ ^ 2)
        ≤ ∫⁻ x in V₀,
            ENNReal.ofReal ((η₀ x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) :=
          lintegral_mono_ae hcongr_V₀
    _ ≤ ∫⁻ x in (U₀ : Set X),
          ENNReal.ofReal ((η₀ x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) :=
          lintegral_mono_set hV₀_sub
    _ = ENNReal.ofReal (∫ x in (U₀ : Set X),
          (η₀ x) ^ 2 * ‖W1p.gradient u (x + h) - W1p.gradient u x‖ ^ 2) :=
          (ofReal_integral_eq_lintegral_ofReal hηg_diff_int
            (Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _))).symm
    _ ≤ ENNReal.ofReal (C_int * ‖f‖ ^ 2 * ‖h‖) := ENNReal.ofReal_le_ofReal hU₀_bound

end EnergyShift

end TauCeti
