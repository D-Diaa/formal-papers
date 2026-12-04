/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PDE.PhaseField.OptimalProfile
public import PaperLib.Analysis.PDE.PhaseField.TubularCalculus
public import Mathlib.Analysis.InnerProductSpace.NormDet
public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Integral.Bochner.Set

import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.NormDet
import TauCeti.MeasureTheory.Function.AreaFormula.Integral
import TauCeti.MeasureTheory.Function.Coarea.Real

/-!
# Tubular Coarea and Parallel-Surface Area Pullback

Reusable three-dimensional tubular coarea and parallel-surface Hausdorff area pullback
infrastructure on eikonal tubular neighborhoods in `EuclideanSpace ℝ (Fin 3)` with 2-dimensional
Euclidean Hausdorff surface measure `μHE[2]`:

1. **Exact real-valued tubular coarea formula**: unit coarea Jacobian and surjectivity of the
   Fréchet derivative on eikonal sets, extended and real-valued tubular coarea on measurable
   subsets of `openTube d δ`, fiberwise `μHE[2]`-integrability, outer slice-integral
   integrability, and rescaled coarea in the stretched normal coordinate `z = d(x) / ε`.
2. **Parallel-surface area pullback and finite Hausdorff area**: continuity, strict positivity,
   and uniform bounds for the Weingarten shift determinant
   `1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x`, finite 2D Hausdorff measure of compact
   $C^2$ eikonal zero-level sets via local implicit-function graph charts and `TauCeti`'s
   injective area formula, exact parallel-surface area pullback for `lintegral`, `IntegrableOn`,
   and Bochner integrals, parallel-surface area bounds, finite tubular volume, and strict
   positivity of surface area for nonempty compact zero-level sets.

## Main declarations

- Section 1 (Tubular coarea): `PhaseField.normDet_adjoint_fderiv_eq_one_of_isEikonalOn`,
  `PhaseField.surjective_fderiv_of_isEikonalOn`, `PhaseField.lintegral_tubular_coarea`,
  `PhaseField.ae_integrableOn_levelSet_of_integrableOn`,
  `PhaseField.integrableOn_levelSet_integral`, `PhaseField.tubular_coarea_integral`,
  `PhaseField.tubular_coarea_rescaled`.
- Section 2 (Parallel-surface pullback): `PhaseField.continuousOn_extMeanCurv`,
  `PhaseField.continuousOn_extGaussCurv`, `PhaseField.shiftDet_pos`,
  `PhaseField.exists_bound_shiftDet`, `PhaseField.levelSet_zero_hausdorffMeasure_lt_top`,
  `PhaseField.lintegral_levelSet_eq_lintegral_levelSet_zero_mul_shiftDet`,
  `PhaseField.integrableOn_levelSet_iff_integrableOn_levelSet_zero_mul_shiftDet`,
  `PhaseField.integral_levelSet_eq_integral_levelSet_zero_mul_shiftDet`,
  `PhaseField.integrableOn_levelSet_zero_of_continuousOn`,
  `PhaseField.hausdorffMeasure_levelSet_le`,
  `PhaseField.volume_openTube_lt_top`, `PhaseField.levelSet_zero_hausdorffMeasure_pos`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace MeasureTheory NNReal

namespace PhaseField

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Section 1: Exact real-valued tubular coarea formula on eikonal tubes -/

section TubularCoarea

private lemma differentiableAt_of_isEikonalOn {d : E3 → ℝ} {U : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d U) {x : E3} (hx : x ∈ U) :
    DifferentiableAt ℝ d x := by
  by_contra hnd
  have h0 : gradient d x = 0 := by rw [gradient, fderiv_zero_of_not_differentiableAt hnd, map_zero]
  have h1 := heik.2 x hx; rw [h0, norm_zero] at h1; norm_num at h1

/-- At every point of an eikonal set $U \subseteq \mathbb{R}^3$, the coarea Jacobian
`‖(fderiv ℝ d x).adjoint‖_det` equals `1`. -/
theorem normDet_adjoint_fderiv_eq_one_of_isEikonalOn {d : E3 → ℝ} {U : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d U) {x : E3} (hx : x ∈ U) :
    (fderiv ℝ d x).adjoint.normDet = 1 := by
  have hd := differentiableAt_of_isEikonalOn heik hx
  rw [ContinuousLinearMap.normDet_adjoint_eq_norm, hd.hasGradientAt.hasFDerivAt.fderiv,
    LinearIsometryEquiv.norm_map, heik.2 x hx]

/-- At every point of an eikonal set $U \subseteq \mathbb{R}^3$, `fderiv ℝ d x` is surjective. -/
theorem surjective_fderiv_of_isEikonalOn {d : E3 → ℝ} {U : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d U) {x : E3} (hx : x ∈ U) :
    Function.Surjective (fderiv ℝ d x) := by
  have hd := differentiableAt_of_isEikonalOn heik hx
  refine fun c ↦ ⟨c • gradient d x, ?_⟩
  rw [hd.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply,
    inner_smul_right, real_inner_self_eq_norm_sq, heik.2 x hx, one_pow, mul_one]

private lemma inter_levelSet_eq_empty_of_notMem_Ioo {d : E3 → ℝ} {δ r : ℝ} {s : Set E3}
    (hs_sub : s ⊆ EuclideanGeometry.openTube d δ) (hr : r ∉ Set.Ioo (-δ) δ) :
    s ∩ EuclideanGeometry.levelSet d r = ∅ := by
  ext x
  simp only [mem_inter_iff, EuclideanGeometry.mem_levelSet_iff, mem_empty_iff_false, iff_false,
    not_and]
  exact fun hxs hdx ↦ hr (abs_lt.mp (hdx ▸ hs_sub hxs))

/-- Extended nonnegative tubular coarea formula on any measurable subset `s ⊆ openTube d δ` of an
eikonal tube in $\mathbb{R}^3$. -/
theorem lintegral_tubular_coarea {d : E3 → ℝ} {δ : ℝ} {s : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hs : MeasurableSet s) (hs_sub : s ⊆ EuclideanGeometry.openTube d δ)
    {g : E3 → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ x in s, g x =
      ∫⁻ r in Set.Ioo (-δ) δ, ∫⁻ x in s ∩ EuclideanGeometry.levelSet d r, g x ∂μHE[2] := by
  have hco := MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hs.nullMeasurableSet (fun x hx ↦ differentiableAt_of_isEikonalOn heik (hs_sub hx))
    (fun x hx ↦ surjective_fderiv_of_isEikonalOn heik (hs_sub hx)) hg
  have hfin : Module.finrank ℝ E3 - Module.finrank ℝ ℝ = 2 := by simp
  rw [hfin] at hco
  have hlhs : ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ d x).adjoint.normDet * g x =
      ∫⁻ x in s, g x := setLIntegral_congr_fun hs fun x hx ↦ by
    rw [normDet_adjoint_fderiv_eq_one_of_isEikonalOn heik (hs_sub hx), ENNReal.ofReal_one, one_mul]
  rw [hlhs] at hco; rw [hco, ← lintegral_indicator measurableSet_Ioo]
  refine lintegral_congr fun r ↦ ?_
  by_cases hr : r ∈ Set.Ioo (-δ) δ
  · rw [indicator_of_mem hr]; rfl
  · rw [indicator_of_notMem hr]
    change ∫⁻ x in s ∩ EuclideanGeometry.levelSet d r, g x ∂μHE[2] = 0
    rw [inter_levelSet_eq_empty_of_notMem_Ioo hs_sub hr, Measure.restrict_empty,
      lintegral_zero_measure]

private lemma ae_eq_on_levelSet_of_ae_eq {d : E3 → ℝ} {δ : ℝ} {s : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hs : MeasurableSet s) (hs_sub : s ⊆ EuclideanGeometry.openTube d δ)
    {h h' : E3 → ℝ} (hae : h =ᵐ[volume.restrict s] h') :
    ∀ᵐ r : ℝ, h =ᵐ[μHE[2].restrict (s ∩ EuclideanGeometry.levelSet d r)] h' := by
  set E := {x : E3 | h x ≠ h' x}; set N := s ∩ toMeasurable volume (s ∩ E)
  have hN_meas : MeasurableSet N := hs.inter (measurableSet_toMeasurable volume (s ∩ E))
  have hN_vol : volume N = 0 := by
    have hE0 : volume (s ∩ E) = 0 := by
      have h1 : (volume.restrict s) E = 0 := ae_iff.mp hae
      rwa [Measure.restrict_apply' hs, inter_comm] at h1
    exact measure_mono_null inter_subset_right (by rwa [measure_toMeasurable])
  let indN : E3 → ℝ≥0∞ := N.indicator (1 : E3 → ℝ≥0∞)
  have hindN_meas : Measurable indN := measurable_const.indicator hN_meas
  have hco := MeasureTheory.lintegral_normDet_adjoint_fderiv_mul_eq_lintegral_setLIntegral_fiber
    hs.nullMeasurableSet (fun x hx ↦ differentiableAt_of_isEikonalOn heik (hs_sub hx))
    (fun x hx ↦ surjective_fderiv_of_isEikonalOn heik (hs_sub hx)) hindN_meas
  have hfin : Module.finrank ℝ E3 - Module.finrank ℝ ℝ = 2 := by simp
  rw [hfin] at hco
  have hzero : ∫⁻ r : ℝ, ∫⁻ x in s ∩ d ⁻¹' {r}, indN x ∂μHE[2] = 0 := by
    rw [← hco]
    calc ∫⁻ x in s, ENNReal.ofReal (fderiv ℝ d x).adjoint.normDet * indN x
        = ∫⁻ x in s, indN x := setLIntegral_congr_fun hs fun x hx ↦ by
          rw [normDet_adjoint_fderiv_eq_one_of_isEikonalOn heik (hs_sub hx),
            ENNReal.ofReal_one, one_mul]
      _ = volume (N ∩ s) := by
          change ∫⁻ x in s, N.indicator 1 x = volume (N ∩ s)
          rw [lintegral_indicator_one hN_meas, Measure.restrict_apply hN_meas]
      _ = 0 := measure_mono_null inter_subset_left hN_vol
  have hae_meas : AEMeasurable
      (fun r : ℝ ↦ ∫⁻ x in s ∩ d ⁻¹' {r}, indN x ∂μHE[2]) volume := by
    simpa [hfin] using MeasureTheory.aemeasurable_setLIntegral_fiber_of_hasFDerivWithinAt
      (f := d) volume hs.nullMeasurableSet
      (fun x hx ↦ (differentiableAt_of_isEikonalOn heik (hs_sub hx)).hasFDerivAt.hasFDerivWithinAt)
      hindN_meas
  filter_upwards [(lintegral_eq_zero_iff' hae_meas).mp hzero] with r hr
  change ∀ᵐ x ∂(μHE[2].restrict (s ∩ EuclideanGeometry.levelSet d r)), h x = h' x
  rw [ae_iff]
  have hsub : {x : E3 | ¬h x = h' x} ⊆ N ∪ sᶜ := fun x hx ↦ by
    by_cases hxs : x ∈ s
    · exact Or.inl ⟨hxs, subset_toMeasurable volume (s ∩ E) ⟨hxs, hx⟩⟩
    · exact Or.inr hxs
  have hN_fib : μHE[2].restrict (s ∩ EuclideanGeometry.levelSet d r) N = 0 := by
    have hr' : ∫⁻ x in s ∩ EuclideanGeometry.levelSet d r, N.indicator 1 x ∂μHE[2] = 0 := hr
    rwa [lintegral_indicator_one hN_meas] at hr'
  have hsc_fib : μHE[2].restrict (s ∩ EuclideanGeometry.levelSet d r) sᶜ = 0 := by
    rw [Measure.restrict_apply hs.compl]
    have : sᶜ ∩ (s ∩ EuclideanGeometry.levelSet d r) = ∅ := by
      ext x; simp only [mem_inter_iff, mem_compl_iff, mem_empty_iff_false, iff_false]; tauto
    rw [this, measure_empty]
  exact measure_mono_null hsub (measure_union_null hN_fib hsc_fib)

private lemma coarea_nnreal_aux {d : E3 → ℝ} {δ : ℝ} {s : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hs : MeasurableSet s) (hs_sub : s ⊆ EuclideanGeometry.openTube d δ)
    {g : E3 → ℝ≥0} (hg : Measurable g) (hint : IntegrableOn (fun x ↦ (g x : ℝ)) s) :
    (∀ᵐ r : ℝ, IntegrableOn (fun x ↦ (g x : ℝ)) (s ∩ EuclideanGeometry.levelSet d r) μHE[2]) ∧
    Integrable (fun r : ℝ ↦ ∫ x in s ∩ EuclideanGeometry.levelSet d r, (g x : ℝ) ∂μHE[2]) ∧
    ∫ x in s, (g x : ℝ) =
      ∫ r : ℝ, ∫ x in s ∩ EuclideanGeometry.levelSet d r, (g x : ℝ) ∂μHE[2] := by
  have hint' : IntegrableOn (fun x ↦ (fderiv ℝ d x).adjoint.normDet * (g x : ℝ)) s :=
    hint.congr_fun (fun x hx ↦ by
      rw [normDet_adjoint_fderiv_eq_one_of_isEikonalOn heik (hs_sub hx), one_mul]) hs
  have hfin : Module.finrank ℝ E3 - Module.finrank ℝ ℝ = 2 := by simp
  have hd : ∀ x ∈ s, DifferentiableAt ℝ d x :=
    fun x hx ↦ differentiableAt_of_isEikonalOn heik (hs_sub hx)
  have hsurj : ∀ x ∈ s, Function.Surjective (fderiv ℝ d x) :=
    fun x hx ↦ surjective_fderiv_of_isEikonalOn heik (hs_sub hx)
  have h1 := MeasureTheory.ae_integrableOn_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs.nullMeasurableSet hd hsurj hg hint'
  have h2 := MeasureTheory.integrable_setIntegral_fiber_of_integrable_normDet_adjoint_fderiv_mul
    hs.nullMeasurableSet hd hsurj hg hint'
  have h3 := MeasureTheory.integral_normDet_adjoint_fderiv_mul_eq_integral_setIntegral_fiber
    hs.nullMeasurableSet hd hsurj hg hint'
  rw [hfin] at h1 h2 h3
  have hlhs : ∫ x in s, (fderiv ℝ d x).adjoint.normDet * (g x : ℝ) = ∫ x in s, (g x : ℝ) :=
    setIntegral_congr_fun hs fun x hx ↦ by
      rw [normDet_adjoint_fderiv_eq_one_of_isEikonalOn heik (hs_sub hx), one_mul]
  rw [hlhs] at h3; exact ⟨h1, h2, h3⟩

private lemma coarea_real_aux {d : E3 → ℝ} {δ : ℝ} {s : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hs : MeasurableSet s) (hs_sub : s ⊆ EuclideanGeometry.openTube d δ)
    {h : E3 → ℝ} (hint : IntegrableOn h s) :
    (∀ᵐ r : ℝ, IntegrableOn h (s ∩ EuclideanGeometry.levelSet d r) μHE[2]) ∧
    Integrable (fun r : ℝ ↦ ∫ x in s ∩ EuclideanGeometry.levelSet d r, h x ∂μHE[2]) ∧
    ∫ x in s, h x =
      ∫ r : ℝ, ∫ x in s ∩ EuclideanGeometry.levelSet d r, h x ∂μHE[2] := by
  let h' : E3 → ℝ := hint.aestronglyMeasurable.mk h
  have hh'_meas : Measurable h' := hint.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hae : h =ᵐ[volume.restrict s] h' := hint.aestronglyMeasurable.ae_eq_mk
  have hint' : IntegrableOn h' s := hint.congr_fun_ae hae
  have hgp_int : IntegrableOn (fun x ↦ ((Real.toNNReal (h' x) : ℝ))) s := by
    refine hint'.norm.mono' hh'_meas.real_toNNReal.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.toNNReal (h' x)).coe_nonneg, Real.norm_eq_abs,
      Real.coe_toNNReal']
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hgn_meas : Measurable (fun x ↦ Real.toNNReal (-h' x)) := hh'_meas.neg.real_toNNReal
  have hgn_int : IntegrableOn (fun x ↦ ((Real.toNNReal (-h' x) : ℝ))) s := by
    refine hint'.norm.mono' hgn_meas.coe_nnreal_real.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.toNNReal (-h' x)).coe_nonneg, Real.norm_eq_abs,
      Real.coe_toNNReal']
    exact max_le (neg_le_abs _) (abs_nonneg _)
  have hsplit : ∀ x, h' x = (Real.toNNReal (h' x) : ℝ) - (Real.toNNReal (-h' x) : ℝ) := fun x ↦ by
    simp only [Real.coe_toNNReal']
    rcases le_total 0 (h' x) with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; ring
    · rw [max_eq_right hx, max_eq_left (by linarith)]; ring
  obtain ⟨hp1, hp2, hp3⟩ := coarea_nnreal_aux heik hs hs_sub hh'_meas.real_toNNReal hgp_int
  obtain ⟨hn1, hn2, hn3⟩ := coarea_nnreal_aux heik hs hs_sub hgn_meas hgn_int
  have hfib_ae := ae_eq_on_levelSet_of_ae_eq heik hs hs_sub hae
  have h1 : ∀ᵐ r : ℝ, IntegrableOn h (s ∩ EuclideanGeometry.levelSet d r) μHE[2] := by
    filter_upwards [hp1, hn1, hfib_ae] with r hrp hrn hreq
    exact (hrp.sub hrn).congr_fun_ae (hreq.mono fun x hx ↦ by rw [hx, hsplit x]; rfl)
  have hfib_int_eq : (fun r : ℝ ↦ ∫ x in s ∩ EuclideanGeometry.levelSet d r, h x ∂μHE[2]) =ᵐ[volume]
      fun r : ℝ ↦ (∫ x in s ∩ EuclideanGeometry.levelSet d r, (Real.toNNReal (h' x) : ℝ) ∂μHE[2]) -
        ∫ x in s ∩ EuclideanGeometry.levelSet d r, (Real.toNNReal (-h' x) : ℝ) ∂μHE[2] := by
    filter_upwards [hp1, hn1, hfib_ae] with r hrp hrn hreq
    rw [← integral_sub hrp hrn]
    exact integral_congr_ae (hreq.mono fun x hx ↦ by rw [hx, hsplit x])
  have h2 : Integrable (fun r : ℝ ↦ ∫ x in s ∩ EuclideanGeometry.levelSet d r, h x ∂μHE[2]) :=
    (hp2.sub hn2).congr hfib_int_eq.symm
  have h3 : ∫ x in s, h x =
      ∫ r : ℝ, ∫ x in s ∩ EuclideanGeometry.levelSet d r, h x ∂μHE[2] := by
    rw [integral_congr_ae hae, integral_congr_ae hfib_int_eq, integral_sub hp2 hn2, ← hp3, ← hn3,
      ← integral_sub hgp_int hgn_int]
    exact integral_congr_ae (Eventually.of_forall hsplit)
  exact ⟨h1, h2, h3⟩

/-- An integrable function on a measurable subset `s ⊆ openTube d δ` of an eikonal tube is
`μHE[2]`-integrable on almost every level-set slice `s ∩ levelSet d r`. -/
theorem ae_integrableOn_levelSet_of_integrableOn {d : E3 → ℝ} {δ : ℝ} {s : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hs : MeasurableSet s) (hs_sub : s ⊆ EuclideanGeometry.openTube d δ)
    {h : E3 → ℝ} (hint : IntegrableOn h s) :
    ∀ᵐ r : ℝ, IntegrableOn h (s ∩ EuclideanGeometry.levelSet d r) μHE[2] :=
  (coarea_real_aux heik hs hs_sub hint).1

/-- The level-set slice integral `r ↦ ∫ x in s ∩ levelSet d r, h x ∂μHE[2]` is Lebesgue integrable
on `Set.Ioo (-δ) δ` whenever `h` is integrable on `s ⊆ openTube d δ`. -/
theorem integrableOn_levelSet_integral {d : E3 → ℝ} {δ : ℝ} {s : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hs : MeasurableSet s) (hs_sub : s ⊆ EuclideanGeometry.openTube d δ)
    {h : E3 → ℝ} (hint : IntegrableOn h s) :
    IntegrableOn (fun r ↦ ∫ x in s ∩ EuclideanGeometry.levelSet d r, h x ∂μHE[2])
      (Set.Ioo (-δ) δ) :=
  (coarea_real_aux heik hs hs_sub hint).2.1.integrableOn

/-- **Exact real-valued tubular coarea formula**: for any integrable function `h` on a measurable
subset `s ⊆ openTube d δ` of an eikonal tube in $\mathbb{R}^3$,
$$\int_s h(x)\,\mathrm{d}x
  = \int_{-\delta}^{\delta} \int_{s \cap \{d = r\}} h(x)\,\mathrm{d}\mathcal{H}^2(x)\,\mathrm{d}r.$$
-/
theorem tubular_coarea_integral {d : E3 → ℝ} {δ : ℝ} {s : Set E3}
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hs : MeasurableSet s) (hs_sub : s ⊆ EuclideanGeometry.openTube d δ)
    {h : E3 → ℝ} (hint : IntegrableOn h s) :
    ∫ x in s, h x =
      ∫ r in Set.Ioo (-δ) δ, ∫ x in s ∩ EuclideanGeometry.levelSet d r, h x ∂μHE[2] := by
  rw [(coarea_real_aux heik hs hs_sub hint).2.2, ← integral_indicator measurableSet_Ioo]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  by_cases hr : r ∈ Set.Ioo (-δ) δ
  · rw [indicator_of_mem hr]
  · rw [indicator_of_notMem hr]; dsimp only
    rw [inter_levelSet_eq_empty_of_notMem_Ioo hs_sub hr, Measure.restrict_empty,
      integral_zero_measure]

/-- **Rescaled tubular coarea formula**: substituting `r = ε * z` (`ε > 0`) on `openTube d δ` gives
$$\varepsilon^{-1} \int_{N_\delta(\Gamma)} g(x)\,\mathrm{d}x
  = \int_{-\delta/\varepsilon}^{\delta/\varepsilon}
    \int_{\{d = \varepsilon z\}} g(x)\,\mathrm{d}\mathcal{H}^2(x)\,\mathrm{d}z.$$ -/
theorem tubular_coarea_rescaled {d : E3 → ℝ} {δ ε : ℝ} (hcont : Continuous d)
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ)) (hε : 0 < ε)
    {g : E3 → ℝ} (hint : IntegrableOn g (EuclideanGeometry.openTube d δ)) :
    ε⁻¹ * ∫ x in EuclideanGeometry.openTube d δ, g x =
      ∫ z in Set.Ioo (-(δ / ε)) (δ / ε),
        ∫ x in EuclideanGeometry.levelSet d (ε * z), g x ∂μHE[2] := by
  have hs := (EuclideanGeometry.isOpen_openTube hcont δ).measurableSet
  rw [tubular_coarea_integral heik hs Subset.rfl hint]
  let F : ℝ → ℝ := fun r ↦ ∫ x in EuclideanGeometry.levelSet d r, g x ∂μHE[2]
  have h1 : ∫ r in Set.Ioo (-δ) δ,
        ∫ x in EuclideanGeometry.openTube d δ ∩ EuclideanGeometry.levelSet d r, g x ∂μHE[2] =
      ∫ r in Set.Ioo (-δ) δ, F r := setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ by
    rw [inter_eq_right.mpr (EuclideanGeometry.levelSet_subset_openTube (abs_lt.mpr hr))]
  rw [h1, ← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioo]
  have hscale : ∫ z : ℝ, (Set.Ioo (-δ) δ).indicator F (ε * z) =
      ε⁻¹ * ∫ r : ℝ, (Set.Ioo (-δ) δ).indicator F r := by
    have := Measure.integral_comp_mul_left (fun r ↦ (Set.Ioo (-δ) δ).indicator F r) ε
    simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr hε)] using this
  rw [← hscale]
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  have hiff : ε * z ∈ Set.Ioo (-δ) δ ↔ z ∈ Set.Ioo (-(δ / ε)) (δ / ε) := by
    rw [mem_Ioo, mem_Ioo, ← neg_div, div_lt_iff₀' hε, lt_div_iff₀' hε]
  dsimp only
  by_cases hz : z ∈ Set.Ioo (-(δ / ε)) (δ / ε)
  · rw [indicator_of_mem hz, indicator_of_mem (hiff.mpr hz)]
  · rw [indicator_of_notMem hz, indicator_of_notMem (mt hiff.mp hz)]

end TubularCoarea

/-! ### Section 2: Parallel-surface area pullback and finite Hausdorff area -/

section ParallelSurfacePullback

/-- Continuity of `extMeanCurv d` on an open $C^2$ tube `openTube d δ`. -/
theorem continuousOn_extMeanCurv {d : E3 → ℝ} {δ : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ)) :
    ContinuousOn (extMeanCurv d) (EuclideanGeometry.openTube d δ) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hH (i j : Fin 3) : ContinuousOn (fun x ↦ EuclideanGeometry.euclideanHessian d x i j)
      (EuclideanGeometry.openTube d δ) :=
    (EuclideanGeometry.contDiffOn_euclideanHessian_apply (n := 0) hU hC2 i j).continuousOn
  rw [show extMeanCurv d = fun x ↦ -(∑ i : Fin 3, EuclideanGeometry.euclideanHessian d x i i) from
    funext fun x ↦ by rw [extMeanCurv_def, Matrix.trace]; rfl]
  exact ((hH 0 0).add ((hH 1 1).add (hH 2 2))).congr
    (fun x _ ↦ by dsimp only [Pi.add_apply]; rw [Fin.sum_univ_three]; ring) |>.neg

/-- Continuity of `extGaussCurv d` on an open $C^2$ tube `openTube d δ`. -/
theorem continuousOn_extGaussCurv {d : E3 → ℝ} {δ : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ)) :
    ContinuousOn (extGaussCurv d) (EuclideanGeometry.openTube d δ) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hH (i j : Fin 3) : ContinuousOn (fun x ↦ EuclideanGeometry.euclideanHessian d x i j)
      (EuclideanGeometry.openTube d δ) :=
    (EuclideanGeometry.contDiffOn_euclideanHessian_apply (n := 0) hU hC2 i j).continuousOn
  have htr : ContinuousOn (fun x ↦ (EuclideanGeometry.euclideanHessian d x).trace)
      (EuclideanGeometry.openTube d δ) :=
    ((hH 0 0).add ((hH 1 1).add (hH 2 2))).congr fun x _ ↦ by
      rw [Matrix.trace, Fin.sum_univ_three]; dsimp only [Pi.add_apply, Matrix.diag_apply]; ring
  have hrow (i : Fin 3) : ContinuousOn
      (fun x ↦ ∑ j : Fin 3,
        EuclideanGeometry.euclideanHessian d x i j *
          EuclideanGeometry.euclideanHessian d x j i)
      (EuclideanGeometry.openTube d δ) :=
    (((hH i 0).mul (hH 0 i)).add (((hH i 1).mul (hH 1 i)).add ((hH i 2).mul (hH 2 i)))).congr
      fun x _ ↦ by dsimp only [Pi.add_apply, Pi.mul_apply]; rw [Fin.sum_univ_three]; ring
  have htr2 : ContinuousOn
      (fun x ↦ (EuclideanGeometry.euclideanHessian d x *
        EuclideanGeometry.euclideanHessian d x).trace)
      (EuclideanGeometry.openTube d δ) :=
    ((hrow 0).add ((hrow 1).add (hrow 2))).congr fun x _ ↦ by
      dsimp only [Pi.add_apply]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_three]; ring
  rw [show extGaussCurv d = fun x ↦
      ((EuclideanGeometry.euclideanHessian d x).trace ^ 2 -
        (EuclideanGeometry.euclideanHessian d x *
          EuclideanGeometry.euclideanHessian d x).trace) / 2 from
    funext (extGaussCurv_def d)]
  exact ((htr.pow 2).sub htr2).div_const 2

/-- Strict positivity of the parallel-surface shift determinant
`1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x` for `|r| < δ` and `x ∈ levelSet d 0`. -/
theorem shiftDet_pos {d : E3 → ℝ} {δ : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {r : ℝ} (hr : |r| < δ) {x : E3} (hx : x ∈ EuclideanGeometry.levelSet d 0) :
    0 < 1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x := by
  set y := EuclideanGeometry.levelShiftMap d r x
  have hy_lev := EuclideanGeometry.levelShiftMap_mem_levelSet hcont hC2 heik hr hx
  have hy_tube := EuclideanGeometry.levelSet_subset_openTube hr hy_lev
  have hcp : EuclideanGeometry.closestPointMap d y = x := by
    rw [EuclideanGeometry.closestPointMap_eq_levelRetractMap_of_mem_levelSet hy_lev]
    exact EuclideanGeometry.levelRetractMap_levelShiftMap hcont hC2 heik hr hx
  have hinv := tubeJacobian_inv_eq_curv hcont hC2 heik hy_tube
  rw [EuclideanGeometry.mem_levelSet_iff.mp hy_lev, hcp] at hinv; rw [← hinv]
  exact inv_pos.mpr (EuclideanGeometry.tubeJacobian_pos hcont hC2 heik hy_tube)

/-- Uniform bound on the parallel-surface shift determinant `1 - r * H(x) + r ^ 2 * K(x)` over
`r ∈ Set.Icc (-δ) δ` and a compact zero-level set `levelSet d 0`. -/
theorem exists_bound_shiftDet {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) :
    ∃ C_J > 0, ∀ r ∈ Set.Icc (-δ) δ, ∀ x ∈ EuclideanGeometry.levelSet d 0,
      |1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x| ≤ C_J := by
  have hsub : EuclideanGeometry.levelSet d 0 ⊆ EuclideanGeometry.openTube d δ :=
    EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ)
  obtain ⟨C_H, hH⟩ := hcomp.exists_bound_of_continuousOn
    ((continuousOn_extMeanCurv hcont hC2).mono hsub)
  obtain ⟨C_K, hK⟩ := hcomp.exists_bound_of_continuousOn
    ((continuousOn_extGaussCurv hcont hC2).mono hsub)
  set CH := max C_H 0; set CK := max C_K 0
  refine ⟨1 + δ * CH + δ ^ 2 * CK, by positivity, fun r hr x hx ↦ ?_⟩
  have hr_abs : |r| ≤ δ := abs_le.mpr hr
  have hHx : |extMeanCurv d x| ≤ CH :=
    le_trans (by simpa [Real.norm_eq_abs] using hH x hx) (le_max_left _ _)
  have hKx : |extGaussCurv d x| ≤ CK :=
    le_trans (by simpa [Real.norm_eq_abs] using hK x hx) (le_max_left _ _)
  have h1 : |r * extMeanCurv d x| ≤ δ * CH :=
    (abs_mul _ _).trans_le (mul_le_mul hr_abs hHx (abs_nonneg _) hδ.le)
  have h2 : |r ^ 2 * extGaussCurv d x| ≤ δ ^ 2 * CK := by
    rw [abs_mul, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr_abs 2) hKx (abs_nonneg _) (by positivity)
  calc |1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x|
      ≤ |1 - r * extMeanCurv d x| + |r ^ 2 * extGaussCurv d x| := abs_add_le _ _
    _ ≤ (|1| + |r * extMeanCurv d x|) + |r ^ 2 * extGaussCurv d x| := by
        gcongr; exact abs_sub _ _
    _ ≤ (1 + δ * CH) + δ ^ 2 * CK := by rw [abs_one]; linarith
    _ = 1 + δ * CH + δ ^ 2 * CK := by ring

private noncomputable def splitCoordCLE (k : Fin 3) :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃L[ℝ] E3 :=
  ({ toFun := fun p ↦ WithLp.toLp 2 (k.insertNth p.2 (fun j : Fin 2 ↦ p.1 j))
     invFun := fun x ↦ (WithLp.toLp 2 (k.removeNth (fun i : Fin 3 ↦ x i)), x k)
     map_add' := fun p q ↦ by
       ext i; refine k.succAboveCases ?_ (fun j ↦ ?_) i <;> simp
     map_smul' := fun c p ↦ by
       ext i; refine k.succAboveCases ?_ (fun j ↦ ?_) i <;> simp
     left_inv := fun ⟨_, _⟩ ↦ Prod.ext (by ext j; simp [Fin.removeNth]) (by simp)
     right_inv := fun x ↦ by
       ext i; exact congrFun (Fin.insertNth_self_removeNth k (fun i ↦ x i)) i } :
    (EuclideanSpace ℝ (Fin 2) × ℝ) ≃ₗ[ℝ] E3).toContinuousLinearEquiv

private lemma splitCoordCLE_zero_right (k : Fin 3) (t : ℝ) :
    splitCoordCLE k (0, t) = t • EuclideanGeometry.stdBasisVec k := by
  ext i; refine k.succAboveCases ?_ (fun j ↦ ?_) i
  · simp [splitCoordCLE, EuclideanGeometry.stdBasisVec_apply]
  · simp [splitCoordCLE, EuclideanGeometry.stdBasisVec_apply, k.succAbove_ne j]

private lemma exists_local_graph_chart {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    {x₀ : E3} (hx₀ : x₀ ∈ EuclideanGeometry.levelSet d 0) :
    ∃ (W : Set E3) (U : Set (EuclideanSpace ℝ (Fin 2))) (γ : EuclideanSpace ℝ (Fin 2) → E3),
      IsOpen W ∧ x₀ ∈ W ∧ IsOpen U ∧ Function.Injective γ ∧
      (∀ u ∈ U, DifferentiableAt ℝ γ u) ∧ (∀ u ∈ U, Function.Injective (fderiv ℝ γ u)) ∧
      EuclideanGeometry.levelSet d 0 ∩ W = γ '' U ∧
      (∀ u ∈ U, ∀ v : EuclideanSpace ℝ (Fin 2), ⟪gradient d (γ u), fderiv ℝ γ u v⟫_ℝ = 0) ∧
      μHE[2] (EuclideanGeometry.levelSet d 0 ∩ W) < ⊤ := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hx₀_tube := EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ) hx₀
  have hd2 : ContDiffAt ℝ 2 d x₀ := (hC2 x₀ hx₀_tube).contDiffAt (hU.mem_nhds hx₀_tube)
  have hgx₀_ne : gradient d x₀ ≠ 0 := fun h0 ↦ by
    have h1 := heik.2 x₀ hx₀_tube; rw [h0, norm_zero] at h1; norm_num at h1
  obtain ⟨k, hk⟩ : ∃ k : Fin 3, gradient d x₀ k ≠ 0 := by
    by_contra hall; push Not at hall; exact hgx₀_ne (by ext k; exact hall k)
  let e := splitCoordCLE k; set p₀ := e.symm x₀
  let F : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun p ↦ d (e p)
  have hF2 : ContDiffAt ℝ 2 F p₀ :=
    (by simpa [p₀] using hd2 : ContDiffAt ℝ 2 d (e p₀)).comp p₀ e.contDiff.contDiffAt
  have hFp₀ : F p₀ = 0 := by simpa [F, p₀] using EuclideanGeometry.mem_levelSet_iff.mp hx₀
  have hL₂_eq : (fderiv ℝ F p₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) =
      (gradient d x₀ k) • ContinuousLinearMap.id ℝ ℝ := by
    have hdx₀ : DifferentiableAt ℝ d x₀ := differentiableAt_of_isEikonalOn heik hx₀_tube
    have hfdF : HasFDerivAt F ((fderiv ℝ d x₀).comp e.toContinuousLinearMap) p₀ :=
      (by simpa [p₀] using hdx₀.hasFDerivAt : HasFDerivAt d (fderiv ℝ d x₀) (e p₀)).comp p₀
        e.hasFDerivAt
    ext
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, hfdF.fderiv,
      smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, mul_one]
    change fderiv ℝ d x₀ (splitCoordCLE k (0, 1)) = gradient d x₀ k
    rw [splitCoordCLE_zero_right, one_smul, hdx₀.hasGradientAt.hasFDerivAt.fderiv,
      InnerProductSpace.toDual_apply_apply, EuclideanGeometry.inner_stdBasisVec_right]
  have hif₂ :
      (fderiv ℝ F p₀ ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).IsInvertible := by
    rw [hL₂_eq]
    exact ContinuousLinearMap.IsInvertible.of_inverse
      (g := (gradient d x₀ k)⁻¹ • ContinuousLinearMap.id ℝ ℝ)
      (by ext; simp [inv_mul_cancel₀ hk]) (by ext; simp [mul_inv_cancel₀ hk])
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := hF2.implicitFunction (by norm_num) hif₂
  have hφ_self : φ p₀.1 = p₀.2 := hF2.implicitFunction_apply_self (by norm_num) hif₂
  have hφ_C2 : ContDiffAt ℝ 2 φ p₀.1 := hF2.contDiffAt_implicitFunction (by norm_num) hif₂
  have hφ_eq : ∀ᶠ u in 𝓝 p₀.1, F (u, φ u) = 0 := by
    simpa [hFp₀] using hF2.eventually_apply_implicitFunction (by norm_num) hif₂
  have hφ_iff : {p : EuclideanSpace ℝ (Fin 2) × ℝ | F p = 0 ↔ φ p.1 = p.2} ∈ 𝓝 p₀ := by
    change ∀ᶠ p in 𝓝 p₀, F p = 0 ↔ φ p.1 = p.2
    simpa [hFp₀] using hF2.eventually_apply_eq_iff_implicitFunction (by norm_num) hif₂
  let γ : EuclideanSpace ℝ (Fin 2) → E3 := fun u ↦ e (u, φ u)
  have hγ_inj : Function.Injective γ := fun u₁ u₂ h ↦ by
    have h1 := congrArg (fun x ↦ (e.symm x).1) h; simpa [γ] using h1
  have hγ_C2 : ContDiffAt ℝ 2 γ p₀.1 :=
    e.contDiff.contDiffAt.comp p₀.1 (contDiffAt_id.prodMk hφ_C2)
  have hγ_diff_ev : ∀ᶠ u in 𝓝 p₀.1, DifferentiableAt ℝ γ u :=
    (hγ_C2.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num)
  have hγ_normDet_cont : ContinuousAt (fun u ↦ (fderiv ℝ γ u).normDet) p₀.1 :=
    ContinuousLinearMap.continuous_normDet.continuousAt.comp
      (hγ_C2.fderiv_right (m := 1) (by norm_num)).continuousAt
  have hγ_bdd_ev : ∀ᶠ u in 𝓝 p₀.1, (fderiv ℝ γ u).normDet ≤ (fderiv ℝ γ p₀.1).normDet + 1 :=
    (hγ_normDet_cont.eventually (gt_mem_nhds (lt_add_one _))).mono fun _ hu ↦ hu.le
  obtain ⟨V₁, hV₁, V₂, hV₂, hV_iff⟩ := mem_nhds_prod_iff.mp hφ_iff
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hV₂
  have hφ_maps_ev : ∀ᶠ u in 𝓝 p₀.1, φ u ∈ Metric.ball p₀.2 ρ₂ :=
    hφ_C2.continuousAt.eventually (by rw [hφ_self]; exact Metric.ball_mem_nhds p₀.2 hρ₂)
  have hall_ev : {u : EuclideanSpace ℝ (Fin 2) |
      u ∈ V₁ ∧ φ u ∈ Metric.ball p₀.2 ρ₂ ∧ F (u, φ u) = 0 ∧
        DifferentiableAt ℝ γ u ∧ (fderiv ℝ γ u).normDet ≤ (fderiv ℝ γ p₀.1).normDet + 1} ∈
      𝓝 p₀.1 :=
    Filter.inter_mem hV₁ (Filter.inter_mem hφ_maps_ev
      (Filter.inter_mem hφ_eq (Filter.inter_mem hγ_diff_ev hγ_bdd_ev)))
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hall_ev
  set U := Metric.ball p₀.1 ρ₁; set W := e '' (U ×ˢ Metric.ball p₀.2 ρ₂)
  have hγ_diff : ∀ u ∈ U, DifferentiableAt ℝ γ u := fun u hu ↦ (hball₁ hu).2.2.2.1
  have hγ_fderiv_inj : ∀ u ∈ U, Function.Injective (fderiv ℝ γ u) := fun u hu ↦ by
    let π₁ : E3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp e.symm.toContinuousLinearMap
    have hcomp : π₁.comp (fderiv ℝ γ u) = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) := by
      have hid : π₁ ∘ γ = id := funext fun w ↦ by simp [π₁, γ]
      rw [← (π₁.hasFDerivAt.comp u (hγ_diff u hu).hasFDerivAt).fderiv, hid, fderiv_id]
    exact fun v₁ v₂ hv ↦ by
      simpa only [← ContinuousLinearMap.comp_apply, hcomp, ContinuousLinearMap.id_apply] using
        congrArg (fun w ↦ π₁ w) hv
  have hset_eq : EuclideanGeometry.levelSet d 0 ∩ W = γ '' U := by
    ext x; constructor
    · rintro ⟨hx0, ⟨p, ⟨hp1, hp2⟩, rfl⟩⟩
      have hφp : φ p.1 = p.2 := (hV_iff (mk_mem_prod (hball₁ hp1).1 (hball₂ hp2))).mp
        (EuclideanGeometry.mem_levelSet_iff.mp hx0)
      exact ⟨p.1, hp1, by change e (p.1, φ p.1) = e p; rw [hφp]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨EuclideanGeometry.mem_levelSet_iff.mpr (hball₁ hu).2.2.1,
        ⟨(u, φ u), ⟨hu, (hball₁ hu).2.1⟩, rfl⟩⟩
  have horth : ∀ u ∈ U, ∀ v : EuclideanSpace ℝ (Fin 2),
      ⟪gradient d (γ u), fderiv ℝ γ u v⟫_ℝ = 0 := fun u hu v ↦ by
    have hγu0 : γ u ∈ EuclideanGeometry.levelSet d 0 :=
      EuclideanGeometry.mem_levelSet_iff.mpr (hball₁ hu).2.2.1
    have hγu_tube : γ u ∈ EuclideanGeometry.openTube d δ :=
      EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ) hγu0
    have hconst : (d ∘ γ) =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hu) fun w hw ↦ (hball₁ hw).2.2.1
    have hd_γu := differentiableAt_of_isEikonalOn heik hγu_tube
    have hchain := ((hd_γu.hasFDerivAt).comp u (hγ_diff u hu).hasFDerivAt).fderiv
    have h0 : fderiv ℝ d (γ u) (fderiv ℝ γ u v) = 0 := by
      rw [← ContinuousLinearMap.comp_apply, ← hchain, hconst.fderiv_eq]
      simp
    rwa [hd_γu.hasGradientAt.hasFDerivAt.fderiv, InnerProductSpace.toDual_apply_apply] at h0
  have hfin : μHE[2] (EuclideanGeometry.levelSet d 0 ∩ W) < ⊤ := by
    rw [hset_eq]
    have harea := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
      (f := γ) (s := U) Metric.isOpen_ball.measurableSet hγ_diff hγ_fderiv_inj hγ_inj.injOn
      (fun _ ↦ (1 : ℝ≥0∞))
    have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    rw [hfin2, setLIntegral_one] at harea
    rw [harea]
    calc ∫⁻ u in U, ENNReal.ofReal (fderiv ℝ γ u).normDet * 1
        ≤ ∫⁻ _ in U, ENNReal.ofReal ((fderiv ℝ γ p₀.1).normDet + 1) :=
          setLIntegral_mono' Metric.isOpen_ball.measurableSet fun u hu ↦ by
            rw [mul_one]; exact ENNReal.ofReal_le_ofReal (hball₁ hu).2.2.2.2
      _ = ENNReal.ofReal ((fderiv ℝ γ p₀.1).normDet + 1) * volume U := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top MeasureTheory.measure_ball_lt_top
  exact ⟨W, U, γ, e.toHomeomorph.isOpenMap _ (Metric.isOpen_ball.prod Metric.isOpen_ball),
    ⟨p₀, ⟨Metric.mem_ball_self hρ₁, Metric.mem_ball_self hρ₂⟩, e.apply_symm_apply x₀⟩,
    Metric.isOpen_ball, hγ_inj, hγ_diff, hγ_fderiv_inj, hset_eq, horth, hfin⟩

private lemma normDet_comp_weingartenShiftMatrix {d : E3 → ℝ} {δ r : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hr : |r| < δ) {x : E3} (hx : x ∈ EuclideanGeometry.levelSet d 0)
    (A : EuclideanSpace ℝ (Fin 2) →L[ℝ] E3) (hA_inj : Function.Injective A)
    (hA_orth : ∀ v : EuclideanSpace ℝ (Fin 2), ⟪gradient d x, A v⟫_ℝ = 0) :
    ((Matrix.toEuclideanCLM (𝕜 := ℝ)
        (EuclideanGeometry.weingartenShiftMatrix d r x)).comp A).normDet =
      (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) * A.normDet := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg r) hr
  have hx_tube := EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ) hx
  let WCLM : E3 →L[ℝ] E3 :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) (EuclideanGeometry.weingartenShiftMatrix d r x)
  let T : Submodule ℝ E3 := (ℝ ∙ gradient d x)ᗮ
  have hn_ne : gradient d x ≠ 0 := fun h0 ↦ by
    have h1 := heik.2 x hx_tube; rw [h0, norm_zero] at h1; norm_num at h1
  have hfinT : Module.finrank ℝ T = 2 := by
    have h1 : Module.finrank ℝ (ℝ ∙ gradient d x) = 1 := finrank_span_singleton hn_ne
    have h2 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ gradient d x)
    have h3 : Module.finrank ℝ E3 = 3 := by simp
    change Module.finrank ℝ (ℝ ∙ gradient d x)ᗮ = 2; omega
  have hArange : LinearMap.range A.toLinearMap = T := by
    have hle : LinearMap.range A.toLinearMap ≤ T := by
      rintro _ ⟨v, rfl⟩; rw [Submodule.mem_orthogonal_singleton_iff_inner_right]; exact hA_orth v
    have hfinA : Module.finrank ℝ (LinearMap.range A.toLinearMap) = 2 := by
      rw [LinearMap.finrank_range_of_inj hA_inj]; simp
    exact Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hT_inv : ∀ v : T, (WCLM.toLinearMap.domRestrict T) v ∈ T := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    change ⟪EuclideanGeometry.matVecMul (EuclideanGeometry.weingartenShiftMatrix d r x) v.1,
      gradient d x⟫_ℝ = 0
    rw [EuclideanGeometry.inner_matVecMul_weingartenShiftMatrix_gradient_eq hU hC2 heik hx_tube r]
    exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp v.2
  let W_T : T →ₗ[ℝ] T := (WCLM.toLinearMap.domRestrict T).codRestrict T hT_inv
  have hdom_eq : (WCLM.toLinearMap.domRestrict (LinearMap.range A.toLinearMap)).normDet =
      W_T.normDet := by
    let eeq := LinearIsometryEquiv.ofEq _ _ hArange
    have hrange_eq : WCLM.toLinearMap.domRestrict (LinearMap.range A.toLinearMap) =
        (WCLM.toLinearMap.domRestrict T).comp eeq.toLinearIsometry.toLinearMap := by
      ext v; rfl
    have heeq_fin : Module.finrank ℝ (LinearMap.range A.toLinearMap) = Module.finrank ℝ T := by
      rw [hArange]
    have heeq_norm : (eeq.toLinearIsometry.toLinearMap).normDet = 1 :=
      eeq.toLinearIsometry.normDet_eq_one
    rw [hrange_eq, LinearMap.normDet_comp_of_finrank_eq _ _ heeq_fin, heeq_norm, mul_one]
    change (T.subtype ∘ₗ W_T).normDet = W_T.normDet
    rw [LinearMap.normDet_comp]
    have hisom : (T.subtype.domRestrict W_T.range).normDet = 1 :=
      (T.subtypeₗᵢ.comp W_T.range.subtypeₗᵢ).normDet_eq_one
    rw [hisom, one_mul]
  obtain ⟨κ, b, hb_last, hb_eig, hdet_retract⟩ :=
    EuclideanGeometry.exists_principal_orthonormalBasis hU hC2 heik hx_tube
  have hb_mem (i : Fin 2) : b i.castSucc ∈ T := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, ← hb_last]
    have hor := orthonormal_iff_ite.mp b.orthonormal i.castSucc (Fin.last 2)
    rwa [ite_eq_right_iff.mpr fun h ↦ absurd h (Fin.castSucc_ne_last i)] at hor
  let vT : Fin 2 → T := fun i ↦ ⟨b i.castSucc, hb_mem i⟩
  have hvT_orth : Orthonormal ℝ vT := by
    rw [orthonormal_iff_ite]; intro i j
    simpa [vT, Fin.castSucc_inj] using orthonormal_iff_ite.mp b.orthonormal i.castSucc j.castSucc
  let bT : Module.Basis (Fin 2) ℝ T :=
    basisOfLinearIndependentOfCardEqFinrank hvT_orth.linearIndependent (by simp [hfinT])
  have hWT_eig (i : Fin 2) : W_T (bT i) = (1 + r * κ i) • bT i := by
    apply Subtype.ext
    rw [show bT i = vT i by simp [bT, coe_basisOfLinearIndependentOfCardEqFinrank]]
    exact EuclideanGeometry.matVecMul_weingartenShiftMatrix_of_eigenvector (hb_eig i)
  have hmat : LinearMap.toMatrix bT bT W_T = Matrix.diagonal (fun i : Fin 2 ↦ 1 + r * κ i) := by
    ext i j
    rw [LinearMap.toMatrix_apply, hWT_eig j, map_smul, Finsupp.smul_apply, smul_eq_mul,
      bT.repr_self, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hWT_det : W_T.det = 1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x := by
    rw [← LinearMap.det_toMatrix bT W_T, hmat, Matrix.det_diagonal]
    have hdet_shift : (EuclideanGeometry.weingartenShiftMatrix d r x).det =
        ∏ i : Fin 2, (1 + r * κ i) := by
      rw [← EuclideanGeometry.weingartenRetractMatrix_neg, hdet_retract (-r)]
      exact Finset.prod_congr rfl fun i _ ↦ by ring
    rw [← hdet_shift, det_weingartenShiftMatrix_eq_curv hU hC2 heik hx_tube r]
  calc ((WCLM.comp A) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] E3).normDet
      = (WCLM.toLinearMap ∘ₗ A.toLinearMap).normDet := rfl
    _ = (WCLM.toLinearMap.domRestrict (LinearMap.range A.toLinearMap)).normDet *
          A.toLinearMap.normDet := LinearMap.normDet_comp _ _
    _ = W_T.normDet * A.toLinearMap.normDet := by rw [hdom_eq]
    _ = (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) * A.normDet := by
        rw [LinearMap.normDet_eq_abs_det, hWT_det, abs_of_pos (shiftDet_pos hcont hC2 heik hr hx)]

private lemma exists_finite_disjoint_charts {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) :
    ∃ (n : ℕ) (E : Fin n → Set E3) (s : Fin n → Set (EuclideanSpace ℝ (Fin 2)))
      (γ : Fin n → EuclideanSpace ℝ (Fin 2) → E3),
      (∀ i, MeasurableSet (E i)) ∧ Pairwise (Function.onFun Disjoint E) ∧
      ⋃ i, E i = EuclideanGeometry.levelSet d 0 ∧ (∀ i, MeasurableSet (s i)) ∧
      (∀ i, Function.Injective (γ i)) ∧ (∀ i, ∀ u ∈ s i, DifferentiableAt ℝ (γ i) u) ∧
      (∀ i, ∀ u ∈ s i, Function.Injective (fderiv ℝ (γ i) u)) ∧ (∀ i, γ i '' s i = E i) ∧
      (∀ i, ∀ u ∈ s i, ∀ v : EuclideanSpace ℝ (Fin 2),
        ⟪gradient d (γ i u), fderiv ℝ (γ i) u v⟫_ℝ = 0) ∧
      (∀ i, μHE[2] (E i) < ⊤) := by
  classical
  have hchart : ∀ x : ↥(EuclideanGeometry.levelSet d 0),
      ∃ (W : Set E3) (U : Set (EuclideanSpace ℝ (Fin 2))) (γ : EuclideanSpace ℝ (Fin 2) → E3),
        IsOpen W ∧ x.1 ∈ W ∧ IsOpen U ∧ Function.Injective γ ∧
        (∀ u ∈ U, DifferentiableAt ℝ γ u) ∧ (∀ u ∈ U, Function.Injective (fderiv ℝ γ u)) ∧
        EuclideanGeometry.levelSet d 0 ∩ W = γ '' U ∧
        (∀ u ∈ U, ∀ v : EuclideanSpace ℝ (Fin 2), ⟪gradient d (γ u), fderiv ℝ γ u v⟫_ℝ = 0) ∧
        μHE[2] (EuclideanGeometry.levelSet d 0 ∩ W) < ⊤ :=
    fun x ↦ exists_local_graph_chart hδ hcont hC2 heik x.2
  choose W U γ hW_open hxW hU_open hγ_inj hγ_diff hγ_fdinj hset_eq horth hfin using hchart
  obtain ⟨t, ht⟩ := hcomp.elim_finite_subcover W hW_open
    fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, hxW ⟨x, hx⟩⟩
  let eFin : Fin t.card ≃ t := (Fintype.equivFinOfCardEq (Fintype.card_coe t)).symm
  let idx : Fin t.card → ↥(EuclideanGeometry.levelSet d 0) := fun i ↦ (eFin i).1
  let E : Fin t.card → Set E3 := fun i ↦
    (EuclideanGeometry.levelSet d 0 ∩ W (idx i)) \ ⋃ (j : Fin t.card) (_ : j < i), W (idx j)
  let s : Fin t.card → Set (EuclideanSpace ℝ (Fin 2)) := fun i ↦ U (idx i) ∩ γ (idx i) ⁻¹' E i
  have hΓ_closed := EuclideanGeometry.isClosed_levelSet hcont 0
  have hE_meas : ∀ i, MeasurableSet (E i) := fun i ↦
    (hΓ_closed.measurableSet.inter (hW_open (idx i)).measurableSet).diff
      (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hW_open (idx j)).measurableSet)
  have hE_disj : Pairwise (Function.onFun Disjoint E) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro x hxi hxj
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact hxj.2 (mem_iUnion₂.mpr ⟨i, hlt, hxi.1.2⟩)
    · exact hxi.2 (mem_iUnion₂.mpr ⟨j, hgt, hxj.1.2⟩)
  have hE_union : ⋃ i, E i = EuclideanGeometry.levelSet d 0 := by
    ext x; constructor
    · intro hx; obtain ⟨i, hi⟩ := mem_iUnion.mp hx; exact hi.1.1
    · intro hx
      have hne : (Finset.univ.filter fun i : Fin t.card ↦ x ∈ W (idx i)).Nonempty := by
        obtain ⟨y, hy_t, hyW⟩ := mem_iUnion₂.mp (ht hx)
        exact ⟨eFin.symm ⟨y, hy_t⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa [idx] using hyW⟩⟩
      let i₀ := (Finset.univ.filter fun i : Fin t.card ↦ x ∈ W (idx i)).min' hne
      refine mem_iUnion.mpr ⟨i₀, ⟨hx, (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2⟩, ?_⟩
      intro hprev; obtain ⟨j, hjlt, hjW⟩ := mem_iUnion₂.mp hprev
      exact not_lt_of_ge (Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjW⟩)) hjlt
  have hs_meas : ∀ i, MeasurableSet (s i) := fun i ↦ by
    have hcont_i : ContinuousOn (γ (idx i)) (U (idx i)) :=
      fun u hu ↦ (hγ_diff (idx i) u hu).continuousAt.continuousWithinAt
    have heq : s i = Subtype.val '' ((U (idx i)).domRestrict (γ (idx i)) ⁻¹' E i) := by
      ext u; exact ⟨fun ⟨huU, huE⟩ ↦ ⟨⟨u, huU⟩, huE, rfl⟩,
        fun ⟨⟨_, huU⟩, huE, h⟩ ↦ ⟨h ▸ huU, h ▸ huE⟩⟩
    rw [heq]
    exact (MeasurableEmbedding.subtype_coe (hU_open (idx i)).measurableSet).measurableSet_image.mpr
      ((hE_meas i).preimage (continuousOn_iff_continuous_domRestrict.mp hcont_i).measurable)
  have hγ_img : ∀ i, γ (idx i) '' s i = E i := fun i ↦ by
    ext x; constructor
    · rintro ⟨u, ⟨_, huE⟩, rfl⟩; exact huE
    · intro hxE
      have hx_img : x ∈ γ (idx i) '' U (idx i) := by rw [← hset_eq (idx i)]; exact hxE.1
      obtain ⟨u, huU, rfl⟩ := hx_img; exact ⟨u, ⟨huU, hxE⟩, rfl⟩
  refine ⟨t.card, E, s, fun i ↦ γ (idx i), hE_meas, hE_disj, hE_union, hs_meas,
    fun i ↦ hγ_inj (idx i), fun i u hu ↦ hγ_diff (idx i) u hu.1,
    fun i u hu ↦ hγ_fdinj (idx i) u hu.1, hγ_img, fun i u hu ↦ horth (idx i) u hu.1,
    fun i ↦ lt_of_le_of_lt (measure_mono Set.sdiff_subset) (hfin (idx i))⟩

/-- A compact zero-level set of a $C^2$ eikonal function on an open tube in $\mathbb{R}^3$ has
finite 2-dimensional Euclidean Hausdorff measure `μHE[2] (levelSet d 0) < ⊤`. -/
theorem levelSet_zero_hausdorffMeasure_lt_top {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) :
    μHE[2] (EuclideanGeometry.levelSet d 0) < ⊤ := by
  obtain ⟨n, E, _, _, _, _, hE_union, _, _, _, _, _, _, hE_fin⟩ :=
    exists_finite_disjoint_charts hδ hcont hC2 heik hcomp
  rw [← hE_union]
  calc μHE[2] (⋃ i : Fin n, E i)
      ≤ ∑ i : Fin n, μHE[2] (E i) := measure_iUnion_fintype_le _ _
    _ < ⊤ := ENNReal.sum_lt_top.mpr fun i _ ↦ hE_fin i

private lemma exists_parallel_partition {d : E3 → ℝ} {δ r : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) (hr : |r| < δ) :
    let S := EuclideanGeometry.levelShiftMap d r
    ∃ (n : ℕ) (E Er : Fin n → Set E3) (s : Fin n → Set (EuclideanSpace ℝ (Fin 2)))
      (γ : Fin n → EuclideanSpace ℝ (Fin 2) → E3),
      (∀ i, MeasurableSet (E i)) ∧ Pairwise (Function.onFun Disjoint E) ∧
      ⋃ i, E i = EuclideanGeometry.levelSet d 0 ∧ (∀ i, MeasurableSet (Er i)) ∧
      Pairwise (Function.onFun Disjoint Er) ∧ ⋃ i, Er i = EuclideanGeometry.levelSet d r ∧
      (∀ i, MeasurableSet (s i)) ∧ (∀ i, Function.Injective (γ i)) ∧
      (∀ i, ∀ u ∈ s i, DifferentiableAt ℝ (γ i) u) ∧
      (∀ i, ∀ u ∈ s i, Function.Injective (fderiv ℝ (γ i) u)) ∧ (∀ i, γ i '' s i = E i) ∧
      (∀ i, ∀ u ∈ s i, γ i u ∈ EuclideanGeometry.levelSet d 0) ∧
      (∀ i, ∀ u ∈ s i, DifferentiableAt ℝ (S ∘ γ i) u) ∧
      (∀ i, ∀ u ∈ s i, Function.Injective (fderiv ℝ (S ∘ γ i) u)) ∧
      (∀ i, Set.InjOn (S ∘ γ i) (s i)) ∧ (∀ i, (S ∘ γ i) '' s i = Er i) ∧
      (∀ i, ∀ u ∈ s i, (fderiv ℝ (S ∘ γ i) u).normDet =
        (1 - r * extMeanCurv d (γ i u) + r ^ 2 * extGaussCurv d (γ i u)) *
          (fderiv ℝ (γ i) u).normDet) := by
  have hU := EuclideanGeometry.isOpen_openTube hcont δ
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg r) hr
  obtain ⟨n, E, s, γ, hE_meas, hE_disj, hE_union, hs_meas, hγ_inj, hγ_diff, hγ_fdinj, hγ_img,
    hγ_orth, _⟩ := exists_finite_disjoint_charts hδ hcont hC2 heik hcomp
  let S := EuclideanGeometry.levelShiftMap d r
  let Er : Fin n → Set E3 := fun i ↦ S '' E i
  have hE_sub (i : Fin n) : E i ⊆ EuclideanGeometry.levelSet d 0 := by
    rw [← hE_union]; exact subset_iUnion E i
  have hγ_lev (i : Fin n) (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ s i) :
      γ i u ∈ EuclideanGeometry.levelSet d 0 := by
    apply hE_sub i; rw [← hγ_img i]; exact ⟨u, hu, rfl⟩
  have hS_inj : Set.InjOn S (EuclideanGeometry.levelSet d 0) := fun x₁ hx₁ x₂ hx₂ h ↦ by
    have hret := congrArg (EuclideanGeometry.levelRetractMap d r) h
    rwa [EuclideanGeometry.levelRetractMap_levelShiftMap hcont hC2 heik hr hx₁,
      EuclideanGeometry.levelRetractMap_levelShiftMap hcont hC2 heik hr hx₂] at hret
  have hEr_union : ⋃ i, Er i = EuclideanGeometry.levelSet d r := by
    rw [← image_iUnion, hE_union]
    ext y; exact ⟨fun ⟨x, hx, h⟩ ↦ h ▸ EuclideanGeometry.levelShiftMap_mem_levelSet
        hcont hC2 heik hr hx,
      fun hy ↦ ⟨EuclideanGeometry.levelRetractMap d r y,
        EuclideanGeometry.levelRetractMap_mem_levelSet_zero hcont hC2 heik hr hy,
        EuclideanGeometry.levelShiftMap_levelRetractMap hcont hC2 heik hr hy⟩⟩
  have hEr_disj : Pairwise (Function.onFun Disjoint Er) := fun i j hij ↦ by
    rw [Function.onFun, Set.disjoint_left]
    rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, h2⟩
    have hx := hS_inj (hE_sub j hx₂) (hE_sub i hx₁) h2; subst hx
    exact (Set.disjoint_left.mp (hE_disj hij)) hx₁ hx₂
  have hEr_img (i : Fin n) : (S ∘ γ i) '' s i = Er i := by rw [image_comp, hγ_img i]
  have hψ_fderiv (i : Fin n) (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ s i) :
      HasFDerivAt (S ∘ γ i)
        ((Matrix.toEuclideanCLM (𝕜 := ℝ)
          (EuclideanGeometry.weingartenShiftMatrix d r (γ i u))).comp (fderiv ℝ (γ i) u)) u := by
    have hγu_tube : γ i u ∈ EuclideanGeometry.openTube d δ :=
      EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ) (hγ_lev i u hu)
    have hgrad_diff : DifferentiableAt ℝ (gradient d) (γ i u) :=
      ((EuclideanGeometry.contDiffOn_gradient_of_contDiffOn (n := 1) hU hC2 (γ i u)
        hγu_tube).contDiffAt (hU.mem_nhds hγu_tube)).differentiableAt one_ne_zero
    exact (EuclideanGeometry.hasFDerivAt_levelShiftMap hgrad_diff r).comp u
      (hγ_diff i u hu).hasFDerivAt
  have hψ_diff (i : Fin n) (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ s i) :
      DifferentiableAt ℝ (S ∘ γ i) u := (hψ_fderiv i u hu).differentiableAt
  have hψ_fdinj (i : Fin n) (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ s i) :
      Function.Injective (fderiv ℝ (S ∘ γ i) u) := by
    rw [(hψ_fderiv i u hu).fderiv]
    have hγu_tube : γ i u ∈ EuclideanGeometry.openTube d δ :=
      EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ) (hγ_lev i u hu)
    have hhr : |d (γ i u) + r| < δ := by
      simpa [EuclideanGeometry.mem_levelSet_iff.mp (hγ_lev i u hu)] using hr
    have hunit := EuclideanGeometry.isUnit_det_weingartenShiftMatrix hcont hC2 heik hγu_tube hhr
    intro v₁ v₂ hv
    have hv' : EuclideanGeometry.matVecMul (EuclideanGeometry.weingartenShiftMatrix d r (γ i u))
        (fderiv ℝ (γ i) u v₁) =
        EuclideanGeometry.matVecMul (EuclideanGeometry.weingartenShiftMatrix d r (γ i u))
          (fderiv ℝ (γ i) u v₂) := hv
    have hinv := congrArg (EuclideanGeometry.matVecMul
      (EuclideanGeometry.weingartenShiftMatrix d r (γ i u))⁻¹) hv'
    rw [EuclideanGeometry.matVecMul_inv_mul hunit,
      EuclideanGeometry.matVecMul_inv_mul hunit] at hinv
    exact hγ_fdinj i u hu hinv
  have hψ_inj (i : Fin n) : Set.InjOn (S ∘ γ i) (s i) := fun u₁ hu₁ u₂ hu₂ h ↦
    hγ_inj i (hS_inj (hγ_lev i u₁ hu₁) (hγ_lev i u₂ hu₂) h)
  have hEr_meas (i : Fin n) : MeasurableSet (Er i) := by
    have hcont_ψ : ContinuousOn (S ∘ γ i) (s i) :=
      fun u hu ↦ (hψ_diff i u hu).continuousAt.continuousWithinAt
    rw [← hEr_img i, ← Set.range_domRestrict]
    exact (hcont_ψ.measurableEmbedding (hs_meas i) (hψ_inj i)).measurableSet_range
  have hψ_normDet (i : Fin n) (u : EuclideanSpace ℝ (Fin 2)) (hu : u ∈ s i) :
      (fderiv ℝ (S ∘ γ i) u).normDet =
        (1 - r * extMeanCurv d (γ i u) + r ^ 2 * extGaussCurv d (γ i u)) *
          (fderiv ℝ (γ i) u).normDet := by
    rw [(hψ_fderiv i u hu).fderiv]
    exact normDet_comp_weingartenShiftMatrix hcont hC2 heik hr (hγ_lev i u hu)
      (fderiv ℝ (γ i) u) (hγ_fdinj i u hu) (hγ_orth i u hu)
  exact ⟨n, E, Er, s, γ, hE_meas, hE_disj, hE_union, hEr_meas, hEr_disj, hEr_union, hs_meas,
    hγ_inj, hγ_diff, hγ_fdinj, hγ_img, hγ_lev, hψ_diff, hψ_fdinj, hψ_inj, hEr_img, hψ_normDet⟩

/-- **Parallel-surface Hausdorff area pullback (`lintegral`)**: for `|r| < δ` and any nonnegative
extended function `g : E3 → ℝ≥0∞`,
$$\int_{\{d = r\}} g(y)\,\mathrm{d}\mathcal{H}^2(y)
  = \int_{\{d = 0\}} \bigl(1 - r\bar{H}(x) + r^2\bar{K}(x)\bigr)\,
    g\bigl(x + r\nabla d(x)\bigr)\,\mathrm{d}\mathcal{H}^2(x).$$ -/
theorem lintegral_levelSet_eq_lintegral_levelSet_zero_mul_shiftDet {d : E3 → ℝ} {δ r : ℝ}
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) (hr : |r| < δ) (g : E3 → ℝ≥0∞) :
    ∫⁻ y in EuclideanGeometry.levelSet d r, g y ∂μHE[2] =
      ∫⁻ x in EuclideanGeometry.levelSet d 0,
        ENNReal.ofReal (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) *
          g (EuclideanGeometry.levelShiftMap d r x) ∂μHE[2] := by
  obtain ⟨n, E, Er, s, γ, hE_meas, hE_disj, hE_union, hEr_meas, hEr_disj, hEr_union, hs_meas,
    hγ_inj, hγ_diff, hγ_fdinj, hγ_img, hγ_lev, hψ_diff, hψ_fdinj, hψ_inj, hEr_img, hψ_normDet⟩ :=
    exists_parallel_partition hcont hC2 heik hcomp hr
  have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [← hEr_union, ← hE_union, lintegral_iUnion hEr_meas hEr_disj,
    lintegral_iUnion hE_meas hE_disj]
  refine tsum_congr fun i ↦ ?_
  have hL := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul
    (f := EuclideanGeometry.levelShiftMap d r ∘ γ i) (s := s i)
    (hs_meas i) (hψ_diff i) (hψ_fdinj i) (hψ_inj i) g
  have hR := TauCeti.lintegral_image_eq_lintegral_normDet_fderiv_mul (f := γ i) (s := s i)
    (hs_meas i) (hγ_diff i) (hγ_fdinj i) (hγ_inj i).injOn
    (fun x ↦ ENNReal.ofReal (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) *
      g (EuclideanGeometry.levelShiftMap d r x))
  rw [hfin2, hEr_img i] at hL; rw [hfin2, hγ_img i] at hR
  rw [hL, hR]
  refine setLIntegral_congr_fun (hs_meas i) fun u hu ↦ ?_
  rw [hψ_normDet i u hu, ENNReal.ofReal_mul (shiftDet_pos hcont hC2 heik hr (hγ_lev i u hu)).le]
  dsimp only [Function.comp_apply]; ring

/-- **Parallel-surface integrability equivalence**: for `|r| < δ`, a function `g : E3 → ℝ` is
`μHE[2]`-integrable on `levelSet d r` if and only if its Jacobian-weighted pullback is
`μHE[2]`-integrable on `levelSet d 0`. -/
theorem integrableOn_levelSet_iff_integrableOn_levelSet_zero_mul_shiftDet {d : E3 → ℝ} {δ r : ℝ}
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) (hr : |r| < δ) (g : E3 → ℝ) :
    IntegrableOn g (EuclideanGeometry.levelSet d r) μHE[2] ↔
      IntegrableOn (fun x ↦ (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) *
        g (EuclideanGeometry.levelShiftMap d r x)) (EuclideanGeometry.levelSet d 0) μHE[2] := by
  obtain ⟨n, E, Er, s, γ, _, _, hE_union, _, _, hEr_union, hs_meas, hγ_inj, hγ_diff, hγ_fdinj,
    hγ_img, _, hψ_diff, hψ_fdinj, hψ_inj, hEr_img, hψ_normDet⟩ :=
    exists_parallel_partition hcont hC2 heik hcomp hr
  have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  rw [← hEr_union, ← hE_union, integrableOn_finite_iUnion, integrableOn_finite_iUnion]
  refine forall_congr' fun i ↦ ?_
  have hL := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul
    (f := EuclideanGeometry.levelShiftMap d r ∘ γ i) (s := s i)
    (hs_meas i) (hψ_diff i) (hψ_fdinj i) (hψ_inj i) g
  have hR := TauCeti.integrableOn_image_iff_integrableOn_normDet_fderiv_smul (f := γ i) (s := s i)
    (hs_meas i) (hγ_diff i) (hγ_fdinj i) (hγ_inj i).injOn
    (fun x ↦ (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) *
      g (EuclideanGeometry.levelShiftMap d r x))
  rw [hfin2, hEr_img i] at hL; rw [hfin2, hγ_img i] at hR
  rw [hL, hR]
  refine integrableOn_congr_fun (fun u hu ↦ ?_) (hs_meas i)
  simp only [smul_eq_mul, Function.comp_apply, hψ_normDet i u hu]; ring

/-- **Parallel-surface Bochner area pullback**: for `|r| < δ` and any `g : E3 → ℝ`,
$$\int_{\{d = r\}} g(y)\,\mathrm{d}\mathcal{H}^2(y)
  = \int_{\{d = 0\}} \bigl(1 - r\bar{H}(x) + r^2\bar{K}(x)\bigr)\,
    g\bigl(x + r\nabla d(x)\bigr)\,\mathrm{d}\mathcal{H}^2(x).$$ -/
theorem integral_levelSet_eq_integral_levelSet_zero_mul_shiftDet {d : E3 → ℝ} {δ r : ℝ}
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) (hr : |r| < δ) (g : E3 → ℝ) :
    ∫ y in EuclideanGeometry.levelSet d r, g y ∂μHE[2] =
      ∫ x in EuclideanGeometry.levelSet d 0,
        (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) *
          g (EuclideanGeometry.levelShiftMap d r x) ∂μHE[2] := by
  by_cases hint : IntegrableOn g (EuclideanGeometry.levelSet d r) μHE[2]
  · obtain ⟨n, E, Er, s, γ, hE_meas, hE_disj, hE_union, hEr_meas, hEr_disj, hEr_union, hs_meas,
      hγ_inj, hγ_diff, hγ_fdinj, hγ_img, _, hψ_diff, hψ_fdinj, hψ_inj, hEr_img, hψ_normDet⟩ :=
      exists_parallel_partition hcont hC2 heik hcomp hr
    have hint_pull := (integrableOn_levelSet_iff_integrableOn_levelSet_zero_mul_shiftDet
      hcont hC2 heik hcomp hr g).mp hint
    have hEr_bi : (⋃ i ∈ (Finset.univ : Finset (Fin n)), Er i) =
        EuclideanGeometry.levelSet d r := by simpa using hEr_union
    have hE_bi : (⋃ i ∈ (Finset.univ : Finset (Fin n)), E i) =
        EuclideanGeometry.levelSet d 0 := by simpa using hE_union
    rw [← hEr_bi, ← hE_bi,
      integral_biUnion_finset Finset.univ (fun i _ ↦ hEr_meas i)
        (fun i _ j _ hij ↦ hEr_disj hij)
        (fun i _ ↦ hint.mono_set (by rw [← hEr_union]; exact subset_iUnion Er i)),
      integral_biUnion_finset Finset.univ (fun i _ ↦ hE_meas i)
        (fun i _ j _ hij ↦ hE_disj hij)
        (fun i _ ↦ hint_pull.mono_set (by rw [← hE_union]; exact subset_iUnion E i))]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hfin2 : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
    have hL := TauCeti.integral_image_eq_integral_normDet_fderiv_smul
      (f := EuclideanGeometry.levelShiftMap d r ∘ γ i) (s := s i)
      (hs_meas i) (hψ_diff i) (hψ_fdinj i) (hψ_inj i) g
    have hR := TauCeti.integral_image_eq_integral_normDet_fderiv_smul (f := γ i) (s := s i)
      (hs_meas i) (hγ_diff i) (hγ_fdinj i) (hγ_inj i).injOn
      (fun x ↦ (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) *
        g (EuclideanGeometry.levelShiftMap d r x))
    rw [hfin2, hEr_img i] at hL; rw [hfin2, hγ_img i] at hR
    rw [hL, hR]
    refine setIntegral_congr_fun (hs_meas i) fun u hu ↦ ?_
    simp only [smul_eq_mul, Function.comp_apply, hψ_normDet i u hu]; ring
  · have hnot : ¬ IntegrableOn
        (fun x ↦ (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) *
          g (EuclideanGeometry.levelShiftMap d r x)) (EuclideanGeometry.levelSet d 0) μHE[2] :=
      mt (integrableOn_levelSet_iff_integrableOn_levelSet_zero_mul_shiftDet
        hcont hC2 heik hcomp hr g).mpr hint
    rw [integral_undef hint, integral_undef hnot]

/-- Any function continuous on a compact $C^2$ eikonal zero-level set `levelSet d 0` is
`μHE[2]`-integrable on `levelSet d 0`. -/
theorem integrableOn_levelSet_zero_of_continuousOn {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) {g : E3 → ℝ}
    (hg : ContinuousOn g (EuclideanGeometry.levelSet d 0)) :
    IntegrableOn g (EuclideanGeometry.levelSet d 0) μHE[2] := by
  have _ : IsFiniteMeasure (μHE[2].restrict (EuclideanGeometry.levelSet d 0)) :=
    ⟨by simpa using levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp⟩
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg
  refine Integrable.of_bound
    (hg.aestronglyMeasurable (EuclideanGeometry.isClosed_levelSet hcont 0).measurableSet) M ?_
  filter_upwards [ae_restrict_mem (EuclideanGeometry.isClosed_levelSet hcont 0).measurableSet]
    with x hx
  exact hM x hx

/-- Upper bound on the 2D Euclidean Hausdorff measure of a parallel level set `levelSet d r`
(`|r| < δ`) in terms of a uniform bound `C_J` on the Weingarten shift determinant over
`levelSet d 0`. -/
theorem hausdorffMeasure_levelSet_le {d : E3 → ℝ} {δ C_J r : ℝ} (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) (hr : |r| < δ)
    (hCJ : ∀ x ∈ EuclideanGeometry.levelSet d 0,
      |1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x| ≤ C_J) :
    μHE[2] (EuclideanGeometry.levelSet d r) ≤
      ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0) := by
  have h1 := lintegral_levelSet_eq_lintegral_levelSet_zero_mul_shiftDet hcont hC2 heik hcomp hr
    (fun _ ↦ (1 : ℝ≥0∞))
  rw [setLIntegral_one] at h1; rw [h1]
  calc ∫⁻ x in EuclideanGeometry.levelSet d 0,
        ENNReal.ofReal (1 - r * extMeanCurv d x + r ^ 2 * extGaussCurv d x) * 1 ∂μHE[2]
      ≤ ∫⁻ _ in EuclideanGeometry.levelSet d 0, ENNReal.ofReal C_J ∂μHE[2] := by
        refine setLIntegral_mono' (EuclideanGeometry.isClosed_levelSet hcont 0).measurableSet
          fun x hx ↦ ?_
        rw [mul_one]; exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hCJ x hx))
    _ = ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0) :=
        setLIntegral_const (EuclideanGeometry.levelSet d 0) (ENNReal.ofReal C_J)

private lemma volume_openTube_le {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) :
    ∃ C_J > 0, volume (EuclideanGeometry.openTube d δ) ≤
      ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0) * volume (Set.Ioo (-δ) δ) := by
  obtain ⟨C_J, hCJ_pos, hCJ⟩ := exists_bound_shiftDet hδ hcont hC2 hcomp
  refine ⟨C_J, hCJ_pos, ?_⟩
  have hU_meas := (EuclideanGeometry.isOpen_openTube hcont δ).measurableSet
  have hco := lintegral_tubular_coarea heik hU_meas Subset.rfl
    (measurable_const : Measurable (fun _ : E3 ↦ (1 : ℝ≥0∞)))
  rw [setLIntegral_one] at hco; rw [hco]
  calc ∫⁻ r in Set.Ioo (-δ) δ,
        ∫⁻ _ in EuclideanGeometry.openTube d δ ∩ EuclideanGeometry.levelSet d r, 1 ∂μHE[2]
      ≤ ∫⁻ _ in Set.Ioo (-δ) δ, ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0) := by
        refine setLIntegral_mono' measurableSet_Ioo fun r hr ↦ ?_
        rw [inter_eq_right.mpr (EuclideanGeometry.levelSet_subset_openTube (abs_lt.mpr hr)),
          setLIntegral_one]
        exact hausdorffMeasure_levelSet_le hcont hC2 heik hcomp (abs_lt.mpr hr)
          (hCJ r ⟨hr.1.le, hr.2.le⟩)
    _ = ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0) * volume (Set.Ioo (-δ) δ) :=
        setLIntegral_const (Set.Ioo (-δ) δ)
          (ENNReal.ofReal C_J * μHE[2] (EuclideanGeometry.levelSet d 0))

/-- An open $C^2$ eikonal tube `openTube d δ` around a compact zero-level set has finite 3D
Lebesgue volume. -/
theorem volume_openTube_lt_top {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ) (hcont : Continuous d)
    (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0)) :
    volume (EuclideanGeometry.openTube d δ) < ⊤ := by
  obtain ⟨_, _, hle⟩ := volume_openTube_le hδ hcont hC2 heik hcomp
  have hfinΓ := levelSet_zero_hausdorffMeasure_lt_top hδ hcont hC2 heik hcomp
  exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfinΓ)
    (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))

/-- Any nonempty compact zero-level set of a $C^2$ eikonal function on an open tube `openTube d δ`
(`δ > 0`) has strictly positive 2D Euclidean Hausdorff measure `0 < μHE[2] (levelSet d 0)`. -/
theorem levelSet_zero_hausdorffMeasure_pos {d : E3 → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hcont : Continuous d) (hC2 : ContDiffOn ℝ 2 d (EuclideanGeometry.openTube d δ))
    (heik : EuclideanGeometry.IsEikonalOn d (EuclideanGeometry.openTube d δ))
    (hcomp : IsCompact (EuclideanGeometry.levelSet d 0))
    (hne : (EuclideanGeometry.levelSet d 0).Nonempty) :
    0 < μHE[2] (EuclideanGeometry.levelSet d 0) := by
  by_contra hle
  have hzero : μHE[2] (EuclideanGeometry.levelSet d 0) = 0 := nonpos_iff_eq_zero.mp (not_lt.mp hle)
  have hvol_pos : 0 < volume (EuclideanGeometry.openTube d δ) :=
    (EuclideanGeometry.isOpen_openTube hcont δ).measure_pos volume
      (hne.mono (EuclideanGeometry.levelSet_subset_openTube (by simpa using hδ)))
  obtain ⟨_, _, hvol_le⟩ := volume_openTube_le hδ hcont hC2 heik hcomp
  rw [hzero, mul_zero, zero_mul] at hvol_le
  exact not_lt_of_ge hvol_le hvol_pos

end ParallelSurfacePullback

end PhaseField
