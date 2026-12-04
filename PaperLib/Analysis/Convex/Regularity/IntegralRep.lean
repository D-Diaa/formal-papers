/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convolution.WeightedMollification
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import PaperLib.Analysis.Convex.Regularity.Quasiconvex
import PaperLib.Analysis.Real.DiniIntegral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Instances.EReal.Lemmas
import TauCeti.Analysis.Convex.Function.Topology
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Gluing
import TauCeti.MeasureTheory.Function.MetricDerivative.Variation

/-!
# Roberts–Varberg Integral Representation, Endpoint Convexity Extension, and AC Splitting

One-dimensional regularity and integral representations for convex and concave functions:
Roberts–Varberg local absolute continuity and right-derivative Lebesgue integrals (including `ℝ≥0∞`
monotone/antitone densities), closed-interval and monotone endpoint extensions (real and `EReal`
epigraphs/hypographs), and splitting/gluing of `LocallyAbsolutelyContinuousOn` under
`LocallyBoundedVariationOn`.

## Main results

* `PaperLib.ConvexOn.locallyAbsolutelyContinuousOn`,
  `PaperLib.ConcaveOn.locallyAbsolutelyContinuousOn`,
  `PaperLib.ConvexOn.sub_eq_intervalIntegral_rightDeriv`,
  `PaperLib.ConcaveOn.sub_eq_intervalIntegral_rightDeriv`,
  `PaperLib.Convex.convexOn_of_monotoneOn_sub_eq_intervalIntegral`,
  `PaperLib.Convex.concaveOn_of_antitoneOn_sub_eq_intervalIntegral`,
  `PaperLib.Convex.convexOn_iff_locallyAbsolutelyContinuousOn_monotoneOn`,
  `PaperLib.Convex.concaveOn_iff_locallyAbsolutelyContinuousOn_antitoneOn`,
  `PaperLib.Convex.convexOn_iff_exists_monotoneOn_sub_eq_intervalIntegral`,
  `PaperLib.Convex.concaveOn_iff_exists_antitoneOn_sub_eq_intervalIntegral`,
  `PaperLib.ConvexOn.exists_lintegral_eq_of_monotoneOn`,
  `PaperLib.Convex.convexOn_of_monotoneOn_lintegral_eq`,
  `PaperLib.ConcaveOn.exists_lintegral_eq_of_monotoneOn`,
  `PaperLib.Convex.concaveOn_of_monotoneOn_lintegral_eq`.
* `PaperLib.Convex.convexOn_Icc_iff_of_convexOn_Ioo`,
  `PaperLib.Convex.concaveOn_Icc_iff_of_concaveOn_Ioo`,
  `PaperLib.Convex.convexOn_Iic_of_monotoneOn_of_convexOn_Iio`,
  `PaperLib.Convex.concaveOn_Ici_of_monotoneOn_of_concaveOn_Ioi`,
  `PaperLib.Convex.convexOn_Ioc_of_monotoneOn_of_convexOn_Ioo`,
  `PaperLib.Convex.concaveOn_Ico_of_monotoneOn_of_concaveOn_Ioo`,
  `PaperLib.Convex.convex_epigraph_Iic_of_monotoneOn_of_convex_epigraph_Iio`,
  `PaperLib.Convex.convex_epigraph_Ioc_of_monotoneOn_of_convex_epigraph_Ioo`,
  `PaperLib.Convex.convex_hypograph_Ici_of_monotoneOn_of_convex_hypograph_Ioi`,
  `PaperLib.Convex.convex_hypograph_Ico_of_monotoneOn_of_convex_hypograph_Ioo`.
* `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_of_split`,
  `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_iff_split_and_locallyBoundedVariationOn`,
  `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_of_split_Iic_Ici`,
  `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_of_split_of_monotone_antitone`.
* `PaperLib.Convex.not_convexOn_Icc_discontinuous_endpoint`,
  `PaperLib.MeasureTheory.oscillating_split_not_locallyAbsolutelyContinuousOn`.

## References

* Constantin P. Niculescu and Lars-Erik Persson, *Convex Functions and Their Applications*,
  Springer, 2006 (DOI `10.1007/0-387-31077-0`) and 2nd ed. 2018
  (DOI `10.1007/978-3-319-78337-6`).
* Giovanni Leoni, *A First Course in Sobolev Spaces*, 2nd ed., American Mathematical Society,
  2017, DOI `10.1090/gsm/181`.
* J. L. W. V. Jensen, "Sur les fonctions convexes et les inégalités entre les valeurs moyennes",
  *Acta Mathematica* (1906), DOI `10.1007/bf02418571`.
* Vladimir I. Bogachev, *Measure Theory*, Springer, 2007, DOI `10.1007/978-3-540-34514-5`.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib

/-! ### 1. Roberts–Varberg Characterization -/

section RobertsVarberg

/-- Every convex function `V : ℝ → ℝ` on an open convex set `I : Set ℝ` is locally absolutely
continuous on `I`. -/
theorem ConvexOn.locallyAbsolutelyContinuousOn {I : Set ℝ} {V : ℝ → ℝ} (hV : ConvexOn ℝ I V)
    (hI : IsOpen I) : LocallyAbsolutelyContinuousOn V I := by
  rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
  obtain ⟨K, hK⟩ := ((hV.locallyLipschitzOn hI).mono hsub).exists_lipschitzOnWith_of_compact
    isCompact_Icc
  exact (uIcc_of_le hab ▸ hK).absolutelyContinuousOnInterval

/-- Every concave function `V : ℝ → ℝ` on an open convex set `I : Set ℝ` is locally absolutely
continuous on `I`. -/
theorem ConcaveOn.locallyAbsolutelyContinuousOn {I : Set ℝ} {V : ℝ → ℝ} (hV : ConcaveOn ℝ I V)
    (hI : IsOpen I) : LocallyAbsolutelyContinuousOn V I := by
  have h := ConvexOn.locallyAbsolutelyContinuousOn hV.neg hI
  rw [locallyAbsolutelyContinuousOn_iff] at h ⊢
  exact fun _ _ hab hsub ↦ by simpa only [neg_neg] using (h hab hsub).neg

/-- **Roberts–Varberg FTC for convex functions**: if `V : ℝ → ℝ` is convex on an open set `I`,
then `V y - V x = ∫ t in x..y, derivWithin V (Set.Ioi t) t` for all `x, y ∈ I`. -/
theorem ConvexOn.sub_eq_intervalIntegral_rightDeriv {I : Set ℝ} {V : ℝ → ℝ} (hV : ConvexOn ℝ I V)
    (hI : IsOpen I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    V y - V x = ∫ t in x..y, derivWithin V (Set.Ioi t) t := by
  have hAC_univ :=
    locallyAbsolutelyContinuousOn_iff.mp (ConvexOn.locallyAbsolutelyContinuousOn hV hI)
  have hAC : AbsolutelyContinuousOnInterval V x y :=
    (le_total x y).elim (fun h ↦ hAC_univ h (hV.1.ordConnected.out hx hy))
      fun h ↦ (hAC_univ h (hV.1.ordConnected.out hy hx)).symm
  rw [← hAC.integral_deriv_eq_sub]; refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.mpr
    ((Real.countable_not_differentiableAt_of_convexOn hV hI).measure_zero volume)] with
      t ht_diff ht_uIoc
  have hdt : DifferentiableAt ℝ V t := by
    by_contra hnd
    exact ht_diff ⟨hV.1.ordConnected.uIcc_subset hx hy (uIoc_subset_uIcc ht_uIoc), hnd⟩
  exact (hdt.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi t)).symm

/-- **Roberts–Varberg FTC for concave functions**: if `V : ℝ → ℝ` is concave on an open set `I`,
then `V y - V x = ∫ t in x..y, derivWithin V (Set.Ioi t) t` for all `x, y ∈ I`. -/
theorem ConcaveOn.sub_eq_intervalIntegral_rightDeriv {I : Set ℝ} {V : ℝ → ℝ} (hV : ConcaveOn ℝ I V)
    (hI : IsOpen I) {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) :
    V y - V x = ∫ t in x..y, derivWithin V (Set.Ioi t) t := by
  have hneg := ConvexOn.sub_eq_intervalIntegral_rightDeriv hV.neg hI hx hy
  have hint : (fun t : ℝ ↦ derivWithin (-V) (Set.Ioi t) t) =
      fun t ↦ -derivWithin V (Set.Ioi t) t := funext fun _ ↦ derivWithin.neg
  rw [hint, intervalIntegral.integral_neg] at hneg; simp only [Pi.neg_apply] at hneg; linarith

namespace Convex

/-- If `V : ℝ → ℝ` equals the indefinite Lebesgue integral of a monotone function `v` on a
convex set `I : Set ℝ`, then `V` is convex on `I` (no a priori local absolute continuity
assumption is needed). -/
theorem convexOn_of_monotoneOn_sub_eq_intervalIntegral {I : Set ℝ} (hI : Convex ℝ I)
    {V v : ℝ → ℝ} (hv : MonotoneOn v I) (hrep : ∀ x ∈ I, ∀ y ∈ I, V y - V x = ∫ t in x..y, v t) :
    ConvexOn ℝ I V := by
  refine convexOn_of_slope_mono_adjacent hI fun {x y z} hx hz hxy hyz ↦ ?_
  have hy : y ∈ I := hI.ordConnected.out hx hz ⟨hxy.le, hyz.le⟩
  have h1 : V y - V x ≤ (y - x) * v y := by
    rw [hrep x hx y hy]
    exact (intervalIntegral.integral_mono_on hxy.le ((hv.mono (by
      rw [uIcc_of_le hxy.le]; exact hI.ordConnected.out hx hy)).intervalIntegrable)
      intervalIntegrable_const fun t ht ↦ hv (hI.ordConnected.out hx hy ht) hy ht.2).trans_eq
      (by simp [intervalIntegral.integral_const])
  have h2 : (z - y) * v y ≤ V z - V y := by
    rw [hrep y hy z hz]
    exact (by simp [intervalIntegral.integral_const] : (z - y) * v y = ∫ _ in y..z, v y).trans_le
      (intervalIntegral.integral_mono_on hyz.le intervalIntegrable_const ((hv.mono (by
        rw [uIcc_of_le hyz.le]; exact hI.ordConnected.out hy hz)).intervalIntegrable)
        fun t ht ↦ hv hy (hI.ordConnected.out hy hz ht) ht.1)
  exact ((div_le_iff₀ (sub_pos.mpr hxy)).mpr (by linarith)).trans
    ((le_div_iff₀ (sub_pos.mpr hyz)).mpr (by linarith) : v y ≤ (V z - V y) / (z - y))

/-- If `V : ℝ → ℝ` equals the indefinite Lebesgue integral of an antitone function `v` on a
convex set `I : Set ℝ`, then `V` is concave on `I` (no a priori local absolute continuity
assumption is needed). -/
theorem concaveOn_of_antitoneOn_sub_eq_intervalIntegral {I : Set ℝ} (hI : Convex ℝ I)
    {V v : ℝ → ℝ} (hv : AntitoneOn v I) (hrep : ∀ x ∈ I, ∀ y ∈ I, V y - V x = ∫ t in x..y, v t) :
    ConcaveOn ℝ I V :=
  neg_convexOn_iff.mp (convexOn_of_monotoneOn_sub_eq_intervalIntegral hI hv.neg fun x hx y hy ↦ by
    simp only [Pi.neg_apply, intervalIntegral.integral_neg, ← hrep x hx y hy]; ring)

/-- **Roberts–Varberg characterization of convexity**: on an open convex set `I : Set ℝ`,
`V : ℝ → ℝ` is convex if and only if `V` is locally absolutely continuous on `I` and equals an
indefinite Lebesgue integral of a monotone function `v : ℝ → ℝ` on `I`. The
`LocallyAbsolutelyContinuousOn V I` conjunct is automatic in the reverse direction; see
`convexOn_of_monotoneOn_sub_eq_intervalIntegral` and
`convexOn_iff_exists_monotoneOn_sub_eq_intervalIntegral`. -/
theorem convexOn_iff_locallyAbsolutelyContinuousOn_monotoneOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {V : ℝ → ℝ} :
    ConvexOn ℝ I V ↔ LocallyAbsolutelyContinuousOn V I ∧
      ∃ v : ℝ → ℝ, MonotoneOn v I ∧ ∀ x ∈ I, ∀ y ∈ I, V y - V x = ∫ t in x..y, v t :=
  ⟨fun hV ↦ ⟨ConvexOn.locallyAbsolutelyContinuousOn hV hI_open,
    fun t ↦ derivWithin V (Set.Ioi t) t,
    hI_open.interior_eq ▸ hV.monotoneOn_rightDeriv,
    fun _ hx _ hy ↦ ConvexOn.sub_eq_intervalIntegral_rightDeriv hV hI_open hx hy⟩,
    fun ⟨_, _, hv, hrep⟩ ↦ convexOn_of_monotoneOn_sub_eq_intervalIntegral hI_conv hv hrep⟩

/-- **Roberts–Varberg characterization of concavity**: on an open convex set `I : Set ℝ`,
`V : ℝ → ℝ` is concave if and only if `V` is locally absolutely continuous on `I` and equals an
indefinite Lebesgue integral of an antitone function `v : ℝ → ℝ` on `I`. The
`LocallyAbsolutelyContinuousOn V I` conjunct is automatic in the reverse direction; see
`concaveOn_of_antitoneOn_sub_eq_intervalIntegral` and
`concaveOn_iff_exists_antitoneOn_sub_eq_intervalIntegral`. -/
theorem concaveOn_iff_locallyAbsolutelyContinuousOn_antitoneOn {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {V : ℝ → ℝ} :
    ConcaveOn ℝ I V ↔ LocallyAbsolutelyContinuousOn V I ∧
      ∃ v : ℝ → ℝ, AntitoneOn v I ∧ ∀ x ∈ I, ∀ y ∈ I, V y - V x = ∫ t in x..y, v t := by
  refine ⟨fun hV ↦ ⟨ConcaveOn.locallyAbsolutelyContinuousOn hV hI_open,
    fun t ↦ derivWithin V (Set.Ioi t) t,
    ?_, fun _ hx _ hy ↦ ConcaveOn.sub_eq_intervalIntegral_rightDeriv hV hI_open hx hy⟩,
    fun ⟨_, _, hv, hrep⟩ ↦ concaveOn_of_antitoneOn_sub_eq_intervalIntegral hI_conv hv hrep⟩
  have hmono := hI_open.interior_eq ▸ hV.neg.monotoneOn_rightDeriv
  intro x hx y hy hxy; have hle := hmono hx hy hxy; dsimp only at hle
  rwa [derivWithin.neg, derivWithin.neg, neg_le_neg_iff] at hle

/-- **Roberts–Varberg integral characterization of convexity**: on an open convex set `I : Set ℝ`,
`V : ℝ → ℝ` is convex if and only if it equals an indefinite Lebesgue integral of a monotone
function `v : ℝ → ℝ` on `I`. -/
theorem convexOn_iff_exists_monotoneOn_sub_eq_intervalIntegral {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {V : ℝ → ℝ} :
    ConvexOn ℝ I V ↔
      ∃ v : ℝ → ℝ, MonotoneOn v I ∧ ∀ x ∈ I, ∀ y ∈ I, V y - V x = ∫ t in x..y, v t :=
  ⟨fun hV ↦ ((convexOn_iff_locallyAbsolutelyContinuousOn_monotoneOn hI_open hI_conv).mp hV).2,
    fun ⟨_, hv, hrep⟩ ↦ convexOn_of_monotoneOn_sub_eq_intervalIntegral hI_conv hv hrep⟩

/-- **Roberts–Varberg integral characterization of concavity**: on an open convex set `I : Set ℝ`,
`V : ℝ → ℝ` is concave if and only if it equals an indefinite Lebesgue integral of an antitone
function `v : ℝ → ℝ` on `I`. -/
theorem concaveOn_iff_exists_antitoneOn_sub_eq_intervalIntegral {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {V : ℝ → ℝ} :
    ConcaveOn ℝ I V ↔
      ∃ v : ℝ → ℝ, AntitoneOn v I ∧ ∀ x ∈ I, ∀ y ∈ I, V y - V x = ∫ t in x..y, v t :=
  ⟨fun hV ↦ ((concaveOn_iff_locallyAbsolutelyContinuousOn_antitoneOn hI_open hI_conv).mp hV).2,
    fun ⟨_, hv, hrep⟩ ↦ concaveOn_of_antitoneOn_sub_eq_intervalIntegral hI_conv hv hrep⟩

end Convex

end RobertsVarberg

/-! ### 2. Nonnegative `ℝ≥0∞`-Valued Density Equivalence for Monotone Functions -/

private lemma derivWithin_nonneg_of_monotoneOn {I : Set ℝ} {V : ℝ → ℝ} (hI_open : IsOpen I)
    (hmono : MonotoneOn V I) {t : ℝ} (ht : t ∈ I)
    (hd : HasDerivWithinAt V (derivWithin V (Set.Ioi t) t) (Set.Ioi t) t) :
    0 ≤ derivWithin V (Set.Ioi t) t := by
  refine ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Ioi).mp hd) ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (hI_open.mem_nhds ht), self_mem_nhdsWithin] with
    y hy (hty : t < y)
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hmono ht hy hty.le)) (sub_nonneg.mpr hty.le)

private lemma lintegral_ofReal_derivWithin_eq {I : Set ℝ} (hI_conv : Convex ℝ I) {V : ℝ → ℝ}
    {w : ℝ → ℝ} (hw_nn : ∀ t ∈ I, 0 ≤ w t)
    (hw_int : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y → IntervalIntegrable w volume x y)
    (hsub : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → V y - V x = ∫ t in x..y, w t) :
    ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, ENNReal.ofReal (w t) := by
  intro x y hx hy hxy
  rw [hsub hx hy, intervalIntegral.integral_of_le hxy, ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp (hw_int hx hy hxy))
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
      hw_nn t (hI_conv.ordConnected.out hx hy (Ioc_subset_Icc_self ht)))]

/-- A monotone convex function on an open convex set `I : Set ℝ` admits a monotone density
`v : ℝ → ℝ≥0∞` representing increments `ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t`. -/
theorem ConvexOn.exists_lintegral_eq_of_monotoneOn {I : Set ℝ} {V : ℝ → ℝ} (hV : ConvexOn ℝ I V)
    (hI_open : IsOpen I) (hmono : MonotoneOn V I) :
    ∃ v : ℝ → ℝ≥0∞, MonotoneOn v I ∧ ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t := by
  let w : ℝ → ℝ := fun t ↦ derivWithin V (Set.Ioi t) t
  have hw_mono : MonotoneOn w I := hI_open.interior_eq ▸ hV.monotoneOn_rightDeriv
  exact ⟨fun t ↦ ENNReal.ofReal (w t), fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal
    (hw_mono hx hy hxy), lintegral_ofReal_derivWithin_eq hV.1 (fun t ht ↦
      derivWithin_nonneg_of_monotoneOn hI_open hmono ht
        (hV.hasDerivWithinAt_rightDeriv_of_mem_interior (hI_open.interior_eq.symm ▸ ht)))
    (fun _ _ hx hy hxy ↦ (hw_mono.mono (by
      rw [uIcc_of_le hxy]; exact hV.1.ordConnected.out hx hy)).intervalIntegrable)
    (fun _ _ hx hy ↦ ConvexOn.sub_eq_intervalIntegral_rightDeriv hV hI_open hx hy)⟩

/-- A monotone concave function on an open convex set `I : Set ℝ` admits an antitone density
`v : ℝ → ℝ≥0∞` representing increments `ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t`. -/
theorem ConcaveOn.exists_lintegral_eq_of_monotoneOn {I : Set ℝ} {V : ℝ → ℝ} (hV : ConcaveOn ℝ I V)
    (hI_open : IsOpen I) (hmono : MonotoneOn V I) :
    ∃ v : ℝ → ℝ≥0∞, AntitoneOn v I ∧ ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t := by
  let w : ℝ → ℝ := fun t ↦ derivWithin V (Set.Ioi t) t
  have hw_anti : AntitoneOn w I := by
    have hm := hI_open.interior_eq ▸ hV.neg.monotoneOn_rightDeriv
    intro x hx y hy hxy; have hle := hm hx hy hxy; dsimp only at hle
    rwa [derivWithin.neg, derivWithin.neg, neg_le_neg_iff] at hle
  have hw_nn : ∀ t ∈ I, 0 ≤ w t := fun t ht ↦ by
    have hd := (hV.neg.hasDerivWithinAt_rightDeriv_of_mem_interior
      (hI_open.interior_eq.symm ▸ ht)).neg
    simp only [neg_neg, ← derivWithin.neg] at hd
    exact derivWithin_nonneg_of_monotoneOn hI_open hmono ht (by simpa [w] using hd)
  exact ⟨fun t ↦ ENNReal.ofReal (w t), fun _ hx _ hy hxy ↦ ENNReal.ofReal_le_ofReal
    (hw_anti hx hy hxy), lintegral_ofReal_derivWithin_eq hV.1 hw_nn (fun _ _ hx hy hxy ↦
      (hw_anti.mono (by rw [uIcc_of_le hxy]; exact hV.1.ordConnected.out hx hy)).intervalIntegrable)
    (fun _ _ hx hy ↦ ConcaveOn.sub_eq_intervalIntegral_rightDeriv hV hI_open hx hy)⟩

namespace Convex

private lemma ne_top_on_open_of_lintegral_eq {I : Set ℝ} {V : ℝ → ℝ} {v : ℝ → ℝ≥0∞}
    (hrep : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t)
    {x y t : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    (hconst : ∀ s ∈ Set.Ioc x y, v t = ⊤ → v s = ⊤) : v t ≠ ⊤ := by
  intro htop
  have hle : ∫⁻ _ in Set.Ioc x y, (⊤ : ℝ≥0∞) ≤ ∫⁻ s in Set.Ioc x y, v s :=
    setLIntegral_mono' measurableSet_Ioc fun s hs ↦ le_top.trans_eq (hconst s hs htop).symm
  rw [setLIntegral_const, Real.volume_Ioc,
    ENNReal.top_mul (ENNReal.ofReal_pos.mpr (sub_pos.mpr hxy)).ne'] at hle
  exact ENNReal.ofReal_ne_top ((hrep hx hy hxy.le).trans (top_le_iff.mp hle))

private lemma sub_eq_intervalIntegral_toReal_of_lintegral {I : Set ℝ} (hI_conv : Convex ℝ I)
    {V : ℝ → ℝ} (hmono : MonotoneOn V I) {v : ℝ → ℝ≥0∞} (hv_ne : ∀ t ∈ I, v t ≠ ⊤)
    (hrep : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t)
    (hint_on : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      IntegrableOn (fun t ↦ (v t).toReal) (Set.Ioc x y) volume) :
    ∀ x ∈ I, ∀ y ∈ I, V y - V x = ∫ t in x..y, (v t).toReal := by
  have hle : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y → V y - V x = ∫ t in x..y, (v t).toReal := by
    intro x y hx hy hxy
    have hcongr : ∫⁻ t in Set.Ioc x y, v t = ∫⁻ t in Set.Ioc x y, ENNReal.ofReal (v t).toReal :=
      setLIntegral_congr_fun measurableSet_Ioc fun t ht ↦ (ENNReal.ofReal_toReal
        (hv_ne t (hI_conv.ordConnected.out hx hy (Ioc_subset_Icc_self ht)))).symm
    have heq := hrep hx hy hxy
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal (hint_on hx hy hxy)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ ENNReal.toReal_nonneg)] at heq
    rw [ENNReal.ofReal_eq_ofReal_iff (sub_nonneg.mpr (hmono hx hy hxy))
      (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ ENNReal.toReal_nonneg)] at heq
    rwa [intervalIntegral.integral_of_le hxy]
  intro x hx y hy; exact (le_total x y).elim (hle hx hy) fun hyx ↦ by
    have h := hle hy hx hyx; rw [intervalIntegral.integral_symm]; linarith

/-- **Converse `ℝ≥0∞` density criterion for convexity**: if `V` is monotone on an open convex set
`I : Set ℝ` and `ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t` for a monotone density
`v : ℝ → ℝ≥0∞` on `I`, then `V` is convex on `I`. -/
theorem convexOn_of_monotoneOn_lintegral_eq {I : Set ℝ} (hI_open : IsOpen I) (hI_conv : Convex ℝ I)
    {V : ℝ → ℝ} (hmono : MonotoneOn V I) {v : ℝ → ℝ≥0∞} (hv_mono : MonotoneOn v I)
    (hrep : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t) :
    ConvexOn ℝ I V := by
  have hv_ne : ∀ t ∈ I, v t ≠ ⊤ := fun t ht ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI_open t ht
    have hy : t + r / 2 ∈ I := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    exact ne_top_on_open_of_lintegral_eq hrep ht hy (by linarith) fun s hs htop ↦
      top_le_iff.mp (htop ▸ hv_mono ht (hI_conv.ordConnected.out ht hy ⟨hs.1.le, hs.2⟩) hs.1.le)
  have hw_mono : MonotoneOn (fun t ↦ (v t).toReal) I :=
    fun _ hx _ hy hxy ↦ ENNReal.toReal_mono (hv_ne _ hy) (hv_mono hx hy hxy)
  exact convexOn_of_monotoneOn_sub_eq_intervalIntegral hI_conv hw_mono
    (sub_eq_intervalIntegral_toReal_of_lintegral hI_conv hmono hv_ne hrep fun _ _ hx hy hxy ↦
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp (hw_mono.mono
        (by rw [uIcc_of_le hxy]; exact hI_conv.ordConnected.out hx hy)).intervalIntegrable)

/-- **Converse `ℝ≥0∞` density criterion for concavity**: if `V` is monotone on an open convex set
`I : Set ℝ` and `ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t` for an antitone density
`v : ℝ → ℝ≥0∞` on `I`, then `V` is concave on `I`. -/
theorem concaveOn_of_monotoneOn_lintegral_eq {I : Set ℝ} (hI_open : IsOpen I)
    (hI_conv : Convex ℝ I) {V : ℝ → ℝ} (hmono : MonotoneOn V I) {v : ℝ → ℝ≥0∞}
    (hv_anti : AntitoneOn v I) (hrep : ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → x ≤ y →
      ENNReal.ofReal (V y - V x) = ∫⁻ t in Set.Ioc x y, v t) :
    ConcaveOn ℝ I V := by
  have hv_ne : ∀ t ∈ I, v t ≠ ⊤ := fun t ht ↦ by
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI_open t ht
    have hx : t - r / 2 ∈ I := hball <| by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos (half_pos hr)]
      exact half_lt_self hr
    exact ne_top_on_open_of_lintegral_eq hrep hx ht (by linarith) fun s hs htop ↦
      top_le_iff.mp (htop ▸ hv_anti (hI_conv.ordConnected.out hx ht ⟨hs.1.le, hs.2⟩) ht hs.2)
  have hw_anti : AntitoneOn (fun t ↦ (v t).toReal) I :=
    fun _ hx _ hy hxy ↦ ENNReal.toReal_mono (hv_ne _ hx) (hv_anti hx hy hxy)
  have hrep_w := sub_eq_intervalIntegral_toReal_of_lintegral hI_conv hmono hv_ne hrep
    fun _ _ hx hy hxy ↦ (intervalIntegrable_iff_integrableOn_Ioc_of_le hxy).mp (hw_anti.mono
      (by rw [uIcc_of_le hxy]; exact hI_conv.ordConnected.out hx hy)).intervalIntegrable
  exact concaveOn_of_antitoneOn_sub_eq_intervalIntegral hI_conv hw_anti hrep_w

end Convex

/-! ### 3. Endpoint Extension Lemmas (Real and Extended-Real) -/

namespace Convex

private lemma exists_tendsto_nhdsGT_le_of_convexOn_Icc {V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV : ConvexOn ℝ (Set.Icc a b) V) :
    ∃ La : ℝ, Tendsto V (𝓝[>] a) (𝓝 La) ∧ La ≤ V a := by
  let m : ℝ := (a + b) / 2
  have hm_int : m ∈ interior (Set.Icc a b) := by
    rw [interior_Icc]; dsimp [m]; constructor <;> linarith
  have h_bddAbove : BddAbove (V '' Set.Ioo a b) := ⟨max (V a) (V b), by
    rintro _ ⟨x, hx, rfl⟩; exact hV.le_max_of_mem_segment (left_mem_Icc.mpr hab.le)
      (right_mem_Icc.mpr hab.le)
      (by rw [segment_eq_uIcc, uIcc_of_le hab.le]; exact Ioo_subset_Icc_self hx)⟩
  have h_bddBelow : BddBelow (V '' Set.Ioo a b) := by
    let s : ℝ := derivWithin V (Set.Ioi m) m
    have hm_bds : a < m ∧ m < b := by dsimp only [m]; constructor <;> linarith
    refine ⟨V m - |s| * (b - a), ?_⟩; rintro _ ⟨x, hx, rfl⟩
    rcases lt_trichotomy x m with hxm | rfl | hmx
    · have hs := (hV.slope_le_leftDeriv_of_mem_interior (Ioo_subset_Icc_self hx) hm_int hxm).trans
        (hV.leftDeriv_le_rightDeriv_of_mem_interior hm_int)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hxm)] at hs
      have h1 : V m - V x ≤ |s| * (b - a) := hs.trans (mul_le_mul (le_abs_self s)
        (by linarith [hx.1, hm_bds.2]) (sub_nonneg.mpr hxm.le) (abs_nonneg s))
      linarith
    · nlinarith [abs_nonneg s, hab]
    · have hs := hV.rightDeriv_le_slope_of_mem_interior hm_int (Ioo_subset_Icc_self hx) hmx
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hmx)] at hs
      have := mul_le_mul_of_nonneg_left (show -(b - a) ≤ -(x - m) by linarith [hx.2, hm_bds.1])
        (abs_nonneg s)
      have := mul_le_mul_of_nonneg_right (neg_abs_le s) (sub_nonneg.mpr hmx.le); linarith
  obtain ⟨_, A, B, hAB_union, _, hAB_ord, _, _, hA_anti, hB_mono⟩ :=
    quasiconvexOn_iff_exists_partition.mp
      (hV.subset Ioo_subset_Icc_self (convex_Ioo a b)).quasiconvexOn
  obtain ⟨La, hLa⟩ : ∃ La : ℝ, Tendsto V (𝓝[>] a) (𝓝 La) := by
    rcases A.eq_empty_or_nonempty with rfl | ⟨c, hc⟩
    · exact ⟨sInf (V '' Set.Ioo a b), ((by simpa using hAB_union : B = Set.Ioo a b) ▸
        hB_mono).tendsto_nhdsWithin_Ioo_right (nonempty_Ioo.mpr hab) h_bddBelow⟩
    · have hcIoo : c ∈ Set.Ioo a b := hAB_union ▸ Or.inl hc
      have hsub_A : Set.Ioo a c ⊆ A := fun x hx ↦
        (hAB_union.symm ▸ ⟨hx.1, hx.2.trans hcIoo.2⟩ : x ∈ A ∪ B).elim id fun hxB ↦
          absurd (hAB_ord c hc x hxB) (not_lt_of_gt hx.2)
      exact ⟨sSup (V '' Set.Ioo a c), (hA_anti.mono hsub_A).tendsto_nhdsWithin_Ioo_right
        (nonempty_Ioo.mpr hcIoo.1) (h_bddAbove.mono (image_mono (Ioo_subset_Ioo_right hcIoo.2.le)))⟩
  have hγ : Tendsto (fun t : ℝ ↦ (1 - t) * a + t * b) (𝓝[>] (0 : ℝ)) (𝓝[>] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨((by fun_prop : Continuous fun t : ℝ ↦ (1 - t) * a + t * b
      ).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp), by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); change a < (1 - t) * a + t * b
        nlinarith⟩
  refine ⟨La, hLa, le_of_tendsto_of_tendsto (hLa.comp hγ) (((by fun_prop : Continuous fun t : ℝ ↦
    (1 - t) * V a + t * V b).tendsto 0).mono_left nhdsWithin_le_nhds |>.trans_eq (by simp)) ?_⟩
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
  simpa only [Function.comp_apply, smul_eq_mul] using hV.2 (left_mem_Icc.mpr hab.le)
    (right_mem_Icc.mpr hab.le) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)

/-- **Closed-interval convexity extension criterion**: for `a < b` and `V : ℝ → ℝ` convex on
`Set.Ioo a b`, `V` is convex on `Set.Icc a b` if and only if `V` has finite right limit `La ≤ V a`
at `a` and finite left limit `Lb ≤ V b` at `b`. -/
theorem convexOn_Icc_iff_of_convexOn_Ioo {V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV : ConvexOn ℝ (Set.Ioo a b) V) :
    ConvexOn ℝ (Set.Icc a b) V ↔
      (∃ La : ℝ, Tendsto V (𝓝[>] a) (𝓝 La) ∧ La ≤ V a) ∧
      (∃ Lb : ℝ, Tendsto V (𝓝[<] b) (𝓝 Lb) ∧ Lb ≤ V b) := by
  constructor
  · intro hV_Icc; refine ⟨exists_tendsto_nhdsGT_le_of_convexOn_Icc hab hV_Icc, ?_⟩
    have hW : ConvexOn ℝ (Set.Icc (-b) (-a)) (fun t ↦ V (-t)) :=
      (hV_Icc.comp_affineMap (-AffineMap.id ℝ ℝ)).subset (fun t ht ↦ by
        change -t ∈ Set.Icc a b; exact ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (convex_Icc (-b) (-a))
    obtain ⟨Lb, hLb_tend, hLb_le⟩ := exists_tendsto_nhdsGT_le_of_convexOn_Icc (neg_lt_neg hab) hW
    have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] b) (𝓝[>] (-b)) := tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_neg.tendsto b).mono_left nhdsWithin_le_nhds,
        by filter_upwards [self_mem_nhdsWithin] with x (hx : x < b); exact neg_lt_neg hx⟩
    exact ⟨Lb, by simpa only [Function.comp_def, neg_neg] using hLb_tend.comp hneg,
      by simpa using hLb_le⟩
  · rintro ⟨⟨La, hLa_tend, hLa_le⟩, ⟨Lb, hLb_tend, hLb_le⟩⟩
    let W : ℝ → ℝ := fun x ↦ if x = a then La else if x = b then Lb else V x
    have hW_Ioo : ConvexOn ℝ (Set.Ioo a b) W := hV.congr fun x hx ↦ by simp [W, hx.1.ne', hx.2.ne]
    have hW_cont : ContinuousOn W (Set.Icc a b) := fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with hxa | hax
      · rw [hxa.symm, show Set.Icc a b = insert a (Set.Ioc a b) by ext t; simp; grind,
          continuousWithinAt_insert_self, ContinuousWithinAt, show W a = La by simp [W]]
        refine (hLa_tend.mono_left (nhdsWithin_mono a Ioc_subset_Ioi_self)).congr' ?_
        filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hab), self_mem_nhdsWithin] with
          t htb hta
        dsimp only [W]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hta.1.ne'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h htb.ne)]
      · rcases eq_or_lt_of_le hx.2 with hxb | hxb
        · rw [hxb, show Set.Icc a b = insert b (Set.Ico a b) by ext t; simp; grind,
            continuousWithinAt_insert_self, ContinuousWithinAt, show W b = Lb by simp [W, hab.ne']]
          refine (hLb_tend.mono_left (nhdsWithin_mono b Ico_subset_Iio_self)).congr' ?_
          filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hab), self_mem_nhdsWithin] with
            t hta htb
          dsimp only [W]; rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hta.ne'),
            ite_eq_right_iff.mpr (fun h ↦ absurd h htb.2.ne)]
        · refine ((hV.continuousOn_interior x
            (by rw [interior_Ioo]; exact ⟨hax, hxb⟩)).continuousAt
            (by rw [interior_Ioo]; exact isOpen_Ioo.mem_nhds ⟨hax, hxb⟩)).congr ?_
            |>.continuousWithinAt
          filter_upwards [isOpen_Ioo.mem_nhds ⟨hax, hxb⟩] with t ht; simp [W, ht.1.ne', ht.2.ne]
    have hW_Icc : ConvexOn ℝ (Set.Icc a b) W := by
      rw [← closure_Ioo hab.ne] at hW_cont ⊢; exact hW_Ioo.closure_of_continuousOn hW_cont
    refine ⟨convex_Icc a b, fun x hx y hy p q hp hq hpq ↦ ?_⟩
    rcases eq_or_lt_of_le hp with rfl | hp_pos; · simp [show q = 1 by linarith]
    rcases eq_or_lt_of_le hq with rfl | hq_pos; · simp [show p = 1 by linarith]
    rcases eq_or_ne x y with rfl | hxy
    · simp only [smul_eq_mul]; rw [← add_mul, ← add_mul, hpq, one_mul, one_mul]
    · have hopen : ∀ u v p' q' : ℝ, a ≤ u → u < v → v ≤ b → 0 < p' → 0 < q' → p' + q' = 1 →
          p' * u + q' * v ∈ Set.Ioo a b := fun u v p' q' hau huv hvb hp' hq' hpq' ↦
        ⟨by have : 0 ≤ p' * (u - a) := mul_nonneg hp'.le (sub_nonneg.mpr hau)
            have : 0 < q' * (v - a) := mul_pos hq' (sub_pos.mpr (hau.trans_lt huv))
            linarith [show (p' + q') * a = a by rw [hpq', one_mul]],
         by have : 0 < p' * (b - u) := mul_pos hp' (sub_pos.mpr (huv.trans_le hvb))
            have : 0 ≤ q' * (b - v) := mul_nonneg hq'.le (sub_nonneg.mpr hvb)
            linarith [show (p' + q') * b = b by rw [hpq', one_mul]]⟩
      have hz_Ioo : p * x + q * y ∈ Set.Ioo a b := (lt_or_gt_of_ne hxy).elim
        (fun hlt ↦ hopen x y p q hx.1 hlt hy.2 hp_pos hq_pos hpq) fun hgt ↦
          add_comm (p * x) (q * y) ▸ hopen y x q p hy.1 hgt hx.2 hq_pos hp_pos (add_comm p q ▸ hpq)
      have hle_W : ∀ z ∈ Set.Icc a b, W z ≤ V z := fun z _ ↦ by
        dsimp only [W]; split_ifs with h1 h2; exacts [h1 ▸ hLa_le, h2 ▸ hLb_le, le_rfl]
      have hW_eq : V (p * x + q * y) = W (p * x + q * y) := by simp [W, hz_Ioo.1.ne', hz_Ioo.2.ne]
      simpa only [smul_eq_mul] using hW_eq ▸ (hW_Icc.2 hx hy hp hq hpq).trans
        (by simp only [smul_eq_mul]; gcongr <;> [exact hle_W x hx; exact hle_W y hy])

/-- **Closed-interval concavity extension criterion**: for `a < b` and `V : ℝ → ℝ` concave on
`Set.Ioo a b`, `V` is concave on `Set.Icc a b` if and only if `V` has finite right limit `V a ≤ La`
at `a` and finite left limit `V b ≤ Lb` at `b`. -/
theorem concaveOn_Icc_iff_of_concaveOn_Ioo {V : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hV : ConcaveOn ℝ (Set.Ioo a b) V) :
    ConcaveOn ℝ (Set.Icc a b) V ↔
      (∃ La : ℝ, Tendsto V (𝓝[>] a) (𝓝 La) ∧ V a ≤ La) ∧
      (∃ Lb : ℝ, Tendsto V (𝓝[<] b) (𝓝 Lb) ∧ V b ≤ Lb) := by
  have h := convexOn_Icc_iff_of_convexOn_Ioo hab hV.neg; rw [neg_convexOn_iff] at h; rw [h]
  refine ⟨fun ⟨⟨La, hLa, h1⟩, ⟨Lb, hLb, h2⟩⟩ ↦ ?_, fun ⟨⟨La, hLa, h1⟩, ⟨Lb, hLb, h2⟩⟩ ↦ ?_⟩
  · dsimp only [Pi.neg_apply] at h1 h2; exact ⟨⟨-La, by simpa [Pi.neg_def] using hLa.neg,
      by linarith⟩, ⟨-Lb, by simpa [Pi.neg_def] using hLb.neg, by linarith⟩⟩
  · exact ⟨⟨-La, by simpa [Pi.neg_def] using hLa.neg, by dsimp; linarith⟩,
      ⟨-Lb, by simpa [Pi.neg_def] using hLb.neg, by dsimp; linarith⟩⟩

private lemma convex_epigraph_of_monotoneOn_of_inter_Iio {S : Set ℝ} {V : ℝ → EReal} {b : ℝ}
    (hS : Convex ℝ S) (hb : b ∈ S) (hSb : S ⊆ Set.Iic b) (hmono : MonotoneOn V S)
    (hepi : Convex ℝ {p : ℝ × ℝ | p.1 ∈ S ∩ Set.Iio b ∧ V p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ S ∧ V p.1 ≤ (p.2 : EReal)} := by
  have hstep : ∀ ⦃x₁ r₁ x₂ r₂ p q : ℝ⦄, x₁ ∈ S → V x₁ ≤ (r₁ : EReal) →
      x₂ ∈ S → V x₂ ≤ (r₂ : EReal) → 0 < p → 0 < q → p + q = 1 → x₁ < x₂ →
      V (p * x₁ + q * x₂) ≤ ((p * r₁ + q * r₂ : ℝ) : EReal) := by
    intro x₁ r₁ x₂ r₂ p q hx₁ hr₁ hx₂ hr₂ hp hq hpq hx_lt
    have hx₁_lt_b : x₁ < b := hx_lt.trans_le (hSb hx₂)
    have hx₁_mem : (x₁, r₁) ∈ {p : ℝ × ℝ | p.1 ∈ S ∩ Set.Iio b ∧ V p.1 ≤ (p.2 : EReal)} :=
      ⟨⟨hx₁, hx₁_lt_b⟩, hr₁⟩
    rcases lt_or_eq_of_le (hSb hx₂) with hx₂_lt | rfl
    · exact (hepi hx₁_mem (⟨⟨hx₂, hx₂_lt⟩, hr₂⟩ :
        (x₂, r₂) ∈ {p : ℝ × ℝ | p.1 ∈ S ∩ Set.Iio b ∧ V p.1 ≤ (p.2 : EReal)}) hp.le hq.le hpq).2
    · let z : ℝ := p * x₁ + q * x₂
      have hxz : x₁ < z := by dsimp [z]; linarith [mul_lt_mul_of_pos_left hx₁_lt_b hq,
        show (p + q) * x₁ = x₁ by rw [hpq, one_mul]]
      have hzb : z < x₂ := by dsimp [z]; linarith [mul_lt_mul_of_pos_left hx₁_lt_b hp,
        show (p + q) * x₂ = x₂ by rw [hpq, one_mul]]
      let rhs : ℝ → EReal :=
        fun t ↦ (((1 - (z - x₁) / (t - x₁)) * r₁ + ((z - x₁) / (t - x₁)) * r₂ : ℝ) : EReal)
      have htend : Tendsto rhs (𝓝[<] x₂) (𝓝 ((p * r₁ + q * r₂ : ℝ) : EReal)) := by
        have hbx : x₂ - x₁ ≠ 0 := sub_ne_zero.mpr hx₁_lt_b.ne'
        have hq_eq : (z - x₁) / (x₂ - x₁) = q := by
          rw [show z - x₁ = q * (x₂ - x₁) by dsimp [z]; linear_combination x₁ * hpq,
            mul_div_cancel_right₀ _ hbx]
        have hev : rhs x₂ = ((p * r₁ + q * r₂ : ℝ) : EReal) := by
          rw [show rhs x₂ = (((1 - q) * r₁ + q * r₂ : ℝ) : EReal) by dsimp [rhs]; rw [hq_eq],
            show 1 - q = p by linarith]
        exact hev ▸ (continuous_coe_real_ereal.continuousAt.comp
          (by fun_prop (disch := exact hbx))).tendsto.mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto htend ?_; filter_upwards [Ioo_mem_nhdsLT hzb] with t ht
      have htx : x₁ < t := hxz.trans ht.1
      have htS : t ∈ S := hS.ordConnected.out hx₁ hb ⟨htx.le, ht.2.le⟩
      have ht_mem : (t, r₂) ∈ {p : ℝ × ℝ | p.1 ∈ S ∩ Set.Iio x₂ ∧ V p.1 ≤ (p.2 : EReal)} :=
        ⟨⟨htS, ht.2⟩, (hmono htS hb ht.2.le).trans hr₂⟩
      let q' : ℝ := (z - x₁) / (t - x₁)
      have hcomb : (1 - q') * x₁ + q' * t = z := by
        have htx_ne : t - x₁ ≠ 0 := sub_ne_zero.mpr htx.ne'
        dsimp [q']; field_simp [htx_ne]; ring
      have hineq := (hepi hx₁_mem ht_mem (sub_nonneg.mpr ((div_le_one (sub_pos.mpr htx)).mpr
        (by linarith [ht.1]))) (div_nonneg (sub_nonneg.mpr hxz.le) (sub_nonneg.mpr htx.le))
        (sub_add_cancel 1 q')).2
      dsimp [q'] at hcomb
      simpa only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul,
        hcomb] using hineq
  rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ p q hp hq hpq
  simp only [mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
    smul_eq_mul] at hx₁ hx₂ ⊢
  refine ⟨hS hx₁.1 hx₂.1 hp hq hpq, ?_⟩
  rcases eq_or_lt_of_le hp with rfl | hp_pos; · simpa [show q = 1 by linarith] using hx₂.2
  rcases eq_or_lt_of_le hq with rfl | hq_pos; · simpa [show p = 1 by linarith] using hx₁.2
  rcases lt_trichotomy x₁ x₂ with hx_lt | rfl | hx_gt
  · exact hstep hx₁.1 hx₁.2 hx₂.1 hx₂.2 hp_pos hq_pos hpq hx_lt
  · rw [← add_mul, hpq, one_mul]; rcases le_total r₁ r₂ with h12 | h21
    · exact hx₁.2.trans (EReal.coe_le_coe_iff.mpr (by
        linarith [mul_le_mul_of_nonneg_left h12 hq, show (p + q) * r₁ = r₁ by rw [hpq, one_mul]]))
    · exact hx₂.2.trans (EReal.coe_le_coe_iff.mpr (by
        linarith [mul_le_mul_of_nonneg_left h21 hp, show (p + q) * r₂ = r₂ by rw [hpq, one_mul]]))
  · rw [add_comm (p * x₁) (q * x₂), add_comm (p * r₁) (q * r₂)]
    exact hstep hx₂.1 hx₂.2 hx₁.1 hx₁.2 hq_pos hp_pos (add_comm p q ▸ hpq) hx_gt

/-- Extended-real monotone right-endpoint epigraph convexity extension on `Set.Iic b`. -/
theorem convex_epigraph_Iic_of_monotoneOn_of_convex_epigraph_Iio {V : ℝ → EReal} {b : ℝ}
    (hmono : MonotoneOn V (Set.Iic b))
    (hepi : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Iio b ∧ V p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Iic b ∧ V p.1 ≤ (p.2 : EReal)} :=
  convex_epigraph_of_monotoneOn_of_inter_Iio (convex_Iic b) le_rfl Subset.rfl hmono
    (by simpa [inter_eq_right.mpr Iio_subset_Iic_self] using hepi)

/-- Extended-real monotone right-endpoint epigraph convexity extension on `Set.Ioc a b`. -/
theorem convex_epigraph_Ioc_of_monotoneOn_of_convex_epigraph_Ioo {V : ℝ → EReal} {a b : ℝ}
    (hmono : MonotoneOn V (Set.Ioc a b))
    (hepi : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ V p.1 ≤ (p.2 : EReal)}) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ioc a b ∧ V p.1 ≤ (p.2 : EReal)} := by
  rcases le_or_gt b a with hba | hab
  · have hemp : {p : ℝ × ℝ | p.1 ∈ Set.Ioc a b ∧ V p.1 ≤ (p.2 : EReal)} = ∅ := by
      ext ⟨x, r⟩; simp [Ioc_eq_empty (not_lt.mpr hba)]
    rw [hemp]; exact convex_empty
  · refine convex_epigraph_of_monotoneOn_of_inter_Iio (convex_Ioc a b) ⟨hab, le_rfl⟩
      Ioc_subset_Iic_self hmono ?_
    rwa [show Set.Ioc a b ∩ Set.Iio b = Set.Ioo a b by ext t; simp; grind]

private lemma convex_hypograph_iff_neg_refl {V : ℝ → EReal} {S T : Set ℝ}
    (hST : ∀ x : ℝ, -x ∈ T ↔ x ∈ S) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ S ∧ (p.2 : EReal) ≤ V p.1} ↔
      Convex ℝ {p : ℝ × ℝ | p.1 ∈ T ∧ (-V (-p.1)) ≤ (p.2 : EReal)} := by
  let L : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := -LinearMap.id
  have hpre : {p : ℝ × ℝ | p.1 ∈ S ∧ (p.2 : EReal) ≤ V p.1} =
      L ⁻¹' {p : ℝ × ℝ | p.1 ∈ T ∧ (-V (-p.1)) ≤ (p.2 : EReal)} := by
    ext ⟨x, r⟩; simp only [L, LinearMap.neg_apply, LinearMap.id_coe, id_eq, Prod.fst_neg,
      Prod.snd_neg, mem_preimage, mem_ofPred_eq, hST x, neg_neg, EReal.coe_neg]
    exact and_congr_right fun _ ↦ EReal.neg_le_neg_iff.symm
  have himg : {p : ℝ × ℝ | p.1 ∈ T ∧ (-V (-p.1)) ≤ (p.2 : EReal)} =
      L ⁻¹' {p : ℝ × ℝ | p.1 ∈ S ∧ (p.2 : EReal) ≤ V p.1} := by
    ext ⟨x, r⟩; simp only [L, LinearMap.neg_apply, LinearMap.id_coe, id_eq, Prod.fst_neg,
      Prod.snd_neg, mem_preimage, mem_ofPred_eq, EReal.coe_neg]
    rw [show (-x ∈ S ↔ x ∈ T) by simpa only [neg_neg] using (hST (-x)).symm]
    exact and_congr_right fun _ ↦ EReal.neg_le
  exact ⟨fun h ↦ himg ▸ h.linear_preimage L, fun h ↦ hpre ▸ h.linear_preimage L⟩

/-- Extended-real monotone left-endpoint hypograph concavity extension on `Set.Ici a`. -/
theorem convex_hypograph_Ici_of_monotoneOn_of_convex_hypograph_Ioi {V : ℝ → EReal} {a : ℝ}
    (hmono : MonotoneOn V (Set.Ici a))
    (hhyp : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ioi a ∧ (p.2 : EReal) ≤ V p.1}) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ici a ∧ (p.2 : EReal) ≤ V p.1} :=
  (convex_hypograph_iff_neg_refl (V := V) (S := Set.Ici a) (T := Set.Iic (-a))
    (fun _ ↦ by simp only [Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff])).mpr
      (convex_epigraph_Iic_of_monotoneOn_of_convex_epigraph_Iio (fun _ hx _ hy hxy ↦
        EReal.neg_le_neg_iff.mpr (hmono (le_neg.mp hy) (le_neg.mp hx) (neg_le_neg hxy)))
        ((convex_hypograph_iff_neg_refl (V := V) (S := Set.Ioi a) (T := Set.Iio (-a))
          (fun _ ↦ by simp only [Set.mem_Iio, Set.mem_Ioi, neg_lt_neg_iff])).mp hhyp))

/-- Extended-real monotone left-endpoint hypograph concavity extension on `Set.Ico a b`. -/
theorem convex_hypograph_Ico_of_monotoneOn_of_convex_hypograph_Ioo {V : ℝ → EReal} {a b : ℝ}
    (hmono : MonotoneOn V (Set.Ico a b))
    (hhyp : Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ioo a b ∧ (p.2 : EReal) ≤ V p.1}) :
    Convex ℝ {p : ℝ × ℝ | p.1 ∈ Set.Ico a b ∧ (p.2 : EReal) ≤ V p.1} :=
  (convex_hypograph_iff_neg_refl (V := V) (S := Set.Ico a b) (T := Set.Ioc (-b) (-a))
    (fun _ ↦ by
      simp only [Set.mem_Ioc, Set.mem_Ico, neg_lt_neg_iff, neg_le_neg_iff]; exact and_comm)).mpr
      (convex_epigraph_Ioc_of_monotoneOn_of_convex_epigraph_Ioo
        (fun _ hx _ hy hxy ↦ EReal.neg_le_neg_iff.mpr (hmono ⟨le_neg.mp hy.2, neg_lt.mp hy.1⟩
          ⟨le_neg.mp hx.2, neg_lt.mp hx.1⟩ (neg_le_neg hxy)))
        ((convex_hypograph_iff_neg_refl (V := V) (S := Set.Ioo a b) (T := Set.Ioo (-b) (-a))
          (fun _ ↦ by simp only [Set.mem_Ioo, neg_lt_neg_iff]; exact and_comm)).mp hhyp))

/-- Monotone right-endpoint convexity extension on `Set.Iic b`. -/
theorem convexOn_Iic_of_monotoneOn_of_convexOn_Iio {V : ℝ → ℝ} {b : ℝ}
    (hmono : MonotoneOn V (Set.Iic b)) (hconv : ConvexOn ℝ (Set.Iio b) V) :
    ConvexOn ℝ (Set.Iic b) V := by
  rw [convexOn_iff_convex_epigraph] at hconv ⊢; simpa only [EReal.coe_le_coe_iff] using
    convex_epigraph_Iic_of_monotoneOn_of_convex_epigraph_Iio (V := fun x ↦ (V x : EReal))
      (fun _ hx _ hy hxy ↦ EReal.coe_le_coe_iff.mpr (hmono hx hy hxy))
      (by simpa only [EReal.coe_le_coe_iff] using hconv)

/-- Monotone right-endpoint convexity extension on `Set.Ioc a b`. -/
theorem convexOn_Ioc_of_monotoneOn_of_convexOn_Ioo {V : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn V (Set.Ioc a b)) (hconv : ConvexOn ℝ (Set.Ioo a b) V) :
    ConvexOn ℝ (Set.Ioc a b) V := by
  rw [convexOn_iff_convex_epigraph] at hconv ⊢; simpa only [EReal.coe_le_coe_iff] using
    convex_epigraph_Ioc_of_monotoneOn_of_convex_epigraph_Ioo (V := fun x ↦ (V x : EReal))
      (fun _ hx _ hy hxy ↦ EReal.coe_le_coe_iff.mpr (hmono hx hy hxy))
      (by simpa only [EReal.coe_le_coe_iff] using hconv)

/-- Monotone left-endpoint concavity extension on `Set.Ici a`. -/
theorem concaveOn_Ici_of_monotoneOn_of_concaveOn_Ioi {V : ℝ → ℝ} {a : ℝ}
    (hmono : MonotoneOn V (Set.Ici a)) (hconc : ConcaveOn ℝ (Set.Ioi a) V) :
    ConcaveOn ℝ (Set.Ici a) V := by
  rw [concaveOn_iff_convex_hypograph] at hconc ⊢; simpa only [EReal.coe_le_coe_iff] using
    convex_hypograph_Ici_of_monotoneOn_of_convex_hypograph_Ioi (V := fun x ↦ (V x : EReal))
      (fun _ hx _ hy hxy ↦ EReal.coe_le_coe_iff.mpr (hmono hx hy hxy))
      (by simpa only [EReal.coe_le_coe_iff] using hconc)

/-- Monotone left-endpoint concavity extension on `Set.Ico a b`. -/
theorem concaveOn_Ico_of_monotoneOn_of_concaveOn_Ioo {V : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn V (Set.Ico a b)) (hconc : ConcaveOn ℝ (Set.Ioo a b) V) :
    ConcaveOn ℝ (Set.Ico a b) V := by
  rw [concaveOn_iff_convex_hypograph] at hconc ⊢; simpa only [EReal.coe_le_coe_iff] using
    convex_hypograph_Ico_of_monotoneOn_of_convex_hypograph_Ioo (V := fun x ↦ (V x : EReal))
      (fun _ hx _ hy hxy ↦ EReal.coe_le_coe_iff.mpr (hmono hx hy hxy))
      (by simpa only [EReal.coe_le_coe_iff] using hconc)

end Convex

/-! ### 4. Splitting and Gluing of Local Absolute Continuity -/

namespace MeasureTheory

private lemma absolutelyContinuousOnInterval_Icc_right_of_BV {E : Type*} [PseudoMetricSpace E]
    {V : ℝ → E} {a c : ℝ} (hac : a < c) (hBV : BoundedVariationOn V (Set.Icc a c))
    (hAC : ∀ t ∈ Set.Ioo a c, AbsolutelyContinuousOnInterval V a t)
    (hc_cont : ContinuousWithinAt V (Set.Iic c) c) :
    AbsolutelyContinuousOnInterval V a c := by
  let t : ℕ → ℝ := fun n ↦ c - (c - a) / ((n : ℝ) + 2)
  have ht_mem : ∀ n : ℕ, t n ∈ Set.Ioo a c := fun n ↦
    ⟨by have hdiv_lt : (c - a) / ((n : ℝ) + 2) < c - a := by
          rw [div_lt_iff₀ (by positivity)]; nlinarith [sub_pos.mpr hac, Nat.cast_nonneg (α := ℝ) n]
        dsimp [t]; linarith,
     by dsimp [t]; linarith [show (0 : ℝ) < (c - a) / ((n : ℝ) + 2) by positivity]⟩
  have ht_tend : Tendsto t atTop (𝓝 c) := by
    have h0 : Tendsto (fun n : ℕ ↦ (c - a) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [t] using tendsto_const_nhds.sub h0
  let m : ℝ → ℝ≥0∞ := TauCeti.metricDerivative V
  let fseq : ℕ → ℝ → ℝ≥0∞ := fun n r ↦ (Set.Ioc a (t n)).indicator m r
  have hf_meas : ∀ n : ℕ, AEMeasurable (fseq n) (volume.restrict (Set.Ioc a c)) := fun n ↦ by
    rw [aemeasurable_indicator_iff measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right (ht_mem n).2.le)]
    simpa only [uIoc_of_le (ht_mem n).1.le] using
      (hAC (t n) (ht_mem n)).aemeasurable_metricDerivative
  have hf_mono : Monotone fseq := fun m₁ n₁ hmn r ↦
    Set.indicator_le_indicator_of_subset (Ioc_subset_Ioc_right (by
      dsimp [t]; have : (m₁ : ℝ) + 2 ≤ (n₁ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
      gcongr)) zero_le r
  have hf_sup : (⨆ n : ℕ, fseq n) =ᵐ[volume.restrict (Set.Ioc a c)] m := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
    obtain ⟨n, hn⟩ := (ht_tend.eventually (lt_mem_nhds hr.2)).exists
    rw [iSup_apply]; refine le_antisymm (iSup_le fun k ↦ Set.indicator_le_self _ m r) ?_
    exact (le_iSup (fun k ↦ fseq k r) n).trans'
      (le_of_eq (Set.indicator_of_mem (⟨hr.1, hn.le⟩ : r ∈ Set.Ioc a (t n)) m).symm)
  have hint_sup : ∫⁻ r in Set.Ioc a c, m r = ⨆ n : ℕ, ∫⁻ r in Set.Ioc a (t n), m r := by
    have hiSup : (fun r ↦ ⨆ n : ℕ, fseq n r) = ⨆ n : ℕ, fseq n := by ext r; simp
    rw [← lintegral_congr_ae hf_sup, ← hiSup,
      lintegral_iSup' hf_meas (ae_of_all _ fun _ _ _ h ↦ hf_mono h _)]
    exact iSup_congr fun n ↦ by rw [lintegral_indicator measurableSet_Ioc,
      Measure.restrict_restrict_of_subset (Ioc_subset_Ioc_right (ht_mem n).2.le)]
  have hint_fin : ∫⁻ r in Set.Ioc a c, m r ≠ ∞ := ((by
    rw [hint_sup]; refine iSup_le fun n ↦ ?_
    have hvar := (hAC (t n) (ht_mem n)).eVariationOn_eq_lintegral_metricDerivative
    rw [uIoc_of_le (ht_mem n).1.le, uIcc_of_le (ht_mem n).1.le] at hvar
    exact hvar ▸ eVariationOn.mono V (Icc_subset_Icc_right (ht_mem n).2.le) :
      ∫⁻ r in Set.Ioc a c, m r ≤ eVariationOn V (Set.Icc a c)).trans_lt hBV.lt_top).ne
  have hstep_lt : ∀ ⦃s u : ℝ⦄, a ≤ s → s < u → u < c →
      edist (V s) (V u) ≤ ∫⁻ r in Set.Ioc s u, m r := fun {s u} hs hsu hu ↦ by
    obtain ⟨k, hk⟩ := (ht_tend.eventually (lt_mem_nhds hu)).exists
    have hmem : ∀ {w : ℝ}, a ≤ w → w ≤ u → w ∈ uIcc a (t k) := fun hw1 hw2 ↦ by
      rw [uIcc_of_le (ht_mem k).1.le]; exact ⟨hw1, hw2.trans hk.le⟩
    simpa only [uIoc_of_le hsu.le] using (hAC (t k) (ht_mem k)).edist_le_lintegral_metricDerivative
      (hmem hs hsu.le) (hmem (hs.trans hsu.le) le_rfl)
  have hstep : ∀ ⦃s u : ℝ⦄, s ∈ uIcc a c → u ∈ uIcc a c → s ≤ u →
      edist (V s) (V u) ≤ ∫⁻ r in Set.Ioc s u, m r := fun s u hs hu hsu ↦ by
    rw [uIcc_of_le hac.le] at hs hu; rcases eq_or_lt_of_le hsu with rfl | hsu_lt; · simp
    rcases lt_or_eq_of_le hu.2 with hu_lt | rfl; · exact hstep_lt hs.1 hsu_lt hu_lt
    have hlim_rhs : Tendsto (fun y ↦ (∫⁻ r in Set.Ioc s u, m r) + edist (V y) (V u))
        (𝓝[Set.Iio u] u) (𝓝 (∫⁻ r in Set.Ioc s u, m r)) := by
      simpa using tendsto_const_nhds.add
        (tendsto_iff_edist_tendsto_0.mp (hc_cont.mono Iio_subset_Iic_self))
    refine ge_of_tendsto hlim_rhs ?_; filter_upwards [Ioo_mem_nhdsLT hsu_lt] with y hy
    exact (edist_triangle (V s) (V y) (V u)).trans (add_le_add
      ((hstep_lt hs.1 hy.1 hy.2).trans (lintegral_mono_set (Ioc_subset_Ioc_right hy.2.le))) le_rfl)
  refine TauCeti.absolutelyContinuousOnInterval_of_edist_le_lintegral
    (by simpa [uIoc_of_le hac.le] using hint_fin) fun s hs u hu ↦
    (le_total s u).elim (fun hsu ↦ by simpa only [uIoc_of_le hsu] using hstep hs hu hsu)
      fun hus ↦ by rw [edist_comm, uIoc_comm, uIoc_of_le hus]; exact hstep hu hs hus

private lemma absolutelyContinuousOnInterval_comp_neg {E : Type*} [PseudoMetricSpace E]
    {V : ℝ → E} {a b : ℝ} (hab : a ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ V (-t)) (-b) (-a) →
      AbsolutelyContinuousOnInterval V a b := by
  rw [absolutelyContinuousOnInterval_iff, absolutelyContinuousOnInterval_iff]
  intro h ε hε; obtain ⟨δ, hδ, hδ_prop⟩ := h ε hε; refine ⟨δ, hδ, fun E hE hlen ↦ ?_⟩
  let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i ↦ (-(E.2 i).1, -(E.2 i).2))
  have hE' : E' ∈ AbsolutelyContinuousOnInterval.disjWithin (-b) (-a) := by
    refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_⟩
    · have hm := hE.1 i hi; rw [uIcc_of_le hab] at hm; rw [uIcc_of_le (neg_le_neg hab)]
      exact ⟨⟨neg_le_neg hm.1.2, neg_le_neg hm.1.1⟩, ⟨neg_le_neg hm.2.2, neg_le_neg hm.2.1⟩⟩
    · have hd := hE.2 hi hj hij; rw [Function.onFun, Set.disjoint_left] at hd ⊢
      intro z hz₁ hz₂; simp only [E', uIoc, mem_Ioc, min_neg_neg, max_neg_neg] at hz₁ hz₂
      obtain ⟨w, hw1, hw2⟩ := exists_between ((max_le (le_neg.mp hz₁.2) (le_neg.mp hz₂.2)).trans_lt
        (lt_min (neg_lt.mp hz₁.1) (neg_lt.mp hz₂.1)))
      exact hd (by simp only [uIoc, mem_Ioc]; exact ⟨(le_max_left _ _).trans_lt hw1,
        hw2.le.trans (min_le_left _ _)⟩) (by
          simp only [uIoc, mem_Ioc]
          exact ⟨(le_max_right _ _).trans_lt hw1, hw2.le.trans (min_le_right _ _)⟩)
  simpa [E', neg_neg] using hδ_prop E' hE'
    (by simpa [E', Real.dist_eq, neg_sub_neg, abs_sub_comm] using hlen)

/-- **Splitting and gluing of local absolute continuity**: if `I : Set ℝ` is convex, `c ∈ I`,
`V : ℝ → E` is locally absolutely continuous on both `I ∩ Set.Iio c` and `I ∩ Set.Ioi c`,
continuous at `c`, and has locally bounded variation on `I`, then `V` is locally absolutely
continuous on `I`. -/
theorem locallyAbsolutelyContinuousOn_of_split {E : Type*} [PseudoMetricSpace E]
    {I : Set ℝ} (hI_conv : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {V : ℝ → E}
    (hL : LocallyAbsolutelyContinuousOn V (I ∩ Set.Iio c))
    (hR : LocallyAbsolutelyContinuousOn V (I ∩ Set.Ioi c))
    (hc_cont : ContinuousAt V c) (hBV : LocallyBoundedVariationOn V I) :
    LocallyAbsolutelyContinuousOn V I := by
  have hAC_left : ∀ a ∈ I, a ≤ c → AbsolutelyContinuousOnInterval V a c := fun a ha hac ↦
    hac.eq_or_lt.elim (fun h ↦ h ▸ AbsolutelyContinuousOnInterval.refl V a) fun hac_lt ↦
      absolutelyContinuousOnInterval_Icc_right_of_BV hac_lt
        (by simpa [inter_eq_right.mpr (hI_conv.ordConnected.out ha hc)] using hBV a c ha hc)
        (fun t ht ↦ (locallyAbsolutelyContinuousOn_iff.mp hL) ht.1.le fun x hx ↦
          ⟨hI_conv.ordConnected.out ha hc ⟨hx.1, hx.2.trans ht.2.le⟩, hx.2.trans_lt ht.2⟩)
        hc_cont.continuousWithinAt
  have hAC_right : ∀ b ∈ I, c ≤ b → AbsolutelyContinuousOnInterval V c b := fun b hb hcb ↦ by
    rcases hcb.eq_or_lt with rfl | hcb_lt; · exact AbsolutelyContinuousOnInterval.refl V c
    let W : ℝ → E := fun t ↦ V (-t)
    have himg : (Neg.neg : ℝ → ℝ) '' Set.Icc (-b) (-c) = Set.Icc c b := by
      ext x; exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ⟨le_neg.mp hy.2, neg_le.mp hy.1⟩,
        fun hx ↦ ⟨-x, ⟨neg_le_neg hx.2, neg_le_neg hx.1⟩, neg_neg x⟩⟩
    have hBV_W : BoundedVariationOn W (Set.Icc (-b) (-c)) := by
      have hvar : eVariationOn W (Set.Icc (-b) (-c)) = eVariationOn V (Set.Icc c b) := by
        simpa [W, Function.comp_def, himg] using eVariationOn.comp_eq_of_antitoneOn V Neg.neg
          (t := Set.Icc (-b) (-c)) fun _ _ _ _ h ↦ neg_le_neg h
      have hBV_cb : BoundedVariationOn V (Set.Icc c b) := by
        simpa [inter_eq_right.mpr (hI_conv.ordConnected.out hc hb)] using hBV c b hc hb
      rwa [BoundedVariationOn, hvar]
    have hAC_W : ∀ t ∈ Set.Ioo (-b) (-c), AbsolutelyContinuousOnInterval W (-b) t := fun t ht ↦
      absolutelyContinuousOnInterval_comp_neg (V := W) (a := -b) (b := t) (by linarith [ht.1])
        (by simpa [W, neg_neg] using ((locallyAbsolutelyContinuousOn_iff.mp hR)
          (neg_lt.mp ht.1).le fun x hx ↦ ⟨hI_conv.ordConnected.out hc hb
            ⟨(lt_neg.mp ht.2).le.trans hx.1, hx.2⟩, (lt_neg.mp ht.2).trans_le hx.1⟩ :
              AbsolutelyContinuousOnInterval V (-t) b))
    exact absolutelyContinuousOnInterval_comp_neg hcb_lt.le
      (absolutelyContinuousOnInterval_Icc_right_of_BV (neg_lt_neg hcb_lt) hBV_W hAC_W
        (((show ContinuousAt V (-(-c)) by simpa using hc_cont).comp
          continuous_neg.continuousAt).continuousWithinAt))
  rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
  have ha : a ∈ I := hsub (left_mem_Icc.mpr hab); have hb : b ∈ I := hsub (right_mem_Icc.mpr hab)
  rcases le_total b c with hbc | hcb
  · exact (hAC_left a ha (hab.trans hbc)).mono
      (by rw [uIcc_of_le hab, uIcc_of_le (hab.trans hbc)]; exact Icc_subset_Icc_right hbc)
  rcases le_total c a with hca | hac
  · exact (hAC_right b hb (hca.trans hab)).mono
      (by rw [uIcc_of_le hab, uIcc_of_le (hca.trans hab)]; exact Icc_subset_Icc_left hca)
  exact (hAC_left a ha hac).trans (hAC_right b hb hcb)

/-- Equivalence form of `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_of_split` on an open
convex set `I : Set ℝ`. -/
theorem locallyAbsolutelyContinuousOn_iff_split_and_locallyBoundedVariationOn {I : Set ℝ}
    (hI_open : IsOpen I) (hI_conv : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {V : ℝ → ℝ} :
    LocallyAbsolutelyContinuousOn V I ↔
      LocallyAbsolutelyContinuousOn V (I ∩ Set.Iio c) ∧
        LocallyAbsolutelyContinuousOn V (I ∩ Set.Ioi c) ∧
        ContinuousAt V c ∧ LocallyBoundedVariationOn V I := by
  refine ⟨fun hV ↦ ⟨hV.mono inter_subset_left, hV.mono inter_subset_left,
    (hV.continuousOn hI_open c hc).continuousAt (hI_open.mem_nhds hc), fun a b ha hb ↦ ?_⟩,
    fun ⟨hL, hR, hc_cont, hBV⟩ ↦
      locallyAbsolutelyContinuousOn_of_split hI_conv hc hL hR hc_cont hBV⟩
  rcases lt_or_ge b a with hba | hab; · simp [BoundedVariationOn, Set.Icc_eq_empty (not_le.mpr hba)]
  rw [inter_eq_right.mpr (hI_conv.ordConnected.out ha hb), ← uIcc_of_le hab]
  exact ((locallyAbsolutelyContinuousOn_iff.mp hV) hab
    (hI_conv.ordConnected.out ha hb)).boundedVariationOn

/-- Gluing `LocallyAbsolutelyContinuousOn` across two closed-at-`c` halves `I ∩ Set.Iic c` and
`I ∩ Set.Ici c` without needing bounded variation or continuity hypotheses. -/
theorem locallyAbsolutelyContinuousOn_of_split_Iic_Ici {E : Type*} [PseudoMetricSpace E]
    {I : Set ℝ} {c : ℝ} {V : ℝ → E}
    (hL : LocallyAbsolutelyContinuousOn V (I ∩ Set.Iic c))
    (hR : LocallyAbsolutelyContinuousOn V (I ∩ Set.Ici c)) :
    LocallyAbsolutelyContinuousOn V I := by
  rw [locallyAbsolutelyContinuousOn_iff] at hL hR ⊢; intro a b hab hsub
  rcases le_total b c with hbc | hcb; · exact hL hab fun x hx ↦ ⟨hsub hx, hx.2.trans hbc⟩
  rcases le_total c a with hca | hac; · exact hR hab fun x hx ↦ ⟨hsub hx, hca.trans hx.1⟩
  exact (hL hac fun x hx ↦ ⟨hsub ⟨hx.1, hx.2.trans hcb⟩, hx.2⟩).trans
    (hR hcb fun x hx ↦ ⟨hsub ⟨hac.trans hx.1, hx.2⟩, hx.1⟩)

/-- Splitting `LocallyAbsolutelyContinuousOn` at `c ∈ I` when `V : ℝ → ℝ` is monotone or antitone
on each side of `c` (so `LocallyBoundedVariationOn V I` holds automatically). -/
theorem locallyAbsolutelyContinuousOn_of_split_of_monotone_antitone {I : Set ℝ}
    (hI_conv : Convex ℝ I) {c : ℝ} (hc : c ∈ I) {V : ℝ → ℝ}
    (hL : LocallyAbsolutelyContinuousOn V (I ∩ Set.Iio c))
    (hR : LocallyAbsolutelyContinuousOn V (I ∩ Set.Ioi c)) (hc_cont : ContinuousAt V c)
    (hmono_L : MonotoneOn V (I ∩ Set.Iic c) ∨ AntitoneOn V (I ∩ Set.Iic c))
    (hmono_R : MonotoneOn V (I ∩ Set.Ici c) ∨ AntitoneOn V (I ∩ Set.Ici c)) :
    LocallyAbsolutelyContinuousOn V I := by
  have hBV_half : ∀ {S : Set ℝ}, MonotoneOn V S ∨ AntitoneOn V S →
      LocallyBoundedVariationOn V S := by
    rintro S (hM | hA); · exact hM.locallyBoundedVariationOn
    intro a b ha hb
    have hvar : eVariationOn (fun x ↦ -V x) (S ∩ Set.Icc a b) = eVariationOn V (S ∩ Set.Icc a b) :=
      by simp only [eVariationOn, edist_neg_neg]
    simpa only [BoundedVariationOn, hvar] using hA.neg.locallyBoundedVariationOn a b ha hb
  have hBV_L := hBV_half hmono_L; have hBV_R := hBV_half hmono_R
  have hBV : LocallyBoundedVariationOn V I := fun a b ha hb ↦ by
    rcases lt_or_ge b a with hba | hab
    · simp [BoundedVariationOn, Set.Icc_eq_empty (not_le.mpr hba)]
    rcases le_total b c with hbc | hcb
    · rw [show I ∩ Set.Icc a b = (I ∩ Set.Iic c) ∩ Set.Icc a b by ext x; simp; grind]
      exact hBV_L a b ⟨ha, hab.trans hbc⟩ ⟨hb, hbc⟩
    rcases le_total c a with hca | hac
    · rw [show I ∩ Set.Icc a b = (I ∩ Set.Ici c) ∩ Set.Icc a b by ext x; simp; grind]
      exact hBV_R a b ⟨ha, hca⟩ ⟨hb, hca.trans hab⟩
    rw [BoundedVariationOn, ← eVariationOn.Icc_add_Icc V hac hcb hc]
    exact ENNReal.add_ne_top.mpr ⟨by
      rw [show I ∩ Set.Icc a c = (I ∩ Set.Iic c) ∩ Set.Icc a c by ext x; simp; grind]
      exact hBV_L a c ⟨ha, hac⟩ ⟨hc, le_rfl⟩, by
      rw [show I ∩ Set.Icc c b = (I ∩ Set.Ici c) ∩ Set.Icc c b by ext x; simp; grind]
      exact hBV_R c b ⟨hc, le_rfl⟩ ⟨hb, hcb⟩⟩
  exact locallyAbsolutelyContinuousOn_of_split hI_conv hc hL hR hc_cont hBV

end MeasureTheory

/-! ### 5. Examples and Sharpness Counterexamples -/

namespace Convex

private lemma convexOn_abs_univ : ConvexOn ℝ Set.univ (abs : ℝ → ℝ) :=
  (convexOn_norm convex_univ).congr fun x _ ↦ Real.norm_eq_abs x

/-- Roberts–Varberg integral representation for `abs : ℝ → ℝ`: `abs` is convex and locally
absolutely continuous on `ℝ`, with monotone right derivative. -/
private theorem abs_integralRep_witness :
    ConvexOn ℝ Set.univ (abs : ℝ → ℝ) ∧ LocallyAbsolutelyContinuousOn (abs : ℝ → ℝ) Set.univ ∧
      MonotoneOn (fun t : ℝ ↦ derivWithin (abs : ℝ → ℝ) (Set.Ioi t) t) Set.univ ∧
      ∀ x y : ℝ, |y| - |x| = ∫ t in x..y, derivWithin (abs : ℝ → ℝ) (Set.Ioi t) t :=
  ⟨convexOn_abs_univ, ConvexOn.locallyAbsolutelyContinuousOn convexOn_abs_univ isOpen_univ,
    by simpa only [interior_univ] using convexOn_abs_univ.monotoneOn_rightDeriv,
    fun x y ↦ ConvexOn.sub_eq_intervalIntegral_rightDeriv convexOn_abs_univ isOpen_univ
      (mem_univ x) (mem_univ y)⟩

/-- Roberts–Varberg integral representation for `-abs`: `-abs` is concave and locally absolutely
continuous on `ℝ`, with antitone right derivative. -/
private theorem neg_abs_integralRep_witness :
    ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -|x|) ∧
      LocallyAbsolutelyContinuousOn (fun x : ℝ ↦ -|x|) Set.univ ∧
      AntitoneOn (fun t : ℝ ↦ derivWithin (fun s : ℝ ↦ -|s|) (Set.Ioi t) t) Set.univ ∧
      ∀ x y : ℝ, -|y| - (-|x|) =
        ∫ t in x..y, derivWithin (fun s : ℝ ↦ -|s|) (Set.Ioi t) t := by
  have hconc : ConcaveOn ℝ Set.univ (fun x : ℝ ↦ -|x|) := convexOn_abs_univ.neg
  refine ⟨hconc, ConcaveOn.locallyAbsolutelyContinuousOn hconc isOpen_univ, ?_,
    fun x y ↦ ConcaveOn.sub_eq_intervalIntegral_rightDeriv hconc isOpen_univ (mem_univ x)
      (mem_univ y)⟩
  have hmono := by simpa only [interior_univ] using convexOn_abs_univ.monotoneOn_rightDeriv
  intro x hx y hy hxy; have hle := hmono hx hy hxy; dsimp only at hle ⊢
  rwa [show (fun s : ℝ ↦ -|s|) = -abs from rfl, derivWithin.neg, derivWithin.neg, neg_le_neg_iff]

/-- Endpoint-jump sharpness witness: `V(x) = if x = 0 then -1 else 0` is convex on `(0, 1)` with
limits `0` at both endpoints, yet fails `ConvexOn ℝ (Set.Icc 0 1) V`. -/
theorem not_convexOn_Icc_discontinuous_endpoint :
    let V : ℝ → ℝ := fun x ↦ if x = 0 then -1 else 0
    ConvexOn ℝ (Set.Ioo 0 1) V ∧ Tendsto V (𝓝[>] 0) (𝓝 0) ∧
      Tendsto V (𝓝[<] 1) (𝓝 0) ∧ ¬ ConvexOn ℝ (Set.Icc 0 1) V := by
  intro V
  have hIoo : ConvexOn ℝ (Set.Ioo 0 1) V :=
    (convexOn_const (0 : ℝ) (convex_Ioo 0 1)).congr fun x hx ↦ by simp [V, hx.1.ne']
  have hL : Tendsto V (𝓝[>] 0) (𝓝 0) := tendsto_const_nhds.congr'
    (by filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); simp [V, hx.ne'])
  have hR : Tendsto V (𝓝[<] 1) (𝓝 0) := tendsto_const_nhds.congr'
    (by filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx; simp [V, hx.1.ne'])
  refine ⟨hIoo, hL, hR, fun hIcc ↦ ?_⟩
  obtain ⟨La, hLa_tend, _⟩ := ((convexOn_Icc_iff_of_convexOn_Ioo zero_lt_one hIoo).mp hIcc).1
  have hLa0 : La = 0 := tendsto_nhds_unique hLa_tend hL; have hV0 : V 0 = -1 := by simp [V];
  linarith

end Convex

namespace MeasureTheory

/-- Sharpness witness for `PaperLib.MeasureTheory.locallyAbsolutelyContinuousOn_of_split`: the
continuous oscillating function `V(x) = if x = 0 then 0 else x * Real.cos (Real.pi / x)` is locally
absolutely continuous on both `Set.Iio 0` and `Set.Ioi 0` and continuous at `0`, yet has infinite
variation on `Set.Icc 0 1` and fails `LocallyAbsolutelyContinuousOn V Set.univ`. -/
theorem oscillating_split_not_locallyAbsolutelyContinuousOn :
    let V : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x * Real.cos (Real.pi / x)
    LocallyAbsolutelyContinuousOn V (Set.Iio 0) ∧ LocallyAbsolutelyContinuousOn V (Set.Ioi 0) ∧
      ContinuousAt V 0 ∧ ¬ LocallyAbsolutelyContinuousOn V Set.univ := by
  intro V
  have hAC_open : ∀ {U : Set ℝ}, (∀ x ∈ U, x ≠ 0) → LocallyAbsolutelyContinuousOn V U := by
    intro U hU; rw [locallyAbsolutelyContinuousOn_iff]; intro a b hab hsub
    have hcd : ContDiffOn ℝ 1 (fun x : ℝ ↦ x * Real.cos (Real.pi / x)) (Set.uIcc a b) := by
      rw [uIcc_of_le hab]; exact (contDiffOn_id : ContDiffOn ℝ 1 id _).mul
        (Real.contDiff_cos.comp_contDiffOn (contDiffOn_const.div
          (contDiffOn_id : ContDiffOn ℝ 1 id _) fun x hx ↦ hU x (hsub hx)))
    exact hcd.absolutelyContinuousOnInterval.congr fun x hx ↦ by
      rw [uIcc_of_le hab] at hx; simp [V, hU x (hsub hx)]
  refine ⟨hAC_open (fun _ hx ↦ hx.ne), hAC_open (fun _ hx ↦ hx.ne'), ?_, fun hAC_univ ↦ ?_⟩
  · rw [ContinuousAt, show V 0 = 0 by simp [V]]
    refine squeeze_zero_norm (fun x ↦ ?_)
      (by simpa using (continuous_abs.continuousAt (x := (0 : ℝ))).tendsto)
    by_cases hx : x = 0; · simp [V, hx]
    simp only [V, hx, ↓reduceIte, Real.norm_eq_abs, abs_mul]
    exact (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg x)).trans_eq (mul_one _)
  · have hBV : BoundedVariationOn V (Set.Icc 0 1) := by
      simpa [uIcc_of_le zero_le_one] using ((locallyAbsolutelyContinuousOn_iff.mp hAC_univ)
        zero_le_one (subset_univ _)).boundedVariationOn
    have hharm : ∀ N : ℕ, (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) ≤
        (eVariationOn V (Set.Icc 0 1)).toReal := fun N ↦ by
      let u : ℕ → ℝ := fun i ↦ 1 / ((N + 1 - min i N : ℕ) : ℝ)
      have hu_mono : Monotone u := fun i j hij ↦ one_div_le_one_div_of_le
        (by exact_mod_cast (by omega : 0 < N + 1 - min j N))
        (by exact_mod_cast Nat.sub_le_sub_left (min_le_min hij le_rfl) (N + 1))
      have hu_mem : ∀ i : ℕ, u i ∈ Set.Icc (0 : ℝ) 1 := fun i ↦ ⟨by positivity,
        div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ N + 1 - min i N)) (by positivity)⟩
      have hV_inv : ∀ m : ℕ, 0 < m → V (1 / (m : ℝ)) = (-1 : ℝ) ^ m / (m : ℝ) := fun m hm ↦ by
        have hne : (1 / (m : ℝ)) ≠ 0 := one_div_ne_zero (Nat.cast_pos.mpr hm).ne'
        dsimp only [V]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, one_div, div_inv_eq_mul,
          mul_comm Real.pi (m : ℝ), Real.cos_nat_mul_pi]; ring
      have hsum_le : (∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)) ≤
          ∑ i ∈ Finset.range N, dist (V (u (i + 1))) (V (u i)) := by
        calc ∑ k ∈ Finset.range N, (1 : ℝ) / ((k : ℝ) + 1)
          _ = ∑ i ∈ Finset.range N, (1 : ℝ) / ((N - i : ℕ) : ℝ) := by
              rw [← Finset.sum_range_reflect (fun k ↦ (1 : ℝ) / ((k : ℝ) + 1)) N]
              refine Finset.sum_congr rfl fun i hi ↦ ?_
              have hi_lt : i < N := Finset.mem_range.mp hi
              rw [show ((N - 1 - i : ℕ) : ℝ) + 1 = ((N - i : ℕ) : ℝ) by
                exact_mod_cast show N - 1 - i + 1 = N - i by omega]
          _ ≤ ∑ i ∈ Finset.range N, dist (V (u (i + 1))) (V (u i)) :=
              Finset.sum_le_sum fun i hi ↦ by
                have hi_lt : i < N := Finset.mem_range.mp hi
                have hterm : V (u (i + 1)) - V (u i) = (-1 : ℝ) ^ (N - i) *
                    (1 / ((N - i : ℕ) : ℝ) + 1 / ((N + 1 - i : ℕ) : ℝ)) := by
                  have hV_i : V (u i) = (-1 : ℝ) ^ (N + 1 - i) / ((N + 1 - i : ℕ) : ℝ) := by
                    dsimp only [u]; rw [min_eq_left hi_lt.le]; exact hV_inv _ (by omega)
                  have hV_i1 : V (u (i + 1)) = (-1 : ℝ) ^ (N - i) / ((N - i : ℕ) : ℝ) := by
                    dsimp only [u]; rw [min_eq_left (Nat.succ_le_of_lt hi_lt),
                      show N + 1 - (i + 1) = N - i by omega]; exact hV_inv _ (by omega)
                  rw [hV_i1, hV_i, show N + 1 - i = (N - i) + 1 by omega, pow_succ]; ring
                rw [Real.dist_eq, hterm, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
                  abs_of_nonneg (by positivity)]
                linarith [show (0 : ℝ) ≤ 1 / ((N + 1 - i : ℕ) : ℝ) by positivity]
      have htoReal : (∑ i ∈ Finset.range N, dist (V (u (i + 1))) (V (u i))) =
          (∑ i ∈ Finset.range N, edist (V (u (i + 1))) (V (u i))).toReal := by
        rw [ENNReal.toReal_sum (fun _ _ ↦ edist_ne_top _ _)]
        exact Finset.sum_congr rfl fun i _ ↦ dist_edist _ _
      exact hsum_le.trans (htoReal ▸ ENNReal.toReal_mono hBV (eVariationOn.sum_le hu_mono hu_mem))
    obtain ⟨N, hN⟩ := (tendsto_atTop.mp Real.tendsto_sum_range_one_div_nat_succ_atTop
      ((eVariationOn V (Set.Icc 0 1)).toReal + 1)).exists
    linarith [hharm N]

end MeasureTheory

end PaperLib
