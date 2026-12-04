/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.EllipticPDE.RegularDomains
public import PaperLib.Analysis.PDE.SchauderLayerFoundation.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Analysis.EllipticPDE.C11BoundaryGeometry
import PaperLib.Analysis.PDE.SchauderLayerFoundation.HeatKernelBounds
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.Basic

/-!
# Half-Space Neumann Heat Kernel, Parabolic Schauder Bounds, and Maximum Principle

Analytic foundations for the reflected half-space Neumann heat kernel, parabolic Duhamel and
boundary Neumann heat potentials, and the classical parabolic Neumann maximum principle on bounded
`C^{2,α}` domains in `ℝⁿ`. All results are proved unconditionally under standard Lean axioms.

## Main results

* Reflected half-space Neumann heat kernel: `laplacian_neumannHalfSpaceHeatKernel`,
  `hasDerivAt_neumannHalfSpaceHeatKernel`, `neumannHalfSpaceHeatKernel_integral_upperHalfSpace`,
  `fderiv_neumannHalfSpaceHeatKernel_boundary_normal_eq_zero`.
* Parabolic Schauder & Duhamel estimates: `abs_volumeHeatDuhamel_le`,
  `norm_fderiv_volumeHeatDuhamel_le`, `abs_boundaryNeumannHeatPotential_le`.
* Parabolic Neumann maximum principle: `le_of_isClassicalParabolicNeumannSol`.

## References

* O. A. Ladyzhenskaya, V. A. Solonnikov, and N. N. Ural'tseva, *Linear and Quasi-linear Equations
  of Parabolic Type*, AMS, 1968.
* N. V. Krylov, *Lectures on Elliptic and Parabolic Equations in Hölder Spaces*, AMS, 1996.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996.
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

/-! ### 2. Half-Space Reflected Neumann Heat Kernel -/

section HalfSpaceNeumannKernel

variable {n : ℕ}

/-- Spatial Laplacian of the reflected half-space Neumann heat kernel. -/
theorem laplacian_neumannHalfSpaceHeatKernel (n : ℕ) (t : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun z ↦ neumannHalfSpaceHeatKernel n t z y) x =
      Laplacian.laplacian (FourierKernels.euclidHeatKernel n t) (x - y) +
        Laplacian.laplacian (FourierKernels.euclidHeatKernel n t) (x - reflectLast y) := by
  have hsplit : (fun z ↦ neumannHalfSpaceHeatKernel n t z y) =
      (fun z ↦ FourierKernels.euclidHeatKernel n t (z + (-y))) +
        fun z ↦ FourierKernels.euclidHeatKernel n t (z + (-reflectLast y)) := by
    ext z; rw [neumannHalfSpaceHeatKernel_def, Pi.add_apply, ← sub_eq_add_neg, ← sub_eq_add_neg]
  have h1 : ContDiffAt ℝ 2 (fun z ↦ FourierKernels.euclidHeatKernel n t (z + (-y))) x :=
    (FourierKernels.contDiff_euclidHeatKernel n t).contDiffAt.comp x
      (contDiffAt_id.add contDiffAt_const)
  have h2 : ContDiffAt ℝ 2
      (fun z ↦ FourierKernels.euclidHeatKernel n t (z + (-reflectLast y))) x :=
    (FourierKernels.contDiff_euclidHeatKernel n t).contDiffAt.comp x
      (contDiffAt_id.add contDiffAt_const)
  rw [hsplit, h1.laplacian_add h2,
    congrFun (TauCeti.laplacian_comp_add_right (FourierKernels.euclidHeatKernel n t) (-y)) x,
    congrFun (TauCeti.laplacian_comp_add_right
      (FourierKernels.euclidHeatKernel n t) (-reflectLast y)) x,
    ← sub_eq_add_neg, ← sub_eq_add_neg]

/-- Heat equation `(∂_t - Δ_x) G_N = 0` for the reflected half-space Neumann heat kernel (`t > 0`).
-/
theorem hasDerivAt_neumannHalfSpaceHeatKernel (n : ℕ) {t : ℝ} (ht : 0 < t)
    (x y : EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun s ↦ neumannHalfSpaceHeatKernel n s x y)
      (Laplacian.laplacian (fun z ↦ neumannHalfSpaceHeatKernel n t z y) x) t := by
  have hsum := (FourierKernels.hasDerivAt_euclidHeatKernel (d := n) ht (x - y)).add
    (FourierKernels.hasDerivAt_euclidHeatKernel (d := n) ht (x - reflectLast y))
  have hsum' : HasDerivAt (fun s ↦ neumannHalfSpaceHeatKernel n s x y)
      (Laplacian.laplacian (FourierKernels.euclidHeatKernel n t) (x - y) +
        Laplacian.laplacian (FourierKernels.euclidHeatKernel n t) (x - reflectLast y)) t :=
    hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
      dsimp only [Pi.add_apply]; exact neumannHalfSpaceHeatKernel_def n s x y)
  rwa [← laplacian_neumannHalfSpaceHeatKernel] at hsum'

/-- Unit mass of the reflected half-space Neumann heat kernel on
`MeasureTheory.euclideanUpperHalfSpace n` for `n ≥ 1` and `t > 0`. -/
theorem neumannHalfSpaceHeatKernel_integral_upperHalfSpace (n : ℕ) (hn : 0 < n) {t : ℝ}
    (ht : 0 < t) (y : EuclideanSpace ℝ (Fin n)) :
    ∫ x in MeasureTheory.euclideanUpperHalfSpace n, neumannHalfSpaceHeatKernel n t x y = 1 := by
  let Hpos : Set (EuclideanSpace ℝ (Fin n)) := MeasureTheory.euclideanUpperHalfSpace n
  let Hneg : Set (EuclideanSpace ℝ (Fin n)) := {x | MeasureTheory.verticalCoord x < 0}
  let H0 : Set (EuclideanSpace ℝ (Fin n)) := {x | MeasureTheory.verticalCoord x = 0}
  have hHpos_meas : MeasurableSet Hpos :=
    (MeasureTheory.isOpen_euclideanUpperHalfSpace n).measurableSet
  have hHneg_meas : MeasurableSet Hneg :=
    (isOpen_lt (MeasureTheory.continuous_verticalCoord n) continuous_const).measurableSet
  have hH0_vol : volume H0 = 0 := by
    let φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] ℝ :=
      { toFun := MeasureTheory.verticalCoord, map_add' := MeasureTheory.verticalCoord_add
        map_smul' := fun c x ↦ by simp [MeasureTheory.verticalCoord_apply_of_pos hn] }
    have hne : LinearMap.ker φ ≠ ⊤ := fun htop ↦ by
      have h1 : @MeasureTheory.euclideanSplitJoin n 0 1 ∈ LinearMap.ker φ := by rw [htop]; trivial
      have h2 : φ (@MeasureTheory.euclideanSplitJoin n 0 1) = 1 :=
        MeasureTheory.verticalCoord_euclideanSplitJoin hn 0 1
      rw [LinearMap.mem_ker.mp h1] at h2; norm_num at h2
    rw [show H0 = (LinearMap.ker φ : Set (EuclideanSpace ℝ (Fin n))) by
      ext x; simp [H0, LinearMap.mem_ker, φ]]
    exact Measure.addHaar_submodule volume _ hne
  have hdisj : Disjoint Hpos Hneg := Set.disjoint_left.mpr fun x hx1 hx2 ↦ by
    rw [MeasureTheory.mem_euclideanUpperHalfSpace] at hx1
    linarith [show MeasureTheory.verticalCoord x < 0 from hx2]
  have hunion_compl : (Hpos ∪ Hneg)ᶜ = H0 := by
    ext x; simp only [Hpos, Hneg, H0, Set.mem_compl_iff, Set.mem_union,
      MeasureTheory.mem_euclideanUpperHalfSpace, Set.mem_ofPred_eq, not_or, not_lt]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm h1 h2, fun h ↦ ⟨h.le, h.ge⟩⟩
  have hint_shift : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      FourierKernels.euclidHeatKernel n t (x - y)) volume :=
    (FourierKernels.integrable_euclidHeatKernel ht).comp_sub_right y
  have hint_refl : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      FourierKernels.euclidHeatKernel n t (x - reflectLast y)) volume :=
    (FourierKernels.integrable_euclidHeatKernel ht).comp_sub_right (reflectLast y)
  have hsum_split :
      (∫ x in Hpos, FourierKernels.euclidHeatKernel n t (x - y)) +
        (∫ x in Hneg, FourierKernels.euclidHeatKernel n t (x - y)) = 1 := by
    have hunion := setIntegral_union hdisj hHneg_meas
      hint_shift.integrableOn hint_shift.integrableOn
    have hcomp_zero : ∫ x in (Hpos ∪ Hneg)ᶜ, FourierKernels.euclidHeatKernel n t (x - y) = 0 := by
      rw [hunion_compl, Measure.restrict_eq_zero.mpr hH0_vol, integral_zero_measure]
    have hadd := integral_add_compl (hHpos_meas.union hHneg_meas) hint_shift
    have htot : ∫ x : EuclideanSpace ℝ (Fin n), FourierKernels.euclidHeatKernel n t (x - y) =
      1 := by
      rw [integral_sub_right_eq_self _ y, FourierKernels.euclidHeatKernel_integral_eq_one ht]
    linarith
  have hrefl_int :
      ∫ x in Hpos, FourierKernels.euclidHeatKernel n t (x - reflectLast y) =
        ∫ x in Hneg, FourierKernels.euclidHeatKernel n t (x - y) := by
    let R := reflectLastLIE n
    have hpre : R ⁻¹' Hneg = Hpos := by
      ext x; simp only [Set.mem_preimage, Hneg, Hpos, Set.mem_ofPred_eq,
        MeasureTheory.mem_euclideanUpperHalfSpace, R, reflectLastLIE_apply,
        verticalCoord_reflectLast]
      constructor <;> intro h <;> linarith
    have hpull := R.measurePreserving.setIntegral_preimage_emb R.toHomeomorph.measurableEmbedding
      (fun x ↦ FourierKernels.euclidHeatKernel n t (x - y)) Hneg
    rw [hpre] at hpull; rw [← hpull]
    refine setIntegral_congr_fun hHpos_meas fun x _ ↦ ?_
    have hnorm : ‖x - reflectLast y‖ = ‖R x - y‖ := by
      calc ‖x - reflectLast y‖ = ‖reflectLast (x - reflectLast y)‖ := (norm_reflectLast _).symm
        _ = ‖R x - y‖ := by rw [reflectLast_sub, reflectLast_reflectLast, reflectLastLIE_apply]
    simp only [FourierKernels.euclidHeatKernel_def, hnorm]
  simp_rw [neumannHalfSpaceHeatKernel_def]
  rw [integral_add hint_shift.integrableOn hint_refl.integrableOn, hrefl_int]
  exact hsum_split

/-- Homogeneous Neumann boundary derivative on `{verticalCoord x = 0}` for `n ≥ 1` and `t > 0`. -/
theorem fderiv_neumannHalfSpaceHeatKernel_boundary_normal_eq_zero (n : ℕ) (hn : 0 < n)
    {t : ℝ} (ht : 0 < t) {x : EuclideanSpace ℝ (Fin n)}
    (hx : MeasureTheory.verticalCoord x = 0) (y : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun z ↦ neumannHalfSpaceHeatKernel n t z y) x
      (@MeasureTheory.euclideanSplitJoin n 0 1) = 0 := by
  let e_n : EuclideanSpace ℝ (Fin n) := @MeasureTheory.euclideanSplitJoin n 0 1
  have h1 : HasFDerivAt (fun z ↦ FourierKernels.euclidHeatKernel n t (z - y))
      (fderiv ℝ (FourierKernels.euclidHeatKernel n t) (x - y)) x :=
    (((hasFDerivAt_euclidHeatKernel n ht (x - y)).comp x
      ((hasFDerivAt_id x).sub_const y)).congr_fderiv
      (by simp [fderiv_euclidHeatKernel n ht (x - y)])).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have h2 : HasFDerivAt (fun z ↦ FourierKernels.euclidHeatKernel n t (z - reflectLast y))
      (fderiv ℝ (FourierKernels.euclidHeatKernel n t) (x - reflectLast y)) x :=
    (((hasFDerivAt_euclidHeatKernel n ht (x - reflectLast y)).comp x
      ((hasFDerivAt_id x).sub_const (reflectLast y))).congr_fderiv
      (by simp [fderiv_euclidHeatKernel n ht (x - reflectLast y)])).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  have hsum : HasFDerivAt (fun z ↦ neumannHalfSpaceHeatKernel n t z y)
      (fderiv ℝ (FourierKernels.euclidHeatKernel n t) (x - y) +
        fderiv ℝ (FourierKernels.euclidHeatKernel n t) (x - reflectLast y)) x :=
    (h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ by
      simp [neumannHalfSpaceHeatKernel_def])
  rw [hsum.fderiv, add_apply, fderiv_euclidHeatKernel_apply n ht (x - y) e_n,
    fderiv_euclidHeatKernel_apply n ht (x - reflectLast y) e_n]
  have hrefl_x : reflectLast x = x := by
    ext i
    by_cases hi : i.1 + 1 = n
    · have hidx : i = ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩ :=
      Fin.ext (by change (i : ℕ) = n - 1; omega)
      have hxi : x i = 0 := by rw [hidx, ← MeasureTheory.verticalCoord_apply_of_pos hn x]; exact hx
      simp [hi, hxi]
    · simp [hi]
  have hnorm : ‖x - reflectLast y‖ = ‖x - y‖ := by
    calc ‖x - reflectLast y‖ = ‖reflectLast (x - reflectLast y)‖ := (norm_reflectLast _).symm
      _ = ‖x - y‖ := by rw [reflectLast_sub, reflectLast_reflectLast, hrefl_x]
  have hker_eq : FourierKernels.euclidHeatKernel n t (x - reflectLast y) =
      FourierKernels.euclidHeatKernel n t (x - y) := by
    simp only [FourierKernels.euclidHeatKernel_def, hnorm]
  have hinn_en : ∀ w : EuclideanSpace ℝ (Fin n),
      ⟪w, e_n⟫_ℝ = MeasureTheory.verticalCoord w := fun w ↦ by
    rw [PiLp.inner_apply, MeasureTheory.verticalCoord_apply_of_pos hn]
    have he_apply : ∀ i : Fin n, e_n i = if i.1 < n - 1 then 0 else 1 := fun i ↦ by
      simp [e_n, MeasureTheory.euclideanSplitJoin_apply]
    let last : Fin n := ⟨n - 1, Nat.sub_lt hn zero_lt_one⟩
    rw [Finset.sum_eq_single last]
    · rw [he_apply last]; simp [last]
    · intro i _ hi; have hne : i.1 ≠ n - 1 := fun h ↦ hi (Fin.ext h); have hlt_n := i.isLt
      rw [he_apply i]; simp [show i.1 < n - 1 by omega]
    · intro hmem; exact (hmem (Finset.mem_univ last)).elim
  rw [hker_eq, hinn_en (x - y), hinn_en (x - reflectLast y)]
  have hv1 : MeasureTheory.verticalCoord (x - y) = -MeasureTheory.verticalCoord y := by
    rw [sub_eq_add_neg, MeasureTheory.verticalCoord_add, hx, zero_add]
    simp [MeasureTheory.verticalCoord_apply_of_pos hn]
  have hv2 : MeasureTheory.verticalCoord (x - reflectLast y) = MeasureTheory.verticalCoord y := by
    rw [sub_eq_add_neg, MeasureTheory.verticalCoord_add, hx, zero_add]
    have hneg : MeasureTheory.verticalCoord (-reflectLast y) =
        -MeasureTheory.verticalCoord (reflectLast y) := by
      simp [MeasureTheory.verticalCoord_apply_of_pos hn]
    rw [hneg, verticalCoord_reflectLast, neg_neg]
  rw [hv1, hv2]; ring

end HalfSpaceNeumannKernel

/-! ### 3. Parabolic Schauder & Duhamel Estimates -/

section ParabolicSchauder

variable {n : ℕ}

private lemma ae_ne_point (c : ℝ) : ∀ᵐ s ∂volume, s ≠ c := ae_iff.mpr (by simp)

private lemma Ioo_ae_eq_Ioc {t : ℝ} (ht : 0 < t) :
    (Set.Ioc (0 : ℝ) t : Set ℝ) =ᵐ[volume] Set.Ioo (0 : ℝ) t := by
  have hdiff : ((Set.Ioc (0 : ℝ) t) \ Set.Ioo (0 : ℝ) t) = {t} := by
    ext s; simp only [Set.mem_sdiff, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff]
    exact ⟨fun ⟨⟨h1, h2⟩, hnot⟩ ↦ le_antisymm h2 (not_lt.mp fun hlt ↦ hnot ⟨h1, hlt⟩),
      by rintro rfl; exact ⟨⟨ht, le_rfl⟩, fun h ↦ lt_irrefl _ h.2⟩⟩
  rw [MeasureTheory.ae_eq_set]
  exact ⟨by rw [hdiff]; exact measure_singleton t,
    measure_mono_null (Set.sdiff_eq_empty.mpr Set.Ioo_subset_Ioc_self).subset (by simp)⟩

private lemma aestronglyMeasurable_integral_Ioc {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {d : ℕ} {t : ℝ} (ht : 0 ≤ t)
    {ψ : ℝ × EuclideanSpace ℝ (Fin d) → F}
    (hψ : ContinuousOn ψ (Set.Ioo 0 t ×ˢ Set.univ)) :
    AEStronglyMeasurable (fun s ↦ ∫ y : EuclideanSpace ℝ (Fin d), ψ (s, y))
      (volume.restrict (Set.Ioc 0 t)) := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · rw [Set.Ioc_self, Measure.restrict_empty]; exact aestronglyMeasurable_zero_measure _
  have hm : AEStronglyMeasurable ψ
      ((volume : Measure (ℝ × EuclideanSpace ℝ (Fin d))).restrict (Set.Ioo 0 t ×ˢ Set.univ)) :=
    hψ.aestronglyMeasurable (isOpen_Ioo.prod isOpen_univ).measurableSet
  rw [MeasureTheory.Measure.volume_eq_prod, ← MeasureTheory.Measure.prod_restrict,
    MeasureTheory.Measure.restrict_univ] at hm
  rw [Measure.restrict_congr_set (Ioo_ae_eq_Ioc ht_pos)]
  exact hm.integral_prod_right'

private lemma intervalIntegrable_of_Ioo_bound {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → E} {bound : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hmeas : AEStronglyMeasurable φ (volume.restrict (Set.Ioc 0 t)))
    (hbd : ∀ s ∈ Set.Ioo 0 t, ‖φ s‖ ≤ bound s)
    (hbound : IntervalIntegrable bound volume 0 t) :
    IntervalIntegrable φ volume 0 t := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht] at hbound ⊢
  refine hbound.mono' hmeas ?_
  have hne : ∀ᵐ s ∂volume, s ∈ Set.Ioc (0 : ℝ) t → s ≠ t := by
    filter_upwards [ae_ne_point t] with s hs _ using hs
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    (ae_restrict_iff' measurableSet_Ioc).mpr hne] with s hs_ioc hs_ne
  exact hbd s ⟨hs_ioc.1, lt_of_le_of_ne hs_ioc.2 hs_ne⟩

private lemma exp_neg_ball_dom {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {x w y : EuclideanSpace ℝ (Fin d)} (hw : w ∈ ball x 1) :
    Real.exp (-‖w - y‖ ^ 2 / (8 * τ)) ≤
      Real.exp (1 / (8 * τ)) * Real.exp (-‖x - y‖ ^ 2 / (16 * τ)) := by
  have hw_le : ‖w - x‖ ≤ 1 := by simpa [mem_ball, dist_eq_norm] using hw.le
  have hdist : ‖x - y‖ ≤ ‖w - y‖ + 1 := by
    calc ‖x - y‖ = ‖-(w - x) + (w - y)‖ := by congr 1; abel
      _ ≤ ‖w - x‖ + ‖w - y‖ := by simpa only [norm_neg] using norm_add_le (-(w - x)) (w - y)
      _ ≤ ‖w - y‖ + 1 := by linarith
  have hsq : ‖x - y‖ ^ 2 ≤ 2 * ‖w - y‖ ^ 2 + 2 := by
    have h1 : ‖x - y‖ ^ 2 ≤ (‖w - y‖ + 1) ^ 2 := by gcongr
    nlinarith [sq_nonneg (‖w - y‖ - 1)]
  rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
  have h2 : ‖x - y‖ ^ 2 / (16 * τ) ≤ ‖w - y‖ ^ 2 / (8 * τ) + 1 / (8 * τ) := by
    rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith [show -‖w - y‖ ^ 2 / (8 * τ) = -(‖w - y‖ ^ 2 / (8 * τ)) by ring,
    show -‖x - y‖ ^ 2 / (16 * τ) = -(‖x - y‖ ^ 2 / (16 * τ)) by ring]

private lemma continuousOn_euclidHeatKernel_prod (n : ℕ) {t : ℝ}
    (z : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      FourierKernels.euclidHeatKernel n (t - p.1) (z - p.2)) (Set.Ioo 0 t ×ˢ Set.univ) := by
  have h1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      (4 * Real.pi * (t - p.1)) ^ (-(n : ℝ) / 2)) (Set.Ioo 0 t ×ˢ Set.univ) :=
    ((continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn.rpow_const
      fun p hp ↦ Or.inl (mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero)
        (sub_pos.mpr hp.1.2).ne'))
  have h2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (-‖z - p.2‖ ^ 2 / (4 * (t - p.1)))) (Set.Ioo 0 t ×ˢ Set.univ) :=
    Real.continuous_exp.continuousOn.comp
      (((continuous_const.sub continuous_snd).norm.pow 2).neg.continuousOn.div
        (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn
        fun p hp ↦ mul_ne_zero (by norm_num) (sub_pos.mpr hp.1.2).ne')
      (Set.mapsTo_univ _ _)
  exact (h1.mul h2).congr fun p _ ↦ FourierKernels.euclidHeatKernel_def n (t - p.1) (z - p.2)

private lemma volumeHeatDuhamel_slice_bound (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M t : ℝ} (hM : 0 ≤ M)
    (hfc : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 t))
    (hfbd : ∀ y, ∀ s ∈ Set.Icc 0 t, |f (y, s)| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) {s : ℝ} (hs : s ∈ Set.Ioo 0 t) :
    |∫ y, FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)| ≤ M := by
  have _ := hM
  have hτ : 0 < t - s := sub_pos.mpr hs.2
  have hker_int := (FourierKernels.integrable_euclidHeatKernel (d := n) hτ).comp_sub_left x
  have hf_meas : AEStronglyMeasurable (fun y ↦ f (y, s)) volume :=
    (hfc.comp_continuous (continuous_id.prodMk continuous_const) fun y ↦
      ⟨Set.mem_univ y, Set.Ioo_subset_Icc_self hs⟩).aestronglyMeasurable
  have hint : Integrable (fun y ↦
      FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)) volume := by
    refine (hker_int.const_mul M).mono' (hker_int.aestronglyMeasurable.mul hf_meas)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FourierKernels.euclidHeatKernel_pos hτ _),
      mul_comm M]
    exact mul_le_mul_of_nonneg_left (hfbd y s (Set.Ioo_subset_Icc_self hs))
      (FourierKernels.euclidHeatKernel_pos hτ _).le
  calc |∫ y, FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)|
      ≤ ∫ y, |FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y, M * FourierKernels.euclidHeatKernel n (t - s) (x - y) := by
        refine integral_mono hint.abs (hker_int.const_mul M) fun y ↦ ?_
        rw [abs_mul, abs_of_pos (FourierKernels.euclidHeatKernel_pos hτ _), mul_comm M]
        exact mul_le_mul_of_nonneg_left (hfbd y s (Set.Ioo_subset_Icc_self hs))
          (FourierKernels.euclidHeatKernel_pos hτ _).le
    _ = M := by
        rw [integral_const_mul, integral_sub_left_eq_self _ _ x,
          FourierKernels.euclidHeatKernel_integral_eq_one hτ, mul_one]

private lemma aestronglyMeasurable_volumeHeatDuhamel_slice (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (hfc : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 t))
    (z : EuclideanSpace ℝ (Fin n)) :
    AEStronglyMeasurable (fun s ↦ ∫ y,
      FourierKernels.euclidHeatKernel n (t - s) (z - y) * f (y, s))
      (volume.restrict (Set.Ioc 0 t)) :=
  aestronglyMeasurable_integral_Ioc ht ((continuousOn_euclidHeatKernel_prod n z).mul
    (hfc.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hp ↦
      ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hp.1⟩))

/-- Uniform supremum bound `|volumeHeatDuhamel n f x t| ≤ M * t` for bounded continuous `f`. -/
theorem abs_volumeHeatDuhamel_le (n : ℕ) {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ}
    {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hfc : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 t))
    (hfbd : ∀ y, ∀ s ∈ Set.Icc 0 t, |f (y, s)| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    |volumeHeatDuhamel n f x t| ≤ M * t := by
  rw [volumeHeatDuhamel_def]
  have hint := intervalIntegrable_of_Ioo_bound ht
    (aestronglyMeasurable_volumeHeatDuhamel_slice n ht hfc x)
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using volumeHeatDuhamel_slice_bound n hM hfc hfbd x hs)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M) volume 0 t)
  calc |∫ s in (0 : ℝ)..t,
          ∫ y, FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)|
      = ‖∫ s in (0 : ℝ)..t,
          ∫ y, FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..t,
          ‖∫ y, FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)‖ :=
        intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ _ in (0 : ℝ)..t, M := by
        refine intervalIntegral.integral_mono_ae_restrict ht hint.norm
          (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M) volume 0 t) ?_
        have hne : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) t → s ≠ 0 ∧ s ≠ t := by
          filter_upwards [ae_ne_point 0, ae_ne_point t] with s h0' ht' _ using ⟨h0', ht'⟩
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          (ae_restrict_iff' measurableSet_Icc).mpr hne] with s hs_icc hs_ne
        simpa [Real.norm_eq_abs] using volumeHeatDuhamel_slice_bound n hM hfc hfbd x
          ⟨lt_of_le_of_ne hs_icc.1 hs_ne.1.symm, lt_of_le_of_ne hs_icc.2 hs_ne.2⟩
    _ = M * t := by simp [mul_comm]

private lemma hasFDerivAt_spatial_heat_slice (n : ℕ)
    {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M t : ℝ} (hM : 0 ≤ M)
    (hfc : ContinuousOn f (Set.univ ×ˢ Set.Icc 0 t))
    (hfbd : ∀ y, ∀ s ∈ Set.Icc 0 t, |f (y, s)| ≤ M)
    {s : ℝ} (hs : s ∈ Set.Ioo 0 t) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun z ↦ ∫ y : EuclideanSpace ℝ (Fin n),
        FourierKernels.euclidHeatKernel n (t - s) (z - y) * f (y, s))
      (∫ y : EuclideanSpace ℝ (Fin n),
        f (y, s) • fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (x - y)) x := by
  have hτ : 0 < t - s := sub_pos.mpr hs.2
  obtain ⟨C₁, _, hbd₁⟩ := norm_fderiv_euclidHeatKernel_le n
  let bound : EuclideanSpace ℝ (Fin n) → ℝ := fun y ↦
    M * C₁ * (t - s) ^ (-((n : ℝ) + 1) / 2) * Real.exp (1 / (8 * (t - s))) *
      (‖x - y‖ ^ (0 : ℝ) * Real.exp (-‖x - y‖ ^ 2 / (8 * (2 * (t - s)))))
  have hbound_int : Integrable bound volume :=
    ((integrable_rpow_norm_mul_exp_neg_div n le_rfl
      (by positivity : 0 < 2 * (t - s))).comp_sub_left x).const_mul _
  have hf_meas : ∀ z, AEStronglyMeasurable (fun y ↦
      FourierKernels.euclidHeatKernel n (t - s) (z - y) * f (y, s)) volume := fun _ ↦
    (((FourierKernels.contDiff_euclidHeatKernel n (t - s) (k := ⊤)).continuous.comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable).mul
      ((hfc.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
        ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hs⟩).aestronglyMeasurable)
  have hF_int : Integrable (fun y ↦
      FourierKernels.euclidHeatKernel n (t - s) (x - y) * f (y, s)) volume := by
    have hker := (FourierKernels.integrable_euclidHeatKernel hτ).comp_sub_left x
    refine (hker.const_mul M).mono' (hf_meas x) (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (FourierKernels.euclidHeatKernel_pos hτ _),
      mul_comm M]
    exact mul_le_mul_of_nonneg_left (hfbd y s (Set.Ioo_subset_Icc_self hs))
      (FourierKernels.euclidHeatKernel_pos hτ _).le
  let F'y : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := fun z y ↦
    f (y, s) • fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (z - y)
  have hF'_meas : AEStronglyMeasurable (F'y x) volume :=
    ((hfc.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
      ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hs⟩).aestronglyMeasurable).smul
      ((((FourierKernels.contDiff_euclidHeatKernel n (t - s) (k := ⊤)).continuous_fderiv
        (by simp)).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F'y)
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall hf_meas) hF_int hF'_meas ?_ hbound_int ?_
  · refine Eventually.of_forall fun y z hz ↦ ?_; dsimp only [F'y]; rw [norm_smul, Real.norm_eq_abs]
    calc |f (y, s)| * ‖fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (z - y)‖
        ≤ M * (C₁ * (t - s) ^ (-((n : ℝ) + 1) / 2) * Real.exp (-‖z - y‖ ^ 2 / (8 * (t - s)))) :=
          mul_le_mul (hfbd y s (Set.Ioo_subset_Icc_self hs)) (hbd₁ hτ (z - y)) (norm_nonneg _) hM
      _ ≤ M * (C₁ * (t - s) ^ (-((n : ℝ) + 1) / 2) *
            (Real.exp (1 / (8 * (t - s))) * Real.exp (-‖x - y‖ ^ 2 / (16 * (t - s))))) := by
          gcongr; exact exp_neg_ball_dom hτ hz
      _ = bound y := by
          simp only [bound, Real.rpow_zero, one_mul]
          rw [show 8 * (2 * (t - s)) = 16 * (t - s) by ring]; ring
  · refine Eventually.of_forall fun y z _ ↦ ?_
    have hd : HasFDerivAt (fun w ↦ FourierKernels.euclidHeatKernel n (t - s) (w - y))
        (fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (z - y)) z :=
      (((hasFDerivAt_euclidHeatKernel n hτ (z - y)).comp z
        ((hasFDerivAt_id z).sub_const y)).congr_fderiv
        (by simp [fderiv_euclidHeatKernel n hτ (z - y)])).congr_of_eventuallyEq
        (Eventually.of_forall fun _ ↦ rfl)
    exact (hd.mul_const (f (y, s))).congr_fderiv (by ext v; simp [F'y, smul_eq_mul])

/-- Spatial gradient bound `‖fderiv ℝ (fun z ↦ volumeHeatDuhamel n f z t) x‖ ≤ C * M * t^(1/2)`
for bounded continuous `f`. -/
theorem norm_fderiv_volumeHeatDuhamel_le (n : ℕ) :
    ∃ C > 0, ∀ {f : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M t : ℝ}, 0 ≤ M → 0 ≤ t →
      ContinuousOn f (Set.univ ×ˢ Set.Icc 0 t) →
      (∀ y, ∀ s ∈ Set.Icc 0 t, |f (y, s)| ≤ M) →
      ∀ x : EuclideanSpace ℝ (Fin n),
        DifferentiableAt ℝ (fun z ↦ volumeHeatDuhamel n f z t) x ∧
          ‖fderiv ℝ (fun z ↦ volumeHeatDuhamel n f z t) x‖ ≤ C * M * t ^ (1 / 2 : ℝ) := by
  obtain ⟨C₁, _, hint₁⟩ := integral_norm_fderiv_euclidHeatKernel_le n
  refine ⟨2 * C₁, by positivity, fun {f M t} hM ht hfc hfbd x ↦ ?_⟩
  let F : EuclideanSpace ℝ (Fin n) → ℝ → ℝ := fun z s ↦
    ∫ y, FourierKernels.euclidHeatKernel n (t - s) (z - y) * f (y, s)
  let F' : EuclideanSpace ℝ (Fin n) → ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := fun z s ↦
    ∫ y, f (y, s) • fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (z - y)
  have hF_int : IntervalIntegrable (F x) volume 0 t :=
    intervalIntegrable_of_Ioo_bound ht (aestronglyMeasurable_volumeHeatDuhamel_slice n ht hfc x)
      (fun s hs ↦ by
        simpa [Real.norm_eq_abs] using volumeHeatDuhamel_slice_bound n hM hfc hfbd x hs)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ M) volume 0 t)
  have hF_meas : ∀ z, AEStronglyMeasurable (F z) (volume.restrict (Set.uIoc 0 t)) := fun z ↦ by
    rw [Set.uIoc_of_le ht]; exact aestronglyMeasurable_volumeHeatDuhamel_slice n ht hfc z
  have hF'_meas_fn : ∀ z, AEStronglyMeasurable (F' z) (volume.restrict (Set.Ioc 0 t)) := fun z ↦ by
    have hcont1 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ f (p.2, p.1))
        (Set.Ioo 0 t ×ˢ Set.univ) :=
      hfc.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hp ↦
        ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hp.1⟩
    have hcont2b : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦ (2 * (t - p.1))⁻¹)
        (Set.Ioo 0 t ×ˢ Set.univ) :=
      (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn.inv₀
        fun _ hp ↦ mul_ne_zero two_ne_zero (sub_pos.mpr hp.1.2).ne'
    have hcont2 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        (-(2 * (t - p.1))⁻¹ * FourierKernels.euclidHeatKernel n (t - p.1) (z - p.2)) •
          innerSL ℝ (z - p.2)) (Set.Ioo 0 t ×ˢ Set.univ) :=
      (hcont2b.neg.mul (continuousOn_euclidHeatKernel_prod n z)).smul
        ((innerSL ℝ : EuclideanSpace ℝ (Fin n) →L[ℝ]
          EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).continuous.comp
          (continuous_const.sub continuous_snd) |>.continuousOn)
    have hcont_eq : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
        f (p.2, p.1) • fderiv ℝ (FourierKernels.euclidHeatKernel n (t - p.1)) (z - p.2))
        (Set.Ioo 0 t ×ˢ Set.univ) :=
      (hcont1.smul hcont2).congr fun p hp ↦ by
        rw [fderiv_euclidHeatKernel n (sub_pos.mpr hp.1.2) (z - p.2)]; rfl
    exact aestronglyMeasurable_integral_Ioc ht hcont_eq
  have hF'_bd : ∀ s ∈ Set.Ioo 0 t, ∀ z, ‖F' z s‖ ≤ C₁ * M * (t - s) ^ (-(1 / 2 : ℝ)) :=
    fun s hs z ↦ by
      have hτ : 0 < t - s := sub_pos.mpr hs.2
      calc ‖∫ y, f (y, s) • fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (z - y)‖
          ≤ ∫ y, ‖f (y, s) • fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (z - y)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ y, M * ‖fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) (z - y)‖ := by
            refine integral_mono ?_ ((integrable_fderiv_euclidHeatKernel n hτ).norm.comp_sub_left z
              |>.const_mul M) fun y ↦ ?_
            · refine ((integrable_fderiv_euclidHeatKernel n hτ).norm.comp_sub_left z
                |>.const_mul M).mono' ?_ (Eventually.of_forall fun y ↦ ?_)
              · exact (((hfc.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
                    ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hs⟩).aestronglyMeasurable).smul
                    ((((FourierKernels.contDiff_euclidHeatKernel n (t - s)
                      (k := ⊤)).continuous_fderiv (by simp)).comp
                        (continuous_const.sub continuous_id)).aestronglyMeasurable)).norm
              · rw [Real.norm_of_nonneg (norm_nonneg _), norm_smul, Real.norm_eq_abs]
                exact mul_le_mul_of_nonneg_right (hfbd y s (Set.Ioo_subset_Icc_self hs))
                  (norm_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_right (hfbd y s (Set.Ioo_subset_Icc_self hs))
                (norm_nonneg _)
        _ ≤ M * (C₁ * (t - s) ^ (-(1 / 2 : ℝ))) := by
            rw [integral_const_mul, integral_sub_left_eq_self
              (fun w ↦ ‖fderiv ℝ (FourierKernels.euclidHeatKernel n (t - s)) w‖) volume z]
            exact mul_le_mul_of_nonneg_left (hint₁ hτ) hM
        _ = C₁ * M * (t - s) ^ (-(1 / 2 : ℝ)) := by ring
  let bound_s : ℝ → ℝ := fun s ↦ C₁ * M * (t - s) ^ (-(1 / 2 : ℝ))
  have hbound_int : IntervalIntegrable bound_s volume 0 t := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left t
    simpa [bound_s] using (hr.symm).const_mul (C₁ * M)
  have hF'_int : IntervalIntegrable (F' x) volume 0 t :=
    intervalIntegrable_of_Ioo_bound ht (hF'_meas_fn x) (fun s hs ↦ hF'_bd s hs x) hbound_int
  have hF'_meas : AEStronglyMeasurable (F' x) (volume.restrict (Set.uIoc 0 t)) := by
    rw [Set.uIoc_of_le ht]; exact hF'_meas_fn x
  have hdiff : HasFDerivAt (fun z ↦ volumeHeatDuhamel n f z t) (∫ s in (0 : ℝ)..t, F' x s) x := by
    have hd := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (F' := F')
      (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall hF_meas) hF_int hF'_meas ?_
      hbound_int ?_
    · simpa only [volumeHeatDuhamel_def, F] using hd
    · filter_upwards [ae_ne_point t] with s hs_ne hs_uioc z _
      rw [Set.uIoc_of_le ht] at hs_uioc
      exact hF'_bd s ⟨hs_uioc.1, lt_of_le_of_ne hs_uioc.2 hs_ne⟩ z
    · filter_upwards [ae_ne_point t] with s hs_ne hs_uioc z _
      rw [Set.uIoc_of_le ht] at hs_uioc
      exact hasFDerivAt_spatial_heat_slice n hM hfc hfbd
        ⟨hs_uioc.1, lt_of_le_of_ne hs_uioc.2 hs_ne⟩ z
  refine ⟨hdiff.differentiableAt, ?_⟩
  rw [hdiff.fderiv]
  calc ‖∫ s in (0 : ℝ)..t, F' x s‖
      ≤ ∫ s in (0 : ℝ)..t, ‖F' x s‖ := intervalIntegral.norm_integral_le_integral_norm ht
    _ ≤ ∫ s in (0 : ℝ)..t, bound_s s := by
        refine intervalIntegral.integral_mono_ae_restrict ht hF'_int.norm hbound_int ?_
        have hne : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) t → s ≠ 0 ∧ s ≠ t := by
          filter_upwards [ae_ne_point 0, ae_ne_point t] with s h0' ht' _ using ⟨h0', ht'⟩
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          (ae_restrict_iff' measurableSet_Icc).mpr hne] with s hs_icc hs_ne
        exact hF'_bd s ⟨lt_of_le_of_ne hs_icc.1 hs_ne.1.symm, lt_of_le_of_ne hs_icc.2 hs_ne.2⟩ x
    _ = 2 * C₁ * M * t ^ (1 / 2 : ℝ) := by
        dsimp only [bound_s]
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
          (fun u ↦ u ^ (-(1 / 2 : ℝ))) t, sub_self, sub_zero,
          integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
        norm_num; ring

private lemma euclidHeatKernel_split_boundary (n : ℕ) (hn : 0 < n) {τ : ℝ} (hτ : 0 < τ)
    (x : EuclideanSpace ℝ (Fin n)) (y' : EuclideanSpace ℝ (Fin (n - 1))) :
    FourierKernels.euclidHeatKernel n τ (x - @MeasureTheory.euclideanSplitJoin n y' 0) =
      ((4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) *
          Real.exp (-MeasureTheory.verticalCoord x ^ 2 / (4 * τ))) *
        FourierKernels.euclidHeatKernel (n - 1) τ (MeasureTheory.tangentialCoord x - y') := by
  have hsub : x - @MeasureTheory.euclideanSplitJoin n y' 0 =
      @MeasureTheory.euclideanSplitJoin n (MeasureTheory.tangentialCoord x - y')
        (MeasureTheory.verticalCoord x) := by
    conv_lhs => rw [← MeasureTheory.euclideanSplitJoin_tangentialCoord_verticalCoord x]
    ext i; simp only [PiLp.sub_apply, MeasureTheory.euclideanSplitJoin_apply]
    split_ifs <;> simp
  have hnsq : ‖x - @MeasureTheory.euclideanSplitJoin n y' 0‖ ^ 2 =
      ‖MeasureTheory.tangentialCoord x - y'‖ ^ 2 + MeasureTheory.verticalCoord x ^ 2 := by
    rw [hsub, MeasureTheory.norm_sq_euclideanSplitJoin hn]
  have hrpow : (4 * Real.pi * τ) ^ (-(n : ℝ) / 2) =
      (4 * Real.pi * τ) ^ (-(1 / 2 : ℝ)) * (4 * Real.pi * τ) ^ (-((n - 1 : ℕ) : ℝ) / 2) := by
    rw [← Real.rpow_add (by positivity : 0 < 4 * Real.pi * τ)]
    congr 1
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by rw [Nat.cast_sub hn, Nat.cast_one]
    linarith
  rw [FourierKernels.euclidHeatKernel_def, FourierKernels.euclidHeatKernel_def, hnsq, hrpow,
    show -(‖MeasureTheory.tangentialCoord x - y'‖ ^ 2 + MeasureTheory.verticalCoord x ^ 2) /
        (4 * τ) = -MeasureTheory.verticalCoord x ^ 2 / (4 * τ) +
        -‖MeasureTheory.tangentialCoord x - y'‖ ^ 2 / (4 * τ) by ring, Real.exp_add]
  ring

private lemma continuous_euclideanSplitJoin_zero (n : ℕ) :
    Continuous (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
      @MeasureTheory.euclideanSplitJoin n y' 0) := by
  have heq : (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
      @MeasureTheory.euclideanSplitJoin n y' 0) =
      WithLp.toLp 2 ∘ fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦ fun i : Fin n ↦
        if h : i.1 < n - 1 then y' ⟨i.1, h⟩ else 0 := by
    ext y' i; simp [MeasureTheory.euclideanSplitJoin_apply]
  rw [heq]
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  split_ifs with h
  · exact (continuous_apply (⟨i.1, h⟩ : Fin (n - 1))).comp
      (PiLp.continuous_ofLp 2 (fun _ : Fin (n - 1) ↦ ℝ))
  · exact continuous_const

private lemma continuousOn_euclidHeatKernel_boundary_prod (n : ℕ) {t : ℝ}
    (z : EuclideanSpace ℝ (Fin n)) :
    ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin (n - 1)) ↦
      FourierKernels.euclidHeatKernel n (t - p.1)
        (z - @MeasureTheory.euclideanSplitJoin n p.2 0)) (Set.Ioo 0 t ×ˢ Set.univ) :=
  (continuousOn_euclidHeatKernel_prod n z).comp
    (continuous_fst.prodMk
      ((continuous_euclideanSplitJoin_zero n).comp continuous_snd)).continuousOn
    fun _ hp ↦ ⟨hp.1, Set.mem_univ _⟩

/-- Uniform supremum bound `|boundaryNeumannHeatPotential n g x t| ≤ (4 / √π) * M * t^(1/2)`
for `n ≥ 1` and bounded continuous boundary data `g`. -/
theorem abs_boundaryNeumannHeatPotential_le (n : ℕ) (hn : 0 < n)
    {g : EuclideanSpace ℝ (Fin (n - 1)) × ℝ → ℝ} {M t : ℝ} (hM : 0 ≤ M) (ht : 0 ≤ t)
    (hgc : ContinuousOn g (Set.univ ×ˢ Set.Icc 0 t))
    (hgbd : ∀ y', ∀ s ∈ Set.Icc 0 t, |g (y', s)| ≤ M)
    (x : EuclideanSpace ℝ (Fin n)) :
    |boundaryNeumannHeatPotential n g x t| ≤ 4 / Real.sqrt Real.pi * M * t ^ (1 / 2 : ℝ) := by
  rw [boundaryNeumannHeatPotential_def, abs_mul, abs_neg, abs_of_pos two_pos]
  let bound_s : ℝ → ℝ := fun s ↦ (2 * Real.sqrt Real.pi)⁻¹ * M * (t - s) ^ (-(1 / 2 : ℝ))
  have hslice_bd : ∀ s ∈ Set.Ioo 0 t,
      |∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
        FourierKernels.euclidHeatKernel n (t - s)
          (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)| ≤ bound_s s :=
    fun s hs ↦ by
      have hτ : 0 < t - s := sub_pos.mpr hs.2
      let c := (4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) *
        Real.exp (-MeasureTheory.verticalCoord x ^ 2 / (4 * (t - s)))
      have hc_nn : 0 ≤ c := by positivity
      have hc_le : c ≤ (2 * Real.sqrt Real.pi)⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) := by
        have hexp : Real.exp (-MeasureTheory.verticalCoord x ^ 2 / (4 * (t - s))) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
            (by positivity))
        have h4pi : (4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) =
            (2 * Real.sqrt Real.pi)⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hτ.le,
            show (4 * Real.pi) ^ (-(1 / 2 : ℝ)) = (2 * Real.sqrt Real.pi)⁻¹ by
              rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
                show Real.sqrt 4 = 2 by
                  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
        calc c ≤ (4 * Real.pi * (t - s)) ^ (-(1 / 2 : ℝ)) * 1 :=
              mul_le_mul_of_nonneg_left hexp (by positivity)
          _ = (2 * Real.sqrt Real.pi)⁻¹ * (t - s) ^ (-(1 / 2 : ℝ)) := by rw [mul_one, h4pi]
      have hker_int : Integrable (fun y' : EuclideanSpace ℝ (Fin (n - 1)) ↦
          FourierKernels.euclidHeatKernel (n - 1) (t - s)
            (MeasureTheory.tangentialCoord x - y')) volume :=
        (FourierKernels.integrable_euclidHeatKernel (d := n - 1) hτ).comp_sub_left _
      have hg_meas : AEStronglyMeasurable (fun y' ↦ g (y', s)) volume :=
        (hgc.comp_continuous (continuous_id.prodMk continuous_const) fun _ ↦
          ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hs⟩).aestronglyMeasurable
      have hint : Integrable (fun y' ↦ FourierKernels.euclidHeatKernel n (t - s)
          (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)) volume := by
        have hmeas : AEStronglyMeasurable (fun y' ↦ FourierKernels.euclidHeatKernel n (t - s)
            (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)) volume := by
          simp_rw [euclidHeatKernel_split_boundary n hn hτ]
          exact (hker_int.aestronglyMeasurable.const_mul c).mul hg_meas
        refine (hker_int.const_mul (c * M)).mono' hmeas (Eventually.of_forall fun y' ↦ ?_)
        rw [euclidHeatKernel_split_boundary n hn hτ, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_nonneg hc_nn, abs_of_pos (FourierKernels.euclidHeatKernel_pos hτ _)]
        calc c * FourierKernels.euclidHeatKernel (n - 1) (t - s)
              (MeasureTheory.tangentialCoord x - y') * |g (y', s)|
            ≤ c * FourierKernels.euclidHeatKernel (n - 1) (t - s)
                (MeasureTheory.tangentialCoord x - y') * M :=
              mul_le_mul_of_nonneg_left (hgbd y' s (Set.Ioo_subset_Icc_self hs))
                (mul_nonneg hc_nn (FourierKernels.euclidHeatKernel_pos hτ _).le)
          _ = c * M * FourierKernels.euclidHeatKernel (n - 1) (t - s)
                (MeasureTheory.tangentialCoord x - y') := by ring
      calc |∫ y', FourierKernels.euclidHeatKernel n (t - s)
              (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)|
          ≤ ∫ y', |FourierKernels.euclidHeatKernel n (t - s)
              (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)| :=
            abs_integral_le_integral_abs
        _ ≤ ∫ y', (c * M) * FourierKernels.euclidHeatKernel (n - 1) (t - s)
              (MeasureTheory.tangentialCoord x - y') := by
            refine integral_mono hint.abs (hker_int.const_mul (c * M)) fun y' ↦ ?_
            rw [euclidHeatKernel_split_boundary n hn hτ, abs_mul, abs_mul,
              abs_of_nonneg hc_nn, abs_of_pos (FourierKernels.euclidHeatKernel_pos hτ _)]
            calc c * FourierKernels.euclidHeatKernel (n - 1) (t - s)
                  (MeasureTheory.tangentialCoord x - y') * |g (y', s)|
                ≤ c * FourierKernels.euclidHeatKernel (n - 1) (t - s)
                    (MeasureTheory.tangentialCoord x - y') * M :=
                  mul_le_mul_of_nonneg_left (hgbd y' s (Set.Ioo_subset_Icc_self hs))
                    (mul_nonneg hc_nn (FourierKernels.euclidHeatKernel_pos hτ _).le)
              _ = _ := by ring
        _ = c * M := by
            rw [integral_const_mul, integral_sub_left_eq_self _ _ (MeasureTheory.tangentialCoord x),
              FourierKernels.euclidHeatKernel_integral_eq_one hτ, mul_one]
        _ ≤ ((2 * Real.sqrt Real.pi)⁻¹ * (t - s) ^ (-(1 / 2 : ℝ))) * M :=
            mul_le_mul_of_nonneg_right hc_le hM
        _ = bound_s s := by dsimp only [bound_s]; ring
  have hmeas_s : AEStronglyMeasurable (fun s ↦ ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
      FourierKernels.euclidHeatKernel n (t - s)
        (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s))
      (volume.restrict (Set.Ioc 0 t)) :=
    aestronglyMeasurable_integral_Ioc ht ((continuousOn_euclidHeatKernel_boundary_prod n x).mul
      (hgc.comp (continuous_snd.prodMk continuous_fst).continuousOn fun _ hp ↦
        ⟨Set.mem_univ _, Set.Ioo_subset_Icc_self hp.1⟩))
  have hbound_int : IntervalIntegrable bound_s volume 0 t := by
    have hr := (intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := t)
      (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).comp_sub_left t
    simpa [bound_s] using (hr.symm).const_mul ((2 * Real.sqrt Real.pi)⁻¹ * M)
  have hint_s := intervalIntegrable_of_Ioo_bound ht hmeas_s
    (fun s hs ↦ by simpa [Real.norm_eq_abs] using hslice_bd s hs) hbound_int
  have hint_res : |∫ s in (0 : ℝ)..t, ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
      FourierKernels.euclidHeatKernel n (t - s)
        (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)| ≤
      (Real.sqrt Real.pi)⁻¹ * M * t ^ (1 / 2 : ℝ) := by
    calc |∫ s in (0 : ℝ)..t, ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
            FourierKernels.euclidHeatKernel n (t - s)
              (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)|
        = ‖∫ s in (0 : ℝ)..t, ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
            FourierKernels.euclidHeatKernel n (t - s)
              (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ∫ s in (0 : ℝ)..t, ‖∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
            FourierKernels.euclidHeatKernel n (t - s)
              (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t, bound_s s := by
          refine intervalIntegral.integral_mono_ae_restrict ht hint_s.norm hbound_int ?_
          have hne : ∀ᵐ s ∂volume, s ∈ Set.Icc (0 : ℝ) t → s ≠ 0 ∧ s ≠ t := by
            filter_upwards [ae_ne_point 0, ae_ne_point t] with s h0' ht' _ using ⟨h0', ht'⟩
          filter_upwards [ae_restrict_mem measurableSet_Icc,
            (ae_restrict_iff' measurableSet_Icc).mpr hne] with s hs_icc hs_ne
          simpa [Real.norm_eq_abs] using hslice_bd s
            ⟨lt_of_le_of_ne hs_icc.1 hs_ne.1.symm, lt_of_le_of_ne hs_icc.2 hs_ne.2⟩
      _ = (Real.sqrt Real.pi)⁻¹ * M * t ^ (1 / 2 : ℝ) := by
          dsimp only [bound_s]
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_sub_left
            (fun u ↦ u ^ (-(1 / 2 : ℝ))) t, sub_self, sub_zero,
            integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ)))]
          norm_num; ring
  calc 2 * |∫ s in (0 : ℝ)..t, ∫ y' : EuclideanSpace ℝ (Fin (n - 1)),
          FourierKernels.euclidHeatKernel n (t - s)
            (x - @MeasureTheory.euclideanSplitJoin n y' 0) * g (y', s)|
      ≤ 2 * ((Real.sqrt Real.pi)⁻¹ * M * t ^ (1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hint_res two_pos.le
    _ ≤ 4 / Real.sqrt Real.pi * M * t ^ (1 / 2 : ℝ) := by
        rw [show 4 / Real.sqrt Real.pi = 4 * (Real.sqrt Real.pi)⁻¹ from div_eq_mul_inv _ _]
        have hle24 : 2 * (Real.sqrt Real.pi)⁻¹ ≤ 4 * (Real.sqrt Real.pi)⁻¹ := by
          have : 0 ≤ (Real.sqrt Real.pi)⁻¹ := by positivity
          linarith
        calc 2 * ((Real.sqrt Real.pi)⁻¹ * M * t ^ (1 / 2 : ℝ))
            = (2 * (Real.sqrt Real.pi)⁻¹) * (M * t ^ (1 / 2 : ℝ)) := by ring
          _ ≤ (4 * (Real.sqrt Real.pi)⁻¹) * (M * t ^ (1 / 2 : ℝ)) :=
              mul_le_mul_of_nonneg_right hle24 (by positivity)
          _ = 4 * (Real.sqrt Real.pi)⁻¹ * M * t ^ (1 / 2 : ℝ) := by ring

end ParabolicSchauder

/-! ### 4. Domain Parabolic Neumann Maximum Principle -/

section ParabolicMaximumPrinciple

variable {n : ℕ}

private lemma laplacian_nonpos_of_isLocalMax
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) {p : EuclideanSpace ℝ (Fin n)}
    (hpU : p ∈ U) {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiffOn ℝ 2 h U)
    (hmax : IsLocalMax h p) :
    Laplacian.laplacian h p ≤ 0 := by
  have hh_at : ContDiffAt ℝ 2 h p := hh.contDiffAt (hU.mem_nhds hpU)
  have hmin : IsLocalMin (fun x ↦ -h x) p := hmax.neg
  have hneg_at : ContDiffAt ℝ 2 (fun x ↦ -h x) p := hh_at.neg
  let e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hterm : ∀ i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))),
      0 ≤ (fderiv ℝ (fderiv ℝ (fun x ↦ -h x)) p (e i)) (e i) := fun i ↦ by
    let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ p + t • e i
    have hγ0 : γ 0 = p := by simp [γ]
    have hγd : ∀ s : ℝ, HasDerivAt γ (e i) s := fun s ↦ by
      simpa [γ] using ((hasDerivAt_id s).smul_const (e i)).const_add p
    have hg_min : IsLocalMin (fun t ↦ -h (γ t)) 0 := by
      have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
      have hmin' : ∀ᶠ y in 𝓝 (γ 0), -h (γ 0) ≤ -h y := by rw [hγ0]; exact hmin
      exact (hγ_cont.continuousAt (x := 0)).tendsto.eventually hmin'
    have hderiv1 : ∀ᶠ t in 𝓝 (0 : ℝ),
        HasDerivAt (fun s ↦ -h (γ s)) (fderiv ℝ (fun x ↦ -h x) (γ t) (e i)) t := by
      have hne : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ (fun y ↦ -h y) x :=
        ((hh_at.neg).eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
      rw [← hγ0] at hne
      filter_upwards [(continuous_const.add (continuous_id.smul
        continuous_const)).continuousAt.preimage_mem_nhds hne] with t ht
      exact ht.hasFDerivAt.comp_hasDerivAt t (hγd t)
    have hderiv2 : HasDerivAt (fun t ↦ fderiv ℝ (fun x ↦ -h x) (γ t) (e i))
        ((fderiv ℝ (fderiv ℝ (fun x ↦ -h x)) p (e i)) (e i)) 0 := by
      have hf1 : HasFDerivAt (fderiv ℝ (fun x ↦ -h x))
          (fderiv ℝ (fderiv ℝ (fun x ↦ -h x)) p) p :=
        ((hneg_at.fderiv_right (m := 1) (by norm_num)).differentiableAt
          (by norm_num)).hasFDerivAt
      rw [← hγ0] at hf1
      have hev : HasDerivAt (fun t ↦ fderiv ℝ (fun x ↦ -h x) (γ t))
          (fderiv ℝ (fderiv ℝ (fun x ↦ -h x)) p (e i)) 0 := by
        have hev0 := hf1.comp_hasDerivAt (0 : ℝ) (hγd 0)
        rwa [hγ0] at hev0
      exact ((ContinuousLinearMap.apply ℝ ℝ (e i)).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hev
    have h0_deriv : deriv (fun t ↦ -h (γ t)) 0 = 0 := hg_min.deriv_eq_zero
    have hderiv_at0 : fderiv ℝ (fun x ↦ -h x) p (e i) = 0 := by
      have h0d : HasDerivAt (fun s ↦ -h (γ s)) (fderiv ℝ (fun x ↦ -h x) p (e i)) 0 := by
        simpa [hγ0] using hderiv1.self_of_nhds
      exact (h0d.unique (hasDerivAt_deriv_iff.mpr h0d.differentiableAt)).trans h0_deriv
    by_contra hlt
    push Not at hlt
    let g' : ℝ → ℝ := fun t ↦ fderiv ℝ (fun x ↦ -h x) (γ t) (e i)
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * g' t) (𝓝[>] (0 : ℝ))
        (𝓝 ((fderiv ℝ (fderiv ℝ (fun x ↦ -h x)) p (e i)) (e i))) := by
      have ht0 := hderiv2.tendsto_slope_zero_right
      simp only [smul_eq_mul] at ht0
      exact ht0.congr fun t ↦ by dsimp only [g']; rw [hγ0, hderiv_at0, sub_zero, zero_add]
    have hneg_slope : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * g' t < 0 := htend.eventually (gt_mem_nhds hlt)
    obtain ⟨δ₁, hδ₁, hmin_ball⟩ := Metric.eventually_nhds_iff.mp hg_min
    obtain ⟨δ₂, hδ₂, hderiv_ball⟩ := Metric.eventually_nhds_iff.mp hderiv1
    obtain ⟨δ₃, hδ₃, hneg_ball⟩ := Metric.mem_nhdsWithin_iff.mp hneg_slope
    let δ : ℝ := min δ₁ (min δ₂ δ₃) / 2
    have hδ : 0 < δ := by positivity
    have hg_diff : ∀ s ∈ Set.Icc (0 : ℝ) δ, HasDerivAt (fun r ↦ -h (γ r)) (g' s) s :=
      fun s hs ↦ hderiv_ball (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
        have h12 : min δ₁ (min δ₂ δ₃) ≤ min δ₂ δ₃ := min_le_right _ _
        have h23 : min δ₂ δ₃ ≤ δ₂ := min_le_left _ _
        dsimp only [δ] at hs ⊢; linarith [hs.2])
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ -h (γ s)) g' hδ
      (fun s hs ↦ (hg_diff s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ hg_diff s (Set.Ioo_subset_Icc_self hs))
    have hmin_δ : -h (γ 0) ≤ -h (γ δ) := hmin_ball (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hδ]
      exact (by dsimp only [δ]; linarith [min_le_left δ₁ (min δ₂ δ₃)]))
    have hc_neg : c⁻¹ * g' c < 0 := by
      refine hneg_ball ⟨?_, hc.1⟩
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
      have h12 : min δ₁ (min δ₂ δ₃) ≤ min δ₂ δ₃ := min_le_right _ _
      have h23 : min δ₂ δ₃ ≤ δ₃ := min_le_right _ _
      dsimp only [δ] at hc ⊢; linarith [hc.2]
    have hg'_neg : g' c < 0 := by have : 0 < c⁻¹ := inv_pos.mpr hc.1; nlinarith
    have hslope_nn : 0 ≤ g' c := by
      rw [hslope]; exact div_nonneg (sub_nonneg.mpr hmin_δ) (sub_nonneg.mpr hδ.le)
    linarith
  rw [TauCeti.laplacian_eq_traceL, TauCeti.traceL_apply]
  have hneg_lap : 0 ≤ ∑ i, (fderiv ℝ (fderiv ℝ (fun x ↦ -h x)) p (e i)) (e i) :=
    Finset.sum_nonneg fun i _ ↦ hterm i
  have hneg_eq : (∑ i, (fderiv ℝ (fderiv ℝ (fun x ↦ -h x)) p (e i)) (e i)) =
      -∑ i, (fderiv ℝ (fderiv ℝ h) p (e i)) (e i) := by
    rw [← TauCeti.traceL_apply, ← TauCeti.laplacian_eq_traceL,
      ← TauCeti.traceL_apply, ← TauCeti.laplacian_eq_traceL,
      show (fun x ↦ -h x) = (-1 : ℝ) • h from by ext x; simp,
      InnerProductSpace.laplacian_smul (-1 : ℝ) hh_at, smul_eq_mul]
    ring
  linarith

private lemma exists_interior_ball_of_isC2AlphaDomain {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : NNReal}
    (hΩ : TauCeti.PDE.IsC2AlphaDomain hn Ω α) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ frontier Ω) :
    ∃ r₁ > 0, ball (z - r₁ • TauCeti.PDE.c1OutwardNormal hn Ω z) r₁ ⊆ Ω := by
  have h11 := (TauCeti.PDE.isC11Domain_iff hn Ω).mp hΩ.isC11Domain
  obtain ⟨U, V, Φ, Ψ, K, hU, hV, hzU, hΦUV, hΨVU, hL, hR, hΦcd, hΨcd, hΦlip, _, hchart⟩ :=
    h11.2.2.2 z hz
  obtain ⟨δ, hδ, hδU⟩ := Metric.isOpen_iff.mp hU z hzU
  let proj₀ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj ⟨0, hn⟩
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Φ w ⟨0, hn⟩
  have hφ_z : φ z = 0 := by
    have hnot : z ∉ Ω := fun hzΩ ↦ hz.2 (by rwa [hΩ.isOpen.interior_eq])
    have hle : φ z ≤ 0 := not_lt.mp ((hchart z hzU).not.mp hnot)
    have hcont_φ : ContinuousAt φ z :=
      proj₀.continuous.continuousAt.comp (hΦcd.continuousOn.continuousAt (hU.mem_nhds hzU))
    have hge : 0 ≤ φ z := by
      by_contra hlt
      push Not at hlt
      obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp hcont_φ (-(φ z) / 2) (by linarith)
      obtain ⟨w, hwΩ, hw_ball⟩ := Metric.mem_closure_iff.mp hz.1 (min r δ) (lt_min hr hδ)
      have hwU : w ∈ U :=
        hδU (mem_ball.mpr (by rw [dist_comm]; exact hw_ball.trans_le (min_le_right r δ)))
      have hw_pos : 0 < φ w := (hchart w hwU).mp hwΩ
      have hdist : dist (φ w) (φ z) < -(φ z) / 2 :=
        hball (by rw [dist_comm]; exact hw_ball.trans_le (min_le_left r δ))
      rw [Real.dist_eq, abs_lt] at hdist; linarith
    exact le_antisymm hle hge
  let g₀ : EuclideanSpace ℝ (Fin n) := gradient φ z
  have hg₀_ne : g₀ ≠ 0 := by
    have hΦ_diff : DifferentiableAt ℝ Φ z :=
      (hΦcd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hzU)
    have hΨ_diff : DifferentiableAt ℝ Ψ (Φ z) :=
      (hΨcd.differentiableOn one_ne_zero).differentiableAt (hV.mem_nhds (hΦUV hzU))
    have hcomp : (fderiv ℝ Ψ (Φ z)).comp (fderiv ℝ Φ z) =
        ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := by
      have hid : HasFDerivAt (Ψ ∘ Φ) (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) z :=
        (hasFDerivAt_id z).congr_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hzU)
          fun w hw ↦ hL hw)
      exact (hΨ_diff.hasFDerivAt.comp z hΦ_diff.hasFDerivAt).unique hid
    have hinj : Function.Injective (fderiv ℝ Φ z) := by
      intro u v huv
      have h := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L u)
        hcomp
      have h' := congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L v)
        hcomp
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h h'
      rw [← h, ← h', huv]
    have hsurj : Function.Surjective (fderiv ℝ Φ z) :=
      LinearMap.surjective_of_injective (hinj : Function.Injective (fderiv ℝ Φ z).toLinearMap)
    obtain ⟨v, hv⟩ := hsurj (EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ))
    have hφ_deriv : fderiv ℝ φ z v = 1 := by
      have hproj : HasFDerivAt φ (proj₀.comp (fderiv ℝ Φ z)) z :=
        proj₀.hasFDerivAt.comp z hΦ_diff.hasFDerivAt
      rw [hproj.fderiv, ContinuousLinearMap.comp_apply, EuclideanSpace.coe_proj, hv]
      simp
    intro hg0
    have hzero : fderiv ℝ φ z = 0 := by
      have h := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))) hg0
      simpa [g₀, gradient] using h
    rw [hzero, zero_apply] at hφ_deriv
    norm_num at hφ_deriv
  let ν : EuclideanSpace ℝ (Fin n) := TauCeti.PDE.c1OutwardNormal hn Ω z
  have hν_eq : ν = -(‖g₀‖⁻¹ • g₀) :=
    TauCeti.PDE.c1OutwardNormal_eq_of_chart hΩ.isOpen hU hV hΦUV hΨVU hL hR hΦcd hΨcd hchart hzU hz
  have hν_norm : ‖ν‖ = 1 := TauCeti.PDE.norm_c1OutwardNormal hΩ.isC11Domain.isC1Domain hz
  let r₁ : ℝ := min (δ / 3) (‖g₀‖ / (4 * (K : ℝ) + 1))
  have hr₁ : 0 < r₁ := lt_min (by positivity) (div_pos (norm_pos_iff.mpr hg₀_ne) (by positivity))
  refine ⟨r₁, hr₁, fun x hx ↦ ?_⟩
  have hxz_lt : ‖x - z‖ < 2 * r₁ := by
    calc ‖x - z‖ = ‖(x - (z - r₁ • ν)) - r₁ • ν‖ := by congr 1; abel
      _ ≤ ‖x - (z - r₁ • ν)‖ + ‖r₁ • ν‖ := norm_sub_le _ _
      _ < r₁ + r₁ * 1 := add_lt_add_of_lt_of_le (by simpa [mem_ball, dist_eq_norm] using hx)
          (by rw [norm_smul, Real.norm_of_nonneg hr₁.le, hν_norm])
      _ = 2 * r₁ := by ring
  have hxU : x ∈ U := hδU (by
    rw [mem_ball, dist_eq_norm]
    exact hxz_lt.trans_le (by linarith [min_le_left (δ / 3) (‖g₀‖ / (4 * (K : ℝ) + 1))]))
  refine (hchart x hxU).mpr ?_
  have hseg : ∀ θ ∈ Set.Icc (0 : ℝ) 1, z + θ • (x - z) ∈ U := fun θ hθ ↦ hδU (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
    calc θ * ‖x - z‖ ≤ 1 * ‖x - z‖ := mul_le_mul_of_nonneg_right hθ.2 (norm_nonneg _)
      _ < 2 * r₁ := by simpa using hxz_lt
      _ < δ := by linarith [min_le_left (δ / 3) (‖g₀‖ / (4 * (K : ℝ) + 1))])
  have hcont_seg : ContinuousOn (fun θ : ℝ ↦ fderiv ℝ φ (z + θ • (x - z)) (x - z))
      (Set.Icc 0 1) := by
    have hcont_fderiv : ContinuousOn (fderiv ℝ φ) U := by
      have heq : ∀ w ∈ U, fderiv ℝ φ w = proj₀.comp (fderiv ℝ Φ w) := fun w hw ↦
        (proj₀.hasFDerivAt.comp w ((hΦcd.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds hw)).hasFDerivAt).fderiv
      refine ContinuousOn.congr ?_ heq
      exact (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin n))
        (EuclideanSpace ℝ (Fin n)) ℝ proj₀).continuous.comp_continuousOn hΦlip.continuousOn
    exact ((hcont_fderiv.comp (continuous_const.add
      (continuous_id.smul continuous_const)).continuousOn hseg).clm_apply continuousOn_const)
  have hφ_int : φ x = ∫ θ in (0 : ℝ)..1, fderiv ℝ φ (z + θ • (x - z)) (x - z) := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := 1)
      (f := fun θ ↦ φ (z + θ • (x - z)))
      (f' := fun θ ↦ fderiv ℝ φ (z + θ • (x - z)) (x - z)) (fun θ hθ ↦ ?_) ?_
    · simpa [hφ_z] using hftc.symm
    · rw [Set.uIcc_of_le zero_le_one] at hθ
      have hΦ_d : DifferentiableAt ℝ Φ (z + θ • (x - z)) :=
        (hΦcd.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds (hseg θ hθ))
      have hφ_d : HasFDerivAt φ (fderiv ℝ φ (z + θ • (x - z))) (z + θ • (x - z)) :=
        (proj₀.hasFDerivAt.comp _ hΦ_d.hasFDerivAt).differentiableAt.hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ z + s • (x - z)) (x - z) θ := by
        simpa using ((hasDerivAt_id θ).smul_const (x - z)).const_add z
      exact hφ_d.comp_hasDerivAt θ hline
    · exact hcont_seg.intervalIntegrable_of_Icc zero_le_one
  have hgrad_err : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      fderiv ℝ φ z (x - z) - (K : ℝ) * ‖x - z‖ ^ 2 ≤
        fderiv ℝ φ (z + θ • (x - z)) (x - z) := fun θ hθ ↦ by
    have hdiff_fderiv : ‖fderiv ℝ φ (z + θ • (x - z)) - fderiv ℝ φ z‖ ≤ (K : ℝ) * ‖x - z‖ := by
      have h1 : fderiv ℝ φ (z + θ • (x - z)) = proj₀.comp (fderiv ℝ Φ (z + θ • (x - z))) :=
        (proj₀.hasFDerivAt.comp _ ((hΦcd.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds (hseg θ hθ))).hasFDerivAt).fderiv
      have h2 : fderiv ℝ φ z = proj₀.comp (fderiv ℝ Φ z) :=
        (proj₀.hasFDerivAt.comp _ ((hΦcd.differentiableOn one_ne_zero).differentiableAt
          (hU.mem_nhds hzU)).hasFDerivAt).fderiv
      rw [h1, h2, ← ContinuousLinearMap.comp_sub]
      calc ‖proj₀.comp (fderiv ℝ Φ (z + θ • (x - z)) - fderiv ℝ Φ z)‖
          ≤ ‖proj₀‖ * ‖fderiv ℝ Φ (z + θ • (x - z)) - fderiv ℝ Φ z‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ 1 * ((K : ℝ) * ‖(z + θ • (x - z)) - z‖) := by
            refine mul_le_mul (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_) ?_
              (norm_nonneg _) zero_le_one
            · simpa [proj₀, Real.norm_eq_abs, one_mul] using PiLp.norm_apply_le v ⟨0, hn⟩
            · simpa [dist_eq_norm] using hΦlip.dist_le_mul (z + θ • (x - z)) (hseg θ hθ) z hzU
        _ = (K : ℝ) * (θ * ‖x - z‖) := by
            rw [one_mul, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hθ.1]
        _ ≤ (K : ℝ) * ‖x - z‖ := by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have habs : |fderiv ℝ φ (z + θ • (x - z)) (x - z) - fderiv ℝ φ z (x - z)| ≤
        (K : ℝ) * ‖x - z‖ ^ 2 := by
      rw [← sub_apply, ← Real.norm_eq_abs]
      calc ‖(fderiv ℝ φ (z + θ • (x - z)) - fderiv ℝ φ z) (x - z)‖
          ≤ ‖fderiv ℝ φ (z + θ • (x - z)) - fderiv ℝ φ z‖ * ‖x - z‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ ((K : ℝ) * ‖x - z‖) * ‖x - z‖ :=
            mul_le_mul_of_nonneg_right hdiff_fderiv (norm_nonneg _)
        _ = (K : ℝ) * ‖x - z‖ ^ 2 := by ring
    linarith [abs_le.mp habs]
  have hφ_lb : fderiv ℝ φ z (x - z) - (K : ℝ) * ‖x - z‖ ^ 2 ≤ φ x := by
    rw [hφ_int]
    calc fderiv ℝ φ z (x - z) - (K : ℝ) * ‖x - z‖ ^ 2
        = ∫ _ in (0 : ℝ)..1, (fderiv ℝ φ z (x - z) - (K : ℝ) * ‖x - z‖ ^ 2) := by simp
      _ ≤ ∫ θ in (0 : ℝ)..1, fderiv ℝ φ (z + θ • (x - z)) (x - z) :=
          intervalIntegral.integral_mono_on zero_le_one intervalIntegrable_const
            (hcont_seg.mono (by simp)).intervalIntegrable hgrad_err
  have hinner_lb : ‖x - z‖ ^ 2 < 2 * r₁ * ⟪-ν, x - z⟫_ℝ := by
    have hball_sq : ‖(x - z) + r₁ • ν‖ ^ 2 < r₁ ^ 2 := by
      have h := mem_ball.mp hx
      rw [dist_eq_norm, show x - (z - r₁ • ν) = (x - z) + r₁ • ν by abel] at h
      exact (sq_lt_sq₀ (norm_nonneg _) hr₁.le).mpr h
    rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg hr₁.le, hν_norm, mul_one,
      real_inner_smul_right, show ⟪x - z, ν⟫_ℝ = -⟪-ν, x - z⟫_ℝ by
        rw [real_inner_comm, inner_neg_left, neg_neg]] at hball_sq
    linarith
  have hlin_eq : fderiv ℝ φ z (x - z) = ‖g₀‖ * ⟪-ν, x - z⟫_ℝ := by
    have hgrad : fderiv ℝ φ z (x - z) = ⟪g₀, x - z⟫_ℝ := by simp [g₀, gradient]
    have hg0_eq : g₀ = (-‖g₀‖) • ν := by
      rw [hν_eq, smul_neg, neg_smul, neg_neg, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.mpr hg₀_ne), one_smul]
    rw [hgrad, hg0_eq, real_inner_smul_left, inner_neg_left]
    simp [norm_smul, hν_norm]
  have hxz_pos : 0 < ‖x - z‖ := by
    by_contra h0
    have hxz0 : x = z :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _)))
    rw [hxz0, mem_ball, dist_eq_norm, sub_sub_cancel, norm_smul, Real.norm_of_nonneg hr₁.le,
      hν_norm, mul_one] at hx
    exact lt_irrefl _ hx
  have hr₁_ub : 2 * r₁ * ((K : ℝ) + 1 / 4) < ‖g₀‖ := by
    have h1 := min_le_right (δ / 3) (‖g₀‖ / (4 * (K : ℝ) + 1))
    have heq : 2 * (‖g₀‖ / (4 * (K : ℝ) + 1)) * ((K : ℝ) + 1 / 4) = ‖g₀‖ / 2 := by
      field_simp [show (0 : ℝ) < 4 * (K : ℝ) + 1 by positivity]; ring
    calc 2 * r₁ * ((K : ℝ) + 1 / 4)
        ≤ 2 * (‖g₀‖ / (4 * (K : ℝ) + 1)) * ((K : ℝ) + 1 / 4) := by gcongr
      _ = ‖g₀‖ / 2 := heq
      _ < ‖g₀‖ := by linarith [norm_pos_iff.mpr hg₀_ne]
  have hpos_prod : 0 < ‖g₀‖ * ⟪-ν, x - z⟫_ℝ - (K : ℝ) * ‖x - z‖ ^ 2 := by
    have h1 : ‖x - z‖ ^ 2 / (2 * r₁) < ⟪-ν, x - z⟫_ℝ := (div_lt_iff₀' (by positivity)).mpr hinner_lb
    have h2 : (K : ℝ) * (2 * r₁) < ‖g₀‖ := by linarith
    calc 0 < ‖x - z‖ ^ 2 * (‖g₀‖ / (2 * r₁) - (K : ℝ)) :=
          mul_pos (sq_pos_of_pos hxz_pos)
            (sub_pos.mpr ((lt_div_iff₀ (by positivity)).mpr (by linarith)))
      _ = ‖g₀‖ * (‖x - z‖ ^ 2 / (2 * r₁)) - (K : ℝ) * ‖x - z‖ ^ 2 := by ring
      _ < ‖g₀‖ * ⟪-ν, x - z⟫_ℝ - (K : ℝ) * ‖x - z‖ ^ 2 := by gcongr
  linarith [hlin_eq]

private lemma deriv_nonneg_of_isMaxOn_Icc {g : ℝ → ℝ} {T t : ℝ} (ht : t ∈ Set.Ioc 0 T)
    (hdiff : DifferentiableAt ℝ g t) (hmax : ∀ s ∈ Set.Icc 0 T, g s ≤ g t) :
    0 ≤ deriv g t := by
  have htend : Tendsto (fun h : ℝ ↦ h⁻¹ * (g (t + h) - g t)) (𝓝[<] (0 : ℝ)) (𝓝 (deriv g t)) := by
    simpa [smul_eq_mul] using hdiff.hasDerivAt.tendsto_slope_zero_left
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr ht.1)] with h hh
  have hmem : t + h ∈ Set.Icc 0 T := ⟨by linarith [hh.1], by linarith [ht.2, hh.2]⟩
  exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.mpr hh.2.le) (sub_nonpos.mpr (hmax _ hmem))

private lemma hasFDerivAt_barrier_exp (μ : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-μ * ‖w - y‖ ^ 2))
      ((-2 * μ * Real.exp (-μ * ‖x - y‖ ^ 2)) • innerSL ℝ (x - y)) x := by
  have hsq : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ ‖w - y‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ (x - y)) x := by
    simpa using ((hasFDerivAt_id x).sub_const y).norm_sq
  have harg : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin n) ↦ -μ * ‖w - y‖ ^ 2)
      ((-2 * μ) • innerSL ℝ (x - y)) x :=
    (hsq.const_mul (-μ)).congr_fderiv (by ext v; simp; ring)
  simpa [smul_smul, mul_comm] using harg.exp

private lemma laplacian_barrier_exp (μ : ℝ) (y x : EuclideanSpace ℝ (Fin n)) :
    Laplacian.laplacian (fun w : EuclideanSpace ℝ (Fin n) ↦ Real.exp (-μ * ‖w - y‖ ^ 2)) x =
      Real.exp (-μ * ‖x - y‖ ^ 2) * (4 * μ ^ 2 * ‖x - y‖ ^ 2 - 2 * (n : ℝ) * μ) := by
  let φ : EuclideanSpace ℝ (Fin n) → ℝ := fun w ↦ Real.exp (-μ * ‖w - y‖ ^ 2)
  let inSL : EuclideanSpace ℝ (Fin n) →L[ℝ] (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) := innerSL ℝ
  have hfd : fderiv ℝ φ = fun w ↦ (-2 * μ * φ w) • inSL (w - y) :=
    funext fun w ↦ (hasFDerivAt_barrier_exp μ y w).fderiv
  have hf1 : ∀ w, HasFDerivAt φ ((-2 * μ * φ w) • innerSL ℝ (w - y)) w :=
    fun w ↦ hasFDerivAt_barrier_exp μ y w
  have h2 : HasFDerivAt (fderiv ℝ φ)
      ((-2 * μ * φ x) • inSL.comp (ContinuousLinearMap.id ℝ _) +
        ((-2 * μ) • ((-2 * μ * φ x) • innerSL ℝ (x - y))).smulRight (inSL (x - y))) x :=
    (((hf1 x).const_mul (-2 * μ)).smul
      (inSL.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y))).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by dsimp; exact congrFun hfd w)
  rw [TauCeti.laplacian_eq_traceL, h2.fderiv, TauCeti.traceL_apply]
  let e := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin n))
  have hnorm_sq : ∑ i, ⟪x - y, e i⟫_ℝ ^ 2 = ‖x - y‖ ^ 2 := by
    simpa [real_inner_comm (x - y), Real.norm_eq_abs, sq_abs] using
      (e.sum_sq_norm_inner_right (x - y))
  have hsum_one : ∑ _i : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))), (1 : ℝ) = (n : ℝ) := by
    simp
  calc ∑ i, (((-2 * μ * φ x) • inSL.comp (ContinuousLinearMap.id ℝ _) +
          ((-2 * μ) • ((-2 * μ * φ x) • innerSL ℝ (x - y))).smulRight
            (inSL (x - y))) (e i)) (e i)
      = ∑ i, (-2 * μ * φ x * ⟪e i, e i⟫_ℝ + 4 * μ ^ 2 * φ x * ⟪x - y, e i⟫_ℝ ^ 2) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul, inSL]
          rw [show ((innerSL ℝ (e i)) (e i) : ℝ) = ⟪e i, e i⟫_ℝ from rfl,
            show ((innerSL ℝ (x - y)) (e i) : ℝ) = ⟪x - y, e i⟫_ℝ from rfl]
          ring_nf
    _ = -2 * μ * φ x * (∑ i, ⟪e i, e i⟫_ℝ) + 4 * μ ^ 2 * φ x * (∑ i, ⟪x - y, e i⟫_ℝ ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ = -2 * μ * φ x * (n : ℝ) + 4 * μ ^ 2 * φ x * ‖x - y‖ ^ 2 := by
          have hii : ∀ i, ⟪e i, e i⟫_ℝ = 1 := fun i ↦ by
            rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
          simp_rw [hii, hsum_one, hnorm_sq]
    _ = φ x * (4 * μ ^ 2 * ‖x - y‖ ^ 2 - 2 * (n : ℝ) * μ) := by ring

/-- Classical parabolic Neumann maximum principle on bounded `C^{2,α}` domains. -/
theorem le_of_isClassicalParabolicNeumannSol {n : ℕ} (hn : 0 < n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {α : NNReal}
    (hΩ : TauCeti.PDE.IsC2AlphaDomain hn Ω α) {T : ℝ}
    {f g : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {u₀ : EuclideanSpace ℝ (Fin n) → ℝ}
    {u : EuclideanSpace ℝ (Fin n) × ℝ → ℝ} {M : ℝ}
    (hsol : IsClassicalParabolicNeumannSol n hn Ω T f g u₀ u)
    (hf : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, f (x, t) ≤ 0)
    (hg : ∀ z ∈ frontier Ω, ∀ t ∈ Set.Ioc 0 T, g (z, t) ≤ 0)
    (hu₀ : ∀ x ∈ closure Ω, u₀ x ≤ M) :
    ∀ x ∈ closure Ω, ∀ t ∈ Set.Icc 0 T, u (x, t) ≤ M := by
  rw [isClassicalParabolicNeumannSol_iff] at hsol
  rcases hsol with ⟨hT, hu_cont, hpde, hbc, hu_init⟩
  have hw_le_M : ∀ ε > 0, ∀ x ∈ closure Ω, ∀ t ∈ Set.Icc 0 T, u (x, t) - ε * t ≤ M := by
    intro ε hε x hx t ht
    let S_dom : Set (EuclideanSpace ℝ (Fin n) × ℝ) := closure Ω ×ˢ Set.Icc 0 T
    let w : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ u p - ε * p.2
    have hw_cont : ContinuousOn w S_dom :=
      hu_cont.sub (continuous_const.mul continuous_snd).continuousOn
    have hS_comp : IsCompact S_dom := hΩ.isCompact_closure.prod isCompact_Icc
    have hS_ne : S_dom.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
      exact ⟨(x₀, 0), subset_closure hx₀, left_mem_Icc.mpr hT.le⟩
    obtain ⟨p₀, hp₀, hp₀_max⟩ := hS_comp.exists_isMaxOn hS_ne hw_cont
    let M₀ : ℝ := w p₀
    have hM₀_le : M₀ ≤ M := by
      by_contra hM₀
      push Not at hM₀
      have hint_strict : ∀ x ∈ Ω, ∀ t ∈ Set.Ioc 0 T, w (x, t) < M₀ := by
        intro x hx t ht
        refine lt_of_le_of_ne (hp₀_max ⟨subset_closure hx, Set.Ioc_subset_Icc_self ht⟩) ?_
        intro heq
        obtain ⟨hcd, hdiff_t, heq_pde⟩ := hpde x hx t ht
        have hcd_w : ContDiffAt ℝ 2 (fun y ↦ w (y, t)) x := by
          simpa [w] using hcd.sub contDiffAt_const
        obtain ⟨U, hU_open, hU_mem, hU_cd⟩ := hcd_w.contDiffOn' (m := 2) le_rfl (by simp)
        have hlmax : IsLocalMax (fun y ↦ w (y, t)) x := by
          refine Filter.eventually_of_mem (hΩ.isOpen.mem_nhds hx) fun y hy ↦ ?_
          calc w (y, t) ≤ M₀ := hp₀_max ⟨subset_closure hy, Set.Ioc_subset_Icc_self ht⟩
            _ = w (x, t) := heq.symm
        have hlap : Laplacian.laplacian (fun y ↦ u (y, t)) x ≤ 0 := by
          have h1 := laplacian_nonpos_of_isLocalMax hU_open hU_mem (by simpa using hU_cd) hlmax
          have hsub : (fun y ↦ w (y, t)) = (fun y ↦ u (y, t)) - fun _ ↦ ε * t := rfl
          rwa [hsub, hcd.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const,
            Pi.zero_apply, sub_zero] at h1
        have hdt : 0 ≤ deriv (fun s ↦ u (x, s)) t - ε := by
          have hdiff_w : DifferentiableAt ℝ (fun s ↦ u (x, s) - ε * s) t :=
            hdiff_t.sub (differentiableAt_id.const_mul ε)
          have hd_eq : deriv (fun s ↦ u (x, s) - ε * s) t = deriv (fun s ↦ u (x, s)) t - ε := by
            have hsub_eq : (fun s ↦ u (x, s) - ε * s) = (fun s ↦ u (x, s)) - fun s ↦ ε * s := rfl
            rw [hsub_eq]
            simpa using (hdiff_t.hasDerivAt.sub ((hasDerivAt_id t).const_mul ε)).deriv
          rw [← hd_eq]
          exact deriv_nonneg_of_isMaxOn_Icc ht hdiff_w fun s hs ↦ by
            calc u (x, s) - ε * s = w (x, s) := rfl
              _ ≤ M₀ := hp₀_max ⟨subset_closure hx, hs⟩
              _ = w (x, t) := heq.symm
        have hf_nonpos := hf x hx t ht
        linarith
      have hinit_strict : ∀ x ∈ closure Ω, w (x, 0) < M₀ := fun x hx ↦ by
        have h0 : w (x, 0) = u₀ x := by simp [w, hu_init x hx]
        linarith [hu₀ x hx]
      have hp₀_tpos : p₀.2 ∈ Set.Ioc 0 T := by
        refine ⟨lt_of_le_of_ne hp₀.2.1 (fun h0 ↦ ?_), hp₀.2.2⟩
        have heq0 : p₀ = (p₀.1, 0) := Prod.ext rfl h0.symm
        exact (hinit_strict p₀.1 hp₀.1).ne (by rw [← heq0])
      have hp₀_front : p₀.1 ∈ frontier Ω := by
        refine ⟨hp₀.1, fun hzΩ ↦ ?_⟩
        rw [hΩ.isOpen.interior_eq] at hzΩ
        exact (hint_strict p₀.1 hzΩ p₀.2 hp₀_tpos).ne (by simp [M₀])
      let z := p₀.1; let t₀ := p₀.2; let ν := TauCeti.PDE.c1OutwardNormal hn Ω z
      obtain ⟨r₁, hr₁, hball_sub⟩ := exists_interior_ball_of_isC2AlphaDomain hn hΩ hp₀_front
      let y := z - r₁ • ν
      let B : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        (sphere y (r₁ / 2) ×ˢ Set.Icc 0 t₀) ∪ (closedBall y r₁ ×ˢ {(0 : ℝ)})
      have hB_comp : IsCompact B :=
        ((isCompact_sphere y (r₁ / 2)).prod isCompact_Icc).union
          ((isCompact_closedBall y r₁).prod isCompact_singleton)
      have hB_ne : B.Nonempty := ⟨(y, 0), Or.inr ⟨mem_closedBall_self hr₁.le, rfl⟩⟩
      have hB_sub_dom : B ⊆ S_dom := by
        rintro ⟨q, s⟩ (⟨hq, hs⟩ | ⟨hq, rfl⟩)
        · have hqΩ : q ∈ Ω := hball_sub (by rw [mem_ball]; rw [mem_sphere] at hq; linarith)
          exact ⟨subset_closure hqΩ, hs.1, hs.2.trans hp₀_tpos.2⟩
        · have hcl : closedBall y r₁ ⊆ closure Ω :=
            (closure_ball y hr₁.ne').symm ▸ closure_mono hball_sub
          exact ⟨hcl hq, left_mem_Icc.mpr hT.le⟩
      obtain ⟨qB, hqB, hqB_max⟩ := hB_comp.exists_isMaxOn hB_ne (hw_cont.mono hB_sub_dom)
      have hB_lt : w qB < M₀ := by
        rcases hqB with ⟨hq1, hq2⟩ | ⟨hq1, hq2⟩
        · have hqΩ : qB.1 ∈ Ω := hball_sub (by rw [mem_ball]; rw [mem_sphere] at hq1; linarith)
          rcases eq_or_lt_of_le hq2.1 with h0 | hpos
          · rw [← Prod.mk.eta (p := qB), ← h0]; exact hinit_strict qB.1 (subset_closure hqΩ)
          · exact hint_strict qB.1 hqΩ qB.2 ⟨hpos, hq2.2.trans hp₀_tpos.2⟩
        · rw [Set.mem_singleton_iff] at hq2
          rw [← Prod.mk.eta (p := qB), hq2]
          have hcl : closedBall y r₁ ⊆ closure Ω :=
            (closure_ball y hr₁.ne').symm ▸ closure_mono hball_sub
          exact hinit_strict qB.1 (hcl hq1)
      let η : ℝ := M₀ - w qB; have hη : 0 < η := sub_pos.mpr hB_lt
      let μ : ℝ := 2 * (n : ℝ) / r₁ ^ 2 + 1; have hμ : 0 < μ := by positivity
      let φ : EuclideanSpace ℝ (Fin n) → ℝ :=
        fun x ↦ Real.exp (-μ * ‖x - y‖ ^ 2) - Real.exp (-μ * r₁ ^ 2)
      let δ : ℝ := η / 2; have hδ : 0 < δ := half_pos hη
      let ψ : EuclideanSpace ℝ (Fin n) × ℝ → ℝ := fun p ↦ w p + δ * φ p.1
      let K_ann : Set (EuclideanSpace ℝ (Fin n) × ℝ) :=
        (closedBall y r₁ \ ball y (r₁ / 2)) ×ˢ Set.Icc 0 t₀
      have hK_comp : IsCompact K_ann :=
        ((isCompact_closedBall y r₁).diff isOpen_ball).prod isCompact_Icc
      have hz_mem_K : (z, t₀) ∈ K_ann := by
        have hν_norm : ‖ν‖ = 1 :=
          TauCeti.PDE.norm_c1OutwardNormal hΩ.isC11Domain.isC1Domain hp₀_front
        have hzy : ‖z - y‖ = r₁ := by
          rw [show z - y = r₁ • ν by simp [y], norm_smul, Real.norm_of_nonneg hr₁.le, hν_norm,
            mul_one]
        exact ⟨⟨mem_closedBall.mpr (by rw [dist_eq_norm, hzy]),
          by rw [mem_ball, dist_eq_norm, hzy]; linarith⟩, ⟨hp₀_tpos.1.le, le_rfl⟩⟩
      have hK_sub_dom : K_ann ⊆ S_dom := by
        rintro ⟨q, s⟩ ⟨⟨hq, _⟩, hs⟩
        have hcl : closedBall y r₁ ⊆ closure Ω :=
          (closure_ball y hr₁.ne').symm ▸ closure_mono hball_sub
        exact ⟨hcl hq, hs.1, hs.2.trans hp₀_tpos.2⟩
      have hψ_cont : ContinuousOn ψ K_ann :=
        (hw_cont.mono hK_sub_dom).add
          ((continuous_const.mul ((Real.continuous_exp.comp
            (continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2))).sub
            continuous_const)).comp continuous_fst).continuousOn
      obtain ⟨⟨x₁, t₁⟩, hx₁K, hψ_max⟩ := hK_comp.exists_isMaxOn ⟨(z, t₀), hz_mem_K⟩ hψ_cont
      have hφ_z : φ z = 0 := by
        have hν_norm : ‖ν‖ = 1 :=
          TauCeti.PDE.norm_c1OutwardNormal hΩ.isC11Domain.isC1Domain hp₀_front
        have hzy : ‖z - y‖ = r₁ := by
          rw [show z - y = r₁ • ν by simp [y], norm_smul, Real.norm_of_nonneg hr₁.le, hν_norm,
            mul_one]
        simp [φ, hzy]
      have hψ_ge_M₀ : M₀ ≤ ψ (x₁, t₁) := by
        have h := hψ_max hz_mem_K; simpa [ψ, M₀, z, t₀, hφ_z] using h
      have hφ_le_one : ∀ q ∈ closedBall y r₁, φ q ≤ 1 := fun q _ ↦ by
        have h1 : Real.exp (-μ * ‖q - y‖ ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ.le) (sq_nonneg _))
        have h2 : 0 ≤ Real.exp (-μ * r₁ ^ 2) := (Real.exp_pos _).le
        dsimp only [φ]; linarith
      have ht₁_pos : 0 < t₁ := by
        refine lt_of_le_of_ne hx₁K.2.1 fun h0 ↦ ?_
        have hmemB : (x₁, t₁) ∈ B := Or.inr ⟨hx₁K.1.1, by simp [← h0]⟩
        have h1 : ψ (x₁, t₁) ≤ w qB + δ :=
          add_le_add (hqB_max hmemB) (mul_le_of_le_one_right hδ.le (hφ_le_one x₁ hx₁K.1.1))
        have h2 : M₀ ≤ w qB + δ := hψ_ge_M₀.trans h1
        dsimp only [δ, η] at h2; linarith
      have hx₁_gt_half : r₁ / 2 < ‖x₁ - y‖ := by
        refine lt_of_le_of_ne (not_lt.mp (by simpa [mem_ball, dist_eq_norm] using hx₁K.1.2))
          fun heq ↦ ?_
        have hmemB : (x₁, t₁) ∈ B := Or.inl ⟨by simpa [mem_sphere, dist_eq_norm] using heq.symm,
          hx₁K.2⟩
        have h1 : ψ (x₁, t₁) ≤ w qB + δ :=
          add_le_add (hqB_max hmemB) (mul_le_of_le_one_right hδ.le (hφ_le_one x₁ hx₁K.1.1))
        have h2 : M₀ ≤ w qB + δ := hψ_ge_M₀.trans h1
        dsimp only [δ, η] at h2; linarith
      have hx₁_eq_r₁ : ‖x₁ - y‖ = r₁ := by
        refine le_antisymm (by simpa [mem_closedBall, dist_eq_norm] using hx₁K.1.1) ?_
        by_contra hlt; push Not at hlt
        have hx₁Ω : x₁ ∈ Ω := hball_sub (by simpa [mem_ball, dist_eq_norm] using hlt)
        have ht₁_ioc : t₁ ∈ Set.Ioc 0 T := ⟨ht₁_pos, hx₁K.2.2.trans hp₀_tpos.2⟩
        obtain ⟨hcd, hdiff_t, heq_pde⟩ := hpde x₁ hx₁Ω t₁ ht₁_ioc
        have hφ_cd : ContDiff ℝ 2 φ :=
          (Real.contDiff_exp.comp (contDiff_const.mul
            ((contDiff_id.sub contDiff_const).norm_sq ℝ))).sub contDiff_const
        have hψ_cd : ContDiffAt ℝ 2 (fun q ↦ ψ (q, t₁)) x₁ := by
          simpa [ψ, w] using (hcd.sub contDiffAt_const).add (contDiffAt_const.mul hφ_cd.contDiffAt)
        obtain ⟨U, hU_open, hU_mem, hU_cd⟩ := hψ_cd.contDiffOn' (m := 2) le_rfl (by simp)
        have h_ann_open : IsOpen (ball y r₁ \ closedBall y (r₁ / 2)) :=
          isOpen_ball.sdiff isClosed_closedBall
        have hlmax : IsLocalMax (fun q ↦ ψ (q, t₁)) x₁ := by
          refine Filter.eventually_of_mem (h_ann_open.mem_nhds
            ⟨by simpa [mem_ball, dist_eq_norm] using hlt,
              by simpa [mem_closedBall, dist_eq_norm] using hx₁_gt_half⟩) fun q hq ↦ ?_
          exact hψ_max ⟨⟨ball_subset_closedBall hq.1,
            fun hmem ↦ hq.2 (ball_subset_closedBall hmem)⟩, hx₁K.2⟩
        have hlap_ψ := laplacian_nonpos_of_isLocalMax hU_open hU_mem (by simpa using hU_cd) hlmax
        have hlap_φ : 0 < Laplacian.laplacian φ x₁ := by
          have hcd_exp : ContDiffAt ℝ 2 (fun q : EuclideanSpace ℝ (Fin n) ↦
              Real.exp (-μ * ‖q - y‖ ^ 2)) x₁ :=
            (Real.contDiff_exp.comp (contDiff_const.mul
              ((contDiff_id.sub contDiff_const).norm_sq ℝ))).contDiffAt
          have hsub_lap : Laplacian.laplacian φ x₁ =
              Laplacian.laplacian (fun q ↦ Real.exp (-μ * ‖q - y‖ ^ 2)) x₁ := by
            rw [show φ = (fun q ↦ Real.exp (-μ * ‖q - y‖ ^ 2)) - fun _ ↦ Real.exp (-μ * r₁ ^ 2)
                from rfl, hcd_exp.laplacian_sub contDiffAt_const,
              InnerProductSpace.laplacian_const, Pi.zero_apply, sub_zero]
          rw [hsub_lap, laplacian_barrier_exp]
          have hquad : 0 < 4 * μ ^ 2 * ‖x₁ - y‖ ^ 2 - 2 * (n : ℝ) * μ := by
            have h1 : (r₁ / 2) ^ 2 < ‖x₁ - y‖ ^ 2 := by gcongr
            have h2 : 2 * (n : ℝ) < 4 * μ * (r₁ / 2) ^ 2 := by
              dsimp only [μ]; field_simp [hr₁.ne']; nlinarith [sq_pos_of_pos hr₁]
            nlinarith
          exact mul_pos (Real.exp_pos _) hquad
        have hlap_u :
            Laplacian.laplacian (fun q ↦ u (q, t₁)) x₁ + δ * Laplacian.laplacian φ x₁ ≤ 0 := by
          have h1 : (fun q ↦ ψ (q, t₁)) = (fun q ↦ u (q, t₁) - ε * t₁) + fun q ↦ δ * φ q := rfl
          have hcd1 : ContDiffAt ℝ 2 (fun q ↦ u (q, t₁) - ε * t₁) x₁ := hcd.sub contDiffAt_const
          have hcd2 : ContDiffAt ℝ 2 (fun q ↦ δ * φ q) x₁ := contDiffAt_const.mul hφ_cd.contDiffAt
          rw [h1, hcd1.laplacian_add hcd2, show (fun q ↦ u (q, t₁) - ε * t₁) =
              (fun q ↦ u (q, t₁)) - fun _ ↦ ε * t₁ from rfl,
            hcd.laplacian_sub contDiffAt_const, InnerProductSpace.laplacian_const, Pi.zero_apply,
            sub_zero, show (fun q ↦ δ * φ q) = δ • φ from rfl,
            InnerProductSpace.laplacian_smul δ hφ_cd.contDiffAt] at hlap_ψ
          simpa [smul_eq_mul] using hlap_ψ
        have hdt : 0 ≤ deriv (fun s ↦ u (x₁, s)) t₁ - ε := by
          have hdiff_ψ : DifferentiableAt ℝ (fun s ↦ (u (x₁, s) - ε * s) + δ * φ x₁) t₁ :=
            (hdiff_t.sub (differentiableAt_id.const_mul ε)).add (differentiableAt_const _)
          have hd_eq : deriv (fun s ↦ (u (x₁, s) - ε * s) + δ * φ x₁) t₁ =
              deriv (fun s ↦ u (x₁, s)) t₁ - ε := by
            have heq_f : (fun s ↦ (u (x₁, s) - ε * s) + δ * φ x₁) =
                ((fun s ↦ u (x₁, s)) - fun s ↦ ε * s) + fun _ ↦ δ * φ x₁ := rfl
            rw [heq_f]
            simpa using ((hdiff_t.hasDerivAt.sub ((hasDerivAt_id t₁).const_mul ε)).add
              (hasDerivAt_const t₁ (δ * φ x₁))).deriv
          rw [← hd_eq]
          exact deriv_nonneg_of_isMaxOn_Icc ⟨ht₁_pos, hx₁K.2.2⟩ hdiff_ψ fun s hs ↦
            hψ_max ⟨hx₁K.1, hs⟩
        have hf_nonpos := hf x₁ hx₁Ω t₁ ht₁_ioc
        nlinarith
      have hφ_x₁ : φ x₁ = 0 := by simp [φ, hx₁_eq_r₁]
      have hψ_eq_M₀ : ψ (x₁, t₁) = M₀ :=
        le_antisymm (by calc ψ (x₁, t₁) = w (x₁, t₁) := by simp [ψ, hφ_x₁]
          _ ≤ M₀ := hp₀_max (hK_sub_dom hx₁K)) hψ_ge_M₀
      have hψ_max_z : ∀ p ∈ K_ann, ψ p ≤ ψ (z, t₀) := fun p hp ↦ by
        calc ψ p ≤ ψ (x₁, t₁) := hψ_max hp
          _ = M₀ := hψ_eq_M₀
          _ = ψ (z, t₀) := by simp [ψ, M₀, z, t₀, hφ_z]
      have hray : ∀ r ∈ Set.Ioo (0 : ℝ) (r₁ / 2), ψ (z - r • ν, t₀) ≤ ψ (z, t₀) :=
        fun r hr ↦ by
          have hν_norm : ‖ν‖ = 1 :=
            TauCeti.PDE.norm_c1OutwardNormal hΩ.isC11Domain.isC1Domain hp₀_front
          have hsub_eq : (z - r • ν) - y = (r₁ - r) • ν := by
            dsimp only [y]
            calc (z - r • ν) - (z - r₁ • ν) = r₁ • ν - r • ν := by abel
              _ = (r₁ - r) • ν := (sub_smul _ _ _).symm
          have hdist : ‖(z - r • ν) - y‖ = r₁ - r := by
            rw [hsub_eq, norm_smul, Real.norm_of_nonneg (by linarith [hr.2]), hν_norm, mul_one]
          exact hψ_max_z (z - r • ν, t₀)
            ⟨⟨by rw [mem_closedBall, dist_eq_norm, hdist]; linarith [hr.1],
            by rw [mem_ball, dist_eq_norm, hdist]; linarith [hr.2]⟩,
            ⟨hp₀_tpos.1.le, le_rfl⟩⟩
      have hbc_z := hbc z hp₀_front t₀ hp₀_tpos
      have hφ_ray_deriv : HasDerivAt (fun r : ℝ ↦ φ (z - r • ν))
          (2 * μ * r₁ * Real.exp (-μ * r₁ ^ 2)) 0 := by
        have hsub_y : ∀ r : ℝ, (z - r • ν) - y = (r₁ - r) • ν := fun r ↦ by
          dsimp only [y]
          calc (z - r • ν) - (z - r₁ • ν) = r₁ • ν - r • ν := by abel
            _ = (r₁ - r) • ν := (sub_smul _ _ _).symm
        have hν_norm : ‖ν‖ = 1 :=
          TauCeti.PDE.norm_c1OutwardNormal hΩ.isC11Domain.isC1Domain hp₀_front
        have hnorm_sq : ∀ r : ℝ, ‖(z - r • ν) - y‖ ^ 2 = (r₁ - r) ^ 2 := fun r ↦ by
          rw [hsub_y r, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, hν_norm, one_pow, mul_one]
        have heq_φ : (fun r : ℝ ↦ φ (z - r • ν)) =
            fun r ↦ Real.exp (-μ * (r₁ - r) ^ 2) - Real.exp (-μ * r₁ ^ 2) := by
          ext r; simp only [φ, hnorm_sq r]
        rw [heq_φ]
        have h1 : HasDerivAt (fun r : ℝ ↦ r₁ - r) (-1) 0 := (hasDerivAt_id 0).const_sub r₁
        have h2 : HasDerivAt (fun r : ℝ ↦ -μ * (r₁ - r) ^ 2) (2 * μ * r₁) 0 :=
          ((h1.pow 2).const_mul (-μ)).congr_deriv (by ring_nf)
        exact ((h2.exp.sub_const (Real.exp (-μ * r₁ ^ 2))).congr_deriv (by ring_nf))
      have hψ_ray_deriv : HasDerivWithinAt (fun r : ℝ ↦ ψ (z - r • ν, t₀))
          (-g (z, t₀) + δ * (2 * μ * r₁ * Real.exp (-μ * r₁ ^ 2))) (Set.Ici 0) 0 := by
        have h1 : HasDerivWithinAt (fun r : ℝ ↦ u (z - r • ν, t₀) - ε * t₀) (-g (z, t₀))
            (Set.Ici 0) 0 := by simpa using hbc_z.sub_const (ε * t₀)
        have h2 : HasDerivWithinAt (fun r : ℝ ↦ δ * φ (z - r • ν))
            (δ * (2 * μ * r₁ * Real.exp (-μ * r₁ ^ 2))) (Set.Ici 0) 0 :=
          (hφ_ray_deriv.const_mul δ).hasDerivWithinAt
        exact h1.add h2
      have hslope_nonpos : -g (z, t₀) + δ * (2 * μ * r₁ * Real.exp (-μ * r₁ ^ 2)) ≤ 0 := by
        have htend : Tendsto (fun r : ℝ ↦ r⁻¹ * (ψ (z - r • ν, t₀) - ψ (z, t₀)))
            (𝓝[>] (0 : ℝ))
            (𝓝 (-g (z, t₀) + δ * (2 * μ * r₁ * Real.exp (-μ * r₁ ^ 2)))) := by
          have hs : Tendsto (slope (fun r ↦ ψ (z - r • ν, t₀)) 0) (𝓝[>] (0 : ℝ))
              (𝓝 (-g (z, t₀) + δ * (2 * μ * r₁ * Real.exp (-μ * r₁ ^ 2)))) :=
            (hasDerivWithinAt_iff_tendsto_slope.mp hψ_ray_deriv).mono_left
              (nhdsWithin_mono 0 fun r hr ↦ ⟨hr.le, hr.ne'⟩)
          exact hs.congr fun r ↦ by simp [slope_def_module]
        refine le_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsGT (half_pos hr₁)] with r hr
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr.1.le) (sub_nonpos.mpr (hray r hr))
      have hg_nonpos := hg z hp₀_front t₀ hp₀_tpos
      have hpos_term : 0 < δ * (2 * μ * r₁ * Real.exp (-μ * r₁ ^ 2)) := by positivity
      linarith
    calc u (x, t) - ε * t = w (x, t) := rfl
      _ ≤ M₀ := hp₀_max ⟨hx, ht⟩
      _ ≤ M := hM₀_le
  intro x hx t ht
  by_contra hlt
  push Not at hlt
  have ht_nn : 0 ≤ t := ht.1
  let ε : ℝ := (u (x, t) - M) / (2 * (t + 1))
  have hε : 0 < ε := div_pos (sub_pos.mpr hlt) (by positivity)
  have hbound := hw_le_M ε hε x hx t ht
  have h1 : ε * t < u (x, t) - M := by
    dsimp only [ε]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [sub_pos.mpr hlt]
  linarith

end ParabolicMaximumPrinciple

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end

