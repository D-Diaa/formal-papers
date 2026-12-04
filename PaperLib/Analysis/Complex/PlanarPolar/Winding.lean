module

public import PaperLib.Analysis.Complex.PlanarPolar.Integral
public import TauCeti.Analysis.Contour.Winding.AbsolutelyContinuous.Jordan

import PaperLib.Topology.BorsukUlam.InvarianceDomain
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Polar Annulus Winding, Jordan Sign Rigidity, and Angular Phase Integrals

Topological and analytic winding theory for orientation-preserving planar annulus homeomorphisms in
`ℂ`, connecting `TauCeti.Contour.jordanSign` and `TauCeti.Contour.windingNumber` along concentric
circles to circular and annular integrals of `PaperLib.Complex.angularPhaseDeriv`.

Given `0 < r₁ < r₂`, `0 < R₁ < R₂`, and a continuous bijection `h` from
`Complex.closedAnnulusZero r₁ r₂` onto `Complex.closedAnnulusZero R₁ R₂` mapping
`Metric.sphere 0 r₁` into `Metric.sphere 0 R₁` and `Metric.sphere 0 r₂` into `Metric.sphere 0 R₂`:
1. Compactness and Euclidean invariance of domain upgrade `h` to a bijection between the open
   annuli and identify `h '' sphere 0 r₁ = sphere 0 R₁` and `h '' sphere 0 r₂ = sphere 0 R₂`.
2. For each `t ∈ Set.Ioo r₁ r₂`, `C_t = h '' sphere 0 t` is a planar Jordan curve strictly
   enclosing `sphere 0 R₁` and strictly enclosed by `sphere 0 R₂`, with `h '' openAnnulusZero r₁ t`
   and `0` inside `TauCeti.jordanInside C_t`.
3. When `h` is `C¹` on `openAnnulusZero r₁ r₂` with `0 ≤ Complex.complexJacobian h`, the inverse
   function theorem at a point of positive Jacobian forces `jordanSign = 1`, `windingNumber = 1`,
   and `∫ θ in 0..2π, angularPhaseDeriv h (t * e^{iθ}) = 2π / t` for every `t ∈ Set.Ioo r₁ r₂` by
   continuity across the connected interval `Set.Ioo r₁ r₂`.
4. Polar Fubini integration yields `∫ z in openAnnulusZero r₁ r₂, angularPhaseDeriv h z / ‖z‖ =
   2π log (r₂ / r₁)`.

## Main results

- **Interior & boundary bijections**:
  `PaperLib.Complex.bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero`,
  `PaperLib.Complex.image_sphere_inner`, `PaperLib.Complex.image_sphere_outer`,
  `PaperLib.Complex.bijOn_sphere_inner`, `PaperLib.Complex.bijOn_sphere_outer`.
- **Jordan enclosure & origin separation**:
  `PaperLib.Complex.image_comp_ofReal_mul_exp_uIcc`,
  `PaperLib.Complex.isJordanCurve_image_sphere_of_mem_Ioo`,
  `PaperLib.Complex.jordanStrictlyEncloses_sphere_image_sphere_of_mem_Ioo`,
  `PaperLib.Complex.jordanStrictlyEncloses_image_sphere_sphere_of_mem_Ioo`,
  `PaperLib.Complex.image_openAnnulusZero_inner_subset_jordanInside`,
  `PaperLib.Complex.image_openAnnulusZero_outer_subset_jordanOutside`,
  `PaperLib.Complex.zero_mem_jordanInside_image_sphere_of_mem_Ioo`,
  `PaperLib.Complex.zero_mem_filledHull_sdiff_polarCircle`.
- **Jordan sign, winding number & circular phase integral**:
  `PaperLib.Complex.mul_intervalIntegral_angularPhaseDeriv_circle_eq_two_pi_mul_jordanSign`,
  `PaperLib.Complex.continuousOn_mul_intervalIntegral_angularPhaseDeriv_circle`,
  `PaperLib.Complex.jordanSign_polarCircle_eq_one`,
  `PaperLib.Complex.windingNumber_polarCircle_zero_eq_one`,
  `PaperLib.Complex.mul_intervalIntegral_angularPhaseDeriv_circle`,
  `PaperLib.Complex.intervalIntegral_angularPhaseDeriv_circle`.
- **Annulus-integrated angular phase identity & witnesses**:
  `PaperLib.Complex.integrableOn_openAnnulusZero_angularPhaseDeriv_div_norm`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_angularPhaseDeriv_div_norm`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_one_angularPhaseDeriv_div_norm`,
  `PaperLib.Complex.angularPhaseDeriv_conj`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_angularPhaseDeriv_id_one_two`,
  `PaperLib.Complex.setIntegral_openAnnulusZero_angularPhaseDeriv_conj_one_two`.

## References

- L. V. Ahlfors, *Lectures on Quasiconformal Mappings*, AMS, 2006, DOI `10.1090/ulect/038`.
- K. Astala, T. Iwaniec, and G. Martin, *Elliptic Partial Differential Equations and Quasiconformal
  Mappings in the Plane*, Princeton Univ. Press, 2008, DOI `10.1515/9781400830114`.
- J. Kauhanen, P. Koskela, and J. Malý, *Arch. Ration. Mech. Anal.* 160 (2001), 135–151, DOI
  `10.1007/s002050100162`.
- T. Iwaniec, P. Koskela, and J. Onninen, *Invent. Math.* 144 (2001), 507–531, DOI
  `10.1007/s002220100130`.
-/

public section

open Complex Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace PaperLib.Complex

/-! ### 1. Interior and boundary circle bijections for closed-annulus homeomorphisms -/

section AnnulusBoundaryAndInterior

/-- Any continuous bijection between concentric closed annuli `closedAnnulusZero r₁ r₂` and
`closedAnnulusZero R₁ R₂` (`0 < r₁`, `0 < R₁`) restricts to a bijection between the open annuli
`openAnnulusZero r₁ r₂` and `openAnnulusZero R₁ R₂`. -/
theorem bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂)) :
    BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂) := by
  classical
  have hsub_r := openAnnulusZero_subset_closedAnnulusZero r₁ r₂
  have hsub_R := openAnnulusZero_subset_closedAnnulusZero R₁ R₂
  have hinj_op : InjOn h (openAnnulusZero r₁ r₂) := hbij.injOn.mono hsub_r
  have hopen_img : IsOpen (h '' openAnnulusZero r₁ r₂) :=
    isOpen_image_of_continuousOn_injOn (isOpen_openAnnulusZero r₁ r₂) (hh_cont.mono hsub_r) hinj_op
  have hmaps_op : MapsTo h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂) := by
    rw [mapsTo_iff_image_subset, ← interior_closedAnnulusZero hR₁ R₂]
    exact interior_maximal (hbij.image_eq ▸ image_mono hsub_r) hopen_img
  refine ⟨hmaps_op, hinj_op, fun w hw ↦ ?_⟩
  have : CompactSpace ↥(closedAnnulusZero r₁ r₂) :=
    isCompact_iff_compactSpace.mp (isCompact_closedAnnulusZero r₁ r₂)
  let e : ↥(closedAnnulusZero r₁ r₂) ≃ₜ ↥(closedAnnulusZero R₁ R₂) :=
    Continuous.homeoOfEquivCompactToT2 (f := hbij.equiv) (hh_cont.mapsToRestrict hbij.mapsTo)
  let g : ℂ → ℂ := fun u ↦ if hu : u ∈ closedAnnulusZero R₁ R₂ then (e.symm ⟨u, hu⟩ : ℂ) else 0
  have hg_eq : ∀ u (hu : u ∈ closedAnnulusZero R₁ R₂), g u = (e.symm ⟨u, hu⟩ : ℂ) :=
    fun u hu ↦ by dsimp only [g]; split_ifs; rfl
  have hg_cont : ContinuousOn g (openAnnulusZero R₁ R₂) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hdom : (openAnnulusZero R₁ R₂).domRestrict g =
        fun u ↦ (e.symm ⟨u.1, hsub_R u.2⟩ : ℂ) := funext fun u ↦ hg_eq u.1 (hsub_R u.2)
    rw [hdom]
    exact continuous_subtype_val.comp (e.symm.continuous.comp (continuous_subtype_val.subtype_mk _))
  have hg_inj : InjOn g (openAnnulusZero R₁ R₂) := fun u₁ hu₁ u₂ hu₂ heq ↦
    congrArg Subtype.val
      (e.symm.injective (Subtype.ext (hg_eq u₁ (hsub_R hu₁) ▸ hg_eq u₂ (hsub_R hu₂) ▸ heq)))
  have hg_sub : g '' openAnnulusZero R₁ R₂ ⊆ openAnnulusZero r₁ r₂ := by
    rw [← interior_closedAnnulusZero hr₁ r₂]
    refine interior_maximal ?_
      (isOpen_image_of_continuousOn_injOn (isOpen_openAnnulusZero R₁ R₂) hg_cont hg_inj)
    rintro _ ⟨u, hu, rfl⟩; rw [hg_eq u (hsub_R hu)]; exact (e.symm ⟨u, hsub_R hu⟩).2
  have hgw_op : g w ∈ openAnnulusZero r₁ r₂ := hg_sub ⟨w, hw, rfl⟩
  refine ⟨g w, hgw_op, ?_⟩
  have hsub_eq : (⟨g w, hsub_r hgw_op⟩ : ↥(closedAnnulusZero r₁ r₂)) = e.symm ⟨w, hsub_R hw⟩ :=
    Subtype.ext (hg_eq w (hsub_R hw))
  have happ := congrArg Subtype.val (e.apply_symm_apply ⟨w, hsub_R hw⟩)
  rwa [← hsub_eq] at happ

private lemma mem_open_or_spheres_of_mem_closedAnnulusZero {r₁ r₂ : ℝ} {z : ℂ}
    (hz : z ∈ closedAnnulusZero r₁ r₂) :
    z ∈ openAnnulusZero r₁ r₂ ∨ z ∈ sphere (0 : ℂ) r₁ ∨ z ∈ sphere (0 : ℂ) r₂ := by
  rw [mem_closedAnnulusZero_iff] at hz
  rcases hz.1.eq_or_lt with h1 | h1
  · exact Or.inr (Or.inl (mem_sphere_zero_iff_norm.mpr h1.symm))
  · rcases hz.2.eq_or_lt with h2 | h2
    · exact Or.inr (Or.inr (mem_sphere_zero_iff_norm.mpr h2))
    · exact Or.inl ⟨h1, h2⟩

/-- Under a continuous bijection between `closedAnnulusZero r₁ r₂` and `closedAnnulusZero R₁ R₂`
(`0 < r₁`, `0 < R₁ < R₂`) mapping `sphere 0 r₁ → sphere 0 R₁` and `sphere 0 r₂ → sphere 0 R₂`,
the image of the inner circle `sphere 0 r₁` is all of `sphere 0 R₁`. -/
theorem image_sphere_inner {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    h '' sphere 0 r₁ = sphere 0 R₁ := by
  have hopen := bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero hr₁ hR₁ hh_cont hbij
  refine Subset.antisymm hmap₁.image_subset fun w hw ↦ ?_
  have hw_norm : ‖w‖ = R₁ := mem_sphere_zero_iff_norm.mp hw
  obtain ⟨z, hz_cl, rfl⟩ := hbij.surjOn ⟨hw_norm.ge, hw_norm.trans_le hR.le⟩
  rcases mem_open_or_spheres_of_mem_closedAnnulusZero hz_cl with hz_op | hz₁ | hz₂
  · exact False.elim ((mem_openAnnulusZero_iff.mp (hopen.mapsTo hz_op)).1.ne' hw_norm)
  · exact ⟨z, hz₁, rfl⟩
  · exact False.elim (hR.ne (hw_norm.symm.trans (mem_sphere_zero_iff_norm.mp (hmap₂ hz₂))))

/-- Under a continuous bijection between `closedAnnulusZero r₁ r₂` and `closedAnnulusZero R₁ R₂`
(`0 < r₁`, `0 < R₁ < R₂`) mapping `sphere 0 r₁ → sphere 0 R₁` and `sphere 0 r₂ → sphere 0 R₂`,
the image of the outer circle `sphere 0 r₂` is all of `sphere 0 R₂`. -/
theorem image_sphere_outer {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁) (hR : R₁ < R₂)
    {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    h '' sphere 0 r₂ = sphere 0 R₂ := by
  have hopen := bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero hr₁ hR₁ hh_cont hbij
  refine Subset.antisymm hmap₂.image_subset fun w hw ↦ ?_
  have hw_norm : ‖w‖ = R₂ := mem_sphere_zero_iff_norm.mp hw
  obtain ⟨z, hz_cl, rfl⟩ := hbij.surjOn ⟨hR.le.trans hw_norm.symm.le, hw_norm.le⟩
  rcases mem_open_or_spheres_of_mem_closedAnnulusZero hz_cl with hz_op | hz₁ | hz₂
  · exact False.elim ((mem_openAnnulusZero_iff.mp (hopen.mapsTo hz_op)).2.ne hw_norm)
  · exact False.elim (hR.ne ((mem_sphere_zero_iff_norm.mp (hmap₁ hz₁)).symm.trans hw_norm))
  · exact ⟨z, hz₂, rfl⟩

/-- Bijection on the inner boundary circle `sphere 0 r₁ → sphere 0 R₁` (`0 < r₁ ≤ r₂`,
`0 < R₁ < R₂`). -/
theorem bijOn_sphere_inner {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    BijOn h (sphere 0 r₁) (sphere 0 R₁) :=
  ⟨hmap₁, hbij.injOn.mono fun _ hz ↦ mem_closedAnnulusZero_iff.mpr
      ⟨(mem_sphere_zero_iff_norm.mp hz).ge, (mem_sphere_zero_iff_norm.mp hz).le.trans hr⟩,
    (image_sphere_inner hr₁ hR₁ hR hh_cont hbij hmap₁ hmap₂).symm.subset⟩

/-- Bijection on the outer boundary circle `sphere 0 r₂ → sphere 0 R₂` (`0 < r₁ ≤ r₂`,
`0 < R₁ < R₂`). -/
theorem bijOn_sphere_outer {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    BijOn h (sphere 0 r₂) (sphere 0 R₂) :=
  ⟨hmap₂, hbij.injOn.mono fun _ hz ↦ mem_closedAnnulusZero_iff.mpr
      ⟨hr.trans (mem_sphere_zero_iff_norm.mp hz).ge, (mem_sphere_zero_iff_norm.mp hz).le⟩,
    (image_sphere_outer hr₁ hR₁ hR hh_cont hbij hmap₁ hmap₂).symm.subset⟩

end AnnulusBoundaryAndInterior

/-! ### 2. Jordan enclosure and origin separation of concentric circle images -/

section JordanCircleSeparation

private lemma eq_circleMap_zero (t θ : ℝ) : (t : ℂ) * exp ((θ : ℂ) * I) = circleMap 0 t θ := by
  simp [circleMap]

private lemma norm_ofReal_mul_exp_of_pos {t : ℝ} (ht : 0 < t) (θ : ℝ) :
    ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ = t := by
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos ht, norm_exp_ofReal_mul_I, mul_one]

/-- For `0 < t`, the trace of `θ ↦ h (t * exp (θ * I))` over `uIcc 0 (2 * π)` is `h '' sphere 0 t`.
-/
theorem image_comp_ofReal_mul_exp_uIcc {t : ℝ} (ht : 0 < t) (h : ℂ → ℂ) :
    (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) '' uIcc 0 (2 * Real.pi) =
      h '' sphere (0 : ℂ) t := by
  have himg : (fun θ : ℝ ↦ (t : ℂ) * exp ((θ : ℂ) * I)) '' uIcc 0 (2 * Real.pi) =
      sphere (0 : ℂ) t := by
    simp_rw [eq_circleMap_zero]
    rw [uIcc_of_le Real.two_pi_pos.le, ← zero_add (2 * Real.pi),
      (periodic_circleMap 0 t).image_Icc Real.two_pi_pos 0, range_circleMap, abs_of_pos ht]
  rw [← himg, image_image]

private lemma sphere_subset_openAnnulusZero {r₁ r₂ t : ℝ} (ht : t ∈ Ioo r₁ r₂) :
    sphere (0 : ℂ) t ⊆ openAnnulusZero r₁ r₂ := fun _ hz ↦ by
  rw [mem_openAnnulusZero_iff, mem_sphere_zero_iff_norm.mp hz]; exact ht

/-- For `0 < r₁ < t < r₂`, the concentric circle image `h '' sphere 0 t` under a continuous
injective map on `closedAnnulusZero r₁ r₂` is a planar Jordan curve. -/
theorem isJordanCurve_image_sphere_of_mem_Ioo {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (ht : t ∈ Ioo r₁ r₂)
    {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hinj : InjOn h (closedAnnulusZero r₁ r₂)) :
    TauCeti.IsJordanCurve (h '' sphere (0 : ℂ) t) := by
  have hsub : sphere (0 : ℂ) t ⊆ closedAnnulusZero r₁ r₂ :=
    (sphere_subset_openAnnulusZero ht).trans (openAnnulusZero_subset_closedAnnulusZero r₁ r₂)
  exact (TauCeti.isJordanCurve_sphere 0 (hr₁.trans ht.1)).image (hh_cont.mono hsub) (hinj.mono hsub)

/-- For `0 < r₁ < t < r₂` and `0 < R₁ < R₂`, `h '' sphere 0 t` is strictly enclosed by the outer
target circle `sphere 0 R₂`. -/
theorem jordanStrictlyEncloses_image_sphere_sphere_of_mem_Ioo {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂)) :
    TauCeti.JordanStrictlyEncloses (h '' sphere (0 : ℂ) t) (sphere (0 : ℂ) R₂) := by
  have hopen := bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero hr₁ hR₁ hh_cont hbij
  rw [TauCeti.jordanStrictlyEncloses_iff, TauCeti.jordanInside_sphere 0 (hR₁.trans hR).le]
  rintro _ ⟨z, hz, rfl⟩
  exact mem_ball_zero_iff.mpr
    (mem_openAnnulusZero_iff.mp (hopen.mapsTo (sphere_subset_openAnnulusZero ht hz))).2

private lemma inner_subAnnulus_connected_disjoint_closure {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    IsConnected (h '' openAnnulusZero r₁ t) ∧
      Disjoint (h '' openAnnulusZero r₁ t) (h '' sphere (0 : ℂ) t) ∧
      sphere (0 : ℂ) R₁ ⊆ closure (h '' openAnnulusZero r₁ t) := by
  have hsub_cl : closedAnnulusZero r₁ t ⊆ closedAnnulusZero r₁ r₂ :=
    fun _ hz ↦ ⟨hz.1, hz.2.trans ht.2.le⟩
  have hsub_op : openAnnulusZero r₁ t ⊆ closedAnnulusZero r₁ r₂ :=
    (openAnnulusZero_subset_closedAnnulusZero r₁ t).trans hsub_cl
  refine ⟨(isPlanarAnnulus_openAnnulusZero hr₁ ht.1).isConnected.image h (hh_cont.mono hsub_op),
    Disjoint.image (disjoint_left.mpr fun z hz₁ hz₂ ↦
      (mem_openAnnulusZero_iff.mp hz₁).2.ne (mem_sphere_zero_iff_norm.mp hz₂)) hbij.injOn hsub_op
      ((sphere_subset_openAnnulusZero ht).trans (openAnnulusZero_subset_closedAnnulusZero r₁ r₂)),
    ?_⟩
  rw [← image_sphere_inner hr₁ hR₁ hR hh_cont hbij hmap₁ hmap₂]
  have himg_cl : h '' closure (openAnnulusZero r₁ t) ⊆ closure (h '' openAnnulusZero r₁ t) :=
    (closure_openAnnulusZero hr₁ ht.1 ▸ hh_cont.mono hsub_cl).image_closure
  refine Subset.trans (image_mono fun z hz ↦ ?_) himg_cl
  rw [closure_openAnnulusZero hr₁ ht.1, mem_closedAnnulusZero_iff, mem_sphere_zero_iff_norm.mp hz]
  exact ⟨le_rfl, ht.1.le⟩

/-- For `0 < r₁ < t < r₂` and `0 < R₁ < R₂`, the outer sub-annulus image
`h '' openAnnulusZero t r₂` lies in `TauCeti.jordanOutside (h '' sphere 0 t)`. -/
theorem image_openAnnulusZero_outer_subset_jordanOutside {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    h '' openAnnulusZero t r₂ ⊆ TauCeti.jordanOutside (h '' sphere (0 : ℂ) t) := by
  have ht_pos : 0 < t := hr₁.trans ht.1
  have hR₂_pos : 0 < R₂ := hR₁.trans hR
  set C_t := h '' sphere (0 : ℂ) t
  set W₂ := h '' openAnnulusZero t r₂
  have hCt : TauCeti.IsJordanCurve C_t :=
    isJordanCurve_image_sphere_of_mem_Ioo hr₁ ht hh_cont hbij.injOn
  have hsub_cl : closedAnnulusZero t r₂ ⊆ closedAnnulusZero r₁ r₂ :=
    fun _ hz ↦ ⟨ht.1.le.trans hz.1, hz.2⟩
  have hsub_op : openAnnulusZero t r₂ ⊆ closedAnnulusZero r₁ r₂ :=
    (openAnnulusZero_subset_closedAnnulusZero t r₂).trans hsub_cl
  have hW₂_conn : IsConnected W₂ :=
    (isPlanarAnnulus_openAnnulusZero ht_pos ht.2).isConnected.image h (hh_cont.mono hsub_op)
  have hW₂_disj : Disjoint W₂ C_t :=
    Disjoint.image (disjoint_left.mpr fun z hz₁ hz₂ ↦
      (mem_openAnnulusZero_iff.mp hz₁).1.ne' (mem_sphere_zero_iff_norm.mp hz₂)) hbij.injOn hsub_op
      ((sphere_subset_openAnnulusZero ht).trans (openAnnulusZero_subset_closedAnnulusZero r₁ r₂))
  rcases hCt.subset_jordanInside_or_jordanOutside hW₂_conn.isPreconnected hW₂_disj with
    hW₂_in | hW₂_out
  · exfalso
    have himg_cl : h '' closure (openAnnulusZero t r₂) ⊆ closure W₂ :=
      (closure_openAnnulusZero ht_pos ht.2 ▸ hh_cont.mono hsub_cl).image_closure
    have hC₂_cl : sphere (0 : ℂ) R₂ ⊆ closure W₂ := by
      rw [← image_sphere_outer hr₁ hR₁ hR hh_cont hbij hmap₁ hmap₂]
      refine Subset.trans (image_mono fun z hz ↦ ?_) himg_cl
      rw [closure_openAnnulusZero ht_pos ht.2, mem_closedAnnulusZero_iff,
        mem_sphere_zero_iff_norm.mp hz]
      exact ⟨ht.2.le, le_rfl⟩
    have hCt_C₂ :=
      jordanStrictlyEncloses_image_sphere_sphere_of_mem_Ioo hr₁ hR₁ hR ht hh_cont hbij
    have hH_sub : TauCeti.filledHull C_t ⊆ ball (0 : ℂ) R₂ :=
      TauCeti.jordanInside_sphere (0 : ℂ) hR₂_pos.le ▸
        hCt_C₂.filledHull_subset_jordanInside hCt (TauCeti.isJordanCurve_sphere 0 hR₂_pos)
    have hR₂_mem : (R₂ : ℂ) ∈ sphere (0 : ℂ) R₂ := by
      rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hR₂_pos.le]
    have hR₂_lt : ‖(R₂ : ℂ)‖ < R₂ := mem_ball_zero_iff.mp (hH_sub
      (closure_minimal (hW₂_in.trans (TauCeti.jordanInside_subset_filledHull C_t))
        hCt.isClosed.isClosed_filledHull (hC₂_cl hR₂_mem)))
    rw [norm_real, Real.norm_of_nonneg hR₂_pos.le] at hR₂_lt
    exact lt_irrefl _ hR₂_lt
  · exact hW₂_out

/-- For `0 < r₁ < t < r₂` and `0 < R₁ < R₂`, `h '' sphere 0 t` strictly encloses the inner target
circle `sphere 0 R₁`. -/
theorem jordanStrictlyEncloses_sphere_image_sphere_of_mem_Ioo {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    TauCeti.JordanStrictlyEncloses (sphere (0 : ℂ) R₁) (h '' sphere (0 : ℂ) t) := by
  have hopen := bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero hr₁ hR₁ hh_cont hbij
  have hR₂_pos : 0 < R₂ := hR₁.trans hR
  set C₁ := sphere (0 : ℂ) R₁
  set C_t := h '' sphere (0 : ℂ) t
  have hC₁ : TauCeti.IsJordanCurve C₁ := TauCeti.isJordanCurve_sphere 0 hR₁
  have hCt : TauCeti.IsJordanCurve C_t :=
    isJordanCurve_image_sphere_of_mem_Ioo hr₁ ht hh_cont hbij.injOn
  have hCt_op : C_t ⊆ openAnnulusZero R₁ R₂ := by
    rintro _ ⟨z, hz, rfl⟩; exact hopen.mapsTo (sphere_subset_openAnnulusZero ht hz)
  have hdisj₁ : Disjoint C₁ C_t := disjoint_left.mpr fun w hw₁ hwt ↦
    (mem_openAnnulusZero_iff.mp (hCt_op hwt)).1.ne (mem_sphere_zero_iff_norm.mp hw₁).symm
  rcases hC₁.disjoint_trichotomy hCt hdisj₁ with hencl | hrev | hdisj_hull
  · exact hencl
  · exfalso
    obtain ⟨w, hw⟩ := hCt.nonempty
    have hlt : ‖w‖ < R₁ := mem_ball_zero_iff.mp
      (TauCeti.jordanInside_sphere (0 : ℂ) hR₁.le ▸ TauCeti.jordanStrictlyEncloses_iff.mp hrev hw)
    exact hlt.not_gt (mem_openAnnulusZero_iff.mp (hCt_op hw)).1
  · exfalso
    obtain ⟨hW₁_conn, hW₁_disj, hC₁_cl⟩ :=
      inner_subAnnulus_connected_disjoint_closure hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂
    have hW₁_out : h '' openAnnulusZero r₁ t ⊆ TauCeti.jordanOutside C_t := by
      rcases hCt.subset_jordanInside_or_jordanOutside hW₁_conn.isPreconnected hW₁_disj with
        hW₁_in | hW₁_out
      · exfalso
        have hR₁_mem : (R₁ : ℂ) ∈ C₁ := by
          rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hR₁.le]
        exact disjoint_left.mp hdisj_hull (TauCeti.subset_filledHull hR₁_mem)
          (closure_minimal (hW₁_in.trans (TauCeti.jordanInside_subset_filledHull C_t))
            hCt.isClosed.isClosed_filledHull (hC₁_cl hR₁_mem))
      · exact hW₁_out
    have hW₂_out :=
      image_openAnnulusZero_outer_subset_jordanOutside hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂
    obtain ⟨y, hy⟩ := hCt.jordanInside_nonempty
    have hy_H : y ∈ TauCeti.filledHull C_t := (TauCeti.mem_jordanInside_iff.mp hy).1
    have hy_not_Ct : y ∉ C_t := (TauCeti.mem_jordanInside_iff.mp hy).2
    have hy_lt_R₂ : ‖y‖ < R₂ := by
      have hCt_C₂ :=
        jordanStrictlyEncloses_image_sphere_sphere_of_mem_Ioo hr₁ hR₁ hR ht hh_cont hbij
      exact mem_ball_zero_iff.mp ((TauCeti.jordanInside_sphere (0 : ℂ) hR₂_pos.le ▸
        hCt_C₂.filledHull_subset_jordanInside hCt (TauCeti.isJordanCurve_sphere 0 hR₂_pos)) hy_H)
    have hy_gt_R₁ : R₁ < ‖y‖ := by
      by_contra! hle
      have hy_H₁ : y ∈ TauCeti.filledHull C₁ := by
        rw [TauCeti.filledHull_sphere 0 hR₁.le, mem_closedBall_zero_iff]; exact hle
      exact disjoint_left.mp hdisj_hull hy_H₁ hy_H
    obtain ⟨z, hz_op, rfl⟩ := hopen.surjOn ⟨hy_gt_R₁, hy_lt_R₂⟩
    have hzt_ne : ‖z‖ ≠ t := fun heq ↦ hy_not_Ct ⟨z, mem_sphere_zero_iff_norm.mpr heq, rfl⟩
    have hz_out : h z ∈ TauCeti.jordanOutside C_t := by
      rcases hzt_ne.lt_or_gt with hlt | hgt
      · exact hW₁_out ⟨z, ⟨(mem_openAnnulusZero_iff.mp hz_op).1, hlt⟩, rfl⟩
      · exact hW₂_out ⟨z, ⟨hgt, (mem_openAnnulusZero_iff.mp hz_op).2⟩, rfl⟩
    exact disjoint_left.mp (TauCeti.disjoint_jordanInside_jordanOutside C_t) hy hz_out

/-- For `0 < r₁ < t < r₂` and `0 < R₁ < R₂`, the inner sub-annulus image
`h '' openAnnulusZero r₁ t` lies in `TauCeti.jordanInside (h '' sphere 0 t)`. -/
theorem image_openAnnulusZero_inner_subset_jordanInside {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    h '' openAnnulusZero r₁ t ⊆ TauCeti.jordanInside (h '' sphere (0 : ℂ) t) := by
  set C_t := h '' sphere (0 : ℂ) t
  have hCt : TauCeti.IsJordanCurve C_t :=
    isJordanCurve_image_sphere_of_mem_Ioo hr₁ ht hh_cont hbij.injOn
  obtain ⟨hW₁_conn, hW₁_disj, hC₁_cl⟩ :=
    inner_subAnnulus_connected_disjoint_closure hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂
  rcases hCt.subset_jordanInside_or_jordanOutside hW₁_conn.isPreconnected hW₁_disj with
    hW₁_in | hW₁_out
  · exact hW₁_in
  · exfalso
    have hencl := jordanStrictlyEncloses_sphere_image_sphere_of_mem_Ioo hr₁ hR₁ hR ht hh_cont hbij
      hmap₁ hmap₂
    have hR₁_mem : (R₁ : ℂ) ∈ sphere (0 : ℂ) R₁ := by
      rw [mem_sphere_zero_iff_norm, norm_real, Real.norm_of_nonneg hR₁.le]
    have hcl_mem : (R₁ : ℂ) ∈ closure (TauCeti.jordanOutside C_t) :=
      closure_mono hW₁_out (hC₁_cl hR₁_mem)
    rw [hCt.closure_jordanOutside, mem_compl_iff] at hcl_mem
    exact hcl_mem (TauCeti.jordanStrictlyEncloses_iff.mp hencl hR₁_mem)

/-- For `0 < r₁ < t < r₂` and `0 < R₁ < R₂`, the origin `0` lies in the Jordan inside
`TauCeti.jordanInside (h '' sphere 0 t)`. -/
theorem zero_mem_jordanInside_image_sphere_of_mem_Ioo {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    (0 : ℂ) ∈ TauCeti.jordanInside (h '' sphere (0 : ℂ) t) := by
  have hencl :=
    jordanStrictlyEncloses_sphere_image_sphere_of_mem_Ioo hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂
  have hCt := isJordanCurve_image_sphere_of_mem_Ioo hr₁ ht hh_cont hbij.injOn
  refine hencl.filledHull_subset_jordanInside (TauCeti.isJordanCurve_sphere 0 hR₁) hCt ?_
  rw [TauCeti.filledHull_sphere 0 hR₁.le]
  exact mem_closedBall_self hR₁.le

/-- Parameterized circle form of `zero_mem_jordanInside_image_sphere_of_mem_Ioo` for
`γ θ = h (t * exp (θ * I))` on `uIcc 0 (2 * π)`. -/
theorem zero_mem_filledHull_sdiff_polarCircle {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂)) :
    (0 : ℂ) ∈
      TauCeti.filledHull
          ((fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) '' uIcc 0 (2 * Real.pi)) \
        ((fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) '' uIcc 0 (2 * Real.pi)) := by
  rw [image_comp_ofReal_mul_exp_uIcc (hr₁.trans ht.1) h, ← TauCeti.jordanInside_def]
  exact zero_mem_jordanInside_image_sphere_of_mem_Ioo hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂

end JordanCircleSeparation

/-! ### 3. Jordan sign, winding number `1`, and circular `angularPhaseDeriv` integral -/

section PolarWindingAndCircleIntegral

private lemma contDiff_polarCircle {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (ht : t ∈ Ioo r₁ r₂)
    {h : ℂ → ℂ} (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂)) :
    ContDiff ℝ 1 (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) := by
  have ht_pos : 0 < t := hr₁.trans ht.1
  have hparam : ContDiff ℝ 1 (fun θ : ℝ ↦ (t : ℂ) * exp ((θ : ℂ) * I)) :=
    contDiff_const.mul (Complex.contDiff_exp.comp (ofRealCLM.contDiff.mul contDiff_const))
  rw [contDiff_iff_contDiffAt]
  intro θ
  have hz : (t : ℂ) * exp ((θ : ℂ) * I) ∈ openAnnulusZero r₁ r₂ := by
    rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos ht_pos]; exact ht
  exact (hh_c1.contDiffAt ((isOpen_openAnnulusZero r₁ r₂).mem_nhds hz)).comp θ hparam.contDiffAt

private lemma polarCircle_closed_and_injOn {r₁ r₂ t : ℝ} (hr₁ : 0 < r₁) (ht : t ∈ Ioo r₁ r₂)
    {h : ℂ → ℂ} (hinj : InjOn h (closedAnnulusZero r₁ r₂)) :
    (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) 0 =
        (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) (2 * Real.pi) ∧
      InjOn (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) (Ico 0 (2 * Real.pi)) := by
  have ht_pos : 0 < t := hr₁.trans ht.1
  refine ⟨?_, ?_⟩
  · dsimp only
    rw [eq_circleMap_zero, eq_circleMap_zero]
    exact congrArg h ((periodic_circleMap 0 t 0).symm.trans (by simp))
  · intro θ₁ hθ₁ θ₂ hθ₂ heq
    have hmem : ∀ θ : ℝ, (t : ℂ) * exp ((θ : ℂ) * I) ∈ closedAnnulusZero r₁ r₂ := fun θ ↦ by
      rw [mem_closedAnnulusZero_iff, norm_ofReal_mul_exp_of_pos ht_pos]
      exact ⟨ht.1.le, ht.2.le⟩
    have hc := hinj (hmem θ₁) (hmem θ₂) heq
    rw [eq_circleMap_zero, eq_circleMap_zero] at hc
    exact injOn_circleMap_of_abs_sub_le' (c := (0 : ℂ)) ht_pos.ne' (by linarith) hθ₁ hθ₂ hc

private lemma continuousOn_polarNormalDeriv_openAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {h : ℂ → ℂ} (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂)) :
    ContinuousOn (polarNormalDeriv h) (openAnnulusZero r₁ r₂) := by
  have hfderiv : ContinuousOn (fderiv ℝ h) (openAnnulusZero r₁ r₂) :=
    hh_c1.continuousOn_fderiv_of_isOpen (isOpen_openAnnulusZero r₁ r₂) le_rfl
  have hdir : ContinuousOn (fun z : ℂ ↦ z / (‖z‖ : ℂ)) (openAnnulusZero r₁ r₂) :=
    continuousOn_id.div (continuous_ofReal.comp continuous_norm).continuousOn fun z hz ↦
      ofReal_ne_zero.mpr (hr₁.trans (mem_openAnnulusZero_iff.mp hz).1).ne'
  rw [polarNormalDeriv_def]
  exact hfderiv.clm_apply hdir

private lemma continuousOn_polarTangentialDeriv_openAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {h : ℂ → ℂ} (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂)) :
    ContinuousOn (polarTangentialDeriv h) (openAnnulusZero r₁ r₂) := by
  have hfderiv : ContinuousOn (fderiv ℝ h) (openAnnulusZero r₁ r₂) :=
    hh_c1.continuousOn_fderiv_of_isOpen (isOpen_openAnnulusZero r₁ r₂) le_rfl
  have hdir : ContinuousOn (fun z : ℂ ↦ I * (z / (‖z‖ : ℂ))) (openAnnulusZero r₁ r₂) :=
    continuousOn_const.mul (continuousOn_id.div
      (continuous_ofReal.comp continuous_norm).continuousOn fun z hz ↦
        ofReal_ne_zero.mpr (hr₁.trans (mem_openAnnulusZero_iff.mp hz).1).ne')
  rw [polarTangentialDeriv_def]
  exact hfderiv.clm_apply hdir

private lemma continuousOn_complexJacobian_openAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {h : ℂ → ℂ} (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂)) :
    ContinuousOn (complexJacobian h) (openAnnulusZero r₁ r₂) := by
  have hN := continuousOn_polarNormalDeriv_openAnnulusZero hr₁ hh_c1
  have hT := continuousOn_polarTangentialDeriv_openAnnulusZero hr₁ hh_c1
  refine ContinuousOn.congr
    (Complex.continuous_im.comp_continuousOn ((continuous_star.comp_continuousOn hN).mul hT))
    fun z hz ↦ ?_
  exact complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv h
    (norm_pos_iff.mp (hr₁.trans (mem_openAnnulusZero_iff.mp hz).1))

private lemma continuousOn_angularPhaseDeriv_openAnnulusZero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {h : ℂ → ℂ} (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hh_ne : ∀ z ∈ openAnnulusZero r₁ r₂, h z ≠ 0) :
    ContinuousOn (angularPhaseDeriv h) (openAnnulusZero r₁ r₂) := by
  rw [angularPhaseDeriv_def]
  exact Complex.continuous_im.comp_continuousOn <|
    (continuousOn_polarTangentialDeriv_openAnnulusZero hr₁ hh_c1).div
      (hh_c1.differentiableOn one_ne_zero).continuousOn hh_ne

/-- **Circular angular phase integral and Jordan sign identity.**
For any `C¹` closed-annulus homeomorphism `h` (without assuming `0 ≤ complexJacobian`) and every
`t ∈ Ioo r₁ r₂`,
`t * ∫ θ in 0..2π, angularPhaseDeriv h (t * exp (θ * I)) = 2 * π * jordanSign γ_t 0 (2 * π)`. -/
theorem mul_intervalIntegral_angularPhaseDeriv_circle_eq_two_pi_mul_jordanSign
    {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂)
    {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂)) :
    t * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) =
      2 * Real.pi *
        (TauCeti.Contour.jordanSign
          (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) : ℝ) := by
  have ht_pos : 0 < t := hr₁.trans ht.1
  have hopen := bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero hr₁ hR₁ hh_cont hbij
  set γ : ℝ → ℂ := fun θ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))
  have hγ_c1 : ContDiff ℝ 1 γ := contDiff_polarCircle hr₁ ht hh_c1
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    hγ_c1.contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨hγ_closed, hγ_inj⟩ := polarCircle_closed_and_injOn hr₁ ht hbij.injOn
  have h0_mem := zero_mem_filledHull_sdiff_polarCircle hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂
  have hwind_sign :
      TauCeti.Contour.windingNumber γ 0 (2 * Real.pi) 0 =
        (TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) : ℂ) :=
    hγ_ac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff Real.two_pi_pos hγ_closed hγ_inj
      h0_mem
  have hγ_ne : ∀ θ : ℝ, γ θ ≠ 0 := fun θ ↦ by
    have hz : (t : ℂ) * exp ((θ : ℂ) * I) ∈ openAnnulusZero r₁ r₂ := by
      rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos ht_pos]; exact ht
    exact norm_pos_iff.mp (hR₁.trans (mem_openAnnulusZero_iff.mp (hopen.mapsTo hz)).1)
  have hint : IntervalIntegrable (fun θ : ℝ ↦ (γ θ - 0)⁻¹ * deriv γ θ) volume 0 (2 * Real.pi) :=
    TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hγ_c1.continuous.continuousOn
      (fun θ _ ↦ hγ_ne θ) ((hγ_c1.continuous_deriv le_rfl).intervalIntegrable 0 (2 * Real.pi))
  have hwind_int := TauCeti.Contour.windingNumber_eq_integral_of_avoidance
    hγ_c1.continuous.continuousOn (fun θ _ ↦ hγ_ne θ) hint
  have h2piI_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_pos.ne')) I_ne_zero
  have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), (γ θ - 0)⁻¹ * deriv γ θ =
      2 * (Real.pi : ℂ) * I * (TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) : ℂ) := by
    rw [hwind_sign] at hwind_int
    exact (inv_mul_eq_iff_eq_mul₀ h2piI_ne).mp hwind_int.symm
  have him_int := congrArg im hint_eq
  rw [← imCLM_apply, ← imCLM.intervalIntegral_comp_comm hint] at him_int
  have him_rhs : (2 * (Real.pi : ℂ) * I *
      (TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) : ℂ)).im =
      2 * Real.pi * (TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) : ℝ) := by
    have hcast : 2 * (Real.pi : ℂ) * I * (TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) : ℂ) =
        I * ((2 * Real.pi * (TauCeti.Contour.jordanSign γ 0 (2 * Real.pi) : ℝ) : ℝ) : ℂ) := by
      push_cast; ring
    rw [hcast, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
  rw [him_rhs] at him_int
  have hcongr : ∀ θ : ℝ, imCLM ((γ θ - 0)⁻¹ * deriv γ θ) =
      t * angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) := fun θ ↦ by
    set z := (t : ℂ) * exp ((θ : ℂ) * I)
    have hz : z ∈ openAnnulusZero r₁ r₂ := by
      rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos ht_pos]; exact ht
    have hdiff : DifferentiableAt ℝ h z :=
      (hh_c1.differentiableOn one_ne_zero z hz).differentiableAt
        ((isOpen_openAnnulusZero r₁ r₂).mem_nhds hz)
    have hdγ : deriv γ θ = (t : ℂ) * polarTangentialDeriv h z :=
      deriv_comp_mul_exp_ofReal ht_pos hdiff
    rw [imCLM_apply, sub_zero, hdγ, show (γ θ)⁻¹ * ((t : ℂ) * polarTangentialDeriv h z) =
      (t : ℂ) * (polarTangentialDeriv h z / h z) by dsimp only [γ, z]; ring,
      im_ofReal_mul, ← angularPhaseDeriv_apply]
  simp_rw [hcongr] at him_int
  rwa [intervalIntegral.integral_const_mul] at him_int

/-- Continuity of `t ↦ t * ∫ θ in 0..2π, angularPhaseDeriv h (t * exp (θ * I))` across
`Ioo r₁ r₂`. -/
theorem continuousOn_mul_intervalIntegral_angularPhaseDeriv_circle {r₁ r₂ : ℝ} (hr₁ : 0 < r₁)
    {h : ℂ → ℂ} (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hh_ne : ∀ z ∈ openAnnulusZero r₁ r₂, h z ≠ 0) :
    ContinuousOn
      (fun t : ℝ ↦ t * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)))
      (Ioo r₁ r₂) := by
  refine continuousOn_id.mul (continuousOn_of_forall_continuousAt fun t₀ ht₀ ↦ ?_)
  set a := (r₁ + t₀) / 2; set b := (t₀ + r₂) / 2
  have ha_gt : r₁ < a := by dsimp [a]; linarith [ht₀.1]
  have ha_lt : a < t₀ := by dsimp [a]; linarith [ht₀.1]
  have hb_gt : t₀ < b := by dsimp [b]; linarith [ht₀.2]
  have hb_lt : b < r₂ := by dsimp [b]; linarith [ht₀.2]
  set F : ℝ → ℝ → ℝ := fun t θ ↦ angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I))
  set K : Set (ℝ × ℝ) := Icc a b ×ˢ uIcc 0 (2 * Real.pi)
  have hP_cont : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) := by fun_prop
  have hP_maps : MapsTo (fun p : ℝ × ℝ ↦ (p.1 : ℂ) * exp ((p.2 : ℂ) * I)) K
      (openAnnulusZero r₁ r₂) := fun p hp ↦ by
    have hp_pos : 0 < p.1 := (hr₁.trans ha_gt).trans_le hp.1.1
    rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos hp_pos]
    exact ⟨ha_gt.trans_le hp.1.1, hp.1.2.trans_lt hb_lt⟩
  have hFK_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) K :=
    (continuousOn_angularPhaseDeriv_openAnnulusZero hr₁ hh_c1 hh_ne).comp hP_cont.continuousOn
      hP_maps
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_uIcc).exists_bound_of_continuousOn hFK_cont
  have hIcc_nhds : Icc a b ∈ 𝓝 t₀ := Icc_mem_nhds ha_lt hb_gt
  refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ : ℝ ↦ M) ?_ ?_
    intervalIntegrable_const ?_
  · filter_upwards [hIcc_nhds] with t ht
    have ht_mem : t ∈ Ioo r₁ r₂ := ⟨ha_gt.trans_le ht.1, ht.2.trans_lt hb_lt⟩
    refine ((continuousOn_angularPhaseDeriv_openAnnulusZero hr₁ hh_c1 hh_ne).comp_continuous
      (by fun_prop) fun θ ↦ ?_).aestronglyMeasurable
    rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos (hr₁.trans ht_mem.1)]; exact ht_mem
  · filter_upwards [hIcc_nhds] with t ht
    exact Eventually.of_forall fun θ hθ ↦ hM (t, θ) ⟨ht, uIoc_subset_uIcc hθ⟩
  · refine Eventually.of_forall fun θ _ ↦ ?_
    set ray : ℝ → ℂ := fun t ↦ (t : ℂ) * exp ((θ : ℂ) * I)
    have hray_cont : Continuous ray := by dsimp only [ray]; fun_prop
    have hz₀_mem : ray t₀ ∈ openAnnulusZero r₁ r₂ := by
      dsimp only [ray]
      rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos (hr₁.trans ht₀.1)]; exact ht₀
    change ContinuousAt (angularPhaseDeriv h ∘ ray) t₀
    exact ContinuousAt.comp
      ((continuousOn_angularPhaseDeriv_openAnnulusZero hr₁ hh_c1 hh_ne).continuousAt
        ((isOpen_openAnnulusZero r₁ r₂).mem_nhds hz₀_mem))
      hray_cont.continuousAt

private lemma eventually_lt_of_hasDerivAt_neg {g : ℝ → ℝ} {c : ℝ}
    (hg : HasDerivAt g c 0) (hc : c < 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, g s < g 0 := by
  have hslope : Tendsto (slope g 0) (𝓝[>] 0) (𝓝 c) :=
    (hasDerivAt_iff_tendsto_slope.mp hg).mono_left
      (nhdsWithin_mono 0 fun s (hs : 0 < s) ↦ hs.ne')
  filter_upwards [hslope.eventually (gt_mem_nhds hc), self_mem_nhdsWithin] with s hs hs_pos
  rw [slope_def_field, sub_zero, div_lt_iff₀ hs_pos, zero_mul, sub_lt_zero] at hs
  exact hs

private lemma exists_polar_complexJacobian_pos {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) {h : ℂ → ℂ} (hopen : BijOn h (openAnnulusZero r₁ r₂) (openAnnulusZero R₁ R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    ∃ t₀ ∈ Ioo r₁ r₂, ∃ θ₀ ∈ Ioo 0 (2 * Real.pi),
      0 < complexJacobian h ((t₀ : ℂ) * exp ((θ₀ : ℂ) * I)) := by
  obtain ⟨z₁, hz₁, hJz₁⟩ := exists_complexJacobian_pos_of_bijOn_openAnnulusZero
    hR₁.le hR hopen (hh_c1.differentiableOn one_ne_zero) hJ
  set t₀ := ‖z₁‖
  have ht₀ : t₀ ∈ Ioo r₁ r₂ := mem_openAnnulusZero_iff.mp hz₁
  have ht₀_pos : 0 < t₀ := hr₁.trans ht₀.1
  set q : ℝ → ℝ := fun θ ↦ complexJacobian h ((t₀ : ℂ) * exp ((θ : ℂ) * I))
  have hq_cont : Continuous q :=
    (continuousOn_complexJacobian_openAnnulusZero hr₁ hh_c1).comp_continuous (by fun_prop)
      fun θ ↦ by rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos ht₀_pos]; exact ht₀
  have hq_arg : 0 < q z₁.arg := by dsimp only [q]; rwa [norm_mul_exp_arg_mul_I z₁]
  rcases lt_trichotomy z₁.arg 0 with hlt | heq | hgt
  · refine ⟨t₀, ht₀, z₁.arg + 2 * Real.pi, ⟨by linarith [neg_pi_lt_arg z₁], by linarith⟩, ?_⟩
    dsimp only [q] at hq_arg ⊢
    rw [ofReal_add, add_mul, exp_add,
      show ((2 * Real.pi : ℝ) : ℂ) * I = 2 * Real.pi * I by push_cast; ring,
      exp_two_pi_mul_I, mul_one]
    exact hq_arg
  · rw [heq] at hq_arg
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hq_cont.continuousAt (q 0) hq_arg
    set θ₀ := min (δ / 2) Real.pi
    have hθ₀_pos : 0 < θ₀ := lt_min (half_pos hδ_pos) Real.pi_pos
    refine ⟨t₀, ht₀, θ₀,
      ⟨hθ₀_pos, (min_le_right _ _).trans_lt (by linarith [Real.pi_pos])⟩, ?_⟩
    have hdist : dist θ₀ 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hθ₀_pos]
      exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
    have hlt_abs := hδ hdist; rw [Real.dist_eq] at hlt_abs; linarith [abs_lt.mp hlt_abs]
  · exact ⟨t₀, ht₀, z₁.arg, ⟨hgt, (arg_le_pi z₁).trans_lt (by linarith [Real.pi_pos])⟩, hq_arg⟩

private noncomputable def fderivEquivOfComplexJacobianNeZero (h : ℂ → ℂ) (z₀ : ℂ)
    (hJ0 : complexJacobian h z₀ ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  let a := planarWirtingerDeriv h z₀
  let b := planarWirtingerDerivBar h z₀
  let J := complexJacobian h z₀
  have hJc0 : (J : ℂ) ≠ 0 := ofReal_ne_zero.mpr hJ0
  have hJc : (J : ℂ) = a * conj a - b * conj b := by
    dsimp only [J, a, b]
    rw [complexJacobian_apply, ofReal_sub, mul_conj, mul_conj, normSq_eq_norm_sq, normSq_eq_norm_sq]
  { fderiv ℝ h z₀ with
    invFun := fun w ↦ (conj a * w - b * conj w) / (J : ℂ)
    left_inv := fun u ↦ by
      change (conj a * fderiv ℝ h z₀ u - b * conj (fderiv ℝ h z₀ u)) / (J : ℂ) = u
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
      dsimp only [a, b]; simp only [map_add, map_mul, conj_conj]
      rw [show conj a * (a * u + b * conj u) - b * (conj a * conj u + conj b * u) =
        (a * conj a - b * conj b) * u by ring, ← hJc, mul_div_cancel_left₀ u hJc0]
    right_inv := fun w ↦ by
      change fderiv ℝ h z₀ ((conj a * w - b * conj w) / (J : ℂ)) = w
      rw [fderiv_apply_eq_planarWirtingerDeriv_add_planarWirtingerDerivBar]
      dsimp only [a, b]; simp only [map_div₀, conj_ofReal, map_sub, map_mul, conj_conj]
      rw [show a * ((conj a * w - b * conj w) / (J : ℂ)) +
          b * ((a * conj w - conj b * w) / (J : ℂ)) =
        ((a * conj a - b * conj b) * w) / (J : ℂ) by ring, ← hJc, mul_div_cancel_left₀ w hJc0]
    continuous_toFun := (fderiv ℝ h z₀).continuous
    continuous_invFun := by fun_prop }

private lemma jordanSign_eq_one_of_complexJacobian_pos {r₁ r₂ R₁ R₂ t₀ θ₀ : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht₀ : t₀ ∈ Ioo r₁ r₂) (hθ₀ : θ₀ ∈ Ioo 0 (2 * Real.pi))
    {h : ℂ → ℂ} (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hJ₀ : 0 < complexJacobian h ((t₀ : ℂ) * exp ((θ₀ : ℂ) * I))) :
    TauCeti.Contour.jordanSign (fun θ : ℝ ↦ h ((t₀ : ℂ) * exp ((θ : ℂ) * I)))
      0 (2 * Real.pi) = 1 := by
  have ht₀_pos : 0 < t₀ := hr₁.trans ht₀.1
  set eθ := exp ((θ₀ : ℂ) * I)
  set z₀ := (t₀ : ℂ) * eθ
  have hz₀_mem : z₀ ∈ openAnnulusZero r₁ r₂ := by
    rw [mem_openAnnulusZero_iff, norm_ofReal_mul_exp_of_pos ht₀_pos]; exact ht₀
  have hz₀_ne : z₀ ≠ 0 := norm_pos_iff.mp (hr₁.trans hz₀_mem.1)
  set γ : ℝ → ℂ := fun θ ↦ h ((t₀ : ℂ) * exp ((θ : ℂ) * I))
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    (contDiff_polarCircle hr₁ ht₀ hh_c1).contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨hγ_closed, hγ_inj⟩ := polarCircle_closed_and_injOn hr₁ ht₀ hbij.injOn
  have hc1_at : ContDiffAt ℝ 1 h z₀ :=
    hh_c1.contDiffAt ((isOpen_openAnnulusZero r₁ r₂).mem_nhds hz₀_mem)
  have hdiff_at : DifferentiableAt ℝ h z₀ := hc1_at.differentiableAt one_ne_zero
  set v := (t₀ : ℂ) * polarTangentialDeriv h z₀
  have hd_γ : HasDerivAt γ v θ₀ := hasDerivAt_comp_mul_exp_ofReal ht₀_pos hdiff_at
  have hT_pos : 0 < ‖polarTangentialDeriv h z₀‖ := by
    have hle := (le_abs_self _).trans (abs_complexJacobian_le_mul h hz₀_ne)
    by_contra! hle0
    rw [le_antisymm hle0 (norm_nonneg _), mul_zero] at hle
    exact hJ₀.not_ge hle
  have hv_ne : v ≠ 0 := mul_ne_zero (ofReal_ne_zero.mpr ht₀_pos.ne') (norm_pos_iff.mp hT_pos)
  let L : ℂ ≃L[ℝ] ℂ := fderivEquivOfComplexJacobianNeZero h z₀ hJ₀.ne'
  have hL_coe : (L : ℂ →L[ℝ] ℂ) = fderiv ℝ h z₀ := by ext x; rfl
  have hf_strict : HasStrictFDerivAt h (L : ℂ →L[ℝ] ℂ) z₀ :=
    hc1_at.hasStrictFDerivAt (hL_coe ▸ hdiff_at.hasFDerivAt) one_ne_zero
  set ψ := hf_strict.localInverse h L z₀
  set u := L.symm (I * v)
  have hLu : fderiv ℝ h z₀ u = I * v := hL_coe ▸ L.apply_symm_apply (I * v)
  set α := (conj eθ * u).re; set β := (conj eθ * u).im
  have heθ_conj : conj eθ * eθ = 1 := by
    dsimp only [eθ]
    rw [mul_comm, mul_conj, normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow, ofReal_one]
  have hu_decomp : u = α • eθ + β • (I * eθ) := by
    rw [Complex.real_smul, Complex.real_smul]
    calc u = u * (conj eθ * eθ) := by rw [heθ_conj, mul_one]
      _ = (conj eθ * u) * eθ := by ring
      _ = ((α : ℂ) + (β : ℂ) * I) * eθ := by rw [re_add_im (conj eθ * u)]
      _ = (α : ℂ) * eθ + (β : ℂ) * (I * eθ) := by ring
  have hLu_polar : (α : ℂ) * polarNormalDeriv h z₀ + (β : ℂ) * polarTangentialDeriv h z₀ =
      I * (t₀ : ℂ) * polarTangentialDeriv h z₀ := by
    have h1 := congrArg (fderiv ℝ h z₀) hu_decomp
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul,
      ← polarNormalDeriv_ofReal_mul_exp ht₀_pos h θ₀,
      ← polarTangentialDeriv_ofReal_mul_exp ht₀_pos h θ₀, hLu] at h1
    simpa only [v, mul_assoc] using h1.symm
  have hα_neg : α < 0 := by
    set hN := polarNormalDeriv h z₀; set hT := polarTangentialDeriv h z₀
    have him_eq := congrArg (fun w : ℂ ↦ (conj hT * w).im) hLu_polar
    have hThT : conj hT * hT = ((‖hT‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq]
    have hThN_im : (conj hT * hN).im = -complexJacobian h z₀ := by
      rw [complexJacobian_eq_im_conj_polarNormalDeriv_mul_polarTangentialDeriv h hz₀_ne,
        show conj hT * hN = conj (conj hN * hT) by simp [mul_comm], conj_im]
    have hlhs : (conj hT * ((α : ℂ) * hN + (β : ℂ) * hT)).im = -α * complexJacobian h z₀ := by
      rw [show conj hT * ((α : ℂ) * hN + (β : ℂ) * hT) =
        (α : ℂ) * (conj hT * hN) + (β : ℂ) * (conj hT * hT) by ring,
        hThT, add_im, im_ofReal_mul, ← ofReal_mul, ofReal_im, add_zero, hThN_im]; ring
    have hrhs : (conj hT * (I * (t₀ : ℂ) * hT)).im = t₀ * ‖hT‖ ^ 2 := by
      rw [show conj hT * (I * (t₀ : ℂ) * hT) = I * ((t₀ : ℂ) * (conj hT * hT)) by ring,
        hThT, ← ofReal_mul, mul_im, I_re, I_im, ofReal_re, ofReal_im]; ring
    rw [hlhs, hrhs] at him_eq
    have hprod_pos : 0 < -α * complexJacobian h z₀ :=
      him_eq ▸ mul_pos ht₀_pos (sq_pos_of_pos hT_pos)
    linarith [pos_of_mul_pos_left hprod_pos hJ₀.le]
  set σ : ℝ → ℂ := fun s ↦ ψ (h z₀ + s • (I * v))
  have hσ0 : σ 0 = z₀ := by
    dsimp only [σ, ψ]; rw [zero_smul, add_zero, hf_strict.localInverse_apply_image]
  have hray_deriv : HasDerivAt (fun s : ℝ ↦ h z₀ + s • (I * v)) (I * v) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (I * v)).const_add (h z₀)
  have hσ_deriv : HasDerivAt σ u 0 := by
    have hψ_fd : HasFDerivAt ψ (L.symm : ℂ →L[ℝ] ℂ) (h z₀ + (0 : ℝ) • (I * v)) := by
      simpa using hf_strict.to_localInverse.hasFDerivAt
    exact hψ_fd.comp_hasDerivAt 0 hray_deriv
  have hnorm_sq_deriv : HasDerivAt (fun s : ℝ ↦ ‖σ s‖ ^ 2) (2 * t₀ * α) 0 := by
    have hfn : (fun s : ℝ ↦ ‖σ s‖ ^ 2) = fun s : ℝ ↦ (σ s).re ^ 2 + (σ s).im ^ 2 := by
      ext s; rw [← normSq_eq_norm_sq, normSq_apply]; ring
    rw [hfn]
    have hd_re : HasDerivAt (fun s : ℝ ↦ (σ s).re) u.re 0 :=
      reCLM.hasFDerivAt.comp_hasDerivAt 0 hσ_deriv
    have hd_im : HasDerivAt (fun s : ℝ ↦ (σ s).im) u.im 0 :=
      imCLM.hasFDerivAt.comp_hasDerivAt 0 hσ_deriv
    have hre : HasDerivAt (fun s : ℝ ↦ (σ s).re ^ 2) (2 * z₀.re * u.re) 0 := by
      convert hd_re.pow 2 using 1; simp [hσ0]
    have him : HasDerivAt (fun s : ℝ ↦ (σ s).im ^ 2) (2 * z₀.im * u.im) 0 := by
      convert hd_im.pow 2 using 1; simp [hσ0]
    convert hre.add him using 1
    have hre_z0 : (conj z₀ * u).re = t₀ * α := by
      dsimp only [z₀, α]
      rw [map_mul, conj_ofReal, show (t₀ : ℂ) * conj eθ * u = (t₀ : ℂ) * (conj eθ * u) by ring,
        re_ofReal_mul]
    rw [mul_re, conj_re, conj_im] at hre_z0; linarith
  have hev_lt : ∀ᶠ s : ℝ in 𝓝[>] 0, ‖σ s‖ < t₀ := by
    filter_upwards [eventually_lt_of_hasDerivAt_neg hnorm_sq_deriv
      (mul_neg_of_pos_of_neg (by positivity) hα_neg)] with s hs
    rw [hσ0, norm_ofReal_mul_exp_of_pos ht₀_pos] at hs
    exact lt_of_pow_lt_pow_left₀ 2 ht₀_pos.le hs
  have hev_gt : ∀ᶠ s : ℝ in 𝓝[>] 0, r₁ < ‖σ s‖ := by
    have hcont : ContinuousAt (fun s : ℝ ↦ ‖σ s‖) 0 :=
      continuous_norm.continuousAt.comp hσ_deriv.continuousAt
    have hgt0 : r₁ < ‖σ 0‖ := by rw [hσ0, norm_ofReal_mul_exp_of_pos ht₀_pos]; exact ht₀.1
    exact (hcont.eventually (lt_mem_nhds hgt0)).filter_mono nhdsWithin_le_nhds
  have hev_rinv : ∀ᶠ s : ℝ in 𝓝[>] 0, h (σ s) = h z₀ + s • (I * v) :=
    (hray_deriv.continuousAt.eventually
      (by simpa using hf_strict.eventually_right_inverse :
        ∀ᶠ y in 𝓝 (h z₀ + (0 : ℝ) • (I * v)), h (ψ y) = y)).filter_mono nhdsWithin_le_nhds
  have hW₁_sub := image_openAnnulusZero_inner_subset_jordanInside hr₁ hR₁ hR ht₀ hh_cont hbij
    hmap₁ hmap₂
  rw [← image_comp_ofReal_mul_exp_uIcc ht₀_pos h, TauCeti.jordanInside_def] at hW₁_sub
  refine (hγ_ac.jordanSign_eq_one_iff_eventually_mem_filledHull_sdiff hγ_closed
    hγ_inj hθ₀ hd_γ hv_ne).mpr ?_
  filter_upwards [hev_gt, hev_lt, hev_rinv] with s hs_gt hs_lt hs_inv
  change h z₀ + s • (I * v) ∈ _
  rw [← hs_inv]
  exact hW₁_sub ⟨σ s, ⟨hs_gt, hs_lt⟩, rfl⟩

/-- **Jordan orientation sign theorem for concentric circle images.**
For an orientation-preserving `C¹` closed-annulus homeomorphism (`0 ≤ complexJacobian`) and every
`t ∈ Ioo r₁ r₂`, the curve `γ_t(θ) = h (t * exp (θ * I))` on `[0, 2π]` has `jordanSign = 1`. -/
theorem jordanSign_polarCircle_eq_one {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    TauCeti.Contour.jordanSign
        (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) = 1 := by
  have hopen := bijOn_openAnnulusZero_of_bijOn_closedAnnulusZero hr₁ hR₁ hh_cont hbij
  obtain ⟨t₀, ht₀, θ₀, hθ₀, hJ₀⟩ :=
    exists_polar_complexJacobian_pos hr₁ hR₁ hR hopen hh_c1 hJ
  have hsign₀ :=
    jordanSign_eq_one_of_complexJacobian_pos hr₁ hR₁ hR ht₀ hθ₀ hh_cont hbij hmap₁ hmap₂ hh_c1 hJ₀
  set Φ : ℝ → ℝ := fun s ↦ (2 * Real.pi)⁻¹ *
    (s * ∫ θ in (0 : ℝ)..(2 * Real.pi), angularPhaseDeriv h ((s : ℂ) * exp ((θ : ℂ) * I)))
  have hh_ne : ∀ z ∈ openAnnulusZero r₁ r₂, h z ≠ 0 := fun z hz ↦
    norm_pos_iff.mp (hR₁.trans (mem_openAnnulusZero_iff.mp (hopen.mapsTo hz)).1)
  have hΦ_cont : ContinuousOn Φ (Ioo r₁ r₂) :=
    continuousOn_const.mul
      (continuousOn_mul_intervalIntegral_angularPhaseDeriv_circle hr₁ hh_c1 hh_ne)
  have hΦ_eq : ∀ s ∈ Ioo r₁ r₂, Φ s =
      (TauCeti.Contour.jordanSign
        (fun θ : ℝ ↦ h ((s : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) : ℝ) := fun s hs ↦ by
    dsimp only [Φ]
    rw [mul_intervalIntegral_angularPhaseDeriv_circle_eq_two_pi_mul_jordanSign hr₁ hR₁ hR hs
      hh_cont hbij hmap₁ hmap₂ hh_c1, inv_mul_cancel_left₀ Real.two_pi_pos.ne']
  have hdic : ∀ s ∈ Ioo r₁ r₂,
      TauCeti.Contour.jordanSign
          (fun θ : ℝ ↦ h ((s : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) = 1 ∨
        TauCeti.Contour.jordanSign
          (fun θ : ℝ ↦ h ((s : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) = -1 := fun s hs ↦ by
    obtain ⟨hcl, hinj⟩ := polarCircle_closed_and_injOn hr₁ hs hbij.injOn
    exact (contDiff_polarCircle hr₁ hs hh_c1).contDiffOn.absolutelyContinuousOnInterval
      |>.jordanSign_eq_one_or_neg_one Real.two_pi_pos hcl hinj
  rcases hdic t ht with h1 | hn1
  · exact h1
  · exfalso
    have huIcc_sub : uIcc t₀ t ⊆ Ioo r₁ r₂ := by
      rw [← segment_eq_uIcc]; exact (convex_Ioo r₁ r₂).segment_subset ht₀ ht
    have hΦ_t₀ : Φ t₀ = 1 := by rw [hΦ_eq t₀ ht₀, hsign₀, Int.cast_one]
    have hΦ_t : Φ t = -1 := by rw [hΦ_eq t ht, hn1, Int.cast_neg, Int.cast_one]
    have h0_mem : (0 : ℝ) ∈ Φ '' uIcc t₀ t := by
      apply intermediate_value_uIcc (hΦ_cont.mono huIcc_sub)
      rw [hΦ_t₀, hΦ_t, uIcc_of_ge (by norm_num)]
      exact ⟨by norm_num, by norm_num⟩
    obtain ⟨s, hs_uIcc, hΦs0⟩ := h0_mem
    have hs_Ioo : s ∈ Ioo r₁ r₂ := huIcc_sub hs_uIcc
    rw [hΦ_eq s hs_Ioo] at hΦs0
    rcases hdic s hs_Ioo with hs1 | hsn1
    · simp [hs1] at hΦs0
    · simp [hsn1] at hΦs0

/-- **Winding number `1` around `0` for concentric circle images.**
Under the hypotheses of `jordanSign_polarCircle_eq_one`, for every `t ∈ Ioo r₁ r₂`,
`TauCeti.Contour.windingNumber (fun θ ↦ h (t * exp (θ * I))) 0 (2 * π) 0 = 1`. -/
theorem windingNumber_polarCircle_zero_eq_one {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁) (hR₁ : 0 < R₁)
    (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    TauCeti.Contour.windingNumber
        (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) 0 = 1 := by
  have hγ_ac : AbsolutelyContinuousOnInterval
      (fun θ : ℝ ↦ h ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) :=
    (contDiff_polarCircle hr₁ ht hh_c1).contDiffOn.absolutelyContinuousOnInterval
  obtain ⟨hcl, hinj⟩ := polarCircle_closed_and_injOn hr₁ ht hbij.injOn
  rw [hγ_ac.windingNumber_eq_jordanSign_of_mem_filledHull_sdiff Real.two_pi_pos hcl hinj
      (zero_mem_filledHull_sdiff_polarCircle hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂),
    jordanSign_polarCircle_eq_one hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂ hh_c1 hJ, Int.cast_one]

/-- Radius-weighted circular integral of `angularPhaseDeriv`: for every `t ∈ Ioo r₁ r₂`,
`t * ∫ θ in 0..2π, angularPhaseDeriv h (t * exp (θ * I)) = 2 * π`. -/
theorem mul_intervalIntegral_angularPhaseDeriv_circle {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    t * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) = 2 * Real.pi := by
  rw [mul_intervalIntegral_angularPhaseDeriv_circle_eq_two_pi_mul_jordanSign hr₁ hR₁ hR ht hh_cont
      hbij hmap₁ hmap₂ hh_c1,
    jordanSign_polarCircle_eq_one hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂ hh_c1 hJ,
    Int.cast_one, mul_one]

/-- **Circular angular phase integral theorem.**
For every `t ∈ Ioo r₁ r₂`, `∫ θ in 0..2π, angularPhaseDeriv h (t * exp (θ * I)) = 2 * π / t`. -/
theorem intervalIntegral_angularPhaseDeriv_circle {r₁ r₂ R₁ R₂ t : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) (ht : t ∈ Ioo r₁ r₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi),
        angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) = 2 * Real.pi / t := by
  refine eq_div_of_mul_eq (hr₁.trans ht.1).ne' ?_
  rw [mul_comm]
  exact mul_intervalIntegral_angularPhaseDeriv_circle hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂
    hh_c1 hJ

end PolarWindingAndCircleIntegral

/-! ### 4. Annulus-integrated angular phase identity -/

section AnnulusAngularPhaseIntegral

/-- Integrability of `z ↦ angularPhaseDeriv h z / ‖z‖` on `openAnnulusZero r₁ r₂` (`0 < r₁`) when
`h` is continuous on `openAnnulusZero r₁ r₂`, maps into `closedAnnulusZero R₁ R₂` (`0 < R₁`), and
`‖polarTangentialDeriv h ·‖` is integrable on `openAnnulusZero r₁ r₂`. -/
theorem integrableOn_openAnnulusZero_angularPhaseDeriv_div_norm {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁)
    (hR₁ : 0 < R₁) {h : ℂ → ℂ} (hh_cont : ContinuousOn h (openAnnulusZero r₁ r₂))
    (hmap : MapsTo h (openAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero r₁ r₂)) :
    IntegrableOn (fun z : ℂ ↦ angularPhaseDeriv h z / ‖z‖) (openAnnulusZero r₁ r₂) := by
  have hh_meas : AEMeasurable h (volume.restrict (openAnnulusZero r₁ r₂)) :=
    (hh_cont.aestronglyMeasurable (measurableSet_openAnnulusZero r₁ r₂)).aemeasurable
  have hphase_meas : AEMeasurable (angularPhaseDeriv h)
      (volume.restrict (openAnnulusZero r₁ r₂)) := by
    rw [angularPhaseDeriv_def]
    exact Complex.measurable_im.comp_aemeasurable
      ((measurable_polarTangentialDeriv h).aemeasurable.div hh_meas)
  have hmeas : AEStronglyMeasurable (fun z : ℂ ↦ angularPhaseDeriv h z / ‖z‖)
      (volume.restrict (openAnnulusZero r₁ r₂)) :=
    (hphase_meas.div continuous_norm.measurable.aemeasurable).aestronglyMeasurable
  refine (hT.const_mul (R₁ * r₁)⁻¹).mono' hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_openAnnulusZero r₁ r₂)] with z hz
  have hz_gt : r₁ < ‖z‖ := (mem_openAnnulusZero_iff.mp hz).1
  have hz_pos : 0 < ‖z‖ := hr₁.trans hz_gt
  have hhz_ge : R₁ ≤ ‖h z‖ := (mem_closedAnnulusZero_iff.mp (hmap hz)).1
  have hhz_pos : 0 < ‖h z‖ := hR₁.trans_le hhz_ge
  have hphase_le : |angularPhaseDeriv h z| ≤ ‖polarTangentialDeriv h z‖ / ‖h z‖ :=
    (le_div_iff₀' hhz_pos).mpr (norm_mul_abs_angularPhaseDeriv_le h z)
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hz_pos]
  calc |angularPhaseDeriv h z| / ‖z‖
      ≤ (‖polarTangentialDeriv h z‖ / ‖h z‖) / ‖z‖ :=
        div_le_div_of_nonneg_right hphase_le hz_pos.le
    _ = ‖polarTangentialDeriv h z‖ / (‖h z‖ * ‖z‖) := div_div _ _ _
    _ ≤ ‖polarTangentialDeriv h z‖ / (R₁ * r₁) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hR₁ hr₁)
          (mul_le_mul hhz_ge hz_gt.le hr₁.le hhz_pos.le)
    _ = (R₁ * r₁)⁻¹ * ‖polarTangentialDeriv h z‖ := by ring

/-- **Annulus-integrated angular phase identity.**
For an orientation-preserving `C¹` closed-annulus homeomorphism `h` (`0 < r₁ < r₂`, `0 < R₁ < R₂`,
`0 ≤ complexJacobian h`) with `IntegrableOn (‖polarTangentialDeriv h ·‖) (openAnnulusZero r₁ r₂)`,
`∫ z in openAnnulusZero r₁ r₂, angularPhaseDeriv h z / ‖z‖ = 2 * π * log (r₂ / r₁)`. -/
theorem setIntegral_openAnnulusZero_angularPhaseDeriv_div_norm {r₁ r₂ R₁ R₂ : ℝ} (hr₁ : 0 < r₁)
    (hr : r₁ < r₂) (hR₁ : 0 < R₁) (hR : R₁ < R₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero r₁ r₂))
    (hbij : BijOn h (closedAnnulusZero r₁ r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 r₁) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero r₁ r₂))
    (hJ : ∀ z ∈ openAnnulusZero r₁ r₂, 0 ≤ complexJacobian h z)
    (hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero r₁ r₂)) :
    ∫ z in openAnnulusZero r₁ r₂, angularPhaseDeriv h z / ‖z‖ =
      2 * Real.pi * Real.log (r₂ / r₁) := by
  have hsub := openAnnulusZero_subset_closedAnnulusZero r₁ r₂
  have hF_int := integrableOn_openAnnulusZero_angularPhaseDeriv_div_norm hr₁ hR₁
    (hh_cont.mono hsub) (hbij.mapsTo.mono_left hsub) hT
  rw [setIntegral_openAnnulusZero_eq_integral_polar hr₁.le hr.le hF_int]
  have hcongr : ∫ t in r₁..r₂,
      t • ∫ θ in (0 : ℝ)..(2 * Real.pi),
        angularPhaseDeriv h ((t : ℂ) * exp ((θ : ℂ) * I)) / ‖(t : ℂ) * exp ((θ : ℂ) * I)‖ =
      ∫ t in r₁..r₂, (2 * Real.pi) * t⁻¹ := by
    rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hr.le,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have ht_pos : 0 < t := hr₁.trans ht.1
    simp_rw [norm_ofReal_mul_exp_of_pos ht_pos]
    rw [intervalIntegral.integral_div,
      intervalIntegral_angularPhaseDeriv_circle hr₁ hR₁ hR ht hh_cont hbij hmap₁ hmap₂ hh_c1 hJ,
      smul_eq_mul]
    field_simp [ht_pos.ne']
  rw [hcongr, intervalIntegral.integral_const_mul, integral_inv_of_pos hr₁ (hr₁.trans hr)]

/-- Unit-inner-radius (`r₁ = 1 < r₂`) specialization of
`setIntegral_openAnnulusZero_angularPhaseDeriv_div_norm`:
`∫ z in openAnnulusZero 1 r₂, angularPhaseDeriv h z / ‖z‖ = 2 * π * log r₂`. -/
theorem setIntegral_openAnnulusZero_one_angularPhaseDeriv_div_norm {r₂ R₁ R₂ : ℝ} (hr : 1 < r₂)
    (hR₁ : 0 < R₁) (hR : R₁ < R₂) {h : ℂ → ℂ}
    (hh_cont : ContinuousOn h (closedAnnulusZero 1 r₂))
    (hbij : BijOn h (closedAnnulusZero 1 r₂) (closedAnnulusZero R₁ R₂))
    (hmap₁ : MapsTo h (sphere 0 1) (sphere 0 R₁))
    (hmap₂ : MapsTo h (sphere 0 r₂) (sphere 0 R₂))
    (hh_c1 : ContDiffOn ℝ 1 h (openAnnulusZero 1 r₂))
    (hJ : ∀ z ∈ openAnnulusZero 1 r₂, 0 ≤ complexJacobian h z)
    (hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv h z‖) (openAnnulusZero 1 r₂)) :
    ∫ z in openAnnulusZero 1 r₂, angularPhaseDeriv h z / ‖z‖ =
      2 * Real.pi * Real.log r₂ := by
  rw [setIntegral_openAnnulusZero_angularPhaseDeriv_div_norm zero_lt_one hr hR₁ hR hh_cont hbij
    hmap₁ hmap₂ hh_c1 hJ hT, div_one]

end AnnulusAngularPhaseIntegral

/-! ### 5. Concrete positive and negative non-vacuity checks -/

section Witnesses

/-- Angular phase derivative of complex conjugation: `angularPhaseDeriv conj z = -‖z‖⁻¹`. -/
@[simp, grind =] theorem angularPhaseDeriv_conj (z : ℂ) :
    angularPhaseDeriv conj z = -‖z‖⁻¹ := by
  by_cases hz : z = 0
  · simp [hz]
  · have hcz : conj z ≠ 0 := star_ne_zero.mpr hz
    rw [angularPhaseDeriv_apply, polarTangentialDeriv_conj, map_div₀, conj_ofReal]
    have hdiv : -I * (conj z / (‖z‖ : ℂ)) / conj z = -I * ((‖z‖⁻¹ : ℝ) : ℂ) := by
      rw [ofReal_inv]; field_simp [hcz]
    rw [hdiv, mul_im, neg_re, neg_im, I_re, I_im, ofReal_re, ofReal_im]; ring

/-- Positive benchmark on `id` over `openAnnulusZero 1 2`: `id` inhabits all hypotheses of
`setIntegral_openAnnulusZero_one_angularPhaseDeriv_div_norm`, yielding `jordanSign = 1` on every
circle `t ∈ Ioo 1 2` and annular angular phase integral `2 * π * log 2`. -/
theorem setIntegral_openAnnulusZero_angularPhaseDeriv_id_one_two :
    (∀ t ∈ Ioo (1 : ℝ) 2,
      TauCeti.Contour.jordanSign
        (fun θ : ℝ ↦ ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) = 1) ∧
    ∫ z in openAnnulusZero 1 2, angularPhaseDeriv id z / ‖z‖ =
      2 * Real.pi * Real.log 2 := by
  have hbij : BijOn (id : ℂ → ℂ) (closedAnnulusZero 1 2) (closedAnnulusZero 1 2) :=
    bijOn_id (closedAnnulusZero 1 2)
  have hJ : ∀ z ∈ openAnnulusZero 1 2, 0 ≤ complexJacobian id z := fun z _ ↦ by
    rw [show (id : ℂ → ℂ) = fun w ↦ w from rfl, complexJacobian_id]; exact zero_le_one
  have hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv id z‖) (openAnnulusZero 1 2) := by
    refine (integrableOn_const (C := (1 : ℝ)) (volume_openAnnulusZero_lt_top 1 2).ne).congr_fun
      (fun z hz ↦ ?_) (measurableSet_openAnnulusZero 1 2)
    have hznz : ‖z‖ ≠ 0 := (zero_lt_one.trans (mem_openAnnulusZero_iff.mp hz).1).ne'
    rw [polarTangentialDeriv_id', norm_mul, norm_I, one_mul, norm_div, norm_real,
      Real.norm_eq_abs, abs_norm, div_self hznz]
  refine ⟨fun t ht ↦ jordanSign_polarCircle_eq_one zero_lt_one zero_lt_one one_lt_two ht
      continuousOn_id hbij (mapsTo_id _) (mapsTo_id _) contDiffOn_id hJ,
    setIntegral_openAnnulusZero_one_angularPhaseDeriv_div_norm one_lt_two zero_lt_one one_lt_two
      continuousOn_id hbij (mapsTo_id _) (mapsTo_id _) contDiffOn_id hJ hT⟩

/-- Negative orientation-sharpness witness: complex conjugation `conj` satisfies every topological,
boundary-circle, `C¹`, and tangential-integrability hypothesis on `closedAnnulusZero 1 2`, yet
violates `0 ≤ complexJacobian` (`complexJacobian conj = -1`), reversing `jordanSign` to `-1` and
flipping the annular angular phase integral to `-(2 * π * log 2) ≠ 2 * π * log 2`. -/
theorem setIntegral_openAnnulusZero_angularPhaseDeriv_conj_one_two :
    BijOn conj (closedAnnulusZero 1 2) (closedAnnulusZero 1 2) ∧
      ContDiffOn ℝ 1 conj (openAnnulusZero 1 2) ∧
      IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv conj z‖) (openAnnulusZero 1 2) ∧
      (∀ t ∈ Ioo (1 : ℝ) 2,
        TauCeti.Contour.jordanSign
          (fun θ : ℝ ↦ conj ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) = -1) ∧
      ∫ z in openAnnulusZero 1 2, angularPhaseDeriv conj z / ‖z‖ =
        -(2 * Real.pi * Real.log 2) ∧
      ∫ z in openAnnulusZero 1 2, angularPhaseDeriv conj z / ‖z‖ ≠
        2 * Real.pi * Real.log 2 := by
  have hbij : BijOn conj (closedAnnulusZero 1 2) (closedAnnulusZero 1 2) :=
    ⟨fun _ hz ↦ by simpa [mem_closedAnnulusZero_iff] using hz, conjCLE.injective.injOn,
      fun w hw ↦ ⟨conj w, by simpa [mem_closedAnnulusZero_iff] using hw, conj_conj w⟩⟩
  have hmap₁ : MapsTo conj (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) :=
    fun _ hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz
  have hmap₂ : MapsTo conj (sphere (0 : ℂ) 2) (sphere (0 : ℂ) 2) :=
    fun _ hz ↦ by simpa [mem_sphere_zero_iff_norm] using hz
  have hc1 : ContDiffOn ℝ 1 (conj : ℂ → ℂ) (openAnnulusZero 1 2) := conjCLE.contDiff.contDiffOn
  have hT : IntegrableOn (fun z : ℂ ↦ ‖polarTangentialDeriv conj z‖) (openAnnulusZero 1 2) := by
    refine (integrableOn_const (C := (1 : ℝ)) (volume_openAnnulusZero_lt_top 1 2).ne).congr_fun
      (fun z hz ↦ ?_) (measurableSet_openAnnulusZero 1 2)
    have hznz : ‖z‖ ≠ 0 := (zero_lt_one.trans (mem_openAnnulusZero_iff.mp hz).1).ne'
    rw [polarTangentialDeriv_conj, norm_mul, norm_neg, norm_I, one_mul, norm_conj, norm_div,
      norm_real, Real.norm_eq_abs, abs_norm, div_self hznz]
  have hsign : ∀ t ∈ Ioo (1 : ℝ) 2,
      TauCeti.Contour.jordanSign
        (fun θ : ℝ ↦ conj ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) = -1 := fun t ht ↦ by
    have ht_pos : 0 < t := zero_lt_one.trans ht.1
    have hmul := mul_intervalIntegral_angularPhaseDeriv_circle_eq_two_pi_mul_jordanSign
      (h := conj) zero_lt_one zero_lt_one one_lt_two ht Complex.continuous_conj.continuousOn hbij
      hmap₁ hmap₂ hc1
    have hcongr : ∀ θ : ℝ, angularPhaseDeriv conj ((t : ℂ) * exp ((θ : ℂ) * I)) = -t⁻¹ :=
      fun θ ↦ by rw [angularPhaseDeriv_conj, norm_ofReal_mul_exp_of_pos ht_pos]
    simp_rw [hcongr] at hmul
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmul
    have hval : t * (2 * Real.pi * -t⁻¹) = 2 * Real.pi * (-1 : ℝ) := by
      field_simp [ht_pos.ne']
    rw [hval] at hmul
    have hcast : (TauCeti.Contour.jordanSign
        (fun θ : ℝ ↦ conj ((t : ℂ) * exp ((θ : ℂ) * I))) 0 (2 * Real.pi) : ℝ) = (-1 : ℤ) := by
      simpa using mul_left_cancel₀ Real.two_pi_pos.ne' hmul.symm
    exact Int.cast_inj.mp hcast
  have hint : ∫ z in openAnnulusZero 1 2, angularPhaseDeriv conj z / ‖z‖ =
      -(2 * Real.pi * Real.log 2) := by
    have hrad_cont : ContinuousOn (fun t : ℝ ↦ -t⁻¹ / t) (Icc 1 2) :=
      (ContinuousOn.inv₀ (s := Icc 1 2) continuousOn_id
        fun t ht ↦ (zero_lt_one.trans_le ht.1).ne').neg.div
        continuousOn_id fun t ht ↦ (zero_lt_one.trans_le ht.1).ne'
    simp_rw [angularPhaseDeriv_conj]
    rw [setIntegral_openAnnulusZero_radial_of_continuousOn zero_le_one one_le_two hrad_cont]
    have hcongr : ∫ t in (1 : ℝ)..2, t * (-t⁻¹ / t) = ∫ t in (1 : ℝ)..2, -t⁻¹ := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      have ht_mem : t ∈ Icc 1 2 := by rwa [uIcc_of_le (one_le_two : (1 : ℝ) ≤ 2)] at ht
      have ht_ne : t ≠ 0 := (zero_lt_one.trans_le ht_mem.1).ne'
      field_simp [ht_ne]
    rw [hcongr, intervalIntegral.integral_neg, integral_inv_of_pos zero_lt_one zero_lt_two,
      div_one, mul_neg]
  refine ⟨hbij, hc1, hT, hsign, hint, ?_⟩
  rw [hint]
  have hpos : 0 < 2 * Real.pi * Real.log 2 :=
    mul_pos Real.two_pi_pos (Real.log_pos one_lt_two)
  linarith

end Witnesses

end PaperLib.Complex
