module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleArcSpanning
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.SeamSubCollar
public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.TwistCollarCrossing

import PaperLib.Topology.SurfaceMappingClass.CrossCoords
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.HyperbolicCover
import PaperLib.Topology.SurfaceMappingClass.HyperbolicGeodesic
import PaperLib.Topology.SurfaceMappingClass.PantsGeodesic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Seam Rotation and Apollonian Spanning Arcs from Single-Intersection Geodesics

Constructs a seam-collar rotation `h_rot ∈ Homeomorph.isotopyIdentitySubgroup (HandleSurface g)`
and a simple planar arc `α : C(I, ℂ)` spanning `closedAnnulus apollR1 apollR2` from `apollR1` to
`apollR2` whenever a hyperbolic simple closed geodesic `geodesicSet hg β` intersects the `i`-th
handle seam image `geodesicSet hg (a i)` in a single point and is disjoint from all other handle
seam images.

## Main declarations

- `TopologicalSpace.exists_seam_rotation_to_basePt`
- `TopologicalSpace.exists_crossing_both_sides_seam`
- `TopologicalSpace.exists_seam_rotation_and_spanning_arc`
-/

public section

noncomputable section

open Complex Filter Metric Set TauCeti TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise unitInterval

namespace TopologicalSpace

/-! ### Section 1: Seam Collar Rotation to the Canonical Basepoint -/

section SeamRotation

private lemma one_mem_seamChartTarget : (1 : ℂ) ∈ seamChartTarget := by
  rw [seamChartTarget_def, Set.mem_ofPred_eq, norm_one]
  norm_num

private lemma handleSeamChart_symm_one (g : ℕ) (i : Fin g) :
    (handleSeamChart g i).symm 1 = handleBasePt g i := by
  rw [handleSeamChart_symm_apply g i one_mem_seamChartTarget]
  apply congrArg (handleQuot g)
  apply Subtype.ext
  change seamInvToOnePoint i.1 1 = seamLeftPt i.1 1
  rw [seamInvToOnePoint_def, ite_eq_left (by simp), seamLeftPt_def, seamLeftComplex_def]
  congr 1
  simp

private lemma handleBasePt_mem_handleSeamCurve (g : ℕ) (i : Fin g) :
    handleBasePt g i ∈ handleSeamCurve g i :=
  mem_handleSeamCurve_iff.mpr ⟨1, rfl⟩

private lemma handleBasePt_mem_handleSeamSource (g : ℕ) (i : Fin g) :
    handleBasePt g i ∈ handleSeamSource g i :=
  handleSeamCurve_subset_source g i (handleBasePt_mem_handleSeamCurve g i)

private lemma handleSeamChart_handleBasePt (g : ℕ) (i : Fin g) :
    handleSeamChart g i (handleBasePt g i) = 1 := by
  rw [← handleSeamChart_symm_one g i, handleSeamChart_apply_symm g i one_mem_seamChartTarget]

/-- Given `p₀ ∈ handleSeamCurve g i`, constructs an ambiently isotopic self-homeomorphism
`h_rot : HandleSurface g ≃ₜ HandleSurface g` supported inside `handleSeamSource g i` that
rotates `p₀` to `handleBasePt g i` while preserving `‖handleSeamChart g i _‖`,
`handleSeamCurve g i`, `handleSeamPosSide g i`, `handleSeamNegSide g i`, and fixing
`(handleSeamSource g i)ᶜ` pointwise. -/
theorem exists_seam_rotation_to_basePt {g : ℕ} (i : Fin g) {p₀ : HandleSurface g}
    (hp₀ : p₀ ∈ handleSeamCurve g i) :
    ∃ h_rot : HandleSurface g ≃ₜ HandleSurface g,
      h_rot ∈ Homeomorph.isotopyIdentitySubgroup (HandleSurface g) ∧
      (∀ q : HandleSurface g, q ∉ handleSeamSource g i → h_rot q = q) ∧
      (∀ q ∈ handleSeamSource g i,
        h_rot q ∈ handleSeamSource g i ∧
          ‖handleSeamChart g i (h_rot q)‖ = ‖handleSeamChart g i q‖) ∧
      h_rot p₀ = handleBasePt g i ∧
      h_rot '' handleSeamCurve g i = handleSeamCurve g i ∧
      h_rot '' handleSeamPosSide g i = handleSeamPosSide g i ∧
      h_rot '' handleSeamNegSide g i = handleSeamNegSide g i ∧
      (∀ j : Fin g, j ≠ i → ∀ q ∈ handleSeamCurve g j, h_rot q = q) := by
  have hp₀_src : p₀ ∈ handleSeamSource g i := handleSeamCurve_subset_source g i hp₀
  have hp₀_norm : ‖handleSeamChart g i p₀‖ = 1 := by
    rw [handleSeamCurve_def] at hp₀
    rcases hp₀ with ⟨w, hw, rfl⟩
    have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    have hwT : w ∈ seamChartTarget := by
      rw [seamChartTarget_def, Set.mem_ofPred_eq, hw1]; norm_num
    rw [handleSeamChart_apply_symm g i hwT, hw1]
  let u₀ : Circle := ⟨handleSeamChart g i p₀, mem_sphere_zero_iff_norm.mpr hp₀_norm⟩
  obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective u₀⁻¹
  let Φ_S : TauCeti.AmbientIsotopy Circle :=
    { toFun := fun p ↦ Circle.exp ((p.1 : ℝ) * θ₀) * p.2
      continuous_toFun :=
        (Circle.exp.continuous.comp
          ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul continuous_snd
      map_zero_left' := fun u ↦ by simp
      isHomeomorph_total' :=
        ({ toFun := fun p : I × Circle ↦ (p.1, Circle.exp ((p.1 : ℝ) * θ₀) * p.2)
           invFun := fun p : I × Circle ↦ (p.1, Circle.exp (-((p.1 : ℝ) * θ₀)) * p.2)
           left_inv := fun ⟨t, u⟩ ↦ Prod.ext rfl (by simp [← mul_assoc])
           right_inv := fun ⟨t, u⟩ ↦ Prod.ext rfl (by simp [← mul_assoc])
           continuous_toFun := continuous_fst.prodMk
             ((Circle.exp.continuous.comp
               ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).mul
                 continuous_snd)
           continuous_invFun := continuous_fst.prodMk
             ((Circle.exp.continuous.comp
               (((continuous_subtype_val.comp continuous_fst).mul continuous_const).neg)).mul
                 continuous_snd) } : (I × Circle) ≃ₜ (I × Circle)).isHomeomorph }
  have hΦS_u₀ : Φ_S.finalHomeomorph u₀ = 1 := by
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    change Circle.exp ((1 : ℝ) * θ₀) * u₀ = 1
    rw [one_mul, hθ₀, inv_mul_cancel]
  let H := collarCircleIsotopyOnAnnulus (r₁ := 3 / 4) (r₀ := 1) (r₂ := 5 / 4)
    (by norm_num) (by norm_num) (by norm_num) Φ_S
  have hH_fix : ∀ (t : I) (w : ℂ), ‖w‖ ≤ 3 / 4 ∨ 5 / 4 ≤ ‖w‖ → H.toContinuousMap (t, w) = w :=
    fun t w hw ↦ collarCircleIsotopyOnAnnulus_fix (by norm_num) (by norm_num) (by norm_num) Φ_S t hw
  obtain ⟨Φ, hΦ_in, hΦ_out⟩ := extendAmbientIsotopyToChart (handleSeamChart g i) rfl
    (r₁ := 3 / 4) (r₂ := 5 / 4) (by norm_num) (by norm_num) H hH_fix
  set h_rot := Φ.finalHomeomorph
  have hh_iso : h_rot ∈ Homeomorph.isotopyIdentitySubgroup (HandleSurface g) :=
    Homeomorph.mem_isotopyIdentitySubgroup_iff.mpr ⟨Φ, rfl⟩
  have hfix_compl : ∀ q : HandleSurface g, q ∉ handleSeamSource g i → h_rot q = q := by
    intro q hq
    rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
    refine hΦ_out 1 q ?_
    rintro ⟨w, ⟨hw1, hw2⟩, rfl⟩
    have hwT : w ∈ seamChartTarget := by
      rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨by linarith, by linarith⟩
    exact hq ((handleSeamChart g i).map_target hwT)
  have hpres_src : ∀ q ∈ handleSeamSource g i,
      h_rot q ∈ handleSeamSource g i ∧
        ‖handleSeamChart g i (h_rot q)‖ = ‖handleSeamChart g i q‖ := by
    intro q hq
    set w := handleSeamChart g i q
    have hwT : w ∈ seamChartTarget := (handleSeamChart g i).map_source hq
    by_cases hband : (3 / 4 : ℝ) ≤ ‖w‖ ∧ ‖w‖ ≤ 5 / 4
    · have hrot_q : h_rot q = (handleSeamChart g i).symm (H.toContinuousMap (1, w)) := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        have hql : q = (handleSeamChart g i).symm w := ((handleSeamChart g i).left_inv hq).symm
        conv_lhs => rw [hql]
        exact hΦ_in 1 w hband.1 hband.2
      have hHnorm : ‖H.toContinuousMap (1, w)‖ = ‖w‖ :=
        collarCircleIsotopyOnAnnulus_norm (by norm_num) (by norm_num) (by norm_num) Φ_S 1 w
      have hHT : H.toContinuousMap (1, w) ∈ seamChartTarget := by
        rw [seamChartTarget_def, Set.mem_ofPred_eq, hHnorm]; exact hwT
      refine ⟨hrot_q ▸ (handleSeamChart g i).map_target hHT, ?_⟩
      rw [hrot_q, handleSeamChart_apply_symm g i hHT, hHnorm]
    · have hq_not :
          q ∉ (handleSeamChart g i).symm '' {z : ℂ | (3 / 4 : ℝ) < ‖z‖ ∧ ‖z‖ < 5 / 4} := by
        rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
        have hzT : z ∈ seamChartTarget := by
          rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨by linarith, by linarith⟩
        have hzw : w = z := handleSeamChart_apply_symm g i hzT
        rw [← hzw] at hz1 hz2
        exact hband ⟨hz1.le, hz2.le⟩
      have hq_fix : h_rot q = q := by
        rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
        exact hΦ_out 1 q hq_not
      rw [hq_fix]; exact ⟨hq, rfl⟩
  have hsymm_src : ∀ q ∈ handleSeamSource g i,
      h_rot.symm q ∈ handleSeamSource g i ∧
        ‖handleSeamChart g i (h_rot.symm q)‖ = ‖handleSeamChart g i q‖ := by
    intro q hq
    have hmem : h_rot.symm q ∈ handleSeamSource g i := by
      by_contra hnot
      have hfix := hfix_compl (h_rot.symm q) hnot
      rw [h_rot.apply_symm_apply] at hfix
      exact hnot (hfix ▸ hq)
    have hpres := hpres_src (h_rot.symm q) hmem
    rw [h_rot.apply_symm_apply] at hpres
    exact ⟨hmem, hpres.2.symm⟩
  have hp₀_img : h_rot p₀ = handleBasePt g i := by
    have hp₀_eq : p₀ = (handleSeamChart g i).symm (u₀ : ℂ) :=
      ((handleSeamChart g i).left_inv hp₀_src).symm
    have h1 : h_rot p₀ = (handleSeamChart g i).symm (H.toContinuousMap (1, (u₀ : ℂ))) := by
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply]
      conv_lhs => rw [hp₀_eq]
      exact hΦ_in 1 (u₀ : ℂ) (by rw [Circle.norm_coe]; norm_num) (by rw [Circle.norm_coe]; norm_num)
    have h2 : H.toContinuousMap (1, (u₀ : ℂ)) = 1 := by
      have hsph := collarCircleIsotopyOnAnnulus_final_sphere
        (r₁ := 3 / 4) (r₀ := 1) (r₂ := 5 / 4) (by norm_num) (by norm_num) (by norm_num) Φ_S u₀
      rw [TauCeti.AmbientIsotopy.finalHomeomorph_apply, TauCeti.AmbientIsotopy.final_apply,
        Complex.ofReal_one, one_mul, one_mul, hΦS_u₀, Circle.coe_one] at hsph
      exact hsph
    rw [h1, h2, handleSeamChart_symm_one]
  have hmem_band_iff (S : Set ℝ) (hS : ∀ r ∈ S, (1 / 2 : ℝ) < r ∧ r < 2) :
      h_rot '' ((handleSeamChart g i).symm '' {w : ℂ | ‖w‖ ∈ S}) =
        (handleSeamChart g i).symm '' {w : ℂ | ‖w‖ ∈ S} := by
    ext q; simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨w, hwS, rfl⟩, rfl⟩
      have hwT : w ∈ seamChartTarget := hS ‖w‖ hwS
      have hsrc : (handleSeamChart g i).symm w ∈ handleSeamSource g i :=
        (handleSeamChart g i).map_target hwT
      have hpres := hpres_src _ hsrc
      refine ⟨handleSeamChart g i (h_rot ((handleSeamChart g i).symm w)), ?_,
        (handleSeamChart g i).left_inv hpres.1⟩
      rw [hpres.2, handleSeamChart_apply_symm g i hwT]
      exact hwS
    · rintro ⟨w, hwS, rfl⟩
      have hwT : w ∈ seamChartTarget := hS ‖w‖ hwS
      have hsrc : (handleSeamChart g i).symm w ∈ handleSeamSource g i :=
        (handleSeamChart g i).map_target hwT
      have hpres := hsymm_src _ hsrc
      refine ⟨h_rot.symm ((handleSeamChart g i).symm w), ⟨handleSeamChart g i
          (h_rot.symm ((handleSeamChart g i).symm w)), ?_,
        (handleSeamChart g i).left_inv hpres.1⟩, h_rot.apply_symm_apply _⟩
      rw [hpres.2, handleSeamChart_apply_symm g i hwT]
      exact hwS
  have hseam_img : h_rot '' handleSeamCurve g i = handleSeamCurve g i := by
    have heq : handleSeamCurve g i =
        (handleSeamChart g i).symm '' {w : ℂ | ‖w‖ ∈ ({1} : Set ℝ)} := by
      rw [handleSeamCurve_def]; congr 1; ext w; simp
    rw [heq]
    exact hmem_band_iff {1} (fun r hr ↦ by rw [Set.mem_singleton_iff.mp hr]; norm_num)
  have hpos_img : h_rot '' handleSeamPosSide g i = handleSeamPosSide g i := by
    have heq : handleSeamPosSide g i =
        (handleSeamChart g i).symm '' {w : ℂ | ‖w‖ ∈ Set.Ioo (1 : ℝ) 2} := by
      rw [handleSeamPosSide_def]; rfl
    rw [heq]
    exact hmem_band_iff (Set.Ioo 1 2) (fun r hr ↦ ⟨by linarith [hr.1], hr.2⟩)
  have hneg_img : h_rot '' handleSeamNegSide g i = handleSeamNegSide g i := by
    have heq : handleSeamNegSide g i =
        (handleSeamChart g i).symm '' {w : ℂ | ‖w‖ ∈ Set.Ioo (1 / 2 : ℝ) 1} := by
      rw [handleSeamNegSide_def]; rfl
    rw [heq]
    exact hmem_band_iff (Set.Ioo (1 / 2) 1) (fun r hr ↦ ⟨hr.1, by linarith [hr.2]⟩)
  have hfix_other : ∀ j : Fin g, j ≠ i → ∀ q ∈ handleSeamCurve g j, h_rot q = q := fun j hji q hq ↦
    hfix_compl q (Set.disjoint_left.mp (disjoint_handleSeamSource hji)
      (handleSeamCurve_subset_source g j hq))
  exact ⟨h_rot, hh_iso, hfix_compl, hpres_src, hp₀_img, hseam_img, hpos_img, hneg_img, hfix_other⟩

end SeamRotation

/-! ### Section 2: Polar Box Neighborhoods and Two-Sided Seam Crossing -/

section LocalCrossing

private lemma exists_polar_box_nhds (u₀ : Circle) {W : Set ℂ}
    (hW_open : IsOpen W) (hu₀ : (u₀ : ℂ) ∈ W) :
    ∃ W₀ W_pos W_neg : Set ℂ,
      IsOpen W₀ ∧
      (u₀ : ℂ) ∈ W₀ ∧
      W₀ ⊆ W ∩ seamChartTarget ∧
      IsConnected W_pos ∧
      W_pos = W₀ ∩ {w : ℂ | 1 < ‖w‖} ∧
      IsConnected W_neg ∧
      W_neg = W₀ ∩ {w : ℂ | ‖w‖ < 1} := by
  let polar : ℝ × ℝ → ℂ := fun p ↦ (p.1 : ℂ) * (u₀ : ℂ) * (Circle.exp p.2 : ℂ)
  have hpolar_cont : Continuous polar :=
    ((Complex.continuous_ofReal.comp continuous_fst).mul continuous_const).mul
      (continuous_subtype_val.comp (Circle.exp.continuous.comp continuous_snd))
  have hpolar_10 : polar (1, 0) = (u₀ : ℂ) := by simp [polar]
  have hW_int : IsOpen (W ∩ seamChartTarget) := hW_open.inter isOpen_seamChartTarget
  have hu₀_T : (u₀ : ℂ) ∈ W ∩ seamChartTarget := by
    refine ⟨hu₀, ?_⟩
    rw [seamChartTarget_def, Set.mem_ofPred_eq, Circle.norm_coe]; norm_num
  have hpre_open : IsOpen (polar ⁻¹' (W ∩ seamChartTarget)) := hW_int.preimage hpolar_cont
  obtain ⟨η, hη_pos, hη_ball⟩ :=
    Metric.isOpen_iff.mp hpre_open (1, 0) (by simpa [hpolar_10] using hu₀_T)
  let ρ : ℝ := min (η / 2) (1 / 4)
  have hρ_pos : 0 < ρ := lt_min (half_pos hη_pos) (by norm_num)
  have hρ_lt_η : ρ < η := (min_le_left _ _).trans_lt (half_lt_self hη_pos)
  have hρ_le_q : ρ ≤ 1 / 4 := min_le_right _ _
  have hρ_lt_pi2 : ρ < Real.pi / 2 := by
    have : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
    linarith
  let W₀ : Set ℂ :=
    {w : ℂ | 1 - ρ < ‖w‖ ∧ ‖w‖ < 1 + ρ ∧
      0 < (w * star (u₀ : ℂ)).re ∧ |Complex.arg (w * star (u₀ : ℂ))| < ρ}
  have hmul_star : (u₀ : ℂ) * star (u₀ : ℂ) = 1 := by
    rw [show star (u₀ : ℂ) = starRingEnd ℂ (u₀ : ℂ) from rfl, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Circle.norm_coe]
    simp
  have hstar_mul : star (u₀ : ℂ) * (u₀ : ℂ) = 1 := by rw [mul_comm, hmul_star]
  have hW₀_open : IsOpen W₀ := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have hnorm_lo : {z : ℂ | 1 - ρ < ‖z‖} ∈ 𝓝 w :=
      (isOpen_lt continuous_const continuous_norm).mem_nhds hw.1
    have hnorm_hi : {z : ℂ | ‖z‖ < 1 + ρ} ∈ 𝓝 w :=
      (isOpen_lt continuous_norm continuous_const).mem_nhds hw.2.1
    have hre_open : IsOpen {z : ℂ | 0 < (z * star (u₀ : ℂ)).re} :=
      isOpen_lt continuous_const (Complex.continuous_re.comp (continuous_id.mul continuous_const))
    have hre_mem : {z : ℂ | 0 < (z * star (u₀ : ℂ)).re} ∈ 𝓝 w := hre_open.mem_nhds hw.2.2.1
    have hslit : w * star (u₀ : ℂ) ∈ Complex.slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl hw.2.2.1)
    have harg_at : ContinuousAt (fun z : ℂ ↦ |Complex.arg (z * star (u₀ : ℂ))|) w :=
      ContinuousAt.abs
        ((Complex.continuousAt_arg hslit).comp
          (f := fun z : ℂ ↦ z * star (u₀ : ℂ)) (continuousAt_id.mul continuousAt_const))
    have harg_mem : {z : ℂ | |Complex.arg (z * star (u₀ : ℂ))| < ρ} ∈ 𝓝 w :=
      harg_at.eventually (isOpen_Iio.mem_nhds hw.2.2.2)
    filter_upwards [hnorm_lo, hnorm_hi, hre_mem, harg_mem] with z hz1 hz2 hz3 hz4
    exact ⟨hz1, hz2, hz3, hz4⟩
  have hu₀_W₀ : (u₀ : ℂ) ∈ W₀ := by
    refine ⟨by rw [Circle.norm_coe]; linarith, by rw [Circle.norm_coe]; linarith, ?_, ?_⟩
    · rw [hmul_star]; simp
    · rw [hmul_star, Complex.arg_one, abs_zero]; exact hρ_pos
  have hpolar_norm : ∀ {r θ : ℝ}, 0 < r → ‖polar (r, θ)‖ = r := by
    intro r θ hr_pos
    dsimp only [polar]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Circle.norm_coe, Circle.norm_coe, mul_one, mul_one]
  have hpolar_eq : ∀ {r θ : ℝ}, r ∈ Set.Ioo (1 - ρ) (1 + ρ) → θ ∈ Set.Ioo (-ρ) ρ →
      polar (r, θ) ∈ W₀ := by
    intro r θ hr hθ
    have hr_pos : 0 < r := by linarith [hr.1]
    have hnorm := hpolar_norm (θ := θ) hr_pos
    have hprod : polar (r, θ) * star (u₀ : ℂ) = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [polar]; rw [Circle.coe_exp]
      calc (r : ℂ) * (u₀ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * star (u₀ : ℂ)
          = (r : ℂ) * ((u₀ : ℂ) * star (u₀ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I) := by ring
        _ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by rw [hmul_star, mul_one]
    have hcos_pos : 0 < Real.cos θ :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hre_pos : 0 < (polar (r, θ) * star (u₀ : ℂ)).re := by
      rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
        zero_mul, sub_zero]
      exact mul_pos hr_pos hcos_pos
    have harg_eq : Complex.arg (polar (r, θ) * star (u₀ : ℂ)) = θ := by
      rw [hprod, Complex.arg_real_mul _ hr_pos, Complex.arg_exp_mul_I]
      exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [hθ.1, Real.pi_pos],
        by linarith [hθ.2, Real.pi_pos]⟩
    refine ⟨by rw [hnorm]; exact hr.1, by rw [hnorm]; exact hr.2, hre_pos, ?_⟩
    rw [harg_eq, abs_lt]; exact hθ
  have hW₀_eq_img : W₀ = polar '' (Set.Ioo (1 - ρ) (1 + ρ) ×ˢ Set.Ioo (-ρ) ρ) := by
    ext w; constructor
    · intro hw
      refine ⟨(‖w‖, Complex.arg (w * star (u₀ : ℂ))), ⟨⟨hw.1, hw.2.1⟩, abs_lt.mp hw.2.2.2⟩, ?_⟩
      dsimp only [polar]; rw [Circle.coe_exp]
      have hnz : ‖w * star (u₀ : ℂ)‖ = ‖w‖ := by
        rw [norm_mul, norm_star, Circle.norm_coe, mul_one]
      have hrec := Complex.norm_mul_exp_arg_mul_I (w * star (u₀ : ℂ))
      rw [hnz] at hrec
      calc (‖w‖ : ℂ) * (u₀ : ℂ) * Complex.exp ((Complex.arg (w * star (u₀ : ℂ)) : ℂ) * Complex.I)
          = ((‖w‖ : ℂ) * Complex.exp ((Complex.arg (w * star (u₀ : ℂ)) : ℂ) * Complex.I)) *
              (u₀ : ℂ) := by ring
        _ = (w * star (u₀ : ℂ)) * (u₀ : ℂ) := by rw [hrec]
        _ = w * (star (u₀ : ℂ) * (u₀ : ℂ)) := by ring
        _ = w := by rw [hstar_mul, mul_one]
    · rintro ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩; exact hpolar_eq hr hθ
  have hW₀_sub : W₀ ⊆ W ∩ seamChartTarget := by
    rw [hW₀_eq_img]
    rintro _ ⟨⟨r, θ⟩, ⟨hr, hθ⟩, rfl⟩
    refine hη_ball ?_
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, abs_lt,
      abs_lt]
    exact ⟨⟨by linarith [hr.1], by linarith [hr.2]⟩, ⟨by linarith [hθ.1], by linarith [hθ.2]⟩⟩
  let W_pos : Set ℂ := W₀ ∩ {w : ℂ | 1 < ‖w‖}
  let W_neg : Set ℂ := W₀ ∩ {w : ℂ | ‖w‖ < 1}
  have hW_pos_img : W_pos = polar '' (Set.Ioo 1 (1 + ρ) ×ˢ Set.Ioo (-ρ) ρ) := by
    ext w
    simp only [W_pos, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod,
      Set.mem_Ioo]
    constructor
    · rintro ⟨hw, h1⟩
      obtain ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩ := hW₀_eq_img ▸ hw
      rw [hpolar_norm (by linarith)] at h1
      exact ⟨(r, θ), ⟨⟨h1, hr2⟩, hθ⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
      exact ⟨hpolar_eq ⟨by linarith, hr2⟩ hθ, by rw [hpolar_norm (by linarith)]; exact hr1⟩
  have hW_neg_img : W_neg = polar '' (Set.Ioo (1 - ρ) 1 ×ˢ Set.Ioo (-ρ) ρ) := by
    ext w
    simp only [W_neg, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod,
      Set.mem_Ioo]
    constructor
    · rintro ⟨hw, h1⟩
      obtain ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩ := hW₀_eq_img ▸ hw
      rw [hpolar_norm (by linarith)] at h1
      exact ⟨(r, θ), ⟨⟨hr1, h1⟩, hθ⟩, rfl⟩
    · rintro ⟨⟨r, θ⟩, ⟨⟨hr1, hr2⟩, hθ⟩, rfl⟩
      exact ⟨hpolar_eq ⟨hr1, by linarith⟩ hθ, by rw [hpolar_norm (by linarith)]; exact hr2⟩
  have hW_pos_conn : IsConnected W_pos := by
    rw [hW_pos_img]
    exact ((isConnected_Ioo (by linarith : (1 : ℝ) < 1 + ρ)).prod
      (isConnected_Ioo (by linarith : -ρ < ρ))).image polar hpolar_cont.continuousOn
  have hW_neg_conn : IsConnected W_neg := by
    rw [hW_neg_img]
    exact ((isConnected_Ioo (by linarith : 1 - ρ < (1 : ℝ))).prod
      (isConnected_Ioo (by linarith : -ρ < ρ))).image polar hpolar_cont.continuousOn
  exact ⟨W₀, W_pos, W_neg, hW₀_open, hu₀_W₀, hW₀_sub, hW_pos_conn, rfl, hW_neg_conn, rfl⟩

/-- If `e : HandleSurface g ≃ₜ HyperbolicSurface g hg` sends `handleSeamCurve g i` onto
`geodesicSet hg a_i` and `(geodesicSet hg a_i ∩ geodesicSet hg β).ncard = 1`, then the pullback
curve `C₀ := e.symm '' geodesicSet hg β` intersects `handleSeamCurve g i` at a unique point `p₀`
and enters both `handleSeamPosSide g i` and `handleSeamNegSide g i` inside every open neighborhood
of `p₀`. -/
theorem exists_crossing_both_sides_seam {g : ℕ} (hg : 2 ≤ g)
    (e : HandleSurface g ≃ₜ HyperbolicSurface g hg) (i : Fin g)
    (a_i β : EssentialCurveClass (HyperbolicSurface g hg))
    (he_i : e '' handleSeamCurve g i = geodesicSet hg a_i)
    (hcard : (geodesicSet hg a_i ∩ geodesicSet hg β).ncard = 1) :
    ∃ p₀ : HandleSurface g,
      (e.symm '' geodesicSet hg β) ∩ handleSeamCurve g i = {p₀} ∧
      ∀ U : Set (HandleSurface g), IsOpen U → p₀ ∈ U →
        (U ∩ (e.symm '' geodesicSet hg β) ∩ handleSeamPosSide g i).Nonempty ∧
        (U ∩ (e.symm '' geodesicSet hg β) ∩ handleSeamNegSide g i).Nonempty := by
  set A := geodesicSet hg a_i
  set B := geodesicSet hg β
  set C₀ := e.symm '' B
  have hA_ne_B : A ≠ B := by
    intro hAB
    rw [hAB, Set.inter_self] at hcard
    obtain ⟨p, hp⟩ := Set.ncard_eq_one.mp hcard
    exact not_isEssentialSimpleClosedCurve_singleton p (hp ▸ geodesicSet_isEssential hg β)
  obtain ⟨x₀, hx₀_inter⟩ := Set.ncard_eq_one.mp hcard
  set p₀ : HandleSurface g := e.symm x₀
  have hp₀_inter : C₀ ∩ handleSeamCurve g i = {p₀} := by
    ext q
    simp only [C₀, Set.mem_inter_iff, Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨y, hyB, rfl⟩, hqS⟩
      have hyA : y ∈ A := he_i ▸ ⟨e.symm y, hqS, e.apply_symm_apply y⟩
      have hyx : y = x₀ := Set.mem_singleton_iff.mp (hx₀_inter ▸ ⟨hyA, hyB⟩)
      rw [hyx]
    · rintro rfl
      have hx₀_mem : x₀ ∈ A ∩ B := hx₀_inter ▸ Set.mem_singleton x₀
      refine ⟨⟨x₀, hx₀_mem.2, rfl⟩, ?_⟩
      obtain ⟨q', hq'S, hq'e⟩ := he_i.symm ▸ hx₀_mem.1
      have hqp : p₀ = q' := by change e.symm x₀ = q'; rw [← hq'e, e.symm_apply_apply]
      rw [hqp]; exact hq'S
  have hp₀_seam : p₀ ∈ handleSeamCurve g i := (hp₀_inter ▸ Set.mem_singleton p₀).2
  have hp₀_src : p₀ ∈ handleSeamSource g i := handleSeamCurve_subset_source g i hp₀_seam
  have hp₀_norm : ‖handleSeamChart g i p₀‖ = 1 := by
    rw [handleSeamCurve_def] at hp₀_seam
    rcases hp₀_seam with ⟨w, hw, hw_eq⟩
    have hw1 : ‖w‖ = 1 := by simpa [Metric.mem_sphere] using hw
    have hwT : w ∈ seamChartTarget := by
      rw [seamChartTarget_def, Set.mem_ofPred_eq, hw1]; norm_num
    rw [← hw_eq, handleSeamChart_apply_symm g i hwT, hw1]
  let u₀ : Circle := ⟨handleSeamChart g i p₀, mem_sphere_zero_iff_norm.mpr hp₀_norm⟩
  obtain ⟨δ, hδ, hφ_oe, -, hφ_core⟩ :=
    exists_geodesicCollar_disjoint_openEmbedding hg a_i isClosed_empty (Set.disjoint_empty _)
  set rA := geodesicRep hg a_i
  set rB := geodesicRep hg β
  set eA := annularCoverHomeo hg rA.γ rA.mem rA.ne_one
  set pA := annularCoverProj hg rA.γ rA.mem rA.ne_one
  let φ_geo : Circle × Set.Ioo (-δ) δ → HyperbolicSurface g hg :=
    fun q ↦ pA (eA.symm (q.1, q.2.1))
  have hφ_core' : φ_geo '' (Set.univ ×ˢ {⟨(0 : ℝ), neg_lt_zero.mpr hδ, hδ⟩}) = A := hφ_core
  let U_pos : Set (HyperbolicSurface g hg) :=
    φ_geo '' (Set.univ ×ˢ {t : Set.Ioo (-δ) δ | 0 < t.1})
  let U_neg : Set (HyperbolicSurface g hg) :=
    φ_geo '' (Set.univ ×ˢ {t : Set.Ioo (-δ) δ | t.1 < 0})
  have hU_pos_open : IsOpen U_pos :=
    hφ_oe.isOpenMap _ (isOpen_univ.prod (isOpen_lt continuous_const continuous_subtype_val))
  have hU_neg_open : IsOpen U_neg :=
    hφ_oe.isOpenMap _ (isOpen_univ.prod (isOpen_lt continuous_subtype_val continuous_const))
  have hU_disj : Disjoint U_pos U_neg := by
    rw [Set.disjoint_left]
    rintro _ ⟨q₁, ⟨-, h1⟩, rfl⟩ ⟨q₂, ⟨-, h2⟩, hEq⟩
    have hq : q₂ = q₁ := hφ_oe.injective hEq
    have hq2 : q₂.2.1 < 0 := h2
    rw [hq] at hq2
    linarith [show (0 : ℝ) < q₁.2.1 from h1]
  have hU_pos_notA : ∀ y ∈ U_pos, y ∉ A := by
    rintro _ ⟨q, ⟨-, hgt⟩, rfl⟩ hA
    rw [← hφ_core'] at hA
    obtain ⟨q₀, ⟨-, hq₀⟩, hEq⟩ := hA
    have h0 : q.2.1 = 0 := by
      have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (hφ_oe.injective hEq.symm)
      exact h1.trans (congrArg Subtype.val hq₀)
    linarith [show (0 : ℝ) < q.2.1 from hgt]
  have hU_neg_notA : ∀ y ∈ U_neg, y ∉ A := by
    rintro _ ⟨q, ⟨-, hlt⟩, rfl⟩ hA
    rw [← hφ_core'] at hA
    obtain ⟨q₀, ⟨-, hq₀⟩, hEq⟩ := hA
    have h0 : q.2.1 = 0 := by
      have h1 := congrArg (fun p : Circle × Set.Ioo (-δ) δ ↦ p.2.1) (hφ_oe.injective hEq.symm)
      exact h1.trans (congrArg Subtype.val hq₀)
    linarith [show q.2.1 < (0 : ℝ) from hlt]
  have hrange_sdiff : Set.range φ_geo \ A ⊆ U_pos ∪ U_neg := by
    rintro _ ⟨⟨⟨u, t⟩, rfl⟩, hnotA⟩
    have ht0 : t.1 ≠ 0 := by
      intro ht
      apply hnotA
      rw [← hφ_core']
      exact ⟨(u, ⟨0, neg_lt_zero.mpr hδ, hδ⟩), ⟨trivial, rfl⟩,
        congrArg φ_geo (Prod.ext rfl (Subtype.ext ht.symm))⟩
    rcases lt_or_gt_of_ne ht0 with hlt | hgt
    · exact Or.inr ⟨(u, t), ⟨trivial, hlt⟩, rfl⟩
    · exact Or.inl ⟨(u, t), ⟨trivial, hgt⟩, rfl⟩
  obtain ⟨δ₀, hδ₀, hne₀, hint₀, hcover⟩ :=
    exists_crossing_lift_of_inter_eq_one hg rA.mem rA.ne_one rB.mem rB.ne_one hA_ne_B hcard
  set hA := hyperbolicAxisFrame g hg rA.γ rA.mem rA.ne_one
  set hB := hyperbolicAxisFrame g hg rB.γ rB.mem rB.ne_one
  set Φ := crossCoordsHomeo hA (δ₀ * hB) hne₀ hint₀
  let γ : ℝ → HyperbolicSurface g hg := fun r ↦ hyperbolicSurfaceProj g hg (Φ (r, 0))
  have hγ_cont : Continuous γ :=
    (isCoveringMap_hyperbolicSurfaceProj g hg).continuous.comp
      (Φ.continuous.comp (continuous_id.prodMk continuous_const))
  have hγ0_eq : γ 0 = x₀ := by
    have hx₀_mem : x₀ ∈ A ∩ B := hx₀_inter ▸ Set.mem_singleton x₀
    exact (Set.mem_singleton_iff.mp (hcover hx₀_mem)).symm
  have hγ_props : ∀ r : ℝ, |r| < δ →
      γ r ∈ B ∧ (r < 0 → γ r ∈ U_neg) ∧ (0 < r → γ r ∈ U_pos) := by
    intro r hr
    have hrIoo : r ∈ Set.Ioo (-δ) δ := abs_lt.mp hr
    have hmemB : γ r ∈ B := by
      rw [show B = closedGeodesicSet hg rB.γ rB.mem rB.ne_one from rfl,
        closedGeodesicSet_eq_image_hyperbolicAxis]
      refine ⟨δ₀⁻¹ • Φ (r, 0), ?_,
        hyperbolicSurfaceProj_smul g hg ⟨δ₀⁻¹, Subgroup.inv_mem _ hδ₀⟩ (Φ (r, 0))⟩
      rw [hyperbolicAxis_def, mem_range_geodesicLine_iff, ← geodesicCoordR_mul_smul δ₀,
        smul_inv_smul, geodesicCoordR_crossCoordsHomeo_right]
    have hφ_eq : φ_geo ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1,
        ⟨r, hrIoo⟩) = γ r := by
      have h2 : (eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).2 = r := by
        change (annularCoverHomeo hg rA.γ rA.mem rA.ne_one _).2 = r
        rw [annularCoverHomeo_apply_geodesicCoord hg rA.mem rA.ne_one,
          geodesicCoordR_crossCoordsHomeo_left]
      have hpair : ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1, r) =
          eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0))) :=
        Prod.ext rfl h2.symm
      change pA (eA.symm ((eA (annularCoverQuot hg rA.γ rA.mem rA.ne_one (Φ (r, 0)))).1, r)) = _
      rw [hpair, eA.symm_apply_apply]
      exact annularCoverProj_quot hg rA.mem rA.ne_one (Φ (r, 0))
    exact ⟨hmemB, fun hlt ↦ ⟨(_, ⟨r, hrIoo⟩), ⟨trivial, hlt⟩, hφ_eq⟩,
      fun hgt ↦ ⟨(_, ⟨r, hrIoo⟩), ⟨trivial, hgt⟩, hφ_eq⟩⟩
  refine ⟨p₀, hp₀_inter, fun U hU_open hp₀_U ↦ ?_⟩
  let N₀ : Set (HandleSurface g) := U ∩ handleSeamSource g i ∩ e ⁻¹' Set.range φ_geo
  have hN₀_open : IsOpen N₀ :=
    (hU_open.inter (isOpen_handleSeamSource g i)).inter
      (hφ_oe.isOpen_range.preimage e.continuous)
  have hp₀_N₀ : p₀ ∈ N₀ := by
    refine ⟨⟨hp₀_U, hp₀_src⟩, ?_⟩
    change e p₀ ∈ Set.range φ_geo
    have he_p₀ : e p₀ ∈ A := he_i ▸ ⟨p₀, hp₀_seam, rfl⟩
    rw [← hφ_core'] at he_p₀
    rcases he_p₀ with ⟨q, -, hq⟩
    exact ⟨q, hq⟩
  let W : Set ℂ := seamChartTarget ∩ (handleSeamChart g i).symm ⁻¹' N₀
  have hW_open : IsOpen W :=
    (handleSeamChart g i).continuousOn_invFun.isOpen_inter_preimage isOpen_seamChartTarget hN₀_open
  have hu₀_W : (u₀ : ℂ) ∈ W := by
    refine ⟨?_, ?_⟩
    · rw [seamChartTarget_def, Set.mem_ofPred_eq, Circle.norm_coe]; norm_num
    · change (handleSeamChart g i).symm (handleSeamChart g i p₀) ∈ N₀
      rw [(handleSeamChart g i).left_inv hp₀_src]
      exact hp₀_N₀
  obtain ⟨W₀, W_pos, W_neg, hW₀_open, hu₀_W₀, hW₀_sub, hW_pos_conn, hW_pos_eq,
      hW_neg_conn, hW_neg_eq⟩ := exists_polar_box_nhds u₀ hW_open hu₀_W
  let V₀ : Set (HandleSurface g) := (handleSeamChart g i).symm '' W₀
  let V_pos : Set (HandleSurface g) := (handleSeamChart g i).symm '' W_pos
  let V_neg : Set (HandleSurface g) := (handleSeamChart g i).symm '' W_neg
  have hV₀_open : IsOpen V₀ := by
    have hEq : V₀ = (handleSeamChart g i).source ∩ handleSeamChart g i ⁻¹' W₀ :=
      (handleSeamChart g i).symm_image_eq_source_inter_preimage
        (hW₀_sub.trans Set.inter_subset_right)
    rw [hEq]
    exact (handleSeamChart g i).continuousOn_toFun.isOpen_inter_preimage
      (handleSeamChart g i).open_source hW₀_open
  have hp₀_V₀ : p₀ ∈ V₀ :=
    ⟨(u₀ : ℂ), hu₀_W₀, (handleSeamChart g i).left_inv hp₀_src⟩
  have hV₀_sub_N₀ : V₀ ⊆ N₀ := by
    rintro _ ⟨w, hw, rfl⟩
    exact (hW₀_sub hw).1.2
  have hV_pos_sub_side : V_pos ⊆ handleSeamPosSide g i := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hW_pos_eq] at hw
    rw [handleSeamPosSide_def]
    exact ⟨w, ⟨hw.2, (hW₀_sub hw.1).2.2⟩, rfl⟩
  have hV_neg_sub_side : V_neg ⊆ handleSeamNegSide g i := by
    rintro _ ⟨w, hw, rfl⟩
    rw [hW_neg_eq] at hw
    rw [handleSeamNegSide_def]
    exact ⟨w, ⟨(hW₀_sub hw.1).2.1, hw.2⟩, rfl⟩
  have hV_pos_conn : IsConnected (e '' V_pos) := by
    have hV : IsConnected V_pos :=
      hW_pos_conn.image (handleSeamChart g i).symm
        ((handleSeamChart g i).continuousOn_invFun.mono fun w hw ↦
          (hW₀_sub (hW_pos_eq ▸ hw).1).2)
    exact hV.image e e.continuous.continuousOn
  have hV_neg_conn : IsConnected (e '' V_neg) := by
    have hV : IsConnected V_neg :=
      hW_neg_conn.image (handleSeamChart g i).symm
        ((handleSeamChart g i).continuousOn_invFun.mono fun w hw ↦
          (hW₀_sub (hW_neg_eq ▸ hw).1).2)
    exact hV.image e e.continuous.continuousOn
  have heV_pos_sub : e '' V_pos ⊆ U_pos ∪ U_neg := by
    rintro _ ⟨q, hq, rfl⟩
    have hq_V₀ : q ∈ V₀ := by
      rcases hq with ⟨w, hw, rfl⟩; exact ⟨w, (hW_pos_eq ▸ hw).1, rfl⟩
    refine hrange_sdiff ⟨(hV₀_sub_N₀ hq_V₀).2, ?_⟩
    intro hA
    obtain ⟨q', hq'S, hq'e⟩ := he_i.symm ▸ hA
    have hqq' : q = q' := e.injective hq'e.symm
    rw [hqq'] at hq
    rcases hq with ⟨w, hw, hqw⟩
    rw [hW_pos_eq] at hw
    have hwT : w ∈ seamChartTarget := (hW₀_sub hw.1).2
    rw [handleSeamCurve_def] at hq'S
    rcases hq'S with ⟨w', hw', hqw'⟩
    have hw'1 : ‖w'‖ = 1 := by simpa [Metric.mem_sphere] using hw'
    have hw'T : w' ∈ seamChartTarget := by
      rw [seamChartTarget_def, Set.mem_ofPred_eq, hw'1]; norm_num
    have hww' : w = w' := by
      have h1 := congrArg (handleSeamChart g i) (hqw.trans hqw'.symm)
      rwa [handleSeamChart_apply_symm g i hwT, handleSeamChart_apply_symm g i hw'T] at h1
    have hgt : 1 < ‖w‖ := hw.2
    rw [hww', hw'1] at hgt
    exact lt_irrefl _ hgt
  have heV_neg_sub : e '' V_neg ⊆ U_pos ∪ U_neg := by
    rintro _ ⟨q, hq, rfl⟩
    have hq_V₀ : q ∈ V₀ := by
      rcases hq with ⟨w, hw, rfl⟩; exact ⟨w, (hW_neg_eq ▸ hw).1, rfl⟩
    refine hrange_sdiff ⟨(hV₀_sub_N₀ hq_V₀).2, ?_⟩
    intro hA
    obtain ⟨q', hq'S, hq'e⟩ := he_i.symm ▸ hA
    have hqq' : q = q' := e.injective hq'e.symm
    rw [hqq'] at hq
    rcases hq with ⟨w, hw, hqw⟩
    rw [hW_neg_eq] at hw
    have hwT : w ∈ seamChartTarget := (hW₀_sub hw.1).2
    rw [handleSeamCurve_def] at hq'S
    rcases hq'S with ⟨w', hw', hqw'⟩
    have hw'1 : ‖w'‖ = 1 := by simpa [Metric.mem_sphere] using hw'
    have hw'T : w' ∈ seamChartTarget := by
      rw [seamChartTarget_def, Set.mem_ofPred_eq, hw'1]; norm_num
    have hww' : w = w' := by
      have h1 := congrArg (handleSeamChart g i) (hqw.trans hqw'.symm)
      rwa [handleSeamChart_apply_symm g i hwT, handleSeamChart_apply_symm g i hw'T] at h1
    have hlt : ‖w‖ < 1 := hw.2
    rw [hww', hw'1] at hlt
    exact lt_irrefl _ hlt
  have hsplit_conn (S : Set (HyperbolicSurface g hg)) (hS_conn : IsConnected S)
      (hS_sub : S ⊆ U_pos ∪ U_neg) : S ⊆ U_pos ∨ S ⊆ U_neg := by
    by_cases h1 : (S ∩ U_pos).Nonempty
    · left
      intro y hy
      by_contra hnot
      have hy_neg : y ∈ U_neg := (hS_sub hy).resolve_left hnot
      obtain ⟨z, -, hz1, hz2⟩ := hS_conn.isPreconnected U_pos U_neg hU_pos_open hU_neg_open
        hS_sub h1 ⟨y, hy, hy_neg⟩
      exact Set.disjoint_left.mp hU_disj hz1 hz2
    · right
      intro y hy
      exact (hS_sub hy).resolve_left fun hpos ↦ h1 ⟨y, hy, hpos⟩
  have hpos_side := hsplit_conn (e '' V_pos) hV_pos_conn heV_pos_sub
  have hneg_side := hsplit_conn (e '' V_neg) hV_neg_conn heV_neg_sub
  have heV₀_open : IsOpen (e '' V₀) := e.isOpenMap _ hV₀_open
  have hx₀_eV₀ : γ 0 ∈ e '' V₀ := by
    rw [hγ0_eq]
    exact ⟨p₀, hp₀_V₀, e.apply_symm_apply x₀⟩
  have hγ_pre_open : IsOpen (γ ⁻¹' (e '' V₀)) := heV₀_open.preimage hγ_cont
  obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.isOpen_iff.mp hγ_pre_open 0 hx₀_eV₀
  let r₀ : ℝ := min (δ / 2) (ε / 2)
  have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ) (half_pos hε_pos)
  have hr₀_lt_δ : r₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hr₀_lt_ε : r₀ < ε := (min_le_right _ _).trans_lt (half_lt_self hε_pos)
  have hγ_pos_mem : γ r₀ ∈ e '' V₀ :=
    hε_ball (by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr₀_pos]; exact hr₀_lt_ε)
  have hγ_neg_mem : γ (-r₀) ∈ e '' V₀ :=
    hε_ball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hr₀_pos]; exact hr₀_lt_ε)
  have hγ_pos_p := hγ_props r₀ (by rw [abs_of_pos hr₀_pos]; exact hr₀_lt_δ)
  have hγ_neg_p := hγ_props (-r₀) (by rw [abs_neg, abs_of_pos hr₀_pos]; exact hr₀_lt_δ)
  set q_pos : HandleSurface g := e.symm (γ r₀)
  set q_neg : HandleSurface g := e.symm (γ (-r₀))
  have hq_mem_union (y : HyperbolicSurface g hg) (hyV : y ∈ e '' V₀) (hyNotA : y ∉ A) :
      e.symm y ∈ V_pos ∪ V_neg := by
    obtain ⟨q, ⟨w, hw, rfl⟩, hqe⟩ := hyV
    have hq_eq : e.symm y = (handleSeamChart g i).symm w := by
      rw [← hqe, e.symm_apply_apply]
    rw [hq_eq]
    have hw_ne1 : ‖w‖ ≠ 1 := by
      intro h1
      apply hyNotA
      rw [← hqe, ← he_i]
      exact ⟨(handleSeamChart g i).symm w, ⟨w, mem_sphere_zero_iff_norm.mpr h1, rfl⟩, rfl⟩
    rcases lt_or_gt_of_ne hw_ne1 with hlt | hgt
    · exact Or.inr ⟨w, hW_neg_eq.symm ▸ ⟨hw, hlt⟩, rfl⟩
    · exact Or.inl ⟨w, hW_pos_eq.symm ▸ ⟨hw, hgt⟩, rfl⟩
  have hq_pos_u : q_pos ∈ V_pos ∪ V_neg :=
    hq_mem_union (γ r₀) hγ_pos_mem (hU_pos_notA _ (hγ_pos_p.2.2 hr₀_pos))
  have hq_neg_u : q_neg ∈ V_pos ∪ V_neg :=
    hq_mem_union (γ (-r₀)) hγ_neg_mem (hU_neg_notA _ (hγ_neg_p.2.1 (neg_lt_zero.mpr hr₀_pos)))
  have hq_pos_UC : q_pos ∈ U ∩ C₀ := by
    obtain ⟨q, hqV₀, hqe⟩ := hγ_pos_mem
    have hqq : q_pos = q := by change e.symm (γ r₀) = q; rw [← hqe, e.symm_apply_apply]
    exact ⟨hqq ▸ (hV₀_sub_N₀ hqV₀).1.1, ⟨γ r₀, hγ_pos_p.1, rfl⟩⟩
  have hq_neg_UC : q_neg ∈ U ∩ C₀ := by
    obtain ⟨q, hqV₀, hqe⟩ := hγ_neg_mem
    have hqq : q_neg = q := by change e.symm (γ (-r₀)) = q; rw [← hqe, e.symm_apply_apply]
    exact ⟨hqq ▸ (hV₀_sub_N₀ hqV₀).1.1, ⟨γ (-r₀), hγ_neg_p.1, rfl⟩⟩
  rcases hpos_side with hpUpos | hpUneg <;> rcases hneg_side with hnUpos | hnUneg
  · exfalso
    have hy_in_pos : γ (-r₀) ∈ U_pos := by
      rcases hq_neg_u with h1 | h2
      · exact hpUpos ⟨q_neg, h1, e.apply_symm_apply _⟩
      · exact hnUpos ⟨q_neg, h2, e.apply_symm_apply _⟩
    exact Set.disjoint_left.mp hU_disj hy_in_pos (hγ_neg_p.2.1 (neg_lt_zero.mpr hr₀_pos))
  · refine ⟨⟨q_pos, hq_pos_UC, hV_pos_sub_side ?_⟩, ⟨q_neg, hq_neg_UC, hV_neg_sub_side ?_⟩⟩
    · refine hq_pos_u.resolve_right fun hneg ↦ Set.disjoint_left.mp hU_disj
        (hγ_pos_p.2.2 hr₀_pos) (hnUneg ⟨q_pos, hneg, e.apply_symm_apply _⟩)
    · refine hq_neg_u.resolve_left fun hpos ↦ Set.disjoint_left.mp hU_disj
        (hpUpos ⟨q_neg, hpos, e.apply_symm_apply _⟩) (hγ_neg_p.2.1 (neg_lt_zero.mpr hr₀_pos))
  · refine ⟨⟨q_neg, hq_neg_UC, hV_pos_sub_side ?_⟩, ⟨q_pos, hq_pos_UC, hV_neg_sub_side ?_⟩⟩
    · refine hq_neg_u.resolve_right fun hneg ↦ Set.disjoint_left.mp hU_disj
        (hnUpos ⟨q_neg, hneg, e.apply_symm_apply _⟩) (hγ_neg_p.2.1 (neg_lt_zero.mpr hr₀_pos))
    · refine hq_pos_u.resolve_left fun hpos ↦ Set.disjoint_left.mp hU_disj
        (hγ_pos_p.2.2 hr₀_pos) (hpUneg ⟨q_pos, hpos, e.apply_symm_apply _⟩)
  · exfalso
    have hy_in_neg : γ r₀ ∈ U_neg := by
      rcases hq_pos_u with h1 | h2
      · exact hpUneg ⟨q_pos, h1, e.apply_symm_apply _⟩
      · exact hnUneg ⟨q_pos, h2, e.apply_symm_apply _⟩
    exact Set.disjoint_left.mp hU_disj (hγ_pos_p.2.2 hr₀_pos) hy_in_neg

end LocalCrossing

/-! ### Section 3: Parametrizing `C₁` and Projecting to an Apollonian Spanning Arc -/

section SpanningArcConstruction

private lemma disjoint_handleSeamPosSide_handleSeamNegSide (g : ℕ) (i : Fin g) :
    Disjoint (handleSeamPosSide g i) (handleSeamNegSide g i) := by
  rw [Set.disjoint_left]
  rintro _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, hEq⟩
  have hw₁T : w₁ ∈ seamChartTarget := by
    rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨by linarith [hw₁.1], hw₁.2⟩
  have hw₂T : w₂ ∈ seamChartTarget := by
    rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨hw₂.1, by linarith [hw₂.2]⟩
  have h12 : w₁ = w₂ := by
    have h := congrArg (handleSeamChart g i) hEq.symm
    rwa [handleSeamChart_apply_symm g i hw₁T, handleSeamChart_apply_symm g i hw₂T] at h
  rw [h12] at hw₁
  linarith [hw₁.1, hw₂.2]

private lemma handleSeamSource_sdiff_curve_subset (g : ℕ) (i : Fin g) :
    handleSeamSource g i \ handleSeamCurve g i ⊆
      handleSeamPosSide g i ∪ handleSeamNegSide g i := by
  rintro q ⟨hq_src, hq_not⟩
  set w := handleSeamChart g i q
  have hwT : w ∈ seamChartTarget := (handleSeamChart g i).map_source hq_src
  have hql : (handleSeamChart g i).symm w = q := (handleSeamChart g i).left_inv hq_src
  have hne1 : ‖w‖ ≠ 1 := fun h1 ↦ hq_not ⟨w, mem_sphere_zero_iff_norm.mpr h1, hql⟩
  rcases lt_or_gt_of_ne hne1 with hlt | hgt
  · exact Or.inr ⟨w, ⟨hwT.1, hlt⟩, hql⟩
  · exact Or.inl ⟨w, ⟨hgt, hwT.2⟩, hql⟩

private lemma exists_parametrized_crossing_arc {g : ℕ} (i : Fin g)
    {C₁ : Set (HandleSurface g)} (hC₁_scc : IsSimpleClosedCurve C₁)
    (hC₁_inter : C₁ ∩ handleSeamCurve g i = {handleBasePt g i})
    (hC₁_cross : ∀ U : Set (HandleSurface g), IsOpen U → handleBasePt g i ∈ U →
      (U ∩ C₁ ∩ handleSeamPosSide g i).Nonempty ∧ (U ∩ C₁ ∩ handleSeamNegSide g i).Nonempty) :
    ∃ (ψ : C(I, HandleSurface g)) (δ₁ : ℝ),
      0 < δ₁ ∧ δ₁ < 1 / 2 ∧
      ψ 0 = handleBasePt g i ∧
      ψ 1 = handleBasePt g i ∧
      Set.InjOn ψ (Set.Ioo (0 : I) 1) ∧
      ψ '' Set.Ioo (0 : I) 1 = C₁ \ {handleBasePt g i} ∧
      (∀ t : I, 0 < (t : ℝ) → (t : ℝ) < δ₁ → ψ t ∈ handleSeamNegSide g i) ∧
      (∀ t : I, 1 - δ₁ < (t : ℝ) → (t : ℝ) < 1 → ψ t ∈ handleSeamPosSide g i) := by
  have hbase_C₁ : handleBasePt g i ∈ C₁ := (hC₁_inter ▸ Set.mem_singleton _).1
  obtain ⟨φ₀⟩ := hC₁_scc
  let u_base : Circle := φ₀.symm ⟨handleBasePt g i, hbase_C₁⟩
  let φ₁ : Circle ≃ₜ C₁ := (Homeomorph.mulLeft u_base).trans φ₀
  have hφ₁_1 : (φ₁ 1 : HandleSurface g) = handleBasePt g i := by
    change (φ₀ (u_base * 1) : HandleSurface g) = handleBasePt g i
    rw [mul_one, φ₀.apply_symm_apply]
  let ψ₀ : C(I, HandleSurface g) :=
    ⟨fun t ↦ (φ₁ (Circle.exp (2 * Real.pi * (t : ℝ))) : HandleSurface g),
      continuous_subtype_val.comp (φ₁.continuous.comp
        (Circle.exp.continuous.comp (continuous_const.mul continuous_subtype_val)))⟩
  have hψ₀_0 : ψ₀ 0 = handleBasePt g i := by
    change (φ₁ (Circle.exp (2 * Real.pi * (0 : ℝ))) : HandleSurface g) = _
    rw [mul_zero, Circle.exp_zero, hφ₁_1]
  have hψ₀_1 : ψ₀ 1 = handleBasePt g i := by
    change (φ₁ (Circle.exp (2 * Real.pi * (1 : ℝ))) : HandleSurface g) = _
    rw [mul_one, Circle.exp_two_pi, hφ₁_1]
  have hψ₀_inj : Set.InjOn ψ₀ (Set.Ioo (0 : I) 1) := by
    intro s hs t ht hst
    have h1 : Circle.exp (2 * Real.pi * (s : ℝ)) = Circle.exp (2 * Real.pi * (t : ℝ)) :=
      φ₁.injective (Subtype.ext hst)
    have h2 : Complex.exp (((2 * Real.pi * (s : ℝ) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) := by
      simpa [Circle.coe_exp] using congrArg Subtype.val h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.mul_re,
      Complex.re_ofNat, Complex.im_ofNat, mul_one, mul_zero, add_zero, sub_zero, zero_mul] at him
    have hst_eq : (s : ℝ) = (t : ℝ) + m := by
      have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
      nlinarith
    have hs0 : (0 : ℝ) < (s : ℝ) := hs.1
    have hs1 : (s : ℝ) < 1 := hs.2
    have ht0 : (0 : ℝ) < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
    have hm_lt : (m : ℝ) < 1 := by linarith
    have hm_gt' : (-1 : ℤ) < m := by exact_mod_cast hm_gt
    have hm_lt' : m < (1 : ℤ) := by exact_mod_cast hm_lt
    have hm0 : m = 0 := by omega
    subst hm0
    exact Subtype.ext (by simpa using hst_eq)
  have hψ₀_img : ψ₀ '' Set.Ioo (0 : I) 1 = C₁ \ {handleBasePt g i} := by
    ext q
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_sdiff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      refine ⟨(φ₁ _).2, fun hEq ↦ ?_⟩
      have h1 : Circle.exp (2 * Real.pi * (t : ℝ)) = 1 :=
        φ₁.injective (Subtype.ext (hEq.trans hφ₁_1.symm))
      have h2 : Complex.exp (((2 * Real.pi * (t : ℝ) : ℝ) : ℂ) * Complex.I) = 1 := by
        simpa [Circle.coe_exp] using congrArg Subtype.val h1
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h2
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.intCast_re, Complex.intCast_im, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        mul_one, mul_zero, add_zero, sub_zero, zero_mul] at him
      have htm : (t : ℝ) = m := by nlinarith [Real.two_pi_pos]
      have ht0' : (0 : ℝ) < (t : ℝ) := ht0
      have ht1' : (t : ℝ) < 1 := ht1
      have hm_pos : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
      have hm_lt : m < (1 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 1)
      omega
    · rintro ⟨hqC, hqne⟩
      let u : Circle := φ₁.symm ⟨q, hqC⟩
      have hu_ne : u ≠ 1 := fun h1 ↦ hqne <| by
        have h := congrArg (fun x : C₁ ↦ (x : HandleSurface g)) (φ₁.apply_symm_apply ⟨q, hqC⟩)
        change (φ₁ u : HandleSurface g) = q at h
        rw [h1, hφ₁_1] at h
        exact h.symm
      obtain ⟨θ, hθ⟩ := Circle.exp_surjective u
      let r : ℝ := Int.fract (θ / (2 * Real.pi))
      have hr_ge : 0 ≤ r := Int.fract_nonneg _
      have hr_lt : r < 1 := Int.fract_lt_one _
      have hexp_r : Circle.exp (2 * Real.pi * r) = u := by
        apply Subtype.ext
        rw [Circle.coe_exp]
        have harg : ((2 * Real.pi * r : ℝ) : ℂ) * Complex.I =
            ((θ : ℂ) * Complex.I) +
              ((-⌊θ / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          dsimp only [r]; rw [Int.fract]; push_cast; field_simp [Real.pi_ne_zero]; ring
        rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
        simpa [Circle.coe_exp] using congrArg Subtype.val hθ
      have hr_pos : 0 < r := lt_of_le_of_ne hr_ge fun h0 ↦ hu_ne <| by
        rw [← hexp_r, ← h0, mul_zero, Circle.exp_zero]
      let t : I := ⟨r, hr_pos.le, hr_lt.le⟩
      refine ⟨t, ⟨hr_pos, hr_lt⟩, ?_⟩
      change (φ₁ (Circle.exp (2 * Real.pi * r)) : HandleSurface g) = q
      rw [hexp_r]
      exact congrArg Subtype.val (φ₁.apply_symm_apply ⟨q, hqC⟩)
  have hpre_src : IsOpen (ψ₀ ⁻¹' handleSeamSource g i) :=
    (isOpen_handleSeamSource g i).preimage ψ₀.continuous
  obtain ⟨ε₀, hε₀_pos, hε₀_ball⟩ := Metric.isOpen_iff.mp hpre_src 0
    (by simpa [hψ₀_0] using handleBasePt_mem_handleSeamSource g i)
  obtain ⟨ε₁, hε₁_pos, hε₁_ball⟩ := Metric.isOpen_iff.mp hpre_src 1
    (by simpa [hψ₀_1] using handleBasePt_mem_handleSeamSource g i)
  let δ₁ : ℝ := min (min (ε₀ / 2) (ε₁ / 2)) (1 / 4)
  have hδ₁_pos : 0 < δ₁ := lt_min (lt_min (half_pos hε₀_pos) (half_pos hε₁_pos)) (by norm_num)
  have hδ₁_lt_half : δ₁ < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hδ₁_lt_ε₀ : δ₁ < ε₀ :=
    ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε₀_pos)
  have hδ₁_lt_ε₁ : δ₁ < ε₁ :=
    ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε₁_pos)
  let L : Set I := {t : I | 0 < (t : ℝ) ∧ (t : ℝ) < δ₁}
  let R : Set I := {t : I | 1 - δ₁ < (t : ℝ) ∧ (t : ℝ) < 1}
  have hL_conn : IsConnected L := by
    let j : Set.Ioo (0 : ℝ) δ₁ → I := fun x ↦ ⟨x.1, x.2.1.le, by linarith [x.2.2]⟩
    have hj_rng : Set.range j = L := by
      ext t; simp only [Set.mem_range, L, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩⟩
    rw [← hj_rng]
    have : ConnectedSpace (Set.Ioo (0 : ℝ) δ₁) := Subtype.connectedSpace (isConnected_Ioo hδ₁_pos)
    exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
  have hR_conn : IsConnected R := by
    let j : Set.Ioo (1 - δ₁) (1 : ℝ) → I := fun x ↦ ⟨x.1, by linarith [x.2.1], x.2.2.le⟩
    have hj_rng : Set.range j = R := by
      ext t; simp only [Set.mem_range, R, Set.mem_ofPred_eq]
      exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ x.2, fun ht ↦ ⟨⟨t.1, ht⟩, rfl⟩⟩
    rw [← hj_rng]
    have : ConnectedSpace (Set.Ioo (1 - δ₁) (1 : ℝ)) :=
      Subtype.connectedSpace (isConnected_Ioo (by linarith))
    exact isConnected_range (Continuous.subtype_mk continuous_subtype_val _)
  have hψ₀_not_seam : ∀ t ∈ Set.Ioo (0 : I) 1, ψ₀ t ∉ handleSeamCurve g i := by
    intro t ht hseam
    have hmem : ψ₀ t ∈ C₁ \ {handleBasePt g i} := hψ₀_img ▸ ⟨t, ht, rfl⟩
    have h1 : ψ₀ t ∈ C₁ ∩ handleSeamCurve g i := ⟨hmem.1, hseam⟩
    rw [hC₁_inter] at h1
    exact hmem.2 h1
  have hL_sub : ψ₀ '' L ⊆ handleSeamPosSide g i ∪ handleSeamNegSide g i := by
    rintro _ ⟨t, ⟨ht0, htδ⟩, rfl⟩
    have ht_src : ψ₀ t ∈ handleSeamSource g i := hε₀_ball <| by
      change dist t 0 < ε₀
      rw [Subtype.dist_eq, Set.Icc.coe_zero, Real.dist_eq, sub_zero, abs_of_pos ht0]
      exact htδ.trans hδ₁_lt_ε₀
    exact handleSeamSource_sdiff_curve_subset g i
      ⟨ht_src, hψ₀_not_seam t ⟨ht0, show (t : ℝ) < 1 by linarith⟩⟩
  have hR_sub : ψ₀ '' R ⊆ handleSeamPosSide g i ∪ handleSeamNegSide g i := by
    rintro _ ⟨t, ⟨htδ, ht1⟩, rfl⟩
    have ht_src : ψ₀ t ∈ handleSeamSource g i := hε₁_ball <| by
      change dist t 1 < ε₁
      rw [Subtype.dist_eq, Set.Icc.coe_one, Real.dist_eq,
        abs_of_neg (by linarith [show (t : ℝ) < 1 from ht1])]
      linarith
    exact handleSeamSource_sdiff_curve_subset g i
      ⟨ht_src, hψ₀_not_seam t ⟨show (0 : ℝ) < (t : ℝ) by linarith, ht1⟩⟩
  have hsplit (S : Set I) (hS_conn : IsConnected S)
      (hS_sub : ψ₀ '' S ⊆ handleSeamPosSide g i ∪ handleSeamNegSide g i) :
      ψ₀ '' S ⊆ handleSeamPosSide g i ∨ ψ₀ '' S ⊆ handleSeamNegSide g i := by
    have himg_conn : IsConnected (ψ₀ '' S) := hS_conn.image ψ₀ ψ₀.continuous.continuousOn
    by_cases h1 : (ψ₀ '' S ∩ handleSeamPosSide g i).Nonempty
    · left; intro y hy; by_contra hnot
      obtain ⟨z, -, hz1, hz2⟩ := himg_conn.isPreconnected (handleSeamPosSide g i)
        (handleSeamNegSide g i) (isOpen_handleSeamPosSide g i) (isOpen_handleSeamNegSide g i)
        hS_sub h1 ⟨y, hy, (hS_sub hy).resolve_left hnot⟩
      exact Set.disjoint_left.mp (disjoint_handleSeamPosSide_handleSeamNegSide g i) hz1 hz2
    · right; exact fun y hy ↦ (hS_sub hy).resolve_left fun hpos ↦ h1 ⟨y, hy, hpos⟩
  have hL_side := hsplit L hL_conn hL_sub
  have hR_side := hsplit R hR_conn hR_sub
  let K_mid : Set I := {t : I | δ₁ ≤ (t : ℝ) ∧ (t : ℝ) ≤ 1 - δ₁}
  have hK_mid_closed : IsClosed K_mid :=
    (isClosed_le continuous_const continuous_subtype_val).inter
      (isClosed_le continuous_subtype_val continuous_const)
  have hK_closed : IsClosed (ψ₀ '' K_mid) := (hK_mid_closed.isCompact.image ψ₀.continuous).isClosed
  have hbase_notK : handleBasePt g i ∉ ψ₀ '' K_mid := by
    rintro ⟨t, ⟨ht1, ht2⟩, hteq⟩
    have hmem : ψ₀ t ∈ C₁ \ {handleBasePt g i} :=
      hψ₀_img ▸ ⟨t, ⟨show (0 : ℝ) < (t : ℝ) by linarith, show (t : ℝ) < 1 by linarith⟩, rfl⟩
    exact hmem.2 hteq
  obtain ⟨⟨q_pos, ⟨hq_pos_nK, hq_pos_C⟩, hq_pos_side⟩,
      ⟨q_neg, ⟨hq_neg_nK, hq_neg_C⟩, hq_neg_side⟩⟩ :=
    hC₁_cross (ψ₀ '' K_mid)ᶜ hK_closed.isOpen_compl hbase_notK
  have hmem_LR (q : HandleSurface g) (hqnK : q ∉ ψ₀ '' K_mid) (hqC : q ∈ C₁)
      (hqne : q ≠ handleBasePt g i) : q ∈ ψ₀ '' L ∪ ψ₀ '' R := by
    have hq_img : q ∈ ψ₀ '' Set.Ioo (0 : I) 1 := hψ₀_img.symm ▸ ⟨hqC, hqne⟩
    obtain ⟨t, ⟨ht0, ht1⟩, rfl⟩ := hq_img
    by_cases h1 : (t : ℝ) < δ₁
    · exact Or.inl ⟨t, ⟨ht0, h1⟩, rfl⟩
    · by_cases h2 : 1 - δ₁ < (t : ℝ)
      · exact Or.inr ⟨t, ⟨h2, ht1⟩, rfl⟩
      · exact absurd ⟨t, ⟨not_lt.mp h1, not_lt.mp h2⟩, rfl⟩ hqnK
  have hq_pos_ne : q_pos ≠ handleBasePt g i := fun hEq ↦ by
    rw [hEq, handleSeamPosSide_def] at hq_pos_side
    rcases hq_pos_side with ⟨w, ⟨hw1, hw2⟩, hqw⟩
    have hwT : w ∈ seamChartTarget := by
      rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨by linarith, hw2⟩
    have hval := congrArg (handleSeamChart g i) hqw
    rw [handleSeamChart_apply_symm g i hwT, handleSeamChart_handleBasePt g i] at hval
    rw [hval, norm_one] at hw1
    exact lt_irrefl _ hw1
  have hq_neg_ne : q_neg ≠ handleBasePt g i := fun hEq ↦ by
    rw [hEq, handleSeamNegSide_def] at hq_neg_side
    rcases hq_neg_side with ⟨w, ⟨hw1, hw2⟩, hqw⟩
    have hwT : w ∈ seamChartTarget := by
      rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨hw1, by linarith⟩
    have hval := congrArg (handleSeamChart g i) hqw
    rw [handleSeamChart_apply_symm g i hwT, handleSeamChart_handleBasePt g i] at hval
    rw [hval, norm_one] at hw2
    exact lt_irrefl _ hw2
  have hq_pos_LR := hmem_LR q_pos hq_pos_nK hq_pos_C hq_pos_ne
  have hq_neg_LR := hmem_LR q_neg hq_neg_nK hq_neg_C hq_neg_ne
  rcases hL_side with hL_pos | hL_neg <;> rcases hR_side with hR_pos | hR_neg
  · exfalso
    exact Set.disjoint_left.mp (disjoint_handleSeamPosSide_handleSeamNegSide g i)
      (hq_neg_LR.elim (fun h ↦ hL_pos h) (fun h ↦ hR_pos h)) hq_neg_side
  · let σI : I ≃ₜ I :=
      { toFun := fun t ↦ ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩
        invFun := fun t ↦ ⟨1 - (t : ℝ), sub_nonneg.mpr t.2.2, sub_le_self 1 t.2.1⟩
        left_inv := fun _ ↦ Subtype.ext (by simp)
        right_inv := fun _ ↦ Subtype.ext (by simp)
        continuous_toFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _
        continuous_invFun := Continuous.subtype_mk (continuous_const.sub continuous_subtype_val) _ }
    let ψ : C(I, HandleSurface g) := ⟨fun t ↦ ψ₀ (σI t), ψ₀.continuous.comp σI.continuous⟩
    have hσ_Ioo : ∀ t : I, t ∈ Set.Ioo (0 : I) 1 ↔ σI t ∈ Set.Ioo (0 : I) 1 := fun t ↦ by
      change (0 : ℝ) < t.1 ∧ t.1 < 1 ↔ (0 : ℝ) < 1 - t.1 ∧ 1 - t.1 < 1
      constructor <;> (rintro ⟨a, b⟩; exact ⟨by linarith, by linarith⟩)
    refine ⟨ψ, δ₁, hδ₁_pos, hδ₁_lt_half, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · change ψ₀ (σI 0) = _; rw [show σI 0 = 1 from Subtype.ext (by simp [σI])]; exact hψ₀_1
    · change ψ₀ (σI 1) = _; rw [show σI 1 = 0 from Subtype.ext (by simp [σI])]; exact hψ₀_0
    · exact fun s hs t ht hst ↦ σI.injective (hψ₀_inj ((hσ_Ioo s).mp hs) ((hσ_Ioo t).mp ht) hst)
    · rw [← hψ₀_img]; ext q; simp only [Set.mem_image, ψ, ContinuousMap.coe_mk]; constructor
      · rintro ⟨t, ht, rfl⟩; exact ⟨σI t, (hσ_Ioo t).mp ht, rfl⟩
      · rintro ⟨t, ht, rfl⟩
        have hss : σI (σI t) = t := Subtype.ext (by simp [σI])
        exact ⟨σI t, (hσ_Ioo (σI t)).mpr (by rw [hss]; exact ht), by rw [hss]⟩
    · exact fun t ht0 htδ ↦ hR_neg ⟨σI t, ⟨by change 1 - δ₁ < 1 - (t : ℝ); linarith,
        by change 1 - (t : ℝ) < 1; linarith⟩, rfl⟩
    · exact fun t htδ ht1 ↦ hL_pos ⟨σI t, ⟨by change (0 : ℝ) < 1 - (t : ℝ); linarith,
        by change 1 - (t : ℝ) < δ₁; linarith⟩, rfl⟩
  · refine ⟨ψ₀, δ₁, hδ₁_pos, hδ₁_lt_half, hψ₀_0, hψ₀_1, hψ₀_inj, hψ₀_img,
      fun t ht0 htδ ↦ hL_neg ⟨t, ⟨ht0, htδ⟩, rfl⟩,
      fun t htδ ht1 ↦ hR_pos ⟨t, ⟨htδ, ht1⟩, rfl⟩⟩
  · exfalso
    exact Set.disjoint_left.mp (disjoint_handleSeamPosSide_handleSeamNegSide g i)
      hq_pos_side (hq_pos_LR.elim (fun h ↦ hL_neg h) (fun h ↦ hR_neg h))

private lemma handleComplSeamsHomeomorph_symm_val (g : ℕ) (x : handleComplDisks g) :
    ((handleComplSeamsHomeomorph g).symm x : HandleSurface g) = handleComplDisksIncl g x := rfl

private lemma handleComplSeamsHomeomorph_apply_of_seamInv {g : ℕ} (i : Fin g)
    {q : HandleSurface g} (hq_compl : q ∈ (⋃ j : Fin g, handleSeamCurve g j)ᶜ)
    (hq_src : q ∈ handleSeamSource g i) :
    ((handleComplSeamsHomeomorph g ⟨q, hq_compl⟩ : handleComplDisks g) : OnePoint ℂ) =
      seamInvToOnePoint i.1 (handleSeamChart g i q) := by
  set w := handleSeamChart g i q
  have hwT : w ∈ seamChartTarget := (handleSeamChart g i).map_source hq_src
  have hq_eq : q = handleQuot g ⟨seamInvToOnePoint i.1 w,
      seamInvToOnePoint_mem_handleDomain g i hwT⟩ := by
    have hl := ((handleSeamChart g i).left_inv hq_src).symm
    rwa [handleSeamChart_symm_apply g i hwT] at hl
  have hmem_compl : seamInvToOnePoint i.1 w ∈ handleComplDisks g := by
    have hpre : (⟨seamInvToOnePoint i.1 w, seamInvToOnePoint_mem_handleDomain g i hwT⟩ :
        handleDomain g) ∈ handleQuot g ⁻¹' (⋃ j : Fin g, handleSeamCurve g j)ᶜ := by
      change handleQuot g ⟨seamInvToOnePoint i.1 w, seamInvToOnePoint_mem_handleDomain g i hwT⟩ ∈
        (⋃ j : Fin g, handleSeamCurve g j)ᶜ
      rwa [← hq_eq]
    rwa [preimage_compl_iUnion_handleSeamCurve] at hpre
  let x : handleComplDisks g := ⟨seamInvToOnePoint i.1 w, hmem_compl⟩
  have hsymm_eq : (handleComplSeamsHomeomorph g).symm x = ⟨q, hq_compl⟩ :=
    Subtype.ext hq_eq.symm
  have happly := congrArg (handleComplSeamsHomeomorph g) hsymm_eq
  rw [(handleComplSeamsHomeomorph g).apply_symm_apply] at happly
  exact (congrArg Subtype.val happly).symm

private lemma exists_apollonian_spanning_arc_of_crossing {g : ℕ} (i : Fin g)
    {C₁ : Set (HandleSurface g)}
    (hC₁_inter : C₁ ∩ handleSeamCurve g i = {handleBasePt g i})
    (hC₁_disj : ∀ j : Fin g, j ≠ i → Disjoint (handleSeamCurve g j) C₁)
    {ψ : C(I, HandleSurface g)} {δ₁ : ℝ} (hδ₁_pos : 0 < δ₁) (hδ₁_lt : δ₁ < 1 / 2)
    (hψ0 : ψ 0 = handleBasePt g i) (hψ1 : ψ 1 = handleBasePt g i)
    (hψ_inj : Set.InjOn ψ (Set.Ioo (0 : I) 1))
    (hψ_img : ψ '' Set.Ioo (0 : I) 1 = C₁ \ {handleBasePt g i})
    (hψ_neg : ∀ t : I, 0 < (t : ℝ) → (t : ℝ) < δ₁ → ψ t ∈ handleSeamNegSide g i)
    (hψ_pos : ∀ t : I, 1 - δ₁ < (t : ℝ) → (t : ℝ) < 1 → ψ t ∈ handleSeamPosSide g i) :
    ∃ α : C(I, ℂ),
      Function.Injective α ∧
      α 0 = (apollR1 : ℂ) ∧
      α 1 = (apollR2 : ℂ) ∧
      (∀ t ∈ Set.Ioo (0 : I) 1, α t ∈ openAnnulus apollR1 apollR2) ∧
      (∀ t ∈ Set.Ioo (0 : I) 1, ∀ k : Fin (2 * g), k.1 ≠ 2 * i.1 → k.1 ≠ 2 * i.1 + 1 →
        (α t : OnePoint ℂ) ∉ apolloniusMoebius i.1 '' puncturedSphereDisk k.1) ∧
      C₁ = insert (handleBasePt g i)
        (Subtype.val '' ((handleComplSeamsHomeomorph g).symm ''
          (Subtype.val ⁻¹' ((apolloniusMoebius i.1).symm ''
            (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1)))))) ∧
      apolloniusMoebius i.1 '' (Subtype.val '' ((handleComplSeamsHomeomorph g) ''
        (Subtype.val ⁻¹' C₁))) = ((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1) := by
  have hC₁_compl : C₁ \ {handleBasePt g i} ⊆ (⋃ j : Fin g, handleSeamCurve g j)ᶜ := by
    intro q ⟨hqC, hqne⟩ hmem
    rcases Set.mem_iUnion.mp hmem with ⟨j, hqj⟩
    by_cases hji : j = i
    · subst hji; exact hqne (Set.mem_singleton_iff.mp (hC₁_inter ▸ ⟨hqC, hqj⟩))
    · exact Set.disjoint_left.mp (hC₁_disj j hji) hqj hqC
  have hψ_compl : ∀ t ∈ Set.Ioo (0 : I) 1, ψ t ∈ (⋃ j : Fin g, handleSeamCurve g j)ᶜ :=
    fun t ht ↦ hC₁_compl (hψ_img ▸ ⟨t, ht, rfl⟩)
  have hcompl_apoll_open (q : HandleSurface g) (hq : q ∈ (⋃ j : Fin g, handleSeamCurve g j)ᶜ) :
      apolloniusMoebius i.1
          ((handleComplSeamsHomeomorph g ⟨q, hq⟩ : handleComplDisks g) : OnePoint ℂ) ∈
        ((↑) : ℂ → OnePoint ℂ) '' openAnnulus apollR1 apollR2 := by
    set x : handleComplDisks g := handleComplSeamsHomeomorph g ⟨q, hq⟩
    have hx' : x.1 ∉ ⋃ j : Fin (2 * g), puncturedSphereDisk j.1 := by
      simpa [handleComplDisks_def] using x.2
    rw [apolloniusMoebius_mem_openAnnulus_iff]
    refine ⟨fun hmem ↦ hx' (Set.mem_iUnion.mpr ⟨⟨2 * i.1, by omega⟩, by
        change x.1 ∈ puncturedSphereDisk (2 * i.1); rw [puncturedSphereDisk_def]; exact hmem⟩),
      fun hmem ↦ hx' (Set.mem_iUnion.mpr ⟨⟨2 * i.1 + 1, by omega⟩, by
        change x.1 ∈ puncturedSphereDisk (2 * i.1 + 1); rw [puncturedSphereDisk_def]; exact hmem⟩)⟩
  let α_op : I → OnePoint ℂ := fun t ↦
    if ht : t ∈ Set.Ioo (0 : I) 1 then
      apolloniusMoebius i.1
        ((handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht⟩ : handleComplDisks g) : OnePoint ℂ)
    else if t = 0 then ((apollR1 : ℂ) : OnePoint ℂ)
    else ((apollR2 : ℂ) : OnePoint ℂ)
  let α_raw : I → ℂ := fun t ↦ OnePoint.elim (α_op t) 0 id
  have hα_coe : ∀ t : I, (α_raw t : OnePoint ℂ) = α_op t := by
    intro t
    dsimp only [α_raw, α_op]
    split_ifs with ht h0
    · obtain ⟨z, -, hz⟩ := hcompl_apoll_open (ψ t) (hψ_compl t ht)
      rw [← hz]; rfl
    · rfl
    · rfl
  have hα_0 : α_raw 0 = (apollR1 : ℂ) := by
    apply OnePoint.coe_injective
    rw [hα_coe 0]
    simp [α_op]
  have hα_1 : α_raw 1 = (apollR2 : ℂ) := by
    apply OnePoint.coe_injective
    rw [hα_coe 1]
    have hne : (1 : I) ≠ 0 := by intro h; exact one_ne_zero (congrArg Subtype.val h)
    simp [α_op, hne]
  have hα_Ioo_coe (t : I) (ht : t ∈ Set.Ioo (0 : I) 1) :
      (α_raw t : OnePoint ℂ) =
        apolloniusMoebius i.1
          ((handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht⟩ : handleComplDisks g) :
            OnePoint ℂ) := by
    rw [hα_coe t]; dsimp only [α_op]; rw [dite_eq_left_of_eq_true (eq_true ht)]
  have hα_open : ∀ t ∈ Set.Ioo (0 : I) 1, α_raw t ∈ openAnnulus apollR1 apollR2 := by
    intro t ht
    obtain ⟨z, hz_open, hz_eq⟩ := hcompl_apoll_open (ψ t) (hψ_compl t ht)
    have hzeq : α_raw t = z := OnePoint.coe_injective ((hα_Ioo_coe t ht).trans hz_eq.symm)
    rwa [hzeq]
  have hα_cont : Continuous α_raw := by
    rw [continuous_iff_continuousAt]
    intro t₀
    refine OnePoint.isOpenEmbedding_coe.isInducing.continuousAt_iff.mpr ?_
    change ContinuousAt (fun t : I ↦ (α_raw t : OnePoint ℂ)) t₀
    rw [show (fun t : I ↦ (α_raw t : OnePoint ℂ)) = α_op from funext hα_coe]
    by_cases h0 : t₀ = 0
    · subst h0
      let g₀ : I → OnePoint ℂ := fun t ↦
        apolloniusMoebius i.1
          (((4 * (2 * i.1 + 1 : ℝ) - (1 / 2 : ℂ) * (handleSeamChart g i (ψ t))⁻¹ : ℂ) :
            OnePoint ℂ))
      have hg₀_cont : ContinuousAt g₀ 0 := by
        have hchart_at : ContinuousAt (handleSeamChart g i) (ψ 0) :=
          (handleSeamChart g i).continuousOn_toFun.continuousAt
            ((handleSeamChart g i).open_source.mem_nhds
              (hψ0.symm ▸ handleBasePt_mem_handleSeamSource g i))
        have hw_at : ContinuousAt (fun t : I ↦ handleSeamChart g i (ψ t)) 0 :=
          hchart_at.comp ψ.continuous.continuousAt
        have hw0 : handleSeamChart g i (ψ 0) = 1 := by rw [hψ0, handleSeamChart_handleBasePt]
        exact (apolloniusMoebius i.1).continuous.continuousAt.comp
          (OnePoint.continuous_coe.continuousAt.comp
            (continuousAt_const.sub (continuousAt_const.mul
              (hw_at.inv₀ (by rw [hw0]; exact one_ne_zero)))))
      refine hg₀_cont.congr ?_
      have hnhds : {t : I | (t : ℝ) < δ₁} ∈ 𝓝 (0 : I) :=
        (isOpen_lt continuous_subtype_val continuous_const).mem_nhds hδ₁_pos
      filter_upwards [hnhds] with t ht
      by_cases ht0 : t = 0
      · subst ht0
        have hnot : (0 : I) ∉ Set.Ioo (0 : I) 1 := fun h ↦ lt_irrefl _ h.1
        dsimp only [g₀, α_op]
        rw [dite_eq_right_of_eq_false (eq_false hnot), ite_eq_left rfl, hψ0,
          handleSeamChart_handleBasePt, inv_one, ← apolloniusMoebius_seamRightPt_one i.1]
        congr 2
        rw [seamRightComplex_def]
        simp only [Circle.coe_one, star_one, mul_one]; push_cast; ring
      · have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_ne t.2.1 (fun h ↦ ht0 (Subtype.ext h.symm))
        have ht_lt1 : (t : ℝ) < 1 := lt_trans ht (by linarith)
        have ht_Ioo : t ∈ Set.Ioo (0 : I) 1 :=
          ⟨Subtype.mk_lt_mk.mpr ht_pos, Subtype.mk_lt_mk.mpr ht_lt1⟩
        have hneg : ψ t ∈ handleSeamNegSide g i := hψ_neg t ht_pos ht
        rw [handleSeamNegSide_def] at hneg
        rcases hneg with ⟨w, ⟨hw1, hw2⟩, hqw⟩
        have hwT : w ∈ seamChartTarget := by
          rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨hw1, by linarith⟩
        have hsrc : ψ t ∈ handleSeamSource g i := hqw ▸ (handleSeamChart g i).map_target hwT
        have hw_eq : handleSeamChart g i (ψ t) = w := by
          rw [← hqw, handleSeamChart_apply_symm g i hwT]
        dsimp only [g₀, α_op]
        rw [dite_eq_left_of_eq_true (eq_true ht_Ioo),
          handleComplSeamsHomeomorph_apply_of_seamInv i (hψ_compl t ht_Ioo) hsrc]
        congr 1
        rw [seamInvToOnePoint_def, ite_eq_right (not_le.mpr (hw_eq.symm ▸ hw2))]
    · by_cases h1 : t₀ = 1
      · subst h1
        let g₁ : I → OnePoint ℂ := fun t ↦
          apolloniusMoebius i.1
            (((4 * (2 * i.1 : ℝ) + (1 / 2 : ℂ) * handleSeamChart g i (ψ t) : ℂ) : OnePoint ℂ))
        have hg₁_cont : ContinuousAt g₁ 1 := by
          have hchart_at : ContinuousAt (handleSeamChart g i) (ψ 1) :=
            (handleSeamChart g i).continuousOn_toFun.continuousAt
              ((handleSeamChart g i).open_source.mem_nhds
                (hψ1.symm ▸ handleBasePt_mem_handleSeamSource g i))
          exact (apolloniusMoebius i.1).continuous.continuousAt.comp
            (OnePoint.continuous_coe.continuousAt.comp
              (continuousAt_const.add (continuousAt_const.mul
                (hchart_at.comp ψ.continuous.continuousAt))))
        refine hg₁_cont.congr ?_
        have hnhds : {t : I | 1 - δ₁ < (t : ℝ)} ∈ 𝓝 (1 : I) :=
          (isOpen_lt continuous_const continuous_subtype_val).mem_nhds (by
            change 1 - δ₁ < (1 : ℝ); linarith)
        filter_upwards [hnhds] with t ht
        by_cases ht1 : t = 1
        · subst ht1
          have hnot : (1 : I) ∉ Set.Ioo (0 : I) 1 := fun h ↦ lt_irrefl _ h.2
          have hne : (1 : I) ≠ 0 := by intro h; exact one_ne_zero (congrArg Subtype.val h)
          dsimp only [g₁, α_op]
          rw [dite_eq_right_of_eq_false (eq_false hnot), ite_eq_right hne, hψ1,
            handleSeamChart_handleBasePt, ← apolloniusMoebius_seamLeftPt_one i.1]
          congr 2
          rw [seamLeftComplex_def]
          simp only [Circle.coe_one, mul_one]; push_cast; ring
        · have ht_lt1 : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h ↦ ht1 (Subtype.ext h))
          have ht_pos : (0 : ℝ) < (t : ℝ) := by linarith [show 1 - δ₁ < (t : ℝ) from ht]
          have ht_Ioo : t ∈ Set.Ioo (0 : I) 1 :=
            ⟨Subtype.mk_lt_mk.mpr ht_pos, Subtype.mk_lt_mk.mpr ht_lt1⟩
          have hpos : ψ t ∈ handleSeamPosSide g i := hψ_pos t ht ht_lt1
          rw [handleSeamPosSide_def] at hpos
          rcases hpos with ⟨w, ⟨hw1, hw2⟩, hqw⟩
          have hwT : w ∈ seamChartTarget := by
            rw [seamChartTarget_def, Set.mem_ofPred_eq]; exact ⟨by linarith, hw2⟩
          have hsrc : ψ t ∈ handleSeamSource g i := hqw ▸ (handleSeamChart g i).map_target hwT
          have hw_eq : handleSeamChart g i (ψ t) = w := by
            rw [← hqw, handleSeamChart_apply_symm g i hwT]
          dsimp only [g₁, α_op]
          rw [dite_eq_left_of_eq_true (eq_true ht_Ioo),
            handleComplSeamsHomeomorph_apply_of_seamInv i (hψ_compl t ht_Ioo) hsrc]
          congr 1
          rw [seamInvToOnePoint_def, ite_eq_left (le_of_lt (hw_eq.symm ▸ hw1))]
      · have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : I) 1 :=
          ⟨lt_of_le_of_ne t₀.2.1 (fun h ↦ h0 (Subtype.ext (by simpa using h.symm))),
           lt_of_le_of_ne t₀.2.2 (fun h ↦ h1 (Subtype.ext (by simpa using h)))⟩
        let f_mid : Set.Ioo (0 : I) 1 → OnePoint ℂ := fun t ↦
          apolloniusMoebius i.1
            ((handleComplSeamsHomeomorph g ⟨ψ t.1, hψ_compl t.1 t.2⟩ : handleComplDisks g) :
              OnePoint ℂ)
        have hf_mid_cont : Continuous f_mid :=
          (apolloniusMoebius i.1).continuous.comp
            (continuous_subtype_val.comp
              ((handleComplSeamsHomeomorph g).continuous.comp
                (Continuous.subtype_mk (ψ.continuous.comp continuous_subtype_val) _)))
        have hopen_Ioo : IsOpen (Set.Ioo (0 : I) 1) := isOpen_Ioo
        let g_mid : I → OnePoint ℂ := fun t ↦
          if ht : t ∈ Set.Ioo (0 : I) 1 then f_mid ⟨t, ht⟩ else OnePoint.infty
        have hcont_at : ContinuousAt g_mid t₀ := by
          rw [ContinuousAt, ← hopen_Ioo.isOpenEmbedding_subtypeVal.map_nhds_eq ⟨t₀, ht₀_Ioo⟩,
            Filter.tendsto_map'_iff]
          have hcomp : g_mid ∘ (Subtype.val : Set.Ioo (0 : I) 1 → I) = f_mid := by
            ext ⟨t, ht⟩
            dsimp only [Function.comp_apply, g_mid]
            exact dite_eq_left_of_eq_true (eq_true ht)
          rw [hcomp]
          change Tendsto f_mid (𝓝 ⟨t₀, ht₀_Ioo⟩) (𝓝 (g_mid t₀))
          rw [show g_mid t₀ = f_mid ⟨t₀, ht₀_Ioo⟩ from by
            dsimp only [g_mid]; exact dite_eq_left_of_eq_true (eq_true ht₀_Ioo)]
          exact hf_mid_cont.continuousAt
        refine hcont_at.congr ?_
        filter_upwards [hopen_Ioo.mem_nhds ht₀_Ioo] with t ht
        dsimp only [g_mid, α_op, f_mid]
        rw [dite_eq_left_of_eq_true (eq_true ht), dite_eq_left_of_eq_true (eq_true ht)]
  let α : C(I, ℂ) := ⟨α_raw, hα_cont⟩
  have hα_inj : Function.Injective α := by
    intro s t hst
    change α_raw s = α_raw t at hst
    have hnorm_lt (u : I) (hu : u ∈ Set.Ioo (0 : I) 1) :
        apollR1 < ‖α_raw u‖ ∧ ‖α_raw u‖ < apollR2 :=
      mem_openAnnulus_iff.mp (hα_open u hu)
    have hne_0_of_Ioo {u : I} (hu : u ∈ Set.Ioo (0 : I) 1) : α_raw u ≠ (apollR1 : ℂ) := fun h ↦ by
      have hn := congrArg norm h
      rw [Complex.norm_real, Real.norm_of_nonneg apollR1_pos.le] at hn
      linarith [(hnorm_lt u hu).1]
    have hne_1_of_Ioo {u : I} (hu : u ∈ Set.Ioo (0 : I) 1) : α_raw u ≠ (apollR2 : ℂ) := fun h ↦ by
      have hn := congrArg norm h
      rw [Complex.norm_real, Real.norm_of_nonneg (apollR1_pos.trans apollR1_lt_apollR2).le] at hn
      linarith [(hnorm_lt u hu).2]
    have mem_Ioo_of_ne {u : I} (h0 : u ≠ 0) (h1 : u ≠ 1) : u ∈ Set.Ioo (0 : I) 1 :=
      ⟨lt_of_le_of_ne u.2.1 (fun h ↦ h0 (Subtype.ext (by simpa using h.symm))),
       lt_of_le_of_ne u.2.2 (fun h ↦ h1 (Subtype.ext (by simpa using h)))⟩
    by_cases hs0 : s = 0
    · subst hs0
      by_cases ht0 : t = 0
      · exact ht0.symm
      · by_cases ht1 : t = 1
        · subst ht1; rw [hα_0, hα_1] at hst
          exact absurd (Complex.ofReal_injective hst) apollR1_lt_apollR2.ne
        · exact absurd (hα_0.symm.trans hst) (hne_0_of_Ioo (mem_Ioo_of_ne ht0 ht1)).symm
    · by_cases hs1 : s = 1
      · subst hs1
        by_cases ht0 : t = 0
        · subst ht0; rw [hα_0, hα_1] at hst
          exact absurd (Complex.ofReal_injective hst).symm apollR1_lt_apollR2.ne
        · by_cases ht1 : t = 1
          · exact ht1.symm
          · exact absurd (hα_1.symm.trans hst) (hne_1_of_Ioo (mem_Ioo_of_ne ht0 ht1)).symm
      · have hs_Ioo := mem_Ioo_of_ne hs0 hs1
        by_cases ht0 : t = 0
        · subst ht0; exact absurd (hst.trans hα_0) (hne_0_of_Ioo hs_Ioo)
        · by_cases ht1 : t = 1
          · subst ht1; exact absurd (hst.trans hα_1) (hne_1_of_Ioo hs_Ioo)
          · have ht_Ioo := mem_Ioo_of_ne ht0 ht1
            have hcoe : (α_raw s : OnePoint ℂ) = (α_raw t : OnePoint ℂ) :=
              congrArg ((↑) : ℂ → OnePoint ℂ) hst
            rw [hα_Ioo_coe s hs_Ioo, hα_Ioo_coe t ht_Ioo] at hcoe
            have hx_eq : handleComplSeamsHomeomorph g ⟨ψ s, hψ_compl s hs_Ioo⟩ =
                handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht_Ioo⟩ :=
              Subtype.ext ((apolloniusMoebius i.1).injective hcoe)
            exact hψ_inj hs_Ioo ht_Ioo
              (congrArg Subtype.val ((handleComplSeamsHomeomorph g).injective hx_eq))
  have hα_disks : ∀ t ∈ Set.Ioo (0 : I) 1, ∀ k : Fin (2 * g),
      k.1 ≠ 2 * i.1 → k.1 ≠ 2 * i.1 + 1 →
      (α t : OnePoint ℂ) ∉ apolloniusMoebius i.1 '' puncturedSphereDisk k.1 := by
    intro t ht k _ _ hmem
    change (α_raw t : OnePoint ℂ) ∈ _ at hmem
    rw [hα_Ioo_coe t ht] at hmem
    obtain ⟨y, hy_disk, hy_eq⟩ := hmem
    have hx_eq : ((handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht⟩ : handleComplDisks g) :
        OnePoint ℂ) = y := ((apolloniusMoebius i.1).injective hy_eq).symm
    have hx_compl : ((handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht⟩ : handleComplDisks g) :
        OnePoint ℂ) ∉ ⋃ j : Fin (2 * g), puncturedSphereDisk j.1 := by
      simpa [handleComplDisks_def] using
        (handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht⟩).2
    exact hx_compl (Set.mem_iUnion.mpr
      ⟨k, show _ ∈ puncturedSphereDisk k.1 from hx_eq.symm ▸ hy_disk⟩)
  have hrel_fwd : apolloniusMoebius i.1 ''
      (Subtype.val '' ((handleComplSeamsHomeomorph g) '' (Subtype.val ⁻¹' C₁))) =
      ((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨_, ⟨⟨q, hq_compl⟩, hqC, rfl⟩, rfl⟩, rfl⟩
      have hqne : q ≠ handleBasePt g i := fun hEq ↦ hq_compl <| by
        rw [hEq]; exact Set.mem_iUnion.mpr ⟨i, handleBasePt_mem_handleSeamCurve g i⟩
      have hq_img : q ∈ ψ '' Set.Ioo (0 : I) 1 := by
        rw [hψ_img]; exact ⟨hqC, hqne⟩
      obtain ⟨t, ht, hqt⟩ := hq_img
      refine ⟨α t, ⟨t, ht, rfl⟩, ?_⟩
      change (α_raw t : OnePoint ℂ) = _
      rw [hα_Ioo_coe t ht]
      congr 3; exact Subtype.ext hqt
    · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      have hψt_mem : ψ t ∈ C₁ := by
        have h1 : ψ t ∈ ψ '' Set.Ioo (0 : I) 1 := ⟨t, ht, rfl⟩
        rw [hψ_img] at h1
        exact h1.1
      refine ⟨((handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht⟩ : handleComplDisks g) :
          OnePoint ℂ),
        ⟨handleComplSeamsHomeomorph g ⟨ψ t, hψ_compl t ht⟩,
          ⟨⟨ψ t, hψ_compl t ht⟩, hψt_mem, rfl⟩, rfl⟩,
        (hα_Ioo_coe t ht).symm⟩
  have hrel_bwd : C₁ = insert (handleBasePt g i)
      (Subtype.val '' ((handleComplSeamsHomeomorph g).symm ''
        (Subtype.val ⁻¹' ((apolloniusMoebius i.1).symm ''
          (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1)))))) := by
    have hbase_C₁ : handleBasePt g i ∈ C₁ := (hC₁_inter ▸ Set.mem_singleton _).1
    ext q
    simp only [Set.mem_insert_iff, Set.mem_image, Set.mem_preimage]
    constructor
    · intro hqC
      by_cases hqb : q = handleBasePt g i
      · exact Or.inl hqb
      · right
        have hq_compl : q ∈ (⋃ j : Fin g, handleSeamCurve g j)ᶜ := hC₁_compl ⟨hqC, hqb⟩
        let x : handleComplDisks g := handleComplSeamsHomeomorph g ⟨q, hq_compl⟩
        refine ⟨⟨q, hq_compl⟩, ⟨x, ?_, (handleComplSeamsHomeomorph g).symm_apply_apply _⟩, rfl⟩
        have hy : apolloniusMoebius i.1 x.1 ∈
            ((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1) := by
          rw [← hrel_fwd]
          exact ⟨x.1, ⟨x, ⟨⟨q, hq_compl⟩, hqC, rfl⟩, rfl⟩, rfl⟩
        exact ⟨apolloniusMoebius i.1 x.1, hy, (apolloniusMoebius i.1).symm_apply_apply _⟩
    · rintro (rfl | ⟨_, ⟨x, ⟨y, hy, hyx⟩, rfl⟩, rfl⟩)
      · exact hbase_C₁
      · change y ∈ ((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1) at hy
        rw [← hrel_fwd] at hy
        obtain ⟨z, ⟨x', ⟨⟨q', hq'_compl⟩, hq'C, hx'q'⟩, rfl⟩, hzy⟩ := hy
        have hxx' : x = x' := Subtype.ext <| by
          rw [← hyx, ← hzy, (apolloniusMoebius i.1).symm_apply_apply]
        rw [hxx', ← hx'q', (handleComplSeamsHomeomorph g).symm_apply_apply]
        exact hq'C
  exact ⟨α, hα_inj, hα_0, hα_1, hα_open, hα_disks, hrel_bwd, hrel_fwd⟩

end SpanningArcConstruction

/-! ### Section 4: Main Theorem -/

section MainTheorem

/-- Given a homeomorphism `e : HandleSurface g ≃ₜ HyperbolicSurface g hg` (`2 ≤ g`) sending each
`handleSeamCurve g k` onto `geodesicSet hg (a k)`, and an essential curve class `β` meeting
`geodesicSet hg (a i)` in a single point and disjoint from `geodesicSet hg (a j)` (`j ≠ i`),
produces a seam-collar rotation `h_rot ∈ Homeomorph.isotopyIdentitySubgroup (HandleSurface g)`
fixing `(handleSeamSource g i)ᶜ` pointwise and a simple planar spanning arc `α : C(I, ℂ)` from
`apollR1` to `apollR2` inside `openAnnulus apollR1 apollR2` avoiding the other Apollonian disks
whose open interior corresponds exactly to `C₁ \ {handleBasePt g i}` for
`C₁ := h_rot '' (e.symm '' geodesicSet hg β)`. -/
theorem exists_seam_rotation_and_spanning_arc {g : ℕ} (hg : 2 ≤ g)
    (e : HandleSurface g ≃ₜ HyperbolicSurface g hg)
    (a : Fin g → EssentialCurveClass (HyperbolicSurface g hg))
    (he : ∀ k : Fin g, e '' handleSeamCurve g k = geodesicSet hg (a k))
    (i : Fin g) (β : EssentialCurveClass (HyperbolicSurface g hg))
    (hdisj : ∀ j : Fin g, j ≠ i → Disjoint (geodesicSet hg (a j)) (geodesicSet hg β))
    (hcard : (geodesicSet hg (a i) ∩ geodesicSet hg β).ncard = 1) :
    ∃ (h_rot : HandleSurface g ≃ₜ HandleSurface g) (α : C(I, ℂ)),
      let C₁ : Set (HandleSurface g) := h_rot '' (e.symm '' geodesicSet hg β)
      h_rot ∈ Homeomorph.isotopyIdentitySubgroup (HandleSurface g) ∧
      (∀ q : HandleSurface g, q ∉ handleSeamSource g i → h_rot q = q) ∧
      (∀ j : Fin g, j ≠ i → ∀ q ∈ handleSeamCurve g j, h_rot q = q) ∧
      h_rot '' handleSeamCurve g i = handleSeamCurve g i ∧
      C₁ ∩ handleSeamCurve g i = {handleBasePt g i} ∧
      (∀ j : Fin g, j ≠ i → Disjoint (handleSeamCurve g j) C₁) ∧
      Function.Injective α ∧
      α 0 = (apollR1 : ℂ) ∧
      α 1 = (apollR2 : ℂ) ∧
      (∀ t ∈ Set.Ioo (0 : I) 1, α t ∈ openAnnulus apollR1 apollR2) ∧
      (∀ t ∈ Set.Ioo (0 : I) 1, ∀ k : Fin (2 * g), k.1 ≠ 2 * i.1 → k.1 ≠ 2 * i.1 + 1 →
        (α t : OnePoint ℂ) ∉ apolloniusMoebius i.1 '' puncturedSphereDisk k.1) ∧
      C₁ = insert (handleBasePt g i)
        (Subtype.val '' ((handleComplSeamsHomeomorph g).symm ''
          (Subtype.val ⁻¹' ((apolloniusMoebius i.1).symm ''
            (((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1)))))) ∧
      apolloniusMoebius i.1 '' (Subtype.val '' ((handleComplSeamsHomeomorph g) ''
        (Subtype.val ⁻¹' C₁))) = ((↑) : ℂ → OnePoint ℂ) '' (α '' Set.Ioo (0 : I) 1) := by
  obtain ⟨p₀, hp₀_inter, hp₀_cross⟩ :=
    exists_crossing_both_sides_seam hg e i (a i) β (he i) hcard
  have hp₀_seam : p₀ ∈ handleSeamCurve g i := (hp₀_inter ▸ Set.mem_singleton p₀).2
  obtain ⟨h_rot, hh_iso, hh_compl, -, hh_p₀, hh_seam, hh_pos, hh_neg, hh_other⟩ :=
    exists_seam_rotation_to_basePt i hp₀_seam
  set C₀ : Set (HandleSurface g) := e.symm '' geodesicSet hg β
  set C₁ : Set (HandleSurface g) := h_rot '' C₀
  have hC₁_inter : C₁ ∩ handleSeamCurve g i = {handleBasePt g i} := by
    rw [← hh_seam, ← Set.image_inter h_rot.injective, hp₀_inter, Set.image_singleton, hh_p₀]
  have hC₁_disj : ∀ j : Fin g, j ≠ i → Disjoint (handleSeamCurve g j) C₁ := by
    intro j hji
    rw [Set.disjoint_left]
    rintro q hqj ⟨_, ⟨y, hyB, rfl⟩, hqy⟩
    have hq_fix : h_rot q = q := hh_other j hji q hqj
    have hq_eq : e.symm y = q := h_rot.injective (hqy.trans hq_fix.symm)
    have hy_aj : y ∈ geodesicSet hg (a j) :=
      he j ▸ ⟨q, hqj, by rw [← hq_eq, e.apply_symm_apply]⟩
    exact Set.disjoint_left.mp (hdisj j hji) hy_aj hyB
  have hC₁_scc : IsSimpleClosedCurve C₁ := by
    obtain ⟨φB⟩ := (geodesicSet_isEssential hg β).1
    let F : HyperbolicSurface g hg ≃ₜ HandleSurface g := e.symm.trans h_rot
    have hF_img : F '' geodesicSet hg β = C₁ := Set.image_comp h_rot e.symm (geodesicSet hg β)
    have hF_symm : ∀ q ∈ C₁, F.symm q ∈ geodesicSet hg β := by
      intro q hq
      obtain ⟨y, hyB, hyq⟩ := hF_img.symm ▸ hq
      rwa [← hyq, F.symm_apply_apply]
    let eC : Circle ≃ₜ C₁ :=
      { toFun := fun u ↦ ⟨F (φB u).1, hF_img ▸ ⟨(φB u).1, (φB u).2, rfl⟩⟩
        invFun := fun q ↦ φB.symm ⟨F.symm q.1, hF_symm q.1 q.2⟩
        left_inv := fun u ↦ by
          change φB.symm ⟨F.symm (F (φB u).1), _⟩ = u
          have heq : (⟨F.symm (F (φB u).1), hF_symm _ (hF_img ▸ ⟨(φB u).1, (φB u).2, rfl⟩)⟩ :
              geodesicSet hg β) = φB u := Subtype.ext (F.symm_apply_apply _)
          rw [heq, φB.symm_apply_apply]
        right_inv := fun q ↦ Subtype.ext <| by
          change F (φB (φB.symm ⟨F.symm q.1, hF_symm q.1 q.2⟩)).1 = q.1
          rw [φB.apply_symm_apply, F.apply_symm_apply]
        continuous_toFun :=
          (F.continuous.comp (continuous_subtype_val.comp φB.continuous)).subtype_mk _
        continuous_invFun :=
          φB.symm.continuous.comp ((F.symm.continuous.comp continuous_subtype_val).subtype_mk _) }
    exact ⟨eC⟩
  have hC₁_cross : ∀ U : Set (HandleSurface g), IsOpen U → handleBasePt g i ∈ U →
      (U ∩ C₁ ∩ handleSeamPosSide g i).Nonempty ∧ (U ∩ C₁ ∩ handleSeamNegSide g i).Nonempty := by
    intro U hU_open hbase_U
    have hp₀_pre : p₀ ∈ h_rot ⁻¹' U := by simpa [hh_p₀] using hbase_U
    obtain ⟨⟨q_pos, ⟨hq_pos_U, hq_pos_C⟩, hq_pos_side⟩,
        ⟨q_neg, ⟨hq_neg_U, hq_neg_C⟩, hq_neg_side⟩⟩ :=
      hp₀_cross (h_rot ⁻¹' U) (hU_open.preimage h_rot.continuous) hp₀_pre
    exact ⟨⟨h_rot q_pos, ⟨hq_pos_U, ⟨q_pos, hq_pos_C, rfl⟩⟩,
        hh_pos ▸ ⟨q_pos, hq_pos_side, rfl⟩⟩,
      ⟨h_rot q_neg, ⟨hq_neg_U, ⟨q_neg, hq_neg_C, rfl⟩⟩,
        hh_neg ▸ ⟨q_neg, hq_neg_side, rfl⟩⟩⟩
  obtain ⟨ψ, δ₁, hδ₁_pos, hδ₁_lt, hψ0, hψ1, hψ_inj, hψ_img, hψ_neg, hψ_pos⟩ :=
    exists_parametrized_crossing_arc i hC₁_scc hC₁_inter hC₁_cross
  obtain ⟨α, hα_inj, hα0, hα1, hα_open, hα_disks, hrel_bwd, hrel_fwd⟩ :=
    exists_apollonian_spanning_arc_of_crossing i hC₁_inter hC₁_disj
      hδ₁_pos hδ₁_lt hψ0 hψ1 hψ_inj hψ_img hψ_neg hψ_pos
  exact ⟨h_rot, α, hh_iso, hh_compl, hh_other, hh_seam, hC₁_inter, hC₁_disj,
    hα_inj, hα0, hα1, hα_open, hα_disks, hrel_bwd, hrel_fwd⟩

end MainTheorem

end TopologicalSpace

end
