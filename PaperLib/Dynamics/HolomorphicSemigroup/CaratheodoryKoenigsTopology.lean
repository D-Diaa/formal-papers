module

public import PaperLib.Dynamics.HolomorphicSemigroup.CompleteFrequenciesStrip
public import TauCeti.Topology.FilledHull

import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.Analysis.Calculus.ContDiff.Approximation
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Contour.Curve.Concat
import TauCeti.Analysis.Contour.Curve.Integrability
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Winding.LocallyConstant
import TauCeti.Analysis.Contour.Winding.Number.Basic
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.Analysis.Contour.Winding.UnboundedComponent
import TauCeti.Topology.ConnectedComponents

/-!
# Carathéodory Plane Topology of Hyperbolic Koenigs Domains

This module establishes the planar topological reduction required for unconditional weak-star
completeness of bounded exponential frequencies on Carathéodory Koenigs domains with bounded
imaginary projection (Bracci–Gallardo-Gutiérrez–Yakubovich, *J. Eur. Math. Soc.*, 2024):

1. **Affine Rescaling into a Sub-Strip (`exists_affine_koenigsDomain_subset_piDivFour`)**:
   any Koenigs domain `Ω ⊆ ℂ` with bounded `koenigsImRange Ω`, `interior (closure Ω) = Ω`, and
   `HasAtMostTwoComplComponents (closure Ω)` affinely rescales onto a Koenigs domain
   `Ω₀ ⊆ {w : ℂ | |w.im| ≤ π / 4}` preserving `interior (closure Ω₀) = Ω₀` and
   `HasAtMostTwoComplComponents (closure Ω₀)`.
2. **Disk Carathéodory Geometry (`caratheodory_tanhHalf_domain_properties`)**:
   mapping `Ω₀ ⊆ {w : ℂ | |w.im| ≤ π / 4}` by `Complex.tanhHalf` produces a simply connected
   Carathéodory subdomain `D = tanhHalf '' Ω₀ ⊆ ball 0 1` satisfying `interior (closure D) = D`,
   `closure D ⊆ ball 0 1 ∪ {1, -1}`, `IsConnected (closure D)ᶜ`, and
   `TauCeti.filledHull (closure D) = closure D`. The proof analyzes the components of
   `(closure Ω₀)ᶜ` meeting `{π/4 < Im w}` and `{Im w < -π/4}`, using either the two-component
   dichotomy or a contour winding-number obstruction preventing `Ω₀` from extending to `Re w = -∞`.

## Main declarations

- `Complex.exists_affine_koenigsDomain_subset_piDivFour`
- `Complex.caratheodory_tanhHalf_domain_properties`
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped Interval Real

namespace Complex

section CaratheodoryTopology

private def affineShiftScale (scale : ℝ) (mid : ℝ) (hscale : 0 < scale) : ℂ ≃ₜ ℂ where
  toFun w := (scale : ℂ) * (w - (mid : ℂ) * I)
  invFun w := w / (scale : ℂ) + (mid : ℂ) * I
  left_inv w := by
    have hne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
    field_simp [hne]; ring
  right_inv w := by
    have hne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
    field_simp [hne]; ring
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- Affine vertical centering and rescaling of any Koenigs domain with bounded imaginary
projection into `{w : ℂ | |w.im| ≤ Real.pi / 4}`, preserving `IsKoenigsDomain`,
`interior (closure _) = _`, and `HasAtMostTwoComplComponents (closure _)`. -/
theorem exists_affine_koenigsDomain_subset_piDivFour {Ω : Set ℂ}
    (hΩ : IsKoenigsDomain Ω)
    (hbdd : BddBelow (koenigsImRange Ω) ∧ BddAbove (koenigsImRange Ω))
    (hint : interior (closure Ω) = Ω)
    (hcomp : HasAtMostTwoComplComponents (closure Ω)) :
    ∃ (scale : ℝ) (mid : ℝ), 0 < scale ∧
      let Ω₀ : Set ℂ := (fun w : ℂ ↦ (scale : ℂ) * (w - (mid : ℂ) * I)) '' Ω
      IsKoenigsDomain Ω₀ ∧
      Ω₀ ⊆ {w : ℂ | |w.im| ≤ Real.pi / 4} ∧
      interior (closure Ω₀) = Ω₀ ∧
      HasAtMostTwoComplComponents (closure Ω₀) := by
  obtain ⟨m, hm⟩ := hbdd.1
  obtain ⟨M, hM⟩ := hbdd.2
  obtain ⟨hΩ_open, hΩ_ne, hΩ_sc, hΩ_prop, hΩ_star⟩ := isKoenigsDomain_iff.mp hΩ
  obtain ⟨w₀, hw₀⟩ := hΩ_ne
  have hmM : m ≤ M := (hm ⟨w₀, hw₀, rfl⟩).trans (hM ⟨w₀, hw₀, rfl⟩)
  set mid : ℝ := (m + M) / 2
  set rad : ℝ := max ((M - m) / 2) 1
  have hrad_pos : 0 < rad := by dsimp [rad]; positivity
  set scale : ℝ := (Real.pi / 4) / rad
  have hscale_pos : 0 < scale := div_pos (by positivity) hrad_pos
  let e : ℂ ≃ₜ ℂ := affineShiftScale scale mid hscale_pos
  refine ⟨scale, mid, hscale_pos, ?_, ?_, ?_, ?_⟩
  · change IsKoenigsDomain (e '' Ω)
    rw [isKoenigsDomain_iff]
    refine ⟨e.isOpen_image.mpr hΩ_open, ⟨e w₀, mem_image_of_mem e hw₀⟩,
      e.isSimplyConnected_image.mpr hΩ_sc, fun huniv ↦ hΩ_prop ?_, ?_⟩
    · ext z; refine ⟨fun _ ↦ mem_univ z, fun _ ↦ ?_⟩
      have hez : e z ∈ e '' Ω := huniv ▸ mem_univ (e z)
      rcases hez with ⟨w, hw, hwe⟩; rwa [e.injective hwe] at hw
    · rintro _ ⟨w, hw, rfl⟩ t ht
      have hscale_ne : scale ≠ 0 := hscale_pos.ne'
      have hmem : w + ((t / scale : ℝ) : ℂ) ∈ Ω :=
        hΩ_star w hw (t / scale) (div_nonneg ht hscale_pos.le)
      refine ⟨w + ((t / scale : ℝ) : ℂ), hmem, ?_⟩
      change (scale : ℂ) * ((w + ((t / scale : ℝ) : ℂ)) - (mid : ℂ) * I) =
        (scale : ℂ) * (w - (mid : ℂ) * I) + (t : ℂ)
      push_cast; field_simp [hscale_ne]; ring
  · rintro _ ⟨w, hw, rfl⟩
    change |((scale : ℂ) * (w - (mid : ℂ) * I)).im| ≤ Real.pi / 4
    have him : ((scale : ℂ) * (w - (mid : ℂ) * I)).im = scale * (w.im - mid) := by simp
    have hm_le : m ≤ w.im := hm ⟨w, hw, rfl⟩
    have hM_le : w.im ≤ M := hM ⟨w, hw, rfl⟩
    have habs : |w.im - mid| ≤ rad :=
      (abs_le.mpr ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩ :
        |w.im - mid| ≤ (M - m) / 2).trans (le_max_left _ _)
    rw [him, abs_mul, abs_of_pos hscale_pos]
    calc scale * |w.im - mid| ≤ scale * rad := mul_le_mul_of_nonneg_left habs hscale_pos.le
      _ = Real.pi / 4 := by dsimp [scale]; field_simp [hrad_pos.ne']
  · change interior (closure (e '' Ω)) = e '' Ω
    rw [← e.image_closure, ← e.image_interior, hint]
  · change HasAtMostTwoComplComponents (closure (e '' Ω))
    rw [← e.image_closure]
    have hcompl_eq : (e '' closure Ω)ᶜ = e '' (closure Ω)ᶜ := by
      ext z; simp only [mem_compl_iff, mem_image]
      exact ⟨fun h ↦ ⟨e.symm z, fun h0 ↦ h ⟨e.symm z, h0, e.apply_symm_apply z⟩,
        e.apply_symm_apply z⟩,
        fun ⟨w, hw, hwe⟩ ⟨u, hu, hue⟩ ↦ hw (e.injective (hue.trans hwe.symm) ▸ hu)⟩
    rw [hasAtMostTwoComplComponents_iff, hcompl_eq]
    rcases hcomp with he | ⟨C₁, C₂, hC₁, hC₂, hU⟩
    · left; rw [he, image_empty]
    · right
      refine ⟨e '' C₁, e '' C₂, hC₁.image e e.continuous.continuousOn,
        hC₂.image e e.continuous.continuousOn, ?_⟩
      rw [hU, image_union]

private lemma one_sub_mem_slitPlane_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 - z ∈ Complex.slitPlane := by
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
  rw [sub_re, one_re]; linarith [Complex.re_le_norm z]

private lemma cayley_re_zero_of_norm_eq_one {ζ : ℂ} (hζ : ‖ζ‖ = 1) :
    ((1 + ζ) / (1 - ζ)).re = 0 := by
  rw [Complex.div_re, Complex.add_re, Complex.one_re, Complex.sub_re, Complex.one_re,
    Complex.add_im, Complex.one_im, zero_add, Complex.sub_im, Complex.one_im, zero_sub,
    ← add_div]
  have h1 : (1 + ζ.re) * (1 - ζ.re) + ζ.im * -ζ.im = 1 - (ζ.re * ζ.re + ζ.im * ζ.im) := by ring
  have hnormSq : Complex.normSq ζ = 1 := by
    rw [← Complex.sq_norm, hζ, one_pow]
  rw [Complex.normSq_apply] at hnormSq
  rw [h1, hnormSq, sub_self, zero_div]

private lemma continuousAt_artanhLog_of_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ContinuousAt artanhLog z := by
  have h1mz : 1 - z ≠ 0 := Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_ball hz)
  have hq_re : 0 < ((1 + z) / (1 - z)).re := by
    rw [Complex.div_re, Complex.add_re, Complex.one_re, Complex.sub_re, Complex.one_re,
      Complex.add_im, Complex.one_im, zero_add, Complex.sub_im, Complex.one_im, zero_sub,
      ← add_div]
    have hnum : (1 + z.re) * (1 - z.re) + z.im * -z.im = 1 - ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hnum]
    have hz1 := mem_ball_zero_iff.mp hz
    exact div_pos (by nlinarith [norm_nonneg z]) (Complex.normSq_pos.mpr h1mz)
  have hslit : (1 + z) / (1 - z) ∈ Complex.slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl hq_re)
  have hrat : ContinuousAt (fun u : ℂ ↦ (1 + u) / (1 - u)) z :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1mz
  exact ContinuousAt.comp (g := Complex.log) (f := fun u : ℂ ↦ (1 + u) / (1 - u))
    (continuousAt_clog hslit) hrat

private lemma abs_im_artanhLog_of_sphere_sdiff {ζ : ℂ} (hζ : ‖ζ‖ = 1) (h1 : ζ ≠ 1) (hn1 : ζ ≠ -1) :
    ContinuousAt artanhLog ζ ∧ |(artanhLog ζ).im| = Real.pi / 2 := by
  have h1mζ : 1 - ζ ≠ 0 := sub_ne_zero.mpr h1.symm
  have h1pζ : 1 + ζ ≠ 0 := fun h0 ↦ hn1 (by linear_combination h0)
  set q : ℂ := (1 + ζ) / (1 - ζ)
  have hq_ne : q ≠ 0 := div_ne_zero h1pζ h1mζ
  have hq_re : q.re = 0 := cayley_re_zero_of_norm_eq_one hζ
  have hq_im_ne : q.im ≠ 0 := fun him ↦ hq_ne (Complex.ext hq_re him)
  have hq_slit : q ∈ Complex.slitPlane := Complex.mem_slitPlane_iff.mpr (Or.inr hq_im_ne)
  have hrat : ContinuousAt (fun u : ℂ ↦ (1 + u) / (1 - u)) ζ :=
    (continuousAt_const.add continuousAt_id).div (continuousAt_const.sub continuousAt_id) h1mζ
  refine ⟨ContinuousAt.comp (g := Complex.log) (f := fun u : ℂ ↦ (1 + u) / (1 - u))
    (continuousAt_clog hq_slit) hrat, ?_⟩
  rw [artanhLog_def, Complex.log_im]
  rcases lt_or_gt_of_ne hq_im_ne with him | him
  · rw [Complex.arg_eq_neg_pi_div_two_iff.mpr ⟨hq_re, him⟩, abs_neg, abs_of_pos (by positivity)]
  · rw [Complex.arg_eq_pi_div_two_iff.mpr ⟨hq_re, him⟩, abs_of_pos (by positivity)]

private lemma continuousOn_tanhHalf_canonStrip_closure :
    ContinuousOn tanhHalf {w : ℂ | |w.im| ≤ Real.pi / 2} :=
  differentiableOn_tanhHalf_wide.continuousOn.mono fun w (hw : |w.im| ≤ Real.pi / 2) ↦
    (show |w.im| ≤ Real.pi / 2 from hw).trans_lt (by linarith [Real.pi_pos])

private lemma norm_tanhHalf_boundary_eq_one {x sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    ‖tanhHalf ((x : ℂ) + (sgn * (Real.pi / 2) : ℝ) * I)‖ = 1 ∧
      tanhHalf ((x : ℂ) + (sgn * (Real.pi / 2) : ℝ) * I) ≠ 1 ∧
      tanhHalf ((x : ℂ) + (sgn * (Real.pi / 2) : ℝ) * I) ≠ -1 := by
  set w : ℂ := (x : ℂ) + (sgn * (Real.pi / 2) : ℝ) * I
  have he : Complex.exp w = (((Real.exp x * sgn : ℝ) : ℂ)) * I := by
    dsimp [w]
    rw [Complex.exp_add, ← Complex.ofReal_exp, Complex.exp_mul_I]
    rcases hsgn with rfl | rfl <;> simp
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  have hre_val : (Complex.exp w).re = 0 := by rw [he]; simp
  have him_ne : (Complex.exp w).im ≠ 0 := by
    rw [he, mul_im, ofReal_re, ofReal_im, I_re, I_im]
    simp [mul_ne_zero (Real.exp_pos x).ne' hsgn_ne]
  have hden_ne : Complex.exp w + 1 ≠ 0 := fun h0 ↦ by
    have := congrArg Complex.im h0; simp [him_ne] at this
  have hsq : ‖Complex.exp w - 1‖ ^ 2 = ‖Complex.exp w + 1‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, sub_re, one_re, add_re, sub_im, one_im,
      add_im, hre_val]; ring
  have hnorm1 : ‖tanhHalf w‖ = 1 := by
    rw [tanhHalf_def, norm_div, div_eq_one_iff_eq (norm_ne_zero_iff.mpr hden_ne)]
    nlinarith [norm_nonneg (Complex.exp w - 1), norm_nonneg (Complex.exp w + 1)]
  refine ⟨hnorm1, fun h1 ↦ ?_, fun hn1 ↦ ?_⟩
  · have hmul := (div_eq_one_iff_eq hden_ne).mp h1
    have h0 : (2 : ℂ) = 0 := by linear_combination -hmul
    norm_num at h0
  · have hmul : Complex.exp w - 1 = -(Complex.exp w + 1) := by
      rw [tanhHalf_def] at hn1; rw [div_eq_iff hden_ne] at hn1; simpa [neg_one_mul] using hn1
    have h0 : Complex.exp w = 0 := by linear_combination hmul / 2
    exact Complex.exp_ne_zero w h0

private lemma joinedIn_compl_closedBall_sphere_two {s : Set ℂ}
    (hs : closure s ⊆ closedBall (0 : ℂ) 1) {z : ℂ} (hz : 1 < ‖z‖) :
    JoinedIn (closure s)ᶜ z 2 := by
  have hsub : (closedBall (0 : ℂ) 1)ᶜ ⊆ (closure s)ᶜ := compl_subset_compl.mpr hs
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (by linarith)
  set w : ℂ := ((2 / ‖z‖ : ℝ) : ℂ) * z
  have hw_norm : ‖w‖ = 2 := by
    dsimp [w]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ (norm_pos_iff.mpr hz_ne).ne']
  have hj1 : JoinedIn (closedBall (0 : ℂ) 1)ᶜ z w := by
    refine ⟨⟨⟨fun t ↦ (((1 - (t : ℝ)) + (t : ℝ) * (2 / ‖z‖) : ℝ) : ℂ) * z, by fun_prop⟩,
      by simp, by simp [w]⟩, fun t ↦ ?_⟩
    simp only [Path.coe_mk_mk, mem_compl_iff, mem_closedBall_zero_iff, not_le]
    have hcoef_pos : 0 < 1 - (t : ℝ) + (t : ℝ) * (2 / ‖z‖) := by
      have ht0 : 0 ≤ (t : ℝ) := t.2.1
      have ht1 : (t : ℝ) ≤ 1 := t.2.2
      have h1 : 0 ≤ 1 - (t : ℝ) := by linarith
      have h2 : 0 ≤ (t : ℝ) * (2 / ‖z‖) := by positivity
      rcases eq_or_lt_of_le ht0 with ht0' | ht0'
      · rw [← ht0']; norm_num
      · positivity
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef_pos.le,
      (show (1 - (t : ℝ) + (t : ℝ) * (2 / ‖z‖)) * ‖z‖ = (1 - (t : ℝ)) * ‖z‖ + (t : ℝ) * 2 by
        field_simp [(norm_pos_iff.mpr hz_ne).ne'])]
    have ht0 : 0 ≤ (t : ℝ) := t.2.1; have ht1 : (t : ℝ) ≤ 1 := t.2.2
    rcases eq_or_lt_of_le ht0 with ht0' | ht0'
    · rw [← ht0']; linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr ht1) (sub_pos.mpr hz).le]
  have hj2 : JoinedIn (closedBall (0 : ℂ) 1)ᶜ w 2 := by
    refine ⟨⟨⟨fun t ↦ 2 * Complex.exp (((1 - (t : ℝ)) * Complex.arg w : ℝ) * I), by fun_prop⟩,
      ?_, by simp⟩, fun t ↦ ?_⟩
    · change (2 : ℂ) * Complex.exp (((1 - (0 : ℝ)) * Complex.arg w : ℝ) * I) = w
      rw [sub_zero, one_mul, ← Complex.ofReal_ofNat 2, ← hw_norm]
      exact Complex.norm_mul_exp_arg_mul_I w
    · simp only [Path.coe_mk_mk, mem_compl_iff, mem_closedBall_zero_iff, not_le]
      rw [norm_mul, Complex.norm_ofNat, Complex.norm_exp_ofReal_mul_I, mul_one]; norm_num
  exact (hj1.trans hj2).mono hsub

private lemma joinedIn_compl_two_of_norm_eq_one {s : Set ℂ} (hs : closure s ⊆ closedBall (0 : ℂ) 1)
    {z : ℂ} (hz_mem : z ∈ (closure s)ᶜ) (hz1 : ‖z‖ = 1) :
    JoinedIn (closure s)ᶜ z 2 := by
  have hj1 : JoinedIn (closure s)ᶜ z ((2 : ℂ) * z) := by
    refine ⟨⟨⟨fun t ↦ ((1 + (t : ℝ) : ℝ) : ℂ) * z, by fun_prop⟩, by simp,
      by push_cast; ring⟩, fun t ↦ ?_⟩
    rcases eq_or_lt_of_le t.2.1 with ht0 | ht0
    · simpa [← ht0] using hz_mem
    · intro hmem
      have hle := mem_closedBall_zero_iff.mp (hs hmem)
      simp only [Path.coe_mk_mk] at hle
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [t.2.1]), hz1,
        mul_one] at hle
      linarith
  have h2z_norm : ‖(2 : ℂ) * z‖ = 2 := by rw [norm_mul, Complex.norm_ofNat, hz1, mul_one]
  exact hj1.trans (joinedIn_compl_closedBall_sphere_two hs (by rw [h2z_norm]; norm_num))

private lemma closure_right_translate_subset {Ω : Set ℂ}
    (hstar : ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω) {w : ℂ} (hw : w ∈ closure Ω)
    {t : ℝ} (ht : 0 ≤ t) : w + (t : ℂ) ∈ closure Ω := by
  have hcont : Continuous (fun u : ℂ ↦ u + (t : ℂ)) := continuous_id.add continuous_const
  have him : (fun u : ℂ ↦ u + (t : ℂ)) '' closure Ω ⊆ closure ((fun u : ℂ ↦ u + (t : ℂ)) '' Ω) :=
    image_closure_subset_closure_image hcont
  refine closure_mono ?_ (him ⟨w, hw, rfl⟩)
  rintro _ ⟨u, hu, rfl⟩; exact hstar u hu t ht

private lemma compl_closure_sub_nonneg_mem {Ω : Set ℂ}
    (hstar : ∀ w ∈ Ω, ∀ t : ℝ, 0 ≤ t → w + (t : ℂ) ∈ Ω) {w : ℂ} (hw : w ∈ (closure Ω)ᶜ)
    {t : ℝ} (ht : 0 ≤ t) : w - (t : ℂ) ∈ (closure Ω)ᶜ := fun hmem ↦ by
  have h := closure_right_translate_subset hstar hmem ht
  rw [sub_add_cancel] at h; exact hw h

private lemma windingNumber_piecewise_seg_horiz {f : ℂ → ℂ} {x₁ x₂ y : ℝ} :
    ∫ t in (0 : ℝ)..1,
      ((x₂ - x₁ : ℝ) : ℂ) * f (((x₁ : ℂ) + (y : ℂ) * I) + (t : ℂ) * ((x₂ - x₁ : ℝ) : ℂ)) =
      ∫ x in x₁..x₂, f ((x : ℂ) + (y : ℂ) * I) := by
  by_cases hdx : x₂ - x₁ = 0
  · have hx : x₂ = x₁ := sub_eq_zero.mp hdx
    simp [hx]
  · let g : ℝ → ℂ := fun u ↦ f ((u : ℂ) + (y : ℂ) * I)
    have heq : (fun t : ℝ ↦ ((x₂ - x₁ : ℝ) : ℂ) *
          f (((x₁ : ℂ) + (y : ℂ) * I) + (t : ℂ) * ((x₂ - x₁ : ℝ) : ℂ))) =
        fun t : ℝ ↦ @HSMul.hSMul ℝ ℂ ℂ _ (x₂ - x₁) (g ((x₂ - x₁) * t + x₁)) := by
      ext t
      have hid : (((x₁ : ℂ) + (y : ℂ) * I) + (t : ℂ) * ((x₂ - x₁ : ℝ) : ℂ)) =
          (((x₂ - x₁) * t + x₁ : ℝ) : ℂ) + (y : ℂ) * I := by push_cast; ring
      rw [hid]
      exact (@Complex.real_smul (x₂ - x₁) (g ((x₂ - x₁) * t + x₁))).symm
    rw [heq, intervalIntegral.integral_smul, intervalIntegral.smul_integral_comp_mul_add g]
    simp [g]

private lemma windingNumber_piecewise_seg_vert {f : ℂ → ℂ} {x y₁ y₂ : ℝ} :
    ∫ t in (0 : ℝ)..1,
      (((y₂ - y₁ : ℝ) : ℂ) * I) *
        f (((x : ℂ) + (y₁ : ℂ) * I) + (t : ℂ) * (((y₂ - y₁ : ℝ) : ℂ) * I)) =
      I * ∫ y in y₁..y₂, f ((x : ℂ) + (y : ℂ) * I) := by
  by_cases hdy : y₂ - y₁ = 0
  · have hy : y₂ = y₁ := sub_eq_zero.mp hdy
    simp [hy]
  · let g : ℝ → ℂ := fun v ↦ f ((x : ℂ) + (v : ℂ) * I)
    have heq : (fun t : ℝ ↦ (((y₂ - y₁ : ℝ) : ℂ) * I) *
          f (((x : ℂ) + (y₁ : ℂ) * I) + (t : ℂ) * (((y₂ - y₁ : ℝ) : ℂ) * I))) =
        fun t : ℝ ↦ I * @HSMul.hSMul ℝ ℂ ℂ _ (y₂ - y₁) (g ((y₂ - y₁) * t + y₁)) := by
      ext t
      have hid : (((x : ℂ) + (y₁ : ℂ) * I) + (t : ℂ) * (((y₂ - y₁ : ℝ) : ℂ) * I)) =
          (x : ℂ) + (((y₂ - y₁) * t + y₁ : ℝ) : ℂ) * I := by push_cast; ring
      rw [hid]
      have hmul : (((y₂ - y₁ : ℝ) : ℂ) * I) * g ((y₂ - y₁) * t + y₁) =
          I * (((y₂ - y₁ : ℝ) : ℂ) * g ((y₂ - y₁) * t + y₁)) := by ring
      rw [hmul, ← @Complex.real_smul (y₂ - y₁) (g ((y₂ - y₁) * t + y₁))]
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral.integral_smul,
      intervalIntegral.smul_integral_comp_mul_add g]
    simp [g]

private lemma disjoint_left_ray_of_compl_closure_connected {Ω : Set ℂ}
    (hΩ : IsKoenigsDomain Ω) (hsub : Ω ⊆ {w : ℂ | |w.im| ≤ Real.pi / 4})
    (hjoin : ((3 * Real.pi / 8 : ℝ) : ℂ) * I ∈
      connectedComponentIn (closure Ω)ᶜ (-((3 * Real.pi / 8 : ℝ) : ℂ) * I)) :
    ∃ R : ℝ, 0 < R ∧ ∀ w ∈ Ω, -R ≤ w.re := by
  obtain ⟨hΩ_open, ⟨w₀, hw₀⟩, hΩ_sc, _, hΩ_star⟩ := isKoenigsDomain_iff.mp hΩ
  have hcl_sub : closure Ω ⊆ {w : ℂ | |w.im| ≤ Real.pi / 4} :=
    closure_minimal hsub (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  set y₀ : ℝ := 3 * Real.pi / 8
  have hy₀_gt : Real.pi / 4 < y₀ := by dsimp [y₀]; linarith [Real.pi_pos]
  have hjoined := (isClosed_closure.isOpen_compl).joinedIn_of_mem_connectedComponentIn hjoin
  obtain ⟨γ, hγ_cd, hγ0, hγ1, hγ_maps⟩ :=
    (hjoined.symm.mono (connectedComponentIn_subset _ _)).exists_contDiff_mapsTo
      isClosed_closure.isOpen_compl
  have hre_cpt : IsCompact ((fun t : ℝ ↦ |(γ t).re|) '' Icc 0 1) :=
    isCompact_Icc.image (Continuous.abs (Complex.continuous_re.comp hγ_cd.continuous))
  set R : ℝ := sSup ((fun t : ℝ ↦ |(γ t).re|) '' Icc 0 1) + 1
  have hR_pos : 0 < R := by
    have h0_mem : |(γ 0).re| ∈ (fun t : ℝ ↦ |(γ t).re|) '' Icc 0 1 :=
      ⟨0, left_mem_Icc.mpr zero_le_one, rfl⟩
    have h0_le : |(γ 0).re| ≤ sSup ((fun t : ℝ ↦ |(γ t).re|) '' Icc 0 1) :=
      le_csSup hre_cpt.bddAbove h0_mem
    dsimp [R]; linarith [abs_nonneg (γ 0).re]
  have hγ_re_lt : ∀ t ∈ Icc (0 : ℝ) 1, |(γ t).re| < R := fun t ht ↦ by
    have hle := le_csSup hre_cpt.bddAbove ⟨t, ht, rfl⟩
    dsimp [R]; linarith
  refine ⟨R, hR_pos, fun w₁ hw₁ ↦ ?_⟩
  by_contra hw₁_lt; push Not at hw₁_lt
  set T : ℝ := max (R + 2 - w₀.re) 0
  set w₂ : ℂ := w₀ + (T : ℂ)
  have hw₂_mem : w₂ ∈ Ω := hΩ_star w₀ hw₀ T (le_max_right _ _)
  have hw₂_re : R + 2 ≤ w₂.re := by
    change R + 2 ≤ w₀.re + T; linarith [le_max_left (R + 2 - w₀.re) 0]
  obtain ⟨c_w, _, hc_w⟩ := hΩ_sc.isPathConnected
  have hη_join : JoinedIn Ω w₁ w₂ := (hc_w hw₁).symm.trans (hc_w hw₂_mem)
  obtain ⟨η, hη_maps⟩ := hη_join
  have hη_cpt : IsCompact ((fun t : ℝ ↦ |(η.extend t).re|) '' Icc 0 1) :=
    isCompact_Icc.image (Continuous.abs (Complex.continuous_re.comp η.continuous_extend))
  set M : ℝ := max (R + 2) (sSup ((fun t : ℝ ↦ |(η.extend t).re|) '' Icc 0 1) + 1)
  have hM_gt : R + 2 ≤ M := le_max_left _ _
  have hη_re_lt : ∀ t ∈ Icc (0 : ℝ) 1, |(η.extend t).re| < M := fun t ht ↦ by
    have hle := le_csSup hη_cpt.bddAbove ⟨t, ht, rfl⟩
    linarith [le_max_right (R + 2) (sSup ((fun t : ℝ ↦ |(η.extend t).re|) '' Icc 0 1) + 1)]
  let vp : ℂ := (y₀ : ℂ) * I
  let vm : ℂ := -(y₀ : ℂ) * I
  let z_bl : ℂ := (-M : ℂ) - (y₀ : ℂ) * I
  let z_tl : ℂ := (-M : ℂ) + (y₀ : ℂ) * I
  let z_br : ℂ := ((R + 1 : ℝ) : ℂ) - (y₀ : ℂ) * I
  let z_tr : ℂ := ((R + 1 : ℝ) : ℂ) + (y₀ : ℂ) * I
  let lin : ℂ → ℂ → ℝ → ℂ := fun a b s ↦ a + (s : ℂ) * (b - a)
  let ΓL : ℝ → ℂ := fun t ↦
    if t ≤ 1 then lin vp z_tl t
    else if t ≤ 2 then lin z_tl z_bl (t - 1)
    else if t ≤ 3 then lin z_bl vm (t - 2)
    else γ (4 - t)
  let ΓR : ℝ → ℂ := fun t ↦
    if t ≤ 1 then lin vm z_br t
    else if t ≤ 2 then lin z_br z_tr (t - 1)
    else if t ≤ 3 then lin z_tr vp (t - 2)
    else γ (t - 3)
  have hlin_pC1 : ∀ (a b d : ℝ) (p q : ℂ),
      TauCeti.IsPiecewiseC1On (fun t ↦ lin p q (t - d)) a b := fun a b d p q ↦ by
    have hcd : ContDiff ℝ 1 (fun t : ℝ ↦ lin p q (t - d)) := by
      have heq : (fun t : ℝ ↦ lin p q (t - d)) =
          fun t : ℝ ↦ p + Complex.ofRealCLM (t - d) * (q - p) := by
        ext t; simp [lin]
      rw [heq]
      exact contDiff_const.add
        ((Complex.ofRealCLM.contDiff.comp (contDiff_id.sub contDiff_const)).mul contDiff_const)
    exact TauCeti.IsPiecewiseC1On.of_contDiffOn hcd.contDiffOn
  have hΓL_pC1 : TauCeti.IsPiecewiseC1On ΓL 0 4 := by
    have h1 : TauCeti.IsPiecewiseC1On (fun t ↦ lin vp z_tl t) 0 1 := by
      simpa only [sub_zero] using hlin_pC1 0 1 0 vp z_tl
    have h2 : TauCeti.IsPiecewiseC1On (fun t ↦ lin z_tl z_bl (t - 1)) 1 2 :=
      hlin_pC1 1 2 1 z_tl z_bl
    have h3 : TauCeti.IsPiecewiseC1On (fun t ↦ lin z_bl vm (t - 2)) 2 3 :=
      hlin_pC1 2 3 2 z_bl vm
    have h4 : TauCeti.IsPiecewiseC1On (fun t ↦ γ (4 - t)) 3 4 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn ((hγ_cd.of_le le_top).comp (by fun_prop)).contDiffOn
    have h34 := h3.if_le h4 (by norm_num) (by norm_num) (by
      dsimp [lin]; rw [show (3 : ℝ) - 2 = 1 by norm_num, show (4 : ℝ) - 3 = 1 by norm_num]
      simp [vm, hγ1])
    have h24 := h2.if_le h34 (by norm_num) (by norm_num) (by norm_num [lin])
    exact h1.if_le h24 (by norm_num) (by norm_num) (by norm_num [lin])
  have hΓR_pC1 : TauCeti.IsPiecewiseC1On ΓR 0 4 := by
    have h1 : TauCeti.IsPiecewiseC1On (fun t ↦ lin vm z_br t) 0 1 := by
      simpa only [sub_zero] using hlin_pC1 0 1 0 vm z_br
    have h2 : TauCeti.IsPiecewiseC1On (fun t ↦ lin z_br z_tr (t - 1)) 1 2 :=
      hlin_pC1 1 2 1 z_br z_tr
    have h3 : TauCeti.IsPiecewiseC1On (fun t ↦ lin z_tr vp (t - 2)) 2 3 :=
      hlin_pC1 2 3 2 z_tr vp
    have h4 : TauCeti.IsPiecewiseC1On (fun t ↦ γ (t - 3)) 3 4 :=
      TauCeti.IsPiecewiseC1On.of_contDiffOn ((hγ_cd.of_le le_top).comp (by fun_prop)).contDiffOn
    have h34 := h3.if_le h4 (by norm_num) (by norm_num) (by
      dsimp [lin]; rw [show (3 : ℝ) - 2 = 1 by norm_num, show (3 : ℝ) - 3 = 0 by norm_num]
      simp [hγ0, vp])
    have h24 := h2.if_le h34 (by norm_num) (by norm_num) (by norm_num [lin])
    exact h1.if_le h24 (by norm_num) (by norm_num) (by norm_num [lin])
  have hΓL_closed : ΓL 0 = ΓL 4 := by
    dsimp [ΓL]; norm_num [lin, hγ0, vp]
  have hΓR_closed : ΓR 0 = ΓR 4 := by
    dsimp [ΓR]; norm_num [lin, vm, hγ1]
  have hη_avoid_ΓL : ∀ s ∈ Icc (0 : ℝ) 1, η.extend s ∉ ΓL '' Icc 0 4 := fun s hs ⟨t, ht, hteq⟩ ↦ by
    have hη_mem : η.extend s ∈ Ω := by simpa [η.extend_apply hs] using hη_maps ⟨s, hs⟩
    have hη_im : |(η.extend s).im| ≤ Real.pi / 4 := hsub hη_mem
    have hη_re : |(η.extend s).re| < M := hη_re_lt s hs
    have hη_cl : η.extend s ∈ closure Ω := subset_closure hη_mem
    dsimp [ΓL] at hteq
    split_ifs at hteq with h1 h2 h3
    · have him' : (η.extend s).im = y₀ := by
        simpa [lin, vp, z_tl] using (congrArg Complex.im hteq).symm
      have := abs_le.mp hη_im; linarith
    · have hre' : (η.extend s).re = -M := by
        simpa [lin, z_tl, z_bl] using (congrArg Complex.re hteq).symm
      rw [hre', abs_neg, abs_of_pos (by linarith)] at hη_re; exact lt_irrefl M hη_re
    · have him' : (η.extend s).im = -y₀ := by
        simpa [lin, z_bl, vm] using (congrArg Complex.im hteq).symm
      have := abs_le.mp hη_im; linarith
    · exact hγ_maps ⟨by linarith [ht.2], by linarith⟩ (hteq ▸ hη_cl)
  have hwind_eq : TauCeti.Contour.windingNumber ΓL 0 4 w₁ =
      TauCeti.Contour.windingNumber ΓL 0 4 w₂ := by
    refine hΓL_pC1.windingNumber_eq_of_mem_connectedComponentIn hΓL_closed ?_
    have him_conn : IsConnected (η.extend '' Icc (0 : ℝ) 1) :=
      (isConnected_Icc zero_le_one).image η.extend η.continuous_extend.continuousOn
    have him_sub : η.extend '' Icc (0 : ℝ) 1 ⊆ (ΓL '' uIcc (0 : ℝ) 4)ᶜ := by
      rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4)]
      rintro _ ⟨s, hs, rfl⟩; exact hη_avoid_ΓL s hs
    have hw₁_in : w₁ ∈ η.extend '' Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one, η.extend_zero⟩
    have hw₂_in : w₂ ∈ η.extend '' Icc (0 : ℝ) 1 :=
      ⟨1, right_mem_Icc.mpr zero_le_one, η.extend_one⟩
    exact him_conn.isPreconnected.subset_connectedComponentIn hw₂_in him_sub hw₁_in
  have hΓR_strip : ∀ t ∈ Icc (0 : ℝ) 4, -R ≤ (ΓR t).re ∧ (ΓR t).re ≤ R + 1 := fun t ht ↦ by
    dsimp [ΓR]
    split_ifs with h1 h2 h3
    · have hre : (lin vm z_br t).re = t * (R + 1) := by dsimp [lin, vm, z_br]; simp
      rw [hre]; exact ⟨by nlinarith [ht.1], by nlinarith [ht.1, h1]⟩
    · dsimp [lin, z_br, z_tr]; simp; linarith
    · have hre : (lin z_tr vp (t - 2)).re = (R + 1) * (3 - t) := by
        dsimp [lin, z_tr, vp]; simp; ring
      rw [hre]; exact ⟨by nlinarith [h3], by nlinarith [h2, h3]⟩
    · have h4 : t - 3 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [ht.2]⟩
      have ha := abs_lt.mp (hγ_re_lt _ h4)
      exact ⟨ha.1.le, ha.2.le.trans (by linarith)⟩
  have hΓR_w₁ : TauCeti.Contour.windingNumber ΓR 0 4 w₁ = 0 := by
    refine hΓR_pC1.windingNumber_eq_zero_of_ray hΓR_closed (v := -1) (by norm_num) ?_
    rintro c hc ⟨t, ht, hteq⟩
    have hre := congrArg Complex.re hteq
    simp only [add_re, ofReal_re, neg_re, mul_neg, mul_one] at hre
    have := (hΓR_strip t (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4) ▸ ht)).1
    linarith
  have hΓR_w₂ : TauCeti.Contour.windingNumber ΓR 0 4 w₂ = 0 := by
    refine hΓR_pC1.windingNumber_eq_zero_of_ray hΓR_closed (v := 1) one_ne_zero ?_
    rintro c hc ⟨t, ht, hteq⟩
    have hre := congrArg Complex.re hteq
    simp only [add_re, ofReal_re, mul_one] at hre
    have := (hΓR_strip t (uIcc_of_le (by norm_num : (0 : ℝ) ≤ 4) ▸ ht)).2
    linarith
  have hΓR_avoid : ∀ p ∈ ({w₁, w₂} : Set ℂ), ∀ t ∈ Icc (0 : ℝ) 4, ΓR t ≠ p := by
    rintro p (hp1 | hp2) t ht hteq
    · have := (hΓR_strip t ht).1; rw [hteq, hp1] at this; linarith
    · have := (hΓR_strip t ht).2; rw [hteq, hp2] at this; linarith
  have hΓL_avoid : ∀ p ∈ ({w₁, w₂} : Set ℂ), ∀ t ∈ Icc (0 : ℝ) 4, ΓL t ≠ p := by
    rintro p (hp1 | hp2) t ht hteq
    · rw [hp1] at hteq
      exact hη_avoid_ΓL 0 (left_mem_Icc.mpr zero_le_one) ⟨t, ht, by rw [η.extend_zero, hteq]⟩
    · rw [hp2] at hteq
      exact hη_avoid_ΓL 1 (right_mem_Icc.mpr zero_le_one) ⟨t, ht, by rw [η.extend_one, hteq]⟩
  have hw₁_open : w₁ ∈ Ioo z_bl.re z_tr.re ×ℂ Ioo z_bl.im z_tr.im := by
    have hz_bl_re : z_bl.re = -M := by dsimp [z_bl]; simp
    have hz_tr_re : z_tr.re = R + 1 := by dsimp [z_tr]; simp
    have hz_bl_im : z_bl.im = -y₀ := by dsimp [z_bl]; simp
    have hz_tr_im : z_tr.im = y₀ := by dsimp [z_tr]; simp
    rw [Complex.mem_reProdIm, mem_Ioo, mem_Ioo, hz_bl_re, hz_tr_re, hz_bl_im, hz_tr_im]
    have him := abs_le.mp (show |w₁.im| ≤ Real.pi / 4 from hsub hw₁)
    have hw₁_re := abs_lt.mp
      (by simpa [η.extend_zero] using hη_re_lt 0 (left_mem_Icc.mpr zero_le_one))
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hw₂_not_rect : w₂ ∉ Rectangle z_bl z_tr := fun h ↦ by
    have hz_bl_re : z_bl.re = -M := by dsimp [z_bl]; simp
    have hz_tr_re : z_tr.re = R + 1 := by dsimp [z_tr]; simp
    dsimp [Rectangle] at h
    have hre_le := (uIcc_of_le (by linarith : z_bl.re ≤ z_tr.re) ▸ h.1).2
    linarith
  have hrect_avoid : ∀ p ∈ ({w₁, w₂} : Set ℂ),
      p ∉ Complex.rectBoundary z_bl z_tr '' Icc 0 4 := by
    rw [Complex.image_rectBoundary]
    rintro p (hp1 | hp2) hfr
    · rw [hp1] at hfr
      have hmem : w₁ ∈ interior (Rectangle z_bl z_tr) := by
        rw [interior_rectangle (by dsimp [z_bl, z_tr]; simp; linarith)
          (by dsimp [z_bl, z_tr]; simp; linarith [hy₀_gt, Real.pi_pos])]
        exact hw₁_open
      exact disjoint_left.mp disjoint_interior_frontier hmem hfr
    · rw [hp2] at hfr
      exact hw₂_not_rect ((isClosed_rectangle z_bl z_tr).frontier_subset hfr)
  have hsum_wind : ∀ p ∈ ({w₁, w₂} : Set ℂ),
      TauCeti.Contour.windingNumber ΓL 0 4 p + TauCeti.Contour.windingNumber ΓR 0 4 p =
        TauCeti.Contour.windingNumber (Complex.rectBoundary z_bl z_tr) 0 4 p := fun p hp ↦ by
    let f : ℂ → ℂ := fun u ↦ (u - p)⁻¹
    have hf_cont : ContinuousOn f ({p}ᶜ : Set ℂ) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun _ hu ↦ sub_ne_zero.mpr hu
    have hrect_pC1 := Complex.isPiecewiseC1On_rectBoundary z_bl z_tr
    have h04 : (0 : ℝ) ≤ 4 := by norm_num
    have hΓL_int : IntervalIntegrable (fun t ↦ (ΓL t - p)⁻¹ * deriv ΓL t) volume 0 4 :=
      TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hΓL_pC1.continuousOn
        (fun t ht ↦ hΓL_avoid p hp t (uIcc_of_le h04 ▸ ht))
        hΓL_pC1.intervalIntegrable_deriv
    have hΓR_int : IntervalIntegrable (fun t ↦ (ΓR t - p)⁻¹ * deriv ΓR t) volume 0 4 :=
      TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hΓR_pC1.continuousOn
        (fun t ht ↦ hΓR_avoid p hp t (uIcc_of_le h04 ▸ ht))
        hΓR_pC1.intervalIntegrable_deriv
    have hrect_int : IntervalIntegrable
        (fun t ↦ (Complex.rectBoundary z_bl z_tr t - p)⁻¹ *
          deriv (Complex.rectBoundary z_bl z_tr) t)
        volume 0 4 :=
      TauCeti.Contour.intervalIntegrable_inv_sub_mul_deriv hrect_pC1.continuousOn
        (fun t ht h ↦ hrect_avoid p hp ⟨t, uIcc_of_le h04 ▸ ht, h⟩)
        hrect_pC1.intervalIntegrable_deriv
    rw [TauCeti.Contour.windingNumber_eq_integral_of_avoidance hΓL_pC1.continuousOn
        (fun t ht ↦ hΓL_avoid p hp t (uIcc_of_le h04 ▸ ht)) hΓL_int,
      TauCeti.Contour.windingNumber_eq_integral_of_avoidance hΓR_pC1.continuousOn
        (fun t ht ↦ hΓR_avoid p hp t (uIcc_of_le h04 ▸ ht)) hΓR_int,
      TauCeti.Contour.windingNumber_eq_integral_of_avoidance hrect_pC1.continuousOn
        (fun t ht h ↦ hrect_avoid p hp ⟨t, uIcc_of_le h04 ▸ ht, h⟩) hrect_int]
    have hrew : ∀ (σ : ℝ → ℂ), (fun t ↦ (σ t - p)⁻¹ * deriv σ t) =
        fun t ↦ deriv σ t • f (σ t) := fun σ ↦ funext fun t ↦ by
      rw [smul_eq_mul, mul_comm]
    rw [hrew ΓL, hrew ΓR, hrew (Complex.rectBoundary z_bl z_tr), ← mul_add]
    congr 1
    have hΓL_smul : IntervalIntegrable (fun t ↦ deriv ΓL t • f (ΓL t)) volume 0 4 := by
      simpa only [← hrew ΓL] using hΓL_int
    have hΓR_smul : IntervalIntegrable (fun t ↦ deriv ΓR t • f (ΓR t)) volume 0 4 := by
      simpa only [← hrew ΓR] using hΓR_int
    have split4 : ∀ (g : ℝ → ℂ), IntervalIntegrable g volume 0 4 →
        ∫ t in (0 : ℝ)..4, g t = (∫ t in (0 : ℝ)..1, g t) + (∫ t in (1 : ℝ)..2, g t) +
          (∫ t in (2 : ℝ)..3, g t) + (∫ t in (3 : ℝ)..4, g t) := fun g hg ↦ by
      have hi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 4 → IntervalIntegrable g volume a b :=
        fun a b ha hab hb ↦ hg.mono_set (by
          rw [uIcc_of_le hab, uIcc_of_le (by norm_num)]; exact Icc_subset_Icc ha hb)
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hi 0 1 le_rfl (by norm_num) (by norm_num)) (hi 1 4 (by norm_num) (by norm_num) le_rfl)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hi 1 2 (by norm_num) (by norm_num) (by norm_num))
        (hi 2 4 (by norm_num) (by norm_num) le_rfl)
      have h3 := intervalIntegral.integral_add_adjacent_intervals
        (hi 2 3 (by norm_num) (by norm_num) (by norm_num))
        (hi 3 4 (by norm_num) (by norm_num) le_rfl)
      rw [← h1, ← h2, ← h3]; ring
    have hderiv_lin : ∀ (a b d : ℝ) (u v : ℂ),
        ∫ t in a..b, deriv (fun s ↦ lin u v (s - d)) t • f (lin u v (t - d)) =
          ∫ t in (a - d)..(b - d), (v - u) • f (lin u v t) := fun a b d u v ↦ by
      have hd : ∀ t : ℝ, deriv (fun s ↦ lin u v (s - d)) t = v - u := fun t ↦ by
        have h := (((hasDerivAt_id t).sub_const d).ofReal_comp.mul_const (v - u)).const_add u
        simpa [lin] using h.deriv
      simp_rw [hd]
      exact intervalIntegral.integral_comp_sub_right (fun s ↦ (v - u) • f (lin u v s)) d
    have hL1 : ∫ t in (0 : ℝ)..1, deriv ΓL t • f (ΓL t) =
        ∫ x in (0 : ℝ)..(-M), f ((x : ℂ) + (y₀ : ℂ) * I) := by
      have hcon : EqOn ΓL (fun s ↦ lin vp z_tl (s - 0)) (uIoo 0 1) := fun t ht ↦ by
        rw [uIoo_of_le zero_le_one] at ht; simp [ΓL, ht.2.le]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon, hderiv_lin]
      simp only [sub_zero, smul_eq_mul]
      have hdif : z_tl - vp = ((-M - 0 : ℝ) : ℂ) := by dsimp [z_tl, vp]; simp
      have hbase : ∀ t : ℝ, lin vp z_tl t =
          (((0 : ℝ) + (y₀ : ℂ) * I) + (t : ℂ) * ((-M - 0 : ℝ) : ℂ)) := fun t ↦ by
        dsimp [lin, vp, z_tl]; push_cast; ring
      simp_rw [hdif, hbase]; exact windingNumber_piecewise_seg_horiz
    have hL2 : ∫ t in (1 : ℝ)..2, deriv ΓL t • f (ΓL t) =
        I * ∫ y in y₀..(-y₀), f ((-M : ℂ) + (y : ℂ) * I) := by
      have hcon : EqOn ΓL (fun s ↦ lin z_tl z_bl (s - 1)) (uIoo 1 2) := fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simp [ΓL, not_le.mpr ht.1, ht.2.le]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon, hderiv_lin,
        show (1 : ℝ) - 1 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num]
      simp only [smul_eq_mul]
      have hdif : z_bl - z_tl = (((-y₀ - y₀ : ℝ) : ℂ) * I) := by
        dsimp [z_bl, z_tl]; push_cast; ring
      have hbase : ∀ t : ℝ, lin z_tl z_bl t =
          ((((-M : ℝ) : ℂ) + (y₀ : ℂ) * I) + (t : ℂ) * (((-y₀ - y₀ : ℝ) : ℂ) * I)) := fun t ↦ by
        dsimp [lin, z_tl, z_bl]; push_cast; ring
      simp_rw [hdif, hbase]
      simpa only [Complex.ofReal_neg] using @windingNumber_piecewise_seg_vert f (-M) y₀ (-y₀)
    have hL3 : ∫ t in (2 : ℝ)..3, deriv ΓL t • f (ΓL t) =
        ∫ x in (-M)..0, f ((x : ℂ) + ((-y₀ : ℝ) : ℂ) * I) := by
      have hcon : EqOn ΓL (fun s ↦ lin z_bl vm (s - 2)) (uIoo 2 3) := fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simp [ΓL, not_le.mpr (by linarith [ht.1] : (1 : ℝ) < t), not_le.mpr ht.1, ht.2.le]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon, hderiv_lin,
        show (2 : ℝ) - 2 = 0 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num]
      simp only [smul_eq_mul]
      have hdif : vm - z_bl = ((0 - (-M) : ℝ) : ℂ) := by dsimp [vm, z_bl]; push_cast; ring
      have hbase : ∀ t : ℝ, lin z_bl vm t =
          ((((-M : ℝ) : ℂ) + ((-y₀ : ℝ) : ℂ) * I) + (t : ℂ) * ((0 - (-M) : ℝ) : ℂ)) := fun t ↦ by
        dsimp [lin, z_bl, vm]; push_cast; ring
      simp_rw [hdif, hbase]; exact windingNumber_piecewise_seg_horiz
    have hL4 : ∫ t in (3 : ℝ)..4, deriv ΓL t • f (ΓL t) =
        -(∫ t in (0 : ℝ)..1, deriv γ t • f (γ t)) := by
      have hcon : EqOn ΓL (fun s ↦ γ (4 - s)) (uIoo 3 4) := fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simp [ΓL, not_le.mpr (by linarith [ht.1] : (1 : ℝ) < t),
          not_le.mpr (by linarith [ht.1] : (2 : ℝ) < t), not_le.mpr ht.1]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon,
        TauCeti.Contour.intervalIntegral_deriv_smul_comp_const_sub,
        show (4 : ℝ) - 3 = 1 by norm_num, show (4 : ℝ) - 4 = 0 by norm_num,
        intervalIntegral.integral_symm 0 1]
    have hR1 : ∫ t in (0 : ℝ)..1, deriv ΓR t • f (ΓR t) =
        ∫ x in (0 : ℝ)..(R + 1), f ((x : ℂ) + ((-y₀ : ℝ) : ℂ) * I) := by
      have hcon : EqOn ΓR (fun s ↦ lin vm z_br (s - 0)) (uIoo 0 1) := fun t ht ↦ by
        rw [uIoo_of_le zero_le_one] at ht; simp [ΓR, ht.2.le]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon, hderiv_lin]
      simp only [sub_zero, smul_eq_mul]
      have hdif : z_br - vm = (((R + 1) - 0 : ℝ) : ℂ) := by dsimp [z_br, vm]; push_cast; ring
      have hbase : ∀ t : ℝ, lin vm z_br t =
          (((0 : ℝ) + ((-y₀ : ℝ) : ℂ) * I) + (t : ℂ) * (((R + 1) - 0 : ℝ) : ℂ)) := fun t ↦ by
        dsimp [lin, vm, z_br]; push_cast; ring
      simp_rw [hdif, hbase]; exact windingNumber_piecewise_seg_horiz
    have hR2 : ∫ t in (1 : ℝ)..2, deriv ΓR t • f (ΓR t) =
        I * ∫ y in (-y₀)..y₀, f (((R + 1 : ℝ) : ℂ) + (y : ℂ) * I) := by
      have hcon : EqOn ΓR (fun s ↦ lin z_br z_tr (s - 1)) (uIoo 1 2) := fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simp [ΓR, not_le.mpr ht.1, ht.2.le]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon, hderiv_lin,
        show (1 : ℝ) - 1 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num]
      simp only [smul_eq_mul]
      have hdif : z_tr - z_br = (((y₀ - (-y₀) : ℝ) : ℂ) * I) := by
        dsimp [z_tr, z_br]; push_cast; ring
      have hbase : ∀ t : ℝ, lin z_br z_tr t =
          ((((R + 1 : ℝ) : ℂ) + ((-y₀ : ℝ) : ℂ) * I) +
            (t : ℂ) * (((y₀ - (-y₀) : ℝ) : ℂ) * I)) := fun t ↦ by
        dsimp [lin, z_br, z_tr]; push_cast; ring
      simp_rw [hdif, hbase]; exact windingNumber_piecewise_seg_vert
    have hR3 : ∫ t in (2 : ℝ)..3, deriv ΓR t • f (ΓR t) =
        ∫ x in (R + 1)..0, f ((x : ℂ) + (y₀ : ℂ) * I) := by
      have hcon : EqOn ΓR (fun s ↦ lin z_tr vp (s - 2)) (uIoo 2 3) := fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simp [ΓR, not_le.mpr (by linarith [ht.1] : (1 : ℝ) < t), not_le.mpr ht.1, ht.2.le]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon, hderiv_lin,
        show (2 : ℝ) - 2 = 0 by norm_num, show (3 : ℝ) - 2 = 1 by norm_num]
      simp only [smul_eq_mul]
      have hdif : vp - z_tr = ((0 - (R + 1) : ℝ) : ℂ) := by dsimp [vp, z_tr]; push_cast; ring
      have hbase : ∀ t : ℝ, lin z_tr vp t =
          ((((R + 1 : ℝ) : ℂ) + (y₀ : ℂ) * I) + (t : ℂ) * ((0 - (R + 1) : ℝ) : ℂ)) := fun t ↦ by
        dsimp [lin, z_tr, vp]; push_cast; ring
      simp_rw [hdif, hbase]; exact windingNumber_piecewise_seg_horiz
    have hR4 : ∫ t in (3 : ℝ)..4, deriv ΓR t • f (ΓR t) =
        ∫ t in (0 : ℝ)..1, deriv γ t • f (γ t) := by
      have hcon : EqOn ΓR (fun s ↦ γ (s - 3)) (uIoo 3 4) := fun t ht ↦ by
        rw [uIoo_of_le (by norm_num)] at ht
        simp [ΓR, not_le.mpr (by linarith [ht.1] : (1 : ℝ) < t),
          not_le.mpr (by linarith [ht.1] : (2 : ℝ) < t), not_le.mpr ht.1]
      rw [TauCeti.Contour.intervalIntegral_deriv_smul_congr hcon]
      have hd : ∀ t : ℝ, deriv (fun s ↦ γ (s - 3)) t = deriv γ (t - 3) := fun t ↦ by
        have h := ((hγ_cd.differentiable (by simp) (t - 3)).hasDerivAt.scomp t
          ((hasDerivAt_id' t).sub_const 3)).deriv
        simpa [Function.comp_def] using h
      simp_rw [hd]
      have hic := intervalIntegral.integral_comp_sub_right
        (fun s ↦ deriv γ s • f (γ s)) 3 (a := 3) (b := 4)
      rw [sub_self, show (4 : ℝ) - 3 = 1 by norm_num] at hic
      exact hic
    have hhoriz_int : ∀ y : ℝ, |y| = y₀ →
        IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) volume (-M) 0 ∧
        IntervalIntegrable (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) volume 0 (R + 1) :=
      fun y hy ↦ by
        have havoid : ∀ x ∈ Icc (-M) (R + 1), (x : ℂ) + (y : ℂ) * I ≠ p := fun x hx hpeq ↦ by
          rcases hp with hp1 | hp2
          · rw [hp1] at hpeq
            have him := congrArg Complex.im hpeq
            simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
              add_zero, zero_add] at him
            have hw1 := abs_le.mp (show |w₁.im| ≤ Real.pi / 4 from hsub hw₁)
            rcases abs_eq (by linarith [hy₀_gt, Real.pi_pos] : 0 ≤ y₀) |>.mp hy with
              rfl | rfl <;> linarith
          · rw [hp2] at hpeq
            have hre := congrArg Complex.re hpeq
            simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero] at hre
            linarith [hx.2]
        have hcont : ContinuousOn (fun x : ℝ ↦ f ((x : ℂ) + (y : ℂ) * I)) (Icc (-M) (R + 1)) :=
          hf_cont.comp (by fun_prop) fun x hx ↦ havoid x hx
        refine ⟨(hcont.mono ?_).intervalIntegrable, (hcont.mono ?_).intervalIntegrable⟩
        · rw [uIcc_of_le (by linarith)]; exact fun x hx ↦ ⟨hx.1, hx.2.trans (by linarith)⟩
        · rw [uIcc_of_le (by linarith)]; exact fun x hx ↦ ⟨(by linarith : -M ≤ 0).trans hx.1, hx.2⟩
    obtain ⟨hbot1, hbot2⟩ :=
      hhoriz_int (-y₀) (by rw [abs_neg, abs_of_pos (by linarith [hy₀_gt, Real.pi_pos])])
    obtain ⟨htop1, htop2⟩ := hhoriz_int y₀ (abs_of_pos (by linarith [hy₀_gt, Real.pi_pos]))
    have hbot_add := intervalIntegral.integral_add_adjacent_intervals hbot1 hbot2
    have htop_add := intervalIntegral.integral_add_adjacent_intervals htop1 htop2
    have hrect_eval := Complex.integral_rectBoundary (z := z_bl) (w := z_tr)
      (hf_cont.mono fun u hu hmem ↦ by
        rw [← Complex.image_rectBoundary z_bl z_tr] at hu
        rw [mem_singleton_iff.mp hmem] at hu
        exact hrect_avoid p hp hu)
    have hz_bl_re : z_bl.re = -M := by dsimp [z_bl]; simp
    have hz_tr_re : z_tr.re = R + 1 := by dsimp [z_tr]; simp
    have hz_bl_im : z_bl.im = -y₀ := by dsimp [z_bl]; simp
    have hz_tr_im : z_tr.im = y₀ := by dsimp [z_tr]; simp
    rw [hz_bl_re, hz_tr_re, hz_bl_im, hz_tr_im] at hrect_eval
    rw [split4 _ hΓL_smul, split4 _ hΓR_smul, hL1, hL2, hL3, hL4, hR1, hR2, hR3, hR4, hrect_eval]
    have hsym_vert :
        I * (∫ y in y₀..(-y₀), f ((-M : ℂ) + (y : ℂ) * I)) =
          -(I • ∫ y in (-y₀)..y₀, f ((-M : ℂ) + (y : ℂ) * I)) := by
      rw [intervalIntegral.integral_symm (-y₀) y₀, smul_eq_mul, mul_neg]
    have hsym_top :
        (∫ x in (R + 1)..0, f ((x : ℂ) + (y₀ : ℂ) * I)) +
          (∫ x in (0 : ℝ)..(-M), f ((x : ℂ) + (y₀ : ℂ) * I)) =
          -(∫ x in (-M)..(R + 1), f ((x : ℂ) + (y₀ : ℂ) * I)) := by
      rw [intervalIntegral.integral_symm 0 (R + 1), intervalIntegral.integral_symm (-M) 0,
        ← htop_add]
      ring
    simp only [Complex.ofReal_neg, neg_mul, smul_eq_mul] at hbot_add hsym_vert hrect_eval ⊢
    linear_combination hbot_add + hsym_top + hsym_vert
  have hw1_sum := hsum_wind w₁ (Or.inl rfl)
  have hw2_sum := hsum_wind w₂ (Or.inr rfl)
  rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one hw₁_open, hΓR_w₁, add_zero] at hw1_sum
  rw [TauCeti.Contour.windingNumber_rectBoundary_eq_zero hw₂_not_rect, hΓR_w₂, add_zero] at hw2_sum
  rw [hwind_eq, hw2_sum] at hw1_sum
  exact zero_ne_one hw1_sum

/-- **Carathéodory disk geometry for `Complex.tanhHalf '' Ω`**: any Koenigs domain
`Ω ⊆ {|Im w| ≤ π / 4}` with `interior (closure Ω) = Ω` and `HasAtMostTwoComplComponents (closure Ω)`
maps conformally via `Complex.tanhHalf` to a simply connected Carathéodory subdomain
`D ⊆ ball 0 1` with `closure D ⊆ ball 0 1 ∪ {1, -1}`, `interior (closure D) = D`,
`IsConnected (closure D)ᶜ`, and `TauCeti.filledHull (closure D) = closure D`. -/
theorem caratheodory_tanhHalf_domain_properties {Ω : Set ℂ} (hΩ : IsKoenigsDomain Ω)
    (hsub : Ω ⊆ {w : ℂ | |w.im| ≤ Real.pi / 4})
    (hint : interior (closure Ω) = Ω)
    (hcomp : HasAtMostTwoComplComponents (closure Ω)) :
    let D : Set ℂ := tanhHalf '' Ω
    IsOpen D ∧ D.Nonempty ∧ IsSimplyConnected D ∧ D ⊆ ball (0 : ℂ) 1 ∧
      closure D ⊆ ball (0 : ℂ) 1 ∪ {1, -1} ∧
      interior (closure D) = D ∧ IsConnected (closure D)ᶜ ∧
      TauCeti.filledHull (closure D) = closure D := by
  intro D
  obtain ⟨hΩ_open, hΩ_ne, hΩ_sc, _, hΩ_star⟩ := isKoenigsDomain_iff.mp hΩ
  obtain ⟨w₀, hw₀⟩ := hΩ_ne
  obtain ⟨htanh_bij, hmaps_art, _, hleft_t, hright_t⟩ := bijOn_tanhHalf_canonStrip
  have hS₀_open : IsOpen {w : ℂ | |w.im| < Real.pi / 2} :=
    isOpen_lt (continuous_abs.comp Complex.continuous_im) continuous_const
  have hΩ_sub_S₀ : Ω ⊆ {w : ℂ | |w.im| < Real.pi / 2} := fun w hw ↦
    (show |w.im| ≤ Real.pi / 4 from hsub hw).trans_lt (by linarith [Real.pi_pos])
  have hclΩ_sub : closure Ω ⊆ {w : ℂ | |w.im| ≤ Real.pi / 4} :=
    closure_minimal hsub (isClosed_le (continuous_abs.comp Complex.continuous_im) continuous_const)
  have htanh_diff_S₀ : DifferentiableOn ℂ tanhHalf {w : ℂ | |w.im| < Real.pi / 2} :=
    differentiableOn_tanhHalf_wide.mono fun w (hw : |w.im| < Real.pi / 2) ↦
      hw.trans (by linarith [Real.pi_pos])
  have hD_open : IsOpen D :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn hΩ_open
      (htanh_diff_S₀.mono hΩ_sub_S₀) (htanh_bij.injOn.mono hΩ_sub_S₀)
  have hD_ne : D.Nonempty := ⟨tanhHalf w₀, w₀, hw₀, rfl⟩
  have hD_sc : IsSimplyConnected D :=
    TauCeti.isSimplyConnected_image_of_differentiableOn_of_injOn hΩ_open hΩ_sc
      (htanh_diff_S₀.mono hΩ_sub_S₀) (htanh_bij.injOn.mono hΩ_sub_S₀)
  have hD_sub : D ⊆ ball (0 : ℂ) 1 := by
    rintro _ ⟨w, hw, rfl⟩; exact htanh_bij.mapsTo (hΩ_sub_S₀ hw)
  have hD_cl_closedBall : closure D ⊆ closedBall (0 : ℂ) 1 :=
    closure_minimal (hD_sub.trans ball_subset_closedBall) isClosed_closedBall
  have hart_img : artanhLog '' D = Ω := by
    ext w
    refine ⟨?_, fun hw ↦ ⟨tanhHalf w, ⟨w, hw, rfl⟩, hleft_t (hΩ_sub_S₀ hw)⟩⟩
    rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
    rwa [hleft_t (hΩ_sub_S₀ hu)]
  have hD_cl_sub : closure D ⊆ ball (0 : ℂ) 1 ∪ {1, -1} := by
    intro ζ hζ
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp (hD_cl_closedBall hζ)) with hlt | hnorm
    · exact Or.inl (mem_ball_zero_iff.mpr hlt)
    · right
      by_contra hnot
      simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
      obtain ⟨hcont, him⟩ := abs_im_artanhLog_of_sphere_sdiff hnorm hnot.1 hnot.2
      have hmem_cl : artanhLog ζ ∈ closure Ω := by
        rw [_root_.mem_closure_iff]
        intro U hU hmemU
        obtain ⟨V, hV_sub, hV_open, hzV⟩ :=
          _root_.mem_nhds_iff.mp (hcont.preimage_mem_nhds (hU.mem_nhds hmemU))
        obtain ⟨z, hzV, hzD⟩ := _root_.mem_closure_iff.mp hζ V hV_open hzV
        exact ⟨artanhLog z, hV_sub hzV, hart_img ▸ mem_image_of_mem artanhLog hzD⟩
      have hle := hclΩ_sub hmem_cl
      change |(artanhLog ζ).im| ≤ Real.pi / 4 at hle
      linarith [Real.pi_pos]
  have hmem_cl_of_cont : ∀ z ∈ closure D, ContinuousAt artanhLog z → artanhLog z ∈ closure Ω :=
    fun z hz hcont ↦ by
      rw [_root_.mem_closure_iff]
      intro U hU hmemU
      have hnhds : artanhLog ⁻¹' U ∈ 𝓝 z := hcont.preimage_mem_nhds (hU.mem_nhds hmemU)
      obtain ⟨V, hV_sub, hV_open, hzV⟩ := _root_.mem_nhds_iff.mp hnhds
      obtain ⟨y, hyV, hyD⟩ := _root_.mem_closure_iff.mp hz V hV_open hzV
      exact ⟨artanhLog y, hV_sub hyV, hart_img ▸ mem_image_of_mem artanhLog hyD⟩
  have hball_cl_iff : ∀ z ∈ ball (0 : ℂ) 1, z ∈ closure D ↔ artanhLog z ∈ closure Ω :=
    fun z hz ↦ by
      refine ⟨fun hcl ↦ hmem_cl_of_cont z hcl (continuousAt_artanhLog_of_ball hz), fun hcl ↦ ?_⟩
      rw [_root_.mem_closure_iff]
      intro U hU hzU
      have hcont_t : ContinuousAt tanhHalf (artanhLog z) :=
        htanh_diff_S₀.continuousOn.continuousAt (hS₀_open.mem_nhds (hmaps_art hz))
      have hnhds : tanhHalf ⁻¹' U ∈ 𝓝 (artanhLog z) :=
        hcont_t.preimage_mem_nhds (hU.mem_nhds (by simpa [hright_t hz] using hzU))
      obtain ⟨V, hV_sub, hV_open, hwV⟩ := _root_.mem_nhds_iff.mp hnhds
      obtain ⟨w, hwV, hwΩ⟩ := _root_.mem_closure_iff.mp hcl V hV_open hwV
      exact ⟨tanhHalf w, hV_sub hwV, w, hwΩ, rfl⟩
  have hD_int : interior (closure D) = D := by
    refine Subset.antisymm (fun z hz ↦ ?_) (interior_maximal subset_closure hD_open)
    have hz_ball : z ∈ ball (0 : ℂ) 1 :=
      (interior_mono hD_cl_closedBall |>.trans_eq (interior_closedBall 0 one_ne_zero)) hz
    obtain ⟨U, hU_sub, hU_open, hzU⟩ := mem_interior.mp hz
    let U' : Set ℂ := U ∩ ball (0 : ℂ) 1
    have hU'_open : IsOpen U' := hU_open.inter isOpen_ball
    let V : Set ℂ := {w : ℂ | |w.im| < Real.pi / 2} ∩ tanhHalf ⁻¹' U'
    have hV_open : IsOpen V := by
      rw [isOpen_iff_mem_nhds]
      intro w hw
      have hct : ContinuousAt tanhHalf w :=
        htanh_diff_S₀.continuousOn.continuousAt (hS₀_open.mem_nhds hw.1)
      exact Filter.inter_mem (hS₀_open.mem_nhds hw.1)
        (hct.preimage_mem_nhds (hU'_open.mem_nhds hw.2))
    have hV_sub : V ⊆ closure Ω := fun w hw ↦ by
      have htw_ball : tanhHalf w ∈ ball (0 : ℂ) 1 := htanh_bij.mapsTo hw.1
      have htw_cl : tanhHalf w ∈ closure D := hU_sub hw.2.1
      have h := (hball_cl_iff (tanhHalf w) htw_ball).mp htw_cl
      rwa [hleft_t hw.1] at h
    have hw_V : artanhLog z ∈ V := by
      refine ⟨hmaps_art hz_ball, ?_⟩
      change tanhHalf (artanhLog z) ∈ U ∩ ball (0 : ℂ) 1
      rw [hright_t hz_ball]; exact ⟨hzU, hz_ball⟩
    have hw_Ω : artanhLog z ∈ Ω := hint ▸ mem_interior.mpr ⟨V, hV_sub, hV_open, hw_V⟩
    exact ⟨artanhLog z, hw_Ω, hright_t hz_ball⟩
  have h2_mem : (2 : ℂ) ∈ (closure D)ᶜ := fun h ↦ by
    have hnorm := mem_closedBall_zero_iff.mp (hD_cl_closedBall h)
    norm_num at hnorm
  have hvert_exit : ∀ {u₀ : ℂ} {sgn : ℝ}, |u₀.im| < Real.pi / 2 → (sgn = 1 ∨ sgn = -1) →
      (∀ t ∈ Ico (0 : ℝ) 1,
        (u₀.re : ℂ) + (((1 - t) * u₀.im + t * (sgn * (Real.pi / 2)) : ℝ) : ℂ) * I ∈
          (closure Ω)ᶜ) →
      JoinedIn (closure D)ᶜ (tanhHalf u₀) 2 := by
    intro u₀ sgn hu₀ hsgn hseg
    let seg : ℝ → ℂ := fun t ↦
      (u₀.re : ℂ) + (((1 - t) * u₀.im + t * (sgn * (Real.pi / 2)) : ℝ) : ℂ) * I
    have hseg_maps : MapsTo seg (Icc 0 1) {w : ℂ | |w.im| ≤ Real.pi / 2} := fun t ht ↦ by
      change |(seg t).im| ≤ Real.pi / 2
      have him : (seg t).im = (1 - t) * u₀.im + t * (sgn * (Real.pi / 2)) := by simp [seg]
      rw [him]
      have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have h1 : |sgn * (Real.pi / 2)| = Real.pi / 2 := by
        rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity)]
      calc |(1 - t) * u₀.im + t * (sgn * (Real.pi / 2))|
          ≤ |(1 - t) * u₀.im| + |t * (sgn * (Real.pi / 2))| := abs_add_le _ _
        _ = (1 - t) * |u₀.im| + t * (Real.pi / 2) := by
            rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [ht.2]),
              abs_of_nonneg ht.1, h1]
        _ ≤ (1 - t) * (Real.pi / 2) + t * (Real.pi / 2) := by
            gcongr; linarith [ht.2]
        _ = Real.pi / 2 := by ring
    have hcont : ContinuousOn (fun t : ℝ ↦ tanhHalf (seg t)) (Icc 0 1) :=
      continuousOn_tanhHalf_canonStrip_closure.comp (by dsimp [seg]; fun_prop) hseg_maps
    have hseg_0 : seg 0 = u₀ := by simp [seg]
    have hseg_1 : seg 1 = (u₀.re : ℂ) + (sgn * (Real.pi / 2) : ℝ) * I := by
      dsimp [seg]; simp
    obtain ⟨hn1, hne1, hnen1⟩ := norm_tanhHalf_boundary_eq_one (x := u₀.re) hsgn
    rw [← hseg_1] at hn1 hne1 hnen1
    have hend_compl : tanhHalf (seg 1) ∈ (closure D)ᶜ := fun hcl ↦ by
      rcases hD_cl_sub hcl with hball | (h1 | hn1')
      · rw [mem_ball_zero_iff, hn1] at hball; exact lt_irrefl 1 hball
      · exact hne1 h1
      · exact hnen1 hn1'
    have hp1 : JoinedIn (closure D)ᶜ (tanhHalf u₀) (tanhHalf (seg 1)) := by
      refine ⟨⟨⟨fun t ↦ tanhHalf (seg t),
        hcont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
        by simp [hseg_0], rfl⟩, fun t ↦ ?_⟩
      rcases eq_or_lt_of_le t.2.2 with ht1 | ht1
      · simpa [← ht1] using hend_compl
      · have hseg_im_lt : |(seg t).im| < Real.pi / 2 := by
          have him : (seg t).im = (1 - (t : ℝ)) * u₀.im + (t : ℝ) * (sgn * (Real.pi / 2)) := by
            simp [seg]
          rw [him]
          have hsgn_abs : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
          have h1 : |sgn * (Real.pi / 2)| = Real.pi / 2 := by
            rw [abs_mul, hsgn_abs, one_mul, abs_of_pos (by positivity)]
          calc |(1 - (t : ℝ)) * u₀.im + (t : ℝ) * (sgn * (Real.pi / 2))|
              ≤ |(1 - (t : ℝ)) * u₀.im| + |(t : ℝ) * (sgn * (Real.pi / 2))| := abs_add_le _ _
            _ = (1 - (t : ℝ)) * |u₀.im| + (t : ℝ) * (Real.pi / 2) := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [t.2.2]),
                  abs_of_nonneg t.2.1, h1]
            _ < (1 - (t : ℝ)) * (Real.pi / 2) + (t : ℝ) * (Real.pi / 2) := by
                nlinarith [t.2.1]
            _ = Real.pi / 2 := by ring
        have htb : tanhHalf (seg t) ∈ ball (0 : ℂ) 1 := htanh_bij.mapsTo hseg_im_lt
        have hcomp_t : seg t ∈ (closure Ω)ᶜ := hseg t ⟨t.2.1, ht1⟩
        intro hcl
        have hmem_ω := (hball_cl_iff _ htb).mp hcl
        rw [hleft_t hseg_im_lt] at hmem_ω
        exact hcomp_t hmem_ω
    exact hp1.trans (joinedIn_compl_two_of_norm_eq_one hD_cl_closedBall hend_compl hn1)
  have hD_compl_conn : IsConnected (closure D)ᶜ := by
    have hjoin_all : ∀ z ∈ (closure D)ᶜ, JoinedIn (closure D)ᶜ z 2 := fun z hz ↦ by
      rcases lt_trichotomy ‖z‖ 1 with hlt | heq | hgt
      · have hz_ball : z ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
        set w := artanhLog z
        have hw_S₀ : |w.im| < Real.pi / 2 := hmaps_art hz_ball
        have hw_compl : w ∈ (closure Ω)ᶜ := fun h ↦ hz ((hball_cl_iff z hz_ball).mpr h)
        have hzw : tanhHalf w = z := hright_t hz_ball
        rw [← hzw]
        set y₀ : ℝ := 3 * Real.pi / 8
        let vp : ℂ := (y₀ : ℂ) * I
        let vm : ℂ := -(y₀ : ℂ) * I
        have hy₀_gt : Real.pi / 4 < y₀ := by dsimp [y₀]; linarith [Real.pi_pos]
        have hvp_compl : vp ∈ (closure Ω)ᶜ := fun h ↦ by
          have := hclΩ_sub h; simp [vp, abs_of_pos (by positivity : 0 < y₀)] at this; linarith
        have hvm_compl : vm ∈ (closure Ω)ᶜ := fun h ↦ by
          have := hclΩ_sub h
          simp [vm, abs_neg, abs_of_pos (by positivity : 0 < y₀)] at this
          linarith
        by_cases hsplit : vp ∈ connectedComponentIn (closure Ω)ᶜ vm
        · obtain ⟨R, _, hR⟩ := disjoint_left_ray_of_compl_closure_connected hΩ hsub hsplit
          have hcl_re : ∀ u ∈ closure Ω, -R ≤ u.re := fun u hu ↦
            closure_minimal (fun v hv ↦ hR v hv)
              (isClosed_le continuous_const Complex.continuous_re) hu
          set x' : ℝ := min w.re (-R - 1)
          set w' : ℂ := (x' : ℂ) + (w.im : ℂ) * I
          have hw_to_w' : JoinedIn (closure D)ᶜ (tanhHalf w) (tanhHalf w') := by
            let shift : ℝ → ℂ := fun t ↦ w - ((t * (w.re - x') : ℝ) : ℂ)
            have hshift_maps : ∀ t ∈ Icc (0 : ℝ) 1,
                shift t ∈ {u : ℂ | |u.im| < Real.pi / 2} ∩ (closure Ω)ᶜ := fun t ht ↦ by
              have hnonneg : 0 ≤ t * (w.re - x') :=
                mul_nonneg ht.1 (sub_nonneg.mpr (min_le_left _ _))
              refine ⟨?_, compl_closure_sub_nonneg_mem hΩ_star hw_compl hnonneg⟩
              simpa [shift] using hw_S₀
            have hcont : ContinuousOn (fun t : ℝ ↦ tanhHalf (shift t)) (Icc 0 1) :=
              (htanh_diff_S₀.continuousOn.mono Subset.rfl).comp (by dsimp [shift]; fun_prop)
                fun t ht ↦ (hshift_maps t ht).1
            have hs0 : shift 0 = w := by dsimp [shift]; simp
            have hs1 : shift 1 = w' := by
              dsimp [shift, w']; apply Complex.ext <;> simp
            refine ⟨⟨⟨fun t ↦ tanhHalf (shift t),
              hcont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
              by simp [hs0], by simp [hs1]⟩, fun t ↦ ?_⟩
            have hst := hshift_maps t t.2
            have htb : tanhHalf (shift t) ∈ ball (0 : ℂ) 1 := htanh_bij.mapsTo hst.1
            intro hcl
            have hmem_ω := (hball_cl_iff _ htb).mp hcl
            rw [hleft_t hst.1] at hmem_ω
            exact hst.2 hmem_ω
          have hw'_vert : JoinedIn (closure D)ᶜ (tanhHalf w') 2 := by
            refine hvert_exit (by simpa [w'] using hw_S₀) (Or.inl rfl) fun t _ hmem ↦ ?_
            have := hcl_re _ hmem
            simp only [w', add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
              sub_self, add_zero] at this
            linarith [min_le_right w.re (-R - 1)]
          exact hw_to_w'.trans hw'_vert
        · have hv_mem : ∃ v ∈ ({vp, vm} : Set ℂ),
              v ∈ connectedComponentIn (closure Ω)ᶜ w := by
            rcases hcomp with hemp | ⟨C₁, C₂, hC₁, hC₂, hU⟩
            · exfalso; have : vp ∈ (∅ : Set ℂ) := hemp ▸ hvp_compl; exact this
            · have hw_u : w ∈ C₁ ∪ C₂ := hU ▸ hw_compl
              have hvp_u : vp ∈ C₁ ∪ C₂ := hU ▸ hvp_compl
              have hvm_u : vm ∈ C₁ ∪ C₂ := hU ▸ hvm_compl
              have hC₁_sub : C₁ ⊆ (closure Ω)ᶜ := hU ▸ subset_union_left
              have hC₂_sub : C₂ ⊆ (closure Ω)ᶜ := hU ▸ subset_union_right
              rcases hw_u with hw1 | hw2
              · by_cases hvp1 : vp ∈ C₁
                · exact ⟨vp, Or.inl rfl,
                    hC₁.isPreconnected.subset_connectedComponentIn hw1 hC₁_sub hvp1⟩
                · by_cases hvm1 : vm ∈ C₁
                  · exact ⟨vm, Or.inr rfl,
                      hC₁.isPreconnected.subset_connectedComponentIn hw1 hC₁_sub hvm1⟩
                  · have hvp2 : vp ∈ C₂ := hvp_u.resolve_left hvp1
                    have hvm2 : vm ∈ C₂ := hvm_u.resolve_left hvm1
                    exact absurd (hC₂.isPreconnected.subset_connectedComponentIn hvm2 hC₂_sub hvp2)
                      hsplit
              · by_cases hvp2 : vp ∈ C₂
                · exact ⟨vp, Or.inl rfl,
                    hC₂.isPreconnected.subset_connectedComponentIn hw2 hC₂_sub hvp2⟩
                · by_cases hvm2 : vm ∈ C₂
                  · exact ⟨vm, Or.inr rfl,
                      hC₂.isPreconnected.subset_connectedComponentIn hw2 hC₂_sub hvm2⟩
                  · have hvp1 : vp ∈ C₁ := hvp_u.resolve_right hvp2
                    have hvm1 : vm ∈ C₁ := hvm_u.resolve_right hvm2
                    exact absurd (hC₁.isPreconnected.subset_connectedComponentIn hvm1 hC₁_sub hvp1)
                      hsplit
          have hvert_y0 : ∀ {u : ℂ}, |u.im| < Real.pi / 2 → y₀ ≤ |u.im| →
              JoinedIn (closure D)ᶜ (tanhHalf u) 2 := fun {u} hu_S₀ hu_ge ↦ by
            by_cases him_nn : 0 ≤ u.im
            · refine hvert_exit hu_S₀ (Or.inl rfl) fun t ht hmem ↦ ?_
              have hle := abs_le.mp (show |((u.re : ℂ) +
                (((1 - t) * u.im + t * (1 * (Real.pi / 2)) : ℝ) : ℂ) * I).im| ≤ Real.pi / 4
                from hclΩ_sub hmem)
              have hu_ge' : y₀ ≤ u.im := by rwa [abs_of_nonneg him_nn] at hu_ge
              simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                add_zero, zero_add] at hle
              nlinarith [ht.1, ht.2, hy₀_gt]
            · refine hvert_exit hu_S₀ (Or.inr rfl) fun t ht hmem ↦ ?_
              have hle := abs_le.mp (show |((u.re : ℂ) +
                (((1 - t) * u.im + t * (-1 * (Real.pi / 2)) : ℝ) : ℂ) * I).im| ≤ Real.pi / 4
                from hclΩ_sub hmem)
              have hu_le' : u.im ≤ -y₀ := by
                rw [abs_of_neg (not_le.mp him_nn)] at hu_ge; linarith
              simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
                add_zero, zero_add] at hle
              nlinarith [ht.1, ht.2, hy₀_gt]
          by_cases hw_ge : y₀ ≤ |w.im|
          · exact hvert_y0 hw_S₀ hw_ge
          · have hw_lt : |w.im| < y₀ := not_le.mp hw_ge
            obtain ⟨v, hv_set, hv_comp⟩ := hv_mem
            have hv_im_eq : |v.im| = y₀ := by
              rcases hv_set with rfl | rfl <;>
                simp [vp, vm, abs_of_pos (by positivity : 0 < y₀)]
            obtain ⟨p, hp⟩ :=
              isClosed_closure.isOpen_compl.joinedIn_of_mem_connectedComponentIn hv_comp
            let S_hit : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | y₀ ≤ |(p.extend t).im|}
            have hS_closed : IsClosed S_hit :=
              isClosed_Icc.inter (isClosed_le continuous_const
                (Complex.continuous_im.comp p.continuous_extend).abs)
            have hS_bdd : BddBelow S_hit := ⟨0, fun _ h ↦ h.1.1⟩
            have h1_mem : (1 : ℝ) ∈ S_hit := ⟨right_mem_Icc.mpr zero_le_one, by
              simp [hv_im_eq]⟩
            set T : ℝ := sInf S_hit
            have hT_mem : T ∈ S_hit := hS_closed.csInf_mem ⟨1, h1_mem⟩ hS_bdd
            have hT_pos : 0 < T := by
              refine lt_of_le_of_ne hT_mem.1.1 fun h0 ↦ ?_
              have hp0 := hT_mem.2
              rw [← h0, p.extend_zero] at hp0
              linarith
            have hT_le : |(p.extend T).im| ≤ y₀ := by
              by_contra hgt; push Not at hgt
              obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp
                (Complex.continuous_im.comp p.continuous_extend).abs T (|(p.extend T).im| - y₀)
                (sub_pos.mpr hgt)
              set t : ℝ := max (T / 2) (T - δ / 2)
              have ht_lt : t < T := max_lt (by linarith) (by linarith)
              have ht_mem : t ∈ S_hit := by
                refine ⟨⟨le_trans (by positivity) (le_max_left _ _), ht_lt.le.trans hT_mem.1.2⟩,
                  ?_⟩
                have hdist : dist t T < δ := by
                  rw [Real.dist_eq, abs_of_neg (by linarith)]
                  linarith [le_max_right (T / 2) (T - δ / 2)]
                have hval := (abs_lt.mp (by simpa [Real.dist_eq] using hδ t hdist)).1
                linarith
              exact not_lt_of_ge (csInf_le hS_bdd ht_mem) ht_lt
            have hT_im_eq : |(p.extend T).im| = y₀ := le_antisymm hT_le hT_mem.2
            have hp_maps : ∀ t ∈ Icc (0 : ℝ) 1,
                p.extend (t * T) ∈ {u : ℂ | |u.im| < Real.pi / 2} ∩ (closure Ω)ᶜ := fun t ht ↦ by
              have htT : t * T ∈ Icc (0 : ℝ) 1 :=
                ⟨mul_nonneg ht.1 hT_pos.le, (mul_le_of_le_one_left hT_pos.le ht.2).trans hT_mem.1.2⟩
              have him_le : |(p.extend (t * T)).im| ≤ y₀ := by
                rcases eq_or_lt_of_le (mul_le_of_le_one_left hT_pos.le ht.2) with h_eq | h_lt
                · rw [h_eq, hT_im_eq]
                · by_contra hnot; push Not at hnot
                  exact not_lt_of_ge (csInf_le hS_bdd ⟨htT, hnot.le⟩) h_lt
              refine ⟨him_le.trans_lt (by dsimp [y₀]; linarith [Real.pi_pos]), ?_⟩
              have hmem_p : p ⟨t * T, htT⟩ ∈ (closure Ω)ᶜ :=
                connectedComponentIn_subset _ _ (hp ⟨t * T, htT⟩)
              simpa [p.extend_apply htT] using hmem_p
            have hcont : ContinuousOn (fun t : ℝ ↦ tanhHalf (p.extend (t * T))) (Icc 0 1) :=
              (htanh_diff_S₀.continuousOn.mono Subset.rfl).comp
                (p.continuous_extend.comp (continuous_id.mul continuous_const) |>.continuousOn)
                fun t ht ↦ (hp_maps t ht).1
            have hw_to_pT : JoinedIn (closure D)ᶜ (tanhHalf w) (tanhHalf (p.extend T)) := by
              refine ⟨⟨⟨fun t ↦ tanhHalf (p.extend ((t : ℝ) * T)),
                hcont.comp_continuous continuous_subtype_val fun t ↦ t.2⟩,
                by simp [p.extend_zero], by simp⟩, fun t ↦ ?_⟩
              have hpt := hp_maps t t.2
              have htb : tanhHalf (p.extend ((t : ℝ) * T)) ∈ ball (0 : ℂ) 1 :=
                htanh_bij.mapsTo hpt.1
              intro hcl
              have hmem_ω := (hball_cl_iff _ htb).mp hcl
              rw [hleft_t hpt.1] at hmem_ω
              exact hpt.2 hmem_ω
            exact hw_to_pT.trans (hvert_y0 (by rw [hT_im_eq]; dsimp [y₀]; linarith [Real.pi_pos])
              hT_im_eq.ge)
      · exact joinedIn_compl_two_of_norm_eq_one hD_cl_closedBall hz heq
      · exact joinedIn_compl_closedBall_sphere_two hD_cl_closedBall hgt
    have hpc : IsPathConnected (closure D)ᶜ :=
      ⟨2, h2_mem, fun {y} hy ↦ (hjoin_all y hy).symm⟩
    exact hpc.isConnected
  have hD_filled : TauCeti.filledHull (closure D) = closure D := by
    refine TauCeti.filledHull_eq_self hD_compl_conn.isPreconnected fun hbdd ↦ ?_
    obtain ⟨r, hr⟩ := hbdd.subset_closedBall 0
    set z : ℂ := ((max r 1 + 1 : ℝ) : ℂ)
    have hz_compl : z ∈ (closure D)ᶜ := fun hcl ↦ by
      have h1 := mem_closedBall_zero_iff.mp (hD_cl_closedBall hcl)
      have h2 : 1 < ‖z‖ := by
        simp only [z, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ max r 1 + 1)]
        linarith [le_max_right r 1]
      linarith
    have hz_ball := mem_closedBall_zero_iff.mp (hr hz_compl)
    simp only [z, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ max r 1 + 1)] at hz_ball
    linarith [le_max_left r 1]
  exact ⟨hD_open, hD_ne, hD_sc, hD_sub, hD_cl_sub, hD_int, hD_compl_conn, hD_filled⟩

end CaratheodoryTopology

end Complex
