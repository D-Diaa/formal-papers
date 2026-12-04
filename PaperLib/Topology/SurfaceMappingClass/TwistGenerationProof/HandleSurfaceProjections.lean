module

public import PaperLib.Topology.SurfaceMappingClass.TwistGenerationProof.HandleSurfaceCurves
public import TauCeti.Topology.Circle.Degree

import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import TauCeti.Topology.Compactification.OnePoint.Nhds

/-!
# Meridian Circle Projections, Essentiality, and Isotopy Separation on `HandleSurface g`

Constructs the meridian circle projections `handleMeridianProj g j` (`σ_j`) via a cut-off
Apollonian Möbius map, and proves essentiality and ambient-isotopy separation of all canonical
seam and dual curves via `Circle.degree`.

## Main declarations

- `TopologicalSpace.handleMeridianProj`, `TopologicalSpace.degree_handleMeridianProj_comp_seamLoop`
- `TopologicalSpace.isEssentialSimpleClosedCurve_handleSeamCurve`,
  `TopologicalSpace.isEssentialSimpleClosedCurve_handleLongitudeCurve`
- `TopologicalSpace.not_isAmbientlyIsotopicSet_handleSeam_ne`,
  `TopologicalSpace.not_isAmbientlyIsotopicSet_handleSeam_handleLongitude_ne`,
  `TopologicalSpace.not_disjoint_handleSeam_of_isAmbientlyIsotopicSet_handleLongitude`
-/

public section

noncomputable section

open Complex Filter Metric Set Topology
open scoped unitInterval

namespace TopologicalSpace

section MeridianAndEssentiality

private def apollA : ℝ := Real.sqrt 15 / 2

private lemma apollA_sq : apollA ^ 2 = 15 / 4 := by
  unfold apollA; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num

private lemma apollA_bounds : (3 / 2 : ℝ) < apollA ∧ apollA < 2 := by
  unfold apollA
  have h3 : (3 : ℝ) < Real.sqrt 15 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h4 : Real.sqrt 15 < 4 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  constructor <;> linarith

/-- Cut-off Apollonian map `V_j(z) ∈ ℂ \ {0}` on `handleDomain g`: equals `(w - a) / (w + a)`
for `‖w‖ ≤ 3` (where `w = z - (8j + 2)`), interpolates linearly to `1` on `3 ≤ ‖w‖ ≤ 7 / 2`,
and equals `1` for `‖w‖ ≥ 7 / 2` and at `∞`. -/
private def merVec (j : ℕ) (p : OnePoint ℂ) : ℂ :=
  OnePoint.elim p 1 fun z ↦
    let w : ℂ := z - ((4 * ((2 * j : ℕ) : ℝ) + 2 : ℝ) : ℂ)
    let t : ℝ := max 0 (min 1 (2 * (‖w‖ - 3)))
    (((1 - t : ℝ) : ℂ) * ((w - (apollA : ℂ)) / (w + (apollA : ℂ))) + ((t : ℝ) : ℂ))

private lemma merVec_denom_ne_zero {g : ℕ} (j : Fin g) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∈ handleDomain g) :
    z - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) + (apollA : ℂ) ≠ 0 := by
  intro h0
  have hdom := (coe_mem_handleDomain_iff g z).mp hz ⟨2 * j.1, by omega⟩
  have hzeq : z - (4 * ((2 * j.1 : ℕ) : ℝ) : ℂ) = ((2 - apollA : ℝ) : ℂ) := by
    have h1 : z = ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 - apollA : ℝ) : ℂ) := by
      push_cast at h0 ⊢; linear_combination h0
    rw [h1]; push_cast; ring
  rw [hzeq, Complex.norm_real, Real.norm_of_nonneg (by linarith [apollA_bounds.2])] at hdom
  linarith [apollA_bounds.1]

private lemma merVec_numer_ne_zero {g : ℕ} (j : Fin g) {z : ℂ}
    (hz : (z : OnePoint ℂ) ∈ handleDomain g) :
    z - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) - (apollA : ℂ) ≠ 0 := by
  intro h0
  have hdom := (coe_mem_handleDomain_iff g z).mp hz ⟨2 * j.1 + 1, by omega⟩
  have hzeq : z - (4 * ((2 * j.1 + 1 : ℕ) : ℝ) : ℂ) = ((apollA - 2 : ℝ) : ℂ) := by
    have h1 : z = ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 + apollA : ℝ) : ℂ) := by
      push_cast at h0 ⊢; linear_combination h0
    rw [h1]; push_cast; ring
  rw [hzeq, Complex.norm_real, Real.norm_of_nonpos (by linarith [apollA_bounds.2])] at hdom
  linarith [apollA_bounds.1]

private lemma merVec_ne_zero {g : ℕ} (j : Fin g) (x : handleDomain g) : merVec j.1 x.1 ≠ 0 := by
  rcases x with ⟨x1, hx1⟩
  induction x1 using OnePoint.rec with
  | infty => exact one_ne_zero
  | coe z =>
    unfold merVec; simp only [OnePoint.elim_some]
    set w : ℂ := z - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)
    set t : ℝ := max 0 (min 1 (2 * (‖w‖ - 3)))
    have hden : w + (apollA : ℂ) ≠ 0 := merVec_denom_ne_zero j hx1
    have hnum : w - (apollA : ℂ) ≠ 0 := merVec_numer_ne_zero j hx1
    by_cases hle : ‖w‖ ≤ 3
    · have ht0 : t = 0 := by
        dsimp only [t]; rw [min_eq_right (by linarith), max_eq_left (by linarith)]
      rw [ht0]; simp only [sub_zero, Complex.ofReal_one, one_mul, Complex.ofReal_zero, add_zero]
      exact div_ne_zero hnum hden
    · push Not at hle
      have hre_div : 0 < ((w - (apollA : ℂ)) / (w + (apollA : ℂ))).re := by
        rw [Complex.div_re]
        have hpos_den : 0 < Complex.normSq (w + (apollA : ℂ)) := Complex.normSq_pos.mpr hden
        have hnum_eq : (w - (apollA : ℂ)).re * (w + (apollA : ℂ)).re +
            (w - (apollA : ℂ)).im * (w + (apollA : ℂ)).im = ‖w‖ ^ 2 - apollA ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply]
          simp only [sub_re, add_re, ofReal_re, sub_im, add_im, ofReal_im, sub_zero, add_zero]
          ring
        have hnum_pos : 0 < ‖w‖ ^ 2 - apollA ^ 2 := by rw [apollA_sq]; nlinarith
        have : (w - (apollA : ℂ)).re * (w + (apollA : ℂ)).re / Complex.normSq (w + (apollA : ℂ)) +
            (w - (apollA : ℂ)).im * (w + (apollA : ℂ)).im / Complex.normSq (w + (apollA : ℂ)) =
            (‖w‖ ^ 2 - apollA ^ 2) / Complex.normSq (w + (apollA : ℂ)) := by
          rw [← add_div, hnum_eq]
        rw [this]; exact div_pos hnum_pos hpos_den
      have ht0 : 0 ≤ t := le_max_left _ _
      have ht1 : t ≤ 1 := max_le zero_le_one (min_le_left _ _)
      have hre_pos : 0 < (((1 - t : ℝ) : ℂ) * ((w - (apollA : ℂ)) / (w + (apollA : ℂ))) +
          ((t : ℝ) : ℂ)).re := by
        simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
        by_cases ht_eq : t = 1
        · rw [ht_eq]; norm_num
        · nlinarith [lt_of_le_of_ne ht1 ht_eq]
      intro h0; rw [h0, Complex.zero_re] at hre_pos; exact lt_irrefl 0 hre_pos

private lemma continuous_merVec {g : ℕ} (j : Fin g) :
    Continuous (fun x : handleDomain g ↦ merVec j.1 x.1) := by
  rw [continuous_iff_continuousAt]; rintro ⟨x1, hx1⟩
  induction x1 using OnePoint.rec with
  | coe z =>
    have hden := merVec_denom_ne_zero j hx1
    have hcont : ContinuousAt (merVec j.1) (z : OnePoint ℂ) := by
      rw [← OnePoint.isOpenEmbedding_coe.continuousAt_iff (x := z)]
      change ContinuousAt (fun z' : ℂ ↦
        let w : ℂ := z' - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)
        let t : ℝ := max 0 (min 1 (2 * (‖w‖ - 3)))
        (((1 - t : ℝ) : ℂ) * ((w - (apollA : ℂ)) / (w + (apollA : ℂ))) + ((t : ℝ) : ℂ))) z
      have hw : ContinuousAt (fun z' : ℂ ↦
          z' - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)) z := by fun_prop
      have ht : ContinuousAt (fun z' : ℂ ↦
          max (0 : ℝ) (min 1 (2 * (‖z' - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ - 3)))) z := by
        fun_prop
      have hdiv : ContinuousAt (fun z' : ℂ ↦
          (z' - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) - (apollA : ℂ)) /
            (z' - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) + (apollA : ℂ))) z :=
        (hw.sub continuousAt_const).div (hw.add continuousAt_const) hden
      exact ((Complex.continuous_ofReal.continuousAt.comp (continuousAt_const.sub ht)).mul hdiv).add
        (Complex.continuous_ofReal.continuousAt.comp ht)
    exact ContinuousAt.comp (f := (Subtype.val : handleDomain g → OnePoint ℂ)) (g := merVec j.1)
      hcont continuous_subtype_val.continuousAt
  | infty =>
    have hV : OnePoint.some '' (Metric.closedBall (0 : ℂ) (4 * (2 * j.1 : ℝ) + 7))ᶜ ∪
        {OnePoint.infty} ∈ 𝓝 (OnePoint.infty : OnePoint ℂ) :=
      OnePoint.hasBasis_nhds_infty.mem_of_mem ⟨isClosed_closedBall, isCompact_closedBall _ _⟩
    have hcont : ContinuousAt (merVec j.1) (OnePoint.infty : OnePoint ℂ) := by
      refine continuousAt_const (y := (1 : ℂ)) |>.congr (Filter.eventually_of_mem hV fun q hq ↦ ?_)
      induction q using OnePoint.rec with
      | infty => rfl
      | coe z =>
        rcases hq with ⟨z', hz', heq⟩ | hinf
        · rw [OnePoint.coe_eq_coe.mp heq] at hz'
          have hzgt : 4 * (2 * j.1 : ℝ) + 7 < ‖z‖ := by simpa [Metric.mem_closedBall] using hz'
          have htri := norm_sub_norm_le z ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)
          have hnc : ‖((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ = 4 * (2 * j.1 : ℝ) + 2 := by
            rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            push_cast; ring
          rw [hnc] at htri
          have ht1 : max (0 : ℝ) (min 1 (2 * (‖z - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ - 3))) =
              1 := by rw [min_eq_left (by linarith), max_eq_right zero_le_one]
          change (1 : ℂ) = _
          unfold merVec; simp only [OnePoint.elim_some, ht1, sub_self, Complex.ofReal_zero,
            zero_mul, zero_add, Complex.ofReal_one]
        · exact absurd hinf (OnePoint.coe_ne_infty z)
    exact ContinuousAt.comp (f := (Subtype.val : handleDomain g → OnePoint ℂ)) (g := merVec j.1)
      hcont continuous_subtype_val.continuousAt

private lemma merVec_unit_seam_eq {g : ℕ} (i j : Fin g) (u : Circle) :
    let vL := merVec j.1 (seamLeftPt i.1 u)
    let vR := merVec j.1 (seamRightPt i.1 u)
    vL / (‖vL‖ : ℂ) = vR / (‖vR‖ : ℂ) := by
  dsimp only
  by_cases hij : i = j
  · subst hij
    set wL : ℂ := (-2 : ℂ) + (1 / 2 : ℂ) * (u : ℂ)
    set wR : ℂ := (2 : ℂ) - (1 / 2 : ℂ) * star (u : ℂ)
    have hnormL : ‖wL‖ ≤ 3 := by
      have : ‖wL‖ ≤ ‖(-2 : ℂ)‖ + ‖(1 / 2 : ℂ) * (u : ℂ)‖ := norm_add_le _ _
      rw [norm_neg, norm_mul, Circle.norm_coe] at this; norm_num at this; linarith
    have hnormR : ‖wR‖ ≤ 3 := by
      have : ‖wR‖ ≤ ‖(2 : ℂ)‖ + ‖(1 / 2 : ℂ) * star (u : ℂ)‖ := norm_sub_le _ _
      rw [norm_mul, norm_star, Circle.norm_coe] at this; norm_num at this; linarith
    have hvL : merVec i.1 (seamLeftPt i.1 u) = (wL - (apollA : ℂ)) / (wL + (apollA : ℂ)) := by
      rw [seamLeftPt_def, seamLeftComplex_def]; unfold merVec; simp only [OnePoint.elim_some]
      have hsub : (4 * ((2 * i.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
          ((4 * ((2 * i.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) = wL := by dsimp only [wL]; push_cast; ring
      rw [hsub, min_eq_right (by linarith), max_eq_left (by linarith)]
      simp
    have hvR : merVec i.1 (seamRightPt i.1 u) = (wR - (apollA : ℂ)) / (wR + (apollA : ℂ)) := by
      rw [seamRightPt_def, seamRightComplex_def]; unfold merVec; simp only [OnePoint.elim_some]
      have hsub : (4 * ((2 * i.1 + 1 : ℕ) : ℝ) - (1 / 2 : ℂ) * star (u : ℂ)) -
          ((4 * ((2 * i.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) = wR := by dsimp only [wR]; push_cast; ring
      rw [hsub, min_eq_right (by linarith), max_eq_left (by linarith)]
      simp
    have hR_eq : wR = -star wL := by
      dsimp only [wL, wR]
      rw [star_add, star_mul, show star (-2 : ℂ) = (-2 : ℂ) by rw [star_neg]; simp,
        show star (1 / 2 : ℂ) = (1 / 2 : ℂ) by rw [star_div₀, star_one]; simp]
      ring
    have hrel : (wR - (apollA : ℂ)) / (wR + (apollA : ℂ)) =
        star (((wL - (apollA : ℂ)) / (wL + (apollA : ℂ)))⁻¹) := by
      rw [hR_eq, inv_div,
        show star ((wL + (apollA : ℂ)) / (wL - (apollA : ℂ))) =
          starRingEnd ℂ ((wL + (apollA : ℂ)) / (wL - (apollA : ℂ))) from rfl,
        map_div₀, map_add, map_sub, Complex.conj_ofReal]
      have hnum : -star wL - (apollA : ℂ) = -(star wL + (apollA : ℂ)) := by ring
      have hden : -star wL + (apollA : ℂ) = -(star wL - (apollA : ℂ)) := by ring
      rw [hnum, hden, neg_div_neg_eq]; rfl
    rw [hvL, hvR, hrel]
    set ζ : ℂ := (wL - (apollA : ℂ)) / (wL + (apollA : ℂ))
    have hζ : ζ ≠ 0 := by
      have hne := merVec_ne_zero i ⟨seamLeftPt i.1 u, seamLeftPt_mem_handleDomain g i u⟩
      rwa [hvL] at hne
    have hmul : ζ * star ζ = ((‖ζ‖ : ℝ) : ℂ) ^ 2 := by
      rw [show star ζ = starRingEnd ℂ ζ from rfl, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    have hstar : star ζ⁻¹ = ζ / ((‖ζ‖ : ℝ) : ℂ) ^ 2 := by
      rw [star_inv₀, eq_div_iff
        (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ)))]
      rw [← hmul, mul_comm (star ζ)⁻¹, mul_assoc, mul_inv_cancel₀ (star_ne_zero.mpr hζ), mul_one]
    rw [norm_star, norm_inv, hstar, Complex.ofReal_inv, div_inv_eq_mul, div_mul_eq_mul_div,
      sq, mul_div_mul_right _ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hζ))]
  · have hge (z : ℂ) (k : ℕ) (hk : k = 2 * i.1 ∨ k = 2 * i.1 + 1)
        (hz : ‖z - (4 * (k : ℝ) : ℂ)‖ = 1 / 2) :
        (7 / 2 : ℝ) ≤ ‖z - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ := by
      have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
      have hdist : (6 : ℝ) ≤ ‖(4 * (k : ℝ) : ℂ) - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ := by
        rw [show (4 * (k : ℝ) : ℂ) - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) =
          ((4 * (k : ℝ) - (4 * ((2 * j.1 : ℕ) : ℝ) + 2) : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_eq_abs]
        rcases lt_or_gt_of_ne hij' with hlt | hlt
        · have hle' : (k : ℝ) + 1 ≤ ((2 * j.1 : ℕ) : ℝ) := by
            have : k + 1 ≤ 2 * j.1 := by omega
            exact_mod_cast this
          rw [abs_of_neg (by linarith)]; linarith
        · have hge' : ((2 * j.1 : ℕ) : ℝ) + 2 ≤ (k : ℝ) := by
            have : 2 * j.1 + 2 ≤ k := by omega
            exact_mod_cast this
          rw [abs_of_pos (by linarith)]; linarith
      have htri : ‖(4 * (k : ℝ) : ℂ) - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ ≤
          ‖z - (4 * (k : ℝ) : ℂ)‖ + ‖z - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ := by
        calc _ = ‖(z - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)) - (z - (4 * (k : ℝ) : ℂ))‖ := by
              ring_nf
          _ ≤ _ := norm_sub_le _ _
          _ = _ := add_comm _ _
      linarith
    have hL : merVec j.1 (seamLeftPt i.1 u) = 1 := by
      rw [seamLeftPt_def, seamLeftComplex_def]; unfold merVec; simp only [OnePoint.elim_some]
      have h7 := hge ((4 * ((2 * i.1 : ℕ) : ℝ) : ℂ) + (1 / 2 : ℂ) * (u : ℂ)) (2 * i.1)
        (Or.inl rfl) (by
          push_cast; rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]; norm_num)
      rw [min_eq_left (by push_cast at h7 ⊢; linarith), max_eq_right zero_le_one]; simp
    have hR : merVec j.1 (seamRightPt i.1 u) = 1 := by
      rw [seamRightPt_def, seamRightComplex_def]; unfold merVec; simp only [OnePoint.elim_some]
      have h7 := hge ((4 * ((2 * i.1 + 1 : ℕ) : ℝ) : ℂ) - (1 / 2 : ℂ) * star (u : ℂ))
        (2 * i.1 + 1) (Or.inr rfl) (by
          push_cast
          rw [sub_sub_cancel_left, norm_neg, norm_mul, norm_star, Circle.norm_coe, mul_one]
          norm_num)
      rw [min_eq_left (by push_cast at h7 ⊢; linarith), max_eq_right zero_le_one]; simp
    rw [hL, hR]

/-- The `j`-th meridian circle projection `handleMeridianProj g j : C(HandleSurface g, Circle)`:
induced by the normalized Apollonian Möbius map on `handleDomain g`, equals `1` on all other
handles `i ≠ j`, and has degree `-1` on `handleSeamLoop g j`. -/
def handleMeridianProj (g : ℕ) (j : Fin g) : C(HandleSurface g, Circle) where
  toFun := Quotient.lift (fun x : handleDomain g ↦
    ⟨merVec j.1 x.1 / (‖merVec j.1 x.1‖ : ℂ), mem_sphere_zero_iff_norm.mpr <| by
      have hne := merVec_ne_zero j x
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hne)]⟩) <| by
    rintro x y (rfl | ⟨i, u, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩)
    · rfl
    · apply Subtype.ext; change merVec j.1 x.1 / _ = merVec j.1 y.1 / _
      rw [hx, hy]; exact merVec_unit_seam_eq i j u
    · apply Subtype.ext; change merVec j.1 x.1 / _ = merVec j.1 y.1 / _
      rw [hx, hy]; exact (merVec_unit_seam_eq i j u).symm
  continuous_toFun := by
    refine (isQuotientMap_handleQuot g).continuous_iff.mpr (Continuous.subtype_mk ?_ _)
    refine (continuous_merVec j).div (Complex.continuous_ofReal.comp
      (continuous_norm.comp (continuous_merVec j))) fun x ↦ ?_
    exact Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (merVec_ne_zero j x))

@[simp]
theorem handleMeridianProj_infty (g : ℕ) (j : Fin g) :
    handleMeridianProj g j (handleQuot g ⟨OnePoint.infty, infty_mem_handleDomain g⟩) = 1 := by
  apply Subtype.ext
  change merVec j.1 OnePoint.infty / (‖merVec j.1 OnePoint.infty‖ : ℂ) = 1
  simp [merVec]

theorem handleMeridianProj_apply_of_mem_seam_ne {g : ℕ} {i j : Fin g} (hij : i ≠ j)
    {q : HandleSurface g} (hq : q ∈ handleSeamCurve g i) :
    handleMeridianProj g j q = 1 := by
  obtain ⟨u, rfl⟩ := mem_handleSeamCurve_iff.mp hq
  apply Subtype.ext
  change merVec j.1 (seamLeftPt i.1 u) / (‖merVec j.1 (seamLeftPt i.1 u)‖ : ℂ) = 1
  have hL : merVec j.1 (seamLeftPt i.1 u) = 1 := by
    rw [seamLeftPt_def, seamLeftComplex_def]; unfold merVec; simp only [OnePoint.elim_some]
    have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
    have hdist : (6 : ℝ) ≤ ‖(4 * ((2 * i.1 : ℕ) : ℝ) : ℂ) -
        ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ := by
      rw [show (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ) - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) =
        ((4 * ((2 * i.1 : ℕ) : ℝ) - (4 * ((2 * j.1 : ℕ) : ℝ) + 2) : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne hij' with hlt | hlt
      · have hle : ((2 * i.1 : ℕ) : ℝ) + 2 ≤ ((2 * j.1 : ℕ) : ℝ) := by
          have : 2 * i.1 + 2 ≤ 2 * j.1 := by omega
          exact_mod_cast this
        rw [abs_of_neg (by linarith)]; linarith
      · have hge : ((2 * j.1 : ℕ) : ℝ) + 2 ≤ ((2 * i.1 : ℕ) : ℝ) := by
          have : 2 * j.1 + 2 ≤ 2 * i.1 := by omega
          exact_mod_cast this
        rw [abs_of_pos (by linarith)]; linarith
    have hz : ‖(4 * ((2 * i.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
        (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]; norm_num
    have htri : ‖(4 * ((2 * i.1 : ℕ) : ℝ) : ℂ) - ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ ≤
        ‖(4 * ((2 * i.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
          (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ)‖ +
        ‖(4 * ((2 * i.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
          ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ := by
      calc _ = ‖((4 * ((2 * i.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
              ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)) -
            ((4 * ((2 * i.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
              (4 * ((2 * i.1 : ℕ) : ℝ) : ℂ))‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
        _ = _ := add_comm _ _
    have h7 : (7 / 2 : ℝ) ≤ ‖(4 * ((2 * i.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
        ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ)‖ := by linarith
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]; simp
  rw [hL, norm_one, Complex.ofReal_one, div_one]

theorem degree_handleMeridianProj_comp_seamLoop (g : ℕ) (j : Fin g) :
    Circle.degree ((handleSeamLoop g j).map (handleMeridianProj g j).continuous) = -1 := by
  let r : ℝ := 2 * (2 - apollA)
  have hr0 : 0 < r := by dsimp only [r]; linarith [apollA_bounds.2]
  have hr1 : r < 1 := by dsimp only [r]; linarith [apollA_bounds.1]
  have hprod : (2 + apollA) * r = 1 / 2 := by
    dsimp only [r]; nlinarith [apollA_sq]
  have hfactor : ∀ u : Circle,
      (handleMeridianProj g j (handleQuot g ⟨seamLeftPt j.1 u,
        seamLeftPt_mem_handleDomain g j u⟩) : ℂ) =
      -(u : ℂ)⁻¹ * ((1 - (r : ℂ) * (u : ℂ)) / (1 - (r : ℂ) * star (u : ℂ))) := by
    intro u
    set w : ℂ := (-2 : ℂ) + (1 / 2 : ℂ) * (u : ℂ)
    have hw_le : ‖w‖ ≤ 3 := by
      have : ‖w‖ ≤ ‖(-2 : ℂ)‖ + ‖(1 / 2 : ℂ) * (u : ℂ)‖ := norm_add_le _ _
      rw [norm_neg, norm_mul, Circle.norm_coe] at this; norm_num at this; linarith
    have hmv : merVec j.1 (seamLeftPt j.1 u) = (w - (apollA : ℂ)) / (w + (apollA : ℂ)) := by
      rw [seamLeftPt_def, seamLeftComplex_def]; unfold merVec; simp only [OnePoint.elim_some]
      have hsub : (4 * ((2 * j.1 : ℕ) : ℝ) + (1 / 2 : ℂ) * (u : ℂ)) -
          ((4 * ((2 * j.1 : ℕ) : ℝ) + 2 : ℝ) : ℂ) = w := by dsimp only [w]; push_cast; ring
      rw [hsub, min_eq_right (by linarith), max_eq_left (by linarith)]
      simp
    have hu_inv : (u : ℂ)⁻¹ = star (u : ℂ) := by
      have hmul : (u : ℂ) * star (u : ℂ) = 1 := by
        rw [show star (u : ℂ) = starRingEnd ℂ (u : ℂ) from rfl, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
      exact (eq_inv_of_mul_eq_one_right hmul).symm
    have hden_ne : 1 - (r : ℂ) * star (u : ℂ) ≠ 0 := by
      intro h0
      have h1 : ‖(r : ℂ) * star (u : ℂ)‖ = 1 := by
        rw [show (r : ℂ) * star (u : ℂ) = 1 from by linear_combination -h0, norm_one]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, norm_star, Circle.norm_coe,
        mul_one] at h1
      linarith
    have hfactor_v : (w - (apollA : ℂ)) / (w + (apollA : ℂ)) =
        (((2 * (2 + apollA) : ℝ) : ℂ)) *
          (-(u : ℂ)⁻¹ * ((1 - (r : ℂ) * (u : ℂ)) / (1 - (r : ℂ) * star (u : ℂ)))) := by
      have hnum : w - (apollA : ℂ) = -((2 + apollA : ℝ) : ℂ) * (1 - (r : ℂ) * (u : ℂ)) := by
        dsimp only [w]
        have hpc : ((2 + apollA : ℝ) : ℂ) * (r : ℂ) = (1 / 2 : ℂ) := by
          rw [← Complex.ofReal_mul, hprod]; norm_num
        push_cast at hpc ⊢; linear_combination -hpc * (u : ℂ)
      have hden : w + (apollA : ℂ) = (1 / 2 : ℂ) * (u : ℂ) * (1 - (r : ℂ) * star (u : ℂ)) := by
        dsimp only [w]
        have hr_eq : (r : ℂ) = 2 * (2 - (apollA : ℂ)) := by dsimp only [r]; push_cast; ring
        have hmul : (u : ℂ) * star (u : ℂ) = 1 := by
          rw [show star (u : ℂ) = starRingEnd ℂ (u : ℂ) from rfl, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Circle.norm_coe]; simp
        rw [hr_eq]; linear_combination (2 - (apollA : ℂ)) * hmul
      rw [hnum, hden]
      have hu_ne : (u : ℂ) ≠ 0 := Circle.coe_ne_zero u
      field_simp [hu_ne, hden_ne]; push_cast; ring
    have hnorm_unit : ‖-(u : ℂ)⁻¹ * ((1 - (r : ℂ) * (u : ℂ)) /
        (1 - (r : ℂ) * star (u : ℂ)))‖ = 1 := by
      have hconj : 1 - (r : ℂ) * star (u : ℂ) = star (1 - (r : ℂ) * (u : ℂ)) := by
        rw [star_sub, star_one, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
      have hne1 : 1 - (r : ℂ) * (u : ℂ) ≠ 0 := by
        intro h0; exact hden_ne (by rw [hconj, h0, star_zero])
      rw [norm_mul, norm_neg, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_div, hconj,
        norm_star, div_self (norm_ne_zero_iff.mpr hne1)]
    have hc_pos : 0 < 2 * (2 + apollA) := by linarith [apollA_bounds.1]
    change merVec j.1 (seamLeftPt j.1 u) / (‖merVec j.1 (seamLeftPt j.1 u)‖ : ℂ) = _
    rw [hmv, hfactor_v, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, hnorm_unit,
      mul_one, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hc_pos.ne')]
  -- Straight-line homotopy `s ↦ -u⁻¹ * (1 - (1-s)r u) / (1 - (1-s)r star u)` to `-expLoop⁻¹`.
  have hden_s : ∀ (s : I) (t : I),
      1 - (((1 - (s : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop t : ℂ) ≠ 0 := by
    intro s t h0
    have h1 : ‖(((1 - (s : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop t : ℂ)‖ = 1 := by
      rw [show (((1 - (s : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop t : ℂ) = 1 from by
        linear_combination -h0, norm_one]
    have hnn : 0 ≤ (1 - (s : ℝ)) * r := mul_nonneg (sub_nonneg.mpr s.2.2) hr0.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn, norm_star, Circle.norm_coe,
      mul_one] at h1
    nlinarith [s.2.1, s.2.2]
  have hnorm_s : ∀ (s : I) (t : I),
      ‖-(Circle.expLoop t : ℂ)⁻¹ *
        ((1 - (((1 - (s : ℝ)) * r : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) /
          (1 - (((1 - (s : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop t : ℂ)))‖ = 1 := by
    intro s t
    have hconj : 1 - (((1 - (s : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop t : ℂ) =
        star (1 - (((1 - (s : ℝ)) * r : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) := by
      rw [star_sub, star_one, star_mul, Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hne1 : 1 - (((1 - (s : ℝ)) * r : ℝ) : ℂ) * (Circle.expLoop t : ℂ) ≠ 0 := by
      intro h0; exact hden_s s t (by rw [hconj, h0, star_zero])
    rw [norm_mul, norm_neg, norm_inv, Circle.norm_coe, inv_one, one_mul, norm_div, hconj,
      norm_star, div_self (norm_ne_zero_iff.mpr hne1)]
  let F : C(I × I, Circle) :=
    ⟨fun p ↦ ⟨-(Circle.expLoop p.2 : ℂ)⁻¹ *
        ((1 - (((1 - (p.1 : ℝ)) * r : ℝ) : ℂ) * (Circle.expLoop p.2 : ℂ)) /
          (1 - (((1 - (p.1 : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop p.2 : ℂ))),
      mem_sphere_zero_iff_norm.mpr (hnorm_s p.1 p.2)⟩, by
      refine Continuous.subtype_mk ?_ _
      have hu_cont : Continuous (fun p : I × I ↦ (Circle.expLoop p.2 : ℂ)) :=
        continuous_subtype_val.comp (Circle.expLoop.continuous.comp continuous_snd)
      have hc_cont : Continuous (fun p : I × I ↦ (((1 - (p.1 : ℝ)) * r : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const)
      refine (hu_cont.inv₀ fun p ↦ Circle.coe_ne_zero _).neg.mul ?_
      exact (continuous_const.sub (hc_cont.mul hu_cont)).div
        (continuous_const.sub (hc_cont.mul (Complex.continuous_conj.comp hu_cont)))
        (fun p ↦ hden_s p.1 p.2)⟩
  let γ₁ : Path (-1 : Circle) (-1 : Circle) :=
    { toFun := fun t ↦ Circle.exp (Real.pi - 2 * Real.pi * (t : ℝ))
      continuous_toFun := Circle.exp.continuous.comp (by fun_prop)
      source' := by apply Circle.ext; simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      target' := by
        apply Circle.ext; simp only [Circle.coe_exp, Set.Icc.coe_one, mul_one]
        rw [show (Real.pi - 2 * Real.pi : ℝ) = -Real.pi by ring, Complex.ofReal_neg, neg_mul,
          Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num }
  have hdeg_hom : Circle.degree ((handleSeamLoop g j).map (handleMeridianProj g j).continuous) =
      Circle.degree γ₁ := by
    refine Circle.degree_eq_of_homotopy _ γ₁ F (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_)
    · apply Subtype.ext
      change -(Circle.expLoop t : ℂ)⁻¹ *
        ((1 - (((1 - (0 : ℝ)) * r : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) /
          (1 - (((1 - (0 : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop t : ℂ))) =
        ((handleMeridianProj g j) (handleQuot g ⟨seamLeftPt j.1 (Circle.expLoop t),
          seamLeftPt_mem_handleDomain g j (Circle.expLoop t)⟩) : ℂ)
      simp only [sub_zero, one_mul]
      exact (hfactor (Circle.expLoop t)).symm
    · apply Subtype.ext
      change -(Circle.expLoop t : ℂ)⁻¹ *
        ((1 - (((1 - (1 : ℝ)) * r : ℝ) : ℂ) * (Circle.expLoop t : ℂ)) /
          (1 - (((1 - (1 : ℝ)) * r : ℝ) : ℂ) * star (Circle.expLoop t : ℂ))) =
        (Circle.exp (Real.pi - 2 * Real.pi * (t : ℝ)) : ℂ)
      simp only [sub_self, zero_mul, Complex.ofReal_zero, sub_zero, div_one,
        mul_one, Circle.expLoop_apply, Circle.coe_exp]
      rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I, div_eq_mul_inv]
      push_cast; ring
    · apply Subtype.ext
      change -(Circle.expLoop 0 : ℂ)⁻¹ * _ = -(Circle.expLoop 1 : ℂ)⁻¹ * _
      have h01 : Circle.expLoop 0 = Circle.expLoop 1 := by simp
      rw [h01]
  rw [hdeg_hom]
  exact Circle.degree_eq_of_sub_eq γ₁ (θ := fun t ↦ Real.pi - 2 * Real.pi * (t : ℝ))
    (by fun_prop) (fun _ ↦ rfl) (n := -1) (by simp only [Set.Icc.coe_one, Set.Icc.coe_zero]; ring)

/-- Generic essentiality criterion: if `C` is a simple closed curve and `γ` is a loop inside `C`
whose composition with `π : C(X, Circle)` has nonzero `Circle.degree`, then `C` is essential. -/
private lemma isEssential_of_proj_degree_ne_zero {X : Type*} [TopologicalSpace X] {C : Set X}
    (hC : IsSimpleClosedCurve C) {x₀ : X} (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ C)
    (π : C(X, Circle)) (hdeg : Circle.degree (γ.map π.continuous) ≠ 0) :
    IsEssentialSimpleClosedCurve C := by
  refine ⟨hC, ?_⟩
  rintro ⟨x, ⟨H⟩⟩
  let F : C(I × I, Circle) :=
    ⟨fun p ↦ π (H (p.1, ⟨γ p.2, hγ p.2⟩)),
      π.continuous.comp (H.continuous.comp
        (continuous_fst.prodMk ((γ.continuous.comp continuous_snd).subtype_mk _)))⟩
  have heq : Circle.degree (γ.map π.continuous) = Circle.degree (Path.refl (π x)) := by
    refine Circle.degree_eq_of_homotopy _ _ F (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_)
    · change π (H (0, ⟨γ t, hγ t⟩)) = π (γ t); rw [H.apply_zero]; rfl
    · change π (H (1, ⟨γ t, hγ t⟩)) = π x; rw [H.apply_one]; rfl
    · change π (H (s, ⟨γ 0, hγ 0⟩)) = π (H (s, ⟨γ 1, hγ 1⟩))
      exact congrArg (fun z : C ↦ π (H (s, z))) (Subtype.ext (γ.source.trans γ.target.symm))
  rw [Circle.degree_refl] at heq
  exact hdeg heq

theorem isEssentialSimpleClosedCurve_handleSeamCurve (g : ℕ) (j : Fin g) :
    IsEssentialSimpleClosedCurve (handleSeamCurve g j) :=
  isEssential_of_proj_degree_ne_zero (isSimpleClosedCurve_handleSeamCurve g j)
    (handleSeamLoop g j) (fun t ↦ mem_handleSeamCurve_iff.mpr ⟨Circle.expLoop t, rfl⟩)
    (handleMeridianProj g j) (by rw [degree_handleMeridianProj_comp_seamLoop]; decide)

theorem isEssentialSimpleClosedCurve_handleLongitudeCurve (g : ℕ) (j : Fin g) :
    IsEssentialSimpleClosedCurve (handleLongitudeCurve g j) :=
  isEssential_of_proj_degree_ne_zero (isSimpleClosedCurve_handleLongitudeCurve g j)
    (handleLongitudeLoop g j) (fun t ↦ ⟨t, rfl⟩) (handleLongitudeProj g j)
    (by rw [degree_handleLongitudeProj_comp_longitudeLoop]; decide)

/-- Generic ambient-isotopy separation criterion: if a loop `γ` in `C₁` has nonzero degree under
`π : C(X, Circle)` while `π` avoids some point `c` on `C₂`, then `C₁` and `C₂` are not ambiently
isotopic. -/
private lemma not_isAmbientlyIsotopicSet_of_proj {X : Type*} [TopologicalSpace X] {C₁ C₂ : Set X}
    {x₀ : X} (γ : Path x₀ x₀) (hγ : ∀ t, γ t ∈ C₁) (π : C(X, Circle))
    (hdeg : Circle.degree (γ.map π.continuous) ≠ 0) {c : Circle} (hc : ∀ x ∈ C₂, π x ≠ c) :
    ¬ IsAmbientlyIsotopicSet C₁ C₂ := by
  rintro ⟨Φ, hΦ⟩
  let γ₁ : Path (π (Φ.finalHomeomorph x₀)) (π (Φ.finalHomeomorph x₀)) :=
    (γ.map Φ.finalHomeomorph.continuous).map π.continuous
  let F : C(I × I, Circle) :=
    ⟨fun p ↦ π (Φ.toContinuousMap (p.1, γ p.2)),
      π.continuous.comp (Φ.toContinuousMap.continuous.comp
        (continuous_fst.prodMk (γ.continuous.comp continuous_snd)))⟩
  have hhom : Circle.degree (γ.map π.continuous) = Circle.degree γ₁ := by
    refine Circle.degree_eq_of_homotopy _ γ₁ F (fun t ↦ ?_) (fun t ↦ ?_) (fun s ↦ ?_)
    · change π (Φ.toContinuousMap (0, γ t)) = π (γ t); rw [Φ.map_zero_left]
    · change π (Φ.toContinuousMap (1, γ t)) = π (Φ.finalHomeomorph (γ t))
      rw [← TauCeti.AmbientIsotopy.final_apply, ← TauCeti.AmbientIsotopy.finalHomeomorph_apply]
    · change π (Φ.toContinuousMap (s, γ 0)) = π (Φ.toContinuousMap (s, γ 1))
      rw [γ.source, γ.target]
  have h0 : Circle.degree γ₁ = 0 :=
    Circle.degree_eq_zero_of_forall_ne γ₁ fun t ↦
      hc (Φ.finalHomeomorph (γ t)) (hΦ ▸ ⟨γ t, hγ t, rfl⟩)
  exact hdeg (hhom.trans h0)

theorem not_isAmbientlyIsotopicSet_handleSeam_ne {g : ℕ} {i j : Fin g} (hij : i ≠ j) :
    ¬ IsAmbientlyIsotopicSet (handleSeamCurve g i) (handleSeamCurve g j) :=
  not_isAmbientlyIsotopicSet_of_proj (handleSeamLoop g i)
    (fun t ↦ mem_handleSeamCurve_iff.mpr ⟨Circle.expLoop t, rfl⟩) (handleMeridianProj g i)
    (by rw [degree_handleMeridianProj_comp_seamLoop]; decide) (c := -1) fun x hx ↦ by
      rw [handleMeridianProj_apply_of_mem_seam_ne hij.symm hx]
      intro h; have := congrArg (fun c : Circle ↦ (c : ℂ)) h; norm_num at this

theorem not_isAmbientlyIsotopicSet_handleSeam_handleLongitude_ne {g : ℕ} {i j : Fin g}
    (hij : i ≠ j) :
    ¬ IsAmbientlyIsotopicSet (handleLongitudeCurve g j) (handleSeamCurve g i) :=
  not_isAmbientlyIsotopicSet_of_proj (handleLongitudeLoop g j) (fun t ↦ ⟨t, rfl⟩)
    (handleLongitudeProj g j) (by rw [degree_handleLongitudeProj_comp_longitudeLoop]; decide)
    (c := -1) fun x hx ↦ by
      rw [handleLongitudeProj_apply_of_mem_seam_ne hij hx]
      intro h; have := congrArg (fun c : Circle ↦ (c : ℂ)) h; norm_num at this

theorem not_disjoint_handleSeam_of_isAmbientlyIsotopicSet_handleLongitude {g : ℕ} {j : Fin g}
    {C : Set (HandleSurface g)} (hiso : IsAmbientlyIsotopicSet (handleLongitudeCurve g j) C) :
    ¬ Disjoint (handleSeamCurve g j) C := fun hdisj ↦
  not_isAmbientlyIsotopicSet_of_proj (C₁ := handleLongitudeCurve g j) (handleLongitudeLoop g j)
    (fun t ↦ ⟨t, rfl⟩) (handleLongitudeProj g j)
    (by rw [degree_handleLongitudeProj_comp_longitudeLoop]; decide)
    (c := -1) (fun x hx ↦
      handleLongitudeProj_ne_neg_one_of_notMem_seam (Set.disjoint_right.mp hdisj hx)) hiso


end MeridianAndEssentiality

end TopologicalSpace
