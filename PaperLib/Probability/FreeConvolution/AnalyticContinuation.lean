module

public import PaperLib.Probability.FreeConvolution.Greenstein
public import PaperLib.Probability.FreeConvolution.MeasureRegularity

import PaperLib.Probability.FreeProbability.BooleanConvolution.Maassen
import PaperLib.Probability.FreeConvolution.VoiculescuTransform
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Conformal.Reflection.Principle

/-!
# Analytic Continuation of Cauchy and Nevanlinna Transforms, Dichotomy, and Infinity Criterion

This module completes Greenstein's analytic continuation theory across real intervals and
at infinity:
* Explicit lower-half-plane continuation and Schwarz reflection for Cauchy and Nevanlinna
  transforms (`cauchyTransform_extension_eq_conj_sub`, `greenstein_nevanlinna_iff`,
  `nevanlinna_extension_eq_conj_add`, `nevanlinna_schwarzReflection_iff`,
  `cauchyTransform_analyticAt_iff_isAnalyticAt`, `nevanlinna_analyticAt_iff_isAnalyticAt`).
* Isolated-pole meromorphic dichotomy (`isMeromorphicAt_iff_cauchyTransform_dichotomy`).
* Projective-chart analyticity at infinity and sharpness counterexample
  (`nevanlinna_inv_analyticAt_zero_iff_isAnalyticAtInfty`,
  `exists_isWeaklyAnalyticAtInfty_not_isAnalyticAtInfty`).

## Main declarations

* `ProbabilityTheory.cauchyTransform_extension_eq_conj_sub`,
  `ProbabilityTheory.cauchyTransform_schwarzReflection_iff`,
  `ProbabilityTheory.cauchyTransform_analyticAt_iff_isAnalyticAt`
* `ProbabilityTheory.greenstein_nevanlinna_iff`,
  `ProbabilityTheory.nevanlinna_extension_eq_conj_add`,
  `ProbabilityTheory.nevanlinna_schwarzReflection_iff`,
  `ProbabilityTheory.nevanlinna_analyticAt_iff_isAnalyticAt`
* `ProbabilityTheory.cauchyTransform_simplePole_atom`,
  `ProbabilityTheory.cauchyTransform_dichotomy_not_both`,
  `ProbabilityTheory.isMeromorphicAt_iff_cauchyTransform_dichotomy`,
  `ProbabilityTheory.exists_analyticOnNhd_rnDeriv_iff_cauchyTransform_dichotomy`
* `ProbabilityTheory.nevanlinna_inv_analyticAt_zero_iff_isAnalyticAtInfty`,
  `ProbabilityTheory.exists_isWeaklyAnalyticAtInfty_not_isAnalyticAtInfty`
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open PaperLib.ProbabilityTheory
open scoped Topology ComplexConjugate ENNReal NNReal

namespace ProbabilityTheory

private lemma measure_Ioo_eq_zero_of_Icc_null (ν : Measure ℝ) {a b : ℝ} (hab : a < b)
    (hnull : ∀ c d : ℝ, a < c → c < d → d < b → ν (Icc c d) = 0) :
    ν (Ioo a b) = 0 := by
  let δ : ℕ → ℝ := fun n ↦ (b - a) / (2 * (n + 2 : ℝ))
  have hsub : Ioo a b ⊆ ⋃ n : ℕ, Ioo (a + δ n) (b - δ n) := by
    intro x hx
    have hmin : 0 < min (x - a) (b - x) := lt_min (by linarith [hx.1]) (by linarith [hx.2])
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / (2 * min (x - a) (b - x)))
    have hδ : δ n < min (x - a) (b - x) := by
      dsimp only [δ]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : (b - a) / (2 * min (x - a) (b - x)) * (2 * min (x - a) (b - x)) = b - a := by
        field_simp [hmin.ne']
      nlinarith
    exact Set.mem_iUnion.mpr ⟨n, by linarith [min_le_left (x - a) (b - x)],
      by linarith [min_le_right (x - a) (b - x)]⟩
  refine measure_mono_null hsub (measure_iUnion_null fun n ↦ ?_)
  have hpos : 0 < δ n := by dsimp only [δ]; positivity
  have hhalf : δ n < (b - a) / 2 := by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    nlinarith
  exact measure_mono_null Ioo_subset_Icc_self
    (hnull (a + δ n) (b - δ n) (by linarith) (by linarith) (by linarith))

private lemma continuousOn_reProdIm_of_isOpen {U : Set ℂ} (hU : IsOpen U) {G : ℂ → ℂ}
    (hG_an : AnalyticOnNhd ℂ G U) {c d : ℝ} (hK_sub : Complex.ofReal '' Icc c d ⊆ U) :
    ∃ δ : ℝ, 0 < δ ∧ ContinuousOn (fun z ↦ (G z).im) (Icc c d ×ℂ Icc 0 δ) := by
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_Icc.image Complex.continuous_ofReal).exists_cthickening_subset_open hU hK_sub
  refine ⟨δ, hδ, Complex.continuous_im.comp_continuousOn (hG_an.continuousOn.mono fun z hz ↦
    hthick ?_)⟩
  have hmem : (z.re : ℂ) ∈ Complex.ofReal '' Icc c d := ⟨z.re, hz.1, rfl⟩
  refine Metric.mem_cthickening_iff.mpr ((Metric.infEDist_le_edist_of_mem hmem).trans ?_)
  have hdist : dist z (z.re : ℂ) = |z.im| := by
    rw [Complex.dist_eq, show z - (z.re : ℂ) = (z.im : ℂ) * I by apply Complex.ext <;> simp,
      norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
  rw [edist_dist, hdist, abs_of_nonneg hz.2.1]
  exact ENNReal.ofReal_le_ofReal hz.2.2

private lemma withDensity_ofReal_indicator {U : Set ℝ} (hU : MeasurableSet U) (p : ℝ → ℝ) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (U.indicator p x)) =
      (volume.restrict U).withDensity (fun x ↦ ENNReal.ofReal (p x)) := by
  refine Measure.ext fun A hA ↦ ?_
  rw [withDensity_apply _ hA, withDensity_apply _ hA, ← lintegral_indicator hA,
    Measure.restrict_restrict hA, ← lintegral_indicator (hA.inter hU)]
  congr 1; ext x; by_cases hxA : x ∈ A <;> by_cases hxU : x ∈ U <;> simp [hxA, hxU]

private lemma analyticOnNhd_indicator {U : Set ℝ} (hU : IsOpen U) {p : ℝ → ℝ}
    (hp : AnalyticOnNhd ℝ p U) : AnalyticOnNhd ℝ (U.indicator p) U := fun x hx ↦
  (hp x hx).congr (by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (Set.indicator_of_mem hy p).symm)

/-- **Explicit lower-half-plane continuation formula for the Cauchy transform**:
when `ν.restrict (Ioo a b)` has nonnegative real-analytic density `p` with complex extension
`p_ext` on `V`, and `G_ext` extends `cauchyTransform ν` analytically from `ℂ⁺` to `U`, on every
open subset `W ⊆ V ∩ U` meeting `(a, b)` whose lower half `W ∩ {z | z.im < 0}` is connected,
`G_ext z = starRingEnd ℂ (cauchyTransform ν (starRingEnd ℂ z)) - 2 * π * I * p_ext z`. -/
theorem cauchyTransform_extension_eq_conj_sub {ν : Measure ℝ} [IsFiniteMeasure ν]
    {a b : ℝ} {p : ℝ → ℝ} (hp_an : AnalyticOnNhd ℝ p (Ioo a b))
    (hp_nn : ∀ x ∈ Ioo a b, 0 ≤ p x)
    (hν : ν.restrict (Ioo a b) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    {U V W : Set ℂ} {G_ext p_ext : ℂ → ℂ}
    (hG_an : AnalyticOnNhd ℂ G_ext U)
    (heq : Set.EqOn G_ext (cauchyTransform ν) UpperHalfPlane.upperHalfPlaneSet)
    (hp_ext_an : AnalyticOnNhd ℂ p_ext V)
    (hp_ext_eq : ∀ x ∈ Ioo a b, p_ext (x : ℂ) = (p x : ℂ))
    (hW_open : IsOpen W) (hW_sub : W ⊆ V ∩ U)
    (hW_conn : IsPreconnected (W ∩ {z : ℂ | z.im < 0}))
    (hW_meet : (W ∩ (Complex.ofReal '' Ioo a b)).Nonempty) :
    ∀ z ∈ W, z.im < 0 →
      G_ext z = starRingEnd ℂ (cauchyTransform ν (starRingEnd ℂ z)) -
        2 * Real.pi * I * p_ext z := by
  obtain ⟨z₀, hz₀W, x₀, hx₀, rfl⟩ := hW_meet
  obtain ⟨R, hR, hballW⟩ := Metric.isOpen_iff.mp hW_open (x₀ : ℂ) hz₀W
  have hp_ext_conj_loc : ∀ z ∈ Metric.ball (x₀ : ℂ) R,
      p_ext (starRingEnd ℂ z) = starRingEnd ℂ (p_ext z) := by
    have hsymm_ball : Set.MapsTo (starRingEnd ℂ) (Metric.ball (x₀ : ℂ) R)
        (Metric.ball (x₀ : ℂ) R) := fun z hz ↦ by
      rw [Metric.mem_ball, dist_eq_norm] at hz ⊢
      rwa [← conj_ofReal x₀, ← map_sub, norm_conj]
    have hconj_an : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (p_ext (starRingEnd ℂ z)))
        (Metric.ball (x₀ : ℂ) R) := by
      have hdiff : DifferentiableOn ℂ (fun z ↦ starRingEnd ℂ (p_ext (starRingEnd ℂ z)))
          (Metric.ball (x₀ : ℂ) R) := fun z hz ↦ by
        have hp_at := hp_ext_an _ (hW_sub (hballW (hsymm_ball hz))).1
        simpa [Function.comp_def, Complex.star_def, starRingEnd_self_apply] using
          (AnalyticAt.star_star (f := p_ext) hp_at).differentiableAt.differentiableWithinAt
      exact hdiff.analyticOnNhd Metric.isOpen_ball
    let δ : ℝ := min R (min (x₀ - a) (b - x₀))
    have hδ : 0 < δ := lt_min hR (lt_min (by linarith [hx₀.1]) (by linarith [hx₀.2]))
    have hδ₁ : δ ≤ x₀ - a := (min_le_right R (min (x₀ - a) (b - x₀))).trans (min_le_left _ _)
    have hδ₂ : δ ≤ b - x₀ := (min_le_right R (min (x₀ - a) (b - x₀))).trans (min_le_right _ _)
    have hsymm_eq := eqOn_of_preconnected_of_real_Ioo (convex_ball _ _).isPreconnected
      (hp_ext_an.mono (hballW.trans (hW_sub.trans Set.inter_subset_left))) hconj_an hδ
      (Metric.mem_ball_self hR) fun t ht ↦ by
        have htI : t ∈ Ioo a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
        simp [hp_ext_eq t htI, conj_ofReal]
    intro z hz
    simpa [starRingEnd_self_apply] using hsymm_eq (hsymm_ball hz)
  obtain ⟨r₀, hr₀, G_loc, _, _, hG_loc_an, hG_loc_up, hG_loc_dn⟩ :=
    local_cauchyTransform_extension hp_an hp_nn (hp_ext_an.mono (hballW.trans
      (hW_sub.trans Set.inter_subset_left))) hp_ext_eq hp_ext_conj_loc hν hx₀
      (Metric.mem_ball_self hR) Metric.isOpen_ball
  let r' : ℝ := min R r₀
  have hr' : 0 < r' := lt_min hR hr₀
  have hnorm_half : ‖((r' / 2 : ℝ) : ℂ) * I‖ = r' / 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hr')]
  have hG_agree : Set.EqOn G_ext G_loc (Metric.ball (x₀ : ℂ) r') := by
    have hball_sub_U : Metric.ball (x₀ : ℂ) r' ⊆ U :=
      (Metric.ball_subset_ball (min_le_left R r₀)).trans
        (hballW.trans (hW_sub.trans Set.inter_subset_right))
    have hball_sub_r₀ : Metric.ball (x₀ : ℂ) r' ⊆ Metric.ball (x₀ : ℂ) r₀ :=
      Metric.ball_subset_ball (min_le_right R r₀)
    let z_up : ℂ := (x₀ : ℂ) + ((r' / 2 : ℝ) : ℂ) * I
    have hz_up_mem : z_up ∈ Metric.ball (x₀ : ℂ) r' := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hnorm_half]
      exact half_lt_self hr'
    refine (hG_an.mono hball_sub_U).eqOn_of_preconnected_of_frequently_eq
      (hG_loc_an.mono hball_sub_r₀) (convex_ball _ _).isPreconnected hz_up_mem ?_
    have hop : (Metric.ball (x₀ : ℂ) r' ∩ UpperHalfPlane.upperHalfPlaneSet) ∈ 𝓝 z_up :=
      (Metric.isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet).mem_nhds
        ⟨hz_up_mem, by simp [z_up, half_pos hr']⟩
    refine (Filter.Eventually.frequently (mem_nhdsWithin_of_mem_nhds hop)).mono fun z hz ↦ ?_
    exact (heq hz.2).trans (hG_loc_up ⟨hball_sub_r₀ hz.1, hz.2⟩).symm
  let F_rhs : ℂ → ℂ := fun z ↦
    starRingEnd ℂ (cauchyTransform ν (starRingEnd ℂ z)) - 2 * Real.pi * I * p_ext z
  have hF_rhs_an : AnalyticOnNhd ℂ F_rhs (W ∩ {z : ℂ | z.im < 0}) := by
    have h1 : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (cauchyTransform ν (starRingEnd ℂ z)))
        {z : ℂ | z.im < 0} := fun z hz ↦ by
      have hz_up : starRingEnd ℂ z ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa using neg_pos.mpr hz
      have hct_an : AnalyticAt ℂ (cauchyTransform ν) (starRingEnd ℂ z) :=
        (differentiableOn_cauchyTransform.analyticOnNhd
          UpperHalfPlane.isOpen_upperHalfPlaneSet) _ hz_up
      simpa [Function.comp_def, Complex.star_def, starRingEnd_self_apply] using
        (AnalyticAt.star_star (f := cauchyTransform ν) hct_an)
    exact (h1.mono Set.inter_subset_right).sub
      ((analyticOnNhd_const.mul (hp_ext_an.mono (hW_sub.trans Set.inter_subset_left))).mono
        Set.inter_subset_left)
  have hdn_ball : ((x₀ : ℂ) - ((r' / 2 : ℝ) : ℂ) * I) ∈ Metric.ball (x₀ : ℂ) r' := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_half]
    exact half_lt_self hr'
  have hdn_im : (((x₀ : ℂ) - ((r' / 2 : ℝ) : ℂ) * I)).im < 0 := by simp [half_pos hr']
  have hz_dn : ((x₀ : ℂ) - ((r' / 2 : ℝ) : ℂ) * I) ∈ W ∩ {z : ℂ | z.im < 0} :=
    ⟨hballW (Metric.ball_subset_ball (min_le_left R r₀) hdn_ball), hdn_im⟩
  have h_eq := ((hG_an.mono (hW_sub.trans Set.inter_subset_right)).mono
      Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    hF_rhs_an hW_conn hz_dn ?_
  · intro z hzW hzim
    exact h_eq ⟨hzW, hzim⟩
  · have hop : (Metric.ball (x₀ : ℂ) r' ∩ {z : ℂ | z.im < 0}) ∈
        𝓝 ((x₀ : ℂ) - ((r' / 2 : ℝ) : ℂ) * I) :=
      (Metric.isOpen_ball.inter (isOpen_lt continuous_im continuous_const)).mem_nhds
        ⟨hdn_ball, hdn_im⟩
    refine (Filter.Eventually.frequently (mem_nhdsWithin_of_mem_nhds hop)).mono fun z hz ↦ ?_
    rw [hG_agree hz.1]
    exact hG_loc_dn z (Metric.ball_subset_ball (min_le_right R r₀) hz.1) hz.2

/-- **Schwarz reflection characterization for the Cauchy transform**:
`cauchyTransform ν` extends analytically across `(a, b)` via Schwarz reflection
`G_ext (conj z) = conj (G_ext z)` if and only if `ν (Ioo a b) = 0`. -/
theorem cauchyTransform_schwarzReflection_iff (ν : Measure ℝ) [IsFiniteMeasure ν] {a b : ℝ}
    (hab : a < b) :
    (∃ U : Set ℂ, ∃ G_ext : ℂ → ℂ, IsOpen U ∧ Set.MapsTo (starRingEnd ℂ) U U ∧
        UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo a b) ⊆ U ∧
        AnalyticOnNhd ℂ G_ext U ∧
        Set.EqOn G_ext (cauchyTransform ν) UpperHalfPlane.upperHalfPlaneSet ∧
        ∀ z ∈ U, G_ext (starRingEnd ℂ z) = starRingEnd ℂ (G_ext z)) ↔
      ν (Ioo a b) = 0 := by
  constructor
  · rintro ⟨U, G_ext, hU, _, hsub, hG_an, heq, hsymm⟩
    refine measure_Ioo_eq_zero_of_Icc_null ν hab fun c d hac hcd hdb ↦ ?_
    have hK_sub : Complex.ofReal '' Icc c d ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact hsub (Or.inr ⟨x, ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩, rfl⟩)
    obtain ⟨δ, hδ, hK_cont⟩ := continuousOn_reProdIm_of_isOpen hU hG_an hK_sub
    refine measure_Icc_eq_zero_of_continuousOn_cauchyTransform_im_zero hcd hδ
      (fun z hz ↦ heq hz) hK_cont fun u hu ↦ ?_
    have hself := hsymm (u : ℂ) (hK_sub ⟨u, hu, rfl⟩)
    rw [conj_ofReal] at hself
    have := congrArg Complex.im hself
    simp only [Complex.conj_im] at this
    linarith
  · intro hν0
    let U : Set ℂ := {z : ℂ | z.im ≠ 0} ∪ Complex.re ⁻¹' Ioo a b
    have hU_open : IsOpen U :=
      ((isOpen_ne : IsOpen {x : ℝ | x ≠ 0}).preimage Complex.continuous_im).union
        (isOpen_Ioo.preimage Complex.continuous_re)
    have hU_symm : Set.MapsTo (starRingEnd ℂ) U U := fun z hz ↦ by
      rcases hz with hz_im | hz_re
      · exact Or.inl (by simpa using neg_ne_zero.mpr hz_im)
      · exact Or.inr (by simpa using hz_re)
    have hU_sub : UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo a b) ⊆ U := by
      rintro z (hz_up | ⟨x, hx, rfl⟩)
      · exact Or.inl (ne_of_gt hz_up)
      · exact Or.inr (by simpa using hx)
    refine ⟨U, cauchyTransform ν, hU_open, hU_symm, hU_sub, ?_, fun _ _ ↦ rfl, ?_⟩
    · refine DifferentiableOn.analyticOnNhd ?_ hU_open
      intro z hz
      by_cases hzim : z.im ≠ 0
      · have hd := hasDerivAt_resolventTransform (μ := ν) z (by
          rintro ⟨x, _, hx⟩
          have := congrArg Complex.im hx
          simp only [Complex.coe_algebraMap, Complex.ofReal_im] at this
          exact hzim this.symm)
        rw [show cauchyTransform ν = -resolventTransform ν from funext (cauchyTransform_def ν)]
        exact hd.neg.differentiableAt.differentiableWithinAt
      · push Not at hzim
        have hzre : z.re ∈ Ioo a b := hz.resolve_left (not_not.mpr hzim)
        let r : ℝ := min (z.re - a) (b - z.re)
        have hr : 0 < r := lt_min (by linarith [hzre.1]) (by linarith [hzre.2])
        let c : ℝ := z.re - r
        let d : ℝ := z.re + r
        have hcd : c < d := by dsimp [c, d]; linarith
        have hIoo_sub : Ioo c d ⊆ Ioo a b := fun t ht ↦ by
          have h1 : r ≤ z.re - a := min_le_left _ _
          have h2 : r ≤ b - z.re := min_le_right _ _
          dsimp [c, d] at ht
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hcompl_eq : ν.restrict (Ioo c d)ᶜ = ν := by
          have hsplit := Measure.restrict_add_restrict_compl (μ := ν)
            (measurableSet_Ioo (a := c) (b := d))
          have hzero : ν.restrict (Ioo c d) = 0 :=
            Measure.restrict_eq_zero.mpr (measure_mono_null hIoo_sub hν0)
          rw [hzero, zero_add] at hsplit
          exact hsplit
        have han_ball := analyticOnNhd_cauchyTransform_compl_Ioo ν hcd
        rw [hcompl_eq] at han_ball
        have hz_mem : z ∈ Metric.ball (((c + d) / 2 : ℝ) : ℂ) ((d - c) / 2) := by
          have hz_eq : z = (z.re : ℂ) := Complex.ext rfl hzim
          rw [Metric.mem_ball, dist_eq_norm, hz_eq,
            show ((c + d) / 2 : ℝ) = z.re by dsimp [c, d]; ring,
            show (d - c) / 2 = r by dsimp [c, d]; ring, sub_self, norm_zero]
          exact hr
        exact (han_ball z hz_mem).differentiableAt.differentiableWithinAt
    · intro z _
      by_cases hzim : z.im ≠ 0
      · exact cauchyTransform_conj ν z
      · push Not at hzim
        have hzeq : z = (z.re : ℂ) := Complex.ext rfl hzim
        rw [hzeq, conj_ofReal, cauchyTransform_eq_integral]
        conv_rhs => rw [← integral_conj]
        refine integral_congr_ae (ae_of_all ν fun t ↦ ?_)
        simp only [← Complex.ofReal_sub, ← Complex.ofReal_inv, conj_ofReal]

/-- Pointwise ball criterion for Greenstein's theorem on the Cauchy transform:
`cauchyTransform ν` extends analytically from `ℂ⁺` to an open disc `Metric.ball s r` (`r > 0`)
if and only if `ν.IsAnalyticAt s`. -/
theorem cauchyTransform_analyticAt_iff_isAnalyticAt (ν : Measure ℝ) [IsFiniteMeasure ν] (s : ℝ) :
    (∃ r > (0 : ℝ), ∃ G_ext : ℂ → ℂ,
        AnalyticOnNhd ℂ G_ext (Metric.ball (s : ℂ) r) ∧
        Set.EqOn G_ext (cauchyTransform ν)
          (Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) ↔
      ν.IsAnalyticAt s := by
  constructor
  · rintro ⟨r, hr, G_ext, hGan, hGeq⟩
    have hct_an : AnalyticOnNhd ℂ (cauchyTransform ν) UpperHalfPlane.upperHalfPlaneSet :=
      differentiableOn_cauchyTransform.analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    have hU_sub : UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo (s - r) (s + r)) ⊆
        UpperHalfPlane.upperHalfPlaneSet ∪ Metric.ball (s : ℂ) r :=
      Set.union_subset_union_right _ fun _ ⟨x, hx, hxeq⟩ ↦ by
        subst hxeq
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨p, hp_an, hp_nn, hν⟩ :=
      (greenstein_cauchyTransform_iff ν (by linarith : s - r < s + r)).mp
        ⟨UpperHalfPlane.upperHalfPlaneSet ∪ Metric.ball (s : ℂ) r,
          fun z ↦ if 0 < z.im then cauchyTransform ν z else G_ext z,
          UpperHalfPlane.isOpen_upperHalfPlaneSet.union Metric.isOpen_ball, hU_sub,
          analyticOnNhd_upperHalfPlane_union Metric.isOpen_ball hct_an hGan hGeq,
          fun z hz ↦ by simp [show 0 < z.im from hz]⟩
    rw [Measure.isAnalyticAt_def]
    exact ⟨s - r, s + r, by linarith, by linarith, p, hp_an, hp_nn, hν⟩
  · intro h_an
    rw [Measure.isAnalyticAt_def] at h_an
    rcases h_an with ⟨a, b, has, hsb, p, hp_an, hp_nn, hν⟩
    obtain ⟨U, G_ext, hU_open, hU_sub, hG_an, hG_eq⟩ :=
      (greenstein_cauchyTransform_iff ν (has.trans hsb)).mpr ⟨p, hp_an, hp_nn, hν⟩
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp hU_open (s : ℂ) (hU_sub (Or.inr ⟨s, ⟨has, hsb⟩, rfl⟩))
    exact ⟨r, hr, G_ext, hG_an.mono hball, fun _ hz ↦ hG_eq hz.2⟩

private lemma nevanlinna_eq_sub_cauchyTransform (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a₀ b₀ : ℝ) {z : ℂ} (hz : z.im ≠ 0) :
    (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ =
      (a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * z -
        (1 + z ^ 2) * cauchyTransform ρ z := by
  have hker : ∀ s : ℝ, TauCeti.nevanlinnaKernel z s = z - (1 + z ^ 2) * (z - (s : ℂ))⁻¹ := by
    intro s
    have hne : z - (s : ℂ) ≠ 0 :=
      fun h0 ↦ hz (by simpa [Complex.sub_im] using congrArg Complex.im h0)
    have hne' : (s : ℂ) - z ≠ 0 := by rwa [← neg_ne_zero, neg_sub]
    rw [TauCeti.nevanlinnaKernel_def]
    field_simp [hne, hne']
    ring
  simp_rw [hker]
  rw [integral_sub (integrable_const z)
      ((integrable_inv_sub_of_im_ne_zero ρ hz).const_mul (1 + z ^ 2)),
    integral_const, Complex.real_smul, integral_const_mul, ← cauchyTransform_eq_integral]
  push_cast
  ring

private lemma nevanlinna_analyticOnNhd_upperHalfPlane (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a₀ b₀ : ℝ) :
    AnalyticOnNhd ℂ (fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ)
      UpperHalfPlane.upperHalfPlaneSet := by
  intro z hz
  have hct_an : AnalyticOnNhd ℂ (cauchyTransform ρ) UpperHalfPlane.upperHalfPlaneSet :=
    differentiableOn_cauchyTransform.analyticOnNhd
      UpperHalfPlane.isOpen_upperHalfPlaneSet
  have hrep_an : AnalyticOnNhd ℂ (fun w ↦ (a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * w -
      (1 + w ^ 2) * cauchyTransform ρ w) UpperHalfPlane.upperHalfPlaneSet :=
    (analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub
      ((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).mul hct_an)
  refine (hrep_an z hz).congr ?_
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  exact (nevanlinna_eq_sub_cauchyTransform ρ a₀ b₀ (ne_of_gt hw)).symm

private lemma cauchyTransform_extension_of_nevanlinna (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a₀ b₀ : ℝ) {U : Set ℂ} {F_ext : ℂ → ℂ} (hF_an : AnalyticOnNhd ℂ F_ext U)
    (heq : Set.EqOn F_ext (fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ)
      UpperHalfPlane.upperHalfPlaneSet) :
    ∃ G_ext : ℂ → ℂ, AnalyticOnNhd ℂ G_ext (U \ {-I}) ∧
      Set.EqOn G_ext (cauchyTransform ρ) UpperHalfPlane.upperHalfPlaneSet ∧
      ∀ z : ℂ, z ≠ I → z ≠ -I →
        G_ext z = ((a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * z - F_ext z) / (1 + z ^ 2) := by
  let G_ext : ℂ → ℂ := fun z ↦
    if z = I then cauchyTransform ρ I
    else ((a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * z - F_ext z) / (1 + z ^ 2)
  have h1z_ne : ∀ z : ℂ, z ≠ I → z ≠ -I → 1 + z ^ 2 ≠ 0 := fun z hzI hzne h0 ↦ by
    have hfac : (z - I) * (z + I) = 0 := by
      calc (z - I) * (z + I) = 1 + z ^ 2 := by ring_nf; simp [Complex.I_sq]; ring
        _ = 0 := h0
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact hzI (sub_eq_zero.mp h1)
    · exact hzne (add_eq_zero_iff_eq_neg.mp h2)
  have hG_eq : Set.EqOn G_ext (cauchyTransform ρ) UpperHalfPlane.upperHalfPlaneSet := by
    intro z hz
    have hrep := nevanlinna_eq_sub_cauchyTransform ρ a₀ b₀ (ne_of_gt hz)
    dsimp only [G_ext]
    split_ifs with hzI
    · subst hzI; rfl
    · have hzne : z ≠ -I := fun h0 ↦ by
        change 0 < z.im at hz; rw [h0] at hz; simp at hz; norm_num at hz
      have h1z := h1z_ne z hzI hzne
      rw [heq hz]
      change ((a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * z -
        ((a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ)) / (1 + z ^ 2) =
        cauchyTransform ρ z
      rw [hrep]
      field_simp [h1z]
      ring
  refine ⟨G_ext, ?_, hG_eq, fun z hzI _ ↦ by dsimp only [G_ext]; simp [hzI]⟩
  intro z hz
  by_cases hz_up : z ∈ UpperHalfPlane.upperHalfPlaneSet
  · have hct_an : AnalyticOnNhd ℂ (cauchyTransform ρ) UpperHalfPlane.upperHalfPlaneSet :=
      differentiableOn_cauchyTransform.analyticOnNhd
        UpperHalfPlane.isOpen_upperHalfPlaneSet
    refine (hct_an z hz_up).congr ?_
    filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz_up] with w hw
    exact (hG_eq hw).symm
  · have hzI : z ≠ I := fun h0 ↦ hz_up (by change 0 < z.im; rw [h0]; simp)
    have hzne : z ≠ -I := fun h0 ↦ hz.2 (by simp [h0])
    have hquot : AnalyticOnNhd ℂ
        (fun w ↦ ((a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * w - F_ext w) / (1 + w ^ 2))
        {w : ℂ | w ∈ U ∧ w ≠ I ∧ w ≠ -I} := fun w hw ↦
      (((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).sub
        (hF_an w hw.1)).div (analyticAt_const.add (analyticAt_id.pow 2))
          (h1z_ne w hw.2.1 hw.2.2))
    refine (hquot z ⟨hz.1, hzI, hzne⟩).congr ?_
    filter_upwards [(isOpen_ne : IsOpen {w : ℂ | w ≠ I}).mem_nhds hzI] with w hw
    dsimp only [G_ext]; simp [hw]

/-- **Greenstein's analytic continuation theorem for Nevanlinna functions**:
for a finite Borel measure `ρ` on `ℝ`, `a₀ b₀ : ℝ`, and
`F z = a₀ + b₀ z + ∫ s, (1 + s z) / (s - z) ∂ρ(s)`, `F` extends analytically from `ℂ⁺` across
`(a, b)` iff `ρ.restrict (Ioo a b)` has a nonnegative real-analytic density on `(a, b)`. -/
theorem greenstein_nevanlinna_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a₀ b₀ : ℝ)
    {a b : ℝ} (hab : a < b) :
    let F : ℂ → ℂ := fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ
    (∃ U : Set ℂ, ∃ F_ext : ℂ → ℂ, IsOpen U ∧
        UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo a b) ⊆ U ∧
        AnalyticOnNhd ℂ F_ext U ∧
        Set.EqOn F_ext F UpperHalfPlane.upperHalfPlaneSet) ↔
      (∃ p : ℝ → ℝ, AnalyticOnNhd ℝ p (Ioo a b) ∧ (∀ x ∈ Ioo a b, 0 ≤ p x) ∧
        ρ.restrict (Ioo a b) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  intro F
  constructor
  · rintro ⟨U, F_ext, hU, hsub, hF_an, heq⟩
    obtain ⟨G_ext, hG_an, hG_eq, _⟩ :=
      cauchyTransform_extension_of_nevanlinna ρ a₀ b₀ hF_an heq
    have hU'_sub : UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo a b) ⊆ U \ {-I} := by
      refine fun z hz ↦ ⟨hsub hz, fun h0 ↦ ?_⟩
      simp only [Set.mem_singleton_iff] at h0
      rcases hz with hz_up | ⟨x, _, rfl⟩
      · change 0 < z.im at hz_up; rw [h0] at hz_up; simp at hz_up; norm_num at hz_up
      · have := congrArg Complex.im h0; simp at this
    exact (greenstein_cauchyTransform_iff ρ hab).mp
      ⟨U \ {-I}, G_ext, hU.sdiff isClosed_singleton, hU'_sub, hG_an, hG_eq⟩
  · rintro ⟨p, hp_an, hp_nn, hρ⟩
    obtain ⟨U, G_ext, hU, hsub, hG_an, heq⟩ :=
      (greenstein_cauchyTransform_iff ρ hab).mpr ⟨p, hp_an, hp_nn, hρ⟩
    let F_ext : ℂ → ℂ := fun z ↦
      (a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * z - (1 + z ^ 2) * G_ext z
    refine ⟨U, F_ext, hU, hsub, ?_, ?_⟩
    · exact ((analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub
        ((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).mul hG_an))
    · intro z hz
      dsimp only [F_ext]
      rw [heq hz]
      exact (nevanlinna_eq_sub_cauchyTransform ρ a₀ b₀ (ne_of_gt hz)).symm

/-- **Explicit lower-half-plane continuation formula for a Nevanlinna function**:
when `F_ext` extends `F z = a₀ + b₀ z + ∫ s, (1 + s z) / (s - z) ∂ρ(s)` across `(a, b)` on `U`,
on every open subset `W ⊆ V ∩ U` meeting `Complex.ofReal '' Ioo a b` whose lower half
`W ∩ {z | z.im < 0}` is connected,
`F_ext z = starRingEnd ℂ (F (starRingEnd ℂ z)) + 2 * π * I * (1 + z ^ 2) * p_ext z`. -/
theorem nevanlinna_extension_eq_conj_add (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a₀ b₀ : ℝ)
    {a b : ℝ} {p : ℝ → ℝ} (hp_an : AnalyticOnNhd ℝ p (Ioo a b))
    (hp_nn : ∀ x ∈ Ioo a b, 0 ≤ p x)
    (hρ : ρ.restrict (Ioo a b) = volume.withDensity (fun x ↦ ENNReal.ofReal (p x)))
    {U V W : Set ℂ} {F_ext p_ext : ℂ → ℂ}
    (hF_an : AnalyticOnNhd ℂ F_ext U)
    (heq : Set.EqOn F_ext
      (fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ)
      UpperHalfPlane.upperHalfPlaneSet)
    (hp_ext_an : AnalyticOnNhd ℂ p_ext V)
    (hp_ext_eq : ∀ x ∈ Ioo a b, p_ext (x : ℂ) = (p x : ℂ))
    (hW_open : IsOpen W) (hW_sub : W ⊆ V ∩ U)
    (hW_conn : IsPreconnected (W ∩ {z : ℂ | z.im < 0}))
    (hW_meet : (W ∩ (Complex.ofReal '' Ioo a b)).Nonempty) :
    ∀ z ∈ W, z.im < 0 →
      F_ext z = starRingEnd ℂ ((a₀ : ℂ) + (b₀ : ℂ) * starRingEnd ℂ z +
          ∫ s, TauCeti.nevanlinnaKernel (starRingEnd ℂ z) s ∂ρ) +
        2 * Real.pi * I * (1 + z ^ 2) * p_ext z := by
  let F : ℂ → ℂ := fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ
  obtain ⟨z₀, hz₀W, x₀, hx₀, rfl⟩ := hW_meet
  obtain ⟨R, hR, hballW⟩ := Metric.isOpen_iff.mp hW_open (x₀ : ℂ) hz₀W
  let R' : ℝ := min R (1 / 2)
  have hR' : 0 < R' := lt_min hR (by norm_num)
  have hballW' : Metric.ball (x₀ : ℂ) R' ⊆ W :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hballW
  have hnegI_not : -I ∉ Metric.ball (x₀ : ℂ) R' := fun h ↦ by
    rw [Metric.mem_ball, dist_eq_norm] at h
    have him : (1 : ℝ) ≤ ‖-I - (x₀ : ℂ)‖ := by
      calc (1 : ℝ) = |(-I - (x₀ : ℂ)).im| := by simp
        _ ≤ ‖-I - (x₀ : ℂ)‖ := Complex.abs_im_le_norm _
    linarith [min_le_right R (1 / 2)]
  obtain ⟨G_ext, hG_an, hG_eq, hG_formula⟩ :=
    cauchyTransform_extension_of_nevanlinna ρ a₀ b₀ hF_an heq
  have hball_sub_VU' : Metric.ball (x₀ : ℂ) R' ⊆ V ∩ (U \ {-I}) := fun z hz ↦
    ⟨(hW_sub (hballW' hz)).1, (hW_sub (hballW' hz)).2, fun h0 ↦ hnegI_not (h0 ▸ hz)⟩
  have hconv_lt : Convex ℝ {z : ℂ | z.im < 0} := fun z hz w hw a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, Complex.add_im, Complex.smul_im, smul_eq_mul] at hz hw ⊢
    rcases lt_or_eq_of_le ha with ha_pos | rfl <;> nlinarith
  have hG_dn := cauchyTransform_extension_eq_conj_sub hp_an hp_nn hρ hG_an hG_eq
    hp_ext_an hp_ext_eq Metric.isOpen_ball hball_sub_VU'
    ((convex_ball _ _).inter hconv_lt).isPreconnected
    ⟨(x₀ : ℂ), Metric.mem_ball_self hR', x₀, hx₀, rfl⟩
  let F_rhs : ℂ → ℂ := fun z ↦
    starRingEnd ℂ (F (starRingEnd ℂ z)) + 2 * Real.pi * I * (1 + z ^ 2) * p_ext z
  have hF_rhs_an : AnalyticOnNhd ℂ F_rhs (W ∩ {z : ℂ | z.im < 0}) := by
    have h1 : AnalyticOnNhd ℂ (fun z ↦ starRingEnd ℂ (F (starRingEnd ℂ z)))
        {z : ℂ | z.im < 0} := fun z hz ↦ by
      have hz_up : starRingEnd ℂ z ∈ UpperHalfPlane.upperHalfPlaneSet := by
        simpa using neg_pos.mpr hz
      simpa [Function.comp_def, Complex.star_def, starRingEnd_self_apply] using
        (AnalyticAt.star_star (f := F) (nevanlinna_analyticOnNhd_upperHalfPlane ρ a₀ b₀ _ hz_up))
    exact (h1.mono Set.inter_subset_right).add
      ((analyticOnNhd_const.mul (analyticOnNhd_const.add (analyticOnNhd_id.pow 2))).mul
        (hp_ext_an.mono (hW_sub.trans Set.inter_subset_left)) |>.mono Set.inter_subset_left)
  have hnorm_half : ‖((R' / 2 : ℝ) : ℂ) * I‖ = R' / 2 := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos (half_pos hR')]
  have hdn_ball : ((x₀ : ℂ) - ((R' / 2 : ℝ) : ℂ) * I) ∈ Metric.ball (x₀ : ℂ) R' := by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hnorm_half]
    exact half_lt_self hR'
  have hdn_im : (((x₀ : ℂ) - ((R' / 2 : ℝ) : ℂ) * I)).im < 0 := by simp [half_pos hR']
  have h_eq := ((hF_an.mono (hW_sub.trans Set.inter_subset_right)).mono
      Set.inter_subset_left).eqOn_of_preconnected_of_frequently_eq
    hF_rhs_an hW_conn ⟨hballW' hdn_ball, hdn_im⟩ ?_
  · intro z hzW hzim
    exact h_eq ⟨hzW, hzim⟩
  · have hop : (Metric.ball (x₀ : ℂ) R' ∩ {z : ℂ | z.im < 0}) ∈
        𝓝 ((x₀ : ℂ) - ((R' / 2 : ℝ) : ℂ) * I) :=
      (Metric.isOpen_ball.inter (isOpen_lt continuous_im continuous_const)).mem_nhds
        ⟨hdn_ball, hdn_im⟩
    refine (Filter.Eventually.frequently (mem_nhdsWithin_of_mem_nhds hop)).mono fun z hz ↦ ?_
    have hzI : z ≠ I := fun h0 ↦ by
      have := hz.2; rw [h0] at this; simp at this; norm_num at this
    have hzne : z ≠ -I := fun h0 ↦ hnegI_not (h0 ▸ hz.1)
    have h1z : 1 + z ^ 2 ≠ 0 := fun h0 ↦ by
      have hfac : (z - I) * (z + I) = 0 := by
        calc (z - I) * (z + I) = 1 + z ^ 2 := by ring_nf; simp [Complex.I_sq]; ring
          _ = 0 := h0
      rcases mul_eq_zero.mp hfac with h1 | h2
      · exact hzI (sub_eq_zero.mp h1)
      · exact hzne (add_eq_zero_iff_eq_neg.mp h2)
    have hG_dn_z := hG_dn z hz.1 hz.2
    rw [hG_formula z hzI hzne] at hG_dn_z
    have hF_ext_z : F_ext z = (a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * z -
        (1 + z ^ 2) * (starRingEnd ℂ (cauchyTransform ρ (starRingEnd ℂ z)) -
          2 * Real.pi * I * p_ext z) := by
      have hmul := congrArg (fun w : ℂ ↦ (1 + z ^ 2) * w) hG_dn_z
      rw [mul_div_cancel₀ _ h1z] at hmul
      linear_combination -hmul
    have hconj_rep := congrArg (starRingEnd ℂ)
      (nevanlinna_eq_sub_cauchyTransform ρ a₀ b₀ (z := starRingEnd ℂ z)
        (by simpa using (neg_pos.mpr hz.2).ne'))
    simp only [map_add, map_sub, map_mul, map_one, map_pow, conj_ofReal,
      starRingEnd_self_apply] at hconj_rep
    dsimp only [F_rhs, F]
    rw [hF_ext_z]
    simp only [map_add, map_mul, conj_ofReal, starRingEnd_self_apply]
    linear_combination -hconj_rep

/-- **Schwarz reflection characterization for a Nevanlinna function**:
`F z = a₀ + b₀ z + ∫ s, (1 + s z) / (s - z) ∂ρ(s)` extends analytically across `(a, b)` via
Schwarz reflection `F_ext (conj z) = conj (F_ext z)` if and only if `ρ (Ioo a b) = 0`. -/
theorem nevanlinna_schwarzReflection_iff (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a₀ b₀ : ℝ)
    {a b : ℝ} (hab : a < b) :
    let F : ℂ → ℂ := fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ
    (∃ U : Set ℂ, ∃ F_ext : ℂ → ℂ, IsOpen U ∧ Set.MapsTo (starRingEnd ℂ) U U ∧
        UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo a b) ⊆ U ∧
        AnalyticOnNhd ℂ F_ext U ∧
        Set.EqOn F_ext F UpperHalfPlane.upperHalfPlaneSet ∧
        ∀ z ∈ U, F_ext (starRingEnd ℂ z) = starRingEnd ℂ (F_ext z)) ↔
      ρ (Ioo a b) = 0 := by
  intro F
  constructor
  · rintro ⟨U, F_ext, hU, _, hsub, hF_an, heq, hsymm⟩
    refine measure_Ioo_eq_zero_of_Icc_null ρ hab fun c d hac hcd hdb ↦ ?_
    have hK_sub : Complex.ofReal '' Icc c d ⊆ U := by
      rintro _ ⟨x, hx, rfl⟩
      exact hsub (Or.inr ⟨x, ⟨hac.trans_le hx.1, hx.2.trans_lt hdb⟩, rfl⟩)
    obtain ⟨δ, hδ, hK_cont⟩ := continuousOn_reProdIm_of_isOpen hU hF_an hK_sub
    refine TauCeti.measure_Icc_eq_zero_of_eq_nevanlinnaKernel_add (F := F_ext)
      (beta := b₀) (c := a₀) (fun z hz ↦ by rw [heq hz]; dsimp only [F]; ring)
      hcd hδ hK_cont fun u hu ↦ ?_
    have hself := hsymm (u : ℂ) (hK_sub ⟨u, hu, rfl⟩)
    rw [conj_ofReal] at hself
    have := congrArg Complex.im hself
    simp only [Complex.conj_im] at this
    linarith
  · intro hρ0
    obtain ⟨U, G_ext, hU, hU_symm, hU_sub, hG_an, hG_eq, hG_symm⟩ :=
      (cauchyTransform_schwarzReflection_iff ρ hab).mpr hρ0
    let F_ext : ℂ → ℂ := fun z ↦
      (a₀ : ℂ) + ((b₀ + ρ.real Set.univ : ℝ) : ℂ) * z - (1 + z ^ 2) * G_ext z
    refine ⟨U, F_ext, hU, hU_symm, hU_sub, ?_, ?_, ?_⟩
    · exact ((analyticOnNhd_const.add (analyticOnNhd_const.mul analyticOnNhd_id)).sub
        ((analyticOnNhd_const.add (analyticOnNhd_id.pow 2)).mul hG_an))
    · intro z hz
      dsimp only [F_ext]
      rw [hG_eq hz]
      exact (nevanlinna_eq_sub_cauchyTransform ρ a₀ b₀ (ne_of_gt hz)).symm
    · intro z hz
      dsimp only [F_ext]
      rw [hG_symm z hz, map_sub, map_add, map_mul, map_mul, map_add, map_one, map_pow,
        conj_ofReal, conj_ofReal]

/-- Pointwise ball criterion for Greenstein's theorem on Nevanlinna functions:
`F z = a₀ + b₀ z + ∫ s, (1 + s z) / (s - z) ∂ρ(s)` extends analytically from `ℂ⁺` to an open
disc `Metric.ball s r` (`r > 0`) if and only if `ρ.IsAnalyticAt s`. -/
theorem nevanlinna_analyticAt_iff_isAnalyticAt (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a₀ b₀ s : ℝ) :
    let F : ℂ → ℂ := fun z ↦ (a₀ : ℂ) + (b₀ : ℂ) * z + ∫ t, TauCeti.nevanlinnaKernel z t ∂ρ
    (∃ r > (0 : ℝ), ∃ F_ext : ℂ → ℂ,
        AnalyticOnNhd ℂ F_ext (Metric.ball (s : ℂ) r) ∧
        Set.EqOn F_ext F (Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) ↔
      ρ.IsAnalyticAt s := by
  intro F
  constructor
  · rintro ⟨r, hr, F_ext, hFan, hFeq⟩
    have hU_sub : UpperHalfPlane.upperHalfPlaneSet ∪ (Complex.ofReal '' Ioo (s - r) (s + r)) ⊆
        UpperHalfPlane.upperHalfPlaneSet ∪ Metric.ball (s : ℂ) r :=
      Set.union_subset_union_right _ fun _ ⟨x, hx, hxeq⟩ ↦ by
        subst hxeq
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    obtain ⟨p, hp_an, hp_nn, hρ⟩ :=
      (greenstein_nevanlinna_iff ρ a₀ b₀ (by linarith : s - r < s + r)).mp
        ⟨UpperHalfPlane.upperHalfPlaneSet ∪ Metric.ball (s : ℂ) r,
          fun z ↦ if 0 < z.im then F z else F_ext z,
          UpperHalfPlane.isOpen_upperHalfPlaneSet.union Metric.isOpen_ball, hU_sub,
          analyticOnNhd_upperHalfPlane_union Metric.isOpen_ball
            (nevanlinna_analyticOnNhd_upperHalfPlane ρ a₀ b₀) hFan hFeq,
          fun z hz ↦ by simp [show 0 < z.im from hz]; rfl⟩
    rw [Measure.isAnalyticAt_def]
    exact ⟨s - r, s + r, by linarith, by linarith, p, hp_an, hp_nn, hρ⟩
  · intro h_an
    rw [Measure.isAnalyticAt_def] at h_an
    rcases h_an with ⟨a, b, has, hsb, p, hp_an, hp_nn, hρ⟩
    obtain ⟨U, F_ext, hU_open, hU_sub, hF_an, hF_eq⟩ :=
      (greenstein_nevanlinna_iff ρ a₀ b₀ (has.trans hsb)).mpr ⟨p, hp_an, hp_nn, hρ⟩
    obtain ⟨r, hr, hball⟩ :=
      Metric.isOpen_iff.mp hU_open (s : ℂ) (hU_sub (Or.inr ⟨s, ⟨has, hsb⟩, rfl⟩))
    exact ⟨r, hr, F_ext, hF_an.mono hball, fun _ hz ↦ hF_eq hz.2⟩

/-! ### Isolated-pole dichotomy -/

private lemma cauchyTransform_eq_atom_add_compl (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    cauchyTransform μ z =
      (μ.real {s} : ℂ) / (z - (s : ℂ)) + cauchyTransform (μ.restrict {s}ᶜ) z := by
  have hsplit : μ = μ.restrict {s} + μ.restrict {s}ᶜ :=
    (Measure.restrict_add_restrict_compl (measurableSet_singleton s)).symm
  have hatom : cauchyTransform (μ.restrict {s}) z = (μ.real {s} : ℂ) / (z - (s : ℂ)) := by
    rw [cauchyTransform_eq_integral, Measure.restrict_singleton, integral_smul_measure,
      integral_dirac, Complex.real_smul, Measure.real_def, div_eq_mul_inv]
  conv_lhs => rw [hsplit, cauchyTransform_add_measure hz, hatom]

private lemma tendsto_mul_cauchyTransform_nhdsGT (μ : Measure ℝ) [IsFiniteMeasure μ] (s : ℝ) :
    Tendsto (fun η : ℝ ↦ (η : ℂ) * cauchyTransform μ ((s : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 (-I * (μ.real {s} : ℂ))) := by
  have hint_lim : Tendsto
      (fun η : ℝ ↦ ∫ t : ℝ, (η : ℂ) * ((s : ℂ) + (η : ℂ) * I - (t : ℂ))⁻¹ ∂μ)
      (𝓝[>] 0) (𝓝 (∫ t : ℝ, Set.indicator {s} (fun _ ↦ -I) t ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ ?_
      (integrable_const 1) ?_
    · exact Eventually.of_forall fun η ↦ ((continuous_const.sub
        Complex.continuous_ofReal).measurable.inv.const_mul (η : ℂ)).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      refine ae_of_all μ fun t ↦ ?_
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hη, ← div_eq_mul_inv]
      have him : η ≤ ‖(s : ℂ) + (η : ℂ) * I - (t : ℂ)‖ := by
        calc η = |((s : ℂ) + (η : ℂ) * I - (t : ℂ)).im| := by simp [abs_of_pos hη]
          _ ≤ ‖(s : ℂ) + (η : ℂ) * I - (t : ℂ)‖ := Complex.abs_im_le_norm _
      exact (div_le_one (lt_of_lt_of_le hη him)).mpr him
    · refine ae_of_all μ fun t ↦ ?_
      by_cases hts : t = s
      · subst hts
        rw [Set.indicator_of_mem (Set.mem_singleton t)]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
        have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.ne'
        rw [add_sub_cancel_left]
        field_simp [hηc, Complex.I_ne_zero]
        rw [I_sq]; ring
      · rw [Set.indicator_of_notMem (by simpa using hts)]
        have hne : (s : ℂ) - (t : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne (Ne.symm hts))
        have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
          (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
        have hden : Tendsto (fun η : ℝ ↦ ((s : ℂ) + (η : ℂ) * I - (t : ℂ))⁻¹)
            (𝓝[>] 0) (𝓝 ((s : ℂ) - (t : ℂ))⁻¹) := by
          refine Tendsto.inv₀ ?_ hne
          simpa using (tendsto_const_nhds.add (hη.mul tendsto_const_nhds)).sub tendsto_const_nhds
        simpa using hη.mul hden
  have heq_ind : ∫ t : ℝ, Set.indicator {s} (fun _ ↦ -I) t ∂μ = -I * (μ.real {s} : ℂ) := by
    rw [integral_indicator (measurableSet_singleton s), setIntegral_const, Complex.real_smul]
    ring
  rw [heq_ind] at hint_lim
  refine hint_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η _
  rw [cauchyTransform_eq_integral, ← integral_const_mul]

/-- If `cauchyTransform μ` has a simple pole `c / (z - s) + h z` on `ball s r ∩ ℂ⁺` with `h`
analytic on `ball s r`, then the residue `c` equals `μ.real {s}`. -/
theorem cauchyTransform_simplePole_atom (μ : Measure ℝ) [IsFiniteMeasure μ] {s r : ℝ}
    (hr : 0 < r) {c : ℂ} {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h (Metric.ball (s : ℂ) r))
    (hrep : ∀ z ∈ Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet,
      cauchyTransform μ z = c / (z - (s : ℂ)) + h z) :
    c = (μ.real {s} : ℂ) := by
  have harg : Tendsto (fun η : ℝ ↦ (s : ℂ) + (η : ℂ) * I) (𝓝[>] 0) (𝓝 (s : ℂ)) := by
    have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    simpa using tendsto_const_nhds.add (hη.mul tendsto_const_nhds)
  have hlim₁ : Tendsto (fun η : ℝ ↦ (η : ℂ) * cauchyTransform μ ((s : ℂ) + (η : ℂ) * I))
      (𝓝[>] 0) (𝓝 (-I * c)) := by
    have h1 : Tendsto (fun η : ℝ ↦ -I * c + (η : ℂ) * h ((s : ℂ) + (η : ℂ) * I))
        (𝓝[>] 0) (𝓝 (-I * c)) := by
      have hη : Tendsto (fun η : ℝ ↦ (η : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℂ)) :=
        (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
      have hh_lim := (hh (s : ℂ) (Metric.mem_ball_self hr)).continuousAt.tendsto.comp harg
      simpa using tendsto_const_nhds.add (hη.mul hh_lim)
    refine h1.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with η hη
    have hz_ball : ((s : ℂ) + (η : ℂ) * I) ∈ Metric.ball (s : ℂ) r := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos hη.1]
      exact hη.2
    have hz_up : ((s : ℂ) + (η : ℂ) * I) ∈ UpperHalfPlane.upperHalfPlaneSet := by
      change 0 < ((s : ℂ) + (η : ℂ) * I).im; simp [hη.1]
    rw [hrep _ ⟨hz_ball, hz_up⟩, mul_add, add_sub_cancel_left]
    have hηc : (η : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hη.1.ne'
    rw [show (η : ℂ) * (c / ((η : ℂ) * I)) = -I * c by
      field_simp [hηc, Complex.I_ne_zero]; rw [I_sq]; ring]
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero)
    (tendsto_nhds_unique hlim₁ (tendsto_mul_cauchyTransform_nhdsGT μ s))

/-- Mutual exclusivity in the isolated-pole dichotomy: `cauchyTransform μ` cannot both extend
analytically across `s` and have a nonzero simple pole `c / (z - s) + h z` on `ℂ⁺` near `s`. -/
theorem cauchyTransform_dichotomy_not_both (μ : Measure ℝ) (s : ℝ) :
    ¬ ((∃ r > (0 : ℝ), ∃ G_ext : ℂ → ℂ,
          AnalyticOnNhd ℂ G_ext (Metric.ball (s : ℂ) r) ∧
          Set.EqOn G_ext (cauchyTransform μ)
            (Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) ∧
        (∃ r > (0 : ℝ), ∃ c : ℂ, c ≠ 0 ∧ ∃ h : ℂ → ℂ,
          AnalyticOnNhd ℂ h (Metric.ball (s : ℂ) r) ∧
          ∀ z ∈ Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet,
            cauchyTransform μ z = c / (z - (s : ℂ)) + h z)) := by
  rintro ⟨⟨r₁, hr₁, G_ext, hGan, hGeq⟩, ⟨r₂, hr₂, c, hc, h, hhan, hhrep⟩⟩
  let r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let φ : ℂ → ℂ := fun z ↦ (z - (s : ℂ)) * (G_ext z - h z)
  have hφ_an : AnalyticOnNhd ℂ φ (Metric.ball (s : ℂ) r) :=
    (analyticOnNhd_id.sub analyticOnNhd_const).mul
      ((hGan.mono (Metric.ball_subset_ball (min_le_left _ _))).sub
        (hhan.mono (Metric.ball_subset_ball (min_le_right _ _))))
  let z_up : ℂ := (s : ℂ) + ((r / 2 : ℝ) : ℂ) * I
  have hz_up_mem : z_up ∈ Metric.ball (s : ℂ) r := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Complex.norm_I, mul_one, Real.norm_eq_abs, abs_of_pos (half_pos hr)]
    exact half_lt_self hr
  have hop : (Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet) ∈ 𝓝 z_up :=
    (Metric.isOpen_ball.inter UpperHalfPlane.isOpen_upperHalfPlaneSet).mem_nhds
      ⟨hz_up_mem, by simp [z_up, half_pos hr]⟩
  have h_eq := hφ_an.eqOn_of_preconnected_of_frequently_eq (analyticOnNhd_const (v := c))
    (convex_ball _ _).isPreconnected hz_up_mem
    ((Filter.Eventually.frequently (mem_nhdsWithin_of_mem_nhds hop)).mono fun z hz ↦ by
      have hz1 : z ∈ Metric.ball (s : ℂ) r₁ ∩ UpperHalfPlane.upperHalfPlaneSet :=
        ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
      have hz2 : z ∈ Metric.ball (s : ℂ) r₂ ∩ UpperHalfPlane.upperHalfPlaneSet :=
        ⟨Metric.ball_subset_ball (min_le_right _ _) hz.1, hz.2⟩
      have hne : z - (s : ℂ) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith [show 0 < z.im from hz.2]
      dsimp only [φ]
      rw [hGeq hz1, hhrep z hz2]
      field_simp [hne]; ring)
  have h0 := h_eq (Metric.mem_ball_self hr)
  dsimp only [φ] at h0
  rw [sub_self, zero_mul] at h0
  exact hc h0.symm

/-- **Isolated-pole dichotomy**:
a finite Borel measure `μ` on `ℝ` is meromorphic at `s` (`μ.IsMeromorphicAt s`) if and only if
either `(1)` `cauchyTransform μ` extends analytically to `Metric.ball (s : ℂ) r` (which holds
iff `μ {s} = 0 ∧ μ.IsAnalyticAt s`), or `(2)` `cauchyTransform μ` has a simple pole
`c / (z - s) + h z` (`c ≠ 0`) on `Metric.ball (s : ℂ) r ∩ ℂ⁺` (in which case `0 < μ {s}`,
`c = μ.real {s}`, and `s` is an isolated atom of `μ`). The two cases are mutually exclusive. -/
theorem isMeromorphicAt_iff_cauchyTransform_dichotomy (μ : Measure ℝ) [IsFiniteMeasure μ]
    (s : ℝ) :
    μ.IsMeromorphicAt s ↔
      (∃ r > (0 : ℝ), ∃ G_ext : ℂ → ℂ,
          AnalyticOnNhd ℂ G_ext (Metric.ball (s : ℂ) r) ∧
          Set.EqOn G_ext (cauchyTransform μ)
            (Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) ∨
        (∃ r > (0 : ℝ), ∃ c : ℂ, c ≠ 0 ∧ ∃ h : ℂ → ℂ,
          AnalyticOnNhd ℂ h (Metric.ball (s : ℂ) r) ∧
          ∀ z ∈ Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet,
            cauchyTransform μ z = c / (z - (s : ℂ)) + h z) := by
  rw [Measure.isMeromorphicAt_iff_restrict_compl_singleton,
    ← cauchyTransform_analyticAt_iff_isAnalyticAt (μ.restrict {s}ᶜ) s]
  constructor
  · rintro ⟨r, hr, h, hhan, hheq⟩
    by_cases hs0 : μ {s} = 0
    · refine Or.inl ⟨r, hr, h, hhan, fun z hz ↦ ?_⟩
      rw [hheq hz, cauchyTransform_eq_atom_add_compl μ s (ne_of_gt hz.2),
        Measure.real_def, hs0, ENNReal.toReal_zero, Complex.ofReal_zero, zero_div, zero_add]
    · refine Or.inr ⟨r, hr, (μ.real {s} : ℂ), ?_, h, hhan, fun z hz ↦ ?_⟩
      · exact Complex.ofReal_ne_zero.mpr fun h0 ↦
          hs0 ((measureReal_eq_zero_iff (measure_ne_top μ {s})).mp h0)
      · rw [cauchyTransform_eq_atom_add_compl μ s (ne_of_gt hz.2), ← hheq hz]
  · rintro (⟨r, hr, G_ext, hGan, hGeq⟩ | ⟨r, hr, c, hc, h, hhan, hhrep⟩)
    · have hμ_an : μ.IsAnalyticAt s := (cauchyTransform_analyticAt_iff_isAnalyticAt μ s).mp
        ⟨r, hr, G_ext, hGan, hGeq⟩
      have hs0 : μ {s} = 0 := hμ_an.measure_singleton_eq_zero
      refine ⟨r, hr, G_ext, hGan, fun z hz ↦ ?_⟩
      rw [hGeq hz, cauchyTransform_eq_atom_add_compl μ s (ne_of_gt hz.2),
        Measure.real_def, hs0, ENNReal.toReal_zero, Complex.ofReal_zero, zero_div, zero_add]
    · have hc_eq := cauchyTransform_simplePole_atom μ hr hhan hhrep
      refine ⟨r, hr, h, hhan, fun z hz ↦ ?_⟩
      have heq := hhrep z hz
      rw [cauchyTransform_eq_atom_add_compl μ s (ne_of_gt hz.2), hc_eq] at heq
      exact add_left_cancel heq.symm

/-- Conditional Lebesgue-decomposition version of the isolated-pole dichotomy: if on some open
interval `(a, b) ∋ s`, `(μ.restrict (Ioo a b)).singularPart volume = μ {s} • Measure.dirac s`,
then `μ.rnDeriv volume` agrees `volume`-a.e. near `s` with a real-analytic function if and only
if the Cauchy transform dichotomy holds at `s`. -/
theorem exists_analyticOnNhd_rnDeriv_iff_cauchyTransform_dichotomy (μ : Measure ℝ)
    [IsFiniteMeasure μ] {a b s : ℝ} (has : a < s) (hsb : s < b)
    (hsing : (μ.restrict (Ioo a b)).singularPart volume = μ {s} • Measure.dirac s) :
    (∃ a' b' : ℝ, a' < s ∧ s < b' ∧ ∃ p : ℝ → ℝ, AnalyticOnNhd ℝ p (Ioo a' b') ∧
        ∀ᵐ x ∂(volume.restrict (Ioo a' b')), (μ.rnDeriv volume x).toReal = p x) ↔
      (∃ r > (0 : ℝ), ∃ G_ext : ℂ → ℂ,
          AnalyticOnNhd ℂ G_ext (Metric.ball (s : ℂ) r) ∧
          Set.EqOn G_ext (cauchyTransform μ)
            (Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet)) ∨
        (∃ r > (0 : ℝ), ∃ c : ℂ, c ≠ 0 ∧ ∃ h : ℂ → ℂ,
          AnalyticOnNhd ℂ h (Metric.ball (s : ℂ) r) ∧
          ∀ z ∈ Metric.ball (s : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet,
            cauchyTransform μ z = c / (z - (s : ℂ)) + h z) := by
  rw [← isMeromorphicAt_iff_cauchyTransform_dichotomy μ s,
    Measure.isMeromorphicAt_iff_lebesgue_decomposition]
  constructor
  · rintro ⟨a', b', ha's, hsb', p, hp, hrn⟩
    let a'' : ℝ := max a a'
    let b'' : ℝ := min b b'
    have ha''s : a'' < s := max_lt has ha's
    have hsb'' : s < b'' := lt_min hsb hsb'
    have hsub1 : Ioo a'' b'' ⊆ Ioo a b := fun x hx ↦
      ⟨(le_max_left a a').trans_lt hx.1, hx.2.trans_le (min_le_left b b')⟩
    have hsub2 : Ioo a'' b'' ⊆ Ioo a' b' := fun x hx ↦
      ⟨(le_max_right a a').trans_lt hx.1, hx.2.trans_le (min_le_right b b')⟩
    have hsing'' : (μ.restrict (Ioo a'' b'')).singularPart volume = μ {s} • Measure.dirac s := by
      let ν := μ.restrict (Ioo a b)
      have hdecomp : ν = μ {s} • Measure.dirac s + volume.withDensity (ν.rnDeriv volume) := by
        rw [← hsing]
        exact (Measure.singularPart_add_rnDeriv ν volume).symm
      have hres_eq : μ.restrict (Ioo a'' b'') = ν.restrict (Ioo a'' b'') := by
        dsimp only [ν]
        rw [Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hsub1]
      have hdir_res : (μ {s} • Measure.dirac s).restrict (Ioo a'' b'') =
          μ {s} • Measure.dirac s := by
        rw [Measure.restrict_smul, Measure.restrict_eq_self_of_ae_mem]
        simp [ha''s, hsb'']
      have hres_decomp : μ.restrict (Ioo a'' b'') = μ {s} • Measure.dirac s +
          volume.withDensity ((Ioo a'' b'').indicator (ν.rnDeriv volume)) := by
        rw [hres_eq]
        conv_lhs => rw [hdecomp]
        rw [Measure.restrict_add, hdir_res, restrict_withDensity measurableSet_Ioo]
        congr 1
        refine Measure.ext fun A hA ↦ ?_
        rw [withDensity_apply _ hA, withDensity_apply _ hA,
          Measure.restrict_restrict hA, ← lintegral_indicator (hA.inter measurableSet_Ioo),
          ← lintegral_indicator hA]
        congr 1; ext x
        by_cases hxA : x ∈ A <;> by_cases hxI : x ∈ Ioo a'' b'' <;> simp [hxA, hxI]
      have hmeas : Measurable ((Ioo a'' b'').indicator (ν.rnDeriv volume)) :=
        (Measure.measurable_rnDeriv ν volume).indicator measurableSet_Ioo
      have hmut : (μ {s} • Measure.dirac s) ⟂ₘ volume :=
        ⟨{s}ᶜ, (measurableSet_singleton s).compl, by simp, by simp⟩
      exact (Measure.eq_singularPart hmeas hmut hres_decomp).symm
    refine ⟨a'', b'', ha''s, hsb'', hsing'', p, hp.mono hsub2, ?_⟩
    rw [ae_restrict_iff' measurableSet_Ioo] at hrn ⊢
    filter_upwards [hrn] with x hx hxI
    exact hx (hsub2 hxI)
  · rintro ⟨a', b', ha's, hsb', _, p, hp, hrn⟩
    exact ⟨a', b', ha's, hsb', p, hp, hrn⟩

/-! ### Sharp analyticity at infinity -/

private lemma nevanlinna_inv_eq (ρ : Measure ℝ) [IsFiniteMeasure ρ] (a₀ : ℝ)
    {z : ℂ} (hz : z.im ≠ 0) :
    (a₀ : ℂ) + ∫ s, TauCeti.nevanlinnaKernel (1 / z) s ∂ρ =
      (a₀ : ℂ) - (ρ.real {0} : ℂ) * z -
        ∫ u, TauCeti.nevanlinnaKernel z u ∂((ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv) := by
  have hz0 : z ≠ 0 := fun h0 ↦ hz (by simp [h0])
  have hinv_im : (1 / z).im ≠ 0 := by
    rw [one_div, Complex.inv_im]
    exact div_ne_zero (neg_ne_zero.mpr hz) (Complex.normSq_pos.mpr hz0).ne'
  have hsplit : ρ = ρ.restrict {0} + ρ.restrict {(0 : ℝ)}ᶜ :=
    (Measure.restrict_add_restrict_compl (measurableSet_singleton 0)).symm
  have hint_res : ∀ S : Set ℝ, Integrable (TauCeti.nevanlinnaKernel (1 / z)) (ρ.restrict S) :=
    fun S ↦ (.of_bound (TauCeti.continuous_nevanlinnaKernel hinv_im).aestronglyMeasurable
      (‖1 / z‖ + (1 + ‖1 / z‖ ^ 2) / |(1 / z).im|) (.of_forall fun x ↦ by
        have hne : (x : ℂ) - 1 / z ≠ 0 := fun h0 ↦ hinv_im (by
          have h := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.ofReal_im, zero_sub] at h
          exact neg_eq_zero.mp h)
        have him : |(1 / z).im| ≤ ‖(x : ℂ) - 1 / z‖ := by
          simpa using Complex.abs_im_le_norm ((x : ℂ) - 1 / z)
        have h1 : ‖1 + (1 / z) ^ 2‖ ≤ 1 + ‖1 / z‖ ^ 2 :=
          (norm_add_le _ _).trans (by rw [norm_one, norm_pow])
        calc ‖TauCeti.nevanlinnaKernel (1 / z) x‖
            = ‖1 / z + (1 + (1 / z) ^ 2) / ((x : ℂ) - 1 / z)‖ := by
              rw [TauCeti.nevanlinnaKernel_eq_add_div hne]
          _ ≤ ‖1 / z‖ + ‖(1 + (1 / z) ^ 2) / ((x : ℂ) - 1 / z)‖ := norm_add_le _ _
          _ = ‖1 / z‖ + ‖1 + (1 / z) ^ 2‖ / ‖(x : ℂ) - 1 / z‖ := by
              rw [norm_div (1 + (1 / z) ^ 2)]
          _ ≤ ‖1 / z‖ + (1 + ‖1 / z‖ ^ 2) / |(1 / z).im| :=
              add_le_add_right (div_le_div₀ (by positivity) h1 (abs_pos.mpr hinv_im) him)
                ‖1 / z‖))
  have hatom :
      ∫ s, TauCeti.nevanlinnaKernel (1 / z) s ∂(ρ.restrict {0}) = -(ρ.real {0} : ℂ) * z := by
    rw [Measure.restrict_singleton, integral_smul_measure, integral_dirac, Complex.real_smul,
      Measure.real_def, TauCeti.nevanlinnaKernel_def]
    simp only [Complex.ofReal_zero, zero_mul, add_zero, zero_sub]
    field_simp [hz0]
  have hcompl : ∫ s, TauCeti.nevanlinnaKernel (1 / z) s ∂(ρ.restrict {(0 : ℝ)}ᶜ) =
      -∫ u, TauCeti.nevanlinnaKernel z u ∂((ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv) := by
    rw [integral_map measurable_inv.aemeasurable
      (TauCeti.continuous_nevanlinnaKernel hz).aestronglyMeasurable, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (measurableSet_singleton (0 : ℝ)).compl] with s hs
    have hs0 : s ≠ 0 := by simpa using hs
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0
    have hden1 : (s : ℂ) - 1 / z ≠ 0 := fun h0 ↦ hinv_im (by
      have h := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub] at h
      exact neg_eq_zero.mp h)
    have hden2 : ((s⁻¹ : ℝ) : ℂ) - z ≠ 0 := fun h0 ↦ hz (by
      have h := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.ofReal_im, zero_sub] at h
      exact neg_eq_zero.mp h)
    simp only [TauCeti.nevanlinnaKernel_def, Complex.ofReal_inv]
    field_simp [hz0, hsC, hden1, hden2]
    rw [show (s : ℂ) * z - 1 = -(1 - (s : ℂ) * z) by ring, div_neg]
    ring
  conv_lhs => rw [hsplit]
  rw [integral_add_measure (hint_res {0}) (hint_res {(0 : ℝ)}ᶜ), hatom, hcompl]
  ring

/-- **Sharp analyticity criterion at `∞`**:
for a finite Borel measure `ρ` on `ℝ`, `a₀ : ℝ`, and
`F z = a₀ + ∫ s, (1 + s z) / (s - z) ∂ρ(s)`, the map `z ↦ F (1 / z)` on `ℂ⁻` extends
analytically to an open disc `Metric.ball 0 r` (`r > 0`) if and only if `ρ.IsAnalyticAtInfty`. -/
theorem nevanlinna_inv_analyticAt_zero_iff_isAnalyticAtInfty (ρ : Measure ℝ) [IsFiniteMeasure ρ]
    (a₀ : ℝ) :
    let F : ℂ → ℂ := fun z ↦ (a₀ : ℂ) + ∫ s, TauCeti.nevanlinnaKernel z s ∂ρ
    (∃ r > (0 : ℝ), ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, z.im < 0 → G z = F (1 / z)) ↔
      ρ.IsAnalyticAtInfty := by
  intro F
  let σ : Measure ℝ := (ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv
  have hσ_fin : IsFiniteMeasure σ :=
    ⟨by rw [Measure.map_apply measurable_inv MeasurableSet.univ, Set.preimage_univ]
        exact measure_lt_top _ _⟩
  have hσ_equiv := nevanlinna_analyticAt_iff_isAnalyticAt σ (-a₀) (ρ.real {0}) 0
  dsimp only at hσ_equiv
  rw [Measure.isAnalyticAtInfty_def, ← hσ_equiv]
  have hsymm_ball : ∀ r : ℝ, Set.MapsTo (starRingEnd ℂ) (Metric.ball (0 : ℂ) r)
      (Metric.ball (0 : ℂ) r) := fun r z hz ↦ by
    simpa [Metric.mem_ball, Complex.dist_eq, norm_conj] using hz
  have hstar_an : ∀ {r : ℝ} {f : ℂ → ℂ}, AnalyticOnNhd ℂ f (Metric.ball (0 : ℂ) r) →
      AnalyticOnNhd ℂ (fun z ↦ -starRingEnd ℂ (f (starRingEnd ℂ z))) (Metric.ball (0 : ℂ) r) := by
    intro r f hf z hz
    have hf_at := hf (starRingEnd ℂ z) (hsymm_ball r hz)
    have h_st : AnalyticAt ℂ (fun x ↦ starRingEnd ℂ (f (starRingEnd ℂ x))) z := by
      simpa [Function.comp_def, Complex.star_def] using AnalyticAt.star_star (f := f) hf_at
    exact h_st.neg
  have hconj_int : ∀ z : ℂ,
      starRingEnd ℂ (∫ u, TauCeti.nevanlinnaKernel (starRingEnd ℂ z) u ∂σ) =
        ∫ u, TauCeti.nevanlinnaKernel z u ∂σ := by
    intro z
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all σ fun u ↦ ?_)
    simp only [TauCeti.nevanlinnaKernel_def, map_div₀, map_add, map_sub, map_one, map_mul,
      conj_ofReal, starRingEnd_self_apply]
  constructor
  · rintro ⟨r, hr, G, hGan, hGeq⟩
    refine ⟨r, hr, fun z ↦ -starRingEnd ℂ (G (starRingEnd ℂ z)), hstar_an hGan, ?_⟩
    intro z hz
    have hzw : (starRingEnd ℂ z).im < 0 := by simpa using neg_neg_iff_pos.mpr hz.2
    have hGw := hGeq (starRingEnd ℂ z) (hsymm_ball r hz.1) hzw
    have hrep := nevanlinna_inv_eq ρ a₀ (z := starRingEnd ℂ z) (by simpa using hzw.ne)
    change _ = (a₀ : ℂ) - (ρ.real {0} : ℂ) * starRingEnd ℂ z -
      ∫ u, TauCeti.nevanlinnaKernel (starRingEnd ℂ z) u ∂σ at hrep
    dsimp only [F] at hGw ⊢
    rw [hGw, hrep]
    simp only [map_sub, map_mul, conj_ofReal, starRingEnd_self_apply, hconj_int z]
    push_cast
    ring
  · rintro ⟨r, hr, H, hHan, hHeq⟩
    refine ⟨r, hr, fun z ↦ -starRingEnd ℂ (H (starRingEnd ℂ z)), hstar_an hHan, ?_⟩
    intro z hz hzim
    have hz_up : starRingEnd ℂ z ∈ Metric.ball (0 : ℂ) r ∩ UpperHalfPlane.upperHalfPlaneSet :=
      ⟨hsymm_ball r hz, by simpa using neg_pos.mpr hzim⟩
    have hHw := hHeq hz_up
    have hrep := nevanlinna_inv_eq ρ a₀ hzim.ne
    dsimp only [F]
    rw [hHw, hrep]
    simp only [map_add, map_mul, conj_ofReal, starRingEnd_self_apply, hconj_int z]
    push_cast
    ring

/-- **Sharpness counterexample for analyticity at `∞`**:
there exists a finite Borel measure `ρ` on `ℝ` that is *weakly analytic at `∞`* (`|t| ^ (-3)`
outside `[-1, 1]`), yet NOT analytic at `∞` (`¬ ρ.IsAnalyticAtInfty`), and for any `a₀ : ℝ`,
`z ↦ F (1 / z)` does NOT extend analytically to any neighborhood of `0` (disproving the naive
converse to the analyticity criterion at `∞` under `IsWeaklyAnalyticAtInfty` alone). -/
theorem exists_isWeaklyAnalyticAtInfty_not_isAnalyticAtInfty :
    ∃ ρ : Measure ℝ, IsFiniteMeasure ρ ∧ ρ.IsWeaklyAnalyticAtInfty ∧ ¬ ρ.IsAnalyticAtInfty ∧
      ∀ a₀ : ℝ, ¬ (∃ r > (0 : ℝ), ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (Metric.ball (0 : ℂ) r) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) r, z.im < 0 →
          G z = (a₀ : ℂ) + ∫ s, TauCeti.nevanlinnaKernel (1 / z) s ∂ρ) := by
  let S : Set ℝ := {t : ℝ | 1 < |t|}
  let f : ℝ → ℝ := fun t ↦ (|t| ^ 3)⁻¹
  let ρ : Measure ℝ := (volume.restrict S).withDensity (fun t ↦ ENNReal.ofReal (f t))
  have hpos_int : ∀ c d : ℝ, 0 < c → c ≤ d →
      ∫⁻ t in Ioo c d, ENNReal.ofReal (t ^ 3)⁻¹ =
        ENNReal.ofReal ((2 * c ^ 2)⁻¹ - (2 * d ^ 2)⁻¹) := by
    intro c d hc hcd
    have hderiv : ∀ t ∈ uIcc c d, HasDerivAt (fun x : ℝ ↦ -(2 * x ^ 2)⁻¹) (t ^ 3)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hcd] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have h2t : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)
      have hd := (((hasDerivAt_pow 2 t).const_mul 2).inv h2t).neg
      refine hd.congr_deriv ?_
      field_simp [ht0]
      ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ (t ^ 3)⁻¹) volume c d :=
      (ContinuousOn.inv₀ (continuous_pow 3).continuousOn fun t ht h0 ↦ by
        rw [Set.uIcc_of_le hcd] at ht
        linarith [ht.1, eq_zero_of_pow_eq_zero h0]).intervalIntegrable
    have heval : ∫ t in c..d, (t ^ 3)⁻¹ = (2 * c ^ 2)⁻¹ - (2 * d ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]; ring
    rw [← heval, intervalIntegral.integral_of_le hcd,
      ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          inv_nonneg.mpr (pow_nonneg (hc.le.trans ht.1.le) 3))]
    exact setLIntegral_congr Ioo_ae_eq_Ioc
  have hneg_int : ∀ c d : ℝ, c ≤ d → d < 0 →
      ∫⁻ t in Ioo c d, ENNReal.ofReal ((-t) ^ 3)⁻¹ =
        ENNReal.ofReal ((2 * d ^ 2)⁻¹ - (2 * c ^ 2)⁻¹) := by
    intro c d hcd hd
    have hderiv : ∀ t ∈ uIcc c d, HasDerivAt (fun x : ℝ ↦ (2 * x ^ 2)⁻¹) ((-t) ^ 3)⁻¹ t := by
      intro t ht
      rw [Set.uIcc_of_le hcd] at ht
      have ht0 : t ≠ 0 := by linarith [ht.2]
      have h2t : 2 * t ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 ht0)
      have hd' := ((hasDerivAt_pow 2 t).const_mul 2).inv h2t
      refine hd'.congr_deriv ?_
      field_simp [ht0]
      ring
    have hint : IntervalIntegrable (fun t : ℝ ↦ ((-t) ^ 3)⁻¹) volume c d :=
      (ContinuousOn.inv₀ (continuous_neg.pow 3).continuousOn fun t ht h0 ↦ by
        rw [Set.uIcc_of_le hcd] at ht
        have hmt0 : -t ≠ 0 := by linarith [ht.2]
        exact pow_ne_zero 3 hmt0 h0).intervalIntegrable
    have heval : ∫ t in c..d, ((-t) ^ 3)⁻¹ = (2 * d ^ 2)⁻¹ - (2 * c ^ 2)⁻¹ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    rw [← heval, intervalIntegral.integral_of_le hcd,
      ofReal_integral_eq_lintegral_ofReal hint.1
        (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦
          inv_nonneg.mpr (pow_nonneg (neg_nonneg.mpr (ht.2.trans hd.le)) 3))]
    exact setLIntegral_congr Ioo_ae_eq_Ioc
  have hfin : IsFiniteMeasure ρ := by
    refine ⟨?_⟩
    have hS_eq : S = Ioi 1 ∪ Iio (-1) := by
      ext t; simp only [S, Set.mem_ofPred_eq, Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs]
      exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, hS_eq]
    have hdisj : Disjoint (Ioi (1 : ℝ)) (Iio (-1)) := Set.disjoint_iff.mpr fun t ⟨h1, h2⟩ ↦ by
      linarith [Set.mem_Ioi.mp h1, Set.mem_Iio.mp h2]
    rw [Measure.restrict_union hdisj measurableSet_Iio, lintegral_add_measure]
    have hIoi_eq : Ioi (1 : ℝ) = ⋃ n : ℕ, Ioo 1 (n + 2 : ℝ) := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Ioi]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt t; ⟨n, ht, hn.trans (by linarith)⟩,
        fun ⟨_, ht, _⟩ ↦ ht⟩
    have hIio_eq : Iio (-1 : ℝ) = ⋃ n : ℕ, Ioo (-(n + 2 : ℝ)) (-1) := by
      ext t; simp only [Set.mem_iUnion, Set.mem_Ioo, Set.mem_Iio]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_gt (-t); ⟨n, by linarith, ht⟩,
        fun ⟨_, _, ht⟩ ↦ ht⟩
    have hmono1 : Monotone (fun n : ℕ ↦ Ioo (1 : ℝ) (n + 2 : ℝ)) := fun m n hmn _ hx ↦
      ⟨hx.1, hx.2.trans_le (by gcongr)⟩
    have hmono2 : Monotone (fun n : ℕ ↦ Ioo (-(n + 2 : ℝ)) (-1)) := fun m n hmn _ hx ↦
      ⟨(by gcongr : -(n + 2 : ℝ) ≤ -(m + 2 : ℝ)).trans_lt hx.1, hx.2⟩
    have h1 : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (f t) ≤ ENNReal.ofReal (1 / 2) := by
      have hcongr : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (f t) =
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ 3)⁻¹ :=
        setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ by
          simp [f, abs_of_pos (zero_lt_one.trans ht)]
      have hsup : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (t ^ 3)⁻¹ =
          ⨆ n : ℕ, ∫⁻ t in Ioo (1 : ℝ) (n + 2 : ℝ), ENNReal.ofReal (t ^ 3)⁻¹ := by
        rw [hIoi_eq, ← withDensity_apply _ (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo),
          hmono1.measure_iUnion]
        simp only [withDensity_apply _ measurableSet_Ioo]
      rw [hcongr, hsup]
      refine iSup_le fun n ↦ ?_
      rw [hpos_int 1 (n + 2) zero_lt_one (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by norm_num; positivity)
    have h2 : ∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal (f t) ≤ ENNReal.ofReal (1 / 2) := by
      have hcongr : ∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal (f t) =
          ∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal ((-t) ^ 3)⁻¹ :=
        setLIntegral_congr_fun measurableSet_Iio fun t (ht : t < -1) ↦ by
          simp [f, abs_of_neg (by linarith : t < 0)]
      have hsup : ∫⁻ t in Iio (-1 : ℝ), ENNReal.ofReal ((-t) ^ 3)⁻¹ =
          ⨆ n : ℕ, ∫⁻ t in Ioo (-(n + 2 : ℝ)) (-1), ENNReal.ofReal ((-t) ^ 3)⁻¹ := by
        rw [hIio_eq, ← withDensity_apply _ (MeasurableSet.iUnion fun _ ↦ measurableSet_Ioo),
          hmono2.measure_iUnion]
        simp only [withDensity_apply _ measurableSet_Ioo]
      rw [hcongr, hsup]
      refine iSup_le fun n ↦ ?_
      rw [hneg_int (-(n + 2)) (-1) (by linarith) (by linarith)]
      exact ENNReal.ofReal_le_ofReal (by norm_num; positivity)
    exact (add_le_add h1 h2).trans_lt
      (ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩)
  have hweak : ρ.IsWeaklyAnalyticAtInfty := by
    rw [Measure.isWeaklyAnalyticAtInfty_def]
    refine ⟨1, zero_lt_one, S.indicator f, ?_, ?_, ?_⟩
    · refine analyticOnNhd_indicator
          (isOpen_lt continuous_const continuous_abs) fun t ht ↦ ?_
      rcases lt_abs.mp ht with ht1 | htm1
      · have ht0 : t ≠ 0 := by linarith
        have han : AnalyticAt ℝ (fun x : ℝ ↦ (x ^ 3)⁻¹) t :=
          ((analyticAt_id (𝕜 := ℝ)).pow 3).inv (pow_ne_zero 3 ht0)
        refine han.congr ?_
        filter_upwards [(isOpen_Ioi.mem_nhds ht1)] with x (hx : 1 < x)
        simp [f, abs_of_pos (zero_lt_one.trans hx)]
      · have hmt0 : -t ≠ 0 := by linarith
        have han : AnalyticAt ℝ (fun x : ℝ ↦ ((-x) ^ 3)⁻¹) t :=
          (((analyticAt_id (𝕜 := ℝ)).neg).pow 3).inv (pow_ne_zero 3 hmt0)
        refine han.congr ?_
        filter_upwards [(isOpen_Iio.mem_nhds (by linarith : t < -1))] with x (hx : x < -1)
        simp [f, abs_of_neg (by linarith : x < 0)]
    · intro t ht
      rw [Set.indicator_of_mem ht]
      exact inv_nonneg.mpr (pow_nonneg (abs_nonneg t) 3)
    · have hS_meas : MeasurableSet S := (isOpen_lt continuous_const continuous_abs).measurableSet
      rw [withDensity_ofReal_indicator hS_meas, restrict_withDensity hS_meas,
        Measure.restrict_restrict hS_meas, Set.inter_self]
  have hnot : ¬ ρ.IsAnalyticAtInfty := by
    rw [Measure.isAnalyticAtInfty_def, Measure.isAnalyticAt_def]
    rintro ⟨a, b, ha0, hb0, q, hq_an, hq_nn, hσ⟩
    let σ : Measure ℝ := (ρ.restrict {(0 : ℝ)}ᶜ).map Inv.inv
    let r : ℝ := min 1 (min (-a) b)
    have hr : 0 < r := lt_min zero_lt_one (lt_min (neg_pos.mpr ha0) hb0)
    have hrIoo : Ioo (-r) r ⊆ Ioo a b := fun u hu ↦
      ⟨by linarith [hu.1, min_le_right 1 (min (-a) b), min_le_left (-a) b],
       by linarith [hu.2, min_le_right 1 (min (-a) b), min_le_right (-a) b]⟩
    have hσ_Ioo : ∀ x y : ℝ, x < y → Icc x y ⊆ Ioo a b →
        σ (Ioo x y) = ENNReal.ofReal (∫ u in x..y, q u) := by
      intro x y hxy hsub
      have hsub_Ioo : Ioo x y ⊆ Ioo a b := Ioo_subset_Icc_self.trans hsub
      have hcont : ContinuousOn q (Icc x y) := hq_an.continuousOn.mono hsub
      have hint : IntervalIntegrable q volume x y := hcont.intervalIntegrable_of_Icc hxy.le
      rw [show σ (Ioo x y) = (σ.restrict (Ioo a b)) (Ioo x y) by
          rw [Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hsub_Ioo],
        hσ, withDensity_apply _ measurableSet_Ioo, setLIntegral_congr Ioo_ae_eq_Ioc,
        ← ofReal_integral_eq_lintegral_ofReal hint.1
          (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
            hq_nn u (hsub ⟨hu.1.le, hu.2⟩)),
        ← intervalIntegral.integral_of_le hxy.le]
    have hq_pos_int : ∀ x y : ℝ, 0 < x → x < y → y < r →
        ∫ u in x..y, q u = (y ^ 2 - x ^ 2) / 2 := by
      intro x y hx hxy hyr
      have hIcc : Icc x y ⊆ Ioo a b := fun u hu ↦
        hrIoo ⟨by linarith [hx, hu.1], by linarith [hu.2, hyr]⟩
      have hpre : Inv.inv ⁻¹' Ioo x y = Ioo y⁻¹ x⁻¹ := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor
        · intro ht
          have ht0 : 0 < t := inv_pos.mp (hx.trans ht.1)
          exact ⟨inv_lt_of_inv_lt₀ ht0 ht.2, lt_inv_of_lt_inv₀ hx ht.1⟩
        · intro ht
          have ht0 : 0 < t := (inv_pos.mpr (hx.trans hxy)).trans ht.1
          exact ⟨lt_inv_of_lt_inv₀ ht0 ht.2, inv_lt_of_inv_lt₀ (hx.trans hxy) ht.1⟩
      have hy1 : 1 < y⁻¹ :=
        (one_lt_inv₀ (hx.trans hxy)).mpr (hyr.trans_le (min_le_left _ _))
      have hIyx : Ioo y⁻¹ x⁻¹ ⊆ S := fun t ht ↦ by
        change 1 < |t|
        rw [abs_of_pos (zero_lt_one.trans (hy1.trans ht.1))]
        exact hy1.trans ht.1
      have hIyx0 : Ioo y⁻¹ x⁻¹ ⊆ {(0 : ℝ)}ᶜ := fun t ht h0 ↦ by
        linarith [hy1.trans ht.1, show t = 0 from h0]
      have hσ_val : σ (Ioo x y) = ENNReal.ofReal ((y ^ 2 - x ^ 2) / 2) := by
        rw [show σ (Ioo x y) = ρ (Ioo y⁻¹ x⁻¹) by
          dsimp only [σ]
          rw [Measure.map_apply measurable_inv measurableSet_Ioo, hpre,
            Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIyx0]]
        dsimp only [ρ]
        rw [withDensity_apply _ measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hIyx]
        have hcongr : ∫⁻ t in Ioo y⁻¹ x⁻¹, ENNReal.ofReal (f t) =
            ∫⁻ t in Ioo y⁻¹ x⁻¹, ENNReal.ofReal (t ^ 3)⁻¹ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          simp [f, abs_of_pos (zero_lt_one.trans (hy1.trans ht.1))]
        rw [hcongr, hpos_int y⁻¹ x⁻¹ (inv_pos.mpr (hx.trans hxy)) (inv_anti₀ hx hxy.le)]
        congr 1; field_simp
      have hq_nn_int : 0 ≤ ∫ u in x..y, q u :=
        intervalIntegral.integral_nonneg hxy.le fun u hu ↦ hq_nn u (hIcc hu)
      have hdiff_nn : 0 ≤ (y ^ 2 - x ^ 2) / 2 := by nlinarith
      exact (ENNReal.ofReal_eq_ofReal_iff hq_nn_int hdiff_nn).mp
        ((hσ_Ioo x y hxy hIcc).symm.trans hσ_val)
    have hq_neg_int : ∀ x y : ℝ, -r < x → x < y → y < 0 →
        ∫ u in x..y, q u = (x ^ 2 - y ^ 2) / 2 := by
      intro x y hxr hxy hy0
      have hIcc : Icc x y ⊆ Ioo a b := fun u hu ↦
        hrIoo ⟨by linarith [hxr, hu.1], by linarith [hu.2, hy0]⟩
      have hpre : Inv.inv ⁻¹' Ioo x y = Ioo y⁻¹ x⁻¹ := by
        ext t; simp only [Set.mem_preimage, Set.mem_Ioo]
        constructor
        · intro ht
          have ht0 : t < 0 := inv_lt_zero.mp (ht.2.trans hy0)
          have h1 : -t < (-y)⁻¹ :=
            lt_inv_of_lt_inv₀ (neg_pos.mpr hy0) (by simp only [inv_neg]; linarith [ht.2])
          have h2 : (-x)⁻¹ < -t :=
            inv_lt_of_inv_lt₀ (neg_pos.mpr ht0) (by simp only [inv_neg]; linarith [ht.1])
          simp only [inv_neg] at h1 h2
          exact ⟨by linarith, by linarith⟩
        · intro ht
          have ht0 : t < 0 := ht.2.trans (inv_lt_zero.mpr (hxy.trans hy0))
          have h1 : (-t)⁻¹ < -x := inv_lt_of_inv_lt₀ (neg_pos.mpr (hxy.trans hy0))
            (by simp only [inv_neg]; linarith [ht.2])
          have h2 : -y < (-t)⁻¹ :=
            lt_inv_of_lt_inv₀ (neg_pos.mpr ht0) (by simp only [inv_neg]; linarith [ht.1])
          simp only [inv_neg] at h1 h2
          exact ⟨by linarith, by linarith⟩
      have hxm1 : x⁻¹ < -1 := by
        have hx0 : x < 0 := hxy.trans hy0
        have hmx : -x < r := by linarith
        have h1 : 1 < (-x)⁻¹ := (one_lt_inv₀ (neg_pos.mpr hx0)).mpr (hmx.trans_le (min_le_left _ _))
        linarith [show (-x)⁻¹ = -x⁻¹ by simp [inv_neg]]
      have hIyx : Ioo y⁻¹ x⁻¹ ⊆ S := fun t ht ↦ by
        have ht1 : t < -1 := ht.2.trans hxm1
        change 1 < |t|
        rw [abs_of_neg (by linarith)]
        linarith
      have hIyx0 : Ioo y⁻¹ x⁻¹ ⊆ {(0 : ℝ)}ᶜ := fun t ht h0 ↦ by
        linarith [ht.2.trans hxm1, show t = 0 from h0]
      have hσ_val : σ (Ioo x y) = ENNReal.ofReal ((x ^ 2 - y ^ 2) / 2) := by
        rw [show σ (Ioo x y) = ρ (Ioo y⁻¹ x⁻¹) by
          dsimp only [σ]
          rw [Measure.map_apply measurable_inv measurableSet_Ioo, hpre,
            Measure.restrict_apply measurableSet_Ioo, Set.inter_eq_left.mpr hIyx0]]
        dsimp only [ρ]
        rw [withDensity_apply _ measurableSet_Ioo,
          Measure.restrict_restrict measurableSet_Ioo, Set.inter_eq_left.mpr hIyx]
        have hcongr : ∫⁻ t in Ioo y⁻¹ x⁻¹, ENNReal.ofReal (f t) =
            ∫⁻ t in Ioo y⁻¹ x⁻¹, ENNReal.ofReal ((-t) ^ 3)⁻¹ := by
          refine setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
          simp [f, abs_of_neg (by linarith [ht.2.trans hxm1] : t < 0)]
        rw [hcongr, hneg_int y⁻¹ x⁻¹ ((inv_le_inv_of_neg hy0 (hxy.trans hy0)).mpr hxy.le)
          (inv_lt_zero.mpr (hxy.trans hy0))]
        congr 1; field_simp
      have hq_nn_int : 0 ≤ ∫ u in x..y, q u :=
        intervalIntegral.integral_nonneg hxy.le fun u hu ↦ hq_nn u (hIcc hu)
      have hdiff_nn : 0 ≤ (x ^ 2 - y ^ 2) / 2 := by nlinarith
      exact (ENNReal.ofReal_eq_ofReal_iff hq_nn_int hdiff_nn).mp
        ((hσ_Ioo x y hxy hIcc).symm.trans hσ_val)
    have hq_pos : ∀ y ∈ Ioo 0 r, q y = y := by
      intro y hy
      have hy_ab : y ∈ Ioo a b := hrIoo ⟨by linarith [hy.1], hy.2⟩
      have hIcc : Icc (y / 2) y ⊆ Ioo a b := fun u hu ↦
        hrIoo ⟨by linarith [hy.1, hu.1], by linarith [hu.2, hy.2]⟩
      have hint : IntervalIntegrable q volume (y / 2) y :=
        (hq_an.continuousOn.mono hIcc).intervalIntegrable_of_Icc (by linarith [hy.1])
      have hmeas : StronglyMeasurableAtFilter q (𝓝 y) volume :=
        ⟨Ioo a b, isOpen_Ioo.mem_nhds hy_ab,
          hq_an.continuousOn.aestronglyMeasurable measurableSet_Ioo⟩
      have hderiv1 : HasDerivAt (fun z ↦ ∫ u in (y / 2)..z, q u) (q y) y :=
        intervalIntegral.integral_hasDerivAt_right hint hmeas (hq_an y hy_ab).continuousAt
      have hderiv2 : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - (y / 2) ^ 2) / 2) y y := by
        have hd := (((hasDerivAt_pow 2 y).sub_const ((y / 2) ^ 2)).div_const 2)
        exact hd.congr_deriv (by ring)
      have hderiv1' : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - (y / 2) ^ 2) / 2) (q y) y := by
        refine hderiv1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨by linarith [hy.1], hy.2⟩ : Ioo (y / 2) r ∈ 𝓝 y)]
          with z hz
        exact (hq_pos_int (y / 2) z (by linarith [hy.1]) hz.1 hz.2).symm
      exact hderiv1'.unique hderiv2
    have hq_neg : ∀ y ∈ Ioo (-r) 0, q y = -y := by
      intro y hy
      have hy_ab : y ∈ Ioo a b := hrIoo ⟨hy.1, by linarith [hy.2]⟩
      have hIcc : Icc y (y / 2) ⊆ Ioo a b := fun u hu ↦
        hrIoo ⟨by linarith [hy.1, hu.1], by linarith [hu.2, hy.2]⟩
      have hint : IntervalIntegrable q volume y (y / 2) :=
        (hq_an.continuousOn.mono hIcc).intervalIntegrable_of_Icc (by linarith [hy.2])
      have hmeas : StronglyMeasurableAtFilter q (𝓝 y) volume :=
        ⟨Ioo a b, isOpen_Ioo.mem_nhds hy_ab,
          hq_an.continuousOn.aestronglyMeasurable measurableSet_Ioo⟩
      have hderiv1 : HasDerivAt (fun z ↦ ∫ u in z..(y / 2), q u) (-q y) y :=
        intervalIntegral.integral_hasDerivAt_left hint hmeas (hq_an y hy_ab).continuousAt
      have hderiv2 : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - (y / 2) ^ 2) / 2) y y := by
        have hd := (((hasDerivAt_pow 2 y).sub_const ((y / 2) ^ 2)).div_const 2)
        exact hd.congr_deriv (by ring)
      have hderiv1' : HasDerivAt (fun z : ℝ ↦ (z ^ 2 - (y / 2) ^ 2) / 2) (-q y) y := by
        refine hderiv1.congr_of_eventuallyEq ?_
        filter_upwards [(isOpen_Ioo.mem_nhds ⟨hy.1, by linarith [hy.2]⟩ : Ioo (-r) (y / 2) ∈ 𝓝 y)]
          with z hz
        exact (hq_neg_int z (y / 2) hz.1 hz.2 (by linarith [hy.2])).symm
      linarith [hderiv1'.unique hderiv2]
    have h0_ab : (0 : ℝ) ∈ Ioo a b := ⟨ha0, hb0⟩
    have hq_cont0 : ContinuousAt q 0 := (hq_an 0 h0_ab).continuousAt
    have hq_diff0 : DifferentiableAt ℝ q 0 := (hq_an 0 h0_ab).differentiableAt
    have hq0 : q 0 = 0 := by
      have h1 : Filter.Tendsto q (𝓝[>] 0) (𝓝 (q 0)) :=
        hq_cont0.tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Filter.Tendsto q (𝓝[>] 0) (𝓝 (0 : ℝ)) := by
        refine Filter.Tendsto.congr' ?_ (continuous_id.continuousWithinAt.tendsto)
        filter_upwards [Ioo_mem_nhdsGT hr] with t ht
        exact (hq_pos t ht).symm
      exact tendsto_nhds_unique h1 h2
    have hd_pos : deriv q 0 = 1 := by
      have h1 : HasDerivWithinAt q (deriv q 0) (Ioi 0) 0 :=
        hq_diff0.hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt q 1 (Ioi 0) 0 := by
        have hid : HasDerivWithinAt (fun t : ℝ ↦ t) 1 (Ioi 0) 0 :=
          (hasDerivAt_id 0).hasDerivWithinAt
        refine hid.congr_of_eventuallyEq ?_ hq0
        filter_upwards [Ioo_mem_nhdsGT hr] with t ht
        exact hq_pos t ht
      exact (h1.derivWithin (uniqueDiffWithinAt_Ioi 0)).symm.trans
        (h2.derivWithin (uniqueDiffWithinAt_Ioi 0))
    have hd_neg : deriv q 0 = -1 := by
      have h1 : HasDerivWithinAt q (deriv q 0) (Iio 0) 0 :=
        hq_diff0.hasDerivAt.hasDerivWithinAt
      have h2 : HasDerivWithinAt q (-1) (Iio 0) 0 := by
        have hid : HasDerivWithinAt (fun t : ℝ ↦ -t) (-1) (Iio 0) 0 :=
          (hasDerivAt_id 0).neg.hasDerivWithinAt
        refine hid.congr_of_eventuallyEq ?_ (by simp [hq0])
        filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hr)] with t ht
        exact hq_neg t ht
      exact (h1.derivWithin (uniqueDiffWithinAt_Iio 0)).symm.trans
        (h2.derivWithin (uniqueDiffWithinAt_Iio 0))
    linarith [hd_pos, hd_neg]
  refine ⟨ρ, hfin, hweak, hnot, fun a₀ hG ↦ hnot ?_⟩
  exact (nevanlinna_inv_analyticAt_zero_iff_isAnalyticAtInfty ρ a₀).mp hG

end ProbabilityTheory
